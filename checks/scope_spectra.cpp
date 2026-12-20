// Enumerate outer graphs and nonempty per-label edge sets. Bit i denotes edge i
// in row-major order. A bit at position j in a spectrum denotes a packing of j.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <initializer_list>
#include <vector>

using Mask = unsigned;
using Masks = std::vector<Mask>;

unsigned first_index(Mask bits) { return __builtin_ctz(bits); }

Mask interval(unsigned low, unsigned high) {
    Mask values = 0;
    for (unsigned value = low; value <= high; ++value) values |= 1u << value;
    return values;
}

void audit(unsigned columns, unsigned max_labels) {
    const unsigned rows = 3, edges = rows * columns, subsets = 1u << edges;
    Masks row_mask(rows), column_mask(columns), disjoint(edges);
    for (unsigned edge = 0; edge < edges; ++edge) {
        row_mask[edge / columns] |= 1u << edge;
        column_mask[edge % columns] |= 1u << edge;
        for (unsigned other = 0; other < edges; ++other) {
            if (other / columns != edge / columns && other % columns != edge % columns)
                disjoint[edge] |= 1u << other;
        }
    }

    Masks active_rows(subsets), active_columns(subsets), disjoint_from_some(subsets);
    Masks matching(subsets), cover_number(subsets), rectangles;
    std::vector<bool> is_rectangle(subsets), has_universal_edge(subsets);
    for (Mask graph = 1; graph < subsets; ++graph) {
        for (Mask row : row_mask) if (row & graph) active_rows[graph] |= row;
        for (Mask col : column_mask) if (col & graph) active_columns[graph] |= col;
        is_rectangle[graph] = (active_rows[graph] & active_columns[graph]) == graph;
        if (is_rectangle[graph]) rectangles.push_back(graph);
        unsigned edge = first_index(graph);
        Mask without = graph & (graph - 1);
        disjoint_from_some[graph] = disjoint_from_some[without] | disjoint[edge];
        matching[graph] = std::max(matching[without], 1u + matching[disjoint[edge] & graph]);
        for (Mask rest = graph; rest; rest &= rest - 1)
            if (!(disjoint[first_index(rest)] & graph)) has_universal_edge[graph] = true;
    }

    for (Mask graph = 1; graph < subsets; ++graph) {
        Masks allowed;
        for (Mask rectangle : rectangles)
            if ((graph & rectangle) == rectangle) allowed.push_back(rectangle);
        // A biclique may overlap an earlier one. Keep all rectangles of the
        // original graph available while the set of uncovered edges shrinks.
        Masks cost(subsets, edges);
        cost[0] = 0;
        for (Mask uncovered = 0; uncovered != graph;) {
            uncovered = (uncovered - graph) & graph; // next submask in ascending order
            Mask first = uncovered & -uncovered;
            for (Mask rectangle : allowed)
                if (rectangle & first)
                    cost[uncovered] = std::min(cost[uncovered], 1u + cost[uncovered & ~rectangle]);
        }
        cover_number[graph] = cost[graph];
    }

    unsigned cases = 0;
    unsigned long long families = 0;
    for (unsigned k = 1; k <= max_labels; ++k) {
        Masks middle(subsets), left(subsets), right(subsets), triangle(subsets), joint(subsets);
        auto record = [&](Mask graph, unsigned packing, std::initializer_list<Mask> slices) {
            bool at_middle = true, at_left = true, at_right = true, all_pairs = true;
            for (Mask slice : slices) {
                at_middle &= is_rectangle[slice];
                at_left &= (graph & active_rows[slice]) == slice;
                at_right &= (graph & active_columns[slice]) == slice;
                all_pairs &= (graph & active_rows[slice] & active_columns[slice]) == slice;
            }
            Mask value = 1u << packing;
            joint[graph] |= value;
            if (at_middle) middle[graph] |= value;
            if (at_left) left[graph] |= value;
            if (at_right) right[graph] |= value;
            if (all_pairs) triangle[graph] |= value;
            ++families;
        };
        // Permuting active label names preserves the outer graph, schema and packing.
        for (Mask a = 1; a < subsets; ++a) {
            if (k == 1) { record(a, 1, {a}); continue; }
            for (Mask b = a; b < subsets; ++b) {
                bool pair_ab = disjoint_from_some[a] & b;
                if (k == 2) { record(a | b, pair_ab ? 2 : 1, {a,b}); continue; }
                Mask completes_three = 0;
                for (Mask left_edges = a; left_edges; left_edges &= left_edges - 1) {
                    unsigned e = first_index(left_edges);
                    for (Mask candidates = b & disjoint[e]; candidates; candidates &= candidates - 1) {
                        unsigned f = first_index(candidates);
                        completes_three |= disjoint[e] & disjoint[f];
                    }
                }
                for (Mask c = b; c < subsets; ++c) {
                    bool pair_with_c = (disjoint_from_some[a] | disjoint_from_some[b]) & c;
                    unsigned packing = (c & completes_three) ? 3 : (pair_ab || pair_with_c ? 2 : 1);
                    record(a | b | c, packing, {a,b,c});
                }
            }
        }

        for (Mask graph = 1; graph < subsets; ++graph) {
            unsigned upper = std::min(k, matching[graph]);
            unsigned deleted_cover = edges;
            for (Mask row : row_mask) deleted_cover = std::min(deleted_cover, cover_number[graph & ~row]);
            for (Mask col : column_mask) deleted_cover = std::min(deleted_cover, cover_number[graph & ~col]);
            Mask expected_middle = cover_number[graph] > k ? 0 : interval(std::min(k, 1u + deleted_cover), upper);
            Mask expected_outer = interval(std::min(2u, upper), upper);
            unsigned h = (k == 1 || has_universal_edge[graph]) ? 1 : 2;
            bool four_cycle = is_rectangle[graph] && __builtin_popcount(graph) == 4 && matching[graph] == 2;
            if (middle[graph] != expected_middle || left[graph] != expected_outer ||
                right[graph] != expected_outer || triangle[graph] != interval(h, upper) ||
                joint[graph] != interval(four_cycle && k == 2 ? 1u : h, upper)) {
                std::cerr << "Spectrum mismatch: columns=" << columns << ", graph=" << graph
                          << ", labels=" << k << '\n';
                std::exit(1);
            }
            ++cases;
        }
    }
    std::cout << rows << 'x' << columns << ", at most " << max_labels << " active labels: "
              << cases << " graph/label-count combinations, " << families
              << " slice families; all spectra agree.\n";
}
int main() { audit(3, 3); audit(4, 2); }
