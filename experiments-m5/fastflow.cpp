// Standalone C++17 unit-capacity layered vertex-disjoint path flow + minimum vertex cut extractor.
// Implements the exact split-vertex layered network of Section 3 (Proposition 3.1 + Hopcroft-Karp/Dinic O((V+E)sqrt(V))).
#include <algorithm>
#include <cstdint>
#include <queue>
#include <vector>

extern "C" {

struct Edge {
    int to;
    int rev;
    int cap;
};

// Layers L >= 1.
// Layer l in [0, L-1] has n_nodes[l] active domain IDs (0 .. n_nodes[l]-1).
// Transitions between layer l and l+1: m_edges[l] pairs (u_arr[l][e], v_arr[l][e]).
// Outputs:
// - returns flow value k = v(I)
// - out_paths: k * L integers (each row is (v_0, v_1, ..., v_{L-1}))
// - out_cut_layer, out_cut_vertex: k pairs (layer_idx, vertex_idx) forming a certifying minimum vertex cut!
int solve_layered_flow(
    int L,
    const int* n_nodes,
    const int* m_edges,
    const int* const* u_arr,
    const int* const* v_arr,
    int* out_paths,
    int* out_cut_layer,
    int* out_cut_vertex
) {
    if (L <= 0) return 0;
    for (int l = 0; l < L; ++l) {
        if (n_nodes[l] <= 0) return 0;
    }
    if (L == 1) {
        int k = n_nodes[0];
        for (int i = 0; i < k; ++i) {
            out_paths[i] = i;
            out_cut_layer[i] = 0;
            out_cut_vertex[i] = i;
        }
        return k;
    }

    int min_layer = n_nodes[0];
    for (int l = 1; l < L; ++l) min_layer = std::min(min_layer, n_nodes[l]);
    const int INF = min_layer + 1;

    std::vector<int> offset(L + 1, 0);
    for (int l = 0; l < L; ++l) offset[l + 1] = offset[l] + n_nodes[l];
    const int total_v = offset[L];
    const int SRC = 2 * total_v;
    const int SNK = 2 * total_v + 1;
    const int N = 2 * total_v + 2;

    std::vector<std::vector<Edge>> adj(N);
    auto add_edge = [&](int u, int v, int cap) {
        Edge fwd{v, (int)adj[v].size(), cap};
        Edge bwd{u, (int)adj[u].size(), 0};
        adj[u].push_back(fwd);
        adj[v].push_back(bwd);
    };

    // Unit split arcs: in(x) = 2*id, out(x) = 2*id + 1, always adj[2*id][0] is the unit split edge!
    for (int id = 0; id < total_v; ++id) {
        add_edge(2 * id, 2 * id + 1, 1);
    }
    for (int i = 0; i < n_nodes[0]; ++i) {
        add_edge(SRC, 2 * (offset[0] + i), INF);
    }
    for (int i = 0; i < n_nodes[L - 1]; ++i) {
        add_edge(2 * (offset[L - 1] + i) + 1, SNK, INF);
    }
    for (int l = 0; l < L - 1; ++l) {
        const int* us = u_arr[l];
        const int* vs = v_arr[l];
        int m = m_edges[l];
        int off_u = offset[l];
        int off_v = offset[l + 1];
        for (int e = 0; e < m; ++e) {
            add_edge(2 * (off_u + us[e]) + 1, 2 * (off_v + vs[e]), INF);
        }
    }

    // Dinic maximum flow
    std::vector<int> level(N, -1), ptr(N, 0), q(N);
    auto bfs = [&]() -> bool {
        std::fill(level.begin(), level.end(), -1);
        int qh = 0, qt = 0;
        level[SRC] = 0;
        q[qt++] = SRC;
        while (qh < qt) {
            int u = q[qh++];
            if (u == SNK) continue;
            for (const auto& e : adj[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q[qt++] = e.to;
                }
            }
        }
        return level[SNK] >= 0;
    };

    auto dfs = [&](auto& self, int u, int pushed) -> int {
        if (pushed == 0 || u == SNK) return pushed;
        for (int& cid = ptr[u]; cid < (int)adj[u].size(); ++cid) {
            auto& e = adj[u][cid];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                int tr = self(self, e.to, std::min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    adj[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    };

    int flow = 0;
    while (bfs()) {
        std::fill(ptr.begin(), ptr.end(), 0);
        while (int pushed = dfs(dfs, SRC, INF)) {
            flow += pushed;
        }
    }

    // Extract minimum vertex cut: vertices whose in-node is reachable from SRC in residual graph, out-node is not!
    std::vector<uint8_t> reach(N, 0);
    {
        int qh = 0, qt = 0;
        reach[SRC] = 1;
        q[qt++] = SRC;
        while (qh < qt) {
            int u = q[qh++];
            for (const auto& e : adj[u]) {
                if (e.cap > 0 && !reach[e.to]) {
                    reach[e.to] = 1;
                    q[qt++] = e.to;
                }
            }
        }
    }
    int cut_cnt = 0;
    for (int l = 0; l < L; ++l) {
        for (int i = 0; i < n_nodes[l]; ++i) {
            int id = offset[l] + i;
            if (reach[2 * id] && !reach[2 * id + 1]) {
                if (cut_cnt < flow) {
                    out_cut_layer[cut_cnt] = l;
                    out_cut_vertex[cut_cnt] = i;
                }
                ++cut_cnt;
            }
        }
    }

    // Extract `flow` disjoint paths by following saturated forward transition edges!
    // For each out-node 2*id + 1 in layer l < L-1, maintain pointer to next transition carrying flow > 0.
    std::vector<int> next_edge_idx(total_v, 0);
    int path_idx = 0;
    for (int i = 0; i < n_nodes[0]; ++i) {
        int id0 = offset[0] + i;
        // Split edge is adj[2*id0][0]; saturated iff cap == 0
        if (adj[2 * id0][0].cap == 0) {
            out_paths[path_idx * L + 0] = i;
            int cur_id = id0;
            for (int l = 0; l < L - 1; ++l) {
                int out_u = 2 * cur_id + 1;
                int& idx = next_edge_idx[cur_id];
                int next_id = -1;
                int lo_to = 2 * offset[l + 1];
                int hi_to = 2 * offset[l + 2];
                while (idx < (int)adj[out_u].size()) {
                    auto& e = adj[out_u][idx];
                    // Forward transition goes to in-node 2 * next_id in layer l + 1 and had initial cap INF
                    if (e.to >= lo_to && e.to < hi_to && (e.to % 2 == 0) && e.cap < INF) {
                        e.cap += 1; // consume 1 unit of flow
                        next_id = e.to / 2;
                        break;
                    }
                    ++idx;
                }
                if (next_id < 0) return -1;
                out_paths[path_idx * L + (l + 1)] = next_id - offset[l + 1];
                cur_id = next_id;
            }
            ++path_idx;
        }
    }
    return (cut_cnt == flow && path_idx == flow) ? flow : -1;
}

} // extern "C"
