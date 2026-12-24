"""Render the local results as tables from the checked run only."""
from summarize import *

def render():
    d=read('results')
    v=read('verified')
    assert digest(OUT/'results.json')==v['results_sha256']
    lines=[]
    def text(s):lines.extend([s,''])
    def table(header,body):
        def row(cells):return '| '+' | '.join(map(str,cells))+' |'
        lines.extend([row(header),row(['---']*len(header))])
        for x in body:
            assert len(x)==len(header)
            lines.append(row(x))
        lines.append('')
    def fmt(x):return f'{x:,.2f}'
    def trial(x):return fmt(x['elapsed_ms']) if x['status']=='ok' else '超时'
    h=d['host']
    text('# 主键修复实验复测')
    text(f"{h['cpu']}，{h['ram_bytes']//2**30} GiB，CPython {h['python']}，HiGHS {h['highs']}，DuckDB {h['duckdb']}。每次只运行一个基准进程，求解器和 SQL 均设为单线程。时间默认用毫秒。")
    text('## Leipzig 与 MovieLens')
    f=d['flow']
    b=d['baseline']
    c=d['release']
    labels=['Original','+3 words','+2 words']
    text('各组在筛选或预热后取五次中位数。表中时间从已解码的集合、数组或内存表开始。C++ 流和 Python 流均返回完整修复及割。LP、MIP 与 MaxSAT 计入构模和求解，输出目标值。')
    table(['工作负载','见证','最优值','投影允许的区间','证书生成','证书核验'],
          [[name,f[x]['witnesses'],f[x]['optimum'],v['simple'][x]['interval'],fmt(c[x]['build_ms']),fmt(c[x]['check_ms'])] for x,name in zip(LEIPZIG,labels)])
    data=[]
    for key,name in [('cpp','C++17 与数组修复'),('sql_cpp','DuckDB 与 C++17'),('python','Python 参考实现')]:
        data.append([name]+[fmt(f[x][key]['elapsed_ms']) for x in LEIPZIG])
    for key,name in [('edge','紧凑边 LP'),('path','路径 LP'),('clique','强化 MIP'),('witness','逐见证 MIP'),('rc2','精简 RC2'),('ihs','精简 IHS'),('raw_rc2','原始 RC2')]:
        data.append([name]+[trial(b[x][key]) if key in b[x] else '未测' for x in LEIPZIG])
    table(['算法']+labels,data)
    tag=v['baseline']['movielens']
    text(f"MovieLens 上，重放归档证书得到 Split 的 {tag['flow']} 和 Joint 的 {tag['tree']}。本次 Joint 强化 MIP 用时 {trial(b['tags-tag']['clique'])} ms。")
    text('基线总预算 60 秒，筛选超时后不报告中位数。原生求解器可能延迟退出。下表保留首次筛选的实际耗时。独立诊断在新进程中额外记录预算内最后一次进度，未返回的界留空。')
    log=[]
    for r in d['guarded_screens']:
        x,m=r['case'],r['method']
        snap=r['snapshot'] or {}
        def show(key):
            n=snap.get(key)
            return '—' if n is None else f'{n:.6f}'.rstrip('0').rstrip('.')
        log.append([labels[LEIPZIG.index(x)],m,fmt(b[x][m]['timeouts'][0]['wall_s']),show('at_s'),show('lower'),show('upper')])
    table(['输入','方法','首次返回或终止（秒）','诊断快照（秒）','下界','上界'],log)
    text('诊断数值来自求解器进度，未作为最优性证书。')
    if any('intervention' in r.get('details',{}) for r in rows('baseline')):
        text('首次 +3 words 的 RC2 从任务启动日志估算至人工终止，包含启动开销。')
    text('## 规模扩展与多原子查询')
    table(['输入','事实','见证','最优值','SQL 与 C++','独立检查','Python','耗时比','边 LP'],
          [[x,f"{f[x]['facts']:,}",f"{f[x]['witnesses']:,}",f"{f[x]['optimum']:,}",fmt(f[x]['sql_cpp']['elapsed_ms']),fmt(f[x]['sql_cpp']['check_ms']),fmt(f[x]['python']['elapsed_ms']),fmt(f[x]['python_over_sql_cpp'])+'×',trial(b[x]['edge']) if x in b else '未测'] for x in REAL+SCALE])
    y=v['real']['year_sqlite']
    text(f"SQLite 独立执行八表自然连接。完整输入有 {y['original_facts']:,} 条事实，去掉未映射的年份记录后有 {y['timed_facts']:,} 条，两者均产生 {y['witnesses']:,} 个见证。")
    text('SQL 与 C++ 一列含局部支撑计算、编码、求流、取割和补全所有键块，不含读盘、预装表或独立检查。耗时比为 Python 中位数除以 SQL 与 C++ 中位数。')
    table(['工作负载','SQL 与取回','编码与求流','补全修复'],
          [[x]+[fmt(f[x]['sql_cpp'][k]) for k in ['sql_ms','encode_and_flow_ms','repair_ms']] for x in REAL])
    text('各阶段分别取中位数，相加可能与总时间中位数不同。')
    for row in rows('baseline'):
        if row['case'] in SCALE and row['result']=='timeout':
            target=f[row['case']]['optimum']
            val=row.get('details',{}).get('value')
            if val is not None and val>target+1e-5:
                text(f"在 {row['case']} 上，紧凑 LP 超时返回的目标值 {val:,.0f} 超过独立割上界 {target:,}，不能作为可行解。")
    text('## 支撑构建')
    text('仅计局部支撑与原像生成。每个方法均须恢复 288 个支撑，构造完整修复并验证最优值 72。')
    table(['k','局部绑定','流式枚举','分隔变量复用','DuckDB SQL'],
          [[k,f"{d['stress'][str(k)]['bindings']:,}"]+[fmt(d['stress'][str(k)][m]['elapsed_ms']) for m in ('stream','reuse','sql')] for k in WIDTHS])
    text('## Joint 分支与证明')
    text('每种策略在 20 个固定输入上各运行一次，主表取全部尝试的中位数，包含构造初始解的时间。行分支对未完成者另用 2,048 个节点重试。')
    table(['策略','256 节点完成','主表耗时','重试后累计完成','重试节点数'],
          [[m,x['certified'],fmt(x['elapsed_ms']),x['certified_after_retries'],', '.join(str(t['nodes']) for t in x['retries']) or '—'] for m,x in d['joint'].items()])
    text('## 稠密边际 LP')
    text('单纯形法与内点法分别按求解器时间限 15 秒和 30 秒。下表仅列求解时间及三次投影割总时间。构模与整数对偶核验分别记录。128 阶只计算割，候选数按公式计算。')
    def value(case,m,k):
        x=d['dense'][case].get(m)
        return '未测' if not x else fmt(x[k]) if x['status']=='ok' else 'Unknown' if x['status']=='unknown' else '超时'
    table(['输入','候选单元','单纯形法','内点法（最大化）','内点法（最小化负目标）','投影割','已验证上界'],
          [[case,f"{next(iter(group.values()))['cells']:,}",value(case,'simplex','solve_ms'),value(case,'ipm','solve_ms'),value(case,'ipm_min','solve_ms'),value(case,'cuts','elapsed_ms'),sorted({x['bound'] for x in group.values() if x['status']=='ok'})] for case,group in d['dense'].items()])
    text('两种内点法使用相同约束和容差，仅改变目标方向与符号。Unknown 保留为未确认的求解状态，不纳入最优求解中位数。独立整数检查器对两种符号的候选价格分别构造上界。')
    text('## 周度发布')
    w=d['weekly']
    q=v['weekly']
    z=w['counts']
    text(f"{q['weeks']} 个周度输入中，{z['support_forced']} 个由强制行直接确定最优值，{z['support_disjunction']} 个需要析取证书，{z['support_alternative']} 个存在两个不同的最优值。完整边际频率确定了 {z['frequency_forced']} 个最优值。")
    text(f"仅有两两支撑时，{q['ambiguous']} 个输入无法唯一恢复表，其中 {q['ambiguous_exact']} 个仍能确定最优值（{q['ambiguous_exact']/q['ambiguous']:.1%}）。多出十个以上候选单元的输入为 {q['over_ten_exact']}/{q['over_ten']}。")
    text(f"三轮中位数为生成 {w['generation_s']:.3f} 秒、证明检查 {w['verification_s']:.3f} 秒、完整重放进程 {w['replay_process_s']:.3f} 秒、端到端 {w['end_to_end_s']:.3f} 秒。每轮压缩证明包中位数 {w['proof_bytes']:,} 字节。")
    text('## 重放范围')
    text(f"重新读取并检查了 {v['flow_certificates']} 份修复与割、{v['stress']} 份支撑原像与路径、{v['joint']['certificates']} 份 Joint 证明、{v['dense']['duals']} 份整数对偶、{v['dense']['projected_cuts']} 个稠密投影割，另逐轮重放了周度包。各次计时来自原始记录，重放只核验数学结果与统计汇总。")
    return '\n'.join(lines)

if __name__=='__main__':
    s=render()
    with (OUT/'results.md').open('x') as f:f.write(s)
