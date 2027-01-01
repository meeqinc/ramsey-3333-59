# five, four: builds the formula of one case. (Comments below are in Japanese; see README.md.)
# 別実装(・)。X・Y・T がすべて15人の場合の条件を、文章の定義から自前で組み立てる。
# 式の形は e2_instance.py と同じ（各辺に色を一つ、各三角形・各色で三辺同時を禁止）。e2_instance.py の cnf・write_cnf をそのまま使う。
#   頂点: r=0, X=1..15, Y=16..30, s=31, Z の残り gz-1 人, W の gw 人（先頭は T の人）, 余り（r から色2か色3）。
#   条件: r からの色; X の表（色 1,2,3）, Y の表（色 0,2,3）;
#         T = {r} ∪ (X の中の人) ∪ (Y の中の人) ∪ (W の先頭の人) の表（色 0,1,3）。T の中で r は三色で 5,5,4 の並べ替え;
#         s から T の15人へは色2、それ以外の人へは色2以外。
#   配置 layout（n, gz, gw, 余り）:
#     59頂点（平らな15）   'flat'  = (59,13,14,1)  Z は14以下・W は15以下だけを使う（Z+W=28 なので Z>=13, W>=14）
#                          'relax' = (59,12,12,4)  Z・W とも16以下だけを使う（r の色2が低いこと、r に16がないことを使わない）
#                          'e1414' = (59,14,14,0)  Z=14, W=14 に決める
#                          'e1315' = (59,13,15,0)  Z=13, W=15 に決める（wtab を渡せば W の表も置く）
#     60頂点（D）          'd60'   = (60,14,15,0)  Z=14, W=15（主張どおり）
#                          'd60c'  = (60,14,14,1)  最後の一人は色2か色3（主計算の式と同じ緩め方）
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from e2_instance import cnf, write_cnf
LAYOUT = {'flat': (59, 13, 14, 1), 'relax': (59, 12, 12, 4), 'e1414': (59, 14, 14, 0), 'e1315': (59, 13, 15, 0),
          'd60': (60, 14, 15, 0), 'd60c': (60, 14, 14, 1)}

def domains15(Xt, Yt, St, root, p, q, layout, wtab=None, drop=(0, 0, 0)):
    a, b = size(Xt), size(Yt); nS = size(St)
    assert a == b == nS == 15
    if layout == 'core':
        # 核だけの式：r, X の15人, Y の15人, s, T の中で r から色3の人（4人か5人）。Z・W の残りの人は置かない。
        # Z・W の人数も全体の人数も使わない（どの人数の塗り方でも、この部分はそのまま含まれる）。
        nW = sum(1 for i in range(nS) if table(St, 2)[root][i] == 3)
        n, gz, gw, nrest = 32 + nW, 1, nW, 0
    else:
        n, gz, gw, nrest = LAYOUT[layout]
    assert 1 + a + b + gz + gw + nrest == n
    gz -= drop[0]; gw -= drop[1]; nrest -= drop[2]; n -= sum(drop)      # drop は対照用（本番は (0,0,0)）
    X = table(Xt, 0); Y = table(Yt, 1); S = table(St, 2)
    s = 1 + a + b
    dom = {}
    def restrict(x, y, cols):
        key = (min(x, y), max(x, y)); assert x != y
        dom[key] = dom.get(key, frozenset(range(4))) & frozenset(cols)
        assert dom[key], ('empty', key)
    zs = list(range(s, s + gz)); ws = list(range(s + gz, s + gz + gw)); rest = list(range(s + gz + gw, n))
    assert len(rest) == nrest
    for i in range(a): restrict(0, 1 + i, {0})
    for j in range(b): restrict(0, 1 + a + j, {1})
    for z in zs: restrict(0, z, {2})
    for w in ws: restrict(0, w, {3})
    for v in rest: restrict(0, v, {2, 3})
    for i, j in combinations(range(a), 2): restrict(1 + i, 1 + j, {X[i][j]})
    for i, j in combinations(range(b), 2): restrict(1 + a + i, 1 + a + j, {Y[i][j]})
    P = [i for i in range(nS) if S[root][i] == 0]; Q = [i for i in range(nS) if S[root][i] == 1]; Wn = [i for i in range(nS) if S[root][i] == 3]
    assert sorted((len(P), len(Q), len(Wn))) == [4, 5, 5] and len(p) == len(P) and len(q) == len(Q)
    assert gw >= len(Wn)
    place = {root: 0}
    for k in range(len(P)): place[P[k]] = 1 + p[k]
    for k in range(len(Q)): place[Q[k]] = 1 + a + q[k]
    for k in range(len(Wn)): place[Wn[k]] = ws[k]
    assert len(place) == nS and len(set(place.values())) == nS
    for i, j in combinations(range(nS), 2): restrict(place[i], place[j], {S[i][j]})
    members = set(place.values())
    for v in range(n):
        if v == s: continue
        restrict(s, v, {2} if v in members else {0, 1, 3})
    wfree = ws[len(Wn):]
    if wtab is not None:
        lab, w = wtab
        assert size(lab) == gw == 15 and len(w) == len(Wn)
        Wt = table(lab, 3)
        order = list(w) + [u for u in range(gw) if u not in w]
        for i, j in combinations(range(gw), 2): restrict(ws[i], ws[j], {Wt[order[i]][order[j]]})
        wfree = []
    zfree = zs[1:]
    return dom, {'s': s, 'zs': zs, 'ws': ws, 'rest': rest, 'classes': [zfree, wfree, rest], 'zfree': zfree, 'n': n,
                 'type': 'W4' if len(Wn) == 4 else ('X4' if len(P) == 4 else 'Y4'), 'members': sorted(members)}

def wtab_choices15(St, root):
    """W が15人のとき：W の表の型と、T の中で r から色3の人たちの置き方を、W の表の自己同型で割ったもの。"""
    S = table(St, 2)
    Wn = [i for i in range(15) if S[root][i] == 3]
    out = []
    for lab in ['U-', 'T-']:
        Wt = table(lab, 3)
        Emb = embeddings(sub(S, Wn), Wt)
        A = isos(Wt, Wt)
        seen = set()
        for e in Emb:
            if e in seen: continue
            orb = {tuple(g[x] for x in e) for g in A}
            seen |= orb
            out.append((lab, min(orb)))
    return out
