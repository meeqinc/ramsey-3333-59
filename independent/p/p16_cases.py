# p: enumerates the placements. (Comments below are in Japanese; see README.md.)
# P16（r の色0が16人・ほかは14人ずつ、s は r の色2の相手で、s の色2も16人）の場合を、文章の定義から自前で作る。
#   X=N0(r)（16人の表、色1,2,3）、T=N2(s)（16人の表、色0,1,3。r を含む）、Y=N1(r)（14人の表、色0,2,3）。A=X∩T, D=Y∩T, E=W∩T は各5人。
import sys, json, os
from itertools import combinations, permutations
S=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','tables','')
def tab16(fn, cols):
    L=[l.strip() for l in open(S+fn) if len(l.strip())>=16]
    return [[-1 if i==j else cols[int(L[i][j])-B] for j in range(16)] for i in range(16)]
B=min(int(c) for i,l in enumerate(open(S+'U.txt')) if len(l.strip())>=16 for j,c in enumerate(l.strip()[:16]) if i!=j)
def maps(P, M, fixed=()):          # P の並びを、色を保って M に入れる方法すべて
    k=len(P); n=len(M); out=[]; f=list(fixed)
    for a in range(len(f)):
        for b in range(a):
            if P[a][b]!=M[f[a]][f[b]]: return out
    def rec():
        a=len(f)
        if a==k: out.append(tuple(f)); return
        for v in range(n):
            if v not in f and all(M[v][f[b]]==P[a][b] for b in range(a)): f.append(v); rec(); f.pop()
    rec(); return out
def sub(M,I): return [[M[a][b] for b in I] for a in I]
X={k:tab16('%s.txt'%k,[1,2,3]) for k in 'UT'}; T={k:tab16('%s.txt'%k,[0,1,3]) for k in 'UT'}
if __name__=='__main__':
    over=[]
    for tx in 'UT':
        AX=maps(X[tx],X[tx])
        for tt in 'UT':
            M=T[tt]; r=0; N={c:[v for v in range(16) if v!=r and M[r][v]==c] for c in (0,1,3)}
            # D は色0の五角形の順に並べる
            D=N[1]; cyc=[D[0]]
            while len(cyc)<5: cyc.append(next(v for v in D if v not in cyc and M[cyc[-1]][v]==0))
            Ar=[g for g in maps(M,M) if g[r]==r]; emb=maps(sub(M,N[0]),X[tx]); seen=set()
            for e in emb:
                if e in seen: continue
                orb=set(); K=set()
                for g in Ar:
                    pos=[N[0].index(g[v]) for v in N[0]]
                    for h in AX:
                        e2=[0]*5
                        for i in range(5): e2[pos[i]]=h[e[i]]
                        orb.add(tuple(e2))
                        if tuple(e2)==e: K.add(tuple(cyc.index(g[v]) for v in cyc))
                seen|=orb; over.append(dict(X=tx,T=tt,A=list(e),NA=N[0],D=cyc,E=N[3],K=sorted(K),orb=len(orb)))
            print(tx,tt,'入れ方',len(emb),'Aut(T)r',len(Ar),[ (o['orb'],len(o['K'])) for o in over if o['X']==tx and o['T']==tt])
    pent=[[ -1 if i==j else (0 if (i-j)%5 in (1,4) else 3) for j in range(5)] for i in range(5)]
    place=[]; tot=0
    for l in open(S+'tables14.txt'):
        w=l.split()[-1]
        if len(w)!=91: continue
        place.append(w)
    tabs=place; place=[]
    # 91文字は上三角。並びの向き（行ごとか列ごとか）は、単色三角形がないほうを取る
    def dec(w,mode):
        M=[[-1]*14 for _ in range(14)]; k=0
        prs=[(i,j) for i in range(14) for j in range(i+1,14)] if mode==0 else [(i,j) for j in range(14) for i in range(j)]
        for i,j in prs: M[i][j]=M[j][i]=[0,2,3][int(w[k])]; k+=1
        return M
    def tf(M): return not any(M[a][b]==M[a][c]==M[b][c] for a,b,c in combinations(range(14),3))
    mode=[m for m in (0,1) if all(tf(dec(w,m)) for w in tabs[:50])]; print('表',len(tabs),'向き',mode)
    for t,w in enumerate(tabs):
        M=dec(w,mode[0]); assert tf(M)
        emb=maps(pent,M); tot+=len(emb); Au=maps(M,M); seen=set()
        for e in emb:
            if e in seen: continue
            orb={tuple(g[v] for v in e) for g in Au}; seen|=orb; place.append((t,e,orb))
    print('五角形の入れ方 延べ',tot,'自己同型で割って',len(place))
    cases=[]
    for o,ov in enumerate(over):
        K=ov['K']; n=0
        idx={(t,e):i for i,(t,_,orb) in enumerate(place) for e in orb}; done=set()
        for i,(t,e,orb) in enumerate(place):
            if i in done: continue
            for k in K: done.add(idx[(t,tuple(e[k[j]] for j in range(5)))])
            cases.append((o,t,e)); n+=1
        print('重ね方',o,ov['X'],ov['T'],'K',len(K),'場合',n)
    print('合計',len(cases)); json.dump(dict(over=over,tabs=[dec(w,mode[0]) for w in tabs],cases=cases),open('cases.json','w'))
