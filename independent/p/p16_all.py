# p: writes one formula per group of placements and calls the solver. (Comments below are in Japanese; see README.md.)
# P16 の1件（または、Y の置き方の組）を式にして CaDiCaL で解く。頂点: r=0, X=1..16, Y=17..30, s=31, Z の残り=32..44, W=45..58（先頭5人が E）
import sys, json, subprocess, time, os, random
from itertools import combinations
from p16_cases import X, T
J=json.load(open('cases.json')); over,tabs,cases=J['over'],J['tabs'],J['cases']; n=59
def dom_of(o,ys):
    ov=over[o]; D=[[0b1111]*n for _ in range(n)]
    def put(a,b,m):
        D[a][b]&=m; D[b][a]=D[a][b]; assert D[a][b],(a,b)
    for v in range(1,17): put(0,v,1)
    for v in range(17,31): put(0,v,2)
    for v in range(31,45): put(0,v,4)
    for v in range(45,59): put(0,v,8)
    for i,j in combinations(range(16),2): put(1+i,1+j,1<<X[ov['X']][i][j])
    U=[[0]*14 for _ in range(14)]; vecs=[]
    for t,e in ys:                       # Y の並びは D の5人を先頭に、残りは s に関係なく決まった順
        od=list(e)+sorted((v for v in range(14) if v not in e),key=lambda v:([tabs[t][v][d] for d in e],v)); M=tabs[t]
        V=[[M[a][b] for b in od] for a in od]; vecs.append(V)
        for i,j in combinations(range(14),2): U[i][j]|=1<<V[i][j]
    for i,j in combinations(range(14),2): put(17+i,17+j,U[i][j])
    M=T[ov['T']]; pl={0:0}
    for a,v in enumerate(ov['NA']): pl[v]=1+ov['A'][a]
    for a,v in enumerate(ov['D']): pl[v]=17+a
    for a,v in enumerate(ov['E']): pl[v]=45+a
    for a,b in combinations(range(16),2): put(pl[a],pl[b],1<<M[a][b])
    mem=set(pl.values()); assert len(mem)==16
    for v in range(n):
        if v!=31: put(31,v,4 if v in mem else 0b1011)
    for i,j in combinations(range(31,45),2): put(i,j,0b1011)
    for i,j in combinations(range(45,59),2): put(i,j,0b0111)
    return D,vecs
def cnf(D,vecs,anc=0):
    var={}; C=[]
    def L(x,y,c):
        k=(min(x,y),max(x,y),c)
        if k not in var: var[k]=len(var)+1
        return var[k]
    cs=[[[c for c in range(4) if D[x][y]>>c&1] if x!=y else [] for y in range(n)] for x in range(n)]
    for x,y in combinations(range(n),2):
        C.append([L(x,y,c) for c in cs[x][y]])
        for a,b in combinations(cs[x][y],2): C.append([-L(x,y,a),-L(x,y,b)])
    for x,y,z in combinations(range(n),3):
        for c in range(4):
            if D[x][y]&D[x][z]&D[y][z]>>0 and D[x][y]>>c&1 and D[x][z]>>c&1 and D[y][z]>>c&1: C.append([-L(x,y,c),-L(x,z,c),-L(y,z,c)])
    def order(v,cl):                     # 名前の付け替えができる人を、v からの色の順に並べる。v と同じ面の中なので同じ色は5人まで
        for a,b in zip(cl,cl[1:]):
            for p in cs[v][a]:
                for q in cs[v][b]:
                    if p>q: C.append([-L(v,a,p),-L(v,b,q)])
        for i in range(len(cl)-5):
            for c in set(cs[v][cl[i]])&set(cs[v][cl[i+5]]): C.append([-L(v,cl[i],c),-L(v,cl[i+5],c)])
    order(31,list(range(32,45))); order(45+anc,list(range(50,59)))
    if len(vecs)>1:
        nx=len(var); sel=[nx+1+i for i in range(len(vecs))]
        for i in range(len(vecs)): var[('sel',i)]=nx+1+i
        C.append(sel)
        for i,V in enumerate(vecs):
            for a,b in combinations(range(14),2):
                if len(cs[17+a][17+b])>1: C.append([-sel[i],L(17+a,17+b,V[a][b])])
    return len(var),C
def solve(o,ys,sec,anc=0):
    D,ve=dom_of(o,ys); nv,C=cnf(D,ve,anc); f='tmp_%d.cnf'%os.getpid()
    with open(f,'w') as h: h.write('p cnf %d %d\n'%(nv,len(C))+''.join(' '.join(map(str,c))+' 0\n' for c in C))
    t=time.time(); r=subprocess.run(['nice','-n','10',os.environ.get('CADICAL','cadical'),'-q','-n','-t',str(sec),f],capture_output=True).returncode; os.remove(f)
    return {20:'不可',10:'解あり',0:'未決'}.get(r,str(r)),time.time()-t
def grouped(k):                          # 残り9人それぞれの「D への色の並び」の先頭 k 文字が、そろって同じ置き方を1組にする
    G={}
    for o,t,e in cases:
        if o==5: continue                 # 5番は色1・3の交換で3番に移る
        M=tabs[t]; rest=sorted([M[v][d] for d in e] for v in range(14) if v not in e); G.setdefault((o,tuple(tuple(r[:k]) for r in rest)),[]).append((t,e))
    return G

# 全件：p16_all.py 台帳 秒 担当 本数 重ね方(例 0123 または 4) [基準の人]。台帳に済んだ組があれば飛ばす。組の番号は grouped(4) を並べた順
if __name__=='__main__':
    led,sec,part,parts,ovs=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),set(map(int,sys.argv[5])); anc=int(sys.argv[6]) if len(sys.argv)>6 else 0
    G=grouped(4); ks=sorted(G); assert len(ks)==19863 and sum(map(len,G.values()))==115129
    done={int(l.split('\t')[0]) for l in open(led)} if os.path.exists(led) else set()
    for i,q in enumerate(ks):
        if q[0] in ovs and i%parts==part and i not in done:
            v,s=solve(q[0],G[q],sec,anc)
            with open(led,'a') as h: h.write('%d\t%d\t%d\t%d\t%s\t%.1f\n'%(i,q[0],len(G[q]),anc,v,s))
            if v=='解あり': print('解あり',i,q,flush=True)
