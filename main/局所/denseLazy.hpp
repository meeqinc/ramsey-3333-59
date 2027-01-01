// Called after fixing an image of the first row's five neighbours
// in its colour-1 table. A row outside the five can be deferred
// until two of its colour-1 neighbours have been assigned.
#ifdef ARC_PAIR
#include "denseArc.hpp"
#endif
struct PieceDomain{
    struct Block {int b;u64 mask;};
    vector<Block> v;
    int pop;
    void reset(){v.clear();pop=0;}
    void add(int b,u64 a){
        if(a){v.push_back({b,a});pop+=__builtin_popcountll(a);}
    }
    void start(const Opt&x,int b){
        reset();for(int i=b;i<banks;i++)add(i,x.t[i]);
        assert(pop==x.count);
    }
    bool filter(const PieceDomain&prev,const u64*ok){
        reset();
        for(auto p:prev.v)add(p.b,p.mask&ok[p.b]);
        return pop!=0;
    }
#ifdef CACHE_PATH
    // z is a non-neighbour of the first row x in colour 1. When t
    // is joined to both in colour 1, cache D_1(t) intersect D_c(x),
    // c=xz. A colouring contributes only indices >= the first index.
    struct Memo {int stamp=-1;vector<Block> part;};
    static inline vector<Memo> memo;
    static inline int stamp=0;
    static const vector<Block>&via(int minimum,int t,int d){
        auto &m=memo[2*t+d-2];
        if(m.stamp==stamp)return m.part;
        m.stamp=stamp;m.part.clear();
        auto *A=bits(t,1),*C=bits(minimum,d);
        int start=minimum>>6;
        u64 mask=~u64(0)<<(minimum&63);
#ifdef ARC_PAIR
        const auto *f=rd[t].p;
        u64 choice=f?f->partner[d-2][ArcTable::hashOf(rd[minimum].code&f->am)]:~u64(0);
#endif
        for(int j=start;j<banks;j++){
            u64 v=A[j]&C[j];if(j==start)v&=mask;
            if(!v)continue;
#ifdef ARC_PAIR
            if(f)for(u64 r=v;r;r&=r-1){
                int i=j*64+__builtin_ctzll(r);
                if(!(choice>>ArcTable::hashOf(rd[i].code&f->am)&1))v^=r&-r;
            }
#endif
            if(v)m.part.push_back({j,v});
        }
        return m.part;
    }
#endif
    bool activate(const Col&K,int h,Mask used,int minimum){
#ifdef ARC_PAIR
        ArcRule check;
        check.init(K,h,used);
#endif
        int b=minimum>>6;
        Mask neighbors=used&atX[h][1];assert(bc(neighbors)>=2);
#ifdef CACHE_PATH
        int x=chain[0];
        if(Mask t=(put[x]==minimum)?(neighbors&atX[x][1]):0){
            int u=first(t),d=K.a[x][h];
            assert(d==2||d==3);
            const auto&store=via(minimum,put[u],d);
            const u64 *masks[16];int k=0;
            int w=first(neighbors^(1u<<u));
            masks[k++]=bits(put[w],1);
            for(Mask addl=used^(1u<<u)^(1u<<w)^(1u<<x);addl;addl&=addl-1){
                int z=first(addl);
                masks[k++]=bits(put[z],K.a[h][z]);
            }
            reset();
            for(auto p:store){
                int j=p.b;
                u64 v=p.mask&masks[0][j];
                if(!v)continue;
                for(int i=1;i<k&&v;i++)v&=masks[i][j];
#ifdef ARC_PAIR
                for(u64 r=v;r;r&=r-1)if(!check.pass(j*64+__builtin_ctzll(r)))v^=r&-r;
#endif
                add(j,v);
            }
            return pop!=0;
        }
#endif
        const u64 *a=bits(put[first(neighbors)],1);
        const u64 *c=bits(put[first(neighbors&(neighbors-1))],1);
        Mask test=used^(1u<<first(neighbors))^(1u<<first(neighbors&(neighbors-1)));
        const u64 *more[16];int n=0;
        for(;test;test&=test-1){
            int x=first(test);
            more[n++]=bits(put[x],K.a[h][x]);
        }
        reset();
        u64 tail=~u64(0)<<(minimum&63);
        for(int j=b;j<banks;j++){
            u64 v=a[j]&c[j];
            if(j==b)v&=tail;
            if(!v)continue;
            for(int w=0;w<n&&v;w++)v&=more[w][j];
#ifdef ARC_PAIR
            for(u64 t=v;t;t&=t-1)if(!check.pass(j*64+__builtin_ctzll(t)))v^=t&-t;
#endif
            add(j,v);
        }
        return pop!=0;
    }
};
PieceDomain restD[17][16];
int lazy(const Col&K,int d,Mask todo,Mask ready,int minimum){
    ++steps[d];
    if(++nodes>limit)return -1;
    if(!todo)return 1;
    assert(ready);
    int x=first(ready);
    for(Mask v=ready;v;v&=v-1){
        int y=first(v);
        if(restD[d][y].pop<restD[d][x].pop)x=y;
    }
    Mask left=todo^(1u<<x);
    Mask old=ready^(1u<<x);
    Mask fresh=0;
    for(Mask v=(left^old)&atX[x][1];v;v&=v-1){
        int z=first(v);
        if(bc(atX[z][1]&(65535^left))>=2)fresh|=1u<<z;
    }
    int a[16],m=0;
    for(Mask v=old;v;v&=v-1)a[m++]=first(v);
    sort(a,a+m,[&](int r,int s){
        return restD[d][r].pop*(K.a[x][r]==1?1:4)<restD[d][s].pop*(K.a[x][s]==1?1:4);
    });
    for(auto p:restD[d][x].v)for(u64 v=p.mask;v;v&=v-1){
        int i=p.b*64+__builtin_ctzll(v);
        ++links;
        bool ok=true;
        for(int t=0;t<m;t++){
            int y=a[t];
            if(!restD[d+1][y].filter(restD[d][y],bits(i,K.a[x][y]))){ok=false;break;}
        }
        if(!ok)continue;
        if(!update(K,d,x,i)||!sideCheck(d,x,i,left))continue;
        for(Mask w=fresh;w;w&=w-1){
            int h=first(w);
            if(!restD[d+1][h].activate(K,h,65535^left,minimum)){ok=false;break;}
        }
        if(!ok)continue;
        if(left)assert(old|fresh);
        int res=lazy(K,d+1,left,old|fresh,minimum);
        if(res)return res;
    }
    return 0;
}
