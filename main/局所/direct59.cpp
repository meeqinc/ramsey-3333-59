// Focused trials on the same prescribed triangle problem as live.cpp.
// Edge domains of size two are encoded by the two signs of a variable
// if flag 1 is set. With flag 2 also suppress multiple colours explicitly.
#include <array>
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdlib>
#include <cstdio>
#include <ctime>
#include <cstdint>
#include <cadical.hpp>
using namespace std;
#ifndef CERTIFY_COMPACT
#include "live.hpp"
#endif
#include "graph.hpp"
struct Encode{
    Graph &g;
    Proof &p;
    int flags;
    int vars[mx][mx][4]{},last=0;
    int get(int a,int b,int c)const{
        int z=vars[max(a,b)][min(a,b)][c];
        assert(z);return z;
    }
    void build(){
        for(int x=0;x<g.n;x++)for(int y=0;y<x;y++){
            int d=g.mask[x][y],k=__builtin_popcount(d);
            if(k==1)continue;
            if(k==2&&(flags&1)){
                int r=++last,c=__builtin_ctz(d);
                vars[x][y][c]=r;
                vars[x][y][__builtin_ctz(d^(1<<c))]=-r;
            }else{
                vector<int> v;
                for(int c=0;c<4;c++)if(d>>c&1){
                    int r=++last;
                    vars[x][y][c]=r;
                    if(flags&2)for(int t:v)p.given({-r,-t});
                    v.push_back(r);
                }
                p.given(v);
            }
        }
        for(int x=0;x<g.n;x++)for(int y=0;y<x;y++)for(int z=0;z<y;z++){
            int d=g.mask[x][y]&g.mask[x][z]&g.mask[y][z];
            for(int c=0;c<4;c++)if(d>>c&1){
                vector<int> cl;
                if(g.mask[x][y]!=(1<<c))cl.push_back(-get(x,y,c));
                if(g.mask[x][z]!=(1<<c))cl.push_back(-get(x,z,c));
                if(g.mask[y][z]!=(1<<c))cl.push_back(-get(y,z,c));
                assert(cl.size()>=2);
                p.given(cl);
            }
        }
    }
    void choices(){
        auto add=[&](const vector<int>&v){
            assert(!v.empty());
            if(v.size()>=2){p.given(v);return;}
            int x=++last;
            p.given({v.front(),x});p.given({v.front(),-x});
        };
        int groups;assert(scanf("%d",&groups)==1&&groups>=0);
        while(groups--){
            int count;assert(scanf("%d",&count)==1&&count>0);
            vector<int> dis;
            while(count--){
                int m;assert(scanf("%d",&m)==1&&m>0);
                int d=++last;dis.push_back(d);
                while(m--){
                    int x,y,c;
                    assert(scanf("%d%d%d",&x,&y,&c)==3&&x>=0&&y>=0&&x<g.n&&y<g.n&&x!=y&&c>=0&&c<4);
                    if(!(g.mask[x][y]>>c&1))add({-d});
                    else if(g.mask[x][y]!=(1<<c))add({-d,get(x,y,c)});
                }
            }
            add(dis);
        }
    }
};
#ifndef CERTIFY_COMPACT
int main(int argc,char**argv){
    assert(argc==3);
    int cap=atoi(argv[1]),flags=atoi(argv[2]);
    unsigned long long id;
    int n,k;
    while(scanf("%llu%d%d",&id,&n,&k)==3){
        double begin=clock();
        Graph g(n);
        while(k--){
            int x,y,m;assert(scanf("%d%d%d",&x,&y,&m)==3);
            g.restrictEdge(x,y,m);
        }
        g.propagate();
        Proof p;
        auto&s=p.solver;
        if(flags&4)assert(s.set("stabilize",0));
        if(flags&8)assert(s.set("stabilizeonly",1));
        if(flags&16)assert(s.set("phase",0));
        if(flags&32)assert(s.set("inprocessing",0));
        if(flags&64)assert(s.set("restartint",20));
        if(flags&128)assert(s.set("walk",0));
        if(flags&256)assert(s.configure("unsat"));
        Encode e{g,p,flags};
        e.build();e.choices();
        s.limit("conflicts",cap);
        int result=s.solve();
        p.finish();
        assert(result!=20||p.empty);
        auto c=s.get_statistic_value("conflicts");
        double end=(clock()-begin)/CLOCKS_PER_SEC;
        printf("%llu %d %lld %zu %zu %.3f %.3f\n",id,result,(long long)c,p.bytes,p.learned,end,end);
        fflush(stdout);
    }
    return 0;
}
#endif
