// A disjunction of explicit extra placements is attached to the common triangle formula.
// Selectors need not be exclusive. Any actual graph choosing one option suffices.
#include <cassert>
#include <cadical.hpp>
#include <array>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <ctime>
#include <cstdint>
using namespace std;
#include "live.hpp"
#include "graph.hpp"
int main(int argc,char **argv){
    int cap=argc>=2?atoi(argv[1]):2000000;
    unsigned long long id;int n,k;
    while(scanf("%llu%d%d",&id,&n,&k)==3){
        double start=clock();
        Graph G(n);
        for(int i=0;i<k;i++){int x,y,m;assert(scanf("%d%d%d",&x,&y,&m)==3);G.restrictEdge(x,y,m);}
        G.propagate();
        Proof pr;
        if(argc>=3)assert(pr.solver.set("seed",atoi(argv[2])));
        G.build(pr);
        int last=2*n*(n-1),q;
        // A unit can trigger LRAT additions before input has ended.
        // Keep all input clauses of length >=2 by a fresh auxiliary variable.
        auto choice_clause=[&](const vector<int>&cl){
            assert(!cl.empty());
            if(cl.size()>1){pr.given(cl);return;}
            int d=++last;
            pr.given({cl[0],d});pr.given({cl[0],-d});
        };
        assert(scanf("%d",&q)==1);
        for(int w=0;w<q;w++){
            int t;assert(scanf("%d",&t)==1&&t>=1);
            vector<int>S;
            for(int a=0;a<t;a++){
                int l;assert(scanf("%d",&l)==1&&l>0);
                int v=++last;S.push_back(v);
                for(int j=0;j<l;j++){
                    int x,y,c;assert(scanf("%d%d%d",&x,&y,&c)==3);
                    assert(x!=y&&x>=0&&x<n&&y>=0&&y<n&&c>=0&&c<4);
                    int m=G.mask[x][y];
                    if(!(m&(1<<c)))choice_clause({-v});
                    else if(m!=(1<<c))pr.given({-v,G.var(x,y,c)});
                }
            }
            choice_clause(S);
        }
        auto&S=pr.solver;
        S.limit("conflicts",cap);int result=S.solve();
        pr.finish();
        auto c=S.get_statistic_value("conflicts");
        assert(result!=20||pr.empty);
        double done=(clock()-start)/CLOCKS_PER_SEC;
        printf("%llu %d %lld %zu %zu %.3f %.3f\n",id,result,(long long)c,pr.bytes,pr.learned,done,done);
        fflush(stdout);
    }
}
