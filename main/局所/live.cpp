// Same formula construction, distinct streaming proof checker.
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
    uint64_t id;int n,k;
    while(scanf("%llu%d%d",&id,&n,&k)==3){
        double start=clock();
        Graph G(n);
        for(int i=0;i<k;i++){int x,y,m;assert(scanf("%d%d%d",&x,&y,&m)==3);G.restrictEdge(x,y,m);}
        G.propagate();
        Proof pr;
        if(argc>=3)assert(pr.solver.set("seed",atoi(argv[2])));
        G.build(pr);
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
