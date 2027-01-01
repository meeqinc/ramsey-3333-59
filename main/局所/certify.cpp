// Read a single domain table, solve its compressed triangle formula, send
// a binary LRAT stream to Std's independent checker. No shared checker code.
#ifdef NDEBUG
#error assertions required
#endif
#include <cadical.hpp>
#include <algorithm>
#include <cassert>
#include <vector>
#include <cstdio>
#include <cstdlib>
using namespace std;
struct Proof {
    CaDiCaL::Solver s;
    Proof(){
        assert(s.set("quiet",1) && s.set("lrat",1) && s.set("binary",1) && s.set("factor",0));
        assert(s.trace_proof(stdout,"pipe.lrat"));
    }
    void given(const vector<int>&v){for(int i:v) s.add(i);s.add(0);}
};
#include "graph.hpp"
int main(int argc,char**argv){
    unsigned long long id;int n,k;
    assert(scanf("%llu%d%d",&id,&n,&k)==3);
    Graph G(n);
    for(int i=0;i<k;i++){
        int x,y,m;assert(scanf("%d%d%d",&x,&y,&m)==3);
        G.restrictEdge(x,y,m);
    }
    G.propagate();Proof pr;
    if(argc>1)assert(pr.s.set("seed",atoi(argv[1])));
    G.build(pr);
    int result=pr.s.solve();
    pr.s.close_proof_trace();
    assert(fflush(stdout)==0 && !ferror(stdout));
    return result==20?0:1;
}
