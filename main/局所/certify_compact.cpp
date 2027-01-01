// Generate a binary LRAT stream for ChoiceCheck compact.
// The verifier recomputes the compressed formula in Lean.
#ifdef NDEBUG
#error assertions required
#endif
#include <cadical.hpp>
#include <cassert>
#include <vector>
#include <cstdio>
struct Proof {
    CaDiCaL::Solver solver;
    Proof(){
        assert(solver.set("quiet",1) && solver.set("lrat",1) && solver.set("binary",1));
        assert(solver.set("factor",0) && solver.trace_proof(stdout,"pipe.lrat"));
    }
    void given(const std::vector<int>&v){for(int i:v)solver.add(i);solver.add(0);}
};
#define CERTIFY_COMPACT
#include "direct59.cpp"
int main(){
    unsigned long long id;int n,k;
    assert(scanf("%llu%d%d",&id,&n,&k)==3);
    Graph g(n);
    while(k--){int x,y,m;assert(scanf("%d%d%d",&x,&y,&m)==3);g.restrictEdge(x,y,m);}
    g.propagate();Proof p;
    assert(p.solver.set("stabilizeonly",1));
    Encode e{g,p,9};e.build();e.choices();
    int status=p.solver.solve();
    p.solver.close_proof_trace();
    assert(fflush(stdout)==0&&!ferror(stdout));
    return status==20?0:1;
}
