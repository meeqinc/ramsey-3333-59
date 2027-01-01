// Read a domain table with optional placements, solve its compressed triangle formula, send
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
    int result=pr.s.solve();
    pr.s.close_proof_trace();
    assert(fflush(stdout)==0 && !ferror(stdout));
    return result==20?0:1;
}
