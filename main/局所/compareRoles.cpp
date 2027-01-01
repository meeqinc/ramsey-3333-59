// Verify all support/role/signature flags of pair15.cpp. The reference
// is MixedKeys.cached in Lean. No query-based sampling, including for
// multi-valued signatures which cannot occur in the final rectangle.
#define main legacyPairMain
#include "pair15.cpp"
#undef main
#include <set>
static uint32_t read32(){
    uint32_t v=0;
    for(int i=0;i<4;i++){
        int x=getchar();assert(x!=EOF);v|=uint32_t(x)<<(8*i);
    }
    return v;
}
int main(){
    for(int id=0;id<2;id++){
        int n=read32(),h=read32(),num=read32();
        assert(n==NC&&h==id);
        auto&A=AT[id];
        A.X.set(id,0);A.Y.set(id,1);A.roles();
        for(int j=0;j<NC;j++)A.rule[j].fill(A.Y,j,0);
        Row v;
        A.enumerate(v,0,0);
        Projector P(A.Y);
        set<unsigned> todo;
        for(const auto &w:A.w)todo.insert(w.domain[1]);
        assert(int(todo.size())==num);
        long long total[3]{},tests=0,requests=0;
        for(int a=0;a<num;a++){
            unsigned s=read32(),cnt=read32();
            assert(todo.erase(s)==1);
            P.fill(s);
            int power=1;
            for(int j=0;j<P.len;j++)power*=3;
            vector<unsigned char> got(power);
            for(unsigned i=0;i<cnt;i++){
                uint32_t z=read32();
                int k=z/4,r=z%4;
                assert(k<power&&r<3&&!(got[k]>>r&1));
                got[k]|=1<<r;total[r]++;
            }
            for(int r=0;r<3;r++)for(int k=0;k<power;k++){
                assert((P.code[r][k]==P.stamp)==bool(got[k]>>r&1));
                tests++;
            }
            for(const auto &w:A.w){
                int k=0;
                for(int i=0;i<NC;i++)if((s>>i)&1){
                    auto c=w.v[i];if(c==1){k=-1;break;}k=3*k+(c?c-1:0);
                }
                assert(P.flags(w.v)==(k<0?0:got[k]));requests++;
            }
        }
        assert(todo.empty());
        printf("width %d %c rows %zu supports %d entries %lld endpoint %lld interior %lld cycle %lld queries %lld\n",
            NC,"UT"[id],A.w.size(),num,tests,total[0],total[1],total[2],requests);
        fflush(stdout);
    }
    assert(getchar()==EOF&&!ferror(stdin));
    puts("PASS all roles");
}
