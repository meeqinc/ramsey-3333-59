// The multiset of complete ordered five labels, before projection
// onto single rows and pairs. Include supports with no placements.
#define AS_COMMON_LIB
#include "commonRows.cpp"
#include "denseProfiles.hpp"
uint32_t pull32(){
    uint32_t v=0;
    for(int a=0;a<4;++a){
        int c=getchar();assert(c>=0);v|=uint32_t(c)<<(a*8);
    }
    return v;
}
int main(int argc,char**argv){
    dense::prepareBase();
    unsigned nTables=pull32();
    assert(nTables>0&&nTables<=332);
    assert((argc==1&&nTables==332)||(argc==2&&int(nTables)==atoi(argv[1])));
    set<unsigned> seen;
    long long placements=0,supports=0,zero=0;
    for(unsigned i=0;i<nTables;++i){
        unsigned y=pull32(),n=pull32();
        assert(y<651&&seen.insert(y).second);
        dense::rows(y,false);
        assert(n==dense::dictionary.size());
        set<unsigned> done;
        long long here=0;
        for(unsigned j=0;j<n;j++){
            unsigned s=pull32(),cnt=pull32();
            assert(s<16384&&done.insert(s).second);
            auto it=dense::dictionary.find(s);assert(it!=dense::dictionary.end());
            auto cpp=it->second.allowed;
            assert(cnt==cpp.size());
            vector<dense::Label> lean(cnt);
            for(auto &v:lean)for(auto &a:v){a=pull32();assert((a&~dense::bothBits(s))==0);}
            sort(lean.begin(),lean.end());sort(cpp.begin(),cpp.end());
            assert(lean==cpp);
            here+=cnt;zero+=cnt==0;
        }
        placements+=here;supports+=n;
        printf("chart %u supports %u placements %lld\n",y,n,here);fflush(stdout);
    }
    assert(getchar()==EOF&&!ferror(stdin));
    if(nTables==332)assert(supports==1470630&&placements==67089212);
    printf("PASS %u charts %lld supports %lld empty %lld placements %lld labels\n",nTables,supports,zero,placements,placements*5);
}
