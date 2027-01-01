// Verify that every five-column pattern query comes from an ordered
// pattern on an actual row. Compare the two-, three-, four- and five-
// row keys with the 14-only calculation in MixedTickets.lean.
#define main legacyPairMain
#include "pair15.cpp"
#undef main
#define FIVE_MORE
#include "longPair.hpp"
#include <set>
static uint64_t read64(){
    uint64_t v=0;
    for(int i=0;i<8;i++){int c=getchar();assert(c!=EOF);v|=uint64_t(c)<<(8*i);}
    return v;
}
int main(int argc,char**argv){
    assert(argc==3);
    int id=atoi(argv[1]);assert(id==0||id==1);
    bool list=string(argv[2])=="list";
    assert(list||string(argv[2])=="check");
    auto&A=AT[id];
    A.X.set(id,0);A.Y.set(id,1);A.roles();
    for(int j=0;j<NC;j++)A.rule[j].fill(A.Y,j,0);
    Row v;A.enumerate(v,0,0);A.n=A.w.size();
    pairLow.init(A);
    int num=pairLow.pattern.size(),used=0;
    vector<int> example(num,-1);
    for(int i=0;i<A.n;i++){
        auto&r=A.w[i];
        int t=pairLow.which[i];
        bool applies=__builtin_popcount(r.domain[0])==5&&__builtin_popcount(r.domain[1])==5;
        assert((t>=0)==applies);
        if(!applies)continue;
        assert(t<num);
        auto&p=pairLow.seq[i];
        unsigned m=0;
        for(int j=0;j<5;j++){
            assert(0<=p[j]&&p[j]<NC);
            m|=1<<p[j];
            for(int k=0;k<j;k++)assert(A.Y.e[p[j]][p[k]]==pairLow.pattern[t].m[j][k]);
        }
        assert(m==r.domain[1]);
        if(example[t]<0)example[t]=i;
        used++;
    }
    uint64_t total[4]{},pins=0;
    for(int t=0;t<num;t++){
        int r=example[t];assert(r>=0);
        if(list){
            printf("sample %d %d %d",NC,id,t);
            for(auto j:pairLow.seq[r])printf(" %d",j);
            puts("");continue;
        }
        assert(read64()==NC&&read64()==unsigned(id)&&read64()==unsigned(t));
        for(auto j:pairLow.seq[r])assert(read64()==unsigned(j));
        auto&B=pairLow.pattern[t];
        unordered_set<uint64_t> pairs;
        for(int i=0;i<243;i++)for(int j=0;j<243;j++){
            assert(!(B.both[i][j]&~13u));
            for(int c:{0,2,3})if(B.both[i][j]>>c&1)pairs.insert((i*256+j)*4+c);
        }
        uint64_t n=read64();pins+=n;
        for(int k=0;k<4;k++){
            auto &S=k?B.more[k-1]:pairs;
            uint64_t len=read64();
            if(len!=S.size())fprintf(stderr,"difference in case %d group %d Lean %llu C++ %zu\n",t,k+2,(unsigned long long)len,S.size());
            assert(len==S.size());total[k]+=len;
            for(uint64_t j=0;j<len;j++)assert(S.erase(read64())==1);
            assert(S.empty());
        }
        printf("case %d pins %llu passed\n",t,(unsigned long long)n);fflush(stdout);
    }
    if(!list){
        assert(getchar()==EOF&&!ferror(stdin));
        printf("PASS width %d %c active %d patterns %d pins %llu",NC,"UT"[id],used,num,(unsigned long long)pins);
        for(auto i:total)printf(" %llu",(unsigned long long)i);
        puts("");
    }
}
