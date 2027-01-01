// Verify the raw three bits used in pair15.cpp, before projecting
// short rows. All orderings of rows and both lengths are included.
// Input is the output of bankexport --all with the two chart numbers.
#define main legacyPairMain
#include "pair15.cpp"
#undef main
#include <set>
static uint32_t read32() {
    uint32_t value=0;
    for(int i=0;i<4;i++){int c=getchar();assert(c!=EOF);value|=uint32_t(c)<<(8*i);}
    return value;
}
int main(){
    assert(read32()==2);
    set<int> seen;
    long long pairs=0,bits=0;
    for(int k=0;k<2;k++){
        int chart=read32(),n=read32();
        int y=chart-(NC==15?651:653);
        assert((y==0||y==1)&&seen.insert(y).second);
        auto &A=AT[y];A.X.set(y,0);A.Y.set(y,1);A.roles();
        for(int j=0;j<NC;++j)A.rule[j].fill(A.Y,j,0);
        Row v;A.enumerate(v,0,0);
        assert(n>0&&n==int(A.w.size()));
        vector<const Atom*> words;
        set<int> used;
        int zero[2]{};
        for(int i=0;i<n;i++){
            Code word=read32(),key=0;
            for(int j=0;j<NC;j++){key=4*key+(word&3);word>>=2;}
            assert(word==0);
            int pos=A.lookup.at(key);
            assert(used.insert(pos).second);
            auto& W=A.w.at(pos);
            for(int j=0;j<NC;j++)assert(((key>>(2*j))&3)==unsigned(W.v[j]));
            words.push_back(&W);
            int z=__builtin_popcount(W.domain[0]);assert(z==4||z==5);zero[z-4]++;
        }
        long long ok[3]{};
        vector<uint32_t> mask[3];
        for(auto&q:mask)q.resize((n+31)/32);
        for(int i=0;i<n;i++){
            for(auto&q:mask)for(auto&x:q)x=read32();
            for(int j=0;j<n;j+=32){
                uint32_t got[3]{};
                for(int t=j;t<min(j+32,n);t++){
                    const unsigned b=A.arc(*words[i],*words[t]);
                    assert((b&~14u)==0);
                    for(int c=0;c<3;c++)got[c]|=((b>>(c+1))&1)<<(t-j);
                }
                for(int c=0;c<3;c++){
                    assert(mask[c][j>>5]==got[c]);
                    ok[c]+=__builtin_popcount(got[c]);
                }
            }
        }
        printf("chart %d length %d short %d long %d pairs %lld one %lld two %lld three %lld\n",
            chart,NC,zero[0],zero[1],1LL*n*n,ok[0],ok[1],ok[2]);
        fflush(stdout);
        pairs+=1LL*n*n;bits+=ok[0]+ok[1]+ok[2];
    }
    assert(getchar()==EOF&&!ferror(stdin)&&seen.size()==2);
    printf("PASS width %d pairs %lld bits %lld set %lld\n",NC,pairs,3*pairs,bits);
}
