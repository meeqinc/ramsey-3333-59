// Compare the actual packed C++ bit sets for each ordered pair and
// each colour with the certified construction in Slots.partners.
// Reindex rows by their full sequence of base-four digits. No hash.
#define AS_COMMON_LIB
#include "commonRows.cpp"
uint32_t take(){
    uint32_t a=0;
    for(int i=0;i<4;i++){int v=getchar();assert(v!=EOF);a|=uint32_t(v)<<(8*i);}
    return a;
}
int main(){
    read_tables();set<int> ids;
    int total=take();assert(total>0&&total<=655);
    long long pairs[3]{},rows[3]{},ones[3]{};
    for(int h=0;h<total;h++){
        int y=take(),l=take();assert(y>=0&&y<655&&ids.insert(y).second);
        Y=Ys[y];prepare();matrix();assert(l==n);
        map<uint32_t,int> id;
        for(int i=0;i<n;i++){
            uint32_t code=0;
            for(int j=0;j<Y.n;j++)code=4*code+colorY(i,j);
            assert(id.emplace(code,i).second);
        }
        vector<int> ix;
        for(int i=0;i<l;i++){
            auto v=take();ix.push_back(id.at(v));assert(id.erase(v)==1);
        }
        assert(id.empty());
        // Pretabulate the address and mask of each input bit.
        vector<int> where(l);
        vector<u64> mask(l);
        for(int j=0;j<l;j++){where[j]=ix[j]>>6;mask[j]=u64(1)<<(ix[j]&63);}
        long long count=0;
        for(int i=0;i<l;i++)for(int c=1;c<=3;c++){
            const auto*B=bits(ix[i],c);
            for(int j=0;j<l;j+=32){
                uint32_t v=0;
                for(int a=j;a<min(l,j+32);a++)
                    v|=uint32_t(bool(B[where[a]]&mask[a]))<<(a-j);
                uint32_t w=take();
                if(v!=w){fprintf(stderr,"DIFF %d %d %d %d %u %u\n",y,i,c,j,v,w);return 1;}
                count+=__builtin_popcount(v);
            }
        }
        int k=Y.n-14;pairs[k]+=1LL*n*n;rows[k]+=n;ones[k]+=count;
        printf("chart %d %d %lld %lld\n",y,n,1LL*n*n,count);fflush(stdout);
    }
    assert(getchar()==EOF&&!ferror(stdin));
    for(int i=0;i<3;i++)printf("total %d rows %lld pairs %lld bits %lld set %lld\n",i+14,rows[i],pairs[i],pairs[i]*3,ones[i]);
    printf("PASS %d charts\n",total);
}
