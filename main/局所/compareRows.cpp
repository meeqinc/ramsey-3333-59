// Exact sorted comparison of the common rectangle word generator
// with Slots.rowList in Lean. Input is the output of rowexport.
#define AS_COMMON_LIB
#include "commonRows.cpp"
uint32_t read32(){
    uint32_t v=0;
    for(int i=0;i<4;++i){
        int c=getchar();assert(0<=c&&c<=255);v|=uint32_t(c)<<(8*i);
    }
    return v;
}
int main(){
    read_tables();
    int total=read32();assert(total>0&&total<=655);
    set<int> keys;long long nums[3][2]{};
    for(int a=0;a<total;a++){
        int y=read32(),m=read32();
        assert(y>=0&&y<655&&keys.insert(y).second);
        Y=Ys[y];assert(Y.n==m);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)assert(getchar()==Y.a[i][j]);
        prepare();R.clear();build(0,0);
        int l=R.size();shortWords(0,0);
        for(int w=5;w>=4;w--){
            vector<uint32_t> lean,cpp;
            int z=read32();assert(z>0&&z<1000000);
            for(int j=0;j<z;++j)lean.push_back(read32());
            for(int r=w==5?0:l;r<(w==5?l:int(R.size()));++r){
                uint32_t x=0;int used=0;
                for(int b=0;b<m;b++){
                    int col=colorY(r,b);x=4*x+col;
                    used+=col==0;assert(R[r].mask[col]>>b&1);
                }
                assert(used==w);
                cpp.push_back(x);
            }
            sort(lean.begin(),lean.end());sort(cpp.begin(),cpp.end());
            if(cpp!=lean){
                fprintf(stderr,"mismatch at %d width %d Lean %zu C++ %zu\n",y,w,lean.size(),cpp.size());
                return 1;
            }
            assert(adjacent_find(lean.begin(),lean.end())==lean.end());
            nums[m-14][5-w]+=lean.size();
        }
        printf("rows %d %d %zu\n",y,l,R.size()-l);fflush(stdout);
    }
    assert(getchar()==EOF&&!ferror(stdin));
    for(int i=0;i<=2;i++)printf("total %d %lld %lld\n",i+14,nums[i][0],nums[i][1]);
    printf("PASS %d charts\n",total);
}
