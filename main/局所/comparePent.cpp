// Compare all unprojected entries, then project in the opposite order.
#define AS_COMMON_LIB
#include "commonRows.cpp"
uint32_t rd(){
    uint32_t v=0;
    for(int i=0;i<4;++i){
        int c=getchar();assert(c>=0);v|=uint32_t(c)<<(8*i);
    }
    return v;
}
using V=vector<unsigned>;
void check(int k,const V&base,const Alphabet&t){
    assert(base==t.data[31]);
    long long cover=0,edges=0,full=0;
    for(int s=31;s>=0;s--){
        if(s<31){
            int j=4;while((s>>j)&1)--j;
            const V&more=t.data[s|(1<<j)];
            int shift=1;for(int a=0;a<j;a++)if((s>>a)&1)shift*=t.m;
            assert(more.size()==t.data[s].size()*t.m);
            V small(t.data[s].size());
            for(int i=0;i<int(more.size());++i)small[i%shift+i/shift/t.m*shift]|=more[i];
            assert(small==t.data[s]);
        }
        for(unsigned x:t.data[s]){cover+=x!=0;edges+=__builtin_popcount(x);}
        if(s==31)full=edges;
    }
    printf("width %d full %lld projected-words %lld projected-entries %lld\n",k,full,cover,edges);
}
int main(int argc,char**argv){
    read_tables();precompute();
    int count=rd();assert(count>0&&count<=651);
    if(argc==1)assert(count==651);
    else assert(argc==2&&atoi(argv[1])==count);
    const Alphabet* table[]={&singles,&pairs_,&triples};
    int freq[]={9,72,504},bound[]={1,3,27};
    V comp[3];for(int i=0;i<3;++i)comp[i].resize(table[i]->data[31].size());
    int all=0;
    for(int y=0;y<count;y++){
        assert(rd()==unsigned(y));
        int nr=rd();assert(nr>=0&&nr<=240240);
        auto ink=[&](int i,int j){return num14(Ys[y].a[i][j]);};
        for(int i=0;i<14;i++)for(int j=0;j<14;j++)if(i!=j)assert(getchar()==ink(i,j));
        set<array<int,5>> seen;
        for(int w=0;w<nr;w++){
            array<int,5>a;
            for(int&i:a){i=getchar();assert(i>=0&&i<14);}
            assert(seen.insert(a).second);
            for(int j=0;j<5;j++)for(int i=0;i<j;i++){
                assert(a[i]!=a[j]);
                assert(ink(a[i],a[j])==((j-i==1||j-i==4)?1:2));
            }
            for(int k=0;k<3;k++)for(int b=0;b<freq[k];b++){
                unsigned x=rd(),i=x/32,j=x%32;
                assert(i<comp[k].size()&&j<unsigned(bound[k]));
                assert((table[k]->data[31][i]>>j)&1);
                comp[k][i]|=1u<<j;
            }
        }
        all+=nr;
        printf("chart %d %d %d\n",y,nr,all);fflush(stdout);
    }
    assert(getchar()==EOF&&!ferror(stdin));
    if(count<651){printf("sample %d %d\n",count,all);return 0;}
    assert(placed==all);
    for(int k=0;k<3;k++)check(k+1,comp[k],*table[k]);
    printf("PASS charts %d circles %d singles %d pairs %d triples %d\n",count,all,9*all,72*all,504*all);
}
