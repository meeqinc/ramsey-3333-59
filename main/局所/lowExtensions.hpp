// Inject an induced three-colour pattern, with one of four colours absent,
// in a labelled K14. No use of row automorphisms in this check.
#ifndef LOW_EXTENSIONS_INCLUDED
#define LOW_EXTENSIONS_INCLUDED
struct LowLookup{
    struct Base{ unsigned edge[14][3]{}; };
    vector<Base> catalogue;
    long long hits=0,checks=0;
    int f,n,data[14][14];
    unsigned opt[15][14];
    unordered_map<string,bool> cache;
    void init(){
        if(!catalogue.empty())return;
        ifstream file("検査記録/14色名固定.txt");
        string value;int i,j,k,p;
        while(file>>i>>j>>k>>p>>value){
            assert(value.size()==91);
            catalogue.emplace_back();
            auto&b=catalogue.back();
            int h=0;
            for(int x=0;x<14;x++)for(int y=0;y<x;y++){
                int c=value[h++]-'0';
                assert(0<=c&&c<3);
                b.edge[x][c]|=1u<<y;b.edge[y][c]|=1u<<x;
            }
        }
        assert(catalogue.size()==651);
        fill_n(opt[0],14,16383u);
    }
    bool dfs(const Base&b,int d){
        if(d>=n)return true;
        for(unsigned set=opt[d][d];set;set&=set-1){
            int x=__builtin_ctz(set),j=d+1;
            while(j<n&&(opt[d+1][j]=opt[d][j]&b.edge[x][data[d][j]]))++j;
            if(j==n&&dfs(b,d+1))return true;
        }
        return false;
    }
    template<class F> bool maybe(int width,const int*p,int forbidden,const F&edge){
        if(width>14)return false;
        if(width<6)return true;
        init();n=width;
        string s;
        for(int a=0;a<n;a++)for(int b=0;b<a;b++){
            int c=edge(p[a],p[b]);assert(c>=0&&c<4&&c!=forbidden);
            s.push_back(char('0'+(data[b][a]=c-(c>forbidden))));
        }
        auto it=cache.find(s);
        if(it!=cache.end()){++hits;return it->second;}
        checks++;
        bool valid=false;
        for(const auto&b:catalogue)if(dfs(b,0)){valid=true;break;}
        if(cache.size()<150000)cache.emplace(s,valid);
        return valid;
    }
};
#endif
