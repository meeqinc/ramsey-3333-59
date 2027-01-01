constexpr int mx=64;
struct Graph{
 int n,mask[mx][mx];
 int var(int x,int y,int c)const{assert(x!=y);if(x<y)swap(x,y);return 1+4*(x*(x-1)/2+y)+c;}
 void restrictEdge(int x,int y,int a){assert(x!=y&&x>=0&&x<n&&y>=0&&y<n);mask[x][y]&=a;mask[y][x]=mask[x][y];assert(mask[x][y]);}
 Graph(int n):n(n){assert(1<n&&n<=mx);for(auto&r:mask)fill(r,r+mx,15);}
 void propagate(){
   bool change;
   do{
     change=false;
     for(int z=0;z<n;z++)for(int x=0;x<n;x++)if(x!=z&&__builtin_popcount(mask[x][z])==1){
        for(int y=0;y<x;y++)if(y!=z&&mask[x][z]==mask[y][z]&&(mask[x][y]&mask[x][z])){
           restrictEdge(x,y,15^mask[x][z]);change=true;
        }
     }
   }while(change);
 }
 void build(Proof &pr){
   for(int x=0;x<n;x++)for(int y=0;y<x;y++){
     vector<int> pos;
     for(int c=0;c<4;c++)if((mask[x][y]>>c)&1)pos.push_back(var(x,y,c));
     if(pos.size()>1)pr.given(pos);
     for(int z=0;z<y;z++){
       int a=mask[x][y]&mask[x][z]&mask[y][z];
       for(int c=0;c<4;c++)if(a>>c&1){
          vector<int> neg;
          if(mask[x][y]!=(1<<c))neg.push_back(-var(x,y,c));
          if(mask[x][z]!=(1<<c))neg.push_back(-var(x,z,c));
          if(mask[y][z]!=(1<<c))neg.push_back(-var(y,z,c));
          assert(neg.size()>=2);
          pr.given(neg);
       }
     }
   }
 }
};
