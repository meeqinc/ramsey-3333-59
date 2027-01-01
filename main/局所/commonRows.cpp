// A common high colour 0. X is a full neighbourhood in colour 0.
// Enumerate rows for one of the other three groups. Short rows are
// required to be a four-path in the two surviving colours.
#define LIGHT_FIRST
#define EXTRA_ROWS
#define JOINT_AS_LIB
#include "joint14.cpp"
#include "smaller14.hpp"
bool validPath(){
    int ends=0;
    for(int j=0;j<Y.n;++j)if(!val[j]){
        int d=0;
        for(int i=0;i<Y.n;++i)d+=!val[i]&&Y.a[i][j]==2;
        if(d==1)++ends;else if(d!=2)return false;
    }
    return ends==2;
}
void shortWords(int p,int z){
    if(z>4||z+Y.n-p<4)return;
    if(p<Y.n){
        for(int c=0;c<4;++c){
            bool fits=true;
            for(int i=0;i<p;++i)if(val[i]==c&&Y.a[p][i]==c){fits=false;break;}
            if(fits){val[p]=c;shortWords(p+1,z+(c==0));}
        }
        return;
    }
    if(!validPath())return;
    Row a;
    for(int i=0;i<p;++i){
        a.mask[val[i]]|=1u<<i;
        if(val[i]==1)++a.weight;
        if(val[i]==0){
            int v=0;
            for(int j:W[i]){assert(val[j]);v=v*3+val[j]-1;}
            if(!law[i]->individual[v])return;
            a.code[i]=v;
        }
    }
    R.push_back(a);
}
#ifndef AS_COMMON_LIB
int main(int argc,char**argv){
    read_tables();
    for(int k=0;k<2;k++){Perm p;groups(k,p,0,0);}
    for(int j=0;j<655;j++){
        Y=Ys[j];prepare();setStates();
        R.clear();build(0,0);
        int a=R.size();
        shortWords(0,0);
        int stats[17]={},all[17]={};
        for(int i=0;i<int(R.size());i++){
            all[R[i].weight]++;
            stats[R[i].weight]+=i>=a;
        }
        printf("%d %d %d %d",j,doubleEdges,a,int(R.size())-a);
        for(int i=0;i<12;i++)printf(" %d",stats[i]);
        for(int i=0;i<12;i++)printf(" %d",all[i]);
        putchar('\n');fflush(stdout);
    }
}
#endif
