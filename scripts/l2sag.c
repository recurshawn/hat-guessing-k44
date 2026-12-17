#include <stdio.h>
#include <stdlib.h>
#include <math.h>
// general: space [q]^m, q sets per level, levels 1..3: L1=T(q boxes), L2=T(q L1s), L3=T(q L2s)
static int m,q,NP; static int X[4096][6]; static int P[512][6]; // P index: path of length level
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int level,nboxes;
int inbox(int x,int k){for(int i=0;i<m;i++) if(X[x][i]==P[k][i]) return 0; return 1;}
int memb(int x,int lev,int base){ // is x in set at this level rooted at base index
  if(lev==0) return inbox(x,base);
  int c=0,w=1; for(int l=1;l<lev;l++) w*=q;
  for(int s=0;s<q;s++){ c+=memb(x,lev-1,base+s*w); if(c>=2) return 1; }
  return 0;
}
int eval(){int c=0; for(int x=0;x<NP;x++) c+=memb(x,level,0); return c;}
int main(int argc,char**argv){
  m=atoi(argv[1]);q=atoi(argv[2]);level=atoi(argv[3]);long iters=atol(argv[4]);int R=atoi(argv[5]);rs^=atoi(argv[6])*2654435761ULL;double T0=atof(argv[7]);
  NP=1;for(int i=0;i<m;i++)NP*=q; nboxes=1;for(int l=0;l<level;l++)nboxes*=q;
  for(int x=0;x<NP;x++){int t=x;for(int i=m-1;i>=0;i--){X[x][i]=t%q;t/=q;}}
  int g=1<<30;
  for(int r=0;r<R;r++){
    for(int k=0;k<nboxes;k++)for(int i=0;i<m;i++)P[k][i]=rnd()%q;
    int cur=eval(),best=cur;
    for(long it=0;it<iters;it++){
      double T=T0*(1.0-(double)it/iters)+0.05;
      int k=rnd()%nboxes,i=rnd()%m,old=P[k][i],nv=rnd()%q; if(nv==old)continue;
      P[k][i]=nv; int v=eval();
      if(v<=cur||exp((cur-v)/T)>(rnd()%1000000)/1e6){cur=v;if(v<best)best=v;} else P[k][i]=old;
    }
    if(best<g)g=best; printf("m%d q%d level%d restart %d best %d global %d\n",m,q,level,r,best,g); fflush(stdout);
  }
}
