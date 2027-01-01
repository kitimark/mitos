#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include <string.h>
#include <stdlib.h>
#include <poll.h>
int main(int c,char**v){int s=socket(1,1,0);struct sockaddr_un a={1};strcpy(a.sun_path,getenv("IR_SOCK"));if(connect(s,(void*)&a,sizeof a))return 9;
write(s,v[1],strlen(v[1]));write(s,"\n",1);static char b[65536];struct pollfd p[2]={{0,POLLIN},{s,POLLIN}};
for(;;){poll(p,2,-1);int n;if(p[1].revents){n=read(s,b,sizeof b);if(n<=0)return 0;for(int i=0,k;i<n;i+=k)if((k=write(1,b+i,n-i))<=0)return 1;}
if(p[0].revents){n=read(0,b,sizeof b);if(n<=0)return 0;for(int i=0,k;i<n;i+=k)if((k=write(s,b+i,n-i))<=0)return 1;}}}
