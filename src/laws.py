"""laws.txt -> laws.json: parses the laws and checks every formula by truth table"""
import re,json
from lib import P,LO,bt
two=lambda v:(lambda p:p if len(p)==2 else [p[0]]*2)([x.strip() for x in v.split(' || ')])
def table(t,n):
    if n=='b': return bt(re.sub(r'~~([^~]+)~~',r'(\1)',t))
    p=P(t,LO,0,'pqrTF');f=p.ex();assert p.peek()=='',t
    return [int(bool(f(dict(p=a,q=b,r=c,T=True,F=False)))) for a in (False,True) for b in (False,True) for c in (False,True)]
lessons=[];laws=[];nf=ns=0
for l in open('laws.txt',encoding='utf8').read().split('\n'):
    if not l.strip(): continue
    k,v=l.split(' ',1)
    if k=='@': lessons.append(two(v))
    elif k=='#':
        i,nm=v.split(' | ');laws.append(dict(i=i,u=len(lessons)-1,n=two(nm),f=[],s=[]))
    elif k in 'hwt': laws[-1][k]=two(v);assert laws[-1][k][0]!=laws[-1][k][1],l
    else:
        n=k[0];sep=' ≡ ' if n=='l' else ' = '
        if n=='s': n='l' if ' ≡ ' in v else 'b';sep=' ≡ ' if n=='l' else ' = '
        c=v.split(' ¦ ');a,b=c[0].split(sep);assert table(a,n)==table(b,n),('not equal',l)
        if k=='s': assert len(c)==1;laws[-1]['s'].append([n,a,b]);ns+=1;continue
        w=c[1:];assert len(w)==3 and len({b,*w})==4,l
        for x in w: assert table(x,n)!=table(a,n),('wrong option is also right',l,x)
        assert all(len(m)==1 for m in re.findall(r'~([^~]+)~',b)),l
        laws[-1]['f'].append(dict(n=n,a=a,b=b,w=w,**({'x':1} if k.endswith('!') else {})));nf+=1
for L in laws:
    assert {'h','w','t'}<=set(L) and L['f'] and len(L['f'])<=4,L['i']
    c=[sum(f['n']==n for f in L['f']) for n in 'lb'];assert c[1] in (0,c[0]),L['i']
assert len({L['i'] for L in laws})==len(laws)
# a worked step must fit only one law: the same text may not appear twice
st=[tuple(s) for L in laws for s in L['s']];assert len(set(st))==len(st)
json.dump(dict(u=lessons,l=laws),open('laws.json','w',encoding='utf8'),ensure_ascii=False,separators=(',',':'))
print(len(lessons),'lessons',len(laws),'laws',nf,'formulas',ns,'steps: ok')
