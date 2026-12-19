import re,itertools,random
from math import gcd
class P:
    """recursive parser for logic, set and boolean-algebra expressions"""
    def __init__(s,t,ops,un,var): s.t=t;s.i=0;s.ops=ops;s.un=un;s.var=var
    def peek(s):
        while s.i<len(s.t) and s.t[s.i]==' ': s.i+=1
        return s.t[s.i] if s.i<len(s.t) else ''
    def ex(s,l=0):
        if l==len(s.ops): return s.at()
        a=s.ex(l+1)
        while s.peek() and s.peek() in s.ops[l]:
            o=s.peek();s.i+=1
            b=s.ex(l) if o=='→' else s.ex(l+1)
            a=(lambda a,b,f:lambda e:f(a(e),b(e)))(a,b,s.ops[l][o])
        return a
    def at(s):
        c=s.peek()
        if c=='¬': s.i+=1;a=s.at();r=lambda e:not a(e)
        elif c=='(':
            s.i+=1;r=s.ex();assert s.peek()==')',s.t;s.i+=1
        else: assert c in s.var,(s.t,c);s.i+=1;r=lambda e:e[c]
        if s.t[s.i:s.i+2]=='^c': s.i+=2;q=r;r=lambda e:not q(e)
        return r
def run(t,ops,var):
    p=P(t,ops,0,var);f=p.ex();assert p.peek()=='',t
    return [bool(f(dict(zip(var,v)))) for v in itertools.product([True,False],repeat=len(var))]
LO=[{'↔':lambda a,b:a==b},{'→':lambda a,b:(not a) or b},{'∨':lambda a,b:a or b,'⊕':lambda a,b:a!=b},{'∧':lambda a,b:a and b}]
SO=[{'∪':lambda a,b:a or b,'\\':lambda a,b:a and not b,'△':lambda a,b:a!=b,'∩':lambda a,b:a and b}]
def tt(t,var='pqr'): return run(t,LO,var)
def eqv(a,b): return tt(a)==tt(b)
def rows(t): return sum(tt(t))/8
def seteq(a,b): return run(a,SO,'ABC')==run(b,SO,'ABC')
def bv(t,x=0,y=0,z=0):
    """boolean algebra with ~bar~ notation"""
    s=t.replace(' ','').replace('·','')
    while '~' in s: s=re.sub(r'~([^~]*)~',lambda m:'N('+m[1]+')',s,count=1)
    def su(i):
        v,i=pr_(i)
        while i<len(s) and s[i] in '+⊕':
            o=s[i];w,i=pr_(i+1);v=(v|w) if o=='+' else v^w
        return v,i
    def pr_(i):
        v=1
        while i<len(s) and s[i] not in '+⊕)':
            w,i=at(i);v&=w
        return v,i
    def at(i):
        if s[i]=='N': w,j=su(i+2);assert s[j]==')';return 1-w,j+1
        if s[i]=='(': w,j=su(i+1);assert s[j]==')',s;return w,j+1
        return {'x':x,'y':y,'z':z,'0':0,'1':1}[s[i]],i+1
    r,i=su(0);assert i==len(s),s
    return r
def bt(t): return [bv(t,x,y,z) for x in (0,1) for y in (0,1) for z in (0,1)]
def beq(a,b): return bt(a)==bt(b)
def pr(t): return {(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',t)}
def refl(r,A): return all((a,a) in r for a in A)
def sym(r): return all((b,a) in r for a,b in r)
def anti(r): return all(a==b or (b,a) not in r for a,b in r)
def trans(r): return all((a,d) in r for a,b in r for c,d in r if b==c)
def qf(t,R):
    t=t.strip()
    def go(t,e):
        m=re.match(r'\s*(¬?)([∀∃])([xy])\s*',t)
        if m:
            f=(all if m[2]=='∀' else any)(go(t[m.end():],{**e,m[3]:v}) for v in range(3));return (not f) if m[1] else f
        m=re.match(r'\s*(¬?)P\(x, y\)$',t);assert m,t
        v=(e['x'],e['y']) in R;return (not v) if m[1] else v
    return go(t,{})
def negq(k,c,W):
    g={'¬AE':'¬∀x ∃y P(x, y)','¬EA':'¬∃x ∀y P(x, y)'}[k];rnd=random.Random(1)
    S=[{p for p in itertools.product(range(3),repeat=2) if rnd.random()<q} for q in (.2,.5,.8) for _ in range(200)]
    f=lambda t:[qf(t,R) for R in S]
    return f(c)==f(g) and all(f(w)!=f(g) for w in W)
AL='ABCDEFGHIJKLMNOPQRSTUVWXYZ'
def ms(l): return '{'+', '.join(map(str,sorted(l)))+'}' if l else '∅'
def pairs(r): return '{'+', '.join(f'({a}, {b})' for a,b in sorted(r))+'}' if r else '∅'
