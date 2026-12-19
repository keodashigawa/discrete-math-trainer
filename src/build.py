import json,sys,hashlib,difflib,collections,re
from lib import *
from gen import *
import gen
Q=[]
def add(q,s,f=''):
    q['s']=s;q['g']=int('g' in f);q['v']=int('v' in f or bool(q.get('v')));q['x']=int('x' in f or bool(q.get('x')));Q.append(q)
bad=0
two=lambda v:[x.strip() for x in v.split(' || ')] if ' || ' in v else v
def one(p):
    global c,W
    return p(c) and not any(p(w) for w in W)
for blk in open('bank.txt',encoding='utf8').read().strip().split('\n\n'):
    L=blk.split('\n');h=L[0].split();q=dict(t=int(h[0]),d=h[2],w=[])
    for l in L[1:]:
        k,v=l[0],two(l[2:])
        if k=='Q': q['q']=v if isinstance(v,list) else [v,v]
        elif k=='=': q['a']=v
        elif k=='-': q['w'].append(v)
        elif k=='>': q['e']=v if isinstance(v,list) else [v,v]
        elif k=='~': q['tr']=v
        elif k=='!': q['ru']=v
        elif k=='?':
            c,W=q['a'],q['w']
            if eval(l[2:]) is not True: bad+=1;print('CHECK FAIL',blk[:150])
            q['chk']=1
        else: sys.exit(l)
    add(q,{'B':'b','T':'t'}.get(h[1],h[1].lower()),h[3] if len(h)>3 else '')
hand=len(Q)
S3=lambda *a:set(a)
SX=(('x̄',),)
VE='(A \\ B) ∪ (C^c ∩ A)'
b=lambda q,f='':add(q,'b',f)
b(truth('(p ∨ ¬q) → r',True,False,False,['¬q','p ∨ ¬q']));b(trows('p → ¬q','It is false only for p = T, q = T.','Формула ложна только при p = T, q = T.'));b(trows('(p ∧ q) → r','It is false only when p = q = T and r = F.','Формула ложна только при p = q = T, r = F.','pqr'))
b(quant([1,2,3,4],True,'acde'),'g');b(quant([1,2,3,4],False,'afil'))
b(setop(VE,{1,2,3,4,5},{4,5,6,7},{1,2,4,9},order=['A \\ B','C^c','C^c ∩ A']),'gv');b(setop('(A ∪ B) \\ C',{1,3,5,7},{2,3,5},{3,4,7},order=['A ∪ B']));b(setop('A △ B',{1,2,4,6},{2,3,6,7},{1,2,3},order=['A \\ B','B \\ A']))
b(card('pow',5),'g');b(card('prod',3,4));b(card('powprod',2,3));b(card('nonempty',4))
b(inv(3,6),'g');b(comp(2,1,3,-1),'g');b(finf([1,2,3],['a','b','c'],['b','c','b']));b(finf([1,2,3],['a','b','c','d'],['d','a','c']))
b(props({(1,1),(1,2),(2,2),(2,3),(3,3)}),'g');b(props({(1,1),(2,2),(3,3),(1,2),(2,1)}),'g');b(props({(1,2),(1,3),(2,3)}))
b(compr({(1,'a'),(2,'b'),(3,'a')},{('a','u'),('b','v')}));b(countr('all',3));b(countr('refl',3));b(matrix({(1,2),(2,2),(3,1)}))
b(ecl(3,2,10),'g');b(epairs([[1,3],[2],[4,5,6]]),'g')
b(elems([2,3,4,9],'max'),'g');b(elems([2,3,6,12],'greatest'),'g');b(elems([2,3,6,12],'least'));b(elems([2,4,5,10,20],'min'));b(hasse(12),'g');b(bound(12,(4,6),'sup'));b(bound(30,(6,10),'inf'))
b(qgcd(252,198),'g');b(qgcd(84,126,'lcm'));b(qinv(17,43),'g');b(qinv(7,26),'g');b(qcong(3,4,7),'g');b(qcong(6,8,14),'g');b(qcong(6,5,14));b(qpow(3,100,7),'g');b(qpow(7,100,36));b(qmod(-17,5));b(qphi(36,[2,3]));b(qexpr(38,47,19,7))
b(bq('x + ~x~y','x + y',['x','y','~x~ + y'],('Distributive law: x + ~x~y = (x + ~x~)(x + y) = 1 · (x + y) = x + y.','Распределительный закон: x + ~x~y = (x + ~x~)(x + y) = 1 · (x + y) = x + y.')),'g')
b(bq('xy + x~y~','x',['y','xy','x + y'],('xy + x~y~ = x(y + ~y~) = x · 1 = x.',)*2))
b(bq('x(x + y)','x',['x + y','xy','y'],('Absorption law: x(x + y) = xx + xy = x + xy = x.','Закон поглощения: x(x + y) = xx + xy = x + xy = x.')))
b(minterm(2));b(kmap([1,3,5,6,7],'z + xy',['z + x','xz + y','z + ~x~y'],'Four 1s with z = 1 give the term z. // Cells 110 and 111 have x = 1, y = 1 and give xy. // f = z + xy.','Четыре единицы с z = 1 дают член z. // Клетки 110 и 111 имеют x = 1, y = 1 и дают xy. // f = z + xy.'));b(adder(1,0,1));b(nfun(2))
b(caesar('MATH',3),'g');b(caesar('CODE',7));b(caesar(sh('SAFE',lambda x:x+5),5,1),'g');b(caesar(sh('ZERO',lambda x:x+11),11,1));b(affine('HI',5,8),'g');b(affine(sh('CAT',lambda x:5*x+8),5,8,1),'g');b(affine(sh('KEY',lambda x:3*x+4),3,4,1));b(findk('H','M'));b(xor('101101','011010'));b(feistel('0011','1010','1100'),'g');b(sbox('011100'))
b(rsad(5,11,3));b(rsac(3,11,3,4));b(rsam(3,11,3,4));b(rsam(5,11,3,12));b(rsae(5,7));b(qcrt(1,3,2,5));b(qcrt(2,5,3,7));b(rsad(3,11,3))
# four mock exams
def m(i,*qs):
    for q in qs: add(q,'m%d'%i)
m(1,truth('(p → q) ∧ ¬r',False,True,False,['p → q','¬r']),trows('p ⊕ ¬q','It is true when p and ¬q are different, that is when p = q: TT and FF.','Истинна, когда p и ¬q разные, то есть p = q: TT и FF.'),
 quant([1,2,3],True,'fcjd'),setop(VE,{1,2,3,4,6},{2,4,6,8},{1,4,5,6},order=['A \\ B','C^c','C^c ∩ A']),card('pow',6),card('powprod',3,2),
 inv(2,-5),finf([1,2,3],['a','b','c'],['c','a','b']),props({(1,1),(2,2),(3,3),(1,3),(3,1)}),compr({(1,'a'),(1,'b'),(2,'b')},{('a','u'),('b','v')}),countr('all',2),
 ecl(4,3,12),elems([2,3,4,6,12],'min'),hasse(18),qgcd(180,84),qinv(5,26),qcong(5,3,11),qpow(2,50,11),
 bq('(x + y)(x + ~y~)','x',['y','x + y','xy'],('(x + y)(x + ~y~) = x + y~y~ = x + 0 = x.',)*2),adder(1,1,0),caesar('EXAM',4),affine(sh('SUN',lambda x:3*x+5),3,5,1),xor('110010','101110'),
 rsad(5,7,5),rsac(5,7,5,3),qcrt(2,3,1,4))
m(2,truth('p → (¬q ∨ r)',True,True,False,['¬q','¬q ∨ r']),trows('(p ∨ q) → p','It is false only for p = F, q = T.','Ложна только при p = F, q = T.'),
 quant([1,2,3,4],False,'afgc'),setop('(A ∩ B) ∪ C',{1,2,3,4,5},{2,4,6,8},{5,6},order=['A ∩ B']),card('nonempty',5),card('prod',5,3),
 comp(3,-2,2,1),finf([1,2,3,4],['a','b','c'],['a','c','b','a']),props({(1,1),(2,2),(3,3),(1,2),(1,3),(2,3)}),matrix({(1,1),(1,3),(2,1),(3,2)}),countr('refl',2),
 epairs([[1,2],[3,4],[5]]),elems([1,2,3,4,6],'greatest'),bound(60,(12,20),'sup'),qgcd(414,662),qinv(3,20),qcong(4,6,10),qpow(5,31,7),
 bq('xy + ~x~y + x','x + y',['xy','y','x'],('xy + ~x~y = y(x + ~x~) = y. // y + x = x + y.',)*2),minterm(5),caesar(sh('BOOK',lambda x:x+9),9,1),affine('CAB',7,3),feistel('1010','1100','0011'),
 rsad(3,13,5),rsam(3,11,7,5),qcrt(3,4,2,5))
m(3,truth('(p ∧ ¬q) ∨ r',False,False,True,['¬q','p ∧ ¬q']),trows('(p → q) ∧ p','It is true only for p = T, q = T.','Истинна только при p = T, q = T.'),
 quant([1,2,3],False,'bfid'),setop('(A \\ B) ∪ (B ∩ C^c)',{2,3,5,7},{1,2,3,4},{2,4,6,8},order=['A \\ B','C^c','B ∩ C^c']),card('pow',3),card('powprod',2,4),
 inv(5,10),finf([1,2,3],['a','b','c','d'],['b','b','d']),props({(1,1),(2,2),(1,2)}),compr({(1,'a'),(2,'a'),(3,'b')},{('a','v'),('b','u')}),countr('refl',4),
 ecl(5,2,15),elems([2,3,5,6,10],'max'),hasse(30),qgcd(60,96,'lcm'),qinv(9,26),qcong(9,6,15),qpow(3,45,11),
 kmap([1,3,5,7],'z',['x','y','xz'],'In 001, 011, 101 and 111 only z = 1 is the same, x and y change. // f = z.','В 001, 011, 101 и 111 постоянно только z = 1, а x и y меняются. // f = z.'),nfun(3),caesar('YEAR',6),affine(sh('DOG',lambda x:7*x+2),7,2,1),sbox('101101'),
 rsae(3,11),rsac(3,11,7,2),qcrt(1,5,4,6))
m(4,truth('¬(p ∧ q) → r',True,False,False,['p ∧ q','¬(p ∧ q)']),trows('(p ↔ q) ∨ r','It is false only when p and q are different and r = F: 2 rows.','Ложна только при разных p и q и r = F: 2 строки.','pqr'),
 quant([1,2,3,4],True,'gdcj'),setop(VE,{1,3,5,7,9},{1,2,3},{1,6,7},order=['A \\ B','C^c','C^c ∩ A']),card('prod',6,4),card('nonempty',6),
 comp(4,3,1,-2),finf([1,2,3],['a','b'],['b','a','a']),props({(1,2),(2,1),(1,1),(2,2)}),matrix({(1,2),(2,3),(3,3)}),countr('all',4),
 epairs([[1,2,3],[4,5]]),elems([2,4,6,8,24],'least'),bound(36,(12,18),'inf'),qgcd(275,120),qinv(11,26),qcong(7,5,12),qpow(7,22,10),
 bq('~x~y + ~x~~y~','~x~',['~y~','x','~x~y'],('~x~y + ~x~~y~ = ~x~(y + ~y~) = ~x~ · 1 = ~x~.',)*2),adder(1,1,1),caesar(sh('TREE',lambda x:x+8),8,1),affine('BED',9,4),feistel('0110','1001','0101'),
 rsad(5,11,7),rsam(5,7,5,2),qcrt(2,3,5,7))
# ---- final checks
I18=lambda o:o if isinstance(o,list) else list(o) if isinstance(o,tuple) else o
key=lambda o:o if isinstance(o,str) else o[0]
rnd=random.Random(5);seen={}
cyr=re.compile('[а-яё]',re.I);lat=re.compile('[A-Za-z]{4,}')
for q in Q:
    q['a']=I18(q['a']);q['w']=[I18(w) for w in q['w']]
    o=[key(x) for x in [q['a']]+q['w']];assert len(q['w'])==3 and len(set(o))==4,q
    ru=[x if isinstance(x,str) else x[1] for x in [q['a']]+q['w']];assert len(set(ru))==4,q
    nv=[eval(re.sub(r'\^\{?(\d+)\}?',r'**\1',x).replace('−','-')) for x in o if re.fullmatch(r'−?\d+(\^\{?\d+\}?)?',x) and not (len(x)>1 and x[0]=='0')]
    if len(set(nv))!=len(nv): bad+=1;print('EQUAL VALUES',q['q'][0],o)
    for t in [q['q'][0],q['e'][0]]+o: assert not cyr.search(t),t
    if not cyr.search(q['q'][1]): print('no russian',q['q'])
    k=(q['q'][0],);
    if k in seen: print('DUP',k,seen[k],q['s'])
    seen[k]=q['s']
    for t in q['q']+q['e']+o+ru: assert t.count('~')%2==0 and t.count('{')==t.count('}') and '||' not in t,t
for s in ['b','t','m1','m2','m3','m4']:
    L=[q for q in Q if q['s']==s];pos=[i%4 for i in range(len(L))];rnd.shuffle(pos)
    for q,p in zip(L,pos): o=q['w'][:];rnd.shuffle(o);o.insert(p,q['a']);q['o']=o;q['c']=p
out=[]
for s in ['b','t','m1','m2','m3','m4']:
    L=[q for q in Q if q['s']==s]
    if s[0]=='m':
        A=[q for q in L if not q['x']];X=[q for q in L if q['x']];rnd.shuffle(A);L=A+X
        print(s,len(A),'+',len(X),sorted(collections.Counter(q['t'] for q in A).items()))
    else: L.sort(key=lambda q:(q['t'],q['x']))
    out+=L
B=[q for q in Q if q['s']=='b'];print('bank',len(B),sorted(collections.Counter(q['t'] for q in B).items()),'extra',sum(q['x'] for q in B),'golden',sum(q['g'] for q in B),'variant',sum(q['v'] for q in Q))
print('level',collections.Counter(q['d'] for q in Q),'traps',sum(q['s']=='t' for q in Q),'total',len(Q),'hand',hand,'hand checked',sum('chk' in q for q in Q),'failed',bad)
ln=lambda o:len(key(o));print('longest correct',sum(ln(q['a'])>1.3*max(map(ln,q['w'])) for q in Q))
E2=lambda p:p[0] if p[0]==p[1] else p
D=[]
for q in out:
    d=dict(i=hashlib.md5((q['s']+q['q'][0]).encode()).hexdigest()[:6],t=q['t'],s=q['s'],d=q['d'],q=q['q'],o=q['o'],c=q['c'],e=E2(q['e']))
    for k in 'gvx':
        if q[k]: d[k]=1
    if 'tr' in q: d['tr']=q['tr'];d['r']=q['ru']
    D.append(d)
assert len({d['i'] for d in D})==len(D)
json.dump(D,open('questions.json','w'),ensure_ascii=False,separators=(',',':'))
sys.exit(bad)
