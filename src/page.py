import re,html,json
from math import gcd
from lib import AL
def mk(s):
    s=html.escape(s,quote=False)
    s=re.sub(r'~~([^~]+)~~',r'<u class="dd"><u>\1</u></u>',s)
    s=re.sub(r'~([^~]*)~',r'<u>\1</u>',s)
    s=re.sub(r'\^\{([^}]*)\}|\^(−?\d+|[A-Za-z+])',lambda m:f'<sup>{m[1] or m[2]}</sup>',s)
    return re.sub(r'_\{([^}]*)\}|_(\d+|[A-Za-z])',lambda m:f'<sub>{m[1] or m[2]}</sub>',s)
def two(v): p=[x.strip() for x in v.split(' || ')];assert len(p)<3,v;return p if len(p)==2 else [p[0]]*2
def cell(s):
    t=mk(s).replace('; ',';<br>') if '≡' in s or '=' in s else mk(s)
    return f'<span class="m">{t}</span>' if re.search('[∧∨≡]',s) and not re.search('[а-яё]|[a-z]{3}',s) else t
def both(tag,v,attr=''):
    a,b=two(v)
    if tag=='td': return f'<td{attr}>'+(cell(a) if a==b else f'<span class="en">{cell(a)}</span><span class="ru">{cell(b)}</span>')+'</td>'
    if a==b: return f'<{tag}{attr}>{mk(a)}</{tag}>'
    return f'<{tag}{attr}><span class="en">{mk(a)}</span><span class="ru">{mk(b)}</span></{tag}>'
out=[];toc=[];tb=None;ul=None;n=0
def close():
    global tb,ul
    if tb: out.append('<div class="tw"><table>'+tb+'</table></div>');tb=None
    if ul: out.append(f'<{ul[0]}>'+ul[1]+f'</{ul[0]}>');ul=None
inv='<div class="inv">'+''.join(f'<span><b>{a}</b><small>{pow(a,-1,26)}</small></span>' for a in range(1,26) if gcd(a,26)==1)+'</div>'
for l in open('sheet.txt',encoding='utf8').read().split('\n'):
    if not l.strip(): continue
    k,v=l[0],l[2:]
    if l.startswith('## '):
        close()
        if toc: out.append('</section>')
        toc.append(l[3:]);out.append(f'<section id="s-{len(toc)}" class="paper">'+both('h2',l[3:]))
    elif k in 'T|':
        if k=='T': close();tb='<thead><tr>'+''.join(both('th',c) for c in v.split(' ¦ '))+'</tr></thead>';nc=len(v.split(' ¦ '))
        else:
            c=v.split(' ¦ ');assert len(c)==nc,l;tb+='<tr>'+''.join(both('td',x) for x in c)+'</tr>'
    elif k in '-1':
        t='ul' if k=='-' else 'ol'
        if tb or (ul and ul[0]!=t): close()
        v2=v
        if v.startswith('De Morgan || Де Морган:'): r=v.split(': ',1)[1];v2=f'De Morgan: {r} || Де Морган: {r}'
        ul=(t,(ul[1] if ul else '')+both('li',v2))
    elif l=='@inv': close();out.append(both('h3','Inverses modulo 26 (top: a, bottom: its inverse) || Обратные по модулю 26 (сверху a, снизу обратное)')+inv)
    elif l=='@laws': close();out.append('<p><button class="main" data-go2="laws">'+both('span','Learn these laws by heart || Выучить эти законы наизусть').replace('<span><span','<span><span')+'</button></p>')
    elif l=='@tool': close();out.append('<div id="tool"></div>')
    else: raise SystemExit(l)
close();out.append('</section>')
T=[]
for b in open('topics.txt',encoding='utf8').read().strip().split('\n\n'):
    L=b.split('\n');i,nm,p=[x.strip() for x in re.split(r' \| ',L[0])]
    T.append(dict(i=int(i),n=two(nm),p=p,**{x[0]:x[2:] for x in L[1:]}))
PR={'cr':'Critical || Критично','vh':'Very high || Очень высокий','h':'High || Высокий'}
rows=''.join(f'<tr id="r-{t["i"]}">'+'<td>'+both('b',' || '.join(t['n']))+both('span',PR[t['p']],f' class="pr {t["p"]}"')+'</td>'+''.join(both('td',t[k]) for k in 'DFXM')+'</tr>' for t in T)
tab='<div class="tw"><table class="stack"><thead><tr>'+''.join(both('th',x) for x in ['Topic || Тема','Definitions || Определения','Formulas || Формулы','Typical tasks || Типичные задания','Common mistakes || Частые ошибки'])+'</tr></thead><tbody>'+rows+'</tbody></table></div>'
Q=json.load(open('questions.json'))
J=lambda o:json.dumps(o,ensure_ascii=False,separators=(',',':')).replace('</','<\\/').replace('<!--','<\\!--')
p=open('page.html',encoding='utf8').read()
for a,b in {'__SHEET__':''.join(out),'__TOC__':''.join(f'<a href="#s-{i+1}">'+both('span',t).replace('<span><span','<span><span')+'</a>' for i,t in enumerate(toc)),'__TABLE__':tab,'__TOPICS__':J([[t['i'],*t['n']] for t in T]),'__DATA__':J(Q),'__LAWS__':J(json.load(open('laws.json',encoding='utf8')))}.items(): assert a in p;p=p.replace(a,b)
import colorsys
def red(h):
    h=h.lstrip('#');h=''.join(c*2 for c in h) if len(h)==3 else h;r,g,b=[int(h[i:i+2],16)/255 for i in (0,2,4)];H,L,S=colorsys.rgb_to_hls(r,g,b);return S>.25 and .12<L<.92 and (H*360<18 or H*360>325)
css=p[p.index('<style>'):p.index('</style>')];bad=[h for h in set(re.findall(r'#[0-9a-fA-F]{6}\b|#[0-9a-fA-F]{3}\b',css)) if red(h)];assert not bad,bad
assert not re.search(r'\b(red|crimson|scarlet|tomato|firebrick)\b',css)
open('../index.html','w',encoding='utf8').write(p);print(len(p),len(toc),'no red: ok')
