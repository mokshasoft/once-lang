import re,os,collections
R=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))+'/'
files=[]
for top in ('formal','compiler/app','compiler/src/Once'):
    for d,ds,fs in os.walk(R+top):
        ds[:]=[x for x in ds if x not in('_build','MAlonzo','dist','dist-alt')]
        files+=[os.path.join(d,f) for f in fs if f.endswith(('.agda','.hs'))]
def strip(s):
    s=re.sub(r'"(?:[^"\\\n]|\\.)*"','""',s)
    s=re.sub(r'\{-(?!#).*?-\}','',s,flags=re.S)
    return re.sub(r'(^|\s)--.*',r'\1',s)
tok=re.compile(r'[^\s(){};.@"]+')
txt={f:strip(open(f,errors='replace').read()) for f in files}
cnt=collections.Counter(); 
for f,s in txt.items():
    cnt.update(tok.findall(s))
parts=collections.Counter()
for w,c in cnt.items():
    if '_' in w: pass
out=[]
for f,s in txt.items():
    if '/Once/LinCore/' not in f: continue
    L=s.split('\n')
    for i,l in enumerate(L):
        m=re.match(r'^(\s*)([^\s(){};.@"]+(?:\s+[^\s(){};.@":]+)*)\s+:\s',l)
        if not m or re.match(r'\s*(data|record|module|field|import|open|constructor|infix\w*|postulate|let|in|where)\b',l): continue
        ind=len(m.group(1))
        # skip record fields and constructors: need a defining equation
        for n in m.group(2).split():
            if '_' in n or n in('λ','∀'): continue
            # own lines: signature, and the clauses following
            j=i+1; own=len(re.findall(r'(?<![^\s(){};.@"])'+re.escape(n)+r'(?![^\s(){};.@"])',l)); eq=False
            while j<len(L) and (not L[j].strip() or len(L[j])-len(L[j].lstrip())>ind or re.match(r'^\s{%d}%s(\s|$)'%(ind,re.escape(n)),L[j]) or L[j].lstrip().startswith('{-#')):
                if re.match(r'^\s{%d}%s(\s|$)'%(ind,re.escape(n)),L[j]): eq=True
                own+=tok.findall(L[j]).count(n); j+=1
            if eq and cnt[n]<=own: out.append((f.replace(R+'formal/Once/LinCore/',''),i+1,n,sum(1 for x in L[i:j] if x.strip())))
out.sort()
print(len(out),'definitions',sum(o[3] for o in out),'lines')
by=collections.Counter(); 
for o in out: by[o[0].split('/')[0]+'/'+(o[0].split('/')[1] if '/' in o[0] else '')]+=1
print(by.most_common(30))
for o in out: print(*o)
