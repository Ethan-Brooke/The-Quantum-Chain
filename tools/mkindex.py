import re, json, os, sys, collections
repo=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
auto=re.compile(r'\.(eq_\d+|eq_def|match_\d+(_\d+)?|sizeOf_spec|noConfusion|noConfusionType|casesOn|recOn|rec|below|brecOn|binductionOn|ibelow|elim|ctorIdx|injEq|inj|ctorElimType|ctorElim|toCtorIdx|ofNat_ctorIdx|ofNat|proof_\d+|_sunfold|_unsafe_rec|mk\.injEq|mk\.inj)$|\._private|\.inst[A-Z]|^inst[A-Z]|\.instInhabited|_proof_\d+$')
bymod=collections.defaultdict(lambda:{'theorems':[],'definitions':[]})
for l in open(os.path.join(repo,'index.tsv')):
    k,m,c,ax=l.rstrip('\n').split('\t')
    if auto.search(c): continue
    if k=='T': bymod[m]['theorems'].append({'name':c,'axioms':ax.split(',') if ax else []})
    else: bymod[m]['definitions'].append(c)
boards={}
for b in ['K1K2','K3Chain','K4','Map','Calls']:
    for l in open(f'{repo}/Boards/{b}/FILES.txt'):
        if l.startswith('#'): continue
        if not l.strip(): continue
        sha,path=l.rstrip("\n").split("  ",1); ent=path.endswith("  [entry]"); path=path.replace("  [entry]","")
        e=boards.setdefault(path,{'sha256':sha,'boards':[],'entry_of':[]}); e['boards'].append(b)
        if ent: e['entry_of'].append(b)
def header(path):
    s=open(f'{repo}/{path}').read()
    h=s[s.find('/-')+2:s.find('-/')] if s.lstrip().startswith('/-') else ''
    out={}
    for key in ['title','status']:
        m=re.search(r'^'+key+r':(.*(?:\n (?!\S+:).*)*)',h,re.M)
        if m: out[key]=re.sub(r'\s+',' ',m.group(1)).strip()
    return out
recs=[]
for m in sorted(bymod):
    path='Chain/'+m.replace('.','/')+'.lean'
    if not os.path.exists(f'{repo}/{path}'): print('missing',path); continue
    b=boards.get(path,{'boards':[],'sha256':None})
    r={'module':m,'path':path,'sha256':b['sha256'],'boards':b['boards'],'entry_of':b.get('entry_of',[]),**header(path),
       'theorems':sorted(bymod[m]['theorems'],key=lambda t:t['name']),'definitions':sorted(bymod[m]['definitions'])}
    recs.append(r)
std={'propext','Classical.choice','Quot.sound'}
bad=[t['name'] for r in recs for t in r['theorems'] if set(t['axioms'])-std]
nT=sum(len(r['theorems']) for r in recs); nD=sum(len(r['definitions']) for r in recs)
doc={'about':'Index of the Lean modules under the five boards of The Quantum Chain: each module with its path, sha256, the boards whose import closure contains it, its header title and status, its theorems with the axioms each depends on, and its definitions. Auto-generated declarations (equation lemmas, matchers, recursors, instances) are omitted. Generated from the build; do not edit by hand.',
 'release':'after v1.0 (BASIS 35)','lean':'v4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474',
 'counts':{'modules':len(recs),'theorems':nT,'definitions':nD,'theorems_outside_the_standard_three':len(bad)},
 'modules':recs}
json.dump(doc,open(f'{repo}/index.json','w'),indent=1,ensure_ascii=False)
