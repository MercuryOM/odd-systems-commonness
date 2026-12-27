"""From this folder: python -B audit.py. No network or package manager is used."""
import sys, time, re, json, hashlib, shutil
if not __debug__: raise RuntimeError('Run without -O')
sys.dont_write_bytecode=True
sys.argv.append('--clean')
import build as b
root,out=b.root,b.out
print('checking',out,flush=True)
t=time.monotonic()
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for block in iter(lambda:f.read(2**20),b''): h.update(block)
 return h.hexdigest()
sources=sorted(root.glob('*.lean'))
files=[p.name for p in sources]+['audit.py','build.py','lean-toolchain']
def hashes(base):return {f:digest(base/f) for f in files}
start=hashes(root)
deps={}
names=[]
for p in sources:
 s=p.read_text(encoding='utf8')
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide|unsafe|extern|run_cmd|opaque|implemented_by|elab|macro|sorryAx)\b|#(eval|exit)|skipKernelTC',s),p
 deps[p.stem]=[d for d in re.findall(r'^import\s+(\S+)',s,re.M) if not d.startswith('Mathlib.')]
 ns=None
 for line in s.splitlines():
  if line.startswith('namespace '):ns=line.split()[1]
  line=line.removeprefix('@[simp] ')
  if line.startswith(('theorem ','lemma ')):
   assert ns
   names.append(ns+'.'+line.split()[1])
assert len(set(names))==len(names)
assert { 'Two.'+n for n in 'full_model sparse_model necessity sufficiency paired_iff failure shortest_paired unique_iff uniform singleton_bad'.split() } <= set(names)
order=[]
def visit(m):
 if m in order:return
 for j in deps[m]:visit(j)
 order.append(m)
visit('Ramsey')
assert set(order)==set(deps)
for f in files[-3:]:shutil.copyfile(root/f,out/f)
report={'version':b.run(['lean.exe','--version'],check=True,capture_output=True).stdout.decode().strip(),
        'modules':order,'sourceSHA256':start,'threads':1,'cache':str(b.pkgs),'packages':{},'compileSeconds':{}}
for p in sorted(b.pkgs.iterdir()):
 head=p/'.git/HEAD'
 if head.is_file():
  ref=head.read_text().strip()
  if ref.startswith('ref: ') and (p/'.git'/ref[5:]).is_file():ref=(p/'.git'/ref[5:]).read_text().strip()
  report['packages'][p.name]=ref
def save():
 report['totalSeconds']=round(time.monotonic()-t,2)
 (out/'audit.json').write_text(json.dumps(report,indent=2),encoding='utf8')
for m in order:
 u=time.monotonic()
 b.build(m)
 msg=(out/(m+'.log')).read_text(encoding='utf8')
 assert not re.search('warning:|error:|sorryAx|trustCompiler',msg),m
 report['compileSeconds'][m]=round(time.monotonic()-u,2)
assert start==hashes(root)==hashes(out)
(out/'Check.lean').write_text('import Ramsey\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf8')
with (out/'Check.log').open('wb') as f:
 b.run(['lean.exe','-j1','Check.lean'],stdout=f,stderr=b.sp.STDOUT,check=True)
ax={}
for line in (out/'Check.log').read_text(encoding='utf8').splitlines():
 z=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
 if z:ax[z[1]]=z[2].split(', ')
 else:
  z=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
  assert z,line
  ax[z[1]]=[]
assert set(names)==set(ax)
assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in ax.values())
report['axioms']=ax
report['clean']=True
save()
print('Clean build:',len(order),'modules,',len(ax),'declarations',flush=True)
data=out/'proof.jsonl'
with data.open('wb') as f,(out/'export.log').open('wb') as err:
 b.run(['leanexport.exe','Ramsey','--',*names],stdout=f,stderr=err,check=True)
report.update(exportBytes=data.stat().st_size,exportSHA256=digest(data))
save()
print('Export:',report['exportBytes'],flush=True)
with (out/'replay.log').open('wb') as f:
 r=b.run(['leanchecker.exe','--silent','--from-export',str(data)],stdout=f,stderr=b.sp.STDOUT)
report['replayExitCode']=r.returncode
assert start==hashes(root)==hashes(out)
save()
r.check_returncode()
if '--keep' not in sys.argv:data.unlink()
print('Replay passed',report['totalSeconds'],'seconds',flush=True)
