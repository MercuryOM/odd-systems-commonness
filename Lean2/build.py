import os,sys,subprocess as sp,tempfile,re,hashlib,json,time,shutil
from pathlib import Path
root=Path(__file__).resolve().parent
sys.stdout.reconfigure(encoding="utf8")
home=Path.home()
bin=home/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin'
pkgs=Path(os.environ.get('F16_PACKAGES',Path(__file__).resolve().parent/'.lake/packages'))
clean='--clean' in sys.argv
out=Path(tempfile.mkdtemp(prefix='check-',dir=root)) if clean else root/'dev'
out.mkdir(exist_ok=True)
env=dict(os.environ,PATH=str(bin)+';'+os.environ['PATH'],LEAN_PATH=';'.join([str(out)]+[str(p/'.lake/build/lib/lean') for p in pkgs.iterdir() if p.is_dir()]),TEMP=str(out),TMP=str(out),TMPDIR=str(out),LEAN_NUM_THREADS='1')
def run(cmd,**kw):
 return sp.run([str(bin/cmd[0]),*cmd[1:]],cwd=out,env=env,creationflags=sp.BELOW_NORMAL_PRIORITY_CLASS,**kw)
def build(m):
 shutil.copyfile(root/(m+'.lean'),out/(m+'.lean'))
 t=time.monotonic()
 with (out/(m+'.log')).open('wb') as f:
  r=run(['lean.exe','-j1','-s32768','-DautoImplicit=false','-o',m+'.olean',m+'.lean'],stdout=f,stderr=sp.STDOUT)
 msg=(out/(m+'.log')).read_text(encoding='utf8')
 print(m,r.returncode,round(time.monotonic()-t,2),msg,flush=True)
 if r.returncode:sys.exit(1)
if __name__=='__main__':
 for m in sys.argv[1:]:
  if m!='--clean': build(m)
