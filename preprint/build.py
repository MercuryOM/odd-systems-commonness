"""Build the anonymous paper with Tectonic. Run from any working directory."""
from pathlib import Path
import os,subprocess,sys,tempfile
root=Path(__file__).resolve().parent
if sys.argv[1:] not in ([],['--offline']):
    sys.exit("Usage: python -B build.py [--offline]")
with tempfile.TemporaryDirectory(dir=root) as tmp:
    conf=Path(tmp)/'fonts.conf'
    conf.write_text('<?xml version="1.0"?>\n<fontconfig><cachedir prefix="relative">.</cachedir></fontconfig>\n',encoding='utf8')
    env=dict(os.environ,TEMP=tmp,TMP=tmp,TMPDIR=tmp,SOURCE_DATE_EPOCH='1798416000',FONTCONFIG_FILE=str(conf))
    cmd=['tectonic']+(['-C'] if '--offline' in sys.argv else [])+['--keep-logs','directions.tex']
    subprocess.run(cmd,cwd=root,env=env,check=True)
    log=(root/'directions.log').read_text(encoding='utf8',errors='replace')
    for flag in ['Overfull','Underfull','LaTeX Warning:', 'Package hyperref Warning:', 'Missing character:']:
        if flag in log:
            sys.exit('Check directions.log for '+flag)

