"""lists.py [SIZE]: from census.py's reports, the lists alive at each program's peak. Every block but a run of
cells counts as a list. "saved" is 16 bytes a list, and 32 where the site's lists hold heap values, which was
read by hand from `faun emit storage` and is written down here."""
import json,glob,os,sys
S="SCRATCH"; size=sys.argv[1] if len(sys.argv)>1 else "full"
heap={"csv-stats":["seq.begin.3"],"save-load":["seq.begin.3"],"concordance":["seq.begin.3","seq.grow.3"],
      "scene":["range_from.forward+List.map_with_state.forward"],"json":["seq.begin.2","seq.begin.3"]}
rows=[]
for f in glob.glob(f"{S}/m/census/*.{size}.json"):
    p=os.path.basename(f).split(".")[0]; d=json.load(open(f)); peak=d["peak_live"]; n=held=made=saved=0
    for i,s in enumerate(d["sites"]):
        if s["caller"]=="cell.run": continue
        n+=peak["blocks_by_site"][i]; held+=peak["by_site"][i]; made+=s["acquisitions"]
        saved+=peak["blocks_by_site"][i]*(32 if s["caller"] in heap.get(p,[]) else 16)
    rows.append((p,n,held/n if n else 0,saved/2**20,peak["live"]/2**20,made))
print(f"{'program':20} {'lists':>9} {'mean bytes':>11} {'saved MB':>8} {'live MB':>8} {'':6} {'made':>10}")
for p,n,mean,saved,live,made in sorted(rows,key=lambda r:-r[3]):
    print(f"{p:20} {n:9} {mean:11.0f} {saved:8.1f} {live:8.1f} {100*saved/live if live else 0:5.1f}% {made:10}")
