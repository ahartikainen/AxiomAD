#!/usr/bin/env python3
"""Generate the README atlas and an offline, searchable verification dashboard.

Read-only with respect to certification registries. A successful campaign is
historical component evidence, not a whole-group or whole-library L4 claim.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
from html import escape
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = 'research/verification/'
CAMPAIGN = 'research/l4-campaign/'
PROGRESS = 'research/progress/'
BATCH = 'research/proof-batches/'
LEDGER = PROGRESS + 'campaign-evidence.json'
HISTORICAL = CAMPAIGN + 'historical-obligations.json'
LIVE = PROGRESS + 'live-scope.json'
HTML = 'docs/verification-progress.html'
SVG = 'docs/verification-progress.svg'
BEGIN = '<!-- verification-progress:begin -->'
END = '<!-- verification-progress:end -->'
PALETTE = {0: '#a5b0bf', 1: '#e5a13b', 2: '#9869d5', 3: '#4685cf',
           4: '#26985b', 5: '#0d9488', 6: '#176a63', None: '#d9e0e8'}
READINESS = {
    'specification_review_required': 'Specification review',
    'implementation_required': 'Missing implementation',
    'reference_and_native_derivatives_required': 'Derivative correspondence',
    'numerical_provider_or_trace_proof_required': 'Numerical / trace proof',
    'native_correspondence_required': 'Native correspondence',
    'shared_contract_required': 'Shared contracts',
    'certification_blocked': 'Certification gates',
}
DIMS = ('spec', 'lowering', 'admission', 'derivatives', 'numerical', 'certify')
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def raw(root, name):
    p = Path(name)
    require(not p.is_absolute() and '..' not in p.parts, f'unsafe path: {name}')
    q = root / p
    require(q.is_file() and q.resolve().is_relative_to(root.resolve()), f'missing source: {name}')
    return q.read_bytes()


def load(root, name):
    return json.loads(raw(root, name))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def indexed(rows, key):
    result = {}
    for r in rows:
        i = r[key]
        require(isinstance(i, str) and i and i not in result, f'duplicate or invalid {key}: {i}')
        result[i] = r
    return result


def item(ident, group, title=None, level=None, status='Unassessed', **extra):
    return dict(id=ident, title=title or ident, group=group, level=level,
                status=status, **extra)


def scope_rows(root, maturity, coverage, native):
    original = raw(root, HISTORICAL)
    baseline = load(root, CAMPAIGN + 'registration-baseline.json')
    require(digest(original) == baseline['historical_obligations_sha256'], 'historical inventory checksum mismatch')
    historical = indexed(json.loads(original), 'id')
    selected = HISTORICAL
    if (root / LIVE).is_file():
        doc = load(root, LIVE)
        require(doc['integrity_status'] == 'passed' and doc['certification'] == 'planning_only'
                and doc['whole_library_l4'] is False, 'invalid live scope review')
        selected = LIVE
        rows = indexed(doc['scope_items'], 'id')
    else:
        rows = historical
    require(set(historical) <= set(rows), 'historical closure obligations disappeared; review migration')
    # Reconcile the complete roster against the current source inventories,
    # rather than silently drawing a stale historical snapshot.
    expected = {'whole-library:l4'} | {k for k in rows if k.startswith('shared:')}
    for name in maturity:
        expected.add('maturity:' + name)
    for g, group in coverage.items():
        expected.add('category:' + g)
        for op in group['operations']:
            expected.update('operation:' + op + ':' + d for d in DIMS)
            if group['after'] == 'missing_dedicated':
                expected.add('operation:' + op + ':implementation')
    for h in native['algorithms']:
        expected.add('helper:' + h['id'])
        expected.update('caller:' + h['id'] + ':' + p for p in h['callers'])
    expected.update('conditional:' + r['id'] for r in native['conditional'])
    require(expected == set(rows), 'scope changed: run --refresh-scope and review new/missing IDs; '
            f'missing={sorted(expected-set(rows))}, extra={sorted(set(rows)-expected)}')
    result = []
    for ident, r in sorted(rows.items()):
        require(r['status'] == 'scope_closure_open', f'{ident}: reviewed closure policy must be extended before promotion')
        require(r['readiness'] in READINESS and r['contract'], f'invalid obligation: {ident}')
        require(set(r['depends_on']) <= set(rows), f'unknown dependency: {ident}')
        support = r['historical_support']
        result.append(item(ident, READINESS[r['readiness']], status='Open - level not assessed',
                           evidence='historical' if support else 'none', description=r['contract'],
                           depends_on=r['depends_on'], supporting_proofs=support,
                           sources=r['reviewed_sources']))
    return result, selected, baseline


def validate_receipt(root, entry, repository):
    name = entry['manifest']
    require(name.startswith(BATCH) and name.endswith('.json'), 'not a proof batch manifest')
    b = raw(root, name)
    require(digest(b) == entry['manifest_sha256'], f'audited manifest changed: {name}; retain an immutable reviewed copy')
    manifest = json.loads(b)
    problems = indexed(manifest['problems'], 'id')
    s = entry['summary']
    require(s['repository'] == repository and s['batch_id'] == manifest['batch_id']
            and HEX40.fullmatch(s['commit']) and HEX64.fullmatch(s['plan_sha256'])
            and isinstance(s['run_id'], int) and s['run_id'] > 0 and s['run_attempt'] > 0,
            'invalid run identity or manifest binding')
    require(s['all_shards_collected'] is True and not s['missing_shards']
            and s['expected_shards'] == s['collected_shards']
            and len(set(s['expected_shards'])) == len(s['expected_shards']) > 0
            and s['proof_batch_status'] == 'passed', 'batch did not pass completely')
    kinds = Counter(p.get('kind', 'lean') for p in problems.values())
    require(set(kinds) <= {'lean', 'command'}, 'unknown proof batch kind')
    require(s['counts'] == {'proved': kinds['lean'], 'check_passed': kinds['command'],
                           'failed': 0, 'blocked': 0, 'not_run': 0, 'running': 0},
            'not a successful full-manifest run')
    return problems, s


def problem_hash(problem):
    return digest(json.dumps(problem, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode())


def campaign_rows(root, ledger):
    require(ledger['schema_version'] == 1, 'unknown campaign evidence schema')
    repository = ledger['repository']
    rows = {}
    runs = []
    seen_runs = set()
    for entry in sorted(ledger['runs'], key=lambda e: (e['summary']['created_at'], e['summary']['run_id'], e['summary']['run_attempt'])):
        problems, s = validate_receipt(root, entry, repository)
        key = (s['run_id'], s['run_attempt'])
        require(key not in seen_runs, 'duplicate run receipt')
        seen_runs.add(key)
        new = 0
        for ident, p in problems.items():
            ph = problem_hash(p)
            # Repeated replays are not new work items. A changed target is
            # distinguished by its definition hash, not silently counted as passed.
            k = ident + '@' + ph
            if k not in rows:
                rows[k] = item(ident, s['batch_id'], status='Historical batch pass', evidence='campaign',
                               description='Lean proof candidate' if p.get('kind', 'lean') == 'lean' else 'Executable audit / regression check',
                               sources=[entry['manifest']], theorems=p.get('theorems', []), definition_sha256=ph,
                               depends_on=p.get('depends_on', []), runs=[])
                new += 1
            rows[k]['runs'].append(s['run_id'])
        runs.append(dict(batch_id=s['batch_id'], run_id=s['run_id'], commit=s['commit'],
                         attempt=s['run_attempt'], date=s['created_at'], counts=s['counts'],
                         targets=len(problems), new_targets=new, manifest=entry['manifest']))
    pointer = raw(root, BATCH + 'current.txt').decode().strip()
    require(pointer.startswith(BATCH) and pointer.endswith('.json'), 'invalid current manifest pointer')
    active = load(root, pointer)
    for ident, p in indexed(active['problems'], 'id').items():
        ph = problem_hash(p)
        k = ident + '@' + ph
        if k not in rows:
            rows[k] = item(ident, active['batch_id'], status='Awaiting reviewed run',
                           description='Current manifest target has no matching successful receipt.',
                           evidence='none', sources=[pointer], definition_sha256=ph,
                           theorems=p.get('theorems', []), depends_on=p.get('depends_on', []), runs=[])
    # Keep one unique UI identifier even when a target definition has changed.
    for k, r in rows.items():
        r['key'] = k
    return sorted(rows.values(), key=lambda r: (r['group'], r['id'], r['key'])), runs, pointer


def build(root=ROOT):
    root = Path(root)
    maturity_doc = load(root, BASE + 'maturity.json')
    maturity = indexed(maturity_doc['operations'], 'operation')
    coverage = indexed(load(root, BASE + 'implementation-coverage.json')['groups'], 'group')
    native = load(root, BASE + 'native-registry.json')
    cases = indexed(load(root, 'research/mathlib/cases.json')['cases'], 'id')
    ledger = load(root, LEDGER)
    levels = maturity_doc['levels']
    require(set(levels) == {str(i) for i in range(7)}, 'maturity level definitions changed; review palette')
    groups, paths = [], []
    for name, g in sorted(maturity.items()):
        lev = g['verified_reference_level']
        require(type(lev) is int and lev in range(4), f'invalid reference maturity: {name}')
        l4 = g.get('native_l4', {})
        require(l4.get('complete') is not True, f'{name}: whole-group promotion requires a reviewed certification gate')
        groups.append(item(name, 'Reference maturity groups', level=lev, status='Scoped reference; whole group open', evidence='registered',
                           description=g['scope'], remaining=g['remaining'],
                           supporting_proofs=g['research_cases'], sources=[BASE+'maturity.json'],
                           native_status=g['native_status']))
        for ident, claim in sorted(l4.get('verified_scoped_paths', {}).items()):
            require(claim['level'] == 4 and claim['complete'] is True, f'invalid registered L4 path: {ident}')
            require(all(claim.get(k) for k in ('scope', 'excluded', 'trusted_boundary', 'theorems', 'proof_lock', 'rust_source', 'audit')),
                    f'incomplete scoped path: {ident}')
            paths.append(item(ident, 'Registered native L4 paths', level=4,
                              status='Registered L4 - bounded scope', evidence='registered', description=claim['scope'],
                              exclusions=claim['excluded'], trusted_boundary=claim['trusted_boundary'],
                              theorems=claim['theorems'], sources=[claim['rust_source'], claim['proof_lock']],
                              parent=name, audit=claim['audit']))
    indexed(paths, 'id')
    linked = defaultdict(list)
    for ident, c in cases.items():
        for op in c.get('operations', []):
            linked[op].append(ident)
    ops = []
    for group, r in sorted(coverage.items()):
        for label in sorted(r['operations']):
            ops.append(item(label, group, status=r['after'], description=r['scope'], remaining=r['remaining'],
                            sources=r['reviewed_sources'], supporting_proofs=sorted(linked[label]),
                            evidence='historical' if linked[label] else 'none'))
    require(set(indexed(ops, 'id')) == set(linked), 'implementation coverage / case registry disagreement')
    obligations, scope_source, baseline = scope_rows(root, maturity, coverage, native)
    helpers = [item(h['id'], 'Registered native helper contracts', status='Helper theorem registered; caller closure open',
                    description='Native helper contract, not certification of every caller.', evidence='historical',
                    theorems=[h['theorem']], sources=[h['source'], *h['callers']],
                    native_status=h.get('caller_status', 'unassessed')) for h in native['algorithms']]
    indexed(helpers, 'id')
    case_items = [item(ident, 'Mathlib research cases', status='Registered research case; level not assigned',
                       evidence='historical', description=r.get('scope', 'No scope specified'),
                       theorems=r.get('theorems', []), sources=['research/mathlib/'+r['file']],
                       operations=r.get('operations', [])) for ident, r in sorted(cases.items())]
    facade_file = 'research/runtime/axiomad/operation-registry.csv'
    facade_rows = list(csv.DictReader(raw(root, facade_file).decode().splitlines()))
    facade = [item(r['operation'], 'Unified Rust facade', status=r['facade_formal_status'],
                   description=r['shape_rule'], sources=[facade_file],
                   native_status=', '.join(k for k, v in r.items() if v == 'true') or 'No listed backend') for r in facade_rows]
    indexed(facade, 'id')
    campaign, runs, pointer = campaign_rows(root, ledger)
    source_names = [BASE+'maturity.json', BASE+'implementation-coverage.json', BASE+'native-registry.json',
                    'research/mathlib/cases.json', facade_file, HISTORICAL, CAMPAIGN+'registration-baseline.json',
                    scope_source, LEDGER, BATCH+'current.txt', pointer, *[x['manifest'] for x in ledger['runs']]]
    counts = dict(maturity_groups=len(groups), scoped_l4_paths=len(paths), operation_labels=len(ops),
                  implementation_groups=len(coverage), obligations=len(obligations),
                  historical_support=sum(r['evidence']=='historical' for r in obligations),
                  missing_implementations=sum(r['status']=='missing_dedicated' for r in ops),
                  native_helpers=len(helpers), helper_caller_files=sum(len(h['callers']) for h in native['algorithms']),
                  conditional_obligations=len(native['conditional']), research_cases=len(case_items), facade_operations=len(facade),
                  historical_proof_targets=baseline['historical_proofs'], campaign_runs=len(runs),
                  campaign_passed=sum(r['evidence']=='campaign' for r in campaign),
                  campaign_pending=sum(r['evidence']=='none' for r in campaign))
    return dict(schema_version=1, repository=ledger['repository'], level_definitions=levels,
                palette={str(k) if k is not None else 'unknown': v for k,v in PALETTE.items()},
                counts=counts, scope_source=scope_source, current_manifest=pointer,
                whole_library_l4=False, whole_group_l4=0,
                sources={name:digest(raw(root, name)) for name in sorted(set(source_names))}, runs=runs,
                views=[dict(id='maturity', name='Registered maturity', items=groups+paths),
                       dict(id='scope', name='Closure obligations', items=obligations),
                       dict(id='operations', name='Operation coverage', items=ops),
                       dict(id='campaign', name='Campaign evidence', items=campaign),
                       dict(id='helpers', name='Native helpers', items=helpers),
                       dict(id='cases', name='Research cases', items=case_items),
                       dict(id='facade', name='Rust facade', items=facade)])


def make_svg(data):
    """GitHub-safe, script-free dot atlas. Each primary item appears once per view."""
    c = data['counts']
    W = 1080
    parts = []
    def txt(x, y, text, size=14, color='#334155', weight=400):
        parts.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}">{escape(str(text))}</text>')
    def circle(x,y,r,row):
        lev=row.get('level'); evidence=row.get('evidence')
        stroke = '#7389a2' if evidence=='historical' else '#64748b' if evidence=='campaign' else '#c2ccd8' if lev is None else PALETTE[lev]
        sw = 1.7 if evidence in ('historical','campaign') else 0.7
        title = f"{row['id']} | {('L'+str(lev)) if lev is not None else 'Unassessed'} | {row['status']}"
        parts.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{PALETTE[lev]}" stroke="{stroke}" stroke-width="{sw}"><title>{escape(title)}</title></circle>')
    views = {v['id']:v for v in data['views']}
    def section(y,title,subtitle,groups,cols=57,spacing=13.2,r=4.8):
        # Reserve space for labels so the atlas is readable even when embedded.
        rows = sum(max(1,(len(items)+cols-1)//cols) for _,items in groups)
        height = 66 + len(groups)*11 + rows*spacing + 15
        parts.append(f'<rect x="22" y="{y}" width="1036" height="{height:.1f}" rx="12" fill="#ffffff" stroke="#e1e7ef"/>')
        txt(42,y+29,title,19,'#172a46',650); txt(42,y+48,subtitle,12,'#586b83')
        yy=y+70
        for name,items in groups:
            nrows=max(1,(len(items)+cols-1)//cols)
            txt(42,yy+4,f'{name}  ({len(items)})',12,'#334155',550)
            for i,row in enumerate(items):
                circle(306+(i%cols)*spacing,yy+(i//cols)*spacing,r,row)
            yy += nrows*spacing+11
        return y+height+14
    txt(24,36,'AxiomAD  /  verification atlas',29,'#14283e',700)
    txt(24,59,'Full reviewed inventory  |  maturity levels are scoped, not a completion percentage',14,'#53677f')
    for i,(label,n) in enumerate([('Registered L4 paths',c['scoped_l4_paths']),('Reference groups',c['maturity_groups']),('Open closure tasks',c['obligations']),('Operation labels',c['operation_labels'])]):
        x=24+i*264
        parts.append(f'<rect x="{x}" y="77" width="246" height="76" rx="10" fill="#ffffff" stroke="#e1e7ef"/>')
        txt(x+16,110,f'{n:,}',25,'#1d6f49' if i==0 else '#172a46',700); txt(x+16,135,label,13,'#53677f')
    x=33
    for lev in range(7):
        circle(x,174,5.3,{'id':f'L{lev}','level':lev,'status':data['level_definitions'][str(lev)]})
        txt(x+10,178,f'L{lev}',12); x+=58
    circle(x+5,174,5.3,{'id':'Unassessed','status':'Unassessed'});txt(x+16,178,'Unassessed / open',12);x+=173
    circle(x,174,5.3,{'id':'Historical support','status':'Historical support','evidence':'historical'});txt(x+11,178,'Supporting evidence (outline)',12)
    y=194
    maturity = views['maturity']['items']
    y=section(y,'Registered maturity','One dot per registered group or bounded native path. Only registered L4 paths are green.',
              [(g,[r for r in maturity if r['group']==g]) for g in ('Reference maturity groups','Registered native L4 paths')])
    y=section(y,'Whole-library closure obligations','All known reviewed closure tasks. Outlined dots have historical proof support; no task level is inferred.',
              [(g,[r for r in views['scope']['items'] if r['group']==g]) for g in READINESS.values()])
    opgroups=defaultdict(list)
    for r in views['operations']['items']:opgroups[r['status']].append(r)
    y=section(y,'Operation coverage','All reviewed operation labels, including missing dedicated implementations. Availability is not maturity.',
              [(k.replace('_',' ').capitalize(),v) for k,v in sorted(opgroups.items())])
    camp=views['campaign']['items']; campgroups=defaultdict(list)
    for r in camp:campgroups[r['group']].append(r)
    y=section(y,'Incremental proof campaign','One dot per distinct audited target definition, repeated replays deduplicated. Outlined = reviewed batch pass.',
              [(k.replace('l4-expansion-05-07-',''),v) for k,v in sorted(campgroups.items())])
    y=section(y,'Additional registered inventories','Detailed entries, proof statements and remaining scope are available in the offline dashboard.',
              [(g,views[k]['items']) for g,k in [('Native helper contracts','helpers'),('Mathlib research cases','cases'),('Unified Rust facade','facade')]])
    date=data['runs'][-1]['date'][:10] if data['runs'] else 'No reviewed runs'
    txt(24,y+5,f'Whole-library L4: OPEN  |  Latest reviewed campaign: {date}  |  {c["historical_proof_targets"]:,} historical proof targets (support only)',13,'#53677f')
    H=int(y+26)
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-labelledby="atlas-title atlas-desc" font-family="Arial, Helvetica, sans-serif"><title id="atlas-title">AxiomAD verification progress</title><desc id="atlas-desc">{c["scoped_l4_paths"]} registered scoped L4 paths, {c["obligations"]} open closure tasks. Whole-library L4 remains open.</desc><rect width="100%" height="100%" fill="#f4f7fb"/>'+''.join(parts)+'</svg>\n'


def make_html(root,data):
    template=raw(root,PROGRESS+'dashboard.html.in').decode()
    marker='__AXIOMAD_PROGRESS_DATA__'
    require(template.count(marker)==1,'invalid dashboard template marker')
    payload=json.dumps(data,ensure_ascii=True,separators=(',',':')).replace('<','\\u003c').replace('>','\\u003e').replace('&','\\u0026')
    return template.replace(marker,payload)


def readme_section(data):
    c=data['counts']; last=data['runs'][-1] if data['runs'] else None
    recent=f' Latest reviewed batch: [run {last["run_id"]}](https://github.com/{data["repository"]}/actions/runs/{last["run_id"]}).' if last else ''
    return f'''{BEGIN}
## Verification progress — whole library

[![AxiomAD whole-library verification atlas: {c['scoped_l4_paths']} scoped L4 paths; {c['obligations']} open closure tasks]({SVG})]({HTML})

**{c['scoped_l4_paths']} registered scoped L4 paths** · {c['maturity_groups']} reference maturity groups · {c['operation_labels']} operation labels · {c['obligations']:,} open closure obligations. **Whole-library L4 remains open.**{recent}

[Interactive offline dashboard]({HTML}) (download the HTML and open it in a browser). Each circle is an item in its own inventory; click to inspect the scope, dependencies, evidence and remaining work. Green means registered native L4 for that exact scope. Other colors represent registered L0–L3/L5–L6; grey means no item-level maturity assessment. Outlines indicate supporting evidence, not certification. Counts across overlapping inventories must not be added as a completion percentage.

Regenerate both views after registry changes or successful proof runs:

```sh
python scripts/update_verification_progress.py
# After a successful full proof-batch run (requires gh and the audited commit locally):
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

See the [dashboard maintenance notes](research/progress/README.md) for scope reconciliation and the evidence policy.
{END}'''


def update_readme(text,section):
    if BEGIN in text or END in text:
        require(text.count(BEGIN)==text.count(END)==1 and text.index(BEGIN)<text.index(END),'invalid README markers')
        return text[:text.index(BEGIN)]+section+text[text.index(END)+len(END):]
    marker='## Unified Rust API (rounds 102–107)'
    require(text.count(marker)==1,'README insertion point changed; add the generated markers explicitly')
    return text.replace(marker,section+'\n\n'+marker,1)


def parse_summary(log):
    # GitHub logs may prefix each line with a timestamp and/or job and step.
    # Parse complete JSON objects starting on a log line, never regex-extract
    # individual proof counts from arbitrary text.
    lines=log.splitlines()
    clean=[]
    for line in lines:
        line=re.sub(r'\x1b\[[0-9;]*m','',line)
        line=re.sub(r'^.*?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s','',line)
        clean.append(line)
    s='\n'.join(clean); decoder=json.JSONDecoder(); found=[]
    for m in re.finditer(r'(?m)^\s*\{',s):
        try: v,_=decoder.raw_decode(s,m.end()-1)
        except (json.JSONDecodeError,ValueError): continue
        if isinstance(v,dict) and {'proof_batch_status','all_shards_collected','counts','batch_id','run_id','commit'}<=v.keys():
            found.append(v)
    require(len(found)==1,'expected exactly one complete combined proof-batch summary')
    return found[0]


def record_run(root,run_id):
    ledger=load(root,LEDGER); repo=ledger['repository']
    def gh(*args): return subprocess.check_output(['gh',*args],cwd=root,text=True)
    meta=json.loads(gh('api',f'repos/{repo}/actions/runs/{run_id}'))
    require(meta['id']==run_id and meta['name']=='AxiomAD proof batch' and meta['status']=='completed'
            and meta['conclusion']=='success','not a successful AxiomAD proof batch')
    jobs=json.loads(gh('api',f'repos/{repo}/actions/runs/{run_id}/attempts/{meta["run_attempt"]}/jobs?per_page=100'))['jobs']
    combines=[j for j in jobs if j['name']=='Combine proof evidence and verify replacement']
    require(len(combines)==1 and combines[0]['conclusion']=='success','missing successful combine job')
    summary=parse_summary(gh('run','view',str(run_id),'--repo',repo,'--job',str(combines[0]['id']),'--log'))
    require(summary['run_id']==run_id and summary['commit']==meta['head_sha'] and summary['run_attempt']==meta['run_attempt'],'combined summary identity mismatch')
    batch=summary['batch_id'];require(re.fullmatch(r'[A-Za-z0-9._-]+',batch) is not None,'unsafe batch id')
    manifest=BATCH+batch+'.json'
    audited=subprocess.check_output(['git','show',meta['head_sha']+':'+manifest],cwd=root)
    require(audited==raw(root,manifest),'working manifest differs from audited commit')
    entry={'manifest':manifest,'manifest_sha256':digest(audited),'summary':summary}
    validate_receipt(root,entry,repo)
    old=[x for x in ledger['runs'] if (x['summary']['run_id'],x['summary']['run_attempt'])==(run_id,meta['run_attempt'])]
    if old:
        # Idempotent recording (the initial curated receipt may omit artifact prefix).
        require(old[0]['manifest_sha256']==entry['manifest_sha256'] and old[0]['summary']['commit']==summary['commit'] and old[0]['summary']['counts']==summary['counts'],'conflicting existing run receipt')
        return
    ledger['runs'].append(entry)
    (root/LEDGER).write_text(json.dumps(ledger,sort_keys=True,indent=2)+'\n',encoding='utf-8')


def refresh_scope(root):
    # Reuse the repository's existing reviewed live-inventory builder.
    # It intentionally refuses unreviewed changes and promotions.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/'live.json'
        subprocess.run([sys.executable,str(root/BATCH/'l4-campaign/review.py'),'--output',str(p)],cwd=root,check=True)
        d=json.loads(p.read_bytes())
        require(d['integrity_status']=='passed' and d['certification']=='planning_only' and d['whole_library_l4'] is False,'live review failed')
        (root/LIVE).write_text(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n',encoding='utf-8')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true',help='Fail if generated files differ; never modify files')
    p.add_argument('--record-run',type=int,help='Read a successful full GitHub Actions run through gh, then regenerate')
    p.add_argument('--refresh-scope',action='store_true',help='Rebuild the live reviewed scope inventory before regeneration')
    a=p.parse_args()
    require(not a.check or not (a.record_run or a.refresh_scope),'--check is read-only')
    if a.record_run: record_run(ROOT,a.record_run)
    if a.refresh_scope: refresh_scope(ROOT)
    data=build(ROOT)
    outputs={SVG:make_svg(data),HTML:make_html(ROOT,data),'README.md':update_readme((ROOT/'README.md').read_text(encoding='utf-8'),readme_section(data))}
    stale=[]
    for name,content in outputs.items():
        path=ROOT/name; old=path.read_text(encoding='utf-8') if path.is_file() else None
        if old!=content:
            stale.append(name)
            if not a.check:
                path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content,encoding='utf-8')
    if a.check and stale:
        raise SystemExit('Regenerate verification progress: '+', '.join(stale))
    print(json.dumps(data['counts'],sort_keys=True,indent=2))


if __name__=='__main__':main()
