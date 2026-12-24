"""Build docs/index.html, the website of the quantum chain, from the board READMEs.

One source of truth: the README of each board. This script reads its intro, status, diagram,
setting and theorem cards, and lays them out as one page with expanding layers per card.
Run once: (cd site && npm install); then: python3 site/build.py
"""
import re, html, json, os, pathlib, subprocess
import markdown

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPO = "https://github.com/Ethan-Brooke/The-Quantum-Chain/blob/main/"
PAGES = [("k1k2", "K1 · K2", "Boards/K1K2"), ("k3", "K3 chain", "Boards/K3Chain"),
         ("k4", "K4", "Boards/K4"), ("map", "Far end", "Boards/Map"), ("calls", "The calls", "Boards/Calls")]

def md(text, base):
    # display math fences -> $$ $$, mermaid fences -> placeholders, then Markdown with math kept verbatim
    text = re.sub(r"^([ \t]*)```math\n(.*?)\n[ \t]*```", lambda m: "\n" + m.group(1) + "$$\n" + re.sub(r"^\s*> ?", "", m.group(2), flags=re.M) + "\n" + m.group(1) + "$$\n", text, flags=re.S | re.M)
    # list continuations in the READMEs use three spaces; python-markdown wants four
    text = re.sub(r"^   (?=\S)", "    ", text, flags=re.M)
    # CommonMark lets a list follow a paragraph directly; python-markdown needs a blank line
    text = re.sub(r"^((?!\s*(?:[-*]|\d+\.)\s)\S[^\n]*)\n(?=\s*(?:-|\d+\.) )", r"\1\n\n", text, flags=re.M)
    out = markdown.markdown(text, extensions=["pymdownx.arithmatex", "tables", "sane_lists"],
                            extension_configs={"pymdownx.arithmatex": {"generic": True}})
    # relative links -> GitHub
    out = re.sub(r'href="(?!https?:|#)([^"]+)"', lambda m: f'href="{REPO}{base}/{m.group(1)}"', out)
    return out

def section(src, start, stops):
    i = src.find(start)
    if i < 0: return ""
    j = min([k for k in (src.find(s, i + len(start)) for s in stops) if k > 0] or [len(src)])
    return src[i + len(start):j].strip()

LAYERS = [("phys", "The physics", r"\*\*The physics\.\*\*"), ("math", "The math, step by step", r"\*\*The math, step by step"),
          ("lean", "In Lean", r"\*\*In Lean:?\*\*"), ("check", "Checked", r"\*\*Checked")]
TAILS = r"\*\*(What this (card|page) does not claim|Not done \(red\)|Not claimed|Its scope|This card is)"

def card(raw, base):
    title, body = raw.split("\n", 1)
    title = re.sub(r"^\d+\s*·\s*", "", title.strip())
    # the statement box is the leading blockquote
    lines = body.strip().split("\n"); k = 0
    while k < len(lines) and (lines[k].startswith(">") or not lines[k].strip()): k += 1
    box = "\n".join(l[1:].lstrip(" ") if l.startswith(">") else l for l in lines[:k])
    rest = "\n".join(lines[k:])
    marks = []
    for key, label, pat in LAYERS:
        for m in re.finditer(r"^" + pat, rest, re.M): marks.append((m.start(), key, label))
    for m in re.finditer(r"^" + TAILS, rest, re.M): marks.append((m.start(), "note", ""))
    marks.sort()
    parts = {}; notes = []
    lead = rest[:marks[0][0]] if marks else rest
    for n, (pos, key, label) in enumerate(marks):
        end = marks[n + 1][0] if n + 1 < len(marks) else len(rest)
        chunk = rest[pos:end].strip()
        if key == "note": notes.append(chunk); continue
        chunk = re.sub(r"^\*\*[^*]+\*\*:?\s*", "", chunk, count=1)
        m = re.match(r"^\(([^()]*(?:\([^()]*\)[^()]*)*)\)[.:]?\s*", chunk)
        if m:
            chunk = '<p class="src-line">' + ('Script: ' if key == 'check' else 'From ') + md(m.group(1), base)[3:-4] + '</p>\n\n' + chunk[m.end():]
        parts.setdefault(key, []).append(chunk)
    h = [f'<article class="card"><h3>{html.escape(title)}</h3><div class="box">{md(box, base)}</div>']
    if lead.strip(): h.append(md(lead, base))
    for key, label, _ in LAYERS:
        if key in parts:
            h.append(f'<details class="layer {key}"><summary>{label}</summary><div class="in">{md(chr(10).join(parts[key]), base)}</div></details>')
    for nt in notes: h.append(f'<div class="note">{md(nt, base)}</div>')
    h.append("</article>")
    return "\n".join(h)

def page(pid, label, base):
    src = (ROOT / base / "README.md").read_text()
    title = src.split("\n", 1)[0].lstrip("# ").strip()
    intro = section(src, src.split("\n", 1)[0], ["## The chain on this page", "> **Status.**"])
    status = re.search(r"^> \*\*Status\.\*\*(.*?)(?=\n\n)", src, re.S | re.M)
    status = re.sub(r"\n> ?", " ", status.group(1)).strip() if status else ""
    mer = re.search(r"```mermaid\n(.*?)```", src, re.S)
    mer = mer.group(1) if mer else ""
    mer = re.sub(r"    subgraph KEY.*?end\n(    KEY ~~~ \w+\n)?", "", mer, flags=re.S)
    mer = re.sub(r"<a href='[^']*'>(.*?)</a>", r"\1", mer)
    setting = section(src, "## The setting", ["## Theorem cards"])
    cards_src = section(src, "## Theorem cards", ["## Axiom audit"])
    if not cards_src:
        cards_src = ""
        extra = section(src, "## How the count has moved", ["## Axiom audit"])
        since = section(src, "## Since V1.6: K1 to K5 on one fragment, and the closing theorem", ["## How the count has moved"])
    else:
        extra = ""
    pieces = re.split(r"^### ", cards_src, flags=re.M)
    pre, cards = pieces[0], pieces[1:]
    tail = ""
    if cards:
        last = cards[-1]; m = re.search(r"^\*\*What this page does not claim.*", last, re.M | re.S)
        if m: tail, cards[-1] = m.group(0), last[:m.start()]
    h = [f'<section class="stage" id="{pid}"><header class="band shead"><h2>{html.escape(title)}</h2>{md(intro, base)}'
         f'<div class="status">{md(status, base)}</div><p class="src"><a href="{REPO}{base}/README.md">This page on GitHub, with its axiom audit and file list</a></p></header>']
    if mer: h.append(f'<div class="band dag"><pre class="mermaid">{html.escape(mer)}</pre></div>')
    h.append('<div class="band body">')
    if setting:
        setting = re.sub(r"^Symbols follow.*$", "", setting, flags=re.M)
        setting = re.sub(r"^> ?", "", setting, flags=re.M)
        h.append(f'<div class="setting"><h3>The setting</h3>{md(setting, base)}</div>')
    if extra and since: h.append(md("## Since V1.6: K1 to K5 on one fragment, and the closing theorem\n\n" + since, base))
    if extra: h.append(md("## How the count has moved\n" + extra, base))
    pre = re.sub(r"^Symbols follow.*$", "", pre, flags=re.M)
    if pre.strip(): h.append(md(pre, base))
    for c in cards: h.append(card(c, base))
    if tail: h.append(f'<div class="note">{md(tail, base)}</div>')
    h.append("</div></section>")
    return "\n".join(h)

def katex_all(doc):
    """Render every math span with KaTeX at build time, so the page shows typeset math with no script."""
    pat = re.compile(r'<(span|div) class="arithmatex">(.*?)</\1>', re.S)
    found = pat.findall(doc)
    items = []
    for tag, body in found:
        tex = html.unescape(body).strip()
        disp = tex.startswith("\\[")
        tex = tex[2:-2].strip()
        items.append([tex, disp])
    js = str(ROOT / "site" / "katex_render.js")
    env = dict(os.environ, NODE_PATH=os.environ.get("NODE_PATH", str(ROOT / "site" / "node_modules")))
    res = json.loads(subprocess.run(["node", js], input=json.dumps(items), capture_output=True, text=True, check=True, env=env).stdout)
    bad = [(i, r) for i, r in zip(items, res) if r.startswith("ERROR:")]
    for (tex, _), r in bad: print("KATEX", r[:160], "|", tex[:120])
    if bad: raise SystemExit(f"{len(bad)} math errors")
    it = iter(res)
    return pat.sub(lambda m: (f'<div class="math">{next(it)}</div>' if m.group(1) == "div" else next(it)), doc), len(items)

stages = "\n".join(page(*p) for p in PAGES)
nav = "".join(f'<a href="#{p}">{html.escape(l)}</a>' for p, l, _ in PAGES)
notation = md((ROOT / "NOTATION.md").read_text().split("\n", 1)[1], ".")
overview = md(section((ROOT / "README.md").read_text(), "## Overview", ["## Status, read before"]), ".")
tpl = (ROOT / "site" / "template.html").read_text()
out = tpl.replace("{{NAV}}", nav).replace("{{OVERVIEW}}", overview).replace("{{STAGES}}", stages).replace("{{NOTATION}}", notation)
out, nmath = katex_all(out)
print("typeset", nmath, "pieces of mathematics")
(ROOT / "docs").mkdir(exist_ok=True)
(ROOT / "docs" / "index.html").write_text(out)
print("wrote docs/index.html", len(out), "bytes")
