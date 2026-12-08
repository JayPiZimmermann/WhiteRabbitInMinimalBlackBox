#!/usr/bin/env python3
"""Preview a LessWrong-style Markdown draft in the browser.

The input uses the syntax of LessWrong's Markdown editor:

    $...$ and $$...$$            math (MathJax 3, as on the site)
    $`...`$                      inline math in GitHub's form
    [^name] / [^name]: text      footnotes, shown as hover cards
    +++ Title  ...  +++          collapsible section
    :::spoiler  ...  :::         spoiler block (revealed on hover)

The output is a single HTML file approximating the site's reading layout:
serif text column, math, footnote hover cards, word count. It is for fast
iteration only; paste the Markdown into a LessWrong draft (drafts stay
private) to see the exact rendering before publishing.

    python3 tools/lw_preview.py docs/lesswrong/post.md
    python3 tools/lw_preview.py docs/ARTICLE.md --tex-delimiters

Output goes to build/<name>.preview.html unless -o is given. MathJax loads
from a CDN, so formulas need a network connection.
"""

import argparse
import html
import os
import re
import sys
from pathlib import Path

import markdown

CODE = re.compile(r"(^```.*?^```[ \t]*$|`[^`\n]+`)", re.M | re.S)
DOLLAR_DISPLAY = re.compile(r"\$\$(.+?)\$\$", re.S)
DOLLAR_INLINE = re.compile(r"(?<![\\$])\$(?=\S)([^$\n]+?)(?<=\S)(?<!\\)\$(?![$\d])")
TEX_DISPLAY = re.compile(r"(?<!\\)\\\[(.+?)(?<!\\)\\\]", re.S)
TEX_INLINE = re.compile(r"(?<!\\)\\\((.+?)(?<!\\)\\\)", re.S)
TICK_INLINE = re.compile(r"\$`([^`\n]+)`\$")
PLACEHOLDER = "MATHPH{}X"
ROOT = Path(__file__).resolve().parents[1]
# An image linked from this repository's public copy (so that the link also works on the site).
PUBLIC_RAW = re.compile(r"https://raw\.githubusercontent\.com/[^/]+/" + re.escape(ROOT.name)
                        + r"/[^/]+/(.+)")


def slug(value, sep):
    """Heading anchor as LessWrong makes it ("The mirror test" -> The_mirror_test), with
    math placeholders and other non-word characters dropped so the id stays plain."""
    value = re.sub(PLACEHOLDER.format(r"\d+"), "", value)
    value = re.sub(r"[^\w\s-]", "", value).strip()
    return re.sub(r"\s+", "_", value)


def protect_math(text, tex_delimiters):
    """Replace math by placeholders so Markdown cannot touch it."""
    maths = []

    def stash(kind):
        def repl(m):
            maths.append((kind, m.group(1)))
            return PLACEHOLDER.format(len(maths) - 1)
        return repl

    text = TICK_INLINE.sub(stash("inline"), text)  # before code spans, whose backticks it uses
    parts = CODE.split(text)
    for i in range(0, len(parts), 2):  # odd indices are code
        part = parts[i]
        if tex_delimiters:
            part = TEX_DISPLAY.sub(stash("display"), part)
            part = TEX_INLINE.sub(stash("inline"), part)
        part = DOLLAR_DISPLAY.sub(stash("display"), part)
        part = DOLLAR_INLINE.sub(stash("inline"), part)
        parts[i] = part
    return "".join(parts), maths


def restore_math(body, maths):
    def display_block(m):
        kind, tex = maths[int(m.group(1))]
        if kind != "display":
            return m.group(0)
        return f'<div class="math-display">\\[{html.escape(tex)}\\]</div>'

    def anywhere(m):
        kind, tex = maths[int(m.group(1))]
        if kind == "display":
            return f"\\[{html.escape(tex)}\\]{m.group(2)}"
        math = f"\\({html.escape(tex)}\\)"
        if m.group(2):  # keep trailing punctuation on the same line as the math
            return f'<span class="nobr">{math}{m.group(2)}</span>'
        return math

    body = re.sub(r"<p>\s*MATHPH(\d+)X\s*</p>", display_block, body)
    return re.sub(r"MATHPH(\d+)X([,.;:!?)]*)", anywhere, body)


def collapsibles(text):
    """Turn +++ collapsible sections and :::spoiler blocks into HTML blocks."""
    out = []
    in_spoiler = False
    for line in text.split("\n"):
        m = re.match(r"^\+\+\+[ \t]*(.*?)[ \t]*$", line)
        if m and m.group(1):
            out += ["", '<details class="collapsible" markdown="1">',
                    f"<summary>{m.group(1)}</summary>", ""]
        elif m:
            out += ["", "</details>", ""]
        elif re.match(r"^:::[ \t]*spoiler[ \t]*$", line):
            out += ["", '<div class="spoiler" markdown="1">', ""]
            in_spoiler = True
        elif in_spoiler and re.match(r"^:::[ \t]*$", line):
            out += ["", "</div>", ""]
            in_spoiler = False
        else:
            out.append(line)
    return "\n".join(out)


def fix_image_paths(body, src_dir, out_dir):
    """Point relative image paths at the output folder. An image linked from this repository's
    public copy is shown from the local checkout when the file exists there, so the preview
    shows the figures as they are now, pushed or not."""
    def repl(m):
        src = html.unescape(m.group(2))
        public = PUBLIC_RAW.fullmatch(src)
        if public and (ROOT / public.group(1)).is_file():
            local = ROOT / public.group(1)
        elif re.match(r"^([a-z][a-z0-9+.-]*:|/|#)", src, re.I):
            return m.group(0)
        else:
            local = src_dir / src
        new = os.path.relpath(local.resolve(), out_dir.resolve())
        return f'{m.group(1)}{html.escape(Path(new).as_posix())}"'
    return re.sub(r'(<img\b[^>]*?\bsrc=")([^"]*)"', repl, body)


def word_count(protected):
    text = re.sub(r"MATHPH\d+X", " ", protected)
    text = re.sub(r"<[^>]+>", " ", text)  # HTML tags such as <details> are not words
    text = CODE.sub(" ", text)
    return len(re.findall(r"[A-Za-z0-9][A-Za-z0-9'’-]*", text))


PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title_text}</title>
<style>
:root {{
  --text: rgba(0,0,0,.87); --muted: rgba(0,0,0,.55); --rule: rgba(0,0,0,.12);
  --link: #3f7f51; --note-bg: #fff6d5; --note-edge: #d9a400;
  --serif: "Warnock Pro", "Palatino Linotype", Palatino, P052, "URW Palladio L",
           "TeX Gyre Pagella", "Book Antiqua", Georgia, serif;
  --sans: "Gill Sans", "Gill Sans Nova", Calibri, "Segoe UI", system-ui, sans-serif;
}}
html {{ background: #fff; }}
body {{ margin: 0; color: var(--text); font-family: var(--serif); }}
.page {{ max-width: 682px; margin: 0 auto; padding: 64px 24px 160px; }}
.banner {{ font-family: var(--sans); font-size: 13px; color: var(--muted);
  border-bottom: 1px solid var(--rule); padding-bottom: 10px; margin-bottom: 40px;
  display: flex; justify-content: space-between; gap: 12px; }}
.banner button {{ font: inherit; color: inherit; background: none;
  border: 1px solid var(--rule); border-radius: 3px; padding: 2px 8px; cursor: pointer; }}
h1.title {{ font-size: 2.9rem; line-height: 1.15; font-weight: 400; margin: 0 0 .35em; }}
.meta {{ font-family: var(--sans); color: var(--muted); font-size: 15px; margin-bottom: 2.4em; }}
article {{ font-size: 1.24rem; line-height: 1.62; }}
article p, article ul, article ol {{ margin: 0 0 1.05em; }}
article li {{ margin-bottom: .35em; }}
article h1 {{ font-size: 2rem; font-weight: 500; margin: 1.6em 0 .5em; line-height: 1.25; }}
article h2 {{ font-size: 1.6rem; font-weight: 500; margin: 1.6em 0 .5em; line-height: 1.25; }}
article h3 {{ font-size: 1.3rem; font-weight: 600; margin: 1.4em 0 .4em; }}
a {{ color: var(--link); text-decoration: none; }}
a:hover {{ text-decoration: underline; }}
blockquote {{ margin: 1.2em 0; padding: .1em 1em; border-left: 3px solid var(--rule); color: var(--muted); }}
blockquote.note {{ font-family: var(--sans); font-size: 15.5px; line-height: 1.5; color: #4d3d00;
  background: var(--note-bg); border-left-color: var(--note-edge); padding: .6em 1em; }}
blockquote.note p {{ margin: .3em 0; }}
body.hide-notes blockquote.note {{ display: none; }}
img {{ display: block; max-width: 100%; height: auto; margin: 1.6em auto .6em; }}
.math-display {{ overflow-x: auto; overflow-y: hidden; margin: .9em 0 1.1em; }}
mjx-container[display="true"] {{ max-width: 100%; overflow-x: auto; overflow-y: hidden; }}
.nobr {{ white-space: nowrap; }}
code {{ font-size: .82em; background: rgba(0,0,0,.05); padding: .1em .3em; border-radius: 3px; }}
pre {{ font-size: .9rem; background: rgba(0,0,0,.04); padding: .8em 1em; overflow-x: auto; }}
pre code {{ background: none; padding: 0; }}
table {{ border-collapse: collapse; margin: 1em 0; font-size: .95em; }}
th, td {{ border: 1px solid var(--rule); padding: .35em .7em; }}
.spoiler {{ background: #f2f2f2; border-radius: 4px; padding: .1em 1em; margin: 1.2em 0; filter: blur(5px); transition: filter .2s; cursor: pointer; }}
.spoiler:hover {{ filter: none; }}
details.collapsible {{ border: 1px solid var(--rule); border-radius: 4px; margin: 1.3em 0; padding: 0 1em; }}
details.collapsible > summary {{ cursor: pointer; padding: .55em 0; font-weight: 600; }}
details.collapsible[open] > summary {{ border-bottom: 1px solid var(--rule); margin-bottom: .8em; }}
sup {{ line-height: 0; }}
a.footnote-ref {{ font-size: .8em; padding: 0 .1em; }}
.footnote {{ font-size: 1rem; line-height: 1.5; margin-top: 3.5em; }}
.footnote hr {{ border: 0; border-top: 1px solid var(--rule); margin-bottom: 1.4em; }}
.footnote li {{ margin-bottom: .6em; }}
.fn-card {{ position: absolute; display: none; z-index: 10; box-sizing: border-box;
  background: #fff; border: 1px solid var(--rule); border-radius: 3px;
  box-shadow: 0 6px 24px rgba(0,0,0,.16); padding: .75em 1em;
  font-size: 1rem; line-height: 1.5; }}
.fn-card p {{ margin: 0 0 .5em; }} .fn-card p:last-child {{ margin: 0; }}
</style>
<script>
window.MathJax = {{
  tex: {{ inlineMath: [["\\\\(", "\\\\)"]], displayMath: [["\\\\[", "\\\\]"]] }},
  options: {{ skipHtmlTags: ["script", "noscript", "style", "textarea", "pre", "code"] }}
}};
</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml.js"></script>
</head>
<body>
<div class="page">
{banner}
<header><h1 class="title">{title_html}</h1>
<div class="meta">{words:,} words &middot; {minutes} min read</div></header>
<article>
{body}
</article>
</div>
<div class="fn-card" id="fn-card"></div>
<script>
document.querySelectorAll("blockquote").forEach(function (b) {{
  if (b.textContent.trim().charAt(0) === "\\u270e") b.classList.add("note");
}});
var toggle = document.getElementById("toggle-notes");
if (toggle) toggle.addEventListener("click", function () {{
  document.body.classList.toggle("hide-notes");
  toggle.textContent = document.body.classList.contains("hide-notes") ? "show \\u270e notes" : "hide \\u270e notes";
}});
var card = document.getElementById("fn-card"), hideTimer = null;
function hideSoon() {{ hideTimer = setTimeout(function () {{ card.style.display = "none"; }}, 180); }}
document.querySelectorAll("a.footnote-ref").forEach(function (a) {{
  a.addEventListener("mouseenter", function () {{
    clearTimeout(hideTimer);
    var li = document.getElementById(decodeURIComponent(a.getAttribute("href").slice(1)));
    if (!li) return;
    var clone = li.cloneNode(true);
    clone.querySelectorAll(".footnote-backref").forEach(function (x) {{ x.remove(); }});
    card.innerHTML = clone.innerHTML;
    var r = a.getBoundingClientRect(), w = Math.min(440, window.innerWidth - 24);
    var left = r.left + window.scrollX - w / 2;
    left = Math.max(window.scrollX + 12, Math.min(left, window.scrollX + window.innerWidth - w - 12));
    card.style.width = w + "px";
    card.style.left = left + "px";
    card.style.top = (r.bottom + window.scrollY + 8) + "px";
    card.style.display = "block";
  }});
  a.addEventListener("mouseleave", hideSoon);
}});
card.addEventListener("mouseenter", function () {{ clearTimeout(hideTimer); }});
card.addEventListener("mouseleave", hideSoon);
</script>
</body>
</html>
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("source", type=Path)
    ap.add_argument("-o", "--output", type=Path)
    ap.add_argument("--tex-delimiters", action="store_true",
                    help="also accept \\( \\) and \\[ \\] (the repo's older docs)")
    args = ap.parse_args()

    text = args.source.read_text(encoding="utf-8")
    if not args.tex_delimiters and re.search(r"(?<!\\)\\[(\[]", CODE.sub("", text)):
        print("warning: found \\( or \\[ delimiters; LessWrong's Markdown expects $...$ "
              "and $$...$$ (use --tex-delimiters to preview anyway)", file=sys.stderr)

    title = args.source.stem
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if line.strip():
            if line.startswith("# "):
                title = line[2:].strip()
                text = "\n".join(lines[i + 1:])
            break

    protected, maths = protect_math(text, args.tex_delimiters)
    title_protected, title_maths = protect_math(title, args.tex_delimiters)
    words = word_count(protected)

    md = markdown.Markdown(
        extensions=["footnotes", "tables", "fenced_code", "md_in_html", "sane_lists", "toc"],
        # heading anchors as LessWrong makes them: "The mirror test" -> #The_mirror_test
        extension_configs={"footnotes": {"BACKLINK_TEXT": "↩"},
                           "toc": {"slugify": slug}},
    )
    body = restore_math(md.convert(collapsibles(protected)), maths)

    out = args.output or Path("build") / f"{args.source.stem}.preview.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    body = fix_image_paths(body, args.source.parent, out.parent)

    has_notes = "✎" in text
    page = PAGE.format(
        title_text=html.escape(title),
        title_html=restore_math(html.escape(title_protected), title_maths),
        words=words,
        minutes=max(1, round(words / 250)),
        body=body,
        banner=('<div class="banner"><button id="toggle-notes">hide ✎ notes</button></div>'
                if has_notes else ""),
    )
    out.write_text(page, encoding="utf-8")
    print(f"{out}  ({words} words)")


if __name__ == "__main__":
    main()
