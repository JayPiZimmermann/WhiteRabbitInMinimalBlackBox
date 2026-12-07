#!/usr/bin/env python3
"""Check documentation links into the repository, Lean import closure, and trust escapes."""
from pathlib import Path
import re
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
errors = []
lean = set()
for folder, dirs, files in os.walk(ROOT):
    dirs[:] = [d for d in dirs if d not in {'.git', '.lake', 'build', '__pycache__'}]
    for name in files:
        if name.endswith('.lean'):
            path = (Path(folder) / name).relative_to(ROOT)
            lean.add(path)
            if path.parts[0] not in {'Max4', 'Verification'} and path not in {
                    Path('Max4.lean'), Path('lakefile.lean')}:
                errors.append(f'{path}: Lean source outside the article library/audits')

# Every library module must be reachable from the article's root import.
reachable = set()
def visit(path):
    if path in reachable:
        return
    reachable.add(path)
    for module in re.findall(r'^import\s+(\S+)', (ROOT / path).read_text(), re.M):
        if module == 'Max4' or module.startswith('Max4.'):
            target = Path(module.replace('.', '/') + '.lean')
            if target not in lean:
                errors.append(f'{path}: missing import {module}')
            else:
                visit(target)
        elif not (module == 'Mathlib' or module.startswith('Mathlib.')):
            errors.append(f'{path}: unexpected library import {module}')
visit(Path('Max4.lean'))
for path in sorted(lean):
    if path.parts[0] == 'Max4' and path not in reachable:
        errors.append(f'{path}: unused library module')
    source = (ROOT / path).read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', source):
        errors.append(f'{path}: trust escape (or mention requiring review)')

# The article links to this repository's public copy, so that its links also work where it is
# published. Such a link counts as local: its target must exist in this checkout.
PUBLIC = re.compile(
    r'https://(?:github\.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main'
    r'|raw\.githubusercontent\.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/main)/(.+)')

# Markdown links, including all Lean links in article footnotes.
for path in [ROOT / 'README.md', ROOT / 'PROOFS.md', ROOT / 'LEAN.md', ROOT / 'PROVENANCE.md',
             *sorted((ROOT / 'docs').glob('*.md')), ROOT / 'figures/README.md']:
    for link in re.findall(r'\]\(([^\s)]+)(?:\s+[^)]*)?\)', path.read_text()):
        public = PUBLIC.fullmatch(link.split('#')[0])
        if public:
            target = ROOT / public.group(1)
            if not target.exists():
                errors.append(f'{path.relative_to(ROOT)}: broken link {link}')
            elif ROOT not in target.resolve().parents:
                errors.append(f'{path.relative_to(ROOT)}: link outside repository {link}')
            continue
        if re.match(r'[a-zA-Z][a-zA-Z0-9+.-]*:', link):
            if '.lean' in link:
                errors.append(f'{path.relative_to(ROOT)}: external Lean link {link}')
            continue
        target = link.split('#')[0]
        if target and not (path.parent / target).exists():
            errors.append(f'{path.relative_to(ROOT)}: broken link {link}')
        if target.endswith('.lean') and ROOT not in (path.parent / target).resolve().parents:
            errors.append(f'{path.relative_to(ROOT)}: Lean link outside repository {link}')

if errors:
    print('\n'.join(errors), file=sys.stderr)
    sys.exit(1)
print(f'PASS: {len(reachable)} library modules reachable; all links into the repository resolve; '
      'all linked Lean sources are in the repository; no trust escapes.')
