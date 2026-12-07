"""Check that committed runtime fixtures still match the audited Lean export."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'research/runtime/fixtures'


def check(log):
    text = log.read_text(encoding='utf-8')
    begin, end = 'BEGIN_STRUCTURED_FIXTURE\n', '\nEND_STRUCTURED_FIXTURE'
    assert text.count(begin) == 1 and text.count(end) == 1, 'missing or repeated export'
    wire = text.split(begin, 1)[1].split(end, 1)[0].rstrip('\n') + '\n'
    assert wire == (FIXTURES / 'structured.axd').read_text(encoding='ascii'), 'wire drift'
    expected = json.loads((FIXTURES / 'structured-expected.json').read_text())
    for key, values in expected.items():
        matches = [line.removeprefix('STRUCTURED_' + key + ' ') for line in text.splitlines()
                   if line.startswith('STRUCTURED_' + key + ' ')]
        assert len(matches) == 1 and json.loads(matches[0]) == values, key + ' drift'
    print('PASS Lean structured wire and four reference vectors')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
