# Per-event times of a .cert.out: the DEFTYPES event, the number and summed
# prove time of its DEFTHMs, and the six slowest DEFTHM/DEFUN/VERIFY-GUARDS.
#   python3 events.py instr-K.cert.out
import re, sys
L = open(sys.argv[1], errors='replace').read().split('\n')
ev = []
for i, l in enumerate(L):
    if l.startswith('Form:'):
        for j in range(i + 1, min(i + 4, len(L))):
            m = re.match(r'Time:\s+([\d.]+) seconds \(prove: ([\d.]+)', L[j])
            if m:
                ev.append((float(m.group(1)), float(m.group(2)), l[6:80].strip()))
                break
for e in ev:
    if 'DEFTYPES-FN' in e[2] or 'CERTIFY-BOOK' in e[2]:
        print('%8.2f s (prove %6.2f)  %s' % e)
th = [e for e in ev if '( DEFTHM' in e[2]]
print('defthms: %d, summed prove time %.1f s' % (len(th), sum(e[1] for e in th)))
leaf = [e for e in ev if re.search(r'\( (DEFTHM|DEFUN|MUTUAL-RECURSION|VERIFY-GUARDS)', e[2])]
for e in sorted(leaf, reverse=True)[:6]:
    print('  %6.2f s  %s' % (e[0], e[2]))
