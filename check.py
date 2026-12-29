"""Independent finite-state check of the parked/circular criterion.
A digit is a queue; positions are distinct sites. An optional hub loop
creates a nonrigid component. No abstract switches are used in the BFS.
"""
from itertools import product, permutations
from collections import defaultdict


def rigid(word):
    n = len(word)
    period = next(t for t in range(1, n + 1) if word[t:] + word[:t] == word)
    w = word[:period]
    start = max(range(period), key=lambda j: w[j:] + w[:j])
    return w[start:] + w[:start], start, n // period


def check(routes, flexible=()):
    words = tuple(routes.split())
    ids = range(len(words))
    queues = range(1 + int(max(''.join(words))))
    info = tuple(rigid(w) for w in words)

    def key(state):
        buckets = defaultdict(list)
        for q in state:
            for x, site in q:
                if x not in flexible:
                    label, start, mod = info[x]
                    k = (start - site) % len(label)
                    dec = ((site + k - start) // len(label)) % mod
                    buckets[label].append((k, x, dec))
        result = []
        for label in sorted(buckets):
            t = [(x, d) for k, x, d in sorted(buckets[label], key=lambda v:v[0])]
            all_rot = [tuple(t)]
            while True:
                x, d = t.pop(0)
                t.append((x, (d+1) % info[x][2]))
                if tuple(t) == all_rot[0]:
                    break
                all_rot.append(tuple(t))
            result.append(min(all_rot))
        return tuple(result)

    states = set()
    for sites in product(*(range(len(w)) for w in words)):
        for names in permutations(ids):
            states.add(tuple(tuple((x, sites[x]) for x in names
                             if int(words[x][sites[x]]) == j) for j in queues))
    classes, forward, backward = (defaultdict(set) for _ in range(3))
    for state in states:
        classes[key(state)].add(state)
        for i,q in enumerate(state):
            if not q:
                continue
            x, site = q[0]
            targets = [(site + 1) % len(words[x])]
            if x in flexible and site == 0:
                assert words[x][0] == max(words[x]) and len(set(words[x])) > 1
                targets.append(0)
            for t in targets:
                s = list(state)
                s[i] = q[1:]
                j = int(words[x][t])
                s[j] += ((x,t),)
                v = tuple(s)
                assert v in states
                forward[state].add(v)
                backward[v].add(state)
    for block in classes.values():
        for graph in (forward,backward):
            start = next(iter(block))
            seen, todo = {start}, [start]
            while todo:
                for y in graph[todo.pop()]:
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            if seen != block:
                raise AssertionError((routes, start, next(iter(seen ^ block))))
    print(routes, 'flex', flexible, ':', len(states), 'states,',len(classes),'classes OK')


if __name__ == '__main__':
    check('1 10 100 1000')
    check('11 111 11 1')
    check('2120 2021 21202120 21')
    check('210 102 021 210210')
    check('21 21 210 12 10', (0,1))
    check('2101 10 0101 00 21')
    check('221 212 122 221221')
