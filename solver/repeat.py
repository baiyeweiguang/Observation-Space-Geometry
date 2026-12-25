"""Run one single-threaded, full-sequence trial per process, in balanced order."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

METHODS = ['World', 'Relative', 'PullTwice', 'PointFinish']
BINARY = Path(__file__).resolve().parent / 'build' / 'compare'


def benchmark(data, output, cpu, repeats):
    os.sched_setaffinity(0, {cpu})
    graph = data / 'graph.bin'
    info = json.loads((data / 'graph.json').read_text())
    with graph.open('rb') as f:
        if hashlib.file_digest(f, 'sha256').hexdigest() != info['sha256']:
            raise ValueError('graph digest mismatch')
    output.mkdir(parents=True, exist_ok=False)
    info.update(cpu=cpu, repeats=repeats, executable_sha256=hashlib.sha256(BINARY.read_bytes()).hexdigest())
    (output / 'graph.json').write_text(json.dumps(info, indent=2)+'\n')

    def run(method, name):
        print(time.strftime('%H:%M:%S'), data.name, name, method, flush=True)
        with (output / (name + '.log')).open('x') as trace:
            subprocess.run([BINARY, graph, method], stdout=trace, check=True)

    run('defect', 'diagnostic')
    # Williams design balances position and immediate predecessor in each cycle.
    for rep in range(repeats):
        for position, i in enumerate((0, 1, 3, 2)):
            method = METHODS[(i + rep + int(info.get('sequence','02'))) % 4]
            run(method, f'{rep+1:02d}-{position+1}-{method}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph_dir', type=Path)
    parser.add_argument('output_dir', type=Path)
    parser.add_argument('cpu', type=int)
    parser.add_argument('--repeats', type=int, default=4)
    args = parser.parse_args()
    if args.repeats < 2:
        parser.error('request at least two repetitions')
    benchmark(args.graph_dir, args.output_dir, args.cpu, args.repeats)
