"""Optional endpoint check with NumPy, independent of the solver."""
import struct

import numpy as np


def reproject(graph, solution, spec, record, target):
    stereo = spec["dataset"] == "KITTI"
    with solution.open("rb") as f:
        magic, kind, n, m, base, sse = struct.unpack("<8sIIIdd", f.read(36))
        assert magic == b"OSGBA01\0" and kind == (1 if stereo else 2)
        assert sse == float(record["reported_sse"])
        cam = np.fromfile(f, "<f8", 15*n).reshape(n, 15)
        xyz = np.fromfile(f, "<f8", 3*m).reshape(m, 3)
        assert not f.read(1) and np.isfinite(cam).all() and np.isfinite(xyz).all()
    R, C, intr = cam[:, :9].reshape(n, 3, 3), cam[:, 9:12], cam[:, 12:]
    assert np.abs(R @ R.transpose(0, 2, 1) - np.eye(3)).max() < 1e-9
    assert np.linalg.det(R).min() > 0.9999999
    if not stereo:
        assert np.abs(intr[:, 0]).max() == float(record["max_abs_focal"])
    with graph.open("rb") as f:
        nc, npnt, obs = struct.unpack("<iii", f.read(12))
        assert (nc, npnt, obs) == (n, m, int(spec["observations"]))
        assert (n, m) == (int(spec["cameras"]), int(spec["points"]))
        if stereo:
            assert base == struct.unpack("<d", f.read(8))[0]
            f.seek(96*n, 1)
            start, length = np.fromfile(f, "<i4", 2*m).reshape(m, 2).T
            offsets = np.r_[0, np.cumsum(length)]
            f.seek(24*m, 1)
        else:
            f.seek(72*n + 24*m, 1)
            offsets = np.fromfile(f, "<i4", m+1)
            ids = np.fromfile(f, "<i4", obs)
        assert offsets[0] == 0 and offsets[-1] == obs
        channels = 3 if stereo else 2
        y = np.fromfile(f, "<f8", channels*obs).reshape(obs, channels)
        assert len(f.read()) == (0 if stereo else 8*n)  # BAL tree indices and parents

    for dtype in ([np.float64] if stereo else [np.float64, np.longdouble]):
        r, center, k, x = [a.astype(dtype, copy=False) for a in (R, C, intr, xyz)]
        total, bad = dtype(0), 0
        for a in range(0, m, 32768):
            b = min(a + 32768, m)
            lo, hi = offsets[a], offsets[b]
            p = np.repeat(np.arange(a, b), np.diff(offsets[a:b+1]))
            i = start[p] + np.arange(lo, hi) - offsets[p] if stereo else ids[lo:hi]
            q = np.einsum("ijk,ik->ij", r[i], x[p] - center[i])
            z = q[:, 2, None]
            bad += np.count_nonzero(z <= 1e-10 if stereo else z >= 0)
            if stereo:
                pred = np.stack((q[:, 0], q[:, 1], q[:, 0] - base), axis=1) / z
            else:
                u = -q[:, :2] / z
                t = np.square(u).sum(1)
                f, k1, k2 = k[i].T
                radial = 1 + k1*t + k2*t**2 if dtype == np.float64 else 1 + t*(k1 + k2*t)
                pred = u * (f * radial)[:, None]
            total += np.square(pred - y[lo:hi]).sum(1).sum()
        key = "recomputed_sse" if dtype == np.float64 else "extended_sse"
        assert 0 < total <= target and bad == int(record["nonfront_observations"])
        assert np.isclose(total, dtype(record[key]), rtol=1e-7, atol=0)
        print(f"{spec['case']:>4} {key:>16} {total:.15g}  relative discrepancy {abs(total-sse)/sse:.3g}")
