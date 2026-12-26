## Reconstruct graphs

Use Python 3.12 with the versions in requirements.txt. The original frontend used OpenCV 4.12 with NumPy 2.3.5. The wheel metadata may reject NumPy 2.3.5 in an ordinary joint resolver. In the recorded environment the OpenCV wheel was installed separately into an environment already providing NumPy and SciPy. If you use other versions, verify the hashes before comparing to the published targets.

~~~sh
python -m pip install -r requirements.txt
python -m pip install --no-deps opencv-python-headless==4.12.0.88
~~~

Obtain the grayscale and calibration archives from [KITTI odometry](https://www.cvlibs.net/datasets/kitti/eval_odometry.php) under the provider's terms. Keep the internal archive paths and put the two files at data/gray.zip and data/calib.zip. Work in fresh per-sequence directories. The frontend caches by frame index. A full rebuild needs space for the image archive and intermediate files.

~~~sh
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for s in 00 01 02 03 04 05 06 07 08 09 10; do
    mkdir "data/$s"
    echo "$s" > "data/$s/seq"
    ln -s ../gray.zip "data/$s/gray.zip"
    ln -s ../calib.zip "data/$s/calib.zip"
    python frontend.py "data/$s"
    python motion.py "data/$s"
    python link.py "data/$s"
done
~~~

