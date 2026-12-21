# When SHGO excludes the only minimum

See [the paper](../paper/shgo.pdf). Run these commands in the experiments directory.

## Checks

Use Python 3.10 or newer. Run without the -O flag so that assertions execute.

    python verify.py --exact-only
    python verify.py --audit-graph
    OPENBLAS_NUM_THREADS=1 python trials.py

The first command uses only the standard library. It constructs the meshes independently with rational coordinates. The second also runs public SciPy calls and inspects private mesh objects, whose interfaces may change. The default depth of 6 means seven meshes through 8,321 vertices. Increasing depth quadruples mesh size per step. The asymptotic proofs are in the note.

The third command runs 3,600 separate default optimizations on independent uniformly translated block quadratics. The two-dimensional theoretical test uses the area calculation in Theorem 4.1. An empirical miss means returned loss above 1e-8. A failure flag is counted separately. These are simulated cases for these specific objectives.

The recorded outputs verification.txt and trials.txt used SciPy 1.17.0 and NumPy 2.3.5. The deterministic SciPy checks also ran with three Python files from the v1.18.1 tag loaded in the 1.17.0 runtime. See tagged_modules.txt. This check does not replace independent replication on a complete newer installation.

## Probability and loss checks

    python geometry.py
    python box_values.py
    python grid_rates.py
    python transition.py

The first two use standard-library rational arithmetic. The polygon test clips half-planes and checks 100 tilted forms. The box test checks the uncoupled witnesses for n from 1 to 100 and independently minimizes on the edges of all one-bit-stable candidate boxes when the center loses, in 600 small rational instances. The rounding reduction keeps the same ideal loss if extra corner edges remove some of these candidates.

The last two require NumPy. The grid test enumerates all mesh edges for 8,192 placements per case, restricting the target to an interior cell when m is at least four. The transition test compares 600 small instances with exhaustive enumeration. Large cases use the exact reduction from Section 5, avoiding full mesh construction. The column mean_distance is the sample mean of the sum of T over blocks, before the center test and the factor 1−rho². Each script has a corresponding text output.

## Source comparison

The three files used in the additional cross-check have the following Git blob IDs in scipy/scipy at tag v1.18.1.

- scipy/optimize/_shgo.py   0ab9069facf77b209f2300d8bd398bedcede4952
- scipy/optimize/_shgo_lib/_complex.py   b73b737aaf3513a637d011a1cbc3ed4a5bb2b212
- scipy/optimize/_shgo_lib/_vertex.py   e47558ee7b9a181638841c34bb63603b5d37e221

The overlay check is optional. Put these files from the indicated release under a local upstream directory, preserving paths relative to scipy/optimize. Then run python check_overlay.py. Only run this with a trusted source checkout. No third-party source code is bundled.

The direct default example uses only the public function. The strongly convex quartic requires cumulative complete meshes via n=None. In contrast, H uses fresh calls with an integer sample count. These schedules are distinct. Earlier reports and priority limitations are discussed in Section 2.
