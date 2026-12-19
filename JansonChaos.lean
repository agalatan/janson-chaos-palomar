module

public import Chaos.IsotropicMoments
public import Chaos.VectorIsotropic
public import Chaos.Polarized
public import Chaos.Core.MomentCountable
public import Chaos.Countable
public import Chaos.Sharpness
public import Chaos.Density
public import Chaos.DensitySphere

@[expose] public section

/-!
# Gaussian chaos comparisons for all orders and moments

In every positive order the Gaussian with matching variance bounds real absolute
moments from above for 1 ≤ p ≤ 2 and from below for p ≥ 2. On the entire closed
chaos of countably many standard Gaussian inputs, equality holds exactly at p = 2,
in the first chaos, or for zero.

Read `Chaos.Statement` and `Chaos.Moments` for the real polynomial theorem and
squared excesses, `Chaos.MainResult` for the first absolute moment,
`Chaos.VectorMoments`, `Chaos.IsotropicMoments` (including the Euler Gamma
evaluation `Γ(1 + p / 2)`) and `Chaos.VectorIsotropic` for vector and complex
outputs, `Chaos.Countable` for the full scalar, vector, and complex comparisons
with unconditional strictness on the closed countable chaos `ℋ_d`, and
`Chaos.Density` for an exact positive formula for the first-moment deficit, with
`Chaos.DensitySphere` for its version on spheres for the squared-excess gap. All
inputs have unit weight. `Chaos.Sharpness` shows that the constants cannot be
improved in any fixed real order or complex bidegree.
-/
