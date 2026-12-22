module

public import PaperLib.Dynamics.Kepler.CentralForce
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Angular Momentum, Laplace--Runge--Lenz Vector, and Conic Conservation Laws

Coordinate-free and three-dimensional theory of the conic first integrals of the inverse-square
Kepler problem $g_\mu(r) = -(\mu / \|r\|^3) r$: squared specific angular momentum
$H^2(r, v) = \|r\|^2 \|v\|^2 - \langle r, v\rangle^2$, the Laplace--Runge--Lenz eccentricity vector
$e_\mu(r, v) = (\|v\|^2 / \mu - 1 / \|r\|) r - (\langle r, v\rangle / \mu) v$, the
three-dimensional specific angular momentum vector $h(r, v) = r \times v$, their algebraic and
orthogonality relations, the conic polar and energy--eccentricity identities, and pointwise and
global conservation along collision-free Keplerian trajectories.

## Main declarations

- `Dynamics.keplerAngularMomentumSq`, `Dynamics.keplerAngularMomentumSq_def`,
  `Dynamics.keplerAngularMomentumSq_comm`, `Dynamics.keplerAngularMomentumSq_linearIsometry`,
  `Dynamics.keplerAngularMomentumSq_nonneg`,
  `Dynamics.keplerAngularMomentumSq_eq_zero_iff_not_linearIndependent`,
  `Dynamics.keplerAngularMomentumSq_pos_iff_linearIndependent`: squared specific angular momentum on
  any real inner-product space, linear-isometry invariance, Cauchy--Schwarz nonnegativity, and
  strict positivity criterion via linear independence of position and velocity.
- `Dynamics.laplaceRungeLenz`, `Dynamics.laplaceRungeLenz_def`, `Dynamics.map_laplaceRungeLenz`:
  Laplace--Runge--Lenz eccentricity vector and its equivariance under real linear isometries.
- `Dynamics.keplerAngularMomentum3D`, `Dynamics.keplerAngularMomentum3D_def`,
  `Dynamics.ofLp_keplerAngularMomentum3D`, `Dynamics.keplerAngularMomentum3D_anticomm`,
  `Dynamics.norm_keplerAngularMomentum3D_sq`, `Dynamics.norm_keplerAngularMomentum3D_le`,
  `Dynamics.keplerAngularMomentum3D_eq_zero_iff_not_linearIndependent`,
  `Dynamics.keplerAngularMomentum3D_ne_zero_iff_linearIndependent`,
  `Dynamics.inner_left_keplerAngularMomentum3D`, `Dynamics.inner_right_keplerAngularMomentum3D`,
  `Dynamics.keplerAngularMomentum3D_cross_right`, `Dynamics.laplaceRungeLenz_eq_cross3D`,
  `Dynamics.inner_laplaceRungeLenz_keplerAngularMomentum3D`: three-dimensional specific angular
  momentum vector $r \times v$ on `EuclideanSpace ℝ (Fin 3)`, Lagrange's norm-square identity,
  orthogonality to the orbital plane, and cross-product formula for `Dynamics.laplaceRungeLenz`.
- `Dynamics.inner_laplaceRungeLenz_left`, `Dynamics.norm_add_inner_laplaceRungeLenz`,
  `Dynamics.norm_laplaceRungeLenz_sq_sub_one`, `Dynamics.norm_laplaceRungeLenz_sq`,
  `Dynamics.visVivaEnergy_neg_iff_norm_laplaceRungeLenz_lt_one`: conic polar equation, fundamental
  energy--eccentricity identity $\|e_\mu(r, v)\|^2 - 1 = 2 \mathcal{E}_\mu(r, v) H^2(r, v) / \mu^2$,
  and equivalence between negative vis-viva energy and sub-unity eccentricity $\|e_\mu(r, v)\| < 1$
  for linearly independent states.
- `Dynamics.IsKeplerSolutionOn.hasDerivAt_keplerAngularMomentumSq`,
  `Dynamics.IsKeplerSolutionOn.keplerAngularMomentumSq_eq_of_convex`,
  `Dynamics.IsKeplerSolutionOn.hasDerivAt_laplaceRungeLenz`,
  `Dynamics.IsKeplerSolutionOn.laplaceRungeLenz_eq_of_convex`,
  `Dynamics.hasDerivAt_keplerAngularMomentum3D`,
  `Dynamics.IsKeplerSolutionOn.hasDerivAt_keplerAngularMomentum3D`,
  `Dynamics.IsKeplerSolutionOn.keplerAngularMomentum3D_eq_of_convex`: vanishing time derivative and
  constancy on convex time domains of $H^2$, $e_\mu$ (for $\mu \ne 0$), and three-dimensional $h$
  along any Keplerian solution.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace Matrix

/-! ### Squared specific angular momentum and Laplace--Runge--Lenz vector -/

section InnerProductDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Squared specific angular momentum $H^2(r, v) = \|r\|^2 \|v\|^2 - \langle r, v\rangle^2$ of a
state $(r, v)$ in a real inner-product space $E$. -/
noncomputable def keplerAngularMomentumSq (r v : E) : ℝ :=
  ‖r‖ ^ 2 * ‖v‖ ^ 2 - ⟪r, v⟫_ℝ ^ 2

lemma keplerAngularMomentumSq_def (r v : E) :
    keplerAngularMomentumSq r v = ‖r‖ ^ 2 * ‖v‖ ^ 2 - ⟪r, v⟫_ℝ ^ 2 := by rfl

@[simp, grind =] lemma keplerAngularMomentumSq_zero_left (v : E) :
    keplerAngularMomentumSq (0 : E) v = 0 := by
  simp [keplerAngularMomentumSq_def]

@[simp, grind =] lemma keplerAngularMomentumSq_zero_right (r : E) :
    keplerAngularMomentumSq r (0 : E) = 0 := by
  simp [keplerAngularMomentumSq_def]

@[simp, grind =] lemma keplerAngularMomentumSq_self (r : E) :
    keplerAngularMomentumSq r r = 0 := by
  rw [keplerAngularMomentumSq_def, real_inner_self_eq_norm_sq, sq (‖r‖ ^ 2), sub_self]

@[simp, grind =] lemma keplerAngularMomentumSq_neg_left (r v : E) :
    keplerAngularMomentumSq (-r) v = keplerAngularMomentumSq r v := by
  rw [keplerAngularMomentumSq_def, keplerAngularMomentumSq_def, norm_neg, inner_neg_left, neg_sq]

@[simp, grind =] lemma keplerAngularMomentumSq_neg_right (r v : E) :
    keplerAngularMomentumSq r (-v) = keplerAngularMomentumSq r v := by
  rw [keplerAngularMomentumSq_def, keplerAngularMomentumSq_def, norm_neg, inner_neg_right, neg_sq]

/-- Symmetry $H^2(v, r) = H^2(r, v)$ of `Dynamics.keplerAngularMomentumSq`. -/
theorem keplerAngularMomentumSq_comm (v r : E) :
    keplerAngularMomentumSq v r = keplerAngularMomentumSq r v := by
  rw [keplerAngularMomentumSq_def, keplerAngularMomentumSq_def, mul_comm, real_inner_comm]

@[simp, grind =] lemma keplerAngularMomentumSq_linearIsometry (U : E →ₗᵢ[ℝ] F) (r v : E) :
    keplerAngularMomentumSq (U r) (U v) = keplerAngularMomentumSq r v := by
  rw [keplerAngularMomentumSq_def, keplerAngularMomentumSq_def, U.norm_map, U.norm_map,
    U.inner_map_map]

@[simp, grind =] lemma keplerAngularMomentumSq_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (r v : E) :
    keplerAngularMomentumSq (U r) (U v) = keplerAngularMomentumSq r v :=
  keplerAngularMomentumSq_linearIsometry U.toLinearIsometry r v

/-- Laplace--Runge--Lenz eccentricity vector
$e_\mu(r, v) = (\|v\|^2 / \mu - 1 / \|r\|) r - (\langle r, v\rangle / \mu) v$ of a state
$(r, v) \in E \times E$ for gravitational parameter $\mu \in \mathbb{R}$, taking totalized values
at $r = 0$ and $\mu = 0$. -/
noncomputable def laplaceRungeLenz (mu : ℝ) (r v : E) : E :=
  (‖v‖ ^ 2 / mu - 1 / ‖r‖) • r - (⟪r, v⟫_ℝ / mu) • v

lemma laplaceRungeLenz_def (mu : ℝ) (r v : E) :
    laplaceRungeLenz mu r v = (‖v‖ ^ 2 / mu - 1 / ‖r‖) • r - (⟪r, v⟫_ℝ / mu) • v := by rfl

@[simp, grind =] lemma laplaceRungeLenz_zero_pos (mu : ℝ) (v : E) :
    laplaceRungeLenz mu (0 : E) v = 0 := by
  simp [laplaceRungeLenz_def]

@[simp, grind =] lemma laplaceRungeLenz_zero_vel (mu : ℝ) (r : E) :
    laplaceRungeLenz mu r (0 : E) = -‖r‖⁻¹ • r := by
  simp [laplaceRungeLenz_def]

@[simp, grind =] lemma laplaceRungeLenz_zero_mu (r v : E) :
    laplaceRungeLenz 0 r v = -‖r‖⁻¹ • r := by
  simp [laplaceRungeLenz_def]

@[simp, grind =] lemma laplaceRungeLenz_neg_pos (mu : ℝ) (r v : E) :
    laplaceRungeLenz mu (-r) v = -laplaceRungeLenz mu r v := by
  rw [laplaceRungeLenz_def, laplaceRungeLenz_def, norm_neg, inner_neg_left, neg_div, smul_neg,
    neg_smul]
  module

@[simp, grind =] lemma laplaceRungeLenz_neg_vel (mu : ℝ) (r v : E) :
    laplaceRungeLenz mu r (-v) = laplaceRungeLenz mu r v := by
  rw [laplaceRungeLenz_def, laplaceRungeLenz_def, norm_neg, inner_neg_right, neg_div, neg_smul,
    smul_neg, neg_neg]

@[simp, grind =] lemma map_laplaceRungeLenz (U : E →ₗᵢ[ℝ] F) (mu : ℝ) (r v : E) :
    U (laplaceRungeLenz mu r v) = laplaceRungeLenz mu (U r) (U v) := by
  rw [laplaceRungeLenz_def, laplaceRungeLenz_def, map_sub, map_smul, map_smul, U.norm_map,
    U.norm_map, U.inner_map_map]

@[simp, grind =] lemma map_laplaceRungeLenz_equiv (U : E ≃ₗᵢ[ℝ] F) (mu : ℝ) (r v : E) :
    U (laplaceRungeLenz mu r v) = laplaceRungeLenz mu (U r) (U v) :=
  map_laplaceRungeLenz U.toLinearIsometry mu r v

end InnerProductDefs

/-! ### Three-dimensional specific angular momentum vector -/

section ThreeDimensionalDefs

/-- Specific angular momentum vector $h(r, v) = r \times v$ on three-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def keplerAngularMomentum3D (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct r.ofLp v.ofLp)

lemma keplerAngularMomentum3D_def (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r v = WithLp.toLp 2 (crossProduct r.ofLp v.ofLp) := by rfl

@[simp, grind =] lemma ofLp_keplerAngularMomentum3D (r v : EuclideanSpace ℝ (Fin 3)) :
    (keplerAngularMomentum3D r v).ofLp = crossProduct r.ofLp v.ofLp := by rfl

@[simp, grind =] lemma keplerAngularMomentum3D_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D 0 v = 0 := by
  ext i
  simp [keplerAngularMomentum3D_def]

@[simp, grind =] lemma keplerAngularMomentum3D_zero_right (r : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r 0 = 0 := by
  ext i
  simp [keplerAngularMomentum3D_def]

@[simp, grind =] lemma keplerAngularMomentum3D_self (r : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r r = 0 := by
  ext i
  simp [keplerAngularMomentum3D_def]

/-- Antisymmetry $h(v, r) = -h(r, v)$ of `Dynamics.keplerAngularMomentum3D`. -/
theorem keplerAngularMomentum3D_anticomm (v r : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D v r = -keplerAngularMomentum3D r v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_keplerAngularMomentum3D, WithLp.ofLp_neg, ofLp_keplerAngularMomentum3D, cross_anticomm]

/-- Additivity of `Dynamics.keplerAngularMomentum3D` in the first argument. -/
theorem keplerAngularMomentum3D_add_left (r₁ r₂ v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D (r₁ + r₂) v =
      keplerAngularMomentum3D r₁ v + keplerAngularMomentum3D r₂ v := by
  ext i
  simp [keplerAngularMomentum3D_def]

/-- Additivity of `Dynamics.keplerAngularMomentum3D` in the second argument. -/
theorem keplerAngularMomentum3D_add_right (r v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r (v₁ + v₂) =
      keplerAngularMomentum3D r v₁ + keplerAngularMomentum3D r v₂ := by
  ext i
  simp [keplerAngularMomentum3D_def]

/-- Real scalar homogeneity of `Dynamics.keplerAngularMomentum3D` in the first argument. -/
@[simp, grind =] theorem keplerAngularMomentum3D_smul_left (c : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D (c • r) v = c • keplerAngularMomentum3D r v := by
  ext i
  simp [keplerAngularMomentum3D_def]

/-- Real scalar homogeneity of `Dynamics.keplerAngularMomentum3D` in the second argument. -/
@[simp, grind =] theorem keplerAngularMomentum3D_smul_right (c : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r (c • v) = c • keplerAngularMomentum3D r v := by
  ext i
  simp [keplerAngularMomentum3D_def]

@[simp, grind =] lemma keplerAngularMomentum3D_neg_left (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D (-r) v = -keplerAngularMomentum3D r v := by
  simpa using keplerAngularMomentum3D_smul_left (-1 : ℝ) r v

@[simp, grind =] lemma keplerAngularMomentum3D_neg_right (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D r (-v) = -keplerAngularMomentum3D r v := by
  simpa using keplerAngularMomentum3D_smul_right (-1 : ℝ) r v

end ThreeDimensionalDefs

/-! ### Nonnegativity, linear independence, and three-dimensional cross-product identities -/

section AngularMomentumIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Cauchy--Schwarz nonnegativity** of squared specific angular momentum:
$H^2(r, v) \ge 0$ for all $r, v \in E$. -/
theorem keplerAngularMomentumSq_nonneg (r v : E) :
    0 ≤ keplerAngularMomentumSq r v := by
  rw [keplerAngularMomentumSq_def, sub_nonneg, ← mul_pow, ← sq_abs ⟪r, v⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm r v) 2

/-- **Collinearity criterion for vanishing angular momentum**: $H^2(r, v) = 0$ if and only if $r$
and $v$ are linearly dependent over $\mathbb{R}$. -/
theorem keplerAngularMomentumSq_eq_zero_iff_not_linearIndependent {r v : E} :
    keplerAngularMomentumSq r v = 0 ↔ ¬ LinearIndependent ℝ ![r, v] := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [keplerAngularMomentumSq_zero_left, true_iff]
    intro hli
    exact hli.ne_zero (0 : Fin 2) rfl
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [keplerAngularMomentumSq_zero_right, true_iff]
    intro hli
    exact hli.ne_zero (1 : Fin 2) rfl
  rw [keplerAngularMomentumSq_def, sub_eq_zero, eq_comm, ← mul_pow, ← sq_abs ⟪r, v⟫_ℝ,
    sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg r) (norm_nonneg v)), ← Real.norm_eq_abs,
    norm_inner_eq_norm_iff hr hv, LinearIndependent.pair_iff' hr]
  push Not
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ha.symm⟩
    rintro rfl
    simp only [zero_smul] at ha
    exact hv ha.symm

/-- **Strict positivity criterion for angular momentum**: $H^2(r, v) > 0$ if and only if $r$ and
$v$ are linearly independent over $\mathbb{R}$. -/
theorem keplerAngularMomentumSq_pos_iff_linearIndependent {r v : E} :
    0 < keplerAngularMomentumSq r v ↔ LinearIndependent ℝ ![r, v] := by
  rw [← not_iff_not, ← keplerAngularMomentumSq_eq_zero_iff_not_linearIndependent]
  have hle := keplerAngularMomentumSq_nonneg r v
  constructor <;> intro h <;> linarith

end AngularMomentumIdentities

section ThreeDimensionalIdentities

private lemma inner_euclideanSpace_eq_dotProduct (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- **Lagrange's identity** on `EuclideanSpace ℝ (Fin 3)`:
$\|r \times v\|^2 = H^2(r, v) = \|r\|^2 \|v\|^2 - \langle r, v\rangle^2$. -/
theorem norm_keplerAngularMomentum3D_sq (r v : EuclideanSpace ℝ (Fin 3)) :
    ‖keplerAngularMomentum3D r v‖ ^ 2 = keplerAngularMomentumSq r v := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanSpace_eq_dotProduct,
    ofLp_keplerAngularMomentum3D, cross_dot_cross, ← inner_euclideanSpace_eq_dotProduct,
    ← inner_euclideanSpace_eq_dotProduct, ← inner_euclideanSpace_eq_dotProduct,
    ← inner_euclideanSpace_eq_dotProduct, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm r v, ← sq ⟪r, v⟫_ℝ, keplerAngularMomentumSq_def]

/-- Norm bound $\|r \times v\| \le \|r\| \|v\|$ for `Dynamics.keplerAngularMomentum3D`. -/
theorem norm_keplerAngularMomentum3D_le (r v : EuclideanSpace ℝ (Fin 3)) :
    ‖keplerAngularMomentum3D r v‖ ≤ ‖r‖ * ‖v‖ := by
  have hsq : ‖keplerAngularMomentum3D r v‖ ^ 2 ≤ (‖r‖ * ‖v‖) ^ 2 := by
    rw [norm_keplerAngularMomentum3D_sq, keplerAngularMomentumSq_def, mul_pow]
    linarith [sq_nonneg ⟪r, v⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg r) (norm_nonneg v))).mp hsq

/-- On `EuclideanSpace ℝ (Fin 3)`, the specific angular momentum vector $r \times v$ vanishes if and
only if $r$ and $v$ are linearly dependent over $\mathbb{R}$. -/
theorem keplerAngularMomentum3D_eq_zero_iff_not_linearIndependent {r v : EuclideanSpace ℝ (Fin 3)} :
    keplerAngularMomentum3D r v = 0 ↔ ¬ LinearIndependent ℝ ![r, v] := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_keplerAngularMomentum3D_sq,
    keplerAngularMomentumSq_eq_zero_iff_not_linearIndependent]

/-- On `EuclideanSpace ℝ (Fin 3)`, the specific angular momentum vector $r \times v$ is nonzero if
and only if $r$ and $v$ are linearly independent over $\mathbb{R}$. -/
theorem keplerAngularMomentum3D_ne_zero_iff_linearIndependent {r v : EuclideanSpace ℝ (Fin 3)} :
    keplerAngularMomentum3D r v ≠ 0 ↔ LinearIndependent ℝ ![r, v] := by
  rw [Ne, keplerAngularMomentum3D_eq_zero_iff_not_linearIndependent, not_not]

/-- Position $r$ is orthogonal to the specific angular momentum vector $r \times v$. -/
@[simp, grind =] theorem inner_left_keplerAngularMomentum3D (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪r, keplerAngularMomentum3D r v⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_eq_dotProduct, ofLp_keplerAngularMomentum3D, dot_self_cross]

/-- Velocity $v$ is orthogonal to the specific angular momentum vector $r \times v$. -/
@[simp, grind =] theorem inner_right_keplerAngularMomentum3D (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, keplerAngularMomentum3D r v⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_eq_dotProduct, ofLp_keplerAngularMomentum3D, dot_cross_self]

@[simp, grind =] lemma inner_keplerAngularMomentum3D_left (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪keplerAngularMomentum3D r v, r⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_left_keplerAngularMomentum3D]

@[simp, grind =] lemma inner_keplerAngularMomentum3D_right (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪keplerAngularMomentum3D r v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_right_keplerAngularMomentum3D]

/-- Vector triple product identity $v \times (r \times v) = \|v\|^2 r - \langle r, v\rangle v$ on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem keplerAngularMomentum3D_cross_right (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerAngularMomentum3D v (keplerAngularMomentum3D r v) = ‖v‖ ^ 2 • r - ⟪r, v⟫_ℝ • v := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_keplerAngularMomentum3D, ofLp_keplerAngularMomentum3D, cross_cross_eq_smul_sub_smul',
    ← inner_euclideanSpace_eq_dotProduct, ← inner_euclideanSpace_eq_dotProduct,
    real_inner_self_eq_norm_sq]
  rfl

/-- **Three-dimensional cross-product representation** of `Dynamics.laplaceRungeLenz` for
$\mu \ne 0$: $e_\mu(r, v) = \mu^{-1} (v \times (r \times v)) - \|r\|^{-1} r$. -/
theorem laplaceRungeLenz_eq_cross3D {mu : ℝ} (hmu : mu ≠ 0) (r v : EuclideanSpace ℝ (Fin 3)) :
    laplaceRungeLenz mu r v =
      mu⁻¹ • keplerAngularMomentum3D v (keplerAngularMomentum3D r v) - ‖r‖⁻¹ • r := by
  apply (smul_right_inj hmu).mp
  rw [laplaceRungeLenz_def, keplerAngularMomentum3D_cross_right, smul_sub, smul_sub, smul_smul,
    smul_smul, smul_inv_smul₀ hmu, mul_sub, mul_div_cancel₀ _ hmu, mul_div_cancel₀ _ hmu]
  simp only [one_div]
  module

/-- The Laplace--Runge--Lenz vector $e_\mu(r, v)$ lies in the plane orthogonal to the specific
angular momentum vector $r \times v$. -/
@[simp, grind =] theorem inner_laplaceRungeLenz_keplerAngularMomentum3D (mu : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪laplaceRungeLenz mu r v, keplerAngularMomentum3D r v⟫_ℝ = 0 := by
  rw [laplaceRungeLenz_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_left_keplerAngularMomentum3D, inner_right_keplerAngularMomentum3D, mul_zero, mul_zero,
    sub_zero]

@[simp, grind =] lemma inner_keplerAngularMomentum3D_laplaceRungeLenz (mu : ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    ⟪keplerAngularMomentum3D r v, laplaceRungeLenz mu r v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_laplaceRungeLenz_keplerAngularMomentum3D]

end ThreeDimensionalIdentities

/-! ### Conic polar equation and fundamental energy--eccentricity identity -/

section ConicIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection of `Dynamics.laplaceRungeLenz` for $\mu \ne 0$ and $r \ne 0$:
$\langle r, e_\mu(r, v)\rangle = H^2(r, v) / \mu - \|r\|$. -/
theorem inner_laplaceRungeLenz_left {mu : ℝ} (hmu : mu ≠ 0) {r : E} (hr : r ≠ 0) (v : E) :
    ⟪r, laplaceRungeLenz mu r v⟫_ℝ = keplerAngularMomentumSq r v / mu - ‖r‖ := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [laplaceRungeLenz_def, keplerAngularMomentumSq_def, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hmu, hnorm]
  ring

/-- **Conic polar relation**: for $\mu \ne 0$ and $r \ne 0$,
$\|r\| + \langle r, e_\mu(r, v)\rangle = H^2(r, v) / \mu$. -/
theorem norm_add_inner_laplaceRungeLenz {mu : ℝ} (hmu : mu ≠ 0) {r : E} (hr : r ≠ 0) (v : E) :
    ‖r‖ + ⟪r, laplaceRungeLenz mu r v⟫_ℝ = keplerAngularMomentumSq r v / mu := by
  rw [inner_laplaceRungeLenz_left hmu hr v, add_sub_cancel]

/-- **Fundamental energy--eccentricity identity**: for $\mu \ne 0$ and $r \ne 0$,
$\|e_\mu(r, v)\|^2 - 1 = 2 \mathcal{E}_\mu(r, v) H^2(r, v) / \mu^2$. -/
theorem norm_laplaceRungeLenz_sq_sub_one {mu : ℝ} (hmu : mu ≠ 0) {r : E} (hr : r ≠ 0) (v : E) :
    ‖laplaceRungeLenz mu r v‖ ^ 2 - 1 =
      2 * visVivaEnergy mu r v * keplerAngularMomentumSq r v / mu ^ 2 := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [laplaceRungeLenz_def, visVivaEnergy_def, keplerAngularMomentumSq_def, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hmu, hnorm]
  ring

/-- Squared norm formula for `Dynamics.laplaceRungeLenz` when $\mu \ne 0$ and $r \ne 0$:
$\|e_\mu(r, v)\|^2 = 1 + 2 \mathcal{E}_\mu(r, v) H^2(r, v) / \mu^2$. -/
theorem norm_laplaceRungeLenz_sq {mu : ℝ} (hmu : mu ≠ 0) {r : E} (hr : r ≠ 0) (v : E) :
    ‖laplaceRungeLenz mu r v‖ ^ 2 =
      1 + 2 * visVivaEnergy mu r v * keplerAngularMomentumSq r v / mu ^ 2 := by
  linarith [norm_laplaceRungeLenz_sq_sub_one hmu hr v]

/-- **Elliptic bound-state criterion**: if $\mu \ne 0$ and $r, v \in E$ are linearly independent
over $\mathbb{R}$, then $\mathcal{E}_\mu(r, v) < 0$ if and only if $\|e_\mu(r, v)\| < 1$. -/
theorem visVivaEnergy_neg_iff_norm_laplaceRungeLenz_lt_one {mu : ℝ} (hmu : mu ≠ 0) {r v : E}
    (hli : LinearIndependent ℝ ![r, v]) :
    visVivaEnergy mu r v < 0 ↔ ‖laplaceRungeLenz mu r v‖ < 1 := by
  have hr : r ≠ 0 := by simpa using hli.ne_zero (0 : Fin 2)
  have hH : 0 < keplerAngularMomentumSq r v :=
    keplerAngularMomentumSq_pos_iff_linearIndependent.mpr hli
  have hfac : 0 < 2 * keplerAngularMomentumSq r v / mu ^ 2 :=
    div_pos (mul_pos two_pos hH) (sq_pos_of_ne_zero hmu)
  have hsq_lt : ‖laplaceRungeLenz mu r v‖ < 1 ↔ ‖laplaceRungeLenz mu r v‖ ^ 2 - 1 < 0 := by
    rw [sub_neg, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  have hprod : 2 * visVivaEnergy mu r v * keplerAngularMomentumSq r v / mu ^ 2 =
      visVivaEnergy mu r v * (2 * keplerAngularMomentumSq r v / mu ^ 2) := by ring
  rw [hsq_lt, norm_laplaceRungeLenz_sq_sub_one hmu hr v, hprod]
  constructor
  · exact fun hE ↦ mul_neg_of_neg_of_pos hE hfac
  · intro hneg
    by_contra hge
    push Not at hge
    linarith [mul_nonneg hge hfac.le]

end ConicIdentities

/-! ### Conservation of conic integrals along Keplerian trajectories -/

section ConservationHelper

private lemma eq_of_convex_of_hasDerivAt_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {I : Set ℝ} (hI : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ ↦ (0 : G)) (C := 0)
    (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end ConservationHelper

section InnerProductConservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pointwise conservation of squared angular momentum**: along any Keplerian solution $r$ on
$I \subseteq \mathbb{R}$, the map $s \mapsto H^2(r(s), \dot{r}(s))$ has derivative $0$ at every
$t \in I$. -/
theorem IsKeplerSolutionOn.hasDerivAt_keplerAngularMomentumSq {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ keplerAngularMomentumSq (r s) (deriv r s)) 0 t := by
  have hrd : HasDerivAt r (deriv r t) t := hr.hasDerivAt ht
  have hvd : HasDerivAt (deriv r) (keplerAccel mu (r t)) t := hr.hasDerivAt_deriv ht
  have hr2 : HasDerivAt (fun s ↦ ‖r s‖ ^ 2) (2 * ⟪r t, deriv r t⟫_ℝ) t := by
    refine ((hrd.inner ℝ hrd).congr_of_eventuallyEq
      (.of_forall fun s ↦ (real_inner_self_eq_norm_sq (r s)).symm)).congr_deriv ?_
    rw [real_inner_comm (deriv r t) (r t)]
    ring
  have hv2 : HasDerivAt (fun s ↦ ‖deriv r s‖ ^ 2)
      (2 * ⟪deriv r t, keplerAccel mu (r t)⟫_ℝ) t := by
    refine ((hvd.inner ℝ hvd).congr_of_eventuallyEq
      (.of_forall fun s ↦ (real_inner_self_eq_norm_sq (deriv r s)).symm)).congr_deriv ?_
    rw [real_inner_comm (keplerAccel mu (r t)) (deriv r t)]
    ring
  have hrv : HasDerivAt (fun s ↦ ⟪r s, deriv r s⟫_ℝ)
      (⟪r t, keplerAccel mu (r t)⟫_ℝ + ⟪deriv r t, deriv r t⟫_ℝ) t :=
    hrd.inner ℝ hvd
  refine ((hr2.mul hv2).sub (hrv.pow 2)).congr_of_eventuallyEq
    (.of_forall fun s ↦ (keplerAngularMomentumSq_def (r s) (deriv r s)).symm) |>.congr_deriv ?_
  rw [keplerAccel_def, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (deriv r t) (r t)]
  ring

/-- **Constancy of squared angular momentum on convex time domains**: if $r$ is a Keplerian solution
on a convex set $I \subseteq \mathbb{R}$, then $H^2(r(t_1), \dot{r}(t_1)) =
H^2(r(t_2), \dot{r}(t_2))$ for all $t_1, t_2 \in I$. -/
theorem IsKeplerSolutionOn.keplerAngularMomentumSq_eq_of_convex {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hI : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    keplerAngularMomentumSq (r t₁) (deriv r t₁) = keplerAngularMomentumSq (r t₂) (deriv r t₂) :=
  eq_of_convex_of_hasDerivAt_zero hI (fun _ hs ↦ hr.hasDerivAt_keplerAngularMomentumSq hs) ht₁ ht₂

/-- **Pointwise conservation of the Laplace--Runge--Lenz vector**: for $\mu \ne 0$, along any
Keplerian solution $r$ on $I \subseteq \mathbb{R}$, the map $s \mapsto e_\mu(r(s), \dot{r}(s))$ has
derivative $0$ at every $t \in I$. -/
theorem IsKeplerSolutionOn.hasDerivAt_laplaceRungeLenz {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hmu : mu ≠ 0) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ laplaceRungeLenz mu (r s) (deriv r s)) 0 t := by
  have hne : r t ≠ 0 := hr.ne_zero ht
  have hnorm_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hrd : HasDerivAt r (deriv r t) t := hr.hasDerivAt ht
  have hvd : HasDerivAt (deriv r) (keplerAccel mu (r t)) t := hr.hasDerivAt_deriv ht
  have hv2_div : HasDerivAt (fun s ↦ ‖deriv r s‖ ^ 2 / mu)
      (-(2 * ⟪r t, deriv r t⟫_ℝ / ‖r t‖ ^ 3)) t := by
    have hv2 : HasDerivAt (fun s ↦ ‖deriv r s‖ ^ 2)
        (2 * ⟪deriv r t, keplerAccel mu (r t)⟫_ℝ) t := by
      refine ((hvd.inner ℝ hvd).congr_of_eventuallyEq
        (.of_forall fun s ↦ (real_inner_self_eq_norm_sq (deriv r s)).symm)).congr_deriv ?_
      rw [real_inner_comm (keplerAccel mu (r t)) (deriv r t)]
      ring
    refine (hv2.div_const mu).congr_deriv ?_
    rw [keplerAccel_def, real_inner_smul_right, real_inner_comm (deriv r t) (r t)]
    field_simp [hmu, hnorm_ne]
  have hinv_norm : HasDerivAt (fun s ↦ 1 / ‖r s‖) (-(⟪r t, deriv r t⟫_ℝ / ‖r t‖ ^ 3)) t := by
    have hnorm_d := (TauCeti.hasFDerivAt_norm_of_ne hne).comp_hasDerivAt t hrd
    have hinv := (hasDerivAt_inv hnorm_ne).scomp t hnorm_d
    refine (hinv.congr_of_eventuallyEq (.of_forall fun s ↦ one_div ‖r s‖)).congr_deriv ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnorm_ne]
  have hc₁ : HasDerivAt (fun s ↦ ‖deriv r s‖ ^ 2 / mu - 1 / ‖r s‖)
      (-(⟪r t, deriv r t⟫_ℝ / ‖r t‖ ^ 3)) t := by
    refine (hv2_div.sub hinv_norm).congr_deriv ?_
    ring
  have hc₂ : HasDerivAt (fun s ↦ ⟪r s, deriv r s⟫_ℝ / mu)
      (‖deriv r t‖ ^ 2 / mu - 1 / ‖r t‖) t := by
    refine ((hrd.inner ℝ hvd).div_const mu).congr_deriv ?_
    rw [keplerAccel_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    field_simp [hmu, hnorm_ne]
    ring
  refine (((hc₁.fun_smul hrd).sub (hc₂.fun_smul hvd)).congr_of_eventuallyEq
    (.of_forall fun s ↦ (laplaceRungeLenz_def mu (r s) (deriv r s)).symm)).congr_deriv ?_
  rw [keplerAccel_def, smul_smul]
  have hcoef : (⟪r t, deriv r t⟫_ℝ / mu) * -(mu / ‖r t‖ ^ 3) =
      -(⟪r t, deriv r t⟫_ℝ / ‖r t‖ ^ 3) := by
    field_simp [hmu]
  rw [hcoef]
  module

/-- **Constancy of the Laplace--Runge--Lenz vector on convex time domains**: if $\mu \ne 0$ and $r$
is a Keplerian solution on a convex set $I \subseteq \mathbb{R}$, then $e_\mu(r(t_1), \dot{r}(t_1))
= e_\mu(r(t_2), \dot{r}(t_2))$ for all $t_1, t_2 \in I$. -/
theorem IsKeplerSolutionOn.laplaceRungeLenz_eq_of_convex {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hmu : mu ≠ 0) (hI : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    laplaceRungeLenz mu (r t₁) (deriv r t₁) = laplaceRungeLenz mu (r t₂) (deriv r t₂) :=
  eq_of_convex_of_hasDerivAt_zero hI (fun _ hs ↦ hr.hasDerivAt_laplaceRungeLenz hmu hs) ht₁ ht₂

end InnerProductConservation

section ThreeDimensionalConservation

private noncomputable def keplerAngularMomentum3DBilinear :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ keplerAngularMomentum3D
      keplerAngularMomentum3D_add_left
      keplerAngularMomentum3D_smul_left
      keplerAngularMomentum3D_add_right
      keplerAngularMomentum3D_smul_right)
    1
    (fun r v ↦ by
      simpa only [LinearMap.mk₂_apply, one_mul] using norm_keplerAngularMomentum3D_le r v)

/-- Product rule for `Dynamics.keplerAngularMomentum3D` along differentiable curves in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_keplerAngularMomentum3D {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ keplerAngularMomentum3D (f s) (g s))
      (keplerAngularMomentum3D (f t) g' + keplerAngularMomentum3D f' (g t)) t :=
  keplerAngularMomentum3DBilinear.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)

/-- **Pointwise conservation of three-dimensional angular momentum**: along any Keplerian solution
$r : \mathbb{R} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ on $I \subseteq
\mathbb{R}$, the map $s \mapsto r(s) \times \dot{r}(s)$ has derivative $0$ at every $t \in I$. -/
theorem IsKeplerSolutionOn.hasDerivAt_keplerAngularMomentum3D {mu : ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ keplerAngularMomentum3D (r s) (deriv r s)) 0 t := by
  refine (Dynamics.hasDerivAt_keplerAngularMomentum3D (hr.hasDerivAt ht)
    (hr.hasDerivAt_deriv ht)).congr_deriv ?_
  rw [keplerAccel_def, keplerAngularMomentum3D_smul_right, keplerAngularMomentum3D_self,
    keplerAngularMomentum3D_self, smul_zero, add_zero]

/-- **Constancy of three-dimensional angular momentum on convex time domains**: if $r$ is a
Keplerian solution in `EuclideanSpace ℝ (Fin 3)` on a convex set $I \subseteq \mathbb{R}$, then
$r(t_1) \times \dot{r}(t_1) = r(t_2) \times \dot{r}(t_2)$ for all $t_1, t_2 \in I$. -/
theorem IsKeplerSolutionOn.keplerAngularMomentum3D_eq_of_convex {mu : ℝ}
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hI : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    keplerAngularMomentum3D (r t₁) (deriv r t₁) = keplerAngularMomentum3D (r t₂) (deriv r t₂) :=
  eq_of_convex_of_hasDerivAt_zero hI (fun _ hs ↦ hr.hasDerivAt_keplerAngularMomentum3D hs) ht₁ ht₂

end ThreeDimensionalConservation

end Dynamics
