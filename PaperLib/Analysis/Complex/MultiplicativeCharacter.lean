module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Basis.Defs

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DenseEmbedding

/-!
# Locally Bounded Additive Maps and Multiplicative Characters on Complex and Normed Spaces

This module develops automatic linearity and continuity for locally bounded additive maps on real
normed spaces, classifications of continuous one-parameter multiplicative scalar groups, continuous
bounded complex additive characters on real normed and Hilbert spaces, and the classification of
continuous multiplicative maps on $\mathbb{C}$:

1. **Locally bounded additive maps on normed spaces (`AddMonoidHom`)**: any additive homomorphism
   $u : E \to_+ F$ between real normed spaces that is bounded on an open ball around $0$ (or around
   any point, or continuous at one point, or bounded along coordinate intervals of a finite basis)
   is automatically $\mathbb{R}$-linear and continuous
   (`AddMonoidHom.toContinuousLinearMapOfBddOnBall`).
2. **One-parameter multiplicative scalar groups (`Complex.eq_exp_mul_of_continuous_add_mul`)**:
   every continuous homomorphism $f : (\mathbb{R}, +) \to (\mathbb{C}, \cdot)$ with $f(0) = 1$ has
   the form $f(t) = \exp(c t)$ for a unique $c \in \mathbb{C}$, with pure-imaginary and integer
   specializations when $f$ is bounded or $2\pi$-periodic.
3. **Continuous bounded additive characters on normed and inner-product spaces**: every continuous
   bounded nonzero homomorphism $\chi : (E, +) \to (\mathbb{C}, \cdot)$ has the form
   $\chi(x) = \exp(i L(x))$ for a continuous linear functional $L : E \to_L[\mathbb{R}] \mathbb{R}$,
   and on a complete real inner-product space equals $\chi(x) = \exp(-2\pi i \langle x, v\rangle)$
   for a unique vector $v \in E$
   (`InnerProductSpace.eq_exp_neg_two_pi_I_inner_of_continuous_bounded_add_mul`).
4. **Continuous multiplicative maps on $\mathbb{C}$**: every continuous injective multiplicative map
   $\beta : \mathbb{C} \to \mathbb{C}$ has the form
   $\beta(c) = (c / \|c\|)^k \|c\|^\alpha$ for $c \neq 0$ with $\mathrm{Re}(\alpha) > 0$ and
   $k \in \{1, -1\}$ (`Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective`); bijectivity
   together with real differentiability of both $\beta$ and $\beta^{-1}$ at $0$ forces $\beta$ to be
   either the identity or complex conjugation, as does continuity combined with additivity and
   multiplicativity (`Complex.eq_id_or_conj_of_continuous_add_mul`).
5. **Non-vacuity and sharpness witnesses**: explicit construction of a continuous multiplicative
   bijection whose inverse fails real differentiability at $0$, together with Hamel, unbounded, and
   non-injective sharpness witnesses.

## Main declarations

* `AddMonoidHom.smul_of_bddOn_ball`, `AddMonoidHom.continuous_of_bddOn_ball`,
  `AddMonoidHom.toContinuousLinearMapOfBddOnBall`,
  `AddMonoidHom.toContinuousLinearMapOfContinuous`,
  `AddMonoidHom.toContinuousLinearMapOfBddOnBasisIoo`: automatic $\mathbb{R}$-linearity and
  continuity of locally bounded additive maps.
* `Complex.eq_exp_mul_of_continuous_add_mul`,
  `Complex.exists_unique_ofReal_mul_I_of_continuous_bounded_add_mul`,
  `Complex.exists_unique_int_mul_I_of_continuous_add_mul_two_pi`: continuous complex one-parameter
  multiplicative groups and bounded / periodic specializations.
* `NormedSpace.eq_exp_continuousLinearMap_mul_I_of_continuous_bounded_add_mul`,
  `InnerProductSpace.eq_exp_neg_two_pi_I_inner_of_continuous_bounded_add_mul`,
  `InnerProductSpace.eq_exp_neg_two_pi_I_inner_unique`: representation of continuous bounded
  additive characters on real normed and complete inner-product spaces.
* `Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective`,
  `Complex.eq_id_or_conj_of_continuous_mul_bijective_differentiableAt_zero`,
  `Complex.eq_id_or_conj_of_continuous_add_mul`: classifications of continuous multiplicative
  injective maps, bijective maps differentiable with their inverse at $0$, and continuous
  ring endomorphisms of $\mathbb{C}$.
* `Complex.conjNormMulChar`, `Complex.exists_continuous_mul_bij_diff_symm_not_diff`,
  `Real.exists_addMonoidHom_not_bddOn_ball`: sharpness and non-vacuity witnesses.

## References

* Satyajyoti Achar, Md Hasan Ali Biswas, Ramesh Manna, *Characterization of Fourier transform of
  Hilbert space Valued functions*, arXiv:2610.36957 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Locally Bounded Additive Maps on Real Normed Spaces -/

namespace AddMonoidHom

section NormedAddCommGroup

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- An additive homomorphism bounded on any open ball in a normed abelian group is bounded on an
open ball centered at `0`. -/
theorem bddOn_ball_zero_of_bddOn_ball (u : E →+ F)
    (h : ∃ x₀ : E, ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball x₀ r, ‖u x‖ ≤ C) :
    ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C := by
  obtain ⟨x₀, r, hr, C, hball⟩ := h
  refine ⟨r, hr, C + ‖u x₀‖, fun y hy ↦ ?_⟩
  have hxy : x₀ + y ∈ Metric.ball x₀ r := by
    simpa [Metric.mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hy
  calc ‖u y‖
      = ‖u (x₀ + y) - u x₀‖ := by rw [map_add, add_sub_cancel_left]
    _ ≤ ‖u (x₀ + y)‖ + ‖u x₀‖ := norm_sub_le _ _
    _ ≤ C + ‖u x₀‖ := by gcongr; exact hball _ hxy

/-- An additive homomorphism between normed abelian groups that is continuous at a single point
`x₀` is bounded on an open ball centered at `0`. -/
theorem bddOn_ball_of_continuousAt (u : E →+ F) {x₀ : E} (hc : ContinuousAt u x₀) :
    ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C := by
  have hev := hc.eventually (Metric.ball_mem_nhds (u x₀) zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨r, hr, 1, fun y hy ↦ ?_⟩
  have hdist : dist (x₀ + y) x₀ < r := by
    simpa [dist_eq_norm] using mem_ball_zero_iff.mp hy
  have hdiff : dist (u (x₀ + y)) (u x₀) < 1 := hball hdist
  rw [dist_eq_norm, map_add, add_sub_cancel_left] at hdiff
  exact hdiff.le

end NormedAddCommGroup

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Any additive homomorphism between real normed spaces that is bounded on a ball around `0` is
$\mathbb{R}$-homogeneous: `u (c • x) = c • u x` for all `c : ℝ` and `x : E`. -/
theorem smul_of_bddOn_ball (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C)
    (c : ℝ) (x : E) : u (c • x) = c • u x := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨r, hr, C, hball⟩ := hu
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  let φ : ℝ →+ ℝ :=
    { toFun := fun t ↦ ℓ (u (t • x))
      map_zero' := by simp
      map_add' := fun s t ↦ by rw [add_smul, map_add, map_add] }
  let a : ℝ := r / ‖x‖
  have ha : 0 < a := div_pos hr hxnorm
  have hbdd : ∀ t ∈ Ioo (-a) a, φ t ≤ ‖ℓ‖ * C := by
    intro t ht
    have ht_abs : |t| < r / ‖x‖ := abs_lt.mpr ⟨ht.1, ht.2⟩
    have htx_ball : t • x ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ hxnorm).mp ht_abs
    calc φ t
        ≤ ‖ℓ (u (t • x))‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖u (t • x)‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * C := mul_le_mul_of_nonneg_left (hball _ htx_ball) (norm_nonneg ℓ)
  have hlin := Real.eq_mul_one_of_bddAbove_Ioo (neg_lt_self ha) hbdd c
  change ℓ (u (c • x)) = ℓ (u ((1 : ℝ) • x)) * c at hlin
  rw [one_smul, mul_comm, ← smul_eq_mul, ← ℓ.map_smul] at hlin
  exact hlin

/-- The $\mathbb{R}$-linear map underlying an additive homomorphism bounded on a ball around `0`. -/
def toLinearMapOfBddOnBall (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) : E →ₗ[ℝ] F where
  toFun := u
  map_add' := u.map_add
  map_smul' := smul_of_bddOn_ball u hu

/-- Definitional unfolding of `AddMonoidHom.toLinearMapOfBddOnBall`. -/
theorem toLinearMapOfBddOnBall_def (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) :
    toLinearMapOfBddOnBall u hu =
      { toFun := u, map_add' := u.map_add, map_smul' := smul_of_bddOn_ball u hu } :=
  rfl

/-- Pointwise evaluation of `AddMonoidHom.toLinearMapOfBddOnBall`. -/
@[simp, grind =]
theorem toLinearMapOfBddOnBall_apply (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) (x : E) :
    toLinearMapOfBddOnBall u hu x = u x :=
  rfl

/-- Every additive homomorphism between real normed spaces that is bounded on an open ball around
`0` is continuous. -/
theorem continuous_of_bddOn_ball (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) : Continuous u := by
  obtain ⟨r, hr, C, hball⟩ := hu
  have hC : 0 ≤ C := by simpa using hball 0 (Metric.mem_ball_self hr)
  let uL : E →ₗ[ℝ] F := toLinearMapOfBddOnBall u ⟨r, hr, C, hball⟩
  have hbound : ∀ x : E, ‖uL x‖ ≤ (2 * C / r) * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [uL]
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let t : ℝ := r / (2 * ‖x‖)
    have ht : 0 < t := div_pos hr (by positivity)
    have htx_ball : t • x ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
      have htx_eq : t * ‖x‖ = r / 2 := by
        dsimp [t]; field_simp [hxnorm.ne']
      linarith
    have hnorm : t * ‖u x‖ ≤ C := by
      have hsmul : u (t • x) = t • u x := smul_of_bddOn_ball u ⟨r, hr, C, hball⟩ t x
      calc t * ‖u x‖
          = ‖t • u x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        _ = ‖u (t • x)‖ := by rw [hsmul]
        _ ≤ C := hball _ htx_ball
    change ‖u x‖ ≤ (2 * C / r) * ‖x‖
    have hinv : t⁻¹ = (2 * ‖x‖) / r := by dsimp [t]; rw [inv_div]
    calc ‖u x‖
        = t⁻¹ * (t * ‖u x‖) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ ≤ ((2 * ‖x‖) / r) * C := by
          rw [← hinv]
          exact mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (2 * C / r) * ‖x‖ := by ring
  exact (uL.mkContinuous (2 * C / r) hbound).continuous.congr fun _ ↦ rfl

/-- Upgrades an additive homomorphism bounded on an open ball around `0` to a continuous
$\mathbb{R}$-linear map `E →L[ℝ] F`. -/
noncomputable def toContinuousLinearMapOfBddOnBall (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) : E →L[ℝ] F where
  toLinearMap := toLinearMapOfBddOnBall u hu
  cont := continuous_of_bddOn_ball u hu

/-- Definitional unfolding of `AddMonoidHom.toContinuousLinearMapOfBddOnBall`. -/
theorem toContinuousLinearMapOfBddOnBall_def (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) :
    toContinuousLinearMapOfBddOnBall u hu =
      { toLinearMap := toLinearMapOfBddOnBall u hu, cont := continuous_of_bddOn_ball u hu } :=
  rfl

/-- Pointwise evaluation of `AddMonoidHom.toContinuousLinearMapOfBddOnBall`. -/
@[simp, grind =]
theorem toContinuousLinearMapOfBddOnBall_apply (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) (x : E) :
    toContinuousLinearMapOfBddOnBall u hu x = u x :=
  rfl

/-- Underlying linear map of `AddMonoidHom.toContinuousLinearMapOfBddOnBall`. -/
theorem toContinuousLinearMapOfBddOnBall_toLinearMap (u : E →+ F)
    (hu : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C) :
    (toContinuousLinearMapOfBddOnBall u hu : E →ₗ[ℝ] F) = toLinearMapOfBddOnBall u hu :=
  rfl

/-- Upgrades an additive homomorphism continuous at a single point `x₀` to a continuous
$\mathbb{R}$-linear map `E →L[ℝ] F`. -/
noncomputable def toContinuousLinearMapOfContinuousAt (u : E →+ F) {x₀ : E}
    (hc : ContinuousAt u x₀) : E →L[ℝ] F :=
  u.toContinuousLinearMapOfBddOnBall (u.bddOn_ball_of_continuousAt hc)

/-- Definitional unfolding of `AddMonoidHom.toContinuousLinearMapOfContinuousAt`. -/
theorem toContinuousLinearMapOfContinuousAt_def (u : E →+ F) {x₀ : E} (hc : ContinuousAt u x₀) :
    toContinuousLinearMapOfContinuousAt u hc =
      u.toContinuousLinearMapOfBddOnBall (u.bddOn_ball_of_continuousAt hc) :=
  rfl

/-- Pointwise evaluation of `AddMonoidHom.toContinuousLinearMapOfContinuousAt`. -/
@[simp, grind =]
theorem toContinuousLinearMapOfContinuousAt_apply (u : E →+ F) {x₀ : E} (hc : ContinuousAt u x₀)
    (x : E) : toContinuousLinearMapOfContinuousAt u hc x = u x :=
  rfl

/-- Upgrades a continuous additive homomorphism `u : E →+ F` to a continuous $\mathbb{R}$-linear
map `E →L[ℝ] F`. -/
noncomputable def toContinuousLinearMapOfContinuous (u : E →+ F) (hc : Continuous u) :
    E →L[ℝ] F :=
  u.toContinuousLinearMapOfContinuousAt (hc.continuousAt (x := 0))

/-- Definitional unfolding of `AddMonoidHom.toContinuousLinearMapOfContinuous`. -/
theorem toContinuousLinearMapOfContinuous_def (u : E →+ F) (hc : Continuous u) :
    toContinuousLinearMapOfContinuous u hc =
      u.toContinuousLinearMapOfContinuousAt (hc.continuousAt (x := 0)) :=
  rfl

/-- Pointwise evaluation of `AddMonoidHom.toContinuousLinearMapOfContinuous`. -/
@[simp, grind =]
theorem toContinuousLinearMapOfContinuous_apply (u : E →+ F) (hc : Continuous u) (x : E) :
    toContinuousLinearMapOfContinuous u hc x = u x :=
  rfl

/-- On a finite-dimensional real normed space, an additive map `u : E →+ F` bounded on a
non-degenerate open interval along each ray of a finite basis is $\mathbb{R}$-homogeneous. -/
theorem smul_of_bddOn_basis_Ioo {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) (u : E →+ F)
    (hb : ∀ i : ι, ∃ a c M : ℝ, a < c ∧ ∀ t ∈ Ioo a c, ‖u (t • b i)‖ ≤ M)
    (c : ℝ) (x : E) : u (c • x) = c • u x := by
  cases nonempty_fintype ι
  have hbasis : ∀ (i : ι) (t : ℝ), u (t • b i) = t • u (b i) := by
    intro i t
    obtain ⟨a, d, M, had, hbdd⟩ := hb i
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro ℓ
    let φ : ℝ →+ ℝ :=
      { toFun := fun s ↦ ℓ (u (s • b i))
        map_zero' := by simp
        map_add' := fun s₁ s₂ ↦ by rw [add_smul, map_add, map_add] }
    have hφ : ∀ s ∈ Ioo a d, φ s ≤ ‖ℓ‖ * M := fun s hs ↦
      (Real.le_norm_self _).trans
        ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbdd s hs) (norm_nonneg ℓ)))
    have hlin := Real.eq_mul_one_of_bddAbove_Ioo had hφ t
    change ℓ (u (t • b i)) = ℓ (u ((1 : ℝ) • b i)) * t at hlin
    rw [one_smul, mul_comm, ← smul_eq_mul, ← ℓ.map_smul] at hlin
    exact hlin
  have hx : x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
  have hcx : c • x = ∑ i : ι, (c * b.repr x i) • b i := by
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  calc u (c • x)
      = u (∑ i : ι, (c * b.repr x i) • b i) := by rw [hcx]
    _ = ∑ i : ι, u ((c * b.repr x i) • b i) := map_sum u _ _
    _ = ∑ i : ι, (c * b.repr x i) • u (b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ hbasis i _
    _ = c • ∑ i : ι, b.repr x i • u (b i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    _ = c • ∑ i : ι, u (b.repr x i • b i) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ (hbasis i _).symm
    _ = c • u (∑ i : ι, b.repr x i • b i) := by rw [← map_sum]
    _ = c • u x := by rw [← hx]

/-- On a finite-dimensional real normed space, an additive map bounded on a non-degenerate open
interval along each ray of a finite basis is continuous. -/
theorem continuous_of_bddOn_basis_Ioo {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (u : E →+ F)
    (hb : ∀ i : ι, ∃ a c M : ℝ, a < c ∧ ∀ t ∈ Ioo a c, ‖u (t • b i)‖ ≤ M) :
    Continuous u := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let uL : E →ₗ[ℝ] F :=
    { toFun := u
      map_add' := u.map_add
      map_smul' := smul_of_bddOn_basis_Ioo b u hb }
  exact uL.toContinuousLinearMap.continuous

/-- Upgrades an additive map bounded along a finite basis of a real normed space to a continuous
$\mathbb{R}$-linear map `E →L[ℝ] F`. -/
noncomputable def toContinuousLinearMapOfBddOnBasisIoo {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (u : E →+ F)
    (hb : ∀ i : ι, ∃ a c M : ℝ, a < c ∧ ∀ t ∈ Ioo a c, ‖u (t • b i)‖ ≤ M) :
    E →L[ℝ] F where
  toFun := u
  map_add' := u.map_add
  map_smul' := smul_of_bddOn_basis_Ioo b u hb
  cont := continuous_of_bddOn_basis_Ioo b u hb

/-- Definitional unfolding of `AddMonoidHom.toContinuousLinearMapOfBddOnBasisIoo`. -/
theorem toContinuousLinearMapOfBddOnBasisIoo_def {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (u : E →+ F)
    (hb : ∀ i : ι, ∃ a c M : ℝ, a < c ∧ ∀ t ∈ Ioo a c, ‖u (t • b i)‖ ≤ M) :
    toContinuousLinearMapOfBddOnBasisIoo b u hb =
      { toFun := u
        map_add' := u.map_add
        map_smul' := smul_of_bddOn_basis_Ioo b u hb
        cont := continuous_of_bddOn_basis_Ioo b u hb } :=
  rfl

/-- Pointwise evaluation of `AddMonoidHom.toContinuousLinearMapOfBddOnBasisIoo`. -/
@[simp, grind =]
theorem toContinuousLinearMapOfBddOnBasisIoo_apply {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) (u : E →+ F)
    (hb : ∀ i : ι, ∃ a c M : ℝ, a < c ∧ ∀ t ∈ Ioo a c, ‖u (t • b i)‖ ≤ M) (x : E) :
    toContinuousLinearMapOfBddOnBasisIoo b u hb x = u x :=
  rfl

end NormedSpace

end AddMonoidHom

/-! ### Continuous One-Parameter Multiplicative Scalar Groups -/

namespace Complex

private lemma norm_exp_eq (z : ℂ) : ‖exp z‖ = Real.exp z.re := by
  conv_lhs => rw [← re_add_im z, exp_add, norm_mul, norm_exp_ofReal, norm_exp_ofReal_mul_I, mul_one]

/-- Every continuous one-parameter multiplicative scalar group `f : ℝ → ℂ` with `f 0 = 1` and
`∀ s t, f (s + t) = f s * f t` has the exponential form `f t = Complex.exp (c * t)` for a unique
`c : ℂ`. -/
theorem eq_exp_mul_of_continuous_add_mul {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hadd : ∀ s t : ℝ, f (s + t) = f s * f t) :
    ∃! c : ℂ, ∀ t : ℝ, f t = exp (c * t) := by
  let F : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, f t
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (f u) u :=
    fun u ↦ (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ F δ ≠ 0 := by
    have h0 := (hF_deriv 0).tendsto_slope_zero_right
    simp only [zero_add, hF0, sub_zero, hf0] at h0
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • F t ≠ 0 := h0.eventually_ne one_ne_zero
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨δ, hδ_ne, hδ_pos⟩ := (hev.and hev_pos).exists
    exact ⟨δ, hδ_pos, fun h ↦ by simp [h] at hδ_ne⟩
  obtain ⟨δ, _, hFδ_ne⟩ := hδ_exists
  let I : ℂ := F δ
  have hmul_I : ∀ x : ℝ, f x * I = F (x + δ) - F x := by
    intro x
    calc f x * I
        = ∫ t in (0 : ℝ)..δ, f x * f t := (intervalIntegral.integral_const_mul (f x) f).symm
      _ = ∫ t in (0 : ℝ)..δ, f (t + x) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [add_comm t x, hadd]
      _ = ∫ u in x..(x + δ), f u := by
          simp [zero_add, add_comm δ x, intervalIntegral.integral_comp_add_right f x]
      _ = F (x + δ) - F x := by
          rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x (x + δ))]
  have hf_eq : f = fun x : ℝ ↦ I⁻¹ * (F (x + δ) - F x) := by
    ext x
    rw [← hmul_I x, mul_comm (f x) I, inv_mul_cancel_left₀ hFδ_ne]
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq]
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ F (u + δ)) (f (x + δ)) x :=
      (hF_deriv (x + δ)).comp_add_const x δ
    exact ((h1.sub (hF_deriv x)).const_mul I⁻¹).differentiableAt
  let c : ℂ := deriv f 0
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (c * f t) t := by
    intro t
    have ht : HasDerivAt f (deriv f t) t := (hf_diff t).hasDerivAt
    have ht0 : HasDerivAt f (deriv f t) (t + 0) := by simpa using ht
    have hcomp1 : HasDerivAt (fun h : ℝ ↦ f (t + h)) (deriv f t) 0 :=
      ht0.comp_const_add t 0
    have hcomp2 : HasDerivAt (fun h : ℝ ↦ f t * f h) (f t * c) 0 :=
      (hf_diff 0).hasDerivAt.const_mul (f t)
    have heq_fun : (fun h : ℝ ↦ f (t + h)) = fun h : ℝ ↦ f t * f h := funext (hadd t)
    rw [heq_fun] at hcomp1
    have hc_eq : f t * c = deriv f t := hcomp2.unique hcomp1
    have hmul_comm : c * f t = deriv f t := by rw [mul_comm, hc_eq]
    exact hmul_comm ▸ ht
  let g : ℝ → ℂ := fun t ↦ exp (-c * t) * f t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hline : HasDerivAt (fun u : ℝ ↦ -c * (u : ℂ)) (-c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-c)
    have hexp : HasDerivAt (fun u : ℝ ↦ exp (-c * (u : ℂ))) (exp (-c * (t : ℂ)) * (-c)) t :=
      hline.cexp
    have hprod := hexp.mul (hf_deriv t)
    have hzero : exp (-c * (t : ℂ)) * (-c) * f t + exp (-c * (t : ℂ)) * (c * f t) = 0 := by ring
    rwa [hzero] at hprod
  have hg_const : ∀ t : ℝ, g t = 1 := by
    intro t
    have hdiff_g : Differentiable ℝ g := fun u ↦ (hg_deriv u).differentiableAt
    have hderiv_g : ∀ u : ℝ, deriv g u = 0 := fun u ↦ (hg_deriv u).deriv
    calc g t
        = g 0 := is_const_of_deriv_eq_zero hdiff_g hderiv_g t 0
      _ = 1 := by simp [g, hf0]
  refine ⟨c, fun t ↦ ?_, fun c' hc' ↦ ?_⟩
  · have hmul1 : exp (-c * t) * f t = 1 := hg_const t
    calc f t
        = exp (c * t) * (exp (-c * t) * f t) := by
          rw [← mul_assoc, ← exp_add, show c * (t : ℂ) + -c * (t : ℂ) = 0 by ring,
            exp_zero, one_mul]
      _ = exp (c * t) := by rw [hmul1, mul_one]
  · have hd1 : HasDerivAt (fun t : ℝ ↦ exp (c' * (t : ℂ))) c' 0 := by
      have hline : HasDerivAt (fun u : ℝ ↦ c' * (u : ℂ)) c' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul c'
      simpa using hline.cexp
    have hd2 : HasDerivAt f c 0 := by simpa [hf0] using hf_deriv 0
    have heq_f : (fun t : ℝ ↦ exp (c' * (t : ℂ))) = f := funext fun t ↦ (hc' t).symm
    rw [heq_f] at hd1
    exact hd1.unique hd2

/-- Every bounded continuous one-parameter multiplicative scalar group `f : ℝ → ℂ` with `f 0 = 1`
has the unitary form `f t = Complex.exp (θ * t * Complex.I)` for a unique `θ : ℝ`. -/
theorem exists_unique_ofReal_mul_I_of_continuous_bounded_add_mul {f : ℝ → ℂ} (hf : Continuous f)
    (hf0 : f 0 = 1) (hadd : ∀ s t : ℝ, f (s + t) = f s * f t)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) :
    ∃! θ : ℝ, ∀ t : ℝ, f t = exp (θ * t * I) := by
  obtain ⟨c, hc, hc_uniq⟩ := eq_exp_mul_of_continuous_add_mul hf hf0 hadd
  obtain ⟨C, hC⟩ := hbdd
  have hre : c.re = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let t : ℝ := -(max C 0) / (-c.re)
      have hprod : c.re * t = max C 0 := by
        dsimp [t]; field_simp [hne]
      have hle := hC t
      rw [hc t, norm_exp_eq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hprod] at hle
      have hexp := Real.add_one_le_exp (max C 0)
      linarith [le_max_left C 0]
    · let t : ℝ := (max C 0) / c.re
      have hprod : c.re * t = max C 0 := by
        dsimp [t]; field_simp [hne]
      have hle := hC t
      rw [hc t, norm_exp_eq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hprod] at hle
      have hexp := Real.add_one_le_exp (max C 0)
      linarith [le_max_left C 0]
  have hc_eq : c = (c.im : ℂ) * I := by
    apply Complex.ext
    · simp [hre]
    · simp
  refine ⟨c.im, fun t ↦ ?_, fun θ hθ ↦ ?_⟩
  · calc f t
        = exp (c * t) := hc t
      _ = exp (((c.im : ℂ) * I) * t) := by conv_lhs => rw [hc_eq]
      _ = exp ((c.im : ℂ) * t * I) := by ring_nf
  · have hcc' := hc_uniq ((θ : ℂ) * I) fun t ↦ by
      rw [hθ t]; ring_nf
    simpa using congrArg Complex.im hcc'

/-- Every bounded continuous one-parameter multiplicative scalar group `f : ℝ → ℂ` with `f 0 = 1`
takes values on the unit circle (`‖f t‖ = 1` for all `t : ℝ`). -/
theorem norm_eq_one_of_continuous_bounded_add_mul {f : ℝ → ℂ} (hf : Continuous f) (hf0 : f 0 = 1)
    (hadd : ∀ s t : ℝ, f (s + t) = f s * f t) (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (t : ℝ) :
    ‖f t‖ = 1 := by
  obtain ⟨θ, hθ, -⟩ := exists_unique_ofReal_mul_I_of_continuous_bounded_add_mul hf hf0 hadd hbdd
  rw [hθ t, show (θ : ℂ) * (t : ℂ) * I = ((θ * t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- Every $2\pi$-periodic continuous one-parameter multiplicative scalar group `f : ℝ → ℂ` with
`f 0 = 1` and `f (2 * π) = 1` has the form `f t = Complex.exp (k * t * Complex.I)` for a unique
integer `k : ℤ`. -/
theorem exists_unique_int_mul_I_of_continuous_add_mul_two_pi {f : ℝ → ℂ} (hf : Continuous f)
    (hf0 : f 0 = 1) (hadd : ∀ s t : ℝ, f (s + t) = f s * f t) (hper : f (2 * Real.pi) = 1) :
    ∃! k : ℤ, ∀ t : ℝ, f t = exp ((k : ℂ) * t * I) := by
  obtain ⟨c, hc, hc_uniq⟩ := eq_exp_mul_of_continuous_add_mul hf hf0 hadd
  have hexp1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by rw [← hc (2 * Real.pi), hper]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc_eq : c = (k : ℂ) * I := by
    apply mul_right_cancel₀ h2pi_ne
    calc c * (2 * (Real.pi : ℂ))
        = c * ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
      _ = (k : ℂ) * I * (2 * (Real.pi : ℂ)) := by ring
  refine ⟨k, fun t ↦ ?_, fun k' hk' ↦ ?_⟩
  · rw [hc t, hc_eq, mul_assoc, mul_comm I (t : ℂ), ← mul_assoc]
  · have hc' := hc_uniq ((k' : ℂ) * I) fun t ↦ by rw [hk' t]; ring_nf
    have hceq : ((k' : ℂ) * I) = (k : ℂ) * I := hc'.trans hc_eq
    have him := congrArg Complex.im hceq
    simp only [mul_I_im, intCast_re] at him
    exact Int.cast_injective him

end Complex

/-! ### Continuous Bounded Additive Characters on Real Normed and Hilbert Spaces -/

namespace NormedSpace

/-- Every continuous bounded nonzero additive character `χ : E → ℂ` on a real normed space has the
form `χ x = Complex.exp (L x * Complex.I)` for a continuous real linear functional
`L : E →L[ℝ] ℝ`. -/
theorem eq_exp_continuousLinearMap_mul_I_of_continuous_bounded_add_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : E → ℂ} (hcont : Continuous χ)
    (hbdd : ∃ C : ℝ, ∀ x : E, ‖χ x‖ ≤ C) (hne : χ ≠ 0)
    (hadd : ∀ x y : E, χ (x + y) = χ x * χ y) :
    ∃ L : E →L[ℝ] ℝ, ∀ x : E, χ x = Complex.exp ((L x : ℂ) * Complex.I) := by
  have hχ0 : χ 0 = 1 := by
    have hex : ∃ x₀ : E, χ x₀ ≠ 0 := Function.ne_iff.mp hne
    obtain ⟨x₀, hx₀⟩ := hex
    have hmul0 : χ x₀ = χ x₀ * χ 0 := by rw [← hadd, add_zero]
    exact mul_left_cancel₀ hx₀ (by rw [← hmul0, mul_one])
  have h1d : ∀ x : E, ∃! θ : ℝ, ∀ t : ℝ, χ (t • x) = Complex.exp ((θ : ℂ) * t * Complex.I) := by
    intro x
    have hf_cont : Continuous (fun t : ℝ ↦ χ (t • x)) :=
      hcont.comp (continuous_id.smul continuous_const)
    have hf0 : χ ((0 : ℝ) • x) = 1 := by simp [hχ0]
    have hf_add : ∀ s t : ℝ, χ ((s + t) • x) = χ (s • x) * χ (t • x) := by
      intro s t; rw [add_smul, hadd]
    obtain ⟨C, hC⟩ := hbdd
    exact Complex.exists_unique_ofReal_mul_I_of_continuous_bounded_add_mul
      hf_cont hf0 hf_add ⟨C, fun t ↦ hC (t • x)⟩
  let θfun : E → ℝ := fun x ↦ Classical.choose (h1d x)
  have hθ_spec : ∀ x : E, ∀ t : ℝ, χ (t • x) = Complex.exp ((θfun x : ℂ) * t * Complex.I) :=
    fun x ↦ (Classical.choose_spec (h1d x)).1
  have hθ_uniq : ∀ (x : E) (θ : ℝ),
      (∀ t : ℝ, χ (t • x) = Complex.exp ((θ : ℂ) * t * Complex.I)) → θ = θfun x :=
    fun x θ hθ ↦ (Classical.choose_spec (h1d x)).2 θ hθ
  let u : E →+ ℝ :=
    { toFun := θfun
      map_zero' := (hθ_uniq 0 0 fun t ↦ by simp [hχ0]).symm
      map_add' := fun x y ↦ by
        refine (hθ_uniq (x + y) (θfun x + θfun y) fun t ↦ ?_).symm
        rw [smul_add, hadd, hθ_spec x t, hθ_spec y t, ← Complex.exp_add]
        congr 1; push_cast; ring }
  have hcont0 : ContinuousAt χ 0 := hcont.continuousAt
  have hev := hcont0.eventually (Metric.ball_mem_nhds (χ 0) zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  have hbdd_u : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : E) r, ‖u x‖ ≤ C := by
    refine ⟨r, hr, Real.pi / 2, fun x hx ↦ ?_⟩
    rw [Real.norm_eq_abs]
    by_contra! hgt
    have hθ_pos : 0 < |u x| := lt_trans (half_pos Real.pi_pos) hgt
    let t : ℝ := (Real.pi / 2) / |u x|
    have ht_pos : 0 < t := div_pos (half_pos Real.pi_pos) hθ_pos
    have ht_le : t ≤ 1 := (div_le_one hθ_pos).mpr hgt.le
    have htx_ball : t • x ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖x‖
          ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ < r := mem_ball_zero_iff.mp hx
    have hdist : dist (χ (t • x)) 1 < 1 := by
      simpa [hχ0] using hball (by simpa [dist_eq_norm] using mem_ball_zero_iff.mp htx_ball)
    have hre_pos : 0 < (χ (t • x)).re := by
      rw [dist_eq_norm] at hdist
      have hre_le : 1 - (χ (t • x)).re ≤ ‖1 - χ (t • x)‖ := by
        simpa [Complex.sub_re] using Complex.re_le_norm (1 - χ (t • x))
      rw [norm_sub_rev] at hre_le
      linarith
    have hcos_zero : (χ (t • x)).re = 0 := by
      rw [hθ_spec x t]
      have harg : ((θfun x : ℂ) * (t : ℂ) * Complex.I) = ((θfun x * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
      rcases lt_or_gt_of_ne (abs_pos.mp hθ_pos) with hneg | hpos
      · have hneg' : θfun x < 0 := hneg
        have hprod : θfun x * t = -(Real.pi / 2) := by
          change θfun x * ((Real.pi / 2) / |θfun x|) = -(Real.pi / 2)
          rw [abs_of_neg hneg']; field_simp [hneg'.ne]
        rw [hprod, Real.cos_neg, Real.cos_pi_div_two]
      · have hpos' : 0 < θfun x := hpos
        have hprod : θfun x * t = Real.pi / 2 := by
          change θfun x * ((Real.pi / 2) / |θfun x|) = Real.pi / 2
          rw [abs_of_pos hpos']; field_simp [hpos'.ne']
        rw [hprod, Real.cos_pi_div_two]
    linarith
  refine ⟨u.toContinuousLinearMapOfBddOnBall hbdd_u, fun x ↦ ?_⟩
  change χ x = Complex.exp ((θfun x : ℂ) * Complex.I)
  simpa using hθ_spec x 1

end NormedSpace

namespace InnerProductSpace

/-- Every continuous bounded nonzero additive character `χ : E → ℂ` on a complete real
inner-product space (in particular on any finite-dimensional real inner-product space) is given by
`χ x = Complex.exp (-(2 * Real.pi * Complex.I) * ⟪x, v⟫_ℝ)` for some `v : E`. -/
theorem eq_exp_neg_two_pi_I_inner_of_continuous_bounded_add_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {χ : E → ℂ}
    (hcont : Continuous χ) (hbdd : ∃ C : ℝ, ∀ x : E, ‖χ x‖ ≤ C) (hne : χ ≠ 0)
    (hadd : ∀ x y : E, χ (x + y) = χ x * χ y) :
    ∃ v : E, ∀ x : E, χ x = Complex.exp (-(2 * Real.pi * Complex.I) * ⟪x, v⟫_ℝ) := by
  obtain ⟨L, hL⟩ :=
    NormedSpace.eq_exp_continuousLinearMap_mul_I_of_continuous_bounded_add_mul hcont hbdd hne hadd
  let M : StrongDual ℝ E := (-(2 * Real.pi)⁻¹) • L
  refine ⟨(InnerProductSpace.toDual ℝ E).symm M, fun x ↦ ?_⟩
  rw [hL x]
  congr 1
  have hinner : ⟪x, (InnerProductSpace.toDual ℝ E).symm M⟫_ℝ = M x := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hinner]
  change (L x : ℂ) * Complex.I =
    -(2 * (Real.pi : ℂ) * Complex.I) * ((-(2 * Real.pi)⁻¹ * L x : ℝ) : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Uniqueness of the frequency vector `v : E` representing a continuous additive character
`x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ⟪x, v⟫_ℝ)` on a real inner-product space. -/
theorem eq_exp_neg_two_pi_I_inner_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ : E}
    (h : ∀ x : E, Complex.exp (-(2 * Real.pi * Complex.I) * ⟪x, v₁⟫_ℝ) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ⟪x, v₂⟫_ℝ)) :
    v₁ = v₂ := by
  have hinner : ∀ w : E, ⟪w, v₁ - v₂⟫_ℝ = 0 := by
    intro w
    let f : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ⟪t • w, v₁⟫_ℝ)
    have hf_cont : Continuous f := by
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact ((continuous_id.smul continuous_const).inner continuous_const)
    have hf0 : f 0 = 1 := by simp [f]
    have hf_add : ∀ s t : ℝ, f (s + t) = f s * f t := by
      intro s t
      simp only [f, add_smul, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := by
      refine ⟨1, fun t ↦ ?_⟩
      have harg : -(2 * (Real.pi : ℂ) * Complex.I) * (⟪t • w, v₁⟫_ℝ : ℂ) =
          ((-2 * Real.pi * ⟪t • w, v₁⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show f t = Complex.exp ((-(2 * Real.pi * Complex.I)) * (⟪t • w, v₁⟫_ℝ : ℂ)) from rfl,
        harg, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨θ, _, hθ_uniq⟩ :=
      Complex.exists_unique_ofReal_mul_I_of_continuous_bounded_add_mul hf_cont hf0 hf_add hbdd
    have h1 : ∀ t : ℝ, f t = Complex.exp ((-2 * Real.pi * ⟪w, v₁⟫_ℝ : ℝ) * t * Complex.I) := by
      intro t
      dsimp [f]
      rw [real_inner_smul_left]
      congr 1; push_cast; ring
    have h2 : ∀ t : ℝ, f t = Complex.exp ((-2 * Real.pi * ⟪w, v₂⟫_ℝ : ℝ) * t * Complex.I) := by
      intro t
      dsimp [f]
      rw [h (t • w), real_inner_smul_left]
      congr 1; push_cast; ring
    have heq : (-2 * Real.pi * ⟪w, v₁⟫_ℝ) = (-2 * Real.pi * ⟪w, v₂⟫_ℝ) :=
      (hθ_uniq _ h1).trans (hθ_uniq _ h2).symm
    have h2pi : -2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hw : ⟪w, v₁⟫_ℝ = ⟪w, v₂⟫_ℝ := mul_left_cancel₀ h2pi heq
    rw [inner_sub_right, hw, sub_self]
  have hnorm := hinner (v₁ - v₂)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

end InnerProductSpace

/-! ### Continuous Multiplicative Maps on `ℂ` -/

namespace Complex

/-- Every continuous injective multiplicative map `β : ℂ → ℂ` has the polar power form
`β c = if c = 0 then 0 else (c / ‖c‖) ^ k * (‖c‖ : ℂ) ^ α` for some `α : ℂ` with `0 < α.re`
and `k ∈ {1, -1}`. -/
theorem eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective {β : ℂ → ℂ} (hcont : Continuous β)
    (hinj : Function.Injective β) (hmul : ∀ a b : ℂ, β (a * b) = β a * β b) :
    ∃ (α : ℂ) (k : ℤ), 0 < α.re ∧ (k = 1 ∨ k = -1) ∧
      ∀ c : ℂ, β c = if c = 0 then 0 else (c / ‖c‖) ^ k * (‖c‖ : ℂ) ^ α := by
  have h0 : β 0 = 0 := by
    by_contra h0_ne
    have hconst : ∀ c : ℂ, β c = 1 := fun c ↦ by
      have h0c : β 0 = β 0 * β c := by rw [← hmul, zero_mul]
      exact mul_left_cancel₀ h0_ne (by rw [← h0c, mul_one])
    exact one_ne_zero (hinj ((hconst 1).trans (hconst 0).symm))
  have hne_zero : ∀ {c : ℂ}, c ≠ 0 → β c ≠ 0 := by
    intro c hc hbc
    exact hc (hinj (hbc.trans h0.symm))
  have h1 : β 1 = 1 := by
    have h11 : β 1 = β 1 * β 1 := by rw [← hmul, one_mul]
    exact mul_left_cancel₀ (hne_zero one_ne_zero) (by rw [← h11, mul_one])
  -- Radial profile on `(0, ∞)`
  let f : ℝ → ℂ := fun t ↦ β (Real.exp t)
  have hf_cont : Continuous f := hcont.comp (continuous_ofReal.comp Real.continuous_exp)
  have hf0 : f 0 = 1 := by simp [f, h1]
  have hf_add : ∀ s t : ℝ, f (s + t) = f s * f t := by
    intro s t
    simp only [f, Real.exp_add, ofReal_mul, hmul]
  obtain ⟨α, hα, -⟩ := eq_exp_mul_of_continuous_add_mul hf_cont hf0 hf_add
  have hpos_real : ∀ r : ℝ, 0 < r → β (r : ℂ) = (r : ℂ) ^ α := by
    intro r hr
    have hlog := hα (Real.log r)
    dsimp [f] at hlog
    rw [Real.exp_log hr] at hlog
    rw [hlog, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le, mul_comm]
  have hα_re : 0 < α.re := by
    by_contra! hle
    have hcont0 : ContinuousAt β 0 := hcont.continuousAt
    have hev := hcont0.eventually (Metric.ball_mem_nhds (β 0) zero_lt_one)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let r : ℝ := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    have hr_le_one : r ≤ 1 := min_le_right _ _
    have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hnorm_lt : ‖β (r : ℂ)‖ < 1 := by
      simpa [h0, dist_eq_norm, Real.norm_of_nonneg hr_pos.le] using
        hball (show dist (r : ℂ) 0 < δ by simpa [dist_eq_norm, Real.norm_of_nonneg hr_pos.le]
          using hr_lt_δ)
    have hnorm_eq : ‖β (r : ℂ)‖ = r ^ α.re := by
      rw [hpos_real r hr_pos, norm_cpow_eq_rpow_re_of_pos hr_pos]
    have hge_one : 1 ≤ r ^ α.re := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_le_one hle
    linarith
  -- Angular profile on the unit circle
  let g : ℝ → ℂ := fun t ↦ β (exp ((t : ℂ) * I))
  have hg_cont : Continuous g :=
    hcont.comp (continuous_exp.comp (continuous_ofReal.mul continuous_const))
  have hg0 : g 0 = 1 := by simp [g, h1]
  have hg_add : ∀ s t : ℝ, g (s + t) = g s * g t := by
    intro s t
    dsimp [g]
    rw [ofReal_add, add_mul, exp_add, hmul]
  have hg_per : g (2 * Real.pi) = 1 := by
    simp [g, exp_two_pi_mul_I, h1]
  obtain ⟨k, hk, -⟩ :=
    exists_unique_int_mul_I_of_continuous_add_mul_two_pi hg_cont hg0 hg_add hg_per
  have hk_unit : k = 1 ∨ k = -1 := by
    by_cases hk0 : k = 0
    · exfalso
      have hneg1 : β (-1) = 1 := by
        have hgpi := hk Real.pi
        dsimp [g] at hgpi
        simpa [hk0, exp_pi_mul_I] using hgpi
      exact absurd (hinj (hneg1.trans h1.symm)) (by norm_num)
    · have ht := hk (2 * Real.pi / (k : ℝ))
      dsimp [g] at ht
      have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
      have hk_mul : (k : ℂ) * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * I = 2 * Real.pi * I := by
        push_cast; field_simp [hk_ne]
      rw [hk_mul, exp_two_pi_mul_I, ← h1] at ht
      have hexp_eq : exp (((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * I) = 1 := hinj ht
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_eq
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hinv : ((k : ℂ))⁻¹ = (n : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc ((k : ℂ))⁻¹ * (2 * (Real.pi : ℂ) * I)
            = ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := hn
      have hnk : (n * k : ℤ) = 1 := by
        have hnkC : ((n * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
          push_cast
          rw [← hinv, inv_mul_cancel₀ hk_ne]
        exact Int.cast_injective hnkC
      exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hnk).elim
        (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  refine ⟨α, k, hα_re, hk_unit, fun c ↦ ?_⟩
  split_ifs with hc
  · subst hc; exact h0
  · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hc_polar : c = exp ((c.arg : ℂ) * I) * (‖c‖ : ℂ) := by
      rw [mul_comm, norm_mul_exp_arg_mul_I]
    have hunit : c / (‖c‖ : ℂ) = exp ((c.arg : ℂ) * I) := by
      rw [div_eq_iff (ofReal_ne_zero.mpr hnorm_pos.ne'), mul_comm]
      exact (norm_mul_exp_arg_mul_I c).symm
    calc β c
        = β (exp ((c.arg : ℂ) * I)) * β (‖c‖ : ℂ) := by rw [← hmul, ← hc_polar]
      _ = g c.arg * β (‖c‖ : ℂ) := rfl
      _ = exp ((k : ℂ) * (c.arg : ℂ) * I) * (‖c‖ : ℂ) ^ α := by
          rw [hk c.arg, hpos_real ‖c‖ hnorm_pos]
      _ = (c / (‖c‖ : ℂ)) ^ k * (‖c‖ : ℂ) ^ α := by
          rw [hunit, ← exp_intCast_mul, mul_assoc]

/-- Every continuous multiplicative bijection `β : ℂ → ℂ` such that both `t ↦ β (t : ℂ)` and
`t ↦ β⁻¹ (t : ℂ)` are real-differentiable at `0` is either `id` or complex conjugation
`starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_continuous_mul_bijective_differentiableAt_zero {β : ℂ → ℂ}
    (hcont : Continuous β) (hbij : Function.Bijective β)
    (hmul : ∀ a b : ℂ, β (a * b) = β a * β b)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ β (t : ℂ)) 0)
    (hdiff_inv : DifferentiableAt ℝ (fun t : ℝ ↦ (Equiv.ofBijective β hbij).symm (t : ℂ)) 0) :
    β = id ∨ β = starRingEnd ℂ := by
  obtain ⟨α, k, hα_re, hk, hform⟩ :=
    eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective hcont hbij.injective hmul
  have hβ0 : β 0 = 0 := by simpa using hform 0
  have hnorm_formula : ∀ z : ℂ, ‖β z‖ = ‖z‖ ^ α.re := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [hβ0, Real.zero_rpow hα_re.ne']
    · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hunit_norm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hz_norm.le, div_self hz_norm.ne']
      rw [hform z, ite_eq_right hz, norm_mul, norm_zpow, hunit_norm,
        one_zpow, one_mul, norm_cpow_eq_rpow_re_of_pos hz_norm]
  let inv : ℂ → ℂ := (Equiv.ofBijective β hbij).symm
  have hinv0 : inv 0 = 0 := by
    apply hbij.injective
    dsimp [inv]
    rw [Equiv.ofBijective_apply_symm_apply β hbij 0, hβ0]
  have hpos_real : ∀ t : ℝ, 0 < t → β (t : ℂ) = (t : ℂ) ^ α := by
    intro t ht
    rw [hform (t : ℂ), ite_eq_right (ofReal_ne_zero.mpr ht.ne'),
      norm_real, Real.norm_of_nonneg ht.le, div_self (ofReal_ne_zero.mpr ht.ne'), one_zpow,
      one_mul]
  have hinv_norm : ∀ t : ℝ, 0 < t → ‖inv (t : ℂ)‖ = t ^ (α.re)⁻¹ := by
    intro t ht
    have hβ_inv : β (inv (t : ℂ)) = (t : ℂ) := Equiv.ofBijective_apply_symm_apply β hbij (t : ℂ)
    have hpow : ‖inv (t : ℂ)‖ ^ α.re = t := by
      rw [← hnorm_formula (inv (t : ℂ)), hβ_inv, norm_real, Real.norm_of_nonneg ht.le]
    calc ‖inv (t : ℂ)‖
        = (‖inv (t : ℂ)‖ ^ α.re) ^ (α.re)⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hα_re.ne').symm
      _ = t ^ (α.re)⁻¹ := by rw [hpow]
  have hre_ge : 1 ≤ α.re := by
    by_contra! hlt
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (β (t : ℂ) - β 0)) (𝓝[>] 0)
        (𝓝 (deriv (fun t : ℝ ↦ β (t : ℂ)) 0)) := by
      simpa using hdiff.hasDerivAt.tendsto_slope_zero_right
    have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (β (t : ℂ) - β 0)‖) (𝓝[>] 0)
        (𝓝 ‖deriv (fun t : ℝ ↦ β (t : ℂ)) 0‖) := hsl.norm
    have hev : (fun t : ℝ ↦ ‖t⁻¹ • (β (t : ℂ) - β 0)‖) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ (α.re - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hβ0, sub_zero, hpos_real t ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        norm_cpow_eq_rpow_re_of_pos ht, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
        ← sub_eq_neg_add]
    have htop : Tendsto (fun t : ℝ ↦ t ^ (α.re - 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hlt)
    exact not_tendsto_atTop_of_tendsto_nhds (hnorm_lim.congr' hev) htop
  have hre_le : α.re ≤ 1 := by
    have hinv_ge : 1 ≤ (α.re)⁻¹ := by
      by_contra! hlt
      have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (inv (t : ℂ) - inv 0)) (𝓝[>] 0)
          (𝓝 (deriv (fun t : ℝ ↦ inv (t : ℂ)) 0)) := by
        simpa using hdiff_inv.hasDerivAt.tendsto_slope_zero_right
      have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (inv (t : ℂ) - inv 0)‖) (𝓝[>] 0)
          (𝓝 ‖deriv (fun t : ℝ ↦ inv (t : ℂ)) 0‖) := hsl.norm
      have hev : (fun t : ℝ ↦ ‖t⁻¹ • (inv (t : ℂ) - inv 0)‖) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ t ^ ((α.re)⁻¹ - 1) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hinv0, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
          hinv_norm t ht, ← Real.rpow_neg_one t, ← Real.rpow_add ht, ← sub_eq_neg_add]
      have htop : Tendsto (fun t : ℝ ↦ t ^ ((α.re)⁻¹ - 1)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hlt)
      exact not_tendsto_atTop_of_tendsto_nhds (hnorm_lim.congr' hev) htop
    exact (one_le_inv₀ hα_re).mp hinv_ge
  have hre_one : α.re = 1 := le_antisymm hre_le hre_ge
  have him_zero : α.im = 0 := by
    by_contra him_ne
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (β (t : ℂ) - β 0)) (𝓝[>] 0)
        (𝓝 (deriv (fun t : ℝ ↦ β (t : ℂ)) 0)) := by
      simpa using hdiff.hasDerivAt.tendsto_slope_zero_right
    have him_abs : 0 < |α.im| := abs_pos.mpr him_ne
    have hlog_eq : ∀ t : ℝ, 0 < t →
        t⁻¹ • (β (t : ℂ) - β 0) = exp ((α.im * Real.log t : ℝ) * I) := by
      intro t ht
      rw [hβ0, sub_zero, hpos_real t ht, real_smul,
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le]
      have hα_split : α = 1 + (α.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre_one]
      conv_lhs => rw [hα_split]
      rw [mul_add, mul_one, exp_add, ← ofReal_exp, Real.exp_log ht, ofReal_inv,
        inv_mul_cancel_left₀ (ofReal_ne_zero.mpr ht.ne')]
      congr 1; push_cast; ring
    let tseq : ℕ → ℝ := fun n ↦ Real.exp (-((2 * Real.pi * (n + 1 : ℕ)) / |α.im|))
    let sseq : ℕ → ℝ := fun n ↦ Real.exp (-((2 * Real.pi * (n + 1 : ℕ) + Real.pi) / |α.im|))
    have htseq_tendsto : Tendsto tseq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun n ↦ Real.exp_pos _⟩
      refine tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const him_abs ?_)
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by positivity)
    have hsseq_tendsto : Tendsto sseq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun n ↦ Real.exp_pos _⟩
      refine tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const him_abs ?_)
      exact ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by positivity)).atTop_add tendsto_const_nhds
    have ht_val : ∀ n : ℕ, (tseq n)⁻¹ • (β (tseq n : ℂ) - β 0) = 1 := by
      intro n
      rw [hlog_eq (tseq n) (Real.exp_pos _)]
      dsimp [tseq]
      rw [Real.log_exp]
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have harg : α.im * (-((2 * Real.pi * (n + 1 : ℕ)) / |α.im|)) =
            ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [abs_of_neg hneg]; push_cast
          calc α.im * (-((2 * Real.pi * ((n : ℝ) + 1)) / (-α.im)))
              = (α.im / α.im) * (((n : ℝ) + 1) * (2 * Real.pi)) := by ring
            _ = ((n : ℝ) + 1) * (2 * Real.pi) := by rw [div_self hneg.ne, one_mul]
        rw [harg, ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat, mul_assoc]
        exact exp_int_mul_two_pi_mul_I (n + 1 : ℤ)
      · have harg : α.im * (-((2 * Real.pi * (n + 1 : ℕ)) / |α.im|)) =
            ((-(n + 1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [abs_of_pos hpos]; push_cast
          calc α.im * (-((2 * Real.pi * ((n : ℝ) + 1)) / α.im))
              = (α.im / α.im) * (-((n : ℝ) + 1) * (2 * Real.pi)) := by ring
            _ = -((n : ℝ) + 1) * (2 * Real.pi) := by rw [div_self hpos.ne', one_mul]
        rw [harg, ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat, mul_assoc]
        exact exp_int_mul_two_pi_mul_I (-(n + 1 : ℤ))
    have hs_val : ∀ n : ℕ, (sseq n)⁻¹ • (β (sseq n : ℂ) - β 0) = -1 := by
      intro n
      rw [hlog_eq (sseq n) (Real.exp_pos _)]
      dsimp [sseq]
      rw [Real.log_exp]
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have harg : α.im * (-((2 * Real.pi * (n + 1 : ℕ) + Real.pi) / |α.im|)) =
            ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
          rw [abs_of_neg hneg]; push_cast
          calc α.im * (-((2 * Real.pi * ((n : ℝ) + 1) + Real.pi) / (-α.im)))
              = (α.im / α.im) * (((n : ℝ) + 1) * (2 * Real.pi) + Real.pi) := by ring
            _ = ((n : ℝ) + 1) * (2 * Real.pi) + Real.pi := by rw [div_self hneg.ne, one_mul]
        rw [harg, ofReal_add, ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat, add_mul,
          mul_assoc, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_mul_I]
      · have harg : α.im * (-((2 * Real.pi * (n + 1 : ℕ) + Real.pi) / |α.im|)) =
            ((-(n + 1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) - Real.pi := by
          rw [abs_of_pos hpos]; push_cast
          calc α.im * (-((2 * Real.pi * ((n : ℝ) + 1) + Real.pi) / α.im))
              = (α.im / α.im) * (-((n : ℝ) + 1) * (2 * Real.pi) - Real.pi) := by ring
            _ = -((n : ℝ) + 1) * (2 * Real.pi) - Real.pi := by rw [div_self hpos.ne', one_mul]
        rw [harg, ofReal_sub, ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat, sub_mul,
          sub_eq_add_neg, mul_assoc, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_neg,
          exp_pi_mul_I, inv_neg, inv_one]
    have ht_lim : Tendsto (fun n : ℕ ↦ (tseq n)⁻¹ • (β (tseq n : ℂ) - β 0)) atTop (𝓝 1) := by
      simp [ht_val]
    have hs_lim : Tendsto (fun n : ℕ ↦ (sseq n)⁻¹ • (β (sseq n : ℂ) - β 0)) atTop (𝓝 (-1)) := by
      simp [hs_val]
    have hd1 : deriv (fun t : ℝ ↦ β (t : ℂ)) 0 = 1 :=
      tendsto_nhds_unique (hsl.comp htseq_tendsto) ht_lim
    have hdm1 : deriv (fun t : ℝ ↦ β (t : ℂ)) 0 = -1 :=
      tendsto_nhds_unique (hsl.comp hsseq_tendsto) hs_lim
    have h1m1 : (1 : ℂ) = -1 := hd1.symm.trans hdm1
    norm_num at h1m1
  have hα_one : α = 1 := by apply Complex.ext <;> simp [hre_one, him_zero]
  rcases hk with rfl | rfl
  · left
    ext c
    by_cases hc : c = 0
    · simp [hc, hβ0]
    · rw [hform c, ite_eq_right hc, zpow_one, hα_one, cpow_one,
        div_mul_cancel₀ _ (ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'), id_eq]
  · right
    ext c
    by_cases hc : c = 0
    · simp [hc, hβ0]
    · rw [hform c, ite_eq_right hc, zpow_neg_one, inv_div, hα_one, cpow_one]
      calc (‖c‖ : ℂ) / c * (‖c‖ : ℂ)
          = ((‖c‖ : ℂ) ^ 2) / c := by ring
        _ = (c * starRingEnd ℂ c) / c := by rw [mul_conj']
        _ = starRingEnd ℂ c := mul_div_cancel_left₀ _ hc

/-- Every continuous ring endomorphism `β : ℂ → ℂ` (satisfying `β 1 = 1`, additivity, and
multiplicativity) is either the identity `id` or complex conjugation `starRingEnd ℂ`. -/
theorem eq_id_or_conj_of_continuous_add_mul {β : ℂ → ℂ} (hcont : Continuous β) (h1 : β 1 = 1)
    (hadd : ∀ a b : ℂ, β (a + b) = β a + β b) (hmul : ∀ a b : ℂ, β (a * b) = β a * β b) :
    β = id ∨ β = starRingEnd ℂ := by
  let φ : ℂ →+* ℂ :=
    { toFun := β
      map_one' := h1
      map_mul' := hmul
      map_zero' := by
        have h00 := hadd 0 0
        rw [add_zero] at h00
        exact add_left_cancel (by rw [← h00, add_zero])
      map_add' := hadd }
  have hrat : ∀ q : ℚ, β (q : ℂ) = (q : ℂ) := fun q ↦ by
    change φ (q : ℂ) = (q : ℂ)
    exact map_ratCast φ q
  have hreal : ∀ t : ℝ, β (t : ℂ) = (t : ℂ) := by
    have heq : (fun t : ℝ ↦ β (t : ℂ)) = (fun t : ℝ ↦ (t : ℂ)) := by
      apply Rat.denseRange_cast.equalizer (hcont.comp continuous_ofReal) continuous_ofReal
      ext q
      simpa using hrat q
    exact congrFun heq
  have hI_sq : β I * β I = -1 := by
    calc β I * β I
        = β (I * I) := (hmul I I).symm
      _ = β ((-1 : ℝ) : ℂ) := by simp
      _ = ((-1 : ℝ) : ℂ) := hreal (-1)
      _ = -1 := by simp
  have hI : β I = I ∨ β I = -I := by
    have hfac : (β I - I) * (β I + I) = 0 := by
      calc (β I - I) * (β I + I)
          = β I * β I - I * I := by ring
        _ = -1 - (-1) := by rw [hI_sq, I_mul_I]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfac with hsub | hadd_eq
    · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hadd_eq)
  rcases hI with hI_pos | hI_neg
  · left
    ext z
    conv_lhs => rw [← re_add_im z]
    rw [hadd, hmul, hreal z.re, hreal z.im, hI_pos, re_add_im, id_eq]
  · right
    ext z
    conv_lhs => rw [← re_add_im z]
    rw [hadd, hmul, hreal z.re, hreal z.im, hI_neg]
    apply Complex.ext <;> simp

end Complex

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace Complex

/-- Sharpness witness for multiplicative bijections of `ℂ`:
`z ↦ if z = 0 then 0 else (z / ‖z‖) ^ (-1 : ℤ) * (‖z‖ : ℂ) ^ (2 : ℂ)`, which simplifies globally
to `‖z‖ * starRingEnd ℂ z`. -/
noncomputable def conjNormMulChar (z : ℂ) : ℂ :=
  if z = 0 then 0 else (z / ‖z‖) ^ (-1 : ℤ) * (‖z‖ : ℂ) ^ (2 : ℂ)

/-- Definitional unfolding of `Complex.conjNormMulChar`. -/
theorem conjNormMulChar_def (z : ℂ) :
    conjNormMulChar z = if z = 0 then 0 else (z / ‖z‖) ^ (-1 : ℤ) * (‖z‖ : ℂ) ^ (2 : ℂ) :=
  rfl

/-- Simplified polynomial-conjugate formula `conjNormMulChar z = ‖z‖ * starRingEnd ℂ z`. -/
@[simp, grind =]
theorem conjNormMulChar_apply_eq (z : ℂ) :
    conjNormMulChar z = (‖z‖ : ℂ) * starRingEnd ℂ z := by
  rw [conjNormMulChar_def]
  by_cases hz : z = 0
  · simp [hz]
  · rw [ite_eq_right hz, zpow_neg_one, inv_div, cpow_ofNat]
    calc (‖z‖ : ℂ) / z * (‖z‖ : ℂ) ^ 2
        = ((‖z‖ : ℂ) ^ 2 / z) * (‖z‖ : ℂ) := by ring
      _ = ((z * starRingEnd ℂ z) / z) * (‖z‖ : ℂ) := by rw [mul_conj']
      _ = starRingEnd ℂ z * (‖z‖ : ℂ) := by rw [mul_div_cancel_left₀ _ hz]
      _ = (‖z‖ : ℂ) * starRingEnd ℂ z := by ring

/-- `Complex.conjNormMulChar` is continuous on `ℂ`. -/
theorem continuous_conjNormMulChar : Continuous conjNormMulChar := by
  have heq : conjNormMulChar = fun z : ℂ ↦ (‖z‖ : ℂ) * starRingEnd ℂ z :=
    funext conjNormMulChar_apply_eq
  rw [heq]
  exact (continuous_ofReal.comp continuous_norm).mul continuous_conj

/-- `Complex.conjNormMulChar` is multiplicative on `ℂ`. -/
theorem conjNormMulChar_mul (a b : ℂ) :
    conjNormMulChar (a * b) = conjNormMulChar a * conjNormMulChar b := by
  simp only [conjNormMulChar_apply_eq, norm_mul, ofReal_mul, map_mul]
  ring

/-- `Complex.conjNormMulChar` is a bijection on `ℂ`. -/
theorem bijective_conjNormMulChar : Function.Bijective conjNormMulChar := by
  let inv : ℂ → ℂ := fun w ↦ ((Real.sqrt ‖w‖)⁻¹ : ℂ) * starRingEnd ℂ w
  have hleft : Function.LeftInverse inv conjNormMulChar := by
    intro z
    by_cases hz : z = 0
    · simp [inv, hz]
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hnorm : ‖conjNormMulChar z‖ = ‖z‖ ^ 2 := by
        rw [conjNormMulChar_apply_eq, norm_mul, norm_real, Real.norm_of_nonneg (norm_nonneg z),
          norm_conj, sq]
      have hsqrt : Real.sqrt ‖conjNormMulChar z‖ = ‖z‖ := by
        rw [hnorm, Real.sqrt_sq (norm_nonneg z)]
      dsimp [inv]
      rw [hsqrt, conjNormMulChar_apply_eq, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hconj_real : starRingEnd ℂ (‖z‖ : ℂ) = (‖z‖ : ℂ) := conj_ofReal _
      rw [hconj_real, ← mul_assoc, ← ofReal_inv, ← ofReal_mul, inv_mul_cancel₀ hzpos.ne',
        ofReal_one, one_mul]
  have hright : Function.RightInverse inv conjNormMulChar := by
    intro w
    by_cases hw : w = 0
    · simp [inv, hw]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hwpos
      have hnorm_inv : ‖inv w‖ = Real.sqrt ‖w‖ := by
        dsimp [inv]
        rw [norm_mul, ← ofReal_inv, norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_conj]
        calc (Real.sqrt ‖w‖)⁻¹ * ‖w‖
            = (Real.sqrt ‖w‖)⁻¹ * (Real.sqrt ‖w‖ * Real.sqrt ‖w‖) := by
              rw [Real.mul_self_sqrt (norm_nonneg w)]
          _ = Real.sqrt ‖w‖ := inv_mul_cancel_left₀ hsqrt_pos.ne' _
      rw [conjNormMulChar_apply_eq, hnorm_inv]
      dsimp [inv]
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← ofReal_inv, conj_ofReal,
        ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hsqrt_pos.ne', ofReal_one, one_mul]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Along `ℝ`, `Complex.conjNormMulChar` has derivative `0` at `0`. -/
theorem hasDerivAt_conjNormMulChar_ofReal_zero :
    HasDerivAt (fun t : ℝ ↦ conjNormMulChar (t : ℂ)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev : (fun t : ℝ ↦
      t⁻¹ • (conjNormMulChar ((0 + t : ℝ) : ℂ) - conjNormMulChar ((0 : ℝ) : ℂ))) =ᶠ[𝓝[≠] 0]
      fun t : ℝ ↦ ((|t| : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, conjNormMulChar_apply_eq, conjNormMulChar_apply_eq, ofReal_zero, norm_zero,
      ofReal_zero, zero_mul, sub_zero, norm_real, Real.norm_eq_abs, conj_ofReal, real_smul,
      ← ofReal_mul, ← ofReal_mul, show t⁻¹ * (|t| * t) = (t⁻¹ * t) * |t| by ring,
      inv_mul_cancel₀ ht, one_mul]
  refine Tendsto.congr' hev.symm ?_
  have hlim : Tendsto (fun t : ℝ ↦ ((|t| : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((|0| : ℝ) : ℂ)) :=
    (continuous_ofReal.comp continuous_abs).continuousAt.tendsto
  rw [abs_zero, ofReal_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Along `ℝ`, `Complex.conjNormMulChar` is differentiable at `0`. -/
theorem differentiableAt_conjNormMulChar_ofReal_zero :
    DifferentiableAt ℝ (fun t : ℝ ↦ conjNormMulChar (t : ℂ)) 0 :=
  hasDerivAt_conjNormMulChar_ofReal_zero.differentiableAt

/-- Along `ℝ`, the inverse of `Complex.conjNormMulChar` fails differentiability at `0`. -/
theorem not_differentiableAt_conjNormMulChar_symm_ofReal_zero :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ (Equiv.ofBijective conjNormMulChar bijective_conjNormMulChar).symm (t : ℂ))
      0 := by
  intro hdiff
  let e := Equiv.ofBijective conjNormMulChar bijective_conjNormMulChar
  let inv : ℂ → ℂ := e.symm
  have hinv0 : inv 0 = 0 := by
    apply bijective_conjNormMulChar.injective
    have heq : conjNormMulChar (inv 0) = 0 := e.apply_symm_apply 0
    rw [heq, conjNormMulChar_apply_eq, norm_zero, ofReal_zero, zero_mul]
  have hinv_pos : ∀ t : ℝ, 0 < t → inv (t : ℂ) = (Real.sqrt t : ℂ) := by
    intro t ht
    apply bijective_conjNormMulChar.injective
    have heq : conjNormMulChar (inv (t : ℂ)) = (t : ℂ) := e.apply_symm_apply (t : ℂ)
    rw [heq, conjNormMulChar_apply_eq, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt ht.le]
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (inv (t : ℂ) - inv 0)) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ ↦ inv (t : ℂ)) 0)) := by
    simpa using hdiff.hasDerivAt.tendsto_slope_zero_right
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (inv (t : ℂ) - inv 0)‖) (𝓝[>] 0)
      (𝓝 ‖deriv (fun t : ℝ ↦ inv (t : ℂ)) 0‖) := hsl.norm
  have hev : (fun t : ℝ ↦ ‖t⁻¹ • (inv (t : ℂ) - inv 0)‖) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hinv0, sub_zero, hinv_pos t ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1; norm_num
  have htop : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds (hnorm_lim.congr' hev) htop

/-- Sharpness witness for
`Complex.eq_id_or_conj_of_continuous_mul_bijective_differentiableAt_zero`:
there exists a continuous multiplicative bijection `β : ℂ → ℂ` differentiable along `ℝ` at `0`
whose inverse fails differentiability along `ℝ` at `0` (so `β ≠ id ∧ β ≠ starRingEnd ℂ`). -/
theorem exists_continuous_mul_bij_diff_symm_not_diff :
    ∃ β : ℂ → ℂ, Continuous β ∧ (∀ a b : ℂ, β (a * b) = β a * β b) ∧
      ∃ hbij : Function.Bijective β,
        DifferentiableAt ℝ (fun t : ℝ ↦ β (t : ℂ)) 0 ∧
        ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (Equiv.ofBijective β hbij).symm (t : ℂ)) 0 ∧
        β ≠ id ∧ β ≠ starRingEnd ℂ := by
  refine ⟨conjNormMulChar, continuous_conjNormMulChar, conjNormMulChar_mul,
    bijective_conjNormMulChar, differentiableAt_conjNormMulChar_ofReal_zero,
    not_differentiableAt_conjNormMulChar_symm_ofReal_zero, ?_, ?_⟩
  · intro h
    have h2 := congrFun h ((2 : ℝ) : ℂ)
    rw [conjNormMulChar_apply_eq, id_eq, norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), conj_ofReal] at h2
    norm_num at h2
  · intro h
    have h2 := congrFun h ((2 : ℝ) : ℂ)
    rw [conjNormMulChar_apply_eq, norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), conj_ofReal] at h2
    norm_num at h2

/-- Sharpness witness for boundedness in one-parameter multiplicative scalar groups:
`t ↦ Complex.exp (t : ℂ)` is continuous, maps `0` to `1`, and satisfies `f (s + t) = f s * f t`,
yet is unbounded (`∄ C, ∀ t, ‖f t‖ ≤ C`). -/
theorem exists_continuous_add_mul_unbounded :
    ∃ f : ℝ → ℂ, Continuous f ∧ f 0 = 1 ∧ (∀ s t : ℝ, f (s + t) = f s * f t) ∧
      ¬ ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C := by
  refine ⟨fun t ↦ exp (t : ℂ), continuous_exp.comp continuous_ofReal, by simp,
    fun s t ↦ by dsimp only; rw [ofReal_add, exp_add], ?_⟩
  rintro ⟨C, hC⟩
  have hle := hC (max C 0)
  rw [norm_exp_ofReal] at hle
  linarith [Real.add_one_le_exp (max C 0), le_max_left C 0]

/-- Sharpness witness for injectivity in
`Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective`:
`z ↦ if z = 0 then 0 else (‖z‖ : ℂ) ^ (2 : ℂ)` is continuous and multiplicative with `0 < α.re`,
yet fails injectivity. -/
theorem exists_continuous_mul_not_injective_nonneg_re :
    ∃ β : ℂ → ℂ, Continuous β ∧ (∀ a b : ℂ, β (a * b) = β a * β b) ∧ ¬ Function.Injective β := by
  let β : ℂ → ℂ := fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)
  refine ⟨β, continuous_ofReal.comp (continuous_norm.pow 2), fun a b ↦ ?_, fun hinj ↦ ?_⟩
  · dsimp [β]; rw [norm_mul, mul_pow, ofReal_mul]
  · have h := hinj (show β (-1) = β 1 by simp [β])
    norm_num at h

end Complex

namespace Real

/-- Sharpness witness for `AddMonoidHom.continuous_of_bddOn_ball`: a Hamel additive homomorphism
`u : ℝ →+ ℝ` is unbounded on every open ball around every point of `ℝ` and fails continuity. -/
theorem exists_addMonoidHom_not_bddOn_ball :
    ∃ u : ℝ →+ ℝ, (∀ x₀ : ℝ, ∀ r > 0, ∀ C : ℝ, ∃ x ∈ Metric.ball x₀ r, C < ‖u x‖) ∧
      ¬ Continuous u := by
  obtain ⟨u, _, _, _, hnotcont, _⟩ := exists_addMonoidHom_dense_graph_and_not_aemeasurable
  refine ⟨u, ?_, fun hc ↦ hnotcont 0 hc.continuousAt⟩
  intro x₀ r hr C
  by_contra! hle
  exact hnotcont 0 (u.continuous_of_bddOn_ball
    (u.bddOn_ball_zero_of_bddOn_ball ⟨x₀, r, hr, C, hle⟩)).continuousAt

end Real
