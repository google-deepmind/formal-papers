module

public import PaperLib.AlgebraicGeometry.ThetaFunction.Analytic
public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Genus-$g$ Riemann Theta Series and Koizumi–Riemann Duplication Identities

This module develops the general genus-$g$ classical Riemann theta series on the full Siegel upper
half-space `Matrix.IsSiegelUpperHalf` and proves the unconditional Koizumi–Riemann duplication
identities for half-integer theta characteristics:

1. **Half-Integer Characteristic Representatives**:
   We define `halfIntBit : ZMod 2 → ℂ` and `halfIntRep g` sending mod-$2$ binary vectors into
   $\{0, 1/2\}^g \subset \mathbb{C}^g$, prove injectivity and the carry law `halfIntRep_add_eq`,
   and identify $\exp(\pm 4\pi i\, {}^t\beta b)$ with the Walsh character `walshSign ℂ g`.
2. **Genus-$g$ Riemann Theta Series on the Siegel Upper Half-Space**:
   For any $\Omega \in \mathfrak{H}_g$ (`Matrix.IsSiegelUpperHalf Ω`), we establish a uniform
   positive quadratic lower bound on $\mathrm{Im}(\Omega)$ via compactness of the unit sphere,
   deduce absolute convergence of the genus-$g$ Riemann theta series
   $\theta(z, \Omega) = \sum_{n \in \mathbb{Z}^g} \exp(\pi i\, {}^t n \Omega n +
   2\pi i\, {}^t n z)$ for every $z \in \mathbb{C}^g$, prove the fundamental lattice
   quasi-periodicity law `isFundamentalTheta_riemannTheta`, and expand `thetaChar` as a shifted
   lattice sum `thetaChar_riemannTheta_eq_tsum`.
3. **Unconditional Koizumi–Riemann Duplication Identities**:
   Using absolute convergence and an explicit lattice bijection
   $(\mathbb{Z}/2\mathbb{Z})^g \times \mathbb{Z}^g \times \mathbb{Z}^g \simeq
   \mathbb{Z}^g \times \mathbb{Z}^g$, we prove the forward Koizumi–Riemann duplication formula
   `riemannTheta_schroedinger_to` and, via Walsh–Hadamard inversion, the inverse duplication
   formula `riemannTheta_to_schroedinger` for every $\Omega \in \mathfrak{H}_g$ and
   $z \in \mathbb{C}^g$.
4. **Diagonal Basepoint Factorization & Non-Vacuity**:
   At the basepoint $\Omega = i I_g$, we factor `riemannTheta g (i • 1)` into a product of $g$
   one-dimensional Gaussian theta series (`riemannTheta_I_smul_one_eq_prod`) and deduce
   non-vanishing at $z = 0$.

## Main declarations

- `AlgebraicGeometry.halfIntBit`, `AlgebraicGeometry.halfIntRep`,
  `AlgebraicGeometry.halfIntRep_injective`, `AlgebraicGeometry.halfIntRep_add_eq`,
  `AlgebraicGeometry.exp_four_pi_I_complexDot_halfIntRep`,
  `AlgebraicGeometry.exp_neg_four_pi_I_complexDot_halfIntRep`.
- `AlgebraicGeometry.riemannThetaTerm`, `AlgebraicGeometry.riemannTheta`,
  `AlgebraicGeometry.exists_pos_im_quadOmega_lower_bound`,
  `AlgebraicGeometry.summable_norm_riemannThetaTerm`, `AlgebraicGeometry.summable_riemannThetaTerm`,
  `AlgebraicGeometry.isSiegelUpperHalf_two_smul`,
  `AlgebraicGeometry.isFundamentalTheta_riemannTheta`,
  `AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum`.
- `AlgebraicGeometry.riemannTheta_schroedinger_to`,
  `AlgebraicGeometry.riemannTheta_to_schroedinger`.
- `AlgebraicGeometry.riemannTheta_I_smul_one_eq_prod`,
  `AlgebraicGeometry.riemannTheta_I_smul_one_zero_ne_zero`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators Matrix

/-! ### Half-Integer Characteristic Representatives -/

section HalfIntCharacteristics

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Half-integer representative `(x.val : ℂ) / 2 ∈ {0, 1/2}` of a bit `x : ZMod 2`. -/
noncomputable def halfIntBit (x : ZMod 2) : ℂ :=
  (x.val : ℂ) / 2

/-- Unfolding identity for `halfIntBit`. -/
theorem halfIntBit_def (x : ZMod 2) : halfIntBit x = (x.val : ℂ) / 2 := (rfl)

@[simp, grind =]
lemma halfIntBit_zero : halfIntBit 0 = 0 := by
  simp [halfIntBit_def]

@[simp, grind =]
lemma halfIntBit_one : halfIntBit 1 = 1 / 2 := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [halfIntBit_def, h1]

/-- The half-integer embedding `halfIntBit : ZMod 2 → ℂ` is injective. -/
theorem halfIntBit_injective : Function.Injective halfIntBit := by
  intro x y hxy
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rcases zmod2_eq_zero_or_one y with rfl | rfl
  · rfl
  · simp only [halfIntBit_zero, halfIntBit_one] at hxy; norm_num at hxy
  · simp only [halfIntBit_one, halfIntBit_zero] at hxy; norm_num at hxy
  · rfl

/-- Half-integer characteristic representative `a ↦ (i ↦ ((a i).val : ℂ) / 2)` from
`Fin g → ZMod 2` into `Fin g → ℂ`. -/
noncomputable def halfIntRep (g : ℕ) (a : Fin g → ZMod 2) : Fin g → ℂ :=
  fun i ↦ ((a i).val : ℂ) / 2

/-- Unfolding identity for `halfIntRep`. -/
theorem halfIntRep_def (g : ℕ) (a : Fin g → ZMod 2) :
    halfIntRep g a = fun i ↦ ((a i).val : ℂ) / 2 := (rfl)

@[simp, grind =]
lemma halfIntRep_apply (g : ℕ) (a : Fin g → ZMod 2) (i : Fin g) :
    halfIntRep g a i = ((a i).val : ℂ) / 2 := (rfl)

@[simp, grind =]
lemma halfIntRep_zero (g : ℕ) : halfIntRep g 0 = 0 := by
  ext i
  simp [halfIntRep_apply]

/-- The half-integer characteristic embedding `halfIntRep g` is injective. -/
theorem halfIntRep_injective (g : ℕ) : Function.Injective (halfIntRep g) := by
  intro a b hab
  ext i
  exact halfIntBit_injective (congrFun hab i)

/-- Explicit integer carry relation for addition of half-integer characteristic representatives:
`halfIntRep g (a + b)` differs from `halfIntRep g a + halfIntRep g b` by the binary carry vector
`i ↦ (a i).val * (b i).val ∈ {0, 1}`. -/
theorem halfIntRep_add_eq (g : ℕ) (a b : Fin g → ZMod 2) :
    halfIntRep g (a + b) + (fun i ↦ ((((a i).val : ℤ) * ((b i).val : ℤ) : ℤ) : ℂ)) =
      halfIntRep g a + halfIntRep g b := by
  ext i
  simp only [Pi.add_apply, halfIntRep_apply]
  rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (b i) with hb | hb <;> rw [ha, hb]
  · norm_num
  · have h1 : (1 : ZMod 2).val = 1 := rfl; simp [h1]
  · have h1 : (1 : ZMod 2).val = 1 := rfl; simp [h1]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    simp only [h2, h1, ZMod.val_zero, Nat.cast_zero, zero_div, Nat.cast_one, mul_one,
      Int.cast_one, zero_add]
    ring

/-- The complex exponential `exp(4π i (halfIntRep g β · halfIntRep g b))` equals the Walsh sign
`walshSign ℂ g β b`. -/
theorem exp_four_pi_I_complexDot_halfIntRep (g : ℕ) (β b : Fin g → ZMod 2) :
    Complex.exp (4 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g b)) =
      walshSign ℂ g β b := by
  simp only [complexDot_apply, walshSign_apply, zmod2Sign_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [halfIntRep_apply]
  rcases zmod2_eq_zero_or_one (β i) with hβ | hβ <;>
    rcases zmod2_eq_zero_or_one (b i) with hb | hb <;> rw [hβ, hb]
  · simp
  · simp
  · simp
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    have harg : 4 * (Real.pi : ℂ) * Complex.I * (((1 : ℂ) / 2) * ((1 : ℂ) / 2)) =
        (Real.pi : ℂ) * Complex.I := by ring
    simp only [h1, Nat.cast_one, harg, Complex.exp_pi_mul_I, mul_one, zmod2Sign_one]

/-- The complex exponential `exp(-4π i (halfIntRep g β · halfIntRep g a))` equals the Walsh sign
`walshSign ℂ g β a`. -/
theorem exp_neg_four_pi_I_complexDot_halfIntRep (g : ℕ) (β a : Fin g → ZMod 2) :
    Complex.exp (-4 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g a)) =
      walshSign ℂ g β a := by
  have hneg :
      -4 * (Real.pi : ℂ) * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g a) =
        -(4 * (Real.pi : ℂ) * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g a)) := by
    ring
  rw [hneg, Complex.exp_neg, exp_four_pi_I_complexDot_halfIntRep]
  exact inv_eq_of_mul_eq_one_right (walshSign_mul_self g β a)

end HalfIntCharacteristics

/-! ### Genus-$g$ Riemann Theta Series on the Siegel Upper Half-Space -/

section RiemannThetaSeries

private lemma exp_two_pi_I_complexDot_int_local (g : ℕ) (m n : Fin g → ℤ) :
    Complex.exp
        (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
      1 := by
  have hcast :
      complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) =
        ((∑ i : Fin g, m i * n i : ℤ) : ℂ) := by
    simp [complexDot_apply]
  rw [hcast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Single lattice term `exp(π i {}^t n Ω n + 2π i {}^t n z)` of the genus-$g$ Riemann theta
series. -/
noncomputable def riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  Complex.exp
    (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ)) +
      2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z)

/-- Unfolding identity for `riemannThetaTerm`. -/
theorem riemannThetaTerm_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    riemannThetaTerm g Ω z n =
      Complex.exp
        (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ)) +
          2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z) := (rfl)

@[simp, grind =]
lemma riemannThetaTerm_apply (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    riemannThetaTerm g Ω z n =
      Complex.exp
        (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ)) +
          2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ)) z) := (rfl)

/-- The classical genus-$g$ Riemann theta series
`θ(z, Ω) = ∑' n : Fin g → ℤ, exp(π i {}^t n Ω n + 2π i {}^t n z)`. -/
noncomputable def riemannTheta (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, riemannThetaTerm g Ω z n

/-- Unfolding identity for `riemannTheta`. -/
theorem riemannTheta_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    riemannTheta g Ω z = ∑' n : Fin g → ℤ, riemannThetaTerm g Ω z n := (rfl)

/-- Scaling by `(2 : ℂ)` preserves membership in the Siegel upper half-space. -/
theorem isSiegelUpperHalf_two_smul (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) :
    Matrix.IsSiegelUpperHalf ((2 : ℂ) • Ω) := by
  have h2 : ((2 : ℂ) • Ω) = (2 : ℝ) • Ω := by ext i j; simp
  rw [h2]
  exact hΩ.smul (a := 2) zero_lt_two

private lemma continuous_sum_fin {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniform positive coercivity of the real quadratic form attached to `Im(Ω)` for every period
matrix `Ω` in the Siegel upper half-space. -/
theorem exists_pos_im_quadOmega_lower_bound (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) :
    ∃ c > 0, ∀ x : Fin g → ℝ,
      c * ∑ i : Fin g, (x i) ^ 2 ≤ dotProduct x ((Ω.map Complex.im).mulVec x) := by
  by_cases hg : g = 0
  · subst hg
    exact ⟨1, zero_lt_one, fun x ↦ by simp [dotProduct]⟩
  · have hgpos : 0 < g := Nat.pos_of_ne_zero hg
    let Y : Matrix (Fin g) (Fin g) ℝ := Ω.map Complex.im
    let q : (Fin g → ℝ) → ℝ := fun x ↦ dotProduct x (Y.mulVec x)
    let sqNorm : (Fin g → ℝ) → ℝ := fun x ↦ ∑ i : Fin g, (x i) ^ 2
    let S : Set (Fin g → ℝ) := {x | sqNorm x = 1}
    have hsqCont : Continuous sqNorm :=
      continuous_sum_fin Finset.univ (fun i (x : Fin g → ℝ) ↦ (x i) ^ 2)
        fun i _ ↦ (continuous_apply i).pow 2
    have hqCont : Continuous q := by
      have hq_eq : q = fun x ↦ ∑ i : Fin g, x i * ∑ j : Fin g, Y i j * x j := by
        ext x; simp [q, dotProduct, Matrix.mulVec]
      rw [hq_eq]
      refine continuous_sum_fin Finset.univ _ fun i _ ↦ (continuous_apply i).mul ?_
      exact continuous_sum_fin Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    have hS_bounded : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin g → ℝ)]
      refine ⟨1, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : (x i) ^ 2 ≤ sqNorm x :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have hx1 : sqNorm x = 1 := hx
      have hsq1 : (x i) ^ 2 ≤ 1 := hx1 ▸ hle
      have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
      simpa [Real.norm_eq_abs] using habs
    have hS_compact : IsCompact S :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_eq hsqCont continuous_const) hS_bounded
    have hS_nonempty : S.Nonempty :=
      ⟨Pi.single ⟨0, hgpos⟩ (1 : ℝ), by simp [S, sqNorm, Pi.single_apply]⟩
    obtain ⟨x₀, hx₀S, hx₀Min⟩ := hS_compact.exists_isMinOn hS_nonempty hqCont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have h1 : sqNorm x₀ = 1 := hx₀S
      simp [h0, sqNorm] at h1
    refine ⟨q x₀, hΩ.dotProduct_im_mulVec_pos hx₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [dotProduct]
    · have hsq_pos : 0 < sqNorm x := by
        have hex : ∃ i : Fin g, x i ≠ 0 := by
          by_contra h; push Not at h; exact hx (funext h)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      set r : ℝ := Real.sqrt (sqNorm x)
      have hr_sq : r ^ 2 = sqNorm x := Real.sq_sqrt (le_of_lt hsq_pos)
      let u : Fin g → ℝ := r⁻¹ • x
      have huS : u ∈ S := by
        change sqNorm u = 1
        have hcalc : sqNorm u = (r ^ 2)⁻¹ * sqNorm x := by
          simp only [sqNorm, u, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum]
        rw [hcalc, hr_sq, inv_mul_cancel₀ (ne_of_gt hsq_pos)]
      have hmin : q x₀ ≤ q u := hx₀Min huS
      have hqu : q u = (r ^ 2)⁻¹ * q x := by
        simp only [q, u, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hqu, hr_sq] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hsq_pos)
      have hrhs : (sqNorm x)⁻¹ * q x * sqNorm x = q x := by
        rw [mul_comm (sqNorm x)⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hsq_pos), mul_one]
      rw [hrhs] at hmul
      exact hmul

private lemma norm_riemannThetaTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    ‖riemannThetaTerm g Ω z n‖ =
      Real.exp
        (-Real.pi *
            dotProduct (fun i ↦ (n i : ℝ)) ((Ω.map Complex.im).mulVec (fun i ↦ (n i : ℝ))) -
          2 * Real.pi * ∑ i : Fin g, (n i : ℝ) * (z i).im) := by
  rw [riemannThetaTerm_apply, Complex.norm_exp, Complex.add_re]
  congr 1
  have him_quad :
      (quadOmega g Ω (fun i ↦ (n i : ℂ))).im =
        dotProduct (fun i ↦ (n i : ℝ))
          ((Ω.map Complex.im).mulVec (fun i ↦ (n i : ℝ))) := by
    simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni : ((n i : ℂ) : ℂ) = (((n i : ℝ) : ℂ)) := by norm_cast
    rw [hni, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnj : ((n j : ℂ) : ℂ) = (((n j : ℝ) : ℂ)) := by norm_cast
    rw [hnj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have him_dot :
      (complexDot g (fun i ↦ (n i : ℂ)) z).im = ∑ i : Fin g, (n i : ℝ) * (z i).im := by
    simp only [complexDot_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni : ((n i : ℂ) : ℂ) = (((n i : ℝ) : ℂ)) := by norm_cast
    rw [hni, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [Complex.mul_re, Complex.mul_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, him_quad, him_dot]
  ring

private lemma summable_exp_neg_quad_add_lin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2 + b * (k : ℝ))) := by
  let M : ℝ := |b| + a / 2
  let C : ℝ := Real.exp (M ^ 2 / (4 * a))
  have hr : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun k : ℕ ↦ Real.exp (-(a / 2) * (k : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr).congr fun k ↦ by
      rw [← Real.exp_natCast_mul]; ring_nf
  have hgeom : Summable (fun k : ℤ ↦ Real.exp (-(a / 2) * |(k : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) (hgeom.mul_left C)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : b * (k : ℝ) ≤ |b| * |(k : ℝ)| := by
    simpa [abs_mul] using le_abs_self (b * (k : ℝ))
  have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs (k : ℝ)).symm
  have hcomplete : 0 ≤ a * (|(k : ℝ)| - M / (2 * a)) ^ 2 := by positivity
  have hexpand :
      a * (|(k : ℝ)| - M / (2 * a)) ^ 2 =
        a * |(k : ℝ)| ^ 2 - M * |(k : ℝ)| + M ^ 2 / (4 * a) := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp
    ring
  have hMmul : M * |(k : ℝ)| = |b| * |(k : ℝ)| + (a / 2) * |(k : ℝ)| := by
    change (|b| + a / 2) * |(k : ℝ)| = _; ring
  rw [hsq]
  linarith [hlin, hcomplete, hexpand, hMmul]

private lemma summable_prod_pi_fin :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ),
      (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
      Summable (fun n : Fin g → ℤ ↦ ∏ i : Fin g, f i (n i))
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hnn, hf => by
      have htail : Summable (fun m : Fin g → ℤ ↦ ∏ i : Fin g, f i.succ (m i)) :=
        summable_prod_pi_fin g (fun i ↦ f i.succ) (fun i ↦ hnn i.succ) (fun i ↦ hf i.succ)
      have hprod :
          Summable (fun p : ℤ × (Fin g → ℤ) ↦ f 0 p.1 * ∏ i : Fin g, f i.succ (p.2 i)) :=
        (hf 0).mul_of_nonneg htail (hnn 0)
          (fun m ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (m i))
      let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      rw [← Equiv.summable_iff e]
      refine hprod.congr fun p ↦ ?_
      change f 0 p.1 * ∏ i : Fin g, f i.succ (p.2 i) = ∏ i : Fin (g + 1), f i (e p i)
      rw [Fin.prod_univ_succ]
      simp [e]

private lemma tsum_prod_pi_fin :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℂ),
      (∀ i, Summable (fun k : ℤ ↦ ‖f i k‖)) →
      (∑' n : Fin g → ℤ, ∏ i : Fin g, f i (n i)) = ∏ i : Fin g, ∑' k : ℤ, f i k
  | 0, _, _ => by simp [tsum_fintype]
  | g + 1, f, hf => by
      have hnorm_tail : Summable (fun m : Fin g → ℤ ↦ ‖∏ i : Fin g, f i.succ (m i)‖) :=
        (summable_prod_pi_fin g (fun i k ↦ ‖f i.succ k‖)
          (fun _ _ ↦ norm_nonneg _) (fun i ↦ hf i.succ)).congr fun m ↦
          (norm_prod Finset.univ fun i ↦ f i.succ (m i)).symm
      let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      rw [← e.tsum_eq]
      have hcongr :
          (∑' p : ℤ × (Fin g → ℤ), ∏ i : Fin (g + 1), f i (e p i)) =
            ∑' p : ℤ × (Fin g → ℤ), f 0 p.1 * ∏ i : Fin g, f i.succ (p.2 i) := by
        congr 1; ext p
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hf 0) hnorm_tail,
        tsum_prod_pi_fin g (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- Absolute convergence of the genus-$g$ Riemann theta series for every period matrix `Ω` in the
Siegel upper half-space and every `z : Fin g → ℂ`. -/
theorem summable_norm_riemannThetaTerm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (z : Fin g → ℂ) :
    Summable (fun n : Fin g → ℤ ↦ ‖riemannThetaTerm g Ω z n‖) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_im_quadOmega_lower_bound g hΩ
  let f : Fin g → ℤ → ℝ := fun i k ↦
    Real.exp (-(Real.pi * c) * (k : ℝ) ^ 2 + (-2 * Real.pi * (z i).im) * (k : ℝ))
  have hprod : Summable (fun n : Fin g → ℤ ↦ ∏ i : Fin g, f i (n i)) :=
    summable_prod_pi_fin g f (fun _ _ ↦ Real.exp_nonneg _)
      (fun i ↦ summable_exp_neg_quad_add_lin (mul_pos Real.pi_pos hc) (-2 * Real.pi * (z i).im))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hprod
  rw [norm_riemannThetaTerm]
  have hexp_prod :
      ∏ i : Fin g, f i (n i) =
        Real.exp
          (∑ i : Fin g,
            (-(Real.pi * c) * (n i : ℝ) ^ 2 + (-2 * Real.pi * (z i).im) * (n i : ℝ))) :=
    (Real.exp_sum Finset.univ _).symm
  rw [hexp_prod]
  refine Real.exp_le_exp.mpr ?_
  have hq := hbound (fun i ↦ (n i : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum_eq :
      ∑ i : Fin g, (-(Real.pi * c) * (n i : ℝ) ^ 2 + (-2 * Real.pi * (z i).im) * (n i : ℝ)) =
        -Real.pi * (c * ∑ i : Fin g, (n i : ℝ) ^ 2) -
          2 * Real.pi * ∑ i : Fin g, (n i : ℝ) * (z i).im := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 :
        ∑ i : Fin g, (-2 * Real.pi * (z i).im) * (n i : ℝ) =
          -(2 * Real.pi * ∑ i : Fin g, (n i : ℝ) * (z i).im) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    ring
  rw [hsum_eq]
  nlinarith

/-- Summability of the genus-$g$ Riemann theta series for every period matrix `Ω` in the Siegel
upper half-space and every `z : Fin g → ℂ`. -/
theorem summable_riemannThetaTerm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (z : Fin g → ℂ) :
    Summable (riemannThetaTerm g Ω z) :=
  (summable_norm_riemannThetaTerm g hΩ z).of_norm

/-- The genus-$g$ Riemann theta series satisfies the fundamental lattice quasi-periodicity law
`IsFundamentalTheta g Ω` for every period matrix `Ω` in the Siegel upper half-space. -/
theorem isFundamentalTheta_riemannTheta (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) :
    IsFundamentalTheta g Ω (riemannTheta g Ω) := by
  rw [isFundamentalTheta_iff]
  intro z m n
  rw [riemannTheta_def, riemannTheta_def,
    ← (Equiv.addRight m).tsum_eq (riemannThetaTerm g Ω z), ← tsum_mul_left]
  congr 1; ext k
  set kc : Fin g → ℂ := fun i ↦ (k i : ℂ)
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nc : Fin g → ℂ := fun i ↦ (n i : ℂ)
  have hkm : (fun i ↦ ((k + m) i : ℂ)) = kc + mc := by ext i; simp [kc, mc]
  change riemannThetaTerm g Ω (z + latticePoint g Ω mc nc) k =
    Complex.exp (-↑Real.pi * Complex.I * quadOmega g Ω mc -
      2 * ↑Real.pi * Complex.I * complexDot g mc z) * riemannThetaTerm g Ω z (k + m)
  simp only [riemannThetaTerm_apply, hkm, ← Complex.exp_add]
  have hdot1 :
      complexDot g kc (z + latticePoint g Ω mc nc) =
        complexDot g kc z + bilinOmega g Ω kc mc + complexDot g kc nc := by
    have hr : z + latticePoint g Ω mc nc = z + Ω.mulVec mc + nc := by
      ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
    rw [hr, complexDot_add_right, complexDot_add_right, bilinOmega_apply]
  have hexp_split :
      ↑Real.pi * Complex.I * quadOmega g Ω kc +
        2 * ↑Real.pi * Complex.I * complexDot g kc (z + latticePoint g Ω mc nc) =
      ((-↑Real.pi * Complex.I * quadOmega g Ω mc -
        2 * ↑Real.pi * Complex.I * complexDot g mc z) +
        (↑Real.pi * Complex.I * quadOmega g Ω (kc + mc) +
          2 * ↑Real.pi * Complex.I * complexDot g (kc + mc) z)) +
        2 * ↑Real.pi * Complex.I * complexDot g kc nc := by
    rw [hdot1, quadOmega_add g hΩ.isSymm kc mc, complexDot_add_left]; ring
  rw [hexp_split, Complex.exp_add, exp_two_pi_I_complexDot_int_local g k n, mul_one]

private noncomputable def thetaCharTerm (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a b z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  Complex.exp
    (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ) + a i) +
      2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ) + a i) (z + b))

private lemma thetaCharTerm_eq_mul_riemannThetaTerm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Ω.IsSymm) (a b z : Fin g → ℂ) (n : Fin g → ℤ) :
    thetaCharTerm g Ω a b z n =
      Complex.exp
        (↑Real.pi * Complex.I * quadOmega g Ω a +
          2 * ↑Real.pi * Complex.I * complexDot g a (z + b)) *
        riemannThetaTerm g Ω (z + latticePoint g Ω a b) n := by
  simp only [thetaCharTerm, riemannThetaTerm_apply, ← Complex.exp_add]
  congr 1
  set nc : Fin g → ℂ := fun i ↦ (n i : ℂ)
  have hna : (fun i ↦ (n i : ℂ) + a i) = nc + a := rfl
  have hdot :
      complexDot g nc (z + latticePoint g Ω a b) =
        complexDot g nc (z + b) + bilinOmega g Ω nc a := by
    have hr : z + latticePoint g Ω a b = (z + b) + Ω.mulVec a := by
      ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
    rw [hr, complexDot_add_right, bilinOmega_apply]
  rw [hna, quadOmega_add g hΩ nc a, complexDot_add_left, hdot]
  ring

private lemma summable_norm_thetaCharTerm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b z : Fin g → ℂ) :
    Summable (fun n : Fin g → ℤ ↦ ‖thetaCharTerm g Ω a b z n‖) := by
  have h := (summable_norm_riemannThetaTerm g hΩ (z + latticePoint g Ω a b)).mul_left
    ‖Complex.exp
      (↑Real.pi * Complex.I * quadOmega g Ω a +
        2 * ↑Real.pi * Complex.I * complexDot g a (z + b))‖
  exact h.congr fun n ↦ by
    rw [thetaCharTerm_eq_mul_riemannThetaTerm g hΩ.isSymm a b z n, norm_mul]

/-- Series expansion of the genus-$g$ Riemann theta function with characteristic `[a; b]`:
`θ[a; b](z, Ω) = ∑' n, exp(π i {}^t(n + a) Ω (n + a) + 2π i {}^t(n + a)(z + b))`. -/
theorem thetaChar_riemannTheta_eq_tsum (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b z : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) a b z =
      ∑' n : Fin g → ℤ,
        Complex.exp
          (↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (n i : ℂ) + a i) +
            2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (n i : ℂ) + a i) (z + b)) := by
  rw [thetaChar_apply, riemannTheta_def, ← tsum_mul_left]
  congr 1; ext n
  exact (thetaCharTerm_eq_mul_riemannThetaTerm g hΩ.isSymm a b z n).symm

end RiemannThetaSeries

/-! ### Unconditional Koizumi–Riemann Duplication Theorems -/

section KoizumiDuplication

private lemma zmod2_add_self_local (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private def koizumiCoordEquiv (x : ZMod 2) : ZMod 2 × ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2.1 + p.2.2 + (p.1.val : ℤ), p.2.1 - p.2.2 - (x.val : ℤ))
  invFun q :=
    let y : ZMod 2 := ((q.1 + q.2 : ℤ) : ZMod 2) + x
    (y, (q.1 + q.2 - (y.val : ℤ) + (x.val : ℤ)) / 2,
      (q.1 - q.2 - (y.val : ℤ) - (x.val : ℤ)) / 2)
  left_inv p := by
    rcases p with ⟨y, m₁, m₂⟩
    have hy :
        (((m₁ + m₂ + (y.val : ℤ)) + (m₁ - m₂ - (x.val : ℤ)) : ℤ) : ZMod 2) + x = y := by
      have hsum :
          (m₁ + m₂ + (y.val : ℤ)) + (m₁ - m₂ - (x.val : ℤ)) =
            2 * m₁ + (y.val : ℤ) - (x.val : ℤ) := by ring
      rw [hsum]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
    refine Prod.ext hy (Prod.ext ?_ ?_) <;> (dsimp only; rw [hy]; omega)
  right_inv q := by
    rcases q with ⟨n₁, n₂⟩
    set y : ZMod 2 := ((n₁ + n₂ : ℤ) : ZMod 2) + x with hy_def
    have hd1 : (2 : ℤ) ∣ (n₁ + n₂ - (y.val : ℤ) + (x.val : ℤ)) := by
      change ((2 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hy_def, Int.cast_add]; ring
    have hd2 : (2 : ℤ) ∣ (n₁ - n₂ - (y.val : ℤ) - (x.val : ℤ)) := by
      change ((2 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hy_def, Int.cast_add]
      have h2n : (n₂ : ZMod 2) + (n₂ : ZMod 2) = 0 := zmod2_add_self_local _
      have hx2 : x + x = 0 := zmod2_add_self_local x
      calc
        (n₁ : ZMod 2) - (n₂ : ZMod 2) - ((n₁ : ZMod 2) + (n₂ : ZMod 2) + x) - x
          = -((n₂ : ZMod 2) + (n₂ : ZMod 2)) - (x + x) := by ring
        _ = 0 := by rw [h2n, hx2]; ring
    rcases hd1 with ⟨k₁, hk₁⟩; rcases hd2 with ⟨k₂, hk₂⟩
    refine Prod.ext ?_ ?_ <;> (dsimp only; rw [← hy_def]; omega)

private def koizumiLatticeEquiv (g : ℕ) (a : Fin g → ZMod 2) :
    (Fin g → ZMod 2) × ((Fin g → ℤ) × (Fin g → ℤ)) ≃
      (Fin g → ℤ) × (Fin g → ℤ) where
  toFun r :=
    (fun i ↦ (koizumiCoordEquiv (a i) (r.1 i, r.2.1 i, r.2.2 i)).1,
     fun i ↦ (koizumiCoordEquiv (a i) (r.1 i, r.2.1 i, r.2.2 i)).2)
  invFun p :=
    (fun i ↦ ((koizumiCoordEquiv (a i)).symm (p.1 i, p.2 i)).1,
     (fun i ↦ ((koizumiCoordEquiv (a i)).symm (p.1 i, p.2 i)).2.1,
      fun i ↦ ((koizumiCoordEquiv (a i)).symm (p.1 i, p.2 i)).2.2))
  left_inv r := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · exact congrArg Prod.fst ((koizumiCoordEquiv (a i)).left_inv (r.1 i, r.2.1 i, r.2.2 i))
    · exact congrArg (fun t ↦ t.2.1)
        ((koizumiCoordEquiv (a i)).left_inv (r.1 i, r.2.1 i, r.2.2 i))
    · exact congrArg (fun t ↦ t.2.2)
        ((koizumiCoordEquiv (a i)).left_inv (r.1 i, r.2.1 i, r.2.2 i))
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · exact congrArg Prod.fst ((koizumiCoordEquiv (a i)).right_inv (p.1 i, p.2 i))
    · exact congrArg Prod.snd ((koizumiCoordEquiv (a i)).right_inv (p.1 i, p.2 i))

private lemma quadOmega_parallelogram (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    (u v : Fin g → ℂ) :
    quadOmega g Ω (u + v) + quadOmega g Ω (u - v) =
      quadOmega g ((2 : ℂ) • Ω) u + quadOmega g ((2 : ℂ) • Ω) v := by
  rw [sub_eq_add_neg u v, quadOmega_add g hΩ u v, quadOmega_add g hΩ u (-v)]
  have hbil : bilinOmega g Ω u (-v) = -bilinOmega g Ω u v := by
    simp only [bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
  have hquad_neg : quadOmega g Ω (-v) = quadOmega g Ω v := by
    simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg,
      Pi.neg_apply, neg_mul_neg]
  have h2 : ∀ w : Fin g → ℂ,
      quadOmega g ((2 : ℂ) • Ω) w = 2 * quadOmega g Ω w := fun w ↦ by
    simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hbil, hquad_neg, h2 u, h2 v]
  ring

private lemma thetaChar_halfIntRep_add_eq (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b c : Fin g → ZMod 2) (z : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a + halfIntRep g b) (halfIntRep g c) z =
      thetaChar g Ω (riemannTheta g Ω) (halfIntRep g (a + b)) (halfIntRep g c) z := by
  have hcarry :
      halfIntRep g a + halfIntRep g b =
        halfIntRep g (a + b) + (fun i ↦ ((((a i).val : ℤ) * ((b i).val : ℤ) : ℤ) : ℂ)) :=
    (halfIntRep_add_eq g a b).symm
  have hc : halfIntRep g c = halfIntRep g c + fun i ↦ (((0 : Fin g → ℤ) i : ℤ) : ℂ) := by
    ext i; simp
  rw [hcarry]
  conv_lhs => rw [hc]
  rw [thetaChar_add_int_char g hΩ.isSymm (isFundamentalTheta_riemannTheta g hΩ)]
  simp

private lemma koizumi_duplication_term_eq (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Ω.IsSymm) (a b β : Fin g → ZMod 2) (z : Fin g → ℂ) (m₁ m₂ : Fin g → ℤ) :
    thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z
        ((koizumiLatticeEquiv g a (β, (m₁, m₂))).1) *
      thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z
        ((koizumiLatticeEquiv g a (β, (m₁, m₂))).2) =
      walshSign ℂ g β b *
        (thetaCharTerm g ((2 : ℂ) • Ω) (halfIntRep g β) 0 ((2 : ℂ) • z) m₁ *
         thetaCharTerm g ((2 : ℂ) • Ω) (halfIntRep g β + halfIntRep g a) 0 0 m₂) := by
  let u : Fin g → ℂ := fun i ↦ (m₁ i : ℂ) + halfIntRep g β i
  let v : Fin g → ℂ := fun i ↦ (m₂ i : ℂ) + (halfIntRep g β + halfIntRep g a) i
  have huv_add : u + v =
      fun i ↦ ((koizumiLatticeEquiv g a (β, (m₁, m₂))).1 i : ℂ) + halfIntRep g a i := by
    ext i
    simp only [u, v, koizumiLatticeEquiv, koizumiCoordEquiv, Equiv.coe_fn_mk, Pi.add_apply,
      halfIntRep_apply]
    push_cast; ring
  have huv_sub : u - v =
      fun i ↦ ((koizumiLatticeEquiv g a (β, (m₁, m₂))).2 i : ℂ) + halfIntRep g a i := by
    ext i
    simp only [u, v, koizumiLatticeEquiv, koizumiCoordEquiv, Equiv.coe_fn_mk, Pi.sub_apply,
      Pi.add_apply, halfIntRep_apply]
    push_cast; ring
  have hm1b :
      Complex.exp
          (4 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m₁ i : ℂ)) (halfIntRep g b)) =
        1 := by
    have harg :
        4 * (Real.pi : ℂ) * Complex.I * complexDot g (fun i ↦ (m₁ i : ℂ)) (halfIntRep g b) =
          2 * (Real.pi : ℂ) * Complex.I *
            complexDot g (fun i ↦ (m₁ i : ℂ)) (fun i ↦ (((b i).val : ℤ) : ℂ)) := by
      simp only [complexDot_apply, halfIntRep_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [harg]
    exact exp_two_pi_I_complexDot_int_local g m₁ (fun i ↦ ((b i).val : ℤ))
  have hdot_uv :
      complexDot g (u + v) (z + halfIntRep g b) + complexDot g (u - v) (z + halfIntRep g b) =
        complexDot g u ((2 : ℂ) • z) +
          2 * complexDot g (fun i ↦ (m₁ i : ℂ)) (halfIntRep g b) +
          2 * complexDot g (halfIntRep g β) (halfIntRep g b) := by
    have hsum_uv : (u + v) + (u - v) = (2 : ℂ) • u := by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← complexDot_add_left, hsum_uv]
    simp only [complexDot_apply, u, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only [thetaCharTerm]
  rw [← huv_add, ← huv_sub, ← Complex.exp_add, ← exp_four_pi_I_complexDot_halfIntRep,
    ← Complex.exp_add, ← Complex.exp_add]
  have hq := quadOmega_parallelogram g hΩ u v
  have hsplit :
      (↑Real.pi * Complex.I * quadOmega g Ω (u + v) +
        2 * ↑Real.pi * Complex.I * complexDot g (u + v) (z + halfIntRep g b)) +
      (↑Real.pi * Complex.I * quadOmega g Ω (u - v) +
        2 * ↑Real.pi * Complex.I * complexDot g (u - v) (z + halfIntRep g b)) =
      (4 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g b) +
        ((↑Real.pi * Complex.I * quadOmega g ((2 : ℂ) • Ω) u +
          2 * ↑Real.pi * Complex.I * complexDot g u ((2 : ℂ) • z + 0)) +
        (↑Real.pi * Complex.I * quadOmega g ((2 : ℂ) • Ω) v +
          2 * ↑Real.pi * Complex.I * complexDot g v (0 + 0)))) +
        4 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m₁ i : ℂ)) (halfIntRep g b) := by
    simp only [add_zero, complexDot_zero_right, mul_zero]
    calc
      (↑Real.pi * Complex.I * quadOmega g Ω (u + v) +
          2 * ↑Real.pi * Complex.I * complexDot g (u + v) (z + halfIntRep g b)) +
        (↑Real.pi * Complex.I * quadOmega g Ω (u - v) +
          2 * ↑Real.pi * Complex.I * complexDot g (u - v) (z + halfIntRep g b))
        = ↑Real.pi * Complex.I * (quadOmega g Ω (u + v) + quadOmega g Ω (u - v)) +
            2 * ↑Real.pi * Complex.I *
              (complexDot g (u + v) (z + halfIntRep g b) +
                complexDot g (u - v) (z + halfIntRep g b)) := by ring
      _ = ↑Real.pi * Complex.I *
            (quadOmega g ((2 : ℂ) • Ω) u + quadOmega g ((2 : ℂ) • Ω) v) +
            2 * ↑Real.pi * Complex.I *
              (complexDot g u ((2 : ℂ) • z) +
                2 * complexDot g (fun i ↦ (m₁ i : ℂ)) (halfIntRep g b) +
                2 * complexDot g (halfIntRep g β) (halfIntRep g b)) := by rw [hq, hdot_uv]
      _ = _ := by ring
  rw [hsplit, Complex.exp_add, hm1b, mul_one]

/-- Forward Koizumi–Riemann duplication identity for the genus-$g$ Riemann theta series:
for every period matrix `Ω` in the Siegel upper half-space, every `a b : Fin g → ZMod 2`, and
every `z : Fin g → ℂ`,
`θ[a/2; b/2](z, Ω)^2 = ∑ β, (-1)^{β · b} θ[β/2; 0](2z, 2Ω) θ[(β + a)/2; 0](0, 2Ω)`. -/
theorem riemannTheta_schroedinger_to (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b : Fin g → ZMod 2) (z : Fin g → ℂ) :
    (thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z) ^ 2 =
      ∑ β : Fin g → ZMod 2,
        walshSign ℂ g β b *
          (thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
              (halfIntRep g β) 0 ((2 : ℂ) • z) *
           thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
              (halfIntRep g (β + a)) 0 0) := by
  have h2Ω : Matrix.IsSiegelUpperHalf ((2 : ℂ) • Ω) := isSiegelUpperHalf_two_smul g hΩ
  have hsum_ab : Summable (fun n : Fin g → ℤ ↦
      ‖thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z n‖) :=
    summable_norm_thetaCharTerm g hΩ (halfIntRep g a) (halfIntRep g b) z
  let F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun p ↦
    thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z p.1 *
      thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z p.2
  let e := koizumiLatticeEquiv g a
  have hFe_sum : Summable (fun r ↦ F (e r)) :=
    (Equiv.summable_iff e).mpr (summable_mul_of_summable_norm hsum_ab hsum_ab)
  have hFe_fiber : ∀ β : Fin g → ZMod 2,
      Summable (fun q : (Fin g → ℤ) × (Fin g → ℤ) ↦ F (e (β, q))) :=
    fun β ↦ hFe_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  calc
    (thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z) ^ 2
      = thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z *
          thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z := sq _
    _ = (∑' n₁ : Fin g → ℤ, thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z n₁) *
          (∑' n₂ : Fin g → ℤ,
            thetaCharTerm g Ω (halfIntRep g a) (halfIntRep g b) z n₂) := by
            rw [thetaChar_riemannTheta_eq_tsum g hΩ]; rfl
    _ = ∑' p : (Fin g → ℤ) × (Fin g → ℤ), F p :=
          tsum_mul_tsum_of_summable_norm hsum_ab hsum_ab
    _ = ∑' r : (Fin g → ZMod 2) × ((Fin g → ℤ) × (Fin g → ℤ)), F (e r) :=
          (e.tsum_eq F).symm
    _ = ∑' β : Fin g → ZMod 2, ∑' q : (Fin g → ℤ) × (Fin g → ℤ), F (e (β, q)) :=
          hFe_sum.tsum_prod' hFe_fiber
    _ = ∑ β : Fin g → ZMod 2, ∑' q : (Fin g → ℤ) × (Fin g → ℤ), F (e (β, q)) :=
          tsum_fintype _
    _ = ∑ β : Fin g → ZMod 2,
          walshSign ℂ g β b *
            (thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
                (halfIntRep g β) 0 ((2 : ℂ) • z) *
             thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
                (halfIntRep g (β + a)) 0 0) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hcongr :
              (∑' q : (Fin g → ℤ) × (Fin g → ℤ), F (e (β, q))) =
                ∑' q : (Fin g → ℤ) × (Fin g → ℤ),
                  walshSign ℂ g β b *
                    (thetaCharTerm g ((2 : ℂ) • Ω) (halfIntRep g β) 0 ((2 : ℂ) • z) q.1 *
                     thetaCharTerm g ((2 : ℂ) • Ω)
                       (halfIntRep g β + halfIntRep g a) 0 0 q.2) := by
            congr 1; ext ⟨m₁, m₂⟩
            exact koizumi_duplication_term_eq g hΩ.isSymm a b β z m₁ m₂
          rw [hcongr, tsum_mul_left]
          congr 1
          rw [← tsum_mul_tsum_of_summable_norm
            (summable_norm_thetaCharTerm g h2Ω (halfIntRep g β) 0 ((2 : ℂ) • z))
            (summable_norm_thetaCharTerm g h2Ω (halfIntRep g β + halfIntRep g a) 0 0)]
          simp only [thetaCharTerm]
          rw [← thetaChar_riemannTheta_eq_tsum g h2Ω (halfIntRep g β) 0 ((2 : ℂ) • z),
            ← thetaChar_riemannTheta_eq_tsum g h2Ω (halfIntRep g β + halfIntRep g a) 0 0]
          have hshift := thetaChar_halfIntRep_add_eq g h2Ω β a 0 0
          rw [halfIntRep_zero] at hshift
          rw [hshift]

/-- Inverse Koizumi–Riemann duplication identity for the genus-$g$ Riemann theta series:
for every period matrix `Ω` in the Siegel upper half-space, every `a b : Fin g → ZMod 2`, and
every `z : Fin g → ℂ`,
`2^g θ[a/2; 0](2z, 2Ω) θ[b/2; 0](0, 2Ω) =
  ∑ β, exp(-4π i (β/2 · a/2)) θ[(a + b)/2; β/2](z, Ω) θ[(a - b)/2; β/2](z, Ω)`. -/
theorem riemannTheta_to_schroedinger (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b : Fin g → ZMod 2) (z : Fin g → ℂ) :
    (2 : ℂ) ^ g *
      (thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (halfIntRep g a) 0 ((2 : ℂ) • z) *
       thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω)) (halfIntRep g b) 0 0) =
      ∑ β : Fin g → ZMod 2,
        Complex.exp
            (-4 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g β) (halfIntRep g a)) *
          (thetaChar g Ω (riemannTheta g Ω)
              (halfIntRep g a + halfIntRep g b) (halfIntRep g β) z *
           thetaChar g Ω (riemannTheta g Ω)
              (halfIntRep g a - halfIntRep g b) (halfIntRep g β) z) := by
  have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr two_ne_zero
  have hinv :=
    (koizumi_schroedinger_to_iff_to_schroedinger (R := ℂ) g h2
      (fun c ↦
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω)) (halfIntRep g c) 0 0)
      (fun c ↦
        thetaChar g ((2 : ℂ) • Ω) (riemannTheta g ((2 : ℂ) • Ω))
          (halfIntRep g c) 0 ((2 : ℂ) • z))
      (fun c d ↦
        (thetaChar g Ω (riemannTheta g Ω) (halfIntRep g c) (halfIntRep g d) z) ^ 2)).mp
      (fun c d ↦ riemannTheta_schroedinger_to g hΩ c d z) a b
  rw [hinv]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [exp_neg_four_pi_I_complexDot_halfIntRep g β a]
  congr 1
  have hadd := thetaChar_halfIntRep_add_eq g hΩ a b β z
  have hsub :
      thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a - halfIntRep g b) (halfIntRep g β) z =
        thetaChar g Ω (riemannTheta g Ω)
          (halfIntRep g a + halfIntRep g b) (halfIntRep g β) z := by
    have hb_eq : halfIntRep g b = fun i ↦ ((((b i).val : ℤ) : ℂ) / 2) := by
      ext i; simp [halfIntRep_apply]
    rw [hb_eq]
    exact thetaChar_sub_half_int_eq_add g hΩ.isSymm (isFundamentalTheta_riemannTheta g hΩ)
      (halfIntRep g a) (halfIntRep g β) (fun i ↦ ((b i).val : ℤ)) z
  rw [hsub, hadd, sq]

end KoizumiDuplication

/-! ### Diagonal Basepoint Factorization and Non-Vacuity Witness -/

section ModelWitness

/-- At the diagonal basepoint `Ω = i • 1`, the genus-$g$ Riemann theta series factors into a
product of `g` one-dimensional Gaussian theta series. -/
theorem riemannTheta_I_smul_one_eq_prod (g : ℕ) (z : Fin g → ℂ) :
    riemannTheta g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) z =
      ∏ i : Fin g,
        ∑' k : ℤ,
          Complex.exp
            (↑Real.pi * Complex.I * Complex.I * (k : ℂ) ^ 2 +
              2 * ↑Real.pi * Complex.I * (k : ℂ) * z i) := by
  let f : Fin g → ℤ → ℂ := fun i k ↦
    Complex.exp
      (↑Real.pi * Complex.I * Complex.I * (k : ℂ) ^ 2 +
        2 * ↑Real.pi * Complex.I * (k : ℂ) * z i)
  have hterm : ∀ n : Fin g → ℤ,
      riemannThetaTerm g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) z n =
        ∏ i : Fin g, f i (n i) := by
    intro n
    have hquad :
        quadOmega g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun i ↦ (n i : ℂ)) =
          ∑ i : Fin g, Complex.I * (n i : ℂ) ^ 2 := by
      simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [riemannThetaTerm_apply, hquad, complexDot_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    congr 1
    ring
  have hsum_1d : ∀ i : Fin g, Summable (fun k : ℤ ↦ ‖f i k‖) := by
    intro i
    have hinj : Function.Injective (fun k : ℤ ↦ (fun _ : Fin 1 ↦ k)) :=
      fun _ _ h ↦ congrFun h 0
    have h1 := (summable_norm_riemannThetaTerm 1 (isSiegelUpperHalf_I_smul_one 1)
      (fun _ ↦ z i)).comp_injective hinj
    refine h1.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, f]
    congr 1
    simp only [riemannThetaTerm_apply, quadOmega_apply, bilinOmega_apply, complexDot_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    congr 1
    ring
  rw [riemannTheta_def]
  have hcongr :
      (∑' n : Fin g → ℤ,
          riemannThetaTerm g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) z n) =
        ∑' n : Fin g → ℤ, ∏ i : Fin g, f i (n i) := by
    congr 1; ext n; exact hterm n
  rw [hcongr, tsum_prod_pi_fin g f hsum_1d]

/-- Non-vacuity witness: the genus-$g$ Riemann theta series does not vanish at
`(z, Ω) = (0, i • 1)`. -/
theorem riemannTheta_I_smul_one_zero_ne_zero (g : ℕ) :
    riemannTheta g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 ≠ 0 := by
  let termR : (Fin g → ℤ) → ℝ := fun n ↦ Real.exp (-Real.pi * ∑ i : Fin g, (n i : ℝ) ^ 2)
  have hreal : ∀ n : Fin g → ℤ,
      riemannThetaTerm g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 n = (termR n : ℂ) := by
    intro n
    have hquad :
        quadOmega g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun i ↦ (n i : ℂ)) =
          ∑ i : Fin g, Complex.I * (n i : ℂ) ^ 2 := by
      simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [riemannThetaTerm_apply, hquad, complexDot_zero_right, mul_zero, add_zero,
      Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, Complex.I * (n i : ℂ) ^ 2
        = ∑ i : Fin g, (Real.pi : ℂ) * (Complex.I * Complex.I) * (n i : ℂ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin g, (Real.pi : ℂ) * (-1) * (n i : ℂ) ^ 2 := by simp only [hI]
      _ = ((-Real.pi * ∑ i : Fin g, (n i : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : Summable termR := by
    have h1 := (summable_riemannThetaTerm g (isSiegelUpperHalf_I_smul_one g) 0).congr hreal
    exact (Complex.reCLM.summable h1).congr fun n ↦ by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have htsum :
      riemannTheta g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 =
        ((∑' n : Fin g → ℤ, termR n : ℝ) : ℂ) := by
    rw [riemannTheta_def]
    calc
      ∑' n : Fin g → ℤ,
          riemannThetaTerm g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 n
        = ∑' n : Fin g → ℤ, (termR n : ℂ) := by congr 1; ext n; exact hreal n
      _ = ((∑' n : Fin g → ℤ, termR n : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
  rw [htsum]
  have hpos : (0 : ℝ) < ∑' n : Fin g → ℤ, termR n := by
    have hle := hsum.le_tsum (0 : Fin g → ℤ) (fun _ _ ↦ Real.exp_nonneg _)
    have h0 : (0 : ℝ) < termR 0 := Real.exp_pos _
    linarith
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

end ModelWitness

end AlgebraicGeometry
