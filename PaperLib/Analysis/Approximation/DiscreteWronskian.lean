module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.Analysis.ODE.Disconjugacy.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

/-!
# Discrete Wronskians, Chebyshev Systems, Gauge-Diffeomorphism Laws, and Simple-Zero Realization

Discrete Wronskian matrices and determinants, Chebyshev (T-) and Complete Chebyshev (CT-) systems
on arbitrary sets `S : Set ℝ`, Karlin–Studden (1966) equivalences with nonvanishing discrete and
smooth Wronskians and analytic zero-order sums, gauge-weight and diffeomorphism covariance,
upper-triangular column updates, Kauffman's (1988) constant-adjoining theorem, constant-sign
invariance on intervals, simple-zero and open-ball perturbation realization avoiding finite linear
constraints, and monomial, exponential, and sharpness witnesses.

## Main declarations

* Discrete Wronskians & T/CT-systems: `Real.discreteWronskianMatrix`, `Real.discreteWronskian`,
  `Real.IsTSystemOn`, `Real.IsCTSystemOn`, `Real.HasNonvanishingDiscreteWronskiansOn`.
* Karlin–Studden (1966): `Real.isTSystemOn_iff_discreteWronskian_ne_zero`,
  `Real.isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn`,
  `Real.HasNonvanishingWronskiansOn.isCTSystemOn`,
  `Real.HasNonvanishingWronskiansOn.hasNonvanishingDiscreteWronskiansOn`,
  `Real.hasNonvanishingWronskiansOn_iff_analyticOrderAt_sum`,
  `Real.hasNonvanishingWronskiansOn_iff_analyticZeroOrderSum`.
* Covariance & Kauffman (1988): `Real.smoothWronskian_mul_weight`, `Real.smoothWronskian_comp`,
  `Real.smoothWronskian_update_add_mul`, `Real.hasNonvanishingWronskiansOn_cons_one_iff`,
  `Real.isECTSystemOn_cons_one_iff`, `Real.discreteWronskian_constant_sign_of_continuous`.
* Simple-zero realization & witnesses: `Real.exists_simple_zeros_ball_of_isTSystemOn`,
  `Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn`,
  `Real.exists_card_simple_zeros_of_hasNonvanishingWronskiansOn`,
  `Real.exists_simple_zeros_avoiding_linear_of_hasNonvanishingWronskiansOn`,
  `Real.exists_simple_zeros_all_coeff_ne_zero_of_hasNonvanishingWronskiansOn`,
  `Real.isECTSystemOn_monomial`, `Real.isCTSystemOn_monomial`, `Real.isCTSystemOn_exp`,
  `Real.isTSystemOn_nonECTWitnessTuple_Ioo`, `Real.not_isCTSystemOn_nonECTWitnessTuple_Ioo`,
  `Real.not_isTSystemOn_one_cos_Ioo`.

## References

* Haihua Liang, Jianfeng Huang, *Bifurcation of limit cycles in a class of piecewise smooth
  generalized Abel equations with two asymmetric zones*, arXiv:2603.25149 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace Real

/-! ### 1. Discrete Wronskian Matrix, Determinant, T-Systems, and CT-Systems -/

section DiscreteWronskianDefs

/-- The `n × n` discrete Wronskian (collocation) matrix `(u j (t i))_{0 ≤ i, j < n}`. -/
def discreteWronskianMatrix {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun (i j : Fin n) ↦ u j (t i)

theorem discreteWronskianMatrix_def {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    discreteWronskianMatrix u t = Matrix.of fun (i j : Fin n) ↦ u j (t i) := by rfl

@[simp, grind =] theorem discreteWronskianMatrix_apply {n : ℕ} (u : Fin n → ℝ → ℝ)
    (t : Fin n → ℝ) (i j : Fin n) : discreteWronskianMatrix u t i j = u j (t i) := by rfl

/-- The discrete Wronskian determinant `det (discreteWronskianMatrix u t)`. -/
noncomputable def discreteWronskian {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) : ℝ :=
  Matrix.det (discreteWronskianMatrix u t)

theorem discreteWronskian_def {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    discreteWronskian u t = Matrix.det (discreteWronskianMatrix u t) := by rfl

@[grind =] theorem discreteWronskian_apply {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    discreteWronskian u t = Matrix.det (Matrix.of fun (i j : Fin n) ↦ u j (t i)) := by rfl

@[simp, grind =] theorem discreteWronskian_zero (u : Fin 0 → ℝ → ℝ) (t : Fin 0 → ℝ) :
    discreteWronskian u t = 1 := by rw [discreteWronskian_def, Matrix.det_fin_zero]

@[simp, grind =] theorem discreteWronskian_one (u : Fin 1 → ℝ → ℝ) (t : Fin 1 → ℝ) :
    discreteWronskian u t = u 0 (t 0) := by rw [discreteWronskian_def, Matrix.det_fin_one]; simp

/-- Explicit `2 × 2` discrete Wronskian determinant formula. -/
theorem discreteWronskian_two (f g : ℝ → ℝ) (t : Fin 2 → ℝ) :
    discreteWronskian ![f, g] t = f (t 0) * g (t 1) - g (t 0) * f (t 1) := by
  rw [discreteWronskian_def, Matrix.det_fin_two]; simp

/-- Permuting the functions `u` by `σ` multiplies `discreteWronskian u t` by `sign σ`. -/
theorem discreteWronskian_comp_perm {n : ℕ} (u : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) : discreteWronskian (u ∘ σ) t = Equiv.Perm.sign σ * discreteWronskian u t :=
  Matrix.det_permute' σ (discreteWronskianMatrix u t)

/-- Permuting the evaluation nodes `t` by `σ` multiplies `discreteWronskian u t` by `sign σ`. -/
theorem discreteWronskian_nodes_comp_perm {n : ℕ} (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    discreteWronskian u (t ∘ σ) = Equiv.Perm.sign σ * discreteWronskian u t := by
  rw [discreteWronskian_def, discreteWronskian_def,
    ← Matrix.det_transpose (discreteWronskianMatrix u (t ∘ σ)),
    show (discreteWronskianMatrix u (t ∘ σ))ᵀ = (discreteWronskianMatrix u t)ᵀ.submatrix id σ by
      ext i j; rfl,
    Matrix.det_permute', Matrix.det_transpose]

/-- Scaling each component `u j` by `c j` multiplies `discreteWronskian u t` by `∏ j, c j`. -/
theorem discreteWronskian_mul_const {n : ℕ} (c : Fin n → ℝ) (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    discreteWronskian (fun j x ↦ c j * u j x) t = (∏ j : Fin n, c j) * discreteWronskian u t := by
  rw [discreteWronskian_def, discreteWronskian_def,
    show discreteWronskianMatrix (fun j x ↦ c j * u j x) t =
      Matrix.of fun i j ↦ c j * discreteWronskianMatrix u t i j by ext i j; simp,
    Matrix.det_mul_row]

/-- Multiplying every component `u j` by a weight `w` multiplies `discreteWronskian u t` by
`∏ i, w (t i)`. -/
theorem discreteWronskian_mul_weight {n : ℕ} (w : ℝ → ℝ) (u : Fin n → ℝ → ℝ) (t : Fin n → ℝ) :
    discreteWronskian (fun j x ↦ w x * u j x) t =
      (∏ i : Fin n, w (t i)) * discreteWronskian u t := by
  rw [discreteWronskian_def, discreteWronskian_def,
    show discreteWronskianMatrix (fun j x ↦ w x * u j x) t =
      Matrix.of fun i j ↦ w (t i) * discreteWronskianMatrix u t i j by ext i j; simp,
    Matrix.det_mul_column]

/-- A tuple `u : Fin n → ℝ → ℝ` is a **Chebyshev (T-)system** on `S : Set ℝ` if every nonzero
linear combination `∑ i, c i * u i` has strictly fewer than `n` distinct zeros in `S`. -/
def IsTSystemOn {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ (c : Fin n → ℝ), c ≠ 0 → ∀ (Z : Finset ℝ), ↑Z ⊆ S →
    (∀ x ∈ Z, ∑ i, c i * u i x = 0) → Z.card < n

theorem isTSystemOn_def {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) :
    IsTSystemOn u S ↔ ∀ (c : Fin n → ℝ), c ≠ 0 → ∀ (Z : Finset ℝ), ↑Z ⊆ S →
      (∀ x ∈ Z, ∑ i, c i * u i x = 0) → Z.card < n := by rfl

@[simp, grind =] theorem isTSystemOn_iff {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    IsTSystemOn u S ↔ ∀ (c : Fin n → ℝ), c ≠ 0 → ∀ (Z : Finset ℝ), ↑Z ⊆ S →
      (∀ x ∈ Z, ∑ i, c i * u i x = 0) → Z.card < n := by rfl

/-- A T-system on `S` restricts to any subset `T ⊆ S`. -/
theorem IsTSystemOn.mono {n : ℕ} {u : Fin n → ℝ → ℝ} {S T : Set ℝ} (hu : IsTSystemOn u S)
    (hTS : T ⊆ S) : IsTSystemOn u T := fun c hc Z hZT hzero ↦ hu c hc Z (hZT.trans hTS) hzero

/-- Scaling each component `u j` by a nonzero constant `c j` preserves `IsTSystemOn`. -/
theorem IsTSystemOn.const_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} (hu : IsTSystemOn u S)
    {c : Fin n → ℝ} (hc : ∀ j, c j ≠ 0) :
    IsTSystemOn (fun j x ↦ c j * u j x) S := fun d hd Z hZS hzero ↦
  hu (fun j ↦ d j * c j) (fun h0 ↦ hd (funext fun j ↦
    (mul_eq_zero.mp (congrFun h0 j)).resolve_right (hc j))) Z hZS fun x hx ↦ by
    simpa [mul_assoc] using hzero x hx

/-- Multiplying every component of a T-system on `S` by a nonvanishing weight `w` preserves
`IsTSystemOn`. -/
theorem IsTSystemOn.mul_weight {n : ℕ} {u : Fin n → ℝ → ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hu : IsTSystemOn u S) (hw : ∀ x ∈ S, w x ≠ 0) :
    IsTSystemOn (fun j x ↦ w x * u j x) S := fun d hd Z hZS hzero ↦
  hu d hd Z hZS fun x hx ↦ by
    have hx0 := hzero x hx
    simp_rw [mul_left_comm (d _), ← Finset.mul_sum] at hx0
    exact (mul_eq_zero.mp hx0).resolve_left (hw x (hZS hx))

/-- A tuple `u : Fin n → ℝ → ℝ` is a **Complete Chebyshev (CT-)system** on `S : Set ℝ` if every
leading prefix `(u 0, ..., u (k - 1))` (`k ≤ n`) is a T-system on `S`. -/
def IsCTSystemOn {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ n), IsTSystemOn (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) S

theorem isCTSystemOn_def {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) :
    IsCTSystemOn u S ↔ ∀ (k : ℕ) (hk : k ≤ n),
      IsTSystemOn (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) S := by rfl

@[simp, grind =] theorem isCTSystemOn_iff {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    IsCTSystemOn u S ↔ ∀ (k : ℕ) (hk : k ≤ n),
      IsTSystemOn (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) S := by rfl

/-- Every CT-system on `S` is a T-system on `S`. -/
theorem IsCTSystemOn.isTSystemOn {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : IsCTSystemOn u S) : IsTSystemOn u S := hu n le_rfl

/-- A CT-system on `S` restricts to any subset `T ⊆ S`. -/
theorem IsCTSystemOn.mono {n : ℕ} {u : Fin n → ℝ → ℝ} {S T : Set ℝ} (hu : IsCTSystemOn u S)
    (hTS : T ⊆ S) : IsCTSystemOn u T := fun k hk ↦ (hu k hk).mono hTS

/-- Scaling each component `u j` by a nonzero constant `c j` preserves `IsCTSystemOn`. -/
theorem IsCTSystemOn.const_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} (hu : IsCTSystemOn u S)
    {c : Fin n → ℝ} (hc : ∀ j, c j ≠ 0) : IsCTSystemOn (fun j x ↦ c j * u j x) S :=
  fun k hk ↦ (hu k hk).const_mul fun i ↦ hc ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Multiplying every component of a CT-system on `S` by a nonvanishing weight `w` preserves
`IsCTSystemOn`. -/
theorem IsCTSystemOn.mul_weight {n : ℕ} {u : Fin n → ℝ → ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hu : IsCTSystemOn u S) (hw : ∀ x ∈ S, w x ≠ 0) :
    IsCTSystemOn (fun j x ↦ w x * u j x) S := fun k hk ↦ (hu k hk).mul_weight hw

/-- A tuple `u : Fin n → ℝ → ℝ` has **nonvanishing discrete Wronskians** on `S : Set ℝ` if every
leading prefix `k ≤ n` has nonzero discrete Wronskian on all strictly increasing `k`-tuples in
`S`. -/
def HasNonvanishingDiscreteWronskiansOn {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → ℝ), (∀ i, t i ∈ S) → StrictMono t →
    discreteWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) t ≠ 0

theorem hasNonvanishingDiscreteWronskiansOn_def {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) :
    HasNonvanishingDiscreteWronskiansOn u S ↔
      ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → ℝ), (∀ i, t i ∈ S) → StrictMono t →
        discreteWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) t ≠ 0 := by rfl

@[simp, grind =] theorem hasNonvanishingDiscreteWronskiansOn_iff {n : ℕ} {u : Fin n → ℝ → ℝ}
    {S : Set ℝ} :
    HasNonvanishingDiscreteWronskiansOn u S ↔
      ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → ℝ), (∀ i, t i ∈ S) → StrictMono t →
        discreteWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) t ≠ 0 := by rfl

/-- Nonvanishing discrete Wronskians on `S` restrict to any subset `T ⊆ S`. -/
theorem HasNonvanishingDiscreteWronskiansOn.mono {n : ℕ} {u : Fin n → ℝ → ℝ} {S T : Set ℝ}
    (hu : HasNonvanishingDiscreteWronskiansOn u S) (hTS : T ⊆ S) :
    HasNonvanishingDiscreteWronskiansOn u T :=
  fun k hk t ht htm ↦ hu k hk t (fun i ↦ hTS (ht i)) htm

/-- Scaling each component `u j` by a nonzero constant `c j` preserves
`HasNonvanishingDiscreteWronskiansOn`. -/
theorem HasNonvanishingDiscreteWronskiansOn.const_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : HasNonvanishingDiscreteWronskiansOn u S) {c : Fin n → ℝ} (hc : ∀ j, c j ≠ 0) :
    HasNonvanishingDiscreteWronskiansOn (fun j x ↦ c j * u j x) S := fun k hk t ht htm ↦ by
  change discreteWronskian (fun i : Fin k ↦ fun x ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ *
      (fun j : Fin k ↦ u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) i x) t ≠ 0
  rw [discreteWronskian_mul_const]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc _) (hu k hk t ht htm)

/-- Multiplying every component of `u` by a nonvanishing weight `w` on `S` preserves
`HasNonvanishingDiscreteWronskiansOn`. -/
theorem HasNonvanishingDiscreteWronskiansOn.mul_weight {n : ℕ} {u : Fin n → ℝ → ℝ} {w : ℝ → ℝ}
    {S : Set ℝ} (hu : HasNonvanishingDiscreteWronskiansOn u S) (hw : ∀ x ∈ S, w x ≠ 0) :
    HasNonvanishingDiscreteWronskiansOn (fun j x ↦ w x * u j x) S := fun k hk t ht htm ↦ by
  change discreteWronskian (fun i : Fin k ↦ fun x ↦
      w x * (fun j : Fin k ↦ u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) i x) t ≠ 0
  rw [discreteWronskian_mul_weight]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw _ (ht i)) (hu k hk t ht htm)

end DiscreteWronskianDefs

/-! ### 2. Karlin–Studden (1966) Characterizations -/

section KarlinStudden

/-- For any T-system on `S` and injective `t : Fin n → ℝ` in `S`, `discreteWronskian u t ≠ 0`. -/
theorem IsTSystemOn.discreteWronskian_ne_zero_of_injective {n : ℕ} {u : Fin n → ℝ → ℝ}
    {S : Set ℝ} (hu : IsTSystemOn u S) {t : Fin n → ℝ} (htS : ∀ i, t i ∈ S)
    (ht_inj : Function.Injective t) : discreteWronskian u t ≠ 0 := by
  intro hdet
  rw [discreteWronskian_def, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨c, hc0, hmul⟩ := hdet
  have hlt := hu c hc0 (Finset.univ.image t) (fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact htS i)
    fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul i
  rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin] at hlt
  exact lt_irrefl n hlt

/-- **Karlin–Studden T-system characterization**: `u` is a T-system on `S` if and only if
`discreteWronskian u t ≠ 0` for every strictly increasing `t : Fin n → ℝ` in `S`. -/
theorem isTSystemOn_iff_discreteWronskian_ne_zero {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    IsTSystemOn u S ↔
      ∀ t : Fin n → ℝ, (∀ i, t i ∈ S) → StrictMono t → discreteWronskian u t ≠ 0 := by
  refine ⟨fun hu t htS htm ↦ hu.discreteWronskian_ne_zero_of_injective htS htm.injective,
    fun hdet c hc0 Z hZS hzero ↦ ?_⟩
  by_contra hge; push Not at hge
  let e : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
  let t : Fin n → ℝ := fun i ↦ e ⟨i.val, lt_of_lt_of_le i.isLt hge⟩
  have h0 : discreteWronskian u t = 0 := by
    rw [discreteWronskian_def, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨c, hc0, funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using
        hzero (t i) (Finset.orderEmbOfFin_mem Z rfl _)⟩
  exact hdet t (fun i ↦ hZS (Finset.orderEmbOfFin_mem Z rfl _))
    (fun i j hij ↦ e.strictMono (Fin.mk_lt_mk.mpr hij)) h0

/-- **Karlin–Studden CT-system characterization**: `u` is a CT-system on `S` if and only if
`u` has nonvanishing discrete Wronskians on `S`. -/
theorem isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn {n : ℕ} {u : Fin n → ℝ → ℝ}
    {S : Set ℝ} : IsCTSystemOn u S ↔ HasNonvanishingDiscreteWronskiansOn u S := by
  simp only [isCTSystemOn_iff, hasNonvanishingDiscreteWronskiansOn_iff,
    isTSystemOn_iff_discreteWronskian_ne_zero]

/-- Any injective `k`-tuple of nodes in `S` has nonzero discrete Wronskian under
`HasNonvanishingDiscreteWronskiansOn u S`. -/
theorem HasNonvanishingDiscreteWronskiansOn.discreteWronskian_ne_zero_of_injective {n : ℕ}
    {u : Fin n → ℝ → ℝ} {S : Set ℝ} (hu : HasNonvanishingDiscreteWronskiansOn u S)
    {k : ℕ} (hk : k ≤ n) {t : Fin k → ℝ} (htS : ∀ i, t i ∈ S)
    (ht_inj : Function.Injective t) :
    discreteWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) t ≠ 0 :=
  (isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn.mpr hu k hk
    ).discreteWronskian_ne_zero_of_injective htS ht_inj

/-- Injective-node characterization of `HasNonvanishingDiscreteWronskiansOn`. -/
theorem hasNonvanishingDiscreteWronskiansOn_iff_injective {n : ℕ} {u : Fin n → ℝ → ℝ}
    {S : Set ℝ} :
    HasNonvanishingDiscreteWronskiansOn u S ↔
      ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → ℝ), (∀ i, t i ∈ S) → Function.Injective t →
        discreteWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) t ≠ 0 :=
  ⟨fun hu _ hk _ htS ht_inj ↦ hu.discreteWronskian_ne_zero_of_injective hk htS ht_inj,
    fun h k hk t htS htm ↦ h k hk t htS htm.injective⟩

/-- Restricting `HasNonvanishingWronskiansOn` to any leading prefix `k ≤ n`. -/
theorem HasNonvanishingWronskiansOn.take {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u S) {k : ℕ} (hk : k ≤ n) :
    HasNonvanishingWronskiansOn (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) S :=
  ⟨fun i x hx ↦ (hu.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ x hx).of_le (Nat.cast_le.mpr (by omega)),
    fun m hm x hx ↦ hu.2 m (hm.trans hk) x hx⟩

/-- Any smooth system with nonvanishing leading principal Wronskians on `(a, b)` is a CT-system
on `(a, b)`. -/
theorem HasNonvanishingWronskiansOn.isCTSystemOn {n : ℕ} {a b : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) : IsCTSystemOn u (Ioo a b) :=
  fun _ hk _ hc _ hZ hzero ↦ (hu.take hk).card_zeros_lt hc hZ hzero

/-- Any smooth system with nonvanishing leading principal Wronskians on an open convex set `I`
is a CT-system on `I`. -/
theorem HasNonvanishingWronskiansOn.isCTSystemOn_of_convex {n : ℕ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_cvx : Convex ℝ I) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u I) : IsCTSystemOn u I :=
  fun _ hk _ hc _ hZ hzero ↦
    PaperLib.ODE.card_zeros_lt_of_convex hI_open hI_cvx (hu.take hk) hc hZ hzero

/-- Any smooth system with nonvanishing leading principal Wronskians on `(a, b)` has
nonvanishing discrete Wronskians on `(a, b)`. -/
theorem HasNonvanishingWronskiansOn.hasNonvanishingDiscreteWronskiansOn {n : ℕ} {a b : ℝ}
    {u : Fin n → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo a b)) :
    HasNonvanishingDiscreteWronskiansOn u (Ioo a b) :=
  isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn.mp hu.isCTSystemOn

/-- Any smooth system with nonvanishing leading principal Wronskians on an open convex set `I`
has nonvanishing discrete Wronskians on `I`. -/
theorem HasNonvanishingWronskiansOn.hasNonvanishingDiscreteWronskiansOn_of_convex {n : ℕ}
    {I : Set ℝ} (hI_open : IsOpen I) (hI_cvx : Convex ℝ I) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u I) : HasNonvanishingDiscreteWronskiansOn u I :=
  isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn.mp
    (hu.isCTSystemOn_of_convex hI_open hI_cvx)

private lemma analyticOnNhd_linComb {k : ℕ} {S : Set ℝ} {v : Fin k → ℝ → ℝ}
    (hv : ∀ i, AnalyticOnNhd ℝ (v i) S) (c : Fin k → ℝ) :
    AnalyticOnNhd ℝ (fun t ↦ ∑ i, c i * v i t) S := fun t ht ↦
  Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_const.mul (hv i t ht)

private lemma mulVec_smoothWronskianMatrix_eq_zero_iff {k : ℕ} {v : Fin k → ℝ → ℝ} {x : ℝ}
    (hv : ∀ i, ContDiffAt ℝ (k - 1 : ℕ) (v i) x) (c : Fin k → ℝ) :
    (smoothWronskianMatrix v x) *ᵥ c = 0 ↔
      ∀ j < k, iteratedDeriv j (fun t ↦ ∑ i, c i * v i t) x = 0 := by
  have hdrv : ∀ j : Fin k, ((smoothWronskianMatrix v x) *ᵥ c) j =
      iteratedDeriv j.val (fun t ↦ ∑ i, c i * v i t) x := fun j ↦ by
    rw [show (fun t ↦ ∑ i, c i * v i t) = ∑ i : Fin k, (fun t ↦ c i * v i t) by ext t; simp,
      iteratedDeriv_sum fun i _ ↦ (contDiffAt_const (c := c i)).mul
        ((hv i).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt j.isLt)))]
    simp [Matrix.mulVec, dotProduct, smoothWronskianMatrix_apply, mul_comm]
  exact ⟨fun h j hj ↦ by rw [← hdrv ⟨j, hj⟩, h, Pi.zero_apply],
    fun h ↦ funext fun j ↦ by rw [hdrv j, h j.val j.isLt, Pi.zero_apply]⟩

private lemma sum_analyticOrderAt_eq_natCast {f : ℝ → ℝ} {Z : Finset ℝ}
    (hne : ∀ x ∈ Z, analyticOrderAt f x ≠ ⊤) :
    ∑ x ∈ Z, analyticOrderAt f x = ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℕ∞) := by
  push_cast; exact Finset.sum_congr rfl fun x hx ↦ (Nat.cast_analyticOrderNatAt (hne x hx)).symm

/-- **Analytic zero-order sum characterization** (in `ℕ∞`): an analytic `n`-tuple `u` on `(a, b)`
has nonvanishing leading principal Wronskians on `(a, b)` if and only if for every `1 ≤ k ≤ n`,
nonzero `c : Fin k → ℝ`, and finite `Z ⊆ (a, b)`, the sum of analytic vanishing orders of
`∑ i, c i * u i` over `Z` is at most `k - 1`. -/
theorem hasNonvanishingWronskiansOn_iff_analyticOrderAt_sum {n : ℕ} {a b : ℝ}
    {u : Fin n → ℝ → ℝ} (hu_an : ∀ i, AnalyticOnNhd ℝ (u i) (Ioo a b)) :
    HasNonvanishingWronskiansOn u (Ioo a b) ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n) (c : Fin k → ℝ), c ≠ 0 →
        ∀ Z : Finset ℝ, ↑Z ⊆ Ioo a b →
          ∑ x ∈ Z, analyticOrderAt (fun t ↦ ∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x ≤
            ((k - 1 : ℕ) : ℕ∞) := by
  constructor
  · intro hu k _ hkn c hc Z hZ
    let uk : Fin k → ℝ → ℝ := fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
    have huk := hu.take hkn
    have hf_an := analyticOnNhd_linComb (fun i ↦ hu_an ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩) c
    have hne : ∀ x ∈ Z, analyticOrderAt (fun t ↦ ∑ i, c i * uk i t) x ≠ ⊤ := fun x hx htop ↦
      hc (Matrix.eq_zero_of_mulVec_eq_zero (smoothWronskian_def uk x ▸ huk.2 k le_rfl x (hZ hx))
        ((mulVec_smoothWronskianMatrix_eq_zero_iff (fun i ↦ huk.1 i x (hZ hx)) c).mpr
          ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := k)
            (hf_an x (hZ hx))).mp (htop ▸ le_top))))
    rw [sum_analyticOrderAt_eq_natCast hne, Nat.cast_le]
    exact huk.sum_zero_multiplicity_le hc hZ _ fun x hx j hj ↦
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf_an x (hZ hx))).mp
        ((Nat.cast_le.mpr hj).trans_eq (Nat.cast_analyticOrderNatAt (hne x hx)))
        j (Nat.lt_succ_self j)
  · intro hsum
    refine ⟨fun i x hx ↦ ((hu_an i x hx).contDiffAt).of_le le_top, fun k hk x hx ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · by_contra hW
      rw [smoothWronskian_def, ← Matrix.exists_mulVec_eq_zero_iff] at hW
      obtain ⟨c, hc0, hmul⟩ := hW
      have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (analyticOnNhd_linComb (fun i ↦ hu_an ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) c x hx)).mpr
        ((mulVec_smoothWronskianMatrix_eq_zero_iff (fun i ↦
          ((hu_an ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ x hx).contDiffAt).of_le le_top) c).mp hmul)
      have hbound := hsum k hkpos hk c hc0 {x} (by simpa using hx)
      simp only [Finset.sum_singleton] at hbound
      exact not_lt_of_ge (hle.trans hbound) (Nat.cast_lt.mpr (by omega))

/-- **Karlin–Studden analytic zero-order sum characterization** (with `analyticOrderNatAt`):
on `(a, b)` (`a < b`), an analytic tuple `u` has `HasNonvanishingWronskiansOn u (Ioo a b)` iff
every nontrivial linear combination `∑ i, c i * u_k i` (`1 ≤ k ≤ n`, `c ≠ 0`) does not vanish
identically on `(a, b)` and has `∑ x ∈ Z, analyticOrderNatAt _ x ≤ k - 1` for all finite
`Z ⊆ (a, b)`. -/
theorem hasNonvanishingWronskiansOn_iff_analyticZeroOrderSum {n : ℕ} {a b : ℝ} (hab : a < b)
    {u : Fin n → ℝ → ℝ} (hu_an : ∀ i, AnalyticOnNhd ℝ (u i) (Ioo a b)) :
    HasNonvanishingWronskiansOn u (Ioo a b) ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ n) (c : Fin k → ℝ), c ≠ 0 →
        (∃ t ∈ Ioo a b, (∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) ≠ 0) ∧
          ∀ Z : Finset ℝ, ↑Z ⊆ Ioo a b →
            ∑ x ∈ Z, analyticOrderNatAt
              (fun t ↦ ∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x ≤ k - 1 := by
  rw [hasNonvanishingWronskiansOn_iff_analyticOrderAt_sum hu_an]
  refine ⟨fun hsum k hk1 hk c hc ↦ ?_, fun hnat k hk1 hk c hc Z hZ ↦ ?_⟩
  · have hnt : ∃ t ∈ Ioo a b, (∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.mpr hab
      have hb := hsum k hk1 hk c hc {x₀} (by simpa using hx₀)
      simp [analyticOrderAt_eq_top.mpr (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₀) h0)] at hb
    refine ⟨hnt, fun Z hZ ↦ ?_⟩
    have hb := hsum k hk1 hk c hc Z hZ
    have hne : ∀ x ∈ Z,
        analyticOrderAt (fun t ↦ ∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x ≠ ⊤ :=
      fun x hx htop ↦ by
        have hsub := (Finset.single_le_sum (f := fun y ↦ analyticOrderAt
          (fun t ↦ ∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) y)
          (fun _ _ ↦ bot_le) hx).trans hb
        rw [htop] at hsub; simp at hsub
    rwa [sum_analyticOrderAt_eq_natCast hne, Nat.cast_le] at hb
  · obtain ⟨⟨t₀, ht₀, hft₀⟩, hZ_le⟩ := hnat k hk1 hk c hc
    have hf_an := analyticOnNhd_linComb (fun i ↦ hu_an ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) c
    have hne : ∀ x ∈ Z,
        analyticOrderAt (fun t ↦ ∑ i, c i * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x ≠ ⊤ :=
      fun x hx ↦ hf_an.analyticOrderAt_ne_top_of_isPreconnected (convex_Ioo a b).isPreconnected
        ht₀ (hZ hx) (((hf_an t₀ ht₀).analyticOrderAt_eq_zero.mpr hft₀).symm ▸ by simp)
    rw [sum_analyticOrderAt_eq_natCast hne, Nat.cast_le]
    exact hZ_le Z hZ

end KarlinStudden

/-! ### 3. Gauge-Weight, Diffeomorphism, Column-Update, Kauffman, and Constant-Sign Laws -/

section GaugeAndComp

/-- **Gauge-weight covariance** of the smooth Wronskian: multiplying every component by a
`C^(n-1)` weight `w` scales `smoothWronskian u x` by `(w x) ^ n`. -/
theorem smoothWronskian_mul_weight {n : ℕ} (w : ℝ → ℝ) (u : Fin n → ℝ → ℝ) (x : ℝ)
    (hw : ContDiffAt ℝ (n - 1 : ℕ) w x) (hu : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (u j) x) :
    smoothWronskian (fun j t ↦ w t * u j t) x = (w x) ^ n * smoothWronskian u x := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦
    if m ≤ i then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) w x else 0
  have hmat :
      smoothWronskianMatrix (fun j t ↦ w t * u j t) x = L * smoothWronskianMatrix u x := by
    ext i j; rw [smoothWronskianMatrix_apply]
    have hleib := iteratedDeriv_mul ((hu j).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)))
      (hw.of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)))
    rw [show (fun t ↦ w t * u j t) = u j * w from funext fun t ↦ mul_comm _ _]
    change iteratedDeriv (i : ℕ) (u j * w) x = _
    let term : ℕ → ℝ := fun m ↦ (if m ≤ i.val then (i.val.choose m : ℝ) *
      iteratedDeriv (i.val - m) w x else 0) * iteratedDeriv m (u j) x
    have hmul_sum : (L * smoothWronskianMatrix u x) i j = ∑ m ∈ Finset.range n, term m := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range term n]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [L, Matrix.of_apply, smoothWronskianMatrix_apply, term, Fin.le_def]
    rw [hleib, hmul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        simp only [term, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), ↓reduceIte]; ring
    · intro m _ hmi; simp [term, show ¬ m ≤ i.val from
        fun h ↦ hmi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))]
  rw [smoothWronskian_def, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L
      (fun i m him ↦ by simp [L, not_le_of_gt (show i < m from him)]),
    show (∏ i : Fin n, L i i) = (w x) ^ n by simp [L], ← smoothWronskian_def]

/-- Multiplying every component of `u` by a `C^(n-1)` nonvanishing weight `w` preserves
`HasNonvanishingWronskiansOn`. -/
theorem HasNonvanishingWronskiansOn.mul_weight {n : ℕ} {u : Fin n → ℝ → ℝ} {w : ℝ → ℝ}
    {S : Set ℝ} (hu : HasNonvanishingWronskiansOn u S)
    (hw_cd : ∀ x ∈ S, ContDiffAt ℝ (n - 1 : ℕ) w x) (hw_ne : ∀ x ∈ S, w x ≠ 0) :
    HasNonvanishingWronskiansOn (fun j t ↦ w t * u j t) S := by
  refine ⟨fun i x hx ↦ (hw_cd x hx).mul (hu.1 i x hx), fun k hk x hx ↦ ?_⟩
  change smoothWronskian (fun i : Fin k ↦ fun t ↦ w t * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x ≠ 0
  rw [smoothWronskian_mul_weight w _ x ((hw_cd x hx).of_le (Nat.cast_le.mpr (by omega)))
    fun i ↦ ((hu.1 _ x hx).of_le (Nat.cast_le.mpr (by omega)))]
  exact mul_ne_zero (pow_ne_zero k (hw_ne x hx)) (hu.2 k hk x hx)

/-- Multiplying every component of `u` by a `C^(n-1)` strictly positive weight `w` preserves
`IsECTSystemOn`. -/
theorem IsECTSystemOn.mul_weight {n : ℕ} {u : Fin n → ℝ → ℝ} {w : ℝ → ℝ} {S : Set ℝ}
    (hu : IsECTSystemOn u S) (hw_cd : ∀ x ∈ S, ContDiffAt ℝ (n - 1 : ℕ) w x)
    (hw_pos : ∀ x ∈ S, 0 < w x) : IsECTSystemOn (fun j t ↦ w t * u j t) S := by
  refine ⟨(hu.hasNonvanishingWronskiansOn.mul_weight hw_cd fun x hx ↦ (hw_pos x hx).ne').1,
    fun k hk x hx ↦ ?_⟩
  change 0 < smoothWronskian (fun i : Fin k ↦ fun t ↦ w t * u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ t) x
  rw [smoothWronskian_mul_weight w _ x ((hw_cd x hx).of_le (Nat.cast_le.mpr (by omega)))
    fun i ↦ ((hu.1 _ x hx).of_le (Nat.cast_le.mpr (by omega)))]
  exact mul_pos (pow_pos (hw_pos x hx) k) (hu.2 k hk x hx)

private noncomputable def faaCoeff (φ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, m, _ => if m = 0 then 1 else 0
  | i + 1, 0, t => deriv (faaCoeff φ i 0) t
  | i + 1, m + 1, t => deriv (faaCoeff φ i (m + 1)) t + faaCoeff φ i m t * deriv φ t

private lemma faaCoeff_zero_of_lt (φ : ℝ → ℝ) : ∀ {i m : ℕ}, i < m → ∀ t, faaCoeff φ i m t = 0
  | 0, m, hm, _ => by simp [faaCoeff, hm.ne']
  | i + 1, 0, hm, _ => (Nat.not_lt_zero _ hm).elim
  | i + 1, m + 1, hm, t => by
      have h1 : faaCoeff φ i (m + 1) = 0 := funext fun s ↦ faaCoeff_zero_of_lt φ (by omega) s
      simp [faaCoeff, h1, faaCoeff_zero_of_lt φ (Nat.succ_lt_succ_iff.mp hm) t]

private lemma faaCoeff_diag (φ : ℝ → ℝ) : ∀ (i : ℕ) (t : ℝ),
    faaCoeff φ i i t = (deriv φ t) ^ i
  | 0, _ => by simp [faaCoeff]
  | i + 1, t => by
      have h0 : faaCoeff φ i (i + 1) = 0 := funext fun s ↦ faaCoeff_zero_of_lt φ i.lt_succ_self s
      simp [faaCoeff, h0, faaCoeff_diag φ i t, pow_succ]

private lemma contDiffAt_faaCoeff (φ : ℝ → ℝ) :
    ∀ (i k : ℕ) (_hik : i ≤ k) (m : ℕ) {x : ℝ},
      ContDiffAt ℝ k φ x → ContDiffAt ℝ (k - i : ℕ) (faaCoeff φ i m) x
  | 0, _, _, m, _, _ => by by_cases hm : m = 0 <;> simp [faaCoeff, hm, contDiffAt_const]
  | i + 1, k, _, m, x, hφ => by
      have hdrv : ∀ (r : ℕ) (g : ℝ → ℝ), ContDiffAt ℝ (r + 1 : ℕ) g x →
          ContDiffAt ℝ (r : ℕ) (deriv g) x := fun r g hg ↦ by
        simpa using hg.derivWithin (m := (r : ℕ)) (by norm_cast)
      have hφ_d : ContDiffAt ℝ (k - (i + 1) : ℕ) (deriv φ) x :=
        (hdrv (k - 1) φ (by convert hφ using 2; omega)).of_le (Nat.cast_le.mpr (by omega))
      have hi1 : k - i = (k - (i + 1)) + 1 := by omega
      cases m with
      | zero =>
        have hih := contDiffAt_faaCoeff φ i k (by omega) 0 hφ
        rw [hi1] at hih; exact hdrv _ _ (by simpa using hih)
      | succ m =>
        have hih1 := contDiffAt_faaCoeff φ i k (by omega) (m + 1) hφ
        have hih2 := (contDiffAt_faaCoeff φ i k (by omega) m hφ).of_le
          (Nat.cast_le.mpr (by omega : k - (i + 1) ≤ k - i))
        rw [hi1] at hih1; exact (hdrv _ _ (by simpa using hih1)).add (hih2.mul hφ_d)

private lemma contDiffAt_iteratedDeriv :
    ∀ (m r : ℕ) {f : ℝ → ℝ} {z : ℝ}, ContDiffAt ℝ (m + r : ℕ) f z →
      ContDiffAt ℝ (r : ℕ) (iteratedDeriv m f) z
  | 0, _, _, _, hf => by simpa using hf
  | m + 1, r, f, z, hf => by
      simp_rw [iteratedDeriv_succ']
      exact contDiffAt_iteratedDeriv m r (by
        simpa [Nat.add_right_comm] using
          hf.derivWithin (m := ((m + r : ℕ) : WithTop ℕ∞)) (by norm_cast; omega))

private lemma iteratedDeriv_comp_eq_sum (φ : ℝ → ℝ) :
    ∀ (i : ℕ) {f : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ i φ x → ContDiffAt ℝ i f (φ x) →
      iteratedDeriv i (fun t ↦ f (φ t)) x =
        ∑ m ∈ Finset.range (i + 1), faaCoeff φ i m x * iteratedDeriv m f (φ x)
  | 0, _, _, _, _ => by simp [faaCoeff]
  | i + 1, f, x, hφ, hf => by
      have hev : iteratedDeriv i (fun t ↦ f (φ t)) =ᶠ[𝓝 x]
          fun y ↦ ∑ m ∈ Finset.range (i + 1), faaCoeff φ i m y * iteratedDeriv m f (φ y) := by
        filter_upwards [(hφ.of_le (Nat.cast_le.mpr i.le_succ)).eventually (by simp),
          hφ.continuousAt.preimage_mem_nhds
            ((hf.of_le (Nat.cast_le.mpr i.le_succ)).eventually (by simp))] with y hyφ hyf
        exact iteratedDeriv_comp_eq_sum φ i hyφ hyf
      have hdiff_φ := (hφ.of_le (Nat.cast_le.mpr (by omega : 1 ≤ i + 1))).differentiableAt
        one_ne_zero
      have hdiff_a : ∀ m, DifferentiableAt ℝ (faaCoeff φ i m) x := fun m ↦
        (by simpa using contDiffAt_faaCoeff φ i (i + 1) i.le_succ m hφ :
          ContDiffAt ℝ 1 (faaCoeff φ i m) x).differentiableAt one_ne_zero
      have hdiff_f : ∀ m ≤ i, DifferentiableAt ℝ (iteratedDeriv m f) (φ x) := fun m hm ↦
        ((contDiffAt_iteratedDeriv m (i + 1 - m) (by convert hf using 2; omega)).of_le
          (Nat.cast_le.mpr (by omega : 1 ≤ i + 1 - m))).differentiableAt one_ne_zero
      have hsum_deriv : HasDerivAt (fun y ↦ ∑ m ∈ Finset.range (i + 1),
          faaCoeff φ i m y * iteratedDeriv m f (φ y))
          (∑ m ∈ Finset.range (i + 1), (deriv (faaCoeff φ i m) x * iteratedDeriv m f (φ x) +
            faaCoeff φ i m x * (iteratedDeriv (m + 1) f (φ x) * deriv φ x))) x :=
        HasDerivAt.fun_sum fun m hm ↦ (hdiff_a m).hasDerivAt.mul (by
          rw [iteratedDeriv_succ]
          exact (hdiff_f m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).hasDerivAt.comp x
            hdiff_φ.hasDerivAt)
      have hvan0 : deriv (faaCoeff φ i (i + 1)) x = 0 := by
        rw [show faaCoeff φ i (i + 1) = fun _ ↦ 0 from
            funext fun s ↦ faaCoeff_zero_of_lt φ i.lt_succ_self s, deriv_const]
      rw [iteratedDeriv_succ, hev.deriv_eq, hsum_deriv.deriv, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun m ↦ deriv (faaCoeff φ i m) x * iteratedDeriv m f (φ x)),
        Finset.sum_range_succ' (fun m ↦ faaCoeff φ (i + 1) m x * iteratedDeriv m f (φ x)),
        show ∑ m ∈ Finset.range i, deriv (faaCoeff φ i (m + 1)) x * iteratedDeriv (m + 1) f (φ x)
          = ∑ m ∈ Finset.range (i + 1),
              deriv (faaCoeff φ i (m + 1)) x * iteratedDeriv (m + 1) f (φ x) by
          rw [Finset.sum_range_succ, hvan0, zero_mul, add_zero],
        add_right_comm, ← Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_) (by simp [faaCoeff])
      simp only [faaCoeff]; ring

/-- **Diffeomorphism composition law** for the smooth Wronskian: if `φ` and `u j` are `C^(n-1)`
at `x` and `φ x` respectively, then `smoothWronskian (fun j t ↦ u j (φ t)) x` equals
`(deriv φ x) ^ (n * (n - 1) / 2) * smoothWronskian u (φ x)`. -/
theorem smoothWronskian_comp {n : ℕ} (u : Fin n → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (hφ : ContDiffAt ℝ (n - 1 : ℕ) φ x) (hu : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (u j) (φ x)) :
    smoothWronskian (fun j t ↦ u j (φ t)) x =
      (deriv φ x) ^ (n * (n - 1) / 2) * smoothWronskian u (φ x) := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i m ↦ faaCoeff φ i.val m.val x
  have hmat :
      smoothWronskianMatrix (fun j t ↦ u j (φ t)) x = L * smoothWronskianMatrix u (φ x) := by
    ext i j
    have hi_le : (i.val : WithTop ℕ∞) ≤ (n - 1 : ℕ) := Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)
    rw [smoothWronskianMatrix_apply]
    change iteratedDeriv i.val (fun t ↦ u j (φ t)) x = _
    rw [iteratedDeriv_comp_eq_sum φ i.val (hφ.of_le hi_le) ((hu j).of_le hi_le), Matrix.mul_apply]
    simp only [L, Matrix.of_apply, smoothWronskianMatrix_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ faaCoeff φ i.val m x * iteratedDeriv m (u j) (φ x)) n,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    · intro m _ hmi; simp [faaCoeff_zero_of_lt φ (show i.val < m from by
        have := Finset.mem_range.not.mp hmi; omega) x]
  rw [smoothWronskian_def, hmat, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L (fun i m him ↦ by
      simp only [L, Matrix.of_apply]; exact faaCoeff_zero_of_lt φ (show i < m from him) x),
    show (∏ i : Fin n, L i i) = (deriv φ x) ^ (n * (n - 1) / 2) by
      simp only [L, Matrix.of_apply, faaCoeff_diag, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id],
    ← smoothWronskian_def]

/-- Pulling back `u` along a `C^(n-1)` map `φ` with `deriv φ ≠ 0` on `S` and `MapsTo φ S T`
preserves `HasNonvanishingWronskiansOn`. -/
theorem HasNonvanishingWronskiansOn.comp {n : ℕ} {u : Fin n → ℝ → ℝ} {φ : ℝ → ℝ} {S T : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u T) (hφ_cd : ∀ x ∈ S, ContDiffAt ℝ (n - 1 : ℕ) φ x)
    (hφ_drv : ∀ x ∈ S, deriv φ x ≠ 0) (hφ_map : MapsTo φ S T) :
    HasNonvanishingWronskiansOn (fun j t ↦ u j (φ t)) S := by
  refine ⟨fun i x hx ↦ (hu.1 i (φ x) (hφ_map hx)).comp x (hφ_cd x hx), fun k hk x hx ↦ ?_⟩
  change smoothWronskian (fun i : Fin k ↦ fun t ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (φ t)) x ≠ 0
  rw [smoothWronskian_comp _ φ x ((hφ_cd x hx).of_le (Nat.cast_le.mpr (by omega)))
    fun i ↦ ((hu.1 _ (φ x) (hφ_map hx)).of_le (Nat.cast_le.mpr (by omega)))]
  exact mul_ne_zero (pow_ne_zero _ (hφ_drv x hx)) (hu.2 k hk (φ x) (hφ_map hx))

/-- Pulling back `u` along an orientation-preserving `C^(n-1)` map `φ` (`0 < deriv φ` on `S`)
preserves `IsECTSystemOn`. -/
theorem IsECTSystemOn.comp {n : ℕ} {u : Fin n → ℝ → ℝ} {φ : ℝ → ℝ} {S T : Set ℝ}
    (hu : IsECTSystemOn u T) (hφ_cd : ∀ x ∈ S, ContDiffAt ℝ (n - 1 : ℕ) φ x)
    (hφ_pos : ∀ x ∈ S, 0 < deriv φ x) (hφ_map : MapsTo φ S T) :
    IsECTSystemOn (fun j t ↦ u j (φ t)) S := by
  refine ⟨(hu.hasNonvanishingWronskiansOn.comp hφ_cd (fun x hx ↦ (hφ_pos x hx).ne')
      hφ_map).1, fun k hk x hx ↦ ?_⟩
  change 0 < smoothWronskian (fun i : Fin k ↦ fun t ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (φ t)) x
  rw [smoothWronskian_comp _ φ x ((hφ_cd x hx).of_le (Nat.cast_le.mpr (by omega)))
    fun i ↦ ((hu.1 _ (φ x) (hφ_map hx)).of_le (Nat.cast_le.mpr (by omega)))]
  exact mul_pos (pow_pos (hφ_pos x hx) _) (hu.2 k hk (φ x) (hφ_map hx))

/-- Adding a constant multiple of column `i` to a distinct column `j` leaves `smoothWronskian u x`
unchanged. -/
theorem smoothWronskian_update_add_mul {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) {i j : Fin n}
    (hij : i ≠ j) (c : ℝ) (hu : ∀ l, ContDiffAt ℝ (n - 1 : ℕ) (u l) x) :
    smoothWronskian (Function.update u j (fun t ↦ u j t + c * u i t)) x =
      smoothWronskian u x := by
  let M : Matrix (Fin n) (Fin n) ℝ := smoothWronskianMatrix u x
  have hmat : smoothWronskianMatrix (Function.update u j (fun t ↦ u j t + c * u i t)) x =
      M.updateCol j ((fun r ↦ M r j) + c • (fun r ↦ M r i)) := by
    ext r l; rw [smoothWronskianMatrix_apply]
    by_cases hlj : l = j
    · subst hlj; simp only [Function.update_self, Matrix.updateCol_self, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, M, smoothWronskianMatrix_apply]
      change iteratedDeriv r.val (u l + fun t ↦ c * u i t) x = _
      rw [iteratedDeriv_add ((hu l).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt r.isLt)))
          ((contDiffAt_const (c := c)).mul
            ((hu i).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt r.isLt)))),
        iteratedDeriv_const_mul_field]
    · simp only [Function.update_of_ne hlj, Matrix.updateCol_ne hlj, M,
        smoothWronskianMatrix_apply]
  have hzero : (M.updateCol j (fun r ↦ M r i)).det = 0 := Matrix.det_zero_of_column_eq hij
    fun r ↦ by simp [Matrix.updateCol_ne hij, Matrix.updateCol_self]
  rw [smoothWronskian_def, hmat, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hzero,
    mul_zero, add_zero, Matrix.updateCol_eq_self, ← smoothWronskian_def]

private lemma smoothWronskian_prefix_update_add_mul {n k : ℕ} (hk : k ≤ n) (u : Fin n → ℝ → ℝ)
    {x : ℝ} (hu : ∀ l, ContDiffAt ℝ (n - 1 : ℕ) (u l) x) {i j : Fin n} (hij : i < j) (c : ℝ) :
    smoothWronskian (fun l : Fin k ↦
        Function.update u j (fun t ↦ u j t + c * u i t) ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) x =
      smoothWronskian (fun l : Fin k ↦ u ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) x := by
  by_cases hjk : j.val < k
  · let i' : Fin k := ⟨i.val, (Fin.lt_def.mp hij).trans hjk⟩
    let j' : Fin k := ⟨j.val, hjk⟩
    have hupd : (fun l : Fin k ↦ Function.update u j (fun t ↦ u j t + c * u i t)
          ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) =
        Function.update (fun l : Fin k ↦ u ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) j'
          (fun t ↦ u ⟨j'.val, lt_of_lt_of_le j'.isLt hk⟩ t +
            c * u ⟨i'.val, lt_of_lt_of_le i'.isLt hk⟩ t) := by
      ext l t; by_cases hlj : l = j'
      · subst hlj; simp [j', i']
      · rw [Function.update_of_ne fun h ↦ hlj (Fin.ext (by simpa [j'] using congrArg Fin.val h)),
          Function.update_of_ne hlj]
    rw [hupd, smoothWronskian_update_add_mul _ x (Fin.ne_of_lt (Fin.mk_lt_mk.mpr
      (Fin.lt_def.mp hij))) c fun l ↦ (hu _).of_le (Nat.cast_le.mpr (by omega))]
  · rw [show (fun l : Fin k ↦ Function.update u j (fun t ↦ u j t + c * u i t)
          ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) =
              (fun l : Fin k ↦ u ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) from
      funext fun l ↦ Function.update_of_ne
        (show (⟨l.val, lt_of_lt_of_le l.isLt hk⟩ : Fin n) ≠ j from fun h ↦
          hjk (Fin.val_eq_of_eq h ▸ l.isLt)) _ _]

/-- Upper-triangular column operation (`i < j`) preserves `HasNonvanishingWronskiansOn`. -/
theorem HasNonvanishingWronskiansOn.update_add_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u S) {i j : Fin n} (hij : i < j) (c : ℝ) :
    HasNonvanishingWronskiansOn (Function.update u j (fun t ↦ u j t + c * u i t)) S := by
  refine ⟨fun l x hx ↦ ?_, fun k hk x hx ↦ ?_⟩
  · by_cases hlj : l = j
    · subst hlj; rw [Function.update_self]
      exact (hu.1 l x hx).add ((contDiffAt_const (c := c)).mul (hu.1 i x hx))
    · rw [Function.update_of_ne hlj]; exact hu.1 l x hx
  · rw [smoothWronskian_prefix_update_add_mul hk u (fun l ↦ hu.1 l x hx) hij c]
    exact hu.2 k hk x hx

/-- Upper-triangular column operation (`i < j`) preserves `IsECTSystemOn`. -/
theorem IsECTSystemOn.update_add_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : IsECTSystemOn u S) {i j : Fin n} (hij : i < j) (c : ℝ) :
    IsECTSystemOn (Function.update u j (fun t ↦ u j t + c * u i t)) S := by
  refine ⟨(hu.hasNonvanishingWronskiansOn.update_add_mul hij c).1, fun k hk x hx ↦ ?_⟩
  rw [smoothWronskian_prefix_update_add_mul hk u (fun l ↦ hu.1 l x hx) hij c]
  exact hu.2 k hk x hx

private lemma smoothWronskian_prefix_cons_one {n k' : ℕ} (hk' : k' ≤ n) {f : Fin n → ℝ → ℝ}
    {x : ℝ} (hf : ∀ j, ContDiffAt ℝ n (f j) x) :
    smoothWronskian (fun i : Fin (k' + 1) ↦
        (Fin.cons (fun _ ↦ (1 : ℝ)) f : Fin (n + 1) → ℝ → ℝ)
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk')⟩) x =
      smoothWronskian (fun i : Fin k' ↦ deriv (f ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩)) x := by
  let u : Fin (k' + 1) → ℝ → ℝ := fun i ↦
    (Fin.cons (fun _ ↦ (1 : ℝ)) f : Fin (n + 1) → ℝ → ℝ)
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk')⟩
  have hu_cd : ∀ i, ContDiffAt ℝ k' (u i) x := fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa [u] using contDiffAt_const
    | succ i' =>
      dsimp only [u]
      rw [show (⟨i'.succ.val, lt_of_lt_of_le i'.succ.isLt (Nat.succ_le_succ hk')⟩ : Fin (n + 1)) =
          (⟨i'.val, lt_of_lt_of_le i'.isLt hk'⟩ : Fin n).succ by ext; simp, Fin.cons_succ]
      exact (hf ⟨i'.val, lt_of_lt_of_le i'.isLt hk'⟩).of_le (Nat.cast_le.mpr hk')
  have hpol := smoothWronskian_eq_pow_mul_quotientDeriv u hu_cd (by simp [u])
  have hq : quotientDerivSystem u =
      fun i : Fin k' ↦ deriv (f ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) := by
    ext i t; simp only [quotientDerivSystem_apply, u, show (⟨(0 : Fin (k' + 1)).val,
        lt_of_lt_of_le (0 : Fin (k' + 1)).isLt (Nat.succ_le_succ hk')⟩ : Fin (n + 1)) = 0 from rfl,
      Fin.cons_zero, div_one,
      show (⟨i.succ.val, lt_of_lt_of_le i.succ.isLt (Nat.succ_le_succ hk')⟩ : Fin (n + 1)) =
        (⟨i.val, lt_of_lt_of_le i.isLt hk'⟩ : Fin n).succ by ext; simp, Fin.cons_succ]
  change smoothWronskian u x = _; rw [hpol, hq, show u 0 x = 1 from rfl, one_pow, one_mul]

/-- **Kauffman's (1988) constant-adjoining theorem**: for `C^n` functions `f : Fin n → ℝ → ℝ` on
`S`, adjoining `1` preserves `HasNonvanishingWronskiansOn` iff their derivatives have
`HasNonvanishingWronskiansOn` on `S`. -/
theorem hasNonvanishingWronskiansOn_cons_one_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ j x, x ∈ S → ContDiffAt ℝ n (f j) x) :
    HasNonvanishingWronskiansOn (Fin.cons (fun _ ↦ 1) f) S ↔
      HasNonvanishingWronskiansOn (fun j ↦ deriv (f j)) S := by
  have hquot : quotientDerivSystem (Fin.cons (fun _ ↦ (1 : ℝ)) f) = fun j ↦ deriv (f j) := by
    ext j x; simp [quotientDerivSystem_apply]
  refine ⟨fun hu ↦ by rw [← hquot]; exact hu.quotientDerivSystem, fun hd ↦ ⟨fun i x hx ↦ ?_,
      fun k hk x hx ↦ ?_⟩⟩
  · refine Fin.cases ?_ (fun j ↦ hf j x hx) i; exact contDiffAt_const
  · cases k with
    | zero => simp
    | succ k' =>
      rw [smoothWronskian_prefix_cons_one (Nat.succ_le_succ_iff.mp hk) fun j ↦ hf j x hx]
      exact hd.2 k' (Nat.succ_le_succ_iff.mp hk) x hx

/-- **Kauffman's (1988) constant-adjoining theorem for ECT systems**: adjoining `1` to `C^n`
functions `f : Fin n → ℝ → ℝ` on `S` yields an ECT system iff `fun j ↦ deriv (f j)` is an ECT
system on `S`. -/
theorem isECTSystemOn_cons_one_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ j x, x ∈ S → ContDiffAt ℝ n (f j) x) :
    IsECTSystemOn (Fin.cons (fun _ ↦ 1) f) S ↔ IsECTSystemOn (fun j ↦ deriv (f j)) S := by
  have hquot : quotientDerivSystem (Fin.cons (fun _ ↦ (1 : ℝ)) f) = fun j ↦ deriv (f j) := by
    ext j x; simp [quotientDerivSystem_apply]
  refine ⟨fun hu ↦ by rw [← hquot]; exact hu.quotientDerivSystem, fun hd ↦
      ⟨((hasNonvanishingWronskiansOn_cons_one_iff hf).mpr hd.hasNonvanishingWronskiansOn).1,
        fun k hk x hx ↦ ?_⟩⟩
  cases k with
  | zero => simp
  | succ k' =>
    rw [smoothWronskian_prefix_cons_one (Nat.succ_le_succ_iff.mp hk) fun j ↦ hf j x hx]
    exact hd.2 k' (Nat.succ_le_succ_iff.mp hk) x hx

private lemma discreteWronskian_not_neg_pos {n : ℕ} {I : Set ℝ} (hI : IsPreconnected I)
    {u : Fin n → ℝ → ℝ} (hu_cont : ∀ j, ContinuousOn (u j) I)
    (hW : ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) → StrictMono t → discreteWronskian u t ≠ 0)
    {s t : Fin n → ℝ} (hs : ∀ i, s i ∈ I) (hsm : StrictMono s)
    (ht : ∀ i, t i ∈ I) (htm : StrictMono t)
    (hs_neg : discreteWronskian u s < 0) (ht_pos : 0 < discreteWronskian u t) : False := by
  let γ : ℝ → Fin n → ℝ := fun τ i ↦ (1 - τ) * s i + τ * t i
  have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, γ τ i ∈ I := fun τ hτ i ↦ by
    simpa [γ, smul_eq_mul] using hI.convex (hs i) (ht i) (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have hγ_mono : ∀ τ ∈ Icc (0 : ℝ) 1, StrictMono (γ τ) := fun τ hτ i j hij ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simpa [γ] using hsm hij
    · have h1 := mul_le_mul_of_nonneg_left (hsm hij).le (sub_nonneg.mpr hτ.2)
      have h2 := mul_lt_mul_of_pos_left (htm hij) hτ0; dsimp only [γ]; linarith
  let F : ℝ → ℝ := fun τ ↦ discreteWronskian u (γ τ)
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    rw [show F = fun τ ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, u i (γ τ (σ i)) by
      ext τ; simp [F, discreteWronskian_def, discreteWronskianMatrix_def, Matrix.det_apply']]
    exact continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ ↦
        (hu_cont i).comp (by fun_prop) fun τ hτ ↦ hγ_mem τ hτ (σ i))
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc zero_le_one hF_cont
    ⟨(by simp [F, γ] : F 0 = discreteWronskian u s).symm ▸ hs_neg.le,
     (by simp [F, γ] : F 1 = discreteWronskian u t).symm ▸ ht_pos.le⟩
  exact hW (γ τ) (hγ_mem τ hτ) (hγ_mono τ hτ) hτ0

/-- On a preconnected set `I ⊆ ℝ`, any two strictly increasing `n`-tuples in `I` give the same
nonzero sign for the discrete Wronskian of a continuous nonvanishing-Wronskian family. -/
theorem discreteWronskian_mul_pos_of_continuous {n : ℕ} {I : Set ℝ} (hI : IsPreconnected I)
    {u : Fin n → ℝ → ℝ} (hu_cont : ∀ j, ContinuousOn (u j) I)
    (hW : ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) → StrictMono t → discreteWronskian u t ≠ 0)
    {s t : Fin n → ℝ} (hs : ∀ i, s i ∈ I) (hsm : StrictMono s)
    (ht : ∀ i, t i ∈ I) (htm : StrictMono t) :
    0 < discreteWronskian u s * discreteWronskian u t := by
  rcases lt_or_gt_of_ne (hW s hs hsm) with hs_neg | hs_pos <;>
    rcases lt_or_gt_of_ne (hW t ht htm) with ht_neg | ht_pos
  · exact mul_pos_of_neg_of_neg hs_neg ht_neg
  · exact (discreteWronskian_not_neg_pos hI hu_cont hW hs hsm ht htm hs_neg ht_pos).elim
  · exact (discreteWronskian_not_neg_pos hI hu_cont hW ht htm hs hsm ht_neg hs_pos).elim
  · exact mul_pos hs_pos ht_pos

/-- **Constant-sign theorem** for discrete Wronskians: on any preconnected set `I ⊆ ℝ`, a
continuous family whose discrete Wronskian never vanishes on strictly increasing `n`-tuples has a
fixed sign `σ ∈ {1, -1}` across all strictly increasing `n`-tuples in `I`. -/
theorem discreteWronskian_constant_sign_of_continuous {n : ℕ} {I : Set ℝ} (hI : IsPreconnected I)
    {u : Fin n → ℝ → ℝ} (hu_cont : ∀ j, ContinuousOn (u j) I)
    (hW : ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) → StrictMono t → discreteWronskian u t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t : Fin n → ℝ, (∀ i, t i ∈ I) → StrictMono t → 0 < σ * discreteWronskian u t := by
  by_cases hex : ∃ s : Fin n → ℝ, (∀ i, s i ∈ I) ∧ StrictMono s
  · obtain ⟨s, hs, hsm⟩ := hex
    let σ : ℝ := if 0 < discreteWronskian u s then 1 else -1
    refine ⟨σ, by by_cases h : 0 < discreteWronskian u s <;> simp [σ, h], fun t ht htm ↦ ?_⟩
    have hmul := discreteWronskian_mul_pos_of_continuous hI hu_cont hW hs hsm ht htm
    by_cases hspos : 0 < discreteWronskian u s
    · simp only [σ, hspos, ↓reduceIte, one_mul]; exact pos_of_mul_pos_right hmul hspos.le
    · have hsneg := lt_of_le_of_ne (not_lt.mp hspos) (hW s hs hsm)
      simp only [σ, hspos, ↓reduceIte, neg_mul, one_mul, neg_pos]
      exact neg_of_mul_pos_right hmul hsneg.le
  · refine ⟨1, Or.inl rfl, fun t ht htm ↦ (hex ⟨t, ht, htm⟩).elim⟩

end GaugeAndComp

/-! ### 4. Simple-Zero Realization and Open-Cone Perturbation -/

section SimpleZeros

/-- Exact interpolation at strictly increasing nodes `x : Fin n → ℝ` in `S` when
`discreteWronskian u x ≠ 0`. -/
theorem exists_eval_eq_of_discreteWronskian_ne_zero {n : ℕ} {u : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (hx : discreteWronskian u x ≠ 0) (y : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∀ i : Fin n, ∑ j : Fin n, c j * u j (x i) = y i := by
  let M : Matrix (Fin n) (Fin n) ℝ := discreteWronskianMatrix u x
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa [discreteWronskian_def] using hx)
  refine ⟨M⁻¹ *ᵥ y, fun i ↦ ?_⟩
  have hi := congrFun (by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec] :
      M *ᵥ (M⁻¹ *ᵥ y) = y) i
  simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hi

private lemma exists_alternating_ball_of_discreteWronskian_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → ℝ → ℝ} {x : Fin n → ℝ} (hxW : discreteWronskian u x ≠ 0)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    ∃ (c : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ ∀ d ∈ Metric.ball c δ,
      d ≠ 0 ∧ ∀ i : Fin n, 0 < ε i * (∑ j : Fin n, d j * u j (x i)) := by
  obtain ⟨c, hc⟩ := exists_eval_eq_of_discreteWronskian_ne_zero hxW ε
  let U : Set (Fin n → ℝ) :=
    ⋂ i ∈ (Finset.univ : Finset (Fin n)),
      (fun d : Fin n → ℝ ↦ ε i * ∑ j, d j * u j (x i)) ⁻¹' Ioi 0
  have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦ isOpen_Ioi.preimage
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      (continuous_apply j).mul continuous_const))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open c
    (mem_iInter₂.mpr fun i _ ↦ by simpa [hc i, ← sq] using sq_pos_of_ne_zero (hε i))
  refine ⟨c, δ, hδ, fun d hd ↦ ?_⟩
  have hpos : ∀ i : Fin n, 0 < ε i * ∑ j, d j * u j (x i) := fun i ↦
    mem_iInter₂.mp (hball hd) i (Finset.mem_univ i)
  exact ⟨fun hd0 ↦ by have h0 := hpos ⟨0, hn⟩; simp [hd0] at h0, hpos⟩

/-- **Open-ball alternating-sign realization**: under `HasNonvanishingDiscreteWronskiansOn u S`
and `n ≥ 1`, for any strictly increasing `x : Fin n → ℝ` in `S` and nonzero sign vector
`ε : Fin n → ℝ`, there is an open ball `Metric.ball c δ` (`δ > 0`) of coefficients `d` such that
`d ≠ 0` and `ε i * (∑ j, d j * u j (x i)) > 0` for all `i`. -/
theorem exists_alternating_signs_of_hasNonvanishingDiscreteWronskians {n : ℕ} (hn : 1 ≤ n)
    {u : Fin n → ℝ → ℝ} {S : Set ℝ} (hu : HasNonvanishingDiscreteWronskiansOn u S)
    {x : Fin n → ℝ} (hxS : ∀ i, x i ∈ S) (hxm : StrictMono x)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    ∃ (c : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ ∀ d ∈ Metric.ball c δ,
      d ≠ 0 ∧ ∀ i : Fin n, 0 < ε i * (∑ j : Fin n, d j * u j (x i)) :=
  exists_alternating_ball_of_discreteWronskian_ne_zero hn (hu n le_rfl x hxS hxm) hε

private lemma exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hneg : f a * f b < 0) : ∃ z ∈ Ioo a b, f z = 0 := by
  have h0_mem : (0 : ℝ) ∈ uIcc (f a) (f b) := by
    rcases mul_neg_iff.mp hneg with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · rw [uIcc_of_ge (hR.le.trans hL.le)]; exact ⟨hR.le, hL.le⟩
    · rw [uIcc_of_le (hL.le.trans hR.le)]; exact ⟨hL.le, hR.le⟩
  obtain ⟨z, hz_cc, hz0⟩ := intermediate_value_uIcc (uIcc_of_le hab.le ▸ hf) h0_mem
  rw [uIcc_of_le hab.le] at hz_cc
  refine ⟨z, ⟨lt_of_le_of_ne hz_cc.1 fun h ↦ ?_, lt_of_le_of_ne hz_cc.2 fun h ↦ ?_⟩, hz0⟩ <;>
    [rw [h, hz0, zero_mul] at hneg; rw [← h, hz0, mul_zero] at hneg] <;> exact lt_irrefl 0 hneg

/-- **Open-ball zero realization for continuous T-systems**: on `(a, b)` (`a < b`), a continuous
T-system of order `n ≥ 1` admits an open ball `Metric.ball c δ` (`δ > 0`) such that every
`d ∈ Metric.ball c δ` is nonzero and `∑ j, d j * u j` has exact `n - 1` zeros in `(a, b)`. -/
theorem exists_simple_zeros_ball_of_isTSystemOn {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    {u : Fin n → ℝ → ℝ} (hu_cont : ∀ j, ContinuousOn (u j) (Ioo a b))
    (hu : IsTSystemOn u (Ioo a b)) :
    ∃ (c : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ ∀ d ∈ Metric.ball c δ, d ≠ 0 ∧
      ∃ z : Fin (n - 1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo a b) ∧
        (∀ i, ∑ j, d j * u j (z i) = 0) ∧
        (∀ t ∈ Ioo a b, (∑ j, d j * u j t = 0) → ∃ i, z i = t) := by
  let x : Fin n → ℝ := fun i ↦ a + ((i.val + 1 : ℝ) / (n + 1 : ℝ)) * (b - a)
  have hx_mem : ∀ i : Fin n, x i ∈ Ioo a b := fun i ↦ by
    have h1 : (0 : ℝ) < (i.val + 1 : ℝ) / (n + 1 : ℝ) := by positivity
    have h2 : (i.val + 1 : ℝ) / (n + 1 : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ i.isLt)
    exact ⟨by nlinarith [sub_pos.mpr hab], by nlinarith [sub_pos.mpr hab]⟩
  have hxm : StrictMono x := fun i j hij ↦ by
    have hlt : (i.val + 1 : ℝ) / (n + 1 : ℝ) < (j.val + 1 : ℝ) / (n + 1 : ℝ) := by
      gcongr; exact_mod_cast hij
    dsimp only [x]; nlinarith [sub_pos.mpr hab]
  let ε : Fin n → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  obtain ⟨c, δ, hδ, hball⟩ := exists_alternating_ball_of_discreteWronskian_ne_zero hn
    (isTSystemOn_iff_discreteWronskian_ne_zero.mp hu x hx_mem hxm) (ε := ε)
    fun i ↦ pow_ne_zero _ (by norm_num)
  refine ⟨c, δ, hδ, fun d hd ↦ ?_⟩
  obtain ⟨hd0, halt⟩ := hball d hd
  let f : ℝ → ℝ := fun t ↦ ∑ j : Fin n, d j * u j t
  have hf_cont : ContinuousOn f (Ioo a b) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hu_cont j)
  have hroot_step : ∀ i : Fin (n - 1),
      ∃ z ∈ Ioo (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩), f z = 0 := fun i ↦ by
    have ha := halt ⟨i.val, by omega⟩
    have hb := halt ⟨i.val + 1, by omega⟩
    dsimp only [ε] at ha hb
    rw [pow_succ, mul_neg_one, neg_mul] at hb
    exact exists_root_Ioo_of_mul_neg (hxm (Fin.mk_lt_mk.mpr (by omega)))
      (hf_cont.mono (Icc_subset_Ioo (hx_mem _).1 (hx_mem _).2))
      (by nlinarith [sq_pos_of_ne_zero (pow_ne_zero i.val (by norm_num : (-1 : ℝ) ≠ 0))])
  choose z hz_oo hz0 using hroot_step
  have hzm : StrictMono z := fun i j hij ↦ by
    have hle : x ⟨i.val + 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ :=
      hxm.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij)))
    linarith [(hz_oo i).2, (hz_oo j).1]
  have hz_mem : ∀ i, z i ∈ Ioo a b := fun i ↦
    Ioo_subset_Ioo (hx_mem _).1.le (hx_mem _).2.le (hz_oo i)
  refine ⟨hd0, z, hzm, hz_mem, hz0, fun t ht hft ↦ ?_⟩
  by_contra hno; push Not at hno
  let Z : Finset ℝ := insert t (Finset.univ.image z)
  have ht_not : t ∉ Finset.univ.image z := fun h ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hno i hi
  have hZ_card : Z.card = n := by
    rw [Finset.card_insert_of_notMem ht_not, Finset.card_image_of_injective _ hzm.injective,
      Finset.card_fin]; omega
  have hlt := hu d hd0 Z (fun y hy ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hy)).elim
      (fun h ↦ h ▸ ht) fun hy' ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'; exact hz_mem i)
    fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hft) fun hy' ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'; exact hz0 i
  omega

/-- **Open-ball simple-zero realization for nonvanishing-Wronskian systems**: on `(a, b)`
(`a < b`), if `u : Fin n → ℝ → ℝ` (`n ≥ 1`) satisfies `HasNonvanishingWronskiansOn u (Ioo a b)`,
there is an open ball `Metric.ball c δ` (`δ > 0`) of nonzero coefficient vectors `d` for which
`f_d := ∑ j, d j * u j` has `n - 1` strictly increasing simple zeros (`deriv f_d (z i) ≠ 0`) in
`(a, b)`, and no other zeros in `(a, b)`. -/
theorem exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) :
    ∃ (c : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ ∀ d ∈ Metric.ball c δ, d ≠ 0 ∧
      ∃ z : Fin (n - 1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo a b) ∧
        (∀ i, ∑ j, d j * u j (z i) = 0) ∧
        (∀ i, deriv (fun t ↦ ∑ j, d j * u j t) (z i) ≠ 0) ∧
        (∀ t ∈ Ioo a b, (∑ j, d j * u j t = 0) → ∃ i, z i = t) := by
  obtain ⟨c, δ, hδ, hball⟩ := exists_simple_zeros_ball_of_isTSystemOn hn hab
    (fun j x hx ↦ (hu.1 j x hx).continuousAt.continuousWithinAt) hu.isCTSystemOn.isTSystemOn
  refine ⟨c, δ, hδ, fun d hd ↦ ?_⟩
  obtain ⟨hd0, z, hzm, hz_mem, hz0, hz_all⟩ := hball d hd
  refine ⟨hd0, z, hzm, hz_mem, hz0, fun i₀ hdrv ↦ ?_, hz_all⟩
  let Z : Finset ℝ := Finset.univ.image z
  let m : ℝ → ℕ := fun t ↦ if t = z i₀ then 2 else 1
  have hbound := hu.sum_zero_multiplicity_le hd0 (Z := Z) (fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact hz_mem i) m
    fun y hy j hj ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hi : z i = z i₀
      · simp only [m, hi, ↓reduceIte] at hj; interval_cases j
        · simpa [iteratedDeriv_zero] using hz0 i
        · simpa [iteratedDeriv_one, hi] using hdrv
      · simp only [m, hi, ↓reduceIte, Nat.lt_one_iff] at hj; subst hj
        simpa [iteratedDeriv_zero] using hz0 i
  have hi0 := i₀.isLt
  have hz₀_mem : z i₀ ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
  have hsum : ∑ y ∈ Z, m y = n := by
    rw [← Finset.add_sum_erase _ _ hz₀_mem,
      Finset.sum_congr rfl (g := fun _ ↦ 1) fun y hy ↦ by simp [m, (Finset.mem_erase.mp hy).1],
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hz₀_mem,
      Finset.card_image_of_injective _ hzm.injective, Finset.card_fin]
    simp only [m, ↓reduceIte]; omega
  omega

/-- For any `k < n`, a nonvanishing-Wronskian tuple on `(a, b)` (`a < b`) admits a nonzero linear
combination with exact `k` strictly increasing simple zeros in `(a, b)`. -/
theorem exists_card_simple_zeros_of_hasNonvanishingWronskiansOn {n k : ℕ} (hk : k < n) {a b : ℝ}
    (hab : a < b) {u : Fin n → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo a b)) :
    ∃ d : Fin n → ℝ, d ≠ 0 ∧
      ∃ z : Fin k → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo a b) ∧
        (∀ i, ∑ j, d j * u j (z i) = 0) ∧
        (∀ i, deriv (fun t ↦ ∑ j, d j * u j t) (z i) ≠ 0) ∧
        (∀ t ∈ Ioo a b, (∑ j, d j * u j t = 0) → ∃ i, z i = t) := by
  obtain ⟨c, _, hδ, hball⟩ := exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (Nat.succ_pos k) hab (hu.take (Nat.succ_le_of_lt hk))
  obtain ⟨hc0, z, hzm, hz_mem, hz0, hdrv, hz_all⟩ := hball c (Metric.mem_ball_self hδ)
  let d : Fin n → ℝ := fun j ↦ if h : j.val < k + 1 then c ⟨j.val, h⟩ else 0
  have hd_eq : ∀ j : Fin (k + 1), d ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = c j := fun j ↦ by
    dsimp only [d]; split_ifs with h <;> [rfl; exact absurd j.isLt h]
  have hd_zero : ∀ j : Fin n, ¬ j.val < k + 1 → d j = 0 := fun j hj ↦ by
    dsimp only [d]; split_ifs; rfl
  have hd0 : d ≠ 0 := fun h0 ↦ hc0 (funext fun j ↦ by
    rw [← hd_eq j, congrFun h0 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩]; rfl)
  have hsum : ∀ t, ∑ j : Fin n, d j * u j t =
      ∑ j : Fin (k + 1), c j * u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ t := fun t ↦ by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin n ↦ j.val < k + 1)
      (Finset.filter_subset _ _) fun j _ hj ↦ by
        rw [hd_zero j fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩), zero_mul]]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          j.isLt⟩,
        rfl⟩)
      fun j hj ↦ by rw [← hd_eq ⟨j.val, (Finset.mem_filter.mp hj).2⟩]
  exact ⟨d, hd0, z, hzm, hz_mem, fun i ↦ by rw [hsum]; exact hz0 i,
    fun i ↦ by rw [show (fun t ↦ ∑ j, d j * u j t) = _ from funext hsum]; exact hdrv i,
    fun t ht hft ↦ hz_all t ht (by rw [← hsum]; exact hft)⟩

private lemma exists_mem_open_avoiding_linear {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (hA : ∀ k ∈ s, A k ≠ 0) {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : ∃ d ∈ U, ∀ k ∈ s, A k d ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨c, hc⟩ := hU_ne; exact ⟨c, hc, fun _ hk ↦ (Finset.notMem_empty _ hk).elim⟩
  | insert k s _ ih =>
    let V : Set (Fin n → ℝ) := U ∩ ⋂ l ∈ s, (A l) ⁻¹' {0}ᶜ
    have hV_open : IsOpen V := hU_open.inter (isOpen_biInter_finset fun l _ ↦
      isOpen_compl_singleton.preimage (LinearMap.continuous_of_finiteDimensional (A l)))
    obtain ⟨d, hdU, hds⟩ := ih fun l hl ↦ hA l (Finset.mem_insert_of_mem hl)
    by_cases hkd : A k d ≠ 0
    · exact ⟨d, hdU, fun l hl ↦ (Finset.mem_insert.mp hl).elim (fun h ↦ h ▸ hkd) (hds l)⟩
    · push Not at hkd
      obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, A k w ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA k (Finset.mem_insert_self k s) (LinearMap.ext hall)
      have hdV : d + (0 : ℝ) • w ∈ V := by
        rw [zero_smul, add_zero]; exact ⟨hdU, mem_iInter₂.mpr fun l hl ↦ by simp [hds l hl]⟩
      have hcont : Continuous fun t : ℝ ↦ d + t • w :=
        continuous_const.add (continuous_id.smul continuous_const)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hcont.tendsto 0).eventually (hV_open.mem_nhds hdV))
      have hmem := hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      refine ⟨d + (r / 2) • w, hmem.1, fun l hl ↦ (Finset.mem_insert.mp hl).elim
        (fun h ↦ by
          subst h; rw [map_add, map_smul, hkd, zero_add, smul_eq_mul]
          exact mul_ne_zero (half_pos hr).ne' hw)
        (fun hl' ↦ mem_iInter₂.mp hmem.2 l hl')⟩

/-- **Simple-zero realization avoiding finite linear constraints**: under
`HasNonvanishingWronskiansOn` on `(a, b)` (`a < b`, `n ≥ 1`), for any finite family of nonzero
linear functionals `A : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ`, there exists `d ≠ 0` avoiding every `ker (A k)`
(`k ∈ s`) while realizing `n - 1` strictly increasing simple zeros in `(a, b)`. -/
theorem exists_simple_zeros_avoiding_linear_of_hasNonvanishingWronskiansOn {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (hab : a < b) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) {ι : Type*} (s : Finset ι)
    (A : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (hA : ∀ k ∈ s, A k ≠ 0) :
    ∃ d : Fin n → ℝ, d ≠ 0 ∧ (∀ k ∈ s, A k d ≠ 0) ∧
      ∃ z : Fin (n - 1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo a b) ∧
        (∀ i, ∑ j, d j * u j (z i) = 0) ∧
        (∀ i, deriv (fun t ↦ ∑ j, d j * u j t) (z i) ≠ 0) ∧
        (∀ t ∈ Ioo a b, (∑ j, d j * u j t = 0) → ∃ i, z i = t) := by
  obtain ⟨c, δ, hδ, hball⟩ := exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn hn hab hu
  obtain ⟨d, hd_mem, hdA⟩ := exists_mem_open_avoiding_linear s A hA Metric.isOpen_ball
    ⟨c, Metric.mem_ball_self hδ⟩
  obtain ⟨hd0, z, hz⟩ := hball d hd_mem; exact ⟨d, hd0, hdA, z, hz⟩

/-- **Simple-zero realization with all coefficients nonzero**: under `HasNonvanishingWronskiansOn`
on `(a, b)` (`a < b`, `n ≥ 1`), there exists `d : Fin n → ℝ` with `∀ j, d j ≠ 0` whose linear
combination realizes `n - 1` strictly increasing simple zeros in `(a, b)`. -/
theorem exists_simple_zeros_all_coeff_ne_zero_of_hasNonvanishingWronskiansOn {n : ℕ}
    (hn : 1 ≤ n) {a b : ℝ} (hab : a < b) {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) :
    ∃ d : Fin n → ℝ, (∀ j, d j ≠ 0) ∧
      ∃ z : Fin (n - 1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo a b) ∧
        (∀ i, ∑ j, d j * u j (z i) = 0) ∧
        (∀ i, deriv (fun t ↦ ∑ j, d j * u j t) (z i) ≠ 0) ∧
        (∀ t ∈ Ioo a b, (∑ j, d j * u j t = 0) → ∃ i, z i = t) := by
  obtain ⟨d, _, hdA, z, hz⟩ := exists_simple_zeros_avoiding_linear_of_hasNonvanishingWronskiansOn
    hn hab hu Finset.univ (fun j : Fin n ↦ LinearMap.proj j)
    fun j _ h0 ↦ by have := LinearMap.congr_fun h0 (fun _ ↦ 1); simp at this
  exact ⟨d, fun j ↦ hdA j (Finset.mem_univ j), z, hz⟩

end SimpleZeros

/-! ### 5. Monomial, Exponential, and Sharpness Witnesses -/

section Witnesses

/-- The monomial tuple `j ↦ (x ↦ x ^ j)` on `Fin n` has smooth Wronskian `∏ i : Fin n, i!`
everywhere. -/
theorem smoothWronskian_monomial (n : ℕ) (x : ℝ) :
    smoothWronskian (fun (j : Fin n) (t : ℝ) ↦ t ^ j.val) x =
        ∏ i : Fin n, (i.val.factorial : ℝ) := by
  have htri : (smoothWronskianMatrix (fun (j : Fin n) (t : ℝ) ↦ t ^ j.val) x).IsUpperTriangular :=
    fun i j hij ↦ by
      rw [smoothWronskianMatrix_apply]
      change iteratedDeriv (i : ℕ) (fun t : ℝ ↦ t ^ (j : ℕ)) x = 0
      rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (show j.val < i.val from hij),
        Nat.cast_zero, zero_mul]
  rw [smoothWronskian_def, Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [smoothWronskianMatrix_apply]
  change iteratedDeriv (i : ℕ) (fun t : ℝ ↦ t ^ (i : ℕ)) x = (i.val.factorial : ℝ)
  rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]

/-- The monomial tuple `j ↦ (x ↦ x ^ j)` is an ECT system on `Set.univ`. -/
theorem isECTSystemOn_monomial (n : ℕ) :
    IsECTSystemOn (fun (j : Fin n) (x : ℝ) ↦ x ^ j.val) Set.univ := by
  refine ⟨fun i x _ ↦ contDiffAt_id.pow i.val, fun k hk x _ ↦ ?_⟩
  change 0 < smoothWronskian (fun (i : Fin k) (t : ℝ) ↦ t ^ i.val) x
  rw [smoothWronskian_monomial]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)

/-- The monomial tuple `j ↦ (x ↦ x ^ j)` is a Complete Chebyshev (CT-)system on `Set.univ`. -/
theorem isCTSystemOn_monomial (n : ℕ) :
    IsCTSystemOn (fun (j : Fin n) (x : ℝ) ↦ x ^ j.val) Set.univ :=
  (isECTSystemOn_monomial n).hasNonvanishingWronskiansOn.isCTSystemOn_of_convex
    isOpen_univ convex_univ

/-- The monomial tuple `j ↦ (x ↦ x ^ j)` has nonvanishing discrete Wronskians on `Set.univ`. -/
theorem hasNonvanishingDiscreteWronskiansOn_monomial (n : ℕ) :
    HasNonvanishingDiscreteWronskiansOn (fun (j : Fin n) (x : ℝ) ↦ x ^ j.val) Set.univ :=
  isCTSystemOn_iff_hasNonvanishingDiscreteWronskiansOn.mp (isCTSystemOn_monomial n)

/-- Every exponential tuple `j ↦ (x ↦ Real.exp (μ j * x))` with `StrictMono μ` is a CT-system on
`Set.univ`. -/
theorem isCTSystemOn_exp {n : ℕ} {μ : Fin n → ℝ} (hμ : StrictMono μ) :
    IsCTSystemOn (fun j x ↦ Real.exp (μ j * x)) Set.univ :=
  (isECTSystemOn_exp hμ Set.univ).hasNonvanishingWronskiansOn.isCTSystemOn_of_convex
    isOpen_univ convex_univ

/-- Sharpness witness: `nonECTWitnessTuple` (`(1 - 2x, x, x^2)`) IS a T-system on `(0, 1)`... -/
theorem isTSystemOn_nonECTWitnessTuple_Ioo :
    IsTSystemOn nonECTWitnessTuple (Ioo 0 1) := by
  intro c hc Z _ hzero
  let d : Fin 3 → ℝ := ![c 0, c 1 - 2 * c 0, c 2]
  have hd : d ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by
    have h0' := congrFun h0 0; have h1' := congrFun h0 1; have h2' := congrFun h0 2
    fin_cases i <;> simp [d] at h0' h1' h2' ⊢ <;> linarith)
  refine (isCTSystemOn_monomial 3).isTSystemOn d hd Z (subset_univ _) fun x hx ↦ ?_
  have hx0 := hzero x hx; rw [Fin.sum_univ_three] at hx0 ⊢
  simp only [d, Fin.isValue, nonECTWitnessTuple_zero, nonECTWitnessTuple_one,
    nonECTWitnessTuple_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two] at hx0 ⊢
  linarith

/-- ...yet `nonECTWitnessTuple` fails `IsCTSystemOn` on `(0, 1)` because its first element
`1 - 2x` vanishes at `1 / 2 ∈ (0, 1)`. -/
theorem not_isCTSystemOn_nonECTWitnessTuple_Ioo :
    ¬ IsCTSystemOn nonECTWitnessTuple (Ioo 0 1) := fun h ↦ by
  have h1 := h 1 (by omega) ![1] (by intro h0; simpa using congrFun h0 0) {1 / 2}
    (by simp [Ioo]; norm_num) fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; simp [nonECTWitnessTuple_zero]
  simp at h1

/-- Non-T-system witness: `(1, cos x)` is NOT a T-system on `(0, 2π)` (as `cos x` vanishes at
both `π / 2` and `3 * π / 2`). -/
theorem not_isTSystemOn_one_cos_Ioo :
    ¬ IsTSystemOn ![fun _ : ℝ ↦ (1 : ℝ), Real.cos] (Ioo 0 (2 * Real.pi)) := fun h ↦ by
  have hlt := h ![0, 1] (fun h0 ↦ by have := congrFun h0 1; simp at this)
    {Real.pi / 2, 3 * Real.pi / 2} (fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp
      · simp [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add])
  rw [Finset.card_pair (by linarith [Real.pi_pos])] at hlt; omega

end Witnesses

end Real
