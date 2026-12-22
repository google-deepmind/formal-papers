module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.IntervalCases

/-!
# Smooth Wronskians and Extended Complete Chebyshev (ECT) Systems

Smooth Wronskian matrices and determinants for real-valued functions, Extended Complete Chebyshev
(ECT) systems, Pólya's quotient-derivative reduction, the Karlin–Studden zero-multiplicity bound
and three-element unique simple interior zero theorem, exponential ECT systems via Vandermonde
determinants, and polynomial non-vacuity and order-sensitivity witnesses.

## Main declarations

* `Real.smoothWronskianMatrix`, `Real.smoothWronskian`: smooth Wronskian matrix and determinant,
  with symmetry, scaling, translation, dilation, and quotient-monotonicity laws.
* `Real.HasNonvanishingWronskiansOn`, `Real.IsECTSystemOn`: tuples with nonvanishing or strictly
  positive leading principal Wronskians on a set `S : Set ℝ`.
* `Real.quotientDerivSystem`, `Real.smoothWronskian_eq_pow_mul_quotientDeriv`: Pólya's
  quotient-derivative reduction for Wronskians and ECT systems.
* `Real.HasNonvanishingWronskiansOn.sum_zero_multiplicity_le`,
  `Real.HasNonvanishingWronskiansOn.card_zeros_lt`,
  `Real.HasNonvanishingWronskiansOn.linearIndependent_on_Ioo`,
  `Real.HasNonvanishingWronskiansOn.existsUnique_zero_Ioo_of_three`,
  `Real.canonicalInteriorZero`: Karlin–Studden zero-multiplicity bound, linear independence, and
  unique interior zero for three-element systems.
* `Real.smoothWronskian_exp`, `Real.isECTSystemOn_exp`, `Real.ectWitnessTuple`,
  `Real.nonECTWitnessTuple`: exponential ECT systems and polynomial non-vacuity and
  order-sensitivity witnesses.

## References

* S. R. Mane, *Solutions of inhomogeneous linear difference equations using Green's functions*,
  arXiv:2503.19231 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace Real

/-! ### 1. Smooth Wronskian Matrix, Determinant, and Quotient Monotonicity -/

section Wronskian

/-- The `n × n` smooth Wronskian matrix `(u_j^{(i)}(x))_{0 ≤ i, j < n}` at `x : ℝ`. -/
noncomputable def smoothWronskianMatrix {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (u j) x

theorem smoothWronskianMatrix_def {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) :
    smoothWronskianMatrix u x = Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (u j) x := rfl

@[simp, grind =] theorem smoothWronskianMatrix_apply {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ)
    (i j : Fin n) : smoothWronskianMatrix u x i j = iteratedDeriv (i : ℕ) (u j) x := rfl

/-- The smooth Wronskian determinant `det (smoothWronskianMatrix u x)` at `x : ℝ`. -/
noncomputable def smoothWronskian {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det (smoothWronskianMatrix u x)

theorem smoothWronskian_def {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) :
    smoothWronskian u x = Matrix.det (smoothWronskianMatrix u x) := rfl

@[grind =] theorem smoothWronskian_apply {n : ℕ} (u : Fin n → ℝ → ℝ) (x : ℝ) :
    smoothWronskian u x =
      Matrix.det (Matrix.of fun (i j : Fin n) ↦ iteratedDeriv (i : ℕ) (u j) x) := rfl

@[simp, grind =] theorem smoothWronskian_zero (u : Fin 0 → ℝ → ℝ) (x : ℝ) :
    smoothWronskian u x = 1 := by rw [smoothWronskian_def, Matrix.det_fin_zero]

@[simp, grind =] theorem smoothWronskian_one (u : Fin 1 → ℝ → ℝ) (x : ℝ) :
    smoothWronskian u x = u 0 x := by rw [smoothWronskian_def, Matrix.det_fin_one]; simp

/-- The `2 × 2` smooth Wronskian of `f` and `g` equals `f x * deriv g x - deriv f x * g x`. -/
theorem smoothWronskian_two (f g : ℝ → ℝ) (x : ℝ) :
    smoothWronskian ![f, g] x = f x * deriv g x - deriv f x * g x := by
  rw [smoothWronskian_def, Matrix.det_fin_two]; simp; ring

/-- Explicit Sarrus expansion of the `3 × 3` smooth Wronskian. -/
theorem smoothWronskian_three (u : Fin 3 → ℝ → ℝ) (x : ℝ) :
    smoothWronskian u x =
      u 0 x * deriv (u 1) x * iteratedDeriv 2 (u 2) x -
      u 0 x * deriv (u 2) x * iteratedDeriv 2 (u 1) x -
      u 1 x * deriv (u 0) x * iteratedDeriv 2 (u 2) x +
      u 1 x * deriv (u 2) x * iteratedDeriv 2 (u 0) x +
      u 2 x * deriv (u 0) x * iteratedDeriv 2 (u 1) x -
      u 2 x * deriv (u 1) x * iteratedDeriv 2 (u 0) x := by
  rw [smoothWronskian_def, Matrix.det_fin_three]; simp

/-- Permuting columns by `σ` multiplies `smoothWronskian u x` by `Equiv.Perm.sign σ`. -/
theorem smoothWronskian_comp_perm {n : ℕ} (u : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    smoothWronskian (u ∘ σ) x = Equiv.Perm.sign σ * smoothWronskian u x :=
  Matrix.det_permute' σ (smoothWronskianMatrix u x)

/-- Scaling each component `u j` by `c j : ℝ` multiplies `smoothWronskian u x` by `∏ j, c j`. -/
theorem smoothWronskian_mul_const {n : ℕ} (c : Fin n → ℝ) (u : Fin n → ℝ → ℝ) (x : ℝ) :
    smoothWronskian (fun j t ↦ c j * u j t) x = (∏ j : Fin n, c j) * smoothWronskian u x := by
  rw [smoothWronskian_def, smoothWronskian_def, show smoothWronskianMatrix (fun j t ↦ c j * u j t) x
    = Matrix.of fun i j ↦ c j * smoothWronskianMatrix u x i j by
      ext i j; simp [iteratedDeriv_const_mul_field], Matrix.det_mul_row]

/-- Negating a single component `u k` negates the smooth Wronskian. -/
theorem smoothWronskian_update_neg {n : ℕ} (u : Fin n → ℝ → ℝ) (k : Fin n) (x : ℝ) :
    smoothWronskian (Function.update u k (-u k)) x = -smoothWronskian u x := by
  classical
  let c : Fin n → ℝ := fun j ↦ if j = k then -1 else 1
  rw [show Function.update u k (-u k) = (fun j t ↦ c j * u j t) by
      ext j t; by_cases hj : j = k <;> simp [c, hj], smoothWronskian_mul_const,
    Finset.prod_eq_single k (fun j _ hj ↦ by simp [c, hj]) (fun h ↦ (h (Finset.mem_univ k)).elim)]
  simp [c]

/-- Translation invariance: shifting by `+ a` evaluates `smoothWronskian u` at `x + a`. -/
theorem smoothWronskian_comp_add {n : ℕ} (u : Fin n → ℝ → ℝ) (a x : ℝ) :
    smoothWronskian (fun j t ↦ u j (t + a)) x = smoothWronskian u (x + a) := by
  simp only [smoothWronskian_def]; congr 1; ext i j; simp only [smoothWronskianMatrix_apply]
  exact congrFun (iteratedDeriv_comp_add_const (i : ℕ) (u j) a) x

private lemma iteratedDeriv_comp_const_mul_at {k : ℕ} {f : ℝ → ℝ} {c x : ℝ}
    (hf : ContDiffAt ℝ k f (c * x)) :
    iteratedDeriv k (fun t ↦ f (c * t)) x = c ^ k * iteratedDeriv k f (c * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hev : (iteratedDeriv k fun t ↦ f (c * t)) =ᶠ[𝓝 x]
        (fun t ↦ c ^ k * iteratedDeriv k f (c * t)) := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).preimage_mem_nhds
        ((hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))).eventually (by simp))] with t ht; exact ih ht
    have hdiff_f : DifferentiableAt ℝ (iteratedDeriv k f) (c * x) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp _
        (hf.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr k.lt_succ_self))
    have hcomp : HasDerivAt (fun t ↦ iteratedDeriv k f (c * t))
        (c * iteratedDeriv (k + 1) f (c * x)) x := by
      rw [iteratedDeriv_succ, mul_comm]
      exact hdiff_f.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul c)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hcomp.const_mul (c ^ k)).deriv]; ring

/-- Dilation law: scaling the argument by `c` multiplies `smoothWronskian u (c * x)` by
`c ^ (n * (n - 1) / 2)`. -/
theorem smoothWronskian_comp_mul_left {n : ℕ} (u : Fin n → ℝ → ℝ) (c x : ℝ)
    (hu : ∀ j, ContDiffAt ℝ (n - 1 : ℕ) (u j) (c * x)) :
    smoothWronskian (fun j t ↦ u j (c * t)) x =
      c ^ (n * (n - 1) / 2) * smoothWronskian u (c * x) := by
  rw [smoothWronskian_def, smoothWronskian_def, show smoothWronskianMatrix (fun j t ↦ u j (c * t)) x
    = Matrix.of fun (i j : Fin n) ↦ c ^ (i : ℕ) * smoothWronskianMatrix u (c * x) i j by
      ext i j; simp only [smoothWronskianMatrix_apply, Matrix.of_apply]
      exact iteratedDeriv_comp_const_mul_at
        ((hu j).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt))),
    Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id]

/-- Quotient derivative identity: `(g / f)' x = smoothWronskian ![f, g] x / (f x) ^ 2`. -/
theorem deriv_div_eq_smoothWronskian {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hfx : f x ≠ 0) :
    deriv (fun t ↦ g t / f t) x = smoothWronskian ![f, g] x / (f x) ^ 2 := by
  rw [deriv_fun_div hg hf hfx, smoothWronskian_two]; ring_nf

/-- Strict increasingness of `g / f` on a convex set `D` when `f ≠ 0` on `D` and
`smoothWronskian ![f, g] > 0` on `interior D`. -/
theorem strictMonoOn_div_of_smoothWronskian_pos {D : Set ℝ} (hD : Convex ℝ D) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hg_cont : ContinuousOn g D) (hf_ne : ∀ x ∈ D, f x ≠ 0)
    (hf_diff : ∀ x ∈ interior D, DifferentiableAt ℝ f x)
    (hg_diff : ∀ x ∈ interior D, DifferentiableAt ℝ g x)
    (hW : ∀ x ∈ interior D, 0 < smoothWronskian ![f, g] x) :
    StrictMonoOn (fun t ↦ g t / f t) D :=
  strictMonoOn_of_deriv_pos hD (hg_cont.div hf_cont hf_ne) fun x hx ↦ by
    have hfx := hf_ne x (interior_subset hx)
    rw [deriv_div_eq_smoothWronskian (hf_diff x hx) (hg_diff x hx) hfx]
    exact div_pos (hW x hx) (sq_pos_of_ne_zero hfx)

/-- Strict decreasingness of `g / f` on a convex set `D` when `f ≠ 0` on `D` and
`smoothWronskian ![f, g] < 0` on `interior D`. -/
theorem strictAntiOn_div_of_smoothWronskian_neg {D : Set ℝ} (hD : Convex ℝ D) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hg_cont : ContinuousOn g D) (hf_ne : ∀ x ∈ D, f x ≠ 0)
    (hf_diff : ∀ x ∈ interior D, DifferentiableAt ℝ f x)
    (hg_diff : ∀ x ∈ interior D, DifferentiableAt ℝ g x)
    (hW : ∀ x ∈ interior D, smoothWronskian ![f, g] x < 0) :
    StrictAntiOn (fun t ↦ g t / f t) D :=
  strictAntiOn_of_deriv_neg hD (hg_cont.div hf_cont hf_ne) fun x hx ↦ by
    have hfx := hf_ne x (interior_subset hx)
    rw [deriv_div_eq_smoothWronskian (hf_diff x hx) (hg_diff x hx) hfx]
    exact div_neg_of_neg_of_pos (hW x hx) (sq_pos_of_ne_zero hfx)

end Wronskian

/-! ### 2. ECT Systems and Leading Principal Wronskians -/

section ECTDefs

/-- A tuple `u : Fin n → ℝ → ℝ` has **nonvanishing leading principal Wronskians** on `S : Set ℝ`
if every component is `C^(n - 1)` on `S` and every leading principal Wronskian of order `k ≤ n` is
nonzero on `S`. -/
def HasNonvanishingWronskiansOn {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
    ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
      smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x ≠ 0

theorem hasNonvanishingWronskiansOn_def {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) :
    HasNonvanishingWronskiansOn u S ↔
      (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
        ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
          smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x ≠ 0 := Iff.rfl

@[simp, grind =] theorem hasNonvanishingWronskiansOn_iff {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    HasNonvanishingWronskiansOn u S ↔
      (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
        ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
          smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x ≠ 0 := Iff.rfl

/-- A tuple `u : Fin n → ℝ → ℝ` is an **Extended Complete Chebyshev (ECT) system** on `S : Set ℝ`
if every component is `C^(n - 1)` on `S` and every leading principal Wronskian of order `k ≤ n` is
strictly positive on `S`. -/
def IsECTSystemOn {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
    ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
      0 < smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x

theorem isECTSystemOn_def {n : ℕ} (u : Fin n → ℝ → ℝ) (S : Set ℝ) :
    IsECTSystemOn u S ↔
      (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
        ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
          0 < smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x := Iff.rfl

@[simp, grind =] theorem isECTSystemOn_iff {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ} :
    IsECTSystemOn u S ↔
      (∀ i x, x ∈ S → ContDiffAt ℝ ((n - 1 : ℕ)) (u i) x) ∧
        ∀ (k : ℕ) (hk : k ≤ n) x, x ∈ S →
          0 < smoothWronskian (fun i : Fin k ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x := Iff.rfl

/-- Every Extended Complete Chebyshev system on `S` has nonvanishing leading principal Wronskians
on `S`. -/
theorem IsECTSystemOn.hasNonvanishingWronskiansOn {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : IsECTSystemOn u S) : HasNonvanishingWronskiansOn u S :=
  ⟨hu.1, fun k hk x hx ↦ (hu.2 k hk x hx).ne'⟩

/-- Nonvanishing leading principal Wronskians on `S` restrict to any subset `T ⊆ S`. -/
theorem HasNonvanishingWronskiansOn.mono {n : ℕ} {u : Fin n → ℝ → ℝ} {S T : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u S) (hTS : T ⊆ S) : HasNonvanishingWronskiansOn u T :=
  ⟨fun i x hx ↦ hu.1 i x (hTS hx), fun k hk x hx ↦ hu.2 k hk x (hTS hx)⟩

/-- An Extended Complete Chebyshev system on `S` restricts to any subset `T ⊆ S`. -/
theorem IsECTSystemOn.mono {n : ℕ} {u : Fin n → ℝ → ℝ} {S T : Set ℝ}
    (hu : IsECTSystemOn u S) (hTS : T ⊆ S) : IsECTSystemOn u T :=
  ⟨fun i x hx ↦ hu.1 i x (hTS hx), fun k hk x hx ↦ hu.2 k hk x (hTS hx)⟩

/-- Scaling each component `u j` by a nonzero constant `c j` preserves nonvanishing leading
principal Wronskians on `S`. -/
theorem HasNonvanishingWronskiansOn.const_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u S) {c : Fin n → ℝ} (hc : ∀ j, c j ≠ 0) :
    HasNonvanishingWronskiansOn (fun j t ↦ c j * u j t) S := by
  refine ⟨fun i x hx ↦ (contDiffAt_const (c := c i)).mul (hu.1 i x hx), fun k hk x hx ↦ ?_⟩
  change smoothWronskian (fun i : Fin k ↦ fun t ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ *
      (fun j : Fin k ↦ u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) i t) x ≠ 0
  rw [smoothWronskian_mul_const]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc _) (hu.2 k hk x hx)

/-- Scaling each component `u j` by a strictly positive constant `c j` preserves the Extended
Complete Chebyshev system property on `S`. -/
theorem IsECTSystemOn.const_mul {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : IsECTSystemOn u S) {c : Fin n → ℝ} (hc : ∀ j, 0 < c j) :
    IsECTSystemOn (fun j t ↦ c j * u j t) S := by
  refine ⟨fun i x hx ↦ (contDiffAt_const (c := c i)).mul (hu.1 i x hx), fun k hk x hx ↦ ?_⟩
  change 0 < smoothWronskian (fun i : Fin k ↦ fun t ↦ c ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ *
      (fun j : Fin k ↦ u ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) i t) x
  rw [smoothWronskian_mul_const]
  exact mul_pos (Finset.prod_pos fun i _ ↦ hc _) (hu.2 k hk x hx)

/-- Negating a single component `u k` preserves nonvanishing leading principal Wronskians on
`S`. -/
theorem HasNonvanishingWronskiansOn.update_neg {n : ℕ} {u : Fin n → ℝ → ℝ} {S : Set ℝ}
    (hu : HasNonvanishingWronskiansOn u S) (k : Fin n) :
    HasNonvanishingWronskiansOn (Function.update u k (-u k)) S := by
  let c : Fin n → ℝ := fun j ↦ if j = k then -1 else 1
  rw [show Function.update u k (-u k) = (fun j t ↦ c j * u j t) by
    ext j t; by_cases hj : j = k <;> simp [c, hj]]
  exact hu.const_mul fun j ↦ by by_cases hj : j = k <;> simp [c, hj]

end ECTDefs

/-! ### 3. Pólya Quotient-Derivative Reduction -/

section PolyaReduction

/-- The quotient-derivative reduced `n`-tuple `(quotientDerivSystem u) j = (u j.succ / u 0)'`. -/
noncomputable def quotientDerivSystem {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun j x ↦ deriv (fun t ↦ u j.succ t / u 0 t) x

theorem quotientDerivSystem_def {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) :
    quotientDerivSystem u = fun j x ↦ deriv (fun t ↦ u j.succ t / u 0 t) x := rfl

@[simp, grind =] theorem quotientDerivSystem_apply {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ)
    (j : Fin n) (x : ℝ) : quotientDerivSystem u j x = deriv (fun t ↦ u j.succ t / u 0 t) x := rfl

/-- **Pólya quotient-derivative identity**: if `u : Fin (n + 1) → ℝ → ℝ` is `C^n` at `x` with
`u 0 x ≠ 0`, then
`smoothWronskian u x = (u 0 x) ^ (n + 1) * smoothWronskian (quotientDerivSystem u) x`. -/
theorem smoothWronskian_eq_pow_mul_quotientDeriv {n : ℕ} (u : Fin (n + 1) → ℝ → ℝ) {x : ℝ}
    (hu : ∀ i, ContDiffAt ℝ n (u i) x) (h0 : u 0 x ≠ 0) :
    smoothWronskian u x = (u 0 x) ^ (n + 1) * smoothWronskian (quotientDerivSystem u) x := by
  let q : Fin (n + 1) → ℝ → ℝ := fun j t ↦ u j t / u 0 t
  have hq_cd : ∀ j, ContDiffAt ℝ n (q j) x := fun j ↦ (hu j).div (hu 0) h0
  have hu_mul : ∀ j : Fin (n + 1), u j =ᶠ[𝓝 x] (fun t ↦ q j t * u 0 t) := fun j ↦ by
    filter_upwards [(hu 0).continuousAt.eventually_ne h0] with t ht; simp [q, div_mul_cancel₀ _ ht]
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i m ↦
    if m ≤ i then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) (u 0) x else 0
  have hmat : smoothWronskianMatrix u x = L * smoothWronskianMatrix q x := by
    ext i j; rw [smoothWronskianMatrix_apply, (hu_mul j).iteratedDeriv_eq i.val]
    have hleib := iteratedDeriv_mul ((hq_cd j).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)))
      ((hu 0).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)))
    change iteratedDeriv (i : ℕ) (q j * u 0) x = _
    let term : ℕ → ℝ := fun m ↦
      (if m ≤ i.val then (i.val.choose m : ℝ) * iteratedDeriv (i.val - m) (u 0) x else 0) *
        iteratedDeriv m (q j) x
    have hmul_sum : (L * smoothWronskianMatrix q x) i j = ∑ m ∈ Finset.range (n + 1), term m := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range term (n + 1)]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [L, Matrix.of_apply, smoothWronskianMatrix_apply, term, Fin.le_def]
    rw [hleib, hmul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [term, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), ↓reduceIte]; ring
    · intro m _ hmi
      simp [term, show ¬ m ≤ i.val from fun h ↦ hmi (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))]
  have hq0 : ∀ i : Fin (n + 1), smoothWronskianMatrix q x i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    have hq0_ev : q 0 =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [(hu 0).continuousAt.eventually_ne h0] with t ht; simp [q, div_self ht]
    rw [smoothWronskianMatrix_apply, hq0_ev.iteratedDeriv_eq i.val, iteratedDeriv_const]
    by_cases hi : i = 0 <;> simp [hi]
  have hsub : (smoothWronskianMatrix q x).submatrix Fin.succ Fin.succ =
      smoothWronskianMatrix (quotientDerivSystem u) x := by
    ext i j; simp only [Matrix.submatrix_apply, smoothWronskianMatrix_apply, Fin.val_succ,
      iteratedDeriv_succ']; rfl
  rw [smoothWronskian_def, hmat, Matrix.det_mul, Matrix.det_of_isLowerTriangular L
    (fun i m him ↦ by simp [L, not_le_of_gt (show i < m from him)]),
    Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ ↦ by
      rw [hq0 i.succ, ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero i h).elim)]; ring),
    add_zero, hq0 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Fin.succAbove_zero, hsub,
    show (∏ i : Fin (n + 1), L i i) = (u 0 x) ^ (n + 1) by simp [L], ← smoothWronskian_def]; simp

private lemma smoothWronskian_prefix_polya {n k : ℕ} (hk : k ≤ n) {u : Fin (n + 1) → ℝ → ℝ}
    {x : ℝ} (hcd : ∀ i, ContDiffAt ℝ (n : ℕ) (u i) x) (h0 : u 0 x ≠ 0) :
    smoothWronskian
        (fun i : Fin (k + 1) ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)⟩) x =
      (u 0 x) ^ (k + 1) * smoothWronskian
        (fun i : Fin k ↦ quotientDerivSystem u ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) x :=
  smoothWronskian_eq_pow_mul_quotientDeriv
    (fun i : Fin (k + 1) ↦ u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)⟩)
    (fun _ ↦ (hcd _).of_le (Nat.cast_le.mpr hk)) h0

/-- `HasNonvanishingWronskiansOn` is preserved by Pólya's quotient-derivative reduction. -/
theorem HasNonvanishingWronskiansOn.quotientDerivSystem {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ}
    {S : Set ℝ} (hu : HasNonvanishingWronskiansOn u S) :
    HasNonvanishingWronskiansOn (quotientDerivSystem u) S := by
  refine ⟨fun j x hx ↦ ?_, fun k hk x hx ↦ ?_⟩
  · rcases n with _ | m
    · exact j.elim0
    · have h0 : u 0 x ≠ 0 := by simpa using hu.2 1 (Nat.succ_le_succ (Nat.zero_le (m + 1))) x hx
      have hdiv : ContDiffAt ℝ (m + 1 : ℕ) (fun t ↦ u j.succ t / u 0 t) x :=
        (hu.1 j.succ x hx).div (hu.1 0 x hx) h0
      have hdrv : ContDiffAt ℝ (m : ℕ) (deriv (fun t ↦ u j.succ t / u 0 t)) x := by
        simpa using hdiv.derivWithin (m := (m : ℕ)) (by norm_cast)
      exact hdrv
  · have h0 : u 0 x ≠ 0 := by simpa using hu.2 1 (Nat.succ_le_succ (Nat.zero_le n)) x hx
    have hW := hu.2 (k + 1) (Nat.succ_le_succ hk) x hx
    rw [smoothWronskian_prefix_polya hk (fun i ↦ hu.1 i x hx) h0] at hW
    exact right_ne_zero_of_mul hW

/-- `IsECTSystemOn` is preserved by Pólya's quotient-derivative reduction. -/
theorem IsECTSystemOn.quotientDerivSystem {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {S : Set ℝ}
    (hu : IsECTSystemOn u S) : IsECTSystemOn (quotientDerivSystem u) S := by
  refine ⟨hu.hasNonvanishingWronskiansOn.quotientDerivSystem.1, fun k hk x hx ↦ ?_⟩
  have h0 : 0 < u 0 x := by simpa using hu.2 1 (Nat.succ_le_succ (Nat.zero_le n)) x hx
  have hW := hu.2 (k + 1) (Nat.succ_le_succ hk) x hx
  rw [smoothWronskian_prefix_polya hk (fun i ↦ hu.1 i x hx) h0.ne'] at hW
  exact pos_of_mul_pos_right hW (pow_nonneg h0.le (k + 1))

end PolyaReduction

/-! ### 4. Karlin–Studden Zero-Multiplicity Bound and Three-Element Simple Zero Theorem -/

section KarlinStudden

private lemma eq_zero_of_forall_lt_iteratedDeriv_eq_zero {n : ℕ} {u : Fin n → ℝ → ℝ} {x : ℝ}
    (hu_cd : ∀ i, ContDiffAt ℝ (n - 1 : ℕ) (u i) x) (hW : smoothWronskian u x ≠ 0)
    (c : Fin n → ℝ) (hzero : ∀ j < n, iteratedDeriv j (fun t ↦ ∑ i, c i * u i t) x = 0) :
    c = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero (smoothWronskian_def u x ▸ hW) (funext fun j ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, smoothWronskianMatrix_apply, Pi.zero_apply]
  have hcomb := hzero j.val j.isLt
  rw [show (fun t ↦ ∑ i, c i * u i t) = ∑ i : Fin n, (fun t ↦ c i * u i t) by ext t; simp,
    iteratedDeriv_sum fun i _ ↦ (contDiffAt_const (c := c i)).mul
      ((hu_cd i).of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt j.isLt)))] at hcomb
  simpa [iteratedDeriv_const_mul_field, mul_comm] using hcomb

private lemma iteratedDeriv_div_vanish_of_vanish {f g : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) (hg0 : g x ≠ 0)
    (hvan : ∀ j ≤ m, iteratedDeriv j f x = 0) :
    ∀ j ≤ m, iteratedDeriv j (fun t ↦ f t / g t) x = 0 := by
  have hinv_ev : f =ᶠ[𝓝 x] (fun t ↦ (f t / g t) * g t) := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with t ht; rw [div_mul_cancel₀ _ ht]
  have hdiv_cd : ContDiffAt ℝ m (fun t ↦ f t / g t) x := hf.div hg hg0
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hf0 := hvan j hj; rw [hinv_ev.iteratedDeriv_eq j] at hf0
    change iteratedDeriv j ((fun t ↦ f t / g t) * g) x = 0 at hf0
    rw [iteratedDeriv_mul (hdiv_cd.of_le (Nat.cast_le.mpr hj)) (hg.of_le (Nat.cast_le.mpr hj)),
      Finset.sum_range_succ, Finset.sum_eq_zero] at hf0
    · simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        iteratedDeriv_zero] at hf0
      exact (mul_eq_zero.mp hf0).resolve_right hg0
    · intro k hk; have hkj : k < j := Finset.mem_range.mp hk
      rw [ih k hkj (le_trans hkj.le hj)]; ring

private lemma deriv_div_linearComb_eq {n : ℕ} {a b : ℝ} {u : Fin (n + 2) → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) (c : Fin (n + 2) → ℝ)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (fun t ↦ (∑ i, c i * u i t) / u 0 t) x =
      ∑ j : Fin (n + 1), Fin.tail c j * quotientDerivSystem u j x := by
  have hu0_ne : u 0 x ≠ 0 := by simpa using hu.2 1 (Nat.succ_le_succ (Nat.zero_le (n + 1))) x hx
  have hg_eq : (fun t ↦ (∑ i, c i * u i t) / u 0 t) = (fun t ↦ c 0 * (u 0 t / u 0 t)) +
      fun t ↦ ∑ j : Fin (n + 1), c j.succ * (u j.succ t / u 0 t) := by
    ext t; simp only [Pi.add_apply]; rw [Fin.sum_univ_succ, add_div, Finset.sum_div, mul_div_assoc]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc]
  have hev_const : (fun t ↦ c 0 * (u 0 t / u 0 t)) =ᶠ[𝓝 x] (fun _ ↦ c 0) := by
    filter_upwards [(hu.1 0 x hx).continuousAt.eventually_ne hu0_ne] with t ht; simp [div_self ht]
  have h1_le : (1 : WithTop ℕ∞) ≤ ((n + 2 - 1 : ℕ) : WithTop ℕ∞) := Nat.cast_le.mpr (by omega)
  have hdiff_q : ∀ j : Fin (n + 1), DifferentiableAt ℝ (fun t ↦ u j.succ t / u 0 t) x := fun j ↦
    (((hu.1 j.succ x hx).of_le h1_le).differentiableAt one_ne_zero).div
      (((hu.1 0 x hx).of_le h1_le).differentiableAt one_ne_zero) hu0_ne
  rw [hg_eq, deriv_add ((differentiableAt_const _).congr_of_eventuallyEq hev_const)
    (DifferentiableAt.fun_sum fun j _ ↦ (hdiff_q j).const_mul _),
    hev_const.deriv_eq, deriv_const, zero_add,
    show (fun t ↦ ∑ j : Fin (n + 1), c j.succ * (u j.succ t / u 0 t)) =
      ∑ j : Fin (n + 1), (fun t ↦ c j.succ * (u j.succ t / u 0 t)) by ext t; simp,
    deriv_sum fun j _ ↦ (hdiff_q j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [deriv_const_mul _ (hdiff_q j)]; rfl

private lemma sum_zero_multiplicity_le_aux : ∀ (n : ℕ) {a b : ℝ} (u : Fin n → ℝ → ℝ),
    HasNonvanishingWronskiansOn u (Ioo a b) →
    ∀ (c : Fin n → ℝ), c ≠ 0 → ∀ (Z : Finset ℝ), ↑Z ⊆ Ioo a b →
    ∀ (m : ℝ → ℕ), (∀ x ∈ Z, ∀ j < m x, iteratedDeriv j (fun t ↦ ∑ i, c i * u i t) x = 0) →
    ∑ x ∈ Z, m x ≤ n - 1
  | 0, _, _, _, _, c, hc0, _, _, _, _ => (hc0 (funext fun i ↦ Fin.elim0 i)).elim
  | 1, _, _, u, hu, c, hc0, Z, hZ, m, hm => by
    classical
    simp only [Nat.sub_self, Nat.le_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_; by_contra hmx
    have h0 := hm x hx 0 (Nat.pos_of_ne_zero hmx)
    simp only [iteratedDeriv_zero, Fin.sum_univ_one] at h0
    have hu0 : u 0 x ≠ 0 := by simpa using hu.2 1 le_rfl x (hZ hx)
    exact hc0 (funext fun i ↦ by fin_cases i; exact (mul_eq_zero.mp h0).resolve_right hu0)
  | n + 2, a, b, u, hu, c, hc0, Z, hZ, m, hm => by
    classical
    let Zpos : Finset ℝ := Z.filter (fun x ↦ 0 < m x)
    have hzero : ∑ x ∈ Z.filter (fun x ↦ ¬ 0 < m x), m x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    rw [show ∑ x ∈ Z, m x = ∑ x ∈ Zpos, m x by
      rw [← Finset.sum_filter_add_sum_filter_not Z (fun x ↦ 0 < m x), hzero, add_zero]]
    by_cases hZpos : Zpos.Nonempty; swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hZpos]; simp
    have hu0_ne : ∀ x ∈ Ioo a b, u 0 x ≠ 0 := fun x hx ↦ by
      simpa using hu.2 1 (Nat.succ_le_succ (Nat.zero_le (n + 1))) x hx
    by_cases hc_tail : Fin.tail c = 0
    · have hc0_ne : c 0 ≠ 0 := fun h0 ↦ hc0 (funext fun i ↦ Fin.cases h0
        (fun j ↦ by simpa [Fin.tail] using congrFun hc_tail j) i)
      obtain ⟨x₀, hx₀⟩ := hZpos; have hx₀Z := (Finset.mem_filter.mp hx₀).1
      have hvan0 := hm x₀ hx₀Z 0 (Finset.mem_filter.mp hx₀).2
      rw [iteratedDeriv_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ ↦ by
        simp [show c j.succ = 0 by simpa [Fin.tail] using congrFun hc_tail j]), add_zero] at hvan0
      exact (hc0_ne ((mul_eq_zero.mp hvan0).resolve_right (hu0_ne x₀ (hZ hx₀Z)))).elim
    · let f : ℝ → ℝ := fun t ↦ ∑ i, c i * u i t
      let g : ℝ → ℝ := fun t ↦ f t / u 0 t
      let v : Fin (n + 1) → ℝ → ℝ := quotientDerivSystem u
      have hf_cd : ∀ x ∈ Ioo a b, ContDiffAt ℝ (n + 2 - 1 : ℕ) f x := fun x hx ↦
        ContDiffAt.sum fun i _ ↦ (contDiffAt_const (c := c i)).mul (hu.1 i x hx)
      have hm_le : ∀ x ∈ Zpos, m x ≤ n + 2 := fun x hx ↦ by
        by_contra hgt; push Not at hgt; have hx_mem := hZ (Finset.mem_filter.mp hx).1
        exact hc0 (eq_zero_of_forall_lt_iteratedDeriv_eq_zero (fun i ↦ hu.1 i x hx_mem)
          (hu.2 (n + 2) le_rfl x hx_mem) c
          fun j hj ↦ hm x (Finset.mem_filter.mp hx).1 j (lt_trans hj hgt))
      have hg_van : ∀ x ∈ Zpos, ∀ j < m x - 1,
          iteratedDeriv j (fun t ↦ ∑ i : Fin (n + 1), Fin.tail c i * v i t) x = 0 := by
        intro x hx j hj; have hxZ := (Finset.mem_filter.mp hx).1; have hx_mem := hZ hxZ
        have hmx := hm_le x hx
        have hcd_le : ((m x - 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 - 1 : ℕ) : WithTop ℕ∞) :=
          Nat.cast_le.mpr (by omega)
        have hderiv_ev : deriv g =ᶠ[𝓝 x] (fun t ↦ ∑ i : Fin (n + 1), Fin.tail c i * v i t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with t ht
          exact deriv_div_linearComb_eq hu c ht
        rw [← hderiv_ev.iteratedDeriv_eq j, ← iteratedDeriv_succ']
        exact iteratedDeriv_div_vanish_of_vanish ((hf_cd x hx_mem).of_le hcd_le)
          ((hu.1 0 x hx_mem).of_le hcd_le) (hu0_ne x hx_mem)
          (fun l hl ↦ hm x hxZ l (by omega)) (j + 1) (by omega)
      let k : ℕ := Zpos.card; have hk_pos : 0 < k := Finset.card_pos.mpr hZpos
      let z : Fin k ↪o ℝ := Zpos.orderEmbOfFin rfl
      have hz_mem : ∀ i : Fin k, z i ∈ Ioo a b := fun i ↦
        hZ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Zpos rfl i)).1
      have hrolle : ∀ j : Fin (k - 1), ∃ r ∈ Ioo (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩),
          deriv g r = 0 := fun j ↦ by
        have hcont : ContinuousOn g (Icc (z ⟨j.val, by omega⟩) (z ⟨j.val + 1, by omega⟩)) :=
          fun t ht ↦ by
            have ht_oo := Icc_subset_Ioo (hz_mem _).1 (hz_mem _).2 ht
            exact ((hf_cd t ht_oo).continuousAt.div
              (hu.1 0 t ht_oo).continuousAt (hu0_ne t ht_oo)).continuousWithinAt
        have hg_z : ∀ i : Fin k, g (z i) = 0 := fun i ↦ by
          have hz_pos := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Zpos rfl i)
          have hf0 := hm (z i) hz_pos.1 0 hz_pos.2; simp only [iteratedDeriv_zero] at hf0
          simp [g, f, hf0]
        exact exists_deriv_eq_zero (z.strictMono (by simp)) hcont ((hg_z _).trans (hg_z _).symm)
      choose r hr_mem hr_deriv using hrolle
      have hr_inj : Function.Injective r :=
        StrictMono.injective fun i₁ i₂ hlt ↦ by
          have := z.monotone (show (⟨i₁.val + 1, by omega⟩ : Fin k) ≤
            ⟨i₂.val, by omega⟩ by simp; omega)
          linarith [(hr_mem i₁).2, (hr_mem i₂).1]
      let R : Finset ℝ := Finset.univ.image r
      have hR_card : R.card = k - 1 := by
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
      have hR_disj : Disjoint Zpos R := by
        rw [Finset.disjoint_left]; intro x hxZpos hxR
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxR
        obtain ⟨i, hi⟩ := (Zpos.orderIsoOfFin rfl).surjective ⟨r j, hxZpos⟩
        have hzx : z i = r j := congrArg Subtype.val hi
        rcases le_or_gt i.val j.val with hle | hgt
        · have : z i ≤ z ⟨j.val, by omega⟩ := z.monotone hle; linarith [(hr_mem j).1]
        · have : z ⟨j.val + 1, by omega⟩ ≤ z i := z.monotone (show j.val + 1 ≤ i.val by omega)
          linarith [(hr_mem j).2]
      let m' : ℝ → ℕ := fun x ↦ if x ∈ Zpos then m x - 1 else 1
      have hih := sum_zero_multiplicity_le_aux (n + 1) v hu.quotientDerivSystem
        (Fin.tail c) hc_tail (Zpos ∪ R) (fun x hx ↦ by
          rcases Finset.mem_union.mp hx with hxZ | hxR
          · exact hZ (Finset.mem_filter.mp hxZ).1
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxR
            exact Ioo_subset_Ioo (hz_mem _).1.le (hz_mem _).2.le (hr_mem j)) m' fun x hx j hj ↦ by
          by_cases hxZ : x ∈ Zpos
          · simp only [m', hxZ, ↓reduceIte] at hj; exact hg_van x hxZ j hj
          · simp only [m', hxZ, ↓reduceIte, Nat.lt_one_iff] at hj; subst hj
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hx).resolve_left hxZ)
            have hri_oo := Ioo_subset_Ioo (hz_mem _).1.le (hz_mem _).2.le (hr_mem i)
            simp only [iteratedDeriv_zero]; rw [← deriv_div_linearComb_eq hu c hri_oo, hr_deriv i]
      have hsum_Z' : ∑ x ∈ Zpos ∪ R, m' x = (∑ x ∈ Zpos, (m x - 1)) + (k - 1) := by
        rw [Finset.sum_union hR_disj]; congr 1
        · exact Finset.sum_congr rfl fun x hx ↦ by simp [m', hx]
        · rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun x hx ↦ by
            simp [m', Finset.disjoint_right.mp hR_disj hx]]; simp [hR_card]
      have hsum_rel : ∑ x ∈ Zpos, m x = (∑ x ∈ Zpos, (m x - 1)) + k := by
        rw [Finset.sum_congr rfl (g := fun x ↦ (m x - 1) + 1) fun x hx ↦ by
          have := (Finset.mem_filter.mp hx).2; omega, Finset.sum_add_distrib]; simp [k]
      omega

/-- **Karlin–Studden zero-multiplicity bound**: if `u : Fin n → ℝ → ℝ` has nonvanishing leading
principal Wronskians on `Ioo a b`, `c : Fin n → ℝ` is nonzero, and `f := fun x ↦ ∑ i, c i * u i x`
vanishes to order `m x` at each `x ∈ Z` (`Z ⊆ Ioo a b` finite), then `∑ x ∈ Z, m x ≤ n - 1`. -/
theorem HasNonvanishingWronskiansOn.sum_zero_multiplicity_le {n : ℕ} {a b : ℝ}
    {u : Fin n → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo a b))
    {c : Fin n → ℝ} (hc : c ≠ 0) {Z : Finset ℝ} (hZ : ↑Z ⊆ Ioo a b)
    (m : ℝ → ℕ) (hm : ∀ x ∈ Z, ∀ j < m x, iteratedDeriv j (fun t ↦ ∑ i, c i * u i t) x = 0) :
    ∑ x ∈ Z, m x ≤ n - 1 :=
  sum_zero_multiplicity_le_aux n u hu c hc Z hZ m hm

/-- Every nonzero linear combination of a tuple with nonvanishing leading principal Wronskians on
`Ioo a b` has strictly fewer than `n` distinct zeros in `Ioo a b`. -/
theorem HasNonvanishingWronskiansOn.card_zeros_lt {n : ℕ} {a b : ℝ} {u : Fin n → ℝ → ℝ}
    (hu : HasNonvanishingWronskiansOn u (Ioo a b)) {c : Fin n → ℝ} (hc : c ≠ 0)
    {Z : Finset ℝ} (hZ : ↑Z ⊆ Ioo a b) (hzero : ∀ x ∈ Z, (∑ i, c i * u i x) = 0) :
    Z.card < n := by
  rcases n with _ | n
  · exact (hc (funext fun i ↦ Fin.elim0 i)).elim
  · simpa [Nat.lt_succ_iff] using hu.sum_zero_multiplicity_le hc hZ (fun _ ↦ 1)
      fun x hx j hj ↦ by rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]; exact hzero x hx

/-- Any tuple `u : Fin n → ℝ → ℝ` with nonvanishing leading principal Wronskians on `Ioo a b`
(`a < b`) is `ℝ`-linearly independent via its restrictions to `Ioo a b`. -/
theorem HasNonvanishingWronskiansOn.linearIndependent_on_Ioo {n : ℕ} {a b : ℝ} (hab : a < b)
    {u : Fin n → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo a b)) :
    LinearIndependent ℝ (fun i (x : Ioo a b) ↦ u i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc_sum; by_contra hc_all
  have hc0 : c ≠ 0 := fun h0 ↦ hc_all fun i ↦ by simp [h0]
  obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.Ioo_infinite hab).exists_subset_card_eq n
  have hlt := hu.card_zeros_lt hc0 hZ_sub fun x hx ↦ by
    simpa [smul_eq_mul] using congrFun hc_sum ⟨x, hZ_sub hx⟩
  omega

/-- Canonical interior zero witness `sInf {t ∈ Ioo a b | f t = 0}` on `(a, b)`. -/
noncomputable def canonicalInteriorZero (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {t ∈ Ioo a b | f t = 0}

theorem canonicalInteriorZero_def (f : ℝ → ℝ) (a b : ℝ) :
    canonicalInteriorZero f a b = sInf {t ∈ Ioo a b | f t = 0} := rfl

/-- When `θ` is the unique zero of `f` in `Ioo a b`, `canonicalInteriorZero f a b = θ`. -/
theorem canonicalInteriorZero_eq_of_unique {f : ℝ → ℝ} {a b θ : ℝ}
    (hθ : θ ∈ Ioo a b ∧ f θ = 0) (huniq : ∀ t, t ∈ Ioo a b ∧ f t = 0 → t = θ) :
    canonicalInteriorZero f a b = θ := by
  rw [canonicalInteriorZero_def, show {t ∈ Ioo a b | f t = 0} = {θ} by
    ext t; exact ⟨fun ht ↦ huniq t ht, fun ht ↦ ht ▸ hθ⟩, csInf_singleton]

private lemma pos_Ico_of_no_zero {f : ℝ → ℝ} {a c : ℝ} (hcont : ContinuousOn f (Icc a c))
    (hfa : 0 < f a) (hno : ∀ z ∈ Ioo a c, f z ≠ 0) : ∀ t ∈ Ico a c, 0 < f t := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hfa
  · by_contra hle; push Not at hle
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hat.le
      (hcont.mono (Icc_subset_Icc_right ht.2.le)) ⟨hle, hfa.le⟩
    exact hno z ⟨lt_of_le_of_ne hz.1 fun h ↦ by linarith [h ▸ hz0], hz.2.trans_lt ht.2⟩ hz0

private lemma neg_Ioc_of_no_zero {f : ℝ → ℝ} {c b : ℝ} (hcont : ContinuousOn f (Icc c b))
    (hfb : f b < 0) (hno : ∀ z ∈ Ioo c b, f z ≠ 0) : ∀ t ∈ Ioc c b, f t < 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · exact hfb
  · by_contra hge; push Not at hge
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' htb.le
      (hcont.mono (Icc_subset_Icc_left ht.1.le)) ⟨hfb.le, hge⟩
    exact hno z ⟨ht.1.trans_le hz.1, lt_of_le_of_ne hz.2 fun h ↦ by linarith [h ▸ hz0]⟩ hz0

private lemma exists_localExtr_between_zeros {f : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hx₁₂ : x₁ < x₂)
    (hcont : ContinuousOn f (Icc a b)) (hfa : 0 < f a) (hfb : f b < 0)
    (hf1 : f x₁ = 0) (hf2 : f x₂ = 0) (huniq : ∀ z ∈ Ioo a b, f z = 0 → z = x₁ ∨ z = x₂) :
    ∃ r ∈ ({x₁, x₂} : Set ℝ), deriv f r = 0 := by
  have hpos_left := pos_Ico_of_no_zero (hcont.mono (Icc_subset_Icc_right hx₁.2.le)) hfa
    fun z hz hfz ↦ by rcases huniq z ⟨hz.1, hz.2.trans hx₁.2⟩ hfz with rfl | rfl <;> linarith [hz.2]
  have hneg_right := neg_Ioc_of_no_zero (hcont.mono (Icc_subset_Icc_left hx₂.1.le)) hfb
    fun z hz hfz ↦ by rcases huniq z ⟨hx₂.1.trans hz.1, hz.2⟩ hfz with rfl | rfl <;> linarith [hz.1]
  have hm_oo : (x₁ + x₂) / 2 ∈ Ioo x₁ x₂ := ⟨by linarith, by linarith⟩
  have hno_mid : ∀ t ∈ Ioo x₁ x₂, f t ≠ 0 := fun t ht hft ↦ by
    rcases huniq t ⟨hx₁.1.trans ht.1, ht.2.trans hx₂.2⟩ hft with rfl | rfl <;> linarith [ht.1, ht.2]
  have hcont_mid := hcont.mono (Icc_subset_Icc hx₁.1.le hx₂.2.le)
  have hsign : ∀ {s t : ℝ}, s ∈ Ioo x₁ x₂ → t ∈ Ioo x₁ x₂ → 0 ∈ uIcc (f s) (f t) → False :=
    fun hs ht h0 ↦ by
      obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc
        (hcont_mid.mono (uIcc_subset_Icc ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩)) h0
      exact hno_mid z ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) hz.1,
        lt_of_le_of_lt hz.2 (max_lt hs.2 ht.2)⟩ hz0
  rcases lt_or_gt_of_ne (hno_mid _ hm_oo) with hm_neg | hm_pos
  · refine ⟨x₂, by simp, (IsMaxOn.isLocalMax (s := Ioo x₁ b) (fun t ht ↦ ?_)
      (Ioo_mem_nhds hx₁₂ hx₂.2)).deriv_eq_zero⟩
    rcases lt_trichotomy t x₂ with hlt | rfl | hgt
    · change f t ≤ f x₂; by_contra hgt'; push Not at hgt'; rw [hf2] at hgt'
      exact hsign hm_oo ⟨ht.1, hlt⟩
        (by rw [uIcc_of_le (hm_neg.le.trans hgt'.le)]; exact ⟨hm_neg.le, hgt'.le⟩)
    · exact le_rfl
    · exact (hneg_right t ⟨hgt, ht.2.le⟩).le.trans_eq hf2.symm
  · refine ⟨x₁, by simp, (IsMinOn.isLocalMin (s := Ioo a x₂) (fun t ht ↦ ?_)
      (Ioo_mem_nhds hx₁.1 hx₁₂)).deriv_eq_zero⟩
    rcases lt_trichotomy t x₁ with hlt | rfl | hgt
    · exact hf1.le.trans (hpos_left t ⟨ht.1.le, hlt⟩).le
    · exact le_rfl
    · change f x₁ ≤ f t; by_contra hlt'; push Not at hlt'; rw [hf1] at hlt'
      exact hsign hm_oo ⟨hgt, ht.2⟩
        (by rw [uIcc_of_ge (hlt'.le.trans hm_pos.le)]; exact ⟨hlt'.le, hm_pos.le⟩)

private lemma false_of_deriv_eq_zero_and_second_pos {f : ℝ → ℝ} {a b θ : ℝ}
    (hθ_oo : θ ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hf_diff2 : DifferentiableAt ℝ (deriv f) θ)
    (hθ_eq : f θ = 0) (hdrv0 : deriv f θ = 0) (hneg : ∀ x ∈ Ioc θ b, f x < 0)
    (hpos2 : 0 < deriv (deriv f) θ) : False := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hf_diff2.hasDerivAt.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos2))
  obtain ⟨δ, hδ0, hδu, hδb⟩ : ∃ δ > 0, δ < u ∧ θ + δ ≤ b :=
    ⟨min u (b - θ) / 2, div_pos (lt_min (mem_Ioi.mp hu) (by linarith [hθ_oo.2])) two_pos,
      by linarith [min_le_left u (b - θ), mem_Ioi.mp hu],
      by linarith [min_le_right u (b - θ), hθ_oo.2]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f (show θ < θ + δ by linarith)
    (hcont.mono (Icc_subset_Icc hθ_oo.1.le hδb))
    fun y hy ↦ (hdiff y ⟨hθ_oo.1.trans hy.1, by linarith [hy.2]⟩).differentiableWithinAt
  have hξ_t : ξ - θ ∈ Ioo 0 u := ⟨sub_pos.mpr hξ.1, by linarith [hξ.2]⟩
  have hspec : 0 < (ξ - θ)⁻¹ • (deriv f (θ + (ξ - θ)) - deriv f θ) := hsub hξ_t
  rw [add_sub_cancel, hdrv0, sub_zero, smul_eq_mul] at hspec
  have hξ_pos := pos_of_mul_pos_right hspec (inv_nonneg.mpr hξ_t.1.le)
  have hslope : (f (θ + δ) - f θ) / (θ + δ - θ) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hneg (θ + δ) ⟨by linarith, hδb⟩]) (by linarith)
  linarith

private lemma deriv_lt_zero_of_sign_change_and_second_ne {f : ℝ → ℝ} {a b θ : ℝ}
    (hθ_oo : θ ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y) (hcd2 : ContDiffAt ℝ 2 f θ)
    (hθ_eq : f θ = 0) (hpos : ∀ x ∈ Ico a θ, 0 < f x) (hneg : ∀ x ∈ Ioc θ b, f x < 0)
    (hsec : deriv f θ = 0 → iteratedDeriv 2 f θ ≠ 0) : deriv f θ < 0 := by
  have hdrv_le : deriv f θ ≤ 0 := by
    refine le_of_tendsto (hdiff θ hθ_oo).hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b - θ by linarith [hθ_oo.2])] with t ht
    rw [smul_eq_mul, hθ_eq, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
      (hneg (θ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  refine lt_of_le_of_ne hdrv_le fun hdrv0 ↦ ?_
  have hf_diff2 : DifferentiableAt ℝ (deriv f) θ :=
    (by simpa using hcd2.derivWithin (m := (1 : ℕ)) (by norm_num) :
      ContDiffAt ℝ 1 (deriv f) θ).differentiableAt one_ne_zero
  have hdrv2_eq : deriv (deriv f) θ = iteratedDeriv 2 f θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rcases lt_or_gt_of_ne (hsec hdrv0) with hneg2 | hpos2
  · let g : ℝ → ℝ := fun t ↦ -f (-t)
    have hdg : deriv g = fun y ↦ deriv f (-y) := funext fun y ↦ by
      simp only [g, deriv.fun_neg, deriv_comp_neg]; ring
    have hcont_g : ContinuousOn g (Icc (-b) (-a)) := (hcont.comp continuous_neg.continuousOn
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩).neg
    refine false_of_deriv_eq_zero_and_second_pos (f := g) (a := -b) (b := -a) (θ := -θ)
      ⟨by linarith [hθ_oo.2], by linarith [hθ_oo.1]⟩ hcont_g
      (fun y hy ↦ ((hdiff (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).comp y
        differentiableAt_id.neg).neg)
      (by rw [hdg]; exact ((by simpa using hf_diff2 : DifferentiableAt ℝ (deriv f) (- -θ)).comp
        (-θ) differentiableAt_id.neg))
      (by simp [g, hθ_eq]) (by rw [hdg]; simp [hdrv0])
      (fun x hx ↦ neg_lt_zero.mpr (hpos (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)) ?_
    rw [hdg, deriv_comp_neg, neg_neg, hdrv2_eq]; linarith
  · exact false_of_deriv_eq_zero_and_second_pos hθ_oo hcont hdiff hf_diff2 hθ_eq hdrv0 hneg
      (hdrv2_eq.symm ▸ hpos2)

/-- **Three-element unique simple interior zero theorem**: if `a < b`, `u : Fin 3 → ℝ → ℝ` has
nonvanishing leading principal Wronskians on `(a, b)`, `c : Fin 3 → ℝ` is nonzero, and
`f = ∑ i, c i * u i` is continuous on `[a, b]` with `f a > 0 > f b`, then `f` has a unique zero
`θ` in `(a, b)` with `deriv f θ < 0`, `f > 0` on `[a, θ)`, and `f < 0` on `(θ, b]`. -/
theorem HasNonvanishingWronskiansOn.existsUnique_zero_Ioo_of_three {a b : ℝ} (hab : a < b)
    {u : Fin 3 → ℝ → ℝ} (hu : HasNonvanishingWronskiansOn u (Ioo a b))
    {c : Fin 3 → ℝ} (hc : c ≠ 0) (hcont : ContinuousOn (fun x ↦ ∑ i, c i * u i x) (Icc a b))
    (hfa : 0 < ∑ i, c i * u i a) (hfb : ∑ i, c i * u i b < 0) :
    ∃! θ, θ ∈ Ioo a b ∧ (∑ i, c i * u i θ) = 0 ∧
      deriv (fun x ↦ ∑ i, c i * u i x) θ < 0 ∧
      (∀ x ∈ Ico a θ, 0 < ∑ i, c i * u i x) ∧
      (∀ x ∈ Ioc θ b, ∑ i, c i * u i x < 0) := by
  let f : ℝ → ℝ := fun x ↦ ∑ i, c i * u i x
  obtain ⟨θ, hθ_cc, hθ_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hfb.le, hfa.le⟩
  have hθ_eq' : f θ = 0 := hθ_eq
  have hθ_oo : θ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hθ_cc.1 fun h ↦ by linarith [h ▸ hθ_eq'],
     lt_of_le_of_ne hθ_cc.2 fun h ↦ by linarith [h ▸ hθ_eq']⟩
  have huniq : ∀ x ∈ Ioo a b, f x = 0 → x = θ := fun x hx hfx ↦ by
    by_contra hne
    have huniq2 : ∀ z ∈ Ioo a b, f z = 0 → z = x ∨ z = θ := fun z hz hfz ↦ by
      by_contra hnot; push Not at hnot
      have hcard3 : ({x, θ, z} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hnot.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton]
      have hlt := hu.card_zeros_lt hc (Z := {x, θ, z})
        (fun t ht ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
        (fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
      omega
    obtain ⟨r, hr_mem, hdrv⟩ : ∃ r ∈ ({x, θ} : Set ℝ), deriv f r = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact exists_localExtr_between_zeros hx hθ_oo hlt hcont hfa hfb hfx hθ_eq' huniq2
      · obtain ⟨r, hr, hd⟩ := exists_localExtr_between_zeros hθ_oo hx hgt hcont hfa hfb hθ_eq' hfx
          fun z hz hfz ↦ (huniq2 z hz hfz).symm
        exact ⟨r, by simpa [or_comm] using hr, hd⟩
    let m : ℝ → ℕ := fun t ↦ if t = r then 2 else 1
    have hZ2_zero : ∀ t ∈ ({x, θ} : Finset ℝ), f t = 0 := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hfx
      · rw [Finset.mem_singleton.mp ht']; exact hθ_eq'
    have hbound := hu.sum_zero_multiplicity_le hc (Z := {x, θ})
      (fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption) m fun t ht j hj ↦ by
        by_cases htr : t = r
        · subst htr; simp only [m, ↓reduceIte] at hj; interval_cases j
          · simpa [iteratedDeriv_zero] using hZ2_zero t ht
          · simpa [iteratedDeriv_one] using hdrv
        · simp only [m, htr, ↓reduceIte, Nat.lt_one_iff] at hj; subst hj
          simpa [iteratedDeriv_zero] using hZ2_zero t ht
    have hsum3 : ∑ t ∈ ({x, θ} : Finset ℝ), m t = 3 := by
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
      rcases hr_mem with rfl | hr2
      · simp [m, Ne.symm hne]
      · rw [Set.mem_singleton_iff] at hr2; subst hr2; simp [m, hne]
    omega
  have hpos_Ico := pos_Ico_of_no_zero (hcont.mono (Icc_subset_Icc_right hθ_oo.2.le)) hfa
    fun r hr hr0 ↦ by linarith [huniq r ⟨hr.1, hr.2.trans hθ_oo.2⟩ hr0, hr.2]
  have hneg_Ioc := neg_Ioc_of_no_zero (hcont.mono (Icc_subset_Icc_left hθ_oo.1.le)) hfb
    fun r hr hr0 ↦ by linarith [huniq r ⟨hθ_oo.1.trans hr.1, hr.2⟩ hr0, hr.1]
  have hf_cd : ∀ y ∈ Ioo a b, ContDiffAt ℝ 2 f y := fun y hy ↦
    ContDiffAt.sum fun i _ ↦ (contDiffAt_const (c := c i)).mul (hu.1 i y hy)
  have hdrv_lt : deriv f θ < 0 :=
    deriv_lt_zero_of_sign_change_and_second_ne hθ_oo hcont
      (fun y hy ↦ ((hf_cd y hy).of_le (Nat.cast_le.mpr (by omega : 1 ≤ 2))).differentiableAt
        one_ne_zero)
      (hf_cd θ hθ_oo) hθ_eq' hpos_Ico hneg_Ioc fun hdrv0 hdrv2 ↦ by
        have hbound := hu.sum_zero_multiplicity_le hc (Z := {θ}) (by simpa using hθ_oo) (fun _ ↦ 3)
          fun t ht j hj ↦ by
            rw [Finset.mem_singleton.mp ht]; interval_cases j
            · simpa [iteratedDeriv_zero] using hθ_eq'
            · simpa [iteratedDeriv_one] using hdrv0
            · exact hdrv2
        simp at hbound
  exact ⟨θ, ⟨hθ_oo, hθ_eq', hdrv_lt, hpos_Ico, hneg_Ioc⟩, fun x hx ↦ huniq x hx.1 hx.2.1⟩

end KarlinStudden

/-! ### 5. Exponential ECT Systems via Vandermonde Determinants -/

section ExponentialECT

/-- Explicit smooth Wronskian of exponentials `x ↦ Real.exp (μ i * x)` via Vandermonde. -/
theorem smoothWronskian_exp {n : ℕ} (μ : Fin n → ℝ) (x : ℝ) :
    smoothWronskian (fun i t ↦ Real.exp (μ i * t)) x =
      (∏ j : Fin n, Real.exp (μ j * x)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (μ j - μ i) := by
  have hmat : smoothWronskianMatrix (fun i t ↦ Real.exp (μ i * t)) x =
      Matrix.of fun i j ↦ Real.exp (μ j * x) * (Matrix.vandermonde μ)ᵀ i j := by
    ext i j; simp only [smoothWronskianMatrix_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, iteratedDeriv_exp_const_mul]; ring
  rw [smoothWronskian_def, hmat, Matrix.det_mul_row, Matrix.det_transpose, Matrix.det_vandermonde]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Every tuple of exponentials `i ↦ (x ↦ Real.exp (μ i * x))` with `StrictMono μ` is an ECT
system on every set `S : Set ℝ`. -/
theorem isECTSystemOn_exp {n : ℕ} {μ : Fin n → ℝ} (hμ : StrictMono μ) (S : Set ℝ) :
    IsECTSystemOn (fun i x ↦ Real.exp (μ i * x)) S := by
  refine ⟨fun i x _ ↦ ((contDiffAt_const (c := μ i)).mul contDiffAt_id).exp, fun k hk x _ ↦ ?_⟩
  rw [smoothWronskian_exp]
  exact mul_pos (Finset.prod_pos fun j _ ↦ Real.exp_pos _) (Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hμ (by simpa using (Finset.mem_filter.mp hj).2)))

end ExponentialECT

/-! ### 6. Domain-Authentic Polynomial Non-Vacuity and Order-Sensitivity Witnesses -/

section Witnesses

/-- Three-function witness tuple `u^\star(x) = (x, x^2, 1 - 2x)` forming an ECT system on `(0, 1)`
with `canonicalInteriorZero (u^\star 2) 0 1 = 1 / 2`. -/
noncomputable def ectWitnessTuple : Fin 3 → ℝ → ℝ
  | 0 => fun x ↦ x
  | 1 => fun x ↦ x ^ 2
  | 2 => fun x ↦ 1 - 2 * x

@[simp, grind =] theorem ectWitnessTuple_zero (x : ℝ) : ectWitnessTuple 0 x = x := rfl

@[simp, grind =] theorem ectWitnessTuple_one (x : ℝ) : ectWitnessTuple 1 x = x ^ 2 := rfl

@[simp, grind =] theorem ectWitnessTuple_two (x : ℝ) : ectWitnessTuple 2 x = 1 - 2 * x := rfl

private lemma deriv_ectWitnessTuple_zero (x : ℝ) : deriv (ectWitnessTuple 0) x = 1 :=
  (hasDerivAt_id x).deriv

private lemma deriv_ectWitnessTuple_one (x : ℝ) : deriv (ectWitnessTuple 1) x = 2 * x :=
  (show HasDerivAt (ectWitnessTuple 1) (2 * x) x by
    simpa [ectWitnessTuple] using hasDerivAt_pow 2 x).deriv

private lemma deriv_ectWitnessTuple_two (x : ℝ) : deriv (ectWitnessTuple 2) x = -2 := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))
  have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ 2 * id y) = ectWitnessTuple 2 := rfl
  rw [hfun] at h1; exact (show HasDerivAt (ectWitnessTuple 2) (-2) x by simpa using h1).deriv

/-- `ectWitnessTuple` is an ECT system on `(0, 1)`. -/
theorem isECTSystemOn_ectWitnessTuple_Ioo : IsECTSystemOn ectWitnessTuple (Ioo 0 1) := by
  refine ⟨fun i x _ ↦ ?_, fun k hk x hx ↦ ?_⟩
  · fin_cases i
    · exact contDiffAt_id
    · exact contDiffAt_id.pow 2
    · exact contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  · interval_cases k
    · simp
    · simpa using hx.1
    · rw [show (fun i : Fin 2 ↦ ectWitnessTuple ⟨i.val, by omega⟩) =
        ![ectWitnessTuple 0, ectWitnessTuple 1] by ext i t; fin_cases i <;> rfl,
        smoothWronskian_two, ectWitnessTuple_zero, ectWitnessTuple_one,
        deriv_ectWitnessTuple_zero, deriv_ectWitnessTuple_one,
        show x * (2 * x) - 1 * x ^ 2 = x ^ 2 by ring]
      exact sq_pos_of_pos hx.1
    · rw [show (fun i : Fin 3 ↦ ectWitnessTuple ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = ectWitnessTuple
          from rfl, smoothWronskian_three,
        show iteratedDeriv 2 (ectWitnessTuple 0) x = 0 by
          rw [iteratedDeriv_succ', funext deriv_ectWitnessTuple_zero, iteratedDeriv_one,
            deriv_const],
        show iteratedDeriv 2 (ectWitnessTuple 1) x = 2 by
          rw [iteratedDeriv_succ', funext deriv_ectWitnessTuple_one, iteratedDeriv_one]; simp,
        show iteratedDeriv 2 (ectWitnessTuple 2) x = 0 by
          rw [iteratedDeriv_succ', funext deriv_ectWitnessTuple_two, iteratedDeriv_one,
            deriv_const],
        ectWitnessTuple_zero, ectWitnessTuple_one, ectWitnessTuple_two,
        deriv_ectWitnessTuple_zero, deriv_ectWitnessTuple_one, deriv_ectWitnessTuple_two]
      linarith

/-- `ectWitnessTuple` fails `IsECTSystemOn` on `[0, 1]` (order-`1` Wronskian vanishes at `0`). -/
theorem not_isECTSystemOn_ectWitnessTuple_Icc : ¬ IsECTSystemOn ectWitnessTuple (Icc 0 1) := by
  intro h; have h1 := h.2 1 (by omega) 0 (by simp); simp at h1

/-- The canonical interior zero of `ectWitnessTuple 2 = fun x ↦ 1 - 2 * x` on `(0, 1)` is `1/2`. -/
theorem canonicalInteriorZero_ectWitnessTuple :
    canonicalInteriorZero (ectWitnessTuple 2) 0 1 = 1 / 2 :=
  canonicalInteriorZero_eq_of_unique ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    fun t ht ↦ by have h := ht.2; simp only [ectWitnessTuple_two] at h; linarith

/-- Reordered witness tuple `u^\flat(x) = (1 - 2x, x, x^2)`, showing order sensitivity of the
leading principal Wronskian condition on `(0, 1)`. -/
noncomputable def nonECTWitnessTuple : Fin 3 → ℝ → ℝ
  | 0 => fun x ↦ 1 - 2 * x
  | 1 => fun x ↦ x
  | 2 => fun x ↦ x ^ 2

@[simp, grind =] theorem nonECTWitnessTuple_zero (x : ℝ) : nonECTWitnessTuple 0 x = 1 - 2 * x := rfl

@[simp, grind =] theorem nonECTWitnessTuple_one (x : ℝ) : nonECTWitnessTuple 1 x = x := rfl

@[simp, grind =] theorem nonECTWitnessTuple_two (x : ℝ) : nonECTWitnessTuple 2 x = x ^ 2 := rfl

/-- `nonECTWitnessTuple` fails `HasNonvanishingWronskiansOn` on `(0, 1)` at `1 / 2`. -/
theorem not_hasNonvanishingWronskiansOn_nonECTWitnessTuple :
    ¬ HasNonvanishingWronskiansOn nonECTWitnessTuple (Ioo 0 1) := fun h ↦ by
  simpa [smoothWronskian_one, nonECTWitnessTuple_zero] using
    h.2 1 (by omega) (1 / 2) ⟨by norm_num, by norm_num⟩

end Witnesses

end Real
