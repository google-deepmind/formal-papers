module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Univariate Sobolev Embeddings, Hypercube Mixed Partials, and Mixed-`H^2` Norms

Univariate `H^1([a, b]) ↪ L^∞([a, b])` pointwise embedding and `H^2([a, b])` inner products and
orthonormality, closed hypercubes `[a, b]^d` with Fubini slice/product integration and bridges to
open boxes `PeriodicBox.boxDomain`, coordinatewise mixed partial derivatives of order in
`{0, 1, 2}^d` with separable product factorization, dominating mixed-smoothness norms
`H^2_mix([a, b]^d)`, and explicit orthonormal and non-orthonormal univariate polynomial witnesses on
`[0, 1]`, proved under standard Lean axioms.

## Main declarations

* `MixedBox.sobolev1DConst`, `MixedBox.sobolev1DConst_pos`,
  `MixedBox.sq_le_sobolev1DConst_mul_integral_Icc`, `MixedBox.univariateIterDeriv`,
  `MixedBox.univariateIterDeriv_comp_of_le_one`, `MixedBox.continuous_univariateIterDeriv`,
  `MixedBox.h2InnerOn`, `MixedBox.h2InnerOn_comm`, `MixedBox.h2NormSqOn`,
  `MixedBox.h2NormSqOn_nonneg`, `MixedBox.IsH2OrthonormalOn`, `MixedBox.IsH2OrthonormalOn.lt`,
  `MixedBox.IsH2OrthonormalOn.contDiff`, `MixedBox.IsH2OrthonormalOn.h2InnerOn_eq`.
* `MixedBox.closedBox`, `MixedBox.isCompact_closedBox`, `MixedBox.isClosed_closedBox`,
  `MixedBox.measurableSet_closedBox`, `MixedBox.nonempty_closedBox`,
  `MixedBox.periodicBoxDomain_subset_closedBox`,
  `MixedBox.closure_periodicBoxDomain_eq_closedBox`,
  `MixedBox.interior_closedBox_eq_periodicBoxDomain`,
  `MixedBox.volume_closedBox_eq_periodicBoxDomain`, `MixedBox.setIntegral_closedBox_zero`,
  `MixedBox.integrableOn_prod_of_closedBox_succ`, `MixedBox.setIntegral_closedBox_succ`,
  `MixedBox.integral_closedBox_prod`, `MixedBox.mixedPartialAux`, `MixedBox.mixedPartial`,
  `MixedBox.mixedPartial_zero`, `MixedBox.mixedPartial_single_one`,
  `MixedBox.mixedPartial_sum_mul_prod`, `MixedBox.mixedPartial_sum_mul_prod_of_le_one`,
  `MixedBox.mixedPartial_prod`, `MixedBox.mixedPartial_prod_of_le_one`,
  `MixedBox.mixedH2NormSq`, `MixedBox.mixedH2NormSq_nonneg`.
* `MixedBox.isH2OrthonormalOn_unitAffinePair`, `MixedBox.exists_isH2OrthonormalOn_fin_two`,
  `MixedBox.exists_not_isH2OrthonormalOn_fin_two`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace MixedBox

open MeasureTheory

/-! ### 1. Univariate `H^1([a, b]) ↪ L^∞([a, b])` embedding and `H^2([a, b])` orthonormality -/

section Univariate

/-- Univariate squared `H^1([a, b]) ↪ L^∞([a, b])` Sobolev embedding constant
`2 / (b - a) + 2 * (b - a)`. -/
noncomputable def sobolev1DConst (a b : ℝ) : ℝ := 2 / (b - a) + 2 * (b - a)

/-- Definitional expansion of `MixedBox.sobolev1DConst`. -/
theorem sobolev1DConst_def (a b : ℝ) : sobolev1DConst a b = 2 / (b - a) + 2 * (b - a) := by rfl

@[simp, grind =] theorem sobolev1DConst_apply (a b : ℝ) :
    sobolev1DConst a b = 2 / (b - a) + 2 * (b - a) := by rfl

/-- Strict positivity of `MixedBox.sobolev1DConst` on nondegenerate intervals `a < b`. -/
theorem sobolev1DConst_pos {a b : ℝ} (hab : a < b) : 0 < sobolev1DConst a b := by
  rw [sobolev1DConst_def]; have hba : 0 < b - a := sub_pos.mpr hab; positivity

private lemma setIntegral_Icc_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Set.Icc a b, c = (b - a) * c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const, smul_eq_mul]

private lemma abs_sub_le_integral_abs_deriv_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x - f y| ≤ ∫ t in Set.Icc a b, |deriv f t| := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hint_abs : IntegrableOn (fun t ↦ |deriv f t|) (Set.Icc a b) volume :=
    hdf_cont.abs.continuousOn.integrableOn_compact isCompact_Icc
  have hle : ∀ {u v : ℝ}, u ≤ v → u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      |f v - f u| ≤ ∫ t in Set.Icc a b, |deriv f t| := fun {u v} huv hu hv ↦ by
    have hftc : ∫ t in u..v, deriv f t = f v - f u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hf.differentiable one_ne_zero t).hasDerivAt)
        (hdf_cont.intervalIntegrable u v)
    rw [← hftc, intervalIntegral.integral_of_le huv, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [Real.norm_eq_abs]
    exact setIntegral_mono_set hint_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun t ht ↦ ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩)
  rcases le_total y x with hyx | hxy
  · exact hle hyx hy hx
  · rw [abs_sub_comm]; exact hle hxy hx hy

/-- **Univariate `H^1([a, b]) ↪ L^∞([a, b])` Sobolev embedding**: for `a < b`, `f ∈ C^1(ℝ)`, and
`x ∈ [a, b]`, `(f x)^2 ≤ sobolev1DConst a b * ∫ t in [a, b], ((f t)^2 + (deriv f t)^2)`. -/
theorem sq_le_sobolev1DConst_mul_integral_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (f x) ^ 2 ≤ sobolev1DConst a b * ∫ t in Set.Icc a b, ((f t) ^ 2 + (deriv f t) ^ 2) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hint_f2 : IntegrableOn (fun t ↦ (f t) ^ 2) (Set.Icc a b) volume :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hint_df2 : IntegrableOn (fun t ↦ (deriv f t) ^ 2) (Set.Icc a b) volume :=
    (hdf_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hint_abs : IntegrableOn (fun t ↦ |deriv f t|) (Set.Icc a b) volume :=
    hdf_cont.abs.continuousOn.integrableOn_compact isCompact_Icc
  set I₁ : ℝ := ∫ t in Set.Icc a b, |deriv f t|
  set I₀ : ℝ := ∫ t in Set.Icc a b, (f t) ^ 2
  set I₂ : ℝ := ∫ t in Set.Icc a b, (deriv f t) ^ 2
  have hvol_lt : volume (Set.Icc a b) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ ↦ c) (Set.Icc a b) volume := fun _ ↦
    integrableOn_const (hs := hvol_lt.ne)
  have hcs : I₁ ^ 2 ≤ (b - a) * I₂ := by
    set avg : ℝ := I₁ / (b - a)
    have hnonneg : 0 ≤ ∫ t in Set.Icc a b, (|deriv f t| - avg) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (|deriv f t| - avg) ^ 2) =
        fun t ↦ ((deriv f t) ^ 2 - 2 * avg * |deriv f t|) + avg ^ 2 := by
      ext t; linear_combination sq_abs (deriv f t)
    have hint_diff : Integrable (fun t ↦ (deriv f t) ^ 2 - 2 * avg * |deriv f t|)
        (volume.restrict (Set.Icc a b)) := Integrable.sub hint_df2 (hint_abs.const_mul _)
    rw [hexp, integral_add (f := fun t ↦ (deriv f t) ^ 2 - 2 * avg * |deriv f t|)
        (g := fun _ ↦ avg ^ 2) hint_diff (hconst_int _),
      integral_sub (f := fun t ↦ (deriv f t) ^ 2) (g := fun t ↦ 2 * avg * |deriv f t|)
        hint_df2 (hint_abs.const_mul _),
      integral_const_mul, setIntegral_Icc_const hab.le] at hnonneg
    have hid : I₂ - 2 * avg * I₁ + (b - a) * avg ^ 2 = I₂ - I₁ ^ 2 / (b - a) := by
      simp only [avg]; field_simp [hL.ne']; ring
    rw [hid, sub_nonneg, div_le_iff₀ hL] at hnonneg; linarith
  have hpt : ∀ y ∈ Set.Icc a b, (f x) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (b - a) * I₂ := fun y hy ↦ by
    have habs : |f x| ≤ |f y| + I₁ := by
      calc |f x| = |(f x - f y) + f y| := by ring_nf
        _ ≤ |f x - f y| + |f y| := abs_add_le _ _
        _ ≤ |f y| + I₁ := by linarith [abs_sub_le_integral_abs_deriv_Icc hf hx hy]
    have hsq : (f x) ^ 2 ≤ (|f y| + I₁) ^ 2 := by
      rw [← sq_abs (f x)]; exact sq_le_sq' (by linarith [abs_nonneg (f x)]) habs
    have hfy : |f y| ^ 2 = (f y) ^ 2 := sq_abs (f y)
    nlinarith [sq_nonneg (|f y| - I₁)]
  have hint_rhs : IntegrableOn (fun y ↦ 2 * (f y) ^ 2 + 2 * (b - a) * I₂) (Set.Icc a b) volume :=
    Integrable.add (hint_f2.const_mul 2) (hconst_int _)
  have hint_ineq := setIntegral_mono_on (hconst_int _) hint_rhs measurableSet_Icc hpt
  rw [setIntegral_Icc_const hab.le,
    integral_add (f := fun y ↦ 2 * (f y) ^ 2) (g := fun _ ↦ 2 * (b - a) * I₂)
      (hint_f2.const_mul 2) (hconst_int _),
    integral_const_mul, setIntegral_Icc_const hab.le] at hint_ineq
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  rw [sobolev1DConst_def, integral_add (f := fun t ↦ (f t) ^ 2) (g := fun t ↦ (deriv f t) ^ 2)
    hint_f2 hint_df2]
  have hdiv : (f x) ^ 2 ≤ (2 / (b - a)) * I₀ + 2 * (b - a) * I₂ := by
    apply le_of_mul_le_mul_left _ hL
    refine hint_ineq.trans_eq ?_
    change 2 * I₀ + (b - a) * (2 * (b - a) * I₂) = _
    field_simp [hL.ne']
  have hpos1 : 0 < 2 / (b - a) := div_pos zero_lt_two hL
  nlinarith

/-- Univariate iterated derivative operator of order `k ∈ {0, 1, 2}`: `0 ↦ f`, `1 ↦ deriv f`,
`2 ↦ deriv (deriv f)`. -/
noncomputable def univariateIterDeriv : Fin 3 → (ℝ → ℝ) → ℝ → ℝ
  | ⟨0, _⟩, f => f
  | ⟨1, _⟩, f => deriv f
  | ⟨2, _⟩, f => deriv (deriv f)

/-- Definitional expansion of `MixedBox.univariateIterDeriv`. -/
theorem univariateIterDeriv_def (k : Fin 3) (f : ℝ → ℝ) :
    univariateIterDeriv k f =
      match k with | ⟨0, _⟩ => f | ⟨1, _⟩ => deriv f | ⟨2, _⟩ => deriv (deriv f) := by
  cases k with | mk v hv => interval_cases v <;> rfl

@[simp, grind =] theorem univariateIterDeriv_zero (f : ℝ → ℝ) :
    univariateIterDeriv 0 f = f := by rfl

@[simp, grind =] theorem univariateIterDeriv_one (f : ℝ → ℝ) :
    univariateIterDeriv 1 f = deriv f := by rfl

@[simp, grind =] theorem univariateIterDeriv_two (f : ℝ → ℝ) :
    univariateIterDeriv 2 f = deriv (deriv f) := by rfl

/-- Composition of `MixedBox.univariateIterDeriv` of orders `b ∈ {0, 1}` and `e ≤ 1` adds
their orders. -/
theorem univariateIterDeriv_comp_of_le_one (b : Fin 2) {e : Fin 3} (he : e.val ≤ 1) (f : ℝ → ℝ) :
    univariateIterDeriv ⟨b.val, by omega⟩ (univariateIterDeriv e f) =
      univariateIterDeriv ⟨b.val + e.val, by omega⟩ f := by
  rcases b with ⟨bv, hbv⟩; rcases e with ⟨ev, hev⟩
  interval_cases bv <;> interval_cases ev <;> rfl

private lemma contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2

/-- Continuity of `MixedBox.univariateIterDeriv k f` whenever `f ∈ C^k(ℝ)`. -/
theorem continuous_univariateIterDeriv (k : Fin 3) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (k.val : ℕ) f) : Continuous (univariateIterDeriv k f) := by
  rcases k with ⟨v, hv⟩; interval_cases v
  · exact hf.continuous
  · exact (show ContDiff ℝ 1 f by simpa using hf).continuous_deriv_one
  · exact (contDiff_one_deriv_of_contDiff_two (by simpa using hf)).continuous_deriv_one

private lemma univariateIterDeriv_sum_const_mul {ι : Type*} [Fintype ι] (k : Fin 3)
    (c : ι → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ m, k.val = 0 ∨ ContDiff ℝ (k.val : ℕ) (f m)) (z : ℝ) :
    univariateIterDeriv k (fun t ↦ ∑ m : ι, c m * f m t) z =
      ∑ m : ι, c m * univariateIterDeriv k (f m) z := by
  rcases k with ⟨v, hv⟩; interval_cases v
  · rfl
  · refine (HasDerivAt.fun_sum fun m _ ↦ (?_ : HasDerivAt (f m) _ z).const_mul (c m)).deriv
    rcases hf m with h0 | hm; · simp at h0
    exact ((show ContDiff ℝ 1 (f m) by simpa using hm).differentiable one_ne_zero z).hasDerivAt
  · have h2 : ∀ m, ContDiff ℝ 2 (f m) := fun m ↦ by
      rcases hf m with h0 | hm; · simp at h0
      simpa using hm
    have hfirst : deriv (fun t ↦ ∑ m : ι, c m * f m t) =
        fun u ↦ ∑ m : ι, c m * deriv (f m) u := by
      ext u; exact (HasDerivAt.fun_sum fun m _ ↦
        (((h2 m).differentiable (by simp) u).hasDerivAt).const_mul (c m)).deriv
    change deriv (deriv (fun t ↦ ∑ m : ι, c m * f m t)) z = ∑ m : ι, c m * deriv (deriv (f m)) z
    rw [hfirst]
    exact (HasDerivAt.fun_sum fun m _ ↦
      (((h2 m).differentiable_deriv_two z).hasDerivAt).const_mul (c m)).deriv

/-- Univariate `H^2([a, b])` inner product
`∑ k : Fin 3, ∫ t in Set.Icc a b, univariateIterDeriv k f t * univariateIterDeriv k g t`. -/
noncomputable def h2InnerOn (a b : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin 3, ∫ t in Set.Icc a b, univariateIterDeriv k f t * univariateIterDeriv k g t

/-- Definitional expansion of `MixedBox.h2InnerOn`. -/
theorem h2InnerOn_def (a b : ℝ) (f g : ℝ → ℝ) :
    h2InnerOn a b f g =
      ∑ k : Fin 3, ∫ t in Set.Icc a b, univariateIterDeriv k f t * univariateIterDeriv k g t := by
  rfl

/-- Symmetry of the univariate `H^2([a, b])` inner product `MixedBox.h2InnerOn`. -/
theorem h2InnerOn_comm (a b : ℝ) (f g : ℝ → ℝ) : h2InnerOn a b f g = h2InnerOn a b g f := by
  exact Finset.sum_congr rfl fun _ _ ↦
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _

/-- Squared univariate `H^2([a, b])` norm `h2InnerOn a b f f`. -/
noncomputable def h2NormSqOn (a b : ℝ) (f : ℝ → ℝ) : ℝ := h2InnerOn a b f f

/-- Definitional expansion of `MixedBox.h2NormSqOn`. -/
theorem h2NormSqOn_def (a b : ℝ) (f : ℝ → ℝ) : h2NormSqOn a b f = h2InnerOn a b f f := by rfl

@[simp, grind =] theorem h2NormSqOn_apply (a b : ℝ) (f : ℝ → ℝ) :
    h2NormSqOn a b f = h2InnerOn a b f f := by rfl

/-- Nonnegativity of the squared univariate `H^2([a, b])` norm `MixedBox.h2NormSqOn`. -/
theorem h2NormSqOn_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ h2NormSqOn a b f := by
  rw [h2NormSqOn_def, h2InnerOn_def]
  exact Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ mul_self_nonneg _

/-- Orthonormality of a finite univariate family `φ : Fin n → ℝ → ℝ` in `H^2([a, b])`: `a < b`,
every `φ s` belongs to `C^2(ℝ)`, and `h2InnerOn a b (φ s) (φ t) = δ_{s, t}`. -/
def IsH2OrthonormalOn {n : ℕ} (a b : ℝ) (φ : Fin n → ℝ → ℝ) : Prop :=
  a < b ∧ (∀ s, ContDiff ℝ 2 (φ s)) ∧ ∀ s t, h2InnerOn a b (φ s) (φ t) = if s = t then 1 else 0

/-- Definitional expansion of `MixedBox.IsH2OrthonormalOn`. -/
theorem isH2OrthonormalOn_def {n : ℕ} (a b : ℝ) (φ : Fin n → ℝ → ℝ) :
    IsH2OrthonormalOn a b φ = (a < b ∧ (∀ s, ContDiff ℝ 2 (φ s)) ∧
      ∀ s t, h2InnerOn a b (φ s) (φ t) = if s = t then 1 else 0) := by rfl

@[simp, grind =] theorem isH2OrthonormalOn_iff {n : ℕ} {a b : ℝ} {φ : Fin n → ℝ → ℝ} :
    IsH2OrthonormalOn a b φ ↔ a < b ∧ (∀ s, ContDiff ℝ 2 (φ s)) ∧
      ∀ s t, h2InnerOn a b (φ s) (φ t) = if s = t then 1 else 0 := by rfl

/-- An `H^2([a, b])`-orthonormal family lives on a nondegenerate interval `a < b`. -/
theorem IsH2OrthonormalOn.lt {n : ℕ} {a b : ℝ} {φ : Fin n → ℝ → ℝ}
    (h : IsH2OrthonormalOn a b φ) : a < b := by exact h.1

/-- Every member of an `H^2([a, b])`-orthonormal family belongs to `C^2(ℝ)`. -/
theorem IsH2OrthonormalOn.contDiff {n : ℕ} {a b : ℝ} {φ : Fin n → ℝ → ℝ}
    (h : IsH2OrthonormalOn a b φ) (s : Fin n) : ContDiff ℝ 2 (φ s) := by exact h.2.1 s

/-- Kronecker-delta `H^2([a, b])` inner product identity for `MixedBox.IsH2OrthonormalOn`. -/
theorem IsH2OrthonormalOn.h2InnerOn_eq {n : ℕ} {a b : ℝ} {φ : Fin n → ℝ → ℝ}
    (h : IsH2OrthonormalOn a b φ) (s t : Fin n) :
    h2InnerOn a b (φ s) (φ t) = if s = t then 1 else 0 := by exact h.2.2 s t

end Univariate

/-! ### 2. Hypercubes `[a, b]^d`, mixed partial derivatives, and mixed-`H^2` norm -/

section MixedPartialsAndBox

/-- Closed `d`-dimensional hypercube `[a, b]^d = Set.pi Set.univ (fun _ ↦ Set.Icc a b)`. -/
def closedBox (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc a b)

/-- Definitional expansion of `MixedBox.closedBox`. -/
theorem closedBox_def (d : ℕ) (a b : ℝ) :
    closedBox d a b = Set.pi Set.univ (fun _ ↦ Set.Icc a b) := by rfl

@[simp, grind =] theorem mem_closedBox_iff {d : ℕ} {a b : ℝ} {x : Fin d → ℝ} :
    x ∈ closedBox d a b ↔ ∀ p : Fin d, x p ∈ Set.Icc a b := by
  simp only [closedBox_def, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Compactness of the closed hypercube `MixedBox.closedBox d a b`. -/
theorem isCompact_closedBox (d : ℕ) (a b : ℝ) : IsCompact (closedBox d a b) := by
  rw [closedBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closedness of the closed hypercube `MixedBox.closedBox d a b`. -/
theorem isClosed_closedBox (d : ℕ) (a b : ℝ) : IsClosed (closedBox d a b) :=
  (isCompact_closedBox d a b).isClosed

/-- Measurability of `MixedBox.closedBox d a b`. -/
theorem measurableSet_closedBox (d : ℕ) (a b : ℝ) : MeasurableSet (closedBox d a b) :=
  (isCompact_closedBox d a b).measurableSet

/-- Nonemptiness of `MixedBox.closedBox d a b` whenever `a ≤ b`. -/
theorem nonempty_closedBox (d : ℕ) {a b : ℝ} (hab : a ≤ b) : (closedBox d a b).Nonempty :=
  ⟨fun _ ↦ a, mem_closedBox_iff.mpr fun _ ↦ ⟨le_rfl, hab⟩⟩

/-- The open hypercube `PeriodicBox.boxDomain (fun _ ↦ a) (fun _ ↦ b)` is contained in
`MixedBox.closedBox d a b`. -/
theorem periodicBoxDomain_subset_closedBox (d : ℕ) (a b : ℝ) :
    PeriodicBox.boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b) ⊆ closedBox d a b :=
  fun _ hx ↦ mem_closedBox_iff.mpr fun p ↦
    Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.mp hx p)

/-- For `a < b`, the topological closure of the open hypercube
`PeriodicBox.boxDomain (fun _ ↦ a) (fun _ ↦ b)` equals `MixedBox.closedBox d a b`. -/
theorem closure_periodicBoxDomain_eq_closedBox (d : ℕ) {a b : ℝ} (hab : a < b) :
    closure (PeriodicBox.boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b)) = closedBox d a b := by
  rw [PeriodicBox.boxDomain_def, closedBox_def, closure_pi_set]
  simp_rw [closure_Ioo hab.ne]

/-- The topological interior of `MixedBox.closedBox d a b` equals the open hypercube
`PeriodicBox.boxDomain (fun _ ↦ a) (fun _ ↦ b)`. -/
theorem interior_closedBox_eq_periodicBoxDomain (d : ℕ) (a b : ℝ) :
    interior (closedBox d a b) = PeriodicBox.boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b) := by
  rw [closedBox_def, PeriodicBox.boxDomain_def, interior_pi_set Set.finite_univ]
  simp_rw [interior_Icc]

/-- The Lebesgue measure of `MixedBox.closedBox d a b` coincides with that of the open hypercube
`PeriodicBox.boxDomain (fun _ ↦ a) (fun _ ↦ b)`. -/
theorem volume_closedBox_eq_periodicBoxDomain (d : ℕ) (a b : ℝ) :
    volume (closedBox d a b) = volume (PeriodicBox.boxDomain (fun _ : Fin d ↦ a) (fun _ ↦ b)) := by
  rw [closedBox_def, PeriodicBox.boxDomain_def, volume_pi_pi, volume_pi_pi]
  simp_rw [Real.volume_Icc, Real.volume_Ioo]

/-- Integration over the zero-dimensional hypercube `MixedBox.closedBox 0 a b` evaluates at its
unique point. -/
theorem setIntegral_closedBox_zero (a b : ℝ) (G : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    ∫ y in closedBox 0 a b, G y = G x := by
  have huniv : closedBox 0 a b = Set.univ := by ext y; simp
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ ↦ Set.univ) by ext; simp,
      volume_pi_pi]; simp
  rw [huniv, setIntegral_univ, show G = fun _ ↦ G x from funext fun y ↦
    congr_arg G (Subsingleton.elim y x), integral_const]
  simp [Measure.real, hvol]

/-- Splitting coordinate `0` off `MixedBox.closedBox (d + 1) a b` preserves integrability on
`Set.Icc a b ×ˢ MixedBox.closedBox d a b`. -/
theorem integrableOn_prod_of_closedBox_succ {d : ℕ} {a b : ℝ} {G : (Fin (d + 1) → ℝ) → ℝ}
    (hG : IntegrableOn G (closedBox (d + 1) a b) volume) :
    IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ G (Fin.cons p.1 p.2))
      (Set.Icc a b ×ˢ closedBox d a b) (volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' (Set.Icc a b ×ˢ closedBox d a b) = closedBox (d + 1) a b := by
    ext x; simp only [e, Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, mem_closedBox_iff]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
  rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding, hpre]
  exact hG.congr_fun (fun x _ ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_apply])
    (measurableSet_closedBox (d + 1) a b)

/-- Fubini iterated integral decomposition over `MixedBox.closedBox (d + 1) a b` along
coordinate `0`. -/
theorem setIntegral_closedBox_succ {d : ℕ} {a b : ℝ} {G : (Fin (d + 1) → ℝ) → ℝ}
    (hG : IntegrableOn G (closedBox (d + 1) a b) volume) :
    ∫ x in closedBox (d + 1) a b, G x =
      ∫ t in Set.Icc a b, ∫ y in closedBox d a b, G (Fin.cons t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' (Set.Icc a b ×ˢ closedBox d a b) = closedBox (d + 1) a b := by
    ext x; simp only [e, Set.mem_preimage, Set.mem_prod, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, mem_closedBox_iff]
    exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
  have heq : ∫ x in closedBox (d + 1) a b, G x =
      ∫ p in Set.Icc a b ×ˢ closedBox d a b, G (Fin.cons p.1 p.2) ∂(volume.prod volume) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin d → ℝ) ↦ G (Fin.cons p.1 p.2)) (Set.Icc a b ×ˢ closedBox d a b)]
    exact setIntegral_congr_fun (by rw [hpre]; exact measurableSet_closedBox (d + 1) a b)
      fun x _ ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  rw [heq, setIntegral_prod _ (integrableOn_prod_of_closedBox_succ hG)]

private lemma continuousOn_prod_apply {d : ℕ} {a b : ℝ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ p, ContinuousOn (f p) (Set.Icc a b)) :
    ContinuousOn (fun x : Fin d → ℝ ↦ ∏ p : Fin d, f p (x p)) (closedBox d a b) := by
  have hmem : ∀ s : Finset (Fin d),
      ContinuousOn (fun x : Fin d → ℝ ↦ ∏ p ∈ s, f p (x p)) (closedBox d a b) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | insert p s hp ih =>
      simp_rw [Finset.prod_insert hp]
      exact ((hf p).comp (continuous_apply p).continuousOn
        fun x hx ↦ (mem_closedBox_iff.mp hx) p).mul ih
  exact hmem Finset.univ

/-- Fubini factorization of the integral of a continuous separable product over
`MixedBox.closedBox d a b`. -/
theorem integral_closedBox_prod :
    ∀ {d : ℕ} {a b : ℝ} {f : Fin d → ℝ → ℝ}, (∀ p, ContinuousOn (f p) (Set.Icc a b)) →
      ∫ x in closedBox d a b, (∏ p : Fin d, f p (x p)) = ∏ p : Fin d, ∫ t in Set.Icc a b, f p t
  | 0, a, b, _, _ => by rw [setIntegral_closedBox_zero a b _ Fin.elim0]; simp
  | d + 1, a, b, f, hf => by
    rw [setIntegral_closedBox_succ
        ((continuousOn_prod_apply hf).integrableOn_compact (isCompact_closedBox (d + 1) a b)),
      Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, integral_const_mul]
    rw [integral_mul_const, integral_closedBox_prod (fun p ↦ hf p.succ)]

/-- Prefix coordinatewise mixed partial derivative operator applying
`univariateIterDeriv (α ⟨j, _⟩)` across coordinates `0 ≤ j < k`. -/
noncomputable def mixedPartialAux {d : ℕ} :
    (k : ℕ) → k ≤ d → (Fin d → Fin 3) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _, v => v
  | k + 1, hk, α, v => fun x ↦ univariateIterDeriv (α ⟨k, hk⟩)
      (fun t ↦ mixedPartialAux k (Nat.le_of_succ_le hk) α v (Function.update x ⟨k, hk⟩ t))
      (x ⟨k, hk⟩)

@[simp, grind =] theorem mixedPartialAux_zero {d : ℕ} (h₀ : 0 ≤ d) (α : Fin d → Fin 3)
    (v : (Fin d → ℝ) → ℝ) : mixedPartialAux 0 h₀ α v = v := by rfl

@[simp, grind =] theorem mixedPartialAux_succ {d : ℕ} (k : ℕ) (hk : k + 1 ≤ d) (α : Fin d → Fin 3)
    (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mixedPartialAux (k + 1) hk α v x = univariateIterDeriv (α ⟨k, hk⟩)
      (fun t ↦ mixedPartialAux k (Nat.le_of_succ_le hk) α v (Function.update x ⟨k, hk⟩ t))
      (x ⟨k, hk⟩) := by rfl

/-- Coordinatewise mixed partial derivative `∂^α v` on `ℝ^d` for multi-indices `α : Fin d → Fin 3`.
-/
noncomputable def mixedPartial {d : ℕ} (α : Fin d → Fin 3) (v : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ := mixedPartialAux d le_rfl α v

/-- Definitional expansion of `MixedBox.mixedPartial`. -/
theorem mixedPartial_def {d : ℕ} (α : Fin d → Fin 3) (v : (Fin d → ℝ) → ℝ) :
    mixedPartial α v = mixedPartialAux d le_rfl α v := by rfl

@[simp, grind =] theorem mixedPartial_zero {d : ℕ} (v : (Fin d → ℝ) → ℝ) :
    mixedPartial (0 : Fin d → Fin 3) v = v := by
  have haux : ∀ (k : ℕ) (hk : k ≤ d), mixedPartialAux k hk (0 : Fin d → Fin 3) v = v :=
    fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih => ext x; simp [mixedPartialAux_succ, ih (Nat.le_of_succ_le hk)]
  exact haux d le_rfl

/-- Applying `MixedBox.mixedPartial` at unit multi-index `Pi.single k 1` extracts the partial
derivative along coordinate `k`. -/
theorem mixedPartial_single_one {d : ℕ} (k : Fin d) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    mixedPartial (Pi.single k 1) v x = deriv (fun t ↦ v (Function.update x k t)) (x k) := by
  have hle : ∀ (m : ℕ) (hm : m ≤ k.val),
      mixedPartialAux m (hm.trans k.isLt.le) (Pi.single k 1) v = v := fun m hm ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      ext y
      have hne : (⟨m, (Nat.lt_of_succ_le hm).trans k.isLt⟩ : Fin d) ≠ k := fun h ↦ by
        have hv : m = k.val := congr_arg Fin.val h; omega
      simp [mixedPartialAux_succ, Pi.single_eq_of_ne hne, ih (Nat.le_of_succ_le hm)]
  have hgt : ∀ (m : ℕ) (hkm : k.val < m) (hm : m ≤ d) (y : Fin d → ℝ),
      mixedPartialAux m hm (Pi.single k 1) v y =
        deriv (fun t ↦ v (Function.update y k t)) (y k) := fun m hkm hm ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      intro y; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hlt
      · simp [mixedPartialAux_succ, hle k.val le_rfl]
      · have hne : (⟨m, hm⟩ : Fin d) ≠ k := fun h ↦ by
          have hv : m = k.val := congr_arg Fin.val h; omega
        simp [mixedPartialAux_succ, Pi.single_eq_of_ne hne, ih hlt (Nat.le_of_succ_le hm)]
  exact hgt d k.isLt le_rfl x

private lemma mixedPartialAux_sum_mul_prod_of_contDiff {d : ℕ} {ι : Type*} [Fintype ι]
    (α : Fin d → Fin 3) (c : ι → ℝ) (g : ι → Fin d → ℝ → ℝ)
    (hg : ∀ (m : ι) (p : Fin d), (α p).val = 0 ∨ ContDiff ℝ ((α p).val : ℕ) (g m p))
    (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) :
    mixedPartialAux k hk α (fun y ↦ ∑ m : ι, c m * ∏ p : Fin d, g m p (y p)) x =
      ∑ m : ι, c m * ∏ p : Fin d,
        if p.val < k then univariateIterDeriv (α p) (g m p) (x p) else g m p (x p) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let p₀ : Fin d := ⟨k, hk⟩
    rw [mixedPartialAux_succ]
    have hfun : (fun t ↦ mixedPartialAux k (Nat.le_of_succ_le hk) α
          (fun y ↦ ∑ m : ι, c m * ∏ p : Fin d, g m p (y p)) (Function.update x p₀ t)) =
        fun t ↦ ∑ m : ι, (c m * ∏ p ∈ Finset.univ.erase p₀,
          (if p.val < k then univariateIterDeriv (α p) (g m p) (x p) else g m p (x p))) *
            g m p₀ t := by
      ext t; rw [ih (Nat.le_of_succ_le hk) (Function.update x p₀ t)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
      simp only [p₀, Nat.lt_irrefl k, ↓reduceIte, Function.update_self]
      have herase : ∏ p ∈ Finset.univ.erase p₀,
          (if p.val < k then univariateIterDeriv (α p) (g m p) (Function.update x p₀ t p)
           else g m p (Function.update x p₀ t p)) =
          ∏ p ∈ Finset.univ.erase p₀,
            (if p.val < k then univariateIterDeriv (α p) (g m p) (x p) else g m p (x p)) :=
        Finset.prod_congr rfl fun p hp ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
      rw [herase]; ring
    rw [hfun, univariateIterDeriv_sum_const_mul (α p₀) _ (fun m ↦ g m p₀) (fun m ↦ hg m p₀) (x p₀)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    symm; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
    simp only [p₀, Nat.lt_succ_self k, ↓reduceIte]
    have herase : ∏ p ∈ Finset.univ.erase p₀,
        (if p.val < k + 1 then univariateIterDeriv (α p) (g m p) (x p) else g m p (x p)) =
        ∏ p ∈ Finset.univ.erase p₀,
          (if p.val < k then univariateIterDeriv (α p) (g m p) (x p) else g m p (x p)) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hne : p.val ≠ k := fun h ↦ (Finset.ne_of_mem_erase hp) (Fin.ext h)
        simp only [show (p.val < k + 1) ↔ (p.val < k) from ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩]
    rw [herase]; ring

/-- **Linearity and separable product factorization of `MixedBox.mixedPartial`** for finite
`C^2` tensor-product expansions. -/
theorem mixedPartial_sum_mul_prod {d : ℕ} {ι : Type*} [Fintype ι] (α : Fin d → Fin 3)
    (c : ι → ℝ) {g : ι → Fin d → ℝ → ℝ} (hg : ∀ (m : ι) (p : Fin d), ContDiff ℝ 2 (g m p))
    (x : Fin d → ℝ) :
    mixedPartial α (fun y ↦ ∑ m : ι, c m * ∏ p : Fin d, g m p (y p)) x =
      ∑ m : ι, c m * ∏ p : Fin d, univariateIterDeriv (α p) (g m p) (x p) := by
  rw [mixedPartial_def, mixedPartialAux_sum_mul_prod_of_contDiff α c g (fun m p ↦ Or.inr <|
    (hg m p).of_le (by exact_mod_cast Nat.le_of_lt_succ (α p).isLt))]
  simp only [Fin.is_lt, ↓reduceIte]

/-- **Linearity and separable product factorization of `MixedBox.mixedPartial`** for finite
`C^1` tensor-product expansions when every coordinate order satisfies `(α p).1 ≤ 1`. -/
theorem mixedPartial_sum_mul_prod_of_le_one {d : ℕ} {ι : Type*} [Fintype ι] {α : Fin d → Fin 3}
    (hα : ∀ p : Fin d, (α p).val ≤ 1) (c : ι → ℝ) {g : ι → Fin d → ℝ → ℝ}
    (hg : ∀ (m : ι) (p : Fin d), ContDiff ℝ 1 (g m p)) (x : Fin d → ℝ) :
    mixedPartial α (fun y ↦ ∑ m : ι, c m * ∏ p : Fin d, g m p (y p)) x =
      ∑ m : ι, c m * ∏ p : Fin d, univariateIterDeriv (α p) (g m p) (x p) := by
  rw [mixedPartial_def, mixedPartialAux_sum_mul_prod_of_contDiff α c g (fun m p ↦ Or.inr <|
    (hg m p).of_le (by exact_mod_cast hα p))]
  simp only [Fin.is_lt, ↓reduceIte]

/-- **Separable product factorization of `MixedBox.mixedPartial`** for `C^2` univariate
factors. -/
theorem mixedPartial_prod {d : ℕ} (α : Fin d → Fin 3) {g : Fin d → ℝ → ℝ}
    (hg : ∀ p : Fin d, ContDiff ℝ 2 (g p)) (x : Fin d → ℝ) :
    mixedPartial α (fun y ↦ ∏ p : Fin d, g p (y p)) x =
      ∏ p : Fin d, univariateIterDeriv (α p) (g p) (x p) := by
  simpa using mixedPartial_sum_mul_prod (ι := Unit) α (fun _ ↦ 1) (g := fun _ ↦ g) (fun _ ↦ hg) x

/-- **Separable product factorization of `MixedBox.mixedPartial`** for `C^1` univariate
factors when `(α p).1 ≤ 1` for all `p`. -/
theorem mixedPartial_prod_of_le_one {d : ℕ} {α : Fin d → Fin 3}
    (hα : ∀ p : Fin d, (α p).val ≤ 1) {g : Fin d → ℝ → ℝ} (hg : ∀ p : Fin d, ContDiff ℝ 1 (g p))
    (x : Fin d → ℝ) :
    mixedPartial α (fun y ↦ ∏ p : Fin d, g p (y p)) x =
      ∏ p : Fin d, univariateIterDeriv (α p) (g p) (x p) := by
  simpa using mixedPartial_sum_mul_prod_of_le_one (ι := Unit) hα (fun _ ↦ 1)
    (g := fun _ ↦ g) (fun _ ↦ hg) x

/-- Squared mixed-`H^2` Sobolev norm
`‖v‖_{H^2_mix([a, b]^d)}^2 = ∑ α : Fin d → Fin 3, ∫ x in closedBox d a b, (mixedPartial α v x)^2`.
-/
noncomputable def mixedH2NormSq {d : ℕ} (a b : ℝ) (v : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ α : Fin d → Fin 3, ∫ x in closedBox d a b, (mixedPartial α v x) ^ 2

/-- Definitional expansion of `MixedBox.mixedH2NormSq`. -/
theorem mixedH2NormSq_def {d : ℕ} (a b : ℝ) (v : (Fin d → ℝ) → ℝ) :
    mixedH2NormSq a b v =
      ∑ α : Fin d → Fin 3, ∫ x in closedBox d a b, (mixedPartial α v x) ^ 2 := by rfl

/-- Nonnegativity of `MixedBox.mixedH2NormSq`. -/
theorem mixedH2NormSq_nonneg {d : ℕ} (a b : ℝ) (v : (Fin d → ℝ) → ℝ) :
    0 ≤ mixedH2NormSq a b v := by
  rw [mixedH2NormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg (measurableSet_closedBox d a b) fun _ _ ↦ sq_nonneg _

end MixedPartialsAndBox

/-! ### 3. Univariate `H^2([0, 1])` orthonormality witnesses (`Fin 2`) -/

section Witnesses

/-- Explicit `H^2([0, 1])`-orthonormality of the affine polynomial pair `φ 0 t = 1`,
`φ 1 t = √(12 / 13) * (t - 1 / 2)`. -/
theorem isH2OrthonormalOn_unitAffinePair :
    IsH2OrthonormalOn 0 1 (fun s : Fin 2 ↦
      if s = 0 then fun _ ↦ 1 else fun t ↦ Real.sqrt (12 / 13) * (t - 1 / 2)) := by
  let φ : Fin 2 → ℝ → ℝ := fun s ↦
    if s = 0 then fun _ ↦ 1 else fun t ↦ Real.sqrt (12 / 13) * (t - 1 / 2)
  have hd0 : deriv (φ 0) = fun _ ↦ 0 := funext fun t ↦ deriv_const t (1 : ℝ)
  have hdd0 : deriv (deriv (φ 0)) = fun _ ↦ 0 := by
    rw [hd0]; exact funext fun t ↦ deriv_const t (0 : ℝ)
  have hd1 : deriv (φ 1) = fun _ ↦ Real.sqrt (12 / 13) := funext fun t ↦ by
    rw [show φ 1 = fun s ↦ Real.sqrt (12 / 13) * (s - 1 / 2) from rfl]
    exact ((((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul
      (Real.sqrt (12 / 13))).deriv).trans (mul_one _)
  have hdd1 : deriv (deriv (φ 1)) = fun _ ↦ 0 := by
    rw [hd1]; exact funext fun t ↦ deriv_const t _
  have hint_lin : ∫ t in Set.Icc (0 : ℝ) 1, (t - 1 / 2) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t - 1 / 2) ^ 2 / 2) (f' := fun t : ℝ ↦ t - 1 / 2)
        (fun t _ ↦ by
          convert (((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 2).div_const (2 : ℝ) using 1
          ring)
        ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
    norm_num
  have hint_sq : ∫ t in Set.Icc (0 : ℝ) 1, (t - 1 / 2) ^ 2 = 1 / 12 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) (f' := fun t : ℝ ↦ (t - 1 / 2) ^ 2)
        (fun t _ ↦ by
          convert (((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 3).div_const (3 : ℝ) using 1
          ring)
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1)]
    norm_num
  refine ⟨zero_lt_one, fun s ↦ by
    fin_cases s
    · exact contDiff_const
    · exact contDiff_const.mul (contDiff_id.sub contDiff_const), fun s t ↦ ?_⟩
  change h2InnerOn 0 1 (φ s) (φ t) = if s = t then 1 else 0
  have h00 : h2InnerOn 0 1 (φ 0) (φ 0) = 1 := by
    rw [h2InnerOn_def, Fin.sum_univ_three]
    simp only [univariateIterDeriv_zero, univariateIterDeriv_one, univariateIterDeriv_two]
    rw [hdd0, hd0]
    simp only [mul_zero, integral_zero, add_zero]
    rw [show (fun t : ℝ ↦ φ 0 t * φ 0 t) = fun _ ↦ (1 : ℝ) by
      ext; simp [φ], setIntegral_Icc_const zero_le_one]; norm_num
  have h01 : h2InnerOn 0 1 (φ 0) (φ 1) = 0 := by
    rw [h2InnerOn_def, Fin.sum_univ_three]
    simp only [univariateIterDeriv_zero, univariateIterDeriv_one, univariateIterDeriv_two]
    rw [hdd0, hd0]
    simp only [zero_mul, integral_zero, add_zero]
    rw [show (fun x : ℝ ↦ φ 0 x * φ 1 x) =
      fun x ↦ Real.sqrt (12 / 13) * (x - 1 / 2) by ext; simp [φ],
      integral_const_mul, hint_lin, mul_zero]
  have h11 : h2InnerOn 0 1 (φ 1) (φ 1) = 1 := by
    rw [h2InnerOn_def, Fin.sum_univ_three]
    simp only [univariateIterDeriv_zero, univariateIterDeriv_one, univariateIterDeriv_two]
    rw [hdd1, hd1]
    simp only [mul_zero, integral_zero, add_zero]
    rw [show (fun x : ℝ ↦ φ 1 x * φ 1 x) =
        fun x ↦ (Real.sqrt (12 / 13)) ^ 2 * (x - 1 / 2) ^ 2 by ext; simp [φ]; ring,
      show (fun _ : ℝ ↦ Real.sqrt (12 / 13) * Real.sqrt (12 / 13)) =
        fun _ ↦ (Real.sqrt (12 / 13)) ^ 2 by ext; ring,
      integral_const_mul, hint_sq, setIntegral_Icc_const zero_le_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 13)]
    norm_num
  fin_cases s <;> fin_cases t
  · exact h00
  · exact h01
  · rw [h2InnerOn_comm]; exact h01
  · exact h11

/-- **Positive witness**: there exists an explicit `H^2([0, 1])`-orthonormal `Fin 2` polynomial
basis. -/
theorem exists_isH2OrthonormalOn_fin_two :
    ∃ φ : Fin 2 → ℝ → ℝ, IsH2OrthonormalOn 0 1 φ :=
  ⟨_, isH2OrthonormalOn_unitAffinePair⟩

/-- **Negative witness**: there exists a `C^2` `Fin 2` family on `[0, 1]` that is not
`H^2([0, 1])`-orthonormal. -/
theorem exists_not_isH2OrthonormalOn_fin_two :
    ∃ φ : Fin 2 → ℝ → ℝ, (∀ s, ContDiff ℝ 2 (φ s)) ∧ ¬ IsH2OrthonormalOn 0 1 φ := by
  refine ⟨fun _ _ ↦ 1, fun _ ↦ contDiff_const, fun h ↦ ?_⟩
  have h01 : h2InnerOn 0 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) = 0 := by
    simpa using h.h2InnerOn_eq 0 1
  have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ deriv_const t (1 : ℝ)
  have hdd : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := by
    rw [hd]; exact funext fun t ↦ deriv_const t (0 : ℝ)
  rw [h2InnerOn_def, Fin.sum_univ_three] at h01
  simp only [univariateIterDeriv_zero, univariateIterDeriv_one, univariateIterDeriv_two] at h01
  rw [hdd, hd] at h01
  simp only [mul_one, mul_zero, add_zero, setIntegral_Icc_const (zero_le_one' ℝ)] at h01
  norm_num at h01

end Witnesses

end MixedBox
