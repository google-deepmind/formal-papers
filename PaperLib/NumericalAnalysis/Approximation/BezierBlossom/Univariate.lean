module

public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-!
# Univariate Bernstein–Bézier Curves, Polar Forms (Blossoms), and Subdivision

Develops univariate Bernstein basis polynomials (factored onto `NumericalAnalysis.bezierBasis` and
`Polynomial.bernsteinPolynomial`), Bézier curves (`NumericalAnalysis.bezierEval`), their
derivatives, de Casteljau polar forms (blossoms), multiaffine expansion, symmetry, multiaffinity,
the diagonal identity, linear independence, and affine subdivision reproduction over arbitrary real
vector spaces.

## Main declarations

- `Bezier.bernsteinEval`, `Bezier.bernsteinEval_eq_eval_bernsteinPolynomial`,
  `Bezier.bernsteinEval_nonneg`, `Bezier.sum_bernsteinEval`, `Bezier.bernsteinEval_mul`,
  `Bezier.hasDerivAt_bernsteinEval_succ`, `Bezier.eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo`
- `Bezier.evalCurve`, `Bezier.evalCurve_eq_bezierEval`, `Bezier.hasDerivAt_evalCurve_succ`
- `Bezier.blossom`, `Bezier.finset_card_lt_succ`, `Bezier.blossom_eq_sum_finset`,
  `Bezier.blossom_perm`, `Bezier.blossom_update_affine`, `Bezier.blossom_const_eq_evalCurve`
- `Bezier.subdivideControl`, `Bezier.evalCurve_subdivideControl`

## References

* Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li, Ye Ji, et al., *Regularity analysis and
  verification of Coons volume mappings*, arXiv:2512.21656 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Bezier

section Univariate

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Univariate degree-`d` Bernstein basis polynomial evaluated at `t : ℝ`, factored onto
`NumericalAnalysis.bezierBasis`. -/
noncomputable def bernsteinEval (d i : ℕ) (t : ℝ) : ℝ :=
  NumericalAnalysis.bezierBasis d i t

/-- Definitional formula for `Bezier.bernsteinEval`. -/
theorem bernsteinEval_def (d i : ℕ) (t : ℝ) :
    bernsteinEval d i t = (d.choose i : ℝ) * t ^ i * (1 - t) ^ (d - i) :=
  NumericalAnalysis.bezierBasis_apply d i t

/-- Bridge linking `Bezier.bernsteinEval` to evaluation of Mathlib's
`bernsteinPolynomial`. -/
theorem bernsteinEval_eq_eval_bernsteinPolynomial (d i : ℕ) (t : ℝ) :
    bernsteinEval d i t = (bernsteinPolynomial ℝ d i).eval t :=
  congrFun (NumericalAnalysis.bezierBasis_def d i) t

@[simp, grind =]
theorem bernsteinEval_zero_degree (i : ℕ) (t : ℝ) :
    bernsteinEval 0 i t = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [bernsteinEval_def]
  | succ k => simp [bernsteinEval_def]

@[simp, grind =]
theorem bernsteinEval_at_zero (d i : ℕ) :
    bernsteinEval d i 0 = if i = 0 then 1 else 0 := by
  cases i with
  | zero => simp [bernsteinEval_def]
  | succ k => simp [bernsteinEval_def]

@[simp, grind =]
theorem bernsteinEval_at_one (d i : ℕ) :
    bernsteinEval d i 1 = if i = d then 1 else 0 := by
  rw [bernsteinEval_def, sub_self, one_pow, mul_one]
  split_ifs with h
  · subst h; simp
  · by_cases hle : i ≤ d
    · have hne : d - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle h)
      simp [zero_pow hne]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]

/-- Nonnegativity of `bernsteinEval d i t` for `t ∈ [0, 1]`. -/
theorem bernsteinEval_nonneg (d i : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernsteinEval d i t :=
  NumericalAnalysis.bezierBasis_nonneg ht0 ht1

/-- Partition of unity `∑ i : Fin (d + 1), bernsteinEval d i t = 1` for all `t : ℝ`. -/
@[simp]
theorem sum_bernsteinEval (d : ℕ) (t : ℝ) :
    ∑ i : Fin (d + 1), bernsteinEval d i t = 1 :=
  NumericalAnalysis.sum_bezierBasis d t

/-- Product identity for univariate Bernstein basis polynomials. -/
theorem bernsteinEval_mul (m n i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) (t : ℝ) :
    bernsteinEval m i t * bernsteinEval n j t =
      (((m.choose i * n.choose j : ℕ) : ℝ) / (((m + n).choose (i + j) : ℕ) : ℝ)) *
        bernsteinEval (m + n) (i + j) t := by
  simpa [bernsteinEval] using NumericalAnalysis.bezierBasis_mul_bezierBasis m n i j hi hj t

/-- Derivative of a Bernstein basis polynomial of degree `d + 1` in terms of degree-`d` Bernstein
basis polynomials:
`d/dt B_i^{d+1}(t) = (d + 1) * ((if i = 0 then 0 else B_{i-1}^d(t)) - B_i^d(t))`. -/
theorem hasDerivAt_bernsteinEval_succ (d i : ℕ) (hi : i ≤ d + 1) (t : ℝ) :
    HasDerivAt (bernsteinEval (d + 1) i)
      (((d + 1 : ℕ) : ℝ) *
        ((if i = 0 then 0 else bernsteinEval d (i - 1) t) -
          if i = d + 1 then 0 else bernsteinEval d i t)) t := by
  have _ := hi
  have h := NumericalAnalysis.hasDerivAt_bezierBasis (d + 1) i t
  simp only [Nat.add_sub_cancel] at h
  have h1 : (if i = 0 then 0 else bernsteinEval d (i - 1) t) =
      if 0 < i then NumericalAnalysis.bezierBasis d (i - 1) t else 0 := by
    cases i <;> rfl
  have h2 : (if i = d + 1 then 0 else bernsteinEval d i t) =
      NumericalAnalysis.bezierBasis d i t := by
    by_cases hid : i = d + 1
    · subst hid
      simp
    · simp [hid, bernsteinEval]
  rw [h1, h2]
  exact h

/-- Evaluate a univariate degree-`d` Bézier curve with control polygon `P : Fin (d + 1) → E` at
`t : ℝ`, factored onto `NumericalAnalysis.bezierEval`. -/
noncomputable def evalCurve (d : ℕ) (P : Fin (d + 1) → E) (t : ℝ) : E :=
  NumericalAnalysis.bezierEval d P t

/-- Definitional formula for `Bezier.evalCurve`. -/
theorem evalCurve_def (d : ℕ) (P : Fin (d + 1) → E) (t : ℝ) :
    evalCurve d P t = ∑ i : Fin (d + 1), bernsteinEval d i t • P i :=
  NumericalAnalysis.bezierEval_apply d P t

/-- Bridge identifying `Bezier.evalCurve` with `NumericalAnalysis.bezierEval`. -/
theorem evalCurve_eq_bezierEval (d : ℕ) (P : Fin (d + 1) → E) (t : ℝ) :
    evalCurve d P t = NumericalAnalysis.bezierEval d P t := by
  rw [evalCurve]

@[simp, grind =]
theorem evalCurve_at_zero (d : ℕ) (P : Fin (d + 1) → E) :
    evalCurve d P 0 = P 0 :=
  NumericalAnalysis.bezierEval_zero d P

@[simp, grind =]
theorem evalCurve_at_one (d : ℕ) (P : Fin (d + 1) → E) :
    evalCurve d P 1 = P (Fin.last d) :=
  NumericalAnalysis.bezierEval_one d P

/-- Univariate polar form (blossom) defined recursively via de Casteljau affine combinations. -/
def blossom : (d : ℕ) → (Fin (d + 1) → E) → (Fin d → ℝ) → E
  | 0, P, _ => P 0
  | d + 1, P, u =>
    blossom d (fun i ↦ (1 - u 0) • P i.castSucc + u 0 • P i.succ) (fun i ↦ u i.succ)

/-- Definitional base case of `Bezier.blossom` at degree `0`. -/
@[simp, grind =]
theorem blossom_zero (P : Fin 1 → E) (u : Fin 0 → ℝ) : blossom 0 P u = P 0 := by rfl

/-- Definitional de Casteljau recursion step of `Bezier.blossom` at degree `d + 1`. -/
theorem blossom_succ (d : ℕ) (P : Fin (d + 2) → E) (u : Fin (d + 1) → ℝ) :
    blossom (d + 1) P u =
      blossom d (fun i ↦ (1 - u 0) • P i.castSucc + u 0 • P i.succ) (fun i ↦ u i.succ) := by rfl

/-- Cardinality of any `Finset (Fin d)` is strictly less than `d + 1`. -/
theorem finset_card_lt_succ {d : ℕ} (S : Finset (Fin d)) : S.card < d + 1 :=
  Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ S)

/-- Explicit subset-weight formula for the univariate blossom:
`blossom d P u = ∑ S : Finset (Fin d), (∏ k ∈ S, u k) * (∏ k ∉ S, (1 - u k)) • P ⟨S.card, ...⟩`.
-/
theorem blossom_eq_sum_finset (d : ℕ) (P : Fin (d + 1) → E) (u : Fin d → ℝ) :
    blossom d P u =
      ∑ S : Finset (Fin d),
        ((∏ k ∈ S, u k) * (∏ k ∈ Finset.univ \ S, (1 - u k))) •
          P ⟨S.card, finset_card_lt_succ S⟩ := by
  induction d with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim S ∅
    rw [blossom_zero, huniv, Finset.sum_singleton]
    simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.card_empty, one_mul]
    have h0 : (Finset.univ : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    rw [h0, Finset.prod_empty, one_smul]
    rfl
  | succ d ih =>
    rw [blossom_succ, ih]
    let fEmb : Fin d ↪ Fin (d + 1) := Fin.succEmb d
    let e0 : Finset (Fin d) ↪ Finset (Fin (d + 1)) :=
      ⟨Finset.map fEmb, fun S₁ S₂ h ↦ Finset.map_injective fEmb h⟩
    let e1 : Finset (Fin d) ↪ Finset (Fin (d + 1)) :=
      ⟨fun S ↦ insert 0 (S.map fEmb), fun S₁ S₂ h ↦ by
        ext k
        have hk := congrArg (fun T ↦ k.succ ∈ T) h
        simpa [fEmb, Finset.mem_insert, Finset.mem_map, Fin.succ_ne_zero] using hk⟩
    have he0_mem : ∀ (T : Finset (Fin d)) (x : Fin (d + 1)),
        x ∈ e0 T ↔ ∃ y ∈ T, y.succ = x := fun T x ↦ by
      change x ∈ T.map fEmb ↔ _
      simp [fEmb]
    have he1_mem : ∀ (T : Finset (Fin d)) (x : Fin (d + 1)),
        x ∈ e1 T ↔ x = 0 ∨ ∃ y ∈ T, y.succ = x := fun T x ↦ by
      change x ∈ insert 0 (T.map fEmb) ↔ _
      simp [fEmb]
    have hsplit : (Finset.univ : Finset (Finset (Fin (d + 1)))) =
        Finset.univ.map e0 ∪ Finset.univ.map e1 := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · right
        refine ⟨S.preimage Fin.succ (fun x _ y _ h ↦ Fin.succ_injective d h), ?_⟩
        ext x
        rw [he1_mem]
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro y
          simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj]
          exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (Finset.mem_preimage.mp hz),
            fun hy ↦ ⟨y, Finset.mem_preimage.mpr hy, rfl⟩⟩
      · left
        refine ⟨S.preimage Fin.succ (fun x _ y _ h ↦ Fin.succ_injective d h), ?_⟩
        ext x
        rw [he0_mem]
        refine Fin.cases ?_ ?_ x
        · simp [h0, Fin.succ_ne_zero]
        · intro y
          simp only [Fin.succ_inj]
          exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (Finset.mem_preimage.mp hz),
            fun hy ↦ ⟨y, Finset.mem_preimage.mpr hy, rfl⟩⟩
    have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
      rw [Finset.disjoint_left]
      intro S hS0 hS1
      obtain ⟨T₀, _, rfl⟩ := Finset.mem_map.mp hS0
      obtain ⟨T₁, _, hEq⟩ := Finset.mem_map.mp hS1
      have hmem : (0 : Fin (d + 1)) ∈ e1 T₁ := Finset.mem_insert_self 0 _
      rw [hEq, he0_mem] at hmem
      obtain ⟨y, _, hy⟩ := hmem
      exact Fin.succ_ne_zero y hy
    have hprod0 : ∀ (S : Finset (Fin d)),
        (∏ k ∈ e0 S, u k) * (∏ k ∈ Finset.univ \ e0 S, (1 - u k)) =
          (1 - u 0) * ((∏ k ∈ S, u k.succ) * (∏ k ∈ Finset.univ \ S, (1 - u k.succ))) := by
      intro S
      have h1 : ∏ k ∈ e0 S, u k = ∏ k ∈ S, u k.succ := by
        change ∏ k ∈ S.map fEmb, u k = ∏ k ∈ S, u k.succ
        rw [Finset.prod_map]; rfl
      have h2 : Finset.univ \ e0 S = insert 0 ((Finset.univ \ S).map fEmb) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
          he0_mem]
        refine Fin.cases ?_ ?_ x
        · simp [Fin.succ_ne_zero]
        · intro y; simp [fEmb, Fin.succ_ne_zero]
      have hnot : (0 : Fin (d + 1)) ∉ (Finset.univ \ S).map fEmb := by
        simp [fEmb, Fin.succ_ne_zero]
      rw [h1, h2, Finset.prod_insert hnot, Finset.prod_map]
      change (∏ k ∈ S, u k.succ) * ((1 - u 0) * ∏ k ∈ Finset.univ \ S, (1 - u k.succ)) = _
      ring
    have hprod1 : ∀ (S : Finset (Fin d)),
        (∏ k ∈ e1 S, u k) * (∏ k ∈ Finset.univ \ e1 S, (1 - u k)) =
          u 0 * ((∏ k ∈ S, u k.succ) * (∏ k ∈ Finset.univ \ S, (1 - u k.succ))) := by
      intro S
      have hnot1 : (0 : Fin (d + 1)) ∉ S.map fEmb := by simp [fEmb, Fin.succ_ne_zero]
      have h1 : ∏ k ∈ e1 S, u k = u 0 * ∏ k ∈ S, u k.succ := by
        change ∏ k ∈ insert 0 (S.map fEmb), u k = u 0 * ∏ k ∈ S, u k.succ
        rw [Finset.prod_insert hnot1, Finset.prod_map]; rfl
      have h2 : Finset.univ \ e1 S = (Finset.univ \ S).map fEmb := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, he1_mem]
        refine Fin.cases ?_ ?_ x
        · simp [fEmb, Fin.succ_ne_zero]
        · intro y; simp [fEmb, Fin.succ_ne_zero]
      rw [h1, h2, Finset.prod_map]
      change (u 0 * ∏ k ∈ S, u k.succ) * ∏ k ∈ Finset.univ \ S, (1 - u k.succ) = _
      ring
    have hcard0 : ∀ (S : Finset (Fin d)),
        (⟨(e0 S).card, finset_card_lt_succ (e0 S)⟩ : Fin (d + 2)) =
          ⟨S.card, Nat.lt_succ_of_le (Nat.le_succ_of_le
            (by simpa [Fintype.card_fin] using Finset.card_le_univ S))⟩ := fun S ↦ by
      apply Fin.ext
      exact Finset.card_map fEmb
    have hcard1 : ∀ (S : Finset (Fin d)),
        (⟨(e1 S).card, finset_card_lt_succ (e1 S)⟩ : Fin (d + 2)) =
          ⟨S.card + 1, Nat.lt_succ_of_le (Nat.succ_le_succ
            (by simpa [Fintype.card_fin] using Finset.card_le_univ S))⟩ := fun S ↦ by
      have hnot1 : (0 : Fin (d + 1)) ∉ S.map fEmb := by simp [fEmb, Fin.succ_ne_zero]
      apply Fin.ext
      change (insert 0 (S.map fEmb)).card = S.card + 1
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_map]
    conv_rhs => rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hprod0, hprod1, hcard0, hcard1]
    simp only [smul_add, smul_smul, Fin.castSucc_mk, Fin.succ_mk]
    have hcomm1 : ((∏ k ∈ S, u k.succ) * ∏ x ∈ Finset.univ \ S, (1 - u x.succ)) * (1 - u 0) =
        (1 - u 0) * ((∏ k ∈ S, u k.succ) * ∏ x ∈ Finset.univ \ S, (1 - u x.succ)) := mul_comm _ _
    have hcomm2 : ((∏ k ∈ S, u k.succ) * ∏ x ∈ Finset.univ \ S, (1 - u x.succ)) * u 0 =
        u 0 * ((∏ k ∈ S, u k.succ) * ∏ x ∈ Finset.univ \ S, (1 - u x.succ)) := mul_comm _ _
    rw [hcomm1, hcomm2]

/-- Symmetry of the univariate blossom under any permutation of its arguments. -/
theorem blossom_perm (d : ℕ) (P : Fin (d + 1) → E) (u : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    blossom d P (u ∘ σ) = blossom d P u := by
  rw [blossom_eq_sum_finset, blossom_eq_sum_finset]
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S ↦ ?_
  have hp1 : ∏ k ∈ S, u (σ k) = ∏ k ∈ Equiv.finsetCongr σ S, u k :=
    Finset.prod_equiv σ (fun k ↦ by simp) (fun k _ ↦ rfl)
  have hp2 : ∏ k ∈ Finset.univ \ S, (1 - u (σ k)) =
      ∏ k ∈ Finset.univ \ Equiv.finsetCongr σ S, (1 - u k) :=
    Finset.prod_equiv σ (fun k ↦ by simp) (fun k _ ↦ rfl)
  have hcard : (⟨S.card, finset_card_lt_succ S⟩ : Fin (d + 1)) =
      ⟨(Equiv.finsetCongr σ S).card, finset_card_lt_succ (Equiv.finsetCongr σ S)⟩ := by
    ext; simp [Equiv.finsetCongr_apply, Finset.card_map]
  simp only [Function.comp_apply]
  rw [hp1, hp2, hcard]

/-- Multiaffinity of the univariate blossom in each coordinate `r : Fin d`. -/
theorem blossom_update_affine (d : ℕ) (P : Fin (d + 1) → E) (u : Fin d → ℝ) (r : Fin d)
    (s t α : ℝ) :
    blossom d P (Function.update u r ((1 - α) * s + α * t)) =
      (1 - α) • blossom d P (Function.update u r s) +
        α • blossom d P (Function.update u r t) := by
  rw [blossom_eq_sum_finset, blossom_eq_sum_finset, blossom_eq_sum_finset]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hr : r ∈ S
  · have hr' : r ∉ Finset.univ \ S := by simp [hr]
    have h1 : ∀ z : ℝ,
        ∏ k ∈ S, Function.update u r z k =
          z * ∏ k ∈ S.erase r, u k := fun z ↦ by
      rw [← Finset.mul_prod_erase S _ hr, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have h2 : ∀ z : ℝ,
        ∏ k ∈ Finset.univ \ S, (1 - Function.update u r z k) =
          ∏ k ∈ Finset.univ \ S, (1 - u k) := fun z ↦
      Finset.prod_congr rfl fun k hk ↦ by
        have hne : k ≠ r := fun h ↦ hr' (h ▸ hk)
        rw [Function.update_of_ne hne]
    rw [h1, h1, h1, h2, h2, h2]
    simp only [smul_smul, ← add_smul]
    congr 1; ring
  · have hr' : r ∈ Finset.univ \ S := by simp [hr]
    have h1 : ∀ z : ℝ, ∏ k ∈ S, Function.update u r z k = ∏ k ∈ S, u k := fun z ↦
      Finset.prod_congr rfl fun k hk ↦ by
        have hne : k ≠ r := fun h ↦ hr (h ▸ hk)
        rw [Function.update_of_ne hne]
    have h2 : ∀ z : ℝ,
        ∏ k ∈ Finset.univ \ S, (1 - Function.update u r z k) =
          (1 - z) * ∏ k ∈ (Finset.univ \ S).erase r, (1 - u k) := fun z ↦ by
      rw [← Finset.mul_prod_erase (Finset.univ \ S) _ hr', Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h1, h1, h1, h2, h2, h2]
    simp only [smul_smul, ← add_smul]
    congr 1; ring

/-- Diagonal property: `blossom d P (fun _ ↦ t) = evalCurve d P t`. -/
@[simp]
theorem blossom_const_eq_evalCurve (d : ℕ) (P : Fin (d + 1) → E) (t : ℝ) :
    blossom d P (fun _ ↦ t) = evalCurve d P t := by
  rw [blossom_eq_sum_finset, evalCurve_def]
  have hterm : ∀ S : Finset (Fin d),
      ((∏ _k ∈ S, t) * (∏ _k ∈ Finset.univ \ S, (1 - t))) •
        P ⟨S.card, finset_card_lt_succ S⟩ =
      (t ^ S.card * (1 - t) ^ (d - S.card)) •
        P ⟨S.card, finset_card_lt_succ S⟩ := fun S ↦ by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff]
    simp [Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin d) ↦
      (⟨S.card, finset_card_lt_succ S⟩ : Fin (d + 1)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (Finset.univ.filter fun S : Finset (Fin d) ↦
      (⟨S.card, finset_card_lt_succ S⟩ : Fin (d + 1)) = i) =
      Finset.univ.powersetCard i.val := by
    ext S
    simp [Finset.mem_powersetCard, Fin.ext_iff]
  rw [hfib]
  have hconst : ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard i.val,
      (t ^ S.card * (1 - t) ^ (d - S.card)) • P ⟨S.card, finset_card_lt_succ S⟩ =
      ∑ _S ∈ (Finset.univ : Finset (Fin d)).powersetCard i.val,
        (t ^ (i : ℕ) * (1 - t) ^ (d - (i : ℕ))) • P i := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = i.val := (Finset.mem_powersetCard.mp hS).2
    have hfi : (⟨S.card, finset_card_lt_succ S⟩ : Fin (d + 1)) = i := Fin.ext hc
    rw [hfi, hc]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin d, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, bernsteinEval_def]
  congr 1; ring

private theorem prod_add_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) :
    ∏ k : ι, (f k + g k) =
      ∑ S : Finset ι, (∏ k ∈ S, f k) * (∏ k ∈ Finset.univ \ S, g k) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.compl_eq_univ_sdiff]

private theorem blossom_affine_comb (d : ℕ) (P : Fin (d + 1) → E) (a b : ℝ) (v : Fin d → ℝ) :
    blossom d P (fun k ↦ (1 - v k) * a + v k * b) =
      ∑ T : Finset (Fin d),
        ((∏ k ∈ T, v k) * (∏ k ∈ Finset.univ \ T, (1 - v k))) •
          blossom d P (fun k ↦ if k ∈ T then b else a) := by
  simp_rw [blossom_eq_sum_finset]
  have hfilt1 : ∀ A : Finset (Fin d), (Finset.univ.filter (· ∈ A)) = A := fun A ↦ by ext x; simp
  have hfilt2 : ∀ A : Finset (Fin d), (Finset.univ.filter (· ∉ A)) = Finset.univ \ A :=
    fun A ↦ by ext x; simp
  have hterm : ∀ S : Finset (Fin d),
      (∏ k ∈ S, ((1 - v k) * a + v k * b)) *
          (∏ k ∈ Finset.univ \ S, (1 - ((1 - v k) * a + v k * b))) =
        ∑ T : Finset (Fin d),
          ((∏ k ∈ T, v k) * (∏ k ∈ Finset.univ \ T, (1 - v k))) *
            ((∏ k ∈ S, (if k ∈ T then b else a)) *
              (∏ k ∈ Finset.univ \ S, (1 - if k ∈ T then b else a))) := by
    intro S
    have hsplit : ∀ k : Fin d,
        (if k ∈ S then (1 - v k) * a + v k * b else 1 - ((1 - v k) * a + v k * b)) =
          v k * (if k ∈ S then b else 1 - b) + (1 - v k) * (if k ∈ S then a else 1 - a) := by
      intro k; split_ifs <;> ring
    have hLHS : (∏ k ∈ S, ((1 - v k) * a + v k * b)) *
        (∏ k ∈ Finset.univ \ S, (1 - ((1 - v k) * a + v k * b))) =
        ∏ k : Fin d, (v k * (if k ∈ S then b else 1 - b) +
          (1 - v k) * (if k ∈ S then a else 1 - a)) := by
      have h1 : ∏ k : Fin d, (if k ∈ S then (1 - v k) * a + v k * b else
            1 - ((1 - v k) * a + v k * b)) =
          (∏ k ∈ S, ((1 - v k) * a + v k * b)) *
            (∏ k ∈ Finset.univ \ S, (1 - ((1 - v k) * a + v k * b))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), hfilt1 S, hfilt2 S]
        congr 1
        · exact Finset.prod_congr rfl fun k hk ↦ ite_eq_left hk
        · exact Finset.prod_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_sdiff.mp hk).2
      rw [← h1]
      exact Finset.prod_congr rfl fun k _ ↦ hsplit k
    rw [hLHS, prod_add_subset]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hRHS : (∏ k ∈ T, if k ∈ S then b else 1 - b) *
        (∏ k ∈ Finset.univ \ T, if k ∈ S then a else 1 - a) =
        (∏ k ∈ S, if k ∈ T then b else a) *
          (∏ k ∈ Finset.univ \ S, (1 - if k ∈ T then b else a)) := by
      have hpT : (∏ k ∈ T, if k ∈ S then b else 1 - b) *
          (∏ k ∈ Finset.univ \ T, if k ∈ S then a else 1 - a) =
          ∏ k : Fin d, if k ∈ S then (if k ∈ T then b else a) else
            (1 - if k ∈ T then b else a) := by
        have hpL : (∏ k ∈ T, if k ∈ S then b else 1 - b) *
            (∏ k ∈ Finset.univ \ T, if k ∈ S then a else 1 - a) =
            ∏ k : Fin d, if k ∈ T then (if k ∈ S then b else 1 - b) else
              (if k ∈ S then a else 1 - a) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ T), hfilt1 T, hfilt2 T]
          congr 1
          · exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_left hk).symm
          · exact Finset.prod_congr rfl fun k hk ↦ (ite_eq_right (Finset.mem_sdiff.mp hk).2).symm
        rw [hpL]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hkS : k ∈ S <;> by_cases hkT : k ∈ T <;> simp [hkS, hkT]
      rw [hpT, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), hfilt1 S, hfilt2 S]
      congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ ite_eq_left hk
      · exact Finset.prod_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_sdiff.mp hk).2
    calc
      ((∏ k ∈ T, v k) * ∏ k ∈ T, if k ∈ S then b else 1 - b) *
          ((∏ k ∈ Finset.univ \ T, (1 - v k)) *
            ∏ k ∈ Finset.univ \ T, if k ∈ S then a else 1 - a)
          = ((∏ k ∈ T, v k) * ∏ k ∈ Finset.univ \ T, (1 - v k)) *
              ((∏ k ∈ T, if k ∈ S then b else 1 - b) *
                ∏ k ∈ Finset.univ \ T, if k ∈ S then a else 1 - a) := by ring
      _ = ((∏ k ∈ T, v k) * ∏ k ∈ Finset.univ \ T, (1 - v k)) *
            ((∏ k ∈ S, if k ∈ T then b else a) *
              ∏ k ∈ Finset.univ \ S, (1 - if k ∈ T then b else a)) := by rw [hRHS]
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [← smul_smul, ← Finset.smul_sum]

/-- Subdivided degree-`d` Bézier control polygon over the affine subinterval `[a, b]`. -/
def subdivideControl (d : ℕ) (P : Fin (d + 1) → E) (a b : ℝ) (p : Fin (d + 1)) : E :=
  blossom d P (fun k ↦ if (k : ℕ) < d - (p : ℕ) then a else b)

/-- Definitional formula for `Bezier.subdivideControl`. -/
theorem subdivideControl_def (d : ℕ) (P : Fin (d + 1) → E) (a b : ℝ) (p : Fin (d + 1)) :
    subdivideControl d P a b p =
      blossom d P (fun k ↦ if (k : ℕ) < d - (p : ℕ) then a else b) := by rfl

@[simp, grind =]
theorem subdivideControl_zero (d : ℕ) (P : Fin (d + 1) → E) (a b : ℝ) :
    subdivideControl d P a b 0 = evalCurve d P a := by
  rw [subdivideControl_def, ← blossom_const_eq_evalCurve]
  congr 1; ext k; simp [k.isLt]

@[simp, grind =]
theorem subdivideControl_last (d : ℕ) (P : Fin (d + 1) → E) (a b : ℝ) :
    subdivideControl d P a b (Fin.last d) = evalCurve d P b := by
  rw [subdivideControl_def, ← blossom_const_eq_evalCurve]
  congr 1; ext k; simp

private theorem blossom_indicator_eq_subdivideControl (d : ℕ) (P : Fin (d + 1) → E)
    (a b : ℝ) (T : Finset (Fin d)) :
    blossom d P (fun k ↦ if k ∈ T then b else a) =
      subdivideControl d P a b ⟨T.card, finset_card_lt_succ T⟩ := by
  let A_ref : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ (k : ℕ) < d - T.card
  have hA_ref : A_ref.card = d - T.card := by
    let g : Fin (d - T.card) → Fin d :=
      fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d T.card)⟩
    have hginj : Function.Injective g :=
      fun j₁ j₂ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
    have hbij : A_ref = Finset.image g Finset.univ := by
      ext k
      simp only [A_ref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, g]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective Finset.univ hginj, Finset.card_univ, Fintype.card_fin]
  have hT_card : T.card = (Finset.univ \ A_ref).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) A_ref
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hA_ref] at h1
    have hle : T.card ≤ d := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    omega
  have hcompl_card : (Finset.univ \ T).card = A_ref.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) T
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    have hle : T.card ≤ d := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    omega
  let eT : {x : Fin d // x ∈ T} ≃ {x : Fin d // x ∈ Finset.univ \ A_ref} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hT_card)
  let eC : {x : Fin d // x ∈ Finset.univ \ T} ≃ {x : Fin d // x ∈ A_ref} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompl_card)
  let σ : Equiv.Perm (Fin d) :=
    Equiv.ofBijective
      (fun k ↦ if hk : k ∈ T then (eT ⟨k, hk⟩).val else (eC ⟨k, by simp [hk]⟩).val)
      ⟨fun x y hxy ↦ by
        by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp only [hx, hy, ↓reduceDIte] at hxy
        · exact congrArg Subtype.val (eT.injective (Subtype.ext hxy))
        · exfalso
          have hxmem : (eT ⟨x, hx⟩).val ∉ A_ref := (Finset.mem_sdiff.mp (eT ⟨x, hx⟩).property).2
          have hymem : (eC ⟨y, by simp [hy]⟩).val ∈ A_ref := (eC ⟨y, by simp [hy]⟩).property
          exact hxmem (hxy ▸ hymem)
        · exfalso
          have hymem : (eT ⟨y, hy⟩).val ∉ A_ref := (Finset.mem_sdiff.mp (eT ⟨y, hy⟩).property).2
          have hxmem : (eC ⟨x, by simp [hx]⟩).val ∈ A_ref := (eC ⟨x, by simp [hx]⟩).property
          exact hymem (hxy ▸ hxmem)
        · exact congrArg Subtype.val (eC.injective (Subtype.ext hxy)),
      fun y ↦ by
        by_cases hy : y ∈ A_ref
        · obtain ⟨⟨x, hx⟩, hEq⟩ := eC.surjective ⟨y, hy⟩
          have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
          exact ⟨x, by simp [hxT, hEq]⟩
        · have hy' : y ∈ Finset.univ \ A_ref := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
          obtain ⟨⟨x, hx⟩, hEq⟩ := eT.surjective ⟨y, hy'⟩
          exact ⟨x, by simp [hx, hEq]⟩⟩
  have hfn : (fun k : Fin d ↦ if (k : ℕ) < d - T.card then a else b) ∘ σ =
      fun k ↦ if k ∈ T then b else a := by
    ext k
    by_cases hk : k ∈ T
    · have hmem : σ k ∈ Finset.univ \ A_ref := by
        have hσ : σ k = (eT ⟨k, hk⟩).val := by
          change (if hk' : k ∈ T then (eT ⟨k, hk'⟩).val else (eC ⟨k, by simp [hk']⟩).val) =
            (eT ⟨k, hk⟩).val
          split_ifs; rfl
        rw [hσ]
        exact (eT ⟨k, hk⟩).property
      have hnot : ¬((σ k : ℕ) < d - T.card) := by
        simpa [A_ref] using (Finset.mem_sdiff.mp hmem).2
      simp [hk, hnot]
    · have hmem : σ k ∈ A_ref := by
        have hkm : k ∈ Finset.univ \ T := by simp [hk]
        have hσ : σ k = (eC ⟨k, hkm⟩).val := by
          change (if hk' : k ∈ T then (eT ⟨k, hk'⟩).val else (eC ⟨k, by simp [hk']⟩).val) =
            (eC ⟨k, hkm⟩).val
          split_ifs; rfl
        rw [hσ]
        exact (eC ⟨k, hkm⟩).property
      have hlt : (σ k : ℕ) < d - T.card := by simpa [A_ref] using hmem
      simp [hk, hlt]
  rw [subdivideControl_def, ← hfn, blossom_perm]

/-- Subdivision reproduction identity: evaluating the subdivided control polygon over `[0, 1]` at
`s` matches evaluating the original Bézier curve at `(1 - s) * a + s * b`. -/
@[simp, grind =]
theorem evalCurve_subdivideControl (d : ℕ) (P : Fin (d + 1) → E) (a b s : ℝ) :
    evalCurve d (subdivideControl d P a b) s = evalCurve d P ((1 - s) * a + s * b) := by
  rw [← blossom_const_eq_evalCurve d P ((1 - s) * a + s * b), blossom_affine_comb]
  simp_rw [blossom_indicator_eq_subdivideControl]
  have hterm : ∀ T : Finset (Fin d),
      ((∏ _k ∈ T, s) * (∏ _k ∈ Finset.univ \ T, (1 - s))) •
        subdivideControl d P a b ⟨T.card, finset_card_lt_succ T⟩ =
      (s ^ T.card * (1 - s) ^ (d - T.card)) •
        subdivideControl d P a b ⟨T.card, finset_card_lt_succ T⟩ := fun T ↦ by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff]
    simp [Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin d) ↦
      (⟨T.card, finset_card_lt_succ T⟩ : Fin (d + 1)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), evalCurve_def]
  symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (Finset.univ.filter fun T : Finset (Fin d) ↦
      (⟨T.card, finset_card_lt_succ T⟩ : Fin (d + 1)) = i) =
      Finset.univ.powersetCard i.val := by
    ext T; simp [Finset.mem_powersetCard, Fin.ext_iff]
  rw [hfib]
  have hconst : ∑ T ∈ (Finset.univ : Finset (Fin d)).powersetCard i.val,
      (s ^ T.card * (1 - s) ^ (d - T.card)) •
        subdivideControl d P a b ⟨T.card, finset_card_lt_succ T⟩ =
      ∑ _T ∈ (Finset.univ : Finset (Fin d)).powersetCard i.val,
        (s ^ (i : ℕ) * (1 - s) ^ (d - (i : ℕ))) • subdivideControl d P a b i := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hc : T.card = i.val := (Finset.mem_powersetCard.mp hT).2
    have hfi : (⟨T.card, finset_card_lt_succ T⟩ : Fin (d + 1)) = i := Fin.ext hc
    rw [hfi, hc]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin d, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, bernsteinEval_def]
  congr 1; ring

end Univariate

section DerivCurve

/-- Derivative of a univariate scalar degree-`(d + 1)` Bézier curve in terms of forward differences
of its control values:
`d/dt (∑ i, B_i^{d+1}(t) * P i)` equals
`∑ i : Fin (d + 1), B_i^d(t) * ((d + 1) * (P i.succ - P i.castSucc))`. -/
theorem hasDerivAt_evalCurve_succ (d : ℕ) (P : Fin (d + 2) → ℝ) (t : ℝ) :
    HasDerivAt (evalCurve (d + 1) P)
      (∑ i : Fin (d + 1),
        bernsteinEval d i t * (((d + 1 : ℕ) : ℝ) * (P i.succ - P i.castSucc))) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin (d + 2), bernsteinEval (d + 1) i x * P i)
      (∑ i : Fin (d + 2),
        (((d + 1 : ℕ) : ℝ) *
          ((if (i : ℕ) = 0 then 0 else bernsteinEval d ((i : ℕ) - 1) t) -
            if (i : ℕ) = d + 1 then 0 else bernsteinEval d (i : ℕ) t)) * P i) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_bernsteinEval_succ d i (Nat.lt_succ_iff.mp i.isLt) t).mul_const (P i)
  have hfun : evalCurve (d + 1) P =
      fun x : ℝ ↦ ∑ i : Fin (d + 2), bernsteinEval (d + 1) i x * P i := by
    ext x; simp [evalCurve_def, smul_eq_mul]
  rw [hfun]
  convert hsum using 1
  have hL : (∑ i : Fin (d + 2),
      (((d + 1 : ℕ) : ℝ) *
        ((if (i : ℕ) = 0 then 0 else bernsteinEval d ((i : ℕ) - 1) t) -
          if (i : ℕ) = d + 1 then 0 else bernsteinEval d (i : ℕ) t)) * P i) =
      (∑ i : Fin (d + 2), ((d + 1 : ℕ) : ℝ) *
        (if (i : ℕ) = 0 then 0 else bernsteinEval d ((i : ℕ) - 1) t) * P i) -
      (∑ i : Fin (d + 2), ((d + 1 : ℕ) : ℝ) *
        (if (i : ℕ) = d + 1 then 0 else bernsteinEval d (i : ℕ) t) * P i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : (∑ i : Fin (d + 2), ((d + 1 : ℕ) : ℝ) *
        (if (i : ℕ) = 0 then 0 else bernsteinEval d ((i : ℕ) - 1) t) * P i) =
      ∑ i : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * bernsteinEval d i t * P i.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_mul, zero_add, Fin.val_succ,
      Nat.succ_ne_zero, Nat.add_sub_cancel]
  have h2 : (∑ i : Fin (d + 2), ((d + 1 : ℕ) : ℝ) *
        (if (i : ℕ) = d + 1 then 0 else bernsteinEval d (i : ℕ) t) * P i) =
      ∑ i : Fin (d + 1), ((d + 1 : ℕ) : ℝ) * bernsteinEval d i t * P i.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ d + 1 := Nat.ne_of_lt i.isLt
    simp only [Fin.val_castSucc, hne, ↓reduceIte]
  rw [hL, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Linear independence of univariate Bernstein basis functions on `(0, 1)`: if
`∑ i : Fin (d + 1), c i * bernsteinEval d i t = 0` for all `t ∈ (0, 1)`, then every coefficient
`c i` vanishes. -/
theorem eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo {d : ℕ} (c : Fin (d + 1) → ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∑ i : Fin (d + 1), c i * bernsteinEval d i t = 0) :
    ∀ i : Fin (d + 1), c i = 0 := by
  let Q : Polynomial ℝ :=
    ∑ i : Fin (d + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ d i
  have hQ_eval : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Q.eval t = 0 := fun t ht ↦ by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      ← bernsteinEval_eq_eval_bernsteinPolynomial]
    exact h t ht.1 ht.2
  have hQ0 : Q = 0 :=
    Polynomial.eq_of_infinite_eval_eq Q 0
      ((Set.Ioo_infinite zero_lt_one).mono fun t ht ↦ by
        simp only [Polynomial.eval_zero]; exact hQ_eval t ht)
  have hsum_d : ∀ (m : ℕ) (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → Polynomial ℝ),
      Polynomial.derivative^[m] (∑ i ∈ s, g i) =
        ∑ i ∈ s, Polynomial.derivative^[m] (g i) := by
    intro m s g
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hsmul_d : ∀ (m : ℕ) (α : ℝ) (P : Polynomial ℝ),
      Polynomial.derivative^[m] (Polynomial.C α * P) =
        Polynomial.C α * Polynomial.derivative^[m] P := by
    intro m α P
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hzero : ∀ k ≤ d + 1, ∀ r : Fin (d + 1), r.val < k → c r = 0 := by
    intro k hk
    induction k with
    | zero => intro r hr; omega
    | succ k ih =>
      intro r hr
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | hEq
      · exact ih (by omega) r hlt
      · have hderiv :=
          congrArg (fun P : Polynomial ℝ ↦ (Polynomial.derivative^[k] P).eval 0) hQ0
        have hzero_d : (Polynomial.derivative^[k] (0 : Polynomial ℝ)).eval 0 = 0 := by
          induction k with
          | zero => simp
          | succ m _ => simp [Function.iterate_succ_apply']
        rw [hzero_d] at hderiv
        dsimp [Q] at hderiv
        rw [hsum_d, Polynomial.eval_finsetSum] at hderiv
        rw [Finset.sum_eq_single r] at hderiv
        · rw [hsmul_d, Polynomial.eval_mul, Polynomial.eval_C, hEq] at hderiv
          exact (mul_eq_zero.mp hderiv).resolve_right
            (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ d k (by omega))
        · intro i _ hi
          rw [hsmul_d, Polynomial.eval_mul, Polynomial.eval_C]
          rcases lt_or_gt_of_ne (fun heq ↦ hi (Fin.ext heq)) with hlt_i | hgt_i
          · rw [ih (by omega) i (by omega), zero_mul]
          · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ d
              (by omega : k < i.val), mul_zero]
        · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
  exact fun i ↦ hzero (d + 1) le_rfl i i.isLt

end DerivCurve

end Bezier
