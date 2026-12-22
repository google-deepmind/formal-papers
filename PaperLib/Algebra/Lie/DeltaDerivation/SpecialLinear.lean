module

public import Mathlib.Algebra.Lie.Classical
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# $\delta$-Derivations of Special Linear Lie Algebras (Filippov's Classification)

This module proves Filippov's complete classification of $\delta$-derivations on the special
linear Lie algebras $\mathfrak{sl}_\iota(K)$ unconditionally under standard Lean axioms from
matrix-unit brackets:

- If `(2 : K) ≠ 0` and `δ ∉ ({-1, 2⁻¹, 1} : Set K)`, every `δ`-derivation of `sl ι K` vanishes
  (`LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation_of_ne`).
- If `(2 : K) ≠ 0`, `3 ≤ Fintype.card ι`, and `δ ∉ ({2⁻¹, 1} : Set K)` (including `δ = -1`
  whenever `(3 : K) ≠ 0`), every `δ`-derivation of `sl ι K` vanishes
  (`LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation`,
  `LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation_neg_one`).
- If `(2 : K) ≠ 0`, `δ = 2⁻¹`, and either `3 ≤ Fintype.card ι` or `(3 : K) ≠ 0`, every
  `2⁻¹`-derivation of `sl ι K` is a scalar multiple of the identity
  (`LieAlgebra.SpecialLinear.exists_eq_smul_id_of_isDeltaDerivation_inv_two`,
  `LieAlgebra.SpecialLinear.exists_eq_smul_id_of_isDeltaDerivation_inv_two_of_ne_zero`).
- Submodule characterizations (`deltaDerivationSubmodule_inv_two_eq_span_id`,
  `deltaDerivationSubmodule_eq_bot`) and the rank-sharpness witness exhibiting a nonzero
  `(-1)`-derivation on `sl (Fin 2) R` (`LieAlgebra.SpecialLinear.slFinTwoNegOneDeriv`).

## Main declarations

* `LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation_of_ne`,
  `LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation`,
  `LieAlgebra.SpecialLinear.eq_zero_of_isDeltaDerivation_neg_one`,
  `LieAlgebra.SpecialLinear.exists_eq_smul_id_of_isDeltaDerivation_inv_two`,
  `LieAlgebra.SpecialLinear.exists_eq_smul_id_of_isDeltaDerivation_inv_two_of_ne_zero`,
  `LieAlgebra.SpecialLinear.deltaDerivationSubmodule_inv_two_eq_span_id`,
  `LieAlgebra.SpecialLinear.deltaDerivationSubmodule_eq_bot`,
  `LieAlgebra.SpecialLinear.slFinTwoNegOneDeriv`,
  `LieAlgebra.SpecialLinear.isDeltaDerivation_slFinTwoNegOneDeriv`,
  `LieAlgebra.SpecialLinear.slFinTwoNegOneDeriv_ne_zero`.
-/

@[expose] public section

namespace LieAlgebra

namespace SpecialLinear

section SlClassification

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem single_sub_single_isDiag (a b : ι) :
    (Matrix.single a a (1 : K) - Matrix.single b b (1 : K)).IsDiag := by
  intro p q hpq
  have ha : ¬(a = p ∧ a = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
  have hb : ¬(b = p ∧ b = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
  simp [ha, hb]

private theorem lie_single_single_sl {a b i j : ι} (hab : a ≠ b) (hij : i ≠ j) :
    (⁅single a b hab (1 : K), single i j hij (1 : K)⁆ : sl ι K).val =
      (if b = i then Matrix.single a j (1 : K) else 0) -
        (if j = a then Matrix.single i b (1 : K) else 0) := by
  rw [LieSubalgebra.coe_bracket, val_single, val_single, Matrix.lie_single_single]
  simp

private theorem lie_single_single_swap {i j : ι} (hij : i ≠ j) :
    ⁅single i j hij (1 : K), single j i hij.symm (1 : K)⁆ = singleSubSingle i j (1 : K) := by
  apply Subtype.ext
  rw [lie_single_single_sl hij hij.symm, val_singleSubSingle]
  simp

private theorem lie_single_single_trans {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅single i j hij (1 : K), single j k hjk (1 : K)⁆ = single i k hik (1 : K) := by
  apply Subtype.ext
  rw [lie_single_single_sl hij hjk, val_single]
  simp [hik.symm]

private theorem lie_singleSubSingle_single_eq (a b : ι) {i j : ι} (hij : i ≠ j) :
    ⁅singleSubSingle a b (1 : K), single i j hij (1 : K)⁆ =
      ((if a = i then (1 : K) else 0) - (if a = j then 1 else 0) -
        (if b = i then 1 else 0) + (if b = j then 1 else 0)) • single i j hij (1 : K) := by
  rw [lie_single_of_isDiag (single_sub_single_isDiag a b) hij 1]
  congr 1
  simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, and_self]
  ring

private theorem lie_singleSubSingle_single_self {i j : ι} (hij : i ≠ j) :
    ⁅singleSubSingle i j (1 : K), single i j hij (1 : K)⁆ = (2 : K) • single i j hij (1 : K) := by
  rw [lie_singleSubSingle_single_eq]
  congr 1
  simp only [↓reduceIte, hij, hij.symm]
  ring

private theorem val_lie_single_apply {a b : ι} (hab : a ≠ b) (X : sl ι K) (p q : ι) :
    (⁅single a b hab (1 : K), X⁆ : sl ι K).val p q =
      (if p = a then X.val b q else 0) - (if q = b then X.val p a else 0) := by
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, val_single]
  simp only [Matrix.sub_apply]
  have h1 : (Matrix.single a b (1 : K) * X.val) p q = if p = a then X.val b q else 0 := by
    by_cases h : p = a
    · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Ne.symm h, h]
  have h2 : (X.val * Matrix.single a b (1 : K)) p q = if q = b then X.val p a else 0 := by
    by_cases h : q = b
    · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, Ne.symm h, h]
  rw [h1, h2]

private theorem val_lie_right_single_apply {a b : ι} (hab : a ≠ b) (X : sl ι K) (p q : ι) :
    (⁅X, single a b hab (1 : K)⁆ : sl ι K).val p q =
      (if q = b then X.val p a else 0) - (if p = a then X.val b q else 0) := by
  have hskew : ⁅X, single a b hab (1 : K)⁆ = -⁅single a b hab (1 : K), X⁆ :=
    (lie_skew X (single a b hab (1 : K))).symm
  rw [hskew, NegMemClass.coe_neg, Matrix.neg_apply, val_lie_single_apply hab X p q]
  ring

private theorem val_lie_singleSubSingle_apply (a b : ι) (X : sl ι K) (p q : ι) :
    (⁅singleSubSingle a b (1 : K), X⁆ : sl ι K).val p q =
      ((if a = p then (1 : K) else 0) - (if b = p then 1 else 0) -
        ((if a = q then 1 else 0) - (if b = q then 1 else 0))) * X.val p q := by
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, val_singleSubSingle,
    sub_mul, mul_sub]
  simp only [Matrix.sub_apply]
  have hrow : ∀ c : ι, (Matrix.single c c (1 : K) * X.val) p q =
      (if c = p then (1 : K) else 0) * X.val p q := fun c ↦ by
    by_cases h : c = p
    · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, h]
  have hcol : ∀ c : ι, (X.val * Matrix.single c c (1 : K)) p q =
      (if c = q then (1 : K) else 0) * X.val p q := fun c ↦ by
    by_cases h : c = q
    · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
    · simp [Matrix.mul_apply, h]
  rw [hrow a, hrow b, hcol a, hcol b]
  ring

/-- Decomposition of any trace-zero matrix into off-diagonal matrix units and diagonal
differences. -/
private theorem sl_eq_sum_single_add_singleSubSingle (i₀ : ι) (X : sl ι K) :
    X =
      ∑ t : {t : ι × ι // t.1 ≠ t.2}, X.val t.val.1 t.val.2 • single t.val.1 t.val.2 t.property
          (1 : K) +
      ∑ k : ι, X.val k k • singleSubSingle k i₀ (1 : K) := by
  apply Subtype.ext
  have hrhs : ((∑ t : {t : ι × ι // t.1 ≠ t.2},
        X.val t.val.1 t.val.2 • single t.val.1 t.val.2 t.property (1 : K) +
      ∑ k : ι, X.val k k • singleSubSingle k i₀ (1 : K) : sl ι K)).val =
      ∑ t : {t : ι × ι // t.1 ≠ t.2},
        X.val t.val.1 t.val.2 • (single t.val.1 t.val.2 t.property (1 : K)).val +
      ∑ k : ι, X.val k k • (singleSubSingle k i₀ (1 : K)).val := by
    let f : sl ι K →ₗ[K] Matrix ι ι K := (sl ι K).incl.toLinearMap
    have hf : ∀ Y : sl ι K, Y.val = f Y := fun _ ↦ rfl
    rw [hf]
    simp only [map_add, map_sum, map_smul, hf]
  rw [hrhs]
  ext r s
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, val_single,
    val_singleSubSingle, smul_eq_mul, Matrix.sub_apply, Matrix.single_apply]
  by_cases hrs : r = s
  · subst s
    have hoff : ∑ t : {t : ι × ι // t.1 ≠ t.2},
        X.val t.val.1 t.val.2 * (if t.val.1 = r ∧ t.val.2 = r then (1 : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have : ¬(t.val.1 = r ∧ t.val.2 = r) := fun ⟨h1, h2'⟩ ↦ t.property (h1.trans h2'.symm)
      simp [this]
    rw [hoff, zero_add]
    by_cases hri : r = i₀
    · subst hri
      have htr : ∑ k : ι, X.val k k = 0 := X.property
      have hsum : ∑ k : ι, X.val k k *
          ((if k = r ∧ k = r then (1 : K) else 0) -
            if r = r ∧ r = r then 1 else 0) =
          X.val r r - ∑ k : ι, X.val k k := by
        simp only [and_self, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro habs; exact (habs (Finset.mem_univ r)).elim
      rw [hsum, htr, sub_zero]
    · have hsum : ∑ k : ι, X.val k k *
          ((if k = r ∧ k = r then (1 : K) else 0) -
            if i₀ = r ∧ i₀ = r then 1 else 0) = X.val r r := by
        rw [Finset.sum_eq_single r]
        · simp [Ne.symm hri]
        · intro k _ hkr; simp [hkr, Ne.symm hri]
        · intro habs; exact (habs (Finset.mem_univ r)).elim
      exact hsum.symm
  · have hdiag0 : ∑ k : ι, X.val k k *
        ((if k = r ∧ k = s then (1 : K) else 0) -
          if i₀ = r ∧ i₀ = s then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : ¬(k = r ∧ k = s) := fun ⟨h1, h2'⟩ ↦ hrs (h1.symm.trans h2')
      have h2' : ¬(i₀ = r ∧ i₀ = s) := fun ⟨h1, h2'⟩ ↦ hrs (h1.symm.trans h2')
      simp [h1, h2']
    rw [hdiag0, add_zero]
    have hmem : (⟨(r, s), hrs⟩ : {t : ι × ι // t.1 ≠ t.2}) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨(r, s), hrs⟩]
    · simp
    · intro t _ ht
      have : ¬(t.val.1 = r ∧ t.val.2 = s) := fun ⟨h1, h2'⟩ ↦
        ht (Subtype.ext (Prod.ext h1 h2'))
      simp [this]
    · intro habs; exact (habs hmem).elim

/-- If a `δ`-derivation of `sl ι K` annihilates all off-diagonal matrix units `single i j 1`,
then it is zero. -/
private theorem eq_zero_of_apply_single_eq_zero {δ : K} {φ : sl ι K →ₗ[K] sl ι K}
    (hφ : IsDeltaDerivation δ φ)
    (hsingle : ∀ (i j : ι) (hij : i ≠ j), φ (single i j hij (1 : K)) = 0) :
    φ = 0 := by
  have hdiag : ∀ (i j : ι), φ (singleSubSingle i j (1 : K)) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : singleSubSingle i i (1 : K) = 0 := by
        apply Subtype.ext; simp [val_singleSubSingle]
      rw [h0, map_zero]
    · rw [← lie_single_single_swap hij, hφ, hsingle i j hij, hsingle j i (Ne.symm hij)]
      simp
  ext X p q
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hX0 : X = 0 := Subtype.ext (Matrix.ext fun i _ ↦ isEmptyElim i)
    simp [hX0]
  · have hzero : φ X = 0 := by
      rw [sl_eq_sum_single_add_singleSubSingle i₀ X, map_add, map_sum, map_sum]
      simp [hsingle, hdiag]
    simp [hzero]

/-- Key `sl₂`-triple entry equations for any `i ≠ j` and any `δ`-derivation `φ` of `sl ι K`. -/
private theorem sl2_triple_equations {δ : K} {φ : sl ι K →ₗ[K] sl ι K}
    (hφ : IsDeltaDerivation δ φ) {i j : ι} (hij : i ≠ j) :
    let e := single i j hij (1 : K)
    let f := single j i hij.symm (1 : K)
    let h := singleSubSingle i j (1 : K)
    (∀ p q : ι, (2 : K) * (φ e).val p q =
      δ * ((if q = j then (φ h).val p i else 0) - (if p = i then (φ h).val j q else 0) +
        ((if i = p then (1 : K) else 0) - (if j = p then 1 else 0) -
          ((if i = q then 1 else 0) - (if j = q then 1 else 0))) * (φ e).val p q)) ∧
    (∀ p q : ι, (φ h).val p q =
      δ * ((if q = i then (φ e).val p j else 0) - (if p = j then (φ e).val i q else 0) +
        ((if p = i then (φ f).val j q else 0) - (if q = j then (φ f).val p i else 0)))) := by
  intro e f h
  constructor
  · intro p q
    have h1 := congrArg (fun X : sl ι K ↦ X.val p q) (hφ h e)
    rw [lie_singleSubSingle_single_self hij, map_smul] at h1
    change (2 : K) * (φ e).val p q =
      δ * ((⁅φ h, e⁆ : sl ι K).val p q + (⁅h, φ e⁆ : sl ι K).val p q) at h1
    rw [val_lie_right_single_apply hij, val_lie_singleSubSingle_apply i j] at h1
    exact h1
  · intro p q
    have h2 := congrArg (fun X : sl ι K ↦ X.val p q) (hφ e f)
    rw [lie_single_single_swap hij] at h2
    change (φ h).val p q =
      δ * ((⁅φ e, f⁆ : sl ι K).val p q + (⁅e, φ f⁆ : sl ι K).val p q) at h2
    rw [val_lie_right_single_apply hij.symm, val_lie_single_apply hij] at h2
    exact h2

/-- Opposite-root entry vanishing, `(i, j)`-symmetry, and `δ ≠ 2⁻¹` vanishing for a
`δ`-derivation on an `sl₂`-triple when `(2 : K) ≠ 0` and `δ ∉ {1, -1}`. -/
private theorem sl2_root_relations_of_ne_one_neg_one
    (h2 : (2 : K) ≠ 0) {δ : K} (hδ1 : δ ≠ 1) (hδm1 : δ ≠ -1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    {i j : ι} (hij : i ≠ j) :
    (φ (single i j hij (1 : K))).val j i = 0 ∧
    (φ (single i j hij (1 : K))).val i j =
      (φ (single j i hij.symm (1 : K))).val j i ∧
    (δ ≠ (2 : K)⁻¹ → (φ (single i j hij (1 : K))).val i j = 0) := by
  obtain ⟨he_eq, hh_eq⟩ := sl2_triple_equations hφ hij
  obtain ⟨hf_eq, _⟩ := sl2_triple_equations hφ hij.symm
  have h1md : (1 : K) - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  have h1pd : (1 : K) + δ ≠ 0 := fun h0 ↦ hδm1 (by linear_combination h0)
  have hji_e : (φ (single i j hij (1 : K))).val j i = 0 := by
    have h := he_eq j i
    simp only [hij, hij.symm, ↓reduceIte] at h
    have hfac : (2 : K) * (1 + δ) * (φ (single i j hij (1 : K))).val j i = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 h1pd)
  have h_e_ij_rel : (2 : K) * (1 - δ) * (φ (single i j hij (1 : K))).val i j =
      δ * ((φ (singleSubSingle i j (1 : K))).val i i -
        (φ (singleSubSingle i j (1 : K))).val j j) := by
    have h := he_eq i j
    simp only [hij, hij.symm, ↓reduceIte] at h
    linear_combination h
  have h_h_ii : (φ (singleSubSingle i j (1 : K))).val i i =
      δ * ((φ (single i j hij (1 : K))).val i j + (φ (single j i hij.symm (1 : K))).val j i) := by
    have h := hh_eq i i
    simp only [hij, ↓reduceIte] at h
    linear_combination h
  have h_h_jj : (φ (singleSubSingle i j (1 : K))).val j j =
      -δ * ((φ (single i j hij (1 : K))).val i j + (φ (single j i hij.symm (1 : K))).val j i) := by
    have h := hh_eq j j
    simp only [hij.symm, ↓reduceIte] at h
    linear_combination h
  have h_f_ji_rel : (2 : K) * (1 - δ) * (φ (single j i hij.symm (1 : K))).val j i =
      δ * ((φ (singleSubSingle i j (1 : K))).val i i -
        (φ (singleSubSingle i j (1 : K))).val j j) := by
    have h := hf_eq j i
    simp only [hij, hij.symm, ↓reduceIte] at h
    have hneg : singleSubSingle j i (1 : K) = -singleSubSingle i j (1 : K) := by
      apply Subtype.ext; simp [val_singleSubSingle]
    have hvi : (φ (singleSubSingle j i (1 : K))).val i i =
        -(φ (singleSubSingle i j (1 : K))).val i i := by
      rw [hneg, map_neg, NegMemClass.coe_neg, Matrix.neg_apply]
    have hvj : (φ (singleSubSingle j i (1 : K))).val j j =
        -(φ (singleSubSingle i j (1 : K))).val j j := by
      rw [hneg, map_neg, NegMemClass.coe_neg, Matrix.neg_apply]
    rw [hvi, hvj] at h
    linear_combination h
  have h_ef_eq : (φ (single i j hij (1 : K))).val i j =
      (φ (single j i hij.symm (1 : K))).val j i := by
    have hfac : (2 : K) * (1 - δ) * ((φ (single i j hij (1 : K))).val i j -
        (φ (single j i hij.symm (1 : K))).val j i) = 0 := by
      linear_combination h_e_ij_rel - h_f_ji_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 h1md))
  refine ⟨hji_e, h_ef_eq, fun hδhalf ↦ ?_⟩
  have hfac : (2 : K) * (1 - 2 * δ) * (1 + δ) * (φ (single i j hij (1 : K))).val i j = 0 := by
    linear_combination h_e_ij_rel + δ * (h_h_ii - h_h_jj) - (2 : K) * δ ^ 2 * h_ef_eq
  have h1m2d : (1 : K) - 2 * δ ≠ 0 := by
    intro h0
    apply hδhalf
    have h2d : (2 : K) * δ = 1 := by linear_combination -h0
    exact eq_inv_of_mul_eq_one_right h2d
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero h2 h1m2d) h1pd)

/-- Diagonal entries of `φ (single a b 1)` vanish whenever `(2 : K) ≠ 0` and `δ ∉ {1, -1}`. -/
private theorem diag_apply_single_eq_zero_of_ne_one_neg_one
    (h2 : (2 : K) ≠ 0) {δ : K} (hδ1 : δ ≠ 1) (hδm1 : δ ≠ -1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    {a b : ι} (hab : a ≠ b) (r : ι) :
    (φ (single a b hab (1 : K))).val r r = 0 := by
  have h1md : (1 : K) - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  have h1pd : (1 : K) + δ ≠ 0 := fun h0 ↦ hδm1 (by linear_combination h0)
  obtain ⟨hab_eq, hhab_eq⟩ := sl2_triple_equations hφ hab
  by_cases hra : r = a
  · subst hra
    have h_ba : (φ (singleSubSingle r b (1 : K))).val b r =
        δ * ((φ (single r b hab (1 : K))).val b b - (φ (single r b hab (1 : K))).val r r) := by
      have h := hhab_eq b r; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
    have h_rr : (2 : K) * (φ (single r b hab (1 : K))).val r r =
        -δ * (φ (singleSubSingle r b (1 : K))).val b r := by
      have h := hab_eq r r; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
    have h_bb : (2 : K) * (φ (single r b hab (1 : K))).val b b =
        δ * (φ (singleSubSingle r b (1 : K))).val b r := by
      have h := hab_eq b b; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
    have hfac : (2 : K) * (1 - δ) * (1 + δ) * (φ (singleSubSingle r b (1 : K))).val b r = 0 := by
      linear_combination (2 : K) * h_ba + δ * (h_bb - h_rr)
    have hbr0 : (φ (singleSubSingle r b (1 : K))).val b r = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero h2 h1md) h1pd)
    rw [hbr0, mul_zero] at h_rr
    exact (mul_eq_zero.mp h_rr).resolve_left h2
  · by_cases hrb : r = b
    · subst hrb
      have h_ba : (φ (singleSubSingle a r (1 : K))).val r a =
          δ * ((φ (single a r hab (1 : K))).val r r - (φ (single a r hab (1 : K))).val a a) := by
        have h := hhab_eq r a; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
      have h_aa : (2 : K) * (φ (single a r hab (1 : K))).val a a =
          -δ * (φ (singleSubSingle a r (1 : K))).val r a := by
        have h := hab_eq a a; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
      have h_rr : (2 : K) * (φ (single a r hab (1 : K))).val r r =
          δ * (φ (singleSubSingle a r (1 : K))).val r a := by
        have h := hab_eq r r; simp only [hab, hab.symm, ↓reduceIte] at h; linear_combination h
      have hfac : (2 : K) * (1 - δ) * (1 + δ) *
          (φ (singleSubSingle a r (1 : K))).val r a = 0 := by
        linear_combination (2 : K) * h_ba + δ * (h_rr - h_aa)
      have hbr0 : (φ (singleSubSingle a r (1 : K))).val r a = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero h2 h1md) h1pd)
      rw [hbr0, mul_zero] at h_rr
      exact (mul_eq_zero.mp h_rr).resolve_left h2
    · have h := hab_eq r r
      simp only [hra, hrb, Ne.symm hra, Ne.symm hrb, ↓reduceIte] at h
      have h0 : (2 : K) * (φ (single a b hab (1 : K))).val r r = 0 := by linear_combination h
      exact (mul_eq_zero.mp h0).resolve_left h2

/-- When `δ ≠ 1` and `δ ≠ -1` and `(2 : K) ≠ 0`, for every `i ≠ j`, `φ (single i j 1)` is a
scalar multiple of `single i j 1`, with equal diagonal coefficients for `(i, j)` and `(j, i)`,
and vanishes if `δ ≠ 2⁻¹`. -/
private theorem apply_single_eq_smul_single_of_ne_one_neg_one
    (h2 : (2 : K) ≠ 0) {δ : K} (hδ1 : δ ≠ 1) (hδm1 : δ ≠ -1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    {i j : ι} (hij : i ≠ j) :
    φ (single i j hij (1 : K)) =
      ((φ (single i j hij (1 : K))).val i j) • single i j hij (1 : K) ∧
    (φ (single i j hij (1 : K))).val i j =
      (φ (single j i hij.symm (1 : K))).val j i ∧
    (δ ≠ (2 : K)⁻¹ → (φ (single i j hij (1 : K))).val i j = 0) := by
  obtain ⟨he_eq, _⟩ := sl2_triple_equations hφ hij
  have h1md : (1 : K) - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  obtain ⟨hji_e, h_ef_eq, h_e_ij_zero_of_ne⟩ :=
    sl2_root_relations_of_ne_one_neg_one h2 hδ1 hδm1 hφ hij
  have h_all_diag_zero : ∀ {a b : ι} (hab : a ≠ b) (r : ι),
      (φ (single a b hab (1 : K))).val r r = 0 :=
    fun hab r ↦ diag_apply_single_eq_zero_of_ne_one_neg_one h2 hδ1 hδm1 hφ hab r
  refine ⟨?_, h_ef_eq, h_e_ij_zero_of_ne⟩
  apply Subtype.ext
  ext p q
  simp only [SetLike.val_smul, val_single, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hpq : p = i ∧ q = j
  · rcases hpq with ⟨rfl, rfl⟩
    simp
  · have hpq' : ¬(i = p ∧ j = q) := fun ⟨h1, h2'⟩ ↦ hpq ⟨h1.symm, h2'.symm⟩
    rw [ite_eq_right hpq', mul_zero]
    by_cases hpq_diag : p = q
    · subst hpq_diag
      exact h_all_diag_zero hij p
    · by_cases hpi : p = i
      · subst hpi
        have hqj : q ≠ j := fun h ↦ hpq ⟨rfl, h⟩
        by_cases hδ0 : δ = 0
        · have h := he_eq p q
          rw [hδ0, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_left h2
        · have hcomm : ⁅single p j hij (1 : K), single q j hqj (1 : K)⁆ = 0 := by
            apply Subtype.ext
            rw [lie_single_single_sl hij hqj]
            simp [Ne.symm hqj, hij.symm]
          have h0 := congrArg (fun X : sl ι K ↦ X.val p j)
            (hφ (single p j hij (1 : K)) (single q j hqj (1 : K)))
          rw [hcomm, map_zero] at h0
          change (0 : K) = δ * ((⁅φ (single p j hij (1 : K)), single q j hqj (1 : K)⁆ :
              sl ι K).val p j +
            (⁅single p j hij (1 : K), φ (single q j hqj (1 : K))⁆ : sl ι K).val p j) at h0
          rw [val_lie_right_single_apply hqj, val_lie_single_apply hij] at h0
          simp only [↓reduceIte, hpq_diag, h_all_diag_zero hqj j, h_all_diag_zero hqj p,
            sub_zero, add_zero] at h0
          exact (mul_eq_zero.mp h0.symm).resolve_left hδ0
      · by_cases hqj : q = j
        · subst hqj
          by_cases hδ0 : δ = 0
          · have h := he_eq p q
            rw [hδ0, zero_mul] at h
            exact (mul_eq_zero.mp h).resolve_left h2
          · have hip : i ≠ p := Ne.symm hpi
            have hcomm : ⁅single i q hij (1 : K), single i p hip (1 : K)⁆ = 0 := by
              apply Subtype.ext
              rw [lie_single_single_sl hij hip]
              simp [hij.symm, hpi]
            have h0 := congrArg (fun X : sl ι K ↦ X.val i q)
              (hφ (single i q hij (1 : K)) (single i p hip (1 : K)))
            rw [hcomm, map_zero] at h0
            change (0 : K) = δ * ((⁅φ (single i q hij (1 : K)), single i p hip (1 : K)⁆ :
                sl ι K).val i q +
              (⁅single i q hij (1 : K), φ (single i p hip (1 : K))⁆ : sl ι K).val i q) at h0
            rw [val_lie_right_single_apply hip, val_lie_single_apply hij] at h0
            simp only [↓reduceIte, Ne.symm hpq_diag, h_all_diag_zero hip q,
              h_all_diag_zero hip i, zero_sub, sub_zero, add_zero] at h0
            have h1 : δ * (φ (single i q hij (1 : K))).val p q = 0 := by linear_combination h0
            exact (mul_eq_zero.mp h1).resolve_left hδ0
        · by_cases hpj : p = j
          · subst hpj
            by_cases hqi : q = i
            · subst hqi; exact hji_e
            · have hbr : ⁅singleSubSingle q i (1 : K), single i p hij (1 : K)⁆ =
                  -single i p hij (1 : K) := by
                rw [lie_singleSubSingle_single_eq, ← neg_one_smul K]
                congr 1; simp only [↓reduceIte, hqi, hqj, hij]; ring
              have h0 := congrArg (fun X : sl ι K ↦ X.val p q)
                (hφ (singleSubSingle q i (1 : K)) (single i p hij (1 : K)))
              rw [hbr, map_neg, NegMemClass.coe_neg, Matrix.neg_apply] at h0
              change -(φ (single i p hij (1 : K))).val p q =
                δ * ((⁅φ (singleSubSingle q i (1 : K)), single i p hij (1 : K)⁆ :
                    sl ι K).val p q +
                  (⁅singleSubSingle q i (1 : K), φ (single i p hij (1 : K))⁆ :
                    sl ι K).val p q) at h0
              rw [val_lie_right_single_apply hij, val_lie_singleSubSingle_apply q i] at h0
              simp only [↓reduceIte, hqj, hpi, hij, Ne.symm hqi] at h0
              have hfac : (1 - δ) * (φ (single i p hij (1 : K))).val p q = 0 := by
                linear_combination -h0
              exact (mul_eq_zero.mp hfac).resolve_left h1md
          · by_cases hqi : q = i
            · subst hqi
              have hbr : ⁅singleSubSingle p j (1 : K), single q j hij (1 : K)⁆ =
                  single q j hij (1 : K) := by
                rw [lie_singleSubSingle_single_eq]
                convert one_smul K (single q j hij (1 : K))
                simp only [↓reduceIte, hpi, hpj, hij.symm]; ring
              have h0 := congrArg (fun X : sl ι K ↦ X.val p q)
                (hφ (singleSubSingle p j (1 : K)) (single q j hij (1 : K)))
              rw [hbr] at h0
              change (φ (single q j hij (1 : K))).val p q =
                δ * ((⁅φ (singleSubSingle p j (1 : K)), single q j hij (1 : K)⁆ :
                    sl ι K).val p q +
                  (⁅singleSubSingle p j (1 : K), φ (single q j hij (1 : K))⁆ :
                    sl ι K).val p q) at h0
              rw [val_lie_right_single_apply hij, val_lie_singleSubSingle_apply p j] at h0
              simp only [↓reduceIte, hij, hpi, Ne.symm hpj, Ne.symm hqj] at h0
              have hfac : (1 - δ) * (φ (single q j hij (1 : K))).val p q = 0 := by
                linear_combination h0
              exact (mul_eq_zero.mp hfac).resolve_left h1md
            · have h := he_eq p q
              simp only [hqj, hpi, Ne.symm hpi, Ne.symm hpj, Ne.symm hqi, Ne.symm hqj,
                ↓reduceIte] at h
              have h0 : (2 : K) * (φ (single i j hij (1 : K))).val p q = 0 := by
                linear_combination h
              exact (mul_eq_zero.mp h0).resolve_left h2

/-- **Filippov's vanishing theorem for `δ ∉ {-1, 2⁻¹, 1}`**: over any field `K` with `(2 : K) ≠ 0`,
every `δ`-derivation of `sl ι K` with `δ ≠ 1`, `δ ≠ -1`, and `δ ≠ 2⁻¹` vanishes. -/
theorem eq_zero_of_isDeltaDerivation_of_ne (h2 : (2 : K) ≠ 0) {δ : K}
    (hδ1 : δ ≠ 1) (hδm1 : δ ≠ -1) (hδhalf : δ ≠ (2 : K)⁻¹)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ) :
    φ = 0 := by
  refine eq_zero_of_apply_single_eq_zero hφ fun i j hij ↦ ?_
  obtain ⟨heq, _, hzero⟩ := apply_single_eq_smul_single_of_ne_one_neg_one h2 hδ1 hδm1 hφ hij
  rw [heq, hzero hδhalf, zero_smul]

omit [DecidableEq ι] in
/-- Helper picking a third distinct index when `3 ≤ Fintype.card ι`. -/
private theorem exists_third_ne (hcard : 3 ≤ Fintype.card ι) (a b : ι) :
    ∃ k : ι, k ≠ a ∧ k ≠ b := by
  classical
  have hcs : ({a, b} : Finset ι).card < Fintype.card ι := by
    calc ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two
      _ < 3 := by norm_num
      _ ≤ Fintype.card ι := hcard
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk⟩

/-- Off-row-`a`, off-column-`b` entries of `φ (single a b 1)` vanish for a `(-1)`-derivation when
`3 ≤ Fintype.card ι` and `(2 : K) ≠ 0`. -/
private theorem off_away_eq_zero_of_neg_one
    (h2 : (2 : K) ≠ 0) (hcard : 3 ≤ Fintype.card ι)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation (-1 : K) φ)
    {a b : ι} (hab : a ≠ b) (p q : ι) (hpa : p ≠ a) (hqb : q ≠ b) :
    (φ (single a b hab (1 : K))).val p q = 0 := by
  obtain ⟨hab_eq, _⟩ := sl2_triple_equations hφ hab
  by_cases hpq_diag : p = q
  · subst hpq_diag
    have h := hab_eq p p
    simp only [hpa, hqb, Ne.symm hpa, Ne.symm hqb, ↓reduceIte] at h
    have h0 : (2 : K) * (φ (single a b hab (1 : K))).val p p = 0 := by linear_combination h
    exact (mul_eq_zero.mp h0).resolve_left h2
  · by_cases hpb : p = b
    · subst hpb
      by_cases hqa : q = a
      · subst hqa
        obtain ⟨k, hka, hkb⟩ := exists_third_ne hcard q p
        have hbr := lie_single_single_trans (K := K) hka.symm hkb hab
        have h0 := congrArg (fun X : sl ι K ↦ X.val p q)
          (hφ (single q k hka.symm (1 : K)) (single k p hkb (1 : K)))
        rw [hbr] at h0
        change (φ (single q p hab (1 : K))).val p q =
          (-1 : K) * ((⁅φ (single q k hka.symm (1 : K)), single k p hkb (1 : K)⁆ :
              sl ι K).val p q +
            (⁅single q k hka.symm (1 : K), φ (single k p hkb (1 : K))⁆ :
              sl ι K).val p q) at h0
        rw [val_lie_right_single_apply hkb, val_lie_single_apply hka.symm] at h0
        simp only [hab, hpa, hkb.symm, hka.symm, ↓reduceIte] at h0
        linear_combination h0
      · have hbr : ⁅singleSubSingle q a (1 : K), single a p hab (1 : K)⁆ =
            -single a p hab (1 : K) := by
          rw [lie_singleSubSingle_single_eq, ← neg_one_smul K]
          congr 1; simp only [↓reduceIte, hqa, hqb, hab]; ring
        have h0 := congrArg (fun X : sl ι K ↦ X.val p q)
          (hφ (singleSubSingle q a (1 : K)) (single a p hab (1 : K)))
        rw [hbr, map_neg, NegMemClass.coe_neg, Matrix.neg_apply] at h0
        change -(φ (single a p hab (1 : K))).val p q =
          (-1 : K) * ((⁅φ (singleSubSingle q a (1 : K)), single a p hab (1 : K)⁆ :
              sl ι K).val p q +
            (⁅singleSubSingle q a (1 : K), φ (single a p hab (1 : K))⁆ :
              sl ι K).val p q) at h0
        rw [val_lie_right_single_apply hab, val_lie_singleSubSingle_apply q a] at h0
        simp only [↓reduceIte, hqb, hpa, hab, Ne.symm hqa] at h0
        have hfac : (2 : K) * (φ (single a p hab (1 : K))).val p q = 0 := by
          linear_combination -h0
        exact (mul_eq_zero.mp hfac).resolve_left h2
    · by_cases hqa : q = a
      · subst hqa
        have hbr : ⁅singleSubSingle p b (1 : K), single q b hab (1 : K)⁆ =
            single q b hab (1 : K) := by
          rw [lie_singleSubSingle_single_eq]
          convert one_smul K (single q b hab (1 : K))
          simp only [↓reduceIte, hpa, hpb, hab.symm]; ring
        have h0 := congrArg (fun X : sl ι K ↦ X.val p q)
          (hφ (singleSubSingle p b (1 : K)) (single q b hab (1 : K)))
        rw [hbr] at h0
        change (φ (single q b hab (1 : K))).val p q =
          (-1 : K) * ((⁅φ (singleSubSingle p b (1 : K)), single q b hab (1 : K)⁆ :
              sl ι K).val p q +
            (⁅singleSubSingle p b (1 : K), φ (single q b hab (1 : K))⁆ :
              sl ι K).val p q) at h0
        rw [val_lie_right_single_apply hab, val_lie_singleSubSingle_apply p b] at h0
        simp only [↓reduceIte, hab, hpa, Ne.symm hpb, Ne.symm hqb] at h0
        have hfac : (2 : K) * (φ (single q b hab (1 : K))).val p q = 0 := by
          linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left h2
      · have h := hab_eq p q
        simp only [hqb, hpa, Ne.symm hpa, Ne.symm hpb, Ne.symm hqa, Ne.symm hqb,
          ↓reduceIte] at h
        have h0 : (2 : K) * (φ (single a b hab (1 : K))).val p q = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp h0).resolve_left h2

/-- Diagonal entries of `φ (single a b 1)` vanish for a `(-1)`-derivation when
`3 ≤ Fintype.card ι` and `(2 : K) ≠ 0`. -/
private theorem diag_apply_single_eq_zero_of_neg_one
    (h2 : (2 : K) ≠ 0) (hcard : 3 ≤ Fintype.card ι)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation (-1 : K) φ)
    {a b : ι} (hab : a ≠ b) (r : ι) :
    (φ (single a b hab (1 : K))).val r r = 0 := by
  have hoff_away : ∀ {u v : ι} (huv : u ≠ v) (p q : ι),
      p ≠ u → q ≠ v → (φ (single u v huv (1 : K))).val p q = 0 :=
    fun huv p q hpu hqv ↦ off_away_eq_zero_of_neg_one h2 hcard hφ huv p q hpu hqv
  have hbb_zero : ∀ {u v : ι} (huv : u ≠ v), (φ (single u v huv (1 : K))).val v v = 0 := by
    intro u v huv
    obtain ⟨k, hku, hkv⟩ := exists_third_ne hcard u v
    have hcomm1 : ⁅single u v huv (1 : K), single k v hkv (1 : K)⁆ = 0 := by
      apply Subtype.ext; rw [lie_single_single_sl huv hkv]; simp [hkv.symm, huv.symm]
    have eq1 := congrArg (fun X : sl ι K ↦ X.val k v)
      (hφ (single u v huv (1 : K)) (single k v hkv (1 : K)))
    rw [hcomm1, map_zero] at eq1
    change (0 : K) = (-1 : K) *
      ((⁅φ (single u v huv (1 : K)), single k v hkv (1 : K)⁆ : sl ι K).val k v +
        (⁅single u v huv (1 : K), φ (single k v hkv (1 : K))⁆ : sl ι K).val k v) at eq1
    rw [val_lie_right_single_apply hkv, val_lie_single_apply huv] at eq1
    simp only [↓reduceIte, hku, hoff_away huv k k hku hkv] at eq1
    have hbr2 : ⁅singleSubSingle u k (1 : K), single u v huv (1 : K)⁆ =
        single u v huv (1 : K) := by
      rw [lie_singleSubSingle_single_eq]
      convert one_smul K (single u v huv (1 : K))
      simp only [↓reduceIte, huv, hku, hkv]; ring
    have eq2 := congrArg (fun X : sl ι K ↦ X.val v v)
      (hφ (singleSubSingle u k (1 : K)) (single u v huv (1 : K)))
    rw [hbr2] at eq2
    change (φ (single u v huv (1 : K))).val v v = (-1 : K) *
      ((⁅φ (singleSubSingle u k (1 : K)), single u v huv (1 : K)⁆ : sl ι K).val v v +
        (⁅singleSubSingle u k (1 : K), φ (single u v huv (1 : K))⁆ : sl ι K).val v v) at eq2
    rw [val_lie_right_single_apply huv, val_lie_singleSubSingle_apply u k] at eq2
    simp only [↓reduceIte, huv.symm, huv, hkv] at eq2
    have hbr3 : ⁅singleSubSingle u k (1 : K), single k v hkv (1 : K)⁆ =
        -single k v hkv (1 : K) := by
      rw [lie_singleSubSingle_single_eq, ← neg_one_smul K]
      congr 1; simp only [↓reduceIte, hku.symm, huv, hkv]; ring
    have eq3 := congrArg (fun X : sl ι K ↦ X.val k u)
      (hφ (singleSubSingle u k (1 : K)) (single k v hkv (1 : K)))
    rw [hbr3, map_neg, NegMemClass.coe_neg, Matrix.neg_apply] at eq3
    change -(φ (single k v hkv (1 : K))).val k u = (-1 : K) *
      ((⁅φ (singleSubSingle u k (1 : K)), single k v hkv (1 : K)⁆ : sl ι K).val k u +
        (⁅singleSubSingle u k (1 : K), φ (single k v hkv (1 : K))⁆ : sl ι K).val k u) at eq3
    rw [val_lie_right_single_apply hkv, val_lie_singleSubSingle_apply u k] at eq3
    simp only [↓reduceIte, huv, hku.symm, hku] at eq3
    have h4 : (2 : K) * (2 : K) * (φ (single u v huv (1 : K))).val v v = 0 := by
      linear_combination eq3 + eq2 - (3 : K) * eq1
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero h2 h2)
  by_cases hrb : r = b
  · subst hrb; exact hbb_zero hab
  · by_cases hra : r = a
    · subst hra
      have htr : ∑ s : ι, (φ (single r b hab (1 : K))).val s s = 0 :=
        (φ (single r b hab (1 : K))).property
      rw [Finset.sum_eq_single r] at htr
      · exact htr
      · intro s _ hsr
        by_cases hsb : s = b
        · subst hsb; exact hbb_zero hab
        · exact hoff_away hab s s hsr hsb
      · intro habs; exact (habs (Finset.mem_univ r)).elim
    · exact hoff_away hab r r hra hrb

/-- For `3 ≤ Fintype.card ι` and `δ ≠ 1` (over a field with `(2 : K) ≠ 0`), every `δ`-derivation
of `sl ι K` sends every `single i j 1` to a scalar multiple of `single i j 1`. -/
private theorem apply_single_eq_smul_single_of_three_le_card
    (h2 : (2 : K) ≠ 0) (hcard : 3 ≤ Fintype.card ι) {δ : K} (hδ1 : δ ≠ 1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    {i j : ι} (hij : i ≠ j) :
    φ (single i j hij (1 : K)) =
      ((φ (single i j hij (1 : K))).val i j) • single i j hij (1 : K) := by
  by_cases hδm1 : δ = -1
  · subst hδm1
    have hoff_away : ∀ {u v : ι} (huv : u ≠ v) (p q : ι),
        p ≠ u → q ≠ v → (φ (single u v huv (1 : K))).val p q = 0 :=
      fun huv p q hpu hqv ↦ off_away_eq_zero_of_neg_one h2 hcard hφ huv p q hpu hqv
    have hall_diag : ∀ {u v : ι} (huv : u ≠ v) (r : ι),
        (φ (single u v huv (1 : K))).val r r = 0 :=
      fun huv r ↦ diag_apply_single_eq_zero_of_neg_one h2 hcard hφ huv r
    apply Subtype.ext
    ext p q
    simp only [SetLike.val_smul, val_single, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hpq : p = i ∧ q = j
    · rcases hpq with ⟨rfl, rfl⟩; simp
    · have hpq' : ¬(i = p ∧ j = q) := fun ⟨h1, h2'⟩ ↦ hpq ⟨h1.symm, h2'.symm⟩
      rw [ite_eq_right hpq', mul_zero]
      by_cases hpq_diag : p = q
      · subst hpq_diag; exact hall_diag hij p
      · by_cases hpi : p = i
        · subst hpi
          have hqj : q ≠ j := fun h ↦ hpq ⟨rfl, h⟩
          have hcomm : ⁅single p j hij (1 : K), single q j hqj (1 : K)⁆ = 0 := by
            apply Subtype.ext; rw [lie_single_single_sl hij hqj]; simp [Ne.symm hqj, hij.symm]
          have h0 := congrArg (fun X : sl ι K ↦ X.val p j)
            (hφ (single p j hij (1 : K)) (single q j hqj (1 : K)))
          rw [hcomm, map_zero] at h0
          change (0 : K) = (-1 : K) *
            ((⁅φ (single p j hij (1 : K)), single q j hqj (1 : K)⁆ : sl ι K).val p j +
              (⁅single p j hij (1 : K), φ (single q j hqj (1 : K))⁆ : sl ι K).val p j) at h0
          rw [val_lie_right_single_apply hqj, val_lie_single_apply hij] at h0
          simp only [↓reduceIte, hpq_diag, hall_diag hqj j, hall_diag hqj p, sub_zero,
            add_zero] at h0
          linear_combination h0
        · by_cases hqj : q = j
          · subst hqj
            have hip : i ≠ p := Ne.symm hpi
            have hcomm : ⁅single i q hij (1 : K), single i p hip (1 : K)⁆ = 0 := by
              apply Subtype.ext; rw [lie_single_single_sl hij hip]; simp [hij.symm, hpi]
            have h0 := congrArg (fun X : sl ι K ↦ X.val i q)
              (hφ (single i q hij (1 : K)) (single i p hip (1 : K)))
            rw [hcomm, map_zero] at h0
            change (0 : K) = (-1 : K) *
              ((⁅φ (single i q hij (1 : K)), single i p hip (1 : K)⁆ : sl ι K).val i q +
                (⁅single i q hij (1 : K), φ (single i p hip (1 : K))⁆ : sl ι K).val i q) at h0
            rw [val_lie_right_single_apply hip, val_lie_single_apply hij] at h0
            simp only [↓reduceIte, Ne.symm hpq_diag, hall_diag hip q, hall_diag hip i,
              zero_sub, sub_zero, add_zero] at h0
            linear_combination -h0
          · exact hoff_away hij p q hpi hqj
  · exact (apply_single_eq_smul_single_of_ne_one_neg_one h2 hδ1 hδm1 hφ hij).1

/-- Diagonal coefficient of `φ (single i j 1)` at `(i, j)`, kept opaque to `rw [hsingle]`. -/
private def rootCoeff (φ : sl ι K →ₗ[K] sl ι K) {i j : ι} (hij : i ≠ j) : K :=
  (φ (single i j hij (1 : K))).val i j

/-- Root-coefficient identities (`hdiag_ij`, `hsymm`, `hpoly`, `hadj`) for a `δ`-derivation
diagonalizing all matrix units `single i j 1`. -/
private theorem rootCoeff_relations_of_apply_single_eq_smul
    (h2 : (2 : K) ≠ 0) {δ : K} (hδ1 : δ ≠ 1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    (hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K)) :
    (∀ {i j : ι} (hij : i ≠ j),
      φ (singleSubSingle i j (1 : K)) =
        (δ * (rootCoeff φ hij + rootCoeff φ hij.symm)) • singleSubSingle i j (1 : K)) ∧
    (∀ {i j : ι} (hij : i ≠ j), rootCoeff φ hij = rootCoeff φ hij.symm) ∧
    (∀ {i j : ι} (hij : i ≠ j),
      (2 : K) * (1 - 2 * δ) * (1 + δ) * rootCoeff φ hij = 0) ∧
    (∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (_hik : i ≠ k),
      (1 - δ) * rootCoeff φ hjk = (2 : K) * δ ^ 2 * rootCoeff φ hij) := by
  have h1md : (1 : K) - δ ≠ 0 := sub_ne_zero.mpr hδ1.symm
  have hdiag_ij : ∀ {i j : ι} (hij : i ≠ j),
      φ (singleSubSingle i j (1 : K)) =
        (δ * (rootCoeff φ hij + rootCoeff φ hij.symm)) • singleSubSingle i j (1 : K) := by
    intro i j hij
    rw [← lie_single_single_swap hij, hφ, hsingle hij, hsingle hij.symm,
      smul_lie, lie_smul, lie_single_single_swap hij, ← add_smul, smul_smul]
  have hrel_ij : ∀ {i j : ι} (hij : i ≠ j),
      (2 : K) * (1 - δ) * rootCoeff φ hij =
        (2 : K) * δ ^ 2 * (rootCoeff φ hij + rootCoeff φ hij.symm) := by
    intro i j hij
    have h1 := congrArg (fun X : sl ι K ↦ X.val i j)
      (hφ (singleSubSingle i j (1 : K)) (single i j hij (1 : K)))
    rw [lie_singleSubSingle_single_self hij, map_smul, hdiag_ij hij, hsingle hij,
      smul_lie, lie_smul, lie_singleSubSingle_single_self hij, ← add_smul, smul_smul,
      smul_smul] at h1
    simp only [SetLike.val_smul, val_single, Matrix.smul_apply, Matrix.single_apply,
      and_self, ↓reduceIte, smul_eq_mul, mul_one] at h1
    linear_combination h1
  have hsymm : ∀ {i j : ι} (hij : i ≠ j), rootCoeff φ hij = rootCoeff φ hij.symm := by
    intro i j hij
    have h_ij := hrel_ij hij
    have h_ji := hrel_ij hij.symm
    have hfac : (2 : K) * (1 - δ) * (rootCoeff φ hij - rootCoeff φ hij.symm) = 0 := by
      linear_combination h_ij - h_ji
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 h1md))
  have hpoly : ∀ {i j : ι} (hij : i ≠ j),
      (2 : K) * (1 - 2 * δ) * (1 + δ) * rootCoeff φ hij = 0 := by
    intro i j hij
    linear_combination hrel_ij hij - (2 : K) * δ ^ 2 * hsymm hij
  refine ⟨hdiag_ij, hsymm, hpoly, fun {i j k} hij hjk hik ↦ ?_⟩
  have hbr : ⁅singleSubSingle i j (1 : K), single j k hjk (1 : K)⁆ =
      -single j k hjk (1 : K) := by
    rw [lie_singleSubSingle_single_eq, ← neg_one_smul K]
    congr 1; simp only [↓reduceIte, hij, hik, hjk]; ring
  have h1 := congrArg (fun X : sl ι K ↦ X.val j k)
    (hφ (singleSubSingle i j (1 : K)) (single j k hjk (1 : K)))
  rw [hbr, map_neg, hdiag_ij hij, hsingle hjk, smul_lie, lie_smul, hbr,
    smul_neg, smul_neg, ← neg_add, ← add_smul, smul_neg, NegMemClass.coe_neg,
    NegMemClass.coe_neg, Matrix.neg_apply, Matrix.neg_apply] at h1
  simp only [SetLike.val_smul, Matrix.smul_apply, val_single, Matrix.single_apply, and_self,
    ↓reduceIte, smul_eq_mul, mul_one] at h1
  linear_combination -h1 - δ ^ 2 * hsymm hij

/-- Scalar-multiple conclusion at `δ = 2⁻¹` from diagonalization on all matrix units. -/
private theorem eq_smul_id_of_apply_single_eq_smul_inv_two
    (h2 : (2 : K) ≠ 0) {φ : sl ι K →ₗ[K] sl ι K}
    (hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K))
    (hdiag_ij : ∀ {i j : ι} (hij : i ≠ j),
      φ (singleSubSingle i j (1 : K)) =
        ((2 : K)⁻¹ * (rootCoeff φ hij + rootCoeff φ hij.symm)) • singleSubSingle i j (1 : K))
    (hsymm : ∀ {i j : ι} (hij : i ≠ j), rootCoeff φ hij = rootCoeff φ hij.symm)
    (hadj : ∀ {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (_hik : i ≠ k),
      (1 - (2 : K)⁻¹) * rootCoeff φ hjk = (2 : K) * ((2 : K)⁻¹) ^ 2 * rootCoeff φ hij) :
    ∃ c : K, φ = c • LinearMap.id := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    ext X p q
    have hsub : Subsingleton ι :=
      Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    have hpq : p = q := hsub.elim p q
    subst hpq
    have hX0 : X = 0 := by
      apply Subtype.ext
      ext a b
      have hab : a = b := hsub.elim a b
      subst hab
      have htr : ∑ k : ι, X.val k k = 0 := X.property
      have hsum : ∑ k : ι, X.val k k = X.val a a := by
        rw [Finset.sum_eq_single a]
        · intro k _ hka; exact (hka (hsub.elim k a)).elim
        · intro habs; exact (habs (Finset.mem_univ a)).elim
      rw [← hsum, htr]
      rfl
    simp [hX0]
  · obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card
      (lt_of_lt_of_le (by norm_num) hge)
    let c := rootCoeff φ hij₀
    have hall_eq : ∀ {a b : ι} (hab : a ≠ b), rootCoeff φ hab = c := by
      have hshare : ∀ {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
          rootCoeff φ hvw = rootCoeff φ huv := by
        intro u v w huv hvw huw
        have h := hadj huv hvw huw
        have hlhs : (2 : K) * (1 - (2 : K)⁻¹) = 1 := by linear_combination -h2inv
        have hrhs : (2 : K) * ((2 : K) * ((2 : K)⁻¹) ^ 2) = 1 := by
          calc (2 : K) * ((2 : K) * ((2 : K)⁻¹) ^ 2)
            _ = ((2 : K) * (2 : K)⁻¹) * ((2 : K) * (2 : K)⁻¹) := by ring
            _ = 1 * 1 := by rw [h2inv]
            _ = 1 := one_mul 1
        have h2mul : rootCoeff φ hvw - rootCoeff φ huv = 0 := by
          calc rootCoeff φ hvw - rootCoeff φ huv
            _ = ((2 : K) * (1 - (2 : K)⁻¹)) * rootCoeff φ hvw -
                ((2 : K) * ((2 : K) * ((2 : K)⁻¹) ^ 2)) * rootCoeff φ huv := by
                  rw [hlhs, hrhs, one_mul, one_mul]
            _ = (2 : K) * ((1 - (2 : K)⁻¹) * rootCoeff φ hvw -
                  (2 : K) * ((2 : K)⁻¹) ^ 2 * rootCoeff φ huv) := by ring
            _ = 0 := by
                  have hsub0 : (1 - (2 : K)⁻¹) * rootCoeff φ hvw -
                      (2 : K) * ((2 : K)⁻¹) ^ 2 * rootCoeff φ huv = 0 := by
                    linear_combination h
                  rw [hsub0, mul_zero]
        exact sub_eq_zero.mp h2mul
      intro a b hab
      by_cases hai : a = i₀
      · subst hai
        by_cases hbj : b = j₀
        · subst hbj; rfl
        · rw [hsymm hab]
          exact (hshare hab.symm hij₀ hbj).symm
      · by_cases hbi : b = i₀
        · subst hbi
          by_cases haj : a = j₀
          · subst haj; exact (hsymm hij₀).symm
          · exact (hshare hab hij₀ haj).symm
        · have h1 : rootCoeff φ hab = rootCoeff φ hbi := (hshare hab hbi hai).symm
          rw [h1]
          by_cases hbj : b = j₀
          · subst hbj; exact (hsymm hij₀).symm
          · exact (hshare hbi hij₀ hbj).symm
    refine ⟨c, ?_⟩
    have hsingle_c : ∀ (a b : ι) (hab : a ≠ b),
        φ (single a b hab (1 : K)) = c • single a b hab (1 : K) := fun a b hab ↦ by
      rw [hsingle hab, hall_eq hab]
    have hdiag_c : ∀ (a b : ι),
        φ (singleSubSingle a b (1 : K)) = c • singleSubSingle a b (1 : K) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have h0 : singleSubSingle a a (1 : K) = 0 := by
          apply Subtype.ext; simp [val_singleSubSingle]
        rw [h0, map_zero, smul_zero]
      · rw [hdiag_ij hab, hall_eq hab, hall_eq (Ne.symm hab)]
        congr 1
        calc (2 : K)⁻¹ * (c + c) = ((2 : K) * (2 : K)⁻¹) * c := by ring
          _ = 1 * c := by rw [h2inv]
          _ = c := one_mul c
    ext X p q
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    have hφX : φ X = c • X := by
      rw [sl_eq_sum_single_add_singleSubSingle i₀ X, map_add, map_sum, map_sum, smul_add,
        Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, hsingle_c t.val.1 t.val.2 t.property, smul_comm]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hdiag_c k i₀, smul_comm]
    rw [hφX]

/-- Core scalar-diagonalization theorem: if `φ` is a `δ`-derivation of `sl ι K` (`(2 : K) ≠ 0`,
`δ ≠ 1`) sending every `single i j 1` to `rootCoeff φ hij • single i j 1`, then:
- when `δ = 2⁻¹`, `φ = c • LinearMap.id` for some `c : K`;
- when `3 ≤ card ι` and `δ = -1 ≠ 2⁻¹`, `φ = 0`. -/
private theorem classify_of_apply_single_eq_smul (h2 : (2 : K) ≠ 0) {δ : K} (hδ1 : δ ≠ 1)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ)
    (hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K)) :
    (∀ {i j : ι} (hij : i ≠ j), rootCoeff φ hij = rootCoeff φ hij.symm) ∧
    (∀ {i j : ι} (hij : i ≠ j), (2 : K) * (1 - 2 * δ) * (1 + δ) * rootCoeff φ hij = 0) ∧
    (3 ≤ Fintype.card ι → δ = -1 → δ ≠ (2 : K)⁻¹ →
      ∀ {i j : ι} (hij : i ≠ j), rootCoeff φ hij = 0) ∧
    (δ = (2 : K)⁻¹ → ∃ c : K, φ = c • LinearMap.id) := by
  obtain ⟨hdiag_ij, hsymm, hpoly, hadj⟩ :=
    rootCoeff_relations_of_apply_single_eq_smul h2 hδ1 hφ hsingle
  refine ⟨hsymm, hpoly, ?_, ?_⟩
  · intro hcard hm1 hnhalf i j hij
    have h3 : (3 : K) ≠ 0 := by
      intro h30
      apply hnhalf
      have h2d : (2 : K) * δ = 1 := by rw [hm1]; linear_combination -h30
      exact eq_inv_of_mul_eq_one_right h2d
    obtain ⟨k, hki, hkj⟩ := exists_third_ne hcard i j
    have hjk : j ≠ k := Ne.symm hkj
    have hik : i ≠ k := Ne.symm hki
    have hadj1 := hadj hij hjk hik
    have hadj2 := hadj hij.symm hik hjk
    have htrans := congrArg (fun X : sl ι K ↦ X.val i k)
      (hφ (single i j hij (1 : K)) (single j k hjk (1 : K)))
    rw [lie_single_single_trans hij hjk hik, hsingle hik, hsingle hij, hsingle hjk,
      smul_lie, lie_smul, lie_single_single_trans hij hjk hik, ← add_smul, smul_smul] at htrans
    simp only [SetLike.val_smul, val_single, Matrix.smul_apply, Matrix.single_apply,
      and_self, ↓reduceIte, smul_eq_mul, mul_one] at htrans
    rw [hm1] at hadj1 hadj2 htrans
    have hs := hsymm hij
    have hfac : (2 : K) * (3 : K) * rootCoeff φ hij = 0 := by
      linear_combination (2 : K) * htrans - hadj1 - hadj2 + (2 : K) * hs
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h2 h3)
  · intro hhalf
    subst hhalf
    exact eq_smul_id_of_apply_single_eq_smul_inv_two h2 hsingle hdiag_ij hsymm hadj

/-- **Filippov's `(-1)`-derivation theorem for `3 ≤ Fintype.card ι`**: over any field `K` with
`(2 : K) ≠ 0` and `(3 : K) ≠ 0`, if `3 ≤ Fintype.card ι`, every `(-1)`-derivation of `sl ι K`
vanishes. -/
theorem eq_zero_of_isDeltaDerivation_neg_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hcard : 3 ≤ Fintype.card ι) {φ : sl ι K →ₗ[K] sl ι K}
    (hφ : IsDeltaDerivation (-1 : K) φ) :
    φ = 0 := by
  have hm1_ne_one : (-1 : K) ≠ 1 := by
    intro h; exact h2 (by linear_combination -h)
  have hm1_ne_half : (-1 : K) ≠ (2 : K)⁻¹ := by
    intro h
    have h2m1 : (2 : K) * (-1) = 1 := by
      have := congrArg ((2 : K) * ·) h
      rwa [mul_inv_cancel₀ h2] at this
    exact h3 (by linear_combination -h2m1)
  have hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K) :=
    fun hij ↦ apply_single_eq_smul_single_of_three_le_card h2 hcard hm1_ne_one hφ hij
  obtain ⟨_, _, hm1_zero, _⟩ := classify_of_apply_single_eq_smul h2 hm1_ne_one hφ hsingle
  refine eq_zero_of_apply_single_eq_zero hφ fun i j hij ↦ ?_
  rw [hsingle hij, hm1_zero hcard rfl hm1_ne_half hij, zero_smul]

/-- **Unified Filippov vanishing theorem for `sl ι K` (`3 ≤ Fintype.card ι`)**: over any field `K`
with `(2 : K) ≠ 0`, if `3 ≤ Fintype.card ι` and `δ ∉ ({2⁻¹, 1} : Set K)`, every `δ`-derivation of
`sl ι K` vanishes. (Note that `δ ≠ 2⁻¹` automatically excludes `-1 = 2⁻¹` in characteristic `3`.) -/
theorem eq_zero_of_isDeltaDerivation (h2 : (2 : K) ≠ 0) (hcard : 3 ≤ Fintype.card ι)
    {δ : K} (hδ1 : δ ≠ 1) (hδhalf : δ ≠ (2 : K)⁻¹)
    {φ : sl ι K →ₗ[K] sl ι K} (hφ : IsDeltaDerivation δ φ) :
    φ = 0 := by
  by_cases hδm1 : δ = -1
  · subst hδm1
    have h3 : (3 : K) ≠ 0 := by
      intro h30
      apply hδhalf
      have h2d : (2 : K) * (-1) = 1 := by linear_combination -h30
      exact eq_inv_of_mul_eq_one_right h2d
    exact eq_zero_of_isDeltaDerivation_neg_one h2 h3 hcard hφ
  · exact eq_zero_of_isDeltaDerivation_of_ne h2 hδ1 hδm1 hδhalf hφ

/-- **Filippov's `2⁻¹`-derivation (centroid) theorem for `3 ≤ Fintype.card ι`**: over any field `K`
with `(2 : K) ≠ 0`, if `3 ≤ Fintype.card ι`, every `2⁻¹`-derivation of `sl ι K` is a scalar
multiple of `LinearMap.id`. -/
theorem exists_eq_smul_id_of_isDeltaDerivation_inv_two (h2 : (2 : K) ≠ 0)
    (hcard : 3 ≤ Fintype.card ι) {φ : sl ι K →ₗ[K] sl ι K}
    (hφ : IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, φ = c • LinearMap.id := by
  have hδ1 : (2 : K)⁻¹ ≠ 1 := by
    intro h
    have h12 : (1 : K) = 2 := by
      have := congrArg ((2 : K) * ·) h
      rwa [mul_inv_cancel₀ h2, mul_one] at this
    exact one_ne_zero (by linear_combination -h12)
  have hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K) :=
    fun hij ↦ apply_single_eq_smul_single_of_three_le_card h2 hcard hδ1 hφ hij
  exact (classify_of_apply_single_eq_smul h2 hδ1 hφ hsingle).2.2.2 rfl

/-- **Filippov's `2⁻¹`-derivation theorem for arbitrary `ι` when `(3 : K) ≠ 0`**: over any field
`K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`, every `2⁻¹`-derivation of `sl ι K` (for any finite index
type `ι`, including `card ι = 2`) is a scalar multiple of `LinearMap.id`. -/
theorem exists_eq_smul_id_of_isDeltaDerivation_inv_two_of_ne_zero (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) {φ : sl ι K →ₗ[K] sl ι K}
    (hφ : IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, φ = c • LinearMap.id := by
  have hδ1 : (2 : K)⁻¹ ≠ 1 := by
    intro h
    have h12 : (1 : K) = 2 := by
      have := congrArg ((2 : K) * ·) h
      rwa [mul_inv_cancel₀ h2, mul_one] at this
    exact one_ne_zero (by linear_combination -h12)
  have hδm1 : (2 : K)⁻¹ ≠ -1 := by
    intro h
    have h1m2 : (1 : K) = -2 := by
      have := congrArg ((2 : K) * ·) h
      rw [mul_inv_cancel₀ h2] at this
      linear_combination this
    exact h3 (by linear_combination h1m2)
  have hsingle : ∀ {i j : ι} (hij : i ≠ j),
      φ (single i j hij (1 : K)) = rootCoeff φ hij • single i j hij (1 : K) :=
    fun hij ↦ (apply_single_eq_smul_single_of_ne_one_neg_one h2 hδ1 hδm1 hφ hij).1
  exact (classify_of_apply_single_eq_smul h2 hδ1 hφ hsingle).2.2.2 rfl

/-- Submodule form of Filippov's `2⁻¹`-derivation classification on `sl ι K` (`3 ≤ card ι`):
`deltaDerivationSubmodule K (sl ι K) 2⁻¹ = K ∙ LinearMap.id`. -/
theorem deltaDerivationSubmodule_inv_two_eq_span_id (h2 : (2 : K) ≠ 0)
    (hcard : 3 ≤ Fintype.card ι) :
    deltaDerivationSubmodule K (sl ι K) ((2 : K)⁻¹) =
      Submodule.span K {(LinearMap.id : Module.End K (sl ι K))} := by
  ext φ
  rw [mem_deltaDerivationSubmodule_iff, Submodule.mem_span_singleton]
  constructor
  · intro hφ
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_isDeltaDerivation_inv_two h2 hcard hφ
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ h2) c

/-- Submodule form of Filippov's vanishing theorem on `sl ι K` (`3 ≤ card ι`):
for `δ ∉ {2⁻¹, 1}`, `deltaDerivationSubmodule K (sl ι K) δ = ⊥`. -/
theorem deltaDerivationSubmodule_eq_bot (h2 : (2 : K) ≠ 0) (hcard : 3 ≤ Fintype.card ι)
    {δ : K} (hδ1 : δ ≠ 1) (hδhalf : δ ≠ (2 : K)⁻¹) :
    deltaDerivationSubmodule K (sl ι K) δ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  exact eq_zero_of_isDeltaDerivation h2 hcard hδ1 hδhalf hφ

end SlClassification

/-! ### 4. Sharpness witness: nonzero `(-1)`-derivation on `sl (Fin 2) R` -/

section Sl2Sharpness

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- Explicit `(-1)`-derivation on `sl (Fin 2) R` sending `E₀₁ ↦ E₁₀`, `E₁₀ ↦ 0`, and `H ↦ 0`
(i.e. `A ↦ A₀₁ • E₁₀`), witnessing that the rank assumption `3 ≤ Fintype.card ι` in
`eq_zero_of_isDeltaDerivation_neg_one` is sharp. -/
def slFinTwoNegOneDeriv : sl (Fin 2) R →ₗ[R] sl (Fin 2) R where
  toFun A := A.val 0 1 • single (1 : Fin 2) 0 (by decide) (1 : R)
  map_add' A B := by simp [add_smul]
  map_smul' r A := by simp [mul_smul]

@[simp, grind =]
theorem slFinTwoNegOneDeriv_apply (A : sl (Fin 2) R) :
    slFinTwoNegOneDeriv R A = A.val 0 1 • single (1 : Fin 2) 0 (by decide) (1 : R) := rfl

/-- `slFinTwoNegOneDeriv R` is a `(-1)`-derivation of `sl (Fin 2) R` over every commutative ring
`R`. -/
theorem isDeltaDerivation_slFinTwoNegOneDeriv :
    IsDeltaDerivation (-1 : R) (slFinTwoNegOneDeriv R) := by
  intro X Y
  apply Subtype.ext
  ext i j
  have hXY : ⁅X, Y⁆.val 0 1 =
      (X.val 0 0 - X.val 1 1) * Y.val 0 1 - (Y.val 0 0 - Y.val 1 1) * X.val 0 1 := by
    rw [sl_bracket]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    ring
  have htrX : X.val 1 1 = -X.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero X
  have htrY : Y.val 1 1 = -Y.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero Y
  have hadd : ∀ U V : sl (Fin 2) R, (U + V).val = U.val + V.val := fun _ _ ↦ rfl
  simp only [slFinTwoNegOneDeriv_apply, NegMemClass.coe_neg, one_smul, neg_smul]
  rw [hadd]
  simp only [SetLike.val_smul, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    val_single, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.single_apply, smul_eq_mul,
    htrX, htrY]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over any nontrivial commutative ring `R`, `slFinTwoNegOneDeriv R ≠ 0`. -/
theorem slFinTwoNegOneDeriv_ne_zero [Nontrivial R] :
    slFinTwoNegOneDeriv R ≠ 0 := by
  intro h0
  have h1 := congrArg (fun φ : sl (Fin 2) R →ₗ[R] sl (Fin 2) R ↦
    (φ (single (0 : Fin 2) 1 (by decide) (1 : R))).val 1 0) h0
  simp [slFinTwoNegOneDeriv_apply] at h1

end Sl2Sharpness

end SpecialLinear

end LieAlgebra
