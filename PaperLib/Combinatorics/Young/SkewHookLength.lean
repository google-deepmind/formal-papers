module

public import PaperLib.Combinatorics.Young.SkewExcited
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.HookLength.BetaNumbers

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Combinatorics.Young.Diagram

/-!
# Aitken–Feit Determinant Formula and Naruse's Hook-Length Formula

This module proves the **Aitken–Feit determinant formula** for skew Young diagrams, the
**Ikeda–Naruse polynomial identity**, and **Naruse's Hook-Length Formula** (Naruse 2014;
Morales–Pak–Panova 2018), building on the skew cell poset and excited-diagram corner decomposition
in `PaperLib.Combinatorics.Young.SkewExcited`:

1. **Aitken–Feit determinant formula for skew shapes**:
   - `YoungDiagram.linearExtensionCount_skewCell_mul_prod_factorial_betaNumber`: for
     `inner ≤ outer` and `outer.colLen 0 ≤ r`,
     $e(\nu / \lambda) \prod_{i < r} \beta_i! =
     (|\nu| - |\lambda|)! \det_{i, j} \beta_i^{\underline{\alpha_j}}$.
2. **Ikeda–Naruse polynomial identity**:
   - `YoungDiagram.detPoly`, `YoungDiagram.vandPoly`, `YoungDiagram.excitedPoly`, and
     `YoungDiagram.detPoly_eq_vandPoly_mul_excitedPoly` in `MvPolynomial ℕ ℤ`.
3. **Naruse's Hook-Length Formula**:
   - Multiplicative form over `ℕ`
     (`YoungDiagram.linearExtensionCount_skewCell_mul_prod_hookLength`), rational form
     (`YoungDiagram.naruse_hook_length_formula_rat`), real form
     (`YoungDiagram.naruse_hook_length_formula`), and the `SkewSYT` form
     (`YoungDiagram.card_skewSYT_eq_naruse`).
4. **Concrete nontrivial witnesses**:
   - Explicit evaluations of `excitedDiagrams` and `Order.linearExtensionCount` for
     $\nu = (2, 2), \lambda = (1)$ and $\nu = (3, 2), \lambda = (1)$.

## Main declarations

- `YoungDiagram.linearExtensionCount_skewCell_mul_prod_factorial_betaNumber`
- `YoungDiagram.detPoly`, `YoungDiagram.vandPoly`, `YoungDiagram.excitedPoly`,
  `YoungDiagram.detPoly_eq_vandPoly_mul_excitedPoly`
- `YoungDiagram.linearExtensionCount_skewCell_mul_prod_hookLength`,
  `YoungDiagram.naruse_hook_length_formula_rat`, `YoungDiagram.naruse_hook_length_formula`,
  `YoungDiagram.card_skewSYT_eq_naruse`
- `YoungDiagram.excitedDiagrams_twoTwo_one`,
  `YoungDiagram.linearExtensionCount_skewCell_twoTwo_one`,
  `YoungDiagram.excitedDiagrams_threeTwo_one`,
  `YoungDiagram.linearExtensionCount_skewCell_threeTwo_one`

## References

* Dylan Heuer, Sara Solhjem, Jessica Striker, *On nu Faces of Partial Alternating Sign Matrix
  Polytopes*, arXiv:2403.02204 (2024) (source licensed under CC BY 4.0).
-/

namespace YoungDiagram

open Finset Nat
open PaperLib.YoungDiagram

/-! ### 1. Aitken–Feit determinant formula for skew shapes -/

section AitkenFeit

/-- Multiplying row `k` of a matrix `M` by `a k - b j` and summing over `k` multiplies `det M` by
`∑ k, a k - ∑ j, b j`. -/
private lemma sum_det_row_mul_sub {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (a b : Fin r → R) :
    ∑ k : Fin r, Matrix.det (Matrix.of fun i j : Fin r ↦
        if i = k then (a i - b j) * M i j else M i j) =
      ((∑ k : Fin r, a k) - ∑ j : Fin r, b j) * M.det := by
  simp_rw [Matrix.det_apply]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hterm : ∀ k : Fin r,
      ∏ i : Fin r, (if σ i = k then (a (σ i) - b i) * M (σ i) i else M (σ i) i) =
        (a k - b (σ.symm k)) * ∏ i : Fin r, M (σ i) i := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k)),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ i) i) (Finset.mem_univ (σ.symm k))]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : σ i ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (by rw [← h, Equiv.symm_apply_apply])
    exact ite_eq_right hne
  have hsum_b : ∑ k : Fin r, b (σ.symm k) = ∑ j : Fin r, b j :=
    Equiv.sum_comp σ.symm b
  calc
    ∑ k : Fin r, Equiv.Perm.sign σ •
        ∏ i : Fin r, (Matrix.of fun i j : Fin r ↦
          if i = k then (a i - b j) * M i j else M i j) (σ i) i
      = ∑ k : Fin r, Equiv.Perm.sign σ • ((a k - b (σ.symm k)) * ∏ i : Fin r, M (σ i) i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.of_apply, hterm]
    _ = ∑ k : Fin r, (a k - b (σ.symm k)) * (Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
          ring
    _ = (∑ k : Fin r, (a k - b (σ.symm k))) * (Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i) := by
          rw [Finset.sum_mul]
    _ = ((∑ k : Fin r, a k) - ∑ j : Fin r, b j) *
          (Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i) := by
          rw [Finset.sum_sub_distrib, hsum_b]

/-- Integer falling factorial `∏ m ∈ range d, (x - m)`. -/
private def intDescFact (x : ℤ) (d : ℕ) : ℤ :=
  ∏ m ∈ Finset.range d, (x - (m : ℤ))

private lemma intDescFact_eq_zero_of_lt {x d : ℕ} (h : x < d) :
    intDescFact (x : ℤ) d = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

private lemma intDescFact_self (x : ℕ) :
    intDescFact (x : ℤ) x = (x.factorial : ℤ) := by
  have hnat : ∏ m ∈ Finset.range x, (x - m) = x.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  rw [← hnat, Nat.cast_prod, intDescFact]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  exact (Nat.cast_sub (Finset.mem_range.mp hm).le).symm

private lemma mul_intDescFact_sub_one (x : ℤ) (d : ℕ) :
    x * intDescFact (x - 1) d = (x - (d : ℤ)) * intDescFact x d := by
  induction d with
  | zero => simp [intDescFact]
  | succ d ih =>
    simp only [intDescFact, Finset.prod_range_succ, Nat.cast_succ] at ih ⊢
    calc
      x * ((∏ m ∈ Finset.range d, (x - 1 - (m : ℤ))) * (x - 1 - (d : ℤ)))
        = (x * ∏ m ∈ Finset.range d, (x - 1 - (m : ℤ))) * (x - 1 - (d : ℤ)) := by ring
      _ = ((x - (d : ℤ)) * ∏ m ∈ Finset.range d, (x - (m : ℤ))) * (x - 1 - (d : ℤ)) := by rw [ih]
      _ = (x - ((d : ℤ) + 1)) * ((∏ m ∈ Finset.range d, (x - (m : ℤ))) * (x - (d : ℤ))) := by ring

/-- If a matrix `M : Matrix (Fin r) (Fin r) R` vanishes on the lower-left block
`{(i, j) | k ≤ i ∧ j ≤ k}`, then its determinant is zero. -/
private lemma det_eq_zero_of_lowerLeft_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (k : Fin r)
    (h : ∀ i j : Fin r, k ≤ i → j ≤ k → M i j = 0) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ j : Fin r, k ≤ σ j ∧ j ≤ k := by
    by_contra hno
    push Not at hno
    let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ j ≤ k)
    let T : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ i < k)
    have hsub : S.image σ ⊆ T := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
      have hlt : σ j < k := lt_of_not_ge fun hge ↦ (hno j hge).not_ge hjk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : S.card ≤ T.card := by
      simpa only [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card hsub
    have hS : S.card = k.val + 1 := by
      have hbij : S = (Finset.range (k.val + 1)).attach.image
          (fun x ↦ (⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) k.isLt⟩ : Fin r)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hjk ↦ ⟨j.val, Nat.lt_succ_of_le hjk, rfl⟩,
          fun ⟨a, ha, hEq⟩ ↦ hEq ▸ Nat.le_of_lt_succ ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    have hT : T.card = k.val := by
      have hbij : T = (Finset.range k.val).attach.image
          (fun x ↦ (⟨x.val, (Finset.mem_range.mp x.property).trans k.isLt⟩ : Fin r)) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hik ↦ ⟨i.val, hik, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    omega
  obtain ⟨j, hσj, hj⟩ := hex
  have hprod0 : (∏ i : Fin r, M (σ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (h (σ j) j hσj hj)
  rw [hprod0, smul_zero]

/-- A row `k < r` carrying no corner of `μ` and having nonzero beta-number is followed by row
`k + 1 < r` with `β_{k+1} + 1 = β_k`. -/
private lemma betaNumber_succ_add_one_of_no_corner {μ : YoungDiagram} {r k : ℕ}
    (hr : μ.colLen 0 ≤ r) (hk : k < r) (hβ : μ.betaNumber r k ≠ 0)
    (hno : ∀ c ∈ μ.corners, c.1 ≠ k) :
    k + 1 < r ∧ μ.betaNumber r (k + 1) + 1 = μ.betaNumber r k := by
  have hanti : μ.rowLen (k + 1) ≤ μ.rowLen k := μ.rowLen_anti k (k + 1) (Nat.le_succ k)
  have hcase : μ.rowLen k = 0 ∨ μ.rowLen (k + 1) = μ.rowLen k := by
    by_contra hcon
    push Not at hcon
    refine hno (k, μ.rowLen k - 1) (mem_corners.mpr ((isCorner_def μ _).mpr ⟨?_, ?_, ?_⟩)) rfl
    · exact mem_iff_lt_rowLen.mpr (by omega)
    · simp only [mem_iff_lt_rowLen]; omega
    · simp only [mem_iff_lt_rowLen]; omega
  simp only [betaNumber_def] at hβ ⊢
  rcases hcase with h0 | h1
  · omega
  · rcases Nat.eq_zero_or_pos (μ.rowLen k) with h0 | h0
    · omega
    · have hmem : (k + 1, 0) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
      have := mem_iff_lt_colLen.mp hmem
      omega

/-- The Aitken–Feit determinant matrix for `(inner, outer)` with `r` rows. -/
private def aitkenFeitMatrix (inner outer : YoungDiagram) (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j : Fin r ↦
    intDescFact (outer.betaNumber r i.val : ℤ) (inner.betaNumber r j.val)

/-- The Aitken–Feit step term for row `k`: multiplying row `k` of `aitkenFeitMatrix` by
`β_k - α_j`. -/
private def aitkenFeitRowStep (inner outer : YoungDiagram) (r : ℕ) (k : Fin r) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j : Fin r ↦
    if i = k then
      ((outer.betaNumber r i.val : ℤ) - (inner.betaNumber r j.val : ℤ)) *
        intDescFact (outer.betaNumber r i.val : ℤ) (inner.betaNumber r j.val)
    else
      intDescFact (outer.betaNumber r i.val : ℤ) (inner.betaNumber r j.val)

private lemma det_aitkenFeitRowStep_eq_zero_of_not_skew_corner {inner outer : YoungDiagram}
    (hle : inner ≤ outer) {r : ℕ} (hr : outer.colLen 0 ≤ r) (k : Fin r)
    (hno : ∀ c ∈ outer.corners \ inner.cells, c.1 ≠ k.val) :
    (aitkenFeitRowStep inner outer r k).det = 0 := by
  by_cases hcor : ∃ c ∈ outer.corners, c.1 = k.val
  · obtain ⟨c, hc, hck⟩ := hcor
    have hc_in : c ∈ inner := by
      by_contra hni
      exact hno c (Finset.mem_sdiff.mpr ⟨hc, hni⟩) hck
    have hcor_c : IsCorner outer c := mem_corners.mp hc
    have hrow_eq : inner.rowLen k.val = outer.rowLen k.val := by
      have h1 : inner.rowLen k.val ≤ outer.rowLen k.val := le_iff_forall_rowLen_le.mp hle k.val
      have h2 : c.2 < inner.rowLen k.val := by
        rw [← hck]; exact mem_iff_lt_rowLen.mp hc_in
      have h3 : outer.rowLen k.val = c.2 + 1 := by
        rw [← hck]; exact hcor_c.rowLen_eq_snd_add_one
      omega
    have hβ_eq : inner.betaNumber r k.val = outer.betaNumber r k.val := by
      simp only [betaNumber_def, hrow_eq]
    refine det_eq_zero_of_lowerLeft_eq_zero (aitkenFeitRowStep inner outer r k) k
      fun i j hik hjk ↦ ?_
    simp only [aitkenFeitRowStep, Matrix.of_apply]
    split_ifs with hi
    · subst hi
      rw [← mul_intDescFact_sub_one]
      have hβpos : 1 ≤ outer.betaNumber r i.val := by
        rw [betaNumber_def, ← hck, hcor_c.rowLen_eq_snd_add_one]; omega
      have hαge : inner.betaNumber r i.val ≤ inner.betaNumber r j.val := by
        rcases eq_or_lt_of_le hjk with rfl | hlt'
        · exact le_rfl
        · exact (inner.betaNumber_lt_betaNumber hlt' i.isLt).le
      have hlt : outer.betaNumber r i.val - 1 < inner.betaNumber r j.val := by omega
      have hcast :
          ((outer.betaNumber r i.val : ℤ) - 1) = ((outer.betaNumber r i.val - 1 : ℕ) : ℤ) := by
        omega
      rw [hcast, intDescFact_eq_zero_of_lt hlt, mul_zero]
    · have hlt_i : k.val < i.val := lt_of_le_of_ne hik (fun h ↦ hi (Fin.ext h.symm))
      have hlt_β : outer.betaNumber r i.val < outer.betaNumber r k.val :=
        outer.betaNumber_lt_betaNumber hlt_i i.isLt
      have hαge : inner.betaNumber r k.val ≤ inner.betaNumber r j.val := by
        rcases eq_or_lt_of_le hjk with rfl | hlt'
        · exact le_rfl
        · exact (inner.betaNumber_lt_betaNumber hlt' k.isLt).le
      exact intDescFact_eq_zero_of_lt (by omega)
  · push Not at hcor
    by_cases hβ0 : outer.betaNumber r k.val = 0
    · refine Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ ?_
      simp only [aitkenFeitRowStep, Matrix.of_apply, ↓reduceIte, ← mul_intDescFact_sub_one, hβ0,
        Nat.cast_zero, zero_mul]
    · obtain ⟨hk1, hsucc⟩ := betaNumber_succ_add_one_of_no_corner hr k.isLt hβ0 hcor
      let k' : Fin r := ⟨k.val + 1, hk1⟩
      have hk'_val : k'.val = k.val + 1 := rfl
      have hne : k ≠ k' := fun h ↦ by have := congrArg Fin.val h; omega
      have hrow : ∀ j : Fin r,
          aitkenFeitRowStep inner outer r k k j =
            (outer.betaNumber r k.val : ℤ) * aitkenFeitRowStep inner outer r k k' j := by
        intro j
        simp only [aitkenFeitRowStep, Matrix.of_apply, ↓reduceIte, ite_eq_right hne.symm,
          ← mul_intDescFact_sub_one, hk'_val]
        have hcast : (outer.betaNumber r k.val : ℤ) - 1 = (outer.betaNumber r (k.val + 1) : ℤ) := by
          omega
        rw [hcast]
      have hupd : aitkenFeitRowStep inner outer r k =
          (aitkenFeitRowStep inner outer r k).updateRow k
            ((outer.betaNumber r k.val : ℤ) • (aitkenFeitRowStep inner outer r k k')) := by
        ext i j
        by_cases hi : i = k
        · subst hi; simp [hrow j]
        · simp [Matrix.updateRow_ne hi]
      rw [hupd, Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hne.symm, mul_zero]

private lemma sum_betaNumber_sub_sum_betaNumber {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {r : ℕ} (hr : outer.colLen 0 ≤ r) :
    (∑ i : Fin r, (outer.betaNumber r i.val : ℤ)) - ∑ j : Fin r, (inner.betaNumber r j.val : ℤ) =
      ((outer.card - inner.card : ℕ) : ℤ) := by
  have hr_in : inner.colLen 0 ≤ r := (colLen_le_of_le hle 0).trans hr
  have h1 : ∑ i : Fin r, outer.betaNumber r i = outer.card + ∑ i : Fin r, (r - 1 - (i : ℕ)) :=
    outer.sum_betaNumber hr
  have h2 : ∑ i : Fin r, inner.betaNumber r i = inner.card + ∑ i : Fin r, (r - 1 - (i : ℕ)) :=
    inner.sum_betaNumber hr_in
  have hcard_le : inner.card ≤ outer.card := Finset.card_le_card (cells_subset_iff.mpr hle)
  rw [← Nat.cast_sum, ← Nat.cast_sum, h1, h2, Nat.cast_sub hcard_le]
  push_cast
  ring

private lemma aitkenFeit_aux (n : ℕ) :
    ∀ (inner outer : YoungDiagram) (r : ℕ), inner ≤ outer → outer.card - inner.card = n →
      outer.colLen 0 ≤ r →
      (Order.linearExtensionCount (SkewCell inner outer) : ℤ) *
          ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) =
        (n.factorial : ℤ) * (aitkenFeitMatrix inner outer r).det := by
  induction n with
  | zero =>
    intro inner outer r hle hcard hr
    have hcard_le : inner.card ≤ outer.card := Finset.card_le_card (cells_subset_iff.mpr hle)
    have heq : inner = outer := by
      have hsub : inner.cells ⊆ outer.cells := cells_subset_iff.mpr hle
      have hceq : inner.cells.card = outer.cells.card := by
        change inner.card = outer.card; omega
      exact SetLike.ext fun c ↦ by
        rw [← mem_cells, ← mem_cells, Finset.eq_of_subset_of_card_le hsub hceq.ge]
    subst heq
    rw [linearExtensionCount_skewCell_self, Nat.cast_one, one_mul, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    have hut : (aitkenFeitMatrix inner inner r).IsUpperTriangular := by
      intro i j hji
      simp only [aitkenFeitMatrix, Matrix.of_apply]
      exact intDescFact_eq_zero_of_lt (inner.betaNumber_lt_betaNumber hji i.isLt)
    rw [Matrix.det_of_isUpperTriangular hut]
    have hdiag : ∏ i : Fin r, aitkenFeitMatrix inner inner r i i =
        ∏ i : Fin r, ((inner.betaNumber r i.val).factorial : ℤ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [aitkenFeitMatrix, Matrix.of_apply, intDescFact_self]
    rw [hdiag, Fin.prod_univ_eq_prod_range (fun i ↦ ((inner.betaNumber r i).factorial : ℤ)) r]
  | succ n ih =>
    intro inner outer r hle hcard hr
    have hlt : inner < outer := by
      refine lt_of_le_of_ne hle ?_
      rintro rfl
      omega
    rw [linearExtensionCount_skewCell_eq_sum_corners hlt, Nat.cast_sum, Finset.sum_mul]
    have hcorner : ∀ c (hc : c ∈ outer.corners \ inner.cells),
        (Order.linearExtensionCount (SkewCell inner (outer.erase c)) : ℤ) *
            ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) =
          (n.factorial : ℤ) * (aitkenFeitRowStep inner outer r
            ⟨c.1, ((mem_corners.mp (Finset.mem_sdiff.mp hc).1).fst_lt_colLen_zero).trans_le
              hr⟩).det := by
      intro c hc
      have hcs := Finset.mem_sdiff.mp hc
      have hcor : IsCorner outer c := mem_corners.mp hcs.1
      have hle' : inner ≤ outer.erase c := by
        intro d hd
        exact hcor.mem_erase_iff.mpr ⟨hle hd, fun hEq ↦ hcs.2 (hEq ▸ hd)⟩
      have hcard' : (outer.erase c).card - inner.card = n := by
        have hce := hcor.card_erase
        have hcl : inner.card ≤ (outer.erase c).card :=
          Finset.card_le_card (cells_subset_iff.mpr hle')
        omega
      have hr' : (outer.erase c).colLen 0 ≤ r := by
        rw [hcor.colLen_erase]; split_ifs <;> omega
      have hβpos : 1 ≤ outer.betaNumber r c.1 := by
        rw [betaNumber_def, hcor.rowLen_eq_snd_add_one]; omega
      let k : Fin r := ⟨c.1, hcor.fst_lt_colLen_zero.trans_le hr⟩
      have hmem : c.1 ∈ Finset.range r := Finset.mem_range.mpr k.isLt
      have hfact : (outer.betaNumber r c.1 : ℤ) *
          ∏ i ∈ Finset.range r, (((outer.erase c).betaNumber r i).factorial : ℤ) =
            ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) := by
        rw [← Finset.mul_prod_erase (Finset.range r)
              (fun i ↦ (((outer.erase c).betaNumber r i).factorial : ℤ)) hmem,
          ← Finset.mul_prod_erase (Finset.range r)
              (fun i ↦ ((outer.betaNumber r i).factorial : ℤ)) hmem,
          ← mul_assoc]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi ↦ ?_)
        · rw [hcor.betaNumber_erase r c.1, ite_eq_left rfl, ← Nat.cast_mul,
            Nat.mul_factorial_pred (by omega)]
        · rw [hcor.betaNumber_erase r i, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hi))]
      have hdet_eq : (outer.betaNumber r c.1 : ℤ) * (aitkenFeitMatrix inner (outer.erase c) r).det =
          (aitkenFeitRowStep inner outer r k).det := by
        have hmat : aitkenFeitRowStep inner outer r k =
            (aitkenFeitMatrix inner (outer.erase c) r).updateRow k
              ((outer.betaNumber r c.1 : ℤ) • (aitkenFeitMatrix inner (outer.erase c) r k)) := by
          ext i j
          by_cases hi : i = k
          · subst hi
            simp only [aitkenFeitRowStep, aitkenFeitMatrix, Matrix.updateRow_self, Pi.smul_apply,
              smul_eq_mul, Matrix.of_apply, ↓reduceIte, hcor.betaNumber_erase r k.val, k,
              ← mul_intDescFact_sub_one]
            have hcast : ((outer.betaNumber r c.1 - 1 : ℕ) : ℤ) =
                (outer.betaNumber r c.1 : ℤ) - 1 := by omega
            rw [hcast]
          · have hne : c.1 ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
            simp only [aitkenFeitRowStep, aitkenFeitMatrix, Matrix.updateRow_ne hi, Matrix.of_apply,
              ite_eq_right hi, hcor.betaNumber_erase r i.val, ite_eq_right hne]
        rw [hmat, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      rw [← hfact, ← mul_assoc, mul_comm (Order.linearExtensionCount _ : ℤ), mul_assoc,
        ih inner (outer.erase c) r hle' hcard' hr', ← mul_assoc,
        mul_comm (outer.betaNumber r c.1 : ℤ), mul_assoc, hdet_eq]
    have hsum_eq :
        ∑ c ∈ outer.corners \ inner.cells,
          (Order.linearExtensionCount (SkewCell inner (outer.erase c)) : ℤ) *
            ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) =
        (n.factorial : ℤ) * ∑ k : Fin r, (aitkenFeitRowStep inner outer r k).det := by
      have h1 : ∑ c ∈ outer.corners \ inner.cells,
          (Order.linearExtensionCount (SkewCell inner (outer.erase c)) : ℤ) *
            ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) =
          ∑ c ∈ (outer.corners \ inner.cells).attach,
            (n.factorial : ℤ) * (aitkenFeitRowStep inner outer r
              ⟨c.val.1, ((mem_corners.mp
                  (Finset.mem_sdiff.mp c.property).1).fst_lt_colLen_zero).trans_le
                hr⟩).det := by
        rw [← Finset.sum_attach (outer.corners \ inner.cells)]
        exact Finset.sum_congr rfl fun c _ ↦ hcorner c.val c.property
      have h2 : ∑ c ∈ (outer.corners \ inner.cells).attach,
            (aitkenFeitRowStep inner outer r
              ⟨c.val.1, ((mem_corners.mp
                  (Finset.mem_sdiff.mp c.property).1).fst_lt_colLen_zero).trans_le
                hr⟩).det =
          ∑ k : Fin r, (aitkenFeitRowStep inner outer r k).det := by
        refine Finset.sum_bij_ne_zero (fun c _ _ ↦
            ⟨c.val.1, ((mem_corners.mp
                (Finset.mem_sdiff.mp c.property).1).fst_lt_colLen_zero).trans_le hr⟩)
          (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ _ ↦ rfl)
        · intro c₁ _ _ c₂ _ _ hEq
          have h1' : IsCorner outer c₁.val := mem_corners.mp (Finset.mem_sdiff.mp c₁.property).1
          have h2' : IsCorner outer c₂.val := mem_corners.mp (Finset.mem_sdiff.mp c₂.property).1
          exact Subtype.ext (h1'.eq_of_fst_eq h2' (congrArg Fin.val hEq))
        · intro k _ hne0
          by_contra hno
          push Not at hno
          apply hne0
          refine det_aitkenFeitRowStep_eq_zero_of_not_skew_corner hle hr k fun c hc hck ↦ ?_
          have hfk :
              (⟨c.1, ((mem_corners.mp (Finset.mem_sdiff.mp hc).1).fst_lt_colLen_zero).trans_le
                hr⟩ : Fin r) = k := Fin.ext hck
          exact hno ⟨c, hc⟩ (Finset.mem_attach _ _) (by rwa [hfk]) hfk
      rw [h1, ← Finset.mul_sum, h2]
    rw [hsum_eq]
    have hstep : ∑ k : Fin r, (aitkenFeitRowStep inner outer r k).det =
        ((∑ k : Fin r, (outer.betaNumber r k.val : ℤ)) -
          ∑ j : Fin r, (inner.betaNumber r j.val : ℤ)) * (aitkenFeitMatrix inner outer r).det :=
      sum_det_row_mul_sub (aitkenFeitMatrix inner outer r)
        (fun i ↦ (outer.betaNumber r i.val : ℤ)) (fun j ↦ (inner.betaNumber r j.val : ℤ))
    rw [hstep, sum_betaNumber_sub_sum_betaNumber hle hr, hcard, Nat.factorial_succ]
    push_cast
    ring

/-- **Aitken–Feit determinant formula for skew shapes.** For `inner ≤ outer` and
`outer.colLen 0 ≤ r`, the number of linear extensions of `SkewCell inner outer` satisfies
$$e(\nu / \lambda) \prod_{i < r} \beta_i! =
  (|\nu| - |\lambda|)! \det_{i, j < r} \beta_i^{\underline{\alpha_j}},$$
where $\beta_i = \nu.\mathrm{betaNumber}\; r\; i$ and
$\alpha_j = \lambda.\mathrm{betaNumber}\; r\; j$. -/
public theorem linearExtensionCount_skewCell_mul_prod_factorial_betaNumber
    {inner outer : YoungDiagram} (h : inner ≤ outer) {r : ℕ} (hr : outer.colLen 0 ≤ r) :
    (Order.linearExtensionCount (SkewCell inner outer) : ℤ) *
        ∏ i ∈ Finset.range r, ((outer.betaNumber r i).factorial : ℤ) =
      ((outer.card - inner.card).factorial : ℤ) *
        Matrix.det (Matrix.of fun i j : Fin r ↦
          ∏ m ∈ Finset.range (inner.betaNumber r j.val),
            ((outer.betaNumber r i.val : ℤ) - (m : ℤ))) :=
  aitkenFeit_aux (outer.card - inner.card) inner outer r h rfl hr

end AitkenFeit

/-! ### 2. Ikeda–Naruse polynomial identity and Naruse's Hook-Length Formula -/

section IkedaNaruse

open MvPolynomial

/-- The multivariate determinant polynomial in `MvPolynomial ℕ ℤ`:
$\det_{i, j < r} \prod_{m < \alpha_j} (X_{\beta_i} - X_m)$. -/
@[expose]
public noncomputable def detPoly (inner outer : YoungDiagram) (r : ℕ) : MvPolynomial ℕ ℤ :=
  Matrix.det (Matrix.of fun i j : Fin r ↦
    ∏ m ∈ Finset.range (inner.betaNumber r j.val),
      (X (outer.betaNumber r i.val) - X m))

/-- The multivariate Vandermonde polynomial in `MvPolynomial ℕ ℤ`:
$\prod_{0 \le i < j < r} (X_{\beta_i} - X_{\beta_j})$. -/
@[expose]
public noncomputable def vandPoly (outer : YoungDiagram) (r : ℕ) : MvPolynomial ℕ ℤ :=
  ∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
    (X (outer.betaNumber r i) - X (outer.betaNumber r j))

/-- The multivariate excited polynomial in `MvPolynomial ℕ ℤ`:
$\sum_{D \in \mathcal{E}(\nu / \lambda)}
  \prod_{(i, j) \in D} (X_{\beta_i} - X_{j + r - \nu'_j})$. -/
@[expose]
public noncomputable def excitedPoly (inner outer : YoungDiagram) (r : ℕ) : MvPolynomial ℕ ℤ :=
  ∑ D ∈ excitedDiagrams inner outer,
    ∏ u ∈ D, (X (outer.betaNumber r u.1) - X (u.2 + r - outer.colLen u.2))

public lemma detPoly_def (inner outer : YoungDiagram) (r : ℕ) :
    detPoly inner outer r =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        ∏ m ∈ Finset.range (inner.betaNumber r j.val),
          (X (outer.betaNumber r i.val) - X m)) :=
  rfl

public lemma vandPoly_def (outer : YoungDiagram) (r : ℕ) :
    vandPoly outer r =
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
        (X (outer.betaNumber r i) - X (outer.betaNumber r j)) :=
  rfl

public lemma excitedPoly_def (inner outer : YoungDiagram) (r : ℕ) :
    excitedPoly inner outer r =
      ∑ D ∈ excitedDiagrams inner outer,
        ∏ u ∈ D, (X (outer.betaNumber r u.1) - X (u.2 + r - outer.colLen u.2)) :=
  rfl

/-- Evaluating `detPoly` at zero rows yields `1`. -/
@[simp, grind =]
public lemma detPoly_zero (inner outer : YoungDiagram) : detPoly inner outer 0 = 1 := by
  simp [detPoly]

/-- Evaluating `vandPoly` at zero rows yields `1`. -/
@[simp, grind =]
public lemma vandPoly_zero (outer : YoungDiagram) : vandPoly outer 0 = 1 := by
  simp [vandPoly]

/-- For `inner = ⊥`, `excitedPoly ⊥ outer r = 1`. -/
@[simp, grind =]
public lemma excitedPoly_bot (outer : YoungDiagram) (r : ℕ) : excitedPoly ⊥ outer r = 1 := by
  simp [excitedPoly]

/-- Base case `inner = outer` of the Ikeda–Naruse polynomial identity. -/
private lemma detPoly_self (outer : YoungDiagram) {r : ℕ} (hr : outer.colLen 0 ≤ r) :
    detPoly outer outer r = vandPoly outer r * excitedPoly outer outer r := by
  let M : Matrix (Fin r) (Fin r) (MvPolynomial ℕ ℤ) :=
    Matrix.of fun i j : Fin r ↦
      ∏ m ∈ Finset.range (outer.betaNumber r j.val), (X (outer.betaNumber r i.val) - X m)
  have hut : M.IsUpperTriangular := by
    intro i j hji
    simp only [M, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (outer.betaNumber_lt_betaNumber hji i.isLt))
      (sub_self _)
  have hdet : detPoly outer outer r =
      ∏ i ∈ Finset.range r, ∏ m ∈ Finset.range (outer.betaNumber r i),
        (X (outer.betaNumber r i) - X m : MvPolynomial ℕ ℤ) := by
    change M.det = _
    rw [Matrix.det_of_isUpperTriangular hut]
    have hdiag : ∏ i : Fin r, M i i =
        ∏ i : Fin r, ∏ m ∈ Finset.range (outer.betaNumber r i.val),
          (X (outer.betaNumber r i.val) - X m : MvPolynomial ℕ ℤ) :=
      Finset.prod_congr rfl fun i _ ↦ rfl
    rw [hdiag, Fin.prod_univ_eq_prod_range
      (fun i ↦ ∏ m ∈ Finset.range (outer.betaNumber r i),
        (X (outer.betaNumber r i) - X m : MvPolynomial ℕ ℤ)) r]
  rw [hdet, excitedPoly, excitedDiagrams_self, Finset.sum_singleton, vandPoly,
    prod_cells_eq_prod_range outer hr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < r := Finset.mem_range.mp hi
  have hunion := outer.image_betaNumber_sub_hookLength_union_image_betaNumber (i := i) hr
  have hdisj : Disjoint
      ((Finset.range (outer.rowLen i)).image fun c ↦
        outer.betaNumber r i - outer.hookLength (i, c))
      ((Finset.Ico (i + 1) r).image (outer.betaNumber r)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    rintro m ⟨c, hc, rfl⟩ ⟨j, ⟨-, hj⟩, hmj⟩
    exact outer.betaNumber_sub_hookLength_ne_betaNumber hc hj hmj.symm
  have hinj₁ : Set.InjOn (fun c ↦ outer.betaNumber r i - outer.hookLength (i, c))
      ↑(Finset.range (outer.rowLen i)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    change outer.betaNumber r i - outer.hookLength (i, a) =
      outer.betaNumber r i - outer.hookLength (i, b) at hab
    have h1 := outer.hookLength_le_betaNumber ((outer.colLen_anti 0 a (Nat.zero_le _)).trans hr) ha
    have h2 := outer.hookLength_le_betaNumber ((outer.colLen_anti 0 b (Nat.zero_le _)).trans hr) hb
    rcases lt_trichotomy a b with hlt | hEq | hgt
    · have := outer.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr hb) hlt
      omega
    · exact hEq
    · have := outer.hookLength_lt_hookLength_of_col_lt (mem_iff_lt_rowLen.mpr ha) hgt
      omega
  have hinj₂ : Set.InjOn (outer.betaNumber r) ↑(Finset.Ico (i + 1) r) :=
    (outer.injOn_betaNumber r).mono fun j hj ↦ Set.mem_Iio.mpr (Finset.mem_Ico.mp hj).2
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_image hinj₁, Finset.prod_image hinj₂, mul_comm]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun c hc ↦ ?_)
  rw [outer.betaNumber_sub_hookLength hi' (Finset.mem_range.mp hc)]

/-- The erased corner beta-number plus one equals the original beta-number. -/
private lemma betaNumber_erase_add_one {outer : YoungDiagram} {c : ℕ × ℕ} (hc : IsCorner outer c)
    (r : ℕ) :
    (outer.erase c).betaNumber r c.1 + 1 = outer.betaNumber r c.1 := by
  have hβpos : 1 ≤ outer.betaNumber r c.1 := by
    rw [betaNumber_def, hc.rowLen_eq_snd_add_one]; omega
  rw [hc.betaNumber_erase, ite_eq_left rfl]
  omega

/-- When `c = (p, q)` is a corner of `outer`, `outer' = outer.erase c`, and
`k = outer'.betaNumber r p`, the transposition `swap k (k + 1)` carries `outer'.betaNumber r i` to
`outer.betaNumber r i` for all `i < r`. -/
private lemma swap_betaNumber_erase {outer : YoungDiagram} {c : ℕ × ℕ} (hc : IsCorner outer c)
    {r : ℕ} (hr : outer.colLen 0 ≤ r) {i : ℕ} (hi : i < r) :
    Equiv.swap ((outer.erase c).betaNumber r c.1) ((outer.erase c).betaNumber r c.1 + 1)
      ((outer.erase c).betaNumber r i) = outer.betaNumber r i := by
  set k := (outer.erase c).betaNumber r c.1
  have hk_add : k + 1 = outer.betaNumber r c.1 := betaNumber_erase_add_one hc r
  by_cases hic : c.1 = i
  · subst hic
    rw [Equiv.swap_apply_left, hk_add]
  · rw [hc.betaNumber_erase r i, ite_eq_right hic]
    have hne1 : outer.betaNumber r i ≠ k + 1 := by
      rw [hk_add]
      intro hEq
      have := outer.injOn_betaNumber r (Set.mem_Iio.mpr hi)
        (Set.mem_Iio.mpr (hc.fst_lt_colLen_zero.trans_le hr)) hEq
      exact hic this.symm
    have hne0 : outer.betaNumber r i ≠ k := by
      intro hEq
      rcases lt_or_gt_of_ne (Ne.symm hic) with hlt | hgt
      · have hlt' := outer.betaNumber_lt_betaNumber hlt (hc.fst_lt_colLen_zero.trans_le hr)
        omega
      · have hanti : outer.rowLen i ≤ outer.rowLen (c.1 + 1) := outer.rowLen_anti _ _ hgt
        have hbelow : outer.rowLen (c.1 + 1) ≤ c.2 := by
          by_contra hlt'
          exact hc.below_notMem (mem_iff_lt_rowLen.mpr (by omega))
        have hrow_c := hc.rowLen_eq_snd_add_one
        simp only [betaNumber_def] at hk_add hEq
        omega
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

/-- Action of `swap k (k + 1)` on the column index `j + r - outer'.colLen j`. -/
private lemma swap_col_complement_erase {outer : YoungDiagram} {c : ℕ × ℕ} (hc : IsCorner outer c)
    {r : ℕ} (hr : outer.colLen 0 ≤ r) (j : ℕ) :
    Equiv.swap ((outer.erase c).betaNumber r c.1) ((outer.erase c).betaNumber r c.1 + 1)
      (j + r - (outer.erase c).colLen j) = j + r - outer.colLen j := by
  set k := (outer.erase c).betaNumber r c.1
  have hrow_c := hc.rowLen_eq_snd_add_one
  have hcol_c := hc.colLen_eq_fst_add_one
  have hcp : c.1 < r := hc.fst_lt_colLen_zero.trans_le hr
  have hk_add : k + 1 = outer.betaNumber r c.1 := betaNumber_erase_add_one hc r
  have hk_val : k = c.2 + r - (c.1 + 1) := by
    rw [betaNumber_def] at hk_add; omega
  by_cases hjc : c.2 = j
  · subst hjc
    have h1 : c.2 + r - (outer.erase c).colLen c.2 = k + 1 := by
      rw [hc.colLen_erase, ite_eq_left rfl, hcol_c]; omega
    have h2 : c.2 + r - outer.colLen c.2 = k := by
      rw [hcol_c]; omega
    rw [h1, Equiv.swap_apply_right, h2]
  · rw [hc.colLen_erase, ite_eq_right hjc]
    have hcol_le : outer.colLen j ≤ r := (outer.colLen_anti 0 j (Nat.zero_le _)).trans hr
    have hne1 : j + r - outer.colLen j ≠ k + 1 := by
      rcases lt_or_gt_of_ne (Ne.symm hjc) with hlt | hgt
      · have hge : c.1 + 1 ≤ outer.colLen j := by
          rw [← hcol_c]; exact outer.colLen_anti j c.2 hlt.le
        omega
      · have hle : outer.colLen j ≤ c.1 := by
          by_contra hlt'
          have hmem : (c.1, j) ∈ outer := mem_iff_lt_colLen.mpr (by omega)
          exact hc.right_notMem (outer.up_left_mem le_rfl hgt hmem)
        omega
    have hne0 : j + r - outer.colLen j ≠ k := by
      rcases lt_or_gt_of_ne (Ne.symm hjc) with hlt | hgt
      · have hge : c.1 + 1 ≤ outer.colLen j := by
          rw [← hcol_c]; exact outer.colLen_anti j c.2 hlt.le
        omega
      · have hle : outer.colLen j ≤ c.1 := by
          by_contra hlt'
          have hmem : (c.1, j) ∈ outer := mem_iff_lt_colLen.mpr (by omega)
          exact hc.right_notMem (outer.up_left_mem le_rfl hgt hmem)
        omega
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

/-- Effect of `rename (swap k (k + 1))` on a falling-factorial product `∏ m < d, (x - X m)`. -/
private lemma prod_range_sub_X_swap (x : MvPolynomial ℕ ℤ) (k d : ℕ) :
    ∏ m ∈ Finset.range d, (x - X (Equiv.swap k (k + 1) m)) =
      if d = k + 1 then
        (∏ m ∈ Finset.range (k + 1), (x - X m)) +
          (X k - X (k + 1)) * ∏ m ∈ Finset.range k, (x - X m)
      else
        ∏ m ∈ Finset.range d, (x - X m) := by
  by_cases hd : d = k + 1
  · subst hd
    rw [ite_eq_left rfl, Finset.prod_range_succ, Finset.prod_range_succ, Equiv.swap_apply_left]
    have hprefix : ∏ m ∈ Finset.range k, (x - X (Equiv.swap k (k + 1) m)) =
        ∏ m ∈ Finset.range k, (x - X m) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm' : m < k := Finset.mem_range.mp hm
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [hprefix]
    ring
  · rw [ite_eq_right hd]
    by_cases hlt : d < k + 1
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm' : m < d := Finset.mem_range.mp hm
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · have hgt : k + 1 < d := by omega
      refine Finset.prod_bij (fun m _ ↦ Equiv.swap k (k + 1) m) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' : m < d := Finset.mem_range.mp hm
        rw [Finset.mem_range]
        by_cases h1 : m = k
        · subst h1; rw [Equiv.swap_apply_left]; omega
        · by_cases h2 : m = k + 1
          · subst h2; rw [Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hm'
      · intro m₁ _ m₂ _ hEq; exact (Equiv.swap k (k + 1)).injective hEq
      · intro m hm
        refine ⟨Equiv.swap k (k + 1) m, ?_, Equiv.swap_apply_self _ _ _⟩
        have hm' : m < d := Finset.mem_range.mp hm
        rw [Finset.mem_range]
        by_cases h1 : m = k
        · subst h1; rw [Equiv.swap_apply_left]; omega
        · by_cases h2 : m = k + 1
          · subst h2; rw [Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hm'
      · intro _ _; rfl

/-- Action of `MvPolynomial.rename (swap k (k + 1))` on `detPoly μ (outer.erase c) r`. -/
private lemma rename_detPoly_erase (μ : YoungDiagram) {outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsCorner outer c) {r : ℕ} (hr : outer.colLen 0 ≤ r) :
    MvPolynomial.rename (Equiv.swap ((outer.erase c).betaNumber r c.1)
      ((outer.erase c).betaNumber r c.1 + 1)) (detPoly μ (outer.erase c) r) =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        ∏ m ∈ Finset.range (μ.betaNumber r j.val),
          (X (outer.betaNumber r i.val) - X (Equiv.swap ((outer.erase c).betaNumber r c.1)
            ((outer.erase c).betaNumber r c.1 + 1) m))) := by
  let s : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ :=
    MvPolynomial.rename (Equiv.swap ((outer.erase c).betaNumber r c.1)
      ((outer.erase c).betaNumber r c.1 + 1))
  change s (detPoly μ (outer.erase c) r) = _
  rw [detPoly, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  change s (∏ m ∈ Finset.range (μ.betaNumber r j.val),
    (X ((outer.erase c).betaNumber r i.val) - X m)) =
      ∏ m ∈ Finset.range (μ.betaNumber r j.val),
        (X (outer.betaNumber r i.val) - X (Equiv.swap ((outer.erase c).betaNumber r c.1)
          ((outer.erase c).betaNumber r c.1 + 1) m))
  simp only [map_prod, map_sub, s, MvPolynomial.rename_X, swap_betaNumber_erase hc hr i.isLt]

/-- Characterization of when `inner` has a corner on the diagonal of `c` in terms of beta-numbers:
for `k = (outer.erase c).betaNumber r c.1`, a row `j < r` has `inner.betaNumber r j = k + 1` and
`k` is not an `inner.betaNumber` if and only if row `j` contains a corner of `inner` on the same
diagonal as `c`. -/
private lemma inner_corner_on_diag_iff_betaNumber {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {c : ℕ × ℕ} (hc : IsCorner outer c) {r : ℕ} (hr : outer.colLen 0 ≤ r) {j : Fin r}
    (hj : inner.betaNumber r j.val = (outer.erase c).betaNumber r c.1 + 1) :
    (∀ i : Fin r, inner.betaNumber r i.val ≠ (outer.erase c).betaNumber r c.1) ↔
      ∃ c' : ℕ × ℕ, IsCorner inner c' ∧ c'.1 = j.val ∧ c'.2 + c.1 = c.2 + c'.1 := by
  set k := (outer.erase c).betaNumber r c.1
  have hr_in : inner.colLen 0 ≤ r := (colLen_le_of_le hle 0).trans hr
  have hk_add : k + 1 = outer.betaNumber r c.1 := betaNumber_erase_add_one hc r
  have hrow_c := hc.rowLen_eq_snd_add_one
  have hcp : c.1 < r := hc.fst_lt_colLen_zero.trans_le hr
  constructor
  · intro hno_k
    have hcor_j : ∃ c' ∈ inner.corners, c'.1 = j.val := by
      by_contra hno
      push Not at hno
      have hβ_ne0 : inner.betaNumber r j.val ≠ 0 := by omega
      obtain ⟨hj1, hsucc⟩ := betaNumber_succ_add_one_of_no_corner hr_in j.isLt hβ_ne0 hno
      have hne := hno_k ⟨j.val + 1, hj1⟩
      change inner.betaNumber r (j.val + 1) ≠ k at hne
      omega
    obtain ⟨c', hc', hcj⟩ := hcor_j
    have hc'_cor : IsCorner inner c' := mem_corners.mp hc'
    refine ⟨c', hc'_cor, hcj, ?_⟩
    have hrow_j : inner.rowLen j.val = c'.2 + 1 := hcj ▸ hc'_cor.rowLen_eq_snd_add_one
    simp only [betaNumber_def] at hj hk_add
    have hj_lt : j.val < r := j.isLt
    omega
  · rintro ⟨c', hc', hcj, hdiag⟩ i hi
    have hrow_j : inner.rowLen j.val = c'.2 + 1 := hcj ▸ hc'.rowLen_eq_snd_add_one
    have hbelow : inner.rowLen (j.val + 1) ≤ c'.2 := by
      by_contra hlt'
      rw [← hcj] at hlt'
      exact hc'.below_notMem (mem_iff_lt_rowLen.mpr (by omega))
    rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
    · have := inner.betaNumber_lt_betaNumber hlt j.isLt
      omega
    · rw [hEq] at hi; omega
    · have hanti : inner.rowLen i.val ≤ inner.rowLen (j.val + 1) := inner.rowLen_anti _ _ hgt
      simp only [betaNumber_def] at hi hj
      have hi_lt : i.val < r := i.isLt
      have hj_lt : j.val < r := j.isLt
      omega

/-- A corner `c'` of `inner` on the diagonal of `c ∈ outer.corners` has
`inner.betaNumber r c'.1 = (outer.erase c).betaNumber r c.1 + 1`. -/
private lemma inner_betaNumber_of_corner_on_diag {inner outer : YoungDiagram}
    {c c' : ℕ × ℕ} (hc : IsCorner outer c) (hc' : IsCorner inner c')
    (hdiag : c'.2 + c.1 = c.2 + c'.1) {r : ℕ} (hr : outer.colLen 0 ≤ r)
    (hc'_lt : c'.1 < r) :
    inner.betaNumber r c'.1 = (outer.erase c).betaNumber r c.1 + 1 := by
  have hk_add : (outer.erase c).betaNumber r c.1 + 1 = outer.betaNumber r c.1 :=
    betaNumber_erase_add_one hc r
  have h1 := hc'.rowLen_eq_snd_add_one
  have h2 := hc.rowLen_eq_snd_add_one
  have hcp : c.1 < r := hc.fst_lt_colLen_zero.trans_le hr
  rw [hk_add, betaNumber_def, betaNumber_def]
  omega

/-- **Ikeda–Naruse polynomial identity.** For `inner ≤ outer` and `outer.colLen 0 ≤ r`,
`detPoly inner outer r = vandPoly outer r * excitedPoly inner outer r`. -/
public theorem detPoly_eq_vandPoly_mul_excitedPoly
    {inner outer : YoungDiagram} (hle : inner ≤ outer)
    {r : ℕ} (hr : outer.colLen 0 ≤ r) :
    detPoly inner outer r = vandPoly outer r * excitedPoly inner outer r := by
  generalize hsz : outer.card = N
  induction N using Nat.strong_induction_on generalizing inner outer with
  | ind N ih =>
    by_cases heq : inner = outer
    · subst heq; exact detPoly_self inner hr
    · have hlt : inner < outer := lt_of_le_of_ne hle heq
      have hne_sdiff : (outer.cells \ inner.cells).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub; exact hlt.not_ge (cells_subset_iff.mp hsub)
      obtain ⟨c, hc_mem, hmax⟩ := (outer.cells \ inner.cells).exists_max_image
        (fun d ↦ d.1 + d.2) hne_sdiff
      have hc : IsCorner outer c := by
        have hcs := Finset.mem_sdiff.mp hc_mem
        rw [isCorner_def]
        refine ⟨hcs.1, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
        · have hni : (c.1, c.2 + 1) ∉ inner.cells := fun hi ↦
            hcs.2 (inner.up_left_mem le_rfl (Nat.le_succ _) hi)
          have := hmax _ (Finset.mem_sdiff.mpr ⟨hright, hni⟩)
          omega
        · have hni : (c.1 + 1, c.2) ∉ inner.cells := fun hi ↦
            hcs.2 (inner.up_left_mem (Nat.le_succ _) le_rfl hi)
          have := hmax _ (Finset.mem_sdiff.mpr ⟨hbelow, hni⟩)
          omega
      have hc_not : c ∉ inner := (Finset.mem_sdiff.mp hc_mem).2
      let outer' := outer.erase c
      have hle' : inner ≤ outer' := fun d hd ↦
        hc.mem_erase_iff.mpr ⟨hle hd, fun hEq ↦ hc_not (hEq ▸ hd)⟩
      have hcard' : outer'.card < N := by
        have hce : outer'.card + 1 = outer.card := hc.card_erase
        omega
      have hr' : outer'.colLen 0 ≤ r := by
        change (outer.erase c).colLen 0 ≤ r
        rw [hc.colLen_erase]; split_ifs <;> omega
      let k := outer'.betaNumber r c.1
      let σ : Equiv.Perm ℕ := Equiv.swap k (k + 1)
      let s : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.rename σ
      have hs_vand : s (vandPoly outer' r) = vandPoly outer r := by
        simp only [vandPoly, map_prod, map_sub, s, MvPolynomial.rename_X]
        refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
        rw [swap_betaNumber_erase hc hr (Finset.mem_range.mp hi),
          swap_betaNumber_erase hc hr (Finset.mem_Ico.mp hj).2]
      have hs_excited : ∀ (μ : YoungDiagram), μ ≤ outer' →
          s (excitedPoly μ outer' r) =
            ∑ D ∈ excitedDiagrams μ outer',
              ∏ u ∈ D, (X (outer.betaNumber r u.1) - X (u.2 + r - outer.colLen u.2)) := by
        intro μ hμ
        simp only [excitedPoly, map_sum, map_prod, map_sub, s, MvPolynomial.rename_X]
        refine Finset.sum_congr rfl fun D hD ↦ Finset.prod_congr rfl fun u hu ↦ ?_
        have hu_mem : u ∈ outer' :=
          subset_of_isExcitedDiagram hμ ((mem_excitedDiagrams_iff hμ).mp hD) hu
        have hu_lt : u.1 < r := (lt_colLen_zero_of_mem hu_mem).trans_le hr'
        rw [swap_betaNumber_erase hc hr hu_lt, swap_col_complement_erase hc hr u.2]
      have hih_inner : detPoly inner outer' r = vandPoly outer' r * excitedPoly inner outer' r :=
        ih outer'.card hcard' hle' hr' rfl
      have hs_ih_inner : s (detPoly inner outer' r) =
          vandPoly outer r * s (excitedPoly inner outer' r) := by
        rw [hih_inner, map_mul, hs_vand]
      have hs_det_mat : s (detPoly inner outer' r) =
          Matrix.det (Matrix.of fun i j : Fin r ↦
            ∏ m ∈ Finset.range (inner.betaNumber r j.val),
              (X (outer.betaNumber r i.val) - X (σ m))) :=
        rename_detPoly_erase inner hc hr
      by_cases hex_j : ∃ j₀ : Fin r, inner.betaNumber r j₀.val = k + 1
      · obtain ⟨j₀, hj₀⟩ := hex_j
        have huniq_j : ∀ j : Fin r, inner.betaNumber r j.val = k + 1 ↔ j = j₀ := by
          intro j
          refine ⟨fun hj ↦ Fin.ext (inner.injOn_betaNumber r (Set.mem_Iio.mpr j.isLt)
            (Set.mem_Iio.mpr j₀.isLt) (hj.trans hj₀.symm)), fun h ↦ h ▸ hj₀⟩
        let M : Matrix (Fin r) (Fin r) (MvPolynomial ℕ ℤ) :=
          Matrix.of fun i j : Fin r ↦
            ∏ m ∈ Finset.range (inner.betaNumber r j.val), (X (outer.betaNumber r i.val) - X m)
        let u : Fin r → MvPolynomial ℕ ℤ := fun i ↦
          ∏ m ∈ Finset.range (k + 1), (X (outer.betaNumber r i.val) - X m)
        let v : Fin r → MvPolynomial ℕ ℤ := fun i ↦
          (X k - X (k + 1)) * ∏ m ∈ Finset.range k, (X (outer.betaNumber r i.val) - X m)
        have hmat_eq : (Matrix.of fun i j : Fin r ↦
            ∏ m ∈ Finset.range (inner.betaNumber r j.val),
              (X (outer.betaNumber r i.val) - X (σ m))) = M.updateCol j₀ (u + v) := by
          refine Matrix.ext fun i j ↦ ?_
          change (∏ m ∈ Finset.range (inner.betaNumber r j.val),
            (X (outer.betaNumber r i.val) - X (σ m))) = _
          rw [prod_range_sub_X_swap]
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left hj₀, Matrix.updateCol_self, Pi.add_apply]
          · have hne : inner.betaNumber r j.val ≠ k + 1 := fun h ↦ hj ((huniq_j j).mp h)
            rw [ite_eq_right hne, Matrix.updateCol_ne hj]
            rfl
        have hMu : M.updateCol j₀ u = M := by
          refine Matrix.ext fun i j ↦ ?_
          by_cases hj : j = j₀
          · subst hj; simp [M, u, hj₀]
          · simp [Matrix.updateCol_ne hj]
        rw [hmat_eq, Matrix.det_updateCol_add, hMu] at hs_det_mat
        by_cases hex_k : ∃ i₀ : Fin r, inner.betaNumber r i₀.val = k
        · obtain ⟨i₀, hi₀⟩ := hex_k
          have hne_ij : i₀ ≠ j₀ := fun h ↦ by rw [h] at hi₀; omega
          have hMv_zero : (M.updateCol j₀ v).det = 0 := by
            have hv_smul : v = (X k - X (k + 1) : MvPolynomial ℕ ℤ) • fun i ↦ M i i₀ := by
              funext i
              simp [v, M, hi₀]
            have hcol0 : (M.updateCol j₀ fun i ↦ M i i₀).det = 0 :=
              Matrix.det_zero_of_column_eq hne_ij.symm fun i ↦ by
                simp [Matrix.updateCol_ne hne_ij]
            rw [hv_smul, Matrix.det_updateCol_smul, hcol0, mul_zero]
          rw [hMv_zero, add_zero] at hs_det_mat
          have hno_cor : ∀ c' ∈ inner.corners, c'.2 + c.1 ≠ c.2 + c'.1 := by
            intro c' hc' hdiag
            have hc'_cor : IsCorner inner c' := mem_corners.mp hc'
            have hc'_lt : c'.1 < r := (hc'_cor.fst_lt_colLen_zero.trans_le
              ((colLen_le_of_le hle 0).trans hr))
            have hc'_β : inner.betaNumber r c'.1 = k + 1 :=
              inner_betaNumber_of_corner_on_diag hc hc'_cor hdiag hr hc'_lt
            have heq_j : (⟨c'.1, hc'_lt⟩ : Fin r) = j₀ := (huniq_j ⟨c'.1, hc'_lt⟩).mp hc'_β
            have hnot_k := (inner_corner_on_diag_iff_betaNumber hle hc hr hj₀).mpr
              ⟨c', hc'_cor, congrArg Fin.val heq_j, hdiag⟩
            exact hnot_k i₀ hi₀
          have hpart : excitedDiagrams inner outer = excitedDiagrams inner outer' := by
            have h1 := filter_notMem_excitedDiagrams hle hc hc_not
            have h2 := filter_mem_excitedDiagrams_eq_empty hle hc hno_cor
            rw [← Finset.filter_union_filter_not_eq (fun D ↦ c ∈ D) (excitedDiagrams inner outer),
              h2, Finset.empty_union, h1]
          have hexc_eq : s (excitedPoly inner outer' r) = excitedPoly inner outer r := by
            rw [hs_excited inner hle', excitedPoly, hpart]
          change M.det = _
          rw [← hs_det_mat, hs_ih_inner, hexc_eq]
        · push Not at hex_k
          obtain ⟨c', hc', hcj, hdiag⟩ :=
            (inner_corner_on_diag_iff_betaNumber hle hc hr hj₀).mp hex_k
          let inner' := inner.erase c'
          have hle_in' : inner' ≤ outer' := fun d hd ↦ hle' (mem_of_mem_erase hd)
          have hih_in' :
              detPoly inner' outer' r = vandPoly outer' r * excitedPoly inner' outer' r :=
            ih outer'.card hcard' hle_in' hr' rfl
          have hs_ih_in' : s (detPoly inner' outer' r) =
              vandPoly outer r * s (excitedPoly inner' outer' r) := by
            rw [hih_in', map_mul, hs_vand]
          have hs_det_in' : s (detPoly inner' outer' r) = detPoly inner' outer r := by
            rw [rename_detPoly_erase inner' hc hr, detPoly]
            congr 1
            refine Matrix.ext fun i j ↦ ?_
            change (∏ m ∈ Finset.range (inner'.betaNumber r j.val),
              (X (outer.betaNumber r i.val) - X (σ m))) =
                ∏ m ∈ Finset.range (inner'.betaNumber r j.val),
                  (X (outer.betaNumber r i.val) - X m)
            rw [prod_range_sub_X_swap]
            have hne_k1 : inner'.betaNumber r j.val ≠ k + 1 := by
              rw [hc'.betaNumber_erase r j.val, hcj]
              split_ifs with hji
              · have : j = j₀ := Fin.ext hji.symm
                rw [this, hj₀]; omega
              · intro hEq
                exact hji (congrArg Fin.val ((huniq_j j).mp hEq).symm)
            rw [ite_eq_right hne_k1]
          have hMv_eq : (M.updateCol j₀ v).det =
              (X k - X (k + 1)) * detPoly inner' outer r := by
            have hv_smul : v = (X k - X (k + 1) : MvPolynomial ℕ ℤ) • fun (i : Fin r) ↦
                ∏ m ∈ Finset.range k, (X (outer.betaNumber r i.val) - X m) := by
              funext i
              rfl
            rw [hv_smul, Matrix.det_updateCol_smul, detPoly]
            congr 2
            refine Matrix.ext fun i j ↦ ?_
            by_cases hj : j = j₀
            · subst hj
              have hβ' : inner'.betaNumber r j.val = k := by
                simp only [inner', hc'.betaNumber_erase, hcj, ↓reduceIte, hj₀, Nat.add_sub_cancel]
              simp only [Matrix.updateCol_self, Matrix.of_apply, hβ']
            · have hne : c'.1 ≠ j.val := by rw [hcj]; exact fun h ↦ hj (Fin.ext h.symm)
              simp only [Matrix.updateCol_ne hj, M, Matrix.of_apply, inner', hc'.betaNumber_erase,
                ite_eq_right hne]
          have hc_factor :
              (X (outer.betaNumber r c.1) - X (c.2 + r - outer.colLen c.2) : MvPolynomial ℕ ℤ) =
                X (k + 1) - X k := by
            have h1 : outer.betaNumber r c.1 = k + 1 := (betaNumber_erase_add_one hc r).symm
            have h2 : c.2 + r - outer.colLen c.2 = k := by
              have hrow_c := hc.rowLen_eq_snd_add_one
              have hcol_c := hc.colLen_eq_fst_add_one
              have hcp : c.1 < r := hc.fst_lt_colLen_zero.trans_le hr
              rw [betaNumber_def] at h1; omega
            rw [h1, h2]
          have hexc_split : excitedPoly inner outer r =
              s (excitedPoly inner outer' r) +
                (X (k + 1) - X k) * s (excitedPoly inner' outer' r) := by
            rw [hs_excited inner hle', hs_excited inner' hle_in', excitedPoly]
            rw [← Finset.sum_filter_add_sum_filter_not (excitedDiagrams inner outer)
                (fun D ↦ c ∈ D),
              filter_notMem_excitedDiagrams hle hc hc_not,
              filter_mem_excitedDiagrams_of_isCorner hle hc hc_not hc' hdiag, add_comm]
            congr 1
            have hinj_ins : ∀ D₁ ∈ excitedDiagrams inner' outer',
                ∀ D₂ ∈ excitedDiagrams inner' outer', insert c D₁ = insert c D₂ → D₁ = D₂ := by
              intro D₁ hD₁ D₂ hD₂ hEq
              have h1 : c ∉ D₁ := fun h ↦
                notMem_erase (subset_of_isExcitedDiagram hle_in'
                  ((mem_excitedDiagrams_iff hle_in').mp hD₁) h)
              have h2 : c ∉ D₂ := fun h ↦
                notMem_erase (subset_of_isExcitedDiagram hle_in'
                  ((mem_excitedDiagrams_iff hle_in').mp hD₂) h)
              have := congrArg (fun S ↦ S.erase c) hEq
              simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using this
            rw [Finset.sum_image hinj_ins, Finset.mul_sum]
            refine Finset.sum_congr rfl fun D hD ↦ ?_
            have hc_not_D : c ∉ D := fun h ↦
              notMem_erase (subset_of_isExcitedDiagram hle_in'
                ((mem_excitedDiagrams_iff hle_in').mp hD) h)
            rw [Finset.prod_insert hc_not_D, hc_factor]
          have hM_det : M.det = detPoly inner outer r := rfl
          rw [hM_det, hMv_eq] at hs_det_mat
          rw [hexc_split, mul_add, ← hs_ih_inner, hs_det_mat, ← mul_assoc,
            mul_comm (vandPoly outer r), mul_assoc, ← hs_ih_in', hs_det_in']
          ring
      · push Not at hex_j
        have hs_det_eq : s (detPoly inner outer' r) = detPoly inner outer r := by
          rw [hs_det_mat, detPoly]
          congr 1
          refine Matrix.ext fun i j ↦ ?_
          change (∏ m ∈ Finset.range (inner.betaNumber r j.val),
            (X (outer.betaNumber r i.val) - X (σ m))) =
              ∏ m ∈ Finset.range (inner.betaNumber r j.val),
                (X (outer.betaNumber r i.val) - X m)
          rw [prod_range_sub_X_swap, ite_eq_right (hex_j j)]
        have hno_cor : ∀ c' ∈ inner.corners, c'.2 + c.1 ≠ c.2 + c'.1 := by
          intro c' hc' hdiag
          have hc'_cor : IsCorner inner c' := mem_corners.mp hc'
          have hc'_lt : c'.1 < r := (hc'_cor.fst_lt_colLen_zero.trans_le
            ((colLen_le_of_le hle 0).trans hr))
          have hc'_β : inner.betaNumber r c'.1 = k + 1 :=
            inner_betaNumber_of_corner_on_diag hc hc'_cor hdiag hr hc'_lt
          exact hex_j ⟨c'.1, hc'_lt⟩ hc'_β
        have hpart : excitedDiagrams inner outer = excitedDiagrams inner outer' := by
          have h1 := filter_notMem_excitedDiagrams hle hc hc_not
          have h2 := filter_mem_excitedDiagrams_eq_empty hle hc hno_cor
          rw [← Finset.filter_union_filter_not_eq (fun D ↦ c ∈ D) (excitedDiagrams inner outer),
            h2, Finset.empty_union, h1]
        have hexc_eq : s (excitedPoly inner outer' r) = excitedPoly inner outer r := by
          rw [hs_excited inner hle', excitedPoly, hpart]
        rw [← hs_det_eq, hs_ih_inner, hexc_eq]

end IkedaNaruse

end YoungDiagram

@[expose] public section

namespace YoungDiagram

open Finset Nat

section IkedaNaruse

open MvPolynomial

/-- **Naruse's Hook-Length Formula (multiplicative form over `ℕ`).** For `inner ≤ outer`,
$$e(\nu / \lambda) \prod_{u \in \nu} h_\nu(u) =
  (|\nu| - |\lambda|)! \sum_{D \in \mathcal{E}(\nu / \lambda)} \prod_{u \in D} h_\nu(u).$$ -/
theorem linearExtensionCount_skewCell_mul_prod_hookLength {inner outer : YoungDiagram}
    (h : inner ≤ outer) :
    Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) *
        ∏ u ∈ outer.cells, outer.hookLength u =
      (outer.card - inner.card).factorial *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer, ∏ u ∈ D, outer.hookLength u := by
  let r := outer.colLen 0
  have hr : outer.colLen 0 ≤ r := le_rfl
  let ev : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval (fun m : ℕ ↦ (m : ℤ))
  have hev_det : ev (detPoly inner outer r) =
      Matrix.det (Matrix.of fun i j : Fin r ↦
        ∏ m ∈ Finset.range (inner.betaNumber r j.val),
          ((outer.betaNumber r i.val : ℤ) - (m : ℤ))) := by
    rw [detPoly, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    change ev (∏ m ∈ Finset.range (inner.betaNumber r j.val),
      (X (outer.betaNumber r i.val) - X m)) = _
    simp [ev]
  have hev_vand : ev (vandPoly outer r) =
      ((∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
        (outer.betaNumber r i - outer.betaNumber r j) : ℕ) : ℤ) := by
    rw [outer.cast_prod_betaNumber_sub r]
    simp [vandPoly, ev]
  have hev_exc : ev (excitedPoly inner outer r) =
      ((∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
          ∏ u ∈ D, outer.hookLength u : ℕ) : ℤ) := by
    simp only [excitedPoly, map_sum, map_prod, map_sub, ev, MvPolynomial.eval_X, Nat.cast_sum,
      Nat.cast_prod]
    refine Finset.sum_congr rfl fun D hD ↦ Finset.prod_congr rfl fun u hu ↦ ?_
    have hu_mem : u ∈ outer :=
      PaperLib.YoungDiagram.subset_of_isExcitedDiagram h
        ((PaperLib.YoungDiagram.mem_excitedDiagrams_iff h).mp hD) hu
    have hcol : outer.colLen u.2 ≤ r := (outer.colLen_anti 0 u.2 (Nat.zero_le _)).trans hr
    have hrow : u.2 < outer.rowLen u.1 := mem_iff_lt_rowLen.mp hu_mem
    have hsum : outer.hookLength u + (u.2 + r - outer.colLen u.2) = outer.betaNumber r u.1 :=
      outer.hookLength_add_eq_betaNumber hcol hrow
    omega
  have hid := congrArg ev (detPoly_eq_vandPoly_mul_excitedPoly h hr)
  rw [map_mul, hev_det, hev_vand, hev_exc] at hid
  have haf := linearExtensionCount_skewCell_mul_prod_factorial_betaNumber h hr
  rw [hid] at haf
  have hhook := outer.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial hr
  have hV_pos : 0 < ∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
      (outer.betaNumber r i - outer.betaNumber r j) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      have := outer.betaNumber_lt_betaNumber (i := i) (j := j) (r := r) (by omega) hj'.2
      omega
  have haf_nat : Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) *
      ∏ i ∈ Finset.range r, (outer.betaNumber r i).factorial =
      (outer.card - inner.card).factorial *
        ((∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
          (outer.betaNumber r i - outer.betaNumber r j)) *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer, ∏ u ∈ D, outer.hookLength u) := by
    have hcast :
        (((Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) *
            ∏ i ∈ Finset.range r, (outer.betaNumber r i).factorial : ℕ) : ℤ)) =
        ((((outer.card - inner.card).factorial *
            ((∏ i ∈ Finset.range r, ∏ j ∈ Finset.Ico (i + 1) r,
              (outer.betaNumber r i - outer.betaNumber r j)) *
            ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
              ∏ u ∈ D, outer.hookLength u) : ℕ) : ℤ)) := by
      simp only [Nat.cast_mul, Nat.cast_prod] at haf ⊢
      simpa only [Nat.cast_prod, Nat.cast_sum] using haf
    exact Int.ofNat.inj hcast
  refine Nat.eq_of_mul_eq_mul_right hV_pos ?_
  rw [mul_assoc, hhook, haf_nat]
  ring

/-- **Naruse's Hook-Length Formula over `ℚ`.** For `inner ≤ outer`,
$$e(\nu / \lambda) = (|\nu| - |\lambda|)!
  \sum_{D \in \mathcal{E}(\nu / \lambda)} \prod_{u \in \nu \setminus D} h_\nu(u)^{-1}.$$ -/
theorem naruse_hook_length_formula_rat {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) : ℚ) =
      ((outer.card - inner.card).factorial : ℚ) *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
          ∏ u ∈ outer.cells \ D, ((outer.hookLength u : ℚ)⁻¹) := by
  have hprod_ne : (∏ u ∈ outer.cells, (outer.hookLength u : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact_mod_cast outer.prod_hookLength_pos.ne'
  have hmul : (Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) : ℚ) *
      ∏ u ∈ outer.cells, (outer.hookLength u : ℚ) =
      ((outer.card - inner.card).factorial : ℚ) *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
          ∏ u ∈ D, (outer.hookLength u : ℚ) := by
    have := linearExtensionCount_skewCell_mul_prod_hookLength h
    exact_mod_cast this
  have hdiv : ∀ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
      (∏ u ∈ outer.cells \ D, ((outer.hookLength u : ℚ)⁻¹)) *
        (∏ u ∈ outer.cells, (outer.hookLength u : ℚ)) =
      ∏ u ∈ D, (outer.hookLength u : ℚ) := by
    intro D hD
    have hsub : D ⊆ outer.cells :=
      PaperLib.YoungDiagram.subset_of_isExcitedDiagram h
        ((PaperLib.YoungDiagram.mem_excitedDiagrams_iff h).mp hD)
    have hsplit : ∏ u ∈ outer.cells, (outer.hookLength u : ℚ) =
        (∏ u ∈ outer.cells \ D, (outer.hookLength u : ℚ)) *
          ∏ u ∈ D, (outer.hookLength u : ℚ) := by
      rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub]
    have hne_sdiff : (∏ u ∈ outer.cells \ D, (outer.hookLength u : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ Nat.cast_ne_zero.mpr (outer.hookLength_pos u).ne'
    rw [hsplit, ← mul_assoc, Finset.prod_inv_distrib, inv_mul_cancel₀ hne_sdiff, one_mul]
  apply mul_right_cancel₀ hprod_ne
  rw [hmul, mul_assoc, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun D hD ↦ (hdiv D hD).symm

/-- **Naruse's Hook-Length Formula over `ℝ`.** For `inner ≤ outer`,
$$e(\nu / \lambda) = (|\nu| - |\lambda|)!
  \sum_{D \in \mathcal{E}(\nu / \lambda)} \prod_{u \in \nu \setminus D} h_\nu(u)^{-1}.$$ -/
theorem naruse_hook_length_formula {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (Order.linearExtensionCount (PaperLib.YoungDiagram.SkewCell inner outer) : ℝ) =
      ((outer.card - inner.card).factorial : ℝ) *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
          ∏ u ∈ outer.cells \ D, ((outer.hookLength u : ℝ)⁻¹) := by
  have hq := congrArg (Rat.cast (K := ℝ)) (naruse_hook_length_formula_rat h)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_sum, Rat.cast_prod, Rat.cast_inv] using hq

/-- **Naruse's Hook-Length Formula for `PaperLib.YoungDiagram.SkewSYT`.** For `inner ≤ outer`,
$$|\mathrm{SYT}(\nu / \lambda)| = (|\nu| - |\lambda|)!
  \sum_{D \in \mathcal{E}(\nu / \lambda)} \prod_{u \in \nu \setminus D} h_\nu(u)^{-1}.$$ -/
theorem card_skewSYT_eq_naruse {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (Fintype.card (PaperLib.YoungDiagram.SkewSYT inner outer) : ℝ) =
      ((outer.card - inner.card).factorial : ℝ) *
        ∑ D ∈ PaperLib.YoungDiagram.excitedDiagrams inner outer,
          ∏ u ∈ outer.cells \ D, ((outer.hookLength u : ℝ)⁻¹) := by
  rw [PaperLib.YoungDiagram.card_skewSYT_eq_linearExtensionCount]
  exact naruse_hook_length_formula h

end IkedaNaruse

/-! ### 3. Concrete nontrivial witnesses -/

section Witnesses

open PaperLib.YoungDiagram

private def diagOne : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by decide)

private def diagTwoTwo : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 2] (by decide)

private def diagThreeTwo : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 2] (by decide)

private lemma diagOne_le_diagTwoTwo : diagOne ≤ diagTwoTwo := by
  intro ⟨i, j⟩ hc
  simp only [diagOne, diagTwoTwo, YoungDiagram.mem_ofRowLens] at hc ⊢
  obtain ⟨hi, hj⟩ := hc
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact ⟨by decide, by simp at hj ⊢; omega⟩

private lemma diagOne_le_diagThreeTwo : diagOne ≤ diagThreeTwo := by
  intro ⟨i, j⟩ hc
  simp only [diagOne, diagThreeTwo, YoungDiagram.mem_ofRowLens] at hc ⊢
  obtain ⟨hi, hj⟩ := hc
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact ⟨by decide, by simp at hj ⊢; omega⟩

private lemma diagOne_cells : diagOne.cells = {(0, 0)} := by
  ext ⟨i, j⟩
  simp only [mem_cells, diagOne, YoungDiagram.mem_ofRowLens, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp at hj
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide⟩

private lemma diagTwoTwo_cells :
    diagTwoTwo.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩
  simp only [mem_cells, diagTwoTwo, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    have hi2 : i < 2 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | rfl
    · have hi0 : i = 0 := by omega
      subst hi0; simp at hj; omega
    · simp at hj; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by decide, by decide⟩

private lemma diagThreeTwo_cells :
    diagThreeTwo.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩
  simp only [mem_cells, diagThreeTwo, YoungDiagram.mem_ofRowLens, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    have hi2 : i < 2 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | rfl
    · have hi0 : i = 0 := by omega
      subst hi0; simp at hj; omega
    · simp at hj; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by decide, by decide⟩

private lemma excitedDiagrams_diagOne_eq {outer : YoungDiagram} (hle : diagOne ≤ outer)
    (h11 : (1, 1) ∈ outer) (hdiag_only : ∀ u ∈ outer.cells, u.1 = u.2 → u = (0, 0) ∨ u = (1, 1)) :
    excitedDiagrams diagOne outer = {{(0, 0)}, {(1, 1)}} := by
  ext D
  rw [mem_excitedDiagrams_iff hle]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hD
    have hcard : D.card = 1 := by
      have := card_of_isExcitedDiagram hD
      rw [YoungDiagram.card, diagOne_cells] at this
      simpa using this
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    have hu_mem : u ∈ outer.cells :=
      subset_of_isExcitedDiagram hle hD (Finset.mem_singleton_self u)
    have hdiag_inv : ∀ {E : Finset (ℕ × ℕ)},
        Relation.ReflTransGen (ExcitedStep outer) diagOne.cells E → ∀ x ∈ E, x.1 = x.2 := by
      intro E hE
      induction hE with
      | refl =>
        intro x hx; rw [diagOne_cells, Finset.mem_singleton] at hx; rw [hx]
      | tail _ hstep ih =>
        obtain ⟨i, j, hij, -, -, -, -, rfl⟩ := hstep
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · have := ih (i, j) hij; omega
        · exact ih x (Finset.mem_of_mem_erase hx')
    rcases hdiag_only u hu_mem (hdiag_inv hD u (Finset.mem_singleton_self u)) with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · rw [isExcitedDiagram_def, diagOne_cells]
    · rw [isExcitedDiagram_def, diagOne_cells]
      exact Relation.ReflTransGen.single ⟨0, 0, Finset.mem_singleton_self _,
        by decide, by decide, by decide, h11, by decide⟩

/-- For $\nu = (2, 2)$ and $\lambda = (1)$, there are exactly two excited diagrams:
`{(0, 0)}` and `{(1, 1)}`. -/
theorem excitedDiagrams_twoTwo_one :
    excitedDiagrams (YoungDiagram.ofRowLens [1] (by decide))
      (YoungDiagram.ofRowLens [2, 2] (by decide)) = {{(0, 0)}, {(1, 1)}} := by
  change excitedDiagrams diagOne diagTwoTwo = {{(0, 0)}, {(1, 1)}}
  refine excitedDiagrams_diagOne_eq diagOne_le_diagTwoTwo
    (by rw [← mem_cells, diagTwoTwo_cells]; decide) fun u hu hEq ↦ ?_
  rw [diagTwoTwo_cells] at hu
  rcases Finset.mem_insert.mp hu with rfl | h1
  · left; rfl
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp at hEq
    · rcases Finset.mem_insert.mp h2 with rfl | h3
      · simp at hEq
      · rw [Finset.mem_singleton] at h3; right; exact h3

/-- For $\nu = (2, 2)$ and $\lambda = (1)$, the skew shape has $e((2, 2) / (1)) = 2$ linear
extensions (standard Young tableaux). -/
theorem linearExtensionCount_skewCell_twoTwo_one :
    Order.linearExtensionCount
      (SkewCell (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [2, 2] (by decide))) = 2 := by
  change Order.linearExtensionCount (SkewCell diagOne diagTwoTwo) = 2
  have h := linearExtensionCount_skewCell_mul_prod_hookLength diagOne_le_diagTwoTwo
  have hhl : ∀ u, diagTwoTwo.hookLength u =
      (diagTwoTwo.rowLen u.1 - u.2 - 1) + (diagTwoTwo.colLen u.2 - u.1 - 1) + 1 := fun u ↦ by
    rw [hookLength_def, armLength_def, legLength_def]
  have hr0 : diagTwoTwo.rowLen 0 = 2 := by
    simpa [diagTwoTwo] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 2]) (hw := by decide) ⟨0, by decide⟩
  have hr1 : diagTwoTwo.rowLen 1 = 2 := by
    simpa [diagTwoTwo] using
      YoungDiagram.rowLen_ofRowLens (w := [2, 2]) (hw := by decide) ⟨1, by decide⟩
  have hc0 : diagTwoTwo.colLen 0 = 2 := by
    have : diagTwoTwo.colLen 0 = (diagTwoTwo.cells.filter (fun c ↦ c.2 = 0)).card := by
      rw [diagTwoTwo.colLen_eq_card]; congr 1
    rw [this, diagTwoTwo_cells]; rfl
  have hc1 : diagTwoTwo.colLen 1 = 2 := by
    have : diagTwoTwo.colLen 1 = (diagTwoTwo.cells.filter (fun c ↦ c.2 = 1)).card := by
      rw [diagTwoTwo.colLen_eq_card]; congr 1
    rw [this, diagTwoTwo_cells]; rfl
  have h00 : diagTwoTwo.hookLength (0, 0) = 3 := by rw [hhl, hr0, hc0]; decide
  have h01 : diagTwoTwo.hookLength (0, 1) = 2 := by rw [hhl, hr0, hc1]; decide
  have h10 : diagTwoTwo.hookLength (1, 0) = 2 := by rw [hhl, hr1, hc0]; decide
  have h11 : diagTwoTwo.hookLength (1, 1) = 1 := by rw [hhl, hr1, hc1]; decide
  have hprod : ∏ u ∈ diagTwoTwo.cells, diagTwoTwo.hookLength u = 12 := by
    rw [diagTwoTwo_cells, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, h00, h01, h10, h11]
    decide
  have hexc : excitedDiagrams diagOne diagTwoTwo = {{(0, 0)}, {(1, 1)}} :=
    excitedDiagrams_twoTwo_one
  have hsum : ∑ D ∈ excitedDiagrams diagOne diagTwoTwo, ∏ u ∈ D, diagTwoTwo.hookLength u = 4 := by
    rw [hexc, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.prod_singleton,
      Finset.prod_singleton, h00, h11]
  have hcard1 : diagOne.card = 1 := by rw [YoungDiagram.card, diagOne_cells]; rfl
  have hcard2 : diagTwoTwo.card = 4 := by rw [YoungDiagram.card, diagTwoTwo_cells]; rfl
  rw [hprod, hsum, hcard1, hcard2] at h
  have hfact : (4 - 1).factorial * 4 = 24 := by decide
  rw [hfact] at h
  omega

/-- For $\nu = (3, 2)$ and $\lambda = (1)$, there are exactly two excited diagrams:
`{(0, 0)}` and `{(1, 1)}`. -/
theorem excitedDiagrams_threeTwo_one :
    excitedDiagrams (YoungDiagram.ofRowLens [1] (by decide))
      (YoungDiagram.ofRowLens [3, 2] (by decide)) = {{(0, 0)}, {(1, 1)}} := by
  change excitedDiagrams diagOne diagThreeTwo = {{(0, 0)}, {(1, 1)}}
  refine excitedDiagrams_diagOne_eq diagOne_le_diagThreeTwo
    (by rw [← mem_cells, diagThreeTwo_cells]; decide) fun u hu hEq ↦ ?_
  rw [diagThreeTwo_cells] at hu
  rcases Finset.mem_insert.mp hu with rfl | h1
  · left; rfl
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp at hEq
    · rcases Finset.mem_insert.mp h2 with rfl | h3
      · simp at hEq
      · rcases Finset.mem_insert.mp h3 with rfl | h4
        · simp at hEq
        · rw [Finset.mem_singleton] at h4; right; exact h4

/-- For $\nu = (3, 2)$ and $\lambda = (1)$, the skew shape has $e((3, 2) / (1)) = 5$ linear
extensions (standard Young tableaux). -/
theorem linearExtensionCount_skewCell_threeTwo_one :
    Order.linearExtensionCount
      (SkewCell (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [3, 2] (by decide))) = 5 := by
  change Order.linearExtensionCount (SkewCell diagOne diagThreeTwo) = 5
  have h := linearExtensionCount_skewCell_mul_prod_hookLength diagOne_le_diagThreeTwo
  have hhl : ∀ u, diagThreeTwo.hookLength u =
      (diagThreeTwo.rowLen u.1 - u.2 - 1) + (diagThreeTwo.colLen u.2 - u.1 - 1) + 1 := fun u ↦ by
    rw [hookLength_def, armLength_def, legLength_def]
  have hr0 : diagThreeTwo.rowLen 0 = 3 := by
    simpa [diagThreeTwo] using
      YoungDiagram.rowLen_ofRowLens (w := [3, 2]) (hw := by decide) ⟨0, by decide⟩
  have hr1 : diagThreeTwo.rowLen 1 = 2 := by
    simpa [diagThreeTwo] using
      YoungDiagram.rowLen_ofRowLens (w := [3, 2]) (hw := by decide) ⟨1, by decide⟩
  have hc0 : diagThreeTwo.colLen 0 = 2 := by
    have : diagThreeTwo.colLen 0 = (diagThreeTwo.cells.filter (fun c ↦ c.2 = 0)).card := by
      rw [diagThreeTwo.colLen_eq_card]; congr 1
    rw [this, diagThreeTwo_cells]; rfl
  have hc1 : diagThreeTwo.colLen 1 = 2 := by
    have : diagThreeTwo.colLen 1 = (diagThreeTwo.cells.filter (fun c ↦ c.2 = 1)).card := by
      rw [diagThreeTwo.colLen_eq_card]; congr 1
    rw [this, diagThreeTwo_cells]; rfl
  have hc2 : diagThreeTwo.colLen 2 = 1 := by
    have : diagThreeTwo.colLen 2 = (diagThreeTwo.cells.filter (fun c ↦ c.2 = 2)).card := by
      rw [diagThreeTwo.colLen_eq_card]; congr 1
    rw [this, diagThreeTwo_cells]; rfl
  have h00 : diagThreeTwo.hookLength (0, 0) = 4 := by rw [hhl, hr0, hc0]; decide
  have h01 : diagThreeTwo.hookLength (0, 1) = 3 := by rw [hhl, hr0, hc1]; decide
  have h02 : diagThreeTwo.hookLength (0, 2) = 1 := by rw [hhl, hr0, hc2]; decide
  have h10 : diagThreeTwo.hookLength (1, 0) = 2 := by rw [hhl, hr1, hc0]; decide
  have h11 : diagThreeTwo.hookLength (1, 1) = 1 := by rw [hhl, hr1, hc1]; decide
  have hprod : ∏ u ∈ diagThreeTwo.cells, diagThreeTwo.hookLength u = 24 := by
    rw [diagThreeTwo_cells, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h00, h01, h02, h10, h11]
    decide
  have hexc : excitedDiagrams diagOne diagThreeTwo = {{(0, 0)}, {(1, 1)}} :=
    excitedDiagrams_threeTwo_one
  have hsum : ∑ D ∈ excitedDiagrams diagOne diagThreeTwo,
      ∏ u ∈ D, diagThreeTwo.hookLength u = 5 := by
    rw [hexc, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.prod_singleton,
      Finset.prod_singleton, h00, h11]
  have hcard1 : diagOne.card = 1 := by rw [YoungDiagram.card, diagOne_cells]; rfl
  have hcard2 : diagThreeTwo.card = 5 := by rw [YoungDiagram.card, diagThreeTwo_cells]; rfl
  rw [hprod, hsum, hcard1, hcard2] at h
  have hfact : (5 - 1).factorial * 5 = 120 := by decide
  rw [hfact] at h
  omega

end Witnesses

end YoungDiagram
