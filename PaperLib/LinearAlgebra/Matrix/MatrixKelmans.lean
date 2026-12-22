/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.Analysis.Matrix.SpectralSpread
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix Kelmans Transformation and Perron Root Monotonicity

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module defines
the matrix Kelmans transformation `Matrix.kelmans`, which transfers nonnegative entry mass from
index `b` to index `a` along the diagonal, column `b` to column `a`, and row `b` to row `a`
while leaving the `(a, b)`, `(b, a)`, and off-`{a, b}` entries fixed. It establishes the
entrywise, order, shift, swap-symmetry, and bilinear-form API of `Matrix.kelmans`, proves
monotonicity of the Perron root (`Matrix.perronRoot_le_kelmans`) for arbitrary entrywise
nonnegative real square matrices (not necessarily symmetric), and verifies a concrete `3 × 3`
non-symmetric witness showing strict increase of the Perron root.

## Main definitions

* `Matrix.kelmans`: matrix Kelmans transformation of `C` with respect to indices `a, b`,
  column shifts `t`, row shifts `s`, and diagonal shift `k`.

## Main results

* `Matrix.kelmans_def`, `Matrix.kelmans_apply_aa`, `Matrix.kelmans_apply_bb`,
  `Matrix.kelmans_apply_ab`, `Matrix.kelmans_apply_ba`, `Matrix.kelmans_apply_ia`,
  `Matrix.kelmans_apply_ib`, `Matrix.kelmans_apply_aj`, `Matrix.kelmans_apply_bj`,
  `Matrix.kelmans_apply_other`: definitional and entrywise evaluation API for `Matrix.kelmans`.
* `Matrix.kelmans_nonneg`, `Matrix.kelmans_aa_ge_bb`, `Matrix.kelmans_ia_ge_ib`,
  `Matrix.kelmans_aj_ge_bj`, `Matrix.kelmans_add_const`, `Matrix.kelmans_submatrix_swap`,
  `Matrix.dotProduct_kelmans_sub_mulVec`: nonnegativity, entrywise dominance, constant-shift
  equivariance, swap symmetry, and bilinear-form expansion.
* `Matrix.perronRoot_le_kelmans`: Perron root monotonicity under the matrix Kelmans
  transformation for general (not necessarily symmetric) entrywise nonnegative real matrices.
* `Matrix.exists_not_isSymm_kelmans_perronRoot_lt`: concrete `3 × 3` non-symmetric witness with
  exact Perron roots `6 < 8`.

## References

* A. K. Kelmans, *On graphs with randomly deleted edges*, Acta Math. Acad. Sci. Hungar. **37**
  (1981), 77–88, `doi:10.1007/bf01904874`.
* P. Csikvári, *On a conjecture of V. Nikiforov*, Discrete Math. **309** (2009), 4522–4526,
  `doi:10.1016/j.disc.2009.02.013`.
* L. Kao and C.-W. Weng, *A note on the largest real eigenvalue of a nonnegative matrix*,
  Appl. Math. Sci. **15** (2021), no. 12, 553–557, `doi:10.12988/ams.2021.914558`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  `doi:10.1007/978-1-4614-1939-6`, `ISBN 978-1-4614-1938-9`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, `ISBN 978-0-521-83940-2`.
* Yen-Jen Cheng, Louis Kao, Chih-Wen Weng, *Sharp bounds of the $A_\alpha$-spectral radii of
  mixed trees*, arXiv:2112.01721 (2021) (source licensed under CC BY 4.0).

## Tags

matrix Kelmans transformation, nonnegative matrix, Perron root, Perron--Frobenius theory
-/

public section

open scoped Matrix BigOperators Topology
open Filter

namespace Matrix

/-! ### 1. Definition and entrywise API -/

section Defs

variable {ι R : Type*} [DecidableEq ι] [Add R] [Sub R]

/-- The **matrix Kelmans transformation** of `C` with respect to indices `a, b`, column shifts `t`,
row shifts `s`, and diagonal shift `k`. When `a ≠ b`, it adds `k` to `(a, a)`, subtracts `k` from
`(b, b)`, preserves `(a, b)` and `(b, a)`, shifts `(i, a) ↦ C i a + t i` and
`(i, b) ↦ C i b - t i` for `i ∉ {a, b}`, shifts `(a, j) ↦ C a j + s j` and
`(b, j) ↦ C b j - s j` for `j ∉ {a, b}`, and leaves all remaining entries unchanged. -/
@[expose]
def kelmans (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R) : Matrix ι ι R :=
  Matrix.of fun i j ↦
    if i = a ∧ j = a then C a a + k
    else if i = b ∧ j = b then C b b - k
    else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then C i j
    else if j = a then C i a + t i
    else if j = b then C i b - t i
    else if i = a then C a j + s j
    else if i = b then C b j - s j
    else C i j

/-- Definitional expansion of `Matrix.kelmans`. -/
theorem kelmans_def (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R) :
    C.kelmans a b t s k = Matrix.of fun i j ↦
      if i = a ∧ j = a then C a a + k
      else if i = b ∧ j = b then C b b - k
      else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then C i j
      else if j = a then C i a + t i
      else if j = b then C i b - t i
      else if i = a then C a j + s j
      else if i = b then C b j - s j
      else C i j := by
  rfl

/-- The `(a, a)` entry of `C.kelmans a b t s k` equals `C a a + k`. -/
@[simp, grind =]
theorem kelmans_apply_aa (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R) :
    C.kelmans a b t s k a a = C a a + k := by
  simp [kelmans]

/-- When `a ≠ b`, the `(b, b)` entry of `C.kelmans a b t s k` equals `C b b - k`. -/
@[simp, grind =]
theorem kelmans_apply_bb (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R) :
    C.kelmans a b t s k b b = C b b - k := by
  simp [kelmans, hab.symm]

/-- When `a ≠ b`, the `(a, b)` entry of `C.kelmans a b t s k` equals `C a b`. -/
@[simp, grind =]
theorem kelmans_apply_ab (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R) :
    C.kelmans a b t s k a b = C a b := by
  simp [kelmans, hab, hab.symm]

/-- When `a ≠ b`, the `(b, a)` entry of `C.kelmans a b t s k` equals `C b a`. -/
@[simp, grind =]
theorem kelmans_apply_ba (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R) :
    C.kelmans a b t s k b a = C b a := by
  simp [kelmans, hab, hab.symm]

/-- For `i ∉ {a, b}`, the `(i, a)` entry of `C.kelmans a b t s k` equals `C i a + t i`. -/
@[simp, grind =]
theorem kelmans_apply_ia (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R)
    {i : ι} (hia : i ≠ a) (hib : i ≠ b) :
    C.kelmans a b t s k i a = C i a + t i := by
  simp [kelmans, hia, hib]

/-- When `a ≠ b` and `i ∉ {a, b}`, the `(i, b)` entry of `C.kelmans a b t s k` equals
`C i b - t i`. -/
@[simp, grind =]
theorem kelmans_apply_ib (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R)
    {i : ι} (hia : i ≠ a) (hib : i ≠ b) :
    C.kelmans a b t s k i b = C i b - t i := by
  simp [kelmans, hab.symm, hia, hib]

/-- For `j ∉ {a, b}`, the `(a, j)` entry of `C.kelmans a b t s k` equals `C a j + s j`. -/
@[simp, grind =]
theorem kelmans_apply_aj (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R)
    {j : ι} (hja : j ≠ a) (hjb : j ≠ b) :
    C.kelmans a b t s k a j = C a j + s j := by
  simp [kelmans, hja, hjb]

/-- When `a ≠ b` and `j ∉ {a, b}`, the `(b, j)` entry of `C.kelmans a b t s k` equals
`C b j - s j`. -/
@[simp, grind =]
theorem kelmans_apply_bj (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R)
    {j : ι} (hja : j ≠ a) (hjb : j ≠ b) :
    C.kelmans a b t s k b j = C b j - s j := by
  simp [kelmans, hab.symm, hja, hjb]

/-- For `i, j ∉ {a, b}`, the `(i, j)` entry of `C.kelmans a b t s k` equals `C i j`. -/
@[simp, grind =]
theorem kelmans_apply_other (C : Matrix ι ι R) (a b : ι) (t s : ι → R) (k : R)
    {i j : ι} (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    C.kelmans a b t s k i j = C i j := by
  simp [kelmans, hia, hib, hja, hjb]

end Defs

/-! ### 2. Order, shift, swap-symmetry, and bilinear-form properties -/

section OrderAndAlgebra

variable {ι R : Type*} [DecidableEq ι]

private lemma sub_le_add_of_nonneg_of_sub_le [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {x y d : R} (hd0 : 0 ≤ d) (hxy : y - x ≤ d) :
    y - d ≤ x + d :=
  (sub_le_iff_le_add.mpr (by rwa [add_comm, ← sub_le_iff_le_add])).trans
    (le_add_of_nonneg_right hd0)

private lemma ne_of_mem_erase_erase [Fintype ι] {a b i : ι}
    (hi : i ∈ (Finset.univ.erase a).erase b) : i ≠ a ∧ i ≠ b := by
  have hb := Finset.mem_erase.mp hi
  have ha := Finset.mem_erase.mp hb.2
  exact ⟨ha.1, hb.1⟩

private lemma sum_univ_eq_add_add_erase_erase [Fintype ι] [AddCommMonoid R]
    {a b : ι} (hab : a ≠ b) (f : ι → R) :
    ∑ i : ι, f i = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
  have ha : a ∈ (Finset.univ : Finset ι) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]

/-- Entrywise nonnegativity is preserved by `Matrix.kelmans` whenever the shifts are nonnegative
and bounded above by the corresponding entries of row/column `b`. -/
theorem kelmans_nonneg [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {C : Matrix ι ι R} (hC : ∀ i j, 0 ≤ C i j) {a b : ι} {t s : ι → R} {k : R}
    (hk0 : 0 ≤ k) (hk1 : k ≤ C b b)
    (ht0 : ∀ i, i ≠ a → i ≠ b → 0 ≤ t i) (ht1 : ∀ i, i ≠ a → i ≠ b → t i ≤ C i b)
    (hs0 : ∀ j, j ≠ a → j ≠ b → 0 ≤ s j) (hs1 : ∀ j, j ≠ a → j ≠ b → s j ≤ C b j) :
    ∀ i j, 0 ≤ C.kelmans a b t s k i j := by
  intro i j
  rw [kelmans_def, Matrix.of_apply]
  split_ifs with haa hbb hab hja hjb hia hib
  · exact add_nonneg (hC a a) hk0
  · exact sub_nonneg.mpr hk1
  · exact hC i j
  · exact add_nonneg (hC i a)
      (ht0 i (fun h ↦ haa ⟨h, hja⟩) (fun h ↦ hab (Or.inr ⟨h, hja⟩)))
  · exact sub_nonneg.mpr
      (ht1 i (fun h ↦ hab (Or.inl ⟨h, hjb⟩)) (fun h ↦ hbb ⟨h, hjb⟩))
  · exact add_nonneg (hC a j)
      (hs0 j (fun h ↦ haa ⟨hia, h⟩) (fun h ↦ hab (Or.inl ⟨hia, h⟩)))
  · exact sub_nonneg.mpr
      (hs1 j (fun h ↦ hab (Or.inr ⟨hib, h⟩)) (fun h ↦ hbb ⟨hib, h⟩))
  · exact hC i j

/-- When `a ≠ b`, `0 ≤ k`, and `C b b - C a a ≤ k`, the `(a, a)` entry of `C.kelmans a b t s k`
dominates the `(b, b)` entry. -/
theorem kelmans_aa_ge_bb [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {C : Matrix ι ι R} {a b : ι} (hab : a ≠ b) (t s : ι → R) {k : R}
    (hk0 : 0 ≤ k) (hk : C b b - C a a ≤ k) :
    C.kelmans a b t s k b b ≤ C.kelmans a b t s k a a := by
  rw [kelmans_apply_bb C hab, kelmans_apply_aa]
  exact sub_le_add_of_nonneg_of_sub_le hk0 hk

/-- When `a ≠ b`, `i ∉ {a, b}`, `0 ≤ t i`, and `C i b - C i a ≤ t i`, the `(i, a)` entry of
`C.kelmans a b t s k` dominates the `(i, b)` entry. -/
theorem kelmans_ia_ge_ib [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {C : Matrix ι ι R} {a b : ι} (hab : a ≠ b) {t : ι → R} (s : ι → R) (k : R)
    {i : ι} (hia : i ≠ a) (hib : i ≠ b) (ht0 : 0 ≤ t i) (ht : C i b - C i a ≤ t i) :
    C.kelmans a b t s k i b ≤ C.kelmans a b t s k i a := by
  rw [kelmans_apply_ib C hab _ _ _ hia hib, kelmans_apply_ia _ _ _ _ _ _ hia hib]
  exact sub_le_add_of_nonneg_of_sub_le ht0 ht

/-- When `a ≠ b`, `j ∉ {a, b}`, `0 ≤ s j`, and `C b j - C a j ≤ s j`, the `(a, j)` entry of
`C.kelmans a b t s k` dominates the `(b, j)` entry. -/
theorem kelmans_aj_ge_bj [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {C : Matrix ι ι R} {a b : ι} (hab : a ≠ b) (t : ι → R) {s : ι → R} (k : R)
    {j : ι} (hja : j ≠ a) (hjb : j ≠ b) (hs0 : 0 ≤ s j) (hs : C b j - C a j ≤ s j) :
    C.kelmans a b t s k b j ≤ C.kelmans a b t s k a j := by
  rw [kelmans_apply_bj C hab _ _ _ hja hjb, kelmans_apply_aj _ _ _ _ _ _ hja hjb]
  exact sub_le_add_of_nonneg_of_sub_le hs0 hs

/-- Adding a constant multiple of the all-ones matrix commutes with `Matrix.kelmans`. -/
theorem kelmans_add_const [NonAssocRing R] (C : Matrix ι ι R) (a b : ι)
    (t s : ι → R) (k c : R) :
    (C + c • Matrix.of fun _ _ ↦ (1 : R)).kelmans a b t s k =
      C.kelmans a b t s k + c • Matrix.of fun _ _ ↦ (1 : R) := by
  ext i j
  rw [kelmans_def, Matrix.add_apply, kelmans_def]
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  split_ifs <;> abel

/-- Swapping `a` and `b` in `C` (when `a ≠ b` and `C a b = C b a`) expresses `C.kelmans a b t s k`
as a Kelmans transformation of `C.submatrix (Equiv.swap a b) (Equiv.swap a b)` with residual shifts
`t i - (C i b - C i a)`, `s j - (C b j - C a j)`, and `k - (C b b - C a a)`. -/
theorem kelmans_submatrix_swap [AddCommGroup R] {C : Matrix ι ι R} {a b : ι}
    (hab : a ≠ b) (hcab : C a b = C b a) (t s : ι → R) (k : R) :
    (C.submatrix (Equiv.swap a b) (Equiv.swap a b)).kelmans a b
        (fun i ↦ t i - (C i b - C i a)) (fun j ↦ s j - (C b j - C a j))
        (k - (C b b - C a a)) = C.kelmans a b t s k := by
  ext i j
  by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b
  all_goals subst_vars; try exact absurd rfl hab
  all_goals simp [Equiv.swap_apply_of_ne_of_ne, *]
  all_goals abel

/-- Bilinear-form expansion of `y ⬝ᵥ ((C.kelmans a b t s k - C) *ᵥ x)` when `a ≠ b`: the
perturbation splits into column-shift, row-shift, and diagonal-shift contributions over
`(Finset.univ.erase a).erase b`. -/
theorem dotProduct_kelmans_sub_mulVec [Fintype ι] [CommRing R]
    (C : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (t s : ι → R) (k : R) (x y : ι → R) :
    y ⬝ᵥ ((C.kelmans a b t s k - C) *ᵥ x) =
      (∑ i ∈ (Finset.univ.erase a).erase b, y i * t i * (x a - x b)) +
        (y a - y b) * (∑ j ∈ (Finset.univ.erase a).erase b, s j * x j) +
        k * (y a * x a - y b * x b) := by
  let S : Finset ι := (Finset.univ.erase a).erase b
  -- Step 1: Evaluate the `a`-th, `b`-th, and off-`{a, b}` coordinates of `(C' - C) *ᵥ x`.
  have hrow_a : ((C.kelmans a b t s k - C) *ᵥ x) a = k * x a + ∑ j ∈ S, s j * x j := by
    rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_add_erase_erase hab]
    have hsum : ∑ j ∈ S, (C.kelmans a b t s k - C) a j * x j = ∑ j ∈ S, s j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hja, hjb⟩ := ne_of_mem_erase_erase hj
        simp [hja, hjb]
    simp only [Matrix.sub_apply] at hsum ⊢
    rw [hsum]
    simp [hab]
  have hrow_b : ((C.kelmans a b t s k - C) *ᵥ x) b = -(k * x b) - ∑ j ∈ S, s j * x j := by
    rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_add_erase_erase hab]
    have hsum : ∑ j ∈ S, (C.kelmans a b t s k - C) b j * x j = -(∑ j ∈ S, s j * x j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hja, hjb⟩ := ne_of_mem_erase_erase hj
        simp [hab, hja, hjb]
    simp only [Matrix.sub_apply] at hsum ⊢
    rw [hsum]
    simp only [kelmans_apply_ba C hab, kelmans_apply_bb C hab, sub_self, zero_mul,
      sub_sub_cancel_left, neg_mul, zero_add]
    ring
  have hrow_i : ∀ i ∈ S, ((C.kelmans a b t s k - C) *ᵥ x) i = t i * (x a - x b) := fun i hi ↦ by
    obtain ⟨hia, hib⟩ := ne_of_mem_erase_erase hi
    rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_add_erase_erase hab]
    have hsum : ∑ j ∈ S, (C.kelmans a b t s k - C) i j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hja, hjb⟩ := ne_of_mem_erase_erase hj
        simp [hia, hib, hja, hjb]
    simp only [Matrix.sub_apply] at hsum ⊢
    rw [hsum]
    simp only [kelmans_apply_ia _ _ _ _ _ _ hia hib, kelmans_apply_ib C hab _ _ _ hia hib,
      add_sub_cancel_left, sub_sub_cancel_left, neg_mul, add_zero]
    ring
  -- Step 2: Assemble `y ⬝ᵥ ((C' - C) *ᵥ x)` over `a`, `b`, and `S`.
  rw [dotProduct, sum_univ_eq_add_add_erase_erase hab, hrow_a, hrow_b]
  have hsum_i :
      ∑ i ∈ S, y i * ((C.kelmans a b t s k - C) *ᵥ x) i =
        ∑ i ∈ S, y i * t i * (x a - x b) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hrow_i i hi]; ring
  rw [show ∑ i ∈ (Finset.univ.erase a).erase b, y i * ((C.kelmans a b t s k - C) *ᵥ x) i =
      ∑ i ∈ S, y i * ((C.kelmans a b t s k - C) *ᵥ x) i from rfl, hsum_i]
  ring

end OrderAndAlgebra

/-! ### 3. Perron root monotonicity under the matrix Kelmans transformation -/

section PerronMonotonicity

private lemma perronRoot_eq_of_pos_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 0 ≤ r)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u) :
    perronRoot A = r := by
  rw [perronRoot_def, spectralRadius_eq_of_mulVec_eq_smul hA hu hAu, ENNReal.toReal_ofReal hr]

private lemma perronRoot_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ = perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [perronRoot_def, perronRoot_def, hmap, spectralRadius_transpose]

private lemma dotProduct_sub_mulVec_eq {ι : Type*} [Fintype ι]
    {C' M : Matrix ι ι ℝ} {ρ' ρ : ℝ} {y u : ι → ℝ}
    (hy : C'ᵀ *ᵥ y = ρ' • y) (hu : M *ᵥ u = ρ • u) :
    y ⬝ᵥ ((C' - M) *ᵥ u) = (ρ' - ρ) * (y ⬝ᵥ u) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hy, hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma dotProduct_kelmans_sub_mulVec_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {a b : ι} (hab : a ≠ b) {t s : ι → ℝ} {k : ℝ}
    (hk0 : 0 ≤ k) (ht0 : ∀ i, i ≠ a → i ≠ b → 0 ≤ t i) (hs0 : ∀ j, j ≠ a → j ≠ b → 0 ≤ s j)
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxb : x b ≤ x a) (hyb : y b ≤ y a) :
    0 ≤ y ⬝ᵥ ((M.kelmans a b t s k - M) *ᵥ x) := by
  rw [dotProduct_kelmans_sub_mulVec M hab t s k x y]
  have hcol : 0 ≤ ∑ i ∈ (Finset.univ.erase a).erase b, y i * t i * (x a - x b) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨hia, hib⟩ := ne_of_mem_erase_erase hi
    exact mul_nonneg (mul_nonneg (hy i).le (ht0 i hia hib)) (sub_nonneg.mpr hxb)
  have hrow : 0 ≤ (y a - y b) * ∑ j ∈ (Finset.univ.erase a).erase b, s j * x j := by
    refine mul_nonneg (sub_nonneg.mpr hyb) (Finset.sum_nonneg fun j hj ↦ ?_)
    obtain ⟨hja, hjb⟩ := ne_of_mem_erase_erase hj
    exact mul_nonneg (hs0 j hja hjb) (hx j).le
  have hdiag : 0 ≤ k * (y a * x a - y b * x b) :=
    mul_nonneg hk0 (sub_nonneg.mpr (mul_le_mul hyb hxb (hx b).le (hy a).le))
  linarith

private lemma left_perronVec_coord_le_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 < C i j) {a b : ι} (hab : a ≠ b) (hcab : C a b = C b a)
    {t s : ι → ℝ} {k : ℝ} (hC' : ∀ i j, 0 < C.kelmans a b t s k i j)
    (hk_lo : max 0 (C b b - C a a) ≤ k)
    (ht_lo : ∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i)
    {ρ' : ℝ} {y : ι → ℝ} (hy_pos : ∀ i, 0 < y i)
    (hy_eig : (C.kelmans a b t s k)ᵀ *ᵥ y = ρ' • y)
    (hρ'_eq : perronRoot (C.kelmans a b t s k) = ρ') :
    y b ≤ y a := by
  have _ : Nonempty ι := ⟨a⟩
  set C' : Matrix ι ι ℝ := C.kelmans a b t s k
  obtain ⟨r', hr'_pos, x', hx'_pos, hx'_eig⟩ := exists_mulVec_eq_smul_of_pos hC'
  have hr'_eq : r' = ρ' := by
    rw [← hρ'_eq]
    exact (perronRoot_eq_of_pos_mulVec (fun i j ↦ (hC' i j).le) hr'_pos.le hx'_pos hx'_eig).symm
  have hC'bb_lt : C' b b < ρ' := by
    have hb_eq : (C' *ᵥ x') b = ρ' * x' b := by
      simpa [hr'_eq] using congrFun hx'_eig b
    rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_add_erase_erase hab] at hb_eq
    have hpos_ba : 0 < C' b a * x' a := mul_pos (hC' b a) (hx'_pos a)
    have hnn_rest : 0 ≤ ∑ j ∈ (Finset.univ.erase a).erase b, C' b j * x' j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC' b j).le (hx'_pos j).le
    exact lt_of_mul_lt_mul_right (by linarith) (hx'_pos b).le
  have hya : (C'ᵀ *ᵥ y) a = ρ' * y a := by simpa using congrFun hy_eig a
  have hyb : (C'ᵀ *ᵥ y) b = ρ' * y b := by simpa using congrFun hy_eig b
  rw [Matrix.mulVec, dotProduct, sum_univ_eq_add_add_erase_erase hab] at hya hyb
  simp only [Matrix.transpose_apply] at hya hyb
  have hC'ab : C' a b = C a b := kelmans_apply_ab C hab t s k
  have hC'ba : C' b a = C a b := (kelmans_apply_ba C hab t s k).trans hcab.symm
  have hcoeff_pos : 0 < ρ' + C a b - C' b b := by linarith [hC a b]
  have hdiag_ge : C' b b ≤ C' a a :=
    kelmans_aa_ge_bb hab t s (le_trans (le_max_left _ _) hk_lo)
      (le_trans (le_max_right _ _) hk_lo)
  have hsum_nonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase a).erase b, (C' i a - C' i b) * y i := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    obtain ⟨hia, hib⟩ := ne_of_mem_erase_erase hi
    have hle := kelmans_ia_ge_ib hab s k hia hib
      (le_trans (le_max_left _ _) (ht_lo i hia hib))
      (le_trans (le_max_right _ _) (ht_lo i hia hib))
    exact mul_nonneg (sub_nonneg.mpr hle) (hy_pos i).le
  have hsum_sub :
      (∑ i ∈ (Finset.univ.erase a).erase b, C' i a * y i) -
        (∑ i ∈ (Finset.univ.erase a).erase b, C' i b * y i) =
        ∑ i ∈ (Finset.univ.erase a).erase b, (C' i a - C' i b) * y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hid :
      (ρ' + C a b - C' b b) * (y a - y b) =
        (C' a a - C' b b) * y a +
          ∑ i ∈ (Finset.univ.erase a).erase b, (C' i a - C' i b) * y i := by
    rw [← hsum_sub]
    rw [hC'ab] at hyb
    rw [hC'ba] at hya
    linarith
  have hprod_nn : 0 ≤ (ρ' + C a b - C' b b) * (y a - y b) := by
    rw [hid]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hdiag_ge) (hy_pos a).le) hsum_nonneg
  linarith [nonneg_of_mul_nonneg_right hprod_nn hcoeff_pos]

private lemma perronRoot_le_kelmans_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 < C i j) {a b : ι} (hab : a ≠ b) (hcab : C a b = C b a)
    {t s : ι → ℝ} {k : ℝ} (hC' : ∀ i j, 0 < C.kelmans a b t s k i j)
    (hk_lo : max 0 (C b b - C a a) ≤ k)
    (ht_lo : ∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i)
    (hs_lo : ∀ j, j ≠ a → j ≠ b → max 0 (C b j - C a j) ≤ s j) :
    perronRoot C ≤ perronRoot (C.kelmans a b t s k) := by
  have _ : Nonempty ι := ⟨a⟩
  set C' : Matrix ι ι ℝ := C.kelmans a b t s k
  -- Step 1: Extract a positive left Perron eigenpair `(ρ', y)` of `C'` and deduce `y b ≤ y a`.
  obtain ⟨ρ', hρ'_pos, y, hy_pos, hy_eig⟩ :=
    exists_mulVec_eq_smul_of_pos (A := C'ᵀ) (fun i j ↦ hC' j i)
  have hρ'_eq : perronRoot C' = ρ' := by
    rw [← perronRoot_transpose]
    exact perronRoot_eq_of_pos_mulVec (fun i j ↦ (hC' j i).le) hρ'_pos.le hy_pos hy_eig
  have hyb_le : y b ≤ y a :=
    left_perronVec_coord_le_of_pos hC hab hcab hC' hk_lo ht_lo hy_pos hy_eig hρ'_eq
  -- Step 2: Extract a positive right Perron eigenpair `(ρ, x)` of `C`.
  obtain ⟨ρ, hρ_pos, x, hx_pos, hx_eig⟩ := exists_mulVec_eq_smul_of_pos hC
  have hρ_eq : perronRoot C = ρ :=
    perronRoot_eq_of_pos_mulVec (fun i j ↦ (hC i j).le) hρ_pos.le hx_pos hx_eig
  -- Step 3: Compare `ρ` and `ρ'` via `y ⬝ᵥ ((C' - M) *ᵥ u)`, swapping `(a, b)` if `x a < x b`.
  have hle_of_mulVec : ∀ {M : Matrix ι ι ℝ} {u : ι → ℝ},
      (∀ i, 0 < u i) → M *ᵥ u = ρ • u → 0 ≤ y ⬝ᵥ ((C' - M) *ᵥ u) → ρ ≤ ρ' := by
    intro M u hu_pos hu_eig hnn
    rw [dotProduct_sub_mulVec_eq hy_eig hu_eig] at hnn
    have hyu_pos : 0 < y ⬝ᵥ u :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hy_pos i) (hu_pos i)) Finset.univ_nonempty
    linarith [nonneg_of_mul_nonneg_left hnn hyu_pos]
  rw [hρ_eq, hρ'_eq]
  rcases le_total (x b) (x a) with hxb | hxa
  · exact hle_of_mulVec hx_pos hx_eig <|
      dotProduct_kelmans_sub_mulVec_nonneg hab
        (le_trans (le_max_left _ _) hk_lo)
        (fun i hia hib ↦ le_trans (le_max_left _ _) (ht_lo i hia hib))
        (fun j hja hjb ↦ le_trans (le_max_left _ _) (hs_lo j hja hjb))
        hx_pos hy_pos hxb hyb_le
  · let σ : Equiv.Perm ι := Equiv.swap a b
    let Ctilde : Matrix ι ι ℝ := C.submatrix σ σ
    let xtilde : ι → ℝ := x ∘ σ
    have hxtilde_pos : ∀ i, 0 < xtilde i := fun i ↦ hx_pos (σ i)
    have hxtilde_eig : Ctilde *ᵥ xtilde = ρ • xtilde := by
      ext i
      have hi := congrFun hx_eig (σ i)
      simp only [Ctilde, xtilde, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [Equiv.sum_comp σ (fun j ↦ C (σ i) j * x j)]
      exact hi
    have hxtilde_ba : xtilde b ≤ xtilde a := by
      simpa [xtilde, σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hxa
    have hC'_swap :
        C' = Ctilde.kelmans a b (fun i ↦ t i - (C i b - C i a))
          (fun j ↦ s j - (C b j - C a j)) (k - (C b b - C a a)) :=
      (kelmans_submatrix_swap hab hcab t s k).symm
    exact hle_of_mulVec hxtilde_pos hxtilde_eig <| by
      rw [hC'_swap]
      exact dotProduct_kelmans_sub_mulVec_nonneg hab
        (sub_nonneg.mpr (le_trans (le_max_right _ _) hk_lo))
        (fun i hia hib ↦ sub_nonneg.mpr (le_trans (le_max_right _ _) (ht_lo i hia hib)))
        (fun j hja hjb ↦ sub_nonneg.mpr (le_trans (le_max_right _ _) (hs_lo j hja hjb)))
        hxtilde_pos hy_pos hxtilde_ba hyb_le

/-- **Perron root monotonicity under the matrix Kelmans transformation**: for any entrywise
nonnegative real square matrix `C` (not necessarily symmetric), distinct indices `a ≠ b` with
`C a b = C b a`, and shift parameters `k`, `t`, `s` satisfying
`max 0 (C b b - C a a) ≤ k ≤ C b b`, `max 0 (C i b - C i a) ≤ t i ≤ C i b` for `i ∉ {a, b}`, and
`max 0 (C b j - C a j) ≤ s j ≤ C b j` for `j ∉ {a, b}`, the Perron root satisfies
`perronRoot C ≤ perronRoot (C.kelmans a b t s k)`. -/
theorem perronRoot_le_kelmans {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a b : ι} (hab : a ≠ b) (hcab : C a b = C b a)
    {t s : ι → ℝ} {k : ℝ}
    (hk_lo : max 0 (C b b - C a a) ≤ k) (hk_hi : k ≤ C b b)
    (ht_lo : ∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i)
    (ht_hi : ∀ i, i ≠ a → i ≠ b → t i ≤ C i b)
    (hs_lo : ∀ j, j ≠ a → j ≠ b → max 0 (C b j - C a j) ≤ s j)
    (hs_hi : ∀ j, j ≠ a → j ≠ b → s j ≤ C b j) :
    perronRoot C ≤ perronRoot (C.kelmans a b t s k) := by
  have _ : Nonempty ι := ⟨a⟩
  set C' : Matrix ι ι ℝ := C.kelmans a b t s k
  have hC'_nn : ∀ i j, 0 ≤ C' i j :=
    kelmans_nonneg hC (le_trans (le_max_left _ _) hk_lo) hk_hi
      (fun i hia hib ↦ le_trans (le_max_left _ _) (ht_lo i hia hib)) ht_hi
      (fun j hja hjb ↦ le_trans (le_max_left _ _) (hs_lo j hja hjb)) hs_hi
  -- Step 1: Perturb `C` and `C'` by `ε_m • J` (`ε_m = (m + 1)⁻¹`) so both become strictly positive.
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1
  let eps : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have heps_pos : ∀ m, 0 < eps m := fun m ↦ by positivity
  have heps_le : ∀ m, eps m ≤ 1 := fun m ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have heps_tendsto : Tendsto eps atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Cm : ℕ → Matrix ι ι ℝ := fun m ↦ C + eps m • J
  let C'm : ℕ → Matrix ι ι ℝ := fun m ↦ C' + eps m • J
  have hC'm_eq : ∀ m, C'm m = (Cm m).kelmans a b t s k := fun m ↦
    (kelmans_add_const C a b t s k (eps m)).symm
  have hCm_pos : ∀ m i j, 0 < Cm m i j := fun m i j ↦ by
    simp only [Cm, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    linarith [hC i j, heps_pos m]
  have hC'm_pos : ∀ m i j, 0 < C'm m i j := fun m i j ↦ by
    simp only [C'm, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    linarith [hC'_nn i j, heps_pos m]
  -- Step 2: Apply Perron monotonicity and the positive case to sandwich `perronRoot (C'm m)`.
  have hstep : ∀ m, perronRoot C ≤ perronRoot (C'm m) := fun m ↦ by
    have hle1 : perronRoot C ≤ perronRoot (Cm m) :=
      perronRoot_mono_of_nonneg hC fun i j ↦ by
        simp only [Cm, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          mul_one]
        linarith [heps_pos m]
    have hle2 : perronRoot (Cm m) ≤ perronRoot (C'm m) := by
      rw [hC'm_eq m]
      refine perronRoot_le_kelmans_of_pos (hCm_pos m) hab ?_ ?_ ?_ ?_ ?_
      · simp only [Cm, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          mul_one, hcab]
      · simpa [← hC'm_eq m] using hC'm_pos m
      · simpa [Cm, J] using hk_lo
      · intro i hia hib; simpa [Cm, J] using ht_lo i hia hib
      · intro j hja hjb; simpa [Cm, J] using hs_lo j hja hjb
    exact hle1.trans hle2
  have hupper : ∀ m, perronRoot (C'm m) ≤ perronRoot (C' + J) := fun m ↦
    perronRoot_mono_of_nonneg (fun i j ↦ (hC'm_pos m i j).le) fun i j ↦ by
      simp only [C'm, J, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      linarith [heps_le m]
  -- Step 3: Normalize positive eigenvectors of `C'm m` on the simplex and pass to a subsequence.
  have heig : ∀ m, ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      C'm m *ᵥ v = perronRoot (C'm m) • v := fun m ↦ by
    obtain ⟨r, hr_pos, u, hu_pos, hu_eig⟩ := exists_mulVec_eq_smul_of_pos (hC'm_pos m)
    have hreq : perronRoot (C'm m) = r :=
      perronRoot_eq_of_pos_mulVec (fun i j ↦ (hC'm_pos m i j).le) hr_pos.le hu_pos hu_eig
    set S_u : ℝ := ∑ i, u i
    have hSu_pos : 0 < S_u := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
    refine ⟨S_u⁻¹ • u, fun i ↦ mul_nonneg (inv_nonneg.mpr hSu_pos.le) (hu_pos i).le, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hSu_pos.ne'
    · rw [hreq, Matrix.mulVec_smul, hu_eig, smul_comm]
  choose v hv_nn hv_sum hv_eig using heig
  let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hsum_cont : Continuous (fun w : ι → ℝ ↦ ∑ i : ι, w i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  have hS_closed : IsClosed S := by
    have hEq : S = (⋂ i : ι, {w : ι → ℝ | 0 ≤ w i}) ∩ {w : ι → ℝ | ∑ i, w i = 1} := by
      ext w
      simp [S]
    rw [hEq]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq hsum_cont continuous_const)
  have hS_sub : S ⊆ Set.pi Set.univ fun (_ : ι) ↦ Set.Icc (0 : ℝ) 1 := fun w hw i _ ↦
    ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  let K : Set (ℝ × (ι → ℝ)) := Set.Icc (perronRoot C) (perronRoot (C' + J)) ×ˢ S
  have hK_compact : IsCompact K := isCompact_Icc.prod hS_compact
  have hmem : ∀ m, (perronRoot (C'm m), v m) ∈ K := fun m ↦
    ⟨⟨hstep m, hupper m⟩, hv_nn m, hv_sum m⟩
  obtain ⟨⟨r, w⟩, ⟨hr_mem, hw_nn, hw_sum⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_compact.tendsto_subseq hmem
  -- Step 4: Pass the eigen-equation to the limit `C' *ᵥ w = r • w` and conclude `ρ(C) ≤ r ≤ ρ(C')`.
  have hr_tendsto : Tendsto (fun m ↦ perronRoot (C'm (φ m))) atTop (nhds r) :=
    (continuous_fst.tendsto (r, w)).comp hφ_tendsto
  have hv_tendsto : Tendsto (fun m ↦ v (φ m)) atTop (nhds w) :=
    (continuous_snd.tendsto (r, w)).comp hφ_tendsto
  have hC'w : C' *ᵥ w = r • w := by
    ext i
    have hlhs :
        Tendsto (fun m ↦ (C'm (φ m) *ᵥ v (φ m)) i) atTop (nhds ((C' *ᵥ w) i)) := by
      have heq_f : ∀ m, (C'm (φ m) *ᵥ v (φ m)) i =
          ∑ j, (C' i j + eps (φ m)) * v (φ m) j := fun m ↦ by
        simp [C'm, J, Matrix.mulVec, dotProduct]
      simp_rw [heq_f]
      have hterm : ∀ j : ι, Tendsto (fun m ↦ (C' i j + eps (φ m)) * v (φ m) j) atTop
          (nhds ((C' i j + 0) * w j)) := fun j ↦
        (tendsto_const_nhds.add (heps_tendsto.comp hφ_mono.tendsto_atTop)).mul
          ((tendsto_pi_nhds.mp hv_tendsto) j)
      simpa [Matrix.mulVec, dotProduct] using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    have hrhs :
        Tendsto (fun m ↦ (perronRoot (C'm (φ m)) • v (φ m)) i) atTop (nhds ((r • w) i)) := by
      simpa [Pi.smul_apply, smul_eq_mul] using
        hr_tendsto.mul ((tendsto_pi_nhds.mp hv_tendsto) i)
    have hfun_eq :
        (fun m ↦ (C'm (φ m) *ᵥ v (φ m)) i) =
          (fun m ↦ (perronRoot (C'm (φ m)) • v (φ m)) i) :=
      funext fun m ↦ congrFun (hv_eig (φ m)) i
    rw [hfun_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0] at hw_sum
    simp at hw_sum
  have hle_spec : ENNReal.ofReal r ≤ spectralRadius ℂ (C'.map Complex.ofReal) :=
    ofReal_le_spectralRadius_of_smul_le_mulVec hC'_nn hw_nn hw_ne (le_of_eq hC'w.symm)
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot C',
    ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg C')] at hle_spec
  exact hr_mem.1.trans hle_spec

end PerronMonotonicity

/-! ### 4. Concrete non-symmetric intended-domain witness -/

section Witness

/-- Concrete `3 × 3` non-symmetric intended-domain witness: there exists a non-symmetric entrywise
nonnegative real `3 × 3` matrix `C` with `C 0 1 = C 1 0` and strictly positive shifts `k`, `t 2`,
`s 2` satisfying all hypotheses of `Matrix.perronRoot_le_kelmans` for which `perronRoot C = 6`,
`perronRoot (C.kelmans 0 1 t s k) = 8`, and `perronRoot C < perronRoot (C.kelmans 0 1 t s k)`. -/
theorem exists_not_isSymm_kelmans_perronRoot_lt :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) (t s : Fin 3 → ℝ) (k : ℝ),
      ¬ C.IsSymm ∧ (∀ i j, 0 ≤ C i j) ∧ a ≠ b ∧ C a b = C b a ∧
      max 0 (C b b - C a a) ≤ k ∧ k ≤ C b b ∧
      (∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i ∧ t i ≤ C i b) ∧
      (∀ j, j ≠ a → j ≠ b → max 0 (C b j - C a j) ≤ s j ∧ s j ≤ C b j) ∧
      perronRoot C = 6 ∧ perronRoot (C.kelmans a b t s k) = 8 ∧
      perronRoot C < perronRoot (C.kelmans a b t s k) := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => 1
    | 1, 2 => 13
    | 2, 0 => 3
    | 2, 1 => 1
    | _, _ => 0
  let t : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  let s : Fin 3 → ℝ := fun j ↦ if j = 2 then 13 else 0
  let k : ℝ := 1
  have hnsymm : ¬ C.IsSymm := fun h ↦ by
    have h02 := h.apply 2 0
    norm_num [C] at h02
  have hCnn : ∀ i j : Fin 3, 0 ≤ C i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [C]
  have hab : (0 : Fin 3) ≠ 1 := by decide
  have hcab : C 0 1 = C 1 0 := by norm_num [C]
  have hk_lo : max 0 (C 1 1 - C 0 0) ≤ k := by norm_num [C, k]
  have hk_hi : k ≤ C 1 1 := by norm_num [C, k]
  have ht_cond : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → max 0 (C i 1 - C i 0) ≤ t i ∧ t i ≤ C i 1 := by
    intro i hi0 hi1
    fin_cases i
    · exact absurd rfl hi0
    · exact absurd rfl hi1
    · norm_num [C, t]
  have hs_cond : ∀ j : Fin 3, j ≠ 0 → j ≠ 1 → max 0 (C 1 j - C 0 j) ≤ s j ∧ s j ≤ C 1 j := by
    intro j hj0 hj1
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd rfl hj1
    · norm_num [C, s]
  let u : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 1 | 1 => 3 | _ => 1
  have hu_pos : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hCu : C *ᵥ u = (6 : ℝ) • u := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, C, u] <;> norm_num
  have hρC : perronRoot C = 6 :=
    perronRoot_eq_of_pos_mulVec hCnn (by norm_num) hu_pos hCu
  have hC'nn : ∀ i j : Fin 3, 0 ≤ C.kelmans 0 1 t s k i j :=
    kelmans_nonneg hCnn (by norm_num [k]) hk_hi
      (fun i hi0 hi1 ↦ le_trans (le_max_left _ _) (ht_cond i hi0 hi1).1)
      (fun i hi0 hi1 ↦ (ht_cond i hi0 hi1).2)
      (fun j hj0 hj1 ↦ le_trans (le_max_left _ _) (hs_cond j hj0 hj1).1)
      (fun j hj0 hj1 ↦ (hs_cond j hj0 hj1).2)
  let v : Fin 3 → ℝ := fun i ↦ match i.val with | 0 => 4 | 1 => 1 | _ => 2
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hC'v : C.kelmans 0 1 t s k *ᵥ v = (8 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, kelmans_def, C, t, s, k, v] <;>
      norm_num
  have hρC' : perronRoot (C.kelmans 0 1 t s k) = 8 :=
    perronRoot_eq_of_pos_mulVec hC'nn (by norm_num) hv_pos hC'v
  exact ⟨C, 0, 1, t, s, k, hnsymm, hCnn, hab, hcab, hk_lo, hk_hi, ht_cond, hs_cond,
    hρC, hρC', by linarith⟩

end Witness

end Matrix
