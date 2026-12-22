module

public import PaperLib.GroupTheory.Braid.StrandForgetting
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Tactic.Group

/-!
# Multilinear Magnus Expansion and Milnor Invariants on Pure Braids

This module builds on `PaperLib.GroupTheory.Braid.StrandForgetting` to define and establish the
fundamental algebraic properties of Milnor invariants on the classical pure braid group
`TauCeti.BraidGroup.pureSubgroup n`:

1. **Multilinear Magnus expansion**: the upper-triangular unipotent Magnus representation
   `TauCeti.BraidGroup.magnusUpperRep` on `FreeGroup (Fin k)` valued in
   `(Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)ˣ`, whose `(0, k)` matrix entry extracts the
   multilinear coefficient of `x_0 x_1 ⋯ x_{k-1}`.
2. **$m$-th Milnor invariants**: the top-strand invariant `TauCeti.BraidGroup.milnorTopInvariant`
   defined via the last-strand combing isomorphism `pureBraidCombingEquiv`, the general $m$-th
   Milnor invariant `TauCeti.BraidGroup.milnorInvariant` along an arbitrary order-preserving
   embedding `f : Fin (m + 1) ↪o Fin n`, and the three-strand specialization
   `TauCeti.BraidGroup.milnorThree`.
3. **Additivity, conjugation equivariance, and Borromean rings witness**: on pairwise-unlinked
   3-strand pure braids (`IsUnlinked p`), `milnorThree` is additive under multiplication and
   transforms under conjugation by any braid `b : BraidGroup 3` by the sign of the strand
   permutation `Equiv.Perm.sign (permHom 3 b)`, and is realized nontrivially (`-1`) by the
   classical Borromean rings pure braid `TauCeti.BraidGroup.borromeanBraid`.

## Main declarations

* `TauCeti.BraidGroup.magnusUpperRep`: upper-triangular unipotent Magnus representation.
* `TauCeti.BraidGroup.milnorTopInvariant`, `TauCeti.BraidGroup.tripleOrderEmb`,
  `TauCeti.BraidGroup.milnorInvariant`, `TauCeti.BraidGroup.milnorThree`: $m$-th Milnor invariants
  on `pureSubgroup n`.
* `TauCeti.BraidGroup.milnorThree_mul_of_isUnlinked`,
  `TauCeti.BraidGroup.milnorThree_conj_of_isUnlinked`,
  `TauCeti.BraidGroup.milnorThree_conj_eq_zero_iff_of_isUnlinked`: additivity and signed
  conjugation equivariance on unlinked 3-strand pure braids.
* `TauCeti.BraidGroup.borromeanBraid`, `TauCeti.BraidGroup.isUnlinked_borromeanBraid`,
  `TauCeti.BraidGroup.milnorThree_borromeanBraid`, `TauCeti.BraidGroup.borromeanBraid_ne_one`:
  Borromean rings non-vacuity witness.

## References

* Maxim Arnold, Christian Kondor, *Topological invariants of sorting networks*, arXiv:2104.12715
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.BraidGroup

/-! ### Multilinear Magnus Expansion and $m$-th Milnor Invariants -/

section MilnorInvariants

private def magnusGenMat (k : ℕ) (i : Fin k) (s : ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  1 + Matrix.single i.castSucc i.succ s

private lemma magnusGenMat_single_sq (k : ℕ) (i : Fin k) (x y : ℤ) :
    Matrix.single i.castSucc i.succ x * Matrix.single i.castSucc i.succ y = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  simp only [Matrix.single_apply]
  split_ifs with h1 h2
  · exfalso
    have heq : (i.succ : ℕ) = (i.castSucc : ℕ) := by
      rw [h1.2, ← h2.1]
    simp at heq
  · simp
  · simp
  · simp

private lemma magnusGenMat_mul_inv (k : ℕ) (i : Fin k) :
    magnusGenMat k i 1 * magnusGenMat k i (-1) = 1 := by
  simp only [magnusGenMat, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    magnusGenMat_single_sq, add_zero]
  ext a b
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> omega

private lemma magnusGenMat_inv_mul (k : ℕ) (i : Fin k) :
    magnusGenMat k i (-1) * magnusGenMat k i 1 = 1 := by
  simp only [magnusGenMat, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    magnusGenMat_single_sq, add_zero]
  ext a b
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> omega

/-- The upper-triangular unipotent Magnus representation
`FreeGroup (Fin k) →* (Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)ˣ` sending `FreeGroup.of i` to
`1 + E_{i, i+1}`, whose `(0, k)` matrix entry extracts the multilinear coefficient of
`x_0 x_1 ⋯ x_{k-1}`. -/
def magnusUpperRep (k : ℕ) : FreeGroup (Fin k) →* (Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)ˣ :=
  FreeGroup.lift fun i ↦
    ⟨magnusGenMat k i 1, magnusGenMat k i (-1),
      magnusGenMat_mul_inv k i, magnusGenMat_inv_mul k i⟩

@[simp, grind =]
theorem magnusUpperRep_of (k : ℕ) (i : Fin k) :
    (magnusUpperRep k (FreeGroup.of i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) =
      1 + Matrix.single i.castSucc i.succ 1 := by
  rw [magnusUpperRep, FreeGroup.lift_apply_of]
  rfl

theorem magnusUpperRep_of_inv (k : ℕ) (i : Fin k) :
    (magnusUpperRep k (FreeGroup.of i)⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) =
      1 + Matrix.single i.castSucc i.succ (-1) := by
  have h1 : (magnusUpperRep k (FreeGroup.of i)⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) *
      (magnusUpperRep k (FreeGroup.of i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have h2 : (magnusUpperRep k (FreeGroup.of i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) *
      (1 + Matrix.single i.castSucc i.succ (-1)) = 1 := by
    rw [magnusUpperRep_of]
    exact magnusGenMat_mul_inv k i
  calc (magnusUpperRep k (FreeGroup.of i)⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
      = (magnusUpperRep k (FreeGroup.of i)⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) *
          ((magnusUpperRep k (FreeGroup.of i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) *
            (1 + Matrix.single i.castSucc i.succ (-1))) := by rw [h2, mul_one]
    _ = ((magnusUpperRep k (FreeGroup.of i)⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) *
          (magnusUpperRep k (FreeGroup.of i) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)) *
          (1 + Matrix.single i.castSucc i.succ (-1)) := by rw [mul_assoc]
    _ = 1 + Matrix.single i.castSucc i.succ (-1) := by rw [h1, one_mul]

/-- Top-strand Milnor invariant $\mu_{k+1}(0, 1, \dots, k)$ of a `(k + 1)`-strand pure braid
`q : pureSubgroup (k + 1)`, defined as the `(0, k)` matrix entry of `magnusUpperRep k` evaluated
on the last-strand combing word `((pureBraidCombingEquiv k).symm q).left`. -/
@[expose] noncomputable def milnorTopInvariant {k : ℕ} (q : pureSubgroup (k + 1)) : ℤ :=
  (magnusUpperRep k ((pureBraidCombingEquiv k).symm q).left :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) 0 (Fin.last k)

/-- The $m$-th Milnor invariant $\mu_{m+1}(f(0), \dots, f(m))$ of a pure braid
`p : pureSubgroup n` along an ordered `(m + 1)`-tuple of strands `f : Fin (m + 1) ↪o Fin n`. -/
@[expose] noncomputable def milnorInvariant {n : ℕ} (p : pureSubgroup n) {m : ℕ}
    (f : Fin (m + 1) ↪o Fin n) : ℤ :=
  milnorTopInvariant (forgetStrandsHom f p)

/-- The unique order-preserving embedding `Fin 3 ↪o Fin n` selecting three strands
`i < j < l`. -/
@[expose] def tripleOrderEmb {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun x ↦ match x with | 0 => i | 1 => j | 2 => l)
    fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [lt_trans hij hjl]

@[simp, grind =]
theorem tripleOrderEmb_zero {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    tripleOrderEmb i j l hij hjl 0 = i :=
  (rfl)

@[simp, grind =]
theorem tripleOrderEmb_one {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    tripleOrderEmb i j l hij hjl 1 = j :=
  (rfl)

@[simp, grind =]
theorem tripleOrderEmb_two {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    tripleOrderEmb i j l hij hjl 2 = l :=
  (rfl)

/-- The third-order Milnor invariant $\mu_3(i, j, l)$ of a pure braid `p : pureSubgroup n` on an
ordered triple of strands `i < j < l`. -/
@[expose] noncomputable def milnorThree {n : ℕ} (p : pureSubgroup n) (i j l : Fin n)
    (hij : i < j) (hjl : j < l) : ℤ :=
  milnorInvariant p (tripleOrderEmb i j l hij hjl)

@[simp, grind =]
theorem milnorTopInvariant_one (k : ℕ) [NeZero k] :
    milnorTopInvariant (1 : pureSubgroup (k + 1)) = 0 := by
  simp [milnorTopInvariant, Fin.ext_iff, NeZero.ne']

@[simp, grind =]
theorem milnorThree_one {n : ℕ} (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    milnorThree (1 : pureSubgroup n) i j l hij hjl = 0 := by
  simp [milnorThree, milnorInvariant]

private lemma milnorThree_three_eq_milnorTop (p : pureSubgroup 3) :
    milnorThree p 0 1 2 (by decide) (by decide) = milnorTopInvariant p := by
  have hemb : tripleOrderEmb (n := 3) 0 1 2 (by decide) (by decide) =
      RelEmbedding.refl (· ≤ ·) := by
    ext x
    fin_cases x <;> rfl
  rw [milnorThree, milnorInvariant, hemb, forgetStrandsHom_refl]
  rfl

private lemma pureBraidCombingEquiv_symm_pureLastHom (w : FreeGroup (Fin 2)) :
    ((pureBraidCombingEquiv 2).symm
      ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩).left = w := by
  have h : (⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ : pureSubgroup 3) =
      pureBraidCombingEquiv 2 ⟨w, 1⟩ := by
    ext
    simp [coe_pureBraidCombingEquiv_apply]
  rw [h, MulEquiv.symm_apply_apply]

private def freeExp2 (i : Fin 2) (u : FreeGroup (Fin 2)) : ℤ :=
  (FreeGroup.lift (fun j : Fin 2 ↦ Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) u).toAdd

private lemma freeExp2_one (i : Fin 2) : freeExp2 i 1 = 0 := by
  simp [freeExp2]

private lemma freeExp2_of (i j : Fin 2) :
    freeExp2 i (FreeGroup.of j) = if j = i then 1 else 0 := by
  simp [freeExp2]

private lemma freeExp2_mul (i : Fin 2) (u v : FreeGroup (Fin 2)) :
    freeExp2 i (u * v) = freeExp2 i u + freeExp2 i v := by
  simp only [freeExp2, map_mul, toAdd_mul]

private lemma freeExp2_inv (i : Fin 2) (u : FreeGroup (Fin 2)) :
    freeExp2 i u⁻¹ = -freeExp2 i u := by
  simp only [freeExp2, map_inv, toAdd_inv]

private lemma magnusUpperRep_two_form (u : FreeGroup (Fin 2)) :
    let M : Matrix (Fin 3) (Fin 3) ℤ := (magnusUpperRep 2 u : Matrix (Fin 3) (Fin 3) ℤ)
    M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 0 1 = freeExp2 0 u ∧ M 1 2 = freeExp2 1 u := by
  induction u using FreeGroup.induction_on with
  | one =>
    simp [freeExp2_one]
  | of i =>
    fin_cases i <;> simp [freeExp2_of]
  | inv_of i _ =>
    dsimp only
    rw [magnusUpperRep_of_inv]
    fin_cases i <;> simp [freeExp2_inv, freeExp2_of]
  | mul x y ihx ihy =>
    dsimp only at ihx ihy ⊢
    rcases ihx with ⟨hx00, hx11, hx22, hx10, hx20, hx21, hx01, hx12⟩
    rcases ihy with ⟨hy00, hy11, hy22, hy10, hy20, hy21, hy01, hy12⟩
    have hmul : (magnusUpperRep 2 (x * y) : Matrix (Fin 3) (Fin 3) ℤ) =
        (magnusUpperRep 2 x : Matrix (Fin 3) (Fin 3) ℤ) *
          (magnusUpperRep 2 y : Matrix (Fin 3) (Fin 3) ℤ) := by
      rw [map_mul, Units.val_mul]
    rw [hmul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx00, hy00, hy10, hy20]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx10, hx11, hy11, hy21]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx20, hx21, hx22, hy22]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx10, hx11, hy10, hy20]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx20, hx21, hx22, hy20]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, hx20, hx21, hy11, hx22, hy21]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, freeExp2_mul, hx00, hx01, hy01, hy11, hy21]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, freeExp2_mul, hx10, hx11, hy12, hx12, hy22]; ring

private lemma magnusUpperRep_two_mul_entry (x y : FreeGroup (Fin 2)) :
    (magnusUpperRep 2 (x * y) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
      (magnusUpperRep 2 x : Matrix (Fin 3) (Fin 3) ℤ) 0 2 +
        (magnusUpperRep 2 y : Matrix (Fin 3) (Fin 3) ℤ) 0 2 +
        freeExp2 0 x * freeExp2 1 y := by
  have hx := magnusUpperRep_two_form x
  have hy := magnusUpperRep_two_form y
  dsimp only at hx hy
  rcases hx with ⟨hx00, hx11, hx22, hx10, hx20, hx21, hx01, hx12⟩
  rcases hy with ⟨hy00, hy11, hy22, hy10, hy20, hy21, hy01, hy12⟩
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hx00, hy22, hx01, hy12]
  ring

private lemma magnusUpperRep_two_entry_of (i : Fin 2) :
    (magnusUpperRep 2 (FreeGroup.of i) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
  fin_cases i <;> simp

private lemma magnusUpperRep_two_entry_inv_of (i : Fin 2) :
    (magnusUpperRep 2 (FreeGroup.of i)⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
  have h1 := magnusUpperRep_two_mul_entry (FreeGroup.of i) (FreeGroup.of i)⁻¹
  rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_ne (by decide),
    magnusUpperRep_two_entry_of] at h1
  have h01 : freeExp2 0 (FreeGroup.of i) * freeExp2 1 (FreeGroup.of i)⁻¹ = 0 := by
    fin_cases i <;> decide
  rw [h01] at h1
  linarith

private lemma forgetStrandsHom_pair01_eq_deleteLast (p : pureSubgroup 3) :
    forgetStrandsHom (pairOrderEmb (n := 3) 0 1 (by decide)) p = deleteLastHom 2 p := by
  obtain ⟨b, hb⟩ := p
  rw [pureSubgroup_eq_closure] at hb
  have hsub : Subgroup.closure
      {b : BraidGroup 3 | ∃ (i j : Fin 3) (hij : i < j), b = pureBraidGen i j hij} ≤
      pureSubgroup 3 := by
    rw [← pureSubgroup_eq_closure]
  induction hb using Subgroup.closure_induction with
  | mem _ hgen =>
    rcases hgen with ⟨a, c, hac, rfl⟩
    fin_cases a <;> fin_cases c <;> dsimp only at hac ⊢
    all_goals try exact absurd hac (by decide)
    · change forgetStrandsHom (pairOrderEmb (n := 3) 0 1 (by decide))
          ⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ =
        deleteLastHom 2
          ⟨pureBraidGen (n := 3) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
      let q01 : pureSubgroup 2 :=
        ⟨pureBraidGen (n := 2) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
      have hcast : (⟨pureBraidGen (n := 3) 0 1 (by decide),
            pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup 3) =
          ⟨castSuccHom 2 q01.val,
            (mem_pureSubgroup_castSuccHom_iff q01.val).mpr q01.property⟩ :=
        Subtype.ext (castSuccHom_pureBraidGen (n := 2) 0 1 (by decide)).symm
      rw [(forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 0 1 (by decide))
          (by decide)).1 0 1 (by decide)
          (pairOrderEmb_zero 0 1 (by decide)) (pairOrderEmb_one 0 1 (by decide)),
        hcast, deleteLastHom_castSuccHom]
    · change forgetStrandsHom (pairOrderEmb (n := 3) 0 1 (by decide))
          ⟨pureBraidGen (n := 3) 0 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ =
        deleteLastHom 2
          ⟨pureBraidGen (n := 3) 0 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
      have hlast : (⟨pureBraidGen (n := 3) 0 2 (by decide),
            pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup 3) =
          ⟨pureLastHom 2 (FreeGroup.of 0)⁻¹, pureLastHom_mem_pureSubgroup _⟩ := by
        ext
        simp [pureLastHom_of, pureLastGen_def]
      rw [(forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 0 1 (by decide))
          (by decide)).2 (Or.inr (by
            rintro ⟨x, hx⟩; fin_cases x <;>
              simp [pairOrderEmb_zero, pairOrderEmb_one] at hx)),
        hlast, deleteLastHom_pureLastHom]
    · change forgetStrandsHom (pairOrderEmb (n := 3) 0 1 (by decide))
          ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ =
        deleteLastHom 2
          ⟨pureBraidGen (n := 3) 1 2 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
      have hlast : (⟨pureBraidGen (n := 3) 1 2 (by decide),
            pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup 3) =
          ⟨pureLastHom 2 (FreeGroup.of 1)⁻¹, pureLastHom_mem_pureSubgroup _⟩ := by
        ext
        simp [pureLastHom_of, pureLastGen_def]
      rw [(forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 0 1 (by decide))
          (by decide)).2 (Or.inr (by
            rintro ⟨x, hx⟩; fin_cases x <;>
              simp [pairOrderEmb_zero, pairOrderEmb_one] at hx)),
        hlast, deleteLastHom_pureLastHom]
  | one =>
    have h1 : (⟨1, Subgroup.one_mem _⟩ : pureSubgroup 3) = 1 := rfl
    rw [h1, map_one, map_one]
  | mul x y hx hy ihx ihy =>
    have hmul : (⟨x * y, Subgroup.mul_mem _ (hsub hx) (hsub hy)⟩ : pureSubgroup 3) =
        (⟨x, hsub hx⟩ : pureSubgroup 3) * ⟨y, hsub hy⟩ := rfl
    rw [hmul, map_mul, map_mul, ihx, ihy]
  | inv x hx ih =>
    have hinv : (⟨x⁻¹, Subgroup.inv_mem _ (hsub hx)⟩ : pureSubgroup 3) =
        (⟨x, hsub hx⟩ : pureSubgroup 3)⁻¹ := rfl
    rw [hinv, map_inv, map_inv, ih]

private lemma pureLastHom_two_pair_exp (w : FreeGroup (Fin 2)) :
    (ArtinGroup.exponentSum (CoxeterMatrix.A 1)
      (forgetStrandsHom (pairOrderEmb (n := 3) 0 2 (by decide))
        ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩).val).toAdd =
      -2 * freeExp2 0 w ∧
    (ArtinGroup.exponentSum (CoxeterMatrix.A 1)
      (forgetStrandsHom (pairOrderEmb (n := 3) 1 2 (by decide))
        ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩).val).toAdd =
      -2 * freeExp2 1 w := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  induction w using FreeGroup.induction_on with
  | one =>
    have h1 : (⟨pureLastHom 2 1, pureLastHom_mem_pureSubgroup 1⟩ : pureSubgroup 3) = 1 :=
      Subtype.ext (map_one _)
    rw [h1, map_one, map_one, Subgroup.coe_one, map_one, toAdd_one]
    simp [freeExp2_one]
  | of i =>
    fin_cases i <;> dsimp only
    · rw [fin2Zero]
      simp only [pureLastHom_of, pureLastGen_def]
      have hinv : (⟨(pureBraidGen (n := 3) (Fin.castSucc 0) (Fin.last 2) (by decide))⁻¹,
          Subgroup.inv_mem _ (pureBraidGen_mem_pureSubgroup _ _ _)⟩ : pureSubgroup 3) =
          (⟨pureBraidGen (n := 3) 0 2 (by decide),
            pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup 3)⁻¹ := rfl
      rw [hinv, map_inv, map_inv, Subgroup.coe_inv, map_inv, toAdd_inv,
        (forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 0 2 (by decide))
          (by decide)).1 0 1 (by decide)
          (pairOrderEmb_zero 0 2 (by decide)) (pairOrderEmb_one 0 2 (by decide)),
        exponentSum_pureBraidGen (n := 2) 0 1 (by decide),
        (forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 1 2 (by decide))
          (by decide)).2 (Or.inl (by
            rintro ⟨x, hx⟩; fin_cases x <;>
              simp [pairOrderEmb_zero, pairOrderEmb_one] at hx)),
        inv_one, Subgroup.coe_one, map_one, toAdd_one]
      simp [freeExp2_of]
    · rw [fin2One]
      simp only [pureLastHom_of, pureLastGen_def]
      have hinv : (⟨(pureBraidGen (n := 3) (Fin.castSucc 1) (Fin.last 2) (by decide))⁻¹,
          Subgroup.inv_mem _ (pureBraidGen_mem_pureSubgroup _ _ _)⟩ : pureSubgroup 3) =
          (⟨pureBraidGen (n := 3) 1 2 (by decide),
            pureBraidGen_mem_pureSubgroup _ _ _⟩ : pureSubgroup 3)⁻¹ := rfl
      rw [hinv, map_inv, map_inv, Subgroup.coe_inv, map_inv, toAdd_inv,
        (forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 1 2 (by decide))
          (by decide)).1 0 1 (by decide)
          (pairOrderEmb_zero 1 2 (by decide)) (pairOrderEmb_one 1 2 (by decide)),
        Subgroup.coe_inv, map_inv, toAdd_inv,
        exponentSum_pureBraidGen (n := 2) 0 1 (by decide),
        (forgetStrandsHom_pureBraidGen (pairOrderEmb (n := 3) 0 2 (by decide))
          (by decide)).2 (Or.inl (by
            rintro ⟨x, hx⟩; fin_cases x <;>
              simp [pairOrderEmb_zero, pairOrderEmb_one] at hx)),
        Subgroup.coe_one, map_one, toAdd_one]
      simp [freeExp2_of]
  | inv_of i ih =>
    have hp_inv : (⟨pureLastHom 2 (FreeGroup.of i)⁻¹,
        pureLastHom_mem_pureSubgroup _⟩ : pureSubgroup 3) =
        (⟨pureLastHom 2 (FreeGroup.of i),
          pureLastHom_mem_pureSubgroup _⟩ : pureSubgroup 3)⁻¹ :=
      Subtype.ext (map_inv _ _)
    rw [hp_inv, map_inv, map_inv, Subgroup.coe_inv, map_inv, toAdd_inv,
      Subgroup.coe_inv, map_inv, toAdd_inv, ih.1, ih.2, freeExp2_inv, freeExp2_inv]
    exact ⟨by ring, by ring⟩
  | mul x y ihx ihy =>
    have hp_mul : (⟨pureLastHom 2 (x * y),
        pureLastHom_mem_pureSubgroup _⟩ : pureSubgroup 3) =
        ⟨pureLastHom 2 x, pureLastHom_mem_pureSubgroup _⟩ *
          ⟨pureLastHom 2 y, pureLastHom_mem_pureSubgroup _⟩ :=
      Subtype.ext (map_mul _ _ _)
    rw [hp_mul, map_mul, map_mul, Subgroup.coe_mul, map_mul, toAdd_mul,
      Subgroup.coe_mul, map_mul, toAdd_mul, ihx.1, ihx.2, ihy.1, ihy.2,
      freeExp2_mul, freeExp2_mul]
    exact ⟨by ring, by ring⟩

private lemma unlinked_three_combing_props (p : pureSubgroup 3) (hp : IsUnlinked p) :
    ((pureBraidCombingEquiv 2).symm p).right = 1 ∧
      freeExp2 0 ((pureBraidCombingEquiv 2).symm p).left = 0 ∧
      freeExp2 1 ((pureBraidCombingEquiv 2).symm p).left = 0 := by
  have hr : ((pureBraidCombingEquiv 2).symm p).right = 1 := by
    have h01 := hp 0 1 (by decide)
    have hdel : forgetStrandsHom (pairOrderEmb (n := 3) 0 1 (by decide)) p =
        ((pureBraidCombingEquiv 2).symm p).right := by
      rw [forgetStrandsHom_pair01_eq_deleteLast, deleteLastHom_def]
      rfl
    have h2 := two_mul_linkingNumber_eq_exponentSum p 0 1 (by decide)
    rw [h01, mul_zero, hdel] at h2
    set q := ((pureBraidCombingEquiv 2).symm p).right
    obtain ⟨b, hb⟩ := q
    rw [pureSubgroup_eq_closure] at hb
    have hq_exp : ∀ (g : BraidGroup 2) (hg : g ∈ Subgroup.closure
        {b : BraidGroup 2 | ∃ (i j : Fin 2) (hij : i < j), b = pureBraidGen i j hij}),
        g = sigma ⟨0, by decide⟩ ^
          (ArtinGroup.exponentSum (CoxeterMatrix.A 1) g).toAdd := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem _ hgen =>
        rcases hgen with ⟨a, c, hac, rfl⟩
        have ha0 : a = 0 := by fin_cases a <;> fin_cases c <;> simp_all
        have hc1 : c = 1 := by fin_cases a <;> fin_cases c <;> simp_all
        subst ha0 hc1
        rw [pureBraidGen_of_succ (n := 2) (i := 0) (j := 1) (by decide) rfl]
        change sigma ⟨0, by decide⟩ ^ 2 =
          sigma ⟨0, by decide⟩ ^
            (ArtinGroup.exponentSum (CoxeterMatrix.A 1) (sigma ⟨0, by decide⟩ ^ 2)).toAdd
        rw [sq, map_mul, exponentSum_sigma (n := 2)]
        exact (sq _).symm
      | one => simp
      | mul x y _ _ ih1 ih2 =>
        rw [map_mul, toAdd_mul, zpow_add]
        conv_lhs => rw [ih1, ih2]
      | inv x _ ih =>
        rw [map_inv, toAdd_inv, zpow_neg]
        conv_lhs => rw [ih]
    have hb_eq : b = sigma ⟨0, by decide⟩ ^
        (ArtinGroup.exponentSum (CoxeterMatrix.A 1) b).toAdd :=
      hq_exp b hb
    rw [← h2, zpow_zero] at hb_eq
    exact Subtype.ext hb_eq
  have hcomb := pureBraidCombingEquiv_symm_left_mul_right p
  rw [hr, Subgroup.coe_one, map_one, mul_one] at hcomb
  set u := ((pureBraidCombingEquiv 2).symm p).left
  have hu_exp := pureLastHom_two_pair_exp u
  have hp_eq : p = ⟨pureLastHom 2 u, pureLastHom_mem_pureSubgroup u⟩ := Subtype.ext hcomb.symm
  have h02 := two_mul_linkingNumber_eq_exponentSum p 0 2 (by decide)
  have h12 := two_mul_linkingNumber_eq_exponentSum p 1 2 (by decide)
  rw [hp 0 2 (by decide), mul_zero, hp_eq, hu_exp.1] at h02
  rw [hp 1 2 (by decide), mul_zero, hp_eq, hu_exp.2] at h12
  exact ⟨hr, by omega, by omega⟩

private lemma pureLastHom_two_linking_eq (w : FreeGroup (Fin 2)) :
    linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 0 1 (by decide) = 0 ∧
      linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 0 2 (by decide) =
        -freeExp2 0 w ∧
      linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 1 2 (by decide) =
        -freeExp2 1 w := by
  have h01 :
      linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 0 1 (by decide) = 0 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [mul_zero, two_mul_linkingNumber_eq_exponentSum, forgetStrandsHom_pair01_eq_deleteLast,
      deleteLastHom_pureLastHom]
    simp
  have hu_exp := pureLastHom_two_pair_exp w
  have h02 : linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 0 2 (by decide) =
      -freeExp2 0 w := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [two_mul_linkingNumber_eq_exponentSum, hu_exp.1]; ring
  have h12 : linkingNumber ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ 1 2 (by decide) =
      -freeExp2 1 w := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [two_mul_linkingNumber_eq_exponentSum, hu_exp.2]; ring
  exact ⟨h01, h02, h12⟩

private lemma isUnlinked_pureLastHom_two_iff (w : FreeGroup (Fin 2)) :
    IsUnlinked ⟨pureLastHom 2 w, pureLastHom_mem_pureSubgroup w⟩ ↔
      freeExp2 0 w = 0 ∧ freeExp2 1 w = 0 := by
  have hl := pureLastHom_two_linking_eq w
  constructor
  · intro h
    have h02 := h 0 2 (by decide)
    have h12 := h 1 2 (by decide)
    rw [hl.2.1] at h02
    rw [hl.2.2] at h12
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0, h1⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [hl, h0, h1]

private def phiSigma0 : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i ↦
    match i with | 0 => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ | 1 => FreeGroup.of 0

private lemma pureLastGen_three_zero :
    pureLastGen (n := 2) 0 =
      (sigma ⟨0, by decide⟩ * (sigma ⟨1, by decide⟩ * sigma ⟨1, by decide⟩) *
        (sigma ⟨0, by decide⟩)⁻¹)⁻¹ := by
  rw [pureLastGen_def, pureBraidGen_def, sq]
  have hidx1 : (⟨(Fin.last 2 : Fin 3) - 1, by decide⟩ : Fin (3 - 1)) = ⟨1, by decide⟩ := rfl
  have hasc :
      ascSweep (2 + 1) (0 : Fin 2).castSucc
          ((Fin.last 2 : Fin 3) - 1 - (0 : Fin 2).castSucc) =
        sigma ⟨0, by decide⟩ := by
    simp
  rw [hidx1, hasc]

private lemma pureLastGen_three_one :
    pureLastGen (n := 2) 1 = (sigma ⟨1, by decide⟩ * sigma ⟨1, by decide⟩)⁻¹ := by
  rw [pureLastGen_def,
    pureBraidGen_of_succ (n := 3) (i := (1 : Fin 2).castSucc) (j := Fin.last 2)
      (by decide) rfl, sq]
  rfl

private lemma sigma0_conj_pureLastGen0 :
    sigma ⟨0, by decide⟩ * pureLastHom 2 (FreeGroup.of 0) * (sigma ⟨0, by decide⟩)⁻¹ =
      pureLastHom 2 (phiSigma0 (FreeGroup.of 0)) := by
  simp only [phiSigma0, FreeGroup.lift_apply_of, map_mul, map_inv, pureLastHom_of,
    pureLastGen_three_zero, pureLastGen_three_one]
  set s0 : BraidGroup 3 := sigma ⟨0, by decide⟩
  set s1 : BraidGroup 3 := sigma ⟨1, by decide⟩
  have hbraid : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  have h010' : s0 * s1 * s0⁻¹ = s1⁻¹ * s0 * s1 := by
    apply mul_left_cancel (a := s1)
    apply mul_right_cancel (b := s0)
    calc s1 * (s0 * s1 * s0⁻¹) * s0 = s1 * s0 * s1 := by group
      _ = s0 * s1 * s0 := hbraid.symm
      _ = s1 * (s1⁻¹ * s0 * s1) * s0 := by group
  set A02 := s0 * (s1 * s1) * s0⁻¹
  set Z := (s0 * s1 * s0) * (s0 * s1 * s0)
  have hZ_comm : s0 * Z = Z * s0 := by
    calc s0 * ((s0 * s1 * s0) * (s0 * s1 * s0))
        = s0 * ((s1 * s0 * s1) * (s1 * s0 * s1)) := by rw [hbraid]
      _ = (s0 * s1 * s0) * s1 * (s1 * s0 * s1) := by group
      _ = (s1 * s0 * s1) * s1 * (s1 * s0 * s1) := by rw [hbraid]
      _ = (s1 * s0 * s1) * (s1 * (s1 * s0 * s1)) := by group
      _ = (s0 * s1 * s0) * (s1 * (s0 * s1 * s0)) := by rw [← hbraid]
      _ = (s0 * s1 * s0) * (s1 * s0 * s1) * s0 := by group
      _ = ((s0 * s1 * s0) * (s0 * s1 * s0)) * s0 := by rw [← hbraid]
  have hZ_fact : Z = (s0 * s0) * (s1 * s1) * A02 := by
    symm
    calc (s0 * s0) * (s1 * s1) * (s0 * (s1 * s1) * s0⁻¹)
        = (s0 * s0) * s1 * (s1 * s0 * s1) * s1 * s0⁻¹ := by group
      _ = (s0 * s0) * s1 * (s0 * s1 * s0) * s1 * s0⁻¹ := by rw [hbraid]
      _ = s0 * (s0 * s1 * s0) * s1 * (s0 * s1 * s0⁻¹) := by group
      _ = s0 * (s1 * s0 * s1) * s1 * (s1⁻¹ * s0 * s1) := by rw [hbraid, h010']
      _ = (s0 * s1 * s0) * (s1 * s0 * s1) := by group
      _ = (s0 * s1 * s0) * (s0 * s1 * s0) := by rw [← hbraid]
  have hZ_conj : s0 * Z * s0⁻¹ = Z := by
    calc s0 * Z * s0⁻¹ = (s0 * Z) * s0⁻¹ := rfl
      _ = (Z * s0) * s0⁻¹ := by rw [hZ_comm]
      _ = Z := by group
  have hconj_Z : (s0 * s0) * A02 * (s0 * A02 * s0⁻¹) = (s0 * s0) * (s1 * s1) * A02 := by
    calc (s0 * s0) * A02 * (s0 * A02 * s0⁻¹)
        = s0 * ((s0 * s0) * (s1 * s1) * A02) * s0⁻¹ := by dsimp only [A02]; group
      _ = s0 * Z * s0⁻¹ := by rw [← hZ_fact]
      _ = Z := hZ_conj
      _ = (s0 * s0) * (s1 * s1) * A02 := hZ_fact
  have hconj_A02 : s0 * A02 * s0⁻¹ = A02⁻¹ * (s1 * s1) * A02 := by
    apply mul_left_cancel (a := (s0 * s0) * A02)
    calc ((s0 * s0) * A02) * (s0 * A02 * s0⁻¹)
        = (s0 * s0) * (s1 * s1) * A02 := hconj_Z
      _ = ((s0 * s0) * A02) * (A02⁻¹ * (s1 * s1) * A02) := by group
  calc s0 * A02⁻¹ * s0⁻¹
      = (s0 * A02 * s0⁻¹)⁻¹ := by group
    _ = (A02⁻¹ * (s1 * s1) * A02)⁻¹ := by rw [hconj_A02]
    _ = A02⁻¹ * (s1 * s1)⁻¹ * (A02⁻¹)⁻¹ := by group

private lemma sigma0_conj_pureLastGen1 :
    sigma ⟨0, by decide⟩ * pureLastHom 2 (FreeGroup.of 1) * (sigma ⟨0, by decide⟩)⁻¹ =
      pureLastHom 2 (phiSigma0 (FreeGroup.of 1)) := by
  simp only [phiSigma0, FreeGroup.lift_apply_of, pureLastHom_of,
    pureLastGen_three_zero, pureLastGen_three_one]
  group

private lemma sigma1_conj_pureLastGen0 :
    sigma (n := 3) ⟨1, by decide⟩ * pureLastHom 2 (FreeGroup.of 0) *
        (sigma (n := 3) ⟨1, by decide⟩)⁻¹ =
      (castSuccHom 2 (pureBraidGen (n := 2) 0 1 (by decide)))⁻¹ := by
  rw [castSuccHom_pureBraidGen (n := 2) 0 1 (by decide)]
  simp only [pureLastHom_of, pureLastGen_three_zero]
  rw [pureBraidGen_of_succ (n := 3) (i := Fin.castSucc 0) (j := Fin.castSucc 1) (by decide) rfl, sq]
  set s0 : BraidGroup 3 := sigma ⟨0, by decide⟩
  set s1 : BraidGroup 3 := sigma ⟨1, by decide⟩
  have hbraid : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  have hpos : s1 * (s0 * (s1 * s1) * s0⁻¹) * s1⁻¹ = s0 * s0 := by
    calc s1 * (s0 * (s1 * s1) * s0⁻¹) * s1⁻¹
        = (s1 * s0 * s1) * s1 * s0⁻¹ * s1⁻¹ := by group
      _ = (s0 * s1 * s0) * s1 * s0⁻¹ * s1⁻¹ := by rw [hbraid]
      _ = s0 * (s1 * s0 * s1) * s0⁻¹ * s1⁻¹ := by group
      _ = s0 * (s0 * s1 * s0) * s0⁻¹ * s1⁻¹ := by rw [hbraid]
      _ = s0 * s0 := by group
  have hinv : s1 * (s0 * (s1 * s1) * s0⁻¹)⁻¹ * s1⁻¹ = (s0 * s0)⁻¹ := by
    calc s1 * (s0 * (s1 * s1) * s0⁻¹)⁻¹ * s1⁻¹
        = (s1 * (s0 * (s1 * s1) * s0⁻¹) * s1⁻¹)⁻¹ := by group
      _ = (s0 * s0)⁻¹ := by rw [hpos]
  exact hinv

private lemma sigma1_conj_pureLastGen1 :
    sigma ⟨1, by decide⟩ * pureLastHom 2 (FreeGroup.of 1) * (sigma ⟨1, by decide⟩)⁻¹ =
      pureLastHom 2 (FreeGroup.of 1) := by
  simp only [pureLastHom_of, pureLastGen_three_one]
  group

private def psiSigma1 : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i ↦
    match i with | 0 => (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ | 1 => FreeGroup.of 1

private lemma magnusUpperRep_two_psiSigma1_entry (w : FreeGroup (Fin 2)) :
    2 * ((magnusUpperRep 2 w : Matrix (Fin 3) (Fin 3) ℤ) 0 2 +
      (magnusUpperRep 2 (psiSigma1 w) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) =
      freeExp2 0 w * (freeExp2 0 w - 1) ∧
    freeExp2 0 (psiSigma1 w) = -freeExp2 0 w ∧
    freeExp2 1 (psiSigma1 w) = -freeExp2 0 w + freeExp2 1 w := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  induction w using FreeGroup.induction_on with
  | one => simp [psiSigma1, freeExp2_one]
  | of i =>
    fin_cases i
    · rw [fin2Zero]
      have hp0 : (magnusUpperRep 2 (psiSigma1 (FreeGroup.of 0)) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
        simp only [psiSigma1, FreeGroup.lift_apply_of]
        rw [mul_inv_rev, magnusUpperRep_two_mul_entry, magnusUpperRep_two_entry_inv_of,
          magnusUpperRep_two_entry_inv_of]
        simp [freeExp2_inv, freeExp2_of]
      rw [magnusUpperRep_two_entry_of, hp0]
      simp [psiSigma1, freeExp2_inv, freeExp2_mul, freeExp2_of]
    · rw [fin2One]
      have hp1 : (magnusUpperRep 2 (psiSigma1 (FreeGroup.of 1)) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
        simp only [psiSigma1, FreeGroup.lift_apply_of]
        exact magnusUpperRep_two_entry_of 1
      rw [magnusUpperRep_two_entry_of, hp1]
      simp [psiSigma1, freeExp2_of]
  | inv_of i ih =>
    rcases ih with ⟨ihm, ihe0, ihe1⟩
    have hinv_w : (magnusUpperRep 2 (FreeGroup.of i)⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
        -((magnusUpperRep 2 (FreeGroup.of i) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) +
          freeExp2 0 (FreeGroup.of i) * freeExp2 1 (FreeGroup.of i) := by
      have h1 := magnusUpperRep_two_mul_entry (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_ne (by decide),
        freeExp2_inv] at h1
      linarith
    have hinv_p : (magnusUpperRep 2 (psiSigma1 (FreeGroup.of i)⁻¹) :
        Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
        -((magnusUpperRep 2 (psiSigma1 (FreeGroup.of i)) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) +
          freeExp2 0 (psiSigma1 (FreeGroup.of i)) * freeExp2 1 (psiSigma1 (FreeGroup.of i)) := by
      rw [map_inv]
      have h1 := magnusUpperRep_two_mul_entry (psiSigma1 (FreeGroup.of i))
        (psiSigma1 (FreeGroup.of i))⁻¹
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_ne (by decide),
        freeExp2_inv] at h1
      linarith
    rw [hinv_w, hinv_p, ihe0, ihe1, freeExp2_inv, freeExp2_inv,
      map_inv, freeExp2_inv, freeExp2_inv, ihe0, ihe1]
    refine ⟨?_, by ring, by ring⟩
    linarith [show freeExp2 0 (FreeGroup.of i) * freeExp2 0 (FreeGroup.of i) =
      freeExp2 0 (FreeGroup.of i) ^ 2 by ring]
  | mul x y ihx ihy =>
    rcases ihx with ⟨ihxm, ihxe0, ihxe1⟩
    rcases ihy with ⟨ihym, ihye0, ihye1⟩
    rw [magnusUpperRep_two_mul_entry, map_mul, magnusUpperRep_two_mul_entry, ihxe0, ihye1,
      freeExp2_mul, freeExp2_mul, freeExp2_mul, freeExp2_mul, ihxe0, ihxe1, ihye0, ihye1]
    refine ⟨?_, by ring, by ring⟩
    linarith

private lemma sigma0_conj_pureLastHom (w : FreeGroup (Fin 2)) :
    sigma ⟨0, by decide⟩ * pureLastHom 2 w * (sigma ⟨0, by decide⟩)⁻¹ =
      pureLastHom 2 (phiSigma0 w) := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  induction w using FreeGroup.induction_on with
  | one => simp [phiSigma0]
  | of i =>
    fin_cases i
    · rw [fin2Zero]; exact sigma0_conj_pureLastGen0
    · rw [fin2One]; exact sigma0_conj_pureLastGen1
  | inv_of i ih =>
    calc sigma ⟨0, by decide⟩ * pureLastHom 2 (FreeGroup.of i)⁻¹ * (sigma ⟨0, by decide⟩)⁻¹
        = (sigma ⟨0, by decide⟩ * pureLastHom 2 (FreeGroup.of i) * (sigma ⟨0, by decide⟩)⁻¹)⁻¹ := by
          rw [map_inv]; group
      _ = (pureLastHom 2 (phiSigma0 (FreeGroup.of i)))⁻¹ := by rw [ih]
      _ = pureLastHom 2 (phiSigma0 (FreeGroup.of i))⁻¹ := (map_inv (pureLastHom 2) _).symm
      _ = pureLastHom 2 (phiSigma0 (FreeGroup.of i)⁻¹) := by rw [map_inv phiSigma0]
  | mul x y ihx ihy =>
    calc sigma ⟨0, by decide⟩ * pureLastHom 2 (x * y) * (sigma ⟨0, by decide⟩)⁻¹
        = (sigma ⟨0, by decide⟩ * pureLastHom 2 x * (sigma ⟨0, by decide⟩)⁻¹) *
            (sigma ⟨0, by decide⟩ * pureLastHom 2 y * (sigma ⟨0, by decide⟩)⁻¹) := by
          rw [map_mul]; group
      _ = pureLastHom 2 (phiSigma0 x) * pureLastHom 2 (phiSigma0 y) := by rw [ihx, ihy]
      _ = pureLastHom 2 (phiSigma0 x * phiSigma0 y) := (map_mul (pureLastHom 2) _ _).symm
      _ = pureLastHom 2 (phiSigma0 (x * y)) := by rw [map_mul phiSigma0]

private lemma magnusUpperRep_two_phiSigma0_entry (w : FreeGroup (Fin 2)) :
    2 * ((magnusUpperRep 2 w : Matrix (Fin 3) (Fin 3) ℤ) 0 2 +
      (magnusUpperRep 2 (phiSigma0 w) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) =
      2 * freeExp2 0 w * (freeExp2 1 w + 1) ∧
    freeExp2 0 (phiSigma0 w) = freeExp2 1 w ∧
    freeExp2 1 (phiSigma0 w) = freeExp2 0 w := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  induction w using FreeGroup.induction_on with
  | one => simp [phiSigma0, freeExp2_one]
  | of i =>
    fin_cases i
    · rw [fin2Zero]
      have hp0 : (magnusUpperRep 2 (phiSigma0 (FreeGroup.of 0)) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 1 := by
        simp only [phiSigma0, FreeGroup.lift_apply_of]
        rw [magnusUpperRep_two_mul_entry, magnusUpperRep_two_mul_entry,
          magnusUpperRep_two_entry_of, magnusUpperRep_two_entry_of,
          magnusUpperRep_two_entry_inv_of]
        simp only [freeExp2_inv, freeExp2_mul, freeExp2_of]
        decide
      rw [magnusUpperRep_two_entry_of, hp0]
      simp only [phiSigma0, FreeGroup.lift_apply_of, freeExp2_inv, freeExp2_mul, freeExp2_of]
      decide
    · rw [fin2One]
      have hp1 : (magnusUpperRep 2 (phiSigma0 (FreeGroup.of 1)) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 := by
        simp only [phiSigma0, FreeGroup.lift_apply_of]
        exact magnusUpperRep_two_entry_of 0
      rw [magnusUpperRep_two_entry_of, hp1]
      simp only [phiSigma0, FreeGroup.lift_apply_of, freeExp2_of]
      decide
  | inv_of i ih =>
    rcases ih with ⟨ihm, ihe0, ihe1⟩
    have hinv_w : (magnusUpperRep 2 (FreeGroup.of i)⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
        -((magnusUpperRep 2 (FreeGroup.of i) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) +
          freeExp2 0 (FreeGroup.of i) * freeExp2 1 (FreeGroup.of i) := by
      have h1 := magnusUpperRep_two_mul_entry (FreeGroup.of i) (FreeGroup.of i)⁻¹
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_ne (by decide),
        freeExp2_inv] at h1
      linarith
    have hinv_p : (magnusUpperRep 2 (phiSigma0 (FreeGroup.of i)⁻¹) :
        Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
        -((magnusUpperRep 2 (phiSigma0 (FreeGroup.of i)) : Matrix (Fin 3) (Fin 3) ℤ) 0 2) +
          freeExp2 0 (phiSigma0 (FreeGroup.of i)) * freeExp2 1 (phiSigma0 (FreeGroup.of i)) := by
      rw [map_inv]
      have h1 := magnusUpperRep_two_mul_entry (phiSigma0 (FreeGroup.of i))
        (phiSigma0 (FreeGroup.of i))⁻¹
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_ne (by decide),
        freeExp2_inv] at h1
      linarith
    rw [hinv_w, hinv_p, ihe0, ihe1, freeExp2_inv, freeExp2_inv,
      map_inv, freeExp2_inv, freeExp2_inv, ihe0, ihe1]
    refine ⟨?_, by ring, by ring⟩
    ring_nf at ihm ⊢
    linarith
  | mul x y ihx ihy =>
    rcases ihx with ⟨ihxm, ihxe0, ihxe1⟩
    rcases ihy with ⟨ihym, ihye0, ihye1⟩
    rw [magnusUpperRep_two_mul_entry, map_mul, magnusUpperRep_two_mul_entry, ihxe0, ihye1,
      freeExp2_mul, freeExp2_mul, freeExp2_mul, freeExp2_mul, ihxe0, ihxe1, ihye0, ihye1]
    refine ⟨?_, by ring, by ring⟩
    ring_nf at ihxm ihym ⊢
    linarith

private noncomputable def phi1Hom :
    FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⋊[pureArtinRep 2] pureSubgroup 2 :=
  FreeGroup.lift fun i ↦
    match i with
    | 0 => ⟨1, ⟨pureBraidGen (n := 2) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩⁻¹⟩
    | 1 => ⟨FreeGroup.of 1, 1⟩

private lemma sigma1_conj_eq_phi1Hom (w : FreeGroup (Fin 2)) :
    sigma ⟨1, by decide⟩ * pureLastHom 2 w * (sigma ⟨1, by decide⟩)⁻¹ =
      (pureBraidCombingEquiv 2 (phi1Hom w) : BraidGroup 3) := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  induction w using FreeGroup.induction_on with
  | one => simp [phi1Hom]
  | of i =>
    fin_cases i
    · rw [fin2Zero]
      simp only [phi1Hom, FreeGroup.lift_apply_of, coe_pureBraidCombingEquiv_apply,
        map_one, Subgroup.coe_inv, one_mul]
      rw [map_inv (castSuccHom 2)]
      exact sigma1_conj_pureLastGen0
    · rw [fin2One]
      simp only [phi1Hom, FreeGroup.lift_apply_of, coe_pureBraidCombingEquiv_apply,
        Subgroup.coe_one, map_one, mul_one]
      exact sigma1_conj_pureLastGen1
  | inv_of i ih =>
    calc sigma ⟨1, by decide⟩ * pureLastHom 2 (FreeGroup.of i)⁻¹ * (sigma ⟨1, by decide⟩)⁻¹
        = (sigma ⟨1, by decide⟩ * pureLastHom 2 (FreeGroup.of i) * (sigma ⟨1, by decide⟩)⁻¹)⁻¹ := by
          rw [map_inv]; group
      _ = ((pureBraidCombingEquiv 2 (phi1Hom (FreeGroup.of i)) : BraidGroup 3))⁻¹ := by rw [ih]
      _ = (pureBraidCombingEquiv 2 (phi1Hom (FreeGroup.of i)⁻¹) : BraidGroup 3) := by
          rw [map_inv, map_inv, Subgroup.coe_inv]
  | mul x y ihx ihy =>
    calc sigma ⟨1, by decide⟩ * pureLastHom 2 (x * y) * (sigma ⟨1, by decide⟩)⁻¹
        = (sigma ⟨1, by decide⟩ * pureLastHom 2 x * (sigma ⟨1, by decide⟩)⁻¹) *
            (sigma ⟨1, by decide⟩ * pureLastHom 2 y * (sigma ⟨1, by decide⟩)⁻¹) := by
          rw [map_mul]; group
      _ = (pureBraidCombingEquiv 2 (phi1Hom x) : BraidGroup 3) *
            (pureBraidCombingEquiv 2 (phi1Hom y) : BraidGroup 3) := by rw [ihx, ihy]
      _ = (pureBraidCombingEquiv 2 (phi1Hom (x * y)) : BraidGroup 3) := by
          rw [map_mul, map_mul, Subgroup.coe_mul]

private lemma phi1Hom_eq (w : FreeGroup (Fin 2)) :
    phi1Hom w =
      ⟨psiSigma1 w * (FreeGroup.of 0 * FreeGroup.of 1) ^ freeExp2 0 w,
        ⟨pureBraidGen (n := 2) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩ ^
          (-freeExp2 0 w)⟩ := by
  let A : pureSubgroup 2 :=
    ⟨pureBraidGen (n := 2) 0 1 (by decide), pureBraidGen_mem_pureSubgroup _ _ _⟩
  let c : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1
  have hA : (A : BraidGroup 2) = sigma ⟨0, by decide⟩ ^ 2 :=
    pureBraidGen_of_succ (by decide) rfl
  have hact_c : pureArtinRep 2 A = MulAut.conj c := by
    apply MulEquiv.toMonoidHom_injective
    ext i
    have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have h1 : artinRep 2 (sigma ⟨0, by decide⟩) (FreeGroup.of 1) = FreeGroup.of 0 := by
      have hr : (1 : Fin 2) = strandSucc (n := 2) ⟨0, by decide⟩ :=
        Fin.ext (by simp [val_strandSucc])
      rw [hr, artinRep_sigma_strandSucc]
      exact congrArg FreeGroup.of (Fin.ext (by simp [val_strand]))
    have h0 : artinRep 2 (sigma ⟨0, by decide⟩) (FreeGroup.of 0) =
        FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by
      have hl : (0 : Fin 2) = strand (n := 2) ⟨0, by decide⟩ :=
        Fin.ext (by simp [val_strand])
      rw [hl, artinRep_sigma_strand]
      have hs0 : FreeGroup.of (strand (n := 2) ⟨0, by decide⟩) = FreeGroup.of 0 :=
        congrArg FreeGroup.of hl.symm
      have hs1 : FreeGroup.of (strandSucc (n := 2) ⟨0, by decide⟩) = FreeGroup.of 1 :=
        congrArg FreeGroup.of (Fin.ext (by simp [val_strandSucc]))
      rw [hs0, hs1]
    fin_cases i
    · rw [fin2Zero]
      simp only [MulEquiv.coe_toMonoidHom, pureArtinRep_apply, hA, sq, map_mul,
        MulAut.mul_apply, MulAut.conj_apply]
      dsimp only [c]
      rw [h0, map_mul, map_mul, map_inv, h0, h1]
      group
    · rw [fin2One]
      simp only [MulEquiv.coe_toMonoidHom, pureArtinRep_apply, hA, sq, map_mul,
        MulAut.mul_apply, MulAut.conj_apply]
      dsimp only [c]
      rw [h1, h0]
      group
  have hact_zpow : ∀ (k : ℤ) (u : FreeGroup (Fin 2)),
      pureArtinRep 2 (A ^ k) u = c ^ k * u * (c ^ k)⁻¹ := by
    intro k u
    rw [map_zpow, hact_c, ← map_zpow, MulAut.conj_apply]
  induction w using FreeGroup.induction_on with
  | one =>
    ext <;> simp [phi1Hom, psiSigma1, freeExp2_one]
  | of i =>
    fin_cases i
    · ext
      · simp [phi1Hom, psiSigma1, freeExp2_of]
      · simp [phi1Hom, freeExp2_of]
    · ext
      · simp [phi1Hom, psiSigma1, freeExp2_of]
      · simp [phi1Hom, freeExp2_of]
  | inv_of i ih =>
    have hmul_inv : phi1Hom (FreeGroup.of i) * phi1Hom (FreeGroup.of i)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h1 : phi1Hom (FreeGroup.of i)⁻¹ = (phi1Hom (FreeGroup.of i))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul_inv
    rw [h1, ih]
    ext
    · simp only [SemidirectProduct.inv_left, map_inv, freeExp2_inv, mul_inv_rev]
      rw [← map_inv, ← zpow_neg, neg_neg, hact_zpow]
      dsimp only [c]
      group
    · simp only [SemidirectProduct.inv_right, freeExp2_inv, neg_neg, zpow_neg, inv_inv]
  | mul x y ihx ihy =>
    rw [map_mul, ihx, ihy]
    ext
    · simp only [SemidirectProduct.mul_left, map_mul, freeExp2_mul, zpow_add]
      rw [hact_zpow, hact_zpow]
      dsimp only [c]
      group
    · simp only [SemidirectProduct.mul_right, freeExp2_mul, neg_add_rev, ← zpow_add]
      have hexp : -freeExp2 0 x + -freeExp2 0 y = -freeExp2 0 y + -freeExp2 0 x := by ring
      rw [hexp]

private lemma sigma1_conj_pureLastHom_of_exp_zero {w : FreeGroup (Fin 2)}
    (hw0 : freeExp2 0 w = 0) :
    sigma ⟨1, by decide⟩ * pureLastHom 2 w * (sigma ⟨1, by decide⟩)⁻¹ =
      pureLastHom 2 (psiSigma1 w) := by
  rw [sigma1_conj_eq_phi1Hom, phi1Hom_eq, hw0, zpow_zero, mul_one, neg_zero, zpow_zero,
    coe_pureBraidCombingEquiv_apply, Subgroup.coe_one, map_one, mul_one]

/-- On unlinked 3-strand pure braids, the third-order Milnor invariant `milnorThree` is additive
under pure-braid multiplication. -/
theorem milnorThree_mul_of_isUnlinked {p q : pureSubgroup 3} (hp : IsUnlinked p)
    (hq : IsUnlinked q) :
    milnorThree (p * q) 0 1 2 (by decide) (by decide) =
      milnorThree p 0 1 2 (by decide) (by decide) +
        milnorThree q 0 1 2 (by decide) (by decide) := by
  obtain ⟨hrp, hep0, _⟩ := unlinked_three_combing_props p hp
  obtain ⟨hrq, _, heq1⟩ := unlinked_three_combing_props q hq
  have hcomb_p := pureBraidCombingEquiv_symm_left_mul_right p
  have hcomb_q := pureBraidCombingEquiv_symm_left_mul_right q
  rw [hrp, Subgroup.coe_one, map_one, mul_one] at hcomb_p
  rw [hrq, Subgroup.coe_one, map_one, mul_one] at hcomb_q
  set u := ((pureBraidCombingEquiv 2).symm p).left
  set v := ((pureBraidCombingEquiv 2).symm q).left
  have hp_eq : p = ⟨pureLastHom 2 u, pureLastHom_mem_pureSubgroup u⟩ := Subtype.ext hcomb_p.symm
  have hq_eq : q = ⟨pureLastHom 2 v, pureLastHom_mem_pureSubgroup v⟩ := Subtype.ext hcomb_q.symm
  have hpq_eq : p * q = ⟨pureLastHom 2 (u * v), pureLastHom_mem_pureSubgroup (u * v)⟩ := by
    rw [hp_eq, hq_eq]
    exact Subtype.ext (map_mul _ _ _).symm
  rw [hpq_eq, hp_eq, hq_eq, milnorThree_three_eq_milnorTop, milnorThree_three_eq_milnorTop,
    milnorThree_three_eq_milnorTop, milnorTopInvariant, milnorTopInvariant, milnorTopInvariant,
    pureBraidCombingEquiv_symm_pureLastHom, pureBraidCombingEquiv_symm_pureLastHom,
    pureBraidCombingEquiv_symm_pureLastHom]
  change (magnusUpperRep 2 (u * v) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 =
    (magnusUpperRep 2 u : Matrix (Fin 3) (Fin 3) ℤ) 0 2 +
      (magnusUpperRep 2 v : Matrix (Fin 3) (Fin 3) ℤ) 0 2
  rw [magnusUpperRep_two_mul_entry, hep0, heq1]
  ring

/-- Conjugating an unlinked 3-strand pure braid by any braid in `BraidGroup 3` preserves
`IsUnlinked` and multiplies `milnorThree` by `Equiv.Perm.sign (permHom 3 b)`. -/
theorem isUnlinked_and_milnorThree_conj_of_isUnlinked (b : BraidGroup 3) {p : pureSubgroup 3}
    (hp : IsUnlinked p) :
    IsUnlinked (pureConjAut b p) ∧
      milnorThree (pureConjAut b p) 0 1 2 (by decide) (by decide) =
        (Equiv.Perm.sign (permHom 3 b) : ℤ) *
          milnorThree p 0 1 2 (by decide) (by decide) := by
  have fin2Zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have fin2One : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hstep : ∀ (r : Fin (3 - 1)) {q : pureSubgroup 3}, IsUnlinked q →
      IsUnlinked (pureConjAut (sigma r) q) ∧
        milnorThree (pureConjAut (sigma r) q) 0 1 2 (by decide) (by decide) =
          -milnorThree q 0 1 2 (by decide) (by decide) := by
    intro r q hq
    obtain ⟨hrq, heq0, heq1⟩ := unlinked_three_combing_props q hq
    have hcomb_q := pureBraidCombingEquiv_symm_left_mul_right q
    rw [hrq, Subgroup.coe_one, map_one, mul_one] at hcomb_q
    set u := ((pureBraidCombingEquiv 2).symm q).left
    have hq_eq : q = ⟨pureLastHom 2 u, pureLastHom_mem_pureSubgroup u⟩ := Subtype.ext hcomb_q.symm
    fin_cases r
    · have hconj : pureConjAut (sigma ⟨0, by decide⟩) q =
          ⟨pureLastHom 2 (phiSigma0 u), pureLastHom_mem_pureSubgroup (phiSigma0 u)⟩ := by
        ext
        simp only [coe_pureConjAut_apply]
        exact (congrArg (fun x ↦ sigma ⟨0, by decide⟩ * x * (sigma ⟨0, by decide⟩)⁻¹)
          hcomb_q).symm.trans (sigma0_conj_pureLastHom u)
      have hm := magnusUpperRep_two_phiSigma0_entry u
      rw [heq0, heq1] at hm
      refine ⟨?_, ?_⟩
      · rw [hconj, isUnlinked_pureLastHom_two_iff]
        exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
      · rw [hconj, hq_eq, milnorThree_three_eq_milnorTop, milnorThree_three_eq_milnorTop,
          milnorTopInvariant, milnorTopInvariant, pureBraidCombingEquiv_symm_pureLastHom,
          pureBraidCombingEquiv_symm_pureLastHom]
        have hm1 : 2 * ((magnusUpperRep 2 u : Matrix (Fin 3) (Fin 3) ℤ) 0 (Fin.last 2) +
            (magnusUpperRep 2 (phiSigma0 u) : Matrix (Fin 3) (Fin 3) ℤ) 0 (Fin.last 2)) = 0 := by
          simpa using hm.1
        linarith
    · have hconj : pureConjAut (sigma ⟨1, by decide⟩) q =
          ⟨pureLastHom 2 (psiSigma1 u), pureLastHom_mem_pureSubgroup (psiSigma1 u)⟩ := by
        ext
        simp only [coe_pureConjAut_apply]
        exact (congrArg (fun x ↦ sigma ⟨1, by decide⟩ * x * (sigma ⟨1, by decide⟩)⁻¹)
          hcomb_q).symm.trans (sigma1_conj_pureLastHom_of_exp_zero heq0)
      have hm := magnusUpperRep_two_psiSigma1_entry u
      rw [heq0, heq1] at hm
      refine ⟨?_, ?_⟩
      · rw [hconj, isUnlinked_pureLastHom_two_iff]
        exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
      · rw [hconj, hq_eq, milnorThree_three_eq_milnorTop, milnorThree_three_eq_milnorTop,
          milnorTopInvariant, milnorTopInvariant, pureBraidCombingEquiv_symm_pureLastHom,
          pureBraidCombingEquiv_symm_pureLastHom]
        have hm1 : 2 * ((magnusUpperRep 2 u : Matrix (Fin 3) (Fin 3) ℤ) 0 (Fin.last 2) +
            (magnusUpperRep 2 (psiSigma1 u) : Matrix (Fin 3) (Fin 3) ℤ) 0 (Fin.last 2)) = 0 := by
          simpa using hm.1
        linarith
  have hstep_inv : ∀ (r : Fin (3 - 1)) {q : pureSubgroup 3}, IsUnlinked q →
      IsUnlinked (pureConjAut (sigma r)⁻¹ q) ∧
        milnorThree (pureConjAut (sigma r)⁻¹ q) 0 1 2 (by decide) (by decide) =
          -milnorThree q 0 1 2 (by decide) (by decide) := by
    intro r q hq
    obtain ⟨hrq, heq0, heq1⟩ := unlinked_three_combing_props q hq
    have hcomb_q := pureBraidCombingEquiv_symm_left_mul_right q
    rw [hrq, Subgroup.coe_one, map_one, mul_one] at hcomb_q
    set u := ((pureBraidCombingEquiv 2).symm q).left
    fin_cases r
    · let phi0Inv : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
        FreeGroup.lift fun i ↦
          match i with
          | 0 => FreeGroup.of 1
          | 1 => (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1
      have hleft0 : phiSigma0 (phi0Inv u) = u := by
        induction u using FreeGroup.induction_on with
        | one => simp [phi0Inv, phiSigma0]
        | of i =>
          fin_cases i
          · rw [fin2Zero]; simp [phi0Inv, phiSigma0]
          · rw [fin2One]
            simp only [phi0Inv, phiSigma0, FreeGroup.lift_apply_of, map_mul, map_inv]
            group
        | inv_of _ ih => rw [map_inv, map_inv, ih]
        | mul _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
      have hconj_inv : pureConjAut (sigma ⟨0, by decide⟩)⁻¹ q =
          ⟨pureLastHom 2 (phi0Inv u), pureLastHom_mem_pureSubgroup (phi0Inv u)⟩ := by
        ext
        simp only [coe_pureConjAut_apply]
        have h0 := sigma0_conj_pureLastHom (phi0Inv u)
        rw [hleft0, hcomb_q] at h0
        calc (sigma ⟨0, by decide⟩)⁻¹ * q.val * (sigma ⟨0, by decide⟩)⁻¹⁻¹
            = (sigma ⟨0, by decide⟩)⁻¹ *
                (sigma ⟨0, by decide⟩ * pureLastHom 2 (phi0Inv u) * (sigma ⟨0, by decide⟩)⁻¹) *
                sigma ⟨0, by decide⟩ := by rw [h0]; simp
          _ = pureLastHom 2 (phi0Inv u) := by group
      have hunl_inv : IsUnlinked (pureConjAut (sigma ⟨0, by decide⟩)⁻¹ q) := by
        rw [hconj_inv, isUnlinked_pureLastHom_two_iff]
        have he0 : freeExp2 0 (phi0Inv u) = freeExp2 1 u := by
          induction u using FreeGroup.induction_on with
          | one => simp [phi0Inv, freeExp2_one]
          | of i =>
            fin_cases i
            · rw [fin2Zero]; simp [phi0Inv, freeExp2_of]
            · rw [fin2One]; simp [phi0Inv, freeExp2_mul, freeExp2_inv, freeExp2_of]
          | inv_of _ ih => rw [map_inv, freeExp2_inv, freeExp2_inv, ih]
          | mul _ _ ih1 ih2 => rw [map_mul, freeExp2_mul, freeExp2_mul, ih1, ih2]
        have he1 : freeExp2 1 (phi0Inv u) = freeExp2 0 u := by
          induction u using FreeGroup.induction_on with
          | one => simp [phi0Inv, freeExp2_one]
          | of i =>
            fin_cases i
            · rw [fin2Zero]; simp [phi0Inv, freeExp2_of]
            · rw [fin2One]
              dsimp only [phi0Inv]
              rw [FreeGroup.lift_apply_of]
              simp only [freeExp2_mul, freeExp2_inv, freeExp2_of]
              decide
          | inv_of _ ih =>
            rw [map_inv, freeExp2_inv, freeExp2_inv, ih]
          | mul _ _ ih1 ih2 =>
            rw [map_mul, freeExp2_mul, freeExp2_mul, ih1, ih2]
        exact ⟨by linarith, by linarith⟩
      have hback := (hstep ⟨0, by decide⟩ hunl_inv).2
      have hcancel :
          pureConjAut (sigma ⟨0, by decide⟩) (pureConjAut (sigma ⟨0, by decide⟩)⁻¹ q) = q := by
        ext; simp [mul_assoc]
      rw [hcancel] at hback
      exact ⟨hunl_inv, by linarith⟩
    · let psi1Inv : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
        FreeGroup.lift fun i ↦
          match i with | 0 => (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ | 1 => FreeGroup.of 1
      have hleft1 : psiSigma1 (psi1Inv u) = u := by
        induction u using FreeGroup.induction_on with
        | one => simp [psi1Inv, psiSigma1]
        | of i =>
          fin_cases i
          · rw [fin2Zero]
            simp only [psi1Inv, psiSigma1, FreeGroup.lift_apply_of, map_mul, map_inv]
            group
          · rw [fin2One]; simp [psi1Inv, psiSigma1]
        | inv_of _ ih => rw [map_inv, map_inv, ih]
        | mul _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
      have he_psi1_0 : freeExp2 0 (psi1Inv u) = -freeExp2 0 u := by
        induction u using FreeGroup.induction_on with
        | one => simp [psi1Inv, freeExp2_one]
        | of i =>
          fin_cases i
          · rw [fin2Zero]; simp [psi1Inv, freeExp2_mul, freeExp2_inv, freeExp2_of]
          · rw [fin2One]; simp [psi1Inv, freeExp2_of]
        | inv_of _ ih =>
          rw [map_inv, freeExp2_inv, freeExp2_inv, ih]
        | mul _ _ ih1 ih2 =>
          rw [map_mul, freeExp2_mul, freeExp2_mul, ih1, ih2]
          ring
      have he_psi1_1 : freeExp2 1 (psi1Inv u) = -freeExp2 0 u + freeExp2 1 u := by
        induction u using FreeGroup.induction_on with
        | one => simp [psi1Inv, freeExp2_one]
        | of i =>
          fin_cases i
          · rw [fin2Zero]; simp [psi1Inv, freeExp2_mul, freeExp2_inv, freeExp2_of]
          · rw [fin2One]; simp [psi1Inv, freeExp2_of]
        | inv_of _ ih =>
          rw [map_inv, freeExp2_inv, freeExp2_inv, freeExp2_inv, ih]
          ring
        | mul _ _ ih1 ih2 =>
          rw [map_mul, freeExp2_mul, freeExp2_mul, freeExp2_mul, ih1, ih2]
          ring
      have hconj_inv : pureConjAut (sigma ⟨1, by decide⟩)⁻¹ q =
          ⟨pureLastHom 2 (psi1Inv u), pureLastHom_mem_pureSubgroup (psi1Inv u)⟩ := by
        ext
        simp only [coe_pureConjAut_apply]
        have h1 := sigma1_conj_pureLastHom_of_exp_zero
          (by linarith : freeExp2 0 (psi1Inv u) = 0)
        rw [hleft1, hcomb_q] at h1
        calc (sigma ⟨1, by decide⟩)⁻¹ * q.val * (sigma ⟨1, by decide⟩)⁻¹⁻¹
            = (sigma ⟨1, by decide⟩)⁻¹ *
                (sigma ⟨1, by decide⟩ * pureLastHom 2 (psi1Inv u) * (sigma ⟨1, by decide⟩)⁻¹) *
                sigma ⟨1, by decide⟩ := by rw [h1]; simp
          _ = pureLastHom 2 (psi1Inv u) := by group
      have hunl_inv : IsUnlinked (pureConjAut (sigma ⟨1, by decide⟩)⁻¹ q) := by
        rw [hconj_inv, isUnlinked_pureLastHom_two_iff]
        exact ⟨by linarith, by linarith⟩
      have hback := (hstep ⟨1, by decide⟩ hunl_inv).2
      have hcancel :
          pureConjAut (sigma ⟨1, by decide⟩) (pureConjAut (sigma ⟨1, by decide⟩)⁻¹ q) = q := by
        ext; simp [mul_assoc]
      rw [hcancel] at hback
      exact ⟨hunl_inv, by linarith⟩
  suffices hall : ∀ (g : BraidGroup 3) {q : pureSubgroup 3}, IsUnlinked q →
      (IsUnlinked (pureConjAut g q) ∧
        milnorThree (pureConjAut g q) 0 1 2 (by decide) (by decide) =
          (Equiv.Perm.sign (permHom 3 g) : ℤ) *
            milnorThree q 0 1 2 (by decide) (by decide)) ∧
      (IsUnlinked (pureConjAut g⁻¹ q) ∧
        milnorThree (pureConjAut g⁻¹ q) 0 1 2 (by decide) (by decide) =
          (Equiv.Perm.sign (permHom 3 g⁻¹) : ℤ) *
            milnorThree q 0 1 2 (by decide) (by decide)) from (hall b hp).1
  intro g
  induction g using sigma_induction_on with
  | sigma r =>
    intro q hq
    obtain ⟨hunl, hmil⟩ := hstep r hq
    obtain ⟨hunl_i, hmil_i⟩ := hstep_inv r hq
    have hsign : (Equiv.Perm.sign (permHom 3 (sigma r)) : ℤ) = -1 := by
      rw [permHom_sigma, transposition_eq_swap, Equiv.Perm.sign_swap (strand_ne_strandSucc r)]
      simp
    have hsign_i : (Equiv.Perm.sign (permHom 3 (sigma r)⁻¹) : ℤ) = -1 := by
      rw [map_inv, Equiv.Perm.sign_inv, permHom_sigma, transposition_eq_swap,
        Equiv.Perm.sign_swap (strand_ne_strandSucc r)]
      simp
    exact ⟨⟨hunl, by rw [hmil, hsign]; ring⟩, ⟨hunl_i, by rw [hmil_i, hsign_i]; ring⟩⟩
  | one =>
    intro q hq
    have h1 : pureConjAut (1 : BraidGroup 3) q = q := by ext; simp
    simp [h1, hq]
  | mul b₁ b₂ ih1 ih2 =>
    intro q hq
    obtain ⟨⟨hunl2, hmil2⟩, _⟩ := ih2 hq
    obtain ⟨⟨hunl1, hmil1⟩, _⟩ := ih1 hunl2
    obtain ⟨_, ⟨hunl1i, hmil1i⟩⟩ := ih1 hq
    obtain ⟨_, ⟨hunl2i, hmil2i⟩⟩ := ih2 hunl1i
    have hmul : pureConjAut (b₁ * b₂) q = pureConjAut b₁ (pureConjAut b₂ q) := by
      ext; simp [mul_assoc]
    have hmuli : pureConjAut (b₁ * b₂)⁻¹ q = pureConjAut b₂⁻¹ (pureConjAut b₁⁻¹ q) := by
      ext; simp [mul_inv_rev, mul_assoc]
    rw [hmul, hmuli]
    refine ⟨⟨hunl1, ?_⟩, ⟨hunl2i, ?_⟩⟩
    · rw [map_mul, Equiv.Perm.sign_mul, Units.val_mul, hmil1, hmil2, mul_assoc]
    · rw [hmil2i, hmil1i, mul_inv_rev, map_mul, Equiv.Perm.sign_mul, Units.val_mul, mul_assoc]
  | inv g ih =>
    intro q hq
    have hinv_eq : pureConjAut g⁻¹⁻¹ q = pureConjAut g q := by ext; simp
    exact ⟨(ih hq).2, by simpa only [hinv_eq, inv_inv] using (ih hq).1⟩

/-- On unlinked 3-strand pure braids, the third-order Milnor invariant `milnorThree` transforms
under conjugation by any braid `b : BraidGroup 3` by the sign of the strand permutation
`Equiv.Perm.sign (permHom 3 b)`. -/
theorem milnorThree_conj_of_isUnlinked (b : BraidGroup 3) {p : pureSubgroup 3}
    (hp : IsUnlinked p) :
    milnorThree (pureConjAut b p) 0 1 2 (by decide) (by decide) =
      (Equiv.Perm.sign (permHom 3 b) : ℤ) *
        milnorThree p 0 1 2 (by decide) (by decide) :=
  (isUnlinked_and_milnorThree_conj_of_isUnlinked b hp).2

/-- Conjugation by any braid preserves the vanishing of `milnorThree` on unlinked 3-strand pure
braids. -/
theorem milnorThree_conj_eq_zero_iff_of_isUnlinked (b : BraidGroup 3) {p : pureSubgroup 3}
    (hp : IsUnlinked p) :
    milnorThree (pureConjAut b p) 0 1 2 (by decide) (by decide) = 0 ↔
      milnorThree p 0 1 2 (by decide) (by decide) = 0 := by
  rw [milnorThree_conj_of_isUnlinked b hp]
  have hsign : (Equiv.Perm.sign (permHom 3 b) : ℤ) ≠ 0 := Units.ne_zero _
  simp [hsign]

/-- The classical 3-strand Borromean rings pure braid `(σ_0 σ_1⁻¹)^3 ∈ pureSubgroup 3`. -/
@[expose] def borromeanBraid : pureSubgroup 3 :=
  ⟨(sigma ⟨0, by decide⟩ * (sigma ⟨1, by decide⟩)⁻¹) ^ 3, by
    rw [mem_pureSubgroup, map_pow, map_mul, map_inv, permHom_sigma, permHom_sigma,
      transposition_eq_swap, transposition_eq_swap]
    ext x
    fin_cases x <;>
      simp [Equiv.swap_apply_def, Fin.ext_iff, val_strand, val_strandSucc, pow_three]⟩

private lemma borromeanBraid_eq_pureLastHom :
    borromeanBraid =
      ⟨pureLastHom 2
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1),
        pureLastHom_mem_pureSubgroup _⟩ := by
  ext
  simp only [borromeanBraid, map_mul, map_inv, pureLastHom_of,
    pureLastGen_three_zero, pureLastGen_three_one]
  set s0 : BraidGroup 3 := sigma ⟨0, by decide⟩
  set s1 : BraidGroup 3 := sigma ⟨1, by decide⟩
  have hbraid : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
  have h010 : s0⁻¹ * s1 * s0 = s1 * s0 * s1⁻¹ := by
    apply mul_left_cancel (a := s0)
    apply mul_right_cancel (b := s1)
    calc s0 * (s0⁻¹ * s1 * s0) * s1 = s1 * s0 * s1 := by group
      _ = s0 * s1 * s0 := hbraid.symm
      _ = s0 * (s1 * s0 * s1⁻¹) * s1 := by group
  have h0110 : s0⁻¹ * (s1 * s1) * s0 = s1 * (s0 * s0) * s1⁻¹ := by
    calc s0⁻¹ * (s1 * s1) * s0 = (s0⁻¹ * s1 * s0) * (s0⁻¹ * s1 * s0) := by group
      _ = (s1 * s0 * s1⁻¹) * (s1 * s0 * s1⁻¹) := by rw [h010]
      _ = s1 * (s0 * s0) * s1⁻¹ := by group
  have h010' : s0 * s1 * s0⁻¹ = s1⁻¹ * s0 * s1 := by
    apply mul_left_cancel (a := s1)
    apply mul_right_cancel (b := s0)
    calc s1 * (s0 * s1 * s0⁻¹) * s0 = s1 * s0 * s1 := by group
      _ = s0 * s1 * s0 := hbraid.symm
      _ = s1 * (s1⁻¹ * s0 * s1) * s0 := by group
  have hconj02 : s0 * (s1 * s1) * s0⁻¹ = s1⁻¹ * (s0 * s0) * s1 := by
    calc s0 * (s1 * s1) * s0⁻¹ = (s0 * s1 * s0⁻¹) * (s0 * s1 * s0⁻¹) := by group
      _ = (s1⁻¹ * s0 * s1) * (s1⁻¹ * s0 * s1) := by rw [h010']
      _ = s1⁻¹ * (s0 * s0) * s1 := by group
  symm
  calc (s0 * (s1 * s1) * s0⁻¹)⁻¹ * ((s1 * s1)⁻¹)⁻¹ *
          ((s0 * (s1 * s1) * s0⁻¹)⁻¹)⁻¹ * (s1 * s1)⁻¹
      = s0 * s1 ^ (-2 : ℤ) * s0 ^ (-1 : ℤ) * s1 ^ (2 : ℤ) *
          (s0 * s1 ^ 2 * s0⁻¹) * s1 ^ (-2 : ℤ) := by group
    _ = s0 * s1 ^ (-2 : ℤ) * s0 ^ (-1 : ℤ) * s1 ^ (2 : ℤ) *
          (s1⁻¹ * (s0 * s0) * s1) * s1 ^ (-2 : ℤ) := by rw [sq s1, hconj02]
    _ = s0 * s1⁻¹ * s1⁻¹ * (s0⁻¹ * s1 * s0) * s0 * s1⁻¹ := by group
    _ = s0 * s1⁻¹ * s1⁻¹ * (s1 * s0 * s1⁻¹) * s0 * s1⁻¹ := by rw [h010]
    _ = (s0 * s1⁻¹) ^ 3 := by
        rw [pow_three]
        group

/-- The Borromean rings braid `(σ_0 σ_1⁻¹)^3` has all pairwise linking numbers equal to `0`. -/
theorem isUnlinked_borromeanBraid : IsUnlinked borromeanBraid := by
  rw [borromeanBraid_eq_pureLastHom, isUnlinked_pureLastHom_two_iff]
  simp [freeExp2_mul, freeExp2_inv, freeExp2_of]

/-- The Borromean rings braid `(σ_0 σ_1⁻¹)^3` has nonvanishing third-order Milnor invariant
`milnorThree borromeanBraid 0 1 2 = -1`. -/
theorem milnorThree_borromeanBraid :
    milnorThree borromeanBraid 0 1 2 (by decide) (by decide) = -1 := by
  rw [borromeanBraid_eq_pureLastHom, milnorThree_three_eq_milnorTop, milnorTopInvariant,
    pureBraidCombingEquiv_symm_pureLastHom]
  change (magnusUpperRep 2
    (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1) :
    Matrix (Fin 3) (Fin 3) ℤ) 0 2 = -1
  rw [magnusUpperRep_two_mul_entry, magnusUpperRep_two_mul_entry, magnusUpperRep_two_mul_entry,
    magnusUpperRep_two_entry_of, magnusUpperRep_two_entry_of,
    magnusUpperRep_two_entry_inv_of, magnusUpperRep_two_entry_inv_of]
  simp only [freeExp2_mul, freeExp2_inv, freeExp2_of]
  decide

/-- The Borromean rings braid `(σ_0 σ_1⁻¹)^3` is a nontrivial unlinked pure braid. -/
theorem borromeanBraid_ne_one : borromeanBraid ≠ 1 := by
  intro h
  have hm := milnorThree_borromeanBraid
  rw [h, milnorThree_one] at hm
  omega

end MilnorInvariants

end TauCeti.BraidGroup
