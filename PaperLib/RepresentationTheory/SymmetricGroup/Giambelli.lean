module

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Derangements.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import PaperLib.Combinatorics.Young.FrobeniusHookLength
import PaperLib.RepresentationTheory.Symmetric.OuterInduction
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Giambelli Determinant and Derangement Specht Character Bound

This module expresses Schur polynomials as signed $d \times d$ determinants over the Durfee rank
$d = \mu.\mathrm{durfee}$ by right-multiplying the Jacobi–Trudi matrix by its inverse elementary
Toeplitz matrix, lifts that determinant through the finite-alphabet Frobenius characteristic to
symmetric-group class functions, and combines single-hook outer-induction bounds with the
Frobenius-coordinate hook-length identity (`YoungDiagram.prod_hookLength_mul_prod_frobenius`) to
bound $|\chi^\mu(\sigma)|$ on derangements $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$.

## Main declarations

- `YoungDiagram.hookDerangementPrefactor`: single-hook derangement prefactor $\psi(s)$.
- `YoungDiagram.abs_spechtChar_derangement_le_giambelli`: Giambelli determinant upper bound on
  $|\chi^\mu(\sigma)|$ for derangements $\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$.
-/

public section

open scoped BigOperators Nat

namespace YoungDiagram

/-! ### 1. Giambelli–Toeplitz Schur Determinant over the Durfee Rank -/

private lemma durfee_le_colLen_zero (μ : YoungDiagram) : μ.durfee ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos μ.durfee with hd0 | hdpos
  · omega
  · have hmem : (μ.durfee - 1, μ.durfee - 1) ∈ μ := lt_durfee_iff.mp (by omega)
    have hlt : μ.durfee - 1 < μ.colLen (μ.durfee - 1) := mem_iff_lt_colLen.mp hmem
    have hanti : μ.colLen (μ.durfee - 1) ≤ μ.colLen 0 :=
      μ.colLen_anti 0 (μ.durfee - 1) (Nat.zero_le _)
    omega

private lemma rowLen_add_le_durfee (μ : YoungDiagram) (k : ℕ) :
    μ.rowLen (μ.durfee + k) ≤ μ.durfee := by
  by_contra hgt
  have hmem : (μ.durfee + k, μ.durfee) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have hdd : (μ.durfee, μ.durfee) ∈ μ :=
    μ.up_left_mem (Nat.le_add_right _ _) (le_refl _) hmem
  exact Nat.lt_irrefl _ (lt_durfee_iff.mpr hdd)

private def frobeniusColMap (μ : YoungDiagram) :
    Fin μ.durfee ⊕ Fin (μ.colLen 0 - μ.durfee) → Fin (μ.colLen 0)
  | Sum.inl j =>
    ⟨μ.frobeniusLeg j, by
      have hmem : ((j : ℕ), (j : ℕ)) ∈ μ := lt_durfee_iff.mp j.isLt
      have hlt : (j : ℕ) < μ.colLen j := mem_iff_lt_colLen.mp hmem
      have hanti : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le _)
      rw [frobeniusLeg_eq_colLen_sub]
      omega⟩
  | Sum.inr k =>
    ⟨(μ.durfee + k) - μ.rowLen (μ.durfee + k), by
      have hk := k.isLt
      have hdr := durfee_le_colLen_zero μ
      omega⟩

private lemma frobeniusColMap_bijective (μ : YoungDiagram) :
    Function.Bijective (frobeniusColMap μ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y hxy
    have hval : (frobeniusColMap μ x : ℕ) = (frobeniusColMap μ y : ℕ) := congrArg Fin.val hxy
    cases x with
    | inl j₁ =>
      cases y with
      | inl j₂ =>
        change μ.frobeniusLeg j₁ = μ.frobeniusLeg j₂ at hval
        congr 1
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (μ.frobeniusLeg_lt_frobeniusLeg hlt j₂.isLt).ne hval.symm
        · exact (μ.frobeniusLeg_lt_frobeniusLeg hgt j₁.isLt).ne hval
      | inr k =>
        exfalso
        change μ.frobeniusLeg j₁ = (μ.durfee + k) - μ.rowLen (μ.durfee + k) at hval
        have hjmem : ((j₁ : ℕ), (j₁ : ℕ)) ∈ μ := lt_durfee_iff.mp j₁.isLt
        have hjcol : (j₁ : ℕ) < μ.colLen j₁ := mem_iff_lt_colLen.mp hjmem
        have hkrow_le := rowLen_add_le_durfee μ k
        rw [frobeniusLeg_eq_colLen_sub] at hval
        by_cases hcell : (μ.durfee + (k : ℕ), (j₁ : ℕ)) ∈ μ
        · have h1 := mem_iff_lt_colLen.mp hcell
          have h2 := mem_iff_lt_rowLen.mp hcell
          omega
        · have h1 : μ.colLen j₁ ≤ μ.durfee + k := not_lt.mp (mt mem_iff_lt_colLen.mpr hcell)
          have h2 : μ.rowLen (μ.durfee + k) ≤ j₁ := not_lt.mp (mt mem_iff_lt_rowLen.mpr hcell)
          omega
    | inr k₁ =>
      cases y with
      | inl j₂ =>
        exfalso
        change (μ.durfee + k₁) - μ.rowLen (μ.durfee + k₁) = μ.frobeniusLeg j₂ at hval
        have hjmem : ((j₂ : ℕ), (j₂ : ℕ)) ∈ μ := lt_durfee_iff.mp j₂.isLt
        have hjcol : (j₂ : ℕ) < μ.colLen j₂ := mem_iff_lt_colLen.mp hjmem
        have hkrow_le := rowLen_add_le_durfee μ k₁
        rw [frobeniusLeg_eq_colLen_sub] at hval
        by_cases hcell : (μ.durfee + (k₁ : ℕ), (j₂ : ℕ)) ∈ μ
        · have h1 := mem_iff_lt_colLen.mp hcell
          have h2 := mem_iff_lt_rowLen.mp hcell
          omega
        · have h1 : μ.colLen j₂ ≤ μ.durfee + k₁ := not_lt.mp (mt mem_iff_lt_colLen.mpr hcell)
          have h2 : μ.rowLen (μ.durfee + k₁) ≤ j₂ := not_lt.mp (mt mem_iff_lt_rowLen.mpr hcell)
          omega
      | inr k₂ =>
        change (μ.durfee + k₁) - μ.rowLen (μ.durfee + k₁) =
          (μ.durfee + k₂) - μ.rowLen (μ.durfee + k₂) at hval
        congr 1
        by_contra hne
        have hk1_le := rowLen_add_le_durfee μ k₁
        have hk2_le := rowLen_add_le_durfee μ k₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hanti : μ.rowLen (μ.durfee + k₂) ≤ μ.rowLen (μ.durfee + k₁) :=
            μ.rowLen_anti (μ.durfee + k₁) (μ.durfee + k₂) (by omega)
          omega
        · have hanti : μ.rowLen (μ.durfee + k₁) ≤ μ.rowLen (μ.durfee + k₂) :=
            μ.rowLen_anti (μ.durfee + k₂) (μ.durfee + k₁) (by omega)
          omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_sub_of_le (durfee_le_colLen_zero μ)

private noncomputable def giambelliHookPoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (a b : ℕ) : MvPolynomial σ R :=
  if b ≤ a then
    ∑ k ∈ Finset.range (b + 1),
      MvPolynomial.hsymm σ R (a + 1 + k) *
        ((-1 : MvPolynomial σ R) ^ (b - k) * MvPolynomial.esymm σ R (b - k))
  else
    -∑ u ∈ Finset.range (a + 1),
      MvPolynomial.hsymm σ R u *
        ((-1 : MvPolynomial σ R) ^ (a + b + 1 - u) * MvPolynomial.esymm σ R (a + b + 1 - u))

private lemma giambelliHookPoly_eq_sum (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] (a b : ℕ) :
    giambelliHookPoly σ R a b =
      ∑ k ∈ Finset.range (b + 1),
        MvPolynomial.hsymm σ R (a + 1 + k) *
          ((-1 : MvPolynomial σ R) ^ (b - k) * MvPolynomial.esymm σ R (b - k)) := by
  unfold giambelliHookPoly
  split_ifs with hba
  · rfl
  · have hconv := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R (a + b + 1)
    have hne0 : a + b + 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0] at hconv
    have hsplit : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
    rw [hsplit, Finset.sum_range_add] at hconv
    have htail : (∑ x ∈ Finset.range (b + 1),
          MvPolynomial.hsymm σ R (a + 1 + x) *
            ((-1 : MvPolynomial σ R) ^ (a + b + 1 - (a + 1 + x)) *
              MvPolynomial.esymm σ R (a + b + 1 - (a + 1 + x)))) =
        ∑ k ∈ Finset.range (b + 1),
          MvPolynomial.hsymm σ R (a + 1 + k) *
            ((-1 : MvPolynomial σ R) ^ (b - k) * MvPolynomial.esymm σ R (b - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ b := by have := Finset.mem_range.mp hk; omega
      have hsub : a + b + 1 - (a + 1 + k) = b - k := by omega
      rw [hsub]
    rw [htail] at hconv
    exact neg_eq_iff_add_eq_zero.mpr hconv

private lemma exists_sign_diagramSchurPoly_eq_det (N : ℕ) (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    ∃ ε : Units ℤ, TauCeti.diagramSchurPoly N R μ =
      ((ε : ℤ) : MvPolynomial (Fin N) R) * (Matrix.of fun i j : Fin μ.durfee ↦
        giambelliHookPoly (Fin N) R (μ.frobeniusArm i) (μ.frobeniusLeg j)).det := by
  let r := μ.colLen 0
  let d := μ.durfee
  have hdr : d ≤ r := durfee_le_colLen_zero μ
  let H : Matrix (Fin r) (Fin r) (MvPolynomial (Fin N) R) :=
    Matrix.of fun i j : Fin r ↦ TauCeti.hsymmInt (Fin N) R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))
  let E : Matrix (Fin r) (Fin r) (MvPolynomial (Fin N) R) :=
    TauCeti.esymmToeplitz (Fin N) R r
  have hJT : TauCeti.diagramSchurPoly N R μ = (H * E).det := by
    rw [TauCeti.diagramSchurPoly_eq_det_hsymmInt N μ (le_refl r), Matrix.det_mul,
      TauCeti.det_esymmToeplitz, mul_one]
  let rowEq : Fin d ⊕ Fin (r - d) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hdr))
  let colEq : Fin d ⊕ Fin (r - d) ≃ Fin r :=
    Equiv.ofBijective (frobeniusColMap μ) (frobeniusColMap_bijective μ)
  let G : Matrix (Fin d) (Fin d) (MvPolynomial (Fin N) R) :=
    Matrix.of fun i j : Fin d ↦ giambelliHookPoly (Fin N) R (μ.frobeniusArm i) (μ.frobeniusLeg j)
  let B : Matrix (Fin d) (Fin (r - d)) (MvPolynomial (Fin N) R) :=
    Matrix.of fun i k ↦ (H * E) (rowEq (Sum.inl i)) (colEq (Sum.inr k))
  have hreind : (H * E).reindex rowEq.symm colEq.symm =
      Matrix.fromBlocks G B
        (0 : Matrix (Fin (r - d)) (Fin d) (MvPolynomial (Fin N) R))
        (1 : Matrix (Fin (r - d)) (Fin (r - d)) (MvPolynomial (Fin N) R)) := by
    refine Matrix.ext fun x y ↦ ?_
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, G, Matrix.of_apply, giambelliHookPoly_eq_sum]
        have hrow_i : (rowEq (Sum.inl i) : ℕ) = (i : ℕ) := by simp [rowEq]
        have hcol_j : (colEq (Sum.inl j) : ℕ) = μ.frobeniusLeg j := rfl
        rw [Matrix.mul_apply]
        simp only [H, E, Matrix.of_apply, TauCeti.esymmToeplitz_apply, hrow_i, hcol_j]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          TauCeti.hsymmInt (Fin N) R ((μ.rowLen (i : ℕ) : ℤ) - (i : ℕ) + (k : ℕ)) *
            ((-1 : MvPolynomial (Fin N) R) ^ ((μ.frobeniusLeg j : ℤ) - (k : ℕ)).toNat *
              TauCeti.esymmInt (Fin N) R ((μ.frobeniusLeg j : ℤ) - (k : ℕ)))) r]
        have hbj_lt : μ.frobeniusLeg j < r := (colEq (Sum.inl j)).isLt
        have hsub : Finset.range (μ.frobeniusLeg j + 1) ⊆ Finset.range r :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ μ.frobeniusLeg j := by have := Finset.mem_range.mp hk; omega
          have hi_mem : ((i : ℕ), (i : ℕ)) ∈ μ := lt_durfee_iff.mp i.isLt
          have hi_row : (i : ℕ) < μ.rowLen (i : ℕ) := mem_iff_lt_rowLen.mp hi_mem
          have harm_i : μ.frobeniusArm (i : ℕ) + 1 = μ.rowLen (i : ℕ) - (i : ℕ) := by
            rw [frobeniusArm_eq_rowLen_sub]; omega
          have h1 : ((μ.rowLen (i : ℕ) : ℤ) - (i : ℕ) + (k : ℕ)) =
              ((μ.frobeniusArm (i : ℕ) + 1 + k : ℕ) : ℤ) := by omega
          have h2 : ((μ.frobeniusLeg j : ℤ) - (k : ℕ)) = ((μ.frobeniusLeg j - k : ℕ) : ℤ) := by
            omega
          have h3 : ((μ.frobeniusLeg j - k : ℕ) : ℤ).toNat = μ.frobeniusLeg j - k := by omega
          rw [h1, h2, h3, TauCeti.hsymmInt_natCast, TauCeti.esymmInt_natCast]
        · intro k hk hnot
          have hk_gt : μ.frobeniusLeg j < k := by
            rw [Finset.mem_range] at hk hnot; omega
          have hneg : ((μ.frobeniusLeg j : ℤ) - (k : ℕ)) < 0 := by omega
          rw [TauCeti.esymmInt_of_neg hneg, mul_zero, mul_zero]
      | inr k =>
        simp [Matrix.reindex_apply, B]
    | inr k₁ =>
      have hrow_k : (rowEq (Sum.inr k₁) : ℕ) = d + k₁ := by simp [rowEq]
      have hkrow_le : μ.rowLen (d + k₁) ≤ d := rowLen_add_le_durfee μ k₁
      let c₁ : Fin r := colEq (Sum.inr k₁)
      have hc₁_val : (c₁ : ℕ) = (d + k₁) - μ.rowLen (d + k₁) := rfl
      have hHE_row : ∀ m : Fin r, (H * E) (rowEq (Sum.inr k₁)) m = if c₁ = m then 1 else 0 := by
        intro m
        rw [← TauCeti.hsymmToeplitz_mul_esymmToeplitz_apply (Fin N) R r c₁ m, Matrix.mul_apply,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [H, Matrix.of_apply, TauCeti.hsymmToeplitz_apply, hrow_k, hc₁_val]
        congr 2
        omega
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [hHE_row]
        have hne : c₁ ≠ colEq (Sum.inl j) := fun heq ↦ by
          have := colEq.injective heq
          simp at this
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      | inr k₂ =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        rw [hHE_row]
        refine if_congr ?_ rfl rfl
        constructor
        · intro heq
          exact Sum.inr.inj (colEq.injective heq)
        · rintro rfl; rfl
  have hdet_reind := Matrix.det_reindex rowEq.symm colEq.symm (H * E)
  rw [hreind, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet_reind
  let ε : Units ℤ := Equiv.Perm.sign (colEq.symm.trans rowEq.symm.symm)
  refine ⟨ε, ?_⟩
  rw [hJT]
  have hmul : ((ε : ℤ) : MvPolynomial (Fin N) R) * ((ε : ℤ) : MvPolynomial (Fin N) R) = 1 := by
    rcases Int.units_eq_one_or ε with hε | hε <;> simp [hε]
  calc (H * E).det
      = ((ε : ℤ) : MvPolynomial (Fin N) R) *
          (((ε : ℤ) : MvPolynomial (Fin N) R) * (H * E).det) := by
        rw [← mul_assoc, hmul, one_mul]
    _ = ((ε : ℤ) : MvPolynomial (Fin N) R) * G.det := by
        congr 1
        exact hdet_reind.symm

/-! ### 2. Lifting Giambelli's Determinant to Derangement Class Functions -/

private lemma card_leftImg_fiber_le (a b : ℕ) (A : Finset (Fin (a + b))) :
    (Finset.univ.filter fun x : Equiv.Perm (Fin (a + b)) ↦
      Finset.univ.map ((Fin.castAddEmb b).trans x.toEmbedding) = A).card ≤
      a.factorial * b.factorial := by
  classical
  set fib := Finset.univ.filter fun x : Equiv.Perm (Fin (a + b)) ↦
    Finset.univ.map ((Fin.castAddEmb b).trans x.toEmbedding) = A
  rcases fib.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hx₀A : Finset.univ.map ((Fin.castAddEmb b).trans x₀.toEmbedding) = A :=
      (Finset.mem_filter.mp hx₀).2
    have hcard_block : Fintype.card (Equiv.Perm.finBlockSubgroup a b) =
        a.factorial * b.factorial := by
      rw [← Nat.card_eq_fintype_card, Equiv.Perm.natCard_finBlockSubgroup]
    rw [← hcard_block, ← Finset.card_univ]
    have hmem_block : ∀ x ∈ fib, x₀⁻¹ * x ∈ Equiv.Perm.finBlockSubgroup a b := by
      intro x hx
      have hxA : Finset.univ.map ((Fin.castAddEmb b).trans x.toEmbedding) = A :=
        (Finset.mem_filter.mp hx).2
      have heq_img := hxA.trans hx₀A.symm
      let u := x₀⁻¹ * x
      have hu_left : ∀ i : Fin a, (u (Fin.castAdd b i) : ℕ) < a := by
        intro i
        have hmem_i : x (Fin.castAdd b i) ∈
            Finset.univ.map ((Fin.castAddEmb b).trans x₀.toEmbedding) := by
          rw [← heq_img]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_map.mp hmem_i with ⟨i', _, hi'⟩
        change x₀ (Fin.castAdd b i') = x (Fin.castAdd b i) at hi'
        have hu_eq : u (Fin.castAdd b i) = Fin.castAdd b i' := by
          change x₀.symm (x (Fin.castAdd b i)) = _
          rw [← hi', x₀.symm_apply_apply]
        rw [hu_eq]
        exact i'.isLt
      let f₁ : Fin a → Fin a := fun i ↦ ⟨(u (Fin.castAdd b i) : ℕ), hu_left i⟩
      have hf₁_inj : Function.Injective f₁ := fun i₁ i₂ h ↦ by
        have hval := congrArg Fin.val h
        exact Fin.castAdd_injective a b (u.injective (Fin.ext hval))
      have hf₁_bij : Function.Bijective f₁ := Finite.injective_iff_bijective.mp hf₁_inj
      let σ₁ : Equiv.Perm (Fin a) := Equiv.ofBijective f₁ hf₁_bij
      have hu_right : ∀ j : Fin b, a ≤ (u (Fin.natAdd a j) : ℕ) := by
        intro j
        by_contra hlt
        push Not at hlt
        obtain ⟨i, hi⟩ := hf₁_bij.2 ⟨(u (Fin.natAdd a j) : ℕ), hlt⟩
        have heq_u : u (Fin.castAdd b i) = u (Fin.natAdd a j) :=
          Fin.ext (by simpa [f₁] using congrArg Fin.val hi)
        have heq_fin := u.injective heq_u
        have hval_fin := congrArg Fin.val heq_fin
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval_fin
        have := i.isLt
        omega
      let f₂ : Fin b → Fin b := fun j ↦ ⟨(u (Fin.natAdd a j) : ℕ) - a, by
        have := (u (Fin.natAdd a j)).isLt
        have := hu_right j
        omega⟩
      have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h ↦ by
        have hval := congrArg Fin.val h
        dsimp only [f₂] at hval
        have h1 := hu_right j₁
        have h2 := hu_right j₂
        have heq_u : u (Fin.natAdd a j₁) = u (Fin.natAdd a j₂) := Fin.ext (by omega)
        have heq_fin := u.injective heq_u
        have hval_fin := congrArg Fin.val heq_fin
        simp only [Fin.val_natAdd] at hval_fin
        exact Fin.ext (by omega)
      let σ₂ : Equiv.Perm (Fin b) :=
        Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
      rw [Equiv.Perm.mem_finBlockSubgroup_iff]
      refine ⟨(σ₁, σ₂), ?_⟩
      ext z
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Fin.addCases
        (motive := fun z ↦ (∃ i, z = Fin.castAdd b i) ∨ (∃ j, z = Fin.natAdd a j))
        (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) z
      · rw [Equiv.Perm.finSumPerm_apply_castAdd]
        rfl
      · rw [Equiv.Perm.finSumPerm_apply_natAdd]
        have h := hu_right k
        change a + ((u (Fin.natAdd a k) : ℕ) - a) = (u (Fin.natAdd a k) : ℕ)
        omega
    have hcard_filter : (Finset.univ.filter fun g : Equiv.Perm (Fin (a + b)) ↦
        g ∈ Equiv.Perm.finBlockSubgroup a b).card =
        Fintype.card (Equiv.Perm.finBlockSubgroup a b) := by
      rw [← Fintype.card_subtype]
    rw [Finset.card_univ, ← hcard_filter]
    refine Finset.card_le_card_of_injOn (fun x ↦ x₀⁻¹ * x)
      (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ mul_left_cancel heq)
    simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hmem_block x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

private lemma norm_outerIndProd_derangement_le {a b : ℕ}
    (f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin a)))
    (g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin b)))
    {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ τ ∈ derangements (Fin a), ‖f.val τ‖ ≤ Bf)
    (hg : ∀ τ ∈ derangements (Fin b), ‖g.val τ‖ ≤ Bg)
    {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ derangements (Fin (a + b))) :
    ‖(TauCeti.ClassFunction.outerIndProd f g).val σ‖ ≤
      Real.sqrt ((a + b).choose a : ℝ) * Bf * Bg := by
  classical
  let S := Equiv.Perm.finBlockSubgroup a b
  let ψ := TauCeti.ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
    (TauCeti.ClassFunction.externalProd f g)
  have hcard : Nat.card S = a.factorial * b.factorial := Equiv.Perm.natCard_finBlockSubgroup a b
  have hcard_pos : (0 : ℝ) < (a.factorial * b.factorial : ℕ) := by positivity
  have hsum := Subgroup.natCard_nsmul_indClassFun S (TauCeti.ClassFunction.mem_iff.mp ψ.property) σ
  let leftImg : Equiv.Perm (Fin (a + b)) → Finset (Fin (a + b)) :=
    fun x ↦ Finset.univ.map ((Fin.castAddEmb b).trans x.toEmbedding)
  let invSets := Finset.univ.filter fun A : Finset (Fin (a + b)) ↦
    A.card = a ∧ A.map σ.toEmbedding = A
  have hterm_bound : ∀ x : Equiv.Perm (Fin (a + b)),
      ‖(if h : x⁻¹ * σ * x ∈ S then ψ.val ⟨x⁻¹ * σ * x, h⟩ else 0)‖ ≤
        if leftImg x ∈ invSets then Bf * Bg else 0 := by
    intro x
    split_ifs with h hmem
    · let p := (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨x⁻¹ * σ * x, h⟩
      have hp : Equiv.Perm.finSumPerm p.1 p.2 = x⁻¹ * σ * x :=
        Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply a b ⟨x⁻¹ * σ * x, h⟩
      have hp1 : p.1 ∈ derangements (Fin a) := fun i hi ↦ by
        have happ := congrArg (fun q ↦ x (q (Fin.castAdd b i))) hp
        rw [Equiv.Perm.finSumPerm_apply_castAdd, hi] at happ
        simp only [Equiv.Perm.mul_apply] at happ
        rw [← Equiv.Perm.mul_apply x x⁻¹, mul_inv_cancel, Equiv.Perm.one_apply] at happ
        exact hσ _ happ.symm
      have hp2 : p.2 ∈ derangements (Fin b) := fun j hj ↦ by
        have happ := congrArg (fun q ↦ x (q (Fin.natAdd a j))) hp
        rw [Equiv.Perm.finSumPerm_apply_natAdd, hj] at happ
        simp only [Equiv.Perm.mul_apply] at happ
        rw [← Equiv.Perm.mul_apply x x⁻¹, mul_inv_cancel, Equiv.Perm.one_apply] at happ
        exact hσ _ happ.symm
      have hψ_eq : ψ.val ⟨x⁻¹ * σ * x, h⟩ = f.val p.1 * g.val p.2 := by
        dsimp only [ψ]
        rw [TauCeti.ClassFunction.comap_apply, MulEquiv.coe_toMonoidHom,
          TauCeti.ClassFunction.externalProd_apply]
      rw [hψ_eq, norm_mul]
      exact mul_le_mul (hf p.1 hp1) (hg p.2 hp2) (norm_nonneg _) hBf
    · exfalso
      apply hmem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by simp [leftImg], ?_⟩
      let p := (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨x⁻¹ * σ * x, h⟩
      have hp : Equiv.Perm.finSumPerm p.1 p.2 = x⁻¹ * σ * x :=
        Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply a b ⟨x⁻¹ * σ * x, h⟩
      have hsub : (leftImg x).map σ.toEmbedding ⊆ leftImg x := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_map.mp hz with ⟨i, _, rfl⟩
        change σ (x (Fin.castAdd b i)) ∈ leftImg x
        have heq_y : σ (x (Fin.castAdd b i)) = x (Fin.castAdd b (p.1 i)) := by
          have happ := congrArg (fun q ↦ x (q (Fin.castAdd b i))) hp
          rw [Equiv.Perm.finSumPerm_apply_castAdd] at happ
          simp only [Equiv.Perm.mul_apply] at happ
          rw [← Equiv.Perm.mul_apply x x⁻¹, mul_inv_cancel, Equiv.Perm.one_apply] at happ
          exact happ.symm
        rw [heq_y]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ (p.1 i))
      exact Finset.eq_of_subset_of_card_le hsub (by simp)
    · rw [norm_zero]; exact mul_nonneg hBf hBg
    · simp
  have hnorm_sum : ((a.factorial * b.factorial : ℕ) : ℝ) *
      ‖(TauCeti.ClassFunction.outerIndProd f g).val σ‖ ≤
      ((a.factorial * b.factorial : ℕ) : ℝ) * ((invSets.card : ℝ) * (Bf * Bg)) := by
    have hlhs : ((a.factorial * b.factorial : ℕ) : ℝ) *
        ‖(TauCeti.ClassFunction.outerIndProd f g).val σ‖ =
        ‖∑ x : Equiv.Perm (Fin (a + b)),
          if h : x⁻¹ * σ * x ∈ S then ψ.val ⟨x⁻¹ * σ * x, h⟩ else 0‖ := by
      rw [TauCeti.ClassFunction.outerIndProd_apply, ← hcard, ← hsum, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
    rw [hlhs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ ↦ hterm_bound x).trans ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfib_sum : (Finset.univ.filter fun x ↦ leftImg x ∈ invSets).card ≤
        invSets.card * (a.factorial * b.factorial) := by
      have hbi : (Finset.univ.filter fun x ↦ leftImg x ∈ invSets) =
          invSets.biUnion fun A ↦ Finset.univ.filter fun x ↦ leftImg x = A := by
        ext x; simp
      rw [hbi]
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun A _ ↦ card_leftImg_fiber_le a b A).trans ?_
      simp
    have hcast_fib : ((Finset.univ.filter fun x ↦ leftImg x ∈ invSets).card : ℝ) ≤
        (invSets.card : ℝ) * ((a.factorial * b.factorial : ℕ) : ℝ) := by
      exact_mod_cast hfib_sum
    have := mul_le_mul_of_nonneg_right hcast_fib (mul_nonneg hBf hBg)
    linarith
  have hdiv := le_of_mul_le_mul_left hnorm_sum hcard_pos
  have hinv_le : (invSets.card : ℝ) ≤ Real.sqrt ((a + b).choose a : ℝ) := by
    have hsq := Equiv.Perm.card_derangementInvariantFinsets_sq_le_choose hσ a
    rw [Fintype.card_fin] at hsq
    have hsqR : ((invSets.card : ℝ)) ^ 2 ≤ ((a + b).choose a : ℝ) := by exact_mod_cast hsq
    have hle := Real.sqrt_le_sqrt hsqR
    rwa [Real.sqrt_sq (by positivity)] at hle
  calc ‖(TauCeti.ClassFunction.outerIndProd f g).val σ‖
      ≤ (invSets.card : ℝ) * (Bf * Bg) := hdiv
    _ ≤ Real.sqrt ((a + b).choose a : ℝ) * (Bf * Bg) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hBf hBg)
    _ = Real.sqrt ((a + b).choose a : ℝ) * Bf * Bg := by ring

private def evalClassFun {G : Type*} [Group G] (σ : G) :
    TauCeti.ClassFunction ℂ G →ₗ[ℂ] ℂ :=
  (LinearMap.proj σ).comp (TauCeti.ClassFunction ℂ G).subtype

@[simp]
private lemma evalClassFun_apply {G : Type*} [Group G] (σ : G)
    (f : TauCeti.ClassFunction ℂ G) : evalClassFun σ f = f.val σ := rfl

private noncomputable def castPermClassFun {a b : ℕ} (h : a = b)
    (f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin a))) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin b)) :=
  h ▸ f

private lemma frobeniusCharacteristicPoly_castPermClassFun (X : Type*) [Fintype X]
    {a b : ℕ} (h : a = b) (f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin a))) :
    TauCeti.frobeniusCharacteristicPoly X (castPermClassFun h f) =
      TauCeti.frobeniusCharacteristicPoly X f := by
  subst h; rfl

private lemma norm_castPermClassFun_derangement_le {a b : ℕ} (h : a = b)
    (f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin a))) {B : ℝ}
    (hf : ∀ τ ∈ derangements (Fin a), ‖f.val τ‖ ≤ B) :
    ∀ σ ∈ derangements (Fin b), ‖(castPermClassFun h f).val σ‖ ≤ B := by
  subst h; exact hf

private noncomputable def trivClassFun (m : ℕ) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m)) :=
  TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ (_root_.Nat.Partition.indiscrete m)).ρ

private noncomputable def signClassFun (m : ℕ) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m)) :=
  TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ (TauCeti.Nat.Partition.ones m)).ρ

private lemma frobeniusCharacteristicPoly_trivClassFun
    (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) :
    TauCeti.frobeniusCharacteristicPoly X (trivClassFun m) = MvPolynomial.hsymm X ℂ m := by
  rw [trivClassFun, TauCeti.frobeniusCharacteristicPoly_spechtCharacter,
    TauCeti.schurPoly_indiscrete]

private lemma frobeniusCharacteristicPoly_signClassFun (X : Type*) [Fintype X] (m : ℕ) :
    TauCeti.frobeniusCharacteristicPoly X (signClassFun m) = MvPolynomial.esymm X ℂ m := by
  rw [signClassFun, TauCeti.frobeniusCharacteristicPoly_spechtCharacter, TauCeti.schurPoly_ones]

private lemma norm_trivClassFun_derangement_le (m : ℕ) :
    ∀ τ ∈ derangements (Fin m), ‖(trivClassFun m).val τ‖ ≤ if m = 1 then 0 else 1 := by
  intro τ hτ
  split_ifs with hm
  · subst hm
    exact (hτ 0 (Subsingleton.elim _ _)).elim
  · simp [trivClassFun, TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
      TauCeti.character_spechtModuleℂ_intCast]

private lemma norm_signClassFun_derangement_le (m : ℕ) :
    ∀ τ ∈ derangements (Fin m), ‖(signClassFun m).val τ‖ ≤ if m = 1 then 0 else 1 := by
  intro τ hτ
  split_ifs with hm
  · subst hm
    exact (hτ 0 (Subsingleton.elim _ _)).elim
  · simp only [signClassFun, TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
      TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_ones]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma choose_mono_left_half {m u s : ℕ} (hus : u ≤ s) (hsm : 2 * s ≤ m) :
    m.choose u ≤ m.choose s := by
  obtain ⟨d, rfl⟩ : ∃ d, s = u + d := ⟨s - u, (Nat.add_sub_of_le hus).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega) (by omega)).trans ?_
    have hrec := Nat.choose_succ_right_eq m (u + d)
    have hle : u + d + 1 ≤ m - (u + d) := by omega
    have hmul : m.choose (u + d) * (u + d + 1) ≤ m.choose (u + d + 1) * (u + d + 1) :=
      (Nat.mul_le_mul_left _ hle).trans_eq hrec.symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma choose_succ_le_two_mul_choose {m s : ℕ} (hs : 1 ≤ s) (hsm : 2 * s ≤ m) :
    (m + 1).choose s ≤ 2 * m.choose s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  rw [Nat.choose_succ_succ, two_mul]
  exact Nat.add_le_add_right (choose_mono_left_half (by omega) hsm) _

/-- Single-hook derangement prefactor $\psi(s)$ appearing in the Giambelli bound on derangement
Specht characters: $\psi(s) = 1$ for $s \le 1$, and $\psi(s) = \sqrt{2}\,(s + 1)$ for $s \ge 2$. -/
noncomputable def hookDerangementPrefactor (s : ℕ) : ℝ :=
  if s ≤ 1 then 1 else Real.sqrt 2 * ((s : ℝ) + 1)

/-- Defining formula for `YoungDiagram.hookDerangementPrefactor`. -/
theorem hookDerangementPrefactor_def (s : ℕ) :
    hookDerangementPrefactor s = if s ≤ 1 then 1 else Real.sqrt 2 * ((s : ℝ) + 1) := by rfl

/-- `YoungDiagram.hookDerangementPrefactor` is bounded below by `1`. -/
theorem one_le_hookDerangementPrefactor (s : ℕ) : 1 ≤ hookDerangementPrefactor s := by
  rw [hookDerangementPrefactor_def]
  split_ifs with hs
  · exact le_rfl
  · have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    nlinarith

/-- `YoungDiagram.hookDerangementPrefactor` is monotone on `ℕ`. -/
theorem hookDerangementPrefactor_mono : Monotone hookDerangementPrefactor := by
  intro s₁ s₂ hle
  by_cases hs₁ : s₁ ≤ 1
  · simp only [hookDerangementPrefactor_def, hs₁, ↓reduceIte]
    exact one_le_hookDerangementPrefactor s₂
  · have hs₂ : ¬ s₂ ≤ 1 := by omega
    simp only [hookDerangementPrefactor_def, hs₁, hs₂, ↓reduceIte]
    have hcast : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hle
    have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith

private noncomputable def giambelliHookClassFun (a b : ℕ) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (a + b + 1))) :=
  if b ≤ a then
    ∑ k : Fin (b + 1),
      ((-1 : ℂ) ^ (b - (k : ℕ))) •
        castPermClassFun (by have := k.isLt; omega)
          (TauCeti.ClassFunction.outerIndProd
            (trivClassFun (a + 1 + (k : ℕ))) (signClassFun (b - (k : ℕ))))
  else
    -∑ u : Fin (a + 1),
      ((-1 : ℂ) ^ (a + b + 1 - (u : ℕ))) •
        castPermClassFun (by have := u.isLt; omega)
          (TauCeti.ClassFunction.outerIndProd
            (trivClassFun (u : ℕ)) (signClassFun (a + b + 1 - (u : ℕ))))

private lemma frobeniusCharacteristicPoly_giambelliHookClassFun
    (X : Type*) [Fintype X] [DecidableEq X] (a b : ℕ) :
    TauCeti.frobeniusCharacteristicPoly X (giambelliHookClassFun a b) =
      giambelliHookPoly X ℂ a b := by
  unfold giambelliHookClassFun giambelliHookPoly
  split_ifs with hba
  · rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, frobeniusCharacteristicPoly_castPermClassFun,
      TauCeti.frobeniusCharacteristicPoly_outerIndProd,
      frobeniusCharacteristicPoly_trivClassFun, frobeniusCharacteristicPoly_signClassFun,
      Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  · rw [map_neg, map_sum, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, frobeniusCharacteristicPoly_castPermClassFun,
      TauCeti.frobeniusCharacteristicPoly_outerIndProd,
      frobeniusCharacteristicPoly_trivClassFun, frobeniusCharacteristicPoly_signClassFun,
      Algebra.smul_def, map_pow, map_neg, map_one]
    ring

private lemma norm_giambelliHookClassFun_derangement_le (a b : ℕ)
    {σ : Equiv.Perm (Fin (a + b + 1))} (hσ : σ ∈ derangements (Fin (a + b + 1))) :
    ‖(giambelliHookClassFun a b).val σ‖ ≤
      hookDerangementPrefactor (min a b) * Real.sqrt ((a + b).choose a : ℝ) := by
  by_cases hab0 : a = 0 ∧ b = 0
  · rcases hab0 with ⟨rfl, rfl⟩
    have h0 : σ 0 = 0 := Fin.ext (by have := (σ 0).isLt; omega)
    exact (hσ 0 h0).elim
  change ‖evalClassFun σ (giambelliHookClassFun a b)‖ ≤ _
  unfold giambelliHookClassFun
  split_ifs with hba
  · have ha1 : 1 ≤ a := by omega
    rw [Nat.min_eq_right hba, map_sum]
    have hterm : ∀ k : Fin (b + 1),
        ‖evalClassFun σ (((-1 : ℂ) ^ (b - (k : ℕ))) •
          castPermClassFun (by have := k.isLt; omega)
            (TauCeti.ClassFunction.outerIndProd
              (trivClassFun (a + 1 + (k : ℕ))) (signClassFun (b - (k : ℕ)))))‖ ≤
        if b - (k : ℕ) = 1 then 0 else Real.sqrt ((a + b + 1).choose (b - (k : ℕ)) : ℝ) := by
      intro k
      have hk_eq : a + 1 + (k : ℕ) + (b - (k : ℕ)) = a + b + 1 := by have := k.isLt; omega
      rw [map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hleft_ne : a + 1 + (k : ℕ) ≠ 1 := by omega
      have hbound := norm_castPermClassFun_derangement_le hk_eq
        (TauCeti.ClassFunction.outerIndProd
          (trivClassFun (a + 1 + (k : ℕ))) (signClassFun (b - (k : ℕ))))
        (fun τ hτ ↦ norm_outerIndProd_derangement_le _ _
          zero_le_one (by split_ifs <;> norm_num)
          (fun x hx ↦ by
            simpa only [hleft_ne, ↓reduceIte] using
              norm_trivClassFun_derangement_le (a + 1 + (k : ℕ)) x hx)
          (norm_signClassFun_derangement_le (b - (k : ℕ))) hτ) σ hσ
      have hcsym : (a + 1 + (k : ℕ) + (b - (k : ℕ))).choose (a + 1 + (k : ℕ)) =
          (a + b + 1).choose (b - (k : ℕ)) := by
        rw [hk_eq, ← Nat.choose_symm (by have := k.isLt; omega)]
        congr 1
        have := k.isLt
        omega
      rw [hcsym] at hbound
      split_ifs at hbound ⊢
      · simpa using hbound
      · simpa using hbound
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_)
    rcases b with _ | _ | b'
    · simp [hookDerangementPrefactor_def]
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, ↓reduceIte, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, zero_add,
        hookDerangementPrefactor_def, le_refl, one_mul]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_pos (by omega : a ≤ a + 1))
    · let s := b' + 2
      change ∑ x : Fin (s + 1), (if s - (x : ℕ) = 1 then 0 else
          Real.sqrt ((a + s + 1).choose (s - (x : ℕ)) : ℝ)) ≤
        hookDerangementPrefactor s * Real.sqrt ((a + s).choose a : ℝ)
      have hs2 : ¬ s ≤ 1 := by omega
      have hcs_eq : (a + s).choose s = (a + s).choose a := by
        rw [← Nat.choose_symm (by omega : a ≤ a + s)]
        congr 1; omega
      have reach : ∀ x : Fin (s + 1),
          (if s - (x : ℕ) = 1 then 0 else Real.sqrt ((a + s + 1).choose (s - (x : ℕ)) : ℝ)) ≤
          Real.sqrt 2 * Real.sqrt ((a + s).choose a : ℝ) := by
        intro x
        split_ifs
        · positivity
        · rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have h1 := choose_mono_left_half (u := s - (x : ℕ)) (s := s) (m := a + s + 1)
            (by omega) (by omega)
          have h2 := choose_succ_le_two_mul_choose (m := a + s) (s := s) (by omega) (by omega)
          rw [hcs_eq] at h2
          exact_mod_cast h1.trans h2
      refine (Finset.sum_le_sum fun x _ ↦ reach x).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hookDerangementPrefactor_def, hs2, ↓reduceIte]
      push_cast
      ring_nf
      exact le_rfl
  · have hab : a < b := by omega
    rw [Nat.min_eq_left hab.le, map_neg, norm_neg, map_sum]
    have hterm : ∀ u : Fin (a + 1),
        ‖evalClassFun σ (((-1 : ℂ) ^ (a + b + 1 - (u : ℕ))) •
          castPermClassFun (by have := u.isLt; omega)
            (TauCeti.ClassFunction.outerIndProd
              (trivClassFun (u : ℕ)) (signClassFun (a + b + 1 - (u : ℕ)))))‖ ≤
        if (u : ℕ) = 1 then 0 else Real.sqrt ((a + b + 1).choose (u : ℕ) : ℝ) := by
      intro u
      have hu_eq : (u : ℕ) + (a + b + 1 - (u : ℕ)) = a + b + 1 := by have := u.isLt; omega
      rw [map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hright_ne : a + b + 1 - (u : ℕ) ≠ 1 := by have := u.isLt; omega
      have hbound := norm_castPermClassFun_derangement_le hu_eq
        (TauCeti.ClassFunction.outerIndProd
          (trivClassFun (u : ℕ)) (signClassFun (a + b + 1 - (u : ℕ))))
        (fun τ hτ ↦ norm_outerIndProd_derangement_le _ _
          (by split_ifs <;> norm_num) zero_le_one
          (norm_trivClassFun_derangement_le (u : ℕ))
          (fun x hx ↦ by
            simpa only [hright_ne, ↓reduceIte] using
              norm_signClassFun_derangement_le (a + b + 1 - (u : ℕ)) x hx)
          hτ) σ hσ
      have hch_eq : ((u : ℕ) + (a + b + 1 - (u : ℕ))).choose (u : ℕ) =
          (a + b + 1).choose (u : ℕ) := by rw [hu_eq]
      rw [hch_eq] at hbound
      split_ifs at hbound ⊢
      · simpa using hbound
      · simpa using hbound
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hterm u).trans ?_)
    rcases a with _ | _ | a'
    · simp [hookDerangementPrefactor_def]
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte,
        Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, add_zero,
        hookDerangementPrefactor_def, le_refl, one_mul]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_pos (by omega : 1 ≤ 1 + b))
    · let s := a' + 2
      change ∑ x : Fin (s + 1), (if (x : ℕ) = 1 then 0 else
          Real.sqrt ((s + b + 1).choose (x : ℕ) : ℝ)) ≤
        hookDerangementPrefactor s * Real.sqrt ((s + b).choose s : ℝ)
      have hs2 : ¬ s ≤ 1 := by omega
      have reach : ∀ x : Fin (s + 1),
          (if (x : ℕ) = 1 then 0 else Real.sqrt ((s + b + 1).choose (x : ℕ) : ℝ)) ≤
          Real.sqrt 2 * Real.sqrt ((s + b).choose s : ℝ) := by
        intro x
        split_ifs
        · positivity
        · rw [← Real.sqrt_mul (by positivity)]
          refine Real.sqrt_le_sqrt ?_
          have h1 := choose_mono_left_half (u := (x : ℕ)) (s := s) (m := s + b + 1)
            (by have := x.isLt; omega) (by omega)
          have h2 := choose_succ_le_two_mul_choose (m := s + b) (s := s) (by omega) (by omega)
          exact_mod_cast h1.trans h2
      refine (Finset.sum_le_sum fun x _ ↦ reach x).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hookDerangementPrefactor_def, hs2, ↓reduceIte]
      push_cast
      ring_nf
      exact le_rfl

private noncomputable def multiOuterInd :
    ∀ {k : ℕ} (m : Fin k → ℕ),
      (∀ i : Fin k, TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (m i)))) →
        TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (∑ i : Fin k, m i)))
  | 0, m, _ => castPermClassFun (Fin.sum_univ_zero m).symm (trivClassFun 0)
  | _ + 1, m, F =>
    castPermClassFun (Fin.sum_univ_succ m).symm
      (TauCeti.ClassFunction.outerIndProd (F 0)
        (multiOuterInd (fun j ↦ m j.succ) (fun j ↦ F j.succ)))

private lemma frobeniusCharacteristicPoly_multiOuterInd (X : Type*) [Fintype X] :
    ∀ {k : ℕ} (m : Fin k → ℕ)
      (F : ∀ i : Fin k, TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (m i)))),
      TauCeti.frobeniusCharacteristicPoly X (multiOuterInd m F) =
        ∏ i : Fin k, TauCeti.frobeniusCharacteristicPoly X (F i)
  | 0, m, _ => by
    classical
    rw [multiOuterInd, frobeniusCharacteristicPoly_castPermClassFun,
      frobeniusCharacteristicPoly_trivClassFun, MvPolynomial.hsymm_zero, Fin.prod_univ_zero]
  | _ + 1, m, F => by
    rw [multiOuterInd, frobeniusCharacteristicPoly_castPermClassFun,
      TauCeti.frobeniusCharacteristicPoly_outerIndProd,
      frobeniusCharacteristicPoly_multiOuterInd, Fin.prod_univ_succ]

private lemma norm_multiOuterInd_derangement_le :
    ∀ {k : ℕ} (m : Fin k → ℕ)
      (F : ∀ i : Fin k, TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (m i))))
      (B : Fin k → ℝ),
      (∀ i, 0 ≤ B i) →
      (∀ i, ∀ τ ∈ derangements (Fin (m i)), ‖(F i).val τ‖ ≤ B i) →
      ∀ {σ : Equiv.Perm (Fin (∑ i : Fin k, m i))},
        σ ∈ derangements (Fin (∑ i : Fin k, m i)) →
        ‖(multiOuterInd m F).val σ‖ * Real.sqrt (∏ i : Fin k, ((m i).factorial : ℝ)) ≤
          Real.sqrt ((∑ i : Fin k, m i).factorial : ℝ) * ∏ i : Fin k, B i
  | 0, m, _, _, _, _, σ, hσ => by
    have htriv := norm_castPermClassFun_derangement_le (Fin.sum_univ_zero m).symm
      (trivClassFun 0) (norm_trivClassFun_derangement_le 0) σ hσ
    have h01 : (if (0 : ℕ) = 1 then (0 : ℝ) else 1) = 1 := by norm_num
    rw [h01] at htriv
    simp only [multiOuterInd, Fin.prod_univ_zero, Real.sqrt_one, mul_one, Fin.sum_univ_zero,
      Nat.factorial_zero, Nat.cast_one]
    exact htriv
  | k + 1, m, F, B, hB_nn, hF_le, σ, hσ => by
    let m' : Fin k → ℕ := fun j ↦ m j.succ
    let F' : ∀ j : Fin k, TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (m' j))) := fun j ↦ F j.succ
    let B' : Fin k → ℝ := fun j ↦ B j.succ
    let D' : ℝ := Real.sqrt (∏ j : Fin k, ((m' j).factorial : ℝ))
    have hD'_pos : 0 < D' := Real.sqrt_pos.mpr (Finset.prod_pos fun j _ ↦ by positivity)
    let Bg : ℝ := Real.sqrt ((∑ j : Fin k, m' j).factorial : ℝ) * (∏ j : Fin k, B' j) / D'
    have hBg_nn : 0 ≤ Bg := by
      dsimp only [Bg]
      exact div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ hB_nn j.succ))
        hD'_pos.le
    have hF'_bound : ∀ τ ∈ derangements (Fin (∑ j : Fin k, m' j)),
        ‖(multiOuterInd m' F').val τ‖ ≤ Bg := fun τ hτ ↦ by
      rw [le_div_iff₀ hD'_pos]
      exact norm_multiOuterInd_derangement_le m' F' B' (fun j ↦ hB_nn j.succ)
        (fun j ↦ hF_le j.succ) hτ
    have hstep := norm_castPermClassFun_derangement_le (Fin.sum_univ_succ m).symm _
      (fun τ hτ ↦ norm_outerIndProd_derangement_le (F 0) (multiOuterInd m' F')
        (hB_nn 0) hBg_nn (hF_le 0) hF'_bound hτ) σ hσ
    have hprod_fac : ∏ i : Fin (k + 1), ((m i).factorial : ℝ) =
        ((m 0).factorial : ℝ) * ∏ j : Fin k, ((m' j).factorial : ℝ) := Fin.prod_univ_succ _
    have hsqrt_split : Real.sqrt (∏ i : Fin (k + 1), ((m i).factorial : ℝ)) =
        Real.sqrt ((m 0).factorial : ℝ) * D' := by
      rw [hprod_fac, Real.sqrt_mul (by positivity)]
    have hchoose_fac : Real.sqrt ((m 0 + ∑ j : Fin k, m' j).choose (m 0) : ℝ) *
        Real.sqrt ((∑ j : Fin k, m' j).factorial : ℝ) * Real.sqrt ((m 0).factorial : ℝ) =
        Real.sqrt ((∑ i : Fin (k + 1), m i).factorial : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), Fin.sum_univ_succ]
      congr 1
      have hnat := Nat.choose_mul_factorial_mul_factorial
        (Nat.le_add_right (m 0) (∑ j : Fin k, m' j))
      rw [Nat.add_sub_cancel_left] at hnat
      have hcast : (((m 0 + ∑ j : Fin k, m' j).choose (m 0) : ℝ) *
          ((m 0).factorial : ℝ) * ((∑ j : Fin k, m' j).factorial : ℝ)) =
          ((m 0 + ∑ j : Fin k, m' j).factorial : ℝ) := by exact_mod_cast hnat
      linarith
    dsimp only [multiOuterInd]
    rw [hsqrt_split]
    change ‖(castPermClassFun (Fin.sum_univ_succ m).symm
        (TauCeti.ClassFunction.outerIndProd (F 0) (multiOuterInd m' F'))).val σ‖ *
        (Real.sqrt ((m 0).factorial : ℝ) * D') ≤ _
    have hmul := mul_le_mul_of_nonneg_right hstep
      (mul_nonneg (Real.sqrt_nonneg ((m 0).factorial : ℝ)) hD'_pos.le)
    exact hmul.trans_eq (by
      have hBg_mul : Bg * D' =
          Real.sqrt ((∑ j : Fin k, m' j).factorial : ℝ) * (∏ j : Fin k, B' j) :=
        div_mul_cancel₀ _ hD'_pos.ne'
      calc Real.sqrt ((m 0 + ∑ j : Fin k, m' j).choose (m 0) : ℝ) * B 0 * Bg *
            (Real.sqrt ((m 0).factorial : ℝ) * D')
          = (Real.sqrt ((m 0 + ∑ j : Fin k, m' j).choose (m 0) : ℝ) *
              (Bg * D') * Real.sqrt ((m 0).factorial : ℝ)) * B 0 := by ring
        _ = (Real.sqrt ((m 0 + ∑ j : Fin k, m' j).choose (m 0) : ℝ) *
              Real.sqrt ((∑ j : Fin k, m' j).factorial : ℝ) * Real.sqrt ((m 0).factorial : ℝ)) *
              (B 0 * ∏ j : Fin k, B' j) := by rw [hBg_mul]; ring
        _ = Real.sqrt ((∑ i : Fin (k + 1), m i).factorial : ℝ) * ∏ i : Fin (k + 1), B i := by
            rw [hchoose_fac, ← Fin.prod_univ_succ])

private lemma prod_sqrt_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, Real.sqrt (f i : ℝ)) = Real.sqrt (∏ i ∈ s, (f i : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Real.sqrt_mul (by positivity)]

private lemma sum_giambelliHookSize {n : ℕ} (μ : n.Partition)
    (w : Equiv.Perm (Fin (ofPartition μ).durfee)) :
    ∑ i : Fin (ofPartition μ).durfee,
      ((ofPartition μ).frobeniusArm i + (ofPartition μ).frobeniusLeg (w i) + 1) = n := by
  let D := ofPartition μ
  let d := D.durfee
  change ∑ i : Fin d, (D.frobeniusArm i + D.frobeniusLeg (w i) + 1) = n
  have hsum1 : ∑ i : Fin d, (D.frobeniusArm i + D.frobeniusLeg (w i) + 1) =
      d + ((∑ i : Fin d, D.frobeniusArm i) + ∑ i : Fin d, D.frobeniusLeg (w i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  have hcomp : ∑ i : Fin d, D.frobeniusLeg (w i) = ∑ j : Fin d, D.frobeniusLeg j :=
    Equiv.sum_comp w fun j : Fin d ↦ D.frobeniusLeg j
  have hcard_D : D.card = n := card_ofPartition μ
  have hfrob := D.card_eq_durfee_add_sum_frobenius
  rw [Finset.sum_add_distrib] at hfrob
  change D.card = d + ((∑ x ∈ Finset.range d, D.frobeniusArm x) +
    ∑ x ∈ Finset.range d, D.frobeniusLeg x) at hfrob
  have h1 := Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ D.frobeniusArm k) d
  have h2 := Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ D.frobeniusLeg k) d
  omega

private noncomputable def giambelliPermClassFun {n : ℕ} (μ : n.Partition)
    (w : Equiv.Perm (Fin (ofPartition μ).durfee)) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
  castPermClassFun (sum_giambelliHookSize μ w)
    (multiOuterInd (fun i ↦ (ofPartition μ).frobeniusArm i + (ofPartition μ).frobeniusLeg (w i) + 1)
      fun i ↦ giambelliHookClassFun ((ofPartition μ).frobeniusArm i)
        ((ofPartition μ).frobeniusLeg (w i)))

private lemma norm_giambelliPermClassFun_mul_sqrt_vandermonde_le {n : ℕ} (μ : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n))
    (w : Equiv.Perm (Fin (ofPartition μ).durfee)) :
    let D := ofPartition μ
    let d := D.durfee
    ‖(giambelliPermClassFun μ w).val σ‖ *
        Real.sqrt ((∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
          (D.frobeniusArm i - D.frobeniusArm j) * (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) ≤
      Real.sqrt (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℝ) *
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
          ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) := by
  intro D d
  let m_w : Fin d → ℕ := fun i ↦ D.frobeniusArm i + D.frobeniusLeg (w i) + 1
  let V_nat : ℕ := ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
    (D.frobeniusArm i - D.frobeniusArm j) * (D.frobeniusLeg i - D.frobeniusLeg j)
  let f_nat : ℕ := Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ)
  let C_fn : Fin d → ℕ := fun i ↦
    (D.frobeniusArm i + D.frobeniusLeg (w i)).choose (D.frobeniusArm i)
  let P_w : ℕ := ∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
    (D.frobeniusArm i + D.frobeniusLeg j + 1)
  let M_fac : ℕ := ∏ i : Fin d, (m_w i).factorial
  let B : Fin d → ℝ := fun i ↦
    hookDerangementPrefactor (min (D.frobeniusArm i) (D.frobeniusLeg (w i))) *
      Real.sqrt (C_fn i : ℝ)
  have hM_pos : 0 < Real.sqrt (M_fac : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _))
  have hmulti : ‖(giambelliPermClassFun μ w).val σ‖ * Real.sqrt (M_fac : ℝ) ≤
      Real.sqrt (n.factorial : ℝ) * ∏ i : Fin d, B i := by
    have hcast := norm_castPermClassFun_derangement_le (sum_giambelliHookSize μ w)
      (multiOuterInd m_w fun i ↦
        giambelliHookClassFun (D.frobeniusArm i) (D.frobeniusLeg (w i)))
      (fun τ hτ ↦ by
        have h := norm_multiOuterInd_derangement_le m_w
          (fun i ↦ giambelliHookClassFun (D.frobeniusArm i) (D.frobeniusLeg (w i))) B
          (fun i ↦ mul_nonneg (le_trans zero_le_one (one_le_hookDerangementPrefactor _))
            (Real.sqrt_nonneg _))
          (fun i ρ hρ ↦ norm_giambelliHookClassFun_derangement_le _ _ hρ) hτ
        have hsum_fac : Real.sqrt ((∑ i : Fin d, m_w i).factorial : ℝ) =
            Real.sqrt (n.factorial : ℝ) := by rw [sum_giambelliHookSize μ w]
        have hM_eq : Real.sqrt (∏ i : Fin d, ((m_w i).factorial : ℝ)) =
            Real.sqrt (M_fac : ℝ) := by dsimp only [M_fac]; rw [Nat.cast_prod]
        rw [hsum_fac, hM_eq] at h
        exact (le_div_iff₀ hM_pos).mpr h) σ hσ
    exact (le_div_iff₀ hM_pos).mp hcast
  have hB_le : ∏ i : Fin d, B i ≤
      (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        Real.sqrt (∏ i : Fin d, C_fn i : ℕ) := by
    dsimp only [B]
    rw [Finset.prod_mul_distrib, prod_sqrt_nat, ← Nat.cast_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hmono : ∏ i : Fin d,
          hookDerangementPrefactor (min (D.frobeniusArm i) (D.frobeniusLeg (w i))) ≤
        ∏ i : Fin d, hookDerangementPrefactor (D.frobeniusLeg (w i)) :=
      Finset.prod_le_prod₀
        (fun _ _ ↦ le_trans zero_le_one (one_le_hookDerangementPrefactor _))
        (fun _ _ ↦ hookDerangementPrefactor_mono (min_le_right _ _))
    refine hmono.trans_eq ?_
    rw [Equiv.prod_comp w fun j : Fin d ↦ hookDerangementPrefactor (D.frobeniusLeg j)]
    exact Fin.prod_univ_eq_prod_range
      (fun k : ℕ ↦ hookDerangementPrefactor (D.frobeniusLeg k)) d
  have hnat_id : n.factorial * (∏ i : Fin d, C_fn i) * V_nat = f_nat * P_w * M_fac := by
    have hM_eq : M_fac = (∏ i : Fin d, (D.frobeniusArm i + D.frobeniusLeg (w i) + 1)) *
        (∏ i : Fin d, C_fn i) *
        (∏ i ∈ Finset.range d, (D.frobeniusArm i).factorial * (D.frobeniusLeg i).factorial) := by
      have hstep : ∀ i : Fin d, (m_w i).factorial =
          (D.frobeniusArm i + D.frobeniusLeg (w i) + 1) * C_fn i *
            ((D.frobeniusArm i).factorial * (D.frobeniusLeg (w i)).factorial) := fun i ↦ by
        dsimp only [m_w, C_fn]
        have hch := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_add_right (D.frobeniusArm i) (D.frobeniusLeg (w i)))
        rw [Nat.add_sub_cancel_left] at hch
        rw [Nat.factorial_succ, ← hch]
        ring
      dsimp only [M_fac]
      simp_rw [hstep, Finset.prod_mul_distrib]
      rw [Equiv.prod_comp w fun j : Fin d ↦ (D.frobeniusLeg j).factorial,
        Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (D.frobeniusArm k).factorial) d,
        Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (D.frobeniusLeg k).factorial) d,
        ← Finset.prod_mul_distrib]
    have hPM : P_w * (∏ i : Fin d, (D.frobeniusArm i + D.frobeniusLeg (w i) + 1)) =
        ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range d,
          (D.frobeniusArm i + D.frobeniusLeg j + 1) := by
      dsimp only [P_w]
      rw [← Finset.prod_mul_distrib]
      have hinner : ∀ i : Fin d,
          (∏ j ∈ Finset.univ.erase (w i), (D.frobeniusArm i + D.frobeniusLeg j + 1)) *
            (D.frobeniusArm i + D.frobeniusLeg (w i) + 1) =
          ∏ j ∈ Finset.range d, (D.frobeniusArm i + D.frobeniusLeg j + 1) := fun i ↦ by
        rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (w i))]
        exact Fin.prod_univ_eq_prod_range
          (fun k : ℕ ↦ D.frobeniusArm i + D.frobeniusLeg k + 1) d
      simp_rw [hinner]
      exact Fin.prod_univ_eq_prod_range
        (fun k : ℕ ↦ ∏ j ∈ Finset.range d, (D.frobeniusArm k + D.frobeniusLeg j + 1)) d
    have hfrob_prod := D.prod_hookLength_mul_prod_frobenius
    have hhlf : f_nat * ∏ c ∈ D.cells, D.hookLength c = n.factorial :=
      TauCeti.finrank_spechtModule_mul_prod_hookLength μ
    calc n.factorial * (∏ i : Fin d, C_fn i) * V_nat
        = (f_nat * ∏ c ∈ D.cells, D.hookLength c) * (∏ i : Fin d, C_fn i) * V_nat := by
          rw [hhlf]
      _ = f_nat * (∏ i : Fin d, C_fn i) * ((∏ c ∈ D.cells, D.hookLength c) * V_nat) := by ring
      _ = f_nat * (∏ i : Fin d, C_fn i) *
            ((∏ i ∈ Finset.range d,
                (D.frobeniusArm i).factorial * (D.frobeniusLeg i).factorial) *
              ∏ i ∈ Finset.range d, ∏ j ∈ Finset.range d,
                (D.frobeniusArm i + D.frobeniusLeg j + 1)) := by
          rw [hfrob_prod]
      _ = f_nat * (∏ i : Fin d, C_fn i) *
            ((∏ i ∈ Finset.range d,
                (D.frobeniusArm i).factorial * (D.frobeniusLeg i).factorial) *
              (P_w * ∏ i : Fin d, (D.frobeniusArm i + D.frobeniusLeg (w i) + 1))) := by
          rw [hPM]
      _ = f_nat * P_w * M_fac := by rw [hM_eq]; ring
  have hsqrt_id : Real.sqrt (n.factorial : ℝ) * Real.sqrt ((∏ i : Fin d, C_fn i : ℕ) : ℝ) *
        Real.sqrt (V_nat : ℝ) =
      Real.sqrt (f_nat : ℝ) * Real.sqrt (P_w : ℝ) * Real.sqrt (M_fac : ℝ) := by
    repeat rw [← Real.sqrt_mul (by positivity)]
    congr 1
    exact_mod_cast hnat_id
  have hineq : (‖(giambelliPermClassFun μ w).val σ‖ * Real.sqrt (V_nat : ℝ)) *
        Real.sqrt (M_fac : ℝ) ≤
      (Real.sqrt (f_nat : ℝ) *
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        Real.sqrt (P_w : ℝ)) * Real.sqrt (M_fac : ℝ) := by
    calc (‖(giambelliPermClassFun μ w).val σ‖ * Real.sqrt (V_nat : ℝ)) * Real.sqrt (M_fac : ℝ)
        = (‖(giambelliPermClassFun μ w).val σ‖ * Real.sqrt (M_fac : ℝ)) *
            Real.sqrt (V_nat : ℝ) := by ring
      _ ≤ (Real.sqrt (n.factorial : ℝ) * ∏ i : Fin d, B i) * Real.sqrt (V_nat : ℝ) :=
          mul_le_mul_of_nonneg_right hmulti (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt (n.factorial : ℝ) *
            ((∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
              Real.sqrt ((∏ i : Fin d, C_fn i : ℕ) : ℝ))) * Real.sqrt (V_nat : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
            (Real.sqrt (n.factorial : ℝ) * Real.sqrt ((∏ i : Fin d, C_fn i : ℕ) : ℝ) *
              Real.sqrt (V_nat : ℝ)) := by ring
      _ = (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
            (Real.sqrt (f_nat : ℝ) * Real.sqrt (P_w : ℝ) * Real.sqrt (M_fac : ℝ)) := by
          rw [hsqrt_id]
      _ = (Real.sqrt (f_nat : ℝ) *
            (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
            Real.sqrt (P_w : ℝ)) * Real.sqrt (M_fac : ℝ) := by ring
  have hres := le_of_mul_le_mul_right hineq hM_pos
  have hP_cast : (P_w : ℝ) = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
      ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ) := by
    dsimp only [P_w]
    simp_rw [Nat.cast_prod]
  rwa [hP_cast] at hres

/-- **Giambelli Derangement Character Bound**: for every $n \in \mathbb{N}$, every partition
$\mu \vdash n$ with Young diagram $D = \mathrm{ofPartition}(\mu)$ of Durfee rank
$d = D.\mathrm{durfee}$, Frobenius arms $a_i = D.\mathrm{frobeniusArm}(i)$, and Frobenius legs
$b_i = D.\mathrm{frobeniusLeg}(i)$, and every derangement
$\sigma \in \mathrm{derangements}(\mathrm{Fin}\,n)$,
$$\lvert \chi^\mu(\sigma) \rvert \sqrt{\prod_{0 \le i < j < d} (a_i - a_j)(b_i - b_j)}
  \le \sqrt{\chi^\mu(1)} \left(\prod_{j=0}^{d-1} \psi(b_j)\right)
    \sum_{w \in \mathfrak{S}_d}
      \sqrt{\prod_{i=0}^{d-1} \prod_{j \ne w(i)} (a_i + b_j + 1)}.$$ -/
theorem abs_spechtChar_derangement_le_giambelli {n : ℕ} (μ : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ derangements (Fin n)) :
    let D := YoungDiagram.ofPartition μ
    let d := D.durfee
    |(TauCeti.spechtChar μ σ : ℝ)| *
        Real.sqrt (∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
          (((D.frobeniusArm i - D.frobeniusArm j) *
            (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ)) ≤
      Real.sqrt (TauCeti.spechtChar μ 1 : ℝ) *
        (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
        ∑ w : Equiv.Perm (Fin d),
          Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
            ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) := by
  intro D d
  obtain ⟨ε, hdet⟩ := exists_sign_diagramSchurPoly_eq_det n ℂ D
  have hschur_eq : TauCeti.schurPoly (Fin n) ℂ μ = TauCeti.diagramSchurPoly n ℂ D := by
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  let rhsCF : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
    (ε : ℤ) • ∑ w : Equiv.Perm (Fin d), (Equiv.Perm.sign w : ℤ) • giambelliPermClassFun μ w
  have hfrob_eq : TauCeti.frobeniusCharacteristicPoly (Fin n)
        (TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ μ).ρ) =
      TauCeti.frobeniusCharacteristicPoly (Fin n) rhsCF := by
    rw [TauCeti.frobeniusCharacteristicPoly_spechtCharacter, hschur_eq, hdet,
      ← Matrix.det_transpose, Matrix.det_apply]
    dsimp only [rhsCF, giambelliPermClassFun]
    rw [map_zsmul, map_sum, zsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Units.smul_def, map_zsmul, frobeniusCharacteristicPoly_castPermClassFun,
      frobeniusCharacteristicPoly_multiOuterInd]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.of_apply, frobeniusCharacteristicPoly_giambelliHookClassFun]
  have hcf_eq : TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ μ).ρ = rhsCF := by
    have hle : n ≤ Fintype.card (Fin n) := by simp
    rw [TauCeti.frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin n) hle,
      TauCeti.frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin n) hle] at hfrob_eq
    exact (TauCeti.frobeniusCharacteristic (Fin n) n hle).injective (Subtype.ext hfrob_eq)
  have hval_eq : ((TauCeti.spechtChar μ σ : ℤ) : ℂ) = evalClassFun σ rhsCF := by
    have happ := congrArg (evalClassFun σ) hcf_eq
    change (TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ μ).ρ).val σ = _ at happ
    rwa [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
      TauCeti.character_spechtModuleℂ_intCast] at happ
  have habs_le_sum : |(TauCeti.spechtChar μ σ : ℝ)| ≤
      ∑ w : Equiv.Perm (Fin d), ‖(giambelliPermClassFun μ w).val σ‖ := by
    have hnorm := congrArg norm hval_eq
    rw [Complex.norm_intCast] at hnorm
    rw [hnorm]
    dsimp only [rhsCF]
    rw [map_zsmul, map_sum, zsmul_eq_mul, norm_mul]
    have hε1 : ‖((ε : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [hε1, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [map_zsmul, zsmul_eq_mul, norm_mul]
    have hw1 : ‖((Equiv.Perm.sign w : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h]
    rw [hw1, one_mul, evalClassFun_apply]
  let V_nat : ℕ := ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
    (D.frobeniusArm i - D.frobeniusArm j) * (D.frobeniusLeg i - D.frobeniusLeg j)
  have hV_cast : (V_nat : ℝ) = ∏ i ∈ Finset.range d, ∏ j ∈ Finset.Ico (i + 1) d,
      (((D.frobeniusArm i - D.frobeniusArm j) *
        (D.frobeniusLeg i - D.frobeniusLeg j) : ℕ) : ℝ) := by
    dsimp only [V_nat]
    simp_rw [Nat.cast_prod]
  let f_nat : ℕ := Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ)
  have hf_eq : (TauCeti.spechtChar μ 1 : ℝ) = (f_nat : ℝ) := by
    rw [TauCeti.spechtChar_one]; rfl
  rw [hf_eq, ← hV_cast]
  calc |(TauCeti.spechtChar μ σ : ℝ)| * Real.sqrt (V_nat : ℝ)
      ≤ (∑ w : Equiv.Perm (Fin d), ‖(giambelliPermClassFun μ w).val σ‖) * Real.sqrt (V_nat : ℝ) :=
        mul_le_mul_of_nonneg_right habs_le_sum (Real.sqrt_nonneg _)
    _ = ∑ w : Equiv.Perm (Fin d), ‖(giambelliPermClassFun μ w).val σ‖ * Real.sqrt (V_nat : ℝ) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ w : Equiv.Perm (Fin d),
          Real.sqrt (f_nat : ℝ) *
            (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
            Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
              ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun w _ ↦ norm_giambelliPermClassFun_mul_sqrt_vandermonde_le μ hσ w
    _ = Real.sqrt (f_nat : ℝ) *
          (∏ j ∈ Finset.range d, hookDerangementPrefactor (D.frobeniusLeg j)) *
          ∑ w : Equiv.Perm (Fin d),
            Real.sqrt (∏ i : Fin d, ∏ j ∈ Finset.univ.erase (w i),
              ((D.frobeniusArm i + D.frobeniusLeg j + 1 : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm

end YoungDiagram
