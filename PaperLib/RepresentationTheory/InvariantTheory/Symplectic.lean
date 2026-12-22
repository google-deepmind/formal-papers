/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Primitive

/-!
# First Fundamental Theorem of Invariant Theory for Symplectic Groups

This module develops the generic symplectic Gram polynomials, the symplectic Gram subalgebra,
and Weyl's First Fundamental Theorem of Invariant Theory for the symplectic group
$\mathrm{Sp}(2m, K)$ acting by left multiplication on rectangular $2m \times d$ matrices over any
characteristic-zero field $K$, proved under standard Lean axioms via symplectic transvections and
Cayley's formal $\Omega$-process.

The real specializations over $\mathbb{R}$ (`Matrix.symplecticGramPoly`,
`Matrix.symplecticGramSubalgebra`, and the algebraic, full Gram functional, and strict
upper-triangular functional forms of the First Fundamental Theorem) are derived directly from the
general theory, together with an explicit two-dimensional sharpness witness showing that the
Euclidean column inner product is not invariant under $\mathrm{Sp}(2, \mathbb{R})$.

## Main definitions

- `PaperLib.Matrix.symplecticGramPoly`, `PaperLib.Matrix.symplecticGramSubalgebra`: generic
  symplectic Gram polynomials `(Xᵀ * Matrix.J (Fin m) R * X) i j` and the $R$-subalgebra they
  generate over any commutative ring $R$.
- `Matrix.symplecticGramPoly`, `Matrix.symplecticGramSubalgebra`: real specializations over
  $\mathbb{R}$.

## Main results

- `PaperLib.Matrix.symplecticGramPoly_swap`, `PaperLib.Matrix.symplecticGramPoly_self`,
  `PaperLib.Matrix.symplecticGramSubalgebra_eq_adjoin_lt`,
  `PaperLib.Matrix.symplecticGramSubalgebra_one_right`: skew-symmetry, strict upper-triangular
  generation, and single-column triviality over any commutative ring $R$.
- `PaperLib.Matrix.mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant`,
  `PaperLib.Matrix.exists_mvPolynomial_symplecticGram_iff`,
  `PaperLib.Matrix.exists_mvPolynomial_symplecticGram_lt_iff`: algebraic, full Gram functional,
  and strict upper-triangular functional forms of Weyl's First Fundamental Theorem for
  $\mathrm{Sp}(2m, K)$ over any characteristic-zero field $K$.
- `Matrix.mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant`,
  `Matrix.exists_mvPolynomial_symplecticGram_iff`,
  `Matrix.exists_mvPolynomial_symplecticGram_lt_iff`,
  `Matrix.exists_euclidean_gram_not_symplecticGroup_invariant`: real specializations and
  $\mathrm{Sp}(2, \mathbb{R})$ Euclidean sharpness witness.

## References

- H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1946.
- R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Graduate Texts in
  Mathematics 255, Springer, 2009. DOI: `10.1007/978-0-387-79852-3`.
- C. Procesi, *Lie Groups: An Approach through Invariants and Representations*, Universitext,
  Springer, 2006. DOI: `10.1007/978-0-387-28929-8`, ISBN: `9780387260402`.
* Edward Pearce-Crump, *Brauer's Group Equivariant Neural Networks*, arXiv:2212.08630 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Generic Symplectic Gram Polynomials and Subalgebra over a Commutative Ring -/

section SymplecticGram

/-- The `(i, j)`-entry of the generic symplectic Gram matrix `Xᵀ * Matrix.J (Fin m) R * X` as a
multivariate polynomial in the entries of a `(Fin m ⊕ Fin m) × Fin d` matrix over `R`. -/
@[expose]
def symplecticGramPoly (R : Type*) [CommRing R] (m d : ℕ) (i j : Fin d) :
    MvPolynomial ((Fin m ⊕ Fin m) × Fin d) R :=
  ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
    MvPolynomial.C (Matrix.J (Fin m) R a b) * MvPolynomial.X (a, i) * MvPolynomial.X (b, j)

/-- Evaluating `PaperLib.Matrix.symplecticGramPoly R m d i j` at the entries of `X` yields
`(Xᵀ * Matrix.J (Fin m) R * X) i j`. -/
@[simp]
theorem eval_symplecticGramPoly {R : Type*} [CommRing R] (m d : ℕ) (i j : Fin d)
    (X : Matrix (Fin m ⊕ Fin m) (Fin d) R) :
    MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2)
        (symplecticGramPoly R m d i j) =
      (Xᵀ * Matrix.J (Fin m) R * X) i j := by
  simp only [symplecticGramPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Block expansion of `PaperLib.Matrix.symplecticGramPoly` as a sum of `2 × 2` determinants over
the `m` hyperbolic row pairs. -/
theorem symplecticGramPoly_eq_sum {R : Type*} [CommRing R] (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly R m d i j =
      ∑ r : Fin m,
        (MvPolynomial.X (Sum.inr r, i) * MvPolynomial.X (Sum.inl r, j) -
          MvPolynomial.X (Sum.inl r, i) * MvPolynomial.X (Sum.inr r, j)) := by
  simp only [symplecticGramPoly, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, map_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∀ a : Fin m, (∑ b : Fin m,
      MvPolynomial.C (-(if a = b then (1 : R) else 0)) *
        MvPolynomial.X (Sum.inl a, i) * MvPolynomial.X (Sum.inr b, j)) =
      -(MvPolynomial.X (Sum.inl a, i) * MvPolynomial.X (Sum.inr a, j)) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
    simp
  have h2 : ∀ a : Fin m, (∑ b : Fin m,
      MvPolynomial.C (if a = b then (1 : R) else 0) *
        MvPolynomial.X (Sum.inr a, i) * MvPolynomial.X (Sum.inl b, j)) =
      MvPolynomial.X (Sum.inr a, i) * MvPolynomial.X (Sum.inl a, j) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (by simp)]
    simp
  simp_rw [h1, h2, ← Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

/-- Skew-symmetry of `PaperLib.Matrix.symplecticGramPoly` in the column indices. -/
theorem symplecticGramPoly_swap {R : Type*} [CommRing R] (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly R m d j i = -symplecticGramPoly R m d i j := by
  simp_rw [symplecticGramPoly_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every diagonal symplectic Gram polynomial vanishes identically. -/
@[simp]
theorem symplecticGramPoly_self {R : Type*} [CommRing R] (m d : ℕ) (i : Fin d) :
    symplecticGramPoly R m d i i = 0 := by
  simp [symplecticGramPoly_eq_sum, mul_comm]

/-- The `R`-subalgebra of `MvPolynomial ((Fin m ⊕ Fin m) × Fin d) R` generated by the generic
symplectic Gram entries `(Xᵀ * Matrix.J (Fin m) R * X) i j`. -/
@[expose]
def symplecticGramSubalgebra (R : Type*) [CommRing R] (m d : ℕ) :
    Subalgebra R (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) R) :=
  Algebra.adjoin R (Set.range fun p : Fin d × Fin d ↦ symplecticGramPoly R m d p.1 p.2)

/-- Every generic symplectic Gram entry belongs to
`PaperLib.Matrix.symplecticGramSubalgebra R m d`. -/
@[simp]
theorem symplecticGramPoly_mem_symplecticGramSubalgebra {R : Type*} [CommRing R]
    (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly R m d i j ∈ symplecticGramSubalgebra R m d :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

/-- The symplectic Gram subalgebra is generated already by the strict upper-triangular entries
`i < j`. -/
theorem symplecticGramSubalgebra_eq_adjoin_lt (R : Type*) [CommRing R] (m d : ℕ) :
    symplecticGramSubalgebra R m d =
      Algebra.adjoin R { q | ∃ i j : Fin d, i < j ∧ q = symplecticGramPoly R m d i j } := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Algebra.subset_adjoin ⟨i, j, hij, rfl⟩
    · simp
    · rw [symplecticGramPoly_swap]
      exact Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨j, i, hji, rfl⟩)
  · rintro _ ⟨i, j, _, rfl⟩
    exact ⟨(i, j), rfl⟩

/-- With a single column (`d = 1`), the skew-symmetric Gram matrix `Xᵀ * Matrix.J (Fin m) R * X`
vanishes identically, so `PaperLib.Matrix.symplecticGramSubalgebra R m 1 = ⊥`. -/
theorem symplecticGramSubalgebra_one_right (R : Type*) [CommRing R] (m : ℕ) :
    symplecticGramSubalgebra R m 1 = ⊥ := by
  rw [eq_bot_iff]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  fin_cases i
  fin_cases j
  simp only [symplecticGramPoly_self]
  exact Subalgebra.zero_mem _

private lemma transpose_mul_J_mul_symplectic {R : Type*} [CommRing R] {m d : ℕ}
    (g : Matrix.symplecticGroup (Fin m) R) (X : Matrix (Fin m ⊕ Fin m) (Fin d) R) :
    ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * X)ᵀ * Matrix.J (Fin m) R *
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * X) =
      Xᵀ * Matrix.J (Fin m) R * X := by
  calc ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * X)ᵀ * Matrix.J (Fin m) R *
        ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * X)
      = Xᵀ * (g.valᵀ * Matrix.J (Fin m) R * g.val) * X := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Xᵀ * Matrix.J (Fin m) R * X := by rw [SymplecticGroup.mem_iff'.mp g.property]

/-- Every polynomial in `PaperLib.Matrix.symplecticGramSubalgebra R m d` evaluates invariantly
under left multiplication by `Matrix.symplecticGroup (Fin m) R`. -/
theorem eval_symplecticGroup_of_mem_symplecticGramSubalgebra {R : Type*} [CommRing R] {m d : ℕ}
    {P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) R}
    (hP : P ∈ symplecticGramSubalgebra R m d)
    (g : Matrix.symplecticGroup (Fin m) R) (X : Matrix (Fin m ⊕ Fin m) (Fin d) R) :
    MvPolynomial.eval
        (fun p : (Fin m ⊕ Fin m) × Fin d ↦
          ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) * X) p.1 p.2) P =
      MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P := by
  refine Algebra.adjoin_induction ?_ (fun _ ↦ by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) hP
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [eval_symplecticGramPoly, eval_symplecticGramPoly, transpose_mul_J_mul_symplectic]

end SymplecticGram

/-! ### 2. First Fundamental Theorem for `Sp(2m, K)` over Characteristic-Zero Fields -/

section SymplecticFFT

open MvPolynomial
open TauCeti (JFin JFin_eq_submatrix GLSymplecticFin)

private abbrev SpIdx (m : ℕ) := Fin m ⊕ Fin m

private abbrev SpMat (K : Type*) (m d : ℕ) := Matrix (SpIdx m) (Fin d) K

private abbrev SpSq (K : Type*) (m : ℕ) := Matrix (SpIdx m) (SpIdx m) K

private abbrev SpPoly (K : Type*) [CommSemiring K] (m d : ℕ) :=
  MvPolynomial (SpIdx m × Fin d) K

private abbrev SpFVec (K : Type*) (m : ℕ) := Fin (m + m) → K

private abbrev SpFSq (K : Type*) (m : ℕ) := Matrix (Fin (m + m)) (Fin (m + m)) K

private abbrev IsSpInv {K : Type*} [CommRing K] {m d : ℕ} (P : SpPoly K m d) : Prop :=
  ∀ (g : Matrix.symplecticGroup (Fin m) K) (X : SpMat K m d),
    MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ ((g : SpSq K m) * X) p.1 p.2) P =
      MvPolynomial.eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) P

private lemma exists_symplecticGroup_last_rows {K : Type*} [Field K] {m : ℕ}
    {u w : SpIdx (m + 1) → K} (huw : u ⬝ᵥ (Matrix.J (Fin (m + 1)) K *ᵥ w) = -1) :
    ∃ g : Matrix.symplecticGroup (Fin (m + 1)) K,
      (∀ c : SpIdx (m + 1), (g : SpSq K (m + 1)) (Sum.inl (Fin.last m)) c = u c) ∧
      (∀ c : SpIdx (m + 1), (g : SpSq K (m + 1)) (Sum.inr (Fin.last m)) c = w c) := by
  let e := (finSumFinEquiv : SpIdx (m + 1) ≃ Fin ((m + 1) + (m + 1)))
  have hreindex : ∀ p q : SpIdx (m + 1) → K,
      (fun k ↦ p (e.symm k)) ⬝ᵥ (JFin (m + 1) K *ᵥ (fun k ↦ q (e.symm k))) =
        p ⬝ᵥ (Matrix.J (Fin (m + 1)) K *ᵥ q) := fun p q ↦ by
    rw [JFin_eq_submatrix]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, e]
    refine Eq.trans (Finset.sum_congr rfl fun _ _ ↦ congrArg _
      (Equiv.sum_comp finSumFinEquiv.symm fun b ↦ Matrix.J (Fin (m + 1)) K _ b * q b)) ?_
    exact Equiv.sum_comp finSumFinEquiv.symm
      (fun a ↦ p a * ∑ b, Matrix.J (Fin (m + 1)) K a b * q b)
  let u' := fun k ↦ u (e.symm k)
  let w' := fun k ↦ w (e.symm k)
  let eL : SpFVec K (m + 1) := Pi.single (e (Sum.inl (Fin.last m))) 1
  let eR : SpFVec K (m + 1) := Pi.single (e (Sum.inr (Fin.last m))) 1
  let pL : SpIdx (m + 1) → K := Pi.single (Sum.inl (Fin.last m)) 1
  let pR : SpIdx (m + 1) → K := Pi.single (Sum.inr (Fin.last m)) 1
  have hu'w' : u' ⬝ᵥ (JFin (m + 1) K *ᵥ w') = -1 := (hreindex u w).trans huw
  have heLeR : eL ⬝ᵥ (JFin (m + 1) K *ᵥ eR) = -1 := by
    rw [show eL = fun k ↦ pL (e.symm k) by ext k; simp [eL, pL, Pi.single_apply, e.symm_apply_eq],
      show eR = fun k ↦ pR (e.symm k) by ext k; simp [eR, pR, Pi.single_apply, e.symm_apply_eq],
      hreindex]
    simp [pL, pR, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.J]
  have heL_ne : eL ≠ 0 := fun h0 ↦ by simpa [eL] using congrFun h0 (e (Sum.inl (Fin.last m)))
  have hu'_ne : u' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dotProduct] at hu'w'
    exact absurd (neg_eq_zero.mp hu'w'.symm) one_ne_zero
  obtain ⟨g₁, hg₁⟩ := GLSymplecticFin.exists_mulVec_eq (m := m + 1) (K := K) heL_ne hu'_ne
  let M₁ : SpFSq K (m + 1) := g₁.val.val
  have hux : u' ⬝ᵥ (JFin (m + 1) K *ᵥ (M₁ *ᵥ eR)) = -1 := by
    rw [← (hg₁ : M₁ *ᵥ eL = u'), dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      GLSymplecticFin.mem_iff'.mp g₁.property]
    exact heLeR
  have hns : ∀ z, u' ⬝ᵥ (JFin (m + 1) K *ᵥ z) = -1 → z ∉ Submodule.span K {u'} := by
    intro z hz hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [Matrix.mulVec_smul, dotProduct_smul, TauCeti.dotProduct_JFin_mulVec_self, smul_zero] at hz
    exact absurd (neg_eq_zero.mp hz.symm) one_ne_zero
  obtain ⟨g₂, hg₂u, hg₂x⟩ :=
    GLSymplecticFin.exists_smul_eq_self_and_smul_eq_of_dotProduct_JFin_mulVec_eq
      (hns (M₁ *ᵥ eR) hux) (hns w' hu'w') (hux.trans hu'w'.symm)
  rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] at hg₂u hg₂x
  let M₁₂ : SpFSq K (m + 1) := (g₂ * g₁).val.val
  let H := M₁₂.submatrix e e
  refine ⟨⟨Hᵀ, SymplecticGroup.transpose_mem
    (TauCeti.submatrix_mem_symplecticGroup (GLSymplecticFin.mem_iff.mp (g₂ * g₁).property))⟩,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · have hMeL : M₁₂ *ᵥ eL = u' := by
      change (_ * M₁) *ᵥ eL = u'
      rw [← Matrix.mulVec_mulVec, hg₁]
      exact hg₂u
    simpa [H, Matrix.transpose_apply, eL, Matrix.mulVec, dotProduct, Pi.single_apply, u'] using
      congrFun hMeL (e c)
  · have hMeR : M₁₂ *ᵥ eR = w' := by
      change (_ * M₁) *ᵥ eR = w'
      rw [← Matrix.mulVec_mulVec]
      exact hg₂x
    simpa [H, Matrix.transpose_apply, eR, Matrix.mulVec, dotProduct, Pi.single_apply, w'] using
      congrFun hMeR (e c)

private def lastScaleSymp (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    Matrix.symplecticGroup (Fin (m + 1)) K :=
  ⟨Matrix.fromBlocks (Matrix.diagonal (Fin.snoc (fun _ : Fin m ↦ (1 : K)) (2 : K))) 0
      0 (Matrix.diagonal (Fin.snoc (fun _ : Fin m ↦ (1 : K)) (2 : K)⁻¹)), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.transpose_zero,
      Matrix.zero_mul, sub_zero]
    ext a b
    by_cases hab : a = b
    · subst hab
      exact Fin.lastCases
        (by simp [Fin.snoc])
        (fun _ ↦ by simp [Fin.snoc]) a
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]⟩

private def liftSymp {R : Type*} [CommRing R] {m : ℕ} (g₀ : Matrix.symplecticGroup (Fin m) R) :
    Matrix.symplecticGroup (Fin (m + 1)) R :=
  let G : SpSq R m := g₀
  let pad1 (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun a b ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ A i j) b) a
  let pad0 (B : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun a b ↦ Fin.lastCases 0 (fun i ↦ Fin.lastCases 0 (fun j ↦ B i j) b) a
  ⟨Matrix.fromBlocks
      (pad1 G.toBlocks₁₁) (pad0 G.toBlocks₁₂) (pad0 G.toBlocks₂₁) (pad1 G.toBlocks₂₂), by
    obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp
      (by rw [Matrix.fromBlocks_toBlocks]; exact g₀.property :
        Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ ∈
          Matrix.symplecticGroup (Fin m) R)
    rw [SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
        simp [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap]
      simpa [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap, mul_comm] using
        congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) h1
    · ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
        simp [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap]
      simpa [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap, mul_comm] using
        congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) h2
    · ext a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap]
      · simp [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap,
          Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      · simp [pad1, pad0, Matrix.mul_apply, Fin.sum_univ_castSucc, Function.swap,
          Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
      · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.lastCases_castSucc, Fin.sum_univ_castSucc, pad1, pad0, Matrix.one_apply,
          Fin.castSucc_inj]
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) h3⟩

private def splitSympRowEquiv (m d : ℕ) :
    (SpIdx (m + 1) × Fin d) ≃ (Fin d ⊕ Fin d) ⊕ (SpIdx m × Fin d) where
  toFun
    | (Sum.inl a, i) => Fin.lastCases (Sum.inl (Sum.inl i)) (fun r ↦ Sum.inr (Sum.inl r, i)) a
    | (Sum.inr a, i) => Fin.lastCases (Sum.inl (Sum.inr i)) (fun r ↦ Sum.inr (Sum.inr r, i)) a
  invFun
    | Sum.inl (Sum.inl i) => (Sum.inl (Fin.last m), i)
    | Sum.inl (Sum.inr i) => (Sum.inr (Fin.last m), i)
    | Sum.inr (Sum.inl r, i) => (Sum.inl (Fin.castSucc r), i)
    | Sum.inr (Sum.inr r, i) => (Sum.inr (Fin.castSucc r), i)
  left_inv
    | (Sum.inl a, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) a
    | (Sum.inr a, _) => Fin.lastCases (by simp) (fun _ ↦ by simp) a
  right_inv
    | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr _)
    | Sum.inr (Sum.inl _, _) | Sum.inr (Sum.inr _, _) => by simp

private lemma coeff_aeval_scalePair {K : Type*} [Field K] (d : ℕ)
    (q : MvPolynomial (Fin d ⊕ Fin d) K) (α : Fin d ⊕ Fin d →₀ ℕ) :
    (aeval (Sum.elim
      (fun i : Fin d ↦ (2 : K) • (X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin d) K))
      (fun i : Fin d ↦ (2 : K)⁻¹ • X (Sum.inr i))) q).coeff α =
      (2 : K) ^ (∑ i : Fin d, α (Sum.inl i)) * ((2 : K)⁻¹) ^ (∑ i : Fin d, α (Sum.inr i)) *
        q.coeff α := by
  classical
  let w : Fin d ⊕ Fin d → K := Sum.elim (fun _ ↦ (2 : K)) (fun _ ↦ (2 : K)⁻¹)
  rw [show Sum.elim
      (fun i : Fin d ↦ (2 : K) • (X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin d) K))
      (fun i : Fin d ↦ (2 : K)⁻¹ • X (Sum.inr i)) = fun x ↦ C (w x) * X x by
    ext x : 1; cases x <;> simp [w, smul_eq_C_mul]]
  conv_lhs => rw [as_sum q]
  rw [map_sum, coeff_sum]
  have hterm : ∀ β : Fin d ⊕ Fin d →₀ ℕ,
      (aeval (fun x ↦ C (w x) * X x) (monomial β (q.coeff β))).coeff α =
        if β = α then (∏ x : Fin d ⊕ Fin d, w x ^ α x) * q.coeff α else 0 := fun β ↦ by
    rw [aeval_monomial, algebraMap_eq]
    have hprod : (β.prod fun x k ↦ (C (w x) * X x) ^ k) =
        C (∏ x : Fin d ⊕ Fin d, w x ^ β x) * monomial β 1 := by
      rw [Finsupp.prod, Finset.prod_congr rfl fun x _ ↦
          show (C (w x) * X x) ^ β x = C (w x ^ β x) * X x ^ β x by rw [mul_pow, map_pow],
        Finset.prod_mul_distrib, ← map_prod, monomial_eq, map_one, one_mul, Finsupp.prod]
      congr 2
      exact Finset.prod_subset (Finset.subset_univ _)
        (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero])
    rw [hprod, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
    by_cases hβα : β = α
    · simp [hβα, mul_comm]
    · simp [hβα, Ne.symm hβα]
  simp_rw [hterm]
  rw [show ∏ x : Fin d ⊕ Fin d, w x ^ α x =
      (2 : K) ^ (∑ i : Fin d, α (Sum.inl i)) * ((2 : K)⁻¹) ^ (∑ i : Fin d, α (Sum.inr i)) by
    rw [Fintype.prod_sum_type]; simp [w, Finset.prod_pow_eq_pow_sum]]
  by_cases hα : α ∈ q.support
  · simp [hα]
  · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr (fun h ↦ absurd h hα),
      notMem_support_iff.mp hα, mul_zero]

private lemma exists_balanced_lists {R : Type*} [CommRing R] {m d : ℕ}
    {α : Fin d ⊕ Fin d →₀ ℕ}
    (hbal : ∑ i : Fin d, α (Sum.inl i) = ∑ i : Fin d, α (Sum.inr i)) :
    ∃ (p : ℕ) (l₁ l₂ : List (Fin d)), l₁.length = p ∧ l₂.length = p ∧
      aeval (Sum.elim (fun i : Fin d ↦ (X (Sum.inl (Fin.last m), i) : SpPoly R (m + 1) d))
        (fun i : Fin d ↦ X (Sum.inr (Fin.last m), i))) (monomial α (1 : R)) =
        (l₁.map fun i ↦ X (Sum.inl (Fin.last m), i)).prod *
          (l₂.map fun j ↦ X (Sum.inr (Fin.last m), j)).prod := by
  classical
  have hgen : ∀ (v : Fin d → SpPoly R (m + 1) d) (e : Fin d → ℕ),
      ∃ l : List (Fin d), l.length = ∑ i : Fin d, e i ∧ ∏ i : Fin d, v i ^ e i = (l.map v).prod :=
    fun v e ↦ by
      suffices hs : ∀ s : Finset (Fin d), ∃ l : List (Fin d),
          l.length = ∑ i ∈ s, e i ∧ ∏ i ∈ s, v i ^ e i = (l.map v).prod from hs Finset.univ
      intro s
      exact Finset.induction_on s ⟨[], by simp, by simp⟩ fun a s ha ⟨l, hlen, hprod⟩ ↦
        ⟨List.replicate (e a) a ++ l, by simp [Finset.sum_insert ha, hlen],
          by simp [Finset.prod_insert ha, List.map_append, List.prod_append, List.map_replicate,
            List.prod_replicate, hprod]⟩
  obtain ⟨l₁, hl₁, hp₁⟩ := hgen (fun i ↦ X (Sum.inl (Fin.last m), i)) (fun i ↦ α (Sum.inl i))
  obtain ⟨l₂, hl₂, hp₂⟩ := hgen (fun j ↦ X (Sum.inr (Fin.last m), j)) (fun j ↦ α (Sum.inr j))
  refine ⟨∑ i : Fin d, α (Sum.inl i), l₁, l₂, hl₁, hl₂.trans hbal.symm, ?_⟩
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod,
    Finset.prod_subset (Finset.subset_univ _)
      (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hp₁, hp₂]

private def sympConj (m : ℕ) : SpIdx (m + 1) ≃ SpIdx (m + 1) :=
  Equiv.sumComm (Fin (m + 1)) (Fin (m + 1))

private def sympSign {R : Type*} [Ring R] {m : ℕ} : SpIdx (m + 1) → R
  | Sum.inl _ => 1
  | Sum.inr _ => -1

@[simp]
private lemma sympSign_mul_self {R : Type*} [Ring R] {m : ℕ} (c : SpIdx (m + 1)) :
    sympSign (R := R) c * sympSign c = 1 := by cases c <;> simp [sympSign]

private def omegaQuad {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R :=
  ∑ c : SpIdx (m + 1), C (sympSign (R := R) c) * (X (Sum.inl c) * X (Sum.inr (sympConj m c)))

private def formalOmega {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R →ₗ[R]
      MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R :=
  ∑ c : SpIdx (m + 1), sympSign (R := R) c •
    ((pderiv (Sum.inl c)).toLinearMap.comp (pderiv (Sum.inr (sympConj m c))).toLinearMap)

private lemma formalOmega_mul {R : Type*} [CommRing R] (m : ℕ)
    (f g : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) :
    formalOmega m (f * g) =
      formalOmega m f * g +
        (∑ c : SpIdx (m + 1), sympSign (R := R) c •
          (pderiv (Sum.inl c) f * pderiv (Sum.inr (sympConj m c)) g +
            pderiv (Sum.inr (sympConj m c)) f * pderiv (Sum.inl c) g)) +
        f * formalOmega m g := by
  simp only [formalOmega, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe, pderiv_mul, map_add,
    smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pderiv_inl_omegaQuad {R : Type*} [CommRing R] (m : ℕ) (c : SpIdx (m + 1)) :
    pderiv (Sum.inl c) (omegaQuad (R := R) m) =
      C (sympSign (R := R) c) * X (Sum.inr (sympConj m c)) := by
  simp only [omegaQuad, map_sum, pderiv_C_mul]
  rw [Finset.sum_eq_single c (fun a _ hac ↦ by
    rw [pderiv_mul, pderiv_X_of_ne (Sum.inl_injective.ne hac), pderiv_X_of_ne (by simp)]; simp)
    (fun hc ↦ absurd (Finset.mem_univ c) hc)]
  rw [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by simp)]; simp

private lemma pderiv_inr_sympConj_omegaQuad {R : Type*} [CommRing R] (m : ℕ) (c : SpIdx (m + 1)) :
    pderiv (Sum.inr (sympConj m c)) (omegaQuad (R := R) m) =
      C (sympSign (R := R) c) * X (Sum.inl c) := by
  simp only [omegaQuad, map_sum, pderiv_C_mul]
  rw [Finset.sum_eq_single c (fun a _ hac ↦ by
    rw [pderiv_mul, pderiv_X_of_ne (Sum.inr_injective.ne ((sympConj m).injective.ne hac)),
      pderiv_X_of_ne (by simp)]; simp) (fun hc ↦ absurd (Finset.mem_univ c) hc)]
  rw [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by simp)]; simp

private lemma formalOmega_omegaQuad_pow {R : Type*} [CommRing R] (m : ℕ) :
    ∀ k : ℕ, formalOmega m ((omegaQuad (R := R) m) ^ (k + 1)) =
      (((k + 1) * (2 * (m + 1) + k) : ℕ) : R) • (omegaQuad (R := R) m) ^ k
  | 0 => by
    rw [pow_one, pow_zero]
    simp only [formalOmega, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
      LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe,
      pderiv_inr_sympConj_omegaQuad, pderiv_C_mul, pderiv_X_self, mul_one, smul_eq_C_mul,
      ← map_mul, sympSign_mul_self, map_one, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, mul_one]
    exact congrArg (C : R → _) (by push_cast; ring)
  | k + 1 => by
    let q := omegaQuad (R := R) m
    change formalOmega m (q ^ (k + 2)) = _
    rw [pow_succ, formalOmega_mul]
    have hq1 : formalOmega m q = ((2 * (m + 1) : ℕ) : R) • 1 := by
      have h0 := formalOmega_omegaQuad_pow (R := R) m 0
      rwa [pow_one, pow_zero, zero_add, one_mul, add_zero] at h0
    have hcross : (∑ c : SpIdx (m + 1), sympSign (R := R) c •
          (pderiv (Sum.inl c) (q ^ (k + 1)) * pderiv (Sum.inr (sympConj m c)) q +
            pderiv (Sum.inr (sympConj m c)) (q ^ (k + 1)) * pderiv (Sum.inl c) q)) =
        ((2 * (k + 1) : ℕ) : R) • q ^ (k + 1) := by
      have hterm : ∀ c : SpIdx (m + 1), sympSign (R := R) c •
          (pderiv (Sum.inl c) (q ^ (k + 1)) * pderiv (Sum.inr (sympConj m c)) q +
            pderiv (Sum.inr (sympConj m c)) (q ^ (k + 1)) * pderiv (Sum.inl c) q) =
          ((2 * (k + 1) : ℕ) : R) • (q ^ k * (C (sympSign (R := R) c) *
            (X (Sum.inl c) * X (Sum.inr (sympConj m c))))) := fun c ↦ by
        rw [pderiv_pow, pderiv_pow, Nat.add_sub_cancel, pderiv_inl_omegaQuad,
          pderiv_inr_sympConj_omegaQuad, smul_eq_C_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
        have hs2 : (C (sympSign (R := R) c) : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) *
            C (sympSign (R := R) c) = 1 := by rw [← map_mul, sympSign_mul_self, map_one]
        push_cast
        linear_combination (2 * ((k : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) + 1) *
          q ^ k * C (sympSign (R := R) c) * X (Sum.inl c) * X (Sum.inr (sympConj m c))) * hs2
      simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum]
      change ((2 * (k + 1) : ℕ) : R) • (q ^ k * q) = _
      rw [← pow_succ]
    rw [formalOmega_omegaQuad_pow m k, hq1, hcross, smul_mul_assoc, ← pow_succ, mul_smul_comm,
      mul_one]
    simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    ring

private lemma formalOmega_iter_omegaQuad_pow {R : Type*} [CommRing R] (m : ℕ) :
    ∀ M : ℕ, (formalOmega m)^[M] ((omegaQuad (R := R) m) ^ M) =
      ((∏ k ∈ Finset.range M, ((k + 1) * (2 * (m + 1) + k)) : ℕ) : R) • 1
  | 0 => by simp
  | M + 1 => by
    have hsmul : ∀ (r : R) (f : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R),
        (formalOmega m)^[M] (r • f) = r • (formalOmega m)^[M] f := fun r f ↦ by
      induction M with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    rw [Function.iterate_succ_apply, formalOmega_omegaQuad_pow, hsmul,
      formalOmega_iter_omegaQuad_pow m M, Finset.prod_range_succ, smul_smul]
    congr 1
    push_cast
    ring

private def linFormSide {R : Type*} [CommRing R] (m d : ℕ) (side : Bool) (i : Fin d) :
    MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) (SpPoly R (m + 1) d) :=
  ∑ c : SpIdx (m + 1), C (X (c, i)) * X (if side then Sum.inr c else Sum.inl c)

private lemma pderiv_linFormSide_same {R : Type*} [CommRing R] (m d : ℕ)
    (c : SpIdx (m + 1)) (i : Fin d) :
    pderiv (Sum.inl c) (linFormSide (R := R) m d false i) = C (X (c, i)) ∧
      pderiv (Sum.inr c) (linFormSide (R := R) m d true i) = C (X (c, i)) := by
  refine ⟨?_, ?_⟩
  · simp only [linFormSide, Bool.false_eq_true, ↓reduceIte, map_sum, pderiv_C_mul]
    rw [Finset.sum_eq_single c (fun a _ hac ↦ by
        rw [pderiv_X_of_ne (Sum.inl_injective.ne hac), mul_zero])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    simp
  · simp only [linFormSide, ↓reduceIte, map_sum, pderiv_C_mul]
    rw [Finset.sum_eq_single c (fun a _ hac ↦ by
        rw [pderiv_X_of_ne (Sum.inr_injective.ne hac), mul_zero])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    simp

private lemma pderiv_prod_linFormSide_other {R : Type*} [CommRing R] (m d : ℕ)
    (c : SpIdx (m + 1)) (l : List (Fin d)) :
    pderiv (Sum.inr c) (l.map (linFormSide (R := R) m d false)).prod = 0 ∧
      pderiv (Sum.inl c) (l.map (linFormSide (R := R) m d true)).prod = 0 :=
  ⟨by induction l with | nil => simp | cons _ _ ih => simp [linFormSide, ih],
   by induction l with | nil => simp | cons _ _ ih => simp [linFormSide, ih]⟩

private lemma euler_prod_linFormSide {R : Type*} [CommRing R] (m d : ℕ) (side : Bool)
    (l : List (Fin d)) :
    ∑ c : SpIdx (m + 1), X (if side then Sum.inr c else Sum.inl c) *
        pderiv (if side then Sum.inr c else Sum.inl c)
          (l.map (linFormSide (R := R) m d side)).prod =
      (l.length : SpPoly R (m + 1) d) • (l.map (linFormSide (R := R) m d side)).prod := by
  induction l with
  | nil => simp
  | cons i ls ih =>
    simp only [List.map_cons, List.prod_cons, pderiv_mul, mul_add, Finset.sum_add_distrib,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hp : ∀ c, pderiv (if side then Sum.inr c else Sum.inl c)
        (linFormSide (R := R) m d side i) = C (X (c, i)) := fun c ↦ by
      cases side
      · exact (pderiv_linFormSide_same m d c i).1
      · exact (pderiv_linFormSide_same m d c i).2
    have h1 : ∑ c, X (if side then Sum.inr c else Sum.inl c) *
        (pderiv (if side then Sum.inr c else Sum.inl c) (linFormSide (R := R) m d side i) *
          (ls.map (linFormSide (R := R) m d side)).prod) =
        linFormSide (R := R) m d side i * (ls.map (linFormSide (R := R) m d side)).prod := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, hp, mul_comm (X _)]
      rfl
    have h2 : ∑ c, X (if side then Sum.inr c else Sum.inl c) * (linFormSide (R := R) m d side i *
        pderiv (if side then Sum.inr c else Sum.inl c)
          (ls.map (linFormSide (R := R) m d side)).prod) =
        (ls.length : SpPoly R (m + 1) d) •
          (linFormSide (R := R) m d side i * (ls.map (linFormSide (R := R) m d side)).prod) := by
      simp_rw [mul_left_comm (X _) (linFormSide (R := R) m d side i), ← Finset.mul_sum, ih,
        Algebra.mul_smul_comm]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_comm _ _)

private lemma formalOmega_prod_linFormUV {K : Type*} [CommRing K] (m d : ℕ)
    (l₁ l₂ : List (Fin d)) :
    formalOmega m ((l₁.map (linFormSide (R := K) m d false)).prod *
        (l₂.map (linFormSide (R := K) m d true)).prod) ∈
      Submodule.span K { f : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) (SpPoly K (m + 1) d) |
        ∃ (b : SpPoly K (m + 1) d) (l₁' l₂' : List (Fin d)),
          b ∈ symplecticGramSubalgebra K (m + 1) d ∧
          l₁'.length = l₁.length - 1 ∧ l₂'.length = l₂.length - 1 ∧
          f = C b * (l₁'.map (linFormSide (R := K) m d false)).prod *
            (l₂'.map (linFormSide (R := K) m d true)).prod } := by
  let R := SpPoly K (m + 1) d
  let W (r₁ r₂ : ℕ) := Submodule.span K { f : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R |
    ∃ (b : R) (l₁' l₂' : List (Fin d)), b ∈ symplecticGramSubalgebra K (m + 1) d ∧
      l₁'.length = r₁ ∧ l₂'.length = r₂ ∧
      f = C b * (l₁'.map (linFormSide (R := K) m d false)).prod *
        (l₂'.map (linFormSide (R := K) m d true)).prod }
  have hW_mul : ∀ {r₁ r₂ : ℕ} (side : Bool) (i : Fin d) {f}, f ∈ W r₁ r₂ →
      linFormSide (R := K) m d side i * f ∈
        W (if side then r₁ else r₁ + 1) (if side then r₂ + 1 else r₂) := fun side i _ hf ↦
    Submodule.span_induction (fun _ ⟨b, l₁', l₂', hb, hl₁, hl₂, hfeq⟩ ↦ hfeq ▸ by
      cases side
      · exact Submodule.subset_span ⟨b, i :: l₁', l₂', hb, by simp [hl₁], hl₂, by simp; ring⟩
      · exact Submodule.subset_span ⟨b, l₁', i :: l₂', hb, hl₁, by simp [hl₂], by simp; ring⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx) hf
  have hsingle : ∀ (i : Fin d) (ls₁ l₂ : List (Fin d)),
      (∑ c : SpIdx (m + 1), sympSign (R := R) c •
        (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
          pderiv (Sum.inr (sympConj m c)) (l₂.map (linFormSide (R := K) m d true)).prod)) *
        (ls₁.map (linFormSide (R := K) m d false)).prod ∈ W ls₁.length (l₂.length - 1) := by
    intro i ls₁ l₂
    induction l₂ with
    | nil => simp
    | cons j ls₂ ih =>
      simp only [List.map_cons, List.prod_cons, pderiv_mul, mul_add, smul_add,
        Finset.sum_add_distrib, add_mul, List.length_cons, Nat.add_sub_cancel]
      refine Submodule.add_mem _ ?_ ?_
      · have hpair : ∑ c : SpIdx (m + 1), sympSign (R := R) c •
            (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
              (pderiv (Sum.inr (sympConj m c)) (linFormSide (R := K) m d true j) *
                (ls₂.map (linFormSide (R := K) m d true)).prod)) =
            C (-symplecticGramPoly K (m + 1) d i j) *
              (ls₂.map (linFormSide (R := K) m d true)).prod := by
          simp_rw [← mul_assoc, smul_eq_C_mul, ← mul_assoc, ← Finset.sum_mul,
            (pderiv_linFormSide_same m d _ i).1, (pderiv_linFormSide_same m d _ j).2]
          congr 1
          rw [Fintype.sum_sum_type]
          simp only [sympSign, sympConj, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
            map_one, one_mul, neg_one_mul, ← map_mul, ← map_sum, ← map_add]
          congr 1
          rw [symplecticGramPoly_eq_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpair, mul_right_comm _ (ls₂.map _).prod]
        exact Submodule.subset_span ⟨-symplecticGramPoly K (m + 1) d i j, ls₁, ls₂,
          (symplecticGramSubalgebra K (m + 1) d).neg_mem
            (symplecticGramPoly_mem_symplecticGramSubalgebra (m + 1) d i j), rfl, rfl, rfl⟩
      · cases ls₂ with
        | nil => simp
        | cons j' ls₂' =>
          have hpull : (∑ c, sympSign (R := R) c •
                (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
                  (linFormSide (R := K) m d true j * pderiv (Sum.inr (sympConj m c))
                    ((j' :: ls₂').map (linFormSide (R := K) m d true)).prod))) *
                (ls₁.map (linFormSide (R := K) m d false)).prod =
              linFormSide (R := K) m d true j * ((∑ c, sympSign (R := R) c •
                (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
                  pderiv (Sum.inr (sympConj m c))
                    ((j' :: ls₂').map (linFormSide (R := K) m d true)).prod)) *
                (ls₁.map (linFormSide (R := K) m d false)).prod) := by
            simp only [smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull, show (j' :: ls₂').length = (j' :: ls₂').length - 1 + 1 by simp]
          exact hW_mul true j ih
  change formalOmega m
    ((l₁.map (linFormSide (R := K) m d false)).prod *
      (l₂.map (linFormSide (R := K) m d true)).prod) ∈ W (l₁.length - 1) (l₂.length - 1)
  rw [formalOmega_mul, show formalOmega m (l₁.map (linFormSide (R := K) m d false)).prod = 0 by
      simp [formalOmega, (pderiv_prod_linFormSide_other (R := K) m d _ l₁).1],
    show formalOmega m (l₂.map (linFormSide (R := K) m d true)).prod = 0 by
      have hkill : ∀ c, pderiv (Sum.inl c)
          (pderiv (Sum.inr (sympConj m c))
            (l₂.map (linFormSide (R := K) m d true)).prod) = 0 := fun c ↦ by
        rw [pderiv_comm, (pderiv_prod_linFormSide_other (R := K) m d c l₂).2, map_zero]
      simp [formalOmega, hkill], zero_mul, mul_zero, zero_add, add_zero]
  simp_rw [(pderiv_prod_linFormSide_other (R := K) m d _ l₁).1,
    (pderiv_prod_linFormSide_other (R := K) m d _ l₂).2, mul_zero, add_zero]
  induction l₁ with
  | nil => simp
  | cons i ls₁ ih =>
    simp only [List.map_cons, List.prod_cons, pderiv_mul, add_mul, smul_add,
      Finset.sum_add_distrib, List.length_cons, Nat.add_sub_cancel]
    refine Submodule.add_mem _ ?_ ?_
    · rw [show (∑ c, sympSign (R := R) c •
            (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
              (ls₁.map (linFormSide (R := K) m d false)).prod *
              pderiv (Sum.inr (sympConj m c)) (l₂.map (linFormSide (R := K) m d true)).prod)) =
          (∑ c, sympSign (R := R) c • (pderiv (Sum.inl c) (linFormSide (R := K) m d false i) *
            pderiv (Sum.inr (sympConj m c)) (l₂.map (linFormSide (R := K) m d true)).prod)) *
            (ls₁.map (linFormSide (R := K) m d false)).prod by
        simp only [smul_eq_C_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact hsingle i ls₁ l₂
    · cases ls₁ with
      | nil => simp
      | cons i' ls₁' =>
        rw [show (∑ c, sympSign (R := R) c •
                (linFormSide (R := K) m d false i * pderiv (Sum.inl c)
                    ((i' :: ls₁').map (linFormSide (R := K) m d false)).prod *
                  pderiv (Sum.inr (sympConj m c))
                    (l₂.map (linFormSide (R := K) m d true)).prod)) =
            linFormSide (R := K) m d false i * (∑ c, sympSign (R := R) c •
              (pderiv (Sum.inl c) ((i' :: ls₁').map (linFormSide (R := K) m d false)).prod *
                pderiv (Sum.inr (sympConj m c))
                  (l₂.map (linFormSide (R := K) m d true)).prod)) by
          simp only [smul_eq_C_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          show (i' :: ls₁').length = (i' :: ls₁').length - 1 + 1 by simp]
        exact hW_mul false i ih

private lemma formalOmega_step {K : Type*} [Field K] [CharZero K] {m d n M : ℕ}
    {P : SpPoly K (m + 1) d} {a : Fin n → SpPoly K (m + 1) d} {p : Fin n → ℕ}
    {l₁ l₂ : Fin n → List (Fin d)}
    (hT : ∀ t : Fin n, a t ∈ symplecticGramSubalgebra K (m + 1) d ∧
      (l₁ t).length = p t ∧ (l₂ t).length = p t ∧ p t ≤ M)
    (hEq : C P * (omegaQuad (R := SpPoly K (m + 1) d) m) ^ M =
      ∑ t : Fin n, C (a t) * (omegaQuad (R := SpPoly K (m + 1) d) m) ^ (M - p t) *
        ((l₁ t).map (linFormSide (R := K) m d false)).prod *
        ((l₂ t).map (linFormSide (R := K) m d true)).prod) :
    P ∈ symplecticGramSubalgebra K (m + 1) d := by
  classical
  let R := SpPoly K (m + 1) d
  let A := symplecticGramSubalgebra K (m + 1) d
  let q := omegaQuad (R := R) m
  let V (s : ℕ) : Submodule K (MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) :=
    Submodule.span K { f | ∃ (b : R) (k r : ℕ) (u₁ u₂ : List (Fin d)), b ∈ A ∧ u₁.length = r ∧
      u₂.length = r ∧ k + r = s ∧ f = C b * q ^ k *
        (u₁.map (linFormSide (R := K) m d false)).prod *
        (u₂.map (linFormSide (R := K) m d true)).prod }
  have homega_V : ∀ {s : ℕ} {f}, f ∈ V (s + 1) → formalOmega m f ∈ V s := fun {s f} hf ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hx) hf
    rintro _ ⟨b, k, r, u₁, u₂, hb, hu₁, hu₂, hkr, rfl⟩
    let UV := (u₁.map (linFormSide (R := K) m d false)).prod *
      (u₂.map (linFormSide (R := K) m d true)).prod
    rw [show C b * q ^ k * (u₁.map (linFormSide (R := K) m d false)).prod *
        (u₂.map (linFormSide (R := K) m d true)).prod = C b * (q ^ k * UV) by ring,
      ← smul_eq_C_mul, map_smul, smul_eq_C_mul, formalOmega_mul, mul_add, mul_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · cases k with
      | zero => simp [formalOmega]
      | succ k' =>
        rw [formalOmega_omegaQuad_pow, smul_mul_assoc, Algebra.mul_smul_comm,
          Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul K]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, k', r, u₁, u₂, hb, hu₁, hu₂,
          by omega, by dsimp [UV]; ring⟩)
    · cases k with
      | zero =>
        rw [pow_zero]
        simp [show ∀ x : SpIdx (m + 1) ⊕ SpIdx (m + 1),
          pderiv x (1 : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) = 0 from
          fun x ↦ by rw [← map_one C, pderiv_C]]
      | succ k' =>
        have hcross : (∑ c : SpIdx (m + 1), sympSign (R := R) c •
            (pderiv (Sum.inl c) (q ^ (k' + 1)) * pderiv (Sum.inr (sympConj m c)) UV +
              pderiv (Sum.inr (sympConj m c)) (q ^ (k' + 1)) * pderiv (Sum.inl c) UV)) =
            (((k' + 1) * (u₁.length + u₂.length) : ℕ) : R) • (q ^ k' * UV) := by
          have hUV_inr : ∀ d₀, pderiv (Sum.inr d₀) UV =
              (u₁.map (linFormSide (R := K) m d false)).prod *
                pderiv (Sum.inr d₀) (u₂.map (linFormSide (R := K) m d true)).prod :=
            fun d₀ ↦ by simp [UV, (pderiv_prod_linFormSide_other (R := K) m d d₀ u₁).1]
          have hUV_inl : ∀ c₀, pderiv (Sum.inl c₀) UV =
              pderiv (Sum.inl c₀) (u₁.map (linFormSide (R := K) m d false)).prod *
                (u₂.map (linFormSide (R := K) m d true)).prod :=
            fun c₀ ↦ by simp [UV, (pderiv_prod_linFormSide_other (R := K) m d c₀ u₂).2, mul_comm]
          have hterm : ∀ c : SpIdx (m + 1), sympSign (R := R) c •
              (pderiv (Sum.inl c) (q ^ (k' + 1)) * pderiv (Sum.inr (sympConj m c)) UV +
                pderiv (Sum.inr (sympConj m c)) (q ^ (k' + 1)) * pderiv (Sum.inl c) UV) =
              ((k' + 1 : ℕ) : R) • (q ^ k' *
                ((u₁.map (linFormSide (R := K) m d false)).prod * (X (Sum.inr (sympConj m c)) *
                    pderiv (Sum.inr (sympConj m c)) (u₂.map (linFormSide (R := K) m d true)).prod) +
                  (X (Sum.inl c) * pderiv (Sum.inl c)
                      (u₁.map (linFormSide (R := K) m d false)).prod) *
                    (u₂.map (linFormSide (R := K) m d true)).prod)) := fun c ↦ by
            rw [pderiv_pow, pderiv_pow, Nat.add_sub_cancel, pderiv_inl_omegaQuad,
              pderiv_inr_sympConj_omegaQuad, hUV_inr, hUV_inl, smul_eq_C_mul,
              Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
            have hs2 : (C (sympSign (R := R) c) :
                MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) * C (sympSign (R := R) c) = 1 := by
              rw [← map_mul, sympSign_mul_self, map_one]
            push_cast
            linear_combination (((k' : MvPolynomial (SpIdx (m + 1) ⊕ SpIdx (m + 1)) R) + 1) *
              q ^ k' * ((u₁.map (linFormSide (R := K) m d false)).prod *
                  X (Sum.inr (sympConj m c)) *
                  pderiv (Sum.inr (sympConj m c)) (u₂.map (linFormSide (R := K) m d true)).prod +
                X (Sum.inl c) * pderiv (Sum.inl c) (u₁.map (linFormSide (R := K) m d false)).prod *
                  (u₂.map (linFormSide (R := K) m d true)).prod)) * hs2
          simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul]
          have hreindex_V : ∑ c : SpIdx (m + 1), X (Sum.inr (sympConj m c)) *
              pderiv (Sum.inr (sympConj m c)) (u₂.map (linFormSide (R := K) m d true)).prod =
              ∑ d₀ : SpIdx (m + 1), X (Sum.inr d₀) *
                pderiv (Sum.inr d₀) (u₂.map (linFormSide (R := K) m d true)).prod :=
            Equiv.sum_comp (sympConj m) fun d₀ ↦ X (Sum.inr d₀) *
              pderiv (Sum.inr d₀) (u₂.map (linFormSide (R := K) m d true)).prod
          have heU := euler_prod_linFormSide (R := K) m d false u₁
          have heV := euler_prod_linFormSide (R := K) m d true u₂
          simp only [Bool.false_eq_true, ↓reduceIte] at heU heV
          rw [hreindex_V, heV, heU]
          simp only [UV, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
          push_cast
          ring
        rw [hcross, Algebra.mul_smul_comm, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul K]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, k', r, u₁, u₂, hb, hu₁, hu₂,
          by omega, by dsimp [UV]; ring⟩)
    · cases r with
      | zero =>
        obtain rfl := List.eq_nil_of_length_eq_zero hu₁
        obtain rfl := List.eq_nil_of_length_eq_zero hu₂
        simp [UV, formalOmega]
      | succ r' =>
        rw [← mul_assoc]
        exact Submodule.span_induction
          (fun _ ⟨b', u₁', u₂', hb', hl₁', hl₂', hfeq⟩ ↦ hfeq ▸ Submodule.subset_span
            ⟨b * b', k, r', u₁', u₂', A.mul_mem hb hb', by omega, by omega, by omega,
              by rw [map_mul]; ring⟩)
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun _ _ _ hx ↦ by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ hx)
          (formalOmega_prod_linFormUV (K := K) m d u₁ u₂)
  have homega_iter : ∀ {s : ℕ} {f}, f ∈ V s → (formalOmega m)^[s] f ∈ V 0 := fun {s} ↦ by
    induction s with
    | zero => exact id
    | succ s ih => exact fun hf ↦ by rw [Function.iterate_succ_apply]; exact ih (homega_V hf)
  have hV0_const : ∀ {f}, f ∈ V 0 → constantCoeff f ∈ A := fun hf ↦
    Submodule.span_induction
      (by rintro _ ⟨b, k, r, u₁, u₂, hb, hu₁, hu₂, hkr, rfl⟩
          have hk0 : k = 0 := by omega
          have hr0 : r = 0 := by omega
          subst hk0; subst hr0
          obtain rfl := List.eq_nil_of_length_eq_zero hu₁
          obtain rfl := List.eq_nil_of_length_eq_zero hu₂
          simpa using hb)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact A.add_mem hx hy)
      (fun c _ _ hx ↦ by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K R,
          algebraMap_eq, constantCoeff_C, ← Algebra.smul_def]
        exact A.smul_mem hx c) hf
  have hiter_C : ∀ s : ℕ, (formalOmega m)^[s] (C P * q ^ M) = C P * (formalOmega m)^[s] (q ^ M) :=
    fun s ↦ by
      induction s with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  have hLHS : (formalOmega m)^[M] (C P * q ^ M) ∈ V 0 := by
    rw [hEq]
    exact homega_iter (Submodule.sum_mem _ fun t _ ↦
      Submodule.subset_span ⟨a t, M - p t, p t, l₁ t, l₂ t, (hT t).1, (hT t).2.1,
        (hT t).2.2.1, Nat.sub_add_cancel (hT t).2.2.2, rfl⟩)
  rw [hiter_C M, formalOmega_iter_omegaQuad_pow] at hLHS
  let cNat : ℕ := ∏ k ∈ Finset.range M, ((k + 1) * (2 * (m + 1) + k))
  have hc_ne : (cNat : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ by positivity).ne'
  have hconst : (cNat : K) • P ∈ A := by
    have hval := hV0_const hLHS
    rw [mul_smul_comm, mul_one, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_C] at hval
    simpa only [cNat, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hval
  rw [← inv_smul_smul₀ hc_ne P]
  exact A.smul_mem hconst _

private lemma mem_balSpan_of_ih {K : Type*} [Field K] [CharZero K] {m d : ℕ}
    (ih : ∀ Q : SpPoly K m d, IsSpInv Q → Q ∈ symplecticGramSubalgebra K m d)
    {P : SpPoly K (m + 1) d} (hinv : IsSpInv P) :
    P ∈ Submodule.span K { f : SpPoly K (m + 1) d |
      ∃ (a : SpPoly K (m + 1) d) (p : ℕ) (l₁ l₂ : List (Fin d)),
        a ∈ symplecticGramSubalgebra K (m + 1) d ∧ l₁.length = p ∧ l₂.length = p ∧
        f = a * (l₁.map fun i ↦ X (Sum.inl (Fin.last m), i)).prod *
          (l₂.map fun j ↦ X (Sum.inr (Fin.last m), j)).prod } := by
  classical
  let e : SpPoly K (m + 1) d ≃ₐ[K] MvPolynomial (Fin d ⊕ Fin d) (SpPoly K m d) :=
    (renameEquiv K (splitSympRowEquiv m d)).trans (sumAlgEquiv K (Fin d ⊕ Fin d) (SpIdx m × Fin d))
  let joinMat : SpMat K m d → (Fin d ⊕ Fin d → K) → SpMat K (m + 1) d := fun Y r ↦
    Matrix.of fun x i ↦ match x with
      | Sum.inl a => Fin.lastCases (r (Sum.inl i)) (fun k ↦ Y (Sum.inl k) i) a
      | Sum.inr a => Fin.lastCases (r (Sum.inr i)) (fun k ↦ Y (Sum.inr k) i) a
  have he_eval : ∀ Y r Q, eval (fun p ↦ joinMat Y r p.1 p.2) Q =
      eval r (MvPolynomial.map (eval fun p ↦ Y p.1 p.2) (e Q)) := fun Y r Q ↦ by
    have hφ : aeval (fun p ↦ joinMat Y r p.1 p.2) =
        (aeval r).comp ((mapAlgHom (aeval fun p ↦ Y p.1 p.2)).comp e.toAlgHom) := by
      apply algHom_ext
      rintro ⟨a | a, i⟩ <;>
        exact Fin.lastCases (by simp [e, splitSympRowEquiv, joinMat])
          (fun _ ↦ by simp [e, splitSympRowEquiv, joinMat]) a
    simpa [aeval_def] using AlgHom.congr_fun hφ Q
  have hbal : ∀ α ∈ (e P).support, ∑ i : Fin d, α (Sum.inl i) = ∑ i : Fin d, α (Sum.inr i) :=
    fun α hα ↦ by
      by_contra hne
      refine (mem_support_iff.mp hα) (MvPolynomial.funext fun y ↦ ?_)
      let Y : SpMat K m d := Matrix.of fun a i ↦ y (a, i)
      let scaleSub : Fin d ⊕ Fin d → MvPolynomial (Fin d ⊕ Fin d) K :=
        Sum.elim (fun i ↦ (2 : K) • X (Sum.inl i)) (fun i ↦ (2 : K)⁻¹ • X (Sum.inr i))
      have hpoly : aeval scaleSub (MvPolynomial.map (eval fun p ↦ Y p.1 p.2) (e P)) =
          MvPolynomial.map (eval fun p ↦ Y p.1 p.2) (e P) := by
        apply MvPolynomial.funext
        intro r
        let rS : Fin d ⊕ Fin d → K :=
          Sum.elim (fun i ↦ 2 * r (Sum.inl i)) (fun i ↦ (2 : K)⁻¹ * r (Sum.inr i))
        have hscale : (lastScaleSymp K m : SpSq K (m + 1)) * joinMat Y r = joinMat Y rS := by
          ext x i
          rcases x with a | a <;>
            exact Fin.lastCases (by simp [lastScaleSymp, joinMat, rS, Fin.snoc])
              (fun _ ↦ by simp [lastScaleSymp, joinMat, rS, Fin.snoc]) a
        have h1 := hinv (lastScaleSymp K m) (joinMat Y r)
        rw [hscale, he_eval, he_eval] at h1
        have hc : (aeval r).comp (aeval scaleSub) = aeval rS := by
          apply algHom_ext
          rintro (i | i) <;> simp [scaleSub, rS]
        change aeval r _ = _
        rw [← AlgHom.comp_apply, hc]
        simpa [aeval_def] using h1
      have hEq := congrArg (fun q : MvPolynomial (Fin d ⊕ Fin d) K ↦ q.coeff α) hpoly
      rw [coeff_aeval_scalePair, coeff_map, show (fun p : SpIdx m × Fin d ↦ Y p.1 p.2) = y from rfl]
        at hEq
      by_cases hval : eval y ((e P).coeff α) = 0
      · exact hval
      · exfalso
        apply hne
        have hmul1 : (2 : K) ^ (∑ i : Fin d, α (Sum.inl i)) *
            ((2 : K)⁻¹) ^ (∑ i : Fin d, α (Sum.inr i)) = 1 :=
          mul_right_cancel₀ hval (by simpa using hEq)
        have hpow_eq : (2 : K) ^ (∑ i : Fin d, α (Sum.inl i)) =
            (2 : K) ^ (∑ i : Fin d, α (Sum.inr i)) := by
          calc _ = (2 : K) ^ (∑ i : Fin d, α (Sum.inl i)) *
                (((2 : K)⁻¹ ^ (∑ i : Fin d, α (Sum.inr i))) *
                  (2 : K) ^ (∑ i : Fin d, α (Sum.inr i))) := by
                rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_pow, mul_one]
            _ = _ := by rw [← mul_assoc, hmul1, one_mul]
        have hcast : ((2 ^ (∑ i : Fin d, α (Sum.inl i)) : ℕ) : K) =
            ((2 ^ (∑ i : Fin d, α (Sum.inr i)) : ℕ) : K) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow_eq
        exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.cast_injective hcast)
  have hcoeff_mem : ∀ α ∈ (e P).support, (e P).coeff α ∈ symplecticGramSubalgebra K m d :=
    fun α _ ↦ ih ((e P).coeff α) fun g₀ Y ↦ by
      have hpoly : MvPolynomial.map (eval fun p ↦ ((g₀ : SpSq K m) * Y) p.1 p.2) (e P) =
          MvPolynomial.map (eval fun p ↦ Y p.1 p.2) (e P) := by
        apply MvPolynomial.funext
        intro r
        have hlift : (liftSymp g₀ : SpSq K (m + 1)) * joinMat Y r =
            joinMat ((g₀ : SpSq K m) * Y) r := by
          ext x i
          rcases x with a | a
          · refine Fin.lastCases ?_ (fun _ ↦ ?_) a <;>
              simp [liftSymp, joinMat, Matrix.mul_apply, Fintype.sum_sum_type,
                Fin.sum_univ_castSucc, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
          · refine Fin.lastCases ?_ (fun _ ↦ ?_) a <;>
              simp [liftSymp, joinMat, Matrix.mul_apply, Fintype.sum_sum_type,
                Fin.sum_univ_castSucc, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
        have h1 := hinv (liftSymp g₀) (joinMat Y r)
        rwa [hlift, he_eval, he_eval] at h1
      simpa only [coeff_map] using
        congrArg (fun q : MvPolynomial (Fin d ⊕ Fin d) K ↦ q.coeff α) hpoly
  let liftIdx : SpIdx m → SpIdx (m + 1)
    | Sum.inl k => Sum.inl (Fin.castSucc k)
    | Sum.inr k => Sum.inr (Fin.castSucc k)
  let liftTop : SpPoly K m d →ₐ[K] SpPoly K (m + 1) d := rename fun p ↦ (liftIdx p.1, p.2)
  have he_symm_C : ∀ Q, e.symm (C Q) = liftTop Q := by
    have hhom : e.symm.toAlgHom.comp ({ toRingHom := C, commutes' := fun _ ↦ rfl } :
        SpPoly K m d →ₐ[K] MvPolynomial (Fin d ⊕ Fin d) (SpPoly K m d)) = liftTop := by
      apply algHom_ext
      rintro ⟨k | k, i⟩ <;> apply e.injective <;>
      · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
        simp only [e, liftTop, liftIdx, splitSympRowEquiv, Equiv.coe_fn_mk, AlgEquiv.trans_apply,
          renameEquiv_apply, rename_X, Fin.lastCases_castSucc, sumAlgEquiv_X_inr]
        rfl
    exact AlgHom.congr_fun hhom
  let balSpan := Submodule.span K { f : SpPoly K (m + 1) d |
    ∃ (a : SpPoly K (m + 1) d) (p : ℕ) (l₁ l₂ : List (Fin d)),
      a ∈ symplecticGramSubalgebra K (m + 1) d ∧ l₁.length = p ∧ l₂.length = p ∧
      f = a * (l₁.map fun i ↦ X (Sum.inl (Fin.last m), i)).prod *
        (l₂.map fun j ↦ X (Sum.inr (Fin.last m), j)).prod }
  have hbal_mul : ∀ {f g}, f ∈ balSpan → g ∈ balSpan → f * g ∈ balSpan := fun hf hg ↦
    Submodule.span_induction
      (by rintro _ ⟨a₁, p₁, l₁₁, l₁₂, ha₁, hl₁₁, hl₁₂, rfl⟩
          exact Submodule.span_induction
            (by rintro _ ⟨a₂, p₂, l₂₁, l₂₂, ha₂, hl₂₁, hl₂₂, rfl⟩
                exact Submodule.subset_span ⟨a₁ * a₂, p₁ + p₂, l₁₁ ++ l₂₁, l₁₂ ++ l₂₂,
                  (symplecticGramSubalgebra K (m + 1) d).mul_mem ha₁ ha₂, by simp [hl₁₁, hl₂₁],
                  by simp [hl₁₂, hl₂₂], by simp only [List.map_append, List.prod_append]; ring⟩)
            (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
            (fun _ _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx) hg)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx) hf
  have hlift_bal : ∀ {Q}, Q ∈ symplecticGramSubalgebra K m d → liftTop Q ∈ balSpan := fun hQ ↦ by
    refine Algebra.adjoin_induction
      (by rintro _ ⟨⟨i, j⟩, rfl⟩
          rw [show liftTop (symplecticGramPoly K m d i j) = symplecticGramPoly K (m + 1) d i j +
              (-1) * X (Sum.inl (Fin.last m), j) * X (Sum.inr (Fin.last m), i) +
              1 * X (Sum.inl (Fin.last m), i) * X (Sum.inr (Fin.last m), j) by
            simp only [liftTop, liftIdx, symplecticGramPoly_eq_sum, Fin.sum_univ_castSucc, map_sum,
              map_sub, map_mul, rename_X]
            ring]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.subset_span ⟨symplecticGramPoly K (m + 1) d i j, 0, [], [],
              symplecticGramPoly_mem_symplecticGramSubalgebra (m + 1) d i j, rfl, rfl, by simp⟩)
            (Submodule.subset_span ⟨-1, 1, [j], [i],
              (symplecticGramSubalgebra K (m + 1) d).neg_mem
                (symplecticGramSubalgebra K (m + 1) d).one_mem,
              by simp, by simp, by simp⟩))
            (Submodule.subset_span ⟨1, 1, [i], [j],
              (symplecticGramSubalgebra K (m + 1) d).one_mem, by simp, by simp, by simp⟩))
      (fun r ↦ by
        rw [AlgHom.commutes]
        exact Submodule.subset_span ⟨algebraMap K _ r, 0, [], [],
          (symplecticGramSubalgebra K (m + 1) d).algebraMap_mem r, rfl, rfl, by simp⟩)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact hbal_mul hx hy) hQ
  let lastSub : Fin d ⊕ Fin d → SpPoly K (m + 1) d :=
    Sum.elim (fun i ↦ X (Sum.inl (Fin.last m), i)) (fun i ↦ X (Sum.inr (Fin.last m), i))
  have hsum : P = ∑ α ∈ (e P).support, liftTop ((e P).coeff α) *
      aeval lastSub (monomial α (1 : K)) := by
    conv_lhs => rw [← e.symm_apply_apply P, as_sum (e P), map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show monomial α ((e P).coeff α) = C ((e P).coeff α) * monomial α 1 by
      rw [C_mul_monomial, mul_one], map_mul, he_symm_C]
    congr 1
    have haeval : e.symm.toAlgHom.comp (mapAlgHom (Algebra.ofId K _)) = aeval lastSub := by
      apply algHom_ext
      rintro (i | i)
      · simp [lastSub, show e.symm (X (Sum.inl i)) = X (Sum.inl (Fin.last m), i) from
          e.injective (by simp [e, splitSympRowEquiv])]
      · simp [lastSub, show e.symm (X (Sum.inr i)) = X (Sum.inr (Fin.last m), i) from
          e.injective (by simp [e, splitSympRowEquiv])]
    simpa using AlgHom.congr_fun haeval (monomial α (1 : K))
  rw [hsum]
  refine Submodule.sum_mem _ fun α hα ↦ hbal_mul (hlift_bal (hcoeff_mem α hα)) ?_
  obtain ⟨p, l₁, l₂, hl₁, hl₂, hl⟩ := exists_balanced_lists (R := K) (m := m) (hbal α hα)
  rw [hl]
  exact Submodule.subset_span
    ⟨1, p, l₁, l₂, (symplecticGramSubalgebra K (m + 1) d).one_mem, hl₁, hl₂, by simp⟩

private lemma mem_symplecticGramSubalgebra_of_symplecticGroup_invariant
    {K : Type*} [Field K] [CharZero K] (m d : ℕ) :
    ∀ P : SpPoly K m d, IsSpInv P → P ∈ symplecticGramSubalgebra K m d := by
  induction m with
  | zero =>
    intro P _
    have hEmpty : Subsingleton ((SpIdx 0 × Fin d) →₀ ℕ) :=
      ⟨fun f g ↦ Finsupp.ext fun p ↦ by rcases p.1 with r | r <;> exact Fin.elim0 r⟩
    have hP : P = C (P.coeff 0) := by
      conv_lhs => rw [as_sum P]
      by_cases h0 : (0 : (SpIdx 0 × Fin d) →₀ ℕ) ∈ P.support
      · rw [Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb)
          (fun h ↦ absurd h0 h)]
        simp [monomial_zero']
      · rw [notMem_support_iff.mp h0, map_zero]
        exact Finset.sum_eq_zero fun b hb ↦ absurd (Subsingleton.elim b 0 ▸ hb) h0
    rw [hP, ← algebraMap_eq]
    exact (symplecticGramSubalgebra K 0 d).algebraMap_mem _
  | succ m ih =>
    classical
    intro P hinv
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp (mem_balSpan_of_ih ih hinv)
    choose a0 p l₁ l₂ ha0 hl₁ hl₂ hgeq using fun t : Fin n ↦ (g t).property
    let a : Fin n → SpPoly K (m + 1) d := fun t ↦ c t • a0 t
    have hP_repr : P = ∑ t : Fin n, a t *
        ((l₁ t).map fun i ↦ X (Sum.inl (Fin.last m), i)).prod *
        ((l₂ t).map fun j ↦ X (Sum.inr (Fin.last m), j)).prod := by
      rw [← hg]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [a, hgeq, smul_mul_assoc]
    let N : ℕ := Finset.univ.sup p
    let M : ℕ := N + 1
    refine formalOmega_step (a := a) (p := p) (l₁ := l₁) (l₂ := l₂) (M := M)
      (fun t ↦ ⟨(symplecticGramSubalgebra K (m + 1) d).smul_mem (ha0 t) _, hl₁ t, hl₂ t,
        Nat.le_succ_of_le (Finset.le_sup (f := p) (Finset.mem_univ t))⟩) ?_
    apply MvPolynomial.ext
    intro β
    apply MvPolynomial.funext
    intro x
    let X₀ : SpMat K (m + 1) d := Matrix.of fun c₀ i ↦ x (c₀, i)
    let evX : SpPoly K (m + 1) d →+* K := eval fun q ↦ X₀ q.1 q.2
    have hpoly_uv : MvPolynomial.map evX (C P * (omegaQuad (R := _) m) ^ M) =
        MvPolynomial.map evX (∑ t : Fin n, C (a t) *
          (omegaQuad (R := SpPoly K (m + 1) d) m) ^ (M - p t) *
          ((l₁ t).map (linFormSide (R := K) m d false)).prod *
          ((l₂ t).map (linFormSide (R := K) m d true)).prod) := by
      apply MvPolynomial.funext
      intro uv
      let u := fun c₀ ↦ uv (Sum.inl c₀)
      let v := fun c₀ ↦ uv (Sum.inr c₀)
      let s : K := ∑ c₀ : SpIdx (m + 1), sympSign (R := K) c₀ * (u c₀ * v (sympConj m c₀))
      have heval_q : eval uv (MvPolynomial.map evX (omegaQuad (R := _) m)) = s := by
        simp [omegaQuad, s, u, v, sympSign]
      have heval_U : ∀ ls : List (Fin d),
          eval uv (MvPolynomial.map evX (ls.map (linFormSide (R := K) m d false)).prod) =
            (ls.map fun i ↦ ∑ c₀, X₀ c₀ i * u c₀).prod := fun ls ↦ by
        induction ls with | nil => simp | cons _ _ ih_l => simp [ih_l, linFormSide, evX, u]
      have heval_V : ∀ ls : List (Fin d),
          eval uv (MvPolynomial.map evX (ls.map (linFormSide (R := K) m d true)).prod) =
            (ls.map fun j ↦ ∑ c₀, X₀ c₀ j * v c₀).prod := fun ls ↦ by
        induction ls with | nil => simp | cons _ _ ih_l => simp [ih_l, linFormSide, evX, v]
      simp only [map_mul, map_pow, map_sum, map_C, eval_C, heval_q, heval_U, heval_V]
      by_cases hs : s = 0
      · rw [hs, zero_pow (Nat.succ_ne_zero N), mul_zero]
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hle : p t ≤ N := Finset.le_sup (f := p) (Finset.mem_univ t)
        simp [zero_pow (show M - p t ≠ 0 by dsimp [M]; omega)]
      · let w : SpIdx (m + 1) → K := s⁻¹ • v
        have huw : u ⬝ᵥ (Matrix.J (Fin (m + 1)) K *ᵥ w) = -1 := by
          have huv_J : u ⬝ᵥ (Matrix.J (Fin (m + 1)) K *ᵥ v) = -s := by
            simp only [Matrix.mulVec, dotProduct, Matrix.J, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
              zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul, s,
              sympSign, sympConj, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
            ring
          rw [show w = s⁻¹ • v from rfl, Matrix.mulVec_smul, dotProduct_smul, huv_J, smul_eq_mul,
            mul_neg, inv_mul_cancel₀ hs]
        obtain ⟨gSymp, hgL, hgR⟩ := exists_symplecticGroup_last_rows huw
        let G : SpSq K (m + 1) := gSymp
        rw [show evX P = eval (fun q ↦ (G * X₀) q.1 q.2) P from (hinv gSymp X₀).symm,
          hP_repr, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_mul, map_mul, eval_symplecticGroup_of_mem_symplecticGramSubalgebra
          ((symplecticGramSubalgebra K (m + 1) d).smul_mem (ha0 t) _) gSymp X₀]
        have hstepU : ∀ ls : List (Fin d), eval (fun q ↦ (G * X₀) q.1 q.2)
            (ls.map fun i ↦ X (Sum.inl (Fin.last m), i)).prod =
            (ls.map fun i ↦ ∑ c₀, X₀ c₀ i * u c₀).prod := fun ls ↦ by
          induction ls with
          | nil => simp
          | cons i ls ih_l =>
            rw [List.map_cons, List.prod_cons, map_mul, ih_l, eval_X, Matrix.mul_apply,
              List.map_cons, List.prod_cons]
            simp only [G, hgL, mul_comm (u _)]
        have hstepV : ∀ ls : List (Fin d), eval (fun q ↦ (G * X₀) q.1 q.2)
            (ls.map fun j ↦ X (Sum.inr (Fin.last m), j)).prod =
            (s⁻¹) ^ ls.length * (ls.map fun j ↦ ∑ c₀, X₀ c₀ j * v c₀).prod := fun ls ↦ by
          induction ls with
          | nil => simp
          | cons j ls ih_l =>
            rw [List.map_cons, List.prod_cons, map_mul, ih_l, eval_X, List.length_cons,
              Matrix.mul_apply]
            simp only [G, hgR, w, Pi.smul_apply, smul_eq_mul]
            rw [show ∑ c₀, s⁻¹ * v c₀ * X₀ c₀ j = s⁻¹ * ∑ c₀, X₀ c₀ j * v c₀ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              List.map_cons, List.prod_cons, pow_succ]
            ring
        rw [hstepU (l₁ t), hstepV (l₂ t), hl₂ t]
        have hle : p t ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := p) (Finset.mem_univ t))
        have hspow : s⁻¹ ^ p t * s ^ M = s ^ (M - p t) := by
          conv_lhs => rw [(Nat.add_sub_cancel' hle).symm]
          rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
        linear_combination evX (a t) * ((l₁ t).map fun i ↦ ∑ c₀, X₀ c₀ i * u c₀).prod *
          ((l₂ t).map fun j ↦ ∑ c₀, X₀ c₀ j * v c₀).prod * hspow
    simpa only [coeff_map, evX, show (fun q : SpIdx (m + 1) × Fin d ↦ X₀ q.1 q.2) = x from rfl]
      using congrArg (fun f : MvPolynomial _ K ↦ f.coeff β) hpoly_uv

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, K)` (algebraic form)**: over any
characteristic-zero field `K`, a polynomial `P` in the entries of `Matrix (Fin m ⊕ Fin m) (Fin d) K`
belongs to `PaperLib.Matrix.symplecticGramSubalgebra K m d` if and only if its evaluation is
invariant under left multiplication by `Matrix.symplecticGroup (Fin m) K`. -/
theorem mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant
    {K : Type*} [Field K] [CharZero K] (m d : ℕ)
    (P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) K) :
    P ∈ symplecticGramSubalgebra K m d ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) K) (X : Matrix (Fin m ⊕ Fin m) (Fin d) K),
        MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦
            ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) * X) p.1 p.2) P =
          MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P :=
  ⟨fun hP g X ↦ eval_symplecticGroup_of_mem_symplecticGramSubalgebra hP g X,
    mem_symplecticGramSubalgebra_of_symplecticGroup_invariant m d P⟩

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, K)` (function form)**: over any
characteristic-zero field `K`, a function `F : Matrix (Fin m ⊕ Fin m) (Fin d) K → K` is a
polynomial in the entries of `Xᵀ * Matrix.J (Fin m) K * X` if and only if it is a polynomial
function invariant under left multiplication by `Matrix.symplecticGroup (Fin m) K`. -/
theorem exists_mvPolynomial_symplecticGram_iff {K : Type*} [Field K] [CharZero K] (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) K → K) :
    (∃ Q : MvPolynomial (Fin d × Fin d) K,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) K,
        F X = MvPolynomial.eval
          (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) K,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) K,
        F X = MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) K) (X : Matrix (Fin m ⊕ Fin m) (Fin d) K),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) * X) = F X) := by
  have heval_comp (X : SpMat K m d) (Q : MvPolynomial (Fin d × Fin d) K) :
      eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2)
          (aeval (fun p : Fin d × Fin d ↦ symplecticGramPoly K m d p.1 p.2) Q) =
        eval (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2) Q := by
    have hcomp : (aeval (fun p : SpIdx m × Fin d ↦ X p.1 p.2)).comp
        (aeval (fun p : Fin d × Fin d ↦ symplecticGramPoly K m d p.1 p.2)) =
        aeval (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) K * X) p.1 p.2) := by
      apply algHom_ext
      rintro ⟨i, j⟩
      simp [aeval_def]
    simpa [aeval_def] using AlgHom.congr_fun hcomp Q
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨⟨_, fun X ↦ (hQ X).trans (heval_comp X Q).symm⟩, fun g X ↦ ?_⟩, ?_⟩
  · rw [hQ, hQ, transpose_mul_J_mul_symplectic]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hP_mem : P ∈ symplecticGramSubalgebra K m d :=
      (mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant m d P).mpr fun g X ↦ by
        rw [← hP, ← hP, hinv]
    rw [symplecticGramSubalgebra, Algebra.adjoin_range_eq_range_aeval] at hP_mem
    rcases hP_mem with ⟨Q, hQ⟩
    exact ⟨Q, fun X ↦ by rw [hP X, ← hQ]; exact heval_comp X Q⟩

/-- **Strict upper-triangular function form of the symplectic First Fundamental Theorem**: over any
characteristic-zero field `K`, `Sp(2m, K)`-invariant polynomial functions on
`Matrix (Fin m ⊕ Fin m) (Fin d) K` are polynomials in the strict upper-triangular symplectic Gram
entries `{ p : Fin d × Fin d // p.1 < p.2 }`. -/
theorem exists_mvPolynomial_symplecticGram_lt_iff {K : Type*} [Field K] [CharZero K] (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) K → K) :
    (∃ Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } K,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) K,
        F X = MvPolynomial.eval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
            (Xᵀ * Matrix.J (Fin m) K * X) p.val.1 p.val.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) K,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) K,
        F X = MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) K) (X : Matrix (Fin m ⊕ Fin m) (Fin d) K),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) * X) = F X) := by
  have heval_comp (X : SpMat K m d) (Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } K) :
      eval (fun p : SpIdx m × Fin d ↦ X p.1 p.2) (aeval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
            symplecticGramPoly K m d p.val.1 p.val.2) Q) =
        eval (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          (Xᵀ * Matrix.J (Fin m) K * X) p.val.1 p.val.2) Q := by
    have hcomp : (aeval (fun p : SpIdx m × Fin d ↦ X p.1 p.2)).comp (aeval
        (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦ symplecticGramPoly K m d p.val.1 p.val.2)) =
        aeval (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          (Xᵀ * Matrix.J (Fin m) K * X) p.val.1 p.val.2) := by
      apply algHom_ext
      rintro ⟨⟨i, j⟩, _⟩
      simp [aeval_def]
    simpa [aeval_def] using AlgHom.congr_fun hcomp Q
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨⟨_, fun X ↦ (hQ X).trans (heval_comp X Q).symm⟩, fun g X ↦ ?_⟩, ?_⟩
  · rw [hQ, hQ, transpose_mul_J_mul_symplectic]
  · rintro ⟨⟨P, hP⟩, hinv⟩
    have hP_mem : P ∈ symplecticGramSubalgebra K m d :=
      (mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant m d P).mpr fun g X ↦ by
        rw [← hP, ← hP, hinv]
    have hrange : { q | ∃ i j : Fin d, i < j ∧ q = symplecticGramPoly K m d i j } =
        Set.range (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
          symplecticGramPoly K m d p.val.1 p.val.2) := by
      ext q
      exact ⟨fun ⟨i, j, h, hq⟩ ↦ ⟨⟨(i, j), h⟩, hq.symm⟩,
        fun ⟨⟨⟨i, j⟩, h⟩, hq⟩ ↦ ⟨i, j, h, hq.symm⟩⟩
    rw [symplecticGramSubalgebra_eq_adjoin_lt, hrange, Algebra.adjoin_range_eq_range_aeval]
      at hP_mem
    rcases hP_mem with ⟨Q, hQ⟩
    exact ⟨Q, fun X ↦ by rw [hP X, ← hQ]; exact heval_comp X Q⟩

end SymplecticFFT

end PaperLib.Matrix

/-! ### 3. Real Specializations (`Sp(2m, ℝ)`) -/

namespace Matrix

section RealSymplecticFFT

/-- The `(i, j)`-entry of the generic symplectic Gram matrix `Xᵀ * Matrix.J (Fin m) ℝ * X` as a
polynomial in the entries of a `2m × d` real matrix. -/
@[expose]
def symplecticGramPoly (m d : ℕ) (i j : Fin d) :
    MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ :=
  PaperLib.Matrix.symplecticGramPoly ℝ m d i j

/-- Definitional expansion of `Matrix.symplecticGramPoly`. -/
theorem symplecticGramPoly_def (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d i j =
      ∑ a : Fin m ⊕ Fin m, ∑ b : Fin m ⊕ Fin m,
        MvPolynomial.C (Matrix.J (Fin m) ℝ a b) * MvPolynomial.X (a, i) *
          MvPolynomial.X (b, j) := by rfl

/-- Evaluating `Matrix.symplecticGramPoly m d i j` at the entries of `X` yields
`(Xᵀ * Matrix.J (Fin m) ℝ * X) i j`. -/
@[simp]
theorem eval_symplecticGramPoly (m d : ℕ) (i j : Fin d)
    (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ) :
    MvPolynomial.eval (fun p : (Fin m ⊕ Fin m) × Fin d ↦ X p.1 p.2)
        (symplecticGramPoly m d i j) =
      (Xᵀ * Matrix.J (Fin m) ℝ * X) i j :=
  PaperLib.Matrix.eval_symplecticGramPoly m d i j X

/-- Skew-symmetry of `Matrix.symplecticGramPoly` in the column indices. -/
theorem symplecticGramPoly_swap (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d j i = -symplecticGramPoly m d i j :=
  PaperLib.Matrix.symplecticGramPoly_swap m d i j

/-- Every diagonal symplectic Gram polynomial vanishes identically. -/
@[simp]
theorem symplecticGramPoly_self (m d : ℕ) (i : Fin d) :
    symplecticGramPoly m d i i = 0 :=
  PaperLib.Matrix.symplecticGramPoly_self m d i

/-- The `ℝ`-subalgebra of `MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ` generated by the generic
symplectic Gram entries `(Xᵀ * Matrix.J (Fin m) ℝ * X) i j`. -/
@[expose]
def symplecticGramSubalgebra (m d : ℕ) :
    Subalgebra ℝ (MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ) :=
  PaperLib.Matrix.symplecticGramSubalgebra ℝ m d

/-- Definitional expansion of `Matrix.symplecticGramSubalgebra`. -/
theorem symplecticGramSubalgebra_def (m d : ℕ) :
    symplecticGramSubalgebra m d =
      Algebra.adjoin ℝ (Set.range fun p : Fin d × Fin d ↦ symplecticGramPoly m d p.1 p.2) := by rfl

/-- Every generic symplectic Gram entry belongs to `Matrix.symplecticGramSubalgebra m d`. -/
@[simp]
theorem symplecticGramPoly_mem_symplecticGramSubalgebra (m d : ℕ) (i j : Fin d) :
    symplecticGramPoly m d i j ∈ symplecticGramSubalgebra m d :=
  PaperLib.Matrix.symplecticGramPoly_mem_symplecticGramSubalgebra m d i j

/-- The symplectic Gram subalgebra is generated already by the strict upper-triangular entries
`i < j`. -/
theorem symplecticGramSubalgebra_eq_adjoin_lt (m d : ℕ) :
    symplecticGramSubalgebra m d =
      Algebra.adjoin ℝ { q | ∃ i j : Fin d, i < j ∧ q = symplecticGramPoly m d i j } :=
  PaperLib.Matrix.symplecticGramSubalgebra_eq_adjoin_lt ℝ m d

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, ℝ)` (algebraic form)**:
a polynomial `P` in the entries of a `2m × d` real matrix belongs to
`Matrix.symplecticGramSubalgebra m d` if and only if its evaluation is invariant under left
multiplication by `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant (m d : ℕ)
    (P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ) :
    P ∈ symplecticGramSubalgebra m d ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
        MvPolynomial.eval (fun p ↦
            ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) p.1 p.2) P =
          MvPolynomial.eval (fun p ↦ X p.1 p.2) P :=
  PaperLib.Matrix.mem_symplecticGramSubalgebra_iff_symplecticGroup_invariant m d P

/-- **First Fundamental Theorem of Invariant Theory for `Sp(2m, ℝ)` (function form)**:
a real-valued function `F` on `Matrix (Fin m ⊕ Fin m) (Fin d) ℝ` is a polynomial in the entries
of `Xᵀ * Matrix.J (Fin m) ℝ * X` if and only if it is a polynomial function invariant under left
multiplication by `Matrix.symplecticGroup (Fin m) ℝ`. -/
theorem exists_mvPolynomial_symplecticGram_iff (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ) :
    (∃ Q : MvPolynomial (Fin d × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval
          (fun p : Fin d × Fin d ↦ (Xᵀ * Matrix.J (Fin m) ℝ * X) p.1 p.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F X) :=
  PaperLib.Matrix.exists_mvPolynomial_symplecticGram_iff m d F

/-- **Strict upper-triangular function form of the symplectic First Fundamental Theorem**:
`Sp(2m, ℝ)`-invariant polynomial functions on `Matrix (Fin m ⊕ Fin m) (Fin d) ℝ` are polynomials
in the strict upper-triangular symplectic Gram entries `{ p : Fin d × Fin d // p.1 < p.2 }`. -/
theorem exists_mvPolynomial_symplecticGram_lt_iff (m d : ℕ)
    (F : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ → ℝ) :
    (∃ Q : MvPolynomial { p : Fin d × Fin d // p.1 < p.2 } ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval
          (fun p : { p : Fin d × Fin d // p.1 < p.2 } ↦
            (Xᵀ * Matrix.J (Fin m) ℝ * X) p.val.1 p.val.2) Q) ↔
    (∃ P : MvPolynomial ((Fin m ⊕ Fin m) × Fin d) ℝ,
      ∀ X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ,
        F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
    (∀ (g : Matrix.symplecticGroup (Fin m) ℝ) (X : Matrix (Fin m ⊕ Fin m) (Fin d) ℝ),
      F ((g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * X) = F X) :=
  PaperLib.Matrix.exists_mvPolynomial_symplecticGram_lt_iff m d F

/-- **Sharpness witness (Euclidean vs. symplectic Gram invariants)**: the Euclidean inner-product
polynomial `X ↦ ∑ a, X a 0 * X a 1` on `Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ` is a polynomial in the
matrix entries that is not invariant under `Matrix.symplecticGroup (Fin 1) ℝ` and cannot be
expressed as a polynomial in the symplectic Gram matrix `Xᵀ * Matrix.J (Fin 1) ℝ * X`. -/
theorem exists_euclidean_gram_not_symplecticGroup_invariant :
    ∃ F : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ → ℝ,
      (∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
        F X = ∑ a : Fin 1 ⊕ Fin 1, X a 0 * X a 1) ∧
      (∃ P : MvPolynomial ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
          F X = MvPolynomial.eval (fun p ↦ X p.1 p.2) P) ∧
      ¬ (∀ (g : Matrix.symplecticGroup (Fin 1) ℝ) (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ),
        F ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * X) = F X) ∧
      ¬ (∃ Q : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ,
          F X = MvPolynomial.eval
            (fun p : Fin 2 × Fin 2 ↦ (Xᵀ * Matrix.J (Fin 1) ℝ * X) p.1 p.2) Q) := by
  let F : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ → ℝ := fun X ↦ ∑ a : Fin 1 ⊕ Fin 1, X a 0 * X a 1
  have hnot_inv : ¬ ∀ (g : Matrix.symplecticGroup (Fin 1) ℝ)
      (X : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ),
      F ((g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * X) = F X := by
    intro hinv
    let g : Matrix.symplecticGroup (Fin 1) ℝ :=
      ⟨Matrix.fromBlocks ((2 : ℝ) • 1) 0 0 ((2⁻¹ : ℝ) • 1), by
        rw [SymplecticGroup.fromBlocks_mem_iff]; simp⟩
    let X₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun a _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) a
    have h := hinv g X₀
    simp [F, g, X₀, Fintype.sum_sum_type, Matrix.mul_apply] at h
    norm_num at h
  refine ⟨F, fun _ ↦ rfl,
    ⟨∑ a : Fin 1 ⊕ Fin 1, MvPolynomial.X (a, 0) * MvPolynomial.X (a, 1), fun X ↦ by simp [F]⟩,
    hnot_inv, fun hQ ↦ hnot_inv ((exists_mvPolynomial_symplecticGram_iff 1 2 F).mp hQ).2⟩

end RealSymplecticFFT

end Matrix
