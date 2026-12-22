module

public import PaperLib.Algebra.Lie.AffineA11.AffineA11
public import PaperLib.Algebra.LieSuperalgebra.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-!
# Concrete Realization of $\mathfrak{sl}(2\mid 2)$ and $\mathfrak{psl}(2\mid 2)$

Constructs the $(2,2)$-block $\mathbb{Z}/2\mathbb{Z}$-graded matrix Lie superalgebras
$\mathfrak{sl}(2\mid 2)$ and $\mathfrak{psl}(2\mid 2) = \mathfrak{sl}(2\mid 2)/\mathbb{C}I$,
establishes the supersymmetric invariant supertrace bilinear form `psl22BilinForm`, embeds the
abstract Cartan subalgebra `Cartan` via `psl22CartanMap`, computes root-vector brackets and
pairings on elementary matrices `psl22E`, and proves the triangular decomposition
$\mathfrak{psl}(2\mid 2) = \mathfrak{n}_- \oplus \overline{\mathfrak{h}} \oplus \mathfrak{n}_+$
with explicit root-vector spans.

## Main declarations

- `PaperLib.Algebra.Lie.AffineA11.mat22Grading`,
  `PaperLib.Algebra.Lie.AffineA11.sl22Submodule`, `PaperLib.Algebra.Lie.AffineA11.sl22`,
  `PaperLib.Algebra.Lie.AffineA11.sl22Grading`,
  `PaperLib.Algebra.Lie.AffineA11.instLieSuperalgebraSl22`,
  `PaperLib.Algebra.Lie.AffineA11.sl22_bracket_of_mem`, `PaperLib.Algebra.Lie.AffineA11.sl22One`,
  `PaperLib.Algebra.Lie.AffineA11.sl22Center`.
- `PaperLib.Algebra.Lie.AffineA11.psl22`, `PaperLib.Algebra.Lie.AffineA11.psl22Mk`,
  `PaperLib.Algebra.Lie.AffineA11.psl22Grading`,
  `PaperLib.Algebra.Lie.AffineA11.instLieSuperalgebraPsl22`,
  `PaperLib.Algebra.Lie.AffineA11.psl22_bracket_mk`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm_mk`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm_supersymm`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm_invariant`.
- `PaperLib.Algebra.Lie.AffineA11.sl22DiagToPsl22`,
  `PaperLib.Algebra.Lie.AffineA11.psl22CartanMap`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm_psl22CartanMap`,
  `PaperLib.Algebra.Lie.AffineA11.psl22CartanMap_eq_zero_iff`,
  `PaperLib.Algebra.Lie.AffineA11.sl22E`, `PaperLib.Algebra.Lie.AffineA11.psl22E`,
  `PaperLib.Algebra.Lie.AffineA11.psl22_bracket_cartan_psl22E`,
  `PaperLib.Algebra.Lie.AffineA11.psl22BilinForm_psl22E`.
- `PaperLib.Algebra.Lie.AffineA11.psl22PosSubmodule`,
  `PaperLib.Algebra.Lie.AffineA11.psl22NegSubmodule`,
  `PaperLib.Algebra.Lie.AffineA11.psl22CartanSubmodule`,
  `PaperLib.Algebra.Lie.AffineA11.psl22_eq_add_tri`,
  `PaperLib.Algebra.Lie.AffineA11.psl22_tri_unique`,
  `PaperLib.Algebra.Lie.AffineA11.psl22_mem_span_gen`,
  `PaperLib.Algebra.Lie.AffineA11.psl22NegSubmodule_mem_span_negRoots`,
  `PaperLib.Algebra.Lie.AffineA11.psl22PosSubmodule_mem_span_posRoots`.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.Algebra.Lie.AffineA11

open Superalgebra LieSuperalgebra
open scoped DirectSum

/-! ### 0. Quotient superspace decomposition helper -/

section QuotientGrading

private lemma quotientGrading_add_proj_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ] (p₀ : ZMod 2) (x : M) :
    proj ℳ (0 + p₀) x + proj ℳ (1 + p₀) x = x := by
  rcases eq_zero_or_eq_one p₀ with rfl | rfl
  · rw [zero_add, show (1 : ZMod 2) + 0 = 1 by decide]; exact proj_zero_add_proj_one ℳ x
  · rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]; exact proj_zero_add_proj_one ℳ x

@[instance_reducible]
private def decompositionQuotientGrading {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ℳ : ZMod 2 → Submodule ℂ M) [DirectSum.Decomposition ℳ] {S : Submodule ℂ M}
    (hS : IsGradedSubmodule ℳ S) (p₀ : ZMod 2)
    (𝒬 : ZMod 2 → Submodule ℂ (M ⧸ S)) (h𝒬 : ∀ i, 𝒬 i = (ℳ (i + p₀)).map S.mkQ) :
    DirectSum.Decomposition 𝒬 :=
  let mkP (i : ZMod 2) : (M ⧸ S) →ₗ[ℂ] ↥(𝒬 i) :=
    (S.liftQ (S.mkQ.comp (proj ℳ (i + p₀))) fun x hx ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hS (i + p₀) x hx).codRestrict (𝒬 i) fun q ↦ by
        rw [h𝒬 i]; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
        exact Submodule.mem_map_of_mem (proj_mem ℳ (i + p₀) x)
  DirectSum.Decomposition.ofLinearMap 𝒬
    ((DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(𝒬 i)) 0).comp (mkP 0) +
      (DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(𝒬 i)) 1).comp (mkP 1))
    (LinearMap.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
      simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply, ← Submodule.Quotient.mk_add]
      rw [quotientGrading_add_proj_eq ℳ p₀ x])
    (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hproj : ∀ {j : ZMod 2} (z : ↥(𝒬 j)) (k : ZMod 2),
          (mkP k (z : M ⧸ S) : M ⧸ S) = if k = j then (z : M ⧸ S) else 0 := by
        intro j z k
        have hz' : (z : M ⧸ S) ∈ (ℳ (j + p₀)).map S.mkQ := h𝒬 j ▸ z.property
        obtain ⟨x, hx, hxz⟩ := Submodule.mem_map.mp hz'
        have hp : (mkP k (z : M ⧸ S) : M ⧸ S) = S.mkQ (proj ℳ (k + p₀) x) := by
          simp [mkP, ← hxz]
        rw [hp]
        by_cases hkj : k = j
        · subst hkj; rw [proj_of_mem_same ℳ hx, hxz]; split_ifs with hkj'
          · rfl
          · exact absurd rfl hkj'
        · rw [proj_of_mem_ne ℳ hx (by
            rcases eq_zero_or_eq_one j with rfl | rfl <;>
              rcases eq_zero_or_eq_one k with rfl | rfl <;>
              rcases eq_zero_or_eq_one p₀ with rfl | rfl <;>
              first | exact absurd rfl hkj | decide), map_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show mkP 0 (y : M ⧸ S) = y from Subtype.ext (by simpa using hproj y 0),
          show mkP 1 (y : M ⧸ S) = 0 from Subtype.ext (by simpa using hproj y 1),
          map_zero, add_zero]
      · rw [show mkP 0 (y : M ⧸ S) = 0 from Subtype.ext (by simpa using hproj y 0),
          show mkP 1 (y : M ⧸ S) = y from Subtype.ext (by simpa using hproj y 1),
          map_zero, zero_add])

end QuotientGrading

/-! ### 1. Concrete $\mathfrak{sl}(2\mid 2)$ and $\mathfrak{psl}(2\mid 2)$ -/

private def fin4Parity (i : Fin 4) : ZMod 2 := if i.val < 2 then 0 else 1

private lemma fin4Parity_add_self (i : Fin 4) : fin4Parity i + fin4Parity i = 0 := by
  fin_cases i <;> decide

private lemma map_units_smul_lin {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_eq_int_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : ℤˣ) (x : M) : u • x = (u : ℂ) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The $(2,2)$-block parity grading on $M_4(\mathbb{C})$. -/
def mat22Grading (p : ZMod 2) : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | ∀ i j : Fin 4,
    (if i.val < 2 then (0 : ZMod 2) else 1) +
      (if j.val < 2 then (0 : ZMod 2) else 1) ≠ p → A i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' _ _ hA i j hij := by simp [hA i j hij]

theorem mem_mat22Grading_iff {p : ZMod 2} {A : Matrix (Fin 4) (Fin 4) ℂ} :
    A ∈ mat22Grading p ↔ ∀ i j : Fin 4,
      (if i.val < 2 then (0 : ZMod 2) else 1) +
        (if j.val < 2 then (0 : ZMod 2) else 1) ≠ p → A i j = 0 := (Iff.rfl)

private def projMat22 (p : ZMod 2) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun A := Matrix.of fun i j ↦ if fin4Parity i + fin4Parity j = p then A i j else 0
  map_add' A B := by ext i j; by_cases h : fin4Parity i + fin4Parity j = p <;> simp [h]
  map_smul' r A := by ext i j; by_cases h : fin4Parity i + fin4Parity j = p <;> simp [h]

private lemma projMat22_mem (p : ZMod 2) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    projMat22 p A ∈ mat22Grading p := fun i j hij ↦ by
  change (if fin4Parity i + fin4Parity j = p then A i j else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

private lemma projMat22_zero_add_one (A : Matrix (Fin 4) (Fin 4) ℂ) :
    projMat22 0 A + projMat22 1 A = A := by
  ext i j
  rcases eq_zero_or_eq_one (fin4Parity i + fin4Parity j) with h | h <;> simp [projMat22, h]

private lemma mat22Grading_one_mem : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ mat22Grading 0 := by
  intro i j hij; by_cases he : i = j
  · subst he; exact absurd (fin4Parity_add_self i) hij
  · exact Matrix.one_apply_ne he

private lemma mat22Grading_mul_mem {p q : ZMod 2} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A ∈ mat22Grading p) (hB : B ∈ mat22Grading q) : A * B ∈ mat22Grading (p + q) := by
  intro i k hik; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hp : fin4Parity i + fin4Parity j = p
  · have hq : fin4Parity j + fin4Parity k ≠ q := fun hq ↦ hik (by
      have heq : fin4Parity i + fin4Parity k =
          (fin4Parity i + fin4Parity j) + (fin4Parity j + fin4Parity k) := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
      change fin4Parity i + fin4Parity k = p + q; rw [heq, hp, hq])
    rw [hB j k hq, mul_zero]
  · rw [hA i j hp, zero_mul]

/-- Non-exposed builder for `GradedAlgebra mat22Grading`. -/
@[instance_reducible]
def mkGradedAlgebraMat22Grading : GradedAlgebra mat22Grading where
  __ :=
    let mkP (p : ZMod 2) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ↥(mat22Grading p) :=
      (projMat22 p).codRestrict (mat22Grading p) (projMat22_mem p)
    DirectSum.Decomposition.ofLinearMap mat22Grading
      ((DirectSum.lof ℂ (ZMod 2) (fun p ↦ ↥(mat22Grading p)) 0).comp (mkP 0) +
        (DirectSum.lof ℂ (ZMod 2) (fun p ↦ ↥(mat22Grading p)) 1).comp (mkP 1))
      (LinearMap.ext fun A ↦ by
        simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
        exact projMat22_zero_add_one A)
      (DirectSum.linearMap_ext ℂ fun p ↦ LinearMap.ext fun B ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.id_apply]
        have hsame : ∀ i j, projMat22 p (B : Matrix (Fin 4) (Fin 4) ℂ) i j =
            (B : Matrix (Fin 4) (Fin 4) ℂ) i j := fun i j ↦ by
          dsimp [projMat22]; split_ifs with h <;> [rfl; exact (B.property i j h).symm]
        have hne : ∀ {q}, q ≠ p → ∀ i j,
            projMat22 q (B : Matrix (Fin 4) (Fin 4) ℂ) i j = 0 := fun hqp i j ↦ by
          dsimp [projMat22]; split_ifs with h <;> [exact B.property i j (h ▸ hqp); rfl]
        rcases eq_zero_or_eq_one p with rfl | rfl
        · rw [show mkP 0 (B : Matrix (Fin 4) (Fin 4) ℂ) = B from Subtype.ext (Matrix.ext hsame),
            show mkP 1 (B : Matrix (Fin 4) (Fin 4) ℂ) = 0 from
              Subtype.ext (Matrix.ext (hne (by decide))), map_zero, add_zero]
        · rw [show mkP 0 (B : Matrix (Fin 4) (Fin 4) ℂ) = 0 from
              Subtype.ext (Matrix.ext (hne (by decide))),
            show mkP 1 (B : Matrix (Fin 4) (Fin 4) ℂ) = B from Subtype.ext (Matrix.ext hsame),
            map_zero, zero_add])
  one_mem := mat22Grading_one_mem
  mul_mem := @mat22Grading_mul_mem

instance instGradedAlgebraMat22Grading : GradedAlgebra mat22Grading :=
  mkGradedAlgebraMat22Grading

private lemma proj_mat22Grading_apply (p : ZMod 2) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    proj mat22Grading p A = projMat22 p A := by
  conv_lhs => rw [← projMat22_zero_add_one A]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [map_add, proj_of_mem_same _ (projMat22_mem 0 A),
      proj_of_mem_ne _ (projMat22_mem 1 A) (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ (projMat22_mem 0 A) (by decide),
      proj_of_mem_same _ (projMat22_mem 1 A), zero_add]

private lemma supertrace_mem_one {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ mat22Grading 1) :
    supertrace A = 0 := by
  have hd : ∀ k : Fin 4, A k k = 0 := fun k ↦ hA k k (by
    change fin4Parity k + fin4Parity k ≠ 1; rw [fin4Parity_add_self]; decide)
  simp [supertrace_apply, hd]

private lemma supertrace_supercommutator_eq_zero {p q : ZMod 2} {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A ∈ mat22Grading p) (hB : B ∈ mat22Grading q) :
    supertrace (supercommutator p q A B) = 0 := by
  rw [supercommutator_def, map_sub]
  rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
  · rw [koszulSign_zero_left, one_smul, sub_eq_zero]
    have h0 : ∀ {M : Matrix (Fin 4) (Fin 4) ℂ}, M ∈ mat22Grading 0 →
        ∀ i j : Fin 4, fin4Parity i ≠ fin4Parity j → M i j = 0 := fun hM i j hij ↦
      hM i j (by fin_cases i <;> fin_cases j <;> simp_all [fin4Parity])
    simp only [supertrace_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h0 hA 0 2 (by decide), h0 hA 0 3 (by decide), h0 hA 1 2 (by decide), h0 hA 1 3 (by decide),
      h0 hA 2 0 (by decide), h0 hA 2 1 (by decide), h0 hA 3 0 (by decide), h0 hA 3 1 (by decide),
      h0 hB 0 2 (by decide), h0 hB 0 3 (by decide), h0 hB 1 2 (by decide), h0 hB 1 3 (by decide),
      h0 hB 2 0 (by decide), h0 hB 2 1 (by decide), h0 hB 3 0 (by decide), h0 hB 3 1 (by decide)]
    ring
  · rw [koszulSign_zero_left, one_smul, supertrace_mem_one (mat22Grading_mul_mem hA hB),
      supertrace_mem_one (mat22Grading_mul_mem hB hA), sub_zero]
  · rw [koszulSign_zero_right, one_smul,
      supertrace_mem_one (by simpa [add_comm] using mat22Grading_mul_mem hA hB),
      supertrace_mem_one (mat22Grading_mul_mem hB hA), sub_zero]
  · rw [koszulSign_one_one, Units.neg_smul, one_smul, map_neg, sub_neg_eq_add]
    have h1 : ∀ {M : Matrix (Fin 4) (Fin 4) ℂ}, M ∈ mat22Grading 1 →
        ∀ i j : Fin 4, fin4Parity i = fin4Parity j → M i j = 0 := fun hM i j hij ↦
      hM i j (by fin_cases i <;> fin_cases j <;> simp_all [fin4Parity])
    simp only [supertrace_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h1 hA 0 0 rfl, h1 hA 0 1 rfl, h1 hA 1 0 rfl, h1 hA 1 1 rfl,
      h1 hA 2 2 rfl, h1 hA 2 3 rfl, h1 hA 3 2 rfl, h1 hA 3 3 rfl,
      h1 hB 0 0 rfl, h1 hB 0 1 rfl, h1 hB 1 0 rfl, h1 hB 1 1 rfl,
      h1 hB 2 2 rfl, h1 hB 2 3 rfl, h1 hB 3 2 rfl, h1 hB 3 3 rfl]
    ring

/-- The supertrace-zero submodule $\mathfrak{sl}(2\mid 2) \subseteq M_4(\mathbb{C})$. -/
@[expose] def sl22Submodule : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) := LinearMap.ker supertrace

theorem sl22Submodule_def : sl22Submodule = LinearMap.ker supertrace := (rfl)

@[simp, grind =] theorem mem_sl22Submodule_iff {A : Matrix (Fin 4) (Fin 4) ℂ} :
    A ∈ sl22Submodule ↔ supertrace A = 0 := (Iff.rfl)

theorem isGradedSubmodule_sl22Submodule : IsGradedSubmodule mat22Grading sl22Submodule := by
  intro p A hA; rw [mem_sl22Submodule_iff, proj_mat22Grading_apply]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · have hs : supertrace (projMat22 0 A) + supertrace (projMat22 1 A) = supertrace A := by
      rw [← map_add, projMat22_zero_add_one]
    rw [supertrace_mem_one (projMat22_mem 1 A), add_zero] at hs; exact hs.trans hA
  · exact supertrace_mem_one (projMat22_mem 1 A)

/-- The Lie superalgebra $\mathfrak{sl}(2\mid 2)$ of supertrace-zero $4\times 4$ matrices. -/
abbrev sl22 : Type := ↥sl22Submodule

/-- Induced `ZMod 2`-grading on `sl22`. -/
def sl22Grading (i : ZMod 2) : Submodule ℂ sl22 := subGrading mat22Grading sl22Submodule i

theorem sl22Grading_def (i : ZMod 2) :
    sl22Grading i = subGrading mat22Grading sl22Submodule i := (rfl)

@[simp, grind =] theorem mem_sl22Grading_iff {i : ZMod 2} {x : sl22} :
    x ∈ sl22Grading i ↔ (x : Matrix (Fin 4) (Fin 4) ℂ) ∈ mat22Grading i := (Iff.rfl)

/-- Non-exposed builder for `DirectSum.Decomposition sl22Grading`. -/
@[instance_reducible]
def mkDecompositionSl22Grading : DirectSum.Decomposition sl22Grading :=
  decompositionSubGrading mat22Grading isGradedSubmodule_sl22Submodule

instance instDecompositionSl22Grading : DirectSum.Decomposition sl22Grading :=
  mkDecompositionSl22Grading

private lemma sl22_ofGradedAlgebra_bracket_mem (x : Matrix (Fin 4) (Fin 4) ℂ)
    (_hx : x ∈ sl22Submodule) (y : Matrix (Fin 4) (Fin 4) ℂ) (_hy : y ∈ sl22Submodule) :
    (ofGradedAlgebra mat22Grading).bracket x y ∈ sl22Submodule := by
  rw [← proj_zero_add_proj_one mat22Grading x, ← proj_zero_add_proj_one mat22Grading y,
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, mem_sl22Submodule_iff,
    map_add, map_add, map_add]
  simp_rw [ofGradedAlgebra_bracket_apply_of_mem mat22Grading (proj_mem _ _ _) (proj_mem _ _ _),
    supertrace_supercommutator_eq_zero (proj_mem _ _ _) (proj_mem _ _ _), add_zero]

/-- Non-exposed builder for `LieSuperalgebra ℂ sl22Grading`. -/
@[instance_reducible]
def mkLieSuperalgebraSl22 : LieSuperalgebra ℂ sl22Grading :=
  let _ : LieSuperalgebra ℂ mat22Grading := ofGradedAlgebra mat22Grading
  LieSuperalgebra.subalgebra mat22Grading isGradedSubmodule_sl22Submodule
    sl22_ofGradedAlgebra_bracket_mem

/-- Lie superalgebra structure on $\mathfrak{sl}(2\mid 2)$. -/
instance instLieSuperalgebraSl22 : LieSuperalgebra ℂ sl22Grading := mkLieSuperalgebraSl22

theorem sl22_bracket_of_mem {i j : ZMod 2} {x y : sl22}
    (hx : x ∈ sl22Grading i) (hy : y ∈ sl22Grading j) :
    (bracket sl22Grading x y : Matrix (Fin 4) (Fin 4) ℂ) = supercommutator i j x.val y.val := by
  let _ : LieSuperalgebra ℂ mat22Grading := ofGradedAlgebra mat22Grading
  change ((LieSuperalgebra.subalgebra mat22Grading isGradedSubmodule_sl22Submodule
    sl22_ofGradedAlgebra_bracket_mem).bracket x y : Matrix (Fin 4) (Fin 4) ℂ) = _
  rw [coe_subalgebra_bracket]
  exact ofGradedAlgebra_bracket_apply_of_mem mat22Grading (mem_sl22Grading_iff.mp hx)
    (mem_sl22Grading_iff.mp hy)

/-- The $4\times 4$ identity matrix inside $\mathfrak{sl}(2\mid 2)$. -/
def sl22One : sl22 := ⟨1, by rw [mem_sl22Submodule_iff, supertrace_apply]; simp⟩

theorem sl22One_val : (sl22One : Matrix (Fin 4) (Fin 4) ℂ) = 1 := (rfl)

/-- The $1$-dimensional scalar center $\mathbb{C}I \subseteq \mathfrak{sl}(2\mid 2)$. -/
@[expose] def sl22Center : Submodule ℂ sl22 := Submodule.span ℂ {sl22One}

theorem sl22Center_def : sl22Center = Submodule.span ℂ {sl22One} := (rfl)

theorem mem_sl22Center_iff {x : sl22} :
    x ∈ sl22Center ↔ ∃ c : ℂ, (x : Matrix (Fin 4) (Fin 4) ℂ) = c • 1 := by
  rw [sl22Center_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [sl22One_val] using congrArg Subtype.val hc.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext (by simpa [sl22One_val] using hc.symm)⟩⟩

theorem isGradedSubmodule_sl22Center : IsGradedSubmodule sl22Grading sl22Center := by
  intro i x hx; obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hx
  have hx0 : x ∈ sl22Grading 0 := by
    rw [mem_sl22Grading_iff, hc]; exact Submodule.smul_mem _ c mat22Grading_one_mem
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same _ hx0]; exact hx
  · rw [proj_of_mem_ne _ hx0 (by decide)]; exact zero_mem _

theorem sl22Center_le_centerSubmodule : sl22Center ≤ centerSubmodule sl22Grading := by
  intro x hx; rw [mem_centerSubmodule_iff]; obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hx; intro y
  rw [← proj_zero_add_proj_one sl22Grading y, map_add]
  have hhom : ∀ {j : ZMod 2} {w : sl22}, w ∈ sl22Grading j → bracket sl22Grading x w = 0 := by
    intro j w hw; apply Subtype.ext
    rw [sl22_bracket_of_mem (show x ∈ sl22Grading 0 by
      rw [mem_sl22Grading_iff, hc]; exact Submodule.smul_mem _ c mat22Grading_one_mem) hw]
    simp [supercommutator_def, hc]
  rw [hhom (proj_mem sl22Grading 0 y), hhom (proj_mem sl22Grading 1 y), add_zero]

/-- The projective special linear superalgebra $\mathfrak{psl}(2\mid 2) =
\mathfrak{sl}(2\mid 2) / \mathbb{C}I$. -/
@[expose] def psl22 : Type := sl22 ⧸ sl22Center

instance : Inhabited psl22 := inferInstanceAs (Inhabited (sl22 ⧸ sl22Center))

instance : AddCommGroup psl22 := inferInstanceAs (AddCommGroup (sl22 ⧸ sl22Center))

instance : Module ℂ psl22 := inferInstanceAs (Module ℂ (sl22 ⧸ sl22Center))

/-- Canonical quotient map $\mathfrak{sl}(2\mid 2) \to \mathfrak{psl}(2\mid 2)$. -/
def psl22Mk : sl22 →ₗ[ℂ] psl22 := sl22Center.mkQ

theorem psl22Mk_def : psl22Mk = sl22Center.mkQ := (rfl)

theorem psl22Mk_surjective : Function.Surjective psl22Mk := Submodule.mkQ_surjective sl22Center

@[simp, grind =] theorem psl22Mk_eq_zero_iff {x : sl22} : psl22Mk x = 0 ↔ x ∈ sl22Center :=
  Submodule.Quotient.mk_eq_zero sl22Center

@[simp, grind =] theorem psl22Mk_eq_iff {x y : sl22} :
    psl22Mk x = psl22Mk y ↔ x - y ∈ sl22Center :=
  Submodule.Quotient.eq sl22Center

/-- Induced `ZMod 2`-grading on $\mathfrak{psl}(2\mid 2)$. -/
def psl22Grading (i : ZMod 2) : Submodule ℂ psl22 := (sl22Grading i).map psl22Mk

theorem psl22Grading_def (i : ZMod 2) : psl22Grading i = (sl22Grading i).map psl22Mk := (rfl)

theorem mem_psl22Grading_iff {i : ZMod 2} {q : psl22} :
    q ∈ psl22Grading i ↔ ∃ x ∈ sl22Grading i, psl22Mk x = q := Submodule.mem_map

/-- Non-exposed builder for `DirectSum.Decomposition psl22Grading`. -/
@[instance_reducible]
def mkDecompositionPsl22Grading : DirectSum.Decomposition psl22Grading :=
  decompositionQuotientGrading sl22Grading isGradedSubmodule_sl22Center 0 psl22Grading fun i ↦ by
    rw [add_zero]; rfl

instance instDecompositionPsl22Grading : DirectSum.Decomposition psl22Grading :=
  mkDecompositionPsl22Grading

private lemma sl22_bracket_center_left {x y : sl22} (hx : x ∈ sl22Center) :
    bracket sl22Grading x y = 0 :=
  (mem_centerSubmodule_iff sl22Grading).mp (sl22Center_le_centerSubmodule hx) y

private lemma sl22_bracket_center_right (x : sl22) {y : sl22} (hy : y ∈ sl22Center) :
    bracket sl22Grading x y = 0 := by
  obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hy
  have hy0 : y ∈ sl22Grading 0 := by
    rw [mem_sl22Grading_iff, hc]; exact Submodule.smul_mem _ c mat22Grading_one_mem
  rw [bracket_skew_of_mem_zero_right sl22Grading x hy0, sl22_bracket_center_left hy, neg_zero]

private def psl22BracketLeft (x : sl22) : psl22 →ₗ[ℂ] psl22 :=
  sl22Center.liftQ (psl22Mk.comp (bracket sl22Grading x)) fun y hy ↦ by
    change psl22Mk (bracket sl22Grading x y) = 0
    rw [sl22_bracket_center_right x hy, map_zero]

private lemma psl22BracketLeft_mk (x y : sl22) :
    psl22BracketLeft x (psl22Mk y) = psl22Mk (bracket sl22Grading x y) :=
  Submodule.liftQ_apply _ _ y

private def psl22BracketMap : psl22 →ₗ[ℂ] psl22 →ₗ[ℂ] psl22 :=
  sl22Center.liftQ
    { toFun := psl22BracketLeft
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := psl22Mk_surjective q
        rw [LinearMap.add_apply, psl22BracketLeft_mk, psl22BracketLeft_mk, psl22BracketLeft_mk,
          map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := psl22Mk_surjective q
        rw [LinearMap.smul_apply, psl22BracketLeft_mk, psl22BracketLeft_mk, map_smul,
          LinearMap.smul_apply, map_smul]; rfl }
    fun x hx ↦ LinearMap.ext fun q ↦ by
      obtain ⟨y, rfl⟩ := psl22Mk_surjective q
      change psl22BracketLeft x (psl22Mk y) = 0
      rw [psl22BracketLeft_mk, sl22_bracket_center_left hx, map_zero]

private lemma psl22BracketMap_mk (a b : sl22) :
    psl22BracketMap (psl22Mk a) (psl22Mk b) = psl22Mk (bracket sl22Grading a b) :=
  psl22BracketLeft_mk a b

/-- Non-exposed builder for `LieSuperalgebra ℂ psl22Grading`. -/
@[instance_reducible]
def mkLieSuperalgebraPsl22 : LieSuperalgebra ℂ psl22Grading where
  bracket := psl22BracketMap
  bracket_mem_grading {i j q₁ q₂} hq₁ hq₂ := by
    obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
    obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
    exact mem_psl22Grading_iff.mpr ⟨bracket sl22Grading x y, bracket_mem_grading hx hy, rfl⟩
  bracket_skew {i j q₁ q₂} hq₁ hq₂ := by
    obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
    obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
    change psl22BracketMap (psl22Mk x) (psl22Mk y) =
      -(koszulSign i j • psl22BracketMap (psl22Mk y) (psl22Mk x))
    rw [psl22BracketMap_mk, psl22BracketMap_mk, bracket_skew hx hy, map_neg,
      map_units_smul_lin]
  bracket_jacobi {i j q₁ q₂} q₃ hq₁ hq₂ := by
    obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
    obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
    obtain ⟨z, rfl⟩ := psl22Mk_surjective q₃
    change psl22BracketMap (psl22Mk x) (psl22BracketMap (psl22Mk y) (psl22Mk z)) =
      psl22BracketMap (psl22BracketMap (psl22Mk x) (psl22Mk y)) (psl22Mk z) +
        koszulSign i j • psl22BracketMap (psl22Mk y) (psl22BracketMap (psl22Mk x) (psl22Mk z))
    simp_rw [psl22BracketMap_mk]
    rw [bracket_jacobi z hx hy, map_add, map_units_smul_lin]

instance instLieSuperalgebraPsl22 : LieSuperalgebra ℂ psl22Grading := mkLieSuperalgebraPsl22

@[simp, grind =] theorem psl22_bracket_mk (x y : sl22) :
    bracket psl22Grading (psl22Mk x) (psl22Mk y) = psl22Mk (bracket sl22Grading x y) := by
  change psl22BracketMap (psl22Mk x) (psl22Mk y) = _
  exact psl22BracketMap_mk x y

private def psl22BilinRight (x : sl22) : psl22 →ₗ[ℂ] ℂ :=
  sl22Center.liftQ
    { toFun := fun y ↦ supertrace (x.val * y.val)
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, mul_add, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply] }
    fun y hy ↦ by
      obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hy
      change supertrace (x.val * y.val) = 0
      rw [hc, mul_smul_comm, mul_one, map_smul, mem_sl22Submodule_iff.mp x.property, smul_zero]

private lemma psl22BilinRight_mk (x y : sl22) :
    psl22BilinRight x (psl22Mk y) = supertrace (x.val * y.val) :=
  Submodule.liftQ_apply _ _ y

private def psl22BilinHom : sl22 →ₗ[ℂ] psl22 →ₗ[ℂ] ℂ where
  toFun := psl22BilinRight
  map_add' x₁ x₂ := LinearMap.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := psl22Mk_surjective q
    rw [LinearMap.add_apply, psl22BilinRight_mk, psl22BilinRight_mk, psl22BilinRight_mk,
      Submodule.coe_add, add_mul, map_add]
  map_smul' r x := LinearMap.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := psl22Mk_surjective q
    rw [LinearMap.smul_apply, psl22BilinRight_mk, psl22BilinRight_mk, RingHom.id_apply,
      smul_eq_mul, SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul]

private lemma psl22BilinHom_ker (x : sl22) (hx : x ∈ sl22Center) : psl22BilinHom x = 0 :=
  LinearMap.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := psl22Mk_surjective q
    obtain ⟨c, hc⟩ := mem_sl22Center_iff.mp hx
    change psl22BilinRight x (psl22Mk y) = 0
    rw [psl22BilinRight_mk, hc, smul_mul_assoc, one_mul, map_smul,
      mem_sl22Submodule_iff.mp y.property, smul_zero]

/-- Invariant supersymmetric supertrace bilinear form on $\mathfrak{psl}(2\mid 2)$. -/
def psl22BilinForm : LinearMap.BilinForm ℂ psl22 :=
  sl22Center.liftQ psl22BilinHom psl22BilinHom_ker

@[simp, grind =] theorem psl22BilinForm_mk (x y : sl22) :
    psl22BilinForm (psl22Mk x) (psl22Mk y) = supertrace (x.val * y.val) :=
  psl22BilinRight_mk x y

theorem psl22BilinForm_eq_zero_of_ne {i j : ZMod 2} (hij : i ≠ j) {q₁ q₂ : psl22}
    (hq₁ : q₁ ∈ psl22Grading i) (hq₂ : q₂ ∈ psl22Grading j) : psl22BilinForm q₁ q₂ = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
  obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
  rw [psl22BilinForm_mk]
  have hij1 : i + j = 1 := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      first | exact absurd rfl hij | decide
  exact supertrace_mem_one (hij1 ▸ mat22Grading_mul_mem hx hy)

private lemma supertrace_units_smul (u : ℤˣ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    supertrace (u • A) = (u : ℂ) * supertrace A := by
  rw [units_smul_eq_int_smul, map_smul, smul_eq_mul]

theorem psl22BilinForm_supersymm {i j : ZMod 2} {q₁ q₂ : psl22}
    (hq₁ : q₁ ∈ psl22Grading i) (hq₂ : q₂ ∈ psl22Grading j) :
    psl22BilinForm q₁ q₂ = koszulSign i j • psl22BilinForm q₂ q₁ := by
  obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
  obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
  rw [psl22BilinForm_mk, psl22BilinForm_mk]
  have h := supertrace_supercommutator_eq_zero hx hy
  rw [supercommutator_def, map_sub, supertrace_units_smul] at h
  rw [units_smul_eq_int_smul, smul_eq_mul]; exact sub_eq_zero.mp h

theorem psl22BilinForm_invariant {i j : ZMod 2} {q₁ q₂ : psl22} (q₃ : psl22)
    (hq₁ : q₁ ∈ psl22Grading i) (hq₂ : q₂ ∈ psl22Grading j) :
    psl22BilinForm (bracket psl22Grading q₁ q₂) q₃ =
      psl22BilinForm q₁ (bracket psl22Grading q₂ q₃) := by
  have hhom : ∀ {k : ZMod 2} {r₃ : psl22}, r₃ ∈ psl22Grading k →
      psl22BilinForm (bracket psl22Grading q₁ q₂) r₃ =
        psl22BilinForm q₁ (bracket psl22Grading q₂ r₃) := fun {k r₃} hr₃ ↦ by
    by_cases h0 : i + j + k = 0
    · obtain ⟨x, hx, rfl⟩ := mem_psl22Grading_iff.mp hq₁
      obtain ⟨y, hy, rfl⟩ := mem_psl22Grading_iff.mp hq₂
      obtain ⟨z, hz, rfl⟩ := mem_psl22Grading_iff.mp hr₃
      rw [psl22_bracket_mk, psl22_bracket_mk, psl22BilinForm_mk, psl22BilinForm_mk,
        sl22_bracket_of_mem hx hy, sl22_bracket_of_mem hy hz,
        supercommutator_def, supercommutator_def, sub_mul, mul_sub]
      have hik : i + k = j := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> revert h0 <;> decide
      have hsc := supertrace_supercommutator_eq_zero hy (mat22Grading_mul_mem hx hz)
      rw [supercommutator_def, hik, map_sub, supertrace_units_smul] at hsc
      have hperm : supertrace (y.val * (x.val * z.val)) =
          (koszulSign j j : ℂ) * supertrace (x.val * (z.val * y.val)) := by
        rw [← mul_assoc x.val z.val y.val]; exact sub_eq_zero.mp hsc
      have hsignZ : ((koszulSign i j : ℤ) * koszulSign j j) = koszulSign j k := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> revert h0 <;> decide
      have hsign : (koszulSign i j : ℂ) * koszulSign j j = koszulSign j k := by
        exact_mod_cast hsignZ
      simp only [map_sub, units_smul_eq_int_smul, smul_mul_assoc, mul_smul_comm, map_smul,
        smul_eq_mul, mul_assoc]
      rw [hperm, ← mul_assoc (koszulSign i j : ℂ), hsign]
    · have hne1 : i + j ≠ k := fun h ↦ h0 <| by
        rw [h]; rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
      have hne2 : i ≠ j + k := fun h ↦ h0 <| by
        rw [h]; rcases eq_zero_or_eq_one j with rfl | rfl <;>
          rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
      rw [psl22BilinForm_eq_zero_of_ne hne1 (bracket_mem_grading hq₁ hq₂) hr₃,
        psl22BilinForm_eq_zero_of_ne hne2 hq₁ (bracket_mem_grading hq₂ hr₃)]
  rw [← proj_zero_add_proj_one psl22Grading q₃, map_add, map_add, map_add,
    hhom (proj_mem psl22Grading 0 q₃), hhom (proj_mem psl22Grading 1 q₃)]

private def sl22DiagToSl22 : sl22Diag →ₗ[ℂ] sl22 where
  toFun A := ⟨A.val, A.property.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext (by simp)

/-- Embedding from `sl22Diag ⧸ sl22ScalarLine` into `psl22`. -/
def sl22DiagToPsl22 : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] psl22 :=
  sl22ScalarLine.liftQ (psl22Mk.comp sl22DiagToSl22)
    fun A hA ↦ by
      obtain ⟨c, hc⟩ := (mem_sl22ScalarLine_iff A).mp hA
      change psl22Mk ⟨A.val, A.property.2⟩ = 0
      rw [psl22Mk_eq_zero_iff, mem_sl22Center_iff]; exact ⟨c, hc⟩

@[simp, grind =] theorem sl22DiagToPsl22_mk (A : sl22Diag) :
    sl22DiagToPsl22 (Submodule.Quotient.mk A) = psl22Mk ⟨A.val, A.property.2⟩ := by
  rw [sl22DiagToPsl22]; rfl

theorem sl22DiagToPsl22_injective : Function.Injective sl22DiagToPsl22 := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine q
  rw [sl22DiagToPsl22_mk, psl22Mk_eq_zero_iff, mem_sl22Center_iff] at hq
  exact (Submodule.Quotient.mk_eq_zero sl22ScalarLine).mpr ((mem_sl22ScalarLine_iff A).mpr hq)

private lemma sl22Diag_mem_zero (A : sl22Diag) : (⟨A.val, A.property.2⟩ : sl22) ∈ sl22Grading 0 :=
  fun i j hij ↦ A.property.1 i j fun he ↦ by subst he; exact hij (fin4Parity_add_self i)

theorem sl22DiagToPsl22_mem_zero (q : sl22Diag ⧸ sl22ScalarLine) :
    sl22DiagToPsl22 q ∈ psl22Grading 0 := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine q
  exact mem_psl22Grading_iff.mpr ⟨⟨A.val, A.property.2⟩, sl22Diag_mem_zero A,
      (sl22DiagToPsl22_mk A).symm⟩

theorem psl22BilinForm_sl22DiagToPsl22 (u v : sl22Diag ⧸ sl22ScalarLine) :
    psl22BilinForm (sl22DiagToPsl22 u) (sl22DiagToPsl22 v) = sl22BilinForm u v := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine u
  obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine v
  rw [sl22DiagToPsl22_mk, sl22DiagToPsl22_mk, psl22BilinForm_mk, sl22BilinForm_mk]

/-- Canonical linear map from `Cartan` into $\mathfrak{psl}(2\mid 2)$ via `sl22CartanMap`. -/
def psl22CartanMap : Cartan →ₗ[ℂ] psl22 := sl22DiagToPsl22.comp sl22CartanMap

theorem psl22CartanMap_def : psl22CartanMap = sl22DiagToPsl22.comp sl22CartanMap := (rfl)

theorem psl22CartanMap_mem_zero (u : Cartan) : psl22CartanMap u ∈ psl22Grading 0 := by
  rw [psl22CartanMap_def, LinearMap.comp_apply]
  exact sl22DiagToPsl22_mem_zero _

/-- Kernel characterization of `psl22CartanMap`: its value vanishes iff the finite coordinates
`u.theta` and `u.alpha2` vanish. -/
theorem psl22CartanMap_eq_zero_iff (u : Cartan) :
    psl22CartanMap u = 0 ↔ u.theta = 0 ∧ u.alpha2 = 0 := by
  rw [psl22CartanMap_def, LinearMap.comp_apply,
    LinearMap.map_eq_zero_iff _ sl22DiagToPsl22_injective,
    sl22CartanMap_apply, Submodule.Quotient.mk_eq_zero, mem_sl22ScalarLine_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) hc
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 1 1) hc
    have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 2 2) hc
    have h3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 3 3) hc
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h0 h1 h2 h3
    have h0' : u.theta = c := h0
    have h1' : -u.theta = c := h1
    have h2' : -u.alpha2 = c := h2
    have h3' : u.alpha2 = c := h3
    have hth : 2 * u.theta = 0 := by
      calc 2 * u.theta = u.theta - (-u.theta) := by ring
        _ = c - c := congrArg₂ (· - ·) h0' h1'
        _ = 0 := sub_self c
    have ha2 : 2 * u.alpha2 = 0 := by
      calc 2 * u.alpha2 = u.alpha2 - (-u.alpha2) := by ring
        _ = c - c := congrArg₂ (· - ·) h3' h2'
        _ = 0 := sub_self c
    exact ⟨(mul_eq_zero.mp hth).resolve_left two_ne_zero,
      (mul_eq_zero.mp ha2).resolve_left two_ne_zero⟩
  · rintro ⟨ht, ha⟩
    refine ⟨0, ?_⟩
    ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [ht, ha]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem psl22BilinForm_psl22CartanMap (u v : Cartan) :
    psl22BilinForm (psl22CartanMap u) (psl22CartanMap v) =
      bilinearForm u.finitePart v.finitePart := by
  rw [psl22CartanMap_def, LinearMap.comp_apply, LinearMap.comp_apply,
    psl22BilinForm_sl22DiagToPsl22, sl22BilinForm_sl22CartanMap]

private lemma supertrace_single_ne {i j : Fin 4} (hij : i ≠ j) :
    supertrace (Matrix.single i j (1 : ℂ)) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [supertrace_apply]

/-- Elementary matrix $E_{ij} \in \mathfrak{sl}(2\mid 2)$ for $i \neq j$. -/
def sl22E (i j : Fin 4) (hij : i ≠ j) : sl22 :=
  ⟨Matrix.single i j 1, supertrace_single_ne hij⟩

theorem sl22E_val (i j : Fin 4) (hij : i ≠ j) :
    (sl22E i j hij : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.single i j 1 := (rfl)

/-- Elementary root vector $[E_{ij}] \in \mathfrak{psl}(2\mid 2)$ for $i \neq j$. -/
def psl22E (i j : Fin 4) (hij : i ≠ j) : psl22 := psl22Mk (sl22E i j hij)

theorem psl22E_def (i j : Fin 4) (hij : i ≠ j) :
    psl22E i j hij = psl22Mk (sl22E i j hij) := (rfl)

theorem sl22E_mem_grading (i j : Fin 4) (hij : i ≠ j) :
    sl22E i j hij ∈ sl22Grading ((if i.val < 2 then (0 : ZMod 2) else 1) +
      (if j.val < 2 then (0 : ZMod 2) else 1)) := by
  intro r s hrs; change (Matrix.single i j (1 : ℂ)) r s = 0
  by_cases h : r = i ∧ s = j
  · rcases h with ⟨rfl, rfl⟩; exact absurd rfl hrs
  · rw [Matrix.single_apply]; exact ite_eq_right_iff.mpr fun h' ↦ absurd ⟨h'.1.symm, h'.2.symm⟩ h

theorem psl22E_mem_grading (i j : Fin 4) (hij : i ≠ j) :
    psl22E i j hij ∈ psl22Grading ((if i.val < 2 then (0 : ZMod 2) else 1) +
      (if j.val < 2 then (0 : ZMod 2) else 1)) :=
  mem_psl22Grading_iff.mpr ⟨sl22E i j hij, sl22E_mem_grading i j hij, rfl⟩

private lemma sl22_bracket_diag_sl22E (d : Fin 4 → ℂ)
    (hd : Matrix.diagonal d ∈ sl22Submodule) (i j : Fin 4) (hij : i ≠ j) :
    bracket sl22Grading ⟨Matrix.diagonal d, hd⟩ (sl22E i j hij) =
      (d i - d j) • sl22E i j hij := by
  apply Subtype.ext
  have hdiag0 : (⟨Matrix.diagonal d, hd⟩ : sl22) ∈ sl22Grading 0 := fun r s hrs ↦ by
    by_cases hrs' : r = s
    · subst hrs'; exact absurd (fin4Parity_add_self r) hrs
    · exact Matrix.diagonal_apply_ne d hrs'
  rw [sl22_bracket_of_mem hdiag0 (sl22E_mem_grading i j hij), supercommutator_def,
    koszulSign_zero_left, one_smul]
  apply Matrix.ext; intro r s
  change (Matrix.diagonal d * Matrix.single i j (1 : ℂ) -
    Matrix.single i j (1 : ℂ) * Matrix.diagonal d) r s =
    (d i - d j) * (Matrix.single i j (1 : ℂ)) r s
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : r = i ∧ s = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i = r ∧ j = s) := fun ⟨hr, hs⟩ ↦ h ⟨hr.symm, hs.symm⟩
    simp [h']

theorem psl22_bracket_cartan_psl22E (u : Cartan) (i j : Fin 4) (hij : i ≠ j) :
    bracket psl22Grading (psl22CartanMap u) (psl22E i j hij) =
      (![u.theta, -u.theta, -u.alpha2, u.alpha2] i -
        ![u.theta, -u.theta, -u.alpha2, u.alpha2] j) • psl22E i j hij := by
  rw [psl22CartanMap_def, LinearMap.comp_apply, sl22CartanMap_apply, sl22DiagToPsl22_mk,
    psl22E_def, psl22_bracket_mk]
  have h := sl22_bracket_diag_sl22E ![u.theta, -u.theta, -u.alpha2, u.alpha2]
    (by rw [mem_sl22Submodule_iff, supertrace_apply]; simp) i j hij
  rw [← map_smul, ← h]

theorem psl22_bracket_cartan_E02 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 0 2 (by decide)) =
      bilinearForm alpha1 u • psl22E 0 2 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.theta - -u.alpha2 = _; simp

theorem psl22_bracket_cartan_E23 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 2 3 (by decide)) =
      bilinearForm alpha2 u • psl22E 2 3 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.alpha2 - u.alpha2 = _; simp; ring

theorem psl22_bracket_cartan_E31 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 3 1 (by decide)) =
      bilinearForm alpha3 u • psl22E 3 1 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.alpha2 - -u.theta = _; simp; ring

/-- Cartan bracket on the positive root vector $E_{03}$ of root $\alpha_1 + \alpha_2$. -/
theorem psl22_bracket_cartan_E03 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 0 3 (by decide)) =
      bilinearForm (alpha1 + alpha2) u • psl22E 0 3 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.theta - u.alpha2 = _; simp; ring

/-- Cartan bracket on the positive root vector $E_{21}$ of root $\alpha_2 + \alpha_3$. -/
theorem psl22_bracket_cartan_E21 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 2 1 (by decide)) =
      bilinearForm (alpha2 + alpha3) u • psl22E 2 1 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.alpha2 - -u.theta = _; simp; ring

theorem psl22_bracket_cartan_E01 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 0 1 (by decide)) =
      bilinearForm theta u • psl22E 0 1 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.theta - -u.theta = _; simp; ring

/-- Cartan bracket on the negative root vector $E_{20}$ of root $-\alpha_1$. -/
theorem psl22_bracket_cartan_E20 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 2 0 (by decide)) =
      bilinearForm (-alpha1) u • psl22E 2 0 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.alpha2 - u.theta = _; simp; ring

/-- Cartan bracket on the negative root vector $E_{32}$ of root $-\alpha_2$. -/
theorem psl22_bracket_cartan_E32 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 3 2 (by decide)) =
      bilinearForm (-alpha2) u • psl22E 3 2 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.alpha2 - -u.alpha2 = _; simp; ring

/-- Cartan bracket on the negative root vector $E_{13}$ of root $-\alpha_3$. -/
theorem psl22_bracket_cartan_E13 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 1 3 (by decide)) =
      bilinearForm (-alpha3) u • psl22E 1 3 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.theta - u.alpha2 = _; simp; ring

/-- Cartan bracket on the negative root vector $E_{30}$ of root $-(\alpha_1 + \alpha_2)$. -/
theorem psl22_bracket_cartan_E30 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 3 0 (by decide)) =
      bilinearForm (-(alpha1 + alpha2)) u • psl22E 3 0 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change u.alpha2 - u.theta = _; simp; ring

/-- Cartan bracket on the negative root vector $E_{12}$ of root $-(\alpha_2 + \alpha_3)$. -/
theorem psl22_bracket_cartan_E12 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 1 2 (by decide)) =
      bilinearForm (-(alpha2 + alpha3)) u • psl22E 1 2 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.theta - -u.alpha2 = _; simp; ring

theorem psl22_bracket_cartan_E10 (u : Cartan) :
    bracket psl22Grading (psl22CartanMap u) (psl22E 1 0 (by decide)) =
      bilinearForm (-theta) u • psl22E 1 0 (by decide) := by
  rw [psl22_bracket_cartan_psl22E]; congr 1; change -u.theta - u.theta = _; simp; ring

private lemma single_mul_single_one (i j k l : Fin 4) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
      if j = k then Matrix.single i l 1 else 0 := by
  ext r s; rw [Matrix.mul_apply]
  split_ifs with hjk
  · subst hjk
    by_cases hrl : r = i ∧ s = l
    · rcases hrl with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm])
        (fun hx ↦ absurd (Finset.mem_univ j) hx)]
      simp
    · rw [Matrix.single_apply,
        ite_eq_right_iff.mpr fun ⟨hr, hs⟩ ↦ absurd ⟨hr.symm, hs.symm⟩ hrl]
      exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [Matrix.single_apply]
        split_ifs <;> simp_all
  · exact Finset.sum_eq_zero fun x _ ↦ by
      simp only [Matrix.single_apply]
      split_ifs <;> simp_all

/-- Supertrace pairing between elementary root vectors `[E_{ij}]` and `[E_{kl}]`. -/
theorem psl22BilinForm_psl22E (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l) :
    psl22BilinForm (psl22E i j hij) (psl22E k l hkl) =
      if j = k ∧ i = l then (if i.val < 2 then 1 else -1) else 0 := by
  rw [psl22E_def, psl22E_def, psl22BilinForm_mk, sl22E_val, sl22E_val, single_mul_single_one]
  by_cases hjk : j = k
  · by_cases hil : i = l
    · subst hil
      simp only [hjk, and_self, ite_true]
      fin_cases i <;> simp [supertrace_apply]
    · simp only [hjk, hil, and_false, ite_true, ite_false]
      exact supertrace_single_ne hil
  · simp only [hjk, false_and, ite_false, map_zero]

/-- Cartan elements are orthogonal to all off-diagonal root vectors `psl22E i j`. -/
theorem psl22BilinForm_psl22CartanMap_psl22E (u : Cartan) (i j : Fin 4) (hij : i ≠ j) :
    psl22BilinForm (psl22CartanMap u) (psl22E i j hij) = 0 := by
  rw [psl22CartanMap_def, LinearMap.comp_apply, sl22CartanMap_apply, sl22DiagToPsl22_mk,
    psl22E_def, psl22BilinForm_mk, sl22E_val]
  have hmul : Matrix.diagonal ![u.theta, -u.theta, -u.alpha2, u.alpha2] *
      Matrix.single i j (1 : ℂ) =
      Matrix.single i j (![u.theta, -u.theta, -u.alpha2, u.alpha2] i) := by
    ext r s; rw [Matrix.diagonal_mul]
    simp only [Matrix.single_apply]
    split_ifs with h <;> simp [h]
  rw [hmul, supertrace_apply]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Off-diagonal root vectors `psl22E i j` are orthogonal to all Cartan elements. -/
theorem psl22BilinForm_psl22E_psl22CartanMap (i j : Fin 4) (hij : i ≠ j) (u : Cartan) :
    psl22BilinForm (psl22E i j hij) (psl22CartanMap u) = 0 := by
  rw [psl22BilinForm_supersymm (psl22E_mem_grading i j hij) (psl22CartanMap_mem_zero u),
    psl22BilinForm_psl22CartanMap_psl22E, smul_zero]

private def matRank (i : Fin 4) : ℕ := ![0, 3, 1, 2] i

private lemma matRank_inj {i j : Fin 4} (h : matRank i = matRank j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [matRank] at h <;> rfl

private def sl22ZeroOn (P : Fin 4 → Fin 4 → Prop) : Submodule ℂ sl22 where
  carrier := {x | ∀ i j : Fin 4, P i j → x.val i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by simp [hx i j hij, hy i j hij]
  smul_mem' r _ hx i j hij := by simp [hx i j hij]

private lemma coe_proj_sl22Grading (p : ZMod 2) (x : sl22) :
    (proj sl22Grading p x : Matrix (Fin 4) (Fin 4) ℂ) = projMat22 p x.val := by
  have hx : (proj sl22Grading 0 x : Matrix (Fin 4) (Fin 4) ℂ) +
      (proj sl22Grading 1 x : Matrix (Fin 4) (Fin 4) ℂ) = x.val := by
    rw [← Submodule.coe_add, proj_zero_add_proj_one]
  have h0 : (proj sl22Grading 0 x : Matrix (Fin 4) (Fin 4) ℂ) ∈ mat22Grading 0 :=
    mem_sl22Grading_iff.mp (proj_mem sl22Grading 0 x)
  have h1 : (proj sl22Grading 1 x : Matrix (Fin 4) (Fin 4) ℂ) ∈ mat22Grading 1 :=
    mem_sl22Grading_iff.mp (proj_mem sl22Grading 1 x)
  rw [← proj_mat22Grading_apply, ← hx]
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

private lemma isGradedSubmodule_sl22ZeroOn (P : Fin 4 → Fin 4 → Prop) :
    IsGradedSubmodule sl22Grading (sl22ZeroOn P) := by
  intro p x hx i j hij
  rw [coe_proj_sl22Grading]; dsimp [projMat22]; split_ifs
  · exact hx i j hij
  · rfl

private lemma sl22ZeroOn_bracket {P Q R : Fin 4 → Fin 4 → Prop}
    (ht1 : ∀ i j k, R i k → P i j ∨ Q j k) (ht2 : ∀ i j k, R i k → Q i j ∨ P j k)
    {x y : sl22} (hx : ∀ i j, P i j → x.val i j = 0)
    (hy : ∀ i j, Q i j → y.val i j = 0) : bracket sl22Grading x y ∈ sl22ZeroOn R := by
  have hmul : ∀ {X Y : Matrix (Fin 4) (Fin 4) ℂ} {U V : Fin 4 → Fin 4 → Prop},
      (∀ i j, U i j → X i j = 0) → (∀ i j, V i j → Y i j = 0) →
      (∀ i j k, R i k → U i j ∨ V j k) → ∀ i k, R i k → (X * Y) i k = 0 :=
    fun hX hY ht i k hik ↦ by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases ht i j k hik with h1 | h2
      · rw [hX i j h1, zero_mul]
      · rw [hY j k h2, mul_zero]
  let _ : LieSuperalgebra ℂ mat22Grading := ofGradedAlgebra mat22Grading
  have hsc : ∀ {A B : Matrix (Fin 4) (Fin 4) ℂ},
      (∀ r s, P r s → A r s = 0) → (∀ r s, Q r s → B r s = 0) →
      ∀ i k, R i k → bracket mat22Grading A B i k = 0 := by
    intro A B hA hB i k hik
    have hproj : ∀ (p : ZMod 2) {U : Fin 4 → Fin 4 → Prop} {M : Matrix (Fin 4) (Fin 4) ℂ},
        (∀ r s, U r s → M r s = 0) → ∀ r s, U r s → proj mat22Grading p M r s = 0 := by
      intro p U M hM r s hrs
      rw [proj_mat22Grading_apply]; dsimp [projMat22]; split_ifs <;> [exact hM r s hrs; rfl]
    rw [← proj_zero_add_proj_one mat22Grading A, ← proj_zero_add_proj_one mat22Grading B,
      map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    simp only [Matrix.add_apply,
      ofGradedAlgebra_bracket_apply_of_mem mat22Grading (proj_mem _ _ _) (proj_mem _ _ _),
      supercommutator_def, Matrix.sub_apply, units_smul_eq_int_smul, Matrix.smul_apply]
    simp_rw [hmul (hproj _ hA) (hproj _ hB) ht1 i k hik,
      hmul (hproj _ hB) (hproj _ hA) ht2 i k hik, smul_zero, sub_self, add_zero]
  intro i k hik
  change ((LieSuperalgebra.subalgebra mat22Grading isGradedSubmodule_sl22Submodule
    sl22_ofGradedAlgebra_bracket_mem).bracket x y : Matrix (Fin 4) (Fin 4) ℂ) i k = 0
  rw [coe_subalgebra_bracket]; exact hsc hx hy i k hik

private lemma isGradedSubmodule_psl22_map {S : Submodule ℂ sl22}
    (hS : IsGradedSubmodule sl22Grading S) : IsGradedSubmodule psl22Grading (S.map psl22Mk) := by
  intro p q hq; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq
  have hp : proj psl22Grading p (psl22Mk x) = psl22Mk (proj sl22Grading p x) := by
    conv_lhs => rw [← proj_zero_add_proj_one sl22Grading x]
    rw [map_add, map_add]
    have hm : ∀ r : ZMod 2, psl22Mk (proj sl22Grading r x) ∈ psl22Grading r := fun r ↦
      mem_psl22Grading_iff.mpr ⟨proj sl22Grading r x, proj_mem sl22Grading r x, rfl⟩
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [proj_of_mem_same _ (hm 0), proj_of_mem_ne _ (hm 1) (by decide), add_zero]
    · rw [proj_of_mem_ne _ (hm 0) (by decide), proj_of_mem_same _ (hm 1), zero_add]
  rw [hp]; exact Submodule.mem_map_of_mem (hS p x hx)

/-- Positive nilpotent subalgebra $\mathfrak{n}_+ \subseteq \mathfrak{psl}(2\mid 2)$. -/
def psl22PosSubmodule : Submodule ℂ psl22 :=
  (sl22ZeroOn fun i j ↦ matRank j ≤ matRank i).map psl22Mk

/-- Negative nilpotent subalgebra $\mathfrak{n}_- \subseteq \mathfrak{psl}(2\mid 2)$. -/
def psl22NegSubmodule : Submodule ℂ psl22 :=
  (sl22ZeroOn fun i j ↦ matRank i ≤ matRank j).map psl22Mk

/-- Finite Cartan subalgebra $\overline{\mathfrak{h}} \subseteq \mathfrak{psl}(2\mid 2)$. -/
def psl22CartanSubmodule : Submodule ℂ psl22 := LinearMap.range sl22DiagToPsl22

theorem mem_psl22CartanSubmodule_iff {q : psl22} :
    q ∈ psl22CartanSubmodule ↔ ∃ u : Cartan, psl22CartanMap u = q := by
  change q ∈ LinearMap.range sl22DiagToPsl22 ↔ _
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := sl22CartanEquiv.surjective w
    exact ⟨⟨0, v 0, v 1, 0⟩, by rw [psl22CartanMap_def, LinearMap.comp_apply, ← hv]; rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨sl22CartanMap u, rfl⟩

theorem psl22CartanMap_mem_psl22CartanSubmodule (u : Cartan) :
    psl22CartanMap u ∈ psl22CartanSubmodule :=
  mem_psl22CartanSubmodule_iff.mpr ⟨u, rfl⟩

theorem isGradedSubmodule_psl22PosSubmodule :
    IsGradedSubmodule psl22Grading psl22PosSubmodule :=
  isGradedSubmodule_psl22_map (isGradedSubmodule_sl22ZeroOn _)

theorem isGradedSubmodule_psl22NegSubmodule :
    IsGradedSubmodule psl22Grading psl22NegSubmodule :=
  isGradedSubmodule_psl22_map (isGradedSubmodule_sl22ZeroOn _)

theorem isGradedSubmodule_psl22CartanSubmodule :
    IsGradedSubmodule psl22Grading psl22CartanSubmodule := by
  intro p q hq; obtain ⟨u, rfl⟩ := hq
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [proj_of_mem_same _ (sl22DiagToPsl22_mem_zero u)]; exact ⟨u, rfl⟩
  · rw [proj_of_mem_ne _ (sl22DiagToPsl22_mem_zero u) (by decide)]; exact zero_mem _

theorem psl22PosSubmodule_bracket_mem {x y : psl22}
    (hx : x ∈ psl22PosSubmodule) (hy : y ∈ psl22PosSubmodule) :
    bracket psl22Grading x y ∈ psl22PosSubmodule := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
  rw [psl22_bracket_mk]
  exact Submodule.mem_map_of_mem (sl22ZeroOn_bracket
    (fun i j k (hik : matRank k ≤ matRank i) ↦ by omega)
    (fun i j k (hik : matRank k ≤ matRank i) ↦ by omega) ha hb)

theorem psl22NegSubmodule_bracket_mem {x y : psl22}
    (hx : x ∈ psl22NegSubmodule) (hy : y ∈ psl22NegSubmodule) :
    bracket psl22Grading x y ∈ psl22NegSubmodule := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
  rw [psl22_bracket_mk]
  exact Submodule.mem_map_of_mem (sl22ZeroOn_bracket
    (fun i j k (hik : matRank i ≤ matRank k) ↦ by omega)
    (fun i j k (hik : matRank i ≤ matRank k) ↦ by omega) ha hb)

theorem psl22CartanSubmodule_bracket_eq_zero {x y : psl22}
    (hx : x ∈ psl22CartanSubmodule) (hy : y ∈ psl22CartanSubmodule) :
    bracket psl22Grading x y = 0 := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine u
  obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine v
  rw [sl22DiagToPsl22_mk, sl22DiagToPsl22_mk, psl22_bracket_mk, ← map_zero psl22Mk]
  congr 1; apply Subtype.ext
  rw [sl22_bracket_of_mem (sl22Diag_mem_zero A) (sl22Diag_mem_zero B), supercommutator_def,
    koszulSign_zero_left, one_smul]
  apply Matrix.ext; intro i j; rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsum : ∀ M N : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ r s, r ≠ s → M r s = 0) → (∀ r s, r ≠ s → N r s = 0) →
      ∑ k : Fin 4, M i k * N k j = if i = j then M i i * N i i else 0 := fun M N hM hN ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      exact Finset.sum_eq_single i (fun k _ hki ↦ by rw [hM i k hki.symm, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i) h)
    · simp only [hij, ite_false]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : i = k
        · subst hki; rw [hN i j hij, mul_zero]
        · rw [hM i k hki, zero_mul]
  rw [hsum A.val B.val A.property.1 B.property.1, hsum B.val A.val B.property.1 A.property.1];
      split_ifs <;> simp [mul_comm]

theorem psl22Cartan_psl22Pos_bracket_mem {x y : psl22}
    (hx : x ∈ psl22CartanSubmodule) (hy : y ∈ psl22PosSubmodule) :
    bracket psl22Grading x y ∈ psl22PosSubmodule := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine u
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
  rw [sl22DiagToPsl22_mk, psl22_bracket_mk]
  exact Submodule.mem_map_of_mem (sl22ZeroOn_bracket
    (fun i j k (hik : matRank k ≤ matRank i) ↦ by
      by_cases hij : i = j <;> [exact Or.inr (hij ▸ hik); exact Or.inl hij])
    (fun i j k (hik : matRank k ≤ matRank i) ↦ by
      by_cases hjk : j = k <;> [exact Or.inl (hjk ▸ hik); exact Or.inr hjk])
    A.property.1 hb)

/-- The Cartan subalgebra normalizes the negative nilpotent subalgebra $\mathfrak{n}_-$. -/
theorem psl22Cartan_psl22Neg_bracket_mem {x y : psl22}
    (hx : x ∈ psl22CartanSubmodule) (hy : y ∈ psl22NegSubmodule) :
    bracket psl22Grading x y ∈ psl22NegSubmodule := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine u
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
  rw [sl22DiagToPsl22_mk, psl22_bracket_mk]
  exact Submodule.mem_map_of_mem (sl22ZeroOn_bracket
    (fun i j k (hik : matRank i ≤ matRank k) ↦ by
      by_cases hij : i = j <;> [exact Or.inr (hij ▸ hik); exact Or.inl hij])
    (fun i j k (hik : matRank i ≤ matRank k) ↦ by
      by_cases hjk : j = k <;> [exact Or.inl (hjk ▸ hik); exact Or.inr hjk])
    A.property.1 hb)

theorem psl22_eq_add_tri (q : psl22) :
    ∃ n ∈ psl22NegSubmodule, ∃ h ∈ psl22CartanSubmodule, ∃ p ∈ psl22PosSubmodule,
      q = n + h + p := by
  obtain ⟨x, rfl⟩ := psl22Mk_surjective q
  have hxstr : supertrace x.val = 0 := x.property
  let n : sl22 := ⟨Matrix.of fun i j ↦ if matRank j < matRank i then x.val i j else 0, by
    rw [mem_sl22Submodule_iff, supertrace_apply]; simp⟩
  let h : sl22Diag := ⟨Matrix.of fun i j ↦ if i = j then x.val i j else 0,
    ⟨fun i j hij ↦ by simp [hij], by rw [supertrace_apply]; simpa [supertrace_apply] using hxstr⟩⟩
  let p : sl22 := ⟨Matrix.of fun i j ↦ if matRank i < matRank j then x.val i j else 0, by
    rw [mem_sl22Submodule_iff, supertrace_apply]; simp⟩
  refine ⟨psl22Mk n, Submodule.mem_map_of_mem fun i j hij ↦ by simp [n, not_lt.mpr hij],
    sl22DiagToPsl22 (Submodule.Quotient.mk h), ⟨_, rfl⟩,
    psl22Mk p, Submodule.mem_map_of_mem fun i j hij ↦ by simp [p, not_lt.mpr hij], ?_⟩
  rw [sl22DiagToPsl22_mk, ← map_add, ← map_add]; congr 1; apply Subtype.ext; apply Matrix.ext
  intro i j; change x.val i j = n.val i j + h.val i j + p.val i j
  rcases lt_trichotomy (matRank i) (matRank j) with hlt | heq | hgt
  · have hne : i ≠ j := fun he ↦ by subst he; exact lt_irrefl _ hlt
    simp [n, h, p, hlt, hne, not_lt.mpr hlt.le]
  · obtain rfl := matRank_inj heq; simp [n, h, p]
  · have hne : i ≠ j := fun he ↦ by subst he; exact lt_irrefl _ hgt
    simp [n, h, p, hgt, hne, not_lt.mpr hgt.le]

theorem psl22_tri_unique {n h p : psl22} (hn : n ∈ psl22NegSubmodule)
    (hh : h ∈ psl22CartanSubmodule) (hp : p ∈ psl22PosSubmodule) (heq : n + h + p = 0) :
    n = 0 ∧ h = 0 ∧ p = 0 := by
  obtain ⟨N, hN, rfl⟩ := Submodule.mem_map.mp hn
  obtain ⟨u, rfl⟩ := hh; obtain ⟨H, rfl⟩ := Submodule.Quotient.mk_surjective sl22ScalarLine u
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hp
  rw [sl22DiagToPsl22_mk, ← map_add, ← map_add, psl22Mk_eq_zero_iff, mem_sl22Center_iff] at heq
  obtain ⟨c, hc⟩ := heq
  have hN0 : N = 0 := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : matRank j < matRank i
    · have hne : i ≠ j := fun he ↦ by subst he; exact lt_irrefl _ hij
      have hc0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) hc
      simp only [Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hne, smul_zero] at hc0
      rwa [H.property.1 i j hne, hP i j hij.le, add_zero, add_zero] at hc0
    · exact hN i j (not_lt.mp hij)
  have hP0 : P = 0 := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : matRank i < matRank j
    · have hne : i ≠ j := fun he ↦ by subst he; exact lt_irrefl _ hij
      have hc0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M i j) hc
      simp only [Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hne, smul_zero] at hc0
      rwa [hN i j hij.le, H.property.1 i j hne, zero_add, zero_add] at hc0
    · exact hP i j (not_lt.mp hij)
  have hH0 : sl22DiagToPsl22 (Submodule.Quotient.mk H) = 0 := by
    rw [sl22DiagToPsl22_mk, psl22Mk_eq_zero_iff, mem_sl22Center_iff]
    exact ⟨c, by simpa [hN0, hP0] using hc⟩
  exact ⟨by rw [hN0, map_zero], hH0, by rw [hP0, map_zero]⟩

private lemma sl22_offdiag_sum_apply (c : Fin 4 → Fin 4 → ℂ) (r s : Fin 4) :
    ((∑ i : Fin 4, ∑ j : Fin 4, if hij : i = j then (0 : sl22)
        else c i j • sl22E i j hij : sl22) : Matrix (Fin 4) (Fin 4) ℂ) r s =
      if r = s then 0 else c r s := by
  simp only [Fin.sum_univ_four, Submodule.coe_add, Matrix.add_apply]
  by_cases hrs : r = s
  · subst hrs; fin_cases r <;> simp [sl22E]
  · fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | simp [sl22E]

/-- Every Cartan image `psl22CartanMap u` lies in the span of the images of `theta` and `alpha2`.
-/
theorem psl22_cartan_mem_span (u : Cartan) :
    psl22CartanMap u ∈ Submodule.span ℂ {psl22CartanMap theta, psl22CartanMap alpha2} := by
  have hu : psl22CartanMap u =
      u.theta • psl22CartanMap theta + u.alpha2 • psl22CartanMap alpha2 := by
    rw [← map_smul, ← map_smul, ← map_add, psl22CartanMap_def, LinearMap.comp_apply,
      LinearMap.comp_apply]
    congr 1; rw [sl22CartanMap_apply, sl22CartanMap_apply]
    congr 1; apply Subtype.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hu]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Every element of $\mathfrak{psl}(2\mid 2)$ lies in the linear span of the Cartan basis
`{psl22CartanMap theta, psl22CartanMap alpha2}` and the off-diagonal root vectors `psl22E i j`. -/
theorem psl22_mem_span_gen (q : psl22) :
    q ∈ Submodule.span ℂ ({psl22CartanMap theta, psl22CartanMap alpha2} ∪
      {r | ∃ i j : Fin 4, ∃ hij : i ≠ j, r = psl22E i j hij}) := by
  obtain ⟨x, rfl⟩ := psl22Mk_surjective q
  have hxstr : supertrace x.val = 0 := x.property
  let H : sl22Diag := ⟨Matrix.of fun i j ↦ if i = j then x.val i j else 0,
    ⟨fun i j hij ↦ by simp [hij], by rw [supertrace_apply]; simpa [supertrace_apply] using hxstr⟩⟩
  let xoff : sl22 := ∑ i : Fin 4, ∑ j : Fin 4,
    if hij : i = j then 0 else x.val i j • sl22E i j hij
  have hx : x = ⟨H.val, H.property.2⟩ + xoff := Subtype.ext <| Matrix.ext fun r s ↦ by
    change x.val r s = H.val r s + (xoff : Matrix (Fin 4) (Fin 4) ℂ) r s
    rw [sl22_offdiag_sum_apply x.val r s]; by_cases hrs : r = s <;> simp [H, hrs]
  rw [hx, map_add]; refine add_mem ?_ ?_
  · obtain ⟨v, hv⟩ := sl22CartanEquiv.surjective (Submodule.Quotient.mk H)
    have hveq : psl22Mk ⟨H.val, H.property.2⟩ = psl22CartanMap ⟨0, v 0, v 1, 0⟩ := by
      rw [← sl22DiagToPsl22_mk, ← hv]; rfl
    rw [hveq]; exact Submodule.span_mono Set.subset_union_left (psl22_cartan_mem_span _)
  · simp only [xoff, map_sum]; refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    split_ifs with hij
    · simp
    · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, j, hij, rfl⟩))

private lemma psl22NegSubmodule_mem_span_gen {q : psl22} (hq : q ∈ psl22NegSubmodule) :
    q ∈ Submodule.span ℂ {r | ∃ i j : Fin 4, ∃ hij : matRank j < matRank i,
      r = psl22E i j fun he ↦ by subst he; exact lt_irrefl _ hij} := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq
  let xoff : sl22 := ∑ i : Fin 4, ∑ j : Fin 4,
    if hij : matRank j < matRank i then
      x.val i j • sl22E i j fun he ↦ by subst he; exact lt_irrefl _ hij
    else 0
  have hx' : x = xoff := Subtype.ext <| Matrix.ext fun r s ↦ by
    have hsum : (xoff : Matrix (Fin 4) (Fin 4) ℂ) r s =
        if matRank s < matRank r then x.val r s else 0 := by
      simp only [xoff, Fin.sum_univ_four, Submodule.coe_add, Matrix.add_apply]
      fin_cases r <;> fin_cases s <;> simp [matRank, sl22E]
    rw [hsum]; split_ifs with h
    · rfl
    · exact hx r s (not_lt.mp h)
  rw [hx']; simp only [xoff, map_sum]; refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  split_ifs with hij
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hij, rfl⟩)
  · simp

private lemma psl22PosSubmodule_mem_span_gen {q : psl22} (hq : q ∈ psl22PosSubmodule) :
    q ∈ Submodule.span ℂ {r | ∃ i j : Fin 4, ∃ hij : matRank i < matRank j,
      r = psl22E i j fun he ↦ by subst he; exact lt_irrefl _ hij} := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hq
  let xoff : sl22 := ∑ i : Fin 4, ∑ j : Fin 4,
    if hij : matRank i < matRank j then
      x.val i j • sl22E i j fun he ↦ by subst he; exact lt_irrefl _ hij
    else 0
  have hx' : x = xoff := Subtype.ext <| Matrix.ext fun r s ↦ by
    have hsum : (xoff : Matrix (Fin 4) (Fin 4) ℂ) r s =
        if matRank r < matRank s then x.val r s else 0 := by
      simp only [xoff, Fin.sum_univ_four, Submodule.coe_add, Matrix.add_apply]
      fin_cases r <;> fin_cases s <;> simp [matRank, sl22E]
    rw [hsum]; split_ifs with h
    · rfl
    · exact hx r s (not_lt.mp h)
  rw [hx']; simp only [xoff, map_sum]; refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  split_ifs with hij
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, hij, rfl⟩)
  · simp

/-- Every element of `psl22NegSubmodule` lies in the complex span of the six negative root
vectors `E₂₀, E₃₂, E₁₃, E₃₀, E₁₂, E₁₀`. -/
theorem psl22NegSubmodule_mem_span_negRoots {q : psl22} (hq : q ∈ psl22NegSubmodule) :
    q ∈ Submodule.span ℂ ({psl22E 2 0 (by decide), psl22E 3 2 (by decide),
      psl22E 1 3 (by decide), psl22E 3 0 (by decide), psl22E 1 2 (by decide),
      psl22E 1 0 (by decide)} : Set psl22) := by
  refine Submodule.span_le.mpr (fun r hr ↦ ?_) (psl22NegSubmodule_mem_span_gen hq)
  rcases hr with ⟨i, j, hij, rfl⟩
  fin_cases i <;> fin_cases j <;> simp only [matRank] at hij
  all_goals try exact absurd hij (by decide)
  all_goals exact Submodule.subset_span (by simp)

/-- Every element of `psl22PosSubmodule` lies in the complex span of the six positive root
vectors `E₀₂, E₂₃, E₃₁, E₀₃, E₂₁, E₀₁`. -/
theorem psl22PosSubmodule_mem_span_posRoots {q : psl22} (hq : q ∈ psl22PosSubmodule) :
    q ∈ Submodule.span ℂ ({psl22E 0 2 (by decide), psl22E 2 3 (by decide),
      psl22E 3 1 (by decide), psl22E 0 3 (by decide), psl22E 2 1 (by decide),
      psl22E 0 1 (by decide)} : Set psl22) := by
  refine Submodule.span_le.mpr (fun r hr ↦ ?_) (psl22PosSubmodule_mem_span_gen hq)
  rcases hr with ⟨i, j, hij, rfl⟩
  fin_cases i <;> fin_cases j <;> simp only [matRank] at hij
  all_goals try exact absurd hij (by decide)
  all_goals exact Submodule.subset_span (by simp)

private lemma psl22E_mem_psl22NegSubmodule_of_rank {i j : Fin 4} (hij : matRank j < matRank i) :
    psl22E i j (fun he ↦ by subst he; exact lt_irrefl _ hij) ∈ psl22NegSubmodule :=
  Submodule.mem_map_of_mem fun r s hrs ↦ by
    change Matrix.single i j (1 : ℂ) r s = 0
    rw [Matrix.single_apply]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact absurd hij (not_lt.mpr hrs)
    · rfl

private lemma psl22E_mem_psl22PosSubmodule_of_rank {i j : Fin 4} (hij : matRank i < matRank j) :
    psl22E i j (fun he ↦ by subst he; exact lt_irrefl _ hij) ∈ psl22PosSubmodule :=
  Submodule.mem_map_of_mem fun r s hrs ↦ by
    change Matrix.single i j (1 : ℂ) r s = 0
    rw [Matrix.single_apply]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact absurd hij (not_lt.mpr hrs)
    · rfl

/-- `psl22NegSubmodule` equals the complex span of the six negative root vectors. -/
theorem psl22NegSubmodule_eq_span_negRoots :
    psl22NegSubmodule = Submodule.span ℂ ({psl22E 2 0 (by decide), psl22E 3 2 (by decide),
      psl22E 1 3 (by decide), psl22E 3 0 (by decide), psl22E 1 2 (by decide),
      psl22E 1 0 (by decide)} : Set psl22) := by
  refine le_antisymm (fun _ hq ↦ psl22NegSubmodule_mem_span_negRoots hq)
    (Submodule.span_le.mpr ?_)
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact psl22E_mem_psl22NegSubmodule_of_rank (by simp [matRank])

/-- `psl22PosSubmodule` equals the complex span of the six positive root vectors. -/
theorem psl22PosSubmodule_eq_span_posRoots :
    psl22PosSubmodule = Submodule.span ℂ ({psl22E 0 2 (by decide), psl22E 2 3 (by decide),
      psl22E 3 1 (by decide), psl22E 0 3 (by decide), psl22E 2 1 (by decide),
      psl22E 0 1 (by decide)} : Set psl22) := by
  refine le_antisymm (fun _ hq ↦ psl22PosSubmodule_mem_span_posRoots hq)
    (Submodule.span_le.mpr ?_)
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact psl22E_mem_psl22PosSubmodule_of_rank (by simp [matRank])

end PaperLib.Algebra.Lie.AffineA11
