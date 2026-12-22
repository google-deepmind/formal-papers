/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.DynkinClassification
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.WellQuasiOrder
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Generalized Laplacians, Critical Polynomials, and Arithmetical Structures

Generalized Laplacians `diag(a) - A`, critical polynomials `det(diag(X) - A)`, arithmetical
structures on finite connected multigraphs, M-matrix inverse positivity and determinant
monotonicity (Plemmons, Lorenzini), Artin's fundamental vector, Leighton--Newman / Lorenzini
finiteness via Dickson's lemma, and Kirchhoff's matrix--tree theorem on `Graph α β`.

## Main declarations

* `Matrix.genLaplacian`, `Matrix.degreeVec`, `Matrix.graphLaplacian`, `Matrix.critPoly`,
  `Matrix.eval_critPoly`, `Matrix.critPoly_submatrix_equiv`, `Matrix.degreeOf_critPoly_le_one`,
  `Matrix.det_genLaplacian_eq_submatrix_ne_mul_sub`, `Matrix.det_genLaplacian_add_single`.
* `Matrix.IsArithmeticalStructure`, `Matrix.isArithmeticalStructure_graphLaplacian`,
  `Matrix.posSemidef_graphLaplacian`, `Matrix.IsArithmeticalStructure.{two_le_card,posSemidef,
  det_eq_zero,posDef_submatrix_ne,adjugate_ne_zero,ker_eq_zsmul,ker_strict_sign,unique_kernel,
  adjugate_eq_natCard_intCriticalGroup_smul}`.
* `Matrix.pos_inv_map_genLaplacian_of_posDef`, `Matrix.pos_adjugate_genLaplacian_of_posSemidef`,
  `Matrix.existsUnique_pos_primitive_kernel_of_posSemidef_det_zero`,
  `Matrix.det_genLaplacian_lt_of_add_nonneg_ne_zero`,
  `Matrix.posDef_genLaplacian_add_of_nonneg_ne_zero`.
* `Matrix.existsUnique_min_pos_mulVec_ge`, `Matrix.existsUnique_artin_fundamental_vector`,
  `Matrix.existsUnique_min_pos_mulVec_pos`, `Matrix.finite_genLaplacian_det_eq`,
  `Matrix.finite_isArithmeticalStructure`.
* `Graph.adjMatrixInt`, `Graph.connected_supportGraph_adjMatrixInt_iff`,
  `Graph.graphLaplacian_adjMatrixInt_eq_weightedLaplacian`,
  `Graph.natCard_intCriticalGroup_graphLaplacian_eq_spanningTreeCount`.
* Witnesses: `Matrix.completeThreeAdj`, `Matrix.pathTwoAdj`,
  `Matrix.arithmeticalStructure_completeThree_witness`,
  `Matrix.genLaplacian_pathTwo_posDef_witness`,
  `Matrix.genLaplacian_disconnected_adjugate_zero_witness`.
-/

public section
open Finset Matrix MvPolynomial
open scoped Graph

namespace Matrix
private lemma det_pos_of_posDef_int {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℤ}
    (hpd : M.PosDef) : 0 < M.det := by
  have hdet := ((posDef_map_intCast_field_iff (K := ℚ)).mp hpd).det_pos
  have heq : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := ((Int.castRingHom ℚ).map_det M).symm
  rw [heq] at hdet; exact_mod_cast hdet

private lemma isHermitian_map_intCast_of_isSymm {V K : Type*} [CommRing K] [StarRing K]
    [TrivialStar K] {M : Matrix V V ℤ} (hM : M.IsSymm) :
    (M.map (Int.cast : ℤ → K)).IsHermitian := by
  ext i j; simpa using congrArg (Int.cast : ℤ → K) (hM.apply i j)

private lemma det_diag_sub_eq_submatrix_ne {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (d : V → R) (B : Matrix V V R) (v₀ : V) :
    let val : {x // x ≠ v₀} → V := Subtype.val; let N := (Matrix.diagonal d - B).submatrix val val
    (Matrix.diagonal d - B).det = N.det * (d v₀ - B v₀ v₀) -
      (fun j : {x // x ≠ v₀} ↦ B v₀ j.val) ⬝ᵥ (N.adjugate *ᵥ fun i ↦ B i.val v₀) := by
  intro val N; rw [det_eq_submatrix_ne_mul_sub (Matrix.diagonal d - B) v₀]
  have h1 : (Matrix.diagonal d - B) v₀ v₀ = d v₀ - B v₀ v₀ := by simp
  have h2 : (fun j : {x // x ≠ v₀} ↦ (Matrix.diagonal d - B) v₀ j.val) = -fun j ↦ B v₀ j.val := by
    ext j; simp [j.property.symm]
  have h3 : (fun i : {x // x ≠ v₀} ↦ (Matrix.diagonal d - B) i.val v₀) = -fun i ↦ B i.val v₀ := by
    ext i; simp [i.property]
  rw [h1, h2, h3, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
section GenLaplacianBasic
variable {V W : Type*}
/-- The generalized Laplacian `diag(a) - A` of an integer matrix `A` with diagonal weights `a`. -/
def genLaplacian [DecidableEq V] (A : Matrix V V ℤ) (a : V → ℤ) : Matrix V V ℤ :=
  Matrix.diagonal a - A

theorem genLaplacian_def [DecidableEq V] (A : Matrix V V ℤ) (a : V → ℤ) :
    genLaplacian A a = Matrix.diagonal a - A := (rfl)

@[simp, grind =] theorem genLaplacian_apply [DecidableEq V] (A : Matrix V V ℤ) (a : V → ℤ)
    (u v : V) : genLaplacian A a u v = (if u = v then a u else 0) - A u v := by
  simp [genLaplacian_def, Matrix.diagonal_apply]

theorem genLaplacian_apply_self [DecidableEq V] {A : Matrix V V ℤ} (hDiag : ∀ v, A v v = 0)
    (a : V → ℤ) (v : V) : genLaplacian A a v v = a v := by simp [hDiag v]

theorem genLaplacian_apply_of_ne [DecidableEq V] (A : Matrix V V ℤ) (a : V → ℤ) {u v : V}
    (h : u ≠ v) : genLaplacian A a u v = -A u v := by simp [h]

theorem genLaplacian_add [DecidableEq V] (A : Matrix V V ℤ) (a b : V → ℤ) :
    genLaplacian A (a + b) = genLaplacian A a + Matrix.diagonal b := by
  ext u v; by_cases h : u = v <;> simp [h]; ring

theorem isSymm_genLaplacian [DecidableEq V] {A : Matrix V V ℤ} (hSymm : A.IsSymm) (a : V → ℤ) :
    (genLaplacian A a).IsSymm := (Matrix.isSymm_diagonal a).sub hSymm

theorem genLaplacian_submatrix_equiv [DecidableEq V] [DecidableEq W] (A : Matrix V V ℤ)
    (a : V → ℤ) (e : V ≃ W) : (genLaplacian A a).submatrix e.symm e.symm =
      genLaplacian (A.submatrix e.symm e.symm) (a ∘ e.symm) := by
  ext u v; by_cases h : u = v <;> simp [h]

@[simp] theorem genLaplacian_const_two [DecidableEq V] (A : Matrix V V ℤ) :
    genLaplacian A (fun _ ↦ 2) = A.cartanOfAdj := by ext u v; simp [cartanOfAdj_apply]

theorem genLaplacian_offDiag_nonpos [DecidableEq V] {A : Matrix V V ℤ}
    (hNonneg : ∀ u v, 0 ≤ A u v) (a : V → ℤ) {u v : V} (h : u ≠ v) : genLaplacian A a u v ≤ 0 := by
  rw [genLaplacian_apply_of_ne A a h]; linarith [hNonneg u v]

/-- The row-sum degree vector `v ↦ ∑ u, A v u` of an integer adjacency matrix `A`. -/
def degreeVec [Fintype V] (A : Matrix V V ℤ) : V → ℤ := fun v ↦ ∑ u, A v u

theorem degreeVec_def [Fintype V] (A : Matrix V V ℤ) : degreeVec A = fun v ↦ ∑ u, A v u := (rfl)

@[simp, grind =] theorem degreeVec_apply [Fintype V] (A : Matrix V V ℤ) (v : V) :
    degreeVec A v = ∑ u, A v u := (rfl)

theorem degreeVec_nonneg [Fintype V] {A : Matrix V V ℤ} (hNonneg : ∀ u v, 0 ≤ A u v) (v : V) :
    0 ≤ degreeVec A v := Finset.sum_nonneg fun u _ ↦ hNonneg v u

private lemma exists_adj_of_connected_two_le_card [Fintype V] {A : Matrix V V ℤ}
    (hConn : A.adjSupportGraph.Connected) (hCard : 2 ≤ Fintype.card V) (v : V) :
    ∃ u : V, A.adjSupportGraph.Adj v u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwv⟩ := exists_ne v; obtain ⟨p⟩ := hConn.preconnected v w
  cases p with | nil => exact absurd rfl hwv | @cons _ u _ hvu _ => exact ⟨u, hvu⟩

theorem one_le_degreeVec_of_connected [Fintype V] {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (hCard : 2 ≤ Fintype.card V)
    (v : V) : 1 ≤ degreeVec A v := by
  obtain ⟨u, hvu⟩ := exists_adj_of_connected_two_le_card hConn hCard v
  have hpos := ((supportGraph_adj_of_isSymm hSymm).mp hvu).2
  have hle := Finset.single_le_sum (fun x _ ↦ hNonneg v x) (Finset.mem_univ u)
  rw [degreeVec_apply]; omega
end GenLaplacianBasic

section GraphLaplacianAndCritPoly
variable {V W : Type*} [Fintype V] [DecidableEq V]
/-- The combinatorial graph Laplacian `diag(degreeVec A) - A`. -/
def graphLaplacian (A : Matrix V V ℤ) : Matrix V V ℤ := genLaplacian A (degreeVec A)

theorem graphLaplacian_def (A : Matrix V V ℤ) :
    graphLaplacian A = genLaplacian A (degreeVec A) := (rfl)

@[simp, grind =] theorem graphLaplacian_apply (A : Matrix V V ℤ) (u v : V) :
    graphLaplacian A u v = (if u = v then ∑ w, A u w else 0) - A u v := by simp [graphLaplacian_def]

theorem isSymm_graphLaplacian {A : Matrix V V ℤ} (hSymm : A.IsSymm) :
    (graphLaplacian A).IsSymm := isSymm_genLaplacian hSymm (degreeVec A)

theorem graphLaplacian_mulVec_one (A : Matrix V V ℤ) : graphLaplacian A *ᵥ (fun _ ↦ 1) = 0 := by
  ext u; simp only [mulVec, dotProduct, graphLaplacian_apply, mul_one, Pi.zero_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]

/-- The critical (determinantal) polynomial `det(diag(X) - A) ∈ ℤ[X_v : v ∈ V]`. -/
noncomputable def critPoly (A : Matrix V V ℤ) : MvPolynomial V ℤ :=
  (Matrix.diagonal (MvPolynomial.X (R := ℤ)) - A.map MvPolynomial.C).det

theorem critPoly_def (A : Matrix V V ℤ) :
    critPoly A = (Matrix.diagonal (MvPolynomial.X (R := ℤ)) - A.map MvPolynomial.C).det := (rfl)

/-- Evaluating `critPoly A` at `a : V → ℤ` yields `det(genLaplacian A a)`. -/
@[simp, grind =] theorem eval_critPoly (A : Matrix V V ℤ) (a : V → ℤ) :
    MvPolynomial.eval a (critPoly A) = (genLaplacian A a).det := by
  rw [critPoly_def, RingHom.map_det]; congr 1; ext u v; by_cases h : u = v <;> simp [h]

/-- Relabeling the vertices of `A` corresponds to renaming variables in `critPoly A`. -/
theorem critPoly_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V ℤ) (e : V ≃ W) :
    critPoly (A.submatrix e.symm e.symm) = MvPolynomial.rename e (critPoly A) := by
  rw [critPoly_def, critPoly_def]
  have hmap := RingHom.map_det (MvPolynomial.rename e).toRingHom
    (Matrix.diagonal (MvPolynomial.X (R := ℤ)) - A.map MvPolynomial.C)
  rw [show MvPolynomial.rename e _ = _ from hmap, RingHom.mapMatrix_apply,
    ← det_submatrix_equiv_self e.symm]
  congr 1; ext u v; by_cases h : u = v <;> simp [h]

/-- `critPoly A` has degree at most `1` in each individual variable `X v`. -/
theorem degreeOf_critPoly_le_one (A : Matrix V V ℤ) (v : V) : (critPoly A).degreeOf v ≤ 1 := by
  let M := Matrix.diagonal (MvPolynomial.X (σ := V) (R := ℤ)) - A.map MvPolynomial.C
  have hdeg_ne (i j : V) (hj : j ≠ v) : (M i j).degreeOf v = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le ?_
      (le_of_eq (degreeOf_C (A i j) v))))
    by_cases hij : i = j <;> [ (subst hij; simp [degreeOf_X_of_ne hj.symm]); simp [hij] ]
  have hdeg_self (i : V) : (M i v).degreeOf v ≤ 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le (by by_cases h : i = v <;> simp [h])
      ((degreeOf_C (A i v) v).le.trans (by omega)))
  rw [critPoly_def, Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ j : V, M (σ j) j).degreeOf v ≤
      (∏ j : V, M (σ j) j).degreeOf v := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((MvPolynomial.degreeOf_prod_le v _ _).trans ?_)
  rw [Finset.sum_eq_single v (fun j _ hj ↦ hdeg_ne (σ j) j hj) (by simp)]; exact hdeg_self (σ v)

/-- Bordered expansion of `critPoly A` linear in `X v₀`. -/
theorem critPoly_eq_submatrix_ne_mul_sub (A : Matrix V V ℤ) (v₀ : V) :
    let val : {x // x ≠ v₀} → V := Subtype.val
    let N := (Matrix.diagonal (MvPolynomial.X (R := ℤ)) - A.map MvPolynomial.C).submatrix val val
    critPoly A = N.det * (X v₀ - C (A v₀ v₀)) -
      (fun j : {x // x ≠ v₀} ↦ C (A v₀ j.val)) ⬝ᵥ (N.adjugate *ᵥ fun i ↦ C (A i.val v₀)) :=
  det_diag_sub_eq_submatrix_ne (MvPolynomial.X (R := ℤ)) (A.map MvPolynomial.C) v₀

/-- Evaluated bordered expansion of `det(genLaplacian A a)` splitting off vertex `v₀`. -/
theorem det_genLaplacian_eq_submatrix_ne_mul_sub (A : Matrix V V ℤ) (a : V → ℤ) (v₀ : V) :
    let val : {x // x ≠ v₀} → V := Subtype.val; let N := (genLaplacian A a).submatrix val val
    (genLaplacian A a).det = N.det * (a v₀ - A v₀ v₀) -
      (fun j : {x // x ≠ v₀} ↦ A v₀ j.val) ⬝ᵥ (N.adjugate *ᵥ fun i ↦ A i.val v₀) :=
  det_diag_sub_eq_submatrix_ne a A v₀

/-- Shifting `a v` by `k` changes `det(genLaplacian A a)` by `k * (genLaplacian A a).adjugate v v`.
-/
theorem det_genLaplacian_add_single (A : Matrix V V ℤ) (a : V → ℤ) (v : V) (k : ℤ) :
    (genLaplacian A (a + Pi.single v k)).det =
      (genLaplacian A a).det + k * (genLaplacian A a).adjugate v v := by
  let val : {x // x ≠ v} → V := Subtype.val
  have hsub : (genLaplacian A (a + Pi.single v k)).submatrix val val =
      (genLaplacian A a).submatrix val val := by ext i j; simp [val, Pi.single_eq_of_ne i.property]
  have h1 := det_genLaplacian_eq_submatrix_ne_mul_sub A (a + Pi.single v k) v
  have h2 := det_genLaplacian_eq_submatrix_ne_mul_sub A a v; dsimp only at h1 h2
  rw [h1, h2, show (genLaplacian A (a + Pi.single v k)).submatrix val val =
    (genLaplacian A a).submatrix val val from hsub, Pi.add_apply, Pi.single_eq_same,
    adjugate_apply_self_eq_det_submatrix_ne (genLaplacian A a) v]; ring
end GraphLaplacianAndCritPoly

section ArithmeticalStructures
variable {V W : Type*} [Fintype V] [DecidableEq V]
/-- Weighted sum-of-squares identity for `genLaplacian A a` over `ℚ` with kernel vector `R`. -/
theorem two_mul_dotProduct_genLaplacian_mulVec_rat {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (a : V → ℤ) {R : V → ℤ} (hR : ∀ v, R v ≠ 0) (hker : genLaplacian A a *ᵥ R = 0) (x : V → ℚ) :
    2 * (x ⬝ᵥ ((genLaplacian A a).map (Int.cast : ℤ → ℚ)) *ᵥ x) =
      ∑ i : V, ∑ j : V, (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) *
        (x i / (R i : ℚ) - x j / (R j : ℚ)) ^ 2 := by
  have hkerQ (i : V) : ∑ j : V, (A i j : ℚ) * (R j : ℚ) = (a i : ℚ) * (R i : ℚ) := by
    have hi := congrFun hker i
    simp only [mulVec, dotProduct, genLaplacian_apply, Pi.zero_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    exact_mod_cast (sub_eq_zero.mp hi).symm
  have hRnz (i : V) : (R i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hR i)
  have hexp (i j : V) : (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) *
      (x i / (R i : ℚ) - x j / (R j : ℚ)) ^ 2 = (x i ^ 2 / (R i : ℚ)) * ((A i j : ℚ) * (R j : ℚ)) -
        2 * ((A i j : ℚ) * x i * x j) + (x j ^ 2 / (R j : ℚ)) * ((A i j : ℚ) * (R i : ℚ)) := by
    field_simp [hRnz i, hRnz j]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, (x i ^ 2 / (R i : ℚ)) * ((A i j : ℚ) * (R j : ℚ)) =
      ∑ i, (a i : ℚ) * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hkerQ i]; field_simp [hRnz i]
  have h3 : ∑ i, ∑ j, (x j ^ 2 / (R j : ℚ)) * ((A i j : ℚ) * (R i : ℚ)) =
      ∑ j, (a j : ℚ) * x j ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ by rw [hSymm.apply j i], hkerQ j]
    field_simp [hRnz j]
  have hlhs : x ⬝ᵥ ((genLaplacian A a).map (Int.cast : ℤ → ℚ)) *ᵥ x =
      ∑ i, (a i : ℚ) * x i ^ 2 - ∑ i, ∑ j, (A i j : ℚ) * x i * x j := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j, ((if i = j then (a i : ℚ) * x i ^ 2 else 0) - (A i j : ℚ) * x i * x j)
    · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij] <;> ring
    · simp [Finset.sum_sub_distrib]
  rw [h1, h3, hlhs]; simp only [← Finset.mul_sum]; ring

/-- A symmetric nonnegative generalized Laplacian with a strictly positive kernel vector is PSD. -/
theorem posSemidef_genLaplacian_of_pos_kernel {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (a : V → ℤ) {R : V → ℤ} (hR : ∀ v, 0 < R v)
    (hker : genLaplacian A a *ᵥ R = 0) : (genLaplacian A a).PosSemidef := by
  rw [posSemidef_map_intCast_rat_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_map_intCast_of_isSymm (isSymm_genLaplacian hSymm a)) fun x ↦ ?_
  rw [star_trivial]
  have h2 := two_mul_dotProduct_genLaplacian_mulVec_rat hSymm a (fun v ↦ (hR v).ne') hker x
  have hnn : 0 ≤ ∑ i, ∑ j, (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) *
      (x i / (R i : ℚ) - x j / (R j : ℚ)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (by exact_mod_cast hNonneg i j) (by exact_mod_cast (hR i).le))
      (by exact_mod_cast (hR j).le)) (sq_nonneg _)
  linarith

/-- The combinatorial graph Laplacian `graphLaplacian A` is PSD for symmetric nonnegative `A`. -/
theorem posSemidef_graphLaplacian {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) : (graphLaplacian A).PosSemidef :=
  posSemidef_genLaplacian_of_pos_kernel hSymm hNonneg (degreeVec A)
    (fun _ ↦ Int.zero_lt_one) (graphLaplacian_mulVec_one A)

theorem exists_smul_eq_of_dotProduct_mulVec_eq_zero_rat {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (a : V → ℤ) {R : V → ℤ}
    (hR : ∀ v, 0 < R v) (hker : genLaplacian A a *ᵥ R = 0) {x : V → ℚ}
    (hx : x ⬝ᵥ ((genLaplacian A a).map (Int.cast : ℤ → ℚ)) *ᵥ x = 0) :
    ∃ c : ℚ, x = fun v ↦ c * (R v : ℚ) := by
  have hsum : ∑ i, ∑ j, (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) *
      (x i / (R i : ℚ) - x j / (R j : ℚ)) ^ 2 = 0 := by
    rw [← two_mul_dotProduct_genLaplacian_mulVec_rat hSymm a (fun v ↦ (hR v).ne') hker x, hx,
      mul_zero]
  have hnn (i j : V) : (0 : ℚ) ≤ (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) *
      (x i / (R i : ℚ) - x j / (R j : ℚ)) ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg
    (by exact_mod_cast hNonneg i j) (by exact_mod_cast (hR i).le))
    (by exact_mod_cast (hR j).le)) (sq_nonneg _)
  have hedge {i j : V} (hadj : A.adjSupportGraph.Adj i j) : x i / (R i : ℚ) = x j / (R j : ℚ) := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ hnn k l).mp hsum i (Finset.mem_univ i)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hnn i l).mp hi j (Finset.mem_univ j)
    have hpos : (0 : ℚ) < (A i j : ℚ) * (R i : ℚ) * (R j : ℚ) := mul_pos (mul_pos
      (by exact_mod_cast ((supportGraph_adj_of_isSymm hSymm).mp hadj).2)
      (by exact_mod_cast hR i)) (by exact_mod_cast hR j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hpos.ne'))
  have hwalk {u v : V} (p : A.adjSupportGraph.Walk u v) : x u / (R u : ℚ) = x v / (R v : ℚ) := by
    induction p with | nil => rfl | cons hadj _ ih => exact (hedge hadj).trans ih
  obtain ⟨v₀⟩ := hConn.nonempty
  exact ⟨x v₀ / (R v₀ : ℚ), funext fun v ↦ by
    rw [hwalk (hConn.preconnected v₀ v).some, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr (hR v).ne')]⟩

theorem ker_genLaplacian_iff_zsmul {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (a : V → ℤ) {R : V → ℤ}
    (hR : ∀ v, 0 < R v) (hprim : Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1)
    (hker : genLaplacian A a *ᵥ R = 0) (z : V → ℤ) :
    genLaplacian A a *ᵥ z = 0 ↔ ∃ c : ℤ, z = c • R := by
  refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [hc, mulVec_smul, hker, smul_zero]⟩
  have hzQ : (genLaplacian A a).map (Int.cast : ℤ → ℚ) *ᵥ (fun v ↦ (z v : ℚ)) = 0 := by
    ext i; simpa [mulVec, dotProduct] using (by exact_mod_cast congrFun hz i :
      ((∑ j, genLaplacian A a i j * z j : ℤ) : ℚ) = 0)
  obtain ⟨q, hq⟩ := exists_smul_eq_of_dotProduct_mulVec_eq_zero_rat hSymm hNonneg hConn a hR hker
    (by rw [hzQ, dotProduct_zero])
  have hden : q.den = 1 := Nat.eq_one_of_dvd_one (hprim ▸ Finset.dvd_gcd_iff.mpr fun v _ ↦ by
    have hv : (z v : ℚ) = q * (R v : ℚ) := congrFun hq v; rw [← Rat.num_div_den q] at hv
    have hmul : (q.den : ℤ) * z v = q.num * R v := by
      have hdnz : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      exact_mod_cast (by field_simp [hdnz] at hv; linarith :
        (q.den : ℚ) * (z v : ℚ) = (q.num : ℚ) * (R v : ℚ))
    exact q.reduced.symm.dvd_of_dvd_mul_left <| by
      rw [← Int.natAbs_mul, ← hmul, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _)
  have hqint : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hden]; simp
  exact ⟨q.num, funext fun v ↦ by have hv := congrFun hq v; rw [hqint] at hv; exact_mod_cast hv⟩

theorem posDef_submatrix_ne_genLaplacian_of_pos_kernel {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (a : V → ℤ) {R : V → ℤ}
    (hR : ∀ v, 0 < R v) (hker : genLaplacian A a *ᵥ R = 0) (v₀ : V) :
    ((genLaplacian A a).submatrix (Subtype.val : {x // x ≠ v₀} → V) Subtype.val).PosDef := by
  let val : {x // x ≠ v₀} → V := Subtype.val; let M := genLaplacian A a
  rw [posDef_map_intCast_field_iff (K := ℚ)]
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_map_intCast_of_isSymm ((isSymm_genLaplacian hSymm a).submatrix val)) fun y hy ↦ ?_
  let x : V → ℚ := fun v ↦ if hv : v = v₀ then 0 else y ⟨v, hv⟩
  have hsum_eq (f : V → ℚ) (hf : f v₀ = 0) : ∑ j : V, f j = ∑ j : {v // v ≠ v₀}, f j.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hf, zero_add]
    exact Finset.sum_subtype _ (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _))) f
  have hquad : star y ⬝ᵥ (((M.submatrix val val)).map (Int.cast : ℤ → ℚ)) *ᵥ y =
      x ⬝ᵥ (M.map (Int.cast : ℤ → ℚ)) *ᵥ x := by
    simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, submatrix_apply, val]
    have hinner (i : V) :
        ∑ j : V, (M i j : ℚ) * x j = ∑ j : {v // v ≠ v₀}, (M i j.val : ℚ) * y j := by
      rw [hsum_eq _ (by simp [x])]; exact Finset.sum_congr rfl fun j _ ↦ by simp [x, j.property]
    simp_rw [hinner]; rw [hsum_eq _ (by simp [x])]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [x, i.property]).symm
  have hnn : 0 ≤ x ⬝ᵥ (M.map (Int.cast : ℤ → ℚ)) *ᵥ x := by
    simpa using (posSemidef_map_intCast_rat_iff.mp
      (posSemidef_genLaplacian_of_pos_kernel hSymm hNonneg a hR hker)).dotProduct_mulVec_nonneg x
  rw [hquad]; refine lt_of_le_of_ne hnn fun h0 ↦ hy ?_
  obtain ⟨c, hc⟩ := exists_smul_eq_of_dotProduct_mulVec_eq_zero_rat hSymm hNonneg hConn a hR hker
    h0.symm
  have hc0 : c = 0 := (mul_eq_zero.mp (by simpa [x] using (congrFun hc v₀).symm)).resolve_right
    (Int.cast_ne_zero.mpr (hR v₀).ne')
  ext i; simpa [x, i.property, hc0] using congrFun hc i.val

theorem adjugate_diag_pos_of_pos_kernel {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (a : V → ℤ) {R : V → ℤ}
    (hR : ∀ v, 0 < R v) (hker : genLaplacian A a *ᵥ R = 0) (v : V) :
    0 < (genLaplacian A a).adjugate v v :=
  adjugate_apply_self_eq_det_submatrix_ne (genLaplacian A a) v ▸ det_pos_of_posDef_int
    (posDef_submatrix_ne_genLaplacian_of_pos_kernel hSymm hNonneg hConn a hR hker v)

/-- An **arithmetical structure** on a finite multigraph with adjacency matrix `A` is a pair of
positive integer vectors `(a, R)` with `gcd(R) = 1` and `(diag(a) - A) *ᵥ R = 0`. -/
def IsArithmeticalStructure (A : Matrix V V ℤ) (a R : V → ℤ) : Prop :=
  (∀ v, 1 ≤ a v) ∧ (∀ v, 1 ≤ R v) ∧ Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1 ∧
    genLaplacian A a *ᵥ R = 0

theorem isArithmeticalStructure_def (A : Matrix V V ℤ) (a R : V → ℤ) :
    IsArithmeticalStructure A a R = ((∀ v, 1 ≤ a v) ∧ (∀ v, 1 ≤ R v) ∧
      Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1 ∧ genLaplacian A a *ᵥ R = 0) := (rfl)

@[simp, grind =] theorem isArithmeticalStructure_iff (A : Matrix V V ℤ) (a R : V → ℤ) :
    IsArithmeticalStructure A a R ↔ (∀ v, 1 ≤ a v) ∧ (∀ v, 1 ≤ R v) ∧
      Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1 ∧ genLaplacian A a *ᵥ R = 0 := Iff.rfl

theorem isArithmeticalStructure_submatrix_equiv_iff [Fintype W] [DecidableEq W]
    (A : Matrix V V ℤ) (a R : V → ℤ) (e : V ≃ W) :
    IsArithmeticalStructure (A.submatrix e.symm e.symm) (a ∘ e.symm) (R ∘ e.symm) ↔
      IsArithmeticalStructure A a R := by
  have hgcd : Finset.univ.gcd (fun w : W ↦ (R (e.symm w)).natAbs) =
      Finset.univ.gcd (fun v : V ↦ (R v).natAbs) :=
    Nat.dvd_antisymm (Finset.dvd_gcd_iff.mpr fun v _ ↦ by
        simpa using Finset.gcd_dvd (f := fun w : W ↦ (R (e.symm w)).natAbs) (Finset.mem_univ (e v)))
      (Finset.dvd_gcd_iff.mpr fun w _ ↦
        Finset.gcd_dvd (f := fun v : V ↦ (R v).natAbs) (Finset.mem_univ (e.symm w)))
  have hker : genLaplacian (A.submatrix e.symm e.symm) (a ∘ e.symm) *ᵥ (R ∘ e.symm) = 0 ↔
      genLaplacian A a *ᵥ R = 0 := by
    rw [← genLaplacian_submatrix_equiv A a e]
    have hl (w : W) : ((genLaplacian A a).submatrix e.symm e.symm *ᵥ (R ∘ e.symm)) w =
        (genLaplacian A a *ᵥ R) (e.symm w) := by
      simpa [mulVec, dotProduct] using e.symm.sum_comp (fun x ↦ genLaplacian A a (e.symm w) x * R x)
    exact ⟨fun h ↦ funext fun v ↦ by simpa [hl (e v)] using congrFun h (e v),
      fun h ↦ funext fun w ↦ by rw [hl w, congrFun h (e.symm w)]; rfl⟩
  simp only [isArithmeticalStructure_iff, Function.comp_apply, hgcd, hker, e.symm.forall_congr_left]
  simp

/-- Any arithmetical structure on a nonempty loopless multigraph forces at least `2` vertices. -/
theorem IsArithmeticalStructure.two_le_card [Nonempty V] {A : Matrix V V ℤ}
    (hDiag : ∀ v, A v v = 0) {a R : V → ℤ} (h : IsArithmeticalStructure A a R) :
    2 ≤ Fintype.card V := by
  by_contra hlt; have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›; have hv := congrFun h.2.2.2 v
  rw [mulVec, dotProduct, Finset.sum_eq_single v (fun u _ hu ↦ absurd (Subsingleton.elim u v) hu)
    (by simp), genLaplacian_apply_self hDiag, Pi.zero_apply] at hv; nlinarith [h.1 v, h.2.1 v]

/-- On a connected multigraph with `2 ≤ |V|`, `(degreeVec A, 1)` is an arithmetical structure. -/
theorem isArithmeticalStructure_graphLaplacian {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (hCard : 2 ≤
      Fintype.card V) :
    IsArithmeticalStructure A (degreeVec A) (fun _ ↦ 1) :=
  let ⟨v₀⟩ := hConn.nonempty
  ⟨one_le_degreeVec_of_connected hSymm hNonneg hConn hCard, fun _ ↦ le_refl 1, Nat.eq_one_of_dvd_one
    (Finset.gcd_dvd (f := fun _ : V ↦ ((1 : ℤ)).natAbs) (Finset.mem_univ v₀)),
    graphLaplacian_mulVec_one A⟩

/-- **Lorenzini (1989):** `genLaplacian A a` is PSD for every arithmetical structure `(a, R)`. -/
theorem IsArithmeticalStructure.posSemidef {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) {a R : V → ℤ} (h : IsArithmeticalStructure A a R) :
    (genLaplacian A a).PosSemidef :=
  posSemidef_genLaplacian_of_pos_kernel hSymm hNonneg a (fun v ↦ by linarith [h.2.1 v]) h.2.2.2

theorem IsArithmeticalStructure.det_eq_zero [Nonempty V] {A : Matrix V V ℤ} {a R : V → ℤ}
    (h : IsArithmeticalStructure A a R) : (genLaplacian A a).det = 0 :=
  let ⟨v₀⟩ := ‹Nonempty V›
  exists_mulVec_eq_zero_iff.mp ⟨R, fun h0 ↦ by have := h.2.1 v₀; simp [h0] at this, h.2.2.2⟩

theorem IsArithmeticalStructure.posDef_submatrix_ne {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a R : V → ℤ}
    (h : IsArithmeticalStructure A a R) (v₀ : V) :
    ((genLaplacian A a).submatrix (Subtype.val : {x // x ≠ v₀} → V) Subtype.val).PosDef :=
  posDef_submatrix_ne_genLaplacian_of_pos_kernel hSymm hNonneg hConn a
    (fun v ↦ by linarith [h.2.1 v]) h.2.2.2 v₀

theorem IsArithmeticalStructure.adjugate_ne_zero {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a R : V → ℤ}
    (h : IsArithmeticalStructure A a R) : (genLaplacian A a).adjugate ≠ 0 := fun h0 ↦ by
  obtain ⟨v₀⟩ := hConn.nonempty
  have := adjugate_diag_pos_of_pos_kernel hSymm hNonneg hConn a
    (fun v ↦ by linarith [h.2.1 v]) h.2.2.2 v₀; simp [h0] at this

theorem IsArithmeticalStructure.ker_eq_zsmul {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a R : V → ℤ}
    (h : IsArithmeticalStructure A a R) (z : V → ℤ) :
    genLaplacian A a *ᵥ z = 0 ↔ ∃ c : ℤ, z = c • R :=
  ker_genLaplacian_iff_zsmul hSymm hNonneg hConn a (fun v ↦ by linarith [h.2.1 v])
    h.2.2.1 h.2.2.2 z

theorem IsArithmeticalStructure.ker_strict_sign {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a R : V → ℤ}
    (h : IsArithmeticalStructure A a R) {z : V → ℤ} (hz0 : z ≠ 0)
    (hker : genLaplacian A a *ᵥ z = 0) : (∀ v, 0 < z v) ∨ (∀ v, z v < 0) := by
  obtain ⟨c, rfl⟩ := (h.ker_eq_zsmul hSymm hNonneg hConn z).mp hker
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact Or.inr fun v ↦ mul_neg_of_neg_of_pos hc (by linarith [h.2.1 v])
  · exact absurd (zero_smul ℤ R) hz0
  · exact Or.inl fun v ↦ mul_pos hc (by linarith [h.2.1 v])

/-- **Lorenzini (1989), adjugate formula:** `M.adjugate = |Φ_M| • vecMulVec R R`. -/
theorem IsArithmeticalStructure.adjugate_eq_natCard_intCriticalGroup_smul {A : Matrix V V ℤ}
    (hSymm : A.IsSymm) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected)
    {a R : V → ℤ} (h : IsArithmeticalStructure A a R) : (genLaplacian A a).adjugate =
      (Nat.card (intCriticalGroup (genLaplacian A a)) : ℤ) • vecMulVec R R :=
  have := hConn.nonempty
  adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec (h.posSemidef hSymm hNonneg) h.det_eq_zero
    (h.adjugate_ne_zero hSymm hNonneg hConn) h.2.2.2 h.2.2.1

omit [DecidableEq V] in
private lemma eq_of_pos_primitive_smul [Nonempty V] {R₁ R₂ : V → ℤ} {c : ℤ}
    (h₁ : ∀ v, 0 < R₁ v) (h₂ : ∀ v, 0 < R₂ v)
    (hg₁ : Finset.univ.gcd (fun v ↦ (R₁ v).natAbs) = 1)
    (hg₂ : Finset.univ.gcd (fun v ↦ (R₂ v).natAbs) = 1) (hc : R₂ = c • R₁) : R₁ = R₂ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc_pos : 0 < c := by have hv := congrFun hc v₀; simp at hv; nlinarith [h₁ v₀, h₂ v₀]
  have hgcd : c.natAbs = 1 := by
    rw [hc, show (fun v ↦ ((c • R₁) v).natAbs) = fun v ↦ c.natAbs * (R₁ v).natAbs by
      ext v; simp [Int.natAbs_mul], Finset.gcd_mul_left, hg₁, mul_one] at hg₂; simpa using hg₂
  rw [hc, show c = 1 by omega, one_smul]

theorem IsArithmeticalStructure.unique_kernel {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a R₁ R₂ : V → ℤ}
    (h₁ : IsArithmeticalStructure A a R₁) (h₂ : IsArithmeticalStructure A a R₂) : R₁ = R₂ :=
  have := hConn.nonempty
  let ⟨_, hc⟩ := (h₁.ker_eq_zsmul hSymm hNonneg hConn R₂).mp h₂.2.2.2
  eq_of_pos_primitive_smul (fun v ↦ by linarith [h₁.2.1 v]) (fun v ↦ by linarith [h₂.2.1 v])
    h₁.2.2.1 h₂.2.2.1 hc
end ArithmeticalStructures

section ClassicalMMatrix
private lemma forall_pos_of_nonneg_mulVec_nonneg {V K : Type*} [Fintype V] [DecidableEq V]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (a : V → ℤ) {x : V → K}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_ne : x ≠ 0)
    (hMx : ∀ v, 0 ≤ ((genLaplacian A a).map (Int.cast : ℤ → K) *ᵥ x) v) (v : V) : 0 < x v := by
  have hstep {u w : V} (hadj : A.adjSupportGraph.Adj u w) (hu : x u = 0) : x w = 0 := by
    have hApos : (0 : K) < (A u w : K) :=
      Int.cast_pos.mpr ((supportGraph_adj_of_isSymm hSymm).mp hadj).2
    have h0 := hMx u
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hu, mul_zero,
      zero_add] at h0
    have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ w⟩
    have hle : ∑ z ∈ Finset.univ.erase u,
        ((genLaplacian A a).map (Int.cast : ℤ → K)) u z * x z ≤ -(A u w : K) * x w := by
      rw [← Finset.add_sum_erase _ _ hw_mem, Matrix.map_apply, genLaplacian_apply_of_ne A a hadj.ne,
        Int.cast_neg]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun z hz ↦ ?_)
      rw [Matrix.map_apply, genLaplacian_apply_of_ne A a
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1.symm, Int.cast_neg]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by exact_mod_cast hNonneg u z))
        (hx_nn z)
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hApos) (hx_nn w)
  have hwalk {u w : V} (p : A.adjSupportGraph.Walk u w) (hu : x u = 0) : x w = 0 := by
    induction p with | nil => exact hu | cons hadj _ ih => exact ih (hstep hadj hu)
  exact lt_of_le_of_ne (hx_nn v) fun hv0 ↦ hx_ne (funext fun w ↦
    hwalk (hConn.preconnected v w).some hv0.symm)

section FintypeMMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem nonneg_of_posDef_genLaplacian_mulVec_nonneg {K : Type*} [Field K] [LinearOrder K]
    [StarRing K] [StarOrderedRing K] {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) {a : V → ℤ} (hpd : (genLaplacian A a).PosDef) {x : V → K}
    (hMx : ∀ v, 0 ≤ ((genLaplacian A a).map (Int.cast : ℤ → K) *ᵥ x) v) (v : V) : 0 ≤ x v := by
  let MK : Matrix V V K := (genLaplacian A a).map (Int.cast : ℤ → K)
  have hsymK : MK.IsSymm := isHermitian_iff_isSymm.mp
    (isHermitian_map_intCast_of_isSymm (isSymm_genLaplacian hSymm a))
  have hoff : ∀ i j, i ≠ j → MK i j ≤ 0 := fun i j hij ↦ by
    change ((genLaplacian A a i j : ℤ) : K) ≤ 0
    rw [genLaplacian_apply_of_ne A a hij, Int.cast_neg]
    exact neg_nonpos.mpr (by exact_mod_cast hNonneg i j)
  have hnp : x⁻ ⬝ᵥ MK *ᵥ x⁺ ≤ 0 := by
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, hsymK.eq]
    exact posPart_dotProduct_mulVec_negPart_nonpos hoff x
  have hneg_nn : 0 ≤ x⁻ ⬝ᵥ MK *ᵥ x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (negPart_nonneg x i) (hMx i)
  have hsplit : x⁻ ⬝ᵥ MK *ᵥ x = x⁻ ⬝ᵥ MK *ᵥ x⁺ - x⁻ ⬝ᵥ MK *ᵥ x⁻ := by
    calc x⁻ ⬝ᵥ MK *ᵥ x = x⁻ ⬝ᵥ MK *ᵥ (x⁺ - x⁻) := by rw [posPart_sub_negPart]
      _ = x⁻ ⬝ᵥ MK *ᵥ x⁺ - x⁻ ⬝ᵥ MK *ᵥ x⁻ := by rw [mulVec_sub, dotProduct_sub]
  have hxneg0 : x⁻ = 0 := by
    by_contra hne
    have hpos := ((posDef_map_intCast_field_iff (K := K)).mp hpd).dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos; linarith
  exact negPart_eq_zero.mp (by simpa using congrFun hxneg0 v)

/-- **Plemmons [F15]:** `(M.map Int.cast)⁻¹` is strictly positive for connected PD `M`. -/
theorem pos_inv_map_genLaplacian_of_posDef {K : Type*} [Field K] [LinearOrder K] [StarRing K]
    [StarOrderedRing K] {A : Matrix V V ℤ} (hSymm : A.IsSymm) (hNonneg : ∀ u v, 0 ≤ A u v)
    (hConn : A.adjSupportGraph.Connected) {a : V → ℤ} (hpd : (genLaplacian A a).PosDef) (i j : V) :
    0 < ((genLaplacian A a).map (Int.cast : ℤ → K))⁻¹ i j := by
  let MK : Matrix V V K := (genLaplacian A a).map (Int.cast : ℤ → K)
  let x : V → K := fun k ↦ MK⁻¹ k j
  have hMx : MK *ᵥ x = Pi.single j 1 := by
    have hunit : IsUnit MK.det :=
      isUnit_iff_ne_zero.mpr ((posDef_map_intCast_field_iff (K := K)).mp hpd).det_pos.ne'
    have : x = MK⁻¹ *ᵥ Pi.single j 1 := by ext k; simp [x, mulVec, dotProduct, Pi.single_apply]
    rw [this, mulVec_mulVec, mul_nonsing_inv MK hunit, one_mulVec]
  have hMx_nn (k : V) : 0 ≤ (MK *ᵥ x) k := by rw [hMx]; by_cases hk : k = j <;> simp [hk]
  exact forall_pos_of_nonneg_mulVec_nonneg hSymm hNonneg hConn a
    (nonneg_of_posDef_genLaplacian_mulVec_nonneg hSymm hNonneg hpd hMx_nn)
    (fun h0 ↦ by have := congrFun hMx j; simp [h0] at this) hMx_nn i

/-- **Plemmons [F15]:** `M.adjugate` is entrywise strictly positive for connected PD `M`. -/
theorem pos_adjugate_genLaplacian_of_posDef {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpd : (genLaplacian A a).PosDef) (i j : V) : 0 < (genLaplacian A a).adjugate i j := by
  let MQ : Matrix V V ℚ := (genLaplacian A a).map (Int.cast : ℤ → ℚ)
  have hdet : 0 < MQ.det := ((posDef_map_intCast_field_iff (K := ℚ)).mp hpd).det_pos
  have hadj_eq : MQ.adjugate i j = MQ.det * MQ⁻¹ i j := by
    rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      mul_inv_cancel_left₀ hdet.ne']
  have hcast : ((genLaplacian A a).adjugate i j : ℚ) = MQ.adjugate i j := by
    simpa [MQ] using congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (genLaplacian A a)) i) j
  exact_mod_cast (hcast.symm ▸ hadj_eq ▸ mul_pos hdet
    (pos_inv_map_genLaplacian_of_posDef (K := ℚ) hSymm hNonneg hConn hpd i j) : (0 : ℚ) < _)

/-- **Lorenzini (1989):** A connected singular PSD generalized Laplacian admits a unique strictly
positive primitive integer kernel vector `R`. -/
theorem existsUnique_pos_primitive_kernel_of_posSemidef_det_zero {A : Matrix V V ℤ}
    (hSymm : A.IsSymm) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected)
    {a : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef) (hdet : (genLaplacian A a).det = 0) :
    ∃! R : V → ℤ, (∀ v, 0 < R v) ∧ Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1 ∧
      genLaplacian A a *ᵥ R = 0 := by
  let M := genLaplacian A a; obtain ⟨x, hx_ne, hMx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  let y : V → ℤ := fun v ↦ |x v|
  have hy_quad_zero : y ⬝ᵥ M *ᵥ y = 0 := by
    refine le_antisymm ?_ (by simpa using hpsd.dotProduct_mulVec_nonneg y)
    rw [← dotProduct_zero x, ← hMx]; simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · exact le_of_eq (by dsimp only [y]; linear_combination M i i * abs_mul_abs_self (x i))
    · have := genLaplacian_offDiag_nonpos hNonneg a hij
      have : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
      dsimp only [y]; nlinarith
  have hMy : M *ᵥ y = 0 := by
    let yR : V → ℝ := fun v ↦ (y v : ℝ)
    have hqR : star yR ⬝ᵥ (M.map (Int.cast : ℤ → ℝ)) *ᵥ yR = 0 := by
      simpa [yR, star_trivial, dotProduct, mulVec] using
        (by exact_mod_cast hy_quad_zero : ((y ⬝ᵥ M *ᵥ y : ℤ) : ℝ) = 0)
    have hMR := (posSemidef_map_intCast_real_iff.mp hpsd).dotProduct_mulVec_zero_iff.mp hqR
    ext i; have hi := congrFun hMR i
    simp only [yR, mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi; exact_mod_cast hi
  have hy_pos : ∀ v, 0 < y v :=
    forall_pos_of_nonneg_mulVec_nonneg (K := ℤ) hSymm hNonneg hConn a (fun _ ↦ abs_nonneg _)
      (fun h0 ↦ hx_ne (funext fun v ↦ abs_eq_zero.mp (congrFun h0 v))) fun u ↦ by
        have hid : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp
        change ((M.map (Int.cast : ℤ → ℤ)) *ᵥ y) u ≥ 0; rw [hid, hMy]; rfl
  let g : ℕ := Finset.univ.gcd (fun v ↦ (y v).natAbs); obtain ⟨v₀⟩ := hConn.nonempty
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have := (Finset.gcd_eq_zero_iff.mp h0) v₀ (Finset.mem_univ v₀); have := hy_pos v₀; omega
  let R : V → ℤ := fun v ↦ y v / (g : ℤ)
  have hRg (v : V) : (g : ℤ) * R v = y v := Int.mul_ediv_cancel'
    (Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun u ↦ (y u).natAbs) (Finset.mem_univ v)))
  have hR_pos (v : V) : 0 < R v := by nlinarith [hy_pos v, hRg v, Nat.cast_pos (α := ℤ).mpr hg_pos]
  have hR_prim : Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1 :=
    Nat.eq_of_mul_eq_mul_left hg_pos <| by
      have heq : (fun v ↦ (y v).natAbs) = fun v ↦ g * (R v).natAbs := by
        ext v; rw [← hRg v, Int.natAbs_mul, Int.natAbs_natCast]
      have hmul : g = g * Finset.univ.gcd (fun v ↦ (R v).natAbs) := by
        change Finset.univ.gcd (fun v ↦ (y v).natAbs) = _; rw [heq, Finset.gcd_mul_left]; simp
      omega
  have hR_ker : M *ᵥ R = 0 := by
    ext i; have h1 := (mulVec_smul M (g : ℤ) R).symm
    rw [show (g : ℤ) • R = y from funext hRg, hMy] at h1
    exact (mul_eq_zero.mp (congrFun h1 i)).resolve_left (Int.natCast_ne_zero.mpr hg_pos.ne')
  have := hConn.nonempty
  exact ⟨R, ⟨hR_pos, hR_prim, hR_ker⟩, fun R' ⟨hR'_pos, hR'_prim, hR'_ker⟩ ↦
    let ⟨c, hc⟩ := (ker_genLaplacian_iff_zsmul hSymm hNonneg hConn a hR_pos hR_prim hR_ker R').mp
      hR'_ker
    (eq_of_pos_primitive_smul hR_pos hR'_pos hR_prim hR'_prim hc).symm⟩

theorem adjugate_eq_of_posSemidef_det_zero {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpsd : (genLaplacian A a).PosSemidef) (hdet : (genLaplacian A a).det = 0) {R : V → ℤ}
    (hR : ∀ v, 0 < R v) (hprim : Finset.univ.gcd (fun v ↦ (R v).natAbs) = 1)
    (hker : genLaplacian A a *ᵥ R = 0) : (genLaplacian A a).adjugate ≠ 0 ∧
      (genLaplacian A a).adjugate =
        (Nat.card (intCriticalGroup (genLaplacian A a)) : ℤ) • vecMulVec R R := by
  obtain ⟨v₀⟩ := hConn.nonempty
  have hadj : (genLaplacian A a).adjugate ≠ 0 := fun h0 ↦ by
    have := adjugate_diag_pos_of_pos_kernel hSymm hNonneg hConn a hR hker v₀; simp [h0] at this
  exact ⟨hadj, adjugate_eq_natCard_intCriticalGroup_smul_vecMulVec hpsd hdet hadj hker hprim⟩

theorem isArithmeticalStructure_of_posSemidef_det_zero {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (hCard : 2 ≤ Fintype.card V)
    {a : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef) (hdet : (genLaplacian A a).det = 0) :
    ∃! R : V → ℤ, IsArithmeticalStructure A a R := by
  obtain ⟨R, ⟨hR_pos, hR_prim, hR_ker⟩, huniq⟩ :=
    existsUnique_pos_primitive_kernel_of_posSemidef_det_zero hSymm hNonneg hConn hpsd hdet
  have ha_pos (v : V) : 1 ≤ a v := by
    obtain ⟨u, hvu⟩ := exists_adj_of_connected_two_le_card hConn hCard v
    have hkerv := congrFun hR_ker v
    simp only [mulVec, dotProduct, genLaplacian_apply, Pi.zero_apply, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hkerv
    have hsum_pos : 0 < ∑ x, A v x * R x := lt_of_lt_of_le
      (mul_pos ((supportGraph_adj_of_isSymm hSymm).mp hvu).2 (hR_pos u))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hNonneg v x) (hR_pos x).le) (Finset.mem_univ u))
    nlinarith [hR_pos v, show a v * R v = ∑ x, A v x * R x by omega]
  exact ⟨R, ⟨ha_pos, fun v ↦ by linarith [hR_pos v], hR_prim, hR_ker⟩,
    fun R' hR' ↦ huniq R' ⟨fun v ↦ by linarith [hR'.2.1 v], hR'.2.2.1, hR'.2.2.2⟩⟩

/-- **Unified adjugate positivity:** every PSD `genLaplacian A a` on connected `A` has strictly
positive adjugate entries. -/
theorem pos_adjugate_genLaplacian_of_posSemidef {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpsd : (genLaplacian A a).PosSemidef) (i j : V) : 0 < (genLaplacian A a).adjugate i j := by
  by_cases hdet : (genLaplacian A a).det = 0
  · obtain ⟨R, ⟨hR_pos, hR_prim, hR_ker⟩, -⟩ :=
      existsUnique_pos_primitive_kernel_of_posSemidef_det_zero hSymm hNonneg hConn hpsd hdet
    obtain ⟨-, hadj_eq⟩ :=
      adjugate_eq_of_posSemidef_det_zero hSymm hNonneg hConn hpsd hdet hR_pos hR_prim hR_ker
    have : Finite (intCriticalGroup (genLaplacian A a)) := finite_intCriticalGroup _
    rw [hadj_eq, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (mul_pos (hR_pos i) (hR_pos j))
  · exact pos_adjugate_genLaplacian_of_posDef hSymm hNonneg hConn
      (hpsd.posDef_iff_det_ne_zero_int.mpr hdet) i j
end FintypeMMatrix

theorem posSemidef_genLaplacian_add_of_nonneg {V : Type*} [DecidableEq V] {A : Matrix V V ℤ}
    {a b : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef) (hb : ∀ v, 0 ≤ b v) :
    (genLaplacian A (a + b)).PosSemidef := by
  rw [genLaplacian_add]; exact hpsd.add (posSemidef_diagonal_iff.mpr hb)

theorem det_genLaplacian_le_of_add_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℤ} {a b : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef) (hb : ∀ v, 0 ≤ b v) :
    (genLaplacian A a).det ≤ (genLaplacian A (a + b)).det := by
  let g : V → (V → ℤ) := fun w ↦ Pi.single w (b w)
  have haux (s : Finset V) : (genLaplacian A a).det ≤ (genLaplacian A (a + ∑ w ∈ s, g w)).det := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      have hpsd_s := posSemidef_genLaplacian_add_of_nonneg (b := ∑ w ∈ s, g w) hpsd fun u ↦ by
        simp only [Finset.sum_apply, g, Pi.single_apply]
        exact Finset.sum_nonneg fun w _ ↦ by split_ifs <;> [exact hb w; exact le_refl 0]
      rw [Finset.sum_insert hv, add_comm (g v), ← add_assoc, show g v = Pi.single v (b v) from rfl,
        det_genLaplacian_add_single]
      linarith [mul_nonneg (hb v) (hpsd_s.adjugate_diag_nonneg v)]
  rw [show b = ∑ w : V, g w by ext u; simp [g, Finset.sum_apply, Pi.single_apply]]
  exact haux Finset.univ

/-- **Plemmons [A3]:** adding a nonzero nonnegative `b` strictly increases `det(genLaplacian A a)`.
-/
theorem det_genLaplacian_lt_of_add_nonneg_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℤ} (hSymm : A.IsSymm) (hNonneg : ∀ u v, 0 ≤ A u v)
    (hConn : A.adjSupportGraph.Connected) {a b : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef)
    (hb : ∀ v, 0 ≤ b v) (hb_pos : ∃ v, 0 < b v) :
    (genLaplacian A a).det < (genLaplacian A (a + b)).det := by
  obtain ⟨v₀, hv₀⟩ := hb_pos; let b' : V → ℤ := Function.update b v₀ 0
  have hb_split : b = Pi.single v₀ (b v₀) + b' := by ext u; by_cases h : u = v₀ <;> simp [b', h]
  have h1_lt : (genLaplacian A a).det < (genLaplacian A (a + Pi.single v₀ (b v₀))).det := by
    rw [det_genLaplacian_add_single]
    linarith [mul_pos hv₀ (pos_adjugate_genLaplacian_of_posSemidef hSymm hNonneg hConn hpsd v₀ v₀)]
  have h1_psd := posSemidef_genLaplacian_add_of_nonneg hpsd (b := Pi.single v₀ (b v₀)) fun u ↦ by
    by_cases h : u = v₀ <;> [ (rw [h, Pi.single_eq_same]; exact hb v₀); rw [Pi.single_eq_of_ne h] ]
  rw [hb_split, ← add_assoc]
  exact lt_of_lt_of_le h1_lt (det_genLaplacian_le_of_add_nonneg h1_psd fun u ↦ by
    by_cases h : u = v₀ <;> [simp [b', h]; simp [b', h, hb u]])

/-- **Plemmons [A3]:** adding a nonzero nonnegative `b` makes PSD `genLaplacian A a` strictly PD. -/
theorem posDef_genLaplacian_add_of_nonneg_ne_zero {V : Type*} [Finite V] [DecidableEq V]
    {A : Matrix V V ℤ} (hSymm : A.IsSymm) (hNonneg : ∀ u v, 0 ≤ A u v)
    (hConn : A.adjSupportGraph.Connected) {a b : V → ℤ} (hpsd : (genLaplacian A a).PosSemidef)
    (hb : ∀ v, 0 ≤ b v) (hb_pos : ∃ v, 0 < b v) : (genLaplacian A (a + b)).PosDef := by
  have _i : Fintype V := Fintype.ofFinite V
  have hlt := det_genLaplacian_lt_of_add_nonneg_ne_zero hSymm hNonneg hConn hpsd hb hb_pos
  have hnn := hpsd.det_nonneg_of_int
  exact (posSemidef_genLaplacian_add_of_nonneg hpsd hb).posDef_iff_det_ne_zero_int.mpr (by omega)
end ClassicalMMatrix

section ArtinAndFiniteness
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Unique componentwise minimum in `{R : V → ℤ | (∀ v, 1 ≤ R v) ∧ (∀ v, c v ≤ (M *ᵥ R) v)}` for
connected PD `M = genLaplacian A a` and arbitrary `c : V → ℤ`. -/
theorem existsUnique_min_pos_mulVec_ge {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpd : (genLaplacian A a).PosDef) (c : V → ℤ) :
    ∃! Z : V → ℤ, ((∀ v, 1 ≤ Z v) ∧ ∀ v, c v ≤ (genLaplacian A a *ᵥ Z) v) ∧
      ∀ R : V → ℤ, (∀ v, 1 ≤ R v) → (∀ v, c v ≤ (genLaplacian A a *ᵥ R) v) → ∀ v, Z v ≤ R v := by
  classical
  let M := genLaplacian A a; let S : Set (V → ℤ) := {R | (∀ v, 1 ≤ R v) ∧ ∀ v, c v ≤ (M *ᵥ R) v}
  have hneS : S.Nonempty := by
    let w : V → ℤ := fun v ↦ max 1 (c v)
    refine ⟨M.adjugate *ᵥ w, fun v ↦ ?_, fun v ↦ ?_⟩
    · have hadj (u : V) : 1 ≤ M.adjugate v u :=
        pos_adjugate_genLaplacian_of_posDef hSymm hNonneg hConn hpd v u
      have hv_ge : M.adjugate v v * w v ≤ ∑ u, M.adjugate v u * w u :=
        Finset.single_le_sum (fun u _ ↦ mul_nonneg (zero_le_one.trans (hadj u))
          (zero_le_one.trans (le_max_left 1 (c u)))) (Finset.mem_univ v)
      change 1 ≤ ∑ u, M.adjugate v u * w u; nlinarith [hadj v, le_max_left 1 (c v), hv_ge]
    · rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
      nlinarith [det_pos_of_posDef_int hpd, le_max_left 1 (c v), le_max_right 1 (c v)]
  have hinf : ∀ R₁ ∈ S, ∀ R₂ ∈ S, (R₁ ⊓ R₂) ∈ S := by
    have hstep (R₁ R₂ : V → ℤ) (h1b : ∀ v, c v ≤ (M *ᵥ R₁) v) (v : V) (hle : R₁ v ≤ R₂ v) :
        c v ≤ (M *ᵥ (R₁ ⊓ R₂)) v := (h1b v).trans (Finset.sum_le_sum fun u _ ↦ by
      rcases eq_or_ne u v with rfl | huv
      · simp [Pi.inf_apply, min_eq_left hle]
      · exact mul_le_mul_of_nonpos_left (inf_le_left (a := R₁ u) (b := R₂ u))
          (genLaplacian_offDiag_nonpos hNonneg a huv.symm))
    rintro R₁ ⟨h1a, h1b⟩ R₂ ⟨h2a, h2b⟩
    exact ⟨fun v ↦ le_inf (h1a v) (h2a v), fun v ↦ (le_total (R₁ v) (R₂ v)).elim
      (hstep R₁ R₂ h1b v) fun hle ↦ inf_comm R₁ R₂ ▸ hstep R₂ R₁ h2b v hle⟩
  have hex_coord (v : V) : ∃ R ∈ S, ∀ T ∈ S, R v ≤ T v := by
    obtain ⟨R₀, hR₀⟩ := hneS
    have hs : ∃ k : ℕ, ∃ R ∈ S, (R v - 1).toNat = k := ⟨(R₀ v - 1).toNat, R₀, hR₀, rfl⟩
    obtain ⟨R, hRS, _⟩ := Nat.find_spec hs
    exact ⟨R, hRS, fun T hTS ↦ by
      have := Nat.find_min' hs ⟨T, hTS, rfl⟩; have := hRS.1 v; have := hTS.1 v; omega⟩
  choose Rf hRfS hRf_min using hex_coord
  obtain ⟨v₀⟩ := hConn.nonempty; have huniv : (Finset.univ : Finset V).Nonempty := ⟨v₀, mem_univ _⟩
  have hfin_inf : ∀ {s : Finset V} (hs : s.Nonempty), s.inf' hs Rf ∈ S := by
    intro s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton v => simpa using hRfS v
    | cons v s hv hs ih => simpa only [Finset.inf'_cons hs] using hinf _ (hRfS v) _ ih
  have hZS : Finset.univ.inf' huniv Rf ∈ S := hfin_inf huniv
  have hleZ (T : V → ℤ) (hTS : T ∈ S) (u : V) : Finset.univ.inf' huniv Rf u ≤ T u :=
    (Finset.inf'_apply huniv Rf u).le.trans
      ((Finset.inf'_le (fun v ↦ Rf v u) (mem_univ u)).trans (hRf_min u T hTS))
  exact ⟨Finset.univ.inf' huniv Rf, ⟨hZS, fun R hR1 hR2 ↦ hleZ R ⟨hR1, hR2⟩⟩,
    fun Z' ⟨hZ'S, hZ'min⟩ ↦ funext fun u ↦ le_antisymm (hZ'min _ hZS.1 hZS.2 u) (hleZ Z' hZ'S u)⟩

/-- **Artin's fundamental vector (`c = 0`)**: unique minimal positive `Z` with `0 ≤ M *ᵥ Z`. -/
theorem existsUnique_artin_fundamental_vector {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpd : (genLaplacian A a).PosDef) :
    ∃! Z : V → ℤ, ((∀ v, 1 ≤ Z v) ∧ ∀ v, 0 ≤ (genLaplacian A a *ᵥ Z) v) ∧
      ∀ R : V → ℤ, (∀ v, 1 ≤ R v) → (∀ v, 0 ≤ (genLaplacian A a *ᵥ R) v) → ∀ v, Z v ≤ R v :=
  existsUnique_min_pos_mulVec_ge hSymm hNonneg hConn hpd 0

/-- **Strict positive Artin minimum (`c = 1`)**: unique minimal positive `Z` with `0 < M *ᵥ Z`. -/
theorem existsUnique_min_pos_mulVec_pos {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) {a : V → ℤ}
    (hpd : (genLaplacian A a).PosDef) :
    ∃! Z : V → ℤ, ((∀ v, 1 ≤ Z v) ∧ ∀ v, 0 < (genLaplacian A a *ᵥ Z) v) ∧
      ∀ R : V → ℤ, (∀ v, 1 ≤ R v) → (∀ v, 0 < (genLaplacian A a *ᵥ R) v) → ∀ v, Z v ≤ R v := by
  simpa only [show ∀ x : ℤ, (1 : ℤ) ≤ x ↔ 0 < x by intro x; omega] using
    existsUnique_min_pos_mulVec_ge hSymm hNonneg hConn hpd (fun _ ↦ 1)

theorem finite_genLaplacian_det_eq_of_lower_bound {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (m : V → ℤ) (w : ℤ) :
    {a : V → ℤ | (∀ v, m v ≤ a v) ∧ (genLaplacian A a).PosSemidef ∧
      (genLaplacian A a).det = w}.Finite := by
  let S := {a : V → ℤ | (∀ v, m v ≤ a v) ∧ (genLaplacian A a).PosSemidef ∧
    (genLaplacian A a).det = w}
  let f : (V → ℤ) → (V → ℕ) := fun a v ↦ (a v - m v).toNat
  have hanti : IsAntichain (· ≤ ·) (f '' S) := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne hle
    have ha_le (v : V) : a₁ v ≤ a₂ v := by
      have := ha₁.1 v; have := ha₂.1 v; have hv := hle v; dsimp [f] at hv; omega
    obtain ⟨v₀, hv₀⟩ : ∃ v, a₁ v < a₂ v := by
      by_contra hall; push Not at hall
      exact hne (congrArg f (funext fun v ↦ le_antisymm (ha_le v) (hall v)))
    have hlt := det_genLaplacian_lt_of_add_nonneg_ne_zero hSymm hNonneg hConn ha₁.2.1
      (b := a₂ - a₁) (fun v ↦ sub_nonneg.mpr (ha_le v)) ⟨v₀, sub_pos.mpr hv₀⟩
    rw [add_sub_cancel, ha₁.2.2, ha₂.2.2] at hlt; exact lt_irrefl w hlt
  exact Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain hanti)
    fun a₁ ha₁ a₂ ha₂ heq ↦ funext fun v ↦ by
      have := ha₁.1 v; have := ha₂.1 v; have hv := congrFun heq v; dsimp [f] at hv; omega

/-- **Leighton--Newman / Lorenzini finiteness:** only finitely many `a ≥ 1` give PSD
`genLaplacian A a` of determinant `w`. -/
theorem finite_genLaplacian_det_eq {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) (w : ℤ) :
    {a : V → ℤ | (∀ v, 1 ≤ a v) ∧ (genLaplacian A a).PosSemidef ∧
      (genLaplacian A a).det = w}.Finite :=
  finite_genLaplacian_det_eq_of_lower_bound hSymm hNonneg hConn (fun _ ↦ 1) w

theorem finite_genLaplacian_det_eq_of_diag_zero {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected)
    (w : ℤ) : {a : V → ℤ | (genLaplacian A a).PosSemidef ∧ (genLaplacian A a).det = w}.Finite :=
  (finite_genLaplacian_det_eq_of_lower_bound hSymm hNonneg hConn 0 w).subset fun a ⟨hpsd, hdet⟩ ↦
    ⟨fun v ↦ by have h := hpsd.diag_nonneg (i := v); rwa [genLaplacian_apply_self hDiag] at h,
      hpsd, hdet⟩

/-- **Lorenzini (1989) finiteness theorem:** every finite connected multigraph admits only
finitely many arithmetical structures `(a, R)`. -/
theorem finite_isArithmeticalStructure {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    {p : (V → ℤ) × (V → ℤ) | IsArithmeticalStructure A p.1 p.2}.Finite := by
  have := hConn.nonempty
  have himg : Prod.fst '' {p : (V → ℤ) × (V → ℤ) | IsArithmeticalStructure A p.1 p.2} ⊆
      {a : V → ℤ | (∀ v, 1 ≤ a v) ∧ (genLaplacian A a).PosSemidef ∧
        (genLaplacian A a).det = 0} := by
    rintro a ⟨⟨a', R⟩, h, rfl⟩; exact ⟨h.1, h.posSemidef hSymm hNonneg, h.det_eq_zero⟩
  exact Set.Finite.of_finite_image ((finite_genLaplacian_det_eq hSymm hNonneg hConn 0).subset himg)
    fun p₁ h₁ p₂ h₂ heq ↦ Prod.ext heq (IsArithmeticalStructure.unique_kernel hSymm hNonneg hConn
      h₁ (heq ▸ h₂))
end ArtinAndFiniteness
end Matrix

namespace Graph
section MultigraphBridge
variable {α β : Type*}
/-- The integer adjacency matrix of a multigraph `G : Graph α β`, zero on the diagonal and
counting parallel edges between distinct vertices `u ≠ v`. -/
noncomputable def adjMatrixInt (G : Graph α β) : Matrix V(G) V(G) ℤ :=
  fun u v ↦ @ite ℤ (u = v) (Classical.propDecidable _) 0
    ({e ∈ E(G) | G.IsLink e u.val v.val}.ncard : ℤ)

theorem adjMatrixInt_def (G : Graph α β) :
    G.adjMatrixInt = fun u v ↦ @ite ℤ (u = v) (Classical.propDecidable _) 0
      ({e ∈ E(G) | G.IsLink e u.val v.val}.ncard : ℤ) := (rfl)

@[simp, grind =] theorem adjMatrixInt_apply_self (G : Graph α β) (u : V(G)) :
    G.adjMatrixInt u u = 0 := by simp [adjMatrixInt_def]

theorem adjMatrixInt_apply_of_ne (G : Graph α β) {u v : V(G)} (h : u ≠ v) :
    G.adjMatrixInt u v = ({e ∈ E(G) | G.IsLink e u.val v.val}.ncard : ℤ) := by
  simp [adjMatrixInt_def, h]

theorem isSymm_adjMatrixInt (G : Graph α β) : G.adjMatrixInt.IsSymm := by
  ext u v; by_cases huv : u = v <;> [ (subst huv; simp);
    (rw [transpose_apply, adjMatrixInt_apply_of_ne G (Ne.symm huv), adjMatrixInt_apply_of_ne G huv];
      congr 2; ext e; exact and_congr_right fun _ ↦ G.isLink_comm) ]

theorem adjMatrixInt_nonneg (G : Graph α β) (u v : V(G)) : 0 ≤ G.adjMatrixInt u v := by
  by_cases huv : u = v <;>
    [ (subst huv; simp); (rw [adjMatrixInt_apply_of_ne G huv]; exact Nat.cast_nonneg _) ]

theorem supportGraph_adjMatrixInt_eq_toSimpleGraph (G : Graph α β) [Finite E(G)] :
    G.adjMatrixInt.adjSupportGraph = G.toSimpleGraph := by
  ext u v; rw [Matrix.supportGraph_adj_of_isSymm G.isSymm_adjMatrixInt, Graph.toSimpleGraph_adj]
  refine and_congr_right fun huv ↦ ?_
  have hfin : {e ∈ E(G) | G.IsLink e u.val v.val}.Finite := (Set.toFinite E(G)).subset fun _ h ↦ h.1
  rw [adjMatrixInt_apply_of_ne G huv, Int.natCast_pos, Set.ncard_pos hfin]
  exact ⟨fun ⟨e, _, hl⟩ ↦ ⟨e, hl⟩, fun ⟨e, hl⟩ ↦ ⟨e, hl.edge_mem, hl⟩⟩

theorem connected_supportGraph_adjMatrixInt_iff (G : Graph α β) [Finite E(G)] :
    G.adjMatrixInt.adjSupportGraph.Connected ↔ G.Connected := by
  rw [supportGraph_adjMatrixInt_eq_toSimpleGraph G, SimpleGraph.connected_iff,
    Graph.connected_iff_forall_reachable]
  refine ⟨fun ⟨hpre, ⟨v₀⟩⟩ ↦ ⟨⟨v₀.val, v₀.property⟩, fun x y hx hy ↦ ?_⟩,
    fun ⟨⟨x₀, hx₀⟩, hreach⟩ ↦ ⟨fun u v ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩⟩
  · have hlift : ∀ {u w : V(G)}, G.toSimpleGraph.Walk u w → G.Reachable u.val w.val := fun q ↦ by
      induction q with
      | @nil u => exact Graph.Reachable.refl u.property
      | @cons u w _ huw _ ih => obtain ⟨e, he⟩ := huw.2; exact he.reachable.trans ih
    exact hlift (hpre ⟨x, hx⟩ ⟨y, hy⟩).some
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hreach u.property v.property)
    have hlift : ∀ {x y : α} (q : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)),
        G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := fun q ↦ by
      induction q with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons x y _ e he _ ih =>
        intro hx hz; by_cases hxy : x = y
        · subst hxy; exact ih hx hz
        · exact (SimpleGraph.Adj.reachable (show G.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, he.right_mem⟩ from
            ⟨fun h ↦ hxy (congrArg Subtype.val h), ⟨e, he⟩⟩)).trans (ih he.right_mem hz)
    exact hlift p u.property v.property

/-- `Matrix.graphLaplacian G.adjMatrixInt` agrees with `G.weightedLaplacian (fun _ ↦ (1 : ℤ))`. -/
theorem graphLaplacian_adjMatrixInt_eq_weightedLaplacian [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] :
    Matrix.graphLaplacian G.adjMatrixInt = G.weightedLaplacian (fun _ ↦ (1 : ℤ)) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hcard_link (u v : V(G)) : ({e ∈ E(G) | G.IsLink e u.val v.val}.ncard : ℤ) =
      ∑ e ∈ hEfin.toFinset, if G.IsLink e u.val v.val then (1 : ℤ) else 0 := by
    have hsub : {e ∈ E(G) | G.IsLink e u.val v.val}.Finite := hEfin.subset fun _ h ↦ h.1
    rw [Set.ncard_eq_toFinset_card _ hsub,
      show hsub.toFinset = hEfin.toFinset.filter (fun e ↦ G.IsLink e u.val v.val) by ext e; simp,
      Finset.sum_boole]
  ext u v; by_cases huv : u = v
  · subst huv; simp only [Matrix.graphLaplacian_apply, ↓reduceIte, adjMatrixInt_apply_self,
      sub_zero, weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ hEfin]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), adjMatrixInt_apply_self, zero_add,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [adjMatrixInt_apply_of_ne G (Finset.mem_erase.mp hw).1.symm, hcard_link u w],
      Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hnl : G.IsNonloopAt e u.val
    · obtain ⟨w, hwu, hlink⟩ := hnl
      have huniq : ∀ z ∈ Finset.univ.erase u, G.IsLink e u.val z.val ↔ z = ⟨w, hlink.right_mem⟩ :=
        fun z _ ↦ ⟨fun hz ↦ Subtype.ext <|
          (hlink.eq_and_eq_or_eq_and_eq hz).elim (fun h ↦ h.2.symm) (fun h ↦ absurd h.2 hwu),
          fun h ↦ h ▸ hlink⟩
      rw [Finset.sum_eq_single ⟨w, hlink.right_mem⟩ (fun z hz hzw ↦ by
        simp [(huniq z hz).not.mpr hzw]) fun h ↦ absurd (Finset.mem_erase.mpr
          ⟨fun h' ↦ hwu (congrArg Subtype.val h'), Finset.mem_univ _⟩) h]
      simp [hlink, show G.IsNonloopAt e u.val from ⟨w, hwu, hlink⟩]
    · have h0 : ∀ z ∈ Finset.univ.erase u, ¬ G.IsLink e u.val z.val := fun z hz hl ↦
        hnl ⟨z.val, fun h ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext h), hl⟩
      rw [Finset.sum_eq_zero fun z hz ↦ by simp [h0 z hz]]; simp [hnl]
  · simp only [Matrix.graphLaplacian_apply, huv, ↓reduceIte, zero_sub, adjMatrixInt_apply_of_ne G
      huv, weightedLaplacian_apply_of_ne G _ huv, finsum_mem_eq_finite_toFinset_sum _ hEfin,
      hcard_link u v]

/-- **Kirchhoff's Matrix--Tree Theorem:** for connected finite `G`,
`Nat.card (intCriticalGroup (graphLaplacian G.adjMatrixInt)) = G.spanningTreeCount`. -/
theorem natCard_intCriticalGroup_graphLaplacian_eq_spanningTreeCount [DecidableEq α]
    (G : Graph α β) [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) :
    Nat.card (Matrix.intCriticalGroup (Matrix.graphLaplacian G.adjMatrixInt)) =
      G.spanningTreeCount := by
  let L := Matrix.graphLaplacian G.adjMatrixInt
  have hConnA := G.connected_supportGraph_adjMatrixInt_iff.mpr hConn; obtain ⟨v₀⟩ := hConnA.nonempty
  have hpsd := Matrix.posSemidef_graphLaplacian G.isSymm_adjMatrixInt G.adjMatrixInt_nonneg
  have hker : L *ᵥ (fun _ ↦ 1) = 0 := Matrix.graphLaplacian_mulVec_one G.adjMatrixInt
  have hdet : L.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 v₀, hker⟩
  have hprim : Finset.univ.gcd (fun _ : V(G) ↦ ((1 : ℤ)).natAbs) = 1 := Nat.eq_one_of_dvd_one
    (Finset.gcd_dvd (f := fun _ : V(G) ↦ ((1 : ℤ)).natAbs) (Finset.mem_univ v₀))
  have hadj := (Matrix.adjugate_eq_of_posSemidef_det_zero G.isSymm_adjMatrixInt
    G.adjMatrixInt_nonneg hConnA hpsd hdet (fun _ ↦ Int.zero_lt_one) hprim hker).1
  have hsq := Matrix.det_submatrix_ne_eq_natCard_intCriticalGroup_mul_sq hpsd hdet hadj
    hker hprim v₀; simp only [one_pow, mul_one] at hsq
  have hEq : L.submatrix (Subtype.val : {x // x ≠ v₀} → V(G)) Subtype.val =
      G.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀ := by
    rw [reducedLaplacian_def, show L = Matrix.graphLaplacian G.adjMatrixInt from rfl,
      G.graphLaplacian_adjMatrixInt_eq_weightedLaplacian]
  rw [hEq, G.det_reducedLaplacian_one v₀] at hsq; exact_mod_cast hsq.symm

theorem natCard_intCriticalGroup_weightedLaplacian_one_eq_spanningTreeCount (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hConn : G.Connected) :
    Nat.card (Matrix.intCriticalGroup (G.weightedLaplacian (fun _ ↦ (1 : ℤ)))) =
      G.spanningTreeCount := by
  classical
  rw [← G.graphLaplacian_adjMatrixInt_eq_weightedLaplacian]
  exact G.natCard_intCriticalGroup_graphLaplacian_eq_spanningTreeCount hConn
end MultigraphBridge
end Graph

namespace Matrix
section Witnesses
/-- Adjacency matrix of the complete graph `K₃`. -/
def completeThreeAdj : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

theorem completeThreeAdj_def :
    completeThreeAdj = Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := (rfl)

/-- Positive witness on `K₃`: `(![2, 2, 2], ![1, 1, 1])` is an arithmetical structure,
`|Φ(L(K₃))| = 3`, and `G = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` has `3` spanning trees. -/
theorem arithmeticalStructure_completeThree_witness :
    let A := completeThreeAdj
    let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    A.IsSymm ∧ (∀ v, A v v = 0) ∧ (∀ u v, 0 ≤ A u v) ∧ A.adjSupportGraph.Connected ∧
      IsArithmeticalStructure A ![2, 2, 2] ![1, 1, 1] ∧
      Nat.card (intCriticalGroup (graphLaplacian A)) = 3 ∧ G.spanningTreeCount = 3 := by
  intro A G
  have hSymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hNonneg : ∀ u v, 0 ≤ A u v := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide
  have hConn : A.adjSupportGraph.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv <;> [exact SimpleGraph.Reachable.refl u;
      exact SimpleGraph.Adj.reachable ((supportGraph_adj_of_isSymm hSymm).mpr
        ⟨huv, by fin_cases u <;> fin_cases v <;> simp_all [A, completeThreeAdj]⟩)]
  have hL : graphLaplacian A = Matrix.of ![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [graphLaplacian_apply, Fin.sum_univ_three, A, completeThreeAdj]
  have hcard : Nat.card (intCriticalGroup (graphLaplacian A)) = 3 :=
    hL ▸ cofactorCriticalGroup_corank_one_cyclic_witness.2.2.2.2.2.2.1
  have hArith : IsArithmeticalStructure A ![2, 2, 2] ![1, 1, 1] := by
    have h := isArithmeticalStructure_graphLaplacian hSymm hNonneg hConn (by decide)
    rwa [show degreeVec A = ![2, 2, 2] by
        ext v; fin_cases v <;> simp [degreeVec, Fin.sum_univ_three, A, completeThreeAdj],
      show (fun _ : Fin 3 ↦ (1 : ℤ)) = ![1, 1, 1] by ext i; fin_cases i <;> rfl] at h
  have htree : G.spanningTreeCount = 3 := by
    classical
    have hGconn : G.Connected := Graph.connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩,
      fun x y _ _ ↦ (eq_or_ne x y).elim (fun h ↦ h ▸ Graph.Reachable.refl (by trivial))
        fun hxy ↦ (show G.IsLink s(x, y) x y by simp [G, hxy]).reachable⟩
    let e : Fin 3 ≃ V(G) := (Equiv.Set.univ (Fin 3)).symm
    have hA_eq : G.adjMatrixInt.submatrix e e = A := by
      ext i j; rw [submatrix_apply]; by_cases hij : i = j
      · subst hij; rw [Graph.adjMatrixInt_apply_self]; fin_cases i <;> rfl
      · rw [Graph.adjMatrixInt_apply_of_ne G (e.injective.ne hij), show (e i).val = i from rfl,
          show (e j).val = j from rfl, show {x ∈ E(G) | G.IsLink x i j} = {s(i, j)} by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, G,
              Graph.edgeSet_ofSimpleGraph, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_top]
            exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ by subst h; simp [hij]⟩, Set.ncard_singleton]
        fin_cases i <;> fin_cases j <;> simp_all [A, completeThreeAdj]
    have hM : (Matrix.graphLaplacian G.adjMatrixInt).submatrix e e = graphLaplacian A := by
      ext i j; rw [submatrix_apply, Matrix.graphLaplacian_apply, Matrix.graphLaplacian_apply,
        ← e.sum_comp, show G.adjMatrixInt (e i) (e j) = A i j from congrFun (congrFun hA_eq i) j]
      simp_rw [show ∀ w, G.adjMatrixInt (e i) (e w) = A i w from congrFun (congrFun hA_eq i)]
      by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
    have hcnt := G.natCard_intCriticalGroup_graphLaplacian_eq_spanningTreeCount hGconn
    have hiso := Nat.card_congr
      (intCriticalGroupEquivSubmatrix e (Matrix.graphLaplacian G.adjMatrixInt)).toEquiv
    rw [hM, hcard] at hiso; omega
  exact ⟨hSymm, fun v ↦ by fin_cases v <;> rfl, hNonneg, hConn, hArith, hcard, htree⟩

/-- Adjacency matrix of the path graph `A₂` on `2` vertices. -/
def pathTwoAdj : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

theorem pathTwoAdj_def : pathTwoAdj = Matrix.of ![![0, 1], ![1, 0]] := (rfl)

/-- Positive definite witness on `A₂`: `genLaplacian pathTwoAdj ![2, 2]` has `det = 3`, strictly
positive adjugate `![![2, 1], ![1, 2]]`, and no arithmetical structure at `![2, 2]`. -/
theorem genLaplacian_pathTwo_posDef_witness :
    let A := pathTwoAdj; let M := genLaplacian A ![2, 2]
    M.PosDef ∧ M.det = 3 ∧ M.adjugate = Matrix.of ![![2, 1], ![1, 2]] ∧
      (∀ i j, 0 < M.adjugate i j) ∧ (∀ R, ¬ IsArithmeticalStructure A ![2, 2] R) := by
  intro A M
  have hM : M = Matrix.of ![![2, -1], ![-1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, A, pathTwoAdj]
  have hadj : M.adjugate = Matrix.of ![![2, 1], ![1, 2]] := by
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  exact ⟨hM ▸ cofactorCriticalGroup_nonsingular_cyclic_witness.1,
    hM ▸ cofactorCriticalGroup_nonsingular_cyclic_witness.2.1, hadj,
    fun i j ↦ by rw [hadj]; fin_cases i <;> fin_cases j <;> decide, fun _ hR ↦ by
      have : M.det = 0 := hR.det_eq_zero
      have : M.det = 3 := hM ▸ cofactorCriticalGroup_nonsingular_cyclic_witness.2.1; omega⟩

/-- Negative sharpness witness: on disconnected `0 : Matrix (Fin 2) (Fin 2) ℤ`,
`genLaplacian 0 ![1, 1] = 1` is positive definite, yet `(adjugate 1) 0 1 = 0`. -/
theorem genLaplacian_disconnected_adjugate_zero_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := 0; let M := genLaplacian A ![1, 1]
    A.IsSymm ∧ (∀ v, A v v = 0) ∧ (∀ u v, 0 ≤ A u v) ∧ ¬ A.adjSupportGraph.Connected ∧
      M.PosDef ∧ M.adjugate 0 1 = 0 ∧ ¬ ∀ i j, 0 < M.adjugate i j := by
  intro A M; have hM : M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, A]
  have hnc : ¬ A.adjSupportGraph.Connected := fun hc ↦ by
    cases (hc.preconnected 0 1).some with
    | @cons _ w _ hadj _ => have := (supportGraph_adj A).mp hadj; simp [A] at this
  have hpd : M.PosDef := by
    rw [hM, posDef_map_intCast_field_iff (K := ℚ)]
    simpa [Matrix.map_one] using (PosDef.one (n := Fin 2) (R := ℚ))
  exact ⟨by ext i j; rfl, fun _ ↦ rfl, fun _ _ ↦ le_refl 0, hnc, hpd,
    by rw [hM, adjugate_one]; simp,
    fun h ↦ by have := h 0 1; rw [hM, adjugate_one] at this; simp at this⟩
end Witnesses
end Matrix
