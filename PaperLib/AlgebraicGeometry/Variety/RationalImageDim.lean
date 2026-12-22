/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Rational-Map Dimension Theorem, Jacobian Matroids, and Generic Identifiability

This module develops the Zariski dimension theory of rational maps `x ↦ (P j x / Q x)_{j ∈ τ}`,
their symbolic Jacobian matroids over `FractionRing (MvPolynomial σ K)`, and the algebraic-matroid
criterion for generic identifiability of model intersections:

1. **Rational evaluation and quotient-rule Jacobians**: `AlgebraicGeometry.ratEval`,
   `AlgebraicGeometry.ratJacobiMatrixAt`, `AlgebraicGeometry.ratFrac`,
   `AlgebraicGeometry.fracPDeriv`, `AlgebraicGeometry.ratSymJacobiMatrix`,
   `AlgebraicGeometry.ratJacobianMatroid`.
2. **Jacobian criterion for algebraic independence** (`[CharZero K]`):
   `AlgebraicGeometry.ratJacobianMatroid_indep_iff_algebraicIndependent`.
3. **Generic evaluation of the Jacobian matroid and rank**:
   `AlgebraicGeometry.ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep`,
   `AlgebraicGeometry.rank_ratJacobiMatrixAt_le`,
   `AlgebraicGeometry.exists_poly_ratJacobiMatrixAt_colMatroid_eq`.
4. **Rational-map dimension theorem** (Sullivant 2018, Thm. 16.1.7):
   `AlgebraicGeometry.vanishingIdeal_ratEval_image`,
   `AlgebraicGeometry.isIrreducible_zariskiClosure_ratEval_image`,
   `AlgebraicGeometry.ringKrullDim_quotient_vanishingIdeal_ratEval_image`,
   `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_zariski`,
   `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_topological`,
   `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_real`.
5. **Matroid criterion for strict intersection dimension**:
   `AlgebraicGeometry.not_vanishingIdeal_le_iff_not_subset_of_isClosed`,
   `AlgebraicGeometry.topologicalKrullDim_inter_lt_of_matroid_witness`,
   `AlgebraicGeometry.topologicalKrullDim_inter_ratEval_lt_of_indep_not_indep`,
   `AlgebraicGeometry.topologicalKrullDim_inter_lt_max_of_ne`.

## References

* Bixuan Liu, *Identifiability of VAR(1) model in a stationary setting*, arXiv:2504.03466 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Order Set TopologicalSpace Topology
open scoped Matrix

namespace AlgebraicGeometry

open MvPolynomial

/-! ### 1. Rational map evaluation, symbolic fractions, and quotient-rule Jacobians -/

section Definitions

variable {K σ τ : Type*} [Field K]

/-- Evaluation of `P / Q` at `x : σ → K`. -/
@[expose]
def ratEval (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (x : σ → K) (j : τ) : K :=
  MvPolynomial.aeval x (P j) / MvPolynomial.aeval x Q

/-- Definitional unfolding of `AlgebraicGeometry.ratEval`. -/
theorem ratEval_def (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (x : σ → K) :
    ratEval P Q x = fun j ↦ MvPolynomial.aeval x (P j) / MvPolynomial.aeval x Q := rfl

/-- Coordinate evaluation of `AlgebraicGeometry.ratEval`. -/
@[simp, grind =]
theorem ratEval_apply (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (x : σ → K) (j : τ) :
    ratEval P Q x j = MvPolynomial.aeval x (P j) / MvPolynomial.aeval x Q := rfl

/-- Evaluating a rational map with denominator `1` agrees with polynomial evaluation. -/
theorem ratEval_one (P : τ → MvPolynomial σ K) (x : σ → K) (j : τ) :
    ratEval P 1 x j = MvPolynomial.aeval x (P j) := by simp

/-- The quotient-rule Jacobian matrix of `P / Q` at `x : σ → K`. -/
@[expose]
noncomputable def ratJacobiMatrixAt (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (x : σ → K) : Matrix τ σ K :=
  Matrix.of fun i j ↦ (MvPolynomial.eval x (pderiv j (P i)) * MvPolynomial.eval x Q -
    MvPolynomial.eval x (P i) * MvPolynomial.eval x (pderiv j Q)) / (MvPolynomial.eval x Q) ^ 2

/-- Definitional unfolding of `AlgebraicGeometry.ratJacobiMatrixAt`. -/
theorem ratJacobiMatrixAt_def (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (x : σ → K) :
    ratJacobiMatrixAt P Q x = Matrix.of fun i j ↦
      (MvPolynomial.eval x (pderiv j (P i)) * MvPolynomial.eval x Q -
        MvPolynomial.eval x (P i) * MvPolynomial.eval x (pderiv j Q)) /
        (MvPolynomial.eval x Q) ^ 2 := rfl

/-- Entrywise evaluation of `AlgebraicGeometry.ratJacobiMatrixAt`. -/
@[simp, grind =]
theorem ratJacobiMatrixAt_apply (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (x : σ → K) (i : τ) (j : σ) : ratJacobiMatrixAt P Q x i j =
      (MvPolynomial.eval x (pderiv j (P i)) * MvPolynomial.eval x Q -
        MvPolynomial.eval x (P i) * MvPolynomial.eval x (pderiv j Q)) /
        (MvPolynomial.eval x Q) ^ 2 := rfl

/-- At denominator `Q = 1`, `ratJacobiMatrixAt` reduces to `TauCeti.jacobiMatrixAt`. -/
theorem ratJacobiMatrixAt_one (P : τ → MvPolynomial σ K) (x : σ → K) :
    ratJacobiMatrixAt P 1 x = TauCeti.jacobiMatrixAt P x := by ext i j; simp

/-- Symbolic rational function `P j / Q` inside `FractionRing (MvPolynomial σ K)`. -/
@[expose]
noncomputable def ratFrac (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (j : τ) :
    FractionRing (MvPolynomial σ K) :=
  algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P j) /
    algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q

/-- Definitional unfolding of `AlgebraicGeometry.ratFrac`. -/
theorem ratFrac_def (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    ratFrac P Q = fun j ↦ algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P j) /
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q := rfl

/-- Coordinate evaluation of `AlgebraicGeometry.ratFrac`. -/
@[simp, grind =]
theorem ratFrac_apply (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (j : τ) :
    ratFrac P Q j = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P j) /
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q := rfl

/-- With denominator `1`, `ratFrac P 1 j` is the canonical image of `P j`. -/
theorem ratFrac_one (P : τ → MvPolynomial σ K) (j : τ) :
    ratFrac P 1 j = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P j) := by simp

/-- Partial derivative `∂ / ∂X_s` extended uniquely to `FractionRing (MvPolynomial σ K)`. -/
@[expose]
noncomputable def fracPDeriv (s : σ) :
    Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)) :=
  ((Algebra.linearMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).compDer
    (pderiv s)).extendOfIsLocalization (nonZeroDivisors (MvPolynomial σ K))

/-- Definitional unfolding of `AlgebraicGeometry.fracPDeriv`. -/
theorem fracPDeriv_def (s : σ) : fracPDeriv (K := K) s =
    ((Algebra.linearMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).compDer
      (pderiv s)).extendOfIsLocalization (nonZeroDivisors (MvPolynomial σ K)) := rfl

/-- On embedded polynomials, `fracPDeriv s` agrees with `MvPolynomial.pderiv s`. -/
@[simp]
theorem fracPDeriv_algebraMap (s : σ) (p : MvPolynomial σ K) :
    fracPDeriv (K := K) s (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (pderiv s p) := by
  rw [fracPDeriv_def, Derivation.extendOfIsLocalization_algebraMap]; rfl

/-- `fracPDeriv s 1 = 0`. -/
theorem fracPDeriv_one (s : σ) : fracPDeriv (K := K) s 1 = 0 :=
  (fracPDeriv (K := K) s).map_one_eq_zero

/-- Quotient rule for `AlgebraicGeometry.fracPDeriv`. -/
theorem fracPDeriv_div (s : σ) (a b : FractionRing (MvPolynomial σ K)) :
    fracPDeriv (K := K) s (a / b) =
      (fracPDeriv (K := K) s a * b - a * fracPDeriv (K := K) s b) / b ^ 2 := by
  rw [Derivation.leibniz_div, inv_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring

/-- Symbolic quotient-rule formula for `fracPDeriv s (ratFrac P Q i)`. -/
theorem fracPDeriv_ratFrac (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (i : τ) (s : σ) :
    fracPDeriv s (ratFrac P Q i) =
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (pderiv s (P i)) *
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q -
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (P i) *
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (pderiv s Q)) /
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q) ^ 2 := by
  rw [ratFrac_apply, fracPDeriv_div, fracPDeriv_algebraMap, fracPDeriv_algebraMap]

/-- Symbolic `τ × σ` Jacobian matrix of `P / Q` over `FractionRing (MvPolynomial σ K)`. -/
@[expose]
noncomputable def ratSymJacobiMatrix (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    Matrix τ σ (FractionRing (MvPolynomial σ K)) := Matrix.of fun i s ↦ fracPDeriv s (ratFrac P Q i)

/-- Definitional unfolding of `AlgebraicGeometry.ratSymJacobiMatrix`. -/
theorem ratSymJacobiMatrix_def (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    ratSymJacobiMatrix P Q = Matrix.of fun i s ↦ fracPDeriv s (ratFrac P Q i) := rfl

/-- Entrywise evaluation of `AlgebraicGeometry.ratSymJacobiMatrix`. -/
@[simp, grind =]
theorem ratSymJacobiMatrix_apply (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (i : τ) (s : σ) : ratSymJacobiMatrix P Q i s = fracPDeriv s (ratFrac P Q i) := rfl

/-- At denominator `Q = 1`, `ratSymJacobiMatrix` reduces to polynomial partials. -/
theorem ratSymJacobiMatrix_one (P : τ → MvPolynomial σ K) :
    ratSymJacobiMatrix P 1 = Matrix.of fun i s ↦
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (pderiv s (P i)) := by
  ext i s; simp

/-- The Jacobian matroid on `τ` for `P / Q`, defined as `(ratSymJacobiMatrix P Q)ᵀ.colMatroid`. -/
@[expose]
noncomputable def ratJacobianMatroid (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    Matroid τ := (ratSymJacobiMatrix P Q)ᵀ.colMatroid

/-- Definitional unfolding of `AlgebraicGeometry.ratJacobianMatroid`. -/
theorem ratJacobianMatroid_def (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    ratJacobianMatroid P Q = (ratSymJacobiMatrix P Q)ᵀ.colMatroid := rfl

/-- The ground set of `ratJacobianMatroid P Q` is `Set.univ : Set τ`. -/
@[simp, grind =]
theorem ratJacobianMatroid_ground (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) :
    (ratJacobianMatroid P Q).E = Set.univ := rfl

/-- `S` is independent in `ratJacobianMatroid P Q` iff the `S`-rows of `ratSymJacobiMatrix P Q`
are linearly independent over `FractionRing (MvPolynomial σ K)`. -/
@[simp, grind =]
theorem ratJacobianMatroid_indep_iff (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    {S : Set τ} : (ratJacobianMatroid P Q).Indep S ↔
      LinearIndependent (FractionRing (MvPolynomial σ K))
        (fun j : S ↦ fun s : σ ↦ fracPDeriv s (ratFrac P Q j)) := by
  rw [ratJacobianMatroid_def, Matrix.colMatroid_indep_iff]; rfl

end Definitions

/-! ### 2. Jacobian criterion for algebraic independence in characteristic zero -/

section JacobianCriterion

open scoped IntermediateField.algebraAdjoinAdjoin

private lemma derivation_aeval_fintype {K A M α : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M]
    [Fintype α] (D : Derivation K A M) (g : α → A) (r : MvPolynomial α K) :
    D (MvPolynomial.aeval g r) =
      ∑ i : α, MvPolynomial.aeval g (MvPolynomial.pderiv i r) • D (g i) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hterm (x : α) : MvPolynomial.aeval g (MvPolynomial.pderiv x (p * MvPolynomial.X i)) •
        D (g x) = g i • (MvPolynomial.aeval g (MvPolynomial.pderiv x p) • D (g x)) +
          if x = i then MvPolynomial.aeval g p • D (g i) else 0 := by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : x = i <;> simp [h, Ne.symm, add_smul, smul_smul, mul_comm]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, add_comm]

/-- Every `K`-derivation `δ` of `FractionRing (MvPolynomial σ K)` expands in the coordinate
partial derivations `fracPDeriv s`. -/
theorem derivation_eq_sum_fracPDeriv {K σ : Type*} [Field K] [Fintype σ]
    (δ : Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)))
    (g : FractionRing (MvPolynomial σ K)) :
    δ g = ∑ s : σ, fracPDeriv s g *
      δ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X s)) := by
  classical
  let L := FractionRing (MvPolynomial σ K)
  let δ' : Derivation K L L :=
    ∑ s : σ, δ (algebraMap (MvPolynomial σ K) L (MvPolynomial.X s)) • fracPDeriv s
  have hsum_apply (x : L) :
      δ' x = ∑ s : σ, δ (algebraMap (MvPolynomial σ K) L (MvPolynomial.X s)) * fracPDeriv s x := by
    change (δ' : L →ₗ[K] L) x = _; dsimp only [δ']
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul]
  have hpoly : ∀ p : MvPolynomial σ K,
      δ (algebraMap (MvPolynomial σ K) L p) = δ' (algebraMap (MvPolynomial σ K) L p) := by
    have heq : δ.compAlgebraMap (MvPolynomial σ K) = δ'.compAlgebraMap (MvPolynomial σ K) :=
      MvPolynomial.derivation_ext fun j ↦ by
        rw [Derivation.compAlgebraMap_apply, Derivation.compAlgebraMap_apply, hsum_apply,
          Finset.sum_eq_single j]
        · rw [fracPDeriv_algebraMap, pderiv_X_self, map_one, mul_one]
        · intro s _ hs; rw [fracPDeriv_algebraMap, pderiv_X_of_ne hs.symm, map_zero, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
    exact fun p ↦ DFunLike.congr_fun heq p
  have hfun := IsLocalization.eq_of_leibniz (nonZeroDivisors (MvPolynomial σ K))
    δ.leibniz δ'.leibniz hpoly
  rw [congrFun hfun g, hsum_apply]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private lemma poly_eval_fracPDeriv_eq_zero {K σ τ : Type*} [Field K] [CharZero K] [Finite σ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {S : Set τ}
    (hInd : (ratJacobianMatroid P Q).Indep S)
    {q : MvPolynomial S K} (hq : MvPolynomial.aeval (fun j : S ↦ ratFrac P Q j) q = 0) :
    q = 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  by_contra hq0
  let f : S → FractionRing (MvPolynomial σ K) := fun j ↦ ratFrac P Q j
  have hex : ∃ n : ℕ, ∃ r : MvPolynomial S K, r ≠ 0 ∧ aeval f r = 0 ∧
      r.totalDegree = n := ⟨q.totalDegree, q, hq0, hq, rfl⟩
  obtain ⟨r, hr0, hrev, hrdeg⟩ := Nat.find_spec hex
  have hdeg_pos : 0 < r.totalDegree := by
    by_contra h0; have hdeg0 : r.totalDegree = 0 := by omega
    have hrC : r = C (r.coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · have hm_not : m ∉ r.support := fun hmem ↦ hm ((Finsupp.degree_eq_zero_iff (d := m)).1
          (Nat.le_zero.1 (hdeg0 ▸ le_totalDegree hmem)))
        rw [notMem_support_iff.1 hm_not, coeff_C, ite_eq_right hm]
    rw [hrC, aeval_C] at hrev
    have hc0 := (algebraMap K (FractionRing (MvPolynomial σ K))).injective
      (hrev.trans (map_zero _).symm)
    exact hr0 (by rw [hrC, hc0, map_zero])
  obtain ⟨m, hm_supp, hm_deg⟩ : ∃ m ∈ r.support, 0 < m.degree := by
    by_contra hnot; push Not at hnot
    exact absurd (Nat.le_zero.1 (Finset.sup_le fun m hm ↦
      Nat.le_zero.2 (Nat.le_zero.1 (hnot m hm)))) hdeg_pos.ne'
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : S, m i₀ ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hm0 : m = 0 := Finsupp.ext hnot; rw [hm0] at hm_deg; simp at hm_deg
  let m' : S →₀ ℕ := m - Finsupp.single i₀ 1
  have hm'_add : m' + Finsupp.single i₀ 1 = m := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp only [m', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    · simp [m', hj]
  have hpderiv_ne : pderiv i₀ r ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : MvPolynomial S K ↦ p.coeff m') h0
    change (pderiv i₀ r).coeff m' = 0 at hcoeff
    rw [coeff_pderiv, hm'_add, ← Nat.cast_succ] at hcoeff
    exact mul_ne_zero (mem_support_iff.1 hm_supp) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) hcoeff
  have hpd_ev_ne : aeval f (pderiv i₀ r) ≠ 0 := fun h0 ↦
    Nat.find_min hex (hrdeg ▸ (totalDegree_pderiv_le i₀ r).trans_lt
      (Nat.sub_lt hdeg_pos Nat.one_pos)) ⟨pderiv i₀ r, hpderiv_ne, h0, rfl⟩
  have hi₀_vars : i₀ ∈ r.vars := by
    rw [mem_vars_iff_mem_support]; exact ⟨m, hm_supp, Finsupp.mem_support_iff.2 hi₀⟩
  obtain ⟨r', hr'⟩ := exists_rename_eq_of_vars_subset_range r ((↑) : r.vars → S)
    Subtype.val_injective (by simp)
  have hchain (s : σ) :
      ∑ i : r.vars, aeval f (pderiv i.val r) * fracPDeriv s (f i.val) = 0 := by
    have hzero : fracPDeriv s (aeval f r) = 0 := by rw [hrev, map_zero]
    rw [← hr', aeval_rename, derivation_aeval_fintype (fracPDeriv s) (f ∘ Subtype.val) r'] at hzero
    refine (hzero.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
    rw [smul_eq_mul, Function.comp_apply, ← aeval_rename,
      ← pderiv_rename Subtype.val_injective, hr']
  let c : r.vars → FractionRing (MvPolynomial σ K) := fun i ↦ aeval f (pderiv i.val r)
  have hcomb : ∑ i : r.vars, c i • (fun s : σ ↦ fracPDeriv s (f i.val)) = 0 := by
    ext s; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c] using hchain s
  have hli_sub := ((ratJacobianMatroid_indep_iff P Q).1 hInd).comp
    ((↑) : r.vars → S) Subtype.val_injective
  exact hpd_ev_ne ((Fintype.linearIndependent_iff.1 hli_sub c hcomb) ⟨i₀, hi₀_vars⟩)

private lemma exists_derivation_extend_simple {K : Type*} [Field K] [CharZero K]
    {L : Type*} [Field L] [Algebra K L] (F : IntermediateField K L)
    (δF : Derivation K F L) {α : L} (hα : IsAlgebraic F α) :
    ∃ δ' : Derivation K ((IntermediateField.adjoin F {α}).restrictScalars K) L,
      ∀ x : F, δ' ⟨x.val, IntermediateField.algebraMap_mem (IntermediateField.adjoin F {α}) x⟩ =
        δF x := by
  classical
  let p : Polynomial F := minpoly F α
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hd_ne : Polynomial.aeval α p.derivative ≠ 0 :=
    (minpoly.irreducible hα.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F α)
  let cs (q : Polynomial F) : L := q.sum fun n a ↦ δF a * α ^ n
  have hcs_add (q₁ q₂ : Polynomial F) : cs (q₁ + q₂) = cs q₁ + cs q₂ :=
    Polynomial.sum_add_index q₁ q₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])
  have hcs_C (a : F) : cs (Polynomial.C a) = δF a := by by_cases ha : a = 0 <;> simp [cs, ha]
  have hcs_mon (n : ℕ) (a : F) : cs (Polynomial.monomial n a) = δF a * α ^ n := by
    by_cases ha : a = 0 <;> simp [cs, ha]
  let y : L := -cs p / Polynomial.aeval α p.derivative
  let Dp (q : Polynomial F) : L := cs q + Polynomial.aeval α q.derivative * y
  have hDp_add (q₁ q₂ : Polynomial F) : Dp (q₁ + q₂) = Dp q₁ + Dp q₂ := by
    simp only [Dp, hcs_add, map_add, add_mul]; ring
  have hDp_C (a : F) : Dp (Polynomial.C a) = δF a := by simp [Dp, hcs_C]
  have hDp_mul (q₁ q₂ : Polynomial F) :
      Dp (q₁ * q₂) = Polynomial.aeval α q₁ * Dp q₂ + Polynomial.aeval α q₂ * Dp q₁ := by
    induction q₁ using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [add_mul, hDp_add, hp₁, hp₂, map_add, hDp_add]; ring
    | monomial n₁ a₁ =>
      induction q₂ using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [mul_add, hDp_add, hp₁, hp₂, map_add, hDp_add]; ring
      | monomial n₂ a₂ =>
        simp only [Dp, Polynomial.monomial_mul_monomial, hcs_mon, Polynomial.derivative_monomial,
          Polynomial.aeval_monomial, map_mul, Derivation.leibniz, Algebra.smul_def, map_natCast]
        rcases n₁ with _ | n₁ <;> rcases n₂ with _ | n₂
        · simp
        · simp [pow_succ]; ring
        · simp [pow_succ]; ring
        · simp [show n₁ + 1 + (n₂ + 1) - 1 = n₁ + n₂ + 1 by omega, pow_add, pow_succ]; ring
  have hDp_dvd {q : Polynomial F} (hq : p ∣ q) : Dp q = 0 := by
    obtain ⟨r, rfl⟩ := hq
    have hDp_p : Dp p = 0 := by simp only [Dp, y, mul_div_cancel₀ _ hd_ne, add_neg_cancel]
    rw [hDp_mul, minpoly.aeval F α, zero_mul, zero_add, hDp_p, mul_zero]
  let Eα := IntermediateField.adjoin F {α}
  let eqv : AdjoinRoot p ≃ₐ[F] Eα := IntermediateField.adjoinRootEquivAdjoin F hα.isIntegral
  let φ : Polynomial F →ₐ[F] Eα := eqv.toAlgHom.comp (AdjoinRoot.mkₐ p)
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (eqv.symm z)
    exact ⟨q, by change eqv (AdjoinRoot.mk p q) = z
                 rw [show AdjoinRoot.mk p q = eqv.symm z from hq, AlgEquiv.apply_symm_apply]⟩
  have hφ_eq (q₁ q₂ : Polynomial F) (h : φ q₁ = φ q₂) : Dp q₁ = Dp q₂ := by
    have hadd := hDp_add (q₁ - q₂) q₂
    rw [sub_add_cancel, hDp_dvd (AdjoinRoot.mk_eq_mk.1 (eqv.injective h)), zero_add] at hadd
    exact hadd
  have hφ_aeval (q : Polynomial F) : (φ q : L) = Polynomial.aeval α q := by
    have hcomp : ((Eα.val : Eα →+* L).comp φ.toRingHom) = (Polynomial.aeval α).toRingHom := by
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
      · change ((φ (Polynomial.C a) : Eα) : L) = Polynomial.aeval α (Polynomial.C a)
        rw [show Polynomial.C a = algebraMap F (Polynomial F) a from rfl, φ.commutes]
        simp [IntermediateField.algebraMap_apply]
      · change ((φ Polynomial.X : Eα) : L) = Polynomial.aeval α Polynomial.X
        rw [show φ Polynomial.X = IntermediateField.AdjoinSimple.gen F α from
          IntermediateField.adjoinRootEquivAdjoin_apply_root F hα.isIntegral]
        change algebraMap Eα L (IntermediateField.AdjoinSimple.gen F α) =
          Polynomial.aeval α Polynomial.X
        rw [IntermediateField.AdjoinSimple.algebraMap_gen, Polynomial.aeval_X]
    exact RingHom.congr_fun hcomp q
  let F' := Eα.restrictScalars K; let liftD (z : F') : L := Dp (Function.surjInv hφ_surj z)
  have hliftD_φ (q : Polynomial F) : liftD (φ q) = Dp q :=
    hφ_eq _ _ (Function.surjInv_eq hφ_surj (φ q))
  refine ⟨{
    toFun := liftD
    map_add' := fun z₁ z₂ ↦ by
      obtain ⟨q₁, rfl⟩ := hφ_surj (z₁ : Eα); obtain ⟨q₂, rfl⟩ := hφ_surj (z₂ : Eα)
      change liftD (φ q₁ + φ q₂) = liftD (φ q₁) + liftD (φ q₂)
      rw [← map_add, hliftD_φ, hliftD_φ, hliftD_φ, hDp_add]
    map_smul' := fun c z ↦ by
      obtain ⟨q, rfl⟩ := hφ_surj (z : Eα)
      have hc : (c • (φ q : F')) = φ (Polynomial.C (algebraMap K F c) * q) := Subtype.ext (by
        change c • ((φ q : Eα) : L) = ((φ (Polynomial.C (algebraMap K F c) * q) : Eα) : L)
        rw [map_mul, MulMemClass.coe_mul, hφ_aeval, hφ_aeval, Polynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply K F L, Algebra.smul_def])
      change liftD (c • (φ q : F')) = c • liftD (φ q)
      rw [hc, hliftD_φ, hliftD_φ, hDp_mul, Polynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply K F L, hDp_C, Derivation.map_algebraMap, mul_zero,
        add_zero, Algebra.smul_def]
    map_one_eq_zero' := by
      change liftD (1 : F') = 0
      rw [show (1 : F') = φ 1 from (map_one φ).symm, hliftD_φ,
        show (1 : Polynomial F) = Polynomial.C 1 by simp, hDp_C, Derivation.map_one_eq_zero]
    leibniz' := fun z₁ z₂ ↦ by
      obtain ⟨q₁, rfl⟩ := hφ_surj (z₁ : Eα); obtain ⟨q₂, rfl⟩ := hφ_surj (z₂ : Eα)
      change liftD (φ q₁ * φ q₂) = (φ q₁ : F') • liftD (φ q₂) + (φ q₂ : F') • liftD (φ q₁)
      rw [← map_mul, hliftD_φ, hliftD_φ, hliftD_φ, hDp_mul]
      simp only [Algebra.smul_def]
      change _ = ((φ q₁ : Eα) : L) * Dp q₂ + ((φ q₂ : Eα) : L) * Dp q₁; rw [hφ_aeval, hφ_aeval]
  }, fun x ↦ ?_⟩
  have hx : (⟨x.val, IntermediateField.algebraMap_mem Eα x⟩ : F') = φ (Polynomial.C x) :=
    Subtype.ext (by
      change (x : L) = ((φ (Polynomial.C x) : Eα) : L)
      rw [show Polynomial.C x = algebraMap F (Polynomial F) x from rfl, φ.commutes]
      simp [IntermediateField.algebraMap_apply])
  change liftD ⟨x.val, IntermediateField.algebraMap_mem Eα x⟩ = δF x; rw [hx, hliftD_φ, hDp_C]

private lemma exists_derivation_extend_list {K : Type*} [Field K] [CharZero K]
    {L : Type*} [Field L] [Algebra K L] (E : IntermediateField K L)
    (hAlg : Algebra.IsAlgebraic E L) (δ₀ : Derivation K E L) (l : List L) :
    ∃ (F : IntermediateField K L) (_ : E ≤ F) (_ : ∀ α ∈ l, α ∈ F)
      (δ : Derivation K F L), ∀ x : E, ∀ hx : x.val ∈ F, δ ⟨x.val, hx⟩ = δ₀ x := by
  induction l with
  | nil => exact ⟨E, le_rfl, fun _ h ↦ by simp at h, δ₀, fun x _ ↦ rfl⟩
  | cons α tl ih =>
    obtain ⟨F, hEF, htl, δF, hδF⟩ := ih
    have hα : IsAlgebraic F α := by
      obtain ⟨p, hp0, hpev⟩ := hAlg.isAlgebraic α
      let inc : E →+* F := Subfield.inclusion (show E.toSubfield ≤ F.toSubfield from hEF)
      refine ⟨p.map inc, fun h0 ↦ hp0 (Polynomial.map_injective inc
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → L) h)) (by simpa using h0)), ?_⟩
      have hcomp : ((algebraMap F L).comp inc) = algebraMap E L := by ext x; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact hpev
    obtain ⟨δ', hδ'⟩ := exists_derivation_extend_simple F δF hα
    let F' := (IntermediateField.adjoin F {α}).restrictScalars K
    have hFF' : F ≤ F' :=
      fun x hx ↦ IntermediateField.algebraMap_mem (IntermediateField.adjoin F {α}) ⟨x, hx⟩
    refine ⟨F', hEF.trans hFF', fun β hβ ↦ ?_, δ', fun x hx ↦ ?_⟩
    · rcases List.mem_cons.1 hβ with rfl | hmem
      · exact IntermediateField.mem_adjoin_simple_self F β
      · exact hFF' (htl β hmem)
    · convert (hδ' ⟨x.val, hEF x.property⟩).trans (hδF x (hEF x.property))

private lemma exists_derivation_dual_of_algebraicIndependent {K σ τ : Type*} [Field K]
    [CharZero K] [Finite σ] (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    {S : Set τ} (hAI : AlgebraicIndependent K (fun j : S ↦ ratFrac P Q j)) (i₀ : S) :
    ∃ δ : Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)),
      δ (ratFrac P Q i₀) = 1 ∧ ∀ j : S, j ≠ i₀ → δ (ratFrac P Q j) = 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let L := FractionRing (MvPolynomial σ K); let f : S → L := fun j ↦ ratFrac P Q j
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset hAI.to_subtype_range
  let E : IntermediateField K L := IntermediateField.adjoin K B
  have hAlg : Algebra.IsAlgebraic E L := by
    have h := hB.isAlgebraic_field; rwa [Subtype.range_val] at h
  let b₀ : B := ⟨f i₀, hsub ⟨i₀, rfl⟩⟩; let A := Algebra.adjoin K B
  let e : A ≃ₐ[K] MvPolynomial B K :=
    (Subalgebra.equivOfEq A (Algebra.adjoin K (Set.range ((↑) : B → L)))
      (by rw [Subtype.range_val])).trans hB.1.aevalEquiv.symm
  have he_symm_X (b : B) : ((e.symm (X b) : A) : L) = b.val := by
    change algebraMap _ L (hB.1.aevalEquiv (X b)) = b.val
    rw [hB.1.algebraMap_aevalEquiv, aeval_X]
  let D_poly : Derivation K A A :=
    Derivation.liftOfRightInverse (f := e.symm.toAlgHom) (f_inv := e) e.left_inv
      (d := (pderiv b₀ : Derivation K (MvPolynomial B K) (MvPolynomial B K)))
      fun x hx ↦ by rw [e.symm.injective (hx.trans (map_zero e.symm).symm), map_zero, map_zero]
  let D_alg : Derivation K A L := (Algebra.linearMap A L).compDer D_poly
  let δ₀ : Derivation K E L := D_alg.extendOfIsLocalization (nonZeroDivisors A)
  let gens : List L := Finset.univ.toList.map fun s : σ ↦ algebraMap (MvPolynomial σ K) L (X s)
  obtain ⟨F, hEF, hgens, δF, hδF⟩ := exists_derivation_extend_list E hAlg δ₀ gens
  have hF_top : F = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) z
    have hpoly (p : MvPolynomial σ K) : algebraMap (MvPolynomial σ K) L p ∈ F := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K _ L]
        exact F.algebraMap_mem c
      | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
      | mul_X p s hp =>
        rw [map_mul]
        exact F.mul_mem hp
          (hgens _ (List.mem_map.2 ⟨s, Finset.mem_toList.2 (Finset.mem_univ s), rfl⟩))
    exact F.div_mem (hpoly a) (hpoly b)
  let eqvF : L ≃ₐ[K] F :=
    (IntermediateField.topEquiv.symm).trans (IntermediateField.equivOfEq hF_top.symm)
  let δ : Derivation K L L :=
    { toFun := fun z ↦ δF (eqvF z)
      map_add' := fun z₁ z₂ ↦ by simp [map_add]
      map_smul' := fun c z ↦ by
        change δF (eqvF (c • z)) = c • δF (eqvF z)
        rw [Algebra.smul_def, map_mul eqvF, AlgEquiv.commutes eqvF c, ← Algebra.smul_def,
          δF.map_smul, Algebra.smul_def]
      map_one_eq_zero' := by simp
      leibniz' := fun z₁ z₂ ↦ by
        change δF (eqvF (z₁ * z₂)) = z₁ • δF (eqvF z₂) + z₂ • δF (eqvF z₁)
        rw [map_mul eqvF, δF.leibniz]
        have hsm (x : F) (y : L) : x • y = (x : L) * y := rfl
        have heqv (z : L) : ((eqvF z : F) : L) = z := rfl
        rw [hsm, hsm, heqv z₁, heqv z₂, smul_eq_mul, smul_eq_mul] }
  have hval (j : S) : δ (f j) = if j = i₀ then 1 else 0 := by
    have hmemE : f j ∈ E := IntermediateField.subset_adjoin K B (hsub ⟨j, rfl⟩)
    rw [show δ (f j) = δ₀ ⟨f j, hmemE⟩ from hδF ⟨f j, hmemE⟩ (hEF hmemE),
      show (⟨f j, hmemE⟩ : E) = algebraMap A E ⟨f j, Algebra.subset_adjoin (hsub ⟨j, rfl⟩)⟩
        from rfl, Derivation.extendOfIsLocalization_algebraMap]
    let bj : B := ⟨f j, hsub ⟨j, rfl⟩⟩
    have he : e ⟨f j, Algebra.subset_adjoin (hsub ⟨j, rfl⟩)⟩ = X bj :=
      e.symm.injective (by rw [e.symm_apply_apply]; exact Subtype.ext (he_symm_X bj).symm)
    change ((e.symm (pderiv b₀ (e ⟨f j, _⟩)) : A) : L) = _
    rw [he]; by_cases hj : j = i₀
    · subst hj; simp [show bj = b₀ from rfl]
    · have hbj_ne : bj ≠ b₀ := fun h ↦ hj (hAI.injective (congrArg Subtype.val h))
      simp [pderiv_X_of_ne hbj_ne, hj]
  exact ⟨δ, by simpa [f] using hval i₀, fun j hj ↦ by simpa [f, hj] using hval j⟩

/-- **Jacobian criterion for algebraic independence of rational functions**: over a field `K` of
characteristic zero and finite `σ`, `S ⊆ τ` is independent in `ratJacobianMatroid P Q` iff
`{ratFrac P Q j | j ∈ S}` is algebraically independent over `K`. -/
theorem ratJacobianMatroid_indep_iff_algebraicIndependent {K σ τ : Type*} [Field K] [CharZero K]
    [Finite σ] (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (S : Set τ) :
    (ratJacobianMatroid P Q).Indep S ↔ AlgebraicIndependent K (fun j : S ↦ ratFrac P Q j) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨fun hInd ↦ algebraicIndependent_iff.2 fun q hq ↦
    poly_eval_fracPDeriv_eq_zero P Q hInd hq, fun hAI ↦ ?_⟩
  rw [ratJacobianMatroid_indep_iff, linearIndependent_iff]; intro c hc; ext i₀
  obtain ⟨δ, hδ1, hδ0⟩ := exists_derivation_dual_of_algebraicIndependent P Q hAI i₀
  have hsum : ∑ s : σ, (c.sum fun j a ↦ a * fracPDeriv s (ratFrac P Q j)) *
      δ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X s)) =
      0 := Finset.sum_eq_zero fun s _ ↦ by
    have hs := congrFun hc s
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hs ⊢; rw [hs, zero_mul]
  have hδ_eq (j : S) : δ (ratFrac P Q j) = ∑ s : σ, fracPDeriv s (ratFrac P Q j) *
      δ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X s)) :=
    derivation_eq_sum_fracPDeriv δ _
  have hswap : c.sum (fun j a ↦ a * δ (ratFrac P Q j)) =
      ∑ s : σ, (c.sum fun j a ↦ a * fracPDeriv s (ratFrac P Q j)) *
        δ (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (X s)) := by
    simp_rw [Finsupp.sum, hδ_eq, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum] at hswap
  by_cases hi₀ : i₀ ∈ c.support
  · rw [Finsupp.sum, Finset.sum_eq_single i₀] at hswap
    · rw [hδ1, mul_one] at hswap; exact hswap
    · intro j _ hji₀; rw [hδ0 j hji₀, mul_zero]
    · intro hnot; exact (hnot hi₀).elim
  · exact Finsupp.notMem_support_iff.1 hi₀

end JacobianCriterion

/-! ### 3. Generic evaluation of the Jacobian matroid and rank -/

section GenericEvaluation

private noncomputable def ratNumJacobiPoly {K σ τ : Type*} [CommRing K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) : Matrix τ σ (MvPolynomial σ K) :=
  Matrix.of fun i s ↦ MvPolynomial.pderiv s (P i) * Q - P i * MvPolynomial.pderiv s Q

private lemma det_submatrix_ratSymJacobiMatrix {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {k : ℕ} (r : Fin k → τ) (c : Fin k → σ) :
    ((ratSymJacobiMatrix P Q).submatrix r c).det =
      ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q) ^ 2)⁻¹ ^ k *
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
          (((ratNumJacobiPoly P Q).submatrix r c).det) := by
  let L := FractionRing (MvPolynomial σ K); let ιL : MvPolynomial σ K →+* L := algebraMap _ L
  have hmat : (ratSymJacobiMatrix P Q).submatrix r c =
      ((ιL Q) ^ 2)⁻¹ • ((ratNumJacobiPoly P Q).submatrix r c).map ιL := by
    ext a b
    simp only [Matrix.submatrix_apply, ratSymJacobiMatrix_apply, fracPDeriv_ratFrac,
      Matrix.smul_apply, Matrix.map_apply, ratNumJacobiPoly, Matrix.of_apply, smul_eq_mul,
      map_sub, map_mul, div_eq_inv_mul]; rfl
  rw [hmat, Matrix.det_smul, ← RingHom.mapMatrix_apply, RingHom.map_det, Fintype.card_fin]

private lemma det_submatrix_ratJacobiMatrixAt {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (x : σ → K) {k : ℕ}
    (r : Fin k → τ) (c : Fin k → σ) :
    ((ratJacobiMatrixAt P Q x).submatrix r c).det =
      ((MvPolynomial.eval x Q) ^ 2)⁻¹ ^ k *
        MvPolynomial.eval x (((ratNumJacobiPoly P Q).submatrix r c).det) := by
  have hmat : (ratJacobiMatrixAt P Q x).submatrix r c =
      ((MvPolynomial.eval x Q) ^ 2)⁻¹ •
        ((ratNumJacobiPoly P Q).submatrix r c).map (MvPolynomial.eval x) := by
    ext a b; simp [ratNumJacobiPoly, div_eq_inv_mul]
  rw [hmat, Matrix.det_smul, ← RingHom.mapMatrix_apply, RingHom.map_det, Fintype.card_fin]

private lemma exists_submatrix_row_li {F α β : Type*} [Field F] [Finite α] [Finite β]
    (A : Matrix α β F) : ∃ e : Fin A.rank → α, LinearIndependent F (A.submatrix e id).row := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range A.row)
  let _ : Fintype s := ((Set.finite_range A.row).subset hs_sub).fintype
  have hcard : Fintype.card s = A.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span,
      A.finrank_span_range_row, eq_comm] at h
  let eqv : Fin A.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin A.rank ↦ hs_sub (eqv a).property
  exact ⟨e, (by ext a j; exact congrFun (he a) j :
    (A.submatrix e id).row = fun a ↦ (eqv a).val) ▸ hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero_of_rank_field {F α β : Type*} [Field F]
    [Finite α] [Finite β] (A : Matrix α β F) :
    ∃ (e₁ : Fin A.rank → α) (e₂ : Fin A.rank → β), (A.submatrix e₁ e₂).det ≠ 0 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨e₁, hli₁⟩ := exists_submatrix_row_li A
  let B : Matrix (Fin A.rank) β F := A.submatrix e₁ id
  have hB_rk : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose, ← B.finrank_span_range_row,
      finrank_span_eq_card hli₁, Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li Bᵀ
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩; rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

private lemma colMatroid_transpose_indep_iff_exists_det {F τ σ : Type*} [Field F] [Finite σ]
    (A : Matrix τ σ F) (S : Set τ) :
    Aᵀ.colMatroid.Indep S ↔ ∃ (k : ℕ) (e : Fin k ≃ S) (c : Fin k → σ),
      (A.submatrix (fun a ↦ (e a).val) c).det ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  constructor
  · intro hS; rw [Matrix.colMatroid_indep_iff] at hS
    have hfin : Finite S := hS.finite; let _ : Fintype S := Fintype.ofFinite S
    let k := Fintype.card S; let e : Fin k ≃ S := (Fintype.equivFin S).symm
    let B : Matrix (Fin k) σ F := A.submatrix (fun a ↦ (e a).val) id
    have hB_li : LinearIndependent F B.row := hS.comp e e.injective
    have hB_rk : B.rank = k := by
      rw [← B.finrank_span_range_row, finrank_span_eq_card hB_li, Fintype.card_fin]
    obtain ⟨e₁, c', hdet⟩ := exists_submatrix_det_ne_zero_of_rank_field B
    have hli_rows := Matrix.linearIndependent_row_iff.2 (Matrix.nonsingular_iff_det_ne_zero.2 hdet)
    have he₁_inj : Function.Injective e₁ := fun a b hab ↦
      hli_rows.injective (funext fun j ↦ by simp [Matrix.row, hab])
    let eqv : Fin B.rank ≃ Fin k := Equiv.ofBijective e₁
      ((Fintype.bijective_iff_injective_and_card e₁).2 ⟨he₁_inj, by simp [hB_rk]⟩)
    refine ⟨k, e, c' ∘ eqv.symm, ?_⟩
    have hsub : (B.submatrix e₁ c').submatrix eqv.symm eqv.symm =
        A.submatrix (fun a ↦ (e a).val) (c' ∘ eqv.symm) := by
      ext a b; change B (eqv (eqv.symm a)) (c' (eqv.symm b)) = _; simp [B]
    rw [← hsub, Matrix.det_submatrix_equiv_self eqv.symm]; exact hdet
  · rintro ⟨k, e, c, hdet⟩; rw [Matrix.colMatroid_indep_iff]
    have hli := Matrix.linearIndependent_row_iff.2 (Matrix.nonsingular_iff_det_ne_zero.2 hdet)
    let proj : (σ → F) →ₗ[F] (Fin k → F) := LinearMap.funLeft F F c
    have hli_e : LinearIndependent F ((fun j : S ↦ Aᵀ.col j.val) ∘ e) :=
      LinearIndependent.of_comp proj (by
        have hfeq : proj ∘ (fun j : S ↦ Aᵀ.col j.val) ∘ e =
            (A.submatrix (fun a ↦ (e a).val) c).row := by ext a b; rfl
        rw [hfeq]; exact hli)
    exact (linearIndependent_equiv e (f := fun j : S ↦ Aᵀ.col j.val)).1 hli_e

private lemma matrix_rank_eq_colMatroid_transpose_rank {F τ σ : Type*} [Field F]
    [Finite σ] [Finite τ] (A : Matrix τ σ F) : A.rank = Aᵀ.colMatroid.rank := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : Fintype τ := Fintype.ofFinite τ
  rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col, ← Matroid.rk_ground,
    Matrix.colMatroid_ground, Matrix.colMatroid_rk_eq_finrank, Set.image_univ]; rfl

/-- At any regular point `x` (`MvPolynomial.eval x Q ≠ 0`), every independent set of
`(ratJacobiMatrixAt P Q x)ᵀ.colMatroid` is also independent in `ratJacobianMatroid P Q`. -/
theorem ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep {K σ τ : Type*} [Field K]
    [Finite σ] (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {x : σ → K}
    (hxQ : MvPolynomial.eval x Q ≠ 0) {S : Set τ}
    (hS : (ratJacobiMatrixAt P Q x)ᵀ.colMatroid.Indep S) : (ratJacobianMatroid P Q).Indep S := by
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨k, e, c, hdet⟩ := (colMatroid_transpose_indep_iff_exists_det _ S).1 hS
  rw [det_submatrix_ratJacobiMatrixAt] at hdet
  have hpoly_ne : ((ratNumJacobiPoly P Q).submatrix (fun a ↦ (e a).val) c).det ≠ 0 := fun h0 ↦ by
    simp [h0] at hdet
  let L := FractionRing (MvPolynomial σ K)
  have hQL : algebraMap (MvPolynomial σ K) L Q ≠ 0 := (map_ne_zero_iff (algebraMap _ L)
    (IsFractionRing.injective (MvPolynomial σ K) L)).2 fun h0 ↦ hxQ (by simp [h0])
  have hpolyL : algebraMap (MvPolynomial σ K) L
      (((ratNumJacobiPoly P Q).submatrix (fun a ↦ (e a).val) c).det) ≠ 0 :=
    (map_ne_zero_iff (algebraMap _ L) (IsFractionRing.injective _ L)).2 hpoly_ne
  rw [ratJacobianMatroid_def, colMatroid_transpose_indep_iff_exists_det]; refine ⟨k, e, c, ?_⟩
  rw [det_submatrix_ratSymJacobiMatrix]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hQL))) hpolyL

/-- At any regular point `x` (`MvPolynomial.eval x Q ≠ 0`), `(ratJacobiMatrixAt P Q x).rank ≤
(ratSymJacobiMatrix P Q).rank`. -/
theorem rank_ratJacobiMatrixAt_le {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {x : σ → K}
    (hxQ : MvPolynomial.eval x Q ≠ 0) :
    (ratJacobiMatrixAt P Q x).rank ≤ (ratSymJacobiMatrix P Q).rank := by
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨B, hB⟩ := (ratJacobiMatrixAt P Q x)ᵀ.colMatroid.exists_isBase
  have hBind := ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep P Q hxQ hB.indep
  calc (ratJacobiMatrixAt P Q x).rank
      = (ratJacobiMatrixAt P Q x)ᵀ.colMatroid.rank := matrix_rank_eq_colMatroid_transpose_rank _
    _ = B.ncard := hB.ncard_eq_rank.symm
    _ = (ratJacobianMatroid P Q).rk B := hBind.rk_eq_ncard.symm
    _ ≤ (ratJacobianMatroid P Q).rank := (ratJacobianMatroid P Q).rk_le_rank B
    _ = (ratSymJacobiMatrix P Q).rank :=
        (matrix_rank_eq_colMatroid_transpose_rank (ratSymJacobiMatrix P Q)).symm

/-- Generic evaluation of the Jacobian matroid and rank: for `[Finite σ] [Finite τ]` and
`Q ≠ 0`, there exists `g ≠ 0` such that on `{x | eval x Q ≠ 0 ∧ eval x g ≠ 0}`, the pointwise
column matroid equals `ratJacobianMatroid P Q` and the ranks agree. -/
theorem exists_poly_ratJacobiMatrixAt_colMatroid_eq {K σ τ : Type*} [Field K]
    [Finite σ] [Finite τ] (P : τ → MvPolynomial σ K) {Q : MvPolynomial σ K} (hQ : Q ≠ 0) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      ∀ x : σ → K, MvPolynomial.eval x Q ≠ 0 → MvPolynomial.eval x g ≠ 0 →
        (ratJacobiMatrixAt P Q x)ᵀ.colMatroid = ratJacobianMatroid P Q ∧
          (ratJacobiMatrixAt P Q x).rank = (ratSymJacobiMatrix P Q).rank := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : Fintype τ := Fintype.ofFinite τ
  let ℐ : Finset (Finset τ) :=
    Finset.univ.filter fun S : Finset τ ↦ (ratJacobianMatroid P Q).Indep (S : Set τ)
  have hex (S : ℐ) : ∃ (k : ℕ) (e : Fin k ≃ (S.val : Set τ)) (c : Fin k → σ),
      ((ratNumJacobiPoly P Q).submatrix (fun a ↦ (e a).val) c).det ≠ 0 := by
    have hS : (ratJacobianMatroid P Q).Indep (S.val : Set τ) := (Finset.mem_filter.1 S.property).2
    rw [ratJacobianMatroid_def, colMatroid_transpose_indep_iff_exists_det] at hS
    obtain ⟨k, e, c, hdet⟩ := hS; rw [det_submatrix_ratSymJacobiMatrix] at hdet
    exact ⟨k, e, c, fun h0 ↦ hdet (by simp [h0])⟩
  choose k e c hdet using hex
  let g : MvPolynomial σ K :=
    Q * ∏ S : ℐ, ((ratNumJacobiPoly P Q).submatrix (fun a ↦ (e S a).val) (c S)).det
  refine ⟨g, mul_ne_zero hQ (Finset.prod_ne_zero_iff.2 fun S _ ↦ hdet S), fun x hxQ hxg ↦ ?_⟩
  have hcol : (ratJacobiMatrixAt P Q x)ᵀ.colMatroid = ratJacobianMatroid P Q := by
    refine Matroid.ext_indep rfl fun S _ ↦ ⟨fun hS ↦
      ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep P Q hxQ hS, fun hS ↦ ?_⟩
    let Sf : Finset τ := S.toFinset; have hSf_eq : (Sf : Set τ) = S := Set.coe_toFinset S
    let S' : ℐ := ⟨Sf, Finset.mem_filter.2 ⟨Finset.mem_univ _, hSf_eq.symm ▸ hS⟩⟩
    have hminor_eval : MvPolynomial.eval x
        ((ratNumJacobiPoly P Q).submatrix (fun a ↦ (e S' a).val) (c S')).det ≠ 0 := fun h0 ↦ by
      apply hxg; simp only [g, map_mul, map_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ S') h0, mul_zero]
    rw [← hSf_eq, colMatroid_transpose_indep_iff_exists_det]; refine ⟨k S', e S', c S', ?_⟩
    rw [det_submatrix_ratJacobiMatrixAt]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hxQ))) hminor_eval
  refine ⟨hcol, ?_⟩
  rw [matrix_rank_eq_colMatroid_transpose_rank, hcol, ratJacobianMatroid_def,
    ← matrix_rank_eq_colMatroid_transpose_rank (ratSymJacobiMatrix P Q)]

end GenericEvaluation

/-! ### 4. Exact Zariski dimension of a rational image (Sullivant Thm. 16.1.7) -/

section RationalImageDimension

private noncomputable def ratClearDenom {K σ τ : Type*} [CommRing K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (q : MvPolynomial τ K) : MvPolynomial σ K :=
  ∑ d ∈ q.support,
    C (q.coeff d) * Q ^ (q.totalDegree - d.degree) * d.prod fun j e ↦ P j ^ e

private lemma map_ratClearDenom {K F σ τ : Type*} [CommRing K] [Field F] [Algebra K F]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) (q : MvPolynomial τ K)
    (φ : MvPolynomial σ K →ₐ[K] F) (hQ : φ Q ≠ 0) :
    φ (ratClearDenom P Q q) = (φ Q) ^ q.totalDegree * aeval (fun j ↦ φ (P j) / φ Q) q := by
  classical
  rw [ratClearDenom, map_sum]
  have hterm (d : τ →₀ ℕ) (hd : d ∈ q.support) :
      φ (C (q.coeff d) * Q ^ (q.totalDegree - d.degree) * d.prod fun j e ↦ P j ^ e) =
        (φ Q) ^ q.totalDegree *
          (algebraMap K F (q.coeff d) * d.prod fun j e ↦ (φ (P j) / φ Q) ^ e) := by
    have hdeg : d.degree ≤ q.totalDegree := le_totalDegree hd
    rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_pow, map_finsuppProd]
    have hprod : (d.prod fun j e ↦ φ (P j ^ e)) =
        (φ Q) ^ d.degree * (d.prod fun j e ↦ (φ (P j) / φ Q) ^ e) := by
      simp only [Finsupp.prod, map_pow, div_pow, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum]
      change _ = (φ Q) ^ d.degree * ((∏ x ∈ d.support, φ (P x) ^ d x) /
        (φ Q) ^ (∑ x ∈ d.support, d x))
      rw [show (∑ x ∈ d.support, d x) = d.degree from rfl, mul_div_cancel₀ _ (pow_ne_zero _ hQ)]
    have hpow : (φ Q) ^ q.totalDegree = (φ Q) ^ (q.totalDegree - d.degree) * (φ Q) ^ d.degree := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    rw [hprod, hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1

private lemma nonempty_of_vanishingIdeal_eq_bot {K σ : Type*} [Field K] {U : Set (σ → K)}
    (hU : vanishingIdeal K U = ⊥) : U.Nonempty := by
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, vanishingIdeal_empty] at hU; exact top_ne_bot hU

/-- For any Zariski-dense subset `U ⊆ {x | MvPolynomial.aeval x Q ≠ 0}` (`vanishingIdeal K U = ⊥`),
the vanishing ideal of `ratEval P Q '' U` is `RingHom.ker (MvPolynomial.aeval (ratFrac P Q))`. -/
theorem vanishingIdeal_ratEval_image {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hU : MvPolynomial.vanishingIdeal K U = ⊥)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    MvPolynomial.vanishingIdeal K (ratEval P Q '' U) =
      RingHom.ker (MvPolynomial.aeval (ratFrac P Q) :
        MvPolynomial τ K →ₐ[K] FractionRing (MvPolynomial σ K)).toRingHom := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_vanishingIdeal_eq_bot hU
  let L := FractionRing (MvPolynomial σ K)
  let ιL : MvPolynomial σ K →ₐ[K] L := IsScalarTower.toAlgHom K (MvPolynomial σ K) L
  have hQL : ιL Q ≠ 0 := (map_ne_zero_iff (algebraMap (MvPolynomial σ K) L)
    (IsFractionRing.injective (MvPolynomial σ K) L)).2 fun h0 ↦ hUQ hx₀ (by simp [h0])
  ext q; rw [mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hev_iff : (∀ y ∈ ratEval P Q '' U, aeval y q = 0) ↔
      ratClearDenom P Q q ∈ vanishingIdeal K U := by
    rw [mem_vanishingIdeal_iff]; refine ⟨fun h x hx ↦ ?_, fun h _ ⟨x, hx, hy⟩ ↦ ?_⟩
    · rw [map_ratClearDenom P Q q (aeval x) (hUQ hx),
        show (fun j ↦ aeval x (P j) / aeval x Q) = ratEval P Q x from rfl,
        h (ratEval P Q x) ⟨x, hx, rfl⟩, mul_zero]
    · subst hy; have h0 := h x hx
      rw [map_ratClearDenom P Q q (aeval x) (hUQ hx), mul_eq_zero] at h0
      exact h0.resolve_left (pow_ne_zero _ (hUQ hx))
  rw [hev_iff, hU, Ideal.mem_bot]
  constructor
  · intro h0; have hL := congrArg ιL h0
    rw [map_zero, map_ratClearDenom P Q q ιL hQL, mul_eq_zero] at hL
    exact hL.resolve_left (pow_ne_zero _ hQL)
  · intro h0; apply IsFractionRing.injective (MvPolynomial σ K) L
    change ιL (ratClearDenom P Q q) = algebraMap (MvPolynomial σ K) L 0
    rw [map_ratClearDenom P Q q ιL hQL, show (fun j ↦ ιL (P j) / ιL Q) = ratFrac P Q from rfl,
      h0, mul_zero, map_zero]

/-- For a Zariski-dense subset `U ⊆ D(Q)`, `ratEval P Q '' U` is Zariski irreducible. -/
theorem isIrreducible_affineZariski_ratEval_image {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hU : MvPolynomial.vanishingIdeal K U = ⊥)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) (ratEval P Q '' U) := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal,
    vanishingIdeal_ratEval_image P Q hU hUQ]
  exact RingHom.ker_isPrime _

/-- For a Zariski-dense subset `U ⊆ D(Q)`, `zariskiClosure K (ratEval P Q '' U)` is Zariski
irreducible. -/
theorem isIrreducible_zariskiClosure_ratEval_image {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hU : MvPolynomial.vanishingIdeal K U = ⊥)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ)
      (MvPolynomial.zariskiClosure K (ratEval P Q '' U)) :=
  isIrreducible_affineZariski_closure (isIrreducible_affineZariski_ratEval_image P Q hU hUQ)

/-- **Algebraic form of the rational-map dimension theorem (Sullivant Thm. 16.1.7)**: over a field
`K` of characteristic zero with `[Finite σ] [Finite τ]`, for any Zariski-dense subset
`U ⊆ D(Q)`, the coordinate ring of the Zariski closure of `ratEval P Q '' U` has Krull dimension
equal to `(ratSymJacobiMatrix P Q).rank`. -/
theorem ringKrullDim_quotient_vanishingIdeal_ratEval_image {K σ τ : Type*} [Field K] [CharZero K]
    [Finite σ] [Finite τ] (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K)
    {U : Set (σ → K)} (hU : MvPolynomial.vanishingIdeal K U = ⊥)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    ringKrullDim (MvPolynomial τ K ⧸
        MvPolynomial.vanishingIdeal K (MvPolynomial.zariskiClosure K (ratEval P Q '' U))) =
      ((ratSymJacobiMatrix P Q).rank : WithBot ℕ∞) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let L := FractionRing (MvPolynomial σ K)
  let f : MvPolynomial τ K →ₐ[K] L := aeval (ratFrac P Q)
  have hker : vanishingIdeal K (zariskiClosure K (ratEval P Q '' U)) =
      RingHom.ker f.rangeRestrict.toRingHom := by
    rw [vanishingIdeal_zariskiClosure, vanishingIdeal_ratEval_image P Q hU hUQ]
    ext q; change f q = 0 ↔ f.rangeRestrict q = 0; simp [Subtype.ext_iff]
  let eqv := (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f.rangeRestrict) f.rangeRestrict_surjective)
  have : Algebra.FiniteType K f.range :=
    Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective
  rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv, TauCeti.ringKrullDim_eq_toNat_trdeg K f.range]
  congr 1
  have htrdeg_fin := trdeg_lt_aleph0_of_finiteType (R := K) (S := f.range)
  have hfaith : FaithfulSMul K f.range :=
    (faithfulSMul_iff_algebraMap_injective K f.range).2 (RingHom.injective _)
  refine le_antisymm ?_ ?_
  · have hgen : Algebra.adjoin K (Set.range fun j : τ ↦ f.rangeRestrict (X j)) = ⊤ :=
      eq_top_iff.mpr fun ⟨_, q, hq⟩ _ ↦ by
        have h1 : f.rangeRestrict q = aeval (fun j : τ ↦ f.rangeRestrict (X j)) q := by
          simpa [Function.comp_def] using AlgHom.congr_fun (aeval_unique f.rangeRestrict) q
        change (⟨_, q, hq⟩ : f.range) ∈ _
        rw [show (⟨_, q, hq⟩ : f.range) = f.rangeRestrict q from Subtype.ext hq.symm, h1,
          ← aeval_range]
        exact ⟨q, rfl⟩
    have : Algebra.IsAlgebraic
        (Algebra.adjoin K (Set.range fun j : τ ↦ f.rangeRestrict (X j))) f.range :=
      Algebra.isAlgebraic_iff.mpr fun x _ ↦
        isAlgebraic_algebraMap (⟨x, hgen.symm ▸ trivial⟩ : Algebra.adjoin K _)
    obtain ⟨t, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := K)
      (Set.range fun j : τ ↦ f.rangeRestrict (X j))
    let _ : Fintype t := ((Set.finite_range _).subset ht_sub).fintype
    choose e he using fun a : t ↦ ht_sub a.property
    have he_inj : Function.Injective e := fun a b hab ↦ Subtype.ext ((he a).symm.trans (hab ▸ he b))
    have hAI_t : AlgebraicIndependent K (fun a : t ↦ ratFrac P Q (e a)) := by
      have h1 : AlgebraicIndependent K (fun a : t ↦ f.rangeRestrict (X (e a))) :=
        (_root_.funext he : _ = Subtype.val) ▸ ht_basis.1
      rw [show (fun a : t ↦ ratFrac P Q (e a)) =
          fun a : t ↦ f.range.val (f.rangeRestrict (X (e a))) from funext fun a ↦ by simp [f]]
      exact h1.map' (f := f.range.val) Subtype.val_injective
    have hInd : (ratJacobianMatroid P Q).Indep (Set.range e) :=
      (ratJacobianMatroid_indep_iff_algebraicIndependent P Q (Set.range e)).2
        ((algebraicIndependent_equiv (Equiv.ofInjective e he_inj)
          (f := fun j : Set.range e ↦ ratFrac P Q j)).1 hAI_t)
    have hcard_le : Fintype.card t ≤ (ratSymJacobiMatrix P Q).rank := calc
      Fintype.card t = (Set.range e).ncard := by
        rw [Set.ncard_range_of_injective he_inj, Nat.card_eq_fintype_card]
      _ = (ratJacobianMatroid P Q).rk (Set.range e) := hInd.rk_eq_ncard.symm
      _ ≤ (ratJacobianMatroid P Q).rank := (ratJacobianMatroid P Q).rk_le_rank _
      _ = (ratSymJacobiMatrix P Q).rank :=
        (matrix_rank_eq_colMatroid_transpose_rank (ratSymJacobiMatrix P Q)).symm
    have hcard_eq := ht_basis.lift_cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at hcard_eq
    have htr_eq : (Algebra.trdeg K f.range).toNat = Fintype.card t := by
      simpa [Cardinal.toNat_lift] using (congrArg Cardinal.toNat hcard_eq).symm
    exact htr_eq ▸ hcard_le
  · obtain ⟨B, hB⟩ := (ratJacobianMatroid P Q).exists_isBase
    have hAI_B := (ratJacobianMatroid_indep_iff_algebraicIndependent P Q B).1 hB.indep
    have hAI_range : AlgebraicIndependent K (fun j : B ↦ f.rangeRestrict (X j)) := by
      refine AlgebraicIndependent.of_comp f.range.val ?_; convert hAI_B using 1; ext j; simp [f]
    let _ : Fintype B := (Set.toFinite B).fintype; have hle := hAI_range.lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Cardinal.lift_natCast] at hle
    have htoNat := Cardinal.toNat_le_toNat hle (by rwa [Cardinal.lift_lt_aleph0])
    simp only [Cardinal.toNat_natCast, Cardinal.toNat_lift] at htoNat
    rwa [hB.ncard_eq_rank, ratJacobianMatroid_def,
      ← matrix_rank_eq_colMatroid_transpose_rank (ratSymJacobiMatrix P Q)] at htoNat

private noncomputable def slicePoly {K σ : Type*} [CommRing K] {i : ℕ}
    (cSlice : Fin i ↪ σ) (v : σ → K) (s : σ) : MvPolynomial (Fin i) K :=
  @dite _ (∃ k : Fin i, cSlice k = s) (Classical.propDecidable _)
    (fun h ↦ X (Classical.choose h)) (fun _ ↦ C (v s))

private lemma slicePoly_cSlice {K σ : Type*} [CommRing K] {i : ℕ}
    (cSlice : Fin i ↪ σ) (v : σ → K) (k : Fin i) :
    slicePoly cSlice v (cSlice k) = X k := by
  classical
  dsimp only [slicePoly]; split_ifs
  · exact congrArg X (cSlice.injective (Classical.choose_spec ‹_›))
  · exact absurd (⟨k, rfl⟩ : ∃ k' : Fin i, cSlice k' = cSlice k) ‹_›

private lemma slicePoly_not {K σ : Type*} [CommRing K] {i : ℕ} (cSlice : Fin i ↪ σ)
    (v : σ → K) {s : σ} (hs : ¬ ∃ k : Fin i, cSlice k = s) :
    slicePoly cSlice v s = C (v s) := by
  dsimp only [slicePoly]; exact dite_eq_right hs

private lemma aeval_slicePoly_t₀ {K σ : Type*} [CommRing K] {i : ℕ}
    (cSlice : Fin i ↪ σ) (v : σ → K) :
    (fun s ↦ aeval (fun k ↦ v (cSlice k)) (slicePoly cSlice v s)) = v := by
  ext s; by_cases hs : ∃ k : Fin i, cSlice k = s
  · obtain ⟨k, rfl⟩ := hs; simp [slicePoly_cSlice]
  · simp [slicePoly_not cSlice v hs]

private lemma slice_ratSymJacobiMatrix_rank_eq {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hUQ : U ⊆ {x : σ → K | aeval x Q ≠ 0}) {v : σ → K} (hv : v ∈ U)
    {d i : ℕ} (hi : i ≤ d) (rIdx : Fin d ↪ τ) (cSlice : Fin i ↪ σ)
    (hdet : ((ratJacobiMatrixAt P Q v).submatrix (fun a ↦ rIdx (Fin.castLE hi a)) cSlice).det ≠ 0) :
    (ratSymJacobiMatrix (fun j ↦ aeval (slicePoly cSlice v) (P j))
      (aeval (slicePoly cSlice v) Q)).rank = i := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let L := slicePoly cSlice v; let t₀ : Fin i → K := fun k ↦ v (cSlice k)
  let Pslice (j : τ) := aeval L (P j); let Qslice := aeval L Q
  refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
  have hpd_slice (f : MvPolynomial σ K) (b : Fin i) :
      pderiv b (aeval L f) = aeval L (pderiv (cSlice b) f) := by
    rw [pderiv_aeval]; refine (Finset.sum_eq_single (cSlice b) ?_ ?_).trans ?_
    · intro s _ hs; have hzero : pderiv b (L s) = 0 := by
        by_cases hsex : ∃ k : Fin i, cSlice k = s
        · obtain ⟨k, rfl⟩ := hsex; rw [show L (cSlice k) = X k from slicePoly_cSlice _ _ _]
          exact pderiv_X_of_ne fun hbk ↦ hs (congrArg cSlice hbk)
        · rw [show L s = C (v s) from slicePoly_not _ _ hsex]; simp
      simp [hzero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [show L (cSlice b) = X b from slicePoly_cSlice _ _ _, pderiv_X_self, mul_one]
  have heval_slice (f : MvPolynomial σ K) :
      MvPolynomial.eval t₀ (aeval L f) = MvPolynomial.eval v f := by
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    have hcomp := DFunLike.congr_fun (comp_aeval (R := K) L (aeval t₀)) f
    change aeval t₀ (aeval L f) = aeval (fun s ↦ aeval t₀ (L s)) f at hcomp
    rwa [aeval_slicePoly_t₀] at hcomp
  have hsub_jac : (ratJacobiMatrixAt Pslice Qslice t₀).submatrix
      (fun a ↦ rIdx (Fin.castLE hi a)) id =
      (ratJacobiMatrixAt P Q v).submatrix (fun a ↦ rIdx (Fin.castLE hi a)) cSlice := by
    ext a b; simp only [Matrix.submatrix_apply, id_eq, ratJacobiMatrixAt_apply, Pslice, Qslice]
    rw [hpd_slice, hpd_slice, heval_slice, heval_slice, heval_slice, heval_slice]
  have hQt₀ : MvPolynomial.eval t₀ Qslice ≠ 0 := by
    rw [heval_slice, ← aeval_eq_eval]; exact hUQ hv
  calc i = Fintype.card (Fin i) := (Fintype.card_fin i).symm
    _ = ((ratJacobiMatrixAt Pslice Qslice t₀).submatrix
          (fun a ↦ rIdx (Fin.castLE hi a)) id).rank :=
        (Matrix.rank_of_det_ne_zero (hsub_jac ▸ hdet)).symm
    _ ≤ (ratJacobiMatrixAt Pslice Qslice t₀).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (ratSymJacobiMatrix Pslice Qslice).rank := rank_ratJacobiMatrixAt_le _ _ hQt₀

private lemma isIrreducible_preimage_subtype_zariski {K τ : Type*} [Field K]
    {Z A : Set (τ → K)} (hAZ : A ⊆ Z)
    (hirr : @IsIrreducible (τ → K) (affineZariskiTopology K τ) A) :
    @IsIrreducible {y // y ∈ Z} (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ))
      (Subtype.val ⁻¹' A) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  refine ⟨let ⟨y, hy⟩ := hirr.nonempty; ⟨⟨y, hAZ hy⟩, hy⟩, fun W₁ W₂ hW₁ hW₂ h1 h2 ↦ ?_⟩
  obtain ⟨W₁', hW₁', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₁
  obtain ⟨W₂', hW₂', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₂
  obtain ⟨x₁, hx₁, hxW₁⟩ := h1; obtain ⟨x₂, hx₂, hxW₂⟩ := h2
  obtain ⟨z, hz, hz1, hz2⟩ := hirr.isPreirreducible W₁' W₂' hW₁' hW₂'
    ⟨x₁.val, hx₁, hxW₁⟩ ⟨x₂.val, hx₂, hxW₂⟩
  exact ⟨⟨z, hAZ hz⟩, hz, hz1, hz2⟩

private lemma topologicalKrullDim_zariskiClosure_ratEval_image_of_slice_dense
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hU : MvPolynomial.vanishingIdeal K U = ⊥)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0})
    (hv_ex : ∃ v ∈ U, (ratJacobiMatrixAt P Q v).rank = (ratSymJacobiMatrix P Q).rank)
    (hslice_dense : ∀ (v : σ → K) (_ : v ∈ U) (i : ℕ) (L : σ → MvPolynomial (Fin i) K),
      v ∈ Set.range (fun t s ↦ MvPolynomial.aeval t (L s)) →
      MvPolynomial.vanishingIdeal K ((fun t s ↦ MvPolynomial.aeval t (L s)) ⁻¹' U) = ⊥) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (ratEval P Q '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      ((ratSymJacobiMatrix P Q).rank : WithBot ℕ∞) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let d := (ratSymJacobiMatrix P Q).rank; let Z := MvPolynomial.zariskiClosure K (ratEval P Q '' U)
  refine le_antisymm ((topologicalKrullDim_subspace_le_ringKrullDim_quotient Z).trans (by
    rw [MvPolynomial.vanishingIdeal_zariskiClosure,
      ← MvPolynomial.vanishingIdeal_zariskiClosure (k := K) (ratEval P Q '' U),
      ringKrullDim_quotient_vanishingIdeal_ratEval_image P Q hU hUQ])) ?_
  obtain ⟨v, hv, hv_rk⟩ := hv_ex
  obtain ⟨e₁, e₂, hdet_v⟩ := exists_submatrix_det_ne_zero_of_rank_field (ratJacobiMatrixAt P Q v)
  let e₁' : Fin d → τ := e₁ ∘ finCongr hv_rk.symm; let e₂' : Fin d → σ := e₂ ∘ finCongr hv_rk.symm
  have hdet_v' : ((ratJacobiMatrixAt P Q v).submatrix e₁' e₂').det ≠ 0 := by
    have hsub : (ratJacobiMatrixAt P Q v).submatrix e₁' e₂' =
        ((ratJacobiMatrixAt P Q v).submatrix e₁ e₂).submatrix (finCongr hv_rk.symm)
          (finCongr hv_rk.symm) := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]; exact hdet_v
  have hli_r := Matrix.linearIndependent_row_iff.2 (Matrix.nonsingular_iff_det_ne_zero.2 hdet_v')
  have hli_c := (Matrix.nonsingular_iff_det_ne_zero.2 hdet_v').linearIndependent_col
  let rIdx : Fin d ↪ τ := ⟨e₁', fun a b hab ↦ hli_r.injective (funext fun j ↦ by simp [hab])⟩
  let cIdx : Fin d ↪ σ := ⟨e₂', fun a b hab ↦ hli_c.injective (funext fun i ↦ by simp [hab])⟩
  obtain ⟨π, hπ⟩ := Matrix.exists_perm_forall_leading_det_ne_zero
    ((ratJacobiMatrixAt P Q v).submatrix rIdx cIdx) hdet_v'
  let cSlice (i : ℕ) (hi : i ≤ d) : Fin i ↪ σ := (Fin.castLEEmb hi).trans (π.toEmbedding.trans cIdx)
  let L (i : ℕ) (hi : i ≤ d) := slicePoly (cSlice i hi) v
  let ιMap (i : ℕ) (hi : i ≤ d) (t : Fin i → K) (s : σ) : K := MvPolynomial.aeval t (L i hi s)
  let Uslice (i : ℕ) (hi : i ≤ d) : Set (Fin i → K) := ιMap i hi ⁻¹' U
  let Pslice (i : ℕ) (hi : i ≤ d) (j : τ) := MvPolynomial.aeval (L i hi) (P j)
  let Qslice (i : ℕ) (hi : i ≤ d) := MvPolynomial.aeval (L i hi) Q
  have hUslice_van (i : ℕ) (hi : i ≤ d) : MvPolynomial.vanishingIdeal K (Uslice i hi) = ⊥ :=
    hslice_dense v hv i (L i hi) ⟨fun k ↦ v (cSlice i hi k), aeval_slicePoly_t₀ (cSlice i hi) v⟩
  have hUslice_Q (i : ℕ) (hi : i ≤ d) :
      Uslice i hi ⊆ {t : Fin i → K | aeval t (Qslice i hi) ≠ 0} := fun t ht ↦ by
    have hcomp := DFunLike.congr_fun (comp_aeval (R := K) (L i hi) (aeval t)) Q
    change aeval t (Qslice i hi) = aeval (ιMap i hi t) Q at hcomp
    rw [Set.mem_ofPred_eq, hcomp]; exact hUQ ht
  have hrat_eq (i : ℕ) (hi : i ≤ d) (t : Fin i → K) :
      ratEval (Pslice i hi) (Qslice i hi) t = ratEval P Q (ιMap i hi t) := by
    ext j; simp only [ratEval_apply, Pslice, Qslice]
    have hp := DFunLike.congr_fun (comp_aeval (R := K) (L i hi) (aeval t)) (P j)
    have hq := DFunLike.congr_fun (comp_aeval (R := K) (L i hi) (aeval t)) Q
    change aeval t (aeval (L i hi) (P j)) = aeval (ιMap i hi t) (P j) at hp
    change aeval t (aeval (L i hi) Q) = aeval (ιMap i hi t) Q at hq
    rw [hp, hq]
  have himg_mono {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (hij : i ≤ j) :
      ratEval (Pslice i hi) (Qslice i hi) '' Uslice i hi ⊆
        ratEval (Pslice j hj) (Qslice j hj) '' Uslice j hj := by
    rintro _ ⟨t, ht, rfl⟩
    let t' : Fin j → K := fun k ↦ if hk : (k : ℕ) < i then t ⟨k, hk⟩ else v (cSlice j hj k)
    have hι_eq : ιMap j hj t' = ιMap i hi t := by
      ext s; by_cases hs_i : ∃ k : Fin i, cSlice i hi k = s
      · obtain ⟨k, rfl⟩ := hs_i
        have hcs : cSlice j hj (Fin.castLE hij k) = cSlice i hi k := rfl
        dsimp only [ιMap, L]
        rw [slicePoly_cSlice, ← hcs, slicePoly_cSlice, aeval_X, aeval_X]
        dsimp only [t']; split_ifs
        · rfl
        · exact absurd k.isLt ‹_›
      · by_cases hs_j : ∃ k : Fin j, cSlice j hj k = s
        · obtain ⟨k, rfl⟩ := hs_j; have hnot : ¬ (k : ℕ) < i := fun hk ↦ hs_i ⟨⟨k, hk⟩, rfl⟩
          dsimp only [ιMap, L]; rw [slicePoly_cSlice, slicePoly_not _ _ hs_i, aeval_X, aeval_C]
          simp [t', hnot]
        · simp [ιMap, L, slicePoly_not _ _ hs_i, slicePoly_not _ _ hs_j]
    exact ⟨t', by simpa [Uslice, hι_eq] using ht, by rw [hrat_eq, hrat_eq, hι_eq]⟩
  have hjac_rank (i : ℕ) (hi : i ≤ d) :
      (ratSymJacobiMatrix (Pslice i hi) (Qslice i hi)).rank = i :=
    slice_ratSymJacobiMatrix_rank_eq P Q hUQ hv hi rIdx (cSlice i hi) (hπ i hi)
  let Ccl (k : Fin (d + 1)) := zariskiClosure K
    (ratEval (Pslice k.val (Nat.lt_succ_iff.1 k.isLt)) (Qslice k.val (Nat.lt_succ_iff.1 k.isLt)) ''
      Uslice k.val (Nat.lt_succ_iff.1 k.isLt))
  have hC_sub (k : Fin (d + 1)) : Ccl k ⊆ Z :=
    (zariskiClosure K).monotone fun _ ⟨t, ht, hy⟩ ↦
      ⟨ιMap k.val _ t, ht, hy ▸ (hrat_eq k.val _ t).symm⟩
  let chainFun : Fin (d + 1) → IrreducibleCloseds {y // y ∈ Z} := fun k ↦
    ⟨Subtype.val ⁻¹' Ccl k, isIrreducible_preimage_subtype_zariski (hC_sub k)
      (isIrreducible_zariskiClosure_ratEval_image _ _ (hUslice_van k.val _) (hUslice_Q k.val _)),
      IsClosed.preimage continuous_subtypeVal (by
        dsimp only [Ccl]; rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure)⟩
  have hchain : StrictMono chainFun := fun a b hab ↦ by
    let ha := Nat.lt_succ_iff.1 a.isLt; let hb := Nat.lt_succ_iff.1 b.isLt
    refine lt_of_le_of_ne (fun y hy ↦
      (zariskiClosure K).monotone (himg_mono ha hb hab.le) hy) fun heq ↦ ?_
    have hsub_eq : Ccl b ⊆ Ccl a :=
      fun y hy ↦ (Set.ext_iff.1 (congrArg SetLike.coe heq) ⟨y, hC_sub b hy⟩).2 hy
    have hvan_eq : vanishingIdeal K (Ccl a) = vanishingIdeal K (Ccl b) :=
      le_antisymm (vanishingIdeal_anti_mono hsub_eq)
        (vanishingIdeal_anti_mono ((zariskiClosure K).monotone (himg_mono ha hb hab.le)))
    have hdim_a := ringKrullDim_quotient_vanishingIdeal_ratEval_image
      (Pslice a.val ha) (Qslice a.val ha) (hUslice_van a.val ha) (hUslice_Q a.val ha)
    have hdim_b := ringKrullDim_quotient_vanishingIdeal_ratEval_image
      (Pslice b.val hb) (Qslice b.val hb) (hUslice_van b.val hb) (hUslice_Q b.val hb)
    rw [hjac_rank a.val ha] at hdim_a; rw [hjac_rank b.val hb, ← hvan_eq, hdim_a] at hdim_b
    exact (ne_of_lt (by exact_mod_cast hab : (a.val : WithBot ℕ∞) < (b.val : WithBot ℕ∞))) hdim_b
  rw [topologicalKrullDim]
  exact Order.LTSeries.length_le_krullDim ⟨d, chainFun, fun _ ↦ hchain Fin.castSucc_lt_succ⟩

private lemma exists_eval_ne_zero_of_vanishingIdeal_eq_bot {K σ : Type*} [Field K]
    {U : Set (σ → K)} (hU : MvPolynomial.vanishingIdeal K U = ⊥) {g : MvPolynomial σ K}
    (hg : g ≠ 0) : ∃ v ∈ U, MvPolynomial.eval v g ≠ 0 := by
  by_contra hall; push Not at hall
  exact hg (Ideal.mem_bot.1 (hU ▸ fun x hx ↦ by simpa [aeval_eq_eval] using hall x hx))

/-- **Rational-Map Dimension Theorem (Sullivant Thm. 16.1.7, Zariski-open case)**: over any
field `K` of characteristic zero and finite `σ, τ`, if `U ⊆ {x | MvPolynomial.aeval x Q ≠ 0}` is a
nonempty Zariski-open subset of `σ → K`, then the Zariski closure of `ratEval P Q '' U` has
topological Krull dimension equal to `(ratSymJacobiMatrix P Q).rank`. -/
theorem topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_zariski
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hUopen : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hUne : U.Nonempty)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (ratEval P Q '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      ((ratSymJacobiMatrix P Q).rank : WithBot ℕ∞) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have : PreirreducibleSpace (σ → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
  have hUvan : vanishingIdeal K U = ⊥ :=
    dense_affineZariski_iff_vanishingIdeal_eq_bot.1 (hUopen.dense hUne)
  obtain ⟨x₀, hx₀⟩ := hUne
  have hQ0 : Q ≠ 0 := fun h0 ↦ hUQ hx₀ (h0 ▸ map_zero _)
  obtain ⟨g, hg0, hg⟩ := exists_poly_ratJacobiMatrixAt_colMatroid_eq P hQ0
  obtain ⟨v, hvU, hvg⟩ := exists_eval_ne_zero_of_vanishingIdeal_eq_bot hUvan hg0
  refine topologicalKrullDim_zariskiClosure_ratEval_image_of_slice_dense P Q hUvan hUQ
    ⟨v, hvU, (hg v (by simpa [← aeval_eq_eval] using hUQ hvU) hvg).2⟩ ?_
  intro w hw i L ⟨t₀, ht₀⟩
  let _ : TopologicalSpace (Fin i → K) := affineZariskiTopology K (Fin i)
  have : PreirreducibleSpace (Fin i → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
  let ι : (Fin i → K) → (σ → K) := fun t s ↦ aeval t (L s)
  exact dense_affineZariski_iff_vanishingIdeal_eq_bot.1
    ((hUopen.preimage (continuous_affineZariski_poly L)).dense
      ⟨t₀, by change ι t₀ ∈ U; rwa [show ι t₀ = w from ht₀]⟩)

/-- **Rational-Map Dimension Theorem (Sullivant Thm. 16.1.7, Euclidean/topological-open case)**:
over any `T₁` perfect topological field `K` of characteristic zero that is a topological ring
(in particular `K = ℝ` or `ℂ`), if `U ⊆ {x | MvPolynomial.aeval x Q ≠ 0}` is nonempty open in
the product topology on `σ → K`, then `zariskiClosure K (ratEval P Q '' U)` has topological
Krull dimension equal to `(ratSymJacobiMatrix P Q).rank`. -/
theorem topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_topological
    {K σ τ : Type*} [Field K] [CharZero K] [TopologicalSpace K] [T1Space K] [PerfectSpace K]
    [IsTopologicalRing K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (Q : MvPolynomial σ K) {U : Set (σ → K)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUQ : U ⊆ {x : σ → K | MvPolynomial.aeval x Q ≠ 0}) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (ratEval P Q '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      ((ratSymJacobiMatrix P Q).rank : WithBot ℕ∞) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have hUvan : vanishingIdeal K U = ⊥ :=
    vanishingIdeal_eq_bot_of_nonempty_interior (by rwa [hUopen.interior_eq])
  obtain ⟨x₀, hx₀⟩ := hUne
  have hQ0 : Q ≠ 0 := fun h0 ↦ hUQ hx₀ (h0 ▸ map_zero _)
  obtain ⟨g, hg0, hg⟩ := exists_poly_ratJacobiMatrixAt_colMatroid_eq P hQ0
  obtain ⟨v, hvU, hvg⟩ := exists_eval_ne_zero_of_vanishingIdeal_eq_bot hUvan hg0
  refine topologicalKrullDim_zariskiClosure_ratEval_image_of_slice_dense P Q hUvan hUQ
    ⟨v, hvU, (hg v (by simpa [← aeval_eq_eval] using hUQ hvU) hvg).2⟩ ?_
  intro w hw i L ⟨t₀, ht₀⟩
  let ι : (Fin i → K) → (σ → K) := fun t s ↦ aeval t (L s)
  have hpre_open : IsOpen (ι ⁻¹' U) :=
    hUopen.preimage (continuous_pi fun s ↦ continuous_aeval (L s))
  exact vanishingIdeal_eq_bot_of_nonempty_interior
    (by rw [hpre_open.interior_eq]; exact ⟨t₀, by change ι t₀ ∈ U; rwa [show ι t₀ = w from ht₀]⟩)

/-- **Rational-Map Dimension Theorem over `ℝ` (Sullivant Thm. 16.1.7, Euclidean-open case)**:
for any nonempty Euclidean-open subset `U ⊆ {x : σ → ℝ | MvPolynomial.aeval x Q ≠ 0}`, the Zariski
closure of `ratEval P Q '' U` in `τ → ℝ` has topological Krull dimension equal to
`(ratSymJacobiMatrix P Q).rank`. -/
theorem topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_real
    {σ τ : Type*} [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ) {U : Set (σ → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUQ : U ⊆ {x : σ → ℝ | MvPolynomial.aeval x Q ≠ 0}) :
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure ℝ (ratEval P Q '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℝ τ)) =
      ((ratSymJacobiMatrix P Q).rank : WithBot ℕ∞) :=
  topologicalKrullDim_zariskiClosure_ratEval_image_of_isOpen_topological P Q hUopen hUne hUQ

end RationalImageDimension

/-! ### 5. Hollering–Sullivant Proposition 10 and identifiability witnesses -/

section HolleringSullivant

/-- For Zariski-closed `Z₁`, `¬ vanishingIdeal K Z₁ ≤ vanishingIdeal K Z₂` iff `¬ Z₂ ⊆ Z₁`. -/
theorem not_vanishingIdeal_le_iff_not_subset_of_isClosed {K τ : Type*} [Field K]
    {Z₁ Z₂ : Set (τ → K)} (hZ₁ : @IsClosed (τ → K) (affineZariskiTopology K τ) Z₁) :
    ¬ MvPolynomial.vanishingIdeal K Z₁ ≤ MvPolynomial.vanishingIdeal K Z₂ ↔ ¬ Z₂ ⊆ Z₁ := by
  have hcl : zeroLocus K (vanishingIdeal K Z₁) = Z₁ := by
    simpa [zariskiClosure_apply] using isClosed_affineZariski_iff_zariskiClosure.1 hZ₁
  refine not_congr ?_
  calc vanishingIdeal K Z₁ ≤ vanishingIdeal K Z₂
      ↔ Z₂ ⊆ zeroLocus K (vanishingIdeal K Z₁) :=
        (le_zeroLocus_iff_le_vanishingIdeal (I := vanishingIdeal K Z₁) (V := Z₂)).symm
    _ ↔ Z₂ ⊆ Z₁ := by rw [hcl]

/-- **General Zariski dimension-drop theorem**: if `Z₁, Z₂ ⊆ τ → K` are Zariski-closed with
`[Finite τ]`, `Z₂` is Zariski-irreducible of finite coordinate-ring Krull dimension `d₂`, and
`vanishingIdeal K Z₁ ≰ vanishingIdeal K Z₂`, then `topologicalKrullDim (Z₁ ∩ Z₂) < d₂`. -/
theorem topologicalKrullDim_inter_lt_of_matroid_witness {K τ : Type*} [Field K] [Finite τ]
    {Z₁ Z₂ : Set (τ → K)}
    (hZ₁ : @IsClosed (τ → K) (affineZariskiTopology K τ) Z₁)
    (hZ₂ : @IsClosed (τ → K) (affineZariskiTopology K τ) Z₂)
    (hZ₂_irr : @IsIrreducible (τ → K) (affineZariskiTopology K τ) Z₂) {d₂ : ℕ}
    (hd₂ : ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K Z₂) = (d₂ : WithBot ℕ∞))
    (hnot : ¬ MvPolynomial.vanishingIdeal K Z₁ ≤ MvPolynomial.vanishingIdeal K Z₂) :
    @topologicalKrullDim {y // y ∈ Z₁ ∩ Z₂}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) < (d₂ : WithBot ℕ∞) := by
  classical
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  have : NoetherianSpace (τ → K) := noetherianSpace_affineZariski
  obtain ⟨𝒲, h𝒲_fin, h𝒲_cl, h𝒲_irr, _, h𝒲_cov⟩ :=
    TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace (hZ₁.inter hZ₂)
  rcases 𝒲.eq_empty_or_nonempty with rfl | h𝒲_ne
  · have hempty : Z₁ ∩ Z₂ = ∅ := by simpa using h𝒲_cov
    have hsub_empty : IsEmpty {y // y ∈ Z₁ ∩ Z₂} := ⟨fun y ↦ by simpa [hempty] using y.property⟩
    have : IsEmpty (IrreducibleCloseds {y // y ∈ Z₁ ∩ Z₂}) :=
      ⟨fun C ↦ C.isIrreducible.nonempty.elim fun y _ ↦ hsub_empty.false y⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]; exact WithBot.bot_lt_coe _
  · let _ : Fintype 𝒲 := h𝒲_fin.fintype; have : Nonempty 𝒲 := h𝒲_ne.to_subtype
    have hcov : Z₁ ∩ Z₂ ⊆ ⋃ W : 𝒲, (W : Set (τ → K)) := by
      rw [h𝒲_cov]; intro y hy; obtain ⟨W, hW, hyW⟩ := Set.mem_sUnion.1 hy
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hyW⟩
    have hle := topologicalKrullDim_iUnion_le (fun W : 𝒲 ↦ h𝒲_cl W.val W.property) hcov
    obtain ⟨W₀, hW₀⟩ := exists_eq_ciSup_of_finite (f := fun W : 𝒲 ↦
      @topologicalKrullDim {y // y ∈ (W : Set (τ → K))}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)))
    rw [← hW₀] at hle; refine hle.trans_lt ?_
    have hW₀_sub : W₀.val ⊆ Z₁ ∩ Z₂ := by rw [h𝒲_cov]; exact Set.subset_sUnion_of_mem W₀.property
    have : (vanishingIdeal K Z₂).IsPrime :=
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hZ₂_irr
    have hq_prime : (vanishingIdeal K W₀.val).IsPrime :=
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (h𝒲_irr W₀.val W₀.property)
    have hlt_ideal : vanishingIdeal K Z₂ < vanishingIdeal K W₀.val := by
      refine lt_of_le_of_ne (vanishingIdeal_anti_mono (hW₀_sub.trans Set.inter_subset_right))
        fun heq ↦ hnot ?_
      rw [heq]; exact vanishingIdeal_anti_mono (hW₀_sub.trans Set.inter_subset_left)
    have hadd := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt_ideal; rw [hd₂] at hadd
    have : Nontrivial (MvPolynomial τ K ⧸ vanishingIdeal K W₀.val) :=
      Ideal.Quotient.nontrivial_iff.2 hq_prime.ne_top
    have hdim_lt : ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K W₀.val) <
        (d₂ : WithBot ℕ∞) := by
      cases hdim : ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K W₀.val)
          using WithBot.recBotCoe with
      | bot => exact WithBot.bot_lt_coe _
      | coe n =>
        cases n using ENat.recTopCoe with
        | top => rw [hdim] at hadd
                 exact absurd (WithBot.coe_le_coe.1 hadd) (not_le_of_gt (by simp))
        | coe m => rw [hdim] at hadd; exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast hadd)
    exact (topologicalKrullDim_subspace_le_ringKrullDim_quotient W₀.val).trans_lt hdim_lt

/-- **Hollering–Sullivant Proposition 10 (algebraic-matroid generic identifiability criterion)**:
given two rational parametrizations `(P₁, Q₁)` on Zariski-dense `U₁ ⊆ D(Q₁)` and `(P₂, Q₂)` on
Zariski-dense `U₂ ⊆ D(Q₂)` over a field `K` of characteristic zero, if there exists `S : Set τ`
independent in `ratJacobianMatroid P₂ Q₂` and dependent in `ratJacobianMatroid P₁ Q₁`, then the
intersection `Z₁ ∩ Z₂` of their Zariski closures has topological Krull dimension strictly less
than `(ratSymJacobiMatrix P₂ Q₂).rank`. -/
theorem topologicalKrullDim_inter_ratEval_lt_of_indep_not_indep
    {K σ₁ σ₂ τ : Type*} [Field K] [CharZero K] [Finite σ₁] [Finite σ₂] [Finite τ]
    (P₁ : τ → MvPolynomial σ₁ K) (Q₁ : MvPolynomial σ₁ K)
    (P₂ : τ → MvPolynomial σ₂ K) (Q₂ : MvPolynomial σ₂ K)
    {U₁ : Set (σ₁ → K)} (hU₁_van : MvPolynomial.vanishingIdeal K U₁ = ⊥)
    (hU₁Q : U₁ ⊆ {x : σ₁ → K | MvPolynomial.aeval x Q₁ ≠ 0})
    {U₂ : Set (σ₂ → K)} (hU₂_van : MvPolynomial.vanishingIdeal K U₂ = ⊥)
    (hU₂Q : U₂ ⊆ {x : σ₂ → K | MvPolynomial.aeval x Q₂ ≠ 0})
    {S : Set τ} (hS₂ : (ratJacobianMatroid P₂ Q₂).Indep S)
    (hS₁ : ¬ (ratJacobianMatroid P₁ Q₁).Indep S) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K (ratEval P₁ Q₁ '' U₁) ∩
          MvPolynomial.zariskiClosure K (ratEval P₂ Q₂ '' U₂)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) <
      ((ratSymJacobiMatrix P₂ Q₂).rank : WithBot ℕ∞) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let Z₁ := zariskiClosure K (ratEval P₁ Q₁ '' U₁); let Z₂ := zariskiClosure K (ratEval P₂ Q₂ '' U₂)
  have hZ₁_cl : IsClosed Z₁ := by
    change IsClosed (zariskiClosure K _)
    rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
  have hZ₂_cl : IsClosed Z₂ := by
    change IsClosed (zariskiClosure K _)
    rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
  have hAI₂ := (ratJacobianMatroid_indep_iff_algebraicIndependent P₂ Q₂ S).1 hS₂
  have hnotAI₁ : ¬ AlgebraicIndependent K (fun j : S ↦ ratFrac P₁ Q₁ j) := by
    rwa [← ratJacobianMatroid_indep_iff_algebraicIndependent P₁ Q₁ S]
  rw [algebraicIndependent_iff] at hnotAI₁; push Not at hnotAI₁
  obtain ⟨q, hq_ev, hq_ne⟩ := hnotAI₁; let q' : MvPolynomial τ K := rename Subtype.val q
  have hq'_mem₁ : q' ∈ vanishingIdeal K Z₁ := by
    rw [vanishingIdeal_zariskiClosure, vanishingIdeal_ratEval_image P₁ Q₁ hU₁_van hU₁Q,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]; exact hq_ev
  have hq'_not₂ : q' ∉ vanishingIdeal K Z₂ := by
    rw [vanishingIdeal_zariskiClosure, vanishingIdeal_ratEval_image P₂ Q₂ hU₂_van hU₂Q,
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    intro h0; exact hq_ne (hAI₂.eq_zero_of_aeval_eq_zero q h0)
  exact topologicalKrullDim_inter_lt_of_matroid_witness hZ₁_cl hZ₂_cl
    (isIrreducible_zariskiClosure_ratEval_image P₂ Q₂ hU₂_van hU₂Q)
    (ringKrullDim_quotient_vanishingIdeal_ratEval_image P₂ Q₂ hU₂_van hU₂Q)
    fun hle ↦ hq'_not₂ (hle hq'_mem₁)

/-- **Different-dimension identifiability lemma**: for any two subsets `Z₁, Z₂ ⊆ τ → K` with
unequal Zariski topological Krull dimensions, `Z₁ ∩ Z₂` has dimension `< max (dim Z₁) (dim Z₂)`. -/
theorem topologicalKrullDim_inter_lt_max_of_ne {K τ : Type*} [Field K] {Z₁ Z₂ : Set (τ → K)}
    (hneq : @topologicalKrullDim {y // y ∈ Z₁}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≠
      @topologicalKrullDim {y // y ∈ Z₂}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ))) :
    @topologicalKrullDim {y // y ∈ Z₁ ∩ Z₂}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) <
      max (@topologicalKrullDim {y // y ∈ Z₁}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)))
        (@topologicalKrullDim {y // y ∈ Z₂}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ))) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  have h1 : @topologicalKrullDim {y // y ∈ Z₁ ∩ Z₂} _ ≤ @topologicalKrullDim {y // y ∈ Z₁} _ :=
    topologicalKrullDim_subspace_mono Set.inter_subset_left
  have h2 : @topologicalKrullDim {y // y ∈ Z₁ ∩ Z₂} _ ≤ @topologicalKrullDim {y // y ∈ Z₂} _ :=
    topologicalKrullDim_subspace_mono Set.inter_subset_right
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · rw [max_eq_right hlt.le]; exact h1.trans_lt hlt
  · rw [max_eq_left hgt.le]; exact h2.trans_lt hgt

end HolleringSullivant

/-! ### 6. Concrete positive and negative witnesses on `Fin 2 → ℚ` -/

section Witnesses

private lemma circleQ_ne_zero (x : Fin 1 → ℚ) :
    aeval x (1 + X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
  simp only [map_add, map_one, map_pow, aeval_X]; positivity

private lemma projBallQ_ne_zero (x : Fin 2 → ℚ) :
    aeval x (1 + X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  simp only [map_add, map_one, map_pow, aeval_X]; positivity

/-- Positive Jacobian-matroid witness on `Fin 2 → ℚ`: for `t ↦ ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`,
`{0}` is independent in `ratJacobianMatroid`. -/
theorem ratJacobianMatroid_circle_indep_singleton_zero :
    (ratJacobianMatroid (![1 - X 0 ^ 2, 2 * X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
      (1 + X 0 ^ 2)).Indep ({0} : Set (Fin 2)) := by
  let x₀ : Fin 1 → ℚ := ![1]
  have hxQ : MvPolynomial.eval x₀ (1 + X 0 ^ 2) ≠ 0 := by
    simpa [← aeval_eq_eval] using circleQ_ne_zero x₀
  refine ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep _ _ hxQ ?_
  rw [Matrix.colMatroid_indep_iff, linearIndependent_unique_iff]; intro h0
  have hval := congrFun h0 0; simp [x₀] at hval

/-- Negative Jacobian-matroid witness on `Fin 2 → ℚ`: for `t ↦ ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`,
`Set.univ : Set (Fin 2)` is dependent in `ratJacobianMatroid`. -/
theorem not_ratJacobianMatroid_circle_indep_univ :
    ¬ (ratJacobianMatroid (![1 - X 0 ^ 2, 2 * X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
      (1 + X 0 ^ 2)).Indep (Set.univ : Set (Fin 2)) := by
  intro hind; have hle := hind.encard_le_eRank
  have hrk : (ratJacobianMatroid (![1 - X 0 ^ 2, 2 * X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
      (1 + X 0 ^ 2)).rank ≤ 1 := by
    rw [ratJacobianMatroid_def]; exact (Matrix.colMatroid_rank_le _).trans (by simp)
  have heRank : (ratJacobianMatroid (![1 - X 0 ^ 2, 2 * X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
      (1 + X 0 ^ 2)).eRank ≤ 1 := by rw [← Matroid.cast_rank_eq]; exact_mod_cast hrk
  have h2 : (Set.univ : Set (Fin 2)).encard = 2 := by simp
  rw [h2] at hle; have h21 : (2 : ℕ∞) ≤ 1 := hle.trans heRank; norm_num at h21

/-- Positive 2D Jacobian-matroid witness on `Fin 2 → ℚ`: for
`(x₀, x₁) ↦ (x₀/(1 + x₀^2 + x₁^2), x₁/(1 + x₀^2 + x₁^2))`, `Set.univ` is independent and
the symbolic Jacobian rank is `2`. -/
theorem ratJacobianMatroid_projBall_indep_univ :
    (ratJacobianMatroid (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
      (1 + X 0 ^ 2 + X 1 ^ 2)).Indep (Set.univ : Set (Fin 2)) ∧
    (ratSymJacobiMatrix (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
      (1 + X 0 ^ 2 + X 1 ^ 2)).rank = 2 := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1]
  let Q : MvPolynomial (Fin 2) ℚ := 1 + X 0 ^ 2 + X 1 ^ 2; let x₀ : Fin 2 → ℚ := ![0, 0]
  have hxQ : MvPolynomial.eval x₀ Q ≠ 0 := by
    dsimp only [Q]; rw [← aeval_eq_eval]; exact projBallQ_ne_zero x₀
  have hjac : ratJacobiMatrixAt P Q x₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, x₀, pderiv_X]
  have hindAt : (ratJacobiMatrixAt P Q x₀)ᵀ.colMatroid.Indep (Set.univ : Set (Fin 2)) := by
    rw [hjac, Matrix.transpose_one, ← Set.range_id,
      Matrix.colMatroid_indep_range_iff_det_ne_zero _ Function.injective_id]; simp
  refine ⟨ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep P Q hxQ hindAt,
    le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_⟩
  calc 2 = (ratJacobiMatrixAt P Q x₀).rank := by rw [hjac, Matrix.rank_one, Fintype.card_fin]
    _ ≤ (ratSymJacobiMatrix P Q).rank := rank_ratJacobiMatrixAt_le P Q hxQ

/-- Dimension-drop witness comparing the rational circle (`rank = 1`) and the 2D rational ball map
(`rank = 2`) in `Fin 2 → ℚ`. -/
theorem topologicalKrullDim_inter_circle_projBall_lt_two :
    @topologicalKrullDim {y : Fin 2 → ℚ //
        y ∈ zariskiClosure ℚ (ratEval (![1 - X 0 ^ 2, 2 * X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
            (1 + X 0 ^ 2) '' Set.univ) ∩
          zariskiClosure ℚ (ratEval (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
            (1 + X 0 ^ 2 + X 1 ^ 2) '' Set.univ)}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℚ (Fin 2))) < 2 := by
  have hlt := topologicalKrullDim_inter_ratEval_lt_of_indep_not_indep _ _ _ _
    vanishingIdeal_univ (fun x _ ↦ circleQ_ne_zero x)
    vanishingIdeal_univ (fun x _ ↦ projBallQ_ne_zero x)
    ratJacobianMatroid_projBall_indep_univ.1 not_ratJacobianMatroid_circle_indep_univ
  exact lt_of_lt_of_eq hlt (by simp [ratJacobianMatroid_projBall_indep_univ.2])

/-- Equal-dimension Hollering–Sullivant Proposition 10 witness on `Fin 2 → ℚ`: the two
1-dimensional rational curves `t ↦ (t/(1 + t^2), 1)` and `t ↦ (1, t/(1 + t^2))` both have
Jacobian rank `1`, yet their Zariski closures intersect in dimension `< 1`. -/
theorem topologicalKrullDim_inter_ratCurveHoriz_ratCurveVert_lt_one :
    @topologicalKrullDim {y : Fin 2 → ℚ //
        y ∈ zariskiClosure ℚ (ratEval (![X 0, 1 + X 0 ^ 2] : Fin 2 → MvPolynomial (Fin 1) ℚ)
            (1 + X 0 ^ 2) '' Set.univ) ∩
          zariskiClosure ℚ (ratEval (![1 + X 0 ^ 2, X 0] : Fin 2 → MvPolynomial (Fin 1) ℚ)
            (1 + X 0 ^ 2) '' Set.univ)}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℚ (Fin 2))) < 1 := by
  let P₁ : Fin 2 → MvPolynomial (Fin 1) ℚ := ![X 0, 1 + X 0 ^ 2]
  let P₂ : Fin 2 → MvPolynomial (Fin 1) ℚ := ![1 + X 0 ^ 2, X 0]
  let Q : MvPolynomial (Fin 1) ℚ := 1 + X 0 ^ 2; let x₀ : Fin 1 → ℚ := ![0]
  have hxQ : MvPolynomial.eval x₀ Q ≠ 0 := by
    dsimp only [Q]; rw [← aeval_eq_eval]; exact circleQ_ne_zero x₀
  have hS₂ : (ratJacobianMatroid P₂ Q).Indep ({1} : Set (Fin 2)) := by
    refine ratJacobianMatroid_indep_of_ratJacobiMatrixAt_indep P₂ Q hxQ ?_
    rw [Matrix.colMatroid_indep_iff, linearIndependent_unique_iff]; intro h0
    have hval := congrFun h0 0; simp [P₂, Q, x₀] at hval
  have hS₁ : ¬ (ratJacobianMatroid P₁ Q).Indep ({1} : Set (Fin 2)) := by
    rw [ratJacobianMatroid_indep_iff, linearIndependent_unique_iff]; intro hne; apply hne; ext s
    have hQ0 : algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (fun h0 ↦ hxQ (by simp [h0]))
    have hrat1 : ratFrac P₁ Q 1 = 1 := by
      rw [ratFrac_apply]; simp only [P₁, Q, Matrix.cons_val_one]; exact div_self hQ0
    change fracPDeriv s (ratFrac P₁ Q 1) = 0; rw [hrat1, fracPDeriv_one]
  have hrk2 : (ratSymJacobiMatrix P₂ Q).rank = 1 := by
    refine le_antisymm ((Matrix.rank_le_card_width _).trans (by simp)) ?_
    have h1 := hS₂.encard_le_eRank
    rw [Set.encard_singleton, ratJacobianMatroid_def, ← Matroid.cast_rank_eq,
      ← matrix_rank_eq_colMatroid_transpose_rank] at h1; exact_mod_cast h1
  have hlt := topologicalKrullDim_inter_ratEval_lt_of_indep_not_indep P₁ Q P₂ Q
    vanishingIdeal_univ (fun x _ ↦ circleQ_ne_zero x)
    vanishingIdeal_univ (fun x _ ↦ circleQ_ne_zero x) hS₂ hS₁
  exact lt_of_lt_of_eq hlt (by simp [hrk2])

end Witnesses

end AlgebraicGeometry
