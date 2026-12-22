/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax

/-!
# Closed Convex Hull of Finite Blaschke Products in the Disc Algebra

This module constructs finite Blaschke factors and products inside the complex disc algebra
`Complex.DiskAlgebra` ($A(\mathbb{D})$) and gives a direct proof under standard Lean axioms of
Fisher's closed-convex-hull theorem (Garnett, *Bounded Analytic Functions*, Ch. V, Corollary 2.4,
p. 196): the closed unit ball of $A(\mathbb{D})$ equals the norm-closed convex hull of the
nonconstant monic finite Blaschke products (and hence also of all finite Blaschke products with
unimodular phase factors).

## Main declarations

* `Complex.blaschkeFactorDA`, `Complex.blaschkeFactorDA_def`,
  `Complex.coe_blaschkeFactorDA_apply`, `Complex.norm_blaschkeFactorDA`: single unit-disc
  Blaschke factors in `Complex.DiskAlgebra` with supremum norm `1`.
* `Complex.blaschkeProductDA`, `Complex.blaschkeProductDA_def`,
  `Complex.coe_blaschkeProductDA_apply`, `Complex.blaschkeProductDA_zero`,
  `Complex.blaschkeProductDA_singleton`, `Complex.blaschkeProductDA_cons`,
  `Complex.blaschkeProductDA_mul`, `Complex.blaschkeProductDA_eq_algebraMap_mul`,
  `Complex.norm_blaschkeProductDA`: finite Blaschke products in `Complex.DiskAlgebra`.
* `Complex.finiteBlaschkeDiskAlgebraSet`, `Complex.unimodularFiniteBlaschkeDiskAlgebraSet` and
  their `_def`/`_iff` APIs: sets of nonconstant monic and phase-rotated finite Blaschke products.
* `Complex.exists_average_blaschkeFactorDA_sub_algebraMap_lt`: uniform approximation of any
  unimodular constant by a finite equal-weight average of single Blaschke factors.
* `Complex.closure_convexHull_finiteBlaschkeDiskAlgebraSet`,
  `Complex.closure_convexHull_unimodularFiniteBlaschkeDiskAlgebraSet`,
  `Complex.mem_closedBall_diskAlgebra_iff_mem_closure_convexHull_finiteBlaschke`,
  `Complex.exists_convexCombination_finiteBlaschke_norm_sub_lt`: Fisher's closed-convex-hull
  theorem in `Complex.DiskAlgebra`.
* `Complex.diskCoord_mem_finiteBlaschkeDiskAlgebraSet`,
  `Complex.two_smul_diskCoord_notMem_closure_convexHull_finiteBlaschke`: non-vacuity and
  sharpness witnesses.

## References

* Vern I. Paulsen, Dinesh Singh, *A Simple Proof of Bohr's Inequality*, arXiv:2201.10251 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Set Filter
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Section 1: Finite Blaschke Products in `Complex.DiskAlgebra` -/

section FiniteBlaschkeDiskAlgebra

/-- Single unit-disc Blaschke factor $z \mapsto (z - a) / (1 - \overline{a} z)$ as an element
of `Complex.DiskAlgebra`, for `‖a‖ < 1`. -/
noncomputable def blaschkeFactorDA {a : ℂ} (ha : ‖a‖ < 1) : DiskAlgebra :=
  ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ blaschkeFactor a z.val,
    ((analyticOnNhd_blaschkeFactor a).mono
      (closedBall_subset_setOf_conj_mul_ne_one (isUnitDiscBlaschkeZeros_singleton.mpr ha) |>.trans
        fun _ hz ↦ hz a (Multiset.mem_singleton_self a))).continuousOn.domRestrict⟩,
    (differentiableOn_blaschkeProduct_ball 1 (isUnitDiscBlaschkeZeros_singleton.mpr ha)).congr
      fun z hz ↦ by
        rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
        change blaschkeFactor a z = blaschkeProduct 1 ({a} : Multiset ℂ) z
        rw [blaschkeProduct_singleton, Circle.coe_one, one_mul]⟩

/-- Definitional characterization of `Complex.blaschkeFactorDA`. -/
lemma blaschkeFactorDA_def {a : ℂ} (ha : ‖a‖ < 1) (z : closedBall (0 : ℂ) 1) :
    (blaschkeFactorDA ha).val z = blaschkeFactor a z.val := by rfl

/-- Pointwise evaluation of `Complex.blaschkeFactorDA`. -/
@[simp, grind =]
lemma coe_blaschkeFactorDA_apply {a : ℂ} (ha : ‖a‖ < 1) (z : closedBall (0 : ℂ) 1) :
    (blaschkeFactorDA ha).val z = blaschkeFactor a z.val := by rfl

/-- Every single Blaschke factor `Complex.blaschkeFactorDA ha` has supremum norm `1` in
`Complex.DiskAlgebra`. -/
theorem norm_blaschkeFactorDA {a : ℂ} (ha : ‖a‖ < 1) : ‖blaschkeFactorDA ha‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall_sphere_norm_le_diskAlgebra zero_le_one fun z hz ↦ ?_
    rw [coe_blaschkeFactorDA_apply]
    exact (norm_blaschkeFactor_eq_one ha (mem_sphere_zero_iff_norm.mpr hz)).le
  · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hval : ‖(blaschkeFactorDA ha).val ⟨1, h1⟩‖ = 1 := by
      rw [coe_blaschkeFactorDA_apply]
      exact norm_blaschkeFactor_eq_one ha (by simp)
    calc (1 : ℝ) = ‖(blaschkeFactorDA ha).val ⟨1, h1⟩‖ := hval.symm
      _ ≤ ‖blaschkeFactorDA ha‖ := norm_diskAlgebra_apply_le (blaschkeFactorDA ha) ⟨1, h1⟩

/-- Finite Blaschke product $z \mapsto u \prod_{a \in A} (z - a) / (1 - \overline{a} z)$ as an
element of `Complex.DiskAlgebra`. -/
noncomputable def blaschkeProductDA (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) : DiskAlgebra :=
  ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ blaschkeProduct u A z.val,
    (analyticOnNhd_blaschkeProduct_closedBall u hA).continuousOn.domRestrict⟩,
    (differentiableOn_blaschkeProduct_ball u hA).congr fun z hz ↦ by
      rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]; rfl⟩

/-- Definitional characterization of `Complex.blaschkeProductDA`. -/
lemma blaschkeProductDA_def (u : Circle) {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A)
    (z : closedBall (0 : ℂ) 1) :
    (blaschkeProductDA u hA).val z = blaschkeProduct u A z.val := by rfl

/-- Pointwise evaluation of `Complex.blaschkeProductDA`. -/
@[simp, grind =]
lemma coe_blaschkeProductDA_apply (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (z : closedBall (0 : ℂ) 1) :
    (blaschkeProductDA u hA).val z = blaschkeProduct u A z.val := by rfl

/-- The empty finite Blaschke product equals the constant `algebraMap ℂ DiskAlgebra (u : ℂ)`. -/
@[simp]
lemma blaschkeProductDA_zero (u : Circle) :
    blaschkeProductDA u isUnitDiscBlaschkeZeros_zero = algebraMap ℂ DiskAlgebra (u : ℂ) := by
  apply Subtype.ext; ext z
  simp [Algebra.algebraMap_eq_smul_one]

/-- A singleton monic finite Blaschke product coincides with `Complex.blaschkeFactorDA`. -/
lemma blaschkeProductDA_singleton {a : ℂ} (ha : ‖a‖ < 1) :
    blaschkeProductDA 1 (isUnitDiscBlaschkeZeros_singleton.mpr ha) = blaschkeFactorDA ha := by
  apply Subtype.ext; ext z
  simp [blaschkeProduct_singleton]

/-- Inserting a zero $a$ multiplies `Complex.blaschkeProductDA` by `Complex.blaschkeFactorDA`. -/
lemma blaschkeProductDA_cons (u : Circle) {a : ℂ} (ha : ‖a‖ < 1) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    blaschkeProductDA u (isUnitDiscBlaschkeZeros_cons.mpr ⟨ha, hA⟩) =
      blaschkeFactorDA ha * blaschkeProductDA u hA := by
  apply Subtype.ext; ext z
  change blaschkeProduct u (a ::ₘ A) z.val = blaschkeFactor a z.val * blaschkeProduct u A z.val
  exact blaschkeProduct_cons u a A z.val

/-- Multiplying two finite Blaschke products in `Complex.DiskAlgebra` multiplies their unimodular
phases and adds their zero multisets. -/
theorem blaschkeProductDA_mul (u v : Circle) {A B : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hB : IsUnitDiscBlaschkeZeros B) :
    blaschkeProductDA u hA * blaschkeProductDA v hB =
      blaschkeProductDA (u * v) (isUnitDiscBlaschkeZeros_add.mpr ⟨hA, hB⟩) := by
  apply Subtype.ext; ext z
  change blaschkeProduct u A z.val * blaschkeProduct v B z.val =
      blaschkeProduct (u * v) (A + B) z.val
  exact blaschkeProduct_mul_blaschkeProduct u v A B z.val

/-- Splitting off the unimodular phase factor `u` from `Complex.blaschkeProductDA u hA`. -/
theorem blaschkeProductDA_eq_algebraMap_mul (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    blaschkeProductDA u hA = algebraMap ℂ DiskAlgebra (u : ℂ) * blaschkeProductDA 1 hA := by
  apply Subtype.ext; ext z
  simp [blaschkeProduct_def, Algebra.algebraMap_eq_smul_one]

/-- Every finite Blaschke product in `Complex.DiskAlgebra` has supremum norm `1`. -/
theorem norm_blaschkeProductDA (u : Circle) {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A) :
    ‖blaschkeProductDA u hA‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall_sphere_norm_le_diskAlgebra zero_le_one fun z hz ↦ ?_
    rw [coe_blaschkeProductDA_apply]
    exact (norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr hz)).le
  · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hval : ‖(blaschkeProductDA u hA).val ⟨1, h1⟩‖ = 1 := by
      rw [coe_blaschkeProductDA_apply]
      exact norm_blaschkeProduct_eq_one u hA (by simp)
    calc (1 : ℝ) = ‖(blaschkeProductDA u hA).val ⟨1, h1⟩‖ := hval.symm
      _ ≤ ‖blaschkeProductDA u hA‖ := norm_diskAlgebra_apply_le (blaschkeProductDA u hA) ⟨1, h1⟩

/-- The set of nonconstant monic finite Blaschke products
$\prod_{k=1}^n (z - z_k)/(1 - \bar{z}_k z)$ ($n \ge 1$, $|z_k| < 1$) inside `Complex.DiskAlgebra`.
-/
def finiteBlaschkeDiskAlgebraSet : Set DiskAlgebra :=
  {B : DiskAlgebra | ∃ (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
    A ≠ 0 ∧ B = blaschkeProductDA 1 hA}

/-- Definitional formula for `Complex.finiteBlaschkeDiskAlgebraSet`. -/
lemma finiteBlaschkeDiskAlgebraSet_def :
    finiteBlaschkeDiskAlgebraSet =
      {B : DiskAlgebra | ∃ (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
        A ≠ 0 ∧ B = blaschkeProductDA 1 hA} := by rfl

/-- Membership characterization for `Complex.finiteBlaschkeDiskAlgebraSet`. -/
@[simp, grind =]
lemma mem_finiteBlaschkeDiskAlgebraSet_iff {B : DiskAlgebra} :
    B ∈ finiteBlaschkeDiskAlgebraSet ↔
      ∃ (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
        A ≠ 0 ∧ B = blaschkeProductDA 1 hA := by rfl

/-- The set of all finite Blaschke products $u \prod_{k=1}^n (z - z_k)/(1 - \bar{z}_k z)$
($u \in S^1$, $n \ge 0$, $|z_k| < 1$) inside `Complex.DiskAlgebra`. -/
def unimodularFiniteBlaschkeDiskAlgebraSet : Set DiskAlgebra :=
  {B : DiskAlgebra | ∃ (u : Circle) (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
    B = blaschkeProductDA u hA}

/-- Definitional formula for `Complex.unimodularFiniteBlaschkeDiskAlgebraSet`. -/
lemma unimodularFiniteBlaschkeDiskAlgebraSet_def :
    unimodularFiniteBlaschkeDiskAlgebraSet =
      {B : DiskAlgebra | ∃ (u : Circle) (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
        B = blaschkeProductDA u hA} := by rfl

/-- Membership characterization for `Complex.unimodularFiniteBlaschkeDiskAlgebraSet`. -/
@[simp, grind =]
lemma mem_unimodularFiniteBlaschkeDiskAlgebraSet_iff {B : DiskAlgebra} :
    B ∈ unimodularFiniteBlaschkeDiskAlgebraSet ↔
      ∃ (u : Circle) (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
        B = blaschkeProductDA u hA := by rfl

/-- Every nonconstant monic finite Blaschke product lies in
`Complex.unimodularFiniteBlaschkeDiskAlgebraSet`. -/
theorem finiteBlaschkeDiskAlgebraSet_subset_unimodular :
    finiteBlaschkeDiskAlgebraSet ⊆ unimodularFiniteBlaschkeDiskAlgebraSet := by
  intro B hB
  rcases hB with ⟨A, hA, _, rfl⟩
  exact ⟨1, A, hA, rfl⟩

/-- Every finite Blaschke product lies in the closed unit ball of `Complex.DiskAlgebra`. -/
theorem unimodularFiniteBlaschkeDiskAlgebraSet_subset_closedBall :
    unimodularFiniteBlaschkeDiskAlgebraSet ⊆ closedBall (0 : DiskAlgebra) 1 := by
  intro B hB
  rcases hB with ⟨u, A, hA, rfl⟩
  rw [mem_closedBall_zero_iff, norm_blaschkeProductDA]

end FiniteBlaschkeDiskAlgebra

/-! ### Section 2: Rational Unit-Circle Quotients as Finite Blaschke Products -/

section RationalToBlaschke

private lemma exists_blaschkeProduct_eq_of_poly_div_norm_one {P Q : Polynomial ℂ}
    (hQ_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Q.eval z ≠ 0)
    (hnorm_one : ∀ z ∈ sphere (0 : ℂ) 1, ‖P.eval z / Q.eval z‖ = 1) :
    ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, P.eval z / Q.eval z = blaschkeProduct u A z := by
  classical
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hnorm_one 1 (by simp)
    simp [h0] at h1
  let A : Multiset ℂ := P.roots.filter (fun a ↦ ‖a‖ < 1)
  have hA : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr fun _ ha ↦
    (Multiset.mem_filter.mp ha).2
  have hcount : ∀ a : ℂ, ‖a‖ < 1 → A.count a = P.rootMultiplicity a := fun a ha ↦ by
    simp [A, ha, Polynomial.count_roots]
  have hP_no_sph : ∀ z ∈ sphere (0 : ℂ) 1, P.eval z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hnorm_one z hz
    rw [h0, zero_div, norm_zero] at h1
    exact zero_ne_one h1
  have hfactor_aux :
      ∀ (S : Multiset ℂ) (P₀ : Polynomial ℂ), P₀ ≠ 0 → S ≤ P₀.roots →
        ∃ R : Polynomial ℂ,
          P₀ = (S.map fun a ↦ Polynomial.X - Polynomial.C a).prod * R := by
    intro S
    induction S using Multiset.induction_on with
    | empty => exact fun P₀ _ _ ↦ ⟨P₀, by simp⟩
    | cons a S ih =>
      intro P₀ hP₀_ne hS
      have ha_root : a ∈ P₀.roots := Multiset.mem_of_le hS (Multiset.mem_cons_self a S)
      obtain ⟨P', hP'⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots ha_root)
      have hP'_ne : P' ≠ 0 := fun h0 ↦ hP₀_ne (by rw [hP', h0, mul_zero])
      have hS_le : S ≤ P'.roots := by
        have hroots := Polynomial.roots_mul
          (show (Polynomial.X - Polynomial.C a) * P' ≠ 0 from hP' ▸ hP₀_ne)
        rw [← hP', Polynomial.roots_X_sub_C] at hroots
        rw [hroots] at hS
        exact (Multiset.cons_le_cons_iff a).mp (by simpa using hS)
      obtain ⟨R, hR⟩ := ih P' hP'_ne hS_le
      exact ⟨R, by rw [hP', hR, Multiset.map_cons, Multiset.prod_cons, mul_assoc]⟩
  obtain ⟨R, hPR⟩ := hfactor_aux A P hP_ne (Multiset.filter_le _ _)
  have hR_ne : ∀ z ∈ closedBall (0 : ℂ) 1, R.eval z ≠ 0 := fun z hz hRz ↦ by
    have hR0 : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPR, h0, mul_zero])
    have hz_lt : ‖z‖ < 1 := by
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
      · exact hlt
      · exact absurd (by rw [hPR, Polynomial.eval_mul, hRz, mul_zero] : P.eval z = 0)
          (hP_no_sph z (mem_sphere_zero_iff_norm.mpr heq))
    have hroots_eq : P.roots = A + R.roots := by
      have hne : (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod * R ≠ 0 := hPR ▸ hP_ne
      rw [hPR, Polynomial.roots_mul hne]
      congr 1
      clear hPR hne hR0 hRz
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hmul_ne : (Polynomial.X - Polynomial.C a) *
            (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 := by
          refine mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Multiset.prod_ne_zero fun h0 ↦ ?_)
          obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h0
          exact Polynomial.X_sub_C_ne_zero b hb
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hmul_ne,
          Polynomial.roots_X_sub_C, ih]
        simp
    have hcnt := congrArg (Multiset.count z) hroots_eq
    rw [Multiset.count_add, Polynomial.count_roots, hcount z hz_lt] at hcnt
    have hpos : 0 < Multiset.count z R.roots :=
      Multiset.count_pos.mpr ((Polynomial.mem_roots hR0).mpr hRz)
    omega
  let q : ℂ → ℂ := fun z ↦
    ((A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod * R.eval z) / Q.eval z
  have hq_diff : DifferentiableOn ℂ q (closedBall (0 : ℂ) 1) := by
    have hprod :
        DifferentiableOn ℂ (fun z ↦ (A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod)
          (closedBall (0 : ℂ) 1) := by
      clear hPR hR_ne
      induction A using Multiset.induction_on with
      | empty => simp [differentiableOn_const]
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact ((differentiableOn_const 1).sub
          ((differentiableOn_const _).mul differentiableOn_id)).mul ih
    exact (hprod.mul R.differentiableOn).div Q.differentiableOn hQ_ne
  have hq_ne : ∀ z ∈ closedBall (0 : ℂ) 1, q z ≠ 0 := fun z hz ↦ by
    refine div_ne_zero (mul_ne_zero (Multiset.prod_ne_zero fun h0 ↦ ?_) (hR_ne z hz)) (hQ_ne z hz)
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
    exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz ha0
  have hq_rel : ∀ z ∈ closedBall (0 : ℂ) 1,
      P.eval z / Q.eval z = blaschkeProduct 1 A z * q z := fun z hz ↦ by
    have hden_prod : (A.map fun a ↦ (1 - starRingEnd ℂ a * z)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
      exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz ha0
    have hbp : blaschkeProduct 1 A z =
        (A.map fun a ↦ z - a).prod / (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod := by
      rw [blaschkeProduct_def, Circle.coe_one, one_mul]
      clear hPR hR_ne hden_prod
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        exact div_mul_div_comm _ _ _ _
    have hPeval : P.eval z = (A.map fun a ↦ z - a).prod * R.eval z := by
      rw [hPR, Polynomial.eval_mul]
      congr 1
      clear hPR hR_ne hden_prod hbp
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, ih]
    dsimp only [q]
    rw [hbp, hPeval]
    set X := (A.map fun a ↦ z - a).prod
    set Y := (A.map fun a ↦ 1 - starRingEnd ℂ a * z).prod
    have hY : Y ≠ 0 := hden_prod
    field_simp [hY, hQ_ne z hz]
  have hq_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz ↦ by
    have h1 := hnorm_one z hz
    rw [hq_rel z (sphere_subset_closedBall hz), norm_mul,
      norm_blaschkeProduct_eq_one 1 hA hz, one_mul] at h1
    exact h1
  have hq_diffCl : DiffContOnCl ℂ q (ball (0 : ℂ) 1) :=
    ⟨hq_diff.mono ball_subset_closedBall, by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hq_diff.continuousOn⟩
  have hq_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖q z‖ ≤ 1 := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hq_diffCl
      (fun w hw ↦ by rw [frontier_ball (0 : ℂ) one_ne_zero] at hw; exact (hq_sph w hw).le)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hq_ge : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖q z‖ := fun z hz ↦ by
    have hinv_diff : DifferentiableOn ℂ (fun w ↦ (q w)⁻¹) (closedBall (0 : ℂ) 1) :=
      hq_diff.inv hq_ne
    have hinv_diffCl : DiffContOnCl ℂ (fun w ↦ (q w)⁻¹) (ball (0 : ℂ) 1) :=
      ⟨hinv_diff.mono ball_subset_closedBall, by
        rw [closure_ball (0 : ℂ) one_ne_zero]; exact hinv_diff.continuousOn⟩
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv_diffCl (C := 1)
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [norm_inv, hq_sph w hw, inv_one])
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [norm_inv] at hle
    exact (inv_le_one_iff₀.mp hle).resolve_left (not_le.mpr (norm_pos_iff.mpr (hq_ne z hz)))
  have hq0_norm : ‖q 0‖ = 1 :=
    le_antisymm (hq_le 0 (mem_closedBall_self zero_le_one))
      (hq_ge 0 (mem_closedBall_self zero_le_one))
  have hq_const_ball : EqOn q (fun _ ↦ q 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball (hq_diff.mono ball_subset_closedBall) (mem_ball_self zero_lt_one)
      fun z hz ↦ show ‖q z‖ ≤ ‖q 0‖ by rw [hq0_norm]; exact hq_le z (ball_subset_closedBall hz)
  have hq_const : EqOn q (fun _ ↦ q 0) (closedBall (0 : ℂ) 1) :=
    hq_const_ball.of_subset_closure hq_diff.continuousOn continuousOn_const
      ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
  let u : Circle := ⟨q 0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩
  refine ⟨u, A, hA, fun z hz ↦ ?_⟩
  rw [hq_rel z hz, hq_const hz, blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul,
    mul_comm]

end RationalToBlaschke

/-! ### Section 3: Root-of-Unity Averaging Approximation of Bounded Polynomials -/

section RootOfUnityAveraging

private lemma rootOfUnity_filter_sum {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ n) ^ k = if N ∣ n then 1 else 0 := by
  intro ω
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωN : ω ^ N = 1 := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hN_ne, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul, hωN, one_pow]; simp [hN_ne]
  · have hωn_ne : ω ^ n ≠ 1 := fun h1 ↦ by
      rw [← exp_natCast_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have heq_c : (n : ℂ) = (m : ℂ) * (N : ℂ) := mul_right_cancel₀ h2pi <| by
        calc (n : ℂ) * (2 * Real.pi * Complex.I)
            = ((n : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) * (N : ℂ) := by field_simp [hN_ne]
          _ = (m * (2 * Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
          _ = (m : ℂ) * (N : ℂ) * (2 * Real.pi * Complex.I) := by ring
      have heq_z : (n : ℤ) = m * (N : ℤ) := by exact_mod_cast heq_c
      exact hdvd (Int.ofNat_dvd.mp ⟨m, by linarith⟩)
    have hgeom := geom_sum_mul (ω ^ n) N
    rw [← pow_mul, mul_comm n N, pow_mul, hωN, one_pow, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωn_ne), mul_zero]

private lemma exists_average_blaschkeProductDA_poly_sub_lt (P : Polynomial ℂ)
    (hP : ‖polynomialToDiskAlgebra P‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (_ : 2 ≤ N) (u : Fin N → Circle) (A : Fin N → Multiset ℂ)
      (hA : ∀ k, IsUnitDiscBlaschkeZeros (A k)), (∀ k, A k ≠ 0) ∧
        ‖((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)) -
          polynomialToDiskAlgebra P‖ < δ := by
  classical
  set M : ℝ := ‖polynomialToDiskAlgebra P‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hM1 : M < 1 := hP
  have hPM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P.eval z‖ ≤ M := fun z hz ↦ by
    simpa only [coe_polynomialToDiskAlgebra_apply] using
      norm_diskAlgebra_apply_le (polynomialToDiskAlgebra P) ⟨z, hz⟩
  let d : ℕ := P.natDegree
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)
  have hQ_sph : ∀ z ∈ sphere (0 : ℂ) 1, Q.eval z = z ^ d * starRingEnd ℂ (P.eval z) :=
    fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
      have hconj_z : starRingEnd ℂ z = z⁻¹ :=
        eq_inv_of_mul_eq_one_right (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one])
      dsimp only [Q]
      change Polynomial.evalRingHom z (∑ j ∈ Finset.range (d + 1),
        Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)) = _
      rw [map_sum, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      change (Polynomial.C (starRingEnd ℂ (P.coeff j)) * Polynomial.X ^ (d - j)).eval z = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, hconj_z, inv_pow]
      have hpow : z ^ d * (z ^ j)⁻¹ = z ^ (d - j) := by
        rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero j hz_ne), ← pow_add,
          Nat.sub_add_cancel hjd]
      rw [← hpow]; ring
  have hQ_bound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Q.eval z‖ ≤ M := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨Q.differentiableOn, Q.differentiableOn.continuousOn⟩
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
        rw [hQ_sph w hw, norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hw, one_pow, one_mul,
          RCLike.norm_conj]
        exact hPM w (sphere_subset_closedBall hw))
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  have hfactor_ζ : ∀ ζ : Circle,
      ∃ (u : Circle) (A : Multiset ℂ) (hA : IsUnitDiscBlaschkeZeros A),
        A ≠ 0 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
          (P + Polynomial.C (ζ : ℂ) * Polynomial.X ^ (d + 1)).eval z /
            (1 + Polynomial.C (ζ : ℂ) * Polynomial.X * Q).eval z =
            blaschkeProduct u A z := by
    intro ζ
    let Npoly : Polynomial ℂ := P + Polynomial.C (ζ : ℂ) * Polynomial.X ^ (d + 1)
    let Dpoly : Polynomial ℂ := 1 + Polynomial.C (ζ : ℂ) * Polynomial.X * Q
    have hD_low : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - M ≤ ‖Dpoly.eval z‖ := fun z hz ↦ by
      dsimp only [Dpoly]
      rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have hle : ‖(ζ : ℂ) * z * Q.eval z‖ ≤ M := by
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans
          (hQ_bound z hz)
      have htri := norm_sub_norm_le (1 : ℂ) (-((ζ : ℂ) * z * Q.eval z))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hD_ne : ∀ z ∈ closedBall (0 : ℂ) 1, Dpoly.eval z ≠ 0 := fun z hz h0 ↦ by
      have := hD_low z hz; rw [h0, norm_zero] at this; linarith
    have hND_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖Npoly.eval z / Dpoly.eval z‖ = 1 := fun z hz ↦ by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
      have hconj_z : starRingEnd ℂ z = z⁻¹ :=
        eq_inv_of_mul_eq_one_right (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one])
      have hconj_ζ : starRingEnd ℂ (ζ : ℂ) = (ζ : ℂ)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
            Complex.ofReal_one])
      have hDeq : Dpoly.eval z = (ζ : ℂ) * z ^ (d + 1) * starRingEnd ℂ (Npoly.eval z) := by
        dsimp only [Dpoly, Npoly]
        rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hQ_sph z hz, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_add, map_mul, map_pow, hconj_z, hconj_ζ, inv_pow, pow_succ]
        have hzd : z ^ d ≠ 0 := pow_ne_zero d hz_ne
        have hζ : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
        field_simp [hzd, hζ, hz_ne]
        ring
      rw [hDeq, norm_div, norm_mul, norm_mul, Circle.norm_coe, norm_pow, hz1, one_pow, one_mul,
        one_mul, RCLike.norm_conj]
      refine div_self (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
      exact hD_ne z (sphere_subset_closedBall hz) (by rw [hDeq, h0, map_zero, mul_zero])
    obtain ⟨u, A, hA, hB_eq⟩ := exists_blaschkeProduct_eq_of_poly_div_norm_one hD_ne hND_sph
    have hAne : A ≠ 0 := by
      intro h0
      have hev0 := hB_eq 0 (mem_closedBall_self zero_le_one)
      rw [h0, blaschkeProduct_zero] at hev0
      have hND0 : Npoly.eval 0 / Dpoly.eval 0 = P.eval 0 := by
        simp [Npoly, Dpoly]
      rw [hND0] at hev0
      have hnorm1 : ‖P.eval 0‖ = 1 := by rw [hev0, Circle.norm_coe]
      linarith [hPM 0 (mem_closedBall_self zero_le_one)]
    exact ⟨u, A, hA, hAne, hB_eq⟩
  have hMpow : Tendsto (fun m : ℕ ↦ M ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hM0 hM1
  have h1M_pos : 0 < 1 - M := sub_pos.mpr hM1
  obtain ⟨m, hm⟩ := (hMpow.eventually (gt_mem_nhds
    (show (0 : ℝ) < (1 - M) * δ / 4 by positivity))).exists
  let N : ℕ := m + 2
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_exp, show (2 * Real.pi * Complex.I / (N : ℂ)).re = 0 by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; simp, Real.exp_zero]
  let ζ : Fin N → Circle := fun k ↦
    ⟨ω ^ (k : ℕ), mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, hω_norm, one_pow])⟩
  choose u A hA hAne hB_eq using fun k : Fin N ↦ hfactor_ζ (ζ k)
  refine ⟨N, hN2, u, A, hA, hAne, ?_⟩
  have hle_half : ‖((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)) -
      polynomialToDiskAlgebra P‖ ≤ δ / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
    have hz_cl : z.val ∈ closedBall (0 : ℂ) 1 := z.property
    have hz_le1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_cl
    let w : ℂ := z.val * Q.eval z.val
    have hw_leM : ‖w‖ ≤ M := by
      dsimp only [w]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz_le1).trans (hQ_bound z.val hz_cl)
    have hw_lt1 : ‖w‖ < 1 := hw_leM.trans_lt hM1
    have hstep_k : ∀ k : Fin N,
        (blaschkeProductDA (u k) (hA k)).val z - (polynomialToDiskAlgebra P).val z =
          (z.val ^ (d + 1) - P.eval z.val * w) * ((ζ k : ℂ) / (1 + (ζ k : ℂ) * w)) := fun k ↦ by
      rw [coe_blaschkeProductDA_apply, coe_polynomialToDiskAlgebra_apply, ← hB_eq k z.val hz_cl]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hden_ne : 1 + (ζ k : ℂ) * z.val * Q.eval z.val ≠ 0 := fun h0 ↦ by
        rw [mul_assoc] at h0
        have htri := norm_sub_norm_le (1 : ℂ) (-((ζ k : ℂ) * (z.val * Q.eval z.val)))
        rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg, norm_mul, Circle.norm_coe,
          one_mul] at htri
        linarith
      dsimp only [w]
      rw [← mul_assoc (ζ k : ℂ) z.val (Q.eval z.val)]
      field_simp [hden_ne]
      ring
    have hcoe_avg : (((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)) -
        polynomialToDiskAlgebra P).val z =
        (z.val ^ (d + 1) - P.eval z.val * w) *
          ((N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w)) := by
      have hsum_eval : (∑ k : Fin N, blaschkeProductDA (u k) (hA k)).val z =
          ∑ k : Fin N, (blaschkeProductDA (u k) (hA k)).val z := by
        have haux : ∀ s : Finset (Fin N),
            (∑ k ∈ s, blaschkeProductDA (u k) (hA k)).val z =
              ∑ k ∈ s, (blaschkeProductDA (u k) (hA k)).val z := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (blaschkeProductDA (u a) (hA a)).val z +
              (∑ k ∈ s, blaschkeProductDA (u k) (hA k)).val z = _
            rw [ih]
        exact haux Finset.univ
      change ((N : ℝ)⁻¹ : ℝ) • (∑ k : Fin N, blaschkeProductDA (u k) (hA k)).val z -
          (polynomialToDiskAlgebra P).val z = _
      rw [hsum_eval, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [N]; omega)
      have hsplit : (N : ℂ)⁻¹ * (∑ k : Fin N, (blaschkeProductDA (u k) (hA k)).val z) -
          (polynomialToDiskAlgebra P).val z =
          (N : ℂ)⁻¹ * ∑ k : Fin N,
            ((blaschkeProductDA (u k) (hA k)).val z - (polynomialToDiskAlgebra P).val z) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne]
      rw [hsplit]
      simp_rw [hstep_k, ← Finset.mul_sum]
      ring
    have hhasSum_avg :
        HasSum (fun j : ℕ ↦ (-w) ^ j *
            ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (j + 1)) ^ k))
          ((N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w)) := by
      have hterm : ∀ k : ℕ,
          HasSum (fun j : ℕ ↦ (ω ^ k) ^ (j + 1) * (-w) ^ j)
            (ω ^ k / (1 + ω ^ k * w)) := fun k ↦ by
        have hlt : ‖-(ω ^ k * w)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_pow, hω_norm, one_pow, one_mul]; exact hw_lt1
        have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left (ω ^ k)
        have hdiv_eq : ω ^ k * (1 - -(ω ^ k * w))⁻¹ = ω ^ k / (1 + ω ^ k * w) := by
          rw [sub_neg_eq_add, div_eq_mul_inv]
        rw [hdiv_eq] at hgeom
        refine hgeom.congr_fun fun j ↦ ?_
        rw [show -(ω ^ k * w) = ω ^ k * (-w) by ring, mul_pow, pow_succ]
        ring
      have hfin_sum := (hasSum_sum fun k (_ : k ∈ Finset.range N) ↦ hterm k).mul_left (N : ℂ)⁻¹
      have hfin_rhs : (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, ω ^ k / (1 + ω ^ k * w) =
          (N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w) := by
        congr 1; exact (Fin.sum_univ_eq_sum_range _ N).symm
      rw [hfin_rhs] at hfin_sum
      refine hfin_sum.congr_fun fun j ↦ ?_
      rw [Finset.mul_sum]; symm; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm k (j + 1)]
      ring
    have hshift : HasSum (fun n : ℕ ↦
        (-w) ^ (n + (m + 1)) *
          ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k))
        ((N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w)) := by
      have hhead : ∑ j ∈ Finset.range (m + 1),
          (-w) ^ j * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (j + 1)) ^ k) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < m + 1 := Finset.mem_range.mp hj
        have hndvd : ¬ (N ∣ j + 1) :=
          Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)
        have hfilt : (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (j + 1)) ^ k = 0 := by
          have h0 := rootOfUnity_filter_sum hN1 (j + 1)
          change (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (j + 1)) ^ k =
            if N ∣ j + 1 then 1 else 0 at h0
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd] at h0
        rw [hfilt, mul_zero]
      have hs := (hasSum_nat_add_iff' (m + 1)).mpr hhasSum_avg
      rwa [hhead, sub_zero] at hs
    have htail_le : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w)‖ ≤
        M ^ (m + 1) / (1 - M) := by
      have hterm_bd : ∀ n : ℕ,
          ‖(-w) ^ (n + (m + 1)) *
            ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k)‖ ≤
            M ^ (m + 1) * M ^ n := fun n ↦ by
        have havg_le1 : ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k‖ ≤ 1 := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k‖
              ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖(ω ^ (n + (m + 1) + 1)) ^ k‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = (N : ℝ)⁻¹ * N := by simp [norm_pow, hω_norm]
            _ = 1 := inv_mul_cancel₀ hN_pos.ne'
        rw [norm_mul, norm_pow, norm_neg]
        calc ‖w‖ ^ (n + (m + 1)) *
              ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k‖
            ≤ ‖w‖ ^ (n + (m + 1)) * 1 := mul_le_mul_of_nonneg_left havg_le1 (by positivity)
          _ = ‖w‖ ^ (n + (m + 1)) := mul_one _
          _ ≤ M ^ (n + (m + 1)) := pow_le_pow_left₀ (norm_nonneg _) hw_leM _
          _ = M ^ (m + 1) * M ^ n := by rw [add_comm, pow_add]
      have hgeom_m : HasSum (fun n : ℕ ↦ M ^ (m + 1) * M ^ n) (M ^ (m + 1) / (1 - M)) := by
        rw [div_eq_mul_inv]
        exact (hasSum_geometric_of_lt_one hM0 hM1).mul_left (M ^ (m + 1))
      have hnorm_sum : Summable fun n : ℕ ↦
          ‖(-w) ^ (n + (m + 1)) *
            ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (ω ^ (n + (m + 1) + 1)) ^ k)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom_m.summable
      rw [← hshift.tsum_eq]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum hterm_bd hgeom_m.summable |>.trans_eq hgeom_m.tsum_eq)
    have hfront_le : ‖z.val ^ (d + 1) - P.eval z.val * w‖ ≤ 2 := by
      calc ‖z.val ^ (d + 1) - P.eval z.val * w‖
          ≤ ‖z.val ^ (d + 1)‖ + ‖P.eval z.val * w‖ := norm_sub_le _ _
        _ = ‖z.val‖ ^ (d + 1) + ‖P.eval z.val‖ * ‖w‖ := by rw [norm_pow, norm_mul]
        _ ≤ 1 ^ (d + 1) + 1 * 1 := by
          gcongr
          exact (hPM z.val hz_cl).trans hM1.le
        _ = 2 := by norm_num
    change ‖((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k) -
      polynomialToDiskAlgebra P).val z‖ ≤ δ / 2
    rw [hcoe_avg, norm_mul]
    calc ‖z.val ^ (d + 1) - P.eval z.val * w‖ *
          ‖(N : ℂ)⁻¹ * ∑ k : Fin N, (ζ k : ℂ) / (1 + (ζ k : ℂ) * w)‖
        ≤ 2 * (M ^ (m + 1) / (1 - M)) := mul_le_mul hfront_le htail_le (norm_nonneg _) zero_le_two
      _ ≤ 2 * (M ^ m / (1 - M)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1M_pos.le) zero_le_two
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hM0 m) hM1.le
      _ ≤ δ / 2 := by
        have hm' : M ^ m < (1 - M) * δ / 4 := hm
        rw [mul_div_assoc', div_le_div_iff₀ h1M_pos zero_lt_two]
        linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hm']
  exact hle_half.trans_lt (half_lt_self hδ)

end RootOfUnityAveraging

/-! ### Section 4: Eliminating Unimodular Constant Prefactors -/

section UnimodularElimination

/-- Every unimodular constant `algebraMap ℂ DiskAlgebra (u : ℂ)` (`u : Circle`) can be
approximated arbitrarily closely in `Complex.DiskAlgebra` norm by a finite equal-weight average of
single Blaschke factors `Complex.blaschkeFactorDA`. -/
theorem exists_average_blaschkeFactorDA_sub_algebraMap_lt (u : Circle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → ℂ) (ha : ∀ j, ‖a j‖ < 1),
      ‖((K : ℝ)⁻¹ • ∑ j : Fin K, blaschkeFactorDA (ha j)) -
        algebraMap ℂ DiskAlgebra (u : ℂ)‖ < δ := by
  classical
  let K : ℕ := Nat.ceil (6 / δ) + 2
  have hK2 : 2 ≤ K := by omega
  have hK_pos : 0 < K := by omega
  have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have htwo_div_K : 2 / (K : ℝ) < δ / 3 := by
    have hceil : 6 / δ < (K : ℝ) := by
      have h1 : 6 / δ ≤ (Nat.ceil (6 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (6 / δ) : ℝ) < (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (6 / δ) < K)
      exact h1.trans_lt h2
    have h6 : 6 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hceil
    rw [div_lt_div_iff₀ hK_rpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let η₀ : ℝ := min (1 / (2 * (K : ℝ))) (δ / (7 * (K : ℝ)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  let c : Fin K → ℂ := fun j ↦
    -(u : ℂ) * Complex.exp (((j : ℝ) * η₀ : ℝ) * Complex.I)
  have hc_norm : ∀ j : Fin K, ‖c j‖ = 1 := fun j ↦ by
    dsimp only [c]
    rw [norm_mul, norm_neg, Circle.norm_coe, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hc_close : ∀ j : Fin K, ‖-(c j) - (u : ℂ)‖ < δ / 3 := fun j ↦ by
    have heq : -(c j) - (u : ℂ) =
        (u : ℂ) * (Complex.exp (((j : ℝ) * η₀ : ℝ) * Complex.I) - 1) := by
      dsimp only [c]; ring
    rw [heq, norm_mul, Circle.norm_coe, one_mul]
    have harg_le : ‖(((j : ℝ) * η₀ : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hη₀_pos.le),
        Complex.norm_I, mul_one]
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt.le
      calc (j : ℝ) * η₀ ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) :=
            mul_le_mul hjK (min_le_left _ _) hη₀_pos.le hK_rpos.le
        _ = 1 / 2 := by field_simp [hK_rpos.ne']
        _ ≤ 1 := by norm_num
    have hexp := Complex.norm_exp_sub_one_le harg_le
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hη₀_pos.le),
      Complex.norm_I, mul_one] at hexp
    have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.isLt.le
    calc ‖Complex.exp (((j : ℝ) * η₀ : ℝ) * Complex.I) - 1‖
        ≤ 2 * ((j : ℝ) * η₀) := hexp
      _ ≤ 2 * ((K : ℝ) * (δ / (7 * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hjK (min_le_right _ _) hη₀_pos.le hK_rpos.le) zero_le_two
      _ = (2 / 7) * δ := by field_simp [hK_rpos.ne']
      _ < δ / 3 := by linarith
  have hc_inj : Function.Injective c := by
    intro i j hij
    dsimp only [c] at hij
    have hu_ne : -(u : ℂ) ≠ 0 := neg_ne_zero.mpr (Circle.coe_ne_zero u)
    have hexp_eq := mul_left_cancel₀ hu_ne hij
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.mul_re] at him
    have hsub_lt : |((i : ℝ) - (j : ℝ)) * η₀| < 2 * Real.pi := by
      have hiK : (i : ℝ) < K := by exact_mod_cast i.isLt
      have hjK : (j : ℝ) < K := by exact_mod_cast j.isLt
      have habs : |(i : ℝ) - (j : ℝ)| < K := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
      rw [abs_mul, abs_of_pos hη₀_pos]
      calc |(i : ℝ) - (j : ℝ)| * η₀
          ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) :=
            mul_le_mul habs.le (min_le_left _ _) hη₀_pos.le hK_rpos.le
        _ = 1 / 2 := by field_simp [hK_rpos.ne']
        _ < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hm_abs : |(m : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      have heq_sub : ((i : ℝ) - (j : ℝ)) * η₀ = (m : ℝ) * (2 * Real.pi) := by linarith
      simpa [heq_sub, abs_mul, abs_of_pos Real.two_pi_pos] using hsub_lt
    have hm_lt1 : |(m : ℝ)| < 1 :=
      (lt_div_iff₀ Real.two_pi_pos).mpr hm_abs |>.trans_eq (div_self Real.two_pi_pos.ne')
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm_lt1)
    subst hm0
    have hij_real : (i : ℝ) * η₀ = (j : ℝ) * η₀ := by simpa using him
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hη₀_pos.ne' hij_real)
  let offDiag : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hoff_ne : offDiag.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let dmin : ℝ := offDiag.inf' hoff_ne fun p ↦ ‖c p.1 - c p.2‖
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hc_inj.ne (Finset.mem_filter.mp hp).2))
  have hdmin_le : ∀ i j : Fin K, i ≠ j → dmin ≤ ‖c i - c j‖ := fun i j hij ↦
    Finset.inf'_le (fun p : Fin K × Fin K ↦ ‖c p.1 - c p.2‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  let r : ℝ := 1 - min (1 / 2) (min (dmin / 4) (δ * dmin / 25))
  have hr_sub : 1 - r = min (1 / 2) (min (dmin / 4) (δ * dmin / 25)) := sub_sub_cancel _ _
  have hr_sub_pos : 0 < 1 - r := by
    rw [hr_sub]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hr_pos : 0 < r := by
    have h1r : 1 - r ≤ 1 / 2 := hr_sub ▸ min_le_left _ _
    linarith
  have hr_lt1 : r < 1 := sub_pos.mp hr_sub_pos
  have hr_dmin : 1 - r ≤ dmin / 4 := hr_sub ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr_delta : 1 - r ≤ δ * dmin / 25 := hr_sub ▸ (min_le_right _ _).trans (min_le_right _ _)
  let a : Fin K → ℂ := fun j ↦ (r : ℂ) * c j
  have ha : ∀ j : Fin K, ‖a j‖ < 1 := fun j ↦ by
    dsimp only [a]
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, hc_norm j, mul_one]
    exact hr_lt1
  refine ⟨K, hK_pos, a, ha, ?_⟩
  have hgood_bound : ∀ (j : Fin K) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 →
      dmin / 2 ≤ ‖c j - z‖ → ‖blaschkeFactor (a j) z - (u : ℂ)‖ < 2 * δ / 3 := by
    intro j z hz hsep
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hc_conj : c j * starRingEnd ℂ (c j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm j, one_pow, Complex.ofReal_one]
    have hcc_conj : starRingEnd ℂ (c j) * c j = 1 := by rw [mul_comm]; exact hc_conj
    have hden_ne : 1 - starRingEnd ℂ (a j) * z ≠ 0 := by
      have ha' := ha j
      exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 ha'
    have hdiff_id : blaschkeFactor (a j) z - (-c j) =
        (((1 - r : ℝ) : ℂ) * (c j + z)) / (1 - starRingEnd ℂ (a j) * z) := by
      rw [blaschkeFactor_def, sub_neg_eq_add, div_add' _ _ _ hden_ne]
      congr 1
      dsimp only [a]
      rw [map_mul, Complex.conj_ofReal]
      calc z - (r : ℂ) * c j + c j * (1 - (r : ℂ) * starRingEnd ℂ (c j) * z)
          = z - (r : ℂ) * c j + c j - (r : ℂ) * (c j * starRingEnd ℂ (c j)) * z := by ring
        _ = z - (r : ℂ) * c j + c j - (r : ℂ) * 1 * z := by rw [hc_conj]
        _ = ((1 - r : ℝ) : ℂ) * (c j + z) := by push_cast; ring
    have hden_eq : ‖1 - starRingEnd ℂ (a j) * z‖ = ‖c j - (r : ℂ) * z‖ := by
      have hid : 1 - starRingEnd ℂ (a j) * z = starRingEnd ℂ (c j) * (c j - (r : ℂ) * z) := by
        dsimp only [a]
        rw [map_mul, Complex.conj_ofReal]
        calc 1 - (r : ℂ) * starRingEnd ℂ (c j) * z
            = starRingEnd ℂ (c j) * c j - (r : ℂ) * starRingEnd ℂ (c j) * z := by rw [hcc_conj]
          _ = starRingEnd ℂ (c j) * (c j - (r : ℂ) * z) := by ring
      rw [hid, norm_mul, RCLike.norm_conj, hc_norm j, one_mul]
    have hden_low : dmin / 4 ≤ ‖1 - starRingEnd ℂ (a j) * z‖ := by
      rw [hden_eq]
      have hsub_eq : c j - (r : ℂ) * z = (c j - z) + (((1 - r : ℝ) : ℂ) * z) := by
        push_cast; ring
      have htri := norm_sub_norm_le (c j - z) (-(((1 - r : ℝ) : ℂ) * z))
      rw [sub_neg_eq_add, ← hsub_eq, norm_neg, norm_mul,
        Complex.norm_of_nonneg hr_sub_pos.le] at htri
      have hrz_le : (1 - r) * ‖z‖ ≤ 1 - r :=
        mul_le_of_le_one_right hr_sub_pos.le hz1
      linarith
    have hnum_le : ‖(((1 - r : ℝ) : ℂ) * (c j + z))‖ ≤ 2 * (1 - r) := by
      rw [norm_mul, Complex.norm_of_nonneg hr_sub_pos.le]
      have hcz : ‖c j + z‖ ≤ 2 :=
        (norm_add_le (c j) z).trans (by rw [hc_norm j]; linarith)
      linarith [mul_le_mul_of_nonneg_left hcz hr_sub_pos.le]
    have h1 : ‖blaschkeFactor (a j) z - (-c j)‖ < δ / 3 := by
      rw [hdiff_id, norm_div]
      calc ‖((1 - r : ℝ) : ℂ) * (c j + z)‖ / ‖1 - starRingEnd ℂ (a j) * z‖
          ≤ (2 * (1 - r)) / (dmin / 4) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_low
        _ = 8 * (1 - r) / dmin := by ring
        _ ≤ 8 * (δ * dmin / 25) / dmin := by
            gcongr
        _ = (8 / 25) * δ := by field_simp [hdmin_pos.ne']
        _ < δ / 3 := by linarith
    have htri := norm_add_le (blaschkeFactor (a j) z - (-c j)) (-c j - (u : ℂ))
    rw [sub_add_sub_cancel] at htri
    linarith [hc_close j]
  have hle_sum : ‖((K : ℝ)⁻¹ • ∑ j : Fin K, blaschkeFactorDA (ha j)) -
      algebraMap ℂ DiskAlgebra (u : ℂ)‖ ≤ 2 / (K : ℝ) + 2 * δ / 3 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
    have hsum_eval : (∑ j : Fin K, blaschkeFactorDA (ha j)).val z =
        ∑ j : Fin K, blaschkeFactor (a j) z.val := by
      have haux : ∀ s : Finset (Fin K),
          (∑ j ∈ s, blaschkeFactorDA (ha j)).val z = ∑ j ∈ s, blaschkeFactor (a j) z.val :=
              fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          change (blaschkeFactorDA (ha i)).val z + (∑ j ∈ s, blaschkeFactorDA (ha j)).val z = _
          rw [coe_blaschkeFactorDA_apply, ih]
      exact haux Finset.univ
    have hcoe : (((K : ℝ)⁻¹ • ∑ j : Fin K, blaschkeFactorDA (ha j)) -
        algebraMap ℂ DiskAlgebra (u : ℂ)).val z =
        (K : ℂ)⁻¹ * ∑ j : Fin K, (blaschkeFactor (a j) z.val - (u : ℂ)) := by
      change (K : ℝ)⁻¹ • (∑ j : Fin K, blaschkeFactorDA (ha j)).val z - (u : ℂ) = _
      have hK_cne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      rw [hsum_eval, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hK_cne]
    have hnorm_sum : ∑ j : Fin K, ‖blaschkeFactor (a j) z.val - (u : ℂ)‖ ≤
        2 + (K : ℝ) * (2 * δ / 3) := by
      by_cases hex : ∃ j₀ : Fin K, ‖c j₀ - z.val‖ < dmin / 2
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hj₀_bd : ‖blaschkeFactor (a j₀) z.val - (u : ℂ)‖ ≤ 2 := by
          have hbf : ‖blaschkeFactor (a j₀) z.val‖ ≤ 1 := by
            simpa only [coe_blaschkeFactorDA_apply] using
              (norm_diskAlgebra_apply_le (blaschkeFactorDA (ha j₀)) z).trans_eq
                (norm_blaschkeFactorDA (ha j₀))
          calc ‖blaschkeFactor (a j₀) z.val - (u : ℂ)‖
              ≤ ‖blaschkeFactor (a j₀) z.val‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add hbf (Circle.norm_coe u).le
            _ = 2 := by norm_num
        have hrest_bd : ∀ j ∈ Finset.univ.erase j₀,
            ‖blaschkeFactor (a j) z.val - (u : ℂ)‖ ≤ 2 * δ / 3 := fun j hj ↦ by
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have htri : dmin ≤ ‖c j - z.val‖ + ‖c j₀ - z.val‖ :=
            (hdmin_le j j₀ hne).trans <| by
              simpa [sub_sub_sub_cancel_right] using norm_sub_le (c j - z.val) (c j₀ - z.val)
          exact (hgood_bound j z.val z.property (by linarith)).le
        have hsum_rest := Finset.sum_le_sum hrest_bd
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum_rest
        have hcard_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        have hmul_le : ((K - 1 : ℕ) : ℝ) * (2 * δ / 3) ≤ (K : ℝ) * (2 * δ / 3) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
        linarith
      · push Not at hex
        have hall : ∑ j : Fin K, ‖blaschkeFactor (a j) z.val - (u : ℂ)‖ ≤
            ∑ _j : Fin K, (2 * δ / 3) :=
          Finset.sum_le_sum fun j _ ↦ (hgood_bound j z.val z.property (hex j)).le
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
        linarith
    change ‖((K : ℝ)⁻¹ • ∑ j : Fin K, blaschkeFactorDA (ha j) -
      algebraMap ℂ DiskAlgebra (u : ℂ)).val z‖ ≤ 2 / (K : ℝ) + 2 * δ / 3
    rw [hcoe, norm_mul, norm_inv, Complex.norm_natCast]
    calc (K : ℝ)⁻¹ * ‖∑ j : Fin K, (blaschkeFactor (a j) z.val - (u : ℂ))‖
        ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, ‖blaschkeFactor (a j) z.val - (u : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (K : ℝ)⁻¹ * (2 + (K : ℝ) * (2 * δ / 3)) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = 2 / (K : ℝ) + 2 * δ / 3 := by field_simp [hK_rpos.ne']
  linarith

end UnimodularElimination

/-! ### Section 5: Fisher's Closed Convex Hull Theorem -/

section ClosedConvexHull

/-- Every element `f` in the closed unit ball of `Complex.DiskAlgebra` can be approximated
arbitrarily closely in supremum norm by a convex combination of nonconstant monic finite Blaschke
products in `Complex.finiteBlaschkeDiskAlgebraSet`. -/
theorem exists_convexCombination_finiteBlaschke_norm_sub_lt {f : DiskAlgebra} (hf : ‖f‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (B : Fin n → DiskAlgebra),
      (∀ i, B i ∈ finiteBlaschkeDiskAlgebraSet) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ‖f - ∑ i, w i • B i‖ < ε := by
  let η : ℝ := min (1 / 2) (ε / 6)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let t : ℝ := 1 - η
  have ht_pos : 0 < t := by have h : η ≤ 1 / 2 := min_le_left _ _; linarith
  have ht_lt1 : t < 1 := sub_lt_self 1 hη_pos
  let ft : DiskAlgebra := t • f
  have hft_norm : ‖ft‖ ≤ 1 - η := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_of_le_one_right ht_pos.le hf
  have hft_diff : ‖ft - f‖ ≤ ε / 6 := by
    have heq : ft - f = (-η) • f := by
      simp only [ft, t, sub_smul, one_smul, neg_smul]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
    exact (mul_le_of_le_one_right hη_pos.le hf).trans (min_le_right _ _)
  let δ₀ : ℝ := min (η / 2) (ε / 6)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨P, hP⟩ := Metric.denseRange_iff.mp denseRange_polynomialToDiskAlgebra ft δ₀ hδ₀_pos
  rw [dist_eq_norm, norm_sub_rev] at hP
  have hP_norm : ‖polynomialToDiskAlgebra P‖ < 1 := by
    calc ‖polynomialToDiskAlgebra P‖
        ≤ ‖polynomialToDiskAlgebra P - ft‖ + ‖ft‖ := norm_le_norm_sub_add _ _
      _ < δ₀ + (1 - η) := add_lt_add_of_lt_of_le hP hft_norm
      _ ≤ η / 2 + (1 - η) := by linarith [min_le_left (η / 2) (ε / 6)]
      _ < 1 := by linarith
  have hPf_diff : ‖polynomialToDiskAlgebra P - f‖ < ε / 3 := by
    calc ‖polynomialToDiskAlgebra P - f‖
        ≤ ‖polynomialToDiskAlgebra P - ft‖ + ‖ft - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ₀ + ε / 6 := add_lt_add_of_lt_of_le hP hft_diff
      _ ≤ ε / 6 + ε / 6 := by linarith [min_le_right (η / 2) (ε / 6)]
      _ = ε / 3 := by ring
  obtain ⟨N, hN2, u, A, hA, _, hpoly_approx⟩ :=
    exists_average_blaschkeProductDA_poly_sub_lt P hP_norm (by positivity : 0 < ε / 3)
  have hN_pos : 0 < N := by omega
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  choose K hK_pos a ha hU_approx using fun k : Fin N ↦
    exists_average_blaschkeFactorDA_sub_algebraMap_lt (u k) (by positivity : 0 < ε / 3)
  let U : Fin N → DiskAlgebra := fun k ↦ (K k : ℝ)⁻¹ • ∑ j : Fin (K k), blaschkeFactorDA (ha k j)
  let G : Fin N → DiskAlgebra := fun k ↦ U k * blaschkeProductDA 1 (hA k)
  have hG_diff : ∀ k : Fin N, ‖G k - blaschkeProductDA (u k) (hA k)‖ < ε / 3 := fun k ↦ by
    have heq : G k - blaschkeProductDA (u k) (hA k) =
        (U k - algebraMap ℂ DiskAlgebra (u k : ℂ)) * blaschkeProductDA 1 (hA k) := by
      dsimp only [G]
      rw [blaschkeProductDA_eq_algebraMap_mul (u k) (hA k), sub_mul]
    rw [heq]
    calc ‖(U k - algebraMap ℂ DiskAlgebra (u k : ℂ)) * blaschkeProductDA 1 (hA k)‖
        ≤ ‖U k - algebraMap ℂ DiskAlgebra (u k : ℂ)‖ * ‖blaschkeProductDA 1 (hA k)‖ :=
          norm_mul_le _ _
      _ = ‖U k - algebraMap ℂ DiskAlgebra (u k : ℂ)‖ := by rw [norm_blaschkeProductDA, mul_one]
      _ < ε / 3 := hU_approx k
  have havg_diff : ‖((N : ℝ)⁻¹ • ∑ k : Fin N, G k) -
      ((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k))‖ < ε / 3 := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (G k - blaschkeProductDA (u k) (hA k))‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖G k - blaschkeProductDA (u k) (hA k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ < (N : ℝ)⁻¹ * ∑ _k : Fin N, (ε / 3) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hG_diff k
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_rpos.ne']
  let term : (k : Fin N) → Fin (K k) → DiskAlgebra := fun k j ↦
    blaschkeProductDA 1 (isUnitDiscBlaschkeZeros_cons.mpr ⟨ha k j, hA k⟩)
  have hterm_mem : ∀ k j, term k j ∈ finiteBlaschkeDiskAlgebraSet := fun k j ↦
    ⟨a k j ::ₘ A k, isUnitDiscBlaschkeZeros_cons.mpr ⟨ha k j, hA k⟩,
      Multiset.cons_ne_zero, rfl⟩
  have hG_eq : ∀ k : Fin N, G k = (K k : ℝ)⁻¹ • ∑ j : Fin (K k), term k j := fun k ↦ by
    dsimp only [G, U]
    rw [smul_mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term]
    rw [blaschkeProductDA_cons 1 (ha k j) (hA k)]
  have htotal_dist : ‖f - (N : ℝ)⁻¹ • ∑ k : Fin N, G k‖ < ε := by
    calc ‖f - (N : ℝ)⁻¹ • ∑ k : Fin N, G k‖
        ≤ ‖f - polynomialToDiskAlgebra P‖ +
          ‖polynomialToDiskAlgebra P - (N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)‖ +
          ‖(N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k) -
            (N : ℝ)⁻¹ • ∑ k : Fin N, G k‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub f (polynomialToDiskAlgebra P)
            ((N : ℝ)⁻¹ • ∑ k : Fin N, G k)
          have h2 := norm_sub_le_norm_sub_add_norm_sub (polynomialToDiskAlgebra P)
            ((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k))
            ((N : ℝ)⁻¹ • ∑ k : Fin N, G k)
          linarith
      _ = ‖polynomialToDiskAlgebra P - f‖ +
          ‖((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)) -
            polynomialToDiskAlgebra P‖ +
          ‖((N : ℝ)⁻¹ • ∑ k : Fin N, G k) -
            ((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k))‖ := by
          rw [norm_sub_rev f (polynomialToDiskAlgebra P),
            norm_sub_rev (polynomialToDiskAlgebra P)
              ((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k)),
            norm_sub_rev ((N : ℝ)⁻¹ • ∑ k : Fin N, blaschkeProductDA (u k) (hA k))
              ((N : ℝ)⁻¹ • ∑ k : Fin N, G k)]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hPf_diff hpoly_approx) havg_diff
      _ = ε := by ring
  let ι := Σ k : Fin N, Fin (K k)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard_pos : 0 < Fintype.card ι := by
    rw [Fintype.card_sigma]
    exact Finset.sum_pos (fun k _ ↦ by simpa using hK_pos k) Finset.univ_nonempty
  let w : Fin (Fintype.card ι) → ℝ := fun i ↦ ((N : ℝ) * (K (e.symm i).1 : ℝ))⁻¹
  let B : Fin (Fintype.card ι) → DiskAlgebra := fun i ↦ term (e.symm i).1 (e.symm i).2
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by dsimp only [w]; positivity
  have hw_sum : ∑ i, w i = 1 := by
    dsimp only [w]
    have hcomp := Equiv.sum_comp e.symm (fun p : ι ↦ ((N : ℝ) * (K p.1 : ℝ))⁻¹)
    rw [hcomp]
    rw [Fintype.sum_sigma]
    have hinner : ∀ k : Fin N, (∑ _j : Fin (K k), ((N : ℝ) * (K k : ℝ))⁻¹) = (N : ℝ)⁻¹ := fun k ↦ by
      have hK_rpos : (0 : ℝ) < K k := Nat.cast_pos.mpr (hK_pos k)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_rpos.ne', hK_rpos.ne']
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_rpos.ne'
  have hB_eq : ∑ i, w i • B i = (N : ℝ)⁻¹ • ∑ k : Fin N, G k := by
    dsimp only [w, B]
    have hcomp := Equiv.sum_comp e.symm (fun p : ι ↦ ((N : ℝ) * (K p.1 : ℝ))⁻¹ • term p.1 p.2)
    rw [hcomp]
    rw [Fintype.sum_sigma, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hG_eq k, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_inv]
  refine ⟨Fintype.card ι, hcard_pos, w, B, fun i ↦ hterm_mem _ _, hw_nonneg, hw_sum, ?_⟩
  rwa [hB_eq]

/-- **Fisher's Closed Convex Hull Theorem (Monic Nonconstant Form; Garnett, Ch. V, Cor. 2.4)**:
the closure of the convex hull of `Complex.finiteBlaschkeDiskAlgebraSet` equals the closed unit ball
of `Complex.DiskAlgebra`. -/
theorem closure_convexHull_finiteBlaschkeDiskAlgebraSet :
    closure (convexHull ℝ finiteBlaschkeDiskAlgebraSet) = closedBall (0 : DiskAlgebra) 1 := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal
      (convexHull_min
        (finiteBlaschkeDiskAlgebraSet_subset_unimodular.trans
          unimodularFiniteBlaschkeDiskAlgebraSet_subset_closedBall)
        (convex_closedBall 0 1))
      isClosed_closedBall
  · intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn, w, B, hB_mem, hw0, hw1, hdist⟩ :=
      exists_convexCombination_finiteBlaschke_norm_sub_lt (mem_closedBall_zero_iff.mp hf) hε
    refine ⟨∑ i : Fin n, w i • B i, ?_, by rwa [dist_eq_norm]⟩
    exact mem_convexHull_iff_exists_fintype.mpr ⟨Fin n, inferInstance, w, B, hw0, hw1, hB_mem, rfl⟩

/-- **Fisher's Closed Convex Hull Theorem (Unimodular Phase Form; Garnett, Ch. V, Cor. 2.4)**:
the closure of the convex hull of `Complex.unimodularFiniteBlaschkeDiskAlgebraSet` equals the closed
unit ball of `Complex.DiskAlgebra`. -/
theorem closure_convexHull_unimodularFiniteBlaschkeDiskAlgebraSet :
    closure (convexHull ℝ unimodularFiniteBlaschkeDiskAlgebraSet) =
      closedBall (0 : DiskAlgebra) 1 := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal
      (convexHull_min
        unimodularFiniteBlaschkeDiskAlgebraSet_subset_closedBall (convex_closedBall 0 1))
      isClosed_closedBall
  · rw [← closure_convexHull_finiteBlaschkeDiskAlgebraSet]
    exact closure_mono (convexHull_mono finiteBlaschkeDiskAlgebraSet_subset_unimodular)

/-- Characterization of the closed unit ball of `Complex.DiskAlgebra` as the closed convex hull of
nonconstant monic finite Blaschke products. -/
theorem mem_closedBall_diskAlgebra_iff_mem_closure_convexHull_finiteBlaschke (f : DiskAlgebra) :
    ‖f‖ ≤ 1 ↔ f ∈ closure (convexHull ℝ finiteBlaschkeDiskAlgebraSet) := by
  rw [closure_convexHull_finiteBlaschkeDiskAlgebraSet, mem_closedBall_zero_iff]

end ClosedConvexHull

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the coordinate generator `Complex.diskCoord` belongs to
`Complex.finiteBlaschkeDiskAlgebraSet`. -/
theorem diskCoord_mem_finiteBlaschkeDiskAlgebraSet :
    diskCoord ∈ finiteBlaschkeDiskAlgebraSet := by
  refine ⟨{0}, isUnitDiscBlaschkeZeros_singleton.mpr (by simp), by simp, ?_⟩
  apply Subtype.ext; ext z
  simp [blaschkeProduct_singleton]

/-- Sharpness witness: `(2 : ℂ) • Complex.diskCoord` has norm `2 > 1` and therefore does not lie
in `closure (convexHull ℝ Complex.finiteBlaschkeDiskAlgebraSet)`. -/
theorem two_smul_diskCoord_notMem_closure_convexHull_finiteBlaschke :
    (2 : ℂ) • diskCoord ∉ closure (convexHull ℝ finiteBlaschkeDiskAlgebraSet) := by
  rw [← mem_closedBall_diskAlgebra_iff_mem_closure_convexHull_finiteBlaschke, norm_smul,
    Complex.norm_ofNat, norm_diskCoord, mul_one]
  norm_num

end Witnesses

end Complex
