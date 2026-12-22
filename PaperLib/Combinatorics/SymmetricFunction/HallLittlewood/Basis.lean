/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import Mathlib.GroupTheory.Perm.Sign
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Specializations, Dominance Triangularity, and the Hall–Littlewood Basis

Building on `TauCeti.hallLittlewoodP` (`HallLittlewood.Defs`), this module establishes the coset
quotient formula (`hallLittlewoodP_mul_alternant_eq_sum_quotient`), the specializations `t = 0`
(`hallLittlewoodP_eval_zero`, $P_\mu(x; 0) = s_\mu(x)$) and `t = 1` (`hallLittlewoodP_eval_one`,
$P_\mu(x; 1) = m_\mu(x)$), block-stabilizer equivariance (`hlBlockTerm_eq_of_mk_eq`), dominance
unitriangularity in the Schur basis, the `R`-basis `hallLittlewoodPBasis`, and the combinatorial
lemmas `sum_pow_subsetInv_eq_qBinom` and `properInterval_symm`.

## Main declarations

- `TauCeti.hallLittlewoodP_mul_alternant_eq_sum_quotient`, `TauCeti.hallLittlewoodP_eval_zero`,
  `TauCeti.hallLittlewoodP_eval_zero_ofPartition`, `TauCeti.hallLittlewoodP_eval_one`,
  `TauCeti.smul_rename_hlBlockFactor_of_mem_fiberSubgroup`, `TauCeti.hlBlockTerm_eq_of_mk_eq`
- `TauCeti.hallLittlewoodP_mem_symmetricHomogeneousSubmodule`,
  `TauCeti.schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates`,
  `TauCeti.schurPolyBasis_repr_hallLittlewoodP_self`, `TauCeti.hallLittlewoodPBasis`,
  `TauCeti.coe_hallLittlewoodPBasis`, `TauCeti.linearIndependent_hallLittlewoodP`
- `TauCeti.subsetInv`, `TauCeti.sum_pow_subsetInv_eq_qBinom`, `TauCeti.properInterval_symm`
-/

public section

namespace TauCeti

open Finset MvPolynomial Equiv
open YoungDiagram (ofPartition card_ofPartition)
open scoped Polynomial

section Helpers
private theorem map_alternant_staircase {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) : MvPolynomial.map f (alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) =
      alternant (Fin n) S (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
  rw [alternant_staircase_eq_prod, alternant_staircase_eq_prod, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_prod]; simp

private theorem map_hlBlockFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (α : Fin n → ℕ) (t : R) :
    MvPolynomial.map f (hlBlockFactor α t) = hlBlockFactor α (f t) := by
  simp only [hlBlockFactor_def, map_mul, map_prod, map_pow, map_sub, map_C, map_X]

private theorem coeff_units_smul {σ R : Type*} [CommRing R] (u : ℤˣ) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) : (u • p).coeff d = (u : ℤ) • p.coeff d := by
  rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← map_intCast (C : R →+* MvPolynomial σ R), coeff_C_mul]

private theorem schurPoly_fin_eq_diagramSchurPoly (R : Type*) [CommSemiring R] {d : ℕ} (n : ℕ)
    (μ : d.Partition) : schurPoly (Fin n) R μ = diagramSchurPoly n R (ofPartition μ) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem equivFunOnFinite_symm_apply {α M : Type*} [Finite α] [Zero M] (f : α → M)
    (i : α) : Finsupp.equivFunOnFinite.symm f i = f i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

private theorem sign_mul_self {n : ℕ} (σ : Perm (Fin n)) : Perm.sign σ * Perm.sign σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> [rw [h, one_mul]; (rw [h]; decide)]

private theorem prod_pow_eq_monomial {R : Type*} [CommSemiring R] {n : ℕ} (w : Fin n →₀ ℕ)
    (e : Fin n → ℕ) (h : ∀ i, w i = e i) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ e i) = monomial w 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact prod_congr rfl fun i _ ↦ by rw [h i]

private theorem sum_filter_lt_succ {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < i.val + 1), f j) =
      f i + ∑ j ∈ univ.filter (fun j : Fin n ↦ (j : ℕ) < i.val), f j := by
  rw [show (univ.filter fun j : Fin n ↦ (j : ℕ) < i.val + 1) =
    insert i (univ.filter fun j : Fin n ↦ (j : ℕ) < i.val) from by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
    sum_insert (by simp)]

private theorem prod_filter_ne_mul_eq {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ)
    (f : Fin n → Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    (∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i), f i j) *
        (∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j = α i), f i j) = ∏ j ∈ Ioi i, f i j := by
  rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
  exact prod_congr (by ext j; simp only [mem_union, mem_filter, mem_Ioi]; exact
    ⟨fun h ↦ h.elim And.left And.left,
      fun hij ↦ if he : α j = α i then Or.inr ⟨hij, he⟩ else Or.inl ⟨hij, he⟩⟩) fun _ _ ↦ rfl

private theorem card_filter_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    (univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k :=
  (card_bij (t := range k) (fun (i : Fin n) _ ↦ (i : ℕ))
    (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (mem_range.mp hj) hkn⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)).trans (card_range k)

private theorem sum_le_sum_lt_of_antitone {n : ℕ} {α : Fin n → ℕ} (hα : Antitone α)
    (A : Finset (Fin n)) :
    ∑ r ∈ A, α r ≤ ∑ r ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < A.card), α r := by
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  have h1 : ∑ r ∈ A, α r = ∑ i : Fin A.card, α (e i).val := by
    rw [← sum_attach A (fun r ↦ α r)]; exact (Equiv.sum_comp e.toEquiv (fun x : A ↦ α x.val)).symm
  have h2 : ∑ r ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < A.card), α r = ∑ i : Fin A.card,
      α ⟨i.val, lt_of_lt_of_le i.isLt (A.card_le_univ.trans_eq (Fintype.card_fin n))⟩ :=
    sum_bij (fun (r : Fin n) hr ↦ (⟨r.val, (mem_filter.mp hr).2⟩ : Fin A.card))
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin A.card → ℕ) h))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (A.card_le_univ.trans_eq (Fintype.card_fin n))⟩,
        mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [h1, h2]; refine sum_le_sum fun i _ ↦ hα ?_
  have hle : ∀ (m : ℕ) (hm : m < A.card), m ≤ ((e ⟨m, hm⟩).val : ℕ) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ Nat.zero_le _
    | succ k ih => exact fun hk ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  exact hle i.val i.isLt

private theorem antitone_eq_of_comp_perm {n : ℕ} {f g : Fin n → ℕ} (hf : Antitone f)
    (hg : Antitone g) (σ : Perm (Fin n)) (h : ∀ i, f (σ i) = g i) : f = g := by
  have hle (a b : Fin n → ℕ) (ha : Antitone a) (τ : Perm (Fin n)) (hab : ∀ i, a (τ i) = b i)
      (k : ℕ) (hkn : k ≤ n) : ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), b i ≤
        ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), a i := by
    let A₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < k
    have hc : (A₀.image (⇑τ)).card = k := by
      rw [card_image_of_injective _ τ.injective]; exact card_filter_lt_eq n k hkn
    calc ∑ i ∈ A₀, b i = ∑ i ∈ A₀, a (τ i) := sum_congr rfl fun i _ ↦ (hab i).symm
      _ = ∑ r ∈ A₀.image (⇑τ), a r := (sum_image fun _ _ _ _ he ↦ τ.injective he).symm
      _ ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < (A₀.image (⇑τ)).card), a i :=
        sum_le_sum_lt_of_antitone ha _
      _ = ∑ i ∈ A₀, a i := by rw [hc]
  have hsum (k : ℕ) (hkn : k ≤ n) : ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), f i =
      ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), g i :=
    le_antisymm (hle g f hg σ⁻¹ (fun i ↦ by simpa using (h (σ⁻¹ i)).symm) k hkn)
      (hle f g hf σ h k hkn)
  funext i; have h1 := hsum (i.val + 1) i.isLt; have h2 := hsum i.val i.isLt.le
  rw [sum_filter_lt_succ, sum_filter_lt_succ] at h1; omega
end Helpers

/-! ### Quotient formula and classical specializations `t = 0`, `t = 1` -/

section Specializations
/-- **Quotient formula for `hallLittlewoodP`**: for `μ.colLen 0 ≤ n`,
`a_δ(x) · P_μ(x; t) = ∑_{q ∈ S_n / S_μ} sgn(q.out) • q.out(hlBlockFactor α t)`. -/
theorem hallLittlewoodP_mul_alternant_eq_sum_quotient (R : Type*) [CommRing R] {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (t : R)
    [Fintype (Perm (Fin n) ⧸ fiberSubgroup (fun i : Fin n ↦ μ.rowLen i))] :
    alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) * hallLittlewoodP R n μ t =
      ∑ q : Perm (Fin n) ⧸ fiberSubgroup (fun i : Fin n ↦ μ.rowLen i),
        Perm.sign q.out • rename q.out (hlBlockFactor (fun i : Fin n ↦ μ.rowLen i) t) := by
  have huniv : alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
        hallLittlewoodPPoly n μ =
      ∑ q : Perm (Fin n) ⧸ fiberSubgroup (fun i : Fin n ↦ μ.rowLen i), Perm.sign q.out •
        rename q.out (hlBlockFactor (fun i : Fin n ↦ μ.rowLen i) Polynomial.X) := by
    have h1 := hlMultiplicityPoly_mul_alternant_mul_hallLittlewoodPPoly hμ
    have h2 := skewSymmetrize_mul_hlKernel_eq_mul_sum_quotient (R := ℤ[X])
      (fun i : Fin n ↦ μ.rowLen i) (fun _ _ h ↦ μ.rowLen_anti _ _ h)
      (fun i ↦ Nat.lt_succ_of_le (μ.rowLen_anti 0 i (Nat.zero_le _))) Polynomial.X
    rw [hlSymmetrizer_def, h2, mul_assoc, show (∏ k ∈ range (μ.rowLen 0).succ,
        QAnalogue.qFactorial (Polynomial.X : ℤ[X]) #{i : Fin n | μ.rowLen i = k}) =
      hlMultiplicityPoly n μ from by
        rw [hlMultiplicityPoly_def, hlMultiplicity_def]
        exact prod_congr rfl fun k _ ↦ by rw [hlPartMult_def]] at h1
    exact mul_left_cancel₀
      (fun hc ↦ hlMultiplicityPoly_ne_zero n μ (MvPolynomial.C_eq_zero.mp hc)) h1
  have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
  rw [map_mul, map_alternant_staircase, ← hallLittlewoodP_def, map_sum] at h
  exact h.trans (sum_congr rfl fun q _ ↦ by
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_rename, map_hlBlockFactor]; simp)

private theorem alternant_eq_skewSymmetrize {R : Type*} [CommRing R] (n : ℕ) (e : Fin n → ℕ) :
    alternant (Fin n) R e = skewSymmetrize (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ e i) := by
  rw [alternant_def, Matrix.det_apply, skewSymmetrize_def]
  exact sum_congr rfl fun _ _ ↦ congrArg _ (by simp [map_prod, map_pow])

/-- **Specialization at `t = 0`**: `P_μ(x_0, ..., x_{n-1}; 0) = s_μ(x_0, ..., x_{n-1})`. -/
theorem hallLittlewoodP_eval_zero (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) :
    hallLittlewoodP R n μ 0 = diagramSchurPoly n R μ := by
  suffices hz : hallLittlewoodP ℤ n μ 0 = diagramSchurPoly n ℤ μ by
    have h := congrArg (MvPolynomial.map (Int.castRingHom R)) hz
    rwa [map_hallLittlewoodP, map_zero, map_diagramSchurPoly] at h
  by_cases hμ : μ.colLen 0 ≤ n
  · have h := hlMultiplicity_mul_alternant_mul_hallLittlewoodP ℤ hμ 0
    rw [hlMultiplicity_zero, map_one, one_mul, hlSymmetrizer_def, hlKernel_zero,
      ← prod_mul_distrib, show (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ μ.rowLen i *
        X i ^ (n - 1 - (i : ℕ))) = ∏ i : Fin n, X i ^ μ.betaNumber n i from
          prod_congr rfl fun i _ ↦ by rw [← pow_add, YoungDiagram.betaNumber_def],
      ← alternant_eq_skewSymmetrize, ← diagramSchurPoly_mul_alternant n μ hμ,
      mul_comm (diagramSchurPoly n ℤ μ)] at h
    exact mul_left_cancel₀ (alternant_ne_zero_of_injective (injective_staircase n)) h
  · rw [hallLittlewoodP_eq_zero_of_lt_colLen ℤ (not_le.mp hμ),
      diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hμ)]

/-- Partition-indexed `t = 0` specialization: `P_μ(x; 0) = s_μ(x)`. -/
@[simp] theorem hallLittlewoodP_eval_zero_ofPartition (R : Type*) [CommRing R] {d : ℕ} (n : ℕ)
    (μ : d.Partition) : hallLittlewoodP R n (ofPartition μ) 0 = schurPoly (Fin n) R μ := by
  rw [hallLittlewoodP_eval_zero, schurPoly_fin_eq_diagramSchurPoly]

private theorem map_msymm {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    [CommSemiring S] {d : ℕ} (f : R →+* S) (μ : d.Partition) :
    MvPolynomial.map f (msymm σ R μ) = msymm σ S μ := by
  simp only [msymm, map_sum, map_multiset_prod, Multiset.map_map, Function.comp_def, map_X]

private theorem hlBlockFactor_one {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    hlBlockFactor α (1 : R) = (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ α i) *
      alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
  rw [hlBlockFactor_def, alternant_staircase_eq_prod, mul_assoc]; congr 1
  simp only [map_one, one_mul, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ prod_filter_ne_mul_eq α (fun a b ↦ X a - X b) i

/-- **Specialization at `t = 1`**: `P_μ(x_0, ..., x_{n-1}; 1) = m_μ(x_0, ..., x_{n-1})`. -/
theorem hallLittlewoodP_eval_one (R : Type*) [CommRing R] {d : ℕ} (n : ℕ) (μ : d.Partition) :
    hallLittlewoodP R n (ofPartition μ) 1 = msymm (Fin n) R μ := by
  suffices hz : hallLittlewoodP ℤ n (ofPartition μ) 1 = msymm (Fin n) ℤ μ by
    have h := congrArg (MvPolynomial.map (Int.castRingHom R)) hz
    rwa [map_hallLittlewoodP, map_one, map_msymm] at h
  by_cases hμ : (ofPartition μ).colLen 0 ≤ n
  · let α : Fin n → ℕ := fun i ↦ (ofPartition μ).rowLen i
    let _ : Fintype (Perm (Fin n) ⧸ fiberSubgroup α) := Fintype.ofFinite _
    have hq := hallLittlewoodP_mul_alternant_eq_sum_quotient ℤ hμ 1
    have hterm (q : Perm (Fin n) ⧸ fiberSubgroup α) :
        Perm.sign q.out • rename q.out (hlBlockFactor α (1 : ℤ)) =
          alternant (Fin n) ℤ (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
            rename q.out (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ α i) := by
      rw [hlBlockFactor_one α, map_mul, rename_alternant, ← mul_smul_comm, ← mul_smul,
        sign_mul_self, one_smul, mul_comm]
    change alternant (Fin n) ℤ _ * hallLittlewoodP ℤ n (ofPartition μ) 1 =
      ∑ q : Perm (Fin n) ⧸ fiberSubgroup α,
        Perm.sign q.out • rename q.out (hlBlockFactor α (1 : ℤ)) at hq
    simp_rw [hterm, ← mul_sum] at hq
    have hp := mul_left_cancel₀ (alternant_ne_zero_of_injective (injective_staircase n)) hq
    let e : Perm (Fin n) := (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))
    refine congrArg Subtype.val (partWeightCoeff_injective (σ := Fin n) (R := ℤ) (n := d)
      (a₁ := ⟨hallLittlewoodP ℤ n (ofPartition μ) 1, mem_symmetricHomogeneousSubmodule.mpr
        ⟨isSymmetric_hallLittlewoodP ℤ n _ 1, by
          simpa only [card_ofPartition] using isHomogeneous_hallLittlewoodP ℤ n (ofPartition μ) 1⟩⟩)
      (a₂ := ⟨msymm (Fin n) ℤ μ, msymm_mem_symmetricHomogeneousSubmodule μ⟩)
      (Finsupp.ext fun ν ↦ ?_))
    rw [partWeightCoeff_apply, partWeightCoeff_apply, coeff_msymm_partWeight ℤ μ ν.val ν.property]
    have hsymP : (hallLittlewoodP ℤ n (ofPartition μ) 1).coeff (partWeight (Fin n) ν.val) =
        (hallLittlewoodP ℤ n (ofPartition μ) 1).coeff (rowLenWeight n (ofPartition ν.val)) := by
      rw [show partWeight (Fin n) ν.val =
            Finsupp.mapDomain e.symm (rowLenWeight n (ofPartition ν.val))
        from Finsupp.ext fun i ↦ by
          rw [partWeight_apply, Finsupp.mapDomain_equiv_apply, symm_symm, rowLenWeight_apply]; rfl]
      conv_lhs => rw [← isSymmetric_hallLittlewoodP ℤ n (ofPartition μ) 1 e.symm]
      exact coeff_rename_mapDomain _ e.symm.injective _ _
    rw [hsymP, hp, coeff_sum]
    simp_rw [prod_pow_eq_monomial (rowLenWeight n (ofPartition μ)) α (rowLenWeight_apply n _),
      rename_monomial, coeff_monomial]
    have hmem_one (q : Perm (Fin n) ⧸ fiberSubgroup α) :
        Finsupp.mapDomain q.out (rowLenWeight n (ofPartition μ)) =
          rowLenWeight n (ofPartition ν.val) ↔ ν.val = μ ∧ q = QuotientGroup.mk 1 := by
      refine ⟨fun heq ↦ ?_, by
        rintro ⟨rfl, rfl⟩
        have hstab : (QuotientGroup.mk (1 : Perm (Fin n)) : Perm (Fin n) ⧸ fiberSubgroup α).out ∈
            fiberSubgroup α := by
          simp
        ext i; rw [Finsupp.mapDomain_equiv_apply, rowLenWeight_apply, rowLenWeight_apply]
        exact mem_fiberSubgroup.mp ((fiberSubgroup α).inv_mem hstab) i⟩
      have hval (i : Fin n) : α (q.out⁻¹ i) = (ofPartition ν.val).rowLen i := by
        have hi := DFunLike.congr_fun heq i
        rwa [Finsupp.mapDomain_equiv_apply, rowLenWeight_apply, rowLenWeight_apply] at hi
      have hrf := antitone_eq_of_comp_perm (fun _ _ h ↦ (ofPartition μ).rowLen_anti _ _ h)
        (fun _ _ h ↦ (ofPartition ν.val).rowLen_anti _ _ h) q.out⁻¹ hval
      have hνμ : ν.val = μ := YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective
        (funext fun i ↦ if hi : i < n then (congrFun hrf ⟨i, hi⟩).symm else by
          rw [YoungDiagram.rowLen_eq_zero_iff.mpr ((YoungDiagram.colLen_zero_ofPartition ν.val) ▸
            (by simpa using ν.property : ν.val.parts.card ≤ n).trans (not_lt.mp hi)),
            YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans (not_lt.mp hi))]))
      refine ⟨hνμ, ?_⟩; subst hνμ; rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
      simpa [mem_fiberSubgroup] using
        (fiberSubgroup α).inv_mem_iff.mp (mem_fiberSubgroup.mpr hval)
    classical
    refine (sum_congr rfl fun q _ ↦ if_congr (eq_comm.trans (hmem_one q)) rfl rfl).trans ?_
    by_cases hνμ : ν.val = μ <;> [ (subst hνμ; simp); simp [hνμ] ]
  · rw [hallLittlewoodP_eq_zero_of_lt_colLen ℤ (not_le.mp hμ),
      msymm_eq_zero_of_card_lt ℤ μ (by
        simpa only [YoungDiagram.colLen_zero_ofPartition, Fintype.card_fin] using not_le.mp hμ)]
end Specializations

/-! ### Block-stabilizer equivariance, dominance unitriangularity, and `hallLittlewoodPBasis` -/
section Basis
private noncomputable def betaWeight (n : ℕ) {d : ℕ} (ν : d.Partition) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ (ofPartition ν).betaNumber n i

private theorem betaWeight_apply (n : ℕ) {d : ℕ} (ν : d.Partition) (i : Fin n) :
    betaWeight n ν i = (ofPartition ν).betaNumber n i := equivFunOnFinite_symm_apply _ i

private theorem betaNumber_strictAnti (n : ℕ) (μ : YoungDiagram) :
    StrictAnti (fun i : Fin n ↦ μ.betaNumber n i) := fun i j hij ↦ by
  simp only [YoungDiagram.betaNumber_def]; have := μ.rowLen_anti i j hij.le
  have := i.isLt; have := j.isLt; omega

private theorem coeff_alternant_betaWeight {R : Type*} [CommRing R] {n d : ℕ}
    (ξ ν : d.Partition) (hξ : ξ.parts.card ≤ n) (hν : ν.parts.card ≤ n) :
    (alternant (Fin n) R (fun j : Fin n ↦ (ofPartition ξ).betaNumber n j)).coeff
        (betaWeight n ν) = if ξ = ν then 1 else 0 := by
  rw [alternant_eq_skewSymmetrize, skewSymmetrize_def, coeff_sum]
  have hmon (σ : Perm (Fin n)) :
      rename σ (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (ofPartition ξ).betaNumber n i) =
        monomial (Finsupp.mapDomain σ (betaWeight n ξ)) 1 := by
    rw [prod_pow_eq_monomial (betaWeight n ξ) _ (betaWeight_apply n ξ), rename_monomial]
  simp_rw [coeff_units_smul, hmon, coeff_monomial]
  have heq_iff (σ : Perm (Fin n)) :
      Finsupp.mapDomain σ (betaWeight n ξ) = betaWeight n ν ↔ ξ = ν ∧ σ = 1 := by
    refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
    have hval (i : Fin n) :
        (ofPartition ξ).betaNumber n (σ⁻¹ i) = (ofPartition ν).betaNumber n i := by
      have hi := DFunLike.congr_fun h i
      rwa [Finsupp.mapDomain_equiv_apply, betaWeight_apply, betaWeight_apply] at hi
    have hσ : σ = 1 := inv_eq_one.mp (Perm.ext fun i ↦
      (betaNumber_strictAnti n (ofPartition ξ)).injective ((hval i).trans (congrFun
        (antitone_eq_of_comp_perm (betaNumber_strictAnti n (ofPartition ξ)).antitone
          (betaNumber_strictAnti n (ofPartition ν)).antitone σ⁻¹ hval) i).symm))
    subst hσ
    refine ⟨YoungDiagram.ofPartition_injective
      (YoungDiagram.rowLen_injective (funext fun i ↦ ?_)), rfl⟩
    by_cases hi : i < n
    · have := hval ⟨i, hi⟩
      simp only [inv_one, Perm.coe_one, id_eq, YoungDiagram.betaNumber_def] at this; omega
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr ((YoungDiagram.colLen_zero_ofPartition ξ).symm ▸
            hξ.trans (not_lt.mp hi)),
        YoungDiagram.rowLen_eq_zero_iff.mpr ((YoungDiagram.colLen_zero_ofPartition ν).symm ▸
            hν.trans (not_lt.mp hi))]
  simp_rw [eq_comm (a := betaWeight n ν), heq_iff]; by_cases hEq : ξ = ν
  · simp [hEq]
  · simp [hEq]

private theorem rename_cross_of_mem_fiberSubgroup {R : Type*} [CommRing R] {n : ℕ} {α : Fin n → ℕ}
    (hα : Antitone α) (t : R) {u : Perm (Fin n)} (hu : u ∈ fiberSubgroup α) :
    rename u (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i),
        (X i - C t * X j : MvPolynomial (Fin n) R)) =
      ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α j ≠ α i), (X i - C t * X j) := by
  have hu_apply := mem_fiberSubgroup.mp hu
  have hlt_of (v : Perm (Fin n)) (hv : ∀ x, α (v x) = α x) {i j : Fin n} (hij : i < j)
      (hne : α j ≠ α i) : v i < v j ∧ α (v j) ≠ α (v i) :=
    ⟨by
      by_contra hle
      exact not_lt_of_ge (hα (not_lt.mp hle))
        (by rw [hv, hv]; exact lt_of_le_of_ne (hα hij.le) hne), by rw [hv, hv]; exact hne⟩
  rw [prod_sigma', map_prod]
  refine prod_bij (fun p _ ↦ ⟨u p.1, u p.2⟩)
    (fun p hp ↦ by simp only [mem_sigma, mem_univ, mem_filter, mem_Ioi, true_and] at hp ⊢
                   exact hlt_of u hu_apply hp.1 hp.2)
    (fun p₁ _ p₂ _ h ↦ by
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
      exact Sigma.ext (u.injective h.1) (heq_of_eq (u.injective (eq_of_heq h.2))))
    (fun q hq ↦ ⟨⟨u⁻¹ q.1, u⁻¹ q.2⟩, by
      simp only [mem_sigma, mem_univ, mem_filter, mem_Ioi, true_and] at hq ⊢
      exact hlt_of u⁻¹ (fun x ↦ by simpa using (hu_apply (u⁻¹ x)).symm) hq.1 hq.2, by simp⟩)
    (fun _ _ ↦ by simp)

/-- For `u ∈ fiberSubgroup α`, `Perm.sign u • rename u (hlBlockFactor α t) = hlBlockFactor α t`. -/
theorem smul_rename_hlBlockFactor_of_mem_fiberSubgroup {R : Type*} [CommRing R] {n : ℕ}
    {α : Fin n → ℕ} (hα : Antitone α) (t : R) {u : Perm (Fin n)} (hu : u ∈ fiberSubgroup α) :
    Perm.sign u • rename u (hlBlockFactor α t) = hlBlockFactor α t := by
  have hu_apply := mem_fiberSubgroup.mp hu
  have hmon : rename u (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ α i) =
      ∏ i : Fin n, X i ^ α i := by
    rw [map_prod]; exact (prod_congr rfl fun i _ ↦ by simp [hu_apply i]).trans
      (Equiv.prod_comp u fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ α i)
  have hsame : Perm.sign u • rename u (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i),
        (X i - X j : MvPolynomial (Fin n) R)) =
      ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i), (X i - X j) := by
    suffices hz : Perm.sign u • rename u (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i),
          (X i - X j : MvPolynomial (Fin n) ℤ)) =
        ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i), (X i - X j) by
      simpa only [Units.smul_def, map_zsmul, map_rename, map_prod, map_sub, map_X] using
        congrArg (MvPolynomial.map (Int.castRingHom R)) hz
    have hcross1 := rename_cross_of_mem_fiberSubgroup (R := ℤ) hα 1 hu
    simp only [map_one, one_mul] at hcross1
    have hprod_eq : (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j ≠ α i),
          (X i - X j : MvPolynomial (Fin n) ℤ)) *
        (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i), (X i - X j)) =
        alternant (Fin n) ℤ (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
      rw [alternant_staircase_eq_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ prod_filter_ne_mul_eq α (fun a b ↦ X a - X b) i
    have hne : (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j ≠ α i),
        (X i - X j : MvPolynomial (Fin n) ℤ)) ≠ 0 := fun h0 ↦
      alternant_ne_zero_of_injective (injective_staircase n) (by rw [← hprod_eq, h0, zero_mul])
    have hren := congrArg (fun p ↦ Perm.sign u • rename u p) hprod_eq
    rw [map_mul, hcross1, ← mul_smul_comm, rename_alternant, ← mul_smul, sign_mul_self, one_smul,
      ← hprod_eq] at hren
    exact mul_left_cancel₀ hne hren
  rw [hlBlockFactor_def, map_mul, map_mul, hmon, rename_cross_of_mem_fiberSubgroup hα t hu,
    ← mul_smul_comm, hsame]

/-- The signed coset term `Perm.sign σ • rename σ (hlBlockFactor α t)` depends only on the left
coset of `σ` modulo `fiberSubgroup α`. -/
theorem hlBlockTerm_eq_of_mk_eq {R : Type*} [CommRing R] {n : ℕ} {α : Fin n → ℕ}
    (hα : Antitone α) (t : R) {σ τ : Perm (Fin n)}
    (h : (QuotientGroup.mk σ : Perm (Fin n) ⧸ fiberSubgroup α) = QuotientGroup.mk τ) :
    Perm.sign σ • rename σ (hlBlockFactor α t) = Perm.sign τ • rename τ (hlBlockFactor α t) := by
  have h1 : Perm.sign σ • rename σ (Perm.sign (σ⁻¹ * τ) • rename (σ⁻¹ * τ) (hlBlockFactor α t)) =
      Perm.sign σ • rename σ (hlBlockFactor α t) := by
    rw [smul_rename_hlBlockFactor_of_mem_fiberSubgroup hα t (QuotientGroup.eq.mp h)]
  rw [← h1, Units.smul_def (Perm.sign (σ⁻¹ * τ)), map_zsmul, ← Units.smul_def,
    ← mul_smul, ← Perm.sign_mul, rename_rename, ← Perm.coe_mul, mul_inv_cancel_left]

private noncomputable def pairExp (n : ℕ) (S : Finset {p : Fin n × Fin n // p.1 < p.2}) :
    Fin n →₀ ℕ :=
  ∑ p : {p : Fin n × Fin n // p.1 < p.2}, Finsupp.single (if p ∈ S then p.val.2 else p.val.1) 1

private theorem sum_pairExp_eq (n : ℕ) (S : Finset {p : Fin n × Fin n // p.1 < p.2})
    (A : Finset (Fin n)) : ∑ r ∈ A, pairExp n S r =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        if (if p ∈ S then p.val.2 else p.val.1) ∈ A then 1 else 0 := by
  have happ (r : Fin n) : pairExp n S r = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      (Finsupp.single (if p ∈ S then p.val.2 else p.val.1) 1) r :=
    map_sum (FunLike.evalAddMonoidHom (Fin n →₀ ℕ) r) _ _
  simp_rw [happ]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by simp [Finsupp.single_apply]

private theorem sum_pairs_init_eq (n k : ℕ) :
    (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      if p.val.1 ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k) ∨
        p.val.2 ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k) then 1 else 0) =
      ∑ r ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (n - 1 - (r : ℕ)) := by
  set A₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < k
  have hor (p : {p : Fin n × Fin n // p.1 < p.2}) : (p.val.1 ∈ A₀ ∨ p.val.2 ∈ A₀) ↔ p.val.1 ∈ A₀ :=
    ⟨fun h ↦ h.elim id fun h2 ↦
      mem_filter.mpr ⟨mem_univ _, lt_trans (Fin.lt_def.mp p.property) (mem_filter.mp h2).2⟩, Or.inl⟩
  simp_rw [hor, sum_boole, Nat.cast_id]
  have hbij : (univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1 ∈ A₀).card =
      (A₀.sigma fun i ↦ Ioi i).card :=
    card_bij (fun p _ ↦ ⟨p.val.1, p.val.2⟩) (fun p hp ↦ mem_sigma.mpr ⟨(mem_filter.mp hp).2,
        mem_Ioi.mpr p.property⟩)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
                            exact Subtype.ext (Prod.ext h.1 (eq_of_heq h.2)))
      (fun q hq ↦ ⟨⟨(q.1, q.2), mem_Ioi.mp (mem_sigma.mp hq).2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_sigma.mp hq).1⟩, rfl⟩)
  rw [hbij, card_sigma]; exact sum_congr rfl fun r _ ↦ Fin.card_Ioi r

private theorem sum_pairExp_le (n : ℕ) (S : Finset {p : Fin n × Fin n // p.1 < p.2})
    (A : Finset (Fin n)) : ∑ r ∈ A, pairExp n S r ≤
      ∑ r ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < A.card), (n - 1 - (r : ℕ)) := by
  rw [sum_pairExp_eq, ← sum_pairs_init_eq]
  have hstep : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        (if (if p ∈ S then p.val.2 else p.val.1) ∈ A then 1 else 0) ≤
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (if p.val.1 ∈ A ∨ p.val.2 ∈ A then 1 else 0) :=
    sum_le_sum fun _ _ ↦ by split_ifs <;> simp_all
  set A₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < A.card
  have hc : (Aᶜ).card = (A₀ᶜ).card := by
    simp only [card_compl, A₀,
      card_filter_lt_eq n A.card (A.card_le_univ.trans_eq (Fintype.card_fin n))]
  let e : ↥(Aᶜ) ≃o ↥(A₀ᶜ) := (Aᶜ.orderIsoOfFin hc).symm.trans (A₀ᶜ.orderIsoOfFin rfl)
  have hcompl (B : Finset (Fin n)) :
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.val.1 ∈ B ∨ p.val.2 ∈ B then 1 else 0) +
        (univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val.1 ∈ Bᶜ ∧ p.val.2 ∈ Bᶜ).card =
        Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
    rw [sum_boole, Nat.cast_id]
    simpa only [not_or, ← mem_compl, card_univ] using card_filter_add_card_filter_not
      (s := (univ : Finset {p : Fin n × Fin n // p.1 < p.2})) (p :=
          fun p ↦ p.val.1 ∈ B ∨ p.val.2 ∈ B)
  have hcard : (univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
      p.val.1 ∈ Aᶜ ∧ p.val.2 ∈ Aᶜ).card = (univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        p.val.1 ∈ A₀ᶜ ∧ p.val.2 ∈ A₀ᶜ).card :=
    card_bij (fun p hp ↦ ⟨((e ⟨p.val.1, (mem_filter.mp hp).2.1⟩).val,
        (e ⟨p.val.2, (mem_filter.mp hp).2.2⟩).val), e.strictMono p.property⟩)
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, (e _).property, (e _).property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (e.injective (Subtype.ext (congrArg (·.val.1) h))))
        (congrArg Subtype.val (e.injective (Subtype.ext (congrArg (·.val.2) h))))))
      (fun q hq ↦ ⟨⟨((e.symm ⟨q.val.1, (mem_filter.mp hq).2.1⟩).val,
        (e.symm ⟨q.val.2, (mem_filter.mp hq).2.2⟩).val), e.symm.strictMono q.property⟩,
        mem_filter.mpr ⟨mem_univ _, (e.symm _).property, (e.symm _).property⟩, by
          simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]⟩)
  have h1 := hcompl A; have h2 := hcompl A₀; rw [hcard] at h1; exact hstep.trans (by omega)

private theorem hlBlockFactor_eq_sum_powerset {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ)
    (t : R) : hlBlockFactor α t = ∑ S : Finset {p : Fin n × Fin n // p.1 < p.2},
      monomial (Finsupp.equivFunOnFinite.symm α + pairExp n S)
        (∏ p ∈ S, if α p.val.2 ≠ α p.val.1 then -t else -1) := by
  let c : {p : Fin n × Fin n // p.1 < p.2} → R := fun p ↦ if α p.val.2 ≠ α p.val.1 then -t else -1
  have hprod : (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j ≠ α i),
        (X i - C t * X j : MvPolynomial (Fin n) R)) *
      (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i), (X i - X j)) =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (C (c p) * X p.val.2 + X p.val.1) := by
    rw [← prod_mul_distrib]
    have hsplit (i : Fin n) : (∏ j ∈ (Ioi i).filter (fun j ↦ α j ≠ α i),
          (X i - C t * X j : MvPolynomial (Fin n) R)) *
        (∏ j ∈ (Ioi i).filter (fun j ↦ α j = α i), (X i - X j)) =
        ∏ j ∈ Ioi i, (C (if α j ≠ α i then -t else -1) * X j + X i) := by
      let g (a b : Fin n) : MvPolynomial (Fin n) R :=
        C (if α b ≠ α a then -t else -1) * X b + X a
      have h1 (j) (hj : j ∈ (Ioi i).filter (fun j ↦ α j ≠ α i)) :
          (X i - C t * X j : MvPolynomial (Fin n) R) = g i j := by
        dsimp [g]; rw [ite_eq_left (mem_filter.mp hj).2, map_neg]; ring
      have h2 (j) (hj : j ∈ (Ioi i).filter (fun j ↦ α j = α i)) :
          (X i - X j : MvPolynomial (Fin n) R) = g i j := by
        dsimp [g]; rw [ite_eq_right (not_not.mpr (mem_filter.mp hj).2), map_neg, map_one]; ring
      rw [prod_congr rfl h1, prod_congr rfl h2]; exact prod_filter_ne_mul_eq α g i
    simp_rw [hsplit]; rw [prod_sigma']
    exact prod_bij (fun q hq ↦ ⟨(q.1, q.2), mem_Ioi.mp (mem_sigma.mp hq).2⟩) (fun _ _ ↦ mem_univ _)
      (fun q₁ _ q₂ _ h ↦ by cases q₁; cases q₂; simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
                            exact Sigma.ext h.1 (heq_of_eq h.2))
      (fun p _ ↦ ⟨⟨p.val.1, p.val.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr p.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hlBlockFactor_def, mul_assoc, hprod, prod_add, mul_sum,
    prod_pow_eq_monomial (Finsupp.equivFunOnFinite.symm α) α (equivFunOnFinite_symm_apply α)]
  refine sum_congr rfl fun S _ ↦ ?_
  have hS : (∏ p ∈ S, (C (c p) * X p.val.2 : MvPolynomial (Fin n) R)) *
      (∏ p ∈ univ \ S, (X p.val.1 : MvPolynomial (Fin n) R)) =
      monomial (pairExp n S) (∏ p ∈ S, c p) := by
    rw [prod_mul_distrib, ← map_prod, mul_assoc,
      show (∏ p ∈ S, (X p.val.2 : MvPolynomial (Fin n) R)) * (∏ p ∈ univ \ S, X p.val.1) =
        ∏ p : {p : Fin n × Fin n // p.1 < p.2},
          if p ∈ S then (X p.val.2 : MvPolynomial (Fin n) R) else X p.val.1 by
        rw [prod_ite]; congr 1 <;> exact prod_congr (by ext p; simp) fun _ _ ↦ rfl,
      show (∏ p : {p : Fin n × Fin n // p.1 < p.2},
          if p ∈ S then (X p.val.2 : MvPolynomial (Fin n) R) else X p.val.1) =
        monomial (pairExp n S) 1 by
        simp only [pairExp, monomial_sum_one]; exact prod_congr rfl fun _ _ ↦ by split_ifs <;> rfl,
      C_mul_monomial, mul_one]
  rw [hS, monomial_mul_monomial, one_mul]

/-- The Hall–Littlewood polynomial `P_μ(x; t)` lies in
`symmetricHomogeneousSubmodule (Fin n) R d`. -/
theorem hallLittlewoodP_mem_symmetricHomogeneousSubmodule {R : Type*} [CommRing R] {n d : ℕ}
    (μ : d.Partition) (t : R) :
    hallLittlewoodP R n (ofPartition μ) t ∈ symmetricHomogeneousSubmodule (Fin n) R d :=
  mem_symmetricHomogeneousSubmodule.mpr ⟨isSymmetric_hallLittlewoodP R n _ t, by
    simpa only [card_ofPartition] using isHomogeneous_hallLittlewoodP R n (ofPartition μ) t⟩

private theorem schurPolyBasis_repr_eq_coeff_alternant_mul {R : Type*} [CommRing R] {n d : ℕ}
    (p : symmetricHomogeneousSubmodule (Fin n) R d)
    (ν : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)}) :
    (schurPolyBasis (Fin n) R d).repr p ν =
      (alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) * (p : MvPolynomial (Fin n) R)).coeff
        (betaWeight n ν.val) := by
  have hp : (p : MvPolynomial (Fin n) R) =
      ∑ ξ : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)},
        (schurPolyBasis (Fin n) R d).repr p ξ • schurPoly (Fin n) R ξ.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis] using
      congrArg Subtype.val ((schurPolyBasis (Fin n) R d).sum_repr p).symm
  rw [hp, mul_sum, coeff_sum]; symm
  have hterm (ξ : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)}) :
      (alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
        ((schurPolyBasis (Fin n) R d).repr p ξ • schurPoly (Fin n) R ξ.val)).coeff
        (betaWeight n ν.val) = if ξ = ν then (schurPolyBasis (Fin n) R d).repr p ξ else 0 := by
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, schurPoly_fin_eq_diagramSchurPoly,
      mul_comm (alternant _ _ _),
      diagramSchurPoly_mul_alternant n (ofPartition ξ.val)
        (by simpa only [YoungDiagram.colLen_zero_ofPartition, Fintype.card_fin] using ξ.property),
      coeff_alternant_betaWeight ξ.val ν.val
        (by simpa using ξ.property) (by simpa using ν.property)]
    split_ifs with h1 h2 <;> simp_all [Subtype.ext_iff]
  simp_rw [hterm, sum_ite_eq']; simp

private theorem sum_take_sort_parts_eq_sum_rowLen {n d : ℕ} (μ : d.Partition) (k : ℕ)
    (hk : k ≤ n) : ((μ.parts.sort (· ≥ ·)).take k).sum =
      ∑ r ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (ofPartition μ).rowLen r := by
  have hlist : ∀ (l : List ℕ) (m : ℕ), (l.take m).sum = ∑ i ∈ range m, l.getD i 0 := fun l m ↦ by
    induction m generalizing l with
    | zero => simp
    | succ m ih => cases l <;> simp [sum_range_succ', ih, add_comm]
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, hlist]; simp_rw [YoungDiagram.getD_rowLens]
  exact (sum_bij (fun (r : Fin n) _ ↦ (r : ℕ)) (fun _ hr ↦ mem_range.mpr (mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (mem_range.mp hi) hk⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩) (fun _ _ ↦ rfl)).symm

private theorem hl_exp_partial_sum_bounds {n d : ℕ} {μ ν : d.Partition}
    (σ : Perm (Fin n)) (S : Finset {p : Fin n × Fin n // p.1 < p.2})
    (heq : Finsupp.mapDomain σ
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ (ofPartition μ).rowLen i) + pairExp n S) =
      betaWeight n ν) (k : ℕ) (hkn : k ≤ n) :
    (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (ofPartition ν).rowLen i) +
        (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (n - 1 - (i : ℕ))) =
      (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (ofPartition μ).rowLen (σ⁻¹ i)) +
        (∑ i ∈ (univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).image (⇑σ⁻¹), pairExp n S i) ∧
    (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (ofPartition μ).rowLen (σ⁻¹ i)) ≤
      (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (ofPartition μ).rowLen i) ∧
    (∑ i ∈ (univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).image (⇑σ⁻¹), pairExp n S i) ≤
      (∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (n - 1 - (i : ℕ))) := by
  let A₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < k
  have hA : (A₀.image (⇑σ⁻¹)).card = k := by
    rw [card_image_of_injective _ σ⁻¹.injective]; exact card_filter_lt_eq n k hkn
  have h1 := sum_le_sum_lt_of_antitone (fun _ _ h ↦ (ofPartition μ).rowLen_anti _ _ h)
    (A₀.image (⇑σ⁻¹))
  have h2 := sum_pairExp_le n S (A₀.image (⇑σ⁻¹)); rw [hA] at h1 h2
  rw [sum_image (fun _ _ _ _ h ↦ σ⁻¹.injective h)] at h1
  refine ⟨?_, h1, h2⟩
  rw [← sum_add_distrib, sum_image (fun _ _ _ _ h ↦ σ⁻¹.injective h), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := DFunLike.congr_fun heq i
  rw [Finsupp.mapDomain_equiv_apply, add_apply, equivFunOnFinite_symm_apply,
    betaWeight_apply, YoungDiagram.betaNumber_def] at hi; exact hi.symm

/-- **Dominance triangularity of `hallLittlewoodP` in the Schur basis**:
if `μ` does not dominate `ν`, the `s_ν`-coordinate of `P_μ(x; t)` vanishes. -/
theorem schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates {R : Type*} [CommRing R]
    {n d : ℕ} (μ ν : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)}) (t : R)
    (hnd : ¬ μ.val.Dominates ν.val) :
    (schurPolyBasis (Fin n) R d).repr
        ⟨hallLittlewoodP R n (ofPartition μ.val) t,
          hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ.val t⟩ ν = 0 := by
  let α : Fin n → ℕ := fun i ↦ (ofPartition μ.val).rowLen i
  have hμ : (ofPartition μ.val).colLen 0 ≤ n := by
    simpa only [YoungDiagram.colLen_zero_ofPartition, Fintype.card_fin] using μ.property
  have hν : ν.val.parts.card ≤ n := by simpa only [Fintype.card_fin] using ν.property
  let _ : Fintype (Perm (Fin n) ⧸ fiberSubgroup α) := Fintype.ofFinite _
  rw [schurPolyBasis_repr_eq_coeff_alternant_mul,
    hallLittlewoodP_mul_alternant_eq_sum_quotient R hμ t, coeff_sum]
  refine sum_eq_zero fun q _ ↦ ?_
  rw [coeff_units_smul, hlBlockFactor_eq_sum_powerset, map_sum, coeff_sum]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun S _ ↦ ?_)
  rw [rename_monomial, coeff_monomial]
  refine ite_eq_right fun heq ↦ hnd (Nat.Partition.dominates_iff.mpr fun k ↦ ?_)
  by_cases hkn : k ≤ n
  · rw [sum_take_sort_parts_eq_sum_rowLen ν.val k hkn,
      sum_take_sort_parts_eq_sum_rowLen μ.val k hkn]
    obtain ⟨he, h1, h2⟩ := hl_exp_partial_sum_bounds q.out S heq.symm k hkn; omega
  · have hlen (ξ : d.Partition) (hξ : ξ.parts.card ≤ n) : (ξ.parts.sort (· ≥ ·)).length ≤ k :=
      ((Multiset.length_sort _).trans_le hξ).trans (not_le.mp hkn).le
    rw [List.take_of_length_le (hlen ν.val hν),
      List.take_of_length_le (hlen μ.val (by simpa using μ.property)),
      Nat.Partition.sum_sort_parts, Nat.Partition.sum_sort_parts]

/-- **Unit diagonal of `hallLittlewoodP` in the Schur basis**: the `s_μ`-coordinate of
`P_μ(x; t)` is `1`. -/
theorem schurPolyBasis_repr_hallLittlewoodP_self {R : Type*} [CommRing R] {n d : ℕ}
    (μ : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin n)}) (t : R) :
    (schurPolyBasis (Fin n) R d).repr
        ⟨hallLittlewoodP R n (ofPartition μ.val) t,
          hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ.val t⟩ μ = 1 := by
  let α : Fin n → ℕ := fun i ↦ (ofPartition μ.val).rowLen i
  have hα : Antitone α := fun _ _ h ↦ (ofPartition μ.val).rowLen_anti _ _ h
  have hμ : (ofPartition μ.val).colLen 0 ≤ n := by
    simpa only [YoungDiagram.colLen_zero_ofPartition, Fintype.card_fin] using μ.property
  let _ : Fintype (Perm (Fin n) ⧸ fiberSubgroup α) := Fintype.ofFinite _
  rw [schurPolyBasis_repr_eq_coeff_alternant_mul,
    hallLittlewoodP_mul_alternant_eq_sum_quotient R hμ t, coeff_sum]
  rw [sum_eq_single (QuotientGroup.mk 1 : Perm (Fin n) ⧸ fiberSubgroup α)]
  · rw [hlBlockTerm_eq_of_mk_eq hα t (QuotientGroup.out_eq' _), Perm.sign_one, one_smul,
      Perm.coe_one, rename_id_apply, hlBlockFactor_eq_sum_powerset, coeff_sum, sum_eq_single ∅]
    · rw [coeff_monomial, ite_eq_left (by
        ext i; rw [add_apply, equivFunOnFinite_symm_apply, betaWeight_apply,
          YoungDiagram.betaNumber_def]
        have hp : pairExp n ∅ i =
            ∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.val.1 = i then 1 else 0 := by
          simpa only [pairExp, notMem_empty, ↓reduceIte, FunLike.evalAddMonoidHom_apply,
            Finsupp.single_apply, eq_comm (a := i)] using
              map_sum (FunLike.evalAddMonoidHom (Fin n →₀ ℕ) i)
              (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
                Finsupp.single (if p ∈ (∅ : Finset _) then p.val.2 else p.val.1) 1) univ
        have hbij : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p.val.1 = i then 1 else 0) =
            (Ioi i).card := by
          rw [sum_boole, Nat.cast_id]
          exact card_bij (fun p _ ↦ p.val.2)
            (fun p hp ↦ mem_Ioi.mpr ((mem_filter.mp hp).2 ▸ p.property))
            (fun _ hp₁ _ hp₂ h ↦ Subtype.ext (Prod.ext
              ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h))
            (fun j hj ↦ ⟨⟨(i, j), mem_Ioi.mp hj⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        rw [hp, hbij, Fin.card_Ioi]), prod_empty]
    · intro S _ hS; rw [coeff_monomial]; refine ite_eq_right fun heq ↦ hS ?_
      refine eq_empty_of_forall_notMem fun p₀ hp₀ ↦ ?_
      let A₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < (p₀.val.1 : ℕ) + 1
      have hsum_eq : ∑ i ∈ A₀, pairExp n S i = ∑ i ∈ A₀, (n - 1 - (i : ℕ)) :=
        sum_congr rfl fun i _ ↦ by
          have hi := DFunLike.congr_fun heq i
          rw [add_apply, equivFunOnFinite_symm_apply, betaWeight_apply,
            YoungDiagram.betaNumber_def] at hi; exact Nat.add_left_cancel hi.symm
      have hlt : ∑ i ∈ A₀, pairExp n S i < ∑ i ∈ A₀, (n - 1 - (i : ℕ)) := by
        rw [sum_pairExp_eq, ← sum_pairs_init_eq]
        refine sum_lt_sum (fun p _ ↦ by
          dsimp only [A₀]; split_ifs <;> simp_all) ⟨p₀, mem_univ _, ?_⟩
        have h1 : p₀.val.1 ∈ A₀ := mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self _⟩
        have h2 : p₀.val.2 ∉ A₀ := fun hm ↦
          not_lt_of_ge (Nat.succ_le_of_lt (Fin.lt_def.mp p₀.property)) (mem_filter.mp hm).2
        rw [ite_eq_left hp₀, ite_eq_right h2, ite_eq_left (Or.inl h1)]; exact Nat.zero_lt_one
      exact hlt.ne hsum_eq
    · exact fun h ↦ absurd (mem_univ _) h
  · intro q _ hq
    rw [coeff_units_smul, hlBlockFactor_eq_sum_powerset, map_sum, coeff_sum]
    refine smul_eq_zero_of_right _ (sum_eq_zero fun S _ ↦ ?_)
    rw [rename_monomial, coeff_monomial]; refine ite_eq_right fun heq ↦ hq ?_
    have hsum_alpha (k : ℕ) (hkn : k ≤ n) :
        ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), α (q.out⁻¹ i) =
          ∑ i ∈ univ.filter (fun i : Fin n ↦ (i : ℕ) < k), α i := by
      obtain ⟨he, h1, h2⟩ := hl_exp_partial_sum_bounds q.out S heq.symm k hkn
      dsimp only [α]; omega
    have hstab : q.out⁻¹ ∈ fiberSubgroup α := mem_fiberSubgroup.mpr fun i ↦ by
      have h1 := hsum_alpha (i.val + 1) i.isLt; have h2 := hsum_alpha i.val i.isLt.le
      rw [sum_filter_lt_succ, sum_filter_lt_succ] at h1; omega
    rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]; simpa using hstab
  · exact fun h ↦ absurd (mem_univ _) h

private noncomputable def hallLittlewoodPElem (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (t : R)
    (μ : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)}) :
    symmetricHomogeneousSubmodule (Fin n) R d :=
  ⟨hallLittlewoodP R n (ofPartition μ.val) t,
    hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ.val t⟩

open scoped PartitionLex in
private theorem isUnit_det_hallLittlewoodPElem (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (t : R) :
    IsUnit ((schurPolyBasis (Fin n) R d).det (hallLittlewoodPElem n R d t)) := by
  have htri : ((schurPolyBasis (Fin n) R d).toMatrix
      (hallLittlewoodPElem n R d t)).IsUpperTriangular := by
    intro ν μ hμν; rw [Module.Basis.toMatrix_apply]
    exact schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates μ ν t fun hdom ↦
      absurd (Nat.Partition.lex_le_of_dominates hdom) (not_le.mpr (Subtype.coe_lt_coe.mpr hμν))
  have hdiag :
      ∏ ν, (schurPolyBasis (Fin n) R d).toMatrix (hallLittlewoodPElem n R d t) ν ν = 1 :=
    prod_eq_one fun ν _ ↦ by
      rw [Module.Basis.toMatrix_apply]; exact schurPolyBasis_repr_hallLittlewoodP_self ν t
  rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular htri, hdiag]; exact isUnit_one

/-- **The Hall–Littlewood basis**: over any commutative ring `R` and parameter `t : R`,
`{P_μ(x; t) : μ ⊢ d, ℓ(μ) ≤ n}` is an `R`-basis of `symmetricHomogeneousSubmodule (Fin n) R d`. -/
noncomputable def hallLittlewoodPBasis (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (t : R) :
    Module.Basis {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)} R
      (symmetricHomogeneousSubmodule (Fin n) R d) :=
  .mk ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_hallLittlewoodPElem n R d t)).1
    ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_hallLittlewoodPElem n R d t)).2.ge

/-- The vectors of `hallLittlewoodPBasis` are the Hall–Littlewood polynomials `P_μ(x; t)`. -/
@[simp] theorem coe_hallLittlewoodPBasis (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (t : R)
    (μ : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)}) :
    ((hallLittlewoodPBasis n R d t μ : symmetricHomogeneousSubmodule (Fin n) R d) :
        MvPolynomial (Fin n) R) = hallLittlewoodP R n (ofPartition μ.val) t :=
  congrArg Subtype.val (Module.Basis.mk_apply _ _ μ)

/-- When `d ≤ n`, the Hall–Littlewood polynomials `{P_μ(x_0, ..., x_{n-1}; t) : μ ⊢ d}` are
linearly independent over `R`. -/
theorem linearIndependent_hallLittlewoodP {R : Type*} [CommRing R] {n d : ℕ} (h : d ≤ n) (t : R) :
    LinearIndependent R (fun μ : d.Partition ↦ hallLittlewoodP R n (ofPartition μ) t) := by
  let f (μ : d.Partition) : {ν : d.Partition // ν.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨μ, by simpa only [Fintype.card_fin] using μ.card_parts_le.trans h⟩
  have hf : Function.Injective f := fun _ _ he ↦ congrArg Subtype.val he
  simpa only [Function.comp_def, Submodule.subtype_apply, coe_hallLittlewoodPBasis, f] using
    ((hallLittlewoodPBasis n R d t).linearIndependent.comp f hf).map'
      (symmetricHomogeneousSubmodule (Fin n) R d).subtype (Submodule.ker_subtype _)
end Basis

section CombinatorialLemmas
/-- Inversion count of a subset `S ⊆ Fin b`: pairs `i < j` with `i ∉ S` and `j ∈ S`. -/
@[expose] def subsetInv {b : ℕ} (S : Finset (Fin b)) : ℕ :=
  ((univ : Finset (Fin b × Fin b)).filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card

private theorem subsetInv_succ_aux {b : ℕ} (T : Finset (Fin b))
    (P : Fin (b + 1) × Fin (b + 1) → Prop) [DecidablePred P]
    (h : ∀ p : Fin (b + 1) × Fin (b + 1), P p ↔ p.1 ≠ 0 ∧
      ∃ q : Fin b × Fin b, q.1 < q.2 ∧ q.1 ∉ T ∧ q.2 ∈ T ∧ p = (q.1.succ, q.2.succ)) :
    (univ.filter P).card = subsetInv T :=
  (card_bij (fun q _ ↦ (q.1.succ, q.2.succ))
    (fun q hq ↦ mem_filter.mpr ⟨mem_univ _, (h _).mpr ⟨Fin.succ_ne_zero _, q,
      (mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2.1, (mem_filter.mp hq).2.2.2, rfl⟩⟩)
    (fun _ _ _ _ he ↦ Prod.ext (Fin.succ_injective b (congrArg Prod.fst he))
      (Fin.succ_injective b (congrArg Prod.snd he)))
    (fun p hp ↦ by
      rcases ((h p).mp (mem_filter.mp hp).2).2 with ⟨q, h1, h2, h3, rfl⟩
      exact ⟨q, mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩, rfl⟩)).symm

/-- The $q$-binomial coefficient counts $a$-subsets of $\mathrm{Fin}\,b$ by inversion number. -/
theorem sum_pow_subsetInv_eq_qBinom {R : Type*} [CommRing R] (t : R) (b a : ℕ) :
    ∑ S ∈ (univ : Finset (Fin b)).powersetCard a, t ^ subsetInv S = QAnalogue.qBinom t b a := by
  induction b generalizing a with
  | zero => cases a with
    | zero => simp [subsetInv]
    | succ a =>
      rw [powersetCard_eq_empty.mpr (by simp : (univ : Finset (Fin 0)).card < a + 1), sum_empty,
        QAnalogue.qBinom_eq_zero_of_lt t (Nat.succ_pos a)]
  | succ b ih => cases a with
    | zero => simp [subsetInv]
    | succ a =>
      let f : Fin b ↪ Fin (b + 1) := ⟨Fin.succ, Fin.succ_injective b⟩
      have huniv : (univ : Finset (Fin (b + 1))) = insert 0 (univ.map f) := by
        ext x; cases x using Fin.cases <;> simp [f]
      have h0 : (0 : Fin (b + 1)) ∉ univ.map f := by simp [f]
      rw [huniv, powersetCard_succ_insert h0, sum_union (disjoint_left.mpr fun S h1 h2 ↦ by
          rcases mem_image.mp h2 with ⟨T, _, rfl⟩
          exact h0 ((mem_powersetCard.mp h1).1 (mem_insert_self 0 T))),
        powersetCard_map, powersetCard_map, sum_image (fun S₁ h₁ S₂ h₂ h ↦ by
          rcases mem_map.mp h₁ with ⟨T₁, _, rfl⟩; rcases mem_map.mp h₂ with ⟨T₂, _, rfl⟩
          have he := congrArg (·.erase 0) h
          rwa [erase_insert (by simp [f]), erase_insert (by simp [f])] at he),
        sum_map, sum_map, QAnalogue.qBinom_succ_succ, ← ih (a + 1), ← ih a, mul_sum]
      congr 1
      · refine sum_congr rfl fun T hT ↦ ?_
        rw [← pow_add]; congr 1
        let U := (univ : Finset (Fin (b + 1) × Fin (b + 1))).filter
          fun p ↦ p.1 < p.2 ∧ p.1 ∉ T.map f ∧ p.2 ∈ T.map f
        have h1 : (U.filter fun p ↦ p.1 = 0).card = a + 1 := by
          rw [← (mem_powersetCard.mp hT).2]
          exact (card_bij (fun j _ ↦ (0, j.succ))
            (fun j hj ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Fin.succ_pos j,
              by simp [f], mem_map_of_mem f hj⟩, rfl⟩)
            (fun _ _ _ _ h ↦ Fin.succ_injective b (congrArg Prod.snd h))
            (fun p hp ↦ by
              rcases mem_map.mp (mem_filter.mp (mem_filter.mp hp).1).2.2.2 with ⟨j, hj, hje⟩
              exact ⟨j, hj, Prod.ext (mem_filter.mp hp).2.symm hje⟩)).symm
        have h2 : (U.filter fun p ↦ ¬p.1 = 0).card = subsetInv T := by
          rw [filter_filter]
          exact subsetInv_succ_aux T _ fun ⟨i, j⟩ ↦ by
            cases i using Fin.cases <;> cases j using Fin.cases <;>
              simp [f, Fin.succ_lt_succ_iff, (Fin.succ_injective b).eq_iff, Fin.succ_ne_zero,
                (Fin.succ_ne_zero _).symm]
        change U.card = a + 1 + subsetInv T
        rw [← card_filter_add_card_filter_not (s := U) (fun p ↦ p.1 = 0), h1, h2]
      · refine sum_congr rfl fun T _ ↦ congrArg (t ^ ·) (subsetInv_succ_aux T _ fun ⟨i, j⟩ ↦ by
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp [f, Fin.succ_lt_succ_iff, (Fin.succ_injective b).eq_iff, Fin.succ_ne_zero,
              (Fin.succ_ne_zero _).symm])

private def piAsc {α : Type*} [Fintype α] [LinearOrder α] (E : α → α → Prop) [DecidableRel E]
    (f : α → Bool) : ℕ :=
  (univ.filter fun p : α × α ↦ p.1 < p.2 ∧ E p.1 p.2 ∧ f p.1 = false ∧ f p.2 = true).card

private def piPoly {R α : Type*} [CommRing R] [Fintype α] [LinearOrder α] (E : α → α → Prop)
    [DecidableRel E] (x y t : R) : R :=
  ∑ f : α → Bool, t ^ piAsc E f * x ^ (univ.filter fun a ↦ f a = false).card *
    y ^ (univ.filter fun a ↦ f a = true).card

/-- Proper-interval-graph symmetry: for a proper-interval relation `E` on a finite linear order,
the generating function of `Bool`-colorings weighted by `x^{#false} y^{#true} t^{#asc}` is
symmetric in `x` and `y`. -/
theorem properInterval_symm {R α : Type*} [CommRing R] [Fintype α] [LinearOrder α]
    (E : α → α → Prop) [DecidableRel E]
    (hE : ∀ i j l, i < j → j < l → E i l → E i j ∧ E j l) (x y t : R) :
    ∑ f : α → Bool, t ^ (univ.filter fun p : α × α ↦
        p.1 < p.2 ∧ E p.1 p.2 ∧ f p.1 = false ∧ f p.2 = true).card *
        x ^ (univ.filter fun a ↦ f a = false).card * y ^ (univ.filter fun a ↦ f a = true).card =
      ∑ f : α → Bool, t ^ (univ.filter fun p : α × α ↦
        p.1 < p.2 ∧ E p.1 p.2 ∧ f p.1 = false ∧ f p.2 = true).card *
        y ^ (univ.filter fun a ↦ f a = false).card * x ^ (univ.filter fun a ↦ f a = true).card := by
  classical
  change piPoly E x y t = piPoly E y x t
  induction hm : (univ.filter fun p : α × α ↦ p.1 < p.2 ∧ E p.1 p.2).card using
      Nat.strong_induction_on generalizing α with
  | _ m ih =>
    let S := univ.filter fun p : α × α ↦ p.1 < p.2 ∧ E p.1 p.2
    by_cases hS : S.Nonempty
    · obtain ⟨⟨u, v⟩, hp₀S, hp₀max⟩ := Finset.exists_max_image S
        (fun p ↦ (univ.filter fun w : α ↦ p.1 < w ∧ w < p.2).card) hS
      rcases (mem_filter.mp hp₀S).2 with ⟨huv, hEuv⟩
      have hmax {a b : α} (hab : a < b) (hEab : E a b) :=
        hp₀max (a, b) (mem_filter.mpr ⟨mem_univ _, hab, hEab⟩)
      have hno_left {w : α} (hw : w < u) : ¬E w v := fun hEwv ↦
        not_lt.mpr (hmax (hw.trans huv) hEwv) (card_lt_card ((Finset.ssubset_iff_of_subset
          fun _ hz ↦ mem_filter.mpr ⟨mem_univ _, hw.trans (mem_filter.mp hz).2.1,
            (mem_filter.mp hz).2.2⟩).mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hw, huv⟩, by simp⟩))
      have hno_right {w : α} (hw : v < w) : ¬E u w := fun hEuw ↦
        not_lt.mpr (hmax (huv.trans hw) hEuw) (card_lt_card ((Finset.ssubset_iff_of_subset
          fun _ hz ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1,
            (mem_filter.mp hz).2.2.trans hw⟩).mpr ⟨v, mem_filter.mpr ⟨mem_univ _, huv, hw⟩,
              by simp⟩))
      let E' : α → α → Prop := fun i j ↦ E i j ∧ ¬(i = u ∧ j = v)
      have hE' : ∀ i j l, i < j → j < l → E' i l → E' i j ∧ E' j l := fun i j l hij hjl h ↦
        ⟨⟨(hE i j l hij hjl h.1).1, fun ⟨h1, h2⟩ ↦ hno_right (h2 ▸ hjl) (h1 ▸ h.1)⟩,
          ⟨(hE i j l hij hjl h.1).2, fun ⟨h1, h2⟩ ↦ hno_left (h1 ▸ hij) (h2 ▸ h.1)⟩⟩
      have hS'_card : (univ.filter fun p : α × α ↦ p.1 < p.2 ∧ E' p.1 p.2).card < m := by
        rw [← hm]; exact card_lt_card ((Finset.ssubset_iff_of_subset fun _ hp ↦ mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1⟩).mpr
          ⟨(u, v), hp₀S, by simp [E']⟩)
      let β := {a : α // a ≠ u ∧ a ≠ v}
      let Eβ : β → β → Prop := fun i j ↦ E i.val j.val
      have hSβ_card : (univ.filter fun p : β × β ↦ p.1 < p.2 ∧ Eβ p.1 p.2).card < m := by
        rw [← hm, ← card_image_of_injective _ (f := fun p : β × β ↦ (p.1.val, p.2.val))
          (fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
            (Subtype.ext (congrArg Prod.snd h)))]
        refine card_lt_card ((Finset.ssubset_iff_of_subset fun _ hq ↦ ?_).mpr ⟨(u, v), hp₀S, ?_⟩)
        · rcases mem_image.mp hq with ⟨p, hp, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2⟩
        · intro h; rcases mem_image.mp h with ⟨p, _, he⟩; exact p.1.property.1
            (congrArg Prod.fst he)
      let k := (univ.filter fun w : α ↦ u < w ∧ w < v).card
      have hdiff (a b : R) : piPoly E a b t - piPoly E' a b t =
          (t - 1) * t ^ k * a * b * piPoly Eβ a b t := by
        have hzero : ∑ f ∈ univ.filter (fun f : α → Bool ↦ ¬(f u = false ∧ f v = true)),
            (t ^ piAsc E f * a ^ (univ.filter fun c ↦ f c = false).card *
              b ^ (univ.filter fun c ↦ f c = true).card -
            t ^ piAsc E' f * a ^ (univ.filter fun c ↦ f c = false).card *
              b ^ (univ.filter fun c ↦ f c = true).card) = 0 :=
          sum_eq_zero fun f hf ↦ by
            have hne := (mem_filter.mp hf).2
            rw [show piAsc E f = piAsc E' f from congrArg Finset.card (by
              ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and, E']
              exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
                  ⟨h1, ⟨h2, fun ⟨hi, hj⟩ ↦ hne ⟨hi ▸ h3, hj ▸ h4⟩⟩, h3, h4⟩,
                fun ⟨h1, ⟨h2, _⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩), sub_self]
        simp only [piPoly]; rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not _
          (fun f : α → Bool ↦ f u = false ∧ f v = true), hzero, add_zero, mul_sum]
        refine sum_bij (fun f _ (c : β) ↦ f c.val) (fun _ _ ↦ by convert mem_univ _)
          (fun f₁ hf₁ f₂ hf₂ h ↦ funext fun c ↦ if hcu : c = u then
            by rw [hcu, (mem_filter.mp hf₁).2.1, (mem_filter.mp hf₂).2.1]
            else if hcv : c = v then by rw [hcv, (mem_filter.mp hf₁).2.2, (mem_filter.mp hf₂).2.2]
            else congrFun h ⟨c, hcu, hcv⟩)
          (fun g _ ↦ ⟨fun c ↦ if hcu : c = u then false else if hcv : c = v then true else
            g ⟨c, hcu, hcv⟩, mem_filter.mpr ⟨mem_univ _, by simp [huv.ne']⟩,
            funext fun c ↦ by simp [c.property.1, c.property.2]⟩)
          (fun f hf ↦ ?_)
        rcases (mem_filter.mp hf).2 with ⟨hfu, hfv⟩
        have hstep1 : piAsc E f = piAsc E' f + 1 := by
          dsimp only [piAsc]; rw [← card_insert_of_notMem (a := (u, v)) (by simp [E'])]; congr 1
          ext ⟨i, j⟩; simp only [mem_filter, mem_univ, true_and, mem_insert, E', Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ if hp : i = u ∧ j = v then Or.inl hp
              else Or.inr ⟨h1, ⟨h2, hp⟩, h3, h4⟩,
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ huv, h1 ▸ h2 ▸ hEuv, h1 ▸ hfu, h2 ▸ hfv⟩)
              fun ⟨h1, ⟨h2, _⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
        have hstep2 : piAsc E' f = k + piAsc Eβ (fun c : β ↦ f c.val) := by
          dsimp only [piAsc]
          rw [← card_filter_add_card_filter_not (fun p : α × α ↦ p.1 = u ∨ p.2 = v)]; congr 1
          · exact (card_bij (fun (w : α) _ ↦ if f w = true then (u, w) else (w, v))
              (fun w hw ↦ by
                rcases (mem_filter.mp hw).2 with ⟨h1, h2⟩; have hmid := hE u w v h1 h2 hEuv
                split_ifs with hfw
                · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1,
                    ⟨hmid.1, fun ⟨_, h⟩ ↦ h2.ne h⟩, hfu, hfw⟩, Or.inl rfl⟩
                · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2,
                    ⟨hmid.2, fun ⟨h, _⟩ ↦ h1.ne' h⟩, Bool.eq_false_iff.mpr hfw, hfv⟩, Or.inr rfl⟩)
              (fun _ hw₁ _ hw₂ h ↦ by
                rcases (mem_filter.mp hw₁).2 with ⟨h1, _⟩; rcases (mem_filter.mp hw₂).2 with ⟨h3, _⟩
                split_ifs at h
                · exact congrArg Prod.snd h
                · exact absurd (congrArg Prod.fst h) h3.ne
                · exact absurd (congrArg Prod.fst h) h1.ne'
                · exact congrArg Prod.fst h)
              (fun ⟨p1, p2⟩ hp ↦ by
                rcases (mem_filter.mp (mem_filter.mp hp).1).2 with ⟨h1, ⟨h2, hne⟩, h3, h4⟩
                rcases (mem_filter.mp hp).2 with rfl | rfl
                · exact ⟨p2, mem_filter.mpr ⟨mem_univ _, h1, lt_of_le_of_ne
                    (not_lt.mp fun hc ↦ hno_right hc h2) fun he ↦ hne ⟨rfl, he⟩⟩, by simp [h4]⟩
                · exact ⟨p1, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne
                    (not_lt.mp fun hc ↦ hno_left hc h2) fun he ↦ hne ⟨he.symm, rfl⟩, h1⟩,
                    by simp [h3]⟩)).symm
          · exact (card_bij (fun p _ ↦ (p.1.val, p.2.val))
              (fun p hp ↦ by
                rcases (mem_filter.mp hp).2 with ⟨h1, h2, h3, h4⟩
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1,
                  ⟨h2, fun ⟨h, _⟩ ↦ p.1.property.1 h⟩, h3, h4⟩, not_or.mpr ⟨p.1.property.1,
                      p.2.property.2⟩⟩)
              (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
                (Subtype.ext (congrArg Prod.snd h)))
              (fun p hp ↦ by
                rcases (mem_filter.mp (mem_filter.mp hp).1).2 with ⟨h1, ⟨h2, _⟩, h3, h4⟩
                rcases not_or.mp (mem_filter.mp hp).2 with ⟨hu1, hv2⟩
                exact ⟨(⟨p.1, hu1, fun h ↦ Bool.noConfusion ((h ▸ h3).symm.trans hfv)⟩,
                  ⟨p.2, fun h ↦ Bool.noConfusion ((h ▸ h4).symm.trans hfu), hv2⟩),
                  mem_filter.mpr ⟨mem_univ _, h1, h2, h3, h4⟩, rfl⟩)).symm
        have hfb_card (b₀ : Bool) (c₀ : α) (hc₀ : f c₀ = b₀)
            (hother : ∀ c : α, f c = b₀ → c ≠ c₀ → c ≠ u ∧ c ≠ v) (hmem : c₀ = u ∨ c₀ = v) :
            (univ.filter fun c : α ↦ f c = b₀).card =
              (univ.filter fun c : β ↦ f c.val = b₀).card + 1 := by
          rw [← card_erase_add_one (mem_filter.mpr ⟨mem_univ c₀, hc₀⟩)]
          exact congrArg (· + 1) (card_bij (fun (c : β) _ ↦ c.val)
            (fun c hc ↦ mem_erase.mpr ⟨fun h ↦ hmem.elim (fun hu ↦ c.property.1 (h.trans hu))
              (fun hv ↦ c.property.2 (h.trans hv)), mem_filter.mpr ⟨mem_univ _,
                  (mem_filter.mp hc).2⟩⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun c hc ↦ ⟨⟨c, hother c (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1⟩,
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_erase.mp hc).2).2⟩, rfl⟩)).symm
        have hfa := hfb_card false u hfu (fun c hc hne ↦
          ⟨hne, fun h ↦ Bool.noConfusion ((h ▸ hc).symm.trans hfv)⟩) (Or.inl rfl)
        have hfb := hfb_card true v hfv (fun c hc hne ↦
          ⟨fun h ↦ Bool.noConfusion ((h ▸ hc).symm.trans hfu), hne⟩) (Or.inr rfl)
        rw [hstep1, hstep2, hfa, hfb, pow_succ, pow_add, pow_succ, pow_succ]; ring
      have h1 := ih _ hS'_card E' hE' rfl
      have h2 := ih _ hSβ_card Eβ (fun i j l hij hjl h ↦ hE i.val j.val l.val hij hjl h) rfl
      rw [sub_eq_iff_eq_add.mp (hdiff x y), sub_eq_iff_eq_add.mp (hdiff y x), h1]
      congr 1; rw [show (t - 1) * t ^ k * y * x = (t - 1) * t ^ k * x * y by ring]
      exact congrArg _ (by convert h2)
    · have h0 (f : α → Bool) : piAsc E f = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
        fun p hp ↦ hS ⟨p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1,
          (mem_filter.mp hp).2.2.1⟩⟩)
      simp only [piPoly, h0, pow_zero, one_mul]
      let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
      exact (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl α) eNot) _).symm.trans
        (sum_congr rfl fun _ _ ↦ by simp [Equiv.arrowCongr_apply, eNot, mul_comm])

end CombinatorialLemmas

end TauCeti
