module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Norm.Transitivity
public import PaperLib.NumberTheory.Polynomial.Voutier.ConfluentVandermonde
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Tactic

/-!
# Laurent–Voutier Master Interpolation Determinant Inequality

This module combines the generalized confluent Vandermonde determinant and Hadamard's inequality
(`PaperLib.NumberTheory.Polynomial.Voutier.ConfluentVandermonde`) with Minkowski's discriminant
lower bound and Fermat's congruence `f(X^p) ≡ f(X)^p (mod p)` to establish the master
interpolation determinant inequality (`interpolation_master_ineq`) used in Voutier's proof
(1996, §§3–4).

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* M. Laurent, *Sur quelques résultats récents de transcendance*, *Astérisque* **198–200** (1991),
  209–230.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberField.Voutier

open scoped Matrix BigOperators Polynomial
open Polynomial

/-! ### Section 1: Fermat Congruence and Number-Field Arithmetic Bounds -/

private lemma zmod_comp_X_pow_eq_pow {p : ℕ} [Fact p.Prime] (q : (ZMod p)[X]) :
    q.comp (X ^ p) = q ^ p := by
  induction q using Polynomial.induction_on' with
  | add r s ihr ihs =>
    rw [Polynomial.add_comp, ihr, ihs, add_pow_char]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ZMod.pow_card,
      ← pow_mul, mul_comm p n, pow_mul]

private lemma exists_comp_X_pow_sub_pow_eq_C_mul (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    ∃ g : ℤ[X], f.comp (X ^ p) - f ^ p = C (p : ℤ) * g := by
  have hfact : Fact p.Prime := ⟨hp⟩
  set h := f.comp (X ^ p) - f ^ p
  have hmap0 : h.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [h, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [@zmod_comp_X_pow_eq_pow p hfact (f.map (Int.castRingHom (ZMod p))), sub_self]
  have hdvd : ∀ k : ℕ, (p : ℤ) ∣ h.coeff k := by
    intro k
    have hk : ((h.coeff k : ℤ) : ZMod p) = 0 := by
      have := congrArg (fun q => q.coeff k) hmap0
      simpa [Polynomial.coeff_map] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (h.coeff k) p).mp hk
  choose c hc using hdvd
  refine ⟨∑ k ∈ Finset.range (h.natDegree + 1), C (c k) * X ^ k, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul]
  have hcoeff_sum : (∑ j ∈ Finset.range (h.natDegree + 1), C (c j) * X ^ j).coeff k =
      ∑ j ∈ Finset.range (h.natDegree + 1), (C (c j) * X ^ j).coeff k := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
  rw [hcoeff_sum]
  by_cases hk : k < h.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp [hc k]
    · intro j _ hjk
      simp [hjk.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · have h0 : h.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    have hsum0 : ∑ j ∈ Finset.range (h.natDegree + 1), (C (c j) * X ^ j).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < h.natDegree + 1 := Finset.mem_range.mp hj
      have hne : k ≠ j := by omega
      simp [hne]
    rw [hsum0, mul_zero]

private lemma isIntegral_aeval_int {R : Type*} [CommRing R] {x : R}
    (hx : IsIntegral ℤ x) (g : ℤ[X]) : IsIntegral ℤ (Polynomial.aeval x g) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add]
    exact ihp.add ihq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact isIntegral_algebraMap.mul (hx.pow n)

private lemma nrComplexPlaces_two_mul_le (K : Type*) [Field K] [NumberField K] :
    2 * NumberField.InfinitePlace.nrComplexPlaces K ≤ Module.finrank ℚ K := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  omega

private lemma abs_discr_ge_simple (K : Type*) [Field K] [NumberField K] :
    ((Module.finrank ℚ K : ℝ) ^ (2 * Module.finrank ℚ K)) /
      ((4 / Real.pi) ^ (Module.finrank ℚ K) * ((Module.finrank ℚ K).factorial : ℝ) ^ 2) ≤
      |(NumberField.discr K : ℝ)| := by
  have h1 := NumberField.abs_discr_ge' K
  have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have h4pi : 1 ≤ 4 / Real.pi := (one_le_div Real.pi_pos).mpr hpi.le
  have hle : (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) ≤
      (4 / Real.pi) ^ (Module.finrank ℚ K) :=
    pow_le_pow_right₀ h4pi (nrComplexPlaces_two_mul_le K)
  have hden_pos :
      0 < (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
        ((Module.finrank ℚ K).factorial : ℝ) ^ 2 := by positivity
  have hstep :
      ((Module.finrank ℚ K : ℝ) ^ (2 * Module.finrank ℚ K)) /
        ((4 / Real.pi) ^ (Module.finrank ℚ K) * ((Module.finrank ℚ K).factorial : ℝ) ^ 2) ≤
      ((Module.finrank ℚ K : ℝ) ^ (2 * Module.finrank ℚ K)) /
        ((4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) *
          ((Module.finrank ℚ K).factorial : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hcast : ((|NumberField.discr K| : ℤ) : ℝ) = |(NumberField.discr K : ℝ)| := by
    push_cast; rfl
  exact hstep.trans (hcast ▸ h1)

private lemma intermediateField_eq_top_of_finrank_eq
    (K : Type*) [Field K] [NumberField K] (L : IntermediateField ℚ K)
    (h : Module.finrank ℚ L = Module.finrank ℚ K) : L = ⊤ := by
  apply IntermediateField.toSubalgebra_injective
  apply Subalgebra.toSubmodule_injective
  exact Submodule.eq_top_of_finrank_eq h

private lemma minpoly_map_eq_prod_embeddings
    (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (hd : Module.finrank ℚ K = d)
    (e : Fin d ≃ (K →ₐ[ℚ] ℂ))
    {β : K} (hβ_deg : (minpoly ℚ β).natDegree = d) :
    (minpoly ℚ β).map (algebraMap ℚ ℂ) = ∏ i : Fin d, (X - C (e i β)) := by
  have hβ_int : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  set L := IntermediateField.adjoin ℚ ({β} : Set K)
  have hL_fin : Module.finrank ℚ L = d := by
    rw [IntermediateField.adjoin.finrank hβ_int, hβ_deg]
  have hL_top : L = ⊤ := intermediateField_eq_top_of_finrank_eq K L (hL_fin.trans hd.symm)
  let eL : L ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ K := (IntermediateField.adjoin.powerBasis hβ_int).map eL
  have hpb_gen : pb.gen = β := by
    simp [pb, eL, IntermediateField.adjoin.powerBasis_gen]
  have hβ_gen : ∀ σ₁ σ₂ : K →ₐ[ℚ] ℂ, σ₁ β = σ₂ β → σ₁ = σ₂ := fun σ₁ σ₂ hσ =>
    pb.algHom_ext (by simpa [hpb_gen] using hσ)
  have hinj : Function.Injective (fun i : Fin d => e i β) := by
    intro i j hij
    exact e.injective (hβ_gen (e i) (e j) hij)
  set p := (minpoly ℚ β).map (algebraMap ℚ ℂ)
  have hp_mon : p.Monic := (minpoly.monic hβ_int).map _
  have hp_deg : p.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hβ_deg]
  have hp_ne : p ≠ 0 := hp_mon.ne_zero
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_card : p.roots.card = d := by
    rw [hp_splits.natDegree_eq_card_roots.symm, hp_deg]
  have hmem_root : ∀ i : Fin d, e i β ∈ p.roots := by
    intro i
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set S : Finset ℂ := Finset.univ.image (fun i : Fin d => e i β)
  have hS_le : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨i, _, rfl⟩
    exact hmem_root i
  have hS_card : S.val.card = d := by
    change S.card = d
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hroots_eq : p.roots = S.val :=
    (Multiset.eq_of_le_of_card_le hS_le (by rw [hp_card, hS_card])).symm
  have hp_prod := hp_splits.eq_prod_roots
  rw [hp_mon.leadingCoeff, map_one, one_mul, hroots_eq] at hp_prod
  rw [hp_prod]
  change ∏ z ∈ S, (X - C z) = ∏ i : Fin d, (X - C (e i β))
  exact Finset.prod_image (fun i _ j _ hij => hinj hij)

private lemma abs_discr_le_prod_sub_sq
    (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (hd : Module.finrank ℚ K = d)
    (e : Fin d ≃ (K →ₐ[ℚ] ℂ))
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_deg : (minpoly ℚ β).natDegree = d) :
    |(NumberField.discr K : ℝ)| ≤
      ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), ‖e j β - e i β‖ ^ 2 := by
  have hβ_q : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  set L := IntermediateField.adjoin ℚ ({β} : Set K)
  have hL_fin : Module.finrank ℚ L = d := by
    rw [IntermediateField.adjoin.finrank hβ_q, hβ_deg]
  have hL_top : L = ⊤ := intermediateField_eq_top_of_finrank_eq K L (hL_fin.trans hd.symm)
  let eL : L ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ K := (IntermediateField.adjoin.powerBasis hβ_q).map eL
  have hpb_gen : pb.gen = β := by
    simp [pb, eL, IntermediateField.adjoin.powerBasis_gen]
  have hpb_dim : pb.dim = d := by
    simp [pb, IntermediateField.adjoin.powerBasis_dim, hβ_deg]
  let bO := NumberField.RingOfIntegers.basis K
  let bK := bO.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) =
      pb.dim := by
    rw [← Module.finrank_eq_card_basis bK, hd, hpb_dim]
  let eqIdx : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) ≃ Fin pb.dim :=
    Fintype.equivFinOfCardEq hcard_idx
  let bO' : Module.Basis (Fin pb.dim) ℤ (NumberField.RingOfIntegers K) := bO.reindex eqIdx
  let bK' : Module.Basis (Fin pb.dim) ℚ K := bK.reindex eqIdx
  have hdiscr_bK' : Algebra.discr ℚ bK' = (NumberField.discr K : ℚ) := by
    have h1 : Algebra.discr ℚ bK' = Algebra.discr ℚ bK := by
      rw [Module.Basis.coe_reindex]
      exact Algebra.discr_reindex ℚ bK eqIdx
    rw [h1, Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K bO,
      NumberField.discr_eq_discr K bO]
    rfl
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ :=
    Matrix.of fun i j => bO'.repr ⟨β ^ j.val, hβ_int.pow j.val⟩ i
  let PQ : Matrix (Fin pb.dim) (Fin pb.dim) ℚ := P.map (algebraMap ℤ ℚ)
  have hvecMul : (pb.basis : Fin pb.dim → K) =
      Matrix.vecMul (bK' : Fin pb.dim → K) (PQ.map (algebraMap ℚ K)) := by
    funext j
    rw [pb.basis_eq_pow, hpb_gen, Matrix.vecMul]
    have hsumO : ∑ i : Fin pb.dim, (P i j) • bO' i = ⟨β ^ j.val, hβ_int.pow j.val⟩ := by
      simpa [P] using bO'.sum_repr ⟨β ^ j.val, hβ_int.pow j.val⟩
    have hmap := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hsumO
    rw [map_sum] at hmap
    have hmap' : ∑ i : Fin pb.dim, (algebraMap (NumberField.RingOfIntegers K) K) (P i j • bO' i) =
        β ^ j.val := hmap
    change β ^ j.val = ∑ i : Fin pb.dim, bK' i * (algebraMap ℚ K (algebraMap ℤ ℚ (P i j)))
    rw [← hmap']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbKi : bK' i = algebraMap (NumberField.RingOfIntegers K) K (bO' i) := by
      simp [bK', bO', bK, Module.Basis.localizationLocalization_apply]
    rw [hbKi, map_zsmul, zsmul_eq_mul, mul_comm]
    simp
  have hPQ_det : PQ.det = (P.det : ℚ) := by
    simpa [PQ] using ((algebraMap ℤ ℚ).map_det P).symm
  have hdiscr_rel : Algebra.discr ℚ pb.basis = ((P.det : ℚ) ^ 2) * (NumberField.discr K : ℚ) := by
    rw [hvecMul, Algebra.discr_of_matrix_vecMul, hdiscr_bK', hPQ_det]
  have hdiscr_ne : Algebra.discr ℚ pb.basis ≠ 0 :=
    Algebra.discr_not_zero_of_basis ℚ pb.basis
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_pow two_ne_zero, zero_mul] at hdiscr_rel
    exact hdiscr_ne hdiscr_rel
  have hPdet_ge : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hPdet_ne
    have habsr : (1 : ℝ) ≤ |(P.det : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (P.det : ℝ)]
  let e_pb : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := (finCongr hpb_dim).trans e
  have hprod_eq := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e_pb
  have hnorm_eq :
      |(Algebra.discr ℚ pb.basis : ℝ)| =
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j), ‖e j β - e i β‖ ^ 2 := by
    have h1 : |(Algebra.discr ℚ pb.basis : ℝ)| =
        ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ pb.basis)‖ := by
      rw [show (algebraMap ℚ ℂ) (Algebra.discr ℚ pb.basis) =
        ((Algebra.discr ℚ pb.basis : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hprod_eq, norm_prod]
    rw [← Equiv.prod_comp (finCongr hpb_dim).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_bij (fun j _ => finCongr hpb_dim j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ioi] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.mpr (by simpa [finCongr_apply] using Fin.lt_def.mp hj)
    · intro j₁ _ j₂ _ h; exact (finCongr hpb_dim).injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(finCongr hpb_dim).symm j, ?_, by simp⟩
      simp only [Finset.mem_Ioi]
      exact Fin.lt_def.mpr (by simpa [finCongr_apply] using Fin.lt_def.mp hj)
    · intro j _
      simp [e_pb, hpb_gen, norm_pow]
  have hdiscr_real : |(Algebra.discr ℚ pb.basis : ℝ)| =
      (P.det : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| := by
    have hq : (Algebra.discr ℚ pb.basis : ℝ) = (P.det : ℝ) ^ 2 * (NumberField.discr K : ℝ) := by
      simpa using congrArg (Rat.cast (K := ℝ)) hdiscr_rel
    rw [hq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  rw [← hnorm_eq, hdiscr_real]
  calc |(NumberField.discr K : ℝ)| = 1 * |(NumberField.discr K : ℝ)| := (one_mul _).symm
    _ ≤ (P.det : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| :=
        mul_le_mul_of_nonneg_right hPdet_ge (abs_nonneg _)

private lemma norm_prod_sub_eq_norm_algebraNorm
    (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (hd : Module.finrank ℚ K = d)
    (e : Fin d ≃ (K →ₐ[ℚ] ℂ))
    {β γ : K} (hβ_deg : (minpoly ℚ β).natDegree = d) :
    ‖∏ i : Fin d, ∏ j : Fin d, (e j γ - e i β)‖ =
      ‖(Algebra.norm ℚ (Polynomial.aeval γ (minpoly ℚ β)) : ℂ)‖ := by
  have hmp := minpoly_map_eq_prod_embeddings K hd e hβ_deg
  have hswap : ∏ i : Fin d, ∏ j : Fin d, (e j γ - e i β) =
      ∏ j : Fin d, ∏ i : Fin d, (e j γ - e i β) := Finset.prod_comm
  rw [hswap]
  have heval : ∀ j : Fin d,
      ∏ i : Fin d, (e j γ - e i β) = e j (Polynomial.aeval γ (minpoly ℚ β)) := by
    intro j
    have h1 := congrArg (Polynomial.eval (e j γ)) hmp
    rw [Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [← h1, Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
  simp_rw [heval]
  rw [Equiv.prod_comp e (fun σ : K →ₐ[ℚ] ℂ => σ (Polynomial.aeval γ (minpoly ℚ β)))]
  rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ (Polynomial.aeval γ (minpoly ℚ β))]
  rfl

private lemma abs_rat_ge_one_of_isIntegral_ne_zero {q : ℚ}
    (hint : IsIntegral ℤ q) (hne : q ≠ 0) : (1 : ℝ) ≤ ‖(q : ℂ)‖ := by
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint
  have hq : q = (n : ℚ) := hn.symm
  have hn_ne : n ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hq; exact hne hq
  have hn_ge : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
  rw [hq, show ((n : ℚ) : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hn_ge

/-! ### Section 2: Row-Norm Cosh Identity and Master Interpolation Inequality -/

private lemma row_sq_eq_sum_cosh {N u : ℕ} {a : ℂ} (ha : a ≠ 0) :
    (∑ j : Fin N,
      ‖(((‖a‖ ^ (-((N : ℝ) - 1) / 2) : ℝ) : ℂ) * a ^ u) *
        ((((rodriguesPoly N u).eval (j.val : ℚ) : ℚ) : ℂ) *
          a ^ ((j.val : ℤ) - (u : ℤ)))‖ ^ 2) =
      ∑ j : Fin N,
        (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
          Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * |Real.log ‖a‖|) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set t := Real.log ‖a‖
  have hterm : ∀ j : Fin N,
      ‖(((‖a‖ ^ (-((N : ℝ) - 1) / 2) : ℝ) : ℂ) * a ^ u) *
        ((((rodriguesPoly N u).eval (j.val : ℚ) : ℚ) : ℂ) *
          a ^ ((j.val : ℤ) - (u : ℤ)))‖ ^ 2 =
        (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
          Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) := by
    intro j
    have hz : a ^ u * a ^ ((j.val : ℤ) - (u : ℤ)) = a ^ j.val := by
      rw [← zpow_natCast a u, ← zpow_add₀ ha, add_sub_cancel, zpow_natCast]
    have hrearr :
        (((‖a‖ ^ (-((N : ℝ) - 1) / 2) : ℝ) : ℂ) * a ^ u) *
          ((((rodriguesPoly N u).eval (j.val : ℚ) : ℚ) : ℂ) *
            a ^ ((j.val : ℤ) - (u : ℤ))) =
          ((‖a‖ ^ (-((N : ℝ) - 1) / 2) : ℝ) : ℂ) *
            (((rodriguesPoly N u).eval (j.val : ℚ) : ℚ) : ℂ) * a ^ j.val := by
      rw [← hz]; ring
    rw [hrearr, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _),
      show (((rodriguesPoly N u).eval (j.val : ℚ) : ℚ) : ℂ) =
        ((Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    have hexp :
        (‖a‖ ^ (-((N : ℝ) - 1) / 2)) ^ 2 * (‖a‖ ^ j.val) ^ 2 =
          Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) := by
      rw [← Real.rpow_natCast (‖a‖ ^ _) 2, ← Real.rpow_mul ha_pos.le,
        ← pow_mul, ← Real.rpow_natCast ‖a‖ (j.val * 2), ← Real.rpow_add ha_pos,
        Real.rpow_def_of_pos ha_pos]
      congr 1; simp only [t]; push_cast; ring
    calc (‖a‖ ^ (-((N : ℝ) - 1) / 2)) ^ 2 *
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 * (‖a‖ ^ j.val) ^ 2
        = (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            ((‖a‖ ^ (-((N : ℝ) - 1) / 2)) ^ 2 * (‖a‖ ^ j.val) ^ 2) := by ring
      _ = (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) := by rw [hexp]
  simp_rw [hterm]
  have hrev_sum :
      ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) =
        ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.exp (-((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjlt : j.val < N := j.isLt
    have hrev_val : ((Fin.revPerm j).val : ℚ) = (N : ℚ) - 1 - (j.val : ℚ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : j.val + 1 ≤ N), Nat.cast_add, Nat.cast_one]; ring
    have hQsq :
        (Rat.cast ((rodriguesPoly N u).eval ((Fin.revPerm j).val : ℚ)) : ℝ) ^ 2 =
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 := by
      rw [hrev_val, rodriguesPoly_symm]
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm u 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have hlin : (2 * ((Fin.revPerm j).val : ℝ) - ((N : ℝ) - 1)) * t =
        -((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (by omega : j.val + 1 ≤ N), Nat.cast_add, Nat.cast_one]; ring
    rw [hQsq, hlin]
  have h2 :
      2 * ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) =
        2 * ∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * |t|) := by
    have hadd :
        2 * ∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) =
          (∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.exp ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t)) +
          (∑ j : Fin N,
            (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.exp (-((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t))) := by
      rw [← hrev_sum]; ring
    rw [hadd, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcabs : Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * |t|) =
        Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, mul_neg, Real.cosh_neg]
    rw [hcabs, Real.cosh_eq]; ring
  linarith

private lemma mahlerMeasure_eq_prod_max_one
    (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (hd : Module.finrank ℚ K = d) (e : Fin d ≃ (K →ₐ[ℚ] ℂ))
    {β : K} (hβ_int : IsIntegral ℤ β) (hβ_deg : (minpoly ℚ β).natDegree = d) :
    TauCeti.mahlerMeasure β = ∏ i : Fin d, max 1 ‖e i β‖ := by
  have hmon : (TauCeti.primitiveMinpoly β).Monic := by
    rw [TauCeti.primitiveMinpoly_eq_minpoly_int hβ_int]
    exact minpoly.monic hβ_int
  have hmp := minpoly_map_eq_prod_embeddings K hd e hβ_deg
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod β, hmon.leadingCoeff, Int.cast_one, one_mul]
  have hroots : ((minpoly ℚ β).aroots ℂ) = Finset.univ.val.map (fun i : Fin d => e i β) := by
    change ((minpoly ℚ β).map (algebraMap ℚ ℂ)).roots = _
    rw [hmp]
    have hprod_eq : (∏ i : Fin d, (X - C (e i β))) =
        ((Finset.univ.val.map (fun i : Fin d => e i β)).map (fun a : ℂ => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hroots, Multiset.map_map]
  rfl

private lemma interpolation_master_ineq_nf
    (K : Type*) [Field K] [NumberField K] {αK : K} {d : ℕ}
    (hd_eq : Module.finrank ℚ K = d)
    (hdeg : (minpoly ℚ αK).natDegree = d)
    (hd : 2 ≤ d)
    (hord : ¬IsOfFinOrder αK)
    (hmon : (TauCeti.primitiveMinpoly αK).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly αK).coeff 0| = 1)
    (m : ℕ)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (αK ^ p)).natDegree = d) :
    let N := (m + P.card) * d
    ∃ t : Fin d → ℝ,
      (∀ i, 0 ≤ t i) ∧
      (∀ i, t i ≤ Real.log (TauCeti.mahlerMeasure αK)) ∧
      (∑ i, t i = 2 * Real.log (TauCeti.mahlerMeasure αK)) ∧
      ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + P.card) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        (∏ u ∈ Finset.range m,
          ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) *
        (∏ p ∈ P,
          ∏ i : Fin d,
            ∑ j : Fin N,
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) := by
  intro N
  have hα_alg : IsAlgebraic ℚ αK := (Algebra.IsIntegral.isIntegral αK).isAlgebraic
  have hα_ne : αK ≠ 0 := by
    intro h0
    have : (minpoly ℚ αK).natDegree = 1 := by rw [h0, minpoly.zero]; simp
    omega
  have hα_int_z : IsIntegral ℤ αK := by
    refine ⟨TauCeti.primitiveMinpoly αK, hmon, ?_⟩
    simpa [Polynomial.aeval_def] using TauCeti.aeval_primitiveMinpoly hα_alg
  have hM_gt_one : 1 < TauCeti.mahlerMeasure αK := by
    have hge := TauCeti.one_le_mahlerMeasure αK
    refine lt_of_le_of_ne hge fun h1 => ?_
    rcases (TauCeti.mahlerMeasure_eq_one_iff hα_alg).mp h1.symm with h0 | ⟨n, hn, hpow⟩
    · exact hα_ne h0
    · exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hlogM_pos : 0 < Real.log (TauCeti.mahlerMeasure αK) := Real.log_pos hM_gt_one
  -- Enumerate the `d` complex embeddings `K →ₐ[ℚ] ℂ`
  have hcard_emb : Fintype.card (K →ₐ[ℚ] ℂ) = d := by
    have h1 : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := NumberField.Embeddings.card K ℂ
    let eqAlgRing : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
      { toFun := AlgHom.toRingHom
        invFun := RingHom.toRatAlgHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eqAlgRing, h1, hd_eq]
  let e : Fin d ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hcard_emb).symm
  -- Basic root facts for `αK`
  have hmp_α : (minpoly ℚ αK).map (algebraMap ℚ ℂ) = ∏ i : Fin d, (X - C (e i αK)) :=
    minpoly_map_eq_prod_embeddings K hd_eq e hdeg
  have hprim_eq : (TauCeti.primitiveMinpoly αK).map (algebraMap ℤ ℚ) = minpoly ℚ αK := by
    have h1 := TauCeti.map_primitiveMinpoly hα_alg
    rw [hmon.leadingCoeff, Int.cast_one, map_one, one_mul] at h1
    exact h1
  have hprod_norm_eq_one : ∏ i : Fin d, ‖e i αK‖ = 1 := by
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) hmp_α
    rw [Polynomial.eval_prod] at h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at h0
    have hlhs : ((minpoly ℚ αK).map (algebraMap ℚ ℂ)).eval 0 =
        (((TauCeti.primitiveMinpoly αK).coeff 0 : ℤ) : ℂ) := by
      rw [← hprim_eq, Polynomial.map_map, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map]
      simp
    rw [hlhs] at h0
    have hnorm := congrArg norm h0
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
      show (((TauCeti.primitiveMinpoly αK).coeff 0 : ℤ) : ℂ) =
        (((TauCeti.primitiveMinpoly αK).coeff 0 : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hc0r : |((TauCeti.primitiveMinpoly αK).coeff 0 : ℝ)| = 1 := by exact_mod_cast hc0
    exact hnorm.symm.trans hc0r
  have he_ne : ∀ i : Fin d, e i αK ≠ 0 := fun i => by
    intro h0
    have : ∏ j : Fin d, ‖e j αK‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
    linarith [hprod_norm_eq_one]
  -- Mahler measure product formula for `αK` and `αK ^ p`
  have hM_prod : TauCeti.mahlerMeasure αK = ∏ i : Fin d, max 1 ‖e i αK‖ :=
    mahlerMeasure_eq_prod_max_one K hd_eq e hα_int_z hdeg
  have hM_pow : ∀ p ∈ P, TauCeti.mahlerMeasure (αK ^ p) = (TauCeti.mahlerMeasure αK) ^ p := by
    intro p hp
    rw [mahlerMeasure_eq_prod_max_one K hd_eq e (hα_int_z.pow p) (hP_deg p hp), hM_prod,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, norm_pow]
    rcases le_or_gt 1 ‖e i αK‖ with hge | hlt
    · rw [max_eq_right hge, max_eq_right (one_le_pow₀ hge)]
    · rw [max_eq_left hlt.le, one_pow,
        max_eq_left (pow_le_one₀ (norm_nonneg _) hlt.le)]
  -- Define `t i = |Real.log ‖e i αK‖|` and establish its 3 properties
  let t : Fin d → ℝ := fun i => |Real.log ‖e i αK‖|
  have ht0 : ∀ i, 0 ≤ t i := fun i => abs_nonneg _
  have hsum_log : ∑ i : Fin d, Real.log ‖e i αK‖ = 0 := by
    rw [← Real.log_prod (fun i _ => (norm_pos_iff.mpr (he_ne i)).ne'), hprod_norm_eq_one,
      Real.log_one]
  have hsum_pos : ∑ i : Fin d, max 0 (Real.log ‖e i αK‖) = Real.log (TauCeti.mahlerMeasure αK) := by
    rw [hM_prod, Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_or_gt 1 ‖e i αK‖ with hge | hlt
    · rw [max_eq_right hge, max_eq_right (Real.log_nonneg hge)]
    · rw [max_eq_left hlt.le, Real.log_one,
        max_eq_left (Real.log_nonpos (norm_pos_iff.mpr (he_ne i)).le hlt.le)]
  have htsum : ∑ i : Fin d, t i = 2 * Real.log (TauCeti.mahlerMeasure αK) := by
    have hpt : ∀ x : ℝ, |x| = 2 * max 0 x - x := fun x => by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx, max_eq_right hx]; ring
      · rw [abs_of_neg hx, max_eq_left hx.le]; ring
    simp only [t, hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pos, hsum_log, sub_zero]
  have htL : ∀ i : Fin d, t i ≤ Real.log (TauCeti.mahlerMeasure αK) := by
    intro i
    rcases le_or_gt 0 (Real.log ‖e i αK‖) with hge | hlt
    · rw [show t i = Real.log ‖e i αK‖ from abs_of_nonneg hge, ← hsum_pos]
      calc Real.log ‖e i αK‖ = max (0 : ℝ) (Real.log ‖e i αK‖) := (max_eq_right hge).symm
        _ ≤ ∑ j : Fin d, max (0 : ℝ) (Real.log ‖e j αK‖) :=
            Finset.single_le_sum (f := fun j : Fin d => max (0 : ℝ) (Real.log ‖e j αK‖))
              (fun j _ => le_max_left 0 _) (Finset.mem_univ i)
    · have hsum_neg : ∑ j : Fin d, max (0 : ℝ) (-Real.log ‖e j αK‖) =
          Real.log (TauCeti.mahlerMeasure αK) := by
        have hpt2 : ∀ x : ℝ, max (0 : ℝ) (-x) = max 0 x - x := fun x => by
          rcases le_or_gt 0 x with hx | hx
          · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hx.le, max_eq_right (by linarith)]; ring
        simp_rw [hpt2]
        rw [Finset.sum_sub_distrib, hsum_pos, hsum_log, sub_zero]
      rw [show t i = -Real.log ‖e i αK‖ from abs_of_neg hlt, ← hsum_neg]
      calc -Real.log ‖e i αK‖
          = max (0 : ℝ) (-Real.log ‖e i αK‖) := (max_eq_right (by linarith)).symm
        _ ≤ ∑ j : Fin d, max (0 : ℝ) (-Real.log ‖e j αK‖) :=
            Finset.single_le_sum (f := fun j : Fin d => max (0 : ℝ) (-Real.log ‖e j αK‖))
              (fun j _ => le_max_left 0 _) (Finset.mem_univ i)
  refine ⟨t, ht0, htL, htsum, ?_⟩
  -- Build the Voutier block list `L = blockAlpha ++ pList.flatMap blockPrime`
  let pList : List ℕ := P.toList
  have hpList_nd : pList.Nodup := Finset.nodup_toList P
  have hpList_len : pList.length = P.card := Finset.length_toList P
  have hpList_mem : ∀ p, p ∈ pList ↔ p ∈ P := fun p => Finset.mem_toList
  let blockAlpha : List (ℂ × ℕ) := (List.finRange d).map fun i => (e i αK, m)
  let blockPrime : ℕ → List (ℂ × ℕ) := fun p => (List.finRange d).map fun i => (e i (αK ^ p), 1)
  let L : List (ℂ × ℕ) := blockAlpha ++ pList.flatMap blockPrime
  have hL_len : cvLen L = N := by
    simp only [L, blockAlpha, blockPrime, cvLen_append, cvLen_map_const, List.length_finRange,
      cvLen_flatMap]
    simp only [one_mul, List.map_const', List.sum_replicate, smul_eq_mul, hpList_len, N]
    ring
  have hL_ne : ∀ q ∈ L, q.1 ≠ 0 := by
    intro q hq
    simp only [L, List.mem_append, List.mem_flatMap] at hq
    rcases hq with h1 | ⟨p, _, h2⟩
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
      exact he_ne i
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      rw [map_pow]
      exact pow_ne_zero p (he_ne i)
  -- Arithmetic lower bound on `‖cvProd L‖ ^ 2`
  have hcross_alpha_p : ∀ p ∈ P,
      (p : ℝ) ^ d ≤ ‖∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)‖ := by
    intro p hp
    have hpp : p.Prime := hP_prime p hp
    rw [norm_prod_sub_eq_norm_algebraNorm K hd_eq e hdeg]
    obtain ⟨g, hg⟩ := exists_comp_X_pow_sub_pow_eq_C_mul (TauCeti.primitiveMinpoly αK) hpp
    have haeval_eq : Polynomial.aeval (αK ^ p) (minpoly ℚ αK) =
        (p : K) * Polynomial.aeval αK g := by
      have h1 : Polynomial.aeval (αK ^ p) (minpoly ℚ αK) =
          Polynomial.aeval (αK ^ p) (TauCeti.primitiveMinpoly αK) := by
        rw [← hprim_eq, Polynomial.aeval_map_algebraMap]
      have h2 := congrArg (Polynomial.aeval αK) hg
      simp only [map_sub, map_pow, map_mul, Polynomial.aeval_comp, Polynomial.aeval_X,
        map_natCast] at h2
      have hf0 : Polynomial.aeval αK (TauCeti.primitiveMinpoly αK) = 0 :=
        TauCeti.aeval_primitiveMinpoly hα_alg
      rw [hf0, zero_pow hpp.ne_zero, sub_zero] at h2
      exact h1.trans h2
    have haeval_ne : Polynomial.aeval (αK ^ p) (minpoly ℚ αK) ≠ 0 := by
      intro h0
      have hdvd : minpoly ℚ (αK ^ p) ∣ minpoly ℚ αK := minpoly.dvd ℚ (αK ^ p) h0
      have hmp_eq : minpoly ℚ (αK ^ p) = minpoly ℚ αK :=
        (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
          (minpoly.monic (Algebra.IsIntegral.isIntegral (αK ^ p)))
          (minpoly.monic (Algebra.IsIntegral.isIntegral αK))
          hdvd (by rw [hdeg, hP_deg p hp])).symm
      have hM_eq := TauCeti.mahlerMeasure_eq_of_minpoly_eq hmp_eq
      rw [hM_pow p hp] at hM_eq
      have hlog_eq := congrArg Real.log hM_eq
      rw [Real.log_pow] at hlog_eq
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      nlinarith
    have hg_ne : Polynomial.aeval αK g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at haeval_eq; exact haeval_ne haeval_eq
    have hg_int : IsIntegral ℤ (Polynomial.aeval αK g) := isIntegral_aeval_int hα_int_z g
    have hnorm_g_int : IsIntegral ℤ (Algebra.norm ℚ (Polynomial.aeval αK g)) :=
      Algebra.isIntegral_norm ℚ hg_int
    have hnorm_g_ne : Algebra.norm ℚ (Polynomial.aeval αK g) ≠ 0 :=
      (Algebra.norm_ne_zero_iff).mpr hg_ne
    have hnorm_g_ge : (1 : ℝ) ≤ ‖(Algebra.norm ℚ (Polynomial.aeval αK g) : ℂ)‖ :=
      abs_rat_ge_one_of_isIntegral_ne_zero hnorm_g_int hnorm_g_ne
    have hnorm_p : Algebra.norm ℚ ((p : K)) = (p : ℚ) ^ d := by
      have h1 : (p : K) = algebraMap ℚ K (p : ℚ) := by simp
      rw [h1, Algebra.norm_algebraMap, hd_eq]
    rw [haeval_eq, map_mul, hnorm_p, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      norm_mul, norm_pow, Complex.norm_natCast]
    calc (p : ℝ) ^ d = (p : ℝ) ^ d * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ d * ‖(Algebra.norm ℚ (Polynomial.aeval αK g) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hnorm_g_ge (by positivity)
  have hcross_pq : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (1 : ℝ) ≤ ‖∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ q) - e i (αK ^ p))‖ := by
    intro p hp q hq hpq
    rw [norm_prod_sub_eq_norm_algebraNorm K hd_eq e (hP_deg p hp)]
    have hαp_int : IsIntegral ℤ (αK ^ p) := hα_int_z.pow p
    have hαq_int : IsIntegral ℤ (αK ^ q) := hα_int_z.pow q
    have hmp_p_eq : (TauCeti.primitiveMinpoly (αK ^ p)).map (algebraMap ℤ ℚ) =
        minpoly ℚ (αK ^ p) := by
      have h1 := TauCeti.map_primitiveMinpoly (Algebra.IsIntegral.isIntegral (αK ^ p)).isAlgebraic
      have hmon_p : (TauCeti.primitiveMinpoly (αK ^ p)).Monic := by
        rw [TauCeti.primitiveMinpoly_eq_minpoly_int hαp_int]
        exact minpoly.monic hαp_int
      rw [hmon_p.leadingCoeff, Int.cast_one, map_one, one_mul] at h1
      exact h1
    have haeval_int : IsIntegral ℤ (Polynomial.aeval (αK ^ q) (minpoly ℚ (αK ^ p))) := by
      rw [← hmp_p_eq, Polynomial.aeval_map_algebraMap]
      exact isIntegral_aeval_int hαq_int _
    have haeval_ne : Polynomial.aeval (αK ^ q) (minpoly ℚ (αK ^ p)) ≠ 0 := by
      intro h0
      have hdvd : minpoly ℚ (αK ^ q) ∣ minpoly ℚ (αK ^ p) := minpoly.dvd ℚ (αK ^ q) h0
      have hmp_eq : minpoly ℚ (αK ^ q) = minpoly ℚ (αK ^ p) :=
        (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
          (minpoly.monic (Algebra.IsIntegral.isIntegral (αK ^ q)))
          (minpoly.monic (Algebra.IsIntegral.isIntegral (αK ^ p)))
          hdvd (by rw [hP_deg p hp, hP_deg q hq])).symm
      have hM_eq := TauCeti.mahlerMeasure_eq_of_minpoly_eq hmp_eq
      rw [hM_pow q hq, hM_pow p hp] at hM_eq
      have hlog_eq := congrArg Real.log hM_eq
      rw [Real.log_pow, Real.log_pow] at hlog_eq
      have hpq_r : (q : ℝ) = (p : ℝ) := mul_right_cancel₀ hlogM_pos.ne' hlog_eq
      exact hpq (Nat.cast_injective hpq_r.symm)
    exact abs_rat_ge_one_of_isIntegral_ne_zero (Algebra.isIntegral_norm ℚ haeval_int)
      ((Algebra.norm_ne_zero_iff).mpr haeval_ne)
  -- Combine all 4 pieces to lower-bound `‖cvProd L‖ ^ 2`
  have hdiscr_K_lb :
      (d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2) ≤
        |(NumberField.discr K : ℝ)| := by
    have h := abs_discr_ge_simple K
    rwa [hd_eq] at h
  have hcv_lb :
      |(NumberField.discr K : ℝ)| ^ (m ^ 2 + P.card) * (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        ‖cvProd L‖ ^ 2 := by
    rw [show L = blockAlpha ++ pList.flatMap blockPrime from rfl, cvProd_append,
      norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 : |(NumberField.discr K : ℝ)| ^ (m ^ 2) ≤ ‖cvProd blockAlpha‖ ^ 2 := by
      have hdiscr := abs_discr_le_prod_sub_sq K hd_eq e hα_int_z hdeg
      have hsq : ‖cvProd blockAlpha‖ ^ 2 =
          (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
            ‖e j αK - e i αK‖ ^ 2) ^ (m ^ 2) := by
        simp only [blockAlpha, cvProd_finRange_map, norm_pow, norm_prod, ← pow_mul]
        rw [show m * m * 2 = 2 * (m ^ 2) by ring, pow_mul]
        congr 1
        simp only [← Finset.prod_pow]
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiscr (m ^ 2)
    have h2 : |(NumberField.discr K : ℝ)| ^ P.card ≤ ‖cvProd (pList.flatMap blockPrime)‖ ^ 2 := by
      have hcr_list : ∀ p ∈ pList, ∀ q ∈ pList, p ≠ q →
          1 ≤ ‖((blockPrime p).map fun x =>
            ((blockPrime q).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod‖ := by
        intro p hp q hq hpq
        have heq :
            ((blockPrime p).map fun x =>
              ((blockPrime q).map fun y => (y.1 - x.1) ^ (x.2 * y.2)).prod).prod =
              ∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ q) - e i (αK ^ p)) := by
          simp only [blockPrime, List.map_map, Function.comp_def, mul_one, pow_one]
          rw [list_prod_finRange]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [list_prod_finRange]
        rw [heq]
        exact hcross_pq p ((hpList_mem p).mp hp) q ((hpList_mem q).mp hq) hpq
      have hfm := norm_cvProd_flatMap_ge pList blockPrime hcr_list hpList_nd
      have hsq_fm : (pList.map fun p => ‖cvProd (blockPrime p)‖ ^ 2).prod ≤
          ‖cvProd (pList.flatMap blockPrime)‖ ^ 2 := by
        have h1 : (pList.map fun p => ‖cvProd (blockPrime p)‖ ^ 2).prod =
            ((pList.map fun p => ‖cvProd (blockPrime p)‖).prod) ^ 2 := by
          clear hfm hcr_list
          induction pList with
          | nil => simp
          | cons a tl ih => simp [mul_pow, ih]
        rw [h1]
        exact pow_le_pow_left₀ (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact norm_nonneg _) hfm 2
      have hprod_ge : |(NumberField.discr K : ℝ)| ^ P.card ≤
          (pList.map fun p => ‖cvProd (blockPrime p)‖ ^ 2).prod := by
        have hP : (pList.map fun p => ‖cvProd (blockPrime p)‖ ^ 2).prod =
            ∏ p ∈ P, ‖cvProd (blockPrime p)‖ ^ 2 := by
          rw [← List.prod_toFinset _ hpList_nd, Finset.toList_toFinset]
        rw [hP, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
        have hdiscr_p := abs_discr_le_prod_sub_sq K hd_eq e (hα_int_z.pow p) (hP_deg p hp)
        have hsq_p : ‖cvProd (blockPrime p)‖ ^ 2 =
            ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
              ‖e j (αK ^ p) - e i (αK ^ p)‖ ^ 2 := by
          simp only [blockPrime, cvProd_finRange_map, mul_one, pow_one, norm_prod,
            ← Finset.prod_pow]
        rw [hsq_p]
        exact hdiscr_p
      exact hprod_ge.trans hsq_fm
    have h3 : (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        ‖(blockAlpha.map fun a =>
          ((pList.flatMap blockPrime).map fun b => (b.1 - a.1) ^ (a.2 * b.2)).prod).prod‖ ^ 2 := by
      have hfac :
          (blockAlpha.map fun a =>
            ((pList.flatMap blockPrime).map fun b => (b.1 - a.1) ^ (a.2 * b.2)).prod).prod =
            (pList.map fun p =>
              (∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)) ^ m).prod := by
        have hstep : ∀ ps : List ℕ,
            (blockAlpha.map fun a =>
              ((ps.flatMap blockPrime).map fun b => (b.1 - a.1) ^ (a.2 * b.2)).prod).prod =
              (ps.map fun p =>
                (∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)) ^ m).prod := by
          intro ps
          induction ps with
          | nil =>
            simp only [List.flatMap_nil, List.map_nil, List.prod_nil]
            exact by simp
          | cons p ps ihp =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
              List.prod_cons, ← ihp]
            have hsplit : ∀ A : List (ℂ × ℕ), ∀ f g : ℂ × ℕ → ℂ,
                (A.map fun a => f a * g a).prod = (A.map f).prod * (A.map g).prod := by
              intro A f g
              induction A with
              | nil => simp
              | cons a as iha => simp [iha]; ring
            rw [hsplit]
            congr 1
            simp only [blockAlpha, blockPrime, List.map_map, Function.comp_def, mul_one]
            rw [list_prod_finRange, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [list_prod_finRange, Finset.prod_pow]
        exact hstep pList
      rw [hfac, norm_list_prod_complex, List.map_map]
      have hP : ((pList.map fun p =>
          ‖(∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)) ^ m‖).prod) ^ 2 =
          ∏ p ∈ P, ‖∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)‖ ^ (2 * m) := by
        rw [← List.prod_toFinset _ hpList_nd, Finset.toList_toFinset, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [norm_pow, ← pow_mul, mul_comm m 2]
      change ((pList.map fun p =>
          ‖(∏ i : Fin d, ∏ j : Fin d, (e j (αK ^ p) - e i αK)) ^ m‖).prod) ^ 2 ≥ _
      rw [hP]
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
      rw [show 2 * m * d = d * (2 * m) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hcross_alpha_p p hp) (2 * m)
    rw [pow_add]
    calc |(NumberField.discr K : ℝ)| ^ (m ^ 2) * |(NumberField.discr K : ℝ)| ^ P.card *
            ∏ p ∈ P, (p : ℝ) ^ (2 * m * d)
        = (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) * |(NumberField.discr K : ℝ)| ^ (m ^ 2) *
            |(NumberField.discr K : ℝ)| ^ P.card := by ring
      _ ≤ ‖(blockAlpha.map fun a =>
            ((pList.flatMap blockPrime).map fun b => (b.1 - a.1) ^ (a.2 * b.2)).prod).prod‖ ^ 2 *
            ‖cvProd blockAlpha‖ ^ 2 * ‖cvProd (pList.flatMap blockPrime)‖ ^ 2 := by
          have h12 := mul_le_mul h3 h1 (by positivity) (by positivity)
          exact mul_le_mul h12 h2 (by positivity) (by positivity)
  have harith_lb :
      ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + P.card) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤ ‖cvProd L‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hdiscr_K_lb _) (by positivity)).trans hcv_lb
  -- Construct row-scaled Rodrigues matrix `W_scaled` with `‖det W_scaled‖ = ‖cvProd L‖`
  let rowScale : ℂ × ℕ → ℂ := fun p =>
    ((‖p.1‖ ^ (-((cvLen L : ℝ) - 1) / 2) : ℝ) : ℂ) * p.1 ^ p.2
  have hlen_row : (cvRowData L).length = cvLen L := cvRowData_length L
  let W_scaled : Matrix (Fin (cvLen L)) (Fin (cvLen L)) ℂ :=
    Matrix.diagonal (fun i => rowScale ((cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt))) *
      rodriguesCVMat L
  have hprod_scale :
      ∏ i : Fin (cvLen L),
        ‖rowScale ((cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt))‖ = 1 := by
    rw [prod_cvRowData L (fun p => ‖rowScale p‖)]
    simp only [L, List.map_append, List.prod_append]
    have hnorm_sc : ∀ (a : ℂ) (u : ℕ),
        ‖rowScale (a, u)‖ = ‖a‖ ^ (-((cvLen L : ℝ) - 1) / 2) * ‖a‖ ^ u := by
      intro a u
      simp only [rowScale, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg a) _)]
    have hA : (blockAlpha.map fun p => ∏ u ∈ Finset.range p.2, ‖rowScale (p.1, u)‖).prod = 1 := by
      simp only [blockAlpha, List.map_map, Function.comp_def]
      rw [list_prod_finRange, Finset.prod_comm]
      refine Finset.prod_eq_one fun u _ => ?_
      simp_rw [hnorm_sc, Finset.prod_mul_distrib, Finset.prod_pow]
      have hrpow_prod : ∏ i : Fin d, ‖e i αK‖ ^ (-((cvLen L : ℝ) - 1) / 2) =
          (∏ i : Fin d, ‖e i αK‖) ^ (-((cvLen L : ℝ) - 1) / 2) := by
        clear * -
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
      rw [hrpow_prod, hprod_norm_eq_one, Real.one_rpow, one_pow, one_mul]
    have hB : ((pList.flatMap blockPrime).map fun p =>
        ∏ u ∈ Finset.range p.2, ‖rowScale (p.1, u)‖).prod = 1 := by
      rw [List.map_flatMap]
      have hall : ∀ p : ℕ,
          ((blockPrime p).map fun q => ∏ u ∈ Finset.range q.2, ‖rowScale (q.1, u)‖).prod = 1 := by
        intro p
        simp only [blockPrime, List.map_map, Function.comp_def, Finset.range_one,
          Finset.prod_singleton, hnorm_sc, pow_zero, mul_one]
        rw [list_prod_finRange]
        have hrpow_prod : ∏ i : Fin d, ‖e i (αK ^ p)‖ ^ (-((cvLen L : ℝ) - 1) / 2) =
            (∏ i : Fin d, ‖e i (αK ^ p)‖) ^ (-((cvLen L : ℝ) - 1) / 2) := by
          clear * -
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
              Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
        rw [hrpow_prod]
        have hpp : ∏ i : Fin d, ‖e i (αK ^ p)‖ = 1 := by
          have : ∀ i : Fin d, ‖e i (αK ^ p)‖ = ‖e i αK‖ ^ p := fun i => by rw [map_pow, norm_pow]
          simp_rw [this, Finset.prod_pow, hprod_norm_eq_one, one_pow]
        rw [hpp, Real.one_rpow]
      have hps : ∀ ps : List ℕ,
          (ps.flatMap fun p => (blockPrime p).map fun q =>
            ∏ u ∈ Finset.range q.2, ‖rowScale (q.1, u)‖).prod = 1 := by
        intro ps
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.flatMap_cons, List.prod_append, hall p, ih, one_mul]
      exact hps pList
    rw [hA, hB, one_mul]
  -- Apply Hadamard's inequality to `W_scaled`
  have hdet_W : ‖W_scaled.det‖ = ‖cvProd L‖ := by
    simp only [W_scaled, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod, hprod_scale,
      one_mul, det_rodriguesCVMat L hL_ne, det_cvMat]
  have hhad := hadamard_row_sq W_scaled
  rw [hdet_W] at hhad
  -- Evaluate the Hadamard RHS via `prod_cvRowData` and `row_sq_eq_sum_cosh`
  have hrhs_eq :
      (∏ i : Fin (cvLen L), ∑ j : Fin (cvLen L), ‖W_scaled i j‖ ^ 2) =
        (∏ u ∈ Finset.range m,
          ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) *
        (∏ p ∈ P,
          ∏ i : Fin d,
            ∑ j : Fin N,
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) := by
    have hrow_f : ∀ i : Fin (cvLen L),
        (∑ j : Fin (cvLen L), ‖W_scaled i j‖ ^ 2) =
          let p := (cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt)
          ∑ j : Fin (cvLen L),
            (Rat.cast ((rodriguesPoly (cvLen L) p.2).eval (j.val : ℚ)) : ℝ) ^ 2 *
              Real.cosh ((2 * (j.val : ℝ) - ((cvLen L : ℝ) - 1)) * |Real.log ‖p.1‖|) := by
      intro i
      have hp_ne : ((cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt)).1 ≠ 0 :=
        cvRowData_fst_ne_zero L hL_ne _ (List.getElem_mem _)
      have hterm_eq : ∀ j : Fin (cvLen L),
          let p := (cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt)
          ‖W_scaled i j‖ ^ 2 =
            ‖(((‖p.1‖ ^ (-((cvLen L : ℝ) - 1) / 2) : ℝ) : ℂ) * p.1 ^ p.2) *
              ((((rodriguesPoly (cvLen L) p.2).eval (j.val : ℚ) : ℚ) : ℂ) *
                p.1 ^ ((j.val : ℤ) - (p.2 : ℤ)))‖ ^ 2 := by
        intro j
        simp only [W_scaled, Matrix.diagonal_mul, rowScale, rodriguesCVMat_apply]
      simp_rw [hterm_eq]
      exact row_sq_eq_sum_cosh
        (N := cvLen L) (u := ((cvRowData L)[i.val]'(by rw [hlen_row]; exact i.isLt)).2) hp_ne
    simp_rw [hrow_f]
    rw [prod_cvRowData L (fun p =>
      ∑ j : Fin (cvLen L),
        (Rat.cast ((rodriguesPoly (cvLen L) p.2).eval (j.val : ℚ)) : ℝ) ^ 2 *
          Real.cosh ((2 * (j.val : ℝ) - ((cvLen L : ℝ) - 1)) * |Real.log ‖p.1‖|))]
    simp only [L, List.map_append, List.prod_append]
    have hreidx : ∀ (u : ℕ) (x : ℝ),
        (∑ j : Fin (cvLen L),
          (Rat.cast ((rodriguesPoly (cvLen L) u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((cvLen L : ℝ) - 1)) * x)) =
        (∑ j : Fin N,
          (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
            Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * x)) := by
      intro u x
      rw [← Equiv.sum_comp (finCongr hL_len).symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hL_len]
    congr 1
    · simp only [blockAlpha, List.map_map, Function.comp_def]
      rw [list_prod_finRange, Finset.prod_comm]
      refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun i _ => ?_
      exact hreidx u (t i)
    · rw [List.map_flatMap]
      have hflat : ∀ ps : List ℕ,
          (ps.flatMap fun p => (blockPrime p).map fun q =>
            ∏ u ∈ Finset.range q.2,
              ∑ j : Fin (cvLen L),
                (Rat.cast ((rodriguesPoly (cvLen L) u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                  Real.cosh ((2 * (j.val : ℝ) - ((cvLen L : ℝ) - 1)) * |Real.log ‖q.1‖|)).prod =
          (ps.map fun p : ℕ =>
            ∏ i : Fin d,
              ∑ j : Fin N,
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))).prod := by
        intro ps
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, ih]
          congr 1
          simp only [blockPrime, List.map_map, Function.comp_def, Finset.range_one,
            Finset.prod_singleton]
          rw [list_prod_finRange]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hreidx 0 |Real.log ‖e i (αK ^ p)‖|]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [rodriguesPoly_zero, Polynomial.eval_one, Rat.cast_one, one_pow, one_mul,
            map_pow, norm_pow, Real.log_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      rw [hflat pList, ← List.prod_toFinset _ hpList_nd, Finset.toList_toFinset]
  exact harith_lb.trans (hhad.trans hrhs_eq.le)

/-- **Master Laurent–Voutier interpolation determinant inequality**: for any monic algebraic unit
`α` of degree `d ≥ 2` not a root of unity, any `m ≥ 1`, and any finite set `P` of primes
preserving `deg(α^p) = d`, there exist `t_i = |log |α_i|| ≥ 0` with `t_i ≤ log M(α)` and
`∑ t_i = 2 log M(α)` satisfying the Minkowski–Hadamard interpolation determinant inequality. -/
theorem interpolation_master_ineq
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α)
    (hmon : (TauCeti.primitiveMinpoly α).Monic)
    (hc0 : |(TauCeti.primitiveMinpoly α).coeff 0| = 1)
    (m : ℕ) (hm : 1 ≤ m)
    (P : Finset ℕ) (hP_prime : ∀ p ∈ P, Nat.Prime p)
    (hP_deg : ∀ p ∈ P, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) :
    let d := (minpoly ℚ α).natDegree
    let N := (m + P.card) * d
    ∃ t : Fin d → ℝ,
      (∀ i, 0 ≤ t i) ∧
      (∀ i, t i ≤ Real.log (TauCeti.mahlerMeasure α)) ∧
      (∑ i, t i = 2 * Real.log (TauCeti.mahlerMeasure α)) ∧
      ((d : ℝ) ^ (2 * d) / ((4 / Real.pi) ^ d * (d.factorial : ℝ) ^ 2)) ^ (m ^ 2 + P.card) *
        (∏ p ∈ P, (p : ℝ) ^ (2 * m * d)) ≤
        (∏ u ∈ Finset.range m,
          ∏ i : Fin d,
            ∑ j : Fin N,
              (Rat.cast ((rodriguesPoly N u).eval (j.val : ℚ)) : ℝ) ^ 2 *
                Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * t i)) *
        (∏ p ∈ P,
          ∏ i : Fin d,
            ∑ j : Fin N,
              Real.cosh ((2 * (j.val : ℝ) - ((N : ℝ) - 1)) * ((p : ℝ) * t i))) := by
  intro d N
  set K := IntermediateField.adjoin ℚ ({α} : Set F)
  let αK : K := IntermediateField.AdjoinSimple.gen ℚ α
  have hfin : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  let instNF : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hd_eq : Module.finrank ℚ K = d := IntermediateField.adjoin.finrank hα.isIntegral
  have hmp_eq : minpoly ℚ αK = minpoly ℚ α := by
    have hinj : Function.Injective (algebraMap K F) := Subtype.val_injective
    have := minpoly.algHom_eq (K.val) hinj αK
    simpa [αK] using this.symm
  have hdeg : (minpoly ℚ αK).natDegree = d := by rw [hmp_eq]
  have hordK : ¬IsOfFinOrder αK := by
    intro h
    rw [isOfFinOrder_iff_pow_eq_one] at h
    rcases h with ⟨n, hn, hpow⟩
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩)
  have hprim_eq : TauCeti.primitiveMinpoly αK = TauCeti.primitiveMinpoly α :=
    TauCeti.primitiveMinpoly_eq_of_minpoly_eq hmp_eq
  have hM_eq : TauCeti.mahlerMeasure αK = TauCeti.mahlerMeasure α :=
    TauCeti.mahlerMeasure_eq_of_minpoly_eq hmp_eq
  have hP_degK : ∀ p ∈ P, (minpoly ℚ (αK ^ p)).natDegree = d := by
    intro p hp
    have hmp_p : minpoly ℚ (αK ^ p) = minpoly ℚ (α ^ p) := by
      have := minpoly.algHom_eq (K.val) Subtype.val_injective (αK ^ p)
      simpa [αK] using this.symm
    rw [hmp_p, hP_deg p hp]
  have hres := @interpolation_master_ineq_nf K _ instNF αK d hd_eq hdeg hd hordK
    (hprim_eq ▸ hmon) (hprim_eq ▸ hc0) m P hP_prime hP_degK
  simpa only [hM_eq] using (fun _ => hres) hm

end PaperLib.NumberField.Voutier
