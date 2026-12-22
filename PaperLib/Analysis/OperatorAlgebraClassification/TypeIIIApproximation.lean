/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIIDimension
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Type III Projection Universality and Unitary Isometry Approximation

This module proves the fundamental structural properties of separable projection-central
von Neumann algebras satisfying `NoTracialCorner` (purely infinite / Type III):
1. `murrayVonNeumannEquiv_one_of_ne_zero`: every nonzero projection `p ∈ M` satisfies `p ∼_M 1`.
2. `exists_isometry_family_sum_one`: for every `N ≥ 1`, there exist `N` isometries `S_i ∈ M`
   with pairwise orthogonal ranges summing to `1`.
3. `exists_unitary_approx_isometry`: every isometry `V ∈ M` is in the SOT closure of the unitary
   group of `M`.
4. `exists_starAlgHom_approx_ucp`: every u.c.p. map `CStarMatrix (Fin k) (Fin k) ℂ →CP M`
   can be approximated arbitrarily closely on finite operator/vector-pair sets in WOT by a unital
   `$*$-homomorphism` `CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M`.
-/

@[expose] public section

open Filter Topology TauCeti TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace VonNeumannAlgebra

section TypeIIIProjectionUniversality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_norm_le_one {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖(p : H →L[ℂ] H) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : (‖(p : H →L[ℂ] H) x‖ : ℂ) ^ 2 =
        ⟪(p : H →L[ℂ] H) x, (p : H →L[ℂ] H) x⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((p : H →L[ℂ] H) x)).symm
    have h2 : ⟪(p : H →L[ℂ] H) x, (p : H →L[ℂ] H) x⟫_ℂ =
        ⟪x, (p : H →L[ℂ] H) x⟫_ℂ := by
      calc ⟪(p : H →L[ℂ] H) x, (p : H →L[ℂ] H) x⟫_ℂ
          = ⟪x, ContinuousLinearMap.adjoint (p : H →L[ℂ] H) ((p : H →L[ℂ] H) x)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x, ((star p * p : M) : H →L[ℂ] H) x⟫_ℂ := rfl
        _ = ⟪x, (p : H →L[ℂ] H) x⟫_ℂ := by
            rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    have hre : ‖(p : H →L[ℂ] H) x‖ ^ 2 ≤ ‖x‖ * ‖(p : H →L[ℂ] H) x‖ := by
      have hc := congrArg Complex.re (h1.trans h2)
      have hc' : ‖(p : H →L[ℂ] H) x‖ ^ 2 = (⟪x, (p : H →L[ℂ] H) x⟫_ℂ).re := by
        simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hc
      rw [hc']
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm x _)
    nlinarith [norm_nonneg ((p : H →L[ℂ] H) x), norm_nonneg x]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

private lemma isPartialIsometry_norm_le_one {M : VonNeumannAlgebra H} {v : M}
    (hv : IsStarProjection (star v * v)) : ‖v‖ ≤ 1 := by
  have hsq : ‖v‖ ^ 2 ≤ 1 := by
    calc ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := sq ‖v‖
      _ = ‖star v * v‖ := by
          change ‖(v : H →L[ℂ] H)‖ * ‖(v : H →L[ℂ] H)‖ =
            ‖star (v : H →L[ℂ] H) * (v : H →L[ℂ] H)‖
          rw [← CStarRing.norm_star_mul_self]
      _ ≤ 1 := isStarProjection_norm_le_one hv
  nlinarith [norm_nonneg v]

private lemma exists_orthog_copy_seq_under [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ (s : M) (d : ℕ → M),
      IsStarProjection s ∧ s ≠ 0 ∧ StarProjection.ProjLe s p ∧
      (∀ n, IsStarProjection (d n)) ∧
      (∀ i j, i ≠ j → d i * d j = 0) ∧
      (∀ n, StarProjection.ProjLe (d n) p) ∧
      (∀ n, StarProjection.MurrayVonNeumannEquiv s (d n)) := by
  have hpinf : StarProjection.IsInfiniteProjection p :=
    ⟨hp, not_isFiniteProjection_of_ne_zero_noTracialCorner hPC hnt hp hp0⟩
  obtain ⟨_, q, hq, hqp, hpq, hqne⟩ := StarProjection.isInfiniteProjection_iff_exists.mp hpinf
  let s : M := p - q
  have hs : IsStarProjection s := hqp.isStarProjection_sub hq hp
  have hs0 : s ≠ 0 := fun h0 ↦ hqne (sub_eq_zero.mp h0).symm
  have hsp : StarProjection.ProjLe s p := by
    rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hqp.mul_eq]
  have hsq : s * q = 0 := hqp.sub_mul hq hp
  let v : M := hpq.normalizedWitness
  have hv_init : star v * v = p := hpq.star_normalizedWitness_mul_self hp hq
  have hv_fin : v * star v = q := hpq.normalizedWitness_mul_star_self hp hq
  have hv_q : q * v = v := hpq.left_mul_normalizedWitness hq
  have hv_p : v * p = v := hpq.normalizedWitness_mul_right hp
  have hpv : p * v = v := by
    calc p * v = p * (q * v) := by rw [hv_q]
      _ = (p * q) * v := by rw [mul_assoc]
      _ = q * v := by rw [hqp.mul_eq_right hq hp]
      _ = v := hv_q
  let w : ℕ → M := Nat.rec p (fun _ prev ↦ prev * v)
  have hw_init : ∀ n, star (w n) * w n = p := by
    intro n
    induction n with
    | zero =>
      change star p * p = p
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    | succ n ih =>
      change star (w n * v) * (w n * v) = p
      calc star (w n * v) * (w n * v)
          = star v * (star (w n) * w n) * v := by simp only [star_mul, mul_assoc]
        _ = star v * (p * v) := by rw [ih, mul_assoc]
        _ = star v * v := by rw [hpv]
        _ = p := hv_init
  have hwp : ∀ n, w n * p = w n := by
    intro n
    induction n with
    | zero => exact hp.isIdempotentElem.eq
    | succ m _ => change (w m * v) * p = w m * v; rw [mul_assoc, hv_p]
  have hw_fin_proj : ∀ n, IsStarProjection (w n * star (w n)) := fun n ↦ by
    have hle : StarProjection.ProjLe p (star (w n) * w n) :=
      (hw_init n).symm ▸ StarProjection.projLe_refl hp
    have hw_conj := isStarProjection_conj_of_projLe hp hle
    have hwp_star : w n * p * star (w n) = w n * star (w n) := by rw [hwp n]
    simpa only [hwp_star] using hw_conj
  have hw_fin_step : ∀ n,
      StarProjection.ProjLe (w (n + 1) * star (w (n + 1))) (w n * star (w n)) := fun n ↦ by
    change StarProjection.ProjLe ((w n * v) * star (w n * v)) (w n * star (w n))
    have hq' : (w n * v) * star (w n * v) = w n * q * star (w n) := by
      calc (w n * v) * star (w n * v)
          = w n * (v * star v) * star (w n) := by simp only [star_mul, mul_assoc]
        _ = w n * q * star (w n) := by rw [hv_fin]
    rw [hq', StarProjection.projLe_iff]
    calc (w n * q * star (w n)) * (w n * star (w n))
        = w n * q * ((star (w n) * w n) * star (w n)) := by simp only [mul_assoc]
      _ = w n * q * (p * star (w n)) := by rw [hw_init n]
      _ = w n * (q * p) * star (w n) := by simp only [mul_assoc]
      _ = w n * q * star (w n) := by rw [hqp.mul_eq]
  have hw_fin_mono : ∀ {m n : ℕ}, m ≤ n →
      StarProjection.ProjLe (w n * star (w n)) (w m * star (w m)) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => exact StarProjection.projLe_refl (hw_fin_proj (m + 0))
    | succ k ih => exact (hw_fin_step (m + k)).trans ih
  let d : ℕ → M := fun n ↦ w n * s * star (w n)
  have hd_proj : ∀ n, IsStarProjection (d n) := fun n ↦
    isStarProjection_conj_of_projLe hs ((hw_init n).symm ▸ hsp)
  have hd_eqv : ∀ n, StarProjection.MurrayVonNeumannEquiv s (d n) := fun n ↦
    murrayVonNeumannEquiv_conj_of_projLe hs ((hw_init n).symm ▸ hsp)
  have hd_le_w : ∀ n, StarProjection.ProjLe (d n) (w n * star (w n)) := fun n ↦
    projLe_conj_mul_star_self ((hw_init n).symm ▸ hp)
  have hw0_eq : w 0 * star (w 0) = p := by
    change p * star p = p
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  have hd_le_p : ∀ n, StarProjection.ProjLe (d n) p := fun n ↦
    hw0_eq ▸ (hd_le_w n).trans (hw_fin_mono (Nat.zero_le n))
  have hd_orth_lt : ∀ {i j : ℕ}, i < j → d i * d j = 0 := by
    intro i j hij
    have hj_le : StarProjection.ProjLe (d j) (w (i + 1) * star (w (i + 1))) :=
      (hd_le_w j).trans (hw_fin_mono hij)
    have hwi_eq : w (i + 1) * star (w (i + 1)) = w i * q * star (w i) := by
      change (w i * v) * star (w i * v) = w i * q * star (w i)
      calc (w i * v) * star (w i * v)
          = w i * (v * star v) * star (w i) := by simp only [star_mul, mul_assoc]
        _ = w i * q * star (w i) := by rw [hv_fin]
    have hdi_wi : d i * (w (i + 1) * star (w (i + 1))) = 0 := by
      rw [hwi_eq]
      change (w i * s * star (w i)) * (w i * q * star (w i)) = 0
      rw [conj_mul_conj_of_projLe ((hw_init i).symm ▸ hsp), hsq, mul_zero, zero_mul]
    calc d i * d j = d i * ((w (i + 1) * star (w (i + 1))) * d j) := by
          rw [hj_le.mul_eq_right (hd_proj j) (hw_fin_proj (i + 1))]
      _ = (d i * (w (i + 1) * star (w (i + 1)))) * d j := by rw [← mul_assoc (d i)]
      _ = 0 := by rw [hdi_wi, zero_mul]
  have hd_orth : ∀ i j, i ≠ j → d i * d j = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hd_orth_lt hlt
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hd_proj j) (hd_proj i)
        (hd_orth_lt hgt)
  exact ⟨s, d, hs, hs0, hsp, hd_proj, hd_orth, hd_le_p, hd_eqv⟩

private lemma exists_split_equiv_self [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ p₁ p₂ : M,
      IsStarProjection p₁ ∧ IsStarProjection p₂ ∧
      StarProjection.ProjLe p₁ p ∧ StarProjection.ProjLe p₂ p ∧
      p₁ * p₂ = 0 ∧
      StarProjection.MurrayVonNeumannEquiv p p₁ ∧
      StarProjection.MurrayVonNeumannEquiv p p₂ := by
  obtain ⟨s, d, hs, hs0, hsp, hd_proj, hd_orth, hd_le_p, hd_eqv⟩ :=
    exists_orthog_copy_seq_under hPC hnt hp hp0
  let Pset : Set (Set M) :=
    {S | (∀ x ∈ S, IsStarProjection x ∧ StarProjection.ProjLe x p ∧
        StarProjection.MurrayVonNeumannEquiv s x) ∧
      S.Pairwise (fun x y ↦ x * y = 0)}
  obtain ⟨S, hSmax⟩ := zorn_subset Pset fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun x ⟨T, hTc, hxT⟩ ↦ (hc hTc).1 x hxT,
      fun x₁ ⟨T₁, hT₁, hx₁⟩ x₂ ⟨T₂, hT₂, hx₂⟩ hne ↦
        (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2 (h hx₁) hx₂ hne)
          (fun h ↦ (hc hT₁).2 hx₁ (h hx₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hS := hSmax.prop
  have hS_ne : ∀ x ∈ S, x ≠ 0 := fun x hx hx0 ↦
    hs0 (eq_zero_of_murrayVonNeumannEquiv_zero' (hx0 ▸ (hS.1 x hx).2.2))
  have hnot_sub : ∀ {R : M}, IsStarProjection R → StarProjection.ProjLe R p →
      (∀ x ∈ S, x * R = 0) → ¬ StarProjection.MurrayVonNeumannSubequiv s R := by
    intro R hR hRp horthR hsub
    obtain ⟨xnew, hxnew, hxnewR, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hxnew_orth : ∀ x ∈ S, x * xnew = 0 := fun x hx ↦ by
      calc x * xnew = x * (R * xnew) := by rw [hxnewR.mul_eq_right hxnew hR]
        _ = (x * R) * xnew := by rw [mul_assoc]
        _ = 0 := by rw [horthR x hx, zero_mul]
    have hins : insert xnew S ∈ Pset := ⟨by
      rintro x (rfl | hxS)
      · exact ⟨hxnew, hxnewR.trans hRp, heq⟩
      · exact hS.1 x hxS, by
      rintro x₁ (rfl | hx₁) x₂ (rfl | hx₂) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hS.1 x₂ hx₂).1 hxnew (hxnew_orth x₂ hx₂)
      · exact hxnew_orth x₁ hx₁
      · exact hS.2 hx₁ hx₂ hne⟩
    have hmem : xnew ∈ S :=
      hSmax.eq_of_le hins (Set.subset_insert xnew S) ▸ Set.mem_insert xnew S
    exact hS_ne xnew hmem (hxnewR.mul_eq.symm.trans (horthR xnew hmem))
  have hS_count : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun x hx ↦ ⟨(hS.1 x hx).1, hS_ne x hx⟩) hS.2
  by_cases hinf : Infinite S
  · have : Countable S := hS_count.to_subtype
    let fS : ℕ ≃ S := Classical.choice nonempty_equiv_of_countable
    let r : ℕ → M := fun n ↦ (fS n).val
    have hr : ∀ n, IsStarProjection (r n) := fun n ↦ (hS.1 (fS n).val (fS n).property).1
    have hr_le : ∀ n, StarProjection.ProjLe (r n) p := fun n ↦ (hS.1 (fS n).val (fS n).property).2.1
    have hr_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv s (r n) :=
      fun n ↦ (hS.1 (fS n).val (fS n).property).2.2
    have hr_orth : ∀ i j, i ≠ j → r i * r j = 0 := fun i j hij ↦
      hS.2 (fS i).property (fS j).property (Subtype.coe_ne_coe.mpr (fS.injective.ne hij))
    let E : M := projSupFamily r
    let EEven : M := projSupFamily (fun k ↦ r (2 * k))
    let EOdd : M := projSupFamily (fun k ↦ r (2 * k + 1))
    have hE : IsStarProjection E := isStarProjection_projSupFamily r
    have hEEven : IsStarProjection EEven := isStarProjection_projSupFamily _
    have hEOdd : IsStarProjection EOdd := isStarProjection_projSupFamily _
    have hE_le : StarProjection.ProjLe E p := projSupFamily_projLe hr hp hr_le
    have hEEven_le_E : StarProjection.ProjLe EEven E :=
      projSupFamily_projLe (fun k ↦ hr (2 * k)) hE fun k ↦ projLe_projSupFamily r hr (2 * k)
    have hEOdd_le_E : StarProjection.ProjLe EOdd E :=
      projSupFamily_projLe (fun k ↦ hr (2 * k + 1)) hE
        fun k ↦ projLe_projSupFamily r hr (2 * k + 1)
    have hEven_Odd_orth : EEven * EOdd = 0 := projSupFamily_even_mul_odd_eq_zero hr hr_orth
    have hE_split : E = EEven + EOdd := projSupFamily_eq_even_add_odd hr hr_orth
    have hE_eq_Even : StarProjection.MurrayVonNeumannEquiv E EEven :=
      murrayVonNeumannEquiv_projSupFamily hr (fun k ↦ hr (2 * k)) hr_orth
        (fun i j hij ↦ hr_orth (2 * i) (2 * j) (by omega))
        fun k ↦ (hr_eq k).symm.trans (hr k) hs (hr (2 * k)) (hr_eq (2 * k))
    have hE_eq_Odd : StarProjection.MurrayVonNeumannEquiv E EOdd :=
      murrayVonNeumannEquiv_projSupFamily hr (fun k ↦ hr (2 * k + 1)) hr_orth
        (fun i j hij ↦ hr_orth (2 * i + 1) (2 * j + 1) (by omega))
        fun k ↦ (hr_eq k).symm.trans (hr k) hs (hr (2 * k + 1)) (hr_eq (2 * k + 1))
    let R : M := p - E
    have hR : IsStarProjection R := hE_le.isStarProjection_sub hE hp
    have hRp : StarProjection.ProjLe R p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hE_le.mul_eq]
    have hRE : R * E = 0 := hE_le.sub_mul hE hp
    have hER : E * R = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hR hE hRE
    have hR_orth_S : ∀ x ∈ S, x * R = 0 := fun x hx ↦ by
      have hx_le : StarProjection.ProjLe (r (fS.symm ⟨x, hx⟩)) E :=
        projLe_projSupFamily r hr (fS.symm ⟨x, hx⟩)
      have hx_eq : r (fS.symm ⟨x, hx⟩) = x := by simp [r]
      rw [hx_eq] at hx_le
      calc x * R = (x * E) * R := by rw [hx_le.mul_eq]
        _ = x * (E * R) := by rw [mul_assoc]
        _ = 0 := by rw [hER, mul_zero]
    have hR_sub_s : StarProjection.MurrayVonNeumannSubequiv R s :=
      (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hs hR).resolve_left
        (hnot_sub hR hRp hR_orth_S)
    have hR_sub_EOdd : StarProjection.MurrayVonNeumannSubequiv R EOdd := by
      have hs_sub_EOdd : StarProjection.MurrayVonNeumannSubequiv s EOdd := by
        have h1 := (hr_eq 1).murrayVonNeumannSubequiv (hr 1)
        have h1_le : StarProjection.ProjLe (r (2 * 0 + 1)) EOdd :=
          projLe_projSupFamily (fun k ↦ r (2 * k + 1)) (fun k ↦ hr (2 * k + 1)) 0
        exact h1.trans hs (hr 1) (h1_le.murrayVonNeumannSubequiv (hr 1))
      exact hR_sub_s.trans hR hs hs_sub_EOdd
    have hp_sub_E : StarProjection.MurrayVonNeumannSubequiv p E := by
      have hadd := StarProjection.MurrayVonNeumannSubequiv.add
        hE hR hEEven hEOdd hER hEven_Odd_orth
        (hE_eq_Even.murrayVonNeumannSubequiv hEEven) hR_sub_EOdd
      have hp_eq : E + R = p := add_sub_cancel E p
      rw [hp_eq, ← hE_split] at hadd
      exact hadd
    have hp_eq_E : StarProjection.MurrayVonNeumannEquiv p E :=
      murrayVonNeumannEquiv_of_subequiv_of_subequiv hp hE hp_sub_E
        (hE_le.murrayVonNeumannSubequiv hE)
    exact ⟨EEven, EOdd, hEEven, hEOdd, hEEven_le_E.trans hE_le, hEOdd_le_E.trans hE_le,
      hEven_Odd_orth, hp_eq_E.trans hp hE hEEven hE_eq_Even,
      hp_eq_E.trans hp hE hEOdd hE_eq_Odd⟩
  · have : Finite S := not_infinite_iff_finite.mp hinf
    classical
    have : Fintype S := Fintype.ofFinite S
    let Pfin : M := ∑ x : S, x.val
    have hPfin : IsStarProjection Pfin := isStarProjection_finset_sum Finset.univ
      (fun x : S ↦ x.val) (fun x _ ↦ (hS.1 x.val x.property).1)
      (fun x _ y _ hxy ↦ hS.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy))
    have hPfin_le : StarProjection.ProjLe Pfin p := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ (hS.1 x.val x.property).2.1.mul_eq
    let R : M := p - Pfin
    have hR : IsStarProjection R := hPfin_le.isStarProjection_sub hPfin hp
    have hRp : StarProjection.ProjLe R p := by
      rw [StarProjection.projLe_iff, sub_mul, hp.isIdempotentElem.eq, hPfin_le.mul_eq]
    have hR_Pfin : R * Pfin = 0 := hPfin_le.sub_mul hPfin hp
    have hPfin_R : Pfin * R = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection hR hPfin hR_Pfin
    have hR_orth_S : ∀ x ∈ S, x * R = 0 := fun x hx ↦ by
      have hxle : StarProjection.ProjLe x Pfin :=
        projLe_finset_sum (p := fun y : S ↦ y.val) (fun y _ ↦ (hS.1 y.val y.property).1)
          (fun y _ z _ hyz ↦ hS.2 y.property z.property (Subtype.coe_ne_coe.mpr hyz))
          (Finset.mem_univ (⟨x, hx⟩ : S))
      calc x * R = (x * Pfin) * R := by rw [hxle.mul_eq]
        _ = x * (Pfin * R) := by rw [mul_assoc]
        _ = 0 := by rw [hPfin_R, mul_zero]
    have hR_sub_s : StarProjection.MurrayVonNeumannSubequiv R s :=
      (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hs hR).resolve_left
        (hnot_sub hR hRp hR_orth_S)
    set n := Fintype.card S
    let φ := (Fintype.equivFin S).symm
    let p₁ : M := ∑ j : Fin (n + 1), d (2 * j.val)
    let p₂ : M := ∑ j : Fin (n + 1), d (2 * j.val + 1)
    have hp₁ : IsStarProjection p₁ := isStarProjection_finset_sum Finset.univ
      (fun j : Fin (n + 1) ↦ d (2 * j.val)) (fun j _ ↦ hd_proj _)
      (fun i _ j _ hij ↦ hd_orth _ _ (by omega))
    have hp₂ : IsStarProjection p₂ := isStarProjection_finset_sum Finset.univ
      (fun j : Fin (n + 1) ↦ d (2 * j.val + 1)) (fun j _ ↦ hd_proj _)
      (fun i _ j _ hij ↦ hd_orth _ _ (by omega))
    have hp₁_le : StarProjection.ProjLe p₁ p := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (hd_le_p _).mul_eq
    have hp₂_le : StarProjection.ProjLe p₂ p := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ (hd_le_p _).mul_eq
    have hp₁₂_orth : p₁ * p₂ = 0 := by
      dsimp [p₁, p₂]
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hd_orth _ _ (by omega)
    let g₁ : Fin (n + 1) → M := fun j ↦
      if hj : j.val < n then (φ ⟨j.val, hj⟩).val else R
    have hg₁_proj : ∀ j, IsStarProjection (g₁ j) := fun j ↦ by
      dsimp [g₁]; split_ifs with hj
      · exact (hS.1 _ (φ ⟨j.val, hj⟩).property).1
      · exact hR
    have hg₁_orth : ∀ i j, i ≠ j → g₁ i * g₁ j = 0 := fun i j hij ↦ by
      dsimp [g₁]
      by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
      · exact hS.2 (φ ⟨i.val, hi⟩).property (φ ⟨j.val, hj⟩).property
          (Subtype.coe_ne_coe.mpr (φ.injective.ne (fun h ↦ hij (Fin.ext (by
            have := congrArg (Fin.val (n := n)) h; dsimp at this; exact this)))))
      · exact hR_orth_S _ (φ ⟨i.val, hi⟩).property
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hS.1 _ (φ ⟨j.val, hj⟩).property).1 hR (hR_orth_S _ (φ ⟨j.val, hj⟩).property)
      · exact False.elim (hij (Fin.ext (by omega)))
    have hg₁_sum : ∑ j : Fin (n + 1), g₁ j = p := by
      rw [Fin.sum_univ_castSucc]
      have hfront : ∑ i : Fin n, g₁ i.castSucc = Pfin := by
        have h1 : ∀ i : Fin n, g₁ i.castSucc = (φ i).val := fun i ↦ by
          dsimp [g₁]; simp [i.isLt]
        simp_rw [h1]
        dsimp [Pfin]
        exact Finset.sum_bij (fun i _ ↦ φ i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ φ.injective h)
          (fun x _ ↦ ⟨φ.symm x, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
      have hlast : g₁ (Fin.last n) = R := by dsimp [g₁]; simp
      rw [hfront, hlast]
      exact add_sub_cancel Pfin p
    have hp_sub_p₁ : StarProjection.MurrayVonNeumannSubequiv p p₁ := by
      rw [← hg₁_sum]
      refine murrayVonNeumannSubequiv_finset_sum Finset.univ
        (fun j _ ↦ hg₁_proj j) (fun j _ ↦ hd_proj _)
        (fun i _ j _ hij ↦ hg₁_orth i j hij)
        (fun i _ j _ hij ↦ hd_orth _ _ (by omega)) fun j _ ↦ ?_
      dsimp [g₁]; split_ifs with hj
      · exact ((hS.1 _ (φ ⟨j.val, hj⟩).property).2.2.symm.trans
          (hS.1 _ (φ ⟨j.val, hj⟩).property).1 hs (hd_proj _) (hd_eqv _)).murrayVonNeumannSubequiv
            (hd_proj _)
      · exact hR_sub_s.trans hR hs ((hd_eqv _).murrayVonNeumannSubequiv (hd_proj _))
    have hp_sub_p₂ : StarProjection.MurrayVonNeumannSubequiv p p₂ := by
      rw [← hg₁_sum]
      refine murrayVonNeumannSubequiv_finset_sum Finset.univ
        (fun j _ ↦ hg₁_proj j) (fun j _ ↦ hd_proj _)
        (fun i _ j _ hij ↦ hg₁_orth i j hij)
        (fun i _ j _ hij ↦ hd_orth _ _ (by omega)) fun j _ ↦ ?_
      dsimp [g₁]; split_ifs with hj
      · exact ((hS.1 _ (φ ⟨j.val, hj⟩).property).2.2.symm.trans
          (hS.1 _ (φ ⟨j.val, hj⟩).property).1 hs (hd_proj _) (hd_eqv _)).murrayVonNeumannSubequiv
            (hd_proj _)
      · exact hR_sub_s.trans hR hs ((hd_eqv _).murrayVonNeumannSubequiv (hd_proj _))
    exact ⟨p₁, p₂, hp₁, hp₂, hp₁_le, hp₂_le, hp₁₂_orth,
      murrayVonNeumannEquiv_of_subequiv_of_subequiv hp hp₁ hp_sub_p₁
        (hp₁_le.murrayVonNeumannSubequiv hp₁),
      murrayVonNeumannEquiv_of_subequiv_of_subequiv hp hp₂ hp_sub_p₂
        (hp₂_le.murrayVonNeumannSubequiv hp₂)⟩

private structure SplitChainState (M : VonNeumannAlgebra H) (p : M) where
  cur : M
  rem : M
  hcur : IsStarProjection cur
  hrem : IsStarProjection rem
  hle_cur : StarProjection.ProjLe cur p
  hle_rem : StarProjection.ProjLe rem p
  heq_cur : StarProjection.MurrayVonNeumannEquiv p cur
  heq_rem : StarProjection.MurrayVonNeumannEquiv p rem
  horth : cur * rem = 0

private noncomputable def splitChainStep [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (st : SplitChainState M p) : SplitChainState M p :=
  have hrem0 : st.rem ≠ 0 := fun h0 ↦
    hp0 (eq_zero_of_murrayVonNeumannEquiv_zero' (h0 ▸ st.heq_rem))
  let spl := exists_split_equiv_self hPC hnt st.hrem hrem0
  let p₁ := spl.choose
  let p₂ := spl.choose_spec.choose
  have hs := spl.choose_spec.choose_spec
  { cur := p₁
    rem := p₂
    hcur := hs.1
    hrem := hs.2.1
    hle_cur := hs.2.2.1.trans st.hle_rem
    hle_rem := hs.2.2.2.1.trans st.hle_rem
    heq_cur := st.heq_rem.trans hp st.hrem hs.1 hs.2.2.2.2.2.1
    heq_rem := st.heq_rem.trans hp st.hrem hs.2.1 hs.2.2.2.2.2.2
    horth := hs.2.2.2.2.1 }

private noncomputable def splitChainBuild [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) : ℕ → SplitChainState M p
  | 0 =>
    let spl := exists_split_equiv_self hPC hnt hp hp0
    let p₁ := spl.choose
    let p₂ := spl.choose_spec.choose
    have hs := spl.choose_spec.choose_spec
    { cur := p₁
      rem := p₂
      hcur := hs.1
      hrem := hs.2.1
      hle_cur := hs.2.2.1
      hle_rem := hs.2.2.2.1
      heq_cur := hs.2.2.2.2.2.1
      heq_rem := hs.2.2.2.2.2.2
      horth := hs.2.2.2.2.1 }
  | n + 1 => splitChainStep hPC hnt hp hp0 (splitChainBuild hPC hnt hp hp0 n)

private lemma exists_infinite_orthog_equiv_under [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ a : ℕ → M,
      (∀ n, IsStarProjection (a n)) ∧
      (∀ i j, i ≠ j → a i * a j = 0) ∧
      (∀ n, StarProjection.ProjLe (a n) p) ∧
      (∀ n, StarProjection.MurrayVonNeumannEquiv p (a n)) := by
  let st := splitChainBuild hPC hnt hp hp0
  let a : ℕ → M := fun n ↦ (st n).cur
  have ha_proj : ∀ n, IsStarProjection (a n) := fun n ↦ (st n).hcur
  have ha_le_p : ∀ n, StarProjection.ProjLe (a n) p := fun n ↦ (st n).hle_cur
  have ha_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv p (a n) := fun n ↦ (st n).heq_cur
  have ha_le_rem : ∀ {m n : ℕ}, m < n →
      StarProjection.ProjLe (a n) (st m).rem ∧
      StarProjection.ProjLe (st n).rem (st m).rem := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    clear hmn
    induction k with
    | zero =>
      change StarProjection.ProjLe (st (m + 1)).cur (st m).rem ∧
        StarProjection.ProjLe (st (m + 1)).rem (st m).rem
      have hspec := (exists_split_equiv_self hPC hnt (st m).hrem
        (fun h0 ↦ hp0 (eq_zero_of_murrayVonNeumannEquiv_zero'
          (h0 ▸ (st m).heq_rem)))).choose_spec.choose_spec
      exact ⟨hspec.2.2.1, hspec.2.2.2.1⟩
    | succ k ih =>
      have hstep := exists_split_equiv_self hPC hnt (st (m + k + 1)).hrem
        (fun h0 ↦ hp0 (eq_zero_of_murrayVonNeumannEquiv_zero'
          (h0 ▸ (st (m + k + 1)).heq_rem)))
      have hspec := hstep.choose_spec.choose_spec
      have hc_le : StarProjection.ProjLe (st (m + k + 1 + 1)).cur (st (m + k + 1)).rem :=
        hspec.2.2.1
      have hr_le : StarProjection.ProjLe (st (m + k + 1 + 1)).rem (st (m + k + 1)).rem :=
        hspec.2.2.2.1
      exact ⟨hc_le.trans ih.2, hr_le.trans ih.2⟩
  have ha_orth_lt : ∀ {i j : ℕ}, i < j → a i * a j = 0 := fun {i j} hij ↦ by
    have hle := (ha_le_rem hij).1
    calc a i * a j = a i * ((st i).rem * a j) := by
          rw [hle.mul_eq_right (ha_proj j) (st i).hrem]
      _ = ((st i).cur * (st i).rem) * a j := by rw [mul_assoc]
      _ = 0 := by rw [(st i).horth, zero_mul]
  have ha_orth : ∀ i j, i ≠ j → a i * a j = 0 := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ha_orth_lt hlt
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (ha_proj j) (ha_proj i)
        (ha_orth_lt hgt)
  exact ⟨a, ha_proj, ha_orth, ha_le_p, ha_eq⟩

/-- In any separable projection-central von Neumann algebra `M` with `NoTracialCorner`, every
nonzero $*$-projection `p ∈ M` is Murray–von Neumann equivalent to `1 : M`. -/
theorem murrayVonNeumannEquiv_one_of_ne_zero [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    StarProjection.MurrayVonNeumannEquiv p 1 := by
  obtain ⟨a, ha_proj, ha_orth, ha_le_p, ha_eq⟩ :=
    exists_infinite_orthog_equiv_under hPC hnt hp hp0
  let Qset : Set (Set M) :=
    {T | (∀ t ∈ T, IsStarProjection t ∧ StarProjection.MurrayVonNeumannEquiv p t) ∧
      T.Pairwise (fun t₁ t₂ ↦ t₁ * t₂ = 0)}
  obtain ⟨T, hTmax⟩ := zorn_subset Qset fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun t ⟨S, hSc, htS⟩ ↦ (hc hSc).1 t htS,
      fun t₁ ⟨S₁, hS₁, ht₁⟩ t₂ ⟨S₂, hS₂, ht₂⟩ hne ↦
        (hch.total hS₁ hS₂).elim
          (fun h ↦ (hc hS₂).2 (h ht₁) ht₂ hne)
          (fun h ↦ (hc hS₁).2 ht₁ (h ht₂) hne)⟩,
      fun _ hS ↦ Set.subset_sUnion_of_mem hS⟩
  have hT := hTmax.prop
  have hT_ne : ∀ t ∈ T, t ≠ 0 := fun t ht ht0 ↦
    hp0 (eq_zero_of_murrayVonNeumannEquiv_zero' (ht0 ▸ (hT.1 t ht).2))
  have hnot_sub : ∀ {R : M}, IsStarProjection R → (∀ t ∈ T, t * R = 0) →
      ¬ StarProjection.MurrayVonNeumannSubequiv p R := by
    intro R hR horthR hsub
    obtain ⟨tnew, htnew, htnewR, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have htnew_orth : ∀ t ∈ T, t * tnew = 0 := fun t ht ↦ by
      calc t * tnew = t * (R * tnew) := by rw [htnewR.mul_eq_right htnew hR]
        _ = (t * R) * tnew := by rw [mul_assoc]
        _ = 0 := by rw [horthR t ht, zero_mul]
    have hins : insert tnew T ∈ Qset := ⟨by
      rintro t (rfl | htT)
      · exact ⟨htnew, heq⟩
      · exact hT.1 t htT, by
      rintro t₁ (rfl | ht₁) t₂ (rfl | ht₂) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hT.1 t₂ ht₂).1 htnew (htnew_orth t₂ ht₂)
      · exact htnew_orth t₁ ht₁
      · exact hT.2 ht₁ ht₂ hne⟩
    have hmem : tnew ∈ T :=
      hTmax.eq_of_le hins (Set.subset_insert tnew T) ▸ Set.mem_insert tnew T
    exact hT_ne tnew hmem (htnewR.mul_eq.symm.trans (horthR tnew hmem))
  have hT_count : T.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun t ht ↦ ⟨(hT.1 t ht).1, hT_ne t ht⟩) hT.2
  have h1_sub_p : StarProjection.MurrayVonNeumannSubequiv 1 p := by
    by_cases hinf : Infinite T
    · have : Countable T := hT_count.to_subtype
      let fT : ℕ ≃ T := Classical.choice nonempty_equiv_of_countable
      let t : ℕ → M := fun n ↦ (fT n).val
      have ht : ∀ n, IsStarProjection (t n) := fun n ↦ (hT.1 (fT n).val (fT n).property).1
      have ht_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv p (t n) :=
        fun n ↦ (hT.1 (fT n).val (fT n).property).2
      have ht_orth : ∀ i j, i ≠ j → t i * t j = 0 := fun i j hij ↦
        hT.2 (fT i).property (fT j).property (Subtype.coe_ne_coe.mpr (fT.injective.ne hij))
      let E : M := projSupFamily t
      let ETail : M := projSupFamily (fun n ↦ t (n + 1))
      have hE : IsStarProjection E := isStarProjection_projSupFamily t
      have hETail : IsStarProjection ETail := isStarProjection_projSupFamily _
      have ht0_ETail : t 0 * ETail = 0 := mul_projSupFamily_tail_eq_zero ht ht_orth
      have hE_split : E = t 0 + ETail := projSupFamily_eq_head_add_tail ht ht_orth
      have hE_eq_ETail : StarProjection.MurrayVonNeumannEquiv E ETail :=
        murrayVonNeumannEquiv_projSupFamily ht (fun n ↦ ht (n + 1)) ht_orth
          (fun i j hij ↦ ht_orth (i + 1) (j + 1) (by omega))
          fun n ↦ (ht_eq n).symm.trans (ht n) hp (ht (n + 1)) (ht_eq (n + 1))
      let R : M := 1 - E
      have hR : IsStarProjection R := hE.one_sub
      have hRE : R * E = 0 := (StarProjection.projLe_one_right E).sub_mul hE (.one M)
      have hER : E * R = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hR hE hRE
      have hR_orth_T : ∀ x ∈ T, x * R = 0 := fun x hx ↦ by
        have hx_le : StarProjection.ProjLe (t (fT.symm ⟨x, hx⟩)) E :=
          projLe_projSupFamily t ht (fT.symm ⟨x, hx⟩)
        have hx_eq : t (fT.symm ⟨x, hx⟩) = x := by simp [t]
        rw [hx_eq] at hx_le
        calc x * R = (x * E) * R := by rw [hx_le.mul_eq]
          _ = x * (E * R) := by rw [mul_assoc]
          _ = 0 := by rw [hER, mul_zero]
      have hR_sub_p : StarProjection.MurrayVonNeumannSubequiv R p :=
        (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hp hR).resolve_left
          (hnot_sub hR hR_orth_T)
      have hR_sub_t0 : StarProjection.MurrayVonNeumannSubequiv R (t 0) :=
        hR_sub_p.trans hR hp ((ht_eq 0).murrayVonNeumannSubequiv (ht 0))
      have h1_sub_E : StarProjection.MurrayVonNeumannSubequiv 1 E := by
        have hadd := StarProjection.MurrayVonNeumannSubequiv.add
          hE hR hETail (ht 0) hER
          (StarProjection.mul_eq_zero_symm_of_isStarProjection (ht 0) hETail ht0_ETail)
          (hE_eq_ETail.murrayVonNeumannSubequiv hETail) hR_sub_t0
        have h1_eq : E + R = 1 := add_sub_cancel E 1
        have hE_eq' : ETail + t 0 = E := by rw [add_comm, ← hE_split]
        rw [h1_eq, hE_eq'] at hadd
        exact hadd
      have hE_eq_1 : StarProjection.MurrayVonNeumannEquiv E 1 :=
        (murrayVonNeumannEquiv_one_of_murrayVonNeumannSubequiv hE h1_sub_E).symm
      have hE_sub_p : StarProjection.MurrayVonNeumannSubequiv E p := by
        let ap : M := projSupFamily a
        have hap : IsStarProjection ap := isStarProjection_projSupFamily a
        have hap_le : StarProjection.ProjLe ap p := projSupFamily_projLe ha_proj hp ha_le_p
        have hE_eq_ap : StarProjection.MurrayVonNeumannEquiv E ap :=
          murrayVonNeumannEquiv_projSupFamily ht ha_proj ht_orth ha_orth
            fun n ↦ (ht_eq n).symm.trans (ht n) hp (ha_proj n) (ha_eq n)
        exact hE_eq_ap.murrayVonNeumannSubequiv hap |>.trans hE hap
          (hap_le.murrayVonNeumannSubequiv hap)
      exact (hE_eq_1.symm.murrayVonNeumannSubequiv hE).trans (.one M) hE hE_sub_p
    · have : Finite T := not_infinite_iff_finite.mp hinf
      classical
      have : Fintype T := Fintype.ofFinite T
      let Pfin : M := ∑ x : T, x.val
      have hPfin : IsStarProjection Pfin := isStarProjection_finset_sum Finset.univ
        (fun x : T ↦ x.val) (fun x _ ↦ (hT.1 x.val x.property).1)
        (fun x _ y _ hxy ↦ hT.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy))
      let R : M := 1 - Pfin
      have hR : IsStarProjection R := hPfin.one_sub
      have hR_Pfin : R * Pfin = 0 := (StarProjection.projLe_one_right Pfin).sub_mul hPfin (.one M)
      have hPfin_R : Pfin * R = 0 :=
        StarProjection.mul_eq_zero_symm_of_isStarProjection hR hPfin hR_Pfin
      have hR_orth_T : ∀ x ∈ T, x * R = 0 := fun x hx ↦ by
        have hxle : StarProjection.ProjLe x Pfin :=
          projLe_finset_sum (p := fun y : T ↦ y.val) (fun y _ ↦ (hT.1 y.val y.property).1)
            (fun y _ z _ hyz ↦ hT.2 y.property z.property (Subtype.coe_ne_coe.mpr hyz))
            (Finset.mem_univ (⟨x, hx⟩ : T))
        calc x * R = (x * Pfin) * R := by rw [hxle.mul_eq]
          _ = x * (Pfin * R) := by rw [mul_assoc]
          _ = 0 := by rw [hPfin_R, mul_zero]
      have hR_sub_p : StarProjection.MurrayVonNeumannSubequiv R p :=
        (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hp hR).resolve_left
          (hnot_sub hR hR_orth_T)
      set n := Fintype.card T
      let φ := (Fintype.equivFin T).symm
      let g : Fin (n + 1) → M := fun j ↦
        if hj : j.val < n then (φ ⟨j.val, hj⟩).val else R
      have hg_proj : ∀ j, IsStarProjection (g j) := fun j ↦ by
        dsimp [g]; split_ifs with hj
        · exact (hT.1 _ (φ ⟨j.val, hj⟩).property).1
        · exact hR
      have hg_orth : ∀ i j, i ≠ j → g i * g j = 0 := fun i j hij ↦ by
        dsimp [g]
        by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
        · exact hT.2 (φ ⟨i.val, hi⟩).property (φ ⟨j.val, hj⟩).property
            (Subtype.coe_ne_coe.mpr (φ.injective.ne (fun h ↦ hij (Fin.ext (by
              have := congrArg (Fin.val (n := n)) h; dsimp at this; exact this)))))
        · exact hR_orth_T _ (φ ⟨i.val, hi⟩).property
        · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
            (hT.1 _ (φ ⟨j.val, hj⟩).property).1 hR (hR_orth_T _ (φ ⟨j.val, hj⟩).property)
        · exact False.elim (hij (Fin.ext (by omega)))
      have hg_sum : ∑ j : Fin (n + 1), g j = 1 := by
        rw [Fin.sum_univ_castSucc]
        have hfront : ∑ i : Fin n, g i.castSucc = Pfin := by
          have h1 : ∀ i : Fin n, g i.castSucc = (φ i).val := fun i ↦ by
            dsimp [g]; simp [i.isLt]
          simp_rw [h1]
          dsimp [Pfin]
          exact Finset.sum_bij (fun i _ ↦ φ i) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ φ.injective h)
            (fun x _ ↦ ⟨φ.symm x, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
        have hlast : g (Fin.last n) = R := by dsimp [g]; simp
        rw [hfront, hlast]
        exact add_sub_cancel Pfin 1
      let qsum : M := ∑ j : Fin (n + 1), a j.val
      have hqsum : IsStarProjection qsum := isStarProjection_finset_sum Finset.univ
        (fun j : Fin (n + 1) ↦ a j.val) (fun j _ ↦ ha_proj j.val)
        (fun i _ j _ hij ↦ ha_orth i.val j.val (fun h ↦ hij (Fin.ext h)))
      have hqsum_le : StarProjection.ProjLe qsum p := by
        rw [StarProjection.projLe_iff, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ (ha_le_p j.val).mul_eq
      have h1_sub_qsum : StarProjection.MurrayVonNeumannSubequiv 1 qsum := by
        rw [← hg_sum]
        refine murrayVonNeumannSubequiv_finset_sum Finset.univ
          (fun j _ ↦ hg_proj j) (fun j _ ↦ ha_proj j.val)
          (fun i _ j _ hij ↦ hg_orth i j hij)
          (fun i _ j _ hij ↦ ha_orth i.val j.val (fun h ↦ hij (Fin.ext h))) fun j _ ↦ ?_
        dsimp [g]; split_ifs with hj
        · exact ((hT.1 _ (φ ⟨j.val, hj⟩).property).2.symm.trans
            (hT.1 _ (φ ⟨j.val, hj⟩).property).1 hp (ha_proj j.val)
              (ha_eq j.val)).murrayVonNeumannSubequiv (ha_proj j.val)
        · exact hR_sub_p.trans hR hp ((ha_eq j.val).murrayVonNeumannSubequiv (ha_proj j.val))
      exact h1_sub_qsum.trans (.one M) hqsum (hqsum_le.murrayVonNeumannSubequiv hqsum)
  exact murrayVonNeumannEquiv_of_subequiv_of_subequiv hp (.one M)
    ((StarProjection.projLe_one_right p).murrayVonNeumannSubequiv hp) h1_sub_p

lemma exists_partition_of_unit [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    (N : ℕ) (hN : 0 < N) :
    ∃ f : Fin N → M,
      (∀ i, IsStarProjection (f i)) ∧
      (∀ i, f i ≠ 0) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      ∑ i : Fin N, f i = 1 := by
  have hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0 :=
    fun _ hq ↦ no_abelian_of_noTracialCorner hnt hq
  obtain ⟨e, he_proj, he_orth, he_equiv, he_sum⟩ :=
    exists_dyadic_partition_no_abelian hno_ab N (.one M)
  have hN_le : N ≤ 2 ^ N := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
  have he_ne0 : ∀ j : Fin (2 ^ N), e j ≠ 0 := fun j hj0 ↦ by
    have hall0 : ∀ k : Fin (2 ^ N), e k = 0 := fun k ↦
      eq_zero_of_murrayVonNeumannEquiv_zero' (hj0 ▸ (he_equiv k j))
    have h10 : (1 : M) = 0 := by rw [← he_sum]; simp [hall0]
    exact hPC.one_ne_zero h10
  let f : Fin N → M := fun i ↦
    if i.val + 1 < N then e ⟨i.val, lt_of_lt_of_le i.isLt hN_le⟩
    else ∑ j : Fin (2 ^ N), if N - 1 ≤ j.val then e j else 0
  have hf_proj : ∀ i, IsStarProjection (f i) := fun i ↦ by
    dsimp [f]; split_ifs
    · exact he_proj _
    · refine isStarProjection_finset_sum Finset.univ
        (fun j ↦ if N - 1 ≤ j.val then e j else 0)
        (fun j _ ↦ by split_ifs <;> [exact he_proj j; exact .zero M])
        (fun j₁ _ j₂ _ hj ↦ by
          split_ifs
          · exact he_orth j₁ j₂ hj
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _)
  have hf_orth : ∀ i₁ i₂, i₁ ≠ i₂ → f i₁ * f i₂ = 0 := fun i₁ i₂ hne ↦ by
    dsimp [f]
    by_cases h1 : i₁.val + 1 < N <;> by_cases h2 : i₂.val + 1 < N <;>
      simp only [h1, h2, ↓reduceIte]
    · exact he_orth _ _ (fun h ↦ hne (Fin.ext (by
        have := congrArg (Fin.val (n := 2 ^ N)) h; dsimp at this; exact this)))
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hj
      · exact he_orth _ _ (fun h ↦ by
          have := congrArg (Fin.val (n := 2 ^ N)) h; dsimp at this; omega)
      · exact mul_zero _
    · rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hj
      · exact he_orth _ _ (fun h ↦ by
          have := congrArg (Fin.val (n := 2 ^ N)) h; dsimp at this; omega)
      · exact zero_mul _
    · exact False.elim (hne (Fin.ext (by omega)))
  have hf_ne0 : ∀ i, f i ≠ 0 := fun i ↦ by
    dsimp [f]; split_ifs with hi
    · exact he_ne0 _
    · have hi_eq : i.val = N - 1 := by omega
      intro h0
      have hmul := congrArg (fun z : M ↦ e ⟨N - 1, by omega⟩ * z) h0
      rw [mul_zero, Finset.mul_sum] at hmul
      have hterm : (∑ j : Fin (2 ^ N), e ⟨N - 1, by omega⟩ *
          if N - 1 ≤ j.val then e j else 0) = e ⟨N - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp [(he_proj _).isIdempotentElem.eq]
        · intro j _ hj
          split_ifs
          · exact he_orth _ _ hj.symm
          · exact mul_zero _
        · intro hj; exact absurd (Finset.mem_univ _) hj
      rw [hterm] at hmul
      exact he_ne0 ⟨N - 1, by omega⟩ hmul
  have hf_sum : ∑ i : Fin N, f i = 1 := by
    rw [← he_sum]
    have hfront :
        ∑ i : Fin N, (if i.val + 1 < N then e ⟨i.val, lt_of_lt_of_le i.isLt hN_le⟩ else 0) =
        ∑ j : Fin (2 ^ N), (if j.val < N - 1 then e j else 0) := by
      rw [← Finset.sum_filter (p := fun i : Fin N ↦ i.val + 1 < N),
        ← Finset.sum_filter (p := fun j : Fin (2 ^ N) ↦ j.val < N - 1)]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.val, lt_of_lt_of_le i.isLt hN_le⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hi' : i.val + 1 < N := (Finset.mem_filter.mp hi).2
          exact Nat.lt_sub_of_add_lt hi'⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by
          have := congrArg (Fin.val (n := 2 ^ N)) h; dsimp at this; exact this))
        (fun j hj ↦ ⟨⟨j.val, by
            have hj' : j.val < N - 1 := (Finset.mem_filter.mp hj).2
            omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hj' : j.val < N - 1 := (Finset.mem_filter.mp hj).2
            change j.val + 1 < N
            omega⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hsplit : ∑ i : Fin N, f i =
        (∑ i : Fin N, if i.val + 1 < N then e ⟨i.val, lt_of_lt_of_le i.isLt hN_le⟩ else 0) +
        (∑ j : Fin (2 ^ N), if N - 1 ≤ j.val then e j else 0) := by
      have hsep : ∀ i : Fin N, f i =
          (if i.val + 1 < N then e ⟨i.val, lt_of_lt_of_le i.isLt hN_le⟩ else 0) +
          (if i.val + 1 < N then 0 else ∑ j : Fin (2 ^ N), if N - 1 ≤ j.val then e j else 0) := by
        intro i; dsimp [f]; split_ifs <;> simp
      simp_rw [hsep, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
      · have hnot : ¬ (N - 1 + 1 < N) := by omega
        simp [hnot]
      · intro i _ hi
        have hi_lt : i.val + 1 < N := by
          have := Fin.isLt i
          by_contra hge
          exact hi (Fin.ext (by dsimp; omega))
        simp [hi_lt]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsplit, hfront, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < N - 1
    · have hj' : ¬ N - 1 ≤ j.val := by omega
      simp [hj, hj']
    · have hj' : N - 1 ≤ j.val := by omega
      simp [hj, hj']
  exact ⟨f, hf_proj, hf_ne0, hf_orth, hf_sum⟩

theorem exists_isometry_family_sum_one [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    (N : ℕ) (hN : 0 < N) :
    ∃ S : Fin N → M,
      (∀ i j, star (S i) * S j = if i = j then 1 else 0) ∧
      ∑ i : Fin N, S i * star (S i) = 1 := by
  obtain ⟨f, hf_proj, hf_ne0, hf_orth, hf_sum⟩ := exists_partition_of_unit hPC hnt N hN
  have heq : ∀ i : Fin N, StarProjection.MurrayVonNeumannEquiv 1 (f i) := fun i ↦
    (murrayVonNeumannEquiv_one_of_ne_zero hPC hnt (hf_proj i) (hf_ne0 i)).symm
  let S : Fin N → M := fun i ↦ (heq i).normalizedWitness
  refine ⟨S, fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact (heq i).star_normalizedWitness_mul_self (.one M) (hf_proj i)
    · simp only [hij, ↓reduceIte]
      have hSi : f i * S i = S i := (heq i).left_mul_normalizedWitness (hf_proj i)
      have hSj : f j * S j = S j := (heq j).left_mul_normalizedWitness (hf_proj j)
      have hSi_star : star (S i) * f i = star (S i) := by
        simpa only [star_mul, (hf_proj i).isSelfAdjoint.star_eq] using congrArg star hSi
      calc star (S i) * S j = (star (S i) * f i) * (f j * S j) := by rw [hSi_star, hSj]
        _ = star (S i) * (f i * f j) * S j := by simp only [mul_assoc]
        _ = 0 := by rw [hf_orth i j hij, mul_zero, zero_mul]
  · have hSS : ∀ i, S i * star (S i) = f i := fun i ↦
      (heq i).normalizedWitness_mul_star_self (.one M) (hf_proj i)
    simp_rw [hSS]
    exact hf_sum

end TypeIIIProjectionUniversality

section UnitaryIsometryApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma pythagoras_partition_norm_sq {M : VonNeumannAlgebra H} {N : ℕ} {f : Fin N → M}
    (hf_proj : ∀ i, IsStarProjection (f i))
    (_hf_orth : ∀ i j, i ≠ j → f i * f j = 0)
    (hf_sum : ∑ i : Fin N, f i = 1) (ξ : H) :
    ∑ i : Fin N, ‖(f i : H →L[ℂ] H) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have hre : ∀ i : Fin N, ‖(f i : H →L[ℂ] H) ξ‖ ^ 2 =
      (⟪ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ).re := fun i ↦ by
    have h1 : (‖(f i : H →L[ℂ] H) ξ‖ : ℂ) ^ 2 =
        ⟪(f i : H →L[ℂ] H) ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((f i : H →L[ℂ] H) ξ)).symm
    have h2 : ⟪(f i : H →L[ℂ] H) ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ =
        ⟪ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ := by
      calc ⟪(f i : H →L[ℂ] H) ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ
          = ⟪ξ, ContinuousLinearMap.adjoint (f i : H →L[ℂ] H)
              ((f i : H →L[ℂ] H) ξ)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪ξ, ((star (f i) * f i : M) : H →L[ℂ] H) ξ⟫_ℂ := rfl
        _ = ⟪ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ := by
            rw [(hf_proj i).isSelfAdjoint.star_eq, (hf_proj i).isIdempotentElem.eq]
    have hc := congrArg Complex.re (h1.trans h2)
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hc
  simp_rw [hre]
  rw [← Complex.re_sum]
  have hsum_inner : ∑ i : Fin N, ⟪ξ, (f i : H →L[ℂ] H) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← inner_sum]
    have hsum_op : ∑ i : Fin N, (f i : H →L[ℂ] H) ξ = ξ := by
      have h1 : (∑ i : Fin N, (f i : H →L[ℂ] H)) ξ = ξ := by
        have hcoe : (∑ i : Fin N, (f i : H →L[ℂ] H)) = (1 : H →L[ℂ] H) := by
          exact_mod_cast hf_sum
        rw [hcoe]; simp
      simpa only [sum_apply] using h1
    rw [hsum_op]
  rw [hsum_inner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp [← Complex.ofReal_pow]

/-- Every isometry `V ∈ M` in a separable projection-central von Neumann algebra with
`NoTracialCorner` can be approximated arbitrarily closely in the strong operator topology on any
finite set of vectors by a unitary `U ∈ M`. -/
theorem exists_unitary_approx_isometry [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {V : M} (hV : star V * V = 1) (F : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : M, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ ξ ∈ F, ‖((U - V : M) : H →L[ℂ] H) ξ‖ < ε := by
  let S : ℝ := ∑ ξ ∈ F, ‖ξ‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 * (S + 1) / (ε ^ 2))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    have : (0 : ℝ) < 4 * (S + 1) / (ε ^ 2) := by positivity
    linarith
  obtain ⟨f, hf_proj, hf_ne0, hf_orth, hf_sum⟩ := exists_partition_of_unit hPC hnt N hN_pos
  let cost : Fin N → ℝ := fun i ↦ ∑ ξ ∈ F, ‖(f i : H →L[ℂ] H) ξ‖ ^ 2
  have hsum_cost : ∑ i : Fin N, cost i = S := by
    dsimp [cost, S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    exact pythagoras_partition_norm_sq hf_proj hf_orth hf_sum ξ
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ cost hN_ne
  have hi₀_le : (N : ℝ) * cost i₀ ≤ S := by
    calc (N : ℝ) * cost i₀ = ∑ _i : Fin N, cost i₀ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, cost i := Finset.sum_le_sum fun i _ ↦ hi₀_min i (Finset.mem_univ i)
      _ = S := hsum_cost
  let p : M := f i₀
  have hp : IsStarProjection p := hf_proj i₀
  have hp0 : p ≠ 0 := hf_ne0 i₀
  let q : M := 1 - V * (1 - p) * star V
  have h1p : IsStarProjection (1 - p) := hp.one_sub
  have hVpV_proj : IsStarProjection (V * (1 - p) * star V) :=
    isStarProjection_conj_of_projLe h1p (hV.symm ▸ StarProjection.projLe_one_right (1 - p))
  have hq : IsStarProjection q := hVpV_proj.one_sub
  have hVp_proj : IsStarProjection (V * p * star V) :=
    isStarProjection_conj_of_projLe hp (hV.symm ▸ StarProjection.projLe_one_right p)
  have hVp_ne0 : V * p * star V ≠ 0 := fun h0 ↦ hp0 <| by
    have hmul := congrArg (fun z : M ↦ star V * z * V) h0
    rw [mul_zero, zero_mul] at hmul
    calc p = (star V * V) * p * (star V * V) := by rw [hV, one_mul, mul_one]
      _ = star V * (V * p * star V) * V := by simp only [mul_assoc]
      _ = 0 := hmul
  have hq0 : q ≠ 0 := fun h0 ↦ hVp_ne0 <| by
    have heq : V * (1 - p) * star V = 1 := (sub_eq_zero.mp h0).symm
    have horth_Vp : (V * p * star V) * (V * (1 - p) * star V) = 0 := by
      have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
      rw [conj_mul_conj_of_projLe (hV.symm ▸ StarProjection.projLe_one_right p), hp1p, mul_zero,
        zero_mul]
    rwa [heq, mul_one] at horth_Vp
  have hpq : StarProjection.MurrayVonNeumannEquiv p q :=
    (murrayVonNeumannEquiv_one_of_ne_zero hPC hnt hp hp0).trans hp (.one M) hq
      (murrayVonNeumannEquiv_one_of_ne_zero hPC hnt hq hq0).symm
  let W : M := hpq.normalizedWitness
  have hW_init : star W * W = p := hpq.star_normalizedWitness_mul_self hp hq
  have hW_fin : W * star W = q := hpq.normalizedWitness_mul_star_self hp hq
  have hW_left : q * W = W := hpq.left_mul_normalizedWitness hq
  have hW_right : W * p = W := hpq.normalizedWitness_mul_right hp
  let U : M := V * (1 - p) + W
  have h1p_star : star (1 - p) = 1 - p := h1p.isSelfAdjoint.star_eq
  have hV_1p_W : (1 - p) * star V * W = 0 := by
    have h1q : (1 - q) * q = 0 := by
      rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self]
    have h1q_eq : V * (1 - p) * star V = 1 - q := by dsimp [q]; abel
    have h1 : (V * (1 - p) * star V) * W = 0 := by
      rw [h1q_eq, ← hW_left, ← mul_assoc, h1q, zero_mul]
    calc (1 - p) * star V * W = (star V * V) * (1 - p) * star V * W := by rw [hV, one_mul]
      _ = star V * ((V * (1 - p) * star V) * W) := by simp only [mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  have hW_star_V : star W * V * (1 - p) = 0 := by
    simpa only [star_mul, star_star, h1p_star, mul_assoc, star_zero] using congrArg star hV_1p_W
  have h1p_starW : (1 - p) * star W = 0 := by
    have h1 : p * star W = star W := by
      simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hW_right
    calc (1 - p) * star W = (1 - p) * (p * star W) := by rw [h1]
      _ = ((1 - p) * p) * star W := by rw [mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]
  have hW_1p : W * (1 - p) = 0 := by
    simpa only [star_mul, star_star, h1p_star, star_zero] using congrArg star h1p_starW
  have hU_unit_L : star U * U = 1 := by
    dsimp [U]
    rw [star_add, star_mul, h1p_star, add_mul, mul_add, mul_add]
    have h1 : (1 - p) * star V * (V * (1 - p)) = 1 - p := by
      calc (1 - p) * star V * (V * (1 - p))
          = (1 - p) * (star V * V) * (1 - p) := by simp only [mul_assoc]
        _ = (1 - p) * (1 - p) := by rw [hV, mul_one]
        _ = 1 - p := h1p.isIdempotentElem.eq
    have h2 : (1 - p) * star V * W = 0 := by simpa only [mul_assoc] using hV_1p_W
    have h3 : star W * (V * (1 - p)) = 0 := by simpa only [mul_assoc] using hW_star_V
    rw [h1, h2, h3, hW_init, add_zero, zero_add, sub_add_cancel]
  have hU_unit_R : U * star U = 1 := by
    dsimp [U]
    rw [star_add, star_mul, h1p_star, add_mul, mul_add, mul_add]
    have h1 : V * (1 - p) * ((1 - p) * star V) = V * (1 - p) * star V := by
      calc V * (1 - p) * ((1 - p) * star V)
          = V * ((1 - p) * (1 - p)) * star V := by simp only [mul_assoc]
        _ = V * (1 - p) * star V := by rw [h1p.isIdempotentElem.eq]
    have h2 : V * (1 - p) * star W = 0 := by rw [mul_assoc, h1p_starW, mul_zero]
    have h3 : W * ((1 - p) * star V) = 0 := by rw [← mul_assoc, hW_1p, zero_mul]
    rw [h1, h2, h3, hW_fin, add_zero, zero_add, add_sub_cancel]
  refine ⟨U, hU_unit_L, hU_unit_R, fun ξ hξ ↦ ?_⟩
  have hUV : U - V = W - V * p := by
    dsimp [U]; rw [mul_sub, mul_one]; abel
  have hnorm_W : ‖W‖ ≤ 1 := isPartialIsometry_norm_le_one (hW_init.symm ▸ hp)
  have hnorm_V : ‖V‖ ≤ 1 := isPartialIsometry_norm_le_one (hV.symm ▸ .one M)
  have hWξ : (W : H →L[ℂ] H) ξ = (W : H →L[ℂ] H) ((p : H →L[ℂ] H) ξ) := by
    change (W : H →L[ℂ] H) ξ = ((W * p : M) : H →L[ℂ] H) ξ
    rw [hW_right]
  have hVpξ :
      ((V * p : M) : H →L[ℂ] H) ξ = (V : H →L[ℂ] H) ((p : H →L[ℂ] H) ξ) := rfl
  have hbd : ‖((U - V : M) : H →L[ℂ] H) ξ‖ ≤ 2 * ‖(p : H →L[ℂ] H) ξ‖ := by
    rw [hUV]
    change ‖(W : H →L[ℂ] H) ξ - ((V * p : M) : H →L[ℂ] H) ξ‖ ≤ _
    calc ‖(W : H →L[ℂ] H) ξ - ((V * p : M) : H →L[ℂ] H) ξ‖
        ≤ ‖(W : H →L[ℂ] H) ξ‖ + ‖((V * p : M) : H →L[ℂ] H) ξ‖ := norm_sub_le _ _
      _ = ‖(W : H →L[ℂ] H) ((p : H →L[ℂ] H) ξ)‖ +
            ‖(V : H →L[ℂ] H) ((p : H →L[ℂ] H) ξ)‖ := by rw [hWξ, hVpξ]
      _ ≤ ‖W‖ * ‖(p : H →L[ℂ] H) ξ‖ + ‖V‖ * ‖(p : H →L[ℂ] H) ξ‖ :=
          add_le_add (W.val.le_opNorm _) (V.val.le_opNorm _)
      _ ≤ 1 * ‖(p : H →L[ℂ] H) ξ‖ + 1 * ‖(p : H →L[ℂ] H) ξ‖ := by gcongr
      _ = 2 * ‖(p : H →L[ℂ] H) ξ‖ := by ring
  have hpξ_sq : ‖(p : H →L[ℂ] H) ξ‖ ^ 2 ≤ cost i₀ :=
    Finset.single_le_sum (fun η _ ↦ sq_nonneg ‖(f i₀ : H →L[ℂ] H) η‖) hξ
  have hsq_lt : ‖((U - V : M) : H →L[ℂ] H) ξ‖ ^ 2 < ε ^ 2 := by
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hcost_lt : 4 * cost i₀ < ε ^ 2 := by
      have h1 : 4 * (N : ℝ) * cost i₀ ≤ 4 * S := by linarith
      have h2 : 4 * S < (N : ℝ) * ε ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right hN_gt (by positivity : 0 < ε ^ 2)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
      have h3 : 4 * (N : ℝ) * cost i₀ < (N : ℝ) * ε ^ 2 := lt_of_le_of_lt h1 h2
      nlinarith
    have hsq1 :
        ‖((U - V : M) : H →L[ℂ] H) ξ‖ ^ 2 ≤ 4 * ‖(p : H →L[ℂ] H) ξ‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      nlinarith
    linarith
  nlinarith [norm_nonneg (((U - V : M) : H →L[ℂ] H) ξ), hε]

end UnitaryIsometryApproximation

section UCPHomApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def matUnit {k : ℕ} (i j : Fin k) : CStarMatrix (Fin k) (Fin k) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))

private lemma matUnit_star {k : ℕ} (i j : Fin k) : star (matUnit i j) = matUnit j i := by
  ext a b; dsimp [matUnit]
  simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  by_cases ha : a = j <;> by_cases hb : b = i <;> simp [ha, hb, and_comm]

private lemma matUnit_mul {k : ℕ} (i j p q : Fin k) :
    matUnit i j * matUnit p q = if j = p then matUnit i q else 0 := by
  ext a b; dsimp [matUnit]
  simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
  split_ifs with hjp
  · subst hjp; rw [Finset.sum_eq_single j]
    · by_cases hai : i = a <;> by_cases hbq : q = b <;> simp [hai, hbq]
    · intro r _ hr; simp [hr.symm]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · simp only [CStarMatrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrj : j = r
    · subst hrj; simp [Ne.symm hjp]
    · simp [hrj]

private lemma matUnit_sum {k : ℕ} : ∑ i : Fin k, matUnit i i = 1 := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply, matUnit, CStarMatrix.ofMatrix_apply,
    Matrix.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hai : i = a
      · subst hai; simp [hab]
      · simp [hai]

private lemma cstarMatrix_eq_sum_matUnit {k : ℕ} (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    X = ∑ i : Fin k, ∑ j : Fin k, X i j • matUnit i j := by
  ext a b
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, matUnit,
    CStarMatrix.ofMatrix_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private lemma choi_source_nonneg (k : ℕ) :
    0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦ matUnit i j) :
      CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ)) := by
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) (CStarMatrix (Fin 0) (Fin 0) ℂ)) :=
      ⟨fun A B ↦ CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
    have h0 : (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 0 ↦ matUnit i j) :
        CStarMatrix (Fin 0) (Fin 0) (CStarMatrix (Fin 0) (Fin 0) ℂ)) = 0 :=
      Subsingleton.elim _ _
    rw [h0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  let i0 : Fin k := ⟨0, hk_pos⟩
  let E : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin k) (Fin k) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun r j : Fin k ↦ if r = i0 then matUnit i0 j else 0)
  have hE : star E * E = CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦ matUnit i j) := by
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, E]
    rw [Finset.sum_eq_single i0]
    · simp only [↓reduceIte, matUnit_star, matUnit_mul]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hE]
  exact star_mul_self_nonneg E

private lemma starAlgHom_from_isometries {M : VonNeumannAlgebra H} {k : ℕ}
    (S : Fin k → Fin k → M)
    (hS_orth : ∀ r₁ i₁ r₂ i₂, star (S r₁ i₁) * S r₂ i₂ =
      if r₁ = r₂ ∧ i₁ = i₂ then 1 else 0)
    (hS_sum : ∑ r : Fin k, ∑ i : Fin k, S r i * star (S r i) = 1) :
    ∃ π : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M,
      ∀ i j : Fin k, π (matUnit i j) = ∑ r : Fin k, S r i * star (S r j) := by
  let e : Fin k → Fin k → M := fun i j ↦ ∑ r : Fin k, S r i * star (S r j)
  have he_star : ∀ i j, star (e i j) = e j i := fun i j ↦ by
    dsimp [e]; rw [star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_mul, star_star]
  have he_mul : ∀ i j p q, e i j * e p q = if j = p then e i q else 0 := fun i j p q ↦ by
    dsimp [e]
    rw [Finset.sum_mul]
    have hterm : ∀ r : Fin k, (S r i * star (S r j)) * (∑ s : Fin k, S s p * star (S s q)) =
        if j = p then S r i * star (S r q) else 0 := fun r ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single r]
      · simp only [mul_assoc]
        have hmid : star (S r j) * (S r p * star (S r q)) =
            (star (S r j) * S r p) * star (S r q) := by rw [mul_assoc]
        rw [hmid, hS_orth r j r p]
        by_cases hjp : j = p
        · simp [hjp]
        · simp [hjp]
      · intro s _ hsr
        have hmid : S r i * star (S r j) * (S s p * star (S s q)) =
            S r i * ((star (S r j) * S s p) * star (S s q)) := by simp only [mul_assoc]
        rw [hmid, hS_orth r j s p]
        split_ifs with h_eq
        · exact absurd h_eq.1.symm hsr
        · rw [zero_mul, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    simp_rw [hterm]
    split_ifs <;> simp
  have he_sum : ∑ i : Fin k, e i i = 1 := by
    dsimp [e]; rw [Finset.sum_comm]; exact hS_sum
  let π : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M :=
    { toFun := fun X ↦ ∑ i : Fin k, ∑ j : Fin k, X i j • e i j
      map_one' := by
        have h1 : ∀ i j : Fin k, (1 : CStarMatrix (Fin k) (Fin k) ℂ) i j • e i j =
            if i = j then e i i else 0 := fun i j ↦ by
          rw [CStarMatrix.one_apply]
          split_ifs with hij
          · subst hij; simp
          · simp
        simp_rw [h1]
        have h2 : ∀ i : Fin k, ∑ j : Fin k, (if i = j then e i i else 0) = e i i := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hij; simp [hij.symm]
          · intro hi; exact absurd (Finset.mem_univ _) hi
        simp_rw [h2]
        exact he_sum
      map_mul' := fun X Y ↦ by
        have hre : ∀ i j : Fin k,
            (X i j • e i j) * (∑ p : Fin k, ∑ q : Fin k, Y p q • e p q) =
              ∑ q : Fin k, (X i j * Y j q) • e i q := fun i j ↦ by
          rw [Finset.mul_sum]
          have hin : ∀ p : Fin k,
              (X i j • e i j) * (∑ q : Fin k, Y p q • e p q) =
                if p = j then ∑ q : Fin k, (X i j * Y j q) • e i q else 0 := fun p ↦ by
            rw [Finset.mul_sum]
            split_ifs with hpj
            · subst hpj
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he_mul, ite_eq_left rfl,
                smul_smul]
            · refine Finset.sum_eq_zero fun q _ ↦ ?_
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he_mul]
              split_ifs with hjp
              · exact absurd hjp.symm hpj
              · simp
          simp_rw [hin]
          rw [Finset.sum_eq_single j]
          · simp
          · intro p _ hpj; simp [hpj]
          · intro hj; exact absurd (Finset.mem_univ _) hj
        change (∑ i : Fin k, ∑ j : Fin k, (X * Y) i j • e i j) =
          (∑ i : Fin k, ∑ j : Fin k, X i j • e i j) *
            (∑ p : Fin k, ∑ q : Fin k, Y p q • e p q)
        symm
        calc (∑ i : Fin k, ∑ j : Fin k, X i j • e i j) *
              (∑ p : Fin k, ∑ q : Fin k, Y p q • e p q)
            = ∑ i : Fin k, ∑ j : Fin k,
                ((X i j • e i j) * (∑ p : Fin k, ∑ q : Fin k, Y p q • e p q)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
          _ = ∑ i : Fin k, ∑ j : Fin k, ∑ q : Fin k, (X i j * Y j q) • e i q :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hre i j
          _ = ∑ i : Fin k, ∑ q : Fin k, ∑ j : Fin k, (X i j * Y j q) • e i q :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : Fin k, ∑ q : Fin k, (X * Y) i q • e i q := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              rw [← Finset.sum_smul, CStarMatrix.mul_apply]
      map_zero' := by simp
      map_add' := fun X Y ↦ by
        simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun c ↦ by
        have h1 : ∀ i j : Fin k,
            (algebraMap ℂ (CStarMatrix (Fin k) (Fin k) ℂ) c) i j • e i j =
              if i = j then c • e i i else 0 := fun i j ↦ by
          rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply]
          split_ifs with hij
          · subst hij; simp
          · simp
        simp_rw [h1]
        have h2 : ∀ i : Fin k, ∑ j : Fin k, (if i = j then c • e i i else 0) = c • e i i :=
          fun i ↦ by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hij; simp [hij.symm]
            · intro hi; exact absurd (Finset.mem_univ _) hi
        simp_rw [h2, ← Finset.smul_sum, he_sum, Algebra.algebraMap_eq_smul_one]
      map_star' := fun X ↦ by
        rw [star_sum]
        have hst : ∀ i : Fin k, star (∑ j : Fin k, X i j • e i j) =
            ∑ j : Fin k, star (X i j) • e j i := fun i ↦ by
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_smul, he_star]
        simp_rw [hst]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [CStarMatrix.star_apply] }
  refine ⟨π, fun i j ↦ ?_⟩
  change (∑ a : Fin k, ∑ b : Fin k, (matUnit i j) a b • e a b) = e i j
  dsimp [matUnit]
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- Every unital completely positive map `ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP M` into a
separable projection-central von Neumann algebra `M` with `NoTracialCorner` can be approximated
arbitrarily closely on any finite operator set `F` and finite vector-pair set `G` in WOT by a
unital `$*$-homomorphism` `θ : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M`. -/
theorem exists_starAlgHom_approx_ucp [SeparableSpace H] {M : VonNeumannAlgebra H}
    (hPC : StarProjection.IsProjectionCentral M) (hnt : NoTracialCorner M)
    {k : ℕ} (ψ : CStarMatrix (Fin k) (Fin k) ℂ →CP M) (hψ1 : ψ 1 = 1)
    (F : Finset (CStarMatrix (Fin k) (Fin k) ℂ)) (G : Finset (H × H))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M,
      ∀ X ∈ F, ∀ p ∈ G,
        ‖⟪p.1, ((θ X : H →L[ℂ] H) - (ψ X : H →L[ℂ] H)) p.2⟫_ℂ‖ < ε := by
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    have hsub : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 :=
      CStarMatrix.ext fun i _ ↦ Fin.elim0 i
    have h10 : (1 : M) = 0 := by rw [← hψ1, hsub, map_zero]
    exact hPC.one_ne_zero h10
  let Cψ : CStarMatrix (Fin k) (Fin k) M :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k ↦ ψ (matUnit i j))
  have hCψ_nn : 0 ≤ Cψ := ψ.map_cstarMatrix_nonneg _ (choi_source_nonneg k)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hCψ_nn
  have hψ_entry : ∀ i j : Fin k, ψ (matUnit i j) = ∑ r : Fin k, star (B r i) * B r j := by
    intro i j
    have h := congrArg (fun Z : CStarMatrix (Fin k) (Fin k) M ↦ Z i j) hB
    simpa [Cψ, CStarMatrix.ofMatrix_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply] using h
  have hB_sum : ∑ r : Fin k, ∑ i : Fin k, star (B r i) * B r i = 1 := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin k, ∑ r : Fin k, star (B r i) * B r i = ψ (matUnit i i) :=
      fun i ↦ (hψ_entry i i).symm
    simp_rw [h1]
    rw [← map_sum, matUnit_sum, hψ1]
  have hk2_pos : 0 < k * k := Nat.mul_pos hk_pos hk_pos
  obtain ⟨S0, hS0_orth, hS0_sum⟩ := exists_isometry_family_sum_one hPC hnt (k * k) hk2_pos
  let eIdx : Fin k × Fin k ≃ Fin (k * k) := finProdFinEquiv
  let S : Fin k → Fin k → M := fun r i ↦ S0 (eIdx (r, i))
  have hS_orth : ∀ r₁ i₁ r₂ i₂, star (S r₁ i₁) * S r₂ i₂ =
      if r₁ = r₂ ∧ i₁ = i₂ then 1 else 0 := fun r₁ i₁ r₂ i₂ ↦ by
    dsimp [S]; rw [hS0_orth]
    by_cases h : r₁ = r₂ ∧ i₁ = i₂
    · simp [h]
    · have hne : eIdx (r₁, i₁) ≠ eIdx (r₂, i₂) := fun heq ↦
        h ⟨congrArg Prod.fst (eIdx.injective heq), congrArg Prod.snd (eIdx.injective heq)⟩
      simp [h, hne]
  have hS_diag : ∀ r i, star (S r i) * S r i = 1 := fun r i ↦ by simp [hS_orth]
  have hS_off : ∀ r₁ i₁ r₂ i₂, (r₁ ≠ r₂ ∨ i₁ ≠ i₂) →
      star (S r₁ i₁) * S r₂ i₂ = 0 := fun r₁ i₁ r₂ i₂ h ↦ by
    rw [hS_orth]; split_ifs with h_eq
    · rcases h with h1 | h2 <;> [exact absurd h_eq.1 h1; exact absurd h_eq.2 h2]
    · rfl
  have hS_sum : ∑ r : Fin k, ∑ i : Fin k, S r i * star (S r i) = 1 := by
    rw [← hS0_sum, ← Fintype.sum_prod_type']; exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
  let V : M := ∑ r : Fin k, ∑ i : Fin k, S r i * B r i
  have hV_iso : star V * V = 1 := by
    dsimp [V]; rw [star_sum, Finset.sum_mul]
    have houter : ∀ r₁ : Fin k,
        (star (∑ i₁ : Fin k, S r₁ i₁ * B r₁ i₁)) *
          (∑ r₂ : Fin k, ∑ i₂ : Fin k, S r₂ i₂ * B r₂ i₂) =
        ∑ i₁ : Fin k, star (B r₁ i₁) * B r₁ i₁ := fun r₁ ↦ by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [star_mul, Finset.mul_sum, Finset.sum_eq_single r₁]
      · rw [Finset.mul_sum, Finset.sum_eq_single i₁]
        · calc (star (B r₁ i₁) * star (S r₁ i₁)) * (S r₁ i₁ * B r₁ i₁)
              = star (B r₁ i₁) * ((star (S r₁ i₁) * S r₁ i₁) * B r₁ i₁) := by
                  simp [mul_assoc]
            _ = star (B r₁ i₁) * B r₁ i₁ := by rw [hS_diag, one_mul]
        · intro i₂ _ hi
          calc (star (B r₁ i₁) * star (S r₁ i₁)) * (S r₁ i₂ * B r₁ i₂)
              = star (B r₁ i₁) * ((star (S r₁ i₁) * S r₁ i₂) * B r₁ i₂) := by
                  simp [mul_assoc]
            _ = 0 := by rw [hS_off _ _ _ _ (.inr hi.symm), zero_mul, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · intro r₂ _ hr; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
        calc (star (B r₁ i₁) * star (S r₁ i₁)) * (S r₂ i₂ * B r₂ i₂)
            = star (B r₁ i₁) * ((star (S r₁ i₁) * S r₂ i₂) * B r₂ i₂) := by
                simp [mul_assoc]
          _ = 0 := by rw [hS_off _ _ _ _ (.inl hr.symm), zero_mul, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    simp_rw [houter]; exact hB_sum
  obtain ⟨π, hπ_unit⟩ := starAlgHom_from_isometries S hS_orth hS_sum
  have hπ_dil : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ, star V * π X * V = ψ X := fun X ↦ by
    conv_lhs => rw [cstarMatrix_eq_sum_matUnit X]
    conv_rhs => rw [cstarMatrix_eq_sum_matUnit X]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [hπ_unit i j, hψ_entry i j]; dsimp [V]
    have hleft : (star (∑ r₁ : Fin k, ∑ a : Fin k, S r₁ a * B r₁ a)) *
        (∑ r : Fin k, S r i * star (S r j)) =
        ∑ r : Fin k, star (B r i) * star (S r j) := by
      rw [star_sum, Finset.sum_mul]
      have hterm : ∀ r₁ : Fin k,
          (star (∑ a : Fin k, S r₁ a * B r₁ a)) * (∑ r : Fin k, S r i * star (S r j)) =
          star (B r₁ i) * star (S r₁ j) := fun r₁ ↦ by
        rw [star_sum, Finset.sum_mul, Finset.sum_eq_single i]
        · rw [star_mul, Finset.mul_sum, Finset.sum_eq_single r₁]
          · calc (star (B r₁ i) * star (S r₁ i)) * (S r₁ i * star (S r₁ j))
                = star (B r₁ i) * ((star (S r₁ i) * S r₁ i) * star (S r₁ j)) := by
                    simp [mul_assoc]
              _ = star (B r₁ i) * star (S r₁ j) := by rw [hS_diag, one_mul]
          · intro r _ hr
            calc (star (B r₁ i) * star (S r₁ i)) * (S r i * star (S r j))
                = star (B r₁ i) * ((star (S r₁ i) * S r i) * star (S r j)) := by
                    simp [mul_assoc]
              _ = 0 := by rw [hS_off _ _ _ _ (.inl hr.symm), zero_mul, mul_zero]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro a _ ha; rw [star_mul, Finset.mul_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
          calc (star (B r₁ a) * star (S r₁ a)) * (S r i * star (S r j))
              = star (B r₁ a) * ((star (S r₁ a) * S r i) * star (S r j)) := by simp [mul_assoc]
            _ = 0 := by rw [hS_off _ _ _ _ (.inr ha), zero_mul, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      simp_rw [hterm]
    rw [hleft, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single r]
    · rw [Finset.mul_sum, Finset.sum_eq_single j]
      · rw [mul_assoc (star (B r i)), ← mul_assoc (star (S r j)), hS_diag, one_mul]
      · intro b _ hb
        calc (star (B r i) * star (S r j)) * (S r b * B r b)
            = star (B r i) * ((star (S r j) * S r b) * B r b) := by simp [mul_assoc]
          _ = 0 := by rw [hS_off _ _ _ _ (.inr hb.symm), zero_mul, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    · intro r₂ _ hr₂; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      calc (star (B r i) * star (S r j)) * (S r₂ b * B r₂ b)
          = star (B r i) * ((star (S r j) * S r₂ b) * B r₂ b) := by simp [mul_assoc]
        _ = 0 := by rw [hS_off _ _ _ _ (.inl hr₂.symm), zero_mul, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  let _ := Classical.decEq H
  let W_vec : Finset H := G.image Prod.fst ∪ G.image Prod.snd
  let MX : ℝ := 1 + ∑ X ∈ F, ‖(π X : H →L[ℂ] H)‖
  let MV : ℝ := 1 + ∑ p ∈ G, (‖p.1‖ + ‖p.2‖)
  have hMX_pos : 0 < MX := by
    have hnn : 0 ≤ ∑ X ∈ F, ‖(π X : H →L[ℂ] H)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [MX]; linarith
  have hMV_pos : 0 < MV := by
    have hnn : 0 ≤ ∑ p ∈ G, (‖p.1‖ + ‖p.2‖) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [MV]; linarith
  let δ : ℝ := ε / (MX * MV)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨U, hU_L, hU_R, hUV_approx⟩ :=
    exists_unitary_approx_isometry hPC hnt hV_iso W_vec hδ_pos
  let θ : CStarMatrix (Fin k) (Fin k) ℂ →⋆ₐ[ℂ] M :=
    { toFun := fun X ↦ star U * π X * U
      map_one' := by rw [map_one, mul_one, hU_L]
      map_mul' := fun X Y ↦ by
        rw [map_mul]
        calc star U * (π X * π Y) * U
            = star U * π X * (1 * (π Y * U)) := by simp only [one_mul, mul_assoc]
          _ = star U * π X * ((U * star U) * (π Y * U)) := by rw [hU_R]
          _ = (star U * π X * U) * (star U * π Y * U) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [map_add, mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hU_L,
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun X ↦ by
        rw [map_star]
        simp only [star_mul, star_star, mul_assoc] }
  refine ⟨θ, fun X hX p hp ↦ ?_⟩
  have hnorm_V : ‖V‖ ≤ 1 := isPartialIsometry_norm_le_one (hV_iso.symm ▸ .one M)
  have hp1_W : p.1 ∈ W_vec := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hp2_W : p.2 ∈ W_vec := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hd1 : ‖((U - V : M) : H →L[ℂ] H) p.1‖ < δ := hUV_approx p.1 hp1_W
  have hd2 : ‖((U - V : M) : H →L[ℂ] H) p.2‖ < δ := hUV_approx p.2 hp2_W
  have hMX_bd : ‖(π X : H →L[ℂ] H)‖ < MX := by
    have h1 := Finset.single_le_sum (f := fun Y : CStarMatrix (Fin k) (Fin k) ℂ ↦
      ‖(π Y : H →L[ℂ] H)‖) (fun _ _ ↦ norm_nonneg _) hX
    dsimp [MX]; linarith
  have hMV_bd : ‖p.1‖ + ‖p.2‖ < MV := by
    have h1 := Finset.single_le_sum (f := fun q : H × H ↦ ‖q.1‖ + ‖q.2‖)
      (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hp
    dsimp [MV]; linarith
  have hid : ⟪p.1, ((θ X : H →L[ℂ] H) - (ψ X : H →L[ℂ] H)) p.2⟫_ℂ =
      ⟪((U - V : M) : H →L[ℂ] H) p.1,
        (π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)⟫_ℂ +
      ⟪(V : H →L[ℂ] H) p.1,
        (π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)⟫_ℂ := by
    rw [sub_apply, inner_sub_right]
    have ha : ⟪p.1, (θ X : H →L[ℂ] H) p.2⟫_ℂ =
        ⟪(U : H →L[ℂ] H) p.1, (π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)⟫_ℂ := by
      change ⟪p.1, ((star U * π X * U : M) : H →L[ℂ] H) p.2⟫_ℂ = _
      have h1 : ((star U * π X * U : M) : H →L[ℂ] H) p.2 =
          ContinuousLinearMap.adjoint (U : H →L[ℂ] H)
            ((π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)) := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        change (star (U : H →L[ℂ] H) * (π X : H →L[ℂ] H) * (U : H →L[ℂ] H)) p.2 = _
        simp only [mul_assoc, mul_apply_eq_comp]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
    have hb : ⟪p.1, (ψ X : H →L[ℂ] H) p.2⟫_ℂ =
        ⟪(V : H →L[ℂ] H) p.1, (π X : H →L[ℂ] H) ((V : H →L[ℂ] H) p.2)⟫_ℂ := by
      rw [← hπ_dil X]
      have h1 : ((star V * π X * V : M) : H →L[ℂ] H) p.2 =
          ContinuousLinearMap.adjoint (V : H →L[ℂ] H)
            ((π X : H →L[ℂ] H) ((V : H →L[ℂ] H) p.2)) := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        change (star (V : H →L[ℂ] H) * (π X : H →L[ℂ] H) * (V : H →L[ℂ] H)) p.2 = _
        simp only [mul_assoc, mul_apply_eq_comp]
      rw [h1, ContinuousLinearMap.adjoint_inner_right]
    rw [ha, hb]
    have hc : ((U - V : M) : H →L[ℂ] H) p.1 =
        (U : H →L[ℂ] H) p.1 - (V : H →L[ℂ] H) p.1 := rfl
    have hd : ((U - V : M) : H →L[ℂ] H) p.2 =
        (U : H →L[ℂ] H) p.2 - (V : H →L[ℂ] H) p.2 := rfl
    rw [hc, hd, map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [hid]
  have hterm1 : ‖⟪((U - V : M) : H →L[ℂ] H) p.1,
      (π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)⟫_ℂ‖ ≤
      δ * (MX * ‖p.2‖) := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (((U - V : M) : H →L[ℂ] H) p.1)
      ((π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2))
    have hnorm_U : ‖U‖ ≤ 1 := isPartialIsometry_norm_le_one (hU_L.symm ▸ .one M)
    have h2 : ‖(π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)‖ ≤ MX * ‖p.2‖ := by
      calc ‖(π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)‖
          ≤ ‖(π X : H →L[ℂ] H)‖ * ‖(U : H →L[ℂ] H) p.2‖ := (π X).val.le_opNorm _
        _ ≤ MX * (‖U‖ * ‖p.2‖) := mul_le_mul hMX_bd.le (U.val.le_opNorm p.2) (norm_nonneg _)
            hMX_pos.le
        _ ≤ MX * (1 * ‖p.2‖) := by gcongr
        _ = MX * ‖p.2‖ := by rw [one_mul]
    exact h1.trans (mul_le_mul hd1.le h2 (norm_nonneg _) hδ_pos.le)
  have hterm2 : ‖⟪(V : H →L[ℂ] H) p.1,
      (π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)⟫_ℂ‖ ≤
      ‖p.1‖ * (MX * δ) := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) ((V : H →L[ℂ] H) p.1)
      ((π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2))
    have hV1 : ‖(V : H →L[ℂ] H) p.1‖ ≤ ‖p.1‖ := by
      calc ‖(V : H →L[ℂ] H) p.1‖ ≤ ‖V‖ * ‖p.1‖ := V.val.le_opNorm p.1
        _ ≤ 1 * ‖p.1‖ := mul_le_mul_of_nonneg_right hnorm_V (norm_nonneg _)
        _ = ‖p.1‖ := one_mul _
    have h2 : ‖(π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)‖ ≤ MX * δ := by
      calc ‖(π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)‖
          ≤ ‖(π X : H →L[ℂ] H)‖ *
              ‖((U - V : M) : H →L[ℂ] H) p.2‖ := (π X).val.le_opNorm _
        _ ≤ MX * δ := mul_le_mul hMX_bd.le hd2.le (norm_nonneg _) hMX_pos.le
    exact h1.trans (mul_le_mul hV1 h2 (norm_nonneg _) (norm_nonneg _))
  calc ‖⟪((U - V : M) : H →L[ℂ] H) p.1,
          (π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)⟫_ℂ +
        ⟪(V : H →L[ℂ] H) p.1,
          (π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)⟫_ℂ‖
      ≤ ‖⟪((U - V : M) : H →L[ℂ] H) p.1,
            (π X : H →L[ℂ] H) ((U : H →L[ℂ] H) p.2)⟫_ℂ‖ +
          ‖⟪(V : H →L[ℂ] H) p.1,
            (π X : H →L[ℂ] H) (((U - V : M) : H →L[ℂ] H) p.2)⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ δ * (MX * ‖p.2‖) + ‖p.1‖ * (MX * δ) := add_le_add hterm1 hterm2
    _ = δ * MX * (‖p.1‖ + ‖p.2‖) := by ring
    _ < δ * MX * MV := by gcongr
    _ = ε := by dsimp [δ]; field_simp

end UCPHomApproximation

end VonNeumannAlgebra
