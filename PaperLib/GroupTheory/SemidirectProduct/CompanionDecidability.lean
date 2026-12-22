/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE
public import PaperLib.GroupTheory.SemidirectProduct.AbelianTorusRank
public import PaperLib.GroupTheory.SemidirectProduct.CompanionCert
public import PaperLib.LinearAlgebra.Matrix.EntryGcd

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.Algebra.Polynomial.CoeffNorm
import PaperLib.GroupTheory.SemidirectProduct.CertRationalApprox
import PaperLib.GroupTheory.SemidirectProduct.CompanionCertSoundness
import PaperLib.GroupTheory.SemidirectProduct.CompanionOrderBounds
import PaperLib.GroupTheory.SemidirectProduct.OrderUnitsExistence
import PaperLib.LinearAlgebra.Matrix.KrylovCyclic
import TauCeti.Computability.RE

/-!
# Completeness of Companion Certificates and Decidability of Rank-Two Mapping Tori

This module proves completeness of `CertValid` for unimodular matrices that are rationally cyclic
yet admit no integral cyclic vector, and combines soundness (`certValid_sound`) and completeness
(`certValid_complete`) with finite Krylov grid testing and Post's theorem
(`ComputablePred.computable_iff_re_compl_re'`) to establish the Levitt–Metaftsis decidability
theorem under standard Lean axioms.

## Main Results

- `certValid_complete`: every rationally cyclic `g : GL (Fin n) ℤ` (`n ≥ 1`) with no integral
  cyclic vector admits a valid `CompanionCert`.
- `rePred_rank_eq_two`: recognizing list-encoded `g : GL (Fin n) ℤ` with
  `Group.rank (freeAbelianMappingTorus g) = 2` is recursively enumerable (`REPred`).
- `rePred_not_rank_eq_two`: recognizing the complement predicate is also `REPred`.
- `computablePred_rank_eq_two`: the rank-`2` predicate is decidable (`ComputablePred`).

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

open scoped _root_.Polynomial _root_.Matrix



section CompletenessAndDecidability

private lemma certComplete_rad_bound
    {factors : List (Polynomial ℤ × ℕ)} {f : Polynomial ℤ}
    {rootsData : Fin factors.length → List ℝ × List ℂ}
    (hfac_props : ∀ pe ∈ factors,
      pe.1.Monic ∧ Irreducible (pe.1.map (Int.castRingHom ℚ)) ∧
        1 ≤ pe.1.natDegree ∧ 1 ≤ pe.2)
    (hf_prod : f = (factors.map fun pe ↦ pe.1 ^ pe.2).prod)
    (hroots_props : ∀ i : Fin factors.length,
      (∀ z ∈ (rootsData i).2, 0 < z.im) ∧
      ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2 ++ (rootsData i).2.map star).Nodup ∧
      (rootsData i).1.length + 2 * (rootsData i).2.length = (factors[i]).1.natDegree ∧
      (∀ x ∈ (rootsData i).1,
        Polynomial.eval (x : ℂ) ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
      (∀ z ∈ (rootsData i).2, Polynomial.eval z ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
      1 ≤ (rootsData i).1.length + (rootsData i).2.length) :
    let nonOmitted : List ℂ :=
      (List.finRange factors.length).flatMap fun i ↦
        ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
    let nonOmRadii : List ℕ :=
      (List.finRange factors.length).flatMap fun i ↦
        (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
          2 + polyNormInfL (ofPoly (factors[i]).1)
    ∃ hrad_len : nonOmRadii.length = nonOmitted.length,
      ∀ j : Fin nonOmitted.length,
        let Rj := nonOmRadii[j.val]'(hrad_len.symm ▸ j.isLt)
        1 ≤ Rj ∧ ‖nonOmitted[j]‖ ≤ (Rj : ℝ) - 1 ∧
        Polynomial.eval (nonOmitted[j]) (f.map (Int.castRingHom ℂ)) = 0 := by
  dsimp only
  set nonOmitted : List ℂ :=
    (List.finRange factors.length).flatMap fun i ↦
      ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
  set nonOmRadii : List ℕ :=
    (List.finRange factors.length).flatMap fun i ↦
      (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
        2 + polyNormInfL (ofPoly (factors[i]).1)
  have hrad_len : nonOmRadii.length = nonOmitted.length := by
    simp [nonOmRadii, nonOmitted, List.length_flatMap]
  refine ⟨hrad_len, fun j ↦ ?_⟩
  have haux : ∀ (is : List (Fin factors.length)) (k : ℕ)
      (hk1 : k < (is.flatMap fun i ↦
        ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).length)
      (hk2 : k < (is.flatMap fun i ↦
        (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
          2 + polyNormInfL (ofPoly (factors[i]).1)).length),
      ∃ i : Fin factors.length,
        (is.flatMap fun i ↦
          (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
            2 + polyNormInfL (ofPoly (factors[i]).1))[k]'hk2 =
          2 + polyNormInfL (ofPoly (factors[i]).1) ∧
        Polynomial.eval ((is.flatMap fun i ↦
          ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail)[k]'hk1)
          ((factors[i]).1.map (Int.castRingHom ℂ)) = 0 := by
    intro is
    induction is with
    | nil => intro k hk1; simp at hk1
    | cons x xs ih =>
      intro k hk1 hk2
      simp only [List.flatMap_cons] at hk1 hk2 ⊢
      let blk := ((rootsData x).1.map ((↑) : ℝ → ℂ) ++ (rootsData x).2).tail
      let blkR := blk.map fun _ ↦ 2 + polyNormInfL (ofPoly (factors[x]).1)
      have hblkR_len : blkR.length = blk.length := List.length_map _
      by_cases hk : k < blk.length
      · have hkR : k < blkR.length := by omega
        refine ⟨x, ?_, ?_⟩
        · rw [List.getElem_append_left hkR]; exact List.getElem_map _
        · rw [List.getElem_append_left hk]
          have hmem := List.mem_of_mem_tail (List.getElem_mem hk)
          rcases List.mem_append.mp hmem with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨r0, hr0, heq⟩
            rw [← heq]; exact (hroots_props x).2.2.2.1 r0 hr0
          · exact (hroots_props x).2.2.2.2.1 _ h2
      · have hge : blk.length ≤ k := Nat.le_of_not_lt hk
        have hgeR : blkR.length ≤ k := by omega
        have hk1' : k - blk.length < (xs.flatMap fun i ↦
            ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).length := by
          rw [List.length_append] at hk1; change k < blk.length + _ at hk1; omega
        have hk2' : k - blk.length < (xs.flatMap fun i ↦
            (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
              2 + polyNormInfL (ofPoly (factors[i]).1)).length := by
          rw [List.length_append] at hk2; change k < blkR.length + _ at hk2; omega
        obtain ⟨i, hR_eq, hz_eq⟩ := ih (k - blk.length) hk1' hk2'
        refine ⟨i, ?_, ?_⟩
        · rw [List.getElem_append_right hgeR]
          simpa [hblkR_len] using hR_eq
        · rw [List.getElem_append_right hge]
          exact hz_eq
  obtain ⟨i, hR_eq, hz_pi⟩ :=
    haux (List.finRange factors.length) j.val j.isLt (hrad_len.symm ▸ j.isLt)
  have hR_eq' : nonOmRadii[j.val]'(hrad_len.symm ▸ j.isLt) =
      2 + polyNormInfL (ofPoly (factors[i]).1) := hR_eq
  have hz_pi' : Polynomial.eval (nonOmitted[j]) ((factors[i]).1.map (Int.castRingHom ℂ)) = 0 :=
    hz_pi
  have hpm : (factors[i]).1.Monic := (hfac_props factors[i] (List.getElem_mem i.isLt)).1
  have hcau := PaperLib.Polynomial.cauchy_root_bound hpm hz_pi'
  have hinf :
      polyNormInfL (ofPoly (factors[i]).1) = PaperLib.Polynomial.polyNormInf (factors[i]).1 := by
    rw [polyNormInfL_eq, toPoly_ofPoly]
  have hz_f : Polynomial.eval (nonOmitted[j]) (f.map (Int.castRingHom ℂ)) = 0 := by
    have hdvd : (factors[i]).1 ∣ f := by
      rw [hf_prod]
      have he_pos : 1 ≤ (factors[i]).2 := (hfac_props factors[i] (List.getElem_mem i.isLt)).2.2.2
      exact dvd_trans (dvd_pow_self _ (by omega))
        (List.dvd_prod (List.mem_map.mpr ⟨factors[i], List.getElem_mem i.isLt, rfl⟩))
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hz_pi', zero_mul]
  refine ⟨by rw [hR_eq']; omega, ?_, hz_f⟩
  rw [hR_eq', hinf]; push_cast; linarith

private lemma certComplete_place_data
    {factors : List (Polynomial ℤ × ℕ)}
    {rootsData : Fin factors.length → List ℝ × List ℂ}
    {δ_max : ℝ} {fcF : Fin factors.length → FactorCert}
    (hfc_p : ∀ i, (fcF i).1.1 = ofPoly (factors[i]).1)
    (hfc_δlt : ∀ i, qVal (fcF i).2.1 < δ_max)
    (hfc_relen : ∀ i, (fcF i).2.2.1.length = (rootsData i).1.length)
    (hfc_cxlen : ∀ i, (fcF i).2.2.2.length = (rootsData i).2.length)
    (hfc_valid : ∀ i, FactorCertValid (fcF i))
    (hfc_re_dist : ∀ i k (hk : k < (rootsData i).1.length) (hk' : k < (fcF i).2.2.1.length),
      ‖((rootsData i).1[k] : ℂ) - cqVal (cqOfReal ((fcF i).2.2.1[k]'hk'))‖ < qVal (fcF i).2.1)
    (hfc_cx_dist : ∀ i k (hk : k < (rootsData i).2.length) (hk' : k < (fcF i).2.2.2.length),
      ‖(rootsData i).2[k] - cqVal ((fcF i).2.2.2[k]'hk')‖ < qVal (fcF i).2.1) :
    let nonOmitted : List ℂ :=
      (List.finRange factors.length).flatMap fun i ↦
        ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
    let nonOmRadii : List ℕ :=
      (List.finRange factors.length).flatMap fun i ↦
        (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
          2 + polyNormInfL (ofPoly (factors[i]).1)
    let fcList : List FactorCert := List.ofFn fcF
    ∃ (_hplaces_len : (nonOmittedCenters fcList).length = nonOmitted.length)
      (hrad_len : nonOmRadii.length = nonOmitted.length),
      ∀ j : Fin nonOmitted.length,
        let pl := (nonOmittedCenters fcList).getD j.val (cqOfInt 0, (1, 1), 2)
        cqValid pl.1 ∧ qValid pl.2.1 ∧ 0 < qVal pl.2.1 ∧ qVal pl.2.1 ≤ 1 ∧
        qVal pl.2.1 < δ_max ∧ ‖nonOmitted[j] - cqVal pl.1‖ < qVal pl.2.1 ∧
        pl.2.2 = nonOmRadii[j.val]'(hrad_len.symm ▸ j.isLt) := by
  dsimp only
  set nonOmitted : List ℂ :=
    (List.finRange factors.length).flatMap fun i ↦
      ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
  set nonOmRadii : List ℕ :=
    (List.finRange factors.length).flatMap fun i ↦
      (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
        2 + polyNormInfL (ofPoly (factors[i]).1)
  let fcList : List FactorCert := List.ofFn fcF
  have hplaces_flat : nonOmittedCenters fcList =
      (List.finRange factors.length).flatMap fun i ↦
        (((fcF i).2.2.1.map cqOfReal ++ (fcF i).2.2.2).tail).map fun c ↦
          (c, (fcF i).2.1, 2 + polyNormInfL (fcF i).1.1) := by
    simp only [nonOmittedCenters_def, fcList, List.flatten_eq_flatMap, List.flatMap_map]
    rw [List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hplaces_len : (nonOmittedCenters fcList).length = nonOmitted.length := by
    rw [hplaces_flat]
    simp only [nonOmitted, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp [hfc_relen i, hfc_cxlen i]
  have hrad_len : nonOmRadii.length = nonOmitted.length := by
    simp [nonOmRadii, nonOmitted, List.length_flatMap]
  refine ⟨hplaces_len, hrad_len, ?_⟩
  have haux : ∀ (is : List (Fin factors.length)) (k : ℕ)
      (hk1 : k < (is.flatMap fun i ↦
        (((fcF i).2.2.1.map cqOfReal ++ (fcF i).2.2.2).tail).map fun c ↦
          (c, (fcF i).2.1, 2 + polyNormInfL (fcF i).1.1)).length)
      (hk2 : k < (is.flatMap fun i ↦
        ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).length)
      (hk3 : k < (is.flatMap fun i ↦
        (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
          2 + polyNormInfL (ofPoly (factors[i]).1)).length),
      let pl := (is.flatMap fun i ↦
        (((fcF i).2.2.1.map cqOfReal ++ (fcF i).2.2.2).tail).map fun c ↦
          (c, (fcF i).2.1, 2 + polyNormInfL (fcF i).1.1))[k]'hk1
      let z := (is.flatMap fun i ↦
        ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail)[k]'hk2
      let Rj := (is.flatMap fun i ↦
        (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
          2 + polyNormInfL (ofPoly (factors[i]).1))[k]'hk3
      cqValid pl.1 ∧ qValid pl.2.1 ∧ 0 < qVal pl.2.1 ∧ qVal pl.2.1 ≤ 1 ∧
      qVal pl.2.1 < δ_max ∧ ‖z - cqVal pl.1‖ < qVal pl.2.1 ∧ pl.2.2 = Rj := by
    intro is
    induction is with
    | nil => intro k hk1; simp at hk1
    | cons x xs ih =>
      intro k hk1 hk2 hk3
      simp only [List.flatMap_cons] at hk1 hk2 hk3 ⊢
      let cList := (fcF x).2.2.1.map cqOfReal ++ (fcF x).2.2.2
      let rList := (rootsData x).1.map ((↑) : ℝ → ℂ) ++ (rootsData x).2
      let blk1 := cList.tail.map fun c ↦ (c, (fcF x).2.1, 2 + polyNormInfL (fcF x).1.1)
      let blk2 := rList.tail
      let blk3 := blk2.map fun _ ↦ 2 + polyNormInfL (ofPoly (factors[x]).1)
      have hc_len : cList.length = rList.length := by
        simp [cList, rList, hfc_relen x, hfc_cxlen x]
      have hbl12 : blk1.length = blk2.length := by
        simp [blk1, blk2, hc_len]
      have hbl32 : blk3.length = blk2.length := List.length_map _
      by_cases hk : k < blk1.length
      · have hk2b : k < blk2.length := by omega
        have hk3b : k < blk3.length := by omega
        rw [List.getElem_append_left hk, List.getElem_append_left hk2b,
          List.getElem_append_left hk3b]
        obtain ⟨_, _, _, hδv, hδpos_q, hδle1_q, hre_v, hcx_v, _, _, _, _⟩ := hfc_valid x
        have hδpos : 0 < qVal (fcF x).2.1 := by
          have := (qLt_iff (qValid_qInt 0) hδv).mp hδpos_q
          simpa [qVal_qInt] using this
        have hδle1 : qVal (fcF x).2.1 ≤ 1 := by
          have := (qLe_iff hδv (qValid_qInt 1)).mp hδle1_q
          simpa [qVal_qInt] using this
        have hkt1 : k < cList.tail.length := by
          have : blk1.length = cList.tail.length := List.length_map _
          omega
        have hk1' : k + 1 < cList.length := by
          rw [List.length_tail] at hkt1; omega
        have hk2' : k + 1 < rList.length := by omega
        have hpl_eq :
            blk1[k]'hk = (cList[k + 1]'hk1', (fcF x).2.1, 2 + polyNormInfL (fcF x).1.1) := by
          change (cList.tail.map _)[k]'hk = _
          rw [List.getElem_map, List.getElem_tail]
        have hz_eq : blk2[k]'hk2b = rList[k + 1]'hk2' := by
          change rList.tail[k]'hk2b = _
          rw [List.getElem_tail]
        have hR_eq : blk3[k]'hk3b = 2 + polyNormInfL (ofPoly (factors[x]).1) := by
          change (blk2.map _)[k]'hk3b = _
          exact List.getElem_map _
        rw [hpl_eq, hz_eq, hR_eq]
        have hc_and_dist : cqValid (cList[k + 1]'hk1') ∧
            ‖rList[k + 1]'hk2' - cqVal (cList[k + 1]'hk1')‖ < qVal (fcF x).2.1 := by
          by_cases hlt : k + 1 < (rootsData x).1.length
          · have hlt_c : k + 1 < (fcF x).2.2.1.length := by rw [hfc_relen x]; exact hlt
            have hlt_cm : k + 1 < ((fcF x).2.2.1.map cqOfReal).length := by
              rw [List.length_map]; exact hlt_c
            have hlt_rm : k + 1 < ((rootsData x).1.map ((↑) : ℝ → ℂ)).length := by
              rw [List.length_map]; exact hlt
            have hc_el : cList[k + 1]'hk1' = cqOfReal ((fcF x).2.2.1[k + 1]'hlt_c) := by
              change ((fcF x).2.2.1.map cqOfReal ++ (fcF x).2.2.2)[k + 1]'hk1' = _
              rw [List.getElem_append_left hlt_cm, List.getElem_map]
            have hr_el : rList[k + 1]'hk2' = ((rootsData x).1[k + 1]'hlt : ℂ) := by
              change ((rootsData x).1.map ((↑) : ℝ → ℂ) ++ (rootsData x).2)[k + 1]'hk2' = _
              rw [List.getElem_append_left hlt_rm, List.getElem_map]
            rw [hc_el, hr_el]
            exact ⟨cqValid_cqOfReal (hre_v _ (List.getElem_mem hlt_c)),
              hfc_re_dist x (k + 1) hlt hlt_c⟩
          · have hge_r : (rootsData x).1.length ≤ k + 1 := Nat.le_of_not_lt hlt
            have hge_c : (fcF x).2.2.1.length ≤ k + 1 := by rw [hfc_relen x]; exact hge_r
            have hge_cm : ((fcF x).2.2.1.map cqOfReal).length ≤ k + 1 := by
              rw [List.length_map]; exact hge_c
            have hge_rm : ((rootsData x).1.map ((↑) : ℝ → ℂ)).length ≤ k + 1 := by
              rw [List.length_map]; exact hge_r
            have hidx : k + 1 - (rootsData x).1.length < (rootsData x).2.length := by
              have : rList.length = (rootsData x).1.length + (rootsData x).2.length := by
                simp [rList]
              omega
            have hidx_c : k + 1 - (fcF x).2.2.1.length < (fcF x).2.2.2.length := by
              rw [hfc_relen x, hfc_cxlen x]; exact hidx
            have hc_el : cList[k + 1]'hk1' =
                (fcF x).2.2.2[k + 1 - (fcF x).2.2.1.length]'hidx_c := by
              change ((fcF x).2.2.1.map cqOfReal ++ (fcF x).2.2.2)[k + 1]'hk1' = _
              rw [List.getElem_append_right hge_cm]
              simp only [List.length_map]
            have hr_el : rList[k + 1]'hk2' =
                (rootsData x).2[k + 1 - (rootsData x).1.length]'hidx := by
              change ((rootsData x).1.map ((↑) : ℝ → ℂ) ++ (rootsData x).2)[k + 1]'hk2' = _
              rw [List.getElem_append_right hge_rm]
              simp only [List.length_map]
            rw [hc_el, hr_el]
            refine ⟨(hcx_v _ (List.getElem_mem hidx_c)).1, ?_⟩
            have hdist := hfc_cx_dist x (k + 1 - (rootsData x).1.length) hidx
              (by rw [hfc_cxlen x]; exact hidx)
            convert hdist using 3
            congr 1
            simp only [hfc_relen x]
        exact ⟨hc_and_dist.1, hδv, hδpos, hδle1, hfc_δlt x, hc_and_dist.2, by rw [hfc_p x]⟩
      · have hge1 : blk1.length ≤ k := Nat.le_of_not_lt hk
        have hge2 : blk2.length ≤ k := by omega
        have hge3 : blk3.length ≤ k := by omega
        have hk1' : k - blk1.length < (xs.flatMap fun i ↦
            (((fcF i).2.2.1.map cqOfReal ++ (fcF i).2.2.2).tail).map fun c ↦
              (c, (fcF i).2.1, 2 + polyNormInfL (fcF i).1.1)).length := by
          rw [List.length_append] at hk1; change k < blk1.length + _ at hk1; omega
        have hk2' : k - blk1.length < (xs.flatMap fun i ↦
            ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).length := by
          rw [List.length_append] at hk2; change k < blk2.length + _ at hk2; omega
        have hk3' : k - blk1.length < (xs.flatMap fun i ↦
            (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
              2 + polyNormInfL (ofPoly (factors[i]).1)).length := by
          rw [List.length_append] at hk3; change k < blk3.length + _ at hk3; omega
        have hih := ih (k - blk1.length) hk1' hk2' hk3'
        dsimp only at hih ⊢
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2,
          List.getElem_append_right hge3]
        simpa [hbl12, hbl32] using hih
  intro j
  have hj_pl : j.val < (nonOmittedCenters fcList).length := hplaces_len.symm ▸ j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_pl, Option.getD_some]
  have hj_flat : j.val < ((List.finRange factors.length).flatMap fun i ↦
      (((fcF i).2.2.1.map cqOfReal ++ (fcF i).2.2.2).tail).map fun c ↦
        (c, (fcF i).2.1, 2 + polyNormInfL (fcF i).1.1)).length := by
    rwa [← hplaces_flat]
  have hres := haux (List.finRange factors.length) j.val hj_flat j.isLt (hrad_len.symm ▸ j.isLt)
  simpa [hplaces_flat] using hres

private lemma exists_nat_ceil_bound {r : ℕ} (f g : Fin r → Fin r → ℝ) :
    ∃ L : ℕ, ∀ i j : Fin r, |f i j| ≤ (L : ℝ) ∧ |g i j| ≤ (L : ℝ) := by
  let L : ℕ :=
    (Finset.univ : Finset (Fin r × Fin r)).sup fun p ↦
      max (Nat.ceil |f p.1 p.2|) (Nat.ceil |g p.1 p.2|)
  refine ⟨L, fun i j ↦ ?_⟩
  have hsup : max (Nat.ceil |f i j|) (Nat.ceil |g i j|) ≤ L :=
    Finset.le_sup (f := fun p : Fin r × Fin r ↦
      max (Nat.ceil |f p.1 p.2|) (Nat.ceil |g p.1 p.2|)) (Finset.mem_univ (i, j))
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hsup),
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hsup)⟩

/-- **Completeness of `CertValid`**: every rationally cyclic unimodular matrix `g : GL (Fin n) ℤ`
(`1 ≤ n`) with no integral cyclic vector admits a valid `CompanionCert`. -/
theorem certValid_complete {n : ℕ} (hn : 1 ≤ n) (g : GL (Fin n) ℤ)
    {v₀ : Fin n → ℤ}
    (hv₀ : (PaperLib.Matrix.krylovMatrix (g : _root_.Matrix (Fin n) (Fin n) ℤ) v₀).det ≠ 0)
    (hno : ∀ v : Fin n → ℤ,
      ¬ IsUnit (PaperLib.Matrix.krylovMatrix (g : _root_.Matrix (Fin n) (Fin n) ℤ) v).det) :
    ∃ cert : CompanionCert,
      CertValid (PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ)) cert := by
  set A : _root_.Matrix (Fin n) (Fin n) ℤ := (g : _root_.Matrix (Fin n) (Fin n) ℤ)
  set L : List (List ℤ) := PaperLib.Matrix.toListList A
  have hL_len : L.length = n := PaperLib.Matrix.length_toListList A
  have hf_m : A.charpoly.Monic := _root_.Matrix.charpoly_monic A
  have hf_d : 1 ≤ A.charpoly.natDegree := by
    rw [_root_.Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn
  obtain ⟨factors, a, b, c, rootsData, units, hfac_props, _hnodup, hf_prod, hc_pos, hbez,
    hroots_props, hunits_bez, hM_det_ne⟩ :=
    exists_factorization_and_units hf_m hf_d
  let nonOmitted : List ℂ :=
    (List.finRange factors.length).flatMap fun i ↦
      ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
  let r := nonOmitted.length
  let M_log : _root_.Matrix (Fin r) (Fin r) ℝ :=
    _root_.Matrix.of fun i j : Fin r ↦
      Real.log ‖Polynomial.eval (nonOmitted[j]) ((units i).1.map (Int.castRingHom ℂ))‖
  obtain ⟨η_inv, ic, hη_inv_pos, hic_sound⟩ := exists_invCert M_log hM_det_ne
  obtain ⟨hrad_len, hrad_bound⟩ := certComplete_rad_bound hfac_props hf_prod hroots_props
  let nonOmRadii : List ℕ :=
    (List.finRange factors.length).flatMap fun i ↦
      (((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail).map fun _ ↦
        2 + polyNormInfL (ofPoly (factors[i]).1)
  -- For every (i, j) : Fin r × Fin r, obtain δ₀(i, j) > 0 from exists_logEntry_near
  have hex_log_δ : ∀ i j : Fin r,
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (c : CQPair) (δ : QPair),
        cqValid c → qValid δ → 0 < qVal δ → qVal δ ≤ 1 → qVal δ < δ₀ →
        ‖nonOmitted[j] - cqVal c‖ < qVal δ →
        ∃ le : LogEntryCert,
          qValid le.2.1.1 ∧ qValid le.2.1.2 ∧
          |qVal le.2.1.1 - M_log i j| < η_inv ∧
          |qVal le.2.1.2 - M_log i j| < η_inv ∧
          ∀ L_entry : ℕ, |qVal le.2.1.1| ≤ (L_entry : ℝ) → |qVal le.2.1.2| ≤ (L_entry : ℝ) →
            LogEntryValid (ofPoly (units i).1) c δ (nonOmRadii[j.val]'(hrad_len.symm ▸ j.isLt))
              L_entry le := by
    intro i j
    have ⟨hRj_ge, hzR, hz_f⟩ := hrad_bound j
    have hu_ne : Polynomial.eval (nonOmitted[j])
        ((toPoly (ofPoly (units i).1)).map (Int.castRingHom ℂ)) ≠ 0 := by
      rw [toPoly_ofPoly]
      intro h0
      have hz_f' : Polynomial.eval (nonOmitted[j]) (A.charpoly.map (Int.castRingHom ℂ)) = 0 :=
        hz_f
      have h1 := congrArg (fun P ↦ Polynomial.eval (nonOmitted[j])
        (P.map (Int.castRingHom ℂ))) (hunits_bez i)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_one, hz_f', mul_zero, add_zero] at h1
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hres := exists_logEntry_near (ofPoly (units i).1) hRj_ge hzR hu_ne hη_inv_pos
    simpa only [toPoly_ofPoly, M_log, _root_.Matrix.of_apply] using hres
  choose δ_mat hδ_mat_pos hδ_mat_spec using hex_log_δ
  -- Choose a single positive δ_max ≤ all δ_mat i j
  have hex_δmax : ∃ δ_max : ℝ, 0 < δ_max ∧ ∀ i j : Fin r, δ_max ≤ δ_mat i j := by
    by_cases hr0 : r = 0
    · exact ⟨1, zero_lt_one, fun i ↦ by cases i with | mk val isLt => omega⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
      obtain ⟨p, _, hp_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin r × Fin r))
          (fun p ↦ δ_mat p.1 p.2) Finset.univ_nonempty
      exact ⟨δ_mat p.1 p.2, hδ_mat_pos p.1 p.2, fun i j ↦ hp_min (i, j) (Finset.mem_univ _)⟩
  obtain ⟨δ_max, hδ_max_pos, hδ_max_le⟩ := hex_δmax
  -- Build a valid FactorCert for each factor with δ < δ_max
  have hex_fc : ∀ i : Fin factors.length,
      ∃ fc : FactorCert,
        fc.1.1 = ofPoly (factors[i]).1 ∧
        fc.1.2 = (factors[i]).2 ∧
        qVal fc.2.1 < δ_max ∧
        fc.2.2.1.length = (rootsData i).1.length ∧
        fc.2.2.2.length = (rootsData i).2.length ∧
        FactorCertValid fc ∧
        (∀ k (hk : k < (rootsData i).1.length) (hk' : k < fc.2.2.1.length),
          ‖((rootsData i).1[k] : ℂ) - cqVal (cqOfReal (fc.2.2.1[k]'hk'))‖ < qVal fc.2.1) ∧
        (∀ k (hk : k < (rootsData i).2.length) (hk' : k < fc.2.2.2.length),
          ‖(rootsData i).2[k] - cqVal (fc.2.2.2[k]'hk')‖ < qVal fc.2.1) := by
    intro i
    have hf_p := hfac_props factors[i] (List.getElem_mem i.isLt)
    have hr_p := hroots_props i
    exact exists_factorCert hf_p.1 hf_p.2.2.1 hf_p.2.2.2 hr_p.1 hr_p.2.1 hr_p.2.2.1
      hr_p.2.2.2.1 hr_p.2.2.2.2.1 hr_p.2.2.2.2.2 hδ_max_pos
  choose fcF hfc_p hfc_e hfc_δlt hfc_relen hfc_cxlen hfc_valid hfc_re_dist hfc_cx_dist using hex_fc
  let fcList : List FactorCert := List.ofFn fcF
  obtain ⟨hplaces_len, _hrad_len2, hplace_data⟩ :=
    certComplete_place_data hfc_p hfc_δlt hfc_relen hfc_cxlen hfc_valid hfc_re_dist hfc_cx_dist
  -- Build LogEntryCert matrix logBounds and choose L_entry
  have hex_le : ∀ i j : Fin r,
      ∃ le : LogEntryCert,
        qValid le.2.1.1 ∧ qValid le.2.1.2 ∧
        |qVal le.2.1.1 - M_log i j| < η_inv ∧
        |qVal le.2.1.2 - M_log i j| < η_inv ∧
        ∀ L_entry : ℕ, |qVal le.2.1.1| ≤ (L_entry : ℝ) → |qVal le.2.1.2| ≤ (L_entry : ℝ) →
          let pl := (nonOmittedCenters fcList).getD j.val (cqOfInt 0, (1, 1), 2)
          LogEntryValid (ofPoly (units i).1) pl.1 pl.2.1 pl.2.2 L_entry le := by
    intro i j
    obtain ⟨hc, hδv, hδpos, hδle1, hδlt, hdist, hReq⟩ := hplace_data j
    obtain ⟨le, hlv, hhv, hlo, hhi, hvalid⟩ :=
      hδ_mat_spec i j _ _ hc hδv hδpos hδle1 (hδlt.trans_le (hδ_max_le i j)) hdist
    refine ⟨le, hlv, hhv, hlo, hhi, fun L_entry h1 h2 ↦ ?_⟩
    dsimp only
    rw [hReq]
    exact hvalid L_entry h1 h2
  choose leMat hle_lv hle_hv hle_lo hle_hi hle_valid using hex_le
  let logBounds : List (List LogEntryCert) :=
    List.ofFn fun i : Fin r ↦ List.ofFn fun j : Fin r ↦ leMat i j
  obtain ⟨L_entry, hLe_ge⟩ := exists_nat_ceil_bound
    (fun i j : Fin r ↦ qVal (leMat i j).2.1.1) (fun i j : Fin r ↦ qVal (leMat i j).2.1.2)
  -- Assemble the complete CompanionCert
  let unitsList : List UnitCert :=
    List.ofFn fun i : Fin r ↦ (ofPoly (units i).1, ofPoly (units i).2.1, ofPoly (units i).2.2)
  let cert : CompanionCert :=
    (List.ofFn v₀, fcList, ((ofPoly a, ofPoly b), c), unitsList, logBounds, ic, L_entry)
  -- Key polynomial identities for fcList
  have hf_eq_cert : toPoly (factorProdPoly fcList) = A.charpoly := by
    rw [factorProdPoly_def, toPoly_polyProdL, List.map_map, hf_prod]
    congr 1
    refine List.ext_getElem (by simp [fcList]) fun k hk₁ hk₂ ↦ ?_
    simp only [fcList, List.getElem_map, List.getElem_ofFn, Function.comp_def]
    rw [toPoly_polyPowL, hfc_p ⟨k, by simpa using hk₂⟩,
      hfc_e ⟨k, by simpa using hk₂⟩, toPoly_ofPoly]
    rfl
  have hfRed_eq_cert : toPoly (factorRedPoly fcList) = (factors.map Prod.fst).prod := by
    rw [factorRedPoly_def, toPoly_polyProdL, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [fcList]) fun k hk₁ hk₂ ↦ ?_
    simp only [fcList, List.getElem_map, List.getElem_ofFn, Function.comp_def]
    rw [hfc_p ⟨k, by simpa using hk₂⟩, toPoly_ofPoly]
    rfl
  refine ⟨cert, ?_⟩
  refine ⟨(PaperLib.Matrix.isUnimodularList_def L).mpr ⟨n, g, rfl⟩,
    by rw [hL_len]; exact hn,
    by simp [cert, hL_len],
    by rw [PaperLib.Matrix.listDet_listKrylov_toListList]; exact hv₀,
    ?_, ?_, ?_, ?_, hc_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1 ≤ fcList.length
    simp only [cert, fcList, List.length_ofFn]
    by_contra h0
    have hfl0 : factors.length = 0 := by omega
    have hfnil : factors = [] := List.eq_nil_of_length_eq_zero hfl0
    rw [hfnil] at hf_prod
    simp only [List.map_nil, List.prod_nil] at hf_prod
    rw [hf_prod, Polynomial.natDegree_one] at hf_d
    omega
  · -- ∀ fc ∈ fcList, FactorCertValid fc
    intro fc hfc
    rcases List.mem_ofFn.mp hfc with ⟨i, rfl⟩
    exact hfc_valid i
  · -- sum of degrees * exponents = n
    rw [hL_len]
    have hdeg_char : A.charpoly.natDegree = n := by
      rw [_root_.Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [← hdeg_char, ← hf_eq_cert, factorProdPoly_def, toPoly_polyProdL, List.map_map]
    simp only [Function.comp_def]
    have hmon : ∀ p ∈ fcList.map fun fc ↦ toPoly (polyPowL fc.1.1 fc.1.2), p.Monic := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨fc, hfc, rfl⟩
      rcases List.mem_ofFn.mp hfc with ⟨i, rfl⟩
      rw [toPoly_polyPowL, hfc_p i, toPoly_ofPoly]
      exact (hfac_props factors[i] (List.getElem_mem i.isLt)).1.pow _
    have hprod_monic : ∀ ps : List (Polynomial ℤ), (∀ p ∈ ps, p.Monic) → ps.prod.Monic := by
      intro ps
      induction ps with
      | nil => intro _; exact Polynomial.monic_one
      | cons q qs ih =>
        intro h
        exact (h q (by simp)).mul (ih fun x hx ↦ h x (by simp [hx]))
    have hprod_deg : ∀ ps : List (Polynomial ℤ), (∀ p ∈ ps, p.Monic) →
        ps.prod.natDegree = (ps.map Polynomial.natDegree).sum := by
      intro ps
      induction ps with
      | nil => intro _; simp
      | cons p ps ih =>
        intro h
        have hp1 := h p (by simp)
        have hps_m := hprod_monic ps fun q hq ↦ h q (by simp [hq])
        simp only [List.prod_cons, List.map_cons, List.sum_cons]
        rw [hp1.natDegree_mul hps_m, ih fun q hq ↦ h q (by simp [hq])]
    rw [hprod_deg _ hmon, List.map_map]
    congr 1
    refine List.map_congr_left fun fc hfc ↦ ?_
    rcases List.mem_ofFn.mp hfc with ⟨i, rfl⟩
    simp only [Function.comp_def]
    have hpm : (factors[i]).1.Monic := (hfac_props factors[i] (List.getElem_mem i.isLt)).1
    have hlen_p := ofPoly_monic_length hpm
    rw [toPoly_polyPowL, hfc_p i, toPoly_ofPoly, hpm.natDegree_pow, hlen_p.1,
      Nat.add_sub_cancel, mul_comm]
  · -- Agreement with charpoly at k = 0, ..., n - 1
    intro k hk
    rw [hL_len, polyEvalZ_eq, hf_eq_cert, PaperLib.Matrix.listShiftDiag_toListList,
      PaperLib.Matrix.listDet_toListList, signPow_def, intPow_eq]
    have hev_det : Polynomial.eval (Int.ofNat k) A.charpoly =
        ((_root_.Matrix.charmatrix A).map (Polynomial.evalRingHom (Int.ofNat k))).det := by
      rw [_root_.Matrix.charpoly, ← Polynomial.coe_evalRingHom,
        RingHom.map_det (Polynomial.evalRingHom (Int.ofNat k)) (_root_.Matrix.charmatrix A)]
      rfl
    rw [hev_det]
    have hmat : ((_root_.Matrix.charmatrix A).map (Polynomial.evalRingHom (Int.ofNat k))) =
        -(A - (Int.ofNat k) • (1 : _root_.Matrix (Fin n) (Fin n) ℤ)) := by
      ext i j
      simp only [_root_.Matrix.map_apply, _root_.Matrix.charmatrix_apply,
        Polynomial.coe_evalRingHom, _root_.Matrix.neg_apply, _root_.Matrix.sub_apply,
        _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, _root_.Matrix.det_neg, Fintype.card_fin]
  · -- Bézout identity for fRed
    rw [polyEqL_iff, toPoly_polyAddL, toPoly_polyMulL, toPoly_polyMulL, toPoly_polyDerivL,
      toPoly_ofPoly, toPoly_ofPoly, hfRed_eq_cert]
    simpa [toPoly_cons] using hbez
  · -- unitsList.length = places.length
    simp only [cert, unitsList, List.length_ofFn]
    exact hplaces_len.symm
  · -- unit Bézout identities mod f
    intro uvq huvq
    rcases List.mem_ofFn.mp huvq with ⟨i, rfl⟩
    rw [polyEqL_iff, toPoly_polyMulL, toPoly_polyAddL, toPoly_polyMulL, toPoly_ofPoly,
      toPoly_ofPoly, toPoly_ofPoly, hf_eq_cert]
    have h1 : toPoly ([1] : PolyList) = 1 := by simp [toPoly_cons]
    simpa [h1] using hunits_bez i
  · -- logBounds.length = places.length
    simp only [cert, logBounds, List.length_ofFn]
    exact hplaces_len.symm
  · -- every row of logBounds has length places.length
    intro row hrow
    rcases List.mem_ofFn.mp hrow with ⟨i, rfl⟩
    simp only [List.length_ofFn]
    exact hplaces_len.symm
  · -- LogEntryValid for all i, j
    intro i hi j hj
    have hi' : i < r := by rw [hplaces_len] at hi; exact List.mem_range.mp hi
    have hj' : j < r := by rw [hplaces_len] at hj; exact List.mem_range.mp hj
    let fi : Fin r := ⟨i, hi'⟩
    let fj : Fin r := ⟨j, hj'⟩
    have hu_get : (unitsList.getD i ([], [], [])).1 = ofPoly (units fi).1 := by
      simp [unitsList, List.getD_eq_getElem?_getD, hi', fi]
    have hle_get : (logBounds.getD i []).getD j
        (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1) = leMat fi fj := by
      simp [logBounds, List.getD_eq_getElem?_getD, hi', hj', fi, fj]
    rw [hu_get, hle_get]
    exact hle_valid fi fj L_entry (hLe_ge fi fj).1 (hLe_ge fi fj).2
  · -- InvCertValid
    rw [hplaces_len]
    refine hic_sound logBounds fun i j ↦ ?_
    have hle_get : (logBounds.getD i.val []).getD j.val
        (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1) = leMat i j := by
      simp [logBounds, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
    dsimp only
    rw [hle_get]
    exact ⟨hle_lv i j, hle_hv i j, hle_lo i j, hle_hi i j⟩
  · -- Finite box check holds trivially from hno
    intro v hv
    have hv_len : v.length = n := by
      rw [hL_len] at hv
      exact (PaperLib.Matrix.mem_listBox_iff _ _ _ _).mp hv |>.1
    let vf : Fin n → ℤ := fun i ↦ v.getD i.val 0
    have hvf_ofFn : List.ofFn vf = v := by
      refine List.ext_getElem (by simp [hv_len]) fun k hk₁ hk₂ ↦ ?_
      simp [vf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
    rw [← hvf_ofFn, PaperLib.Matrix.listDet_listKrylov_toListList]
    have hnu := hno vf
    exact ⟨fun h1 ↦ hnu (Int.isUnit_iff.mpr (Or.inl h1)),
      fun h1 ↦ hnu (Int.isUnit_iff.mpr (Or.inr h1))⟩

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∨ q a := by
  obtain ⟨k, pk, hk⟩ := Partrec.merge hp hq fun _ _ _ _ _ ↦ rfl
  refine pk.of_eq fun a ↦ Part.ext fun u ↦ ?_
  rw [hk]
  simp

/-- Recognizing list-encoded unimodular matrices whose free abelian mapping torus has rank `2` is
recursively enumerable (`REPred`). -/
theorem rePred_rank_eq_two :
    REPred fun L : List (List ℤ) ↦
      ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (freeAbelianMappingTorus g) = 2 := by
  refine PaperLib.Matrix.rePred_exists_krylov_unit.of_eq fun L ↦ ?_
  constructor
  · rintro ⟨hunim, hpos, v, hv_len, hdet⟩
    obtain ⟨n, g, rfl⟩ := (PaperLib.Matrix.isUnimodularList_def L).mp hunim
    have hn : 0 < n := by rwa [PaperLib.Matrix.length_toListList] at hpos
    have hv_len' : v.length = n := by rwa [PaperLib.Matrix.length_toListList] at hv_len
    let vf : Fin n → ℤ := fun i ↦ v.getD i.val 0
    have hvf_ofFn : List.ofFn vf = v := by
      refine List.ext_getElem (by simp [hv_len']) fun k hk₁ hk₂ ↦ ?_
      simp [vf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
    rw [← hvf_ofFn, PaperLib.Matrix.listDet_listKrylov_toListList] at hdet
    refine ⟨n, g, rfl,
      (PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff g).mpr
        ⟨hn, vf, Int.isUnit_iff.mpr hdet⟩⟩
  · rintro ⟨n, g, rfl, hrank⟩
    obtain ⟨hn, v, hv_unit⟩ :=
      (PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff g).mp hrank
    refine ⟨(PaperLib.Matrix.isUnimodularList_def _).mpr ⟨n, g, rfl⟩,
      by rwa [PaperLib.Matrix.length_toListList], List.ofFn v,
      by simp [PaperLib.Matrix.length_toListList], ?_⟩
    rw [PaperLib.Matrix.listDet_listKrylov_toListList]
    exact Int.isUnit_iff.mp hv_unit

/-- Recognizing list-encoded integer matrices that do NOT encode a unimodular matrix with rank-`2`
free abelian mapping torus is recursively enumerable (`REPred`). -/
theorem rePred_not_rank_eq_two :
    REPred fun L : List (List ℤ) ↦
      ¬ ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (freeAbelianMappingTorus g) = 2 := by
  have h1 : REPred fun L : List (List ℤ) ↦ ¬ PaperLib.Matrix.IsUnimodularList L :=
    PaperLib.Matrix.primrecPred_isUnimodularList.computablePred.not.to_re
  have h2 : REPred fun L : List (List ℤ) ↦ L.length = 0 :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 0)).computablePred.to_re
  have h3 : REPred fun L : List (List ℤ) ↦
      ∀ v ∈ PaperLib.Matrix.listBox 0 (L.length + 1) L.length,
        PaperLib.Matrix.listDet (PaperLib.Matrix.listKrylov L v) = 0 :=
    PaperLib.Matrix.computablePred_notCyclicGrid.to_re
  have h4 : REPred fun L : List (List ℤ) ↦ ∃ cert : CompanionCert, CertValid L cert :=
    rePred_exists_certValid
  refine (rePred_or h1 (rePred_or h2 (rePred_or h3 h4))).of_eq fun L ↦ ?_
  constructor
  · rintro (hnot_unim | hlen0 | hgrid0 | ⟨cert, hcert⟩) ⟨n, g, rfl, hrank⟩
    · exact hnot_unim ((PaperLib.Matrix.isUnimodularList_def _).mpr ⟨n, g, rfl⟩)
    · rw [PaperLib.Matrix.length_toListList] at hlen0
      have hn : 0 < n :=
        ((PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff g).mp
          hrank).1
      omega
    · obtain ⟨_, v, hv_unit⟩ :=
        (PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff g).mp
          hrank
      have hdet0 : (PaperLib.Matrix.krylovMatrix
          (g : _root_.Matrix (Fin n) (Fin n) ℤ) v).det = 0 := by
        refine PaperLib.Matrix.det_krylovMatrix_eq_zero_of_grid
          (g : _root_.Matrix (Fin n) (Fin n) ℤ) (fun w hw ↦ ?_) v
        have hw_mem : List.ofFn w ∈ PaperLib.Matrix.listBox 0 (n + 1) n := by
          rw [PaperLib.Matrix.mem_listBox_iff]
          refine ⟨by simp, fun a ha ↦ ?_⟩
          rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
          obtain ⟨hlo, hhi⟩ := hw i
          omega
        have h := hgrid0 (List.ofFn w) (by rwa [PaperLib.Matrix.length_toListList])
        rwa [PaperLib.Matrix.listDet_listKrylov_toListList] at h
      rw [hdet0] at hv_unit
      exact not_isUnit_zero hv_unit
    · obtain ⟨_, v, hv_unit⟩ :=
        (PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff g).mp
          hrank
      exact certValid_sound g hcert v hv_unit
  · intro hnot
    by_cases hunim : PaperLib.Matrix.IsUnimodularList L
    · obtain ⟨n, g, rfl⟩ := (PaperLib.Matrix.isUnimodularList_def L).mp hunim
      by_cases hn0 : n = 0
      · right; left; rw [PaperLib.Matrix.length_toListList, hn0]
      · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hno : ∀ v : Fin n → ℤ,
            ¬ IsUnit (PaperLib.Matrix.krylovMatrix
              (g : _root_.Matrix (Fin n) (Fin n) ℤ) v).det := fun v hv ↦ by
          refine hnot ⟨n, g, rfl, ?_⟩
          exact (PaperLib.GroupTheory.SemidirectProduct.rank_freeAbelianMappingTorus_eq_two_iff
            g).mpr ⟨hn_pos, v, hv⟩
        by_cases hgrid : ∀ v ∈ PaperLib.Matrix.listBox 0 (n + 1) n,
            PaperLib.Matrix.listDet
              (PaperLib.Matrix.listKrylov
                (PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ)) v) = 0
        · right; right; left
          rwa [PaperLib.Matrix.length_toListList]
        · push Not at hgrid
          obtain ⟨v_list, hv_mem, hv_ne⟩ := hgrid
          have hv_len : v_list.length = n :=
            ((PaperLib.Matrix.mem_listBox_iff _ _ _ _).mp hv_mem).1
          let v₀ : Fin n → ℤ := fun i ↦ v_list.getD i.val 0
          have hv₀_ofFn : List.ofFn v₀ = v_list := by
            refine List.ext_getElem (by simp [hv_len]) fun k hk₁ hk₂ ↦ ?_
            simp [v₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
          rw [← hv₀_ofFn, PaperLib.Matrix.listDet_listKrylov_toListList] at hv_ne
          right; right; right
          exact certValid_complete hn_pos g hv_ne hno
    · exact Or.inl hunim

/-- **Levitt–Metaftsis Decidability Theorem** (proved under standard Lean axioms): recognizing
list-encoded unimodular matrices `g : GL (Fin n) ℤ` whose free abelian mapping torus
`freeAbelianMappingTorus g` has rank `2` is decidable (`ComputablePred`). -/
theorem computablePred_rank_eq_two :
    ComputablePred fun L : List (List ℤ) ↦
      ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        PaperLib.Matrix.toListList (g : _root_.Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (freeAbelianMappingTorus g) = 2 :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_rank_eq_two, rePred_not_rank_eq_two⟩

end CompletenessAndDecidability

end PaperLib.FreeByCyclic
