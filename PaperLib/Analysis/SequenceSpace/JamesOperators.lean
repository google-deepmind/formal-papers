/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.JamesSpace
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Operator Ideals and Bidual Quotient Homomorphism on James Spaces

This module establishes the dual, bidual, and operator-ideal properties of the quasi-reflexive James
Banach spaces `JamesSpace 𝕜 p` (`1 < p < ∞`, `[RCLike 𝕜]`):

* **Disjoint block estimates and shrinking basis**: upper and lower $p$-variation norm bounds for
  disjointly supported block vectors (`norm_sum_disjoint_blocks_le`,
  `sum_rpow_le_norm_rpow_disjoint_blocks`), shrinkingness (`isShrinking_schauderBasis`), failure of
  bounded completeness and reflexivity (`not_isBoundedlyComplete_schauderBasis`,
  `not_surjective_inclusionInDoubleDual`), and codimension-one decomposition of the bidual
  (`exists_eq_smul_bidualLimit_add_inclusionInDoubleDual`).
* **Berkson–Porta / Edelstein–Mityagin homomorphism**: the unital `𝕜`-algebra homomorphism
  `bidualQuotAlgHom : (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) →ₐ[𝕜] 𝕜` with exact kernel equal to the
  weakly compact operators (`bidualQuotAlgHom_eq_zero_iff_isWeaklyCompact`), vanishing on compact
  and inessential operators (`bidualQuotAlgHom_eq_zero_of_isCompactOperator`,
  `bidualQuotAlgHom_eq_zero_of_forall_isFredholm_id_sub_comp`), `2 × 2` matrix amplification
  (`bidualQuotMatrixAlgHom`), and nontriviality of the kernel
  (`exists_ne_zero_bidualQuotAlgHom_eq_zero`).
* **Loy–Willis compactness theorem (1989, Theorem 4.5)**: for `1 < p < q`, every continuous linear
  operator `T : JamesSpace 𝕜 q →L[𝕜] JamesSpace 𝕜 p` is compact (`isCompactOperator_of_lt`).
-/

public section

noncomputable section

open Filter Function Metric NormedSpace Set Topology
open scoped NNReal ENNReal

namespace SequenceSpace

namespace JamesSpace

/-! ### Section 1: Disjoint block upper and lower bounds in `JamesSpace 𝕜 p` -/

section DisjointBlocks

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 < p)]

private lemma one_lt_p : (1 : ℝ) < p := Fact.out

private lemma p_pos : (0 : ℝ) < p := lt_trans zero_lt_one one_lt_p

private lemma one_le_p : (1 : ℝ) ≤ p := (one_lt_p (p := p)).le

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma tupleENorm_eq_ofReal_cycle (x : ℕ → 𝕜) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    tupleENorm p m x = ENNReal.ofReal
      (((1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := p_pos (p := p)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [tupleENorm_eq_cycleNext, ← ENNReal.ofReal_rpow_of_nonneg hnn (one_div_pos.2 hp0).le]
  congr 1; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

private lemma varENorm_le_of_cycle_sum_le {x : ℕ → 𝕜} {B : ℝ}
    (h : ∀ {k : ℕ} (m : Fin (k + 1) ↪o ℕ),
      (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ ^ p ≤ B) :
    varENorm p x ≤ ENNReal.ofReal (B ^ (1 / p)) :=
  varENorm_le_iff.2 fun _ m ↦ by
    rw [tupleENorm_eq_ofReal_cycle (p := p)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (h m) (one_div_pos.2 (p_pos (p := p))).le)

private lemma norm_rpow_le_of_cycle_sum_le (x : JamesSpace 𝕜 p) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ {k : ℕ} (m : Fin (k + 1) ↪o ℕ),
      (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ ^ p ≤ B) :
    ‖x‖ ^ p ≤ B := by
  have hp0 : 0 < p := p_pos (p := p)
  have hnorm : ‖x‖ ≤ B ^ (1 / p) := by
    rw [norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (varENorm_le_of_cycle_sum_le h)).trans_eq (ENNReal.toReal_ofReal (Real.rpow_nonneg hB _))
  calc ‖x‖ ^ p ≤ (B ^ (1 / p)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
    _ = B := by rw [← Real.rpow_mul hB, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma proj_sub_proj_supp (x : JamesSpace 𝕜 p) {A B n : ℕ} (hAB : A ≤ B)
    (hn : ¬(A ≤ n ∧ n < B)) :
    ((schauderBasis 𝕜 p).proj B x - (schauderBasis 𝕜 p).proj A x) n = 0 := by
  rw [sub_apply, SchauderBasis.proj_apply, SchauderBasis.proj_apply]
  simp only [schauderBasis_coord_apply, schauderBasis_apply, finset_range_sum_smul_basisVec_apply]
  by_cases h1 : n < A
  · simp [h1, lt_of_lt_of_le h1 hAB]
  · simp [h1, show ¬(n < B) from fun h2 ↦ hn ⟨Nat.le_of_not_lt h1, h2⟩]

private lemma norm_proj_sub_proj_le (x : JamesSpace 𝕜 p) (A B : ℕ) :
    ‖(schauderBasis 𝕜 p).proj B x - (schauderBasis 𝕜 p).proj A x‖ ≤ 2 * ‖x‖ := by
  have hle (n : ℕ) : ‖(schauderBasis 𝕜 p).proj n x‖ ≤ ‖x‖ :=
    ((schauderBasis 𝕜 p).proj n).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_schauderBasis_proj_le_one 𝕜 p n))
  linarith [norm_sub_le ((schauderBasis 𝕜 p).proj B x) ((schauderBasis 𝕜 p).proj A x), hle B, hle A]

private lemma cycle_sum_on_block_le (z : JamesSpace 𝕜 p) {a b k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦
        (a ≤ m i ∧ m i < b) ∧ (a ≤ m (cycleNext i) ∧ m (cycleNext i) < b)),
      ‖z (m (cycleNext i)) - z (m i)‖ ^ p ≤ 2 * ‖z‖ ^ p := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ a ≤ m i ∧ m i < b
  let E : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦
    (a ≤ m i ∧ m i < b) ∧ (a ≤ m (cycleNext i) ∧ m (cycleNext i) < b)
  by_cases hSne : S.Nonempty
  · obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 :=
      ⟨S.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 hSne)).symm⟩
    let eS : Fin (c + 1) ≃o S := S.orderIsoOfFin hc
    let mS : Fin (c + 1) ↪o ℕ := OrderEmbedding.ofStrictMono (fun j ↦ m (eS j).val)
      (fun u v huv ↦ m.strictMono (eS.strictMono huv))
    have hiS {i : Fin (k + 1)} (hi : i ∈ E) : i ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
    have hcnS {i : Fin (k + 1)} (hi : i ∈ E) : cycleNext i ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.2⟩
    have hsucc_eq {i : Fin (k + 1)} (hi : i ∈ E) :
        eS.symm ⟨cycleNext i, hcnS hi⟩ = cycleNext (eS.symm ⟨i, hiS hi⟩) := by
      set u : Fin (c + 1) := eS.symm ⟨i, hiS hi⟩
      set v : Fin (c + 1) := eS.symm ⟨cycleNext i, hcnS hi⟩
      have hu_val : (eS u).val = i := by simp [u]
      have hv_val : (eS v).val = cycleNext i := by simp [v]
      by_cases hik : i.val < k
      · have hcn : (cycleNext i).val = i.val + 1 := by rw [cycleNext_of_lt hik]
        have huv : u < v := by
          rw [← eS.lt_iff_lt, ← Subtype.coe_lt_coe, hu_val, hv_val, Fin.lt_def, hcn]; omega
        have huc : u.val < c := by have := v.isLt; omega
        apply Fin.ext; rw [show (cycleNext u).val = u.val + 1 by rw [cycleNext_of_lt huc]]
        by_contra hne
        have hlt : u.val + 1 < v.val := lt_of_le_of_ne huv (Ne.symm hne)
        let mid : Fin (c + 1) := ⟨u.val + 1, by have := v.isLt; omega⟩
        have hm1 : i < (eS mid).val := by
          rw [← hu_val, Subtype.coe_lt_coe, eS.lt_iff_lt]
          exact Fin.lt_def.2 (by dsimp [mid]; omega)
        have hm2 : (eS mid).val < cycleNext i := by
          rw [← hv_val, Subtype.coe_lt_coe, eS.lt_iff_lt]; exact Fin.lt_def.2 hlt
        rw [Fin.lt_def] at hm1 hm2; rw [hcn] at hm2; omega
      · have hiL : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        have hcn : cycleNext i = 0 := by rw [hiL, cycleNext_last]
        have hu_max : u = Fin.last c := le_antisymm (Fin.le_last u)
          (by rw [← eS.le_iff_le, ← Subtype.coe_le_coe, hu_val, hiL]; exact Fin.le_last _)
        have hv_min : v = 0 := le_antisymm
          (by rw [← eS.le_iff_le, ← Subtype.coe_le_coe, hv_val, hcn]; exact Fin.zero_le _)
          (Fin.zero_le v)
        rw [hu_max, hv_min, cycleNext_last]
    let φ : E ↪ Fin (c + 1) :=
      ⟨fun x ↦ eS.symm ⟨x.val, hiS x.property⟩, fun x y h ↦ Subtype.ext <| by
        have h1 := congrArg (fun w ↦ (eS w).val) h; simpa using h1⟩
    calc ∑ i ∈ E, ‖z (m (cycleNext i)) - z (m i)‖ ^ p
        = ∑ x ∈ E.attach, ‖z (m (cycleNext x.val)) - z (m x.val)‖ ^ p :=
          (Finset.sum_attach E _).symm
      _ = ∑ j ∈ E.attach.map φ, ‖z (mS (cycleNext j)) - z (mS j)‖ ^ p := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
          have h1 : mS (φ ⟨i, hi⟩) = m i := by change m (eS (eS.symm ⟨i, hiS hi⟩)).val = m i; simp
          have h2 : mS (cycleNext (φ ⟨i, hi⟩)) = m (cycleNext i) := by
            change m (eS (cycleNext (eS.symm ⟨i, hiS hi⟩))).val = m (cycleNext i)
            rw [← hsucc_eq hi]; simp
          rw [h1, h2]
      _ ≤ ∑ j : Fin (c + 1), ‖z (mS (cycleNext j)) - z (mS j)‖ ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * ‖z‖ ^ p := cycle_sum_le_two_mul_norm_rpow z mS
  · have hE : E = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦
      hSne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩⟩
    change ∑ i ∈ E, _ ≤ _; rw [hE, Finset.sum_empty]; positivity

/-- **Disjoint block upper bound** in `JamesSpace 𝕜 p`: if `z_0, …, z_{N-1}` are supported on
pairwise disjoint intervals `[a_r, b_r)`, then
`‖∑_{r < N} z_r‖ ^ p ≤ 2 ^ (p + 1) * ∑_{r < N} ‖z_r‖ ^ p`. -/
theorem norm_rpow_sum_disjoint_blocks_le {N : ℕ} (z : Fin N → JamesSpace 𝕜 p) (a b : Fin N → ℕ)
    (hz_supp : ∀ (r : Fin N) (n : ℕ), ¬(a r ≤ n ∧ n < b r) → z r n = 0)
    (hdisj : Pairwise fun r s ↦ b r ≤ a s ∨ b s ≤ a r) :
    ‖∑ r : Fin N, z r‖ ^ p ≤ 2 ^ (p + 1) * ∑ r : Fin N, ‖z r‖ ^ p := by
  classical
  have hp0 : 0 < p := p_pos (p := p)
  let S : JamesSpace 𝕜 p := ∑ r : Fin N, z r
  have hdisj_mem {r s : Fin N} {n : ℕ} (hr : a r ≤ n ∧ n < b r) (hs : a s ≤ n ∧ n < b s) :
      r = s := by by_contra hne; rcases hdisj hne with h1 | h2 <;> omega
  have hS_in {r : Fin N} {n : ℕ} (hr : a r ≤ n ∧ n < b r) : S n = z r n := by
    rw [finset_sum_apply, Finset.sum_eq_single r]
    · exact fun s _ hs ↦ hz_supp s n fun hsn ↦ hs (hdisj_mem hsn hr)
    · simp
  have hS_out {n : ℕ} (hall : ∀ r, ¬(a r ≤ n ∧ n < b r)) : S n = 0 := by
    rw [finset_sum_apply]; exact Finset.sum_eq_zero fun r _ ↦ hz_supp r n (hall r)
  let B : ℝ := 2 ^ (p + 1) * ∑ r : Fin N, ‖z r‖ ^ p
  refine norm_rpow_le_of_cycle_sum_le S
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) fun {k} m ↦ ?_
  let inB (r : Fin N) (n : ℕ) : Prop := a r ≤ n ∧ n < b r
  let bnd (r : Fin N) (i : Fin (k + 1)) : ℝ :=
    (if inB r (m (cycleNext i)) ∧ ¬inB r (m i) then ‖z r (m (cycleNext i))‖ ^ p else 0) +
    (if inB r (m i) ∧ ¬inB r (m (cycleNext i)) then ‖z r (m i)‖ ^ p else 0)
  have hbnd_nn (r : Fin N) (i : Fin (k + 1)) : 0 ≤ bnd r i :=
    add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  have hS_rpow_le {u v : ℕ} (hnot_same : ∀ r, ¬(inB r u ∧ inB r v)) :
      ‖S u‖ ^ p ≤ ∑ r : Fin N, if inB r u ∧ ¬inB r v then ‖z r u‖ ^ p else 0 := by
    by_cases hex : ∃ r, inB r u
    · obtain ⟨r, hr⟩ := hex; rw [hS_in hr]
      exact (Finset.single_le_sum (f := fun s ↦ if inB s u ∧ ¬inB s v then ‖z s u‖ ^ p else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ r)).trans'
        (by simp [hr, show ¬inB r v from fun hv ↦ hnot_same r ⟨hr, hv⟩])
    · push Not at hex; rw [hS_out hex, norm_zero, Real.zero_rpow hp0.ne']
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hpointwise (i : Fin (k + 1)) :
      ‖S (m (cycleNext i)) - S (m i)‖ ^ p ≤
        (∑ r : Fin N, if inB r (m i) ∧ inB r (m (cycleNext i)) then
          ‖z r (m (cycleNext i)) - z r (m i)‖ ^ p else 0) + 2 ^ p * ∑ r : Fin N, bnd r i := by
    by_cases hsame : ∃ r : Fin N, inB r (m i) ∧ inB r (m (cycleNext i))
    · obtain ⟨r₀, hr₀⟩ := hsame
      have hsum1 : (∑ r : Fin N, if inB r (m i) ∧ inB r (m (cycleNext i)) then
          ‖z r (m (cycleNext i)) - z r (m i)‖ ^ p else 0) =
          ‖z r₀ (m (cycleNext i)) - z r₀ (m i)‖ ^ p := by
        rw [Finset.sum_eq_single r₀]; · simp [hr₀]
        · intro s _ hs; rw [ite_eq_right_iff]; exact fun ⟨hs1, _⟩ ↦ absurd (hdisj_mem hs1 hr₀.1) hs
        · simp
      rw [hS_in hr₀.2, hS_in hr₀.1, hsum1]
      linarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ p by positivity)
        (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hbnd_nn r i)]
    · have hsame' : ∀ r, ¬(inB r (m i) ∧ inB r (m (cycleNext i))) := not_exists.1 hsame
      have h3 : ‖S (m (cycleNext i)) - S (m i)‖ ^ p ≤
          2 ^ p * (‖S (m (cycleNext i))‖ ^ p + ‖S (m i)‖ ^ p) :=
        (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le).trans
          (add_rpow_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hp0.le)
      have h4 : ‖S (m (cycleNext i))‖ ^ p + ‖S (m i)‖ ^ p ≤ ∑ r : Fin N, bnd r i := by
        dsimp only [bnd]; rw [Finset.sum_add_distrib]
        exact add_le_add (hS_rpow_le fun r ⟨hcn, hi⟩ ↦ hsame' r ⟨hi, hcn⟩) (hS_rpow_le hsame')
      have hnn1 : 0 ≤ ∑ r : Fin N, if inB r (m i) ∧ inB r (m (cycleNext i)) then
          ‖z r (m (cycleNext i)) - z r (m i)‖ ^ p else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 ^ p by positivity)]
  have hexit_le (r : Fin N) : ∑ i : Fin (k + 1), bnd r i ≤ 2 * ‖z r‖ ^ p := by
    let Sr : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ inB r (m i)
    by_cases hSr : Sr.Nonempty
    · let u := Sr.min' hSr; let v := Sr.max' hSr
      have hu_in : inB r (m u) := (Finset.mem_filter.1 (Sr.min'_mem hSr)).2
      have hv_in : inB r (m v) := (Finset.mem_filter.1 (Sr.max'_mem hSr)).2
      have hmem_iff (i : Fin (k + 1)) : inB r (m i) ↔ u ≤ i ∧ i ≤ v :=
        ⟨fun hi ↦ ⟨Sr.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
          Sr.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩,
         fun ⟨h1, h2⟩ ↦ ⟨hu_in.1.trans (m.monotone h1), (m.monotone h2).trans_lt hv_in.2⟩⟩
      let prevu : Fin (k + 1) := if _ : u.val = 0 then Fin.last k else ⟨u.val - 1, by omega⟩
      have hentry (i : Fin (k + 1)) (hi : i ≠ prevu) :
          ¬(inB r (m (cycleNext i)) ∧ ¬inB r (m i)) := by
        rw [hmem_iff, hmem_iff]; rintro ⟨⟨h1, h2⟩, hnot⟩
        by_cases hik : i.val < k
        · have hcn : (cycleNext i).val = i.val + 1 := by rw [cycleNext_of_lt hik]
          have hne : i.val + 1 ≠ u.val := fun h ↦ hi (Fin.ext (by
            simp only [prevu, show ¬u.val = 0 by omega, ↓reduceDIte]; omega))
          simp only [Fin.le_def, hcn] at h1 h2 hnot; omega
        · have hiL : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hiL; rw [cycleNext_last] at h1
          exact hi (by simp [prevu, Nat.eq_zero_of_le_zero (Fin.le_def.1 h1)])
      have hexit (i : Fin (k + 1)) (hi : i ≠ v) :
          ¬(inB r (m i) ∧ ¬inB r (m (cycleNext i))) := by
        rw [hmem_iff, hmem_iff]; rintro ⟨⟨h1, h2⟩, hnot⟩
        have hlt : i.val < v.val := lt_of_le_of_ne (Fin.le_def.1 h2) (fun h ↦ hi (Fin.ext h))
        have hik : i.val < k := by have := v.isLt; omega
        have hcn : (cycleNext i).val = i.val + 1 := by rw [cycleNext_of_lt hik]
        simp only [Fin.le_def, hcn] at h1 hnot; omega
      dsimp only [bnd]; rw [Finset.sum_add_distrib]
      have hsingle {P : Fin (k + 1) → Prop} [DecidablePred P] (idx : Fin (k + 1))
          (f : Fin (k + 1) → ℕ) (hno : ∀ i, i ≠ idx → ¬P i) :
          (∑ i : Fin (k + 1), if P i then ‖z r (f i)‖ ^ p else 0) ≤ ‖z r‖ ^ p := by
        rw [Finset.sum_eq_single idx]
        · split_ifs
          · exact Real.rpow_le_rpow (norm_nonneg _) (coord_norm_le_norm (z r) _) hp0.le
          · positivity
        · exact fun i _ hi ↦ ite_eq_right (hno i hi)
        · simp
      linarith [hsingle prevu (fun i ↦ m (cycleNext i)) hentry, hsingle v (fun i ↦ m i) hexit]
    · have hall (i : Fin (k + 1)) : ¬inB r (m i) := fun hi ↦
        hSr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by dsimp [bnd]; simp [hall i, hall (cycleNext i)]]
      positivity
  have htot : ∑ i : Fin (k + 1), ‖S (m (cycleNext i)) - S (m i)‖ ^ p ≤ 2 * B := by
    calc ∑ i : Fin (k + 1), ‖S (m (cycleNext i)) - S (m i)‖ ^ p
        ≤ (∑ i : Fin (k + 1), ∑ r : Fin N, if inB r (m i) ∧ inB r (m (cycleNext i)) then
            ‖z r (m (cycleNext i)) - z r (m i)‖ ^ p else 0) +
          2 ^ p * ∑ i : Fin (k + 1), ∑ r : Fin N, bnd r i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = (∑ r : Fin N, ∑ i : Fin (k + 1), if inB r (m i) ∧ inB r (m (cycleNext i)) then
            ‖z r (m (cycleNext i)) - z r (m i)‖ ^ p else 0) +
          2 ^ p * ∑ r : Fin N, ∑ i : Fin (k + 1), bnd r i := by
          rw [Finset.sum_comm]; congr 2; exact Finset.sum_comm
      _ ≤ (∑ r : Fin N, 2 * ‖z r‖ ^ p) + 2 ^ p * (∑ r : Fin N, 2 * ‖z r‖ ^ p) :=
          add_le_add (Finset.sum_le_sum fun r _ ↦ by
            rw [← Finset.sum_filter]; exact cycle_sum_on_block_le _ _)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hexit_le r) (by positivity))
      _ ≤ (2 ^ p * ∑ r : Fin N, 2 * ‖z r‖ ^ p) + 2 ^ p * (∑ r : Fin N, 2 * ‖z r‖ ^ p) := by
          linarith [le_mul_of_one_le_left
            (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
              show (0 : ℝ) ≤ 2 * ‖z r‖ ^ p by positivity)
            (Real.one_le_rpow one_le_two hp0.le)]
      _ = 2 * B := by dsimp [B]; rw [← Finset.mul_sum, Real.rpow_add two_pos, Real.rpow_one]; ring
  linarith

/-- Norm form of `norm_rpow_sum_disjoint_blocks_le` when each block has norm at most `C`. -/
theorem norm_sum_disjoint_blocks_le {N : ℕ} (z : Fin N → JamesSpace 𝕜 p)
    (a b : Fin N → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hz_supp : ∀ (r : Fin N) (n : ℕ), ¬(a r ≤ n ∧ n < b r) → z r n = 0)
    (hz_norm : ∀ r : Fin N, ‖z r‖ ≤ C)
    (hdisj : Pairwise fun r s ↦ b r ≤ a s ∨ b s ≤ a r) :
    ‖∑ r : Fin N, z r‖ ≤ 2 ^ ((p + 1) / p) * C * (N : ℝ) ^ (1 / p) := by
  have hp0 : 0 < p := p_pos (p := p)
  have hsum_le : ∑ r : Fin N, ‖z r‖ ^ p ≤ (N : ℝ) * C ^ p :=
    (Finset.sum_le_sum fun r _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hz_norm r) hp0.le).trans_eq
      (by simp)
  have h2 : ‖∑ r : Fin N, z r‖ ^ p ≤ (2 ^ ((p + 1) / p) * C * (N : ℝ) ^ (1 / p)) ^ p := by
    calc ‖∑ r : Fin N, z r‖ ^ p
        ≤ 2 ^ (p + 1) * ((N : ℝ) * C ^ p) := (norm_rpow_sum_disjoint_blocks_le z a b hz_supp hdisj)
          |>.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = (2 ^ ((p + 1) / p) * C * (N : ℝ) ^ (1 / p)) ^ p := by
          rw [Real.mul_rpow (mul_nonneg (by positivity) hC) (by positivity),
            Real.mul_rpow (by positivity) hC, ← Real.rpow_mul zero_le_two,
            div_mul_cancel₀ _ hp0.ne', ← Real.rpow_mul (Nat.cast_nonneg N),
            one_div_mul_cancel hp0.ne', Real.rpow_one]; ring
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).1 h2

private lemma exists_supported_tuple_sum_ge (v : JamesSpace 𝕜 p) {C D : ℕ} (hC : 0 < C)
    {δ : ℝ} (hδ : 0 < δ) (hv_supp : ∀ n, ¬(C ≤ n ∧ n < D) → v n = 0) (hv : δ < ‖v‖) :
    ∃ (k' : ℕ) (m' : Fin (k' + 1) ↪o ℕ),
      (∀ i, C - 1 ≤ m' i ∧ m' i ≤ D) ∧
      2 * (δ / 2) ^ p ≤ ∑ j : Fin k', ‖v (m' j.succ) - v (m' j.castSucc)‖ ^ p := by
  classical
  have hp0 : 0 < p := p_pos (p := p)
  have hgt : ENNReal.ofReal δ < varENorm p v := by
    rw [← enorm_eq_varENorm, ← ofReal_norm]; exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans hv)).2 hv
  rw [varENorm_def, lt_iSup_iff] at hgt; obtain ⟨k, hk⟩ := hgt
  rw [lt_iSup_iff] at hk; obtain ⟨m, hm⟩ := hk
  have hcycle_gt : 2 * δ ^ p ≤ ∑ i : Fin (k + 1), ‖v (m (cycleNext i)) - v (m i)‖ ^ p := by
    rw [tupleENorm_eq_ofReal_cycle (p := p)] at hm
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖v (m (cycleNext i)) - v (m i)‖ ^ p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hlt : δ < ((1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖v (m (cycleNext i)) - v (m i)‖ ^ p) ^
        (1 / p) := by by_contra! hle; exact not_le_of_gt hm (ENNReal.ofReal_le_ofReal hle)
    have hr := Real.rpow_le_rpow hδ.le hlt.le hp0.le
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hr; linarith
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ C ≤ m i ∧ m i < D
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall (i : Fin (k + 1)) : v (m i) = 0 := hv_supp (m i) fun hi ↦ by
      have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩; simp [hemp] at this
    have h0 : ∑ i : Fin (k + 1), ‖v (m (cycleNext i)) - v (m i)‖ ^ p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall, hall, sub_self, norm_zero, Real.zero_rpow hp0.ne']
    linarith [Real.rpow_pos_of_pos hδ p]
  let u := S.min' hSne; let w := S.max' hSne
  have hu_in : C ≤ m u ∧ m u < D := (Finset.mem_filter.1 (S.min'_mem hSne)).2
  have hw_in : C ≤ m w ∧ m w < D := (Finset.mem_filter.1 (S.max'_mem hSne)).2
  have hmem_iff (i : Fin (k + 1)) : (C ≤ m i ∧ m i < D) ↔ u ≤ i ∧ i ≤ w :=
    ⟨fun hi ↦ ⟨S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩,
     fun ⟨h1, h2⟩ ↦ ⟨hu_in.1.trans (m.monotone h1), (m.monotone h2).trans_lt hw_in.2⟩⟩
  have huw : u.val ≤ w.val := Fin.le_def.1 (S.min'_le w (S.max'_mem hSne))
  have hwk_lt : w.val < k + 1 := w.isLt
  let c : ℕ := w.val - u.val
  have huwc : u.val + c = w.val := Nat.add_sub_of_le huw
  let raw : Fin (c + 3) → ℕ := fun j ↦
    if j.val = 0 then C - 1 else if h : j.val ≤ c + 1 then m ⟨u.val + (j.val - 1), by omega⟩ else D
  have hraw_0 : raw 0 = C - 1 := rfl
  have hraw_mid {r : ℕ} (hr1 : 0 < r) (hr2 : r ≤ c + 1) (hr3 : r < c + 3) :
      raw ⟨r, hr3⟩ = m ⟨u.val + (r - 1), by omega⟩ := by
    change (if r = 0 then _ else _) = _; rw [ite_eq_right hr1.ne', dite_eq_left hr2]
  have hraw_last : raw (Fin.last (c + 2)) = D := by
    change (if c + 2 = 0 then _ else if h : c + 2 ≤ c + 1 then _ else D) = D
    rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  have hraw_mono : StrictMono raw := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
    by_cases hj0 : j.val = 0
    · rw [show j.castSucc = 0 from Fin.ext hj0, hraw_0,
        show j.succ = ⟨1, by omega⟩ from Fin.ext (by simp [Fin.val_succ, hj0]),
        hraw_mid zero_lt_one (by omega) (by omega)]
      simp only [Nat.sub_self, add_zero, Fin.eta]; have := hu_in.1; omega
    · by_cases hjc : j.val < c + 1
      · rw [show j.castSucc = ⟨j.val, by omega⟩ from rfl, hraw_mid (by omega) (by omega) (by omega),
          show j.succ = ⟨j.val + 1, by omega⟩ from rfl, hraw_mid (by omega) (by omega) (by omega)]
        exact m.strictMono (Fin.lt_def.2 (by dsimp; omega))
      · have hj_eq : j.val = c + 1 := by have := j.isLt; omega
        rw [show j.castSucc = ⟨c + 1, by omega⟩ from Fin.ext hj_eq,
          hraw_mid (by omega) le_rfl (by omega),
          show j.succ = Fin.last (c + 2) from Fin.ext (by simp [Fin.val_succ, hj_eq]), hraw_last,
          show (⟨u.val + (c + 1 - 1), by omega⟩ : Fin (k + 1)) = w from Fin.ext (by dsimp; omega)]
        exact hw_in.2
  let m' : Fin (c + 2 + 1) ↪o ℕ := OrderEmbedding.ofStrictMono raw hraw_mono
  refine ⟨c + 2, m', fun i ↦ ⟨hraw_0.symm.le.trans (m'.monotone (Fin.zero_le i)),
    (m'.monotone (Fin.le_last i)).trans_eq hraw_last⟩, ?_⟩
  have hint_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ u.val ≤ i.val ∧ i.val < w.val),
      ‖v (m (cycleNext i)) - v (m i)‖ ^ p =
      ∑ r : Fin c, ‖v (m' ⟨r.val + 2, by omega⟩) - v (m' ⟨r.val + 1, by omega⟩)‖ ^ p := by
    let f : Fin c ↪ Fin (k + 1) := ⟨fun r ↦ ⟨u.val + r.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have h1 := congrArg Fin.val h; dsimp at h1; omega)⟩
    have hmap : Finset.univ.filter (fun i : Fin (k + 1) ↦ u.val ≤ i.val ∧ i.val < w.val) =
        Finset.univ.map f := by
      ext i; rw [Finset.mem_filter, Finset.mem_map]; simp only [Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - u.val, by omega⟩, Fin.ext ?_⟩, ?_⟩
      · change u.val + (i.val - u.val) = i.val; omega
      · rintro ⟨r, hr⟩; rw [← hr]
        change u.val ≤ u.val + r.val ∧ u.val + r.val < w.val; have := r.isLt; omega
    rw [hmap, Finset.sum_map]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfr_val : (f r).val = u.val + r.val := rfl
    have hfk : (f r).val < k := by rw [hfr_val]; have := r.isLt; omega
    have hcn : cycleNext (f r) = ⟨u.val + r.val + 1, by have := r.isLt; omega⟩ := by
      rw [cycleNext_of_lt hfk]; ext; dsimp; rw [hfr_val]
    have hm1 : m' ⟨r.val + 1, by omega⟩ = m (f r) := by
      change raw ⟨r.val + 1, _⟩ = m (f r); rw [hraw_mid (by omega) (by omega) (by omega)]
      exact congrArg m (Fin.ext (by dsimp [f]; omega))
    have hm2 : m' ⟨r.val + 2, by omega⟩ = m (cycleNext (f r)) := by
      rw [hcn]; change raw ⟨r.val + 2, _⟩ = _; rw [hraw_mid (by omega) (by omega) (by omega)]
      exact congrArg m (Fin.ext (by dsimp; omega))
    rw [hm1, hm2]
  let prevu : Fin (k + 1) := if _ : u.val = 0 then Fin.last k else ⟨u.val - 1, by omega⟩
  have hout_le : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬(u.val ≤ i.val ∧ i.val < w.val)),
      ‖v (m (cycleNext i)) - v (m i)‖ ^ p ≤ 2 ^ p * (‖v (m u)‖ ^ p + ‖v (m w)‖ ^ p) := by
    let outC := Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬(u.val ≤ i.val ∧ i.val < w.val))
    have hzero : ∀ i ∈ outC, i ∉ ({prevu, w} : Finset (Fin (k + 1))) →
        ‖v (m (cycleNext i)) - v (m i)‖ ^ p = 0 := by
      intro i hi hnot
      have hnot_in := (Finset.mem_filter.1 hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hi_out : ¬(u ≤ i ∧ i ≤ w) := fun ⟨h1, h2⟩ ↦
        hnot_in ⟨Fin.le_def.1 h1, lt_of_le_of_ne (Fin.le_def.1 h2) (fun heq ↦ hnot.2 (Fin.ext heq))⟩
      have hcn_out : ¬(u ≤ cycleNext i ∧ cycleNext i ≤ w) := by
        by_cases hik : i.val < k
        · have hcn : (cycleNext i).val = i.val + 1 := by rw [cycleNext_of_lt hik]
          have hne_u : i.val + 1 ≠ u.val := fun h ↦ hnot.1 (Fin.ext (by
            simp only [prevu, show ¬u.val = 0 by omega, ↓reduceDIte]; omega))
          have hne_w : i.val ≠ w.val := fun h ↦ hnot.2 (Fin.ext h)
          simp only [Fin.le_def, hcn] at hi_out ⊢; omega
        · have hiL : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hiL; rw [cycleNext_last]
          have hu0 : u.val ≠ 0 := fun h ↦ hnot.1 (by simp [prevu, h])
          have hwL : w.val ≠ k := fun h ↦ hnot.2 (Fin.ext h.symm)
          have hwk : w.val < k := lt_of_le_of_ne (Fin.is_le w) hwL
          simp only [Fin.le_def, Fin.val_zero]; omega
      rw [hv_supp _ (mt (hmem_iff _).1 hcn_out), hv_supp _ (mt (hmem_iff _).1 hi_out),
        sub_self, norm_zero, Real.zero_rpow hp0.ne']
    have hsub_le : ∑ i ∈ outC, ‖v (m (cycleNext i)) - v (m i)‖ ^ p ≤
        ∑ i ∈ ({prevu, w} : Finset (Fin (k + 1))), ‖v (m (cycleNext i)) - v (m i)‖ ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not outC (· ∈ ({prevu, w} : Finset (Fin (k + 1)))),
        Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.1 hi).1
          (Finset.mem_filter.1 hi).2, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (Finset.mem_filter.1 hi).2)
        (fun _ _ _ ↦ by positivity)
    have hcnp : cycleNext prevu = u := by
      by_cases hu0 : u.val = 0
      · rw [show prevu = Fin.last k by simp [prevu, hu0], cycleNext_last]; exact Fin.ext hu0.symm
      · have hpk : prevu.val < k := by dsimp [prevu]; simp [hu0]; have := u.isLt; omega
        rw [cycleNext_of_lt hpk]; ext; dsimp [prevu]; simp [hu0]; omega
    by_cases hpw : prevu = w
    · rw [hpw, Finset.pair_eq_singleton, Finset.sum_singleton, show cycleNext w = u from hpw ▸ hcnp]
        at hsub_le
      exact hsub_le.trans ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le).trans
        (add_rpow_le_two_rpow_mul_add (norm_nonneg _) (norm_nonneg _) hp0.le))
    · rw [Finset.sum_pair hpw, hcnp] at hsub_le
      have hprev_out : ¬(u ≤ prevu ∧ prevu ≤ w) := by
        by_cases hu0 : u.val = 0
        · simp only [prevu, hu0, ↓reduceDIte, Fin.le_def, Fin.val_last]
          exact fun ⟨_, h2⟩ ↦ hpw (Fin.ext (by simp [prevu, hu0]; omega))
        · simp only [prevu, hu0, ↓reduceDIte, Fin.le_def]; omega
      have hcnw_out : ¬(u ≤ cycleNext w ∧ cycleNext w ≤ w) := by
        by_cases hwk : w.val < k
        · rw [cycleNext_of_lt hwk]; simp only [Fin.le_def]; omega
        · have hwL : w = Fin.last k := Fin.ext (by have := w.isLt; simp only [Fin.val_last]; omega)
          rw [hwL, cycleNext_last]
          exact fun ⟨h1, _⟩ ↦ hpw (by simp [prevu, Nat.eq_zero_of_le_zero (Fin.le_def.1 h1), hwL])
      rw [hv_supp _ (mt (hmem_iff _).1 hprev_out), sub_zero,
        hv_supp _ (mt (hmem_iff _).1 hcnw_out), zero_sub, norm_neg] at hsub_le
      exact hsub_le.trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow one_le_two hp0.le))
  have hm'_sum : ∑ j : Fin (c + 2), ‖v (m' j.succ) - v (m' j.castSucc)‖ ^ p =
      ‖v (m u)‖ ^ p +
        (∑ r : Fin c, ‖v (m' ⟨r.val + 2, by omega⟩) - v (m' ⟨r.val + 1, by omega⟩)‖ ^ p) +
        ‖v (m w)‖ ^ p := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : ‖v (m' (0 : Fin (c + 1)).castSucc.succ) -
        v (m' (0 : Fin (c + 1)).castSucc.castSucc)‖ ^ p = ‖v (m u)‖ ^ p := by
      have hv0 : v (m' 0) = 0 := hv_supp _ (by change ¬(C ≤ raw 0 ∧ raw 0 < D); rw [hraw_0]; omega)
      have hv1 : m' 1 = m u := by
        change raw ⟨1, by omega⟩ = m u; rw [hraw_mid zero_lt_one (by omega) (by omega)]
        exact congrArg m (Fin.ext (by dsimp))
      rw [show (0 : Fin (c + 1)).castSucc.succ = (1 : Fin (c + 3)) from rfl,
        show (0 : Fin (c + 1)).castSucc.castSucc = (0 : Fin (c + 3)) from rfl, hv0, hv1, sub_zero]
    have hlast : ‖v (m' (Fin.last (c + 1)).succ) - v (m' (Fin.last (c + 1)).castSucc)‖ ^ p =
        ‖v (m w)‖ ^ p := by
      have hvD : v (m' (Fin.last (c + 2))) = 0 := hv_supp _ (by
        change ¬(C ≤ raw (Fin.last (c + 2)) ∧ raw (Fin.last (c + 2)) < D)
        rw [hraw_last]; have := hu_in.1; have := hu_in.2; omega)
      have hvw : m' (Fin.last (c + 1)).castSucc = m w := by
        change raw ⟨c + 1, by omega⟩ = m w; rw [hraw_mid (by omega) le_rfl (by omega)]
        exact congrArg m (Fin.ext (by dsimp; omega))
      rw [show (Fin.last (c + 1)).succ = Fin.last (c + 2) from rfl, hvD, hvw, zero_sub, norm_neg]
    have hmid : (∑ r : Fin c,
        ‖v (m' r.succ.castSucc.succ) - v (m' r.succ.castSucc.castSucc)‖ ^ p) =
        ∑ r : Fin c, ‖v (m' ⟨r.val + 2, by omega⟩) - v (m' ⟨r.val + 1, by omega⟩)‖ ^ p :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [show r.succ.castSucc.succ = (⟨r.val + 2, by omega⟩ : Fin (c + 3)) from
          Fin.ext (by simp [Fin.val_succ]),
          show r.succ.castSucc.castSucc = (⟨r.val + 1, by omega⟩ : Fin (c + 3)) from
          Fin.ext (by simp [Fin.val_succ])]
    rw [h0, hmid, hlast]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (k + 1) ↦ u.val ≤ i.val ∧ i.val < w.val)
    (fun i ↦ ‖v (m (cycleNext i)) - v (m i)‖ ^ p)).symm
  have htot_le :
      2 * δ ^ p ≤ (∑ j : Fin (c + 2), ‖v (m' j.succ) - v (m' j.castSucc)‖ ^ p) * 2 ^ p := by
    have hint_nn :
        0 ≤ ∑ r : Fin c, ‖v (m' ⟨r.val + 2, by omega⟩) - v (m' ⟨r.val + 1, by omega⟩)‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hm'_sum, mul_comm _ (2 ^ p)]
    linarith [le_mul_of_one_le_left hint_nn (Real.one_le_rpow one_le_two hp0.le)]
  rw [show 2 * (δ / 2) ^ p = (2 * δ ^ p) / 2 ^ p by rw [Real.div_rpow hδ.le zero_le_two]; ring]
  exact (div_le_iff₀ (by positivity)).2 htot_le

/-- **Disjoint block lower bound** in `JamesSpace 𝕜 p`: if `v_0, …, v_{M-1}` are supported on
intervals `[C_s, D_s)` with `0 < C_0`, `C_s < D_s`, and `D_s + 2 ≤ C_{s + 1}` (so the enlarged
intervals `[C_s - 1, D_s]` are strictly separated), and `δ < ‖v_s‖` for all `s`, then
`(M : ℝ) * (δ / 2) ^ p ≤ ‖∑_{s < M} v_s‖ ^ p`. -/
theorem sum_rpow_le_norm_rpow_disjoint_blocks {M : ℕ} (hM : 0 < M) (v : ℕ → JamesSpace 𝕜 p)
    (C D : ℕ → ℕ) (hC0 : 0 < C 0) (hCD : ∀ s, C s < D s) (hsep : ∀ s, D s + 2 ≤ C (s + 1))
    {δ : ℝ} (hδ : 0 < δ)
    (hv_supp : ∀ s n, ¬(C s ≤ n ∧ n < D s) → v s n = 0)
    (hv_gt : ∀ s, δ < ‖v s‖) :
    (M : ℝ) * (δ / 2) ^ p ≤ ‖∑ s ∈ Finset.range M, v s‖ ^ p := by
  let S : JamesSpace 𝕜 p := ∑ s ∈ Finset.range M, v s
  have hCD_mono : ∀ r s, r < s → D r + 2 ≤ C s := by
    intro r s hrs; induction hrs with
    | refl => exact hsep r
    | @step m _ ih => exact ih.trans (by have := hCD m; have := hsep m; change _ ≤ C (m + 1); omega)
  have hC_pos (r : ℕ) : 0 < C r := by cases r <;> [exact hC0; (have := hsep ‹_›; omega)]
  have hS_agree {r : ℕ} (hrM : r < M) {n : ℕ} (hn : C r - 1 ≤ n ∧ n ≤ D r) : S n = v r n := by
    rw [finset_sum_apply, Finset.sum_eq_single r]
    · intro s _ hsr; refine hv_supp s n fun hsn ↦ ?_
      rcases lt_or_gt_of_ne hsr with hlt | hgt
      · have := hCD_mono s r hlt; have := hC_pos r; omega
      · have := hCD_mono r s hgt; omega
    · exact fun h ↦ absurd (Finset.mem_range.2 hrM) h
  choose ks ms hms_in hms_ge using fun s ↦
    exists_supported_tuple_sum_ge (v s) (hC_pos s) hδ (hv_supp s) (hv_gt s)
  have hconcat : ∀ t : ℕ, t < M →
      ∃ (Kt : ℕ) (Mt : Fin (Kt + 1) ↪o ℕ),
        Mt (Fin.last Kt) ≤ D t ∧
        ((t + 1 : ℕ) : ℝ) * (2 * (δ / 2) ^ p) ≤
          ∑ j : Fin Kt, ‖S (Mt j.succ) - S (Mt j.castSucc)‖ ^ p := by
    intro t htM; induction t with
    | zero =>
      refine ⟨ks 0, ms 0, (hms_in 0 _).2, ?_⟩
      have heq : (∑ j : Fin (ks 0), ‖S ((ms 0) j.succ) - S ((ms 0) j.castSucc)‖ ^ p) =
          ∑ j : Fin (ks 0), ‖v 0 ((ms 0) j.succ) - v 0 ((ms 0) j.castSucc)‖ ^ p :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hS_agree htM (hms_in 0 _), hS_agree htM (hms_in 0 _)]
      simpa [heq] using hms_ge 0
    | succ m ih =>
      obtain ⟨Km, Mm, hMm_end, hMm_sum⟩ := ih (Nat.lt_of_succ_lt htM)
      have hgap : Mm (Fin.last Km) < ms (m + 1) 0 := by
        have := (hms_in (m + 1) 0).1; have := hsep m; omega
      refine ⟨Km + 1 + ks (m + 1), appendOrderEmb Mm (ms (m + 1)) hgap, ?_, ?_⟩
      · rw [appendOrderEmb_last]; exact (hms_in (m + 1) _).2
      · have happ := appendOrderEmb_sum_ge Mm (ms (m + 1)) hgap
          (fun a b ↦ ‖S a - S b‖ ^ p) (fun _ _ ↦ by positivity)
        have heq2 : (∑ j : Fin (ks (m + 1)),
            ‖S ((ms (m + 1)) j.succ) - S ((ms (m + 1)) j.castSucc)‖ ^ p) =
            ∑ j : Fin (ks (m + 1)),
              ‖v (m + 1) ((ms (m + 1)) j.succ) - v (m + 1) ((ms (m + 1)) j.castSucc)‖ ^ p :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hS_agree htM (hms_in (m + 1) _), hS_agree htM (hms_in (m + 1) _)]
        rw [heq2] at happ; have h3 := hms_ge (m + 1); push_cast at hMm_sum ⊢; linarith
  obtain ⟨KM, MM, -, hMM_sum⟩ := hconcat (M - 1) (Nat.sub_lt hM zero_lt_one)
  have hMsub : (M - 1 + 1 : ℕ) = M := Nat.sub_add_cancel hM
  rw [hMsub] at hMM_sum
  linarith [tuple_sum_le_two_mul_norm_rpow S MM,
    Real.rpow_nonneg (norm_nonneg (S (MM (Fin.last KM)) - S (MM 0))) p]

end DisjointBlocks

/-! ### Section 2: Shrinking basis, non-reflexivity, and codimension-1 bidual -/

section Bidual

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 < p)]

/-- **Shrinking basis theorem** for `JamesSpace 𝕜 p` (`1 < p < ∞`): the coordinate functionals
`coordCLM 𝕜 p n` span a norm-dense subspace of `StrongDual 𝕜 (JamesSpace 𝕜 p)`. -/
theorem isShrinking_schauderBasis : (schauderBasis 𝕜 p).IsShrinking := by
  have hp1 : 1 < p := one_lt_p (p := p)
  have hp0 : 0 < p := p_pos (p := p)
  let b := schauderBasis 𝕜 p
  rw [b.isShrinking_iff]; apply top_unique; intro f _
  suffices hlim : Tendsto (fun n ↦ f.comp (b.proj n)) atTop (𝓝 f) by
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [SetLike.mem_coe, b.comp_proj_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  rw [tendsto_iff_norm_sub_tendsto_zero]; by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hblock (M : ℕ) : ∃ (N K : ℕ) (z : JamesSpace 𝕜 p),
      M ≤ N ∧ N < K ∧ (∀ n, ¬(N ≤ n ∧ n < K) → z n = 0) ∧ ‖z‖ ≤ 2 ∧ (ε / 2 : ℝ) ≤ ‖f z‖ := by
    obtain ⟨N, hNM, hgt0⟩ := hfreq M
    have hgt : ε / 2 < ‖f - f.comp (b.proj N)‖ := by
      rw [dist_zero_right, norm_norm, norm_sub_rev] at hgt0; linarith
    obtain ⟨x, hx_lt, hx_gt⟩ := (f - f.comp (b.proj N)).exists_lt_apply_of_lt_opNorm hgt
    have ht : Tendsto (fun K ↦ f (b.proj K x - b.proj N x)) atTop
        (𝓝 ((f - f.comp (b.proj N)) x)) := by
      rw [show (f - f.comp (b.proj N)) x = f (x - b.proj N x) by simp]
      exact (f.continuous.tendsto (x - b.proj N x)).comp
        ((b.tendsto_proj x).sub (tendsto_const_nhds (x := b.proj N x)))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((tendsto_order.1 ht.norm).1 (ε / 2) hx_gt)
    let K := max (N + 1) K₀
    exact ⟨N, K, b.proj K x - b.proj N x, hNM, by omega,
      fun n hn ↦ proj_sub_proj_supp x (by omega) hn,
      (norm_proj_sub_proj_le x N K).trans (by linarith), (hK₀ K (le_max_right _ _)).le⟩
  choose fN fK fz hfN_ge hfNK hfz_supp hfz_norm hfz_eval using hblock
  let seqIdx : ℕ → ℕ := fun s ↦ Nat.recOn s 0 fun _ prev ↦ fK prev
  have hseq_disj : ∀ r s, r < s → fK (seqIdx r) ≤ fN (seqIdx s) := by
    intro r s hrs; induction hrs with
    | refl => exact hfN_ge _
    | @step m _ ih => exact ih.trans ((hfNK _).le.trans (hfN_ge _))
  let phase (s : ℕ) : 𝕜 :=
    if f (fz (seqIdx s)) = 0 then 1 else (‖f (fz (seqIdx s))‖ : 𝕜) / f (fz (seqIdx s))
  let w (s : ℕ) : JamesSpace 𝕜 p := phase s • fz (seqIdx s)
  have hw_norm (s : ℕ) : ‖w s‖ ≤ 2 := by
    have hp_norm : ‖phase s‖ = 1 := by
      dsimp [phase]; split_ifs with h0
      · exact norm_one
      · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.2 h0)]
    rw [norm_smul, hp_norm, one_mul]; exact hfz_norm _
  have hw_supp (s n : ℕ) (hn : ¬(fN (seqIdx s) ≤ n ∧ n < fK (seqIdx s))) : w s n = 0 := by
    rw [smul_apply, hfz_supp _ n hn, mul_zero]
  have hw_eval (s : ℕ) : f (w s) = (‖f (fz (seqIdx s))‖ : 𝕜) := by
    have hne : f (fz (seqIdx s)) ≠ 0 := fun h0 ↦ by
      have := hfz_eval (seqIdx s); rw [h0, norm_zero] at this; linarith
    rw [map_smul, smul_eq_mul]; dsimp [phase]; rw [ite_eq_right hne, div_mul_cancel₀ _ hne]
  have hlim_zero : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / p - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.2 (by rw [sub_neg, div_lt_one hp0]; exact hp1))).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  let C : ℝ := (‖f‖ + 1) * 2 ^ ((p + 1) / p) * 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((tendsto_order.1 hlim_zero).2 ((ε / 2) / C) (div_pos (half_pos hε) hC_pos))
  let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hlow : (M : ℝ) * (ε / 2) ≤ ‖f (∑ r : Fin M, w r)‖ := by
    rw [map_sum, show (∑ r : Fin M, f (w r)) = ((∑ r : Fin M, ‖f (fz (seqIdx r))‖ : ℝ) : 𝕜) by
      simp [hw_eval], RCLike.norm_ofReal,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact (by simp : (M : ℝ) * (ε / 2) = ∑ _r : Fin M, (ε / 2)).trans_le
      (Finset.sum_le_sum fun r _ ↦ hfz_eval _)
  have hdisjM : Pairwise fun r s : Fin M ↦
      fK (seqIdx r) ≤ fN (seqIdx s) ∨ fK (seqIdx s) ≤ fN (seqIdx r) := fun r s hrs ↦
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hrs)).imp (hseq_disj r s) (hseq_disj s r)
  have hupp : ‖f (∑ r : Fin M, w r)‖ < C * (M : ℝ) ^ (1 / p) := by
    calc ‖f (∑ r : Fin M, w r)‖ ≤ ‖f‖ * ‖∑ r : Fin M, w r‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (2 ^ ((p + 1) / p) * 2 * (M : ℝ) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (norm_sum_disjoint_blocks_le (fun r ↦ w r)
            (fun r ↦ fN (seqIdx r)) (fun r ↦ fK (seqIdx r)) zero_le_two
            (fun r n hn ↦ hw_supp r n hn) (fun r ↦ hw_norm r) hdisjM) (norm_nonneg f)
      _ < C * (M : ℝ) ^ (1 / p) := by
          dsimp [C]; nlinarith [show 0 < (2 : ℝ) ^ ((p + 1) / p) * 2 * (M : ℝ) ^ (1 / p) by
            positivity]
  have hcontra : C * (M : ℝ) ^ (1 / p) < (M : ℝ) * (ε / 2) := by
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hM₀ M (le_max_left _ _)) hM_pos)
      hC_pos
    calc C * (M : ℝ) ^ (1 / p) = C * ((M : ℝ) ^ (1 / p - 1) * (M : ℝ)) := by
          rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
      _ < C * (((ε / 2) / C) * (M : ℝ)) := h1
      _ = (M : ℝ) * (ε / 2) := by field_simp
  linarith

/-- The canonical Schauder basis of `JamesSpace 𝕜 p` is **not** boundedly complete. -/
theorem not_isBoundedlyComplete_schauderBasis : ¬(schauderBasis 𝕜 p).IsBoundedlyComplete := by
  rw [(schauderBasis 𝕜 p).isBoundedlyComplete_iff]; intro hbc
  obtain ⟨⟨fx, hfx0, _⟩, hx⟩ := hbc (fun _ ↦ 1) ⟨1, by
    rintro _ ⟨n, rfl⟩; simpa [one_smul] using norm_sum_range_basisVec_le_one 𝕜 p n⟩
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (hfx0.congr fun n ↦ by simpa using hx n))

/-- **James's non-reflexivity theorem** (`1 < p < ∞`): `JamesSpace 𝕜 p` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual :
    ¬Surjective (inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p)) := by
  rw [(schauderBasis 𝕜 p).surjective_inclusionInDoubleDual_iff]
  exact fun ⟨_, hbc⟩ ↦ not_isBoundedlyComplete_schauderBasis 𝕜 p hbc

private lemma norm_sum_sub_coordCLM_le {q : ℝ} (hpq : p.HolderConjugate q) {k : ℕ}
    (m : Fin (k + 1) ↪o ℕ) (c : Fin k → 𝕜) :
    ‖∑ j : Fin k, c j • (coordCLM 𝕜 p (m j.succ) - coordCLM 𝕜 p (m j.castSucc))‖ ≤
      (2 : ℝ) ^ (1 / p) * (∑ j : Fin k, ‖c j‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hsum_nn : 0 ≤ ∑ j : Fin k, ‖c j‖ ^ q := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc ‖(∑ j : Fin k, c j • (coordCLM 𝕜 p (m j.succ) - coordCLM 𝕜 p (m j.castSucc))) x‖
      = ‖∑ j : Fin k, c j * (x (m j.succ) - x (m j.castSucc))‖ := by simp [smul_eq_mul]
    _ ≤ ∑ j : Fin k, ‖c j‖ * ‖x (m j.succ) - x (m j.castSucc)‖ := by
        simpa [norm_mul] using norm_sum_le Finset.univ
          (fun j : Fin k ↦ c j * (x (m j.succ) - x (m j.castSucc)))
    _ ≤ (∑ j : Fin k, ‖c j‖ ^ q) ^ (1 / q) *
          (∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ ^ p) ^ (1 / p) := by
        simpa [mul_comm] using Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm
          (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    _ ≤ (∑ j : Fin k, ‖c j‖ ^ q) ^ (1 / q) * ((2 * ‖x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by linarith [tuple_sum_le_two_mul_norm_rpow x m,
            Real.rpow_nonneg (norm_nonneg (x (m (Fin.last k)) - x (m 0))) p])
          (one_div_pos.2 hp0).le) (Real.rpow_nonneg hsum_nn _)
    _ = (2 : ℝ) ^ (1 / p) * (∑ j : Fin k, ‖c j‖ ^ q) ^ (1 / q) * ‖x‖ := by
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (norm_nonneg x),
          mul_one_div_cancel hp0.ne', Real.rpow_one]; ring

/-- $p$-variation bound on the coordinates `n ↦ Φ (coordCLM 𝕜 p n)` of any bidual functional `Φ`. -/
theorem bidual_coord_sum_le (Φ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))) {k : ℕ}
    (m : Fin (k + 1) ↪o ℕ) :
    ∑ j : Fin k, ‖Φ (coordCLM 𝕜 p (m j.succ)) - Φ (coordCLM 𝕜 p (m j.castSucc))‖ ^ p ≤
      2 * ‖Φ‖ ^ p := by
  have hp1 : 1 < p := one_lt_p (p := p)
  have hp0 : 0 < p := p_pos (p := p)
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  have hpq_rel : (p - 1) * q = p := by
    have := hpq.inv_add_inv_eq_one; have hp_ne : p ≠ 0 := hp0.ne'; have hq_ne : q ≠ 0 := hq0.ne'
    field_simp at this; linarith
  let d (j : Fin k) : 𝕜 := Φ (coordCLM 𝕜 p (m j.succ)) - Φ (coordCLM 𝕜 p (m j.castSucc))
  let c (j : Fin k) : 𝕜 := if d j = 0 then 0 else ((‖d j‖ ^ p : ℝ) : 𝕜) / d j
  have hc_mul (j : Fin k) : c j * d j = ((‖d j‖ ^ p : ℝ) : 𝕜) := by
    dsimp [c]; split_ifs with hj <;> [simp [hj, Real.zero_rpow hp0.ne']; exact div_mul_cancel₀ _ hj]
  have hc_norm_q (j : Fin k) : ‖c j‖ ^ q = ‖d j‖ ^ p := by
    dsimp [c]; split_ifs with hj
    · simp [hj, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have hdj_pos : 0 < ‖d j‖ := norm_pos_iff.2 hj
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hdj_pos p),
        show ‖d j‖ ^ p / ‖d j‖ = ‖d j‖ ^ (p - 1) by rw [Real.rpow_sub hdj_pos, Real.rpow_one],
        ← Real.rpow_mul hdj_pos.le, hpq_rel]
  let S : ℝ := ∑ j : Fin k, ‖d j‖ ^ p
  by_cases hS0 : S = 0
  · rw [show (∑ j : Fin k, ‖d j‖ ^ p) = 0 from hS0]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by positivity) (Ne.symm hS0)
    let g : StrongDual 𝕜 (JamesSpace 𝕜 p) :=
      ∑ j : Fin k, c j • (coordCLM 𝕜 p (m j.succ) - coordCLM 𝕜 p (m j.castSucc))
    have hΦg : ‖Φ g‖ = S := by
      have heq : Φ g = ((S : ℝ) : 𝕜) := by
        calc Φ g = ∑ j : Fin k, c j * d j := by simp [g, d, map_sum, map_sub, smul_eq_mul]
          _ = ∑ j : Fin k, ((‖d j‖ ^ p : ℝ) : 𝕜) := Finset.sum_congr rfl fun j _ ↦ hc_mul j
          _ = ((S : ℝ) : 𝕜) := by simp [S]
      rw [heq, RCLike.norm_ofReal, abs_of_pos hS_pos]
    have hineq : S ≤ ‖Φ‖ * (2 : ℝ) ^ (1 / p) * S ^ (1 / q) := by
      calc S = ‖Φ g‖ := hΦg.symm
        _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
        _ ≤ ‖Φ‖ * ((2 : ℝ) ^ (1 / p) * S ^ (1 / q)) := mul_le_mul_of_nonneg_left
            (by simpa only [g, S, hc_norm_q] using norm_sum_sub_coordCLM_le 𝕜 p hpq m c)
            (norm_nonneg Φ)
        _ = ‖Φ‖ * (2 : ℝ) ^ (1 / p) * S ^ (1 / q) := by ring
    have hexp : 1 - 1 / q = 1 / p := by
      have := hpq.inv_add_inv_eq_one; simp only [one_div] at *; linarith
    have hdiv : S ^ (1 / p) ≤ ‖Φ‖ * (2 : ℝ) ^ (1 / p) := by
      have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos (1 / q))).2 hineq
      rwa [show S / S ^ (1 / q) = S ^ (1 / p) by rw [← hexp, Real.rpow_sub hS_pos, Real.rpow_one]]
        at h2
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv hp0.le
    rwa [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (norm_nonneg Φ) (by positivity), ← Real.rpow_mul zero_le_two,
      one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm] at hrpow

/-- Every bidual functional `Φ` has a convergent coordinate sequence `n ↦ Φ (coordCLM 𝕜 p n)`. -/
theorem exists_tendsto_bidual_coord (Φ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))) :
    ∃ l : 𝕜, Tendsto (fun n ↦ Φ (coordCLM 𝕜 p n)) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete; rw [Metric.cauchySeq_iff]
  by_contra hnot; push Not at hnot; obtain ⟨ε, hε, hpair⟩ := hnot
  have hp0 : 0 < p := p_pos (p := p)
  have hstep (M : ℕ) : ∃ a b : ℕ, M ≤ a ∧ a < b ∧
      ε ≤ ‖Φ (coordCLM 𝕜 p b) - Φ (coordCLM 𝕜 p a)‖ := by
    obtain ⟨u, hu, v, hv, huv⟩ := hpair M; rw [dist_eq_norm] at huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · rw [norm_sub_rev] at huv; exact ⟨u, v, hu, hlt, huv⟩
    · simp at huv; linarith
    · exact ⟨v, u, hv, hgt, huv⟩
  choose fa fb hfa_ge hfab hfab_dist using hstep
  let seqP : ℕ → ℕ × ℕ := fun s ↦ Nat.recOn s (fa 0, fb 0) fun _ prev ↦
    (fa (prev.2 + 1), fb (prev.2 + 1))
  have hP_lt (s : ℕ) : (seqP s).1 < (seqP s).2 := by cases s <;> [exact hfab 0; exact hfab _]
  have hP_step (s : ℕ) : (seqP s).2 < (seqP (s + 1)).1 := Nat.lt_of_succ_le (hfa_ge _)
  have hP_dist (s : ℕ) : ε ≤ ‖Φ (coordCLM 𝕜 p (seqP s).2) - Φ (coordCLM 𝕜 p (seqP s).1)‖ := by
    cases s <;> [exact hfab_dist 0; exact hfab_dist _]
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 * ‖Φ‖ ^ p) / ε ^ p)
  let K := max K₀ 1
  obtain ⟨k, hk⟩ : ∃ k, 2 * K = k + 1 := ⟨2 * K - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let raw : ℕ → ℕ := fun r ↦ if r % 2 = 0 then (seqP (r / 2)).1 else (seqP (r / 2)).2
  have hraw_strict : StrictMono raw := strictMono_nat_of_lt_succ fun r ↦ by
    dsimp [raw]; by_cases hr : r % 2 = 0
    · simp [hr, show (r + 1) % 2 = 1 by omega, show (r + 1) / 2 = r / 2 by omega, hP_lt _]
    · simp [hr, show (r + 1) % 2 = 0 by omega, show (r + 1) / 2 = r / 2 + 1 by omega, hP_step _]
  let m : Fin (k + 1) ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun i ↦ raw i.val) (fun _ _ h ↦ hraw_strict h)
  let emb : Fin K ↪ Fin k := ⟨fun s ↦ ⟨2 * s.val, by omega⟩, fun s t h ↦ Fin.ext (by
    have h1 := congrArg Fin.val h; dsimp at h1; omega)⟩
  have hlow : (K : ℝ) * ε ^ p ≤
      ∑ j : Fin k, ‖Φ (coordCLM 𝕜 p (m j.succ)) - Φ (coordCLM 𝕜 p (m j.castSucc))‖ ^ p := by
    calc (K : ℝ) * ε ^ p = ∑ _s : Fin K, ε ^ p := by simp
      _ ≤ ∑ s : Fin K,
            ‖Φ (coordCLM 𝕜 p (m (emb s).succ)) - Φ (coordCLM 𝕜 p (m (emb s).castSucc))‖ ^ p :=
          Finset.sum_le_sum fun s _ ↦ by
            have hm1 : m (emb s).succ = (seqP s.val).2 := by
              change raw (2 * s.val + 1) = _; dsimp [raw]
              rw [ite_eq_right (by omega), show (2 * s.val + 1) / 2 = s.val by omega]
            have hm0 : m (emb s).castSucc = (seqP s.val).1 := by
              change raw (2 * s.val) = _; dsimp [raw]
              rw [ite_eq_left (by omega), show (2 * s.val) / 2 = s.val by omega]
            rw [hm1, hm0]; exact Real.rpow_le_rpow hε.le (hP_dist s.val) hp0.le
      _ = ∑ j ∈ Finset.univ.map emb,
            ‖Φ (coordCLM 𝕜 p (m j.succ)) - Φ (coordCLM 𝕜 p (m j.castSucc))‖ ^ p := by
          rw [Finset.sum_map]
      _ ≤ ∑ j : Fin k, ‖Φ (coordCLM 𝕜 p (m j.succ)) - Φ (coordCLM 𝕜 p (m j.castSucc))‖ ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
  have hgt : 2 * ‖Φ‖ ^ p < (K : ℝ) * ε ^ p :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hε p)).1 (hK₀.trans_le (Nat.cast_le.2 (le_max_left _ _)))
  linarith [bidual_coord_sum_le 𝕜 p Φ m]

/-- The asymptotic coordinate limit `lim_{n → ∞} Φ (coordCLM 𝕜 p n)` as a continuous linear
functional of norm at most `1` on `StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))`. -/
def bidualCoordLim : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p)) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ (exists_tendsto_bidual_coord 𝕜 p Φ).choose
      map_add' := fun Φ Ψ ↦ tendsto_nhds_unique
        (exists_tendsto_bidual_coord 𝕜 p (Φ + Ψ)).choose_spec
        ((exists_tendsto_bidual_coord 𝕜 p Φ).choose_spec.add
          (exists_tendsto_bidual_coord 𝕜 p Ψ).choose_spec)
      map_smul' := fun c Φ ↦ tendsto_nhds_unique
        (exists_tendsto_bidual_coord 𝕜 p (c • Φ)).choose_spec
        ((exists_tendsto_bidual_coord 𝕜 p Φ).choose_spec.const_smul c) }
    1 (fun Φ ↦ le_of_tendsto (exists_tendsto_bidual_coord 𝕜 p Φ).choose_spec.norm
      (Eventually.of_forall fun n ↦ by simpa [norm_coordCLM] using Φ.le_opNorm (coordCLM 𝕜 p n)))

/-- The coordinate evaluations `Φ (coordCLM 𝕜 p n)` converge to `bidualCoordLim 𝕜 p Φ`. -/
theorem tendsto_bidual_coord (Φ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))) :
    Tendsto (fun n ↦ Φ (coordCLM 𝕜 p n)) atTop (𝓝 (bidualCoordLim 𝕜 p Φ)) :=
  (exists_tendsto_bidual_coord 𝕜 p Φ).choose_spec

/-- The asymptotic coordinate limit vanishes on the canonical image of `JamesSpace 𝕜 p`. -/
@[simp]
theorem bidualCoordLim_inclusionInDoubleDual (x : JamesSpace 𝕜 p) :
    bidualCoordLim 𝕜 p (inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p) x) = 0 := by
  rcases x with ⟨fx, hfx0, _⟩
  exact tendsto_nhds_unique (tendsto_bidual_coord 𝕜 p _) (hfx0.congr fun n ↦ by simp)

private theorem exists_bidualLimit :
    ∃ Λ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p)),
      ‖Λ‖ = 1 ∧ ∀ n : ℕ, Λ (coordCLM 𝕜 p n) = 1 := by
  let S := Submodule.span 𝕜 (range (coordCLM 𝕜 p))
  have hconst_eval (n : ℕ) :
      Tendsto (fun k ↦ coordCLM 𝕜 p n (∑ i ∈ Finset.range k, basisVec 𝕜 p i)) atTop (𝓝 1) :=
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by
      rw [coordCLM_apply]
      have h := finset_range_sum_smul_basisVec_apply 𝕜 p k (fun _ ↦ (1 : 𝕜)) n
      simp only [one_smul, show n < k by omega, ↓reduceIte] at h; exact h
  have hev_const : ∀ f : StrongDual 𝕜 (JamesSpace 𝕜 p), f ∈ S →
      ∃ l : 𝕜, Tendsto (fun n ↦ f (∑ i ∈ Finset.range n, basisVec 𝕜 p i)) atTop (𝓝 l) := by
    intro f hf; refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩; exact ⟨1, hconst_eval k⟩
    · exact ⟨0, by simp⟩
    · rintro f₁ f₂ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩; exact ⟨l₁ + l₂, (hl₁.add hl₂).congr fun _ ↦ rfl⟩
    · rintro c f₁ _ ⟨l₁, hl₁⟩; exact ⟨c • l₁, (hl₁.const_smul c).congr fun _ ↦ rfl⟩
  have hbound (f : S) : ‖(hev_const f.val f.property).choose‖ ≤ 1 * ‖f‖ :=
    le_of_tendsto (hev_const f.val f.property).choose_spec.norm (Eventually.of_forall fun n ↦ by
      calc ‖f.val (∑ i ∈ Finset.range n, basisVec 𝕜 p i)‖
          ≤ ‖f.val‖ * ‖∑ i ∈ Finset.range n, basisVec 𝕜 p i‖ := f.val.le_opNorm _
        _ ≤ ‖f.val‖ * 1 := mul_le_mul_of_nonneg_left (norm_sum_range_basisVec_le_one 𝕜 p n)
            (norm_nonneg f.val)
        _ = 1 * ‖f‖ := by rw [mul_one, one_mul]; rfl)
  let φ : StrongDual 𝕜 S := LinearMap.mkContinuous
    { toFun := fun f ↦ (hev_const f.val f.property).choose
      map_add' := fun f₁ f₂ ↦
        tendsto_nhds_unique (hev_const (f₁ + f₂).val (f₁ + f₂).property).choose_spec
          ((hev_const f₁.val f₁.property).choose_spec.add
            (hev_const f₂.val f₂.property).choose_spec)
      map_smul' := fun c f₁ ↦
        tendsto_nhds_unique (hev_const (c • f₁).val (c • f₁).property).choose_spec
        ((hev_const f₁.val f₁.property).choose_spec.const_smul c) } 1 hbound
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq S φ
  have hΛ_coord (n : ℕ) : Λ (coordCLM 𝕜 p n) = 1 := by
    have hnS : coordCLM 𝕜 p n ∈ S := Submodule.subset_span (mem_range_self n)
    rw [show Λ (coordCLM 𝕜 p n) = φ ⟨coordCLM 𝕜 p n, hnS⟩ from hΛ_ext ⟨coordCLM 𝕜 p n, hnS⟩]
    exact tendsto_nhds_unique (hev_const (coordCLM 𝕜 p n) hnS).choose_spec (hconst_eval n)
  exact ⟨Λ, le_antisymm (hΛ_norm ▸ ContinuousLinearMap.opNorm_le_bound _ zero_le_one hbound)
    (by simpa [hΛ_coord 0, norm_coordCLM] using Λ.le_opNorm (coordCLM 𝕜 p 0)), hΛ_coord⟩

/-- The canonical norm-one bidual functional `Λ ∈ J_p**` satisfying `Λ (coordCLM 𝕜 p n) = 1` for
every `n : ℕ` (weak* limit of `∑_{i < n} e_i`). -/
def bidualLimit : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p)) :=
  (exists_bidualLimit 𝕜 p).choose

/-- The canonical bidual functional `bidualLimit 𝕜 p` has norm `1`. -/
@[simp] theorem norm_bidualLimit : ‖bidualLimit 𝕜 p‖ = 1 := (exists_bidualLimit 𝕜 p).choose_spec.1

/-- The canonical bidual functional `bidualLimit 𝕜 p` evaluates to `1` on every `coordCLM 𝕜 p n`.
-/
@[simp]
theorem bidualLimit_coordCLM (n : ℕ) : bidualLimit 𝕜 p (coordCLM 𝕜 p n) = 1 :=
  (exists_bidualLimit 𝕜 p).choose_spec.2 n

/-- The asymptotic coordinate limit of `bidualLimit 𝕜 p` is `1`. -/
@[simp]
theorem bidualCoordLim_bidualLimit : bidualCoordLim 𝕜 p (bidualLimit 𝕜 p) = 1 :=
  tendsto_nhds_unique (tendsto_bidual_coord 𝕜 p _) (by simp)

/-- Every bidual functional `Ψ` belongs to `range (inclusionInDoubleDual)` iff its asymptotic
coordinate limit `bidualCoordLim 𝕜 p Ψ` vanishes. -/
theorem mem_range_inclusionInDoubleDual_iff (Ψ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))) :
    Ψ ∈ range (inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p)) ↔ bidualCoordLim 𝕜 p Ψ = 0 := by
  refine ⟨by rintro ⟨x, rfl⟩; exact bidualCoordLim_inclusionInDoubleDual 𝕜 p x, fun hlim ↦ ?_⟩
  have hp0 : 0 < p := p_pos (p := p)
  let xseq : ℕ → 𝕜 := fun n ↦ Ψ (coordCLM 𝕜 p n)
  have hx0 : Tendsto xseq atTop (𝓝 0) := by simpa [xseq, hlim] using tendsto_bidual_coord 𝕜 p Ψ
  have hx_var : varENorm p xseq < ⊤ := by
    refine lt_of_le_of_lt (varENorm_le_of_cycle_sum_le (B := (2 * ‖Ψ‖) ^ p) fun {k} m ↦ ?_)
      ENNReal.ofReal_lt_top
    have h1 : ‖xseq (m (Fin.last k))‖ ≤ ‖Ψ‖ := by
      simpa [xseq, norm_coordCLM] using Ψ.le_opNorm (coordCLM 𝕜 p (m (Fin.last k)))
    have h2 : ‖xseq (m 0)‖ ≤ ‖Ψ‖ := by
      simpa [xseq, norm_coordCLM] using Ψ.le_opNorm (coordCLM 𝕜 p (m 0))
    have hwrap : ‖xseq (m (Fin.last k)) - xseq (m 0)‖ ^ p ≤ (2 * ‖Ψ‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _)
        (by linarith [norm_sub_le (xseq (m (Fin.last k))) (xseq (m 0))]) hp0.le
    rw [sum_cycleNext_eq (fun a b ↦ ‖xseq (m a) - xseq (m b)‖ ^ p),
      ← neg_sub (xseq (m (Fin.last k))) (xseq (m 0)), norm_neg]
    have h2le : 2 * ‖Ψ‖ ^ p ≤ (2 * ‖Ψ‖) ^ p := by
      rw [Real.mul_rpow zero_le_two (norm_nonneg Ψ)]
      exact mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (one_le_p (p := p)))
        (by positivity)
    linarith [bidual_coord_sum_le 𝕜 p Ψ m]
  exact ⟨⟨xseq, hx0, hx_var⟩, (isShrinking_schauderBasis 𝕜 p).ext fun n ↦ by simp [dual_def, xseq]⟩

/-- **Codimension-one bidual decomposition** (James / Edelstein–Mityagin): every `Φ ∈ J_p**`
decomposes as `bidualCoordLim 𝕜 p Φ • bidualLimit 𝕜 p + inclusionInDoubleDual x`. -/
theorem exists_eq_smul_bidualLimit_add_inclusionInDoubleDual
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p))) :
    ∃ x : JamesSpace 𝕜 p,
      Φ = bidualCoordLim 𝕜 p Φ • bidualLimit 𝕜 p + inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p) x := by
  obtain ⟨x, hx⟩ := (mem_range_inclusionInDoubleDual_iff 𝕜 p
    (Φ - bidualCoordLim 𝕜 p Φ • bidualLimit 𝕜 p)).2 (by simp)
  exact ⟨x, by rw [hx]; abel⟩

end Bidual

/-! ### Section 3: Berkson–Porta / Edelstein–Mityagin homomorphism on `𝓑(J_p)` -/

section BidualQuotAlgHom

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 < p)]

private abbrev bidualAdjoint (T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) :
    StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p)) →L[𝕜]
      StrongDual 𝕜 (StrongDual 𝕜 (JamesSpace 𝕜 p)) :=
  ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)

private lemma bidualAdjoint_inclusionInDoubleDual (T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p)
    (x : JamesSpace 𝕜 p) :
    bidualAdjoint 𝕜 p T (inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p) x) =
      inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p) (T x) := by ext f; rfl

/-- **Berkson–Porta / Edelstein–Mityagin homomorphism**: the unital `𝕜`-algebra homomorphism
`φ : (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) →ₐ[𝕜] 𝕜` sending `T` to the unique scalar `φ(T)` such
that `T**(bidualLimit) - φ(T) • bidualLimit ∈ range (inclusionInDoubleDual)`. -/
def bidualQuotAlgHom : (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) →ₐ[𝕜] 𝕜 where
  toFun T := bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p T (bidualLimit 𝕜 p))
  map_one' := by
    change bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p 1 (bidualLimit 𝕜 p)) = 1
    rw [show bidualAdjoint 𝕜 p 1 (bidualLimit 𝕜 p) = bidualLimit 𝕜 p by ext f; rfl,
      bidualCoordLim_bidualLimit]
  map_mul' S T := by
    obtain ⟨x, hx⟩ := exists_eq_smul_bidualLimit_add_inclusionInDoubleDual 𝕜 p
      (bidualAdjoint 𝕜 p T (bidualLimit 𝕜 p))
    change bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p (S * T) (bidualLimit 𝕜 p)) =
      bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p S (bidualLimit 𝕜 p)) *
        bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p T (bidualLimit 𝕜 p))
    rw [show bidualAdjoint 𝕜 p (S * T) (bidualLimit 𝕜 p) =
      bidualAdjoint 𝕜 p S (bidualAdjoint 𝕜 p T (bidualLimit 𝕜 p)) by ext f; rfl]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, bidualAdjoint_inclusionInDoubleDual, map_add, map_smul,
      bidualCoordLim_inclusionInDoubleDual, add_zero, smul_eq_mul, mul_comm]
  map_zero' := by
    change bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p 0 (bidualLimit 𝕜 p)) = 0
    rw [show bidualAdjoint 𝕜 p 0 (bidualLimit 𝕜 p) = 0 by ext f; simp [bidualAdjoint], map_zero]
  map_add' S T := by
    change bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p (S + T) (bidualLimit 𝕜 p)) = _
    rw [show bidualAdjoint 𝕜 p (S + T) (bidualLimit 𝕜 p) =
      bidualAdjoint 𝕜 p S (bidualLimit 𝕜 p) + bidualAdjoint 𝕜 p T (bidualLimit 𝕜 p) by
      ext f; simp [bidualAdjoint, ContinuousLinearMap.comp_add], map_add]
  commutes' c := by
    change bidualCoordLim 𝕜 p (bidualAdjoint 𝕜 p (algebraMap 𝕜 _ c) (bidualLimit 𝕜 p)) = c
    have hsmul : bidualAdjoint 𝕜 p (algebraMap 𝕜 _ c) (bidualLimit 𝕜 p) = c • bidualLimit 𝕜 p := by
      ext f; have hf : f.comp (algebraMap 𝕜 (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) c) = c • f := by
        ext x; simp [Algebra.algebraMap_eq_smul_one]
      simp [bidualAdjoint, hf]
    rw [hsmul, map_smul, bidualCoordLim_bidualLimit, smul_eq_mul, mul_one]

/-- Definitional formula for `bidualQuotAlgHom 𝕜 p T`. -/
theorem bidualQuotAlgHom_def (T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) :
    bidualQuotAlgHom 𝕜 p T = bidualCoordLim 𝕜 p
      (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) (bidualLimit 𝕜 p)) := (rfl)

/-- `bidualQuotAlgHom 𝕜 p` sends the identity operator to `1`. -/
@[simp]
theorem bidualQuotAlgHom_id :
    bidualQuotAlgHom 𝕜 p (ContinuousLinearMap.id 𝕜 (JamesSpace 𝕜 p)) = 1 :=
  (bidualQuotAlgHom 𝕜 p).map_one

/-- `bidualQuotAlgHom 𝕜 p` sends `1` to `1`. -/
@[simp]
theorem bidualQuotAlgHom_one : bidualQuotAlgHom 𝕜 p 1 = 1 := (bidualQuotAlgHom 𝕜 p).map_one

/-- `bidualQuotAlgHom 𝕜 p` sends `0` to `0`. -/
@[simp]
theorem bidualQuotAlgHom_zero : bidualQuotAlgHom 𝕜 p 0 = 0 := (bidualQuotAlgHom 𝕜 p).map_zero

/-- **Exact kernel characterization** (`ker φ = 𝓦(J_p)`): `bidualQuotAlgHom 𝕜 p T = 0` iff `T` is
weakly compact (`T.IsWeaklyCompact`). -/
theorem bidualQuotAlgHom_eq_zero_iff_isWeaklyCompact
    (T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) :
    bidualQuotAlgHom 𝕜 p T = 0 ↔ T.IsWeaklyCompact := by
  rw [ContinuousLinearMap.isWeaklyCompact_iff_range_subset]; constructor
  · intro h0 Ψ hΨ; obtain ⟨Φ, rfl⟩ := hΨ
    obtain ⟨x, hx⟩ := exists_eq_smul_bidualLimit_add_inclusionInDoubleDual 𝕜 p Φ
    change bidualAdjoint 𝕜 p T Φ ∈ range (inclusionInDoubleDual 𝕜 (JamesSpace 𝕜 p))
    rw [hx, map_add, map_smul, bidualAdjoint_inclusionInDoubleDual,
      mem_range_inclusionInDoubleDual_iff, map_add, map_smul,
      bidualCoordLim_inclusionInDoubleDual, add_zero]
    change bidualCoordLim 𝕜 p Φ • bidualQuotAlgHom 𝕜 p T = 0; rw [h0, smul_zero]
  · exact fun hsub ↦ (mem_range_inclusionInDoubleDual_iff 𝕜 p _).1 (hsub ⟨bidualLimit 𝕜 p, rfl⟩)

/-- `bidualQuotAlgHom 𝕜 p` vanishes on weakly compact endomorphisms of `JamesSpace 𝕜 p`. -/
theorem bidualQuotAlgHom_eq_zero_of_isWeaklyCompact
    {T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p} (hT : T.IsWeaklyCompact) :
    bidualQuotAlgHom 𝕜 p T = 0 :=
  (bidualQuotAlgHom_eq_zero_iff_isWeaklyCompact 𝕜 p T).2 hT

/-- `bidualQuotAlgHom 𝕜 p` vanishes on compact endomorphisms of `JamesSpace 𝕜 p`. -/
theorem bidualQuotAlgHom_eq_zero_of_isCompactOperator
    {T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p} (hT : IsCompactOperator T) :
    bidualQuotAlgHom 𝕜 p T = 0 :=
  bidualQuotAlgHom_eq_zero_of_isWeaklyCompact 𝕜 p hT.isWeaklyCompact

/-- Any Fredholm endomorphism on `JamesSpace 𝕜 p` has nonzero image under `bidualQuotAlgHom`. -/
theorem bidualQuotAlgHom_ne_zero_of_isFredholm
    {T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p} (hT : T.IsFredholm) :
    bidualQuotAlgHom 𝕜 p T ≠ 0 := by
  intro h0; obtain ⟨S, hST, -⟩ := hT.exists_isCompactOperator_comp_sub_one
  have h1 : bidualQuotAlgHom 𝕜 p (S.comp T - 1) = -1 := by
    change bidualQuotAlgHom 𝕜 p (S * T - 1) = -1
    rw [map_sub, map_mul, map_one, h0, mul_zero, zero_sub]
  exact neg_ne_zero.2 one_ne_zero
    (h1.symm.trans (bidualQuotAlgHom_eq_zero_of_isCompactOperator 𝕜 p hST))

/-- `bidualQuotAlgHom` vanishes on all **inessential** endomorphisms of `JamesSpace 𝕜 p`. -/
theorem bidualQuotAlgHom_eq_zero_of_forall_isFredholm_id_sub_comp
    {T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p}
    (hT : ∀ S : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p,
      (ContinuousLinearMap.id 𝕜 (JamesSpace 𝕜 p) - S.comp T).IsFredholm) :
    bidualQuotAlgHom 𝕜 p T = 0 := by
  by_contra hne
  let S : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p := (bidualQuotAlgHom 𝕜 p T)⁻¹ • 1
  refine bidualQuotAlgHom_ne_zero_of_isFredholm 𝕜 p (hT S) ?_
  change bidualQuotAlgHom 𝕜 p (1 - S * T) = 0
  rw [map_sub, map_one, map_mul, show bidualQuotAlgHom 𝕜 p S = (bidualQuotAlgHom 𝕜 p T)⁻¹ by
    simp [S], inv_mul_cancel₀ hne, sub_self]

/-- **Amplification to `2 × 2` matrices**: the unital `𝕜`-algebra homomorphism
`M_2(𝓑(J_p)) →ₐ[𝕜] M_2(𝕜)` induced entrywise by `bidualQuotAlgHom 𝕜 p`. -/
def bidualQuotMatrixAlgHom :
    Matrix (Fin 2) (Fin 2) (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p) →ₐ[𝕜] Matrix (Fin 2) (Fin 2) 𝕜 :=
  (bidualQuotAlgHom 𝕜 p).mapMatrix

/-- Entrywise evaluation of `bidualQuotMatrixAlgHom 𝕜 p M` at `(i, j)`. -/
@[simp]
theorem bidualQuotMatrixAlgHom_apply
    (M : Matrix (Fin 2) (Fin 2) (JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p)) (i j : Fin 2) :
    bidualQuotMatrixAlgHom 𝕜 p M i j = bidualQuotAlgHom 𝕜 p (M i j) := (rfl)

/-- **Non-vacuity witness**: there exists a nonzero continuous linear operator on `JamesSpace 𝕜 p`
on which `bidualQuotAlgHom` vanishes (the rank-one projection onto `e_0`). -/
theorem exists_ne_zero_bidualQuotAlgHom_eq_zero :
    ∃ T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p, T ≠ 0 ∧ bidualQuotAlgHom 𝕜 p T = 0 := by
  have : LocallyCompactSpace 𝕜 := inferInstance
  let T : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p := (coordCLM 𝕜 p 0).smulRight (basisVec 𝕜 p 0)
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have := congrArg (fun S : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p ↦ S (basisVec 𝕜 p 0) 0) h0
    simp [T] at this
  have hle : LinearMap.range (T : JamesSpace 𝕜 p →ₗ[𝕜] JamesSpace 𝕜 p) ≤
      Submodule.span 𝕜 {basisVec 𝕜 p 0} := by
    rintro _ ⟨x, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨x 0, by simp [T]⟩
  have : FiniteDimensional 𝕜 (LinearMap.range (T : JamesSpace 𝕜 p →ₗ[𝕜] JamesSpace 𝕜 p)) :=
    Submodule.finiteDimensional_of_le hle
  exact ⟨T, hT_ne, bidualQuotAlgHom_eq_zero_of_isCompactOperator 𝕜 p
    (LinearMap.HasFiniteRange.isCompactOperator Submodule.FG.of_finite)⟩

end BidualQuotAlgHom

/-! ### Section 4: Loy–Willis compactness theorem (`1 < p < q`) -/

section LoyWillis

private lemma exists_coord_convergent_subseq {𝕜 : Type*} [RCLike 𝕜] {R : ℝ}
    (u : ℕ → ℕ → 𝕜) (hu : ∀ k n, ‖u k n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → 𝕜), StrictMono φ ∧ ∀ n, Tendsto (fun k ↦ u (φ k) n) atTop (𝓝 (w n)) := by
  have : LocallyCompactSpace 𝕜 := inferInstance
  have hK : IsCompact (Set.univ.pi fun _ : ℕ ↦ Metric.closedBall (0 : 𝕜) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) R
  obtain ⟨w, -, φ, hφ, hlim⟩ := hK.isSeqCompact (fun k n _ ↦ by simpa using hu k n)
  exact ⟨φ, w, hφ, tendsto_pi_nhds.1 hlim⟩

/-- **Loy–Willis theorem** (1989, Theorem 4.5): for `1 < p < q`, every continuous linear operator
`T : JamesSpace 𝕜 q →L[𝕜] JamesSpace 𝕜 p` is compact. -/
theorem isCompactOperator_of_lt {𝕜 : Type*} {p q : ℝ} [RCLike 𝕜] [Fact (1 < p)] [Fact (1 < q)]
    (hpq : p < q) (T : JamesSpace 𝕜 q →L[𝕜] JamesSpace 𝕜 p) :
    IsCompactOperator T := by
  classical
  have hp1 : 1 < p := Fact.out
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hq0 : 0 < q := lt_trans hp0 hpq
  change IsCompactOperator (T : JamesSpace 𝕜 q →ₗ[𝕜] JamesSpace 𝕜 p)
  rw [isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap zero_lt_one]
  by_contra hnot_tb
  have hsep_seq : ∃ (ε : ℝ) (x : ℕ → JamesSpace 𝕜 q),
      0 < ε ∧ (∀ k, ‖x k‖ ≤ 1) ∧ ∀ j k, j < k → ε ≤ ‖T (x k) - T (x j)‖ := by
    rw [Metric.totallyBounded_iff] at hnot_tb; push Not at hnot_tb; obtain ⟨ε, hε, hcov⟩ := hnot_tb
    have hex_next (s : Finset (JamesSpace 𝕜 p)) :
        ∃ x : JamesSpace 𝕜 q, ‖x‖ ≤ 1 ∧ ∀ y ∈ s, ε ≤ dist (T x) y := by
      by_contra! hall; refine hcov s s.finite_toSet fun z hz ↦ ?_
      obtain ⟨x, hx1, rfl⟩ := hz; obtain ⟨y, hys, hlt⟩ := hall x (by simpa using hx1)
      exact Set.mem_iUnion₂.2 ⟨y, hys, by rwa [mem_ball]⟩
    let step (s : Finset (JamesSpace 𝕜 p)) : JamesSpace 𝕜 q := (hex_next s).choose
    let seqX : ℕ → JamesSpace 𝕜 q := fun k ↦ Nat.strongRecOn k fun m ih ↦
      step ((Finset.range m).attach.image fun i ↦ T (ih i.val (Finset.mem_range.1 i.property)))
    have hX_spec (k : ℕ) : ‖seqX k‖ ≤ 1 ∧
        ∀ y ∈ (Finset.range k).attach.image (fun i ↦ T (seqX i.val)), ε ≤ dist (T (seqX k)) y := by
      have heq : seqX k = step ((Finset.range k).attach.image fun i ↦ T (seqX i.val)) :=
        Nat.strongRecOn_eq _ k
      rw [heq]; exact (hex_next _).choose_spec
    refine ⟨ε, seqX, hε, fun k ↦ (hX_spec k).1, fun j k hjk ↦ ?_⟩
    simpa [dist_eq_norm] using (hX_spec k).2 _
      (Finset.mem_image.2 ⟨⟨j, Finset.mem_range.2 hjk⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨ε, x0, hε, hx0_norm, hx0_sep⟩ := hsep_seq
  obtain ⟨φ, wcoord, hφ, hw_tend⟩ := exists_coord_convergent_subseq (R := 1)
    (fun k n ↦ x0 k n) (fun k n ↦ (coord_norm_le_norm (x0 k) n).trans (hx0_norm k))
  let x : ℕ → JamesSpace 𝕜 q := fun k ↦ x0 (φ k)
  have hx_norm (k : ℕ) : ‖x k‖ ≤ 1 := hx0_norm (φ k)
  have hx_sep {j k : ℕ} (hjk : j < k) : ε ≤ ‖T (x k) - T (x j)‖ := hx0_sep (φ j) (φ k) (hφ hjk)
  let bq := schauderBasis 𝕜 q; let bp := schauderBasis 𝕜 p
  have hglide (A C : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ (B D : ℕ) (u : JamesSpace 𝕜 q), A < B ∧ C < D ∧ (∀ n, ¬(A ≤ n ∧ n < B) → u n = 0) ∧
        ‖u‖ ≤ 4 ∧ ‖T u - (bp.proj D (T u) - bp.proj C (T u))‖ ≤ η ∧
        ε / 2 ≤ ‖bp.proj D (T u) - bp.proj C (T u)‖ := by
    let δ : ℝ := min (η / 5) (ε / 16)
    have hδ : 0 < δ := by positivity
    have hfinA : Tendsto (fun k ↦ bq.proj A (x k)) atTop
        (𝓝 (∑ i ∈ Finset.range A, wcoord i • basisVec 𝕜 q i)) :=
      (tendsto_finsetSum (Finset.range A) fun i _ ↦ (hw_tend i).smul_const (basisVec 𝕜 q i)).congr
        fun k ↦ by
          symm; rw [SchauderBasis.proj_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [bq, x]
    obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.1 hfinA.cauchySeq (δ / (‖T‖ + 1))
      (div_pos hδ (by positivity))
    obtain ⟨ψ, zcoord, hψ, hz_tend⟩ := exists_coord_convergent_subseq (R := ‖T‖)
      (fun r n ↦ T (x (J + r)) n)
      (fun r n ↦ (coord_norm_le_norm (T (x (J + r))) n).trans
        ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg T) (hx_norm _))))
    have hfinC : Tendsto (fun r ↦ bp.proj C (T (x (J + ψ r)))) atTop
        (𝓝 (∑ i ∈ Finset.range C, zcoord i • basisVec 𝕜 p i)) :=
      (tendsto_finsetSum (Finset.range C) fun i _ ↦ (hz_tend i).smul_const (basisVec 𝕜 p i)).congr
        fun r ↦ by
          symm; rw [SchauderBasis.proj_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [bp]
    obtain ⟨R₀, hR₀⟩ := Metric.cauchySeq_iff.1 hfinC.cauchySeq δ hδ
    let j := J + ψ R₀; let k := J + ψ (R₀ + 1)
    have hjk : j < k := Nat.add_lt_add_left (hψ (Nat.lt_succ_self R₀)) J
    have hprojC_small : ‖bp.proj C (T (x k - x j))‖ ≤ δ := by
      rw [map_sub, map_sub, ← dist_eq_norm]; exact (hR₀ (R₀ + 1) (Nat.le_succ R₀) R₀ le_rfl).le
    have hprojA_jk : ‖bq.proj A (x k - x j)‖ ≤ 2 * (δ / (‖T‖ + 1)) := by
      have hsub (m : ℕ) (hm : J ≤ m) : ‖bq.proj A (x m - x J)‖ ≤ δ / (‖T‖ + 1) := by
        rw [map_sub, ← dist_eq_norm]; exact (hJ m hm J le_rfl).le
      rw [show x k - x j = (x k - x J) - (x j - x J) by abel, map_sub]
      linarith [norm_sub_le (bq.proj A (x k - x J)) (bq.proj A (x j - x J)),
        hsub k (by omega), hsub j (by omega)]
    let d : JamesSpace 𝕜 q := x k - x j
    obtain ⟨B₀, hB₀⟩ := (Metric.tendsto_atTop.1 (bq.tendsto_proj d)) (δ / (‖T‖ + 1))
      (div_pos hδ (by positivity))
    let B := max (A + 1) B₀
    let u : JamesSpace 𝕜 q := bq.proj B d - bq.proj A d
    have hd_norm : ‖d‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hx_norm k, hx_norm j])
    have hu_norm : ‖u‖ ≤ 4 := (norm_proj_sub_proj_le d A B).trans (by linarith)
    have hB_err : ‖d - bq.proj B d‖ ≤ δ / (‖T‖ + 1) := by
      simpa [dist_comm, dist_eq_norm] using (hB₀ B (le_max_right _ _)).le
    have hdu_err : ‖d - u‖ ≤ 3 * (δ / (‖T‖ + 1)) := by
      rw [show d - u = (d - bq.proj B d) + bq.proj A d by dsimp [u]; abel]
      linarith [norm_add_le (d - bq.proj B d) (bq.proj A d)]
    have hTdu_err : ‖T d - T u‖ ≤ 3 * δ := by
      rw [← map_sub]
      calc ‖T (d - u)‖ ≤ ‖T‖ * ‖d - u‖ := T.le_opNorm _
        _ ≤ (‖T‖ + 1) * (3 * (δ / (‖T‖ + 1))) := (mul_le_mul_of_nonneg_left hdu_err (norm_nonneg T))
          |>.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = 3 * δ := by field_simp
    obtain ⟨D₀, hD₀⟩ := (Metric.tendsto_atTop.1 (bp.tendsto_proj (T u))) δ hδ
    let D := max (C + 1) D₀
    have hTD_err : ‖T u - bp.proj D (T u)‖ ≤ δ := by
      simpa [dist_comm, dist_eq_norm] using (hD₀ D (le_max_right _ _)).le
    have hTC_err : ‖bp.proj C (T u)‖ ≤ 4 * δ := by
      have hproj_diff : ‖bp.proj C (T d - T u)‖ ≤ ‖T d - T u‖ :=
        ((bp.proj C).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_schauderBasis_proj_le_one 𝕜 p C))
      rw [show bp.proj C (T u) = bp.proj C (T d) - bp.proj C (T d - T u) by
        rw [← map_sub, sub_sub_cancel]]
      linarith [norm_sub_le (bp.proj C (T d)) (bp.proj C (T d - T u))]
    let v : JamesSpace 𝕜 p := bp.proj D (T u) - bp.proj C (T u)
    have hTuv_err : ‖T u - v‖ ≤ 5 * δ := by
      rw [show T u - v = (T u - bp.proj D (T u)) + bp.proj C (T u) by dsimp [v]; abel]
      linarith [norm_add_le (T u - bp.proj D (T u)) (bp.proj C (T u))]
    have hv_lower : ε / 2 ≤ ‖v‖ := by
      have hTd_sep : ε ≤ ‖T d‖ := by simpa [d, map_sub] using hx_sep hjk
      have htri : ‖T d‖ ≤ ‖T d - T u‖ + ‖T u - v‖ + ‖v‖ := by
        calc ‖T d‖ = ‖(T d - T u) + (T u - v) + v‖ := by congr 1; abel
          _ ≤ ‖T d - T u‖ + ‖T u - v‖ + ‖v‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith [min_le_right (η / 5) (ε / 16)]
    exact ⟨B, D, u, by omega, by omega, fun n hn ↦ proj_sub_proj_supp d (by omega) hn, hu_norm,
      hTuv_err.trans (by linarith [min_le_left (η / 5) (ε / 16)]), hv_lower⟩
  let ηseq (s : ℕ) : ℝ := (ε / 8) * (1 / 2 : ℝ) ^ (s + 1)
  choose gB gD gu hgAB hgCD hgu_supp hgu_norm hgu_err hgu_low using
    fun (pAC : ℕ × ℕ × ℕ) ↦ hglide pAC.1 pAC.2.1 (ηseq pAC.2.2) (by positivity)
  let state : ℕ → ℕ × ℕ := fun s ↦
    Nat.recOn s (0, 1) fun m prev ↦ (gB (prev.1, prev.2, m), gD (prev.1, prev.2, m) + 2)
  let Aseq (s : ℕ) : ℕ := (state s).1; let Bseq (s : ℕ) : ℕ := gB ((state s).1, (state s).2, s)
  let Cseq (s : ℕ) : ℕ := (state s).2; let Dseq (s : ℕ) : ℕ := gD ((state s).1, (state s).2, s)
  let useq (s : ℕ) : JamesSpace 𝕜 q := gu ((state s).1, (state s).2, s)
  let vseq (s : ℕ) : JamesSpace 𝕜 p := bp.proj (Dseq s) (T (useq s)) - bp.proj (Cseq s) (T (useq s))
  have hCD_lt (s : ℕ) : Cseq s < Dseq s := hgCD ((state s).1, (state s).2, s)
  have hAB_lt (s : ℕ) : Aseq s < Bseq s := hgAB ((state s).1, (state s).2, s)
  have hB_le_A : ∀ r s, r < s → Bseq r ≤ Aseq s := by
    intro r s hrs; induction hrs with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hAB_lt m).le
  have herr_sum (M : ℕ) : ∑ s ∈ Finset.range M, ηseq s ≤ ε / 8 := by
    have hgeom : ∑ s ∈ Finset.range M, (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := by
      have h1 := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) M
      calc ∑ s ∈ Finset.range M, (1 / 2 : ℝ) ^ (s + 1)
          = (1 / 2 : ℝ) * ∑ s ∈ Finset.range M, (1 / 2 : ℝ) ^ s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 - (1 / 2 : ℝ) ^ M := by rw [h1]; ring
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 / 2) ^ M by positivity]
    simpa only [ηseq, ← Finset.mul_sum, mul_one] using
      mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hexp_neg : 1 / q - 1 / p < 0 := sub_neg.2 (one_div_lt_one_div_of_lt hp0 hpq)
  have hlim_zero : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / q - 1 / p)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.2 hexp_neg)).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by simp
  have hlim_inf : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 / p)) atTop atTop :=
    ((tendsto_rpow_atTop (one_div_pos.2 hp0)).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ rfl
  let Kconst : ℝ := (‖T‖ + 1) * 2 ^ ((q + 1) / q) * 4 + 1
  have hK_pos : 0 < Kconst := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    ((tendsto_order.1 hlim_zero).2 ((ε / 12) / Kconst) (div_pos (by positivity) hK_pos))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (hlim_inf.eventually_gt_atTop 2)
  let M : ℕ := max (max M₁ M₂) 1
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have hv_sum_ge : (M : ℝ) ^ (1 / p) * (ε / 6) ≤ ‖∑ s ∈ Finset.range M, vseq s‖ := by
    have h1 := sum_rpow_le_norm_rpow_disjoint_blocks hM_pos_nat vseq Cseq Dseq zero_lt_one
      hCD_lt (fun _ ↦ le_rfl) (δ := ε / 3) (by positivity)
      (fun s n hn ↦ proj_sub_proj_supp (T (useq s)) (hCD_lt s).le hn)
      (fun s ↦ lt_of_lt_of_le (by linarith) (hgu_low ((state s).1, (state s).2, s)))
    rw [show (ε / 3) / 2 = ε / 6 by ring] at h1
    have h2 : ((M : ℝ) ^ (1 / p) * (ε / 6)) ^ p = (M : ℝ) * (ε / 6) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hp0).1 (h2 ▸ h1)
  have hTu_low : (M : ℝ) ^ (1 / p) * (ε / 12) ≤ ‖T (∑ s ∈ Finset.range M, useq s)‖ := by
    have hdiff : ‖∑ s ∈ Finset.range M, T (useq s) - ∑ s ∈ Finset.range M, vseq s‖ ≤ ε / 8 := by
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun s _ ↦ hgu_err ((state s).1, (state s).2, s)).trans (herr_sum M))
    have htri : ‖∑ s ∈ Finset.range M, vseq s‖ ≤ ‖T (∑ s ∈ Finset.range M, useq s)‖ + ε / 8 := by
      rw [map_sum]
      have h1 : ‖∑ s ∈ Finset.range M, vseq s‖ ≤
          ‖∑ s ∈ Finset.range M, T (useq s)‖ +
            ‖∑ s ∈ Finset.range M, T (useq s) - ∑ s ∈ Finset.range M, vseq s‖ := by
        simpa [norm_sub_rev] using
          norm_le_insert (∑ s ∈ Finset.range M, T (useq s)) (∑ s ∈ Finset.range M, vseq s)
      exact h1.trans (add_le_add le_rfl hdiff)
    have hMp_gt : 2 < (M : ℝ) ^ (1 / p) := hM₂ M (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith [mul_lt_mul_of_pos_right hMp_gt (show 0 < ε / 12 by positivity)]
  have hdisj_u : Pairwise fun r s : Fin M ↦
      Bseq r.val ≤ Aseq s.val ∨ Bseq s.val ≤ Aseq r.val := fun r s hrs ↦
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hrs)).imp (hB_le_A r.val s.val) (hB_le_A s.val r.val)
  have hTu_upp : ‖T (∑ s ∈ Finset.range M, useq s)‖ < Kconst * (M : ℝ) ^ (1 / q) := by
    rw [(Fin.sum_univ_eq_sum_range useq M).symm]
    calc ‖T (∑ r : Fin M, useq r.val)‖
        ≤ ‖T‖ * ‖∑ r : Fin M, useq r.val‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (2 ^ ((q + 1) / q) * 4 * (M : ℝ) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left
            (norm_sum_disjoint_blocks_le (fun r ↦ useq r.val) (fun r ↦ Aseq r.val)
              (fun r ↦ Bseq r.val)
              (by positivity) (fun r n hn ↦ hgu_supp ((state r.val).1, (state r.val).2, r.val) n hn)
              (fun r ↦ hgu_norm ((state r.val).1, (state r.val).2, r.val)) hdisj_u) (norm_nonneg T)
      _ < Kconst * (M : ℝ) ^ (1 / q) := by
          dsimp [Kconst]
          have hMq_pos : 0 < (M : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hM_pos _
          have h2q_pos : 0 < (2 : ℝ) ^ ((q + 1) / q) * 4 := by positivity
          nlinarith
  have hsmall := hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
  have hcontra : Kconst * (M : ℝ) ^ (1 / q) < (M : ℝ) ^ (1 / p) * (ε / 12) := by
    have hMp_pos : 0 < (M : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hM_pos _
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsmall hMp_pos) hK_pos
    calc Kconst * (M : ℝ) ^ (1 / q)
        = Kconst * ((M : ℝ) ^ (1 / q - 1 / p) * (M : ℝ) ^ (1 / p)) := by
          rw [← Real.rpow_add hM_pos, sub_add_cancel]
      _ < Kconst * (((ε / 12) / Kconst) * (M : ℝ) ^ (1 / p)) := h1
      _ = (M : ℝ) ^ (1 / p) * (ε / 12) := by field_simp
  linarith

end LoyWillis

end JamesSpace

end SequenceSpace
