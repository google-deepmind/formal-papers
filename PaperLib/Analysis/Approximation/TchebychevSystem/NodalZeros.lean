/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.TchebychevSystem.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Nodal Zeros and the Karlin–Studden Weighted Zero-Multiplicity Bound

Nodal (sign-changing) and non-nodal interior zeros of linear combinations from a continuous
Tchebychev ($T$-)system on a compact interval `[a, b]`, punctured-neighborhood characterization
(`Real.nodalZero_iff_exists_forall_mul_neg`), and Karlin–Studden's weighted zero-multiplicity
bound `P.card + 2 * N.card ≤ M - 1`
(`Real.IsTchebychevSystemOn.card_nodal_add_two_mul_card_nonNodal_le`).

## Main declarations

* `Real.NodalZero` (`_def`, `_iff`): interior sign-changing zero of `q : ℝ → ℝ` on `(a, b)`.
* `Real.nodalZero_iff_exists_forall_mul_neg`: characterization of `NodalZero` via opposite
  strict signs on punctured neighborhoods when `q` is continuous on `[a, b]` with finitely many
  zeros.
* `Real.IsTchebychevSystemOn.card_nodal_add_two_mul_card_nonNodal_le`: Karlin–Studden weighted
  zero-multiplicity bound `P.card + 2 * N.card ≤ M - 1`.

## References

* Bakytzhan Kurmanbek, Elina Robeva, *Multivariate Super-Resolution without Separation*,
  arXiv:2210.09979 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Real

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pos_mul_of_continuousOn_ne_zero {q : ℝ → ℝ} {a b x y : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hno : ∀ w ∈ Set.Icc x y, q w ≠ 0) : 0 < q x * q y := by
  have hqx_ne : q x ≠ 0 := hno x ⟨le_rfl, hxy⟩
  have hqy_ne : q y ≠ 0 := hno y ⟨hxy, le_rfl⟩
  have hcont : ContinuousOn q (Set.Icc x y) := hq.mono (Set.Icc_subset_Icc hax hyb)
  rcases lt_or_gt_of_ne hqx_ne with hxn | hxp <;> rcases lt_or_gt_of_ne hqy_ne with hyn | hyp
  · exact mul_pos_of_neg_of_neg hxn hyn
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxy hcont ⟨hxn.le, hyp.le⟩
    exact (hno w hw hw0).elim
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hxy hcont ⟨hyn.le, hxp.le⟩
    exact (hno w hw hw0).elim
  · exact mul_pos hxp hyp

private lemma pos_mul_uIcc_of_continuousOn_ne_zero {q : ℝ → ℝ} {a b x y : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hno : ∀ w ∈ Set.uIcc x y, q w ≠ 0) : 0 < q x * q y := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at hno; exact pos_mul_of_continuousOn_ne_zero hq hx.1 hxy hy.2 hno
  · rw [Set.uIcc_of_ge hyx] at hno; rw [mul_comm]
    exact pos_mul_of_continuousOn_ne_zero hq hy.1 hyx hx.2 hno

/-- An interior point `y ∈ Set.Ioo a b` is a **nodal zero** (sign-changing zero) of `q : ℝ → ℝ`
on `(a, b)` if `q y = 0` and in every neighborhood of `y` inside `(a, b)`, `q` takes strictly
opposite signs to the left and to the right of `y`. -/
def NodalZero (q : ℝ → ℝ) (a b y : ℝ) : Prop :=
  y ∈ Set.Ioo a b ∧ q y = 0 ∧
    ∀ δ > 0, ∃ u ∈ Set.Ioo (max a (y - δ)) y, ∃ v ∈ Set.Ioo y (min b (y + δ)), q u * q v < 0

/-- Definitional characterization of `Real.NodalZero`. -/
theorem nodalZero_def (q : ℝ → ℝ) (a b y : ℝ) :
    NodalZero q a b y ↔
      y ∈ Set.Ioo a b ∧ q y = 0 ∧
        ∀ δ > 0, ∃ u ∈ Set.Ioo (max a (y - δ)) y,
          ∃ v ∈ Set.Ioo y (min b (y + δ)), q u * q v < 0 := Iff.rfl

/-- Simplification equivalence for `Real.NodalZero`. -/
@[simp, grind =]
theorem nodalZero_iff {q : ℝ → ℝ} {a b y : ℝ} :
    NodalZero q a b y ↔
      y ∈ Set.Ioo a b ∧ q y = 0 ∧
        ∀ δ > 0, ∃ u ∈ Set.Ioo (max a (y - δ)) y,
          ∃ v ∈ Set.Ioo y (min b (y + δ)), q u * q v < 0 := Iff.rfl

private lemma exists_isolated_sign_nhds_of_not_nodalZero
    {q : ℝ → ℝ} {a b y : ℝ} (hq_cont : ContinuousOn q (Set.Icc a b))
    {Z : Finset ℝ} (hZ : ∀ x ∈ Set.Icc a b, q x = 0 → x ∈ Z)
    (hy_oo : y ∈ Set.Ioo a b) (hy_zero : q y = 0) (hy_not : ¬ NodalZero q a b y) :
    ∃ (σ : ℝ) (δ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo a b ∧ (∀ z ∈ Z, z ≠ y → 3 * δ ≤ |z - y|) ∧
      ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → 0 < σ * q x := by
  classical
  obtain ⟨δ₁, hδ₁, hnonneg⟩ : ∃ δ > 0,
      ∀ u ∈ Set.Ioo (max a (y - δ)) y, ∀ v ∈ Set.Ioo y (min b (y + δ)), 0 ≤ q u * q v := by
    by_contra h; push Not at h; exact hy_not ⟨hy_oo, hy_zero, h⟩
  let dZ : ℝ := if hne : (Z.erase y).Nonempty then
    (Z.erase y).inf' hne (fun z ↦ |z - y|) else 1
  have hdZ_pos : 0 < dZ := by
    dsimp [dZ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro z hz
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))
    · exact zero_lt_one
  have hya : 0 < y - a := sub_pos.mpr hy_oo.1; have hby : 0 < b - y := sub_pos.mpr hy_oo.2
  let δ : ℝ := min ((min (y - a) (b - y)) / 2) (min (δ₁ / 2) (dZ / 3))
  have hδ_pos : 0 < δ := by positivity
  have h1 : δ ≤ (y - a) / 2 := (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have h2 : δ ≤ (b - y) / 2 := (min_le_left _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hIcc_oo : Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo a b := fun x hx ↦
    ⟨by linarith [hx.1, hy_oo.1], by linarith [hx.2, hy_oo.2]⟩
  have hZ_sep : ∀ z ∈ Z, z ≠ y → 3 * δ ≤ |z - y| := fun z hz hzy ↦ by
    have hz_er : z ∈ Z.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
    have hdZ_le : dZ ≤ |z - y| := by
      dsimp [dZ]; split_ifs with hne
      · exact Finset.inf'_le _ hz_er
      · exact (hne ⟨z, hz_er⟩).elim
    have hδ_le : δ ≤ dZ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hq_ne : ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → q x ≠ 0 := fun x hx hxy hqx ↦ by
    have h3 : 3 * δ ≤ |x - y| := hZ_sep x (hZ x (Set.Ioo_subset_Icc_self (hIcc_oo hx)) hqx) hxy
    have habs : |x - y| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith
  have hIcc_sub₁ : Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo (max a (y - δ₁)) (min b (y + δ₁)) :=
    fun x hx ↦ by
      have hδ_le : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨max_lt (hIcc_oo hx).1 (by linarith [hx.1]), lt_min (hIcc_oo hx).2 (by linarith [hx.2])⟩
  let u₀ : ℝ := y - δ
  have hu₀_mem : u₀ ∈ Set.Icc (y - δ) (y + δ) := ⟨le_rfl, by linarith⟩
  have hqu₀_ne : q u₀ ≠ 0 := hq_ne u₀ hu₀_mem (by linarith)
  have hsame : ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → 0 < q u₀ * q x := fun x hx hxy ↦ by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine pos_mul_of_continuousOn_ne_zero hq_cont (hIcc_oo hu₀_mem).1.le hx.1
        (hlt.le.trans hy_oo.2.le) fun w hw ↦
          hq_ne w ⟨hw.1, hw.2.trans (hlt.le.trans (by linarith [hδ_pos]))⟩ (hw.2.trans_lt hlt).ne
    · exact lt_of_le_of_ne (hnonneg u₀ ⟨(hIcc_sub₁ hu₀_mem).1, by linarith⟩ x
        ⟨hgt, (hIcc_sub₁ hx).2⟩) (mul_ne_zero hqu₀_ne (hq_ne x hx hxy)).symm
  rcases lt_or_gt_of_ne hqu₀_ne with hqu₀_neg | hqu₀_pos
  · exact ⟨-1, δ, Or.inr rfl, hδ_pos, hIcc_oo, hZ_sep, fun x hx hxy ↦ by
      have := neg_of_mul_pos_right (hsame x hx hxy) hqu₀_neg.le; linarith⟩
  · exact ⟨1, δ, Or.inl rfl, hδ_pos, hIcc_oo, hZ_sep, fun x hx hxy ↦ by
      have := pos_of_mul_pos_right (hsame x hx hxy) hqu₀_pos.le; linarith⟩

/-- Characterization of `NodalZero` via opposite strict signs on punctured neighborhoods when `q`
is continuous on `[a, b]` and has finitely many zeros in `[a, b]`. -/
theorem nodalZero_iff_exists_forall_mul_neg {q : ℝ → ℝ} {a b y : ℝ}
    (hq_cont : ContinuousOn q (Set.Icc a b)) (hfin : {x ∈ Set.Icc a b | q x = 0}.Finite) :
    NodalZero q a b y ↔
      y ∈ Set.Ioo a b ∧ q y = 0 ∧
        ∃ δ > 0, ∀ u ∈ Set.Ioo (max a (y - δ)) y, ∀ v ∈ Set.Ioo y (min b (y + δ)),
          q u * q v < 0 := by
  constructor
  · rintro ⟨hy_oo, hy_zero, hnod⟩; refine ⟨hy_oo, hy_zero, ?_⟩
    let Z : Finset ℝ := hfin.toFinset
    have hZ : ∀ x ∈ Set.Icc a b, q x = 0 → x ∈ Z := fun x hx hqx ↦ hfin.mem_toFinset.mpr ⟨hx, hqx⟩
    let dZ : ℝ := if hne : (Z.erase y).Nonempty then
      (Z.erase y).inf' hne (fun z ↦ |z - y|) else 1
    have hdZ_pos : 0 < dZ := by
      dsimp [dZ]; split_ifs with hne
      · rw [Finset.lt_inf'_iff hne]; intro z hz
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))
      · exact zero_lt_one
    have hya : 0 < y - a := sub_pos.mpr hy_oo.1; have hby : 0 < b - y := sub_pos.mpr hy_oo.2
    let δ : ℝ := min ((min (y - a) (b - y)) / 2) (dZ / 2)
    have hδ_pos : 0 < δ := by positivity
    have h1 : δ ≤ (y - a) / 2 := (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : δ ≤ (b - y) / 2 := (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hIoo_sub : Set.Ioo (y - δ) (y + δ) ⊆ Set.Ioo a b := fun x hx ↦
      ⟨by linarith [hx.1, hy_oo.1], by linarith [hx.2, hy_oo.2]⟩
    have hq_ne : ∀ x ∈ Set.Ioo (y - δ) (y + δ), x ≠ y → q x ≠ 0 := fun x hx hxy hqx ↦ by
      have hx_er : x ∈ Z.erase y := Finset.mem_erase.mpr
        ⟨hxy, hZ x (Set.Ioo_subset_Icc_self (hIoo_sub hx)) hqx⟩
      have hdZ_le : dZ ≤ |x - y| := by
        dsimp [dZ]; split_ifs with hne
        · exact Finset.inf'_le _ hx_er
        · exact (hne ⟨x, hx_er⟩).elim
      have hδ_le : δ ≤ dZ / 2 := min_le_right _ _
      have habs : |x - y| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hnod δ hδ_pos
    have hmax_eq : max a (y - δ) = y - δ := max_eq_right (by linarith [hy_oo.1])
    have hmin_eq : min b (y + δ) = y + δ := min_eq_right (by linarith [hy_oo.2])
    rw [hmax_eq] at hu₀; rw [hmin_eq] at hv₀
    refine ⟨δ, hδ_pos, fun u hu v hv ↦ ?_⟩; rw [hmax_eq] at hu; rw [hmin_eq] at hv
    have hu₀_sub : Set.Ioo (y - δ) y ⊆ Set.Ioo (y - δ) (y + δ) := fun w hw ↦
      ⟨hw.1, hw.2.trans (by linarith)⟩
    have hv₀_sub : Set.Ioo y (y + δ) ⊆ Set.Ioo (y - δ) (y + δ) := fun w hw ↦
      ⟨(by linarith : y - δ < y).trans hw.1, hw.2⟩
    have hsame_left : 0 < q u₀ * q u := pos_mul_uIcc_of_continuousOn_ne_zero hq_cont
      (Set.Ioo_subset_Icc_self (hIoo_sub (hu₀_sub hu₀)))
      (Set.Ioo_subset_Icc_self (hIoo_sub (hu₀_sub hu))) fun w hw ↦
        have hw_oo : w ∈ Set.Ioo (y - δ) y :=
          ⟨(lt_min hu₀.1 hu.1).trans_le hw.1, hw.2.trans_lt (max_lt hu₀.2 hu.2)⟩
        hq_ne w (hu₀_sub hw_oo) hw_oo.2.ne
    have hsame_right : 0 < q v₀ * q v := pos_mul_uIcc_of_continuousOn_ne_zero hq_cont
      (Set.Ioo_subset_Icc_self (hIoo_sub (hv₀_sub hv₀)))
      (Set.Ioo_subset_Icc_self (hIoo_sub (hv₀_sub hv))) fun w hw ↦
        have hw_oo : w ∈ Set.Ioo y (y + δ) :=
          ⟨(lt_min hv₀.1 hv.1).trans_le hw.1, hw.2.trans_lt (max_lt hv₀.2 hv.2)⟩
        hq_ne w (hv₀_sub hw_oo) hw_oo.1.ne'
    nlinarith [mul_pos hsame_left hsame_right,
      show (q u₀ * q u) * (q v₀ * q v) = (q u₀ * q v₀) * (q u * q v) by ring]
  · rintro ⟨hy_oo, hy_zero, δ₀, hδ₀, hmul⟩; refine ⟨hy_oo, hy_zero, fun δ hδ ↦ ?_⟩
    have hya : 0 < y - a := sub_pos.mpr hy_oo.1; have hby : 0 < b - y := sub_pos.mpr hy_oo.2
    let η : ℝ := min (min δ δ₀) (min (y - a) (b - y))
    have hη_pos : 0 < η := by positivity
    have hη_ya : η ≤ y - a := (min_le_right _ _).trans (min_le_left _ _)
    have hη_by : η ≤ b - y := (min_le_right _ _).trans (min_le_right _ _)
    have hη_d : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hη_d0 : η ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨y - η / 2, ⟨max_lt (by linarith) (by linarith), by linarith⟩,
      y + η / 2, ⟨by linarith, lt_min (by linarith) (by linarith)⟩,
      hmul _ ⟨max_lt (by linarith) (by linarith), by linarith⟩
        _ ⟨by linarith, lt_min (by linarith) (by linarith)⟩⟩

/-- **Karlin–Studden weighted zero-multiplicity bound**: for a continuous `T`-system `φ` on
`Set.Icc a b` (`a < b`) and any nonzero linear combination `q := fun x ↦ ∑ m, c m * φ m x`,
if `P : Finset ℝ` consists of zeros of `q` in `{a, b}` or interior nodal zeros of `q`, and
`N : Finset ℝ` consists of interior non-nodal zeros of `q`, then
`P.card + 2 * N.card ≤ M - 1`. -/
theorem IsTchebychevSystemOn.card_nodal_add_two_mul_card_nonNodal_le
    {M : ℕ} {φ : Fin M → ℝ → ℝ} {a b : ℝ}
    (hφ : IsTchebychevSystemOn φ (Set.Icc a b)) (hab : a < b)
    {c : Fin M → ℝ} (hc : c ≠ 0) (P N : Finset ℝ)
    (hP : ∀ x ∈ P, x ∈ Set.Icc a b ∧ (∑ m, c m * φ m x) = 0 ∧
      (x = a ∨ x = b ∨ NodalZero (fun t ↦ ∑ m, c m * φ m t) a b x))
    (hN : ∀ y ∈ N, y ∈ Set.Ioo a b ∧ (∑ m, c m * φ m y) = 0 ∧
      ¬ NodalZero (fun t ↦ ∑ m, c m * φ m t) a b y) :
    P.card + 2 * N.card ≤ M - 1 := by
  classical
  by_contra hlt; push Not at hlt
  have hge : M ≤ P.card + 2 * N.card := by omega
  let q : ℝ → ℝ := fun x ↦ ∑ m, c m * φ m x
  have hq_cont : ContinuousOn q (Set.Icc a b) :=
    continuousOn_sum Finset.univ (fun m x ↦ c m * φ m x) (Set.Icc a b)
      fun m _ ↦ continuousOn_const.mul (hφ.1 m)
  have hZ_fin : {x ∈ Set.Icc a b | q x = 0}.Finite := hφ.finite_zeros hab hc
  let Z : Finset ℝ := hZ_fin.toFinset
  have hZ_mem : ∀ {x}, x ∈ Z ↔ x ∈ Set.Icc a b ∧ q x = 0 := fun {x} ↦ hZ_fin.mem_toFinset
  have hZ_lt : Z.card < M :=
    hφ.card_zeros_lt hab hc (Z := Z) (fun x hx ↦ (hZ_mem.mp hx).1) (fun x hx ↦ (hZ_mem.mp hx).2)
  have hPZ : P ⊆ Z := fun x hx ↦ hZ_mem.mpr ⟨(hP x hx).1, (hP x hx).2.1⟩
  have hNZ : N ⊆ Z := fun y hy ↦ hZ_mem.mpr ⟨Set.Ioo_subset_Icc_self (hN y hy).1, (hN y hy).2.1⟩
  have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun x hxP hxN ↦ by
    rcases (hP x hxP).2.2 with rfl | rfl | hnod
    · exact (hN x hxN).1.1.ne rfl
    · exact (hN x hxN).1.2.ne rfl
    · exact (hN x hxN).2.2 hnod
  have hP_lt : P.card < M := (Finset.card_le_card hPZ).trans_lt hZ_lt
  let k : ℕ := (M - P.card + 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ N.card := by omega
  obtain ⟨N', hN'N, hN'_card⟩ := Finset.exists_subset_card_eq hk_le
  have hk_cases : P.card + 2 * N'.card = M ∨ P.card + 2 * N'.card = M + 1 := by omega
  obtain ⟨P_ext, N_act, hP_ext_Z, hN_act_N', hPN_act_disj, hcount_eq, hN_act_ne,
      hPN'_le, hP_ext_sub⟩ :
      ∃ P_ext N_act : Finset ℝ, P_ext ⊆ Z ∧ N_act ⊆ N' ∧ Disjoint P_ext N_act ∧
        P_ext.card + 2 * N_act.card = M ∧ N_act.Nonempty ∧
        P.card + N'.card ≤ M ∧ P_ext ⊆ P ∪ N' := by
    rcases hk_cases with hM_eq | hM_succ
    · exact ⟨P, N', hPZ, Subset.rfl, Finset.disjoint_of_subset_right hN'N hPN_disj, hM_eq,
        Finset.card_pos.mp (by omega), by omega, Finset.subset_union_left⟩
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < N'.card)
      have hy₀N : y₀ ∈ N := hN'N hy₀
      have hy₀_not_P : y₀ ∉ P := Finset.disjoint_right.mp hPN_disj hy₀N
      refine ⟨insert y₀ P, N'.erase y₀, Finset.insert_subset_iff.mpr ⟨hNZ hy₀N, hPZ⟩,
        Finset.erase_subset _ _, ?_, ?_, ?_, by omega,
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right P hy₀, Finset.subset_union_left⟩⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase y₀ N', Finset.disjoint_of_subset_right
          (Finset.erase_subset y₀ N') (Finset.disjoint_of_subset_right hN'N hPN_disj)⟩
      · rw [Finset.card_insert_of_notMem hy₀_not_P, Finset.card_erase_of_mem hy₀]; omega
      · rw [← Finset.card_pos]; by_contra h0
        have hN_act0 : (N'.erase y₀).card = 0 := by omega
        rw [Finset.card_erase_of_mem hy₀] at hN_act0
        have hP_ext_M : (insert y₀ P).card = M := by
          rw [Finset.card_insert_of_notMem hy₀_not_P]; omega
        have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hNZ hy₀N, hPZ⟩); omega
  have hN_act_N : N_act ⊆ N := hN_act_N'.trans hN'N
  have hN_act_Z : N_act ⊆ Z := hN_act_N.trans hNZ
  obtain ⟨R, hR_sub, hR_card⟩ :=
    ((Set.Ioo_infinite hab).sdiff Z.finite_toSet).exists_subset_card_eq (M - (P.card + N'.card))
  have hPN'_disj : Disjoint P N' := Finset.disjoint_of_subset_right hN'N hPN_disj
  have hPR_disj : Disjoint P R := Finset.disjoint_left.mpr fun x hxP hxR ↦ (hR_sub hxR).2 (hPZ hxP)
  have hN'R_disj : Disjoint N' R := Finset.disjoint_left.mpr fun x hxN' hxR ↦
    (hR_sub hxR).2 (hNZ (hN'N hxN'))
  let S_nodes : Finset ℝ := P ∪ N' ∪ R
  have hS_nodes_card : S_nodes.card = M := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPR_disj, hN'R_disj⟩),
      Finset.card_union_of_disjoint hPN'_disj, hR_card]; omega
  have hS_nodes_sub : ∀ x ∈ S_nodes, x ∈ Set.Icc a b := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxPN' | hxR
    · rcases Finset.mem_union.mp hxPN' with hxP | hxN'
      · exact (hP x hxP).1
      · exact Set.Ioo_subset_Icc_self (hN x (hN'N hxN')).1
    · exact Set.Ioo_subset_Icc_self (hR_sub hxR).1
  have hnhds : ∀ y ∈ N_act, ∃ (σ : ℝ) (δ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      Set.Icc (y - δ) (y + δ) ⊆ Set.Ioo a b ∧ (∀ z ∈ Z, z ≠ y → 3 * δ ≤ |z - y|) ∧
      ∀ x ∈ Set.Icc (y - δ) (y + δ), x ≠ y → 0 < σ * q x := fun y hy ↦
    exists_isolated_sign_nhds_of_not_nodalZero hq_cont
      (fun x hx hqx ↦ hZ_mem.mpr ⟨hx, hqx⟩) (hN y (hN_act_N hy)).1
      (hN y (hN_act_N hy)).2.1 (hN y (hN_act_N hy)).2.2
  choose σ δ hσ_pm hδ_pos hIcc_oo hZ_sep hsign_nhds using hnhds
  let target : ℝ → ℝ := fun x ↦ if hx : x ∈ N_act then σ x hx else 0
  set f : Fin M → C(Set.Icc a b, ℝ) := fun m ↦
    ⟨fun x : Set.Icc a b ↦ φ m x, continuousOn_iff_continuous_domRestrict.mp (hφ.1 m)⟩
  set V : Submodule ℝ C(Set.Icc a b, ℝ) := Submodule.span ℝ (Set.range f)
  have hli : LinearIndependent ℝ f := Fintype.linearIndependent_iff.mpr fun v hv ↦
    Fintype.linearIndependent_iff.mp (hφ.linearIndependent hab) v (funext fun x ↦ by
      have hx := DFunLike.congr_fun hv x
      simp only [f, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, zero_apply] at hx
      change (∑ m : Fin M, v m * φ m x.val) = 0 at hx
      simpa [smul_eq_mul] using hx)
  let bas : Module.Basis (Fin M) ℝ V := Module.Basis.span hli
  have hV : ContinuousMap.IsHaarSubspace V M := hφ.isHaarSubspace hab
  let emb : Fin M ↪ ℝ := (S_nodes.orderEmbOfFin hS_nodes_card).toEmbedding
  let x_nodes : Fin M → Set.Icc a b := fun j ↦ ⟨emb j, hS_nodes_sub (emb j)
    (Finset.orderEmbOfFin_mem S_nodes hS_nodes_card j)⟩
  have hx_inj : Function.Injective x_nodes := fun j₁ j₂ hjj ↦
    emb.injective (by simpa [x_nodes] using congrArg Subtype.val hjj)
  obtain ⟨uV, huV_eval, _⟩ := (ContinuousMap.isHaarSubspace_iff_existsUnique_eval bas).mp
    hV x_nodes hx_inj (fun j ↦ target (emb j))
  let d : Fin M → ℝ := bas.equivFun uV
  have huV_eq : uV.val = ∑ m : Fin M, d m • f m := by
    have h1 := congrArg Subtype.val (bas.sum_equivFun uV); rw [Submodule.coe_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    change d m • (Module.Basis.span hli m : C(Set.Icc a b, ℝ)) = d m • f m
    rw [Module.Basis.span_apply]
  let u : ℝ → ℝ := fun x ↦ ∑ m : Fin M, d m * φ m x
  have hu_eq_on : ∀ (x : ℝ) (hx : x ∈ Set.Icc a b), u x = uV.val ⟨x, hx⟩ := fun x hx ↦ by
    rw [huV_eq]; simp only [u, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]; rfl
  have hu_node : ∀ x ∈ S_nodes, u x = target x := fun x hx ↦ by
    obtain ⟨j, hj⟩ := (S_nodes.orderIsoOfFin hS_nodes_card).surjective ⟨x, hx⟩
    have hj_eq : emb j = x := congrArg Subtype.val hj
    rw [hu_eq_on x (hS_nodes_sub x hx),
      (Subtype.ext hj_eq.symm : (⟨x, hS_nodes_sub x hx⟩ : Set.Icc a b) = x_nodes j), ← hj_eq]
    exact huV_eval j
  have hu_N_act : ∀ y (hy : y ∈ N_act), u y = σ y hy := fun y hy ↦ by
    rw [hu_node y (Finset.mem_union_left R (Finset.mem_union_right P (hN_act_N' hy)))]
    dsimp [target]; split_ifs; rfl
  have hu_P_ext : ∀ x ∈ P_ext, u x = 0 := fun x hx ↦ by
    have hx_not : x ∉ N_act := Finset.disjoint_left.mp hPN_act_disj hx
    rw [hu_node x (Finset.mem_union_left R (hP_ext_sub hx))]; dsimp [target]; split_ifs; rfl
  let m_q : ℝ := N_act.attach.inf' (Finset.attach_nonempty_iff.mpr hN_act_ne)
    fun y ↦ min (σ y.val y.property * q (y.val -
        δ y.val y.property)) (σ y.val y.property * q (y.val + δ y.val y.property))
  have hm_q_pos : 0 < m_q := by
    rw [Finset.lt_inf'_iff]; rintro ⟨y, hy⟩ _
    exact lt_min
      (hsign_nhds y hy _ ⟨le_rfl, by linarith [hδ_pos y hy]⟩ (by linarith [hδ_pos y hy]))
      (hsign_nhds y hy _ ⟨by linarith [hδ_pos y hy], le_rfl⟩ (by linarith [hδ_pos y hy]))
  let ε : ℝ := m_q / (2 * (‖uV.val‖ + 1))
  have hε_pos : 0 < ε := by positivity
  let c_eps : Fin M → ℝ := fun m ↦ c m - ε * d m
  let q_eps : ℝ → ℝ := fun x ↦ ∑ m : Fin M, c_eps m * φ m x
  have hq_eps_eq : ∀ x, q_eps x = q x - ε * u x := fun x ↦ by
    simp only [q_eps, c_eps, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, q, u]
  have hc_eps_ne : c_eps ≠ 0 := by
    obtain ⟨y₁, hy₁⟩ := hN_act_ne; intro h0
    have hval : q_eps y₁ = 0 := by dsimp [q_eps]; simp [h0]
    rw [hq_eps_eq y₁] at hval; dsimp [q] at hval
    rw [(hN y₁ (hN_act_N hy₁)).2.1, zero_sub, hu_N_act y₁ hy₁] at hval
    rcases hσ_pm y₁ hy₁ with h1 | h1 <;> rw [h1] at hval <;> linarith
  have hq_eps_cont : ContinuousOn q_eps (Set.Icc a b) :=
    continuousOn_sum Finset.univ (fun m x ↦ c_eps m * φ m x) (Set.Icc a b)
      fun m _ ↦ continuousOn_const.mul (hφ.1 m)
  have hε_u_le : ∀ (x : ℝ) (hx : x ∈ Set.Icc a b) (s : ℝ), |s| = 1 → s * (ε * u x) ≤ m_q / 2 := by
    intro x hx s hs1
    have hux : |u x| ≤ ‖uV.val‖ := by
      rw [hu_eq_on x hx, ← Real.norm_eq_abs]; exact uV.val.norm_coe_le_norm ⟨x, hx⟩
    have h1 : ε * |u x| ≤ ε * ‖uV.val‖ := mul_le_mul_of_nonneg_left hux hε_pos.le
    have h2 : ε * ‖uV.val‖ ≤ m_q / 2 := by
      dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : s * (ε * u x) ≤ ε * |u x| := by
      calc s * (ε * u x) ≤ |s * (ε * u x)| := le_abs_self _
        _ = |s| * |ε * u x| := abs_mul _ _
        _ = ε * |u x| := by rw [hs1, one_mul, abs_mul, abs_of_pos hε_pos]
    linarith
  have hroots_y : ∀ y (hy : y ∈ N_act),
      ∃ r₁ ∈ Set.Ioo (y - δ y hy) y, ∃ r₂ ∈ Set.Ioo y (y + δ y hy),
        q_eps r₁ = 0 ∧ q_eps r₂ = 0 := fun y hy ↦ by
    let yL : ℝ := y - δ y hy; let yR : ℝ := y + δ y hy
    have hyL_Icc : yL ∈ Set.Icc a b := Set.Ioo_subset_Icc_self
      (hIcc_oo y hy ⟨le_rfl, by linarith [hδ_pos y hy]⟩)
    have hyR_Icc : yR ∈ Set.Icc a b := Set.Ioo_subset_Icc_self
      (hIcc_oo y hy ⟨by linarith [hδ_pos y hy], le_rfl⟩)
    have hy_Icc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self
      (hIcc_oo y hy ⟨by linarith [hδ_pos y hy], by linarith [hδ_pos y hy]⟩)
    have hm_le : m_q ≤ min (σ y hy * q yL) (σ y hy * q yR) :=
      Finset.inf'_le _ (Finset.mem_attach N_act ⟨y, hy⟩)
    have hσ_abs : |σ y hy| = 1 := by rcases hσ_pm y hy with h | h <;> simp [h]
    have hL_pos : 0 < σ y hy * q_eps yL := by
      rw [hq_eps_eq yL]; have := hm_le.trans (min_le_left _ _)
      have hub := hε_u_le yL hyL_Icc (σ y hy) hσ_abs; linarith
    have hmid_neg : σ y hy * q_eps y < 0 := by
      rw [hq_eps_eq y]; dsimp [q]
      rw [(hN y (hN_act_N hy)).2.1, zero_sub, hu_N_act y hy]
      rcases hσ_pm y hy with h | h <;> rw [h] <;> linarith
    have hR_pos : 0 < σ y hy * q_eps yR := by
      rw [hq_eps_eq yR]; have := hm_le.trans (min_le_right _ _)
      have hub := hε_u_le yR hyR_Icc (σ y hy) hσ_abs; linarith
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' (by linarith [hδ_pos y hy] : yL ≤ y)
      ((continuousOn_const.mul hq_eps_cont).mono (Set.Icc_subset_Icc hyL_Icc.1 hy_Icc.2))
      ⟨hmid_neg.le, hL_pos.le⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc (by linarith [hδ_pos y hy] : y ≤ yR)
      ((continuousOn_const.mul hq_eps_cont).mono (Set.Icc_subset_Icc hy_Icc.1 hyR_Icc.2))
      ⟨hmid_neg.le, hR_pos.le⟩
    have hσ_ne : σ y hy ≠ 0 := by rcases hσ_pm y hy with h | h <;> simp [h]
    have hr₁_zero : q_eps r₁ = 0 := (mul_eq_zero.mp hr₁_eq).resolve_left hσ_ne
    have hr₂_zero : q_eps r₂ = 0 := (mul_eq_zero.mp hr₂_eq).resolve_left hσ_ne
    refine ⟨r₁, ⟨lt_of_le_of_ne hr₁_mem.1 (fun h ↦ by
      have h0 : σ y hy * q_eps r₁ = 0 := by rw [hr₁_zero, mul_zero]
      rw [← h] at h0; exact hL_pos.ne' h0),
      lt_of_le_of_ne hr₁_mem.2 (fun h ↦ by
      have h0 : σ y hy * q_eps r₁ = 0 := by rw [hr₁_zero, mul_zero]
      rw [h] at h0; exact hmid_neg.ne h0)⟩,
      r₂, ⟨lt_of_le_of_ne hr₂_mem.1 (fun h ↦ by
      have h0 : σ y hy * q_eps r₂ = 0 := by rw [hr₂_zero, mul_zero]
      rw [← h] at h0; exact hmid_neg.ne h0),
      lt_of_le_of_ne hr₂_mem.2 (fun h ↦ by
      have h0 : σ y hy * q_eps r₂ = 0 := by rw [hr₂_zero, mul_zero]
      rw [h] at h0; exact hR_pos.ne' h0)⟩, hr₁_zero, hr₂_zero⟩
  choose r₁ hr₁_oo r₂ hr₂_oo hr₁_zero hr₂_zero using hroots_y
  let R₁ : Finset ℝ := N_act.attach.image fun y ↦ r₁ y.val y.property
  let R₂ : Finset ℝ := N_act.attach.image fun y ↦ r₂ y.val y.property
  have hIcc_disj : ∀ (y₁ y₂ : N_act), y₁.val ≠ y₂.val →
      Disjoint (Set.Icc (y₁.val - δ y₁.val y₁.property) (y₁.val + δ y₁.val y₁.property))
        (Set.Icc (y₂.val - δ y₂.val y₂.property) (y₂.val + δ y₂.val y₂.property)) := by
    intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hsep1 : 3 * δ y₁ hy₁ ≤ |y₂ - y₁| := hZ_sep y₁ hy₁ y₂ (hN_act_Z hy₂) hne.symm
    have hsep2 : 3 * δ y₂ hy₂ ≤ |y₁ - y₂| := hZ_sep y₂ hy₂ y₁ (hN_act_Z hy₁) hne
    have habs1 : |z - y₁| ≤ δ y₁ hy₁ :=
      abs_sub_le_iff.mpr ⟨by linarith [hz₁.2], by linarith [hz₁.1]⟩
    have habs2 : |z - y₂| ≤ δ y₂ hy₂ :=
      abs_sub_le_iff.mpr ⟨by linarith [hz₂.2], by linarith [hz₂.1]⟩
    have htri : |y₁ - y₂| ≤ |z - y₁| + |z - y₂| := by
      rw [abs_sub_comm z y₁]; simpa [sub_add_sub_cancel] using abs_sub_le y₁ z y₂
    rw [abs_sub_comm y₂ y₁] at hsep1; linarith [hδ_pos y₁ hy₁, hδ_pos y₂ hy₂]
  have hr_inj : ∀ (f_r : ∀ y (hy : y ∈ N_act), ℝ),
      (∀ y hy, f_r y hy ∈ Set.Ioo (y - δ y hy) (y + δ y hy)) →
      Function.Injective (fun y : N_act ↦ f_r y.val y.property) := by
    intro f_r hf_r y₁ y₂ hreq; by_contra hne
    change f_r y₁.val y₁.property = f_r y₂.val y₂.property at hreq
    have h1 := Set.Ioo_subset_Icc_self (hf_r y₁.val y₁.property)
    have h2 : f_r y₁.val y₁.property ∈ Set.Icc (y₂.val - δ y₂.val y₂.property) (y₂.val +
        δ y₂.val y₂.property) := by
      rw [hreq]; exact Set.Ioo_subset_Icc_self (hf_r y₂.val y₂.property)
    exact Set.disjoint_left.mp (hIcc_disj y₁ y₂ (fun h ↦ hne (Subtype.ext h))) h1 h2
  have hr₁_Ioo : ∀ y hy, r₁ y hy ∈ Set.Ioo (y - δ y hy) (y + δ y hy) := fun y hy ↦
    ⟨(hr₁_oo y hy).1, (hr₁_oo y hy).2.trans (by linarith [hδ_pos y hy])⟩
  have hr₂_Ioo : ∀ y hy, r₂ y hy ∈ Set.Ioo (y - δ y hy) (y + δ y hy) := fun y hy ↦
    ⟨(by linarith [hδ_pos y hy] : y - δ y hy < y).trans (hr₂_oo y hy).1, (hr₂_oo y hy).2⟩
  have hR₁_card : R₁.card = N_act.card := by
    dsimp [R₁]
    rw [Finset.card_image_iff.mpr fun y₁ _ y₂ _ h ↦ hr_inj r₁ hr₁_Ioo h, Finset.card_attach]
  have hR₂_card : R₂.card = N_act.card := by
    dsimp [R₂]
    rw [Finset.card_image_iff.mpr fun y₁ _ y₂ _ h ↦ hr_inj r₂ hr₂_Ioo h, Finset.card_attach]
  have hR₁R₂_disj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]; rintro z hz₁ hz₂
    obtain ⟨⟨y₁, hy₁⟩, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨⟨y₂, hy₂⟩, _, hr₂_eq⟩ := Finset.mem_image.mp hz₂
    by_cases heq : y₁ = y₂
    · subst heq; linarith [(hr₁_oo y₁ hy₁).2, (hr₂_oo y₁ hy₂).1, hr₂_eq]
    · have h1 := Set.Ioo_subset_Icc_self (hr₁_Ioo y₁ hy₁)
      have h2 : r₁ y₁ hy₁ ∈ Set.Icc (y₂ - δ y₂ hy₂) (y₂ + δ y₂ hy₂) := by
        rw [← hr₂_eq]; exact Set.Ioo_subset_Icc_self (hr₂_Ioo y₂ hy₂)
      exact Set.disjoint_left.mp (hIcc_disj ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq) h1 h2
  have hP_disj_r : ∀ (f_r : ∀ y (hy : y ∈ N_act), ℝ),
      (∀ y hy, f_r y hy ∈ Set.Ioo (y - δ y hy) (y + δ y hy)) →
      Disjoint P_ext (N_act.attach.image fun y ↦ f_r y.val y.property) := by
    intro f_r hf_r; rw [Finset.disjoint_left]; rintro x hxP hxR
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hxR
    have hne_y : f_r y hy ≠ y := fun heq ↦ by
      rw [heq] at hxP; exact Finset.disjoint_left.mp hPN_act_disj hxP hy
    have hsep := hZ_sep y hy (f_r y hy) (hP_ext_Z hxP) hne_y
    have habs : |f_r y hy - y| ≤ δ y hy :=
      abs_sub_le_iff.mpr ⟨by linarith [(hf_r y hy).2], by linarith [(hf_r y hy).1]⟩
    linarith [hδ_pos y hy]
  let Z_eps : Finset ℝ := P_ext ∪ (R₁ ∪ R₂)
  have hZ_eps_card : Z_eps.card = M := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_right.mpr ⟨hP_disj_r r₁ hr₁_Ioo, hP_disj_r r₂ hr₂_Ioo⟩),
      Finset.card_union_of_disjoint hR₁R₂_disj, hR₁_card, hR₂_card]; omega
  have hZ_eps_sub : ↑Z_eps ⊆ Set.Icc a b := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzP | hzR
    · exact (hZ_mem.mp (hP_ext_Z hzP)).1
    · rcases Finset.mem_union.mp hzR with hz1 | hz2
      · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hz1
        exact Set.Ioo_subset_Icc_self (hIcc_oo y hy (Set.Ioo_subset_Icc_self (hr₁_Ioo y hy)))
      · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hz2
        exact Set.Ioo_subset_Icc_self (hIcc_oo y hy (Set.Ioo_subset_Icc_self (hr₂_Ioo y hy)))
  have hZ_eps_zero : ∀ z ∈ Z_eps, q_eps z = 0 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzP | hzR
    · rw [hq_eps_eq z, (hZ_mem.mp (hP_ext_Z hzP)).2, hu_P_ext z hzP, mul_zero, sub_zero]
    · rcases Finset.mem_union.mp hzR with hz1 | hz2
      · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hz1; exact hr₁_zero y hy
      · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hz2; exact hr₂_zero y hy
  have hlt_eps := hφ.card_zeros_lt hab hc_eps_ne (Z := Z_eps) hZ_eps_sub hZ_eps_zero
  omega

end Real
