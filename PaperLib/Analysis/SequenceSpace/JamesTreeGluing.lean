module

public import PaperLib.Analysis.SequenceSpace.JamesTreeProjections

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Buffer-Level `ℓ₂` Gluing and Branch Cancellation on James's Dyadic Tree Space

This module proves the buffer-level `ℓ₂` gluing and branch-cancellation theorem
(`PaperLib.SequenceSpace.exists_jt_buffer_gluing`) on James's dyadic tree space
`PaperLib.SequenceSpace.TreeSpace Bool` (`JT`) under standard Lean axioms. Given unit vectors `x`
supported strictly below level `N ≥ 1` and `y` supported strictly between levels `N` and `m`,
together with a finite family `F` of infinite dyadic branches separating at level `N`, there exists
a level-`N` buffer vector `w` of norm at most `c` such that subtracting the level-`m`
branch-correction vector cancels every branch functional `γ ∈ F` on `w + c • y` while maintaining
the sharp `ℓ₂` norm bound `‖x + w + c • y - corr‖ ^ 2 ≤ 1 + 32 * c ^ 2`.

## Main results

- `PaperLib.SequenceSpace.exists_jt_buffer_gluing`: existence of a level-`N` buffer vector `w`
  satisfying support, norm, coefficient, correction-norm, `ℓ₂`-gluing, and branch-cancellation
  estimates.

## References

* M. Girardi, *Asymptotic uniform convexity of `JT^*`*, Studia Math. 147 (2001), no. 2, 119–130.
-/

public section

noncomputable section

namespace PaperLib.SequenceSpace

/-! ### Section 1: One-Dimensional Finite-Sequence Threshold Buffer -/

private lemma exists_buffer_threshold_pos {N : ℕ} (P : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    {jstar : Fin N} (hjstar : 2 * r ≤ P jstar)
    (hmax : ∀ k : Fin N, jstar.val < k.val → |P k| < 2 * r) :
    ∃ u : ℝ, |u| ≤ r ∧ ∀ (k : Fin N) (α : ℝ), |α| ≤ r →
      (P k + u + α) ^ 2 ≤ P k ^ 2 + 16 * r ^ 2 ∨
      ∃ j : Fin N, k.val < j.val ∧ (P k + u + α) ^ 2 ≤ (P k - P j) ^ 2 + P j ^ 2 := by
  refine ⟨-r, by rw [abs_neg, abs_of_pos hr], fun k α hα ↦ ?_⟩
  have hα_lo : -r ≤ α := (abs_le.mp hα).1
  have hα_hi : α ≤ r := (abs_le.mp hα).2
  by_cases hgt : jstar.val < k.val
  · left
    have hPk := abs_lt.mp (hmax k hgt)
    nlinarith [sq_nonneg (P k)]
  · by_cases hnn : 0 ≤ P k
    · left
      by_cases hbig : 2 * r ≤ P k
      · nlinarith
      · push Not at hbig
        nlinarith [sq_nonneg (P k)]
    · right
      push Not at hnn hgt
      have hlt : k.val < jstar.val := lt_of_le_of_ne hgt fun heq ↦ by
        have hkj : k = jstar := Fin.ext heq
        rw [hkj] at hnn
        linarith
      refine ⟨jstar, hlt, ?_⟩
      nlinarith

private lemma exists_buffer_threshold {N : ℕ} (hN : 1 ≤ N) (P : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ u : ℝ, |u| ≤ r ∧ ∀ (k : Fin N) (α : ℝ), |α| ≤ r →
      (P k + u + α) ^ 2 ≤ P k ^ 2 + 16 * r ^ 2 ∨
      ∃ j : Fin N, k.val < j.val ∧ (P k + u + α) ^ 2 ≤ (P k - P j) ^ 2 + P j ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · refine ⟨0, by simp, fun k α hα ↦ Or.inl ?_⟩
    have hα0 : α = 0 := abs_nonpos_iff.mp hα
    simp [hα0]
  · have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne_univ fun k ↦ |P k|
    by_cases hM : M < 2 * r
    · refine ⟨0, by simp [hr_pos.le], fun k α hα ↦ Or.inl ?_⟩
      have hPk_lt : |P k| < 2 * r :=
        lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ |P i|) (Finset.mem_univ k)) hM
      have hPk := abs_lt.mp hPk_lt
      have hα_b := abs_le.mp hα
      nlinarith [sq_nonneg (P k)]
    · push Not at hM
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne_univ fun k ↦ |P k|
      let S : Finset (Fin N) := Finset.univ.filter fun k ↦ 2 * r ≤ |P k|
      have hS_ne : S.Nonempty :=
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by linarith⟩⟩
      let jstar : Fin N := S.max' hS_ne
      have hjstar_mem : jstar ∈ S := Finset.max'_mem S hS_ne
      have hjstar_abs : 2 * r ≤ |P jstar| := (Finset.mem_filter.mp hjstar_mem).2
      have hmax : ∀ k : Fin N, jstar.val < k.val → |P k| < 2 * r := fun k hk ↦ by
        by_contra hle; push Not at hle
        have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩
        have hle' : k ≤ jstar := Finset.le_max' S k hk_mem
        exact not_lt_of_ge hle' hk
      rcases le_or_gt 0 (P jstar) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hjstar_abs
        exact exists_buffer_threshold_pos P hr_pos hjstar_abs hmax
      · rw [abs_of_neg hneg] at hjstar_abs
        have hmax_neg : ∀ k : Fin N, jstar.val < k.val → |-P k| < 2 * r := fun k hk ↦ by
          simpa [abs_neg] using hmax k hk
        obtain ⟨u', hu', hprop⟩ := exists_buffer_threshold_pos (fun i ↦ -P i) hr_pos
          (by linarith) hmax_neg
        refine ⟨-u', by simpa [abs_neg] using hu', fun k α hα ↦ ?_⟩
        rcases hprop k (-α) (by simpa [abs_neg] using hα) with h1 | ⟨j, hkj, h2⟩
        · left; nlinarith
        · right; exact ⟨j, hkj, by nlinarith⟩

/-! ### Section 2: Dyadic Branch Nodes, Branch Functionals, and Crossing Segments -/

private lemma take_jtBranchNode (γ : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (treeBranchNode γ b).take a = treeBranchNode γ a := by
  have hpre : treeBranchNode γ a <+: treeBranchNode γ b := (treeBranchNode_prefix_iff γ).mpr hab
  have h := (prefix_iff_take_eq.mp hpre).2
  simpa [length_treeBranchNode] using h

private lemma jtBranchNode_injOn_of_le {N m : ℕ} (hNm : N ≤ m) {F : Finset (ℕ → Bool)}
    (hF : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool))) :
    Set.InjOn (fun γ ↦ treeBranchNode γ m) (F : Set (ℕ → Bool)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  apply hF hγ₁ hγ₂
  have htake := congrArg (List.take N) heq
  simpa [take_jtBranchNode _ hNm] using htake

private lemma jtBranchFunctional_treeBasisVec_eq (γ : ℕ → Bool) (s : List Bool) :
    treeBranchFunctional γ (treeBasisVec s) = if s = treeBranchNode γ s.length then 1 else 0 := by
  rw [treeBranchFunctional_treeBasisVec, treeBranchNode_def]

private lemma jtBranchFunctional_eq_sum_range {z : (TreeSpace Bool)} {M : ℕ}
    (hz : ∀ u : List Bool, M ≤ u.length → z u = 0) (γ : ℕ → Bool) :
    treeBranchFunctional γ z = ∑ n ∈ Finset.range M, z (treeBranchNode γ n) := by
  have hconv : Filter.Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, z (List.ofFn fun i : Fin n ↦ γ i))
      Filter.atTop (nhds (∑ n ∈ Finset.range M, z (treeBranchNode γ n))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦ ?_
    have hsub : ∑ n ∈ Finset.range K, z (treeBranchNode γ n) =
        ∑ n ∈ Finset.range M, z (treeBranchNode γ n) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hK) fun n _ hn_not ↦ ?_
      rw [Finset.mem_range] at hn_not
      exact hz _ (by rw [length_treeBranchNode]; omega)
    simpa [treeBranchNode_def] using hsub
  exact tendsto_nhds_unique (tendsto_treeBranchFunctional γ z) hconv

private lemma jtBranchFunctional_eq_sum_Ico {y : (TreeSpace Bool)} {a b : ℕ}
    (hlo : ∀ u : List Bool, u.length < a → y u = 0)
    (hhi : ∀ u : List Bool, b ≤ u.length → y u = 0) (γ : ℕ → Bool) :
    treeBranchFunctional γ y = ∑ n ∈ Finset.Ico a b, y (treeBranchNode γ n) := by
  rw [jtBranchFunctional_eq_sum_range hhi γ]
  symm
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
    fun n hn hn_not ↦ ?_
  rw [Finset.mem_range] at hn
  rw [Finset.mem_Ico] at hn_not
  have hlt : n < a := by omega
  exact hlo _ (by rw [length_treeBranchNode]; exact hlt)

private lemma jtBranchFunctional_eq_subtreeProj {y : (TreeSpace Bool)} {N : ℕ}
    (hlo : ∀ u : List Bool, u.length < N + 1 → y u = 0) (γ : ℕ → Bool) :
    treeBranchFunctional γ y = treeBranchFunctional γ (jtSubtreeProj (treeBranchNode γ N) y) := by
  have heq : ∀ K : ℕ,
      (∑ n ∈ Finset.range K, y (List.ofFn fun i : Fin n ↦ γ i)) =
      ∑ n ∈ Finset.range K,
        jtSubtreeProj (treeBranchNode γ N) y (List.ofFn fun i : Fin n ↦ γ i) := by
    intro K
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [jtSubtreeProj_apply]
    have hbn : (List.ofFn fun i : Fin n ↦ γ i) = treeBranchNode γ n := by rw [treeBranchNode_def]
    rw [hbn]
    by_cases hn : n < N + 1
    · have hy0 : y (treeBranchNode γ n) = 0 := hlo _ (by rw [length_treeBranchNode]; exact hn)
      simp [hy0]
    · have hle : N ≤ n := by omega
      have hpre : treeBranchNode γ N <+: treeBranchNode γ n := (treeBranchNode_prefix_iff γ).mpr hle
      simp [hpre]
  have h1 := tendsto_treeBranchFunctional γ y
  have h2 := tendsto_treeBranchFunctional γ (jtSubtreeProj (treeBranchNode γ N) y)
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma abs_jtBranchFunctional_le_norm_subtreeProj {y : (TreeSpace Bool)} {N : ℕ}
    (hlo : ∀ u : List Bool, u.length < N + 1 → y u = 0) (γ : ℕ → Bool) :
    |treeBranchFunctional γ y| ≤ ‖jtSubtreeProj (treeBranchNode γ N) y‖ := by
  rw [jtBranchFunctional_eq_subtreeProj hlo γ, ← Real.norm_eq_abs]
  calc ‖treeBranchFunctional γ (jtSubtreeProj (treeBranchNode γ N) y)‖
      ≤ ‖treeBranchFunctional γ‖ * ‖jtSubtreeProj (treeBranchNode γ N) y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖jtSubtreeProj (treeBranchNode γ N) y‖ := by rw [norm_treeBranchFunctional, one_mul]

private lemma crossSegment_top_eq {S : Finset (List Bool)} {s t : List Bool} {N : ℕ}
    (hst : s <+: t) (hSmem : ∀ u, u ∈ S ↔ s <+: u ∧ u <+: t)
    (ht : N ≤ t.length) :
    S.filter (fun u ↦ u.length < N) =
      (Finset.Ico s.length N).image (fun i ↦ (t.take N).take i) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨huS, hulen⟩ ↦ ?_, fun ⟨i, ⟨hsi, hiN⟩, hui⟩ ↦ ?_⟩
  · obtain ⟨hsu, hut⟩ := (hSmem u).mp huS
    refine ⟨u.length, ⟨hsu.length_le, hulen⟩, ?_⟩
    rw [List.take_take, Nat.min_eq_left hulen.le, (prefix_iff_take_eq.mp hut).2]
  · subst hui
    have htake : (t.take N).take i = t.take i := by rw [List.take_take, Nat.min_eq_left hiN.le]
    rw [htake]
    have hlen : (t.take i).length = i := List.length_take_of_le (by omega)
    have hpre_t : t.take i <+: t := List.take_prefix i t
    have hpre_s : s <+: t.take i := prefix_of_prefix_of_length_le hst hpre_t (by omega)
    exact ⟨(hSmem _).mpr ⟨hpre_s, hpre_t⟩, by omega⟩

private lemma sum_crossSegment_top {S : Finset (List Bool)} {s t : List Bool} {N : ℕ}
    (hst : s <+: t) (hSmem : ∀ u, u ∈ S ↔ s <+: u ∧ u <+: t)
    (ht : N ≤ t.length) (x : (TreeSpace Bool)) :
    ∑ u ∈ S.filter (fun u ↦ u.length < N), x u =
      ∑ i ∈ Finset.Ico s.length N, x ((t.take N).take i) := by
  rw [crossSegment_top_eq hst hSmem ht, Finset.sum_image]
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
  have hlen_tN : (t.take N).length = N := List.length_take_of_le ht
  have hl := congrArg List.length heq
  rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at hl
  exact hl

private lemma crossSegment_split_pieces {S : Finset (List Bool)} {s t : List Bool} {N : ℕ}
    (hS : IsTreeSegment S) (hst : s <+: t) (hSmem : ∀ u, u ∈ S ↔ s <+: u ∧ u <+: t)
    (ht : N ≤ t.length) {j : Fin N} (hj : s.length < j.val) (x : (TreeSpace Bool)) :
    let S_top := S.filter (fun u ↦ u.length < N)
    let S₁ := S_top.filter (fun u ↦ u.length < j.val)
    let S₂ := S_top.filter (fun u ↦ j.val ≤ u.length)
    IsTreeSegment S₁ ∧ IsTreeSegment S₂ ∧ Disjoint S₁ S₂ ∧ S₁ ⊆ S ∧ S₂ ⊆ S ∧
      (∑ u ∈ S₂, x u = ∑ i ∈ Finset.Ico j.val N, x ((t.take N).take i)) ∧
      (∑ u ∈ S₁, x u = (∑ i ∈ Finset.Ico s.length N, x ((t.take N).take i)) -
        ∑ i ∈ Finset.Ico j.val N, x ((t.take N).take i)) := by
  intro S_top S₁ S₂
  have hStop_ne : S_top.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨(hSmem s).mpr ⟨List.prefix_refl s, hst⟩, lt_trans hj j.isLt⟩⟩
  have hStop_seg : IsTreeSegment S_top :=
    isDyadicSegment_filter_orderConvex hS (isOrderConvex_length_lt N) hStop_ne
  have hS₁_ne : S₁.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(hSmem s).mpr ⟨List.prefix_refl s, hst⟩, lt_trans hj j.isLt⟩, hj⟩⟩
  have hS₂_ne : S₂.Nonempty := by
    refine ⟨t.take j.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · have hlen : (t.take j.val).length = j.val := List.length_take_of_le (by omega)
      exact (hSmem _).mpr ⟨prefix_of_prefix_of_length_le hst (List.take_prefix j.val t) (by omega),
        List.take_prefix j.val t⟩
    · rw [List.length_take_of_le (by omega)]; exact j.isLt
    · rw [List.length_take_of_le (by omega)]
  have hS₁_seg : IsTreeSegment S₁ :=
    isDyadicSegment_filter_orderConvex hStop_seg (isOrderConvex_length_lt j.val) hS₁_ne
  have hS₂_seg : IsTreeSegment S₂ :=
    isDyadicSegment_filter_orderConvex hStop_seg (isOrderConvex_length_ge j.val) hS₂_ne
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
    not_le_of_gt (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  have hS₁_sub : S₁ ⊆ S := (Finset.filter_subset _ S_top).trans (Finset.filter_subset _ S)
  have hS₂_sub : S₂ ⊆ S := (Finset.filter_subset _ S_top).trans (Finset.filter_subset _ S)
  have hS₂_eq : S₂ = (Finset.Ico j.val N).image (fun i ↦ (t.take N).take i) := by
    ext u
    simp only [S₂, S_top, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    refine ⟨fun ⟨⟨huS, huN⟩, huj⟩ ↦ ?_, fun ⟨i, ⟨hji, hiN⟩, hui⟩ ↦ ?_⟩
    · obtain ⟨_, hut⟩ := (hSmem u).mp huS
      refine ⟨u.length, ⟨huj, huN⟩, ?_⟩
      rw [List.take_take, Nat.min_eq_left huN.le, (prefix_iff_take_eq.mp hut).2]
    · subst hui
      have htake : (t.take N).take i = t.take i := by rw [List.take_take, Nat.min_eq_left hiN.le]
      rw [htake]
      have hlen : (t.take i).length = i := List.length_take_of_le (by omega)
      have hpre_t : t.take i <+: t := List.take_prefix i t
      have hpre_s : s <+: t.take i := prefix_of_prefix_of_length_le hst hpre_t (by omega)
      exact ⟨⟨(hSmem _).mpr ⟨hpre_s, hpre_t⟩, by omega⟩, by omega⟩
  have hsum₂ : ∑ u ∈ S₂, x u = ∑ i ∈ Finset.Ico j.val N, x ((t.take N).take i) := by
    rw [hS₂_eq, Finset.sum_image]
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂
    have hlen_tN : (t.take N).length = N := List.length_take_of_le ht
    have hl := congrArg List.length heq
    rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)] at hl
    exact hl
  have hunion : S₁ ∪ S₂ = S_top := by
    ext u
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge u.length j.val with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  have hsum_top : ∑ u ∈ S_top, x u = ∑ i ∈ Finset.Ico s.length N, x ((t.take N).take i) :=
    sum_crossSegment_top hst hSmem ht x
  have hsum_add : (∑ u ∈ S₁, x u) + ∑ u ∈ S₂, x u = ∑ u ∈ S_top, x u := by
    rw [← Finset.sum_union hdisj, hunion]
  refine ⟨hS₁_seg, hS₂_seg, hdisj, hS₁_sub, hS₂_sub, hsum₂, by linarith⟩

/-! ### Section 3: Main Buffer-Level `ℓ₂` Gluing Theorem -/

private lemma jtSubtreeProj_sum_basis_level {N : ℕ} (wVal : List Bool → ℝ) {v : List Bool}
    (hv : v ∈ jtLevel N) :
    jtSubtreeProj v (∑ v' ∈ jtLevel N, wVal v' • treeBasisVec v') = wVal v • treeBasisVec v := by
  apply treeSpace_ext; intro u
  rw [jtSubtreeProj_apply, treeSpace_sum_apply, treeSpace_smul_apply, treeBasisVec_apply]
  by_cases hp : v <+: u
  · simp only [hp, ↓reduceIte]
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u]
      · simp
      · intro v' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hv hnot
    · simp only [huv, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun v' hv' ↦ ?_
      have hne : u ≠ v' := fun heq ↦ by
        subst heq
        have hlen := mem_jtLevel.mp hv
        have hlen' := mem_jtLevel.mp hv'
        have heq_vv' : v = u := (list_prefix_antisymm
          (prefix_of_prefix_of_length_le hp (List.prefix_refl u) (by omega))
          (prefix_of_prefix_of_length_le (List.prefix_refl u) hp (by omega))).symm
        exact huv heq_vv'.symm
      simp [hne]
  · simp only [hp, ↓reduceIte]
    have huv : u ≠ v := fun heq ↦ hp (heq ▸ List.prefix_refl v)
    simp [huv]

private lemma jtSubtreeProj_jtBasisVec (v s : List Bool) :
    jtSubtreeProj v (treeBasisVec s) = if v <+: s then treeBasisVec s else 0 := by
  apply treeSpace_ext; intro u
  rw [jtSubtreeProj_apply]
  by_cases hvs : v <+: s <;> by_cases hus : u = s <;> simp [hvs, hus]

private lemma jtSubtreeProj_corr_norm_le {N m : ℕ} (hNm : N + 1 ≤ m)
    {F : Finset (ℕ → Bool)}
    (hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)))
    (a : (ℕ → Bool) → ℝ) {B : List Bool → ℝ} (hB_nonneg : ∀ v, 0 ≤ B v)
    (ha_le : ∀ γ ∈ F, |a γ| ≤ B (treeBranchNode γ N)) {v : List Bool} (hv : v ∈ jtLevel N) :
    ‖jtSubtreeProj v (∑ γ ∈ F, a γ • treeBasisVec (treeBranchNode γ m))‖ ≤ B v := by
  have hv_len : v.length = N := mem_jtLevel.mp hv
  have hpre_iff : ∀ γ : ℕ → Bool, v <+: treeBranchNode γ m ↔ v = treeBranchNode γ N := fun γ ↦ by
    refine ⟨fun hpre ↦ ?_,
      fun heq ↦ by rw [heq]; exact (treeBranchNode_prefix_iff γ).mpr (by omega)⟩
    have htake := (prefix_iff_take_eq.mp hpre).2
    rw [hv_len, take_jtBranchNode γ (by omega)] at htake
    exact htake.symm
  rw [map_sum]
  by_cases hex : ∃ γ ∈ F, treeBranchNode γ N = v
  · obtain ⟨γ₀, hγ₀F, hγ₀v⟩ := hex
    have hsum_eq : (∑ γ ∈ F, jtSubtreeProj v (a γ • treeBasisVec (treeBranchNode γ m))) =
        a γ₀ • treeBasisVec (treeBranchNode γ₀ m) := by
      rw [Finset.sum_eq_single γ₀]
      · rw [map_smul, jtSubtreeProj_jtBasisVec]
        have hpre : v <+: treeBranchNode γ₀ m := (hpre_iff γ₀).mpr hγ₀v.symm
        simp [hpre]
      · intro γ hγF hne
        rw [map_smul, jtSubtreeProj_jtBasisVec]
        have hnot : ¬ v <+: treeBranchNode γ m := fun hpre ↦
          hne (hF_inj hγF hγ₀F (((hpre_iff γ).mp hpre).symm.trans hγ₀v.symm))
        simp [hnot]
      · intro hnot; exact absurd hγ₀F hnot
    rw [hsum_eq, norm_smul, norm_treeBasisVec, mul_one, Real.norm_eq_abs, ← hγ₀v]
    exact ha_le γ₀ hγ₀F
  · push Not at hex
    have hsum_eq : (∑ γ ∈ F, jtSubtreeProj v (a γ • treeBasisVec (treeBranchNode γ m))) = 0 := by
      refine Finset.sum_eq_zero fun γ hγF ↦ ?_
      rw [map_smul, jtSubtreeProj_jtBasisVec]
      have hnot : ¬ v <+: treeBranchNode γ m := fun hpre ↦
        hex γ hγF ((hpre_iff γ).mp hpre).symm
      simp [hnot]
    rw [hsum_eq, norm_zero]
    exact hB_nonneg v

private lemma sum_sq_bot_le {N m : ℕ} (hNm : N + 1 ≤ m)
    {F : Finset (ℕ → Bool)}
    (hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)))
    {x y : (TreeSpace Bool)} (hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0)
    (hy_norm : ‖y‖ = 1) {c : ℝ} (hc : 0 < c)
    (wVal : List Bool → ℝ) (hwVal : ∀ v ∈ jtLevel N, |wVal v| ≤ c * ‖jtSubtreeProj v y‖)
    (a : (ℕ → Bool) → ℝ)
    (ha_le : ∀ γ ∈ F, |a γ| ≤ 2 * c * ‖jtSubtreeProj (treeBranchNode γ N) y‖)
    {G : Finset (Finset (List Bool))} (hseg : ∀ S ∈ G, IsTreeSegment S)
    (hdisj : (G : Set (Finset (List Bool))).PairwiseDisjoint id) :
    let w : (TreeSpace Bool) := ∑ v ∈ jtLevel N, wVal v • treeBasisVec v
    let corr : (TreeSpace Bool) := ∑ γ ∈ F, a γ • treeBasisVec (treeBranchNode γ m)
    let z' : (TreeSpace Bool) := x + w + c • y - corr
    let G_bot := G.filter fun S ↦ ∀ u ∈ S, N ≤ u.length
    ∑ S ∈ G_bot, (∑ u ∈ S, z' u) ^ 2 ≤ 16 * c ^ 2 := by
  intro w corr z' G_bot
  have hbot_eq : ∑ S ∈ G_bot, (∑ u ∈ S, z' u) ^ 2 =
      ∑ S ∈ G_bot, (∑ u ∈ S, jtProjGe N z' u) ^ 2 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp [(Finset.mem_filter.mp hS).2 u hu]
  have hle_projGe : ∑ S ∈ G_bot, (∑ u ∈ S, jtProjGe N z' u) ^ 2 ≤ ‖jtProjGe N z'‖ ^ 2 := by
    have hle := treeSegmentSqSum_le_norm (jtProjGe N z') G_bot
      (fun S hS ↦ hseg S (Finset.mem_filter.mp hS).1)
      (hdisj.subset (Finset.filter_subset _ G))
    rw [treeSegmentSqSum_apply] at hle
    have hnn : 0 ≤ ∑ S ∈ G_bot, (∑ u ∈ S, jtProjGe N z' u) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (∑ S ∈ G_bot, (∑ u ∈ S, jtProjGe N z' u) ^ 2),
      norm_nonneg (jtProjGe N z')]
  have hprojGe_norm_sq : ‖jtProjGe N z'‖ ^ 2 = ∑ v ∈ jtLevel N, ‖jtSubtreeProj v z'‖ ^ 2 := by
    rw [jtProjGe_eq_sum_subtreeProj N z']
    exact norm_sum_of_support_subtree (pairwiseIncomparable_jtLevel N)
      (fun v ↦ jtSubtreeProj v z') fun v _ u hnot ↦ by simp [hnot]
  have hsub_bound : ∀ v ∈ jtLevel N, ‖jtSubtreeProj v z'‖ ≤ 4 * c * ‖jtSubtreeProj v y‖ := by
    intro v hv
    have hx0 : jtSubtreeProj v x = 0 := by
      apply treeSpace_ext; intro u
      rw [jtSubtreeProj_apply, treeSpace_zero_apply]
      by_cases hp : v <+: u
      · simp only [hp, ↓reduceIte]
        exact hx_supp u (by rw [← mem_jtLevel.mp hv]; exact hp.length_le)
      · simp [hp]
    have hw_sub : jtSubtreeProj v w = wVal v • treeBasisVec v :=
      jtSubtreeProj_sum_basis_level wVal hv
    have hw_norm : ‖jtSubtreeProj v w‖ ≤ c * ‖jtSubtreeProj v y‖ := by
      rw [hw_sub, norm_smul, norm_treeBasisVec, mul_one, Real.norm_eq_abs]
      exact hwVal v hv
    have hcy_norm : ‖jtSubtreeProj v (c • y)‖ = c * ‖jtSubtreeProj v y‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le]
    have hcorr_norm : ‖jtSubtreeProj v corr‖ ≤ 2 * c * ‖jtSubtreeProj v y‖ :=
      jtSubtreeProj_corr_norm_le hNm hF_inj a (B := fun v' ↦ 2 * c * ‖jtSubtreeProj v' y‖)
        (fun v' ↦ mul_nonneg (mul_nonneg zero_le_two hc.le) (norm_nonneg (jtSubtreeProj v' y)))
        ha_le hv
    have hdecomp : jtSubtreeProj v z' =
        jtSubtreeProj v w + jtSubtreeProj v (c • y) - jtSubtreeProj v corr := by
      simp only [z', map_sub, map_add, hx0, zero_add]
    rw [hdecomp]
    calc ‖jtSubtreeProj v w + jtSubtreeProj v (c • y) - jtSubtreeProj v corr‖
        ≤ ‖jtSubtreeProj v w + jtSubtreeProj v (c • y)‖ + ‖jtSubtreeProj v corr‖ :=
          norm_sub_le _ _
      _ ≤ (‖jtSubtreeProj v w‖ + ‖jtSubtreeProj v (c • y)‖) + ‖jtSubtreeProj v corr‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 4 * c * ‖jtSubtreeProj v y‖ := by linarith
  have hsum_sq_y : ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 ≤ 1 := by
    simpa [hy_norm] using sum_sq_norm_jtSubtreeProj_le (pairwiseIncomparable_jtLevel N) y
  calc ∑ S ∈ G_bot, (∑ u ∈ S, z' u) ^ 2
      = ∑ S ∈ G_bot, (∑ u ∈ S, jtProjGe N z' u) ^ 2 := hbot_eq
    _ ≤ ‖jtProjGe N z'‖ ^ 2 := hle_projGe
    _ = ∑ v ∈ jtLevel N, ‖jtSubtreeProj v z'‖ ^ 2 := hprojGe_norm_sq
    _ ≤ ∑ v ∈ jtLevel N, (4 * c * ‖jtSubtreeProj v y‖) ^ 2 :=
        Finset.sum_le_sum fun v hv ↦ by
          have h1 := hsub_bound v hv
          have h2 : 0 ≤ ‖jtSubtreeProj v z'‖ := norm_nonneg _
          nlinarith
    _ = 16 * c ^ 2 * ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 16 * c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_sq_y (by positivity)
    _ = 16 * c ^ 2 := mul_one _

private lemma crossSegment_branch_hit_sum {N m : ℕ} (hNm : N + 1 ≤ m)
    {F : Finset (ℕ → Bool)}
    (hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)))
    {x y : (TreeSpace Bool)} (hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0)
    (hy_lo : ∀ u : List Bool, u.length < N + 1 → y u = 0)
    (hy_hi : ∀ u : List Bool, m ≤ u.length → y u = 0) (c : ℝ)
    (wVal : List Bool → ℝ)
    {S : Finset (List Bool)} {s t : List Bool}
    (hst : s <+: t) (hSmem : ∀ u, u ∈ S ↔ s <+: u ∧ u <+: t)
    (hs : s.length < N)
    {γ : ℕ → Bool} (hγF : γ ∈ F) (hγS : treeBranchNode γ m ∈ S) :
    let w : (TreeSpace Bool) := ∑ v ∈ jtLevel N, wVal v • treeBasisVec v
    let a : (ℕ → Bool) → ℝ := fun γ' ↦ w (treeBranchNode γ' N) + c * treeBranchFunctional γ' y
    let corr : (TreeSpace Bool) := ∑ γ' ∈ F, a γ' • treeBasisVec (treeBranchNode γ' m)
    let z' : (TreeSpace Bool) := x + w + c • y - corr
    ∑ u ∈ S, z' u = ∑ u ∈ S.filter (fun u ↦ u.length < N), x u := by
  intro w a corr z'
  have hγt : treeBranchNode γ m <+: t := ((hSmem _).mp hγS).2
  have hv_eq : t.take N = treeBranchNode γ N := by
    have hpre : treeBranchNode γ N <+: t := ((treeBranchNode_prefix_iff γ).mpr (by omega)).trans hγt
    simpa [length_treeBranchNode] using (prefix_iff_take_eq.mp hpre).2
  have hS_split : ∑ u ∈ S, z' u =
      (∑ u ∈ S.filter (fun u ↦ u.length < N), z' u) +
      ∑ u ∈ S.filter (fun u ↦ N ≤ u.length), z' u := by
    have hdisj : Disjoint (S.filter fun u ↦ u.length < N) (S.filter fun u ↦ N ≤ u.length) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦
        not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S.filter (fun u ↦ u.length < N) ∪ S.filter (fun u ↦ N ≤ u.length) = S := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hu ↦ (lt_or_ge u.length N).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hw_zero_ne : ∀ u : List Bool, u.length ≠ N → w u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : u ≠ v := fun h ↦ hu (h ▸ mem_jtLevel.mp hv)
    simp [hne]
  have hcorr_zero_lt : ∀ u : List Bool, u.length < N → corr u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun γ' _ ↦ ?_
    have hne : u ≠ treeBranchNode γ' m := fun h ↦ by
      have hl := congrArg List.length h; rw [length_treeBranchNode] at hl; omega
    simp [hne]
  have htop : ∑ u ∈ S.filter (fun u ↦ u.length < N), z' u =
      ∑ u ∈ S.filter (fun u ↦ u.length < N), x u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt : u.length < N := (Finset.mem_filter.mp hu).2
    simp only [z', treeSpace_sub_apply, treeSpace_add_apply, treeSpace_smul_apply,
      hw_zero_ne u (by omega), hy_lo u (by omega), hcorr_zero_lt u hlt, mul_zero, add_zero,
      sub_zero]
  let S_ge := S.filter fun u ↦ N ≤ u.length
  have hge_x : ∑ u ∈ S_ge, x u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hx_supp u (Finset.mem_filter.mp hu).2
  have hv_mem_ge : treeBranchNode γ N ∈ S_ge := by
    refine Finset.mem_filter.mpr ⟨(hSmem _).mpr ⟨?_, ?_⟩, by rw [length_treeBranchNode]⟩
    · have hpre : treeBranchNode γ N <+: t :=
      ((treeBranchNode_prefix_iff γ).mpr (by omega)).trans hγt
      exact prefix_of_prefix_of_length_le hst hpre (by rw [length_treeBranchNode]; omega)
    · exact ((treeBranchNode_prefix_iff γ).mpr (by omega)).trans hγt
  have hge_w : ∑ u ∈ S_ge, w u = w (treeBranchNode γ N) := by
    rw [Finset.sum_eq_single (treeBranchNode γ N)]
    · intro u hu hne
      by_cases hlen : u.length = N
      · exfalso; apply hne
        have hut : u <+: t := ((hSmem u).mp (Finset.mem_filter.mp hu).1).2
        have htake := (prefix_iff_take_eq.mp hut).2
        rw [hlen, hv_eq] at htake
        exact htake.symm
      · exact hw_zero_ne u hlen
    · intro hnot; exact absurd hv_mem_ge hnot
  have hge_y : ∑ u ∈ S_ge, y u = treeBranchFunctional γ y := by
    rw [jtBranchFunctional_eq_sum_Ico hy_lo hy_hi γ]
    let S_mid := S_ge.filter fun u ↦ N + 1 ≤ u.length ∧ u.length < m
    have hsum_mid : ∑ u ∈ S_ge, y u = ∑ u ∈ S_mid, y u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S_ge) fun u hu hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hcond : ¬ (N + 1 ≤ u.length ∧ u.length < m) := fun h ↦ hnot ⟨hu, h⟩
      rcases lt_or_ge u.length (N + 1) with hlt | hge
      · exact hy_lo u hlt
      · exact hy_hi u (by omega)
    have hmid_eq : S_mid = (Finset.Ico (N + 1) m).image (treeBranchNode γ) := by
      ext u
      simp only [S_mid, S_ge, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
      refine ⟨fun ⟨⟨huS, _⟩, hlo_u, hhi_u⟩ ↦ ?_, fun ⟨i, ⟨hlo_i, hhi_i⟩, hui⟩ ↦ ?_⟩
      · have hut : u <+: t := ((hSmem u).mp huS).2
        have hu_pre : u <+: treeBranchNode γ m :=
          prefix_of_prefix_of_length_le hut hγt (by rw [length_treeBranchNode]; omega)
        exact ⟨u.length, ⟨hlo_u, hhi_u⟩, (eq_treeBranchNode_of_prefix γ hu_pre).1.symm⟩
      · subst hui
        have hpre_m : treeBranchNode γ i <+: treeBranchNode γ m :=
          (treeBranchNode_prefix_iff γ).mpr hhi_i.le
        have hpre_t : treeBranchNode γ i <+: t := hpre_m.trans hγt
        have hpre_s : s <+: treeBranchNode γ i :=
          prefix_of_prefix_of_length_le hst hpre_t (by rw [length_treeBranchNode]; omega)
        refine ⟨⟨(hSmem _).mpr ⟨hpre_s, hpre_t⟩, ?_⟩, ?_, ?_⟩ <;>
          rw [length_treeBranchNode] <;> omega
    rw [hsum_mid, hmid_eq, Finset.sum_image (fun _ _ _ _ h ↦ treeBranchNode_injective γ h)]
  have hge_corr : ∑ u ∈ S_ge, corr u = a γ := by
    have hswap : ∑ u ∈ S_ge, corr u =
        ∑ γ' ∈ F, a γ' * ∑ u ∈ S_ge, treeBasisVec (treeBranchNode γ' m) u := by
      simp_rw [corr, treeSpace_sum_apply, treeSpace_smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ' _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, Finset.sum_eq_single γ]
    · have hmem_ge : treeBranchNode γ m ∈ S_ge :=
        Finset.mem_filter.mpr ⟨hγS, by rw [length_treeBranchNode]; omega⟩
      have h1 : ∑ u ∈ S_ge, treeBasisVec (treeBranchNode γ m) u = 1 := by
        rw [Finset.sum_eq_single (treeBranchNode γ m)]
        · simp
        · intro u _ hne; simp [hne]
        · intro hnot; exact absurd hmem_ge hnot
      rw [h1, mul_one]
    · intro γ' hγ'F hne
      have hnot_mem : treeBranchNode γ' m ∉ S_ge := fun hmem ↦ by
        have hγ't : treeBranchNode γ' m <+: t := ((hSmem _).mp (Finset.mem_filter.mp hmem).1).2
        have hpreN : treeBranchNode γ' N <+: t :=
          ((treeBranchNode_prefix_iff γ').mpr (by omega)).trans hγ't
        have htake := (prefix_iff_take_eq.mp hpreN).2
        rw [length_treeBranchNode, hv_eq] at htake
        exact hne (hF_inj hγ'F hγF htake.symm)
      have h0 : ∑ u ∈ S_ge, treeBasisVec (treeBranchNode γ' m) u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hne_u : u ≠ treeBranchNode γ' m := fun heq ↦ hnot_mem (heq ▸ hu)
          simp [hne_u]
      rw [h0, mul_zero]
    · intro hnot; exact absurd hγF hnot
  have hge_zero : ∑ u ∈ S_ge, z' u = 0 := by
    have hexpand : ∑ u ∈ S_ge, z' u =
        (∑ u ∈ S_ge, x u) + (∑ u ∈ S_ge, w u) + c * (∑ u ∈ S_ge, y u) - ∑ u ∈ S_ge, corr u := by
      simp only [z', treeSpace_sub_apply, treeSpace_add_apply, treeSpace_smul_apply,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, hge_x, hge_w, hge_y, hge_corr]
    simp [a]
  rw [hS_split, htop, hge_zero, add_zero]

private lemma crossSegment_no_hit_sum {N m : ℕ}
    {F : Finset (ℕ → Bool)}
    {x y : (TreeSpace Bool)} (hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0)
    (hy_lo : ∀ u : List Bool, u.length < N + 1 → y u = 0) {c : ℝ} (hc : 0 < c)
    (wVal : List Bool → ℝ) (a : (ℕ → Bool) → ℝ)
    {S : Finset (List Bool)} {s t : List Bool}
    (hS : IsTreeSegment S) (hst : s <+: t) (hSmem : ∀ u, u ∈ S ↔ s <+: u ∧ u <+: t)
    (hs : s.length < N) (ht : N ≤ t.length)
    (hnohit : ∀ γ ∈ F, treeBranchNode γ m ∉ S) :
    let w : (TreeSpace Bool) := ∑ v ∈ jtLevel N, wVal v • treeBasisVec v
    let corr : (TreeSpace Bool) := ∑ γ ∈ F, a γ • treeBasisVec (treeBranchNode γ m)
    let z' : (TreeSpace Bool) := x + w + c • y - corr
    ∃ α : ℝ, |α| ≤ c * ‖jtSubtreeProj (t.take N) y‖ ∧
      ∑ u ∈ S, z' u =
        (∑ i ∈ Finset.Ico s.length N, x ((t.take N).take i)) + wVal (t.take N) + α := by
  intro w corr z'
  have hS_split : ∑ u ∈ S, z' u =
      (∑ u ∈ S.filter (fun u ↦ u.length < N), z' u) +
      ∑ u ∈ S.filter (fun u ↦ N ≤ u.length), z' u := by
    have hdisj : Disjoint (S.filter fun u ↦ u.length < N) (S.filter fun u ↦ N ≤ u.length) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦
        not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S.filter (fun u ↦ u.length < N) ∪ S.filter (fun u ↦ N ≤ u.length) = S := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hu ↦ (lt_or_ge u.length N).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hw_zero_ne : ∀ u : List Bool, u.length ≠ N → w u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : u ≠ v := fun h ↦ hu (h ▸ mem_jtLevel.mp hv)
    simp [hne]
  have hw_at_level : ∀ v ∈ jtLevel N, w v = wVal v := fun v hv ↦ by
    rw [treeSpace_sum_apply, Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hv hnot
  have hcorr_zero_S : ∀ u ∈ S, corr u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun γ hγF ↦ ?_
    have hne : u ≠ treeBranchNode γ m := fun heq ↦ hnohit γ hγF (heq ▸ hu)
    simp [hne]
  have htop : ∑ u ∈ S.filter (fun u ↦ u.length < N), z' u =
      ∑ i ∈ Finset.Ico s.length N, x ((t.take N).take i) := by
    have h1 : ∑ u ∈ S.filter (fun u ↦ u.length < N), z' u =
        ∑ u ∈ S.filter (fun u ↦ u.length < N), x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hlt : u.length < N := (Finset.mem_filter.mp hu).2
      simp only [z', treeSpace_sub_apply, treeSpace_add_apply, treeSpace_smul_apply,
        hw_zero_ne u (by omega), hy_lo u (by omega), hcorr_zero_S u huS, mul_zero, add_zero,
        sub_zero]
    rw [h1, sum_crossSegment_top hst hSmem ht x]
  let S_ge := S.filter fun u ↦ N ≤ u.length
  let v := t.take N
  have hv_len : v.length = N := List.length_take_of_le ht
  have hv_mem_ge : v ∈ S_ge := by
    refine Finset.mem_filter.mpr ⟨(hSmem v).mpr ⟨?_, List.take_prefix N t⟩, by omega⟩
    exact prefix_of_prefix_of_length_le hst (List.take_prefix N t) (by omega)
  have hge_x : ∑ u ∈ S_ge, x u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hx_supp u (Finset.mem_filter.mp hu).2
  have hge_w : ∑ u ∈ S_ge, w u = wVal v := by
    rw [Finset.sum_eq_single v]
    · exact hw_at_level v (mem_jtLevel.mpr hv_len)
    · intro u hu hne
      by_cases hlen : u.length = N
      · exfalso; apply hne
        have hut : u <+: t := ((hSmem u).mp (Finset.mem_filter.mp hu).1).2
        have htake := (prefix_iff_take_eq.mp hut).2
        rw [hlen] at htake
        exact htake.symm
      · exact hw_zero_ne u hlen
    · intro hnot; exact absurd hv_mem_ge hnot
  have hge_corr : ∑ u ∈ S_ge, corr u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hcorr_zero_S u (Finset.mem_filter.mp hu).1
  let S_bot := S.filter fun u ↦ N + 1 ≤ u.length
  have hge_y : ∑ u ∈ S_ge, y u = ∑ u ∈ S_bot, y u := by
    symm
    refine Finset.sum_subset (fun u hu ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, by have := (Finset.mem_filter.mp hu).2; omega⟩)
      fun u hu hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hlt : u.length < N + 1 := by
      by_contra hge; push Not at hge
      exact hnot ⟨(Finset.mem_filter.mp hu).1, hge⟩
    exact hy_lo u hlt
  refine ⟨c * ∑ u ∈ S_bot, y u, ?_, ?_⟩
  · by_cases hne : S_bot.Nonempty
    · have hSbot_seg : IsTreeSegment S_bot :=
        isDyadicSegment_filter_orderConvex hS (isOrderConvex_length_ge (N + 1)) hne
      have hsub_eq : ∑ u ∈ S_bot, y u = ∑ u ∈ S_bot, jtSubtreeProj v y u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hut : u <+: t := ((hSmem u).mp (Finset.mem_filter.mp hu).1).2
        have hlen_u : N + 1 ≤ u.length := (Finset.mem_filter.mp hu).2
        have hvu : v <+: u :=
          prefix_of_prefix_of_length_le (List.take_prefix N t) hut (by omega)
        simp [hvu]
      rw [hsub_eq, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left
        (abs_segmentSum_le_norm_treeSpace (jtSubtreeProj v y) hSbot_seg) hc.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty, mul_zero, abs_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
  · have hge_eq : ∑ u ∈ S_ge, z' u = wVal v + c * ∑ u ∈ S_bot, y u := by
      have hexpand : ∑ u ∈ S_ge, z' u =
          (∑ u ∈ S_ge, x u) + (∑ u ∈ S_ge, w u) + c * (∑ u ∈ S_ge, y u) - ∑ u ∈ S_ge, corr u := by
        simp only [z', treeSpace_sub_apply, treeSpace_add_apply,
          treeSpace_smul_apply,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexpand, hge_x, hge_w, hge_y, hge_corr]; ring
    rw [hS_split, htop, hge_eq]; ring

private lemma sum_sq_top_cross_le {N m : ℕ} (hNm : N + 1 ≤ m)
    {F : Finset (ℕ → Bool)}
    (hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)))
    {x y : (TreeSpace Bool)} (hx_norm : ‖x‖ = 1)
    (hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0)
    (hy_norm : ‖y‖ = 1)
    (hy_lo : ∀ u : List Bool, u.length < N + 1 → y u = 0)
    (hy_hi : ∀ u : List Bool, m ≤ u.length → y u = 0)
    {c : ℝ} (hc : 0 < c)
    (wVal : List Bool → ℝ)
    (hwProp : ∀ v ∈ jtLevel N, ∀ (k : Fin N) (α : ℝ), |α| ≤ c * ‖jtSubtreeProj v y‖ →
      ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) + wVal v + α) ^ 2 ≤
        (∑ i ∈ Finset.Ico k.val N, x (v.take i)) ^ 2 + 16 * (c * ‖jtSubtreeProj v y‖) ^ 2 ∨
      ∃ j : Fin N, k.val < j.val ∧
        ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) + wVal v + α) ^ 2 ≤
          ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) - ∑ i ∈ Finset.Ico j.val N, x (v.take i)) ^ 2 +
          (∑ i ∈ Finset.Ico j.val N, x (v.take i)) ^ 2)
    {G : Finset (Finset (List Bool))} (hseg : ∀ S ∈ G, IsTreeSegment S)
    (hdisj : (G : Set (Finset (List Bool))).PairwiseDisjoint id) :
    let w : (TreeSpace Bool) := ∑ v ∈ jtLevel N, wVal v • treeBasisVec v
    let a : (ℕ → Bool) → ℝ := fun γ ↦ w (treeBranchNode γ N) + c * treeBranchFunctional γ y
    let corr : (TreeSpace Bool) := ∑ γ ∈ F, a γ • treeBasisVec (treeBranchNode γ m)
    let z' : (TreeSpace Bool) := x + w + c • y - corr
    let G_top := G.filter fun S ↦ ∀ u ∈ S, u.length < N
    let G_cross := G.filter fun S ↦ (∃ u ∈ S, u.length < N) ∧ (∃ u ∈ S, N ≤ u.length)
    (∑ S ∈ G_top, (∑ u ∈ S, z' u) ^ 2) + ∑ S ∈ G_cross, (∑ u ∈ S, z' u) ^ 2 ≤ 1 + 16 * c ^ 2 := by
  classical
  intro w a corr z' G_top G_cross
  have hw_zero_ne : ∀ u : List Bool, u.length ≠ N → w u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : u ≠ v := fun h ↦ hu (h ▸ mem_jtLevel.mp hv)
    simp [hne]
  have hcorr_zero_lt : ∀ u : List Bool, u.length < N → corr u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun γ' _ ↦ ?_
    have hne : u ≠ treeBranchNode γ' m := fun h ↦ by
      have hl := congrArg List.length h; rw [length_treeBranchNode] at hl; omega
    simp [hne]
  have htop_eq : ∀ S ∈ G_top, ∑ u ∈ S, z' u = ∑ u ∈ S, x u := fun S hS ↦ by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt : u.length < N := (Finset.mem_filter.mp hS).2 u hu
    simp only [z', treeSpace_sub_apply, treeSpace_add_apply, treeSpace_smul_apply,
      hw_zero_ne u (by omega), hy_lo u (by omega), hcorr_zero_lt u hlt, mul_zero, add_zero,
      sub_zero]
  have hcross_data : ∀ S ∈ G_cross,
      ∃ (v : List Bool) (P : Finset (Finset (List Bool))),
        v ∈ jtLevel N ∧ v ∈ S ∧
        (∀ T ∈ P, IsTreeSegment T ∧ T ⊆ S) ∧
        (P : Set (Finset (List Bool))).PairwiseDisjoint id ∧
        (∑ u ∈ S, z' u) ^ 2 ≤
          (∑ T ∈ P, (∑ u ∈ T, x u) ^ 2) + 16 * (c * ‖jtSubtreeProj v y‖) ^ 2 := by
    intro S hS
    have hS_G : S ∈ G := (Finset.mem_filter.mp hS).1
    obtain ⟨⟨u₁, hu₁S, hu₁_lt⟩, ⟨u₂, hu₂S, hu₂_ge⟩⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨_, s, t, hst, hSmem⟩ := isTreeSegment_iff.mp (hseg S hS_G)
    have hs_lt : s.length < N := lt_of_le_of_lt ((hSmem u₁).mp hu₁S).1.length_le hu₁_lt
    have ht_ge : N ≤ t.length := le_trans hu₂_ge ((hSmem u₂).mp hu₂S).2.length_le
    let v := t.take N
    have hv_len : v.length = N := List.length_take_of_le ht_ge
    have hv_lvl : v ∈ jtLevel N := mem_jtLevel.mpr hv_len
    have hv_S : v ∈ S := (hSmem v).mpr
      ⟨prefix_of_prefix_of_length_le hst (List.take_prefix N t) (by omega), List.take_prefix N t⟩
    let S_top := S.filter fun u ↦ u.length < N
    have hStop_ne : S_top.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨hu₁S, hu₁_lt⟩⟩
    have hStop_seg : IsTreeSegment S_top :=
      isDyadicSegment_filter_orderConvex (hseg S hS_G) (isOrderConvex_length_lt N) hStop_ne
    by_cases hhit : ∃ γ ∈ F, treeBranchNode γ m ∈ S
    · obtain ⟨γ, hγF, hγS⟩ := hhit
      have hsum_eq := crossSegment_branch_hit_sum hNm hF_inj hx_supp hy_lo hy_hi c wVal
        hst hSmem hs_lt hγF hγS
      refine ⟨v, {S_top}, hv_lvl, hv_S, ?_, by simp [Set.pairwiseDisjoint_singleton], ?_⟩
      · intro T hT
        rw [Finset.mem_singleton.mp hT]
        exact ⟨hStop_seg, Finset.filter_subset _ S⟩
      · rw [Finset.sum_singleton, hsum_eq]
        linarith [sq_nonneg (c * ‖jtSubtreeProj v y‖)]
    · push Not at hhit
      obtain ⟨α, hα_le, hsum_eq⟩ := crossSegment_no_hit_sum hx_supp hy_lo hc wVal a
        (hseg S hS_G) hst hSmem hs_lt ht_ge hhit
      have htop_sum := sum_crossSegment_top hst hSmem ht_ge x
      rcases hwProp v hv_lvl ⟨s.length, hs_lt⟩ α hα_le with hcase1 | ⟨j, hkj, hcase2⟩
      · refine ⟨v, {S_top}, hv_lvl, hv_S, ?_, by simp [Set.pairwiseDisjoint_singleton], ?_⟩
        · intro T hT
          rw [Finset.mem_singleton.mp hT]
          exact ⟨hStop_seg, Finset.filter_subset _ S⟩
        · rw [Finset.sum_singleton, hsum_eq, htop_sum]
          exact hcase1
      · obtain ⟨hS₁_seg, hS₂_seg, hdisj₁₂, hS₁_sub, hS₂_sub, hsum₂, hsum₁⟩ :=
          crossSegment_split_pieces (hseg S hS_G) hst hSmem ht_ge hkj x
        set S₁ := S_top.filter fun u ↦ u.length < j.val
        set S₂ := S_top.filter fun u ↦ j.val ≤ u.length
        have hne₁₂ : S₁ ≠ S₂ := fun heq ↦ by
          obtain ⟨u, hu⟩ := (isTreeSegment_iff.mp hS₁_seg).1
          exact Finset.disjoint_left.mp hdisj₁₂ hu (heq ▸ hu)
        refine ⟨v, {S₁, S₂}, hv_lvl, hv_S, ?_, ?_, ?_⟩
        · intro T hT
          rcases Finset.mem_insert.mp hT with rfl | hT2
          · exact ⟨hS₁_seg, hS₁_sub⟩
          · rw [Finset.mem_singleton.mp hT2]; exact ⟨hS₂_seg, hS₂_sub⟩
        · intro T₁ hT₁ T₂ hT₂ hne
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hT₁ hT₂
          rcases hT₁ with rfl | rfl <;> rcases hT₂ with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj₁₂
          · exact hdisj₁₂.symm
          · exact absurd rfl hne
        · rw [Finset.sum_pair hne₁₂, hsum_eq, hsum₁, hsum₂]
          linarith [sq_nonneg (c * ‖jtSubtreeProj v y‖)]
  choose vCross PCross hvCross_lvl hvCross_mem hPCross_seg hPCross_disj hPCross_bound
    using hcross_data
  have hdisj_tc : Disjoint G_top G_cross := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
    obtain ⟨u, huS, hu_ge⟩ := (Finset.mem_filter.mp h2).2.2
    exact not_le_of_gt ((Finset.mem_filter.mp h1).2 u huS) hu_ge
  let G_tc := G_top ∪ G_cross
  let pieces : Finset (List Bool) → Finset (Finset (List Bool)) := fun S ↦
    if h : S ∈ G_cross then PCross S h else {S}
  have hpieces_prop : ∀ S ∈ G_tc,
      (∀ T ∈ pieces S, IsTreeSegment T ∧ T ⊆ S) ∧
      (pieces S : Set (Finset (List Bool))).PairwiseDisjoint id := by
    intro S hS
    by_cases hC : S ∈ G_cross
    · simp only [pieces, hC, ↓reduceDIte]
      exact ⟨hPCross_seg S hC, hPCross_disj S hC⟩
    · simp only [pieces, hC, ↓reduceDIte]
      have hT : S ∈ G_top := (Finset.mem_union.mp hS).resolve_right hC
      refine ⟨fun T hT' ↦ ?_, by simp [Set.pairwiseDisjoint_singleton]⟩
      rw [Finset.mem_singleton.mp hT']
      exact ⟨hseg S (Finset.mem_filter.mp hT).1, Finset.Subset.refl S⟩
  have hG_tc_sub : G_tc ⊆ G := Finset.union_subset (Finset.filter_subset _ G)
    (Finset.filter_subset _ G)
  have hpieces_disj : ∀ S₁ ∈ G_tc, ∀ S₂ ∈ G_tc, S₁ ≠ S₂ → Disjoint (pieces S₁) (pieces S₂) := by
    intro S₁ hS₁ S₂ hS₂ hne
    refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
    obtain ⟨hTseg, hTsub₁⟩ := (hpieces_prop S₁ hS₁).1 T hT₁
    obtain ⟨_, hTsub₂⟩ := (hpieces_prop S₂ hS₂).1 T hT₂
    obtain ⟨u, huT⟩ := (isTreeSegment_iff.mp hTseg).1
    exact Finset.disjoint_left.mp (hdisj (hG_tc_sub hS₁) (hG_tc_sub hS₂) hne)
      (hTsub₁ huT) (hTsub₂ huT)
  let G' : Finset (Finset (List Bool)) := G_tc.biUnion pieces
  have hG'_seg : ∀ T ∈ G', IsTreeSegment T := by
    intro T hT
    obtain ⟨S, hS, hTS⟩ := Finset.mem_biUnion.mp hT
    exact ((hpieces_prop S hS).1 T hTS).1
  have hG'_disj : (G' : Set (Finset (List Bool))).PairwiseDisjoint id := by
    intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨S₁, hS₁, hT₁S⟩ := Finset.mem_biUnion.mp hT₁
    obtain ⟨S₂, hS₂, hT₂S⟩ := Finset.mem_biUnion.mp hT₂
    by_cases hS : S₁ = S₂
    · subst hS; exact (hpieces_prop S₁ hS₁).2 hT₁S hT₂S hne
    · have hsub₁ := ((hpieces_prop S₁ hS₁).1 T₁ hT₁S).2
      have hsub₂ := ((hpieces_prop S₂ hS₂).1 T₂ hT₂S).2
      exact (hdisj (hG_tc_sub hS₁) (hG_tc_sub hS₂) hS).mono hsub₁ hsub₂
  have hG'_le : ∑ T ∈ G', (∑ u ∈ T, x u) ^ 2 ≤ 1 := by
    have hle := treeSegmentSqSum_le_norm x G' hG'_seg hG'_disj
    rw [treeSegmentSqSum_apply, hx_norm] at hle
    have hnn : 0 ≤ ∑ T ∈ G', (∑ u ∈ T, x u) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (∑ T ∈ G', (∑ u ∈ T, x u) ^ 2)]
  have hG'_sum : ∑ T ∈ G', (∑ u ∈ T, x u) ^ 2 =
      (∑ S ∈ G_top, (∑ u ∈ S, x u) ^ 2) +
      ∑ S ∈ G_cross.attach, ∑ T ∈ PCross S.val S.property, (∑ u ∈ T, x u) ^ 2 := by
    rw [Finset.sum_biUnion (fun S₁ hS₁ S₂ hS₂ hne ↦ hpieces_disj S₁ hS₁ S₂ hS₂ hne)]
    rw [Finset.sum_union hdisj_tc]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hnotC : S ∉ G_cross := Finset.disjoint_left.mp hdisj_tc hS
      simp [pieces, hnotC]
    · rw [← Finset.sum_attach G_cross]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp [pieces, S.property]
  have hvCross_inj : ∀ S₁ : {S // S ∈ G_cross}, ∀ S₂ : {S // S ∈ G_cross},
      vCross S₁.val S₁.property = vCross S₂.val S₂.property → S₁ = S₂ := by
    intro S₁ S₂ heq
    by_contra hne
    have hSne : S₁.val ≠ S₂.val := fun h ↦ hne (Subtype.ext h)
    exact Finset.disjoint_left.mp
      (hdisj (Finset.mem_filter.mp S₁.property).1 (Finset.mem_filter.mp S₂.property).1 hSne)
      (hvCross_mem S₁.val S₁.property) (heq ▸ hvCross_mem S₂.val S₂.property)
  have hcross_err :
      ∑ S ∈ G_cross.attach, 16 * (c * ‖jtSubtreeProj (vCross S.val S.property) y‖) ^ 2 ≤
          16 * c ^ 2 := by
    have himg : ∑ S ∈ G_cross.attach, (c * ‖jtSubtreeProj (vCross S.val S.property) y‖) ^ 2 =
        ∑ v ∈ G_cross.attach.image (fun S ↦ vCross S.val S.property),
            (c * ‖jtSubtreeProj v y‖) ^ 2 :=
      (Finset.sum_image (f := fun v ↦ (c * ‖jtSubtreeProj v y‖) ^ 2)
        fun S₁ _ S₂ _ h ↦ hvCross_inj S₁ S₂ h).symm
    have hsub_lvl : G_cross.attach.image (fun S ↦ vCross S.val S.property) ⊆ jtLevel N := by
      intro v hv
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hv
      exact hvCross_lvl S.val S.property
    have hsum_y : ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 ≤ 1 := by
      simpa [hy_norm] using sum_sq_norm_jtSubtreeProj_le (pairwiseIncomparable_jtLevel N) y
    calc ∑ S ∈ G_cross.attach, 16 * (c * ‖jtSubtreeProj (vCross S.val S.property) y‖) ^ 2
        = 16 * ∑ S ∈ G_cross.attach, (c * ‖jtSubtreeProj (vCross S.val S.property) y‖) ^ 2 := by
          rw [Finset.mul_sum]
      _ = 16 * ∑ v ∈ G_cross.attach.image (fun S ↦ vCross S.val S.property),
            (c * ‖jtSubtreeProj v y‖) ^ 2 := by rw [himg]
      _ ≤ 16 * ∑ v ∈ jtLevel N, (c * ‖jtSubtreeProj v y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_lvl fun _ _ _ ↦ sq_nonneg _)
            (by norm_num)
      _ = 16 * c ^ 2 * ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 16 * c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_y (by positivity)
      _ = 16 * c ^ 2 := mul_one _
  have htop_sum_eq : ∑ S ∈ G_top, (∑ u ∈ S, z' u) ^ 2 = ∑ S ∈ G_top, (∑ u ∈ S, x u) ^ 2 :=
    Finset.sum_congr rfl fun S hS ↦ by rw [htop_eq S hS]
  have hcross_sum_le : ∑ S ∈ G_cross, (∑ u ∈ S, z' u) ^ 2 ≤
      (∑ S ∈ G_cross.attach, ∑ T ∈ PCross S.val S.property, (∑ u ∈ T, x u) ^ 2) +
      ∑ S ∈ G_cross.attach, 16 * (c * ‖jtSubtreeProj (vCross S.val S.property) y‖) ^ 2 := by
    rw [← Finset.sum_attach G_cross, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ ↦ hPCross_bound S.val S.property
  linarith

/-- Buffer-level `ℓ₂` gluing and finite branch cancellation on `TreeSpace Bool`. Given unit vectors
`x` supported strictly below level `N ≥ 1` and `y` supported on levels `[N + 1, m)`, together with a
finite family `F` of infinite branches whose level-`N` prefixes are pairwise distinct, there exists
a level-`N` buffer vector `w` with `‖w‖ ≤ c` such that subtracting the corresponding level-`m`
branch-correction vector cancels every branch functional in `F` on `w + c • y` and preserves the
`ℓ₂` norm bound `‖x + w + c • y - corr‖ ^ 2 ≤ 1 + 32 * c ^ 2`. -/
theorem exists_jt_buffer_gluing {N m : ℕ} (hN : 1 ≤ N) (hNm : N + 1 ≤ m)
    {F : Finset (ℕ → Bool)}
    (hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)))
    {x y : (TreeSpace Bool)} (hx_norm : ‖x‖ = 1)
    (hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0)
    (hy_norm : ‖y‖ = 1)
    (hy_lo : ∀ u : List Bool, u.length < N + 1 → y u = 0)
    (hy_hi : ∀ u : List Bool, m ≤ u.length → y u = 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ w : (TreeSpace Bool),
      (∀ u : List Bool, u.length ≠ N → w u = 0) ∧
      ‖w‖ ≤ c ∧
      (∀ γ ∈ F, |w (treeBranchNode γ N) + c * treeBranchFunctional γ y| ≤ 2 * c) ∧
      ‖∑ γ ∈ F, (w (treeBranchNode γ N) + c * treeBranchFunctional γ y) •
        treeBasisVec (treeBranchNode γ m)‖ ≤ 2 * c ∧
      ‖x + w + c • y - ∑ γ ∈ F, (w (treeBranchNode γ N) + c * treeBranchFunctional γ y) •
        treeBasisVec (treeBranchNode γ m)‖ ^ 2 ≤ 1 + 32 * c ^ 2 ∧
      (∀ γ ∈ F, treeBranchFunctional γ (w + c • y -
        ∑ γ' ∈ F, (w (treeBranchNode γ' N) + c * treeBranchFunctional γ' y) •
          treeBasisVec (treeBranchNode γ' m)) = 0) := by
  classical
  have hchoose : ∀ v : List Bool, ∃ u : ℝ,
      |u| ≤ c * ‖jtSubtreeProj v y‖ ∧
      ∀ (k : Fin N) (α : ℝ), |α| ≤ c * ‖jtSubtreeProj v y‖ →
        ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) + u + α) ^ 2 ≤
          (∑ i ∈ Finset.Ico k.val N, x (v.take i)) ^ 2 + 16 * (c * ‖jtSubtreeProj v y‖) ^ 2 ∨
        ∃ j : Fin N, k.val < j.val ∧
          ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) + u + α) ^ 2 ≤
            ((∑ i ∈ Finset.Ico k.val N, x (v.take i)) -
                ∑ i ∈ Finset.Ico j.val N, x (v.take i)) ^ 2 +
            (∑ i ∈ Finset.Ico j.val N, x (v.take i)) ^ 2 := fun v ↦
    exists_buffer_threshold hN (fun k : Fin N ↦ ∑ i ∈ Finset.Ico k.val N, x (v.take i))
      (mul_nonneg hc.le (norm_nonneg _))
  choose wVal hwVal_le hwVal_prop using hchoose
  let w : (TreeSpace Bool) := ∑ v ∈ jtLevel N, wVal v • treeBasisVec v
  let a : (ℕ → Bool) → ℝ := fun γ ↦ w (treeBranchNode γ N) + c * treeBranchFunctional γ y
  let corr : (TreeSpace Bool) := ∑ γ ∈ F, a γ • treeBasisVec (treeBranchNode γ m)
  let z' : (TreeSpace Bool) := x + w + c • y - corr
  have hw_supp : ∀ u : List Bool, u.length ≠ N → w u = 0 := fun u hu ↦ by
    rw [treeSpace_sum_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : u ≠ v := fun h ↦ hu (h ▸ mem_jtLevel.mp hv)
    simp [hne]
  have hw_at_level : ∀ v ∈ jtLevel N, w v = wVal v := fun v hv ↦ by
    rw [treeSpace_sum_apply, Finset.sum_eq_single v]
    · simp
    · intro v' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hv hnot
  have hsum_sq_y : ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 ≤ 1 := by
    simpa [hy_norm] using sum_sq_norm_jtSubtreeProj_le (pairwiseIncomparable_jtLevel N) y
  have hw_norm : ‖w‖ ≤ c := by
    have hsq : ‖w‖ ^ 2 ≤ c ^ 2 := by
      rw [norm_sum_jtBasisVec_of_incomparable (pairwiseIncomparable_jtLevel N) wVal]
      calc ∑ v ∈ jtLevel N, wVal v ^ 2
          ≤ ∑ v ∈ jtLevel N, (c * ‖jtSubtreeProj v y‖) ^ 2 :=
            Finset.sum_le_sum fun v _ ↦ by
              have h1 := hwVal_le v
              rw [← sq_abs (wVal v)]
              nlinarith [abs_nonneg (wVal v)]
        _ = c ^ 2 * ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_sq_y (sq_nonneg c)
        _ = c ^ 2 := mul_one _
    nlinarith [norm_nonneg w]
  have ha_sub_le : ∀ γ ∈ F, |a γ| ≤ 2 * c * ‖jtSubtreeProj (treeBranchNode γ N) y‖ := fun γ _ ↦ by
    have hv_lvl : treeBranchNode γ N ∈ jtLevel N := mem_jtLevel.mpr (length_treeBranchNode γ N)
    have h1 : |w (treeBranchNode γ N)| ≤ c * ‖jtSubtreeProj (treeBranchNode γ N) y‖ := by
      rw [hw_at_level _ hv_lvl]; exact hwVal_le _
    have h2 : |c * treeBranchFunctional γ y| ≤ c * ‖jtSubtreeProj (treeBranchNode γ N) y‖ := by
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (abs_jtBranchFunctional_le_norm_subtreeProj hy_lo γ) hc.le
    calc |a γ| ≤ |w (treeBranchNode γ N)| + |c * treeBranchFunctional γ y| := abs_add_le _ _
      _ ≤ 2 * c * ‖jtSubtreeProj (treeBranchNode γ N) y‖ := by linarith
  have ha_le : ∀ γ ∈ F, |a γ| ≤ 2 * c := fun γ hγ ↦ by
    have hsub : ‖jtSubtreeProj (treeBranchNode γ N) y‖ ≤ 1 := by
      simpa [hy_norm] using norm_jtSubtreeProj_apply_le (treeBranchNode γ N) y
    have h1 := ha_sub_le γ hγ
    nlinarith
  have hF_inj_m : Set.InjOn (fun γ ↦ treeBranchNode γ m) (F : Set (ℕ → Bool)) :=
    jtBranchNode_injOn_of_le (by omega) hF_inj
  have hcorr_norm : ‖corr‖ ≤ 2 * c := by
    let Vm := F.image fun γ ↦ treeBranchNode γ m
    have hVm_incomp : PairwiseIncomparable Vm := by
      rw [pairwiseIncomparable_def]
      intro u hu v hv hne
      have hu' : u ∈ jtLevel m := by
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hu
        exact mem_jtLevel.mpr (length_treeBranchNode γ m)
      have hv' : v ∈ jtLevel m := by
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hv
        exact mem_jtLevel.mpr (length_treeBranchNode γ m)
      have hlevel := pairwiseIncomparable_jtLevel m
      rw [pairwiseIncomparable_def] at hlevel
      exact hlevel u hu' v hv' hne
    let coeff : List Bool → ℝ :=
      fun u ↦ if h : ∃ γ ∈ F, treeBranchNode γ m = u then a h.choose else 0
    have hcoeff_eq : ∀ γ ∈ F, coeff (treeBranchNode γ m) = a γ := fun γ hγ ↦ by
      have hex : ∃ γ' ∈ F, treeBranchNode γ' m = treeBranchNode γ m := ⟨γ, hγ, rfl⟩
      simp only [coeff, hex, ↓reduceDIte]
      exact congrArg a (hF_inj_m hex.choose_spec.1 hγ hex.choose_spec.2)
    have hcorr_eq : corr = ∑ u ∈ Vm, coeff u • treeBasisVec u := by
      rw [Finset.sum_image (fun γ₁ hγ₁ γ₂ hγ₂ h ↦ hF_inj_m hγ₁ hγ₂ h)]
      exact Finset.sum_congr rfl fun γ hγ ↦ by rw [hcoeff_eq γ hγ]
    have hsq : ‖corr‖ ^ 2 ≤ (2 * c) ^ 2 := by
      rw [hcorr_eq, norm_sum_jtBasisVec_of_incomparable hVm_incomp coeff,
        Finset.sum_image (fun γ₁ hγ₁ γ₂ hγ₂ h ↦ hF_inj_m hγ₁ hγ₂ h)]
      have himgN : ∑ γ ∈ F, ‖jtSubtreeProj (treeBranchNode γ N) y‖ ^ 2 =
          ∑ v ∈ F.image (fun γ ↦ treeBranchNode γ N), ‖jtSubtreeProj v y‖ ^ 2 :=
        (Finset.sum_image (f := fun v ↦ ‖jtSubtreeProj v y‖ ^ 2)
          fun γ₁ hγ₁ γ₂ hγ₂ h ↦ hF_inj hγ₁ hγ₂ h).symm
      have hsubN : F.image (fun γ ↦ treeBranchNode γ N) ⊆ jtLevel N := by
        intro v hv
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hv
        exact mem_jtLevel.mpr (length_treeBranchNode γ N)
      calc ∑ γ ∈ F, coeff (treeBranchNode γ m) ^ 2
          = ∑ γ ∈ F, a γ ^ 2 := Finset.sum_congr rfl fun γ hγ ↦ by rw [hcoeff_eq γ hγ]
        _ ≤ ∑ γ ∈ F, (2 * c * ‖jtSubtreeProj (treeBranchNode γ N) y‖) ^ 2 :=
            Finset.sum_le_sum fun γ hγ ↦ by
              have h1 := ha_sub_le γ hγ
              rw [← sq_abs (a γ)]
              nlinarith [abs_nonneg (a γ)]
        _ = 4 * c ^ 2 * ∑ γ ∈ F, ‖jtSubtreeProj (treeBranchNode γ N) y‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 4 * c ^ 2 * ∑ v ∈ F.image (fun γ ↦ treeBranchNode γ N), ‖jtSubtreeProj v y‖ ^ 2 := by
            rw [himgN]
        _ ≤ 4 * c ^ 2 * ∑ v ∈ jtLevel N, ‖jtSubtreeProj v y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ ↦ sq_nonneg _)
              (by positivity)
        _ ≤ 4 * c ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_sq_y (by positivity)
        _ = (2 * c) ^ 2 := by ring
    nlinarith [norm_nonneg corr]
  have hz'_norm : ‖z'‖ ^ 2 ≤ 1 + 32 * c ^ 2 := by
    have hle_sqrt : ‖z'‖ ≤ Real.sqrt (1 + 32 * c ^ 2) := by
      rw [norm_treeSpace_le_iff]
      intro G hseg hdisj
      rw [treeSegmentSqSum_apply]
      refine Real.sqrt_le_sqrt ?_
      let G_top := G.filter fun S ↦ ∀ u ∈ S, u.length < N
      let G_bot := G.filter fun S ↦ ∀ u ∈ S, N ≤ u.length
      let G_cross := G.filter fun S ↦ (∃ u ∈ S, u.length < N) ∧ (∃ u ∈ S, N ≤ u.length)
      have hdisj_tb : Disjoint G_top G_bot := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
        obtain ⟨u, huS⟩ := (isTreeSegment_iff.mp (hseg S (Finset.mem_filter.mp h1).1)).1
        exact not_le_of_gt ((Finset.mem_filter.mp h1).2 u huS) ((Finset.mem_filter.mp h2).2 u huS)
      have hdisj_tc : Disjoint G_top G_cross := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
        obtain ⟨u, huS, hu_ge⟩ := (Finset.mem_filter.mp h2).2.2
        exact not_le_of_gt ((Finset.mem_filter.mp h1).2 u huS) hu_ge
      have hdisj_bc : Disjoint G_bot G_cross := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
        obtain ⟨u, huS, hu_lt⟩ := (Finset.mem_filter.mp h2).2.1
        exact not_le_of_gt hu_lt ((Finset.mem_filter.mp h1).2 u huS)
      have hunion : G_top ∪ G_cross ∪ G_bot = G := by
        ext S
        simp only [Finset.mem_union, G_top, G_cross, G_bot, Finset.mem_filter]
        refine ⟨fun h ↦ by rcases h with (⟨hG, _⟩ | ⟨hG, _⟩) | ⟨hG, _⟩ <;> exact hG, fun hG ↦ ?_⟩
        by_cases hlt : ∀ u ∈ S, u.length < N
        · exact Or.inl (Or.inl ⟨hG, hlt⟩)
        · by_cases hge : ∀ u ∈ S, N ≤ u.length
          · exact Or.inr ⟨hG, hge⟩
          · push Not at hlt hge
            exact Or.inl (Or.inr ⟨hG, hge, hlt⟩)
      have hpart : ∑ S ∈ G, (∑ u ∈ S, z' u) ^ 2 =
          ((∑ S ∈ G_top, (∑ u ∈ S, z' u) ^ 2) + ∑ S ∈ G_cross, (∑ u ∈ S, z' u) ^ 2) +
          ∑ S ∈ G_bot, (∑ u ∈ S, z' u) ^ 2 := by
        rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_tb, hdisj_bc.symm⟩),
          Finset.sum_union hdisj_tc]
      have hbot := sum_sq_bot_le hNm hF_inj hx_supp hy_norm hc wVal
        (fun v _ ↦ hwVal_le v) a ha_sub_le hseg hdisj
      have htc := sum_sq_top_cross_le hNm hF_inj hx_norm hx_supp hy_norm hy_lo hy_hi hc wVal
        (fun v _ ↦ hwVal_prop v) hseg hdisj
      linarith
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 32 * c ^ 2)
    nlinarith [norm_nonneg z', Real.sqrt_nonneg (1 + 32 * c ^ 2)]
  have hcancel : ∀ γ ∈ F, treeBranchFunctional γ (w + c • y - corr) = 0 := fun γ hγF ↦ by
    have hw_bf : treeBranchFunctional γ w = w (treeBranchNode γ N) := by
      rw [map_sum, Finset.sum_eq_single (treeBranchNode γ N)]
      · rw [map_smul, smul_eq_mul, jtBranchFunctional_treeBasisVec_eq, length_treeBranchNode,
          hw_at_level _ (mem_jtLevel.mpr (length_treeBranchNode γ N))]
        simp
      · intro v hv hne
        rw [map_smul, smul_eq_mul, jtBranchFunctional_treeBasisVec_eq, mem_jtLevel.mp hv]
        simp [hne]
      · intro hnot; exact absurd (mem_jtLevel.mpr (length_treeBranchNode γ N)) hnot
    have hcorr_bf : treeBranchFunctional γ corr = a γ := by
      rw [map_sum, Finset.sum_eq_single γ]
      · rw [map_smul, smul_eq_mul, jtBranchFunctional_treeBasisVec_eq, length_treeBranchNode]
        simp
      · intro γ' hγ'F hne
        rw [map_smul, smul_eq_mul, jtBranchFunctional_treeBasisVec_eq, length_treeBranchNode]
        have hne_node : treeBranchNode γ' m ≠ treeBranchNode γ m := fun heq ↦
          hne (hF_inj_m hγ'F hγF heq)
        simp [hne_node]
      · intro hnot; exact absurd hγF hnot
    rw [map_sub, map_add, map_smul, smul_eq_mul, hw_bf, hcorr_bf]
    simp [a]
  exact ⟨w, hw_supp, hw_norm, ha_le, hcorr_norm, hz'_norm, hcancel⟩

end PaperLib.SequenceSpace

end
