/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
Part 3 of the 5 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2e`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v
variable {α : Type u} {β : Type v}

/-- Replacing one leg `Q₁` at a vertex `z ∈ V(Q₁)` by a path `P_W'` from `z` to `w₁ ∈ Y` that meets
`V(Q₁) ∪ V(Q₂) ∪ V(Q₃)` only at `z`, meets `Y` only at `w₁`, and meets `X` only within `{z}`
produces a new `X → Y` leg `Q₁'` from `s₁` to `w₁` disjoint from `Q₂` and `Q₃`. -/
theorem replace_leg_by_path {G Q₁ Q₂ Q₃ P_W' : Graph α β} {X Y : Set α}
    {s₁ t₁ z w₁ : α}
    (hQ₁ : IsFromToPathWithEnds G Q₁ X Y s₁ t₁)
    (hd12 : Disjoint V(Q₁) V(Q₂)) (hd13 : Disjoint V(Q₁) V(Q₃))
    (hzQ₁ : z ∈ V(Q₁))
    (hPW'_path : IsGraphPathWithEnds G P_W' z w₁)
    (hPW'_Q : V(P_W') ∩ (V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) = {z})
    (hPW'_X : V(P_W') ∩ X ⊆ {z})
    (hPW'_Y : V(P_W') ∩ Y = {w₁}) :
    IsFromToPathWithEnds G (subgraphUnion G (Classical.choose (hQ₁.1.exists_split_at hzQ₁)) P_W')
      X Y s₁ w₁ ∧
    Disjoint V(subgraphUnion G (Classical.choose (hQ₁.1.exists_split_at hzQ₁)) P_W') V(Q₂) ∧
    Disjoint V(subgraphUnion G (Classical.choose (hQ₁.1.exists_split_at hzQ₁)) P_W') V(Q₃) := by
  let Q₁_a := Classical.choose (hQ₁.1.exists_split_at hzQ₁)
  obtain ⟨Q₁_b, hQ₁a_le, hQ₁b_le, hQ₁a_path, hQ₁b_path, _, hinter_Q₁, _⟩ :=
    Classical.choose_spec (hQ₁.1.exists_split_at hzQ₁)
  have hQ₁a_PW' : V(Q₁_a) ∩ V(P_W') = {z} := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hxQa, hxPW'⟩ => ?_, fun h => h ▸ ⟨hQ₁a_path.right_mem, hPW'_path.left_mem⟩⟩
    have hx_in : x ∈ V(P_W') ∩ (V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) :=
      ⟨hxPW', Or.inl (Or.inl (hQ₁a_le.vertexSet_mono hxQa))⟩
    rwa [hPW'_Q, mem_singleton_iff] at hx_in
  have hQ₁'_path : IsGraphPathWithEnds G (subgraphUnion G Q₁_a P_W') s₁ w₁ :=
    (hQ₁a_path.mono hQ₁.1.le).subgraphUnion hPW'_path hQ₁a_PW'
  have hQ₁'_X : V(subgraphUnion G Q₁_a P_W') ∩ X = {s₁} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQa | hxPW', hxX⟩
      · have hx_in : x ∈ V(Q₁) ∩ X := ⟨hQ₁a_le.vertexSet_mono hxQa, hxX⟩
        rwa [hQ₁.2.1, mem_singleton_iff] at hx_in
      · have hxz : x = z := mem_singleton_iff.mp (hPW'_X ⟨hxPW', hxX⟩)
        subst hxz
        have hx_in : x ∈ V(Q₁) ∩ X := ⟨hzQ₁, hxX⟩
        rwa [hQ₁.2.1, mem_singleton_iff] at hx_in
    · rintro rfl
      exact ⟨Or.inl hQ₁a_path.left_mem, hQ₁.left_mem_X⟩
  have hQ₁'_Y : V(subgraphUnion G Q₁_a P_W') ∩ Y = {w₁} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQa | hxPW', hxY⟩
      · have hxt₁ : x = t₁ := by
          have hx_in : x ∈ V(Q₁) ∩ Y := ⟨hQ₁a_le.vertexSet_mono hxQa, hxY⟩
          rwa [hQ₁.2.2, mem_singleton_iff] at hx_in
        subst hxt₁
        have hxz : x = z := by
          have hx_in : x ∈ V(Q₁_a) ∩ V(Q₁_b) := ⟨hxQa, hQ₁b_path.right_mem⟩
          rwa [hinter_Q₁, mem_singleton_iff] at hx_in
        subst hxz
        have hx_in : x ∈ V(P_W') ∩ Y := ⟨hPW'_path.left_mem, hxY⟩
        rwa [hPW'_Y, mem_singleton_iff] at hx_in
      · have hx_in : x ∈ V(P_W') ∩ Y := ⟨hxPW', hxY⟩
        rwa [hPW'_Y, mem_singleton_iff] at hx_in
    · rintro rfl
      have hw₁Y : x ∈ V(P_W') ∩ Y := by rw [hPW'_Y]; simp
      exact ⟨Or.inr hPW'_path.right_mem, hw₁Y.2⟩
  have hdisj_PW'_Q₂ : Disjoint V(P_W') V(Q₂) := by
    rw [disjoint_left]
    intro x hxPW' hxQ₂
    have hx_in : x ∈ V(P_W') ∩ (V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) := ⟨hxPW', Or.inl (Or.inr hxQ₂)⟩
    rw [hPW'_Q, mem_singleton_iff] at hx_in
    subst hx_in
    exact disjoint_left.mp hd12 hzQ₁ hxQ₂
  have hdisj_PW'_Q₃ : Disjoint V(P_W') V(Q₃) := by
    rw [disjoint_left]
    intro x hxPW' hxQ₃
    have hx_in : x ∈ V(P_W') ∩ (V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) := ⟨hxPW', Or.inr hxQ₃⟩
    rw [hPW'_Q, mem_singleton_iff] at hx_in
    subst hx_in
    exact disjoint_left.mp hd13 hzQ₁ hxQ₃
  refine ⟨⟨hQ₁'_path, hQ₁'_X, hQ₁'_Y⟩, ?_, ?_⟩
  · rw [vertexSet_subgraphUnion]
    exact Disjoint.union_left (hd12.mono_left hQ₁a_le.vertexSet_mono) hdisj_PW'_Q₂
  · rw [vertexSet_subgraphUnion]
    exact Disjoint.union_left (hd13.mono_left hQ₁a_le.vertexSet_mono) hdisj_PW'_Q₃

theorem leg_in_W1_isFromToPathWithEnds (S : Society α β) {P Q : Graph α β} {s t s_q : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {X : Set α} {k : ℕ} (hk : k < (splitList S hs ht hP).length)
    (hmk : (pathWalkTS hP).support.length ≤ k)
    (hQ : IsFromToPathWithEnds (splitGraph S P s t) Q X
      {x | x ∈ splitList S hs ht hP} s_q ((splitList S hs ht hP)[k]'hk)) :
    (splitList S hs ht hP)[k]'hk ∈ S.Ω.bar ∧
    IsFromToPathWithEnds S.G Q X S.Ω.bar s_q ((splitList S hs ht hP)[k]'hk) := by
  have hk_bar : (splitList S hs ht hP)[k]'hk ∈ S.Ω.bar :=
    ((getElem_splitList_mem_W1_iff S hs ht hst hP hP_bar hk).mpr hmk).1.1
  refine ⟨hk_bar, hQ.1.mono (splitGraph_le S P s t), hQ.2.1, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hxQ, hx_bar⟩ => ?_, fun h => h ▸ ⟨hQ.1.right_mem, hk_bar⟩⟩
  have hxG₁ : x ∈ V(splitGraph S P s t) := hQ.1.le.vertexSet_mono hxQ
  have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
    vertexSet_splitGraph_inter_bar_subset_splitList S hs ht hst hP ⟨hxG₁, hx_bar⟩
  have hx_in : x ∈ V(Q) ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxQ, hxL⟩
  rwa [hQ.2.2, mem_singleton_iff] at hx_in

theorem extend_leg_left_to_t (S : Society α β) {P Q_a : Graph α β} {s t s_a : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {X : Set α} {k_a k_b k_c : ℕ}
    (hka : k_a < (splitList S hs ht hP).length)
    (hkb : k_b < (splitList S hs ht hP).length)
    (hkc : k_c < (splitList S hs ht hP).length)
    (hab : k_a < k_b) (hac : k_a < k_c)
    (hka_pred : k_a < (pathWalkTS hP).support.length - 1)
    (hQa : IsFromToPathWithEnds (splitGraph S P s t) Q_a X
      {x | x ∈ splitList S hs ht hP} s_a ((splitList S hs ht hP)[k_a]'hka))
    (hX_L : X ∩ {x | x ∈ splitList S hs ht hP} ⊆
      {(splitList S hs ht hP)[k_a]'hka, (splitList S hs ht hP)[k_b]'hkb,
       (splitList S hs ht hP)[k_c]'hkc})
    {Q_0_ka : Graph α β} (hQ0_le : Q_0_ka ≤ P)
    (hQ0_path : IsGraphPathWithEnds S.G Q_0_ka
      ((splitList S hs ht hP)[0]'(by
        rw [length_splitList]
        have := two_le_length_support_pathWalkTS hst hP; omega))
      ((splitList S hs ht hP)[k_a]'hka))
    (hVQ0 : V(Q_0_ka) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      0 ≤ k ∧ k ≤ k_a ∧ x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    IsFromToPathWithEnds S.G (subgraphUnion S.G Q_a Q_0_ka) X S.Ω.bar s_a t := by
  have hm2 : 2 ≤ (pathWalkTS hP).support.length := two_le_length_support_pathWalkTS hst hP
  have hka_m : k_a < (pathWalkTS hP).support.length := by omega
  have hQa_Q0 : V(Q_a) ∩ V(Q_0_ka) = {(splitList S hs ht hP)[k_a]'hka} := by
    rw [inter_comm]
    exact inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar hka_m hka hVQ0
      hQa.2.2 ⟨Nat.zero_le k_a, le_rfl⟩
  have hRa_path : IsGraphPathWithEnds S.G (subgraphUnion S.G Q_a Q_0_ka) s_a t := by
    have h := (hQa.1.mono (splitGraph_le S P s t)).subgraphUnion hQ0_path.symm hQa_Q0
    rwa [getElem_splitList_zero S hs ht hP] at h
  have hQ0_bar : V(Q_0_ka) ∩ S.Ω.bar = {t} :=
    subpath_P_inter_bar_eq_t S hs ht hst hP hP_bar hka_pred hQ0_le hVQ0
  have hRa_X : V(subgraphUnion S.G Q_a Q_0_ka) ∩ X = {s_a} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQa | hxQ0, hxX⟩
      · have hx_in : x ∈ V(Q_a) ∩ X := ⟨hxQa, hxX⟩
        rwa [hQa.2.1, mem_singleton_iff] at hx_in
      · have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
          subpath_P_subset_splitList S hs ht hP hVQ0 hxQ0
        have hx_three := hX_L ⟨hxX, hxL⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hx_three
        rcases hx_three with rfl | rfl | rfl
        · have hx_in : (splitList S hs ht hP)[k_a]'hka ∈ V(Q_a) ∩ X := ⟨hQa.1.right_mem, hxX⟩
          rwa [hQa.2.1, mem_singleton_iff] at hx_in
        · have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hka_m hVQ0 hkb).mp hxQ0
          omega
        · have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hka_m hVQ0 hkc).mp hxQ0
          omega
    · rintro rfl
      exact ⟨Or.inl hQa.1.left_mem, hQa.left_mem_X⟩
  have hRa_bar : V(subgraphUnion S.G Q_a Q_0_ka) ∩ S.Ω.bar = {t} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQa | hxQ0, hx_bar⟩
      · have hxG₁ : x ∈ V(splitGraph S P s t) := hQa.1.le.vertexSet_mono hxQa
        have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
          vertexSet_splitGraph_inter_bar_subset_splitList S hs ht hst hP ⟨hxG₁, hx_bar⟩
        have hx_in : x ∈ V(Q_a) ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxQa, hxL⟩
        rw [hQa.2.2, mem_singleton_iff] at hx_in
        subst hx_in
        have hxQ0' : (splitList S hs ht hP)[k_a]'hka ∈ V(Q_0_ka) ∩ S.Ω.bar :=
          ⟨hQ0_path.right_mem, hx_bar⟩
        rwa [hQ0_bar, mem_singleton_iff] at hxQ0'
      · have hx_in : x ∈ V(Q_0_ka) ∩ S.Ω.bar := ⟨hxQ0, hx_bar⟩
        rwa [hQ0_bar, mem_singleton_iff] at hx_in
    · rintro rfl
      have ht_in : x ∈ V(Q_0_ka) ∩ S.Ω.bar := by rw [hQ0_bar]; simp
      exact ⟨Or.inr ht_in.1, ht_in.2⟩
  exact ⟨hRa_path, hRa_X, hRa_bar⟩

theorem extend_leg_right_to_s (S : Society α β) {P Q_b : Graph α β} {s t s_b : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {X : Set α} {k_a k_b k_c : ℕ}
    (hka : k_a < (splitList S hs ht hP).length)
    (hkb : k_b < (splitList S hs ht hP).length)
    (hkc : k_c < (splitList S hs ht hP).length)
    (hab : k_a < k_b)
    (hkb_pred : k_b ≤ (pathWalkTS hP).support.length - 1)
    (hQb : IsFromToPathWithEnds (splitGraph S P s t) Q_b X
      {x | x ∈ splitList S hs ht hP} s_b ((splitList S hs ht hP)[k_b]'hkb))
    (hX_L : X ∩ {x | x ∈ splitList S hs ht hP} ⊆
      {(splitList S hs ht hP)[k_a]'hka, (splitList S hs ht hP)[k_b]'hkb,
       (splitList S hs ht hP)[k_c]'hkc})
    (hmkc : (pathWalkTS hP).support.length ≤ k_c)
    {Q_kb_m : Graph α β} (hQbm_le : Q_kb_m ≤ P)
    (hQbm_path : IsGraphPathWithEnds S.G Q_kb_m
      ((splitList S hs ht hP)[k_b]'hkb)
      ((splitList S hs ht hP)[(pathWalkTS hP).support.length - 1]'(by
        rw [length_splitList]
        have := two_le_length_support_pathWalkTS hst hP; omega)))
    (hVQbm : V(Q_kb_m) = {x | ∃ k : ℕ, ∃ hk : k < (pathWalkTS hP).support.length,
      k_b ≤ k ∧ k ≤ (pathWalkTS hP).support.length - 1 ∧
      x = (splitList S hs ht hP)[k]'(by rw [length_splitList]; omega)}) :
    IsFromToPathWithEnds S.G (subgraphUnion S.G Q_b Q_kb_m) X S.Ω.bar s_b s := by
  have hm2 : 2 ≤ (pathWalkTS hP).support.length := two_le_length_support_pathWalkTS hst hP
  have hpred : (pathWalkTS hP).support.length - 1 < (pathWalkTS hP).support.length := by omega
  have hQb_Qbm : V(Q_b) ∩ V(Q_kb_m) = {(splitList S hs ht hP)[k_b]'hkb} := by
    rw [inter_comm]
    exact inter_subpath_P_eq_of_inter_singleton S hs ht hst hP hP_bar hpred hkb hVQbm
      hQb.2.2 ⟨le_rfl, hkb_pred⟩
  have hRb_path : IsGraphPathWithEnds S.G (subgraphUnion S.G Q_b Q_kb_m) s_b s := by
    have h := (hQb.1.mono (splitGraph_le S P s t)).subgraphUnion hQbm_path hQb_Qbm
    rwa [getElem_splitList_pred S hs ht hP] at h
  have hQbm_bar : V(Q_kb_m) ∩ S.Ω.bar = {s} :=
    subpath_P_inter_bar_eq_s S hs ht hst hP hP_bar (by omega) hkb_pred hQbm_le hVQbm
  have hRb_X : V(subgraphUnion S.G Q_b Q_kb_m) ∩ X = {s_b} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQb | hxQbm, hxX⟩
      · have hx_in : x ∈ V(Q_b) ∩ X := ⟨hxQb, hxX⟩
        rwa [hQb.2.1, mem_singleton_iff] at hx_in
      · have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
          subpath_P_subset_splitList S hs ht hP hVQbm hxQbm
        have hx_three := hX_L ⟨hxX, hxL⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hx_three
        rcases hx_three with rfl | rfl | rfl
        · have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hpred hVQbm hka).mp hxQbm
          omega
        · have hx_in : (splitList S hs ht hP)[k_b]'hkb ∈ V(Q_b) ∩ X := ⟨hQb.1.right_mem, hxX⟩
          rwa [hQb.2.1, mem_singleton_iff] at hx_in
        · have hmem := (mem_subpath_P_iff S hs ht hst hP hP_bar hpred hVQbm hkc).mp hxQbm
          omega
    · rintro rfl
      exact ⟨Or.inl hQb.1.left_mem, hQb.left_mem_X⟩
  have hRb_bar : V(subgraphUnion S.G Q_b Q_kb_m) ∩ S.Ω.bar = {s} := by
    ext x
    simp only [vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxQb | hxQbm, hx_bar⟩
      · have hxG₁ : x ∈ V(splitGraph S P s t) := hQb.1.le.vertexSet_mono hxQb
        have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
          vertexSet_splitGraph_inter_bar_subset_splitList S hs ht hst hP ⟨hxG₁, hx_bar⟩
        have hx_in : x ∈ V(Q_b) ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxQb, hxL⟩
        rw [hQb.2.2, mem_singleton_iff] at hx_in
        subst hx_in
        have hxQbm' : (splitList S hs ht hP)[k_b]'hkb ∈ V(Q_kb_m) ∩ S.Ω.bar :=
          ⟨hQbm_path.left_mem, hx_bar⟩
        rwa [hQbm_bar, mem_singleton_iff] at hxQbm'
      · have hx_in : x ∈ V(Q_kb_m) ∩ S.Ω.bar := ⟨hxQbm, hx_bar⟩
        rwa [hQbm_bar, mem_singleton_iff] at hx_in
    · rintro rfl
      have hs_in : x ∈ V(Q_kb_m) ∩ S.Ω.bar := by rw [hQbm_bar]; simp
      exact ⟨Or.inr hs_in.1, hs_in.2⟩
  exact ⟨hRb_path, hRb_X, hRb_bar⟩

theorem redirectsTo_bar_of_sorted_legs (S : Society α β) {P Q_a Q_b Q_c : Graph α β}
    {s t s_a s_b s_c : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {X : Set α} (hsa : s_a ∈ X) (hsb : s_b ∈ X) (hsc : s_c ∈ X)
    (hsab : s_a ≠ s_b) (hsac : s_a ≠ s_c) (hsbc : s_b ≠ s_c)
    {k_a k_b k_c : ℕ}
    (hka : k_a < (splitList S hs ht hP).length)
    (hkb : k_b < (splitList S hs ht hP).length)
    (hkc : k_c < (splitList S hs ht hP).length)
    (hab : k_a < k_b)
    (hmkc : (pathWalkTS hP).support.length ≤ k_c)
    (hQa : IsFromToPathWithEnds (splitGraph S P s t) Q_a X
      {x | x ∈ splitList S hs ht hP} s_a ((splitList S hs ht hP)[k_a]'hka))
    (hQb : IsFromToPathWithEnds (splitGraph S P s t) Q_b X
      {x | x ∈ splitList S hs ht hP} s_b ((splitList S hs ht hP)[k_b]'hkb))
    (hQc : IsFromToPathWithEnds (splitGraph S P s t) Q_c X
      {x | x ∈ splitList S hs ht hP} s_c ((splitList S hs ht hP)[k_c]'hkc))
    (hd_ab : Disjoint V(Q_a) V(Q_b))
    (hd_ac : Disjoint V(Q_a) V(Q_c))
    (hd_bc : Disjoint V(Q_b) V(Q_c))
    (hX_L : X ∩ {x | x ∈ splitList S hs ht hP} ⊆
      {(splitList S hs ht hP)[k_a]'hka, (splitList S hs ht hP)[k_b]'hkb,
       (splitList S hs ht hP)[k_c]'hkc}) :
    ∃ t₁' ∈ S.Ω.bar, ∃ t₂' ∈ S.Ω.bar, ∃ t₃' ∈ S.Ω.bar,
      RedirectsTo S.G X S.Ω.bar {s_a, s_b, s_c} {t₁', t₂', t₃'} := by
  let m := (pathWalkTS hP).support.length
  have hm2 : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  obtain ⟨hkc_bar, hRc⟩ :=
    leg_in_W1_isFromToPathWithEnds S hs ht hst hP hP_bar hkc hmkc hQc
  by_cases hka_pred : k_a < m - 1
  · have hka_m : k_a < m := by omega
    obtain ⟨Q_0_ka, hQ0_le, hQ0_path, hVQ0⟩ :=
      exists_subpath_P_of_splitList_indices S hs ht hP (Nat.zero_le k_a) hka_m
    have hRa := extend_leg_left_to_t S hs ht hst hP hP_bar hka hkb hkc hab (by omega)
      hka_pred hQa hX_L hQ0_le hQ0_path hVQ0
    have hd_Qb_Q0 : Disjoint V(Q_b) V(Q_0_ka) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hka_m hkb hVQ0 hQb.2.2 (by omega)
    have hd_Qc_Q0 : Disjoint V(Q_c) V(Q_0_ka) :=
      disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hka_m hkc hVQ0 hQc.2.2 (by omega)
    have hd_Ra_Qc : Disjoint V(subgraphUnion S.G Q_a Q_0_ka) V(Q_c) := by
      rw [vertexSet_subgraphUnion]
      exact Disjoint.union_left hd_ac hd_Qc_Q0.symm
    by_cases hmkb : m ≤ k_b
    · obtain ⟨hkb_bar, hRb⟩ :=
        leg_in_W1_isFromToPathWithEnds S hs ht hst hP hP_bar hkb hmkb hQb
      have hd_Ra_Qb : Disjoint V(subgraphUnion S.G Q_a Q_0_ka) V(Q_b) := by
        rw [vertexSet_subgraphUnion]
        exact Disjoint.union_left hd_ab hd_Qb_Q0.symm
      exact ⟨t, ht, _, hkb_bar, _, hkc_bar,
        redirectsTo_of_three_disjoint_paths hsa hsb hsc ht hkb_bar hkc_bar
          hsab hsac hsbc hRa hRb hRc hd_Ra_Qb hd_Ra_Qc hd_bc⟩
    · have hkb_pred : k_b ≤ m - 1 := by omega
      have hpred : m - 1 < m := by omega
      obtain ⟨Q_kb_m, hQbm_le, hQbm_path, hVQbm⟩ :=
        exists_subpath_P_of_splitList_indices S hs ht hP hkb_pred hpred
      have hRb := extend_leg_right_to_s S hs ht hst hP hP_bar hka hkb hkc hab hkb_pred
        hQb hX_L hmkc hQbm_le hQbm_path hVQbm
      have hd_Qa_Qbm : Disjoint V(Q_a) V(Q_kb_m) :=
        disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hpred hka hVQbm hQa.2.2
          (by omega)
      have hd_Qc_Qbm : Disjoint V(Q_c) V(Q_kb_m) :=
        disjoint_subpath_P_of_inter_singleton S hs ht hst hP hP_bar hpred hkc hVQbm hQc.2.2
          (by omega)
      have hd_Q0_Qbm : Disjoint V(Q_0_ka) V(Q_kb_m) :=
        disjoint_subpath_P_subpath_P S hs ht hst hP hP_bar hpred hab hVQ0 hVQbm
      have hd_Ra_Rb :
          Disjoint V(subgraphUnion S.G Q_a Q_0_ka) V(subgraphUnion S.G Q_b Q_kb_m) := by
        rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
        exact Disjoint.union_left (Disjoint.union_right hd_ab hd_Qa_Qbm)
          (Disjoint.union_right hd_Qb_Q0.symm hd_Q0_Qbm)
      have hd_Rb_Qc : Disjoint V(subgraphUnion S.G Q_b Q_kb_m) V(Q_c) := by
        rw [vertexSet_subgraphUnion]
        exact Disjoint.union_left hd_bc hd_Qc_Qbm.symm
      exact ⟨t, ht, s, hs, _, hkc_bar,
        redirectsTo_of_three_disjoint_paths hsa hsb hsc ht hs hkc_bar
          hsab hsac hsbc hRa hRb hRc hd_Ra_Rb hd_Ra_Qc hd_Rb_Qc⟩
  · -- `m - 1 ≤ k_a < k_b < k_c`, so `m ≤ k_b` and either `k_a = m - 1` (`L[k_a] = s`) or `m ≤ k_a`.
    have hmkb : m ≤ k_b := by omega
    obtain ⟨hkb_bar, hRb⟩ :=
      leg_in_W1_isFromToPathWithEnds S hs ht hst hP hP_bar hkb hmkb hQb
    have hka_bar_and_Ra :
        (splitList S hs ht hP)[k_a]'hka ∈ S.Ω.bar ∧
        IsFromToPathWithEnds S.G Q_a X S.Ω.bar s_a ((splitList S hs ht hP)[k_a]'hka) := by
      by_cases hmka : m ≤ k_a
      · exact leg_in_W1_isFromToPathWithEnds S hs ht hst hP hP_bar hka hmka hQa
      · have hka_eq : k_a = m - 1 := by omega
        have hLka_s : (splitList S hs ht hP)[k_a]'hka = s := by
          subst hka_eq
          exact getElem_splitList_pred S hs ht hP
        have hka_bar : (splitList S hs ht hP)[k_a]'hka ∈ S.Ω.bar := by
          rw [hLka_s]
          exact hs
        refine ⟨hka_bar, hQa.1.mono (splitGraph_le S P s t), hQa.2.1, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hxQa, hx_bar⟩ => ?_, fun h => h ▸ ⟨hQa.1.right_mem, hka_bar⟩⟩
        have hxG₁ : x ∈ V(splitGraph S P s t) := hQa.1.le.vertexSet_mono hxQa
        have hxL : x ∈ {y | y ∈ splitList S hs ht hP} :=
          vertexSet_splitGraph_inter_bar_subset_splitList S hs ht hst hP ⟨hxG₁, hx_bar⟩
        have hx_in : x ∈ V(Q_a) ∩ {y | y ∈ splitList S hs ht hP} := ⟨hxQa, hxL⟩
        rwa [hQa.2.2, mem_singleton_iff] at hx_in
    exact ⟨_, hka_bar_and_Ra.1, _, hkb_bar, _, hkc_bar,
      redirectsTo_of_three_disjoint_paths hsa hsb hsc hka_bar_and_Ra.1 hkb_bar hkc_bar
        hsab hsac hsbc hka_bar_and_Ra.2 hRb hRc hd_ab hd_ac hd_bc⟩

theorem redirectsTo_bar_of_one_leg_in_W1 (S : Society α β) {P Q_a Q_b Q_c : Graph α β}
    {s t s_a s_b s_c : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {X : Set α} (hsa : s_a ∈ X) (hsb : s_b ∈ X) (hsc : s_c ∈ X)
    (hsab : s_a ≠ s_b) (hsac : s_a ≠ s_c) (hsbc : s_b ≠ s_c)
    {k_a k_b k_c : ℕ}
    (hka : k_a < (splitList S hs ht hP).length)
    (hkb : k_b < (splitList S hs ht hP).length)
    (hkc : k_c < (splitList S hs ht hP).length)
    (hmkc : (pathWalkTS hP).support.length ≤ k_c)
    (hQa : IsFromToPathWithEnds (splitGraph S P s t) Q_a X
      {x | x ∈ splitList S hs ht hP} s_a ((splitList S hs ht hP)[k_a]'hka))
    (hQb : IsFromToPathWithEnds (splitGraph S P s t) Q_b X
      {x | x ∈ splitList S hs ht hP} s_b ((splitList S hs ht hP)[k_b]'hkb))
    (hQc : IsFromToPathWithEnds (splitGraph S P s t) Q_c X
      {x | x ∈ splitList S hs ht hP} s_c ((splitList S hs ht hP)[k_c]'hkc))
    (hd_ab : Disjoint V(Q_a) V(Q_b))
    (hd_ac : Disjoint V(Q_a) V(Q_c))
    (hd_bc : Disjoint V(Q_b) V(Q_c))
    (hX_L : X ∩ {x | x ∈ splitList S hs ht hP} ⊆
      {(splitList S hs ht hP)[k_a]'hka, (splitList S hs ht hP)[k_b]'hkb,
       (splitList S hs ht hP)[k_c]'hkc}) :
    ∃ t₁' ∈ S.Ω.bar, ∃ t₂' ∈ S.Ω.bar, ∃ t₃' ∈ S.Ω.bar,
      RedirectsTo S.G X S.Ω.bar {s_a, s_b, s_c} {t₁', t₂', t₃'} := by
  have hkab_ne : k_a ≠ k_b := by
    intro h
    subst h
    exact disjoint_left.mp hd_ab hQa.1.right_mem hQb.1.right_mem
  rcases lt_or_gt_of_ne hkab_ne with hab | hba
  · exact redirectsTo_bar_of_sorted_legs S hs ht hst hP hP_bar hsa hsb hsc hsab hsac hsbc
      hka hkb hkc hab hmkc hQa hQb hQc hd_ab hd_ac hd_bc hX_L
  · have hX_L' : X ∩ {x | x ∈ splitList S hs ht hP} ⊆
        {(splitList S hs ht hP)[k_b]'hkb, (splitList S hs ht hP)[k_a]'hka,
         (splitList S hs ht hP)[k_c]'hkc} := by
      intro x hx
      rcases hX_L hx with rfl | rfl | rfl <;> simp
    obtain ⟨t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩ :=
      redirectsTo_bar_of_sorted_legs S hs ht hst hP hP_bar hsb hsa hsc hsab.symm hsbc hsac
        hkb hka hkc hba hmkc hQb hQa hQc hd_ab.symm hd_bc hd_ac hX_L'
    have hset_eq : ({s_b, s_a, s_c} : Set α) = {s_a, s_b, s_c} := by
      ext x; simp [or_left_comm]
    rw [hset_eq] at hred
    exact ⟨t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩

/-- **Graph Minors IX, (2.4)** (page 46):
"Suppose that $\{P_1, P_2, P_3\}$ is a tripod in $(G_1, \Omega_1)$... Thus $(G_1, \Omega_1)$ has no
tripod." -/
theorem lemma_2_4_no_tripod (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t) (hP_ind : P ≤i S.G)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    (hcatch : Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)))
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    ¬ ∃ T₁ T₂ T₃ : Graph α β,
      (splitSociety S hs ht hst hP hP_bar hnocross).IsTripod T₁ T₂ T₃ := by
  classical
  let S₁ := splitSociety S hs ht hst hP hP_bar hnocross
  let L := splitList S hs ht hP
  rintro ⟨T₁, T₂, T₃, htripod⟩
  have hnocross₁ : ¬ ∃ Q₁ Q₂ : Graph α β, S₁.IsCross Q₁ Q₂ :=
    lemma_2_4_no_cross S hs ht hst hP hP_ind hP_bar hcatch hnocross hnotripod
  obtain ⟨A₁, A₂, hsep_int, hT_le_A₁⟩ :=
    (theorem_2_3_proof S₁ htripod).resolve_left hnocross₁
  rcases htripod with ⟨u, v, huv, hT₁, hT₂, hT₃, hinter_12, hinter_13, hinter_23,
    s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁₀, _, t₂₀, _, t₃₀, _, hred₃⟩
  let X : Set α := V(T₁) ∪ V(T₂) ∪ V(T₃)
  have hX_A₁ : X ⊆ V(A₁) := by
    have hV := hT_le_A₁.vertexSet_mono
    rwa [vertexSet_subgraphUnion, vertexSet_subgraphUnion] at hV
  have hs12 : s₁ ≠ s₂ := by
    intro h
    have : s₁ ∈ V(T₁) ∩ V(T₂) := ⟨hs₁.1, h ▸ hs₂.1⟩
    rw [hinter_12] at this
    exact hs₁.2 this
  have hs13 : s₁ ≠ s₃ := by
    intro h
    have : s₁ ∈ V(T₁) ∩ V(T₃) := ⟨hs₁.1, h ▸ hs₃.1⟩
    rw [hinter_13] at this
    exact hs₁.2 this
  have hs23 : s₂ ≠ s₃ := by
    intro h
    have : s₂ ∈ V(T₂) ∩ V(T₃) := ⟨hs₂.1, h ▸ hs₃.1⟩
    rw [hinter_23] at this
    exact hs₂.2 this
  have hcard_s : ({s₁, s₂, s₃} : Set α).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hs12, hs13]) ((finite_singleton s₃).insert s₂),
      ncard_insert_of_notMem (by simp [hs23]) (finite_singleton s₃), ncard_singleton]
  have hX'_fin : ({s₁, s₂, s₃} : Set α).Finite :=
    ((finite_singleton s₃).insert s₂).insert s₁
  have hY'_fin : ({t₁₀, t₂₀, t₃₀} : Set α).Finite :=
    ((finite_singleton t₃₀).insert t₂₀).insert t₁₀
  obtain ⟨Q_fam, x_fn, y_fn, hdisjQ, hQ_fam, hx_range, _⟩ :=
    exists_indexed_of_redirectsTo hX'_fin hY'_fin hred₃ hcard_s
  obtain ⟨hx_inj, _, _, _, _⟩ := redirectsTo_of_disjoint_fromToPaths hdisjQ hQ_fam
  obtain ⟨i₁, hi₁⟩ : s₁ ∈ range x_fn := hx_range ▸ by simp
  obtain ⟨i₂, hi₂⟩ : s₂ ∈ range x_fn := hx_range ▸ by simp
  obtain ⟨i₃, hi₃⟩ : s₃ ∈ range x_fn := hx_range ▸ by simp
  have hi12 : i₁ ≠ i₂ := fun h => hs12 (hi₁ ▸ hi₂ ▸ congrArg x_fn h)
  have hi13 : i₁ ≠ i₃ := fun h => hs13 (hi₁ ▸ hi₃ ▸ congrArg x_fn h)
  have hi23 : i₂ ≠ i₃ := fun h => hs23 (hi₂ ▸ hi₃ ▸ congrArg x_fn h)
  let Q₁ := Q_fam i₁
  let Q₂ := Q_fam i₂
  let Q₃ := Q_fam i₃
  have hbar₁_eq : S₁.Ω.bar = {x | x ∈ L} := by
    change (splitCyclicPerm S hs ht hst hP hP_bar).bar = {x | x ∈ L}
    rw [splitCyclicPerm, CyclicPerm.ofNodupList_bar]
  have hQ₁ : IsFromToPathWithEnds (splitGraph S P s t) Q₁ X {x | x ∈ L} s₁ (y_fn i₁) := by
    have h := hi₁ ▸ hQ_fam i₁
    rwa [hbar₁_eq] at h
  have hQ₂ : IsFromToPathWithEnds (splitGraph S P s t) Q₂ X {x | x ∈ L} s₂ (y_fn i₂) := by
    have h := hi₂ ▸ hQ_fam i₂
    rwa [hbar₁_eq] at h
  have hQ₃ : IsFromToPathWithEnds (splitGraph S P s t) Q₃ X {x | x ∈ L} s₃ (y_fn i₃) := by
    have h := hi₃ ▸ hQ_fam i₃
    rwa [hbar₁_eq] at h
  have hd12 : Disjoint V(Q₁) V(Q₂) := hdisjQ hi12
  have hd13 : Disjoint V(Q₁) V(Q₃) := hdisjQ hi13
  have hd23 : Disjoint V(Q₂) V(Q₃) := hdisjQ hi23
  obtain ⟨k₁, hk₁, hy₁⟩ := List.mem_iff_getElem.mp hQ₁.right_mem_Y
  obtain ⟨k₂, hk₂, hy₂⟩ := List.mem_iff_getElem.mp hQ₂.right_mem_Y
  obtain ⟨k₃, hk₃, hy₃⟩ := List.mem_iff_getElem.mp hQ₃.right_mem_Y
  have hQ₁' : IsFromToPathWithEnds (splitGraph S P s t) Q₁ X {x | x ∈ L} s₁ (L[k₁]'hk₁) :=
    hy₁ ▸ hQ₁
  have hQ₂' : IsFromToPathWithEnds (splitGraph S P s t) Q₂ X {x | x ∈ L} s₂ (L[k₂]'hk₂) :=
    hy₂ ▸ hQ₂
  have hQ₃' : IsFromToPathWithEnds (splitGraph S P s t) Q₃ X {x | x ∈ L} s₃ (L[k₃]'hk₃) :=
    hy₃ ▸ hQ₃
  -- Use the internal 3-separation `(A₁, A₂)` to find a path `P_W'` in `H₁` from `V(Q₁) ∪ V(Q₂) ∪
  -- V(Q₃)` to `W₁`.
  have hsep_G₁ : IsGraphSeparation (splitGraph S P s t) A₁ A₂ := hsep_int.1.1.1
  have hL_A₂ : {x | x ∈ L} ⊆ V(A₂) := hbar₁_eq ▸ hsep_int.1.1.2
  have hfin_A₂ : V(A₂).Finite := S₁.finite_V.subset hsep_G₁.2.1.vertexSet_mono
  have hS_and_XL := sep_subset_and_inter_subset_of_three_legs hsep_G₁ hfin_A₂ hX_A₁ hL_A₂
    hsep_int.1.2.1 hQ₁' hQ₂' hQ₃' hd12 hd13 hd23
  have hex_u₀ : ∃ u₀ ∈ V(splitGraph S P s t), u₀ ∉ V(A₂) := by
    by_contra! hsub
    have heq : V(A₂) = V(S₁.G) := Subset.antisymm hsep_G₁.2.1.vertexSet_mono hsub
    exact hsep_int.1.2.2 heq
  obtain ⟨u₀, hu₀G₁, hu₀_not_A₂⟩ := hex_u₀
  have hu₀A₁ : u₀ ∈ V(A₁) := by
    have hu₀_union : u₀ ∈ V(A₁) ∪ V(A₂) := hsep_G₁.2.2.1 ▸ hu₀G₁
    exact hu₀_union.resolve_right hu₀_not_A₂
  have hu₀H₁ : u₀ ∈ V(splitSide S.G P (S.Ω.interval s t)) := by
    rw [vertexSet_splitGraph_eq_union S hs ht hst hP hcatch hnocross] at hu₀G₁
    refine hu₀G₁.resolve_left fun hu₀P => hu₀_not_A₂ (hL_A₂ ?_)
    change u₀ ∈ splitList S hs ht hP
    rw [splitList, List.mem_append]
    left
    rwa [vertexSet_eq_support_pathWalkTS hP, mem_ofPred_eq] at hu₀P
  obtain ⟨v_A, hv_A, k, hk, P_W, _, hmk, _, hPW_ft, hPW_L, _⟩ :=
    exists_fromToPath_in_splitSide S hs ht hst hP hnocross hu₀A₁ hu₀H₁
  have hv_A_S : v_A ∈ V(A₁) ∩ V(A₂) := by
    obtain ⟨v', hv'PW, hv'S⟩ := exists_mem_inter_of_isGraphSeparation_of_path hsep_G₁ hPW_ft.1
      hv_A (hL_A₂ (List.getElem_mem hk))
    have hv'_in : v' ∈ V(P_W) ∩ V(A₁) := ⟨hv'PW, hv'S.1⟩
    rw [hPW_ft.2.1, mem_singleton_iff] at hv'_in
    exact hv'_in ▸ hv'S
  have hv_A_Q : v_A ∈ V(Q₁) ∪ V(Q₂) ∪ V(Q₃) := hS_and_XL.1 hv_A_S
  obtain ⟨z, hzQ, w₁', hw₁'L, P_W', hPW'_le, hPW'_ft⟩ :=
    hPW_ft.1.exists_isFromToPathWithEnds (X := V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) (Y := {x | x ∈ L})
      hv_A_Q (List.getElem_mem hk)
  have hw₁'_eq : w₁' = L[k]'hk := by
    have : w₁' ∈ V(P_W) ∩ {x | x ∈ L} := ⟨hPW'_le.vertexSet_mono hPW'_ft.1.right_mem, hw₁'L⟩
    rwa [hPW_L, mem_singleton_iff] at this
  subst hw₁'_eq
  have hPW'_X : V(P_W') ∩ X ⊆ {z} := by
    rintro x ⟨hxPW', hxX⟩
    have hx_vA : x ∈ V(P_W) ∩ V(A₁) := ⟨hPW'_le.vertexSet_mono hxPW', hX_A₁ hxX⟩
    rw [hPW_ft.2.1, mem_singleton_iff] at hx_vA
    subst hx_vA
    have hv_in : x ∈ V(P_W') ∩ (V(Q₁) ∪ V(Q₂) ∪ V(Q₃)) := ⟨hxPW', hv_A_Q⟩
    rwa [hPW'_ft.2.1, mem_singleton_iff] at hv_in
  have hs₁X : s₁ ∈ X := Or.inl (Or.inl hs₁.1)
  have hs₂X : s₂ ∈ X := Or.inl (Or.inr hs₂.1)
  have hs₃X : s₃ ∈ X := Or.inr hs₃.1
  have hT₁G : IsGraphPathWithEnds S.G T₁ u v := hT₁.mono (splitGraph_le S P s t)
  have hT₂G : IsGraphPathWithEnds S.G T₂ u v := hT₂.mono (splitGraph_le S P s t)
  have hT₃G : IsGraphPathWithEnds S.G T₃ u v := hT₃.mono (splitGraph_le S P s t)
  rcases hzQ with (hzQ₁ | hzQ₂) | hzQ₃
  · obtain ⟨hQ₁_new, hd_12_new, hd_13_new⟩ :=
      replace_leg_by_path hQ₁' hd12 hd13 hzQ₁ hPW'_ft.1 hPW'_ft.2.1 hPW'_X hPW'_ft.2.2
    have ⟨_, hX_L_new⟩ := sep_subset_and_inter_subset_of_three_legs hsep_G₁ hfin_A₂ hX_A₁ hL_A₂
      hsep_int.1.2.1 hQ₂' hQ₃' hQ₁_new hd23 hd_12_new.symm hd_13_new.symm
    obtain ⟨t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩ :=
      redirectsTo_bar_of_one_leg_in_W1 S hs ht hst hP hP_bar hs₂X hs₃X hs₁X
        hs23 hs12.symm hs13.symm hk₂ hk₃ hk hmk hQ₂' hQ₃' hQ₁_new
        hd23 hd_12_new.symm hd_13_new.symm hX_L_new
    have hset_eq : ({s₂, s₃, s₁} : Set α) = {s₁, s₂, s₃} := by
      ext x; simp [or_comm, or_left_comm]
    rw [hset_eq] at hred
    exact hnotripod ⟨T₁, T₂, T₃, u, v, huv, hT₁G, hT₂G, hT₃G,
      hinter_12, hinter_13, hinter_23, s₁, hs₁, s₂, hs₂, s₃, hs₃,
      t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩
  · have hPW'_Q2 : V(P_W') ∩ (V(Q₂) ∪ V(Q₁) ∪ V(Q₃)) = {z} := by
      rw [union_comm V(Q₂) V(Q₁)]
      exact hPW'_ft.2.1
    obtain ⟨hQ₂_new, hd_21_new, hd_23_new⟩ :=
      replace_leg_by_path hQ₂' hd12.symm hd23 hzQ₂ hPW'_ft.1 hPW'_Q2 hPW'_X hPW'_ft.2.2
    have ⟨_, hX_L_new⟩ := sep_subset_and_inter_subset_of_three_legs hsep_G₁ hfin_A₂ hX_A₁ hL_A₂
      hsep_int.1.2.1 hQ₁' hQ₃' hQ₂_new hd13 hd_21_new.symm hd_23_new.symm
    obtain ⟨t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩ :=
      redirectsTo_bar_of_one_leg_in_W1 S hs ht hst hP hP_bar hs₁X hs₃X hs₂X
        hs13 hs12 hs23.symm hk₁ hk₃ hk hmk hQ₁' hQ₃' hQ₂_new
        hd13 hd_21_new.symm hd_23_new.symm hX_L_new
    have hset_eq : ({s₁, s₃, s₂} : Set α) = {s₁, s₂, s₃} := by
      ext x; simp [or_comm]
    rw [hset_eq] at hred
    exact hnotripod ⟨T₁, T₂, T₃, u, v, huv, hT₁G, hT₂G, hT₃G,
      hinter_12, hinter_13, hinter_23, s₁, hs₁, s₂, hs₂, s₃, hs₃,
      t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩
  · have hPW'_Q3 : V(P_W') ∩ (V(Q₃) ∪ V(Q₁) ∪ V(Q₂)) = {z} := by
      have hunion_eq : V(Q₃) ∪ V(Q₁) ∪ V(Q₂) = V(Q₁) ∪ V(Q₂) ∪ V(Q₃) := by
        ext x; simp [mem_union, or_comm, or_left_comm, or_assoc]
      rw [hunion_eq]
      exact hPW'_ft.2.1
    obtain ⟨hQ₃_new, hd_31_new, hd_32_new⟩ :=
      replace_leg_by_path hQ₃' hd13.symm hd23.symm hzQ₃ hPW'_ft.1 hPW'_Q3 hPW'_X hPW'_ft.2.2
    have ⟨_, hX_L_new⟩ := sep_subset_and_inter_subset_of_three_legs hsep_G₁ hfin_A₂ hX_A₁ hL_A₂
      hsep_int.1.2.1 hQ₁' hQ₂' hQ₃_new hd12 hd_31_new.symm hd_32_new.symm
    obtain ⟨t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩ :=
      redirectsTo_bar_of_one_leg_in_W1 S hs ht hst hP hP_bar hs₁X hs₂X hs₃X
        hs12 hs13 hs23 hk₁ hk₂ hk hmk hQ₁' hQ₂' hQ₃_new
        hd12 hd_31_new.symm hd_32_new.symm hX_L_new
    exact hnotripod ⟨T₁, T₂, T₃, u, v, huv, hT₁G, hT₂G, hT₃G,
      hinter_12, hinter_13, hinter_23, s₁, hs₁, s₂, hs₂, s₃, hs₃,
      t₁', ht₁', t₂', ht₂', t₃', ht₃', hred⟩

/-! ## Applying `(2.1)` and the Induction on `|E(G)|` for `(2.4)` -/

/-- In a society `S` whose graph `S.G` is connected and has `2 ≤ S.Ω.bar.ncard`, there exist
distinct `s, t ∈ S.Ω.bar` and an `(s, t)`-path `Q₀` in `S.G` avoiding `S.Ω.bar \ {s, t}`. -/
theorem exists_path_avoiding_bar_diff (S : Society α β)
    (hconn_G : IsGraphConnected S.G) (hbar2 : 2 ≤ S.Ω.bar.ncard) :
    ∃ s ∈ S.Ω.bar, ∃ t ∈ S.Ω.bar, s ≠ t ∧
      ∃ Q₀ : Graph α β, IsGraphPathWithEnds S.G Q₀ s t ∧ Avoids Q₀ (S.Ω.bar \ {s, t}) := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (by omega : S.Ω.bar.ncard ≠ 0)
  obtain ⟨t₀, ht₀, hst₀⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < S.Ω.bar.ncard) s
  have hst₀' : s ≠ t₀ := hst₀.symm
  obtain ⟨W₀⟩ := hconn_G.2 s (S.bar_subset hs) t₀ (S.bar_subset ht₀)
  obtain ⟨W, hW_simple, _, _⟩ := exists_isSimple_subwalk W₀
  cases W with
  | nil _ => exact (hst₀' rfl).elim
  | @cons s w t₀ e hlink W' =>
    have hnd : (s :: W'.support).Nodup := hW_simple
    obtain ⟨hs_not_W', hW'_simple⟩ := List.nodup_cons.mp hnd
    have ht₀_bar_diff : t₀ ∈ S.Ω.bar \ {s} := ⟨ht₀, fun h => hst₀ (mem_singleton_iff.mp h)⟩
    obtain ⟨w', hw'w, t, ht_diff, Q', _, hVQ'_sub, hQ'_ft⟩ :=
      exists_isFromToPathWithEnds_of_walk W' (X := {w}) (Y := S.Ω.bar \ {s}) rfl ht₀_bar_diff
    rw [mem_singleton_iff] at hw'w
    subst hw'w
    have hs_not_Q' : s ∉ V(Q') := fun hsQ' => hs_not_W' (hVQ'_sub hsQ')
    let W_sw : GraphWalk S.G s w' := .cons hlink (.nil hlink.right_mem)
    have hsw_ne : s ≠ w' := fun h => hs_not_W' (h ▸ W'.start_mem_support)
    have hW_sw_simple : W_sw.IsSimple := by simp [GraphWalk.IsSimple, W_sw, hsw_ne]
    have hP_sw : IsGraphPathWithEnds S.G (walkSubgraph W_sw) s w' :=
      isGraphPathWithEnds_walkSubgraph hW_sw_simple
    have hsw_Q' : V(walkSubgraph W_sw) ∩ V(Q') = {w'} := by
      ext x
      simp only [vertexSet_walkSubgraph, W_sw, GraphWalk.support_cons, GraphWalk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff, mem_ofPred_eq,
        mem_singleton_iff]
      refine ⟨fun ⟨hx_sw, hxQ'⟩ => hx_sw.resolve_left fun hxs => hs_not_Q' (hxs ▸ hxQ'), ?_⟩
      rintro rfl
      exact ⟨Or.inr rfl, hQ'_ft.1.left_mem⟩
    let Q₀ := subgraphUnion S.G (walkSubgraph W_sw) Q'
    have hQ₀_path : IsGraphPathWithEnds S.G Q₀ s t :=
      hP_sw.subgraphUnion hQ'_ft.1 hsw_Q'
    refine ⟨s, hs, t, ht_diff.1, Ne.symm ht_diff.2, Q₀, hQ₀_path, ?_⟩
    rw [Avoids, disjoint_left]
    rintro x ⟨hx_bar, hx_ne⟩ hxQ₀
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_ne
    rw [vertexSet_subgraphUnion] at hxQ₀
    rcases hxQ₀ with hx_sw | hxQ'
    · simp only [vertexSet_walkSubgraph, W_sw, GraphWalk.support_cons, GraphWalk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq] at hx_sw
      rcases hx_sw with rfl | rfl
      · exact hx_ne.1 rfl
      · have hw_in : x ∈ V(Q') ∩ (S.Ω.bar \ {s}) := ⟨hQ'_ft.1.left_mem, hx_bar, hx_ne.1⟩
        rw [hQ'_ft.2.2, mem_singleton_iff] at hw_in
        exact hx_ne.2 hw_in
    · have hx_in : x ∈ V(Q') ∩ (S.Ω.bar \ {s}) := ⟨hxQ', hx_bar, hx_ne.1⟩
      rw [hQ'_ft.2.2, mem_singleton_iff] at hx_in
      exact hx_ne.2 hx_in

/-- **Graph Minors IX, (2.4)** (page 45):
"We may choose distinct $s, t \in \bar{\Omega}$ such that there is a path between $s$ and $t$
avoiding $Z$, where $Z = \bar{\Omega} - \{s, t\}$. We apply (2.1), and deduce that there is a path
$P$ joining $s$ and $t$ such that $P$ is an induced subgraph of $G$ and $Z$ catches
$G \setminus V(P)$. In particular, no internal vertex of $P$ is in $\bar{\Omega}$." -/
theorem exists_induced_catches_path_of_three_connected (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hconn_G : IsGraphConnected S.G)
    (hG_loopless : ∀ x : α, ¬ S.G.Adj x x)
    (hG_simple : ∀ e₁ e₂ x y, S.G.IsLink e₁ x y → S.G.IsLink e₂ x y → e₁ = e₂)
    (hbar3 : 3 ≤ S.Ω.bar.ncard) :
    ∃ s ∈ S.Ω.bar, ∃ t ∈ S.Ω.bar, s ≠ t ∧
      ∃ P : Graph α β,
        IsGraphPathWithEnds S.G P s t ∧
        P ≤i S.G ∧
        Disjoint (V(P) \ {s, t}) S.Ω.bar ∧
        Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)) := by
  classical
  obtain ⟨s, hs, t, ht, hst, Q₀, hQ₀, hQ₀_av⟩ :=
    exists_path_avoiding_bar_diff S hconn_G (by omega)
  let Z := S.Ω.bar \ {s, t}
  have hZ_sub : Z ⊆ V(S.G) := sdiff_subset.trans S.bar_subset
  let Good (H : Graph α β) : Prop :=
    H ≤ S.G ∧ Catches Z H ∧ ∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H)
  have hGood₀ : Good (S.G.induce Z) := by
    refine ⟨S.G.induce_le hZ_sub, ⟨subset_rfl, fun C hC => ?_⟩, Q₀, hQ₀, hQ₀_av⟩
    obtain ⟨v, hvC⟩ := hC.2.1.1
    exact ⟨v, hC.1.vertexSet_mono hvC, hvC⟩
  have hex_max : ∀ (n : ℕ) {H : Graph α β}, Good H →
      (V(S.G).ncard + E(S.G).ncard) - (V(H).ncard + E(H).ncard) = n →
      ∃ H_m : Graph α β, Good H_m ∧
        ∀ H' : Graph α β, H_m ≤ H' → H' ≤ S.G → Catches Z H' →
          (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H')) → H' = H_m := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hGood hmeas
      by_cases hmax : ∀ H' : Graph α β, H ≤ H' → H' ≤ S.G → Catches Z H' →
          (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H')) → H' = H
      · exact ⟨H, hGood, hmax⟩
      · push Not at hmax
        obtain ⟨H', hHH', hH'G, hZ', hQ', hne⟩ := hmax
        have hV_le : V(H).ncard ≤ V(H').ncard :=
          ncard_le_ncard hHH'.vertexSet_mono (S.finite_V.subset hH'G.vertexSet_mono)
        have hE_le : E(H).ncard ≤ E(H').ncard :=
          ncard_le_ncard hHH'.edgeSet_mono (S.finite_E.subset hH'G.edgeSet_mono)
        have hV_top : V(H').ncard ≤ V(S.G).ncard :=
          ncard_le_ncard hH'G.vertexSet_mono S.finite_V
        have hE_top : E(H').ncard ≤ E(S.G).ncard :=
          ncard_le_ncard hH'G.edgeSet_mono S.finite_E
        have hlt_sum : V(H).ncard + E(H).ncard < V(H').ncard + E(H').ncard := by
          by_cases hV_eq : V(H) = V(H')
          · have hE_ne : E(H) ≠ E(H') := fun hE_eq =>
              hne ((Compatible.of_le_le le_rfl hHH').ext hV_eq.symm hE_eq.symm)
            have hE_lt : E(H).ncard < E(H').ncard :=
              ncard_lt_ncard ⟨hHH'.edgeSet_mono, fun h =>
                  hE_ne (Subset.antisymm hHH'.edgeSet_mono h)⟩
                (S.finite_E.subset hH'G.edgeSet_mono)
            omega
          · have hV_lt : V(H).ncard < V(H').ncard :=
              ncard_lt_ncard ⟨hHH'.vertexSet_mono, fun h =>
                  hV_eq (Subset.antisymm hHH'.vertexSet_mono h)⟩
                (S.finite_V.subset hH'G.vertexSet_mono)
            omega
        exact ih ((V(S.G).ncard + E(S.G).ncard) - (V(H').ncard + E(H').ncard))
          (by omega) ⟨hH'G, hZ', hQ'⟩ rfl
  obtain ⟨H, ⟨hHG, hZH, P, hP, hP_av⟩, hmax⟩ := hex_max _ hGood₀ rfl
  have hPK : IsGraphPathWithEnds (deleteVertices S.G V(H)) P s t :=
    hP.in_deleteVertices hP_av
  rcases theorem_2_1_proof hG_loopless hG_simple hst hHG hZH hmax hPK with hP_eq | hsep2
  · have hP_ind : P ≤i S.G := by
      rw [hP_eq]
      exact ⟨deleteVertices_le S.G V(H), fun e x y hxy hx hy =>
        (deleteVertices_isLink S.G V(H)).mpr ⟨hxy, hx.2, hy.2⟩⟩
    have hVP : V(P) = V(S.G) \ V(H) := by rw [hP_eq]; rfl
    have hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar := by
      rw [disjoint_left]
      rintro x ⟨hxP, hx_st⟩ hx_bar
      have hxZ : x ∈ Z := ⟨hx_bar, hx_st⟩
      exact disjoint_left.mp hP_av (hZH.1 hxZ) hxP
    have hH_le_delP : H ≤ deleteVertices S.G V(P) :=
      le_deleteVertices hHG (by rw [hVP]; exact disjoint_sdiff_right)
    have hV_delP : V(deleteVertices S.G V(P)) = V(H) := by
      ext x
      simp only [vertexSet_deleteVertices, hVP, mem_sdiff]
      exact ⟨fun ⟨hxG, hx_not⟩ => by_contra fun hxH => hx_not ⟨hxG, hxH⟩,
        fun hxH => ⟨hHG.vertexSet_mono hxH, fun ⟨_, hx_not⟩ => hx_not hxH⟩⟩
    have hcatch_delP : Catches Z (deleteVertices S.G V(P)) := by
      refine ⟨hV_delP.symm ▸ hZH.1, fun C hC => ?_⟩
      obtain ⟨v, hvC⟩ := hC.2.1.1
      have hv_delP : v ∈ V(deleteVertices S.G V(P)) := hC.1.vertexSet_mono hvC
      have hvH : v ∈ V(H) := hV_delP ▸ hv_delP
      obtain ⟨z, hzZ, hzv⟩ := hZH.2 (reachableComponent H v)
          (isGraphComponent_reachableComponent hvH)
      have hC_eq : C = reachableComponent (deleteVertices S.G V(P)) v :=
        isGraphComponent_eq_reachableComponent hC hvC
      refine ⟨z, hzZ, ?_⟩
      rw [hC_eq, vertexSet_reachableComponent]
      rw [vertexSet_reachableComponent] at hzv
      rcases hzv with ⟨hzH, ⟨W⟩⟩
      obtain ⟨W', _, _⟩ := exists_walk_up_of_le hH_le_delP W
      exact ⟨hH_le_delP.vertexSet_mono hzH, ⟨W'⟩⟩
    exact ⟨s, hs, t, ht, hst, P, hP, hP_ind, hP_bar, hcatch_delP⟩
  · obtain ⟨G₁, G₂, hsep, hst_G₁, hcard2, _, _, hHG₁, hVG₁_ne⟩ := hsep2
    have hbar_G₁ : S.Ω.bar ⊆ V(G₁) := by
      intro x hx_bar
      by_cases hx_st : x ∈ ({s, t} : Set α)
      · exact hst_G₁ hx_st
      · exact hHG₁.vertexSet_mono (hZH.1 ⟨hx_bar, hx_st⟩)
    have hsep_S : S.IsKSeparation 2 G₂ G₁ :=
      ⟨⟨IsGraphSeparation.symm hsep, hbar_G₁⟩, by rw [inter_comm, hcard2], hVG₁_ne⟩
    exact (hconn 2 (by omega) G₂ G₁ hsep_S).elim

/-! ## Module 1: Walk Uniqueness on a Path, Simple Reduction, and 3-Connected Base Lemmas -/

/-- Any simple walk `W₂` from `u` to `v` in a graph `P` whose vertices and edges are those of a
simple walk `W₁ : GraphWalk P u v` has the same support as `W₁`. -/
theorem support_eq_of_isSimple_of_subset {P : Graph α β} {u v : α}
    (W₁ W₂ : GraphWalk P u v) (h₁ : W₁.IsSimple) (h₂ : W₂.IsSimple)
    (hE : ∀ e ∈ W₂.edges, e ∈ W₁.edges) :
    W₂.support = W₁.support := by
  induction W₁ with
  | @nil u hu =>
    have hlen : W₂.length = 0 := h₂.length_eq_zero
    cases W₂ with
    | nil _ => rfl
    | cons _ _ => simp at hlen
  | @cons u w v e hlink₁ W₁' ih =>
    have hnd₁ : (u :: W₁'.support).Nodup := h₁
    obtain ⟨hu_not₁, h₁'⟩ := List.nodup_cons.mp hnd₁
    cases W₂ with
    | nil _ =>
      exact (hu_not₁ W₁'.end_mem_support).elim
    | @cons u w' v f hlink₂ W₂' =>
      have hnd₂ : (u :: W₂'.support).Nodup := h₂
      obtain ⟨hu_not₂, h₂'⟩ := List.nodup_cons.mp hnd₂
      have hf_in : f ∈ e :: W₁'.edges := hE f (by simp)
      have hf_eq : f = e := by
        rcases List.mem_cons.mp hf_in with rfl | hf'
        · rfl
        · exfalso
          exact hu_not₁ (W₁'.left_mem_support_of_mem_edges hf' hlink₂)
      have hw'_eq : w' = w := by
        have hlink₂' : P.IsLink e u w' := hf_eq ▸ hlink₂
        rcases hlink₂'.eq_and_eq_or_eq_and_eq hlink₁ with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exact (hu_not₁ W₁'.start_mem_support).elim
      subst hw'_eq
      have hE' : ∀ g ∈ W₂'.edges, g ∈ W₁'.edges := by
        intro g hg
        have hg_in : g ∈ e :: W₁'.edges := hE g (by simp [hg])
        rcases List.mem_cons.mp hg_in with rfl | hg'
        · exfalso
          exact hu_not₂ (W₂'.left_mem_support_of_mem_edges hg hlink₁)
        · exact hg'
      simp [ih W₂' h₁' h₂' hE']

theorem support_pathWalkTS_symm {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) :
    (pathWalkTS hP.symm).support = (pathWalkTS hP).support.reverse := by
  have h₁ : (pathWalkTS hP).reverse.IsSimple := (isSimple_pathWalkTS hP).reverse
  have h₂ : (pathWalkTS hP.symm).IsSimple := isSimple_pathWalkTS hP.symm
  have hE : ∀ e ∈ (pathWalkTS hP.symm).edges, e ∈ (pathWalkTS hP).reverse.edges := by
    intro e he
    rw [GraphWalk.edges_reverse, List.mem_reverse]
    have heP : e ∈ E(P) := by rw [edgeSet_eq_edges_pathWalkTS hP.symm]; exact he
    rwa [edgeSet_eq_edges_pathWalkTS hP] at heP
  rw [← GraphWalk.support_reverse]
  exact support_eq_of_isSimple_of_subset (pathWalkTS hP).reverse (pathWalkTS hP.symm) h₁ h₂ hE

/-- Every edge of a walk `W` links consecutive vertices `W.support[k]` and `W.support[k+1]`. -/
theorem exists_consecutive_of_mem_edges {G : Graph α β} {u v : α}
    (W : GraphWalk G u v) {e : β} (he : e ∈ W.edges) :
    ∃ (k : ℕ) (hk : k + 1 < W.support.length),
      G.IsLink e (W.support[k]'(Nat.lt_trans (Nat.lt_succ_self k) hk)) (W.support[k + 1]'hk) := by
  induction W with
  | nil _ => simp at he
  | @cons u w v f hlink W' ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · refine ⟨0, by cases W' <;> simp, ?_⟩
      have h1 : (u :: W'.support)[1]'(by cases W' <;> simp) = w := by
        cases W' <;> rfl
      simpa [h1] using hlink
    · obtain ⟨k, hk, hlink_k⟩ := ih he'
      refine ⟨k + 1, by simp; omega, ?_⟩
      simpa using hlink_k

/-- If two vertices are adjacent in `P` (`IsGraphPathWithEnds G P s t`), they are consecutive
vertices along `(pathWalkTS hP).support`. -/
theorem exists_support_index_of_adj_pathWalkTS {G P : Graph α β} {s t x y : α}
    (hP : IsGraphPathWithEnds G P s t) (hadj : P.Adj x y) :
    ∃ (k : ℕ) (hk : k + 1 < (pathWalkTS hP).support.length),
      ({x, y} : Set α) =
        {(pathWalkTS hP).support[k]'(Nat.lt_trans (Nat.lt_succ_self k) hk),
         (pathWalkTS hP).support[k + 1]'hk} := by
  obtain ⟨e, hxy⟩ := hadj
  have he : e ∈ (pathWalkTS hP).edges := by
    have heP : e ∈ E(P) := hxy.edge_mem
    rwa [edgeSet_eq_edges_pathWalkTS hP] at heP
  obtain ⟨k, hk, hlink_k⟩ := exists_consecutive_of_mem_edges (pathWalkTS hP) he
  refine ⟨k, hk, ?_⟩
  rcases hxy.eq_and_eq_or_eq_and_eq hlink_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pair_comm _ _

/-- In a 3-connected society `S` with `E(S.G) = ∅`, every vertex of `S.G` is in `S.Ω.bar`. -/
theorem vertexSet_eq_bar_of_edgeSet_eq_empty (S : Society α β)
    (hconn : S.IsKConnected 3) (hE : E(S.G) = ∅) :
    V(S.G) = S.Ω.bar := by
  refine Subset.antisymm (fun v hvG => ?_) S.bar_subset
  by_contra hv_not_bar
  let G₁ := (S.G.induce {v}).restrict ∅
  let G₂ := deleteVertices S.G {v}
  have hG₁_le : G₁ ≤ S.G := restrict_le.trans (S.G.induce_le (singleton_subset_iff.mpr hvG))
  have hG₂_le : G₂ ≤ S.G := deleteVertices_le S.G {v}
  have hV_union : V(G₁) ∪ V(G₂) = V(S.G) := by
    ext x
    simp only [G₁, G₂, vertexSet_restrict, vertexSet_induce, vertexSet_deleteVertices,
      mem_union, mem_singleton_iff, mem_sdiff]
    exact ⟨fun h => h.elim (fun hxv => hxv ▸ hvG) And.left,
      fun hxG => by_cases (fun hxv : x = v => Or.inl hxv) (fun hxv => Or.inr ⟨hxG, hxv⟩)⟩
  have hE_union : E(G₁) ∪ E(G₂) = E(S.G) := by
    refine Subset.antisymm (union_subset hG₁_le.edgeSet_mono hG₂_le.edgeSet_mono) ?_
    rw [hE]
    exact empty_subset _
  have hE_disj : Disjoint E(G₁) E(G₂) := by
    have : E(G₁) = ∅ := by simp [G₁]
    rw [this]
    exact disjoint_bot_left
  have hbar_G₂ : S.Ω.bar ⊆ V(G₂) := by
    intro x hx_bar
    exact ⟨S.bar_subset hx_bar, fun hxv => hv_not_bar (mem_singleton_iff.mp hxv ▸ hx_bar)⟩
  have hinter_empty : V(G₁) ∩ V(G₂) = ∅ := by
    ext x
    simp [G₁, G₂]
  have hcard0 : (V(G₁) ∩ V(G₂)).ncard ≤ 0 := by
    rw [hinter_empty, ncard_empty]
  have hVG₂_ne : V(G₂) ≠ V(S.G) := by
    intro heq
    have hvG₂ : v ∈ V(G₂) := heq.symm ▸ hvG
    exact hvG₂.2 (mem_singleton v)
  have hsep : S.IsKSeparation 0 G₁ G₂ :=
    ⟨⟨⟨hG₁_le, hG₂_le, hV_union, hE_union, hE_disj⟩, hbar_G₂⟩, hcard0, hVG₂_ne⟩
  exact hconn 0 (by omega) G₁ G₂ hsep

/-- In a 3-connected loopless society `S` with `E(S.G).Nonempty`, there exist distinct
`s, t ∈ S.Ω.bar` and an `(s, t)`-path `Q₀` in `S.G` avoiding `S.Ω.bar \ {s, t}`. -/
theorem exists_path_avoiding_bar_diff_of_three_connected (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hG_loopless : ∀ x : α, ¬ S.G.Adj x x)
    (hE : E(S.G).Nonempty) :
    ∃ s ∈ S.Ω.bar, ∃ t ∈ S.Ω.bar, s ≠ t ∧
      ∃ Q₀ : Graph α β, IsGraphPathWithEnds S.G Q₀ s t ∧ Avoids Q₀ (S.Ω.bar \ {s, t}) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨u, v, huv_link⟩ := S.G.exists_isLink_of_mem_edgeSet he₀
  have huv_ne : u ≠ v := fun h => hG_loopless u ⟨e₀, h ▸ huv_link⟩
  let C₀ := reachableComponent S.G u
  have huC₀ : u ∈ V(C₀) := self_mem_reachableComponent huv_link.left_mem
  have hvC₀ : v ∈ V(C₀) := by
    rw [vertexSet_reachableComponent]
    exact ⟨huv_link.right_mem, ⟨.cons huv_link (.nil huv_link.right_mem)⟩⟩
  have hex_walk : ∃ s ∈ S.Ω.bar, ∃ t₀ ∈ S.Ω.bar, s ≠ t₀ ∧ Nonempty (GraphWalk S.G s t₀) := by
    by_cases hsub_bar : V(C₀) ⊆ S.Ω.bar
    · exact ⟨u, hsub_bar huC₀, v, hsub_bar hvC₀, huv_ne,
        ⟨.cons huv_link (.nil huv_link.right_mem)⟩⟩
    · obtain ⟨w₀, hw₀C₀, hw₀_not_bar⟩ := not_subset.mp hsub_bar
      have hcard2 : 2 ≤ (V(C₀) ∩ S.Ω.bar).ncard := by
        by_contra hlt2
        let G₁ := C₀
        let G₂ := (S.G.induce ((V(S.G) \ V(C₀)) ∪ S.Ω.bar)).restrict (E(S.G) \ E(C₀))
        have hC₀_comp : IsGraphComponent C₀ S.G :=
          isGraphComponent_reachableComponent huv_link.left_mem
        have hG₁_le : G₁ ≤ S.G := hC₀_comp.1
        have hG₂_le : G₂ ≤ S.G :=
          restrict_le.trans (S.G.induce_le (union_subset sdiff_subset S.bar_subset))
        have hV_union : V(G₁) ∪ V(G₂) = V(S.G) := by
          ext x
          simp only [G₁, G₂, vertexSet_restrict, vertexSet_induce, mem_union, mem_sdiff]
          exact ⟨fun h => h.elim (fun hx => hG₁_le.vertexSet_mono hx)
              (fun h2 => h2.elim And.left (fun hx => S.bar_subset hx)),
            fun hxG => by_cases (fun hxC : x ∈ V(C₀) => Or.inl hxC)
              (fun hxC => Or.inr (Or.inl ⟨hxG, hxC⟩))⟩
        have hE_G₂ : E(G₂) = E(S.G) \ E(C₀) := by
          unfold G₂
          rw [edgeSet_restrict, inter_eq_right]
          rintro e ⟨heG, he_not_C₀⟩
          obtain ⟨x, y, hxy⟩ := S.G.exists_isLink_of_mem_edgeSet heG
          have hx_not_C₀ : x ∉ V(C₀) := by
            intro hxC₀
            have hC₀_closed : C₀ ≤c S.G := isClosedSubgraph_of_isGraphComponent hC₀_comp
            have hyC₀ : y ∈ V(C₀) := (mem_graphComponent_iff_of_isLink hC₀_comp hxy).mp hxC₀
            have hxy_C₀ : C₀.IsLink e x y :=
              hC₀_closed.isInducedSubgraph.isLink_of_mem_mem hxy hxC₀ hyC₀
            exact he_not_C₀ hxy_C₀.edge_mem
          have hy_not_C₀ : y ∉ V(C₀) := fun hyC₀ =>
            hx_not_C₀ ((mem_graphComponent_iff_of_isLink hC₀_comp hxy).mpr hyC₀)
          exact ⟨x, y, hxy, Or.inl ⟨hxy.left_mem, hx_not_C₀⟩, Or.inl ⟨hxy.right_mem, hy_not_C₀⟩⟩
        have hE_union : E(G₁) ∪ E(G₂) = E(S.G) := by
          rw [hE_G₂]
          ext e
          simp only [mem_union, mem_sdiff]
          exact ⟨fun h => h.elim (fun he => hG₁_le.edgeSet_mono he) And.left,
            fun he => by_cases (fun he1 : e ∈ E(G₁) => Or.inl he1) (fun he1 => Or.inr ⟨he, he1⟩)⟩
        have hE_disj : Disjoint E(G₁) E(G₂) := by
          rw [hE_G₂]
          exact disjoint_sdiff_right
        have hbar_G₂ : S.Ω.bar ⊆ V(G₂) := fun x hx => Or.inr hx
        have hinter_eq : V(G₁) ∩ V(G₂) = V(C₀) ∩ S.Ω.bar := by
          ext x
          simp only [G₁, G₂, vertexSet_restrict, vertexSet_induce, mem_inter_iff, mem_union,
            mem_sdiff]
          exact ⟨fun ⟨hxC, h⟩ => ⟨hxC, h.resolve_left fun ⟨_, hx_not⟩ => hx_not hxC⟩,
            fun ⟨hxC, hx_bar⟩ => ⟨hxC, Or.inr hx_bar⟩⟩
        have hVG₂_ne : V(G₂) ≠ V(S.G) := by
          intro heq
          have hw₀G₂ : w₀ ∈ V(G₂) := heq.symm ▸ hG₁_le.vertexSet_mono hw₀C₀
          rcases hw₀G₂ with ⟨_, hw₀_not⟩ | hw₀_bar
          · exact hw₀_not hw₀C₀
          · exact hw₀_not_bar hw₀_bar
        have hsep : S.IsKSeparation 1 G₁ G₂ :=
          ⟨⟨⟨hG₁_le, hG₂_le, hV_union, hE_union, hE_disj⟩, hbar_G₂⟩,
            by rw [hinter_eq]; omega, hVG₂_ne⟩
        exact hconn 1 (by omega) G₁ G₂ hsep
      obtain ⟨s, hs_in⟩ := nonempty_of_ncard_ne_zero (by omega : (V(C₀) ∩ S.Ω.bar).ncard ≠ 0)
      obtain ⟨t₀, ht₀_in, hst₀⟩ := exists_ne_of_one_lt_ncard
          (by omega : 1 < (V(C₀) ∩ S.Ω.bar).ncard) s
      obtain ⟨W_C₀⟩ := (isGraphConnected_reachableComponent huv_link.left_mem).2 s hs_in.1 t₀
          ht₀_in.1
      obtain ⟨W₀, _, _⟩ := exists_walk_up_of_le (reachableComponent_le S.G u) W_C₀
      exact ⟨s, hs_in.2, t₀, ht₀_in.2, hst₀.symm, ⟨W₀⟩⟩
  obtain ⟨s, hs, t₀, ht₀, hst₀', ⟨W₀⟩⟩ := hex_walk
  have hst₀ : t₀ ≠ s := hst₀'.symm
  obtain ⟨W, hW_simple, _, _⟩ := exists_isSimple_subwalk W₀
  cases W with
  | nil _ => exact (hst₀' rfl).elim
  | @cons s w t₀ e hlink W' =>
    have hnd : (s :: W'.support).Nodup := hW_simple
    obtain ⟨hs_not_W', _⟩ := List.nodup_cons.mp hnd
    have ht₀_bar_diff : t₀ ∈ S.Ω.bar \ {s} := ⟨ht₀, fun h => hst₀ (mem_singleton_iff.mp h)⟩
    obtain ⟨w', hw'w, t, ht_diff, Q', _, hVQ'_sub, hQ'_ft⟩ :=
      exists_isFromToPathWithEnds_of_walk W' (X := {w}) (Y := S.Ω.bar \ {s}) rfl ht₀_bar_diff
    rw [mem_singleton_iff] at hw'w
    subst hw'w
    have hs_not_Q' : s ∉ V(Q') := fun hsQ' => hs_not_W' (hVQ'_sub hsQ')
    let W_sw : GraphWalk S.G s w' := .cons hlink (.nil hlink.right_mem)
    have hsw_ne : s ≠ w' := fun h => hs_not_W' (h ▸ W'.start_mem_support)
    have hW_sw_simple : W_sw.IsSimple := by simp [GraphWalk.IsSimple, W_sw, hsw_ne]
    have hP_sw : IsGraphPathWithEnds S.G (walkSubgraph W_sw) s w' :=
      isGraphPathWithEnds_walkSubgraph hW_sw_simple
    have hsw_Q' : V(walkSubgraph W_sw) ∩ V(Q') = {w'} := by
      ext x
      simp only [vertexSet_walkSubgraph, W_sw, GraphWalk.support_cons, GraphWalk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, mem_inter_iff, mem_ofPred_eq,
        mem_singleton_iff]
      refine ⟨fun ⟨hx_sw, hxQ'⟩ => hx_sw.resolve_left fun hxs => hs_not_Q' (hxs ▸ hxQ'), ?_⟩
      rintro rfl
      exact ⟨Or.inr rfl, hQ'_ft.1.left_mem⟩
    let Q₀ := subgraphUnion S.G (walkSubgraph W_sw) Q'
    have hQ₀_path : IsGraphPathWithEnds S.G Q₀ s t :=
      hP_sw.subgraphUnion hQ'_ft.1 hsw_Q'
    refine ⟨s, hs, t, ht_diff.1, Ne.symm ht_diff.2, Q₀, hQ₀_path, ?_⟩
    rw [Avoids, disjoint_left]
    rintro x ⟨hx_bar, hx_ne⟩ hxQ₀
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_ne
    rw [vertexSet_subgraphUnion] at hxQ₀
    rcases hxQ₀ with hx_sw | hxQ'
    · simp only [vertexSet_walkSubgraph, W_sw, GraphWalk.support_cons, GraphWalk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq] at hx_sw
      rcases hx_sw with rfl | rfl
      · exact hx_ne.1 rfl
      · have hw_in : x ∈ V(Q') ∩ (S.Ω.bar \ {s}) := ⟨hQ'_ft.1.left_mem, hx_bar, hx_ne.1⟩
        rw [hQ'_ft.2.2, mem_singleton_iff] at hw_in
        exact hx_ne.2 hw_in
    · have hx_in : x ∈ V(Q') ∩ (S.Ω.bar \ {s}) := ⟨hxQ', hx_bar, hx_ne.1⟩
      rw [hQ'_ft.2.2, mem_singleton_iff] at hx_in
      exact hx_ne.2 hx_in

theorem exists_induced_catches_path_of_three_connected_nonempty (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hG_loopless : ∀ x : α, ¬ S.G.Adj x x)
    (hG_simple : ∀ e₁ e₂ x y, S.G.IsLink e₁ x y → S.G.IsLink e₂ x y → e₁ = e₂)
    (hE : E(S.G).Nonempty) :
    ∃ s ∈ S.Ω.bar, ∃ t ∈ S.Ω.bar, s ≠ t ∧
      ∃ P : Graph α β,
        IsGraphPathWithEnds S.G P s t ∧
        P ≤i S.G ∧
        Disjoint (V(P) \ {s, t}) S.Ω.bar ∧
        Catches (S.Ω.bar \ {s, t}) (deleteVertices S.G V(P)) := by
  classical
  obtain ⟨s, hs, t, ht, hst, Q₀, hQ₀, hQ₀_av⟩ :=
    exists_path_avoiding_bar_diff_of_three_connected S hconn hG_loopless hE
  let Z := S.Ω.bar \ {s, t}
  have hZ_sub : Z ⊆ V(S.G) := sdiff_subset.trans S.bar_subset
  let Good (H : Graph α β) : Prop :=
    H ≤ S.G ∧ Catches Z H ∧ ∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H)
  have hGood₀ : Good (S.G.induce Z) := by
    refine ⟨S.G.induce_le hZ_sub, ⟨subset_rfl, fun C hC => ?_⟩, Q₀, hQ₀, hQ₀_av⟩
    obtain ⟨v, hvC⟩ := hC.2.1.1
    exact ⟨v, hC.1.vertexSet_mono hvC, hvC⟩
  have hex_max : ∀ (n : ℕ) {H : Graph α β}, Good H →
      (V(S.G).ncard + E(S.G).ncard) - (V(H).ncard + E(H).ncard) = n →
      ∃ H_m : Graph α β, Good H_m ∧
        ∀ H' : Graph α β, H_m ≤ H' → H' ≤ S.G → Catches Z H' →
          (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H')) → H' = H_m := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hGood hmeas
      by_cases hmax : ∀ H' : Graph α β, H ≤ H' → H' ≤ S.G → Catches Z H' →
          (∃ Q : Graph α β, IsGraphPathWithEnds S.G Q s t ∧ Avoids Q V(H')) → H' = H
      · exact ⟨H, hGood, hmax⟩
      · push Not at hmax
        obtain ⟨H', hHH', hH'G, hZ', hQ', hne⟩ := hmax
        have hV_le : V(H).ncard ≤ V(H').ncard :=
          ncard_le_ncard hHH'.vertexSet_mono (S.finite_V.subset hH'G.vertexSet_mono)
        have hE_le : E(H).ncard ≤ E(H').ncard :=
          ncard_le_ncard hHH'.edgeSet_mono (S.finite_E.subset hH'G.edgeSet_mono)
        have hV_top : V(H').ncard ≤ V(S.G).ncard :=
          ncard_le_ncard hH'G.vertexSet_mono S.finite_V
        have hE_top : E(H').ncard ≤ E(S.G).ncard :=
          ncard_le_ncard hH'G.edgeSet_mono S.finite_E
        have hlt_sum : V(H).ncard + E(H).ncard < V(H').ncard + E(H').ncard := by
          by_cases hV_eq : V(H) = V(H')
          · have hE_ne : E(H) ≠ E(H') := fun hE_eq =>
              hne ((Compatible.of_le_le le_rfl hHH').ext hV_eq.symm hE_eq.symm)
            have hE_lt : E(H).ncard < E(H').ncard :=
              ncard_lt_ncard ⟨hHH'.edgeSet_mono, fun h =>
                  hE_ne (Subset.antisymm hHH'.edgeSet_mono h)⟩
                (S.finite_E.subset hH'G.edgeSet_mono)
            omega
          · have hV_lt : V(H).ncard < V(H').ncard :=
              ncard_lt_ncard ⟨hHH'.vertexSet_mono, fun h =>
                  hV_eq (Subset.antisymm hHH'.vertexSet_mono h)⟩
                (S.finite_V.subset hH'G.vertexSet_mono)
            omega
        exact ih ((V(S.G).ncard + E(S.G).ncard) - (V(H').ncard + E(H').ncard))
          (by omega) ⟨hH'G, hZ', hQ'⟩ rfl
  obtain ⟨H, ⟨hHG, hZH, P, hP, hP_av⟩, hmax⟩ := hex_max _ hGood₀ rfl
  have hPK : IsGraphPathWithEnds (deleteVertices S.G V(H)) P s t :=
    hP.in_deleteVertices hP_av
  rcases theorem_2_1_proof hG_loopless hG_simple hst hHG hZH hmax hPK with hP_eq | hsep2
  · have hP_ind : P ≤i S.G := by
      rw [hP_eq]
      exact ⟨deleteVertices_le S.G V(H), fun e x y hxy hx hy =>
        (deleteVertices_isLink S.G V(H)).mpr ⟨hxy, hx.2, hy.2⟩⟩
    have hVP : V(P) = V(S.G) \ V(H) := by rw [hP_eq]; rfl
    have hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar := by
      rw [disjoint_left]
      rintro x ⟨hxP, hx_st⟩ hx_bar
      have hxZ : x ∈ Z := ⟨hx_bar, hx_st⟩
      exact disjoint_left.mp hP_av (hZH.1 hxZ) hxP
    have hH_le_delP : H ≤ deleteVertices S.G V(P) :=
      le_deleteVertices hHG (by rw [hVP]; exact disjoint_sdiff_right)
    have hV_delP : V(deleteVertices S.G V(P)) = V(H) := by
      ext x
      simp only [vertexSet_deleteVertices, hVP, mem_sdiff]
      exact ⟨fun ⟨hxG, hx_not⟩ => by_contra fun hxH => hx_not ⟨hxG, hxH⟩,
        fun hxH => ⟨hHG.vertexSet_mono hxH, fun ⟨_, hx_not⟩ => hx_not hxH⟩⟩
    have hcatch_delP : Catches Z (deleteVertices S.G V(P)) := by
      refine ⟨hV_delP.symm ▸ hZH.1, fun C hC => ?_⟩
      obtain ⟨v, hvC⟩ := hC.2.1.1
      have hv_delP : v ∈ V(deleteVertices S.G V(P)) := hC.1.vertexSet_mono hvC
      have hvH : v ∈ V(H) := hV_delP ▸ hv_delP
      obtain ⟨z, hzZ, hzv⟩ := hZH.2 (reachableComponent H v)
          (isGraphComponent_reachableComponent hvH)
      have hC_eq : C = reachableComponent (deleteVertices S.G V(P)) v :=
        isGraphComponent_eq_reachableComponent hC hvC
      refine ⟨z, hzZ, ?_⟩
      rw [hC_eq, vertexSet_reachableComponent]
      rw [vertexSet_reachableComponent] at hzv
      rcases hzv with ⟨hzH, ⟨W⟩⟩
      obtain ⟨W', _, _⟩ := exists_walk_up_of_le hH_le_delP W
      exact ⟨hH_le_delP.vertexSet_mono hzH, ⟨W'⟩⟩
    exact ⟨s, hs, t, ht, hst, P, hP, hP_ind, hP_bar, hcatch_delP⟩
  · obtain ⟨G₁, G₂, hsep, hst_G₁, hcard2, _, _, hHG₁, hVG₁_ne⟩ := hsep2
    have hbar_G₁ : S.Ω.bar ⊆ V(G₁) := by
      intro x hx_bar
      by_cases hx_st : x ∈ ({s, t} : Set α)
      · exact hst_G₁ hx_st
      · exact hHG₁.vertexSet_mono (hZH.1 ⟨hx_bar, hx_st⟩)
    have hsep_S : S.IsKSeparation 2 G₂ G₁ :=
      ⟨⟨IsGraphSeparation.symm hsep, hbar_G₁⟩, by rw [inter_comm, hcard2], hVG₁_ne⟩
    exact (hconn 2 (by omega) G₂ G₁ hsep_S).elim


theorem RedirectsTo.mono {G H : Graph α β} (hle : H ≤ G) {X Y X' Y' : Set α}
    (h : RedirectsTo H X Y X' Y') : RedirectsTo G X Y X' Y' := by
  rcases h with ⟨hX', hY', hcard, P, hdisj, hP⟩
  exact ⟨hX', hY', hcard, P, hdisj, fun i =>
    let ⟨x, hx, y, hy, hft⟩ := hP i
    ⟨x, hx, y, hy, hft.1.mono hle, hft.2⟩⟩

theorem isCross_mono_of_le {S₀ S : Society α β} (hle : S₀.G ≤ S.G) (hΩ : S₀.Ω = S.Ω)
    {Q₁ Q₂ : Graph α β} (h : S₀.IsCross Q₁ Q₂) : S.IsCross Q₁ Q₂ := by
  rcases h with ⟨hdisj, s₁, t₁, s₂, t₂, ⟨hP₁, hne₁, hs₁, ht₁⟩, ⟨hP₂, hne₂, hs₂, ht₂⟩, hcross⟩
  rw [hΩ] at hs₁ ht₁ hs₂ ht₂ hcross
  exact ⟨hdisj, s₁, t₁, s₂, t₂, ⟨hP₁.mono hle, hne₁, hs₁, ht₁⟩,
    ⟨hP₂.mono hle, hne₂, hs₂, ht₂⟩, hcross⟩

theorem isTripod_mono_of_le {S₀ S : Society α β} (hle : S₀.G ≤ S.G) (hΩ : S₀.Ω = S.Ω)
    {T₁ T₂ T₃ : Graph α β} (h : S₀.IsTripod T₁ T₂ T₃) : S.IsTripod T₁ T₂ T₃ := by
  rcases h with ⟨u, v, huv, h₁, h₂, h₃, hi12, hi13, hi23,
    s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, ht₁, t₂, ht₂, t₃, ht₃, hred⟩
  rw [hΩ] at ht₁ ht₂ ht₃ hred
  exact ⟨u, v, huv, h₁.mono hle, h₂.mono hle, h₃.mono hle, hi12, hi13, hi23,
    s₁, hs₁, s₂, hs₂, s₃, hs₃, t₁, ht₁, t₂, ht₂, t₃, ht₃, hred.mono hle⟩

/-- Deleting a loop or a parallel duplicate edge `e₀` preserves `IsKConnected k`. -/
theorem isKConnected_restrict_sdiff_singleton (S : Society α β) (k : ℕ)
    (hconn : S.IsKConnected k) {e₀ : β} {u v : α}
    (he₀_link : S.G.IsLink e₀ u v)
    (hred : u = v ∨ ∃ e₁ : β, e₁ ≠ e₀ ∧ S.G.IsLink e₁ u v) :
    (Society.mk (S.G.restrict (E(S.G) \ {e₀})) S.Ω S.finite_V
      (S.finite_E.subset restrict_le.edgeSet_mono) S.bar_subset).IsKConnected k := by
  let S' : Society α β := ⟨S.G.restrict (E(S.G) \ {e₀}), S.Ω, S.finite_V,
    S.finite_E.subset restrict_le.edgeSet_mono, S.bar_subset⟩
  have hE_S' : E(S'.G) = E(S.G) \ {e₀} := by
    change E(S.G.restrict (E(S.G) \ {e₀})) = _
    rw [edgeSet_restrict, inter_eq_right]
    exact sdiff_subset
  intro k' hk' G₁ G₂ hsep
  rcases hsep with ⟨⟨⟨hG₁_le, hG₂_le, hV_union, hE_union, hE_disj⟩, hbar_G₂⟩, hcard, hVG₂_ne⟩
  have hG₁_G : G₁ ≤ S.G := hG₁_le.trans restrict_le
  have hG₂_G : G₂ ≤ S.G := hG₂_le.trans restrict_le
  have he₀_not_S' : e₀ ∉ E(S'.G) := by
    rw [hE_S']
    exact fun h => h.2 (mem_singleton e₀)
  have he₀_not_G₁ : e₀ ∉ E(G₁) := fun h => he₀_not_S' (hG₁_le.edgeSet_mono h)
  have he₀_not_G₂ : e₀ ∉ E(G₂) := fun h => he₀_not_S' (hG₂_le.edgeSet_mono h)
  have huv_side : (u ∈ V(G₁) ∧ v ∈ V(G₁)) ∨ (u ∈ V(G₂) ∧ v ∈ V(G₂)) := by
    rcases hred with rfl | ⟨e₁, he₁_ne, he₁_link⟩
    · have hu_in : u ∈ V(G₁) ∪ V(G₂) := by rw [hV_union]; exact he₀_link.left_mem
      rcases hu_in with hu₁ | hu₂
      · exact Or.inl ⟨hu₁, hu₁⟩
      · exact Or.inr ⟨hu₂, hu₂⟩
    · have he₁_S' : e₁ ∈ E(S'.G) := by
        rw [hE_S']
        exact ⟨he₁_link.edge_mem, fun h => he₁_ne (mem_singleton_iff.mp h)⟩
      have he₁_link' : S'.G.IsLink e₁ u v := (restrict_le.isLink_iff he₁_S').mpr he₁_link
      have he₁_union : e₁ ∈ E(G₁) ∪ E(G₂) := hE_union.symm ▸ he₁_S'
      rcases he₁_union with he₁_1 | he₁_2
      · have hl1 : G₁.IsLink e₁ u v := (hG₁_le.isLink_iff he₁_1).mpr he₁_link'
        exact Or.inl ⟨hl1.left_mem, hl1.right_mem⟩
      · have hl2 : G₂.IsLink e₁ u v := (hG₂_le.isLink_iff he₁_2).mpr he₁_link'
        exact Or.inr ⟨hl2.left_mem, hl2.right_mem⟩
  rcases huv_side with ⟨hu₁, hv₁⟩ | ⟨hu₂, hv₂⟩
  · let G₁' := (S.G.induce V(G₁)).restrict (insert e₀ E(G₁))
    have hG₁'_le : G₁' ≤ S.G := restrict_le.trans (S.G.induce_le hG₁_G.vertexSet_mono)
    have hE_G₁' : E(G₁') = insert e₀ E(G₁) := by
      unfold G₁'
      rw [edgeSet_restrict, inter_eq_right]
      rintro e (rfl | he₁)
      · exact ⟨u, v, he₀_link, hu₁, hv₁⟩
      · obtain ⟨x, y, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet he₁
        exact ⟨x, y, hxy.mono hG₁_G, hxy.left_mem, hxy.right_mem⟩
    have hE_union' : E(G₁') ∪ E(G₂) = E(S.G) := by
      rw [hE_G₁', insert_union, hE_union, hE_S', insert_sdiff_singleton,
        insert_eq_of_mem he₀_link.edge_mem]
    have hE_disj' : Disjoint E(G₁') E(G₂) := by
      rw [hE_G₁', disjoint_insert_left]
      exact ⟨he₀_not_G₂, hE_disj⟩
    have hsep' : S.IsKSeparation k' G₁' G₂ :=
      ⟨⟨⟨hG₁'_le, hG₂_G, hV_union, hE_union', hE_disj'⟩, hbar_G₂⟩, hcard, hVG₂_ne⟩
    exact hconn k' hk' G₁' G₂ hsep'
  · let G₂' := (S.G.induce V(G₂)).restrict (insert e₀ E(G₂))
    have hG₂'_le : G₂' ≤ S.G := restrict_le.trans (S.G.induce_le hG₂_G.vertexSet_mono)
    have hE_G₂' : E(G₂') = insert e₀ E(G₂) := by
      unfold G₂'
      rw [edgeSet_restrict, inter_eq_right]
      rintro e (rfl | he₂)
      · exact ⟨u, v, he₀_link, hu₂, hv₂⟩
      · obtain ⟨x, y, hxy⟩ := G₂.exists_isLink_of_mem_edgeSet he₂
        exact ⟨x, y, hxy.mono hG₂_G, hxy.left_mem, hxy.right_mem⟩
    have hE_union' : E(G₁) ∪ E(G₂') = E(S.G) := by
      rw [hE_G₂', union_insert, hE_union, hE_S', insert_sdiff_singleton,
        insert_eq_of_mem he₀_link.edge_mem]
    have hE_disj' : Disjoint E(G₁) E(G₂') := by
      rw [hE_G₂', disjoint_insert_right]
      exact ⟨he₀_not_G₁, hE_disj⟩
    have hsep' : S.IsKSeparation k' G₁ G₂' :=
      ⟨⟨⟨hG₁_G, hG₂'_le, hV_union, hE_union', hE_disj'⟩, hbar_G₂⟩, hcard, hVG₂_ne⟩
    exact hconn k' hk' G₁ G₂' hsep'

/-- Every 3-connected society `S` with no cross or tripod admits a simple spanning reduction `S₀`
preserving 3-connectivity, no-cross, no-tripod, and non-loop adjacency. -/
theorem exists_simple_reduction (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    ∃ S₀ : Society α β,
      S₀.G ≤ S.G ∧
      V(S₀.G) = V(S.G) ∧
      S₀.Ω = S.Ω ∧
      S₀.IsKConnected 3 ∧
      (¬ ∃ Q₁ Q₂ : Graph α β, S₀.IsCross Q₁ Q₂) ∧
      (¬ ∃ T₁ T₂ T₃ : Graph α β, S₀.IsTripod T₁ T₂ T₃) ∧
      (∀ x : α, ¬ S₀.G.Adj x x) ∧
      (∀ e₁ e₂ x y, S₀.G.IsLink e₁ x y → S₀.G.IsLink e₂ x y → e₁ = e₂) ∧
      (∀ e x y, S.G.IsLink e x y → x = y ∨ S₀.G.Adj x y) := by
  suffices h : ∀ (n : ℕ) (S' : Society α β), E(S'.G).ncard = n →
      S'.IsKConnected 3 →
      (¬ ∃ Q₁ Q₂ : Graph α β, S'.IsCross Q₁ Q₂) →
      (¬ ∃ T₁ T₂ T₃ : Graph α β, S'.IsTripod T₁ T₂ T₃) →
      ∃ S₀ : Society α β,
        S₀.G ≤ S'.G ∧
        V(S₀.G) = V(S'.G) ∧
        S₀.Ω = S'.Ω ∧
        S₀.IsKConnected 3 ∧
        (¬ ∃ Q₁ Q₂ : Graph α β, S₀.IsCross Q₁ Q₂) ∧
        (¬ ∃ T₁ T₂ T₃ : Graph α β, S₀.IsTripod T₁ T₂ T₃) ∧
        (∀ x : α, ¬ S₀.G.Adj x x) ∧
        (∀ e₁ e₂ x y, S₀.G.IsLink e₁ x y → S₀.G.IsLink e₂ x y → e₁ = e₂) ∧
        (∀ e x y, S'.G.IsLink e x y → x = y ∨ S₀.G.Adj x y) from
    h E(S.G).ncard S rfl hconn hnocross hnotripod
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S' hn hconn' hnocross' hnotripod'
    by_cases hG_loopless : ∀ x : α, ¬ S'.G.Adj x x
    · by_cases hG_simple : ∀ e₁ e₂ x y, S'.G.IsLink e₁ x y → S'.G.IsLink e₂ x y → e₁ = e₂
      · exact ⟨S', le_rfl, rfl, rfl, hconn', hnocross', hnotripod', hG_loopless, hG_simple,
          fun e x y hxy => Or.inr ⟨e, hxy⟩⟩
      · push Not at hG_simple
        obtain ⟨e₀, e₁, u, v, he₀, he₁, hne⟩ := hG_simple
        let S₁ : Society α β := ⟨S'.G.restrict (E(S'.G) \ {e₀}), S'.Ω, S'.finite_V,
          S'.finite_E.subset restrict_le.edgeSet_mono, S'.bar_subset⟩
        have hE_S₁ : E(S₁.G) = E(S'.G) \ {e₀} := by
          change E(S'.G.restrict (E(S'.G) \ {e₀})) = _
          rw [edgeSet_restrict, inter_eq_right]
          exact sdiff_subset
        have hlt : E(S₁.G).ncard < n := by
          rw [← hn, hE_S₁]
          exact ncard_lt_ncard ⟨sdiff_subset, fun h => (h he₀.edge_mem).2 (mem_singleton e₀)⟩
            S'.finite_E
        have hconn₁ : S₁.IsKConnected 3 :=
          isKConnected_restrict_sdiff_singleton S' 3 hconn' he₀ (Or.inr ⟨e₁, hne.symm, he₁⟩)
        have hnocross₁ : ¬ ∃ Q₁ Q₂ : Graph α β, S₁.IsCross Q₁ Q₂ :=
          fun ⟨Q₁, Q₂, hc⟩ => hnocross' ⟨Q₁, Q₂, isCross_mono_of_le (S₀ := S₁)
              (S := S') restrict_le rfl hc⟩
        have hnotripod₁ : ¬ ∃ T₁ T₂ T₃ : Graph α β, S₁.IsTripod T₁ T₂ T₃ :=
          fun ⟨T₁, T₂, T₃, ht⟩ => hnotripod' ⟨T₁, T₂, T₃, isTripod_mono_of_le (S₀ := S₁)
              (S := S') restrict_le rfl ht⟩
        obtain ⟨S₀, hle₀, hV₀, hΩ₀, hc₀, hnc₀, hnt₀, hloop₀, hsimp₀, hadj₀⟩ :=
          ih _ hlt S₁ rfl hconn₁ hnocross₁ hnotripod₁
        refine ⟨S₀, hle₀.trans restrict_le, hV₀, hΩ₀, hc₀, hnc₀, hnt₀, hloop₀, hsimp₀, ?_⟩
        intro e x y hxy
        by_cases hee₀ : e = e₀
        · subst hee₀
          have he₁_S₁ : S₁.G.IsLink e₁ u v := by
            refine (restrict_le.isLink_iff ?_).mpr he₁
            rw [hE_S₁]
            exact ⟨he₁.edge_mem, fun h => hne.symm (mem_singleton_iff.mp h)⟩
          rcases hxy.eq_and_eq_or_eq_and_eq he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj₀ e₁ x y he₁_S₁
          · exact hadj₀ e₁ x y he₁_S₁.symm
        · have he_S₁ : S₁.G.IsLink e x y := by
            refine (restrict_le.isLink_iff ?_).mpr hxy
            rw [hE_S₁]
            exact ⟨hxy.edge_mem, hee₀⟩
          exact hadj₀ e x y he_S₁
    · push Not at hG_loopless
      obtain ⟨u, e₀, he₀⟩ := hG_loopless
      let S₁ : Society α β := ⟨S'.G.restrict (E(S'.G) \ {e₀}), S'.Ω, S'.finite_V,
        S'.finite_E.subset restrict_le.edgeSet_mono, S'.bar_subset⟩
      have hE_S₁ : E(S₁.G) = E(S'.G) \ {e₀} := by
        change E(S'.G.restrict (E(S'.G) \ {e₀})) = _
        rw [edgeSet_restrict, inter_eq_right]
        exact sdiff_subset
      have hlt : E(S₁.G).ncard < n := by
        rw [← hn, hE_S₁]
        exact ncard_lt_ncard ⟨sdiff_subset, fun h => (h he₀.edge_mem).2 (mem_singleton e₀)⟩
          S'.finite_E
      have hconn₁ : S₁.IsKConnected 3 :=
        isKConnected_restrict_sdiff_singleton S' 3 hconn' he₀ (Or.inl rfl)
      have hnocross₁ : ¬ ∃ Q₁ Q₂ : Graph α β, S₁.IsCross Q₁ Q₂ :=
        fun ⟨Q₁, Q₂, hc⟩ => hnocross' ⟨Q₁, Q₂, isCross_mono_of_le (S₀ := S₁)
            (S := S') restrict_le rfl hc⟩
      have hnotripod₁ : ¬ ∃ T₁ T₂ T₃ : Graph α β, S₁.IsTripod T₁ T₂ T₃ :=
        fun ⟨T₁, T₂, T₃, ht⟩ => hnotripod' ⟨T₁, T₂, T₃, isTripod_mono_of_le (S₀ := S₁)
            (S := S') restrict_le rfl ht⟩
      obtain ⟨S₀, hle₀, hV₀, hΩ₀, hc₀, hnc₀, hnt₀, hloop₀, hsimp₀, hadj₀⟩ :=
        ih _ hlt S₁ rfl hconn₁ hnocross₁ hnotripod₁
      refine ⟨S₀, hle₀.trans restrict_le, hV₀, hΩ₀, hc₀, hnc₀, hnt₀, hloop₀, hsimp₀, ?_⟩
      intro e x y hxy
      by_cases hee₀ : e = e₀
      · subst hee₀
        rcases hxy.eq_and_eq_or_eq_and_eq he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
      · have he_S₁ : S₁.G.IsLink e x y := by
          refine (restrict_le.isLink_iff ?_).mpr hxy
          rw [hE_S₁]
          exact ⟨hxy.edge_mem, hee₀⟩
        exact hadj₀ e x y he_S₁



theorem iterate_toFun_eq_getElem_of_next {Ω : CyclicPerm α} {L : List α}
    (hL_next : ∀ (i : ℕ) (hi : i < L.length),
      Ω.toFun (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
    {i₀ : ℕ} (hi₀ : i₀ < L.length) (d : ℕ) :
    (Ω.toFun^[d]) (L[i₀]'hi₀) =
      L[(i₀ + d) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi₀)) := by
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi₀
  induction d with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    congr 1
    exact (Nat.mod_eq_of_lt hi₀).symm
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, hL_next _ (Nat.mod_lt _ hpos)]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

noncomputable section

open Classical in
/-- Shift an angle assignment `θ` on `L` by adding `2π` to vertices appearing before `i₀`,
so that angles become strictly increasing along the `Ω`-orbit starting at `L[i₀]`. -/
def shiftedAngle (L : List α) (θ : α → ℝ) (i₀ : ℕ) (v : α) : ℝ :=
  if hv : v ∈ L then
    if CyclicPerm.indexOfMem L hv < i₀ then θ v + 2 * Real.pi else θ v
  else 0

open Classical in
theorem circle_exp_shiftedAngle (L : List α) (θ : α → ℝ) (i₀ : ℕ)
    {v : α} (hv : v ∈ L) :
    Circle.exp (shiftedAngle L θ i₀ v) = Circle.exp (θ v) := by
  simp only [shiftedAngle, hv, ↓reduceDIte]
  split_ifs
  · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  · rfl

open Classical in
theorem shiftedAngle_getElem_self {L : List α} (hnd : L.Nodup) (θ : α → ℝ)
    {i₀ : ℕ} (hi₀ : i₀ < L.length) :
    shiftedAngle L θ i₀ (L[i₀]'hi₀) = θ (L[i₀]'hi₀) := by
  have hmem : L[i₀]'hi₀ ∈ L := List.getElem_mem hi₀
  simp only [shiftedAngle, hmem, ↓reduceDIte, CyclicPerm.indexOfMem_getElem hnd hi₀,
    Nat.lt_irrefl, ↓reduceIte]

theorem mod_eq_sub_of_le_of_lt {n k : ℕ} (h1 : n ≤ k) (h2 : k < 2 * n) :
    k % n = k - n := by
  have heq : k = n + (k - n) := by omega
  conv_lhs => rw [heq]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

end
end PaperLib.GraphMinor.GM09
end
