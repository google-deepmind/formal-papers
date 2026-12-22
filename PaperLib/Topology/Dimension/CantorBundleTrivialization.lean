/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Trivialization of Open Cantor Bundles Over Compact Hausdorff Bases

This module proves the parametric Brouwer trivialization theorem for open Cantor bundles over
compact Hausdorff bases (L. B. Shapiro, *A reduction of the main problem on compacta of Ščepin*,
Dokl. Akad. Nauk SSSR 1976; E. V. Shchepin, *Functors and uncountable powers of compacta*,
Uspekhi Mat. Nauk 36 (1981), 3–62): if $Z$ is a compact Hausdorff space,
$K \subseteq Z \times (\mathbb{N} \to \mathrm{Bool})$ is a closed subspace whose first-coordinate
projection $\pi_1 : K \to Z$ is open and surjective, and every fiber
$K(z) = \{c \in \mathbb{N} \to \mathrm{Bool} \mid (z, c) \in K\}$ has no isolated points, then
there exists a fiberwise homeomorphism $F : K \simeqₜ Z \times (\mathbb{N} \to \mathrm{Bool})$
satisfying $(F p).1 = p.1.1$ for all $p \in K$.

We also provide specializations to closed subspaces of $Z \times C$ for any fiber space $C$
homeomorphic to $\mathbb{N} \to \mathrm{Bool}$, to continuous open surjections $\pi : X \to Z$
from compact spaces equipped with a fiber-separating map into $\mathbb{N} \to
\mathrm{Bool}$, and an explicit non-degenerate Cantor bundle witness on a proper clopen subset of
$(\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathrm{Bool})$ with unequal fibers.
All results are proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.exists_fiberwise_cantorBundle_trivialization`: parametric Brouwer
  trivialization for closed subspaces $K \subseteq Z \times (\mathbb{N} \to \mathrm{Bool})$.
- `TopologicalSpace.exists_fiberwise_cantorBundle_trivialization_of_homeomorph`: variant with
  fibers homeomorphic to $\mathbb{N} \to \mathrm{Bool}$.
- `TopologicalSpace.exists_fiberwise_cantorBundle_trivialization_of_map`: variant for continuous
  open surjections $\pi : X \to Z$ admitting a continuous fiber-separating map to
  $\mathbb{N} \to \mathrm{Bool}$.
- `TopologicalSpace.exists_nontrivial_cantorBundle_trivialization_witness`: non-degenerate Cantor
  bundle witness on $(\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathrm{Bool})$ with
  distinct non-isolated fibers.

## References

* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

section CantorBundleTrivialization

private lemma isClopen_image_of_compact_t2_isOpenMap {K Z : Type*}
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Z] [T2Space Z]
    {π : K → Z} (hπc : Continuous π) (hπo : IsOpenMap π)
    {U : Set K} (hU : IsClopen U) :
    IsClopen (π '' U) :=
  ⟨(hU.isClosed.isCompact.image hπc).isClosed, hπo U hU.isOpen⟩

private lemma exists_fiberwise_clopen_cantor_split {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}))
    {U : Set K} (hU : IsClopen U)
    (hU_surj : ∀ z : Z, ∃ p : K, p ∈ U ∧ p.val.1 = z) :
    ∃ V₀ V₁ : Set K,
      IsClopen V₀ ∧ IsClopen V₁ ∧ Disjoint V₀ V₁ ∧ V₀ ∪ V₁ = U ∧
      (∀ z : Z, ∃ p : K, p ∈ V₀ ∧ p.val.1 = z) ∧
      (∀ z : Z, ∃ p : K, p ∈ V₁ ∧ p.val.1 = z) := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  let π : K → Z := fun p ↦ p.val.1
  have hπc : Continuous π := continuous_fst.comp continuous_subtypeVal
  let A_set (m : ℕ) (b : Bool) : Set K := U ∩ {p : K | p.val.2 m = b}
  have hA_clopen (m : ℕ) (b : Bool) : IsClopen (A_set m b) :=
    hU.inter ((isClopen_discrete ({b} : Set Bool)).preimage
      ((continuous_apply m).comp (continuous_snd.comp continuous_subtypeVal)))
  let O_set (m : ℕ) : Set Z := (π '' A_set m false) ∩ (π '' A_set m true)
  have hO_clopen (m : ℕ) : IsClopen (O_set m) :=
    (isClopen_image_of_compact_t2_isOpenMap hπc hopen (hA_clopen m false)).inter
      (isClopen_image_of_compact_t2_isOpenMap hπc hopen (hA_clopen m true))
  have hO_cov : (⋃ m : ℕ, O_set m) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨⟨⟨z', c₀⟩, hc₀K⟩, hp₀U, hzz'⟩ := hU_surj z
    dsimp only at hzz'
    subst hzz'
    let p₀ : K := ⟨(z', c₀), hc₀K⟩
    have hc₀_not_open :
        ¬ IsOpen ({⟨c₀, hc₀K⟩} : Set {c : ℕ → Bool // (z', c) ∈ K}) :=
      hno_iso z' ⟨c₀, hc₀K⟩
    have hex_diff :
        ∃ c₁ : ℕ → Bool, ∃ hc₁K : (z', c₁) ∈ K,
          (⟨(z', c₁), hc₁K⟩ : K) ∈ U ∧ c₁ ≠ c₀ := by
      by_contra hall
      push Not at hall
      apply hc₀_not_open
      let emb : {c : ℕ → Bool // (z', c) ∈ K} → K := fun c ↦ ⟨(z', c.val), c.property⟩
      have hemb_cont : Continuous emb := by fun_prop
      have hU_fib_open : IsOpen (emb ⁻¹' U) := hU.isOpen.preimage hemb_cont
      have hU_fib_eq : emb ⁻¹' U = {⟨c₀, hc₀K⟩} := by
        ext ⟨c, hcK⟩
        simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, emb]
        exact ⟨fun hcU ↦ hall c hcK hcU, fun h ↦ by subst h; exact hp₀U⟩
      rwa [← hU_fib_eq]
    obtain ⟨c₁, hc₁K, hp₁U, hne⟩ := hex_diff
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    refine mem_iUnion.mpr ⟨m, ?_⟩
    cases hc₀m : c₀ m
    · have hc₁m : c₁ m = true := by
        cases hc₁_val : c₁ m
        · exact absurd (hc₁_val.trans hc₀m.symm) hm
        · rfl
      exact ⟨⟨p₀, ⟨hp₀U, hc₀m⟩, rfl⟩, ⟨⟨(z', c₁), hc₁K⟩, ⟨hp₁U, hc₁m⟩, rfl⟩⟩
    · have hc₁m : c₁ m = false := by
        cases hc₁_val : c₁ m
        · rfl
        · exact absurd (hc₁_val.trans hc₀m.symm) hm
      exact ⟨⟨⟨(z', c₁), hc₁K⟩, ⟨hp₁U, hc₁m⟩, rfl⟩, ⟨p₀, ⟨hp₀U, hc₀m⟩, rfl⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O_set
    (fun m ↦ (hO_clopen m).isOpen) hO_cov.symm.subset
  let W_set (m : ℕ) : Set Z := O_set m \ ⋃ j ∈ t.filter (· < m), O_set j
  have hW_clopen (m : ℕ) : IsClopen (W_set m) :=
    (hO_clopen m).diff (isClopen_biUnion_finset fun j _ ↦ hO_clopen j)
  have hW_disj : (t : Set ℕ).PairwiseDisjoint W_set := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine disjoint_left.mpr fun z hzi hzj ↦
        hzj.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hi, hlt⟩) hzi.1)
    · refine disjoint_left.mpr fun z hzi hzj ↦
        hzi.2 (mem_biUnion (Finset.mem_filter.mpr ⟨hj, hlt⟩) hzj.1)
  have hW_cov : (⋃ m ∈ t, W_set m) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have hz_ne : (t.filter fun m ↦ z ∈ O_set m).Nonempty := by
      obtain ⟨m, hm_t, hzm⟩ := mem_iUnion₂.mp (ht (mem_univ z))
      exact ⟨m, Finset.mem_filter.mpr ⟨hm_t, hzm⟩⟩
    let m₀ := (t.filter fun m ↦ z ∈ O_set m).min' hz_ne
    obtain ⟨hm₀_t, hzm₀⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hz_ne)
    refine mem_iUnion₂.mpr ⟨m₀, hm₀_t, hzm₀, fun hz_lt ↦ ?_⟩
    obtain ⟨j, hj_filt, hzj⟩ := mem_iUnion₂.mp hz_lt
    obtain ⟨hj_t, hj_lt⟩ := Finset.mem_filter.mp hj_filt
    exact not_lt_of_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj_t, hzj⟩)) hj_lt
  let V_part (b : Bool) : Set K := ⋃ m ∈ t, (π ⁻¹' W_set m) ∩ A_set m b
  have hV_clopen (b : Bool) : IsClopen (V_part b) :=
    isClopen_biUnion_finset fun m _ ↦
      ((hW_clopen m).preimage hπc).inter (hA_clopen m b)
  refine ⟨V_part false, V_part true, hV_clopen false, hV_clopen true, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun p hp0 hp1 ↦ ?_
    obtain ⟨m₀, hm₀t, hpW₀, _, hpm₀⟩ := mem_iUnion₂.mp hp0
    obtain ⟨m₁, hm₁t, hpW₁, _, hpm₁⟩ := mem_iUnion₂.mp hp1
    have hm_eq : m₀ = m₁ := by
      by_contra hne
      exact (disjoint_left.mp (hW_disj hm₀t hm₁t hne)) hpW₀ hpW₁
    subst hm_eq
    exact Bool.false_ne_true (hpm₀.symm.trans hpm₁)
  · refine Subset.antisymm ?_ ?_
    · exact union_subset
        (iUnion₂_subset fun m _ ↦ inter_subset_right.trans inter_subset_left)
        (iUnion₂_subset fun m _ ↦ inter_subset_right.trans inter_subset_left)
    · intro p hpU
      obtain ⟨m, hmt, hpW⟩ := mem_iUnion₂.mp (hW_cov ▸ mem_univ (π p))
      cases hpm : p.val.2 m
      · exact Or.inl (mem_iUnion₂.mpr ⟨m, hmt, hpW, hpU, hpm⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨m, hmt, hpW, hpU, hpm⟩)
  · intro z
    obtain ⟨m, hmt, hzW⟩ := mem_iUnion₂.mp (hW_cov ▸ mem_univ z)
    obtain ⟨p, ⟨hpU, hpm⟩, hpz⟩ := hzW.1.1
    have hpW : π p ∈ W_set m := by rw [hpz]; exact hzW
    exact ⟨p, mem_iUnion₂.mpr ⟨m, hmt, hpW, hpU, hpm⟩, hpz⟩
  · intro z
    obtain ⟨m, hmt, hzW⟩ := mem_iUnion₂.mp (hW_cov ▸ mem_univ z)
    obtain ⟨p, ⟨hpU, hpm⟩, hpz⟩ := hzW.1.2
    have hpW : π p ∈ W_set m := by rw [hpz]; exact hzW
    exact ⟨p, mem_iUnion₂.mpr ⟨m, hmt, hpW, hpU, hpm⟩, hpz⟩

private lemma exists_fiberwise_clopen_cantor_lock_step {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}))
    (n : ℕ) {U : Set K} (hU : IsClopen U)
    (hU_surj : ∀ z : Z, ∃ p : K, p ∈ U ∧ p.val.1 = z) :
    ∃ U₀ U₁ : Set K,
      IsClopen U₀ ∧ IsClopen U₁ ∧ Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = U ∧
      (∀ z : Z, ∃ p : K, p ∈ U₀ ∧ p.val.1 = z) ∧
      (∀ z : Z, ∃ p : K, p ∈ U₁ ∧ p.val.1 = z) ∧
      (∀ p ∈ U₀, ∀ q ∈ U₀, p.val.1 = q.val.1 → p.val.2 n = q.val.2 n) ∧
      (∀ p ∈ U₁, ∀ q ∈ U₁, p.val.1 = q.val.1 → p.val.2 n = q.val.2 n) := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  let π : K → Z := fun p ↦ p.val.1
  have hπc : Continuous π := continuous_fst.comp continuous_subtypeVal
  obtain ⟨V₀, V₁, hV₀, hV₁, hVdisj, hVeq, hV₀_surj, hV₁_surj⟩ :=
    exists_fiberwise_clopen_cantor_split hKc hopen hno_iso hU hU_surj
  let A0 : Set K := U ∩ {p : K | p.val.2 n = false}
  let A1 : Set K := U ∩ {p : K | p.val.2 n = true}
  have hA0_clopen : IsClopen A0 := hU.inter
    ((isClopen_discrete ({false} : Set Bool)).preimage
      ((continuous_apply n).comp (continuous_snd.comp continuous_subtypeVal)))
  have hA1_clopen : IsClopen A1 := hU.inter
    ((isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply n).comp (continuous_snd.comp continuous_subtypeVal)))
  let O0 : Set Z := π '' A0
  let O1 : Set Z := π '' A1
  have hO0_clopen : IsClopen O0 :=
    isClopen_image_of_compact_t2_isOpenMap hπc hopen hA0_clopen
  have hO1_clopen : IsClopen O1 :=
    isClopen_image_of_compact_t2_isOpenMap hπc hopen hA1_clopen
  let Z_same : Set Z := (O0 \ O1) ∪ (O1 \ O0)
  let Z_both : Set Z := O0 ∩ O1
  have hZsame_clopen : IsClopen Z_same :=
    (hO0_clopen.diff hO1_clopen).union (hO1_clopen.diff hO0_clopen)
  have hZboth_clopen : IsClopen Z_both := hO0_clopen.inter hO1_clopen
  have hZ_disj : Disjoint Z_same Z_both := by
    refine disjoint_left.mpr fun z hzs hzb ↦ ?_
    rcases hzs with ⟨_, hnot1⟩ | ⟨_, hnot0⟩
    · exact hnot1 hzb.2
    · exact hnot0 hzb.1
  have hZ_cov : Z_same ∪ Z_both = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨p, hpU, hpz⟩ := hU_surj z
    cases hpn : p.val.2 n
    · have hz0 : z ∈ O0 := ⟨p, ⟨hpU, hpn⟩, hpz⟩
      by_cases hz1 : z ∈ O1
      · exact Or.inr ⟨hz0, hz1⟩
      · exact Or.inl (Or.inl ⟨hz0, hz1⟩)
    · have hz1 : z ∈ O1 := ⟨p, ⟨hpU, hpn⟩, hpz⟩
      by_cases hz0 : z ∈ O0
      · exact Or.inr ⟨hz0, hz1⟩
      · exact Or.inl (Or.inr ⟨hz1, hz0⟩)
  have hsame_lock :
      ∀ p ∈ U, ∀ q ∈ U, π p ∈ Z_same → π p = π q → p.val.2 n = q.val.2 n := by
    intro p hpU q hqU hzs hpq
    rcases hzs with ⟨_, hnot1⟩ | ⟨_, hnot0⟩
    · have hpn : p.val.2 n = false := by
        cases hp_val : p.val.2 n
        · rfl
        · exact False.elim (hnot1 ⟨p, ⟨hpU, hp_val⟩, rfl⟩)
      have hqn : q.val.2 n = false := by
        cases hq_val : q.val.2 n
        · rfl
        · exact False.elim (hnot1 ⟨q, ⟨hqU, hq_val⟩, hpq.symm⟩)
      exact hpn.trans hqn.symm
    · have hpn : p.val.2 n = true := by
        cases hp_val : p.val.2 n
        · exact False.elim (hnot0 ⟨p, ⟨hpU, hp_val⟩, rfl⟩)
        · rfl
      have hqn : q.val.2 n = true := by
        cases hq_val : q.val.2 n
        · exact False.elim (hnot0 ⟨q, ⟨hqU, hq_val⟩, hpq.symm⟩)
        · rfl
      exact hpn.trans hqn.symm
  let U₀ : Set K := ((π ⁻¹' Z_same) ∩ V₀) ∪ ((π ⁻¹' Z_both) ∩ A0)
  let U₁ : Set K := ((π ⁻¹' Z_same) ∩ V₁) ∪ ((π ⁻¹' Z_both) ∩ A1)
  have hU₀_clopen : IsClopen U₀ :=
    ((hZsame_clopen.preimage hπc).inter hV₀).union
      ((hZboth_clopen.preimage hπc).inter hA0_clopen)
  have hU₁_clopen : IsClopen U₁ :=
    ((hZsame_clopen.preimage hπc).inter hV₁).union
      ((hZboth_clopen.preimage hπc).inter hA1_clopen)
  refine ⟨U₀, U₁, hU₀_clopen, hU₁_clopen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun p hp0 hp1 ↦ ?_
    rcases hp0 with ⟨hzs, hpV₀⟩ | ⟨hzb, _, hpn0⟩ <;>
      rcases hp1 with ⟨hzs', hpV₁⟩ | ⟨hzb', _, hpn1⟩
    · exact disjoint_left.mp hVdisj hpV₀ hpV₁
    · exact disjoint_left.mp hZ_disj hzs hzb'
    · exact disjoint_left.mp hZ_disj hzs' hzb
    · exact Bool.false_ne_true (hpn0.symm.trans hpn1)
  · refine Subset.antisymm ?_ ?_
    · have hV₀U : V₀ ⊆ U := hVeq ▸ subset_union_left
      have hV₁U : V₁ ⊆ U := hVeq ▸ subset_union_right
      exact union_subset
        (union_subset (inter_subset_right.trans hV₀U)
          (inter_subset_right.trans inter_subset_left))
        (union_subset (inter_subset_right.trans hV₁U)
          (inter_subset_right.trans inter_subset_left))
    · intro p hpU
      rcases (hZ_cov ▸ mem_univ (π p)) with hzs | hzb
      · rcases (hVeq ▸ hpU) with hpV₀ | hpV₁
        · exact Or.inl (Or.inl ⟨hzs, hpV₀⟩)
        · exact Or.inr (Or.inl ⟨hzs, hpV₁⟩)
      · cases hpn : p.val.2 n
        · exact Or.inl (Or.inr ⟨hzb, hpU, hpn⟩)
        · exact Or.inr (Or.inr ⟨hzb, hpU, hpn⟩)
  · intro z
    rcases (hZ_cov ▸ mem_univ z) with hzs | hzb
    · obtain ⟨p, hpV₀, hpz⟩ := hV₀_surj z
      have hp_same : π p ∈ Z_same := by rw [show π p = z from hpz]; exact hzs
      exact ⟨p, Or.inl ⟨hp_same, hpV₀⟩, hpz⟩
    · obtain ⟨p, hpA0, hpz⟩ := hzb.1
      have hp_both : π p ∈ Z_both := by rw [show π p = z from hpz]; exact hzb
      exact ⟨p, Or.inr ⟨hp_both, hpA0⟩, hpz⟩
  · intro z
    rcases (hZ_cov ▸ mem_univ z) with hzs | hzb
    · obtain ⟨p, hpV₁, hpz⟩ := hV₁_surj z
      have hp_same : π p ∈ Z_same := by rw [show π p = z from hpz]; exact hzs
      exact ⟨p, Or.inl ⟨hp_same, hpV₁⟩, hpz⟩
    · obtain ⟨p, hpA1, hpz⟩ := hzb.2
      have hp_both : π p ∈ Z_both := by rw [show π p = z from hpz]; exact hzb
      exact ⟨p, Or.inr ⟨hp_both, hpA1⟩, hpz⟩
  · intro p hp0 q hq0 hpq
    have hV₀U : V₀ ⊆ U := hVeq ▸ subset_union_left
    rcases hp0 with ⟨hzs, hpV₀⟩ | ⟨hzb, _, hpn0⟩ <;>
      rcases hq0 with ⟨hzs', hqV₀⟩ | ⟨hzb', _, hqn0⟩
    · exact hsame_lock p (hV₀U hpV₀) q (hV₀U hqV₀) hzs hpq
    · have hp_both : π p ∈ Z_both := by rw [show π p = π q from hpq]; exact hzb'
      exact False.elim (disjoint_left.mp hZ_disj hzs hp_both)
    · have hq_both : π q ∈ Z_both := by rw [show π q = π p from hpq.symm]; exact hzb
      exact False.elim (disjoint_left.mp hZ_disj hzs' hq_both)
    · exact hpn0.trans hqn0.symm
  · intro p hp1 q hq1 hpq
    have hV₁U : V₁ ⊆ U := hVeq ▸ subset_union_right
    rcases hp1 with ⟨hzs, hpV₁⟩ | ⟨hzb, _, hpn1⟩ <;>
      rcases hq1 with ⟨hzs', hqV₁⟩ | ⟨hzb', _, hqn1⟩
    · exact hsame_lock p (hV₁U hpV₁) q (hV₁U hqV₁) hzs hpq
    · have hp_both : π p ∈ Z_both := by rw [show π p = π q from hpq]; exact hzb'
      exact False.elim (disjoint_left.mp hZ_disj hzs hp_both)
    · have hq_both : π q ∈ Z_both := by rw [show π q = π p from hpq.symm]; exact hzb
      exact False.elim (disjoint_left.mp hZ_disj hzs' hq_both)
    · exact hpn1.trans hqn1.symm

private structure ClopenBundleLevel (Z : Type*) [TopologicalSpace Z]
    (K : Set (Z × (ℕ → Bool))) (n : ℕ) where
  cell : (Fin n → Bool) → Set K
  hclopen : ∀ w, IsClopen (cell w)
  hdisj : Pairwise (Disjoint on cell)
  hcov : (⋃ w, cell w) = univ
  hsurj : ∀ w z, ∃ p : K, p ∈ cell w ∧ p.val.1 = z
  hlock : ∀ (i : ℕ), i < n → ∀ (w : Fin n → Bool),
    ∀ p ∈ cell w, ∀ q ∈ cell w, p.val.1 = q.val.1 → p.val.2 i = q.val.2 i

private def initWord {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ w i.castSucc

private noncomputable def clopenBundleNext {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}))
    {n : ℕ} (L : ClopenBundleLevel Z K n) :
    ClopenBundleLevel Z K (n + 1) := by
  classical
  let step (w : Fin n → Bool) :=
    exists_fiberwise_clopen_cantor_lock_step hKc hopen hno_iso n (L.hclopen w) (L.hsurj w)
  let U0 (w : Fin n → Bool) : Set K := (step w).choose
  let U1 (w : Fin n → Bool) : Set K := (step w).choose_spec.choose
  let spec (w : Fin n → Bool) := (step w).choose_spec.choose_spec
  let cell' (w : Fin (n + 1) → Bool) : Set K :=
    if w (Fin.last n) then U1 (initWord w) else U0 (initWord w)
  exact
    { cell := cell'
      hclopen := fun w ↦ by
        dsimp only [cell']
        split_ifs
        · exact (spec (initWord w)).2.1
        · exact (spec (initWord w)).1
      hdisj := fun w₁ w₂ hne ↦ by
        dsimp only [onFun, cell']
        by_cases hinit : initWord w₁ = initWord w₂
        · have hlast_ne : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := by
            intro hlast
            apply hne
            ext i
            exact Fin.lastCases hlast (fun j ↦ congr_fun hinit j) i
          rw [hinit]
          cases hw₁ : w₁ (Fin.last n) <;> cases hw₂ : w₂ (Fin.last n)
          · exact False.elim (hlast_ne (hw₁.trans hw₂.symm))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (spec (initWord w₂)).2.2.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (spec (initWord w₂)).2.2.1.symm
          · exact False.elim (hlast_ne (hw₁.trans hw₂.symm))
        · have hsub₁ : cell' w₁ ⊆ L.cell (initWord w₁) := by
            dsimp only [cell']
            split_ifs
            · exact (spec (initWord w₁)).2.2.2.1 ▸ subset_union_right
            · exact (spec (initWord w₁)).2.2.2.1 ▸ subset_union_left
          have hsub₂ : cell' w₂ ⊆ L.cell (initWord w₂) := by
            dsimp only [cell']
            split_ifs
            · exact (spec (initWord w₂)).2.2.2.1 ▸ subset_union_right
            · exact (spec (initWord w₂)).2.2.2.1 ▸ subset_union_left
          exact (L.hdisj hinit).mono hsub₁ hsub₂
      hcov := by
        refine eq_univ_of_forall fun p ↦ ?_
        obtain ⟨w₀, hp_w₀⟩ := mem_iUnion.mp (L.hcov ▸ mem_univ p)
        have hp_union : p ∈ U0 w₀ ∪ U1 w₀ := (spec w₀).2.2.2.1.symm ▸ hp_w₀
        rcases hp_union with hp0 | hp1
        · let w : Fin (n + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) w₀ false
          have hw_init : initWord w = w₀ := by
            ext i
            exact Fin.snoc_castSucc (α := fun _ ↦ Bool) false w₀ i
          have hw_last : w (Fin.last n) = false :=
            Fin.snoc_last (α := fun _ ↦ Bool) false w₀
          refine mem_iUnion.mpr ⟨w, ?_⟩
          dsimp only [cell']
          rw [hw_last, hw_init]
          exact hp0
        · let w : Fin (n + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) w₀ true
          have hw_init : initWord w = w₀ := by
            ext i
            exact Fin.snoc_castSucc (α := fun _ ↦ Bool) true w₀ i
          have hw_last : w (Fin.last n) = true :=
            Fin.snoc_last (α := fun _ ↦ Bool) true w₀
          refine mem_iUnion.mpr ⟨w, ?_⟩
          dsimp only [cell']
          rw [hw_last, hw_init]
          exact hp1
      hsurj := fun w z ↦ by
        dsimp only [cell']
        split_ifs
        · exact (spec (initWord w)).2.2.2.2.2.1 z
        · exact (spec (initWord w)).2.2.2.2.1 z
      hlock := fun i hi w p hp q hq hpq ↦ by
        have hsub : cell' w ⊆ L.cell (initWord w) := by
          dsimp only [cell']
          split_ifs
          · exact (spec (initWord w)).2.2.2.1 ▸ subset_union_right
          · exact (spec (initWord w)).2.2.2.1 ▸ subset_union_left
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact L.hlock i hlt (initWord w) p (hsub hp) q (hsub hq) hpq
        · dsimp only [cell'] at hp hq
          cases hw : w (Fin.last i)
          · rw [hw] at hp hq
            exact (spec (initWord w)).2.2.2.2.2.2.1 p hp q hq hpq
          · rw [hw] at hp hq
            exact (spec (initWord w)).2.2.2.2.2.2.2 p hp q hq hpq }

private lemma clopenBundleNext_subset {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}))
    {n : ℕ} (L : ClopenBundleLevel Z K n) (w : Fin (n + 1) → Bool) :
    (clopenBundleNext hKc hopen hno_iso L).cell w ⊆ L.cell (initWord w) := by
  unfold clopenBundleNext
  dsimp only
  cases hw : w (Fin.last n)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact subset_union_left.trans_eq
      (exists_fiberwise_clopen_cantor_lock_step hKc hopen hno_iso n
        (L.hclopen (initWord w)) (L.hsurj (initWord w))).choose_spec.choose_spec.2.2.2.1
  · simp only [↓reduceIte]
    exact subset_union_right.trans_eq
      (exists_fiberwise_clopen_cantor_lock_step hKc hopen hno_iso n
        (L.hclopen (initWord w)) (L.hsurj (initWord w))).choose_spec.choose_spec.2.2.2.1

private noncomputable def clopenBundleTree {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hsurj₀ : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K)
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K})) :
    ∀ n : ℕ, ClopenBundleLevel Z K n
  | 0 =>
    { cell := fun _ ↦ univ
      hclopen := fun _ ↦ isClopen_univ
      hdisj := fun w₁ w₂ hne ↦ False.elim (hne (Subsingleton.elim w₁ w₂))
      hcov := iUnion_const univ
      hsurj := fun _ z ↦
        let ⟨c, hcK⟩ := hsurj₀ z
        ⟨⟨(z, c), hcK⟩, mem_univ _, rfl⟩
      hlock := fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi) }
  | n + 1 =>
    clopenBundleNext hKc hopen hno_iso (clopenBundleTree hKc hopen hsurj₀ hno_iso n)

private lemma clopenBundleTree_succ_subset {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hsurj₀ : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K)
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}))
    (n : ℕ) (w : Fin (n + 1) → Bool) :
    (clopenBundleTree hKc hopen hsurj₀ hno_iso (n + 1)).cell w ⊆
      (clopenBundleTree hKc hopen hsurj₀ hno_iso n).cell (initWord w) :=
  clopenBundleNext_subset hKc hopen hno_iso (clopenBundleTree hKc hopen hsurj₀ hno_iso n) w

/-- **Parametric Brouwer Cantor-bundle trivialization**: let $Z$ be a compact Hausdorff space and
$K \subseteq Z \times (\mathbb{N} \to \mathrm{Bool})$ be a closed subspace whose first-coordinate
projection $\pi_1 : K \to Z$ is open and surjective, such that every fiber
$K(z) = \{c \in \mathbb{N} \to \mathrm{Bool} \mid (z, c) \in K\}$ has no isolated points. Then
there exists a fiberwise homeomorphism $F : K \simeqₜ Z \times (\mathbb{N} \to \mathrm{Bool})$
satisfying $(F p).1 = p.1.1$ for all $p \in K$. -/
theorem exists_fiberwise_cantorBundle_trivialization {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (Z × (ℕ → Bool))} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hsurj₀ : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K)
    (hno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K})) :
    ∃ F : K ≃ₜ (Z × (ℕ → Bool)), ∀ p : K, (F p).1 = p.val.1 := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  let T := clopenBundleTree hKc hopen hsurj₀ hno_iso
  have hex_word (n : ℕ) (p : K) : ∃! w : Fin n → Bool, p ∈ (T n).cell w := by
    obtain ⟨w, hw⟩ := mem_iUnion.mp ((T n).hcov ▸ mem_univ p)
    refine ⟨w, hw, fun w' hw' ↦ ?_⟩
    by_contra hne
    exact disjoint_left.mp ((T n).hdisj (Ne.symm hne)) hw hw'
  let wordAt (n : ℕ) (p : K) : Fin n → Bool := (hex_word n p).exists.choose
  have hwordAt_mem (n : ℕ) (p : K) : p ∈ (T n).cell (wordAt n p) :=
    (hex_word n p).exists.choose_spec
  have hwordAt_eq_of_mem {n : ℕ} {p : K} {w : Fin n → Bool} (hw : p ∈ (T n).cell w) :
      wordAt n p = w :=
    (hex_word n p).unique (hwordAt_mem n p) hw
  have hwordAt_cont (n : ℕ) : Continuous (wordAt n) := by
    rw [continuous_def]
    intro S _
    have hpre : wordAt n ⁻¹' S = ⋃ w ∈ S, (T n).cell w := by
      ext p
      simp only [mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun hpS ↦ ⟨wordAt n p, hpS, hwordAt_mem n p⟩,
        fun ⟨w, hwS, hpw⟩ ↦ hwordAt_eq_of_mem hpw ▸ hwS⟩
    rw [hpre]
    exact isOpen_biUnion fun w _ ↦ ((T n).hclopen w).isOpen
  have hwordAt_compat (n : ℕ) (p : K) : initWord (wordAt (n + 1) p) = wordAt n p :=
    (hwordAt_eq_of_mem (clopenBundleTree_succ_subset hKc hopen hsurj₀ hno_iso n
      (wordAt (n + 1) p) (hwordAt_mem (n + 1) p))).symm
  have hwordAt_le {m n : ℕ} (hle : m ≤ n) (p : K) (i : Fin m) :
      wordAt n p ⟨i.val, i.isLt.trans_le hle⟩ = wordAt m p i := by
    induction hle with
    | refl => rfl
    | @step k hmk ih =>
      have h1 := congr_fun (hwordAt_compat k p) ⟨i.val, i.isLt.trans_le hmk⟩
      exact h1.trans ih
  let bitMap (p : K) (n : ℕ) : Bool := wordAt (n + 1) p (Fin.last n)
  have hbitMap_cont : Continuous bitMap :=
    continuous_pi fun n ↦ (continuous_apply (Fin.last n)).comp (hwordAt_cont (n + 1))
  have hwordAt_eq_bitMap (n : ℕ) (p : K) (i : Fin n) :
      wordAt n p i = bitMap p i.val :=
    hwordAt_le i.isLt p (Fin.last i.val)
  let fwd : K → Z × (ℕ → Bool) := fun p ↦ (p.val.1, bitMap p)
  have hfwd_cont : Continuous fwd :=
    (continuous_fst.comp continuous_subtypeVal).prodMk hbitMap_cont
  have hfwd_inj : Function.Injective fwd := by
    intro p q hpq
    obtain ⟨hz_eq, hbit_eq⟩ := Prod.mk.inj hpq
    apply Subtype.ext
    refine Prod.ext hz_eq (funext fun n ↦ ?_)
    have hw_eq : wordAt (n + 1) p = wordAt (n + 1) q := by
      ext i
      rw [hwordAt_eq_bitMap, hwordAt_eq_bitMap, hbit_eq]
    have hp_cell : p ∈ (T (n + 1)).cell (wordAt (n + 1) p) := hwordAt_mem (n + 1) p
    have hq_cell : q ∈ (T (n + 1)).cell (wordAt (n + 1) p) := by
      rw [hw_eq]
      exact hwordAt_mem (n + 1) q
    exact (T (n + 1)).hlock n (Nat.lt_succ_self n)
      (wordAt (n + 1) p) p hp_cell q hq_cell hz_eq
  have hfwd_surj : Function.Surjective fwd := by
    rintro ⟨z, s⟩
    let F_seq (n : ℕ) : Set K :=
      {p : K | p.val.1 = z} ∩ (T n).cell (fun i : Fin n ↦ s i.val)
    have hF_closed (n : ℕ) : IsClosed (F_seq n) :=
      (isClosed_singleton.preimage (continuous_fst.comp continuous_subtypeVal)).inter
        ((T n).hclopen _).isClosed
    have hF_ne (n : ℕ) : (F_seq n).Nonempty := by
      obtain ⟨p, hp_cell, hpz⟩ := (T n).hsurj (fun i : Fin n ↦ s i.val) z
      exact ⟨p, hpz, hp_cell⟩
    have hF_anti : Antitone F_seq := by
      refine antitone_nat_of_succ_le fun n p ⟨hpz, hp_succ⟩ ↦ ⟨hpz, ?_⟩
      exact clopenBundleTree_succ_subset hKc hopen hsurj₀ hno_iso n
        (fun i : Fin (n + 1) ↦ s i.val) hp_succ
    obtain ⟨p, hp_all⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F_seq (fun n ↦ hF_anti (Nat.le_succ n)) hF_ne (hF_closed 0).isCompact hF_closed
    refine ⟨p, Prod.ext (mem_iInter.mp hp_all 0).1 (funext fun n ↦ ?_)⟩
    have hp_n1 : p ∈ (T (n + 1)).cell (fun i : Fin (n + 1) ↦ s i.val) :=
      (mem_iInter.mp hp_all (n + 1)).2
    have hw_eq := hwordAt_eq_of_mem hp_n1
    exact congr_fun hw_eq (Fin.last n)
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩) hfwd_cont, fun _ ↦ rfl⟩

/-- **Parametric Cantor-bundle trivialization for fibers homeomorphic to Cantor space**: let $Z$ be
a compact Hausdorff space, let $C$ be a topological space homeomorphic to
$\mathbb{N} \to \mathrm{Bool}$, and let $K \subseteq Z \times C$ be a closed subset whose
first-coordinate projection $\pi_1 : K \to Z$ is open and surjective, such that every fiber
$K(z) = \{c \in C \mid (z, c) \in K\}$ has no isolated points. Then there exists a fiberwise
homeomorphism $F : K \simeqₜ Z \times C$ satisfying $(F p).1 = p.1.1$ for all $p \in K$. -/
theorem exists_fiberwise_cantorBundle_trivialization_of_homeomorph {Z C : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [TopologicalSpace C] (heC : Nonempty (C ≃ₜ (ℕ → Bool)))
    {K : Set (Z × C)} (hKc : IsClosed K)
    (hopen : IsOpenMap (fun p : K ↦ p.val.1))
    (hsurj₀ : ∀ z : Z, ∃ c : C, (z, c) ∈ K)
    (hno_iso : ∀ z : Z, ∀ c : {c : C // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : C // (z, c) ∈ K})) :
    ∃ F : K ≃ₜ (Z × C), ∀ p : K, (F p).1 = p.val.1 := by
  obtain ⟨e⟩ := heC
  let eZC : (Z × C) ≃ₜ (Z × (ℕ → Bool)) := (Homeomorph.refl Z).prodCongr e
  let K' : Set (Z × (ℕ → Bool)) := eZC '' K
  have hK'c : IsClosed K' := eZC.isClosed_image.mpr hKc
  let eK : K ≃ₜ K' := eZC.image K
  have hK'open : IsOpenMap (fun p : K' ↦ p.val.1) := by
    have hcomp : (fun p : K' ↦ p.val.1) = (fun q : K ↦ q.val.1) ∘ eK.symm := funext fun p ↦
      (congrArg Prod.fst (eZC.apply_symm_apply p.val)).symm
    rw [hcomp]
    exact hopen.comp eK.symm.isOpenMap
  have hK'surj : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K' := fun z ↦ by
    obtain ⟨c, hcK⟩ := hsurj₀ z
    exact ⟨e c, (z, c), hcK, rfl⟩
  have hK'no_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K'},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K'}) := by
    intro z ⟨c, hcK'⟩ hiso
    have hcz_mem (c' : {c' : ℕ → Bool // (z, c') ∈ K'}) : (z, e.symm c'.val) ∈ K := by
      obtain ⟨⟨z', d⟩, hdK, hpair⟩ := c'.property
      have hz' : z' = z := (Prod.mk.inj hpair).1
      have hdc' : e d = c'.val := (Prod.mk.inj hpair).2
      rw [← hdc', e.symm_apply_apply]
      exact hz' ▸ hdK
    have hcz : (z, e.symm c) ∈ K := hcz_mem ⟨c, hcK'⟩
    let fibMap : {c' : C // (z, c') ∈ K} ≃ₜ {c' : ℕ → Bool // (z, c') ∈ K'} :=
      { toFun := fun c' ↦ ⟨e c'.val, (z, c'.val), c'.property, rfl⟩
        invFun := fun c' ↦ ⟨e.symm c'.val, hcz_mem c'⟩
        left_inv := fun c' ↦ Subtype.ext (e.symm_apply_apply c'.val)
        right_inv := fun c' ↦ Subtype.ext (e.apply_symm_apply c'.val)
        continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hcz_mem }
    have hiso' : IsOpen ({⟨e.symm c, hcz⟩} : Set {c' : C // (z, c') ∈ K}) := by
      have himg : fibMap.symm '' ({⟨c, hcK'⟩} : Set {c' : ℕ → Bool // (z, c') ∈ K'}) =
          {⟨e.symm c, hcz⟩} := by
        rw [image_singleton]
        rfl
      rw [← himg]
      exact fibMap.symm.isOpenMap _ hiso
    exact hno_iso z ⟨e.symm c, hcz⟩ hiso'
  obtain ⟨F', hF'⟩ :=
    exists_fiberwise_cantorBundle_trivialization hK'c hK'open hK'surj hK'no_iso
  refine ⟨(eK.trans F').trans eZC.symm, fun p ↦ ?_⟩
  change (eZC.symm (F' (eK p))).1 = p.val.1
  exact hF' (eK p)

/-- **Bundle-map form of parametric Cantor-bundle trivialization**: let $X$ be a compact space and
$Z$ be a compact Hausdorff space, let $\pi : X \to Z$ be a continuous open surjection whose fibers
have no isolated points, and let $g : X \to (\mathbb{N} \to \mathrm{Bool})$ be a continuous map
injective on each fiber of $\pi$. Then there exists a fiberwise homeomorphism
$F : X \simeqₜ Z \times (\mathbb{N} \to \mathrm{Bool})$ satisfying $(F x).1 = \pi x$ for all
$x \in X$. -/
theorem exists_fiberwise_cantorBundle_trivialization_of_map {X Z : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {π : X → Z} (hπc : Continuous π) (hπo : IsOpenMap π) (hπs : Function.Surjective π)
    {g : X → (ℕ → Bool)} (hgc : Continuous g)
    (hg_inj : ∀ x₁ x₂ : X, π x₁ = π x₂ → g x₁ = g x₂ → x₁ = x₂)
    (hno_iso : ∀ z : Z, ∀ x : {x : X // π x = z},
      ¬ IsOpen ({x} : Set {x : X // π x = z})) :
    ∃ F : X ≃ₜ (Z × (ℕ → Bool)), ∀ x : X, (F x).1 = π x := by
  let e : X → Z × (ℕ → Bool) := fun x ↦ (π x, g x)
  have he_cont : Continuous e := hπc.prodMk hgc
  have he_inj : Function.Injective e := fun x₁ x₂ h ↦ by
    obtain ⟨hπ, hg⟩ := Prod.mk.inj h
    exact hg_inj x₁ x₂ hπ hg
  have he_emb : IsClosedEmbedding e := he_cont.isClosedEmbedding he_inj
  let K : Set (Z × (ℕ → Bool)) := range e
  have hKc : IsClosed K := he_emb.isClosed_range
  let eXK : X ≃ₜ K := he_emb.isEmbedding.toHomeomorph
  have hKopen : IsOpenMap (fun p : K ↦ p.val.1) := by
    have hcomp : (fun p : K ↦ p.val.1) = π ∘ eXK.symm := funext fun p ↦
      (Prod.mk.inj (congrArg Subtype.val (eXK.apply_symm_apply p))).1.symm
    rw [hcomp]
    exact hπo.comp eXK.symm.isOpenMap
  have hKsurj : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K := fun z ↦ by
    obtain ⟨x, rfl⟩ := hπs z
    exact ⟨g x, x, rfl⟩
  have hKno_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}) := by
    intro z ⟨c, x, hx⟩ hiso
    have hxz : π x = z := (Prod.mk.inj hx).1
    have hgcx : g x = c := (Prod.mk.inj hx).2
    let fibMap : {y : X // π y = z} ≃ₜ {d : ℕ → Bool // (z, d) ∈ K} :=
      { toFun := fun y ↦ ⟨g y.val, y.val, Prod.ext y.property rfl⟩
        invFun := fun d ↦
          let y := d.property.choose
          ⟨y, (Prod.mk.inj d.property.choose_spec).1⟩
        left_inv := fun y ↦ by
          apply Subtype.ext
          have hspec :=
            (⟨y.val, Prod.ext y.property rfl⟩ : ∃ x' : X, (π x', g x') = (z, g y.val)).choose_spec
          exact hg_inj _ y.val ((Prod.mk.inj hspec).1.trans y.property.symm) (Prod.mk.inj hspec).2
        right_inv := fun d ↦ Subtype.ext (Prod.mk.inj d.property.choose_spec).2
        continuous_toFun := (hgc.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := by
          have hfib_cont :
              Continuous (fun d : {d : ℕ →
                Bool // (z, d) ∈ K} ↦ eXK.symm ⟨(z, d.val), d.property⟩) :=
            eXK.symm.continuous.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)
          refine Continuous.subtype_mk (hfib_cont.congr fun d ↦ ?_) _
          apply eXK.injective
          rw [eXK.apply_symm_apply]
          exact Subtype.ext d.property.choose_spec.symm }
    have hiso' : IsOpen ({⟨x, hxz⟩} : Set {y : X // π y = z}) := by
      have himg : fibMap.symm '' ({⟨c, x, hx⟩} : Set {d : ℕ → Bool // (z, d) ∈ K}) =
          {⟨x, hxz⟩} := by
        rw [image_singleton]
        congr 1
        apply Subtype.ext
        have hspec := (⟨x, hx⟩ : ∃ x' : X, (π x', g x') = (z, c)).choose_spec
        exact hg_inj _ x
          ((Prod.mk.inj hspec).1.trans hxz.symm) ((Prod.mk.inj hspec).2.trans hgcx.symm)
      rw [← himg]
      exact fibMap.symm.isOpenMap _ hiso
    exact hno_iso z ⟨x, hxz⟩ hiso'
  obtain ⟨F, hF⟩ :=
    exists_fiberwise_cantorBundle_trivialization hKc hKopen hKsurj hKno_iso
  exact ⟨eXK.trans F, fun x ↦ hF (eXK x)⟩

/-- Non-degenerate Cantor bundle witness: the proper clopen subset
$K = \{(z, c) \mid z(0) = \mathrm{true} \implies c(0) = \mathrm{true}\}$ of
$(\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathrm{Bool})$ has distinct non-isolated
fibers and open surjective first projection, and hence admits a fiberwise homeomorphism
$F : K \simeqₜ (\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathrm{Bool})$. -/
theorem exists_nontrivial_cantorBundle_trivialization_witness :
    let Z := ℕ → Bool
    ∃ K : Set (Z × (ℕ → Bool)),
      K.Nonempty ∧ K ≠ univ ∧
      (∃ z₁ z₂ : Z, ∃ c : ℕ → Bool, (z₁, c) ∈ K ∧ (z₂, c) ∉ K) ∧
      IsClosed K ∧ IsOpenMap (fun p : K ↦ p.val.1) ∧
      (∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K) ∧
      (∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
        ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K})) ∧
      ∃ F : K ≃ₜ (Z × (ℕ → Bool)), ∀ p : K, (F p).1 = p.val.1 := by
  let Z := ℕ → Bool
  let K : Set (Z × (ℕ → Bool)) := {p | p.1 0 = true → p.2 0 = true}
  have hK_eq : K =
      ((fun p : Z × (ℕ → Bool) ↦ p.1 0) ⁻¹' {false}) ∪
        ((fun p : Z × (ℕ → Bool) ↦ p.2 0) ⁻¹' {true}) := by
    ext ⟨z, c⟩
    simp only [K, mem_ofPred_eq, mem_union, mem_preimage, mem_singleton_iff]
    cases hz : z 0 <;> cases hc : c 0 <;> simp
  have hK_clopen : IsClopen K := by
    rw [hK_eq]
    exact ((isClopen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply 0).comp continuous_fst)).union
      ((isClopen_discrete ({true} : Set Bool)).preimage
        ((continuous_apply 0).comp continuous_snd))
  have hK_ne : K.Nonempty := ⟨(fun _ ↦ false, fun _ ↦ false), fun h ↦ by cases h⟩
  have hK_ne_univ : K ≠ univ := by
    intro h
    have hmem : (fun _ : ℕ ↦ true, fun _ : ℕ ↦ false) ∈ K := h ▸ mem_univ _
    exact Bool.false_ne_true (hmem rfl)
  have hK_fib_diff : ∃ z₁ z₂ : Z, ∃ c : ℕ → Bool, (z₁, c) ∈ K ∧ (z₂, c) ∉ K :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun _ ↦ false,
      fun h ↦ False.elim (Bool.false_ne_true h), fun h ↦ Bool.false_ne_true (h rfl)⟩
  have hK_open : IsOpenMap (fun p : K ↦ p.val.1) := by
    have hcomp : (fun p : K ↦ p.val.1) = Prod.fst ∘ (Subtype.val : K → Z × (ℕ → Bool)) := rfl
    rw [hcomp]
    exact isOpenMap_fst.comp hK_clopen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hK_surj : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K := fun _ ↦
    ⟨fun _ ↦ true, fun _ ↦ rfl⟩
  have hK_no_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}) := by
    classical
    intro z ⟨c, hcK⟩ hiso
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hiso
    have hcU : c ∈ U := by
      have : (⟨c, hcK⟩ : {c : ℕ → Bool // (z, c) ∈ K}) ∈ Subtype.val ⁻¹' U := by
        rw [hU_eq]; exact mem_singleton _
      exact this
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo c hcU
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (insert 0 I)
    have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ Finset.mem_insert_self 0 I)
    have hnI : n ∉ I := fun h ↦ hn (Finset.mem_insert_of_mem h)
    let c' : ℕ → Bool := Function.update c n (!c n)
    have hc'0 : c' 0 = c 0 := Function.update_of_ne hn0.symm _ _
    have hc'K : (z, c') ∈ K := fun hz0 ↦ by change c' 0 = true; rw [hc'0]; exact hcK hz0
    have hc'U : c' ∈ U := hIu fun i hi ↦ by
      have hin : i ≠ n := fun h ↦ hnI (h ▸ hi)
      simpa [c', Function.update_of_ne hin] using (hu i hi).2
    have hpre : (⟨c', hc'K⟩ : {c : ℕ → Bool // (z, c) ∈ K}) ∈ Subtype.val ⁻¹' U := hc'U
    rw [hU_eq] at hpre
    have hcc' : c' = c := congrArg Subtype.val (mem_singleton_iff.mp hpre)
    simpa [c'] using congr_fun hcc' n
  obtain ⟨F, hF⟩ :=
    exists_fiberwise_cantorBundle_trivialization hK_clopen.isClosed hK_open hK_surj hK_no_iso
  exact ⟨K, hK_ne, hK_ne_univ, hK_fib_diff, hK_clopen.isClosed, hK_open, hK_surj, hK_no_iso, F, hF⟩

end CantorBundleTrivialization

end TopologicalSpace
