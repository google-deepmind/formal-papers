/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S5a
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Restriction
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S7
import Mathlib.Data.Set.Card

/-!
# Graph Minors IX, Section 5 (Part B): One-Point Extensions, Contractions, and (5.3)–(5.5)

This file formalizes (5.3), (5.4), and (5.5) from Section 5 of
N. Robertson and P. D. Seymour, *Graph Minors. IX. Disjoint crossed paths*,
J. Combin. Theory Ser. B **49** (1990) 40–77 (pages 53–55):
- `(5.3)` (`theorem_5_3`, page 53): if `Q` is an induced `Ω`-path in `(K, Ω)` with ends `a, b`
  such that `Ω(a, b) = ∅` and `Ω̄ - {a, b}` catches `K \ V(Q)`, and `(K, Ω₁)` has a cross where
  `Ω₁` extends `Ω` by an internal vertex `r` of `Q` with `(a, r, b)` clockwise, then `(K, Ω)` has
  a cross or tripod.
- `(5.4)` (`theorem_5_4`, page 54): if `(G, Ω)` is internally 4-connected, `Q` is a separating
  `Ω`-path with separation `(G₁, G₂)`, and `(G \ V(G₂), Ω | V(G \ V(G₂)))` has a tripod, then
  `(G₁, Ω | V(G₁))` has a cross.
- `(5.5)` (`theorem_5_5`, pages 54–55): combines `(5.2)`, `(5.3)`, and `(5.4)` to produce a
  non-separating `Ω`-path `P ≤ G₁`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM09

open Set Function Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM06

universe u v

variable {α : Type u} {β : Type v}

/-! ## Restrictions and one-point extensions of cyclic permutations -/

namespace CyclicPerm

variable {Ω : CyclicPerm α}

/-- If `Ω₁` extends `Ω` by a single point `r ∉ Ω.bar` with `(a, r, b)` `Ω₁`-clockwise and
`Ω(a, b) = ∅`, then `Ω₁(a, b) = {r}`, `Ω₁(a, r) = ∅`, `Ω₁(r, b) = ∅`, and
`Ω₁(b, a) = Ω(b, a) = Ω.bar \ {a, b}`. -/
theorem extension_intervals {Ω₁ : CyclicPerm α} {a b r : α}
    (hbar₁ : Ω₁.bar = Ω.bar ∪ {r})
    (hrest : Ω₁.IsRestriction Ω.bar Ω)
    (hab_empty : Ω.interval a b = ∅)
    (harb : Ω₁.IsClockwise3 a r b) :
    Ω₁.interval a b = {r} ∧
      Ω₁.interval a r = ∅ ∧
      Ω₁.interval r b = ∅ ∧
      Ω₁.interval b a = Ω.interval b a ∧
      Ω.interval b a = Ω.bar \ {a, b} := by
  have harb_iff := Ω₁.isClockwise3_iff.mp harb
  have hab_ne : a ≠ b := harb_iff.2.1
  have har_ne : a ≠ r := harb_iff.1
  have hrb_ne : r ≠ b := harb_iff.2.2.1
  have hr_bar₁ : r ∈ Ω₁.bar := by rw [hbar₁]; exact Or.inr rfl
  have hr_in_ab : r ∈ Ω₁.interval a b := by
    refine ⟨⟨hr_bar₁, ?_⟩, harb⟩
    simp [har_ne.symm, hrb_ne]
  have ha_bar : a ∈ Ω.bar := by
    have ha₁ : a ∈ Ω₁.bar := harb_iff.2.2.2.1
    rw [hbar₁] at ha₁
    rcases ha₁ with ha | rfl
    · exact ha
    · exact (har_ne rfl).elim
  have hb_bar : b ∈ Ω.bar := by
    have hb₁ : b ∈ Ω₁.bar := harb_iff.2.2.2.2.2.1
    rw [hbar₁] at hb₁
    rcases hb₁ with hb | rfl
    · exact hb
    · exact (hrb_ne rfl).elim
  have hint_ab : Ω₁.interval a b = {r} := by
    ext x
    simp only [mem_singleton_iff]
    refine ⟨fun hx => ?_, fun h => h ▸ hr_in_ab⟩
    have hx_bar₁ : x ∈ Ω₁.bar := hx.1.1
    rw [hbar₁] at hx_bar₁
    rcases hx_bar₁ with hx_bar | rfl
    · exfalso
      have hx_in : x ∈ Ω.interval a b := by
        rw [hrest.interval_eq ha_bar hb_bar]
        exact ⟨hx, hx_bar⟩
      rw [hab_empty] at hx_in
      exact hx_in
    · rfl
  have hunion_r := Ω₁.interval_eq_union_of_mem hr_in_ab
  rw [hint_ab] at hunion_r
  have hint_ar : Ω₁.interval a r = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hx_r : x ∈ ({r} : Set α) := by
      rw [hunion_r]
      exact Or.inl (Or.inl hx)
    rw [mem_singleton_iff] at hx_r
    exact Ω₁.not_mem_interval_right a r (hx_r ▸ hx)
  have hint_rb : Ω₁.interval r b = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hx_r : x ∈ ({r} : Set α) := by
      rw [hunion_r]
      exact Or.inr hx
    rw [mem_singleton_iff] at hx_r
    exact Ω₁.not_mem_interval_left r b (hx_r ▸ hx)
  have hint_ba_bar : Ω.interval b a = Ω.bar \ {a, b} := by
    have hun := Ω.interval_union_interval_swap ha_bar hb_bar hab_ne
    rwa [hab_empty, empty_union] at hun
  have hint_ba₁ : Ω₁.interval b a = Ω.interval b a := by
    ext x
    constructor
    · intro hx
      have hx_ne_r : x ≠ r := fun h =>
        disjoint_left.mp (Ω₁.disjoint_interval_swap a b) (h ▸ hr_in_ab) hx
      have hx_bar₁ : x ∈ Ω₁.bar := hx.1.1
      rw [hbar₁] at hx_bar₁
      rcases hx_bar₁ with hx_bar | rfl
      · rw [hrest.interval_eq hb_bar ha_bar]
        exact ⟨hx, hx_bar⟩
      · exact (hx_ne_r rfl).elim
    · intro hx
      have hx' := hx
      rw [hrest.interval_eq hb_bar ha_bar] at hx'
      exact hx'.1
  exact ⟨hint_ab, hint_ar, hint_rb, hint_ba₁, hint_ba_bar⟩

theorem Crosses.interval_nonempty {s₁ t₁ s₂ t₂ : α} (h : Ω.Crosses s₁ t₁ s₂ t₂) :
    (Ω.interval s₁ t₁).Nonempty ∧ (Ω.interval t₁ s₁).Nonempty := by
  rcases Ω.crosses_iff_interval.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨s₂, h1⟩, ⟨t₂, h2⟩⟩
  · exact ⟨⟨t₂, h1⟩, ⟨s₂, h2⟩⟩

theorem Crosses.not_interval_empty {s₁ t₁ s₂ t₂ : α}
    (hempty : Ω.interval s₁ t₁ = ∅ ∨ Ω.interval t₁ s₁ = ∅) :
    ¬ Ω.Crosses s₁ t₁ s₂ t₂ := by
  intro hcr
  obtain ⟨hne1, hne2⟩ := hcr.interval_nonempty
  rcases hempty with h1 | h2
  · rw [h1] at hne1; exact not_nonempty_empty hne1
  · rw [h2] at hne2; exact not_nonempty_empty hne2

/-- If `{s₁, t₁}` crosses `{s₂, t₂}` in `Ω` and `e₀ ∈ Ω.bar \ {s₂, t₂}`, then either `{e₀, s₁}`
or `{e₀, t₁}` crosses `{s₂, t₂}` in `Ω`. -/
theorem Crosses.left_or_right_of_notMem {s₁ t₁ s₂ t₂ e₀ : α}
    (hcr : Ω.Crosses s₁ t₁ s₂ t₂) (he₀ : e₀ ∈ Ω.bar) (he₀_not : e₀ ∉ ({s₂, t₂} : Set α)) :
    Ω.Crosses e₀ s₁ s₂ t₂ ∨ Ω.Crosses e₀ t₁ s₂ t₂ := by
  by_cases he₀_s₁ : e₀ = s₁
  · subst he₀_s₁; exact Or.inr hcr
  by_cases he₀_t₁ : e₀ = t₁
  · subst he₀_t₁; exact Or.inl hcr.swap_left
  have haux : ∀ {u₁ v₁ u₂ v₂ : α},
      u₂ ∈ Ω.interval u₁ v₁ → v₂ ∈ Ω.interval v₁ u₁ →
      u₂ ≠ e₀ → e₀ ∈ Ω.interval u₁ v₁ →
      Ω.Crosses e₀ u₁ u₂ v₂ ∨ Ω.Crosses e₀ v₁ u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ hu₂ hv₂ hu₂_ne he₀_int
    have hunion := Ω.interval_eq_union_of_mem he₀_int
    have hu₂' : u₂ ∈ Ω.interval u₁ e₀ ∪ {e₀} ∪ Ω.interval e₀ v₁ := hunion ▸ hu₂
    have hv₁_e₀u₁ : v₁ ∈ Ω.interval e₀ u₁ := Ω.mem_interval_rotate_left he₀_int
    have hu₁_v₁e₀ : u₁ ∈ Ω.interval v₁ e₀ := Ω.mem_interval_rotate_right he₀_int
    rcases hu₂' with (hu₂_left | h_eq) | hu₂_right
    · left
      have hv₂' : v₂ ∈ Ω.interval e₀ u₁ :=
        (Ω.interval_subset_interval_right hv₁_e₀u₁) hv₂
      exact Ω.crosses_iff_interval.mpr (Or.inr ⟨hv₂', hu₂_left⟩)
    · exact (hu₂_ne (mem_singleton_iff.mp h_eq)).elim
    · right
      have hv₂' : v₂ ∈ Ω.interval v₁ e₀ :=
        (Ω.interval_subset_interval_left hu₁_v₁e₀) hv₂
      exact Ω.crosses_iff_interval.mpr (Or.inl ⟨hu₂_right, hv₂'⟩)
  have hs₂_ne : s₂ ≠ e₀ := fun h => he₀_not (by simp [h])
  have ht₂_ne : t₂ ≠ e₀ := fun h => he₀_not (by simp [h])
  have hs₁_bar : s₁ ∈ Ω.bar := by
    rcases Ω.crosses_iff_interval.mp hcr with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Ω.isClockwise3_iff.mp h1.2).2.2.2.1
    · exact (Ω.isClockwise3_iff.mp h1.2).2.2.2.1
  have ht₁_bar : t₁ ∈ Ω.bar := by
    rcases Ω.crosses_iff_interval.mp hcr with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Ω.isClockwise3_iff.mp h1.2).2.2.2.2.2.1
    · exact (Ω.isClockwise3_iff.mp h1.2).2.2.2.2.2.1
  have hs₁t₁_ne : s₁ ≠ t₁ := by
    rcases Ω.crosses_iff_interval.mp hcr with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Ω.isClockwise3_iff.mp h1.2).2.1
    · exact (Ω.isClockwise3_iff.mp h1.2).2.1
  rcases Ω.mem_interval_or_interval_swap hs₁_bar ht₁_bar he₀ hs₁t₁_ne he₀_s₁ he₀_t₁ with
    he₀_st | he₀_ts
  · rcases Ω.crosses_iff_interval.mp hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact haux h1 h2 hs₂_ne he₀_st
    · rcases haux h1 h2 ht₂_ne he₀_st with h | h
      · exact Or.inl h.swap_right
      · exact Or.inr h.swap_right
  · rcases Ω.crosses_iff_interval.mp hcr.swap_left with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (haux h1 h2 hs₂_ne he₀_ts).symm
    · rcases haux h1 h2 ht₂_ne he₀_ts with h | h
      · exact Or.inr h.swap_right
      · exact Or.inl h.swap_right

end CyclicPerm

/-! ## Proof of (5.3) (page 53) -/

namespace Society

variable (S : Society α β)

/-- If `(K, Ω₁)` extends `(K, Ω)` by `r ∉ Ω.bar`, and `{M₁, M₂}` is a cross in `S₁` with ends
`u₁, v₁` and `u₂, v₂` while `S` has no cross, then `r ∈ {u₁, v₁, u₂, v₂}`. -/
theorem mem_ends_of_isCross_of_not_hasCross {S₁ : Society α β} {r : α}
    (hG₁ : S₁.G = S.G)
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hno_cross : ¬ ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂)
    {M₁ M₂ : Graph α β} {u₁ v₁ u₂ v₂ : α}
    (hdisj : Disjoint V(M₁) V(M₂))
    (hM₁ : S₁.IsOmegaPathWithEnds M₁ u₁ v₁)
    (hM₂ : S₁.IsOmegaPathWithEnds M₂ u₂ v₂)
    (hcr : S₁.Ω.Crosses u₁ v₁ u₂ v₂) :
    r ∈ ({u₁, v₁, u₂, v₂} : Set α) := by
  by_contra hr_not
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hr_not
  have hmem_bar : ∀ {x : α}, x ∈ S₁.Ω.bar → x ≠ r → x ∈ S.Ω.bar := by
    intro x hx hne
    rw [hbar₁] at hx
    rcases hx with hx | rfl
    · exact hx
    · exact (hne rfl).elim
  have hu₁ : u₁ ∈ S.Ω.bar := hmem_bar hM₁.2.2.1 (Ne.symm hr_not.1)
  have hv₁ : v₁ ∈ S.Ω.bar := hmem_bar hM₁.2.2.2 (Ne.symm hr_not.2.1)
  have hu₂ : u₂ ∈ S.Ω.bar := hmem_bar hM₂.2.2.1 (Ne.symm hr_not.2.2.1)
  have hv₂ : v₂ ∈ S.Ω.bar := hmem_bar hM₂.2.2.2 (Ne.symm hr_not.2.2.2)
  have hcr_S : S.Ω.Crosses u₁ v₁ u₂ v₂ :=
    (hrest.crosses_iff.mpr ⟨hu₁, hv₁, hu₂, hv₂, hcr⟩)
  exact hno_cross ⟨M₁, M₂, hdisj, u₁, v₁, u₂, v₂,
    ⟨hG₁ ▸ hM₁.1, hM₁.2.1, hu₁, hv₁⟩,
    ⟨hG₁ ▸ hM₂.1, hM₂.2.1, hu₂, hv₂⟩, hcr_S⟩

/-- Helper for Claim (1) of (5.3): in a minimal cross `{P₁, P₂}` of `S₁`, if `A ≤ Q₁` is a path
from `e₀` to `a' ∈ V(P₁)` meeting `V(P₁) ∪ V(P₂)` only at `a'`, and `P₁` splits at `a'` into `S_p`
(to `u₁`) and `T_p` (to `v₁`) such that `{e₀, u₁}` crosses `{s₂, t₂}`, we obtain a contradiction
assuming `e₀ ∉ {u₁, v₁, s₂, t₂}` and `S` has no cross. -/
private theorem contradiction_of_branch {S₁ : Society α β} {Q Q₁ Q₂ P₁ P₂ A S_p T_p : Graph α β}
    {e₀ e₁ r s₂ t₂ a' u₁ v₁ : α}
    (hG₁ : S₁.G = S.G)
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hno_cross : ¬ ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂)
    (hQ : S.IsOmegaPathWithEnds Q e₀ e₁)
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {e₀, e₁})
    (hre₁_empty : S₁.Ω.interval r e₁ = ∅ ∨ S₁.Ω.interval e₁ r = ∅)
    (hsep_Q : IsGraphSeparation Q Q₁ Q₂)
    (hinter_Q : V(Q₁) ∩ V(Q₂) = {r})
    (he₁_Q₂ : e₁ ∈ V(Q₂))
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁_le : P₁ ≤ S.G)
    (hP₂ : S₁.IsOmegaPathWithEnds P₂ s₂ t₂)
    (hmin : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' →
      subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q ≤
        subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q →
      V(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) ∧
      E(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q))
    (hA_Q₁ : A ≤ Q₁)
    (hA_path : IsGraphPathWithEnds S.G A e₀ a')
    (hA_inter : V(A) ∩ (V(P₁) ∪ V(P₂)) = {a'})
    (hSp_le : S_p ≤ P₁) (hTp_le : T_p ≤ P₁)
    (hSp_path : IsGraphPathWithEnds S.G S_p a' u₁)
    (hTp_path : IsGraphPathWithEnds S.G T_p a' v₁)
    (hinter_ST : V(S_p) ∩ V(T_p) = {a'})
    (hdisj_EST : Disjoint E(S_p) E(T_p))
    (hu₁_bar : u₁ ∈ S₁.Ω.bar) (hv₁_bar : v₁ ∈ S₁.Ω.bar)
    (hu₁v₁_ne : u₁ ≠ v₁) (he₀_u₁ : e₀ ≠ u₁) (he₀_v₁ : e₀ ≠ v₁)
    (hcr_uv : S₁.Ω.Crosses u₁ v₁ s₂ t₂)
    (hcr_e₀u₁ : S₁.Ω.Crosses e₀ u₁ s₂ t₂) : False := by
  have hA_Q : A ≤ Q := hA_Q₁.trans hsep_Q.1
  have hinter_AS : V(A) ∩ V(S_p) = {a'} := by
    apply Subset.antisymm
    · intro z ⟨hzA, hzS⟩
      have : z ∈ V(A) ∩ (V(P₁) ∪ V(P₂)) := ⟨hzA, Or.inl (hSp_le.vertexSet_mono hzS)⟩
      rwa [hA_inter] at this
    · rintro z rfl
      exact ⟨hA_path.right_mem, hSp_path.left_mem⟩
  let P' := subgraphUnion S.G A S_p
  have hP'_path : IsGraphPathWithEnds S.G P' e₀ u₁ :=
    hA_path.subgraphUnion hSp_path hinter_AS
  have he₀_bar₁ : e₀ ∈ S₁.Ω.bar := by
    rw [hbar₁]; exact Or.inl hQ.2.2.1
  have hP'_ends : S₁.IsOmegaPathWithEnds P' e₀ u₁ :=
    ⟨hG₁.symm ▸ hP'_path, he₀_u₁, he₀_bar₁, hu₁_bar⟩
  have hdisj_P'P₂ : Disjoint V(P') V(P₂) := by
    rw [vertexSet_subgraphUnion, disjoint_union_left]
    refine ⟨disjoint_left.mpr fun z hzA hzP₂ => ?_, hdisj_P.mono_left hSp_le.vertexSet_mono⟩
    have hz_a' : z = a' := by
      have : z ∈ V(A) ∩ (V(P₁) ∪ V(P₂)) := ⟨hzA, Or.inr hzP₂⟩
      rwa [hA_inter, mem_singleton_iff] at this
    subst hz_a'
    exact disjoint_left.mp hdisj_P (hSp_le.vertexSet_mono hSp_path.left_mem) hzP₂
  have hcr_P'P₂ : S₁.IsCross P' P₂ :=
    ⟨hdisj_P'P₂, e₀, u₁, s₂, t₂, hP'_ends, hP₂, hcr_e₀u₁⟩
  have hP₂_le : P₂ ≤ S.G := hG₁ ▸ hP₂.1.le
  have hQ_le : Q ≤ S.G := hQ.1.le
  have hP'_le : P' ≤ S.G := hP'_path.le
  have hU'_le : subgraphUnion S.G (subgraphUnion S.G P' P₂) Q ≤
      subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q := by
    have hU_le : subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q ≤ S.G :=
      subgraphUnion_le (subgraphUnion_le hP₁_le hP₂_le) hQ_le
    have hP₁_U : P₁ ≤ subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q :=
      (le_subgraphUnion_left hP₁_le hP₂_le).trans
        (le_subgraphUnion_left (subgraphUnion_le hP₁_le hP₂_le) hQ_le)
    have hP₂_U : P₂ ≤ subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q :=
      (le_subgraphUnion_right hP₁_le hP₂_le).trans
        (le_subgraphUnion_left (subgraphUnion_le hP₁_le hP₂_le) hQ_le)
    have hQ_U : Q ≤ subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q :=
      le_subgraphUnion_right (subgraphUnion_le hP₁_le hP₂_le) hQ_le
    have hP'_U : P' ≤ subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q :=
      (subgraphUnion_le_iff hA_path.le hSp_path.le hU_le).mpr
        ⟨hA_Q.trans hQ_U, hSp_le.trans hP₁_U⟩
    have hP'P₂_U : subgraphUnion S.G P' P₂ ≤ subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q :=
      (subgraphUnion_le_iff hP'_le hP₂_le hU_le).mpr ⟨hP'_U, hP₂_U⟩
    exact (subgraphUnion_le_iff (subgraphUnion_le hP'_le hP₂_le) hQ_le hU_le).mpr
      ⟨hP'P₂_U, hQ_U⟩
  obtain ⟨hV_eq, hE_eq⟩ := hmin P' P₂ hcr_P'P₂ hU'_le
  -- Deduce `T_p ≤ Q`.
  have hVT_Q : V(T_p) ⊆ V(Q) := by
    intro z hzT
    have hz_in : z ∈ V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) :=
      Or.inl (Or.inl (hTp_le.vertexSet_mono hzT))
    rw [← hV_eq] at hz_in
    change z ∈ (V(A) ∪ V(S_p)) ∪ V(P₂) ∪ V(Q) at hz_in
    rcases hz_in with ((hzA | hzS) | hzP₂) | hzQ
    · exact hA_Q.vertexSet_mono hzA
    · have hza' : z = a' := by
        have : z ∈ V(S_p) ∩ V(T_p) := ⟨hzS, hzT⟩
        rwa [hinter_ST, mem_singleton_iff] at this
      exact hza' ▸ hA_Q.vertexSet_mono hA_path.right_mem
    · exact (disjoint_left.mp hdisj_P (hTp_le.vertexSet_mono hzT) hzP₂).elim
    · exact hzQ
  have hET_Q : E(T_p) ⊆ E(Q) := by
    intro e heT
    have he_in : e ∈ E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) := by
      rw [edgeSet_subgraphUnion (subgraphUnion_le hP₁_le hP₂_le) hQ_le,
        edgeSet_subgraphUnion hP₁_le hP₂_le]
      exact Or.inl (Or.inl (hTp_le.edgeSet_mono heT))
    rw [← hE_eq, edgeSet_subgraphUnion (subgraphUnion_le hP'_le hP₂_le) hQ_le,
      edgeSet_subgraphUnion hP'_le hP₂_le, edgeSet_subgraphUnion hA_path.le hSp_path.le] at he_in
    rcases he_in with ((heA | heS) | heP₂) | heQ
    · exact hA_Q.edgeSet_mono heA
    · exact (disjoint_left.mp hdisj_EST heS heT).elim
    · obtain ⟨x, y, hxy₁⟩ := T_p.exists_isLink_of_mem_edgeSet heT
      obtain ⟨u, v, huv₂⟩ := P₂.exists_isLink_of_mem_edgeSet heP₂
      have heq := (hxy₁.mono hTp_path.le).left_eq_or_eq (huv₂.mono hP₂_le)
      have hx_P₂ : x ∈ V(P₂) := by
        rcases heq with rfl | rfl
        · exact huv₂.left_mem
        · exact huv₂.right_mem
      exact (disjoint_left.mp hdisj_P (hTp_le.vertexSet_mono hxy₁.left_mem) hx_P₂).elim
    · exact heQ
  have hTp_Q : T_p ≤ Q := by
    rw [(Compatible.of_le_le hTp_path.le hQ_le).le_iff]
    exact ⟨hVT_Q, hET_Q⟩
  have hTp_path_Q : IsGraphPathWithEnds Q T_p a' v₁ := hTp_path.of_le hTp_Q
  -- Since `S₁.IsCross P' P₂`, `r ∈ {e₀, u₁, s₂, t₂}`; thus `r ∈ V(P₁) → r = u₁`.
  have hr_in_ends : r ∈ ({e₀, u₁, s₂, t₂} : Set α) :=
    S.mem_ends_of_isCross_of_not_hasCross hG₁ hbar₁ hrest hno_cross
      hdisj_P'P₂ hP'_ends hP₂ hcr_e₀u₁
  have hr_eq_u₁_of_P₁ : r ∈ V(P₁) → r = u₁ := by
    intro hr_P₁
    rcases hr_in_ends with rfl | rfl | rfl | rfl
    · exact (hr_Q.2 (by simp)).elim
    · rfl
    · exact (disjoint_left.mp hdisj_P hr_P₁ hP₂.1.left_mem).elim
    · exact (disjoint_left.mp hdisj_P hr_P₁ hP₂.1.right_mem).elim
  -- Now `v₁ ∈ V(Q) ∩ S₁.Ω.bar`, so `v₁ ∈ {e₀, e₁, r}`.
  have hv₁_Q : v₁ ∈ V(Q) := hVT_Q hTp_path.right_mem
  have hv₁_bar' : v₁ ∈ S.Ω.bar ∪ {r} := hbar₁ ▸ hv₁_bar
  rcases hv₁_bar' with hv₁_S | rfl
  · have hv₁_ends : v₁ ∈ ({e₀, e₁} : Set α) := by
      by_contra hnot
      have hv₁_int : v₁ ∈ pathInternalVerts S.G Q := by
        rw [hQ.1.pathInternalVerts_eq]
        exact ⟨hv₁_Q, hnot⟩
      exact disjoint_left.mp hno_int hv₁_int hv₁_S
    rcases hv₁_ends with rfl | rfl
    · exact he₀_v₁ rfl
    · -- `v₁ = e₁`: `T_p` is a path in `Q` from `a' ∈ V(Q₁)` to `e₁ ∈ V(Q₂)`, so `r ∈ V(T_p)`.
      have ha'_Q₁ : a' ∈ V(Q₁) := hA_Q₁.vertexSet_mono hA_path.right_mem
      obtain ⟨z, hzT, hz_inter⟩ :=
        exists_mem_inter_of_isGraphPathWithEnds hsep_Q hTp_path_Q ha'_Q₁ he₁_Q₂
      rw [hinter_Q, mem_singleton_iff] at hz_inter
      have hr_u₁ : r = u₁ := hr_eq_u₁_of_P₁ (hTp_le.vertexSet_mono (hz_inter ▸ hzT))
      exact CyclicPerm.Crosses.not_interval_empty hre₁_empty (hr_u₁.symm ▸ hcr_uv)
  · -- `v₁ = r`: then `r ∈ V(T_p) ⊆ V(P₁)`, so `r = u₁ = v₁`, contradicting `u₁ ≠ v₁`.
    have hr_u₁ : v₁ = u₁ := hr_eq_u₁_of_P₁ (hTp_le.vertexSet_mono hTp_path.right_mem)
    exact hu₁v₁_ne hr_u₁.symm

/-- Helper for Claim (1) of (5.3) when `a' ∈ V(P₁)`. -/
private theorem end_mem_of_hit_left {S₁ : Society α β} {Q Q₁ Q₂ P₁ P₂ A : Graph α β}
    {e₀ e₁ r s₁ t₁ s₂ t₂ a' : α}
    (hG₁ : S₁.G = S.G)
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hno_cross : ¬ ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂)
    (hQ : S.IsOmegaPathWithEnds Q e₀ e₁)
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {e₀, e₁})
    (hre₁_empty : S₁.Ω.interval r e₁ = ∅ ∨ S₁.Ω.interval e₁ r = ∅)
    (hsep_Q : IsGraphSeparation Q Q₁ Q₂)
    (hinter_Q : V(Q₁) ∩ V(Q₂) = {r})
    (he₁_Q₂ : e₁ ∈ V(Q₂))
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁ : S₁.IsOmegaPathWithEnds P₁ s₁ t₁)
    (hP₂ : S₁.IsOmegaPathWithEnds P₂ s₂ t₂)
    (hcr : S₁.Ω.Crosses s₁ t₁ s₂ t₂)
    (hmin : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' →
      subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q ≤
        subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q →
      V(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) ∧
      E(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q))
    (hA_Q₁ : A ≤ Q₁)
    (hA_path : IsGraphPathWithEnds S.G A e₀ a')
    (hA_inter : V(A) ∩ (V(P₁) ∪ V(P₂)) = {a'})
    (ha'_P₁ : a' ∈ V(P₁)) :
    e₀ ∈ ({s₁, t₁, s₂, t₂} : Set α) := by
  by_contra he₀_not
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at he₀_not
  have hP₁_G : IsGraphPathWithEnds S.G P₁ s₁ t₁ := hG₁ ▸ hP₁.1
  obtain ⟨S_p, T_p, hSp_le, hTp_le, hSp_P₁, hTp_P₁, _, hinter_ST, hdisj_EST⟩ :=
    hP₁_G.exists_split_at ha'_P₁
  have hSp_G : IsGraphPathWithEnds S.G S_p a' s₁ := (hSp_P₁.mono hP₁_G.le).symm
  have hTp_G : IsGraphPathWithEnds S.G T_p a' t₁ := hTp_P₁.mono hP₁_G.le
  have he₀_bar₁ : e₀ ∈ S₁.Ω.bar := by rw [hbar₁]; exact Or.inl hQ.2.2.1
  have he₀_not_2 : e₀ ∉ ({s₂, t₂} : Set α) := by
    simp [he₀_not.2.2.1, he₀_not.2.2.2]
  rcases hcr.left_or_right_of_notMem he₀_bar₁ he₀_not_2 with hcr_s₁ | hcr_t₁
  · exact S.contradiction_of_branch hG₁ hbar₁ hrest hno_cross hQ hno_int hr_Q hre₁_empty
      hsep_Q hinter_Q he₁_Q₂ hdisj_P hP₁_G.le hP₂ hmin hA_Q₁ hA_path hA_inter
      hSp_le hTp_le hSp_G hTp_G hinter_ST hdisj_EST
      hP₁.2.2.1 hP₁.2.2.2 hP₁.2.1 he₀_not.1 he₀_not.2.1 hcr hcr_s₁
  · exact S.contradiction_of_branch hG₁ hbar₁ hrest hno_cross hQ hno_int hr_Q hre₁_empty
      hsep_Q hinter_Q he₁_Q₂ hdisj_P hP₁_G.le hP₂ hmin hA_Q₁ hA_path hA_inter
      hTp_le hSp_le hTp_G hSp_G (inter_comm V(T_p) V(S_p) ▸ hinter_ST) hdisj_EST.symm
      hP₁.2.2.2 hP₁.2.2.1 hP₁.2.1.symm he₀_not.2.1 he₀_not.1 hcr.swap_left hcr_t₁

/-- General end-membership lemma for Claim (1) of (5.3): for an `Ω`-path `Q` with ends `e₀, e₁`
satisfying `S₁.Ω.interval r e₁ = ∅ ∨ S₁.Ω.interval e₁ r = ∅`, either `S` has a cross or
`e₀ ∈ {s₁, t₁, s₂, t₂}`. -/
private theorem end_mem_of_minimal_cross {S₁ : Society α β} {Q P₁ P₂ : Graph α β}
    {e₀ e₁ r s₁ t₁ s₂ t₂ : α}
    (hG₁ : S₁.G = S.G)
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hno_cross : ¬ ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂)
    (hQ : S.IsOmegaPathWithEnds Q e₀ e₁)
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {e₀, e₁})
    (hre₁_empty : S₁.Ω.interval r e₁ = ∅ ∨ S₁.Ω.interval e₁ r = ∅)
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁ : S₁.IsOmegaPathWithEnds P₁ s₁ t₁)
    (hP₂ : S₁.IsOmegaPathWithEnds P₂ s₂ t₂)
    (hcr : S₁.Ω.Crosses s₁ t₁ s₂ t₂)
    (hmin : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' →
      subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q ≤
        subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q →
      V(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) ∧
      E(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q)) :
    e₀ ∈ ({s₁, t₁, s₂, t₂} : Set α) := by
  obtain ⟨Q₁, Q₂, hQ₁_le, hQ₂_le, hQ₁_path, hQ₂_path, hunion_Q, hinter_Q, hdisj_EQ⟩ :=
    hQ.1.exists_split_at hr_Q.1
  have hsep_Q : IsGraphSeparation Q Q₁ Q₂ :=
    ⟨hQ₁_le, hQ₂_le,
      by rw [← vertexSet_subgraphUnion Q Q₁ Q₂, hunion_Q],
      by rw [← edgeSet_subgraphUnion hQ₁_le hQ₂_le, hunion_Q],
      hdisj_EQ⟩
  have hr_ends : r ∈ ({s₁, t₁, s₂, t₂} : Set α) :=
    S.mem_ends_of_isCross_of_not_hasCross hG₁ hbar₁ hrest hno_cross hdisj_P hP₁ hP₂ hcr
  have hr_P₁₂ : r ∈ V(P₁) ∪ V(P₂) := by
    rcases hr_ends with rfl | rfl | rfl | rfl
    · exact Or.inl hP₁.1.left_mem
    · exact Or.inl hP₁.1.right_mem
    · exact Or.inr hP₂.1.left_mem
    · exact Or.inr hP₂.1.right_mem
  have hQ₁_G : IsGraphPathWithEnds S.G Q₁ e₀ r := hQ₁_path.mono hQ.1.le
  obtain ⟨e₀', he₀'_eq, a', ha'_P₁₂, A, hA_Q₁, hA_ft⟩ :=
    hQ₁_G.exists_isFromToPathWithEnds (X := {e₀}) (Y := V(P₁) ∪ V(P₂)) rfl hr_P₁₂
  rw [mem_singleton_iff] at he₀'_eq
  subst he₀'_eq
  rcases ha'_P₁₂ with ha'_P₁ | ha'_P₂
  · exact S.end_mem_of_hit_left hG₁ hbar₁ hrest hno_cross hQ hno_int hr_Q hre₁_empty
      hsep_Q hinter_Q hQ₂_path.right_mem hdisj_P hP₁ hP₂ hcr hmin hA_Q₁ hA_ft.1 hA_ft.2.2 ha'_P₁
  · have hP₁_le : P₁ ≤ S.G := hG₁ ▸ hP₁.1.le
    have hP₂_le : P₂ ≤ S.G := hG₁ ▸ hP₂.1.le
    have hmin_swap : ∀ P₂' P₁' : Graph α β, S₁.IsCross P₂' P₁' →
        subgraphUnion S.G (subgraphUnion S.G P₂' P₁') Q ≤
          subgraphUnion S.G (subgraphUnion S.G P₂ P₁) Q →
        V(subgraphUnion S.G (subgraphUnion S.G P₂' P₁') Q) =
          V(subgraphUnion S.G (subgraphUnion S.G P₂ P₁) Q) ∧
        E(subgraphUnion S.G (subgraphUnion S.G P₂' P₁') Q) =
          E(subgraphUnion S.G (subgraphUnion S.G P₂ P₁) Q) := by
      intro P₂' P₁' hcr' hle'
      obtain ⟨hdisj', a₁, b₁, a₂, b₂, h1', h2', hcr_ends'⟩ := hcr'
      have hcr_swap : S₁.IsCross P₁' P₂' :=
        ⟨hdisj'.symm, a₂, b₂, a₁, b₁, h2', h1', hcr_ends'.symm⟩
      have hP₂'_le : P₂' ≤ S.G := hG₁ ▸ h1'.1.le
      have hP₁'_le : P₁' ≤ S.G := hG₁ ▸ h2'.1.le
      rw [subgraphUnion_comm hP₂'_le hP₁'_le, subgraphUnion_comm hP₂_le hP₁_le] at hle' ⊢
      exact hmin P₁' P₂' hcr_swap hle'
    have hA_inter' : V(A) ∩ (V(P₂) ∪ V(P₁)) = {a'} := by
      rw [union_comm]
      exact hA_ft.2.2
    have hmem := S.end_mem_of_hit_left hG₁ hbar₁ hrest hno_cross hQ hno_int hr_Q hre₁_empty
      hsep_Q hinter_Q hQ₂_path.right_mem hdisj_P.symm hP₂ hP₁ hcr.symm hmin_swap
      hA_Q₁ hA_ft.1 hA_inter' ha'_P₂
    simp only [mem_insert_iff, mem_singleton_iff] at hmem ⊢
    tauto

/-- **Graph Minors IX, (5.3), Claim (1)** (page 53):
"Either $(K, \Omega)$ has a cross or $a, b \in \{s_1, t_1, s_2, t_2\}$." -/
theorem lemma_5_3_claim_1 {S₁ : Society α β} {Q P₁ P₂ : Graph α β}
    {a b r s₁ t₁ s₂ t₂ : α}
    (hG₁ : S₁.G = S.G)
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hab_empty : S.Ω.interval a b = ∅)
    (harb : S₁.Ω.IsClockwise3 a r b)
    (hQ : S.IsOmegaPathWithEnds Q a b)
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {a, b})
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁ : S₁.IsOmegaPathWithEnds P₁ s₁ t₁)
    (hP₂ : S₁.IsOmegaPathWithEnds P₂ s₂ t₂)
    (hcr : S₁.Ω.Crosses s₁ t₁ s₂ t₂)
    (hmin : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' →
      subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q ≤
        subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q →
      V(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) ∧
      E(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
        E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q)) :
    (∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂) ∨
      (a ∈ ({s₁, t₁, s₂, t₂} : Set α) ∧ b ∈ ({s₁, t₁, s₂, t₂} : Set α)) := by
  by_cases hcross : ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂
  · exact Or.inl hcross
  · right
    obtain ⟨_, hint_ar, hint_rb, _, _⟩ :=
      S.Ω.extension_intervals hbar₁ hrest hab_empty harb
    have ha_mem : a ∈ ({s₁, t₁, s₂, t₂} : Set α) :=
      S.end_mem_of_minimal_cross hG₁ hbar₁ hrest hcross hQ hno_int hr_Q
        (Or.inl hint_rb) hdisj_P hP₁ hP₂ hcr hmin
    have hr_Q_ba : r ∈ V(Q) \ {b, a} := by
      rw [pair_comm]; exact hr_Q
    have hb_mem : b ∈ ({s₁, t₁, s₂, t₂} : Set α) :=
      S.end_mem_of_minimal_cross hG₁ hbar₁ hrest hcross (hQ.symm S) hno_int hr_Q_ba
        (Or.inr hint_ar) hdisj_P hP₁ hP₂ hcr hmin
    exact ⟨ha_mem, hb_mem⟩

/-- If `R` is a path in `G` from `u` to `v` with `u ≠ v` and `¬ G.Adj u v`, then `R` has an
internal vertex `w ∈ V(R) \ {u, v}`. -/
private theorem exists_internal_of_not_adj {G R : Graph α β} {u v : α}
    (hR : IsGraphPathWithEnds G R u v) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w ∈ V(R), w ≠ u ∧ w ≠ v := by
  rcases hR with ⟨hRG, W, hW, hVR, _⟩
  cases W with
  | nil _ => exact (huv rfl).elim
  | @cons _ w _ e hlink W' =>
    have hnd : (u :: W'.support).Nodup := hW
    have hu_not : u ∉ W'.support := (List.nodup_cons.mp hnd).1
    have hwu : w ≠ u := fun h => hu_not (h ▸ W'.start_mem_support)
    have hwv : w ≠ v := fun h => hnadj ⟨e, h ▸ hlink.mono hRG⟩
    refine ⟨w, ?_, hwu, hwv⟩
    rw [hVR, mem_ofPred_eq]
    exact List.mem_cons_of_mem u W'.start_mem_support

/-- If `Z` catches `G'`, `X ⊆ V(G')`, and `w₀ ∈ X`, then there exists an `X → Z` path `P ≤ G'` in
`G'`. -/
theorem exists_isFromToPathWithEnds_of_catches {G' : Graph α β} {X Z : Set α} {w₀ : α}
    (hcatch : Catches Z G') (hX : X ⊆ V(G')) (hw₀ : w₀ ∈ X) :
    ∃ d ∈ X, ∃ p_end ∈ Z, ∃ P : Graph α β,
      P ≤ G' ∧ IsFromToPathWithEnds G' P X Z d p_end := by
  obtain ⟨C, hC_comp, hw₀_C⟩ := exists_graphComponent_of_mem (hX hw₀)
  obtain ⟨z₀, hz₀_Z, hz₀_C⟩ := hcatch.2 C hC_comp
  obtain ⟨W_C⟩ := hC_comp.2.1.2 w₀ hw₀_C z₀ hz₀_C
  obtain ⟨W, _, _⟩ := exists_walk_up_of_le hC_comp.1 W_C
  obtain ⟨d, hdX, p_end, hpZ, P, hP_W, _, hP_ft⟩ :=
    exists_isFromToPathWithEnds_of_walk W hw₀ hz₀_Z
  exact ⟨d, hdX, p_end, hpZ, P, hP_W.trans (walkSubgraph_le W), hP_ft⟩

private theorem range_fin3 (x₀ x₁ x₂ : α) : range ![x₀, x₁, x₂] = {x₀, x₁, x₂} := by
  ext z
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
  tauto

private theorem pairwise_disjoint_fin3 {L₀ L₁ L₂ : Graph α β}
    (h01 : Disjoint V(L₀) V(L₁)) (h02 : Disjoint V(L₀) V(L₂)) (h12 : Disjoint V(L₁) V(L₂)) :
    Pairwise (fun i j : Fin 3 => Disjoint V(![L₀, L₁, L₂] i) V(![L₀, L₁, L₂] j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact (hij rfl).elim

/-- Helper for Case 1 of (5.3): when `Disjoint V(P) V(R₂)` and `{a', p_end}` crosses `{b', t₂}`,
constructing `M₁ = (C'_a ∪ R₁_left) ∪ P` and `M₂ = D'.symm ∪ R₂.symm` yields a cross in `S`. -/
private theorem exists_cross_of_disjoint_P_R₂
    {Q R₁ R₂ P C'_a R₁_left D' : Graph α β} {a' b' c u' d p_end t₂ : α}
    (ha'_bar : a' ∈ S.Ω.bar) (hb'_bar : b' ∈ S.Ω.bar)
    (hp_bar : p_end ∈ S.Ω.bar) (ht₂_bar : t₂ ∈ S.Ω.bar)
    (ha'_p : a' ≠ p_end) (hb'_t₂ : b' ≠ t₂)
    (hcr : S.Ω.Crosses a' p_end b' t₂)
    (hCa_Q : C'_a ≤ Q) (hD'_Q : D' ≤ Q)
    (hdisj_Ca_D' : Disjoint V(C'_a) V(D'))
    (hc_not_Ca : c ∉ V(C'_a))
    (hCa_path : IsGraphPathWithEnds S.G C'_a a' u')
    (hD'_path : IsGraphPathWithEnds S.G D' b' c)
    (hR₁_left_le : R₁_left ≤ R₁)
    (hR₁_left_path : IsGraphPathWithEnds S.G R₁_left u' d)
    (hCa_R₁_inter : V(C'_a) ∩ V(R₁_left) = {u'})
    (hdisj_R₁left_D' : Disjoint V(R₁_left) V(D'))
    (hP_path : IsGraphPathWithEnds S.G P d p_end)
    (hdisj_PQ : Disjoint V(P) V(Q))
    (hPR₁_inter : V(P) ∩ V(R₁) = {d})
    (hR₂_path : IsGraphPathWithEnds S.G R₂ c t₂)
    (hR₂Q_inter : V(R₂) ∩ V(Q) = {c})
    (hdisj_R₁R₂ : Disjoint V(R₁) V(R₂))
    (hdisj_PR₂ : Disjoint V(P) V(R₂)) :
    ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂ := by
  let M₁_0 := subgraphUnion S.G C'_a R₁_left
  have hM₁_0_path : IsGraphPathWithEnds S.G M₁_0 a' d :=
    hCa_path.subgraphUnion hR₁_left_path hCa_R₁_inter
  have hinter_M₁0_P : V(M₁_0) ∩ V(P) = {d} := by
    ext z
    simp only [M₁_0, vertexSet_subgraphUnion, mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hzCa | hzR₁, hzP⟩
      · exact (disjoint_left.mp hdisj_PQ hzP (hCa_Q.vertexSet_mono hzCa)).elim
      · have : z ∈ V(P) ∩ V(R₁) := ⟨hzP, hR₁_left_le.vertexSet_mono hzR₁⟩
        rwa [hPR₁_inter, mem_singleton_iff] at this
    · rintro rfl
      exact ⟨Or.inr hR₁_left_path.right_mem, hP_path.left_mem⟩
  let M₁ := subgraphUnion S.G M₁_0 P
  have hM₁_path : IsGraphPathWithEnds S.G M₁ a' p_end :=
    hM₁_0_path.subgraphUnion hP_path hinter_M₁0_P
  have hinter_D'R₂ : V(D') ∩ V(R₂) = {c} := by
    ext z
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hzD', hzR₂⟩
      have : z ∈ V(R₂) ∩ V(Q) := ⟨hzR₂, hD'_Q.vertexSet_mono hzD'⟩
      rwa [hR₂Q_inter, mem_singleton_iff] at this
    · rintro rfl
      exact ⟨hD'_path.right_mem, hR₂_path.left_mem⟩
  let M₂ := subgraphUnion S.G D' R₂
  have hM₂_path : IsGraphPathWithEnds S.G M₂ b' t₂ :=
    hD'_path.subgraphUnion hR₂_path hinter_D'R₂
  have hdisj_M₁M₂ : Disjoint V(M₁) V(M₂) := by
    rw [disjoint_left]
    rintro z ((hzCa | hzR₁) | hzP) (hzD' | hzR₂)
    · exact disjoint_left.mp hdisj_Ca_D' hzCa hzD'
    · have hzc : z = c := by
        have : z ∈ V(R₂) ∩ V(Q) := ⟨hzR₂, hCa_Q.vertexSet_mono hzCa⟩
        rwa [hR₂Q_inter, mem_singleton_iff] at this
      exact hc_not_Ca (hzc ▸ hzCa)
    · exact disjoint_left.mp hdisj_R₁left_D' hzR₁ hzD'
    · exact disjoint_left.mp hdisj_R₁R₂ (hR₁_left_le.vertexSet_mono hzR₁) hzR₂
    · exact disjoint_left.mp hdisj_PQ hzP (hD'_Q.vertexSet_mono hzD')
    · exact disjoint_left.mp hdisj_PR₂ hzP hzR₂
  exact ⟨M₁, M₂, hdisj_M₁M₂, a', p_end, b', t₂,
    ⟨hM₁_path, ha'_p, ha'_bar, hp_bar⟩,
    ⟨hM₂_path, hb'_t₂, hb'_bar, ht₂_bar⟩, hcr⟩

/-- Main geometric construction of (5.3) once `{P₁, P₂}` is normalized so that `P₁` has ends `a, b`
and `P₂` has ends `r, t₂` with `t₂ ∈ Ω(b, a)`. -/
private theorem theorem_5_3_of_normalized {Q P₁ P₂ : Graph α β} {a b r t₂ : α}
    (hQ : S.IsOmegaPathWithEnds Q a b)
    (hQ_ind : S.G.induce V(Q) = Q)
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hab_empty : S.Ω.interval a b = ∅)
    (hcatch : Catches (S.Ω.bar \ {a, b}) (deleteVertices S.G V(Q)))
    (hr_Q : r ∈ V(Q))
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁ : IsGraphPathWithEnds S.G P₁ a b)
    (hP₂ : IsGraphPathWithEnds S.G P₂ r t₂)
    (ht₂_ba : t₂ ∈ S.Ω.interval b a) :
    (∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂) ∨
      (∃ N₁ N₂ N₃ : Graph α β, S.IsTripod N₁ N₂ N₃) := by
  -- Extract minimal subpath `R₂ ≤ P₂` from `{t₂}` to `V(Q)` with ends `t₂, c`.
  obtain ⟨t₂', ht₂'_eq, c, hc_Q, R₂, hR₂_P₂, hR₂_ft⟩ :=
    hP₂.symm.exists_isFromToPathWithEnds (X := {t₂}) (Y := V(Q)) rfl hr_Q
  rw [mem_singleton_iff] at ht₂'_eq
  subst t₂'
  have hc_not_P₁ : c ∉ V(P₁) := fun hc₁ =>
    disjoint_left.mp hdisj_P hc₁ (hR₂_P₂.vertexSet_mono hR₂_ft.1.right_mem)
  -- Split `Q` at `c` into `C` (from `a` to `c`) and `D` (from `c` to `b`).
  obtain ⟨C, D, hC_Q, hD_Q, hC_path, hD_path, hunion_CD, hinter_CD, hdisj_ECD⟩ :=
    hQ.1.exists_split_at hc_Q
  have hVC_UD : V(C) ∪ V(D) = V(Q) := by
    rw [← vertexSet_subgraphUnion Q C D, hunion_CD]
  have hEC_UD : E(C) ∪ E(D) = E(Q) := by
    rw [← edgeSet_subgraphUnion hC_Q hD_Q, hunion_CD]
  -- Extract minimal subpath `R₁ ≤ P₁` from `V(C)` to `V(D)` with ends `u₁ ∈ V(C)` and `v₁ ∈ V(D)`.
  obtain ⟨u₁, hu₁_C, v₁, hv₁_D, R₁, hR₁_P₁, hR₁_ft⟩ :=
    hP₁.exists_isFromToPathWithEnds (X := V(C)) (Y := V(D)) hC_path.left_mem hD_path.right_mem
  have hu₁_ne_c : u₁ ≠ c := fun h => hc_not_P₁ (h ▸ hR₁_P₁.vertexSet_mono hR₁_ft.1.left_mem)
  have hv₁_ne_c : v₁ ≠ c := fun h => hc_not_P₁ (h ▸ hR₁_P₁.vertexSet_mono hR₁_ft.1.right_mem)
  have hu₁_not_D : u₁ ∉ V(D) := fun h =>
    hu₁_ne_c (by
      have : u₁ ∈ V(C) ∩ V(D) := ⟨hu₁_C, h⟩
      rwa [hinter_CD, mem_singleton_iff] at this)
  have hv₁_not_C : v₁ ∉ V(C) := fun h =>
    hv₁_ne_c (by
      have : v₁ ∈ V(C) ∩ V(D) := ⟨h, hv₁_D⟩
      rwa [hinter_CD, mem_singleton_iff] at this)
  have hu₁v₁_ne : u₁ ≠ v₁ := fun h => hu₁_not_D (h ▸ hv₁_D)
  have hR₁_Q_inter : V(R₁) ∩ V(Q) = {u₁, v₁} := by
    rw [← hVC_UD, inter_union_distrib_left, hR₁_ft.2.1, hR₁_ft.2.2]
    rfl
  -- Since `Q` is induced in `S.G`, `u₁` and `v₁` are not adjacent in `S.G`.
  have hnadj_uv : ¬ S.G.Adj u₁ v₁ := by
    rintro ⟨e, huv⟩
    have huv_Q : Q.IsLink e u₁ v₁ := by
      rw [← hQ_ind, induce_isLink]
      exact ⟨huv, hC_Q.vertexSet_mono hu₁_C, hD_Q.vertexSet_mono hv₁_D⟩
    have he_CD : e ∈ E(C) ∪ E(D) := hEC_UD.symm ▸ huv_Q.edge_mem
    rcases he_CD with heC | heD
    · have hlinkC : C.IsLink e u₁ v₁ := (hC_Q.isLink_iff heC).mpr huv_Q
      exact hv₁_not_C hlinkC.right_mem
    · have hlinkD : D.IsLink e u₁ v₁ := (hD_Q.isLink_iff heD).mpr huv_Q
      exact hu₁_not_D hlinkD.left_mem
  obtain ⟨w₀, hw₀_R₁, hw₀_u₁, hw₀_v₁⟩ :=
    exists_internal_of_not_adj hR₁_ft.1 hu₁v₁_ne hnadj_uv
  have hw₀_not_Q : w₀ ∉ V(Q) := by
    intro hw₀_Q
    have : w₀ ∈ V(R₁) ∩ V(Q) := ⟨hw₀_R₁, hw₀_Q⟩
    rw [hR₁_Q_inter, mem_insert_iff, mem_singleton_iff] at this
    rcases this with rfl | rfl
    · exact hw₀_u₁ rfl
    · exact hw₀_v₁ rfl
  -- Use `hcatch` to find a `(V(R₁) \ V(Q)) → (S.Ω.bar \ {a, b})` path `P ≤ deleteVertices S.G
  -- V(Q)`.
  let G_del := deleteVertices S.G V(Q)
  have hX_sub : V(R₁) \ V(Q) ⊆ V(G_del) :=
    sdiff_le_sdiff_right hR₁_ft.1.le.vertexSet_mono
  obtain ⟨d, hd_R₁Q, p_end, hp_bar_ab, P, hP_Gdel, hP_ft⟩ :=
    exists_isFromToPathWithEnds_of_catches hcatch hX_sub ⟨hw₀_R₁, hw₀_not_Q⟩
  have hP_G : IsGraphPathWithEnds S.G P d p_end :=
    hP_ft.1.mono (deleteVertices_le S.G V(Q))
  have hdisj_PQ : Disjoint V(P) V(Q) :=
    disjoint_left.mpr fun z hzP hzQ => (hP_Gdel.vertexSet_mono hzP).2 hzQ
  have hPR₁_inter : V(P) ∩ V(R₁) = {d} := by
    rw [← hP_ft.2.1]
    ext z
    simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hzP, hzR₁⟩ => ⟨hzP, hzR₁, disjoint_left.mp hdisj_PQ hzP⟩,
      fun ⟨hzP, hzR₁, _⟩ => ⟨hzP, hzR₁⟩⟩
  -- Split `R₁` at `d`, `C` at `u₁`, and `D` at `v₁`.
  obtain ⟨R1C, R1D, hR1C_le, hR1D_le, hR1C_path, hR1D_path, _, hinter_R1, _⟩ :=
    hR₁_ft.1.exists_split_at hd_R₁Q.1
  obtain ⟨C_a, C_c, hCa_C, hCc_C, hCa_path, hCc_path, _, hinter_CaCc, _⟩ :=
    (hC_path.mono hQ.1.le).exists_split_at hu₁_C
  obtain ⟨D_c, D_b, hDc_D, hDb_D, hDc_path, hDb_path, _, hinter_DcDb, _⟩ :=
    (hD_path.mono hQ.1.le).exists_split_at hv₁_D
  have hc_not_Ca : c ∉ V(C_a) := fun hc_Ca =>
    hu₁_ne_c <| Eq.symm <| by
      have : c ∈ V(C_a) ∩ V(C_c) := ⟨hc_Ca, hCc_path.right_mem⟩
      rwa [hinter_CaCc, mem_singleton_iff] at this
  have hc_not_Db : c ∉ V(D_b) := fun hc_Db =>
    hv₁_ne_c <| Eq.symm <| by
      have : c ∈ V(D_c) ∩ V(D_b) := ⟨hDc_path.left_mem, hc_Db⟩
      rwa [hinter_DcDb, mem_singleton_iff] at this
  have hd_ne_u₁ : d ≠ u₁ := fun h => hd_R₁Q.2 (h ▸ hC_Q.vertexSet_mono hu₁_C)
  have hd_ne_v₁ : d ≠ v₁ := fun h => hd_R₁Q.2 (h ▸ hD_Q.vertexSet_mono hv₁_D)
  have hv₁_not_R1C : v₁ ∉ V(R1C) := fun h =>
    hd_ne_v₁ <| Eq.symm <| by
      have : v₁ ∈ V(R1C) ∩ V(R1D) := ⟨h, hR1D_path.right_mem⟩
      rwa [hinter_R1, mem_singleton_iff] at this
  have hu₁_not_R1D : u₁ ∉ V(R1D) := fun h =>
    hd_ne_u₁ <| Eq.symm <| by
      have : u₁ ∈ V(R1C) ∩ V(R1D) := ⟨hR1C_path.left_mem, h⟩
      rwa [hinter_R1, mem_singleton_iff] at this
  have hdisj_R₁R₂ : Disjoint V(R₁) V(R₂) :=
    hdisj_P.mono hR₁_P₁.vertexSet_mono hR₂_P₂.vertexSet_mono
  -- Branch on whether `V(P)` and `V(R₂)` are disjoint.
  by_cases hdisj_PR₂ : Disjoint V(P) V(R₂)
  · -- Case 1: `Disjoint V(P) V(R₂)` yields a cross in `S`.
    left
    have hp_ba : p_end ∈ S.Ω.interval b a := by
      have hun := S.Ω.interval_union_interval_swap hQ.2.2.1 hQ.2.2.2 hQ.2.1
      rw [hab_empty, empty_union] at hun
      rwa [hun]
    have hp_ne_t₂ : p_end ≠ t₂ := fun h =>
      disjoint_left.mp hdisj_PR₂ hP_G.right_mem (h ▸ hR₂_ft.1.left_mem)
    have hp_union : p_end ∈ S.Ω.interval b t₂ ∪ {t₂} ∪ S.Ω.interval t₂ a := by
      rw [← S.Ω.interval_eq_union_of_mem ht₂_ba]
      exact hp_ba
    have ha_bt₂ : a ∈ S.Ω.interval t₂ b := S.Ω.mem_interval_rotate_left ht₂_ba
    have hb_t₂a : b ∈ S.Ω.interval a t₂ := S.Ω.mem_interval_rotate_right ht₂_ba
    have hp_not_ab : p_end ∉ ({a, b} : Set α) := hp_bar_ab.2
    have ht₂_not_ab : t₂ ∉ ({a, b} : Set α) := by
      intro h
      rcases h with ht₂a | ht₂b
      · exact S.Ω.not_mem_interval_right b a (ht₂a ▸ ht₂_ba)
      · exact S.Ω.not_mem_interval_left b a (mem_singleton_iff.mp ht₂b ▸ ht₂_ba)
    rcases hp_union with (hp_bt₂ | h_eq) | hp_t₂a
    · -- `p_end ∈ Ω(b, t₂)`: `{a, p_end}` crosses `{b, t₂}`.
      have hcr_ap_bt₂ : S.Ω.Crosses a p_end b t₂ :=
        (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hp_bt₂, ha_bt₂⟩)).symm.swap_left
      have hdisj_Ca_D : Disjoint V(C_a) V(D) := by
        rw [disjoint_left]
        intro z hzCa hzD
        have : z ∈ V(C) ∩ V(D) := ⟨hCa_C.vertexSet_mono hzCa, hzD⟩
        rw [hinter_CD, mem_singleton_iff] at this
        exact hc_not_Ca (this ▸ hzCa)
      have hCa_R1C_inter : V(C_a) ∩ V(R1C) = {u₁} := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hzCa, hzR⟩ => ?_, fun h => h ▸ ⟨hCa_path.right_mem, hR1C_path.left_mem⟩⟩
        have : z ∈ V(R₁) ∩ V(C) := ⟨hR1C_le.vertexSet_mono hzR, hCa_C.vertexSet_mono hzCa⟩
        rwa [hR₁_ft.2.1, mem_singleton_iff] at this
      have hdisj_R1C_D : Disjoint V(R1C) V(D) := by
        rw [disjoint_left]
        intro z hzR hzD
        have : z ∈ V(R₁) ∩ V(D) := ⟨hR1C_le.vertexSet_mono hzR, hzD⟩
        rw [hR₁_ft.2.2, mem_singleton_iff] at this
        exact hv₁_not_R1C (this ▸ hzR)
      exact S.exists_cross_of_disjoint_P_R₂
        hQ.2.2.1 hQ.2.2.2 hp_bar_ab.1 ht₂_ba.1.1
        (fun h => hp_not_ab (Or.inl h.symm))
        (fun h => ht₂_not_ab (Or.inr h.symm))
        hcr_ap_bt₂ (hCa_C.trans hC_Q) hD_Q hdisj_Ca_D hc_not_Ca
        (hCa_path.mono (hC_Q.trans hQ.1.le)) (hD_path.mono hQ.1.le).symm
        hR1C_le (hR1C_path.mono hR₁_ft.1.le) hCa_R1C_inter hdisj_R1C_D
        hP_G hdisj_PQ hPR₁_inter hR₂_ft.1.symm hR₂_ft.2.2 hdisj_R₁R₂ hdisj_PR₂
    · exact (hp_ne_t₂ (mem_singleton_iff.mp h_eq)).elim
    · -- `p_end ∈ Ω(t₂, a)`: `{b, p_end}` crosses `{a, t₂}`.
      have hcr_bp_at₂ : S.Ω.Crosses b p_end a t₂ :=
        (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hp_t₂a, hb_t₂a⟩)).symm.swap_left.swap_right
      have hdisj_Db_C : Disjoint V(D_b) V(C) := by
        rw [disjoint_left]
        intro z hzDb hzC
        have : z ∈ V(C) ∩ V(D) := ⟨hzC, hDb_D.vertexSet_mono hzDb⟩
        rw [hinter_CD, mem_singleton_iff] at this
        exact hc_not_Db (this ▸ hzDb)
      have hDb_R1D_inter : V(D_b) ∩ V(R1D) = {v₁} := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff]
        refine ⟨fun ⟨hzDb, hzR⟩ => ?_, fun h => h ▸ ⟨hDb_path.left_mem, hR1D_path.right_mem⟩⟩
        have : z ∈ V(R₁) ∩ V(D) := ⟨hR1D_le.vertexSet_mono hzR, hDb_D.vertexSet_mono hzDb⟩
        rwa [hR₁_ft.2.2, mem_singleton_iff] at this
      have hdisj_R1D_C : Disjoint V(R1D) V(C) := by
        rw [disjoint_left]
        intro z hzR hzC
        have : z ∈ V(R₁) ∩ V(C) := ⟨hR1D_le.vertexSet_mono hzR, hzC⟩
        rw [hR₁_ft.2.1, mem_singleton_iff] at this
        exact hu₁_not_R1D (this ▸ hzR)
      exact S.exists_cross_of_disjoint_P_R₂
        hQ.2.2.2 hQ.2.2.1 hp_bar_ab.1 ht₂_ba.1.1
        (fun h => hp_not_ab (Or.inr h.symm))
        (fun h => ht₂_not_ab (Or.inl h.symm))
        hcr_bp_at₂ (hDb_D.trans hD_Q) hC_Q hdisj_Db_C hc_not_Db
        (hDb_path.mono (hD_Q.trans hQ.1.le)).symm (hC_path.mono hQ.1.le)
        hR1D_le (hR1D_path.mono hR₁_ft.1.le).symm hDb_R1D_inter hdisj_R1D_C
        hP_G hdisj_PQ hPR₁_inter hR₂_ft.1.symm hR₂_ft.2.2 hdisj_R₁R₂ hdisj_PR₂
  · -- Case 2: `(V(P) ∩ V(R₂)).Nonempty` yields a tripod in `S`.
    right
    rw [not_disjoint_iff_nonempty_inter] at hdisj_PR₂
    rcases hdisj_PR₂ with ⟨z₀, hz₀_P, hz₀_R₂⟩
    obtain ⟨P_dz₀, hPdz₀_P, _, hPdz₀_G⟩ := hP_G.exists_subpath hP_G.left_mem hz₀_P
    obtain ⟨d', hd'_eq, z, hz_R₂, P_d, hPd_Pdz₀, hPd_ft⟩ :=
      hPdz₀_G.exists_isFromToPathWithEnds (X := {d}) (Y := V(R₂)) rfl hz₀_R₂
    rw [mem_singleton_iff] at hd'_eq
    subst d'
    have hPd_P : P_d ≤ P := hPd_Pdz₀.trans hPdz₀_P
    obtain ⟨R2t, R2c, hR2t_le, hR2c_le, hR2t_path, hR2c_path, _, hinter_R2, _⟩ :=
      hR₂_ft.1.exists_split_at hz_R₂
    -- Extract `{z} → S.Ω.bar` subpath `L₃ ≤ R2t` from `z` to `t₃ ∈ S.Ω.bar`.
    obtain ⟨z', hz'_eq, t₃, ht₃_bar, L₃, hL₃_R2t, hL₃_ft⟩ :=
      (hR2t_path.mono hR₂_ft.1.le).symm.exists_isFromToPathWithEnds
        (X := {z}) (Y := S.Ω.bar) rfl ht₂_ba.1.1
    rw [mem_singleton_iff] at hz'_eq
    subst z'
    -- Build `N₁ = R1C.symm ∪ C_c`, `N₂ = R1D ∪ D_c.symm`, `N₃ = P_d ∪ R2c`.
    have hR1C_G : IsGraphPathWithEnds S.G R1C d u₁ := (hR1C_path.mono hR₁_ft.1.le).symm
    have hCc_G : IsGraphPathWithEnds S.G C_c u₁ c := hCc_path.mono (hC_Q.trans hQ.1.le)
    have hinter_N₁ : V(R1C) ∩ V(C_c) = {u₁} := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hwR, hwC⟩ => ?_, fun h => h ▸ ⟨hR1C_G.right_mem, hCc_G.left_mem⟩⟩
      have : w ∈ V(R₁) ∩ V(C) := ⟨hR1C_le.vertexSet_mono hwR, hCc_C.vertexSet_mono hwC⟩
      rwa [hR₁_ft.2.1, mem_singleton_iff] at this
    let N₁ := subgraphUnion S.G R1C C_c
    have hN₁_G : IsGraphPathWithEnds S.G N₁ d c := hR1C_G.subgraphUnion hCc_G hinter_N₁
    have hR1D_G : IsGraphPathWithEnds S.G R1D d v₁ := hR1D_path.mono hR₁_ft.1.le
    have hDc_G : IsGraphPathWithEnds S.G D_c v₁ c := (hDc_path.mono (hD_Q.trans hQ.1.le)).symm
    have hinter_N₂ : V(R1D) ∩ V(D_c) = {v₁} := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hwR, hwD⟩ => ?_, fun h => h ▸ ⟨hR1D_G.right_mem, hDc_G.left_mem⟩⟩
      have : w ∈ V(R₁) ∩ V(D) := ⟨hR1D_le.vertexSet_mono hwR, hDc_D.vertexSet_mono hwD⟩
      rwa [hR₁_ft.2.2, mem_singleton_iff] at this
    let N₂ := subgraphUnion S.G R1D D_c
    have hN₂_G : IsGraphPathWithEnds S.G N₂ d c := hR1D_G.subgraphUnion hDc_G hinter_N₂
    have hR2c_G : IsGraphPathWithEnds S.G R2c z c := hR2c_path.mono hR₂_ft.1.le
    have hinter_N₃ : V(P_d) ∩ V(R2c) = {z} := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hwP, hwR⟩ => ?_, fun h => h ▸ ⟨hPd_ft.1.right_mem, hR2c_G.left_mem⟩⟩
      have : w ∈ V(P_d) ∩ V(R₂) := ⟨hwP, hR2c_le.vertexSet_mono hwR⟩
      rwa [hPd_ft.2.2, mem_singleton_iff] at this
    let N₃ := subgraphUnion S.G P_d R2c
    have hN₃_G : IsGraphPathWithEnds S.G N₃ d c := hPd_ft.1.subgraphUnion hR2c_G hinter_N₃
    have hdc_ne : d ≠ c := fun h => hd_R₁Q.2 (h ▸ hc_Q)
    -- Pairwise intersections of `V(N₁), V(N₂), V(N₃)` are `{d, c}`.
    have hinter_N₁N₂ : V(N₁) ∩ V(N₂) = {d, c} := by
      apply Subset.antisymm
      · rintro w ⟨hwR1C | hwCc, hwR1D | hwDc⟩
        · have : w ∈ V(R1C) ∩ V(R1D) := ⟨hwR1C, hwR1D⟩
          rw [hinter_R1, mem_singleton_iff] at this
          exact Or.inl this
        · have : w ∈ V(R₁) ∩ V(D) := ⟨hR1C_le.vertexSet_mono hwR1C, hDc_D.vertexSet_mono hwDc⟩
          rw [hR₁_ft.2.2, mem_singleton_iff] at this
          exact (hv₁_not_R1C (this ▸ hwR1C)).elim
        · have : w ∈ V(R₁) ∩ V(C) := ⟨hR1D_le.vertexSet_mono hwR1D, hCc_C.vertexSet_mono hwCc⟩
          rw [hR₁_ft.2.1, mem_singleton_iff] at this
          exact (hu₁_not_R1D (this ▸ hwR1D)).elim
        · have : w ∈ V(C) ∩ V(D) := ⟨hCc_C.vertexSet_mono hwCc, hDc_D.vertexSet_mono hwDc⟩
          rw [hinter_CD, mem_singleton_iff] at this
          exact Or.inr this
      · rintro w (rfl | rfl)
        · exact ⟨hN₁_G.left_mem, hN₂_G.left_mem⟩
        · exact ⟨hN₁_G.right_mem, hN₂_G.right_mem⟩
    have hinter_N₁N₃ : V(N₁) ∩ V(N₃) = {d, c} := by
      apply Subset.antisymm
      · rintro w ⟨hwR1C | hwCc, hwPd | hwR2c⟩
        · have : w ∈ V(P) ∩ V(R₁) := ⟨hPd_P.vertexSet_mono hwPd, hR1C_le.vertexSet_mono hwR1C⟩
          rw [hPR₁_inter, mem_singleton_iff] at this
          exact Or.inl this
        · exact (disjoint_left.mp hdisj_R₁R₂
            (hR1C_le.vertexSet_mono hwR1C) (hR2c_le.vertexSet_mono hwR2c)).elim
        · exact (disjoint_left.mp hdisj_PQ
            (hPd_P.vertexSet_mono hwPd) ((hCc_C.trans hC_Q).vertexSet_mono hwCc)).elim
        · have : w ∈ V(R₂) ∩ V(Q) :=
            ⟨hR2c_le.vertexSet_mono hwR2c, (hCc_C.trans hC_Q).vertexSet_mono hwCc⟩
          rw [hR₂_ft.2.2, mem_singleton_iff] at this
          exact Or.inr this
      · rintro w (rfl | rfl)
        · exact ⟨hN₁_G.left_mem, hN₃_G.left_mem⟩
        · exact ⟨hN₁_G.right_mem, hN₃_G.right_mem⟩
    have hinter_N₂N₃ : V(N₂) ∩ V(N₃) = {d, c} := by
      apply Subset.antisymm
      · rintro w ⟨hwR1D | hwDc, hwPd | hwR2c⟩
        · have : w ∈ V(P) ∩ V(R₁) := ⟨hPd_P.vertexSet_mono hwPd, hR1D_le.vertexSet_mono hwR1D⟩
          rw [hPR₁_inter, mem_singleton_iff] at this
          exact Or.inl this
        · exact (disjoint_left.mp hdisj_R₁R₂
            (hR1D_le.vertexSet_mono hwR1D) (hR2c_le.vertexSet_mono hwR2c)).elim
        · exact (disjoint_left.mp hdisj_PQ
            (hPd_P.vertexSet_mono hwPd) ((hDc_D.trans hD_Q).vertexSet_mono hwDc)).elim
        · have : w ∈ V(R₂) ∩ V(Q) :=
            ⟨hR2c_le.vertexSet_mono hwR2c, (hDc_D.trans hD_Q).vertexSet_mono hwDc⟩
          rw [hR₂_ft.2.2, mem_singleton_iff] at this
          exact Or.inr this
      · rintro w (rfl | rfl)
        · exact ⟨hN₂_G.left_mem, hN₃_G.left_mem⟩
        · exact ⟨hN₂_G.right_mem, hN₃_G.right_mem⟩
    -- Internal vertices `u₁ ∈ V(N₁) \ {d, c}`, `v₁ ∈ V(N₂) \ {d, c}`, `z ∈ V(N₃) \ {d, c}`.
    have hu₁_int : u₁ ∈ V(N₁) \ {d, c} := by
      refine ⟨Or.inl hR1C_G.right_mem, ?_⟩
      simp [hd_ne_u₁.symm, hu₁_ne_c]
    have hv₁_int : v₁ ∈ V(N₂) \ {d, c} := by
      refine ⟨Or.inl hR1D_G.right_mem, ?_⟩
      simp [hd_ne_v₁.symm, hv₁_ne_c]
    have hz_ne_d : z ≠ d := fun h =>
      disjoint_left.mp hdisj_R₁R₂ hd_R₁Q.1 (h ▸ hz_R₂)
    have hz_ne_c : z ≠ c := fun h =>
      disjoint_left.mp hdisj_PQ (hPd_P.vertexSet_mono hPd_ft.1.right_mem) (h ▸ hc_Q)
    have hz_int : z ∈ V(N₃) \ {d, c} := by
      refine ⟨Or.inl hPd_ft.1.right_mem, ?_⟩
      simp [hz_ne_d, hz_ne_c]
    -- Build the three mutually disjoint `(V(N₁) ∪ V(N₂) ∪ V(N₃)) → S.Ω.bar` paths `C_a.symm, D_b,
    -- L₃`.
    let X_N := V(N₁) ∪ V(N₂) ∪ V(N₃)
    have hQ_bar_inter : V(Q) ∩ S.Ω.bar = {a, b} := by
      apply Subset.antisymm
      · intro w ⟨hwQ, hw_bar⟩
        by_contra hnot
        exact disjoint_left.mp hno_int
          (by rw [hQ.1.pathInternalVerts_eq]; exact ⟨hwQ, hnot⟩) hw_bar
      · rintro w (rfl | rfl)
        · exact ⟨hQ.1.left_mem, hQ.2.2.1⟩
        · exact ⟨hQ.1.right_mem, hQ.2.2.2⟩
    have hb_not_C : b ∉ V(C) := fun hbC => by
      have hbc : b = c := by
        have : b ∈ V(C) ∩ V(D) := ⟨hbC, hD_path.right_mem⟩
        rwa [hinter_CD, mem_singleton_iff] at this
      exact hc_not_P₁ (hbc ▸ hP₁.right_mem)
    have ha_not_D : a ∉ V(D) := fun haD => by
      have hac : a = c := by
        have : a ∈ V(C) ∩ V(D) := ⟨hC_path.left_mem, haD⟩
        rwa [hinter_CD, mem_singleton_iff] at this
      exact hc_not_P₁ (hac ▸ hP₁.left_mem)
    have hL₁_ft : IsFromToPathWithEnds S.G C_a X_N S.Ω.bar u₁ a := by
      refine ⟨(hCa_path.mono (hC_Q.trans hQ.1.le)).symm, ?_, ?_⟩
      · apply Subset.antisymm
        · rintro w ⟨hwCa, ((hwR1C | hwCc) | (hwR1D | hwDc)) | (hwPd | hwR2c)⟩
          · have : w ∈ V(R₁) ∩ V(C) := ⟨hR1C_le.vertexSet_mono hwR1C, hCa_C.vertexSet_mono hwCa⟩
            rwa [hR₁_ft.2.1] at this
          · have : w ∈ V(C_a) ∩ V(C_c) := ⟨hwCa, hwCc⟩
            rwa [hinter_CaCc] at this
          · have : w ∈ V(R₁) ∩ V(C) := ⟨hR1D_le.vertexSet_mono hwR1D, hCa_C.vertexSet_mono hwCa⟩
            rw [hR₁_ft.2.1, mem_singleton_iff] at this
            exact (hu₁_not_R1D (this ▸ hwR1D)).elim
          · have : w ∈ V(C) ∩ V(D) := ⟨hCa_C.vertexSet_mono hwCa, hDc_D.vertexSet_mono hwDc⟩
            rw [hinter_CD, mem_singleton_iff] at this
            exact (hc_not_Ca (this ▸ hwCa)).elim
          · exact (disjoint_left.mp hdisj_PQ
              (hPd_P.vertexSet_mono hwPd) ((hCa_C.trans hC_Q).vertexSet_mono hwCa)).elim
          · have : w ∈ V(R₂) ∩ V(Q) :=
              ⟨hR2c_le.vertexSet_mono hwR2c, (hCa_C.trans hC_Q).vertexSet_mono hwCa⟩
            rw [hR₂_ft.2.2, mem_singleton_iff] at this
            exact (hc_not_Ca (this ▸ hwCa)).elim
        · rintro w rfl
          exact ⟨hCa_path.right_mem, Or.inl (Or.inl (Or.inl hR1C_G.right_mem))⟩
      · apply Subset.antisymm
        · rintro w ⟨hwCa, hw_bar⟩
          have : w ∈ V(Q) ∩ S.Ω.bar := ⟨(hCa_C.trans hC_Q).vertexSet_mono hwCa, hw_bar⟩
          rw [hQ_bar_inter, mem_insert_iff, mem_singleton_iff] at this
          rcases this with rfl | rfl
          · rfl
          · exact (hb_not_C (hCa_C.vertexSet_mono hwCa)).elim
        · rintro w rfl
          exact ⟨hCa_path.left_mem, hQ.2.2.1⟩
    have hL₂_ft : IsFromToPathWithEnds S.G D_b X_N S.Ω.bar v₁ b := by
      refine ⟨hDb_path.mono (hD_Q.trans hQ.1.le), ?_, ?_⟩
      · apply Subset.antisymm
        · rintro w ⟨hwDb, ((hwR1C | hwCc) | (hwR1D | hwDc)) | (hwPd | hwR2c)⟩
          · have : w ∈ V(R₁) ∩ V(D) := ⟨hR1C_le.vertexSet_mono hwR1C, hDb_D.vertexSet_mono hwDb⟩
            rw [hR₁_ft.2.2, mem_singleton_iff] at this
            exact (hv₁_not_R1C (this ▸ hwR1C)).elim
          · have : w ∈ V(C) ∩ V(D) := ⟨hCc_C.vertexSet_mono hwCc, hDb_D.vertexSet_mono hwDb⟩
            rw [hinter_CD, mem_singleton_iff] at this
            exact (hc_not_Db (this ▸ hwDb)).elim
          · have : w ∈ V(R₁) ∩ V(D) := ⟨hR1D_le.vertexSet_mono hwR1D, hDb_D.vertexSet_mono hwDb⟩
            rwa [hR₁_ft.2.2] at this
          · have : w ∈ V(D_c) ∩ V(D_b) := ⟨hwDc, hwDb⟩
            rwa [hinter_DcDb] at this
          · exact (disjoint_left.mp hdisj_PQ
              (hPd_P.vertexSet_mono hwPd) ((hDb_D.trans hD_Q).vertexSet_mono hwDb)).elim
          · have : w ∈ V(R₂) ∩ V(Q) :=
              ⟨hR2c_le.vertexSet_mono hwR2c, (hDb_D.trans hD_Q).vertexSet_mono hwDb⟩
            rw [hR₂_ft.2.2, mem_singleton_iff] at this
            exact (hc_not_Db (this ▸ hwDb)).elim
        · rintro w rfl
          exact ⟨hDb_path.left_mem, Or.inl (Or.inr (Or.inl hR1D_G.right_mem))⟩
      · apply Subset.antisymm
        · rintro w ⟨hwDb, hw_bar⟩
          have : w ∈ V(Q) ∩ S.Ω.bar := ⟨(hDb_D.trans hD_Q).vertexSet_mono hwDb, hw_bar⟩
          rw [hQ_bar_inter, mem_insert_iff, mem_singleton_iff] at this
          rcases this with rfl | rfl
          · exact (ha_not_D (hDb_D.vertexSet_mono hwDb)).elim
          · rfl
        · rintro w rfl
          exact ⟨hDb_path.right_mem, hQ.2.2.2⟩
    have hc_not_R2t : c ∉ V(R2t) := fun hc_R2t =>
      hz_ne_c <| Eq.symm <| by
        have : c ∈ V(R2t) ∩ V(R2c) := ⟨hc_R2t, hR2c_path.right_mem⟩
        rwa [hinter_R2, mem_singleton_iff] at this
    have hL₃_ft' : IsFromToPathWithEnds S.G L₃ X_N S.Ω.bar z t₃ := by
      refine ⟨hL₃_ft.1, ?_, hL₃_ft.2.2⟩
      apply Subset.antisymm
      · rintro w ⟨hwL₃, ((hwR1C | hwCc) | (hwR1D | hwDc)) | (hwPd | hwR2c)⟩
        · exact (disjoint_left.mp hdisj_R₁R₂
            (hR1C_le.vertexSet_mono hwR1C) ((hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃)).elim
        · have : w ∈ V(R₂) ∩ V(Q) :=
            ⟨(hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃, (hCc_C.trans hC_Q).vertexSet_mono hwCc⟩
          rw [hR₂_ft.2.2, mem_singleton_iff] at this
          exact (hc_not_R2t (this ▸ hL₃_R2t.vertexSet_mono hwL₃)).elim
        · exact (disjoint_left.mp hdisj_R₁R₂
            (hR1D_le.vertexSet_mono hwR1D) ((hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃)).elim
        · have : w ∈ V(R₂) ∩ V(Q) :=
            ⟨(hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃, (hDc_D.trans hD_Q).vertexSet_mono hwDc⟩
          rw [hR₂_ft.2.2, mem_singleton_iff] at this
          exact (hc_not_R2t (this ▸ hL₃_R2t.vertexSet_mono hwL₃)).elim
        · have : w ∈ V(P_d) ∩ V(R₂) := ⟨hwPd, (hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃⟩
          rwa [hPd_ft.2.2] at this
        · have : w ∈ V(R2t) ∩ V(R2c) := ⟨hL₃_R2t.vertexSet_mono hwL₃, hwR2c⟩
          rwa [hinter_R2] at this
      · rintro w rfl
        exact ⟨hL₃_ft.1.left_mem, Or.inr (Or.inl hPd_ft.1.right_mem)⟩
    have hdisj_L₁L₂ : Disjoint V(C_a) V(D_b) := by
      rw [disjoint_left]
      intro w hwCa hwDb
      have : w ∈ V(C) ∩ V(D) := ⟨hCa_C.vertexSet_mono hwCa, hDb_D.vertexSet_mono hwDb⟩
      rw [hinter_CD, mem_singleton_iff] at this
      exact hc_not_Ca (this ▸ hwCa)
    have hdisj_L₁L₃ : Disjoint V(C_a) V(L₃) := by
      rw [disjoint_left]
      intro w hwCa hwL₃
      have : w ∈ V(R₂) ∩ V(Q) :=
        ⟨(hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃, (hCa_C.trans hC_Q).vertexSet_mono hwCa⟩
      rw [hR₂_ft.2.2, mem_singleton_iff] at this
      exact hc_not_Ca (this ▸ hwCa)
    have hdisj_L₂L₃ : Disjoint V(D_b) V(L₃) := by
      rw [disjoint_left]
      intro w hwDb hwL₃
      have : w ∈ V(R₂) ∩ V(Q) :=
        ⟨(hL₃_R2t.trans hR2t_le).vertexSet_mono hwL₃, (hDb_D.trans hD_Q).vertexSet_mono hwDb⟩
      rw [hR₂_ft.2.2, mem_singleton_iff] at this
      exact hc_not_Db (this ▸ hwDb)
    have hdisj_L : Pairwise (fun i j : Fin 3 => Disjoint V(![C_a, D_b, L₃] i)
        V(![C_a, D_b, L₃] j)) :=
      pairwise_disjoint_fin3 hdisj_L₁L₂ hdisj_L₁L₃ hdisj_L₂L₃
    have hL_all : ∀ i : Fin 3,
        IsFromToPathWithEnds S.G (![C_a, D_b, L₃] i) X_N S.Ω.bar (![u₁, v₁, z] i) (![a, b, t₃] i) :=
            by
      intro i
      fin_cases i
      · exact hL₁_ft
      · exact hL₂_ft
      · exact hL₃_ft'
    have hred := (redirectsTo_of_disjoint_fromToPaths hdisj_L hL_all).2.2.2.2
    rw [range_fin3, range_fin3] at hred
    exact ⟨N₁, N₂, N₃, d, c, hdc_ne, hN₁_G, hN₂_G, hN₃_G,
      hinter_N₁N₂, hinter_N₁N₃, hinter_N₂N₃,
      u₁, hu₁_int, v₁, hv₁_int, z, hz_int,
      a, hQ.2.2.1, b, hQ.2.2.2, t₃, ht₃_bar, hred⟩

/-- Helper for (5.3): once `a, b, r ∈ {s₁, t₁, s₂, t₂}` for a cross `{P₁, P₂}` of `S₁` where `r =
s₂`,
we must have `t₂ ∈ Ω(b, a)` and `{s₁, t₁} = {a, b}`, allowing us to apply
`theorem_5_3_of_normalized`. -/
private theorem theorem_5_3_of_s₂_eq_r {S₁ : Society α β} {Q P₁ P₂ : Graph α β}
    {a b r s₁ t₁ t₂ : α}
    (hG : S₁.G = S.G)
    (hQ : S.IsOmegaPathWithEnds Q a b)
    (hQ_ind : S.G.induce V(Q) = Q)
    (hab_empty : S.Ω.interval a b = ∅)
    (hcatch : Catches (S.Ω.bar \ {a, b}) (deleteVertices S.G V(Q)))
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {a, b})
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₁ : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcw_arb : S₁.Ω.IsClockwise3 a r b)
    (hdisj_P : Disjoint V(P₁) V(P₂))
    (hP₁ : S₁.IsOmegaPathWithEnds P₁ s₁ t₁)
    (hP₂ : S₁.IsOmegaPathWithEnds P₂ r t₂)
    (hcr_ends : S₁.Ω.Crosses s₁ t₁ r t₂)
    (ha_mem : a ∈ ({s₁, t₁, r, t₂} : Set α))
    (hb_mem : b ∈ ({s₁, t₁, r, t₂} : Set α)) :
    (∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂) ∨
      (∃ N₁ N₂ N₃ : Graph α β, S.IsTripod N₁ N₂ N₃) := by
  have hr_not_bar : r ∉ S.Ω.bar := by
    have hr_int : r ∈ pathInternalVerts S.G Q := by
      rw [hQ.1.pathInternalVerts_eq]
      exact hr_Q
    exact disjoint_left.mp hno_int hr_int
  obtain ⟨_, h₁_ar, h₁_rb, _, h_ba_sdiff⟩ :=
    S.Ω.extension_intervals hbar₁ hrest₁ hab_empty hcw_arb
  have h_not_empty := hcr_ends.symm.not_interval_empty
  have ht₂_ne_a : t₂ ≠ a := fun h => h_not_empty (Or.inr (h ▸ h₁_ar))
  have ht₂_ne_b : t₂ ≠ b := fun h => h_not_empty (Or.inl (h ▸ h₁_rb))
  have ht₂_bar : t₂ ∈ S.Ω.bar := by
    have ht₂_bar₁ : t₂ ∈ S₁.Ω.bar := hP₂.2.2.2
    rw [hbar₁, mem_union, mem_singleton_iff] at ht₂_bar₁
    exact ht₂_bar₁.resolve_right hP₂.2.1.symm
  have ht₂_ba : t₂ ∈ S.Ω.interval b a := by
    rw [h_ba_sdiff]
    exact ⟨ht₂_bar, fun h => by
      rcases h with rfl | h_eq
      · exact ht₂_ne_a rfl
      · exact ht₂_ne_b (mem_singleton_iff.mp h_eq)⟩
  have ha_ne_r : a ≠ r := fun h => hr_Q.2 (Or.inl h.symm)
  have hb_ne_r : b ≠ r := fun h => hr_Q.2 (Or.inr (mem_singleton_iff.mpr h.symm))
  have ha_s₁t₁ : a = s₁ ∨ a = t₁ := by
    rcases ha_mem with rfl | rfl | rfl | h_eq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (ha_ne_r rfl).elim
    · exact (ht₂_ne_a (mem_singleton_iff.mp h_eq).symm).elim
  have hb_s₁t₁ : b = s₁ ∨ b = t₁ := by
    rcases hb_mem with rfl | rfl | rfl | h_eq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hb_ne_r rfl).elim
    · exact (ht₂_ne_b (mem_singleton_iff.mp h_eq).symm).elim
  have hP₁_ab : IsGraphPathWithEnds S.G P₁ a b := by
    have hP₁_G : IsGraphPathWithEnds S.G P₁ s₁ t₁ := hG ▸ hP₁.1
    rcases ha_s₁t₁ with rfl | rfl <;> rcases hb_s₁t₁ with rfl | rfl
    · exact (hQ.2.1 rfl).elim
    · exact hP₁_G
    · exact hP₁_G.symm
    · exact (hQ.2.1 rfl).elim
  have hP₂_rt₂ : IsGraphPathWithEnds S.G P₂ r t₂ := hG ▸ hP₂.1
  exact S.theorem_5_3_of_normalized hQ hQ_ind hno_int hab_empty hcatch hr_Q.1
    hdisj_P hP₁_ab hP₂_rt₂ ht₂_ba

/-- **Graph Minors IX, (5.3)** (page 53):
"Let $Q$ be an induced $\Omega$-path in $(K, \Omega)$ with ends $a, b$ such that $\Omega(a,
b) = \emptyset$ and $\bar{\Omega} - \{a, b\}$ catches $K \setminus V(Q)$, and no internal
vertex of $Q$ is in $\bar{\Omega}$. Let $r \in V(Q) - \{a, b\}$, and let $\Omega_1$ be the
cyclic permutation in $V(K)$ with $\bar{\Omega}_1 = \bar{\Omega} \cup \{r\}$ and $\Omega_1
\mid \bar{\Omega} = \Omega$, and with $(a, r, b)$ $\Omega_1$-clockwise. If $(K, \Omega_1)$
has a cross then $(K, \Omega)$ has a cross or tripod." -/
theorem theorem_5_3_proof [Finite V(S.G)] [Finite E(S.G)]
    {S₁ : Society α β} {Q : Graph α β} {a b r : α}
    (hG : S₁.G = S.G)
    (hQ : S.IsOmegaPathWithEnds Q a b)
    (hQ_ind : S.G.induce V(Q) = Q)
    (hab_empty : S.Ω.interval a b = ∅)
    (hcatch : Catches (S.Ω.bar \ {a, b}) (deleteVertices S.G V(Q)))
    (hno_int : Disjoint (pathInternalVerts S.G Q) S.Ω.bar)
    (hr_Q : r ∈ V(Q) \ {a, b})
    (hbar₁ : S₁.Ω.bar = S.Ω.bar ∪ {r})
    (hrest₁ : S₁.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcw_arb : S₁.Ω.IsClockwise3 a r b)
    (hcross₁ : ∃ P₁ P₂ : Graph α β, S₁.IsCross P₁ P₂) :
    (∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂) ∨
      (∃ N₁ N₂ N₃ : Graph α β, S.IsTripod N₁ N₂ N₃) := by
  by_cases hcross : ∃ M₁ M₂ : Graph α β, S.IsCross M₁ M₂
  · exact Or.inl hcross
  · -- Choose a cross `{P₁, P₂}` of `S₁` minimizing `|V(P₁ ∪ P₂ ∪ Q)| + |E(P₁ ∪ P₂ ∪ Q)|`.
    let cost (P₁ P₂ : Graph α β) : ℕ :=
      (V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q)).ncard +
        (E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q)).ncard
    have hex : ∃ n : ℕ, ∃ P₁ P₂ : Graph α β, S₁.IsCross P₁ P₂ ∧ cost P₁ P₂ = n := by
      rcases hcross₁ with ⟨P₁, P₂, hcr⟩
      exact ⟨cost P₁ P₂, P₁, P₂, hcr, rfl⟩
    classical
    obtain ⟨P₁, P₂, hcr₁, hcost_eq⟩ := Nat.find_spec hex
    have hmin_cost : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' → cost P₁ P₂ ≤ cost P₁' P₂' := by
      intro P₁' P₂' hcr'
      rw [hcost_eq]
      exact Nat.find_min' hex ⟨P₁', P₂', hcr', rfl⟩
    have hmin : ∀ P₁' P₂' : Graph α β, S₁.IsCross P₁' P₂' →
        subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q ≤
          subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q →
        V(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
          V(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) ∧
        E(subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q) =
          E(subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q) := by
      intro P₁' P₂' hcr' hle
      let H' := subgraphUnion S.G (subgraphUnion S.G P₁' P₂') Q
      let H := subgraphUnion S.G (subgraphUnion S.G P₁ P₂) Q
      rcases hcr₁ with ⟨_, s₁, t₁, s₂, t₂, hP₁, hP₂, _⟩
      have hH_le : H ≤ S.G :=
        subgraphUnion_le (subgraphUnion_le (hG ▸ hP₁.1.le) (hG ▸ hP₂.1.le)) hQ.1.le
      have hVH_fin : V(H).Finite := toFinite V(S.G) |>.subset hH_le.vertexSet_mono
      have hEH_fin : E(H).Finite := toFinite E(S.G) |>.subset hH_le.edgeSet_mono
      have hV_le : V(H').ncard ≤ V(H).ncard := ncard_le_ncard hle.vertexSet_mono hVH_fin
      have hE_le : E(H').ncard ≤ E(H).ncard := ncard_le_ncard hle.edgeSet_mono hEH_fin
      have h_cost : V(H).ncard + E(H).ncard ≤ V(H').ncard + E(H').ncard := hmin_cost P₁' P₂' hcr'
      have hV_ge : V(H).ncard ≤ V(H').ncard := by omega
      have hE_ge : E(H).ncard ≤ E(H').ncard := by omega
      exact ⟨eq_of_subset_of_ncard_le hle.vertexSet_mono hV_ge hVH_fin,
        eq_of_subset_of_ncard_le hle.edgeSet_mono hE_ge hEH_fin⟩
    rcases hcr₁ with ⟨hdisj_P, s₁, t₁, s₂, t₂, hP₁, hP₂, hcr_ends⟩
    have hclaim1 := S.lemma_5_3_claim_1 hG hbar₁ hrest₁ hab_empty hcw_arb hQ hno_int hr_Q
      hdisj_P hP₁ hP₂ hcr_ends hmin
    obtain ⟨ha_mem, hb_mem⟩ := hclaim1.resolve_left hcross
    have hr_mem : r ∈ ({s₁, t₁, s₂, t₂} : Set α) :=
      S.mem_ends_of_isCross_of_not_hasCross hG hbar₁ hrest₁ hcross
        hdisj_P hP₁ hP₂ hcr_ends
    -- Normalize `(P₁, s₁, t₁)` and `(P₂, s₂, t₂)` so that `r` is the left end of the second path.
    rcases hr_mem with rfl | rfl | rfl | h_eq
    · -- `r = s₁`: swap `P₁` and `P₂`.
      refine S.theorem_5_3_of_s₂_eq_r hG hQ hQ_ind hab_empty hcatch hno_int hr_Q
        hbar₁ hrest₁ hcw_arb hdisj_P.symm hP₂ hP₁ hcr_ends.symm ?_ ?_
      · rcases ha_mem with ha | ha | ha | ha <;> simp_all
      · rcases hb_mem with hb | hb | hb | hb <;> simp_all
    · -- `r = t₁`: swap `P₁` and `P₂` and reverse `P₁`.
      refine S.theorem_5_3_of_s₂_eq_r hG hQ hQ_ind hab_empty hcatch hno_int hr_Q
        hbar₁ hrest₁ hcw_arb hdisj_P.symm hP₂ hP₁.symm hcr_ends.symm.swap_right ?_ ?_
      · rcases ha_mem with ha | ha | ha | ha <;> simp_all
      · rcases hb_mem with hb | hb | hb | hb <;> simp_all
    · -- `r = s₂`: already normalized.
      exact S.theorem_5_3_of_s₂_eq_r hG hQ hQ_ind hab_empty hcatch hno_int hr_Q
        hbar₁ hrest₁ hcw_arb hdisj_P hP₁ hP₂ hcr_ends ha_mem hb_mem
    · -- `r = t₂`: reverse `P₂`.
      have hr_t₂ : r = t₂ := mem_singleton_iff.mp h_eq
      subst hr_t₂
      refine S.theorem_5_3_of_s₂_eq_r hG hQ hQ_ind hab_empty hcatch hno_int hr_Q
        hbar₁ hrest₁ hcw_arb hdisj_P hP₁ hP₂.symm hcr_ends.swap_right ?_ ?_
      · rcases ha_mem with ha | ha | ha | ha <;> simp_all
      · rcases hb_mem with hb | hb | hb | hb <;> simp_all

/-! ## Proof of (5.4): Contracting a Separating Path and Tripod-to-Cross Reduction -/

/-- Contraction map sending every vertex in `V(Q)` to `a` and fixing all other vertices. -/
noncomputable def contractMap (Q : Graph α β) (a u : α) : α :=
  by classical exact if u ∈ V(Q) then a else u

theorem contractMap_of_mem {Q : Graph α β} {a u : α} (hu : u ∈ V(Q)) :
    contractMap Q a u = a := by
  simp [contractMap, hu]

theorem contractMap_of_notMem {Q : Graph α β} {a u : α} (hu : u ∉ V(Q)) :
    contractMap Q a u = u := by
  simp [contractMap, hu]

private theorem contractMap_eq_self_of_ne {Q : Graph α β} {a u : α}
    (h : contractMap Q a u ≠ a) : u ∉ V(Q) ∧ contractMap Q a u = u := by
  by_cases hu : u ∈ V(Q)
  · exact (h (contractMap_of_mem hu)).elim
  · exact ⟨hu, contractMap_of_notMem hu⟩

private theorem contractMap_mem {G₁ Q : Graph α β} {a u : α} (hu : u ∈ V(G₁)) :
    contractMap Q a u ∈ (V(G₁) \ V(Q)) ∪ {a} := by
  by_cases huQ : u ∈ V(Q)
  · rw [contractMap_of_mem huQ]
    exact Or.inr rfl
  · rw [contractMap_of_notMem huQ]
    exact Or.inl ⟨hu, huQ⟩

/-- The graph `G''` obtained from `G₁` by contracting `V(Q)` onto `a`. -/
noncomputable def contractGraph (G₁ Q : Graph α β) (a : α) : Graph α β where
  vertexSet := (V(G₁) \ V(Q)) ∪ {a}
  edgeSet := E(G₁)
  IsLink e x y := ∃ u v : α, G₁.IsLink e u v ∧ x = contractMap Q a u ∧ y = contractMap Q a v
  isLink_symm _ _ := ⟨fun _ _ ⟨u, v, huv, hx, hy⟩ => ⟨v, u, huv.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y z w := by
    rintro ⟨u₁, v₁, h₁, rfl, rfl⟩ ⟨u₂, v₂, h₂, rfl, rfl⟩
    rcases h₁.left_eq_or_eq h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      obtain ⟨u, v, huv⟩ := G₁.exists_isLink_of_mem_edgeSet he
      exact ⟨contractMap Q a u, contractMap Q a v, u, v, huv, rfl, rfl⟩
    · rintro ⟨_, _, u, v, huv, _, _⟩
      exact huv.edge_mem
  left_mem_of_isLink e x y := by
    rintro ⟨u, _, huv, rfl, _⟩
    exact contractMap_mem huv.left_mem

@[simp]
private theorem vertexSet_contractGraph (G₁ Q : Graph α β) (a : α) :
    V(contractGraph G₁ Q a) = (V(G₁) \ V(Q)) ∪ {a} := rfl

@[simp]
private theorem edgeSet_contractGraph (G₁ Q : Graph α β) (a : α) :
    E(contractGraph G₁ Q a) = E(G₁) := rfl

theorem deleteVertices_contractGraph {G₁ Q : Graph α β} {a : α} (ha_Q : a ∈ V(Q)) :
    deleteVertices (contractGraph G₁ Q a) {a} = deleteVertices G₁ V(Q) := by
  refine Graph.ext ?_ fun e x y => ?_
  · ext z
    simp only [vertexSet_deleteVertices, vertexSet_contractGraph, mem_sdiff, mem_union,
      mem_singleton_iff]
    constructor
    · rintro ⟨hz | rfl, hne⟩
      · exact hz
      · exact (hne rfl).elim
    · rintro ⟨hz₁, hzQ⟩
      exact ⟨Or.inl ⟨hz₁, hzQ⟩, fun h => hzQ (h ▸ ha_Q)⟩
  · simp only [deleteVertices_isLink, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, v, huv, hx_eq, hy_eq⟩, hxa, hya⟩
      obtain ⟨huQ, hu_eq⟩ := contractMap_eq_self_of_ne (hx_eq ▸ hxa)
      obtain ⟨hvQ, hv_eq⟩ := contractMap_eq_self_of_ne (hy_eq ▸ hya)
      have hxu : x = u := hx_eq.trans hu_eq
      have hyv : y = v := hy_eq.trans hv_eq
      exact ⟨hxu ▸ hyv ▸ huv, hxu ▸ huQ, hyv ▸ hvQ⟩
    · rintro ⟨hxy, hxQ, hyQ⟩
      exact ⟨⟨x, y, hxy, (contractMap_of_notMem hxQ).symm, (contractMap_of_notMem hyQ).symm⟩,
        fun h => hxQ (h ▸ ha_Q), fun h => hyQ (h ▸ ha_Q)⟩

theorem deleteVertices_eq_of_isGraphSeparation {G G₁ G₂ Q : Graph α β}
    (hsep : IsGraphSeparation G G₁ G₂) (hinter : V(G₁) ∩ V(G₂) = V(Q)) :
    deleteVertices G V(G₂) = deleteVertices G₁ V(Q) := by
  refine Graph.ext ?_ fun e x y => ?_
  · ext z
    simp only [vertexSet_deleteVertices, mem_sdiff]
    rw [← hsep.2.2.1, ← hinter]
    simp only [mem_union, mem_inter_iff]
    tauto
  · simp only [deleteVertices_isLink]
    constructor
    · rintro ⟨hxy, hx₂, hy₂⟩
      have he : e ∈ E(G₁) ∪ E(G₂) := hsep.2.2.2.1 ▸ hxy.edge_mem
      rcases he with he₁ | he₂
      · have hxy₁ : G₁.IsLink e x y := (hsep.1.isLink_iff he₁).mpr hxy
        have hxQ : x ∉ V(Q) := fun h => hx₂ (hinter ▸ h).2
        have hyQ : y ∉ V(Q) := fun h => hy₂ (hinter ▸ h).2
        exact ⟨hxy₁, hxQ, hyQ⟩
      · have hxy₂ : G₂.IsLink e x y := (hsep.2.1.isLink_iff he₂).mpr hxy
        exact (hx₂ hxy₂.left_mem).elim
    · rintro ⟨hxy₁, hxQ, hyQ⟩
      refine ⟨hxy₁.mono hsep.1, fun hx₂ => hxQ ?_, fun hy₂ => hyQ ?_⟩
      · rw [← hinter]; exact ⟨hxy₁.left_mem, hx₂⟩
      · rw [← hinter]; exact ⟨hxy₁.right_mem, hy₂⟩

/-- Any two vertices in `V(Q)` are connected by a walk in `G₁` whose support lies in `V(Q)`. -/
theorem exists_walk_in_Q {G₁ Q : Graph α β} {a b u v : α}
    (hQ : IsGraphPathWithEnds G₁ Q a b) (hu : u ∈ V(Q)) (hv : v ∈ V(Q)) :
    ∃ W : GraphWalk G₁ u v, ∀ z ∈ W.support, z ∈ V(Q) := by
  obtain ⟨P_uv, hPuv_Q, _, hPuv_G₁⟩ := hQ.exists_subpath hu hv
  obtain ⟨hPuv_le, W₀, _, hV₀, _⟩ := hPuv_G₁
  obtain ⟨W, hW_supp, _⟩ := W₀.exists_transfer
    (fun _ _ _ _ hl => hl.mono hPuv_le) (fun _ hx => hPuv_le.vertexSet_mono (by rw [hV₀]; exact hx))
  refine ⟨W, fun z hz => hPuv_Q.vertexSet_mono ?_⟩
  rw [hV₀, mem_ofPred_eq, ← hW_supp]
  exact hz

end Society
end PaperLib.GraphMinor.GM09
end
