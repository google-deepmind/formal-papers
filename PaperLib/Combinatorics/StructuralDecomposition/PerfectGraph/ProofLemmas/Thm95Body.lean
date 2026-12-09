/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95BodyPart1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Knots
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StriationCompl
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KnotFromTwist
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95OneEndExtension
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95Claim3Propagate
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95ClosingPropagate
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95Offspring
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S09.Thm_9_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S09.Thm_9_3

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95Body`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm95BodyPart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm95Body
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.Types.Knots PaperLib.PerfectGraph.Types.Knots.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem closing [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : Setup Gx S T) (hF : Cand Gx S T F) (hmin : Minimal Gx S T F)
    (_hnot : ¬ LocalForStriation Gx S T (attachments Gx F (striationVertices S T)))
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T)) :
    Complete Gx
      (attachments Gx F (striationVertices S T) ∩ (⋃ i : Fin m, stripVertices (S i)))
      (attachments Gx F (striationVertices S T) ∩
        (⋃ j : Fin n, stripVertices (T j))) := by
  classical
  have := Fintype.ofFinite V
  intro u hu w hw
  by_contra huw
  have hs0 := hs
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := hs0
  have hL : IsStriation Gx S T := hmax.1
  obtain ⟨W, hW, hW3, hWF⟩ :=
    minimal_path_between_attachments hL hF hmin hu.1 hw.1 hu.2 hw.2 huw
  obtain ⟨i, huS⟩ := Set.mem_iUnion.mp hu.2
  obtain ⟨j, hwT⟩ := Set.mem_iUnion.mp hw.2
  obtain ⟨P₀, hP₀, huP⟩ := exists_rung_through (hL.1 i) huS
  obtain ⟨Q₀, hQ₀, hwQ⟩ := exists_rung_through (hL.2.1 j) hwT
  obtain ⟨i', j', hii', hjj', htwist⟩ := exists_twist_through hL i j
  obtain ⟨P₀', hP₀'⟩ := exists_rung (hL.1 i')
  obtain ⟨Q₀', hQ₀'⟩ := exists_rung (hL.2.1 j')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    KnotFromTwist.exists_knot_of_twist hL hii' hjj' htwist hP₀ hP₀' hQ₀ hQ₀'
  have mP₁ : ∀ v : V, v ∈ P₁ ↔ v ∈ P₀ := mem_iff_of_eq_or_reverse eP₁
  have mP₂ : ∀ v : V, v ∈ P₂ ↔ v ∈ P₀' := mem_iff_of_eq_or_reverse eP₂
  have mQ₁ : ∀ v : V, v ∈ Q₁ ↔ v ∈ Q₀ := mem_iff_of_eq_or_reverse eQ₁
  have mQ₂ : ∀ v : V, v ∈ Q₂ ↔ v ∈ Q₀' := mem_iff_of_eq_or_reverse eQ₂
  have huP₁ : u ∈ P₁ := (mP₁ u).mpr huP
  have hwQ₁ : w ∈ Q₁ := (mQ₁ w).mpr hwQ
  have hSmemP₁ : ∀ v ∈ P₁, v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, KnotFromTwist.mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩
  have hSmemP₂ : ∀ v ∈ P₂, v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', KnotFromTwist.mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)⟩
  have hTmemQ₁ : ∀ v ∈ Q₁, v ∈ (⋃ k : Fin n, stripVertices (T k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨j, KnotFromTwist.mem_stripVertices_of_isSRung hQ₀ ((mQ₁ v).mp hv)⟩
  have hTmemQ₂ : ∀ v ∈ Q₂, v ∈ (⋃ k : Fin n, stripVertices (T k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨j', KnotFromTwist.mem_stripVertices_of_isSRung hQ₀' ((mQ₂ v).mp hv)⟩
  have hVP₁ : ∀ v ∈ P₁, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_left _ (hSmemP₁ v hv)
  have hVP₂ : ∀ v ∈ P₂, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_left _ (hSmemP₂ v hv)
  have hVQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_right _ (hTmemQ₁ v hv)
  have hVQ₂ : ∀ v ∈ Q₂, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_right _ (hTmemQ₂ v hv)
  have hFK : F ⊆ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂})ᶜ := by
    intro f hf hfK
    refine hF.1 hf ?_
    rcases hfK with ((hv | hv) | hv) | hv
    · exact hVP₁ f hv
    · exact hVP₂ f hv
    · exact hVQ₁ f hv
    · exact hVQ₂ f hv
  have huK : u ∈ attachments Gx F
      ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
        {v : V | v ∈ Q₂}) := by
    obtain ⟨-, f, hfF, huf⟩ := hu.1
    exact ⟨Or.inl (Or.inl (Or.inl huP₁)), f, hfF, huf⟩
  have hwK : w ∈ attachments Gx F
      ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
        {v : V | v ∈ Q₂}) := by
    obtain ⟨-, f, hfF, hwf⟩ := hw.1
    exact ⟨Or.inl (Or.inr hwQ₁), f, hfF, hwf⟩
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂
      (attachments Gx F
        ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
          {v : V | v ∈ Q₂})) := by
    rintro ⟨-, -, -, hcomplete⟩
    exact huw (hcomplete u ⟨huK, Or.inl huP₁⟩ w ⟨hwK, Or.inl hwQ₁⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    d12, d1q1, d1q2, d2q1, d2q2, dqq, l1, l2, l3, l4, hantiP, hcompQ,
    E11, E12, E21, E22, N11, N12, N21, N22⟩ := id hknot
  obtain ⟨ha₁P, hb₁P⟩ := PathBasics.isPathFrom_ends_mem hp₁
  obtain ⟨ha₂P, hb₂P⟩ := PathBasics.isPathFrom_ends_mem hp₂
  obtain ⟨hx₁Q, hy₁Q⟩ := PathBasics.isPathFrom_ends_mem hq₁
  obtain ⟨hx₂Q, hy₂Q⟩ := PathBasics.isPathFrom_ends_mem hq₂
  have hab₁ : a₁ ≠ b₁ := PathBasics.isPathFrom_ends_ne hp₁ l1
  have hab₂ : a₂ ≠ b₂ := PathBasics.isPathFrom_ends_ne hp₂ l2
  have hxy₁ : x₁ ≠ y₁ := PathBasics.isPathFrom_ends_ne hq₁ l3
  have hxy₂ : x₂ ≠ y₂ := PathBasics.isPathFrom_ends_ne hq₂ l4
  have ax1a1 : Gx.Adj x₁ a₁ := adj_end hab₁ hxy₁ hx₁Q N11
  have ay1b1 : Gx.Adj y₁ b₁ := adj_end hab₁.symm hxy₁.symm hy₁Q (swap_N N11)
  have ax1a2 : Gx.Adj x₁ a₂ := adj_end hab₂ hxy₁ hx₁Q N21
  have ay1b2 : Gx.Adj y₁ b₂ := adj_end hab₂.symm hxy₁.symm hy₁Q (swap_N N21)
  have ax2a1 : Gx.Adj x₂ a₁ := adj_end hab₁ hxy₂ hx₂Q N12
  have ay2b1 : Gx.Adj y₂ b₁ := adj_end hab₁.symm hxy₂.symm hy₂Q (swap_N N12)
  have ay2a2 : Gx.Adj y₂ a₂ := adj_end hab₂ hxy₂.symm hy₂Q N22
  have ax2b2 : Gx.Adj x₂ b₂ := adj_end hab₂.symm hxy₂ hx₂Q (swap_N N22)
  have key : ∀ f ∈ F, ∀ v ∈ P₁, ∀ z ∈ P₂,
      Gx.Adj f v → Gx.Adj f z → False := by
    intro f hf v hv z hz hfv hfz
    exact hii' ((hF.2.2 f hf).1 i i'
      ⟨v, ⟨hfv, hVP₁ v hv⟩,
        KnotFromTwist.mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩
      ⟨z, ⟨hfz, hVP₂ z hz⟩,
        KnotFromTwist.mem_stripVertices_of_isSRung hP₀' ((mP₂ z).mp hz)⟩)
  have cover₁ : ∀ z ∈ Q₁, Gx.Adj z a₁ ∨ Gx.Adj z b₁ := cover_ends hab₁ hxy₁ N11
  have cover₂ : ∀ z ∈ Q₁, Gx.Adj z a₂ ∨ Gx.Adj z b₂ := cover_ends hab₂ hxy₁ N21
  have out3 : ∀ (a b : V) (P' R : List V) (r₁ r₂ : V),
      (∀ z ∈ Q₁, Gx.Adj z a ∨ Gx.Adj z b) →
      IsPathFrom Gx R r₁ r₂ → (∀ z ∈ R, z ∈ F) →
      (∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gx.Adj r₁ z ↔ Gx.Adj a z)) →
      (∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gx.Adj r₂ z ↔ Gx.Adj b z)) → False := by
    intro a b P' R r₁ r₂ hcover hR hRF hcopy₁ hcopy₂
    obtain ⟨hr₁R, hr₂R⟩ := PathBasics.isPathFrom_ends_mem hR
    have hall : ∀ z ∈ Q₁, z ∈ attachments Gx F (striationVertices S T) := by
      intro z hz
      rcases hcover z hz with hza | hzb
      · exact ⟨hVQ₁ z hz, r₁, hRF r₁ hr₁R,
          ((hcopy₁ z (Or.inl (Or.inr hz))).mpr hza.symm).symm⟩
      · exact ⟨hVQ₁ z hz, r₂, hRF r₂ hr₂R,
          ((hcopy₂ z (Or.inl (Or.inr hz))).mpr hzb.symm).symm⟩
    obtain ⟨z, hzQ, hznot⟩ := hanti j Q₀ hQ₀
    exact hznot (hall z ((mQ₁ z).mpr hzQ))
  have h93 := _root_.PaperLib.PerfectGraph.Statements.S09.SPGT.thm_9_3 Gx hberge P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂
    ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂}) rfl hnoenl hnoover hnoovercompl F hFK hF.2.1 hnl
  rcases h93 with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨v, ⟨hfv, -⟩, hvP⟩, ⟨z, ⟨hfz, -⟩, hzP⟩, -⟩ := h1
    exact key f hfF v hvP z hzP hfv hfz
  · apply closing_outcome2_maximality_gap hs hF hmin hone hanti hii' hjj'
      hP₀ hP₀' hQ₀ hQ₀' mP₁ mP₂ mQ₁ mQ₂ hu.1 hw.1 huP hwQ huw hW hW3 hWF
      hknot hp₁ hp₂ hq₁ hq₂
    exact h2
  · obtain ⟨a, b, P, P', hcase, R, r₁, r₂, hR, hRF, -, hcopy₁, hcopy₂, -, -⟩ := h3
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · exact out3 a b P' R r₁ r₂ (by rw [h.1, h.2.1]; exact cover₁)
        hR hRF hcopy₁ hcopy₂
    · exact out3 a b P' R r₁ r₂
        (by rw [h.1, h.2.1]; exact fun z hz => (cover₁ z hz).symm)
        hR hRF hcopy₁ hcopy₂
    · exact out3 a b P' R r₁ r₂ (by rw [h.1, h.2.1]; exact cover₂)
        hR hRF hcopy₁ hcopy₂
    · exact out3 a b P' R r₁ r₂
        (by rw [h.1, h.2.1]; exact fun z hz => (cover₂ z hz).symm)
        hR hRF hcopy₁ hcopy₂
  · obtain ⟨x, y, Q', hcase, f, hfF, hcopy, -⟩ := h4
    have step : ∀ v ∈ P₁, ∀ z ∈ P₂, Gx.Adj x v → Gx.Adj x z → False := by
      intro v hv z hz hxv hxz
      exact key f hfF v hv z hz
        ((hcopy v (Or.inl (Or.inl hv))).mpr hxv)
        ((hcopy z (Or.inl (Or.inr hz))).mpr hxz)
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · exact step a₁ ha₁P a₂ ha₂P (by rw [h.1]; exact ax1a1) (by rw [h.1]; exact ax1a2)
    · exact step b₁ hb₁P b₂ hb₂P (by rw [h.1]; exact ay1b1) (by rw [h.1]; exact ay1b2)
    · exact step a₁ ha₁P b₂ hb₂P (by rw [h.1]; exact ax2a1) (by rw [h.1]; exact ax2b2)
    · exact step b₁ hb₁P a₂ ha₂P (by rw [h.1]; exact ay2b1) (by rw [h.1]; exact ay2a2)

/-! ### The minimal counterexample cannot exist -/

omit [DecidableEq V] [Fintype V] in
theorem local_of_minimal [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : Setup Gx S T) (hF : Cand Gx S T F) (hmin : Minimal Gx S T F) :
    LocalForStriation Gx S T (attachments Gx F (striationVertices S T)) := by
  classical
  have := Fintype.ofFinite V
  by_contra hnot
  exact hnot
    ⟨fun i i' hi hi' => claim2 hs hF hmin hnot i i' hi hi',
      fun j Q hQ => claim3 hs hF hmin hnot j Q hQ,
      closing hs hF hmin hnot (fun i i' hi hi' => claim2 hs hF hmin hnot i i' hi hi')
        (fun j Q hQ => claim3 hs hF hmin hnot j Q hQ)⟩

end PaperLib.PerfectGraph.ProofLemmas.Thm95Body
