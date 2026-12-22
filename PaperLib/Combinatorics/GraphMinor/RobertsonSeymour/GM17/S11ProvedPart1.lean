/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S11
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S5Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S7Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S8Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9Proved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S9bProved
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S10Proved

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S10
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PasteCuff
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ArcDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.MarkCross
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ReplaceDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionDisc
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CutArcPaint
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.PushNode

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.CellPartitionMain

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.IndentMain

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.RegionBoundary

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.ThreeNodeReplace

/-!
# Graph Minors XVII: proved deductions of Section11

The portrayal deductions use the existing painting proofs. The definitions and
independent geometric lemmas are imported from `Section11`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM17

open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph

universe u v

/-! ## 1. Basic Lemmas on `tildeOfCells` and `gammaOfCells` -/

/-- **Graph Minors XVII, (11.1)** (page 189):
"Let $I, J$ be a partition of $C(\Gamma)$ with $\gamma(I), \gamma(J) \ne N(\Gamma)$ and
$|\gamma(I) \cap \gamma(J)| \le 3$. Then $|\gamma(I) \cap \gamma(J)| = 3$ and there is a
disc $\Delta \subseteq \Sigma$ such that* (i) *$\{c \in C(\Gamma) \colon c \subseteq
\Delta\}$ is one of $I, J$,* (ii) *$\alpha(\Delta)$ is small, and* (iii) *either
$\operatorname{bd}(\Delta)$ is a $\Gamma$-normal $O$-arc in $\Sigma$ and $N(\Gamma) \cap
\operatorname{bd}(\Delta) = \gamma(I) \cap \gamma(J)$, or $F \subseteq
\operatorname{bd}(\Delta) \subseteq F \cup \operatorname{bd}(\Sigma)$ and $N(\Gamma) \cap F
= \gamma(I) \cap \gamma(J)$ for some $\Gamma$-normal $I$-arc $F$." -/
theorem theorem_11_1_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 4))
    (hwarp : π.warp ≤ p)
    (hθ : 6 * p + 8 < θ)
    {I J : Set (Set π.S)}
    (hcov : I ∪ J = π.Γ.C) (hdisj : Disjoint I J)
    (hI_ne : π.Γ.tildeOfCells I ≠ π.Γ.N)
    (hJ_ne : π.Γ.tildeOfCells J ≠ π.Γ.N)
    (hcard_le : (π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J).ncard ≤ 3) :
    (π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J).ncard = 3 ∧
    ∃ Δ : Set π.S, IsClosedDisc Δ ∧
      ({c ∈ π.Γ.C | c ⊆ Δ} = I ∨ {c ∈ π.Γ.C | c ⊆ Δ} = J) ∧
      IsSmallWrt 𝒯 (π.areaGraph Δ) ∧
      ((IsOArc (discBd Δ) ∧ π.Γ.IsNormal (discBd Δ) ∧
          π.Γ.N ∩ discBd Δ = π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J) ∨
       (∃ F : Set π.S, ∃ n₁ n₂ : π.S,
          IsLineWithEnds F n₁ n₂ ∧ π.Γ.IsNormal F ∧ F ∩ bd π.S = {n₁, n₂} ∧
          F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧
          π.Γ.N ∩ F = π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J)) := by
  have : ConnectedSpace π.S := π.connected
  have hp_pos : 1 ≤ p := π.one_le_warp.trans hwarp
  have hred3 : π.IsRedundant 𝒯 θ (2 * p + 3) := hred.mono (by omega)
  have hθ3 : 4 * p + 5 < θ := by omega
  obtain ⟨h82_oarc, h82_card, h82_node⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred3 hwarp hθ3
  have hreg : ∀ R ∈ π.Γ.regions, IsOpenDisc R ∧ IsOArc (closure R \ R) :=
    fun R hR => ⟨theorem_8_1_proof
      h𝒯 π htrue hred3 hwarp hθ3 hR, h82_oarc R hR⟩
  have h83 : ∀ F : Set π.S, IsLine F → π.Γ.IsNormal F → F ∩ bd π.S = lineEnds F →
      (F ∩ π.Γ.N).ncard = 2 →
      ∃ Δ : Set π.S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧
        Δ ∩ π.Γ.N ⊆ F ∧ {c ∈ π.Γ.C | c ⊆ Δ}.ncard = 1 :=
    fun _ hL hnorm hFbd hcard =>
      theorem_8_3_proof h𝒯 π htrue hred3 hwarp hθ3 hL hnorm hFbd hcard
  have h85_two : ∀ F : Set π.S, IsOArc F → π.Γ.IsNormal F → (F ∩ π.Γ.N).ncard = 2 →
      ∃ Δ : Set π.S, IsClosedDisc Δ ∧ discBd Δ = F ∧
        Δ ∩ π.Γ.N ⊆ F ∧ {c ∈ π.Γ.C | c ⊆ Δ}.ncard ≤ 1 := by
    intro F hO hnorm hcard2
    obtain ⟨Δ, hΔ, hbd, _, hcases⟩ :=
      theorem_8_5_proof
        h𝒯 π htrue hred3 hwarp hθ3 hO hnorm (by omega)
    rcases hcases with ⟨hΔ_N, hΔ_c⟩ | ⟨hcard3, _⟩
    · exact ⟨Δ, hΔ, hbd, hΔ_N, hΔ_c⟩
    · omega
  obtain ⟨hcard_eq3, hcases⟩ :=
    PaperLib.GraphMinor.GM17.cellPartitionPainting π.S π.isSurface π.Γ hreg h82_card h82_node h83
        h85_two I J
      hcov hdisj hI_ne hJ_ne hcard_le
  refine ⟨hcard_eq3, ?_⟩
  have hθ_6 : (2 * p + 4) + max 3 (2 * p + 2) < θ := by omega
  rcases hcases with ⟨F, hO, hnorm, hNF, hΔ_cells⟩ | ⟨F, n₁, n₂, hF, hnorm, hFbd, hNF, hΔ_cells⟩
  · -- Case 1: `F` is a `Γ`-normal `O`-arc in `Σ`.
    have hFγ_le : (F ∩ π.domγ).ncard ≤ 2 * p + 4 := by
      have hsub : F ∩ π.domγ ⊆ π.Γ.N ∩ F := fun x hx => ⟨π.domγ_subset hx.2, hx.1⟩
      have hfin : (π.Γ.N ∩ F).Finite := π.Γ.finite_N.inter_of_left F
      have hle3 : (F ∩ π.domγ).ncard ≤ 3 := by
        calc (F ∩ π.domγ).ncard
          _ ≤ (π.Γ.N ∩ F).ncard := ncard_le_ncard hsub hfin
          _ = 3 := by rw [hNF, hcard_eq3]
      omega
    obtain ⟨Δ, hΔ, hbd, hsmall⟩ :=
      theorem_6_4_proof h𝒯 π htrue.1 hwarp hred hθ_6 hO hnorm hFγ_le
    refine ⟨Δ, hΔ, hΔ_cells Δ hΔ hbd, hsmall, Or.inl ?_⟩
    rw [hbd]
    exact ⟨hO, hnorm, hNF⟩
  · -- Case 2: `F` is a `Γ`-normal `I`-arc in `Σ`.
    have hFγ_le : 2 * p ≤ 2 * p + 4 ∧ (F ∩ π.domγ).ncard ≤ (2 * p + 4) - 2 * p := by
      have hsub : F ∩ π.domγ ⊆ π.Γ.N ∩ F := fun x hx => ⟨π.domγ_subset hx.2, hx.1⟩
      have hfin : (π.Γ.N ∩ F).Finite := π.Γ.finite_N.inter_of_left F
      have hle3 : (F ∩ π.domγ).ncard ≤ 3 := by
        calc (F ∩ π.domγ).ncard
          _ ≤ (π.Γ.N ∩ F).ncard := ncard_le_ncard hsub hfin
          _ = 3 := by rw [hNF, hcard_eq3]
      omega
    obtain ⟨Δ, hΔ, hF_bd, hbd_sub, hsmall⟩ :=
      theorem_6_3_proof h𝒯 π htrue.1 hwarp hred hθ_6
        hnorm hF hFbd hFγ_le
    exact ⟨Δ, hΔ, hΔ_cells Δ hΔ hF_bd hbd_sub, hsmall,
      Or.inr ⟨F, n₁, n₂, hF, hnorm, hFbd, hF_bd, hbd_sub, hNF⟩⟩

/-- Attachment bound for `π.areaGraph Δ` when `Δ` is bounded either by a `Γ`-normal `O$-arc with
$3$ nodes or by a `Γ`-normal $I$-arc $F$ with $3$ nodes and $\operatorname{bd}(\Sigma)$:
in either case, $\alpha(\Delta)$ has at most $2p + 3$ attachments in $G$. -/
private theorem ncard_attachments_areaGraph_le
    {α : Type u} {β : Type v} {G : Hypergraph α β} {p : ℕ}
    (π : Portrayal G) (hwarp : π.warp ≤ p)
    {Δ : Set π.S} (hΔ : IsClosedDisc Δ)
    (hbd_cases :
      (IsOArc (discBd Δ) ∧ π.Γ.IsNormal (discBd Δ) ∧ (π.Γ.N ∩ discBd Δ).ncard = 3) ∨
      (∃ F : Set π.S, ∃ n₁ n₂ : π.S,
        IsLineWithEnds F n₁ n₂ ∧ π.Γ.IsNormal F ∧ F ∩ bd π.S = {n₁, n₂} ∧
        F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧ (π.Γ.N ∩ F).ncard = 3)) :
    (attachments G (π.areaGraph Δ)).ncard ≤ 2 * p + 3 := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  let I₁ : Set (Set π.S) := {c ∈ π.Γ.C | c ⊆ Δ}
  let I₂ : Set (Set π.S) := {c ∈ π.Γ.C | ¬ c ⊆ Δ}
  have hcov : I₁ ∪ I₂ = π.Γ.C := by
    ext c
    simp only [I₁, I₂, mem_union, mem_sep_iff]
    exact ⟨fun h => h.elim And.left And.left, fun hc =>
        by by_cases h : c ⊆ Δ <;> [exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, h⟩]⟩
  have hdisj : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => h₂.2 h₁.2
  have hsep : G.IsSeparation (π.cellsUnion I₁) (π.cellsUnion I₂) :=
    π.isSeparation_cellsUnion hcov hdisj
  have hatt_sub_inter : attachments G (π.areaGraph Δ) ⊆
      (π.cellsUnion I₁ ∩ π.cellsUnion I₂).vertexSet :=
    attachments_subset_inter_of_isSeparation hsep
  have h21 := (theorem_2_1_proof π hcov hdisj).2
  rcases hbd_cases with ⟨_, hnorm, hcard3⟩ | ⟨F, n₁, n₂, hF, hnorm, hFbd, hF_bd, hbd_sub, hcard3⟩
  · -- Case 1: `discBd Δ` is a `Γ`-normal `O`-arc with `3` nodes.
    obtain ⟨hdich, hno_bd, _⟩ := normal_disc_cell_dichotomy π.isSurface π.Γ hΔ hnorm
    have hsub_nv : attachments G (π.areaGraph Δ) ⊆ π.nodeVertex '' (π.Γ.N ∩ discBd Δ) := by
      intro v hv
      have hv_inter := hatt_sub_inter hv
      rw [h21] at hv_inter
      rcases hv_inter with hγ | hbs
      · rw [mem_iUnion₂] at hγ
        rcases hγ with ⟨c₁, hc₁, hγ⟩
        rw [mem_iUnion₂] at hγ
        rcases hγ with ⟨c₂, hc₂, hγ⟩
        rw [← π.gammaImage_inter, Portrayal.mem_gammaImage_iff] at hγ
        rcases hγ with ⟨n, ⟨hnc₁, hndom⟩, rfl⟩
        have hc₂_out : c₂ ⊆ Set.univ \ Δ :=
          (hdich c₂ hc₂.1).resolve_left fun h => hc₂.2 (h.trans sdiff_subset)
        have hcl_inter :=
          (closure_cell_inter_disc_of_subset_compl π.isSurface π.Γ hΔ hnorm hc₂.1 hc₂_out).2
        have hn_Δ : n ∈ Δ := (isClosed_of_isClosedDisc hΔ).closure_subset_iff.mpr hc₁.2 hnc₁.1.1
        have hn_bdΔ : n ∈ discBd Δ := by
          have : n ∈ closure c₂ ∩ Δ := ⟨hnc₁.2.1, hn_Δ⟩
          rw [hcl_inter] at this
          exact this.2
        exact ⟨n, ⟨π.domγ_subset hndom, hn_bdΔ⟩, rfl⟩
      · rw [mem_iUnion₂] at hbs
        rcases hbs with ⟨n, ⟨c₁, hc₁, hbd₁, _⟩, _⟩
        have hc₁_out : c₁ ⊆ Set.univ \ Δ := hno_bd c₁ hc₁.1 hbd₁
        rcases hbd₁ with ⟨x, hxc₁, _⟩
        exact ((hc₁_out hxc₁).2 (hc₁.2 hxc₁)).elim
    have hfin : (π.Γ.N ∩ discBd Δ).Finite := π.Γ.finite_N.inter_of_left _
    have hle : (attachments G (π.areaGraph Δ)).ncard ≤ (π.Γ.N ∩ discBd Δ).ncard :=
      (ncard_le_ncard hsub_nv (hfin.image _)).trans (ncard_image_le hfin)
    omega
  · -- Case 2: `F` is a `Γ`-normal `I`-arc with ends `n₁, n₂` and `3` nodes.
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnb⟩ :=
      arc_disc_data π.isSurface hF hFbd hΔ hF_bd hbd_sub
    have hsep_F : ∀ c₁ ∈ I₁, ∀ c₂ ∈ I₂, tilde c₁ ∩ tilde c₂ ⊆ F := by
      intro c₁ hc₁ c₂ hc₂ x ⟨hx₁, hx₂⟩
      by_contra hxF
      have hxΔ : x ∈ Δ := closure_minimal hc₁.2 hΔ.isClosed hx₁.1
      obtain ⟨y, hyΔ, hyc₂⟩ := mem_closure_iff_nhds.mp hx₂.1 Δ (hnb x ⟨hxΔ, hxF⟩)
      exact (cell_side hc₂.1 hnorm hΔ hnb).resolve_left hc₂.2 hyc₂ hyΔ
    have hatt_sub : attachments G (π.areaGraph Δ) ⊆
        π.borderSet n₁ ∪ π.borderSet n₂ ∪ π.nodeVertex '' (π.Γ.N ∩ F) := by
      intro v hv
      have hv_inter := hatt_sub_inter hv
      rw [h21] at hv_inter
      rcases hv_inter with hγ | hbs
      · rw [mem_iUnion₂] at hγ
        rcases hγ with ⟨c₁, hc₁, hγ⟩
        rw [mem_iUnion₂] at hγ
        rcases hγ with ⟨c₂, hc₂, hγ⟩
        rw [← π.gammaImage_inter, Portrayal.mem_gammaImage_iff] at hγ
        rcases hγ with ⟨n, ⟨hnd, hndom⟩, rfl⟩
        exact Or.inr ⟨n, ⟨π.domγ_subset hndom, hsep_F c₁ hc₁ c₂ hc₂ hnd⟩, rfl⟩
      · rw [mem_iUnion₂] at hbs
        rcases hbs with ⟨n, ⟨c₁, hc₁, hbd₁, c₂, hc₂, _, hnd⟩, hvn⟩
        have hnF : n ∈ F := hsep_F c₁ hc₁ c₂ hc₂ hnd
        obtain ⟨u₁, v₁, _, htilde₁, _, _, hu₁, hv₁⟩ := π.Γ.border_cell_exists_ends hc₁.1 hbd₁
        have hn_uv : n ∈ ({u₁, v₁} : Set π.S) := htilde₁ ▸ hnd.1
        have hnbd : n ∈ bd π.S := by rcases hn_uv with rfl | rfl <;> [exact hu₁.2; exact hv₁.2]
        have hn_pair : n ∈ ({n₁, n₂} : Set π.S) := hFbd ▸ ⟨hnF, hnbd⟩
        rcases hn_pair with rfl | rfl
        · exact Or.inl (Or.inl hvn)
        · exact Or.inl (Or.inr hvn)
    have hn₁_mem : n₁ ∈ F ∩ bd π.S := hFbd ▸ mem_insert _ _
    have hn₂_mem : n₂ ∈ F ∩ bd π.S := hFbd ▸ mem_insert_of_mem _ (mem_singleton _)
    have hn₁_bd : n₁ ∈ π.Γ.N ∩ bd π.S :=
      ⟨hnorm ⟨hn₁_mem.1, π.Γ.bd_subset hn₁_mem.2⟩, hn₁_mem.2⟩
    have hn₂_bd : n₂ ∈ π.Γ.N ∩ bd π.S :=
      ⟨hnorm ⟨hn₂_mem.1, π.Γ.bd_subset hn₂_mem.2⟩, hn₂_mem.2⟩
    have hn₁_card : (π.borderSet n₁).ncard ≤ p :=
      (π.ncard_borderSet_le_warp hn₁_bd).trans hwarp
    have hn₂_card : (π.borderSet n₂).ncard ≤ p :=
      (π.ncard_borderSet_le_warp hn₂_bd).trans hwarp
    have hNF_fin : (π.Γ.N ∩ F).Finite := π.Γ.finite_N.inter_of_left F
    have hfin_u : (π.borderSet n₁ ∪ π.borderSet n₂ ∪ π.nodeVertex '' (π.Γ.N ∩ F)).Finite :=
      ((π.borderSet_finite hn₁_bd).union (π.borderSet_finite hn₂_bd)).union (hNF_fin.image _)
    have h0 := ncard_le_ncard hatt_sub hfin_u
    have h1 := ncard_union_le (π.borderSet n₁ ∪ π.borderSet n₂) (π.nodeVertex '' (π.Γ.N ∩ F))
    have h2 := ncard_union_le (π.borderSet n₁) (π.borderSet n₂)
    have h3 := ncard_image_le (f := π.nodeVertex) hNF_fin
    omega

/-- **Graph Minors XVII, (11.2)** (pages 191–192):
"Let $(A, B) \in \mathscr{T}$ have order $< ord(\mathscr{T}) - 4p - 3$, let $c_0 \in C(\Gamma)$
with $\alpha(c_0) \subseteq A$, let $I, J$ be a partition of $C(\Gamma)$ so that $\gamma(I)
\subseteq V(A)$ and $\gamma(J) \subseteq V(B)$ and let
$$|\{n \in N(\Gamma) : \gamma(n) \in V(A \cap B)\}| \le |\tilde{c}_0|.$$
Then equality holds, and either
(i) $\{n \in N(\Gamma) : \gamma(n) \in V(A)\} = \tilde{c}_0$ and $\gamma(n) \in V(B)$ for all $n
\in N(\Gamma)$, or
(ii) $|\tilde{c}_0| = 3$, and there is a $\Gamma$-normal $I$-arc $F$ and a disc $\Delta \subseteq
\Sigma$ with $\alpha(\Delta)$ small and with $F \subseteq bd(\Delta) \subseteq F \cup bd(\Sigma)$,
such that $I = \{c \in C(\Gamma) : c \subseteq \Delta\}$ and for all $n \in N(\Gamma)$, $\gamma(n)
\in V(A)$ if and only if $n \in \Delta$, and $\gamma(n) \in V(B)$ if and only if..."

We also record the equivalent condition $n \in (\Sigma \setminus \Delta) \cup F$ for
$\gamma(n) \in V(B)$ in (ii). -/
theorem theorem_11_2_proof
    {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ p : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G)
    (htrue : π.IsTrue 𝒯)
    (hred : π.IsRedundant 𝒯 θ (2 * p + 4))
    (hwarp : π.warp ≤ p)
    (hθ : 6 * p + 8 < θ)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯)
    (hord : separationOrder A B + 4 * p + 3 < θ)
    {c₀ : Set π.S} (hc₀ : c₀ ∈ π.Γ.C) (hc₀A : π.cellGraph c₀ ≤ A)
    {I J : Set (Set π.S)} (hcov : I ∪ J = π.Γ.C) (hdisj : Disjoint I J)
    (hc₀I : c₀ ∈ I)
    (hI_A : π.gammaOfCells I ⊆ A.vertexSet)
    (hJ_B : π.gammaOfCells J ⊆ B.vertexSet)
    (hcard_le : {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet}.ncard ≤ (tilde c₀).ncard) :
    {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet}.ncard = (tilde c₀).ncard ∧
    (({n ∈ π.Γ.N | π.nodeVertex n ∈ A.vertexSet} = tilde c₀ ∧
        ∀ n ∈ π.Γ.N, π.nodeVertex n ∈ B.vertexSet) ∨
     ((tilde c₀).ncard = 3 ∧
      ∃ F Δ : Set π.S, ∃ n₁ n₂ : π.S,
        IsLineWithEnds F n₁ n₂ ∧ π.Γ.IsNormal F ∧ F ∩ bd π.S = {n₁, n₂} ∧
        IsClosedDisc Δ ∧ IsSmallWrt 𝒯 (π.areaGraph Δ) ∧
        F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧
        I = {c ∈ π.Γ.C | c ⊆ Δ} ∧
        (∀ n ∈ π.Γ.N,
          (π.nodeVertex n ∈ A.vertexSet ↔ n ∈ Δ) ∧
          (π.nodeVertex n ∈ B.vertexSet ↔ n ∈ closure (Set.univ \ Δ)) ∧
          (π.nodeVertex n ∈ B.vertexSet ↔ n ∈ (Set.univ \ Δ) ∪ F)))) := by
  have : CompactSpace π.S := π.isSurface.1
  have : T2Space π.S := π.isSurface.2.1
  have : ConnectedSpace π.S := π.connected
  have hred3 : π.IsRedundant 𝒯 θ (2 * p + 3) := hred.mono (by omega)
  have hθ3 : 4 * p + 5 < θ := by omega
  obtain ⟨_, h82_card, h82_node⟩ :=
    theorem_8_2_proof
      h𝒯 π htrue hred3 hwarp hθ3
  have hdom : π.domγ = π.Γ.N :=
    theorem_8_4_proof
      h𝒯 π htrue hred3 hwarp hθ3
  have hsep : G.IsSeparation A B := h𝒯.isSeparation hAB
  let X : Set π.S := {n ∈ π.Γ.N | π.nodeVertex n ∈ A.vertexSet}
  let Y : Set π.S := {n ∈ π.Γ.N | π.nodeVertex n ∈ B.vertexSet}
  have hXY_eq : X ∩ Y = {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet} := by
    ext n
    simp only [X, Y, mem_inter_iff, mem_ofPred_eq, inter_vertexSet]
    tauto
  have hX_fin : X.Finite := π.Γ.finite_N.subset fun _ hn => hn.1
  have hY_fin : Y.Finite := π.Γ.finite_N.subset fun _ hn => hn.1
  have hXY_fin : (X ∩ Y).Finite := hX_fin.inter_of_left Y
  have hc₀_sub_X : tilde c₀ ⊆ X := by
    intro n hn
    refine ⟨π.Γ.tilde_subset_N hc₀ hn, hc₀A.vertexSet_subset ?_⟩
    exact π.p2 c₀ hc₀ n ⟨hn, hdom ▸ π.Γ.tilde_subset_N hc₀ hn⟩
  have hI_sub : I ⊆ π.Γ.C := hcov ▸ subset_union_left
  have hJ_sub : J ⊆ π.Γ.C := hcov ▸ subset_union_right
  have htI_sub_X : π.Γ.tildeOfCells I ⊆ X := by
    intro n hn
    refine ⟨π.Γ.tildeOfCells_subset_N hI_sub hn, hI_A ?_⟩
    rw [π.gammaOfCells_eq_image_tildeOfCells hdom hI_sub]
    exact mem_image_of_mem _ hn
  have htJ_sub_Y : π.Γ.tildeOfCells J ⊆ Y := by
    intro n hn
    refine ⟨π.Γ.tildeOfCells_subset_N hJ_sub hn, hJ_B ?_⟩
    rw [π.gammaOfCells_eq_image_tildeOfCells hdom hJ_sub]
    exact mem_image_of_mem _ hn
  have htIJ_union : π.Γ.tildeOfCells I ∪ π.Γ.tildeOfCells J = π.Γ.N := by
    rw [← π.Γ.tildeOfCells_union, hcov, π.Γ.tildeOfCells_eq_N h82_node]
  have hXY_union : X ∪ Y = π.Γ.N := by
    refine Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1)) ?_
    rw [← htIJ_union]
    exact union_subset_union htI_sub_X htJ_sub_Y
  have hc₀_le3 : (tilde c₀).ncard ≤ 3 := π.Γ.ncard_tilde_cell_le hc₀
  have hXY_le : (X ∩ Y).ncard ≤ (tilde c₀).ncard := by rwa [hXY_eq]
  have htIJ_sub_XY : π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J ⊆ X ∩ Y :=
    inter_subset_inter htI_sub_X htJ_sub_Y
  have htIJ_le : (π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J).ncard ≤ (X ∩ Y).ncard :=
    ncard_le_ncard htIJ_sub_XY hXY_fin
  -- By (4.3), `X ≠ π.Γ.N`, hence `π.Γ.tildeOfCells I ≠ π.Γ.N`.
  have hA_small : IsSmallWrt 𝒯 A := ⟨B, hAB⟩
  have hatt_A : (attachments G A).ncard ≤ separationOrder A B :=
    ncard_le_ncard (attachments_subset_inter_of_isSeparation hsep)
      (G.vertexSet_finite.subset (inter_subset_left.trans hsep.left_le.vertexSet_subset))
  have hX_ne_N : X ≠ π.Γ.N := by
    intro hXN
    apply theorem_4_3_proof h𝒯 π htrue.1 hwarp
    refine ⟨A, hA_small, by omega, fun n hnγ => ?_⟩
    have hnX : n ∈ X := hXN.symm ▸ π.domγ_subset hnγ
    exact hnX.2
  have htI_ne_N : π.Γ.tildeOfCells I ≠ π.Γ.N := by
    intro hIN
    exact hX_ne_N (Subset.antisymm (fun _ h => h.1) (hIN ▸ htI_sub_X))
  by_cases htJ_ne_N : π.Γ.tildeOfCells J = π.Γ.N
  · -- Case `π.Γ.tildeOfCells J = π.Γ.N`: then `Y = π.Γ.N` and `X = tilde c₀`, giving (i).
    have hYN : Y = π.Γ.N := Subset.antisymm (fun _ h => h.1) (htJ_ne_N ▸ htJ_sub_Y)
    have hXY_eq_X : X ∩ Y = X := by
      rw [hYN, inter_eq_self_of_subset_left (fun _ (h : _ ∈ X) => h.1)]
    have hX_eq_c₀ : X = tilde c₀ := by
      apply (eq_of_subset_of_ncard_le hc₀_sub_X ?_ hX_fin).symm
      rw [← hXY_eq_X]
      exact hXY_le
    refine ⟨?_, Or.inl ⟨hX_eq_c₀, fun n hn => ?_⟩⟩
    · rw [← hXY_eq, hXY_eq_X, hX_eq_c₀]
    · have hnY : n ∈ Y := hYN.symm ▸ hn
      exact hnY.2
  · -- Case `π.Γ.tildeOfCells J ≠ π.Γ.N`: apply (11.1).
    obtain ⟨htIJ_eq3, Δ, hΔ, hΔ_cells, hΔ_small, hΔ_cases⟩ :=
      theorem_11_1_proof h𝒯 π htrue hred hwarp hθ
        hcov hdisj htI_ne_N htJ_ne_N (by omega)
    have hXY_eq3 : (X ∩ Y).ncard = 3 := by omega
    have hc₀_eq3 : (tilde c₀).ncard = 3 := by omega
    have hcard_eq : {n ∈ π.Γ.N | π.nodeVertex n ∈ (A ∩ B).vertexSet}.ncard = (tilde c₀).ncard := by
      rw [← hXY_eq, hXY_eq3, hc₀_eq3]
    have htIJ_eq_XY : π.Γ.tildeOfCells I ∩ π.Γ.tildeOfCells J = X ∩ Y :=
      eq_of_subset_of_ncard_le htIJ_sub_XY (by omega) hXY_fin
    have hX_eq_tI : X = π.Γ.tildeOfCells I := by
      refine Subset.antisymm (fun n hnX => ?_) htI_sub_X
      rcases htIJ_union ▸ hnX.1 with hnI | hnJ
      · exact hnI
      · have hnXY : n ∈ X ∩ Y := ⟨hnX, htJ_sub_Y hnJ⟩
        rw [← htIJ_eq_XY] at hnXY
        exact hnXY.1
    have hY_eq_tJ : Y = π.Γ.tildeOfCells J := by
      refine Subset.antisymm (fun n hnY => ?_) htJ_sub_Y
      rcases htIJ_union ▸ hnY.1 with hnI | hnJ
      · have hnXY : n ∈ X ∩ Y := ⟨htI_sub_X hnI, hnY⟩
        rw [← htIJ_eq_XY] at hnXY
        exact hnXY.2
      · exact hnJ
    -- Show `{c ∈ π.Γ.C | c ⊆ Δ} = I` using (4.3) applied to `A ∪ π.areaGraph Δ`.
    have hbd_card :
        (IsOArc (discBd Δ) ∧ π.Γ.IsNormal (discBd Δ) ∧ (π.Γ.N ∩ discBd Δ).ncard = 3) ∨
        (∃ F : Set π.S, ∃ n₁ n₂ : π.S,
          IsLineWithEnds F n₁ n₂ ∧ π.Γ.IsNormal F ∧ F ∩ bd π.S = {n₁, n₂} ∧
          F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧ (π.Γ.N ∩ F).ncard = 3) := by
      rcases hΔ_cases with ⟨hO, hnorm, hNF⟩ | ⟨F, n₁, n₂, hF, hnorm, hFbd, hF_bd, hbd_sub, hNF⟩
      · exact Or.inl ⟨hO, hnorm, by rw [hNF, htIJ_eq3]⟩
      · exact Or.inr ⟨F, n₁, n₂, hF, hnorm, hFbd, hF_bd, hbd_sub, by rw [hNF, htIJ_eq3]⟩
    have hatt_Δ : (attachments G (π.areaGraph Δ)).ncard ≤ 2 * p + 3 :=
      ncard_attachments_areaGraph_le π hwarp hΔ hbd_card
    have hatt_union : (attachments G (A ∪ π.areaGraph Δ)).ncard + 2 * p < θ := by
      have hsub : attachments G (A ∪ π.areaGraph Δ) ⊆
          attachments G A ∪ attachments G (π.areaGraph Δ) :=
        fun _ hv => attachments_union_subset hv
      have hle : (attachments G (A ∪ π.areaGraph Δ)).ncard ≤
          (attachments G A).ncard + (attachments G (π.areaGraph Δ)).ncard :=
        (ncard_le_ncard hsub (attachments_finite.union attachments_finite)).trans
          (ncard_union_le _ _)
      omega
    have hAΔ_small : IsSmallWrt 𝒯 (A ∪ π.areaGraph Δ) :=
      hA_small.union h𝒯 hΔ_small (by omega)
    have hex_n₀ : ∃ n₀ ∈ π.domγ, π.nodeVertex n₀ ∉ (A ∪ π.areaGraph Δ).vertexSet := by
      by_contra hnot
      push Not at hnot
      exact theorem_4_3_proof h𝒯 π htrue.1 hwarp
        ⟨A ∪ π.areaGraph Δ, hAΔ_small, by omega, hnot⟩
    obtain ⟨n₀, hn₀γ, hn₀_not⟩ := hex_n₀
    have hn₀N : n₀ ∈ π.Γ.N := π.domγ_subset hn₀γ
    have hn₀_notX : n₀ ∉ X := fun h => hn₀_not (Or.inl h.2)
    obtain ⟨c₁, hc₁, hn₀_c₁⟩ := h82_node n₀ hn₀N
    have hc₁_notI : c₁ ∉ I := by
      intro hc₁I
      exact hn₀_notX (htI_sub_X (mem_biUnion hc₁I hn₀_c₁))
    have hc₁J : c₁ ∈ J := (hcov ▸ hc₁).resolve_left hc₁_notI
    have hc₁_notΔ : ¬ c₁ ⊆ Δ := by
      intro hc₁Δ
      have hv_c₁ : π.nodeVertex n₀ ∈ (π.cellGraph c₁).vertexSet :=
        π.p2 c₁ hc₁ n₀ ⟨hn₀_c₁, hn₀γ⟩
      have hv_Δ : π.nodeVertex n₀ ∈ (π.areaGraph Δ).vertexSet :=
        mem_biUnion ⟨⟨hc₁, hc₁Δ⟩, hc₁⟩ hv_c₁
      exact hn₀_not (Or.inr hv_Δ)
    have hcells_eq_I : {c ∈ π.Γ.C | c ⊆ Δ} = I := by
      rcases hΔ_cells with hEq | hEq
      · exact hEq
      · exfalso
        have : c₁ ∈ {c ∈ π.Γ.C | c ⊆ Δ} := hEq.symm ▸ hc₁J
        exact hc₁_notΔ this.2
    -- Note that `c₀ ∈ I` since if `c₀ ∈ J`, then `tilde c₀ ⊆ X ∩ Y` so `tilde c₀ ⊆ tildeOfCells I`,
    -- which is fine, wait: if `c₀ ∈ J`, then `tilde c₀ ⊆ htJ_sub_Y` AND `tilde c₀ ⊆ X`,
    -- so `tilde c₀ ⊆ X ∩ Y = tildeOfCells I ∩ tildeOfCells J`.
    -- Wait: what if `discBd Δ` is a `Γ`-normal `O`-arc?
    rcases hΔ_cases with ⟨hO, hnorm, hNF⟩ | ⟨F, n₁, n₂, hF, hnorm, hFbd, hF_bd, hbd_sub, hNF⟩
    · -- Rule out the `Γ`-normal `O`-arc case using (8.5) / (7.2).
      exfalso
      have hc₀_Δ : c₀ ⊆ Δ := (hcells_eq_I.symm ▸ hc₀I).2
      have hFN_eq3 : (discBd Δ ∩ π.Γ.N).ncard = 3 := by
        rw [Set.inter_comm, hNF, htIJ_eq3]
      have hnode_bd : ∀ n ∈ discBd Δ ∩ π.domγ, ∃ d ∈ π.Γ.C, n ∈ tilde d :=
        fun n hn => h82_node n (π.domγ_subset hn.2)
      obtain ⟨π', _, hπ'_central, hπ'_res, h72⟩ :=
        theorem_7_2_proof h𝒯 (by omega) π htrue.1 hΔ hnorm (by omega) hnode_bd hΔ_small
      rcases h72 ⟨c₀, hc₀, hc₀_Δ, by omega⟩ with htruer | ⟨hΔ_N, _⟩
      · exact htrue.2.2 π' hπ'_central htruer hπ'_res
      · have htI_sub_tJ : π.Γ.tildeOfCells I ⊆ π.Γ.tildeOfCells J := by
          intro n hnI
          rw [← hcells_eq_I] at hnI
          rcases mem_iUnion₂.mp hnI with ⟨c, ⟨hcC, hcΔ⟩, hnc⟩
          have hnΔ : n ∈ Δ := closure_minimal hcΔ hΔ.isClosed hnc.1
          have hnN : n ∈ π.Γ.N := π.Γ.tilde_subset_N hcC hnc
          have hn_bd : n ∈ π.Γ.N ∩ discBd Δ := ⟨hnN, hΔ_N ⟨hnΔ, hnN⟩⟩
          rw [hNF] at hn_bd
          exact hn_bd.2
        have hJ_eq_N : π.Γ.tildeOfCells J = π.Γ.N := by
          rw [← htIJ_union, union_eq_self_of_subset_left htI_sub_tJ]
        exact htJ_ne_N hJ_eq_N
    · -- `F` is a `Γ`-normal `I`-arc with ends `n₁, n₂`.
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnb⟩ :=
        arc_disc_data π.isSurface hF hFbd hΔ hF_bd hbd_sub
      refine ⟨hcard_eq, Or.inr ⟨hc₀_eq3, F, Δ, n₁, n₂, hF, hnorm, hFbd, hΔ, hΔ_small,
        hF_bd, hbd_sub, hcells_eq_I.symm, fun n hnN => ?_⟩⟩
      have hnA_iff_tI' : π.nodeVertex n ∈ A.vertexSet ↔ n ∈ π.Γ.tildeOfCells I := by
        calc π.nodeVertex n ∈ A.vertexSet
          _ ↔ n ∈ X := ⟨fun h => ⟨hnN, h⟩, fun h => h.2⟩
          _ ↔ n ∈ π.Γ.tildeOfCells I := by rw [hX_eq_tI]
      have hnB_iff_tJ : π.nodeVertex n ∈ B.vertexSet ↔ n ∈ π.Γ.tildeOfCells J := by
        calc π.nodeVertex n ∈ B.vertexSet
          _ ↔ n ∈ Y := ⟨fun h => ⟨hnN, h⟩, fun h => h.2⟩
          _ ↔ n ∈ π.Γ.tildeOfCells J := by rw [hY_eq_tJ]
      have htI_iff_Δ : n ∈ π.Γ.tildeOfCells I ↔ n ∈ Δ := by
        constructor
        · intro hnI
          rw [← hcells_eq_I] at hnI
          rcases mem_iUnion₂.mp hnI with ⟨c, ⟨_, hcΔ⟩, hnc⟩
          exact closure_minimal hcΔ hΔ.isClosed hnc.1
        · intro hnΔ
          by_cases hnF : n ∈ F
          · have hn_inter : n ∈ π.Γ.N ∩ F := ⟨hnN, hnF⟩
            rw [hNF] at hn_inter
            exact hn_inter.1
          · obtain ⟨c, hcC, hnc⟩ := h82_node n hnN
            obtain ⟨y, hyΔ, hyc⟩ := mem_closure_iff_nhds.mp hnc.1 Δ (hnb n ⟨hnΔ, hnF⟩)
            have hcΔ : c ⊆ Δ := (cell_side hcC hnorm hΔ hnb).resolve_right fun h => h hyc hyΔ
            have hcI : c ∈ I := hcells_eq_I ▸ ⟨hcC, hcΔ⟩
            exact mem_biUnion hcI hnc
      have htJ_imp_cl : n ∈ π.Γ.tildeOfCells J → n ∈ closure (Set.univ \ Δ) := by
        intro hnJ
        rcases mem_iUnion₂.mp hnJ with ⟨c, hcJ, hnc⟩
        have hcC : c ∈ π.Γ.C := hJ_sub hcJ
        have hc_notΔ : ¬ c ⊆ Δ := by
          intro hcΔ
          have hcI : c ∈ I := hcells_eq_I ▸ ⟨hcC, hcΔ⟩
          exact Set.disjoint_left.mp hdisj hcI hcJ
        have hc_compl : c ⊆ Set.univ \ Δ := by
          have := (cell_side hcC hnorm hΔ hnb).resolve_left hc_notΔ
          exact fun x hx => ⟨ trivial, this hx ⟩
        exact closure_mono hc_compl hnc.1
      have hcl_imp_union : n ∈ closure (Set.univ \ Δ) → n ∈ (Set.univ \ Δ) ∪ F := by
        intro hn_cl
        by_cases hnF : n ∈ F
        · exact Or.inr hnF
        · left
          refine ⟨trivial, fun hnΔ => ?_⟩
          obtain ⟨y, hyΔ, hy_compl⟩ := mem_closure_iff_nhds.mp hn_cl Δ (hnb n ⟨hnΔ, hnF⟩)
          exact hy_compl.2 hyΔ
      have hunion_imp_tJ : n ∈ (Set.univ \ Δ) ∪ F → n ∈ π.Γ.tildeOfCells J := by
        rintro (⟨_, hn_notΔ⟩ | hnF)
        · have hn_notI : n ∉ π.Γ.tildeOfCells I := mt htI_iff_Δ.mp hn_notΔ
          exact (htIJ_union ▸ hnN).resolve_left hn_notI
        · have hn_inter : n ∈ π.Γ.N ∩ F := ⟨hnN, hnF⟩
          rw [hNF] at hn_inter
          exact hn_inter.2
      refine ⟨hnA_iff_tI'.trans htI_iff_Δ,
        hnB_iff_tJ.trans ⟨htJ_imp_cl, fun h => hunion_imp_tJ (hcl_imp_union h)⟩,
        hnB_iff_tJ.trans ⟨fun h => hcl_imp_union (htJ_imp_cl h), hunion_imp_tJ⟩⟩

/-! ## 3. Three-Node Normal $I$-Arc Disc Separation: (11.3) (Pages 192–193) -/

/-- The region-separation property `NormalIArcDiscRegionStatement` of `MarkCross.lean` holds without
assuming $F \cap N(\Gamma) = \{n_1, n_2\}$ (which is unused in `MarkCross.normalIArcDiscRegion`). -/
theorem normalIArcDiscRegion_no_FN
    (S : Type) [TopologicalSpace S] (hS : IsSurface S)
    (Γ : Painting S) (Θ : Set S) (n₁ n₂ : S) (F Δ : Set S)
    (e : Set S → Set S) (P_mark : S → Prop)
    (hΘ : Θ ∈ cuffs S) (hn₁ : n₁ ∈ Γ.N ∩ Θ) (hn₂ : n₂ ∈ Γ.N ∩ Θ) (hne : n₁ ≠ n₂)
    (hnorm : Γ.IsNormal F) (hF : IsLineWithEnds F n₁ n₂) (hb : F ∩ bd S = {n₁, n₂})
    (hΔ : IsClosedDisc Δ) (h1 : F ⊆ discBd Δ) (h2 : discBd Δ ⊆ F ∪ Θ)
    (he : ∀ d ∈ Γ.C, d ⊆ Δ → ¬ (d ∩ bd S).Nonempty →
      e d ⊆ tilde d ∧ (e d = ∅ ∨ 2 ≤ (e d).ncard) ∧
      ∀ x ∈ e d, ∀ y ∈ e d, P_mark x → P_mark y)
    (hP₁ : P_mark n₁) (hP₂ : ¬ P_mark n₂) :
    ∃ (m₁ m₂ : S) (c I₁ I₂ N₁ N₂ : Set S),
      m₁ ∈ Γ.N ∩ (Θ ∩ discBd Δ) ∧ m₂ ∈ Γ.N ∩ (Θ ∩ discBd Δ) ∧ m₁ ≠ m₂ ∧
      P_mark m₁ ∧ ¬ P_mark m₂ ∧
      c ∈ Γ.C ∧ c ⊆ Δ ∧ (c ∩ Θ).Nonempty ∧ tilde c = {m₁, m₂} ∧
      I₁ ⊆ Θ ∩ discBd Δ ∧ I₂ ⊆ Θ ∩ discBd Δ ∧ Disjoint I₁ I₂ ∧
      n₁ ∈ I₁ ∧ m₁ ∈ I₁ ∧ m₂ ∈ I₂ ∧ n₂ ∈ I₂ ∧
      N₁ ⊆ (Γ.N ∩ Δ) \ bd S ∧ N₂ ⊆ (Γ.N ∩ Δ) \ bd S ∧ Disjoint N₁ N₂ ∧
      (∀ n ∈ I₁ ∩ Γ.N, ∀ n' ∈ I₂ ∩ Γ.N,
        (n ≠ n₁ → n ≠ m₁ → GM19.InOrderOn Θ n₁ n m₁ n') ∧
        (m₁ ≠ n₁ → n' ≠ n₂ → GM19.InOrderOn Θ n₁ m₁ n' n₂) ∧
        (n' ≠ m₂ → n' ≠ n₂ → GM19.InOrderOn Θ n m₂ n' n₂) ∧
        (n ≠ n₁ → m₂ ≠ n₂ → GM19.InOrderOn Θ n₁ n m₂ n₂)) ∧
      (∀ d ∈ Γ.C, d ⊆ Δ → (d ∩ bd S).Nonempty → d ≠ c →
        tilde d ⊆ I₁ ∨ tilde d ⊆ I₂) ∧
      (∀ d ∈ Γ.C, d ⊆ Δ → ¬ (d ∩ bd S).Nonempty →
        e d ⊆ N₁ ∪ I₁ ∨ e d ⊆ N₂ ∪ I₂) ∧
      (∃ c₁ ∈ Γ.C, c₁ ⊆ Δ ∧ (c₁ ∩ bd S).Nonempty ∧ n₁ ∈ tilde c₁) ∧
      (∃ c₂ ∈ Γ.C, c₂ ⊆ Δ ∧ (c₂ ∩ bd S).Nonempty ∧ n₂ ∈ tilde c₂) := by
  have ht2 : T2Space S := hS.2.1
  have hΘb : Θ ⊆ bd S := by
    obtain ⟨x, -, rfl⟩ := hΘ
    exact connectedComponentIn_subset _ _
  obtain ⟨I, I', Θ', hΘ', hI, hI', hu', hi', hu, hi, hmeet, hnb⟩ :=
    arc_disc_data hS hF hb hΔ h1 (h2.trans (union_subset_union_right _ hΘb))
  have hΘeq : Θ' = Θ := cuffs_disjoint_eq hΘ' hΘ (hu' ▸ .inl hI.left_mem) hn₁.2
  subst hΘeq
  have hcl := hΔ.isClosed
  have hIΘ : I ⊆ Θ' := fun z hz => hu' ▸ .inl hz
  have hbdΔ : discBd Δ ⊆ Δ := by
    rintro _ ⟨z, -, rfl⟩
    exact z.property
  have hIbd : I ⊆ discBd Δ := fun z hz => hu ▸ .inr hz
  have hIΔ : I ⊆ Δ := hIbd.trans hbdΔ
  have hside : ∀ c ∈ Γ.C, c ⊆ Δ ∨ c ⊆ Δᶜ := fun c hc => cell_side hc hnorm hΔ hnb
  obtain ⟨c₁, hc₁, h3, h4, h5, -⟩ := exists_border_cell hI (hIΘ.trans hΘb) hIΔ hn₁.1 hside
  obtain ⟨c₂, hc₂, h6, h7, h8, -⟩ := exists_border_cell hI.symm (hIΘ.trans hΘb) hIΔ hn₂.1 hside
  let G : Set (Set S) := {d ∈ Γ.C | d ⊆ Δ ∧ ¬ (d ∩ bd S).Nonempty}
  let Q : Set S := Γ.N ∩ Δ
  have hGQ : ∀ d ∈ G, e d ⊆ Q := fun d hd x hx => by
    have h9 := (he d hd.1 hd.2.1 hd.2.2).1 hx
    exact ⟨Γ.tilde_subset_N hd.1 h9, closure_minimal hd.2.1 hcl h9.1⟩
  have hGpc : ∀ d ∈ G, IsPathConnected (d ∪ e d) := fun d hd => by
    have h9 := (he d hd.1 hd.2.1 hd.2.2).1
    refine isPathConnected_of_isClosedDisc_finite_diff (Γ.isClosedDisc_closure_cell hd.1)
      (union_subset subset_closure (h9.trans sdiff_subset)) (Γ.finite_N.subset fun x hx => ?_)
    refine Γ.tilde_subset_N hd.1 ⟨hx.1, fun h => hx.2 (.inl h)⟩
  have hQdis : Disjoint Q (⋃₀ G) := disjoint_left.mpr fun x hx ⟨d, hd, hxd⟩ =>
    (arcComponentsIn_subset hd.1 hxd).2 hx.1
  have hGdis : G.PairwiseDisjoint id := fun d hd d' hd' hne =>
    arcComponentsIn_disjoint hd.1 hd'.1 hne
  obtain ⟨α, ha, hr, rfl, rfl⟩ := hI.exists_arc
  have hαI : ∀ t, α t ∈ I := fun t => hr ▸ mem_range_self t
  have hTfin : (α ⁻¹' Γ.N).Finite := Γ.finite_N.preimage ha.2.injOn
  let T : Finset unitInterval := hTfin.toFinset
  have hT : ∀ {t}, t ∈ T ↔ α t ∈ Γ.N := fun {t} => hTfin.mem_toFinset
  have hPrel : ∀ u v, Linked G e u v → (P_mark u ↔ P_mark v) := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨d, hd, hu, hv⟩ := h
      have h9 := (he d hd.1 hd.2.1 hd.2.2).2.2
      exact ⟨fun h => h9 u hu v hv h, fun h => h9 v hv u hu h⟩
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hcross : ∀ a ∈ T, ∀ b ∈ T, ∀ a' ∈ T, ∀ b' ∈ T,
      a < b → b < a' → a' < b' → Linked G e (α a) (α a') → Linked G e (α b) (α b') →
      Linked G e (α a) (α b) := by
    intro a ha' b hb' a' ha'' b' hb'' hab hba hab' hla hlb
    have hJ := isLine_piece ha (hab.trans hba)
    have hO : IsOArc (discBd Δ) := hΔ.isOArc_discBd
    have hJs : α '' Icc a a' ⊆ discBd Δ := by
      rintro _ ⟨t, -, rfl⟩
      exact hIbd (hαI t)
    obtain ⟨J₂, hJ₂, hJu, hJi⟩ := oarc_split hO hJ hJs
    have hb1 : α b' ∈ α '' Icc a a' ∪ J₂ := hJu ▸ hIbd (hαI b')
    have hb2 : α b' ∈ J₂ :=
      hb1.resolve_left fun ⟨t, ht, h9⟩ => absurd (ha.2 h9 ▸ ht.2) (not_le.mpr hab')
    have hcr := pairsCross_of_lines hJ hJ₂ hJu hJi ⟨b, ⟨hab.le, hba.le⟩, rfl⟩ hb2
      (fun h9 => hab.ne (ha.2 h9).symm) (fun h9 => hba.ne (ha.2 h9))
      (fun h9 => (hab.trans (hba.trans hab')).ne (ha.2 h9).symm) (fun h9 => hab'.ne (ha.2 h9).symm)
    have hQa : α a ∈ Q := ⟨hT.mp ha', hIΔ (hαI a)⟩
    have hQb : α b ∈ Q := ⟨hT.mp hb', hIΔ (hαI b)⟩
    have hsubP : ∀ x ∈ Q, linkedPart Q G e x ⊆ Δ := fun x _ => by
      rintro z (hz | ⟨d, hd, hz⟩)
      · exact hz.1.2
      · exact hd.1.2.1 hz
    obtain ⟨z, hz, hz'⟩ := disc_crossing.of_isPathConnected Δ _ _ (α a) (α a') (α b) (α b')
      hΔ (hsubP _ hQa) (hsubP _ hQb)
      (linkedPart_isPathConnected hGQ hGpc hQa) (linkedPart_isPathConnected hGQ hGpc hQb)
      (.inl ⟨hQa, .refl _⟩) (.inl ⟨⟨hT.mp ha'', hIΔ (hαI a')⟩, hla⟩)
      (.inl ⟨hQb, .refl _⟩) (.inl ⟨⟨hT.mp hb'', hIΔ (hαI b')⟩, hlb⟩) hcr
    exact linked_of_part hQdis hGdis hz hz'
  obtain ⟨p, hp, q, hq, hpq, hPp, hPq, hgap, hnol⟩ := exists_gap T
    (fun s t => Linked G e (α s) (α t)) (fun s => P_mark (α s))
    (fun a _ => .refl _) (fun a b h => .symm _ _ h) (fun a b c h h' => .trans _ _ _ h h')
    (fun a _ b _ h => (hPrel _ _ h).mp) hcross (hT.mpr hn₁.1) (hT.mpr hn₂.1)
    (fun _ _ => unitInterval.nonneg') (fun _ _ => unitInterval.le_one') hP₁ hP₂
  have hLZ := isLine_piece ha hpq
  obtain ⟨hZne, hZpc⟩ := isPathConnected_diff_ends_of_isLineWithEnds hLZ
  set Z := α '' Icc p q \ {α p, α q}
  have hZt : ∀ z ∈ Z, ∃ t, p < t ∧ t < q ∧ α t = z := by
    rintro _ ⟨⟨t, ht, rfl⟩, h9⟩
    refine ⟨t, lt_of_le_of_ne ht.1 fun h => h9 (.inl (h ▸ rfl)),
      lt_of_le_of_ne ht.2 fun h => h9 (.inr (h ▸ rfl)), rfl⟩
  have hnoN : ∀ t, p < t → t < q → α t ∉ Γ.N := fun t h9 h10 h => by
    rcases hgap t (hT.mpr h) with h11 | h11
    · exact absurd h11 (not_le.mpr h9)
    · exact absurd h11 (not_le.mpr h10)
  have hZsub : Z ⊆ Γ.U \ Γ.N := fun z hz => by
    obtain ⟨t, h9, h10, rfl⟩ := hZt z hz
    exact ⟨Γ.bd_subset (hΘb (hIΘ (hαI t))), hnoN t h9 h10⟩
  obtain ⟨z₀, hz₀⟩ := hZne
  obtain ⟨c, hc, hz₀c⟩ := exists_mem_arcComponentsIn (hZsub hz₀)
  have hZc : Z ⊆ c := subset_arcComponent_of_isPathConnected hc hZsub hZpc ⟨z₀, hz₀, hz₀c⟩
  have hz₀I : z₀ ∈ I := by
    obtain ⟨t, -, -, rfl⟩ := hZt z₀ hz₀
    exact hαI t
  have hcΔ : c ⊆ Δ := (hside c hc).resolve_right fun h => h hz₀c (hIΔ hz₀I)
  have hcb : (c ∩ bd S).Nonempty := ⟨z₀, hz₀c, hΘb (hIΘ hz₀I)⟩
  have htc : tilde c = {α p, α q} := by
    obtain ⟨u, v, _, htilde, -, _, -, -⟩ := Γ.border_cell_exists_ends hc hcb
    have hend : ∀ x ∈ α '' Icc p q, x ∈ Γ.N → x ∈ tilde c := fun x hx hxN =>
      ⟨closure_mono hZc (hLZ.subset_closure_diff hx),
        fun h => (arcComponentsIn_subset hc h).2 hxN⟩
    have h9 := hend _ hLZ.left_mem (hT.mp hp)
    have h10 := hend _ hLZ.right_mem (hT.mp hq)
    have hpq' : α p ≠ α q := hLZ.ne'
    rw [htilde] at h9 h10 ⊢
    rcases h9 with h9 | h9 <;> rcases h10 with h10 | h10
    · exact absurd (h9.trans h10.symm) hpq'
    · rw [h9, h10]
    · rw [h9, h10, pair_comm]
    · exact absurd (h9.trans h10.symm) hpq'
  have hIcl : ∀ s r : unitInterval, IsClosed (α '' Icc s r) :=
    fun s r => (isCompact_Icc.image ha.1).isClosed
  let I₁ : Set S := α '' Icc 0 p
  let I₂ : Set S := α '' Icc q 1
  have hI₁I : I₁ ⊆ I := by rintro _ ⟨t, -, rfl⟩; exact hαI t
  have hI₂I : I₂ ⊆ I := by rintro _ ⟨t, -, rfl⟩; exact hαI t
  have hI₁₂ : Disjoint I₁ I₂ := disjoint_left.mpr fun x ⟨t, ht, h9⟩ ⟨t', ht', h10⟩ => by
    have h11 := ha.2 (h9.trans h10.symm)
    exact absurd (ht.2.trans_lt (hpq.trans_le ht'.1)) (by rw [h11]; exact lt_irrefl _)
  have hnode : ∀ x ∈ Q, x ∉ bd S ∨ x ∈ I₁ ∨ x ∈ I₂ := fun x hx => by
    by_cases hxb : x ∈ bd S
    · right
      have h9 : x ∈ I := hmeet ▸ ⟨hx.2, hxb⟩
      rw [← hr] at h9
      obtain ⟨t, rfl⟩ := h9
      rcases hgap t (hT.mpr hx.1) with h10 | h10
      · exact .inl ⟨t, ⟨unitInterval.nonneg', h10⟩, rfl⟩
      · exact .inr ⟨t, ⟨h10, unitInterval.le_one'⟩, rfl⟩
    · exact .inl hxb
  have hnl : ∀ x ∈ I₁, ∀ y ∈ I₂, x ∈ Γ.N → y ∈ Γ.N → ¬ Linked G e x y := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hx hy
    exact hnol s (hT.mpr hx) t (hT.mpr hy) hs.2 ht.1
  let N₁ : Set S := {y ∈ (Γ.N ∩ Δ) \ bd S | ∃ w ∈ I₁ ∩ Γ.N, Linked G e w y}
  let N₂ : Set S := ((Γ.N ∩ Δ) \ bd S) \ N₁
  refine ⟨α p, α q, c, I₁, I₂, N₁, N₂,
    ⟨hT.mp hp, hIΘ (hαI p), hIbd (hαI p)⟩, ⟨hT.mp hq, hIΘ (hαI q), hIbd (hαI q)⟩,
    hLZ.ne', hPp, hPq, hc, hcΔ, ⟨z₀, hz₀c, hIΘ hz₀I⟩, htc,
    fun x hx => ⟨hIΘ (hI₁I hx), hIbd (hI₁I hx)⟩,
    fun x hx => ⟨hIΘ (hI₂I hx), hIbd (hI₂I hx)⟩, hI₁₂,
    ⟨0, ⟨le_rfl, unitInterval.nonneg'⟩, rfl⟩, ⟨p, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩,
    ⟨q, ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩, ⟨1, ⟨unitInterval.le_one', le_rfl⟩, rfl⟩,
    fun x hx => hx.1, sdiff_subset, disjoint_sdiff_right,
    ?_, ?_, ?_, ⟨c₁, hc₁, h3, h4, h5⟩, ⟨c₂, hc₂, h6, h7, h8⟩⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, -⟩ _ ⟨⟨t, ht, rfl⟩, -⟩
    have hO : IsOArc Θ' := (cuff_statement.{0} S hS).2.2 _ hΘ
    have hf : ∀ t, α t ∈ Θ' := fun t => hIΘ (hαI t)
    exact ⟨fun _ _ => inOrder_of_arc hO ha hf hs.1 hs.2 (hpq.le.trans ht.1),
      fun _ _ => inOrder_of_arc hO ha hf unitInterval.nonneg' (hpq.le.trans ht.1)
          unitInterval.le_one',
      fun _ _ => inOrder_of_arc hO ha hf (hs.2.trans hpq.le) ht.1 unitInterval.le_one',
      fun _ _ => inOrder_of_arc hO ha hf hs.1 (hs.2.trans hpq.le) unitInterval.le_one'⟩
  · intro d hd hdΔ hdb hdc
    obtain ⟨u, v, -, htilde, hL, hdiff, -, -⟩ := Γ.border_cell_exists_ends hd hdb
    have hW : (closure d ∩ bd S) \ {u, v} ⊆ I₁ ∪ I₂ := by
      intro w hw
      have hwd : w ∈ d ∩ bd S := hdiff ▸ hw
      have hwI : w ∈ I := hmeet ▸ ⟨hdΔ hwd.1, hwd.2⟩
      rw [← hr] at hwI
      obtain ⟨t, rfl⟩ := hwI
      by_cases h9 : t ≤ p
      · exact .inl ⟨t, ⟨unitInterval.nonneg', h9⟩, rfl⟩
      by_cases h10 : q ≤ t
      · exact .inr ⟨t, ⟨h10, unitInterval.le_one'⟩, rfl⟩
      have h11 : α t ∈ Z := ⟨⟨t, ⟨(not_le.mp h9).le, (not_le.mp h10).le⟩, rfl⟩, by
        rintro (h | h)
        · exact (not_le.mp h9).ne (ha.2 h).symm
        · exact (not_le.mp h10).ne (ha.2 h)⟩
      exact absurd (arcComponentsIn_eq_of_mem hd hc hwd.1 (hZc h11)) hdc
    have htl : tilde d ⊆ closure ((closure d ∩ bd S) \ {u, v}) := by
      rw [htilde]
      rintro x (rfl | rfl)
      · exact hL.subset_closure_diff hL.left_mem
      · exact hL.subset_closure_diff hL.right_mem
    by_cases hmeet₂ : ((closure d ∩ bd S) \ {u, v} ∩ I₂).Nonempty
    · right
      have h9 : (closure d ∩ bd S) \ {u, v} ⊆ I₂ := fun w hw => by
        refine (hW hw).resolve_left fun hw₁ => ?_
        obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hL.isPreconnected_diff I₁ I₂
          (hIcl _ _) (hIcl _ _) hW ⟨w, hw, hw₁⟩ hmeet₂
        exact disjoint_left.mp hI₁₂ hz₁ hz₂
      exact htl.trans (closure_minimal h9 (hIcl _ _))
    · left
      have h9 : (closure d ∩ bd S) \ {u, v} ⊆ I₁ := fun w hw =>
        (hW hw).resolve_right fun hw₂ => hmeet₂ ⟨w, hw, hw₂⟩
      exact htl.trans (closure_minimal h9 (hIcl _ _))
  · intro d hd hdΔ hdb
    have hdG : d ∈ G := ⟨hd, hdΔ, hdb⟩
    by_cases h : ∃ y ∈ e d, y ∈ N₁ ∪ I₁
    · left
      obtain ⟨y, hy, hy'⟩ := h
      have hw : ∃ w ∈ I₁ ∩ Γ.N, Linked G e w y := by
        rcases hy' with hy' | hy'
        · exact hy'.2
        · exact ⟨y, ⟨hy', (hGQ d hdG hy).1⟩, .refl _⟩
      obtain ⟨w, hw, hl⟩ := hw
      intro x hx
      have hl' : Linked G e w x := hl.trans _ _ _ (.rel _ _ ⟨d, hdG, hy, hx⟩)
      rcases hnode x (hGQ d hdG hx) with h9 | h9 | h9
      · exact .inl ⟨⟨hGQ d hdG hx, h9⟩, w, hw, hl'⟩
      · exact .inr h9
      · exact absurd hl' (hnl w hw.1 x h9 hw.2 (hGQ d hdG hx).1)
    · right
      push Not at h
      intro x hx
      have h9 := h x hx
      rcases hnode x (hGQ d hdG hx) with h10 | h10 | h10
      · exact .inl ⟨⟨hGQ d hdG hx, h10⟩, fun h11 => h9 (.inl h11)⟩
      · exact absurd (.inr h10) h9
      · exact .inr h10

end PaperLib.GraphMinor.GM17
end
