/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM17.S6
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscsInSurface

import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs

/-!
# Graph Minors XVII, Section 7: Some Constructions

This file formalizes Section 7 (pages 178–181) of Robertson and Seymour, *Graph Minors. XVII.
Taming a Vortex*, J. Combin. Theory Ser. B 77 (1999), 162–210:

- **Disc-in-surface painting lemmas**: For any closed disc $\Delta \subseteq \Sigma$ in a surface
  $\Sigma$, $\Delta \setminus \operatorname{bd}(\Delta)$ is open in $\Sigma$ and disjoint from
  $\operatorname{bd}(\Sigma)$. If $\operatorname{bd}(\Delta)$ is $\Gamma$-normal, every cell of
  $\Gamma$ lies either in $\Delta \setminus \operatorname{bd}(\Delta)$ or in $\Sigma \setminus
  \Delta$,
  every border cell lies in $\Sigma \setminus \Delta$, and every node in
  $\operatorname{bd}(\Delta) \cap N(\Gamma)$ lies in $\overline{\Sigma \setminus \Delta}$.
- **(7.1)** (`theorem_7_1`, page 178): Removing a disc $\Delta$ with $\operatorname{bd}(\Delta)$
  $\Gamma$-normal, $|\operatorname{bd}(\Delta) \cap N(\Gamma)| \le 1$, and $\alpha(\Delta)$ small,
  and merging $\alpha(\Delta)$ into a cell $c' \subseteq \Sigma \setminus \Delta$ chosen with
  $\tilde{c}' \cap \operatorname{bd}(\Delta) \ne \emptyset$ if possible, yields a
  $\mathcal{T}$-central
  portrayal $\pi'$ of $G$ resembling $\pi$.
- **(7.2)** (`theorem_7_2`, page 178): Replacing the interior of a disc $\Delta$ with
  $\operatorname{bd}(\Delta)$ $\Gamma$-normal, $|\operatorname{bd}(\Delta) \cap N(\Gamma)| \le 3$,
  and $\alpha(\Delta)$ small by a single internal cell $c' = \Delta \setminus
  (\operatorname{bd}(\Delta) \cap N(\Gamma))$
  with $\alpha'(c') = A$ yields a $\mathcal{T}$-central portrayal $\pi'$ of $G$ resembling $\pi$.
- **(7.3)** (`theorem_7_3`, pages 178–180): If $F \subseteq \Sigma$ is a $\Gamma$-normal $I$-arc
  with ends $n_1, n_2 \in \Theta$ and $F \cap N(\Gamma) = \{n_1, n_2\}$, $\Delta \subseteq \Sigma$
  is a disc with $F \subseteq \operatorname{bd}(\Delta) \subseteq F \cup \Theta$,
  $\beta(n_1+) \cap \beta(n_2+) \subseteq \beta(n+)$ for all $n \in N(\Gamma) \cap
  \operatorname{bd}(\Delta)$,
  $\pi$ has warp $\le p$ at $\Theta$, and $|\beta(n_1+)| = |\beta(n_2+)| = p + 1$, then every
  linkage in $\alpha(\Delta)$ from $\beta(n_1+)$ to $\beta(n_2+)$ pairs $\gamma(n_1)$ with
  $\gamma(n_2)$.
- **(7.4)** (`theorem_7_4`, pages 180–181): Replacing the interior of a disc $\Delta$ bounded by a
  $\Gamma$-normal $I$-arc $F$ with $|F \cap N(\Gamma)| = 2$ and $\Theta \cap
  \operatorname{bd}(\Delta)$
  by a single border cell $c' = \Delta \setminus (F \cap N(\Gamma))$ with $\alpha'(c') =
  \alpha(\Delta)$
  yields a $\mathcal{T}$-central portrayal $\pi'$ of $G$ resembling $\pi$.
The portrayal deductions that use painting results are proved in `Section7Proved`.
-/

public section

namespace PaperLib.GraphMinor.GM17

open Set Function Topology Metric
open PaperLib.GraphMinor.Surface
open PaperLib.GraphMinor.GM10
open PaperLib.GraphMinor.Hypergraph

universe u v

/-! ## 1. Discs and Normal Boundaries in Paintings -/

section DiscNormalLemmas

variable {S : Type} [TopologicalSpace S]

/-- In a surface $S$, for any closed disc $\Delta \subseteq S$, the interior
$\Delta \setminus \operatorname{discBd} \Delta$ is open in $S$ and consists of interior points of
$S$ (hence is disjoint from $\operatorname{bd} S$). -/
theorem isOpen_and_disjoint_bd_of_isClosedDisc (hS : IsSurface S) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) :
    IsOpen (Δ \ discBd Δ) ∧ Disjoint (Δ \ discBd Δ) (bd S) ∧
    Δ ∩ bd S ⊆ discBd Δ ∧ Δ \ discBd Δ ⊆ interior Δ ∧ frontier Δ ⊆ discBd Δ := by
  have : T2Space S := hS.2.1
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  obtain ⟨hunion, hdisj⟩ := c.union_ball
  have hdiff_eq : Δ \ discBd Δ = g '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨hxΔ, hxbd⟩
      rw [← hunion] at hxΔ
      exact hxΔ.resolve_right hxbd
    · intro hx
      exact ⟨hunion ▸ Or.inl hx, Set.disjoint_left.mp hdisj hx⟩
  have hopen_ball : IsOpen (g '' ball 0 1) := c.isOpen_image_ball hS.2.2
  have hopen : IsOpen (Δ \ discBd Δ) := hdiff_eq ▸ hopen_ball
  obtain ⟨e₁, -⟩ := exists_homeomorph_image (c.gc.mono ball_subset_closedBall)
    (c.hc.mono (c.g_subset ball_subset_closedBall)) (c.hg.mono ball_subset_closedBall)
  obtain ⟨e₂⟩ := exists_homeomorph_ball (0 : ℂ) one_pos
  have hdisj_bd : Disjoint (Δ \ discBd Δ) (bd S) := by
    rw [hdiff_eq]
    exact Set.disjoint_left.mpr fun x hx hxbd =>
      hxbd ⟨g '' ball 0 1, hopen_ball, hx, ⟨e₁.symm.trans e₂⟩⟩
  have hbd_sub : Δ ∩ bd S ⊆ discBd Δ := fun x ⟨hxΔ, hxbd⟩ => by
    by_contra hx
    exact Set.disjoint_left.mp hdisj_bd ⟨hxΔ, hx⟩ hxbd
  have hint : Δ \ discBd Δ ⊆ interior Δ := interior_maximal sdiff_subset hopen
  have hcl : closure Δ = Δ := (isClosed_of_isClosedDisc hΔ).closure_eq
  have hfr : frontier Δ ⊆ discBd Δ := by
    intro x ⟨hxcl, hxint⟩
    rw [hcl] at hxcl
    by_contra hx
    exact hxint (hint ⟨hxcl, hx⟩)
  exact ⟨hopen, hdisj_bd, hbd_sub, hint, hfr⟩

/-- In a surface $S$, no point $x \in \operatorname{discBd} \Delta$ with $x \notin \operatorname{bd}
S$
lies in $\operatorname{interior} \Delta$; consequently $x \in \overline{S \setminus \Delta}$. -/
theorem mem_closure_compl_of_mem_discBd_not_bd (_hS : IsSurface S) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) {x : S} (hx : x ∈ discBd Δ) (hxbd : x ∉ bd S) :
    x ∈ closure (Set.univ \ Δ) := by
  have hnot_int : x ∉ interior Δ := by
    intro hxint
    have hx' : IsInteriorPoint x := not_not.mp hxbd
    obtain ⟨W, hW_open, hxW, ⟨f⟩⟩ := hx'
    have : Nonempty S := ⟨x⟩
    obtain ⟨h, g, c⟩ := hΔ.exists_isChart
    obtain ⟨b⟩ := exists_homeomorph_ball (0 : ℂ) one_pos
    obtain ⟨a, a', h1, h2, h3, h4, h5, h6⟩ := exists_functions_of_homeomorph (b.trans f.symm)
    let U := W ∩ interior Δ
    have hU_open : IsOpen U := hW_open.inter isOpen_interior
    have hxU : x ∈ U := ⟨hxW, hxint⟩
    have hD : IsOpen (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := h1.isOpen_inter_preimage isOpen_ball hU_open
    have haΔ : ∀ z ∈ ball (0 : ℂ) 1 ∩ a ⁻¹' U, a z ∈ Δ :=
      fun z hz => interior_subset hz.2.2
    have hG : ContinuousOn (h ∘ a) (ball (0 : ℂ) 1 ∩ a ⁻¹' U) :=
      c.hc.comp (h1.mono inter_subset_left) haΔ
    have hGi : InjOn (h ∘ a) (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := fun z hz w hw he =>
      h5.injOn hz.1 hw.1 (c.gh.injOn (haΔ z hz) (haΔ w hw) he)
    have hopen := isOpen_image_of_injOn hD hG hGi
    have hsub_cb : (h ∘ a) '' (ball (0 : ℂ) 1 ∩ a ⁻¹' U) ⊆ closedBall (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact c.hm (haΔ z hz)
    have hsub_int : (h ∘ a) '' (ball (0 : ℂ) 1 ∩ a ⁻¹' U) ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal hsub_cb hopen
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hsub_int
    have hmem : h x ∈ (h ∘ a) '' (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := by
      refine ⟨a' x, ⟨h4 hxW, ?_⟩, ?_⟩
      · change a (a' x) ∈ U
        rw [h6 hxW]
        exact hxU
      · change h (a (a' x)) = h x
        rw [h6 hxW]
    have hball : h x ∈ ball (0 : ℂ) 1 := hsub_int hmem
    have hsph : h x ∈ sphere (0 : ℂ) 1 := c.bd ▸ mem_image_of_mem h hx
    exact (mem_ball_zero_iff.mp hball).ne (mem_sphere_zero_iff_norm.mp hsph)
  have hcompl : Set.univ \ Δ = Δᶜ := by ext y; simp
  rw [hcompl, closure_compl]
  exact hnot_int

/-- For a painting $\Gamma$ in a surface $S$ and a closed disc $\Delta \subseteq S$ whose boundary
$\operatorname{discBd} \Delta$ is $\Gamma$-normal ($\operatorname{discBd} \Delta \cap \Gamma.U
\subseteq \Gamma.N$):
1. Every cell $c \in \Gamma.C$ satisfies either $c \subseteq \Delta \setminus \operatorname{discBd}
\Delta$
   or $c \subseteq S \setminus \Delta$.
2. Every border cell $c \in \Gamma.C$ satisfies $c \subseteq S \setminus \Delta$.
3. Every node $x \in \operatorname{discBd} \Delta \cap \Gamma.N$ lies in $\overline{S \setminus
\Delta}$. -/
theorem normal_disc_cell_dichotomy (hS : IsSurface S) (Γ : Painting S) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) :
    (∀ c ∈ Γ.C, c ⊆ Δ \ discBd Δ ∨ c ⊆ Set.univ \ Δ) ∧
    (∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → c ⊆ Set.univ \ Δ) ∧
    (discBd Δ ∩ Γ.N ⊆ closure (Set.univ \ Δ)) := by
  have : T2Space S := hS.2.1
  obtain ⟨hopen, _, hbd_sub, hint, hfr⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  have hcell_disj_bd : ∀ c ∈ Γ.C, Disjoint c (discBd Δ) := by
    intro c hc
    refine Set.disjoint_left.mpr fun x hxc hxbd => ?_
    have hxU : x ∈ Γ.U := Γ.cell_subset_U hc hxc
    have hxN : x ∈ Γ.N := hnorm ⟨hxbd, hxU⟩
    exact (Γ.cell_subset_diff hc hxc).2 hxN
  have h1 : ∀ c ∈ Γ.C, c ⊆ Δ \ discBd Δ ∨ c ⊆ Set.univ \ Δ := by
    intro c hc
    have hdisj := hcell_disj_bd c hc
    by_cases hsub : c ⊆ Set.univ \ Δ
    · exact Or.inr hsub
    · left
      have hne_in : (c ∩ Δ).Nonempty := by
        rw [Set.not_subset] at hsub
        rcases hsub with ⟨x, hxc, hx⟩
        simp only [mem_sdiff, mem_univ, true_and, not_not] at hx
        exact ⟨x, hxc, hx⟩
      have hc_sub_Δ : c ⊆ Δ := by
        by_contra hnot
        rw [Set.not_subset] at hnot
        rcases hnot with ⟨y, hyc, hyΔ⟩
        have hne_out : (c ∩ Δᶜ).Nonempty := ⟨y, hyc, hyΔ⟩
        obtain ⟨z, hzc, hzfr⟩ := inter_frontier_nonempty_of_isPreconnected
          (Γ.cell_isPathConnected hc).isConnected.isPreconnected hne_in hne_out
        exact Set.disjoint_left.mp hdisj hzc (hfr hzfr)
      exact fun x hxc => ⟨hc_sub_Δ hxc, Set.disjoint_left.mp hdisj hxc⟩
  have h2 : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → c ⊆ Set.univ \ Δ := by
    intro c hc ⟨x, hxc, hxbd⟩
    rcases h1 c hc with hsub | hsub
    · exfalso
      have hxΔ : x ∈ Δ \ discBd Δ := hsub hxc
      exact hxΔ.2 (hbd_sub ⟨hxΔ.1, hxbd⟩)
    · exact hsub
  have h3 : discBd Δ ∩ Γ.N ⊆ closure (Set.univ \ Δ) := by
    rintro x ⟨hxbdΔ, hxN⟩
    by_cases hxbdS : x ∈ bd S
    · let Θ := connectedComponentIn (bd S) x
      have hΘ : Θ ∈ cuffs S := ⟨x, hxbdS, rfl⟩
      have hΘ_arc : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
      have hxΘ : x ∈ Γ.N ∩ Θ := ⟨hxN, mem_connectedComponentIn hxbdS⟩
      obtain ⟨E⟩ := Γ.exists_cuffEnumeration hΘ hΘ_arc
      have hx_range : x ∈ Set.range E.node := by rw [E.range_node]; exact hxΘ
      rcases hx_range with ⟨i, hi⟩
      have hc_range : E.cell i ∈ {c ∈ Γ.C | (c ∩ Θ).Nonempty} := by
        rw [← E.range_cell]; exact mem_range_self i
      have hbd_cell : (E.cell i ∩ bd S).Nonempty :=
        hc_range.2.mono (inter_subset_inter_right _ (connectedComponentIn_subset _ _))
      have hc_out : E.cell i ⊆ Set.univ \ Δ := h2 (E.cell i) hc_range.1 hbd_cell
      have hx_tilde : x ∈ tilde (E.cell i) := by
        rw [← hi, E.cell_tilde i]
        exact mem_insert _ _
      exact closure_mono hc_out hx_tilde.1
    · exact mem_closure_compl_of_mem_discBd_not_bd hS hΔ hxbdΔ hxbdS
  exact ⟨h1, h2, h3⟩

/-- If $\operatorname{discBd} \Delta$ is $\Gamma$-normal and $c \in \Gamma.C$ satisfies
$c \subseteq S \setminus \Delta$, then $\bar{c} \subseteq \overline{S \setminus \Delta}$ and
$\bar{c} \cap \Delta = \tilde{c} \cap \operatorname{discBd} \Delta \subseteq \Gamma.N \cap
\overline{S \setminus \Delta}$. -/
theorem closure_cell_inter_disc_of_subset_compl (hS : IsSurface S) (Γ : Painting S) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) {c : Set S} (hc : c ∈ Γ.C)
    (hsub : c ⊆ Set.univ \ Δ) :
    closure c ⊆ closure (Set.univ \ Δ) ∧
    closure c ∩ Δ = tilde c ∩ discBd Δ := by
  have : T2Space S := hS.2.1
  obtain ⟨hopen, _, _, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  refine ⟨closure_mono hsub, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxcl, hxΔ⟩
    have hxbd : x ∈ discBd Δ := by
      by_contra hxnot
      have hx_in : x ∈ Δ \ discBd Δ := ⟨hxΔ, hxnot⟩
      obtain ⟨y, hy_open, hyc⟩ := _root_.mem_closure_iff.mp hxcl (Δ \ discBd Δ) hopen hx_in
      exact (hsub hyc).2 hy_open.1
    have hxU : x ∈ Γ.U := Γ.closure_cell_subset_U hc hxcl
    have hxN : x ∈ Γ.N := hnorm ⟨hxbd, hxU⟩
    rw [← Γ.closure_cell_inter_N hc]
    exact ⟨⟨hxcl, hxN⟩, hxbd⟩
  · rintro x ⟨hxt, hxbd⟩
    exact ⟨hxt.1, discBd_subset Δ hxbd⟩

end DiscNormalLemmas

/-! ## 2. Removing a Disc with $\le 1$ Boundary Node: (7.1) (Page 178) -/

section Theorem71

variable {S : Type} [TopologicalSpace S]

/-- The painting $\Gamma'$ of Graph Minors XVII, (7.1) (page 178):
if there is a cell $c \in \Gamma.C$ with $c \subseteq S \setminus \Delta$ and
$\tilde{c} \cap \operatorname{discBd} \Delta \ne \emptyset$, then
$\Gamma' = (U(\Gamma) \cap \overline{S \setminus \Delta}, N(\Gamma) \cap \overline{S \setminus
\Delta})$;
otherwise $\Gamma' = (U(\Gamma) \setminus \Delta, N(\Gamma) \setminus \Delta)$.
In both cases, $C(\Gamma') = \{c \in C(\Gamma) \mid c \subseteq S \setminus \Delta\}$. -/
noncomputable def Painting.removeDisc (hS : IsSurface S) (Γ : Painting S) (Δ : Set S)
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) : Painting S := by
  classical
  have : T2Space S := hS.2.1
  obtain ⟨hopen, _, hbd_sub, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  obtain ⟨hdich, hbd_cells, hN_bd_cl⟩ := normal_disc_cell_dichotomy hS Γ hΔ hnorm
  set I₂ : Set (Set S) := {c ∈ Γ.C | c ⊆ Set.univ \ Δ}
  have hI₂_fin : I₂.Finite := Γ.finite_cells.subset fun _ h => h.1
  let hasTouch : Prop := ∃ c ∈ I₂, (tilde c ∩ discBd Δ).Nonempty
  let U' : Set S :=
    if hasTouch then Γ.U ∩ closure (Set.univ \ Δ) else Γ.U \ Δ
  let N' : Set S :=
    if hasTouch then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ
  have hN'_sub_N : N' ⊆ Γ.N := by
    dsimp only [N']
    split_ifs
    · exact inter_subset_left
    · exact sdiff_subset
  have hN'_sub_U' : N' ⊆ U' := by
    dsimp only [N', U']
    split_ifs
    · exact inter_subset_inter_left _ Γ.N_subset
    · exact sdiff_subset_sdiff_left Γ.N_subset
  have hN'_fin : N'.Finite := Γ.finite_N.subset hN'_sub_N
  have htilde_sub_N' : ∀ c ∈ I₂, tilde c ⊆ N' := by
    intro c ⟨hc, hc_sub⟩
    have hcl_sub := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).1
    have hcl_inter := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).2
    dsimp only [N']
    split_ifs with ht
    · exact fun x hx => ⟨Γ.tilde_subset_N hc hx, hcl_sub hx.1⟩
    · intro x hx
      refine ⟨Γ.tilde_subset_N hc hx, fun hxΔ => ht ⟨c, ⟨hc, hc_sub⟩, x, ?_⟩⟩
      rw [← hcl_inter]
      exact ⟨hx.1, hxΔ⟩
  have hcl_sub_U' : ∀ c ∈ I₂, closure c ⊆ U' := by
    intro c ⟨hc, hc_sub⟩
    have hcl_sub := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).1
    have hcl_inter := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).2
    dsimp only [U']
    split_ifs with ht
    · exact fun x hx => ⟨Γ.closure_cell_subset_U hc hx, hcl_sub hx⟩
    · intro x hx
      refine ⟨Γ.closure_cell_subset_U hc hx, fun hxΔ => ht ⟨c, ⟨hc, hc_sub⟩, x, ?_⟩⟩
      rw [← hcl_inter]
      exact ⟨hx, hxΔ⟩
  have hU'_eq : U' = N' ∪ ⋃ c ∈ I₂, closure c := by
    refine Subset.antisymm ?_
      (union_subset hN'_sub_U' (iUnion₂_subset fun c hc => hcl_sub_U' c hc))
    intro x hxU'
    have hxU : x ∈ Γ.U := by
      dsimp only [U'] at hxU'
      split_ifs at hxU' <;> exact hxU'.1
    by_cases hxN : x ∈ Γ.N
    · left
      dsimp only [N', U'] at hxU' ⊢
      split_ifs at hxU' ⊢ with ht
      · exact ⟨hxN, hxU'.2⟩
      · exact ⟨hxN, hxU'.2⟩
    · right
      have hx_cells : x ∈ ⋃₀ Γ.C := by
        rw [Γ.sUnion_cells]
        exact ⟨hxU, hxN⟩
      rcases hx_cells with ⟨c, hc, hxc⟩
      rcases hdich c hc with hc_in | hc_out
      · exfalso
        have hx_open : x ∈ Δ \ discBd Δ := hc_in hxc
        dsimp only [U'] at hxU'
        split_ifs at hxU' with ht
        · obtain ⟨y, hy_open, hy_out⟩ :=
            _root_.mem_closure_iff.mp hxU'.2 (Δ \ discBd Δ) hopen hx_open
          exact hy_out.2 hy_open.1
        · exact hxU'.2 hx_open.1
      · exact mem_iUnion₂.mpr ⟨c, ⟨hc, hc_out⟩, subset_closure hxc⟩
  have hU'_closed : IsClosed U' := by
    rw [hU'_eq]
    exact hN'_fin.isClosed.union (hI₂_fin.isClosed_biUnion fun c _ => isClosed_closure)
  have hbd_N_eq : N' ∩ bd S = Γ.N ∩ bd S := by
    refine Subset.antisymm (inter_subset_inter_left _ hN'_sub_N) ?_
    rintro x ⟨hxN, hxbd⟩
    refine ⟨?_, hxbd⟩
    dsimp only [N']
    split_ifs with ht
    · by_cases hxΔ : x ∈ Δ
      · exact ⟨hxN, hN_bd_cl ⟨hbd_sub ⟨hxΔ, hxbd⟩, hxN⟩⟩
      · exact ⟨hxN, subset_closure ⟨trivial, hxΔ⟩⟩
    · refine ⟨hxN, fun hxΔ => ?_⟩
      have hx_bdΔ : x ∈ discBd Δ := hbd_sub ⟨hxΔ, hxbd⟩
      let Θ := connectedComponentIn (bd S) x
      have hΘ : Θ ∈ cuffs S := ⟨x, hxbd, rfl⟩
      have hΘ_arc : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
      obtain ⟨E⟩ := Γ.exists_cuffEnumeration hΘ hΘ_arc
      have hx_range : x ∈ Set.range E.node := by
        rw [E.range_node]; exact ⟨hxN, mem_connectedComponentIn hxbd⟩
      rcases hx_range with ⟨i, hi⟩
      have hc_range : E.cell i ∈ {c ∈ Γ.C | (c ∩ Θ).Nonempty} := by
        rw [← E.range_cell]; exact mem_range_self i
      have hbd_c : (E.cell i ∩ bd S).Nonempty :=
        hc_range.2.mono (inter_subset_inter_right _ (connectedComponentIn_subset _ _))
      have hc_I₂ : E.cell i ∈ I₂ := ⟨hc_range.1, hbd_cells (E.cell i) hc_range.1 hbd_c⟩
      have hx_tilde : x ∈ tilde (E.cell i) := by
        rw [← hi, E.cell_tilde i]
        exact mem_insert _ _
      exact ht ⟨E.cell i, hc_I₂, x, hx_tilde, hx_bdΔ⟩
  have hbd_sub_U' : bd S ⊆ U' := by
    intro x hxbd
    by_cases hxN : x ∈ Γ.N
    · have hxN' : x ∈ N' ∩ bd S := hbd_N_eq.symm ▸ ⟨hxN, hxbd⟩
      exact hN'_sub_U' hxN'.1
    · obtain ⟨c, ⟨hc, hxc⟩, _⟩ := Γ.exists_border_cell_of_mem_bd ⟨hxbd, hxN⟩
      have hc_I₂ : c ∈ I₂ := ⟨hc, hbd_cells c hc ⟨x, hxc, hxbd⟩⟩
      exact hcl_sub_U' c hc_I₂ (subset_closure hxc)
  have hcov : ⋃₀ I₂ = U' \ N' := by
    ext x
    constructor
    · rintro ⟨c, hcI₂, hxc⟩
      refine ⟨hcl_sub_U' c hcI₂ (subset_closure hxc), fun hxN' => ?_⟩
      exact (Γ.cell_subset_diff hcI₂.1 hxc).2 (hN'_sub_N hxN')
    · rintro ⟨hxU', hxN'⟩
      rw [hU'_eq] at hxU'
      rcases hxU' with hxN'2 | hxcl
      · exact False.elim (hxN' hxN'2)
      · rcases mem_iUnion₂.mp hxcl with ⟨c, hcI₂, hxcl_c⟩
        have hxN : x ∉ Γ.N := fun hxN =>
          hxN' (htilde_sub_N' c hcI₂ ((Γ.closure_cell_inter_N hcI₂.1).symm ▸ ⟨hxcl_c, hxN⟩))
        have hxc : x ∈ c := by
          rw [← Γ.closure_cell_diff_N hcI₂.1]
          exact ⟨hxcl_c, hxN⟩
        exact ⟨c, hcI₂, hxc⟩
  have hC_eq : arcComponentsIn (U' \ N') = I₂ := by
    apply arcComponentsIn_eq_of_finite_cover hI₂_fin hcov
    · intro c hcI₂
      exact Γ.cell_nonempty hcI₂.1
    · intro c hcI₂
      exact Γ.cell_isPathConnected hcI₂.1
    · intro c₁ hc₁ c₂ hc₂ hne
      exact Γ.cell_disjoint hc₁.1 hc₂.1 hne
    · intro c hcI₂
      refine Subset.antisymm ?_ (fun x hxc => ⟨subset_closure hxc, hcov ▸ ⟨c, hcI₂, hxc⟩⟩)
      rintro x ⟨hxcl, _, hxN'⟩
      have hxN : x ∉ Γ.N := fun hxN =>
        hxN' (htilde_sub_N' c hcI₂ ((Γ.closure_cell_inter_N hcI₂.1).symm ▸ ⟨hxcl, hxN⟩))
      rw [← Γ.closure_cell_diff_N hcI₂.1]
      exact ⟨hxcl, hxN⟩
  exact
    { U := U'
      N := N'
      isClosed_U := hU'_closed
      bd_subset := hbd_sub_U'
      N_subset := hN'_sub_U'
      finite_N := hN'_fin
      finite_cells := hC_eq ▸ hI₂_fin
      cell_disc := fun c hc => Γ.cell_disc c (hC_eq ▸ hc).1
      border_cell := fun c hc hbd => Γ.border_cell c (hC_eq ▸ hc).1 hbd }

theorem Painting.removeDisc_C (hS : IsSurface S) (Γ : Painting S) (Δ : Set S)
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) :
    (Γ.removeDisc hS Δ hΔ hnorm).C = {c ∈ Γ.C | c ⊆ Set.univ \ Δ} := by
  classical
  have : T2Space S := hS.2.1
  obtain ⟨hopen, _, _, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  obtain ⟨hdich, _, _⟩ := normal_disc_cell_dichotomy hS Γ hΔ hnorm
  set I₂ : Set (Set S) := {c ∈ Γ.C | c ⊆ Set.univ \ Δ}
  have hI₂_fin : I₂.Finite := Γ.finite_cells.subset fun _ h => h.1
  let Γ' := Γ.removeDisc hS Δ hΔ hnorm
  let hasTouch : Prop := ∃ c ∈ I₂, (tilde c ∩ discBd Δ).Nonempty
  have hN'_sub_N : Γ'.N ⊆ Γ.N := by
    change (if hasTouch then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ) ⊆ Γ.N
    split_ifs
    · exact inter_subset_left
    · exact sdiff_subset
  have htilde_sub_N' : ∀ c ∈ I₂, tilde c ⊆ Γ'.N := by
    intro c ⟨hc, hc_sub⟩
    have hcl_sub := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).1
    have hcl_inter := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).2
    change tilde c ⊆ if hasTouch then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ
    split_ifs with ht
    · exact fun x hx => ⟨Γ.tilde_subset_N hc hx, hcl_sub hx.1⟩
    · intro x hx
      refine ⟨Γ.tilde_subset_N hc hx, fun hxΔ => ht ⟨c, ⟨hc, hc_sub⟩, x, ?_⟩⟩
      rw [← hcl_inter]
      exact ⟨hx.1, hxΔ⟩
  have hcl_sub_U' : ∀ c ∈ I₂, closure c ⊆ Γ'.U := by
    intro c ⟨hc, hc_sub⟩
    have hcl_sub := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).1
    have hcl_inter := (closure_cell_inter_disc_of_subset_compl hS Γ hΔ hnorm hc hc_sub).2
    change closure c ⊆ if hasTouch then Γ.U ∩ closure (Set.univ \ Δ) else Γ.U \ Δ
    split_ifs with ht
    · exact fun x hx => ⟨Γ.closure_cell_subset_U hc hx, hcl_sub hx⟩
    · intro x hx
      refine ⟨Γ.closure_cell_subset_U hc hx, fun hxΔ => ht ⟨c, ⟨hc, hc_sub⟩, x, ?_⟩⟩
      rw [← hcl_inter]
      exact ⟨hx, hxΔ⟩
  have hcov : ⋃₀ I₂ = Γ'.U \ Γ'.N := by
    ext x
    constructor
    · rintro ⟨c, hcI₂, hxc⟩
      refine ⟨hcl_sub_U' c hcI₂ (subset_closure hxc), fun hxN' => ?_⟩
      exact (Γ.cell_subset_diff hcI₂.1 hxc).2 (hN'_sub_N hxN')
    · rintro ⟨hxU', hxN'⟩
      have hxU : x ∈ Γ.U := by
        change x ∈ if hasTouch then Γ.U ∩ closure (Set.univ \ Δ) else Γ.U \ Δ at hxU'
        split_ifs at hxU' <;> exact hxU'.1
      have hxN : x ∉ Γ.N := by
        intro hxN
        apply hxN'
        change x ∈ if hasTouch then Γ.U ∩ closure (Set.univ \ Δ) else Γ.U \ Δ at hxU'
        change x ∈ if hasTouch then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ
        split_ifs at hxU' ⊢ with ht
        · exact ⟨hxN, hxU'.2⟩
        · exact ⟨hxN, hxU'.2⟩
      have hx_cells : x ∈ ⋃₀ Γ.C := by
        rw [Γ.sUnion_cells]
        exact ⟨hxU, hxN⟩
      rcases hx_cells with ⟨c, hc, hxc⟩
      rcases hdich c hc with hc_in | hc_out
      · exfalso
        have hx_open : x ∈ Δ \ discBd Δ := hc_in hxc
        change x ∈ if hasTouch then Γ.U ∩ closure (Set.univ \ Δ) else Γ.U \ Δ at hxU'
        split_ifs at hxU' with ht
        · obtain ⟨y, hy_open, hy_out⟩ :=
            _root_.mem_closure_iff.mp hxU'.2 (Δ \ discBd Δ) hopen hx_open
          exact hy_out.2 hy_open.1
        · exact hxU'.2 hx_open.1
      · exact ⟨c, ⟨hc, hc_out⟩, hxc⟩
  apply arcComponentsIn_eq_of_finite_cover hI₂_fin hcov
  · intro c hcI₂
    exact Γ.cell_nonempty hcI₂.1
  · intro c hcI₂
    exact Γ.cell_isPathConnected hcI₂.1
  · intro c₁ hc₁ c₂ hc₂ hne
    exact Γ.cell_disjoint hc₁.1 hc₂.1 hne
  · intro c hcI₂
    refine Subset.antisymm ?_ (fun x hxc => ⟨subset_closure hxc, hcov ▸ ⟨c, hcI₂, hxc⟩⟩)
    rintro x ⟨hxcl, _, hxN'⟩
    have hxN : x ∉ Γ.N := fun hxN =>
      hxN' (htilde_sub_N' c hcI₂ ((Γ.closure_cell_inter_N hcI₂.1).symm ▸ ⟨hxcl, hxN⟩))
    rw [← Γ.closure_cell_diff_N hcI₂.1]
    exact ⟨hxcl, hxN⟩

theorem Painting.removeDisc_N_subset (hS : IsSurface S) (Γ : Painting S) (Δ : Set S)
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) :
    (Γ.removeDisc hS Δ hΔ hnorm).N ⊆ Γ.N \ (Δ \ discBd Δ) := by
  classical
  have : T2Space S := hS.2.1
  obtain ⟨hopen, _, _, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  intro x hx
  change x ∈ if (∃ c ∈ {c ∈ Γ.C | c ⊆ Set.univ \ Δ}, (tilde c ∩ discBd Δ).Nonempty)
    then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ at hx
  split_ifs at hx with ht
  · refine ⟨hx.1, fun hx_open => ?_⟩
    obtain ⟨y, hy_open, hy_out⟩ :=
      _root_.mem_closure_iff.mp hx.2 (Δ \ discBd Δ) hopen hx_open
    exact hy_out.2 hy_open.1
  · exact ⟨hx.1, fun hx_open => hx.2 hx_open.1⟩

theorem Painting.removeDisc_N_inter_bd (hS : IsSurface S) (Γ : Painting S) (Δ : Set S)
    (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ Γ.U ⊆ Γ.N) :
    (Γ.removeDisc hS Δ hΔ hnorm).N ∩ bd S = Γ.N ∩ bd S := by
  classical
  have : T2Space S := hS.2.1
  obtain ⟨_, _, hbd_sub, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  obtain ⟨_, hbd_cells, hN_bd_cl⟩ := normal_disc_cell_dichotomy hS Γ hΔ hnorm
  set I₂ : Set (Set S) := {c ∈ Γ.C | c ⊆ Set.univ \ Δ}
  let hasTouch : Prop := ∃ c ∈ I₂, (tilde c ∩ discBd Δ).Nonempty
  refine Subset.antisymm
    (inter_subset_inter_left _ ((Γ.removeDisc_N_subset hS Δ hΔ hnorm).trans sdiff_subset)) ?_
  rintro x ⟨hxN, hxbd⟩
  refine ⟨?_, hxbd⟩
  change x ∈ if hasTouch then Γ.N ∩ closure (Set.univ \ Δ) else Γ.N \ Δ
  split_ifs with ht
  · by_cases hxΔ : x ∈ Δ
    · exact ⟨hxN, hN_bd_cl ⟨hbd_sub ⟨hxΔ, hxbd⟩, hxN⟩⟩
    · exact ⟨hxN, subset_closure ⟨trivial, hxΔ⟩⟩
  · refine ⟨hxN, fun hxΔ => ?_⟩
    have hx_bdΔ : x ∈ discBd Δ := hbd_sub ⟨hxΔ, hxbd⟩
    let Θ := connectedComponentIn (bd S) x
    have hΘ : Θ ∈ cuffs S := ⟨x, hxbd, rfl⟩
    have hΘ_arc : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
    obtain ⟨E⟩ := Γ.exists_cuffEnumeration hΘ hΘ_arc
    have hx_range : x ∈ Set.range E.node := by
      rw [E.range_node]; exact ⟨hxN, mem_connectedComponentIn hxbd⟩
    rcases hx_range with ⟨i, hi⟩
    have hc_range : E.cell i ∈ {c ∈ Γ.C | (c ∩ Θ).Nonempty} := by
      rw [← E.range_cell]; exact mem_range_self i
    have hbd_c : (E.cell i ∩ bd S).Nonempty :=
      hc_range.2.mono (inter_subset_inter_right _ (connectedComponentIn_subset _ _))
    have hc_I₂ : E.cell i ∈ I₂ := ⟨hc_range.1, hbd_cells (E.cell i) hc_range.1 hbd_c⟩
    have hx_tilde : x ∈ tilde (E.cell i) := by
      rw [← hi, E.cell_tilde i]
      exact mem_insert _ _
    exact ht ⟨E.cell i, hc_I₂, x, hx_tilde, hx_bdΔ⟩

/-- If $H = H_1 \cup H_2$ is a union of two subhypergraphs whose vertex sets share at most one
vertex ($|V(H_1) \cap V(H_2)| \le 1$), then any simple path in $H^*$ with both endpoints in
$V(H_1)$ lies entirely in $H_1^*$. -/
private theorem walk_in_left_of_ncard_inter_le_one {α : Type u} {β : Type v}
    {G H₁ H₂ : Hypergraph α β}
    (hH₁ : H₁ ≤ G) (hH₂ : H₂ ≤ G)
    (hcard : (H₁.vertexSet ∩ H₂.vertexSet).ncard ≤ 1)
    {u v : α} (hu : u ∈ H₁.vertexSet) (hv : v ∈ H₁.vertexSet)
    (w : (H₁ ∪ H₂).skeleton.Walk u v) (hp : w.IsPath) :
    ∀ z ∈ w.support, z ∈ H₁.vertexSet := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z, hz_sup, hz_not₁⟩
  -- Split `w` at `z`: `w = w₁.append w₂` where `w₁ : Walk u z` and `w₂ : Walk z v`
  obtain ⟨w₁, w₂, hw_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hz_sup
  -- Along `w₁` (from `u ∈ V(H₁)` to `z ∉ V(H₁)`), there is an edge with one endpoint in `V(H₁)`
  -- and the other outside `V(H₁)`, hence in `V(H₁) ∩ V(H₂)`
  have hex_cut : ∀ {a b : α} (p : (H₁ ∪ H₂).skeleton.Walk a b),
      a ∈ H₁.vertexSet → b ∉ H₁.vertexSet →
      ∃ x ∈ p.support, x ≠ b ∧ x ∈ H₁.vertexSet ∩ H₂.vertexSet := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons x y c hadj p ih =>
      intro hx hc
      by_cases hy : y ∈ H₁.vertexSet
      · obtain ⟨w₀, hw₀_sup, hw₀_ne, hw₀_mem⟩ := ih hy hc
        exact ⟨w₀, List.mem_cons_of_mem x hw₀_sup, hw₀_ne, hw₀_mem⟩
      · refine ⟨x, SimpleGraph.Walk.start_mem_support _, fun h => hc (h ▸ hx), hx, ?_⟩
        rcases hadj with ⟨_, e, hincx, hincy⟩
        rcases hincy with hincy₁ | hincy₂
        · exact False.elim (hy (H₁.vertex_mem_of_inc hincy₁))
        · rcases hincx with hincx₁ | hincx₂
          · have he₂ : e ∈ H₂.edgeSet := H₂.edge_mem_of_inc hincy₂
            have hincxG : G.Inc e x := (inc_iff_of_le hH₁ (H₁.edge_mem_of_inc hincx₁)).mp hincx₁
            have hincx₂ : H₂.Inc e x := (inc_iff_of_le hH₂ he₂).mpr hincxG
            exact H₂.vertex_mem_of_inc hincx₂
          · exact H₂.vertex_mem_of_inc hincx₂
  obtain ⟨x₁, hx₁_sup, _, hx₁_inter⟩ := hex_cut w₁ hu hz_not₁
  obtain ⟨x₂, hx₂_sup, hx₂_ne_z, hx₂_inter⟩ := hex_cut w₂.reverse hv hz_not₁
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx₂_sup
  have hx₁_eq_x₂ : x₁ = x₂ := by
    by_contra hne
    have hpair : ({x₁, x₂} : Set α) ⊆ H₁.vertexSet ∩ H₂.vertexSet := by
      rintro y (rfl | rfl) <;> assumption
    have hfin : (H₁.vertexSet ∩ H₂.vertexSet).Finite := H₁.vertexSet_finite.subset inter_subset_left
    have h2 : 2 ≤ (H₁.vertexSet ∩ H₂.vertexSet).ncard := by
      rw [← ncard_pair hne]
      exact ncard_le_ncard hpair hfin
    omega
  rw [← hx₁_eq_x₂] at hx₂_sup
  have hnodup := hw_eq ▸ hp.support_nodup
  rw [SimpleGraph.Walk.support_append] at hnodup
  have hdisj := List.nodup_append.mp hnodup
  cases w₂ with
  | nil => exact hx₂_ne_z (hx₁_eq_x₂.symm.trans (List.mem_singleton.mp hx₂_sup))
  | cons hadj p' =>
    have hx₁_in_tail : x₁ ∈ p'.support := by
      rcases List.mem_cons.mp hx₂_sup with rfl | htail
      · exact False.elim (hx₂_ne_z hx₁_eq_x₂.symm)
      · exact htail
    exact hdisj.2.2 x₁ hx₁_sup x₁ hx₁_in_tail rfl

/-- Given a path `P : PathFromTo (H₁ ∪ H₂).skeleton S₁ S₂` with `S₁, S₂ ⊆ H₁.vertexSet`,
`Disjoint H₁.edgeSet H₂.edgeSet`, and `(H₁.vertexSet ∩ H₂.vertexSet).ncard ≤ 1`, `P` restricts
to a path in `H₁.skeleton` with the same vertex support. -/
private noncomputable def restrictPathFromToLeft {α : Type u} {β : Type v}
    {G H₁ H₂ : Hypergraph α β}
    (hH₁ : H₁ ≤ G) (hH₂ : H₂ ≤ G)
    (hcard : (H₁.vertexSet ∩ H₂.vertexSet).ncard ≤ 1)
    {S₁ S₂ : Set α} (hS₁ : S₁ ⊆ H₁.vertexSet) (hS₂ : S₂ ⊆ H₁.vertexSet)
    (P : PathFromTo (H₁ ∪ H₂).skeleton S₁ S₂) :
    {Q : PathFromTo H₁.skeleton S₁ S₂ //
      Q.first = P.first ∧ Q.last = P.last ∧
      ∀ z, z ∈ Q.walk.support ↔ z ∈ P.walk.support} := by
  classical
  have hsup : ∀ z ∈ P.walk.support, z ∈ H₁.vertexSet :=
    walk_in_left_of_ncard_inter_le_one hH₁ hH₂ hcard (hS₁ P.first_mem) (hS₂ P.last_mem)
      P.walk P.isPath
  have hadj : ∀ {x y : α}, x ∈ H₁.vertexSet → y ∈ H₁.vertexSet →
      (H₁ ∪ H₂).skeleton.Adj x y → H₁.skeleton.Adj x y := by
    rintro x y hx hy ⟨hne, e, hincx, hincy⟩
    have he₁_or_₂ : e ∈ H₁.edgeSet ∨ e ∈ H₂.edgeSet := by
      rcases hincx with h | h
      · exact Or.inl (H₁.edge_mem_of_inc h)
      · exact Or.inr (H₂.edge_mem_of_inc h)
    rcases he₁_or_₂ with he₁ | he₂
    · have hincxG : G.Inc e x := by
        rcases hincx with h | h
        · exact (inc_iff_of_le hH₁ (H₁.edge_mem_of_inc h)).mp h
        · exact (inc_iff_of_le hH₂ (H₂.edge_mem_of_inc h)).mp h
      have hincyG : G.Inc e y := by
        rcases hincy with h | h
        · exact (inc_iff_of_le hH₁ (H₁.edge_mem_of_inc h)).mp h
        · exact (inc_iff_of_le hH₂ (H₂.edge_mem_of_inc h)).mp h
      exact ⟨hne, e, (inc_iff_of_le hH₁ he₁).mpr hincxG, (inc_iff_of_le hH₁ he₁).mpr hincyG⟩
    · exfalso
      have hincxG : G.Inc e x := by
        rcases hincx with h | h
        · exact (inc_iff_of_le hH₁ (H₁.edge_mem_of_inc h)).mp h
        · exact (inc_iff_of_le hH₂ (H₂.edge_mem_of_inc h)).mp h
      have hincyG : G.Inc e y := by
        rcases hincy with h | h
        · exact (inc_iff_of_le hH₁ (H₁.edge_mem_of_inc h)).mp h
        · exact (inc_iff_of_le hH₂ (H₂.edge_mem_of_inc h)).mp h
      have hincx₂ : H₂.Inc e x := (inc_iff_of_le hH₂ he₂).mpr hincxG
      have hincy₂ : H₂.Inc e y := (inc_iff_of_le hH₂ he₂).mpr hincyG
      have hx_inter : x ∈ H₁.vertexSet ∩ H₂.vertexSet := ⟨hx, H₂.vertex_mem_of_inc hincx₂⟩
      have hy_inter : y ∈ H₁.vertexSet ∩ H₂.vertexSet := ⟨hy, H₂.vertex_mem_of_inc hincy₂⟩
      have hpair : ({x, y} : Set α) ⊆ H₁.vertexSet ∩ H₂.vertexSet := by
        rintro z (rfl | rfl) <;> assumption
      have hfin : (H₁.vertexSet ∩ H₂.vertexSet).Finite :=
          H₁.vertexSet_finite.subset inter_subset_left
      have h2 : 2 ≤ (H₁.vertexSet ∩ H₂.vertexSet).ncard := by
        rw [← ncard_pair hne]
        exact ncard_le_ncard hpair hfin
      omega
  have hwalk : ∀ {a b : α} (w : (H₁ ∪ H₂).skeleton.Walk a b),
      (∀ z ∈ w.support, z ∈ H₁.vertexSet) →
      {w' : H₁.skeleton.Walk a b // w'.support = w.support} := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons x y c hadj_xy p ih =>
      intro hmem
      have hx : x ∈ H₁.vertexSet := hmem x (SimpleGraph.Walk.start_mem_support _)
      have hy : y ∈ H₁.vertexSet :=
        hmem y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨p', hp'⟩ := ih fun z hz => hmem z (List.mem_cons_of_mem x hz)
      refine ⟨.cons (hadj hx hy hadj_xy) p', ?_⟩
      simp [hp']
  obtain ⟨w', hw'_sup⟩ := hwalk P.walk hsup
  have hp' : w'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hw'_sup]
    exact P.isPath.support_nodup
  refine ⟨⟨P.first, P.last, w', hp', P.first_mem, P.last_mem⟩, rfl, rfl, fun z => ?_⟩
  rw [hw'_sup]

/-- **Graph Minors XVII, (7.1)** (page 178):
"Let $\pi = (\Sigma, \Gamma, \alpha, \beta, \gamma)$ be a $\mathcal{T}$-central portrayal of a
hypergraph $G$. Let $\Delta \subseteq \Sigma$ be a disc with $bd(\Delta)$ $\Gamma$-normal and
$|bd(\Delta) \cap N(\Gamma)| \le 1$, such that $\alpha(\Delta)$ is small. Let $c' \in C(\Gamma)$
with $c' \subseteq \Sigma - \Delta$, chosen with $\tilde{c}' \cap bd(\Delta) \ne \emptyset$ if
possible. If $\tilde{c}' \cap bd(\Delta) \ne \emptyset$, let $\Gamma' = (U(\Gamma) \cap
\overline{\Sigma - \Delta}, N(\Gamma) \cap \overline{\Sigma - \Delta})$. If $\tilde{c}' \cap
bd(\Delta) = \emptyset$, let $\Gamma' = (U(\Gamma) - \Delta, N(\Gamma) - \Delta)$. Define
$$ \begin{aligned} \alpha'(c') &= \alpha(c') \cup \alpha(\Delta) \\ \alpha'(c) &= \alpha(c) \quad (c
\in C(\Gamma') - \{c'\}) \\ \gamma' &= \gamma \mid N(\Gamma'). \end{aligned} $$
Then $\pi' = (\Sigma, \Gamma', \alpha', \beta, \gamma')$ is a $\mathcal{T}$-central portrayal of
$G$ resembling $\pi$." -/
theorem theorem_7_1_proof {α : Type u} {β : Type v} {G : Hypergraph α β}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} {θ : ℕ}
    (h𝒯 : IsTangle G θ 𝒯) (π : Portrayal G) (hcentral : π.IsCentral 𝒯)
    {Δ : Set π.S} (hΔ : IsClosedDisc Δ) (hnorm : discBd Δ ∩ π.Γ.U ⊆ π.Γ.N)
    (hcard : (discBd Δ ∩ π.Γ.N).ncard ≤ 1)
    (hsmall : IsSmallWrt 𝒯 (π.areaGraph Δ))
    {c' : Set π.S} (hc' : c' ∈ π.Γ.C) (hc'_out : c' ⊆ Set.univ \ Δ)
    (hchoice : (∃ c ∈ π.Γ.C, c ⊆ Set.univ \ Δ ∧ (tilde c ∩ discBd Δ).Nonempty) →
      (tilde c' ∩ discBd Δ).Nonempty) :
    ∃ π' : Portrayal G,
      π'.S = π.S ∧
      π'.IsCentral 𝒯 ∧
      π'.Resembles π ∧
      ((¬ ((Δ \ discBd Δ) ∩ π.Γ.U).Nonempty) ∨ π'.IsTruer π) := by
  classical
  have hS : IsSurface π.S := π.isSurface
  have : T2Space π.S := hS.2.1
  obtain ⟨hopen, _, hbd_sub, _, _⟩ := isOpen_and_disjoint_bd_of_isClosedDisc hS hΔ
  obtain ⟨hdich, hbd_cells, hN_bd_cl⟩ := normal_disc_cell_dichotomy hS π.Γ hΔ hnorm
  set Γ' : Painting π.S := π.Γ.removeDisc hS Δ hΔ hnorm
  have hC' : Γ'.C = {c ∈ π.Γ.C | c ⊆ Set.univ \ Δ} :=
    π.Γ.removeDisc_C hS Δ hΔ hnorm
  have hN'_sub : Γ'.N ⊆ π.Γ.N \ (Δ \ discBd Δ) :=
    π.Γ.removeDisc_N_subset hS Δ hΔ hnorm
  have hN'_bd : Γ'.N ∩ bd π.S = π.Γ.N ∩ bd π.S :=
    π.Γ.removeDisc_N_inter_bd hS Δ hΔ hnorm
  have hc'_mem : c' ∈ Γ'.C := by
    rw [hC']
    exact ⟨hc', hc'_out⟩
  set I₁ : Set (Set π.S) := {c ∈ π.Γ.C | c ⊆ Δ}
  set I₂ : Set (Set π.S) := {c ∈ π.Γ.C | c ⊆ Set.univ \ Δ}
  have hpart : I₁ ∪ I₂ = π.Γ.C := by
    ext c
    simp only [I₁, I₂, mem_union, mem_sep_iff]
    refine ⟨fun h => h.elim And.left And.left, fun hc => ?_⟩
    rcases hdich c hc with h | h
    · exact Or.inl ⟨hc, h.trans sdiff_subset⟩
    · exact Or.inr ⟨hc, h⟩
  have hdisj_I : Disjoint I₁ I₂ := by
    refine Set.disjoint_left.mpr fun c ⟨hc, hc₁⟩ ⟨_, hc₂⟩ => ?_
    obtain ⟨x, hxc⟩ := π.Γ.cell_nonempty hc
    exact (hc₂ hxc).2 (hc₁ hxc)
  have hI₁_eq : π.areaGraph Δ = π.cellsUnion I₁ := by
    have h1 : π.areaGraph Δ ≤ G := hsmall.le_G h𝒯
    have h2 : π.cellsUnion I₁ ≤ G := π.cellsUnion_le I₁
    apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq h1 h2
    · ext v; simp [Portrayal.areaGraph, Portrayal.cellsUnion, I₁]
    · ext e; simp [Portrayal.areaGraph, Portrayal.cellsUnion, I₁]
  have hI₁_le : π.areaGraph Δ ≤ G := hsmall.le_G h𝒯
  -- Key separation property from (2.1): any vertex in `V(α(Δ)) ∩ ⋃_{c ∈ I₂} V(α(c))`
  -- lies in `γ(tilde c' ∩ discBd Δ ∩ domγ) ⊆ V(α(c'))`
  have hinter_sub : (π.areaGraph Δ).vertexSet ∩ (π.cellsUnion I₂).vertexSet ⊆
      π.nodeVertex '' (tilde c' ∩ discBd Δ ∩ π.domγ) := by
    have hv_inter := theorem_2_1_claim_3 π hpart hdisj_I
    intro v hv
    have hv' : v ∈ (π.cellsUnion I₁ ∩ π.cellsUnion I₂).vertexSet := by
      change v ∈ (π.cellsUnion I₁).vertexSet ∩ (π.cellsUnion I₂).vertexSet
      rwa [← hI₁_eq]
    rcases hv_inter hv' with ⟨n, ⟨⟨hX₁, hX₂⟩, hdom⟩, rfl⟩ | hY
    · rw [mem_iUnion₂] at hX₁ hX₂
      rcases hX₁ with ⟨c₁, hc₁, hnc₁⟩
      rcases hX₂ with ⟨c₂, hc₂, hnc₂⟩
      have hcl_Δ : closure Δ = Δ := (isClosed_of_isClosedDisc hΔ).closure_eq
      have hnΔ : n ∈ Δ := hcl_Δ ▸ closure_mono hc₁.2 hnc₁.1
      have hcl := (closure_cell_inter_disc_of_subset_compl hS π.Γ hΔ hnorm hc₂.1 hc₂.2).2
      have hnbdΔ : n ∈ discBd Δ := by
        have : n ∈ closure c₂ ∩ Δ := ⟨hnc₂.1, hnΔ⟩
        rw [hcl] at this
        exact this.2
      have hex_touch : ∃ c ∈ π.Γ.C, c ⊆ Set.univ \ Δ ∧ (tilde c ∩ discBd Δ).Nonempty :=
        ⟨c₂, hc₂.1, hc₂.2, n, hnc₂, hnbdΔ⟩
      obtain ⟨n', hn'_t, hn'_bd⟩ := hchoice hex_touch
      have hn_eq : n = n' := by
        by_contra hne
        have hpair : ({n, n'} : Set π.S) ⊆ discBd Δ ∩ π.Γ.N := by
          rintro z (rfl | rfl)
          · exact ⟨hnbdΔ, π.domγ_subset hdom⟩
          · exact ⟨hn'_bd, π.Γ.tilde_subset_N hc' hn'_t⟩
        have hfin : (discBd Δ ∩ π.Γ.N).Finite := π.Γ.finite_N.subset inter_subset_right
        have h2 : 2 ≤ (discBd Δ ∩ π.Γ.N).ncard := by
          rw [← ncard_pair hne]
          exact ncard_le_ncard hpair hfin
        omega
      subst hn_eq
      exact ⟨n, ⟨⟨hn'_t, hnbdΔ⟩, hdom⟩, rfl⟩
    · exfalso
      rw [mem_iUnion₂] at hY
      rcases hY with ⟨n, ⟨hY₁, _⟩, _⟩
      rw [mem_iUnion₂] at hY₁
      rcases hY₁ with ⟨c₁, ⟨hc₁, hbd₁⟩, _⟩
      exact Set.disjoint_left.mp hdisj_I hc₁ ⟨hc₁.1, hbd_cells c₁ hc₁.1 hbd₁⟩
  have hinter_sub_c' : (π.areaGraph Δ).vertexSet ∩ (π.cellsUnion I₂).vertexSet ⊆
      (π.cellGraph c').vertexSet := by
    intro v hv
    rcases hinter_sub hv with ⟨n, ⟨⟨hnt, _⟩, hdom⟩, rfl⟩
    exact π.p2 c' hc' n ⟨hnt, hdom⟩
  have htilde_sub_N' : ∀ c ∈ Γ'.C, tilde c ⊆ Γ'.N :=
    fun c hc => Γ'.tilde_subset_N hc
  -- Define `π'`
  let cellG : Set π.S → Hypergraph α β := fun c =>
    if c = c' then π.cellGraph c' ∪ π.areaGraph Δ else π.cellGraph c
  let π' : Portrayal G :=
    { S := π.S
      isSurface := π.isSurface
      connected := π.connected
      Γ := Γ'
      cellGraph := cellG
      borderSet := π.borderSet
      domγ := π.domγ ∩ Γ'.N
      nodeVertex := π.nodeVertex
      cellGraph_le := fun c hc => by
        rw [hC'] at hc
        dsimp only [cellG]
        split_ifs with hcc'
        · exact union_le (π.cellGraph_le c' hc') hI₁_le
        · exact π.cellGraph_le c hc.1
      borderSet_subset := fun n hn => π.borderSet_subset n (hN'_bd ▸ hn)
      domγ_subset := fun _ hn => hn.2
      nodeVertex_mem := fun n hn => π.nodeVertex_mem n hn.1
      nodeVertex_injOn := π.nodeVertex_injOn.mono inter_subset_left
      p1_vertex := fun v hv => by
        rcases π.p1_vertex v hv with ⟨c, hc, hvc⟩
        rcases hdich c hc with hc_in | hc_out
        · refine ⟨c', hc'_mem, ?_⟩
          change v ∈ (if c' = c' then π.cellGraph c' ∪ π.areaGraph Δ else π.cellGraph c').vertexSet
          simp only [↓reduceIte]
          right
          exact mem_iUnion₂.mpr ⟨c, ⟨⟨hc, hc_in.trans sdiff_subset⟩, hc⟩, hvc⟩
        · refine ⟨c, hC'.symm ▸ ⟨hc, hc_out⟩, ?_⟩
          dsimp only [cellG]
          split_ifs with hcc'
          · rw [← hcc']; exact Or.inl hvc
          · exact hvc
      p1_edge := fun e he => by
        rcases π.p1_edge e he with ⟨c, hc, hec⟩
        rcases hdich c hc with hc_in | hc_out
        · refine ⟨c', hc'_mem, ?_⟩
          change e ∈ (if c' = c' then π.cellGraph c' ∪ π.areaGraph Δ else π.cellGraph c').edgeSet
          simp only [↓reduceIte]
          right
          exact mem_iUnion₂.mpr ⟨c, ⟨⟨hc, hc_in.trans sdiff_subset⟩, hc⟩, hec⟩
        · refine ⟨c, hC'.symm ▸ ⟨hc, hc_out⟩, ?_⟩
          dsimp only [cellG]
          split_ifs with hcc'
          · rw [← hcc']; exact Or.inl hec
          · exact hec
      p1_disjoint := fun c₁ hc₁ c₂ hc₂ hne => by
        rw [hC'] at hc₁ hc₂
        dsimp only [cellG]
        split_ifs with h1 h2 h2
        · exact False.elim (hne (h1.trans h2.symm))
        · rw [← h1]
          refine Disjoint.union_left (π.p1_disjoint c₁ hc₁.1 c₂ hc₂.1 hne) ?_
          rw [Set.disjoint_left]
          intro e he₁ he₂
          rcases mem_iUnion₂.mp he₁ with ⟨c₀, hc₀, hec₀⟩
          have hc₀_ne : c₀ ≠ c₂ := fun h =>
            Set.disjoint_left.mp hdisj_I hc₀.1 (h ▸ hc₂)
          exact Set.disjoint_left.mp (π.p1_disjoint c₀ hc₀.2 c₂ hc₂.1 hc₀_ne) hec₀ he₂
        · rw [← h2]
          refine Disjoint.union_right (π.p1_disjoint c₁ hc₁.1 c₂ hc₂.1 hne) ?_
          rw [Set.disjoint_left]
          intro e he₁ he₂
          rcases mem_iUnion₂.mp he₂ with ⟨c₀, hc₀, hec₀⟩
          have hc₁_ne : c₁ ≠ c₀ := fun h =>
            Set.disjoint_left.mp hdisj_I hc₀.1 (h ▸ hc₁)
          exact Set.disjoint_left.mp (π.p1_disjoint c₁ hc₁.1 c₀ hc₀.2 hc₁_ne) he₁ hec₀
        · exact π.p1_disjoint c₁ hc₁.1 c₂ hc₂.1 hne
      p2 := fun c hc n hn => by
        rw [hC'] at hc
        have hvm : π.nodeVertex n ∈ (π.cellGraph c).vertexSet :=
          π.p2 c hc.1 n ⟨hn.1, hn.2.1⟩
        dsimp only [cellG]
        split_ifs with hcc'
        · rw [← hcc']; exact Or.inl hvm
        · exact hvm
      p3_notMem := fun n hn => π.p3_notMem n ⟨hn.1.1, hn.2⟩
      p3_subset := fun c hc hbd n hnt v hv => by
        rw [hC'] at hc
        have hvm := π.p3_subset c hc.1 hbd n hnt hv
        dsimp only [cellG]
        split_ifs with hcc'
        · rw [← hcc']; exact Or.inl hvm
        · exact hvm
      p4_disjoint := fun Θ₁ hΘ₁ Θ₂ hΘ₂ hne n₁ hn₁ n₂ hn₂ =>
        π.p4_disjoint Θ₁ hΘ₁ Θ₂ hΘ₂ hne n₁ ⟨(hN'_sub hn₁.1).1, hn₁.2⟩ n₂ ⟨(hN'_sub hn₂.1).1, hn₂.2⟩
      p4_notMem := fun Θ hΘ n₁ hn₁ n₂ hn₂ hnot =>
        π.p4_notMem Θ hΘ n₁ ⟨(hN'_sub hn₁.1).1, hn₁.2⟩ n₂ hn₂.1 hnot
      p5 := fun c hc hbd v hv hex => by
        rw [hC'] at hc
        rcases hex with ⟨d, hd, hne, hvd⟩
        rw [hC'] at hd
        have hvc : v ∈ (π.cellGraph c).vertexSet := by
          dsimp only [cellG] at hv hvd
          split_ifs at hv with hcc'
          · rcases hv with hvc' | hvΔ
            · rwa [hcc']
            · have hvd_d : v ∈ (π.cellGraph d).vertexSet := by
                split_ifs at hvd with hdc'
                · exact False.elim (hne (hdc'.trans hcc'.symm))
                · exact hvd
              rw [hcc']
              exact hinter_sub_c' ⟨hvΔ, mem_iUnion₂.mpr ⟨d, ⟨hd, hd.1⟩, hvd_d⟩⟩
          · exact hv
        have hvd' : ∃ d' ∈ π.Γ.C, d' ≠ c ∧ v ∈ (π.cellGraph d').vertexSet := by
          dsimp only [cellG] at hvd
          split_ifs at hvd with hdc'
          · rcases hvd with hvc' | hvΔ
            · exact ⟨d, hd.1, hne, hdc'.symm ▸ hvc'⟩
            · exact ⟨d, hd.1, hne, hdc'.symm ▸ hinter_sub_c'
                  ⟨hvΔ, mem_iUnion₂.mpr ⟨c, ⟨hc, hc.1⟩, hvc⟩⟩⟩
          · exact ⟨d, hd.1, hne, hvd⟩
        obtain ⟨n, ⟨hnt, hndom⟩, rfl⟩ := π.p5 c hc.1 hbd v hvc hvd'
        exact ⟨n, ⟨hnt, hndom, htilde_sub_N' c (hC'.symm ▸ hc) hnt⟩, rfl⟩
      p6 := fun c hc hbd v hv hex => by
        rw [hC'] at hc
        rcases hex with ⟨d, hd, hne, hvd⟩
        rw [hC'] at hd
        have hvc : v ∈ (π.cellGraph c).vertexSet := by
          dsimp only [cellG] at hv hvd
          split_ifs at hv with hcc'
          · rcases hv with hvc' | hvΔ
            · rwa [hcc']
            · have hvd_d : v ∈ (π.cellGraph d).vertexSet := by
                split_ifs at hvd with hdc'
                · exact False.elim (hne (hdc'.trans hcc'.symm))
                · exact hvd
              rw [hcc']
              exact hinter_sub_c' ⟨hvΔ, mem_iUnion₂.mpr ⟨d, ⟨hd, hd.1⟩, hvd_d⟩⟩
          · exact hv
        have hvd' : ∃ d' ∈ π.Γ.C, d' ≠ c ∧ v ∈ (π.cellGraph d').vertexSet := by
          dsimp only [cellG] at hvd
          split_ifs at hvd with hdc'
          · rcases hvd with hvc' | hvΔ
            · exact ⟨d, hd.1, hne, hdc'.symm ▸ hvc'⟩
            · exact ⟨d, hd.1, hne, hdc'.symm ▸ hinter_sub_c'
                  ⟨hvΔ, mem_iUnion₂.mpr ⟨c, ⟨hc, hc.1⟩, hvc⟩⟩⟩
          · exact ⟨d, hd.1, hne, hvd⟩
        obtain ⟨n, hnt, hmem | ⟨hndom, rfl⟩⟩ := π.p6 c hc.1 hbd v hvc hvd'
        · exact ⟨n, hnt, Or.inl hmem⟩
        · exact ⟨n, hnt, Or.inr ⟨⟨hndom, htilde_sub_N' c (hC'.symm ▸ hc) hnt⟩, rfl⟩⟩
      p7 := fun Θ hΘ n₁ hn₁ n₂ hn₂ n₃ hn₃ n₄ hn₄ hord v hv₁ hv₃ => by
        have hv₁' : v ∈ π.borderPlus n₁ := by
          rcases hv₁ with h | ⟨h, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h.1, rfl⟩
        have hv₃' : v ∈ π.borderPlus n₃ := by
          rcases hv₃ with h | ⟨h, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h.1, rfl⟩
        rcases π.p7 Θ hΘ n₁ ⟨(hN'_sub hn₁.1).1, hn₁.2⟩ n₂ ⟨(hN'_sub hn₂.1).1, hn₂.2⟩
          n₃ ⟨(hN'_sub hn₃.1).1, hn₃.2⟩ n₄ ⟨(hN'_sub hn₄.1).1, hn₄.2⟩ hord v hv₁' hv₃' with
          (h2 | ⟨h2, rfl⟩) | (h4 | ⟨h4, rfl⟩)
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr ⟨⟨h2, hn₂.1⟩, rfl⟩)
        · exact Or.inr (Or.inl h4)
        · exact Or.inr (Or.inr ⟨⟨h4, hn₄.1⟩, rfl⟩) }
  -- Check that `π'` is `𝒯`-central
  have hcentral' : π'.IsCentral 𝒯 := by
    intro c hc
    change IsSmallWrt 𝒯 (cellG c)
    rw [hC'] at hc
    dsimp only [cellG]
    split_ifs with hcc'
    · obtain ⟨B₁, hB₁⟩ := hcentral c' hc'
      have hord_B₁ : separationOrder (π.cellGraph c') B₁ < θ := h𝒯.order_lt hB₁
      have hatt_sub : attachments G (π.cellGraph c' ∪ π.areaGraph Δ) ⊆
          (π.cellGraph c').vertexSet ∩ B₁.vertexSet := by
        rintro v ⟨hv_union, e, ⟨heG, he_not⟩, hinc⟩
        rcases π.p1_edge e heG with ⟨d, hd, hed⟩
        have hd_I₂ : d ∈ I₂ ∧ d ≠ c' := by
          rcases hdich d hd with hd_in | hd_out
          · exfalso
            apply he_not
            right
            exact mem_iUnion₂.mpr ⟨d, ⟨⟨hd, hd_in.trans sdiff_subset⟩, hd⟩, hed⟩
          · refine ⟨⟨hd, hd_out⟩, fun h => he_not (Or.inl (h ▸ hed))⟩
        have hvd : v ∈ (π.cellGraph d).vertexSet :=
          (π.cellGraph d).vertex_mem_of_inc ((inc_iff_of_le (π.cellGraph_le d hd) hed).mpr hinc)
        have hvc' : v ∈ (π.cellGraph c').vertexSet := by
          rcases hv_union with hvc' | hvΔ
          · exact hvc'
          · exact hinter_sub_c' ⟨hvΔ, mem_iUnion₂.mpr ⟨d, ⟨hd_I₂.1, hd_I₂.1.1⟩, hvd⟩⟩
        have he_not_c' : e ∉ (π.cellGraph c').edgeSet := fun h => he_not (Or.inl h)
        have hsep₁ := h𝒯.isSeparation hB₁
        have heB₁ : e ∈ B₁.edgeSet := by
          have h_union : e ∈ (π.cellGraph c' ∪ B₁).edgeSet := by
            rw [hsep₁.union_eq]; exact heG
          exact h_union.resolve_left he_not_c'
        exact ⟨hvc', B₁.vertex_mem_of_inc ((inc_iff_of_le hsep₁.right_le heB₁).mpr hinc)⟩
      have hfin_B₁ : ((π.cellGraph c').vertexSet ∩ B₁.vertexSet).Finite :=
        (π.cellGraph c').vertexSet_finite.subset inter_subset_left
      have hatt_lt : (attachments G (π.cellGraph c' ∪ π.areaGraph Δ)).ncard < θ :=
        lt_of_le_of_lt (ncard_le_ncard hatt_sub hfin_B₁) hord_B₁
      exact IsSmallWrt.union h𝒯 (hcentral c' hc') hsmall hatt_lt
    · exact hcentral c hc.1
  -- Check that `π'` has the same warp as `π` at every cuff `Θ`
  have hborderPlus_eq : ∀ n ∈ π.Γ.N ∩ bd π.S, π'.borderPlus n = π.borderPlus n := by
    intro n hn
    have hn' : n ∈ Γ'.N := (hN'_bd.symm ▸ hn).1
    ext v
    simp only [Portrayal.borderPlus, π', mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => h.elim Or.inl (fun ⟨⟨h1, _⟩, h2⟩ => Or.inr ⟨h1, h2⟩),
      fun h => h.elim Or.inl (fun ⟨h1, h2⟩ => Or.inr ⟨⟨h1, hn'⟩, h2⟩)⟩
  have hwarp_eq : ∀ Θ ∈ cuffs π.S, π'.warpAt Θ = π.warpAt Θ := by
    intro Θ hΘ
    have hΘ_sub : Θ ⊆ bd π.S := by
      rcases hΘ with ⟨x, _, rfl⟩
      exact connectedComponentIn_subset _ _
    have hcell_iff : ∀ (c : Set π.S) (q : ℕ), c ∈ Γ'.C → (c ∩ Θ).Nonempty →
        (π'.CellWarpLE c q ↔ π.CellWarpLE c q) := by
      intro c q hc hne_Θ
      rw [hC'] at hc
      have hbd_c : (c ∩ bd π.S).Nonempty := hne_Θ.mono (inter_subset_inter_right c hΘ_sub)
      have htilde_bd : tilde c ⊆ π.Γ.N ∩ bd π.S := by
        obtain ⟨_, _, _, htilde_sub, _⟩ := π.Γ.border_cell_subset_cuff hc.1 hΘ hne_Θ
        exact htilde_sub.trans (inter_subset_inter_right _ hΘ_sub)
      change (∀ n₁ ∈ tilde c, ∀ n₂ ∈ tilde c, n₁ ≠ n₂ →
        (π.borderSet n₁).ncard ≤ q ∧ (π.borderSet n₂).ncard ≤ q ∧
        ((π'.borderPlus n₁).ncard = q + 1 → (π'.borderPlus n₂).ncard = q + 1 →
          Portrayal.LinkagePairs (cellG c).skeleton (π'.borderPlus n₁) (π'.borderPlus n₂) (q + 1)
            (π.nodeVertex n₁) (π.nodeVertex n₂))) ↔
        π.CellWarpLE c q
      dsimp only [cellG]
      split_ifs with hcc'
      · rw [hcc'] at hc hbd_c htilde_bd ⊢
        have hcard_inter : ((π.cellGraph c').vertexSet ∩ (π.areaGraph Δ).vertexSet).ncard ≤ 1 := by
          have hsub_img : (π.cellGraph c').vertexSet ∩ (π.areaGraph Δ).vertexSet ⊆
              π.nodeVertex '' (discBd Δ ∩ π.Γ.N) := by
            intro v ⟨hvc', hvΔ⟩
            have hv_inter : v ∈ (π.areaGraph Δ).vertexSet ∩ (π.cellsUnion I₂).vertexSet :=
              ⟨hvΔ, mem_iUnion₂.mpr ⟨c', ⟨hc, hc.1⟩, hvc'⟩⟩
            rcases hinter_sub hv_inter with ⟨n, ⟨⟨_, hnbd⟩, hdom⟩, rfl⟩
            exact ⟨n, ⟨hnbd, π.domγ_subset hdom⟩, rfl⟩
          have hfin_N : (discBd Δ ∩ π.Γ.N).Finite := π.Γ.finite_N.subset inter_subset_right
          calc ((π.cellGraph c').vertexSet ∩ (π.areaGraph Δ).vertexSet).ncard
            _ ≤ (π.nodeVertex '' (discBd Δ ∩ π.Γ.N)).ncard :=
              ncard_le_ncard hsub_img (hfin_N.image _)
            _ ≤ (discBd Δ ∩ π.Γ.N).ncard := ncard_image_le hfin_N
            _ ≤ 1 := hcard
        constructor
        · intro h n₁ hn₁ n₂ hn₂ hne
          obtain ⟨h1, h2, h3⟩ := h n₁ hn₁ n₂ hn₂ hne
          refine ⟨h1, h2, fun hb₁ hb₂ P hP => ?_⟩
          have hb₁' : (π'.borderPlus n₁).ncard = q + 1 := by
            rwa [hborderPlus_eq n₁ (htilde_bd hn₁)]
          have hb₂' : (π'.borderPlus n₂).ncard = q + 1 := by
            rwa [hborderPlus_eq n₂ (htilde_bd hn₂)]
          have hskel_le : (π.cellGraph c').skeleton ≤
              (π.cellGraph c' ∪ π.areaGraph Δ).skeleton :=
            fun x y ⟨hne, e, hx, hy⟩ => ⟨hne, e, Or.inl hx, Or.inl hy⟩
          let P' : Fin (q + 1) →
              PathFromTo (π.cellGraph c' ∪ π.areaGraph Δ).skeleton
                (π'.borderPlus n₁) (π'.borderPlus n₂) := fun i =>
            { first := (P i).first
              last := (P i).last
              walk := (P i).walk.map (SimpleGraph.Hom.ofLE hskel_le)
              isPath := by
                simpa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map] using
                  (P i).isPath.support_nodup
              first_mem := by rw [hborderPlus_eq n₁ (htilde_bd hn₁)]; exact (P i).first_mem
              last_mem := by rw [hborderPlus_eq n₂ (htilde_bd hn₂)]; exact (P i).last_mem }
          have hP' : Pairwise fun i j =>
              Disjoint {z | z ∈ (P' i).walk.support} {z | z ∈ (P' j).walk.support} := by
            intro i j hij
            simpa [P', SimpleGraph.Walk.support_map] using hP hij
          exact h3 hb₁' hb₂' P' hP'
        · intro h n₁ hn₁ n₂ hn₂ hne
          obtain ⟨h1, h2, h3⟩ := h n₁ hn₁ n₂ hn₂ hne
          refine ⟨h1, h2, fun hb₁' hb₂' P hP => ?_⟩
          have hb₁ : (π.borderPlus n₁).ncard = q + 1 := by
            rwa [← hborderPlus_eq n₁ (htilde_bd hn₁)]
          have hb₂ : (π.borderPlus n₂).ncard = q + 1 := by
            rwa [← hborderPlus_eq n₂ (htilde_bd hn₂)]
          have hS₁ : π'.borderPlus n₁ ⊆ (π.cellGraph c').vertexSet := by
            rw [hborderPlus_eq n₁ (htilde_bd hn₁)]
            exact π.borderPlus_subset_cellGraph hc' hbd_c hn₁
          have hS₂ : π'.borderPlus n₂ ⊆ (π.cellGraph c').vertexSet := by
            rw [hborderPlus_eq n₂ (htilde_bd hn₂)]
            exact π.borderPlus_subset_cellGraph hc' hbd_c hn₂
          let Q : Fin (q + 1) →
              PathFromTo (π.cellGraph c').skeleton (π.borderPlus n₁) (π.borderPlus n₂) := fun i =>
            let R := (restrictPathFromToLeft (π.cellGraph_le c' hc') hI₁_le hcard_inter
              hS₁ hS₂ (P i)).val
            { first := R.first
              last := R.last
              walk := R.walk
              isPath := R.isPath
              first_mem := by rw [← hborderPlus_eq n₁ (htilde_bd hn₁)]; exact R.first_mem
              last_mem := by rw [← hborderPlus_eq n₂ (htilde_bd hn₂)]; exact R.last_mem }
          have hQ : Pairwise fun i j =>
              Disjoint {z | z ∈ (Q i).walk.support} {z | z ∈ (Q j).walk.support} := by
            intro i j hij
            have hsup_i := (restrictPathFromToLeft (π.cellGraph_le c' hc') hI₁_le hcard_inter
              hS₁ hS₂ (P i)).property.2.2
            have hsup_j := (restrictPathFromToLeft (π.cellGraph_le c' hc') hI₁_le hcard_inter
              hS₁ hS₂ (P j)).property.2.2
            refine Set.disjoint_left.mpr fun z hzi hzj => ?_
            exact Set.disjoint_left.mp (hP hij) ((hsup_i z).mp hzi) ((hsup_j z).mp hzj)
          obtain ⟨i, hi3, hi4⟩ := h3 hb₁ hb₂ Q hQ
          have hfi := (restrictPathFromToLeft (π.cellGraph_le c' hc') hI₁_le hcard_inter
            hS₁ hS₂ (P i)).property.1
          have hli := (restrictPathFromToLeft (π.cellGraph_le c' hc') hI₁_le hcard_inter
            hS₁ hS₂ (P i)).property.2.1
          exact ⟨i, hfi.symm.trans hi3, hli.symm.trans hi4⟩
      · constructor
        · intro h n₁ hn₁ n₂ hn₂ hne
          obtain ⟨h1, h2, h3⟩ := h n₁ hn₁ n₂ hn₂ hne
          refine ⟨h1, h2, fun hb₁ hb₂ P hP => ?_⟩
          have hb₁' : (π'.borderPlus n₁).ncard = q + 1 := by
            rwa [hborderPlus_eq n₁ (htilde_bd hn₁)]
          have hb₂' : (π'.borderPlus n₂).ncard = q + 1 := by
            rwa [hborderPlus_eq n₂ (htilde_bd hn₂)]
          let P' : Fin (q + 1) →
              PathFromTo (π.cellGraph c).skeleton (π'.borderPlus n₁) (π'.borderPlus n₂) := fun i =>
            { first := (P i).first
              last := (P i).last
              walk := (P i).walk
              isPath := (P i).isPath
              first_mem := by rw [hborderPlus_eq n₁ (htilde_bd hn₁)]; exact (P i).first_mem
              last_mem := by rw [hborderPlus_eq n₂ (htilde_bd hn₂)]; exact (P i).last_mem }
          exact h3 hb₁' hb₂' P' hP
        · intro h n₁ hn₁ n₂ hn₂ hne
          obtain ⟨h1, h2, h3⟩ := h n₁ hn₁ n₂ hn₂ hne
          refine ⟨h1, h2, fun hb₁' hb₂' P hP => ?_⟩
          have hb₁ : (π.borderPlus n₁).ncard = q + 1 := by
            rwa [← hborderPlus_eq n₁ (htilde_bd hn₁)]
          have hb₂ : (π.borderPlus n₂).ncard = q + 1 := by
            rwa [← hborderPlus_eq n₂ (htilde_bd hn₂)]
          let P' : Fin (q + 1) →
              PathFromTo (π.cellGraph c).skeleton (π.borderPlus n₁) (π.borderPlus n₂) := fun i =>
            { first := (P i).first
              last := (P i).last
              walk := (P i).walk
              isPath := (P i).isPath
              first_mem := by rw [← hborderPlus_eq n₁ (htilde_bd hn₁)]; exact (P i).first_mem
              last_mem := by rw [← hborderPlus_eq n₂ (htilde_bd hn₂)]; exact (P i).last_mem }
          exact h3 hb₁ hb₂ P' hP
    have hcellWarp_eq : ∀ c ∈ Γ'.C, (c ∩ Θ).Nonempty → π'.cellWarp c = π.cellWarp c := by
      intro c hc hne_Θ
      change sInf {q : ℕ | π'.CellWarpLE c q} = sInf {q : ℕ | π.CellWarpLE c q}
      congr 1
      ext q
      exact hcell_iff c q hc hne_Θ
    have hset_eq : {p : ℕ | ∃ c ∈ Γ'.C, (c ∩ Θ).Nonempty ∧ p = π'.cellWarp c} =
        {p : ℕ | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ p = π.cellWarp c} := by
      ext p
      constructor
      · rintro ⟨c, hc, hne_Θ, rfl⟩
        exact ⟨c, (hC' ▸ hc).1, hne_Θ, hcellWarp_eq c hc hne_Θ⟩
      · rintro ⟨c, hc, hne_Θ, rfl⟩
        have hbd_c : (c ∩ bd π.S).Nonempty := hne_Θ.mono (inter_subset_inter_right c hΘ_sub)
        have hc' : c ∈ Γ'.C := by
          rw [hC']
          exact ⟨hc, hbd_cells c hc hbd_c⟩
        exact ⟨c, hc', hne_Θ, (hcellWarp_eq c hc' hne_Θ).symm⟩
    change sSup {p : ℕ | ∃ c ∈ Γ'.C, (c ∩ Θ).Nonempty ∧ p = π'.cellWarp c} =
      sSup {p : ℕ | ∃ c ∈ π.Γ.C, (c ∩ Θ).Nonempty ∧ p = π.cellWarp c}
    rw [hset_eq]
  have hresembles : π'.Resembles π := by
    refine ⟨Homeomorph.refl π.S, fun Θ hΘ => ?_⟩
    have himg : (Homeomorph.refl π.S : π.S → π.S) '' Θ = Θ := image_id Θ
    rw [himg]
    exact hwarp_eq Θ hΘ
  -- Check trueness when `((Δ \ discBd Δ) ∩ π.Γ.U).Nonempty`
  refine ⟨π', rfl, hcentral', hresembles, ?_⟩
  by_cases hne_U : ((Δ \ discBd Δ) ∩ π.Γ.U).Nonempty
  · right
    by_cases hI₁_ne : I₁.Nonempty
    · have hsub_τ : ∀ j : Fin 4,
          {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - j.val} ⊆
          {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - j.val} := by
        intro j c hc
        rw [hC'] at hc
        exact ⟨hc.1.1, hc.2⟩
      have hex_nat : ∃ k : ℕ, k < 4 ∧ ∃ c ∈ I₁, (tilde c).ncard = 3 - k := by
        rcases hI₁_ne with ⟨c, hc⟩
        have hle3 : (tilde c).ncard ≤ 3 := π.Γ.ncard_tilde_cell_le hc.1
        exact ⟨3 - (tilde c).ncard, by omega, c, hc, by omega⟩
      let k₀ := Nat.find hex_nat
      have hk₀_lt : k₀ < 4 := (Nat.find_spec hex_nat).1
      obtain ⟨c₀, hc₀, hc₀_card⟩ := (Nat.find_spec hex_nat).2
      refine ⟨⟨k₀, by omega⟩, fun i hi => ?_, ?_⟩
      · have hi_lt : i.val < k₀ := hi
        have hnot : ¬ (i.val < 4 ∧ ∃ c ∈ I₁, (tilde c).ncard = 3 - i.val) :=
            Nat.find_min hex_nat hi_lt
        have hno_c : ¬ ∃ c ∈ I₁, (tilde c).ncard = 3 - i.val := fun h => hnot ⟨by omega, h⟩
        have hset_eq : {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - i.val} =
            {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - i.val} := by
          refine Subset.antisymm (hsub_τ ⟨i.val, by omega⟩) ?_
          rintro c ⟨hc, hint, hcard_c⟩
          rw [hC']
          rcases hdich c hc with hc_in | hc_out
          · exact False.elim (hno_c ⟨c, ⟨hc, hc_in.trans sdiff_subset⟩, hcard_c⟩)
          · exact ⟨⟨hc, hc_out⟩, hint, hcard_c⟩
        have hi4 : i.val < 4 := by omega
        simp only [Portrayal.truth, π', hi4, ↓reduceIte, hset_eq]
      · have hc₀_int : ¬ (c₀ ∩ bd π.S).Nonempty := fun hbd =>
          Set.disjoint_left.mp hdisj_I hc₀ ⟨hc₀.1, hbd_cells c₀ hc₀.1 hbd⟩
        have hc₀_in_old : c₀ ∈ {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀} :=
          ⟨hc₀.1, hc₀_int, hc₀_card⟩
        have hc₀_not_new : c₀ ∉ {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀} :=
            by
          rw [hC']
          intro h
          exact Set.disjoint_left.mp hdisj_I hc₀ h.1
        have hssub : {c ∈ Γ'.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀} ⊂
            {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀} :=
          ⟨hsub_τ ⟨k₀, hk₀_lt⟩, fun h => hc₀_not_new (h hc₀_in_old)⟩
        have hfin_old : {c ∈ π.Γ.C | ¬ (c ∩ bd π.S).Nonempty ∧ (tilde c).ncard = 3 - k₀}.Finite :=
          π.Γ.finite_cells.subset fun _ h => h.1
        have hlt_ncard := ncard_lt_ncard hssub hfin_old
        simp only [Portrayal.truth, π', hk₀_lt, ↓reduceIte]
        exact hlt_ncard
    · have hC_same : Γ'.C = π.Γ.C := by
        rw [hC']
        refine Subset.antisymm (fun _ h => h.1) fun c hc => ⟨hc, ?_⟩
        rcases hdich c hc with hc_in | hc_out
        · exfalso; exact hI₁_ne ⟨c, hc, hc_in.trans sdiff_subset⟩
        · exact hc_out
      rcases hne_U with ⟨n₀, hn₀_open, hn₀_U⟩
      have hn₀_N : n₀ ∈ π.Γ.N := by
        by_contra hn₀_notN
        have : n₀ ∈ ⋃₀ π.Γ.C := by rw [π.Γ.sUnion_cells]; exact ⟨hn₀_U, hn₀_notN⟩
        rcases this with ⟨c, hc, hnc⟩
        have hc_out : c ⊆ Set.univ \ Δ := by
          have : c ∈ Γ'.C := hC_same.symm ▸ hc
          rw [hC'] at this
          exact this.2
        exact (hc_out hnc).2 hn₀_open.1
      have hn₀_not_bd : n₀ ∉ bd π.S := fun h => hn₀_open.2 (hbd_sub ⟨hn₀_open.1, h⟩)
      have hn₀_not_N' : n₀ ∉ Γ'.N := fun h => (hN'_sub h).2 hn₀_open
      refine ⟨⟨4, by decide⟩, fun i hi => ?_, ?_⟩
      · have hi4 : i.val < 4 := hi
        simp only [Portrayal.truth, π', hi4, ↓reduceIte, hC_same]
      · have hssub : Γ'.N \ bd π.S ⊂ π.Γ.N \ bd π.S :=
          ⟨sdiff_le_sdiff_right (hN'_sub.trans sdiff_subset),
            fun h => hn₀_not_N' (h ⟨hn₀_N, hn₀_not_bd⟩).1⟩
        simp only [Portrayal.truth, π']
        exact ncard_lt_ncard hssub (π.Γ.finite_N.subset sdiff_subset)
  · exact Or.inl hne_U

end Theorem71

/-! ## 3. Replacing a Normal Disc with at Most Three Boundary Nodes ((7.2), Page 178) -/

section Theorem72

variable {S : Type} [TopologicalSpace S]

/-- For a closed disc $\Delta \subseteq S$ in a Hausdorff space $S$ and any subset
$F \subseteq \operatorname{discBd} \Delta$, the difference $\Delta \setminus F$ is nonempty,
path-connected, and has closure $\overline{\Delta \setminus F} = \Delta$. -/
theorem isClosedDisc_sdiff_subset_discBd [T2Space S] {Δ F : Set S}
    (hΔ : IsClosedDisc Δ) (hF : F ⊆ discBd Δ) :
    (Δ \ F).Nonempty ∧ IsPathConnected (Δ \ F) ∧ closure (Δ \ F) = Δ := by
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  have hball_sub : g '' ball 0 1 ⊆ Δ \ F := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨c.gm (ball_subset_closedBall hz), fun hxF => ?_⟩
    exact Set.disjoint_left.mp c.union_ball.2 ⟨z, hz, rfl⟩ (hF hxF)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hx₀ : g 0 ∈ Δ \ F := hball_sub ⟨0, h0_mem, rfl⟩
  have hpc : IsPathConnected (Δ \ F) := by
    refine ⟨g 0, hx₀, fun {y} hy => ?_⟩
    let z : ℂ := h y
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := c.hm hy.1
    have hgz : g z = y := c.gh hy.1
    let φ : unitInterval → ℂ := fun t => (t : ℝ) • z
    have hφ_cont : Continuous φ := continuous_subtypeVal.smul continuous_const
    have hφ_mem : ∀ t : unitInterval, φ t ∈ closedBall (0 : ℂ) 1 := by
      intro t
      rw [mem_closedBall_zero_iff] at hz_cb ⊢
      change ‖(t : ℝ) • z‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg t.property.1]
      calc (t : ℝ) * ‖z‖ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hz_cb t.property.1
        _ ≤ 1 := by linarith [t.property.2]
    let γ : Path (g 0) y :=
      { toFun := g ∘ φ
        continuous_toFun := c.gc.comp_continuous hφ_cont hφ_mem
        source' := by change g ((0 : ℝ) • z) = g 0; simp
        target' := by change g ((1 : ℝ) • z) = y; simp [hgz] }
    refine ⟨γ, fun t => ?_⟩
    by_cases ht1 : (t : ℝ) = 1
    · have : γ t = y := by
        change g ((t : ℝ) • z) = y
        rw [ht1, one_smul, hgz]
      rw [this]
      exact hy
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
      have hφ_ball : φ t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        rw [mem_closedBall_zero_iff] at hz_cb
        change ‖(t : ℝ) • z‖ < 1
        rw [norm_smul, Real.norm_of_nonneg t.property.1]
        calc (t : ℝ) * ‖z‖ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hz_cb t.property.1
          _ < 1 := by linarith
      exact hball_sub ⟨φ t, hφ_ball, rfl⟩
  have hcl : closure (Δ \ F) = Δ := by
    refine Subset.antisymm (closure_minimal sdiff_subset hΔ.isCompact.isClosed) ?_
    intro x hx
    have hzx : h x ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact c.hm hx
    have hgc_cl : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact c.gc
    have hg_cl : g (h x) ∈ closure (g '' ball 0 1) :=
      hgc_cl.image_closure ⟨h x, hzx, rfl⟩
    rw [c.gh hx] at hg_cl
    exact closure_mono hball_sub hg_cl
  exact ⟨⟨g 0, hx₀⟩, hpc, hcl⟩

end Theorem72
end PaperLib.GraphMinor.GM17
end
