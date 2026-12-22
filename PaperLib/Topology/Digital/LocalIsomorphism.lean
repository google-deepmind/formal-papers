/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Topology.Digital.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Digital Isomorphisms, Radius-$r$ Local Isomorphisms, and Cycle Wrapping

Reusable Layer-3 theory of digital isomorphisms (`SimpleGraph.IsDigitalIso`), radius-`r` local
digital isomorphisms (`SimpleGraph.IsRadiusLocalDigitalIso`), local ($L$-)isomorphisms
(`SimpleGraph.IsLocalDigitalIso`), radius-`2` local isomorphisms
(`SimpleGraph.IsRadiusTwoLocalDigitalIso`), separated local-sheet strong coverings, simple closed
curves (`SimpleGraph.IsSimpleClosedCurve`), cycle wrapping maps (`SimpleGraph.intCycleWrapMap`,
`SimpleGraph.cycleWrapMap`), and strict non-reversibility witnesses for the local isomorphism
hierarchy.

## Main declarations

* **Digital isomorphisms**: `SimpleGraph.IsDigitalIso`, `SimpleGraph.isDigitalIso_def`,
  `SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff`,
  `SimpleGraph.Digital.isDigitalIso_iff_exists_iso`,
  `SimpleGraph.Digital.isDigitalIso_of_iso`, `SimpleGraph.Digital.isDigitalIso_id`,
  `SimpleGraph.Digital.IsDigitalIso.comp`,
  `SimpleGraph.Digital.IsDigitalIso.digitalContinuous`, `SimpleGraph.Digital.IsDigitalIso.adj_iff`,
  `SimpleGraph.Digital.IsDigitalIso.edist_eq`,
  `SimpleGraph.Digital.IsDigitalIso.image_digitalNeighborhood`.
* **Radius-`r` local isomorphisms & separated local sheets**: `SimpleGraph.IsRadiusLocalDigitalIso`,
  `SimpleGraph.isRadiusLocalDigitalIso_def`, `SimpleGraph.isRadiusLocalDigitalIso_iff`,
  `SimpleGraph.IsLocalDigitalIso`, `SimpleGraph.IsRadiusTwoLocalDigitalIso`,
  `SimpleGraph.isRadiusLocalDigitalIso_iff_induce`, `SimpleGraph.isRadiusLocalDigitalIso_zero`,
  `SimpleGraph.isRadiusLocalDigitalIso_id`, `SimpleGraph.IsRadiusLocalDigitalIso.comp`,
  `SimpleGraph.Digital.IsDigitalIso.isRadiusLocalDigitalIso`,
  `SimpleGraph.IsRadiusLocalDigitalIso.anti_radius`,
  `SimpleGraph.IsRadiusLocalDigitalIso.isLocalDigitalIso`,
  `SimpleGraph.IsRadiusTwoLocalDigitalIso.isLocalDigitalIso`,
  `SimpleGraph.IsLocalDigitalIso.digitalContinuous`,
  `SimpleGraph.IsLocalDigitalIso.preimage_digitalNeighborhood_one`,
  `SimpleGraph.IsLocalDigitalIso.four_le_edist_of_ne_of_apply_eq`,
  `SimpleGraph.IsLocalDigitalIso.disjoint_digitalNeighborhood_one`,
  `SimpleGraph.IsLocalDigitalIso.not_adj_of_mem_digitalNeighborhood_one`,
  `SimpleGraph.IsLocalDigitalIso.isStrongCovering_of_surjective`,
  `SimpleGraph.IsLocalDigitalIso.surjective`, `SimpleGraph.IsLocalDigitalIso.isStrongCovering`.
* **Simple closed curves & cycle wrapping maps**: `SimpleGraph.IsSimpleClosedCurve`,
  `SimpleGraph.isSimpleClosedCurve_def`, `SimpleGraph.isSimpleClosedCurve_iff`,
  `SimpleGraph.injective_of_cycleGraph_adj_iff`, `SimpleGraph.IsSimpleClosedCurve.isoCycleGraph`,
  `SimpleGraph.IsSimpleClosedCurve.preconnected`, `SimpleGraph.IsSimpleClosedCurve.connected`,
  `SimpleGraph.intCycleWrapMap`, `SimpleGraph.intCycleWrapMap_def`,
  `SimpleGraph.val_intCycleWrapMap`, `SimpleGraph.intCast_val_intCycleWrapMap`,
  `SimpleGraph.intCycleWrapMap_surjective`,
  `SimpleGraph.isRadiusLocalDigitalIso_intCycleWrapMap`,
  `SimpleGraph.not_isRadiusLocalDigitalIso_intCycleWrapMap_of_lt`,
  `SimpleGraph.isRadiusLocalDigitalIso_intCycleWrapMap_iff`,
  `SimpleGraph.isLocalDigitalIso_intCycleWrapMap`,
  `SimpleGraph.isRadiusTwoLocalDigitalIso_intCycleWrapMap`,
  `SimpleGraph.not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_four`,
  `SimpleGraph.not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_five`,
  `SimpleGraph.isRadiusLocalDigitalIso_intCycleWrapMap_two_mul_add_four`,
  `SimpleGraph.not_isDigitalIso_intCycleWrapMap`,
  `SimpleGraph.not_isRadiusLocalDigitalIso_intCycleWrapMap_two_mul_add_two`,
  `SimpleGraph.cycleWrapMap`, `SimpleGraph.cycleWrapMap_def`, `SimpleGraph.cycleWrapMap_apply`,
  `SimpleGraph.cycleWrapMap_surjective`, `SimpleGraph.isRadiusLocalDigitalIso_cycleWrapMap`,
  `SimpleGraph.not_isRadiusLocalDigitalIso_cycleWrapMap_of_lt`,
  `SimpleGraph.isRadiusLocalDigitalIso_cycleWrapMap_iff`,
  `SimpleGraph.isLocalDigitalIso_cycleWrapMap`,
  `SimpleGraph.isRadiusTwoLocalDigitalIso_cycleWrapMap`,
  `SimpleGraph.isStrongCovering_cycleWrapMap`,
  `SimpleGraph.not_isRadiusTwoLocalDigitalIso_cycleWrapMap_four`,
  `SimpleGraph.not_isRadiusTwoLocalDigitalIso_cycleWrapMap_five`.
* **Witnesses**: `SimpleGraph.exists_digitalContinuous_not_isLocalDigitalIso`,
  `SimpleGraph.exists_isStrongCovering_not_isLocalDigitalIso`,
  `SimpleGraph.exists_isLocalDigitalIso_not_isRadiusTwoLocalDigitalIso`,
  `SimpleGraph.exists_isRadiusTwoLocalDigitalIso_not_isDigitalIso`,
  `SimpleGraph.exists_isLocalDigitalIso_not_surjective`,
  `SimpleGraph.exists_not_injective_cycleGraph_four_adj_iff`,
  `SimpleGraph.isSimpleClosedCurve_cycleGraph_id`.

## References

* Sang-Eon Han, *Digital $k$-continuity, digital $k$-isomorphism, local $k$-isomorphism, radius
  $2$-local $k$-isomorphism, and digital $k$-homotopy*, arXiv:2309.02960 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W U : Type*}

/-! ### 1. Digital Isomorphisms -/

section LocalDigitalIso
/-- A map `h : V → W` is a **radius-`r` local digital isomorphism** from `G₁` to `G₂` if for
every vertex `x : V`, `h` restricts to a bijection from `G₁.digitalNeighborhood x r` onto
`G₂.digitalNeighborhood (h x) r` that preserves and reflects graph adjacency. -/
def IsRadiusLocalDigitalIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (r : ℕ) (h : V → W) : Prop :=
  ∀ x : V, Set.BijOn h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r) ∧
    ∀ ⦃u v : V⦄, u ∈ G₁.digitalNeighborhood x r → v ∈ G₁.digitalNeighborhood x r →
      (G₂.Adj (h u) (h v) ↔ G₁.Adj u v)

/-- Definitional expansion of `SimpleGraph.IsRadiusLocalDigitalIso`. -/
lemma isRadiusLocalDigitalIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (r : ℕ)
    (h : V → W) :
    G₁.IsRadiusLocalDigitalIso G₂ r h =
      (∀ x : V, Set.BijOn h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r) ∧
        ∀ ⦃u v : V⦄, u ∈ G₁.digitalNeighborhood x r → v ∈ G₁.digitalNeighborhood x r →
          (G₂.Adj (h u) (h v) ↔ G₁.Adj u v)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsRadiusLocalDigitalIso`. -/
@[simp, grind =]
lemma isRadiusLocalDigitalIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {r : ℕ}
    {h : V → W} :
    G₁.IsRadiusLocalDigitalIso G₂ r h ↔
      ∀ x : V, Set.BijOn h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r) ∧
        ∀ ⦃u v : V⦄, u ∈ G₁.digitalNeighborhood x r → v ∈ G₁.digitalNeighborhood x r →
          (G₂.Adj (h u) (h v) ↔ G₁.Adj u v) :=
  Iff.rfl

/-- A **local digital isomorphism** (or `$L$-isomorphism`) is a radius-`1` local digital
isomorphism. -/
abbrev IsLocalDigitalIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) : Prop :=
  G₁.IsRadiusLocalDigitalIso G₂ 1 h

/-- A **radius-`2` local digital isomorphism** is the specialization `r = 2` of
`SimpleGraph.IsRadiusLocalDigitalIso`. -/
abbrev IsRadiusTwoLocalDigitalIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) : Prop :=
  G₁.IsRadiusLocalDigitalIso G₂ 2 h

/-- Induced-subgraph formulation of `SimpleGraph.IsRadiusLocalDigitalIso`: `h` is a radius-`r`
local digital isomorphism if and only if for every `x : V`, `h` maps `G₁.digitalNeighborhood x r`
into `G₂.digitalNeighborhood (h x) r` and its restriction is a digital isomorphism between the
induced subgraphs. -/
theorem isRadiusLocalDigitalIso_iff_induce {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {r : ℕ}
    {h : V → W} :
    G₁.IsRadiusLocalDigitalIso G₂ r h ↔
      ∀ x : V, ∃ hm : Set.MapsTo h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r),
        PaperLib.SimpleGraph.Digital.IsDigitalIso (G₁.induce (G₁.digitalNeighborhood x r))
          (G₂.induce (G₂.digitalNeighborhood (h x) r))
          (hm.restrict h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r)) := by
  constructor
  · intro hh x
    obtain ⟨hbij, hadj⟩ := hh x
    refine ⟨hbij.mapsTo,
      PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext (hbij.injOn hu hv (congrArg Subtype.val huv))
    · rintro ⟨w, hw⟩; obtain ⟨u, hu, huw⟩ := hbij.surjOn hw; exact ⟨⟨u, hu⟩, Subtype.ext huw⟩
    · exact fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hadj hu hv).symm
  · intro hh x
    obtain ⟨hm, hiso⟩ := hh x
    obtain ⟨hbij, hadj⟩ :=
      PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hiso
    refine ⟨⟨hm, ?_, ?_⟩, fun u v hu hv ↦ (hadj ⟨u, hu⟩ ⟨v, hv⟩).symm⟩
    · intro u hu v hv huv
      exact congrArg Subtype.val (hbij.injective (Subtype.ext (by exact huv) :
        hm.restrict h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r) ⟨u, hu⟩ =
          hm.restrict h (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (h x) r) ⟨v, hv⟩))
    · intro w hw
      obtain ⟨⟨u, hu⟩, hwu⟩ := hbij.surjective ⟨w, hw⟩
      exact ⟨u, hu, congrArg Subtype.val hwu⟩

/-- Every function between simple graphs is vacuously a radius-`0` local digital isomorphism. -/
lemma isRadiusLocalDigitalIso_zero (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (h : V → W) :
    G₁.IsRadiusLocalDigitalIso G₂ 0 h := by
  intro x
  refine ⟨?_, fun {u v} hu hv ↦ ?_⟩
  · rw [digitalNeighborhood_zero, digitalNeighborhood_zero]; exact Set.bijOn_singleton.mpr rfl
  · rw [digitalNeighborhood_zero, Set.mem_singleton_iff] at hu hv; subst hu; subst hv; simp

/-- The identity map is a radius-`r` local digital isomorphism for every `r`. -/
lemma isRadiusLocalDigitalIso_id (G : SimpleGraph V) (r : ℕ) :
    G.IsRadiusLocalDigitalIso G r id :=
  fun _ ↦ ⟨Set.bijOn_id _, fun {_ _} _ _ ↦ Iff.rfl⟩

/-- Composition of radius-`r` local digital isomorphisms is a radius-`r` local digital
isomorphism. -/
theorem IsRadiusLocalDigitalIso.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} {r : ℕ} {g : W → U} {f : V → W}
    (hg : G₂.IsRadiusLocalDigitalIso G₃ r g) (hf : G₁.IsRadiusLocalDigitalIso G₂ r f) :
    G₁.IsRadiusLocalDigitalIso G₃ r (g ∘ f) := by
  intro x
  obtain ⟨hbij1, hadj1⟩ := hf x
  obtain ⟨hbij2, hadj2⟩ := hg (f x)
  exact ⟨hbij2.comp hbij1, fun {u v} hu hv ↦
    (hadj2 (hbij1.mapsTo hu) (hbij1.mapsTo hv)).trans (hadj1 hu hv)⟩

/-- Every global digital isomorphism is a radius-`r` local digital isomorphism for every `r`. -/
theorem Digital.IsDigitalIso.isRadiusLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hh : PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h) (r : ℕ) :
    G₁.IsRadiusLocalDigitalIso G₂ r h := by
  obtain ⟨hbij, hadj⟩ :=
    PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff.mp hh
  intro x
  refine ⟨⟨hh.digitalContinuous.mapsTo_digitalNeighborhood x r, hbij.injective.injOn, ?_⟩,
    fun {u v} _ _ ↦ (hadj u v).symm⟩
  rw [← hh.image_digitalNeighborhood x r]
  exact Set.surjOn_image h _

/-- Radius monotonicity: every radius-`r₁` local digital isomorphism is a radius-`r₀` local
digital isomorphism for `r₀ ≤ r₁`. -/
theorem IsRadiusLocalDigitalIso.anti_radius {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {r₀ r₁ : ℕ} {h : V → W} (hr : r₀ ≤ r₁) (hh : G₁.IsRadiusLocalDigitalIso G₂ r₁ h) :
    G₁.IsRadiusLocalDigitalIso G₂ r₀ h := by
  intro x
  obtain ⟨hm, hiso⟩ := isRadiusLocalDigitalIso_iff_induce.mp hh x
  let S₁ := G₁.digitalNeighborhood x r₁
  let S₂ := G₂.digitalNeighborhood (h x) r₁
  let x₁ : S₁ := ⟨x, G₁.self_mem_digitalNeighborhood x r₁⟩
  have himg := hiso.image_digitalNeighborhood x₁ r₀
  have hx₂ : hm.restrict h S₁ S₂ x₁ = ⟨h x, G₂.self_mem_digitalNeighborhood (h x) r₁⟩ := rfl
  rw [hx₂, digitalNeighborhood_induce_eq hr, digitalNeighborhood_induce_eq hr] at himg
  have hmono₁ : G₁.digitalNeighborhood x r₀ ⊆ S₁ := G₁.digitalNeighborhood_mono hr
  have hmono₂ : G₂.digitalNeighborhood (h x) r₀ ⊆ S₂ := G₂.digitalNeighborhood_mono hr
  refine ⟨⟨fun u hu ↦ ?_, (hh x).1.injOn.mono hmono₁, fun w hw ↦ ?_⟩,
    fun {u v} hu hv ↦ (hh x).2 (hmono₁ hu) (hmono₁ hv)⟩
  · have hu' : (⟨u, hmono₁ hu⟩ : S₁) ∈ Subtype.val ⁻¹' G₁.digitalNeighborhood x r₀ := hu
    have hu'' := Set.mem_image_of_mem (hm.restrict h S₁ S₂) hu'
    rw [himg] at hu''
    exact hu''
  · have hw' : (⟨w, hmono₂ hw⟩ : S₂) ∈ Subtype.val ⁻¹' G₂.digitalNeighborhood (h x) r₀ := hw
    rw [← himg] at hw'
    rcases hw' with ⟨⟨u, _⟩, hu, hwu⟩
    exact ⟨u, hu, congrArg Subtype.val hwu⟩

/-- Every radius-`r` local digital isomorphism with `1 ≤ r` is a local digital isomorphism. -/
theorem IsRadiusLocalDigitalIso.isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {r : ℕ} {h : V → W} (hr : 1 ≤ r) (hh : G₁.IsRadiusLocalDigitalIso G₂ r h) :
    G₁.IsLocalDigitalIso G₂ h :=
  hh.anti_radius hr

/-- Every radius-`2` local digital isomorphism is a local digital isomorphism. -/
theorem IsRadiusTwoLocalDigitalIso.isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hh : G₁.IsRadiusTwoLocalDigitalIso G₂ h) :
    G₁.IsLocalDigitalIso G₂ h :=
  hh.anti_radius (by decide)

/-- Every local digital isomorphism is digitally continuous. -/
theorem IsLocalDigitalIso.digitalContinuous {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ h) :
    G₁.DigitalContinuous G₂ h :=
  digitalContinuous_iff_image_digitalNeighborhood_one.mpr fun x ↦ (hh x).1.mapsTo.image_subset

/-- Local-sheet preimage identity: under a local digital isomorphism `h`, the preimage of a unit
neighborhood `G₂.digitalNeighborhood b 1` is the union of unit neighborhoods around all points in
the fibre `h ⁻¹' {b}`. -/
theorem IsLocalDigitalIso.preimage_digitalNeighborhood_one {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) (b : W) :
    h ⁻¹' G₂.digitalNeighborhood b 1 = ⋃ e ∈ h ⁻¹' {b}, G₁.digitalNeighborhood e 1 := by
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  constructor
  · intro hz
    have hbz : b ∈ G₂.digitalNeighborhood (h z) 1 := by
      rw [mem_digitalNeighborhood_iff_edist] at hz ⊢
      rwa [edist_comm]
    obtain ⟨e, hez, heb⟩ := (hh z).1.surjOn hbz
    refine ⟨e, heb, ?_⟩
    rw [mem_digitalNeighborhood_iff_edist] at hez ⊢
    rwa [edist_comm]
  · rintro ⟨e, rfl, hz⟩
    exact hh.digitalContinuous.mapsTo_digitalNeighborhood e 1 hz

private lemma mem_digitalNeighborhood_one_of_adj {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) : y ∈ G.digitalNeighborhood x 1 := by
  rw [digitalNeighborhood_one]
  exact Set.mem_insert_of_mem x h

/-- Separated local-sheet distance condition: distinct points in the same fibre of a local
digital isomorphism lie at graph extended distance at least `4` in the domain. -/
theorem IsLocalDigitalIso.four_le_edist_of_ne_of_apply_eq {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) {e₁ e₂ : V}
    (hne : e₁ ≠ e₂) (heq : h e₁ = h e₂) :
    4 ≤ G₁.edist e₁ e₂ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
  have hw_lt : w.length < 4 := by rw [← Nat.cast_lt (α := ℕ∞), hw]; exact hlt
  cases w with
  | nil => exact hne rfl
  | @cons _ u _ h0 w1 =>
    cases w1 with
    | nil =>
      exact hne ((hh e₁).1.injOn (G₁.self_mem_digitalNeighborhood e₁ 1)
        (mem_digitalNeighborhood_one_of_adj h0) heq)
    | @cons _ v _ h1 w2 =>
      cases w2 with
      | nil =>
        exact hne ((hh u).1.injOn (mem_digitalNeighborhood_one_of_adj h0.symm)
          (mem_digitalNeighborhood_one_of_adj h1) heq)
      | @cons _ z _ h2 w3 =>
        cases w3 with
        | nil =>
          have hu₁ := mem_digitalNeighborhood_one_of_adj h0
          have hv₂ := mem_digitalNeighborhood_one_of_adj h2.symm
          have he₂v := mem_digitalNeighborhood_one_of_adj h2
          have hv₁ := mem_digitalNeighborhood_one_of_adj h1
          have hadj_hv : G₂.Adj (h e₁) (h v) := by
            rw [heq]
            exact ((hh e₂).2 (G₁.self_mem_digitalNeighborhood e₂ 1) hv₂).mpr h2.symm
          have hadj_uv : G₂.Adj (h u) (h v) :=
            ((hh u).2 (G₁.self_mem_digitalNeighborhood u 1) hv₁).mpr h1
          obtain ⟨v', hv'₁, hv'eq⟩ := (hh e₁).1.surjOn (mem_digitalNeighborhood_one_of_adj hadj_hv)
          have hadj_uv' : G₁.Adj u v' := ((hh e₁).2 hu₁ hv'₁).mp (hv'eq.symm ▸ hadj_uv)
          have hveq : v' = v :=
            (hh u).1.injOn (mem_digitalNeighborhood_one_of_adj hadj_uv') hv₁ hv'eq
          have he₁v : e₁ ∈ G₁.digitalNeighborhood v 1 := by
            have hv_mem₁ : v ∈ G₁.digitalNeighborhood e₁ 1 := hveq ▸ hv'₁
            rw [mem_digitalNeighborhood_iff_edist] at hv_mem₁ ⊢
            rwa [edist_comm]
          exact hne ((hh v).1.injOn he₁v he₂v heq)
        | cons _ _ =>
          simp only [Walk.length_cons] at hw_lt
          omega

/-- Unit digital neighborhoods around distinct points in the same fibre of a local digital
isomorphism are disjoint. -/
theorem IsLocalDigitalIso.disjoint_digitalNeighborhood_one {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) {e₁ e₂ : V}
    (hne : e₁ ≠ e₂) (heq : h e₁ = h e₂) :
    Disjoint (G₁.digitalNeighborhood e₁ 1) (G₁.digitalNeighborhood e₂ 1) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_digitalNeighborhood_iff_edist] at hu₁ hu₂
  have hle : G₁.edist e₁ e₂ ≤ 2 :=
    G₁.edist_triangle.trans (add_le_add hu₁ (edist_comm.trans_le hu₂) |>.trans_eq (by norm_num))
  exact absurd ((hh.four_le_edist_of_ne_of_apply_eq hne heq).trans hle) (by decide)

/-- No edge of `G₁` joins a vertex in `G₁.digitalNeighborhood e₁ 1` to a vertex in
`G₁.digitalNeighborhood e₂ 1` when `e₁ ≠ e₂` lie in the same fibre of a local digital
isomorphism. -/
theorem IsLocalDigitalIso.not_adj_of_mem_digitalNeighborhood_one {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) {e₁ e₂ u v : V}
    (hne : e₁ ≠ e₂) (heq : h e₁ = h e₂)
    (hu : u ∈ G₁.digitalNeighborhood e₁ 1) (hv : v ∈ G₁.digitalNeighborhood e₂ 1) :
    ¬ G₁.Adj u v := by
  intro huv
  rw [mem_digitalNeighborhood_iff_edist] at hu hv
  have hle : G₁.edist e₁ e₂ ≤ 3 :=
    G₁.edist_triangle.trans <| (add_le_add hu (G₁.edist_triangle.trans <|
      add_le_add (edist_eq_one_iff_adj.mpr huv).le (edist_comm.trans_le hv))).trans_eq
        (by norm_num)
  exact absurd ((hh.four_le_edist_of_ne_of_apply_eq hne heq).trans hle) (by decide)

private lemma isStrongCovering_of_isLocalDigitalIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) :
    PaperLib.SimpleGraph.IsStrongCovering G₁ G₂ h := by
  rw [PaperLib.SimpleGraph.isStrongCovering_iff]
  refine ⟨fun x y hxy ↦
      ((hh x).2 (G₁.self_mem_digitalNeighborhood x 1)
        (mem_digitalNeighborhood_one_of_adj hxy)).mpr hxy,
    fun x u hxu ↦ ?_⟩
  obtain ⟨y, hy, hyu⟩ := (hh x).1.surjOn (mem_digitalNeighborhood_one_of_adj hxu)
  have hadj : G₁.Adj x y := by
    rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hy
    rcases hy with rfl | hadj
    · exact False.elim (hxu.ne hyu)
    · exact hadj
  exact ⟨y, ⟨hadj, hyu⟩, fun y' ⟨hy', hy'u⟩ ↦
    (hh x).1.injOn (mem_digitalNeighborhood_one_of_adj hy') hy (hy'u.trans hyu.symm)⟩

/-- Every surjective local digital isomorphism is a strong covering map in the sense of
`PaperLib.SimpleGraph.IsStrongCovering`. (In fact, `PaperLib.SimpleGraph.IsStrongCovering` holds
from local unit-ball bijectivity alone; surjectivity additionally ensures global coverage of
`W`.) -/
theorem IsLocalDigitalIso.isStrongCovering_of_surjective {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hh : G₁.IsLocalDigitalIso G₂ h) :
    Function.Surjective h → PaperLib.SimpleGraph.IsStrongCovering G₁ G₂ h :=
  fun _ ↦ isStrongCovering_of_isLocalDigitalIso hh

/-- Every local digital isomorphism from a nonempty graph into a connected graph is surjective. -/
theorem IsLocalDigitalIso.surjective {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ h) [Nonempty V] (hG₂ : G₂.Connected) :
    Function.Surjective h :=
  (isStrongCovering_of_isLocalDigitalIso hh).isWeakCovering.surjective hG₂

/-- Every local digital isomorphism from a nonempty graph into a connected graph is a surjective
strong covering map (`PaperLib.SimpleGraph.IsStrongCovering`). -/
theorem IsLocalDigitalIso.isStrongCovering {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {h : V → W}
    (hh : G₁.IsLocalDigitalIso G₂ h) [Nonempty V] (hG₂ : G₂.Connected) :
    PaperLib.SimpleGraph.IsStrongCovering G₁ G₂ h :=
  hh.isStrongCovering_of_surjective (hh.surjective hG₂)

end LocalDigitalIso

/-! ### 3. Simple Closed Curves and Cycle Wrapping Maps -/

section SimpleClosedCurve

/-- A **simple closed curve** of length `l` in `G` is an injective `l`-tuple `s : Fin l → V`
with `4 ≤ l` whose induced adjacency matches `cycleGraph l`. -/
def IsSimpleClosedCurve (G : SimpleGraph V) (l : ℕ) (s : Fin l → V) : Prop :=
  4 ≤ l ∧ Function.Injective s ∧ ∀ i j : Fin l, G.Adj (s i) (s j) ↔ (cycleGraph l).Adj i j

/-- Definitional expansion of `SimpleGraph.IsSimpleClosedCurve`. -/
lemma isSimpleClosedCurve_def (G : SimpleGraph V) (l : ℕ) (s : Fin l → V) :
    G.IsSimpleClosedCurve l s =
      (4 ≤ l ∧ Function.Injective s ∧
        ∀ i j : Fin l, G.Adj (s i) (s j) ↔ (cycleGraph l).Adj i j) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSimpleClosedCurve`. -/
@[simp, grind =]
lemma isSimpleClosedCurve_iff {G : SimpleGraph V} {l : ℕ} {s : Fin l → V} :
    G.IsSimpleClosedCurve l s ↔
      4 ≤ l ∧ Function.Injective s ∧
        ∀ i j : Fin l, G.Adj (s i) (s j) ↔ (cycleGraph l).Adj i j :=
  Iff.rfl

/-- For `l ≥ 5`, preserving and reflecting `cycleGraph l` adjacency automatically forces
injectivity of `s : Fin l → V`. -/
theorem injective_of_cycleGraph_adj_iff {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hl : 5 ≤ l) (hadj : ∀ i j : Fin l, G.Adj (s i) (s j) ↔ (cycleGraph l).Adj i j) :
    Function.Injective s := by
  have hnz : NeZero l := ⟨by omega⟩
  intro i j hij
  by_contra hne
  have hj_succ : (cycleGraph l).Adj j (i + 1) := by
    rw [← hadj j (i + 1), ← hij, hadj i (i + 1)]
    exact TauCeti.cycleGraph_adj_add_one (by omega) i
  have hj_eq : j = i + 1 + 1 :=
    (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj_succ).elim
      (fun h ↦ False.elim (hne (add_right_cancel h))) id
  have hpred : i - 1 + 1 = i := sub_add_cancel i 1
  have hi_pred : (cycleGraph l).Adj (i - 1) i := by
    have := TauCeti.cycleGraph_adj_add_one (by omega) (i - 1); rwa [hpred] at this
  have hj_pred : (cycleGraph l).Adj (i - 1) (i + 1 + 1) := by
    rw [← hadj (i - 1) (i + 1 + 1), ← hj_eq, ← hij, hadj (i - 1) i]; exact hi_pred
  have h1val : (1 : Fin l).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj_pred with h | h
  · rw [hpred] at h
    have hzero : (1 : Fin l) + 1 = 0 :=
      add_left_cancel (a := i) (by rw [← add_assoc, add_zero]; exact h)
    have hval := congrArg Fin.val hzero
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hzero : (1 : Fin l) + 1 + 1 + 1 = 0 :=
      add_left_cancel (a := i) (by rw [← add_assoc, ← add_assoc, ← add_assoc, add_zero, ← h, hpred])
    have hval := congrArg Fin.val hzero
    rw [Fin.val_add, Fin.val_add, Fin.val_add, h1val, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < l), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < l),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- The graph isomorphism `G.induce (Set.range s) ≃g cycleGraph l` induced by a simple closed
curve `s : Fin l → V`. -/
noncomputable def IsSimpleClosedCurve.isoCycleGraph {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) : G.induce (Set.range s) ≃g cycleGraph l :=
  Iso.symm
    { toEquiv := Equiv.ofInjective s hs.2.1
      map_rel_iff' := fun {i j} ↦ hs.2.2 i j }

/-- Evaluating `hs.isoCycleGraph.symm` on `i : Fin l` yields `s i` in `Set.range s`. -/
@[simp]
lemma IsSimpleClosedCurve.isoCycleGraph_symm_apply {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) (i : Fin l) :
    (hs.isoCycleGraph.symm i).val = s i :=
  rfl

/-- Evaluating `hs.isoCycleGraph` on `⟨s i, hi⟩` recovers `i`. -/
lemma IsSimpleClosedCurve.isoCycleGraph_apply_self {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) (i : Fin l) (hi : s i ∈ Set.range s) :
    hs.isoCycleGraph ⟨s i, hi⟩ = i :=
  (Equiv.ofInjective s hs.2.1).symm_apply_apply i

/-- Every simple closed curve induces a preconnected subgraph. -/
theorem IsSimpleClosedCurve.preconnected {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) : (G.induce (Set.range s)).Preconnected := by
  intro a b
  obtain ⟨w⟩ := preconnected_cycleGraph (hs.isoCycleGraph a) (hs.isoCycleGraph b)
  exact ⟨(w.map hs.isoCycleGraph.symm.toHom).copy
    (hs.isoCycleGraph.symm_apply_apply a) (hs.isoCycleGraph.symm_apply_apply b)⟩

/-- Every simple closed curve induces a connected subgraph. -/
theorem IsSimpleClosedCurve.connected {G : SimpleGraph V} {l : ℕ} {s : Fin l → V}
    (hs : G.IsSimpleClosedCurve l s) : (G.induce (Set.range s)).Connected :=
  { preconnected := hs.preconnected
    nonempty := ⟨⟨s ⟨0, by have := hs.1; omega⟩, ⟨0, by have := hs.1; omega⟩, rfl⟩⟩ }

/-- Standard wrapping map `t ↦ t mod l` from `ℤ` into `Fin l`. -/
def intCycleWrapMap (l : ℕ) [NeZero l] (t : ℤ) : Fin l :=
  ⟨(t % l).natAbs, by
    have hl : (0 : ℤ) < l := Nat.cast_pos.mpr (NeZero.pos l)
    have hnonneg : 0 ≤ t % l := Int.emod_nonneg t hl.ne'
    have hlt : t % l < l := Int.emod_lt_of_pos t hl
    omega⟩

/-- Definitional expansion of `SimpleGraph.intCycleWrapMap`. -/
lemma intCycleWrapMap_def (l : ℕ) [NeZero l] (t : ℤ) :
    (intCycleWrapMap l t).val = (t % l).natAbs :=
  rfl

/-- Value of `SimpleGraph.intCycleWrapMap l t` in `ℕ`. -/
@[simp, grind =]
lemma val_intCycleWrapMap (l : ℕ) [NeZero l] (t : ℤ) :
    (intCycleWrapMap l t).val = (t % l).natAbs :=
  rfl

/-- Integer value of `SimpleGraph.intCycleWrapMap l t` equals `t % l`. -/
lemma intCast_val_intCycleWrapMap (l : ℕ) [NeZero l] (t : ℤ) :
    ((intCycleWrapMap l t).val : ℤ) = t % l := by
  have hl : (0 : ℤ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hnonneg : 0 ≤ t % l := Int.emod_nonneg t hl.ne'
  rw [val_intCycleWrapMap]
  omega

/-- `intCycleWrapMap l 0 = 0`. -/
@[simp]
lemma intCycleWrapMap_zero (l : ℕ) [NeZero l] : intCycleWrapMap l 0 = 0 := by
  ext
  simp

/-- `intCycleWrapMap l 1 = 1`. -/
@[simp]
lemma intCycleWrapMap_one (l : ℕ) [NeZero l] : intCycleWrapMap l 1 = 1 := by
  ext
  rw [val_intCycleWrapMap, Fin.val_one']
  rcases eq_or_ne l 1 with rfl | hl1
  · simp
  · have hl2 : 2 ≤ l := by have := NeZero.pos l; omega
    have h1 : (1 : ℤ) % (l : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1, Int.natAbs_one, Nat.mod_eq_of_lt hl2]

/-- `intCycleWrapMap l` preserves addition. -/
lemma intCycleWrapMap_add (l : ℕ) [NeZero l] (a b : ℤ) :
    intCycleWrapMap l (a + b) = intCycleWrapMap l a + intCycleWrapMap l b := by
  ext
  rw [Fin.val_add, ← Int.natCast_inj, intCast_val_intCycleWrapMap, ← Int.ofNat_mod_ofNat,
    Int.natCast_add, intCast_val_intCycleWrapMap, intCast_val_intCycleWrapMap, Int.add_emod]

/-- `intCycleWrapMap l` preserves subtraction. -/
lemma intCycleWrapMap_sub (l : ℕ) [NeZero l] (a b : ℤ) :
    intCycleWrapMap l (a - b) = intCycleWrapMap l a - intCycleWrapMap l b := by
  apply eq_sub_of_add_eq; rw [← intCycleWrapMap_add, sub_add_cancel]

/-- `intCycleWrapMap l` preserves negation. -/
lemma intCycleWrapMap_neg (l : ℕ) [NeZero l] (a : ℤ) :
    intCycleWrapMap l (-a) = -intCycleWrapMap l a := by
  simpa using intCycleWrapMap_sub l 0 a

/-- Equality characterization for `intCycleWrapMap l`. -/
lemma intCycleWrapMap_eq_iff (l : ℕ) [NeZero l] {a b : ℤ} :
    intCycleWrapMap l a = intCycleWrapMap l b ↔ (l : ℤ) ∣ a - b := by
  rw [Fin.ext_iff, ← Int.natCast_inj, intCast_val_intCycleWrapMap,
    intCast_val_intCycleWrapMap, Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

/-- `intCycleWrapMap l` maps natural numbers `< l` to the corresponding `Fin l` elements. -/
lemma intCycleWrapMap_natCast_lt {l : ℕ} [NeZero l] {n : ℕ} (hn : n < l) :
    intCycleWrapMap l n = ⟨n, hn⟩ := by
  ext; rw [val_intCycleWrapMap, Int.emod_eq_of_lt (by omega) (by omega), Int.natAbs_natCast]

/-- `intCycleWrapMap l` is surjective for every `l ≠ 0`. -/
theorem intCycleWrapMap_surjective (l : ℕ) [NeZero l] :
    Function.Surjective (intCycleWrapMap l) :=
  fun k ↦ ⟨k.val, intCycleWrapMap_natCast_lt k.isLt⟩

private def intCycleWrapHom (l : ℕ) [NeZero l] (hl : 3 ≤ l) :
    intLineGraph →g cycleGraph l where
  toFun := intCycleWrapMap l
  map_rel' := by
    intro a b hab
    rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hab
    rcases hab with h | h
    · have hb : b = a - 1 := by omega
      rw [hb, intCycleWrapMap_sub, intCycleWrapMap_one]
      have hadj := TauCeti.cycleGraph_adj_add_one hl (intCycleWrapMap l a - 1)
      rw [sub_add_cancel] at hadj
      exact hadj.symm
    · have hb : b = a + 1 := by omega
      rw [hb, intCycleWrapMap_add, intCycleWrapMap_one]
      exact TauCeti.cycleGraph_adj_add_one hl (intCycleWrapMap l a)

private lemma exists_intCycleWrapMap_walk_lift (l : ℕ) [NeZero l] :
    ∀ {v w : Fin l} (p : (cycleGraph l).Walk v w) (t : ℤ),
      intCycleWrapMap l t = v →
      ∃ u : ℤ, intCycleWrapMap l u = w ∧ (t - u).natAbs ≤ p.length := by
  intro v w p
  induction p with
  | nil => intro t ht; exact ⟨t, ht, by simp⟩
  | @cons a b c hab q ih =>
    intro t ht; rw [← ht] at hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with h | h
    · obtain ⟨u, hu, hlen⟩ := ih (t + 1) (by rw [intCycleWrapMap_add, intCycleWrapMap_one, h])
      exact ⟨u, hu, by simp only [Walk.length_cons]; omega⟩
    · obtain ⟨u, hu, hlen⟩ := ih (t - 1) (by
        rw [intCycleWrapMap_sub, intCycleWrapMap_one]; exact (eq_sub_of_add_eq h.symm).symm)
      exact ⟨u, hu, by simp only [Walk.length_cons]; omega⟩

private lemma mem_intLineGraph_digitalNeighborhood_iff {t u : ℤ} {r : ℕ} :
    u ∈ intLineGraph.digitalNeighborhood t r ↔ (t - u).natAbs ≤ r := by
  rw [mem_digitalNeighborhood_iff_edist, edist_intLineGraph, Nat.cast_le]

private lemma eq_of_intCycleWrapMap_eq_of_natAbs_lt {l : ℕ} [NeZero l] {x y : ℤ}
    (h : intCycleWrapMap l x = intCycleWrapMap l y) (hlt : (x - y).natAbs < l) : x = y := by
  obtain ⟨k, hk⟩ := (intCycleWrapMap_eq_iff l).mp h
  by_contra hne
  have hkz : k ≠ 0 := fun hk0 ↦ hne (by rw [hk0, mul_zero] at hk; omega)
  have hmul : l ≤ (x - y).natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right l (Int.natAbs_pos.mpr hkz)
  omega

/-- Radius-`r` local digital isomorphism for the standard wrapping map
`intCycleWrapMap l : ℤ → Fin l` whenever `1 ≤ r` and `2 * r + 2 ≤ l`. -/
theorem isRadiusLocalDigitalIso_intCycleWrapMap {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) (hl : 2 * r + 2 ≤ l) :
    intLineGraph.IsRadiusLocalDigitalIso (cycleGraph l) r (intCycleWrapMap l) := by
  have hl3 : 3 ≤ l := by omega
  intro t
  refine ⟨⟨fun u hu ↦ (intCycleWrapHom l hl3).digitalContinuous.mapsTo_digitalNeighborhood t r hu,
    ?_, ?_⟩, fun {u v} hu hv ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ (intCycleWrapHom l hl3).map_adj hadj⟩⟩
  · intro u hu v hv huv
    rw [mem_intLineGraph_digitalNeighborhood_iff] at hu hv
    exact eq_of_intCycleWrapMap_eq_of_natAbs_lt huv (by omega)
  · intro w hw
    rw [mem_digitalNeighborhood_iff_edist] at hw
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hw)
    have hp_le : p.length ≤ r := by rw [← Nat.cast_le (α := ℕ∞), hp]; exact hw
    obtain ⟨u, huw, hdist⟩ := exists_intCycleWrapMap_walk_lift l p t rfl
    exact ⟨u, mem_intLineGraph_digitalNeighborhood_iff.mpr (hdist.trans hp_le), huw⟩
  · rw [mem_intLineGraph_digitalNeighborhood_iff] at hu hv
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · have heq : intCycleWrapMap l v = intCycleWrapMap l (u + 1) := by
        rw [intCycleWrapMap_add, intCycleWrapMap_one, h]
      have hvu := eq_of_intCycleWrapMap_eq_of_natAbs_lt heq (by omega)
      rw [intLineGraph_adj, hvu, sub_add_cancel_left, abs_neg, abs_one]
    · have heq : intCycleWrapMap l u = intCycleWrapMap l (v + 1) := by
        rw [intCycleWrapMap_add, intCycleWrapMap_one, h]
      have huv := eq_of_intCycleWrapMap_eq_of_natAbs_lt heq (by omega)
      rw [intLineGraph_adj, huv, add_sub_cancel_left, abs_one]

/-- For every `l ≥ 4`, `intCycleWrapMap l` is a local digital isomorphism. -/
theorem isLocalDigitalIso_intCycleWrapMap {l : ℕ} [NeZero l] (hl : 4 ≤ l) :
    intLineGraph.IsLocalDigitalIso (cycleGraph l) (intCycleWrapMap l) :=
  isRadiusLocalDigitalIso_intCycleWrapMap le_rfl (by omega)

/-- For every `l ≥ 6`, `intCycleWrapMap l` is a radius-`2` local digital isomorphism. -/
theorem isRadiusTwoLocalDigitalIso_intCycleWrapMap {l : ℕ} [NeZero l] (hl : 6 ≤ l) :
    intLineGraph.IsRadiusTwoLocalDigitalIso (cycleGraph l) (intCycleWrapMap l) :=
  isRadiusLocalDigitalIso_intCycleWrapMap (by decide) (by omega)

/-- At `l = 4`, `intCycleWrapMap 4` fails injectivity on `intLineGraph.digitalNeighborhood 0 2`
and hence is not a radius-`2` local digital isomorphism. -/
theorem not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_four :
    ¬ intLineGraph.IsRadiusTwoLocalDigitalIso (cycleGraph 4) (intCycleWrapMap 4) := by
  intro hh
  have hm2 : (-2 : ℤ) ∈ intLineGraph.digitalNeighborhood 0 2 := by
    rw [mem_intLineGraph_digitalNeighborhood_iff]; decide
  have hp2 : (2 : ℤ) ∈ intLineGraph.digitalNeighborhood 0 2 := by
    rw [mem_intLineGraph_digitalNeighborhood_iff]; decide
  have heq : intCycleWrapMap 4 (-2) = intCycleWrapMap 4 2 := by rw [intCycleWrapMap_eq_iff]; decide
  exact absurd ((hh 0).1.injOn hm2 hp2 heq) (by decide)

/-- At `l = 5`, `intCycleWrapMap 5` fails adjacency reflection between `-2` and `2` in
`intLineGraph.digitalNeighborhood 0 2` and hence is not a radius-`2` local digital isomorphism. -/
theorem not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_five :
    ¬ intLineGraph.IsRadiusTwoLocalDigitalIso (cycleGraph 5) (intCycleWrapMap 5) := by
  intro hh
  have hm2 : (-2 : ℤ) ∈ intLineGraph.digitalNeighborhood 0 2 := by
    rw [mem_intLineGraph_digitalNeighborhood_iff]; decide
  have hp2 : (2 : ℤ) ∈ intLineGraph.digitalNeighborhood 0 2 := by
    rw [mem_intLineGraph_digitalNeighborhood_iff]; decide
  have hadjC : (cycleGraph 5).Adj (intCycleWrapMap 5 (-2)) (intCycleWrapMap 5 2) := by
    have h1 : intCycleWrapMap 5 (-2) = 3 := by ext; decide
    have h2 : intCycleWrapMap 5 2 = 2 := by ext; decide
    rw [h1, h2]; decide
  have hadjZ : intLineGraph.Adj (-2) 2 := ((hh 0).2 hm2 hp2).mp hadjC
  rw [intLineGraph_adj] at hadjZ; revert hadjZ; decide

/-- For every `r : ℕ`, `intCycleWrapMap (2 * r + 4)` is a radius-`r` local digital isomorphism. -/
theorem isRadiusLocalDigitalIso_intCycleWrapMap_two_mul_add_four (r : ℕ) :
    intLineGraph.IsRadiusLocalDigitalIso (cycleGraph (2 * r + 4)) r
      (intCycleWrapMap (2 * r + 4)) := by
  cases r with
  | zero => exact isRadiusLocalDigitalIso_zero _ _ _
  | succ r => exact isRadiusLocalDigitalIso_intCycleWrapMap (by omega) (by omega)

/-- For every `l ≠ 0`, `intCycleWrapMap l` is not a global digital isomorphism. -/
theorem not_isDigitalIso_intCycleWrapMap (l : ℕ) [NeZero l] :
    ¬ PaperLib.SimpleGraph.Digital.IsDigitalIso intLineGraph (cycleGraph l)
      (intCycleWrapMap l) := by
  intro hh
  have heq : intCycleWrapMap l 0 = intCycleWrapMap l l := by
    rw [intCycleWrapMap_eq_iff]
    exact ⟨-1, by ring⟩
  have h0l : (0 : ℤ) = l := hh.1.injective heq
  have hl : 0 < l := NeZero.pos l
  omega

/-- For `1 ≤ r`, `4 ≤ l`, and `l < 2 * r + 2`, `intCycleWrapMap l` is not a radius-`r` local
digital isomorphism (failing injectivity when `l ≤ 2 * r` and adjacency reflection when
`l = 2 * r + 1`). -/
theorem not_isRadiusLocalDigitalIso_intCycleWrapMap_of_lt {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) (hl4 : 4 ≤ l) (hlt : l < 2 * r + 2) :
    ¬ intLineGraph.IsRadiusLocalDigitalIso (cycleGraph l) r (intCycleWrapMap l) := by
  intro hh
  by_cases hle : l ≤ 2 * r
  · let a : ℤ := -((l / 2 : ℕ) : ℤ)
    let b : ℤ := ((l - l / 2 : ℕ) : ℤ)
    have ha : a ∈ intLineGraph.digitalNeighborhood 0 r := by
      rw [mem_intLineGraph_digitalNeighborhood_iff]
      dsimp [a]
      omega
    have hb : b ∈ intLineGraph.digitalNeighborhood 0 r := by
      rw [mem_intLineGraph_digitalNeighborhood_iff]
      dsimp [b]
      omega
    have heq : intCycleWrapMap l a = intCycleWrapMap l b := by
      rw [intCycleWrapMap_eq_iff]
      refine ⟨-1, ?_⟩
      dsimp [a, b]
      omega
    have hcontra := (hh 0).1.injOn ha hb heq
    dsimp [a, b] at hcontra
    omega
  · have hl_eq : l = 2 * r + 1 := by omega
    have hr2 : 2 ≤ r := by omega
    let a : ℤ := -(r : ℤ)
    let b : ℤ := (r : ℤ)
    have ha : a ∈ intLineGraph.digitalNeighborhood 0 r := by
      rw [mem_intLineGraph_digitalNeighborhood_iff]
      dsimp [a]
      omega
    have hb : b ∈ intLineGraph.digitalNeighborhood 0 r := by
      rw [mem_intLineGraph_digitalNeighborhood_iff]
      dsimp [b]
      omega
    have hwrap : intCycleWrapMap l a = intCycleWrapMap l b + 1 := by
      rw [← intCycleWrapMap_one l, ← intCycleWrapMap_add, intCycleWrapMap_eq_iff]
      refine ⟨-1, ?_⟩
      dsimp [a, b]
      omega
    have hadjC : (cycleGraph l).Adj (intCycleWrapMap l a) (intCycleWrapMap l b) := by
      rw [hwrap]
      exact (TauCeti.cycleGraph_adj_add_one (by omega) (intCycleWrapMap l b)).symm
    have hadjZ : intLineGraph.Adj a b := ((hh 0).2 ha hb).mp hadjC
    rw [intLineGraph_adj, abs_eq zero_le_one] at hadjZ
    dsimp [a, b] at hadjZ
    omega

/-- Sharp characterization for `intCycleWrapMap l`: for `1 ≤ r` and `4 ≤ l`, `intCycleWrapMap l`
is a radius-`r` local digital isomorphism if and only if `2 * r + 2 ≤ l`. -/
theorem isRadiusLocalDigitalIso_intCycleWrapMap_iff {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) (hl4 : 4 ≤ l) :
    intLineGraph.IsRadiusLocalDigitalIso (cycleGraph l) r (intCycleWrapMap l) ↔
      2 * r + 2 ≤ l :=
  ⟨fun hh ↦ by
    by_contra! hlt
    exact not_isRadiusLocalDigitalIso_intCycleWrapMap_of_lt hr hl4 hlt hh,
   fun hl ↦ isRadiusLocalDigitalIso_intCycleWrapMap hr hl⟩

/-- For `1 ≤ r₀ < r₁`, `intCycleWrapMap (2 * r₀ + 2)` fails to be a radius-`r₁` local digital
isomorphism (while being a radius-`r₀` local digital isomorphism). -/
theorem not_isRadiusLocalDigitalIso_intCycleWrapMap_two_mul_add_two {r₀ r₁ : ℕ}
    (hr₀ : 1 ≤ r₀) (hlt : r₀ < r₁) :
    ¬ intLineGraph.IsRadiusLocalDigitalIso (cycleGraph (2 * r₀ + 2)) r₁
      (intCycleWrapMap (2 * r₀ + 2)) :=
  not_isRadiusLocalDigitalIso_intCycleWrapMap_of_lt (by omega) (by omega) (by omega)

/-- The wrapping map `t ↦ s (t mod l)` from `ℤ` onto the range `Set.range s` of a family
`s : Fin l → V`. -/
def cycleWrapMap {l : ℕ} [NeZero l] (s : Fin l → V) (t : ℤ) : Set.range s :=
  ⟨s (intCycleWrapMap l t), intCycleWrapMap l t, rfl⟩

/-- Definitional expansion of `SimpleGraph.cycleWrapMap`. -/
lemma cycleWrapMap_def {l : ℕ} [NeZero l] (s : Fin l → V) (t : ℤ) :
    cycleWrapMap s t = ⟨s (intCycleWrapMap l t), intCycleWrapMap l t, rfl⟩ :=
  rfl

/-- Underlying vertex evaluation of `SimpleGraph.cycleWrapMap`. -/
@[simp, grind =]
lemma cycleWrapMap_apply {l : ℕ} [NeZero l] (s : Fin l → V) (t : ℤ) :
    (cycleWrapMap s t).val = s (intCycleWrapMap l t) :=
  rfl

/-- Every wrapping map `cycleWrapMap s : ℤ → Set.range s` is surjective. -/
theorem cycleWrapMap_surjective {l : ℕ} [NeZero l] (s : Fin l → V) :
    Function.Surjective (cycleWrapMap s) := by
  rintro ⟨_, k, rfl⟩
  obtain ⟨t, rfl⟩ := intCycleWrapMap_surjective l k
  exact ⟨t, rfl⟩

private lemma cycleWrapMap_eq_iso_symm_comp {G : SimpleGraph V} {l : ℕ} [NeZero l]
    {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    cycleWrapMap s = ⇑hs.isoCycleGraph.symm ∘ intCycleWrapMap l := by
  funext t
  exact Subtype.ext rfl

/-- Radius-`r` local digital isomorphism for the wrapping map `cycleWrapMap s` onto any simple
closed curve of length `l ≥ 2 * r + 2` (with `1 ≤ r`). -/
theorem isRadiusLocalDigitalIso_cycleWrapMap {G : SimpleGraph V} {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) (hl : 2 * r + 2 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    intLineGraph.IsRadiusLocalDigitalIso (G.induce (Set.range s)) r (cycleWrapMap s) := by
  rw [cycleWrapMap_eq_iso_symm_comp hs]
  exact (Digital.IsDigitalIso.isRadiusLocalDigitalIso
    (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso hs.isoCycleGraph.symm) r).comp
    (isRadiusLocalDigitalIso_intCycleWrapMap hr hl)

/-- For every `l ≥ 4`, the wrapping map `cycleWrapMap s` onto a simple closed curve of length `l`
is a local digital isomorphism. -/
theorem isLocalDigitalIso_cycleWrapMap {G : SimpleGraph V} {l : ℕ} [NeZero l]
    (hl : 4 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    intLineGraph.IsLocalDigitalIso (G.induce (Set.range s)) (cycleWrapMap s) :=
  isRadiusLocalDigitalIso_cycleWrapMap le_rfl (by omega) hs

/-- For every `l ≥ 6`, the wrapping map `cycleWrapMap s` onto a simple closed curve of length `l`
is a radius-`2` local digital isomorphism. -/
theorem isRadiusTwoLocalDigitalIso_cycleWrapMap {G : SimpleGraph V} {l : ℕ} [NeZero l]
    (hl : 6 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    intLineGraph.IsRadiusTwoLocalDigitalIso (G.induce (Set.range s)) (cycleWrapMap s) :=
  isRadiusLocalDigitalIso_cycleWrapMap (by decide) (by omega) hs

/-- For every `l ≥ 4`, `cycleWrapMap s` is a strong covering map onto the induced simple closed
curve. -/
theorem isStrongCovering_cycleWrapMap {G : SimpleGraph V} {l : ℕ} [NeZero l]
    (hl : 4 ≤ l) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    PaperLib.SimpleGraph.IsStrongCovering intLineGraph (G.induce (Set.range s)) (cycleWrapMap s) :=
  (isLocalDigitalIso_cycleWrapMap hl hs).isStrongCovering hs.connected

private lemma isRadius_intCycleWrapMap_of_cycleWrapMap {G : SimpleGraph V} {r l : ℕ} [NeZero l]
    {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s)
    (hh : intLineGraph.IsRadiusLocalDigitalIso (G.induce (Set.range s)) r (cycleWrapMap s)) :
    intLineGraph.IsRadiusLocalDigitalIso (cycleGraph l) r (intCycleWrapMap l) := by
  rw [cycleWrapMap_eq_iso_symm_comp hs] at hh
  have hh' := (Digital.IsDigitalIso.isRadiusLocalDigitalIso
    (PaperLib.SimpleGraph.Digital.isDigitalIso_of_iso hs.isoCycleGraph) r).comp hh
  have hcomp : ⇑hs.isoCycleGraph ∘ (⇑hs.isoCycleGraph.symm ∘ intCycleWrapMap l) =
      intCycleWrapMap l := by
    funext t
    exact hs.isoCycleGraph.apply_symm_apply _
  rwa [hcomp] at hh'

/-- For `1 ≤ r` and `l < 2 * r + 2`, the wrapping map `cycleWrapMap s` onto a simple closed
`l`-curve fails to be a radius-`r` local digital isomorphism. -/
theorem not_isRadiusLocalDigitalIso_cycleWrapMap_of_lt {G : SimpleGraph V} {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) (hlt : l < 2 * r + 2) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    ¬ intLineGraph.IsRadiusLocalDigitalIso (G.induce (Set.range s)) r (cycleWrapMap s) :=
  fun hh ↦ not_isRadiusLocalDigitalIso_intCycleWrapMap_of_lt hr hs.1 hlt
    (isRadius_intCycleWrapMap_of_cycleWrapMap hs hh)

/-- Sharp characterization for wrapping maps onto simple closed curves: for `1 ≤ r` and any
simple closed `l`-curve `s` in `G`, `cycleWrapMap s` is a radius-`r` local digital isomorphism if
and only if `2 * r + 2 ≤ l`. -/
theorem isRadiusLocalDigitalIso_cycleWrapMap_iff {G : SimpleGraph V} {r l : ℕ} [NeZero l]
    (hr : 1 ≤ r) {s : Fin l → V} (hs : G.IsSimpleClosedCurve l s) :
    intLineGraph.IsRadiusLocalDigitalIso (G.induce (Set.range s)) r (cycleWrapMap s) ↔
      2 * r + 2 ≤ l :=
  ⟨fun hh ↦ by
    by_contra! hlt
    exact not_isRadiusLocalDigitalIso_cycleWrapMap_of_lt hr hlt hs hh,
   fun hl ↦ isRadiusLocalDigitalIso_cycleWrapMap hr hl hs⟩

/-- The wrapping map onto any simple closed `4`-curve is not a radius-`2` local digital
isomorphism (failing injectivity on `N(0, 2)` at `-2` and `2`). -/
theorem not_isRadiusTwoLocalDigitalIso_cycleWrapMap_four {G : SimpleGraph V} {s : Fin 4 → V}
    (hs : G.IsSimpleClosedCurve 4 s) :
    ¬ intLineGraph.IsRadiusTwoLocalDigitalIso (G.induce (Set.range s)) (cycleWrapMap s) :=
  fun hh ↦ not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_four
    (isRadius_intCycleWrapMap_of_cycleWrapMap hs hh)

/-- The wrapping map onto any simple closed `5`-curve is not a radius-`2` local digital
isomorphism (failing adjacency reflection between `-2` and `2`). -/
theorem not_isRadiusTwoLocalDigitalIso_cycleWrapMap_five {G : SimpleGraph V} {s : Fin 5 → V}
    (hs : G.IsSimpleClosedCurve 5 s) :
    ¬ intLineGraph.IsRadiusTwoLocalDigitalIso (G.induce (Set.range s)) (cycleWrapMap s) :=
  fun hh ↦ not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_five
    (isRadius_intCycleWrapMap_of_cycleWrapMap hs hh)

end SimpleClosedCurve

/-! ### 4. Strict Non-Reversibility and Boundary Witnesses -/

section Witnesses

/-- Every constant map on `SimpleGraph.intLineGraph` is digitally continuous without being a local
digital isomorphism. -/
theorem exists_digitalContinuous_not_isLocalDigitalIso :
    ∃ h : ℤ → ℤ, intLineGraph.DigitalContinuous intLineGraph h ∧
      ¬ intLineGraph.IsLocalDigitalIso intLineGraph h := by
  refine ⟨fun _ ↦ 0, digitalContinuous_const _ _ 0, fun hh ↦ ?_⟩
  have h01 : (1 : ℤ) ∈ intLineGraph.digitalNeighborhood 0 1 := by
    rw [mem_intLineGraph_digitalNeighborhood_iff]; decide
  exact absurd ((hh 0).1.injOn (intLineGraph.self_mem_digitalNeighborhood 0 1) h01 rfl)
    (by decide)

/-- The mod-`3` projection `C₆ → C₃` is a strong covering map
(`PaperLib.SimpleGraph.IsStrongCovering`) that is not a local digital isomorphism because it fails
to reflect adjacency inside unit neighborhoods. -/
theorem exists_isStrongCovering_not_isLocalDigitalIso :
    ∃ h : Fin 6 → Fin 3, PaperLib.SimpleGraph.IsStrongCovering (cycleGraph 6) (cycleGraph 3) h ∧
      ¬ (cycleGraph 6).IsLocalDigitalIso (cycleGraph 3) h := by
  let h : Fin 6 → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨h, ?_, fun hh ↦ ?_⟩
  · rw [PaperLib.SimpleGraph.isStrongCovering_iff]
    refine ⟨by decide, fun x u hxu ↦ ?_⟩
    have hex : ∀ (a : Fin 6) (b : Fin 3), (cycleGraph 3).Adj (h a) b →
        ∃ y : Fin 6, ((cycleGraph 6).Adj a y ∧ h y = b) ∧
          ∀ y' : Fin 6, ((cycleGraph 6).Adj a y' ∧ h y' = b) → y' = y := by decide
    exact hex x u hxu
  · have h5 := mem_digitalNeighborhood_one_of_adj (by decide : (cycleGraph 6).Adj 0 5)
    have h1 := mem_digitalNeighborhood_one_of_adj (by decide : (cycleGraph 6).Adj 0 1)
    have hadj6 : (cycleGraph 6).Adj 5 1 := ((hh 0).2 h5 h1).mp (by decide : (cycleGraph 3).Adj _ _)
    revert hadj6
    decide

/-- The wrapping map `ℤ → Fin 4` from `SimpleGraph.intLineGraph` to `cycleGraph 4` is a local
digital isomorphism that is not a radius-`2` local digital isomorphism. -/
theorem exists_isLocalDigitalIso_not_isRadiusTwoLocalDigitalIso :
    ∃ h : ℤ → Fin 4, intLineGraph.IsLocalDigitalIso (cycleGraph 4) h ∧
      ¬ intLineGraph.IsRadiusTwoLocalDigitalIso (cycleGraph 4) h :=
  ⟨intCycleWrapMap 4, isLocalDigitalIso_intCycleWrapMap (by decide),
    not_isRadiusTwoLocalDigitalIso_intCycleWrapMap_four⟩

/-- The wrapping map `ℤ → Fin 6` from `SimpleGraph.intLineGraph` to `cycleGraph 6` is a
radius-`2` local digital isomorphism that is not a global digital isomorphism. -/
theorem exists_isRadiusTwoLocalDigitalIso_not_isDigitalIso :
    ∃ h : ℤ → Fin 6, intLineGraph.IsRadiusTwoLocalDigitalIso (cycleGraph 6) h ∧
      ¬ PaperLib.SimpleGraph.Digital.IsDigitalIso intLineGraph (cycleGraph 6) h :=
  ⟨intCycleWrapMap 6, isRadiusTwoLocalDigitalIso_intCycleWrapMap (by decide),
    not_isDigitalIso_intCycleWrapMap 6⟩

/-- The inclusion `{0} ↪ {0, 1}` between edgeless graphs is a local digital isomorphism that is
not surjective. -/
theorem exists_isLocalDigitalIso_not_surjective :
    ∃ h : Fin 1 → Fin 2, (⊥ : SimpleGraph (Fin 1)).IsLocalDigitalIso (⊥ : SimpleGraph (Fin 2)) h ∧
      ¬ Function.Surjective h := by
  refine ⟨fun _ ↦ 0, fun x ↦ ⟨?_, fun {u v} _ _ ↦ by simp⟩, fun hsurj ↦ ?_⟩
  · have h1 : (⊥ : SimpleGraph (Fin 1)).digitalNeighborhood x 1 = {x} := by
      ext y; simp [digitalNeighborhood_one]
    have h2 : (⊥ : SimpleGraph (Fin 2)).digitalNeighborhood 0 1 = {0} := by
      ext y; simp [digitalNeighborhood_one]
    rw [h1, h2]
    exact Set.bijOn_singleton.mpr rfl
  · obtain ⟨w, hy⟩ := hsurj 1
    simp at hy

/-- At `l = 4`, the back-and-forth tuple `(0, 1, 0, 1)` into `K₂` preserves and reflects
`cycleGraph 4` adjacency without being injective. -/
theorem exists_not_injective_cycleGraph_four_adj_iff :
    ∃ s : Fin 4 → Fin 2,
      (∀ i j : Fin 4, (⊤ : SimpleGraph (Fin 2)).Adj (s i) (s j) ↔ (cycleGraph 4).Adj i j) ∧
      ¬ Function.Injective s := by
  let s : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨s, by decide, fun hinj ↦ ?_⟩
  exact absurd (hinj (by decide : s 0 = s 2)) (by decide)

/-- Positive witness for `SimpleGraph.IsSimpleClosedCurve`: for every `l ≥ 4`, the identity map
`id : Fin l → Fin l` is a simple closed curve in `cycleGraph l`. -/
theorem isSimpleClosedCurve_cycleGraph_id {l : ℕ} (hl : 4 ≤ l) :
    (cycleGraph l).IsSimpleClosedCurve l id :=
  ⟨hl, Function.injective_id, fun _ _ ↦ Iff.rfl⟩

end Witnesses

end SimpleGraph
