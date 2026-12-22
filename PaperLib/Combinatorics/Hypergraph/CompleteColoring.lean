module

public import PaperLib.Combinatorics.Hypergraph.Coloring
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Powerset

/-!
# Rainbow Colorings, Complete Colorings, and the Achromatic Interpolation Theorem

This module develops strong (rainbow) vertex colorings, pairwise-independent vertex sets, complete
`t`-colorings of `k`-uniform hypergraphs, strong chromatic and achromatic numbers, the complete
coloring interpolation property, and the Harary--Hedetniemi--Prins interpolation theorem for
finite simple graphs:

1. **Pairwise-independent sets and rainbow colorings (`Hypergraph.IsPairwiseIndepSet`,
   `Hypergraph.IsRainbowColoring`, `Hypergraph.strongChromaticNumber`)**: vertex subsets meeting
   every hyperedge in at most one vertex, vertex maps injective on every hyperedge, equivalence
   with `k`-`(k, k)`-constrained colorings on `k`-uniform hypergraphs and with proper colorings of
   the primal graph `H.primalGraph`, and minimum color count `strongChromaticNumber`.
2. **Complete `t`-colorings and achromatic number (`Hypergraph.IsCompleteColoring`,
   `Hypergraph.HasCompleteColoring`, `Hypergraph.achromaticNumber`,
   `Hypergraph.HasCompleteInterpolation`)**: rainbow colorings using `t` colors in which every
   `k`-subset of used colors appears inside some hyperedge, the binomial edge lower bound
   `t.choose k ≤ H.size`, transversal obstructions, and the discrete interval interpolation
   property between `χ(H)` and `ψ(H)`.
3. **Graph bridge and Harary--Hedetniemi--Prins theorem (`SimpleGraph.IsCompleteColoring`,
   `SimpleGraph.completeAchromaticNumber`, `SimpleGraph.harary_hedetniemi_prins`)**: bridging
   `SimpleGraph V` via `G.toUniformHypergraph.toHypergraph`, showing every minimal proper coloring
   of a finite simple graph is complete, and proving that every finite simple graph admits a
   complete `t`-coloring for every `t` between its chromatic and achromatic numbers.

## Main declarations

- `Hypergraph.IsPairwiseIndepSet`, `Hypergraph.IsRainbowColoring`,
  `Hypergraph.IsKRainbowColorable`, `Hypergraph.strongChromaticNumber`.
- `Hypergraph.IsCompleteColoring`, `Hypergraph.HasCompleteColoring`,
  `Hypergraph.achromaticNumber`, `Hypergraph.HasCompleteInterpolation`.
- `Hypergraph.IsCompleteColoring.choose_le_size`,
  `Hypergraph.IsCompleteColoring.not_isVertexCover_of_encard_image_add_le`,
  `Hypergraph.hasCompleteColoring_achromaticNumber`.
- `SimpleGraph.IsCompleteColoring`, `SimpleGraph.HasCompleteColoring`,
  `SimpleGraph.completeAchromaticNumber`, `SimpleGraph.harary_hedetniemi_prins`.
-/

public section

namespace Hypergraph

section RainbowColoring

variable {V : Type*}

/-- A vertex subset `S` is *pairwise independent* in `H` if `S ⊆ V(H)` and no hyperedge of `H`
contains two distinct vertices of `S`. -/
@[expose] def IsPairwiseIndepSet (H : Hypergraph V) (S : Set V) : Prop :=
  S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton

/-- Definitional unfolding of `Hypergraph.IsPairwiseIndepSet`. -/
lemma isPairwiseIndepSet_def (H : Hypergraph V) (S : Set V) :
    H.IsPairwiseIndepSet S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton := Iff.rfl

/-- Characterization of `Hypergraph.IsPairwiseIndepSet`. -/
@[simp, grind =]
theorem isPairwiseIndepSet_iff {H : Hypergraph V} {S : Set V} :
    H.IsPairwiseIndepSet S ↔ S ⊆ V(H) ∧ ∀ e ∈ E(H), (e ∩ S).Subsingleton := Iff.rfl

/-- Pairwise independence is closed under taking subsets. -/
theorem IsPairwiseIndepSet.subset {H : Hypergraph V} {S T : Set V}
    (hT : H.IsPairwiseIndepSet T) (hST : S ⊆ T) : H.IsPairwiseIndepSet S :=
  ⟨hST.trans hT.1, fun e he ↦ (hT.2 e he).anti (Set.inter_subset_inter_right e hST)⟩

/-- Pairwise independence in `H` coincides with subset inclusion in `V(H)` together with
independence in `H.primalGraph`. -/
theorem isPairwiseIndepSet_iff_primalGraph {H : Hypergraph V} {S : Set V} :
    H.IsPairwiseIndepSet S ↔ S ⊆ V(H) ∧ H.primalGraph.IsIndepSet S := by
  rw [isPairwiseIndepSet_iff, SimpleGraph.isIndepSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv hadj ↦ ?_, fun h e he u hu v hv ↦ ?_⟩
  · obtain ⟨-, e, he, hue, hve⟩ := hadj.2
    exact huv (h e he ⟨hue, hu⟩ ⟨hve, hv⟩)
  · by_contra hne
    exact h hu.2 hv.2 hne ⟨hne, hne, e, he, hu.1, hv.1⟩

/-- A vertex map `c : V → C` is a *rainbow coloring* (strong vertex coloring) of `H` if any two
distinct vertices belonging to the same hyperedge of `H` receive distinct colors. -/
@[expose] def IsRainbowColoring {C : Type*} (H : Hypergraph V) (c : V → C) : Prop :=
  ∀ e ∈ E(H), Set.InjOn c e

/-- Definitional unfolding of `Hypergraph.IsRainbowColoring`. -/
lemma isRainbowColoring_def {C : Type*} (H : Hypergraph V) (c : V → C) :
    H.IsRainbowColoring c ↔ ∀ e ∈ E(H), Set.InjOn c e := Iff.rfl

/-- Characterization of `Hypergraph.IsRainbowColoring`. -/
@[simp, grind =]
theorem isRainbowColoring_iff {C : Type*} {H : Hypergraph V} {c : V → C} :
    H.IsRainbowColoring c ↔ ∀ e ∈ E(H), Set.InjOn c e := Iff.rfl

/-- Every vertex map is vacuously a rainbow coloring of `⊥`. -/
theorem bot_isRainbowColoring {C : Type*} (c : V → C) :
    (⊥ : Hypergraph V).IsRainbowColoring c := by
  simp [isRainbowColoring_def]

/-- Every vertex map is vacuously a rainbow coloring of `trivialOn s`. -/
theorem trivialOn_isRainbowColoring {C : Type*} (s : Set V) (c : V → C) :
    (trivialOn s).IsRainbowColoring c := by
  simp [isRainbowColoring_def]

/-- Under a rainbow coloring `c`, distinct vertices sharing a hyperedge have distinct colors. -/
theorem IsRainbowColoring.ne_of_mem_edge {C : Type*} {H : Hypergraph V} {c : V → C}
    (hc : H.IsRainbowColoring c) {e : Set V} (he : e ∈ E(H)) {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : c u ≠ c v :=
  fun heq ↦ hne (hc e he hu hv heq)

/-- Every color class `V(H) ∩ c ⁻¹' {a}` of a rainbow coloring `c` is pairwise independent. -/
theorem IsRainbowColoring.isPairwiseIndepSet_preimage {C : Type*} {H : Hypergraph V} {c : V → C}
    (hc : H.IsRainbowColoring c) (a : C) :
    H.IsPairwiseIndepSet (V(H) ∩ c ⁻¹' {a}) := by
  refine ⟨Set.inter_subset_left, fun e he u hu v hv ↦ ?_⟩
  exact hc e he hu.1 hv.1 (hu.2.2.trans hv.2.2.symm)

/-- A map is a rainbow coloring of `H` if and only if every color fiber in `V(H)` is pairwise
independent. -/
theorem isRainbowColoring_iff_forall_isPairwiseIndepSet {C : Type*} {H : Hypergraph V}
    {c : V → C} :
    H.IsRainbowColoring c ↔ ∀ a : C, H.IsPairwiseIndepSet (V(H) ∩ c ⁻¹' {a}) := by
  refine ⟨fun hc a ↦ hc.isPairwiseIndepSet_preimage a, fun h e he u hu v hv huv ↦ ?_⟩
  have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
  exact (h (c u)).2 e he ⟨hu, huV, rfl⟩ ⟨hv, hvV, huv.symm⟩

/-- Two maps agreeing on `V(H)` have the same rainbow-coloring status on `H`. -/
theorem IsRainbowColoring.congr {C : Type*} {H : Hypergraph V} {c₁ c₂ : V → C}
    (hc : H.IsRainbowColoring c₁) (heq : Set.EqOn c₁ c₂ V(H)) : H.IsRainbowColoring c₂ :=
  fun e he ↦ (hc e he).congr (heq.mono (H.subset_vertexSet_of_mem_edgeSet he))

/-- Composing a rainbow coloring with a map injective on `c '' V(H)` yields a rainbow coloring. -/
theorem IsRainbowColoring.comp_of_injOn {C C' : Type*} {H : Hypergraph V} {c : V → C}
    {f : C → C'} (hc : H.IsRainbowColoring c) (hf : Set.InjOn f (c '' V(H))) :
    H.IsRainbowColoring (f ∘ c) :=
  fun e he ↦
    (hf.mono (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he))).comp (hc e he)
      (Set.mapsTo_image c e)

/-- A rainbow coloring of `H` is equivalent to a valid coloring of `H.primalGraph`. -/
theorem isRainbowColoring_iff_primalGraph_valid {C : Type*} {H : Hypergraph V} {c : V → C} :
    H.IsRainbowColoring c ↔ ∀ ⦃u v : V⦄, H.primalGraph.Adj u v → c u ≠ c v := by
  refine ⟨fun hc u v hadj ↦ ?_, fun h e he u hu v hv heq ↦ ?_⟩
  · obtain ⟨hne, -, e, he, hue, hve⟩ := hadj
    exact hc.ne_of_mem_edge he hue hve hne
  · by_contra hne
    exact h ⟨hne, hne, e, he, hu, hv⟩ heq

/-- On a `k`-uniform hypergraph, `c` is a rainbow coloring if and only if `c` is a
`(k, k)`-constrained coloring. -/
theorem IsUniform.isRainbowColoring_iff_isConstrainedColoring {C : Type*} {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (c : V → C) :
    H.IsRainbowColoring c ↔ H.IsConstrainedColoring k k c := by
  rw [isRainbowColoring_def, isConstrainedColoring_def]
  refine forall₂_congr fun e he ↦ ?_
  have hef : e.Finite := hu.finite_of_mem he
  have hcf : (c '' e).Finite := hef.image c
  have hcard : e.ncard = k := hu.ncard_eq he
  constructor
  · intro hinj
    rw [hinj.ncard_image, hcard]
    exact ⟨hcf, le_rfl, le_rfl⟩
  · rintro ⟨-, hle, hge⟩
    have heq : (c '' e).ncard = e.ncard := by omega
    exact (Set.ncard_image_iff hef).mp heq

/-- A hypergraph `H` is *`t`-rainbow-colorable* (`t`-strong-colorable) if it admits a rainbow
coloring `c : V → ℕ` mapping `V(H)` into `Set.Iio t`. -/
@[expose] def IsKRainbowColorable (H : Hypergraph V) (t : ℕ) : Prop :=
  ∃ c : V → ℕ, c '' V(H) ⊆ Set.Iio t ∧ H.IsRainbowColoring c

/-- Definitional unfolding of `Hypergraph.IsKRainbowColorable`. -/
lemma isKRainbowColorable_def (H : Hypergraph V) (t : ℕ) :
    H.IsKRainbowColorable t ↔ ∃ c : V → ℕ, c '' V(H) ⊆ Set.Iio t ∧ H.IsRainbowColoring c :=
  Iff.rfl

/-- Monotonicity of rainbow colorability in the palette bound `t`. -/
theorem IsKRainbowColorable.mono {H : Hypergraph V} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hc : H.IsKRainbowColorable t₁) : H.IsKRainbowColorable t₂ :=
  let ⟨c, himg, hs⟩ := hc
  ⟨c, himg.trans (Set.Iio_subset_Iio ht), hs⟩

/-- Rainbow colorability with a `Fin t` palette when `1 ≤ t`. -/
theorem isKRainbowColorable_iff_fin {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) :
    H.IsKRainbowColorable t ↔ ∃ c : V → Fin t, H.IsRainbowColoring c := by
  classical
  constructor
  · rintro ⟨c, himg, hs⟩
    let d : V → Fin t := fun v ↦
      if hv : v ∈ V(H) then ⟨c v, himg ⟨v, hv, rfl⟩⟩ else ⟨0, ht⟩
    refine ⟨d, fun e he u hu v hv heq ↦ ?_⟩
    have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu
    have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
    have heq' : c u = c v := by
      simpa only [d, huV, hvV, dite_true, Fin.ext_iff] using heq
    exact hs e he hu hv heq'
  · rintro ⟨c, hs⟩
    refine ⟨Fin.val ∘ c, ?_, hs.comp_of_injOn Fin.val_injective.injOn⟩
    rintro _ ⟨v, -, rfl⟩
    exact (c v).isLt

/-- A `k`-uniform hypergraph with at least one hyperedge requires at least `k` colors in any
rainbow coloring. -/
theorem IsUniform.le_of_isKRainbowColorable {H : Hypergraph V} {k t : ℕ}
    (hu : H.IsUniform k) (hne : E(H).Nonempty) (hc : H.IsKRainbowColorable t) : k ≤ t := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨c, himg, hs⟩ := hc
  have hsub : c '' e ⊆ Set.Iio t :=
    (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he)).trans himg
  have hle : (c '' e).ncard ≤ (Set.Iio t).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_Iio t)
  have hIio : (Set.Iio t).ncard = t := by
    rw [Set.ncard_def]
    change ({i : ℕ | i < t}).encard.toNat = t
    rw [Set.Nat.encard_range t, ENat.toNat_natCast]
  rw [(hs e he).ncard_image, hu.ncard_eq he, hIio] at hle
  exact hle

/-- Every hypergraph with finite vertex set is `H.order`-rainbow-colorable. -/
theorem isKRainbowColorable_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsKRainbowColorable H.order := by
  classical
  let e : V(H) ≃ Fin hV.toFinset.card :=
    (Equiv.subtypeEquivRight fun _ ↦ hV.mem_toFinset.symm).trans hV.toFinset.equivFin
  have hord : H.order = hV.toFinset.card := by
    rw [order_def, Set.ncard_eq_toFinset_card _ hV]
  refine ⟨fun v ↦ if hv : v ∈ V(H) then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    simp only [hv, dite_true, Set.mem_Iio, hord]
    exact (e ⟨v, hv⟩).isLt
  · intro edge hedge u hu v hv heq
    have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hedge hu
    have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hedge hv
    simp only [huV, hvV, dite_true] at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))

/-- The *strong chromatic number* `χ(H)` of a hypergraph `H`: the least natural number `t` for
which `H` is `t`-rainbow-colorable (`0` if unbounded/nonexistent). -/
@[expose] noncomputable def strongChromaticNumber (H : Hypergraph V) : ℕ :=
  sInf {t : ℕ | H.IsKRainbowColorable t}

/-- Definitional unfolding of `Hypergraph.strongChromaticNumber`. -/
lemma strongChromaticNumber_def (H : Hypergraph V) :
    H.strongChromaticNumber = sInf {t : ℕ | H.IsKRainbowColorable t} := rfl

/-- Any `t`-rainbow colorability certifies `H.strongChromaticNumber ≤ t`. -/
theorem strongChromaticNumber_le_of_isKRainbowColorable {H : Hypergraph V} {t : ℕ}
    (hc : H.IsKRainbowColorable t) : H.strongChromaticNumber ≤ t :=
  Nat.sInf_le hc

/-- When `V(H)` is finite, `H` is `H.strongChromaticNumber`-rainbow-colorable. -/
theorem isKRainbowColorable_strongChromaticNumber {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsKRainbowColorable H.strongChromaticNumber :=
  Nat.sInf_mem (s := {t : ℕ | H.IsKRainbowColorable t}) ⟨H.order, isKRainbowColorable_order hV⟩

/-- On a hypergraph with finite vertex set, `H.strongChromaticNumber ≤ t` if and only if
`H.IsKRainbowColorable t`. -/
theorem strongChromaticNumber_le_iff {H : Hypergraph V} (hV : V(H).Finite) {t : ℕ} :
    H.strongChromaticNumber ≤ t ↔ H.IsKRainbowColorable t :=
  ⟨fun ht ↦ (isKRainbowColorable_strongChromaticNumber hV).mono ht,
    strongChromaticNumber_le_of_isKRainbowColorable⟩

/-- Any nonempty `k`-uniform hypergraph with finite vertex set satisfies
`k ≤ H.strongChromaticNumber`. -/
theorem IsUniform.le_strongChromaticNumber {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (hne : E(H).Nonempty) :
    k ≤ H.strongChromaticNumber :=
  hu.le_of_isKRainbowColorable hne (isKRainbowColorable_strongChromaticNumber hV)

/-- When `V(H)` is finite, `H.strongChromaticNumber ≤ H.order`. -/
theorem strongChromaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.strongChromaticNumber ≤ H.order :=
  strongChromaticNumber_le_of_isKRainbowColorable (isKRainbowColorable_order hV)

end RainbowColoring

section CompleteColoring

variable {V : Type*}

/-- A vertex map `c : V → C` is a *complete `t`-coloring* of a `k`-uniform hypergraph `H` if `c`
uses exactly `t` colors on `V(H)`, is a rainbow coloring of `H`, and every `k`-subset of the used
colors appears inside at least one hyperedge of `H`. -/
@[expose] def IsCompleteColoring {C : Type*} (H : Hypergraph V) (k t : ℕ) (c : V → C) : Prop :=
  (c '' V(H)).encard = (t : ℕ∞) ∧ H.IsRainbowColoring c ∧
    ∀ S : Set C, S ⊆ c '' V(H) → S.Finite → S.ncard = k → ∃ e ∈ E(H), S ⊆ c '' e

/-- Definitional unfolding of `Hypergraph.IsCompleteColoring`. -/
lemma isCompleteColoring_def {C : Type*} (H : Hypergraph V) (k t : ℕ) (c : V → C) :
    H.IsCompleteColoring k t c ↔
      (c '' V(H)).encard = (t : ℕ∞) ∧ H.IsRainbowColoring c ∧
        ∀ S : Set C, S ⊆ c '' V(H) → S.Finite → S.ncard = k → ∃ e ∈ E(H), S ⊆ c '' e :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsCompleteColoring`. -/
@[simp, grind =]
theorem isCompleteColoring_iff {C : Type*} {H : Hypergraph V} {k t : ℕ} {c : V → C} :
    H.IsCompleteColoring k t c ↔
      (c '' V(H)).encard = (t : ℕ∞) ∧ H.IsRainbowColoring c ∧
        ∀ S : Set C, S ⊆ c '' V(H) → S.Finite → S.ncard = k → ∃ e ∈ E(H), S ⊆ c '' e :=
  Iff.rfl

/-- Finite-palette constructor for `Hypergraph.IsCompleteColoring` from a surjective rainbow
coloring on `V(H) = Set.univ`. -/
theorem isCompleteColoring_of_surjective_fin {H : Hypergraph V} {k t : ℕ} {c : V → Fin t}
    (hV : V(H) = Set.univ) (hsurj : Function.Surjective c) (hr : H.IsRainbowColoring c)
    (hcomp : ∀ s : Finset (Fin t), s.card = k → ∃ e ∈ E(H), (s : Set (Fin t)) ⊆ c '' e) :
    H.IsCompleteColoring k t c := by
  refine ⟨?_, hr, fun S _ hSf hSc ↦ ?_⟩
  · rw [hV, Set.image_univ, Set.range_eq_univ.mpr hsurj, Set.encard_univ,
      ENat.card_eq_coe_natCard, Nat.card_fin]
  · have hcard : hSf.toFinset.card = k := by rw [← Set.ncard_coe_finset, hSf.coe_toFinset, hSc]
    simpa [Set.Finite.coe_toFinset] using hcomp hSf.toFinset hcard

/-- Two maps agreeing on `V(H)` have the same complete-`t`-coloring status on `H`. -/
theorem IsCompleteColoring.congr {C : Type*} {H : Hypergraph V} {k t : ℕ} {c₁ c₂ : V → C}
    (hc : H.IsCompleteColoring k t c₁) (heq : Set.EqOn c₁ c₂ V(H)) :
    H.IsCompleteColoring k t c₂ := by
  have himg : c₁ '' V(H) = c₂ '' V(H) := heq.image_eq
  refine ⟨himg ▸ hc.1, hc.2.1.congr heq, fun S hS hSf hSc ↦ ?_⟩
  obtain ⟨e, he, hsub⟩ := hc.2.2 S (himg.symm ▸ hS) hSf hSc
  have hedge : c₁ '' e = c₂ '' e := (heq.mono (H.subset_vertexSet_of_mem_edgeSet he)).image_eq
  exact ⟨e, he, hedge ▸ hsub⟩

/-- Composing a complete `t`-coloring with a palette map injective on `c '' V(H)` yields a
complete `t`-coloring. -/
theorem IsCompleteColoring.comp_of_injOn {C C' : Type*} {H : Hypergraph V} {k t : ℕ}
    {c : V → C} {f : C → C'} (hc : H.IsCompleteColoring k t c)
    (hf : Set.InjOn f (c '' V(H))) : H.IsCompleteColoring k t (f ∘ c) := by
  refine ⟨?_, hc.2.1.comp_of_injOn hf, fun S hS hSf hSc ↦ ?_⟩
  · rw [Set.image_comp, hf.encard_image, hc.1]
  · rw [Set.image_comp] at hS
    let S₀ : Set C := c '' V(H) ∩ f ⁻¹' S
    have hS₀sub : S₀ ⊆ c '' V(H) := Set.inter_subset_left
    have hfS₀ : f '' S₀ = S := by
      ext y
      simp only [S₀, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨_, ⟨_, hxy⟩, hfx⟩ ↦ hfx ▸ hxy, fun hy ↦ ?_⟩
      obtain ⟨x, hx, hfx⟩ := hS hy
      exact ⟨x, ⟨hx, hfx.symm ▸ hy⟩, hfx⟩
    have hS₀f : S₀.Finite := Set.Finite.of_finite_image (hfS₀.symm ▸ hSf) (hf.mono hS₀sub)
    have hS₀c : S₀.ncard = k := by
      rw [← (hf.mono hS₀sub).ncard_image, hfS₀, hSc]
    obtain ⟨e, he, hsub⟩ := hc.2.2 S₀ hS₀sub hS₀f hS₀c
    refine ⟨e, he, ?_⟩
    rw [← hfS₀, Set.image_comp]
    exact Set.image_mono hsub

/-- On a hypergraph with finite vertex set, any complete `t`-coloring satisfies `t ≤ H.order`. -/
theorem IsCompleteColoring.le_order {C : Type*} {H : Hypergraph V} {k t : ℕ} {c : V → C}
    (hV : V(H).Finite) (hc : H.IsCompleteColoring k t c) : t ≤ H.order := by
  have hnc : (c '' V(H)).ncard = t := by
    rw [Set.ncard_def, hc.1, ENat.toNat_natCast]
  rw [order_def, ← hnc]
  exact Set.ncard_image_le hV

/-- Any complete `t`-coloring induces a `t`-rainbow colorability certificate. -/
theorem IsCompleteColoring.isKRainbowColorable {C : Type*} {H : Hypergraph V} {k t : ℕ}
    {c : V → C} (hc : H.IsCompleteColoring k t c) : H.IsKRainbowColorable t := by
  classical
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.1
  have henc : (c '' V(H)).encard = (Set.Iio t).encard := hc.1.trans (Set.Nat.encard_range t).symm
  obtain ⟨f, hbij⟩ := hfin.exists_bijOn_of_encard_eq henc
  refine ⟨f ∘ c, ?_, hc.2.1.comp_of_injOn hbij.injOn⟩
  rw [Set.image_comp, hbij.image_eq]

/-- Any complete `t`-coloring certifies `H.strongChromaticNumber ≤ t`. -/
theorem IsCompleteColoring.strongChromaticNumber_le {C : Type*} {H : Hypergraph V} {k t : ℕ}
    {c : V → C} (hc : H.IsCompleteColoring k t c) : H.strongChromaticNumber ≤ t :=
  strongChromaticNumber_le_of_isKRainbowColorable hc.isKRainbowColorable

/-- Binomial hyperedge lower bound: any complete `t`-coloring of a `k`-uniform hypergraph with
finitely many hyperedges satisfies `t.choose k ≤ H.size`. -/
theorem IsCompleteColoring.choose_le_size {C : Type*} {H : Hypergraph V} {k t : ℕ} {c : V → C}
    (hu : H.IsUniform k) (hE : E(H).Finite) (hc : H.IsCompleteColoring k t c) :
    t.choose k ≤ H.size := by
  classical
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.1
  have hnc : (c '' V(H)).ncard = t := by
    rw [Set.ncard_def, hc.1, ENat.toNat_natCast]
  let P : Finset C := hfin.toFinset
  let E₀ : Finset (Set V) := hE.toFinset
  have hPcard : P.card = t := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hnc]
  have hEcard : E₀.card = H.size := by
    rw [size_def, Set.ncard_eq_toFinset_card E(H) hE]
  have hmem : ∀ S ∈ P.powersetCard k, ∃ e ∈ E₀, (S : Set C) ⊆ c '' e := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hsub : (S : Set C) ⊆ c '' V(H) := by
      simpa [P] using Finset.coe_subset.mpr hS.1
    have hSnc : (S : Set C).ncard = k := by
      rw [Set.ncard_coe_finset, hS.2]
    obtain ⟨e, he, hce⟩ := hc.2.2 S hsub S.finite_toSet hSnc
    exact ⟨e, (Set.Finite.mem_toFinset hE).mpr he, hce⟩
  let witness : Finset C → Set V := fun S ↦
    if hS : S ∈ P.powersetCard k then (hmem S hS).choose else ∅
  have hmaps : Set.MapsTo witness (P.powersetCard k : Set (Finset C)) (E₀ : Set (Set V)) := by
    intro S hS
    simp only [Finset.mem_coe] at hS
    change witness S ∈ E₀
    simp only [witness, hS, dite_true]
    exact (hmem S hS).choose_spec.1
  have hinj : Set.InjOn witness (P.powersetCard k : Set (Finset C)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe] at hS₁ hS₂
    have hw₁ := (hmem S₁ hS₁).choose_spec
    have hw₂ := (hmem S₂ hS₂).choose_spec
    have heq' : (hmem S₁ hS₁).choose = (hmem S₂ hS₂).choose := by
      simpa only [witness, hS₁, hS₂, dite_true] using heq
    have he₁ : (hmem S₁ hS₁).choose ∈ E(H) := (Set.Finite.mem_toFinset hE).mp hw₁.1
    have he₂ : (hmem S₂ hS₂).choose ∈ E(H) := (Set.Finite.mem_toFinset hE).mp hw₂.1
    have h₁_card : (c '' (hmem S₁ hS₁).choose).ncard = k := by
      rw [(hc.2.1 _ he₁).ncard_image, hu.ncard_eq he₁]
    have h₂_card : (c '' (hmem S₂ hS₂).choose).ncard = k := by
      rw [(hc.2.1 _ he₂).ncard_image, hu.ncard_eq he₂]
    have h₁_fin : (c '' (hmem S₁ hS₁).choose).Finite := (hu.finite_of_mem he₁).image c
    have h₂_fin : (c '' (hmem S₂ hS₂).choose).Finite := (hu.finite_of_mem he₂).image c
    have hS₁_card : (S₁ : Set C).ncard = k := by
      rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hS₁).2]
    have hS₂_card : (S₂ : Set C).ncard = k := by
      rw [Set.ncard_coe_finset, (Finset.mem_powersetCard.mp hS₂).2]
    have eq₁ : (S₁ : Set C) = c '' (hmem S₁ hS₁).choose :=
      Set.eq_of_subset_of_ncard_le hw₁.2 (by omega) h₁_fin
    have eq₂ : (S₂ : Set C) = c '' (hmem S₂ hS₂).choose :=
      Set.eq_of_subset_of_ncard_le hw₂.2 (by omega) h₂_fin
    exact Finset.coe_injective (eq₁.trans (by rw [heq', ← eq₂]))
  have hle := Finset.card_le_card_of_injOn witness hmaps hinj
  rw [Finset.card_powersetCard, hPcard, hEcard] at hle
  exact hle

/-- Transversal obstruction: on a `k`-uniform hypergraph `H` admitting a complete `t`-coloring
`c`, no vertex cover `X` of `H` can use at most `m` colors whenever `k + m ≤ t`. -/
theorem IsCompleteColoring.not_isVertexCover_of_encard_image_add_le {C : Type*} {H : Hypergraph V}
    {k t m : ℕ} {c : V → C} (hu : H.IsUniform k) (hc : H.IsCompleteColoring k t c)
    {X : Set V} (hcov : H.IsVertexCover X) (hX : (c '' X).encard ≤ (m : ℕ∞))
    (hkt : k + m ≤ t) : False := by
  classical
  have hfinV : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.1
  have hncV : (c '' V(H)).ncard = t := by
    rw [Set.ncard_def, hc.1, ENat.toNat_natCast]
  have hfinX : (c '' X).Finite := Set.finite_of_encard_le_coe hX
  have hncX : (c '' X).ncard ≤ m := by
    have h1 : ((c '' X).ncard : ℕ∞) = (c '' X).encard := hfinX.cast_ncard_eq
    exact Nat.cast_le.mp (h1.symm ▸ hX)
  let diff : Finset C := hfinV.toFinset \ hfinX.toFinset
  have hcard_diff : k ≤ diff.card := by
    have hsubU : hfinV.toFinset ⊆ diff ∪ hfinX.toFinset := fun x hx ↦ by
      by_cases hx2 : x ∈ hfinX.toFinset
      · exact Finset.mem_union_right _ hx2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩)
    have hle : hfinV.toFinset.card ≤ diff.card + hfinX.toFinset.card :=
      (Finset.card_le_card hsubU).trans (Finset.card_union_le diff hfinX.toFinset)
    have hv : hfinV.toFinset.card = t := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hncV]
    have hx : hfinX.toFinset.card ≤ m := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hncX
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_diff
  have hSsubV : (S : Set C) ⊆ c '' V(H) := fun y hy ↦ by
    have hy' := Finset.mem_sdiff.mp (hSsub hy)
    exact (Set.Finite.mem_toFinset hfinV).mp hy'.1
  have hSnc : (S : Set C).ncard = k := by
    rw [Set.ncard_coe_finset, hScard]
  obtain ⟨e, he, hce⟩ := hc.2.2 S hSsubV S.finite_toSet hSnc
  have hefin : (c '' e).Finite := (hu.finite_of_mem he).image c
  have henc : (c '' e).ncard ≤ k :=
    (Set.ncard_image_le (hu.finite_of_mem he)).trans_eq (hu.ncard_eq he)
  have hSeq : (S : Set C) = c '' e := Set.eq_of_subset_of_ncard_le hce (by omega) hefin
  obtain ⟨v, hve, hvX⟩ := hcov e he
  have hvinS : c v ∈ S := Finset.mem_coe.mp (hSeq ▸ ⟨v, hve, rfl⟩)
  have hvinX : c v ∈ hfinX.toFinset := (Set.Finite.mem_toFinset hfinX).mpr ⟨v, hvX, rfl⟩
  exact (Finset.mem_sdiff.mp (hSsub hvinS)).2 hvinX

/-- A hypergraph `H` *has a complete `t`-coloring* at uniformity parameter `k` if it admits a
complete `t`-coloring into `ℕ`. -/
@[expose] def HasCompleteColoring (H : Hypergraph V) (k t : ℕ) : Prop :=
  ∃ c : V → ℕ, H.IsCompleteColoring k t c

/-- Definitional unfolding of `Hypergraph.HasCompleteColoring`. -/
lemma hasCompleteColoring_def (H : Hypergraph V) (k t : ℕ) :
    H.HasCompleteColoring k t ↔ ∃ c : V → ℕ, H.IsCompleteColoring k t c := Iff.rfl

/-- Any complete `t`-coloring over an arbitrary palette `C` witnesses
`H.HasCompleteColoring k t`. -/
theorem hasCompleteColoring_of_isCompleteColoring {C : Type*} {H : Hypergraph V} {k t : ℕ}
    {c : V → C} (hc : H.IsCompleteColoring k t c) : H.HasCompleteColoring k t := by
  classical
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.1
  have henc : (c '' V(H)).encard = (Set.Iio t).encard := hc.1.trans (Set.Nat.encard_range t).symm
  obtain ⟨f, hbij⟩ := hfin.exists_bijOn_of_encard_eq henc
  exact ⟨f ∘ c, hc.comp_of_injOn hbij.injOn⟩

/-- Finite-palette characterization of `HasCompleteColoring` for `1 ≤ t`. -/
theorem hasCompleteColoring_iff_fin {H : Hypergraph V} {k t : ℕ} (ht : 1 ≤ t) :
    H.HasCompleteColoring k t ↔ ∃ c : V → Fin t, H.IsCompleteColoring k t c := by
  classical
  refine ⟨?_, fun ⟨c, hc⟩ ↦ hasCompleteColoring_of_isCompleteColoring hc⟩
  rintro ⟨c, hc⟩
  have hfin : (c '' V(H)).Finite := Set.finite_of_encard_eq_coe hc.1
  have henc : (c '' V(H)).encard = (Set.Iio t).encard := hc.1.trans (Set.Nat.encard_range t).symm
  obtain ⟨f, hbij⟩ := hfin.exists_bijOn_of_encard_eq henc
  have hc' := hc.comp_of_injOn hbij.injOn
  let d : V → Fin t := fun v ↦
    if hv : v ∈ V(H) then ⟨f (c v), hbij.mapsTo ⟨v, hv, rfl⟩⟩ else ⟨0, ht⟩
  let g : ℕ → Fin t := fun n ↦ if hn : n < t then ⟨n, hn⟩ else ⟨0, ht⟩
  refine ⟨d, (hc'.comp_of_injOn (f := g) fun a ha b hb hab ↦ ?_).congr fun v hv ↦ ?_⟩
  · have ha' : a < t := by
      have ha'' : a ∈ (f ∘ c) '' V(H) := ha
      rw [Set.image_comp, hbij.image_eq] at ha''
      exact ha''
    have hb' : b < t := by
      have hb'' : b ∈ (f ∘ c) '' V(H) := hb
      rw [Set.image_comp, hbij.image_eq] at hb''
      exact hb''
    simp only [g, ha', hb', dite_true] at hab
    exact congrArg Fin.val hab
  · have hlt : f (c v) < t := hbij.mapsTo ⟨v, hv, rfl⟩
    simp only [Function.comp_apply, g, d, hlt, hv, dite_true]

/-- The *achromatic number* `ψ(H)` of a hypergraph `H` at uniformity parameter `k`: the maximum
`t` for which `H` admits a complete `t`-coloring, or `0` if none exists. -/
@[expose] noncomputable def achromaticNumber (H : Hypergraph V) (k : ℕ) : ℕ :=
  sSup {t : ℕ | H.HasCompleteColoring k t}

/-- Definitional unfolding of `Hypergraph.achromaticNumber`. -/
lemma achromaticNumber_def (H : Hypergraph V) (k : ℕ) :
    H.achromaticNumber k = sSup {t : ℕ | H.HasCompleteColoring k t} := rfl

/-- When `V(H)` is finite, any complete `t`-coloring satisfies `t ≤ H.achromaticNumber k`. -/
theorem le_achromaticNumber {H : Hypergraph V} {k t : ℕ} (hV : V(H).Finite)
    (hc : H.HasCompleteColoring k t) : t ≤ H.achromaticNumber k := by
  have hbdd : BddAbove {s : ℕ | H.HasCompleteColoring k s} :=
    ⟨H.order, fun s ⟨_, hs⟩ ↦ hs.le_order hV⟩
  exact le_csSup hbdd hc

/-- If every complete coloring of `H` at rank `k` uses at most `t` colors, then
`H.achromaticNumber k ≤ t`. -/
theorem achromaticNumber_le_of_forall {H : Hypergraph V} {k t : ℕ}
    (h : ∀ s : ℕ, H.HasCompleteColoring k s → s ≤ t) : H.achromaticNumber k ≤ t := by
  rcases Set.eq_empty_or_nonempty {s : ℕ | H.HasCompleteColoring k s} with hemp | hne
  · rw [achromaticNumber_def, hemp, sSup_empty, Nat.bot_eq_zero]
    exact Nat.zero_le _
  · exact csSup_le hne h

/-- If `H` is `k`-uniform with finite hyperedge set and `H.size < (t + 1).choose k`, then
`H.achromaticNumber k ≤ t`. -/
theorem IsUniform.achromaticNumber_le_of_size_lt_choose {H : Hypergraph V} {k t : ℕ}
    (hu : H.IsUniform k) (hE : E(H).Finite) (hlt : H.size < (t + 1).choose k) :
    H.achromaticNumber k ≤ t := by
  refine achromaticNumber_le_of_forall fun s ⟨_, hc⟩ ↦ ?_
  by_contra hgt
  have hts : t + 1 ≤ s := by omega
  have h1 := Nat.choose_le_choose k hts
  have h2 := hc.choose_le_size hu hE
  omega

/-- When `V(H)` is finite, `H.achromaticNumber k ≤ H.order`. -/
theorem achromaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) (k : ℕ) :
    H.achromaticNumber k ≤ H.order :=
  achromaticNumber_le_of_forall fun _ ⟨_, hc⟩ ↦ hc.le_order hV

/-- When `V(H)` is finite and `H` admits at least one complete coloring, `H` admits a complete
`H.achromaticNumber k`-coloring. -/
theorem hasCompleteColoring_achromaticNumber {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hne : ∃ t : ℕ, H.HasCompleteColoring k t) :
    H.HasCompleteColoring k (H.achromaticNumber k) := by
  have hfin : {s : ℕ | H.HasCompleteColoring k s}.Finite :=
    (Set.finite_Iic H.order).subset fun _ ⟨_, hc⟩ ↦ hc.le_order hV
  exact Set.Nonempty.csSup_mem (s := {s : ℕ | H.HasCompleteColoring k s}) hne hfin

/-- If `H` has no complete coloring at parameter `k`, then `H.achromaticNumber k = 0`. -/
theorem achromaticNumber_eq_zero_of_not_exists {H : Hypergraph V} {k : ℕ}
    (h : ¬ ∃ t : ℕ, H.HasCompleteColoring k t) : H.achromaticNumber k = 0 := by
  have hemp : {t : ℕ | H.HasCompleteColoring k t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun t ht ↦ h ⟨t, ht⟩
  rw [achromaticNumber_def, hemp, sSup_empty, Nat.bot_eq_zero]

/-- When `V(H)` is finite and `H` admits a complete coloring, `H.strongChromaticNumber ≤
H.achromaticNumber k`. -/
theorem strongChromaticNumber_le_achromaticNumber {H : Hypergraph V} {k : ℕ} (hV : V(H).Finite)
    (hne : ∃ t : ℕ, H.HasCompleteColoring k t) :
    H.strongChromaticNumber ≤ H.achromaticNumber k := by
  obtain ⟨_, hc⟩ := hasCompleteColoring_achromaticNumber hV hne
  exact hc.strongChromaticNumber_le

/-- A hypergraph `H` satisfies the *complete coloring interpolation property* (at parameter `k`)
if whenever `H` has a complete `s`-coloring with `χ(H) ≤ s < t ≤ ψ(H)`, `H` also admits a
complete `t`-coloring. -/
@[expose] def HasCompleteInterpolation (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ s t : ℕ, H.HasCompleteColoring k s → H.strongChromaticNumber ≤ s →
    s < t → t ≤ H.achromaticNumber k → H.HasCompleteColoring k t

/-- Definitional unfolding of `Hypergraph.HasCompleteInterpolation`. -/
lemma hasCompleteInterpolation_def (H : Hypergraph V) (k : ℕ) :
    H.HasCompleteInterpolation k ↔
      ∀ s t : ℕ, H.HasCompleteColoring k s → H.strongChromaticNumber ≤ s →
        s < t → t ≤ H.achromaticNumber k → H.HasCompleteColoring k t :=
  Iff.rfl

end CompleteColoring

end Hypergraph

namespace SimpleGraph

section GraphCompleteColoring

variable {V : Type*}

/-- A vertex map `c : V → C` is a *complete `t`-coloring* of a simple graph `G` if `c` is a
proper coloring of `G` using `t` colors such that every pair of distinct used colors joins two
adjacent vertices of `G`. -/
@[expose] def IsCompleteColoring {C : Type*} (G : SimpleGraph V) (t : ℕ) (c : V → C) : Prop :=
  (Set.range c).encard = (t : ℕ∞) ∧ (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
    ∀ a ∈ Set.range c, ∀ b ∈ Set.range c, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b

/-- Definitional unfolding of `SimpleGraph.IsCompleteColoring`. -/
lemma isCompleteColoring_def {C : Type*} (G : SimpleGraph V) (t : ℕ) (c : V → C) :
    G.IsCompleteColoring t c ↔
      (Set.range c).encard = (t : ℕ∞) ∧ (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ a ∈ Set.range c, ∀ b ∈ Set.range c, a ≠ b → ∃ u v : V, G.Adj u v ∧ c u = a ∧ c v = b :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsCompleteColoring` via the `2`-uniform hypergraph
`G.toUniformHypergraph.toHypergraph`. -/
theorem isCompleteColoring_iff_hypergraph {C : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {c : V → C} :
    G.IsCompleteColoring t c ↔ G.toUniformHypergraph.toHypergraph.IsCompleteColoring 2 t c := by
  rw [isCompleteColoring_def, Hypergraph.isCompleteColoring_def]
  simp only [TauCeti.UniformHypergraph.toHypergraph_vertexSet, Set.image_univ]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun hvalid e he u hu v hv heq ↦ ?_, fun hs u v hadj ↦ ?_⟩
    · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨f, hf, rfl⟩ := he
      rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff] at hf
      by_contra hne
      exact hvalid (hf.1 (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hne) heq
    · have hed : ({u, v} : Set V) ∈ G.toUniformHypergraph.toHypergraph.edgeSet := by
        rw [← Finset.coe_pair, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
          SimpleGraph.insert_mem_toUniformHypergraph_edges]
        exact hadj
      exact fun heq ↦ G.ne_of_adj hadj (hs {u, v} hed (by simp) (by simp) heq)
  · refine ⟨fun hadj S hS hSf hSc ↦ ?_, fun hS a ha b hb hab ↦ ?_⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hSc
      obtain ⟨u, v, huv, hcu, hcv⟩ := hadj a (hS (by simp)) b (hS (by simp)) hab
      refine ⟨({u, v} : Finset V), ?_, ?_⟩
      · rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
          SimpleGraph.insert_mem_toUniformHypergraph_edges]
        exact huv
      · simp [hcu, hcv]
    · have hsub : ({a, b} : Set C) ⊆ Set.range c := by
        rintro x (rfl | rfl) <;> assumption
      have hcard : ({a, b} : Set C).ncard = 2 := Set.ncard_pair hab
      obtain ⟨e, he, hce⟩ := hS {a, b} hsub (Set.toFinite _) hcard
      obtain ⟨u, hue, hua⟩ := hce (by simp : a ∈ ({a, b} : Set C))
      obtain ⟨v, hve, hvb⟩ := hce (by simp : b ∈ ({a, b} : Set C))
      have hune : u ≠ v := fun h ↦ hab (hua.symm.trans (h ▸ hvb))
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
      obtain ⟨f, hf, rfl⟩ := he
      rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff] at hf
      exact ⟨u, v, hf.1 hue hve hune, hua, hvb⟩

/-- A simple graph `G` *has a complete `t`-coloring* if there exists a complete `t`-coloring of `G`
into `ℕ`. -/
@[expose] def HasCompleteColoring (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ c : V → ℕ, G.IsCompleteColoring t c

/-- Definitional unfolding of `SimpleGraph.HasCompleteColoring`. -/
lemma hasCompleteColoring_def (G : SimpleGraph V) (t : ℕ) :
    G.HasCompleteColoring t ↔ ∃ c : V → ℕ, G.IsCompleteColoring t c := Iff.rfl

/-- Equivalence between `SimpleGraph.HasCompleteColoring` and
`Hypergraph.HasCompleteColoring` on `G.toUniformHypergraph.toHypergraph`. -/
theorem hasCompleteColoring_iff_hypergraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} :
    G.HasCompleteColoring t ↔ G.toUniformHypergraph.toHypergraph.HasCompleteColoring 2 t :=
  exists_congr fun _ ↦ isCompleteColoring_iff_hypergraph

/-- The *complete achromatic number* `ψ(G)` of a simple graph `G`: the maximum `t` in `ℕ` for
which `G` admits a complete `t`-coloring (`0` if unbounded or empty). -/
@[expose] noncomputable def completeAchromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | G.HasCompleteColoring t}

/-- Definitional unfolding of `SimpleGraph.completeAchromaticNumber`. -/
lemma completeAchromaticNumber_def (G : SimpleGraph V) :
    G.completeAchromaticNumber = sSup {t : ℕ | G.HasCompleteColoring t} := rfl

/-- Equality between `SimpleGraph.completeAchromaticNumber` and `Hypergraph.achromaticNumber` on
`G.toUniformHypergraph.toHypergraph`. -/
theorem completeAchromaticNumber_eq_hypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.completeAchromaticNumber = G.toUniformHypergraph.toHypergraph.achromaticNumber 2 := by
  simp only [completeAchromaticNumber, hasCompleteColoring_iff_hypergraph]
  rfl

private lemma isRainbowColoring_toHypergraph_iff {C : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → C} :
    G.toUniformHypergraph.toHypergraph.IsRainbowColoring c ↔
      ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  refine ⟨fun hs u v hadj ↦ ?_, fun hvalid e he u hu v hv heq ↦ ?_⟩
  · have hed : ({u, v} : Set V) ∈ G.toUniformHypergraph.toHypergraph.edgeSet := by
      rw [← Finset.coe_pair, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
        SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact hadj
    exact fun heq ↦ G.ne_of_adj hadj (hs {u, v} hed (by simp) (by simp) heq)
  · rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at he
    obtain ⟨f, hf, rfl⟩ := he
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff] at hf
    by_contra hne
    exact hvalid (hf.1 (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) hne) heq

private lemma isKRainbowColorable_toHypergraph_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} :
    G.toUniformHypergraph.toHypergraph.IsKRainbowColorable t ↔ G.Colorable t := by
  by_cases ht : t = 0
  · subst ht
    simp only [Hypergraph.isKRainbowColorable_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet,
      Set.image_univ, SimpleGraph.colorable_zero_iff]
    constructor
    · rintro ⟨c, h, _⟩
      have hemp : Set.range c = ∅ := Set.eq_empty_of_subset h (by ext x; simp)
      exact Set.range_eq_empty_iff.mp hemp
    · intro h
      refine ⟨fun x ↦ h.elim x, ?_, fun _ _ u _ ↦ h.elim u⟩
      rw [Set.range_eq_empty_iff.mpr h]
      exact Set.empty_subset _
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    rw [Hypergraph.isKRainbowColorable_iff_fin ht1]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨SimpleGraph.Coloring.mk c fun {_ _} h ↦ isRainbowColoring_toHypergraph_iff.mp hc h⟩
    · rintro ⟨C⟩
      exact ⟨C, isRainbowColoring_toHypergraph_iff.mpr fun _ _ h ↦ C.valid h⟩

/-- On a finite vertex type, `G.toUniformHypergraph.toHypergraph.strongChromaticNumber` equals
`G.chromaticNumber.toNat`. -/
theorem strongChromaticNumber_toHypergraph_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toUniformHypergraph.toHypergraph.strongChromaticNumber = G.chromaticNumber.toNat := by
  have hcol : G.Colorable (Fintype.card V) :=
    ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
  rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast, Hypergraph.strongChromaticNumber_def]
  simp only [isKRainbowColorable_toHypergraph_iff]

/-- Every minimal proper coloring of a finite simple graph is a complete coloring. -/
theorem isCompleteColoring_of_chromaticNumber [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hm : m = G.chromaticNumber.toNat) (C : G.Coloring (Fin m)) :
    G.IsCompleteColoring m C := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hcol : G.Colorable (Fintype.card V) :=
    ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
  have hm_min : ∀ n, G.Colorable n → m ≤ n := fun n hn ↦ by
    rw [hm]
    have hle : G.chromaticNumber ≤ n := by
      rw [hcol.chromaticNumber_eq_sInf]
      exact Nat.cast_le.mpr (Nat.sInf_le hn)
    exact ENat.toNat_le_of_le_natCast hle
  by_cases hm0 : m = 0
  · subst hm0
    have : IsEmpty V := Function.isEmpty C
    refine ⟨?_, fun _ _ h ↦ C.valid h, fun a ha ↦ by simp at ha⟩
    simp [Set.range_eq_empty]
  · have hsurj : Function.Surjective C := by
      intro a
      by_contra hna
      have ha_ne : ∀ v : V, C v ≠ a := fun v h ↦ hna ⟨v, h⟩
      let g : {x : Fin m // x ≠ a} ≃ Fin (m - 1) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
      let C' : G.Coloring (Fin (m - 1)) :=
        SimpleGraph.Coloring.mk (fun v ↦ g ⟨C v, ha_ne v⟩) fun {u v} huv ↦
          g.injective.ne (Subtype.coe_ne_coe.mp (C.valid huv))
      have hle := hm_min (m - 1) ⟨C'⟩
      omega
    refine ⟨?_, fun _ _ h ↦ C.valid h, fun a _ b _ hab ↦ ?_⟩
    · rw [Set.range_eq_univ.mpr hsurj, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    · by_contra hno
      push Not at hno
      let merge : Fin m → Fin m := fun x ↦ if x = b then a else x
      have hne_b : ∀ v : V, merge (C v) ≠ b := fun v ↦ by
        simp only [merge]
        split_ifs with h
        · exact hab
        · exact h
      let g : {x : Fin m // x ≠ b} ≃ Fin (m - 1) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
      let C' : G.Coloring (Fin (m - 1)) :=
        SimpleGraph.Coloring.mk (fun v ↦ g ⟨merge (C v), hne_b v⟩) fun {u v} huv ↦ by
          apply g.injective.ne
          intro hsub
          have h1 : merge (C u) = merge (C v) := congrArg Subtype.val hsub
          dsimp only [merge] at h1
          split_ifs at h1 with hu hv hv
          · exact C.valid huv (hu.trans hv.symm)
          · exact hno v u huv.symm h1.symm hu
          · exact hno u v huv h1 hv
          · exact C.valid huv h1
      have hle := hm_min (m - 1) ⟨C'⟩
      omega

private lemma harary_induction :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      ∀ r t : ℕ, G.HasCompleteColoring r → G.chromaticNumber.toNat ≤ t → t ≤ r →
        G.HasCompleteColoring t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard r t hr hχt htr
    classical
    rcases eq_or_lt_of_le hχt with rfl | hχlt
    · have hcol : G.Colorable (Fintype.card V) :=
        ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
      have hex : G.Colorable G.chromaticNumber.toNat := by
        rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
        exact Nat.sInf_mem (s := {n' : ℕ | G.Colorable n'}) ⟨Fintype.card V, hcol⟩
      obtain ⟨C⟩ := hex
      have hcomp := isCompleteColoring_of_chromaticNumber rfl C
      refine ⟨Fin.val ∘ C, ?_, fun _ _ h ↦ Fin.val_injective.ne (hcomp.2.1 h),
        fun a ha b hb hab ↦ ?_⟩
      · rw [Set.range_comp, Fin.val_injective.injOn.encard_image, hcomp.1]
      · rw [Set.range_comp] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨u, v, huv, rfl, rfl⟩ :=
          hcomp.2.2 a' ha' b' hb' (fun h ↦ hab (congrArg Fin.val h))
        exact ⟨u, v, huv, rfl, rfl⟩
    · have ht0 : t ≠ 0 := by omega
      obtain ⟨cr, hcr⟩ := hr
      have hcr_le : r ≤ Fintype.card V := by
        have hnc : (Set.range cr).ncard = r := by
          rw [Set.ncard_def, hcr.1, ENat.toNat_natCast]
        rw [← hnc, ← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
      rcases eq_or_lt_of_le hcr_le with rfl | hrlt
      · have hcard_range : (Set.range cr).ncard = Fintype.card V := by
          rw [Set.ncard_def, hcr.1, ENat.toNat_natCast]
        have hinj : Function.Injective cr := by
          rw [← Set.injOn_univ]
          exact Set.injOn_of_ncard_image_eq (by simp [hcard_range]) Set.finite_univ
        have hG_top : G = ⊤ := by
          ext u v
          refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩
          have hne : cr u ≠ cr v := hinj.ne huv
          obtain ⟨u', v', hu'v', hcu, hcv⟩ := hcr.2.2 (cr u) ⟨u, rfl⟩ (cr v) ⟨v, rfl⟩ hne
          rw [hinj hcu, hinj hcv] at hu'v'
          exact hu'v'
        have hχ_eq : G.chromaticNumber.toNat = Fintype.card V := by
          have hle := G.le_chromaticNumber_of_pairwise_adj (n := Fintype.card V)
            (f := id) Nat.card_eq_fintype_card.symm.le fun u v huv ↦ by
              rw [hG_top]; exact huv
          have hcol : G.Colorable (Fintype.card V) :=
            ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
          rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
          refine le_antisymm (Nat.sInf_le hcol) ?_
          rw [hcol.chromaticNumber_eq_sInf, Nat.cast_le] at hle
          exact hle
        omega
      · have hnotinj : ¬ Function.Injective cr := by
          intro hinj
          have hcard_range : (Set.range cr).ncard = Fintype.card V := by
            rw [← Set.image_univ, hinj.injOn.ncard_image, Set.ncard_univ,
              Nat.card_eq_fintype_card]
          have hcard_r : (Set.range cr).ncard = r := by
            rw [Set.ncard_def, hcr.1, ENat.toNat_natCast]
          omega
        rw [Function.not_injective_iff] at hnotinj
        obtain ⟨u, v, hcuv, huv⟩ := hnotinj
        let V' := {x : V // x ≠ v}
        let G' : SimpleGraph V' :=
          { Adj := fun x y ↦
              x ≠ y ∧ (G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val) ∨ (y.val = u ∧
                  G.Adj x.val v))
            symm := ⟨fun x y ⟨hne, h⟩ ↦ ⟨hne.symm, by
              rcases h with h | ⟨hx, hy⟩ | ⟨hy, hx⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨hx, hy.symm⟩)
              · exact Or.inr (Or.inl ⟨hy, hx.symm⟩)⟩⟩
            loopless := ⟨fun x h ↦ h.1 rfl⟩ }
        let u' : V' := ⟨u, huv⟩
        let lift : V → V' := fun x ↦ if hx : x = v then u' else ⟨x, hx⟩
        have hnuv : ¬ G.Adj u v := fun h ↦ hcr.2.1 h hcuv
        have hlift_apply_ne : ∀ {x : V} (hx : x ≠ v), lift x = ⟨x, hx⟩ := fun hx ↦ by
          simp [lift, hx]
        have hlift_v : lift v = u' := by simp [lift]
        have hlift_adj : ∀ {x y : V}, G.Adj x y → G'.Adj (lift x) (lift y) := by
          intro x y hxy
          by_cases hxv : x = v
          · have hyv : y ≠ v := hxv ▸ (G.ne_of_adj hxy).symm
            have hyu : u ≠ y := fun h ↦ hnuv (h ▸ hxv ▸ hxy.symm)
            rw [hxv, hlift_v, hlift_apply_ne hyv]
            exact ⟨fun h ↦ hyu (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, hxv ▸ hxy⟩)⟩
          · by_cases hyv : y = v
            · have hxu : x ≠ u := fun h ↦ hnuv (h ▸ hyv ▸ hxy)
              rw [hyv, hlift_v, hlift_apply_ne hxv]
              exact ⟨fun h ↦ hxu (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hyv ▸ hxy⟩)⟩
            · rw [hlift_apply_ne hxv, hlift_apply_ne hyv]
              exact ⟨fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h), Or.inl hxy⟩
        have hcr' : G'.IsCompleteColoring r (fun x : V' ↦ cr x.val) := by
          have hrange' : Set.range (fun x : V' ↦ cr x.val) = Set.range cr := by
            ext a
            simp only [Set.mem_range]
            refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
            by_cases hxv : x = v
            · exact ⟨u', hcuv.trans (hxv ▸ hx)⟩
            · exact ⟨⟨x, hxv⟩, hx⟩
          refine ⟨hrange' ▸ hcr.1, fun x y ⟨_, hxy⟩ ↦ ?_, fun a ha b hb hab ↦ ?_⟩
          · rcases hxy with h | ⟨hx, hy⟩ | ⟨hy, hx⟩
            · exact hcr.2.1 h
            · dsimp only; rw [hx, hcuv]; exact hcr.2.1 hy
            · dsimp only; rw [hy, hcuv]; exact hcr.2.1 hx
          · rw [hrange'] at ha hb
            obtain ⟨x, y, hxy, hcx, hcy⟩ := hcr.2.2 a ha b hb hab
            refine ⟨lift x, lift y, hlift_adj hxy, ?_, ?_⟩
            · dsimp only
              by_cases hxv : x = v
              · rw [hxv, hlift_v]; exact hcuv.trans (hxv ▸ hcx)
              · rw [hlift_apply_ne hxv]; exact hcx
            · dsimp only
              by_cases hyv : y = v
              · rw [hyv, hlift_v]; exact hcuv.trans (hyv ▸ hcy)
              · rw [hlift_apply_ne hyv]; exact hcy
        have hχG'_le : G'.chromaticNumber.toNat ≤ G.chromaticNumber.toNat + 1 := by
          have hcolG : G.Colorable (Fintype.card V) :=
            ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
          obtain ⟨CG⟩ : G.Colorable G.chromaticNumber.toNat := by
            rw [hcolG.chromaticNumber_eq_sInf, ENat.toNat_natCast]
            exact Nat.sInf_mem (s := {n' : ℕ | G.Colorable n'}) ⟨Fintype.card V, hcolG⟩
          let χ := G.chromaticNumber.toNat
          let CG' : G'.Coloring (Fin (χ + 1)) :=
            SimpleGraph.Coloring.mk
              (fun x : V' ↦ if x.val = u then Fin.last χ else (CG x.val).castSucc)
              fun {x y} ⟨hne, hxy⟩ ↦ by
                split_ifs with hx hy hy
                · exact absurd (Subtype.ext (hx.trans hy.symm)) hne
                · exact (Fin.castSucc_lt_last (CG y.val)).ne'
                · exact (Fin.castSucc_lt_last (CG x.val)).ne
                · rcases hxy with h | ⟨hxu, _⟩ | ⟨hyu, _⟩
                  · exact (Fin.castSucc_injective _).ne (CG.valid h)
                  · exact absurd hxu hx
                  · exact absurd hyu hy
          have hcolG' : G'.Colorable (Fintype.card V') :=
            ⟨G'.recolorOfEmbedding (Fintype.equivFin V').toEmbedding G'.selfColoring⟩
          rw [hcolG'.chromaticNumber_eq_sInf, ENat.toNat_natCast]
          exact Nat.sInf_le ⟨CG'⟩
        have hcardV' : Fintype.card V' < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := v) (by simp)
        obtain ⟨d', hd'⟩ := ih (Fintype.card V') hcardV' V' G' rfl r t ⟨_, hcr'⟩ (by omega) htr
        refine ⟨fun x ↦ d' (lift x), ?_, fun x y hxy ↦ hd'.2.1 (hlift_adj hxy), ?_⟩
        · have hrange_d : Set.range (fun x ↦ d' (lift x)) = Set.range d' := by
            ext a
            simp only [Set.mem_range]
            refine ⟨fun ⟨x, hx⟩ ↦ ⟨lift x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.val, by rw [hlift_apply_ne
                x.property, hx]⟩⟩
          rw [hrange_d]
          exact hd'.1
        · intro a ha b hb hab
          have ha' : a ∈ Set.range d' := by
            obtain ⟨x, rfl⟩ := ha; exact ⟨lift x, rfl⟩
          have hb' : b ∈ Set.range d' := by
            obtain ⟨x, rfl⟩ := hb; exact ⟨lift x, rfl⟩
          obtain ⟨x', y', hx'y', hdx, hdy⟩ := hd'.2.2 a ha' b hb' hab
          rcases hx'y'.2 with h | ⟨hx'u, hy'v⟩ | ⟨hy'u, hx'v⟩
          · refine ⟨x'.val, y'.val, h, ?_, ?_⟩
            · dsimp only; rw [hlift_apply_ne x'.property]; exact hdx
            · dsimp only; rw [hlift_apply_ne y'.property]; exact hdy
          · refine ⟨v, y'.val, hy'v, ?_, ?_⟩
            · dsimp only; rw [hlift_v]
              rwa [show x' = u' from Subtype.ext hx'u] at hdx
            · dsimp only; rw [hlift_apply_ne y'.property]; exact hdy
          · refine ⟨x'.val, v, hx'v, ?_, ?_⟩
            · dsimp only; rw [hlift_apply_ne x'.property]; exact hdx
            · dsimp only; rw [hlift_v]
              rwa [show y' = u' from Subtype.ext hy'u] at hdy

/-- **Harary--Hedetniemi--Prins Interpolation Theorem (1967).** Every finite simple graph `G`
admits a complete `t`-coloring for every integer `t` satisfying `χ(G) ≤ t ≤ ψ(G)`. -/
theorem harary_hedetniemi_prins [Finite V] (G : SimpleGraph V) (t : ℕ)
    (hχt : G.chromaticNumber.toNat ≤ t) (htψ : t ≤ G.completeAchromaticNumber) :
    G.HasCompleteColoring t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hcol : G.Colorable (Fintype.card V) :=
    ⟨G.recolorOfEmbedding (Fintype.equivFin V).toEmbedding G.selfColoring⟩
  have hex_χ : G.Colorable G.chromaticNumber.toNat := by
    rw [hcol.chromaticNumber_eq_sInf, ENat.toNat_natCast]
    exact Nat.sInf_mem (s := {n' : ℕ | G.Colorable n'}) ⟨Fintype.card V, hcol⟩
  obtain ⟨C⟩ := hex_χ
  have hcomp_χ : G.HasCompleteColoring G.chromaticNumber.toNat :=
    ⟨Fin.val ∘ C, by
      have hc := isCompleteColoring_of_chromaticNumber rfl C
      refine ⟨?_, fun _ _ h ↦ Fin.val_injective.ne (hc.2.1 h), fun a ha b hb hab ↦ ?_⟩
      · rw [Set.range_comp, Fin.val_injective.injOn.encard_image, hc.1]
      · rw [Set.range_comp] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨u, v, huv, rfl, rfl⟩ := hc.2.2 a' ha' b' hb' (fun h ↦ hab (congrArg Fin.val h))
        exact ⟨u, v, huv, rfl, rfl⟩⟩
  have hne : {s : ℕ | G.HasCompleteColoring s}.Nonempty := ⟨G.chromaticNumber.toNat, hcomp_χ⟩
  have hfin : {s : ℕ | G.HasCompleteColoring s}.Finite := by
    refine (Set.finite_Iic (Fintype.card V)).subset fun s ⟨cs, hcs⟩ ↦ ?_
    have hnc : (Set.range cs).ncard = s := by
      rw [Set.ncard_def, hcs.1, ENat.toNat_natCast]
    rw [Set.mem_Iic, ← hnc, ← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hψ : G.HasCompleteColoring G.completeAchromaticNumber :=
    Set.Nonempty.csSup_mem (s := {s : ℕ | G.HasCompleteColoring s}) hne hfin
  exact harary_induction (Fintype.card V) V G rfl G.completeAchromaticNumber t hψ hχt htψ

end GraphCompleteColoring

section NonVacuityWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsCompleteColoring`, `HasCompleteColoring`,
`strongChromaticNumber`, and `achromaticNumber` on the `3`-uniform single edge `Fin 3` and the
`4`-vertex path graph. -/
theorem exists_completeColoring_and_interpolation_witnesses :
    ∃ (H : Hypergraph (Fin 3)) (c₃ c₂ : Fin 3 → ℕ),
      H.IsUniform 3 ∧
      H.IsCompleteColoring 3 3 c₃ ∧
      ¬ H.IsCompleteColoring 3 2 c₂ ∧
      H.strongChromaticNumber = 3 ∧
      H.achromaticNumber 3 = 3 ∧
      (SimpleGraph.pathGraph 4).HasCompleteColoring 2 ∧
      (SimpleGraph.pathGraph 4).HasCompleteColoring 3 := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1, 2}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let c₃ : Fin 3 → ℕ := Fin.val
  let c₂ : Fin 3 → ℕ := fun i ↦ if i = 0 then 0 else 1
  have hu : H.IsUniform 3 := by
    rintro e rfl
    refine ⟨Set.toFinite _, ?_⟩
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hc₃ : H.IsCompleteColoring 3 3 c₃ := by
    have himg : c₃ '' H.vertexSet = Set.Iio 3 := by
      ext n
      simp only [H, Set.image_univ, Set.mem_range, Set.mem_Iio, c₃]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hn ↦ ⟨⟨n, hn⟩, rfl⟩⟩
    refine ⟨by rw [himg]; exact Set.Nat.encard_range 3, ?_, fun S hS hSf hSc ↦ ?_⟩
    · rintro e rfl u _ v _ heq
      exact Fin.ext heq
    · refine ⟨{0, 1, 2}, rfl, ?_⟩
      intro x hx
      have hx' : x ∈ Set.Iio 3 := himg ▸ hS hx
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, c₃ i = x := ⟨⟨x, hx'⟩, rfl⟩
      refine ⟨i, ?_, hi⟩
      fin_cases i <;> simp
  have hc₂ : ¬ H.IsCompleteColoring 3 2 c₂ := by
    intro h
    have hn : ¬ H.IsRainbowColoring c₂ := fun hs ↦ by
      have : (1 : Fin 3) = 2 := hs {0, 1, 2} rfl (by simp) (by simp) (by decide)
      exact absurd this (by decide)
    exact hn h.2.1
  have hχ : H.strongChromaticNumber = 3 :=
    le_antisymm hc₃.strongChromaticNumber_le
      (hu.le_strongChromaticNumber Set.finite_univ ⟨{0, 1, 2}, rfl⟩)
  have hψ : H.achromaticNumber 3 = 3 := by
    refine le_antisymm ?_ (Hypergraph.le_achromaticNumber Set.finite_univ ⟨c₃, hc₃⟩)
    rw [Hypergraph.achromaticNumber_def]
    refine csSup_le ⟨3, c₃, hc₃⟩ ?_
    rintro t ⟨_, hct⟩
    have hle := hct.le_order Set.finite_univ
    have hord : H.order = 3 := by
      simp [Hypergraph.order_def, H]
    omega
  have hp₂ : (SimpleGraph.pathGraph 4).HasCompleteColoring 2 := by
    let f : Fin 4 → ℕ := fun i ↦ i.val % 2
    have hrange : Set.range f = {0, 1} := by
      ext n
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f]
      refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    refine ⟨f, ?_, ?_, fun a ha b hb hab ↦ ?_⟩
    · rw [hrange, Set.encard_pair (by decide)]; rfl
    · intro u v huv
      rw [SimpleGraph.pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all [f]
    · rw [hrange] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨0, 1, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact ⟨1, 0, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact (hab rfl).elim
  have hp₃ : (SimpleGraph.pathGraph 4).HasCompleteColoring 3 := by
    let f : Fin 4 → ℕ := fun i ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0
    have hrange : Set.range f = {0, 1, 2} := by
      ext n
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f]
      refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    refine ⟨f, ?_, ?_, fun a ha b hb hab ↦ ?_⟩
    · rw [hrange, Set.encard_insert_of_notMem (by simp), Set.encard_pair (by decide)]
      rfl
    · intro u v huv
      rw [SimpleGraph.pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all [f]
    · rw [hrange] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨0, 1, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact ⟨3, 2, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact ⟨1, 0, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact (hab rfl).elim
      · exact ⟨1, 2, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact ⟨2, 3, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact ⟨2, 1, by simp [SimpleGraph.pathGraph_adj], rfl, rfl⟩
      · exact (hab rfl).elim
  exact ⟨H, c₃, c₂, hu, hc₃, hc₂, hχ, hψ, hp₂, hp₃⟩

end NonVacuityWitnesses

end SimpleGraph
