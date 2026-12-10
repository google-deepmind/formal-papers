/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ClassHeredity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.InducedInjection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.RimPath
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two complete vertices in the good set

The step that finds a wheel inside a good set works for any smaller anticonnected part `Y₀` of the
hub to which `x₂` is not complete. It only uses that `Y₀ ⊆ Y` is anticonnected and smaller than `Y`,
so that the induction applies. This file states it in that form and deduces that two vertices of the
good set are `Y₀`-complete.

## Main results

* `exists_two_complete_mem_goodSet`: two complete vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A vertex of a connected set with no neighbour in that set is its only vertex. -/
private theorem eq_of_connected_isolated {H : SimpleGraph V} {B : Set V} (hB : ConnectedSet H B)
    {w : V} (hw : w ∈ B) (hiso : ∀ u ∈ B, ¬ H.Adj w u) : ∀ u ∈ B, u = w := by
  intro u hu
  obtain ⟨p⟩ := hB ⟨w, hw⟩ ⟨u, hu⟩
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q => exact absurd hadj (hiso v.1 v.2)

omit [DecidableEq V] [Fintype V] in
/-- The vertex `z` belongs to no `Aᵢ`. A connected set that contains `A₀` and no neighbour of `z`
cannot contain `z`, since `A₀` is nonempty and misses `z`. -/
private theorem z_not_mem_wheelSystemA_of_isFrame [Finite V] {G : SimpleGraph V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {i : ℕ}
    (hframe : IsFrame G z A₀) : z ∉ wheelSystemA G z A₀ x i := by
  classical
  have := Fintype.ofFinite V
  intro hz
  obtain ⟨B, ⟨hA0, hBc, hBz, -⟩, hzB⟩ := mem_wheelSystemA hz
  obtain ⟨a, ha⟩ := hframe.nonempty
  have hae : a = z := eq_of_connected_isolated hBc hzB (fun u hu => hBz u hu) a (hA0 ha)
  exact hframe.notMem (hae ▸ ha)

omit [DecidableEq V] [Fintype V] in
/-- In the subgraph induced on `S = A ∪ ({x 0, x 1, x 2, z} ∪ Y₀)`, the lifted frame, wheel system,
and height-two hypothesis all hold. -/
private theorem induced_frame_ws_hyp_subset [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} {A : Set V}
    (hA : IsGoodSet G z A₀ x Y y A) {Y₀ : Set V} (hY₀Y : Y₀ ⊆ Y) (hY0 : AnticonnectedSet G Y₀)
    (hx2 : ¬ VertexComplete G (x 2) Y₀)
    {S : Set V} (hAS : A ⊆ S) (hY₀S : Y₀ ⊆ S) (hzS : z ∈ S)
    {x' : ℕ → ↥S} (hx' : ∀ j, j ≤ 2 → (x' j).val = x j) :
    IsFrame (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) ∧
      IsWheelSystem (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' 2 ∧
      HeightTwoHypothesis (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' (Subtype.val ⁻¹' Y₀) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hYsub, _, hYx0, hYx1, _, hYnb⟩ := hHyp
  obtain ⟨hAA1, hAconn, hAx0, hAx1, hAx2, hAYnb, _⟩ := hA
  set z' : ↥S := ⟨z, hzS⟩
  set A' : Set ↥S := Subtype.val ⁻¹' A
  set Y' : Set ↥S := Subtype.val ⁻¹' Y₀
  have hzA : z ∉ A := fun h => z_not_mem_wheelSystemA_of_isFrame hframe (hAA1 h)
  have hadjz : ∀ j ≤ 2, G.Adj z (x j) := hws.adj
  have hxA : ∀ j, j ≤ 2 → x j ∉ A := fun j hj hm => wheelSystemA_no_z _ (hAA1 hm) (hadjz j hj)
  have hnbzA : ∀ v ∈ A, ¬ G.Adj z v := fun v hv => wheelSystemA_no_z v (hAA1 hv)
  have hAnc : ∀ v ∈ A, ¬ VertexComplete G v ({x 0, x 1} : Set V) := fun v hv hc =>
    not_vertexComplete_of_mem_wheelSystemA v (hAA1 hv) (by rw [wheelSystemX_one_eq_pair]; exact hc)
  have hadjS : ∀ a b : ↥S, (G.induce S).Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
  have hvinj : Function.Injective (Subtype.val : ↥S → V) := Subtype.val_injective
  have himgA : (Subtype.val : ↥S → V) '' A' = A :=
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hAS)
  have himgY : (Subtype.val : ↥S → V) '' Y' = Y₀ :=
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hY₀S)
  have ⟨a₀, ha₀, _⟩ := hAx0
  have hframe' : IsFrame (G.induce S) z' A' :=
    ⟨⟨⟨a₀, hAS ha₀⟩, ha₀⟩, by rw [connectedSet_map hvinj hadjS, himgA]; exact hAconn,
      fun h => hzA h, fun v hv => hnbzA v.1 hv⟩
  have hX1 : wheelSystemX x' 1 = ({x' 0, x' 1} : Set ↥S) := wheelSystemX_one_eq_pair x'
  have hncA' : ∀ v : ↥S, v ∈ A' → ¬ VertexComplete (G.induce S) v ({x' 0, x' 1} : Set ↥S) := by
    intro v hv hc
    refine hAnc v.1 hv ?_
    rintro u (rfl | rfl)
    · have := hc (x' 0) (by simp); rwa [hadjS, hx' 0 (by omega)] at this
    · have := hc (x' 1) (by simp); rwa [hadjS, hx' 1 (by omega)] at this
  have hws' : IsWheelSystem (G.induce S) z' A' x' 2 := by
    refine ⟨by omega, ?_, ?_, ⟨?_, ?_, hncA'⟩, ?_, ?_, ?_⟩
    · intro j hj k hk hjk
      exact hws.inj j (by omega) k (by omega) (by rw [← hx' j hj, ← hx' k hk, hjk])
    · intro j hj
      exact ⟨fun hmem => hxA j hj (by rw [← hx' j hj]; exact hmem),
        fun he => (hws.notMem_and_ne j hj).2 (by rw [← hx' j hj, he])⟩
    · obtain ⟨a, haA, hadj⟩ := hAx0
      exact ⟨⟨a, hAS haA⟩, haA, by rw [hadjS, hx' 0 (by omega)]; exact hadj⟩
    · obtain ⟨a, haA, hadj⟩ := hAx1
      exact ⟨⟨a, hAS haA⟩, haA, by rw [hadjS, hx' 1 (by omega)]; exact hadj⟩
    · intro i hi2 hile
      have hi : i = 2 := by omega
      subst hi
      obtain ⟨a, haA, hadj⟩ := hAx2
      refine ⟨A', Set.Subset.rfl, by rw [connectedSet_map hvinj hadjS, himgA]; exact hAconn,
        ⟨⟨a, hAS haA⟩, haA, by rw [hadjS, hx' 2 (by omega)]; exact hadj⟩,
        fun v hv => hnbzA v.1 hv, fun v hv => by simpa only [Nat.sub_self, hX1] using hncA' v hv⟩
    · intro i h1i hi2
      interval_cases i
      · intro hc
        have := hc (x' 0) ⟨0, by omega, rfl⟩
        rw [hadjS, hx' 0 (by omega), hx' 1 (by omega)] at this
        exact x0_not_adj_x1 hws this.symm
      · intro hc
        refine hws.not_vertexComplete 2 (by omega) (by omega) ?_
        rw [wheelSystemX_one_eq_pair]
        rintro u (rfl | rfl)
        · have := hc (x' 0) (by rw [hX1]; simp)
          rwa [hadjS, hx' 0 (by omega), hx' 2 (by omega)] at this
        · have := hc (x' 1) (by rw [hX1]; simp)
          rwa [hadjS, hx' 1 (by omega), hx' 2 (by omega)] at this
    · intro j hj; rw [hadjS, hx' j hj]; exact hadjz j hj
  have hHyp' : HeightTwoHypothesis (G.induce S) z' A' x' Y' := by
    refine ⟨?_, by rw [anticonnectedSet_map hvinj hadjS, himgY]; exact hY0, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨h1, h2, h3, h4⟩ := hYsub w.1 (hY₀Y hw)
      exact ⟨fun he => h1 (congrArg Subtype.val he),
        fun he => h2 (by rw [← hx' 0 (by omega)]; exact congrArg Subtype.val he),
        fun he => h3 (by rw [← hx' 1 (by omega)]; exact congrArg Subtype.val he),
        fun he => h4 (by rw [← hx' 2 (by omega)]; exact congrArg Subtype.val he)⟩
    · intro w hw; rw [hadjS, hx' 0 (by omega)]; exact hYx0 w.1 (hY₀Y hw)
    · intro w hw; rw [hadjS, hx' 1 (by omega)]; exact hYx1 w.1 (hY₀Y hw)
    · intro hc
      refine hx2 fun w hw => ?_
      have := hc ⟨w, hY₀S hw⟩ hw
      rwa [hadjS, hx' 2 (by omega)] at this
    · intro w hw hnadj
      have hnadj' : ¬ G.Adj w.1 (x 2) := fun hadj =>
        hnadj (by rw [hadjS, hx' 2 (by omega)]; exact hadj)
      obtain ⟨a, haA, hadj⟩ := hAYnb w.1 (hY₀Y hw) hnadj'
      exact ⟨⟨⟨a, hAS haA⟩, subset_wheelSystemA_one hframe' hws' haA, hadj⟩,
        (hYnb w.1 (hY₀Y hw) hnadj').2⟩
  exact ⟨hframe', hws', hHyp'⟩

omit [DecidableEq V] [Fintype V] in
/-- In the subgraph induced on `S = A ∪ ({x 0, x 1, x 2, z} ∪ Y₀)`, the wheel-system set `A₁` is
contained in the preimage of `A`. -/
private theorem wheelSystemA_induce_subset_good [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} {A : Set V}
    (hA : IsGoodSet G z A₀ x Y y A) {Y₀ : Set V} (hY₀Y : Y₀ ⊆ Y)
    {S : Set V} (hS : S = A ∪ ({x 0, x 1, x 2, z} ∪ Y₀)) (hAS : A ⊆ S) (hzS : z ∈ S)
    {x' : ℕ → ↥S} (hx' : ∀ j, j ≤ 2 → (x' j).val = x j) :
    wheelSystemA (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' 1 ⊆ Subtype.val ⁻¹' A := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hYx0, hYx1, _, _⟩ := hHyp
  have hzA : z ∉ A := fun h => z_not_mem_wheelSystemA_of_isFrame hframe (hA.1 h)
  obtain ⟨a₀, ha₀⟩ := nonempty_of_isGoodSet hA
  have hX1 : wheelSystemX x' 1 = ({x' 0, x' 1} : Set ↥S) := wheelSystemX_one_eq_pair x'
  have hadjS : ∀ a b : ↥S, (G.induce S).Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
  intro v hv
  obtain ⟨B, ⟨hA'B, hBc, hBz, hBX⟩, hvB⟩ := mem_wheelSystemA hv
  have hvS : v.1 ∈ A ∪ ({x 0, x 1, x 2, z} ∪ Y₀) := hS ▸ v.2
  rcases hvS with hvA | hv3 | hvY
  · exact hvA
  · exfalso
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv3
    rcases hv3 with hvj | hvj | hvj | hvz
    · exact hBz v hvB (by rw [hadjS, hvj]; exact hws.adj 0 (by omega))
    · exact hBz v hvB (by rw [hadjS, hvj]; exact hws.adj 1 (by omega))
    · exact hBz v hvB (by rw [hadjS, hvj]; exact hws.adj 2 (by omega))
    · have hvz' : (⟨z, hzS⟩ : ↥S) = v := (Subtype.ext hvz).symm
      have heq := eq_of_connected_isolated hBc hvB (fun u hu hadj => hBz u hu (hvz'.symm ▸ hadj))
        ⟨a₀, hAS ha₀⟩ (hA'B ha₀)
      exact hzA (((congrArg Subtype.val heq).trans hvz) ▸ ha₀)
  · exfalso
    refine hBX v hvB ?_
    rw [hX1]
    rintro u (rfl | rfl)
    · rw [hadjS, hx' 0 (by omega)]; exact (hYx0 v.1 (hY₀Y hvY)).symm
    · rw [hadjS, hx' 1 (by omega)]; exact (hYx1 v.1 (hY₀Y hvY)).symm

omit [DecidableEq V] [Fintype V] in
/-- The smaller-hub induction applied inside `A ∪ {x₀, x₁, x₂, z} ∪ Y₀` yields a wheel with hub
`Y₀` whose rim contains `x₀`, `x₁`, `z` and lies in `{x₀, x₁, z} ∪ A`. -/
private theorem inductive_wheel_with_rim_in_A [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ihu : HeightTwoInduction G Y.ncard)
    (y : V) (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (Y₀ : Set V) (hY₀Y : Y₀ ⊆ Y) (hY0 : AnticonnectedSet G Y₀)
    (hx2 : ¬ VertexComplete G (x 2) Y₀)
    (hcard0 : Y₀.ncard < Y.ncard) :
    ∃ C : List V, IsWheel G C Y₀ ∧
      x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
      {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ A := by
  have := Fintype.ofFinite V
  classical
  set S : Set V := A ∪ ({x 0, x 1, x 2, z} ∪ Y₀) with hSdef
  have hAS : A ⊆ S := Set.subset_union_left
  have hzS : z ∈ S := Or.inr (Or.inl (by simp))
  have hxS : ∀ j, j ≤ 2 → x j ∈ S := by
    intro j hj; interval_cases j <;> exact Or.inr (Or.inl (by simp))
  have hY₀S : Y₀ ⊆ S := fun _ hw => Or.inr (Or.inr hw)
  have hadjS : ∀ a b : ↥S, (G.induce S).Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
  have hvinj : Function.Injective (Subtype.val : ↥S → V) := Subtype.val_injective
  have himgY : (Subtype.val : ↥S → V) '' (Subtype.val ⁻¹' Y₀) = Y₀ :=
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hY₀S)
  let x' : ℕ → ↥S := fun i => if h : x i ∈ S then ⟨x i, h⟩ else ⟨z, hzS⟩
  have hx' : ∀ j, j ≤ 2 → (x' j).val = x j := fun j hj => by
    dsimp only [x']; split_ifs with h
    · rfl
    · exact absurd (hxS j hj) h
  obtain ⟨hframe', hws', hHyp'⟩ :=
    induced_frame_ws_hyp_subset hframe hws hHyp hA hY₀Y hY0 hx2 hAS hY₀S hzS hx'
  have hcard : (Subtype.val ⁻¹' Y₀ : Set ↥S).ncard < Y.ncard := by
    have h1 : Y₀.ncard = (Subtype.val ⁻¹' Y₀ : Set ↥S).ncard := by
      rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' Y₀) hvinj, himgY]
    omega
  obtain ⟨-, C', hC', h0C, h1C, hzC, hCsub⟩ :=
    ihu S ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' (Subtype.val ⁻¹' Y₀) (inF7_induce hG S)
      hframe' hws' hcard hHyp'
  have hA1' := wheelSystemA_induce_subset_good hframe hws hHyp hA hY₀Y hSdef hAS hzS hx'
  refine ⟨C'.map Subtype.val, ?_, ?_, ?_, List.mem_map_of_mem hzC, ?_⟩
  · have hw := isWheel_map hvinj hadjS hC'
    rwa [himgY] at hw
  · rw [← hx' 0 (by omega)]; exact List.mem_map_of_mem h0C
  · rw [← hx' 1 (by omega)]; exact List.mem_map_of_mem h1C
  · intro v hv
    obtain ⟨v', hv'C, rfl⟩ := List.mem_map.mp hv
    rcases hCsub hv'C with h | h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      refine Or.inl ?_
      rcases h with rfl | rfl | rfl
      · exact Or.inl (hx' 0 (by omega))
      · exact Or.inr (Or.inl (hx' 1 (by omega)))
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (hA1' h)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `A` be a good set for some `y`, and let `Y₀ ⊆ Y` be anticonnected
with fewer vertices than `Y`, such that `x₂` is not `Y₀`-complete. Then `A` contains two distinct
`Y₀`-complete vertices. -/
theorem exists_two_complete_mem_goodSet [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (Y₀ : Set V) (hY₀Y : Y₀ ⊆ Y) (hY0 : AnticonnectedSet G Y₀)
    (hx2 : ¬ VertexComplete G (x 2) Y₀)
    (hcard0 : Y₀.ncard < Y.ncard) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ VertexComplete G c Y₀ ∧ VertexComplete G d Y₀ := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hYsub, _, hYx0, hYx1, _, hYnb⟩ := hHyp
  have hx0Y0 : VertexComplete G (x 0) Y₀ := fun w hw => hYx0 w (hY₀Y hw)
  have hx1Y0 : VertexComplete G (x 1) Y₀ := fun w hw => hYx1 w (hY₀Y hw)
  have hHyp0 : HeightTwoHypothesis G z A₀ x Y₀ :=
    ⟨fun w hw => hYsub w (hY₀Y hw), hY0, hx0Y0, hx1Y0, hx2, fun w hw hn => hYnb w (hY₀Y hw) hn⟩
  have hcon0 : HeightTwoConclusion G z A₀ x Y₀ := ih.1 Y₀ hcard0 hHyp0
  obtain ⟨C, hC, h0C, h1C, hzC, hsub⟩ :=
    inductive_wheel_with_rim_in_A G hG z A₀ hframe x hws Y hHyp ih.2 y A hA Y₀ hY₀Y hY0
      hx2 hcard0
  have hne : x 0 ≠ x 1 := by
    intro he
    have := hws.inj 0 (by omega) 1 (by omega) he
    omega
  obtain ⟨P, hP, hPint, hedges⟩ :=
    exists_path_of_wheel_through_vertex hBerge hC hzC h0C h1C hne
      (hws.adj 0 (by omega)) (hws.adj 1 (by omega)) hcon0.1 hx0Y0 hx1Y0
      hsub (fun v hv => wheelSystemA_no_z v (hA.1 hv))
  obtain ⟨c, hcI, d, hdI, hcd, hcY, hdY⟩ :=
    exists_two_complete_interior hws hA.1 hP hPint hedges
  exact ⟨c, hPint c hcI, d, hPint d hdI, hcd, hcY, hdY⟩

end PaperLib.PerfectGraph
