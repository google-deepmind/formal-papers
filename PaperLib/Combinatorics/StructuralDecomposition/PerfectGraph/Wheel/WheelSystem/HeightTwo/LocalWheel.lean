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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A wheel inside the good set

The path wanted in the second step has its interior in the minimal good set `A`, which can be much
smaller than `A₁`. The step is still an appeal to the minimality of `|Y|`, since the induction is
over all graphs. Applying it to the graph induced on `A ∪ {x₀, x₁, x₂, z} ∪ Y₀` gives a wheel with
hub `Y₀` whose rim lies in `{x₀, x₁, z} ∪ A`.

## Main results

* `z_notMem_wheelSystemA`: `z` is not in `Aᵢ`
* `exists_local_wheel_of_induction`: the local wheel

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
private theorem z_notMem_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {i : ℕ} (hframe : IsFrame G z A₀) : z ∉ wheelSystemA G z A₀ x i := by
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
private theorem induced_frame_ws_hypothesis [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    (hY0 : AnticonnectedSet G (Y \ {y})) {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hx2 : ¬ VertexComplete G (x 2) (Y \ {y}))
    {S : Set V} (hAS : A ⊆ S) (hY₀S : Y \ {y} ⊆ S) (hzS : z ∈ S)
    {x' : ℕ → ↥S} (hx' : ∀ j, j ≤ 2 → (x' j).val = x j) :
    IsFrame (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) ∧
      IsWheelSystem (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' 2 ∧
      HeightTwoHypothesis (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x'
        (Subtype.val ⁻¹' (Y \ {y})) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hYsub, _, hYx0, hYx1, _, hYnb⟩ := hHyp
  obtain ⟨hAA1, hAconn, hAx0, hAx1, hAx2, hAYnb, _⟩ := hA
  set Y₀ : Set V := Y \ {y}
  set z' : ↥S := ⟨z, hzS⟩
  set A' : Set ↥S := Subtype.val ⁻¹' A
  set Y' : Set ↥S := Subtype.val ⁻¹' Y₀
  have hzA : z ∉ A := fun h => z_notMem_wheelSystemA hframe (hAA1 h)
  have hadjz : ∀ j ≤ 2, G.Adj z (x j) := hws.adj
  have hxA : ∀ j, j ≤ 2 → x j ∉ A := fun j hj hm => wheelSystemA_no_z _ (hAA1 hm) (hadjz j hj)
  have hnbzA : ∀ v ∈ A, ¬ G.Adj z v := fun v hv => wheelSystemA_no_z v (hAA1 hv)
  have hAnc : ∀ v ∈ A, ¬ VertexComplete G v ({x 0, x 1} : Set V) := fun v hv hc =>
    not_vertexComplete_of_mem_wheelSystemA v (hAA1 hv) (by rw [wheelSystemX_one_eq_pair]; exact hc)
  have hY₀Y : Y₀ ⊆ Y := fun _ hw => hw.1
  have hadjS : ∀ a b : ↥S, (G.induce S).Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
  have hvinj : Function.Injective (Subtype.val : ↥S → V) := Subtype.val_injective
  have hrange : Set.range (Subtype.val : ↥S → V) = S := Subtype.range_coe
  have himgA : (Subtype.val : ↥S → V) '' A' = A :=
    Set.image_preimage_eq_of_subset (by rw [hrange]; exact hAS)
  have himgY : (Subtype.val : ↥S → V) '' Y' = Y₀ :=
    Set.image_preimage_eq_of_subset (by rw [hrange]; exact hY₀S)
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
private theorem wheelSystemA_induce_subset [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    {S : Set V} (hS : S = A ∪ ({x 0, x 1, x 2, z} ∪ (Y \ {y}))) (hAS : A ⊆ S) (hzS : z ∈ S)
    {x' : ℕ → ↥S} (hx' : ∀ j, j ≤ 2 → (x' j).val = x j) :
    wheelSystemA (G.induce S) ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' 1 ⊆ Subtype.val ⁻¹' A := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hYx0, hYx1, _, _⟩ := hHyp
  have hzA : z ∉ A := fun h => z_notMem_wheelSystemA hframe (hA.1 h)
  obtain ⟨a₀, ha₀⟩ := nonempty_of_isGoodSet hA
  have hX1 : wheelSystemX x' 1 = ({x' 0, x' 1} : Set ↥S) := wheelSystemX_one_eq_pair x'
  have hadjS : ∀ a b : ↥S, (G.induce S).Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
  intro v hv
  obtain ⟨B, ⟨hA'B, hBc, hBz, hBX⟩, hvB⟩ := mem_wheelSystemA hv
  have hvS : v.1 ∈ A ∪ ({x 0, x 1, x 2, z} ∪ (Y \ {y})) := hS ▸ v.2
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
    · rw [hadjS, hx' 0 (by omega)]; exact (hYx0 v.1 hvY.1).symm
    · rw [hadjS, hx' 1 (by omega)]; exact (hYx1 v.1 hvY.1).symm

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` with `Y₀ = Y \ {y}` anticonnected, let `A` be a good set
of minimum size, and suppose `x₂` is not `Y₀`-complete. Then some wheel with hub `Y₀` has `x₀`, `x₁`
and `z` on its rim and its rim inside `{x₀, x₁, z} ∪ A`. -/
theorem exists_local_wheel_of_induction [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y)
    (hY0 : AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hx2 : ¬ VertexComplete G (x 2) (Y \ {y})) :
    ∃ C : List V, IsWheel G C (Y \ {y}) ∧
      x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
      {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ A := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, ihu⟩ := ih
  set Y₀ : Set V := Y \ {y} with hY₀def
  set S : Set V := A ∪ ({x 0, x 1, x 2, z} ∪ Y₀) with hSdef
  have hAS : A ⊆ S := Set.subset_union_left
  have hzS : z ∈ S := Or.inr (Or.inl (by simp))
  have hxS : ∀ j, j ≤ 2 → x j ∈ S := by
    intro j hj
    interval_cases j <;> exact Or.inr (Or.inl (by simp))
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
    induced_frame_ws_hypothesis hframe hws hHyp hY0 hA hx2 hAS hY₀S hzS hx'
  have hcard : (Subtype.val ⁻¹' Y₀ : Set ↥S).ncard < Y.ncard := by
    have h1 : Y₀.ncard = (Subtype.val ⁻¹' Y₀ : Set ↥S).ncard := by
      rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' Y₀) hvinj, himgY]
    have h2 : Y₀.ncard < Y.ncard := by
      rw [hY₀def, Set.ncard_sdiff_singleton_of_mem hyY]
      have hpos : 0 < Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨y, hyY⟩
      omega
    omega
  obtain ⟨-, C', hC', h0C, h1C, hzC, hCsub⟩ :=
    ihu S ⟨z, hzS⟩ (Subtype.val ⁻¹' A) x' (Subtype.val ⁻¹' Y₀) (inF7_induce hG S)
      hframe' hws' hcard hHyp'
  have hA1' := wheelSystemA_induce_subset hframe hws hHyp hA hSdef hAS hzS hx'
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

end PaperLib.PerfectGraph
