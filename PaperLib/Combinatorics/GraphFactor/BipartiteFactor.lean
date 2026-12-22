module

public import PaperLib.Combinatorics.GraphFactor.Multigraph

import TauCeti.Combinatorics.Network.IntervalExcess

/-!
# Bipartite Multigraph $(g, f)$-Factor and $f$-Factor Criteria

This module establishes the existence criteria for $(g, f)$-factors and $f$-factors on finite-edge
bipartite multigraphs (`Graph α β` equipped with a displayed bipartition `G.IsBipartition X Y`,
permitting parallel edges of arbitrary multiplicity):

1. the algebraic equivalence between the truncated cross-cut inequality
   `∑ x ∈ A, (g x - e_G({x}, Y \ B)) ≤ ∑ y ∈ B, f y` for all `A ⊆ X, B ⊆ Y` and the Cymer–Kano
   min-sum inequality `∑ x ∈ A, g x ≤ ∑ y ∈ Y, min (f y) (e_G({y}, A))` for all `A ⊆ X`;
2. the Cymer–Kano two-sided min-sum criterion (`Graph.IsBipartition.hasGFFactor_iff_cymer_kano`),
   proved via integer interval-excess feasibility (`TauCeti.ExcessIntervalFlow.nonempty_iff`) on the
   directed bipartite multiplicity network together with biadjacency spanning-subgraph realization;
3. the one-sided zero-lower-bound criterion (`Graph.IsBipartition.hasGFFactor_of_zero_right_iff`
   and `Graph.IsBipartition.hasGFFactor_of_zero_right_iff_sdiff`) when `g = 0` on `Y`;
4. the Folkman–Fulkerson and Heinrich–Hell–Kirkpatrick–Liu deleted-vertex criterion
   (`Graph.IsBipartition.hasGFFactor_iff_heinrich`,
   `Graph.IsBipartition.hasGFFactor_iff_heinrich_subset`, and the `[DecidableEq]`-free split form
   `Graph.IsBipartition.hasGFFactor_iff_heinrich_parts`);
5. Ore's bipartite $f$-factor theorem (`Graph.IsBipartition.hasFFactor_iff_ore`) together with
   non-degenerate `2 × 2` parallel-edge biadjacency multigraph benchmarks.

## Main declarations

* `Graph.IsBipartition.forall_cut_le_iff_forall_sum_le_sum_min`,
  `Graph.IsBipartition.forall_cut_sdiff_le_iff_forall_sum_le_sum_min`: algebraic equivalence of the
  cross-cut inequality over `A ⊆ X, B ⊆ Y` and the min-sum inequality over `A ⊆ X`.
* `Graph.IsBipartition.hasGFFactor_of_zero_right_iff`,
  `Graph.IsBipartition.hasGFFactor_of_zero_right_iff_sdiff`: one-sided zero-lower-bound bipartite
  `(g, f)`-factor criterion when `g y = 0` for all `y ∈ Y`.
* `Graph.IsBipartition.hasGFFactor_iff_cymer_kano`: Cymer–Kano bipartite `(g, f)`-factor theorem.
* `Graph.IsBipartition.hasGFFactor_iff_heinrich`,
  `Graph.IsBipartition.hasGFFactor_iff_heinrich_subset`,
  `Graph.IsBipartition.hasGFFactor_iff_heinrich_parts`: Folkman–Fulkerson and
  Heinrich–Hell–Kirkpatrick–Liu deleted-vertex bipartite `(g, f)`-factor criteria.
* `Graph.IsBipartition.hasFFactor_iff_ore`: Ore's bipartite `f`-factor theorem.
* `Graph.hasGFFactor_ofBiadjMatrix_witness_fin2`,
  `Graph.not_hasGFFactor_ofBiadjMatrix_witness_fin2`,
  `Graph.not_hasFFactor_ofBiadjMatrix_unbalanced_fin2`: non-degenerate `2 × 2` parallel-edge
  biadjacency multigraph benchmarks (`edgeMultiplicity ≥ 2`).

## References

* Amin Bahmanian, *On Factors with Prescribed Degrees in Bipartite Graphs*, arXiv:2203.12470
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Function TauCeti
open scoped Graph Matrix

universe u v

namespace Graph

/-! ### Private Directed Multiplicity Network Helpers -/

section NetworkHelpers

/-- Single-arrow family directing each pair `(x, y) ∈ X × Y` from `Sum.inl x` to `Sum.inr y`, with
no other arrows. -/
@[reducible]
private def BipartitePairHom (V : Type u) (X Y : Finset V) : (↥X ⊕ ↥Y) → (↥X ⊕ ↥Y) → Type
  | .inl _, .inr _ => Unit
  | _, _ => Empty

private instance instFintypeBipartitePairHom {V : Type u} (X Y : Finset V) :
    ∀ u w : ↥X ⊕ ↥Y, Fintype (BipartitePairHom V X Y u w)
  | .inl _, .inr _ => inferInstanceAs (Fintype Unit)
  | .inl _, .inl _ => inferInstanceAs (Fintype Empty)
  | .inr _, .inl _ => inferInstanceAs (Fintype Empty)
  | .inr _, .inr _ => inferInstanceAs (Fintype Empty)

private noncomputable def pairUpperCap {α : Type u} {β : Type v}
    (G : Graph α β) (X Y : Finset V(G)) :
    Assignment (BipartitePairHom V(G) X Y) ℤ
  | .inl x, .inr y, () => (G.edgeMultiplicity x.val.val y.val.val : ℤ)
  | .inl _, .inl _, e => e.elim
  | .inr _, .inl _, e => e.elim
  | .inr _, .inr _, e => e.elim

private def pairLowerExcess {α : Type u} {β : Type v} {G : Graph α β} {X Y : Finset V(G)}
    (g f : V(G) → ℕ) : ↥X ⊕ ↥Y → ℤ := fun | .inl x => -(f x.val : ℤ) | .inr y => (g y.val : ℤ)

private def pairUpperExcess {α : Type u} {β : Type v} {G : Graph α β} {X Y : Finset V(G)}
    (g f : V(G) → ℕ) : ↥X ⊕ ↥Y → ℤ := fun | .inl x => -(g x.val : ℤ) | .inr y => (f y.val : ℤ)

private theorem excessAt_bipartitePairHom_inl {V : Type u} {X Y : Finset V}
    (φ : Assignment (BipartitePairHom V X Y) ℤ) (x : ↥X) :
    excessAt φ (.inl x) = -∑ y : ↥Y, φ (x := .inl x) (y := .inr y) () := by
  rw [excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun x' _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inl x') (.inl x) ↦ φ e)),
    Finset.sum_eq_zero (fun y _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inr y) (.inl x) ↦ φ e)),
    Finset.sum_eq_zero (fun x' _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inl x) (.inl x') ↦ φ e)),
    add_zero, zero_add, zero_sub]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_unique _)

private theorem excessAt_bipartitePairHom_inr {V : Type u} {X Y : Finset V}
    (φ : Assignment (BipartitePairHom V X Y) ℤ) (y : ↥Y) :
    excessAt φ (.inr y) = ∑ x : ↥X, φ (x := .inl x) (y := .inr y) () := by
  rw [excessAt_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun y' _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inr y') (.inr y) ↦ φ e)),
    Finset.sum_eq_zero (fun x _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inr y) (.inl x) ↦ φ e)),
    Finset.sum_eq_zero (fun y' _ ↦
      Fintype.sum_empty (f := fun e : BipartitePairHom V X Y (.inr y) (.inr y') ↦ φ e)),
    add_zero, add_zero, sub_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_unique _

private theorem sum_finset_sum_type {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [AddCommMonoid M] (S : Finset (A ⊕ B)) (w : A ⊕ B → M) :
    ∑ u ∈ S, w u =
      (∑ a ∈ Finset.univ.filter (fun a : A ↦ Sum.inl a ∈ S), w (.inl a)) +
        ∑ b ∈ Finset.univ.filter (fun b : B ↦ Sum.inr b ∈ S), w (.inr b) := by
  have hS : S = Finset.univ.filter (· ∈ S) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs => rw [hS]
  rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]

private def cutLeftFinset {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : Finset V :=
  (Finset.univ.filter fun x : ↥X ↦ Sum.inl x ∈ S).map ⟨Subtype.val, Subtype.val_injective⟩

private def cutRightFinset {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : Finset V :=
  (Finset.univ.filter fun y : ↥Y ↦ Sum.inr y ∈ S).map ⟨Subtype.val, Subtype.val_injective⟩

private theorem cutLeftFinset_subset {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : cutLeftFinset S ⊆ X :=
  fun _ hv ↦ let ⟨x, _, h⟩ := Finset.mem_map.mp hv; h ▸ x.property

private theorem cutRightFinset_subset {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : cutRightFinset S ⊆ Y :=
  fun _ hv ↦ let ⟨y, _, h⟩ := Finset.mem_map.mp hv; h ▸ y.property

private theorem cutLeftFinset_compl {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : cutLeftFinset Sᶜ = X \ cutLeftFinset S := by
  ext v
  simp only [cutLeftFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl, Embedding.coeFn_mk, Finset.mem_sdiff, not_exists, not_and]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦
      ⟨hxv ▸ x.property, fun x' hx' hxx' ↦ hx (Subtype.ext (hxx'.trans hxv.symm) ▸ hx')⟩,
    fun ⟨hvX, hnot⟩ ↦ ⟨⟨v, hvX⟩, fun h ↦ hnot ⟨v, hvX⟩ h rfl, rfl⟩⟩

private theorem cutRightFinset_compl {V : Type u} [DecidableEq V] {X Y : Finset V}
    (S : Finset (↥X ⊕ ↥Y)) : cutRightFinset Sᶜ = Y \ cutRightFinset S := by
  ext v
  simp only [cutRightFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_compl, Embedding.coeFn_mk, Finset.mem_sdiff, not_exists, not_and]
  exact ⟨fun ⟨y, hy, hyv⟩ ↦
      ⟨hyv ▸ y.property, fun y' hy' hyy' ↦ hy (Subtype.ext (hyy'.trans hyv.symm) ▸ hy')⟩,
    fun ⟨hvY, hnot⟩ ↦ ⟨⟨v, hvY⟩, fun h ↦ hnot ⟨v, hvY⟩ h rfl, rfl⟩⟩

private theorem arrowSum_pairUpperCap {α : Type u} {β : Type v} {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y : Finset V(G)} (hXY : G.IsBipartition X Y)
    (S T : Finset (↥X ⊕ ↥Y)) :
    arrowSum (pairUpperCap G X Y) S T =
      (G.betweenEdgeCount (Subtype.val '' (cutLeftFinset S : Set V(G)))
        (Subtype.val '' (cutRightFinset T : Set V(G))) : ℤ) := by
  rw [arrowSum_def, sum_finset_sum_type S,
    Finset.sum_eq_zero (s := Finset.univ.filter fun y : ↥Y ↦ Sum.inr y ∈ S)
      (fun y _ ↦ Finset.sum_eq_zero fun w _ ↦ by cases w <;> exact Fintype.sum_empty _),
    add_zero]
  have h_inl : ∀ x ∈ Finset.univ.filter (fun x : ↥X ↦ Sum.inl x ∈ S),
      (∑ w ∈ T, ∑ e : BipartitePairHom V(G) X Y (.inl x) w, pairUpperCap G X Y e) =
        ∑ y ∈ Finset.univ.filter (fun y : ↥Y ↦ Sum.inr y ∈ T),
          (G.edgeMultiplicity x.val.val y.val.val : ℤ) := by
    intro x _
    rw [sum_finset_sum_type T,
      Finset.sum_eq_zero (s := Finset.univ.filter fun x' : ↥X ↦ Sum.inl x' ∈ T)
        (fun _ _ ↦ Fintype.sum_empty _),
      zero_add]
    exact Finset.sum_congr rfl fun y _ ↦ Fintype.sum_unique _
  rw [Finset.sum_congr rfl h_inl]
  have hdisj : Disjoint (cutLeftFinset S) (cutRightFinset T) :=
    hXY.disjoint.mono (cutLeftFinset_subset S) (cutRightFinset_subset T)
  rw [G.betweenEdgeCount_eq_sum_sum_edgeMultiplicity hdisj, Nat.cast_sum]
  simp only [cutLeftFinset, cutRightFinset, Finset.sum_map, Embedding.coeFn_mk, Nat.cast_sum]

private theorem hasGFFactor_iff_nonempty_excessIntervalFlow {α : Type u} {β : Type v}
    {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) (g f : V(G) → ℕ) :
    G.HasGFFactor g f ↔
      Nonempty (ExcessIntervalFlow 0 (pairUpperCap G X Y)
        (pairLowerExcess g f) (pairUpperExcess g f)) := by
  have hfin : E(G).Finite := Set.toFinite E(G)
  constructor
  · intro hGF
    obtain ⟨F, hF⟩ := hasGFFactor_iff.mp hGF
    obtain ⟨hFG, hdeg⟩ := isGFFactor_iff_degree.mp hF
    let φ : Assignment (BipartitePairHom V(G) X Y) ℤ := fun u w e ↦
      match u, w, e with
      | .inl x, .inr y, () => (F.edgeMultiplicity x.val.val y.val.val : ℤ)
      | .inl _, .inl _, e => e.elim
      | .inr _, .inl _, e => e.elim
      | .inr _, .inr _, e => e.elim
    have hsumL (x : ↥X) : (∑ y : ↥Y, (F.edgeMultiplicity x.val.val y.val.val : ℤ)) =
        (F.degree x.val.val : ℤ) :=
      by rw [← Nat.cast_sum,
        ← hXY.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left hfin hFG x]
    have hsumR (y : ↥Y) : (∑ x : ↥X, (F.edgeMultiplicity x.val.val y.val.val : ℤ)) =
        (F.degree y.val.val : ℤ) :=
      by rw [← Nat.cast_sum,
        ← hXY.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right hfin hFG y]
    refine ⟨⟨φ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · rintro (x | _) (_ | y) (_ | _)
      exact Int.natCast_nonneg _
    · rintro (x | _) (_ | y) (_ | _)
      exact Int.ofNat_le.mpr (edgeMultiplicity_mono hFG.le hfin x.val.val y.val.val)
    · rintro (x | y)
      · rw [excessAt_bipartitePairHom_inl]; dsimp only [pairLowerExcess, φ]
        rw [hsumL x, neg_le_neg_iff]; exact Int.ofNat_le.mpr (hdeg x.val).2
      · rw [excessAt_bipartitePairHom_inr]; dsimp only [pairLowerExcess, φ]
        rw [hsumR y]; exact Int.ofNat_le.mpr (hdeg y.val).1
    · rintro (x | y)
      · rw [excessAt_bipartitePairHom_inl]; dsimp only [pairUpperExcess, φ]
        rw [hsumL x, neg_le_neg_iff]; exact Int.ofNat_le.mpr (hdeg x.val).1
      · rw [excessAt_bipartitePairHom_inr]; dsimp only [pairUpperExcess, φ]
        rw [hsumR y]; exact Int.ofNat_le.mpr (hdeg y.val).2
  · rintro ⟨φ⟩
    let B : Matrix ↥X ↥Y ℕ := Matrix.of fun x y ↦ (φ.val (x := .inl x) (y := .inr y) ()).toNat
    have hφ_nn (x : ↥X) (y : ↥Y) : 0 ≤ φ.val (x := .inl x) (y := .inr y) () :=
      φ.mem_Icc.1 (.inl x) (.inr y) ()
    have hB_cast (x : ↥X) (y : ↥Y) :
        (B x y : ℤ) = φ.val (x := .inl x) (y := .inr y) () := by
      simp only [B, Matrix.of_apply, Int.toNat_of_nonneg (hφ_nn x y)]
    have hB_le : ∀ (x : ↥X) (y : ↥Y), B x y ≤ G.biadjMatrix X Y x y := by
      intro x y
      rw [biadjMatrix_apply, ← Int.ofNat_le, hB_cast]
      exact φ.mem_Icc.2 (.inl x) (.inr y) ()
    obtain ⟨H, hHG, hdegL, hdegR⟩ :=
      hXY.exists_isSpanningSubgraph_degree_eq_of_le_biadjMatrix hfin hB_le
    refine hasGFFactor_iff.mpr ⟨H, isGFFactor_iff_degree.mpr ⟨hHG, fun v ↦ ?_⟩⟩
    rcases hXY.mem_or_mem v with hvX | hvY
    · let x : ↥X := ⟨v, hvX⟩
      have hexL := φ.excessAt_mem_Icc.1 (.inl x)
      have hexU := φ.excessAt_mem_Icc.2 (.inl x)
      rw [excessAt_bipartitePairHom_inl] at hexL hexU
      have hsum : ∑ y : ↥Y, φ.val (x := .inl x) (y := .inr y) () = (H.degree v.val : ℤ) := by
        rw [hdegL x, Nat.cast_sum]
        exact Finset.sum_congr rfl fun y _ ↦ (hB_cast x y).symm
      change -(f v : ℤ) ≤ _ at hexL
      change _ ≤ -(g v : ℤ) at hexU
      rw [hsum] at hexL hexU
      omega
    · let y : ↥Y := ⟨v, hvY⟩
      have hexL := φ.excessAt_mem_Icc.1 (.inr y)
      have hexU := φ.excessAt_mem_Icc.2 (.inr y)
      rw [excessAt_bipartitePairHom_inr] at hexL hexU
      have hsum : ∑ x : ↥X, φ.val (x := .inl x) (y := .inr y) () = (H.degree v.val : ℤ) := by
        rw [hdegR y, Nat.cast_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (hB_cast x y).symm
      change (g v : ℤ) ≤ _ at hexL
      change _ ≤ (f v : ℤ) at hexU
      rw [hsum] at hexL hexU
      omega

end NetworkHelpers

/-! ### Algebraic Equivalence, Cymer–Kano, Zero-Right, Heinrich, and Ore Criteria -/

namespace IsBipartition

section Criteria

variable {α : Type u} {β : Type v}

private theorem sum_tsub_le_of_filter_le {ι : Type*} (A : Finset ι)
    (g c : ι → ℕ) [DecidablePred fun x ↦ c x ≤ g x] {K : ℕ}
    (h : ∑ x ∈ A.filter (fun x ↦ c x ≤ g x), g x ≤
      K + ∑ x ∈ A.filter (fun x ↦ c x ≤ g x), c x) :
    ∑ x ∈ A, (g x - c x) ≤ K := by
  classical
  let S := A.filter fun x ↦ c x ≤ g x
  have hSA : S ⊆ A := Finset.filter_subset _ A
  have hsum_eq : ∑ x ∈ A, (g x - c x) = ∑ x ∈ S, (g x - c x) := by
    rw [← Finset.sum_sdiff hSA]
    have hzero : ∑ x ∈ A \ S, (g x - c x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_sdiff.mp hx
        have hnot : ¬ c x ≤ g x := fun hle ↦ hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hle⟩)
        omega
    rw [hzero, zero_add]
  have hadd : ∑ x ∈ S, (g x - c x) + ∑ x ∈ S, c x = ∑ x ∈ S, g x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (Finset.mem_filter.mp hx).2
  change ∑ x ∈ S, g x ≤ K + ∑ x ∈ S, c x at h
  omega

/-- **Algebraic equivalence of cross-cut and min-sum inequalities**: for any finite-edge multigraph
`G` with bipartition `(X, Y)` and any capacity functions `g f : V(G) → ℕ`, the truncated cross-cut
inequality over all `A ⊆ X` and `B ⊆ Y` is equivalent to the Cymer–Kano min-sum inequality over all
`A ⊆ X`. -/
theorem forall_cut_le_iff_forall_sum_le_sum_min {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) (g f : V(G) → ℕ) :
    (∀ A ⊆ X, ∀ B ⊆ Y,
      ∑ x ∈ A, (g x - G.betweenEdgeCount {x.val}
        (Subtype.val '' ((Y : Set V(G)) \ (B : Set V(G))))) ≤ ∑ y ∈ B, f y) ↔
      (∀ A ⊆ X, ∑ x ∈ A, g x ≤
        ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))))) := by
  classical
  constructor
  · intro hcut A hAX
    let B : Finset V(G) :=
      Y.filter fun y ↦ f y ≤ G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))
    have hBY : B ⊆ Y := Finset.filter_subset _ Y
    have hdisj : Disjoint A (Y \ B) := hXY.disjoint.mono hAX Finset.sdiff_subset
    have hcut_AB :
        ∑ x ∈ A,
            (g x - G.betweenEdgeCount {x.val}
              (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤
          ∑ y ∈ B, f y := by
      simpa only [Finset.coe_sdiff] using hcut A hAX B hBY
    have hpoint :
        ∑ x ∈ A, g x ≤
          ∑ x ∈ A,
              (g x - G.betweenEdgeCount {x.val}
                (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) +
            ∑ x ∈ A, G.betweenEdgeCount {x.val}
              (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ ↦ by omega
    have hcross :
        ∑ x ∈ A, G.betweenEdgeCount {x.val}
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) =
          ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) := by
      rw [← G.betweenEdgeCount_eq_sum_left hdisj, G.betweenEdgeCount_eq_sum_right hdisj]
      exact Finset.sum_congr rfl fun y _ ↦ G.betweenEdgeCount_symm _ {y.val}
    have hmin_B :
        ∑ y ∈ B, f y =
          ∑ y ∈ B, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) :=
      Finset.sum_congr rfl fun y hy ↦ (min_eq_left (Finset.mem_filter.mp hy).2).symm
    have hmin_sdiff :
        ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) =
          ∑ y ∈ Y \ B, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hy' := Finset.mem_sdiff.mp hy
        have hnot : ¬ f y ≤ G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) :=
          fun hle ↦ hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, hle⟩)
        exact (min_eq_right (le_of_not_ge hnot)).symm
    calc
      ∑ x ∈ A, g x ≤ ∑ y ∈ B, f y +
          ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))) := by
        rw [← hcross]
        exact hpoint.trans (Nat.add_le_add_right hcut_AB _)
      _ = ∑ y ∈ Y \ B, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) +
            ∑ y ∈ B, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
        rw [hmin_B, hmin_sdiff, add_comm]
      _ = ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) :=
        Finset.sum_sdiff hBY
  · intro hmin A hAX B hBY
    rw [← Finset.coe_sdiff]
    let c : V(G) → ℕ :=
      fun x ↦ G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))
    let S : Finset V(G) := A.filter fun x ↦ c x ≤ g x
    have hSX : S ⊆ X := (Finset.filter_subset _ A).trans hAX
    have hdisj : Disjoint S (Y \ B) := hXY.disjoint.mono hSX Finset.sdiff_subset
    have hcross :
        ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (S : Set V(G))) = ∑ x ∈ S, c x := by
      have hsym :
          ∑ y ∈ Y \ B, G.betweenEdgeCount {y.val} (Subtype.val '' (S : Set V(G))) =
            ∑ y ∈ Y \ B, G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) {y.val} :=
        Finset.sum_congr rfl fun y _ ↦ G.betweenEdgeCount_symm {y.val} _
      rw [hsym, ← G.betweenEdgeCount_eq_sum_right hdisj, G.betweenEdgeCount_eq_sum_left hdisj]
    have hsplit :
        ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (S : Set V(G)))) ≤
          ∑ y ∈ B, f y + ∑ x ∈ S, c x := by
      rw [← Finset.sum_sdiff hBY, add_comm, ← hcross]
      exact Nat.add_le_add
        (Finset.sum_le_sum fun y _ ↦ min_le_left _ _)
        (Finset.sum_le_sum fun y _ ↦ min_le_right _ _)
    exact sum_tsub_le_of_filter_le A g c ((hmin S hSX).trans hsplit)

/-- `Finset` set-difference convenience form of
`Graph.IsBipartition.forall_cut_le_iff_forall_sum_le_sum_min` under `[DecidableEq V(G)]`. -/
theorem forall_cut_sdiff_le_iff_forall_sum_le_sum_min {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) (g f : V(G) → ℕ) :
    (∀ A ⊆ X, ∀ B ⊆ Y,
      ∑ x ∈ A, (g x - G.betweenEdgeCount {x.val}
        (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤ ∑ y ∈ B, f y) ↔
      (∀ A ⊆ X, ∑ x ∈ A, g x ≤
        ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))))) := by
  simp_rw [Finset.coe_sdiff]
  exact hXY.forall_cut_le_iff_forall_sum_le_sum_min g f

private theorem sum_le_add_betweenEdgeCount_of_cut_le {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y A B : Finset V(G)} (hXY : G.IsBipartition X Y) (hAX : A ⊆ X)
    {g f : V(G) → ℕ}
    (hcut : ∑ x ∈ A,
      (g x - G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤
        ∑ y ∈ B, f y) :
    ∑ x ∈ A, g x ≤
      ∑ y ∈ B, f y +
        G.betweenEdgeCount (Subtype.val '' (A : Set V(G)))
          (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) := by
  have hpoint :
      ∑ x ∈ A, g x ≤
        ∑ x ∈ A,
            (g x - G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) +
          ∑ x ∈ A, G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) :=
    by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ ↦ by omega
  rw [G.betweenEdgeCount_eq_sum_left (hXY.disjoint.mono hAX Finset.sdiff_subset)]
  exact hpoint.trans (Nat.add_le_add_right hcut _)

/-- **Cymer–Kano Bipartite `(g, f)`-Factor Theorem**: for a finite-edge multigraph `G` with
bipartition `(X, Y)` and vertex capacity bounds `g f : V(G) → ℕ` satisfying `∀ v, g v ≤ f v`, `G`
admits a `(g, f)`-factor if and only if every `A ⊆ X` satisfies
`∑ x ∈ A, g x ≤ ∑ y ∈ Y, min (f y) (e_G({y}, A))` and every `B ⊆ Y` satisfies
`∑ y ∈ B, g y ≤ ∑ x ∈ X, min (f x) (e_G({x}, B))`. -/
theorem hasGFFactor_iff_cymer_kano {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      (∀ A ⊆ X, ∑ x ∈ A, g x ≤
        ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G))))) ∧
      (∀ B ⊆ Y, ∑ y ∈ B, g y ≤
        ∑ x ∈ X, min (f x) (G.betweenEdgeCount {x.val} (Subtype.val '' (B : Set V(G))))) := by
  classical
  have hlo : (0 : Assignment (BipartitePairHom V(G) X Y) ℤ) ≤ pairUpperCap G X Y := by
    rintro (_ | _) (_ | _) e
    · exact e.elim
    · exact Int.natCast_nonneg _
    · exact e.elim
    · exact e.elim
  have hab : (pairLowerExcess (X := X) (Y := Y) g f) ≤ pairUpperExcess g f := by
    rintro (x | y)
    · exact neg_le_neg_iff.mpr (Int.ofNat_le.mpr (hgf x.val))
    · exact Int.ofNat_le.mpr (hgf y.val)
  rw [hasGFFactor_iff_nonempty_excessIntervalFlow hXY g f,
    ExcessIntervalFlow.nonempty_iff hlo hab,
    ← hXY.forall_cut_sdiff_le_iff_forall_sum_le_sum_min g f,
    ← hXY.symm.forall_cut_sdiff_le_iff_forall_sum_le_sum_min g f]
  have hsum_lo (S : Finset (↥X ⊕ ↥Y)) :
      ∑ v ∈ S, pairLowerExcess g f v =
        -((∑ x ∈ cutLeftFinset S, f x : ℕ) : ℤ) + ((∑ y ∈ cutRightFinset S, g y : ℕ) : ℤ) := by
    rw [sum_finset_sum_type S]
    simp only [pairLowerExcess, cutLeftFinset, cutRightFinset, Finset.sum_map, Embedding.coeFn_mk,
      Finset.sum_neg_distrib, Nat.cast_sum]
  have hsum_hi (S : Finset (↥X ⊕ ↥Y)) :
      ∑ v ∈ S, pairUpperExcess g f v =
        -((∑ x ∈ cutLeftFinset S, g x : ℕ) : ℤ) + ((∑ y ∈ cutRightFinset S, f y : ℕ) : ℤ) := by
    rw [sum_finset_sum_type S]
    simp only [pairUpperExcess, cutLeftFinset, cutRightFinset, Finset.sum_map, Embedding.coeFn_mk,
      Finset.sum_neg_distrib, Nat.cast_sum]
  have mkCut (A B : Finset V(G)) (hAX : A ⊆ X) (hBY : B ⊆ Y) :
      ∃ S : Finset (↥X ⊕ ↥Y), cutLeftFinset S = A ∧ cutRightFinset S = B := by
    refine ⟨Finset.univ.filter fun u ↦ match u with | .inl x => x.val ∈ A | .inr y => y.val ∈ B,
      ?_, ?_⟩
    · ext v
      simp only [cutLeftFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hvA ↦ ⟨⟨v, hAX hvA⟩, hvA, rfl⟩⟩
    · ext v
      simp only [cutRightFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyv⟩ ↦ hyv ▸ hy, fun hvB ↦ ⟨⟨v, hBY hvB⟩, hvB, rfl⟩⟩
  constructor
  · rintro ⟨hcut_a, hcut_b⟩
    refine ⟨fun A hAX B hBY ↦ ?_, fun B hBY A hAX ↦ ?_⟩
    · let c : V(G) → ℕ :=
        fun x ↦ G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))
      let S' : Finset V(G) := A.filter fun x ↦ c x ≤ g x
      obtain ⟨S₀, hLS', hRB'⟩ := mkCut S' B ((Finset.filter_subset _ A).trans hAX) hBY
      have hbS₀ := hcut_b S₀
      rw [cutBound_zero_left, arrowSum_pairUpperCap hXY, cutRightFinset_compl, hsum_hi S₀, hLS',
        hRB', G.betweenEdgeCount_eq_sum_left
          (hXY.disjoint.mono ((Finset.filter_subset _ A).trans hAX) Finset.sdiff_subset)] at hbS₀
      refine sum_tsub_le_of_filter_le A g c ?_
      dsimp only [S', c] at hbS₀ ⊢
      omega
    · let c : V(G) → ℕ :=
        fun y ↦ G.betweenEdgeCount {y.val} (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
      let T' : Finset V(G) := B.filter fun y ↦ c y ≤ g y
      obtain ⟨S₀, hLA', hRT'⟩ := mkCut A T' hAX ((Finset.filter_subset _ B).trans hBY)
      have haS₀ := hcut_a S₀
      rw [cutBound_zero_left, compl_compl, arrowSum_pairUpperCap hXY, cutLeftFinset_compl,
        hsum_lo S₀, hLA', hRT'] at haS₀
      have hdisj : Disjoint (X \ A) T' :=
        hXY.disjoint.mono Finset.sdiff_subset ((Finset.filter_subset _ B).trans hBY)
      have hcross :
          G.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G)))
              (Subtype.val '' (T' : Set V(G))) =
            ∑ y ∈ T', c y := by
        rw [G.betweenEdgeCount_eq_sum_right hdisj]
        exact Finset.sum_congr rfl fun y _ ↦ G.betweenEdgeCount_symm _ {y.val}
      rw [hcross] at haS₀
      refine sum_tsub_le_of_filter_le B g c ?_
      dsimp only [T', c] at haS₀ ⊢
      omega
  · rintro ⟨hX, hY⟩
    refine ⟨fun S ↦ ?_, fun S ↦ ?_⟩
    · rw [cutBound_zero_left, compl_compl, arrowSum_pairUpperCap hXY, cutLeftFinset_compl,
        hsum_lo S, G.betweenEdgeCount_symm]
      have htot := hXY.symm.sum_le_add_betweenEdgeCount_of_cut_le (cutRightFinset_subset S)
        (hY (cutRightFinset S) (cutRightFinset_subset S) (cutLeftFinset S) (cutLeftFinset_subset S))
      omega
    · rw [cutBound_zero_left, arrowSum_pairUpperCap hXY, cutRightFinset_compl, hsum_hi S]
      have htot := hXY.sum_le_add_betweenEdgeCount_of_cut_le (cutLeftFinset_subset S)
        (hX (cutLeftFinset S) (cutLeftFinset_subset S) (cutRightFinset S) (cutRightFinset_subset S))
      omega

/-- **One-Sided Zero-Lower-Bound Bipartite `(g, f)`-Factor Criterion**: for a finite-edge
multigraph `G` with bipartition `(X, Y)` and capacity bounds `g f : V(G) → ℕ` satisfying
`∀ v, g v ≤ f v` and `∀ y ∈ Y, g y = 0`, `G` admits a `(g, f)`-factor if and only if
`∑ x ∈ A, (g x - e_G({x}, Y \ B)) ≤ ∑ y ∈ B, f y` holds for all `A ⊆ X` and `B ⊆ Y`. -/
theorem hasGFFactor_of_zero_right_iff {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v)
    (hgY : ∀ y ∈ Y, g y = 0) :
    G.HasGFFactor g f ↔
      ∀ A ⊆ X, ∀ B ⊆ Y,
        ∑ x ∈ A, (g x - G.betweenEdgeCount {x.val}
          (Subtype.val '' ((Y : Set V(G)) \ (B : Set V(G))))) ≤ ∑ y ∈ B, f y := by
  rw [hXY.hasGFFactor_iff_cymer_kano hgf, ← hXY.forall_cut_le_iff_forall_sum_le_sum_min g f]
  refine and_iff_left fun B hBY ↦ ?_
  rw [Finset.sum_eq_zero fun y hy ↦ hgY y (hBY hy)]
  exact Nat.zero_le _

/-- `Finset` set-difference convenience form of
`Graph.IsBipartition.hasGFFactor_of_zero_right_iff` under `[DecidableEq V(G)]`. -/
theorem hasGFFactor_of_zero_right_iff_sdiff {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v)
    (hgY : ∀ y ∈ Y, g y = 0) :
    G.HasGFFactor g f ↔
      ∀ A ⊆ X, ∀ B ⊆ Y,
        ∑ x ∈ A, (g x - G.betweenEdgeCount {x.val}
          (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤ ∑ y ∈ B, f y := by
  simp_rw [Finset.coe_sdiff]
  exact hXY.hasGFFactor_of_zero_right_iff hgf hgY

private theorem degree_deleteVerts_left_inter_eq_betweenEdgeCount {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) (A : Finset V(G))
    {x : V(G)} (hxX : x ∈ X) (hxA : x ∉ A) :
    (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree x.val =
      G.betweenEdgeCount {x.val}
        (Subtype.val '' ((Y \ (A ∩ Y) : Finset V(G)) : Set V(G))) := by
  rw [← hXY.degree_deleteVerts_left_eq_betweenEdgeCount Finset.inter_subset_right hxX]
  have : G.Loopless := hXY.loopless
  have : (G.deleteVerts (Subtype.val '' (A : Set V(G)))).Loopless := Loopless.anti deleteVerts_le
  have : (G.deleteVerts (Subtype.val '' ((A ∩ Y : Finset V(G)) : Set V(G)))).Loopless :=
    Loopless.anti deleteVerts_le
  rw [(G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree_eq_incidenceCount,
    (G.deleteVerts (Subtype.val '' ((A ∩ Y : Finset V(G)) : Set V(G)))).degree_eq_incidenceCount,
    incidenceCount_def, incidenceCount_def]
  refine congrArg Set.ncard ?_
  ext e
  simp only [mem_incidenceSet, Inc, deleteVerts_isLink, mem_image, Finset.mem_coe,
    Finset.mem_inter]
  refine ⟨fun ⟨w, hl, hx, hw⟩ ↦ ⟨w, hl, fun ⟨u, ⟨huA, _⟩, hux⟩ ↦ hx ⟨u, huA, hux⟩,
    fun ⟨u, ⟨huA, _⟩, huw⟩ ↦ hw ⟨u, huA, huw⟩⟩, fun ⟨w, hl, _, hw⟩ ↦ ⟨w, hl,
      fun ⟨u, huA, hux⟩ ↦ hxA (Subtype.ext hux ▸ huA), fun ⟨u, huA, huw⟩ ↦ hw ⟨u, ⟨huA,
        (Subtype.ext huw : u = ⟨w, hl.right_mem⟩).symm ▸
          hXY.mem_right_of_isLink (y := ⟨w, hl.right_mem⟩) hl hxX⟩, huw⟩⟩⟩

private theorem cut_le_of_heinrich {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ}
    (hH : ∀ A : Finset V(G),
      ∑ u ∈ (X ∪ Y) \ A, (g u - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree u.val) ≤
        ∑ a ∈ A, f a)
    {P B : Finset V(G)} (hPX : P ⊆ X) (hBY : B ⊆ Y) :
    ∑ x ∈ P,
        (g x - G.betweenEdgeCount {x.val}
          (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) ≤
      ∑ y ∈ B, f y := by
  have h0 := hH ∅
  simp only [Finset.sdiff_empty, Finset.sum_empty, Nat.le_zero, Finset.sum_eq_zero_iff,
    Finset.mem_union] at h0
  have hgY_le : ∀ y ∈ Y, g y ≤ G.betweenEdgeCount {y.val} (Subtype.val '' (X : Set V(G))) := by
    intro y hy
    have hy0 := h0 y (Or.inr hy)
    have hdeg :=
      hXY.symm.degree_deleteVerts_left_inter_eq_betweenEdgeCount ∅ hy (Finset.notMem_empty y)
    simp only [Finset.empty_inter, Finset.sdiff_empty] at hdeg
    rw [hdeg] at hy0
    omega
  have hHB := hH B
  have hd_left : Disjoint (X \ B) (Y \ B) :=
    hXY.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [Finset.union_sdiff_distrib X Y B, Finset.sum_union hd_left] at hHB
  have hXB : X \ B = X := Finset.sdiff_eq_self_of_disjoint (hXY.disjoint.mono_right hBY)
  have hBX_empty : B ∩ X = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (hXY.disjoint.symm.mono_left hBY)
  have hYzero :
      ∑ y ∈ Y \ B, (g y - (G.deleteVerts (Subtype.val '' (B : Set V(G)))).degree y.val) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hy' := Finset.mem_sdiff.mp hy
      have hdeg := hXY.symm.degree_deleteVerts_left_inter_eq_betweenEdgeCount B hy'.1 hy'.2
      rw [hBX_empty, Finset.sdiff_empty] at hdeg
      have hle := hgY_le y hy'.1
      omega
  rw [hXB, hYzero, add_zero] at hHB
  have hBY_self : B ∩ Y = B := Finset.inter_eq_left.mpr hBY
  have hXeq :
      ∑ x ∈ X, (g x - (G.deleteVerts (Subtype.val '' (B : Set V(G)))).degree x.val) =
        ∑ x ∈ X,
          (g x - G.betweenEdgeCount {x.val}
            (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)))) :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hxB : x ∉ B := fun hb ↦ Finset.disjoint_left.mp hXY.disjoint hx (hBY hb)
      have hdeg := hXY.degree_deleteVerts_left_inter_eq_betweenEdgeCount B hx hxB
      rw [hBY_self] at hdeg
      rw [hdeg]
  rw [hXeq] at hHB
  exact (Finset.sum_le_sum_of_subset hPX).trans hHB

/-- **Folkman–Fulkerson and Heinrich–Hell–Kirkpatrick–Liu Bipartite `(g, f)`-Factor Criterion**:
for a finite-edge multigraph `G` with bipartition `(X, Y)` and capacity bounds `g f : V(G) → ℕ`
satisfying `∀ v, g v ≤ f v`, `G` admits a `(g, f)`-factor if and only if
`∑ u ∈ (X ∪ Y) \ A, (g u - (G.deleteVerts A).degree u.1) ≤ ∑ a ∈ A, f a` holds for every
`A : Finset V(G)`. -/
theorem hasGFFactor_iff_heinrich {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ A : Finset V(G),
        ∑ u ∈ (X ∪ Y) \ A, (g u - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree u.val) ≤
          ∑ a ∈ A, f a := by
  rw [hXY.hasGFFactor_iff_cymer_kano hgf,
    ← hXY.forall_cut_sdiff_le_iff_forall_sum_le_sum_min g f,
    ← hXY.symm.forall_cut_sdiff_le_iff_forall_sum_le_sum_min g f]
  constructor
  · rintro ⟨hX, hY⟩ A
    have hside {L R : Finset V(G)} (hLR : G.IsBipartition L R)
        (hL : ∀ P ⊆ L, ∀ Q ⊆ R,
          ∑ u ∈ P, (g u - G.betweenEdgeCount {u.val}
            (Subtype.val '' ((R \ Q : Finset V(G)) : Set V(G)))) ≤ ∑ w ∈ Q, f w) :
        ∑ u ∈ L \ A, (g u - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree u.val) ≤
          ∑ w ∈ A ∩ R, f w := by
      have heq :
          ∑ u ∈ L \ A, (g u - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree u.val) =
            ∑ u ∈ L \ A, (g u - G.betweenEdgeCount {u.val}
              (Subtype.val '' ((R \ (A ∩ R) : Finset V(G)) : Set V(G)))) :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hu' := Finset.mem_sdiff.mp hu
          rw [hLR.degree_deleteVerts_left_inter_eq_betweenEdgeCount A hu'.1 hu'.2]
      rw [heq]
      exact hL (L \ A) Finset.sdiff_subset (A ∩ R) Finset.inter_subset_right
    have hd_left : Disjoint (X \ A) (Y \ A) :=
      hXY.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
    have hA_eq : A = (A ∩ X) ∪ (A ∩ Y) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv ↦ (hXY.mem_or_mem v).imp (fun hx ↦ ⟨hv, hx⟩) (fun hy ↦ ⟨hv, hy⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdA : Disjoint (A ∩ X) (A ∩ Y) :=
      hXY.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.union_sdiff_distrib X Y A, Finset.sum_union hd_left]
    calc
      ∑ x ∈ X \ A, (g x - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree x.val) +
          ∑ y ∈ Y \ A, (g y - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree y.val) ≤
        ∑ y ∈ A ∩ Y, f y + ∑ x ∈ A ∩ X, f x := Nat.add_le_add (hside hXY hX) (hside hXY.symm hY)
      _ = ∑ x ∈ A ∩ X, f x + ∑ y ∈ A ∩ Y, f y := add_comm _ _
      _ = ∑ a ∈ A, f a := by rw [← Finset.sum_union hdA, ← hA_eq]
  · intro hH
    refine ⟨fun P hPX B hBY ↦ hXY.cut_le_of_heinrich hH hPX hBY, fun Q hQY P hPX ↦ ?_⟩
    exact hXY.symm.cut_le_of_heinrich (fun A ↦ by rw [Finset.union_comm]; exact hH A) hQY hPX

/-- Subset-quantified (`∀ A ⊆ X ∪ Y`) form of `Graph.IsBipartition.hasGFFactor_iff_heinrich`. -/
theorem hasGFFactor_iff_heinrich_subset {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y : Finset V(G)} (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ A ⊆ X ∪ Y,
        ∑ u ∈ (X ∪ Y) \ A, (g u - (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree u.val) ≤
          ∑ a ∈ A, f a := by
  rw [hXY.hasGFFactor_iff_heinrich hgf]
  exact ⟨fun h A _ ↦ h A, fun h A ↦ h A fun v _ ↦ Finset.mem_union.mpr (hXY.mem_or_mem v)⟩

/-- `[DecidableEq]`-free split-part form of the Folkman–Fulkerson and
Heinrich–Hell–Kirkpatrick–Liu deleted-vertex bipartite `(g, f)`-factor criterion, quantifying over
`A_X ⊆ X`, `A_Y ⊆ Y`, and disjoint surviving subsets `S_X ⊆ X`, `S_Y ⊆ Y`. -/
theorem hasGFFactor_iff_heinrich_parts {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {g f : V(G) → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ A_X ⊆ X, ∀ A_Y ⊆ Y, ∀ S_X ⊆ X, ∀ S_Y ⊆ Y,
        Disjoint S_X A_X → Disjoint S_Y A_Y →
          ∑ x ∈ S_X,
              (g x - (G.deleteVerts
                (Subtype.val '' ((A_X : Set V(G)) ∪ (A_Y : Set V(G))))).degree x.val) +
            ∑ y ∈ S_Y,
              (g y - (G.deleteVerts
                (Subtype.val '' ((A_X : Set V(G)) ∪ (A_Y : Set V(G))))).degree y.val) ≤
            ∑ x ∈ A_X, f x + ∑ y ∈ A_Y, f y := by
  classical
  rw [hXY.hasGFFactor_iff_heinrich hgf]
  constructor
  · intro hH A_X hAX A_Y hAY S_X hSX S_Y hSY hdX hdY
    let A : Finset V(G) := A_X ∪ A_Y
    have hsub : S_X ∪ S_Y ⊆ (X ∪ Y) \ A := fun u hu ↦ by
      rw [Finset.mem_sdiff, Finset.mem_union]
      rcases Finset.mem_union.mp hu with huX | huY
      · exact ⟨Or.inl (hSX huX), fun huA ↦ (Finset.mem_union.mp huA).elim
          (Finset.disjoint_left.mp hdX huX)
          (fun h ↦ Finset.disjoint_left.mp hXY.disjoint (hSX huX) (hAY h))⟩
      · exact ⟨Or.inr (hSY huY), fun huA ↦ (Finset.mem_union.mp huA).elim
          (fun h ↦ Finset.disjoint_right.mp hXY.disjoint (hSY huY) (hAX h))
          (Finset.disjoint_left.mp hdY huY)⟩
    rw [← Finset.coe_union A_X A_Y, ← Finset.sum_union (hXY.disjoint.mono hSX hSY),
      ← Finset.sum_union (hXY.disjoint.mono hAX hAY)]
    exact (Finset.sum_le_sum_of_subset hsub).trans (hH A)
  · intro hparts A
    let A_X : Finset V(G) := A ∩ X
    let A_Y : Finset V(G) := A ∩ Y
    have hA_eq : A = A_X ∪ A_Y := by
      ext v; simp only [A_X, A_Y, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv ↦ (hXY.mem_or_mem v).imp (fun hx ↦ ⟨hv, hx⟩) (fun hy ↦ ⟨hv, hy⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hS_eq : (X ∪ Y) \ A = (X \ A_X) ∪ (Y \ A_Y) := by
      ext v; simp only [A_X, A_Y, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    rw [hS_eq, Finset.sum_union (hXY.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset),
      show (A : Set V(G)) = (A_X : Set V(G)) ∪ (A_Y : Set V(G)) by rw [hA_eq, Finset.coe_union],
      hA_eq, Finset.sum_union
        (hXY.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact hparts A_X Finset.inter_subset_right A_Y Finset.inter_subset_right
      (X \ A_X) Finset.sdiff_subset (Y \ A_Y) Finset.sdiff_subset
      Finset.sdiff_disjoint Finset.sdiff_disjoint

/-- **Ore's Bipartite `f`-Factor Theorem**: for a finite-edge multigraph `G` with bipartition
`(X, Y)` and vertex target function `f : V(G) → ℕ`, `G` admits an `f`-factor if and only if
`∑ x ∈ X, f x = ∑ y ∈ Y, f y` and every `A ⊆ X` satisfies
`∑ x ∈ A, f x ≤ ∑ y ∈ Y, min (f y) (e_G({y}, A))`. -/
theorem hasFFactor_iff_ore {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) (f : V(G) → ℕ) :
    G.HasFFactor f ↔
      ∑ x ∈ X, f x = ∑ y ∈ Y, f y ∧
        ∀ A ⊆ X, ∑ x ∈ A, f x ≤
          ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
  constructor
  · intro h
    have hff : G.HasGFFactor f f := by rwa [← hasFFactor_def]
    have hmin := ((hXY.hasGFFactor_iff_cymer_kano (fun _ ↦ le_rfl)).mp hff).1
    obtain ⟨F, hF⟩ := hasFFactor_iff.mp h
    obtain ⟨hFG, hdeg⟩ := isFFactor_iff_degree.mp hF
    have hbal : ∑ x ∈ X, f x = ∑ y ∈ Y, f y := by
      calc
        ∑ x ∈ X, f x = ∑ x ∈ X, F.degree x.val :=
          Finset.sum_congr rfl fun x _ ↦ (hdeg x).symm
        _ = ∑ y ∈ Y, F.degree y.val := hXY.sum_degree_of_le_left_eq_sum_degree_right hFG.le
        _ = ∑ y ∈ Y, f y := Finset.sum_congr rfl fun y _ ↦ hdeg y
    exact ⟨hbal, hmin⟩
  · rintro ⟨hbal, hmin⟩
    classical
    let g₀ : V(G) → ℕ := fun v ↦ if v ∈ X then f v else 0
    have hgf : ∀ v, g₀ v ≤ f v := fun v ↦ by
      dsimp only [g₀]
      split_ifs <;> omega
    have hgY : ∀ y ∈ Y, g₀ y = 0 := fun y hy ↦
      ite_eq_right_iff.mpr fun hxX ↦ absurd hxX (Finset.disjoint_right.mp hXY.disjoint hy)
    have hmin₀ :
        ∀ A ⊆ X, ∑ x ∈ A, g₀ x ≤
          ∑ y ∈ Y, min (f y) (G.betweenEdgeCount {y.val} (Subtype.val '' (A : Set V(G)))) := by
      intro A hAX
      have heq : ∑ x ∈ A, g₀ x = ∑ x ∈ A, f x :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (hAX hx) hnot
      rw [heq]
      exact hmin A hAX
    have hGF := (hXY.hasGFFactor_of_zero_right_iff hgf hgY).mpr
      ((hXY.forall_cut_le_iff_forall_sum_le_sum_min g₀ f).mpr hmin₀)
    obtain ⟨F, hF⟩ := hasGFFactor_iff.mp hGF
    obtain ⟨hFG, hdeg⟩ := isGFFactor_iff_degree.mp hF
    have hdegX : ∀ x ∈ X, F.degree x.val = f x := fun x hx ↦ by
      have hx_b := hdeg x
      have hg₀x : g₀ x = f x := ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
      omega
    have hsumY : ∑ y ∈ Y, F.degree y.val = ∑ y ∈ Y, f y := by
      rw [← hXY.sum_degree_of_le_left_eq_sum_degree_right hFG.le,
        Finset.sum_congr rfl hdegX, hbal]
    have hdegY : ∀ y ∈ Y, F.degree y.val = f y :=
      (Finset.sum_eq_sum_iff_of_le fun y _ ↦ (hdeg y).2).mp hsumY
    refine hasFFactor_iff.mpr ⟨F, isFFactor_iff_degree.mpr ⟨hFG, fun v ↦ ?_⟩⟩
    exact (hXY.mem_or_mem v).elim (hdegX v) (hdegY v)

end Criteria

end IsBipartition

/-! ### Non-Degenerate `2 × 2` Parallel-Edge Biadjacency Multigraph Benchmarks -/

section Witnesses

private def inlVert {X Y : Type*} (M : Matrix X Y ℕ) (x : X) : V(ofBiadjMatrix M) :=
  ⟨.inl x, (vertexSet_ofBiadjMatrix M).symm ▸ Set.mem_univ _⟩

private def inrVert {X Y : Type*} (M : Matrix X Y ℕ) (y : Y) : V(ofBiadjMatrix M) :=
  ⟨.inr y, (vertexSet_ofBiadjMatrix M).symm ▸ Set.mem_univ _⟩

private theorem sum_ofBiadjMatrixLeftFinset {X Y : Type*} [Fintype X] {M₀ : Type*}
    [AddCommMonoid M₀] (M : Matrix X Y ℕ) (w : V(ofBiadjMatrix M) → M₀) :
    ∑ v ∈ ofBiadjMatrixLeftFinset M, w v = ∑ x : X, w (inlVert M x) :=
  (Finset.sum_bij (fun (x : X) _ ↦ inlVert M x)
    (fun x _ ↦ (mem_ofBiadjMatrixLeftFinset_iff M _).mpr ⟨x, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h))
    (fun v hv ↦ let ⟨x, hx⟩ := (mem_ofBiadjMatrixLeftFinset_iff M v).mp hv
      ⟨x, Finset.mem_univ x, Subtype.ext hx.symm⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_ofBiadjMatrixRightFinset {X Y : Type*} [Fintype Y] {M₀ : Type*}
    [AddCommMonoid M₀] (M : Matrix X Y ℕ) (w : V(ofBiadjMatrix M) → M₀) :
    ∑ v ∈ ofBiadjMatrixRightFinset M, w v = ∑ y : Y, w (inrVert M y) :=
  (Finset.sum_bij (fun (y : Y) _ ↦ inrVert M y)
    (fun y _ ↦ (mem_ofBiadjMatrixRightFinset_iff M _).mpr ⟨y, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h))
    (fun v hv ↦ let ⟨y, hy⟩ := (mem_ofBiadjMatrixRightFinset_iff M v).mp hv
      ⟨y, Finset.mem_univ y, Subtype.ext hy.symm⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_coe_ofBiadjMatrixLeftFinset {X Y : Type*} [Fintype X] {M₀ : Type*}
    [AddCommMonoid M₀] (M : Matrix X Y ℕ) (w : ofBiadjMatrixLeftFinset M → M₀) :
    ∑ x : ofBiadjMatrixLeftFinset M, w x =
      ∑ i : X, w ⟨inlVert M i, (mem_ofBiadjMatrixLeftFinset_iff M _).mpr ⟨i, rfl⟩⟩ :=
  (Finset.sum_bij
    (fun (i : X) _ ↦ (⟨inlVert M i, (mem_ofBiadjMatrixLeftFinset_iff M _).mpr ⟨i, rfl⟩⟩ :
      ofBiadjMatrixLeftFinset M))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Sum.inl_injective (congrArg (fun z ↦ z.val.val) h))
    (fun x _ ↦ let ⟨i, hi⟩ := (mem_ofBiadjMatrixLeftFinset_iff M x.val).mp x.property
      ⟨i, Finset.mem_univ i, Subtype.ext (Subtype.ext hi.symm)⟩) (fun _ _ ↦ rfl)).symm

private theorem sum_coe_ofBiadjMatrixRightFinset {X Y : Type*} [Fintype Y] {M₀ : Type*}
    [AddCommMonoid M₀] (M : Matrix X Y ℕ) (w : ofBiadjMatrixRightFinset M → M₀) :
    ∑ y : ofBiadjMatrixRightFinset M, w y =
      ∑ j : Y, w ⟨inrVert M j, (mem_ofBiadjMatrixRightFinset_iff M _).mpr ⟨j, rfl⟩⟩ :=
  (Finset.sum_bij
    (fun (j : Y) _ ↦ (⟨inrVert M j, (mem_ofBiadjMatrixRightFinset_iff M _).mpr ⟨j, rfl⟩⟩ :
      ofBiadjMatrixRightFinset M))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Sum.inr_injective (congrArg (fun z ↦ z.val.val) h))
    (fun y _ ↦ let ⟨j, hj⟩ := (mem_ofBiadjMatrixRightFinset_iff M y.val).mp y.property
      ⟨j, Finset.mem_univ j, Subtype.ext (Subtype.ext hj.symm)⟩) (fun _ _ ↦ rfl)).symm

private theorem exists_spanning_degree_ofBiadjMatrix_fin2
    (M B₀ : Matrix (Fin 2) (Fin 2) ℕ) (hle : ∀ i j, B₀ i j ≤ M i j) :
    ∃ H : Graph (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2 × ℕ), H ≤s ofBiadjMatrix M ∧
      (∀ i : Fin 2, H.degree (.inl i) = B₀ i 0 + B₀ i 1) ∧
      (∀ j : Fin 2, H.degree (.inr j) = B₀ 0 j + B₀ 1 j) := by
  have hfin : E(ofBiadjMatrix M).Finite := finite_edgeSet_ofBiadjMatrix M
  have hXY := isBipartition_ofBiadjMatrix M
  let B : Matrix (ofBiadjMatrixLeftFinset M) (ofBiadjMatrixRightFinset M) ℕ :=
    Matrix.of fun x y ↦ match x.val.val, y.val.val with | .inl i, .inr j => B₀ i j | _, _ => 0
  have hB_le (x : ofBiadjMatrixLeftFinset M) (y : ofBiadjMatrixRightFinset M) :
      B x y ≤ (ofBiadjMatrix M).biadjMatrix
        (ofBiadjMatrixLeftFinset M) (ofBiadjMatrixRightFinset M) x y := by
    obtain ⟨i, hi⟩ := (mem_ofBiadjMatrixLeftFinset_iff M x.val).mp x.property
    obtain ⟨j, hj⟩ := (mem_ofBiadjMatrixRightFinset_iff M y.val).mp y.property
    rw [biadjMatrix_apply]
    simp only [B, Matrix.of_apply, hi, hj, edgeMultiplicity_ofBiadjMatrix_inl_inr]
    exact hle i j
  obtain ⟨H, hHM, hdegL, hdegR⟩ :=
    hXY.exists_isSpanningSubgraph_degree_eq_of_le_biadjMatrix hfin hB_le
  refine ⟨H, hHM, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hd := hdegL ⟨inlVert M i, (mem_ofBiadjMatrixLeftFinset_iff M _).mpr ⟨i, rfl⟩⟩
    rw [sum_coe_ofBiadjMatrixRightFinset M] at hd
    simpa only [inlVert, inrVert, Fin.sum_univ_two, B, Matrix.of_apply] using hd
  · have hd := hdegR ⟨inrVert M j, (mem_ofBiadjMatrixRightFinset_iff M _).mpr ⟨j, rfl⟩⟩
    rw [sum_coe_ofBiadjMatrixLeftFinset M] at hd
    simpa only [inlVert, inrVert, Fin.sum_univ_two, B, Matrix.of_apply] using hd

/-- Positive `2 × 2` parallel-edge multigraph benchmark: on `M⁺ = ((2, 1), (1, 2))` (which has
parallel edges of multiplicity `2`) and target degrees `f = (2, 2)` on the left and `(3, 1)` on the
right (requiring parallel edges since `f(y₀) = 3 > 2 = |X|`), `Graph.ofBiadjMatrix M⁺` admits an
`f`-factor (and hence a `(g, f)`-factor for any `g ≤ f`). -/
theorem hasGFFactor_ofBiadjMatrix_witness_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let f : V(ofBiadjMatrix M) → ℕ :=
      fun v ↦ match v.val with | .inl _ => 2 | .inr 0 => 3 | .inr 1 => 1
    let g : V(ofBiadjMatrix M) → ℕ :=
      fun v ↦ match v.val with | .inl _ => 1 | .inr 0 => 3 | .inr 1 => 0
    (ofBiadjMatrix M).edgeMultiplicity (.inl 0) (.inr 0) = 2 ∧
      (ofBiadjMatrix M).HasFFactor f ∧ (ofBiadjMatrix M).HasGFFactor g f := by
  intro M f g
  have : Finite E(ofBiadjMatrix M) := (finite_edgeSet_ofBiadjMatrix M).to_subtype
  let B₀ : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else
    if i = 0 ∧ j = 0 then 2 else 1
  obtain ⟨H, hHM, hdegL, hdegR⟩ := exists_spanning_degree_ofBiadjMatrix_fin2 M B₀
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  have hF : (ofBiadjMatrix M).HasFFactor f := by
    refine hasFFactor_iff.mpr ⟨H, isFFactor_iff_degree.mpr ⟨hHM, fun v ↦ ?_⟩⟩
    rcases v with ⟨i | j, _⟩
    · rw [hdegL i]; fin_cases i <;> simp [B₀, f]
    · rw [hdegR j]; fin_cases j <;> simp [B₀, f]
  have hGF : (ofBiadjMatrix M).HasGFFactor g f := by
    have hff : (ofBiadjMatrix M).HasGFFactor f f := by rwa [← hasFFactor_def]
    refine hff.mono_bounds (fun v ↦ ?_) (fun _ ↦ le_rfl)
    rcases v with ⟨_ | j, _⟩
    · simp [g, f]
    · fin_cases j <;> simp [g, f]
  exact ⟨by simp [M], hF, hGF⟩

/-- Negative `2 × 2` parallel-edge multigraph benchmark: on `M⁻ = ((3, 0), (0, 3))` (multiplicity
`3`) with balanced target degrees `f = (2, 2)` on the left and `(3, 1)` on the right, balance
`∑ x ∈ X, f x = 4 = ∑ y ∈ Y, f y` holds, yet `Graph.ofBiadjMatrix M⁻` admits no `(f, f)`-factor (and
no `f`-factor), failing Ore's min-sum inequality at `A = {Sum.inl 1}`. -/
theorem not_hasGFFactor_ofBiadjMatrix_witness_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 3 else 0
    let f : V(ofBiadjMatrix M) → ℕ :=
      fun v ↦ match v.val with | .inl _ => 2 | .inr 0 => 3 | .inr 1 => 1
    (ofBiadjMatrix M).edgeMultiplicity (.inl 0) (.inr 0) = 3 ∧
      ∑ x ∈ ofBiadjMatrixLeftFinset M, f x = ∑ y ∈ ofBiadjMatrixRightFinset M, f y ∧
      ¬ (ofBiadjMatrix M).HasGFFactor f f ∧ ¬ (ofBiadjMatrix M).HasFFactor f := by
  intro M f
  have : Finite E(ofBiadjMatrix M) := (finite_edgeSet_ofBiadjMatrix M).to_subtype
  have hXY := isBipartition_ofBiadjMatrix M
  have hbal : ∑ x ∈ ofBiadjMatrixLeftFinset M, f x = ∑ y ∈ ofBiadjMatrixRightFinset M, f y := by
    rw [sum_ofBiadjMatrixLeftFinset M, sum_ofBiadjMatrixRightFinset M]
    simp [inlVert, inrVert, Fin.sum_univ_two, f]
  have hnotF : ¬ (ofBiadjMatrix M).HasFFactor f := by
    rw [hXY.hasFFactor_iff_ore f]
    rintro ⟨-, hmin⟩
    let x₁ : V(ofBiadjMatrix M) := inlVert M 1
    have hA := hmin {x₁} (Finset.singleton_subset_iff.mpr
      ((mem_ofBiadjMatrixLeftFinset_iff M x₁).mpr ⟨1, rfl⟩))
    have himg : Subtype.val '' (({x₁} : Finset V(ofBiadjMatrix M)) : Set V(ofBiadjMatrix M)) =
        {.inl 1} := by simp [x₁, inlVert]
    rw [Finset.sum_singleton, himg, sum_ofBiadjMatrixRightFinset M] at hA
    simp only [inrVert, Fin.sum_univ_two, betweenEdgeCount_singleton_singleton,
      edgeMultiplicity_ofBiadjMatrix_inr_inl, M, Matrix.of_apply, f, x₁, inlVert] at hA
    revert hA
    decide
  refine ⟨by simp [M], hbal, ?_, hnotF⟩
  rwa [← hasFFactor_def]

/-- Sharpness of the degree-balance condition in Ore's `f`-factor theorem: on
`M⁺ = ((2, 1), (1, 2))` with `f' = (1, 1)` on the left and `(2, 1)` on the right, Ore's min-sum
inequality holds for every `A ⊆ X`, yet `Graph.ofBiadjMatrix M⁺` admits no `f'`-factor because
`∑ x ∈ X, f' x ≠ ∑ y ∈ Y, f' y`. -/
theorem not_hasFFactor_ofBiadjMatrix_unbalanced_fin2 :
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let f' : V(ofBiadjMatrix M) → ℕ :=
      fun v ↦ match v.val with | .inl _ => 1 | .inr 0 => 2 | .inr 1 => 1
    (∀ A ⊆ ofBiadjMatrixLeftFinset M,
      ∑ x ∈ A, f' x ≤ ∑ y ∈ ofBiadjMatrixRightFinset M,
        min (f' y) ((ofBiadjMatrix M).betweenEdgeCount {y.val}
          (Subtype.val '' (A : Set V(ofBiadjMatrix M))))) ∧
      ¬ (ofBiadjMatrix M).HasFFactor f' := by
  intro M f'
  have : Finite E(ofBiadjMatrix M) := (finite_edgeSet_ofBiadjMatrix M).to_subtype
  have hXY := isBipartition_ofBiadjMatrix M
  refine ⟨?_, ?_⟩
  · classical
    let g₀ : V(ofBiadjMatrix M) → ℕ :=
      fun v ↦ if v ∈ ofBiadjMatrixLeftFinset M then f' v else 0
    have hgf : ∀ v, g₀ v ≤ f' v := fun v ↦ by dsimp only [g₀]; split_ifs <;> omega
    have hgY : ∀ y ∈ ofBiadjMatrixRightFinset M, g₀ y = 0 := fun y hy ↦
      ite_eq_right_iff.mpr fun hxX ↦ absurd hxX (Finset.disjoint_right.mp hXY.disjoint hy)
    let B₀ : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    obtain ⟨H, hHM, hdegL, hdegR⟩ := exists_spanning_degree_ofBiadjMatrix_fin2 M B₀
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    have hGF : (ofBiadjMatrix M).HasGFFactor g₀ f' := by
      refine hasGFFactor_iff.mpr ⟨H, isGFFactor_iff_degree.mpr ⟨hHM, fun v ↦ ?_⟩⟩
      rcases v with ⟨i | j, hv⟩
      · have hvL : (⟨.inl i, hv⟩ : V(ofBiadjMatrix M)) ∈ ofBiadjMatrixLeftFinset M :=
          (mem_ofBiadjMatrixLeftFinset_iff M _).mpr ⟨i, rfl⟩
        rw [show g₀ ⟨.inl i, hv⟩ = f' ⟨.inl i, hv⟩ from
          ite_eq_left_iff.mpr fun hnot ↦ absurd hvL hnot, hdegL i]
        fin_cases i <;> simp [B₀, f']
      · have hvR : (⟨.inr j, hv⟩ : V(ofBiadjMatrix M)) ∈ ofBiadjMatrixRightFinset M :=
          (mem_ofBiadjMatrixRightFinset_iff M _).mpr ⟨j, rfl⟩
        rw [hgY ⟨.inr j, hv⟩ hvR, hdegR j]
        fin_cases j <;> simp [B₀, f']
    have hmin₀ := (hXY.forall_cut_le_iff_forall_sum_le_sum_min g₀ f').mp
      ((hXY.hasGFFactor_of_zero_right_iff hgf hgY).mp hGF)
    intro A hAX
    rw [show ∑ x ∈ A, f' x = ∑ x ∈ A, g₀ x from
      Finset.sum_congr rfl fun x hx ↦ (ite_eq_left_iff.mpr fun hnot ↦ absurd (hAX hx) hnot).symm]
    exact hmin₀ A hAX
  · rw [hXY.hasFFactor_iff_ore f']
    rintro ⟨hbal, -⟩
    rw [sum_ofBiadjMatrixLeftFinset M, sum_ofBiadjMatrixRightFinset M] at hbal
    simp only [inlVert, inrVert, Fin.sum_univ_two, f'] at hbal
    omega

end Witnesses

end Graph
