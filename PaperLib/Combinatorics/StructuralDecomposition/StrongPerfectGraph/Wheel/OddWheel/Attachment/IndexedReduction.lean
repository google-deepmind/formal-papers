/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.IndexedConfig
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.TransitionArcs
import Mathlib.Tactic.TypeStar

/-!
# Reaching the indexed configuration

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`.
This file builds the indexed configuration of the last step from an attachment path configuration in
which `X₁` is the single vertex `p₁`. So the last step reduces to the statement that the indexed
configuration cannot occur.

## Main results

* `noSingleRimNeighbourEnd_of_impossible`: the reduction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- Index the vertices of the path `P` in an `AttachmentPathConfig` as a function `f : ℕ → V`. -/
private theorem exists_path_indexing {G : SimpleGraph V} {C : List V} {Y F : Set V} {P : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) :
    ∃ (k : ℕ) (f : ℕ → V), P.length = k + 2 ∧ 2 ≤ k ∧
      (∀ t : ℕ, t < P.length → P[t]? = some (f t)) ∧
      f 0 = x₁ ∧ f 1 = f₁ ∧ f k = fk ∧ f (k + 1) = x₂ ∧
      G.Adj x₁ f₁ ∧ G.Adj fk x₂ ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∈ F) ∧
      (∀ s t : ℕ, s < P.length → t < P.length → s ≠ t → f s ≠ f t) := by
  have hl : 4 ≤ P.length := h.four_le_length
  have hP : IsPathList G P := h.isPathFrom.1
  let k : ℕ := P.length - 2
  have hplen : P.length = k + 2 := by omega
  let f : ℕ → V := fun t => (P[t]?).getD x₁
  have hfdef : ∀ t : ℕ, t < P.length → P[t]? = some (f t) :=
    fun t ht => by simp [f, List.getElem?_eq_getElem ht]
  have hfval : ∀ (t : ℕ) (ht : t < P.length), f t = (P[t]'ht) := by
    intro t ht
    have hd := hfdef t ht
    rw [List.getElem?_eq_getElem ht] at hd
    exact (Option.some_injective _ hd).symm
  have hf0 : f 0 = x₁ := by
    rw [hfval 0 (by omega)]
    exact getElem_zero_of_head? h.isPathFrom.2.1 (by omega)
  have hf1 : f 1 = f₁ := by
    rw [hfval 1 (by omega)]
    exact AttachmentPathConfig.getElem_one h
  have hfk : f k = fk := by
    rw [hfval k (by omega)]
    exact AttachmentPathConfig.getElem_length_sub_two h
  have hfx₂ : f (k + 1) = x₂ := by
    rw [hfval (k + 1) (by omega),
      ← getElem_last_of_getLast? h.isPathFrom.2.2 (show 0 < P.length by omega)]
    exact getElem_congr_idx P _ _ (by omega)
  refine ⟨k, f, hplen, by omega, hfdef, hf0, hf1, hfk, hfx₂, ?_, ?_, ?_, ?_⟩
  · have := path_adj_succ hP (i := 0) (by omega)
    rwa [← hfval 0 (by omega), ← hfval 1 (by omega), hf0, hf1] at this
  · have := path_adj_succ hP (i := k) (by omega)
    rwa [← hfval k (by omega), ← hfval (k + 1) (by omega), hfk, hfx₂] at this
  · intro t h1 h2
    rw [h.eq_interior, Set.mem_ofPred_eq, hfval t (by omega)]
    exact getElem_mem_interior hP (by omega) h1 (by omega)
  · intro s t hs ht hst he
    rw [hfval s hs, hfval t ht] at he
    exact hst ((List.Nodup.getElem_inj_iff hP.nodup).mp he)

/-- If `SingleFirstAttachmentImpossible G` holds, then so does `NoSingleRimNeighbourEnd G`. -/
theorem noSingleRimNeighbourEnd_of_impossible {G : SimpleGraph V}
    (hcon : SingleFirstAttachmentImpossible G) :
    NoSingleRimNeighbourEnd G := by
  classical
  rintro C Y F P x₁ x₂ f₁ fk h hX₁ hX₂ hcross hone
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have hn6 : 6 ≤ C.length := h.isWheel.six_le_holeLength
  have hnpos : 0 < C.length := by omega
  obtain ⟨k, f, hplen, hk2, hfdef, hf0, hf1, hfk, _, hx₁f₁, hfkx₂, hfF, hfne⟩ :=
    exists_path_indexing h
  have hx₁C : x₁ ∈ C := h.x₁_mem_rimAttachments.1
  have hx₂C : x₂ ∈ C := h.x₂_mem_rimAttachments.1
  obtain ⟨b, hb, hbx⟩ := List.getElem_of_mem hx₁C
  have hq0 : cyc C hnpos (b + 0) = x₁ := by rw [Nat.add_zero, cyc_eq hnpos hb]; exact hbx
  have hqmem : ∀ t : ℕ, cyc C hnpos (b + t) ∈ C := fun t => cyc_mem hnpos _
  have hadj01 : G.Adj (cyc C hnpos (b + 0)) (cyc C hnpos (b + 1)) :=
    (cyc_adj hC hnpos (b + 0) (b + 1)).mpr (Or.inl rfl)
  have hadj0n : G.Adj (cyc C hnpos (b + 0)) (cyc C hnpos (b + (C.length - 1))) := by
    refine (cyc_adj hC hnpos (b + 0) (b + (C.length - 1))).mpr (Or.inr ?_)
    rw [Nat.add_zero, show b + (C.length - 1) + 1 = b + C.length by omega, Nat.add_mod_right]
  have hx₁mem : x₁ ∈ rimAttachments G C (F \ {fk}) := by rw [hX₁]; exact ⟨hx₁C, hx₁f₁.symm⟩
  have hmemX₂ : ∀ u : V, u ∈ C → G.Adj fk u → u ∈ rimAttachments G C (F \ {f₁}) := by
    intro u huC hadj; rw [hX₂]; exact ⟨huC, hadj⟩
  -- `X₁` has only one member, which must be `x₁`.
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hone
  have hX₁sing : ∀ u : V, u ∈ C → G.Adj f₁ u → u = x₁ := by
    intro u huC hadj
    have h1 : u ∈ ({w} : Set V) := by rw [← hw]; exact ⟨huC, hadj⟩
    have h2 : x₁ ∈ ({w} : Set V) := by rw [← hw]; exact ⟨hx₁C, hx₁f₁.symm⟩
    rw [Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  -- `X₁` and `X₂` are disjoint.
  have hdisj : ∀ u : V, u ∈ rimAttachments G C (F \ {fk}) →
      u ∈ rimAttachments G C (F \ {f₁}) → False :=
    fun u h1 h2 => (hcross u h1 u h2).1 rfl
  obtain ⟨d₂, hd₂lt, hd₂x⟩ := exists_offset_cyc hnpos b hx₂C
  have hd₂0 : d₂ ≠ 0 := fun he => h.oppositeWheelParity.1 (by rwa [he, hq0] at hd₂x)
  have hd₂1 : d₂ ≠ 1 := fun he => h.not_adj (by rw [← hq0, ← hd₂x, he]; exact hadj01)
  have hd₂n : d₂ ≠ C.length - 1 := fun he => h.not_adj (by rw [← hq0, ← hd₂x, he]; exact hadj0n)
  have hd₂adj : G.Adj (f k) (cyc C hnpos (b + d₂)) := by rw [hfk, hd₂x]; exact hfkx₂
  have hex : ∃ d : ℕ, 1 ≤ d ∧ d < C.length ∧ G.Adj (f k) (cyc C hnpos (b + d)) :=
    ⟨d₂, by omega, hd₂lt, hd₂adj⟩
  obtain ⟨a, ⟨ha1, ha2, ha3⟩, hamin⟩ :=
    exists_min_nat
      (fun d : ℕ => 1 ≤ d ∧ d < C.length ∧ G.Adj (f k) (cyc C hnpos (b + d))) id hex
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hcmax⟩ :=
    exists_max_nat
      (fun d : ℕ => 1 ≤ d ∧ d < C.length ∧ G.Adj (f k) (cyc C hnpos (b + d))) id C.length
      (fun d hd => le_of_lt hd.2.1) hex
  simp only [id_eq] at hamin hcmax
  have had₂ : a ≤ d₂ := hamin d₂ ⟨by omega, hd₂lt, hd₂adj⟩
  have hcd₂ : d₂ ≤ c := hcmax d₂ ⟨by omega, hd₂lt, hd₂adj⟩
  refine hcon C Y P (fun t => cyc C hnpos (b + t)) f b a c k ?_
  refine
    { inF6 := h.inF6
      isWheel := h.isWheel
      b_lt_length := hb
      getElem?_eq_q := fun t => List.getElem?_eq_getElem (Nat.mod_lt _ hnpos)
      isPathList := h.isPathFrom.1
      length_eq := hplen
      two_le_k := hk2
      getElem?_eq_f := hfdef
      f_zero_eq := by rw [hf0, hq0]
      f_notMem_C := fun t h1 h2 => h.notMem_C (f t) (hfF t h1 h2)
      f_notMem_Y := fun t h1 h2 => h.notMem_Y (f t) (hfF t h1 h2)
      not_vertexComplete_f := fun t h1 h2 => h.not_vertexComplete (f t) (hfF t h1 h2)
      adj_f_one_iff := fun u huC => by
        rw [hf1]
        exact ⟨fun hadj => by rw [hq0]; exact hX₁sing u huC hadj,
          fun he => by rw [he, hq0]; exact hx₁f₁.symm⟩
      not_adj_f := fun t ht2 htk u huC hadj => by
        have hmemF : f t ∈ F := hfF t (by omega) (by omega)
        have hne1 : f t ≠ f₁ := by rw [← hf1]; exact hfne t 1 (by omega) (by omega) (by omega)
        have hnek : f t ≠ fk := by rw [← hfk]; exact hfne t k (by omega) (by omega) (by omega)
        exact hdisj u ⟨huC, f t, ⟨hmemF, hnek⟩, hadj.symm⟩ ⟨huC, f t, ⟨hmemF, hne1⟩, hadj.symm⟩
      not_adj_f_k_q_zero := fun hadj => by
        rw [hq0] at hadj
        exact hdisj x₁ hx₁mem (hmemX₂ x₁ hx₁C (by rw [← hfk]; exact hadj))
      adj_f_k_q_a := ha3
      adj_f_k_q_c := hc3
      not_adj_f_k_of_lt_a := fun d hd1 hda hadj => by have := hamin d ⟨hd1, by omega, hadj⟩; omega
      not_adj_f_k_of_c_lt := fun d hdc hdn hadj => by have := hcmax d ⟨by omega, hdn, hadj⟩; omega
      one_le_a := ha1
      a_add_two_le_length := by omega
      two_le_c := by omega
      c_add_one_le_length := by omega
      a_le_c := by omega
      exists_adj_f_k := ⟨d₂, by omega, by omega, hd₂adj⟩
      oppositeWheelParity_q := fun d hadj => by
        rw [hq0]
        exact hcross x₁ hx₁mem (cyc C hnpos (b + d))
          (hmemX₂ (cyc C hnpos (b + d)) (hqmem d) (by rw [← hfk]; exact hadj)) }

end PaperLib.PerfectGraph
