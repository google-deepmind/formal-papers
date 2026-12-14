/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
import Mathlib.Tactic.TypeStar

/-!
# The path strip against the offspring

Let `R` be a path from `r` to `s`, and let `T` be an antistrip whose antirungs each have one end
adjacent to `r` and the other adjacent to `s`. Suppose `r` and `s` are both adjacent to every vertex
of the middle set of `T`, no vertex of an end set of `T` is adjacent to both, and the interior of
`R` has no neighbours in `T`. This file shows that the path strip of `R` is parallel to the
offspring of `T` belonging to the neighbours of `r`, and co-parallel to the offspring belonging to
the neighbours of `s`. It also shows that a twist stays a twist when its two antistrips are replaced
by offspring.

## Main results

* `parallel_pathStrip_offspring`: parallel to one offspring
* `coParallel_pathStrip_offspring`: co-parallel to the other

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

section

variable {Tx : Set V × Set V × Set V} {R : List V} {r s : V}

/-- A vertex of the offspring belonging to `W` lying in `Y` is the last vertex of an antirung
whose first vertex lies in `W`. -/
private theorem exists_antirung_of_mem_Y (hTx : IsAntistrip G Tx) {W : Set V} {v : V}
    (hv : v ∈ offspringVertices G Tx W) (hvY : v ∈ Tx.2.2) :
    ∃ (Q : List V) (x : V), IsSRung Gᶜ Tx Q ∧ IsPathFrom Gᶜ Q x v ∧ x ∈ W := by
  obtain ⟨Q, hQ, hvQ, x, hx, hxW⟩ := hv
  obtain ⟨X, Z, Y⟩ := Tx
  obtain ⟨a, b, hpath, ha, hb, htail, hlast, hint⟩ := id hQ
  have hax : a = x := Option.some.inj (hpath.2.1.symm.trans hx)
  have hbv : b = v :=
    Option.some.inj (hpath.2.2.symm.trans (antirung_getLast?_eq_of_mem_right hTx hQ hvQ hvY))
  exact ⟨Q, x, hQ, hax ▸ hbv ▸ hpath, hxW⟩

/-- Let `T` be an antistrip and `R` a path from `r` to `s`. Suppose every antirung of `T` has one
end adjacent to `r` and the other adjacent to `s`, both `r` and `s` are adjacent to every vertex of
the middle set of `T`, no vertex of the end sets of `T` is adjacent to both, and the interior of `R`
has no neighbours in `T`. Then the path strip of `R` is parallel to the offspring of `T` for the
neighbours of `r`. -/
theorem parallel_pathStrip_offspring (hTx : IsAntistrip G Tx)
    (hsplit : ∀ (Q : List V) (x y : V), IsSRung Gᶜ Tx Q → IsPathFrom Gᶜ Q x y →
      (G.Adj r x ∧ G.Adj s y) ∨ (G.Adj s x ∧ G.Adj r y))
    (hZx : ∀ z ∈ Tx.2.1, G.Adj r z ∧ G.Adj s z)
    (hXYx : ∀ z ∈ Tx.1 ∪ Tx.2.2, ¬ (G.Adj r z ∧ G.Adj s z))
    (hintx : G.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices Tx)) :
    ParallelStripAntistrip G (pathStrip R r s)
      (offspring G Tx {z : V | G.Adj r z}) := by
  have hY : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj r z} → v ∈ Tx.2.2 → G.Adj s v := by
    intro v hv hvY
    obtain ⟨Q, x, hQ, hpath, hxW⟩ := exists_antirung_of_mem_Y hTx hv hvY
    rcases hsplit Q x v hQ hpath with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · obtain ⟨a, b, hpath', ha, -, -, -, -⟩ := id hQ
      have hax : a = x := Option.some.inj (hpath'.2.1.symm.trans hpath.2.1)
      exact absurd ⟨hxW, h⟩ (hXYx x (Or.inl (hax ▸ ha)))
  have hX : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj r z} → v ∈ Tx.1 → G.Adj r v :=
    fun v hv hvX => mem_of_mem_offspringVertices_left hTx hv hvX
  have hnoint : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj r z} →
      ∀ w ∈ interior R, ¬ G.Adj v w :=
    fun v hv w hw hadj => hintx hw (offspringVertices_subset Tx _ hv) hadj.symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro v rfl w (hw | hw)
    · exact hX w hw.1 hw.2
    · exact (hZx w hw.2).1
  · rintro v rfl w (hw | hw)
    · exact hY w hw.1 hw.2
    · exact (hZx w hw.2).2
  · rintro x hx w (rfl | hw) hadj
    · exact hXYx x (Or.inl hx.2) ⟨hX x hx.1 hx.2, hadj.symm⟩
    · exact hnoint x hx.1 w hw hadj
  · rintro y hy w (rfl | hw) hadj
    · exact hXYx y (Or.inr hy.2) ⟨hadj.symm, hY y hy.1 hy.2⟩
    · exact hnoint y hy.1 w hw hadj

/-- Let `T` be an antistrip and `R` a path from `r` to `s`. Suppose every antirung of `T` has one
end adjacent to `r` and the other adjacent to `s`, both `r` and `s` are adjacent to every vertex of
the middle set of `T`, no vertex of the end sets of `T` is adjacent to both, and the interior of `R`
has no neighbours in `T`. Then the path strip of `R` is co-parallel to the offspring of `T` for the
neighbours of `s`. -/
theorem coParallel_pathStrip_offspring (hTx : IsAntistrip G Tx)
    (hsplit : ∀ (Q : List V) (x y : V), IsSRung Gᶜ Tx Q → IsPathFrom Gᶜ Q x y →
      (G.Adj r x ∧ G.Adj s y) ∨ (G.Adj s x ∧ G.Adj r y))
    (hZx : ∀ z ∈ Tx.2.1, G.Adj r z ∧ G.Adj s z)
    (hXYx : ∀ z ∈ Tx.1 ∪ Tx.2.2, ¬ (G.Adj r z ∧ G.Adj s z))
    (hintx : G.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices Tx)) :
    CoParallel G (pathStrip R r s) (offspring G Tx {z : V | G.Adj s z}) := by
  have hY : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj s z} → v ∈ Tx.2.2 → G.Adj r v := by
    intro v hv hvY
    obtain ⟨Q, x, hQ, hpath, hxW⟩ := exists_antirung_of_mem_Y hTx hv hvY
    rcases hsplit Q x v hQ hpath with ⟨h, -⟩ | ⟨-, h⟩
    · obtain ⟨a, b, hpath', ha, -, -, -, -⟩ := id hQ
      have hax : a = x := Option.some.inj (hpath'.2.1.symm.trans hpath.2.1)
      exact absurd ⟨h, hxW⟩ (hXYx x (Or.inl (hax ▸ ha)))
    · exact h
  have hX : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj s z} → v ∈ Tx.1 → G.Adj s v :=
    fun v hv hvX => mem_of_mem_offspringVertices_left hTx hv hvX
  have hnoint : ∀ v, v ∈ offspringVertices G Tx {z : V | G.Adj s z} →
      ∀ w ∈ interior R, ¬ G.Adj v w :=
    fun v hv w hw hadj => hintx hw (offspringVertices_subset Tx _ hv) hadj.symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro v rfl w (hw | hw)
    · exact hY w hw.1 hw.2
    · exact (hZx w hw.2).1
  · rintro v rfl w (hw | hw)
    · exact hX w hw.1 hw.2
    · exact (hZx w hw.2).2
  · rintro y hy w (rfl | hw) hadj
    · exact hXYx y (Or.inr hy.2) ⟨hY y hy.1 hy.2, hadj.symm⟩
    · exact hnoint y hy.1 w hw hadj
  · rintro x hx w (rfl | hw) hadj
    · exact hXYx x (Or.inl hx.2) ⟨hadj.symm, hX x hx.1 hx.2⟩
    · exact hnoint x hx.1 w hw hadj

end

/-- Monotonicity of `IsTwist` in the two antistrips: an offspring keeps the twist of its
parent. -/
private theorem isTwist_mono {S₁ S₂ T₁ T₂ T₁' T₂' : Set V × Set V × Set V}
    (h : IsTwist G S₁ S₂ T₁ T₂)
    (h1 : T₁'.1 ⊆ T₁.1) (h2 : T₁'.2.1 ⊆ T₁.2.1) (h3 : T₁'.2.2 ⊆ T₁.2.2)
    (k1 : T₂'.1 ⊆ T₂.1) (k2 : T₂'.2.1 ⊆ T₂.2.1) (k3 : T₂'.2.2 ⊆ T₂.2.2) :
    IsTwist G S₁ S₂ T₁' T₂' := by
  have hpar1 : ∀ Sx, ParallelStripAntistrip G Sx T₁ → ParallelStripAntistrip G Sx T₁' :=
    fun Sx h => parallelStripAntistrip_mono h h1 h2 h3
  have hcop1 : ∀ Sx, CoParallel G Sx T₁ → CoParallel G Sx T₁' :=
    fun Sx h => coParallel_mono h h1 h2 h3
  have hpar2 : ∀ Sx, ParallelStripAntistrip G Sx T₂ → ParallelStripAntistrip G Sx T₂' :=
    fun Sx h => parallelStripAntistrip_mono h k1 k2 k3
  have hcop2 : ∀ Sx, CoParallel G Sx T₂ → CoParallel G Sx T₂' :=
    fun Sx h => coParallel_mono h k1 k2 k3
  rcases h with ⟨hag, hd⟩ | ⟨hag, hd⟩
  · exact Or.inl ⟨hag.imp (fun h => ⟨hpar1 _ h.1, hpar1 _ h.2⟩)
      (fun h => ⟨hcop1 _ h.1, hcop1 _ h.2⟩),
      hd.imp (fun h => ⟨hpar2 _ h.1, hcop2 _ h.2⟩) (fun h => ⟨hcop2 _ h.1, hpar2 _ h.2⟩)⟩
  · exact Or.inr ⟨hag.imp (fun h => ⟨hpar2 _ h.1, hpar2 _ h.2⟩)
      (fun h => ⟨hcop2 _ h.1, hcop2 _ h.2⟩),
      hd.imp (fun h => ⟨hpar1 _ h.1, hcop1 _ h.2⟩) (fun h => ⟨hcop1 _ h.1, hpar1 _ h.2⟩)⟩

/-- Monotonicity of `IsTwist` for the offspring of two antistrips. -/
theorem isTwist_offspring {S₁ S₂ T₁ T₂ : Set V × Set V × Set V} (W₁ W₂ : Set V)
    (h : IsTwist G S₁ S₂ T₁ T₂) :
    IsTwist G S₁ S₂ (offspring G T₁ W₁) (offspring G T₂ W₂) :=
  isTwist_mono h (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)
    (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)

end PaperLib.PerfectGraph
