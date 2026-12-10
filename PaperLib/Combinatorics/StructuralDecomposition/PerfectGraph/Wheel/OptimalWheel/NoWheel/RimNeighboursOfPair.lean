/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Rim neighbours of a vertex seeing a complete edge

Let `(C, Y)` be an optimal wheel in a graph of the class `F₈` with no balanced skew partition. A
vertex off the wheel, not `Y`-complete, that is adjacent to two consecutive `Y`-complete rim
vertices `c₂` and `f` has all its rim neighbours among `e`, `c₂` and `f`. Here `e` and `f` are the
two rim neighbours of `c₂`.

## Main results

* `rim_neighbours_subset_of_adj_complete_pair`: the rim neighbours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Four distinct rim vertices adjacent to `v` witness at least four rim neighbours. -/
private theorem four_neighbours [Finite V] {G : SimpleGraph V} {C : List V}
    {v p₁ p₂ p₃ r : V} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp₁C : p₁ ∈ C) (hp₂C : p₂ ∈ C) (hp₃C : p₃ ∈ C) (hrC : r ∈ C)
    (hvp₁ : G.Adj v p₁) (hvp₂ : G.Adj v p₂) (hvp₃ : G.Adj v p₃) (hvr : G.Adj v r)
    (hr₁ : r ≠ p₁) (hr₂ : r ≠ p₂) (hr₃ : r ≠ p₃) :
    4 ≤ {c : V | c ∈ C ∧ G.Adj v c}.ncard := by
  have := Fintype.ofFinite V
  have hcard : ({p₁, p₂, p₃, r} : Set V).ncard = 4 := by
    simp [h12, h13, h23, Ne.symm hr₁, Ne.symm hr₂, Ne.symm hr₃]
  have hsub : ({p₁, p₂, p₃, r} : Set V) ⊆ {c : V | c ∈ C ∧ G.Adj v c} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hp₁C, hvp₁⟩
    · exact ⟨hp₂C, hvp₂⟩
    · exact ⟨hp₃C, hvp₃⟩
    · exact ⟨hrC, hvr⟩
  rw [← hcard]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Every vertex of a consecutive triple on a rotation of `C` belongs to `C`. -/
private theorem mem_rim_of_block {C : List V} {a b c : V}
    (hblock : ∃ k : ℕ, [a, b, c] <+: C.rotate k ∨ [c, b, a] <+: C.rotate k) :
    a ∈ C ∧ b ∈ C ∧ c ∈ C := by
  obtain ⟨k, h | h⟩ := hblock
  · exact ⟨List.mem_rotate.mp (h.subset (by simp)),
      List.mem_rotate.mp (h.subset (by simp)), List.mem_rotate.mp (h.subset (by simp))⟩
  · exact ⟨List.mem_rotate.mp (h.subset (by simp)),
      List.mem_rotate.mp (h.subset (by simp)), List.mem_rotate.mp (h.subset (by simp))⟩

/-- In the three-consecutive-complete-neighbours outcome, every rim neighbour of `v` lies in
`{e, c₂, f}`. -/
private theorem rim_neighbours_of_triple_case [Finite V] {G : SimpleGraph V} {C : List V}
    {Y : Set V} {v e c₂ f p₁ p₂ p₃ : V} (hw : IsWheel G C Y)
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvNC : ¬ VertexComplete G v Y)
    (hnokite : ¬ ∃ q : V, IsKite G C Y q) (hc2C : c₂ ∈ C) (hfC : f ∈ C) (hc2f : G.Adj c₂ f)
    (hnbcOnly : ∀ w ∈ C, G.Adj c₂ w → w = f ∨ w = e)
    (hvc2 : G.Adj v c₂) (hvf : G.Adj v f)
    (hfedge : ∀ x ∈ C, G.Adj f x → VertexComplete G x Y → x = c₂)
    (hP : IsPathList G [p₁, p₂, p₃])
    (hblock : ∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k)
    (hp₁ : VertexComplete G p₁ (Y ∪ {v})) (hp₂ : VertexComplete G p₂ (Y ∪ {v}))
    (hp₃ : VertexComplete G p₃ (Y ∪ {v})) :
    ∀ w ∈ C, G.Adj v w → w = e ∨ w = c₂ ∨ w = f := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hp₁C, hp₂C, hp₃C⟩ := mem_rim_of_block hblock
  have hvp₁ : G.Adj v p₁ := (hp₁ v (Or.inr rfl)).symm
  have hvp₂ : G.Adj v p₂ := (hp₂ v (Or.inr rfl)).symm
  have hvp₃ : G.Adj v p₃ := (hp₃ v (Or.inr rfl)).symm
  have hp₁Y : VertexComplete G p₁ Y := fun x hx => hp₁ x (Or.inl hx)
  have hp₂Y : VertexComplete G p₂ Y := fun x hx => hp₂ x (Or.inl hx)
  have hp₃Y : VertexComplete G p₃ Y := fun x hx => hp₃ x (Or.inl hx)
  have hnd : ([p₁, p₂, p₃] : List V).Nodup := path_nodup hP
  have h12 : p₁ ≠ p₂ := by intro h; subst h; simp at hnd
  have h13 : p₁ ≠ p₃ := by intro h; subst h; simp at hnd
  have h23 : p₂ ≠ p₃ := by intro h; subst h; simp at hnd
  have hadj12 : G.Adj p₁ p₂ := by simpa using path_adj_succ hP (i := 0) (by simp)
  have hadj23 : G.Adj p₂ p₃ := by simpa using path_adj_succ hP (i := 1) (by simp)
  have hnadj13 : ¬ G.Adj p₁ p₃ := by
    have := path_adj_iff hP (i := 0) (j := 2) (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
    rw [this]; omega
  have hall : ∀ x : V, x ∈ C → G.Adj v x → x = p₁ ∨ x = p₂ ∨ x = p₃ := by
    intro x hxC hvx; by_contra hcon; push Not at hcon; obtain ⟨hx1, hx2, hx3⟩ := hcon
    refine hnokite ⟨v, hw, hvY, hvC, hvNC,
      four_neighbours h12 h13 h23 hp₁C hp₂C hp₃C hxC hvp₁ hvp₂ hvp₃ hvx hx1 hx2 hx3, ?_⟩
    obtain ⟨k, hk | hk⟩ := hblock
    · exact ⟨p₁, p₂, p₃, ⟨k, hk⟩, hvp₁, hvp₂, hvp₃, hp₁Y, hp₂Y, hp₃Y⟩
    · exact ⟨p₃, p₂, p₁, ⟨k, hk⟩, hvp₃, hvp₂, hvp₁, hp₃Y, hp₂Y, hp₁Y⟩
  have hc2P := hall c₂ hc2C hvc2
  have hfP := hall f hfC hvf
  have hmid : p₂ = c₂ := by
    by_cases hp2f : p₂ = f
    · exfalso; subst hp2f
      rcases hc2P with h | h | h
      · exact h13 (h.symm.trans (hfedge p₃ hp₃C hadj23 hp₃Y).symm)
      · exact hc2f.ne h
      · exact h13 ((hfedge p₁ hp₁C hadj12.symm hp₁Y).trans h)
    · by_cases hp2c : p₂ = c₂
      · exact hp2c
      · exfalso
        have hc : c₂ = p₁ ∨ c₂ = p₃ :=
          hc2P.elim Or.inl (fun h => h.elim (fun h' => absurd h'.symm hp2c) Or.inr)
        have hf : f = p₁ ∨ f = p₃ :=
          hfP.elim Or.inl (fun h => h.elim (fun h' => absurd h'.symm hp2f) Or.inr)
        rcases hc with hc | hc <;> rcases hf with hf | hf
        · exact hc2f.ne (hc.trans hf.symm)
        · exact hnadj13 (hc ▸ hf ▸ hc2f)
        · exact hnadj13 (hc ▸ hf ▸ hc2f.symm)
        · exact hc2f.ne (hc.trans hf.symm)
  have hp₁ef : p₁ = f ∨ p₁ = e := hnbcOnly p₁ hp₁C (hmid ▸ hadj12.symm)
  have hp₃ef : p₃ = f ∨ p₃ = e := hnbcOnly p₃ hp₃C (hmid ▸ hadj23)
  intro w hwC hvw
  rcases hall w hwC hvw with h | h | h
  · exact hp₁ef.elim (fun he => Or.inr (Or.inr (h.trans he))) (fun he => Or.inl (h.trans he))
  · exact Or.inr (Or.inl (h.trans hmid))
  · exact hp₃ef.elim (fun he => Or.inr (Or.inr (h.trans he))) (fun he => Or.inl (h.trans he))

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Let
`e` and `f` be the rim neighbours of `c₂`, where `c₂` and `f` are `Y`-complete and `c₂` is the only
`Y`-complete rim neighbour of `f`. If `v` is off the wheel, not `Y`-complete, and adjacent to `c₂`
and `f`, then every rim neighbour of `v` is `e`, `c₂` or `f`. -/
theorem rim_neighbours_subset_of_adj_complete_pair [Finite V] {G : SimpleGraph V} (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (v e c₂ f : V) (hvC : v ∉ C) (hvY : v ∉ Y) (hvNC : ¬ VertexComplete G v Y)
    (hc2C : c₂ ∈ C) (hnbc : IsRimNeighbours G C c₂ f e)
    (hc2Y : VertexComplete G c₂ Y) (hfY : VertexComplete G f Y)
    (hvc2 : G.Adj v c₂) (hvf : G.Adj v f)
    (hfedge : ∀ x ∈ C, G.Adj f x → VertexComplete G x Y → x = c₂) :
    ∀ w ∈ C, G.Adj v w → w = e ∨ w = c₂ ∨ w = f := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨-, hfC, -, hc2f, -, hnbcOnly⟩ := hnbc
  have hnokite : ¬ ∃ q : V, IsKite G C Y q :=
    not_exists_kite_of_optimalWheel G hG hbsp C Y hopt
  have heven := even_cycCount_of_wheel hBerge hw
  have hopp : OppositeWheelParity G C Y c₂ f :=
    ⟨hc2f.ne, hc2C, hfC,
      not_sameWheelParity_of_edgeComplete hC heven hc2C hfC ⟨hc2f, hc2Y, hfY⟩⟩
  have htri := rim_neighbours_of_opposite_parity
    G hG.1.1 C Y hw v hvC hvY hvNC c₂ f hvc2 hvf hopp
  rcases htri.2 with ⟨a₁, a₂, -, hneighbors, -, -, -⟩ |
      ⟨p₁, p₂, p₃, hP, hblock, hp₁, hp₂, hp₃, -⟩ | hlarger
  · intro w hwC hvw
    have hmem : ∀ x : V, x ∈ C → G.Adj v x → x = a₁ ∨ x = a₂ := fun x hxC hvx => by
      have : x ∈ ({a₁, a₂} : Set V) := by rw [← hneighbors]; exact ⟨hxC, hvx⟩
      simpa using this
    rcases hmem c₂ hc2C hvc2 with hc | hc <;> rcases hmem f hfC hvf with hf | hf <;>
      rcases hmem w hwC hvw with hh | hh
    · exact absurd (hc.trans hf.symm) hc2f.ne
    · exact absurd (hc.trans hf.symm) hc2f.ne
    · exact Or.inr (Or.inl (hh.trans hc.symm))
    · exact Or.inr (Or.inr (hh.trans hf.symm))
    · exact Or.inr (Or.inr (hh.trans hf.symm))
    · exact Or.inr (Or.inl (hh.trans hc.symm))
    · exact absurd (hc.trans hf.symm) hc2f.ne
    · exact absurd (hc.trans hf.symm) hc2f.ne
  · exact rim_neighbours_of_triple_case hw hvC hvY hvNC hnokite hc2C hfC hc2f hnbcOnly hvc2 hvf
      hfedge hP hblock hp₁ hp₂ hp₃
  · exact (hopt.2 ⟨C, Y ∪ {v}, hlarger, ssubset_union_singleton hvY⟩).elim

end PaperLib.PerfectGraph
