/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StripEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Joining an outside path to a rung

Let `q` be a path outside a maximal staircase from `p₁` to `p₂`, where `p₁` sees `a₀` and `a₂`, and
`p₂` sees a vertex of the rung `R₁` other than `a₁`. Take the last neighbour of `p₂` on `R₁`. The
path followed by the rest of `R₁` is a new rung that forms a step with `R₂`. So `p₁` can be added to
`A` and the rest of `q` to `C`, contrary to maximality. This file proves this, and the same with `A`
and `B` exchanged.

## Main results

* `MaximalStaircase.eq_zero_of_joinsTriangleToRung`: the version for the triangle `{a₀, a₁, a₂}`
* `MaximalStaircase.eq_zero_of_joinsTriangleToRung_right`: the version for `{b₀, b₁, b₂}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ p₁ p₂ : V}
  {R₀ R₁ R₂ q : List V}

/-- Let the staircase be maximal with a step `a₁-R₁-b₁, a₂-R₂-b₂`. Then there is no path `q` outside
it from `p₁` to `p₂` such that the only edge from `q` to `R₀` is `p₁a₀`, the only edge from `q` to
`R₂` is `p₁a₂`, and in `q` the vertex `p₂`, and no other, has a neighbour in `R₁ \ {a₁}`. -/
private theorem false_of_path_from_left_ends (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hq : IsPathFrom G q p₁ p₂)
    (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀)
    (hcross₀ : ∀ x ∈ q, ∀ z ∈ R₀, G.Adj x z ↔ x = p₁ ∧ z = a₀)
    (hcross₂ : ∀ x ∈ q, ∀ z ∈ R₂, G.Adj x z ↔ x = p₁ ∧ z = a₂)
    (hattach : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj p₂ y)
    (honly : ∀ x ∈ q, ∀ z ∈ R₁, z ≠ a₁ → G.Adj x z → x = p₂) : False := by
  have hpq := hq.ends_mem.1
  have hqstrip : ∀ x ∈ q, x ∉ A ∪ B ∪ C := fun x hx h => hqout x hx (Or.inr h)
  obtain ⟨S, s, hSub, hS₁, hS, hlast⟩ :=
    hstep.rung₁.isPathFrom.exists_suffix_from_last_of_ne hattach
  have hSne : ∀ x ∈ S, x ≠ a₁ := fun _ hx => ne_of_mem_of_not_mem hx hS₁
  have hT : IsPathFrom G (q ++ S) p₁ b₁ := hq.append hS
    (fun x hx hm => hqstrip x hx (hstep.rung₁.mem_strip x (hSub.subset hm))) fun x hx z hz => by
      refine ⟨fun hadj => ?_, fun h => h.1 ▸ (hlast z hz).2 h.2⟩
      obtain rfl := honly x hx z (hSub.subset hz) (hSne z hz) hadj
      exact ⟨rfl, (hlast z hz).1 hadj⟩
  have hSufStrip : ∀ x ∈ S, x ∈ A ∪ B ∪ C := fun x hx =>
    hstep.rung₁.mem_strip x (hSub.subset hx)
  have hp₁ : ∀ x ∈ S, x ≠ p₁ := fun x hx he => hqstrip p₁ hpq (he ▸ hSufStrip x hx)
  have hb₁ := hstep.rung₁.mem_strip b₁ hstep.rung₁.last_mem
  have hTq : ∀ x ∈ q ++ S, x ∉ A ∪ B ∪ C → x ∈ q := fun x hx hxS =>
    (List.mem_append.mp hx).resolve_right fun h => hxS (hSufStrip x h)
  refine hMax.false_of_new_rung hstep.rung₂ hT (fun h => hqstrip p₁ hpq (h ▸ hb₁))
    (fun x hx hxS => ?_) (List.mem_append_left _ hpq) (hqstrip p₁ hpq) (fun x hx hx₂ => ?_)
    (fun x hx z hz => ?_) fun x hx hxS => ⟨fun h => hqout x (hTq x hx hxS) (Or.inl h),
      fun z hz => (hcross₀ x (hTq x hx hxS) z hz).trans ?_⟩
  · have hx := (List.mem_append.mp hx).resolve_left fun h => hqstrip x h hxS
    exact ⟨iff_of_false (fun h => hSne x hx (hstep.rung₁.eq_left x (hSub.subset hx) h)) (hp₁ x hx),
      hstep.rung₁.eq_right x (hSub.subset hx), fun h => h ▸ hstep.rung₁.right_mem⟩
  · exact (List.mem_append.mp hx).elim (fun h => hqstrip x h (hstep.rung₂.mem_strip x hx₂))
      fun h => hstep.disjoint x (hSub.subset h) hx₂
  · rcases List.mem_append.mp hx with hx | hx
    · rw [hcross₂ x hx z hz, or_iff_left (mt And.left fun h : x = b₁ => hqstrip x hx (h ▸ hb₁))]
    · rw [hstep.adj_iff x (hSub.subset hx) z hz, or_iff_right (mt And.left (hSne x hx)),
        or_iff_right (mt And.left (hp₁ x hx))]
  · exact (or_iff_left (mt And.left fun h : x = b₁ => hxS (h ▸ hb₁))).symm

/-- Let the staircase be maximal, and consider the prism of its banister and a step. If a path
outside the staircase joins two vertices of the triangle `{a₀, a₁, a₂}` to the third path of the
prism, then the third path is the banister. Otherwise it is a rung `Rᵢ`, and the path together with
a proper suffix of `Rᵢ` is a rung of a larger staircase. -/
theorem MaximalStaircase.eq_zero_of_joinsTriangleToRung (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hq : IsPathFrom G q p₁ p₂)
    (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀) {m : Fin 3}
    (h : JoinsTriangleToRung G ![a₀, a₁, a₂] ![R₀, R₁, R₂] m q p₁ p₂) : m = 0 := by
  have hprism := hMax.isBanister.isPrism hstep
  have hcross : ∀ l ≠ m, ∀ x ∈ q, ∀ z ∈ ![R₀, R₁, R₂] l,
      G.Adj x z ↔ x = p₁ ∧ z = ![a₀, a₁, a₂] l := by
    refine fun l hl x hx z hz => ⟨fun hxz => ?_, fun h' => h'.1 ▸ h'.2 ▸ h.adj hl⟩
    rcases h.eq_of_adj hx hz (fun he => hprism.disjoint hl hz (he ▸ hprism.a_mem m)) hxz with h | h
    exacts [⟨h.1, h.2.2⟩, absurd h.2 hl]
  have honly : ∀ x ∈ q, ∀ z ∈ ![R₀, R₁, R₂] m, z ≠ ![a₀, a₁, a₂] m → G.Adj x z → x = p₂ :=
    fun x hx z hz hne hxz => ((h.eq_of_adj hx hz hne hxz).resolve_left fun h => h.2.1 rfl).1
  fin_cases m
  · rfl
  · exact (false_of_path_from_left_ends hMax hstep hq hqout (hcross 0 (by decide))
      (hcross 2 (by decide)) h.exists_adj honly).elim
  · exact (false_of_path_from_left_ends hMax hstep.symm hq hqout (hcross 0 (by decide))
      (hcross 1 (by decide)) h.exists_adj honly).elim

/-- The version of `MaximalStaircase.eq_zero_of_joinsTriangleToRung` for the triangle
`{b₀, b₁, b₂}`. -/
theorem MaximalStaircase.eq_zero_of_joinsTriangleToRung_right
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hq : IsPathFrom G q p₁ p₂) (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀) {m : Fin 3}
    (h : JoinsTriangleToRung G ![b₀, b₁, b₂] ![R₀, R₁, R₂] m q p₁ p₂) : m = 0 := by
  refine (maximalStaircase_swap.mp hMax).eq_zero_of_joinsTriangleToRung hstep.swap hq
    (by rwa [staircaseVertices_swap_ends]) (JoinsTriangleToRung.of_reverse ?_)
  convert h using 1
  funext i
  fin_cases i <;> simp

end PaperLib.PerfectGraph
