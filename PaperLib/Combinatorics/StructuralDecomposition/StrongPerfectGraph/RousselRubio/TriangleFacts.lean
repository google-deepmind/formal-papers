/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets

/-!
# Small facts about triangles and their reflections

The vertices of a triangle are distinct, and every vertex of a triangle has a partner in a
reflection of the triangle.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The three vertices of a triangle are pairwise distinct. -/
theorem IsTriangle.pairwise_ne
    {V : Type*} {G : SimpleGraph V} {b₁ b₂ b₃ : V}
    (h : IsTriangle G ({b₁, b₂, b₃} : Set V)) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
  have hpair : ∀ a b : V, ({a, b} : Set V).ncard ≤ 2 := by
    intro a b
    have hle := Set.ncard_insert_le a ({b} : Set V)
    simpa using hle
  have hcard := h.1
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₂ b₃; omega)
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₂ b₃; omega)
  · have hs : ({b₁, b₂, b₃} : Set V) = ({b₁, b₃} : Set V) := by
      ext v
      simp [he]
    rw [hs] at hcard
    exact (by have := hpair b₁ b₃; omega)

/-- Every vertex of the first triangle has its matched vertex in a reflection, and it has
no other neighbour in the reflected triangle. -/
theorem IsReflectionOfTriangle.exists_partner {V : Type*} {G : SimpleGraph V} {a₀ a₁ a₂ b₀ b₁ b₂
    u : V}
    (h : IsReflectionOfTriangle G a₀ a₁ a₂ b₀ b₁ b₂)
    (hu : u ∈ ({a₀, a₁, a₂} : Set V)) :
    ∃ v ∈ ({b₀, b₁, b₂} : Set V), G.Adj u v ∧
      ∀ w ∈ ({a₀, a₁, a₂} : Set V), w ≠ u → ¬ G.Adj w v := by
  classical
  obtain ⟨_, ⟨hBcard, _⟩, _, hbij⟩ := h
  obtain ⟨hb₀₁, hb₀₂, hb₁₂⟩ := ne_of_ncard_triple_eq_three hBcard
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · refine ⟨b₀, by simp, (hbij _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₀ (by simp)).mp hadj with hw | hw | hw
    · exact hne hw.1
    · exact hb₀₁ hw.2
    · exact hb₀₂ hw.2
  · refine ⟨b₁, by simp,
      (hbij _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₁ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₁ hw.2.symm
    · exact hne hw.1
    · exact hb₁₂ hw.2
  · refine ⟨b₂, by simp,
      (hbij _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
    intro w hw hne hadj
    rcases (hbij w hw b₂ (by simp)).mp hadj with hw | hw | hw
    · exact hb₀₂ hw.2.symm
    · exact hb₁₂ hw.2.symm
    · exact hne hw.1

/-- From a reflection of the triangle `{a₁,a₂,a₃}`: two distinct vertices `u ≠ v` of the
triangle have *adjacent* partners `bu`, `bv` in the reflecting triangle. -/
theorem IsReflectionOfTriangle.exists_adj_pair {V : Type*} {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂
    b₃ : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    {u v : V} (hu : u ∈ ({a₁, a₂, a₃} : Set V)) (hv : v ∈ ({a₁, a₂, a₃} : Set V))
    (huv : u ≠ v) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), ∃ bv ∈ ({b₁, b₂, b₃} : Set V),
      G.Adj u bu ∧ G.Adj v bv ∧ G.Adj bu bv := by
  classical
  obtain ⟨hA, hB, hdisj, hiff⟩ := h
  obtain ⟨hb12, hb13, hb23⟩ := IsTriangle.pairwise_ne hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b₁, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb12⟩
  · exact ⟨b₁, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb13⟩
  · exact ⟨b₂, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb12)⟩
  · exact absurd rfl huv
  · exact ⟨b₂, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb23⟩
  · exact ⟨b₃, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb13)⟩
  · exact ⟨b₃, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb23)⟩
  · exact absurd rfl huv

end PaperLib.PerfectGraph
