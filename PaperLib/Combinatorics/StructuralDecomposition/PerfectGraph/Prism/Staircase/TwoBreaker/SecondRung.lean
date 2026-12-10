/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.SetOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# No `Q`-complete vertex on the second rung

Choose a step where `a₁` is complete to `Q` and `a₂` is not. The vertex `t` misses `a₀` and `a₂`, so
`Q` cannot be linked onto the triangle `{a₀, a₁, a₂}`. Hence no vertex of `R₂` is complete to `Q`.

## Main results

* `not_vertexComplete_of_mem_second_rung`: no vertex of `R₂` is `Q`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- The initial segment of `R₀` up to `iS`, the singleton `[a₁]`, and the initial segment of `R₂`
up to `j` link `Q` onto the triangle `{a₀, a₁, a₂}`. -/
private theorem setLinkedOntoTriangle_of_first_complete
    {G : SimpleGraph V} {Q : Set V} {a₀ a₁ a₂ b₀ b₂ : V} {R₀ R₂ : List V}
    (hR₀ : IsPathFrom G R₀ a₀ b₀) (hR₂ : IsPathFrom G R₂ a₂ b₂)
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂))
    (ha₁R₀ : ∀ (k : ℕ) (hk : k < R₀.length), G.Adj a₁ (R₀[k]'hk) ↔ k = 0)
    (ha₁R₂ : ∀ v ∈ R₂, G.Adj a₁ v ↔ v = a₂)
    (ha₁R₀mem : a₁ ∉ R₀) (ha₁R₂mem : a₁ ∉ R₂) (hdisj : ∀ x ∈ R₀, x ∉ R₂)
    {iS j : ℕ} (hiS : iS < R₀.length) (hiS0 : 0 < iS) (hiSlast : iS < R₀.length - 1)
    (hj : j < R₂.length) (hj0 : 0 < j)
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q) (ha₁Q : VertexComplete G a₁ Q)
    (hjQ : VertexComplete G (R₂[j]'hj) Q) :
    let P₁ : List V := (R₀.drop 0).take (iS - 0 + 1)
    let P₃ : List V := (R₂.drop 0).take (j - 0 + 1)
    SetLinkedOntoTriangle G Q a₀ a₁ a₂ P₁ [a₁] P₃ := by
  intro P₁ P₃
  have hlen0 : 0 < R₀.length := path_length_pos hR₀.isPathList
  have hlen2 : 0 < R₂.length := path_length_pos hR₂.isPathList
  have h00 : R₀[0]'hlen0 = a₀ := getElem_zero_of_head? hR₀.head?_eq hlen0
  have h0last : R₀[R₀.length - 1]'(by omega) = b₀ := getElem_last_of_getLast? hR₀.getLast?_eq hlen0
  have h20 : R₂[0]'hlen2 = a₂ := getElem_zero_of_head? hR₂.head?_eq hlen2
  have hP₁from : IsPathFrom G P₁ a₀ (R₀[iS]'hiS) := by
    have := isPathFrom_slice hR₀.isPathList hiS0 hiS; rwa [h00] at this
  have hP₃from : IsPathFrom G P₃ a₂ (R₂[j]'hj) := by
    have := isPathFrom_slice hR₂.isPathList hj0 hj; rwa [h20] at this
  have hP₁mem : ∀ x ∈ P₁, ∃ (k : ℕ) (hk : k < R₀.length), k ≤ iS ∧ R₀[k]'hk = x := fun x hx =>
    let ⟨k, hk, _, hki, hkx⟩ := (mem_slice_iff R₀ (by omega) hiS).mp hx
    ⟨k, hk, hki, hkx⟩
  have hP₃mem : ∀ x ∈ P₃, ∃ (k : ℕ) (hk : k < R₂.length), k ≤ j ∧ R₂[k]'hk = x := fun x hx =>
    let ⟨k, hk, _, hki, hkx⟩ := (mem_slice_iff R₂ (by omega) hj).mp hx
    ⟨k, hk, hki, hkx⟩
  have hP₁sub : ∀ x ∈ P₁, x ∈ R₀ := fun x hx =>
    let ⟨_, hk, _, hkx⟩ := hP₁mem x hx; hkx ▸ List.getElem_mem hk
  have hP₃sub : ∀ x ∈ P₃, x ∈ R₂ := fun x hx =>
    let ⟨_, hk, _, hkx⟩ := hP₃mem x hx; hkx ▸ List.getElem_mem hk
  refine ⟨⟨hP₁from.isPathList, isPathList_singleton G a₁, hP₃from.isPathList⟩,
    ⟨fun x hx hx2 => ha₁R₀mem ((by simpa using hx2 : x = a₁) ▸ hP₁sub x hx),
      fun x hx hx3 => hdisj x (hP₁sub x hx) (hP₃sub x hx3),
      fun x hx hx3 => ha₁R₂mem ((by simpa using hx : x = a₁) ▸ hP₃sub x hx3)⟩,
    ⟨Or.inl hP₁from.head?_eq, Or.inl rfl, Or.inl hP₃from.head?_eq⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨⟨R₀[iS]'hiS, (isPathFrom_ends_mem hP₁from).2, hsQ⟩, ⟨a₁, by simp, ha₁Q⟩,
      ⟨R₂[j]'hj, (isPathFrom_ends_mem hP₃from).2, hjQ⟩⟩⟩
  · intro x hx y hy
    have hya : y = a₁ := by simpa using hy
    subst hya
    obtain ⟨k, hk, -, rfl⟩ := hP₁mem x hx
    refine ⟨fun hadj => ?_, fun ⟨hxa, _⟩ => ?_⟩
    · have hk0 : k = 0 := (ha₁R₀ k hk).mp hadj.symm
      subst hk0; exact ⟨h00, rfl⟩
    · have hk0 : k = 0 := by_contra fun hne =>
        path_ne_of_ne_index hR₀.isPathList hk hlen0 hne (hxa.trans h00.symm)
      subst hk0; exact ((ha₁R₀ 0 hlen0).mpr rfl).symm
  · intro x hx y hy
    rw [hc02 x (hP₁sub x hx) y (hP₃sub y hy)]
    refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
    obtain ⟨k, hk, hki, rfl⟩ := hP₁mem x hx
    exact absurd (h'.1.trans h0last.symm)
      (path_ne_of_ne_index hR₀.isPathList hk (by omega) (by omega))
  · intro x hx y hy
    have hxa : x = a₁ := by simpa using hx
    subst hxa
    rw [ha₁R₂ y (hP₃sub y hy)]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- Let `G` be Berge and `Q` anticonnected. Let `R₀` be a path from `a₀` to `b₀` and `R₂` a path
from `a₂` to `b₂`, joined only by the edges `a₀a₂` and `b₀b₂`. Let `s` be the first and `t` the last
`Q`-complete vertex of `R₀`. If `t` misses `a₁` and `a₂`, `a₁` is complete to `Q` and `a₂` is not,
then no vertex of `R₂` is complete to `Q`. -/
theorem not_vertexComplete_of_mem_second_rung [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (Q : Set V) (hQanti : AnticonnectedSet G Q)
    (a₀ a₁ a₂ b₀ b₂ : V) (R₀ R₂ : List V)
    (hR₀ : IsPathFrom G R₀ a₀ b₀) (hR₂ : IsPathFrom G R₂ a₂ b₂)
    (hc02 : ∀ u ∈ R₀, ∀ v ∈ R₂, (G.Adj u v ↔ (u = a₀ ∧ v = a₂) ∨ (u = b₀ ∧ v = b₂)))
    (ha₁R₀ : ∀ (k : ℕ) (hk : k < R₀.length), (G.Adj a₁ (R₀[k]'hk) ↔ k = 0))
    (ha₁R₂ : ∀ v ∈ R₂, (G.Adj a₁ v ↔ v = a₂))
    (ha₁R₀mem : a₁ ∉ R₀) (ha₁R₂mem : a₁ ∉ R₂) (hdisj : ∀ x ∈ R₀, x ∉ R₂)
    (ha₁Q0 : a₁ ∉ Q)
    (iS iT : ℕ) (hiS : iS < R₀.length) (hiT : iT < R₀.length)
    (hiS0 : 0 < iS) (hiSlast : iS < R₀.length - 1) (h2iT : 2 ≤ iT)
    (hminS : ∀ (k : ℕ) (hk : k < R₀.length), k < iS → ¬ VertexComplete G (R₀[k]'hk) Q)
    (hsQ : VertexComplete G (R₀[iS]'hiS) Q)
    (htQ : VertexComplete G (R₀[iT]'hiT) Q)
    (hta₁ : ¬ G.Adj (R₀[iT]'hiT) a₁) (hta₂ : ¬ G.Adj (R₀[iT]'hiT) a₂)
    (ha₁Q : VertexComplete G a₁ Q) (ha₂Q : ¬ VertexComplete G a₂ Q) :
    ∀ w ∈ R₂, ¬ VertexComplete G w Q := by
  have := Fintype.ofFinite V
  classical
  intro w hwR₂ hwQ
  have hlen0 : 0 < R₀.length := path_length_pos hR₀.isPathList
  have hlen2 : 0 < R₂.length := path_length_pos hR₂.isPathList
  have h00 : R₀[0]'hlen0 = a₀ := getElem_zero_of_head? hR₀.head?_eq hlen0
  have h20 : R₂[0]'hlen2 = a₂ := getElem_zero_of_head? hR₂.head?_eq hlen2
  have hex : ∃ j : ℕ, ∃ hj : j < R₂.length, VertexComplete G (R₂[j]'hj) Q :=
    let ⟨k, hk, hkw⟩ := List.getElem_of_mem hwR₂; ⟨k, hk, hkw ▸ hwQ⟩
  let j : ℕ := Nat.find hex
  obtain ⟨hj, hjQ⟩ := Nat.find_spec hex
  have hjmin : ∀ (k : ℕ) (hk : k < R₂.length), k < j → ¬ VertexComplete G (R₂[k]'hk) Q :=
    fun k hk hkj hc => Nat.find_min hex hkj ⟨hk, hc⟩
  have hj0 : 0 < j := by
    by_contra hcon
    have hEq : R₂[j]'hj = R₂[0]'hlen2 := by congr 1; omega
    exact ha₂Q (h20 ▸ hEq ▸ hjQ)
  let P₁ : List V := (R₀.drop 0).take (iS - 0 + 1)
  let P₃ : List V := (R₂.drop 0).take (j - 0 + 1)
  have hP₁from : IsPathFrom G P₁ a₀ (R₀[iS]'hiS) := by
    have := isPathFrom_slice hR₀.isPathList hiS0 hiS; rwa [h00] at this
  have hP₃from : IsPathFrom G P₃ a₂ (R₂[j]'hj) := by
    have := isPathFrom_slice hR₂.isPathList hj0 hj; rwa [h20] at this
  have hu₁ : ∀ x ∈ P₁, VertexComplete G x Q ↔ x = R₀[iS]'hiS := by
    intro x hx
    obtain ⟨k, hk, -, hki, rfl⟩ := (mem_slice_iff R₀ (by omega) hiS).mp hx
    refine ⟨fun hc => (lt_or_eq_of_le hki).elim (fun h => absurd hc (hminS k hk h))
      (fun h => by congr 1), fun he => ?_⟩
    have : k = iS := by_contra fun hne => path_ne_of_ne_index hR₀.isPathList hk hiS hne he
    subst this; exact hsQ
  have hu₂ : ∀ x ∈ ([a₁] : List V), VertexComplete G x Q ↔ x = a₁ := fun x hx => by
    have : x = a₁ := by simpa using hx
    subst this; exact ⟨fun _ => rfl, fun _ => ha₁Q⟩
  have hu₃ : ∀ x ∈ P₃, VertexComplete G x Q ↔ x = R₂[j]'hj := by
    intro x hx
    obtain ⟨k, hk, -, hki, rfl⟩ := (mem_slice_iff R₂ (by omega) hj).mp hx
    refine ⟨fun hc => (lt_or_eq_of_le hki).elim (fun h => absurd hc (hjmin k hk h))
      (fun h => by congr 1), fun he => ?_⟩
    have : k = j := by_contra fun hne => path_ne_of_ne_index hR₂.isPathList hk hj hne he
    subst this; exact hjQ
  have hlink := setLinkedOntoTriangle_of_first_complete hR₀ hR₂ hc02 ha₁R₀ ha₁R₂ ha₁R₀mem ha₁R₂mem
    hdisj hiS hiS0 hiSlast hj hj0 hsQ ha₁Q hjQ
  have h28 := short_paths_of_set_linked_onto_triangle G hG Q hQanti a₀ a₁ a₂ (R₀[iS]'hiS) a₁
    (R₂[j]'hj) P₁ [a₁] P₃ hlink hP₁from ⟨isPathList_singleton G a₁, rfl, rfl⟩ hP₃from hu₁ hu₂ hu₃
  have hP₁length : pathLength P₁ = iS := by
    rw [pathLength.eq_1, length_slice R₀ (by omega) hiS]; omega
  have hP₃length : pathLength P₃ = j := by
    rw [pathLength.eq_1, length_slice R₂ (by omega) hj]; omega
  have hta₀ : ¬ G.Adj (R₀[iT]'hiT) a₀ := fun hadj => by
    have := (path_adj_iff hR₀.isPathList hiT hlen0).mp (h00.symm ▸ hadj); omega
  rcases h28 with (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h3⟩) |
      (⟨-, -, -, hall⟩ | ⟨-, -, -, hall⟩ | ⟨-, -, -, hall⟩)
  · rw [hP₁length] at h1; omega
  · rw [hP₁length] at h1; omega
  · rw [hP₃length] at h3; omega
  · exact (hall (R₀[iT]'hiT) htQ).elim hta₀ hta₁
  · exact (hall (R₀[iT]'hiT) htQ).elim hta₀ hta₂
  · exact (hall (R₀[iT]'hiT) htQ).elim hta₁ hta₂

end PaperLib.PerfectGraph
