/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# A long prism at the end

The paths `p₁-x₁`, `x₂-z` and `p₂-⋯-p_d-y` form a long prism, which a graph in `F₅` cannot contain.

## Main results

* `false_of_long_prism_paths`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The third rung `R = (P.drop 1).take d ++ [y]` is an induced path from `p₂` to `y`, and each of
`p₁, x₁, x₂, z` has a unique neighbour on `R`. -/
private theorem long_prism_third_rung {G : SimpleGraph V} {P : List V} {p₁ pₙ x₁ x₂ y z : V}
    (hP : IsPathFrom G P p₁ pₙ) (h1 : 1 < P.length) (hyP : y ∉ P)
    (hx₂y : ¬ G.Adj x₂ y) (hx₁y : G.Adj x₁ y) (hzy : G.Adj z y)
    (hx₁only : ∀ v ∈ P, G.Adj x₁ v ↔ v = p₁)
    (hx₂only : ∀ v ∈ P, G.Adj x₂ v ↔ v = p₁ ∨ v = P[1]'h1)
    (hzanti : VertexAnticomplete G z {v | v ∈ P})
    {d : ℕ} (hd : d < P.length) (hd2 : 2 ≤ d) (hdy : G.Adj y (P[d]'hd))
    (hybefore : ∀ i (hi : i < P.length), i < d → ¬ G.Adj y (P[i]'hi)) :
    let p₂ := P[1]'h1
    let R := (P.drop 1).take (d - 1 + 1) ++ [y]
    IsPathFrom G R p₂ y ∧
      (∀ v ∈ R, G.Adj p₁ v ↔ v = p₂) ∧
      (∀ v ∈ R, G.Adj x₁ v ↔ v = y) ∧
      (∀ v ∈ R, G.Adj x₂ v ↔ v = p₂) ∧
      (∀ v ∈ R, G.Adj z v ↔ v = y) := by
  intro p₂ R
  let T := (P.drop 1).take (d - 1 + 1)
  have hp₂P : p₂ ∈ P := List.getElem_mem h1
  have hp0 := getElem_zero_of_head? hP.head?_eq (by omega)
  have hp₁p₂ : G.Adj p₁ p₂ := by
    simpa only [hp0] using path_adj_succ hP.isPathList (i := 0) h1
  have ht := isPathFrom_slice hP.isPathList (by omega : 1 < d) hd
  have hTsub : ∀ v ∈ T, v ∈ P := fun v hv => List.drop_subset _ _ (List.take_subset _ _ hv)
  have hp₁notT : p₁ ∉ T := fun hm => by
    obtain ⟨i, hi, h1i, -, he⟩ := (mem_slice_iff P (by omega) hd).mp hm
    have := hP.nodup.getElem_inj_iff.mp (he.trans hp0.symm); omega
  have hR : IsPathFrom G R p₂ y := by
    apply isPathFrom_concat ht hdy (fun hy => hyP (hTsub y hy))
    intro v hv hne ha
    obtain ⟨i, hi, -, hid, rfl⟩ := (mem_slice_iff P (by omega) hd).mp hv
    have hine : i ≠ d := fun he => hne (by subst i; rfl)
    exact hybefore i hi (by omega) ha
  have p₂ney : p₂ ≠ y := fun he => hyP (he ▸ hp₂P)
  have hy₁ : ¬ G.Adj p₁ y := fun ha =>
    hybefore 0 (by omega) (by omega) (by simpa only [hp0] using ha.symm)
  refine ⟨hR, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨i, hi, -, -, rfl⟩ := (mem_slice_iff P (by omega) hd).mp hv
      refine ⟨fun ha => ?_, fun he => he ▸ hp₁p₂⟩
      rw [← hp0] at ha
      have hh := (hP.isPathList.adj_iff (by omega) hi).mp ha
      have hi1 : i = 1 := by omega
      subst i; rfl
    · have he : v = y := List.mem_singleton.mp hv
      subst v; exact iff_of_false hy₁ p₂ney.symm
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact iff_of_false (fun ha => hp₁notT ((hx₁only v (hTsub v hv)).mp ha ▸ hv))
        (fun he => hyP (he ▸ hTsub v hv))
    · have he : v = y := List.mem_singleton.mp hv
      subst v; exact iff_of_true hx₁y rfl
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rw [hx₂only v (hTsub v hv)]
      exact or_iff_right (fun he => hp₁notT (he ▸ hv))
    · have he : v = y := List.mem_singleton.mp hv
      subst v; exact iff_of_false hx₂y p₂ney.symm
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact iff_of_false (hzanti v (hTsub v hv)) (fun he => hyP (he ▸ hTsub v hv))
    · have he : v = y := List.mem_singleton.mp hv
      subst v; exact iff_of_true hzy rfl

/-- Let `G` be in `F₅`, let `P` be a path from `p₁` to `pₙ`, and let `x₁, x₂, y, z` be distinct
vertices with the given adjacencies, where `x₁`, `y` and `z` are off `P`. Suppose `x₁` sees only
`p₁` on `P`, `x₂` sees only `p₁` and `p₂`, `z` has no neighbour on `P`, and `p_d` with `d ≥ 2` is
the first neighbour of `y` on `P`.
Then the three paths form a long prism, which gives a contradiction. -/
theorem false_of_long_prism_paths (G : SimpleGraph V) (hG : InF5 G)
    (P : List V) (p₁ pₙ x₁ x₂ y z : V) (hP : IsPathFrom G P p₁ pₙ)
    (h1 : 1 < P.length) (hx₁P : x₁ ∉ P)
    (hyP : y ∉ P) (hzP : z ∉ P)
    (hnodup : [x₁, x₂, y, z].Nodup)
    (hx₁x₂ : ¬ G.Adj x₁ x₂) (hx₂y : ¬ G.Adj x₂ y)
    (hx₁y : G.Adj x₁ y) (hzx₁ : G.Adj z x₁)
    (hzx₂ : G.Adj z x₂) (hzy : G.Adj z y)
    (hx₁only : ∀ v ∈ P, G.Adj x₁ v ↔ v = p₁)
    (hx₂only : ∀ v ∈ P, G.Adj x₂ v ↔ v = p₁ ∨ v = P[1]'h1)
    (hzanti : VertexAnticomplete G z {v | v ∈ P})
    (d : ℕ) (hd : d < P.length) (hd2 : 2 ≤ d) (hdy : G.Adj y (P[d]'hd))
    (hybefore : ∀ i (hi : i < P.length), i < d → ¬ G.Adj y (P[i]'hi)) : False := by
  let p₂ := P[1]'h1
  let R := (P.drop 1).take (d - 1 + 1) ++ [y]
  have hp₁P := List.mem_of_mem_head? hP.head?_eq
  have hp₂P : p₂ ∈ P := List.getElem_mem h1
  have hp0 := getElem_zero_of_head? hP.head?_eq (by omega)
  have hp₁p₂ : G.Adj p₁ p₂ := by simpa only [hp0] using path_adj_succ hP.isPathList (i := 0) h1
  obtain ⟨hR, hp₁R, hx₁R, hx₂R, hzR⟩ :=
    long_prism_third_rung hP h1 hyP hx₂y hx₁y hzy hx₁only hx₂only hzanti hd hd2 hdy hybefore
  have p₁ne (v : V) (hv : v ∉ P) : p₁ ≠ v := fun he => hv (he ▸ hp₁P)
  have p₂ne (v : V) (hv : v ∉ P) : p₂ ≠ v := fun he => hv (he ▸ hp₂P)
  have hx₂x₁ : x₂ ≠ x₁ := fun he => (List.nodup_cons.mp hnodup).1 (by simp [he])
  have hx₂yNe : x₂ ≠ y := fun he =>
    (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [he])
  have hz₂ : x₂ ≠ z := hzx₂.ne.symm
  have hp₁x₁ : G.Adj p₁ x₁ := ((hx₁only p₁ hp₁P).mpr rfl).symm
  have hp₁x₂ : G.Adj p₁ x₂ := ((hx₂only p₁ hp₁P).mpr (Or.inl rfl)).symm
  have hp₂x₂ : G.Adj p₂ x₂ := ((hx₂only p₂ hp₂P).mpr (Or.inr rfl)).symm
  have hp₁z : ¬ G.Adj p₁ z := fun ha => hzanti p₁ hp₁P ha.symm
  have he12 : ∀ u ∈ [p₁, x₁], ∀ v ∈ [x₂, z],
      G.Adj u v ↔ (u = p₁ ∧ v = x₂) ∨ (u = x₁ ∧ v = z) := by
    intro u hu v hv
    have hu' : u = p₁ ∨ u = x₁ := by simpa using hu
    have hv' : v = x₂ ∨ v = z := by simpa using hv
    rcases hu' with hu' | hu' <;> subst u <;> rcases hv' with hv' | hv' <;> subst v <;>
      simp [hp₁x₂, hp₁z, hx₁x₂, hzx₁.symm, p₁ne x₁ hx₁P, (p₁ne x₁ hx₁P).symm, hz₂, hz₂.symm]
  have he13 : ∀ u ∈ [p₁, x₁], ∀ v ∈ R,
      G.Adj u v ↔ (u = p₁ ∧ v = p₂) ∨ (u = x₁ ∧ v = y) := by
    intro u hu v hv
    have hu' : u = p₁ ∨ u = x₁ := by simpa using hu
    rcases hu' with hu' | hu' <;> subst u
    · simpa [p₁ne x₁ hx₁P] using hp₁R v hv
    · simpa [(p₁ne x₁ hx₁P).symm] using hx₁R v hv
  have he23 : ∀ u ∈ [x₂, z], ∀ v ∈ R,
      G.Adj u v ↔ (u = x₂ ∧ v = p₂) ∨ (u = z ∧ v = y) := by
    intro u hu v hv
    have hu' : u = x₂ ∨ u = z := by simpa using hu
    rcases hu' with hu' | hu' <;> subst u
    · simpa [hz₂] using hx₂R v hv
    · simpa [hz₂.symm] using hzR v hv
  have hp : FormPrism G ![p₁, x₂, p₂] ![x₁, z, y] [p₁, x₁] [x₂, z] R :=
    formPrism_of_data hp₁x₂ hp₁p₂ hp₂x₂.symm
      hzx₁.symm hx₁y hzy (p₁ne x₁ hx₁P) (p₁ne z hzP) (p₁ne y hyP)
      hx₂x₁ hz₂ hx₂yNe (p₂ne x₁ hx₁P) (p₂ne z hzP) (p₂ne y hyP)
      ⟨isPathList_pair hp₁x₁, rfl, rfl⟩
      ⟨isPathList_pair hzx₂.symm, rfl, rfl⟩ hR he12 he13 he23
  apply hG.2.1
  refine ⟨_, _, _, _, R, hp, Or.inr (Or.inr ?_)⟩
  have hTlen := length_slice P (by omega : 1 ≤ d) hd
  simp only [pathLength, R, List.length_append, List.length_singleton, hTlen]
  omega

end PaperLib.PerfectGraph
