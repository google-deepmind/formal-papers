/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.PrismThroughBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungBoundary
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# Two matched prisms

When the replaced rung is the distinguished one, this file finds two prisms related by rung
replacement. They share two paths and differ only in the first rung and its top vertex.

## Main results

* `swap_prism_pair`: two prisms related by rung replacement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- **Neither end of one prism path lies on another prism path.**

If the only edges between `P` and `Rg` are `u₀v₀` and `u₁v₁`, and `Rg` is a path from `v₀` to
`v₁` with at least three vertices, then `v₀ ∉ P` and `v₁ ∉ P`: the vertex of `Rg` next to `v₀`
would give a second edge out of `v₀` into `Rg`. -/
private theorem ends_notMem_of_cross {G : SimpleGraph V} {P Rg : List V} {u₀ u₁ v₀ v₁ : V}
    (hRg : IsPathFrom G Rg v₀ v₁) (h3 : 3 ≤ Rg.length)
    (e : ∀ u ∈ P, ∀ v ∈ Rg, (G.Adj u v ↔ (u = u₀ ∧ v = v₀) ∨ (u = u₁ ∧ v = v₁)))
    (h00 : v₀ ≠ u₀) (h01 : v₀ ≠ u₁) (h10 : v₁ ≠ u₀) (h11 : v₁ ≠ u₁) :
    v₀ ∉ P ∧ v₁ ∉ P := by
  have hz : Rg[0]'(by omega) = v₀ :=
    getElem_zero_of_head? hRg.head?_eq (by omega)
  have hl : Rg[Rg.length - 1]'(by omega) = v₁ :=
    getElem_last_of_getLast? hRg.getLast?_eq (by omega)
  constructor
  · intro hmem
    have hadj : G.Adj (Rg[0]'(by omega)) (Rg[1]'(by omega)) :=
      path_adj_succ hRg.isPathList (by omega)
    rw [hz] at hadj
    rcases (e v₀ hmem (Rg[1]'(by omega)) (List.getElem_mem _)).mp hadj with ⟨h, -⟩ | ⟨h, -⟩
    · exact h00 h
    · exact h01 h
  · intro hmem
    have hadj : G.Adj (Rg[Rg.length - 2]'(by omega)) (Rg[Rg.length - 2 + 1]'(by omega)) :=
      path_adj_succ hRg.isPathList (by omega)
    have heq : Rg[Rg.length - 2 + 1]'(by omega) = Rg[Rg.length - 1]'(by omega) := by
      congr 1
      omega
    rw [heq, hl] at hadj
    rcases (e v₁ hmem (Rg[Rg.length - 2]'(by omega)) (List.getElem_mem _)).mp hadj.symm with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact h10 h
    · exact h11 h

/-- A path all of whose vertices stay out of `S` once its first vertex does and the property
propagates along the path. -/
private theorem path_avoid_of_head_avoid {P : List V}
    (S : Set V) (hhead : ∀ h : 0 < P.length, (P[0]'h) ∉ S)
    (hstep : ∀ (i : ℕ) (h : i + 1 < P.length),
      (P[i]'(Nat.lt_of_succ_lt h)) ∉ S → (P[i + 1]'h) ∉ S) :
    ∀ v ∈ P, v ∉ S := by
  have key : ∀ i, ∀ h : i < P.length, (P[i]'h) ∉ S := by
    intro i
    induction i with
    | zero => intro h; exact hhead h
    | succ n ih => intro h; exact hstep n h (ih (by omega))
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact key i hi

/-- Swapping the two arguments in a prism cross-adjacency equivalence. -/
private theorem swap_cross_adj {G : SimpleGraph V} {P Q : List V} {u₀ u₁ v₀ v₁ : V}
    (hE : ∀ u ∈ P, ∀ v ∈ Q, G.Adj u v ↔ (u = u₀ ∧ v = v₀) ∨ (u = u₁ ∧ v = v₁)) :
    ∀ u ∈ Q, ∀ v ∈ P, G.Adj u v ↔ (u = v₀ ∧ v = u₀) ∨ (u = v₁ ∧ v = u₁) := by
  intro u hu v hv
  rw [SimpleGraph.adj_comm, hE v hv u hu]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

/-- A side path `P` of the old prism avoids the rung of `B`, meets each end clique only at its
own endpoint, and therefore meets the replacement path `R'` only at the two matching end pairs. -/
private theorem side_path_replacement_cross_adj {W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
    {B : List W} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hBtwo : 2 ≤ B.length) {r₁ r₂ a β p₁ : V}
    (hfirst : firstRungVertex φ B hbranch.1 hBtwo = r₁)
    (hlast : lastRungVertex φ B hbranch.1 hBtwo = r₂)
    (hr₁N : r₁ ∈ vertexStar G H K φ c₁) (hr₂N : r₂ ∈ vertexStar G H K φ c₂)
    (ha : a ∈ vertexStar G H K φ c₁ \ {r₁}) (haQ : a ∉ trackRung φ B hbranch.1)
    (hβN : β ∈ vertexStar G H K φ c₂) (hβr₂ : β ≠ r₂)
    (har₁ : r₁ ≠ a) (hr₁β : r₁ ≠ β) (har₂ : r₂ ≠ a) (hr₁r₂ : r₁ ≠ r₂)
    {P Rg R' : List V} (hP : IsPathFrom G P a β) (hPK : ∀ v ∈ P, v ∈ K)
    (hRg : IsPathFrom G Rg r₁ r₂) (hRg3 : 3 ≤ Rg.length)
    (hE : ∀ u ∈ P, ∀ v ∈ Rg, G.Adj u v ↔ (u = a ∧ v = r₁) ∨ (u = β ∧ v = r₂))
    (hboundary : ∀ u ∈ R', ∀ y ∈ K, y ∉ trackRung φ B hbranch.1 →
      (G.Adj u y ↔ (u = p₁ ∧ y ∈ vertexStar G H K φ c₁ \ {r₁}) ∨
        (u = r₂ ∧ y ∈ vertexStar G H K φ c₂ \ {r₂}))) :
    ∀ u ∈ R', ∀ v ∈ P, G.Adj u v ↔ (u = p₁ ∧ v = a) ∨ (u = r₂ ∧ v = β) := by
  obtain ⟨hr₁P, hr₂P⟩ := ends_notMem_of_cross hRg hRg3 hE har₁ hr₁β har₂ hβr₂.symm
  have hPavoid : ∀ v ∈ P, v ∉ {w : V | w ∈ trackRung φ B hbranch.1} := by
    refine path_avoid_of_head_avoid _ (fun h => ?_) (fun i h hi hmem => ?_)
    · rw [getElem_zero_of_head? hP.head?_eq h]; exact haQ
    · have hadj : G.Adj (P[i]'(Nat.lt_of_succ_lt h)) (P[i + 1]'h) :=
        path_adj_succ hP.isPathList h
      have hb := rung_boundary φ hbranch hfrom hBtwo
        (x := P[i + 1]'h) (y := P[i]'(Nat.lt_of_succ_lt h)) hmem (hPK _ (List.getElem_mem _)) hi
      rw [hfirst, hlast] at hb
      rcases hb.mp hadj.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hr₁P (h1 ▸ List.getElem_mem _)
      · exact hr₂P (h1 ▸ List.getElem_mem _)
  have hr₁Rg : r₁ ∈ Rg := (isPathFrom_ends_mem hRg).1
  have hr₂Rg : r₂ ∈ Rg := (isPathFrom_ends_mem hRg).2
  have hPN₁ : ∀ v ∈ P, v ∈ vertexStar G H K φ c₁ \ {r₁} ↔ v = a := by
    intro v hv
    refine ⟨fun ⟨hvN, hvr⟩ => ?_, fun h => h ▸ ha⟩
    have hadj : G.Adj v r₁ := nset_clique G H K φ c₁ v hvN r₁ hr₁N hvr
    rcases (hE v hv r₁ hr₁Rg).mp hadj with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · exact absurd h2 hr₁r₂
  have hPN₂ : ∀ v ∈ P, v ∈ vertexStar G H K φ c₂ \ {r₂} ↔ v = β := by
    intro v hv
    refine ⟨fun ⟨hvN, hvr⟩ => ?_, fun h => h ▸ ⟨hβN, hβr₂⟩⟩
    have hadj : G.Adj v r₂ := nset_clique G H K φ c₂ v hvN r₂ hr₂N hvr
    rcases (hE v hv r₂ hr₂Rg).mp hadj with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact absurd h1.symm hr₁r₂
    · exact h2
  intro u hu v hv
  rw [hboundary u hu v (hPK v hv) (hPavoid v hv)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, (hPN₁ v hv).mp h2⟩
    · exact Or.inr ⟨h1, (hPN₂ v hv).mp h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, (hPN₁ v hv).mpr h2⟩
    · exact Or.inr ⟨h1, (hPN₂ v hv).mpr h2⟩

/-- For distinct `x, z` in the end clique at `c₁` other than `r₁`, there are paths `P₁, P₂` and a
triangle at the other end such that `P₁, P₂` together with the old rung form a prism with top `{r₁,
x, z}`, and together with the new path form a prism with top `{p₁, x, z}`. -/
theorem swap_prism_pair {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (r₁ r₂ p₁ : V)
    (hr₁ : vertexStar G H K φ c₁ ∩ {x : V | x ∈ trackRung φ B hbranch.1} = {r₁})
    (hr₂ : vertexStar G H K φ c₂ ∩ {x : V | x ∈ trackRung φ B hbranch.1} = {r₂})
    (hp₁K : p₁ ∉ K)
    (R' : List V) (hR' : IsPathFrom G R' p₁ r₂)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ trackRung φ B hbranch.1 →
      (G.Adj x y ↔ (x = p₁ ∧ y ∈ vertexStar G H K φ c₁ \ {r₁}) ∨
        (x = r₂ ∧ y ∈ vertexStar G H K φ c₂ \ {r₂})))
    (x z : V) (hx : x ∈ vertexStar G H K φ c₁ \ {r₁}) (hz : z ∈ vertexStar G H K φ c₁ \ {r₁})
    (hxz : x ≠ z) :
    ∃ (bb : Fin 3 → V) (Rg P₁ P₂ : List V),
      bb 0 = r₂ ∧ bb 1 ∈ vertexStar G H K φ c₂ ∧ bb 2 ∈ vertexStar G H K φ c₂ ∧
      bb 0 ≠ bb 1 ∧ bb 0 ≠ bb 2 ∧ bb 1 ≠ bb 2 ∧
      FormPrism G ![r₁, x, z] bb Rg P₁ P₂ ∧
      Even (pathLength Rg) ∧ Even (pathLength P₁) ∧ Even (pathLength P₂) ∧
      2 ≤ pathLength Rg ∧ 2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧
      IsPathFrom G Rg r₁ r₂ ∧
      FormPrism G ![p₁, x, z] bb R' P₁ P₂ := by
  classical
  have hBtwo : 2 ≤ B.length := by simp only [trackLength] at hlen; omega
  have hfirst : firstRungVertex φ B hbranch.1 hBtwo = r₁ := by
    have hmem : firstRungVertex φ B hbranch.1 hBtwo ∈
        vertexStar G H K φ c₁ ∩ {v : V | v ∈ trackRung φ B hbranch.1} :=
      ⟨⟨firstTrackEdge B hBtwo, firstTrackEdge_mem hbranch.1 hBtwo,
          ⟨firstTrackEdge_mem hbranch.1 hBtwo, firstTrackEdge_contains hfrom hBtwo⟩, rfl⟩,
        firstRungVertex_mem φ hbranch.1 hBtwo⟩
    rw [hr₁] at hmem; exact hmem
  have hlast : lastRungVertex φ B hbranch.1 hBtwo = r₂ := by
    have hmem : lastRungVertex φ B hbranch.1 hBtwo ∈
        vertexStar G H K φ c₂ ∩ {v : V | v ∈ trackRung φ B hbranch.1} :=
      ⟨⟨lastTrackEdge B hBtwo, lastTrackEdge_mem hbranch.1 hBtwo,
          ⟨lastTrackEdge_mem hbranch.1 hBtwo, lastTrackEdge_contains hfrom hBtwo⟩, rfl⟩,
        lastRungVertex_mem φ hbranch.1 hBtwo⟩
    rw [hr₂] at hmem; exact hmem
  have hoffQ : ∀ v : V, v ∈ vertexStar G H K φ c₁ → v ≠ r₁ → v ∉ trackRung φ B hbranch.1 := by
    intro v hv hvr hvQ
    have hm : v ∈ vertexStar G H K φ c₁ ∩ {w : V | w ∈ trackRung φ B hbranch.1} := ⟨hv, hvQ⟩
    rw [hr₁] at hm; exact hvr hm
  have hxQ : x ∉ trackRung φ B hbranch.1 := hoffQ x hx.1 hx.2
  have hzQ : z ∉ trackRung φ B hbranch.1 := hoffQ z hz.1 hz.2
  have hr₁N : r₁ ∈ vertexStar G H K φ c₁ := by
    have hm : r₁ ∈ vertexStar G H K φ c₁ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := by rw [hr₁]; rfl
    exact hm.1
  have hr₂N : r₂ ∈ vertexStar G H K φ c₂ := by
    have hm : r₂ ∈ vertexStar G H K φ c₂ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := by rw [hr₂]; rfl
    exact hm.1
  obtain ⟨ρ₁, ρ₂, hρ₁N, hρ₂N, hρ₁Q, hρ₂Q, hmain⟩ :=
    exists_prism_through_branch G J hJ H K φ happ B c₁ c₂ hbranch hfrom hodd hlen
  have hρ₁ : ρ₁ = r₁ := by
    have hm : ρ₁ ∈ vertexStar G H K φ c₁ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := ⟨hρ₁N, hρ₁Q⟩
    rw [hr₁] at hm; exact hm
  have hρ₂ : ρ₂ = r₂ := by
    have hm : ρ₂ ∈ vertexStar G H K φ c₂ ∩ {v : V | v ∈ trackRung φ B hbranch.1} := ⟨hρ₂N, hρ₂Q⟩
    rw [hr₂] at hm; exact hm
  rw [hρ₁, hρ₂] at hmain
  obtain ⟨β₁, β₂, P₁, P₂, Rg, hβ₁N, hβ₂N, hprism, hev1, hev2, hev3, hl1, hl2, hl3,
    hK1, hK2, -⟩ := hmain x z hx.1 hz.1 hx.2 hz.2 hxz
  obtain ⟨hA, hBt, hAB, hq1, hq2, hq3, e12, e13, e23⟩ := hprism
  have axz : G.Adj x z := by simpa using hA 0 1 (by decide)
  have axr : G.Adj x r₁ := by simpa using hA 0 2 (by decide)
  have azr : G.Adj z r₁ := by simpa using hA 1 2 (by decide)
  have bβ : G.Adj β₁ β₂ := by simpa using hBt 0 1 (by decide)
  have bβ₁r : G.Adj β₁ r₂ := by simpa using hBt 0 2 (by decide)
  have bβ₂r : G.Adj β₂ r₂ := by simpa using hBt 1 2 (by decide)
  have nxβ₁ : x ≠ β₁ := by simpa using hAB 0 0
  have nxβ₂ : x ≠ β₂ := by simpa using hAB 0 1
  have nxr₂ : x ≠ r₂ := by simpa using hAB 0 2
  have nzβ₁ : z ≠ β₁ := by simpa using hAB 1 0
  have nzβ₂ : z ≠ β₂ := by simpa using hAB 1 1
  have nzr₂ : z ≠ r₂ := by simpa using hAB 1 2
  have nr₁β₁ : r₁ ≠ β₁ := by simpa using hAB 2 0
  have nr₁β₂ : r₁ ≠ β₂ := by simpa using hAB 2 1
  have nr₁r₂ : r₁ ≠ r₂ := by simpa using hAB 2 2
  have hp1 : IsPathFrom G P₁ x β₁ := by simpa using hq1
  have hp2 : IsPathFrom G P₂ z β₂ := by simpa using hq2
  have hp3 : IsPathFrom G Rg r₁ r₂ := by simpa using hq3
  have E12 : ∀ u ∈ P₁, ∀ v ∈ P₂, (G.Adj u v ↔ (u = x ∧ v = z) ∨ (u = β₁ ∧ v = β₂)) := by
    simpa using e12
  have E13 : ∀ u ∈ P₁, ∀ v ∈ Rg, (G.Adj u v ↔ (u = x ∧ v = r₁) ∨ (u = β₁ ∧ v = r₂)) := by
    simpa using e13
  have E23 : ∀ u ∈ P₂, ∀ v ∈ Rg, (G.Adj u v ↔ (u = z ∧ v = r₁) ∨ (u = β₂ ∧ v = r₂)) := by
    simpa using e23
  have hRg3 : 3 ≤ Rg.length := by have h := hl3; simp only [pathLength] at h; omega
  have hp₁R' : p₁ ∈ R' := (isPathFrom_ends_mem hR').1
  have hp₁x : G.Adj p₁ x :=
    (hboundary p₁ hp₁R' x (nset_subset_K G H K φ c₁ hx.1) hxQ).mpr (Or.inl ⟨rfl, hx⟩)
  have hp₁z : G.Adj p₁ z :=
    (hboundary p₁ hp₁R' z (nset_subset_K G H K φ c₁ hz.1) hzQ).mpr (Or.inl ⟨rfl, hz⟩)
  have hp₁ne : ∀ w : V, w ∈ K → p₁ ≠ w := fun w hw h => hp₁K (h ▸ hw)
  refine ⟨![r₂, β₁, β₂], Rg, P₁, P₂, rfl, hβ₁N, hβ₂N, by simpa using bβ₁r.symm.ne,
    by simpa using bβ₂r.symm.ne, by simpa using bβ.ne,
    formPrism_of_data axr.symm azr.symm axz bβ₁r.symm bβ₂r.symm bβ
      nr₁r₂ nr₁β₁ nr₁β₂ nxr₂ nxβ₁ nxβ₂ nzr₂ nzβ₁ nzβ₂ hp3 hp1 hp2
      (swap_cross_adj E13) (swap_cross_adj E23) E12,
    hev3, hev1, hev2, hl3, hl1, hl2, hp3,
    formPrism_of_data hp₁x hp₁z axz bβ₁r.symm bβ₂r.symm bβ
      (hp₁ne r₂ (nset_subset_K G H K φ c₂ hr₂N))
      (hp₁ne β₁ (nset_subset_K G H K φ c₂ hβ₁N))
      (hp₁ne β₂ (nset_subset_K G H K φ c₂ hβ₂N))
      nxr₂ nxβ₁ nxβ₂ nzr₂ nzβ₁ nzβ₂ hR' hp1 hp2
      (side_path_replacement_cross_adj hbranch hfrom hBtwo hfirst hlast hr₁N hr₂N hx hxQ hβ₁N
        bβ₁r.ne axr.ne' nr₁β₁ nxr₂.symm nr₁r₂ hp1 hK1 hp3 hRg3 E13 hboundary)
      (side_path_replacement_cross_adj hbranch hfrom hBtwo hfirst hlast hr₁N hr₂N hz hzQ hβ₂N
        bβ₂r.ne azr.ne' nr₁β₂ nzr₂.symm nr₁r₂ hp2 hK2 hp3 hRg3 E23 hboundary)
      E12⟩

end PaperLib.PerfectGraph
