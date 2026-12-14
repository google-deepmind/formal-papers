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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.PenultimateAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.NearestPathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.DoubleAttachmentReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MinimalCatch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Catching a triangle

In a graph of the class `F₇`, a set that catches a triangle contains a reflection of the triangle,
or has a vertex with at least two neighbours in it.

## Main results

* `reflection_or_two_neighbours_of_catches`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- In a minimal terminal catching set `Fm` with path `P` from `b₁` to `b₂` avoiding `b₃`, a
nearest attachment path `R` from `b₃` to `P` has its penultimate vertex adjacent to either a
single vertex or two consecutive vertices of `P`. -/
private theorem penultimate_cases_of_minimal_catch [Finite V]
    {G : SimpleGraph V} {Fm : Set V} {b₁ b₂ b₃ : V} {P : List V}
    (hFmConn : ConnectedSet G Fm)
    (hb₁F : b₁ ∈ Fm) (hb₂F : b₂ ∈ Fm) (hb₃F : b₃ ∈ Fm)
    (hterminal : ∀ S : Set V, S ⊆ Fm → ConnectedSet G S →
      b₁ ∈ S → b₂ ∈ S → b₃ ∈ S → S = Fm)
    (hP : IsPathFrom G P b₁ b₂) (hPF : ∀ p ∈ P, p ∈ Fm) (hb₃P : b₃ ∉ P) :
    ∃ (R : List V) (w : V) (s : ℕ) (hs : s < P.length),
      IsPathFrom G R b₃ w ∧ (∀ r ∈ R, r ∈ Fm) ∧ ∃ (_hRlen : 2 ≤ R.length),
      ({v : V | v ∈ R} ∩ {v : V | v ∈ P} = {w}) ∧
      (∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < P.length),
        ¬ G.Adj (R[t]'(by omega)) (P[d]'hd)) ∧
      ((∀ (d : ℕ) (hd : d < P.length),
          G.Adj (R[R.length - 2]'(by omega)) (P[d]'hd) ↔ d = s) ∨
        s + 1 < P.length ∧ ∀ (d : ℕ) (hd : d < P.length),
          G.Adj (R[R.length - 2]'(by omega)) (P[d]'hd) ↔ d = s ∨ d = s + 1) := by
  classical
  have hb₁P : b₁ ∈ P := mem_of_head?_eq_some hP.head?_eq
  have hb₂P : b₂ ∈ P := mem_of_getLast?_eq_some hP.getLast?_eq
  obtain ⟨R, w, hR, hRF, hwP, hRlen, hinter, hclean⟩ :=
    exists_nearest_path_attachment G Fm P b₃ hFmConn hP.isPathList hPF hb₃F hb₃P
  have hunionConn : ConnectedSet G ({x : V | x ∈ P} ∪ {x : V | x ∈ R}) :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hP.isPathList)
      (connectedSet_setOf_mem_of_isPathList hR.isPathList)
      (Or.inl ⟨w, hwP, mem_of_getLast?_eq_some hR.getLast?_eq⟩)
  have hunionSub : ({x : V | x ∈ P} ∪ {x : V | x ∈ R}) ⊆ Fm := fun x hx =>
    hx.elim (hPF x) (hRF x)
  have hcover : Fm = {x : V | x ∈ P} ∪ {x : V | x ∈ R} :=
    (hterminal _ hunionSub hunionConn (Or.inl hb₁P) (Or.inl hb₂P)
      (Or.inr (mem_of_head?_eq_some hR.head?_eq))).symm
  let v : Fin 3 → V := ![b₁, b₂, b₃]
  let N : Fin 3 → Set V := fun i => {v i}
  have hv : ∀ i : Fin 3, v i ∈ Fm ∧ v i ∈ N i := fun i => by
    fin_cases i <;> simp [v, N, hb₁F, hb₂F, hb₃F]
  have hlocalMin : ∀ S : Set V, S ⊆ Fm → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → Fm.ncard ≤ S.ncard := by
    intro S hSFm hSconn hmeet
    have hvS : ∀ i : Fin 3, v i ∈ S := fun i => by
      obtain ⟨x, hxS, hxN⟩ := hmeet i
      simpa [show x = v i from by simpa [N] using hxN] using hxS
    rw [hterminal S hSFm hSconn (by simpa [v] using hvS 0)
      (by simpa [v] using hvS 1) (by simpa [v] using hvS 2)]
  obtain ⟨s, hs, hcases⟩ :=
    penultimate_neighbours_on_path_of_minimal G Fm N v hv hlocalMin P R w
      (by simpa [v] using hP) (by simpa [v] using hR) hwP hRlen hinter hcover
  exact ⟨R, w, s, hs, hR, hRF, hRlen, hinter, hclean,
    hcases.imp (fun h => h.1) (fun h => h.1)⟩

/-- Let `G` be in `F₇`, let `A` be a triangle, and let `F` be a set that catches `A`.
Then `F` contains a reflection of `A`, or some vertex of `F` has at least two neighbours in `A`.
This is statement 17.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem reflection_or_two_neighbours_of_catches [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (A : Set V) (hA : IsTriangle G A)
    (F : Set V) (hcatch : Catches G F A) :
    (∃ a₁ a₂ a₃ b₁ b₂ b₃ : V, A = {a₁, a₂, a₃} ∧ ({b₁, b₂, b₃} : Set V) ⊆ F ∧
        IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) ∨
    (∃ f ∈ F, 2 ≤ (G.neighborSet f ∩ A).ncard) := by
  classical
  by_contra hconcl
  have hnoReflection : ¬ ∃ a₁ a₂ a₃ b₁ b₂ b₃ : V,
      A = {a₁, a₂, a₃} ∧ ({b₁, b₂, b₃} : Set V) ⊆ F ∧
        IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃ := fun href => hconcl (Or.inl href)
  have hnoTwo : ¬ ∃ f ∈ F, 2 ≤ (G.neighborSet f ∩ A).ncard := fun htwo => hconcl (Or.inr htwo)
  have hex : ∃ n : ℕ, ∃ S : Set V, S ⊆ F ∧ Catches G S A ∧ S.ncard = n :=
    ⟨F.ncard, F, Set.Subset.rfl, hcatch, rfl⟩
  obtain ⟨Fm, hFmF, hcatchm, hFmcard⟩ := Nat.find_spec hex
  have hcatchm' := hcatchm
  obtain ⟨_, hFmConn, hFmDisj, _⟩ := hcatchm'
  have hmin : ∀ S : Set V, S ⊆ Fm → Catches G S A → Fm.ncard ≤ S.ncard := fun S hSFm hcatchS => by
    rw [hFmcard]
    exact Nat.find_min' hex ⟨S, hSFm.trans hFmF, hcatchS, rfl⟩
  have hatMostOne : ∀ f ∈ Fm, ¬ 2 ≤ (G.neighborSet f ∩ A).ncard := fun f hf htwo =>
    hnoTwo ⟨f, hFmF hf, htwo⟩
  obtain ⟨a₁, a₂, a₃, ha₁₂, ha₁₃, ha₂₃, hAeq⟩ := Set.ncard_eq_three.mp hA.1
  obtain ⟨b₁, b₂, b₃, hb₁F, hb₂F, hb₃F,
      hb₁₂, hb₁₃, hb₂₃, hadj, _, hterminal, hnoThreePath⟩ :=
    exists_unique_neighbours_of_minimal_catch G hG A Fm a₁ a₂ a₃ hA hAeq
      ⟨ha₁₂, ha₁₃, ha₂₃⟩ hcatchm hatMostOne hmin
  obtain ⟨P, hP, hPF⟩ := exists_isPathFrom_of_connected hFmConn hb₁F hb₂F
  have hb₁P : b₁ ∈ P := mem_of_head?_eq_some hP.head?_eq
  have hb₂P : b₂ ∈ P := mem_of_getLast?_eq_some hP.getLast?_eq
  have hb₃P : b₃ ∉ P := fun hb₃P => hnoThreePath ⟨P, hP.isPathList, hPF, hb₁P, hb₂P, hb₃P⟩
  obtain ⟨R, w, s, hs, hR, hRF, hRlen, hinter, hclean, hcases⟩ :=
    penultimate_cases_of_minimal_catch hFmConn hb₁F hb₂F hb₃F hterminal hP hPF hb₃P
  rcases hcases with hsingle | ⟨hsucc, hdouble⟩
  · let y : V := P[s]'hs
    have hyP : y ∈ P := List.getElem_mem hs
    have hattach : ∀ p ∈ P, G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hp
      rw [hsingle d hd]
      exact ⟨fun hds => by subst d; rfl, fun heq => hP.nodup.getElem_inj_iff.mp heq⟩
    have htwo :=
      two_le_ncard_neighborSet_inter_triangle G hG.isBerge A Fm a₁ a₂ a₃ b₁ b₂ b₃ hA hAeq
        ⟨ha₁₂, ha₁₃, ha₂₃⟩ ⟨hb₁F, hb₂F, hb₃F⟩ hFmDisj hadj P R w y hP hPF hR hRF hb₃P hRlen
        hinter hclean hyP hattach
    exact hnoTwo ⟨y, hFmF (hPF y hyP), htwo⟩
  · let y : V := P[s]'hs
    let z : V := P[s + 1]'hsucc
    have hattach : ∀ p ∈ P, G.Adj (R[R.length - 2]'(by omega)) p ↔ p = y ∨ p = z := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hp
      rw [hdouble d hd]
      exact ⟨fun h => h.elim (fun hds => Or.inl (by subst d; rfl))
          (fun hds => Or.inr (by subst d; rfl)),
        fun h => h.elim (fun heq => Or.inl (hP.nodup.getElem_inj_iff.mp heq))
          (fun heq => Or.inr (hP.nodup.getElem_inj_iff.mp heq))⟩
    obtain ⟨hbSub, hreflection⟩ :=
      isReflectionOfTriangle_of_double_attachment G hG A Fm a₁ a₂ a₃ b₁ b₂ b₃ hA hAeq
        ⟨ha₁₂, ha₁₃, ha₂₃⟩ ⟨hb₁₂, hb₁₃, hb₂₃⟩ ⟨hb₁F, hb₂F, hb₃F⟩ hFmDisj hadj P R w hP hPF hR
        hRF hRlen hinter hclean s y z hsucc rfl rfl hattach
    exact hnoReflection ⟨a₁, a₂, a₃, b₁, b₂, b₃, hAeq, hbSub.trans hFmF, hreflection⟩

end PaperLib.PerfectGraph
