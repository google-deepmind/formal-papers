/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbourData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.CommonNeighbourPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.HoleCompletion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two holes from a path to the rung

Let `T` be a path from a vertex `a₃` in the clique at `w` to the rung end `r₁`. It closes into a
hole through the rung and `a₂`, and into a hole through `P` and `a₂`. These have `|T| + |R|` and
`|T| + |P| + 1` vertices. Since `|R|` and `|P|` are both even, the two holes have different parity.

## Main results

* `CommonNeighbourCase.holes_of_adj_rung_end`: two holes of different parity when `p₁` sees `r₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ w : Fin n}
  {q : List (Fin n)} {R : List V} {r₁ r₂ : V}

variable (hc : CommonNeighbourCase G m J n H K φ N F P p₁ p₂ c₁ c₂ w q R r₁ r₂)

include hc

/-- A vertex lies on the rung `R` exactly when it is the image of an edge of the branch `q`. -/
theorem CommonNeighbourCase.mem_rung_iff (y : V) : y ∈ R ↔ y ∈ edgeImage φ (trackEdges q) := by
  constructor
  · intro hy
    have h : y ∈ {x : V | x ∈ R} := hy
    rw [hc.rungSet] at h
    exact h
  · intro hy
    have h : y ∈ {x : V | x ∈ R} := by rw [hc.rungSet]; exact hy
    exact h

private theorem a₂_adj_rung [Finite V] {y : V} (hy : y ∈ R) (hne : y ≠ r₂) : ¬ G.Adj hc.a₂ y := by
  intro hadj
  have hxR : hc.a₂ ∉ edgeImage φ (trackEdges q) := fun hcon =>
    CommonNeighbourCase.a₂_not_mem_rung hc ((CommonNeighbourCase.mem_rung_iff hc _).mpr hcon)
  rcases mem_end_star_of_adj_rung (StarStarContext.star_eq hc.ctx) hc.branch hc.from'
      (CommonNeighbourCase.a₂_mem_K hc) hxR
      ((CommonNeighbourCase.mem_rung_iff hc y).mp hy) hadj with ⟨hx, -⟩ | ⟨-, hy'⟩
  · exact CommonNeighbourCase.a₂_not_mem_star₁ hc hx
  · have : y ∈ N c₂ ∩ {x : V | x ∈ R} := ⟨hy', hy⟩
    rw [hc.int₂] at this
    exact hne this

private theorem a₂_adj_path [Finite V] {y : V} (hy : y ∈ P) (hne : y ≠ p₂) : ¬ G.Adj hc.a₂ y := by
  intro hadj
  by_cases hy₁ : y = p₁
  · subst hy₁
    exact CommonNeighbourCase.a₂_not_mem_star₁ hc (StarStarContext.first_adj_mem hc.ctx
        (CommonNeighbourCase.a₂_mem_K hc) hadj.symm)
  · exact CommonNeighbourCase.a₂_not_mem_star₁ hc
      (StarStarContext.mid_adj_mem hc.ctx hy hy₁ hne (CommonNeighbourCase.a₂_mem_K hc) hadj.symm).1

/-- `a₂` lies off `T` and is adjacent on `T` precisely to `a₃`. -/
private theorem a₂_adj_T_facts [Finite V] {T : List V} {a₃ : V}
    (hT : IsPathFrom G T a₃ r₁) (hTK : ∀ x ∈ T, x ∈ K)
    (ha₃w : a₃ ∈ N w) (hTN₂ : ∀ x ∈ T, x ∉ N c₂)
    (hTw : ∀ x ∈ T, x ∈ N w → x = a₃) :
    hc.a₂ ∉ T ∧ G.Adj hc.a₂ a₃ ∧ ∀ x ∈ T, G.Adj hc.a₂ x → x = a₃ := by
  have ha₃T : a₃ ∈ T := (isPathFrom_ends_mem hT).1
  refine ⟨fun hmem => hTN₂ _ hmem (CommonNeighbourCase.a₂_mem_star₂ hc), ?_, ?_⟩
  · refine star_adj (StarStarContext.star_eq hc.ctx) w
      (CommonNeighbourCase.a₂_mem_star_w hc) ha₃w ?_
    intro hcon
    exact hTN₂ _ ha₃T (hcon ▸ CommonNeighbourCase.a₂_mem_star₂ hc)
  · intro x hx hadj
    obtain ⟨e, he, rfl⟩ := exists_edge (φ := φ) (hTK x hx)
    have hL : H.lineGraph.Adj ⟨s(c₂, w), hc.adjw₂⟩ ⟨e, he⟩ := φ.map_rel_iff.mp hadj
    obtain ⟨-, v, hv1, hv2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hL
    have hvw : v = w := by
      rcases Sym2.mem_iff.mp hv1 with h | h
      · exact absurd ((mem_star_iff (StarStarContext.star_eq hc.ctx) he).mpr (h ▸ hv2)) (hTN₂ _ hx)
      · exact h
    exact hTw _ hx ((mem_star_iff (StarStarContext.star_eq hc.ctx) he).mpr (hvw ▸ hv2))

/-- Gluing `T` with the tail of the rung and `a₂` yields a hole of length `T.length + R.length`. -/
private theorem hole_through_rung [Finite V] {T : List V} {a₃ : V}
    (hT : IsPathFrom G T a₃ r₁) (hT2 : 2 ≤ T.length) (hTK : ∀ x ∈ T, x ∈ K)
    (hTN₂ : ∀ x ∈ T, x ∉ N c₂) (hTR : ∀ x ∈ T, x ∈ R → x = r₁)
    (ha₂T : hc.a₂ ∉ T) (ha₂a₃ : G.Adj hc.a₂ a₃) (ha₂T' : ∀ x ∈ T, G.Adj hc.a₂ x → x = a₃) :
    ∃ C : List V, IsHoleList G C ∧ C.length = T.length + R.length := by
  classical
  have ha₃r₁ : a₃ ≠ r₁ := isPathFrom_ends_ne hT (by simp only [pathLength]; omega)
  have hr₂T : r₂ ∉ T := fun hmem =>
    (CommonNeighbourCase.rung_ends_ne hc) (hTR _ hmem (CommonNeighbourCase.r₂_mem_rung hc)).symm
  have ha₃R : a₃ ∉ R := fun hmem => ha₃r₁ (hTR _ (isPathFrom_ends_mem hT).1 hmem)
  have hRlen : 2 ≤ R.length := CommonNeighbourCase.two_le_rung_length hc
  obtain ⟨x0, t0, h0⟩ := List.exists_cons_of_ne_nil hc.rung.ne_nil
  have hx0 : x0 = r₁ := by have h := hc.rung.head?_eq; rw [h0] at h; simpa using h
  rw [hx0] at h0
  have ht0 : t0 ≠ [] := by intro hcon; rw [h0, hcon] at hRlen; simp at hRlen
  obtain ⟨x1, t1, h1⟩ := List.exists_cons_of_ne_nil ht0
  rw [h1] at h0
  subst h0
  have hr₁tail : r₁ ∉ (x1 :: t1) := (List.nodup_cons.mp hc.rung.nodup).1
  have hRt : IsPathFrom G (x1 :: t1) x1 r₂ :=
    ⟨by simpa using isPathList_drop hc.rung.isPathList (k := 1) (by simp), rfl,
      by have := hc.rung.getLast?_eq; rwa [List.getLast?_cons_cons] at this⟩
  have hadjx1 : G.Adj r₁ x1 := by simpa using path_adj_succ hc.rung.isPathList (i := 0) (by simp)
  have hkey : ∀ y ∈ (x1 :: t1), G.Adj r₁ y → y = x1 := by
    intro y hy hadj
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp (List.mem_cons_of_mem r₁ hy)
    have hadj' : G.Adj ((r₁ :: x1 :: t1)[0]'(by simp)) ((r₁ :: x1 :: t1)[j]'hj) := by
      simpa [hjy] using hadj
    have := (path_adj_iff hc.rung.isPathList (by simp) hj).mp hadj'
    have hj1 : j = 1 := by omega
    subst hj1
    exact hjy.symm
  have hdisjTR : ∀ x ∈ T, x ∉ (x1 :: t1) := fun x hx hmem =>
    hr₁tail (hTR x hx (List.mem_cons_of_mem _ hmem) ▸ hmem)
  have hcrossTR : ∀ x ∈ T, ∀ y ∈ (x1 :: t1), (G.Adj x y ↔ (x = r₁ ∧ y = x1)) := by
    intro x hx y hy
    constructor
    · intro hadj
      have hyR : y ∈ (r₁ :: x1 :: t1) := List.mem_cons_of_mem _ hy
      by_cases hxr : x = r₁
      · subst hxr; exact ⟨rfl, hkey y hy hadj⟩
      · exfalso
        have hxR : x ∉ edgeImage φ (trackEdges q) := fun hcon =>
          hxr (hTR x hx ((CommonNeighbourCase.mem_rung_iff hc _).mpr hcon))
        rcases mem_end_star_of_adj_rung (StarStarContext.star_eq hc.ctx) hc.branch hc.from'
            (hTK x hx) hxR ((CommonNeighbourCase.mem_rung_iff hc y).mp hyR) hadj with
          ⟨-, hy'⟩ | ⟨hx', -⟩
        · have : y ∈ N c₁ ∩ {z : V | z ∈ (r₁ :: x1 :: t1)} := ⟨hy', hyR⟩
          rw [hc.int₁] at this
          exact hr₁tail (Set.mem_singleton_iff.mp this ▸ hy)
        · exact hTN₂ x hx hx'
    · rintro ⟨rfl, rfl⟩; exact hadjx1
  have hTRpath : IsPathFrom G (T ++ (x1 :: t1)) a₃ r₂ := glue_path hT hRt hdisjTR hcrossTR
  have hsingle : IsPathFrom G [hc.a₂] hc.a₂ hc.a₂ := ⟨isPathList_singleton G hc.a₂, rfl, rfl⟩
  refine ⟨(T ++ (x1 :: t1)) ++ [hc.a₂],
    glue_hole hTRpath hsingle ?_ ?_
      (by simp only [List.length_append, List.length_cons]; omega), ?_⟩
  · intro x hx
    rw [List.mem_singleton]
    rintro rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact ha₂T hx
    · exact CommonNeighbourCase.a₂_not_mem_rung hc (List.mem_cons_of_mem _ hx)
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rcases List.mem_append.mp hx with hx | hx
    · constructor
      · intro hadj; exact Or.inr ⟨ha₂T' x hx hadj.symm, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact absurd hx hr₂T
        · exact ha₂a₃.symm
    · have hyR : x ∈ (r₁ :: x1 :: t1) := List.mem_cons_of_mem _ hx
      constructor
      · intro hadj
        refine Or.inl ⟨?_, rfl⟩
        by_contra hne
        exact a₂_adj_rung hc hyR hne hadj.symm
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · refine star_adj (StarStarContext.star_eq hc.ctx) c₂
            (CommonNeighbourCase.r₂_mem_star₂ hc) (CommonNeighbourCase.a₂_mem_star₂ hc) ?_
          intro hcon
          exact CommonNeighbourCase.a₂_not_mem_rung hc (hcon ▸ CommonNeighbourCase.r₂_mem_rung hc)
        · exact absurd hyR ha₃R
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Gluing `T` with `P` and `a₂` yields a hole when `p₁` is adjacent to `r₁`. -/
private theorem hole_through_path [Finite V] {T : List V} {a₃ : V}
    (hp₁r₁ : G.Adj p₁ r₁) (hT : IsPathFrom G T a₃ r₁) (hT2 : 2 ≤ T.length)
    (hTK : ∀ x ∈ T, x ∈ K) (hTN₂ : ∀ x ∈ T, x ∉ N c₂) (ha₁T : hc.a₁ ∉ T)
    (ha₂T : hc.a₂ ∉ T) (ha₂a₃ : G.Adj hc.a₂ a₃) (ha₂T' : ∀ x ∈ T, G.Adj hc.a₂ x → x = a₃) :
    IsHoleList G ((T ++ P) ++ [hc.a₂]) := by
  classical
  obtain ⟨-, -, -, -, hFK, -⟩ := hc.ctx.ready
  have hdisjTP : ∀ x ∈ T, x ∉ P := fun x hx hmem =>
    hFK (by rw [← StarStarContext.vertexSet_eq hc.ctx]; exact hmem) (hTK x hx)
  have hcrossTP : ∀ x ∈ T, ∀ y ∈ P, (G.Adj x y ↔ (x = r₁ ∧ y = p₁)) := by
    intro x hx y hy
    constructor
    · intro hadj
      by_cases hy₂ : y = p₂
      · exact absurd (StarStarContext.last_adj_mem hc.ctx (hTK x hx) (hy₂ ▸ hadj.symm)) (hTN₂ x hx)
      by_cases hy₁ : y = p₁
      · refine ⟨?_, hy₁⟩
        subst hy₁
        by_contra hxr
        have hx₁ : x ∈ N c₁ \ {r₁} :=
          ⟨StarStarContext.first_adj_mem hc.ctx (hTK x hx) hadj.symm, by simpa using hxr⟩
        have hxa₁ : x = hc.a₁ := hc.sing₁ x hx₁ hadj.symm
        exact ha₁T (hxa₁ ▸ hx)
      · exact absurd (StarStarContext.mid_adj_mem hc.ctx hy hy₁ hy₂ (hTK x hx) hadj.symm).2
          (hTN₂ x hx)
    · rintro ⟨rfl, rfl⟩; exact hp₁r₁.symm
  have hTPpath : IsPathFrom G (T ++ P) a₃ p₂ :=
    glue_path hT (StarStarContext.isPathFrom_ends hc.ctx) hdisjTP hcrossTP
  have hsingle : IsPathFrom G [hc.a₂] hc.a₂ hc.a₂ := ⟨isPathList_singleton G hc.a₂, rfl, rfl⟩
  have hlenP : 2 ≤ P.length := StarStarContext.two_le_length hc.ctx
  refine glue_hole hTPpath hsingle ?_ ?_
    (by simp only [List.length_append, List.length_singleton]; omega)
  · intro x hx
    rw [List.mem_singleton]
    rintro rfl
    rcases List.mem_append.mp hx with hx | hx
    · exact ha₂T hx
    · have hxF : hc.a₂ ∈ F := (Set.ext_iff.mp (StarStarContext.vertexSet_eq hc.ctx) hc.a₂).mp hx
      exact hFK hxF (CommonNeighbourCase.a₂_mem_K hc)
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rcases List.mem_append.mp hx with hx | hx
    · constructor
      · intro hadj; exact Or.inr ⟨ha₂T' x hx hadj.symm, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact absurd (hdisjTP _ hx) (by
            simpa using mem_of_getLast?_eq_some
              (StarStarContext.isPathFrom_ends hc.ctx).getLast?_eq)
        · exact ha₂a₃.symm
    · constructor
      · intro hadj
        refine Or.inl ⟨?_, rfl⟩
        by_contra hne
        exact a₂_adj_path hc hx hne hadj.symm
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact CommonNeighbourCase.adj_p₂_a₂ hc
        · exact absurd hx (hdisjTP _ (isPathFrom_ends_mem hT).1)

/-- If `p₁` is adjacent to `r₁`, then `G` has two holes of different parity. -/
theorem CommonNeighbourCase.holes_of_adj_rung_end [Finite V] (hp₁r₁ : G.Adj p₁ r₁) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  classical
  obtain ⟨T, a₃, hT, hT2, hTK, ha₃w, hTN₂, ha₁T, hTR, hTw⟩ :=
    CommonNeighbourCase.exists_path_from_star_w hc
  obtain ⟨ha₂T, ha₂a₃, ha₂T'⟩ := a₂_adj_T_facts hc hT hTK ha₃w hTN₂ hTw
  obtain ⟨C, hhole₁, hClen⟩ := hole_through_rung hc hT hT2 hTK hTN₂ hTR ha₂T ha₂a₃ ha₂T'
  have hhole₂ := hole_through_path hc hp₁r₁ hT hT2 hTK hTN₂ ha₁T ha₂T ha₂a₃ ha₂T'
  refine ⟨C, (T ++ P) ++ [hc.a₂], hhole₁, hhole₂, ?_⟩
  rcases CommonNeighbourCase.even_rung_length hc with ⟨k, hk⟩
  rcases CommonNeighbourCase.even_path_length hc with ⟨l, hl⟩
  simp only [hClen, List.length_append, List.length_cons, List.length_nil]
  omega

end PaperLib.PerfectGraph
