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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Trichotomy
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CatchPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Catching a triangle

In a graph of the class `F₇`, a set that catches a triangle contains a reflection of the triangle,
or has a vertex with at least two neighbours in it. If one or two vertices of the triangle have only
one neighbour in the set, then fewer outcomes are left. The other results list them.

The proof takes a smallest connected subset that still has a neighbour of each triangle vertex. By
the result on minimal connectors it is a spider, a triangle with legs, or a path. The centre of a
spider has two neighbours in the triangle, a triangle with legs gives a reflection, and a path
cannot occur.

## Main results

* `reflection_or_two_neighbours_of_catches`: the two outcomes
* `cases_of_catches_of_unique_neighbour`: one vertex with a unique neighbour
* `cases_of_catches_of_two_unique_neighbours`: two vertices with unique neighbours
* `cases_of_attached_neighbour`: the catching set is `A` and one neighbour of a vertex that has no
  neighbour in `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, and let `F` be a spider for the sets of neighbours of three pairwise adjacent
vertices `a i` outside `F`. Then its centre `u` can be linked onto the triangle of the `a i`, so two
of them are adjacent to `u`. -/
private theorem exists_adj_adj_of_isSpider {G : SimpleGraph V} (hG : IsBerge G) {a : Fin 3 → V}
    {F : Set V} (ha : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j)) (haF : ∀ i : Fin 3, a i ∉ F)
    {v : Fin 3 → V} {u : V} {P : Fin 3 → List V}
    (h : IsSpider G F (fun i => {w | G.Adj (a i) w}) v u P) :
    ∃ i j : Fin 3, i ≠ j ∧ G.Adj (a i) u ∧ G.Adj (a j) u := by
  obtain ⟨hv, huniq, huv, hP, hPF, hPP⟩ := h
  have hends i := (hP i).ends_mem
  have h2 i : 2 ≤ (P i).length := (hP i).two_le_length_of_ends_ne (huv i).symm
  have hmem i : ∀ w ∈ (P i).dropLast, w ∈ P i ∧ w ≠ u := fun _ =>
    (hP i).mem_dropLast_iff.mp
  -- `a i` followed by `P i` without the centre is a path
  have hpath i : IsPathList G (a i :: (P i).dropLast) :=
    (((hP i).dropLast (h2 i)).cons_of_seesOnly
      ⟨fun h => haF i (hPF i _ (hmem i _ h).1), fun w hw =>
        ⟨huniq i w (hPF i w (hmem i w hw).1), fun h => h ▸ hv i⟩⟩).isPathList
  have hdisj i j (hij : i ≠ j) : ∀ x ∈ a i :: (P i).dropLast, x ∉ a j :: (P j).dropLast := by
    intro x hx hx'
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hx' with h | hx'
    · exact (ha i j hij).ne h
    · exact haF i (hPF j _ (hmem j _ hx').1)
    · exact haF j (h ▸ hPF i _ (hmem i _ hx).1)
    · exact (hPP i j hij x (hmem i x hx).1 x (hmem j x hx').1 (hmem i x hx).2
        (hmem j x hx').2).1 rfl
  -- the only neighbour of `a i` in `F` is `v i`, which is not on the other paths
  have hsep i j (hij : i ≠ j) : ∀ w ∈ (P j).dropLast, ¬ G.Adj (a i) w := fun w hw h =>
    (hPP i j hij _ (hends i).1 w (hmem j w hw).1 (huv i).symm (hmem j w hw).2).1
      (huniq i w (hPF j w (hmem j w hw).1) h).symm
  have hcross i j (hij : i ≠ j) : ∀ x ∈ a i :: (P i).dropLast, ∀ y ∈ a j :: (P j).dropLast,
      G.Adj x y → x = a i ∧ y = a j := by
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨rfl, rfl⟩
    · exact absurd hxy (hsep i j hij y hy)
    · exact absurd hxy.symm (hsep j i hij.symm x hx)
    · exact absurd hxy
        (hPP i j hij x (hmem i x hx).1 y (hmem j y hy).1 (hmem i x hx).2 (hmem j y hy).2).2
  have hnbr i : ∃ x ∈ a i :: (P i).dropLast, G.Adj u x := by
    obtain ⟨x, hx, hux⟩ := (hP i).isPathList.exists_adj_mem (h2 i) (hends i).2
    exact ⟨x, List.mem_cons_of_mem _ ((hP i).mem_dropLast_iff.mpr ⟨hx, hux.ne'⟩), hux⟩
  obtain ⟨i, hi, j, hj, hij⟩ := adj_two_of_linked_onto_triangle hG (v := u) (a := a)
    ⟨fun i => a i :: (P i).dropLast, hpath, fun hij _ => hdisj _ _ hij _, fun _ => Or.inl rfl,
      fun {i j} hij {x y} hx hy => ⟨hcross i j hij x hx y hy, fun h => h.1 ▸ h.2 ▸ ha i j hij⟩,
      hnbr⟩
  exact ⟨i, j, hij, hi.symm, hj.symm⟩

/-- Let `G` be in `F₇`, and let `F` be a triangle with legs for the sets of neighbours of three
pairwise adjacent vertices `a i` outside `F`. The legs and the `a i` form a prism. This prism is not
long, so every leg is a single vertex, and these vertices form a reflection of the triangle. -/
private theorem isReflectionOfTriangle_of_isTriangleLegs {G : SimpleGraph V} (hG : InF7 G)
    {a : Fin 3 → V} {F : Set V} (ha : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j))
    (haF : ∀ i : Fin 3, a i ∉ F) {v u : Fin 3 → V} {P : Fin 3 → List V}
    (h : IsTriangleLegs G F (fun i => {w | G.Adj (a i) w}) v u P) :
    IsReflectionOfTriangle G (a 0) (a 1) (a 2) (v 0) (v 1) (v 2) := by
  obtain ⟨hv, huniq, hP, hPF, hPP, hPadj⟩ := h
  have hends i := (hP i).ends_mem
  have hvF i := hPF i _ (hends i).1
  have hau i j : a i ≠ u j := fun h => haF i (h ▸ hPF j _ (hends j).2)
  have hpath i : IsPathFrom G (a i :: P i) (a i) (u i) :=
    (hP i).cons_of_seesOnly ⟨fun h => haF i (hPF i _ h), fun w hw =>
      ⟨huniq i w (hPF i w hw), fun h => h ▸ hv i⟩⟩
  -- the only neighbour of `a i` in `F` is `v i`, which is not on the other legs
  have hsep i j (hij : i ≠ j) : ∀ w ∈ P j, ¬ G.Adj (a i) w := fun w hw h =>
    hPP i j hij _ (hends i).1 w hw (huniq i w (hPF j w hw) h).symm
  have hcross i j (hij : i ≠ j) :
      JoinedAtEnds G (a i :: P i) (a i) (u i) (a j :: P j) (a j) (u j) := by
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact iff_of_true (ha i j hij) (Or.inl ⟨rfl, rfl⟩)
    · refine iff_of_false (hsep i j hij y hy) ?_
      rintro (⟨-, rfl⟩ | ⟨h, -⟩)
      exacts [haF j (hPF j _ hy), hau i i h]
    · refine iff_of_false (fun h => hsep j i hij.symm x hx h.symm) ?_
      rintro (⟨rfl, -⟩ | ⟨-, h⟩)
      exacts [haF i (hPF i _ hx), hau j j h]
    · rw [hPadj i j hij x hx y hy]
      exact ⟨Or.inr, fun h => h.resolve_left fun h => haF i (h.1 ▸ hPF i x hx)⟩
  have hprism : IsPrism G a u fun i => a i :: P i :=
    ⟨hpath, fun i => hau i i, fun hij _ _ hx hy => hcross _ _ hij _ hx _ hy⟩
  have hvu i : v i = u i := by
    by_contra hne
    have h2 := (hP i).two_le_length_of_ends_ne hne
    exact hG.not_isLongPrism ⟨_, _, _, hprism, i, by rwa [pathLength_cons]⟩
  have hvv i j (hij : i ≠ j) : G.Adj (v i) (v j) := by
    rw [hvu, hvu]
    exact hprism.adj_b hij
  have hainj : Function.Injective a := fun i j h => by_contra fun hij => (ha i j hij).ne h
  have hvinj : Function.Injective v := fun i j h => by_contra fun hij => (hvv i j hij).ne h
  have hadj i j : G.Adj (a i) (v j) ↔ i = j :=
    ⟨fun h => hvinj (huniq i _ (hvF j) h).symm, fun h => h ▸ hv i⟩
  refine ⟨isTriangle_of_adj (ha 0 1 (by decide)) (ha 0 2 (by decide)) (ha 1 2 (by decide)),
    isTriangle_of_adj (hvv 0 1 (by decide)) (hvv 0 2 (by decide)) (hvv 1 2 (by decide)),
    Set.disjoint_left.mpr ?_, fun x hx y hy => ?_⟩
  · rintro x (rfl | rfl | rfl) (h | h | h) <;> exact haF _ (h ▸ hvF _)
  · have hmem : ∀ c : Fin 3 → V, ∀ x ∈ ({c 0, c 1, c 2} : Set V), ∃ i, c i = x := by
      rintro c _ (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨i, rfl⟩ := hmem a x hx
    obtain ⟨j, rfl⟩ := hmem v y hy
    simp only [hadj, hainj.eq_iff, hvinj.eq_iff]
    exact (by decide : ∀ i j : Fin 3, i = j ↔ i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 1 ∨ i = 2 ∧ j = 2) i j

/-- Let `G` be in `F₇`, and let `F` be a set that catches the triangle `{a₁, a₂, a₃}`. Then `F`
contains a reflection `{b₁, b₂, b₃}` of the triangle, or some vertex of `F` is adjacent to two of
`a₁, a₂, a₃`. This is statement 17.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem reflection_or_two_neighbours_of_catches [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {a₁ a₂ a₃ : V} {F : Set V} (hcatch : Catches G F {a₁, a₂, a₃}) :
    (∃ b₁ ∈ F, ∃ b₂ ∈ F, ∃ b₃ ∈ F, IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) ∨
      ∃ f ∈ F, (G.Adj a₁ f ∧ G.Adj a₂ f) ∨ (G.Adj a₁ f ∧ G.Adj a₃ f) ∨
        (G.Adj a₂ f ∧ G.Adj a₃ f) := by
  obtain ⟨hT, hFconn, hFdisj, hFsees⟩ := hcatch
  obtain ⟨h12, h13, h23⟩ := hT.adj
  let a : Fin 3 → V := ![a₁, a₂, a₃]
  have ha : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j) := fin3_pairs (fun _ _ h => h.symm) h12 h13 h23
  have haA : ∀ i : Fin 3, a i ∈ ({a₁, a₂, a₃} : Set V) := fun i => by fin_cases i <;> simp [a]
  refine or_iff_not_imp_right.mpr fun hnoTwo => ?_
  have hsep : ∀ f ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (a i) f ∧ G.Adj (a j) f) := fun f hf =>
    fin3_pairs (fun _ _ h h' => h h'.symm) (fun h => hnoTwo ⟨f, hf, Or.inl h⟩)
      (fun h => hnoTwo ⟨f, hf, Or.inr (Or.inl h)⟩) fun h => hnoTwo ⟨f, hf, Or.inr (Or.inr h)⟩
  -- take a smallest connected subset `S` of `F` that has a neighbour of each `a i`
  obtain ⟨S, ⟨hSF, hSconn, hSmeet⟩, hmin⟩ := exists_min_nat
    (fun S : Set V => S ⊆ F ∧ ConnectedSet G S ∧ ∀ i : Fin 3, ∃ f ∈ S, G.Adj (a i) f) Set.ncard
    ⟨F, Set.Subset.rfl, hFconn, fun i => hFsees _ (haA i)⟩
  have haS : ∀ i : Fin 3, a i ∉ S := fun i h => Set.disjoint_left.mp hFdisj (hSF h) (haA i)
  rcases spider_or_triangleLegs_or_throughPath (N := fun i => {w | G.Adj (a i) w}) hSconn hSmeet
    (fun f hf => hsep f (hSF hf)) (fun T hTS hT hTa => hmin T ⟨hTS.trans hSF, hT, hTa⟩) with
    ⟨v, u, P, h⟩ | ⟨v, u, P, h⟩ | ⟨i, j, k, P, x, y, hij, hik, hjk, hP, hPS, hx, hy, -, -, hz⟩
  · obtain ⟨i, j, hij, hu⟩ := exists_adj_adj_of_isSpider hG.isBerge ha haS h
    exact (hsep u (hSF (h.subset 0 u (h.isPathFrom 0).ends_mem.2)) i j hij hu).elim
  · have hvF i : v i ∈ F := hSF (h.subset i _ (h.isPathFrom i).ends_mem.1)
    exact ⟨v 0, hvF 0, v 1, hvF 1, v 2, hvF 2,
      isReflectionOfTriangle_of_isTriangleLegs hG ha haS h⟩
  · refine (not_exists_path_through_catch_neighbours hG ha hP.isPathList
      (fun p hp => hsep p (hSF (hPS p hp))) fun l => ?_).elim
    rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
    exacts [⟨x, hP.ends_mem.1, hx⟩, ⟨y, hP.ends_mem.2, hy⟩, hz]

/-- Let `G` be in `F₇`, let `F` catch the triangle `{a, b, c}`, and let `u` be the only neighbour of
`a` in `F`. Then `b` or `c` is adjacent to `u`, or `b` and `c` have a common neighbour in `F`, or
`F` contains a reflection of the triangle in which `u` is matched with `a`. -/
theorem cases_of_catches_of_unique_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {a b c u : V} {F : Set V} (hcatch : Catches G F {a, b, c})
    (hu : ∀ f ∈ F, G.Adj a f → f = u) :
    G.Adj b u ∨ G.Adj c u ∨ (∃ f ∈ F, G.Adj b f ∧ G.Adj c f) ∨
      ∃ v ∈ F, ∃ w ∈ F, IsReflectionOfTriangle G a b c u v w := by
  rcases reflection_or_two_neighbours_of_catches hG hcatch with
    ⟨u', hu', v, hv, w, hw, h⟩ | ⟨f, hf, ⟨haf, hbf⟩ | ⟨haf, hcf⟩ | hbc⟩
  · obtain rfl := hu u' hu' h.adj₁
    exact Or.inr (Or.inr (Or.inr ⟨v, hv, w, hw, h⟩))
  · exact Or.inl (hu f hf haf ▸ hbf)
  · exact Or.inr (Or.inl (hu f hf haf ▸ hcf))
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, hbc⟩))

/-- Let `G` be in `F₇`, let `F` catch the triangle `{a, b, c}`, and let `u ≠ v` be the only
neighbours in `F` of `a` and of `b`. Then `c` is adjacent to `u` or to `v`, or `F` contains a
reflection of the triangle in which `u` and `v` are matched with `a` and `b`. -/
theorem cases_of_catches_of_two_unique_neighbours [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {a b c u v : V} {F : Set V} (hcatch : Catches G F {a, b, c})
    (hu : ∀ f ∈ F, G.Adj a f → f = u) (hv : ∀ f ∈ F, G.Adj b f → f = v) (huv : u ≠ v) :
    G.Adj c u ∨ G.Adj c v ∨ ∃ w ∈ F, IsReflectionOfTriangle G a b c u v w := by
  have huF : u ∈ F := by
    obtain ⟨f, hf, haf⟩ := hcatch.exists_adj a (by simp)
    exact hu f hf haf ▸ hf
  rcases cases_of_catches_of_unique_neighbour hG hcatch hu with
    hbu | hcu | ⟨f, hf, hbf, hcf⟩ | ⟨v', hv', w, hw, h⟩
  · exact absurd (hv u huF hbu) huv
  · exact Or.inl hcu
  · exact Or.inr (Or.inl (hv f hf hbf ▸ hcf))
  · obtain rfl := hv v' hv' h.adj₂
    exact Or.inr (Or.inr ⟨w, hw, h⟩)

/-- Let `G` be in `F₇`, let `{z, p, q}` be a triangle, and let `A` be a connected set without `z`
and without neighbours of `z`. Let `s` be a neighbour of `z`, and suppose `s`, `p` and `q` all have
neighbours in `A`. Then `p` or `q` is adjacent to `s`, or `p` and `q` have a common neighbour in
`A`, or some `v, w ∈ A` form with `s` a reflection of the triangle in which `s` is matched with `z`.
The reason is that `A ∪ {s}` catches the triangle, and `s` is the only neighbour of `z` in it. -/
theorem cases_of_attached_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z p q s : V} {A : Set V} (hzp : G.Adj z p) (hzq : G.Adj z q) (hpq : G.Adj p q)
    (hzs : G.Adj z s) (hA : ConnectedSet G A) (hzA : z ∉ A) (hznA : ∀ g ∈ A, ¬ G.Adj z g)
    (hs : ∃ g ∈ A, G.Adj s g) (hp : ∃ g ∈ A, G.Adj p g) (hq : ∃ g ∈ A, G.Adj q g) :
    G.Adj p s ∨ G.Adj q s ∨ (∃ f ∈ A, G.Adj p f ∧ G.Adj q f) ∨
      ∃ v ∈ A, ∃ w ∈ A, IsReflectionOfTriangle G z p q s v w := by
  by_cases hsp : s = p
  · exact Or.inr (Or.inl (hsp ▸ hpq.symm))
  by_cases hsq : s = q
  · exact Or.inl (hsq ▸ hpq)
  have hout : ∀ {x}, G.Adj z x → s ≠ x → x ∉ A ∪ {s} := fun hzx hsx h =>
    h.elim (fun h => hznA _ h hzx) fun h => hsx (Set.mem_singleton_iff.mp h).symm
  have hcatch : Catches G (A ∪ {s}) {z, p, q} :=
    catches_of_adj hzp hzq hpq (hA.union_singleton hs)
      (fun h => h.elim hzA fun h => hzs.ne (Set.mem_singleton_iff.mp h)) (hout hzp hsp)
      (hout hzq hsq) ⟨s, Or.inr rfl, hzs⟩ (hp.imp fun _ => And.imp_left Or.inl)
      (hq.imp fun _ => And.imp_left Or.inl)
  have hu : ∀ f ∈ A ∪ {s}, G.Adj z f → f = s := by
    rintro f (hf | hf) hzf
    · exact (hznA f hf hzf).elim
    · exact Set.mem_singleton_iff.mp hf
  rcases cases_of_catches_of_unique_neighbour hG hcatch hu with
    h | h | ⟨f, hf | hf, hpf, hqf⟩ | ⟨v, hv | hv, w, hw | hw, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, hpf, hqf⟩))
  · exact Or.inl (Set.mem_singleton_iff.mp hf ▸ hpf)
  · exact Or.inr (Or.inr (Or.inr ⟨v, hv, w, hw, h⟩))
  · exact absurd (Set.mem_singleton_iff.mp hw).symm h.reflection_adj₁₃.ne
  · exact absurd (Set.mem_singleton_iff.mp hv).symm h.reflection_adj₁₂.ne
  · exact absurd (Set.mem_singleton_iff.mp hv).symm h.reflection_adj₁₂.ne

end PaperLib.PerfectGraph
