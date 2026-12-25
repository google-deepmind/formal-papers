/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar

/-!
# Double split graphs are perfect

This file shows that every finite double split graph is perfect. Label the vertices `c j` and `d j`
by `j`, and leave the vertices `a i` and `b i` without a label. Let `X` be a set of vertices, and
let `r > 0` be the number of labels in `X`. One vertex of each label gives a clique with `r`
vertices.

* Suppose some vertex of `X` without a label has a neighbour of each label in `X`. Then there is a
  clique with `r + 1` vertices. The labels and one more colour are enough to colour `X`.
* Otherwise colour each vertex of `X` without a label by a label of which it has no neighbour in
  `X`, and every other vertex by its label. This is a colouring with `r` colours.

If `X` has no labels, then `X` has a colouring with two colours, and bipartite graphs are perfect.
Double split graphs are one of the basic classes of the decomposition theorem.

## Main results

* `IsDoubleSplitGraph.isPerfect`: double split graphs are perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W ι : Type*} {K : SimpleGraph W} {g : W → Option ι}

/-- The map `g` gives some vertices of `K` a label. Vertices with labels are adjacent exactly when
their labels differ. A vertex without a label is adjacent to at most one vertex of each label. If
two vertices without labels are adjacent, then each vertex with a label is adjacent to exactly one
of them. -/
private structure IsLabelling (K : SimpleGraph W) (g : W → Option ι) : Prop where
  adj_iff {x y : W} {i j : ι} : g x = some i → g y = some j → (K.Adj x y ↔ i ≠ j)
  eq_of_adj {x y z : W} {j : ι} :
    g x = none → g y = some j → g z = some j → K.Adj x y → K.Adj x z → y = z
  adj_iff_not {x y z : W} {j : ι} :
    g x = none → g y = none → K.Adj x y → g z = some j → (K.Adj x z ↔ ¬ K.Adj y z)

/-- Let `y` have the label `j`. Then `K` has a colouring in which every vertex gets its label, the
label `j`, or no label as its colour: `y` gets no label, other vertices with a label keep it, and
the vertices without labels get `j` if they are adjacent to `y` and no label otherwise. -/
private theorem IsLabelling.exists_coloring (h : IsLabelling K g) {y : W} {j : ι}
    (hy : g y = some j) :
    ∃ f : K.Coloring (Option ι), ∀ x, f x = none ∨ f x = some j ∨ f x = g x := by
  classical
  let f : W → Option ι := fun x =>
    if g x = none then if K.Adj x y then some j else none else if x = y then none else g x
  have hf : ∀ x, g x = none → f x = if K.Adj x y then some j else none := fun x hx =>
    ite_eq_left hx
  have hf' : ∀ x i, g x = some i → f x = if x = y then none else some i := fun x i hx => by
    simp [f, hx]
  -- an edge from a vertex without a label to a vertex with a label
  have hcross : ∀ u v i, g u = none → g v = some i → K.Adj u v → f u ≠ f v := by
    intro u v i hu hv huv
    rw [hf u hu, hf' v i hv]
    by_cases hvy : v = y
    · subst hvy
      simp [huv]
    · split_ifs with huy
      · intro he
        obtain rfl := Option.some.inj he
        exact hvy (h.eq_of_adj hu hv hy huv huy)
      · simp
  refine ⟨SimpleGraph.Coloring.mk f fun {u v} huv => ?_, fun x => ?_⟩
  · rcases hu : g u with _ | i <;> rcases hv : g v with _ | i'
    · rw [hf u hu, hf v hv]
      have hiff := h.adj_iff_not hu hv huv hy
      split_ifs <;> simp_all
    · exact hcross u v i' hu hv huv
    · exact (hcross v u i hv hu huv.symm).symm
    · have hne := (h.adj_iff hu hv).mp huv
      rw [hf' u i hu, hf' v i' hv]
      split_ifs with h1 h2
      · exact (huv.ne (h1.trans h2.symm)).elim
      · simp
      · simp
      · simpa using hne
  · -- the colouring built from `f` has the value `f x` at `x`
    change f x = none ∨ f x = some j ∨ f x = g x
    dsimp only [f]
    split_ifs <;> simp

/-- Let every label in `J` be the label of a vertex in `X` with the property `P`. One such vertex
for each label in `J` gives a clique with `|J|` vertices. -/
private theorem IsLabelling.exists_isClique [Nonempty W] [Finite ι] (h : IsLabelling K g)
    {X : Set W} {J : Set ι} {P : W → Prop} (hP : ∀ j ∈ J, ∃ y ∈ X, g y = some j ∧ P y) :
    ∃ Q : Finset W, (↑Q : Set W) ⊆ X ∧ K.IsClique (↑Q : Set W) ∧ Q.card = J.ncard ∧
      ∀ q ∈ Q, P q := by
  classical
  choose! t htX htg htP using hP
  have hinj : Set.InjOn t J := fun i hi j hj he =>
    Option.some.inj ((htg i hi).symm.trans ((congrArg g he).trans (htg j hj)))
  refine ⟨J.toFinite.toFinset.image t, ?_, ?_, ?_, ?_⟩
  · simpa [Set.subset_def] using htX
  · simp only [Finset.coe_image, Set.Finite.coe_toFinset]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    exact (h.adj_iff (htg i hi) (htg j hj)).mpr fun he => hne (congrArg t he)
  · rw [Finset.card_image_of_injOn (by simpa using hinj), Set.ncard_eq_toFinset_card J]
  · simpa using htP

/-- A finite graph with a labelling as in `IsLabelling`, in which some vertex has a label, is
perfect. -/
private theorem IsLabelling.isPerfect [Finite W] [Finite ι] (h : IsLabelling K g)
    (hex : ∃ y j, g y = some j) : K.IsPerfect := by
  classical
  obtain ⟨y₀, j₀, hy₀⟩ := hex
  have : Nonempty W := ⟨y₀⟩
  have : Nonempty ι := ⟨j₀⟩
  intro X _
  -- the labels in `X`
  let J : Set ι := {j | ∃ y ∈ X, g y = some j}
  rcases J.eq_empty_or_nonempty with hJ | ⟨j, y, hyX, hy⟩
  · obtain ⟨f, hf⟩ := h.exists_coloring hy₀
    have hcol := colorable_ncard_of_mem (f.comp (SimpleGraph.Embedding.induce X).toHom)
      (S := {none, some j₀}) (Set.toFinite _) fun v => by
        rcases hv : g v with _ | i
        · rcases hf v with hv' | hv' | hv'
          exacts [Or.inl hv', Or.inr hv', Or.inl (hv'.trans hv)]
        · exact (Set.eq_empty_iff_forall_notMem.mp hJ i ⟨v, v.property, hv⟩).elim
    rw [Set.ncard_pair (by simp)] at hcol
    exact chromaticNumber_eq_cliqueNum_of_isPerfect _
      (PaperLib.SimpleGraph.Colorable.isPerfect_of_two hcol)
  · by_cases hu : ∃ z ∈ X, g z = none ∧ ∀ j ∈ J, ∃ y ∈ X, g y = some j ∧ K.Adj z y
    · obtain ⟨z, hzX, -, hzJ⟩ := hu
      obtain ⟨Q, hQX, hQ, hcard, hzQ⟩ := h.exists_isClique hzJ
      obtain ⟨f, hf⟩ := h.exists_coloring hy
      have hcol := colorable_ncard_of_mem (f.comp (SimpleGraph.Embedding.induce X).toHom)
        (S := insert none (some '' J)) (Set.toFinite _) fun v => by
          rcases hf v with hv | hv | hv
          · exact Or.inl hv
          · exact Or.inr ⟨j, ⟨y, hyX, hy⟩, hv.symm⟩
          · rcases hg : g v with _ | i
            · exact Or.inl (hv.trans hg)
            · exact Or.inr ⟨i, ⟨v, v.property, hg⟩, (hv.trans hg).symm⟩
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
        (Option.some_injective _)] at hcol
      have hle := card_le_cliqueNum_induce K (X := X) (K := insert z Q)
        (by simpa [Set.insert_subset_iff] using ⟨hzX, hQX⟩)
        (by rw [Finset.coe_insert]; exact hQ.insert fun q hq _ => hzQ q hq)
      rw [Finset.card_insert_of_notMem fun hz => K.irrefl (hzQ z hz), hcard] at hle
      exact chromaticNumber_eq_cliqueNum_of_colorable (hcol.mono hle)
    · push Not at hu
      choose! s hsJ hs using hu
      -- an unlabelled vertex `u` cannot share its colour with a neighbour of that label
      have hcross : ∀ u ∈ X, ∀ v ∈ X, ∀ i, g u = none → g v = some i → K.Adj u v → s u ≠ i :=
        fun u hu v hv i hgu hgv huv he => hs u hu hgu v hv (he ▸ hgv) huv
      have hcol := colorable_ncard_of_mem (G := K.induce X) (S := J)
        (SimpleGraph.Coloring.mk (fun x => (g x).getD (s x)) fun {u v} huv => by
          have huv' : K.Adj u v := huv
          rcases hgu : g u with _ | i <;> rcases hgv : g v with _ | i'
          · intro he
            simp only [Option.getD_none] at he
            obtain ⟨y', hy'X, hy'⟩ := hsJ u u.property hgu
            refine hs u u.property hgu y' hy'X hy' ((h.adj_iff_not hgu hgv huv' hy').mpr ?_)
            exact hs v v.property hgv y' hy'X (he ▸ hy')
          · simpa [hgu, hgv] using hcross u u.property v v.property i' hgu hgv huv'
          · simpa [hgu, hgv] using (hcross v v.property u u.property i hgv hgu huv'.symm).symm
          · simpa [hgu, hgv] using (h.adj_iff hgu hgv).mp huv') (Set.toFinite _) fun v => by
        -- the value of the colouring at `v`
        change (g v).getD (s v) ∈ J
        rcases hgv : g v with _ | i
        · exact hsJ v v.property hgv
        · exact ⟨v, v.property, hgv⟩
      obtain ⟨Q, hQX, hQ, hcard, -⟩ := h.exists_isClique (J := J) (P := fun _ => True)
        fun _ ⟨y, hyX, hy⟩ => ⟨y, hyX, hy, trivial⟩
      exact chromaticNumber_eq_cliqueNum_of_colorable
        (hcol.mono (hcard ▸ card_le_cliqueNum_induce K hQX hQ))

/-- Every finite double split graph is perfect. -/
theorem IsDoubleSplitGraph.isPerfect {W : Type*} [Finite W] {K : SimpleGraph W}
    (hK : IsDoubleSplitGraph K) :
    K.IsPerfect := by
  obtain ⟨m, n, a, b, c, d, -, hn, hbij, -, hcd, hleft, hright, hcross⟩ := hK
  -- the vertices `c j` and `d j` get the label `j`, and the vertices `a i` and `b i` get none
  let e := Equiv.ofBijective _ hbij
  let g : W → Option (Fin n) := Sum.elim (fun _ => none) (Sum.elim some some) ∘ e.symm
  have hg : ∀ t, g (Sum.elim (Sum.elim a b) (Sum.elim c d) t) =
      Sum.elim (fun _ => none) (Sum.elim some some) t := fun t =>
    congrArg (Sum.elim _ _) (e.symm_apply_apply t)
  have hnone : ∀ x, g x = none → ∃ i, x = a i ∨ x = b i := by
    intro x hx
    obtain ⟨(i | i) | (j | j), rfl⟩ := hbij.surjective x
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact (Option.some_ne_none j ((hg (.inr (.inl j))).symm.trans hx)).elim
    · exact (Option.some_ne_none j ((hg (.inr (.inr j))).symm.trans hx)).elim
  have hsome : ∀ x j, g x = some j → x = c j ∨ x = d j := by
    intro x j hx
    obtain ⟨(i | i) | (j' | j'), rfl⟩ := hbij.surjective x
    · exact (Option.some_ne_none j (hx.symm.trans (hg (.inl (.inl i))))).elim
    · exact (Option.some_ne_none j (hx.symm.trans (hg (.inl (.inr i))))).elim
    · exact Or.inl (congrArg c (Option.some.inj ((hg (.inr (.inl j'))).symm.trans hx)))
    · exact Or.inr (congrArg d (Option.some.inj ((hg (.inr (.inr j'))).symm.trans hx)))
  -- these labels satisfy the three conditions of `IsLabelling`
  refine IsLabelling.isPerfect (g := g) ⟨?_, ?_, ?_⟩
    ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, hg (Sum.inr (Sum.inl _))⟩
  · -- two labelled vertices are adjacent exactly if their labels differ
    intro x y i j hx hy
    constructor
    · rintro hadj rfl
      rcases hsome x i hx with rfl | rfl <;> rcases hsome y i hy with rfl | rfl
      · exact K.irrefl hadj
      · exact hcd i hadj
      · exact hcd i hadj.symm
      · exact K.irrefl hadj
    · intro hij
      obtain ⟨h1, h2, h3, h4⟩ := hright i j hij
      rcases hsome x i hx with rfl | rfl <;> rcases hsome y j hy with rfl | rfl <;> assumption
  · -- a vertex without a label sees at most one vertex with a given label
    intro x y z j hx hy hz hxy hxz
    obtain ⟨i, hi⟩ := hnone x hx
    rcases hi with rfl | rfl <;> rcases hsome y j hy with rfl | rfl <;>
      rcases hsome z j hz with rfl | rfl <;> first | rfl | (have := hcross i j; tauto)
  · -- two adjacent vertices without a label are `a i` and `b i`, so one of them sees `z`
    intro x y z j hx hy hxy hz
    obtain ⟨i, hi⟩ := hnone x hx
    obtain ⟨i', hi'⟩ := hnone y hy
    obtain rfl : i = i' := by
      by_contra hne
      have := hleft i i' hne
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> tauto
    have := hcross i j
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
    · exact (K.irrefl hxy).elim
    · rcases hsome z j hz with rfl | rfl <;> tauto
    · rcases hsome z j hz with rfl | rfl <;> tauto
    · exact (K.irrefl hxy).elim

end PaperLib.PerfectGraph
