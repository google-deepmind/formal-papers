/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import Mathlib.Tactic.TypeStar

/-!
# Double split graphs with a vertex meeting every active pair

Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`, and
let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. This file treats the
case where some vertex `a i` or `b i` in `X` has a neighbour in `X` among `c j, d j` for every
active `j`. Then the graph induced on `X` has a colouring and a clique with one more element than
the number of active pairs. It is one of the three cases in the proof that double split graphs are
perfect.

## Main results

* `coloring_and_clique_of_universal_vertex`: a colouring and a clique of the same size

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In a double split graph, a vertex among the `a i, b i` differs from every vertex among the
`c j, d j`, since the labelling of the vertices is a bijection. -/
private theorem ne_of_left_of_right {W : Type*} {m n : ℕ} {a b : Fin m → W} {c d : Fin n → W}
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d))) {x y : W}
    (hx : ∃ i : Fin m, x = a i ∨ x = b i) (hy : ∃ j : Fin n, y = c j ∨ y = d j) : x ≠ y := by
  obtain ⟨side, hside_a, hside_b, hside_c, hside_d⟩ := exists_fun_of_bijective_sumElim hbij
    (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => true)
  obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, rfl | rfl⟩ := hy <;> intro h <;>
    simpa [hside_a, hside_b, hside_c, hside_d] using congrArg side h

/-- A step of `exists_sumColoring_of_doubleSplit`: a vertex `x` among the `a i, b i` gets a colour
different from each of its neighbours among the `c j, d j`. Here `x` sees exactly one of `c j`
and `d j` for each `j`, and `x` gets the extra colour exactly when it sees `c j₀`. -/
private theorem ne_colour_of_adj_left_right {W : Type*} {K : SimpleGraph W} {n : ℕ}
    {c d : Fin n → W} {j0 : Fin n} {colu lc : W → Fin n ⊕ Unit} {dc : Fin n → Fin n ⊕ Unit}
    {x y : W} (hlc : (lc x = Sum.inr () ∧ K.Adj x (c j0)) ∨ (lc x = Sum.inl j0 ∧ ¬ K.Adj x (c j0)))
    (hcolu_x : colu x = lc x) (hcolu_c : ∀ j, colu (c j) = Sum.inl j)
    (hcolu_d : ∀ j, colu (d j) = dc j) (hdc0 : dc j0 = Sum.inr ())
    (hdcne : ∀ j, j ≠ j0 → dc j = Sum.inl j) (hxor : ∀ j, K.Adj x (c j) ↔ ¬ K.Adj x (d j))
    (hadj : K.Adj x y) (hy : ∃ j, y = c j ∨ y = d j) : colu x ≠ colu y := by
  obtain ⟨j, hj | hj⟩ := hy
  · subst hj
    rw [hcolu_c, hcolu_x]
    rcases hlc with ⟨he, -⟩ | ⟨he, hp⟩ <;> rw [he]
    · simp
    · intro hcon
      have : j0 = j := Sum.inl.inj hcon
      rw [this] at hp
      exact hp hadj
  · subst hj
    have hnc : ¬ K.Adj x (c j) := fun hc => ((hxor j).1 hc) hadj
    rw [hcolu_d, hcolu_x]
    by_cases hjj : j = j0
    · subst hjj
      rw [hdc0]
      rcases hlc with ⟨-, hp⟩ | ⟨he, -⟩
      · exact absurd hp hnc
      · rw [he]; simp
    · rw [hdcne j hjj]
      rcases hlc with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
      · simp
      · intro hcon
        exact hjj (Sum.inl.inj hcon).symm

/-- A step of `exists_sumColoring_of_doubleSplit`: for `j ≠ j'`, a vertex among `c j, d j` and a
vertex among `c j', d j'` get different colours. Each gets colour `j` (respectively `j'`), except
`d j₀`, which gets the extra colour. -/
private theorem ne_colour_of_right {W : Type*} {n : ℕ} {c d : Fin n → W} {j0 j j' : Fin n}
    {colu : W → Fin n ⊕ Unit} {dc : Fin n → Fin n ⊕ Unit} (hcolu_c : ∀ j, colu (c j) = Sum.inl j)
    (hcolu_d : ∀ j, colu (d j) = dc j) (hdc0 : dc j0 = Sum.inr ())
    (hdcne : ∀ j, j ≠ j0 → dc j = Sum.inl j) (hjj' : j ≠ j') {x y : W} (hx : x = c j ∨ x = d j)
    (hy : y = c j' ∨ y = d j') : colu x ≠ colu y := by
  have hcolu_right : ∀ j x, (x = c j ∨ x = d j) →
      colu x = Sum.inl j ∨ (colu x = Sum.inr () ∧ j = j0) := by
    rintro j x (rfl | rfl)
    · exact Or.inl (hcolu_c j)
    · rw [hcolu_d]
      by_cases hj : j = j0
      · exact Or.inr ⟨hj ▸ hdc0, hj⟩
      · exact Or.inl (hdcne j hj)
  intro hEq
  rcases hcolu_right j x hx with h | ⟨h, hj⟩ <;> rcases hcolu_right j' y hy with h' | ⟨h', hj'⟩
  · rw [h, h'] at hEq
    exact hjj' (Sum.inl.inj hEq)
  · rw [h, h'] at hEq
    cases hEq
  · rw [h, h'] at hEq
    cases hEq
  · exact hjj' (hj.trans hj'.symm)

/-- The colouring step of `coloring_and_clique_of_universal_vertex`. Fix an active index `j₀`.
Colour `c j` with `j`, and `d j` with `j` when `j ≠ j₀`. Colour `d j₀` and every vertex among the
`a i, b i` that sees `c j₀` with one extra colour, and the other vertices among the `a i, b i` with
`j₀`. This is a proper colouring of `X`, and it only uses the extra colour and active indices. -/
private theorem exists_sumColoring_of_doubleSplit
    {W : Type*} (K : SimpleGraph W)
    {m n : ℕ} {a b : Fin m → W} {c d : Fin n → W}
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hcd : ∀ j : Fin n, ¬ K.Adj (c j) (d j))
    (hleft : ∀ i i' : Fin m, i ≠ i' →
      ¬ K.Adj (a i) (a i') ∧ ¬ K.Adj (a i) (b i') ∧
      ¬ K.Adj (b i) (a i') ∧ ¬ K.Adj (b i) (b i'))
    (hcross : ∀ (i : Fin m) (j : Fin n),
      (K.Adj (a i) (c j) ∧ K.Adj (b i) (d j) ∧
        ¬ K.Adj (a i) (d j) ∧ ¬ K.Adj (b i) (c j)) ∨
      (¬ K.Adj (a i) (c j) ∧ ¬ K.Adj (b i) (d j) ∧
        K.Adj (a i) (d j) ∧ K.Adj (b i) (c j)))
    (X : Set W) (J : Finset (Fin n)) (hJmem : ∀ j : Fin n, j ∈ J ↔ (c j ∈ X ∨ d j ∈ X))
    {j0 : Fin n} (hj0 : j0 ∈ J) :
    ∃ colu : W → Fin n ⊕ Unit, (∀ w : W, w ∈ X → ∀ j, colu w = Sum.inl j → j ∈ J) ∧
      ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y → colu x ≠ colu y := by
  classical
  -- ## a left vertex sees exactly one of `c j`, `d j`
  have hxor : ∀ x : W, (∃ i : Fin m, x = a i ∨ x = b i) →
      ∀ j : Fin n, (K.Adj x (c j) ↔ ¬ K.Adj x (d j)) := by
    rintro x ⟨i, rfl | rfl⟩ j
    · rcases hcross i j with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩
      · exact iff_of_true h1 h3
      · exact iff_of_false h1 (not_not_intro h3)
    · rcases hcross i j with ⟨-, h2, -, h4⟩ | ⟨-, h2, -, h4⟩
      · exact iff_of_false h4 (not_not_intro h2)
      · exact iff_of_true h4 h2
  -- ## the pivot-based color of a left vertex
  obtain ⟨lc, hlc⟩ : ∃ lc : W → Fin n ⊕ Unit, ∀ w : W,
      (lc w = Sum.inr () ∧ K.Adj w (c j0)) ∨
        (lc w = Sum.inl j0 ∧ ¬ K.Adj w (c j0)) := by
    refine ⟨fun w => if K.Adj w (c j0) then Sum.inr () else Sum.inl j0, ?_⟩
    intro w
    by_cases h : K.Adj w (c j0)
    · exact Or.inl ⟨ite_eq_left h, h⟩
    · exact Or.inr ⟨ite_eq_right h, h⟩
  obtain ⟨dc, hdc0, hdcne⟩ : ∃ dc : Fin n → Fin n ⊕ Unit,
      dc j0 = Sum.inr () ∧ ∀ j, j ≠ j0 → dc j = Sum.inl j := by
    refine ⟨fun j => if j = j0 then Sum.inr () else Sum.inl j, ?_, ?_⟩
    · exact ite_eq_left rfl
    · intro j hj; exact ite_eq_right hj
  -- ## the coloring, valued in `Fin n ⊕ Unit`
  obtain ⟨colu, hcolu_a, hcolu_b, hcolu_c, hcolu_d⟩ :
      ∃ colu : W → Fin n ⊕ Unit,
        (∀ i, colu (a i) = lc (a i)) ∧ (∀ i, colu (b i) = lc (b i)) ∧
        (∀ j, colu (c j) = Sum.inl j) ∧ (∀ j, colu (d j) = dc j) :=
    exists_fun_of_bijective_sumElim hbij _ _ _ _
  have hcolu_left : ∀ x : W, (∃ i : Fin m, x = a i ∨ x = b i) →
      colu x = lc x := by
    rintro x ⟨i, rfl | rfl⟩
    · exact hcolu_a i
    · exact hcolu_b i
  have hcolu_mem : ∀ w : W, w ∈ X → ∀ j, colu w = Sum.inl j → j ∈ J := by
    intro w hwX j hj
    rcases exists_eq_of_bijective_sumElim hbij w with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j', rfl⟩ | ⟨j', rfl⟩
    · rw [hcolu_left _ ⟨i, Or.inl rfl⟩] at hj
      rcases hlc (a i) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hj
      · simp at hj
      · have h0 : j0 = j := Sum.inl.inj hj
        exact h0 ▸ hj0
    · rw [hcolu_left _ ⟨i, Or.inr rfl⟩] at hj
      rcases hlc (b i) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hj
      · simp at hj
      · have h0 : j0 = j := Sum.inl.inj hj
        exact h0 ▸ hj0
    · rw [hcolu_c] at hj
      have : j' = j := Sum.inl.inj hj
      rw [← this]
      exact (hJmem j').2 (Or.inl hwX)
    · by_cases hjj : j' = j0
      · rw [hcolu_d, hjj, hdc0] at hj; simp at hj
      · rw [hcolu_d, hdcne j' hjj] at hj
        have : j' = j := Sum.inl.inj hj
        rw [← this]
        exact (hJmem j').2 (Or.inr hwX)
  -- ## properness
  have hpair : ∀ i : Fin m, colu (a i) ≠ colu (b i) := by
    intro i
    rw [hcolu_a, hcolu_b]
    rcases hlc (a i) with ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
      rcases hlc (b i) with ⟨e2, p2⟩ | ⟨e2, p2⟩ <;> rw [e1, e2]
    · rcases hcross i j0 with ⟨-, -, -, h4⟩ | ⟨h1, -, -, -⟩
      · exact absurd p2 h4
      · exact absurd p1 h1
    · simp
    · simp
    · rcases hcross i j0 with ⟨h1, -, -, -⟩ | ⟨-, -, -, h4⟩
      · exact absurd h1 p1
      · exact absurd h4 p2
  have key : ∀ x y : W, K.Adj x y →
      (∃ i : Fin m, x = a i ∨ x = b i) → (∃ j : Fin n, y = c j ∨ y = d j) →
      colu x ≠ colu y := fun x y hadj hxL hyR =>
    ne_colour_of_adj_left_right (hlc x) (hcolu_left x hxL) hcolu_c hcolu_d hdc0 hdcne
      (hxor x hxL) hadj hyR
  have hRR : ∀ j j' : Fin n, j ≠ j' → ∀ x y, (x = c j ∨ x = d j) → (y = c j' ∨ y = d j') →
      colu x ≠ colu y := fun j j' hjj' x y hx hy =>
    ne_colour_of_right hcolu_c hcolu_d hdc0 hdcne hjj' hx hy
  have hproper : ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y → colu x ≠ colu y :=
    fun x y hxX hyX hadj => ne_of_adj_of_doubleSplit hbij hcd hleft (fun i _ _ => hpair i)
      (fun x y _ _ hxy hxL hyR => key x y hxy hxL hyR) hRR hxX hyX hadj
  exact ⟨colu, hcolu_mem, hproper⟩

/-- Suppose `colu` colours the vertices of `X` properly with colours in `Fin n ⊕ Unit`, and every
colour `inl j` it uses on `X` has `j ∈ J`. Then the graph induced on `X` has a colouring with
`|J| + 1` colours. -/
private theorem colorable_card_add_one {W : Type*} {K : SimpleGraph W} {X : Set W} {n : ℕ}
    {J : Finset (Fin n)} (hJne : J.Nonempty) (colu : W → Fin n ⊕ Unit)
    (hcolu_mem : ∀ w : W, w ∈ X → ∀ j, colu w = Sum.inl j → j ∈ J)
    (hproper : ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y → colu x ≠ colu y) :
    (K.induce X).Colorable (J.card + 1) := by
  classical
  obtain ⟨j0, hj0⟩ := hJne
  obtain ⟨mk, hmk_val⟩ :
      ∃ mk : Fin n → {j : Fin n // j ∈ J}, ∀ j, j ∈ J → (mk j).val = j := by
    refine ⟨fun j => if h : j ∈ J then ⟨j, h⟩ else ⟨j0, hj0⟩, ?_⟩
    intro j hj
    dsimp only
    rw [dite_eq_left hj]
  have hmapne : ∀ u v : Fin n ⊕ Unit,
      (∀ j, u = Sum.inl j → j ∈ J) → (∀ j, v = Sum.inl j → j ∈ J) →
      u ≠ v → Sum.map mk id u ≠ Sum.map mk id v := by
    rintro (j | u) (j' | v) hu hv hne
    · intro h
      have hmm : mk j = mk j' := by
        simpa only [Sum.map_inl, Sum.inl.injEq] using h
      have h1 := hmk_val j (hu j rfl)
      have h2 := hmk_val j' (hv j' rfl)
      exact hne (by rw [← h1, ← h2, hmm])
    · simp
    · simp
    · exact absurd (congrArg Sum.inr (Subsingleton.elim u v)) hne
  have hC : (K.induce X).Coloring ({j : Fin n // j ∈ J} ⊕ Unit) :=
    SimpleGraph.Coloring.mk (fun x => Sum.map mk id (colu x.val)) (by
      intro x y hxy
      have hadj : K.Adj x.val y.val := SimpleGraph.induce_adj.mp hxy
      exact hmapne _ _ (hcolu_mem x.val x.property) (hcolu_mem y.val y.property)
        (hproper x.val y.val x.property y.property hadj))
  have hcc := hC.colorable
  have hcard : Fintype.card ({j : Fin n // j ∈ J} ⊕ Unit) = J.card + 1 := by
    simp [Fintype.card_sum, Fintype.card_coe]
  rw [hcard] at hcc
  exact hcc

/-- The clique step of `coloring_and_clique_of_universal_vertex`. Let `z ∈ X` be a vertex among
the `a i, b i` with a neighbour `y j ∈ X` among `c j, d j` for every active `j`. The vertices `y j`
are pairwise adjacent, so together with `z` they form a clique with `|J| + 1` vertices. -/
private theorem exists_clique_of_universal_vertex
    {W : Type*} (K : SimpleGraph W)
    {m n : ℕ} {a b : Fin m → W} {c d : Fin n → W}
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hright : ∀ j j' : Fin n, j ≠ j' →
      K.Adj (c j) (c j') ∧ K.Adj (c j) (d j') ∧
      K.Adj (d j) (c j') ∧ K.Adj (d j) (d j'))
    (X : Set W) (J : Finset (Fin n))
    (huniv : ∃ z : W, z ∈ X ∧ (∃ i : Fin m, z = a i ∨ z = b i) ∧
      ∀ j : Fin n, j ∈ J → ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y) :
    ∃ Q : Finset X, (K.induce X).IsClique (↑Q : Set X) ∧ Q.card = J.card + 1 := by
  classical
  have hLRne : ∀ x y : W, (∃ i : Fin m, x = a i ∨ x = b i) →
      (∃ j : Fin n, y = c j ∨ y = d j) → x ≠ y := fun _ _ => ne_of_left_of_right hbij
  obtain ⟨z, hzX, hzL, hzall⟩ := huniv
  obtain ⟨yy, hyy⟩ : ∃ yy : Fin n → W, ∀ j, j ∈ J →
      (yy j ∈ X ∧ (yy j = c j ∨ yy j = d j) ∧ K.Adj z (yy j)) := by
    refine ⟨fun j => if h : ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y
      then h.choose else c j, ?_⟩
    intro j hj
    have h : ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y := hzall j hj
    dsimp only
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨ridx, -, -, hridx_c, hridx_d⟩ := exists_fun_of_bijective_sumElim hbij
    (fun _ => (none : Option (Fin n))) (fun _ => none) (fun j => some j) (fun j => some j)
  have hyy_ridx : ∀ j, j ∈ J → ridx (yy j) = some j := by
    intro j hj
    rcases (hyy j hj).2.1 with h | h <;> rw [h]
    · exact hridx_c j
    · exact hridx_d j
  have hyy_inj : Function.Injective
      (fun j : {x : Fin n // x ∈ J} => (⟨yy j.val, (hyy j.val j.property).1⟩ : X)) := by
    intro j j' h
    have hv : yy j.val = yy j'.val := congrArg Subtype.val h
    have h1 := hyy_ridx j.val j.property
    have h2 := hyy_ridx j'.val j'.property
    exact Subtype.ext (Option.some_injective _ (by rw [← h1, ← h2, hv]))
  set Y : Finset X := J.attach.image (fun j => (⟨yy j.val, (hyy j.val j.property).1⟩ : X))
    with hY
  have hYcard : Y.card = J.card := by
    rw [hY, Finset.card_image_of_injective _ hyy_inj, Finset.card_attach]
  have hYmem : ∀ u : X, u ∈ Y → ∃ j : Fin n, j ∈ J ∧ (u : W) = yy j := by
    intro u hu
    rw [hY] at hu
    obtain ⟨j, -, hju⟩ := Finset.mem_image.mp hu
    exact ⟨j.val, j.property, by rw [← hju]⟩
  have hzY : (⟨z, hzX⟩ : X) ∉ Y := by
    intro hcon
    obtain ⟨j, hj, hzj⟩ := hYmem _ hcon
    exact hLRne z (yy j) hzL ⟨j, (hyy j hj).2.1⟩ hzj
  refine ⟨insert (⟨z, hzX⟩ : X) Y, ?_, ?_⟩
  · intro u hu v hv huv
    rw [Finset.coe_insert] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact absurd rfl huv
      · obtain ⟨j, hj, hvj⟩ := hYmem v (Finset.mem_coe.mp hv)
        rw [SimpleGraph.induce_adj, hvj]
        exact (hyy j hj).2.2
    · rcases hv with rfl | hv
      · obtain ⟨j, hj, huj⟩ := hYmem u (Finset.mem_coe.mp hu)
        rw [SimpleGraph.induce_adj, huj]
        exact ((hyy j hj).2.2).symm
      · obtain ⟨j, hj, huj⟩ := hYmem u (Finset.mem_coe.mp hu)
        obtain ⟨j', hj', hvj⟩ := hYmem v (Finset.mem_coe.mp hv)
        have hne : j ≠ j' := by
          intro hEq
          apply huv
          apply Subtype.ext
          rw [huj, hvj, hEq]
        rw [SimpleGraph.induce_adj, huj, hvj]
        obtain ⟨hcc, hcd', hdc, hdd⟩ := hright j j' hne
        rcases (hyy j hj).2.1 with h | h <;> rcases (hyy j' hj').2.1 with h' | h' <;>
          rw [h, h']
        · exact hcc
        · exact hcd'
        · exact hdc
        · exact hdd
  · rw [Finset.card_insert_of_notMem hzY, hYcard]

/-- Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`,
and let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. Let `J` be the set
of active `j`, and suppose `J` is nonempty. If some `z ∈ X` among the `a i, b i` has, for every `j ∈
J`, a neighbour in `X` among `c j, d j`, then the graph induced on `X` is `(|J| + 1)`-colourable and
has a clique with `|J| + 1` vertices. -/
theorem coloring_and_clique_of_universal_vertex
    {W : Type*}
    (K : SimpleGraph W)
    (m n : ℕ) (a b : Fin m → W) (c d : Fin n → W)
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hcd : ∀ j : Fin n, ¬ K.Adj (c j) (d j))
    (hleft : ∀ i i' : Fin m, i ≠ i' →
      ¬ K.Adj (a i) (a i') ∧ ¬ K.Adj (a i) (b i') ∧
      ¬ K.Adj (b i) (a i') ∧ ¬ K.Adj (b i) (b i'))
    (hright : ∀ j j' : Fin n, j ≠ j' →
      K.Adj (c j) (c j') ∧ K.Adj (c j) (d j') ∧
      K.Adj (d j) (c j') ∧ K.Adj (d j) (d j'))
    (hcross : ∀ (i : Fin m) (j : Fin n),
      (K.Adj (a i) (c j) ∧ K.Adj (b i) (d j) ∧
        ¬ K.Adj (a i) (d j) ∧ ¬ K.Adj (b i) (c j)) ∨
      (¬ K.Adj (a i) (c j) ∧ ¬ K.Adj (b i) (d j) ∧
        K.Adj (a i) (d j) ∧ K.Adj (b i) (c j)))
    (X : Set W) :
    letI : DecidablePred (fun j : Fin n => c j ∈ X ∨ d j ∈ X) := Classical.decPred _
    let J := Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X)
    J.Nonempty →
      (∃ z : W,
        z ∈ X ∧ (∃ i : Fin m, z = a i ∨ z = b i) ∧
          ∀ j : Fin n, j ∈ J →
            ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y) →
        (K.induce X).Colorable (J.card + 1) ∧
          ∃ Q : Finset X,
            (K.induce X).IsClique (↑Q : Set X) ∧ Q.card = J.card + 1 := by
  classical
  intro J hJne huniv
  have hJmem : ∀ j : Fin n, j ∈ J ↔ (c j ∈ X ∨ d j ∈ X) := by
    intro j
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨j0, hj0⟩ := hJne
  have hj0' : J.Nonempty := ⟨j0, hj0⟩
  obtain ⟨colu, hcolu_mem, hproper⟩ :=
    exists_sumColoring_of_doubleSplit K hbij hcd hleft hcross X J hJmem hj0
  exact ⟨colorable_card_add_one hj0' colu hcolu_mem hproper,
    exists_clique_of_universal_vertex K hbij hright X J huniv⟩
end PaperLib.PerfectGraph
