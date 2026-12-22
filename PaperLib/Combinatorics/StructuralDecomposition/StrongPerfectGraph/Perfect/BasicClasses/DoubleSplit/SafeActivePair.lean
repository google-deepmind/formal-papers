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
# Double split graphs with only safe active pairs

Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`, and
let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. This file treats the
case where no vertex `a i` or `b i` in `X` meets every active pair. It colours the graph induced on
`X` and finds a clique with one vertex per active pair. It is one of the three cases in the proof
that double split graphs are perfect.

## Main results

* `exists_coloring_and_clique_of_safe_pairs`: a colouring and a clique indexed by the active pairs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Suppose `col` colours the vertices of `X` properly with colours in `Fin n`, and every colour it
uses on `X` lies in `J`. Then the graph induced on `X` has a colouring with `|J|` colours. -/
private theorem colorable_card_of_mem {W : Type*} {K : SimpleGraph W} {X : Set W} {n : ℕ}
    {J : Finset (Fin n)} (hJne : J.Nonempty) (col : W → Fin n)
    (hcol_mem : ∀ w : W, w ∈ X → col w ∈ J)
    (hproper : ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y → col x ≠ col y) :
    (K.induce X).Colorable J.card := by
  classical
  obtain ⟨j0, hj0⟩ := hJne
  obtain ⟨mk, hmk_val⟩ :
      ∃ mk : Fin n → {j : Fin n // j ∈ J}, ∀ j, j ∈ J → (mk j).val = j := by
    refine ⟨fun j => if h : j ∈ J then ⟨j, h⟩ else ⟨j0, hj0⟩, ?_⟩
    intro j hj
    dsimp only
    rw [dite_eq_left hj]
  have hC : (K.induce X).Coloring {j : Fin n // j ∈ J} :=
    SimpleGraph.Coloring.mk (fun x => mk (col x.val)) (by
      intro x y hxy hEq
      have hadj : K.Adj x.val y.val := SimpleGraph.induce_adj.mp hxy
      have h1 : (mk (col x.val)).val = col x.val := hmk_val _ (hcol_mem _ x.property)
      have h2 : (mk (col y.val)).val = col y.val := hmk_val _ (hcol_mem _ y.property)
      have hEq' : (mk (col x.val)).val = (mk (col y.val)).val := congrArg Subtype.val hEq
      exact hproper x.val y.val x.property y.property hadj (by rw [← h1, ← h2]; exact hEq'))
  have hcc := hC.colorable
  rw [Fintype.card_coe] at hcc
  exact hcc

/-- In a double split graph, pick for every active index `j` one of `c j, d j` in `X`. Any two
vertices among the `c j, d j` with different indices are adjacent, so the chosen vertices form a
clique of `K[X]` with `|J|` vertices. -/
private theorem exists_clique_card_of_doubleSplit {W : Type*} {K : SimpleGraph W} {m n : ℕ}
    {a b : Fin m → W} {c d : Fin n → W}
    (hbij : Function.Bijective (Sum.elim (Sum.elim a b) (Sum.elim c d)))
    (hright : ∀ j j' : Fin n, j ≠ j' →
      K.Adj (c j) (c j') ∧ K.Adj (c j) (d j') ∧
      K.Adj (d j) (c j') ∧ K.Adj (d j) (d j'))
    {X : Set W} {J : Finset (Fin n)} (hJmem : ∀ j : Fin n, j ∈ J ↔ (c j ∈ X ∨ d j ∈ X)) :
    ∃ Q : Finset X, (K.induce X).IsClique (↑Q : Set X) ∧ Q.card = J.card := by
  classical
  obtain ⟨col, -, -, hcol_c, hcol_d⟩ := exists_fun_of_bijective_sumElim hbij
    (fun _ => (none : Option (Fin n))) (fun _ => none) (fun j => some j) (fun j => some j)
  obtain ⟨rr, hrr_form⟩ :
      ∃ rr : Fin n → W, ∀ j, (rr j = c j ∧ c j ∈ X) ∨ (rr j = d j ∧ c j ∉ X) := by
    refine ⟨fun j => if c j ∈ X then c j else d j, ?_⟩
    intro j
    by_cases h : c j ∈ X
    · exact Or.inl ⟨ite_eq_left h, h⟩
    · exact Or.inr ⟨ite_eq_right h, h⟩
  have hrr_mem : ∀ j, j ∈ J → rr j ∈ X := by
    intro j hj
    rcases hrr_form j with ⟨he, hc⟩ | ⟨he, hc⟩
    · rw [he]; exact hc
    · rw [he]
      rcases (hJmem j).1 hj with h' | h'
      · exact absurd h' hc
      · exact h'
  have hrr_cd : ∀ j, rr j = c j ∨ rr j = d j := by
    intro j
    rcases hrr_form j with ⟨he, -⟩ | ⟨he, -⟩
    · exact Or.inl he
    · exact Or.inr he
  have hrr_col : ∀ j, col (rr j) = some j := by
    intro j
    rcases hrr_cd j with h | h <;> rw [h]
    · exact hcol_c j
    · exact hcol_d j
  have hrr_inj : Function.Injective
      (fun j : {x : Fin n // x ∈ J} => (⟨rr j.val, hrr_mem j.val j.property⟩ : X)) := by
    intro j j' h
    have hv : rr j.val = rr j'.val := congrArg Subtype.val h
    have := congrArg col hv
    rw [hrr_col, hrr_col] at this
    exact Subtype.ext (Option.some_injective _ this)
  refine ⟨J.attach.image (fun j => (⟨rr j.val, hrr_mem j.val j.property⟩ : X)), ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hne : j.val ≠ j'.val := by
      intro h
      exact huv (Subtype.ext (show rr j.val = rr j'.val by rw [h]))
    rw [SimpleGraph.induce_adj]
    dsimp only
    obtain ⟨hcc, hcd', hdc, hdd⟩ := hright _ _ hne
    rcases hrr_cd j.val with h | h <;> rcases hrr_cd j'.val with h' | h' <;> rw [h, h']
    · exact hcc
    · exact hcd'
    · exact hdc
    · exact hdd
  · rw [Finset.card_image_of_injective _ hrr_inj, Finset.card_attach]


/-- Choose for each vertex `z` an index `s z ∈ J`, such that `z` has no neighbour among `c (s z)`
and `d (s z)` in `X` whenever some index in `J` has this property. -/
private theorem exists_safe_index {W : Type*} {K : SimpleGraph W} {n : ℕ} {c d : Fin n → W}
    {X : Set W} {J : Finset (Fin n)} {j0 : Fin n} (hj0 : j0 ∈ J) :
    ∃ s : W → Fin n, (∀ z, s z ∈ J) ∧
      (∀ z, (∃ j, j ∈ J ∧ ∀ y : W, y ∈ X → (y = c j ∨ y = d j) → ¬ K.Adj z y) →
        (s z ∈ J ∧ ∀ y : W, y ∈ X → (y = c (s z) ∨ y = d (s z)) → ¬ K.Adj z y)) := by
  classical
  refine ⟨fun z => if h : ∃ j, j ∈ J ∧
      ∀ y : W, y ∈ X → (y = c j ∨ y = d j) → ¬ K.Adj z y then h.choose else j0,
    ?_, ?_⟩
  · intro z
    dsimp only
    by_cases h : ∃ j, j ∈ J ∧
        ∀ y : W, y ∈ X → (y = c j ∨ y = d j) → ¬ K.Adj z y
    · rw [dite_eq_left h]; exact h.choose_spec.1
    · rw [dite_eq_right h]; exact hj0
  · intro z h
    dsimp only
    rw [dite_eq_left h]
    exact h.choose_spec

open Classical in
/-- Let `K` be a double split graph with vertices `a i, b i` for `i < m` and `c j, d j` for `j < n`,
and let `X` be a set of vertices. Call `j` active if `c j` or `d j` lies in `X`. In the case treated
here, the graph induced on `X` has a colouring and a clique of the same size, both indexed by the
active `j`. -/
theorem exists_coloring_and_clique_of_safe_pairs
    {W : Type*}
    (K : SimpleGraph W)
    (m n : ℕ)
    (a b : Fin m → W) (c d : Fin n → W)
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
    let J : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X)
    let q : ℕ := J.card
    J.Nonempty →
    (¬ ∃ z : W,
      z ∈ X ∧ (∃ i : Fin m, z = a i ∨ z = b i) ∧
        ∀ j : Fin n, j ∈ J →
          ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y) →
    (K.induce X).Colorable q ∧
      ∃ Q : Finset X, (K.induce X).IsClique (↑Q : Set X) ∧ Q.card = q := by
  intro J q hJne hnouniv
  have hJmem : ∀ j : Fin n, j ∈ J ↔ (c j ∈ X ∨ d j ∈ X) := by
    intro j
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨j0, hj0⟩ := hJne
  -- ## the safe index of a left vertex
  obtain ⟨sIdx, hsIdx_mem, hsIdx_safe⟩ := exists_safe_index (K := K) (c := c) (d := d) (X := X) hj0
  have hleft_safe : ∀ z : W, z ∈ X → (∃ i : Fin m, z = a i ∨ z = b i) →
      (sIdx z ∈ J ∧
        ∀ y : W, y ∈ X → (y = c (sIdx z) ∨ y = d (sIdx z)) → ¬ K.Adj z y) := by
    intro z hzX hzL
    apply hsIdx_safe
    by_contra hno
    apply hnouniv
    refine ⟨z, hzX, hzL, ?_⟩
    intro j hjJ
    by_contra hy
    exact hno ⟨j, hjJ, fun y hyX hyR hadj => hy ⟨y, hyX, hyR, hadj⟩⟩
  -- ## the coloring, valued in `Fin n`
  obtain ⟨col, hcol_a, hcol_b, hcol_c, hcol_d⟩ :
      ∃ col : W → Fin n,
        (∀ i, col (a i) = sIdx (a i)) ∧ (∀ i, col (b i) = sIdx (b i)) ∧
        (∀ j, col (c j) = j) ∧ (∀ j, col (d j) = j) :=
    exists_fun_of_bijective_sumElim hbij _ _ (fun j => j) (fun j => j)
  have hcol_left : ∀ x : W, (∃ i : Fin m, x = a i ∨ x = b i) → col x = sIdx x := by
    rintro x ⟨i, rfl | rfl⟩
    · exact hcol_a i
    · exact hcol_b i
  have hcol_mem : ∀ w : W, w ∈ X → col w ∈ J := by
    intro w hwX
    rcases exists_eq_of_bijective_sumElim hbij w with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hcol_a]; exact hsIdx_mem _
    · rw [hcol_b]; exact hsIdx_mem _
    · rw [hcol_c]; exact (hJmem j).2 (Or.inl hwX)
    · rw [hcol_d]; exact (hJmem j).2 (Or.inr hwX)
  -- ## the two endpoints of a selected left edge get different colors
  have hleftpair_col : ∀ i : Fin m, a i ∈ X → b i ∈ X →
      col (a i) ≠ col (b i) := by
    intro i haX hbX hEq
    have hsa := hleft_safe (a i) haX ⟨i, Or.inl rfl⟩
    have hsb := hleft_safe (b i) hbX ⟨i, Or.inr rfl⟩
    rw [hcol_a, hcol_b] at hEq
    rw [← hEq] at hsb
    obtain ⟨hjJ, hsa2⟩ := hsa
    obtain ⟨-, hsb2⟩ := hsb
    rcases (hJmem _).1 hjJ with hcX | hdX
    · rcases hcross i (sIdx (a i)) with ⟨h1, -, -, -⟩ | ⟨-, -, -, h4⟩
      · exact hsa2 _ hcX (Or.inl rfl) h1
      · exact hsb2 _ hcX (Or.inl rfl) h4
    · rcases hcross i (sIdx (a i)) with ⟨-, h2, -, -⟩ | ⟨-, -, h3, -⟩
      · exact hsb2 _ hdX (Or.inr rfl) h2
      · exact hsa2 _ hdX (Or.inr rfl) h3
  -- ## properness
  have key : ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y →
      (∃ i : Fin m, x = a i ∨ x = b i) → (∃ j : Fin n, y = c j ∨ y = d j) →
      col x ≠ col y := by
    rintro x y hxX hyX hadj hxL ⟨j, hj⟩ hEq
    have hs := hleft_safe x hxX hxL
    have hcy : col y = j := by
      rcases hj with rfl | rfl
      · exact hcol_c j
      · exact hcol_d j
    have hsx : sIdx x = j := by rw [← hcol_left x hxL, hEq, hcy]
    exact hs.2 y hyX (by rw [hsx]; exact hj) hadj
  have hcol_right : ∀ j x, (x = c j ∨ x = d j) → col x = j := by
    rintro j x (rfl | rfl)
    · exact hcol_c j
    · exact hcol_d j
  have hproper : ∀ x y : W, x ∈ X → y ∈ X → K.Adj x y → col x ≠ col y :=
    fun x y hxX hyX hadj => ne_of_adj_of_doubleSplit hbij hcd hleft hleftpair_col key
      (fun j j' hjj' x y hx hy => by rw [hcol_right j x hx, hcol_right j' y hy]; exact hjj')
      hxX hyX hadj
  exact ⟨colorable_card_of_mem ⟨j0, hj0⟩ col hcol_mem hproper,
    exists_clique_card_of_doubleSplit hbij hright hJmem⟩

end PaperLib.PerfectGraph
