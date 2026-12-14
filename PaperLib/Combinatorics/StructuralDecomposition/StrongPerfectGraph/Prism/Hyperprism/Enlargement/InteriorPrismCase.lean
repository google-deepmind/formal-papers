/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.MajorVertex.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An interior attachment seen through one prism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set with nonlocal attachments and an attachment inside the rung `R₀`
of a prism formed by rungs. The result on attachments to the interior of an even prism describes how
a path through `F` can attach. This file treats the form where the path sees `a₁`, `a₂` and an
interior vertex of `R₀`. Varying the rungs then shows that the path can be added to the first strip.

## Main definitions

* `prismVerts`: the vertices of the prism formed by three rungs
* `AttachmentAForm`: one form of attachment of a path to a prism

## Main results

* `exists_path_extension_of_attachmentAForm`: the path that extends the hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-! ### Bookkeeping -/

/-- The vertex set of the prism formed by three rungs. -/
@[expose] def prismVerts (R : Fin 3 → List V) : Set V :=
  {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}

/-- A vertex lies in the prism exactly when it lies on one of the three rungs. -/
theorem mem_prismVerts {R : Fin 3 → List V} {v : V} :
    v ∈ prismVerts R ↔ (v ∈ R 0 ∨ v ∈ R 1 ∨ v ∈ R 2) := by
  simp only [prismVerts, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- The path `f` from `f₁` to `fₙ` attaches to the prism with rungs `R` as follows: `f₁` sees `a 1`
and `a 2`, `fₙ` sees a vertex of `R 0` other than `a 0`, and every other edge from `f` to the prism
goes from `f₁` to `a 1` or `a 2`, or from `fₙ` to `R 0`. -/
@[expose] def AttachmentAForm (G : SimpleGraph V) (a : Fin 3 → V) (R : Fin 3 → List V)
    (f : List V) (f₁ fn : V) : Prop :=
  G.Adj f₁ (a 1) ∧ G.Adj f₁ (a 2) ∧ (∃ y ∈ R 0, y ≠ a 0 ∧ G.Adj fn y) ∧
    (∀ x ∈ f, ∀ k ∈ prismVerts R, k ≠ a 0 → G.Adj x k →
      (x = f₁ ∧ (k = a 1 ∨ k = a 2)) ∨ (x = fn ∧ k ∈ R 0))

/-- Equal indices give equal elements of a list. -/
private theorem getElem_idx_eq {W : Type*} (l : List W) {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

/-- Two distinct nonzero elements of `Fin 3` are `(1, 2)` or `(2, 1)`. -/
private theorem fin3_pair {m n : Fin 3} (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hmn : m ≠ n) :
    (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1) := by
  revert hm0 hn0 hmn; revert m n; decide

/-- Every nonzero element of `Fin 3` has a distinct nonzero partner. -/
private theorem other_index {k : Fin 3} (hk : k ≠ 0) : ∃ n : Fin 3, n ≠ 0 ∧ k ≠ n := by
  revert hk; revert k; decide

/-- The `A`-end of a rung is one of its vertices. -/
private theorem rung_mem_A_end {i : Fin 3} {p : List V} {x y : V}
    (h : IsRungFrom G A B C i p x y) : x ∈ p := by
  obtain ⟨-, -, ⟨-, hhead, -⟩, -⟩ := h
  exact mem_of_head?_eq_some hhead

/-- The `B`-end of a rung is one of its vertices. -/
private theorem rung_mem_B_end {i : Fin 3} {p : List V} {x y : V}
    (h : IsRungFrom G A B C i p x y) : y ∈ p := by
  obtain ⟨-, -, ⟨-, -, hlast⟩, -⟩ := h
  exact mem_of_getLast?_eq_some hlast

/-- Greatest index below `n` satisfying `Q`. -/
private theorem exists_greatest {Q : ℕ → Prop} : ∀ (n : ℕ), (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

/-! ### Minimality forces `F` to equal the path -/

/-- A path inside a minimal nonlocal connected set `F` that sees two distinct `A`-sets and a
non-`A` vertex of strip `0` must cover all of `F`. -/
private theorem eq_setOf_mem_of_attachment [Finite V] {F : Set V} (hH : IsHyperprism G A B C)
    (hF : MinimalNonlocalConnectedSet G A B C F)
    {g : List V} (hg : IsPathList G g) (hgF : ∀ v ∈ g, v ∈ F)
    {m n : Fin 3} (hmn : m ≠ n)
    {α₁ α₂ : V} (hα₁ : α₁ ∈ A m) (hα₂ : α₂ ∈ A n)
    {z₁ z₂ : V} (hz₁ : z₁ ∈ g) (hz₂ : z₂ ∈ g)
    (hadj₁ : G.Adj α₁ z₁) (hadj₂ : G.Adj α₂ z₂)
    {R0 : List V} {a0 b0 y : V} (hR0 : IsRungFrom G A B C 0 R0 a0 b0)
    (hy : y ∈ R0) (hyne : y ≠ a0) {z₃ : V} (hz₃ : z₃ ∈ g) (hadj₃ : G.Adj y z₃) :
    F = {v : V | v ∈ g} := by
  have hsub : {v : V | v ∈ g} ⊆ F := fun v hv => hgF v hv
  have hconn : ConnectedSet G {v : V | v ∈ g} :=
    connectedSet_setOf_mem_of_isPathList hg
  by_contra hne
  have hlocal := hF.local_of_ssubset hsub (fun h => hne h.symm) hconn
  have hattα₁ : α₁ ∈ attachments G {v : V | v ∈ g} (hyperVerts A B C) :=
    ⟨subset_hyperVerts m (Or.inl (Or.inl hα₁)), z₁, hz₁, hadj₁⟩
  have hattα₂ : α₂ ∈ attachments G {v : V | v ∈ g} (hyperVerts A B C) :=
    ⟨subset_hyperVerts n (Or.inl (Or.inl hα₂)), z₂, hz₂, hadj₂⟩
  have hatty : y ∈ attachments G {v : V | v ∈ g} (hyperVerts A B C) :=
    ⟨rung_subset_hyperVerts hR0 y hy, z₃, hz₃, hadj₃⟩
  rcases localForHyperprism_iff.mp hlocal with ⟨i, hi⟩ | hA | hB
  · have h1 : i = m := by
      by_contra hc
      exact notMem_strip_of_isHyperprism hH (Ne.symm hc) (Or.inl (Or.inl hα₁)) (hi hattα₁)
    have h2 : i = n := by
      by_contra hc
      exact notMem_strip_of_isHyperprism hH (Ne.symm hc) (Or.inl (Or.inl hα₂)) (hi hattα₂)
    exact hmn (h1 ▸ h2)
  · obtain ⟨k, hk⟩ := mem_union3.mp (hA hatty)
    have hk0 : k = 0 := by
      by_contra hc
      exact notMem_strip_of_isHyperprism hH (Ne.symm hc) (rung_mem_S hR0 y hy) (Or.inl (Or.inl hk))
    subst hk0
    exact hyne (rung_eq_A hH hR0 hy hk)
  · obtain ⟨k, hk⟩ := mem_union3.mp (hB hattα₁)
    exact Set.disjoint_left.mp (hH.2.1 m k) hα₁ hk

/-! ### Varying one rung of the prism -/

/-- Replacing the `m`-rung cannot produce the `B`-form attachment when `f` has the `A`-form. -/
private theorem not_B_form_of_vary_rung
    (hH : IsHyperprism G A B C)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i))
    {f : List V} {f₁ fn g₁ : V}
    (hA : AttachmentAForm G a R f f₁ fn)
    (hg₁f : g₁ ∈ f)
    {m n : Fin 3} (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hmn : m ≠ n)
    (hg₁bn : G.Adj g₁ (b n)) : False := by
  have ⟨_, hAB, _, _, _, _, _, _, _, _⟩ := hH
  obtain ⟨-, -, -, honly⟩ := hA
  have hbnRn : b n ∈ R n := rung_mem_B_end (hR n)
  have hbnK : b n ∈ prismVerts R := mem_prismVerts.mpr (by
    rcases fin3_pair hm0 hn0 hmn with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inr hbnRn)
    · exact Or.inr (Or.inl hbnRn))
  have hbnne : b n ≠ a 0 := fun h =>
    Set.disjoint_left.mp (hAB 0 n) (h ▸ (hR 0).1) (hR n).2.1
  rcases honly g₁ hg₁f (b n) hbnK hbnne hg₁bn with ⟨-, h⟩ | ⟨-, h⟩
  · rcases h with h | h
    · exact Set.disjoint_left.mp (hAB 1 n) (h ▸ (hR 1).1) (hR n).2.1
    · exact Set.disjoint_left.mp (hAB 2 n) (h ▸ (hR 2).1) (hR n).2.1
  · exact rung_disj hH hn0 (hR n) (hR 0) (b n) hbnRn h

/-- In the `A`-form branch of `vary_rung`, `f₁` sees `α` and every edge from `f` to `Q` goes from
`f₁` to `α`. -/
private theorem adj_and_only_of_vary_rung_A_form [Finite V] {F : Set V}
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    {a' b' : Fin 3 → V} {R' : Fin 3 → List V}
    (hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i))
    (hR'rung : ∀ i : Fin 3, IsRungFrom G A B C i (R' i) (a' i) (b' i))
    {f g : List V} {f₁ fn g₁ gm : V} (hg : IsPathFrom G g g₁ gm)
    (hfF : ∀ v ∈ f, v ∈ F) (hgF : ∀ v ∈ g, v ∈ F)
    (hA : AttachmentAForm G a R f f₁ fn) (hg₁f : g₁ ∈ f)
    {m n : Fin 3} (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hmn : m ≠ n)
    {Q : List V} {α β : V} (hQ : IsRungFrom G A B C m Q α β)
    (hR'0 : R' 0 = R 0) (ha'0 : a' 0 = a 0)
    (ha'1 : a' 1 = α ∨ a' 1 = a n) (ha'2 : a' 2 = α ∨ a' 2 = a n)
    (hαa' : α = a' 1 ∨ α = a' 2) (hana' : a n = a' 1 ∨ a n = a' 2)
    (hPV : ∀ w : V, w ∈ prismVerts R' ↔ (w ∈ R 0 ∨ w ∈ Q ∨ w ∈ R n))
    (hAg1 : G.Adj g₁ (a' 1)) (hAg2 : G.Adj g₁ (a' 2))
    (hAgy : ∃ y' ∈ R' 0, y' ≠ a' 0 ∧ G.Adj gm y')
    (honly' : ∀ x ∈ g, ∀ k ∈ prismVerts R', k ≠ a' 0 → G.Adj x k →
      (x = g₁ ∧ (k = a' 1 ∨ k = a' 2)) ∨ (x = gm ∧ k ∈ R' 0)) :
    G.Adj f₁ α ∧ ∀ z ∈ f, ∀ w ∈ Q, G.Adj z w → z = f₁ ∧ w = α := by
  have ⟨_, _, _, _, hAA, _, _, _, _, _⟩ := hH
  obtain ⟨-, -, -, honly⟩ := hA
  have hg₁mem : g₁ ∈ g := mem_of_head?_eq_some hg.2.1
  have hgmmem : gm ∈ g := mem_of_getLast?_eq_some hg.2.2
  have hanQ : a n ∈ R n := rung_mem_A_end (hR n)
  have hx₂notR0 : a n ∉ R 0 := rung_disj hH hn0 (hR n) (hR 0) (a n) hanQ
  have hg₁an : G.Adj g₁ (a n) := by rcases hana' with h | h <;> rw [h] <;> assumption
  have hanK : a n ∈ prismVerts R := mem_prismVerts.mpr (by
    rcases fin3_pair hm0 hn0 hmn with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (Or.inr hanQ)
    · exact Or.inr (Or.inl hanQ))
  have hanne : a n ≠ a 0 := fun h =>
    Set.disjoint_left.mp (hAA n 0 hn0) (hR n).1 (h ▸ (hR 0).1)
  have hg₁eq : g₁ = f₁ := by
    rcases honly g₁ hg₁f (a n) hanK hanne hg₁an with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h hx₂notR0
  have hf₁α : G.Adj f₁ α := by
    rw [← hg₁eq]
    rcases hαa' with h | h <;> rw [h] <;> assumption
  refine ⟨hf₁α, ?_⟩
  obtain ⟨y', hy'R0, hy'ne, hgmy'⟩ := hAgy
  have hFg : F = {v : V | v ∈ g} :=
    eq_setOf_mem_of_attachment hH hF hg.1 hgF (m := 1) (n := 2) (by decide)
      (hR'rung 1).1 (hR'rung 2).1 hg₁mem hg₁mem hAg1.symm hAg2.symm
      (hR'rung 0) hy'R0 hy'ne hgmmem hgmy'.symm
  intro z hz w hw hadj
  have hzg : z ∈ g := by have := hfF z hz; rwa [hFg] at this
  have hwK : w ∈ prismVerts R' := (hPV w).mpr (Or.inr (Or.inl hw))
  have hwne : w ≠ a' 0 := fun h =>
    rung_disj hH hm0 hQ (hR 0) w hw (by rw [h, ha'0]; exact rung_mem_A_end (hR 0))
  rcases honly' z hzg w hwK hwne hadj with ⟨hz1, hw1⟩ | ⟨-, hw2⟩
  · refine ⟨hz1.trans hg₁eq, ?_⟩
    have hwan : w ≠ a n := fun h => rung_disj hH hmn hQ (hR n) w hw (h ▸ hanQ)
    rcases hw1 with h | h
    · rcases ha'1 with h' | h'
      · exact h.trans h'
      · exact absurd (h.trans h') hwan
    · rcases ha'2 with h' | h'
      · exact h.trans h'
      · exact absurd (h.trans h') hwan
  · rw [hR'0] at hw2
    exact absurd hw2 (rung_disj hH hm0 hQ (hR 0) w hw)

/-- Replacing the `m`-rung by any `m`-rung `Q` from `α` to `β` yields `G.Adj f₁ α` and forces all
edges from `f` to `Q` to go from `f₁` to `α`. -/
private theorem vary_rung [Finite V] {F : Set V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i))
    {x₁ : V} (hx₁F : ∃ w ∈ F, G.Adj x₁ w) (hx₁int : x₁ ∈ interior (R 0))
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hfF : ∀ v ∈ f, v ∈ F)
    (hFf : F = {v : V | v ∈ f})
    (hA : AttachmentAForm G a R f f₁ fn)
    {m n : Fin 3} (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hmn : m ≠ n)
    {Q : List V} {α β : V} (hQ : IsRungFrom G A B C m Q α β) :
    G.Adj f₁ α ∧ ∀ z ∈ f, ∀ w ∈ Q, G.Adj z w → z = f₁ ∧ w = α := by
  have ⟨⟨hFconn, hFdisj, _⟩, _⟩ := hF
  obtain ⟨hAa1, hAa2, _, _⟩ := id hA
  have hf₁mem : f₁ ∈ f := mem_of_head?_eq_some hf.2.1
  have hcase := fin3_pair hm0 hn0 hmn
  let R' : Fin 3 → List V := fun i => if i = m then Q else R i
  let a' : Fin 3 → V := fun i => if i = m then α else a i
  let b' : Fin 3 → V := fun i => if i = m then β else b i
  have h0m : (0 : Fin 3) ≠ m := Ne.symm hm0
  have hR'0 : R' 0 = R 0 := by simp only [R', h0m, ↓reduceIte]
  have ha'0 : a' 0 = a 0 := by simp only [a', h0m, ↓reduceIte]
  have hR'rung : ∀ i : Fin 3, IsRungFrom G A B C i (R' i) (a' i) (b' i) := by
    intro i
    by_cases hi : i = m
    · subst hi; simpa only [R', a', b', ↓reduceIte] using hQ
    · simpa only [R', a', b', hi, ↓reduceIte] using hR i
  have ha'1 : a' 1 = α ∨ a' 1 = a n := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simp only [a', ↓reduceIte])
    · exact Or.inr (by simp only [a', Fin.reduceEq, ↓reduceIte])
  have ha'2 : a' 2 = α ∨ a' 2 = a n := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (by simp only [a', Fin.reduceEq, ↓reduceIte])
    · exact Or.inl (by simp only [a', ↓reduceIte])
  have hαa' : α = a' 1 ∨ α = a' 2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simp only [a', ↓reduceIte])
    · exact Or.inr (by simp only [a', ↓reduceIte])
  have hana' : a n = a' 1 ∨ a n = a' 2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (by simp only [a', Fin.reduceEq, ↓reduceIte])
    · exact Or.inl (by simp only [a', Fin.reduceEq, ↓reduceIte])
  have hbnb' : b n = b' 1 ∨ b n = b' 2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (by simp only [b', Fin.reduceEq, ↓reduceIte])
    · exact Or.inl (by simp only [b', Fin.reduceEq, ↓reduceIte])
  have hPV : ∀ w : V, w ∈ prismVerts R' ↔ (w ∈ R 0 ∨ w ∈ Q ∨ w ∈ R n) := by
    intro w
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [mem_prismVerts, R', Fin.reduceEq, ↓reduceIte]
    · simp only [mem_prismVerts, R', Fin.reduceEq, ↓reduceIte]
      exact or_congr_right or_comm
  have hEven : IsEvenPrism G a' b' (R' 0) (R' 1) (R' 2) := rungs_isEvenPrism hG hH hR'rung
  have hmaj : ∀ v ∈ F, ¬ MajorForPrism G a' b' v := fun v _ hv =>
    hNoBalanced (balancedSkewPartition_of_major_evenPrism G hG hK4 a' b'
      (R' 0) (R' 1) (R' 2) v hEven hv)
  have hFout : F ⊆ (prismVerts R')ᶜ := fun v hv hvK => hFdisj hv (by
    rcases (hPV v).mp hvK with h | h | h
    · exact rung_subset_hyperVerts (hR 0) v h
    · exact rung_subset_hyperVerts hQ v h
    · exact rung_subset_hyperVerts (hR n) v h)
  have hx₁K : IsAttachment G F (prismVerts R') x₁ :=
    ⟨(hPV x₁).mpr (Or.inl (interior_subset hx₁int)), hx₁F⟩
  have hanQ : a n ∈ R n := rung_mem_A_end (hR n)
  have hf₁an : G.Adj f₁ (a n) := by rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hx₂K : IsAttachment G F (prismVerts R') (a n) :=
    ⟨(hPV _).mpr (Or.inr (Or.inr hanQ)), f₁, hfF f₁ hf₁mem, hf₁an.symm⟩
  have hx₂notR0 : a n ∉ R 0 := rung_disj hH hn0 (hR n) (hR 0) (a n) hanQ
  obtain ⟨g, g₁, gm, hg, hgF, hcaseAB⟩ :=
    exists_path_of_interior_attachment G hG hK4 a' b' R' (prismVerts R') F
      (rungs_formPrism hH hR'rung) rfl hFout hFconn hmaj x₁ (a n) hx₁K
      (by rw [hR'0]; exact hx₁int) hx₂K (by rw [hR'0]; exact hx₂notR0)
  have hg₁f : g₁ ∈ f := by have := hgF g₁ (mem_of_head?_eq_some hg.2.1); rwa [hFf] at this
  rcases hcaseAB with ⟨hAg1, hAg2, hAgy, honly'⟩ | ⟨hBg1, hBg2, _, _⟩
  · exact adj_and_only_of_vary_rung_A_form hH hF hR hR'rung hg hfF hgF hA hg₁f hm0 hn0 hmn hQ
      hR'0 ha'0 ha'1 ha'2 hαa' hana' hPV hAg1 hAg2 hAgy honly'
  · exfalso
    have hg₁bn : G.Adj g₁ (b n) := by rcases hbnb' with h | h <;> rw [h] <;> assumption
    exact not_B_form_of_vary_rung hH hR hA hg₁f hm0 hn0 hmn hg₁bn

/-! ### The rung of the enlarged strip -/

/-- Gluing `f` to the suffix of `R 0` starting at the last neighbour of `fₙ` gives a rung of the
enlarged strip `0` containing `f`. -/
private theorem new_rung_of_attachmentAForm (hH : IsHyperprism G A B C)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i))
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn)
    (hfout : ∀ z ∈ f, z ∉ hyperVerts A B C)
    (hA : AttachmentAForm G a R f f₁ fn) :
    ∃ q : List V,
      IsRungOfHyperprism G (fun k : Fin 3 => if k = 0 then A k ∪ {f₁} else A k) B
        (fun k : Fin 3 => if k = 0 then C k ∪ {z : V | z ∈ f ∧ z ≠ f₁} else C k) 0 q ∧
      ∀ z ∈ f, z ∈ q := by
  obtain ⟨-, -, ⟨y0, hy0R, hy0ne, hfny0⟩, honly⟩ := hA
  have hP : IsRungFrom G A B C 0 (R 0) (a 0) (b 0) := hR 0
  have ⟨_, hb0B, hPpath, hPint⟩ := hP
  have ⟨hPlist, hPhead, hPlast?⟩ := hPpath
  have hPnd : (R 0).Nodup := hPlist.2.1
  have hPpos : 0 < (R 0).length := path_length_pos hPlist
  have hP0 : (R 0)[0]'hPpos = a 0 := getElem_zero_of_head? hPhead hPpos
  have hjlt : (R 0).length - 1 < (R 0).length := by omega
  have hPlast : (R 0)[(R 0).length - 1]'hjlt = b 0 := getElem_last_of_getLast? hPlast? hPpos
  obtain ⟨j0, hj0lt, hj0y⟩ := List.mem_iff_getElem.mp hy0R
  have hj0pos : 0 < j0 := by
    rcases Nat.eq_zero_or_pos j0 with rfl | h
    · exact absurd (hj0y ▸ hP0) hy0ne
    · exact h
  have hQj0 : G.Adj fn ((R 0).getD j0 (a 0)) := by
    rw [List.getD_eq_getElem _ _ hj0lt, hj0y]; exact hfny0
  obtain ⟨i0, hi0lt, hi0adj, hi0max⟩ :=
    exists_greatest (Q := fun k => G.Adj fn ((R 0).getD k (a 0))) (R 0).length ⟨j0, hj0lt, hQj0⟩
  have hi0pos : 0 < i0 := lt_of_lt_of_le hj0pos (hi0max j0 hj0lt hQj0)
  have hu : G.Adj fn ((R 0)[i0]'hi0lt) := by
    rw [← List.getD_eq_getElem _ (a 0) hi0lt]; exact hi0adj
  have hij : i0 ≤ (R 0).length - 1 := by omega
  let S := ((R 0).drop i0).take ((R 0).length - 1 - i0 + 1)
  have hSpath : IsPathFrom G S ((R 0)[i0]'hi0lt) ((R 0)[(R 0).length - 1]'hjlt) :=
    ⟨isPathList_take (isPathList_drop hPlist hi0lt) (by omega),
      head?_slice (R 0) hij hjlt, getLast?_slice (R 0) hij hjlt⟩
  have hSmemP : ∀ w ∈ S, w ∈ R 0 := by
    intro w hw
    obtain ⟨k, hk, -, -, hkw⟩ := (mem_slice_iff (R 0) hij hjlt).mp hw
    exact hkw ▸ List.getElem_mem hk
  have hdisj : ∀ x ∈ f, x ∉ S := fun x hx hxS =>
    hfout x hx (rung_subset_hyperVerts hP x (hSmemP x hxS))
  have hcross : ∀ x ∈ f, ∀ w ∈ S, (G.Adj x w ↔ (x = fn ∧ w = (R 0)[i0]'hi0lt)) := by
    intro x hx w hw
    constructor
    · intro hadj
      obtain ⟨k, hk, hk1, -, hkw⟩ := (mem_slice_iff (R 0) hij hjlt).mp hw
      have hwP : w ∈ prismVerts R := mem_prismVerts.mpr (Or.inl (hSmemP w hw))
      have hwne : w ≠ a 0 := fun h => by
        have h1 : (R 0)[k]'hk = (R 0)[0]'hPpos := by rw [hkw, h, hP0]
        have := (List.Nodup.getElem_inj_iff hPnd).mp h1
        omega
      rcases honly x hx w hwP hwne hadj with ⟨-, hw1⟩ | ⟨hxn, -⟩
      · exfalso
        rcases hw1 with h | h
        · exact rung_disj hH (by decide : (1 : Fin 3) ≠ 0) (hR 1) (hR 0) (a 1)
            (rung_mem_A_end (hR 1)) (h ▸ hSmemP w hw)
        · exact rung_disj hH (by decide : (2 : Fin 3) ≠ 0) (hR 2) (hR 0) (a 2)
            (rung_mem_A_end (hR 2)) (h ▸ hSmemP w hw)
      · refine ⟨hxn, ?_⟩
        have hkle : k ≤ i0 := hi0max k hk (by
          rw [List.getD_eq_getElem _ _ hk, hkw]; exact hxn ▸ hadj)
        rw [← hkw]
        exact getElem_idx_eq (R 0) (le_antisymm hkle hk1) hk hi0lt
    · rintro ⟨rfl, rfl⟩
      exact hu
  have hq : IsPathFrom G (f ++ S) f₁ (b 0) := by
    have h := glue_path hf hSpath hdisj hcross
    rwa [hPlast] at h
  have hA0 : (fun k : Fin 3 => if k = 0 then A k ∪ {f₁} else A k) 0 = A 0 ∪ {f₁} := by
    simp only [↓reduceIte]
  have hC0 : (fun k : Fin 3 => if k = 0 then C k ∪ {z : V | z ∈ f ∧ z ≠ f₁} else C k) 0
      = C 0 ∪ {z : V | z ∈ f ∧ z ≠ f₁} := by simp only [↓reduceIte]
  refine ⟨_, ⟨f₁, b 0, ?_, hb0B, hq, ?_⟩, fun z hz => List.mem_append_left _ hz⟩
  · rw [hA0]; exact Or.inr rfl
  · intro w hw
    rw [hC0]
    obtain ⟨hwq, hwf₁, hwb0⟩ := (mem_interior_iff_of_pathFrom hq).mp hw
    rcases List.mem_append.mp hwq with h | h
    · exact Or.inr ⟨h, hwf₁⟩
    · refine Or.inl (hPint w ?_)
      obtain ⟨k, hk, hk1, -, hkw⟩ := (mem_slice_iff (R 0) hij hjlt).mp h
      have hkne : k ≠ (R 0).length - 1 := fun hc =>
        hwb0 (hkw ▸ (getElem_idx_eq (R 0) hc hk hjlt).trans hPlast)
      rw [← hkw]
      exact getElem_mem_interior hPlist hk (by omega) (by omega)

/-! ### Path extension from an `A`-form attachment -/

/-- Let `G` be Berge with no nondegenerate appearance of `K₄` and no balanced skew partition, and
let `F` be a minimal connected set with nonlocal attachments, one of them inside the rung `R 0`. If
a path `f` in `F` attaches to the prism of rungs `R` as in `AttachmentAForm`, then there are a path
`p` and a vertex `u ∈ p` satisfying the hypotheses of `biggerHyperprism_of_path_extension`. -/
theorem exists_path_extension_of_attachmentAForm [Finite V] {F : Set V}
    (hG : IsBerge G) (hK4 : NoNondegenerateK4Appearance G)
    (hNoBalanced : ¬ AdmitsBalancedSkewPartition G)
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i : Fin 3, IsRungFrom G A B C i (R i) (a i) (b i))
    {x₁ : V} (hx₁F : ∃ w ∈ F, G.Adj x₁ w) (hx₁int : x₁ ∈ interior (R 0))
    {f : List V} {f₁ fn : V} (hf : IsPathFrom G f f₁ fn) (hfF : ∀ v ∈ f, v ∈ F)
    (hA : AttachmentAForm G a R f f₁ fn) :
    ∃ (p : List V) (u : V),
      u ∈ p ∧ p.Nodup ∧
      (∀ z ∈ p, z ∉ hyperVerts A B C) ∧
      (∀ (k : Fin 3), k ≠ 0 → ∀ α ∈ A k, G.Adj u α) ∧
      (∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
        ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y → z = u ∧ y ∈ A k) ∧
      (let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
       let C' := fun k : Fin 3 =>
         if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
       ∃ q : List V, IsRungOfHyperprism G A' B C' 0 q ∧ ∀ z ∈ p, z ∈ q) := by
  have ⟨⟨_, hFdisj, _⟩, _⟩ := hF
  have ⟨hflist, hfhead, hflast⟩ := hf
  obtain ⟨hAa1, hAa2, ⟨y0, hy0R, hy0ne, hfny0⟩, -⟩ := id hA
  have hf₁mem : f₁ ∈ f := mem_of_head?_eq_some hfhead
  have hfnmem : fn ∈ f := mem_of_getLast?_eq_some hflast
  have hout : ∀ z ∈ f, z ∉ hyperVerts A B C := fun z hz => hFdisj (hfF z hz)
  have hFf : F = {v : V | v ∈ f} :=
    eq_setOf_mem_of_attachment hH hF hflist hfF (m := 1) (n := 2) (by decide)
      (hR 1).1 (hR 2).1 hf₁mem hf₁mem hAa1.symm hAa2.symm (hR 0) hy0R hy0ne hfnmem hfny0.symm
  refine ⟨f, f₁, hf₁mem, hflist.2.1, hout, ?_, ?_, ?_⟩
  · intro k hk α hα
    obtain ⟨n, hn0, hkn⟩ := other_index hk
    obtain ⟨Q, β, hQ⟩ := exists_rung_from_A hH k hα
    exact (vary_rung hG hK4 hNoBalanced hH hF hR hx₁F hx₁int hf hfF hFf hA hk hn0 hkn hQ).1
  · intro z hz k hk y hy hadj
    obtain ⟨n, hn0, hkn⟩ := other_index hk
    obtain ⟨Q, α, β, hQ, hyQ⟩ := exists_isRungFrom_mem hH k hy
    obtain ⟨h3, h4⟩ :=
      (vary_rung hG hK4 hNoBalanced hH hF hR hx₁F hx₁int hf hfF hFf hA hk hn0 hkn hQ).2
        z hz y hyQ hadj
    exact ⟨h3, by rw [h4]; exact hQ.1⟩
  · exact new_rung_of_attachmentAForm hH hR hf hout hA

end PaperLib.PerfectGraph
