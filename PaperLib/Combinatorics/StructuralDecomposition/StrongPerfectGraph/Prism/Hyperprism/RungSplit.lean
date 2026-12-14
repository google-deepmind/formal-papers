/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import Mathlib.Tactic.TypeStar

/-!
# Splitting the strips of a hyperprism

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Suppose `P i ⊆ Aᵢ` and `Q i ⊆ Bᵢ` are such that every `i`-rung runs from `P i` to `Q i` or from `A i
\ P i` to `B i \ Q i`. This file splits each `Cᵢ` into the interiors of the two kinds of rung. The
two halves of each strip are disjoint and have no edges between them.

## Main definitions

* `IsRungSplit`: a split of every strip compatible with all rungs
* `primeRungInteriors`: the interiors of the rungs from `P i` to `Q i`
* `otherRungInteriors`: the interiors of the other rungs

## Main results

* `C_eq_primeRungInteriors_union`: `Cᵢ` splits in two
* `no_edge_prime_dprime`: no edges between the halves

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C P Q : Fin 3 → Set V}

/-- `P i ⊆ Aᵢ`, `Q i ⊆ Bᵢ`, and every `i`-rung runs from `P i` to `Q i` or from `A i \ P i` to `B i
\ Q i`. -/
structure IsRungSplit (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V) : Prop where
  P_subset_A : ∀ m : Fin 3, P m ⊆ A m
  Q_subset_B : ∀ m : Fin 3, Q m ⊆ B m
  dich : ∀ (m : Fin 3) (p : List V) (a b : V), IsRungFrom G A B C m p a b →
      (a ∈ P m ∧ b ∈ Q m) ∨ (a ∉ P m ∧ b ∉ Q m)

/-- The union of the interiors of the `m`-rungs from `P m` to `Q m`. -/
@[expose] def primeRungInteriors (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V) (m : Fin 3) :
    Set V :=
  {v | ∃ (p : List V) (a b : V),
    IsRungFrom G A B C m p a b ∧ a ∈ P m ∧ b ∈ Q m ∧ v ∈ interior p}

/-- The union of the interiors of the `m`-rungs from `A m \ P m` to `B m \ Q m`. -/
@[expose] def otherRungInteriors (G : SimpleGraph V) (A B C P Q : Fin 3 → Set V) (m : Fin 3) :
    Set V :=
  {v | ∃ (p : List V) (a b : V),
    IsRungFrom G A B C m p a b ∧ a ∉ P m ∧ b ∉ Q m ∧ v ∈ interior p}

/-- Every vertex of `P m` is the `A`-end of an `m`-rung ending in `Q m`. -/
theorem exists_rung_prime_of_mem_P (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {m : Fin 3} {a : V} (ha : a ∈ P m) :
    ∃ (p : List V) (b : V), IsRungFrom G A B C m p a b ∧ b ∈ Q m := by
  obtain ⟨p, b, hp⟩ := exists_rung_from_A hH m (hs.P_subset_A m ha)
  rcases hs.dich m p a b hp with ⟨-, hb⟩ | ⟨hcon, -⟩
  · exact ⟨p, b, hp, hb⟩
  · exact absurd ha hcon

/-- Every vertex of `Q m` is the `B`-end of an `m`-rung starting in `P m`. -/
theorem exists_rung_prime_of_mem_Q (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    {m : Fin 3} {b : V} (hb : b ∈ Q m) :
    ∃ (p : List V) (a : V), IsRungFrom G A B C m p a b ∧ a ∈ P m := by
  obtain ⟨p, a, hp⟩ := exists_rung_from_B hH m (hs.Q_subset_B m hb)
  rcases hs.dich m p a b hp with ⟨ha, -⟩ | ⟨-, hcon⟩
  · exact ⟨p, a, hp, ha⟩
  · exact absurd hb hcon

/-- Every vertex of `A m \ P m` is the `A`-end of an `m`-rung ending outside `Q m`. -/
theorem exists_rung_dprime_of_notMem_P (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) {m : Fin 3} {a : V} (ha : a ∈ A m) (ha' : a ∉ P m) :
    ∃ (p : List V) (b : V), IsRungFrom G A B C m p a b ∧ b ∉ Q m := by
  obtain ⟨p, b, hp⟩ := exists_rung_from_A hH m ha
  rcases hs.dich m p a b hp with ⟨hcon, -⟩ | ⟨-, hb⟩
  · exact absurd hcon ha'
  · exact ⟨p, b, hp, hb⟩

/-- Every vertex of `B m \ Q m` is the `B`-end of an `m`-rung starting outside `P m`. -/
theorem exists_rung_dprime_of_notMem_Q (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) {m : Fin 3} {b : V} (hb : b ∈ B m) (hb' : b ∉ Q m) :
    ∃ (p : List V) (a : V), IsRungFrom G A B C m p a b ∧ a ∉ P m := by
  obtain ⟨p, a, hp⟩ := exists_rung_from_B hH m hb
  rcases hs.dich m p a b hp with ⟨-, hcon⟩ | ⟨ha, -⟩
  · exact absurd hcon hb'
  · exact ⟨p, a, hp, ha⟩

/-- The interiors of the primed rungs lie in `C m`. -/
theorem primeRungInteriors_subset (m : Fin 3) : primeRungInteriors G A B C P Q m ⊆ C m := by
  rintro v ⟨_, _, _, ⟨-, -, -, hC⟩, -, -, hv⟩
  exact hC v hv

/-- The interiors of the double primed rungs lie in `C m`. -/
theorem otherRungInteriors_subset (m : Fin 3) : otherRungInteriors G A B C P Q m ⊆ C m := by
  rintro v ⟨_, _, _, ⟨-, -, -, hC⟩, -, -, hv⟩
  exact hC v hv

/-- `C m` is the union of the interiors of the primed and the double primed rungs. -/
theorem C_eq_primeRungInteriors_union (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) (m : Fin 3) :
    C m = primeRungInteriors G A B C P Q m ∪ otherRungInteriors G A B C P Q m := by
  ext v
  constructor
  · intro hv
    obtain ⟨p, a, b, hp, hvp⟩ := (mem_C_iff_exists_rung hH m).mp hv
    rcases hs.dich m p a b hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨p, a, b, hp, ha, hb, hvp⟩
    · exact Or.inr ⟨p, a, b, hp, ha, hb, hvp⟩
  · rintro (h | h)
    · exact primeRungInteriors_subset m h
    · exact otherRungInteriors_subset m h

/-- The interiors of the primed and the double primed rungs are disjoint, since a common vertex
would give a rung from `P m` to `B m \ Q m`. -/
theorem disjoint_primeRungInteriors_otherRungInteriors (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) (m : Fin 3) :
    Disjoint (primeRungInteriors G A B C P Q m) (otherRungInteriors G A B C P Q m) := by
  rw [Set.disjoint_left]
  rintro v ⟨p, a, b, hp, ha, hb, hvp⟩ ⟨p', a', b', hp', ha', hb', hvp'⟩
  obtain ⟨r, hr⟩ := exists_rung_splice hH hp hp' hvp hvp'
  rcases hs.dich m r a b' hr with ⟨-, hcon⟩ | ⟨hcon, -⟩
  · exact hb' hcon
  · exact hcon ha

/-- There are no edges between `P m ∪ primeRungInteriors G A B C P Q m` and
`otherRungInteriors G A B C P Q m ∪ (B m \ Q m)`. -/
theorem no_edge_prime_dprime (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    (m : Fin 3) {x y : V} (hx : x ∈ P m ∪ primeRungInteriors G A B C P Q m)
    (hy : y ∈ otherRungInteriors G A B C P Q m ∪ (B m \ Q m)) : ¬ G.Adj x y := by
  intro hadj
  -- a primed rung whose `dropLast` contains `x`
  obtain ⟨p, a, b, hp, ha, hb, hxp⟩ :
      ∃ (p : List V) (a b : V), IsRungFrom G A B C m p a b ∧ a ∈ P m ∧ b ∈ Q m ∧
        x ∈ p.dropLast := by
    rcases hx with hx | hx
    · obtain ⟨p, b, hp, hb⟩ := exists_rung_prime_of_mem_P hH hs hx
      exact ⟨p, x, b, hp, hx, hb, mem_dropLast_A_end hH hp⟩
    · obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hx
      exact ⟨p, a, b, hp, ha, hb, mem_dropLast_of_mem_interior hp hxp⟩
  -- a double-primed rung whose `tail` contains `y`
  obtain ⟨p', a', b', hp', ha', hb', hyp⟩ :
      ∃ (p' : List V) (a' b' : V), IsRungFrom G A B C m p' a' b' ∧ a' ∉ P m ∧ b' ∉ Q m ∧
        y ∈ p'.tail := by
    rcases hy with hy | hy
    · obtain ⟨p', a', b', hp', ha', hb', hyp⟩ := hy
      exact ⟨p', a', b', hp', ha', hb', mem_tail_of_mem_interior hp' hyp⟩
    · obtain ⟨p', a', hp', ha'⟩ := exists_rung_dprime_of_notMem_Q hH hs hy.1 hy.2
      exact ⟨p', a', y, hp', ha', hy.2, mem_tail_B_end hH hp'⟩
  obtain ⟨r, hr⟩ := exists_rung_join hH hp hp' (Or.inr ⟨x, hxp, y, hyp, hadj⟩)
  rcases hs.dich m r a b' hr with ⟨-, hcon⟩ | ⟨hcon, -⟩
  · exact hb' hcon
  · exact hcon ha

/-- There are no edges between `(A m \ P m) ∪ otherRungInteriors G A B C P Q m` and
`primeRungInteriors G A B C P Q m ∪ Q m`. -/
theorem no_edge_dprime_prime (hH : IsHyperprism G A B C) (hs : IsRungSplit G A B C P Q)
    (m : Fin 3) {x y : V} (hx : x ∈ (A m \ P m) ∪ otherRungInteriors G A B C P Q m)
    (hy : y ∈ primeRungInteriors G A B C P Q m ∪ Q m) : ¬ G.Adj x y := by
  intro hadj
  obtain ⟨p, a, b, hp, ha, hb, hxp⟩ :
      ∃ (p : List V) (a b : V), IsRungFrom G A B C m p a b ∧ a ∉ P m ∧ b ∉ Q m ∧
        x ∈ p.dropLast := by
    rcases hx with hx | hx
    · obtain ⟨p, b, hp, hb⟩ := exists_rung_dprime_of_notMem_P hH hs hx.1 hx.2
      exact ⟨p, x, b, hp, hx.2, hb, mem_dropLast_A_end hH hp⟩
    · obtain ⟨p, a, b, hp, ha, hb, hxp⟩ := hx
      exact ⟨p, a, b, hp, ha, hb, mem_dropLast_of_mem_interior hp hxp⟩
  obtain ⟨p', a', b', hp', ha', hb', hyp⟩ :
      ∃ (p' : List V) (a' b' : V), IsRungFrom G A B C m p' a' b' ∧ a' ∈ P m ∧ b' ∈ Q m ∧
        y ∈ p'.tail := by
    rcases hy with hy | hy
    · obtain ⟨p', a', b', hp', ha', hb', hyp⟩ := hy
      exact ⟨p', a', b', hp', ha', hb', mem_tail_of_mem_interior hp' hyp⟩
    · obtain ⟨p', a', hp', ha'⟩ := exists_rung_prime_of_mem_Q hH hs hy
      exact ⟨p', a', y, hp', ha', hy, mem_tail_B_end hH hp'⟩
  obtain ⟨r, hr⟩ := exists_rung_join hH hp hp' (Or.inr ⟨x, hxp, y, hyp, hadj⟩)
  rcases hs.dich m r a b' hr with ⟨hcon, -⟩ | ⟨-, hcon⟩
  · exact ha hcon
  · exact hcon hb'

/-- The interior of any rung of a Berge hyperprism is nonempty, since every rung has even length at
least two. -/
private theorem interior_ne_nil_of_rung (hG : IsBerge G) (hH : IsHyperprism G A B C) {m : Fin 3}
    {p : List V} {a b : V} (hp : IsRungFrom G A B C m p a b) :
    ∃ v, v ∈ interior p := by
  have ⟨_, _, hpath, _⟩ := hp
  have hev : Even (pathLength p) := rung_even hG hH hp
  have h1 : 1 ≤ pathLength p := rung_one_le_pathLength hH hp
  have h2 : 2 ≤ pathLength p := by
    rcases hev with ⟨c, hc⟩
    omega
  have hlen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hpath.1
  have h3 : 3 ≤ p.length := by omega
  have hne := interior_ne_nil hpath.1 h3
  exact List.exists_mem_of_ne_nil _ hne

/-- If `P m` is nonempty, then both `Q m` and `primeRungInteriors G A B C P Q m` are nonempty. -/
theorem nonempty_of_P_nonempty (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) {m : Fin 3} (h : (P m).Nonempty) :
    (Q m).Nonempty ∧ (primeRungInteriors G A B C P Q m).Nonempty := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨p, b, hp, hb⟩ := exists_rung_prime_of_mem_P hH hs ha
  obtain ⟨v, hv⟩ := interior_ne_nil_of_rung hG hH hp
  exact ⟨⟨b, hb⟩, ⟨v, p, a, b, hp, ha, hb, hv⟩⟩

/-- If `A m \ P m` is nonempty, then both `B m \ Q m` and `otherRungInteriors G A B C P Q m` are
nonempty. -/
theorem nonempty_of_notP_nonempty (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (hs : IsRungSplit G A B C P Q) {m : Fin 3} (h : (A m \ P m).Nonempty) :
    (B m \ Q m).Nonempty ∧ (otherRungInteriors G A B C P Q m).Nonempty := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨p, b, hp, hb⟩ := exists_rung_dprime_of_notMem_P hH hs ha.1 ha.2
  obtain ⟨v, hv⟩ := interior_ne_nil_of_rung hG hH hp
  exact ⟨⟨b, hp.2.1, hb⟩, ⟨v, p, a, b, hp, ha.2, hb, hv⟩⟩

end PaperLib.PerfectGraph
