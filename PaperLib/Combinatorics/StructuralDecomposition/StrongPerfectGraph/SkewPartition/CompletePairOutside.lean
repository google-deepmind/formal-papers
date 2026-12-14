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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.BalancedFromSkew
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The vertices outside a complete pair

Let `G` be in `F₆` with no balanced skew partition, and let `X` and `Y` be nonempty, disjoint and
complete to each other. If `X ∪ Y` contains every vertex, this file shows that `G` is complete, or
the complement of `G` has exactly two components and each has at most two vertices. Otherwise the
vertices outside `X ∪ Y` form a connected set, and if `X` has more than one vertex, every vertex of
`X` has a neighbour outside `X ∪ Y`. By the result that skew partitions can be made balanced, `G`
has no skew partition at all. Each part is proved by finding a skew partition if it failed.

## Main results

* `connectedSet_outside_complete_pair`: the two cases for a complete pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 15.2)
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Helper lemmas -/

/-- If no edge of `H` leaves `E` inside `D`, a walk of `H|D` starting in `E` stays in `E`. -/
private theorem walk_stays {V : Type*} {H : SimpleGraph V} {D E : Set V}
    (hclosed : ∀ a ∈ E, ∀ b ∈ D, H.Adj a b → b ∈ E)
    {x y : ↥D} (p : (H.induce D).Walk x y) (hx : (x : V) ∈ E) : (y : V) ∈ E := by
  revert hx
  induction p with
  | nil => exact fun h => h
  | @cons a b _ hab _ ih => exact fun ha => ih (hclosed _ ha _ b.2 hab)

/-- A subset of `S ∪ T` meeting both sides of a complete pair `(S, T)` is not anticonnected. -/
private theorem not_anticonnected_of_meets {V : Type*} {G : SimpleGraph V} {S T D : Set V}
    (hsub : D ⊆ S ∪ T) (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    {a b : V} (haD : a ∈ D) (haS : a ∈ S) (hbD : b ∈ D) (hbT : b ∈ T) :
    ¬ AnticonnectedSet G D := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨a, haD⟩ ⟨b, hbD⟩
  have hstay : ∀ u ∈ S, ∀ v ∈ D, Gᶜ.Adj u v → v ∈ S := by
    intro u hu v hv hadj
    rcases hsub hv with h | h
    · exact h
    · exact absurd (hc u hu v h) hadj.2
  exact G.irrefl (hc b (walk_stays hstay p haS) b hbT)

/-- Two distinct nonadjacent vertices do not form a connected set. -/
private theorem pair_not_connected {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) : ¬ ConnectedSet G ({x, y} : Set V) := by
  intro hconn
  have hx : x ∈ ({x, y} : Set V) := by simp
  have hy : y ∈ ({x, y} : Set V) := by simp
  obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  have hstay : ∀ a ∈ ({x} : Set V), ∀ b ∈ ({x, y} : Set V), G.Adj a b → b ∈ ({x} : Set V) := by
    intro a ha b hb hadj
    have ha' : a = x := ha
    have hxb : G.Adj x b := by rw [← ha']; exact hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with hb | hb
    · exact hb
    · exact absurd (by rw [← hb]; exact hxb) hnadj
  exact hxy (walk_stays hstay p (rfl : x ∈ ({x} : Set V))).symm

/-- Two distinct nonadjacent vertices do form an *anti*connected set. -/
private theorem anticonn_pair {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) : AnticonnectedSet G ({x, y} : Set V) := by
  have key : ∀ a b : ↥({x, y} : Set V), (a : V) = x → (b : V) = y →
      (Gᶜ.induce ({x, y} : Set V)).Reachable a b := by
    intro a b ha hb
    have hadj : Gᶜ.Adj (a : V) (b : V) :=
      ⟨by rw [ha, hb]; exact hxy, by rw [ha, hb]; exact hnadj⟩
    exact SimpleGraph.Adj.reachable hadj
  intro u v
  have hu : (u : V) = x ∨ (u : V) = y := u.2
  have hv : (v : V) = x ∨ (v : V) = y := v.2
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · have huv : u = v := Subtype.ext (hu.trans hv.symm)
    rw [huv]
  · exact key u v hu hv
  · exact (key v u hv hu).symm
  · have huv : u = v := Subtype.ext (hu.trans hv.symm)
    rw [huv]

/-- In a graph with no skew partition, the complement of a nonadjacent pair is anticonnected. -/
private theorem anticonn_compl_pair {V : Type*} {G : SimpleGraph V}
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) : AnticonnectedSet G (({x, y} : Set V)ᶜ) := by
  by_contra hcon
  exact hnoskew ⟨{x, y}, ({x, y} : Set V)ᶜ, Set.union_compl_self _, disjoint_compl_right,
    pair_not_connected hxy hnadj, hcon⟩

/-- When `(S, T)` partitions the vertices with `S` complete to `T` and `G` has no skew partition,
any nonadjacent pair in `S` exhausts `S`. -/
private theorem side_eq_pair {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hdisj : Disjoint S T) (hT : T.Nonempty)
    (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    S = ({x, y} : Set V) := by
  have hanti := anticonn_compl_pair hnoskew hxy hnadj
  have hsub : (({x, y} : Set V)ᶜ) ⊆ S ∪ T := by rw [hcov]; exact Set.subset_univ _
  obtain ⟨t, htT⟩ := hT
  have htmem : t ∈ (({x, y} : Set V)ᶜ) := by
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact (Set.disjoint_left.mp hdisj hx) htT
    · exact (Set.disjoint_left.mp hdisj hy) htT
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hznot
    exact not_anticonnected_of_meets (S := S) (T := T) hsub hc hznot hz htmem htT hanti
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy

/-- An anticonnected side `S` of a complete bipartition `(S, T)` of all vertices is an
anticomponent of the whole graph. -/
private theorem isAnticomponent_side {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    (hS : S.Nonempty) (hSanti : AnticonnectedSet G S) :
    IsAnticomponent G Set.univ S := by
  refine ⟨Set.subset_univ _, hSanti, ?_⟩
  intro D hSD _ hDconn
  by_contra hne
  obtain ⟨s, hsS⟩ := hS
  obtain ⟨d, hdD, hdS⟩ : ∃ d ∈ D, d ∉ S := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm h hSD)
  have hdmem : d ∈ S ∪ T := by rw [hcov]; exact Set.mem_univ d
  have hdT : d ∈ T := by
    rcases hdmem with h | h
    · exact absurd h hdS
    · exact h
  have hsub : D ⊆ S ∪ T := by rw [hcov]; exact Set.subset_univ _
  exact not_anticonnected_of_meets (S := S) (T := T) hsub hc (hSD hsS) hsS hdD hdT hDconn

/-- A nontrivial anticonnected set contains a nonadjacent pair. -/
private theorem exists_nonadj_of_anticonn {V : Type*} {G : SimpleGraph V} {T : Set V}
    (hanti : AnticonnectedSet G T) (hnsub : ¬ T.Subsingleton) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hcon
  push Not at hcon
  apply hnsub
  intro a haT b hbT
  obtain ⟨p⟩ := hanti ⟨a, haT⟩ ⟨b, hbT⟩
  have hstay : ∀ u ∈ ({a} : Set V), ∀ v ∈ T, Gᶜ.Adj u v → v ∈ ({a} : Set V) := by
    intro u hu v hv hadj
    have hu' : u = a := hu
    exact absurd (hcon u (by rw [hu']; exact haT) v hv hadj.1) hadj.2
  exact (walk_stays hstay p (rfl : a ∈ ({a} : Set V))).symm

/-- When `(S, T)` is a complete bipartition of all vertices in a graph without skew partitions and
`S` contains a nonadjacent pair, `G` has exactly two anticomponents, each of size at most two. -/
private theorem bullet_one {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hcov : S ∪ T = Set.univ) (hdisj : Disjoint S T)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hc : ∀ s ∈ S, ∀ t ∈ T, G.Adj s t)
    (hnoskew : ¬ AdmitsSkewPartition G) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧
        IsAnticomponent G Set.univ B₁ ∧ IsAnticomponent G Set.univ B₂ ∧
        ∀ B : Set V, IsAnticomponent G Set.univ B → B = B₁ ∨ B = B₂) ∧
      (∀ B : Set V, IsAnticomponent G Set.univ B → B.ncard ≤ 2) := by
  -- the swapped data, used for the "similarly" half of the argument
  have hcov' : T ∪ S = Set.univ := by rw [Set.union_comm]; exact hcov
  have hc' : ∀ t ∈ T, ∀ s ∈ S, G.Adj t s := fun t ht s hs => (hc s hs t ht).symm
  -- so the side is exactly `{x, y}`
  have hSeq : S = ({x, y} : Set V) := side_eq_pair hcov hdisj hT hc hnoskew hx hy hxy hnadj
  have hTeq : T = (({x, y} : Set V))ᶜ := by
    rw [← hSeq]
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz hzS
      exact (Set.disjoint_left.mp hdisj hzS) hz
    · intro z hz
      have hzmem : z ∈ S ∪ T := by rw [hcov]; exact Set.mem_univ z
      rcases hzmem with h | h
      · exact absurd h hz
      · exact h
  have hSanti : AnticonnectedSet G S := by rw [hSeq]; exact anticonn_pair hxy hnadj
  have hTanti : AnticonnectedSet G T := by
    rw [hTeq]; exact anticonn_compl_pair hnoskew hxy hnadj
  have hSac : IsAnticomponent G Set.univ S := isAnticomponent_side hcov hc hS hSanti
  have hTac : IsAnticomponent G Set.univ T := isAnticomponent_side hcov' hc' hT hTanti
  -- every anticomponent is `S` or `T`
  have hall : ∀ B : Set V, IsAnticomponent G Set.univ B → B = S ∨ B = T := by
    intro B hB
    have hBanti : AnticonnectedSet G B := hB.2.1
    have hBsub : B ⊆ S ∪ T := by rw [hcov]; exact Set.subset_univ _
    by_cases hmeetT : ∃ b ∈ B, b ∈ T
    · right
      obtain ⟨b, hbB, hbT⟩ := hmeetT
      have hBT : B ⊆ T := by
        intro z hz
        rcases hBsub hz with h | h
        · exact absurd hBanti (not_anticonnected_of_meets (S := S) (T := T) hBsub hc hz h hbB hbT)
        · exact h
      exact (hB.2.2 T hBT (Set.subset_univ _) hTanti).symm
    · left
      push Not at hmeetT
      have hBS : B ⊆ S := by
        intro z hz
        rcases hBsub hz with h | h
        · exact h
        · exact absurd h (hmeetT z hz)
      exact (hB.2.2 S hBS (Set.subset_univ _) hSanti).symm
  -- `S` and `T` are distinct
  obtain ⟨s₀, hs₀⟩ := hS
  have hST : S ≠ T := by
    intro h
    exact (Set.disjoint_left.mp hdisj hs₀) (h ▸ hs₀)
  -- cardinalities: `|S| = 2` and, "similarly", `|T| ≤ 2`
  have hScard : S.ncard ≤ 2 := by rw [hSeq, Set.ncard_pair hxy]
  have hTcard : T.ncard ≤ 2 := by
    by_cases hsub : T.Subsingleton
    · rcases hsub.eq_empty_or_singleton with h | ⟨t, h⟩ <;> rw [h] <;> simp
    · obtain ⟨a, haT, b, hbT, hab, hnab⟩ := exists_nonadj_of_anticonn hTanti hsub
      have : T = ({a, b} : Set V) :=
        side_eq_pair hcov' hdisj.symm ⟨s₀, hs₀⟩ hc' hnoskew haT hbT hab hnab
      rw [this, Set.ncard_pair hab]
  refine ⟨⟨S, T, hST, hSac, hTac, hall⟩, ?_⟩
  intro B hB
  rcases hall B hB with h | h
  · rw [h]; exact hScard
  · rw [h]; exact hTcard

/-- In a graph without skew partitions, if `(X, Y)` is a complete pair not covering all vertices
and `X` is nontrivial, then every vertex of `X` has a neighbour outside `X ∪ Y`. -/
private theorem exists_adj_outside_of_nontrivial {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (hY : Y.Nonempty) (hXY : Disjoint X Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) (hnoskew : ¬ AdmitsSkewPartition G)
    (hFne : ((X ∪ Y)ᶜ).Nonempty) (hXnt : X.Nontrivial) :
    ∀ x ∈ X, ∃ z ∈ (X ∪ Y)ᶜ, G.Adj x z := by
  obtain ⟨y₀, hy₀⟩ := hY
  intro x hxX
  by_contra hcon
  push Not at hcon
  obtain ⟨x', hx'X, hx'ne⟩ := hXnt.exists_ne x
  have hBsub : ((X \ {x}) ∪ Y) ⊆ X ∪ Y := fun _ hz =>
    hz.elim (fun h => Set.mem_union_left _ h.1) (fun h => Set.mem_union_right _ h)
  have hBnotanti : ¬ AnticonnectedSet G ((X \ {x}) ∪ Y) :=
    not_anticonnected_of_meets (S := X) (T := Y) hBsub hc
      (Set.mem_union_left _ ⟨hx'X, hx'ne⟩) hx'X (Set.mem_union_right _ hy₀) hy₀
  have hAdesc : ∀ b : V, b ∈ (((X \ {x}) ∪ Y)ᶜ) → b = x ∨ b ∈ (X ∪ Y)ᶜ := by
    intro b hb
    by_cases hbX : b ∈ X
    · left; by_contra hbne; exact hb (Set.mem_union_left _ ⟨hbX, hbne⟩)
    · right; intro hbXY; exact hbXY.elim hbX (fun h => hb (Set.mem_union_right _ h))
  have hxA : x ∈ (((X \ {x}) ∪ Y)ᶜ) := fun hmem =>
    hmem.elim (fun h => h.2 rfl) (fun h => Set.disjoint_left.mp hXY hxX h)
  obtain ⟨w, hw⟩ := hFne
  have hwA : w ∈ (((X \ {x}) ∪ Y)ᶜ) := fun hmem => hw (hBsub hmem)
  have hwx : w ≠ x := fun h => hw (Set.mem_union_left _ (h ▸ hxX))
  have hAnotconn : ¬ ConnectedSet G ((((X \ {x}) ∪ Y))ᶜ) := by
    intro hconn
    obtain ⟨p⟩ := hconn ⟨x, hxA⟩ ⟨w, hwA⟩
    have hstay : ∀ a ∈ ({x} : Set V), ∀ b ∈ (((X \ {x}) ∪ Y)ᶜ), G.Adj a b →
        b ∈ ({x} : Set V) := by
      intro a ha b hb hadj
      have ha' : a = x := ha
      have hxb : G.Adj x b := by rw [← ha']; exact hadj
      rcases hAdesc b hb with h | h
      · exact h
      · exact absurd hxb (hcon b h)
    exact hwx (walk_stays hstay p (rfl : x ∈ ({x} : Set V)))
  exact hnoskew ⟨(((X \ {x}) ∪ Y))ᶜ, (X \ {x}) ∪ Y, Set.compl_union_self _,
    disjoint_compl_left, hAnotconn, hBnotanti⟩

variable {V : Type*}
/-- Let `G` be in `F₆` with no balanced skew partition, and let `X, Y` be nonempty, disjoint and
complete to each other. If `X ∪ Y` contains every vertex, then `G` is complete, or the complement of
`G` has exactly two components and each has at most two vertices. Otherwise the set outside `X ∪ Y`
is connected, and if `X` has at least two vertices, every vertex of `X` has a neighbour outside `X ∪
Y`. This is statement 15.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem connectedSet_outside_complete_pair [Finite V] (G : SimpleGraph V) (hG : InF6 G)
    (hno : ¬ AdmitsBalancedSkewPartition G)
    (X Y : Set V) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y)
    (hcomplete : G.IsCompleteBetween X Y) :
    (X ∪ Y = Set.univ →
      ((∀ u v : V, u ≠ v → G.Adj u v) ∨
        ((∃ B₁ B₂ : Set V, B₁ ≠ B₂ ∧
            IsAnticomponent G Set.univ B₁ ∧ IsAnticomponent G Set.univ B₂ ∧
            ∀ B : Set V, IsAnticomponent G Set.univ B → B = B₁ ∨ B = B₂) ∧
          (∀ B : Set V, IsAnticomponent G Set.univ B → B.ncard ≤ 2)))) ∧
    (X ∪ Y ≠ Set.univ →
      (ConnectedSet G ((X ∪ Y)ᶜ) ∧
        (X.Nontrivial → ∀ x ∈ X, ∃ z ∈ (X ∪ Y)ᶜ, G.Adj x z))) := by
  classical
  have hnoskew : ¬ AdmitsSkewPartition G :=
    fun h => hno (admitsBalancedSkewPartition_of_admitsSkewPartition G hG h)
  have hc : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := hcomplete
  have hc' : ∀ y ∈ Y, ∀ x ∈ X, G.Adj y x := fun y hy x hx => (hc x hx y hy).symm
  constructor
  · intro hunion
    by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
    · exact Or.inl hcomp
    right
    push Not at hcomp
    obtain ⟨u, v, huv, hnadj⟩ := hcomp
    have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w => by rw [← Set.mem_union, hunion]; trivial
    have hunion' : Y ∪ X = Set.univ := by rw [Set.union_comm]; exact hunion
    rcases hmem u with huX | huY <;> rcases hmem v with hvX | hvY
    · exact bullet_one hunion hXY hX hY hc hnoskew huX hvX huv hnadj
    · exact absurd (hc u huX v hvY) hnadj
    · exact absurd (hc' u huY v hvX) hnadj
    · exact bullet_one hunion' hXY.symm hY hX hc' hnoskew huY hvY huv hnadj
  · intro hne
    have hFne : ((X ∪ Y)ᶜ).Nonempty := Set.nonempty_compl.mpr hne
    obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨y₀, hy₀⟩ := hY
    have hXYnotanti : ¬ AnticonnectedSet G (X ∪ Y) :=
      not_anticonnected_of_meets (S := X) (T := Y) Set.Subset.rfl hc
        (Set.mem_union_left _ hx₀) hx₀ (Set.mem_union_right _ hy₀) hy₀
    refine ⟨?_, exists_adj_outside_of_nontrivial ⟨y₀, hy₀⟩ hXY hc hnoskew hFne⟩
    by_contra hncon
    exact hnoskew ⟨(X ∪ Y)ᶜ, X ∪ Y, Set.compl_union_self _, disjoint_compl_left, hncon, hXYnotanti⟩

end PaperLib.PerfectGraph
