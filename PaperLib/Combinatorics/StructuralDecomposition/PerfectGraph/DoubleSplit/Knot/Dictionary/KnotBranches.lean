/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.FlatComponents
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The flat edges of a knot with short antipaths

Let `(P₁, P₂, Q₁, Q₂)` be a knot whose antipaths have length one, with vertex set `K`. Then the
subgraph induced on `K` is the line graph of a subdivision of `K₄`. Its triangles are `{x₁, x₂,
a₁}`, `{x₁, y₂, a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`, and its other edges are the edges of `P₁`
and `P₂`. An edge is flat if it lies in no triangle. This file shows that the flat edges are exactly
the edges of `P₁` and `P₂`. So the flat components are the vertex sets of `P₁` and `P₂` and the four
single vertices of the antipaths.

## Main results

* `knot_flat_branches`: the flat edges are the edges of the two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- An induced path contains no triangle. -/
private theorem path_no_triangle {F : SimpleGraph V} {p : List V}
    (hp : IsPathList F p) {a b c : V} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) : False := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have h1 := (path_adj_iff hp hi hj).mp hab
  have h2 := (path_adj_iff hp hj hk).mp hbc
  have h3 := (path_adj_iff hp hk hi).mp hca
  omega

/-- If every edge of an induced path in `K` is flat in `G[K]`, then all vertices of the path lie
in one flat component of `G[K]`. -/
private theorem reflTransGen_flatAdj_of_path {G : SimpleGraph V} {K : Set V} {P : List V}
    (hP : IsPathList G P) (hPK : ∀ v ∈ P, v ∈ K)
    (hflat : ∀ u v : ↥K, (u : V) ∈ P → (v : V) ∈ P → G.Adj (u : V) (v : V) →
      FlatAdj (G.induce K) u v) :
    ∀ u v : ↥K, (u : V) ∈ P → (v : V) ∈ P →
      Relation.ReflTransGen (FlatAdj (G.induce K)) u v := by
  have hidx : ∀ (i : ℕ) (hi : i < P.length), (P[i]'hi) ∈ K :=
    fun i hi => hPK _ (List.getElem_mem hi)
  have hup : ∀ (j i : ℕ) (hi : i < P.length) (hj : j < P.length), i ≤ j →
      Relation.ReflTransGen (FlatAdj (G.induce K))
        ⟨P[i]'hi, hidx i hi⟩ ⟨P[j]'hj, hidx j hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro i hi _ hij
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro i hi hj hij
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · have hk : k < P.length := by omega
        refine Relation.ReflTransGen.tail (ih i hi hk (Nat.lt_succ_iff.mp h)) ?_
        refine hflat ⟨P[k]'hk, hidx k hk⟩ ⟨P[k + 1]'hj, hidx (k + 1) hj⟩
          (List.getElem_mem hk) (List.getElem_mem hj) ?_
        exact (path_adj_iff hP hk hj).mpr (Or.inl rfl)
      · obtain rfl : i = k + 1 := by omega
        exact Relation.ReflTransGen.refl
  have hsymm : Std.Symm (FlatAdj (G.induce K)) := ⟨fun _ _ h => flatAdj_symm h⟩
  intro u v hu hv
  obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv
  have hu' : u = ⟨P[i]'hi, hidx i hi⟩ := Subtype.ext hiu.symm
  have hv' : v = ⟨P[j]'hj, hidx j hj⟩ := Subtype.ext hjv.symm
  rw [hu', hv']
  rcases le_total i j with h | h
  · exact hup j i hi hj h
  · exact Relation.ReflTransGen.stdSymm.symm _ _ (hup i j hj hi h)

/-- An edge of a path of a knot with short antipaths is flat in the induced subgraph on `K`. -/
private theorem flatAdj_of_mem_path {G : SimpleGraph V} {P P' : List V} {a b x₁ y₁ x₂ y₂ : V}
    {K : Set V} (hP : IsPathList G P) (hanti : ∀ {u w : V}, u ∈ P → w ∈ P' → ¬ G.Adj u w)
    (hkind : ∀ t ∈ K, t ∈ P ∨ t ∈ P' ∨ t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂)
    (hpx : ∀ t ∈ P, ∀ q : V, (q = x₁ ∨ q = x₂) → G.Adj t q → t = a)
    (hpy : ∀ t ∈ P, ∀ q : V, (q = y₁ ∨ q = y₂) → G.Adj t q → t = b) :
    ∀ u v : ↥K, (u : V) ∈ P → (v : V) ∈ P → G.Adj (u : V) (v : V) →
      FlatAdj (G.induce K) u v := by
  intro u v hu hv huv
  refine ⟨huv, ?_⟩
  rintro ⟨c, hc1, hc2⟩
  have hc1' : G.Adj (u : V) (c : V) := hc1
  have hc2' : G.Adj (v : V) (c : V) := hc2
  rcases hkind (c : V) c.2 with hc | hc | rfl | rfl | rfl | rfl
  · exact path_no_triangle hP hu hv hc huv hc2' hc1'.symm
  · exact hanti hu hc hc1'
  · exact huv.ne ((hpx _ hu _ (Or.inl rfl) hc1').trans (hpx _ hv _ (Or.inl rfl) hc2').symm)
  · exact huv.ne ((hpy _ hu _ (Or.inl rfl) hc1').trans (hpy _ hv _ (Or.inl rfl) hc2').symm)
  · exact huv.ne ((hpx _ hu _ (Or.inr rfl) hc1').trans (hpx _ hv _ (Or.inr rfl) hc2').symm)
  · exact huv.ne ((hpy _ hu _ (Or.inr rfl) hc1').trans (hpy _ hv _ (Or.inr rfl) hc2').symm)

/-- Two ends of a length-one antipath are not adjacent in `G`. -/
private theorem not_adj_of_antipath_eq_pair {G : SimpleGraph V} {Q : List V} {x y : V}
    (hQ : IsAntipathFrom G Q x y) (hQeq : Q = [x, y]) : ¬ G.Adj x y := by
  have hQ' : IsPathList Gᶜ [x, y] := hQeq ▸ hQ.1
  have hadj : Gᶜ.Adj x y :=
    (path_adj_iff hQ' (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
  exact hadj.2

/-- Every edge in `K` with at least one end in `{x₁, y₁, x₂, y₂}` lies in a triangle of `K`. -/
private theorem exists_common_neighbour_of_adj_antipath_end {G : SimpleGraph V}
    {P₁ P₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K : Set V}
    (hK : ∀ z : V, z ∈ P₁ ∨ z ∈ P₂ ∨ z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂ → z ∈ K)
    (ha₁ : a₁ ∈ P₁) (hb₁ : b₁ ∈ P₁) (ha₂ : a₂ ∈ P₂) (hb₂ : b₂ ∈ P₂)
    (ex₁x₂ : G.Adj x₁ x₂) (ex₁y₂ : G.Adj x₁ y₂) (ey₁x₂ : G.Adj y₁ x₂) (ey₁y₂ : G.Adj y₁ y₂)
    (ea₁x₁ : G.Adj a₁ x₁) (ea₁x₂ : G.Adj a₁ x₂) (eb₁y₁ : G.Adj b₁ y₁) (eb₁y₂ : G.Adj b₁ y₂)
    (ea₂x₁ : G.Adj a₂ x₁) (ea₂y₂ : G.Adj a₂ y₂) (eb₂y₁ : G.Adj b₂ y₁) (eb₂x₂ : G.Adj b₂ x₂)
    (hnQ₁ : ¬ G.Adj x₁ y₁) (hnQ₂ : ¬ G.Adj x₂ y₂)
    (p1x : ∀ t ∈ P₁, ∀ q : V, (q = x₁ ∨ q = x₂) → G.Adj t q → t = a₁)
    (p1y : ∀ t ∈ P₁, ∀ q : V, (q = y₁ ∨ q = y₂) → G.Adj t q → t = b₁)
    (p2a : ∀ t ∈ P₂, ∀ q : V, (q = x₁ ∨ q = y₂) → G.Adj t q → t = a₂)
    (p2b : ∀ t ∈ P₂, ∀ q : V, (q = y₁ ∨ q = x₂) → G.Adj t q → t = b₂)
    (u v : V) (hu : (u ∈ P₁ ∨ u ∈ P₂) ∨ (u = x₁ ∨ u = y₁ ∨ u = x₂ ∨ u = y₂))
    (hv : v = x₁ ∨ v = y₁ ∨ v = x₂ ∨ v = y₂) (huv : G.Adj u v) :
    ∃ c ∈ K, G.Adj u c ∧ G.Adj v c := by
  rcases hu with (hu | hu) | (rfl | rfl | rfl | rfl)
  · rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨x₂, hK _ (by tauto), (p1x u hu _ (Or.inl rfl) huv) ▸ ea₁x₂, ex₁x₂⟩
    · exact ⟨y₂, hK _ (by tauto), (p1y u hu _ (Or.inl rfl) huv) ▸ eb₁y₂, ey₁y₂⟩
    · exact ⟨x₁, hK _ (by tauto), (p1x u hu _ (Or.inr rfl) huv) ▸ ea₁x₁, ex₁x₂.symm⟩
    · exact ⟨y₁, hK _ (by tauto), (p1y u hu _ (Or.inr rfl) huv) ▸ eb₁y₁, ey₁y₂.symm⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨y₂, hK _ (by tauto), (p2a u hu _ (Or.inl rfl) huv) ▸ ea₂y₂, ex₁y₂⟩
    · exact ⟨x₂, hK _ (by tauto), (p2b u hu _ (Or.inl rfl) huv) ▸ eb₂x₂, ey₁x₂⟩
    · exact ⟨y₁, hK _ (by tauto), (p2b u hu _ (Or.inr rfl) huv) ▸ eb₂y₁, ey₁x₂.symm⟩
    · exact ⟨x₁, hK _ (by tauto), (p2a u hu _ (Or.inr rfl) huv) ▸ ea₂x₁, ex₁y₂.symm⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv.ne
    · exact absurd huv hnQ₁
    · exact ⟨a₁, hK _ (Or.inl ha₁), ea₁x₁.symm, ea₁x₂.symm⟩
    · exact ⟨a₂, hK _ (Or.inr (Or.inl ha₂)), ea₂x₁.symm, ea₂y₂.symm⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact absurd huv.symm hnQ₁
    · exact absurd rfl huv.ne
    · exact ⟨b₂, hK _ (Or.inr (Or.inl hb₂)), eb₂y₁.symm, eb₂x₂.symm⟩
    · exact ⟨b₁, hK _ (Or.inl hb₁), eb₁y₁.symm, eb₁y₂.symm⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨a₁, hK _ (Or.inl ha₁), ea₁x₂.symm, ea₁x₁.symm⟩
    · exact ⟨b₂, hK _ (Or.inr (Or.inl hb₂)), eb₂x₂.symm, eb₂y₁.symm⟩
    · exact absurd rfl huv.ne
    · exact absurd huv hnQ₂
  · rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨a₂, hK _ (Or.inr (Or.inl ha₂)), ea₂y₂.symm, ea₂x₁.symm⟩
    · exact ⟨b₁, hK _ (Or.inl hb₁), eb₁y₂.symm, eb₁y₁.symm⟩
    · exact absurd huv.symm hnQ₂
    · exact absurd rfl huv.ne

/-- Let the knot have antipaths of length one, and let `K` be its vertex set. In the subgraph
induced on `K`, any two vertices of `P₁` are joined by a chain of flat edges, and so are any two
vertices of `P₂`. Every flat edge has both ends in `P₁` or both ends in `P₂`. -/
theorem knot_flat_branches (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁len : pathLength Q₁ = 1) (hQ₂len : pathLength Q₂ = 1) :
    (∀ u v : ↥K, (u : V) ∈ P₁ → (v : V) ∈ P₁ →
        Relation.ReflTransGen (FlatAdj (G.induce K)) u v) ∧
    (∀ u v : ↥K, (u : V) ∈ P₂ → (v : V) ∈ P₂ →
        Relation.ReflTransGen (FlatAdj (G.induce K)) u v) ∧
    (∀ u v : ↥K, FlatAdj (G.induce K) u v →
        ((u : V) ∈ P₁ ∧ (v : V) ∈ P₁) ∨ ((u : V) ∈ P₂ ∧ (v : V) ∈ P₂)) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hanti, hcomp, hE11, hE12, hE21, hE22, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hQ₁eq : Q₁ = [x₁, y₁] := anti_eq_pair_of_length_one hQ₁ hQ₁len
  have hQ₂eq : Q₂ = [x₂, y₂] := anti_eq_pair_of_length_one hQ₂ hQ₂len
  have ha₁ : a₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).1
  have hb₁ : b₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).2
  have ha₂ : a₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).1
  have hb₂ : b₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).2
  have hx₁ : x₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hy₁ : y₁ ∈ Q₁ := by rw [hQ₁eq]; simp
  have hx₂ : x₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hy₂ : y₂ ∈ Q₂ := by rw [hQ₂eq]; simp
  have hx₁y₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ (by omega)
  have hx₂y₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ (by omega)
  have memK : ∀ z : V, z ∈ P₁ ∨ z ∈ P₂ ∨ z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂ → z ∈ K := by
    intro z hz; rw [hK]
    simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto
  have kind : ∀ t ∈ K, t ∈ P₁ ∨ t ∈ P₂ ∨ t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂ := by
    intro t ht; rw [hK] at ht
    simp only [Set.mem_union, Set.mem_ofPred_eq, hQ₁eq, hQ₂eq, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    tauto
  have p1x : ∀ t ∈ P₁, ∀ q : V, (q = x₁ ∨ q = x₂) → G.Adj t q → t = a₁ := by
    rintro t ht q (rfl | rfl) hadj
    · exact ((hE11 t ht q (by simp)).1 hadj).elim And.left fun h => absurd h.2 hx₁y₁
    · exact ((hE12 t ht q (by simp)).1 hadj).elim And.left fun h => absurd h.2 hx₂y₂
  have p1y : ∀ t ∈ P₁, ∀ q : V, (q = y₁ ∨ q = y₂) → G.Adj t q → t = b₁ := by
    rintro t ht q (rfl | rfl) hadj
    · exact ((hE11 t ht q (by simp)).1 hadj).elim (fun h => absurd h.2.symm hx₁y₁) And.left
    · exact ((hE12 t ht q (by simp)).1 hadj).elim (fun h => absurd h.2.symm hx₂y₂) And.left
  have p2a : ∀ t ∈ P₂, ∀ q : V, (q = x₁ ∨ q = y₂) → G.Adj t q → t = a₂ := by
    rintro t ht q (rfl | rfl) hadj
    · exact ((hE21 t ht q (by simp)).1 hadj).elim And.left fun h => absurd h.2 hx₁y₁
    · exact ((hE22 t ht q (by simp)).1 hadj).elim And.left fun h => absurd h.2 hx₂y₂.symm
  have p2b : ∀ t ∈ P₂, ∀ q : V, (q = y₁ ∨ q = x₂) → G.Adj t q → t = b₂ := by
    rintro t ht q (rfl | rfl) hadj
    · exact ((hE21 t ht q (by simp)).1 hadj).elim (fun h => absurd h.2.symm hx₁y₁) And.left
    · exact ((hE22 t ht q (by simp)).1 hadj).elim (fun h => absurd h.2 hx₂y₂) And.left
  have htri := exists_common_neighbour_of_adj_antipath_end memK ha₁ hb₁ ha₂ hb₂
    (hcomp hx₁ hx₂) (hcomp hx₁ hy₂) (hcomp hy₁ hx₂) (hcomp hy₁ hy₂)
    ((hE11 a₁ ha₁ x₁ (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
    ((hE12 a₁ ha₁ x₂ (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
    ((hE11 b₁ hb₁ y₁ (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
    ((hE12 b₁ hb₁ y₂ (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
    ((hE21 a₂ ha₂ x₁ (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
    ((hE22 a₂ ha₂ y₂ (by simp)).2 (Or.inl ⟨rfl, rfl⟩))
    ((hE21 b₂ hb₂ y₁ (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
    ((hE22 b₂ hb₂ x₂ (by simp)).2 (Or.inr ⟨rfl, rfl⟩))
    (not_adj_of_antipath_eq_pair hQ₁ hQ₁eq) (not_adj_of_antipath_eq_pair hQ₂ hQ₂eq)
    p1x p1y p2a p2b
  refine ⟨reflTransGen_flatAdj_of_path hP₁.1 (fun _ hv => memK _ (Or.inl hv))
      (flatAdj_of_mem_path hP₁.1 (fun hu hv => hanti hu hv) kind p1x p1y),
    reflTransGen_flatAdj_of_path hP₂.1 (fun _ hv => memK _ (Or.inr (Or.inl hv)))
      (flatAdj_of_mem_path hP₂.1 (fun hu hv h => hanti hv hu h.symm)
        (fun t ht => by rcases kind t ht with h | h | h | h | h | h <;> tauto) p2a p2b),
    fun u v hf => ?_⟩
  have hkind2 : ∀ t ∈ K, (t ∈ P₁ ∨ t ∈ P₂) ∨ (t = x₁ ∨ t = y₁ ∨ t = x₂ ∨ t = y₂) := fun t ht => by
    rcases kind t ht with h | h | h | h | h | h <;> tauto
  rcases hkind2 _ u.2 with hu | hu <;> rcases hkind2 _ v.2 with hv | hv
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · exact absurd hf.1 (hanti hu hv)
    · exact absurd hf.1.symm (hanti hv hu)
    · exact Or.inr ⟨hu, hv⟩
  · obtain ⟨c, hcK, h1, h2⟩ := htri _ _ (Or.inl hu) hv hf.1; exact (hf.2 ⟨⟨c, hcK⟩, h1, h2⟩).elim
  · obtain ⟨c, hcK, h1, h2⟩ := htri _ _ (Or.inl hv) hu hf.1.symm
    exact (hf.2 ⟨⟨c, hcK⟩, h2, h1⟩).elim
  · obtain ⟨c, hcK, h1, h2⟩ := htri _ _ (Or.inr hu) hv hf.1; exact (hf.2 ⟨⟨c, hcK⟩, h1, h2⟩).elim

end PaperLib.PerfectGraph
