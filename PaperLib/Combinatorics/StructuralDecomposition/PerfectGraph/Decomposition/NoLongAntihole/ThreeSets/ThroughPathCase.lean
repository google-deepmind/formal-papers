/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.Shapes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleArc
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.NoLongAntihole.OddPathCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.NoLongAntihole.ThreeSets.UniqueEndsParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HoleCompleteEdgeCount
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Three complete sets and a through-path

Let `G` be in `F₁₁`, and let `X₁, X₂, X₃` be disjoint, nonempty, anticonnected sets that are
pairwise complete. Let `F` avoid them, with no vertex of `F` complete to two of them. Suppose a path
`P` in `F` joins the unique `X₁`-complete vertex of `F` to the unique `X₂`-complete vertex and
contains an `X₃`-complete vertex. This file shows that this cannot happen. The path has an even
number of vertices, so the subpath between its first and last `X₃`-complete vertices has odd length,
and by the result on odd paths with complete ends one of its edges `p_k p_{k+1}` is `X₃`-complete.
The antipaths between `p_k` and `p_{k+1}` with interior in `X₁` and in `X₂` have length two, so some
`xᵢ ∈ Xᵢ` is nonadjacent to both. A path around them closes into a hole of length at least six with
an `X₃`-complete edge and a further `X₃`-complete vertex. This contradicts the parity result for
complete edges of a hole and the definition of `F₁₁`.

## Main results

* `false_of_throughPath`: a through-path cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ## Small list utilities -/

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

private theorem mem_take_iff {W : Type*} (l : List W) (m : ℕ) (z : W) :
    z ∈ l.take m ↔ ∃ (c : ℕ) (hc : c < l.length), c < m ∧ l[c]'hc = z := by
  constructor
  · intro h
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem h
    rw [List.length_take] at hc
    exact ⟨c, by omega, by omega, by rw [← hcz]; simp⟩
  · rintro ⟨c, hc, hcm, hcz⟩
    refine List.mem_iff_getElem.mpr ⟨c, by rw [List.length_take]; omega, ?_⟩
    rw [← hcz]; simp

private theorem mem_drop_iff {W : Type*} (l : List W) (m : ℕ) (z : W) :
    z ∈ l.drop m ↔ ∃ (c : ℕ) (hc : c < l.length), m ≤ c ∧ l[c]'hc = z := by
  constructor
  · intro h
    obtain ⟨c, hc, hcz⟩ := List.getElem_of_mem h
    rw [List.length_drop] at hc
    refine ⟨m + c, by omega, by omega, ?_⟩
    rw [← hcz]; simp
  · rintro ⟨c, hc, hcm, hcz⟩
    refine List.mem_iff_getElem.mpr ⟨c - m, by rw [List.length_drop]; omega, ?_⟩
    rw [← hcz, List.getElem_drop]
    exact gidx l (by omega) (by omega) hc

/-- Every vertex of a path is one of its two ends or an interior vertex. -/
private theorem path_mem_dec {K : SimpleGraph V} {p : List V} {u v : V} {W : Set V}
    (hp : IsPathFrom K p u v) (hint : ∀ z ∈ interior p, z ∈ W) :
    ∀ x ∈ p, x = u ∨ x = v ∨ x ∈ W := by
  intro x hx
  obtain ⟨c, hc, hcx⟩ := List.getElem_of_mem hx
  have hpos : 0 < p.length := by omega
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · exact Or.inl (by rw [← hcx]; exact getElem_zero_of_head? hp.2.1 hpos)
  · by_cases hcl : c + 1 = p.length
    · refine Or.inr (Or.inl ?_)
      rw [← hcx, gidx p (show c = p.length - 1 by omega) hc (by omega)]
      exact getElem_last_of_getLast? hp.2.2 hpos
    · exact Or.inr (Or.inr (by
        rw [← hcx]
        exact hint _ (getElem_mem_interior hp.1 hc hc0 (by omega))))

/-! ## Two antipaths that close into an antihole both have length two -/

/-- Characterises cross-edges in `Gᶜ` between an antipath `A` (interior in `Y`) and the interior of
a reversed antipath `B.reverse` (interior in `Z`) sharing adjacent ends `s, t`. -/
private lemma antipath_pair_cross_adj {G : SimpleGraph V} {Y Z : Set V}
    (hYZc : G.IsCompleteBetween Y Z) {s t : V} (hst : G.Adj s t)
    (hsY : s ∉ Y) (htY : t ∉ Y) {A B : List V}
    (hAdec : ∀ x ∈ A, x = s ∨ x = t ∨ x ∈ Y)
    (hBrev : IsPathFrom Gᶜ B.reverse t s) (hBr3 : 3 ≤ B.reverse.length)
    (hEZ : ∀ z ∈ interior B.reverse, z ∈ Z) :
    ∀ x ∈ A, ∀ y ∈ interior B.reverse,
      (Gᶜ.Adj x y ↔ (x = t ∧ y = B.reverse[1]'(by omega)) ∨
        (x = s ∧ y = B.reverse[B.reverse.length - 2]'(by omega))) := by
  have hBrnd : B.reverse.Nodup := path_nodup hBrev.isPathList
  have hBr0 : B.reverse[0]'(by omega) = t := getElem_zero_of_head? hBrev.head?_eq (by omega)
  have hBrl : B.reverse[B.reverse.length - 1]'(by omega) = s :=
    getElem_last_of_getLast? hBrev.getLast?_eq (by omega)
  intro x hx y hy
  obtain ⟨e, he, he1, he2, hey⟩ := exists_getElem_of_mem_interior hBrev.isPathList hy
  have eq1 : (B.reverse[e]'he = B.reverse[1]'(by omega)) ↔ e = 1 := hBrnd.getElem_inj_iff
  have eq2 : (B.reverse[e]'he = B.reverse[B.reverse.length - 2]'(by omega)) ↔
      e = B.reverse.length - 2 := hBrnd.getElem_inj_iff
  rcases hAdec x hx with rfl | rfl | h
  · rw [← hey, eq1, eq2]
    have hadj := path_adj_iff hBrev.isPathList
      (show B.reverse.length - 1 < B.reverse.length by omega) he
    rw [hBrl] at hadj; rw [hadj]
    exact ⟨fun _ => Or.inr ⟨rfl, by omega⟩,
      fun h' => h'.elim (fun ⟨hh, _⟩ => absurd hh hst.ne) (by omega)⟩
  · rw [← hey, eq1, eq2]
    have hadj := path_adj_iff hBrev.isPathList (show (0 : ℕ) < B.reverse.length by omega) he
    rw [hBr0] at hadj; rw [hadj]
    exact ⟨fun _ => Or.inl ⟨rfl, by omega⟩,
      fun h' => h'.elim (by omega) (fun ⟨hh, _⟩ => absurd hh.symm hst.ne)⟩
  · refine iff_of_false ?_ ?_
    · rw [SimpleGraph.compl_adj]; push Not; intro _; exact hYZc h (hEZ y hy)
    · rintro (⟨hh, -⟩ | ⟨hh, -⟩)
      · exact htY (hh ▸ h)
      · exact hsY (hh ▸ h)

/-- Stated asymmetrically (it produces the vertex of `Y`); apply it twice, once with `(Y,Z)` and
once with `(Z,Y)`. -/
private theorem antipath_pair [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (Y Z : Set V) (hYZ : Disjoint Y Z)
    (hYa : AnticonnectedSet G Y) (hZa : AnticonnectedSet G Z) (hYZc : G.IsCompleteBetween Y Z)
    (s t : V) (hst : G.Adj s t)
    (hsY : s ∉ Y) (htY : t ∉ Y) (hsZ : s ∉ Z) (htZ : t ∉ Z)
    (hsY' : ∃ y ∈ Y, ¬ G.Adj s y) (htY' : ∃ y ∈ Y, ¬ G.Adj t y)
    (hsZ' : ∃ z ∈ Z, ¬ G.Adj s z) (htZ' : ∃ z ∈ Z, ¬ G.Adj t z) :
    ∃ y ∈ Y, ¬ G.Adj s y ∧ ¬ G.Adj t y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, hA, hAint⟩ := exists_antipath_interior_in hYa hsY htY hsY' htY'
  obtain ⟨B, hB, hBint⟩ := exists_antipath_interior_in hZa hsZ htZ hsZ' htZ'
  have hA' : IsPathFrom Gᶜ A s t := hA
  have hB' : IsPathFrom Gᶜ B s t := hB
  have hnadj : ¬ Gᶜ.Adj s t := by rw [SimpleGraph.compl_adj]; push Not; intro _; exact hst
  have hA3 : 3 ≤ A.length := three_le_length_of_not_adj hA' hst.ne hnadj
  have hB3 : 3 ≤ B.length := three_le_length_of_not_adj hB' hst.ne hnadj
  have hBrev : IsPathFrom Gᶜ B.reverse t s := isPathFrom_reverse hB'
  have hBrevlen : B.reverse.length = B.length := List.length_reverse
  have hBr3 : 3 ≤ B.reverse.length := by omega
  have hE := isPathFrom_interior hBrev.isPathList hBr3
  have hEZ : ∀ z ∈ interior B.reverse, z ∈ Z := fun z hz => hBint z (mem_interior_reverse.mp hz)
  have hElen : (interior B.reverse).length = B.length - 2 := by rw [length_interior]; omega
  have hAdec : ∀ x ∈ A, x = s ∨ x = t ∨ x ∈ Y := path_mem_dec hA' hAint
  have hdisj : ∀ x ∈ A, x ∉ interior B.reverse := fun x hx hxE => by
    rcases hAdec x hx with h | h | h
    · exact hsZ (h ▸ hEZ x hxE)
    · exact htZ (h ▸ hEZ x hxE)
    · exact (Set.disjoint_left.mp hYZ h) (hEZ x hxE)
  have hcross := antipath_pair_cross_adj hYZc hst hsY htY hAdec hBrev hBr3 hEZ
  have h4 := antihole_length_of_inF11 hG _ (glue_hole hA' hE hdisj hcross (by omega))
  simp only [holeLength, List.length_append, hElen] at h4
  have hA3' : A.length = 3 := by omega
  have hy : (A[1]'(by omega)) ∈ Y :=
    hAint _ (getElem_mem_interior hA'.isPathList (by omega) le_rfl (by omega))
  have hA0 : A[0]'(by omega) = s := getElem_zero_of_head? hA'.head?_eq (by omega)
  have hA2 : A[2]'(by omega) = t := by
    have := getElem_last_of_getLast? hA'.getLast?_eq (show 0 < A.length by omega)
    rwa [gidx A (show A.length - 1 = 2 by omega) (by omega) (by omega)] at this
  refine ⟨A[1]'(by omega), hy, ?_, ?_⟩
  · have hadj := path_adj_succ hA'.isPathList (show 0 + 1 < A.length by omega)
    rw [hA0, SimpleGraph.compl_adj] at hadj; exact hadj.2
  · have hadj := path_adj_succ hA'.isPathList (show 1 + 1 < A.length by omega)
    have h12 : A[1 + 1]'(by omega) = A[2]'(by omega) := gidx A (by omega) (by omega) (by omega)
    rw [h12, hA2, SimpleGraph.compl_adj] at hadj; exact fun hcon => hadj.2 hcon.symm

/-! ## A second `Y`-complete edge, which contradicts the result on complete edges of holes -/

private theorem second_yEdge [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {Y : Set V} (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hCY : ∀ w ∈ C, w ∉ Y)
    {c₁ c₂ c₃ : V} (h1 : c₁ ∈ C) (h2 : c₂ ∈ C) (h3 : c₃ ∈ C)
    (hd12 : c₁ ≠ c₂) (hd13 : c₁ ≠ c₃) (hd23 : c₂ ≠ c₃)
    (hy1 : VertexComplete G c₁ Y) (hy2 : VertexComplete G c₂ Y) (hy3 : VertexComplete G c₃ Y)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ yEdges G Y C) :
    ∃ e ∈ yEdges G Y C, e ≠ e₀ := by
  classical
  have := Fintype.ofFinite V
  have h23 := (completeEdge_parity G hBerge Y hY C
      hCY).2 hC
  rcases h23 with heven | ⟨α, β, hset, -, -⟩
  · have heven' : Even (yEdges G Y C).ncard := heven
    have hpos : 0 < (yEdges G Y C).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e₀, he₀⟩
    have h1lt : 1 < (yEdges G Y C).ncard := by
      rw [Nat.even_iff] at heven'; omega
    exact Set.exists_ne_of_one_lt_ncard h1lt e₀
  · exfalso
    have m1 : c₁ ∈ ({α, β} : Set V) := by rw [← hset]; exact ⟨h1, hy1⟩
    have m2 : c₂ ∈ ({α, β} : Set V) := by rw [← hset]; exact ⟨h2, hy2⟩
    have m3 : c₃ ∈ ({α, β} : Set V) := by rw [← hset]; exact ⟨h3, hy3⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
    rcases m1 with q1 | q1 <;> rcases m2 with q2 | q2 <;> rcases m3 with q3 | q3 <;>
      simp_all

/-- The `F₁₀` clause of `InF11`, in the shape a caller with three *listed* consecutive
vertices can use: no vertex of `Y` may be adjacent to three consecutive vertices of a hole of
length `≥ 6`, so a hole cannot carry three consecutive `Y`-complete vertices. -/
private theorem three_consecutive_absurd [Finite V] {G : SimpleGraph V}
    (hG : InF11 G) {Y : Set V} (hYne : Y.Nonempty) {C : List V} (hC : IsHoleList G C)
    (hC6 : 6 ≤ holeLength C) {c₀ c₁ c₂ : V} (hpre : [c₀, c₁, c₂] <+: C)
    (h0 : VertexComplete G c₀ Y) (h1 : VertexComplete G c₁ Y) (h2 : VertexComplete G c₂ Y) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨y, hy⟩ := hYne
  exact noThreeConsecutive_of_inF11 hG C hC hC6
    ⟨y, c₀, c₁, c₂, ⟨0, by rw [List.rotate_zero]; exact hpre⟩,
      (h0 y hy).symm, (h1 y hy).symm, (h2 y hy).symm⟩

/-! ## The refutation -/

/-- A subpath slice `P[lo..hi]` whose endpoints are uniquely complete to disjoint anticonnected
mutually complete sets `Y, Z` has even length `hi - lo + 1`. -/
private theorem even_slice_of_unique_ends [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    {Y Z : Set V} (hYZ : Disjoint Y Z) (hYa : AnticonnectedSet G Y) (hZa : AnticonnectedSet G Z)
    (hYZc : G.IsCompleteBetween Y Z) {P : List V} (hP : IsPathList G P)
    {lo hi : ℕ} (hlo : lo < hi) (hhi : hi < P.length)
    (huY : ∀ z ∈ (P.drop lo).take (hi - lo + 1), VertexComplete G z Y ↔ z = P[lo]'(by omega))
    (huZ : ∀ z ∈ (P.drop lo).take (hi - lo + 1), VertexComplete G z Z ↔ z = P[hi]'hhi) :
    Even (hi - lo + 1) := by
  have hsl := isPathFrom_slice hP hlo hhi
  have hne := path_ne_of_ne_index hP (i := lo) (j := hi) (by omega) hhi (by omega)
  have := even_length_of_unique_ends G hG Y Z hYZ hYa hZa hYZc
    ((P.drop lo).take (hi - lo + 1)) (P[lo]'(by omega)) (P[hi]'hhi)
    hsl.isPathList hsl.head?_eq hsl.getLast?_eq hne huY huZ
  rwa [length_slice P (le_of_lt hlo) hhi] at this

/-- The main step of `false_of_throughPath`. Let `t₀` and `t₁` be the first and last positions of
`X k`-complete vertices on `P`. The parts of `P` before `t₀` and after `t₁` have an even number of
vertices, and so does `P`. So the part of `P` from `t₀` to `t₁` has odd length, and it has an edge
whose two ends are both `X k`-complete, by `exists_edgeComplete_of_odd_path`. -/
private theorem exists_consecutive_complete [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    {X : Fin 3 → Set V} (hXdisj : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (X l₁) (X l₂))
    (hXanti : ∀ l : Fin 3, AnticonnectedSet G (X l))
    (hXcomp : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → G.IsCompleteBetween (X l₁) (X l₂)) {i j k : Fin 3}
    {P : List V} {a b : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hP : IsPathFrom G P a b)
    (hwex : ∃ w ∈ P, VertexComplete G w (X k)) (hpos : 0 < P.length) (hP0 : P[0]'hpos = a)
    (hPl : P[P.length - 1]'(by omega) = b) (hab : a ≠ b) (hank : ¬ VertexComplete G a (X k))
    (hbnk : ¬ VertexComplete G b (X k)) (hPuI : ∀ z ∈ P, (VertexComplete G z (X i) ↔ z = a))
    (hPuJ : ∀ z ∈ P, (VertexComplete G z (X j) ↔ z = b)) :
    ∃ κ : ℕ, 1 ≤ κ ∧ κ + 3 ≤ P.length ∧ (∃ (h : κ < P.length), VertexComplete G (P[κ]'h) (X k)) ∧
      (∃ (h : κ + 1 < P.length), VertexComplete G (P[κ + 1]'h) (X k)) := by
  classical
  set Comp : ℕ → Prop := fun t => ∃ (h : t < P.length), VertexComplete G (P[t]'h) (X k)
  have hex : ∃ t, Comp t := by
    obtain ⟨w, hwP, hwk⟩ := hwex; obtain ⟨c, hc, hcw⟩ := List.getElem_of_mem hwP
    exact ⟨c, hc, by rw [hcw]; exact hwk⟩
  obtain ⟨ht₀lt, ht₀c⟩ : Comp (Nat.find hex) := Nat.find_spec hex
  set t₀ := Nat.find hex
  have ht₀min : ∀ m, Comp m → t₀ ≤ m := fun m hm => Nat.find_le hm
  have ht₁ : Comp (Nat.findGreatest Comp (P.length - 1)) := by
    obtain ⟨m, hm⟩ := hex; exact Nat.findGreatest_spec (m := m) (by obtain ⟨h, -⟩ := hm; omega) hm
  set t₁ := Nat.findGreatest Comp (P.length - 1)
  obtain ⟨ht₁lt, ht₁c⟩ := ht₁
  have ht₁max : ∀ m, t₁ < m → m ≤ P.length - 1 → ¬ Comp m := fun _ h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have ht₀pos : 0 < t₀ := by
    rcases Nat.eq_zero_or_pos t₀ with h | h
    · exact absurd (by rw [gidx P h ht₀lt hpos, hP0] at ht₀c; exact ht₀c) hank
    · exact h
  have ht₁lt' : t₁ < P.length - 1 := by
    rcases (show t₁ = P.length - 1 ∨ t₁ < P.length - 1 by
      have := Nat.findGreatest_le (P.length - 1) (P := Comp); omega) with h | h
    · exact absurd (by rw [← hPl, ← gidx P h (by omega) (by omega)]; exact ht₁c) hbnk
    · exact h
  have ht₀le : t₀ ≤ t₁ := ht₀min t₁ ⟨ht₁lt, ht₁c⟩
  have hEvenN : Even P.length := even_length_of_unique_ends G hG (X i) (X j) (hXdisj i j hij)
    (hXanti i) (hXanti j) (hXcomp i j hij) P a b hP.isPathList hP.head?_eq hP.getLast?_eq
    hab hPuI hPuJ
  have hEven₀ : Even (t₀ + 1) := by
    simpa [Nat.sub_zero] using even_slice_of_unique_ends hG (hXdisj i k hik) (hXanti i) (hXanti k)
      (hXcomp i k hik) hP.isPathList ht₀pos ht₀lt
      (fun z hz => by
        obtain ⟨c, hc, -, -, hcz⟩ := (mem_slice_iff P (by omega) ht₀lt).mp hz
        rw [hP0]; exact hPuI z (hcz ▸ List.getElem_mem hc))
      (fun z hz => by
        obtain ⟨c, hc, -, hct, hcz⟩ := (mem_slice_iff P (by omega) ht₀lt).mp hz
        exact ⟨fun hzk => by
          have := ht₀min c ⟨hc, by rw [hcz]; exact hzk⟩
          rw [← hcz]; exact gidx P (by omega) hc ht₀lt, fun hze => by rw [hze]; exact ht₀c⟩)
  have hEven₁ : Even (P.length - 1 - t₁ + 1) := even_slice_of_unique_ends hG
    (hXdisj k j (Ne.symm hjk)) (hXanti k) (hXanti j) (hXcomp k j (Ne.symm hjk))
    hP.isPathList (by omega) (by omega)
    (fun z hz => by
      obtain ⟨c, hc, hct, -, hcz⟩ := (mem_slice_iff P (by omega) (by omega)).mp hz
      exact ⟨fun hzk => by
        have hle : c ≤ t₁ := by_contra fun hcon => ht₁max c (by omega) (by omega)
          ⟨hc, by rw [hcz]; exact hzk⟩
        rw [← hcz]; exact gidx P (by omega) hc ht₁lt, fun hze => by rw [hze]; exact ht₁c⟩)
    (fun z hz => by
      obtain ⟨c, hc, -, -, hcz⟩ := (mem_slice_iff P (by omega) (by omega)).mp hz
      rw [hPl]; exact hPuJ z (hcz ▸ List.getElem_mem hc))
  have hparity : t₀ % 2 = 1 ∧ t₁ % 2 = 0 := by rw [Nat.even_iff] at hEvenN hEven₀ hEven₁; omega
  have ht₀lt₁ : t₀ < t₁ := by omega
  have hslK := isPathFrom_slice hP.isPathList ht₀lt₁ ht₁lt
  have hoddK : Odd (pathLength ((P.drop t₀).take (t₁ - t₀ + 1))) := by
    rw [pathLength.eq_1, length_slice P (le_of_lt ht₀lt₁) ht₁lt, Nat.odd_iff]; omega
  obtain ⟨α, hαm, β, hβm, hEC⟩ :=
    exists_edgeComplete_of_odd_path G hG _ _ _ hslK hoddK (X k) (hXanti k) ht₀c ht₁c
  obtain ⟨sα, hsα, hsα1, hsα2, hsαe⟩ := (mem_slice_iff P (le_of_lt ht₀lt₁) ht₁lt).mp hαm
  obtain ⟨sβ, hsβ, hsβ1, hsβ2, hsβe⟩ := (mem_slice_iff P (le_of_lt ht₀lt₁) ht₁lt).mp hβm
  rcases (path_adj_iff hP.isPathList hsα hsβ).mp (by rw [hsαe, hsβe]; exact hEC.1) with h | h
  · exact ⟨sα, by omega, by omega, ⟨hsα, by rw [hsαe]; exact hEC.2.1⟩,
      ⟨by omega, by rw [gidx P h (by omega) hsβ, hsβe]; exact hEC.2.2⟩⟩
  · exact ⟨sβ, by omega, by omega, ⟨hsβ, by rw [hsβe]; exact hEC.2.2⟩,
      ⟨by omega, by rw [gidx P h (by omega) hsα, hsαe]; exact hEC.2.1⟩⟩

/-- Builds the rerouted hole `P[κ] :: P[κ + 1] :: R`, its reverse, and the unique neighbours of
`P[κ]` and `P[κ + 1]` on `R`. -/
private theorem reroute_hole_data {G : SimpleGraph V} (hBerge : IsBerge G)
    {P R : List V} {a b x₁ x₂ : V} (hP : IsPathFrom G P a b) (hnd : P.Nodup)
    {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ2 : κ + 3 ≤ P.length) (hκlt : κ < P.length)
    (hκ1lt : κ + 1 < P.length) (hκadj : G.Adj (P[κ]'hκlt) (P[κ + 1]'hκ1lt))
    (hx₁a : ¬ G.Adj P[κ] x₁) (hx₁b : ¬ G.Adj P[κ + 1] x₁)
    (hx₂a : ¬ G.Adj P[κ] x₂) (hx₂b : ¬ G.Adj P[κ + 1] x₂)
    (hR : IsPathFrom G R P[κ + 2] P[κ - 1])
    (hRdec : ∀ z ∈ R, (∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = z) ∨ z = x₁ ∨ z = x₂ ∨
      (∃ (c : ℕ) (hc : c < P.length), κ + 2 ≤ c ∧ P[c]'hc = z)) (hRpos : 0 < R.length)
    (hR0 : R[0]'hRpos = P[κ + 2]'(by omega))
    (hRlst : R[R.length - 1]'(by omega) = P[κ - 1]'(by omega)) (hx₁P : x₁ ∉ P) (hx₂P : x₂ ∉ P) :
    IsHoleList G ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R) ∧
      6 ≤ holeLength ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R) ∧
      IsHoleList G ((P[κ + 1]'hκ1lt) :: (P[κ]'hκlt) :: R.reverse) ∧
      6 ≤ holeLength ((P[κ + 1]'hκ1lt) :: (P[κ]'hκlt) :: R.reverse) ∧
      (∀ z ∈ R, G.Adj (P[κ]'hκlt) z → z = P[κ - 1]'(by omega)) ∧
      (∀ z ∈ R, G.Adj (P[κ + 1]'hκ1lt) z → z = P[κ + 2]'(by omega)) := by
  have hκR : (P[κ]'hκlt) ∉ R := fun h => by
    rcases hRdec _ h with ⟨c, hc, hcκ, hce⟩ | he | he | ⟨c, hc, hcκ, hce⟩
    · have := hnd.getElem_inj_iff.mp hce; omega
    · exact hx₁P (he ▸ List.getElem_mem hκlt)
    · exact hx₂P (he ▸ List.getElem_mem hκlt)
    · have := hnd.getElem_inj_iff.mp hce; omega
  have hκ1R : (P[κ + 1]'hκ1lt) ∉ R := fun h => by
    rcases hRdec _ h with ⟨c, hc, hcκ, hce⟩ | he | he | ⟨c, hc, hcκ, hce⟩
    · have := hnd.getElem_inj_iff.mp hce; omega
    · exact hx₁P (he ▸ List.getElem_mem hκ1lt)
    · exact hx₂P (he ▸ List.getElem_mem hκ1lt)
    · have := hnd.getElem_inj_iff.mp hce; omega
  have hκnbr : ∀ z ∈ R, G.Adj (P[κ]'hκlt) z → z = P[κ - 1]'(by omega) := fun z hz hadj => by
    rcases hRdec z hz with ⟨c, hc, hcκ, hce⟩ | he | he | ⟨c, hc, hcκ, hce⟩
    · rw [← hce] at hadj ⊢
      have := (path_adj_iff hP.isPathList hκlt hc).mp hadj
      exact gidx P (by omega) hc (by omega)
    · exact absurd (he ▸ hadj) hx₁a
    · exact absurd (he ▸ hadj) hx₂a
    · rw [← hce] at hadj; have := (path_adj_iff hP.isPathList hκlt hc).mp hadj; omega
  have hκ1nbr : ∀ z ∈ R, G.Adj (P[κ + 1]'hκ1lt) z → z = P[κ + 2]'(by omega) := fun z hz hadj => by
    rcases hRdec z hz with ⟨c, hc, hcκ, hce⟩ | he | he | ⟨c, hc, hcκ, hce⟩
    · rw [← hce] at hadj; have := (path_adj_iff hP.isPathList hκ1lt hc).mp hadj; omega
    · exact absurd (he ▸ hadj) hx₁b
    · exact absurd (he ▸ hadj) hx₂b
    · rw [← hce] at hadj ⊢
      have := (path_adj_iff hP.isPathList hκ1lt hc).mp hadj
      exact gidx P (by omega) hc (by omega)
  have hRlen2 : 2 ≤ R.length := by
    by_contra hc
    have : (P[κ + 2]'(by omega)) = (P[κ - 1]'(by omega)) := by
      rw [← hR0, ← hRlst]; exact gidx R (by omega) hRpos (by omega)
    have := hnd.getElem_inj_iff.mp this; omega
  have hRlen3 : 3 ≤ R.length := by
    by_contra hc
    have hadj := path_adj_succ hR.isPathList (show 0 + 1 < R.length by omega)
    rw [hR0, gidx R (show 0 + 1 = R.length - 1 by omega) (by omega) (by omega), hRlst] at hadj
    have := (path_adj_iff hP.isPathList (show κ + 2 < P.length by omega)
      (show κ - 1 < P.length by omega)).mp hadj; omega
  have hna1 : ¬ G.Adj (P[κ + 1]'hκ1lt) (P[κ - 1]'(by omega)) := fun h => by
    have := (path_adj_iff hP.isPathList hκ1lt (show κ - 1 < P.length by omega)).mp h; omega
  have hna2 : ¬ G.Adj (P[κ]'hκlt) (P[κ + 2]'(by omega)) := fun h => by
    have := (path_adj_iff hP.isPathList hκlt (show κ + 2 < P.length by omega)).mp h; omega
  have hC : IsHoleList G ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R) :=
    isHoleList_of_path_add_two_vertices hR (by rw [pathLength.eq_1]; omega)
      (path_adj_succ hP.isPathList (show (κ + 1) + 1 < P.length by omega))
      ((path_adj_iff hP.isPathList hκlt (show κ - 1 < P.length by omega)).mpr (Or.inr (by omega)))
      hκadj.symm hκ1R hκR hna1 hna2
      (fun z hz h =>
        ((mem_interior_iff_of_pathFrom hR).mp hz).2.1 (hκ1nbr z (interior_subset hz) h))
      (fun z hz h =>
        ((mem_interior_iff_of_pathFrom hR).mp hz).2.2 (hκnbr z (interior_subset hz) h))
  have hC6 : 6 ≤ holeLength ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R) := by
    have hCeven := hBerge.even_of_isHoleList hC
    rw [Nat.even_iff] at hCeven; simp only [holeLength, List.length_cons] at hCeven ⊢; omega
  have hCrev : IsHoleList G ((P[κ + 1]'hκ1lt) :: (P[κ]'hκlt) :: R.reverse) :=
    isHoleList_of_path_add_two_vertices (isPathFrom_reverse hR)
      (by rw [pathLength_reverse, pathLength.eq_1]; omega)
      ((path_adj_iff hP.isPathList hκlt (show κ - 1 < P.length by omega)).mpr (Or.inr (by omega)))
      (path_adj_succ hP.isPathList (show (κ + 1) + 1 < P.length by omega)) hκadj
      (fun h => hκR (List.mem_reverse.mp h)) (fun h => hκ1R (List.mem_reverse.mp h)) hna2 hna1
      (fun z hz h => by
        have hze := hκnbr z (List.mem_reverse.mp (interior_subset hz)) h
        rw [mem_interior_reverse, mem_interior_iff_of_pathFrom hR] at hz; exact hz.2.2 hze)
      (fun z hz h => by
        have hze := hκ1nbr z (List.mem_reverse.mp (interior_subset hz)) h
        rw [mem_interior_reverse, mem_interior_iff_of_pathFrom hR] at hz; exact hz.2.1 hze)
  have hCrev6 : 6 ≤ holeLength ((P[κ + 1]'hκ1lt) :: (P[κ]'hκlt) :: R.reverse) := by
    simp only [holeLength, List.length_cons, List.length_reverse] at hC6 ⊢; omega
  exact ⟨hC, hC6, hCrev, hCrev6, hκnbr, hκ1nbr⟩

/-- The end of `false_of_throughPath`. The path `R` from `P[κ + 2]` to `P[κ - 1]` avoids `P[κ]` and
`P[κ + 1]` and passes through `x₁ ∈ X i` or `x₂ ∈ X j`. Together with `P[κ]` and `P[κ + 1]` it forms
a hole of length at least six. This hole has the `X k`-complete edge `P[κ]P[κ + 1]` and a third `X
k`-complete vertex, which is impossible in a graph of `F₁₁`. -/
private theorem false_of_reroute_hole [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    {X : Fin 3 → Set V} (hXdisj : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (X l₁) (X l₂))
    (hXne : ∀ l : Fin 3, (X l).Nonempty) (hXanti : ∀ l : Fin 3, AnticonnectedSet G (X l))
    (hXcomp : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → G.IsCompleteBetween (X l₁) (X l₂)) {F : Set V}
    (hFX : ∀ w ∈ F, ∀ l : Fin 3, w ∉ X l) {i j k : Fin 3} {P : List V} {a b : V} (hik : i ≠ k)
    (hjk : j ≠ k) (hP : IsPathFrom G P a b) (hPF : ∀ w ∈ P, w ∈ F) (hBerge : IsBerge G)
    (hnd : P.Nodup) {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ2 : κ + 3 ≤ P.length) (hκlt : κ < P.length)
    (hκk : VertexComplete G P[κ] (X k)) (hκ1lt : κ + 1 < P.length)
    (hκ1k : VertexComplete G P[κ + 1] (X k)) (hκadj : G.Adj (P[κ]'hκlt) (P[κ + 1]'hκ1lt))
    (hκF : (P[κ]'hκlt) ∈ F) (hκ1F : (P[κ + 1]'hκ1lt) ∈ F) {x₁ : V} (hx₁X : x₁ ∈ X i)
    (hx₁a : ¬G.Adj P[κ] x₁) (hx₁b : ¬G.Adj P[κ + 1] x₁) {x₂ : V} (hx₂X : x₂ ∈ X j)
    (hx₂a : ¬G.Adj P[κ] x₂) (hx₂b : ¬G.Adj P[κ + 1] x₂) {R : List V}
    (hR : IsPathFrom G R P[κ + 2] P[κ - 1])
    (hRdec : ∀ z ∈ R, (∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = z) ∨ z = x₁ ∨ z = x₂ ∨
      (∃ (c : ℕ) (hc : c < P.length), κ + 2 ≤ c ∧ P[c]'hc = z)) (hRpos : 0 < R.length)
    (hR0 : R[0]'hRpos = P[κ + 2]'(by omega))
    (hRlst : R[R.length - 1]'(by omega) = P[κ - 1]'(by omega)) (hx₁P : x₁ ∉ P) (hx₂P : x₂ ∉ P)
    (hRuses : x₁ ∈ R ∨ x₂ ∈ R) : False := by
  classical
  obtain ⟨hC, hC6, hCrev, hCrev6, hκnbr, hκ1nbr⟩ := reroute_hole_data hBerge hP hnd hκ1 hκ2 hκlt
    hκ1lt hκadj hx₁a hx₁b hx₂a hx₂b hR hRdec hRpos hR0 hRlst hx₁P hx₂P
  have hCX : ∀ w ∈ ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R), w ∉ X k := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hFX _ hκF k
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hFX _ hκ1F k
    rcases hRdec w hw with ⟨c, hc, -, hce⟩ | he | he | ⟨c, hc, -, hce⟩
    · rw [← hce]; exact hFX _ (hPF _ (List.getElem_mem hc)) k
    · rw [he]; exact Set.disjoint_left.mp (hXdisj i k hik) hx₁X
    · rw [he]; exact Set.disjoint_left.mp (hXdisj j k hjk) hx₂X
    · rw [← hce]; exact hFX _ (hPF _ (List.getElem_mem hc)) k
  obtain ⟨x, hxR, hxk, hxne1, hxne2⟩ :
      ∃ x : V, x ∈ R ∧ VertexComplete G x (X k) ∧ x ≠ P[κ]'hκlt ∧ x ≠ P[κ + 1]'hκ1lt := by
    rcases hRuses with h | h
    · exact ⟨x₁, h, hXcomp i k hik hx₁X, fun hh => hx₁P (hh ▸ List.getElem_mem hκlt),
        fun hh => hx₁P (hh ▸ List.getElem_mem hκ1lt)⟩
    · exact ⟨x₂, h, hXcomp j k hjk hx₂X, fun hh => hx₂P (hh ▸ List.getElem_mem hκlt),
        fun hh => hx₂P (hh ▸ List.getElem_mem hκ1lt)⟩
  have hκne := path_ne_of_ne_index hP.isPathList hκlt hκ1lt (by omega)
  have he₀ : s((P[κ]'hκlt), (P[κ + 1]'hκ1lt)) ∈
      yEdges G (X k) ((P[κ]'hκlt) :: (P[κ + 1]'hκ1lt) :: R) :=
    ⟨_, by simp, _, by simp, rfl, hκadj, hκk, hκ1k⟩
  have hright : VertexComplete G (P[κ + 2]'(by omega)) (X k) → False := fun hcomp =>
    three_consecutive_absurd hG (hXne k) hC hC6
      (prefix_three (by simp only [List.length_cons]; omega) rfl rfl (by simpa using hR0))
      hκk hκ1k hcomp
  have hleft : VertexComplete G (P[κ - 1]'(by omega)) (X k) → False := fun hcomp =>
    three_consecutive_absurd hG (hXne k) hCrev hCrev6
      (prefix_three (by simp only [List.length_cons, List.length_reverse]; omega) rfl rfl (by
        have h0 := getElem_zero_of_head? (isPathFrom_reverse hR).head?_eq
          (by simp only [List.length_reverse]; omega)
        simpa using h0)) hκ1k hκk hcomp
  obtain ⟨e, ⟨pv, hpv, qv, hqv, rfl, hpqadj, hpvk, hqvk⟩, hene⟩ :=
    second_yEdge hBerge (hXanti k) hC hCX (by simp) (by simp)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxR))
      hκne (Ne.symm hxne1) (Ne.symm hxne2) hκk hκ1k hxk he₀
  rcases eq_or_ne pv (P[κ]'hκlt) with rfl | h1
  · have hqne : qv ≠ P[κ + 1]'hκ1lt := fun h => hene (by rw [h])
    have hqR : qv ∈ R := ((List.mem_cons.mp hqv).resolve_left fun h => G.irrefl (h ▸ hpqadj)) |>
      fun h => (List.mem_cons.mp h).resolve_left hqne
    exact hleft (by rw [← hκnbr qv hqR hpqadj]; exact hqvk)
  rcases eq_or_ne qv (P[κ]'hκlt) with rfl | h2
  · have hpne : pv ≠ P[κ + 1]'hκ1lt := fun h => hene (by rw [h]; exact Sym2.eq_swap)
    have hpR : pv ∈ R :=
      ((List.mem_cons.mp hpv).resolve_left fun h => G.irrefl (h ▸ hpqadj.symm)) |>
        fun h => (List.mem_cons.mp h).resolve_left hpne
    exact hleft (by rw [← hκnbr pv hpR hpqadj.symm]; exact hpvk)
  rcases eq_or_ne pv (P[κ + 1]'hκ1lt) with rfl | h3
  · have hqR : qv ∈ R := ((List.mem_cons.mp hqv).resolve_left h2) |>
      fun h => (List.mem_cons.mp h).resolve_left fun h' => G.irrefl (h' ▸ hpqadj)
    exact hright (by rw [← hκ1nbr qv hqR hpqadj]; exact hqvk)
  rcases eq_or_ne qv (P[κ + 1]'hκ1lt) with rfl | h4
  · have hpR : pv ∈ R := ((List.mem_cons.mp hpv).resolve_left h1) |>
      fun h => (List.mem_cons.mp h).resolve_left fun h' => G.irrefl (h' ▸ hpqadj.symm)
    exact hright (by rw [← hκ1nbr pv hpR hpqadj.symm]; exact hpvk)
  exact hG.inF10.inF9.not_isWheel ⟨_, X k, hC, hC6, hXne k, hXanti k, hCX,
    ⟨P[κ]'hκlt, P[κ + 1]'hκ1lt, pv, qv, by simp, by simp, hpv, hqv,
      ⟨hκadj, hκk, hκ1k⟩, ⟨hpqadj, hpvk, hqvk⟩, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩⟩

/-- Constructs a rerouted path `R` from `P[κ + 2]` to `P[κ - 1]` inside `(P.take κ) ∪ {x₁, x₂} ∪
(P.drop (κ + 2))` and proves that `R` must visit `x₁` or `x₂`. -/
private theorem exists_reroute_path {G : SimpleGraph V}
    {P : List V} {a b x₁ x₂ : V} (hP : IsPathFrom G P a b)
    (hpos : 0 < P.length) (hP0 : P[0]'hpos = a) (hPl : P[P.length - 1]'(by omega) = b)
    {κ : ℕ} (hκ1 : 1 ≤ κ) (hκ2 : κ + 3 ≤ P.length)
    (hax₁ : G.Adj a x₁) (hbx₂ : G.Adj b x₂) (hx₁x₂ : G.Adj x₁ x₂) :
    ∃ R : List V, IsPathFrom G R (P[κ + 2]'(by omega)) (P[κ - 1]'(by omega)) ∧
      (∀ z ∈ R, (∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = z) ∨ z = x₁ ∨ z = x₂ ∨
        (∃ (c : ℕ) (hc : c < P.length), κ + 2 ≤ c ∧ P[c]'hc = z)) ∧
      (x₁ ∈ R ∨ x₂ ∈ R) := by
  classical
  have hLconn : ConnectedSet G {z : V | z ∈ P.take κ} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_take hP.isPathList (by omega))
  have hRconn : ConnectedSet G {z : V | z ∈ P.drop (κ + 2)} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_drop hP.isPathList (by omega))
  have haL : a ∈ {z : V | z ∈ P.take κ} := (mem_take_iff P κ a).mpr ⟨0, hpos, by omega, hP0⟩
  have hbR : b ∈ {z : V | z ∈ P.drop (κ + 2)} :=
    (mem_drop_iff P (κ + 2) b).mpr ⟨P.length - 1, by omega, by omega, hPl⟩
  have hC1 : ConnectedSet G ({z : V | z ∈ P.take κ} ∪ {x₁}) :=
    connectedSet_union_singleton hLconn ⟨a, haL, hax₁.symm⟩
  have hC2 : ConnectedSet G (({z : V | z ∈ P.take κ} ∪ {x₁}) ∪ {x₂}) :=
    connectedSet_union_singleton hC1 ⟨x₁, Or.inr rfl, hx₁x₂.symm⟩
  have hSconn : ConnectedSet G ((({z : V | z ∈ P.take κ} ∪ {x₁}) ∪ {x₂}) ∪
      {z : V | z ∈ P.drop (κ + 2)}) :=
    connectedSet_union hC2 hRconn (Or.inr ⟨x₂, Or.inr rfl, b, hbR, hbx₂.symm⟩)
  have hmemL : (P[κ - 1]'(by omega)) ∈ ((({z : V | z ∈ P.take κ} ∪ {x₁}) ∪ {x₂}) ∪
      {z : V | z ∈ P.drop (κ + 2)}) :=
    Or.inl (Or.inl (Or.inl ((mem_take_iff P κ _).mpr ⟨κ - 1, by omega, by omega, rfl⟩)))
  have hmemR : (P[κ + 2]'(by omega)) ∈ ((({z : V | z ∈ P.take κ} ∪ {x₁}) ∪ {x₂}) ∪
      {z : V | z ∈ P.drop (κ + 2)}) :=
    Or.inr ((mem_drop_iff P (κ + 2) _).mpr ⟨κ + 2, by omega, by omega, rfl⟩)
  obtain ⟨R, hR, hRS⟩ := exists_isPathFrom_of_connected hSconn hmemR hmemL
  have hRdec : ∀ z ∈ R, (∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = z) ∨ z = x₁ ∨ z = x₂ ∨
      (∃ (c : ℕ) (hc : c < P.length), κ + 2 ≤ c ∧ P[c]'hc = z) := fun z hz => by
    rcases hRS z hz with ((hz' | hz') | hz') | hz'
    · exact Or.inl ((mem_take_iff P κ z).mp hz')
    · exact Or.inr (Or.inl hz')
    · exact Or.inr (Or.inr (Or.inl hz'))
    · exact Or.inr (Or.inr (Or.inr ((mem_drop_iff P (κ + 2) z).mp hz')))
  refine ⟨R, hR, hRdec, ?_⟩
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  have hR0 : R[0]'hRpos = P[κ + 2]'(by omega) := getElem_zero_of_head? hR.head?_eq hRpos
  have hRlst : R[R.length - 1]'(by omega) = P[κ - 1]'(by omega) :=
    getElem_last_of_getLast? hR.getLast?_eq hRpos
  by_contra hcon; push Not at hcon; obtain ⟨hn1, hn2⟩ := hcon
  have hdecR : ∀ (m : ℕ) (hm : m < R.length),
      (∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = R[m]'hm) ∨
      (∃ (c : ℕ) (hc : c < P.length), κ + 2 ≤ c ∧ P[c]'hc = R[m]'hm) := fun m hm => by
    rcases hRdec _ (List.getElem_mem hm) with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ List.getElem_mem hm) hn1
    · exact absurd (h ▸ List.getElem_mem hm) hn2
    · exact Or.inr h
  set LeftAt : ℕ → Prop := fun m => ∃ (hm : m < R.length),
    ∃ (c : ℕ) (hc : c < P.length), c < κ ∧ P[c]'hc = R[m]'hm
  have hLex : ∃ m, LeftAt m := ⟨R.length - 1, by omega, κ - 1, by omega, by omega, by rw [hRlst]⟩
  obtain ⟨hm₀, c₀, hc₀, hc₀κ, hc₀e⟩ : LeftAt (Nat.find hLex) := Nat.find_spec hLex
  set m₀ := Nat.find hLex
  have hm₀pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · exfalso
      have hRfind : R[m₀]'hm₀ = R[0]'hRpos := gidx R h hm₀ hRpos
      rw [hRfind, hR0] at hc₀e
      have := hP.nodup.getElem_inj_iff.mp hc₀e; omega
    · exact h
  have hprev : m₀ - 1 < R.length := by omega
  rcases hdecR (m₀ - 1) hprev with h | ⟨c₁, hc₁, hc₁κ, hc₁e⟩
  · exact Nat.find_min hLex (show m₀ - 1 < m₀ by omega) ⟨hprev, h⟩
  · have hadj : G.Adj (R[m₀ - 1]'hprev) (R[m₀]'hm₀) := by
      have := path_adj_succ hR.isPathList (show (m₀ - 1) + 1 < R.length by omega)
      rwa [gidx R (show (m₀ - 1) + 1 = m₀ by omega) (by omega) hm₀] at this
    rw [← hc₁e, ← hc₀e] at hadj
    have := (path_adj_iff hP.isPathList hc₁ hc₀).mp hadj; omega

/-- Let `G` be in `F₁₁`, and let `X 0, X 1, X 2` be disjoint, nonempty, anticonnected and pairwise
complete. Let `F` avoid them, with no vertex of `F` complete to two of them. Then `F` is not a
through-path for the sets of `X i`-complete vertices. -/
theorem false_of_throughPath [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (X : Fin 3 → Set V)
    (hXdisj : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → Disjoint (X l₁) (X l₂))
    (hXne : ∀ l : Fin 3, (X l).Nonempty)
    (hXanti : ∀ l : Fin 3, AnticonnectedSet G (X l))
    (hXcomp : ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → G.IsCompleteBetween (X l₁) (X l₂))
    (F : Set V) (hFX : ∀ w ∈ F, ∀ l : Fin 3, w ∉ X l)
    (hno : ∀ w ∈ F, ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ →
      ¬ (VertexComplete G w (X l₁) ∧ VertexComplete G w (X l₂)))
    (i j k : Fin 3) (P : List V) (a b : V)
    (hshape : ThroughPath G F (fun l => {w : V | VertexComplete G w (X l)}) i j k P a b) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hij, hik, hjk, hP, hPF, haNi, hbNj, hauniq, hbuniq, hwex⟩ := hshape
  simp only [Set.mem_ofPred_eq] at haNi hbNj hauniq hbuniq hwex
  have hBerge : IsBerge G := berge_of_inF11 hG
  have hpos : 0 < P.length := path_length_pos hP.isPathList
  have hP0 : P[0]'hpos = a := getElem_zero_of_head? hP.head?_eq hpos
  have hPl : P[P.length - 1]'(by omega) = b := getElem_last_of_getLast? hP.getLast?_eq hpos
  have haF : a ∈ F := hPF a (mem_of_head?_eq_some hP.head?_eq)
  have hbF : b ∈ F := hPF b (mem_of_getLast?_eq_some hP.getLast?_eq)
  have hab : a ≠ b := fun h => hno a haF i j hij ⟨haNi, by rw [h]; exact hbNj⟩
  have hank : ¬ VertexComplete G a (X k) := fun h => hno a haF i k hik ⟨haNi, h⟩
  have hbnk : ¬ VertexComplete G b (X k) := fun h => hno b hbF j k hjk ⟨hbNj, h⟩
  have hPuI : ∀ z ∈ P, (VertexComplete G z (X i) ↔ z = a) := fun z hz =>
    ⟨fun h => hauniq z (hPF z hz) h, fun h => by rw [h]; exact haNi⟩
  have hPuJ : ∀ z ∈ P, (VertexComplete G z (X j) ↔ z = b) := fun z hz =>
    ⟨fun h => hbuniq z (hPF z hz) h, fun h => by rw [h]; exact hbNj⟩
  obtain ⟨κ, hκ1, hκ2, ⟨hκlt, hκk⟩, ⟨hκ1lt, hκ1k⟩⟩ :=
    exists_consecutive_complete hG hXdisj hXanti hXcomp hij hik hjk hP hwex hpos hP0 hPl hab hank
      hbnk hPuI hPuJ
  have hκadj : G.Adj (P[κ]'hκlt) (P[κ + 1]'hκ1lt) := path_adj_succ hP.isPathList hκ1lt
  have hκF : (P[κ]'hκlt) ∈ F := hPF _ (List.getElem_mem hκlt)
  have hκ1F : (P[κ + 1]'hκ1lt) ∈ F := hPF _ (List.getElem_mem hκ1lt)
  have hnc : ∀ (w : V), w ∈ F → VertexComplete G w (X k) → ∀ l : Fin 3, l ≠ k →
      ∃ x ∈ X l, ¬ G.Adj w x := fun w hwF hwk l hlk => by
    have : ¬ VertexComplete G w (X l) := fun h => hno w hwF l k hlk ⟨h, hwk⟩
    simpa [VertexComplete] using this
  obtain ⟨x₁, hx₁X, hx₁a, hx₁b⟩ :=
    antipath_pair G hG (X i) (X j) (hXdisj i j hij) (hXanti i) (hXanti j) (hXcomp i j hij)
      _ _ hκadj (hFX _ hκF i) (hFX _ hκ1F i) (hFX _ hκF j) (hFX _ hκ1F j)
      (hnc _ hκF hκk i hik) (hnc _ hκ1F hκ1k i hik) (hnc _ hκF hκk j hjk) (hnc _ hκ1F hκ1k j hjk)
  obtain ⟨x₂, hx₂X, hx₂a, hx₂b⟩ :=
    antipath_pair G hG (X j) (X i) (hXdisj j i (Ne.symm hij)) (hXanti j) (hXanti i)
      (hXcomp j i (Ne.symm hij)) _ _ hκadj (hFX _ hκF j) (hFX _ hκ1F j) (hFX _ hκF i) (hFX _ hκ1F i)
      (hnc _ hκF hκk j hjk) (hnc _ hκ1F hκ1k j hjk) (hnc _ hκF hκk i hik) (hnc _ hκ1F hκ1k i hik)
  obtain ⟨R, hR, hRdec, hRuses⟩ := exists_reroute_path hP hpos hP0 hPl hκ1 hκ2
    (haNi x₁ hx₁X) (hbNj x₂ hx₂X) (hXcomp i j hij hx₁X hx₂X)
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  exact false_of_reroute_hole hG hXdisj hXne hXanti hXcomp hFX hik hjk hP hPF hBerge hP.nodup
    hκ1 hκ2 hκlt hκk hκ1lt hκ1k hκadj hκF hκ1F hx₁X hx₁a hx₁b hx₂X hx₂a hx₂b hR hRdec hRpos
    (getElem_zero_of_head? hR.head?_eq hRpos) (getElem_last_of_getLast? hR.getLast?_eq hRpos)
    (fun h => hFX _ (hPF _ h) i hx₁X) (fun h => hFX _ (hPF _ h) j hx₂X) hRuses

end PaperLib.PerfectGraph
