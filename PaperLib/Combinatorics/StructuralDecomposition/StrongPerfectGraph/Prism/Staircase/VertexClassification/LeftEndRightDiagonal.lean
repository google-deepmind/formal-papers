/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# A vertex seeing the left end is right-diagonal

Let a vertex outside a maximal staircase see `a₀`, miss `b₀`, have no neighbour in the interior of
the banister and have a neighbour in `B ∪ C`. Choosing a suitable step and using a prism formed by
the banister and the step, the vertex turns out to be right-diagonal.

## Main results

* `exists_neighbour_on_second_rung`: the vertex sees the second rung of the step
* `rightDiagonal_of_adj_left_end_off_banister`: the vertex is right-diagonal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### List / step bookkeeping -/

/-- Indexing a list at provably equal indices gives the same element. -/
private theorem getElem_eq_of_eq {V : Type*} {l : List V} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Membership in `p.drop k` corresponds to an index `i ≥ k` in `p`. -/
private theorem mem_drop_iff' {V : Type*} (p : List V) (k : ℕ) (x : V) :
    x ∈ p.drop k ↔ ∃ (i : ℕ) (hi : i < p.length), k ≤ i ∧ p[i]'hi = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
    have ht' : t < p.length - k := by simpa using ht
    refine ⟨k + t, by omega, by omega, ?_⟩
    rw [← htx]
    exact List.getElem_drop.symm
  · rintro ⟨i, hi, hki, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i - k, by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    exact getElem_eq_of_eq _ _ (by omega)

/-- The neighbour of `v` on `l` furthest along `l`, at or after `k0`. -/
private theorem exists_max_adj {V : Type*} (G : SimpleGraph V) (v : V) (l : List V)
    (k0 : ℕ) (hk0 : k0 < l.length) (hk0adj : G.Adj v (l[k0]'hk0)) :
    ∃ (i : ℕ) (hilt : i < l.length), k0 ≤ i ∧ G.Adj v (l[i]'hilt) ∧
      ∀ (m : ℕ) (hm : m < l.length), i < m → ¬ G.Adj v (l[m]'hm) := by
  classical
  let T : Finset ℕ := (Finset.range l.length).filter
    (fun k => ∃ h : k < l.length, G.Adj v (l[k]'h))
  have hmemT : ∀ k : ℕ, k ∈ T ↔ (k < l.length ∧ ∃ h : k < l.length, G.Adj v (l[k]'h)) := fun k => by
    simp only [T, Finset.mem_filter, Finset.mem_range]
  have hne : T.Nonempty := ⟨k0, (hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩⟩
  obtain ⟨hlt, _, hadj⟩ := (hmemT _).mp (Finset.max'_mem T hne)
  refine ⟨T.max' hne, hlt, Finset.le_max' T k0 ((hmemT k0).mpr ⟨hk0, hk0, hk0adj⟩), hadj, ?_⟩
  intro m hm hgt hadjm
  have hle : m ≤ T.max' hne := Finset.le_max' T m ((hmemT m).mpr ⟨hm, hm, hadjm⟩)
  omega

/-- If `v` has a neighbour on a path `p` from `a` to `b` other than `a`, then taking the last
neighbour `p[m]` yields a proper suffix path `p.drop m` avoiding `a` whose only neighbour of `v`
is `p[m]`. -/
private theorem exists_last_adj_suffix {V : Type*} {G : SimpleGraph V} {p : List V} {a b v : V}
    (hp : IsPathFrom G p a b) (hn : ∃ y ∈ p, y ≠ a ∧ G.Adj v y) :
    ∃ (m : ℕ) (hm : m < p.length),
      IsPathFrom G (p.drop m) (p[m]'hm) b ∧
      G.Adj v (p[m]'hm) ∧
      (∀ y ∈ p.drop m, y ∈ p) ∧
      (∀ y ∈ p.drop m, y ≠ a) ∧
      (∀ y ∈ p.drop m, G.Adj v y ↔ y = p[m]'hm) := by
  classical
  have hlen : 0 < p.length := path_length_pos hp.isPathList
  have haz : p[0]'hlen = a := getElem_zero_of_head? hp.head?_eq hlen
  obtain ⟨y, hyR, hya, hvy⟩ := hn
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyR
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (hky.symm.trans haz) hya
    · exact h
  obtain ⟨m, hmlt, hmge, hmadj, hmmax⟩ := exists_max_adj G v p k hk (hky ▸ hvy)
  refine ⟨m, hmlt,
    ⟨isPathList_drop hp.isPathList hmlt,
      by rw [List.head?_drop, List.getElem?_eq_getElem hmlt],
      by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hp.getLast?_eq⟩,
    hmadj, fun _ hy => List.mem_of_mem_drop hy, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, hmt, htz⟩ := (mem_drop_iff' p m z).mp hz
    rw [← htz, ← haz]
    exact path_ne_of_ne_index hp.isPathList ht hlen (by omega)
  · intro z hz
    obtain ⟨t, ht, hmt, htz⟩ := (mem_drop_iff' p m z).mp hz
    refine ⟨fun hadj => ?_, fun hzm => hzm ▸ hmadj⟩
    have hteq : t = m := by_contra fun hne => hmmax t ht (by omega) (htz ▸ hadj)
    exact htz.symm.trans (getElem_eq_of_eq ht hmlt hteq)

/-- The prism formed by a step and banister, with the banister as the middle rung. -/
private theorem formPrism_mid {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₁, a₀, a₂] ![b₁, b₀, b₂] R₁ R₀ R₂ := by
  obtain ⟨htA, htB, hab, hp1, hp2, hp3, e12, e13, e23⟩ :=
    formPrism_of_banister_and_step hban hstep
  have f02 : ∀ u ∈ R₀, ∀ y ∈ R₂, (G.Adj u y ↔ (u = a₀ ∧ y = a₂) ∨ (u = b₀ ∧ y = b₂)) := by
    have he23 : ∀ u ∈ R₂, ∀ y ∈ R₀, (G.Adj u y ↔ (u = a₂ ∧ y = a₀) ∨ (u = b₂ ∧ y = b₀)) := by
      simpa using e23
    intro u hu y hy
    rw [SimpleGraph.adj_comm, he23 y hy u hu]
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)⟩
  exact formPrism_of_data
    (by simpa using htA 0 2 (by decide)) (by simpa using htA 0 1 (by decide))
    (by simpa using (htA 1 2 (by decide)).symm)
    (by simpa using htB 0 2 (by decide)) (by simpa using htB 0 1 (by decide))
    (by simpa using (htB 1 2 (by decide)).symm)
    (by simpa using hab 0 0) (by simpa using hab 0 2) (by simpa using hab 0 1)
    (by simpa using hab 2 0) (by simpa using hab 2 2) (by simpa using hab 2 1)
    (by simpa using hab 1 0) (by simpa using hab 1 2) (by simpa using hab 1 1)
    (by simpa using hp1) (by simpa using hp3) (by simpa using hp2)
    (by simpa using e13) (by simpa using e12) f02

/-- If `v` is outside the staircase, sees `a₀`, and sees a vertex of the first rung of a step other
than its left end, then `v` has a neighbour on the second rung. -/
theorem exists_neighbour_on_second_rung {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (Q₁ Q₂ Q₃ : List V), IsEvenPrism G a b Q₁ Q₂ Q₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (w : V) (hwR₁ : w ∈ R₁) (hwa₁ : w ≠ a₁) (hvw : G.Adj v w) :
    ∃ y ∈ R₂, G.Adj v y := by
  classical
  by_contra hcon
  push Not at hcon
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hvR0 : v ∉ R₀ := fun h => hv (Set.mem_union_left _ h)
  obtain ⟨hr1, hr2, hdis, -⟩ := id hstep
  have ha₀mem : a₀ ∈ R₀ := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  let aa : Fin 3 → V := ![a₁, a₀, a₂]
  let bb : Fin 3 → V := ![b₁, b₀, b₂]
  let RR : Fin 3 → List V := ![R₁, R₀, R₂]
  have hformR : FormPrism G aa bb (RR 0) (RR 1) (RR 2) := formPrism_mid hban hstep
  let K : Set V := {y : V | y ∈ RR 0} ∪ {y : V | y ∈ RR 1} ∪ {y : V | y ∈ RR 2}
  have hFK : ({v} : Set V) ⊆ Kᶜ := by
    intro y hy hK
    rw [(hy : y = v)] at hK
    rcases hK with (h | h) | h
    · exact hvABC (IsRungOfStrip.mem_strip hr1 v h)
    · exact hvR0 h
    · exact hvABC (IsRungOfStrip.mem_strip hr2 v h)
  have hFconn : ConnectedSet G ({v} : Set V) := fun p q => by
    have : p = q := Subtype.ext (p.property.trans q.property.symm); rw [this]
  have hFmaj : IsEvenPrism G aa bb (RR 0) (RR 1) (RR 2) →
      ∀ z ∈ ({v} : Set V), ¬ MajorForPrism G aa bb z :=
    fun hev => absurd ⟨aa, bb, RR 0, RR 1, RR 2, hev⟩ hprism
  have hwatt : w ∈ attachments G ({v} : Set V) K := ⟨Or.inl (Or.inl hwR₁), v, rfl, hvw.symm⟩
  have ha₀att : a₀ ∈ attachments G ({v} : Set V) K := ⟨Or.inl (Or.inr ha₀mem), v, rfl, ha.symm⟩
  have hwS : w ∈ A ∪ B ∪ C := IsRungOfStrip.mem_strip hr1 w hwR₁
  have ha₀S : a₀ ∉ A ∪ B ∪ C := hban.isLeftStar.notMem
  have hFloc : ¬ LocalForPrism aa bb (RR 0) (RR 1) (RR 2) (attachments G ({v} : Set V) K) := by
    rintro (h | h | h | h | h)
    · exact ha₀S (IsRungOfStrip.mem_strip hr1 a₀ (h ha₀att))
    · exact hban.notMem w (h hwatt) hwS
    · exact hdis w hwR₁ (h hwatt)
    · have : w = a₁ ∨ w = a₀ ∨ w = a₂ := by simpa [aa] using h hwatt
      rcases this with rfl | rfl | rfl
      · exact hwa₁ rfl
      · exact ha₀S hwS
      · exact hdis w hwR₁ (isPathFrom_ends_mem hr2.isPathFrom).1
    · have : a₀ = b₁ ∨ a₀ = b₀ ∨ a₀ = b₂ := by simpa [bb] using h ha₀att
      rcases this with hh | hh | hh
      · exact ha₀S (hh ▸ IsRungOfStrip.mem_strip hr1 b₁ (isPathFrom_ends_mem hr1.isPathFrom).2)
      · exact hban.isRightStar.anticomplete a₁ (Or.inl hr1.left_mem)
          (hh ▸ hban.isLeftStar.complete a₁ hr1.left_mem)
      · exact ha₀S (hh ▸ IsRungOfStrip.mem_strip hr2 b₂ (isPathFrom_ends_mem hr2.isPathFrom).2)
  have hR₃ : ∀ y ∈ attachments G ({v} : Set V) K, y ∉ RR 2 := fun y ⟨_, f, hf, hadjf⟩ hyR =>
    hcon y hyR ((hf : f = v) ▸ hadjf).symm
  have h104 := attachments_eq_rung_ends_of_none_in_third G hG
    (fun ⟨n, H, K', happ, _⟩ => hK4 ⟨n, H, K', happ⟩)
    aa bb RR K ({v} : Set V) hformR rfl hFK hFconn hFmaj hFloc hR₃
  exact Set.not_nontrivial_singleton h104.1

/-- The cross-edge clauses between a step's two rungs and a banister. -/
private theorem banister_step_edges {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    (∀ u ∈ R₁, ∀ y ∈ R₀, (G.Adj u y ↔ (u = a₁ ∧ y = a₀) ∨ (u = b₁ ∧ y = b₀))) ∧
      (∀ u ∈ R₂, ∀ y ∈ R₀, (G.Adj u y ↔ (u = a₂ ∧ y = a₀) ∨ (u = b₂ ∧ y = b₀))) := by
  obtain ⟨-, -, -, -, -, -, -, e13, e23⟩ := formPrism_of_banister_and_step hban hstep
  exact ⟨by simpa using e13, by simpa using e23⟩

/-- Linking `v` onto `{b₀, b₁, b₂}` via `R₀` and suffixes of `R₁, R₂` forces `v` to see both `b₁`
and `b₂` when `v` misses `b₀`. -/
private theorem adj_b1_b2 {V : Type*}
    (G : SimpleGraph V) (hG : IsBerge G)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn1 : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y)
    (hn2 : ∃ y ∈ R₂, y ≠ a₂ ∧ G.Adj v y) :
    G.Adj v b₁ ∧ G.Adj v b₂ := by
  classical
  obtain ⟨hr1, hr2, hdis, hedge⟩ := id hstep
  obtain ⟨e10, e20⟩ := banister_step_edges hban hstep
  obtain ⟨m1, hm1lt, hp2, hm1adj, hsub1, hne1, -⟩ := exists_last_adj_suffix hr1.isPathFrom hn1
  obtain ⟨m2, hm2lt, hp3, hm2adj, hsub2, hne2, -⟩ := exists_last_adj_suffix hr2.isPathFrom hn2
  have hlink : VertexCanBeLinkedOntoTriangle G v b₀ b₁ b₂ := by
    refine ⟨R₀, R₁.drop m1, R₂.drop m2,
      ⟨hban.isPathFrom.isPathList, hp2.isPathList, hp3.isPathList⟩,
      ⟨fun y hy hy' => hban.notMem y hy (IsRungOfStrip.mem_strip hr1 y (hsub1 y hy')),
        fun y hy hy' => hban.notMem y hy (IsRungOfStrip.mem_strip hr2 y (hsub2 y hy')),
        fun y hy hy' => hdis y (hsub1 y hy) (hsub2 y hy')⟩,
      ⟨Or.inr hban.isPathFrom.getLast?_eq, Or.inr hp2.getLast?_eq, Or.inr hp3.getLast?_eq⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨⟨a₀, List.mem_of_mem_head? hban.isPathFrom.head?_eq, ha⟩,
        ⟨R₁[m1]'hm1lt, (mem_drop_iff' R₁ m1 _).mpr ⟨m1, hm1lt, le_rfl, rfl⟩, hm1adj⟩,
        ⟨R₂[m2]'hm2lt, (mem_drop_iff' R₂ m2 _).mpr ⟨m2, hm2lt, le_rfl, rfl⟩, hm2adj⟩⟩⟩
    · intro x hx y hy
      rw [SimpleGraph.adj_comm, e10 y (hsub1 y hy) x hx]
      exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => absurd h1 (hne1 y hy)) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩),
        fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩
    · intro x hx y hy
      rw [SimpleGraph.adj_comm, e20 y (hsub2 y hy) x hx]
      exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => absurd h1 (hne2 y hy)) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩),
        fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩
    · intro x hx y hy
      rw [hedge x (hsub1 x hx) y (hsub2 y hy)]
      exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => absurd h1 (hne1 x hx)) id, Or.inr⟩
  rcases adj_two_of_linked_onto_triangle G hG v b₀ b₁ b₂ hlink with ⟨h1, -⟩ | ⟨h1, -⟩ | h
  · exact absurd h1 hb
  · exact absurd h1 hb
  · exact h

/-- Removing `v` from the side of a partition of `A ∪ {v}` containing `v` gives a partition of `A`.
-/
private theorem sdiff_singleton_union_eq {V : Type*} {A X Y : Set V} {v : V}
    (hvA : v ∉ A) (hXY : X ∪ Y = A ∪ {v}) (hdXY : Disjoint X Y) (hvX : v ∈ X) :
    (X \ {v}) ∪ Y = A := by
  ext z
  constructor
  · rintro (⟨hzX, hzv⟩ | hzY)
    · exact (hXY.subset (Or.inl hzX)).resolve_right hzv
    · exact (hXY.subset (Or.inr hzY)).resolve_right fun h =>
        Set.disjoint_left.mp hdXY hvX (h ▸ hzY)
  · intro hzA
    rcases hXY.symm.subset (Or.inl hzA) with hzX | hzY
    · exact Or.inl ⟨hzX, fun h => hvA (h ▸ hzA)⟩
    · exact Or.inr hzY

/-- Prepending `v` to the suffix `R₁.drop m1` yields a rung forming a step with `R₂` in the
enlarged strip `(A ∪ {v}, C, B)`. -/
private theorem isStep_adjoin_left_vertex {V : Type*}
    {G : SimpleGraph V} {A C B : Set V} {v a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hvABC : v ∉ A ∪ B ∪ C) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn1 : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y)
    (hva₂ : G.Adj v a₂) (honly : ∀ y ∈ R₂, G.Adj v y → y = a₂) :
    ∃ (m1 : ℕ), IsStep G (A ∪ {v}) C B v (v :: R₁.drop m1) b₁ a₂ R₂ b₂ := by
  obtain ⟨hr1, hr2, hdis, hedge⟩ := hstep
  have hvb : v ∉ B := fun h => hvABC (Or.inl (Or.inr h))
  have hvR1 : v ∉ R₁ := fun h => hvABC (IsRungOfStrip.mem_strip hr1 v h)
  have hvR2 : v ∉ R₂ := fun h => hvABC (IsRungOfStrip.mem_strip hr2 v h)
  have hb₁v : b₁ ≠ v := fun h => hvb (h ▸ hr1.right_mem)
  obtain ⟨m1, hm1lt, hstretch, _, hsub1, hne1, hadjstretch⟩ :=
    exists_last_adj_suffix hr1.isPathFrom hn1
  have hR : IsPathFrom G (v :: R₁.drop m1) v b₁ :=
    isPathFrom_cons_of_unique_adj hstretch (fun hh => hvR1 (hsub1 v hh)) hadjstretch
  have hnewrung : IsRungOfStrip G (A ∪ {v}) C B v (v :: R₁.drop m1) b₁ := by
    refine ⟨hR, Or.inr rfl, hr1.right_mem, ?_, ?_, ?_⟩
    · rintro w hw (hh | hh)
      · rcases List.mem_cons.mp hw with h | h
        · exact h
        · exact absurd (hr1.eq_left w (hsub1 w h) hh) (hne1 w h)
      · exact hh
    · intro w hw hwB
      rcases List.mem_cons.mp hw with rfl | h
      · exact absurd hwB hvb
      · exact hr1.eq_right w (hsub1 w h) hwB
    · intro w hw
      obtain ⟨hwmem, hwv, hwb⟩ := (mem_interior_iff_of_pathFrom hR).mp hw
      have hwS : w ∈ R₁.drop m1 := (List.mem_cons.mp hwmem).resolve_left hwv
      exact hr1.interior_mem w
        ((mem_interior_iff_of_pathFrom hr1.isPathFrom).mpr ⟨hsub1 w hwS, hne1 w hwS, hwb⟩)
  have hr2up : IsRungOfStrip G (A ∪ {v}) C B a₂ R₂ b₂ :=
    ⟨hr2.isPathFrom, Or.inl hr2.left_mem, hr2.right_mem,
      fun w hw hwA => hwA.elim (hr2.eq_left w hw)
        (fun h => absurd (IsRungOfStrip.mem_strip hr2 w hw) ((h : w = v) ▸ hvABC)),
      hr2.eq_right, hr2.interior_mem⟩
  refine ⟨m1, hnewrung, hr2up, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hvR2
    · exact hdis x (hsub1 x h)
  · intro u hu y hy
    rcases List.mem_cons.mp hu with rfl | h
    · exact ⟨fun hadj => Or.inl ⟨rfl, honly y hy hadj⟩,
        fun h' => h'.elim (fun ⟨_, h2⟩ => h2 ▸ hva₂) (fun ⟨h1, _⟩ => absurd h1.symm hb₁v)⟩
    · rw [hedge u (hsub1 u h) y hy]
      exact ⟨fun h' => h'.elim (fun ⟨h1, _⟩ => absurd h1 (hne1 u h)) Or.inr,
        fun h' => h'.elim (fun ⟨h1, _⟩ => absurd (hsub1 u h) (h1 ▸ hvR1)) Or.inr⟩

/-- Adjoining `v` to `A` with a new step `(v :: R₁.drop m1, R₂)` preserves step-connectedness. -/
private theorem stepConnected_adjoin_left_vertex {V : Type*}
    {G : SimpleGraph V} {A C B : Set V} {v b₁ a₂ b₂ : V} {R₁ R₂ : List V} {m1 : ℕ}
    (hS : StepConnected G A C B) (hvABC : v ∉ A ∪ B ∪ C)
    (ha₂A : a₂ ∈ A) (hnewstep : IsStep G (A ∪ {v}) C B v (v :: R₁.drop m1) b₁ a₂ R₂ b₂) :
    StepConnected G (A ∪ {v}) C B := by
  classical
  have hva : v ∉ A := fun h => hvABC (Or.inl (Or.inl h))
  have rung_up : ∀ {a b : V} {p : List V}, IsRungOfStrip G A C B a p b →
      IsRungOfStrip G (A ∪ {v}) C B a p b := fun hp =>
    ⟨hp.isPathFrom, Or.inl hp.left_mem, hp.right_mem,
      fun w hw hwA => hwA.elim (hp.eq_left w hw)
        (fun h => absurd (IsRungOfStrip.mem_strip hp w hw) ((h : w = v) ▸ hvABC)),
      hp.eq_right, hp.interior_mem⟩
  have step_up : ∀ {c₁ d₁ c₂ d₂ : V} {P₁ P₂ : List V}, IsStep G A C B c₁ P₁ d₁ c₂ P₂ d₂ →
      IsStep G (A ∪ {v}) C B c₁ P₁ d₁ c₂ P₂ d₂ :=
    fun h => ⟨rung_up h.rung₁, rung_up h.rung₂, h.disjoint, h.adj_iff⟩
  refine ⟨⟨Set.disjoint_union_left.mpr ⟨hS.disjoint.1,
      Set.disjoint_singleton_left.mpr fun h => hvABC (Or.inl (Or.inr h))⟩,
    Set.disjoint_union_left.mpr ⟨hS.disjoint.2.1,
      Set.disjoint_singleton_left.mpr fun h => hvABC (Or.inr h)⟩,
    hS.disjoint.2.2⟩, ⟨⟨v, Or.inr rfl⟩, hS.nonempty.2⟩, ?_, ?_, ?_⟩
  · rintro w (((hwA | hwv) | hwB) | hwC)
    · obtain ⟨a, p, b, hp, hwp⟩ := hS.exists_rung w (Or.inl (Or.inl hwA))
      exact ⟨a, p, b, rung_up hp, hwp⟩
    · exact ⟨v, v :: R₁.drop m1, b₁, hnewstep.rung₁, hwv ▸ List.mem_cons_self⟩
    · obtain ⟨a, p, b, hp, hwp⟩ := hS.exists_rung w (Or.inl (Or.inr hwB))
      exact ⟨a, p, b, rung_up hp, hwp⟩
    · obtain ⟨a, p, b, hp, hwp⟩ := hS.exists_rung w (Or.inr hwC)
      exact ⟨a, p, b, rung_up hp, hwp⟩
  · rintro w (((hwA | hwv) | hwB) | hwC)
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, hm⟩ := hS.exists_step w (Or.inl (Or.inl hwA))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, hm⟩
    · exact ⟨v, v :: R₁.drop m1, b₁, a₂, R₂, b₂, hnewstep, Or.inl (hwv ▸ List.mem_cons_self)⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, hm⟩ := hS.exists_step w (Or.inl (Or.inr hwB))
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, hm⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, hm⟩ := hS.exists_step w (Or.inr hwC)
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, hm⟩
  · intro X Y hXY hdXY hXne hYne
    rcases hXY with hXY | hXY
    · by_cases hvX : v ∈ X
      · by_cases hX' : (X \ {v}).Nonempty
        · have hXA := sdiff_singleton_union_eq hva hXY hdXY hvX
          obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, h1, h2⟩ := hS.exists_step_of_partition (X \ {v}) Y
            (Or.inl hXA) (Set.disjoint_of_subset_left Set.sdiff_subset hdXY) hX' hYne
          exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, h1.imp (·.1) (·.1), h2⟩
        · have ha₂Y : a₂ ∈ Y := (hXY.symm.subset (Or.inl ha₂A)).resolve_left fun h =>
            hX' ⟨a₂, h, fun he => hva (he ▸ ha₂A)⟩
          exact ⟨v, v :: R₁.drop m1, b₁, a₂, R₂, b₂, hnewstep, Or.inl hvX, Or.inl ha₂Y⟩
      · have hvY : v ∈ Y := (hXY.symm.subset (Or.inr rfl)).resolve_left hvX
        by_cases hY' : (Y \ {v}).Nonempty
        · have hYA : X ∪ (Y \ {v}) = A := (Set.union_comm X (Y \ {v})).trans
            (sdiff_singleton_union_eq hva (Set.union_comm Y X ▸ hXY) hdXY.symm hvY)
          obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, h1, h2⟩ := hS.exists_step_of_partition X (Y \ {v})
            (Or.inl hYA) (Set.disjoint_of_subset_right Set.sdiff_subset hdXY) hXne hY'
          exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, h1, h2.imp (·.1) (·.1)⟩
        · have ha₂X : a₂ ∈ X := (hXY.symm.subset (Or.inl ha₂A)).resolve_right fun h =>
            hY' ⟨a₂, h, fun he => hva (he ▸ ha₂A)⟩
          exact ⟨a₂, R₂, b₂, v, v :: R₁.drop m1, b₁, isStep_symm hnewstep, Or.inl ha₂X, Or.inl hvY⟩
    · obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst, h1, h2⟩ :=
        hS.exists_step_of_partition X Y (Or.inr hXY) hdXY hXne hYne
      exact ⟨c₁, P₁, d₁, c₂, P₂, d₂, step_up hst, h1, h2⟩

/-- Adjoining `v` to `A` when `a₂` is its unique neighbour on `R₂` enlarges the staircase,
contradicting maximality. -/
private theorem enlarged_contradiction {V : Type*}
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hint : ∀ x ∈ interior R₀, ¬ G.Adj v x)
    (a₁ b₁ a₂ b₂ : V) (R₁ R₂ : List V) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hn1 : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj v y)
    (hva₂ : G.Adj v a₂) (honly : ∀ y ∈ R₂, G.Adj v y → y = a₂) : False := by
  have hvABC : v ∉ A ∪ B ∪ C := fun h => hv (Set.mem_union_right _ h)
  have hvR0 : v ∉ R₀ := fun h => hv (Set.mem_union_left _ h)
  obtain ⟨m1, hnewstep⟩ := isStep_adjoin_left_vertex hvABC hstep hn1 hva₂ honly
  have hSnew := stepConnected_adjoin_left_vertex hK.1.stepConnected hvABC
    hstep.rung₂.left_mem hnewstep
  have hban := hK.1.isBanister
  have hnotMem : ∀ y ∈ R₀, y ∉ (A ∪ {v}) ∪ B ∪ C := by
    rintro y hy (((h | rfl) | h) | h)
    · exact hban.notMem y hy (Or.inl (Or.inl h))
    · exact hvR0 hy
    · exact hban.notMem y hy (Or.inl (Or.inr h))
    · exact hban.notMem y hy (Or.inr h)
  have hbannew : IsBanister G (A ∪ {v}) C B a₀ R₀ b₀ := by
    refine ⟨hban.isPathFrom, hnotMem,
      ⟨hnotMem a₀ (List.mem_of_mem_head? hban.isPathFrom.head?_eq),
        fun y hy => hy.elim (hban.isLeftStar.complete y) (fun h => h ▸ ha.symm),
        hban.isLeftStar.anticomplete⟩,
      ⟨hnotMem b₀ (List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq),
        hban.isRightStar.complete, ?_⟩, ?_⟩
    · rintro y ((hy | rfl) | hy)
      · exact hban.isRightStar.anticomplete y (Or.inl hy)
      · exact fun hc => hb hc.symm
      · exact hban.isRightStar.anticomplete y (Or.inr hy)
    · rintro y hy z (((hzA | rfl) | hzB) | hzC)
      · exact hban.interior_anticomplete hy (Or.inl (Or.inl hzA))
      · exact fun hc => hint y hy hc.symm
      · exact hban.interior_anticomplete hy (Or.inl (Or.inr hzB))
      · exact hban.interior_anticomplete hy (Or.inr hzC)
  refine hK.2 ⟨A ∪ {v}, C, B, a₀, R₀, b₀, ⟨hSnew, hbannew, hK.1.three_le_length⟩,
    Set.subset_union_left, Set.Subset.rfl, Set.Subset.rfl, (Set.ssubset_iff_of_subset ?_).2
      ⟨v, Or.inl (Or.inl (Or.inr rfl)), hvABC⟩⟩
  rintro z ((h | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A vertex outside a maximal staircase seeing `a₀`, missing `b₀` and `interior R₀`, and seeing
`B ∪ C` is right-diagonal. -/
private theorem body {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (Q₁ Q₂ Q₃ : List V), IsEvenPrism G a b Q₁ Q₂ Q₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hint : ∀ x ∈ interior R₀, ¬ G.Adj v x)
    (hBC : ∃ x ∈ B ∪ C, G.Adj v x) :
    RightDiagonal G A C B a₀ R₀ v := by
  classical
  have hS := hK.1.stepConnected
  have hban := hK.1.isBanister
  have hAB : ∀ x ∈ A, ∀ y ∈ B ∪ C, x ≠ y := by
    rintro x hx y (hy | hy) rfl
    · exact Set.disjoint_left.mp hS.disjoint.1 hx hy
    · exact Set.disjoint_left.mp hS.disjoint.2.1 hx hy
  have good_adj : ∀ (c₁ d₁ c₂ d₂ : V) (P₁ P₂ : List V), IsStep G A C B c₁ P₁ d₁ c₂ P₂ d₂ →
      (∃ y ∈ P₁, y ≠ c₁ ∧ G.Adj v y) → G.Adj v d₁ ∧ G.Adj v d₂ := by
    intro c₁ d₁ c₂ d₂ P₁ P₂ hst hn1
    obtain ⟨w, hwP₁, hwc₁, hvw⟩ := id hn1
    obtain ⟨y, hyP₂, hvy⟩ := exists_neighbour_on_second_rung G hG hK4 hprism A C B a₀ b₀ R₀ hban
      v hv ha c₁ d₁ c₂ d₂ P₁ P₂ hst w hwP₁ hwc₁ hvw
    by_cases hn2 : ∃ z ∈ P₂, z ≠ c₂ ∧ G.Adj v z
    · exact adj_b1_b2 G hG A C B a₀ b₀ R₀ hban v ha hb c₁ d₁ c₂ d₂ P₁ P₂ hst hn1 hn2
    · push Not at hn2
      have honly : ∀ z ∈ P₂, G.Adj v z → z = c₂ := fun z hz hadj =>
        by_contra fun hne => hn2 z hz hne hadj
      exact (enlarged_contradiction G A C B a₀ b₀ R₀ hK v hv ha hb hint
        c₁ d₁ c₂ d₂ P₁ P₂ hst hn1 (honly y hyP₂ hvy ▸ hvy) honly).elim
  obtain ⟨w, hwBC, hvw⟩ := hBC
  obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hst0, hm0⟩ :=
    hS.exists_step w (hwBC.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  obtain ⟨e₁, f₁, e₂, f₂, Q₁, Q₂, hstg, hng⟩ :
      ∃ (e₁ f₁ e₂ f₂ : V) (Q₁ Q₂ : List V), IsStep G A C B e₁ Q₁ f₁ e₂ Q₂ f₂ ∧
        ∃ y ∈ Q₁, y ≠ e₁ ∧ G.Adj v y :=
    hm0.elim
      (fun h => ⟨c₁, d₁, c₂, d₂, P₁, P₂, hst0, w, h,
        fun hc => hAB c₁ hst0.rung₁.left_mem w hwBC hc.symm, hvw⟩)
      (fun h => ⟨c₂, d₂, c₁, d₁, P₂, P₁, isStep_symm hst0, w, h,
        fun hc => hAB c₂ hst0.rung₂.left_mem w hwBC hc.symm, hvw⟩)
  obtain ⟨hadjf₁, -⟩ := good_adj e₁ f₁ e₂ f₂ Q₁ Q₂ hstg hng
  refine ⟨hv, fun x hx => ?_⟩
  rcases hx with hxB | rfl
  · by_contra hnadj
    let X : Set V := {z : V | z ∈ B ∧ G.Adj v z}
    let Y : Set V := {z : V | z ∈ B ∧ ¬ G.Adj v z}
    have hXY : X ∪ Y = B := Set.Subset.antisymm (fun _ hz => hz.elim (·.1) (·.1)) fun z hz =>
      (em (G.Adj v z)).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
    have hdXY : Disjoint X Y := Set.disjoint_left.mpr fun _ hzX hzY => hzY.2 hzX.2
    obtain ⟨g₁, S₁, h₁, g₂, S₂, h₂, hst2, hx1, hx2⟩ := hS.exists_step_of_partition X Y (Or.inr hXY)
      hdXY ⟨f₁, hstg.rung₁.right_mem, hadjf₁⟩ ⟨x, hxB, hnadj⟩
    have hh₁X : h₁ ∈ X := hx1.resolve_left fun h =>
      Set.disjoint_left.mp hS.disjoint.1 hst2.rung₁.left_mem (hXY.subset (Or.inl h))
    have hh₂Y : h₂ ∈ Y := hx2.resolve_left fun h =>
      Set.disjoint_left.mp hS.disjoint.1 hst2.rung₂.left_mem (hXY.subset (Or.inr h))
    exact hh₂Y.2 (good_adj g₁ h₁ g₂ h₂ S₁ S₂ hst2
      ⟨h₁, (isPathFrom_ends_mem hst2.rung₁.isPathFrom).2,
        fun hc => hAB g₁ hst2.rung₁.left_mem h₁ (Or.inl hst2.rung₁.right_mem) hc.symm, hh₁X.2⟩).2
  · exact ha

/-- For a maximal staircase, a vertex outside it that sees `a₀`, misses `b₀`, has no neighbour in
the interior of the banister, and has a neighbour in `B ∪ C`, is right-diagonal. -/
theorem rightDiagonal_of_adj_left_end_off_banister {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ staircaseVertices A C B R₀)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀)
    (hint : ∀ x ∈ interior R₀, ¬ G.Adj v x)
    (hBC : ∃ x ∈ B ∪ C, G.Adj v x) :
    RightDiagonal G A C B a₀ R₀ v :=
  open scoped Classical in
  body G hG hK4 hprism A C B a₀ b₀ R₀ hK v hv ha hb hint hBC

end PaperLib.PerfectGraph
