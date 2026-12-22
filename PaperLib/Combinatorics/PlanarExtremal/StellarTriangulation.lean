module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Plane Triangulations and One-Face Stellar Subdivision

Develops combinatorial plane triangulations (`SimpleGraph.PlanarRotation.IsTriangularRotation`),
Euler's edge and face counts (`3n - 6` edges and `2n - 4` triangular faces), topological planarity,
triangular-face dart extraction, base-case triangulations (`K_3`, `K_4`, and non-triangular `C_4`),
one-face stellar subdivision (`SimpleGraph.stellarSubdivide`,
`SimpleGraph.PlanarRotation.stellarSubdivide`), and constructive existence of connected
$3$-vertex-connected plane triangulations of every order $n \ge 4$.

## Main declarations

* `SimpleGraph.PlanarRotation.IsTriangularRotation`,
  `SimpleGraph.PlanarRotation.IsTriangularRotation.ncard_edgeSet_add_six`,
  `SimpleGraph.PlanarRotation.IsTriangularRotation.orbitCount_facePerm_add_four`,
  `SimpleGraph.PlanarRotation.IsTriangularRotation.isTopologicallyPlanar`,
  `SimpleGraph.PlanarRotation.IsTriangularRotation.exists_triangular_face_dart`.
* `SimpleGraph.stellarSubdivide`, `SimpleGraph.PlanarRotation.stellarSubdivide`,
  `SimpleGraph.exists_triangulation_planarRotation`.

## References

* Daniel W. Cranston, Bernard Lidický, Xiaonan Liu, Abhinav Shantanam, *Planar Tur\'{a}n Numbers
  of Cycles: A Counterexample*, arXiv:2110.02043 (2021) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Triangular Planar Rotations and Base Cases -/

section TriangularRotation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A planar rotation system `P : G.PlanarRotation` is *triangular* if every boundary face cycle of
`P.facePerm` has minimal period `3`. -/
@[expose]
def PlanarRotation.IsTriangularRotation (P : G.PlanarRotation) : Prop :=
  ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3

/-- Definitional expansion of `SimpleGraph.PlanarRotation.IsTriangularRotation`. -/
theorem PlanarRotation.isTriangularRotation_def (P : G.PlanarRotation) :
    P.IsTriangularRotation = ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3 := rfl

@[simp, grind =]
theorem PlanarRotation.isTriangularRotation_iff {P : G.PlanarRotation} :
    P.IsTriangularRotation ↔ ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3 := Iff.rfl

private lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (y : β) :
    Function.minimalPeriod (e.permCongr σ) y = Function.minimalPeriod σ (e.symm y) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hz : e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
    simpa only [Equiv.permCongrHom_coe] using map_pow e.permCongrHom σ n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, ← hz,
    Equiv.permCongr_apply]
  exact ⟨fun h ↦ e.injective (by rwa [e.apply_symm_apply]),
    fun h ↦ by rw [h, e.apply_symm_apply]⟩

/-- Graph isomorphisms preserve `PlanarRotation.IsTriangularRotation` via `PlanarRotation.ofIso`. -/
theorem PlanarRotation.IsTriangularRotation.ofIso {P : G.PlanarRotation}
    (hP : P.IsTriangularRotation) (e : G ≃g H) :
    (P.ofIso e).IsTriangularRotation := by
  intro d
  let ed : G.Dart ≃ H.Dart := isoDartEquiv e
  have hface : (P.ofIso e).facePerm = ed.permCongr P.facePerm := by
    apply Equiv.ext; intro x; apply Dart.ext; apply Prod.ext <;> rfl
  rw [hface, minimalPeriod_permCongr]
  exact hP _

/-- In a triangular planar rotation `P`, applying `P.facePerm` three times returns every dart `d` to
itself (even on infinite vertex types, since minimal period `3` implies periodicity). -/
theorem PlanarRotation.IsTriangularRotation.facePerm_apply_three {P : G.PlanarRotation}
    (hP : P.IsTriangularRotation) (d : G.Dart) :
    P.facePerm (P.facePerm (P.facePerm d)) = d := by
  have hfix : (P.facePerm ^ Function.minimalPeriod P.facePerm d) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  rw [hP d] at hfix
  simpa only [pow_succ, pow_zero, Perm.one_apply, Perm.mul_apply] using hfix

/-- Every dart `d` in a triangular planar rotation `P` bounds a triangle of three pairwise distinct,
mutually adjacent vertices `d.fst`, `d.snd`, and `(P.facePerm d).fst`. -/
theorem PlanarRotation.IsTriangularRotation.triangle_of_dart {P : G.PlanarRotation}
    (hP : P.IsTriangularRotation) (d : G.Dart) :
    (P.facePerm (P.facePerm d)).fst = d.snd ∧
      G.Adj d.fst d.snd ∧ G.Adj (P.facePerm d).fst d.fst ∧ G.Adj d.snd (P.facePerm d).fst ∧
      d.fst ≠ d.snd ∧ d.fst ≠ (P.facePerm d).fst ∧ d.snd ≠ (P.facePerm d).fst := by
  set d₁ := P.facePerm d
  set d₂ := P.facePerm d₁
  have hd₃ : P.facePerm d₂ = d := hP.facePerm_apply_three d
  have hsnd₂ : d.snd = d₂.fst := by
    have h := P.facePerm_snd d₂
    rwa [hd₃] at h
  have h01 : G.Adj d.fst d.snd := d.adj
  have h10 : G.Adj d₁.fst d.fst := P.facePerm_snd d ▸ d₁.adj
  have h21 : G.Adj d.snd d₁.fst := hsnd₂ ▸ (P.facePerm_snd d₁ ▸ d₂.adj)
  exact ⟨hsnd₂.symm, h01, h10, h21, h01.ne, h10.ne.symm, h21.ne⟩

/-- If every face cycle of `P` has minimal period at most `k`, then `2 * E ≤ k * F`. -/
private lemma face_upper_bound_of_max_len [Finite V] (P : G.PlanarRotation) (k : ℕ)
    (hlen : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d ≤ k) :
    2 * G.edgeSet.ncard ≤ k * orbitCount P.facePerm := by
  cases nonempty_fintype V
  classical
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid P.facePerm)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hle : ∑ q : Quotient (SameCycle.setoid P.facePerm),
        (Finset.univ.filter fun d : G.Dart ↦
          Quotient.mk (SameCycle.setoid P.facePerm) d = q).card ≤
      ∑ _q : Quotient (SameCycle.setoid P.facePerm), k := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    set m := Function.minimalPeriod P.facePerm d
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (P.facePerm.injective.mem_periodicPts d)
    let img : Finset G.Dart := (Finset.range m).image (fun i ↦ (P.facePerm ^ i) d)
    have hsub : Finset.univ.filter (fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧) ⊆ img := by
      intro x hx
      have hsc : P.facePerm.SameCycle d x :=
        Perm.SameCycle.symm (Quotient.exact (Finset.mem_filter.mp hx).2)
      obtain ⟨r, rfl⟩ := hsc.exists_nat_pow_eq
      refine Finset.mem_image.mpr ⟨r % m, Finset.mem_range.mpr (Nat.mod_lt r hm_pos), ?_⟩
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.facePerm) (x := d) (n := r)
      simpa only [Perm.coe_pow] using hmod
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]; exact hlen d))
  rw [← hsum, Finset.card_univ, G.dart_card_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ k] at hle
  rw [orbitCount_def, Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hle

/-- In any finite triangular planar rotation `P`, `3 * orbitCount P.facePerm = 2 * |E(G)|`. -/
theorem PlanarRotation.IsTriangularRotation.three_mul_orbitCount_facePerm [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) :
    3 * orbitCount P.facePerm = 2 * G.edgeSet.ncard :=
  le_antisymm (P.face_bound_of_min_len 3 fun d ↦ (hP d).symm.le)
    (face_upper_bound_of_max_len P 3 fun d ↦ (hP d).le)

/-- For a finite connected simple graph `G` with `3 ≤ Nat.card V` and a triangular planar rotation
`P`, Euler's formula gives `|E(G)| + 6 = 3 * |V|` and `orbitCount P.facePerm + 4 = 2 * |V|`. -/
theorem PlanarRotation.IsTriangularRotation.ncard_edgeSet_and_orbitCount_facePerm [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 = 3 * Nat.card V ∧
      orbitCount P.facePerm + 4 = 2 * Nat.card V := by
  cases nonempty_fintype V
  have hcard' : 3 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hconn.preconnected v u
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
  have heu := P.euler_formula hnoiso
  have h3F := hP.three_mul_orbitCount_facePerm
  rw [Nat.card_eq_fintype_card]
  omega

/-- Edge count `|E(G)| + 6 = 3 * |V|` of a finite connected triangular planar rotation on at least
`3` vertices. -/
theorem PlanarRotation.IsTriangularRotation.ncard_edgeSet_add_six [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 = 3 * Nat.card V :=
  (hP.ncard_edgeSet_and_orbitCount_facePerm hconn hcard).1

/-- Face count `orbitCount P.facePerm + 4 = 2 * |V|` of a finite connected triangular planar
rotation on at least `3` vertices. -/
theorem PlanarRotation.IsTriangularRotation.orbitCount_facePerm_add_four [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    orbitCount P.facePerm + 4 = 2 * Nat.card V :=
  (hP.ncard_edgeSet_and_orbitCount_facePerm hconn hcard).2

/-- Every finite connected graph on at least `3` vertices admitting a `PlanarRotation` is
topologically planar. -/
theorem PlanarRotation.isTopologicallyPlanar [Finite V]
    (P : G.PlanarRotation) (hconn : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.IsTopologicallyPlanar := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn.preconnected u v
  have hne : Nonempty G.Dart := by
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw _ => exact ⟨⟨(u, w), hvw⟩⟩
  exact (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr (P.isWagnerPlanar hconn hne)

/-- Every finite connected graph on at least `3` vertices admitting a triangular planar rotation is
topologically planar. -/
theorem PlanarRotation.IsTriangularRotation.isTopologicallyPlanar [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    G.IsTopologicallyPlanar := by
  have hedge := hP.ncard_edgeSet_add_six hconn hcard
  have hpos : 0 < G.edgeSet.ncard := by omega
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp hpos
  induction e using Sym2.ind with
  | _ u v =>
    have hne : Nonempty G.Dart := ⟨⟨(u, v), G.mem_edgeSet.mp he⟩⟩
    exact (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr (P.isWagnerPlanar hconn hne)

/-- Every finite connected graph on at least `3` vertices admitting a triangular planar rotation
has a dart `d₀` bounding a triangular face whose three vertices are pairwise distinct. -/
theorem PlanarRotation.IsTriangularRotation.exists_triangular_face_dart [Finite V]
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) :
    ∃ d₀ : G.Dart, (P.facePerm ^ 3) d₀ = d₀ ∧
      (P.facePerm d₀).fst ≠ d₀.fst ∧ (P.facePerm d₀).fst ≠ d₀.snd := by
  have hE := hP.ncard_edgeSet_add_six hconn hcard
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.edgeSet.ncard ≠ 0)
  induction e using Sym2.ind with
  | _ u v =>
    let d₀ : G.Dart := ⟨(u, v), he⟩
    have h3 : (P.facePerm ^ 3) d₀ = d₀ := by
      simpa only [pow_succ, pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply] using
        hP.facePerm_apply_three d₀
    obtain ⟨_, _, _, _, _, hne₁, hne₂⟩ := hP.triangle_of_dart d₀
    exact ⟨d₀, h3, hne₁.symm, hne₂.symm⟩

end TriangularRotation

/-! ### 2. One-Face Stellar Subdivision -/

section StellarSubdivide

variable {V : Type*}

/-- *One-face stellar subdivision* of a simple graph `G` at vertices `a, b, c : V`: adds a new
apex vertex `none : Option V` adjacent to `some a`, `some b`, and `some c`, while keeping all
existing edges of `G` on `some '' Set.univ`. -/
@[expose]
def stellarSubdivide (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some u, some v => G.Adj u v
    | none, some v => v = a ∨ v = b ∨ v = c
    | some u, none => u = a ∨ u = b ∨ u = c
    | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h; exacts [h, h, h, h.symm]⟩
  loopless := ⟨by rintro (_ | u) h; exacts [h, G.loopless.irrefl u h]⟩

/-- Definitional expansion of `SimpleGraph.stellarSubdivide`. -/
theorem stellarSubdivide_def (G : SimpleGraph V) (a b c : V) :
    stellarSubdivide G a b c =
      SimpleGraph.mk
        (fun x y : Option V ↦
          match x, y with
          | some u, some v => G.Adj u v
          | none, some v => v = a ∨ v = b ∨ v = c
          | some u, none => u = a ∨ u = b ∨ u = c
          | none, none => False)
        ⟨by rintro (_ | u) (_ | v) h; exacts [h, h, h, h.symm]⟩
        ⟨by rintro (_ | u) h; exacts [h, G.loopless.irrefl u h]⟩ := rfl

@[simp, grind =]
theorem stellarSubdivide_adj_some_some {G : SimpleGraph V} {a b c u v : V} :
    (stellarSubdivide G a b c).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem stellarSubdivide_adj_none_some {G : SimpleGraph V} {a b c v : V} :
    (stellarSubdivide G a b c).Adj none (some v) ↔ v = a ∨ v = b ∨ v = c := Iff.rfl

@[simp, grind =]
theorem stellarSubdivide_adj_some_none {G : SimpleGraph V} {a b c u : V} :
    (stellarSubdivide G a b c).Adj (some u) none ↔ u = a ∨ u = b ∨ u = c := Iff.rfl

/-- The newly inserted vertex `none` in `stellarSubdivide G a b c` is not adjacent to itself. -/
theorem stellarSubdivide_adj_none_none {G : SimpleGraph V} {a b c : V} :
    ¬ (stellarSubdivide G a b c).Adj none none := id

private def fin6Rev : Perm (Fin 6) where
  toFun
    | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  invFun
    | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def fin6HubRot : Perm (Fin 6) where
  toFun
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 3
  invFun
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 3 | 5 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma orbitCount_fin6HubRot : orbitCount fin6HubRot = 4 := by
  have h1 : fin6HubRot =
      ([(3, 4), (3, 5)].reverse.map (Function.uncurry Equiv.swap)).prod := by
    ext x; fin_cases x <;> decide
  have hf : ([(3, 4), (3, 5)] : List (Fin 6 × Fin 6)).IsSwapForest := by
    simp only [List.isSwapForest_cons, List.isSwapForest_nil]
    refine ⟨⟨trivial, ?_, by decide⟩, ?_, by decide⟩ <;> decide
  have hc := hf.orbitCount_add_length
  rw [← h1, Nat.card_fin] at hc
  simpa using hc

private lemma orbitCount_fin6Rev : orbitCount fin6Rev = 3 := by
  have h1 : fin6Rev =
      ([(0, 3), (1, 4), (2, 5)].reverse.map (Function.uncurry Equiv.swap)).prod := by
    ext x; fin_cases x <;> decide
  have hf : ([(0, 3), (1, 4), (2, 5)] : List (Fin 6 × Fin 6)).IsSwapForest := by
    simp only [List.isSwapForest_cons, List.isSwapForest_nil]
    refine ⟨⟨⟨trivial, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩ <;> decide
  have hc := hf.orbitCount_add_length
  rw [← h1, Nat.card_fin] at hc
  simpa using hc

private noncomputable def stellarDartToSum [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (d : (stellarSubdivide G a b c).Dart) : G.Dart ⊕ Fin 6 :=
  match d with
  | ⟨(some u, some v), h⟩ => Sum.inl ⟨(u, v), h⟩
  | ⟨(some u, none), _⟩ =>
      if u = a then Sum.inr 0 else if u = b then Sum.inr 1 else Sum.inr 2
  | ⟨(none, some v), _⟩ =>
      if v = a then Sum.inr 3 else if v = b then Sum.inr 4 else Sum.inr 5
  | ⟨(none, none), h⟩ => h.elim

private def stellarDartFromSum {G : SimpleGraph V} {a b c : V}
    (s : G.Dart ⊕ Fin 6) : (stellarSubdivide G a b c).Dart :=
  match s with
  | Sum.inl d => ⟨(some d.fst, some d.snd), d.adj⟩
  | Sum.inr 0 => ⟨(some a, none), Or.inl rfl⟩
  | Sum.inr 1 => ⟨(some b, none), Or.inr (Or.inl rfl)⟩
  | Sum.inr 2 => ⟨(some c, none), Or.inr (Or.inr rfl)⟩
  | Sum.inr 3 => ⟨(none, some a), Or.inl rfl⟩
  | Sum.inr 4 => ⟨(none, some b), Or.inr (Or.inl rfl)⟩
  | Sum.inr 5 => ⟨(none, some c), Or.inr (Or.inr rfl)⟩

private noncomputable def stellarDartEquiv [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (stellarSubdivide G a b c).Dart ≃ G.Dart ⊕ Fin 6 where
  toFun := stellarDartToSum
  invFun := stellarDartFromSum
  left_inv := by
    rintro ⟨⟨_ | u, _ | v⟩, h⟩
    · exact h.elim
    · rcases h with rfl | rfl | rfl
      · simp [stellarDartToSum, stellarDartFromSum]
      · simp [stellarDartToSum, stellarDartFromSum, hab.symm]
      · simp [stellarDartToSum, stellarDartFromSum, hca, hbc.symm]
    · rcases h with rfl | rfl | rfl
      · simp [stellarDartToSum, stellarDartFromSum]
      · simp [stellarDartToSum, stellarDartFromSum, hab.symm]
      · simp [stellarDartToSum, stellarDartFromSum, hca, hbc.symm]
    · rfl
  right_inv := by
    rintro (d | i)
    · cases d; rfl
    · fin_cases i
      · simp [stellarDartToSum, stellarDartFromSum]
      · simp [stellarDartToSum, stellarDartFromSum, hab.symm]
      · simp [stellarDartToSum, stellarDartFromSum, hca, hbc.symm]
      · simp [stellarDartToSum, stellarDartFromSum]
      · simp [stellarDartToSum, stellarDartFromSum, hab.symm]
      · simp [stellarDartToSum, stellarDartFromSum, hca, hbc.symm]

private lemma dartRev_stellarSubdivide [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (stellarDartEquiv hab hbc hca).permCongr (dartRev (stellarSubdivide G a b c)) =
      Perm.sumCongr (dartRev G) fin6Rev := by
  apply Equiv.ext
  rintro (d | i)
  · cases d; rfl
  · fin_cases i
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev]
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev, hab.symm]
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev, hca,
        hbc.symm]
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev]
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev, hab.symm]
    · simp [stellarDartEquiv, stellarDartToSum, stellarDartFromSum, Dart.symm, fin6Rev, hca,
        hbc.symm]

private noncomputable def stellarSumRot [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) (d₀ : G.Dart) : Perm (G.Dart ⊕ Fin 6) :=
  let d₁ := P.facePerm d₀
  let d₂ := P.facePerm d₁
  Equiv.swap (Sum.inl (P.rot d₀)) (Sum.inr 0) *
    (Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1) *
      (Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2) *
        Perm.sumCongr P.rot fin6HubRot))

private lemma stellarSumRot_apply [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (h01 : d₀ ≠ P.facePerm d₀) (h12 : P.facePerm d₀ ≠ P.facePerm (P.facePerm d₀))
    (h02 : d₀ ≠ P.facePerm (P.facePerm d₀)) :
    let d₁ := P.facePerm d₀
    let d₂ := P.facePerm d₁
    stellarSumRot P d₀ (Sum.inl d₀) = Sum.inr 0 ∧
      stellarSumRot P d₀ (Sum.inr 0) = Sum.inl (P.rot d₀) ∧
      stellarSumRot P d₀ (Sum.inl d₂) = Sum.inr 1 ∧
      stellarSumRot P d₀ (Sum.inr 1) = Sum.inl (P.rot d₂) ∧
      stellarSumRot P d₀ (Sum.inl d₁) = Sum.inr 2 ∧
      stellarSumRot P d₀ (Sum.inr 2) = Sum.inl (P.rot d₁) ∧
      stellarSumRot P d₀ (Sum.inr 3) = Sum.inr 4 ∧
      stellarSumRot P d₀ (Sum.inr 4) = Sum.inr 5 ∧
      stellarSumRot P d₀ (Sum.inr 5) = Sum.inr 3 ∧
      ∀ d : G.Dart, d ≠ d₀ → d ≠ d₁ → d ≠ d₂ →
        stellarSumRot P d₀ (Sum.inl d) = Sum.inl (P.rot d) := by
  intro d₁ d₂
  have hr02 : P.rot d₀ ≠ P.rot d₂ := P.rot.injective.ne h02
  have hr01 : P.rot d₀ ≠ P.rot d₁ := P.rot.injective.ne h01
  have hr21 : P.rot d₂ ≠ P.rot d₁ := P.rot.injective.ne h12.symm
  have h3sw : ∀ (x : G.Dart ⊕ Fin 6), x ≠ Sum.inl (P.rot d₀) → x ≠ Sum.inr 0 →
      x ≠ Sum.inl (P.rot d₂) → x ≠ Sum.inr 1 → x ≠ Sum.inl (P.rot d₁) → x ≠ Sum.inr 2 →
      Equiv.swap (Sum.inl (P.rot d₀)) (Sum.inr (0 : Fin 6))
        (Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1)
          (Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2) x)) = x := by
    intro x ha0 hb0 ha2 hb2 ha1 hb1
    rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1, Equiv.swap_apply_of_ne_of_ne ha2 hb2,
      Equiv.swap_apply_of_ne_of_ne ha0 hb0]
  have heval_inl : ∀ d : G.Dart, stellarSumRot P d₀ (Sum.inl d) =
      Equiv.swap (Sum.inl (P.rot d₀)) (Sum.inr 0)
        (Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1)
          (Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2)
            (Sum.inl (P.rot d)))) := fun _ ↦ rfl
  have heval_inr : ∀ j : Fin 6, stellarSumRot P d₀ (Sum.inr j) =
      Equiv.swap (Sum.inl (P.rot d₀)) (Sum.inr 0)
        (Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1)
          (Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2)
            (Sum.inr (fin6HubRot j)))) := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval_inl,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr01) Sum.inl_ne_inr,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr02) Sum.inl_ne_inr,
      Equiv.swap_apply_left]
  · rw [heval_inr]
    have h0 : fin6HubRot 0 = 0 := rfl
    rw [h0, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
      Equiv.swap_apply_right]
  · rw [heval_inl,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr21) Sum.inl_ne_inr,
      Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
  · rw [heval_inr]
    have h1 : fin6HubRot 1 = 1 := rfl
    rw [h1, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr02.symm) Sum.inl_ne_inr]
  · rw [heval_inl, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
  · rw [heval_inr]
    have h2 : fin6HubRot 2 = 2 := rfl
    rw [h2, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr21.symm) Sum.inl_ne_inr,
      Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne hr01.symm) Sum.inl_ne_inr]
  · rw [heval_inr]
    have h3 : fin6HubRot 3 = 4 := rfl
    rw [h3]
    exact h3sw (Sum.inr 4) Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
  · rw [heval_inr]
    have h4 : fin6HubRot 4 = 5 := rfl
    rw [h4]
    exact h3sw (Sum.inr 5) Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
  · rw [heval_inr]
    have h5 : fin6HubRot 5 = 3 := rfl
    rw [h5]
    exact h3sw (Sum.inr 3) Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
      Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
  · intro d hd0 hd1 hd2
    rw [heval_inl]
    exact h3sw (Sum.inl (P.rot d))
      (Sum.inl_injective.ne (P.rot.injective.ne hd0)) Sum.inl_ne_inr
      (Sum.inl_injective.ne (P.rot.injective.ne hd2)) Sum.inl_ne_inr
      (Sum.inl_injective.ne (P.rot.injective.ne hd1)) Sum.inl_ne_inr

private lemma orbitCount_stellarSumRot [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart} :
    orbitCount (stellarSumRot P d₀) = orbitCount P.rot + 1 := by
  cases nonempty_fintype V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  set d₁ := P.facePerm d₀
  set d₂ := P.facePerm d₁
  let factors : List ((G.Dart ⊕ Fin 6) × (G.Dart ⊕ Fin 6)) :=
    [(Sum.inl (P.rot d₀), Sum.inr 0), (Sum.inl (P.rot d₂), Sum.inr 1),
      (Sum.inl (P.rot d₁), Sum.inr 2)]
  have hprod : (factors.map (Function.uncurry Equiv.swap)).prod *
      Perm.sumCongr P.rot fin6HubRot = stellarSumRot P d₀ := by
    simp [factors, stellarSumRot, d₁, d₂, mul_assoc]
  have hf : factors.IsSwapForest := by
    simp only [factors, List.isSwapForest_cons, List.isSwapForest_nil, List.reverse_nil,
      List.map_nil, List.prod_nil, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, Function.uncurry_apply_pair,
      one_mul]
    refine ⟨⟨⟨trivial, rfl, Sum.inl_ne_inr⟩, ?_, Sum.inl_ne_inr⟩, ?_, Sum.inl_ne_inr⟩
    · exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))
    · rw [Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
  have hfix : ∀ factor ∈ factors,
      Perm.sumCongr P.rot fin6HubRot factor.2 = factor.2 := by
    rintro factor hf_mem
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hf_mem
    rcases hf_mem with rfl | rfl | rfl <;> rfl
  have hc := hf.orbitCount_prod_mul_add_length (Perm.sumCongr P.rot fin6HubRot) hfix
  rw [hprod, Perm.orbitCount_sumCongr, orbitCount_fin6HubRot] at hc
  have hlen : factors.length = 3 := rfl
  omega

private lemma stellarSumFacePerm_spec [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀)
    (h01 : d₀ ≠ P.facePerm d₀) (h12 : P.facePerm d₀ ≠ P.facePerm (P.facePerm d₀))
    (h02 : d₀ ≠ P.facePerm (P.facePerm d₀)) :
    let d₁ := P.facePerm d₀
    let d₂ := P.facePerm d₁
    let F' := Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀
    F' (Sum.inl d₀) = Sum.inr 3 ∧ F' (Sum.inr 3) = Sum.inr 1 ∧ F' (Sum.inr 1) = Sum.inl d₀ ∧
      F' (Sum.inl d₂) = Sum.inr 4 ∧ F' (Sum.inr 4) = Sum.inr 2 ∧ F' (Sum.inr 2) = Sum.inl d₂ ∧
      F' (Sum.inl d₁) = Sum.inr 5 ∧ F' (Sum.inr 5) = Sum.inr 0 ∧ F' (Sum.inr 0) = Sum.inl d₁ ∧
      ∀ d : G.Dart, d ≠ d₀ → d ≠ d₁ → d ≠ d₂ → F' (Sum.inl d) = Sum.inl (P.facePerm d) := by
  intro d₁ d₂ F'
  obtain ⟨hr0, hri0, hr2, hri1, hr1, hri2, hr3, hr4, hr5, hrd⟩ :=
    stellarSumRot_apply P h01 h12 h02
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inl d₀)) = _
    rw [hr0]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 3)) = _
    rw [hr3]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 1)) = _
    rw [hri1]; exact congrArg Sum.inl htri
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inl d₂)) = _
    rw [hr2]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 4)) = _
    rw [hr4]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 2)) = _
    rw [hri2]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inl d₁)) = _
    rw [hr1]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 5)) = _
    rw [hr5]; rfl
  · change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inr 0)) = _
    rw [hri0]; rfl
  · intro d hd0 hd1 hd2
    change Perm.sumCongr (dartRev G) fin6Rev (stellarSumRot P d₀ (Sum.inl d)) = _
    rw [hrd d hd0 hd1 hd2]; rfl

private lemma orbitCount_stellarSumFacePerm [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀)
    (h01 : d₀ ≠ P.facePerm d₀) (h12 : P.facePerm d₀ ≠ P.facePerm (P.facePerm d₀))
    (h02 : d₀ ≠ P.facePerm (P.facePerm d₀)) :
    orbitCount (Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀) =
      orbitCount P.facePerm + 2 := by
  cases nonempty_fintype V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  set d₁ := P.facePerm d₀
  set d₂ := P.facePerm d₁
  set F' := Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀
  obtain ⟨hf0, hfi3, hfi1, hf2, hfi4, hfi2, hf1, hfi5, hfi0, hfd⟩ :=
    stellarSumFacePerm_spec P htri h01 h12 h02
  set σ₁ := Equiv.swap d₀ d₁ * P.facePerm
  have hσ₁_cyc : P.facePerm.SameCycle d₀ d₁ := ⟨1, rfl⟩
  have hσ₁_cnt : orbitCount σ₁ = orbitCount P.facePerm + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle h01 hσ₁_cyc
  set σ₂ := Equiv.swap d₁ d₂ * σ₁
  have hσ₁_1 : σ₁ d₁ = d₂ := by
    change Equiv.swap d₀ d₁ d₂ = d₂
    exact Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm
  have hσ₂_cyc : σ₁.SameCycle d₁ d₂ := ⟨1, hσ₁_1⟩
  have hσ₂_cnt : orbitCount σ₂ = orbitCount σ₁ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle h12 hσ₂_cyc
  have hσ₂_apply : σ₂ d₀ = d₀ ∧ σ₂ d₁ = d₁ ∧ σ₂ d₂ = d₂ ∧
      ∀ d : G.Dart, d ≠ d₀ → d ≠ d₁ → d ≠ d₂ → σ₂ d = P.facePerm d := by
    have hσ₁_0 : σ₁ d₀ = d₀ := by change Equiv.swap d₀ d₁ d₁ = d₀; simp
    have hσ₁_2 : σ₁ d₂ = d₁ := by
      change Equiv.swap d₀ d₁ (P.facePerm d₂) = d₁
      rw [htri, Equiv.swap_apply_left]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Equiv.swap d₁ d₂ (σ₁ d₀) = d₀
      rw [hσ₁_0, Equiv.swap_apply_of_ne_of_ne h01 h02]
    · change Equiv.swap d₁ d₂ (σ₁ d₁) = d₁
      rw [hσ₁_1, Equiv.swap_apply_right]
    · change Equiv.swap d₁ d₂ (σ₁ d₂) = d₂
      rw [hσ₁_2, Equiv.swap_apply_left]
    · intro d hd0 hd1 hd2
      have hfd0 : P.facePerm d ≠ d₀ := fun h ↦ hd2 (P.facePerm.injective (h.trans htri.symm))
      have hfd1 : P.facePerm d ≠ d₁ := P.facePerm.injective.ne hd0
      have hfd2 : P.facePerm d ≠ d₂ := P.facePerm.injective.ne hd1
      change Equiv.swap d₁ d₂ (Equiv.swap d₀ d₁ (P.facePerm d)) = P.facePerm d
      rw [Equiv.swap_apply_of_ne_of_ne hfd0 hfd1, Equiv.swap_apply_of_ne_of_ne hfd1 hfd2]
  let τ₆ : Perm (Fin 6) := Equiv.swap 3 1 * (Equiv.swap 4 2 * Equiv.swap 5 0)
  have hτ₆_cnt : orbitCount τ₆ = 3 := by
    have h1 : τ₆ =
        ([(3, 1), (4, 2), (5, 0)].reverse.map (Function.uncurry Equiv.swap)).prod := by
      ext x; fin_cases x <;> decide
    have hf : ([(3, 1), (4, 2), (5, 0)] : List (Fin 6 × Fin 6)).IsSwapForest := by
      simp only [List.isSwapForest_cons, List.isSwapForest_nil]
      refine ⟨⟨⟨trivial, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩ <;> decide
    have hc := hf.orbitCount_add_length
    rw [← h1, Nat.card_fin] at hc
    simpa using hc
  let factors : List ((G.Dart ⊕ Fin 6) × (G.Dart ⊕ Fin 6)) :=
    [(Sum.inr 1, Sum.inl d₀), (Sum.inr 2, Sum.inl d₂), (Sum.inr 0, Sum.inl d₁)]
  have hsw_prod : (factors.reverse.map (Function.uncurry Equiv.swap)).prod =
      Equiv.swap (Sum.inr 0) (Sum.inl d₁) *
        (Equiv.swap (Sum.inr 2) (Sum.inl d₂) * Equiv.swap (Sum.inr 1) (Sum.inl d₀)) := by
    simp [factors]
  have hf : factors.IsSwapForest := by
    simp only [factors, List.isSwapForest_cons, List.isSwapForest_nil, List.reverse_nil,
      List.map_nil, List.prod_nil, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, Function.uncurry_apply_pair,
      one_mul]
    refine ⟨⟨⟨trivial, rfl, Sum.inr_ne_inl⟩, ?_, Sum.inr_ne_inl⟩, ?_, Sum.inr_ne_inl⟩
    · exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h12.symm)
    · rw [Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h02),
        Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h01)]
  have hfix : ∀ factor ∈ factors, Perm.sumCongr σ₂ τ₆ factor.2 = factor.2 := by
    rintro factor hmem
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact congrArg Sum.inl hσ₂_apply.1
    · exact congrArg Sum.inl hσ₂_apply.2.2.1
    · exact congrArg Sum.inl hσ₂_apply.2.1
  have hc := hf.orbitCount_mul_add_length (Perm.sumCongr σ₂ τ₆) hfix
  have heq_F' : Perm.sumCongr σ₂ τ₆ * (factors.reverse.map (Function.uncurry Equiv.swap)).prod =
      F' := by
    rw [hsw_prod]
    apply Equiv.ext
    rintro (d | i)
    · simp only [Perm.mul_apply]
      by_cases hd0 : d = d₀
      · subst hd0
        rw [Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl, hf0]
        exact congrArg Sum.inr (by decide)
      · by_cases hd1 : d = d₁
        · subst hd1
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne hd0),
            Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h12),
            Equiv.swap_apply_right, hf1]
          exact congrArg Sum.inr (by decide)
        · by_cases hd2 : d = d₂
          · subst hd2
            rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne hd0),
              Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl, hf2]
            exact congrArg Sum.inr (by decide)
          · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne hd0),
              Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne hd2),
              Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne hd1),
              Perm.sumCongr_apply, Sum.map_inl, hσ₂_apply.2.2.2 d hd0 hd1 hd2, hfd d hd0 hd1 hd2]
    · simp only [Perm.mul_apply]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_left, Perm.sumCongr_apply, Sum.map_inl, hσ₂_apply.2.1, hfi0]
      · rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h02),
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h01),
          Perm.sumCongr_apply, Sum.map_inl, hσ₂_apply.1, hfi1]
      · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (Sum.inl_injective.ne h12.symm),
          Perm.sumCongr_apply, Sum.map_inl, hσ₂_apply.2.2.1, hfi2]
      · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Perm.sumCongr_apply, Sum.map_inr, hfi3]
        exact congrArg Sum.inr (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Perm.sumCongr_apply, Sum.map_inr, hfi4]
        exact congrArg Sum.inr (by decide)
      · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Equiv.swap_apply_of_ne_of_ne (Sum.inr_injective.ne (by decide)) Sum.inr_ne_inl,
          Perm.sumCongr_apply, Sum.map_inr, hfi5]
        exact congrArg Sum.inr (by decide)
  rw [heq_F', Perm.orbitCount_sumCongr, hτ₆_cnt, hσ₂_cnt, hσ₁_cnt] at hc
  have hlen : factors.length = 3 := rfl
  change orbitCount F' = orbitCount P.facePerm + 2
  omega

private lemma triangle_of_facePerm_three {G : SimpleGraph V} (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    let d₁ := P.facePerm d₀
    let d₂ := P.facePerm d₁
    d₂.fst = d₀.snd ∧ d₀.fst ≠ d₀.snd ∧ d₀.snd ≠ d₁.fst ∧ d₁.fst ≠ d₀.fst ∧
      d₀ ≠ d₁ ∧ d₁ ≠ d₂ ∧ d₀ ≠ d₂ := by
  intro d₁ d₂
  have hsnd₂ : d₀.snd = d₂.fst := by
    have h := P.facePerm_snd d₂
    rwa [htri] at h
  have h01 : d₀.fst ≠ d₀.snd := d₀.adj.ne
  have h10 : d₁.fst ≠ d₀.fst := (P.facePerm_snd d₀ ▸ d₁.adj).ne
  have h21 : d₀.snd ≠ d₁.fst := (hsnd₂ ▸ (P.facePerm_snd d₁ ▸ d₂.adj)).ne
  exact ⟨hsnd₂.symm, h01, h21, h10,
    fun h ↦ h10 (congrArg (fun x : G.Dart ↦ x.fst) h).symm,
    fun h ↦ h21 (hsnd₂.trans (congrArg (fun x : G.Dart ↦ x.fst) h).symm),
    fun h ↦ h01 ((congrArg (fun x : G.Dart ↦ x.fst) h).trans hsnd₂.symm)⟩

private lemma sameCycle_swap_mul_of_fixed {α : Type*} [DecidableEq α] {τ : Perm α} {q p : α}
    (hfix : τ p = p) (hqp : q ≠ p) :
    (Equiv.swap q p * τ).SameCycle q p ∧
      ∀ x y : α, τ.SameCycle x y → (Equiv.swap q p * τ).SameCycle x y := by
  have hp : p ∈ Function.periodicPts (τ : α → α) := ⟨1, Nat.one_pos, hfix⟩
  have hnot : ¬ τ.SameCycle q p := by
    rintro ⟨k, hk⟩
    have hinv : (τ ^ (-k)) ((τ ^ k) q) = q := by
      rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
    have hpz : ∀ m : ℤ, (τ ^ m) p = p := by
      intro m
      induction m using Int.induction_on with
      | zero => rfl
      | succ m ih => rw [zpow_add, zpow_one, Perm.mul_apply, hfix, ih]
      | pred m ih =>
        have hfinv : τ⁻¹ p = p := by
          rw [Perm.inv_def]
          exact τ.symm_apply_eq.mpr hfix.symm
        rw [zpow_sub, zpow_one, Perm.mul_apply, hfinv, ih]
    rw [hk, hpz] at hinv
    exact hqp hinv.symm
  have hsc : (Equiv.swap q p * τ).SameCycle q p :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hp hnot
  exact ⟨hsc, fun x y hxy ↦ hsc.swap_mul_of_sameCycle hxy⟩

private lemma sameCycle_stellarSumRot [DecidableEq V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    let a := d₀.fst
    let b := d₀.snd
    let c := (P.facePerm d₀).fst
    ∀ s₁ s₂ : G.Dart ⊕ Fin 6,
      (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) s₁).fst =
        (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) s₂).fst →
      (stellarSumRot P d₀).SameCycle s₁ s₂ := by
  intro a b c
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨hd₂_fst, _, _, _, h01, h12, h02⟩ := triangle_of_facePerm_three P htri
  set d₁ := P.facePerm d₀
  set d₂ := P.facePerm d₁
  set τ₀ : Perm (G.Dart ⊕ Fin 6) := Perm.sumCongr P.rot fin6HubRot
  set τ₁ : Perm (G.Dart ⊕ Fin 6) := Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2) * τ₀
  set τ₂ : Perm (G.Dart ⊕ Fin 6) := Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1) * τ₁
  have hf1 : τ₀ (Sum.inr 2) = Sum.inr 2 := rfl
  have hf2 : τ₁ (Sum.inr 1) = Sum.inr 1 := by
    change Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2) (τ₀ (Sum.inr 1)) = Sum.inr 1
    have hτ₀_1 : τ₀ (Sum.inr 1) = Sum.inr 1 := rfl
    rw [hτ₀_1, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
  have hf3 : τ₂ (Sum.inr 0) = Sum.inr 0 := by
    change Equiv.swap (Sum.inl (P.rot d₂)) (Sum.inr 1)
      (Equiv.swap (Sum.inl (P.rot d₁)) (Sum.inr 2) (τ₀ (Sum.inr 0))) = Sum.inr 0
    have hτ₀_0 : τ₀ (Sum.inr 0) = Sum.inr 0 := rfl
    rw [hτ₀_0, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide)),
      Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (Sum.inr_injective.ne (by decide))]
  have hlift1 := (sameCycle_swap_mul_of_fixed (q := Sum.inl (P.rot d₁)) hf1 Sum.inl_ne_inr).2
  have hlift2 := (sameCycle_swap_mul_of_fixed (q := Sum.inl (P.rot d₂)) hf2 Sum.inl_ne_inr).2
  have hlift3 := (sameCycle_swap_mul_of_fixed (q := Sum.inl (P.rot d₀)) hf3 Sum.inl_ne_inr).2
  have hinl : ∀ e₁ e₂ : G.Dart, e₁.fst = e₂.fst →
      (stellarSumRot P d₀).SameCycle (Sum.inl e₁) (Sum.inl e₂) := fun e₁ e₂ he ↦
    hlift3 _ _ (hlift2 _ _ (hlift1 _ _
      (Perm.sameCycle_sumCongr_inl.mpr (P.sameCycle_of_fst_eq e₁ e₂ he))))
  obtain ⟨hr0, _, hr2, _, hr1, _, hr3, hr4, _, _⟩ := stellarSumRot_apply P h01 h12 h02
  have hsc0 : (stellarSumRot P d₀).SameCycle (Sum.inl d₀) (Sum.inr 0) := ⟨1, hr0⟩
  have hsc1 : (stellarSumRot P d₀).SameCycle (Sum.inl d₂) (Sum.inr 1) := ⟨1, hr2⟩
  have hsc2 : (stellarSumRot P d₀).SameCycle (Sum.inl d₁) (Sum.inr 2) := ⟨1, hr1⟩
  have hsc34 : (stellarSumRot P d₀).SameCycle (Sum.inr 3) (Sum.inr 4) := ⟨1, hr3⟩
  have hsc45 : (stellarSumRot P d₀).SameCycle (Sum.inr 4) (Sum.inr 5) := ⟨1, hr4⟩
  have hsc_none : ∀ i j : Fin 6,
      (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) (Sum.inr i)).fst = none →
      (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) (Sum.inr j)).fst = none →
      (stellarSumRot P d₀).SameCycle (Sum.inr i) (Sum.inr j) := by
    intro i j hi hj
    have hi' : i = 3 ∨ i = 4 ∨ i = 5 := by
      fin_cases i <;> simp [stellarDartFromSum] at hi ⊢
    have hj' : j = 3 ∨ j = 4 ∨ j = 5 := by
      fin_cases j <;> simp [stellarDartFromSum] at hj ⊢
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact hsc34
    · exact hsc34.trans hsc45
    · exact hsc34.symm
    · exact Perm.SameCycle.refl _ _
    · exact hsc45
    · exact (hsc34.trans hsc45).symm
    · exact hsc45.symm
    · exact Perm.SameCycle.refl _ _
  have hinr_some : ∀ (i : Fin 6) (u : V),
      (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) (Sum.inr i)).fst = some u →
      ∃ e : G.Dart, e.fst = u ∧ (stellarSumRot P d₀).SameCycle (Sum.inl e) (Sum.inr i) := by
    intro i u hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
      fin_cases i <;> decide
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [stellarDartFromSum, Option.some.injEq] at hi
      exact ⟨d₀, hi, hsc0⟩
    · simp only [stellarDartFromSum, Option.some.injEq] at hi
      exact ⟨d₂, hd₂_fst.trans hi, hsc1⟩
    · simp only [stellarDartFromSum, Option.some.injEq] at hi
      exact ⟨d₁, hi, hsc2⟩
    · simp [stellarDartFromSum] at hi
    · simp [stellarDartFromSum] at hi
    · simp [stellarDartFromSum] at hi
  rintro (e₁ | i₁) (e₂ | i₂) hfst
  · simp only [stellarDartFromSum, Option.some.injEq] at hfst
    exact hinl e₁ e₂ hfst
  · obtain ⟨e, he, hsc⟩ := hinr_some i₂ e₁.fst (by simpa [stellarDartFromSum] using hfst.symm)
    exact (hinl e₁ e he.symm).trans hsc
  · obtain ⟨e, he, hsc⟩ := hinr_some i₁ e₂.fst (by simpa [stellarDartFromSum] using hfst)
    exact hsc.symm.trans (hinl e e₂ he)
  · cases h1 : (stellarDartFromSum (G := G) (a := a) (b := b) (c := c) (Sum.inr i₁)).fst with
    | none =>
      exact hsc_none i₁ i₂ h1 (hfst.symm.trans h1)
    | some u =>
      obtain ⟨e₁, he₁, hsc₁⟩ := hinr_some i₁ u h1
      obtain ⟨e₂, he₂, hsc₂⟩ := hinr_some i₂ u (hfst.symm.trans h1)
      exact hsc₁.symm.trans ((hinl e₁ e₂ (he₁.trans he₂.symm)).trans hsc₂)

private lemma dartRev_stellarSubdivide_symm [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    dartRev (SimpleGraph.stellarSubdivide G a b c) =
      (stellarDartEquiv hab hbc hca).symm.permCongr (Perm.sumCongr (dartRev G) fin6Rev) := by
  let ed := stellarDartEquiv (G := G) hab hbc hca
  apply ed.permCongr.injective
  rw [dartRev_stellarSubdivide hab hbc hca]
  apply Equiv.ext
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  exact ((ed.apply_symm_apply _).trans (congrArg _ (ed.apply_symm_apply x))).symm

private noncomputable def stellarSubdivideRot {G : SimpleGraph V}
    (P : G.PlanarRotation) (d₀ : G.Dart)
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    Perm (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst).Dart :=
  let _ : DecidableEq V := Classical.decEq V
  let tri := triangle_of_facePerm_three P htri
  (stellarDartEquiv (G := G) tri.2.1 tri.2.2.1 tri.2.2.2.1).symm.permCongr (stellarSumRot P d₀)

private lemma stellarSubdivideRot_props [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) (d₀ : G.Dart)
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    (∀ d, (stellarSubdivideRot P d₀ htri d).fst = d.fst) ∧
      (∀ x y, x.fst = y.fst → (stellarSubdivideRot P d₀ htri).SameCycle x y) ∧
      ((orbitCount (stellarSubdivideRot P d₀ htri) : ℤ) +
          orbitCount (dartRev (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst)) +
          orbitCount (dartRev (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst) *
            stellarSubdivideRot P d₀ htri) =
        (Nat.card (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst).Dart : ℤ) +
          2) := by
  let _ : DecidableEq V := Classical.decEq V
  let tri := triangle_of_facePerm_three P htri
  obtain ⟨hd₂_fst, hab, hbc, hca, h01, h12, h02⟩ := tri
  let ed := stellarDartEquiv (G := G) hab hbc hca
  refine ⟨fun d ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := ed.symm.surjective d
    change (ed.symm.permCongr (stellarSumRot P d₀) (ed.symm s)).fst = (ed.symm s).fst
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, ed.apply_symm_apply]
    change (stellarDartFromSum (stellarSumRot P d₀ s)).fst = (stellarDartFromSum s).fst
    obtain ⟨hr0, hri0, hr2, hri1, hr1, hri2, hr3, hr4, hr5, hrd⟩ :=
      stellarSumRot_apply P h01 h12 h02
    rcases s with e | i
    · by_cases he0 : e = d₀
      · subst he0; rw [hr0]; rfl
      · by_cases he1 : e = P.facePerm d₀
        · subst he1; rw [hr1]; rfl
        · by_cases he2 : e = P.facePerm (P.facePerm d₀)
          · subst he2; rw [hr2]; exact congrArg Option.some hd₂_fst.symm
          · rw [hrd e he0 he1 he2]
            exact congrArg Option.some (P.fst_rot e)
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hri0]; exact congrArg Option.some (P.fst_rot d₀)
      · rw [hri1]; exact congrArg Option.some ((P.fst_rot _).trans hd₂_fst)
      · rw [hri2]; exact congrArg Option.some (P.fst_rot _)
      · rw [hr3]; rfl
      · rw [hr4]; rfl
      · rw [hr5]; rfl
  · have hsc := sameCycle_stellarSumRot P htri (ed x) (ed y) (by
      change (ed.symm (ed x)).fst = (ed.symm (ed y)).fst
      rw [ed.symm_apply_apply, ed.symm_apply_apply, hxy])
    obtain ⟨k, hk⟩ := hsc
    refine ⟨k, ?_⟩
    change ((ed.symm.permCongr (stellarSumRot P d₀)) ^ k) x = y
    have hz : ed.symm.permCongr ((stellarSumRot P d₀) ^ k) =
        (ed.symm.permCongr (stellarSumRot P d₀)) ^ k := by
      simpa only [Equiv.permCongrHom_coe] using
        map_zpow ed.symm.permCongrHom (stellarSumRot P d₀) k
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_symm, hk, ed.symm_apply_apply]
  · cases nonempty_fintype V
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have hrot_eq : stellarSubdivideRot P d₀ htri = ed.symm.permCongr (stellarSumRot P d₀) := rfl
    have hrot_cnt : orbitCount (stellarSubdivideRot P d₀ htri) = orbitCount P.rot + 1 := by
      rw [hrot_eq, Equiv.orbitCount_permCongr, orbitCount_stellarSumRot]
    have hrev_eq := dartRev_stellarSubdivide_symm (G := G) hab hbc hca
    have hrev_cnt : orbitCount
        (dartRev (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst)) =
        orbitCount (dartRev G) + 3 := by
      rw [hrev_eq, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_fin6Rev]
    have hface_eq : dartRev (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst) *
        stellarSubdivideRot P d₀ htri =
        ed.symm.permCongr (Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀) := by
      rw [hrev_eq, hrot_eq]
      exact (map_mul ed.symm.permCongrHom _ _).symm
    have hface_cnt : orbitCount
        (dartRev (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst) *
          stellarSubdivideRot P d₀ htri) =
        orbitCount P.facePerm + 2 := by
      rw [hface_eq, Equiv.orbitCount_permCongr, orbitCount_stellarSumFacePerm P htri h01 h12 h02]
    have hcard : Nat.card (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst).Dart =
        Nat.card G.Dart + 6 := by
      rw [Nat.card_congr ed, Nat.card_sum, Nat.card_fin]
    have heu : (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
        (Nat.card G.Dart : ℤ) + 2 := P.euler_eq_two
    rw [hrot_cnt, hrev_cnt, hface_cnt, hcard]
    push_cast
    omega

/-- *Stellar subdivision of a planar rotation system* `P : G.PlanarRotation` across a triangular
face dart `d₀ : G.Dart` satisfying `P.facePerm (P.facePerm (P.facePerm d₀)) = d₀`. Inserts the
new apex vertex `none` inside the triangular face `(d₀.fst, d₀.snd, (P.facePerm d₀).fst)` and
splices the three radial edges into the cyclic vertex rotations, splitting `d₀`'s face into three
triangular faces while leaving all other faces untouched. -/
noncomputable def PlanarRotation.stellarSubdivide [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) (d₀ : G.Dart)
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    (SimpleGraph.stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst).PlanarRotation where
  rot := stellarSubdivideRot P d₀ htri
  fst_rot := (stellarSubdivideRot_props P d₀ htri).1
  sameCycle_of_fst_eq := (stellarSubdivideRot_props P d₀ htri).2.1
  euler_eq_two := (stellarSubdivideRot_props P d₀ htri).2.2

private lemma stellarSubdivide_rot_eq [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    let _ : DecidableEq V := Classical.decEq V
    let tri := triangle_of_facePerm_three P htri
    (P.stellarSubdivide d₀ htri).rot =
      (stellarDartEquiv (G := G) tri.2.1 tri.2.2.1 tri.2.2.2.1).symm.permCongr
        (stellarSumRot P d₀) := rfl

private lemma minimalPeriod_eq_three_of_step {α : Type*} {σ : Perm α} {x y z : α}
    (hxy : σ x = y) (hyz : σ y = z) (hzx : σ z = x) (hne : x ≠ y) :
    Function.minimalPeriod σ x = 3 := by
  have hper : Function.IsPeriodicPt σ 3 x := by
    change σ (σ (σ x)) = x
    rw [hxy, hyz, hzx]
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod σ x ≠ 1 := by
    intro h1
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [h1, pow_one] at hfix
    exact hne (hfix.symm.trans hxy)
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod σ x = 2 ∨ Function.minimalPeriod σ x = 3) with h2 | h3
  · exfalso; rw [h2] at hdvd; omega
  · exact h3

/-- Stellar subdivision of any dart in a finite triangular planar rotation preserves
`PlanarRotation.IsTriangularRotation`. -/
theorem PlanarRotation.IsTriangularRotation.stellarSubdivide [Finite V] {G : SimpleGraph V}
    {P : G.PlanarRotation} (hP : P.IsTriangularRotation) (d₀ : G.Dart) :
    (P.stellarSubdivide d₀ (hP.facePerm_apply_three d₀)).IsTriangularRotation := by
  let _ : DecidableEq V := Classical.decEq V
  have htri := hP.facePerm_apply_three d₀
  let tri := triangle_of_facePerm_three P htri
  obtain ⟨_, hab, hbc, hca, h01, h12, h02⟩ := tri
  let ed := stellarDartEquiv (G := G) hab hbc hca
  set F' := Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀
  have hrot_eq : (P.stellarSubdivide d₀ htri).rot = ed.symm.permCongr (stellarSumRot P d₀) :=
    stellarSubdivide_rot_eq P htri
  have hface_eq : (P.stellarSubdivide d₀ htri).facePerm = ed.symm.permCongr F' := by
    change dartRev _ * (P.stellarSubdivide d₀ htri).rot = _
    rw [dartRev_stellarSubdivide_symm (G := G) hab hbc hca, hrot_eq]
    exact (map_mul ed.symm.permCongrHom _ _).symm
  obtain ⟨hf0, hfi3, hfi1, hf2, hfi4, hfi2, hf1, hfi5, hfi0, hfd⟩ :=
    stellarSumFacePerm_spec P htri h01 h12 h02
  intro d'
  rw [hface_eq, minimalPeriod_permCongr, Equiv.symm_symm]
  rcases ed d' with d | i
  · by_cases hd0 : d = d₀
    · subst hd0; exact minimalPeriod_eq_three_of_step hf0 hfi3 hfi1 Sum.inl_ne_inr
    · by_cases hd1 : d = P.facePerm d₀
      · subst hd1; exact minimalPeriod_eq_three_of_step hf1 hfi5 hfi0 Sum.inl_ne_inr
      · by_cases hd2 : d = P.facePerm (P.facePerm d₀)
        · subst hd2; exact minimalPeriod_eq_three_of_step hf2 hfi4 hfi2 Sum.inl_ne_inr
        · have hpow : ∀ n : ℕ, (F' ^ n) (Sum.inl d) = Sum.inl ((P.facePerm ^ n) d) ∧
              (P.facePerm ^ n) d ≠ d₀ ∧ (P.facePerm ^ n) d ≠ P.facePerm d₀ ∧
              (P.facePerm ^ n) d ≠ P.facePerm (P.facePerm d₀) := by
            intro n
            induction n with
            | zero => exact ⟨rfl, hd0, hd1, hd2⟩
            | succ n ih =>
              obtain ⟨heq, hn0, hn1, hn2⟩ := ih
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [pow_succ', Perm.mul_apply, heq, hfd _ hn0 hn1 hn2, ← Perm.mul_apply,
                  ← pow_succ']
              · rw [pow_succ', Perm.mul_apply]
                exact fun h ↦ hn2 (P.facePerm.injective (h.trans htri.symm))
              · rw [pow_succ', Perm.mul_apply]
                exact P.facePerm.injective.ne hn0
              · rw [pow_succ', Perm.mul_apply]
                exact P.facePerm.injective.ne hn1
          have hmp : Function.minimalPeriod F' (Sum.inl d) =
              Function.minimalPeriod P.facePerm d := by
            rw [Function.minimalPeriod_eq_minimalPeriod_iff]
            intro n
            simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, (hpow n).1,
              Sum.inl.injEq]
          exact hmp.trans (hP d)
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact minimalPeriod_eq_three_of_step hfi0 hf1 hfi5 Sum.inr_ne_inl
    · exact minimalPeriod_eq_three_of_step hfi1 hf0 hfi3 Sum.inr_ne_inl
    · exact minimalPeriod_eq_three_of_step hfi2 hf2 hfi4 Sum.inr_ne_inl
    · exact minimalPeriod_eq_three_of_step hfi3 hfi1 hf0 (Sum.inr_injective.ne (by decide))
    · exact minimalPeriod_eq_three_of_step hfi4 hfi2 hf2 (Sum.inr_injective.ne (by decide))
    · exact minimalPeriod_eq_three_of_step hfi5 hfi0 hf1 (Sum.inr_injective.ne (by decide))

/-- Canonical embedding of a dart of `G` into `stellarSubdivide G a b c`. -/
@[expose]
def Dart.toStellarSubdivide {G : SimpleGraph V} {a b c : V} (d : G.Dart) :
    (stellarSubdivide G a b c).Dart :=
  ⟨(some d.fst, some d.snd), d.adj⟩

@[simp]
theorem Dart.toStellarSubdivide_fst {G : SimpleGraph V} {a b c : V} (d : G.Dart) :
    (d.toStellarSubdivide (a := a) (b := b) (c := c)).fst = some d.fst := rfl

@[simp]
theorem Dart.toStellarSubdivide_snd {G : SimpleGraph V} {a b c : V} (d : G.Dart) :
    (d.toStellarSubdivide (a := a) (b := b) (c := c)).snd = some d.snd := rfl

/-- On every dart `d` not lying on the subdivided face cycle of `d₀`, `P.stellarSubdivide` leaves
`facePerm` invariant on `Dart.toStellarSubdivide`; on `d₀`, the subdivided face
`(d₀.toStellarSubdivide)` has apex `none` as its third face vertex
`(facePerm d₀.toStellarSubdivide).fst = none`. -/
theorem PlanarRotation.stellarSubdivide_facePerm_toStellarSubdivide [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {d₀ : G.Dart}
    (htri : P.facePerm (P.facePerm (P.facePerm d₀)) = d₀) :
    ((P.stellarSubdivide d₀ htri).facePerm d₀.toStellarSubdivide).fst = none ∧
      ∀ d : G.Dart, d ≠ d₀ → d ≠ P.facePerm d₀ → d ≠ P.facePerm (P.facePerm d₀) →
        (P.stellarSubdivide d₀ htri).facePerm d.toStellarSubdivide =
          (P.facePerm d).toStellarSubdivide := by
  let _ : DecidableEq V := Classical.decEq V
  let tri := triangle_of_facePerm_three P htri
  obtain ⟨_, hab, hbc, hca, h01, h12, h02⟩ := tri
  let ed := stellarDartEquiv (G := G) hab hbc hca
  set F' := Perm.sumCongr (dartRev G) fin6Rev * stellarSumRot P d₀
  have hrot_eq : (P.stellarSubdivide d₀ htri).rot = ed.symm.permCongr (stellarSumRot P d₀) :=
    stellarSubdivide_rot_eq P htri
  have hface_eq : (P.stellarSubdivide d₀ htri).facePerm = ed.symm.permCongr F' := by
    change dartRev _ * (P.stellarSubdivide d₀ htri).rot = _
    rw [dartRev_stellarSubdivide_symm (G := G) hab hbc hca, hrot_eq]
    exact (map_mul ed.symm.permCongrHom _ _).symm
  have hed_inl : ∀ d : G.Dart, ed d.toStellarSubdivide = Sum.inl d := fun d ↦ by
    cases d; rfl
  obtain ⟨hf0, _, _, _, _, _, _, _, _, hfd⟩ := stellarSumFacePerm_spec P htri h01 h12 h02
  refine ⟨?_, fun d hd0 hd1 hd2 ↦ ?_⟩
  · rw [hface_eq, Equiv.permCongr_apply, Equiv.symm_symm, hed_inl, hf0]
    rfl
  · rw [hface_eq, Equiv.permCongr_apply, Equiv.symm_symm, hed_inl, hfd d hd0 hd1 hd2]
    rfl

/-- Stellar subdivision preserves graph connectedness. -/
theorem Connected.stellarSubdivide {G : SimpleGraph V} (hconn : G.Connected) (a b c : V) :
    (SimpleGraph.stellarSubdivide G a b c).Connected := by
  let hom : G →g SimpleGraph.stellarSubdivide G a b c :=
    { toFun := some
      map_rel' := id }
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨none⟩⟩
  have hsome : ∀ u v : V, (SimpleGraph.stellarSubdivide G a b c).Reachable (some u) (some v) :=
    fun u v ↦ (hconn.preconnected u v).map hom
  have hnone : (SimpleGraph.stellarSubdivide G a b c).Reachable none (some a) :=
    Adj.reachable (Or.inl rfl)
  rcases x with _ | u <;> rcases y with _ | v
  · exact Reachable.refl _
  · exact hnone.trans (hsome a v)
  · exact (hsome u a).trans hnone.symm
  · exact hsome u v

/-- Stellar subdivision across three pairwise distinct vertices preserves
$3$-vertex-connectivity. -/
theorem IsVertexConnected.stellarSubdivide [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (SimpleGraph.stellarSubdivide G a b c).IsVertexConnected 3 := by
  cases nonempty_fintype V
  classical
  rw [isVertexConnected_three_iff_card] at h3 ⊢
  obtain ⟨hcard, hdel⟩ := h3
  refine ⟨by rw [Fintype.card_option]; omega, fun S hS ↦ ?_⟩
  let S₀ : Finset V := Finset.univ.filter fun u : V ↦ some u ∈ S
  have hS₀_card : S₀.card ≤ 2 := by
    have hinj : ∀ u ∈ S₀, ∀ v ∈ S₀, some u = some v → u = v := fun _ _ _ _ h ↦
      Option.some.inj h
    have hsub : S₀.image some ⊆ S := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    calc S₀.card = (S₀.image some).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ 2 := hS
  have hG_conn : (G.induce (S₀ : Set V)ᶜ).Connected := hdel S₀ hS₀_card
  let hom : G.induce (S₀ : Set V)ᶜ →g
      (SimpleGraph.stellarSubdivide G a b c).induce (S : Set (Option V))ᶜ :=
    { toFun := fun u ↦ ⟨some u.val, fun hmem ↦ u.property (Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))⟩
      map_rel' := id }
  have hreach_some : ∀ (u v : V) (hu : some u ∉ S) (hv : some v ∉ S),
      ((SimpleGraph.stellarSubdivide G a b c).induce (S : Set (Option V))ᶜ).Reachable
        ⟨some u, hu⟩ ⟨some v, hv⟩ := fun u v hu hv ↦ by
    have hu₀ : u ∉ (S₀ : Set V) := fun h ↦ hu (Finset.mem_filter.mp h).2
    have hv₀ : v ∉ (S₀ : Set V) := fun h ↦ hv (Finset.mem_filter.mp h).2
    exact (hG_conn.preconnected ⟨u, hu₀⟩ ⟨v, hv₀⟩).map hom
  have hex_abc : ∃ w : V, (w = a ∨ w = b ∨ w = c) ∧ some w ∉ S := by
    let T : Finset V := {a, b, c}
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    obtain ⟨w, hwT, hwS₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S₀) (t := T) (by omega)
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
    exact ⟨w, hwT, fun hmem ↦ hwS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
  obtain ⟨w₀, hw₀_abc, hw₀_notS⟩ := hex_abc
  refine (connected_iff _).mpr ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨some w₀, hw₀_notS⟩⟩⟩
  have hnone_to_w₀ : ∀ (hn : none ∉ S),
      ((SimpleGraph.stellarSubdivide G a b c).induce (S : Set (Option V))ᶜ).Reachable
        ⟨none, hn⟩ ⟨some w₀, hw₀_notS⟩ := fun hn ↦ Adj.reachable hw₀_abc
  rcases x with _ | u <;> rcases y with _ | v
  · exact Reachable.refl _
  · exact (hnone_to_w₀ hx).trans (hreach_some w₀ v hw₀_notS hy)
  · exact (hreach_some u w₀ hx hw₀_notS).trans (hnone_to_w₀ hy).symm
  · exact hreach_some u v hx hy

end StellarSubdivide

/-! ### 3. Base Cases ($K_3$, $K_4$, $C_4$) and Existence of Plane Triangulations -/

section BaseCasesAndExistence

private def k3Third (u v : Fin 3) : Fin 3 :=
  if u = 0 then (if v = 1 then 2 else 1)
  else if u = 1 then (if v = 0 then 2 else 0)
  else (if v = 0 then 1 else 0)

private lemma k3Third_ne_fst {u v : Fin 3} (h : u ≠ v) : u ≠ k3Third u v := by
  fin_cases u <;> fin_cases v <;> simp_all [k3Third]

private lemma k3Third_invol {u v : Fin 3} (h : u ≠ v) : k3Third u (k3Third u v) = v := by
  fin_cases u <;> fin_cases v <;> simp_all [k3Third]

private def k3Rot : Perm (completeGraph (Fin 3)).Dart where
  toFun d := ⟨(d.fst, k3Third d.fst d.snd), k3Third_ne_fst d.adj⟩
  invFun d := ⟨(d.fst, k3Third d.fst d.snd), k3Third_ne_fst d.adj⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    exact Dart.ext _ _ (Prod.ext rfl (k3Third_invol h))
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    exact Dart.ext _ _ (Prod.ext rfl (k3Third_invol h))

/-- Explicit genus-zero planar rotation system on $K_3$ (`completeGraph (Fin 3)`), having `2`
triangular faces. -/
def planarRotationCompleteGraphFin3 : (completeGraph (Fin 3)).PlanarRotation where
  rot := k3Rot
  fst_rot _ := rfl
  sameCycle_of_fst_eq := by
    rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hfst
    dsimp at hfst
    subst hfst
    by_cases hv : v₁ = v₂
    · subst hv; exact Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      change k3Rot ⟨(u₁, v₁), h₁⟩ = ⟨(u₁, v₂), h₂⟩
      apply Dart.ext; apply Prod.ext; · rfl
      change k3Third u₁ v₁ = v₂
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all [k3Third]
  euler_eq_two := by
    have hcard : Nat.card (completeGraph (Fin 3)).Dart = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hrot : orbitCount k3Rot = 3 := by
      have hpm : IsPerfectMatching k3Rot := by
        rw [TauCeti.isPerfectMatching_iff]
        refine ⟨fun d ↦ ?_, fun d heq ↦ ?_⟩
        · rcases d with ⟨⟨u, v⟩, h⟩
          exact Dart.ext _ _ (Prod.ext rfl (k3Third_invol h))
        · rcases d with ⟨⟨u, v⟩, h⟩
          have hv : k3Third u v = v := congrArg (fun x : (completeGraph (Fin 3)).Dart ↦ x.snd) heq
          fin_cases u <;> fin_cases v <;> simp_all [k3Third]
      have h := hpm.two_mul_orbitCount
      rw [hcard] at h; omega
    have hrev : orbitCount (dartRev (completeGraph (Fin 3))) = 3 := by
      have h := (dartRev_isPerfectMatching (completeGraph (Fin 3))).two_mul_orbitCount
      rw [hcard] at h; omega
    let d01 : (completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
    let d20 : (completeGraph (Fin 3)).Dart := ⟨(2, 0), by decide⟩
    let d12 : (completeGraph (Fin 3)).Dart := ⟨(1, 2), by decide⟩
    let d10 : (completeGraph (Fin 3)).Dart := ⟨(1, 0), by decide⟩
    let d02 : (completeGraph (Fin 3)).Dart := ⟨(0, 2), by decide⟩
    let d21 : (completeGraph (Fin 3)).Dart := ⟨(2, 1), by decide⟩
    let F := dartRev (completeGraph (Fin 3)) * k3Rot
    have hF_eq : F =
        ([(d01, d20), (d01, d12), (d10, d21), (d10, d02)].reverse.map
          (Function.uncurry Equiv.swap)).prod := by
      apply Equiv.ext
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;> revert h <;> decide
    have hf : ([(d01, d20), (d01, d12), (d10, d21), (d10, d02)] :
        List ((completeGraph (Fin 3)).Dart × (completeGraph (Fin 3)).Dart)).IsSwapForest := by
      simp only [List.isSwapForest_cons, List.isSwapForest_nil]
      refine ⟨⟨⟨⟨trivial, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩ <;> decide
    have hfc := hf.orbitCount_add_length
    rw [← hF_eq, hcard] at hfc
    have hF_cnt : orbitCount F = 2 := by
      have hlen : ([(d01, d20), (d01, d12), (d10, d21), (d10, d02)] :
          List ((completeGraph (Fin 3)).Dart × (completeGraph (Fin 3)).Dart)).length = 4 := rfl
      omega
    rw [hrot, hrev, hF_cnt, hcard]
    rfl

/-- `planarRotationCompleteGraphFin3` is a triangular planar rotation on $K_3$. -/
theorem isTriangularRotation_planarRotationCompleteGraphFin3 :
    planarRotationCompleteGraphFin3.IsTriangularRotation := by
  rintro ⟨⟨u, v⟩, h⟩
  have hstep : ∀ x : (completeGraph (Fin 3)).Dart,
      planarRotationCompleteGraphFin3.facePerm
        (planarRotationCompleteGraphFin3.facePerm
          (planarRotationCompleteGraphFin3.facePerm x)) = x ∧
        x ≠ planarRotationCompleteGraphFin3.facePerm x := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  obtain ⟨h3, hne⟩ := hstep ⟨(u, v), h⟩
  exact minimalPeriod_eq_three_of_step rfl rfl h3 hne

/-- Isomorphism between the stellar subdivision of $K_3$ across `(0, 1, 2)` and $K_4$. -/
def stellarSubdivideCompleteGraphFin3Iso :
    stellarSubdivide (completeGraph (Fin 3)) 0 1 2 ≃g completeGraph (Fin 4) where
  toFun := (finSuccEquiv 3).symm
  invFun := finSuccEquiv 3
  left_inv := (finSuccEquiv 3).apply_symm_apply
  right_inv := (finSuccEquiv 3).symm_apply_apply
  map_rel_iff' := by
    rintro (_ | u) (_ | v)
    · simp
    · fin_cases v <;> simp
    · fin_cases u <;> simp
    · simp

/-- Explicit genus-zero planar rotation system on $K_4$ (`completeGraph (Fin 4)`), obtained by
stellar-subdividing one face of $K_3$. -/
noncomputable def planarRotationCompleteGraphFin4 : (completeGraph (Fin 4)).PlanarRotation :=
  let d₀ : (completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  have h2 : (planarRotationCompleteGraphFin3.facePerm d₀).fst = 2 := rfl
  let P' := planarRotationCompleteGraphFin3.stellarSubdivide d₀
    (isTriangularRotation_planarRotationCompleteGraphFin3.facePerm_apply_three d₀)
  (h2 ▸ P' : (stellarSubdivide (completeGraph (Fin 3)) 0 1 2).PlanarRotation).ofIso
    stellarSubdivideCompleteGraphFin3Iso

/-- `planarRotationCompleteGraphFin4` is a triangular planar rotation on $K_4$. -/
theorem isTriangularRotation_planarRotationCompleteGraphFin4 :
    planarRotationCompleteGraphFin4.IsTriangularRotation := by
  let d₀ : (completeGraph (Fin 3)).Dart := ⟨(0, 1), by decide⟩
  have htri : (planarRotationCompleteGraphFin3.stellarSubdivide d₀
      (isTriangularRotation_planarRotationCompleteGraphFin3.facePerm_apply_three d₀)
        ).IsTriangularRotation :=
    isTriangularRotation_planarRotationCompleteGraphFin3.stellarSubdivide d₀
  exact htri.ofIso stellarSubdivideCompleteGraphFin3Iso

/-- Nontrivial positive witness for `PlanarRotation.IsTriangularRotation`. -/
theorem exists_nontrivial_isTriangularRotation :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (P : G.PlanarRotation),
      P.IsTriangularRotation :=
  ⟨Fin 3, inferInstance, completeGraph (Fin 3), planarRotationCompleteGraphFin3,
    isTriangularRotation_planarRotationCompleteGraphFin3⟩

private def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u + 1 = v) ∨ (v + 1 = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

private instance : DecidableRel c4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u + 1 = v) ∨ (v + 1 = u)))

private def c4Other (u v : Fin 4) : Fin 4 :=
  if u + 1 = v then u + 3 else u + 1

private lemma c4Other_adj {u v : Fin 4} (h : c4Graph.Adj u v) : c4Graph.Adj u (c4Other u v) := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

private lemma c4Other_invol {u v : Fin 4} (h : c4Graph.Adj u v) :
    c4Other u (c4Other u v) = v := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

private def c4Rot : Perm c4Graph.Dart where
  toFun d := ⟨(d.fst, c4Other d.fst d.snd), c4Other_adj d.adj⟩
  invFun d := ⟨(d.fst, c4Other d.fst d.snd), c4Other_adj d.adj⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    exact Dart.ext _ _ (Prod.ext rfl (c4Other_invol h))
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    exact Dart.ext _ _ (Prod.ext rfl (c4Other_invol h))

private def planarRotationC4 : c4Graph.PlanarRotation where
  rot := c4Rot
  fst_rot _ := rfl
  sameCycle_of_fst_eq := by
    rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hfst
    dsimp at hfst; subst hfst
    by_cases hv : v₁ = v₂
    · subst hv; exact Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      change c4Rot ⟨(u₁, v₁), h₁⟩ = ⟨(u₁, v₂), h₂⟩
      apply Dart.ext; apply Prod.ext; · rfl
      change c4Other u₁ v₁ = v₂
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> revert h₁ h₂ hv <;> decide
  euler_eq_two := by
    have hcard : Nat.card c4Graph.Dart = 8 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hrot : orbitCount c4Rot = 4 := by
      have hpm : IsPerfectMatching c4Rot := by
        rw [TauCeti.isPerfectMatching_iff]
        refine ⟨fun d ↦ ?_, fun d heq ↦ ?_⟩
        · rcases d with ⟨⟨u, v⟩, h⟩
          exact Dart.ext _ _ (Prod.ext rfl (c4Other_invol h))
        · rcases d with ⟨⟨u, v⟩, h⟩
          have hv : c4Other u v = v := congrArg (fun x : c4Graph.Dart ↦ x.snd) heq
          fin_cases u <;> fin_cases v <;> revert h hv <;> decide
      have h := hpm.two_mul_orbitCount
      rw [hcard] at h; omega
    have hrev : orbitCount (dartRev c4Graph) = 4 := by
      have h := (dartRev_isPerfectMatching c4Graph).two_mul_orbitCount
      rw [hcard] at h; omega
    let d01 : c4Graph.Dart := ⟨(0, 1), by decide⟩
    let d30 : c4Graph.Dart := ⟨(3, 0), by decide⟩
    let d23 : c4Graph.Dart := ⟨(2, 3), by decide⟩
    let d12 : c4Graph.Dart := ⟨(1, 2), by decide⟩
    let d10 : c4Graph.Dart := ⟨(1, 0), by decide⟩
    let d21 : c4Graph.Dart := ⟨(2, 1), by decide⟩
    let d32 : c4Graph.Dart := ⟨(3, 2), by decide⟩
    let d03 : c4Graph.Dart := ⟨(0, 3), by decide⟩
    let F := dartRev c4Graph * c4Rot
    have hF_eq : F =
        ([(d01, d30), (d01, d23), (d01, d12), (d10, d21), (d10, d32), (d10, d03)].reverse.map
          (Function.uncurry Equiv.swap)).prod := by
      apply Equiv.ext
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;> revert h <;> decide
    have hf : ([(d01, d30), (d01, d23), (d01, d12), (d10, d21), (d10, d32), (d10, d03)] :
        List (c4Graph.Dart × c4Graph.Dart)).IsSwapForest := by
      simp only [List.isSwapForest_cons, List.isSwapForest_nil]
      refine ⟨⟨⟨⟨⟨⟨trivial, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩, ?_, by decide⟩,
        ?_, by decide⟩, ?_, by decide⟩ <;> decide
    have hfc := hf.orbitCount_add_length
    rw [← hF_eq, hcard] at hfc
    have hF_cnt : orbitCount F = 2 := by
      have hlen : ([(d01, d30), (d01, d23), (d01, d12), (d10, d21), (d10, d32), (d10, d03)] :
          List (c4Graph.Dart × c4Graph.Dart)).length = 6 := rfl
      omega
    rw [hrot, hrev, hF_cnt, hcard]
    rfl

/-- Nontrivial negative witness for `PlanarRotation.IsTriangularRotation` ($4$-cycle $C_4$). -/
theorem exists_nontrivial_not_isTriangularRotation :
    ∃ V : Type, Nontrivial V ∧ ∃ (G : SimpleGraph V) (P : G.PlanarRotation),
      ¬ P.IsTriangularRotation := by
  refine ⟨Fin 4, inferInstance, c4Graph, planarRotationC4, fun hP ↦ ?_⟩
  let d01 : c4Graph.Dart := ⟨(0, 1), by decide⟩
  have h3 := hP.facePerm_apply_three d01
  revert h3
  decide

/-- For every `n ≥ 3`, there exists a connected plane triangulation `(G, P)` on `Fin n` (with
`|E(G)| + 6 = 3 * n`, topological planarity, and $3$-vertex-connectivity whenever `4 ≤ n`). -/
theorem exists_triangulation_planarRotation {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (P : G.PlanarRotation),
      G.Connected ∧ P.IsTriangularRotation ∧ G.IsTopologicallyPlanar ∧
        G.edgeSet.ncard + 6 = 3 * n ∧ (4 ≤ n → G.IsVertexConnected 3) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero =>
    have hconn : (completeGraph (Fin 3)).Connected :=
      (connected_iff _).mpr ⟨fun u v ↦ by
        by_cases h : u = v
        · subst h; exact Reachable.refl _
        · exact Adj.reachable h, ⟨0⟩⟩
    have htri := isTriangularRotation_planarRotationCompleteGraphFin3
    have hcard : 3 ≤ Nat.card (Fin 3) := by simp
    exact ⟨completeGraph (Fin 3), planarRotationCompleteGraphFin3, hconn, htri,
      htri.isTopologicallyPlanar hconn hcard,
      by simpa using htri.ncard_edgeSet_add_six hconn hcard,
      fun h4 ↦ absurd h4 (by omega)⟩
  | succ k ih =>
    cases k with
    | zero =>
      have h3 : (completeGraph (Fin 4)).IsVertexConnected 3 :=
        isVertexConnected_three_completeGraph_fin4
      have hconn : (completeGraph (Fin 4)).Connected := h3.connected (by decide)
      have htri := isTriangularRotation_planarRotationCompleteGraphFin4
      have hcard : 3 ≤ Nat.card (Fin 4) := by simp
      exact ⟨completeGraph (Fin 4), planarRotationCompleteGraphFin4, hconn, htri,
        htri.isTopologicallyPlanar hconn hcard,
        by simpa using htri.ncard_edgeSet_add_six hconn hcard,
        fun _ ↦ h3⟩
    | succ m =>
      obtain ⟨G, P, hconn, htri, _, hedge, h3_opt⟩ := ih (by omega)
      have h3 : G.IsVertexConnected 3 := h3_opt (by omega)
      have hpos : 0 < G.edgeSet.ncard := by omega
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite G.edgeSet)).mp hpos
      induction e using Sym2.ind with
      | _ u v =>
        let d₀ : G.Dart := ⟨(u, v), G.mem_edgeSet.mp he⟩
        obtain ⟨_, _, _, _, hab, hca_rev, hbc⟩ := htri.triangle_of_dart d₀
        let G' := stellarSubdivide G d₀.fst d₀.snd (P.facePerm d₀).fst
        let P' := P.stellarSubdivide d₀ (htri.facePerm_apply_three d₀)
        have htri' : P'.IsTriangularRotation := htri.stellarSubdivide d₀
        have h3' : G'.IsVertexConnected 3 := h3.stellarSubdivide hab hbc hca_rev.symm
        let eqv : Option (Fin (m + 1 + 3)) ≃ Fin (m + 1 + 1 + 3) :=
          (finSuccEquiv (m + 1 + 3)).symm
        let G₂ : SimpleGraph (Fin (m + 1 + 1 + 3)) := G'.map eqv.toEmbedding
        have hiso : G' ≃g G₂ := Iso.map eqv G'
        let P₂ := P'.ofIso hiso
        have htri₂ : P₂.IsTriangularRotation := htri'.ofIso hiso
        have h3₂ : G₂.IsVertexConnected 3 := hiso.symm.isVertexConnected_iff.mp h3'
        have hconn₂ : G₂.Connected := h3₂.connected (by decide)
        have hcard₂ : 3 ≤ Nat.card (Fin (m + 1 + 1 + 3)) := by rw [Nat.card_fin]; omega
        refine ⟨G₂, P₂, hconn₂, htri₂, htri₂.isTopologicallyPlanar hconn₂ hcard₂, ?_, fun _ ↦ h3₂⟩
        simpa [Nat.card_fin] using htri₂.ncard_edgeSet_add_six hconn₂ hcard₂

end BaseCasesAndExistence

end SimpleGraph
