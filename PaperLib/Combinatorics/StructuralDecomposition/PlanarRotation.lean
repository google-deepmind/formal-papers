module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planar Rotation Systems and Combinatorial Jordan Separation

Defines dart-level genus-zero rotation systems (`SimpleGraph.PlanarRotation`) on simple graphs
without storing typeclass parameters on the structure, connects them to `IsMapPlanar` and
`IsWagnerPlanar`, establishes Euler's formula and face-length bounds, and proves combinatorial
Jordan separation (`SimpleGraph.PlanarRotation.fst_ne_of_sameCycle_facePerm`) on `2`-connected
finite simple graphs.

## Main declarations

* `SimpleGraph.dartRev`, `SimpleGraph.PlanarRotation`, `SimpleGraph.PlanarRotation.facePerm`,
  `SimpleGraph.isoDartEquiv`, `SimpleGraph.PlanarRotation.ofIso`.
* `SimpleGraph.PlanarRotation.isMapPlanar`, `SimpleGraph.PlanarRotation.isWagnerPlanar`.
* `SimpleGraph.PlanarRotation.orbitCount_rot_eq_card`, `SimpleGraph.PlanarRotation.euler_formula`,
  `SimpleGraph.PlanarRotation.face_bound_of_min_len`,
  `SimpleGraph.PlanarRotation.euler_bound_of_five_le_faceLen`,
  `SimpleGraph.PlanarRotation.four_le_faceLen_of_cliqueFree`.
* `SimpleGraph.PlanarRotation.fst_ne_of_sameCycle_facePerm`,
  `SimpleGraph.PlanarRotation.facePerm_pow_fst_injective`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-- The dart-reversal involution `d ↦ d.symm` on `G.Dart`. -/
def dartRev {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

@[simp]
theorem dartRev_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    dartRev G d = d.symm := rfl

theorem dartRev_involutive {V : Type*} (G : SimpleGraph V) :
    Function.Involutive (dartRev G) := Dart.symm_symm

theorem dartRev_isPerfectMatching {V : Type*} (G : SimpleGraph V) :
    IsPerfectMatching (dartRev G) := by
  rw [TauCeti.isPerfectMatching_iff]
  exact ⟨Dart.symm_symm, fun d h ↦ d.symm_ne h⟩

/-- A combinatorial genus-zero rotation system on a simple graph `G`. No typeclass parameters are
stored on the structure, avoiding `DecidableRel` diamonds across graph surgeries. -/
structure PlanarRotation {V : Type*} (G : SimpleGraph V) where
  /-- Cyclic ordering of outgoing darts around each vertex. -/
  rot : Perm G.Dart
  /-- `rot` fixes the tail vertex of every dart. -/
  fst_rot : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- All outgoing darts at the same vertex form a single cycle of `rot`. -/
  sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂
  /-- The Euler-characteristic-`2` relation `V + E_orbits + F = |Dart| + 2`. -/
  euler_eq_two :
    (orbitCount rot : ℤ) + orbitCount (dartRev G) + orbitCount (dartRev G * rot) =
      (Nat.card G.Dart : ℤ) + 2

/-- The boundary face permutation `dartRev G * P.rot` of a planar rotation system `P`. -/
def PlanarRotation.facePerm {V : Type*} {G : SimpleGraph V} (P : PlanarRotation G) :
    Perm G.Dart :=
  dartRev G * P.rot

@[simp]
theorem PlanarRotation.facePerm_apply {V : Type*} {G : SimpleGraph V}
    (P : PlanarRotation G) (d : G.Dart) :
    P.facePerm d = (P.rot d).symm := rfl

theorem PlanarRotation.facePerm_snd {V : Type*} {G : SimpleGraph V}
    (P : PlanarRotation G) (d : G.Dart) :
    (P.facePerm d).snd = d.fst := by
  simp [P.fst_rot d]

theorem PlanarRotation.fst_rot_inv {V : Type*} {G : SimpleGraph V}
    (P : PlanarRotation G) (d : G.Dart) :
    (P.rot⁻¹ d).fst = d.fst := by
  have h := P.fst_rot (P.rot⁻¹ d)
  rw [Perm.inv_def, P.rot.apply_symm_apply] at h
  exact h.symm

theorem PlanarRotation.fst_rot_zpow {V : Type*} {G : SimpleGraph V}
    (P : PlanarRotation G) (k : ℤ) (d : G.Dart) :
    ((P.rot ^ k) d).fst = d.fst := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Perm.mul_apply, ih, P.fst_rot]
  | pred k ih => rw [zpow_sub_one, Perm.mul_apply, ih, P.fst_rot_inv]

/-- Induced equivalence on darts from a graph isomorphism. -/
def isoDartEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := by cases d; simp
  right_inv d := by cases d; simp

/-- Transporting a `PlanarRotation` along a graph isomorphism. -/
def PlanarRotation.ofIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (P : PlanarRotation G) (e : G ≃g H) : PlanarRotation H := by
  let ed : G.Dart ≃ H.Dart := isoDartEquiv e
  have hrev : ed.permCongr (dartRev G) = dartRev H := by
    ext d
    · simp [ed, isoDartEquiv]
    · simp [ed, isoDartEquiv]
  refine
    { rot := ed.permCongr P.rot
      fst_rot := fun d ↦ by
        change e ((P.rot (ed.symm d)).fst) = d.fst
        rw [P.fst_rot]
        exact e.apply_symm_apply d.fst
      sameCycle_of_fst_eq := fun d₁ d₂ hfst ↦ by
        have h1 : (ed.symm d₁).fst = (ed.symm d₂).fst := by
          change e.symm d₁.fst = e.symm d₂.fst; rw [hfst]
        obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq (ed.symm d₁) (ed.symm d₂) h1
        refine ⟨k, ?_⟩
        have hz : ed.permCongr (P.rot ^ k) = (ed.permCongr P.rot) ^ k := by
          simpa only [Equiv.permCongrHom_coe] using map_zpow ed.permCongrHom P.rot k
        rw [← hz, Equiv.permCongr_apply, hk, ed.apply_symm_apply]
      euler_eq_two := ?_ }
  rw [← hrev, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr, Nat.card_congr ed.symm]
  exact P.euler_eq_two

theorem PlanarRotation.isPretransitive {V : Type*} {G : SimpleGraph V}
    (P : PlanarRotation G) (hconn : G.Connected) :
    IsPretransitive (Subgroup.closure ({P.rot, dartRev G} : Set (Perm G.Dart))) G.Dart := by
  set K : Subgroup (Perm G.Dart) := Subgroup.closure {P.rot, dartRev G}
  have hfst_orbit : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ∃ g : K, g • d₁ = d₂ := by
    intro d₁ d₂ hfst
    obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq d₁ d₂ hfst
    exact ⟨⟨P.rot ^ k, K.zpow_mem (Subgroup.subset_closure (by simp)) k⟩, hk⟩
  have hwalk : ∀ {a b : V}, G.Walk a b →
      ∀ d₁ d₂ : G.Dart, d₁.fst = a → d₂.fst = b → ∃ g : K, g • d₁ = d₂ := by
    intro a b p
    induction p with
    | nil => intro d₁ d₂ h1 h2; exact hfst_orbit d₁ d₂ (h1.trans h2.symm)
    | @cons a b c hab _ ih =>
      intro d₁ d₃ h1 h3
      let d_ab : G.Dart := ⟨(a, b), hab⟩
      obtain ⟨g₁, hg₁⟩ := hfst_orbit d₁ d_ab h1
      obtain ⟨g₂, hg₂⟩ := ih d_ab.symm d₃ rfl h3
      let r : K := ⟨dartRev G, Subgroup.subset_closure (by simp)⟩
      refine ⟨g₂ * r * g₁, ?_⟩
      rw [mul_smul, mul_smul, hg₁]
      exact hg₂
  refine ⟨fun d₁ d₂ ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst
  exact hwalk p d₁ d₂ rfl rfl

/-- Every connected graph admitting a `PlanarRotation` (with at least one edge) is map-planar. -/
theorem PlanarRotation.isMapPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hconn : G.Connected) (hne : Nonempty G.Dart) : G.IsMapPlanar := by
  cases nonempty_fintype V
  classical
  have htrans := P.isPretransitive hconn
  have hcard1 : Nat.card (orbitRel.Quotient (Subgroup.closure ({P.rot, dartRev G} :
      Set (Perm G.Dart))) G.Dart) = 1 :=
    @MulAction.card_orbitRelQuotient_eq_one _ G.Dart _ _ _ htrans
  have hmap : IsPlanarMap P.rot (dartRev G) := by
    refine ⟨dartRev_involutive G, ?_⟩
    rw [hcard1]
    have := P.euler_eq_two
    omega
  let e : G.Dart ≃ Fin (Fintype.card G.Dart) := Fintype.equivFin G.Dart
  refine ⟨Fintype.card G.Dart, e.permCongr P.rot, e.permCongr (dartRev G),
    fun i ↦ some (e.symm i).fst, IsPlanarMap.permCongr hmap e, ?_, ?_, ?_⟩
  · intro i
    simp [P.fst_rot]
  · intro i j v hi hj
    have hfst : (e.symm i).fst = (e.symm j).fst := Option.some.inj (hi.trans hj.symm)
    obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq (e.symm i) (e.symm j) hfst
    have hz : e.permCongr (P.rot ^ k) = (e.permCongr P.rot) ^ k := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom P.rot k
    exact ⟨k, by rw [← hz, Equiv.permCongr_apply, hk, e.apply_symm_apply]⟩
  · intro u v huv
    let d : G.Dart := ⟨(u, v), huv⟩
    refine ⟨e d, by simp [d], by simp [d]⟩

/-- Every connected finite graph admitting a `PlanarRotation` (with at least one edge) is
Wagner-planar. -/
theorem PlanarRotation.isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hconn : G.Connected) (hne : Nonempty G.Dart) : G.IsWagnerPlanar :=
  (P.isMapPlanar hconn hne).isWagnerPlanar

/-- When `G` has no isolated vertices, the number of `P.rot`-orbits equals `Fintype.card V`. -/
theorem PlanarRotation.orbitCount_rot_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    orbitCount P.rot = Fintype.card V := by
  have hsc : ∀ d₁ d₂ : G.Dart, P.rot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
    ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, P.fst_rot_zpow], P.sameCycle_of_fst_eq d₁ d₂⟩
  let e : Quotient (SameCycle.setoid P.rot) ≃ V :=
    { toFun := Quotient.lift (fun d : G.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
      invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card]

/-- Euler's formula `V - E + F = 2` for a `PlanarRotation` on a graph with no isolated vertices. -/
theorem PlanarRotation.euler_formula {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : PlanarRotation G) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    (Fintype.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (orbitCount P.facePerm : ℤ) = 2 := by
  classical
  have hV := P.orbitCount_rot_eq_card hnoiso
  have hdart : Nat.card G.Dart = 2 * G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges]
  have hE_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hpm := (dartRev_isPerfectMatching G).two_mul_orbitCount
  have heu := P.euler_eq_two
  change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
    (Nat.card G.Dart : ℤ) + 2 at heu
  rw [hV] at heu
  rw [hdart] at heu hpm
  omega

/-- If every face cycle of `P` has length at least `k`, then `k * F ≤ 2 * E`. -/
theorem PlanarRotation.face_bound_of_min_len {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (k : ℕ)
    (hlen : ∀ d : G.Dart, k ≤ Function.minimalPeriod P.facePerm d) :
    k * orbitCount P.facePerm ≤ 2 * G.edgeSet.ncard := by
  cases nonempty_fintype V
  classical
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid P.facePerm)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hle : ∑ q : Quotient (SameCycle.setoid P.facePerm), k ≤
      ∑ q : Quotient (SameCycle.setoid P.facePerm),
        (Finset.univ.filter fun d : G.Dart ↦
          Quotient.mk (SameCycle.setoid P.facePerm) d = q).card := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    set m := Function.minimalPeriod P.facePerm d
    have hinj : Function.Injective (fun i : Fin m ↦ (P.facePerm ^ i.val) d) := by
      intro i j hij
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
        (by simpa only [Perm.coe_pow] using hij)
    let img : Finset G.Dart := Finset.univ.image (fun i : Fin m ↦ (P.facePerm ^ i.val) d)
    have hsub : img ⊆ Finset.univ.filter (fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
      exact Perm.SameCycle.symm ⟨i.val, by rw [zpow_natCast]⟩
    have hcard_img : img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact (hlen d).trans (by change m ≤ _; rw [← hcard_img]; exact Finset.card_le_card hsub)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← hsum, Finset.card_univ,
    G.dart_card_eq_twice_card_edges] at hle
  rw [orbitCount_def, Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hle

/-- If every face of `P` has length at least `5` (and `G` has no isolated vertices), then
`3 * E + 10 ≤ 5 * V`. -/
theorem PlanarRotation.euler_bound_of_five_le_faceLen {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : PlanarRotation G) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hlen : ∀ d : G.Dart, 5 ≤ Function.minimalPeriod P.facePerm d) :
    3 * G.edgeSet.ncard + 10 ≤ 5 * Fintype.card V := by
  have heu := P.euler_formula hnoiso
  have hfb := P.face_bound_of_min_len 5 hlen
  omega

/-- In a triangle-free graph of minimum degree at least `2`, every face of a `PlanarRotation` has
length at least `4`. -/
theorem PlanarRotation.four_le_faceLen_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : PlanarRotation G) (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂) (d : G.Dart) :
    4 ≤ Function.minimalPeriod P.facePerm d := by
  cases nonempty_fintype V
  classical
  set m := Function.minimalPeriod P.facePerm d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.facePerm.injective.mem_periodicPts d)
  have hfix : (P.facePerm ^ m) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  by_contra hlt
  push Not at hlt
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with hm | hm | hm
  · rw [hm] at hfix
    simp only [pow_one, PlanarRotation.facePerm_apply] at hfix
    have h1 : (P.rot d).snd = d.fst := by
      have := congrArg (fun x : G.Dart ↦ x.fst) hfix; simpa using this
    have hadj := (P.rot d).adj
    rw [P.fst_rot d, h1] at hadj
    exact G.loopless.irrefl d.fst hadj
  · rw [hm] at hfix
    simp only [pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply] at hfix
    have hrot2 : P.rot (P.rot d).symm = d.symm := by
      have := congrArg Dart.symm hfix; simpa using this
    have hfst_eq : (P.rot d).snd = d.snd := by
      have h1 := congrArg (fun x : G.Dart ↦ x.fst) hrot2
      rw [P.fst_rot] at h1
      simpa using h1
    have hrotd : P.rot d = d := by
      apply Dart.ext; apply Prod.ext
      · exact P.fst_rot d
      · exact hfst_eq
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hdeg d.fst
    let d₁ : G.Dart := ⟨(d.fst, w₁), hw₁⟩
    let d₂ : G.Dart := ⟨(d.fst, w₂), hw₂⟩
    have hinvd : P.rot⁻¹ d = d :=
      P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hrotd])
    have hfix_pow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, hrotd, ih]
      | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinvd, ih]
    obtain ⟨k₁, hk₁⟩ := P.sameCycle_of_fst_eq d d₁ rfl
    obtain ⟨k₂, hk₂⟩ := P.sameCycle_of_fst_eq d d₂ rfl
    rw [hfix_pow k₁] at hk₁
    rw [hfix_pow k₂] at hk₂
    exact hne (congrArg (fun x : G.Dart ↦ x.snd) (hk₁.symm.trans hk₂))
  · rw [hm] at hfix
    set d₁ := P.facePerm d
    set d₂ := P.facePerm d₁
    have hd₃ : P.facePerm d₂ = d := by
      simpa [d₁, d₂, pow_succ, Perm.mul_apply] using hfix
    have h10 : G.Adj d₁.fst d.fst := P.facePerm_snd d ▸ d₁.adj
    have h21 : G.Adj d₂.fst d₁.fst := P.facePerm_snd d₁ ▸ d₂.adj
    have h02 : G.Adj d.fst d₂.fst := (hd₃ ▸ P.facePerm_snd d₂) ▸ d.adj
    classical
    have hcl : G.IsNClique 3 {d.fst, d₁.fst, d₂.fst} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact h10.symm
        · exact h02
        · exact h10
        · exact (hab rfl).elim
        · exact h21.symm
        · exact h02.symm
        · exact h21
        · exact (hab rfl).elim
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h21.ne.symm
        · simp [h10.ne.symm, h02.ne]
    exact hcf {d.fst, d₁.fst, d₂.fst} hcl

/-- **Combinatorial Jordan Separation.** In a `2`-vertex-connected simple graph `G` with a
`PlanarRotation P`, no two distinct darts in the same face cycle share the same tail vertex. -/
theorem PlanarRotation.fst_ne_of_sameCycle_facePerm {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : PlanarRotation G) (h2 : G.IsVertexConnected 2)
    {d₁ d₂ : G.Dart} (hne : d₁ ≠ d₂) (hface : P.facePerm.SameCycle d₁ d₂) :
    d₁.fst ≠ d₂.fst := by
  cases nonempty_fintype V
  classical
  intro hfst
  set u : V := d₁.fst
  set ρ' : Perm G.Dart := Equiv.swap (P.rot d₁) (P.rot d₂) * P.rot
  have hrot_ne : P.rot d₁ ≠ P.rot d₂ := fun h ↦ hne (P.rot.injective h)
  have hrot_cyc : P.rot.SameCycle (P.rot d₁) (P.rot d₂) :=
    P.sameCycle_of_fst_eq _ _ (by rw [P.fst_rot, P.fst_rot]; exact hfst)
  have hrot_cnt : orbitCount ρ' = orbitCount P.rot + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hrot_ne hrot_cyc
  have hface_mul : dartRev G * ρ' =
      Equiv.swap (P.facePerm d₁) (P.facePerm d₂) * P.facePerm := by
    apply Equiv.ext
    intro d
    change (Equiv.swap (P.rot d₁) (P.rot d₂) (P.rot d)).symm =
      Equiv.swap (P.rot d₁).symm (P.rot d₂).symm (P.rot d).symm
    by_cases h1 : P.rot d = P.rot d₁
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2' : P.rot d = P.rot d₂
      · rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2',
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by simpa using congrArg Dart.symm h))
            (fun h ↦ h2' (by simpa using congrArg Dart.symm h))]
  have hf_ne : P.facePerm d₁ ≠ P.facePerm d₂ := fun h ↦ hne (P.facePerm.injective h)
  have hf_cyc : P.facePerm.SameCycle (P.facePerm d₁) (P.facePerm d₂) :=
    (Perm.SameCycle.symm ⟨1, rfl⟩).trans (hface.trans ⟨1, rfl⟩)
  have hface_cnt : orbitCount (dartRev G * ρ') = orbitCount P.facePerm + 1 := by
    rw [hface_mul]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle hf_ne hf_cyc
  have heuler4 : TauCeti.dartEulerChar ρ' (dartRev G) = 4 := by
    rw [TauCeti.dartEulerChar_eq_sum_sub_card, hrot_cnt, hface_cnt, ← Nat.card_eq_fintype_card]
    have h0 := P.euler_eq_two
    change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
      (Nat.card G.Dart : ℤ) + 2 at h0
    omega
  set K' : Subgroup (Perm G.Dart) := Subgroup.closure {ρ', dartRev G}
  have hρ'_eq : ∀ d : G.Dart, d.fst ≠ u → ρ' d = P.rot d := by
    intro d hd
    change Equiv.swap (P.rot d₁) (P.rot d₂) (P.rot d) = P.rot d
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · intro h
      have hf := congrArg (fun x : G.Dart ↦ x.fst) h
      rw [P.fst_rot, P.fst_rot] at hf
      exact hd hf
    · intro h
      have hf := congrArg (fun x : G.Dart ↦ x.fst) h
      rw [P.fst_rot, P.fst_rot] at hf
      exact hd (hf.trans hfst.symm)
  have hρ'_pow : ∀ (k : ℤ) (d : G.Dart), d.fst ≠ u → (ρ' ^ k) d = (P.rot ^ k) d := by
    intro k d hd
    induction k using Int.induction_on generalizing d with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, zpow_add_one, Perm.mul_apply (ρ' ^ (k : ℤ)) ρ',
        Perm.mul_apply (P.rot ^ (k : ℤ)) P.rot, hρ'_eq d hd,
        ih (P.rot d) (by rw [P.fst_rot]; exact hd)]
    | pred k ih =>
      rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply (ρ' ^ (-(k : ℤ))) ρ'⁻¹,
        Perm.mul_apply (P.rot ^ (-(k : ℤ))) P.rot⁻¹]
      have hinv : ρ'⁻¹ d = P.rot⁻¹ d := by
        apply ρ'.injective
        rw [Perm.inv_def, ρ'.apply_symm_apply, hρ'_eq (P.rot⁻¹ d) (by rw [P.fst_rot_inv]; exact hd),
          Perm.inv_def, P.rot.apply_symm_apply]
      rw [hinv, ih (P.rot⁻¹ d) (by rw [P.fst_rot_inv]; exact hd)]
  have hsame_vtx : ∀ x y : G.Dart, x.fst ≠ u → x.fst = y.fst → ∃ g : K', g • x = y := by
    intro x y hxu hxy
    obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq x y hxy
    refine ⟨⟨ρ' ^ k, K'.zpow_mem (Subgroup.subset_closure (by simp)) k⟩, ?_⟩
    change (ρ' ^ k) x = y
    rw [hρ'_pow k x hxu, hk]
  have hpre : (G.induce ({u}ᶜ : Set V)).Preconnected :=
    (isVertexConnected_iff.mp h2).2 (by simp)
  have hreach_ne : ∀ x y : G.Dart, x.fst ≠ u → y.fst ≠ u → ∃ g : K', g • x = y := by
    intro x y hx hy
    obtain ⟨w⟩ := hpre ⟨x.fst, hx⟩ ⟨y.fst, hy⟩
    have hwalk : ∀ {a b : ({u}ᶜ : Set V)}, (G.induce ({u}ᶜ : Set V)).Walk a b →
        ∀ dx dy : G.Dart, dx.fst = a.val → dy.fst = b.val → ∃ g : K', g • dx = dy := by
      intro a b p
      induction p with
      | @nil a =>
        intro dx dy h1 h2
        exact hsame_vtx dx dy (by rw [h1]; exact Set.mem_compl_singleton_iff.mp a.property)
          (h1.trans h2.symm)
      | @cons a b c hab _ ih =>
        intro dx dz h1 h3
        let dab : G.Dart := ⟨(a.val, b.val), hab⟩
        obtain ⟨g₁, hg₁⟩ := hsame_vtx dx dab
          (by rw [h1]; exact Set.mem_compl_singleton_iff.mp a.property) h1
        obtain ⟨g₂, hg₂⟩ := ih dab.symm dz rfl h3
        let r : K' := ⟨dartRev G, Subgroup.subset_closure (by simp)⟩
        refine ⟨g₂ * r * g₁, ?_⟩
        rw [mul_smul, mul_smul, hg₁]
        exact hg₂
    exact hwalk w x y rfl rfl
  have htrans : IsPretransitive K' G.Dart := by
    refine ⟨fun x y ↦ ?_⟩
    have hto_ne : ∀ z : G.Dart, ∃ z' : G.Dart, z'.fst ≠ u ∧ ∃ g : K', g • z = z' := by
      intro z
      by_cases hzu : z.fst = u
      · refine ⟨z.symm, fun h ↦ G.loopless.irrefl u ?_,
          ⟨⟨dartRev G, Subgroup.subset_closure (by simp)⟩, rfl⟩⟩
        have hadj := z.adj
        have hsnd : z.snd = u := h
        rw [hzu, hsnd] at hadj
        exact hadj
      · exact ⟨z, hzu, ⟨1, one_smul K' z⟩⟩
    obtain ⟨x', hx', g₁, hg₁⟩ := hto_ne x
    obtain ⟨y', hy', g₂, hg₂⟩ := hto_ne y
    obtain ⟨g₃, hg₃⟩ := hreach_ne x' y' hx' hy'
    refine ⟨g₂⁻¹ * g₃ * g₁, ?_⟩
    rw [mul_smul, mul_smul, hg₁, hg₃, ← hg₂, inv_smul_smul]
  have hne_dart : Nonempty G.Dart := ⟨d₁⟩
  have hle2 := TauCeti.dartEulerChar_le_two_of_isPretransitive htrans
  omega

/-- Every face cycle of a `PlanarRotation` on a `2`-vertex-connected graph has pairwise distinct
vertices. -/
theorem PlanarRotation.facePerm_pow_fst_injective {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    Function.Injective (fun i : Fin (Function.minimalPeriod P.facePerm d) ↦
      ((P.facePerm ^ i.val) d).fst) := by
  intro i j hij
  by_contra hne
  have hd_ne : (P.facePerm ^ i.val) d ≠ (P.facePerm ^ j.val) d := fun h ↦
    hne (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
      (by simpa only [Perm.coe_pow] using h)))
  have hcyc : P.facePerm.SameCycle ((P.facePerm ^ i.val) d) ((P.facePerm ^ j.val) d) :=
    (Perm.SameCycle.symm ⟨i.val, by rw [zpow_natCast]⟩).trans ⟨j.val, by rw [zpow_natCast]⟩
  exact P.fst_ne_of_sameCycle_facePerm h2 hd_ne hcyc hij

end SimpleGraph
