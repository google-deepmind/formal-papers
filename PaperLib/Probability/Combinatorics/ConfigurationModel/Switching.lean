module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Configuration Model: Loop/Multi-Edge Classes and Factorial-Moment Tails

This module develops the defect-class decomposition and falling-factorial tail inequalities used to
establish McKay–Wormald reduced simple-pairing asymptotics for the Bollobás configuration model:

1. **Defect counts and class decomposition**: for a pairing `σ : Equiv.Perm (HalfEdge d)`,
   `SimpleGraph.loopCount σ` counts unordered self-loop pairs, `SimpleGraph.edgeMult σ u v`
   counts half-edges of `u` paired with `v`, `SimpleGraph.multiPairCount σ` counts unordered
   distinct vertex pairs with multiplicity at least `2`, and `SimpleGraph.excessMultiCount σ`
   sums `edgeMult σ u v - 2` over unordered distinct pairs `{u, v}` with `edgeMult σ u v ≥ 3`.
   The class `SimpleGraph.pairingClass d l p t` collects pairings with counts `(l, p, t)`, and
   `SimpleGraph.pairingClass d 0 0 0` coincides with the set of simple pairings.
2. **Factorial-moment tail bounds**: exact combinatorial injections yield upper bounds on the
   falling-factorial sums of `loopCount` and `multiPairCount` against `degFactorialTwo d`
   (`L₂ = ∑ v, d v * (d v - 1)`), producing super-exponential tail bounds on `loopCount ≥ k` and
   `multiPairCount ≥ k`.

The three-stage switching inequalities are proved in
`PaperLib.Probability.Combinatorics.ConfigurationModel.SwitchingRatios` (Stages 3 and 1) and
`PaperLib.Probability.Combinatorics.ConfigurationModel.DoubleSwitch` (Stage 2).

## Main declarations

- `SimpleGraph.edgeMult`, `SimpleGraph.loopCount`, `SimpleGraph.multiPairCount`,
  `SimpleGraph.excessMultiCount`, `SimpleGraph.pairingClass`, `SimpleGraph.mem_pairingClass`,
  `SimpleGraph.mem_pairingClass_zero_iff`, `SimpleGraph.excessMultiCount_le_multiPairCount_mul_sup`.
- `SimpleGraph.degFactorialTwo`, `SimpleGraph.degFactorialTwo_eq_card_sameVertex`,
  `SimpleGraph.card_pairingFinset_filter_loopCount_ge_mul_le`,
  `SimpleGraph.card_pairingFinset_filter_multiPairCount_ge_mul_le`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset Nat

/-! ### 1. Defect counts and pairing classes -/

section DefectCounts

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- Edge multiplicity between vertices `u` and `v` in `σ`: the number of half-edges at `u` whose
partner under `σ` lies at `v`. -/
def edgeMult (σ : Equiv.Perm (HalfEdge d)) (u v : V) : ℕ :=
  #(Finset.univ.filter fun i : Fin (d u) ↦ (σ ⟨u, i⟩).1 = v)

/-- Definitional equality for `SimpleGraph.edgeMult`. -/
theorem edgeMult_def (σ : Equiv.Perm (HalfEdge d)) (u v : V) :
    edgeMult σ u v = #(Finset.univ.filter fun i : Fin (d u) ↦ (σ ⟨u, i⟩).1 = v) := rfl

omit [DecidableEq V] in
private lemma halfEdge_eq_of_fst {x : HalfEdge d} {v : V} (h : x.1 = v) :
    (⟨v, h ▸ x.2⟩ : HalfEdge d) = x := by
  cases x; cases h; rfl

/-- For any pairing `σ`, `edgeMult σ u v = edgeMult σ v u`. -/
theorem edgeMult_comm {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) (u v : V) :
    edgeMult σ u v = edgeMult σ v u := by
  rw [edgeMult_def, edgeMult_def]
  refine Finset.card_bij
    (fun i hi ↦ (Finset.mem_filter.mp hi).2 ▸ (σ ⟨u, i⟩).2)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [halfEdge_eq_of_fst hi, hσ.apply_apply]
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hσeq : σ ⟨u, i₁⟩ = σ ⟨u, i₂⟩ := by
      rw [← halfEdge_eq_of_fst h1, ← halfEdge_eq_of_fst h2, hEq]
    exact eq_of_heq (Sigma.ext_iff.mp (σ.injective hσeq)).2
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨hj ▸ (σ ⟨v, j⟩).2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [halfEdge_eq_of_fst hj, hσ.apply_apply]
    · set i : Fin (d u) := hj ▸ (σ ⟨v, j⟩).2
      have hσi : σ ⟨u, i⟩ = ⟨v, j⟩ := by
        rw [halfEdge_eq_of_fst hj, hσ.apply_apply]
      have h1 : (σ ⟨u, i⟩).1 = v := congrArg Sigma.fst hσi
      have hsig2 : (⟨v, h1 ▸ (σ ⟨u, i⟩).2⟩ : HalfEdge d) = ⟨v, j⟩ := by
        rw [halfEdge_eq_of_fst h1, hσi]
      exact eq_of_heq (Sigma.ext_iff.mp hsig2).2

/-- For every `u, v`, `edgeMult σ u v ≤ d u`. -/
theorem edgeMult_le_degree (σ : Equiv.Perm (HalfEdge d)) (u v : V) :
    edgeMult σ u v ≤ d u := by
  rw [edgeMult_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

section FintypeCounts

variable [Fintype V]

/-- Number of half-edges whose partner under `σ` lies at the same vertex. For a pairing `σ`, this
is always `2 * loopCount σ`. -/
def loopHalfEdgeCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  #(Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = x.1)

/-- Definitional equality for `SimpleGraph.loopHalfEdgeCount`. -/
theorem loopHalfEdgeCount_def (σ : Equiv.Perm (HalfEdge d)) :
    loopHalfEdgeCount σ = #(Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = x.1) := rfl

/-- Number of unordered self-loops in a pairing `σ : Equiv.Perm (HalfEdge d)`, defined as half
the number of half-edges mapped to their own vertex. -/
def loopCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  loopHalfEdgeCount σ / 2

/-- Definitional equality for `SimpleGraph.loopCount`. -/
theorem loopCount_def (σ : Equiv.Perm (HalfEdge d)) :
    loopCount σ = loopHalfEdgeCount σ / 2 := rfl

/-- For any pairing `σ`, `loopHalfEdgeCount σ` is even and equals `2 * loopCount σ`. -/
theorem two_mul_loopCount {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    2 * loopCount σ = loopHalfEdgeCount σ := by
  have heven : Even (loopHalfEdgeCount σ) := by
    let S : Finset (HalfEdge d) := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = x.1
    have hpres : ∀ x : HalfEdge d, σ x ∈ S ↔ x ∈ S := fun x ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hσ.apply_apply]
      exact eq_comm
    let ρ : Equiv.Perm {x : HalfEdge d // x ∈ S} :=
      { toFun := fun x ↦ ⟨σ x.val, (hpres x.val).mpr x.property⟩
        invFun := fun x ↦ ⟨σ x.val, (hpres x.val).mpr x.property⟩
        left_inv := fun x ↦ Subtype.ext (hσ.apply_apply x.val)
        right_inv := fun x ↦ Subtype.ext (hσ.apply_apply x.val) }
    have hρ : IsPairing ρ :=
      ⟨fun x ↦ Subtype.ext (hσ.apply_apply x.val),
       fun x hx ↦ hσ.apply_ne x.val (congrArg Subtype.val hx)⟩
    have h := even_card_of_isPairing hρ
    rw [Fintype.card_coe] at h
    exact h
  rw [loopCount_def]
  obtain ⟨k, hk⟩ := heven
  omega

/-- A pairing `σ` has `loopCount σ = 0` iff it has no self-loops. -/
theorem loopCount_eq_zero_iff {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    loopCount σ = 0 ↔ ∀ x : HalfEdge d, (σ x).1 ≠ x.1 := by
  have h2 := two_mul_loopCount hσ
  constructor
  · intro h0 x hx
    have hpos : 0 < loopHalfEdgeCount σ :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    omega
  · intro hno
    have hempty : loopHalfEdgeCount σ = 0 := by
      rw [loopHalfEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hno x (Finset.mem_filter.mp hx).2
    omega

/-- The sum of `edgeMult σ u v` over all `v` equals `d u`. -/
theorem sum_edgeMult (σ : Equiv.Perm (HalfEdge d)) (u : V) :
    ∑ v : V, edgeMult σ u v = d u := by
  simp only [edgeMult_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun v : V ↦
        Finset.univ.filter fun i : Fin (d u) ↦ (σ ⟨u, i⟩).1 = v) = Finset.univ := by
      ext i; simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ hne ?_
    exact ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2

/-- `edgeMult σ u v` equals the number of half-edges `x` at `u` sent to `v`. -/
theorem edgeMult_eq_card_halfEdge (σ : Equiv.Perm (HalfEdge d)) (u v : V) :
    edgeMult σ u v = #(Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u ∧ (σ x).1 = v) := by
  rw [edgeMult_def]
  refine Finset.card_bij (fun i _ ↦ (⟨u, i⟩ : HalfEdge d))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi)
    (fun _ _ _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2)
    (fun x hx ↦ by
      rcases x with ⟨w, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨rfl, hσ⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, rfl⟩)

/-- Twice the number of unordered distinct pairs `{u, v}` with `edgeMult σ u v ≥ 2`, i.e. the
number of ordered pairs `(u, v)` with `u ≠ v` and `edgeMult σ u v ≥ 2`. -/
def orderedMultiPairCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2)

/-- Definitional equality for `SimpleGraph.orderedMultiPairCount`. -/
theorem orderedMultiPairCount_def (σ : Equiv.Perm (HalfEdge d)) :
    orderedMultiPairCount σ =
      #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2) := rfl

/-- Number of unordered distinct vertex pairs `{u, v}` (`u ≠ v`) with multiplicity `≥ 2`. -/
def multiPairCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  orderedMultiPairCount σ / 2

/-- Definitional equality for `SimpleGraph.multiPairCount`. -/
theorem multiPairCount_def (σ : Equiv.Perm (HalfEdge d)) :
    multiPairCount σ = orderedMultiPairCount σ / 2 := rfl

/-- For any pairing `σ`, `orderedMultiPairCount σ = 2 * multiPairCount σ`. -/
theorem two_mul_multiPairCount {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    2 * multiPairCount σ = orderedMultiPairCount σ := by
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2
  have hswap : ∀ p : V × V, (p.2, p.1) ∈ S ↔ p ∈ S := fun ⟨u, v⟩ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, edgeMult_comm hσ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
  let ρ : Equiv.Perm {p : V × V // p ∈ S} :=
    { toFun := fun p ↦ ⟨(p.val.2, p.val.1), (hswap p.val).mpr p.property⟩
      invFun := fun p ↦ ⟨(p.val.2, p.val.1), (hswap p.val).mpr p.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hρ : IsPairing ρ :=
    ⟨fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨u, v⟩, hp⟩ hEq ↦
      (Finset.mem_filter.mp hp).2.1 (congrArg (fun q : {p : V × V // p ∈ S} ↦ q.val.1) hEq).symm⟩
  have heven : Even (orderedMultiPairCount σ) := by
    have h := even_card_of_isPairing hρ
    rw [Fintype.card_coe] at h
    exact h
  rw [multiPairCount_def]
  obtain ⟨k, hk⟩ := heven
  omega

/-- Twice the excess multiplicity over all distinct pairs `{u, v}` with `edgeMult σ u v ≥ 3`:
`∑_{u ≠ v} (edgeMult σ u v - 2)`. -/
def orderedExcessMultiCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2), (edgeMult σ p.1 p.2 - 2)

/-- Definitional equality for `SimpleGraph.orderedExcessMultiCount`. -/
theorem orderedExcessMultiCount_def (σ : Equiv.Perm (HalfEdge d)) :
    orderedExcessMultiCount σ =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2), (edgeMult σ p.1 p.2 - 2) := rfl

/-- Total excess multiplicity `∑_{{u,v}, u ≠ v} (edgeMult σ u v - 2)` over unordered distinct vertex
pairs. -/
def excessMultiCount (σ : Equiv.Perm (HalfEdge d)) : ℕ :=
  orderedExcessMultiCount σ / 2

/-- Definitional equality for `SimpleGraph.excessMultiCount`. -/
theorem excessMultiCount_def (σ : Equiv.Perm (HalfEdge d)) :
    excessMultiCount σ = orderedExcessMultiCount σ / 2 := rfl

/-- For any pairing `σ`, `orderedExcessMultiCount σ = 2 * excessMultiCount σ`. -/
theorem two_mul_excessMultiCount {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    2 * excessMultiCount σ = orderedExcessMultiCount σ := by
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A : Finset (V × V) := S.filter fun p ↦ e p.1 < e p.2
  let B : Finset (V × V) := S.filter fun p ↦ e p.2 < e p.1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hA hB ↦
    lt_asymm (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hunion : A ∪ B = S := by
    ext ⟨u, v⟩
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro huv
      rcases lt_or_gt_of_ne (fun h ↦ huv (e.injective h)) with h | h
      · exact Or.inl ⟨huv, h⟩
      · exact Or.inr ⟨huv, h⟩
  have hsumAB : ∑ p ∈ A, (edgeMult σ p.1 p.2 - 2) = ∑ p ∈ B, (edgeMult σ p.1 p.2 - 2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · intro ⟨u, v⟩ hp
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(v, u), by simp [A, S, hp.1.symm, hp.2], rfl⟩
    · intro ⟨u, v⟩ _; rw [edgeMult_comm hσ]
  have heven : Even (orderedExcessMultiCount σ) := by
    refine ⟨∑ p ∈ A, (edgeMult σ p.1 p.2 - 2), ?_⟩
    change ∑ p ∈ S, (edgeMult σ p.1 p.2 - 2) = _
    rw [← hunion, Finset.sum_union hdisj, hsumAB]
  rw [excessMultiCount_def]
  obtain ⟨k, hk⟩ := heven
  omega

/-- A pairing `σ` is simple iff `loopCount σ = 0` and `multiPairCount σ = 0`. -/
theorem isSimplePairing_iff_counts_zero {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    IsSimplePairing σ ↔ loopCount σ = 0 ∧ multiPairCount σ = 0 := by
  rw [isSimplePairing_iff, loopCount_eq_zero_iff hσ]
  have h2m := two_mul_multiPairCount hσ
  refine ⟨fun ⟨_, hloop, hpar⟩ ↦ ⟨hloop, ?_⟩, fun ⟨hloop, hmulti⟩ ↦ ⟨hσ, hloop, ?_⟩⟩
  · have hord0 : orderedMultiPairCount σ = 0 := by
      rw [orderedMultiPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < edgeMult σ u v)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hEq := hpar ⟨u, i⟩ ⟨u, j⟩ rfl (hi.trans hj.symm)
      exact hij (eq_of_heq (Sigma.ext_iff.mp hEq).2)
    omega
  · intro ⟨u, i⟩ ⟨v, j⟩ h1 h2
    dsimp only at h1; subst h1
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    have hne_v : u ≠ (σ ⟨u, i⟩).1 := (hloop ⟨u, i⟩).symm
    have hge2 : 2 ≤ edgeMult σ u (σ ⟨u, i⟩).1 := by
      rw [edgeMult_def]
      refine Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [h2.symm], hij⟩
    have hpos : 0 < orderedMultiPairCount σ :=
      Finset.card_pos.mpr ⟨(u, (σ ⟨u, i⟩).1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_v, hge2⟩⟩
    omega

/-- Whenever `multiPairCount σ = 0`, automatically `excessMultiCount σ = 0`. -/
theorem excessMultiCount_eq_zero_of_multiPairCount_eq_zero {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsPairing σ) (hp : multiPairCount σ = 0) :
    excessMultiCount σ = 0 := by
  have h2m := two_mul_multiPairCount hσ
  have h2t := two_mul_excessMultiCount hσ
  have hord : orderedExcessMultiCount σ = 0 := by
    rw [orderedExcessMultiCount_def]
    refine Finset.sum_eq_zero fun p hp' ↦ ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp').2
    have hlt2 : edgeMult σ p.1 p.2 < 2 := by
      by_contra hge
      have hpos : 0 < orderedMultiPairCount σ :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, by omega⟩⟩
      omega
    exact Nat.sub_eq_zero_of_le (by omega)
  omega

/-- The class `C(l, p, t)` of pairings on `HalfEdge d` with `loopCount σ = l`,
`multiPairCount σ = p`, and `excessMultiCount σ = t`. -/
def pairingClass (d : V → ℕ) (l p t : ℕ) : Finset (Equiv.Perm (HalfEdge d)) :=
  (pairingFinset (HalfEdge d)).filter fun σ ↦
    loopCount σ = l ∧ multiPairCount σ = p ∧ excessMultiCount σ = t

/-- Definitional equality for `SimpleGraph.pairingClass`. -/
theorem pairingClass_def (d : V → ℕ) (l p t : ℕ) :
    pairingClass d l p t =
      (pairingFinset (HalfEdge d)).filter fun σ ↦
        loopCount σ = l ∧ multiPairCount σ = p ∧ excessMultiCount σ = t := rfl

@[simp, grind =]
theorem mem_pairingClass {l p t : ℕ} {σ : Equiv.Perm (HalfEdge d)} :
    σ ∈ pairingClass d l p t ↔
      IsPairing σ ∧ loopCount σ = l ∧ multiPairCount σ = p ∧ excessMultiCount σ = t := by
  simp [pairingClass_def]

/-- `pairingClass d 0 0 0` consists precisely of the simple pairings on `HalfEdge d`. -/
theorem mem_pairingClass_zero_iff {σ : Equiv.Perm (HalfEdge d)} :
    σ ∈ pairingClass d 0 0 0 ↔ IsSimplePairing σ := by
  rw [mem_pairingClass]
  constructor
  · rintro ⟨hσ, hl, hp, _⟩
    exact (isSimplePairing_iff_counts_zero hσ).mpr ⟨hl, hp⟩
  · intro hsimple
    have ⟨hl, hp⟩ := (isSimplePairing_iff_counts_zero hsimple.isPairing).mp hsimple
    exact ⟨hsimple.isPairing, hl, hp,
      excessMultiCount_eq_zero_of_multiPairCount_eq_zero hsimple.isPairing hp⟩

/-- Deterministic upper bound `excessMultiCount σ ≤ multiPairCount σ * Δ`. -/
theorem excessMultiCount_le_multiPairCount_mul_sup
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    excessMultiCount σ ≤ multiPairCount σ * Finset.univ.sup d := by
  have h2m := two_mul_multiPairCount hσ
  have h2t := two_mul_excessMultiCount hσ
  set Δ := Finset.univ.sup d
  let M : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2
  have hord : orderedExcessMultiCount σ ≤ orderedMultiPairCount σ * Δ := by
    rw [orderedExcessMultiCount_def, orderedMultiPairCount_def]
    calc ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2), (edgeMult σ p.1 p.2 - 2)
        = ∑ p ∈ M, (edgeMult σ p.1 p.2 - 2) := by
          symm
          refine Finset.sum_subset (fun p hp ↦ by
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1) ?_
          intro p hp hnot
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
          have : ¬ 2 ≤ edgeMult σ p.1 p.2 := fun h2 ↦ hnot ⟨hp, h2⟩
          omega
      _ ≤ ∑ _p ∈ M, Δ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact (Nat.sub_le _ _).trans ((edgeMult_le_degree σ p.1 p.2).trans
            (Finset.le_sup (Finset.mem_univ p.1)))
      _ = #M * Δ := by rw [Finset.sum_const, smul_eq_mul]
  rw [← h2t, ← h2m, mul_assoc] at hord
  omega

end FintypeCounts

end DefectCounts

/-! ### 2. Factorial-moment tail bounds for loops and multi-edges -/

section FactorialTails

section DegFactorialTwo

variable {V : Type*} [Fintype V]

/-- The second factorial moment of a degree sequence: `L₂ = ∑ v, d v * (d v - 1)`. -/
def degFactorialTwo (d : V → ℕ) : ℕ :=
  ∑ v : V, d v * (d v - 1)

/-- Definitional equality for `SimpleGraph.degFactorialTwo`. -/
theorem degFactorialTwo_def (d : V → ℕ) :
    degFactorialTwo d = ∑ v : V, d v * (d v - 1) := rfl

/-- Upper bound `degFactorialTwo d ≤ (∑ v, d v) * Finset.univ.sup d`. -/
theorem degFactorialTwo_le_sum_mul_sup (d : V → ℕ) :
    degFactorialTwo d ≤ (∑ v : V, d v) * Finset.univ.sup d := by
  rw [degFactorialTwo_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ ↦
    Nat.mul_le_mul_left (d v) ((Nat.sub_le _ _).trans (Finset.le_sup (Finset.mem_univ v)))

end DegFactorialTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- `degFactorialTwo d` counts ordered pairs of distinct half-edges at the same vertex. -/
theorem degFactorialTwo_eq_card_sameVertex (d : V → ℕ) :
    degFactorialTwo d =
      #(Finset.univ.filter fun p : HalfEdge d × HalfEdge d ↦ p.1.1 = p.2.1 ∧ p.1 ≠ p.2) := by
  rw [degFactorialTwo_def]
  let S : Finset (Σ v : V, {p : Fin (d v) × Fin (d v) // p.1 ≠ p.2}) :=
    Finset.univ.sigma fun v : V ↦ Finset.univ
  have hbij : #(Finset.univ.filter fun p : HalfEdge d × HalfEdge d ↦
      p.1.1 = p.2.1 ∧ p.1 ≠ p.2) = #S := by
    refine Finset.card_bij
      (fun p hp ↦ ⟨p.1.1, ⟨(p.1.2, (Finset.mem_filter.mp hp).2.1 ▸ p.2.2), fun heq ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        have h2 : (⟨p.1.1, hp'.1 ▸ p.2.2⟩ : HalfEdge d) = p.2 := halfEdge_eq_of_fst hp'.1.symm
        exact hp'.2 (by rw [← h2]; exact Sigma.ext rfl (heq_of_eq heq))⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.1
        have hfst : p₁.1.1 = p₂.1.1 := (Sigma.mk.inj_iff.mp hEq).1
        have hsnd := (Sigma.mk.inj_iff.mp hEq).2
        rcases p₁ with ⟨⟨v₁, i₁⟩, ⟨w₁, j₁⟩⟩
        rcases p₂ with ⟨⟨v₂, i₂⟩, ⟨w₂, j₂⟩⟩
        dsimp only at h1 h2 hfst hsnd
        subst h1; subst h2; subst hfst
        have hpair := Subtype.ext_iff.mp (eq_of_heq hsnd)
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rfl)
      (fun ⟨v, ⟨⟨i, j⟩, hij⟩⟩ _ ↦ ⟨(⟨v, i⟩, ⟨v, j⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
          fun h ↦ hij (eq_of_heq (Sigma.ext_iff.mp h).2)⟩, rfl⟩)
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.card_univ, Fintype.card_subtype]
  have hdiag : #(Finset.univ.filter fun p : Fin (d v) × Fin (d v) ↦ p.1 = p.2) = d v := by
    refine (Finset.card_bij (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        dsimp only at heq h1 h2; subst heq; subst h1; subst h2; rfl)
      (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)).trans (by simp)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (d v) × Fin (d v)))) (p := fun p ↦ p.1 = p.2)
  rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  rw [Nat.mul_sub_one]
  exact Nat.sub_eq_of_eq_add' htot.symm

/-- Exact count of pairings agreeing with `k` given disjoint pairs `(a i, b i)` on a finite type
`α` of even cardinality `2 * m`:
`#({σ ∈ pairingFinset α | ∀ i, σ (a i) = b i}) * ∏ j < k, (2m - 1 - 2j) = #(pairingFinset α)`. -/
private lemma card_pairingFinset_filter_pairs_mul
    {α : Type*} [Fintype α] [DecidableEq α] {k m : ℕ}
    (hcard : Fintype.card α = 2 * m)
    {a b : Fin k → α} (hinj : Function.Injective (Sum.elim a b)) :
    #((pairingFinset α).filter (fun σ ↦ ∀ i, σ (a i) = b i)) *
        ∏ j ∈ Finset.range k, (Fintype.card α - 1 - 2 * j) =
      #(pairingFinset α) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm α) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
  have heven : Even (Fintype.card α) := ⟨m, by omega⟩
  have hreal := uniformPairingMeasure_real_pairs hinj heven
  have hset : ({σ : Equiv.Perm α | ∀ i, σ (a i) = b i} : Set (Equiv.Perm α)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i, σ (a i) = b i) :
        Finset (Equiv.Perm α)) : Set (Equiv.Perm α)) := by ext σ; simp
  have hinter : pairingFinset α ∩ Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ i, σ (a i) = b i) =
      (pairingFinset α).filter (fun σ ↦ ∀ i, σ (a i) = b i) := by ext σ; simp
  have hmeas : (uniformPairingMeasure α).real {σ : Equiv.Perm α | ∀ i, σ (a i) = b i} =
      (#((pairingFinset α).filter (fun σ ↦ ∀ i, σ (a i) = b i)) : ℝ) /
        (#(pairingFinset α) : ℝ) := by
    rw [MeasureTheory.measureReal_def, uniformPairingMeasure_def, hset,
      ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hmeas] at hreal
  have hScard : #(Finset.univ.image (Sum.elim a b)) = 2 * k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have h2k : 2 * k ≤ Fintype.card α := hScard ▸ Finset.card_le_univ _
  have hprod_pos : (0 : ℝ) < (∏ j ∈ Finset.range k, (Fintype.card α - 1 - 2 * j) : ℕ) := by
    exact_mod_cast Finset.prod_pos fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      omega
  have hprod_eq : (∏ j ∈ Finset.range k, ((Fintype.card α : ℝ) - 1 - 2 * (j : ℝ))) =
      ((∏ j ∈ Finset.range k, (Fintype.card α - 1 - 2 * j) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega : 2 * j ≤ Fintype.card α - 1),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]
    push_cast; ring
  have hPpos : (0 : ℝ) < (#(pairingFinset α) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (pairingFinset_nonempty_iff.mpr heven)
  rw [hprod_eq, div_eq_div_iff hPpos.ne' hprod_pos.ne', one_mul] at hreal
  exact_mod_cast hreal

/-- Lower bound on the odd product: if `2 * k ≤ L`, then
`(L - 2 * k) ^ k ≤ ∏ j ∈ Finset.range k, (L - 1 - 2 * j)`. -/
private lemma pow_le_prod_sub_two_mul {L k : ℕ} (hk : 2 * k ≤ L) :
    (L - 2 * k) ^ k ≤ ∏ j ∈ Finset.range k, (L - 1 - 2 * j) := by
  calc (L - 2 * k) ^ k = ∏ _j ∈ Finset.range k, (L - 2 * k) := by simp
    _ ≤ ∏ j ∈ Finset.range k, (L - 1 - 2 * j) :=
      Finset.prod_le_prod fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        omega

/-- Helper: extending an injective pair-sequence `f : Fin k → α × α` by a fresh pair `(x, y)`
(`x ≠ y`, neither in the image of `f`) yields an injective sequence `Fin.snoc f (x, y)`. -/
private lemma injective_sumElim_snoc {α : Type*} {k : ℕ}
    {f : Fin k → α × α} {x y : α}
    (hinj : Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)))
    (hxy : x ≠ y)
    (hx : ∀ s : Fin k ⊕ Fin k, Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2) s ≠ x)
    (hy : ∀ s : Fin k ⊕ Fin k, Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2) s ≠ y) :
    Function.Injective
      (Sum.elim
        (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ α × α) f (x, y) i).1)
        (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ α × α) f (x, y) i).2)) := by
  intro s₁ s₂ hs
  rcases s₁ with i₁ | i₁ <;> rcases s₂ with i₂ | i₂
  · revert hs
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
      intro hs <;> simp only [Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc] at hs
    · rfl
    · exact (hx (Sum.inl j₂) hs.symm).elim
    · exact (hx (Sum.inl j₁) hs).elim
    · cases hinj (a₁ := Sum.inl j₁) (a₂ := Sum.inl j₂) hs; rfl
  · revert hs
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
      intro hs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc] at hs
    · exact (hxy hs).elim
    · exact (hx (Sum.inr j₂) hs.symm).elim
    · exact (hy (Sum.inl j₁) hs).elim
    · exact absurd (hinj (a₁ := Sum.inl j₁) (a₂ := Sum.inr j₂) hs) (by simp)
  · revert hs
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
      intro hs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc] at hs
    · exact (hxy hs.symm).elim
    · exact (hy (Sum.inl j₂) hs.symm).elim
    · exact (hx (Sum.inr j₁) hs).elim
    · exact absurd (hinj (a₁ := Sum.inr j₁) (a₂ := Sum.inl j₂) hs) (by simp)
  · revert hs
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
      intro hs <;> simp only [Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc] at hs
    · rfl
    · exact (hy (Sum.inr j₂) hs.symm).elim
    · exact (hy (Sum.inr j₁) hs).elim
    · cases hinj (a₁ := Sum.inr j₁) (a₂ := Sum.inr j₂) hs; rfl

/-- Falling product lower bound: if `k ≤ n`, then `c ^ k * k ! ≤ ∏ j < k, c * (n - j)`. -/
private lemma pow_mul_factorial_le_prod_sub (c n k : ℕ) (hk : k ≤ n) :
    c ^ k * k ! ≤ ∏ j ∈ Finset.range k, (c * (n - j)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  refine Nat.mul_le_mul_left (c ^ k) ?_
  have hfac : ∀ m : ℕ, m ! = ∏ j ∈ Finset.range m, (j + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
  calc k ! = ∏ j ∈ Finset.range k, (j + 1) := hfac k
    _ = ∏ j ∈ Finset.range k, (k - j) := by
        rw [← Finset.prod_range_reflect (fun j ↦ j + 1) k]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        omega
    _ ≤ ∏ j ∈ Finset.range k, (n - j) :=
        Finset.prod_le_prod (fun _ _ ↦ by omega)

/-- Every pairing `σ` satisfies `∏ j < k, 2 * (loopCount σ - j) ≤ #T_k` where `T_k` is the set of
injective `k`-tuples of oriented self-loops `(a i, b i)` in `σ`. -/
private lemma card_loopTuples_ge_prod {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (2 * (loopCount σ - j)) ≤
      #(Finset.univ.filter fun f : Fin k → HalfEdge d × HalfEdge d ↦
        Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)) ∧
          ∀ i, (f i).1.1 = (f i).2.1 ∧ σ (f i).1 = (f i).2) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    refine Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rintro (i | i) <;> exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [Finset.prod_range_succ]
    let T_k := Finset.univ.filter fun f : Fin k → HalfEdge d × HalfEdge d ↦
      Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)) ∧
        ∀ i, (f i).1.1 = (f i).2.1 ∧ σ (f i).1 = (f i).2
    let T_succ := Finset.univ.filter fun f : Fin (k + 1) → HalfEdge d × HalfEdge d ↦
      Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)) ∧
        ∀ i, (f i).1.1 = (f i).2.1 ∧ σ (f i).1 = (f i).2
    let Lset : Finset (HalfEdge d) := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = x.1
    have hLcard : #Lset = 2 * loopCount σ := (two_mul_loopCount hσ).symm
    let used (f : Fin k → HalfEdge d × HalfEdge d) : Finset (HalfEdge d) :=
      Finset.univ.image (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2))
    let Fib (f : Fin k → HalfEdge d × HalfEdge d) : Finset (HalfEdge d) := Lset \ used f
    let P := T_k.sigma Fib
    have hPcard : #T_k * (2 * (loopCount σ - k)) ≤ #P := by
      rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hused_le : #(used f) ≤ 2 * k := by
        calc #(used f) ≤ #(Finset.univ : Finset (Fin k ⊕ Fin k)) := Finset.card_image_le
          _ = 2 * k := by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      have hsub : #Lset - #(used f) ≤ #(Fib f) := Finset.le_card_sdiff _ _
      omega
    have hinj : #P ≤ #T_succ := by
      refine Finset.card_le_card_of_injOn (fun q ↦ Fin.snoc q.1 (q.2, σ q.2)) ?_ ?_
      · intro ⟨f, x⟩ hq
        simp only [P, T_k, Fib, Lset, used, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists] at hq
        rcases hq with ⟨⟨hinjf, hallf⟩, hxloop, hxnot⟩
        have hσxnot : ∀ s : Fin k ⊕ Fin k,
            Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2) s ≠ σ x := by
          intro s hs
          cases s with
          | inl i =>
            have h1 : (f i).1 = σ x := hs
            have h2 : (f i).2 = x := by rw [← (hallf i).2, h1, hσ.apply_apply]
            exact hxnot (Sum.inr i) h2
          | inr i =>
            have h1 : (f i).2 = σ x := hs
            have h2 : (f i).1 = x := by
              rw [← hσ.apply_apply (f i).1, (hallf i).2, h1, hσ.apply_apply]
            exact hxnot (Sum.inl i) h2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
        · exact injective_sumElim_snoc hinjf (hσ.apply_ne x).symm hxnot hσxnot
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last]; exact ⟨hxloop.symm, trivial⟩
          · simp only [Fin.snoc_castSucc]; exact hallf j
      · intro ⟨f₁, x₁⟩ _ ⟨f₂, x₂⟩ _ hEq
        have hf : f₁ = f₂ := by
          funext j; simpa using congrFun hEq j.castSucc
        have hx : x₁ = x₂ := by
          have h := congrFun hEq (Fin.last k)
          simp only [Fin.snoc_last] at h
          exact (Prod.mk.inj h).1
        subst hf; subst hx; rfl
    exact (Nat.mul_le_mul_right _ ih).trans (hPcard.trans hinj)

/-- **Factorial-moment loop tail bound**: for any even total degree `L = ∑ v, d v` and any `k`
with `2 * k ≤ L`,
`#({σ ∈ pairingFinset (HalfEdge d) | k ≤ loopCount σ}) * (2^k * k! * (L - 2k)^k) ≤
  #(pairingFinset (HalfEdge d)) * (degFactorialTwo d)^k`. -/
theorem card_pairingFinset_filter_loopCount_ge_mul_le
    {k : ℕ} (heven : Even (∑ v : V, d v)) (hk : 2 * k ≤ ∑ v : V, d v) :
    #((pairingFinset (HalfEdge d)).filter (fun σ ↦ k ≤ loopCount σ)) *
        (2 ^ k * k ! * (∑ v : V, d v - 2 * k) ^ k) ≤
      #(pairingFinset (HalfEdge d)) * (degFactorialTwo d) ^ k := by
  obtain ⟨m, hm⟩ := heven
  have hcardH : Fintype.card (HalfEdge d) = 2 * m := by rw [card_halfEdge]; omega
  set L := ∑ v : V, d v
  set L₂ := degFactorialTwo d
  let GoodF := Finset.univ.filter fun f : Fin k → HalfEdge d × HalfEdge d ↦
    Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)) ∧
      ∀ i, (f i).1.1 = (f i).2.1
  let Pairs := (pairingFinset (HalfEdge d)).filter (fun σ ↦ k ≤ loopCount σ)
  let Inc := Pairs.sigma fun σ ↦ GoodF.filter fun f ↦ ∀ i, σ (f i).1 = (f i).2
  have hInc_ge : #Pairs * (2 ^ k * k !) ≤ #Inc := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hσp : IsPairing σ := mem_pairingFinset.mp (Finset.mem_filter.mp hσ).1
    have hσk : k ≤ loopCount σ := (Finset.mem_filter.mp hσ).2
    have hfilt : GoodF.filter (fun f ↦ ∀ i, σ (f i).1 = (f i).2) =
        Finset.univ.filter fun f : Fin k → HalfEdge d × HalfEdge d ↦
          Function.Injective (Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)) ∧
            ∀ i, (f i).1.1 = (f i).2.1 ∧ σ (f i).1 = (f i).2 := by
      ext f
      simp only [GoodF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun i ↦ ⟨h2 i, h3 i⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun i ↦ (h2 i).1⟩, fun i ↦ (h2 i).2⟩⟩
    rw [hfilt]
    exact (pow_mul_factorial_le_prod_sub 2 (loopCount σ) k hσk).trans
      (card_loopTuples_ge_prod hσp k)
  let Inc' := GoodF.sigma fun f ↦ (pairingFinset (HalfEdge d)).filter fun σ ↦
    ∀ i, σ (f i).1 = (f i).2
  have hInc_le : #Inc ≤ #Inc' := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_
    · intro ⟨σ, f⟩ hq
      simp only [Inc, Inc', Pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hq ⊢
      exact ⟨hq.2.1, hq.1.1, hq.2.2⟩
    · intro ⟨σ₁, f₁⟩ _ ⟨σ₂, f₂⟩ _ hEq
      have hf : f₁ = f₂ := (Sigma.mk.inj_iff.mp hEq).1
      have hσ : σ₁ = σ₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      subst hf; subst hσ; rfl
  have hGoodF_le : #GoodF ≤ L₂ ^ k := by
    let Same := Finset.univ.filter fun p : HalfEdge d × HalfEdge d ↦ p.1.1 = p.2.1 ∧ p.1 ≠ p.2
    have hsub : GoodF ⊆ Fintype.piFinset (fun _ : Fin k ↦ Same) := by
      intro f hf
      simp only [GoodF, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2 i, fun heq ↦ ?_⟩
      exact absurd (hf.1 (a₁ := Sum.inl i) (a₂ := Sum.inr i) heq) (by simp)
    calc #GoodF ≤ #(Fintype.piFinset (fun _ : Fin k ↦ Same)) := Finset.card_le_card hsub
      _ = (#Same) ^ k := by rw [Fintype.card_piFinset_const]
      _ = L₂ ^ k := by rw [← degFactorialTwo_eq_card_sameVertex d]
  have hprod_le :
      (L - 2 * k) ^ k ≤ ∏ j ∈ Finset.range k, (Fintype.card (HalfEdge d) - 1 - 2 * j) := by
    rw [card_halfEdge]
    exact pow_le_prod_sub_two_mul hk
  have hInc'_mul : #Inc' * (L - 2 * k) ^ k ≤ #GoodF * #(pairingFinset (HalfEdge d)) := by
    rw [Finset.card_sigma, Finset.sum_mul]
    calc _ ≤ ∑ _f ∈ GoodF, #(pairingFinset (HalfEdge d)) := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have hinjf := (Finset.mem_filter.mp hf).2.1
          have hmul := card_pairingFinset_filter_pairs_mul hcardH hinjf
          calc _ ≤ #((pairingFinset (HalfEdge d)).filter (fun σ ↦ ∀ i, σ (f i).1 = (f i).2)) *
                ∏ j ∈ Finset.range k, (Fintype.card (HalfEdge d) - 1 - 2 * j) :=
              Nat.mul_le_mul_left _ hprod_le
            _ = #(pairingFinset (HalfEdge d)) := hmul
      _ = #GoodF * #(pairingFinset (HalfEdge d)) := by rw [Finset.sum_const, smul_eq_mul]
  calc #Pairs * (2 ^ k * k ! * (L - 2 * k) ^ k)
      = (#Pairs * (2 ^ k * k !)) * (L - 2 * k) ^ k := by ring
    _ ≤ #Inc * (L - 2 * k) ^ k := Nat.mul_le_mul_right _ hInc_ge
    _ ≤ #Inc' * (L - 2 * k) ^ k := Nat.mul_le_mul_right _ hInc_le
    _ ≤ #GoodF * #(pairingFinset (HalfEdge d)) := hInc'_mul
    _ ≤ L₂ ^ k * #(pairingFinset (HalfEdge d)) := Nat.mul_le_mul_right _ hGoodF_le
    _ = #(pairingFinset (HalfEdge d)) * L₂ ^ k := mul_comm _ _

/-- Helper: flatten a `k`-tuple of double-edge quadruples `((a₁, a₂), (b₁, b₂))` into a
`(Fin (2 * k) → HalfEdge d) × (Fin (2 * k) → HalfEdge d)` pair of endpoint vectors. -/
private def doubleEdgeLeft {α : Type*} {k : ℕ}
    (f : Fin k → (α × α) × (α × α)) (i : Fin (2 * k)) : α :=
  if h : i.val < k then (f ⟨i.val, h⟩).1.1 else (f ⟨i.val - k, by omega⟩).1.2

private def doubleEdgeRight {α : Type*} {k : ℕ}
    (f : Fin k → (α × α) × (α × α)) (i : Fin (2 * k)) : α :=
  if h : i.val < k then (f ⟨i.val, h⟩).2.1 else (f ⟨i.val - k, by omega⟩).2.2

omit [Fintype V] [DecidableEq V] in
/-- Extending a valid `k`-tuple of vertex-pair-disjoint double edges by a fresh double edge
`((a₁, a₂), (b₁, b₂))` on a fresh unordered vertex pair `{u, v}` (`u ≠ v`) preserves injectivity
of all `4 * (k + 1)` endpoints. -/
private lemma injective_doubleEdge_snoc {k : ℕ} {σ : Equiv.Perm (HalfEdge d)}
    {f : Fin k → (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)}
    {a₁ a₂ b₁ b₂ : HalfEdge d}
    (hdist : ∀ i : Fin k, (f i).1.1.1 = (f i).1.2.1 ∧ (f i).2.1.1 = (f i).2.2.1 ∧
      (f i).1.1.1 ≠ (f i).2.1.1 ∧ (f i).1.1 ≠ (f i).1.2 ∧ (f i).2.1 ≠ (f i).2.2)
    (hpairs : ∀ i j : Fin k, i ≠ j →
      ¬ ((f i).1.1.1 = (f j).1.1.1 ∧ (f i).2.1.1 = (f j).2.1.1) ∧
      ¬ ((f i).1.1.1 = (f j).2.1.1 ∧ (f i).2.1.1 = (f j).1.1.1))
    (hnew : a₁.1 = a₂.1 ∧ b₁.1 = b₂.1 ∧ a₁.1 ≠ b₁.1 ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂)
    (hfresh : ∀ i : Fin k,
      ¬ (a₁.1 = (f i).1.1.1 ∧ b₁.1 = (f i).2.1.1) ∧
      ¬ (a₁.1 = (f i).2.1.1 ∧ b₁.1 = (f i).1.1.1))
    (hσ : IsPairing σ)
    (hfσ : ∀ i : Fin k, σ (f i).1.1 = (f i).2.1 ∧ σ (f i).1.2 = (f i).2.2)
    (hnewσ : σ a₁ = b₁ ∧ σ a₂ = b₂) :
    Function.Injective
      (Sum.elim
        (doubleEdgeLeft (Fin.snoc (α := fun _ ↦ (HalfEdge d × HalfEdge d) ×
          (HalfEdge d × HalfEdge d)) f ((a₁, a₂), (b₁, b₂))))
        (doubleEdgeRight (Fin.snoc (α := fun _ ↦ (HalfEdge d × HalfEdge d) ×
          (HalfEdge d × HalfEdge d)) f ((a₁, a₂), (b₁, b₂))))) := by
  let g : Fin (k + 1) → (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) :=
    Fin.snoc f ((a₁, a₂), (b₁, b₂))
  have hg_dist : ∀ i : Fin (k + 1), (g i).1.1.1 = (g i).1.2.1 ∧ (g i).2.1.1 = (g i).2.2.1 ∧
      (g i).1.1.1 ≠ (g i).2.1.1 ∧ (g i).1.1 ≠ (g i).1.2 ∧ (g i).2.1 ≠ (g i).2.2 := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [g] using hnew
    · simpa [g] using hdist j
  have hg_σ : ∀ i : Fin (k + 1), σ (g i).1.1 = (g i).2.1 ∧ σ (g i).1.2 = (g i).2.2 := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [g] using hnewσ
    · simpa [g] using hfσ j
  have hg_pairs : ∀ i j : Fin (k + 1), i ≠ j →
      ¬ ((g i).1.1.1 = (g j).1.1.1 ∧ (g i).2.1.1 = (g j).2.1.1) ∧
      ¬ ((g i).1.1.1 = (g j).2.1.1 ∧ (g i).2.1.1 = (g j).1.1.1) := by
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · exact (hij rfl).elim
    · simpa [g] using hfresh j'
    · have h := hfresh i'
      simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨fun ⟨h1, h2⟩ ↦ h.1 ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ h.2 ⟨h2.symm, h1.symm⟩⟩
    · have hne : i' ≠ j' := fun h ↦ hij (by subst h; rfl)
      simpa [g] using hpairs i' j' hne
  have endpoint_eq_imp : ∀ (i j : Fin (k + 1)) (s₁ s₂ : Bool) (t₁ t₂ : Bool),
      (if s₁ then (if t₁ then (g i).1.1 else (g i).1.2)
       else (if t₁ then (g i).2.1 else (g i).2.2)) =
      (if s₂ then (if t₂ then (g j).1.1 else (g j).1.2)
       else (if t₂ then (g j).2.1 else (g j).2.2)) →
      i = j ∧ s₁ = s₂ ∧ t₁ = t₂ := by
    intro i j s₁ s₂ t₁ t₂ heq
    have hval : ∀ (idx : Fin (k + 1)) (s t : Bool),
        let x := if s then (if t then (g idx).1.1 else (g idx).1.2)
                 else (if t then (g idx).2.1 else (g idx).2.2)
        (x.1 = if s then (g idx).1.1.1 else (g idx).2.1.1) ∧
        ((σ x).1 = if s then (g idx).2.1.1 else (g idx).1.1.1) := by
      intro idx s t
      have hd := hg_dist idx
      have hs := hg_σ idx
      cases s <;> cases t <;> simp [hd.1, hd.2.1, hs.1, hs.2, hσ.apply_eq_iff.mp hs.1,
        hσ.apply_eq_iff.mp hs.2]
    have h1 := hval i s₁ t₁
    have h2 := hval j s₂ t₂
    have hfst : (if s₁ then (g i).1.1.1 else (g i).2.1.1) =
        (if s₂ then (g j).1.1.1 else (g j).2.1.1) := by
      rw [← h1.1, ← h2.1, heq]
    have hpfst : (if s₁ then (g i).2.1.1 else (g i).1.1.1) =
        (if s₂ then (g j).2.1.1 else (g j).1.1.1) := by
      rw [← h1.2, ← h2.2, heq]
    have hij : i = j := by
      by_contra hne
      have hp := hg_pairs i j hne
      cases s₁ <;> cases s₂ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfst hpfst
      · exact hp.1 ⟨hpfst, hfst⟩
      · exact hp.2 ⟨hpfst, hfst⟩
      · exact hp.2 ⟨hfst, hpfst⟩
      · exact hp.1 ⟨hfst, hpfst⟩
    subst hij
    have hs : s₁ = s₂ := by
      cases s₁ <;> cases s₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfst
        exact ((hg_dist i).2.2.1 hfst.symm).elim
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfst
        exact ((hg_dist i).2.2.1 hfst).elim
      · rfl
    subst hs
    have ht : t₁ = t₂ := by
      cases s₁ <;> cases t₁ <;> cases t₂ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
      · rfl
      · exact ((hg_dist i).2.2.2.2 heq.symm).elim
      · exact ((hg_dist i).2.2.2.2 heq).elim
      · rfl
      · rfl
      · exact ((hg_dist i).2.2.2.1 heq.symm).elim
      · exact ((hg_dist i).2.2.2.1 heq).elim
      · rfl
    exact ⟨rfl, rfl, ht⟩
  intro x₁ x₂ hx
  rcases x₁ with i₁ | i₁ <;> rcases x₂ with i₂ | i₂
  · simp only [Sum.elim_inl, doubleEdgeLeft] at hx
    by_cases h₁ : i₁.val < k + 1 <;> by_cases h₂ : i₂.val < k + 1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at hx
    · have ⟨hi, _, _⟩ := endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val, h₂⟩ true true true true hx
      exact congrArg Sum.inl (Fin.ext (Fin.mk.inj hi))
    · have ⟨_, _, ht⟩ :=
        endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val - (k + 1), by omega⟩ true true true false hx
      exact absurd ht (by decide)
    · have ⟨_, _, ht⟩ :=
        endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val, h₂⟩ true true false true hx
      exact absurd ht (by decide)
    · have ⟨hi, _, _⟩ := endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val - (k + 1), by omega⟩
        true true false false hx
      have hv : i₁.val - (k + 1) = i₂.val - (k + 1) := Fin.mk.inj hi
      exact congrArg Sum.inl (Fin.ext (by omega))
  · simp only [Sum.elim_inl, Sum.elim_inr, doubleEdgeLeft, doubleEdgeRight] at hx
    by_cases h₁ : i₁.val < k + 1 <;> by_cases h₂ : i₂.val < k + 1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at hx
    · have ⟨_, hs, _⟩ := endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val, h₂⟩ true false true true hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ :=
        endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val - (k + 1), by omega⟩ true false true false hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ :=
        endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val, h₂⟩ true false false true hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ := endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val - (k + 1), by omega⟩
        true false false false hx
      exact absurd hs (by decide)
  · simp only [Sum.elim_inl, Sum.elim_inr, doubleEdgeLeft, doubleEdgeRight] at hx
    by_cases h₁ : i₁.val < k + 1 <;> by_cases h₂ : i₂.val < k + 1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at hx
    · have ⟨_, hs, _⟩ := endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val, h₂⟩ false true true true hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ :=
        endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val - (k + 1), by omega⟩ false true true false hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ :=
        endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val, h₂⟩ false true false true hx
      exact absurd hs (by decide)
    · have ⟨_, hs, _⟩ := endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val - (k + 1), by omega⟩
        false true false false hx
      exact absurd hs (by decide)
  · simp only [Sum.elim_inr, doubleEdgeRight] at hx
    by_cases h₁ : i₁.val < k + 1 <;> by_cases h₂ : i₂.val < k + 1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at hx
    · have ⟨hi, _, _⟩ := endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val, h₂⟩ false false true true hx
      exact congrArg Sum.inr (Fin.ext (Fin.mk.inj hi))
    · have ⟨_, _, ht⟩ :=
        endpoint_eq_imp ⟨i₁.val, h₁⟩ ⟨i₂.val - (k + 1), by omega⟩ false false true false hx
      exact absurd ht (by decide)
    · have ⟨_, _, ht⟩ :=
        endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val, h₂⟩ false false false true hx
      exact absurd ht (by decide)
    · have ⟨hi, _, _⟩ := endpoint_eq_imp ⟨i₁.val - (k + 1), by omega⟩ ⟨i₂.val - (k + 1), by omega⟩
        false false false false hx
      have hv : i₁.val - (k + 1) = i₂.val - (k + 1) := Fin.mk.inj hi
      exact congrArg Sum.inr (Fin.ext (by omega))

/-- Every pairing `σ` satisfies `∏ j < k, 4 * (multiPairCount σ - j) ≤ #D_k`, where `D_k` is the
set of `k`-tuples of vertex-pair-distinct double edges `((a₁, a₂), (b₁, b₂))` occurring in `σ`. -/
private lemma card_doubleTuples_ge_prod {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (4 * (multiPairCount σ - j)) ≤
      #(Finset.univ.filter fun f : Fin k →
          (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
        (∀ i, (f i).1.1.1 = (f i).1.2.1 ∧ (f i).2.1.1 = (f i).2.2.1 ∧
          (f i).1.1.1 ≠ (f i).2.1.1 ∧ (f i).1.1 ≠ (f i).1.2 ∧ (f i).2.1 ≠ (f i).2.2 ∧
          σ (f i).1.1 = (f i).2.1 ∧ σ (f i).1.2 = (f i).2.2) ∧
        (∀ i j, i ≠ j →
          ¬ ((f i).1.1.1 = (f j).1.1.1 ∧ (f i).2.1.1 = (f j).2.1.1) ∧
          ¬ ((f i).1.1.1 = (f j).2.1.1 ∧ (f i).2.1.1 = (f j).1.1.1))) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    refine Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [Finset.prod_range_succ]
    let D_k := Finset.univ.filter fun f : Fin k →
        (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
      (∀ i, (f i).1.1.1 = (f i).1.2.1 ∧ (f i).2.1.1 = (f i).2.2.1 ∧
        (f i).1.1.1 ≠ (f i).2.1.1 ∧ (f i).1.1 ≠ (f i).1.2 ∧ (f i).2.1 ≠ (f i).2.2 ∧
        σ (f i).1.1 = (f i).2.1 ∧ σ (f i).1.2 = (f i).2.2) ∧
      (∀ i j, i ≠ j →
        ¬ ((f i).1.1.1 = (f j).1.1.1 ∧ (f i).2.1.1 = (f j).2.1.1) ∧
        ¬ ((f i).1.1.1 = (f j).2.1.1 ∧ (f i).2.1.1 = (f j).1.1.1))
    let D_succ := Finset.univ.filter fun f : Fin (k + 1) →
        (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
      (∀ i, (f i).1.1.1 = (f i).1.2.1 ∧ (f i).2.1.1 = (f i).2.2.1 ∧
        (f i).1.1.1 ≠ (f i).2.1.1 ∧ (f i).1.1 ≠ (f i).1.2 ∧ (f i).2.1 ≠ (f i).2.2 ∧
        σ (f i).1.1 = (f i).2.1 ∧ σ (f i).1.2 = (f i).2.2) ∧
      (∀ i j, i ≠ j →
        ¬ ((f i).1.1.1 = (f j).1.1.1 ∧ (f i).2.1.1 = (f j).2.1.1) ∧
        ¬ ((f i).1.1.1 = (f j).2.1.1 ∧ (f i).2.1.1 = (f j).1.1.1))
    let M : Finset (V × V) :=
      Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2
    have hMcard : #M = 2 * multiPairCount σ := (two_mul_multiPairCount hσ).symm
    let usedPairs (f : Fin k → (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)) :
        Finset (V × V) :=
      (Finset.univ.image fun i : Fin k ↦ ((f i).1.1.1, (f i).2.1.1)) ∪
        (Finset.univ.image fun i : Fin k ↦ ((f i).2.1.1, (f i).1.1.1))
    let Fib (f : Fin k → (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d)) :
        Finset (HalfEdge d × HalfEdge d) :=
      Finset.univ.filter fun a : HalfEdge d × HalfEdge d ↦
        a.1.1 = a.2.1 ∧ a.1 ≠ a.2 ∧ (σ a.1).1 = (σ a.2).1 ∧
          (a.1.1, (σ a.1).1) ∈ M \ usedPairs f
    let P := D_k.sigma Fib
    have hPcard : #D_k * (4 * (multiPairCount σ - k)) ≤ #P := by
      rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hused_le : #(usedPairs f) ≤ 2 * k := by
        calc #(usedPairs f)
            ≤ #(Finset.univ.image fun i : Fin k ↦ ((f i).1.1.1, (f i).2.1.1)) +
                #(Finset.univ.image fun i : Fin k ↦ ((f i).2.1.1, (f i).1.1.1)) :=
              Finset.card_union_le _ _
          _ ≤ #(Finset.univ : Finset (Fin k)) + #(Finset.univ : Finset (Fin k)) :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * k := by simp; omega
      have hrem : 2 * (multiPairCount σ - k) ≤ #(M \ usedPairs f) := by
        have hsub := Finset.le_card_sdiff (usedPairs f) M
        omega
      have hmaps : Set.MapsTo (fun a : HalfEdge d × HalfEdge d ↦ (a.1.1, (σ a.1).1))
          (Fib f : Set (HalfEdge d × HalfEdge d))
          ((M \ usedPairs f : Finset (V × V)) : Set (V × V)) :=
        fun a ha ↦ (Finset.mem_filter.mp ha).2.2.2.2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc 4 * (multiPairCount σ - k) = 2 * (multiPairCount σ - k) * 2 := by ring
        _ ≤ #(M \ usedPairs f) * 2 := Nat.mul_le_mul_right 2 hrem
        _ = ∑ _p ∈ M \ usedPairs f, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ M \ usedPairs f, #((Fib f).filter fun a ↦ (a.1.1, (σ a.1).1) = p) := by
            refine Finset.sum_le_sum fun ⟨u, v⟩ hp ↦ ?_
            have hpM : (u, v) ∈ M := (Finset.mem_sdiff.mp hp).1
            have hge2 : 2 ≤ edgeMult σ u v := (Finset.mem_filter.mp hpM).2.2
            obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < edgeMult σ u v)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            have hmem1 :
                (⟨u, i⟩, ⟨u, j⟩) ∈ (Fib f).filter (fun a ↦ (a.1.1, (σ a.1).1) = (u, v)) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_,
                hi.trans hj.symm, by simpa [hi] using hp⟩, by simp [hi]⟩
              intro h; exact hij (eq_of_heq (Sigma.ext_iff.mp h).2)
            have hmem2 :
                (⟨u, j⟩, ⟨u, i⟩) ∈ (Fib f).filter (fun a ↦ (a.1.1, (σ a.1).1) = (u, v)) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_,
                hj.trans hi.symm, by simpa [hj] using hp⟩, by simp [hj]⟩
              intro h; exact hij.symm (eq_of_heq (Sigma.ext_iff.mp h).2)
            have hne12 : ((⟨u, i⟩, ⟨u, j⟩) : HalfEdge d × HalfEdge d) ≠ (⟨u, j⟩, ⟨u, i⟩) := by
              intro h; exact hij (eq_of_heq (Sigma.ext_iff.mp (Prod.mk.inj h).1).2)
            exact Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne12⟩
    have hinj : #P ≤ #D_succ := by
      refine Finset.card_le_card_of_injOn
        (fun q ↦ Fin.snoc q.1 ((q.2.1, q.2.2), (σ q.2.1, σ q.2.2))) ?_ ?_
      · intro ⟨f, a₁, a₂⟩ hq
        simp only [P, D_k, Fib, M, usedPairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          not_or, not_exists] at hq
        rcases hq with ⟨⟨hallf, hpf⟩, ha12fst, ha12ne, hσfst, ⟨huvne, _⟩, hnot1, hnot2⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last]
            exact ⟨ha12fst, hσfst, huvne, ha12ne, fun h ↦ ha12ne (σ.injective h), trivial, trivial⟩
          · simp only [Fin.snoc_castSucc]
            exact hallf j
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
            intro hij
          · exact (hij rfl).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            refine ⟨fun ⟨h1, h2⟩ ↦ hnot1 j' (Prod.ext h1.symm h2.symm),
              fun ⟨h1, h2⟩ ↦ hnot2 j' (Prod.ext h1.symm h2.symm)⟩
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            refine ⟨fun ⟨h1, h2⟩ ↦ hnot1 i' (Prod.ext h1 h2),
              fun ⟨h1, h2⟩ ↦ hnot2 i' (Prod.ext h2 h1)⟩
          · simp only [Fin.snoc_castSucc]
            exact hpf i' j' (fun h ↦ hij (by subst h; rfl))
      · intro ⟨f₁, a₁, a₂⟩ _ ⟨f₂, b₁, b₂⟩ _ hEq
        have hf : f₁ = f₂ := by
          funext j; simpa using congrFun hEq j.castSucc
        have ha : (a₁, a₂) = (b₁, b₂) := by
          have h := congrFun hEq (Fin.last k)
          simp only [Fin.snoc_last] at h
          exact (Prod.mk.inj h).1
        rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
        subst hf; rfl
    exact (Nat.mul_le_mul_right _ ih).trans (hPcard.trans hinj)

/-- **Factorial-moment multi-edge tail bound**: for any even total degree `L = ∑ v, d v` and
any `k` with `4 * k ≤ L`,
`#({σ ∈ pairingFinset (HalfEdge d) | k ≤ multiPairCount σ}) * (4^k * k! * (L - 4k)^(2k)) ≤
  #(pairingFinset (HalfEdge d)) * (degFactorialTwo d)^(2k)`. -/
theorem card_pairingFinset_filter_multiPairCount_ge_mul_le
    {k : ℕ} (heven : Even (∑ v : V, d v)) (hk : 4 * k ≤ ∑ v : V, d v) :
    #((pairingFinset (HalfEdge d)).filter (fun σ ↦ k ≤ multiPairCount σ)) *
        (4 ^ k * k ! * (∑ v : V, d v - 4 * k) ^ (2 * k)) ≤
      #(pairingFinset (HalfEdge d)) * (degFactorialTwo d) ^ (2 * k) := by
  obtain ⟨m, hm⟩ := heven
  have hcardH : Fintype.card (HalfEdge d) = 2 * m := by rw [card_halfEdge]; omega
  set L := ∑ v : V, d v
  set L₂ := degFactorialTwo d
  let GoodD := Finset.univ.filter fun f : Fin k →
      (HalfEdge d × HalfEdge d) × (HalfEdge d × HalfEdge d) ↦
    Function.Injective (Sum.elim (doubleEdgeLeft f) (doubleEdgeRight f)) ∧
      ∀ i, (f i).1.1.1 = (f i).1.2.1 ∧ (f i).2.1.1 = (f i).2.2.1 ∧
        (f i).1.1.1 ≠ (f i).2.1.1 ∧ (f i).1.1 ≠ (f i).1.2 ∧ (f i).2.1 ≠ (f i).2.2
  let Pairs := (pairingFinset (HalfEdge d)).filter (fun σ ↦ k ≤ multiPairCount σ)
  let Inc := Pairs.sigma fun σ ↦ GoodD.filter fun f ↦
    ∀ i : Fin (2 * k), σ (doubleEdgeLeft f i) = doubleEdgeRight f i
  have hInc_ge : #Pairs * (4 ^ k * k !) ≤ #Inc := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    have hσp : IsPairing σ := mem_pairingFinset.mp (Finset.mem_filter.mp hσ).1
    have hσk : k ≤ multiPairCount σ := (Finset.mem_filter.mp hσ).2
    refine (pow_mul_factorial_le_prod_sub 4 (multiPairCount σ) k hσk).trans ?_
    refine (card_doubleTuples_ge_prod hσp k).trans ?_
    refine Finset.card_le_card fun f hf ↦ ?_
    simp only [GoodD, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rcases hf with ⟨hall, hpairs⟩
    have hinj : Function.Injective (Sum.elim (doubleEdgeLeft f) (doubleEdgeRight f)) := by
      cases k with
      | zero =>
        rintro (i | i) <;> exact Fin.elim0 i
      | succ k' =>
        have hsnoc : Fin.snoc (Fin.init f) (f (Fin.last k')) = f := Fin.snoc_init_self f
        rw [← hsnoc]
        refine injective_doubleEdge_snoc
          (fun i ↦ ⟨(hall i.castSucc).1, (hall i.castSucc).2.1, (hall i.castSucc).2.2.1,
            (hall i.castSucc).2.2.2.1, (hall i.castSucc).2.2.2.2.1⟩)
          (fun i j hij ↦ hpairs i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective _ h)))
          ⟨(hall (Fin.last k')).1, (hall (Fin.last k')).2.1, (hall (Fin.last k')).2.2.1,
            (hall (Fin.last k')).2.2.2.1, (hall (Fin.last k')).2.2.2.2.1⟩
          (fun i ↦ hpairs (Fin.last k') i.castSucc (Fin.castSucc_lt_last i).ne')
          hσp
          (fun i ↦ ⟨(hall i.castSucc).2.2.2.2.2.1, (hall i.castSucc).2.2.2.2.2.2⟩)
          ⟨(hall (Fin.last k')).2.2.2.2.2.1, (hall (Fin.last k')).2.2.2.2.2.2⟩
    refine ⟨⟨hinj, fun i ↦ ⟨(hall i).1, (hall i).2.1, (hall i).2.2.1, (hall i).2.2.2.1,
      (hall i).2.2.2.2.1⟩⟩, fun i ↦ ?_⟩
    simp only [doubleEdgeLeft, doubleEdgeRight]
    split_ifs with hi
    · exact (hall ⟨i.val, hi⟩).2.2.2.2.2.1
    · exact (hall ⟨i.val - k, by omega⟩).2.2.2.2.2.2
  let Inc' := GoodD.sigma fun f ↦ (pairingFinset (HalfEdge d)).filter fun σ ↦
    ∀ i : Fin (2 * k), σ (doubleEdgeLeft f i) = doubleEdgeRight f i
  have hInc_le : #Inc ≤ #Inc' := by
    refine Finset.card_le_card_of_injOn (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_
    · intro ⟨σ, f⟩ hq
      simp only [Inc, Inc', Pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hq ⊢
      exact ⟨hq.2.1, hq.1.1, hq.2.2⟩
    · intro ⟨σ₁, f₁⟩ _ ⟨σ₂, f₂⟩ _ hEq
      have hf : f₁ = f₂ := (Sigma.mk.inj_iff.mp hEq).1
      have hσ : σ₁ = σ₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      subst hf; subst hσ; rfl
  have hGoodD_le : #GoodD ≤ L₂ ^ (2 * k) := by
    let Same := Finset.univ.filter fun p : HalfEdge d × HalfEdge d ↦ p.1.1 = p.2.1 ∧ p.1 ≠ p.2
    have hsub : GoodD ⊆ Fintype.piFinset (fun _ : Fin k ↦ Same ×ˢ Same) := by
      intro f hf
      simp only [GoodD, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf.2 i).1, (hf.2 i).2.2.2.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf.2 i).2.1, (hf.2 i).2.2.2.2⟩⟩
    calc #GoodD ≤ #(Fintype.piFinset (fun _ : Fin k ↦ Same ×ˢ Same)) := Finset.card_le_card hsub
      _ = (#(Same ×ˢ Same)) ^ k := by rw [Fintype.card_piFinset_const]
      _ = (#Same * #Same) ^ k := by rw [Finset.card_product]
      _ = (#Same) ^ (2 * k) := by rw [← sq, ← pow_mul]
      _ = L₂ ^ (2 * k) := by rw [← degFactorialTwo_eq_card_sameVertex d]
  have hprod_le :
      (L - 4 * k) ^ (2 * k) ≤
        ∏ j ∈ Finset.range (2 * k), (Fintype.card (HalfEdge d) - 1 - 2 * j) := by
    rw [card_halfEdge]
    have h4 : 2 * (2 * k) = 4 * k := by omega
    rw [← h4]
    exact pow_le_prod_sub_two_mul (by omega)
  have hInc'_mul : #Inc' * (L - 4 * k) ^ (2 * k) ≤ #GoodD * #(pairingFinset (HalfEdge d)) := by
    rw [Finset.card_sigma, Finset.sum_mul]
    calc _ ≤ ∑ _f ∈ GoodD, #(pairingFinset (HalfEdge d)) := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have hinjf := (Finset.mem_filter.mp hf).2.1
          have hmul := card_pairingFinset_filter_pairs_mul hcardH hinjf
          calc _ ≤ #((pairingFinset (HalfEdge d)).filter
                (fun σ ↦ ∀ i, σ (doubleEdgeLeft f i) = doubleEdgeRight f i)) *
                ∏ j ∈ Finset.range (2 * k), (Fintype.card (HalfEdge d) - 1 - 2 * j) :=
              Nat.mul_le_mul_left _ hprod_le
            _ = #(pairingFinset (HalfEdge d)) := hmul
      _ = #GoodD * #(pairingFinset (HalfEdge d)) := by rw [Finset.sum_const, smul_eq_mul]
  calc #Pairs * (4 ^ k * k ! * (L - 4 * k) ^ (2 * k))
      = (#Pairs * (4 ^ k * k !)) * (L - 4 * k) ^ (2 * k) := by ring
    _ ≤ #Inc * (L - 4 * k) ^ (2 * k) := Nat.mul_le_mul_right _ hInc_ge
    _ ≤ #Inc' * (L - 4 * k) ^ (2 * k) := Nat.mul_le_mul_right _ hInc_le
    _ ≤ #GoodD * #(pairingFinset (HalfEdge d)) := hInc'_mul
    _ ≤ L₂ ^ (2 * k) * #(pairingFinset (HalfEdge d)) := Nat.mul_le_mul_right _ hGoodD_le
    _ = #(pairingFinset (HalfEdge d)) * L₂ ^ (2 * k) := mul_comm _ _

end FactorialTails

end SimpleGraph
