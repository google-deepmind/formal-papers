module

public import PaperLib.Combinatorics.ParkingFunction.OutcomeFiber
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Fintype.Perm

/-!
# The Sequential Parking Process, Outcome Permutations, and Monotone Parking Functions

This module develops the sequential parking process and outcome permutation of a classical parking
function on `Fin n → Fin n` (zero-indexed: cars `0, …, n - 1` arrive in order, and car `i` prefers
spot `x i` and parks in the smallest unoccupied spot `≥ x i`), together with monotone and antitone
parking functions and their Catalan enumeration.

## Main declarations

* `Combinatorics.parkingSpot`, `Combinatorics.parkingSpot_ge`,
  `Combinatorics.parkingSpot_injective`, `Combinatorics.parkingSpot_min`:
  the spot assigned to each car `i : Fin n` by the sequential parking process, its lower bound
  `x i ≤ parkingSpot x hx i`, injectivity, and minimality (every spot in `[x i, parkingSpot x hx i)`
  is already occupied by an earlier car).
* `Combinatorics.parkingSpotEquiv`, `Combinatorics.parkingSpotEquiv_apply`,
  `Combinatorics.parkingSpotEquiv_eq_of_spec`:
  the parking spot assignment bundled as a permutation `Equiv.Perm (Fin n)` and its uniqueness
  characterization.
* `Combinatorics.parkingOrder`, `Combinatorics.parkingOrder_def`,
  `Combinatorics.parkingOrder_symm_eq_parkingSpotEquiv`,
  `Combinatorics.parkingOrder_parkingSpot`, `Combinatorics.parkingSpot_parkingOrder`,
  `Combinatorics.le_of_parkingOrder`, `Combinatorics.le_symm_parkingOrder`,
  `Combinatorics.parkingOrder_lt_of_between`,
  `Combinatorics.parkingOrder_lt_of_between_symm`,
  `Combinatorics.parkingOrder_eq_iff`, `Combinatorics.parkingOrder_eq_iff_symm`,
  `Combinatorics.isParkingFunction_perm_symm`, `Combinatorics.parkingOrder_perm_symm`:
  the parking outcome (order) permutation `π = (parkingSpotEquiv x hx).symm` (where `π s` is the
  car parked at spot `s`), its complete order-theoretic characterization, and surjectivity onto
  `Equiv.Perm (Fin n)`.
* `Combinatorics.monotoneParkingFunctions`, `Combinatorics.monotoneParkingFunctions_def`,
  `Combinatorics.mem_monotoneParkingFunctions`,
  `Combinatorics.antitoneParkingFunctions`, `Combinatorics.antitoneParkingFunctions_def`,
  `Combinatorics.mem_antitoneParkingFunctions`,
  `Combinatorics.isParkingFunction_iff_le_id_of_monotone`,
  `Combinatorics.isParkingFunction_iff_le_rev_of_antitone`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone_apply`,
  `Combinatorics.monotoneParkingFunctionsEquivAntitone_symm_apply`,
  `Combinatorics.card_monotoneParkingFunctions`, `Combinatorics.card_antitoneParkingFunctions`:
  monotone and antitone parking functions, their pointwise characterizations, the reversal
  bijection, and exact Catalan enumeration `|(monotoneParkingFunctions n)| = catalan n` and
  `|(antitoneParkingFunctions n)| = catalan n`.

## References

* Melissa Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, et al.,
  *Lehmer Parking Functions and Their Outcomes*, arXiv:2603.20535 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Sequential parking process and spot assignment -/

/-- The parking spot assigned to car `i : Fin n` under the sequential parking process for a
parking function `x : Fin n → Fin n`: cars `0, …, n - 1` arrive in order, and car `i` parks in the
smallest unoccupied spot `≥ x i`. -/
@[expose] def parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    Fin n :=
  parkingOutcomePerm x hx i

/-- Every car parks at or after its preferred spot: `x i ≤ parkingSpot x hx i`. -/
theorem parkingSpot_ge {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    x i ≤ parkingSpot x hx i :=
  le_parkingOutcomePerm_apply x hx i

/-- Distinct cars park in distinct spots: `parkingSpot x hx` is injective. -/
theorem parkingSpot_injective {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Function.Injective (parkingSpot x hx) :=
  (parkingOutcomePerm x hx).injective

/-- Minimality of the assigned parking spot: every spot strictly between car `i`'s preferred spot
`x i` and its final spot `parkingSpot x hx i` is already occupied by some earlier car `i' < i`. -/
theorem parkingSpot_min {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {i s : Fin n} (hxs : x i ≤ s) (hslt : s < parkingSpot x hx i) :
    ∃ i' < i, parkingSpot x hx i' = s := by
  have hmin := (classicalOutcome_eq_some_iff.mp
    (classicalOutcome_eq_some_parkingOutcomePerm x hx i)).2.2 s hxs hslt
  obtain ⟨i', hi', hi's⟩ := mem_classicalOccupiedBefore.mp hmin
  refine ⟨i', hi', ?_⟩
  rw [classicalOutcome_eq_some_parkingOutcomePerm x hx, Option.some.injEq] at hi's
  exact hi's

/-- The sequential parking spot assignment bundled as a permutation `Equiv.Perm (Fin n)`, sending
each car `i` to the spot `parkingSpot x hx i` where it parks. -/
@[expose] noncomputable def parkingSpotEquiv {n : ℕ} (x : Fin n → Fin n)
    (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  parkingOutcomePerm x hx

/-- Definitional evaluation of `Combinatorics.parkingSpotEquiv`. -/
@[simp, grind =]
theorem parkingSpotEquiv_apply {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (i : Fin n) :
    parkingSpotEquiv x hx i = parkingSpot x hx i := by
  rfl

/-- Uniqueness of the sequential parking spot permutation: any permutation `σ` of `Fin n` such that
every car `i` satisfies `x i ≤ σ i` and every spot in `[x i, σ i)` is occupied by an earlier car
must equal `parkingSpotEquiv x hx`. -/
theorem parkingSpotEquiv_eq_of_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (σ : Equiv.Perm (Fin n)) (hge : ∀ i : Fin n, x i ≤ σ i)
    (hmin : ∀ i s : Fin n, x i ≤ s → s < σ i → ∃ i' < i, σ i' = s) :
    σ = parkingSpotEquiv x hx := by
  have hall : ∀ k (hk : k < n), σ ⟨k, hk⟩ = parkingSpot x hx ⟨k, hk⟩ := fun k ↦ by
    refine Nat.strong_induction_on k fun k ih hk ↦ ?_
    have hprev : ∀ j : Fin n, j < ⟨k, hk⟩ → σ j = parkingSpot x hx j := fun j hj ↦ by
      simpa [Fin.eta] using ih j.val hj j.isLt
    apply le_antisymm
    · by_contra hgt
      obtain ⟨i', hi', hEq⟩ := hmin ⟨k, hk⟩ (parkingSpot x hx ⟨k, hk⟩)
        (parkingSpot_ge x hx ⟨k, hk⟩) (lt_of_not_ge hgt)
      rw [hprev i' hi'] at hEq
      exact ne_of_lt hi' (parkingSpot_injective x hx hEq)
    · by_contra hgt
      obtain ⟨i', hi', hEq⟩ := parkingSpot_min x hx (hge ⟨k, hk⟩) (lt_of_not_ge hgt)
      rw [← hprev i' hi'] at hEq
      exact ne_of_lt hi' (σ.injective hEq)
  ext i
  rw [parkingSpotEquiv_apply]
  exact congrArg Fin.val (hall i.val i.isLt)

/-! ### Parking outcome (order) permutation -/

/-- The *parking outcome (order) permutation* of a parking function `x : Fin n → Fin n`:
`parkingOrder x hx s` is the car parked in spot `s`, i.e., `(parkingSpotEquiv x hx).symm`. -/
@[expose] noncomputable def parkingOrder {n : ℕ} (x : Fin n → Fin n)
    (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  (parkingSpotEquiv x hx).symm

/-- Definitional unfolding of `Combinatorics.parkingOrder`. -/
theorem parkingOrder_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    parkingOrder x hx = (parkingSpotEquiv x hx).symm := by
  rfl

/-- The inverse of `Combinatorics.parkingOrder x hx` is `Combinatorics.parkingSpotEquiv x hx`. -/
@[simp, grind =]
theorem parkingOrder_symm_eq_parkingSpotEquiv {n : ℕ} (x : Fin n → Fin n)
    (hx : IsParkingFunction x) :
    (parkingOrder x hx).symm = parkingSpotEquiv x hx :=
  Equiv.symm_symm _

/-- Applying `Combinatorics.parkingOrder` to a car's assigned spot recovers the car. -/
@[simp, grind =]
theorem parkingOrder_parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (i : Fin n) :
    parkingOrder x hx (parkingSpot x hx i) = i :=
  (parkingSpotEquiv x hx).symm_apply_apply i

/-- Applying `Combinatorics.parkingSpot` to the car occupying spot `s` recovers spot `s`. -/
@[simp, grind =]
theorem parkingSpot_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (s : Fin n) :
    parkingSpot x hx (parkingOrder x hx s) = s :=
  (parkingSpotEquiv x hx).apply_symm_apply s

/-- The car occupying spot `s` prefers a spot `≤ s`. -/
theorem le_of_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (s : Fin n) :
    x (parkingOrder x hx s) ≤ s := by
  simpa only [parkingSpot_parkingOrder] using parkingSpot_ge x hx (parkingOrder x hx s)

/-- Every car `k` parks in spot `(parkingOrder x hx).symm k ≥ x k`. -/
theorem le_symm_parkingOrder {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (k : Fin n) :
    x k ≤ (parkingOrder x hx).symm k :=
  parkingSpot_ge x hx k

/-- Any spot `t` strictly between `x (parkingOrder x hx s)` and `s` is occupied by an earlier car
than `parkingOrder x hx s`. -/
theorem parkingOrder_lt_of_between {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {s t : Fin n} (hxt : x (parkingOrder x hx s) ≤ t) (hts : t < s) :
    parkingOrder x hx t < parkingOrder x hx s := by
  have hlt : t < parkingSpot x hx (parkingOrder x hx s) := by
    rwa [parkingSpot_parkingOrder]
  obtain ⟨i', hi', hEq⟩ := parkingSpot_min x hx hxt hlt
  have hi'_eq : i' = parkingOrder x hx t := by
    rw [← hEq, parkingOrder_parkingSpot]
  rwa [← hi'_eq]

/-- Symmetric form of `Combinatorics.parkingOrder_lt_of_between`: any spot `t` with
`x k ≤ t < (parkingOrder x hx).symm k` is occupied by a car `< k`. -/
theorem parkingOrder_lt_of_between_symm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {k t : Fin n} (hxt : x k ≤ t) (hts : t < (parkingOrder x hx).symm k) :
    parkingOrder x hx t < k := by
  have h := parkingOrder_lt_of_between x hx (s := (parkingOrder x hx).symm k) (t := t)
  simpa only [Equiv.apply_symm_apply] using h (by simpa only [Equiv.apply_symm_apply] using hxt) hts

/-- **Characterization of the parking outcome (order) permutation**: a permutation
`π : Equiv.Perm (Fin n)` equals `parkingOrder x hx` if and only if `x (π s) ≤ s` for all spots `s`
and every spot `t` with `x (π s) ≤ t < s` satisfies `π t < π s`. -/
theorem parkingOrder_eq_iff {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (π : Equiv.Perm (Fin n)) :
    parkingOrder x hx = π ↔
      (∀ s : Fin n, x (π s) ≤ s) ∧
        ∀ s t : Fin n, x (π s) ≤ t → t < s → π t < π s := by
  constructor
  · rintro rfl
    exact ⟨le_of_parkingOrder x hx, fun _ _ hxt hts ↦ parkingOrder_lt_of_between x hx hxt hts⟩
  · rintro ⟨hge, hlt⟩
    have hσ : π.symm = parkingSpotEquiv x hx := by
      refine parkingSpotEquiv_eq_of_spec x hx π.symm (fun i ↦ ?_) (fun i s hxs hslt ↦ ?_)
      · simpa only [Equiv.apply_symm_apply] using hge (π.symm i)
      · refine ⟨π s, ?_, π.symm_apply_apply s⟩
        simpa only [Equiv.apply_symm_apply] using
          hlt (π.symm i) s (by simpa only [Equiv.apply_symm_apply] using hxs) hslt
    rw [parkingOrder_def, ← hσ, Equiv.symm_symm]

/-- Equivalent car-indexed characterization of `Combinatorics.parkingOrder`:
`parkingOrder x hx = π` if and only if `x k ≤ π.symm k` for every car `k` and every spot `t` with
`x k ≤ t < π.symm k` satisfies `π t < k`. -/
theorem parkingOrder_eq_iff_symm {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (π : Equiv.Perm (Fin n)) :
    parkingOrder x hx = π ↔
      (∀ k : Fin n, x k ≤ π.symm k) ∧
        ∀ k t : Fin n, x k ≤ t → t < π.symm k → π t < k := by
  rw [parkingOrder_eq_iff]
  constructor
  · rintro ⟨hge, hlt⟩
    refine ⟨fun k ↦ by simpa only [Equiv.apply_symm_apply] using hge (π.symm k),
      fun k t hxt hts ↦ ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      hlt (π.symm k) t (by simpa only [Equiv.apply_symm_apply] using hxt) hts
  · rintro ⟨hge, hlt⟩
    refine ⟨fun s ↦ by simpa only [Equiv.symm_apply_apply] using hge (π s),
      fun s t hxt hts ↦ hlt (π s) t hxt (by simpa only [Equiv.symm_apply_apply] using hts)⟩

/-- Every permutation inverse `fun k ↦ π.symm k` is a parking function. -/
theorem isParkingFunction_perm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsParkingFunction (fun k : Fin n ↦ π.symm k) :=
  (isParkingFunction_iff_exists_perm_le _).mpr ⟨π, fun i ↦ by simp⟩

/-- **Surjectivity of the parking outcome (order) map**: for every permutation
`π : Equiv.Perm (Fin n)`, the preference vector `fun k ↦ π.symm k` has parking order `π`. -/
@[simp, grind =]
theorem parkingOrder_perm_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    parkingOrder (fun k : Fin n ↦ π.symm k) (isParkingFunction_perm_symm π) = π := by
  rw [parkingOrder_eq_iff]
  refine ⟨fun s ↦ by simp, fun s t hxt hts ↦ ?_⟩
  simp only [Equiv.symm_apply_apply] at hxt
  exact absurd hts (not_lt_of_ge hxt)

/-! ### Concrete outcome witnesses -/

example :
    ∃ hx : IsParkingFunction (![1, 1, 0] : Fin 3 → Fin 3),
      ∀ s : Fin 3,
        parkingOrder (![1, 1, 0] : Fin 3 → Fin 3) hx s =
          (![2, 0, 1] : Fin 3 → Fin 3) s := by
  have hx : IsParkingFunction (![1, 1, 0] : Fin 3 → Fin 3) := by decide
  let π : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![1, 1, 0] : Fin 3 → Fin 3) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

example :
    ∃ hx : IsParkingFunction (![2, 0, 0] : Fin 3 → Fin 3),
      ∀ s : Fin 3,
        parkingOrder (![2, 0, 0] : Fin 3 → Fin 3) hx s =
          (![1, 2, 0] : Fin 3 → Fin 3) s := by
  have hx : IsParkingFunction (![2, 0, 0] : Fin 3 → Fin 3) := by decide
  let π : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![2, 0, 0] : Fin 3 → Fin 3) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

example :
    ∃ hx : IsParkingFunction (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6),
      ∀ s : Fin 6,
        parkingOrder (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) hx s =
          (![4, 1, 3, 2, 0, 5] : Fin 6 → Fin 6) s := by
  have hx : IsParkingFunction (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) := by decide
  let π : Equiv.Perm (Fin 6) :=
    { toFun := ![4, 1, 3, 2, 0, 5]
      invFun := ![4, 1, 3, 2, 0, 5]
      left_inv := by decide
      right_inv := by decide }
  refine ⟨hx, fun s ↦ ?_⟩
  have hEq : parkingOrder (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) hx = π := by
    rw [parkingOrder_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [hEq]
  rfl

/-! ### Monotone and antitone parking functions and Catalan enumeration -/

/-- The finset of weakly increasing (monotone) parking functions of length `n`. -/
def monotoneParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Monotone

/-- Definitional unfolding of `Combinatorics.monotoneParkingFunctions`. -/
theorem monotoneParkingFunctions_def (n : ℕ) :
    monotoneParkingFunctions n = (parkingFunctions n).filter Monotone := by
  rfl

/-- Membership characterization for `Combinatorics.monotoneParkingFunctions`. -/
@[simp, grind =]
theorem mem_monotoneParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ monotoneParkingFunctions n ↔ IsParkingFunction x ∧ Monotone x := by
  simp [monotoneParkingFunctions_def]

/-- The finset of weakly decreasing (antitone) parking functions of length `n`. -/
def antitoneParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Antitone

/-- Definitional unfolding of `Combinatorics.antitoneParkingFunctions`. -/
theorem antitoneParkingFunctions_def (n : ℕ) :
    antitoneParkingFunctions n = (parkingFunctions n).filter Antitone := by
  rfl

/-- Membership characterization for `Combinatorics.antitoneParkingFunctions`. -/
@[simp, grind =]
theorem mem_antitoneParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ antitoneParkingFunctions n ↔ IsParkingFunction x ∧ Antitone x := by
  simp [antitoneParkingFunctions_def]

/-- A weakly increasing vector `x : Fin n → Fin n` is a parking function if and only if `x i ≤ i`
for every `i : Fin n`. -/
theorem isParkingFunction_iff_le_id_of_monotone {n : ℕ} {x : Fin n → Fin n} (hm : Monotone x) :
    IsParkingFunction x ↔ ∀ i : Fin n, x i ≤ i := by
  constructor
  · intro hx i
    by_contra hgt
    have hlt : i < x i := lt_of_not_ge hgt
    have hsub : (Finset.univ.filter fun k : Fin n ↦ x k ≤ i) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hge
      exact not_lt_of_ge ((hm (le_of_not_gt hge)).trans hk) hlt
    have hcard := (isParkingFunction_iff.mp hx i).trans (Finset.card_le_card hsub)
    have hlt_card : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.val := by
      rw [← Finset.card_range i.val]
      refine Finset.card_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hlt_card] at hcard
    omega
  · intro h
    exact (isParkingFunction_iff_exists_perm_le x).mpr ⟨Equiv.refl _, h⟩

/-- A weakly decreasing vector `x : Fin n → Fin n` is a parking function if and only if
`x i ≤ i.rev` for every `i : Fin n`. -/
theorem isParkingFunction_iff_le_rev_of_antitone {n : ℕ} {x : Fin n → Fin n} (ha : Antitone x) :
    IsParkingFunction x ↔ ∀ i : Fin n, x i ≤ i.rev := by
  have hmono : Monotone (x ∘ Fin.revPerm) := fun i j hij ↦
    ha (Fin.rev_le_rev.mpr hij)
  rw [← isParkingFunction_comp_equiv x Fin.revPerm,
    isParkingFunction_iff_le_id_of_monotone hmono]
  constructor
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h i.rev
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h i.rev

/-- Reversal bijection `x ↦ x ∘ Fin.revPerm` between monotone and antitone parking functions of
length `n`. -/
def monotoneParkingFunctionsEquivAntitone (n : ℕ) :
    {x // x ∈ monotoneParkingFunctions n} ≃ {x // x ∈ antitoneParkingFunctions n} where
  toFun x := ⟨x.val ∘ Fin.revPerm, by
    have hx := mem_monotoneParkingFunctions.mp x.property
    refine mem_antitoneParkingFunctions.mpr
      ⟨(isParkingFunction_comp_equiv x.val Fin.revPerm).mpr hx.1,
        fun i j hij ↦ hx.2 (Fin.rev_le_rev.mpr hij)⟩⟩
  invFun y := ⟨y.val ∘ Fin.revPerm, by
    have hy := mem_antitoneParkingFunctions.mp y.property
    refine mem_monotoneParkingFunctions.mpr
      ⟨(isParkingFunction_comp_equiv y.val Fin.revPerm).mpr hy.1,
        fun i j hij ↦ hy.2 (Fin.rev_le_rev.mpr hij)⟩⟩
  left_inv x := by
    ext i
    simp [Function.comp_apply, Fin.revPerm]
  right_inv y := by
    ext i
    simp [Function.comp_apply, Fin.revPerm]

/-- Forward evaluation of `Combinatorics.monotoneParkingFunctionsEquivAntitone`. -/
@[simp, grind =]
theorem monotoneParkingFunctionsEquivAntitone_apply (n : ℕ)
    (x : {x // x ∈ monotoneParkingFunctions n}) :
    (monotoneParkingFunctionsEquivAntitone n x).val = x.val ∘ Fin.revPerm := by
  rfl

/-- Inverse evaluation of `Combinatorics.monotoneParkingFunctionsEquivAntitone`. -/
@[simp, grind =]
theorem monotoneParkingFunctionsEquivAntitone_symm_apply (n : ℕ)
    (y : {x // x ∈ antitoneParkingFunctions n}) :
    ((monotoneParkingFunctionsEquivAntitone n).symm y).val = y.val ∘ Fin.revPerm := by
  rfl

private def monoPFMaxFixed {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    Fin (n + 1) :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ x.val i = i).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
      le_antisymm
        ((isParkingFunction_iff_le_id_of_monotone (mem_monotoneParkingFunctions.mp x.property).2).mp
          (mem_monotoneParkingFunctions.mp x.property).1 0)
        (Fin.zero_le _)⟩⟩

private theorem monoPFMaxFixed_spec {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    x.val (monoPFMaxFixed x) = monoPFMaxFixed x ∧
      ∀ j : Fin (n + 1), monoPFMaxFixed x < j → x.val j < j := by
  have hx := mem_monotoneParkingFunctions.mp x.property
  have hle := (isParkingFunction_iff_le_id_of_monotone hx.2).mp hx.1
  let fixed := Finset.univ.filter fun i : Fin (n + 1) ↦ x.val i = i
  have hne : fixed.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ 0, le_antisymm (hle 0) (Fin.zero_le _)⟩⟩
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem fixed hne)).2, fun j hj ↦ ?_⟩
  exact lt_of_le_of_ne (hle j) fun heq ↦
    not_lt_of_ge (Finset.le_max' fixed j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)) hj

private theorem monoPFMaxFixed_eq {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)})
    (k : Fin (n + 1)) (hk : x.val k = k) (hgt : ∀ j : Fin (n + 1), k < j → x.val j ≠ j) :
    monoPFMaxFixed x = k := by
  let fixed := Finset.univ.filter fun i : Fin (n + 1) ↦ x.val i = i
  have hne : fixed.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  apply le_antisymm
  · refine Finset.max'_le fixed hne k fun j hj ↦ ?_
    by_contra hlt
    exact hgt j (lt_of_not_ge hlt) (Finset.mem_filter.mp hj).2
  · exact Finset.le_max' fixed k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

private def monoPFGlue {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.val → Fin k.val) (v : Fin (n - k.val) → Fin (n - k.val)) :
    Fin (n + 1) → Fin (n + 1) := fun i ↦
  if hlt : i.val < k.val then
    ⟨(u ⟨i.val, hlt⟩).val, (u ⟨i.val, hlt⟩).isLt.trans k.isLt⟩
  else if heq : i.val = k.val then
    k
  else
    ⟨k.val + (v ⟨i.val - (k.val + 1), by omega⟩).val, by
      have := (v ⟨i.val - (k.val + 1), by omega⟩).isLt
      omega⟩

private theorem monoPFGlue_of_lt {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.val → Fin k.val) (v : Fin (n - k.val) → Fin (n - k.val))
    {i : Fin (n + 1)} (hi : i.val < k.val) :
    (monoPFGlue k u v i).val = (u ⟨i.val, hi⟩).val := by
  simp only [monoPFGlue, hi, dite_true]

private theorem monoPFGlue_self {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.val → Fin k.val) (v : Fin (n - k.val) → Fin (n - k.val)) :
    monoPFGlue k u v k = k := by
  simp only [monoPFGlue, lt_irrefl, dite_false, dite_true]

private theorem monoPFGlue_of_gt {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.val → Fin k.val) (v : Fin (n - k.val) → Fin (n - k.val))
    {i : Fin (n + 1)} (hi : k.val < i.val) :
    (monoPFGlue k u v i).val = k.val + (v ⟨i.val - (k.val + 1), by omega⟩).val := by
  have h1 : ¬ i.val < k.val := not_lt_of_gt hi
  have h2 : i.val ≠ k.val := ne_of_gt hi
  simp only [monoPFGlue, h1, h2, dite_false]

private theorem monoPFGlue_mem {n : ℕ} (k : Fin (n + 1))
    {u : Fin k.val → Fin k.val} (hu_mem : u ∈ monotoneParkingFunctions k.val)
    {v : Fin (n - k.val) → Fin (n - k.val)} (hv_mem : v ∈ monotoneParkingFunctions (n - k.val)) :
    monoPFGlue k u v ∈ monotoneParkingFunctions (n + 1) := by
  have hu : IsParkingFunction u ∧ Monotone u := mem_monotoneParkingFunctions.mp hu_mem
  have hv : IsParkingFunction v ∧ Monotone v := mem_monotoneParkingFunctions.mp hv_mem
  have hu_le : ∀ i : Fin k.val, u i ≤ i := (isParkingFunction_iff_le_id_of_monotone hu.2).mp hu.1
  have hv_le : ∀ r : Fin (n - k.val), v r ≤ r :=
    (isParkingFunction_iff_le_id_of_monotone hv.2).mp hv.1
  have hx_mono : Monotone (monoPFGlue k u v) := fun i j hij ↦ by
    rcases lt_trichotomy i.val k.val with hi_lt | hi_eq | hi_gt <;>
      rcases lt_trichotomy j.val k.val with hj_lt | hj_eq | hj_gt
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, monoPFGlue_of_lt k u v hj_lt]
      exact hu.2 (show (⟨i.val, hi_lt⟩ : Fin k.val) ≤ ⟨j.val, hj_lt⟩ from hij)
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, show j = k from Fin.ext hj_eq,
        monoPFGlue_self]
      exact Nat.le_of_lt (u ⟨i.val, hi_lt⟩).isLt
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt, monoPFGlue_of_gt k u v hj_gt]
      exact le_trans (Nat.le_of_lt (u ⟨i.val, hi_lt⟩).isLt) (Nat.le_add_right _ _)
    · have hij' : i.val ≤ j.val := hij
      omega
    · rw [show i = k from Fin.ext hi_eq, show j = k from Fin.ext hj_eq]
    · rw [show i = k from Fin.ext hi_eq, monoPFGlue_self, Fin.le_def,
        monoPFGlue_of_gt k u v hj_gt]
      exact Nat.le_add_right _ _
    · have hij' : i.val ≤ j.val := hij
      omega
    · have hij' : i.val ≤ j.val := hij
      omega
    · rw [Fin.le_def, monoPFGlue_of_gt k u v hi_gt, monoPFGlue_of_gt k u v hj_gt]
      have hsub : (⟨i.val - (k.val + 1), by omega⟩ : Fin (n - k.val)) ≤
          ⟨j.val - (k.val + 1), by omega⟩ := by
        have hij' : i.val ≤ j.val := hij
        simp only [Fin.le_def]; omega
      exact Nat.add_le_add_left (hv.2 hsub) k.val
  have hx_le : ∀ i : Fin (n + 1), monoPFGlue k u v i ≤ i := fun i ↦ by
    rcases lt_trichotomy i.val k.val with hi_lt | hi_eq | hi_gt
    · rw [Fin.le_def, monoPFGlue_of_lt k u v hi_lt]
      exact hu_le ⟨i.val, hi_lt⟩
    · rw [show i = k from Fin.ext hi_eq, monoPFGlue_self]
    · rw [Fin.le_def, monoPFGlue_of_gt k u v hi_gt]
      have hvr : (v ⟨i.val - (k.val + 1), by omega⟩).val ≤ i.val - (k.val + 1) :=
        hv_le ⟨i.val - (k.val + 1), by omega⟩
      omega
  exact mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hx_mono).mpr hx_le, hx_mono⟩

private def monoPFLeft {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    {u // u ∈ monotoneParkingFunctions (monoPFMaxFixed x).val} :=
  let hx := mem_monotoneParkingFunctions.mp x.property
  let hle := (isParkingFunction_iff_le_id_of_monotone hx.2).mp hx.1
  let k := monoPFMaxFixed x
  let u : Fin k.val → Fin k.val := fun i ↦
    ⟨(x.val ⟨i.val, i.isLt.trans k.isLt⟩).val, lt_of_le_of_lt
        (hle ⟨i.val, i.isLt.trans k.isLt⟩) i.isLt⟩
  have hu_mono : Monotone u := fun i₁ i₂ h ↦ by
    rw [Fin.le_def]
    exact hx.2 (Fin.le_def.mpr h)
  ⟨u, mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hu_mono).mpr
      fun i ↦ hle ⟨i.val, i.isLt.trans k.isLt⟩, hu_mono⟩⟩

private def monoPFRight {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)}) :
    {v // v ∈ monotoneParkingFunctions (n - (monoPFMaxFixed x).val)} :=
  let hx := mem_monotoneParkingFunctions.mp x.property
  let k := monoPFMaxFixed x
  let hk_max := (monoPFMaxFixed_spec x).2
  let v : Fin (n - k.val) → Fin (n - k.val) := fun r ↦
    ⟨(x.val ⟨k.val + 1 + r.val, by omega⟩).val - k.val, by
      have hlt := hk_max ⟨k.val + 1 + r.val, by omega⟩ (show k < ⟨k.val + 1 + r.val, by omega⟩ by
        simp only [Fin.lt_def]; omega)
      have hval : (x.val ⟨k.val + 1 + r.val, by omega⟩).val < k.val + 1 + r.val := hlt
      omega⟩
  have hv_mono : Monotone v := fun r₁ r₂ h ↦ by
    have h1 : (⟨k.val + 1 + r₁.val, by omega⟩ : Fin (n + 1)) ≤ ⟨k.val + 1 + r₂.val, by omega⟩ := by
      simp only [Fin.le_def]; omega
    exact Nat.sub_le_sub_right (hx.2 h1) k.val
  ⟨v, mem_monotoneParkingFunctions.mpr
    ⟨(isParkingFunction_iff_le_id_of_monotone hv_mono).mpr fun r ↦ by
      have hlt := hk_max ⟨k.val + 1 + r.val, by omega⟩ (show k < ⟨k.val + 1 + r.val, by omega⟩ by
        simp only [Fin.lt_def]; omega)
      have hval : (x.val ⟨k.val + 1 + r.val, by omega⟩).val < k.val + 1 + r.val := hlt
      change (x.val ⟨k.val + 1 + r.val, by omega⟩).val - k.val ≤ r.val
      omega, hv_mono⟩⟩

private theorem monoPFRight_val {n : ℕ} (x : {x // x ∈ monotoneParkingFunctions (n + 1)})
    (r : Fin (n - (monoPFMaxFixed x).val)) :
    ((monoPFRight x).val r).val =
      (x.val ⟨(monoPFMaxFixed x).val + 1 + r.val, by omega⟩).val - (monoPFMaxFixed x).val :=
  rfl

private def monoPFDecomp (n : ℕ) :
    {x // x ∈ monotoneParkingFunctions (n + 1)} ≃
      Σ k : Fin (n + 1),
        {u // u ∈ monotoneParkingFunctions k.val} ×
          {v // v ∈ monotoneParkingFunctions (n - k.val)} where
  toFun x := ⟨monoPFMaxFixed x, monoPFLeft x, monoPFRight x⟩
  invFun p := ⟨monoPFGlue p.1 p.2.1.val p.2.2.val, monoPFGlue_mem p.1 p.2.1.property p.2.2.property⟩
  left_inv x := by
    have hx : IsParkingFunction x.val ∧ Monotone x.val := mem_monotoneParkingFunctions.mp x.property
    have hk_eq : x.val (monoPFMaxFixed x) = monoPFMaxFixed x := (monoPFMaxFixed_spec x).1
    apply Subtype.ext
    funext i
    rcases lt_trichotomy i.val (monoPFMaxFixed x).val with hi_lt | hi_eq | hi_gt
    · ext
      exact monoPFGlue_of_lt (monoPFMaxFixed x) _ _ hi_lt
    · have hi : i = monoPFMaxFixed x := Fin.ext hi_eq
      subst hi
      exact (monoPFGlue_self _ _ _).trans hk_eq.symm
    · ext
      rw [monoPFGlue_of_gt (monoPFMaxFixed x) _ _ hi_gt, monoPFRight_val]
      have hk_le_i : monoPFMaxFixed x ≤ i := by simp only [Fin.le_def]; omega
      have hk_le_xi : (monoPFMaxFixed x).val ≤ (x.val i).val := by
        have h := hx.2 hk_le_i
        rwa [hk_eq, Fin.le_def] at h
      have hidx : (⟨(monoPFMaxFixed x).val + 1 + (i.val - ((monoPFMaxFixed x).val + 1)), by omega⟩ :
          Fin (n + 1)) = i := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  right_inv p := by
    rcases p with ⟨k, ⟨u, hu_mem⟩, ⟨v, hv_mem⟩⟩
    have hv : IsParkingFunction v ∧ Monotone v := mem_monotoneParkingFunctions.mp hv_mem
    have hv_le : ∀ r : Fin (n - k.val), v r ≤ r :=
      (isParkingFunction_iff_le_id_of_monotone hv.2).mp hv.1
    let g : {x // x ∈ monotoneParkingFunctions (n + 1)} :=
      ⟨monoPFGlue k u v, monoPFGlue_mem k hu_mem hv_mem⟩
    have hx_gt : ∀ j : Fin (n + 1), k < j → g.val j ≠ j := fun j hj ↦ by
      intro heq
      have hval := congrArg Fin.val heq
      rw [monoPFGlue_of_gt k u v hj] at hval
      have hvr : (v ⟨j.val - (k.val + 1), by omega⟩).val ≤ j.val - (k.val + 1) :=
        hv_le ⟨j.val - (k.val + 1), by omega⟩
      omega
    have hk_eq_max : monoPFMaxFixed g = k :=
      monoPFMaxFixed_eq g k (monoPFGlue_self k u v) hx_gt
    refine Sigma.ext hk_eq_max ?_
    have hpair :
        ∀ (k' : Fin (n + 1)) (hk' : k' = k)
          (u' : {u // u ∈ monotoneParkingFunctions k'.val})
          (v' : {v // v ∈ monotoneParkingFunctions (n - k'.val)})
          (hu' : ∀ j : Fin k'.val, (u'.val j).val = (g.val ⟨j.val, j.isLt.trans k'.isLt⟩).val)
          (hv' : ∀ s : Fin (n - k'.val),
            (v'.val s).val = (g.val ⟨k'.val + 1 + s.val, by omega⟩).val - k'.val),
          HEq ((u', v') :
              {u // u ∈ monotoneParkingFunctions k'.val} ×
                {v // v ∈ monotoneParkingFunctions (n - k'.val)})
            ((⟨u, hu_mem⟩, ⟨v, hv_mem⟩) :
              {u // u ∈ monotoneParkingFunctions k.val} ×
                {v // v ∈ monotoneParkingFunctions (n - k.val)}) := by
      rintro k' rfl u' v' hu' hv'
      refine heq_of_eq (Prod.ext ?_ ?_)
      · apply Subtype.ext
        funext i
        ext
        rw [hu' i, monoPFGlue_of_lt k' u v i.isLt]
      · apply Subtype.ext
        funext r
        ext
        have hgt : k'.val < (⟨k'.val + 1 + r.val, by omega⟩ : Fin (n + 1)).val := by
          dsimp only; omega
        rw [hv' r, monoPFGlue_of_gt k' u v hgt]
        have hsub : (⟨(⟨k'.val + 1 + r.val, by omega⟩ : Fin (n + 1)).val - (k'.val + 1), by omega⟩ :
            Fin (n - k'.val)) = r := by
          ext; dsimp only; omega
        rw [hsub, Nat.add_sub_cancel_left]
    exact hpair (monoPFMaxFixed g) hk_eq_max (monoPFLeft g) (monoPFRight g)
      (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Catalan enumeration of monotone parking functions**: the number of weakly increasing parking
functions of length `n` equals `catalan n`. -/
theorem card_monotoneParkingFunctions (n : ℕ) :
    (monotoneParkingFunctions n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [catalan_zero]
      have huniv : monotoneParkingFunctions 0 = Finset.univ := by
        ext x
        simp only [mem_monotoneParkingFunctions, Finset.mem_univ, iff_true]
        exact ⟨isParkingFunction_iff.mpr fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    | succ m =>
      rw [catalan_succ]
      have hcard := Fintype.card_congr (monoPFDecomp m)
      simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
      rw [hcard]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ih k.val k.isLt, ih (m - k.val) (Nat.lt_succ_of_le (Nat.sub_le m k.val))]

/-- **Catalan enumeration of antitone parking functions**: the number of weakly decreasing parking
functions of length `n` equals `catalan n`. -/
theorem card_antitoneParkingFunctions (n : ℕ) :
    (antitoneParkingFunctions n).card = catalan n := by
  have hcard := Fintype.card_congr (monotoneParkingFunctionsEquivAntitone n)
  simp only [Fintype.card_coe] at hcard
  rw [← hcard, card_monotoneParkingFunctions]

end Combinatorics
