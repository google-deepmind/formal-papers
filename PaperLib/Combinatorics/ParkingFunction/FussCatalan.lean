module

public import PaperLib.Combinatorics.ParkingFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuss–Catalan `k`-Parking Functions, Displacement, and Block Expansion

This module develops the combinatorial and enumerative theory of Fuss–Catalan `k`-parking functions
`p : Fin n → ℕ` of length `n` and slope `k : ℕ`, defined by requiring the nondecreasing
rearrangement `p ∘ Tuple.sort p` to satisfy `p (Tuple.sort p i) ≤ k * i.1` for every `i : Fin n`.

We establish permutation invariance, downward monotonicity, permuted domination, sharp coordinate
bounds, coarse and fine sublevel-cardinality characterizations, bridges to classical
`Combinatorics.IsParkingFunction` at `k = 1` and bounded `Fin (k * n + 1)` representations, the
Raney–Pollak circular-shift enumeration `|(kParkingFunctions k n)| = (k * n + 1) ^ (n - 1)` for
`[NeZero n]`, the integer `k`-displacement statistic `Combinatorics.kParkingDisp` and its
nonnegativity and zero locus, and the `k`-fold block expansion `Combinatorics.expandKParking`
together with its injectivity, block-constant range, `1`-parking characterization, and exact
displacement scaling identity.

## Main declarations

* `Combinatorics.IsKParkingFunction`, `Combinatorics.isKParkingFunction_def`,
  `Combinatorics.isKParkingFunction_iff`, `Combinatorics.instDecidableIsKParkingFunction`,
  `Combinatorics.isKParkingFunction_comp_equiv`, `Combinatorics.isKParkingFunction_of_le`,
  `Combinatorics.isKParkingFunction_iff_exists_perm_le`:
  Fuss–Catalan `k`-parking predicate, decidability, permutation invariance, monotonicity, and
  permuted domination.
* `Combinatorics.IsKParkingFunction.apply_le`, `Combinatorics.IsKParkingFunction.apply_lt_succ`,
  `Combinatorics.IsKParkingFunction.apply_lt_mul`, `Combinatorics.isKParkingFunction_zero_iff`,
  `Combinatorics.isKParkingFunction_iff_card_le_mul`,
  `Combinatorics.isKParkingFunction_iff_mul_card_lt`:
  pointwise coordinate bounds, degenerate `k = 0` characterization, and coarse/fine threshold
  characterizations.
* `Combinatorics.kParkingFunctions`, `Combinatorics.kParkingFunctions_def`,
  `Combinatorics.mem_kParkingFunctions`, `Combinatorics.isKParkingFunction_one_coe_iff`,
  `Combinatorics.kParkingEquivParkingFunctions`,
  `Combinatorics.kParkingEquivParkingFunctions_apply_coe`,
  `Combinatorics.kParkingEquivParkingFunctions_symm_apply`, `Combinatorics.kParkingEquivBounded`,
  `Combinatorics.kParkingEquivBounded_apply_coe`,
  `Combinatorics.kParkingEquivBounded_symm_apply`:
  the finset of `k`-parking functions and canonical equivalences with classical parking functions
  and bounded tuples.
* `Combinatorics.card_kParkingFunctions_zero`, `Combinatorics.card_kParkingFunctions`:
  Raney–Pollak Fuss–Catalan enumeration `(kParkingFunctions k n).card = (k * n + 1) ^ (n - 1)`.
* `Combinatorics.kParkingDisp`, `Combinatorics.kParkingDisp_def`,
  `Combinatorics.kParkingDisp_comp_equiv`, `Combinatorics.kParkingDisp_le`,
  `Combinatorics.IsKParkingFunction.kParkingDisp_nonneg`,
  `Combinatorics.IsKParkingFunction.kParkingDisp_le`,
  `Combinatorics.IsKParkingFunction.kParkingDisp_eq_zero_iff`:
  integer `k`-displacement statistic, bounds, and zero locus.
* `Combinatorics.expandKParking`, `Combinatorics.expandKParking_def`,
  `Combinatorics.expandKParking_apply`, `Combinatorics.expandKParking_mul_add`,
  `Combinatorics.expandKParking_one`, `Combinatorics.expandKParking_injective`,
  `Combinatorics.range_expandKParking`, `Combinatorics.isKParkingFunction_one_expandKParking_iff`,
  `Combinatorics.sum_expandKParking`, `Combinatorics.kParkingDisp_one_expandKParking`:
  `k`-fold block expansion, injectivity, block-constant image, `1`-parking equivalence, sum
  formula, and exact displacement scaling.

## References

* John Irving, Amarpreet Rattan, *$k$-Factorizations of the full cycle and generalized Mahonian
  statistics on $k$-forests*, arXiv:2110.13906 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Definition, decidability, bounds, and threshold characterizations -/

/-- A tuple `p : Fin n → ℕ` is a *(Fuss–Catalan) `k`-parking function* of length `n` if its
nondecreasing rearrangement `p ∘ Tuple.sort p` satisfies `p (Tuple.sort p i) ≤ k * i.1` for every
`i : Fin n`. -/
def IsKParkingFunction (k : ℕ) {n : ℕ} (p : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, p (Tuple.sort p i) ≤ k * i.val

/-- Definitional unfolding of `Combinatorics.IsKParkingFunction`. -/
theorem isKParkingFunction_def (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    IsKParkingFunction k p = ∀ i : Fin n, p (Tuple.sort p i) ≤ k * i.val := by
  rfl

/-- Rearrangement characterization of `Combinatorics.IsKParkingFunction`. -/
theorem isKParkingFunction_iff {k n : ℕ} {p : Fin n → ℕ} :
    IsKParkingFunction k p ↔ ∀ i : Fin n, p (Tuple.sort p i) ≤ k * i.val := by
  rfl

private theorem sort_apply_le_iff_card_le {n : ℕ} (p : Fin n → ℕ) (m : Fin n) (t : ℕ) :
    p (Tuple.sort p m) ≤ t ↔
      m.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ p i ≤ t).card := by
  have hmono : Monotone (p ∘ Tuple.sort p) := Tuple.monotone_sort p
  have hsort :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone hmono (j := m) (a := t)).symm
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ (p ∘ Tuple.sort p) i ≤ t).card =
        (Finset.univ.filter fun i : Fin n ↦ p i ≤ t).card :=
    Finset.card_equiv (Tuple.sort p) fun i ↦ by simp
  simp only [Function.comp_apply] at hsort hcard
  rw [hcard] at hsort
  omega

private theorem isKParkingFunction_iff_forall_card_le (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    IsKParkingFunction k p ↔
      ∀ m : Fin n, m.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val).card :=
  forall_congr' fun m ↦ sort_apply_le_iff_card_le p m (k * m.val)

/-- Decidability instance for `Combinatorics.IsKParkingFunction`. -/
instance instDecidableIsKParkingFunction (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    Decidable (IsKParkingFunction k p) :=
  decidable_of_iff
    (∀ m : Fin n, m.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val).card)
    (by exact (isKParkingFunction_iff_forall_card_le k p).symm)

/-- Fuss–Catalan `k`-parking functions are invariant under permuting the coordinates. -/
@[simp, grind =]
theorem isKParkingFunction_comp_equiv (k : ℕ) {n : ℕ} (p : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    IsKParkingFunction k (p ∘ σ) ↔ IsKParkingFunction k p := by
  have hsort := Tuple.comp_perm_comp_sort_eq_comp_sort (f := p) (σ := σ)
  exact forall_congr' fun i ↦ by rw [show (p ∘ σ) (Tuple.sort (p ∘ σ) i) =
    p (Tuple.sort p i) from congrFun hsort i]

/-- Decreasing entries pointwise preserves the `k`-parking function property. -/
theorem isKParkingFunction_of_le {k n : ℕ} {p q : Fin n → ℕ}
    (hp : IsKParkingFunction k p) (hqp : ∀ i, q i ≤ p i) : IsKParkingFunction k q := by
  rw [isKParkingFunction_iff_forall_card_le] at hp ⊢
  intro m
  refine (hp m).trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hqp i).trans hi

/-- A tuple `p : Fin n → ℕ` is a `k`-parking function if and only if some permutation of its
coordinates satisfies `p (σ i) ≤ k * i.1` for every `i : Fin n`. -/
theorem isKParkingFunction_iff_exists_perm_le (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    IsKParkingFunction k p ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, p (σ i) ≤ k * i.val := by
  constructor
  · intro hp
    exact ⟨Tuple.sort p, hp⟩
  · rintro ⟨σ, hσ⟩
    rw [← isKParkingFunction_comp_equiv k p σ, isKParkingFunction_iff_forall_card_le]
    intro m
    have hcard_fin : (Finset.univ.filter fun i : Fin n ↦ i ≤ m).card = m.val + 1 := by
      rw [← Finset.card_range (m.val + 1)]
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) m.isLt⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
    rw [← hcard_fin]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact (hσ i).trans (Nat.mul_le_mul_left k hi)

/-- Every coordinate of a `k`-parking function of length `n` is at most `k * (n - 1)`. -/
theorem IsKParkingFunction.apply_le {k n : ℕ} {p : Fin n → ℕ}
    (hp : IsKParkingFunction k p) (i : Fin n) : p i ≤ k * (n - 1) := by
  let j := (Tuple.sort p).symm i
  have hj : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
  calc p i = p (Tuple.sort p j) := by simp [j]
    _ ≤ k * j.val := hp j
    _ ≤ k * (n - 1) := Nat.mul_le_mul_left k hj

/-- Every coordinate of a `k`-parking function of length `n` is strictly less than `k * n + 1`. -/
theorem IsKParkingFunction.apply_lt_succ {k n : ℕ} {p : Fin n → ℕ}
    (hp : IsKParkingFunction k p) (i : Fin n) : p i < k * n + 1 := by
  have hle : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.sub_le n 1)
  exact Nat.lt_succ_of_le ((hp.apply_le i).trans hle)

/-- When `0 < k`, every coordinate of a `k`-parking function of length `n` is strictly less than
`k * n`. -/
theorem IsKParkingFunction.apply_lt_mul {k n : ℕ} {p : Fin n → ℕ}
    (hk : 0 < k) (hp : IsKParkingFunction k p) (i : Fin n) : p i < k * n := by
  have hn : 0 < n := i.pos
  calc p i ≤ k * (n - 1) := hp.apply_le i
    _ < k * n := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hn Nat.one_pos) hk

/-- At slope `k = 0`, a tuple is a `0`-parking function if and only if it is identically zero. -/
@[simp, grind =]
theorem isKParkingFunction_zero_iff {n : ℕ} (p : Fin n → ℕ) :
    IsKParkingFunction 0 p ↔ p = 0 := by
  constructor
  · intro hp
    funext i
    have hi := hp.apply_le i
    simp only [zero_mul, nonpos_iff_eq_zero] at hi
    exact hi
  · rintro rfl
    intro i
    simp

/-- Coarse threshold characterization: `p` is a `k`-parking function if and only if all entries
are bounded by `k * (n - 1)` and at least `m + 1` entries are `≤ k * m` for every `m : Fin n`. -/
theorem isKParkingFunction_iff_card_le_mul (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    IsKParkingFunction k p ↔
      (∀ i, p i ≤ k * (n - 1)) ∧
        ∀ m : Fin n, m.val + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val).card := by
  rw [isKParkingFunction_iff_forall_card_le]
  exact ⟨fun h ↦ ⟨fun i ↦ ((isKParkingFunction_iff_forall_card_le k p).mpr h).apply_le i, h⟩,
    fun h ↦ h.2⟩

/-- Fine threshold characterization when `0 < k`: `p` is a `k`-parking function if and only if
`d ≤ k * #{i | p i < d}` for every integer `1 ≤ d ≤ k * n`. -/
theorem isKParkingFunction_iff_mul_card_lt {k n : ℕ} (hk : 0 < k) (p : Fin n → ℕ) :
    IsKParkingFunction k p ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ k * n →
        d ≤ k * (Finset.univ.filter fun i : Fin n ↦ p i < d).card := by
  rw [isKParkingFunction_iff_forall_card_le]
  constructor
  · intro hp d hd1 hdkn
    have hn : 0 < n := by
      by_contra h0
      simp only [not_lt, nonpos_iff_eq_zero] at h0
      subst h0
      omega
    let m : Fin n := ⟨(d - 1) / k,
      (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; omega)⟩
    have hkm_lt : k * m.val < d := by
      have hle : k * m.val ≤ d - 1 := by
        simpa [m, mul_comm] using Nat.div_mul_le_self (d - 1) k
      omega
    have hd_le : d ≤ k * (m.val + 1) := by
      have hmod := Nat.div_add_mod (d - 1) k
      have hlt : (d - 1) % k < k := Nat.mod_lt _ hk
      dsimp only [m]
      rw [mul_add, mul_one]
      omega
    have hsub :
        (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val) ⊆
          Finset.univ.filter fun i : Fin n ↦ p i < d := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hi hkm_lt
    exact hd_le.trans (Nat.mul_le_mul_left k ((hp m).trans (Finset.card_le_card hsub)))
  · intro hd m
    have hd_ub : k * m.val + 1 ≤ k * n := by
      have hm1 : k * (m.val + 1) ≤ k * n := Nat.mul_le_mul_left k m.isLt
      linarith
    have hstep := hd (k * m.val + 1) (Nat.succ_pos _) hd_ub
    have hfilt :
        (Finset.univ.filter fun i : Fin n ↦ p i < k * m.val + 1) =
          Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val :=
      Finset.filter_congr fun _ _ ↦ Nat.lt_succ_iff
    rw [hfilt] at hstep
    by_contra hnot
    have hle : (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val).card ≤ m.val := by omega
    have hmul : k * (Finset.univ.filter fun i : Fin n ↦ p i ≤ k * m.val).card ≤ k * m.val :=
      Nat.mul_le_mul_left k hle
    omega

/-! ### Finite set of `k`-parking functions and canonical bridges -/

/-- The finset of all Fuss–Catalan `k`-parking functions of length `n`. -/
def kParkingFunctions (k n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k * n + 1)).filter (IsKParkingFunction k)

/-- Definitional unfolding of `Combinatorics.kParkingFunctions`. -/
theorem kParkingFunctions_def (k n : ℕ) :
    kParkingFunctions k n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k * n + 1)).filter
        (IsKParkingFunction k) := by
  rfl

/-- Unconditional membership characterization for `Combinatorics.kParkingFunctions`. -/
@[simp, grind =]
theorem mem_kParkingFunctions {k n : ℕ} {p : Fin n → ℕ} :
    p ∈ kParkingFunctions k n ↔ IsKParkingFunction k p := by
  rw [kParkingFunctions_def, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨fun i ↦ Finset.mem_range.mpr (hp.apply_lt_succ i), hp⟩⟩

/-- A classical preference vector `x : Fin n → Fin n` is a parking function if and only if its
natural-number coercion `fun i ↦ (x i).1` is a `1`-parking function. -/
@[simp]
theorem isKParkingFunction_one_coe_iff {n : ℕ} (x : Fin n → Fin n) :
    IsKParkingFunction 1 (fun i ↦ (x i).val) ↔ IsParkingFunction x := by
  rw [isKParkingFunction_iff_exists_perm_le, isParkingFunction_iff_exists_perm_le]
  simp

/-- Canonical equivalence between `1`-parking functions `Fin n → ℕ` and classical parking
functions `Fin n → Fin n`. -/
def kParkingEquivParkingFunctions (n : ℕ) :
    {p : Fin n → ℕ // IsKParkingFunction 1 p} ≃ {x : Fin n → Fin n // IsParkingFunction x} where
  toFun p :=
    ⟨fun i ↦ ⟨p.val i, by simpa using p.property.apply_lt_mul Nat.one_pos i⟩,
      (isKParkingFunction_one_coe_iff _).mp p.property⟩
  invFun x := ⟨fun i ↦ (x.val i).val, (isKParkingFunction_one_coe_iff x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `Combinatorics.kParkingEquivParkingFunctions`. -/
@[simp, grind =]
theorem kParkingEquivParkingFunctions_apply_coe {n : ℕ}
    (p : {p : Fin n → ℕ // IsKParkingFunction 1 p}) (i : Fin n) :
    ((kParkingEquivParkingFunctions n p).val i : ℕ) = p.val i := by
  rfl

/-- Coordinate evaluation of `(Combinatorics.kParkingEquivParkingFunctions n).symm`. -/
@[simp, grind =]
theorem kParkingEquivParkingFunctions_symm_apply {n : ℕ}
    (x : {x : Fin n → Fin n // IsParkingFunction x}) (i : Fin n) :
    ((kParkingEquivParkingFunctions n).symm x).val i = (x.val i).val := by
  rfl

/-- Canonical equivalence between `k`-parking functions `Fin n → ℕ` and bounded `k`-parking
functions valued in `Fin (k * n + 1)`. -/
def kParkingEquivBounded (k n : ℕ) :
    {p : Fin n → ℕ // IsKParkingFunction k p} ≃
      {p : Fin n → Fin (k * n + 1) // IsKParkingFunction k (fun i ↦ (p i).val)} where
  toFun p := ⟨fun i ↦ ⟨p.val i, p.property.apply_lt_succ i⟩, p.property⟩
  invFun q := ⟨fun i ↦ (q.val i).val, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `Combinatorics.kParkingEquivBounded`. -/
@[simp, grind =]
theorem kParkingEquivBounded_apply_coe {k n : ℕ}
    (p : {p : Fin n → ℕ // IsKParkingFunction k p}) (i : Fin n) :
    ((kParkingEquivBounded k n p).val i : ℕ) = p.val i := by
  rfl

/-- Coordinate evaluation of `(Combinatorics.kParkingEquivBounded k n).symm`. -/
@[simp, grind =]
theorem kParkingEquivBounded_symm_apply {k n : ℕ}
    (q : {p : Fin n → Fin (k * n + 1) // IsKParkingFunction k (fun i ↦ (p i).val)}) (i : Fin n) :
    ((kParkingEquivBounded k n).symm q).val i = (q.val i).val := by
  rfl

/-! ### Raney–Pollak Fuss–Catalan circular enumeration -/

private def embedKZMod (k : ℕ) {n : ℕ} (p : Fin n → ℕ) : Fin n → ZMod (k * n + 1) :=
  fun i ↦ (p i : ZMod (k * n + 1))

private def IsGoodKZMod (k : ℕ) {n : ℕ} (y : Fin n → ZMod (k * n + 1)) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ k * n →
    d ≤ k * (Finset.univ.filter fun i : Fin n ↦ (y i).val < d).card

private theorem isGoodKZMod_embedKZMod {k n : ℕ} (hk : 0 < k) {p : Fin n → ℕ}
    (hp : IsKParkingFunction k p) : IsGoodKZMod k (embedKZMod k p) := by
  have hval : ∀ i : Fin n, (embedKZMod k p i).val = p i := fun i ↦
    ZMod.val_natCast_of_lt (hp.apply_lt_succ i)
  intro d hd1 hdkn
  have h := (isKParkingFunction_iff_mul_card_lt hk p).mp hp d hd1 hdkn
  simpa only [hval] using h

private theorem exists_embedKZMod_of_isGoodKZMod {k n : ℕ} (hk : 0 < k)
    {y : Fin n → ZMod (k * n + 1)} (hy : IsGoodKZMod k y) :
    ∃ p : Fin n → ℕ, IsKParkingFunction k p ∧ embedKZMod k p = y := by
  let p : Fin n → ℕ := fun i ↦ (y i).val
  have hp : IsKParkingFunction k p :=
    (isKParkingFunction_iff_mul_card_lt hk p).mpr fun d hd1 hdkn ↦ hy d hd1 hdkn
  refine ⟨p, hp, funext fun i ↦ ?_⟩
  simp [embedKZMod, p]

private theorem kShift_unique {k n : ℕ} (hk : 0 < k) (y : Fin n → ZMod (k * n + 1))
    {c₁ c₂ : ZMod (k * n + 1)}
    (h₁ : IsGoodKZMod k fun i ↦ y i + c₁) (h₂ : IsGoodKZMod k fun i ↦ y i + c₂) :
    c₁ = c₂ := by
  by_contra hne
  let z : Fin n → ZMod (k * n + 1) := fun i ↦ y i + c₁
  let e : ZMod (k * n + 1) := c₂ - c₁
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hepos : 0 < e.val :=
    Nat.pos_of_ne_zero fun h ↦ he0 (by rw [← ZMod.natCast_zmod_val e, h]; simp)
  have helt : e.val < k * n + 1 := ZMod.val_lt e
  have hz2 : IsGoodKZMod k fun i ↦ z i + e := by
    convert h₂ using 1
    funext i
    simp [z, e]
  let d : ℕ := k * n + 1 - e.val
  let A := Finset.univ.filter fun i : Fin n ↦ (z i).val < d
  let B := Finset.univ.filter fun i : Fin n ↦ (z i + e).val < e.val
  have hA : d ≤ k * A.card := h₁ d (by omega) (by omega)
  have hB : e.val ≤ k * B.card := hz2 e.val hepos (by omega)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    have hzi : (z i).val < d := (Finset.mem_filter.mp hiA).2
    have hzie : (z i + e).val < e.val := (Finset.mem_filter.mp hiB).2
    have hadd : (z i + e).val = (z i).val + e.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcard : A.card + B.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (A ∪ B)
  have hmul : k * (A.card + B.card) ≤ k * n := Nat.mul_le_mul_left k hcard
  have hsum : d + e.val ≤ k * (A.card + B.card) := by
    rw [mul_add]
    exact Nat.add_le_add hA hB
  have htot : d + e.val = k * n + 1 := by omega
  have hpos : 0 < k := hk
  omega

private theorem kMod_inj_on_Ico {a d m : ℕ} (hd : d ≤ m) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ico a (a + d)) (hr₂ : r₂ ∈ Finset.Ico a (a + d))
    (hmod : r₁ % m = r₂ % m) : r₁ = r₂ := by
  have h1 := Finset.mem_Ico.mp hr₁
  have h2 := Finset.mem_Ico.mp hr₂
  have h1' : r₁ = m * (r₁ / m) + r₁ % m := (Nat.div_add_mod r₁ m).symm
  have h2' : r₂ = m * (r₂ / m) + r₂ % m := (Nat.div_add_mod r₂ m).symm
  have hq : r₁ / m = r₂ / m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : m * (r₁ / m) + m ≤ m * (r₂ / m) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hlt
      omega
    · have hmul : m * (r₂ / m) + m ≤ m * (r₁ / m) := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left m hgt
      omega
  rw [h1', h2', hq, hmod]

private theorem kShift_exists {k n : ℕ} (y : Fin n → ZMod (k * n + 1)) :
    ∃ c : ZMod (k * n + 1), IsGoodKZMod k fun i ↦ y i + c := by
  let M : ℕ := k * n + 1
  have hMpos : 0 < M := Nat.succ_pos (k * n)
  let cnt : ℕ → ℤ := fun r ↦
    (k : ℤ) * ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % M).card : ℤ) - 1
  let g : ℕ → ℤ := fun t ↦ ∑ r ∈ Finset.range t, cnt r
  have hperiod : ∀ t : ℕ, g (t + M) = g t - 1 := fun t ↦ by
    have hsplit : g (t + M) = g t + ∑ r ∈ Finset.Ico t (t + M), cnt r := by
      simp only [g, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t M)]
    rw [hsplit]
    have hmod_bij :
        ∑ r ∈ Finset.Ico t (t + M),
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % M).card : ℤ) =
          ∑ s ∈ Finset.range M,
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ) := by
      refine Finset.sum_bij (fun r _ ↦ r % M)
        (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt r hMpos))
        (fun r₁ hr₁ r₂ hr₂ hmod ↦ kMod_inj_on_Ico le_rfl hr₁ hr₂ hmod)
        (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
      have hslt : s < M := Finset.mem_range.mp hs
      have htm : t % M < M := Nat.mod_lt t hMpos
      refine ⟨t + (s + M - t % M) % M,
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hMpos) t⟩, ?_⟩
      calc (t + (s + M - t % M) % M) % M
          = (t % M + (s + M - t % M) % M) % M := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (t % M + (s + M - t % M)) % M := Nat.add_mod_mod _ _ _
        _ = (s + M) % M := by rw [show t % M + (s + M - t % M) = s + M by omega]
        _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hslt]
    have htot : ∑ s ∈ Finset.range M,
        (Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card = n := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range M).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin n ↦ (y i).val = s) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact ⟨(y i).val, ZMod.val_lt (y i), rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hsum_cnt : ∑ r ∈ Finset.Ico t (t + M), cnt r = -1 := by
      simp only [cnt, Finset.sum_sub_distrib, ← Finset.mul_sum, hmod_bij, Finset.sum_const,
        Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      have htotZ : (∑ s ∈ Finset.range M,
          ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ)) = n := by
        exact_mod_cast htot
      rw [htotZ]
      dsimp only [M]
      push_cast
      ring
    linarith
  have hdiff : ∀ a d : ℕ, d ≤ M →
      g (a + d) - g a =
        (k : ℤ) * ((Finset.univ.filter fun i : Fin n ↦
          (y i + -(a : ZMod M)).val < d).card : ℤ) - (d : ℤ) := fun a d hd ↦ by
    have hsplit : g (a + d) - g a = ∑ r ∈ Finset.Ico a (a + d), cnt r := by
      have h := Finset.sum_range_add_sum_Ico cnt (Nat.le_add_right a d)
      linarith
    rw [hsplit]
    simp only [cnt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    congr 1
    congr 1
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, ⟨har, hrad⟩, hir⟩
        have hcast : y i = (r : ZMod M) := by
          rw [← ZMod.natCast_zmod_val (y i), hir, ZMod.natCast_mod]
        have hsub : y i + -(a : ZMod M) = ((r - a : ℕ) : ZMod M) := by
          rw [hcast, ← sub_eq_add_neg, Nat.cast_sub har]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        omega
      · intro hlt
        let s := (y i + -(a : ZMod M)).val
        refine ⟨a + s, ⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        have hcast : ((a + s : ℕ) : ZMod M) = y i := by
          push_cast; simp [s]
        rw [← hcast, ZMod.val_natCast]
    · intro r₁ hr₁ r₂ hr₂ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne (kMod_inj_on_Ico hd hr₁ hr₂
          ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  have hne_range : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hMpos⟩
  let m₀ : ℤ := ((Finset.range M).image g).min' (hne_range.image g)
  have hm₀_mem : m₀ ∈ (Finset.range M).image g := Finset.min'_mem _ _
  have hm₀_le : ∀ t < M, m₀ ≤ g t := fun t ht ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem g (Finset.mem_range.mpr ht))
  let mins := (Finset.range M).filter fun t ↦ g t = m₀
  have hmins_ne : mins.Nonempty := by
    obtain ⟨t, ht, hgt⟩ := Finset.mem_image.mp hm₀_mem
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
  let t₀ : ℕ := mins.min' hmins_ne
  have ht₀_mem : t₀ ∈ mins := Finset.min'_mem mins hmins_ne
  have ht₀_lt : t₀ < M := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
  have ht₀_val : g t₀ = m₀ := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_strict : ∀ u < t₀, m₀ < g u := fun u hu ↦
    lt_of_le_of_ne (hm₀_le u (hu.trans ht₀_lt)) fun heq ↦
      not_lt_of_ge (Finset.min'_le mins u
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans ht₀_lt), heq.symm⟩)) hu
  refine ⟨-(t₀ : ZMod M), fun d _ hdkn ↦ ?_⟩
  have hd_lt_M : d < M := Nat.lt_succ_of_le hdkn
  have hge : 0 ≤ g (t₀ + d) - g t₀ := by
    rcases lt_or_ge (t₀ + d) M with hlt | hge
    · linarith [hm₀_le (t₀ + d) hlt]
    · let u := t₀ + d - M
      have hrew : t₀ + d = u + M := by omega
      have hper := hperiod u
      have hstr := ht₀_strict u (by omega)
      rw [hrew, hper, ht₀_val]
      omega
  rw [hdiff t₀ d (le_of_lt hd_lt_M)] at hge
  have hge_nat : (d : ℤ) ≤
      ((k * (Finset.univ.filter fun i : Fin n ↦ (y i + -(t₀ : ZMod M)).val < d).card : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Int.le_of_ofNat_le_ofNat hge_nat

/-- At length `n = 0`, there is a unique (empty) `k`-parking function for every `k : ℕ`. -/
@[simp, grind =]
theorem card_kParkingFunctions_zero (k : ℕ) :
    (kParkingFunctions k 0).card = 1 := by
  have heq : kParkingFunctions k 0 = {0} := by
    ext p
    simp only [mem_kParkingFunctions, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim p 0, fun _ i ↦ Fin.elim0 i⟩
  rw [heq, Finset.card_singleton]

/-- **Raney–Pollak Fuss–Catalan enumeration**: for `n ≠ 0`, the number of `k`-parking functions of
length `n` is `(k * n + 1) ^ (n - 1)`. -/
theorem card_kParkingFunctions (k n : ℕ) [NeZero n] :
    (kParkingFunctions k n).card = (k * n + 1) ^ (n - 1) := by
  have hn : 0 < n := NeZero.pos n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : kParkingFunctions 0 n = {0} := by
      ext p
      simp
    rw [heq, Finset.card_singleton]
    simp
  · classical
    let F : {p : Fin n → ℕ // p ∈ kParkingFunctions k n} × ZMod (k * n + 1) →
        (Fin n → ZMod (k * n + 1)) :=
      fun ⟨⟨p, _⟩, c⟩ i ↦ embedKZMod k p i + c
    have hinj : Function.Injective F := by
      rintro ⟨⟨p₁, hp₁⟩, c₁⟩ ⟨⟨p₂, hp₂⟩, c₂⟩ heq
      have hpf₁ : IsKParkingFunction k p₁ := mem_kParkingFunctions.mp hp₁
      have hpf₂ : IsKParkingFunction k p₂ := mem_kParkingFunctions.mp hp₂
      have hgood₁ : IsGoodKZMod k (embedKZMod k p₁) := isGoodKZMod_embedKZMod hk hpf₁
      have hgood₂ : IsGoodKZMod k (embedKZMod k p₂) := isGoodKZMod_embedKZMod hk hpf₂
      have hshift₁ : IsGoodKZMod k fun i ↦ F (⟨p₁, hp₁⟩, c₁) i + (-c₁) := by
        convert hgood₁ using 1
        funext i
        simp [F]
      have hshift₂ : IsGoodKZMod k fun i ↦ F (⟨p₁, hp₁⟩, c₁) i + (-c₂) := by
        rw [heq]
        convert hgood₂ using 1
        funext i
        simp [F]
      have hc : c₁ = c₂ := neg_injective (kShift_unique hk _ hshift₁ hshift₂)
      subst hc
      have hpp : p₁ = p₂ := by
        funext i
        have hi := congrArg ZMod.val (add_right_cancel (congrFun heq i))
        simpa only [embedKZMod, ZMod.val_natCast_of_lt (hpf₁.apply_lt_succ i),
          ZMod.val_natCast_of_lt (hpf₂.apply_lt_succ i)] using hi
      subst hpp
      rfl
    have hsurj : Function.Surjective F := fun y ↦ by
      obtain ⟨c, hc⟩ := kShift_exists y
      obtain ⟨p, hpf, hpe⟩ := exists_embedKZMod_of_isGoodKZMod hk hc
      refine ⟨(⟨p, mem_kParkingFunctions.mpr hpf⟩, -c), funext fun i ↦ ?_⟩
      simp [F, congrFun hpe i]
    have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
    have hpow : (k * n + 1) ^ n = (k * n + 1) ^ (n - 1) * (k * n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow] at hcard
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (k * n)) hcard

/-! ### Integer `k`-displacement statistic -/

/-- The integer *`k`-displacement* (or *`k`-area*) of a tuple `p : Fin n → ℕ`, defined as
`k * n.choose 2 - ∑ i, p i` in `ℤ`. -/
def kParkingDisp (k : ℕ) {n : ℕ} (p : Fin n → ℕ) : ℤ :=
  (k : ℤ) * (Nat.choose n 2 : ℤ) - ∑ i : Fin n, (p i : ℤ)

/-- Definitional unfolding of `Combinatorics.kParkingDisp`. -/
theorem kParkingDisp_def (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    kParkingDisp k p = (k : ℤ) * (Nat.choose n 2 : ℤ) - ∑ i : Fin n, (p i : ℤ) := by
  rfl

/-- Permuting coordinates leaves `Combinatorics.kParkingDisp` unchanged. -/
@[simp, grind =]
theorem kParkingDisp_comp_equiv (k : ℕ) {n : ℕ} (p : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    kParkingDisp k (p ∘ σ) = kParkingDisp k p := by
  simp only [kParkingDisp_def, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ (p i : ℤ))]

private theorem kParkingDisp_eq_sum_sub_sort (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    kParkingDisp k p =
      ∑ i : Fin n, ((k : ℤ) * (i.val : ℤ) - (p (Tuple.sort p i) : ℤ)) := by
  have hsum_id : ∑ i : Fin n, (i.val : ℤ) = (Nat.choose n 2 : ℤ) := by
    have hnat : ∑ i : Fin n, i.val = Nat.choose n 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) n, Finset.sum_range_id, Nat.choose_two_right]
    exact_mod_cast hnat
  have hsum_p : ∑ i : Fin n, (p (Tuple.sort p i) : ℤ) = ∑ i : Fin n, (p i : ℤ) :=
    Equiv.sum_comp (Tuple.sort p) (fun i ↦ (p i : ℤ))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_id, hsum_p, kParkingDisp_def]

/-- For every `p : Fin n → ℕ`, the `k`-displacement is at most `k * n.choose 2`. -/
theorem kParkingDisp_le (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    kParkingDisp k p ≤ (k : ℤ) * (Nat.choose n 2 : ℤ) := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin n, (p i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (p i)
  rw [kParkingDisp_def]
  linarith

/-- Every `k`-parking function has nonnegative `k`-displacement. -/
theorem IsKParkingFunction.kParkingDisp_nonneg {k n : ℕ} {p : Fin n → ℕ}
    (hp : IsKParkingFunction k p) : 0 ≤ kParkingDisp k p := by
  rw [kParkingDisp_eq_sum_sub_sort]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi : (p (Tuple.sort p i) : ℤ) ≤ (k : ℤ) * (i.val : ℤ) := by exact_mod_cast hp i
  linarith

/-- Every `k`-parking function of length `n` has `k`-displacement at most `k * n.choose 2`. -/
theorem IsKParkingFunction.kParkingDisp_le {k n : ℕ} {p : Fin n → ℕ}
    (_ : IsKParkingFunction k p) :
    kParkingDisp k p ≤ (k : ℤ) * (Nat.choose n 2 : ℤ) :=
  Combinatorics.kParkingDisp_le k p

/-- A `k`-parking function has zero `k`-displacement if and only if its nondecreasing
rearrangement equals `fun i ↦ k * i.1`. -/
theorem IsKParkingFunction.kParkingDisp_eq_zero_iff {k n : ℕ} {p : Fin n → ℕ}
    (hp : IsKParkingFunction k p) :
    kParkingDisp k p = 0 ↔ ∀ i : Fin n, p (Tuple.sort p i) = k * i.val := by
  rw [kParkingDisp_eq_sum_sub_sort]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (k : ℤ) * (i.val : ℤ) - (p (Tuple.sort p i) : ℤ) := fun i _ ↦ by
    have hi : (p (Tuple.sort p i) : ℤ) ≤ (k : ℤ) * (i.val : ℤ) := by exact_mod_cast hp i
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero]
  exact ⟨fun h ↦ by exact_mod_cast h.symm, fun h ↦ by exact_mod_cast h.symm⟩

/-! ### The `k`-fold block expansion -/

/-- The `k`-fold block expansion `Fin (k * n) → ℕ` repeating each coordinate of `p : Fin n → ℕ`
across a contiguous block of length `k`. -/
def expandKParking (k : ℕ) {n : ℕ} (p : Fin n → ℕ) : Fin (k * n) → ℕ :=
  fun idx ↦ p ⟨idx.val / k,
    (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by simp [h] at idx; exact idx.elim0)).mpr
      (mul_comm k n ▸ idx.isLt)⟩

/-- Definitional unfolding of `Combinatorics.expandKParking`. -/
theorem expandKParking_def (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    expandKParking k p = fun idx ↦ p ⟨idx.val / k,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by simp [h] at idx; exact idx.elim0)).mpr
        (mul_comm k n ▸ idx.isLt)⟩ := by
  rfl

/-- Coordinate evaluation of `Combinatorics.expandKParking`. -/
@[grind =]
theorem expandKParking_apply (k : ℕ) {n : ℕ} (p : Fin n → ℕ) (idx : Fin (k * n)) :
    expandKParking k p idx = p ⟨idx.val / k,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by simp [h] at idx; exact idx.elim0)).mpr
        (mul_comm k n ▸ idx.isLt)⟩ := by
  rfl

/-- Evaluating `Combinatorics.expandKParking k p` inside the `i`-th block `i.1 * k + r` (`r < k`)
recovers `p i`. -/
@[simp, grind =]
theorem expandKParking_mul_add {k n : ℕ} (p : Fin n → ℕ) (i : Fin n) {r : ℕ}
    (hr : r < k) {h : i.val * k + r < k * n} :
    expandKParking k p ⟨i.val * k + r, h⟩ = p i := by
  have hk : 0 < k := Nat.zero_le r |>.trans_lt hr
  have hdiv : (i.val * k + r) / k = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, zero_add]
  simp only [expandKParking_apply]
  congr 1
  exact Fin.ext hdiv

/-- At slope `k = 1`, `Combinatorics.expandKParking 1 p` agrees with `p` under `Fin.cast`. -/
@[simp, grind =]
theorem expandKParking_one {n : ℕ} (p : Fin n → ℕ) (idx : Fin (1 * n)) :
    expandKParking 1 p idx = p (Fin.cast (one_mul n) idx) := by
  simp only [expandKParking_apply]
  congr 1
  exact Fin.ext (Nat.div_one idx.val)

private theorem block_index_lt {k n : ℕ} (i : Fin n) {r : ℕ} (hr : r < k) :
    i.val * k + r < k * n := by
  calc i.val * k + r < i.val * k + k := Nat.add_lt_add_left hr _
    _ = (i.val + 1) * k := (Nat.succ_mul i.val k).symm
    _ ≤ n * k := Nat.mul_le_mul_right k i.isLt
    _ = k * n := mul_comm n k

private def blockEquiv {k n : ℕ} (hk : 0 < k) : Fin n × Fin k ≃ Fin (k * n) where
  toFun x := ⟨x.1.val * k + x.2.val, block_index_lt x.1 x.2.isLt⟩
  invFun idx :=
    (⟨idx.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (mul_comm k n ▸ idx.isLt)⟩,
      ⟨idx.val % k, Nat.mod_lt idx.val hk⟩)
  left_inv := fun ⟨i, r⟩ ↦ by
    have hdiv : (i.val * k + r.val) / k = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt r.isLt, zero_add]
    have hmod : (i.val * k + r.val) % k = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  right_inv idx := Fin.ext (Nat.div_add_mod' idx.val k)

/-- When `0 < k`, `Combinatorics.expandKParking k` is injective. -/
theorem expandKParking_injective {k n : ℕ} (hk : 0 < k) :
    Function.Injective (expandKParking k (n := n)) := by
  intro p₁ p₂ hp
  funext i
  have hi := congrFun hp ⟨i.val * k + 0, block_index_lt i hk⟩
  simpa only [expandKParking_mul_add _ i hk] using hi

/-- When `0 < k`, the range of `Combinatorics.expandKParking k` consists precisely of tuples that
are constant on every `k`-element quotient block. -/
theorem range_expandKParking {k n : ℕ} (hk : 0 < k) :
    Set.range (expandKParking k (n := n)) =
      {q : Fin (k * n) → ℕ | ∀ a b : Fin (k * n), a.val / k = b.val / k → q a = q b} := by
  ext q
  simp only [Set.mem_range]
  change (∃ y, expandKParking k y = q) ↔ ∀ a b : Fin (k * n), a.val / k = b.val / k → q a = q b
  constructor
  · rintro ⟨p, rfl⟩ a b hab
    simp only [expandKParking_apply]
    congr 1
    exact Fin.ext hab
  · intro hq
    refine ⟨fun i ↦ q ⟨i.val * k + 0, block_index_lt i hk⟩, funext fun idx ↦ ?_⟩
    simp only [expandKParking_apply, add_zero]
    apply hq
    rw [Nat.mul_div_cancel _ hk]

/-- When `0 < k`, `Combinatorics.expandKParking k p` is a `1`-parking function of length `k * n`
if and only if `p` is a `k`-parking function of length `n`. -/
theorem isKParkingFunction_one_expandKParking_iff {k n : ℕ} (hk : 0 < k) (p : Fin n → ℕ) :
    IsKParkingFunction 1 (expandKParking k p) ↔ IsKParkingFunction k p := by
  rw [isKParkingFunction_iff_mul_card_lt Nat.one_pos, isKParkingFunction_iff_mul_card_lt hk,
    one_mul]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [one_mul]
  have hcard :
      (Finset.univ.filter fun idx : Fin (k * n) ↦ expandKParking k p idx < d).card =
        k * (Finset.univ.filter fun i : Fin n ↦ p i < d).card := by
    have heq :
        (Finset.univ.filter fun idx : Fin (k * n) ↦ expandKParking k p idx < d).card =
          (Finset.univ.filter fun x : Fin n × Fin k ↦
            expandKParking k p (blockEquiv hk x) < d).card := by
      refine Finset.card_bij (fun idx _ ↦ (blockEquiv hk).symm idx)
        (fun idx hidx ↦ by simpa using hidx)
        (fun _ _ _ _ h ↦ (blockEquiv hk).symm.injective h)
        (fun x hx ↦ ⟨blockEquiv hk x, by simpa using hx, (blockEquiv hk).symm_apply_apply x⟩)
    rw [heq]
    have hprod :
        (Finset.univ.filter fun x : Fin n × Fin k ↦
            expandKParking k p (blockEquiv hk x) < d) =
          (Finset.univ.filter fun i : Fin n ↦ p i < d) ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext ⟨i, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [show blockEquiv hk (i, r) = ⟨i.val * k + r.val, block_index_lt i r.isLt⟩ from rfl,
        expandKParking_mul_add p i r.isLt]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [hcard]

/-- Summing `Combinatorics.expandKParking k p` over `Fin (k * n)` multiplies the sum of `p` by
`k`. -/
theorem sum_expandKParking (k : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    ∑ idx : Fin (k * n), expandKParking k p idx = k * ∑ i : Fin n, p i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : IsEmpty (Fin (0 * n)) := by simp
    simp
  · rw [← (blockEquiv hk).sum_comp]
    have hval : ∀ x : Fin n × Fin k, expandKParking k p (blockEquiv hk x) = p x.1 :=
      fun ⟨i, r⟩ ↦ expandKParking_mul_add p i r.isLt
    simp only [hval]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]

private theorem two_mul_choose_two_int (m : ℕ) :
    2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Nat.choose (m + 1) 2 = m + Nat.choose m 2 by
      simpa using Nat.choose_succ_succ m 1]
    push_cast
    linarith

/-- Exact displacement scaling under `Combinatorics.expandKParking`:
`kParkingDisp 1 (expandKParking k p) - n * k.choose 2 = k * kParkingDisp k p`. -/
theorem kParkingDisp_one_expandKParking (k n : ℕ) (p : Fin n → ℕ) :
    kParkingDisp 1 (expandKParking k p) - (n : ℤ) * (Nat.choose k 2 : ℤ) =
      (k : ℤ) * kParkingDisp k p := by
  have hsum_int :
      (∑ idx : Fin (k * n), (expandKParking k p idx : ℤ)) =
        (k : ℤ) * ∑ i : Fin n, (p i : ℤ) := by
    exact_mod_cast sum_expandKParking k p
  have hchoose :
      (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ) =
        (k : ℤ) * (k : ℤ) * (Nat.choose n 2 : ℤ) := by
    have h1 := two_mul_choose_two_int (k * n)
    have h2 := two_mul_choose_two_int k
    have h3 := two_mul_choose_two_int n
    push_cast at h1
    have h2eq :
        2 * ((Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ)) =
          2 * ((k : ℤ) * (k : ℤ) * (Nat.choose n 2 : ℤ)) := by
      calc 2 * ((Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (Nat.choose k 2 : ℤ))
          = 2 * (Nat.choose (k * n) 2 : ℤ) - (n : ℤ) * (2 * (Nat.choose k 2 : ℤ)) := by ring
        _ = (k : ℤ) * (n : ℤ) * ((k : ℤ) * (n : ℤ) - 1) -
              (n : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by rw [h1, h2]
        _ = (k : ℤ) * (k : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) := by ring
        _ = (k : ℤ) * (k : ℤ) * (2 * (Nat.choose n 2 : ℤ)) := by rw [← h3]
        _ = 2 * ((k : ℤ) * (k : ℤ) * (Nat.choose n 2 : ℤ)) := by ring
    linarith
  rw [kParkingDisp_def, kParkingDisp_def, Nat.cast_one, one_mul, hsum_int]
  linarith

end Combinatorics
