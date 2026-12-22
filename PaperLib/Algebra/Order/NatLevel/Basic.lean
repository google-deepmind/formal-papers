module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Image

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Positivity

/-!
# Exponential Level Sets and Commutative Hyperoperation Semirings on `ℕ`

This module develops the descending filtration of iterated base-`w₀` exponential level sets
`natLevelSet w₀ n = (w₀ ^ ·)^[n] '' Set.univ ⊆ ℕ` (for `w₀ ≥ 2`), its bundled subtype
`NatLevel w₀ n`, the level-stepping maps `NatLevel.stepE` and `NatLevel.stepL`, the recursive
sequence of commutative hyperoperations `commHyperop w₀ n`, and the induced commutative semiring
and strict ordered semiring structures on `NatLevel w₀ n` canonically isomorphic to `ℕ`.

## Main declarations

- `Order.pow_injective`, `Order.pow_strictMono`, `Order.iterate_pow_injective`,
  `Order.iterate_pow_strictMono`, `Order.iterate_log_iterate_pow`: Injectivity, strict
  monotonicity, and left-inverse properties of iterated base-`w₀` exponentiation and discrete
  logarithm `Nat.log w₀`.
- `Order.natLevelSet`, `Order.mem_natLevelSet_iff`, `Order.natLevelSet_succ_ssubset`,
  `Order.natLevelSet_ssubset_of_lt`: The `n`-th exponential level set and its strict descending
  filtration for `2 ≤ w₀`.
- `Order.NatLevel`, `Order.toNatLevel`, `Order.ofNatLevel`, `Order.natLevelEquiv`: Bundled
  level-`n` carrier and canonical bijection `ℕ ≃ NatLevel w₀ n`.
- `Order.NatLevel.stepE`, `Order.NatLevel.stepL`, `Order.NatLevel.castPred`: Exponential
  level-raising, logarithmic level-lowering, and subset-inclusion maps between adjacent levels.
- `Order.commHyperop`, `Order.mul_eq_pow_log_add`, `Order.commHyperop_iterate_pow`,
  `Order.commHyperop_succ_iterate_pow`: Commutative hyperoperation sequence and its transport
  under iterated exponentiation.
- `Order.instLinearOrderNatLevel`, `Order.instCommSemiringNatLevel`, `Order.natLevelRingEquiv`,
  `Order.instIsStrictOrderedRingNatLevel`, `Order.instIsCancelAddNatLevel`: Order, commutative
  semiring, ring isomorphism `ℕ ≃+* NatLevel w₀ n`, strict ordered semiring, and additive
  cancellation structures on `NatLevel w₀ n`.

## Source correspondence

- `Order.pow_injective`, `Order.pow_strictMono`,
  `Order.iterate_pow_injective`, `Order.iterate_pow_strictMono`, `Order.iterate_log_iterate_pow`.
- `Order.natLevelSet`, `Order.natLevelSet_zero`,
  `Order.natLevelSet_succ`, `Order.mem_natLevelSet_iff`.
- `Order.iterate_pow_mem_natLevelSet`,
  `Order.pow_mem_natLevelSet_succ`, `Order.natLevelSet_succ_subset`,
  `Order.natLevelSet_subset_of_le`, `Order.log_mem_natLevelSet`, `Order.pow_log_eq_self`,
  `Order.pow_log_eq_self_of_succ`, `Order.iterate_pow_iterate_log_eq_self`,
  `Order.zero_mem_natLevelSet_zero`, `Order.zero_notMem_natLevelSet_succ`,
  `Order.iterate_pow_zero_notMem_succ`, `Order.natLevelSet_succ_ssubset`,
  `Order.natLevelSet_ssubset_of_lt`.
- `Order.NatLevel`, `Order.NatLevel.val_injective`,
  `Order.toNatLevel`, `Order.toNatLevel_val`, `Order.ofNatLevel`, `Order.ofNatLevel_def`,
  `Order.ofNatLevel_toNatLevel`, `Order.toNatLevel_ofNatLevel`, `Order.natLevelEquiv`,
  `Order.natLevelEquiv_apply`, `Order.natLevelEquiv_symm_apply`, `Order.NatLevel.stepE`,
  `Order.NatLevel.stepE_val`, `Order.NatLevel.stepE_toNatLevel`, `Order.NatLevel.stepL`,
  `Order.NatLevel.stepL_val`, `Order.NatLevel.stepL_stepE`, `Order.NatLevel.stepE_stepL`,
  `Order.NatLevel.castPred`, `Order.NatLevel.castPred_val`, `Order.NatLevel.castPred_injective`.
- `Order.commHyperop`, `Order.commHyperop_zero`,
  `Order.commHyperop_one`, `Order.commHyperop_add_two`.
- `Order.mul_eq_pow_log_add`,
  `Order.commHyperop_succ_pow`, `Order.commHyperop_succ_step`, `Order.commHyperop_iterate_pow`,
  `Order.commHyperop_succ_iterate_pow`, `Order.commHyperop_mem_natLevelSet`,
  `Order.commHyperop_succ_mem_natLevelSet`.
- `Order.instLinearOrderNatLevel`, `Order.NatLevel.le_iff`,
  `Order.NatLevel.lt_iff`, `Order.instZeroNatLevel`, `Order.instOneNatLevel`,
  `Order.NatLevel.zero_val`, `Order.NatLevel.one_val`, `Order.toNatLevel_zero`,
  `Order.toNatLevel_one`, `Order.natLevel_one_eq_next_zero`, `Order.instAddNatLevel`,
  `Order.instMulNatLevel`, `Order.NatLevel.add_val`, `Order.NatLevel.mul_val`,
  `Order.toNatLevel_add`, `Order.toNatLevel_mul`, `Order.ofNatLevel_injective`,
  `Order.ofNatLevel_zero`, `Order.ofNatLevel_one`, `Order.ofNatLevel_add`,
  `Order.ofNatLevel_mul`, `Order.instCommSemiringNatLevel`, `Order.toNatLevel_nsmul`,
  `Order.toNatLevel_npow`, `Order.natLevelRingEquiv`, `Order.natLevelRingEquiv_apply`,
  `Order.natLevelRingEquiv_symm_apply`.
- `Order.toNatLevel_strictMono`,
  `Order.toNatLevel_lt_iff`, `Order.toNatLevel_le_iff`, `Order.ofNatLevel_strictMono`,
  `Order.ofNatLevel_lt_iff`, `Order.ofNatLevel_le_iff`, `Order.instIsStrictOrderedRingNatLevel`,
  `Order.instIsCancelAddNatLevel`.

## Formalization notes

None.
-/

public section

namespace Order

/-! ### Iterated Base-`w₀` Exponentiation and Discrete Logarithm -/

/-- For `2 ≤ w₀`, base-`w₀` exponentiation `a ↦ w₀ ^ a` is injective on `ℕ`. -/
theorem pow_injective {w₀ : ℕ} (hw : 2 ≤ w₀) : Function.Injective (w₀ ^ ·) :=
  fun a b h ↦ by
    have h' := congrArg (Nat.log w₀) h
    rwa [Nat.log_pow hw, Nat.log_pow hw] at h'

/-- For `2 ≤ w₀`, base-`w₀` exponentiation `a ↦ w₀ ^ a` is strictly monotone on `ℕ`. -/
theorem pow_strictMono {w₀ : ℕ} (hw : 2 ≤ w₀) : StrictMono (w₀ ^ ·) :=
  fun _ _ hab ↦ Nat.pow_lt_pow_right hw hab

/-- For `2 ≤ w₀`, the `n`-fold iterate `(w₀ ^ ·)^[n]` is injective on `ℕ`. -/
theorem iterate_pow_injective {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    Function.Injective ((w₀ ^ ·)^[n]) :=
  (pow_injective hw).iterate n

/-- For `2 ≤ w₀`, the `n`-fold iterate `(w₀ ^ ·)^[n]` is strictly monotone on `ℕ`. -/
theorem iterate_pow_strictMono {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    StrictMono ((w₀ ^ ·)^[n]) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro a b hab
    simp only [Function.iterate_succ', Function.comp_apply]
    exact pow_strictMono hw (ih hab)

/-- For `2 ≤ w₀`, `(Nat.log w₀)^[n]` is a left inverse to `(w₀ ^ ·)^[n]` on `ℕ`. -/
theorem iterate_log_iterate_pow {w₀ : ℕ} (hw : 2 ≤ w₀) (n a : ℕ) :
    (Nat.log w₀)^[n] ((w₀ ^ ·)^[n] a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Nat.log_pow hw, ih]

/-! ### Exponential Level Sets and Strict Descending Filtration -/

/-- The `n`-th base-`w₀` exponential level set in `ℕ`, defined recursively by
`natLevelSet w₀ 0 = Set.univ` and `natLevelSet w₀ (n + 1) = (w₀ ^ ·) '' natLevelSet w₀ n`. -/
def natLevelSet (w₀ : ℕ) : ℕ → Set ℕ
  | 0 => Set.univ
  | n + 1 => (w₀ ^ ·) '' natLevelSet w₀ n

@[simp]
theorem natLevelSet_zero (w₀ : ℕ) : natLevelSet w₀ 0 = Set.univ := by rfl

@[simp]
theorem natLevelSet_succ (w₀ n : ℕ) :
    natLevelSet w₀ (n + 1) = (w₀ ^ ·) '' natLevelSet w₀ n := by rfl

/-- An element lies in `natLevelSet w₀ n` iff it is in the range of `(w₀ ^ ·)^[n]`. -/
theorem mem_natLevelSet_iff {w₀ n a : ℕ} :
    a ∈ natLevelSet w₀ n ↔ ∃ k : ℕ, (w₀ ^ ·)^[n] k = a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [natLevelSet_succ, Set.mem_image, ih, Function.iterate_succ', Function.comp_apply]
    constructor
    · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(w₀ ^ ·)^[n] k, ⟨k, rfl⟩, rfl⟩

/-- `(w₀ ^ ·)^[n] k` belongs to `natLevelSet w₀ n`. -/
theorem iterate_pow_mem_natLevelSet (w₀ n k : ℕ) :
    (w₀ ^ ·)^[n] k ∈ natLevelSet w₀ n :=
  mem_natLevelSet_iff.mpr ⟨k, rfl⟩

/-- Exponentiating an element of `natLevelSet w₀ n` lands in `natLevelSet w₀ (n + 1)`. -/
theorem pow_mem_natLevelSet_succ {w₀ n a : ℕ} (ha : a ∈ natLevelSet w₀ n) :
    w₀ ^ a ∈ natLevelSet w₀ (n + 1) :=
  ⟨a, ha, rfl⟩

/-- Adjacent exponential level sets form a descending chain. -/
theorem natLevelSet_succ_subset (w₀ n : ℕ) :
    natLevelSet w₀ (n + 1) ⊆ natLevelSet w₀ n := by
  induction n with
  | zero => exact Set.subset_univ _
  | succ n ih =>
    intro a ⟨b, hb, hab⟩
    exact ⟨b, ih hb, hab⟩

/-- Exponential level sets are antitone in the level index. -/
theorem natLevelSet_subset_of_le {w₀ m n : ℕ} (h : m ≤ n) :
    natLevelSet w₀ n ⊆ natLevelSet w₀ m := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (natLevelSet_succ_subset w₀ _).trans ih

/-- Taking `Nat.log w₀` lowers `natLevelSet w₀ (n + 1)` to `natLevelSet w₀ n`. -/
theorem log_mem_natLevelSet {w₀ : ℕ} (hw : 2 ≤ w₀) {n a : ℕ}
    (ha : a ∈ natLevelSet w₀ (n + 1)) : Nat.log w₀ a ∈ natLevelSet w₀ n := by
  rcases ha with ⟨b, hb, rfl⟩
  rw [Nat.log_pow hw b]
  exact hb

/-- On `natLevelSet w₀ 1`, base-`w₀` exponentiation is a right inverse to `Nat.log w₀`. -/
theorem pow_log_eq_self {w₀ : ℕ} (hw : 2 ≤ w₀) {a : ℕ} (ha : a ∈ natLevelSet w₀ 1) :
    w₀ ^ Nat.log w₀ a = a := by
  rcases ha with ⟨b, _, rfl⟩
  rw [Nat.log_pow hw b]

/-- On `natLevelSet w₀ (n + 1)`, base-`w₀` exponentiation is a right inverse to `Nat.log w₀`. -/
theorem pow_log_eq_self_of_succ {w₀ : ℕ} (hw : 2 ≤ w₀) {n a : ℕ}
    (ha : a ∈ natLevelSet w₀ (n + 1)) : w₀ ^ Nat.log w₀ a = a :=
  pow_log_eq_self hw (natLevelSet_subset_of_le (Nat.succ_le_succ (Nat.zero_le n)) ha)

/-- On `natLevelSet w₀ n`, `(w₀ ^ ·)^[n]` is a right inverse to `(Nat.log w₀)^[n]`. -/
theorem iterate_pow_iterate_log_eq_self {w₀ : ℕ} (hw : 2 ≤ w₀) {n a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : (w₀ ^ ·)^[n] ((Nat.log w₀)^[n] a) = a := by
  rcases mem_natLevelSet_iff.mp ha with ⟨k, rfl⟩
  rw [iterate_log_iterate_pow hw]

/-- `0` lies in the level-`0` set. -/
theorem zero_mem_natLevelSet_zero (w₀ : ℕ) : 0 ∈ natLevelSet w₀ 0 := trivial

/-- For `2 ≤ w₀`, `0` does not lie in any positive level set. -/
theorem zero_notMem_natLevelSet_succ {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    0 ∉ natLevelSet w₀ (n + 1) := by
  intro h
  have h1 : 0 ∈ natLevelSet w₀ 1 :=
    natLevelSet_subset_of_le (Nat.succ_le_succ (Nat.zero_le n)) h
  rcases h1 with ⟨k, _, hk⟩
  dsimp only at hk
  have : 0 < w₀ ^ k := by positivity
  omega

/-- For `2 ≤ w₀`, the minimal level-`n` element `(w₀ ^ ·)^[n] 0` lies outside level `n + 1`. -/
theorem iterate_pow_zero_notMem_succ {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (w₀ ^ ·)^[n] 0 ∉ natLevelSet w₀ (n + 1) := by
  intro h
  rcases mem_natLevelSet_iff.mp h with ⟨k, hk⟩
  rw [Function.iterate_succ_apply] at hk
  have h0 : w₀ ^ k = 0 := iterate_pow_injective hw n hk
  have : 0 < w₀ ^ k := by positivity
  omega

/-- For `2 ≤ w₀`, the exponential level sets form a strictly descending chain. -/
theorem natLevelSet_succ_ssubset {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    natLevelSet w₀ (n + 1) ⊂ natLevelSet w₀ n :=
  ssubset_iff_subset_ne.mpr ⟨natLevelSet_succ_subset w₀ n, fun hEq ↦
    iterate_pow_zero_notMem_succ hw n (hEq ▸ iterate_pow_mem_natLevelSet w₀ n 0)⟩

/-- For `2 ≤ w₀` and `m < n`, `natLevelSet w₀ n` is a strict subset of `natLevelSet w₀ m`. -/
theorem natLevelSet_ssubset_of_lt {w₀ m n : ℕ} (hw : 2 ≤ w₀) (h : m < n) :
    natLevelSet w₀ n ⊂ natLevelSet w₀ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  exact (natLevelSet_subset_of_le
    (Nat.add_le_add_right (Nat.le_add_right m k) 1)).trans_ssubset
    (natLevelSet_succ_ssubset hw m)

/-! ### Bundled Level Carrier `NatLevel`, Bijections, and Level Steps -/

/-- Bundled carrier type for the `n`-th base-`w₀` exponential level set `(w₀ ^ ·)^[n](ℕ)`. -/
@[ext]
structure NatLevel (w₀ n : ℕ) where
  /-- Underlying natural number in `natLevelSet w₀ n`. -/
  val : ℕ
  /-- Membership witness in `natLevelSet w₀ n`. -/
  mem : val ∈ natLevelSet w₀ n

/-- The underlying value projection `NatLevel.val` is injective. -/
theorem NatLevel.val_injective {w₀ n : ℕ} :
    Function.Injective (NatLevel.val : NatLevel w₀ n → ℕ) :=
  fun _ _ h ↦ NatLevel.ext h

/-- Canonical map sending `k : ℕ` to `(w₀ ^ ·)^[n] k` in `NatLevel w₀ n`. -/
def toNatLevel (w₀ n k : ℕ) : NatLevel w₀ n :=
  ⟨(w₀ ^ ·)^[n] k, iterate_pow_mem_natLevelSet w₀ n k⟩

@[simp]
theorem toNatLevel_val (w₀ n k : ℕ) : (toNatLevel w₀ n k).val = (w₀ ^ ·)^[n] k := by rfl

/-- Canonical inverse map sending `a : NatLevel w₀ n` to `(Nat.log w₀)^[n] a.val : ℕ`. -/
def ofNatLevel (w₀ n : ℕ) (a : NatLevel w₀ n) : ℕ :=
  (Nat.log w₀)^[n] a.val

theorem ofNatLevel_def (w₀ n : ℕ) (a : NatLevel w₀ n) :
    ofNatLevel w₀ n a = (Nat.log w₀)^[n] a.val := by rfl

@[simp]
theorem ofNatLevel_toNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    ofNatLevel w₀ n (toNatLevel w₀ n k) = k := by
  rw [ofNatLevel_def, toNatLevel_val, iterate_log_iterate_pow hw]

@[simp]
theorem toNatLevel_ofNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    toNatLevel w₀ n (ofNatLevel w₀ n a) = a := by
  ext
  rw [toNatLevel_val, ofNatLevel_def, iterate_pow_iterate_log_eq_self hw a.mem]

/-- Canonical bijection `ℕ ≃ NatLevel w₀ n` for `2 ≤ w₀`. -/
def natLevelEquiv {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) : ℕ ≃ NatLevel w₀ n where
  toFun := toNatLevel w₀ n
  invFun := ofNatLevel w₀ n
  left_inv := ofNatLevel_toNatLevel hw n
  right_inv := toNatLevel_ofNatLevel hw n

@[simp]
theorem natLevelEquiv_apply {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    natLevelEquiv hw n k = toNatLevel w₀ n k := by rfl

@[simp]
theorem natLevelEquiv_symm_apply {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    (natLevelEquiv hw n).symm a = ofNatLevel w₀ n a := by rfl

/-- Exponential level-raising step `a ↦ w₀ ^ a` from `NatLevel w₀ n` to `NatLevel w₀ (n + 1)`. -/
def NatLevel.stepE {w₀ n : ℕ} (a : NatLevel w₀ n) : NatLevel w₀ (n + 1) :=
  ⟨w₀ ^ a.val, pow_mem_natLevelSet_succ a.mem⟩

@[simp]
theorem NatLevel.stepE_val {w₀ n : ℕ} (a : NatLevel w₀ n) :
    (NatLevel.stepE a).val = w₀ ^ a.val := by rfl

@[simp]
theorem NatLevel.stepE_toNatLevel (w₀ n k : ℕ) :
    NatLevel.stepE (toNatLevel w₀ n k) = toNatLevel w₀ (n + 1) k := by
  ext
  simp [Function.iterate_succ_apply']

/-- Logarithmic level-lowering step `a ↦ Nat.log w₀ a` from `NatLevel w₀ (n + 1)` to
`NatLevel w₀ n`. -/
def NatLevel.stepL {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a : NatLevel w₀ (n + 1)) :
    NatLevel w₀ n :=
  ⟨Nat.log w₀ a.val, log_mem_natLevelSet hw a.mem⟩

@[simp]
theorem NatLevel.stepL_val {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a : NatLevel w₀ (n + 1)) :
    (NatLevel.stepL hw a).val = Nat.log w₀ a.val := by rfl

@[simp]
theorem NatLevel.stepL_stepE {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a : NatLevel w₀ n) :
    NatLevel.stepL hw (NatLevel.stepE a) = a := by
  ext
  rw [NatLevel.stepL_val, NatLevel.stepE_val, Nat.log_pow hw]

@[simp]
theorem NatLevel.stepE_stepL {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a : NatLevel w₀ (n + 1)) :
    NatLevel.stepE (NatLevel.stepL hw a) = a := by
  ext
  rw [NatLevel.stepE_val, NatLevel.stepL_val, pow_log_eq_self_of_succ hw a.mem]

/-- Subset inclusion `NatLevel w₀ (n + 1) ↪ NatLevel w₀ n`. -/
def NatLevel.castPred {w₀ n : ℕ} (a : NatLevel w₀ (n + 1)) : NatLevel w₀ n :=
  ⟨a.val, natLevelSet_succ_subset w₀ n a.mem⟩

@[simp]
theorem NatLevel.castPred_val {w₀ n : ℕ} (a : NatLevel w₀ (n + 1)) :
    (NatLevel.castPred a).val = a.val := by rfl

/-- The subset inclusion `NatLevel.castPred` is injective. -/
theorem NatLevel.castPred_injective {w₀ n : ℕ} :
    Function.Injective (NatLevel.castPred (w₀ := w₀) (n := n)) :=
  fun _ _ h ↦ NatLevel.ext (by simpa [NatLevel.castPred_val] using congrArg NatLevel.val h)

/-! ### Commutative Hyperoperations and Transport Laws -/

/-- Recursive sequence of base-`w₀` commutative hyperoperations on `ℕ`, starting with addition at
level `0` and multiplication at level `1`, and conjugating by `w₀ ^ ·` and `Nat.log w₀` at higher
levels. -/
def commHyperop (w₀ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0 => (· + ·)
  | 1 => (· * ·)
  | n + 2 => fun a b ↦ w₀ ^ commHyperop w₀ (n + 1) (Nat.log w₀ a) (Nat.log w₀ b)

@[simp]
theorem commHyperop_zero (w₀ a b : ℕ) : commHyperop w₀ 0 a b = a + b := by rfl

@[simp]
theorem commHyperop_one (w₀ a b : ℕ) : commHyperop w₀ 1 a b = a * b := by rfl

theorem commHyperop_add_two (w₀ n a b : ℕ) :
    commHyperop w₀ (n + 2) a b =
      w₀ ^ commHyperop w₀ (n + 1) (Nat.log w₀ a) (Nat.log w₀ b) := by rfl

/-- Multiplicative rule of exponents on `natLevelSet w₀ 1`:
`a * b = w₀ ^ (Nat.log w₀ a + Nat.log w₀ b)`. -/
theorem mul_eq_pow_log_add {w₀ : ℕ} (hw : 2 ≤ w₀) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ 1) (hb : b ∈ natLevelSet w₀ 1) :
    a * b = w₀ ^ (Nat.log w₀ a + Nat.log w₀ b) := by
  rcases ha with ⟨x, _, rfl⟩
  rcases hb with ⟨y, _, rfl⟩
  rw [Nat.log_pow hw, Nat.log_pow hw, pow_add]

/-- Conjugation step: `commHyperop w₀ (n + 1)` on exponentiated level-`n` inputs equals the
exponential of `commHyperop w₀ n`. -/
theorem commHyperop_succ_pow {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    commHyperop w₀ (n + 1) (w₀ ^ a) (w₀ ^ b) = w₀ ^ commHyperop w₀ n a b := by
  cases n with
  | zero =>
    have hm := mul_eq_pow_log_add hw (pow_mem_natLevelSet_succ ha) (pow_mem_natLevelSet_succ hb)
    rw [commHyperop_one, commHyperop_zero]
    simpa only [Nat.log_pow hw] using hm
  | succ n =>
    rw [commHyperop_add_two, Nat.log_pow hw, Nat.log_pow hw]

/-- Logarithmic reduction of `commHyperop w₀ (n + 1)` on `natLevelSet w₀ (n + 1)`. -/
theorem commHyperop_succ_step {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ (n + 1)) (hb : b ∈ natLevelSet w₀ (n + 1)) :
    commHyperop w₀ (n + 1) a b = w₀ ^ commHyperop w₀ n (Nat.log w₀ a) (Nat.log w₀ b) := by
  have ha' := log_mem_natLevelSet hw ha
  have hb' := log_mem_natLevelSet hw hb
  calc
    commHyperop w₀ (n + 1) a b
        = commHyperop w₀ (n + 1) (w₀ ^ Nat.log w₀ a) (w₀ ^ Nat.log w₀ b) := by
          rw [pow_log_eq_self_of_succ hw ha, pow_log_eq_self_of_succ hw hb]
    _ = w₀ ^ commHyperop w₀ n (Nat.log w₀ a) (Nat.log w₀ b) :=
          commHyperop_succ_pow hw n ha' hb'

/-- Level-`n` addition transport: `commHyperop w₀ n` intertwines `(w₀ ^ ·)^[n]` with `+`. -/
theorem commHyperop_iterate_pow {w₀ : ℕ} (hw : 2 ≤ w₀) (n x y : ℕ) :
    commHyperop w₀ n ((w₀ ^ ·)^[n] x) ((w₀ ^ ·)^[n] y) = (w₀ ^ ·)^[n] (x + y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply',
      commHyperop_succ_pow hw n (iterate_pow_mem_natLevelSet w₀ n x)
        (iterate_pow_mem_natLevelSet w₀ n y), ih]

/-- Level-`n` multiplication transport: `commHyperop w₀ (n + 1)` intertwines `(w₀ ^ ·)^[n]`
with `*`. -/
theorem commHyperop_succ_iterate_pow {w₀ : ℕ} (hw : 2 ≤ w₀) (n x y : ℕ) :
    commHyperop w₀ (n + 1) ((w₀ ^ ·)^[n] x) ((w₀ ^ ·)^[n] y) = (w₀ ^ ·)^[n] (x * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', commHyperop_add_two, Nat.log_pow hw, Nat.log_pow hw, ih]

/-- Closure of `natLevelSet w₀ n` under `commHyperop w₀ n`. -/
theorem commHyperop_mem_natLevelSet {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    commHyperop w₀ n a b ∈ natLevelSet w₀ n := by
  rcases mem_natLevelSet_iff.mp ha with ⟨x, rfl⟩
  rcases mem_natLevelSet_iff.mp hb with ⟨y, rfl⟩
  rw [commHyperop_iterate_pow hw n x y]
  exact iterate_pow_mem_natLevelSet w₀ n (x + y)

/-- Closure of `natLevelSet w₀ n` under `commHyperop w₀ (n + 1)`. -/
theorem commHyperop_succ_mem_natLevelSet {w₀ : ℕ} (hw : 2 ≤ w₀) {n a b : ℕ}
    (ha : a ∈ natLevelSet w₀ n) (hb : b ∈ natLevelSet w₀ n) :
    commHyperop w₀ (n + 1) a b ∈ natLevelSet w₀ n := by
  rcases mem_natLevelSet_iff.mp ha with ⟨x, rfl⟩
  rcases mem_natLevelSet_iff.mp hb with ⟨y, rfl⟩
  rw [commHyperop_succ_iterate_pow hw n x y]
  exact iterate_pow_mem_natLevelSet w₀ n (x * y)

/-! ### Order and Commutative Semiring Structure on `NatLevel` -/

instance instLinearOrderNatLevel {w₀ n : ℕ} : LinearOrder (NatLevel w₀ n) :=
  LinearOrder.lift' NatLevel.val NatLevel.val_injective

@[simp]
theorem NatLevel.le_iff {w₀ n : ℕ} (a b : NatLevel w₀ n) : a ≤ b ↔ a.val ≤ b.val := by rfl

@[simp]
theorem NatLevel.lt_iff {w₀ n : ℕ} (a b : NatLevel w₀ n) : a < b ↔ a.val < b.val := by rfl

instance instZeroNatLevel {w₀ n : ℕ} : Zero (NatLevel w₀ n) where
  zero := toNatLevel w₀ n 0

instance instOneNatLevel {w₀ n : ℕ} : One (NatLevel w₀ n) where
  one := toNatLevel w₀ n 1

@[simp]
theorem NatLevel.zero_val {w₀ n : ℕ} : ((0 : NatLevel w₀ n).val) = (w₀ ^ ·)^[n] 0 := by rfl

@[simp]
theorem NatLevel.one_val {w₀ n : ℕ} : ((1 : NatLevel w₀ n).val) = (w₀ ^ ·)^[n] 1 := by rfl

@[simp]
theorem toNatLevel_zero {w₀ n : ℕ} : toNatLevel w₀ n 0 = (0 : NatLevel w₀ n) := by rfl

@[simp]
theorem toNatLevel_one {w₀ n : ℕ} : toNatLevel w₀ n 1 = (1 : NatLevel w₀ n) := by rfl

/-- The multiplicative identity at level `n` coincides in `ℕ` with the additive identity at
level `n + 1`. -/
theorem natLevel_one_eq_next_zero {w₀ n : ℕ} :
    ((1 : NatLevel w₀ n).val) = (0 : NatLevel w₀ (n + 1)).val := by
  rw [NatLevel.one_val, NatLevel.zero_val, Function.iterate_succ_apply]
  simp

section SemiringStructure

variable {w₀ : ℕ} [Fact (2 ≤ w₀)] {n : ℕ}

instance instAddNatLevel : Add (NatLevel w₀ n) where
  add a b := ⟨commHyperop w₀ n a.val b.val, commHyperop_mem_natLevelSet Fact.out a.mem b.mem⟩

instance instMulNatLevel : Mul (NatLevel w₀ n) where
  mul a b :=
    ⟨commHyperop w₀ (n + 1) a.val b.val, commHyperop_succ_mem_natLevelSet Fact.out a.mem b.mem⟩

@[simp]
theorem NatLevel.add_val (a b : NatLevel w₀ n) :
    (a + b).val = commHyperop w₀ n a.val b.val := by rfl

@[simp]
theorem NatLevel.mul_val (a b : NatLevel w₀ n) :
    (a * b).val = commHyperop w₀ (n + 1) a.val b.val := by rfl

@[simp]
theorem toNatLevel_add (x y : ℕ) :
    toNatLevel w₀ n (x + y) = toNatLevel w₀ n x + toNatLevel w₀ n y := by
  ext
  exact (commHyperop_iterate_pow Fact.out n x y).symm

@[simp]
theorem toNatLevel_mul (x y : ℕ) :
    toNatLevel w₀ n (x * y) = toNatLevel w₀ n x * toNatLevel w₀ n y := by
  ext
  exact (commHyperop_succ_iterate_pow Fact.out n x y).symm

theorem ofNatLevel_injective : Function.Injective (ofNatLevel (w₀ := w₀) n) :=
  (natLevelEquiv Fact.out n).symm.injective

theorem ofNatLevel_zero : ofNatLevel w₀ n (0 : NatLevel w₀ n) = 0 := by
  rw [← toNatLevel_zero, ofNatLevel_toNatLevel Fact.out n 0]

theorem ofNatLevel_one : ofNatLevel w₀ n (1 : NatLevel w₀ n) = 1 := by
  rw [← toNatLevel_one, ofNatLevel_toNatLevel Fact.out n 1]

theorem ofNatLevel_add (a b : NatLevel w₀ n) :
    ofNatLevel w₀ n (a + b) = ofNatLevel w₀ n a + ofNatLevel w₀ n b := by
  have hw : 2 ≤ w₀ := Fact.out
  conv_lhs => rw [← toNatLevel_ofNatLevel hw n a, ← toNatLevel_ofNatLevel hw n b]
  rw [← toNatLevel_add, ofNatLevel_toNatLevel hw]

theorem ofNatLevel_mul (a b : NatLevel w₀ n) :
    ofNatLevel w₀ n (a * b) = ofNatLevel w₀ n a * ofNatLevel w₀ n b := by
  have hw : 2 ≤ w₀ := Fact.out
  conv_lhs => rw [← toNatLevel_ofNatLevel hw n a, ← toNatLevel_ofNatLevel hw n b]
  rw [← toNatLevel_mul, ofNatLevel_toNatLevel hw]

/-- For `2 ≤ w₀`, `NatLevel w₀ n` is a commutative semiring under `commHyperop w₀ n` and
`commHyperop w₀ (n + 1)`. -/
instance instCommSemiringNatLevel : CommSemiring (NatLevel w₀ n) where
  add := (· + ·)
  add_assoc a b c := ofNatLevel_injective (by simp [ofNatLevel_add, Nat.add_assoc])
  zero := 0
  zero_add a := ofNatLevel_injective (by simp [ofNatLevel_add, ofNatLevel_zero])
  add_zero a := ofNatLevel_injective (by simp [ofNatLevel_add, ofNatLevel_zero])
  nsmul := nsmulRec
  add_comm a b := ofNatLevel_injective (by simp [ofNatLevel_add, Nat.add_comm])
  mul := (· * ·)
  left_distrib a b c := ofNatLevel_injective (by
    simp [ofNatLevel_add, ofNatLevel_mul, Nat.mul_add])
  right_distrib a b c := ofNatLevel_injective (by
    simp [ofNatLevel_add, ofNatLevel_mul, Nat.add_mul])
  zero_mul a := ofNatLevel_injective (by simp [ofNatLevel_mul, ofNatLevel_zero])
  mul_zero a := ofNatLevel_injective (by simp [ofNatLevel_mul, ofNatLevel_zero])
  mul_assoc a b c := ofNatLevel_injective (by simp [ofNatLevel_mul, Nat.mul_assoc])
  one := 1
  one_mul a := ofNatLevel_injective (by simp [ofNatLevel_mul, ofNatLevel_one])
  mul_one a := ofNatLevel_injective (by simp [ofNatLevel_mul, ofNatLevel_one])
  mul_comm a b := ofNatLevel_injective (by simp [ofNatLevel_mul, Nat.mul_comm])
  natCast := toNatLevel w₀ n
  natCast_zero := rfl
  natCast_succ k := toNatLevel_add k 1
  npow := npowRec

theorem toNatLevel_nsmul (k x : ℕ) :
    toNatLevel w₀ n (k * x) = k • toNatLevel w₀ n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, toNatLevel_add, ih, add_nsmul, one_nsmul]

theorem toNatLevel_npow (x k : ℕ) :
    toNatLevel w₀ n (x ^ k) = (toNatLevel w₀ n x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, toNatLevel_mul, ih, pow_succ]

end SemiringStructure

/-- Canonical semiring isomorphism `ℕ ≃+* NatLevel w₀ n` generated by `(w₀ ^ ·)^[n]`. -/
def natLevelRingEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] : ℕ ≃+* NatLevel w₀ n where
  toEquiv := natLevelEquiv Fact.out n
  map_mul' := toNatLevel_mul
  map_add' := toNatLevel_add

theorem natLevelRingEquiv_apply (w₀ n : ℕ) [Fact (2 ≤ w₀)] (k : ℕ) :
    natLevelRingEquiv w₀ n k = toNatLevel w₀ n k := by rfl

@[simp]
theorem natLevelRingEquiv_symm_apply (w₀ n : ℕ) [Fact (2 ≤ w₀)] (a : NatLevel w₀ n) :
    (natLevelRingEquiv w₀ n).symm a = ofNatLevel w₀ n a := by rfl

/-! ### Strict Ordered Semiring and Additive Cancellation on `NatLevel` -/

section SemiringOrder

variable {w₀ : ℕ} [Fact (2 ≤ w₀)] {n : ℕ}

theorem toNatLevel_strictMono : StrictMono (toNatLevel w₀ n) := fun x y hxy ↦ by
  simpa [NatLevel.lt_iff, toNatLevel_val] using iterate_pow_strictMono Fact.out n hxy

theorem toNatLevel_lt_iff (x y : ℕ) : toNatLevel w₀ n x < toNatLevel w₀ n y ↔ x < y :=
  toNatLevel_strictMono.lt_iff_lt

theorem toNatLevel_le_iff (x y : ℕ) : toNatLevel w₀ n x ≤ toNatLevel w₀ n y ↔ x ≤ y :=
  toNatLevel_strictMono.le_iff_le

theorem ofNatLevel_strictMono : StrictMono (ofNatLevel (w₀ := w₀) n) := by
  intro a b hab
  have hw : 2 ≤ w₀ := Fact.out
  rw [← toNatLevel_ofNatLevel hw n a, ← toNatLevel_ofNatLevel hw n b] at hab
  exact (toNatLevel_lt_iff _ _).mp hab

theorem ofNatLevel_lt_iff (a b : NatLevel w₀ n) :
    ofNatLevel w₀ n a < ofNatLevel w₀ n b ↔ a < b :=
  ofNatLevel_strictMono.lt_iff_lt

theorem ofNatLevel_le_iff (a b : NatLevel w₀ n) :
    ofNatLevel w₀ n a ≤ ofNatLevel w₀ n b ↔ a ≤ b :=
  ofNatLevel_strictMono.le_iff_le

instance instIsStrictOrderedRingNatLevel : IsStrictOrderedRing (NatLevel w₀ n) :=
  Function.Injective.isStrictOrderedRing (ofNatLevel w₀ n)
    ofNatLevel_zero ofNatLevel_one ofNatLevel_add ofNatLevel_mul
    (fun {a b} ↦ ofNatLevel_le_iff a b)
    (fun {a b} ↦ ofNatLevel_lt_iff a b)

instance instIsCancelAddNatLevel : IsCancelAdd (NatLevel w₀ n) where
  add_left_cancel a b c h := by
    have h' := congrArg (ofNatLevel w₀ n) h
    rw [ofNatLevel_add, ofNatLevel_add] at h'
    exact ofNatLevel_injective (Nat.add_left_cancel h')
  add_right_cancel a b c h := by
    have h' := congrArg (ofNatLevel w₀ n) h
    rw [ofNatLevel_add, ofNatLevel_add] at h'
    exact ofNatLevel_injective (Nat.add_right_cancel h')

end SemiringOrder

end Order
