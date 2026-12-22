module

public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Meromorphic.Order

/-!
# Filtered, Restricted, and Ramified Logarithmic Counting Functions

This module provides divisor-filtering operations and restricted/ramified Nevanlinna logarithmic
counting functions built directly on Mathlib's `Function.locallyFinsuppWithin.logCounting` and
`ValueDistribution.truncatedLogCounting`.

## Main declarations

- `ValueDistribution.filterDivisor`: restricts a locally finitely supported function by a pointwise
  predicate `P : X → Y → Prop`.
- `ValueDistribution.valueDivisor`: unified non-negative divisor of `a`-points (`a : WithTop ℂ`)
  of `f : ℂ → ℂ` (poles when `a = ⊤`, zeros of `f - a₀` when `a = ↑a₀`).
- `ValueDistribution.valueMultiplicity`: natural-number multiplicity of `z` as an `a`-point of `f`.
- `ValueDistribution.restrictedLogCounting`, `ValueDistribution.restrictedTruncatedLogCounting`:
  integrated logarithmic counting functions `N(r, a; f | P)` and `N̄(r, a; f | P)` restricted to
  `a`-points whose multiplicity satisfies `P : ℕ → Prop`.
- `ValueDistribution.truncatedTwoLogCounting`: 2-truncated counting function
  `N₂(r, a; f) = N̄(r, a; f) + N̄(r, a; f | ≥ 2)`.
- `ValueDistribution.ramificationLogCounting`, `ValueDistribution.ramificationTruncatedLogCounting`:
  integrated counting functions `N₀(r, 0; f', A)` and `N̄₀(r, 0; f', A)` of zeros of `deriv f`
  occurring at points that are neither poles of `f` nor `a`-points of `f` for `a ∈ A`.
- `ValueDistribution.derivZeroOffLogCounting`: integrated counting function
  `N(r, 0; f^(k) | f ≠ 0)` of zeros of `iteratedDeriv k f` at points that are neither zeros nor
  poles of `f`.

Standard Nevanlinna truncated and restricted counting functions (Hayman, *Meromorphic Functions*,
Oxford, 1964; Lahiri–Dewan, *Kodai Math. J.* 26 (2003), 95–100; Lahiri–Sarkar, *JIPAM* 5 (2004));

## References

* Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
  Sharing Two Sets*, arXiv:2103.03630 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Function.locallyFinsuppWithin MeromorphicOn Metric Real Set

namespace ValueDistribution

/-! ### Pointwise Filtering of Locally Finitely Supported Divisors -/

/-- Filter a locally finitely supported function `D : locallyFinsuppWithin U Y` by a pointwise
predicate `P : X → Y → Prop`, keeping `D z` where `P z (D z)` holds and setting it to `0`
elsewhere. -/
noncomputable def filterDivisor {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    (D : locallyFinsuppWithin U Y) (P : X → Y → Prop) : locallyFinsuppWithin U Y := by
  classical
  refine
    { toFun := fun z ↦ if P z (D z) then D z else 0
      supportWithinDomain' := ?_
      supportLocallyFiniteWithinDomain' := ?_ }
  · intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    have hDz : D z ≠ 0 := fun h ↦ by simp [h] at hz
    exact D.supportWithinDomain' hDz
  · intro z hz
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z hz
    refine ⟨t, ht, hfin.subset ?_⟩
    intro w hw
    refine ⟨hw.1, ?_⟩
    have hw2 := hw.2
    simp only [Function.mem_support, ne_eq] at hw2 ⊢
    exact fun h ↦ by
      have h' : D w = 0 := h
      simp [h'] at hw2

theorem filterDivisor_def {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    (D : locallyFinsuppWithin U Y) (P : X → Y → Prop) :
    (filterDivisor D P : X → Y) = fun z ↦ by classical exact if P z (D z) then D z else 0 := by
  classical
  rfl

@[simp] theorem filterDivisor_apply {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    (D : locallyFinsuppWithin U Y) (P : X → Y → Prop) [DecidablePred fun z ↦ P z (D z)] (z : X) :
    filterDivisor D P z = if P z (D z) then D z else 0 := by
  rw [congrFun (filterDivisor_def D P) z]
  split_ifs <;> rfl

theorem filterDivisor_apply_of_pos {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    {D : locallyFinsuppWithin U Y} {P : X → Y → Prop} {z : X} (h : P z (D z)) :
    filterDivisor D P z = D z := by
  classical
  simp [filterDivisor_apply, h]

theorem filterDivisor_apply_of_neg {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    {D : locallyFinsuppWithin U Y} {P : X → Y → Prop} {z : X} (h : ¬ P z (D z)) :
    filterDivisor D P z = 0 := by
  classical
  simp [filterDivisor_apply, h]

theorem filterDivisor_nonneg {X Y : Type*} [TopologicalSpace X] [Zero Y] [Preorder Y] {U : Set X}
    {D : locallyFinsuppWithin U Y} (hD : 0 ≤ D) (P : X → Y → Prop) :
    0 ≤ filterDivisor D P := by
  intro z
  classical
  rw [filterDivisor_apply]
  split_ifs
  · exact hD z
  · exact le_rfl

theorem filterDivisor_le {X Y : Type*} [TopologicalSpace X] [Zero Y] [Preorder Y] {U : Set X}
    {D : locallyFinsuppWithin U Y} (hD : 0 ≤ D) (P : X → Y → Prop) :
    filterDivisor D P ≤ D := by
  intro z
  classical
  rw [filterDivisor_apply]
  split_ifs
  · exact le_rfl
  · exact hD z

theorem filterDivisor_mono_pred {X Y : Type*} [TopologicalSpace X] [Zero Y] [Preorder Y]
    {U : Set X} {D : locallyFinsuppWithin U Y} (hD : 0 ≤ D) {P Q : X → Y → Prop}
    (hPQ : ∀ z, P z (D z) → Q z (D z)) :
    filterDivisor D P ≤ filterDivisor D Q := by
  intro z
  classical
  rw [filterDivisor_apply, filterDivisor_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (hPQ z h1)).elim
  · exact hD z
  · exact le_rfl

theorem filterDivisor_add_compl {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y] {U : Set X}
    (D : locallyFinsuppWithin U Y) (P : X → Y → Prop) :
    filterDivisor D P + filterDivisor D (fun z y ↦ ¬ P z y) = D := by
  ext z
  classical
  simp only [coe_add, Pi.add_apply, filterDivisor_apply]
  split_ifs <;> simp

theorem filterDivisor_congr_pred {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}
    {D : locallyFinsuppWithin U Y} {P Q : X → Y → Prop}
    (hPQ : ∀ z, D z ≠ 0 → (P z (D z) ↔ Q z (D z))) :
    filterDivisor D P = filterDivisor D Q := by
  ext z
  classical
  simp only [filterDivisor_apply]
  by_cases hDz : D z = 0
  · simp [hDz]
  · simp [hPQ z hDz]

/-! ### Unified `a`-Point Divisor and Multiplicity -/

/-- The non-negative divisor of `a`-points of `f : ℂ → ℂ` on `ℂ`: the pole divisor
`(divisor f univ)⁻` when `a = ⊤`, and the zero divisor `(divisor (f · - a₀) univ)⁺` when
`a = ↑a₀`. -/
noncomputable def valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) : locallyFinsupp ℂ ℤ :=
  a.recTopCoe (divisor f Set.univ)⁻ (fun a₀ ↦ (divisor (f · - a₀) Set.univ)⁺)

@[simp] theorem valueDivisor_top (f : ℂ → ℂ) :
    valueDivisor f ⊤ = (divisor f Set.univ)⁻ := by rfl

@[simp] theorem valueDivisor_coe (f : ℂ → ℂ) (a₀ : ℂ) :
    valueDivisor f a₀ = (divisor (f · - a₀) Set.univ)⁺ := by rfl

theorem valueDivisor_zero (f : ℂ → ℂ) :
    valueDivisor f 0 = (divisor f Set.univ)⁺ := by
  have h : (fun z ↦ f z - (0 : ℂ)) = f := by ext z; simp
  change (divisor (fun z ↦ f z - (0 : ℂ)) Set.univ)⁺ = (divisor f Set.univ)⁺
  rw [h]

theorem valueDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ valueDivisor f a := by
  cases a with
  | top => exact negPart_nonneg _
  | coe a₀ => exact posPart_nonneg _

theorem logCounting_valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).logCounting = logCounting f a := by
  cases a with
  | top => rfl
  | coe a₀ => rfl

theorem logCounting_valueDivisor_truncate₁ (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).truncate₁.logCounting = truncatedLogCounting f a := by
  cases a with
  | top => rfl
  | coe a₀ => rfl

theorem valueDivisor_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) :
    valueDivisor f a = valueDivisor g a := by
  cases a with
  | top =>
    simp only [valueDivisor_top]
    congr 1
    exact divisor_congr_codiscreteWithin (hfg.mono (by simp)) isOpen_univ
  | coe a₀ =>
    simp only [valueDivisor_coe]
    congr 1
    exact divisor_congr_codiscreteWithin
      (hfg.mono fun z hz ↦ by simp [hz]) isOpen_univ

/-- The natural-number multiplicity of `z : ℂ` as an `a`-point of `f : ℂ → ℂ`. Equals `0` if `z`
is not an `a`-point of `f` (or if `f - a` vanishes identically on a neighborhood of `z`). -/
noncomputable def valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) : ℕ :=
  (valueDivisor f a z).toNat

theorem valueMultiplicity_def (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = (valueDivisor f a z).toNat := by rfl

@[simp] theorem natCast_valueMultiplicity (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    (valueMultiplicity f a z : ℤ) = valueDivisor f a z :=
  Int.toNat_of_nonneg (valueDivisor_nonneg f a z)

theorem valueMultiplicity_top (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f ⊤ z = (-(divisor f Set.univ z)).toNat := by
  simp only [valueMultiplicity_def, valueDivisor_top, negPart_def,
    locallyFinsuppWithin.max_apply, coe_neg, Pi.neg_apply, coe_zero, Pi.zero_apply]
  omega

theorem valueMultiplicity_zero (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f 0 z = (divisor f Set.univ z).toNat := by
  simp only [valueMultiplicity_def, valueDivisor_zero, posPart_def,
    locallyFinsuppWithin.max_apply, coe_zero, Pi.zero_apply]
  omega

theorem valueMultiplicity_coe (f : ℂ → ℂ) (a₀ z : ℂ) :
    valueMultiplicity f a₀ z = (divisor (f · - a₀) Set.univ z).toNat := by
  simp only [valueMultiplicity_def, valueDivisor_coe, posPart_def,
    locallyFinsuppWithin.max_apply, coe_zero, Pi.zero_apply]
  omega

theorem valueMultiplicity_pos_iff (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    0 < valueMultiplicity f a z ↔ 0 < valueDivisor f a z := by
  have h := natCast_valueMultiplicity f a z
  omega

theorem valueMultiplicity_eq_zero_iff (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = 0 ↔ valueDivisor f a z = 0 := by
  have h := natCast_valueMultiplicity f a z
  omega

theorem valueMultiplicity_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (z : ℂ) :
    valueMultiplicity f a z = valueMultiplicity g a z := by
  rw [valueMultiplicity_def, valueMultiplicity_def, valueDivisor_congr_codiscrete hfg a]

theorem valueMultiplicity_inv_top (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f⁻¹ ⊤ z = valueMultiplicity f 0 z := by
  rw [valueMultiplicity_top, valueMultiplicity_zero, divisor_inv]
  simp

theorem valueMultiplicity_inv_zero (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f⁻¹ 0 z = valueMultiplicity f ⊤ z := by
  rw [valueMultiplicity_zero, valueMultiplicity_top, divisor_inv]
  simp

/-! ### Restricted, 2-Truncated, and Ramified Counting Functions -/

/-- The integrated logarithmic counting function `N(r, a; f | P)` of `a`-points of `f` whose
multiplicity `m ≥ 1` satisfies `P m`, counted with multiplicity. -/
noncomputable def restrictedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) : ℝ → ℝ :=
  (filterDivisor (valueDivisor f a) (fun _ y ↦ P y.toNat)).logCounting

theorem restrictedLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    restrictedLogCounting f a P =
      (filterDivisor (valueDivisor f a) (fun _ y ↦ P y.toNat)).logCounting := by rfl

/-- The reduced integrated logarithmic counting function `N̄(r, a; f | P)` of `a`-points of `f`
whose multiplicity `m ≥ 1` satisfies `P m`, each point counted once. -/
noncomputable def restrictedTruncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) : ℝ → ℝ :=
  (filterDivisor (valueDivisor f a) (fun _ y ↦ P y.toNat)).truncate₁.logCounting

theorem restrictedTruncatedLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) :
    restrictedTruncatedLogCounting f a P =
      (filterDivisor (valueDivisor f a) (fun _ y ↦ P y.toNat)).truncate₁.logCounting := by rfl

theorem restrictedLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ restrictedLogCounting f a P r :=
  locallyFinsuppWithin.logCounting_nonneg (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

theorem restrictedTruncatedLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ restrictedTruncatedLogCounting f a P r :=
  logCounting_truncate_nonneg (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

theorem restrictedTruncatedLogCounting_le_restrictedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) {r : ℝ} (hr : 1 ≤ r) :
    restrictedTruncatedLogCounting f a P r ≤ restrictedLogCounting f a P r :=
  logCounting_truncate_le _ hr

theorem restrictedLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop)
    {r : ℝ} (hr : 1 ≤ r) :
    restrictedLogCounting f a P r ≤ logCounting f a r := by
  rw [restrictedLogCounting_def, ← logCounting_valueDivisor]
  exact logCounting_le (filterDivisor_le (valueDivisor_nonneg f a) _) hr

theorem restrictedTruncatedLogCounting_le_truncatedLogCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    (P : ℕ → Prop) {r : ℝ} (hr : 1 ≤ r) :
    restrictedTruncatedLogCounting f a P r ≤ truncatedLogCounting f a r := by
  rw [restrictedTruncatedLogCounting_def, ← logCounting_valueDivisor_truncate₁]
  exact logCounting_le (truncate_mono 1 zero_le_one (filterDivisor_le (valueDivisor_nonneg f a) _))
    hr

theorem restrictedLogCounting_add_compl (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℕ → Prop) (r : ℝ) :
    restrictedLogCounting f a P r + restrictedLogCounting f a (fun m ↦ ¬ P m) r =
      logCounting f a r := by
  rw [restrictedLogCounting_def, restrictedLogCounting_def, ← Pi.add_apply, ← map_add,
    filterDivisor_add_compl, logCounting_valueDivisor]

theorem restrictedLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (P : ℕ → Prop) :
    restrictedLogCounting f a P = restrictedLogCounting g a P := by
  rw [restrictedLogCounting_def, restrictedLogCounting_def, valueDivisor_congr_codiscrete hfg a]

theorem restrictedTruncatedLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (P : ℕ → Prop) :
    restrictedTruncatedLogCounting f a P = restrictedTruncatedLogCounting g a P := by
  rw [restrictedTruncatedLogCounting_def, restrictedTruncatedLogCounting_def,
    valueDivisor_congr_codiscrete hfg a]

/-- The 2-truncated logarithmic counting function `N₂(r, a; f)`, counting each `a`-point of
multiplicity `m` with weight `min m 2`. -/
noncomputable def truncatedTwoLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  ((valueDivisor f a).truncate 2 (by norm_num)).logCounting

theorem truncatedTwoLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    truncatedTwoLogCounting f a =
      ((valueDivisor f a).truncate 2 (by norm_num)).logCounting := by rfl

theorem truncatedTwoLogCounting_eq_add (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    truncatedTwoLogCounting f a r =
      truncatedLogCounting f a r + restrictedTruncatedLogCounting f a (fun m ↦ 2 ≤ m) r := by
  rw [truncatedTwoLogCounting_def, ← logCounting_valueDivisor_truncate₁,
    restrictedTruncatedLogCounting_def, ← Pi.add_apply, ← map_add]
  refine congrFun (congrArg locallyFinsuppWithin.logCounting ?_) r
  ext z
  have hnn : 0 ≤ valueDivisor f a z := valueDivisor_nonneg f a z
  classical
  simp only [coe_add, Pi.add_apply, truncate_apply, filterDivisor_apply]
  split_ifs <;> omega

theorem truncatedTwoLogCounting_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ truncatedTwoLogCounting f a r :=
  locallyFinsuppWithin.logCounting_nonneg
    (truncate_nonneg 2 (by norm_num) (valueDivisor_nonneg f a)) hr

theorem truncatedTwoLogCounting_le_two_mul_truncated (f : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedTwoLogCounting f a r ≤ 2 * truncatedLogCounting f a r := by
  rw [truncatedTwoLogCounting_eq_add]
  linarith [restrictedTruncatedLogCounting_le_truncatedLogCounting f a (fun m ↦ 2 ≤ m) hr]

theorem truncatedTwoLogCounting_le_logCounting (f : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedTwoLogCounting f a r ≤ logCounting f a r := by
  rw [truncatedTwoLogCounting_def, ← logCounting_valueDivisor]
  exact logCounting_le (truncate_le _ 2 (by norm_num)) hr

/-- The ramification counting function `N₀(r, 0; f', A)`, counting (with multiplicity) the zeros
of `deriv f` at points that are neither poles of `f` nor `a`-points of `f` for any `a ∈ A`. -/
noncomputable def ramificationLogCounting (f : ℂ → ℂ) (A : Finset ℂ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor (deriv f) 0)
    (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧ ∀ a ∈ A, valueDivisor f a z = 0)).logCounting

theorem ramificationLogCounting_def (f : ℂ → ℂ) (A : Finset ℂ) :
    ramificationLogCounting f A =
      (filterDivisor (valueDivisor (deriv f) 0)
        (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧ ∀ a ∈ A, valueDivisor f a z = 0)).logCounting := by
  rfl

/-- The reduced ramification counting function `N̄₀(r, 0; f', A)`, counting (each once) the zeros
of `deriv f` at points that are neither poles of `f` nor `a`-points of `f` for any `a ∈ A`. -/
noncomputable def ramificationTruncatedLogCounting (f : ℂ → ℂ) (A : Finset ℂ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor (deriv f) 0)
    (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧ ∀ a ∈ A, valueDivisor f a z = 0)).truncate₁.logCounting

theorem ramificationTruncatedLogCounting_def (f : ℂ → ℂ) (A : Finset ℂ) :
    ramificationTruncatedLogCounting f A =
      (filterDivisor (valueDivisor (deriv f) 0)
        (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧
          ∀ a ∈ A, valueDivisor f a z = 0)).truncate₁.logCounting := by
  rfl

theorem ramificationLogCounting_nonneg (f : ℂ → ℂ) (A : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ ramificationLogCounting f A r :=
  locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valueDivisor_nonneg (deriv f) 0) _) hr

theorem ramificationTruncatedLogCounting_nonneg (f : ℂ → ℂ) (A : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ ramificationTruncatedLogCounting f A r :=
  logCounting_truncate_nonneg (filterDivisor_nonneg (valueDivisor_nonneg (deriv f) 0) _) hr

theorem ramificationTruncatedLogCounting_le_ramificationLogCounting (f : ℂ → ℂ) (A : Finset ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    ramificationTruncatedLogCounting f A r ≤ ramificationLogCounting f A r :=
  logCounting_truncate_le _ hr

/-- The counting function `N(r, 0; f^(k) | f ≠ 0)` of zeros of `iteratedDeriv k f` (with
multiplicity) at points that are neither zeros nor poles of `f`. -/
noncomputable def derivZeroOffLogCounting (f : ℂ → ℂ) (k : ℕ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor (iteratedDeriv k f) 0)
    (fun z _ ↦ valueDivisor f 0 z = 0 ∧ valueDivisor f ⊤ z = 0)).logCounting

theorem derivZeroOffLogCounting_def (f : ℂ → ℂ) (k : ℕ) :
    derivZeroOffLogCounting f k =
      (filterDivisor (valueDivisor (iteratedDeriv k f) 0)
        (fun z _ ↦ valueDivisor f 0 z = 0 ∧ valueDivisor f ⊤ z = 0)).logCounting := by rfl

theorem derivZeroOffLogCounting_nonneg (f : ℂ → ℂ) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ derivZeroOffLogCounting f k r :=
  locallyFinsuppWithin.logCounting_nonneg
    (filterDivisor_nonneg (valueDivisor_nonneg (iteratedDeriv k f) 0) _) hr

theorem derivZeroOffLogCounting_le_logCounting (f : ℂ → ℂ) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    derivZeroOffLogCounting f k r ≤ logCounting (iteratedDeriv k f) 0 r := by
  rw [derivZeroOffLogCounting_def, ← logCounting_valueDivisor]
  exact logCounting_le (filterDivisor_le (valueDivisor_nonneg (iteratedDeriv k f) 0) _) hr

end ValueDistribution
