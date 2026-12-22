module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Support
public import PaperLib.RingTheory.PowerSeries.OddQuotient
public import PaperLib.Combinatorics.Riordan.Basic

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Aerated Formal Power Series, Contraction, and Modular Slices

This module develops $k$-contraction (`PowerSeries.contract`), modular $k$-slices
(`PowerSeries.slice`), modular degree-support predicates (`PowerSeries.IsModSupported`), and the
division-free aerated shift (`PowerSeries.aeratedShift`) on univariate formal power series `R⟦X⟧`
under standard Lean axioms.

Over a commutative ring `R` and nonzero `k : ℕ`, `contract k` is left inverse to
`PowerSeries.expand k hk` (`TauCeti.RingTheory.PowerSeries.Expand` provides `expand_injective`)
and restricts to a ring-operation-preserving inverse on series supported on multiples of `k`,
commuting with multiplication, powers, `invOfUnit`, substitution, and `substInvOfIsUnit`.
The aerated shift `aeratedShift k hk f := X * (shift f).expand k hk` formalizes
$f(X^k) / X^{k-1}$ without division, unifying parity (`k = 2`) with general $k$-aerated series.
Key API includes `PowerSeries.contract`, `PowerSeries.slice`, `PowerSeries.IsModSupported`,
`PowerSeries.aeratedShift`, `subst_expand_of_pow_eq`, `subst_X_mul_expand_of_pow_eq`,
`contract_subst_of_isSupportedOnDvd`, `substInvOfIsUnit_isSupportedOnDvd`, and
`contract_substInvOfIsUnit_of_isSupportedOnDvd`.

## References

* Shakuan Frankson, *Finding an Isomorphism between the Riordan Group and a Subgroup of the
  Double Riordan Group*, arXiv:2410.10709 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

/-! ### 1. Contraction on Formal Power Series -/

section SemiringContract

variable {R : Type*} [Semiring R]

/-- The `k`-contraction of `f : R⟦X⟧`, extracting coefficients at multiples of `k`. -/
noncomputable def contract (k : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (k * n) f

/-- Definitional unfolding of `PowerSeries.contract`. -/
theorem contract_def (k : ℕ) (f : R⟦X⟧) :
    contract k f = PowerSeries.mk fun n ↦ coeff (k * n) f := by rfl

/-- Coefficient evaluation for `PowerSeries.contract`. -/
@[simp, grind =] theorem coeff_contract (k : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (contract k f) = coeff (k * n) f := coeff_mk n _

/-- The constant coefficient of `contract k f` equals `constantCoeff f`. -/
@[simp, grind =] theorem constantCoeff_contract (k : ℕ) (f : R⟦X⟧) :
    constantCoeff (contract k f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_contract, mul_zero,
    coeff_zero_eq_constantCoeff_apply]

/-- Contracting `0` yields `0`. -/
@[simp] theorem contract_zero (k : ℕ) : contract k (0 : R⟦X⟧) = 0 := by ext n; simp

/-- Contracting `1` by a nonzero step `k ≠ 0` yields `1`. -/
@[simp] theorem contract_one {k : ℕ} (hk : k ≠ 0) : contract k (1 : R⟦X⟧) = 1 := by
  ext n; simp [coeff_one, mul_eq_zero, hk]

/-- Contracting by `1` is the identity on `R⟦X⟧`. -/
@[simp] theorem contract_one_left (f : R⟦X⟧) : contract 1 f = f := by ext n; simp

/-- Contracting a constant series `C r` by `k ≠ 0` yields `C r`. -/
@[simp] theorem contract_C {k : ℕ} (hk : k ≠ 0) (r : R) : contract k (C r) = C r := by
  ext n; simp [coeff_C, mul_eq_zero, hk]

/-- `PowerSeries.contract k` is additive. -/
@[simp] theorem contract_add (k : ℕ) (f g : R⟦X⟧) :
    contract k (f + g) = contract k f + contract k g := by ext n; simp

/-- `PowerSeries.contract k` commutes with scalar multiplication. -/
@[simp] theorem contract_smul {S : Type*} [Semiring S] [Module S R] (k : ℕ) (c : S)
    (f : R⟦X⟧) : contract k (c • f) = c • contract k f := by ext n; simp

/-- Coefficient maps commute with `PowerSeries.contract`. -/
@[simp] theorem map_contract {S : Type*} [Semiring S] (φ : R →+* S) (k : ℕ) (f : R⟦X⟧) :
    (contract k f).map φ = contract k (f.map φ) := by ext n; simp

/-- Powers of a series supported on multiples of `k` remain supported on multiples of `k`. -/
theorem IsSupportedOnDvd.pow {k : ℕ} {f : R⟦X⟧} (hf : IsSupportedOnDvd k f) (m : ℕ) :
    IsSupportedOnDvd k (f ^ m) := by
  induction m with | zero => simp | succ m ih => rw [pow_succ]; exact ih.mul hf

end SemiringContract

section RingContract

variable {R : Type*} [Ring R]

/-- `PowerSeries.contract k` preserves negation over any ring. -/
@[simp] theorem contract_neg (k : ℕ) (f : R⟦X⟧) : contract k (-f) = -contract k f := by
  ext n; simp

/-- `PowerSeries.contract k` preserves subtraction over any ring. -/
@[simp] theorem contract_sub (k : ℕ) (f g : R⟦X⟧) :
    contract k (f - g) = contract k f - contract k g := by ext n; simp

/-- Over any ring, `contract k f` is a unit iff `f` is a unit. -/
theorem isUnit_contract_iff (k : ℕ) (f : R⟦X⟧) : IsUnit (contract k f) ↔ IsUnit f := by
  rw [isUnit_iff_constantCoeff, constantCoeff_contract, ← isUnit_iff_constantCoeff]

/-- If `f` is supported on multiples of `k`, so is `invOfUnit f u`. -/
theorem isSupportedOnDvd_invOfUnit {k : ℕ} {f : R⟦X⟧} (hf : IsSupportedOnDvd k f) (u : Rˣ) :
    IsSupportedOnDvd k (invOfUnit f u) := by
  rw [isSupportedOnDvd_iff]; intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero k)
    rw [coeff_invOfUnit, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx ↦ ?_)
    split_ifs with hlt
    · have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : k ∣ x.1
      · rw [ih x.2 hlt (fun hx2 ↦ hn (hsum ▸ hx1.add hx2)), mul_zero]
      · rw [isSupportedOnDvd_iff.mp hf x.1 hx1, zero_mul]
    · rfl

end RingContract

section CommRingContract

variable {R : Type*} [CommRing R]

/-- `PowerSeries.contract k` is a left inverse to `PowerSeries.expand k hk`. -/
@[simp] theorem contract_expand {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    contract k (f.expand k hk) = f := by ext n; rw [coeff_contract, coeff_expand_mul]

/-- On series supported on multiples of `k ≠ 0`, `expand k hk` is right inverse to `contract k`.
-/
theorem expand_contract_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf : IsSupportedOnDvd k f) : (contract k f).expand k hk = f := hf.expand_mk_coeff_mul hk

/-- On series supported on multiples of `k ≠ 0`, `contract k` is multiplicative. -/
theorem contract_mul_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (hf : IsSupportedOnDvd k f) (hg : IsSupportedOnDvd k g) :
    contract k (f * g) = contract k f * contract k g := by
  conv_lhs =>
    rw [← expand_contract_of_isSupportedOnDvd hk hf, ← expand_contract_of_isSupportedOnDvd hk hg,
      ← map_mul, contract_expand hk]

/-- On series supported on multiples of `k ≠ 0`, `contract k` preserves powers. -/
theorem contract_pow_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf : IsSupportedOnDvd k f) (m : ℕ) : contract k (f ^ m) = contract k f ^ m := by
  conv_lhs => rw [← expand_contract_of_isSupportedOnDvd hk hf, ← map_pow, contract_expand hk]

/-- On series supported on multiples of `k ≠ 0`, `contract k` commutes with `invOfUnit`. -/
theorem contract_invOfUnit_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf : IsSupportedOnDvd k f) (u : Rˣ) (hu : constantCoeff f = (u : R)) :
    contract k (invOfUnit f u) = invOfUnit (contract k f) u := by
  have hgu : constantCoeff (contract k f) = (u : R) := by rw [constantCoeff_contract, hu]
  have h1 : contract k f * contract k (invOfUnit f u) = 1 := by
    rw [← contract_mul_of_isSupportedOnDvd hk hf (isSupportedOnDvd_invOfUnit hf u),
      mul_invOfUnit f u hu, contract_one hk]
  calc contract k (invOfUnit f u)
      = invOfUnit (contract k f) u * (contract k f * contract k (invOfUnit f u)) := by
        rw [← mul_assoc, invOfUnit_mul (contract k f) u hgu, one_mul]
    _ = invOfUnit (contract k f) u := by rw [h1, mul_one]

end CommRingContract

/-! ### 2. Modular Slices -/

section SemiringSlice

variable {R : Type*} [Semiring R]

/-- The modular `(k, r)`-slice of `f : R⟦X⟧`, extracting `[X^(k*n + r)] f`. -/
noncomputable def slice (k r : ℕ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (k * n + r) f

/-- Definitional unfolding of `PowerSeries.slice`. -/
theorem slice_def (k r : ℕ) (f : R⟦X⟧) :
    slice k r f = PowerSeries.mk fun n ↦ coeff (k * n + r) f := by rfl

/-- Coefficient evaluation for `PowerSeries.slice`. -/
@[simp, grind =] theorem coeff_slice (k r : ℕ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (slice k r f) = coeff (k * n + r) f := coeff_mk n _

/-- The `0`-th modular `k`-slice equals `PowerSeries.contract k`. -/
theorem slice_zero_eq_contract (k : ℕ) (f : R⟦X⟧) : slice k 0 f = contract k f := by ext n; simp

/-- The `1`-st modular `k`-slice equals `PowerSeries.contract k (shift f)`. -/
theorem slice_one_eq_contract_shift (k : ℕ) (f : R⟦X⟧) :
    slice k 1 f = contract k (shift f) := by ext n; simp

/-- Slicing `0` yields `0`. -/
@[simp] theorem slice_zero (k r : ℕ) : slice k r (0 : R⟦X⟧) = 0 := by ext n; simp

/-- `PowerSeries.slice k r` is additive. -/
@[simp] theorem slice_add (k r : ℕ) (f g : R⟦X⟧) :
    slice k r (f + g) = slice k r f + slice k r g := by ext n; simp

/-- `PowerSeries.slice k r` commutes with scalar multiplication. -/
@[simp] theorem slice_smul {S : Type*} [Semiring S] [Module S R] (k r : ℕ) (c : S)
    (f : R⟦X⟧) : slice k r (c • f) = c • slice k r f := by ext n; simp

end SemiringSlice

section RingSlice

variable {R : Type*} [Ring R]

/-- `PowerSeries.slice k r` preserves negation over any ring. -/
@[simp] theorem slice_neg (k r : ℕ) (f : R⟦X⟧) : slice k r (-f) = -slice k r f := by ext n; simp

/-- `PowerSeries.slice k r` preserves subtraction over any ring. -/
@[simp] theorem slice_sub (k r : ℕ) (f g : R⟦X⟧) :
    slice k r (f - g) = slice k r f - slice k r g := by ext n; simp

end RingSlice

section CommRingSlice

variable {R : Type*} [CommRing R]

/-- Extracting the `(k, r)`-slice of `X ^ r * g.expand k hk` recovers `g` (without `r < k`). -/
theorem slice_X_pow_mul {k r : ℕ} (hk : k ≠ 0) (g : R⟦X⟧) :
    slice k r (X ^ r * g.expand k hk) = g := by
  ext n
  rw [coeff_slice, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left r _) h),
    Nat.add_sub_cancel, coeff_expand_mul]

end CommRingSlice

/-! ### 3. Modular Support and Shift-Supported Characterization -/

section SemiringModSupported

variable {R : Type*} [Semiring R]

/-- A formal power series `f` is supported modulo `k` in residue class `r` if `coeff n f = 0`
whenever `n % k ≠ r % k`. -/
def IsModSupported (k r : ℕ) (f : R⟦X⟧) : Prop := ∀ n : ℕ, n % k ≠ r % k → coeff n f = 0

/-- Definitional unfolding of `PowerSeries.IsModSupported`. -/
theorem isModSupported_def (k r : ℕ) (f : R⟦X⟧) :
    IsModSupported k r f = (∀ n : ℕ, n % k ≠ r % k → coeff n f = 0) := by rfl

/-- Characterization of `PowerSeries.IsModSupported`. -/
@[simp, grind =] theorem isModSupported_iff {k r : ℕ} {f : R⟦X⟧} :
    IsModSupported k r f ↔ ∀ n : ℕ, n % k ≠ r % k → coeff n f = 0 := Iff.rfl

/-- Support modulo `k` in residue class `0` coincides with `PowerSeries.IsSupportedOnDvd k`. -/
theorem isModSupported_zero_mod_iff (k : ℕ) (f : R⟦X⟧) :
    IsModSupported k 0 f ↔ IsSupportedOnDvd k f := by
  simp [isModSupported_iff, isSupportedOnDvd_iff, Nat.dvd_iff_mod_eq_zero]

/-- Support modulo `2` in residue class `0` coincides with `PowerSeries.IsEven`. -/
theorem isModSupported_two_zero_iff_isEven (f : R⟦X⟧) : IsModSupported 2 0 f ↔ f.IsEven := by
  simp only [isModSupported_iff, isEven_iff, Nat.zero_mod]
  exact ⟨fun h n hn ↦ h n (by have := Nat.odd_iff.mp hn; omega),
    fun h n hn ↦ h n (Nat.odd_iff.mpr (by have := Nat.mod_lt n (by decide : 0 < 2); omega))⟩

/-- Support modulo `2` in residue class `1` coincides with `PowerSeries.IsOdd`. -/
theorem isModSupported_two_one_iff_isOdd (f : R⟦X⟧) : IsModSupported 2 1 f ↔ f.IsOdd := by
  simp only [isModSupported_iff, isOdd_iff]
  exact ⟨fun h n hn ↦ h n (by rw [Nat.even_iff.mp hn]; decide),
    fun h n hn ↦ h n (Nat.even_iff.mpr (by have := Nat.mod_lt n (by decide : 0 < 2); omega))⟩

namespace IsModSupported

/-- The zero power series is supported in every residue class modulo `k`. -/
theorem zero (k r : ℕ) : IsModSupported k r (0 : R⟦X⟧) := fun _ _ ↦ by simp

/-- Sums preserve modular support in the same residue class `r` modulo `k`. -/
theorem add {k r : ℕ} {f g : R⟦X⟧} (hf : IsModSupported k r f) (hg : IsModSupported k r g) :
    IsModSupported k r (f + g) := fun n hn ↦ by rw [map_add, hf n hn, hg n hn, add_zero]

/-- Scalar multiplication preserves modular support. -/
theorem smul {S : Type*} [Semiring S] [Module S R] {k r : ℕ} {f : R⟦X⟧}
    (hf : IsModSupported k r f) (c : S) : IsModSupported k r (c • f) := fun n hn ↦ by
  rw [coeff_smul, hf n hn, smul_zero]

/-- Products add residue classes modulo `k`. -/
theorem mul {k r₁ r₂ : ℕ} {f g : R⟦X⟧} (hf : IsModSupported k r₁ f)
    (hg : IsModSupported k r₂ g) : IsModSupported k (r₁ + r₂) (f * g) := fun n hn ↦ by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % k = r₁ % k
  · rw [hg p.2 fun h2 ↦ hn (by rw [← hsum, Nat.add_mod, h1, h2, ← Nat.add_mod]), mul_zero]
  · rw [hf p.1 h1, zero_mul]

end IsModSupported

/-- When `constantCoeff f = 0`, `IsSupportedOnDvd k (shift f)` holds iff `IsModSupported k 1 f`.
-/
theorem isSupportedOnDvd_shift_iff_isModSupported_one_of_constantCoeff_zero (k : ℕ) {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) : IsSupportedOnDvd k (shift f) ↔ IsModSupported k 1 f := by
  rw [isSupportedOnDvd_iff, isModSupported_iff]
  refine ⟨fun hf n hn ↦ ?_, fun hf m hm ↦ ?_⟩
  · cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hf₀
    | succ m =>
      rw [← coeff_shift]
      exact hf m fun h ↦ hn (by rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h, zero_add,
        Nat.mod_mod])
  · rw [coeff_shift]; refine hf (m + 1) fun h ↦ hm ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact one_dvd m
      · rw [Nat.dvd_iff_mod_eq_zero]
        have hlt := Nat.mod_lt m (Nat.pos_of_ne_zero hk0)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)] at h
        by_cases hm1 : m % k + 1 < k
        · rw [Nat.mod_eq_of_lt hm1] at h; omega
        · rw [show m % k + 1 = k by omega, Nat.mod_self] at h; omega

/-- For `k ≥ 2`, `constantCoeff f = 0 ∧ IsSupportedOnDvd k (shift f)` iff `IsModSupported k 1 f`.
-/
theorem isSupportedOnDvd_shift_iff_isModSupported_one {k : ℕ} (hk : 2 ≤ k) (f : R⟦X⟧) :
    (constantCoeff f = 0 ∧ IsSupportedOnDvd k (shift f)) ↔ IsModSupported k 1 f := by
  refine ⟨fun ⟨hf₀, hf⟩ ↦ (isSupportedOnDvd_shift_iff_isModSupported_one_of_constantCoeff_zero
    k hf₀).mp hf, fun hf ↦ ?_⟩
  have hf₀ : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hf 0 (by rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]; exact Nat.zero_ne_one)
  exact ⟨hf₀, (isSupportedOnDvd_shift_iff_isModSupported_one_of_constantCoeff_zero k hf₀).mpr hf⟩

/-- `f` is odd iff `constantCoeff f = 0` and `IsSupportedOnDvd 2 (shift f)`. -/
theorem isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift (f : R⟦X⟧) :
    f.IsOdd ↔ constantCoeff f = 0 ∧ IsSupportedOnDvd 2 (shift f) :=
  (isModSupported_two_one_iff_isOdd f).symm.trans
    (isSupportedOnDvd_shift_iff_isModSupported_one (by decide) f).symm

end SemiringModSupported

section RingModSupported

variable {R : Type*} [Ring R]

/-- Negation preserves modular support. -/
theorem IsModSupported.neg {k r : ℕ} {f : R⟦X⟧} (hf : IsModSupported k r f) :
    IsModSupported k r (-f) := fun n hn ↦ by rw [map_neg, hf n hn, neg_zero]

/-- Subtraction preserves modular support in the same residue class `r` modulo `k`. -/
theorem IsModSupported.sub {k r : ℕ} {f g : R⟦X⟧} (hf : IsModSupported k r f)
    (hg : IsModSupported k r g) : IsModSupported k r (f - g) := fun n hn ↦ by
  rw [map_sub, hf n hn, hg n hn, sub_zero]

end RingModSupported

section CommRingModSupported

variable {R : Type*} [CommRing R]

/-- Any `X ^ r * g.expand k hk` is supported modulo `k` in residue class `r`. -/
theorem isModSupported_X_pow_mul_expand {k : ℕ} (hk : k ≠ 0) (r : ℕ) (g : R⟦X⟧) :
    IsModSupported k r (X ^ r * g.expand k hk) := by
  have hX : IsModSupported k r ((X : R⟦X⟧) ^ r) := fun n hn ↦ by
    rw [coeff_X_pow, ite_eq_right_iff]; rintro rfl; exact False.elim (hn rfl)
  simpa only [add_zero] using hX.mul ((isModSupported_zero_mod_iff k _).mpr
    (isSupportedOnDvd_expand hk g))

/-- Any `f` with `IsModSupported k r f` and `r < k` equals `X ^ r * (slice k r f).expand k hk`. -/
theorem IsModSupported.eq_X_pow_mul_expand_slice {k r : ℕ} (hk : k ≠ 0) (hr : r < k) {f : R⟦X⟧}
    (hf : IsModSupported k r f) : f = X ^ r * (slice k r f).expand k hk := by
  ext n; rw [coeff_X_pow_mul']
  split_ifs with hrn
  · by_cases hd : k ∣ n - r
    · obtain ⟨q, hq⟩ := hd
      rw [hq, coeff_expand_mul, coeff_slice, show k * q + r = n by omega]
    · rw [coeff_expand_of_not_dvd k hk _ hd]
      refine isModSupported_iff.mp hf n fun hmod ↦ hd ?_
      rw [Nat.mod_eq_of_lt hr] at hmod
      exact ⟨n / k, by have := Nat.div_add_mod n k; omega⟩
  · refine isModSupported_iff.mp hf n ?_
    rw [Nat.mod_eq_of_lt (by omega : n < k), Nat.mod_eq_of_lt hr]; omega

/-- For `k ≠ 0` and `r < k`, `IsModSupported k r f` iff `f = X ^ r * g.expand k hk` for some `g`.
-/
theorem isModSupported_iff_exists_expand {k r : ℕ} (hk : k ≠ 0) (hr : r < k) (f : R⟦X⟧) :
    IsModSupported k r f ↔ ∃ g : R⟦X⟧, f = X ^ r * g.expand k hk :=
  ⟨fun hf ↦ ⟨slice k r f, hf.eq_X_pow_mul_expand_slice hk hr⟩,
    fun ⟨g, hg⟩ ↦ hg ▸ isModSupported_X_pow_mul_expand hk r g⟩

/-- Uniformly for all `k ≠ 0` (including `k = 1`), `constantCoeff f = 0` and
`IsSupportedOnDvd k (shift f)` give `f = X * (contract k (shift f)).expand k hk`. -/
theorem eq_X_mul_expand_contract_shift {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : IsSupportedOnDvd k (shift f)) :
    f = X * (contract k (shift f)).expand k hk := by
  rw [expand_contract_of_isSupportedOnDvd hk hf, X_mul_shift_of_constantCoeff_zero hf₀]

/-- Uniformly for all `k ≠ 0` (including `k = 1`),
`IsSupportedOnDvd k (shift (X * g.expand k hk))`. -/
theorem isSupportedOnDvd_shift_X_mul_expand {k : ℕ} (hk : k ≠ 0) (g : R⟦X⟧) :
    IsSupportedOnDvd k (shift (X * g.expand k hk)) := by
  rw [shift_X_mul]; exact isSupportedOnDvd_expand hk g

end CommRingModSupported

/-! ### 4. Division-Free Aerated Shift -/

section AeratedShift

variable {R : Type*} [CommRing R]

/-- The `k`-aerated shift `X * (shift f).expand k hk` (`k ≠ 0`), formalizing `f(X^k) / X^(k - 1)`
without division. -/
noncomputable def aeratedShift (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) : R⟦X⟧ :=
  X * (shift f).expand k hk

/-- Definitional unfolding of `PowerSeries.aeratedShift`. -/
theorem aeratedShift_def (k : ℕ) (hk : k ≠ 0) (f : R⟦X⟧) :
    aeratedShift k hk f = X * (shift f).expand k hk := by rfl

/-- The constant coefficient of `aeratedShift k hk f` is `0`. -/
@[simp, grind =] theorem constantCoeff_aeratedShift {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    constantCoeff (aeratedShift k hk f) = 0 := by
  rw [aeratedShift_def, map_mul, constantCoeff_X, zero_mul]

/-- Shifting `aeratedShift k hk f` yields `(shift f).expand k hk`. -/
@[simp, grind =] theorem shift_aeratedShift {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    shift (aeratedShift k hk f) = (shift f).expand k hk := by
  rw [aeratedShift_def, shift_X_mul]

/-- The linear coefficient of `aeratedShift k hk f` equals `coeff 1 f`. -/
@[simp] theorem coeff_one_aeratedShift {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    coeff 1 (aeratedShift k hk f) = coeff 1 f := by
  rw [aeratedShift_def, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, coeff_shift]

/-- Clearing the `X ^ (k - 1)` denominator on general `f`:
`X ^ (k - 1) * aeratedShift k hk f = (f - C (constantCoeff f)).expand k hk`. -/
theorem X_pow_sub_one_mul_aeratedShift_sub {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    X ^ (k - 1) * aeratedShift k hk f = (f - C (constantCoeff f)).expand k hk := by
  calc X ^ (k - 1) * aeratedShift k hk f
      = X ^ k * (shift f).expand k hk := by
        rw [aeratedShift_def, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    _ = (X * shift f).expand k hk := by rw [map_mul, expand_X]
    _ = (f - C (constantCoeff f)).expand k hk := by rw [eq_sub_of_add_eq (X_mul_shift_add_C f)]

/-- When `constantCoeff f = 0`, `X ^ (k - 1) * aeratedShift k hk f = f.expand k hk`. -/
theorem X_pow_sub_one_mul_aeratedShift {k : ℕ} (hk : k ≠ 0) {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) : X ^ (k - 1) * aeratedShift k hk f = f.expand k hk := by
  rw [X_pow_sub_one_mul_aeratedShift_sub hk f, hf₀, map_zero, sub_zero]

/-- `shift (aeratedShift k hk f)` is supported on multiples of `k`. -/
theorem isSupportedOnDvd_shift_aeratedShift {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    IsSupportedOnDvd k (shift (aeratedShift k hk f)) := by
  rw [shift_aeratedShift]; exact isSupportedOnDvd_expand hk (shift f)

/-- `contract k (shift (aeratedShift k hk f))` recovers `shift f`. -/
theorem contract_shift_aeratedShift {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    contract k (shift (aeratedShift k hk f)) = shift f := by
  rw [shift_aeratedShift, contract_expand hk]

/-- At `k = 1`, `aeratedShift 1 one_ne_zero f = f` whenever `constantCoeff f = 0`. -/
theorem aeratedShift_one {f : R⟦X⟧} (hf₀ : constantCoeff f = 0) :
    aeratedShift 1 one_ne_zero f = f := by
  rw [aeratedShift_def, expand_one_apply, X_mul_shift_of_constantCoeff_zero hf₀]

/-- At `k = 2`, `aeratedShift 2 _ f` is always an odd power series. -/
theorem aeratedShift_two_isOdd (f : R⟦X⟧) : (aeratedShift 2 (Nat.succ_ne_zero 1) f).IsOdd :=
  (isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift _).mpr
    ⟨constantCoeff_aeratedShift _ f, isSupportedOnDvd_shift_aeratedShift _ f⟩

/-- `aeratedShift k hk` is injective on power series with zero constant coefficient. -/
theorem aeratedShift_injOn {k : ℕ} (hk : k ≠ 0) :
    Set.InjOn (aeratedShift (R := R) k hk) {f : R⟦X⟧ | constantCoeff f = 0} := by
  intro f₁ hf₁ f₂ hf₂ h
  have hs : shift f₁ = shift f₂ := by
    rw [← contract_shift_aeratedShift hk f₁, h, contract_shift_aeratedShift hk f₂]
  rw [← X_mul_shift_of_constantCoeff_zero hf₁, ← X_mul_shift_of_constantCoeff_zero hf₂, hs]

end AeratedShift

/-! ### 5. Substitution, Contraction, and Compositional Inversion -/

section SubstAndContract

variable {R : Type*} [CommRing R]

private lemma X_pow_succ_dvd_pow_sub_pow {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {n : ℕ} (hab : X ^ n ∣ a - b) :
    ∀ {d : ℕ}, 2 ≤ d → X ^ (n + 1) ∣ a ^ d - b ^ d := by
  have haX : X ∣ a := X_dvd_iff.mpr ha
  have hbX : X ∣ b := X_dvd_iff.mpr hb
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  cases m with
  | zero =>
    rw [zero_add, pow_two, pow_two, show a * a - b * b = (a - b) * a + b * (a - b) by ring,
      pow_succ]
    exact dvd_add (mul_dvd_mul hab haX) ((mul_dvd_mul hab hbX).trans (dvd_of_eq (mul_comm _ _)))
  | succ m =>
    rw [show a ^ (m + 1 + 2) - b ^ (m + 1 + 2) =
        (a - b) * a ^ (m + 2) + b * (a ^ (m + 2) - b ^ (m + 2)) by ring, pow_succ]
    exact dvd_add (mul_dvd_mul hab (haX.trans (dvd_pow_self a (by omega))))
      ((mul_dvd_mul (hab.trans (sub_dvd_pow_sub_pow a b (m + 2))) hbX).trans
        (dvd_of_eq (mul_comm _ _)))

/-- Substituting `g` into `f.expand k hk` substitutes `g ^ k` into `f`. -/
theorem subst_expand_eq_subst_pow {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : HasSubst g) : (f.expand k hk).subst g = f.subst (g ^ k) := subst_expand k hk hg f

/-- When `g ^ k = h.expand k hk`, `(f.expand k hk).subst g = expand k hk (f.subst h)`. -/
theorem subst_expand_of_pow_eq {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) {g h : R⟦X⟧}
    (hg : HasSubst g) (hpow : g ^ k = h.expand k hk) :
    (f.expand k hk).subst g = expand k hk (f.subst h) := by
  have hh : HasSubst h := by
    obtain ⟨m, hm⟩ := hg
    refine ⟨m, ?_⟩
    have hc := congrArg constantCoeff hpow
    rw [map_pow, constantCoeff_expand] at hc
    rw [show MvPowerSeries.constantCoeff h = MvPowerSeries.constantCoeff g ^ k from hc.symm,
      pow_right_comm, hm, zero_pow hk]
  rw [subst_expand_eq_subst_pow hk f hg, hpow]
  exact (expand_subst k hk hh f).symm

/-- When `g ^ k = h.expand k hk`, `(X * f.expand k hk).subst g = g * expand k hk (f.subst h)`.
-/
theorem subst_X_mul_expand_of_pow_eq {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) {g h : R⟦X⟧}
    (hg : HasSubst g) (hpow : g ^ k = h.expand k hk) :
    (X * f.expand k hk).subst g = g * expand k hk (f.subst h) := by
  rw [subst_mul hg, subst_X hg, subst_expand_of_pow_eq hk f hg hpow]

/-- Substituting `g` supported on multiples of `k` into any `f` preserves `IsSupportedOnDvd k`. -/
theorem isSupportedOnDvd_subst_of_isSupportedOnDvd {k : ℕ} (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : HasSubst g) (hg_supp : IsSupportedOnDvd k g) : IsSupportedOnDvd k (f.subst g) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hgC : g = C (constantCoeff g) := by
      ext n; cases n with | zero => simp | succ m =>
        rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
        exact isSupportedOnDvd_iff.mp hg_supp (m + 1) (by simp)
    rw [isSupportedOnDvd_iff]; intro n hn
    have hn0 : n ≠ 0 := fun h ↦ hn (h.symm ▸ dvd_zero 0)
    rw [coeff_subst' hg, finsum_eq_zero_of_forall_eq_zero]; intro d
    rw [hgC, ← map_pow, coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), smul_zero]
  · have hc : HasSubst (contract k g) := by
      rw [HasSubst, ← constantCoeff_eq, constantCoeff_contract, constantCoeff_eq]; exact hg
    have hsub : PowerSeries.expand k hk (f.subst (contract k g)) =
        f.subst (PowerSeries.expand k hk (contract k g)) := expand_subst k hk hc f
    rw [← expand_contract_of_isSupportedOnDvd hk hg_supp, ← hsub]
    exact isSupportedOnDvd_expand hk _

/-- Contraction commutes with substitution of a series `g` supported on multiples of `k ≠ 0`. -/
theorem contract_subst_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : HasSubst g) (hg_supp : IsSupportedOnDvd k g) :
    contract k (f.subst g) = f.subst (contract k g) := by
  have hc : HasSubst (contract k g) := by
    rw [HasSubst, ← constantCoeff_eq, constantCoeff_contract, constantCoeff_eq]; exact hg
  have hsub : PowerSeries.expand k hk (f.subst (contract k g)) =
      f.subst (PowerSeries.expand k hk (contract k g)) := expand_subst k hk hc f
  nth_rw 1 [← expand_contract_of_isSupportedOnDvd hk hg_supp]
  rw [← hsub, contract_expand hk]

private lemma eq_pow_expand_of_shift_supp {k : ℕ} (hk : k ≠ 0) {g : R⟦X⟧}
    (hg₀ : constantCoeff g = 0) (hg : IsSupportedOnDvd k (shift g)) :
    g ^ k = (X * contract k (shift g) ^ k).expand k hk := by
  conv_lhs => rw [eq_X_mul_expand_contract_shift hk hg₀ hg]
  rw [mul_pow, map_mul, expand_X, ← map_pow]

private lemma subst_eq_X_mul_expand_of_shift_supp {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : IsSupportedOnDvd k (shift f))
    (hg₀ : constantCoeff g = 0) (hg : IsSupportedOnDvd k (shift g)) :
    f.subst g = X * expand k hk (contract k (shift g) *
      (contract k (shift f)).subst (X * contract k (shift g) ^ k)) := by
  calc f.subst g
      = (X * (contract k (shift f)).expand k hk).subst g := by
        conv_lhs => rw [eq_X_mul_expand_contract_shift hk hf₀ hf]
    _ = g * expand k hk ((contract k (shift f)).subst (X * contract k (shift g) ^ k)) :=
        subst_X_mul_expand_of_pow_eq hk _ (.of_constantCoeff_zero' hg₀)
          (eq_pow_expand_of_shift_supp hk hg₀ hg)
    _ = (X * (contract k (shift g)).expand k hk) *
        expand k hk ((contract k (shift f)).subst (X * contract k (shift g) ^ k)) := by
          nth_rw 1 [eq_X_mul_expand_contract_shift hk hg₀ hg]
    _ = X * expand k hk (contract k (shift g) *
        (contract k (shift f)).subst (X * contract k (shift g) ^ k)) := by
          rw [mul_assoc, ← map_mul]

/-- Composition of series with zero constant term and `k`-supported shifts preserves `k`-supported
shift. -/
theorem isSupportedOnDvd_shift_subst_of_isSupportedOnDvd_shift {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : IsSupportedOnDvd k (shift f))
    (hg₀ : constantCoeff g = 0) (hg : IsSupportedOnDvd k (shift g)) :
    IsSupportedOnDvd k (shift (f.subst g)) := by
  rw [subst_eq_X_mul_expand_of_shift_supp hk hf₀ hf hg₀ hg]
  exact isSupportedOnDvd_shift_X_mul_expand hk _

/-- Contraction of the shift of a composition of two `k`-aerated series (`k ≠ 0`). -/
theorem contract_shift_subst_of_isSupportedOnDvd_shift {k : ℕ} (hk : k ≠ 0) {f g : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : IsSupportedOnDvd k (shift f))
    (hg₀ : constantCoeff g = 0) (hg : IsSupportedOnDvd k (shift g)) :
    contract k (shift (f.subst g)) =
      contract k (shift g) * (contract k (shift f)).subst (X * contract k (shift g) ^ k) := by
  rw [subst_eq_X_mul_expand_of_shift_supp hk hf₀ hf hg₀ hg, shift_X_mul, contract_expand hk]

/-- Compositional inversion preserves `k`-supported shift. -/
theorem substInvOfIsUnit_isSupportedOnDvd {k : ℕ} {P : R⟦X⟧}
    (hP₀ : constantCoeff P = 0) (hP₁ : IsUnit (coeff 1 P))
    (hP : IsSupportedOnDvd k (shift P)) :
    IsSupportedOnDvd k (shift (P.substInvOfIsUnit hP₁)) := by
  set Q := P.substInvOfIsUnit hP₁
  have hQ₀ : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit P hP₁
  have hPQ : P.subst Q = X := subst_substInvOfIsUnit_right P hP₀ hP₁
  rcases eq_or_ne k 0 with rfl | hk
  · have hP_lin : P = X * C (coeff 1 P) := by
      have hs : shift P = C (coeff 1 P) := by
        ext m
        cases m with
        | zero => simp
        | succ j =>
          rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j))]
          exact isSupportedOnDvd_iff.mp hP (j + 1) (by simp)
      nth_rw 1 [← X_mul_shift_of_constantCoeff_zero hP₀, hs]
    let Q₀ : R⟦X⟧ := X * C (↑(hP₁.unit⁻¹) : R)
    have hQ₀_const : constantCoeff Q₀ = 0 := by simp [Q₀]
    have hPQ₀ : P.subst Q₀ = X := by
      have hs : HasSubst Q₀ := .of_constantCoeff_zero' hQ₀_const
      have hC : (MvPowerSeries.C (coeff 1 P) : R⟦X⟧) = C (coeff 1 P) := rfl
      have hu : (↑(hP₁.unit⁻¹) : R) * coeff 1 P = 1 := by
        nth_rw 2 [← IsUnit.unit_spec hP₁]; exact Units.inv_mul _
      rw [hP_lin, subst_mul hs, subst_X hs, subst_C, hC, mul_assoc, ← map_mul, hu, map_one,
        mul_one]
    have hQQ₀ : Q₀ = Q := eq_substInvOfIsUnit_of_subst_eq_X P hP₀ hP₁
      (.of_constantCoeff_zero' hQ₀_const) hPQ₀
    rw [isSupportedOnDvd_iff]; intro m hm
    have hm0 : m ≠ 0 := fun h ↦ hm (h.symm ▸ dvd_zero 0)
    rw [← hQQ₀, shift_X_mul, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
  · rw [isSupportedOnDvd_iff]; intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero k)
      let Qlt : R⟦X⟧ := X * mk fun m ↦ if m < n then coeff (m + 1) Q else 0
      have hQlt₀ : constantCoeff Qlt = 0 := by simp [Qlt]
      have hQlt_supp : IsSupportedOnDvd k (shift Qlt) := by
        rw [isSupportedOnDvd_iff]; intro m hm
        rw [show shift Qlt = mk fun j ↦ if j < n then coeff (j + 1) Q else 0 from shift_X_mul _,
          coeff_mk]
        split_ifs with hmn
        · rw [← coeff_shift]; exact ih m hmn hm
        · rfl
      have hPQlt_n : coeff (n + 1) (P.subst Qlt) = 0 := by
        simpa [coeff_shift] using isSupportedOnDvd_iff.mp
          (isSupportedOnDvd_shift_subst_of_isSupportedOnDvd_shift hk hP₀ hP hQlt₀ hQlt_supp) n hn
      have hdvd : X ^ (n + 1) ∣ Q - Qlt := X_pow_dvd_iff.mpr fun m hm ↦ by
        rw [map_sub, sub_eq_zero]
        cases m with
        | zero => simp [coeff_zero_eq_constantCoeff, hQ₀, hQlt₀]
        | succ j => simp [Qlt, coeff_succ_X_mul, Nat.succ_lt_succ_iff.mp hm]
      have hdiff : coeff (n + 1) (P.subst Q) - coeff (n + 1) (P.subst Qlt) =
          coeff 1 P * coeff (n + 1) Q := by
        rw [coeff_subst_eq_sum_range P hQ₀ (n + 1), coeff_subst_eq_sum_range P hQlt₀ (n + 1)]
        simp only [smul_eq_mul]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
        · simp [Qlt, coeff_succ_X_mul]
        · intro d _ hd1
          rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
          · simp [show d = 0 by omega, coeff_zero_eq_constantCoeff, hP₀]
          · exact absurd rfl hd1
          · have hpow_c := X_pow_dvd_iff.mp
              (X_pow_succ_dvd_pow_sub_pow hQ₀ hQlt₀ hdvd hd2) (n + 1) (Nat.lt_succ_self _)
            rw [map_sub, sub_eq_zero] at hpow_c; rw [hpow_c, sub_self]
        · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
      have hX_n : coeff (n + 1) (P.subst Q) = 0 := by
        rw [hPQ, coeff_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [hX_n, hPQlt_n, sub_zero] at hdiff
      rw [coeff_shift]; exact hP₁.mul_right_eq_zero.mp hdiff.symm

/-- If `constantCoeff P = 0` and `IsUnit (coeff 1 P)`, then `coeff 1 (contract k (P ^ k))` is a
unit. -/
theorem isUnit_coeff_one_contract_pow (k : ℕ) {P : R⟦X⟧}
    (hP₀ : constantCoeff P = 0) (hP₁ : IsUnit (coeff 1 P)) :
    IsUnit (coeff 1 (contract k (P ^ k))) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : coeff 1 (contract k (P ^ k)) = coeff 1 P ^ k := by
      rw [coeff_contract, mul_one]
      conv_lhs => rw [← X_mul_shift_of_constantCoeff_zero hP₀]
      rw [mul_pow, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow,
        ← coeff_zero_eq_constantCoeff_apply, coeff_shift]
    rw [hc]; exact hP₁.pow k

/-- For `k ≠ 0` and `k`-aerated `P`, `contract k ((P.substInvOfIsUnit hP₁) ^ k)` equals
`(contract k (P ^ k)).substInvOfIsUnit _`. -/
theorem contract_pow_substInvOfIsUnit_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {P : R⟦X⟧}
    (hP₀ : constantCoeff P = 0) (hP₁ : IsUnit (coeff 1 P)) (hP : IsSupportedOnDvd k (shift P)) :
    contract k ((P.substInvOfIsUnit hP₁) ^ k) =
      (contract k (P ^ k)).substInvOfIsUnit (isUnit_coeff_one_contract_pow k hP₀ hP₁) := by
  set Q := P.substInvOfIsUnit hP₁
  have hQ₀ : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit P hP₁
  have hPk_supp : IsSupportedOnDvd k (P ^ k) :=
    eq_pow_expand_of_shift_supp hk hP₀ hP ▸ isSupportedOnDvd_expand hk _
  have hQk_supp : IsSupportedOnDvd k (Q ^ k) :=
    eq_pow_expand_of_shift_supp hk hQ₀ (substInvOfIsUnit_isSupportedOnDvd hP₀ hP₁ hP) ▸
      isSupportedOnDvd_expand hk _
  have hPk₀ : constantCoeff (contract k (P ^ k)) = 0 := by
    rw [constantCoeff_contract, map_pow, hP₀, zero_pow hk]
  have hQk₀ : constantCoeff (contract k (Q ^ k)) = 0 := by
    rw [constantCoeff_contract, map_pow, hQ₀, zero_pow hk]
  refine eq_substInvOfIsUnit_of_subst_eq_X (contract k (P ^ k)) hPk₀
    (isUnit_coeff_one_contract_pow k hP₀ hP₁) (.of_constantCoeff_zero' hQk₀) ?_
  apply expand_injective k hk
  have hsub : PowerSeries.expand k hk ((contract k (P ^ k)).subst (contract k (Q ^ k))) =
      (contract k (P ^ k)).subst (PowerSeries.expand k hk (contract k (Q ^ k))) :=
    expand_subst k hk (.of_constantCoeff_zero' hQk₀) (contract k (P ^ k))
  rw [hsub, expand_contract_of_isSupportedOnDvd hk hQk_supp,
    ← subst_expand_eq_subst_pow hk (contract k (P ^ k)) (.of_constantCoeff_zero' hQ₀),
    expand_contract_of_isSupportedOnDvd hk hPk_supp,
    ← coe_substAlgHom (.of_constantCoeff_zero' hQ₀), map_pow, coe_substAlgHom,
    subst_substInvOfIsUnit_right P hP₀ hP₁, expand_X]

/-- Implicit reciprocal equation for `contract k (shift (P.substInvOfIsUnit hP₁))`. -/
theorem contract_shift_substInvOfIsUnit_mul {k : ℕ} (hk : k ≠ 0) {P : R⟦X⟧}
    (hP₀ : constantCoeff P = 0) (hP₁ : IsUnit (coeff 1 P)) (hP : IsSupportedOnDvd k (shift P)) :
    contract k (shift (P.substInvOfIsUnit hP₁)) *
      (contract k (shift P)).subst (X * contract k (shift (P.substInvOfIsUnit hP₁)) ^ k) = 1 := by
  rw [← contract_shift_subst_of_isSupportedOnDvd_shift hk hP₀ hP
      (constantCoeff_substInvOfIsUnit P hP₁) (substInvOfIsUnit_isSupportedOnDvd hP₀ hP₁ hP),
    subst_substInvOfIsUnit_right P hP₀ hP₁, shift_X, contract_one hk]

/-- Explicit contraction formula for `shift (P.substInvOfIsUnit hP₁)` via `invOfUnit`. -/
theorem contract_substInvOfIsUnit_of_isSupportedOnDvd {k : ℕ} (hk : k ≠ 0) {P : R⟦X⟧}
    (hP₀ : constantCoeff P = 0) (hP₁ : IsUnit (coeff 1 P)) (hP : IsSupportedOnDvd k (shift P)) :
    contract k (shift (P.substInvOfIsUnit hP₁)) =
      invOfUnit ((contract k (shift P)).subst
        ((contract k (P ^ k)).substInvOfIsUnit (isUnit_coeff_one_contract_pow k hP₀ hP₁)))
        hP₁.unit := by
  set Q := P.substInvOfIsUnit hP₁
  have hQ₀ : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit P hP₁
  have hkPow := isUnit_coeff_one_contract_pow k hP₀ hP₁
  have hQk_eq : X * contract k (shift Q) ^ k = (contract k (P ^ k)).substInvOfIsUnit hkPow := by
    rw [← contract_pow_substInvOfIsUnit_of_isSupportedOnDvd hk hP₀ hP₁ hP,
      eq_pow_expand_of_shift_supp hk hQ₀ (substInvOfIsUnit_isSupportedOnDvd hP₀ hP₁ hP),
      contract_expand hk]
  set E := (contract k (shift P)).subst ((contract k (P ^ k)).substInvOfIsUnit hkPow)
  have hEu : constantCoeff E = (hP₁.unit : R) := by
    have h0 := constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_substInvOfIsUnit (contract k (P ^ k)) hkPow) (contract k (shift P))
    rw [Algebra.algebraMap_self_apply] at h0
    rw [constantCoeff_eq, h0, constantCoeff_contract, ← coeff_zero_eq_constantCoeff_apply,
      coeff_shift, hP₁.unit_spec]
  have hmul : contract k (shift Q) * E = 1 := by
    simpa [E, ← hQk_eq] using contract_shift_substInvOfIsUnit_mul hk hP₀ hP₁ hP
  calc contract k (shift Q)
      = (contract k (shift Q) * E) * invOfUnit E hP₁.unit := by
        rw [mul_assoc, mul_invOfUnit E hP₁.unit hEu, mul_one]
    _ = invOfUnit E hP₁.unit := by rw [hmul, one_mul]

end SubstAndContract

/-! ### 6. Concrete Integer Witnesses -/

section Witnesses

/-- Concrete `ℤ⟦X⟧` witness for `expand` and `contract`. -/
theorem contract_expand_and_not_isSupportedOnDvd_int :
    contract 3 ((1 + 2 * X + 3 * X ^ 2 : ℤ⟦X⟧).expand 3 (by decide)) = 1 + 2 * X + 3 * X ^ 2 ∧
      ¬ IsSupportedOnDvd 2 (1 + X : ℤ⟦X⟧) := by
  refine ⟨contract_expand (by decide) _, fun h ↦ ?_⟩
  have h1 := isSupportedOnDvd_iff.mp h 1 (by decide)
  simp at h1

/-- Concrete `ℤ⟦X⟧` witness for `slice` and `IsModSupported`. -/
theorem isModSupported_and_slice_int_witness :
    let f : ℤ⟦X⟧ := X ^ 2 * (1 + 7 * X : ℤ⟦X⟧).expand 3 (by decide)
    IsModSupported 3 2 f ∧ slice 3 2 f = 1 + 7 * X ∧ ¬ IsModSupported 3 1 f := by
  intro f
  refine ⟨isModSupported_X_pow_mul_expand (by decide) 2 _, slice_X_pow_mul (by decide) _, ?_⟩
  intro h
  have hc := isModSupported_iff.mp h 2 (by decide)
  have hf2 : coeff 2 f = 1 := by
    rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_expand]
    simp
  exact one_ne_zero (hf2 ▸ hc)

/-- Concrete `ℤ⟦X⟧` witness for `aeratedShift` and sharpness of `aeratedShift_injOn`. -/
theorem aeratedShift_int_witness :
    aeratedShift 3 (by decide) (X + 2 * X ^ 2 : ℤ⟦X⟧) = X + 2 * X ^ 4 ∧
      aeratedShift 3 (by decide) (1 + X : ℤ⟦X⟧) = aeratedShift 3 (by decide) X := by
  refine ⟨?_, by rw [aeratedShift_def, aeratedShift_def, shift_add, shift_one, zero_add]⟩
  rw [aeratedShift_def, shift_add, shift_X, show (2 : ℤ⟦X⟧) * X ^ 2 = X * (2 * X) by ring,
    shift_X_mul]
  ext n; simp only [map_add, map_mul, expand_X, coeff_X, map_ofNat]
  rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_X_pow]

/-- Concrete `ℤ⟦X⟧` witness for `substInvOfIsUnit_isSupportedOnDvd`. -/
theorem substInvOfIsUnit_isSupportedOnDvd_int_witness :
    let P : ℤ⟦X⟧ := X - X ^ 4
    IsSupportedOnDvd 3 (shift (P.substInvOfIsUnit (by simp [P]))) ∧
      coeff 2 (P.substInvOfIsUnit (by simp [P])) = 0 ∧
      coeff 3 (P.substInvOfIsUnit (by simp [P])) = 0 := by
  intro P
  have hP₀ : constantCoeff P = 0 := by simp [P]
  have hP₁ : IsUnit (coeff 1 P) := by simp [P]
  have hP_supp : IsSupportedOnDvd 3 (shift P) := by
    have hP_eq : P = X * (1 - (X : ℤ⟦X⟧).expand 3 (by decide)) := by simp [P, expand_X]; ring
    rw [hP_eq, shift_X_mul]
    exact (IsSupportedOnDvd.one 3).sub (isSupportedOnDvd_expand (by decide) (X : ℤ⟦X⟧))
  have hQ := substInvOfIsUnit_isSupportedOnDvd hP₀ hP₁ hP_supp
  exact ⟨hQ, by simpa [coeff_shift] using isSupportedOnDvd_iff.mp hQ 1 (by decide),
    by simpa [coeff_shift] using isSupportedOnDvd_iff.mp hQ 2 (by decide)⟩

end Witnesses

end PowerSeries
