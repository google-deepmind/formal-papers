module

public import PaperLib.Analysis.Nevanlinna.WeightedDeficiency
public import Mathlib.Data.ENat.Basic

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Lindelof

/-!
# Lahiri Weighted Value Sharing and Yi's Auxiliary Functions `H` and `V`

This module builds Banerjee's weighted-sharing multiplicity inequality, `n`-th power set-sharing
reductions, and Yi's auxiliary functions `H` and `V` on top of the canonical weighted-sharing
definitions `ValueDistribution.ShareValueWithWeight`, `ValueDistribution.ShareSetWithWeight`, and
`ValueDistribution.sharedSimpleCounting` in `PaperLib.Analysis.Nevanlinna.WeightedDeficiency`.

## Main declarations

- `ValueDistribution.truncatedWeight`: truncated multiplicity weight `m ↦ min m (k + 1)` for
  finite `k : ℕ` and the identity for `k = ⊤`.
- `ValueDistribution.SharesValueWithWeight`, `ValueDistribution.SharesValueCM`,
  `ValueDistribution.SharesValueIM`: aliases for `ValueDistribution.ShareValueWithWeight` at
  weight `k`, `⊤` (`CM`), and `0` (`IM`).
- `ValueDistribution.valueMultiplicity_unique_at`, `ValueDistribution.setMultiplicity`,
  `ValueDistribution.SharesSetWithWeight`: finite-set multiplicity, finite-set specialization of
  `ValueDistribution.ShareSetWithWeight`, and `n`-th power reduction formulas
  (`valueMultiplicity_pow_div_one`, `valueMultiplicity_pow_div_top`,
  `valueMultiplicity_pow_div_zero`, `sharesValueWithWeight_pow_div_one_iff`).
- `ValueDistribution.sharedSimpleLogCounting`, `ValueDistribution.sharedHigherLogCounting`,
  `ValueDistribution.sharedEqualGeTwoLogCounting`, `ValueDistribution.sharedDiffLogCounting`:
  shared-value logarithmic counting functions `N_E^{1)}`, `N̄_L`, `N̄_E^{(2}`, and `N̄_*`.
- `ValueDistribution.banerjee_weighted_sharing_ineq`: Banerjee's weighted-sharing multiplicity
  inequality relating `N̄`, `N_E^{1)}`, `N̄_*`, and `N`.
- `ValueDistribution.yiAuxH`, `ValueDistribution.yiAuxV`: Yi's auxiliary meromorphic functions
  `H = (F'' / F' - 2 F' / (F - 1)) - (G'' / G' - 2 G' / (G - 1))` and
  `V = F' / (F (F - 1)) - G' / (G (G - 1))`.
- `ValueDistribution.sharedSimpleLogCounting_le_logCounting_yiAuxH_zero`,
  `ValueDistribution.logCounting_yiAuxH_top_le`: local zero and pole bounds for `H`
  (Lahiri–Banerjee).
- `ValueDistribution.yiAuxV_zero_order_at_pole`, `ValueDistribution.logCounting_yiAuxV_top_le`:
  local pole-zero order and pole counting bounds for `V`.
- `ValueDistribution.exists_moebius_of_yiAuxH_eq_zero`,
  `ValueDistribution.exists_const_mul_of_yiAuxV_eq_zero`: Yi's integration theorems when `H ≡ 0`
  or `V ≡ 0` outside a discrete set.

## References

* Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
  Sharing Two Sets*, arXiv:2103.03630 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Function.locallyFinsuppWithin MeromorphicOn Polynomial Set Topology

namespace ValueDistribution

/-! ### Part 1: Lahiri Weighted Value and Set Sharing -/

section WeightedSharing

/-- Lahiri's truncated multiplicity weight: for finite `k₀ : ℕ`, sends multiplicity `m` to
`min m (k₀ + 1)` (i.e., `m` if `m ≤ k₀` and `k₀ + 1` if `m > k₀`); for `k = ⊤`, sends `m` to `m`.
-/
def truncatedWeight (m : ℕ) (k : ℕ∞) : ℕ :=
  match k with
  | ⊤ => m
  | (k₀ : ℕ) => min m (k₀ + 1)

@[simp] theorem truncatedWeight_top (m : ℕ) : truncatedWeight m ⊤ = m := by rfl

@[simp] theorem truncatedWeight_coe (m k₀ : ℕ) :
    truncatedWeight m (k₀ : ℕ∞) = min m (k₀ + 1) := by rfl

@[simp] theorem truncatedWeight_zero_left (k : ℕ∞) : truncatedWeight 0 k = 0 := by
  cases k with | top => rfl | coe k₀ => simp

theorem truncatedWeight_zero_right (m : ℕ) : truncatedWeight m 0 = min m 1 := by rfl

@[simp] theorem truncatedWeight_eq_zero_iff {m : ℕ} {k : ℕ∞} :
    truncatedWeight m k = 0 ↔ m = 0 := by
  cases k with | top => simp | coe k₀ => simp

theorem truncatedWeight_pos_iff {m : ℕ} {k : ℕ∞} : 0 < truncatedWeight m k ↔ 0 < m := by
  cases k with | top => simp | coe k₀ => simp

theorem truncatedWeight_le_left (m : ℕ) (k : ℕ∞) : truncatedWeight m k ≤ m := by
  cases k with | top => exact le_rfl | coe k₀ => exact min_le_left m (k₀ + 1)

theorem truncatedWeight_mono_right {m : ℕ} {p k : ℕ∞} (h : p ≤ k) :
    truncatedWeight m p ≤ truncatedWeight m k := by
  cases k with
  | top => exact truncatedWeight_le_left m p
  | coe k₀ =>
    cases p with
    | top => exact (not_le_of_gt (ENat.natCast_lt_top k₀) h).elim
    | coe p₀ => have := ENat.natCast_le_natCast.mp h; simp only [truncatedWeight_coe]; omega

theorem truncatedWeight_eq_of_le {m n : ℕ} {p k : ℕ∞} (hpk : p ≤ k)
    (h : truncatedWeight m k = truncatedWeight n k) :
    truncatedWeight m p = truncatedWeight n p := by
  cases k with
  | top => simp only [truncatedWeight_top] at h; rw [h]
  | coe k₀ =>
    cases p with
    | top => exact (not_le_of_gt (ENat.natCast_lt_top k₀) hpk).elim
    | coe p₀ =>
      have := ENat.natCast_le_natCast.mp hpk; simp only [truncatedWeight_coe] at h ⊢; omega

private lemma truncatedWeight_coe_enat (m : ℕ) (k : ℕ∞) :
    (truncatedWeight m k : ℕ∞) = min (m : ℕ∞) (k + 1) := by
  cases k with
  | top => simp
  | coe k₀ => simp [truncatedWeight_coe]; rfl

/-- Two functions `f, g : ℂ → ℂ` share a value `a : WithTop ℂ` with weight `k : ℕ∞` in Lahiri's
sense (`ValueDistribution.ShareValueWithWeight`). -/
@[expose] def SharesValueWithWeight (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) : Prop :=
  ShareValueWithWeight f g a k

/-- Two functions `f, g : ℂ → ℂ` share a value `a : WithTop ℂ` counting multiplicities (`CM`),
i.e., with weight `⊤`. -/
@[expose] def SharesValueCM (f g : ℂ → ℂ) (a : WithTop ℂ) : Prop := ShareValueWithWeight f g a ⊤

/-- Two functions `f, g : ℂ → ℂ` share a value `a : WithTop ℂ` ignoring multiplicities (`IM`),
i.e., with weight `0`. -/
@[expose] def SharesValueIM (f g : ℂ → ℂ) (a : WithTop ℂ) : Prop := ShareValueWithWeight f g a 0

theorem sharesValueWithWeight_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesValueWithWeight f g a k ↔
      ∀ z : ℂ, truncatedWeight (valueMultiplicity f a z) k =
        truncatedWeight (valueMultiplicity g a z) k := by
  rw [SharesValueWithWeight, shareValueWithWeight_iff]
  simp_rw [← truncatedWeight_coe_enat, Nat.cast_inj]

theorem sharesValueCM_iff (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesValueCM f g a ↔ ∀ z : ℂ, valueMultiplicity f a z = valueMultiplicity g a z := by
  rw [SharesValueCM, shareValueWithWeight_iff]
  simp

theorem sharesValueIM_iff (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesValueIM f g a ↔
      ∀ z : ℂ, 0 < valueMultiplicity f a z ↔ 0 < valueMultiplicity g a z := by
  have htr : ∀ m : ℕ, min (m : ℕ∞) (0 + 1) = (truncatedWeight m 0 : ℕ∞) := fun m ↦ by
    simpa using (truncatedWeight_coe_enat m 0).symm
  rw [SharesValueIM, shareValueWithWeight_iff]
  simp_rw [htr, Nat.cast_inj, truncatedWeight_zero_right]
  exact forall_congr' fun _ ↦ by omega

/-- Weighted value sharing is downward monotone in the weight parameter. -/
theorem SharesValueWithWeight.mono {f g : ℂ → ℂ} {a : WithTop ℂ} {p k : ℕ∞} (hpk : p ≤ k)
    (h : SharesValueWithWeight f g a k) : SharesValueWithWeight f g a p :=
  shareValueWithWeight_mono h hpk

theorem SharesValueWithWeight.refl (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesValueWithWeight f f a k := rfl

theorem SharesValueWithWeight.symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesValueWithWeight f g a k) : SharesValueWithWeight g f a k :=
  shareValueWithWeight_symm h

theorem SharesValueWithWeight.trans {f g h : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h1 : SharesValueWithWeight f g a k) (h2 : SharesValueWithWeight g h a k) :
    SharesValueWithWeight f h a k := Eq.trans h1 h2

/-- Weighted value sharing is invariant under codiscrete equality of functions. -/
theorem SharesValueWithWeight.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂)
    (h : SharesValueWithWeight f₁ g₁ a k) : SharesValueWithWeight f₂ g₂ a k := by
  rw [SharesValueWithWeight, shareValueWithWeight_iff] at h ⊢
  intro z
  rw [← valueMultiplicity_congr_codiscrete hf a z, ← valueMultiplicity_congr_codiscrete hg a z]
  exact h z

/-- Weighted sharing of any weight `k : ℕ∞` implies ignoring-multiplicity (`IM`) sharing. -/
theorem SharesValueWithWeight.to_IM {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesValueWithWeight f g a k) : SharesValueIM f g a := h.mono bot_le

/-- Functions sharing `a` with any weight `k : ℕ∞` (in particular, `IM`) have equal truncated
logarithmic counting functions `N̄(r, a; f) = N̄(r, a; g)`. -/
theorem SharesValueWithWeight.truncatedLogCounting_eq {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesValueWithWeight f g a k) :
    truncatedLogCounting f a = truncatedLogCounting g a :=
  truncatedLogCounting_eq_of_shareValueWithWeight h

/-- Functions sharing `a` ignoring multiplicities have equal truncated counting functions. -/
theorem SharesValueIM.truncatedLogCounting_eq {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesValueIM f g a) : truncatedLogCounting f a = truncatedLogCounting g a :=
  truncatedLogCounting_eq_of_shareValueWithWeight h

/-- Functions sharing `a` counting multiplicities have equal logarithmic counting functions
`N(r, a; f) = N(r, a; g)`. -/
theorem SharesValueCM.logCounting_eq {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesValueCM f g a) : logCounting f a = logCounting g a := by
  rw [← logCounting_valueDivisor, ← logCounting_valueDivisor]
  congr 1; ext z
  rw [← natCast_valueMultiplicity f a z, ← natCast_valueMultiplicity g a z,
    (sharesValueCM_iff f g a).mp h z]

/-- Multiplicity dichotomy for finite-weight sharing: if `f` and `g` share `a` with finite weight
`k₀`, then at every `z ∈ ℂ` either their multiplicities coincide or both are at least `k₀ + 1`. -/
theorem SharesValueWithWeight.eq_or_ge_succ {f g : ℂ → ℂ} {a : WithTop ℂ} {k₀ : ℕ}
    (h : SharesValueWithWeight f g a (k₀ : ℕ∞)) (z : ℂ) :
    valueMultiplicity f a z = valueMultiplicity g a z ∨
      (k₀ + 1 ≤ valueMultiplicity f a z ∧ k₀ + 1 ≤ valueMultiplicity g a z) := by
  have hz := (sharesValueWithWeight_def f g a k₀).mp h z
  simp only [truncatedWeight_coe] at hz; omega

/-! ### Uniqueness of Values, Set Sharing, and `n`-th Power Reductions -/

private lemma valueMultiplicity_one (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity f 1 z = (divisor (fun w ↦ f w - 1) univ z).toNat := by
  simpa [← WithTop.coe_one] using valueMultiplicity_coe f 1 z

private lemma meromorphic_sub_const {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    Meromorphic (fun w ↦ f w - c) := fun z ↦ by have := hf z; fun_prop

private lemma meromorphicOrderAt_eq_neg_top_mult {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z) :
    meromorphicOrderAt f z = (-(valueMultiplicity f ⊤ z : ℤ) : ℤ) := by
  have hdiv := valueMultiplicity_top f z
  rw [divisor_apply hf.meromorphicOn (mem_univ z)] at hdiv
  cases hord : meromorphicOrderAt f z with
  | top => simp [hord] at hdiv; omega
  | coe n => simp only [hord, WithTop.untop₀_coe] at hdiv; exact congrArg WithTop.some (by omega)

private lemma meromorphicOrderAt_lt_zero_of_pole {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z) : meromorphicOrderAt f z < 0 := by
  rw [meromorphicOrderAt_eq_neg_top_mult hf hp]; exact WithTop.coe_lt_coe.mpr (by omega)

private lemma meromorphicOrderAt_nonneg_of_top_zero {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (htop : valueMultiplicity f ⊤ z = 0) : (0 : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  by_contra hlt; push Not at hlt
  have hdiv := valueMultiplicity_top f z
  rw [divisor_apply hf.meromorphicOn (mem_univ z), htop] at hdiv
  lift meromorphicOrderAt f z to ℤ using hlt.ne_top with n hn
  have hn_neg : n < 0 := WithTop.coe_lt_coe.mp (hn ▸ hlt)
  simp only [WithTop.untop₀_coe] at hdiv; omega

private lemma meromorphicOrderAt_sub_const_nonneg {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (htop : valueMultiplicity f ⊤ z = 0) (c : ℂ) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ f w - c) z := by
  have hsub : (fun w ↦ f w - c) = f + (fun _ ↦ -c) := by ext w; simp [sub_eq_add_neg]
  rw [hsub]
  exact le_trans (le_min (meromorphicOrderAt_nonneg_of_top_zero hf htop)
    analyticAt_const.meromorphicOrderAt_nonneg)
    (meromorphicOrderAt_add (hf z) (MeromorphicAt.const (-c) z))

private lemma meromorphicOrderAt_sub_const_eq_of_pole {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z) (c : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - c) z = meromorphicOrderAt f z := by
  have hsub : (fun w ↦ f w - c) = f + (fun _ ↦ -c) := by ext w; simp [sub_eq_add_neg]
  rw [hsub]
  exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-c) z)
    ((meromorphicOrderAt_lt_zero_of_pole hf hp).trans_le analyticAt_const.meromorphicOrderAt_nonneg)

private lemma meromorphicOrderAt_sub_one_eq_mult {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (h : 0 < valueMultiplicity f 1 z) :
    meromorphicOrderAt (fun w ↦ f w - 1) z = (valueMultiplicity f 1 z : ℤ) := by
  have hdiv := valueMultiplicity_one f z
  rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z)] at hdiv
  cases hord : meromorphicOrderAt (fun w ↦ f w - 1) z with
  | top => simp [hord] at hdiv; omega
  | coe n => simp only [hord, WithTop.untop₀_coe] at hdiv; exact congrArg WithTop.some (by omega)

private lemma meromorphicOrderAt_eq_zero_mult {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (h : 0 < valueMultiplicity f 0 z) :
    meromorphicOrderAt f z = (valueMultiplicity f 0 z : ℤ) := by
  have hdiv := valueMultiplicity_zero f z
  rw [divisor_apply hf.meromorphicOn (mem_univ z)] at hdiv
  cases hord : meromorphicOrderAt f z with
  | top => simp [hord] at hdiv; omega
  | coe n => simp only [hord, WithTop.untop₀_coe] at hdiv; exact congrArg WithTop.some (by omega)

/-- At any point `z ∈ ℂ`, a meromorphic function `f` takes at most one value `a : WithTop ℂ` with
positive multiplicity. -/
theorem valueMultiplicity_unique_at {f : ℂ → ℂ} (hf : Meromorphic f) {a b : WithTop ℂ} {z : ℂ}
    (ha : 0 < valueMultiplicity f a z) (hb : 0 < valueMultiplicity f b z) : a = b :=
  valueMultiplicity_eq_of_pos_of_pos hf ha hb

/-- If `f` is meromorphic and has positive `a`-point multiplicity at `z`, then its `b`-point
multiplicity vanishes at `z` for every `b ≠ a`. -/
theorem valueMultiplicity_eq_zero_of_ne {f : ℂ → ℂ} (hf : Meromorphic f) {a b : WithTop ℂ}
    (hab : a ≠ b) {z : ℂ} (ha : 0 < valueMultiplicity f a z) : valueMultiplicity f b z = 0 := by
  by_contra hne; exact hab (valueMultiplicity_unique_at hf ha (Nat.pos_of_ne_zero hne))

/-- Combined multiplicity of `z ∈ ℂ` as an `S`-point of `f` for a finite set
`S : Finset (WithTop ℂ)`. -/
noncomputable def setMultiplicity (f : ℂ → ℂ) (S : Finset (WithTop ℂ)) (z : ℂ) : ℕ :=
  ∑ a ∈ S, valueMultiplicity f a z

theorem setMultiplicity_def (f : ℂ → ℂ) (S : Finset (WithTop ℂ)) (z : ℂ) :
    setMultiplicity f S z = ∑ a ∈ S, valueMultiplicity f a z := by rfl

@[simp] theorem setMultiplicity_singleton (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    setMultiplicity f {a} z = valueMultiplicity f a z := by simp [setMultiplicity_def]

theorem setMultiplicity_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (S : Finset (WithTop ℂ)) (z : ℂ) : setMultiplicity f S z = setMultiplicity g S z := by
  simp only [setMultiplicity_def]
  exact Finset.sum_congr rfl fun a _ ↦ valueMultiplicity_congr_codiscrete hfg a z

/-- Two functions `f, g : ℂ → ℂ` share a finite set `S : Finset (WithTop ℂ)` with weight `k : ℕ∞`
in Lahiri's sense (`ValueDistribution.ShareSetWithWeight`). -/
@[expose] def SharesSetWithWeight (f g : ℂ → ℂ) (S : Finset (WithTop ℂ)) (k : ℕ∞) : Prop :=
  ShareSetWithWeight f g (S : Set (WithTop ℂ)) k

theorem sharesSetWithWeight_def (f g : ℂ → ℂ) (S : Finset (WithTop ℂ)) (k : ℕ∞) :
    SharesSetWithWeight f g S k ↔
      ∀ z : ℂ, truncatedWeight (∑ a ∈ S, valueMultiplicity f a z) k =
        truncatedWeight (∑ a ∈ S, valueMultiplicity g a z) k := by
  rw [SharesSetWithWeight, shareSetWithWeight_finset_iff]
  simp_rw [← truncatedWeight_coe_enat, Nat.cast_inj]

@[simp] theorem sharesSetWithWeight_singleton_iff (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesSetWithWeight f g {a} k ↔ SharesValueWithWeight f g a k := by
  simpa [SharesSetWithWeight, SharesValueWithWeight] using shareSetWithWeight_singleton f g a k

theorem SharesSetWithWeight.mono {f g : ℂ → ℂ} {S : Finset (WithTop ℂ)} {p k : ℕ∞}
    (hpk : p ≤ k) (h : SharesSetWithWeight f g S k) : SharesSetWithWeight f g S p :=
  shareSetWithWeight_mono h hpk

theorem SharesSetWithWeight.refl (f : ℂ → ℂ) (S : Finset (WithTop ℂ)) (k : ℕ∞) :
    SharesSetWithWeight f f S k := rfl

theorem SharesSetWithWeight.symm {f g : ℂ → ℂ} {S : Finset (WithTop ℂ)} {k : ℕ∞}
    (h : SharesSetWithWeight f g S k) : SharesSetWithWeight g f S k :=
  shareSetWithWeight_symm h

theorem SharesSetWithWeight.trans {f g h : ℂ → ℂ} {S : Finset (WithTop ℂ)} {k : ℕ∞}
    (h1 : SharesSetWithWeight f g S k) (h2 : SharesSetWithWeight g h S k) :
    SharesSetWithWeight f h S k := Eq.trans h1 h2

theorem SharesSetWithWeight.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ} {S : Finset (WithTop ℂ)}
    {k : ℕ∞} (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂)
    (h : SharesSetWithWeight f₁ g₁ S k) : SharesSetWithWeight f₂ g₂ S k := by
  rw [sharesSetWithWeight_def] at h ⊢
  intro z
  simp_rw [← setMultiplicity_def, ← setMultiplicity_congr_codiscrete hf,
    ← setMultiplicity_congr_codiscrete hg, setMultiplicity_def]
  exact h z

private lemma meromorphicOrderAt_sub_const_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - c) z ≠ ⊤ := fun htop ↦
  hne ⟨c, (((meromorphic_sub_const hf c).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw⟩

private lemma pow_sub_pow_eq_prod {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (S₁ : Finset ℂ) (hS₁ : ∀ w : ℂ, w ∈ S₁ ↔ w ^ n = a ^ n) (w : ℂ) :
    w ^ n - a ^ n = ∏ b ∈ S₁, (w - b) := by
  classical
  set P : ℂ[X] := X ^ n - C (a ^ n)
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C (a ^ n) (by omega)
  have hsep : P.Separable :=
    Polynomial.separable_X_pow_sub_C (a ^ n) (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero n ha)
  have hP_eq : P = (P.roots.map fun b ↦ X - C b).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have hset : P.roots.toFinset = S₁ := by
    ext b
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def, hS₁]
    simp [P, sub_eq_zero]
  have heval := congrArg (Polynomial.eval w) hP_eq
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map] at heval
  refine heval.trans ?_
  rw [← hset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hsep)]
  simp

/-- For a non-constant meromorphic function `f`, nonzero `a ∈ ℂ`, and `n ≥ 1`, the `1`-point
multiplicity of `(f / a) ^ n` at `z` equals the sum of the `b`-point multiplicities of `f` at `z`
over the `n`-th roots `S₁ = {b | b ^ n = a ^ n}`. -/
theorem valueMultiplicity_pow_div_one {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (S₁ : Finset ℂ) (hS₁ : ∀ w : ℂ, w ∈ S₁ ↔ w ^ n = a ^ n) (z : ℂ) :
    valueMultiplicity (fun w ↦ (f w / a) ^ n) 1 z = ∑ b ∈ S₁, valueMultiplicity f b z := by
  have han : a ^ n ≠ 0 := pow_ne_zero n ha
  have hfact : (fun w ↦ (f w / a) ^ n - 1) = (a ^ n)⁻¹ • (fun w ↦ ∏ b ∈ S₁, (f w - b)) := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, ← pow_sub_pow_eq_prod ha hn S₁ hS₁ (f w)]
    rw [div_pow]; field_simp [han]
  have hdiv : divisor (fun w ↦ (f w / a) ^ n - 1) univ z =
      ∑ b ∈ S₁, divisor (fun w ↦ f w - b) univ z := by
    rw [hfact, divisor_const_smul (inv_ne_zero han),
      divisor_fun_prod (fun b _ ↦ (meromorphic_sub_const hf b).meromorphicOn)
        (fun b _ x _ ↦ meromorphicOrderAt_sub_const_ne_top hf hne b x)]
    simp [Finset.sum_apply]
  rw [valueMultiplicity_one, hdiv]
  simp_rw [valueMultiplicity_coe]
  by_cases hpole : 0 < valueMultiplicity f ⊤ z
  · have hneg : ∀ b ∈ S₁, divisor (fun w ↦ f w - b) univ z ≤ 0 := fun b _ ↦ by
      rw [divisor_apply (meromorphic_sub_const hf b).meromorphicOn (mem_univ z),
        meromorphicOrderAt_sub_const_eq_of_pole hf hpole b,
        meromorphicOrderAt_eq_neg_top_mult hf hpole, WithTop.untop₀_coe]; omega
    rw [Int.toNat_of_nonpos (Finset.sum_nonpos hneg)]
    exact (Finset.sum_eq_zero fun b hb ↦ Int.toNat_of_nonpos (hneg b hb)).symm
  · have hpos : ∀ b ∈ S₁, 0 ≤ divisor (fun w ↦ f w - b) univ z := fun b _ ↦ by
      rw [divisor_apply (meromorphic_sub_const hf b).meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr
        (meromorphicOrderAt_sub_const_nonneg hf (Nat.eq_zero_of_not_pos hpole) b)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg (Finset.sum_nonneg hpos), Nat.cast_sum]
    exact Finset.sum_congr rfl fun b hb ↦ (Int.toNat_of_nonneg (hpos b hb)).symm

/-- For meromorphic `f`, nonzero `a ∈ ℂ`, and `n : ℕ`, the pole multiplicity of `(f / a) ^ n` at
`z` is `n` times the pole multiplicity of `f` at `z`. -/
theorem valueMultiplicity_pow_div_top {f : ℂ → ℂ} (hf : Meromorphic f) {a : ℂ} (ha : a ≠ 0)
    (n : ℕ) (z : ℂ) :
    valueMultiplicity (fun w ↦ (f w / a) ^ n) ⊤ z = n * valueMultiplicity f ⊤ z := by
  have hfact : (fun w ↦ (f w / a) ^ n) = (a ^ n)⁻¹ • (fun w ↦ f w ^ n) := by
    ext w; simp only [Pi.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul, mul_pow, inv_pow]
  rw [valueMultiplicity_top, valueMultiplicity_top, hfact,
    divisor_const_smul (inv_ne_zero (pow_ne_zero n ha)), divisor_fun_pow hf.meromorphicOn n]
  simp only [coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
  by_cases hd : divisor f univ z ≤ 0
  · apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by nlinarith), Int.toNat_of_nonneg (by omega)]; ring
  · rw [Int.toNat_of_nonpos (by nlinarith), Int.toNat_of_nonpos (by omega), mul_zero]

/-- For meromorphic `f`, nonzero `a ∈ ℂ`, and `n : ℕ`, the zero multiplicity of `(f / a) ^ n` at
`z` is `n` times the zero multiplicity of `f` at `z`. -/
theorem valueMultiplicity_pow_div_zero {f : ℂ → ℂ} (hf : Meromorphic f) {a : ℂ} (ha : a ≠ 0)
    (n : ℕ) (z : ℂ) :
    valueMultiplicity (fun w ↦ (f w / a) ^ n) 0 z = n * valueMultiplicity f 0 z := by
  have hfact : (fun w ↦ (f w / a) ^ n) = (a ^ n)⁻¹ • (fun w ↦ f w ^ n) := by
    ext w; simp only [Pi.smul_apply, smul_eq_mul]; rw [div_eq_inv_mul, mul_pow, inv_pow]
  rw [valueMultiplicity_zero, valueMultiplicity_zero, hfact,
    divisor_const_smul (inv_ne_zero (pow_ne_zero n ha)), divisor_fun_pow hf.meromorphicOn n]
  simp only [coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
  by_cases hd : 0 ≤ divisor f univ z
  · apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by nlinarith), Int.toNat_of_nonneg hd]
  · rw [Int.toNat_of_nonpos (by nlinarith), Int.toNat_of_nonpos (by omega), mul_zero]

/-- Weighted `1`-value sharing of `(f / a) ^ n` and `(g / a) ^ n` is equivalent to weighted set
sharing of `S₁ = {b | b ^ n = a ^ n}` for non-constant meromorphic functions `f, g`. -/
theorem sharesValueWithWeight_pow_div_one_iff {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hgnc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (S₁ : Finset ℂ) (hS₁ : ∀ w : ℂ, w ∈ S₁ ↔ w ^ n = a ^ n) (k : ℕ∞) :
    SharesValueWithWeight (fun w ↦ (f w / a) ^ n) (fun w ↦ (g w / a) ^ n) 1 k ↔
      SharesSetWithWeight f g (S₁.image WithTop.some) k := by
  rw [SharesValueWithWeight, shareValueWithWeight_iff,
    SharesSetWithWeight, shareSetWithWeight_finset_iff]
  simp only [Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)]
  exact forall_congr' fun z ↦ by
    rw [valueMultiplicity_pow_div_one hf hfnc ha hn S₁ hS₁ z,
      valueMultiplicity_pow_div_one hg hgnc ha hn S₁ hS₁ z]

end WeightedSharing

/-! ### Part 2: Sharing Counting Functions and Banerjee's Multiplicity Inequality -/

section SharingCounting

/-- The counting function `N_E^{1)}(r, a; f, g)` of common simple `a`-points of `f` and `g`,
defined via `ValueDistribution.sharedSimpleCounting`. -/
@[expose] noncomputable def sharedSimpleLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  sharedSimpleCounting f g a

theorem sharedSimpleLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedSimpleLogCounting f g a =
      (filterDivisor (valueDivisor f a)
        (fun z _ ↦ valueMultiplicity f a z = 1 ∧
          valueMultiplicity g a z = 1)).truncate₁.logCounting := by
  have hdiv : sharedSimpleDivisor f g a =
      (filterDivisor (valueDivisor f a)
        (fun z _ ↦ valueMultiplicity f a z = 1 ∧ valueMultiplicity g a z = 1)).truncate₁ := by
    ext z; classical
    have hf := natCast_valueMultiplicity f a z
    simp only [sharedSimpleDivisor_apply, truncate_apply, filterDivisor_apply]
    split_ifs <;> omega
  ext r
  rw [sharedSimpleLogCounting, sharedSimpleCounting_def, hdiv]

/-- The reduced counting function `N̄_L(r, a; f, g)` of common `a`-points of `f` and `g` whose
multiplicity in `f` is strictly greater than its multiplicity in `g`. -/
noncomputable def sharedHigherLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor f a)
    (fun z _ ↦ 0 < valueMultiplicity g a z ∧
      valueMultiplicity g a z < valueMultiplicity f a z)).truncate₁.logCounting

theorem sharedHigherLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedHigherLogCounting f g a =
      (filterDivisor (valueDivisor f a)
        (fun z _ ↦ 0 < valueMultiplicity g a z ∧
          valueMultiplicity g a z < valueMultiplicity f a z)).truncate₁.logCounting := by rfl

/-- The reduced counting function `N̄_E^{(2}(r, a; f, g)` of common `a`-points of `f` and `g`
with equal multiplicity at least `2`. -/
noncomputable def sharedEqualGeTwoLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor f a)
    (fun z _ ↦ 2 ≤ valueMultiplicity f a z ∧
      valueMultiplicity f a z = valueMultiplicity g a z)).truncate₁.logCounting

theorem sharedEqualGeTwoLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedEqualGeTwoLogCounting f g a =
      (filterDivisor (valueDivisor f a)
        (fun z _ ↦ 2 ≤ valueMultiplicity f a z ∧
          valueMultiplicity f a z = valueMultiplicity g a z)).truncate₁.logCounting := by rfl

/-- The reduced counting function `N̄_*(r, a; f, g)` of common `a`-points of `f` and `g` having
unequal multiplicities. -/
noncomputable def sharedDiffLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (filterDivisor (valueDivisor f a)
    (fun z _ ↦ 0 < valueMultiplicity f a z ∧ 0 < valueMultiplicity g a z ∧
      valueMultiplicity f a z ≠ valueMultiplicity g a z)).truncate₁.logCounting

theorem sharedDiffLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedDiffLogCounting f g a =
      (filterDivisor (valueDivisor f a)
        (fun z _ ↦ 0 < valueMultiplicity f a z ∧ 0 < valueMultiplicity g a z ∧
          valueMultiplicity f a z ≠ valueMultiplicity g a z)).truncate₁.logCounting := by rfl

private lemma filter_truncate₁_symm {f g : ℂ → ℂ} {a : WithTop ℂ} {P Q : ℂ → Prop}
    (hPQ : ∀ z, (0 < valueMultiplicity f a z ∧ P z) ↔ (0 < valueMultiplicity g a z ∧ Q z)) :
    (filterDivisor (valueDivisor f a) (fun z _ ↦ P z)).truncate₁ =
      (filterDivisor (valueDivisor g a) (fun z _ ↦ Q z)).truncate₁ := by
  ext z; classical
  have hf := natCast_valueMultiplicity f a z; have hg := natCast_valueMultiplicity g a z
  have h := hPQ z
  simp only [truncate_apply, filterDivisor_apply]
  by_cases hP : P z <;> by_cases hQ : Q z <;> simp only [hP, hQ, ite_true, ite_false] <;>
    simp only [hP, hQ, and_true, and_false, iff_false, false_iff, not_lt, Nat.le_zero] at h <;>
    omega

theorem sharedSimpleLogCounting_symm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedSimpleLogCounting f g a = sharedSimpleLogCounting g f a :=
  funext fun r ↦ sharedSimpleCounting_symm f g a r

theorem sharedEqualGeTwoLogCounting_symm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedEqualGeTwoLogCounting f g a = sharedEqualGeTwoLogCounting g f a :=
  congrArg locallyFinsuppWithin.logCounting (filter_truncate₁_symm fun _ ↦ by omega)

theorem sharedDiffLogCounting_symm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    sharedDiffLogCounting f g a = sharedDiffLogCounting g f a :=
  congrArg locallyFinsuppWithin.logCounting (filter_truncate₁_symm fun _ ↦ by omega)

theorem sharedSimpleLogCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ sharedSimpleLogCounting f g a r :=
  sharedSimpleCounting_nonneg f g a hr

theorem sharedHigherLogCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ sharedHigherLogCounting f g a r :=
  logCounting_truncate_nonneg (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

theorem sharedEqualGeTwoLogCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ sharedEqualGeTwoLogCounting f g a r :=
  logCounting_truncate_nonneg (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

theorem sharedDiffLogCounting_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ sharedDiffLogCounting f g a r :=
  logCounting_truncate_nonneg (filterDivisor_nonneg (valueDivisor_nonneg f a) _) hr

private lemma filter_truncate₁_logCounting_le (f : ℂ → ℂ) (a : WithTop ℂ) (P : ℂ → ℤ → Prop)
    {r : ℝ} (hr : 1 ≤ r) :
    (filterDivisor (valueDivisor f a) P).truncate₁.logCounting r ≤ truncatedLogCounting f a r := by
  rw [← logCounting_valueDivisor_truncate₁]
  exact logCounting_le
    (truncate_mono 1 zero_le_one (filterDivisor_le (valueDivisor_nonneg f a) _)) hr

theorem sharedSimpleLogCounting_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : sharedSimpleLogCounting f g a r ≤ truncatedLogCounting f a r := by
  rw [sharedSimpleLogCounting_def]
  exact filter_truncate₁_logCounting_le f a _ hr

theorem sharedHigherLogCounting_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : sharedHigherLogCounting f g a r ≤ truncatedLogCounting f a r :=
  filter_truncate₁_logCounting_le f a _ hr

theorem sharedEqualGeTwoLogCounting_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : sharedEqualGeTwoLogCounting f g a r ≤ truncatedLogCounting f a r :=
  filter_truncate₁_logCounting_le f a _ hr

theorem sharedDiffLogCounting_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ)
    {r : ℝ} (hr : 1 ≤ r) : sharedDiffLogCounting f g a r ≤ truncatedLogCounting f a r :=
  filter_truncate₁_logCounting_le f a _ hr

/-- Partition of `N̄_*(r, a; f, g)` into points where `f` has strictly higher multiplicity than `g`
and points where `g` has strictly higher multiplicity than `f`. -/
theorem sharedDiffLogCounting_eq_add (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    sharedDiffLogCounting f g a r =
      sharedHigherLogCounting f g a r + sharedHigherLogCounting g f a r := by
  rw [sharedDiffLogCounting_def, sharedHigherLogCounting_def, sharedHigherLogCounting_def,
    ← Pi.add_apply, ← map_add]
  refine congrFun (congrArg locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hf := natCast_valueMultiplicity f a z; have hg := natCast_valueMultiplicity g a z
  simp only [coe_add, Pi.add_apply, truncate_apply, filterDivisor_apply]
  split_ifs <;> omega

/-- If `f` and `g` share `a` with finite weight `m`, every common `a`-point where `f` has strictly
higher multiplicity than `g` must have `f`-multiplicity at least `m + 2`. -/
theorem sharedHigherLogCounting_le_restrictedTruncated {f g : ℂ → ℂ} {a : WithTop ℂ} {m : ℕ}
    (hsh : SharesValueWithWeight f g a (m : ℕ∞)) {r : ℝ} (hr : 1 ≤ r) :
    sharedHigherLogCounting f g a r ≤ restrictedTruncatedLogCounting f a (m + 2 ≤ ·) r := by
  rw [sharedHigherLogCounting_def, restrictedTruncatedLogCounting_def]
  refine logCounting_le (truncate_mono 1 zero_le_one
    (filterDivisor_mono_pred (valueDivisor_nonneg f a) fun z hz ↦ ?_)) hr
  rw [← valueMultiplicity_def]
  rcases hsh.eq_or_ge_succ z with heq | ⟨_, hge⟩ <;> omega

/-- Under `IM` sharing of `a`, the reduced counting function splits into simple common `a`-points,
multiple common `a`-points of equal multiplicity, and common `a`-points of unequal multiplicity. -/
theorem truncatedLogCounting_eq_shared_add {f g : ℂ → ℂ} {a : WithTop ℂ}
    (hIM : SharesValueIM f g a) (r : ℝ) :
    truncatedLogCounting f a r =
      sharedSimpleLogCounting f g a r + sharedEqualGeTwoLogCounting f g a r +
        sharedDiffLogCounting f g a r := by
  rw [← logCounting_valueDivisor_truncate₁, sharedSimpleLogCounting_def,
    sharedEqualGeTwoLogCounting_def, sharedDiffLogCounting_def,
    ← Pi.add_apply, ← Pi.add_apply, ← map_add, ← map_add]
  refine congrFun (congrArg locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  have hiff := (sharesValueIM_iff f g a).mp hIM z
  have hf := natCast_valueMultiplicity f a z; have hg := natCast_valueMultiplicity g a z
  simp only [coe_add, Pi.add_apply, truncate_apply, filterDivisor_apply]
  split_ifs <;> omega

theorem sharedSimpleLogCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) :
    sharedSimpleLogCounting f₁ g₁ a = sharedSimpleLogCounting f₂ g₂ a :=
  sharedSimpleCounting_congr_codiscrete hf hg a

theorem sharedHigherLogCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) :
    sharedHigherLogCounting f₁ g₁ a = sharedHigherLogCounting f₂ g₂ a := by
  simp only [sharedHigherLogCounting_def, valueDivisor_congr_codiscrete hf a,
    valueMultiplicity_congr_codiscrete hf a, valueMultiplicity_congr_codiscrete hg a]

theorem sharedEqualGeTwoLogCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) :
    sharedEqualGeTwoLogCounting f₁ g₁ a = sharedEqualGeTwoLogCounting f₂ g₂ a := by
  simp only [sharedEqualGeTwoLogCounting_def, valueDivisor_congr_codiscrete hf a,
    valueMultiplicity_congr_codiscrete hf a, valueMultiplicity_congr_codiscrete hg a]

theorem sharedDiffLogCounting_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) :
    sharedDiffLogCounting f₁ g₁ a = sharedDiffLogCounting f₂ g₂ a := by
  simp only [sharedDiffLogCounting_def, valueDivisor_congr_codiscrete hf a,
    valueMultiplicity_congr_codiscrete hf a, valueMultiplicity_congr_codiscrete hg a]

/-- **Banerjee's weighted-sharing multiplicity inequality**: if `F` and `G` share `a : WithTop ℂ`
with finite weight `m : ℕ`, then for all `r ≥ 1`,
`N̄(r, a; F) + N̄(r, a; G) - N_E^{1)}(r, a; F, G) + (m - 1 / 2) N̄_*(r, a; F, G) ≤`
`(1 / 2) (N(r, a; F) + N(r, a; G))`. -/
theorem banerjee_weighted_sharing_ineq {F G : ℂ → ℂ} {a : WithTop ℂ} {m : ℕ}
    (hsh : SharesValueWithWeight F G a (m : ℕ∞)) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting F a r + truncatedLogCounting G a r -
      sharedSimpleLogCounting F G a r +
      ((m : ℝ) - 1 / 2) * sharedDiffLogCounting F G a r ≤
    (1 / 2 : ℝ) * (logCounting F a r + logCounting G a r) := by
  set DF := valueDivisor F a; set DG := valueDivisor G a
  set DE := (filterDivisor DF
    (fun z _ ↦ valueMultiplicity F a z = 1 ∧ valueMultiplicity G a z = 1)).truncate₁
  set Ds := (filterDivisor DF
    (fun z _ ↦ 0 < valueMultiplicity F a z ∧ 0 < valueMultiplicity G a z ∧
      valueMultiplicity F a z ≠ valueMultiplicity G a z)).truncate₁
  have hdiv : (2 : ℤ) • DF.truncate₁ + (2 : ℤ) • DG.truncate₁ - (2 : ℤ) • DE +
      (2 * (m : ℤ) - 1) • Ds ≤ DF + DG := by
    intro z; classical
    have hF := natCast_valueMultiplicity F a z; have hG := natCast_valueMultiplicity G a z
    have hIM := (sharesValueIM_iff F G a).mp hsh.to_IM z; have hcm := hsh.eq_or_ge_succ z
    simp only [coe_add, coe_sub, coe_zsmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id, DE, Ds, DF, DG, truncate_apply, filterDivisor_apply]
    by_cases h0 : valueMultiplicity F a z = 0
    · have hG0 : valueMultiplicity G a z = 0 := by omega
      have hFz : valueDivisor F a z = 0 := by omega
      have hGz : valueDivisor G a z = 0 := by omega
      simp [h0, hG0, hFz, hGz]
    · have hF1 : min (valueDivisor F a z) 1 = 1 := by omega
      have hG1 : min (valueDivisor G a z) 1 = 1 := by omega
      rw [hF1, hG1]
      split_ifs <;> simp only [hF1, min_eq_left zero_le_one, mul_one, mul_zero] <;> omega
  have hlog := logCounting_le hdiv hr
  have hmap : ((2 : ℤ) • DF.truncate₁ + (2 : ℤ) • DG.truncate₁ - (2 : ℤ) • DE +
        (2 * (m : ℤ) - 1) • Ds).logCounting r =
      2 * truncatedLogCounting F a r + 2 * truncatedLogCounting G a r -
        2 * sharedSimpleLogCounting F G a r +
        (2 * (m : ℝ) - 1) * sharedDiffLogCounting F G a r := by
    simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.sub_apply, zsmul_eq_mul,
      Int.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    rw [logCounting_valueDivisor_truncate₁, logCounting_valueDivisor_truncate₁,
      sharedSimpleLogCounting_def]
    rfl
  have hrhs : (DF + DG).logCounting r = logCounting F a r + logCounting G a r := by
    simp only [map_add, Pi.add_apply, DF, DG, logCounting_valueDivisor]
  rw [hmap, hrhs] at hlog; linarith

end SharingCounting

/-! ### Part 3: Yi's Auxiliary Functions `H` and `V` -/

section YiAuxiliary

/-- Yi's auxiliary function `H(F, G) = (F'' / F' - 2 F' / (F - 1)) - (G'' / G' - 2 G' / (G - 1))`.
-/
noncomputable def yiAuxH (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
    (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1))

/-- Yi's auxiliary function `V(F, G) = F' / (F (F - 1)) - G' / (G (G - 1))`. -/
noncomputable def yiAuxV (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv F z / (F z * (F z - 1)) - deriv G z / (G z * (G z - 1))

theorem yiAuxH_def (F G : ℂ → ℂ) (z : ℂ) :
    yiAuxH F G z =
      (deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) -
        (deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)) := by rfl

theorem yiAuxV_def (F G : ℂ → ℂ) (z : ℂ) :
    yiAuxV F G z = deriv F z / (F z * (F z - 1)) - deriv G z / (G z * (G z - 1)) := by rfl

theorem yiAuxH_swap (F G : ℂ → ℂ) (z : ℂ) : yiAuxH G F z = -yiAuxH F G z := by simp [yiAuxH_def]

theorem yiAuxV_swap (F G : ℂ → ℂ) (z : ℂ) : yiAuxV G F z = -yiAuxV F G z := by simp [yiAuxV_def]

/-- If `F` and `G` are meromorphic on `ℂ`, then `yiAuxH F G` is meromorphic on `ℂ`. -/
theorem meromorphic_yiAuxH {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (yiAuxH F G) := fun z ↦ by unfold yiAuxH; have := hF z; have := hG z; fun_prop

/-- If `F` and `G` are meromorphic on `ℂ`, then `yiAuxV F G` is meromorphic on `ℂ`. -/
theorem meromorphic_yiAuxV {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G) :
    Meromorphic (yiAuxV F G) := fun z ↦ by unfold yiAuxV; have := hF z; have := hG z; fun_prop

/-- Congruence of `yiAuxH` under codiscrete equality of `F` and `G`. -/
theorem yiAuxH_congr_codiscrete {F₁ F₂ G₁ G₂ : ℂ → ℂ} (hF : F₁ =ᶠ[codiscrete ℂ] F₂)
    (hG : G₁ =ᶠ[codiscrete ℂ] G₂) : yiAuxH F₁ G₁ =ᶠ[codiscrete ℂ] yiAuxH F₂ G₂ := by
  rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE] at hF hG ⊢
  intro z; have hF1 := (hF z).nhdsNE_deriv; have hG1 := (hG z).nhdsNE_deriv
  filter_upwards [hF z, hF1, hF1.nhdsNE_deriv, hG z, hG1, hG1.nhdsNE_deriv] with
    w hFw hF1w hF2w hGw hG1w hG2w
  simp only [yiAuxH_def, hFw, hF1w, hF2w, hGw, hG1w, hG2w]

/-- Congruence of `yiAuxV` under codiscrete equality of `F` and `G`. -/
theorem yiAuxV_congr_codiscrete {F₁ F₂ G₁ G₂ : ℂ → ℂ} (hF : F₁ =ᶠ[codiscrete ℂ] F₂)
    (hG : G₁ =ᶠ[codiscrete ℂ] G₂) : yiAuxV F₁ G₁ =ᶠ[codiscrete ℂ] yiAuxV F₂ G₂ := by
  rw [eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE] at hF hG ⊢
  intro z
  filter_upwards [hF z, (hF z).nhdsNE_deriv, hG z, (hG z).nhdsNE_deriv] with
    w hFw hF1w hGw hG1w
  simp only [yiAuxV_def, hFw, hF1w, hGw, hG1w]

/-! #### Connectedness, Codiscrete Regularity, and Local Laurent Analysis -/

private lemma eventually_analyticAt_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
  (meromorphicOn_univ.mpr hf).analyticAt_mem_codiscreteWithin

private lemma eventually_ne_const_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z - c ≠ 0 :=
  (meromorphicOn_univ.mpr (meromorphic_sub_const hf c)).codiscreteWithin_setOfPred_ne_zero
    fun z _ ↦ meromorphicOrderAt_sub_const_ne_top hf hne c z

private lemma eventually_ne_zero_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 := by
  filter_upwards [eventually_ne_const_codiscrete hf hne 0] with z hz; simpa using hz

/-- Outside a discrete subset of `ℂ`, `yiAuxV F G` agrees with the logarithmic-derivative
combination `(F' / (F - 1) - F' / F) - (G' / (G - 1) - G' / G)`. -/
theorem yiAuxV_eq_logDeriv_sub {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    yiAuxV F G =ᶠ[codiscrete ℂ]
      fun z ↦ (deriv F z / (F z - 1) - deriv F z / F z) -
        (deriv G z / (G z - 1) - deriv G z / G z) := by
  filter_upwards [eventually_ne_zero_codiscrete hF hFnc, eventually_ne_const_codiscrete hF hFnc 1,
    eventually_ne_zero_codiscrete hG hGnc, eventually_ne_const_codiscrete hG hGnc 1] with
    z hzF0 hzF1 hzG0 hzG1
  simp only [yiAuxV_def]; field_simp [hzF0, hzF1, hzG0, hzG1]; ring

private lemma isOpen_and_isConnected_of_mem_codiscrete {S : Set ℂ} (hS : S ∈ codiscrete ℂ) :
    IsOpen S ∧ IsConnected S := by
  have ⟨hopen, hdisc⟩ := mem_codiscrete'.mp hS
  have hcount : Sᶜ.Countable :=
    (HereditarilyLindelofSpace.isLindelof Sᶜ).countable_of_isDiscrete hdisc
  have hconn : IsConnected Sᶜᶜ :=
    hcount.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  rw [compl_compl] at hconn; exact ⟨hopen, hconn⟩

private lemma exists_const_of_deriv_eq_zero_codiscrete {h : ℂ → ℂ} (hh : Meromorphic h)
    (hd : deriv h =ᶠ[codiscrete ℂ] 0) : ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  set S : Set ℂ := {z | AnalyticAt ℂ h z ∧ deriv h z = 0}
  have hS : S ∈ codiscrete ℂ := (eventually_analyticAt_codiscrete hh).and hd
  have ⟨hopen, hconn⟩ := isOpen_and_isConnected_of_mem_codiscrete hS
  obtain ⟨c, hc⟩ := hopen.exists_is_const_of_deriv_eq_zero hconn.isPreconnected
    (fun z hz ↦ hz.1.differentiableAt.differentiableWithinAt) (fun z hz ↦ hz.2)
  exact ⟨c, Filter.mem_of_superset hS fun z hz ↦ hc z hz⟩

private lemma meromorphicOrderAt_deriv_ne_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z : ℂ) :
    meromorphicOrderAt (deriv f) z ≠ ⊤ := fun htop ↦
  hne (exists_const_of_deriv_eq_zero_codiscrete hf
    ((hf.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩))

private lemma eventually_deriv_ne_zero_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ∀ᶠ z in codiscrete ℂ, deriv f z ≠ 0 :=
  (meromorphicOn_univ.mpr hf.deriv).codiscreteWithin_setOfPred_ne_zero
    fun z _ ↦ meromorphicOrderAt_deriv_ne_top hf hne z

private lemma logDeriv_eq_div_add_analyticAt {g : ℂ → ℂ} {z₀ : ℂ} {k : ℤ}
    (hg : MeromorphicAt g z₀) (hord : meromorphicOrderAt g z₀ = k) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧
      logDeriv g =ᶠ[𝓝[≠] z₀] fun w ↦ (k : ℂ) / (w - z₀) + r w := by
  obtain ⟨h, hha, hh0, (hheq : g =ᶠ[𝓝[≠] z₀] fun w ↦ (w - z₀) ^ k • h w)⟩ :=
    (meromorphicOrderAt_eq_int_iff hg).mp hord
  refine ⟨logDeriv h, by rw [show logDeriv h = fun w ↦ deriv h w / h w by
    ext w; simp [logDeriv_apply]]; exact hha.deriv.div hha hh0, ?_⟩
  filter_upwards [hheq, hheq.nhdsNE_deriv,
    (hha.continuousAt.eventually_ne hh0).filter_mono nhdsWithin_le_nhds,
    hha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w hgw hdgw hhw hhaw hmem
  have hwz : w - z₀ ≠ 0 := sub_ne_zero.mpr hmem
  have hpow_diff : DifferentiableAt ℂ (fun u ↦ (u - z₀) ^ k) w :=
    (differentiableAt_zpow.mpr (Or.inl hwz)).comp w (differentiableAt_id.sub_const z₀)
  have hpow_deriv : deriv (fun u ↦ (u - z₀) ^ k) w = (k : ℂ) * (w - z₀) ^ (k - 1) := by
    rw [deriv_comp_sub_const (f := (· ^ k)) z₀ w, deriv_zpow]
  have hpow_split : (w - z₀) ^ k = (w - z₀) ^ (k - 1) * (w - z₀) := by
    rw [← zpow_add_one₀ hwz, sub_add_cancel]
  rw [logDeriv_apply, logDeriv_apply, hgw, hdgw,
    deriv_fun_smul hpow_diff hhaw.differentiableAt, hpow_deriv]
  simp only [smul_eq_mul]; rw [hpow_split]
  field_simp [zpow_ne_zero (k - 1) hwz, hwz, hhw]; ring

private lemma yiAuxH_part_simple_one {f : ℂ → ℂ} {z₀ : ℂ} (hf : Meromorphic f)
    (h1 : valueMultiplicity f 1 z₀ = 1) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧ r z₀ = 0 ∧
      (fun w ↦ deriv (deriv f) w / deriv f w - 2 * deriv f w / (f w - 1)) =ᶠ[𝓝[≠] z₀]
        fun w ↦ -(2 : ℂ) / (w - z₀) + r w := by
  have hord1 : meromorphicOrderAt (fun w ↦ f w - 1) z₀ = (1 : ℤ) := by
    rw [meromorphicOrderAt_sub_one_eq_mult hf (by omega), h1]; rfl
  obtain ⟨h, hha, hh0, (hheq : (fun w ↦ f w - 1) =ᶠ[𝓝[≠] z₀] fun w ↦ (w - z₀) ^ (1 : ℤ) • h w)⟩ :=
    (meromorphicOrderAt_eq_int_iff (meromorphic_sub_const hf 1 z₀)).mp hord1
  have hfeq : f =ᶠ[𝓝[≠] z₀] fun w ↦ 1 + (w - z₀) * h w :=
    hheq.mono fun w hw ↦ by simp only [zpow_one, smul_eq_mul] at hw; linear_combination hw
  set u : ℂ → ℂ := fun w ↦ h w + (w - z₀) * deriv h w
  have hua : AnalyticAt ℂ u z₀ := by fun_prop
  have hu0 : u z₀ ≠ 0 := by simp [u, hh0]
  have hdfeq : deriv f =ᶠ[𝓝[≠] z₀] u := by
    filter_upwards [hfeq.nhdsNE_deriv,
      hha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hdw hhaw
    have hd : HasDerivAt (fun t ↦ 1 + (t - z₀) * h t) (1 * h w + (w - z₀) * deriv h w) w :=
      (((hasDerivAt_id w).sub_const z₀).mul hhaw.differentiableAt.hasDerivAt).const_add 1
    rw [hdw, hd.deriv]; simp [u]
  have hdu0 : deriv u z₀ = 2 * deriv h z₀ := by
    have hdu : HasDerivAt u
        (deriv h z₀ + (1 * deriv h z₀ + (z₀ - z₀) * deriv (deriv h) z₀)) z₀ :=
      hha.differentiableAt.hasDerivAt.add
        (((hasDerivAt_id z₀).sub_const z₀).mul hha.deriv.differentiableAt.hasDerivAt)
    rw [hdu.deriv]; ring
  set r : ℂ → ℂ := fun w ↦ deriv u w / u w - 2 * deriv h w / h w
  refine ⟨r, (hua.deriv.div hua hu0).sub ((analyticAt_const.mul hha.deriv).div hha hh0),
    by simp only [r, hdu0, u, sub_self, zero_mul, add_zero, sub_self], ?_⟩
  filter_upwards [hheq, hdfeq, hdfeq.nhdsNE_deriv,
    (hua.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds,
    (hha.continuousAt.eventually_ne hh0).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w hw1 hdw hddw huw hhw hmem
  have hwz : w - z₀ ≠ 0 := sub_ne_zero.mpr hmem
  simp only [zpow_one, smul_eq_mul] at hw1; rw [hw1, hdw, hddw]
  have hcancel : -(2 * u w / ((w - z₀) * h w)) = -(2 : ℂ) / (w - z₀) - 2 * deriv h w / h w := by
    change -(2 * (h w + (w - z₀) * deriv h w) / ((w - z₀) * h w)) = _
    field_simp [hwz, hhw]; ring
  simp only [r]; linear_combination hcancel

/-- Every common simple `1`-point of meromorphic functions `F` and `G` is a zero of `yiAuxH F G`,
yielding `N_E^{1)}(r, 1; F, G) ≤ N(r, 0; H)` when `H` does not vanish codiscretely. -/
theorem sharedSimpleLogCounting_le_logCounting_yiAuxH_zero {F G : ℂ → ℂ} (hF : Meromorphic F)
    (hG : Meromorphic G) (hH : ¬ (yiAuxH F G =ᶠ[codiscrete ℂ] 0)) {r : ℝ} (hr : 1 ≤ r) :
    sharedSimpleLogCounting F G 1 r ≤ logCounting (yiAuxH F G) 0 r := by
  rw [sharedSimpleLogCounting_def, ← logCounting_valueDivisor]
  refine logCounting_le (fun z ↦ ?_) hr
  classical
  simp only [truncate_apply, filterDivisor_apply]
  split_ifs with hsimp
  · obtain ⟨rF, hrFa, hrF0, heqF⟩ := yiAuxH_part_simple_one hF hsimp.1
    obtain ⟨rG, hrGa, hrG0, heqG⟩ := yiAuxH_part_simple_one hG hsimp.2
    have hHeq : yiAuxH F G =ᶠ[𝓝[≠] z] rF - rG := by
      filter_upwards [heqF, heqG] with w hwF hwG
      simp only [yiAuxH_def, Pi.sub_apply, hwF, hwG]; ring
    have hsub : AnalyticAt ℂ (rF - rG) z := hrFa.sub hrGa
    have hHord_pos : (0 : WithTop ℤ) < meromorphicOrderAt (yiAuxH F G) z := by
      rw [meromorphicOrderAt_congr hHeq, hsub.meromorphicOrderAt_eq]
      have hne0 : analyticOrderAt (rF - rG) z ≠ 0 :=
        AnalyticAt.analyticOrderAt_ne_zero hsub |>.mpr (by simp [hrF0, hrG0])
      cases ha : analyticOrderAt (rF - rG) z with
      | top => simp
      | coe k =>
        rw [ha] at hne0
        have hk : k ≠ 0 := fun h ↦ hne0 (by simp [h])
        exact WithTop.coe_lt_coe.mpr (by omega)
    have hHne_top : meromorphicOrderAt (yiAuxH F G) z ≠ ⊤ := fun htop ↦
      hH (((meromorphic_yiAuxH hF hG).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
        ⟨z, htop⟩)
    have hdivH : 1 ≤ valueDivisor (yiAuxH F G) 0 z := by
      rw [valueDivisor_zero, posPart_def, locallyFinsuppWithin.max_apply, coe_zero, Pi.zero_apply,
        divisor_apply (meromorphic_yiAuxH hF hG).meromorphicOn (mem_univ z)]
      lift meromorphicOrderAt (yiAuxH F G) z to ℤ using hHne_top with n hn
      have hn_pos : 0 < n := WithTop.coe_lt_coe.mp (hn ▸ hHord_pos)
      simp only [WithTop.untop₀_coe]; omega
    have hFdiv : valueDivisor F 1 z = 1 := by rw [← natCast_valueMultiplicity F 1 z, hsimp.1]; rfl
    rw [hFdiv]; omega
  · exact valueDivisor_nonneg (yiAuxH F G) 0 z

private lemma pole_of_principal_part {g : ℂ → ℂ} {z₀ : ℂ} (hg : Meromorphic g)
    {c : ℂ} {r : ℂ → ℂ} (hr : AnalyticAt ℂ r z₀)
    (heq : g =ᶠ[𝓝[≠] z₀] fun w ↦ c / (w - z₀) + r w) :
    valueDivisor g ⊤ z₀ ≤ 1 ∧ (c = 0 → valueDivisor g ⊤ z₀ = 0) := by
  have hge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z₀ := by
    rw [meromorphicOrderAt_congr heq]
    have h1 : MeromorphicAt (fun w ↦ c / (w - z₀)) z₀ := by fun_prop
    have h1ord : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ c / (w - z₀)) z₀ := by
      by_cases hc : c = 0
      · rw [meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun w ↦ by simp [hc])]
        exact le_top
      · have hceq : (fun w ↦ c / (w - z₀)) = (fun w ↦ (w - z₀) ^ (-1 : ℤ) • c) := by
          ext w; simp [div_eq_mul_inv, mul_comm]
        rw [hceq, (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
          ⟨fun _ ↦ c, analyticAt_const, hc, EventuallyEq.rfl⟩]
    exact le_trans (le_min h1ord (le_trans (WithTop.coe_le_coe.mpr (by omega))
      hr.meromorphicOrderAt_nonneg)) (meromorphicOrderAt_add h1 hr.meromorphicAt)
  constructor
  · rw [valueDivisor_top, negPart_def, locallyFinsuppWithin.max_apply, coe_neg, Pi.neg_apply,
      coe_zero, Pi.zero_apply, divisor_apply hg.meromorphicOn (mem_univ z₀)]
    cases hord : meromorphicOrderAt g z₀ with
    | top => simp
    | coe n => rw [hord] at hge; have := WithTop.coe_le_coe.mp hge; simp [WithTop.untop₀_coe]; omega
  · intro hc
    have hge0 : (0 : WithTop ℤ) ≤ meromorphicOrderAt g z₀ := by
      rw [meromorphicOrderAt_congr heq, show (fun w ↦ c / (w - z₀) + r w) = r by ext w; simp [hc]]
      exact hr.meromorphicOrderAt_nonneg
    rw [valueDivisor_top, negPart_def, locallyFinsuppWithin.max_apply, coe_neg, Pi.neg_apply,
      coe_zero, Pi.zero_apply, divisor_apply hg.meromorphicOn (mem_univ z₀)]
    have := WithTop.untop₀_nonneg.mpr hge0; omega

private lemma yiAuxH_part_principal {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z₀ : ℂ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧
      (fun w ↦ deriv (deriv f) w / deriv f w - 2 * deriv f w / (f w - 1)) =ᶠ[𝓝[≠] z₀]
        fun w ↦ ((divisor (deriv f) univ z₀ - 2 * divisor (fun u ↦ f u - 1) univ z₀ : ℤ) : ℂ) /
          (w - z₀) + r w := by
  lift meromorphicOrderAt (deriv f) z₀ to ℤ using
    meromorphicOrderAt_deriv_ne_top hf hfnc z₀ with kd hkd
  lift meromorphicOrderAt (fun u ↦ f u - 1) z₀ to ℤ using
    meromorphicOrderAt_sub_const_ne_top hf hfnc 1 z₀ with k1 hk1
  have hdiv_d : divisor (deriv f) univ z₀ = kd := by
    rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z₀), ← hkd]; rfl
  have hdiv_1 : divisor (fun u ↦ f u - 1) univ z₀ = k1 := by
    rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀), ← hk1]; rfl
  obtain ⟨rd, hrda, hrdeq⟩ := logDeriv_eq_div_add_analyticAt (hf.deriv z₀) hkd.symm
  obtain ⟨r1, hr1a, hr1eq⟩ :=
    logDeriv_eq_div_add_analyticAt (meromorphic_sub_const hf 1 z₀) hk1.symm
  refine ⟨fun w ↦ rd w - 2 * r1 w, hrda.sub (analyticAt_const.mul hr1a), ?_⟩
  filter_upwards [hrdeq, hr1eq] with w hwd hw1
  rw [hdiv_d, hdiv_1]
  have hld_1 : 2 * deriv f w / (f w - 1) = 2 * logDeriv (fun u ↦ f u - 1) w := by
    rw [logDeriv_apply, deriv_sub_const, mul_div_assoc]
  rw [show deriv (deriv f) w / deriv f w = logDeriv (deriv f) w from rfl, hld_1, hwd, hw1]
  push_cast; ring

private lemma divisor_H_res_of_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    {z₀ : ℂ} (hp : 0 < valueMultiplicity f ⊤ z₀) :
    divisor (deriv f) univ z₀ - 2 * divisor (fun u ↦ f u - 1) univ z₀ =
      (valueMultiplicity f ⊤ z₀ : ℤ) - 1 := by
  have hord_f := meromorphicOrderAt_eq_neg_top_mult hf hp
  have hord_1 : meromorphicOrderAt (fun u ↦ f u - 1) z₀ =
      (-(valueMultiplicity f ⊤ z₀ : ℤ) : ℤ) := by
    rw [meromorphicOrderAt_sub_const_eq_of_pole hf hp 1, hord_f]
  have hord_d := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord_f
  rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z₀), hord_d,
    divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀), hord_1]
  simp only [WithTop.untop₀_coe]; omega

private lemma divisor_H_res_of_one {f : ℂ → ℂ} (hf : Meromorphic f)
    {z₀ : ℂ} (h1 : 0 < valueMultiplicity f 1 z₀) :
    divisor (deriv f) univ z₀ - 2 * divisor (fun u ↦ f u - 1) univ z₀ =
      -((valueMultiplicity f 1 z₀ : ℤ) + 1) := by
  have hord_1 := meromorphicOrderAt_sub_one_eq_mult hf h1
  have hord_d : meromorphicOrderAt (deriv f) z₀ = ((valueMultiplicity f 1 z₀ : ℤ) - 1 : ℤ) := by
    rw [show deriv f = deriv (fun u ↦ f u - 1) by ext u; simp [deriv_sub_const]]
    exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord_1
  rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z₀), hord_d,
    divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀), hord_1]
  simp only [WithTop.untop₀_coe]; omega

private lemma divisor_H_res_of_reg {f : ℂ → ℂ} (hf : Meromorphic f) {z₀ : ℂ}
    (htop : valueMultiplicity f ⊤ z₀ = 0) (h1 : valueMultiplicity f 1 z₀ = 0) :
    divisor (fun u ↦ f u - 1) univ z₀ = 0 ∧ 0 ≤ divisor (deriv f) univ z₀ := by
  have hdiv1 : divisor (fun u ↦ f u - 1) univ z₀ = 0 := by
    have h1' := valueMultiplicity_one f z₀; rw [h1] at h1'
    have hnonneg : 0 ≤ divisor (fun u ↦ f u - 1) univ z₀ := by
      rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀)]
      exact WithTop.untop₀_nonneg.mpr (meromorphicOrderAt_sub_const_nonneg hf htop 1)
    omega
  have hdivd : 0 ≤ divisor (deriv f) univ z₀ := by
    obtain ⟨g, hga, hgeq⟩ :=
      (hf z₀).meromorphicOrderAt_nonneg_iff.mp (meromorphicOrderAt_nonneg_of_top_zero hf htop)
    rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z₀)]
    refine WithTop.untop₀_nonneg.mpr ?_
    rw [meromorphicOrderAt_congr hgeq.nhdsNE_deriv]; exact hga.deriv.meromorphicOrderAt_nonneg
  exact ⟨hdiv1, hdivd⟩

private lemma contrib_zero_or_ram_eq_one {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (htop : valueMultiplicity f ⊤ z = 0) (h1 : valueMultiplicity f 1 z = 0)
    (hd : 0 < divisor (deriv f) univ z) :
    (filterDivisor (valueDivisor f 0) (fun _ y ↦ 2 ≤ y.toNat)).truncate₁ z = 1 ∨
    (filterDivisor (valueDivisor (deriv f) 0)
      (fun z _ ↦ valueDivisor f ⊤ z = 0 ∧
        ∀ a ∈ ({0, 1} : Finset ℂ), valueDivisor f a z = 0)).truncate₁ z = 1 := by
  by_cases h0 : valueMultiplicity f 0 z = 0
  · right
    have hd' : 0 < valueDivisor (deriv f) 0 z := by
      rw [valueDivisor_zero, posPart_def, locallyFinsuppWithin.max_apply, coe_zero, Pi.zero_apply]
      omega
    rw [truncate_apply, filterDivisor_apply_of_pos]
    · omega
    · refine ⟨(valueMultiplicity_eq_zero_iff f ⊤ z).mp htop, fun a ha ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (valueMultiplicity_eq_zero_iff f 0 z).mp h0
      · exact (valueMultiplicity_eq_zero_iff f 1 z).mp h1
  · left
    have h0pos : 0 < valueMultiplicity f 0 z := Nat.pos_of_ne_zero h0
    have hord_d := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega))
      (meromorphicOrderAt_eq_zero_mult hf h0pos)
    rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z), hord_d, WithTop.untop₀_coe] at hd
    have hFdiv := natCast_valueMultiplicity f 0 z
    have hge2 : 2 ≤ (valueDivisor f 0 z).toNat := by rw [← valueMultiplicity_def]; omega
    rw [truncate_apply, filterDivisor_apply_of_pos hge2]; omega

private lemma diffDivisor_apply_eq_one {F G : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ}
    (hF : 0 < valueMultiplicity F a z) (hG : 0 < valueMultiplicity G a z)
    (hne : valueMultiplicity F a z ≠ valueMultiplicity G a z) :
    (filterDivisor (valueDivisor F a)
      (fun w _ ↦ 0 < valueMultiplicity F a w ∧ 0 < valueMultiplicity G a w ∧
        valueMultiplicity F a w ≠ valueMultiplicity G a w)).truncate₁ z = 1 := by
  have := natCast_valueMultiplicity F a z
  rw [truncate_apply, filterDivisor_apply_of_pos (⟨hF, hG, hne⟩ : _ ∧ _ ∧ _)]; omega

/-- **Lahiri–Banerjee pole counting bound for `H`**: if non-constant meromorphic functions `F` and
`G` share `1` and `∞` ignoring multiplicities, then for all `r ≥ 1`,
`N(r, ∞; H) ≤ N̄(r, 0; F | ≥ 2) + N̄(r, 0; G | ≥ 2) + N̄_*(r, 1; F, G) + N̄_*(r, ∞; F, G) +`
`N̄₀(r, 0; F', {0, 1}) + N̄₀(r, 0; G', {0, 1})`. -/
theorem logCounting_yiAuxH_top_le {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h1 : SharesValueIM F G 1) (hinf : SharesValueIM F G ⊤) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (yiAuxH F G) ⊤ r ≤
      restrictedTruncatedLogCounting F 0 (2 ≤ ·) r +
      restrictedTruncatedLogCounting G 0 (2 ≤ ·) r +
      sharedDiffLogCounting F G 1 r +
      sharedDiffLogCounting F G ⊤ r +
      ramificationTruncatedLogCounting F {0, 1} r +
      ramificationTruncatedLogCounting G {0, 1} r := by
  set D1 := (filterDivisor (valueDivisor F 0) (fun _ y ↦ 2 ≤ y.toNat)).truncate₁
  set D2 := (filterDivisor (valueDivisor G 0) (fun _ y ↦ 2 ≤ y.toNat)).truncate₁
  set D3 := (filterDivisor (valueDivisor F 1)
    (fun z _ ↦ 0 < valueMultiplicity F 1 z ∧ 0 < valueMultiplicity G 1 z ∧
      valueMultiplicity F 1 z ≠ valueMultiplicity G 1 z)).truncate₁
  set D4 := (filterDivisor (valueDivisor F ⊤)
    (fun z _ ↦ 0 < valueMultiplicity F ⊤ z ∧ 0 < valueMultiplicity G ⊤ z ∧
      valueMultiplicity F ⊤ z ≠ valueMultiplicity G ⊤ z)).truncate₁
  set D5 := (filterDivisor (valueDivisor (deriv F) 0)
    (fun z _ ↦ valueDivisor F ⊤ z = 0 ∧
      ∀ a ∈ ({0, 1} : Finset ℂ), valueDivisor F a z = 0)).truncate₁
  set D6 := (filterDivisor (valueDivisor (deriv G) 0)
    (fun z _ ↦ valueDivisor G ⊤ z = 0 ∧
      ∀ a ∈ ({0, 1} : Finset ℂ), valueDivisor G a z = 0)).truncate₁
  rw [← logCounting_valueDivisor, restrictedTruncatedLogCounting_def,
    restrictedTruncatedLogCounting_def, sharedDiffLogCounting_def, sharedDiffLogCounting_def,
    ramificationTruncatedLogCounting_def, ramificationTruncatedLogCounting_def]
  change (valueDivisor (yiAuxH F G) ⊤).logCounting r ≤
    D1.logCounting r + D2.logCounting r + D3.logCounting r +
      D4.logCounting r + D5.logCounting r + D6.logCounting r
  simp only [← Pi.add_apply, ← map_add]
  refine logCounting_le (fun z ↦ ?_) hr
  obtain ⟨rF, hrFa, hrFeq⟩ := yiAuxH_part_principal hF hFnc z
  obtain ⟨rG, hrGa, hrGeq⟩ := yiAuxH_part_principal hG hGnc z
  set resF : ℤ := divisor (deriv F) univ z - 2 * divisor (fun u ↦ F u - 1) univ z
  set resG : ℤ := divisor (deriv G) univ z - 2 * divisor (fun u ↦ G u - 1) univ z
  have hHeq : yiAuxH F G =ᶠ[𝓝[≠] z]
      fun w ↦ (((resF - resG : ℤ) : ℂ) / (w - z)) + (rF w - rG w) := by
    filter_upwards [hrFeq, hrGeq] with w hwF hwG
    simp only [yiAuxH_def, hwF, hwG, resF, resG]; push_cast; ring
  have ⟨hHle1, hH0⟩ := pole_of_principal_part (meromorphic_yiAuxH hF hG) (hrFa.sub hrGa) hHeq
  have hnn : 0 ≤ D1 z ∧ 0 ≤ D2 z ∧ 0 ≤ D3 z ∧ 0 ≤ D4 z ∧ 0 ≤ D5 z ∧ 0 ≤ D6 z :=
    ⟨truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg F 0) _) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg G 0) _) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg F 1) _) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg F ⊤) _) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg (deriv F) 0) _) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg (deriv G) 0) _) z⟩
  simp only [coe_add, Pi.add_apply]
  by_cases hres : resF = resG
  · rw [hH0 (by simp [hres])]; omega
  · have hinf_iff := (sharesValueIM_iff F G ⊤).mp hinf z
    have h1_iff := (sharesValueIM_iff F G 1).mp h1 z
    by_cases hpF : 0 < valueMultiplicity F ⊤ z
    · have hpG := hinf_iff.mp hpF
      have hresF := divisor_H_res_of_pole hF hpF; have hresG := divisor_H_res_of_pole hG hpG
      have hD4 : D4 z = 1 := diffDivisor_apply_eq_one hpF hpG (by omega)
      omega
    · have hpF0 : valueMultiplicity F ⊤ z = 0 := by omega
      have hpG0 : valueMultiplicity G ⊤ z = 0 := by
        by_contra h; exact hpF (hinf_iff.mpr (Nat.pos_of_ne_zero h))
      by_cases h1F : 0 < valueMultiplicity F 1 z
      · have h1G := h1_iff.mp h1F
        have hresF := divisor_H_res_of_one hF h1F; have hresG := divisor_H_res_of_one hG h1G
        have hD3 : D3 z = 1 := diffDivisor_apply_eq_one h1F h1G (by omega)
        omega
      · have h1F0 : valueMultiplicity F 1 z = 0 := by omega
        have h1G0 : valueMultiplicity G 1 z = 0 := by
          by_contra h; exact h1F (h1_iff.mpr (Nat.pos_of_ne_zero h))
        have ⟨hF1d, hFd_nn⟩ := divisor_H_res_of_reg hF hpF0 h1F0
        have ⟨hG1d, hGd_nn⟩ := divisor_H_res_of_reg hG hpG0 h1G0
        have hor : 0 < divisor (deriv F) univ z ∨ 0 < divisor (deriv G) univ z := by
          simp only [resF, resG, hF1d, hG1d, mul_zero, sub_zero] at hres; omega
        rcases hor with hdF | hdG
        · have hc : D1 z = 1 ∨ D5 z = 1 := contrib_zero_or_ram_eq_one hF hpF0 h1F0 hdF
          rcases hc with h | h <;> omega
        · have hc : D2 z = 1 ∨ D6 z = 1 := contrib_zero_or_ram_eq_one hG hpG0 h1G0 hdG
          rcases hc with h | h <;> omega

/-! #### Local Divisor Bounds for `V` -/

private lemma meromorphicOrderAt_V_part_of_pole {f : ℂ → ℂ} (hf : Meromorphic f) {z₀ : ℂ}
    (hp : 0 < valueMultiplicity f ⊤ z₀) :
    meromorphicOrderAt (fun w ↦ deriv f w / (f w * (f w - 1))) z₀ =
      ((valueMultiplicity f ⊤ z₀ : ℤ) - 1 : ℤ) := by
  have hord_f := meromorphicOrderAt_eq_neg_top_mult hf hp
  have hord_1 : meromorphicOrderAt (fun u ↦ f u - 1) z₀ =
      (-(valueMultiplicity f ⊤ z₀ : ℤ) : ℤ) := by
    rw [meromorphicOrderAt_sub_const_eq_of_pole hf hp 1, hord_f]
  have hord_d := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord_f
  have hm1 : MeromorphicAt (fun u ↦ f u - 1) z₀ := meromorphic_sub_const hf 1 z₀
  have hdiv : (fun w ↦ deriv f w / (f w * (f w - 1))) = deriv f / (f * (fun u ↦ f u - 1)) := rfl
  rw [hdiv, meromorphicOrderAt_div (hf z₀).deriv ((hf z₀).mul hm1),
    meromorphicOrderAt_mul (hf z₀) hm1, hord_d, hord_f, hord_1, ← WithTop.coe_add,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  exact congrArg WithTop.some (by omega)

/-- At any common pole `z₀` of `F` and `G` of multiplicities `P, Q ≥ 1`, if `yiAuxV F G` does not
vanish codiscretely, then `yiAuxV F G` has order at least `min P Q - 1` at `z₀`. -/
theorem yiAuxV_zero_order_at_pole {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hV : ¬ (yiAuxV F G =ᶠ[codiscrete ℂ] 0)) {z₀ : ℂ}
    (hP : 0 < valueMultiplicity F ⊤ z₀) (hQ : 0 < valueMultiplicity G ⊤ z₀) :
    (min (valueMultiplicity F ⊤ z₀) (valueMultiplicity G ⊤ z₀) : ℤ) - 1 ≤
      divisor (yiAuxV F G) univ z₀ := by
  have hordF := meromorphicOrderAt_V_part_of_pole hF hP
  have hordG : meromorphicOrderAt (fun w ↦ -(deriv G w / (G w * (G w - 1)))) z₀ =
      ((valueMultiplicity G ⊤ z₀ : ℤ) - 1 : ℤ) := by
    rw [← meromorphicOrderAt_fun_neg]; exact meromorphicOrderAt_V_part_of_pole hG hQ
  have hmF : MeromorphicAt (fun w ↦ deriv F w / (F w * (F w - 1))) z₀ := by
    have := hF z₀; fun_prop
  have hmG : MeromorphicAt (fun w ↦ -(deriv G w / (G w * (G w - 1)))) z₀ := by
    have := hG z₀; fun_prop
  have hge : (((min (valueMultiplicity F ⊤ z₀) (valueMultiplicity G ⊤ z₀) : ℤ) - 1 : ℤ) :
      WithTop ℤ) ≤ meromorphicOrderAt (yiAuxV F G) z₀ := by
    rw [show yiAuxV F G = (fun w ↦ deriv F w / (F w * (F w - 1))) +
        (fun w ↦ -(deriv G w / (G w * (G w - 1)))) by ext w; simp [yiAuxV_def, sub_eq_add_neg]]
    calc (((min (valueMultiplicity F ⊤ z₀) (valueMultiplicity G ⊤ z₀) : ℤ) - 1 : ℤ) : WithTop ℤ)
        = min (((valueMultiplicity F ⊤ z₀ : ℤ) - 1 : ℤ) : WithTop ℤ)
            (((valueMultiplicity G ⊤ z₀ : ℤ) - 1 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_min]; congr 1; omega
      _ = _ := by rw [hordF, hordG]
      _ ≤ _ := meromorphicOrderAt_add hmF hmG
  have hVne : meromorphicOrderAt (yiAuxV F G) z₀ ≠ ⊤ := fun htop ↦
    hV (((meromorphic_yiAuxV hF hG).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
      ⟨z₀, htop⟩)
  rw [divisor_apply (meromorphic_yiAuxV hF hG).meromorphicOn (mem_univ z₀)]
  lift meromorphicOrderAt (yiAuxV F G) z₀ to ℤ using hVne with n hn
  simpa [WithTop.untop₀_coe] using WithTop.coe_le_coe.mp hge

private lemma yiAuxV_part_principal {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (z₀ : ℂ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r z₀ ∧
      (fun w ↦ deriv f w / (f w * (f w - 1))) =ᶠ[𝓝[≠] z₀]
        fun w ↦ ((divisor (fun u ↦ f u - 1) univ z₀ - divisor f univ z₀ : ℤ) : ℂ) /
          (w - z₀) + r w := by
  lift meromorphicOrderAt f z₀ to ℤ using
    (by simpa using meromorphicOrderAt_sub_const_ne_top hf hfnc 0 z₀) with k0 hk0
  lift meromorphicOrderAt (fun u ↦ f u - 1) z₀ to ℤ using
    meromorphicOrderAt_sub_const_ne_top hf hfnc 1 z₀ with k1 hk1
  have hdiv_0 : divisor f univ z₀ = k0 := by
    rw [divisor_apply hf.meromorphicOn (mem_univ z₀), ← hk0]; rfl
  have hdiv_1 : divisor (fun u ↦ f u - 1) univ z₀ = k1 := by
    rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀), ← hk1]; rfl
  obtain ⟨r0, hr0a, hr0eq⟩ := logDeriv_eq_div_add_analyticAt (hf z₀) hk0.symm
  obtain ⟨r1, hr1a, hr1eq⟩ :=
    logDeriv_eq_div_add_analyticAt (meromorphic_sub_const hf 1 z₀) hk1.symm
  refine ⟨fun w ↦ r1 w - r0 w, hr1a.sub hr0a, ?_⟩
  filter_upwards [hr0eq, hr1eq,
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (eventually_ne_zero_codiscrete hf hfnc) z₀,
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (eventually_ne_const_codiscrete hf hfnc 1) z₀] with
    w hw0 hw1 hfw0 hfw1
  rw [hdiv_0, hdiv_1]
  have hsplit : deriv f w / (f w * (f w - 1)) =
      logDeriv (fun u ↦ f u - 1) w - logDeriv f w := by
    rw [logDeriv_apply, logDeriv_apply, deriv_sub_const]; field_simp [hfw0, hfw1]; ring
  rw [hsplit, hw1, hw0]; push_cast; ring

private lemma divisor_V_res_eq {f : ℂ → ℂ} (hf : Meromorphic f) (z₀ : ℂ) :
    divisor (fun u ↦ f u - 1) univ z₀ - divisor f univ z₀ =
      (valueMultiplicity f 1 z₀ : ℤ) - (valueMultiplicity f 0 z₀ : ℤ) := by
  by_cases hp : 0 < valueMultiplicity f ⊤ z₀
  · have h10 := valueMultiplicity_eq_zero_of_ne hf (by simp : (⊤ : WithTop ℂ) ≠ 1) hp
    have h00 := valueMultiplicity_eq_zero_of_ne hf (by simp : (⊤ : WithTop ℂ) ≠ 0) hp
    rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀),
      meromorphicOrderAt_sub_const_eq_of_pole hf hp 1,
      divisor_apply hf.meromorphicOn (mem_univ z₀), h10, h00]; simp
  · have hp0 : valueMultiplicity f ⊤ z₀ = 0 := Nat.eq_zero_of_not_pos hp
    have hd0 : 0 ≤ divisor f univ z₀ := by
      rw [divisor_apply hf.meromorphicOn (mem_univ z₀)]
      exact WithTop.untop₀_nonneg.mpr (meromorphicOrderAt_nonneg_of_top_zero hf hp0)
    have hd1 : 0 ≤ divisor (fun u ↦ f u - 1) univ z₀ := by
      rw [divisor_apply (meromorphic_sub_const hf 1).meromorphicOn (mem_univ z₀)]
      exact WithTop.untop₀_nonneg.mpr (meromorphicOrderAt_sub_const_nonneg hf hp0 1)
    rw [valueMultiplicity_zero, valueMultiplicity_one, Int.toNat_of_nonneg hd0,
      Int.toNat_of_nonneg hd1]

/-- **Pole counting bound for Yi's auxiliary function `V`**: if non-constant meromorphic functions
`F` and `G` share `1` ignoring multiplicities, then for all `r ≥ 1`,
`N(r, ∞; V) ≤ N̄(r, 0; F) + N̄(r, 0; G) + N̄_*(r, 1; F, G)`. -/
theorem logCounting_yiAuxV_top_le {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h1 : SharesValueIM F G 1) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (yiAuxV F G) ⊤ r ≤
      truncatedLogCounting F 0 r + truncatedLogCounting G 0 r +
      sharedDiffLogCounting F G 1 r := by
  set D1 := (valueDivisor F 0).truncate₁
  set D2 := (valueDivisor G 0).truncate₁
  set D3 := (filterDivisor (valueDivisor F 1)
    (fun z _ ↦ 0 < valueMultiplicity F 1 z ∧ 0 < valueMultiplicity G 1 z ∧
      valueMultiplicity F 1 z ≠ valueMultiplicity G 1 z)).truncate₁
  rw [← logCounting_valueDivisor, ← logCounting_valueDivisor_truncate₁,
    ← logCounting_valueDivisor_truncate₁, sharedDiffLogCounting_def]
  change (valueDivisor (yiAuxV F G) ⊤).logCounting r ≤
    D1.logCounting r + D2.logCounting r + D3.logCounting r
  simp only [← Pi.add_apply, ← map_add]
  refine logCounting_le (fun z ↦ ?_) hr
  obtain ⟨rF, hrFa, hrFeq⟩ := yiAuxV_part_principal hF hFnc z
  obtain ⟨rG, hrGa, hrGeq⟩ := yiAuxV_part_principal hG hGnc z
  set resF : ℤ := divisor (fun u ↦ F u - 1) univ z - divisor F univ z
  set resG : ℤ := divisor (fun u ↦ G u - 1) univ z - divisor G univ z
  have hVeq : yiAuxV F G =ᶠ[𝓝[≠] z]
      fun w ↦ (((resF - resG : ℤ) : ℂ) / (w - z)) + (rF w - rG w) := by
    filter_upwards [hrFeq, hrGeq] with w hwF hwG
    simp only [yiAuxV_def, hwF, hwG, resF, resG]; push_cast; ring
  have ⟨hVle1, hV0⟩ := pole_of_principal_part (meromorphic_yiAuxV hF hG) (hrFa.sub hrGa) hVeq
  have hnn : 0 ≤ D1 z ∧ 0 ≤ D2 z ∧ 0 ≤ D3 z :=
    ⟨truncate_nonneg 1 zero_le_one (valueDivisor_nonneg F 0) z,
     truncate_nonneg 1 zero_le_one (valueDivisor_nonneg G 0) z,
     truncate_nonneg 1 zero_le_one (filterDivisor_nonneg (valueDivisor_nonneg F 1) _) z⟩
  simp only [coe_add, Pi.add_apply]
  by_cases hres : resF = resG
  · rw [hV0 (by simp [hres])]; omega
  · have hresF := divisor_V_res_eq hF z; have hresG := divisor_V_res_eq hG z
    by_cases h0F : 0 < valueMultiplicity F 0 z
    · have := natCast_valueMultiplicity F 0 z
      have hD1 : D1 z = 1 := by simp only [D1, truncate_apply]; omega
      omega
    · by_cases h0G : 0 < valueMultiplicity G 0 z
      · have := natCast_valueMultiplicity G 0 z
        have hD2 : D2 z = 1 := by simp only [D2, truncate_apply]; omega
        omega
      · have h1_iff := (sharesValueIM_iff F G 1).mp h1 z
        have h1ne : valueMultiplicity F 1 z ≠ valueMultiplicity G 1 z := by omega
        have h1F : 0 < valueMultiplicity F 1 z := by
          by_contra h
          have h1G : valueMultiplicity G 1 z = 0 := by
            by_contra hg; exact h (h1_iff.mpr (Nat.pos_of_ne_zero hg))
          omega
        have hD3 : D3 z = 1 := diffDivisor_apply_eq_one h1F (h1_iff.mp h1F) h1ne
        omega

/-! #### Yi's Integration Lemmas (`H ≡ 0` and `V ≡ 0`) -/

private lemma valueMultiplicity_add_const_top {f : ℂ → ℂ} (hf : Meromorphic f) (c z : ℂ) :
    valueMultiplicity (fun w ↦ f w + c) ⊤ z = valueMultiplicity f ⊤ z := by
  rw [valueMultiplicity_def, valueMultiplicity_def, valueDivisor_top, valueDivisor_top]
  exact congrArg (fun D : locallyFinsupp ℂ ℤ ↦ (D z).toNat)
    (negPart_divisor_add_of_analyticNhdOn_right hf.meromorphicOn (fun _ _ ↦ analyticAt_const))

private lemma valueMultiplicity_inv_sub_one_top (f : ℂ → ℂ) (z : ℂ) :
    valueMultiplicity (fun w ↦ (f w - 1)⁻¹) ⊤ z = valueMultiplicity f 1 z := by
  rw [show (fun w ↦ (f w - 1)⁻¹) = (fun w ↦ f w - 1)⁻¹ from rfl,
    valueMultiplicity_inv_top, valueMultiplicity_zero, valueMultiplicity_one]

private lemma valueMultiplicity_inv_sub_one_zero {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    valueMultiplicity (fun w ↦ (f w - 1)⁻¹) 0 z = valueMultiplicity f ⊤ z := by
  rw [show (fun w ↦ (f w - 1)⁻¹) = (fun w ↦ f w - 1)⁻¹ from rfl, valueMultiplicity_inv_zero]
  simpa [sub_eq_add_neg] using valueMultiplicity_add_const_top hf (-1) z

private lemma meromorphicOrderAt_inv_sub_one_pos_of_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    {z₀ : ℂ} (hp : 0 < valueMultiplicity f ⊤ z₀) :
    (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ (f w - 1)⁻¹) z₀ := by
  rw [show (fun w ↦ (f w - 1)⁻¹) = (fun w ↦ f w - 1)⁻¹ from rfl, meromorphicOrderAt_inv,
    meromorphicOrderAt_sub_const_eq_of_pole hf hp 1, meromorphicOrderAt_eq_neg_top_mult hf hp,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  exact WithTop.coe_lt_coe.mpr (by omega)

private lemma hasDerivAt_deriv_div_sub_one_sq {f : ℂ → ℂ} {z : ℂ}
    (hfa : AnalyticAt ℂ f z) (hf1 : f z - 1 ≠ 0) (hfd : deriv f z ≠ 0) :
    HasDerivAt (fun w ↦ deriv f w / (f w - 1) ^ 2)
      ((deriv f z / (f z - 1) ^ 2) *
        (deriv (deriv f) z / deriv f z - 2 * deriv f z / (f z - 1))) z := by
  have hd1 : HasDerivAt (fun w ↦ f w - 1) (deriv f z) z :=
    hfa.differentiableAt.hasDerivAt.sub_const 1
  have hsq : HasDerivAt (fun w ↦ (f w - 1) ^ 2) (2 * (f z - 1) * deriv f z) z := by
    simpa [pow_one] using hd1.fun_pow 2
  convert hfa.deriv.differentiableAt.hasDerivAt.fun_div hsq (pow_ne_zero 2 hf1) using 1
  field_simp [hf1, hfd]

/-- **Yi's integration theorem for `H ≡ 0`**: if non-constant meromorphic functions `F` and `G`
satisfy `yiAuxH F G = 0` outside a discrete set, then `F` is a non-degenerate Möbius
transformation of `G` outside a discrete set, `F` and `G` share `1` counting multiplicities, and
if they share `∞` ignoring multiplicities then they share `∞` counting multiplicities. -/
theorem exists_moebius_of_yiAuxH_eq_zero {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hH : yiAuxH F G =ᶠ[codiscrete ℂ] 0) :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      F =ᶠ[codiscrete ℂ] (fun z ↦ (α * G z + β) / (γ * G z + δ)) ∧
      SharesValueCM F G 1 ∧
      (SharesValueIM F G ⊤ → SharesValueCM F G ⊤) := by
  have hFa := eventually_analyticAt_codiscrete hF; have hGa := eventually_analyticAt_codiscrete hG
  have hF1 := eventually_ne_const_codiscrete hF hFnc 1
  have hG1 := eventually_ne_const_codiscrete hG hGnc 1
  have hFd := eventually_deriv_ne_zero_codiscrete hF hFnc
  have hGd := eventually_deriv_ne_zero_codiscrete hG hGnc
  set A : ℂ → ℂ := fun z ↦ deriv F z / (F z - 1) ^ 2
  set B : ℂ → ℂ := fun z ↦ deriv G z / (G z - 1) ^ 2
  set Q : ℂ → ℂ := fun z ↦ A z / B z
  have hdQ : deriv Q =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hFa, hGa, hF1, hG1, hFd, hGd, hH] with z hFaz hGaz hF1z hG1z hFdz hGdz hHz
    have hQd := (hasDerivAt_deriv_div_sub_one_sq hFaz hF1z hFdz).fun_div
      (hasDerivAt_deriv_div_sub_one_sq hGaz hG1z hGdz) (div_ne_zero hGdz (pow_ne_zero 2 hG1z))
    change deriv Q z = 0; rw [hQd.deriv]
    simp only [yiAuxH_def, Pi.zero_apply] at hHz
    rw [sub_eq_zero.mp hHz]; ring
  obtain ⟨c₁, hc₁eq⟩ := exists_const_of_deriv_eq_zero_codiscrete
    (fun z ↦ by have := hF z; have := hG z; unfold Q A B; fun_prop) hdQ
  have hc₁ne : c₁ ≠ 0 := by
    obtain ⟨z, hz⟩ := (isOpen_and_isConnected_of_mem_codiscrete
      (hc₁eq.and (hFd.and (hF1.and (hGd.and hG1))))).2.nonempty
    have hQz : Q z = c₁ := hz.1; rw [← hQz]
    exact div_ne_zero (div_ne_zero hz.2.1 (pow_ne_zero 2 hz.2.2.1))
      (div_ne_zero hz.2.2.2.1 (pow_ne_zero 2 hz.2.2.2.2))
  set R : ℂ → ℂ := fun z ↦ (F z - 1)⁻¹ - c₁ * (G z - 1)⁻¹
  have hdR : deriv R =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hFa, hGa, hF1, hG1, hGd, hc₁eq] with z hFaz hGaz hF1z hG1z hGdz hQz
    have hdFi := (hFaz.differentiableAt.hasDerivAt.sub_const 1).fun_inv hF1z
    have hdGi := (hGaz.differentiableAt.hasDerivAt.sub_const 1).fun_inv hG1z
    change deriv R z = 0; rw [(hdFi.fun_sub (hdGi.const_mul c₁)).deriv]
    have hAB : A z = c₁ * B z := (div_eq_iff (div_ne_zero hGdz (pow_ne_zero 2 hG1z))).mp hQz
    simp only [A, B] at hAB; linear_combination -hAB
  obtain ⟨c₂, hc₂eq⟩ := exists_const_of_deriv_eq_zero_codiscrete
    (fun z ↦ by have := hF z; have := hG z; unfold R; fun_prop) hdR
  have hinv : (fun z ↦ (F z - 1)⁻¹) =ᶠ[codiscrete ℂ] fun z ↦ c₁ * (G z - 1)⁻¹ + c₂ :=
    hc₂eq.mono fun z hz ↦ by simp only [R] at hz; linear_combination hz
  refine ⟨c₂ + 1, c₁ - c₂ - 1, c₂, c₁ - c₂, by rwa [show (c₂ + 1) * (c₁ - c₂) -
      (c₁ - c₂ - 1) * c₂ = c₁ by ring], ?_, ?_, ?_⟩
  · filter_upwards [hF1, hG1, hinv] with z hF1z hG1z hinvz
    have hden : c₂ * G z + (c₁ - c₂) ≠ 0 := fun h0 ↦ by
      have hsum0 : c₁ * (G z - 1)⁻¹ + c₂ = 0 := by field_simp [hG1z]; linear_combination h0
      rw [hsum0] at hinvz; exact inv_ne_zero hF1z hinvz
    field_simp [hF1z, hG1z] at hinvz; field_simp [hden]; linear_combination -hinvz
  · rw [sharesValueCM_iff]; intro z
    have htop := valueMultiplicity_congr_codiscrete hinv ⊤ z
    have hm : Meromorphic (fun w ↦ c₁ * (G w - 1)⁻¹) := fun w ↦ by have := hG w; fun_prop
    rw [valueMultiplicity_inv_sub_one_top, valueMultiplicity_add_const_top hm c₂ z,
      valueMultiplicity_top, show (fun w ↦ c₁ * (G w - 1)⁻¹) = c₁ • (fun w ↦ (G w - 1)⁻¹) from rfl,
      divisor_const_smul hc₁ne, ← valueMultiplicity_top, valueMultiplicity_inv_sub_one_top] at htop
    exact htop
  · intro hinf; rw [sharesValueCM_iff]
    by_cases hex : ∃ z₀ : ℂ, 0 < valueMultiplicity G ⊤ z₀
    · obtain ⟨z₀, hz₀G⟩ := hex
      have hz₀F := ((sharesValueIM_iff F G ⊤).mp hinf z₀).mpr hz₀G
      have hc₂0 : c₂ = 0 := by
        by_contra hc₂ne
        have hF_pos := meromorphicOrderAt_inv_sub_one_pos_of_pole hF hz₀F
        have hG_pos : (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ -(c₁ * (G w - 1)⁻¹)) z₀ := by
          rw [← meromorphicOrderAt_fun_neg,
            show (fun w ↦ c₁ * (G w - 1)⁻¹) = c₁ • (fun w ↦ (G w - 1)⁻¹) from rfl,
            meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc₁ne]
          exact meromorphicOrderAt_inv_sub_one_pos_of_pole hG hz₀G
        have hc₂eq_nhds : (fun _ : ℂ ↦ c₂) =ᶠ[𝓝[≠] z₀]
            (fun w ↦ (F w - 1)⁻¹) + (fun w ↦ -(c₁ * (G w - 1)⁻¹)) :=
          (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hinv z₀).mono fun _ hw ↦ by
            simp only [Pi.add_apply]; linear_combination -hw
        have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (fun _ : ℂ ↦ c₂) z₀ := by
          rw [meromorphicOrderAt_congr hc₂eq_nhds]
          have hm1 : MeromorphicAt (fun w ↦ (F w - 1)⁻¹) z₀ := by have := hF z₀; fun_prop
          have hm2 : MeromorphicAt (fun w ↦ -(c₁ * (G w - 1)⁻¹)) z₀ := by have := hG z₀; fun_prop
          exact lt_of_lt_of_le (lt_min hF_pos hG_pos) (meromorphicOrderAt_add hm1 hm2)
        have hzero : meromorphicOrderAt (fun _ : ℂ ↦ c₂) z₀ = 0 := by
          rw [(analyticAt_const (v := c₂) (x := z₀)).meromorphicOrderAt_eq,
            (analyticAt_const (v := c₂) (x := z₀)).analyticOrderAt_eq_zero.mpr hc₂ne]; rfl
        rw [hzero] at hpos; exact lt_irrefl 0 hpos
      have hinv0 : (fun z ↦ (F z - 1)⁻¹) =ᶠ[codiscrete ℂ] fun z ↦ c₁ * (G z - 1)⁻¹ := by
        simpa [hc₂0] using hinv
      intro z
      have h0 := valueMultiplicity_congr_codiscrete hinv0 0 z
      rw [valueMultiplicity_inv_sub_one_zero hF z, valueMultiplicity_zero,
        show (fun w ↦ c₁ * (G w - 1)⁻¹) = c₁ • (fun w ↦ (G w - 1)⁻¹) from rfl,
        divisor_const_smul hc₁ne, ← valueMultiplicity_zero,
        valueMultiplicity_inv_sub_one_zero hG z] at h0
      exact h0
    · push Not at hex; intro z
      have hzG : valueMultiplicity G ⊤ z = 0 := Nat.eq_zero_of_le_zero (hex z)
      have hzF : valueMultiplicity F ⊤ z = 0 := by
        by_contra h
        have := ((sharesValueIM_iff F G ⊤).mp hinf z).mp (Nat.pos_of_ne_zero h); omega
      rw [hzF, hzG]

/-- **Yi's integration theorem for `V ≡ 0`**: if non-constant meromorphic functions `F` and `G`
satisfy `yiAuxV F G = 0` outside a discrete set, then there exists `c ≠ 0` such that
`(F - 1) / F = c * ((G - 1) / G)` outside a discrete set. -/
theorem exists_const_mul_of_yiAuxV_eq_zero {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hV : yiAuxV F G =ᶠ[codiscrete ℂ] 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      (fun z ↦ (F z - 1) / F z) =ᶠ[codiscrete ℂ] (fun z ↦ c * ((G z - 1) / G z)) := by
  have hFa := eventually_analyticAt_codiscrete hF; have hGa := eventually_analyticAt_codiscrete hG
  have hF0 := eventually_ne_zero_codiscrete hF hFnc
  have hF1 := eventually_ne_const_codiscrete hF hFnc 1
  have hG0 := eventually_ne_zero_codiscrete hG hGnc
  have hG1 := eventually_ne_const_codiscrete hG hGnc 1
  set u : ℂ → ℂ := fun z ↦ (F z - 1) / F z
  set v : ℂ → ℂ := fun z ↦ (G z - 1) / G z
  set q : ℂ → ℂ := fun z ↦ u z / v z
  have hdq : deriv q =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hFa, hGa, hF0, hF1, hG0, hG1, hV] with
      z hFaz hGaz hF0z hF1z hG0z hG1z hVz
    have hdu := (hFaz.differentiableAt.hasDerivAt.sub_const 1).fun_div
      hFaz.differentiableAt.hasDerivAt hF0z
    have hdv := (hGaz.differentiableAt.hasDerivAt.sub_const 1).fun_div
      hGaz.differentiableAt.hasDerivAt hG0z
    change deriv q z = 0; rw [(hdu.fun_div hdv (div_ne_zero hG1z hG0z)).deriv]
    simp only [yiAuxV_def, Pi.zero_apply] at hVz
    have hVz' : deriv F z * G z * (G z - 1) = deriv G z * F z * (F z - 1) := by
      have hsub0 := sub_eq_zero.mp hVz
      field_simp [hF0z, hF1z, hG0z, hG1z] at hsub0; linear_combination hsub0
    field_simp [hF0z, hG0z, hG1z]; linear_combination hVz'
  obtain ⟨c, hceq⟩ := exists_const_of_deriv_eq_zero_codiscrete
    (fun z ↦ by have := hF z; have := hG z; unfold q u v; fun_prop) hdq
  have hcne : c ≠ 0 := by
    obtain ⟨z, hz⟩ := (isOpen_and_isConnected_of_mem_codiscrete
      (hceq.and (hF0.and (hF1.and (hG0.and hG1))))).2.nonempty
    have hqz : q z = c := hz.1; rw [← hqz]
    exact div_ne_zero (div_ne_zero hz.2.2.1 hz.2.1) (div_ne_zero hz.2.2.2.2 hz.2.2.2.1)
  exact ⟨c, hcne, by filter_upwards [hceq, hG0, hG1] with z hqz hG0z hG1z
                     exact (div_eq_iff (div_ne_zero hG1z hG0z)).mp hqz⟩

end YiAuxiliary

end ValueDistribution
