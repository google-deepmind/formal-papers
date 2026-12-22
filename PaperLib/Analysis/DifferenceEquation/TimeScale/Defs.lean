module

public import PaperLib.Analysis.TimeScales.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Time Scales, Jump Operators, and the Hilger Delta Derivative

This module adapts and extends the canonical `TimeScale` carrier from
`PaperLib.Analysis.TimeScales.Basic` (`PaperLib.Analysis.TimeScale := _root_.TimeScale`) with
Stefan Hilger's difference-equation interfaces (`TimeScale.icc`, `TimeScale.kappa`,
`TimeScale.kappa2`, `TimeScale.step`, `TimeScale.subinterval`, `TimeScale.hybrid`, and the
`HasDeltaDerivAt` / `deltaDeriv` / `deltaDeriv2` calculus along `𝕋^κ`).

## Main definitions and results

* `PaperLib.Analysis.TimeScale`: alias for `_root_.TimeScale` (`SetLike TimeScale ℝ`, nonempty
  closed subsets of `ℝ`), with restricted intervals `TimeScale.icc`, `TimeScale.ico`,
  `TimeScale.ioc`, and `TimeScale.ioo`.
* `PaperLib.Analysis.TimeScale.sigma`, `PaperLib.Analysis.TimeScale.rho`,
  `PaperLib.Analysis.TimeScale.mu`: aliases for `_root_.TimeScale.sigma`, `_root_.TimeScale.rho`,
  and `_root_.TimeScale.mu`.
* `PaperLib.Analysis.TimeScale.IsRightScattered`, `PaperLib.Analysis.TimeScale.IsRightDense`,
  `PaperLib.Analysis.TimeScale.IsLeftScattered`, `PaperLib.Analysis.TimeScale.IsLeftDense`: point
  classification predicates with neighborhood characterizations and non-extremal dichotomies.
* `PaperLib.Analysis.TimeScale.kappa`, `PaperLib.Analysis.TimeScale.kappa2`,
  `PaperLib.Analysis.TimeScale.kappaTimeScale`: the closed derived domains `𝕋^κ` and `𝕋^{κ²}`,
  relative-neighborhood invariance on `𝕋^κ`, and `𝕋^κ` viewed as a time scale when nonempty.
* `PaperLib.Analysis.TimeScale.real`, `PaperLib.Analysis.TimeScale.step`,
  `PaperLib.Analysis.TimeScale.int`, `PaperLib.Analysis.TimeScale.iccSpan`,
  `PaperLib.Analysis.TimeScale.subinterval`, `PaperLib.Analysis.TimeScale.hybrid`: canonical
  continuous, uniform-grid, integer, compact-interval, compact-subinterval `[a, b]_𝕋`, and hybrid
  union time scales.
* `PaperLib.Analysis.TimeScale.HasDeltaDerivAt`,
  `PaperLib.Analysis.TimeScale.DeltaDifferentiableAt`, `PaperLib.Analysis.TimeScale.deltaDeriv`,
  `PaperLib.Analysis.TimeScale.deltaDeriv2`: the Hilger first and second delta derivatives `f^Δ(t)`
  and `f^{ΔΔ}(t)` (defined along `𝕋^κ`), uniqueness on `𝕋^κ`, continuity on `𝕋` from
  `𝕋^κ`-differentiability, jump identities, right-scattered difference-quotient and dense
  relative-derivative characterizations, local congruence, algebraic rules (linearity, both product
  rules, reciprocal, and quotient rules), and specializations to `ℝ`, `hℤ`, and `ℤ`.

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. **18** (1990), 18–56, `doi:10.1007/BF03323153`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Analysis

/-- Canonical time scale `𝕋`, aliased to `_root_.TimeScale` (a nonempty closed subset of `ℝ`). -/
abbrev TimeScale : Type := _root_.TimeScale

namespace TimeScale

/-! ### 1. Carrier coercion and time-scale intervals -/

/-- Extensionality for `TimeScale`, delegated to `_root_.TimeScale.ext`. -/
abbrev ext := @_root_.TimeScale.ext

@[simp] theorem coe_mk (s : Set ℝ) (hc : IsClosed s) (hne : s.Nonempty) :
    ((⟨s, hne, hc⟩ : TimeScale) : Set ℝ) = s := rfl
/-- Membership in a time scale constructed from `s`. -/
theorem mem_mk {s : Set ℝ} {hc : IsClosed s} {hne : s.Nonempty} {t : ℝ} :
    t ∈ (⟨s, hne, hc⟩ : TimeScale) ↔ t ∈ s := Iff.rfl
/-- Coercion of `T.carrier` to `Set ℝ` equals `(T : Set ℝ)`. -/
theorem carrier_eq_coe (T : TimeScale) : T.carrier = (T : Set ℝ) := rfl
theorem mem_carrier {T : TimeScale} {t : ℝ} : t ∈ T.carrier ↔ t ∈ T := Iff.rfl

/-- Every time scale is a closed subset of `ℝ`. -/
theorem isClosed (T : TimeScale) : IsClosed (T : Set ℝ) := _root_.TimeScale.isClosed T

/-- Every time scale is nonempty as a subset of `ℝ`. -/
theorem nonempty (T : TimeScale) : (T : Set ℝ).Nonempty := _root_.TimeScale.nonempty T

/-- The closed time-scale interval `[a, b]_𝕋 = 𝕋 ∩ [a, b]`. -/
@[expose] def icc (T : TimeScale) (a b : ℝ) : Set ℝ := (T : Set ℝ) ∩ Set.Icc a b
/-- Explicit unfolding of `TimeScale.icc`. -/
theorem icc_def (T : TimeScale) (a b : ℝ) : T.icc a b = (T : Set ℝ) ∩ Set.Icc a b := rfl
@[grind =] theorem mem_icc_iff {T : TimeScale} {a b t : ℝ} :
    t ∈ T.icc a b ↔ t ∈ T ∧ a ≤ t ∧ t ≤ b := Iff.rfl

/-- Every closed time-scale interval `T.icc a b` is closed in `ℝ`. -/
theorem isClosed_icc (T : TimeScale) (a b : ℝ) : IsClosed (T.icc a b) :=
  T.isClosed.inter isClosed_Icc

/-- Every closed time-scale interval `T.icc a b` is compact in `ℝ`. -/
theorem isCompact_icc (T : TimeScale) (a b : ℝ) : IsCompact (T.icc a b) :=
  isCompact_Icc.inter_left T.isClosed

/-- The half-open time-scale interval `[a, b)_𝕋 = 𝕋 ∩ [a, b)`. -/
@[expose] def ico (T : TimeScale) (a b : ℝ) : Set ℝ := (T : Set ℝ) ∩ Set.Ico a b
/-- Explicit unfolding of `TimeScale.ico`. -/
theorem ico_def (T : TimeScale) (a b : ℝ) : T.ico a b = (T : Set ℝ) ∩ Set.Ico a b := rfl
@[grind =] theorem mem_ico_iff {T : TimeScale} {a b t : ℝ} :
    t ∈ T.ico a b ↔ t ∈ T ∧ a ≤ t ∧ t < b := Iff.rfl

/-- The half-open time-scale interval `(a, b]_𝕋 = 𝕋 ∩ (a, b]`. -/
@[expose] def ioc (T : TimeScale) (a b : ℝ) : Set ℝ := (T : Set ℝ) ∩ Set.Ioc a b
/-- Explicit unfolding of `TimeScale.ioc`. -/
theorem ioc_def (T : TimeScale) (a b : ℝ) : T.ioc a b = (T : Set ℝ) ∩ Set.Ioc a b := rfl
@[grind =] theorem mem_ioc_iff {T : TimeScale} {a b t : ℝ} :
    t ∈ T.ioc a b ↔ t ∈ T ∧ a < t ∧ t ≤ b := Iff.rfl

/-- The open time-scale interval `(a, b)_𝕋 = 𝕋 ∩ (a, b)`. -/
@[expose] def ioo (T : TimeScale) (a b : ℝ) : Set ℝ := (T : Set ℝ) ∩ Set.Ioo a b
/-- Explicit unfolding of `TimeScale.ioo`. -/
theorem ioo_def (T : TimeScale) (a b : ℝ) : T.ioo a b = (T : Set ℝ) ∩ Set.Ioo a b := rfl
@[grind =] theorem mem_ioo_iff {T : TimeScale} {a b t : ℝ} :
    t ∈ T.ioo a b ↔ t ∈ T ∧ a < t ∧ t < b := Iff.rfl

/-- `T.icc a b` is contained in `T`. -/
theorem icc_subset (T : TimeScale) (a b : ℝ) : T.icc a b ⊆ (T : Set ℝ) := inter_subset_left
/-- `T.ico a b` is contained in `T.icc a b`. -/
theorem ico_subset_icc (T : TimeScale) (a b : ℝ) : T.ico a b ⊆ T.icc a b :=
  inter_subset_inter_right _ Ico_subset_Icc_self
/-- `T.ioc a b` is contained in `T.icc a b`. -/
theorem ioc_subset_icc (T : TimeScale) (a b : ℝ) : T.ioc a b ⊆ T.icc a b :=
  inter_subset_inter_right _ Ioc_subset_Icc_self
/-- `T.ioo a b` is contained in `T.ico a b`. -/
theorem ioo_subset_ico (T : TimeScale) (a b : ℝ) : T.ioo a b ⊆ T.ico a b :=
  inter_subset_inter_right _ Ioo_subset_Ico_self
@[simp] theorem ico_self (T : TimeScale) (a : ℝ) : T.ico a a = ∅ := by simp [ico_def]

/-- A degenerate closed interval `[a, a]_𝕋` at `a ∈ T` equals `{a}`. -/
theorem icc_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) : T.icc a a = {a} := by
  ext t; simp only [mem_icc_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h.symm ▸ ⟨ha, le_rfl, le_rfl⟩⟩

/-! ### 2. Jump operators, graininess, point classification, and derived domains -/

/-- The forward jump operator `σ(t) = inf {s ∈ 𝕋 | s > t}`, aliased to `_root_.TimeScale.sigma`. -/
noncomputable abbrev sigma (T : TimeScale) (t : ℝ) : ℝ := _root_.TimeScale.sigma T t

/-- Explicit unfolding of `TimeScale.sigma`. -/
theorem sigma_def (T : TimeScale) (t : ℝ) : T.sigma t = by
    classical
    exact if ((T : Set ℝ) ∩ Set.Ioi t).Nonempty then sInf ((T : Set ℝ) ∩ Set.Ioi t) else t := by
  by_cases h : ∃ s ∈ T, t < s
  · have h' : ((T : Set ℝ) ∩ Set.Ioi t).Nonempty := h
    rw [sigma, _root_.TimeScale.sigma_eq_sInf_of_exists h]
    simp only [h', ↓reduceIte]
    rfl
  · have h' : ¬ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty := h
    rw [sigma, _root_.TimeScale.sigma_eq_self_of_not_exists h]
    simp only [h', ↓reduceIte]

private lemma bddBelow_inter_Ioi (T : TimeScale) (t : ℝ) : BddBelow ((T : Set ℝ) ∩ Set.Ioi t) :=
  ⟨t, fun _ hs ↦ hs.2.le⟩

/-- When `𝕋` contains points strictly above `t`, `T.sigma t` equals `sInf (𝕋 ∩ (t, ∞))`. -/
theorem sigma_eq_sInf {T : TimeScale} {t : ℝ} (h : ((T : Set ℝ) ∩ Set.Ioi t).Nonempty) :
    T.sigma t = sInf ((T : Set ℝ) ∩ Set.Ioi t) :=
  _root_.TimeScale.sigma_eq_sInf_of_exists h

/-- When `𝕋` contains no points strictly above `t`, `T.sigma t = t`. -/
theorem sigma_eq_self {T : TimeScale} {t : ℝ} (h : ¬ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty) :
    T.sigma t = t :=
  _root_.TimeScale.sigma_eq_self_of_not_exists h

/-- If `𝕋 ∩ (t, ∞)` is nonempty, then `T.sigma t ∈ T` by closure of `𝕋`. -/
theorem sigma_mem_of_nonempty {T : TimeScale} {t : ℝ}
    (h : ((T : Set ℝ) ∩ Set.Ioi t).Nonempty) : T.sigma t ∈ T :=
  _root_.TimeScale.sigma_mem_of_exists h

/-- The forward jump operator maps `T` into `T`. -/
theorem sigma_mem {T : TimeScale} {t : ℝ} (ht : t ∈ T) : T.sigma t ∈ T :=
  _root_.TimeScale.sigma_mem ht

/-- The forward jump satisfies `t ≤ T.sigma t` for every `t : ℝ`. -/
theorem le_sigma (T : TimeScale) (t : ℝ) : t ≤ T.sigma t :=
  _root_.TimeScale.le_sigma T t

/-- Any point `s ∈ T` strictly above `t` bounds `T.sigma t` from above. -/
theorem sigma_le_of_lt {T : TimeScale} {t s : ℝ} (hs : s ∈ T) (hts : t < s) : T.sigma t ≤ s :=
  _root_.TimeScale.sigma_le_of_mem_of_lt hs hts

/-- The forward jump operator `T.sigma` is monotone on `ℝ`. -/
theorem sigma_mono (T : TimeScale) : Monotone T.sigma :=
  _root_.TimeScale.sigma_mono T

/-- No element of `T` lies strictly between `t` and `T.sigma t`. -/
theorem notMem_Ioo_sigma {T : TimeScale} {t s : ℝ} (hs : s ∈ T) : ¬ (t < s ∧ s < T.sigma t) :=
  fun ⟨h1, h2⟩ ↦ _root_.TimeScale.notMem_of_lt_lt_sigma h1 h2 hs

/-- The backward jump operator `ρ(t) = sup {s ∈ 𝕋 | s < t}`, aliased to `_root_.TimeScale.rho`.
-/
noncomputable abbrev rho (T : TimeScale) (t : ℝ) : ℝ := _root_.TimeScale.rho T t

/-- Explicit unfolding of `TimeScale.rho`. -/
theorem rho_def (T : TimeScale) (t : ℝ) : T.rho t = by
    classical
    exact if ((T : Set ℝ) ∩ Set.Iio t).Nonempty then sSup ((T : Set ℝ) ∩ Set.Iio t) else t := by
  by_cases h : ∃ s ∈ T, s < t
  · have h' : ((T : Set ℝ) ∩ Set.Iio t).Nonempty := h
    rw [rho, _root_.TimeScale.rho_eq_sSup_of_exists h]
    simp only [h', ↓reduceIte]
    rfl
  · have h' : ¬ ((T : Set ℝ) ∩ Set.Iio t).Nonempty := h
    rw [rho, _root_.TimeScale.rho_eq_self_of_not_exists h]
    simp only [h', ↓reduceIte]

private lemma bddAbove_inter_Iio (T : TimeScale) (t : ℝ) : BddAbove ((T : Set ℝ) ∩ Set.Iio t) :=
  ⟨t, fun _ hs ↦ hs.2.le⟩

/-- When `𝕋` contains points strictly below `t`, `T.rho t` equals `sSup (𝕋 ∩ (-∞, t))`. -/
theorem rho_eq_sSup {T : TimeScale} {t : ℝ} (h : ((T : Set ℝ) ∩ Set.Iio t).Nonempty) :
    T.rho t = sSup ((T : Set ℝ) ∩ Set.Iio t) :=
  _root_.TimeScale.rho_eq_sSup_of_exists h

/-- When `𝕋` contains no points strictly below `t`, `T.rho t = t`. -/
theorem rho_eq_self {T : TimeScale} {t : ℝ} (h : ¬ ((T : Set ℝ) ∩ Set.Iio t).Nonempty) :
    T.rho t = t :=
  _root_.TimeScale.rho_eq_self_of_not_exists h

/-- If `𝕋 ∩ (-∞, t)` is nonempty, then `T.rho t ∈ T` by closure of `𝕋`. -/
theorem rho_mem_of_nonempty {T : TimeScale} {t : ℝ}
    (h : ((T : Set ℝ) ∩ Set.Iio t).Nonempty) : T.rho t ∈ T :=
  _root_.TimeScale.rho_mem_of_exists h

/-- The backward jump operator maps `T` into `T`. -/
theorem rho_mem {T : TimeScale} {t : ℝ} (ht : t ∈ T) : T.rho t ∈ T :=
  _root_.TimeScale.rho_mem ht

/-- The backward jump satisfies `T.rho t ≤ t` for every `t : ℝ`. -/
theorem rho_le (T : TimeScale) (t : ℝ) : T.rho t ≤ t :=
  _root_.TimeScale.rho_le T t

/-- Any point `s ∈ T` strictly below `t` bounds `T.rho t` from below. -/
theorem le_rho_of_lt {T : TimeScale} {s t : ℝ} (hs : s ∈ T) (hst : s < t) : s ≤ T.rho t :=
  _root_.TimeScale.le_rho_of_mem_of_lt hs hst

/-- The backward jump operator `T.rho` is monotone on `ℝ`. -/
theorem rho_mono (T : TimeScale) : Monotone T.rho :=
  _root_.TimeScale.rho_mono T

/-- No element of `T` lies strictly between `T.rho t` and `t`. -/
theorem notMem_Ioo_rho {T : TimeScale} {t s : ℝ} (hs : s ∈ T) : ¬ (T.rho t < s ∧ s < t) :=
  fun ⟨h1, h2⟩ ↦ _root_.TimeScale.notMem_of_rho_lt_lt h1 h2 hs

/-- The forward graininess function `μ(t) = σ(t) - t`, aliased to `_root_.TimeScale.mu`. -/
noncomputable abbrev mu (T : TimeScale) (t : ℝ) : ℝ := _root_.TimeScale.mu T t

/-- Explicit unfolding of `TimeScale.mu`. -/
theorem mu_def (T : TimeScale) (t : ℝ) : T.mu t = T.sigma t - t := rfl
@[grind =] theorem add_mu_eq_sigma (T : TimeScale) (t : ℝ) : t + T.mu t = T.sigma t :=
  add_sub_cancel _ _
@[simp, grind =] theorem mu_add_eq_sigma (T : TimeScale) (t : ℝ) : T.mu t + t = T.sigma t :=
  sub_add_cancel _ _
/-- The graininess `T.mu t` is nonnegative for every `t : ℝ`. -/
theorem mu_nonneg (T : TimeScale) (t : ℝ) : 0 ≤ T.mu t := _root_.TimeScale.mu_nonneg T t
@[grind =] theorem mu_pos_iff {T : TimeScale} {t : ℝ} : 0 < T.mu t ↔ t < T.sigma t := sub_pos
@[grind =] theorem mu_eq_zero_iff {T : TimeScale} {t : ℝ} :
    T.mu t = 0 ↔ T.sigma t = t := sub_eq_zero

/-- A point `t` is right-scattered in `T` when `t < T.sigma t`. -/
@[expose] def IsRightScattered (T : TimeScale) (t : ℝ) : Prop := t < T.sigma t
/-- Explicit unfolding of `TimeScale.IsRightScattered`. -/
theorem isRightScattered_def (T : TimeScale) (t : ℝ) : T.IsRightScattered t = (t < T.sigma t) := rfl
@[simp, grind =] theorem isRightScattered_iff {T : TimeScale} {t : ℝ} :
    T.IsRightScattered t ↔ t < T.sigma t := Iff.rfl

/-- When `b` is right-scattered (`b < T.sigma b`), the half-open time-scale interval
`[a, σ(b))_𝕋` coincides with the closed time-scale interval `[a, b]_𝕋`. -/
theorem ico_sigma_eq_icc {T : TimeScale} {a b : ℝ} (hb : T.IsRightScattered b) :
    T.ico a (T.sigma b) = T.icc a b := by
  ext t; simp only [mem_ico_iff, mem_icc_iff]
  exact ⟨fun ⟨ht, ha, htb⟩ ↦ ⟨ht, ha, not_lt.mp fun hbt ↦ notMem_Ioo_sigma ht ⟨hbt, htb⟩⟩,
    fun ⟨ht, ha, htb⟩ ↦ ⟨ht, ha, lt_of_le_of_lt htb hb⟩⟩

/-- When `T.sigma b = b`, `[a, σ(b))_𝕋` equals `[a, b)_𝕋`. -/
theorem ico_sigma_eq_ico_of_sigma_eq {T : TimeScale} {a b : ℝ} (hb : T.sigma b = b) :
    T.ico a (T.sigma b) = T.ico a b := by rw [hb]

/-- At a right-scattered point `a ∈ T`, `[a, σ(a))_𝕋 = {a}`. -/
theorem ico_sigma_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) (has : T.IsRightScattered a) :
    T.ico a (T.sigma a) = {a} := (ico_sigma_eq_icc has).trans (icc_self ha)

/-- A point `t` is right-dense in `T` when `t ∈ T`, `T` contains points strictly above `t`, and
`T.sigma t = t`. -/
@[expose] def IsRightDense (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∧ T.sigma t = t
/-- Explicit unfolding of `TimeScale.IsRightDense`. -/
theorem isRightDense_def (T : TimeScale) (t : ℝ) :
    T.IsRightDense t = (t ∈ T ∧ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∧ T.sigma t = t) := rfl
@[grind =] theorem isRightDense_iff {T : TimeScale} {t : ℝ} :
    T.IsRightDense t ↔ t ∈ T ∧ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∧ T.sigma t = t := Iff.rfl

/-- Bridge between `PaperLib.Analysis.TimeScale.IsRightDense` and `_root_.TimeScale.IsRightDense`.
-/
theorem isRightDense_iff_timeScale {T : TimeScale} {t : ℝ} :
    T.IsRightDense t ↔ _root_.TimeScale.IsRightDense T t :=
  Iff.rfl

/-- Right-density of `t` is equivalent to `t ∈ T` and every `(t, t + δ)` meeting `T`. -/
theorem isRightDense_iff_forall_pos {T : TimeScale} {t : ℝ} :
    T.IsRightDense t ↔ t ∈ T ∧ ∀ δ > 0, ∃ s ∈ T, t < s ∧ s < t + δ :=
  _root_.TimeScale.isRightDense_iff_forall_exists

/-- A point `t` is left-scattered in `T` when `T.rho t < t`. -/
@[expose] def IsLeftScattered (T : TimeScale) (t : ℝ) : Prop := T.rho t < t
/-- Explicit unfolding of `TimeScale.IsLeftScattered`. -/
theorem isLeftScattered_def (T : TimeScale) (t : ℝ) : T.IsLeftScattered t = (T.rho t < t) := rfl
@[simp, grind =] theorem isLeftScattered_iff {T : TimeScale} {t : ℝ} :
    T.IsLeftScattered t ↔ T.rho t < t := Iff.rfl

/-- A point `t` is left-dense in `T` when `t ∈ T`, `T` contains points strictly below `t`, and
`T.rho t = t`. -/
@[expose] def IsLeftDense (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ ((T : Set ℝ) ∩ Set.Iio t).Nonempty ∧ T.rho t = t
/-- Explicit unfolding of `TimeScale.IsLeftDense`. -/
theorem isLeftDense_def (T : TimeScale) (t : ℝ) :
    T.IsLeftDense t = (t ∈ T ∧ ((T : Set ℝ) ∩ Set.Iio t).Nonempty ∧ T.rho t = t) := rfl
@[grind =] theorem isLeftDense_iff {T : TimeScale} {t : ℝ} :
    T.IsLeftDense t ↔ t ∈ T ∧ ((T : Set ℝ) ∩ Set.Iio t).Nonempty ∧ T.rho t = t := Iff.rfl

/-- Bridge between `PaperLib.Analysis.TimeScale.IsLeftDense` and `_root_.TimeScale.IsLeftDense`. -/
theorem isLeftDense_iff_timeScale {T : TimeScale} {t : ℝ} :
    T.IsLeftDense t ↔ _root_.TimeScale.IsLeftDense T t :=
  Iff.rfl

/-- Left-density of `t` is equivalent to `t ∈ T` and every `(t - δ, t)` meeting `T`. -/
theorem isLeftDense_iff_forall_pos {T : TimeScale} {t : ℝ} :
    T.IsLeftDense t ↔ t ∈ T ∧ ∀ δ > 0, ∃ s ∈ T, t - δ < s ∧ s < t :=
  _root_.TimeScale.isLeftDense_iff_forall_exists

/-- Every non-maximal point of `T` is either right-scattered or right-dense. -/
theorem isRightScattered_or_isRightDense_of_lt {T : TimeScale} {t u : ℝ}
    (ht : t ∈ T) (hu : u ∈ T) (htu : t < u) :
    T.IsRightScattered t ∨ T.IsRightDense t :=
  (lt_or_eq_of_le (T.le_sigma t)).imp id fun heq ↦ ⟨ht, ⟨u, hu, htu⟩, heq.symm⟩

/-- Every non-minimal point of `T` is either left-scattered or left-dense. -/
theorem isLeftScattered_or_isLeftDense_of_lt {T : TimeScale} {s t : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) :
    T.IsLeftScattered t ∨ T.IsLeftDense t :=
  (lt_or_eq_of_le (T.rho_le t)).imp id fun heq ↦ ⟨ht, ⟨s, hs, hst⟩, heq⟩

/-- If `t ∈ T` is right-scattered, then `ρ(σ(t)) = t`. -/
theorem rho_sigma_of_isRightScattered {T : TimeScale} {t : ℝ}
    (ht : t ∈ T) (hrs : T.IsRightScattered t) : T.rho (T.sigma t) = t :=
  _root_.TimeScale.IsRightScattered.rho_sigma ⟨ht, hrs⟩

/-- If `t ∈ T` is left-scattered, then `σ(ρ(t)) = t`. -/
theorem sigma_rho_of_isLeftScattered {T : TimeScale} {t : ℝ}
    (ht : t ∈ T) (hls : T.IsLeftScattered t) : T.sigma (T.rho t) = t :=
  _root_.TimeScale.IsLeftScattered.sigma_rho ⟨ht, hls⟩

/-- The derived set `𝕋^κ`, obtained by removing a left-scattered (or isolated) maximum of `𝕋`. -/
@[expose] def kappa (T : TimeScale) : Set ℝ :=
  {t ∈ (T : Set ℝ) | ((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∨ T.IsLeftDense t}
/-- Explicit unfolding of `TimeScale.kappa`. -/
theorem kappa_def (T : TimeScale) :
    T.kappa = {t ∈ (T : Set ℝ) | ((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∨ T.IsLeftDense t} := rfl
@[simp, grind =] theorem mem_kappa_iff {T : TimeScale} {t : ℝ} :
    t ∈ T.kappa ↔ t ∈ T ∧ (((T : Set ℝ) ∩ Set.Ioi t).Nonempty ∨ T.IsLeftDense t) := Iff.rfl

/-- The second derived set `𝕋^{κ²} = (𝕋^κ)^κ`. -/
@[expose] def kappa2 (T : TimeScale) : Set ℝ :=
  {t ∈ T.kappa | (T.kappa ∩ Set.Ioi t).Nonempty ∨
    (t ∈ T ∧ ∀ δ > 0, ∃ s ∈ T.kappa, t - δ < s ∧ s < t)}
/-- Explicit unfolding of `TimeScale.kappa2`. -/
theorem kappa2_def (T : TimeScale) :
    T.kappa2 = {t ∈ T.kappa | (T.kappa ∩ Set.Ioi t).Nonempty ∨
      (t ∈ T ∧ ∀ δ > 0, ∃ s ∈ T.kappa, t - δ < s ∧ s < t)} := rfl
/-- Explicit membership characterization of `TimeScale.kappa2`. -/
theorem mem_kappa2_iff {T : TimeScale} {t : ℝ} :
    t ∈ T.kappa2 ↔ t ∈ T.kappa ∧ ((T.kappa ∩ Set.Ioi t).Nonempty ∨
      (t ∈ T ∧ ∀ δ > 0, ∃ s ∈ T.kappa, t - δ < s ∧ s < t)) := Iff.rfl

/-- Simplified membership characterization of `TimeScale.kappa2`, omitting the redundant `t ∈ T`
conjunct (already implied by `t ∈ T.kappa`). -/
theorem mem_kappa2_iff_forall_pos {T : TimeScale} {t : ℝ} :
    t ∈ T.kappa2 ↔ t ∈ T.kappa ∧ ((T.kappa ∩ Set.Ioi t).Nonempty ∨
      ∀ δ > 0, ∃ s ∈ T.kappa, t - δ < s ∧ s < t) :=
  ⟨fun ⟨ht, h⟩ ↦ ⟨ht, h.imp id And.right⟩, fun ⟨ht, h⟩ ↦ ⟨ht, h.imp id (And.intro ht.1)⟩⟩

/-- `T.kappa` is contained in `T`. -/
theorem kappa_subset (T : TimeScale) : T.kappa ⊆ (T : Set ℝ) := fun _ ht ↦ ht.1
/-- `T.kappa2` is contained in `T.kappa`. -/
theorem kappa2_subset_kappa (T : TimeScale) : T.kappa2 ⊆ T.kappa := fun _ ht ↦ ht.1
/-- `T.kappa2` is contained in `T`. -/
theorem kappa2_subset (T : TimeScale) : T.kappa2 ⊆ (T : Set ℝ) :=
  T.kappa2_subset_kappa.trans T.kappa_subset

/-- Any point of `T` strictly below another point of `T` belongs to `T.kappa`. -/
theorem mem_kappa_of_lt {T : TimeScale} {t u : ℝ}
    (ht : t ∈ T) (hu : u ∈ T) (htu : t < u) : t ∈ T.kappa := ⟨ht, Or.inl ⟨u, hu, htu⟩⟩

/-- `T.kappa` is downward closed inside `T`. -/
theorem mem_kappa_of_le {T : TimeScale} {s u : ℝ}
    (hs : s ∈ T) (hu : u ∈ T.kappa) (hsu : s ≤ u) : s ∈ T.kappa :=
  (eq_or_lt_of_le hsu).elim (fun h ↦ h ▸ hu) (mem_kappa_of_lt hs hu.1)

/-- `T.kappa2` is downward closed inside `T`. -/
theorem mem_kappa2_of_le {T : TimeScale} {s u : ℝ}
    (hs : s ∈ T) (hu : u ∈ T.kappa2) (hsu : s ≤ u) : s ∈ T.kappa2 :=
  (eq_or_lt_of_le hsu).elim (fun h ↦ h ▸ hu) fun hlt ↦
    ⟨mem_kappa_of_lt hs hu.1.1 hlt, Or.inl ⟨u, hu.1, hlt⟩⟩

/-- If `t ∈ T` lies strictly below some point of `T.kappa`, then `T.sigma t ∈ T.kappa`. -/
theorem sigma_mem_kappa_of_lt {T : TimeScale} {t u : ℝ}
    (ht : t ∈ T) (hu : u ∈ T.kappa) (htu : t < u) : T.sigma t ∈ T.kappa :=
  mem_kappa_of_le (T.sigma_mem ht) hu (T.sigma_le_of_lt hu.1 htu)

/-- Exact characterization of `T.sigma t ∈ T.kappa` for `t ∈ T.kappa`. -/
theorem sigma_mem_kappa_iff {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa) :
    T.sigma t ∈ T.kappa ↔ (T.kappa ∩ Set.Ioi t).Nonempty ∨ T.sigma t = t :=
  ⟨fun hσ ↦ (lt_or_eq_of_le (T.le_sigma t)).imp (fun hlt ↦ ⟨T.sigma t, hσ, hlt⟩) Eq.symm,
   fun h ↦ h.elim (fun ⟨_, hu, htu⟩ ↦ sigma_mem_kappa_of_lt ht.1 hu htu) fun heq ↦ by rwa [heq]⟩

/-- Convenience specialization of `TimeScale.sigma_mem_kappa_iff` to `t ∈ T.kappa2` (using only
`ht.1 : t ∈ T.kappa`). Note that `t ∈ T.kappa2` alone does not guarantee `T.sigma t ∈ T.kappa`,
e.g. at `t = 1` in `[0, 1] ∪ {2}` where `1 ∈ T.kappa2` is a left-dense maximum of `T.kappa`
jumping to the left-scattered maximum `2 ∉ T.kappa`. -/
theorem sigma_mem_kappa_of_mem_kappa2 {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa2)
    (h : (T.kappa ∩ Set.Ioi t).Nonempty ∨ T.sigma t = t) : T.sigma t ∈ T.kappa :=
  (sigma_mem_kappa_iff ht.1).mpr h

private lemma notMem_kappa_cases {T : TimeScale} {m : ℝ} (hmT : m ∈ T) (hmκ : m ∉ T.kappa) :
    (∀ s ∈ T, s ≤ m) ∧ ((T.kappa = ∅ ∧ (T : Set ℝ) = {m}) ∨
      (T.rho m < m ∧ T.kappa = (T : Set ℝ) ∩ Set.Iic (T.rho m))) := by
  have hmax : ∀ s ∈ T, s ≤ m := fun s hs ↦ not_lt.mp fun hms ↦ hmκ (mem_kappa_of_lt hmT hs hms)
  by_cases hlow : ((T : Set ℝ) ∩ Set.Iio m).Nonempty
  · have hrho : T.rho m < m :=
      lt_of_le_of_ne (T.rho_le m) fun heq ↦ hmκ ⟨hmT, Or.inr ⟨hmT, hlow, heq⟩⟩
    exact ⟨hmax, Or.inr ⟨hrho, Subset.antisymm (fun t ht ↦ ⟨ht.1, le_rho_of_lt ht.1
      (lt_of_le_of_ne (hmax t ht.1) fun h ↦ hmκ (h ▸ ht))⟩)
      fun t ⟨htT, htle⟩ ↦ mem_kappa_of_lt htT hmT (htle.trans_lt hrho)⟩⟩
  · have heq : ∀ s ∈ T, s = m := fun s hsT ↦
      le_antisymm (hmax s hsT) (not_lt.mp fun hsm ↦ hlow ⟨s, hsT, hsm⟩)
    exact ⟨hmax, Or.inl ⟨eq_empty_of_forall_notMem fun s hsk ↦ hmκ (heq s hsk.1 ▸ hsk),
      Subset.antisymm (fun s hsT ↦ mem_singleton_iff.mpr (heq s hsT))
        (singleton_subset_iff.mpr hmT)⟩⟩

private lemma sigma_eq_of_subset_of_lt {S T : TimeScale} (hsub : (S : Set ℝ) ⊆ (T : Set ℝ))
    {t u : ℝ} (hu : u ∈ S) (htu : t < u) (hdown : ∀ s ∈ T, t < s → s ≤ u → s ∈ S) :
    S.sigma t = T.sigma t := by
  refine le_antisymm ?_ (by
    rw [sigma_eq_sInf ⟨u, hu, htu⟩, sigma_eq_sInf ⟨u, hsub hu, htu⟩]
    exact csInf_le_csInf (bddBelow_inter_Ioi T t) ⟨u, hu, htu⟩ (inter_subset_inter_left _ hsub))
  rw [sigma_eq_sInf ⟨u, hsub hu, htu⟩]
  exact le_csInf ⟨u, hsub hu, htu⟩ fun s ⟨hsT, hts⟩ ↦ (le_or_gt s u).elim
    (fun hsu ↦ S.sigma_le_of_lt (hdown s hsT hts hsu) hts)
    fun hus ↦ (S.sigma_le_of_lt hu htu).trans hus.le

/-- The derived set `T.kappa` is closed in `ℝ`. -/
theorem isClosed_kappa (T : TimeScale) : IsClosed T.kappa := by
  by_cases h : (T : Set ℝ) ⊆ T.kappa
  · exact Subset.antisymm T.kappa_subset h ▸ T.isClosed
  · rcases not_subset.mp h with ⟨m, hmT, hmκ⟩
    exact (notMem_kappa_cases hmT hmκ).2.elim (fun ⟨h₀, _⟩ ↦ h₀ ▸ isClosed_empty)
      fun ⟨_, hIic⟩ ↦ hIic ▸ T.isClosed.inter isClosed_Iic

/-- At `t ∈ T.kappa`, relative neighborhoods in `T.kappa` and in `T` agree. -/
theorem nhdsWithin_kappa_eq {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa) :
    nhdsWithin t T.kappa = nhdsWithin t (T : Set ℝ) := by
  have hsub : ((T : Set ℝ) \ T.kappa).Subsingleton := fun x hx y hy ↦
    le_antisymm (not_lt.mp fun hyx ↦ hy.2 (mem_kappa_of_lt hy.1 hx.1 hyx))
      (not_lt.mp fun hxy ↦ hx.2 (mem_kappa_of_lt hx.1 hy.1 hxy))
  have hinter : ((T : Set ℝ) \ T.kappa)ᶜ ∩ (T : Set ℝ) = T.kappa :=
    Subset.antisymm (fun _ hs ↦ by_contra fun hn ↦ hs.1 ⟨hs.2, hn⟩)
      fun _ hs ↦ ⟨fun h ↦ h.2 hs, hs.1⟩
  rw [← hinter, nhdsWithin_inter_of_mem]
  exact nhdsWithin_le_nhds (hsub.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 ht)

/-- Bridge between `PaperLib.Analysis.TimeScale.kappa` and `_root_.TimeScale.kappaTop`. -/
theorem kappa_eq_kappaTop (T : TimeScale) : T.kappa = T.kappaTop := rfl

/-- When `T.kappa` is nonempty, `T.kappa` forms a time scale in its own right. -/
@[expose] def kappaTimeScale (T : TimeScale) (h : T.kappa.Nonempty) : TimeScale :=
  ⟨T.kappa, h, T.isClosed_kappa⟩
@[simp] theorem coe_kappaTimeScale (T : TimeScale) (h : T.kappa.Nonempty) :
    ((T.kappaTimeScale h : TimeScale) : Set ℝ) = T.kappa := rfl
@[simp, grind =] theorem mem_kappaTimeScale_iff {T : TimeScale} {h : T.kappa.Nonempty} {t : ℝ} :
    t ∈ T.kappaTimeScale h ↔ t ∈ T.kappa := Iff.rfl
/-- When `T.kappa = T`, `T.kappaTimeScale h` coincides with `T`. -/
theorem kappaTimeScale_eq_self {T : TimeScale} (h : T.kappa.Nonempty)
    (hκ : T.kappa = (T : Set ℝ)) : T.kappaTimeScale h = T := TimeScale.ext hκ

@[simp] theorem kappa_kappaTimeScale (T : TimeScale) (h : T.kappa.Nonempty) :
    (T.kappaTimeScale h).kappa = T.kappa2 := by
  ext t; simp only [mem_kappa_iff, coe_kappaTimeScale, mem_kappaTimeScale_iff,
    isLeftDense_iff_forall_pos, mem_kappa2_iff]
  exact ⟨fun ⟨ht, hor⟩ ↦ ⟨ht, hor.imp id fun ⟨_, hp⟩ ↦ ⟨ht.1, hp⟩⟩,
    fun ⟨ht, hor⟩ ↦ ⟨ht, hor.imp id fun ⟨_, hp⟩ ↦ ⟨ht, hp⟩⟩⟩

/-- The second derived set `T.kappa2` is closed in `ℝ`. -/
theorem isClosed_kappa2 (T : TimeScale) : IsClosed T.kappa2 := by
  by_cases h : T.kappa.Nonempty
  · exact kappa_kappaTimeScale T h ▸ (T.kappaTimeScale h).isClosed_kappa
  · exact (eq_empty_of_forall_notMem fun t ht ↦ h ⟨t, mem_kappa2_iff.mp ht |>.1⟩) ▸ isClosed_empty

/-- When `t ∈ T` satisfies `T.sigma t ∈ T.kappa`, `(T.kappaTimeScale h).sigma t = T.sigma t`. -/
theorem sigma_kappaTimeScale_of_mem_kappa {T : TimeScale} (h : T.kappa.Nonempty) {t : ℝ}
    (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) : (T.kappaTimeScale h).sigma t = T.sigma t := by
  by_cases hne : (T.kappa ∩ Set.Ioi t).Nonempty
  · rcases hne with ⟨u, hu, htu⟩
    exact sigma_eq_of_subset_of_lt T.kappa_subset hu htu fun _ hsT _ hsu ↦
      mem_kappa_of_le hsT hu hsu
  · rw [sigma_eq_self hne,
      ((sigma_mem_kappa_iff (mem_kappa_of_le ht hσ (T.le_sigma t))).mp hσ).resolve_left hne]

/-- When `t ∈ T` satisfies `T.sigma t ∈ T.kappa`, `(T.kappaTimeScale h).mu t = T.mu t`. -/
theorem mu_kappaTimeScale_of_mem_kappa {T : TimeScale} (h : T.kappa.Nonempty) {t : ℝ}
    (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) : (T.kappaTimeScale h).mu t = T.mu t := by
  rw [mu_def, mu_def, sigma_kappaTimeScale_of_mem_kappa h ht hσ]

/-- Every `t ∈ T` with `T.sigma t ∈ T.kappa` belongs to `T.kappa2`. -/
theorem mem_kappa2_of_sigma_mem_kappa {T : TimeScale} {t : ℝ}
    (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) : t ∈ T.kappa2 := by
  have htκ : t ∈ T.kappa := mem_kappa_of_le ht hσ (T.le_sigma t)
  rcases lt_or_eq_of_le (T.le_sigma t) with hlt | heq
  · exact ⟨htκ, Or.inl ⟨T.sigma t, hσ, hlt⟩⟩
  · rcases htκ.2 with ⟨u, hu, htu⟩ | hld
    · rcases (isRightDense_iff_forall_pos.mp ⟨ht, ⟨u, hu, htu⟩, heq.symm⟩).2
        (u - t) (sub_pos.mpr htu) with ⟨s, hsT, hts, hsu⟩
      exact ⟨htκ, Or.inl ⟨s, mem_kappa_of_lt hsT hu (by linarith), hts⟩⟩
    · exact ⟨htκ, Or.inr ⟨ht, fun δ hδ ↦ let ⟨s, hsT, hds, hst⟩ :=
        (isLeftDense_iff_forall_pos.mp hld).2 δ hδ; ⟨s, mem_kappa_of_lt hsT ht hst, hds, hst⟩⟩⟩

/-! ### 3. Canonical time scales -/

/-- The continuous real-line time scale `ℝ`, aliased to `_root_.TimeScale.real`. -/
abbrev real : TimeScale := _root_.TimeScale.real
@[simp] theorem coe_real : ((real : TimeScale) : Set ℝ) = Set.univ := rfl
/-- Every real number belongs to `TimeScale.real`. -/
theorem mem_real (t : ℝ) : t ∈ real := trivial

/-- On `TimeScale.real`, `sigma` is the identity. -/
theorem sigma_real (t : ℝ) : real.sigma t = t := _root_.TimeScale.real_sigma t

/-- On `TimeScale.real`, `rho` is the identity. -/
theorem rho_real (t : ℝ) : real.rho t = t := _root_.TimeScale.real_rho t

/-- On `TimeScale.real`, `mu` vanishes identically. -/
theorem mu_real (t : ℝ) : real.mu t = 0 := _root_.TimeScale.real_mu t

/-- Every real number is right-dense in `TimeScale.real`. -/
theorem isRightDense_real (t : ℝ) : real.IsRightDense t :=
  ⟨mem_real t, ⟨t + 1, mem_real _, Set.mem_Ioi.mpr (by linarith)⟩, sigma_real t⟩

/-- Every real number is left-dense in `TimeScale.real`. -/
theorem isLeftDense_real (t : ℝ) : real.IsLeftDense t :=
  ⟨mem_real t, ⟨t - 1, mem_real _, Set.mem_Iio.mpr (by linarith)⟩, rho_real t⟩

@[simp] theorem kappa_real : real.kappa = Set.univ :=
  eq_univ_of_forall fun t ↦ ⟨mem_real t, Or.inr (isLeftDense_real t)⟩

@[simp] theorem kappa2_real : real.kappa2 = Set.univ :=
  eq_univ_of_forall fun t ↦ ⟨by simp, Or.inl ⟨t + 1, by simp, Set.mem_Ioi.mpr (by linarith)⟩⟩

/-- The uniform-grid time scale `hℤ = {n * h | n ∈ ℤ}` for step size `h > 0`. -/
@[expose] def step (h : ℝ) (hh : 0 < h) : TimeScale where
  carrier := Set.range fun n : ℤ ↦ (n : ℝ) * h
  isClosed' := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    let k : ℤ := ⌊x / h⌋
    have hk_ne : (k : ℝ) * h ≠ x := fun heq ↦ hx ⟨k, heq⟩
    have hlow : (k : ℝ) * h < x :=
      lt_of_le_of_ne ((le_div_iff₀ hh).mp (Int.floor_le (x / h))) hk_ne
    have hhigh : x < ((k + 1 : ℤ) : ℝ) * h := by
      have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h)); push_cast; linarith
    refine ⟨min (x - (k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h - x),
      lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh), fun y hy ⟨n, hn⟩ ↦ ?_⟩
    subst hn
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy1 : (k : ℝ) * h < (n : ℝ) * h := by
      have := min_le_left (x - (k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h - x); linarith [hy.1]
    have hy2 : (n : ℝ) * h < ((k + 1 : ℤ) : ℝ) * h := by
      have := min_le_right (x - (k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h - x); linarith [hy.2]
    have hn1 : k < n := Int.cast_lt.mp (lt_of_mul_lt_mul_right hy1 hh.le)
    have hn2 : n < k + 1 := Int.cast_lt.mp (lt_of_mul_lt_mul_right hy2 hh.le)
    omega
  nonempty' := ⟨0, 0, by simp⟩

@[simp] theorem coe_step (h : ℝ) (hh : 0 < h) :
    ((step h hh : TimeScale) : Set ℝ) = Set.range (fun n : ℤ ↦ (n : ℝ) * h) := rfl
@[grind =] theorem mem_step_iff {h : ℝ} (hh : 0 < h) {t : ℝ} :
    t ∈ step h hh ↔ ∃ n : ℤ, (n : ℝ) * h = t := Iff.rfl
/-- Every integer multiple `(n : ℝ) * h` belongs to `TimeScale.step h hh`. -/
theorem mul_mem_step (h : ℝ) (hh : 0 < h) (n : ℤ) : (n : ℝ) * h ∈ step h hh := ⟨n, rfl⟩

/-- On `hℤ`, the forward jump at any grid point `t ∈ hℤ` advances by `h`. -/
theorem sigma_step {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ step h hh) :
    (step h hh).sigma t = t + h := by
  rcases ht with ⟨n, rfl⟩
  have hnext_mem : ((n + 1 : ℤ) : ℝ) * h ∈ step h hh := ⟨n + 1, rfl⟩
  have hnext_eq : ((n + 1 : ℤ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
  have hlt : (n : ℝ) * h < ((n + 1 : ℤ) : ℝ) * h := by linarith
  refine le_antisymm (hnext_eq ▸ sigma_le_of_lt hnext_mem hlt) ?_
  rw [sigma_eq_sInf ⟨_, hnext_mem, hlt⟩]; refine le_csInf ⟨_, hnext_mem, hlt⟩ ?_
  rintro _ ⟨⟨m, rfl⟩, hnm⟩
  have hnm' : n < m := Int.cast_lt.mp (lt_of_mul_lt_mul_right hnm hh.le)
  have hle : ((n + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ m)
  nlinarith
@[simp] theorem sigma_step_mul (h : ℝ) (hh : 0 < h) (n : ℤ) :
    (step h hh).sigma ((n : ℝ) * h) = (n : ℝ) * h + h := sigma_step hh (mul_mem_step h hh n)
/-- On `hℤ`, the graininess at any grid point `t ∈ hℤ` equals `h`. -/
theorem mu_step {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ step h hh) : (step h hh).mu t = h := by
  rw [mu_def, sigma_step hh ht, add_sub_cancel_left]
@[simp] theorem mu_step_mul (h : ℝ) (hh : 0 < h) (n : ℤ) :
    (step h hh).mu ((n : ℝ) * h) = h := mu_step hh (mul_mem_step h hh n)
/-- Every point of `step h hh` is right-scattered. -/
theorem isRightScattered_step {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ step h hh) :
    (step h hh).IsRightScattered t := by rw [isRightScattered_iff, sigma_step hh ht]; linarith

@[simp] theorem kappa_step (h : ℝ) (hh : 0 < h) : (step h hh).kappa = (step h hh : Set ℝ) := by
  refine Subset.antisymm (kappa_subset _) fun t ⟨n, hn⟩ ↦ hn ▸ ?_
  exact mem_kappa_of_lt ⟨n, rfl⟩ ⟨n + 1, rfl⟩ (by push_cast; nlinarith)
@[simp] theorem kappa2_step (h : ℝ) (hh : 0 < h) : (step h hh).kappa2 = (step h hh : Set ℝ) := by
  rw [← kappa_kappaTimeScale _ (kappa_step h hh ▸ (step h hh).nonempty),
    kappaTimeScale_eq_self _ (kappa_step h hh), kappa_step]

private lemma step_eq_of_abs_sub_lt {h : ℝ} (hh : 0 < h) {s t : ℝ}
    (hs : s ∈ step h hh) (ht : t ∈ step h hh) (hd : |s - t| < h) : s = t := by
  rcases hs with ⟨m, rfl⟩; rcases ht with ⟨n, rfl⟩
  have hsub : (m : ℝ) * h - (n : ℝ) * h = ((m : ℝ) - (n : ℝ)) * h := by ring
  rw [hsub, abs_mul, abs_of_pos hh] at hd
  have hlt := abs_lt.mp (lt_of_mul_lt_mul_right (by linarith : |(m : ℝ) - (n : ℝ)| * h < 1 * h)
    hh.le)
  have h1 := Int.cast_lt.mp (show ((-1 : ℤ) : ℝ) < ((m - n : ℤ) : ℝ) by push_cast; linarith [hlt.1])
  have h2 := Int.cast_lt.mp (show ((m - n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [hlt.2])
  obtain rfl : m = n := by omega
  rfl

/-- The integer time scale `ℤ` viewed inside `ℝ` as `TimeScale.step 1 zero_lt_one`. -/
abbrev int : TimeScale := step 1 zero_lt_one
/-- Identification of `PaperLib.Analysis.TimeScale.int` with `_root_.TimeScale.int`. -/
theorem int_eq_timeScale_int : int = _root_.TimeScale.int := by
  ext t
  simp [int, mem_step_iff, _root_.TimeScale.mem_int_iff]
/-- Membership in `TimeScale.int` characterizes integer values in `ℝ`. -/
theorem mem_int_iff {t : ℝ} : t ∈ int ↔ ∃ n : ℤ, (n : ℝ) = t := by
  simp [int, mem_step_iff]
/-- Every integer `(n : ℝ)` belongs to `TimeScale.int`. -/
theorem intCast_mem_int (n : ℤ) : (n : ℝ) ∈ int := ⟨n, mul_one _⟩
/-- On `ℤ`, the forward jump at any integer point `t ∈ int` equals `t + 1`. -/
theorem sigma_int {t : ℝ} (ht : t ∈ int) : int.sigma t = t + 1 := sigma_step zero_lt_one ht
/-- On `ℤ`, `int.sigma (n : ℝ) = (n : ℝ) + 1`. -/
theorem sigma_int_intCast (n : ℤ) : int.sigma (n : ℝ) = (n : ℝ) + 1 := sigma_int (intCast_mem_int n)
/-- On `ℤ`, the graininess at any integer point `t ∈ int` equals `1`. -/
theorem mu_int {t : ℝ} (ht : t ∈ int) : int.mu t = 1 := mu_step zero_lt_one ht
/-- On `ℤ`, `int.mu (n : ℝ) = 1`. -/
theorem mu_int_intCast (n : ℤ) : int.mu (n : ℝ) = 1 := mu_int (intCast_mem_int n)
/-- The derived set `int.kappa` equals `int`. -/
theorem kappa_int : int.kappa = (int : Set ℝ) := kappa_step 1 zero_lt_one
/-- The second derived set `int.kappa2` equals `int`. -/
theorem kappa2_int : int.kappa2 = (int : Set ℝ) := kappa2_step 1 zero_lt_one

/-- The compact interval `[a, b]` (`a ≤ b`) as a time scale. -/
@[expose] def iccSpan (a b : ℝ) (hab : a ≤ b) : TimeScale :=
  ⟨Set.Icc a b, Set.nonempty_Icc.mpr hab, isClosed_Icc⟩
@[simp] theorem coe_iccSpan (a b : ℝ) (hab : a ≤ b) :
    ((iccSpan a b hab : TimeScale) : Set ℝ) = Set.Icc a b := rfl
@[simp, grind =] theorem mem_iccSpan_iff {a b : ℝ} (hab : a ≤ b) {t : ℝ} :
    t ∈ iccSpan a b hab ↔ a ≤ t ∧ t ≤ b := Iff.rfl

/-- Every point `t ∈ [a, b]` satisfies `(iccSpan a b hab).sigma t = t`. -/
theorem sigma_iccSpan_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ iccSpan a b hab) :
    (iccSpan a b hab).sigma t = t := by
  refine le_antisymm ?_ ((iccSpan a b hab).le_sigma t)
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · rw [sigma_eq_self]; rintro ⟨s, hsIcc, hbs⟩; exact hbs.not_ge hsIcc.2
  · by_contra! hlt
    let s := min b ((t + (iccSpan a b hab).sigma t) / 2)
    have hs_mem : s ∈ iccSpan a b hab :=
      ⟨le_min (ht.1.trans htb.le) (by linarith [ht.1]), min_le_left _ _⟩
    have hle := sigma_le_of_lt hs_mem (lt_min htb (by linarith))
    linarith [min_le_right b ((t + (iccSpan a b hab).sigma t) / 2)]

/-- For a nondegenerate compact interval `a < b`, `(iccSpan a b hab.le).kappa = [a, b]`. -/
theorem kappa_iccSpan {a b : ℝ} (hab : a < b) : (iccSpan a b hab.le).kappa = Set.Icc a b := by
  refine Subset.antisymm (kappa_subset _) fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · refine ⟨ht, Or.inr (isLeftDense_iff_forall_pos.mpr ⟨ht, fun δ hδ ↦ ?_⟩)⟩
    exact ⟨max a (t - δ / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩,
      lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt hab (by linarith)⟩
  · exact mem_kappa_of_lt ht ⟨hab.le, le_rfl⟩ htb

/-- For a nondegenerate compact interval `a < b`, `(iccSpan a b hab.le).kappa2 = [a, b]`. -/
theorem kappa2_iccSpan {a b : ℝ} (hab : a < b) : (iccSpan a b hab.le).kappa2 = Set.Icc a b := by
  have hκ : (iccSpan a b hab.le).kappa = (iccSpan a b hab.le : Set ℝ) := kappa_iccSpan hab
  rw [← kappa_kappaTimeScale _ (hκ ▸ (iccSpan a b hab.le).nonempty),
    kappaTimeScale_eq_self _ hκ, kappa_iccSpan hab]

/-- The compact subinterval `[a, b]_𝕋` (`a, b ∈ T`, `a ≤ b`) viewed as a time scale. -/
@[expose]
def subinterval (T : TimeScale) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) : TimeScale :=
  ⟨T.icc a b,
    (Set.insert_nonempty a {b}).mono (Set.pair_subset ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩),
    T.isClosed_icc a b⟩
@[simp] theorem coe_subinterval (T : TimeScale) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : ((T.subinterval a b ha hb hab : TimeScale) : Set ℝ) = T.icc a b := rfl
@[grind =] theorem mem_subinterval_iff {T : TimeScale} {a b : ℝ} {ha : a ∈ T}
    {hb : b ∈ T} {hab : a ≤ b} {t : ℝ} :
    t ∈ T.subinterval a b ha hb hab ↔ t ∈ T ∧ a ≤ t ∧ t ≤ b := Iff.rfl

/-- At `t ∈ [a, b)_𝕋`, `(T.subinterval a b ha hb hab).sigma t = T.sigma t`. -/
theorem sigma_subinterval_of_lt {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ T.ico a b) :
    (T.subinterval a b ha hb hab).sigma t = T.sigma t :=
  sigma_eq_of_subset_of_lt (T.icc_subset a b) ⟨hb, hab, le_rfl⟩ ht.2.2
    fun _ hsT hts hsb ↦ ⟨hsT, ht.2.1.trans hts.le, hsb⟩

/-- At `t ∈ [a, b)_𝕋`, `(T.subinterval a b ha hb hab).mu t = T.mu t`. -/
theorem mu_subinterval_of_lt {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ T.ico a b) :
    (T.subinterval a b ha hb hab).mu t = T.mu t := by
  rw [mu_def, mu_def, sigma_subinterval_of_lt ha hb hab ht]

@[simp] theorem sigma_subinterval_right (T : TimeScale) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : (T.subinterval a b ha hb hab).sigma b = b :=
  sigma_eq_self fun ⟨_, hs, hbs⟩ ↦ hbs.not_ge hs.2.2
@[simp] theorem mu_subinterval_right (T : TimeScale) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : (T.subinterval a b ha hb hab).mu b = 0 := by
  rw [mu_def, sigma_subinterval_right, sub_self]

/-- Every `t ∈ [a, b)_𝕋` belongs to `(T.subinterval a b ha hb hab).kappa`. -/
theorem mem_kappa_subinterval_of_lt {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {t : ℝ} (ht : t ∈ T.ico a b) :
    t ∈ (T.subinterval a b ha hb hab).kappa :=
  mem_kappa_of_lt ⟨ht.1, ht.2.1, ht.2.2.le⟩ ⟨hb, hab, le_rfl⟩ ht.2.2

@[simp] theorem ico_subinterval_right (T : TimeScale) (a b : ℝ) (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) : (T.subinterval a b ha hb hab).ico a b = T.ico a b := by
  ext t; simp only [mem_ico_iff, mem_subinterval_iff]
  exact ⟨fun ⟨⟨ht, _⟩, ha', hb'⟩ ↦ ⟨ht, ha', hb'⟩,
    fun ⟨ht, ha', hb'⟩ ↦ ⟨⟨ht, ha', hb'.le⟩, ha', hb'⟩⟩

/-- The canonical hybrid time scale `[0, 1] ∪ [2, 3]` exhibiting a left-dense, right-scattered
interface point at `t = 1`. -/
@[expose] def hybrid : TimeScale :=
  ⟨Set.Icc 0 1 ∪ Set.Icc 2 3, ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, isClosed_Icc.union isClosed_Icc⟩
@[simp] theorem coe_hybrid : ((hybrid : TimeScale) : Set ℝ) = Set.Icc 0 1 ∪ Set.Icc 2 3 := rfl
@[simp, grind =] theorem mem_hybrid_iff {t : ℝ} :
    t ∈ hybrid ↔ (0 ≤ t ∧ t ≤ 1) ∨ (2 ≤ t ∧ t ≤ 3) := Iff.rfl
/-- `1` belongs to `TimeScale.hybrid`. -/
theorem one_mem_hybrid : (1 : ℝ) ∈ hybrid := Or.inl ⟨zero_le_one, le_rfl⟩

@[simp] theorem sigma_hybrid_one : hybrid.sigma 1 = 2 := by
  have h2 : (2 : ℝ) ∈ hybrid := Or.inr ⟨le_rfl, by norm_num⟩
  refine le_antisymm (sigma_le_of_lt h2 one_lt_two) ?_
  rw [sigma_eq_sInf ⟨2, h2, one_lt_two⟩]
  refine le_csInf ⟨2, h2, one_lt_two⟩ fun s ⟨hs, h1s⟩ ↦ ?_
  rcases hs with ⟨_, hs1⟩ | ⟨h2s, _⟩
  · linarith [Set.mem_Ioi.mp h1s]
  · exact h2s
@[simp] theorem mu_hybrid_one : hybrid.mu 1 = 1 := by rw [mu_def, sigma_hybrid_one]; norm_num
/-- `1` is left-dense in `TimeScale.hybrid`. -/
theorem isLeftDense_hybrid_one : hybrid.IsLeftDense 1 :=
  isLeftDense_iff_forall_pos.mpr ⟨one_mem_hybrid, fun δ hδ ↦
    ⟨max 0 (1 - δ / 2), Or.inl ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩,
      lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt zero_lt_one (by linarith)⟩⟩
/-- `1` is right-scattered in `TimeScale.hybrid`. -/
theorem isRightScattered_hybrid_one : hybrid.IsRightScattered 1 := by
  rw [isRightScattered_iff, sigma_hybrid_one]; exact one_lt_two

@[simp] theorem kappa_hybrid : hybrid.kappa = (hybrid : Set ℝ) := by
  refine Subset.antisymm (kappa_subset _) fun t ht ↦ ?_
  have ht_le3 : t ≤ 3 := by rcases ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  rcases eq_or_lt_of_le ht_le3 with rfl | hlt
  · refine ⟨ht, Or.inr (isLeftDense_iff_forall_pos.mpr ⟨ht, fun δ hδ ↦ ?_⟩)⟩
    exact ⟨max 2 (3 - δ / 2), Or.inr ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩,
      lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by norm_num) (by linarith)⟩
  · exact mem_kappa_of_lt ht (Or.inr ⟨by norm_num, le_rfl⟩) hlt
@[simp] theorem kappa2_hybrid : hybrid.kappa2 = (hybrid : Set ℝ) := by
  rw [← kappa_kappaTimeScale _ (kappa_hybrid ▸ hybrid.nonempty),
    kappaTimeScale_eq_self _ kappa_hybrid, kappa_hybrid]

/-! ### 4. Hilger delta derivative -/

/-- `T.HasDeltaDerivAt f f' t` states that `f'` is a Hilger delta derivative of `f` at `t` along
the time scale `T`: for every `ε > 0` there exists `δ > 0` such that
`|(f(σ(t)) - f(s)) - f' * (σ(t) - s)| ≤ ε * |σ(t) - s|` for all `s ∈ T` with `|s - t| < δ`. -/
@[expose] def HasDeltaDerivAt (T : TimeScale) (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s ∈ T, |s - t| < δ →
    |(f (T.sigma t) - f s) - f' * (T.sigma t - s)| ≤ ε * |T.sigma t - s|

/-- Explicit unfolding of `TimeScale.HasDeltaDerivAt`. -/
theorem hasDeltaDerivAt_def (T : TimeScale) (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) :
    T.HasDeltaDerivAt f f' t =
      (∀ ε > 0, ∃ δ > 0, ∀ s ∈ T, |s - t| < δ →
        |(f (T.sigma t) - f s) - f' * (T.sigma t - s)| ≤ ε * |T.sigma t - s|) := rfl

/-- `f` is delta-differentiable at `t` on `T` when `T.HasDeltaDerivAt f f' t` holds for some
`f'`. -/
@[expose] def DeltaDifferentiableAt (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f', T.HasDeltaDerivAt f f' t

/-- Explicit unfolding of `TimeScale.DeltaDifferentiableAt`. -/
theorem deltaDifferentiableAt_def (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) :
    T.DeltaDifferentiableAt f t = (∃ f', T.HasDeltaDerivAt f f' t) := rfl

private lemma hasDeltaDerivAt_iff_timeScale {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt f f' t ↔ _root_.TimeScale.HasDeltaDerivAt T f f' t := by
  rw [hasDeltaDerivAt_def, _root_.TimeScale.hasDeltaDerivAt_def]
  exact (and_iff_right ht).symm

/-- At any point `t ∈ T.kappa`, the Hilger delta derivative is unique. -/
theorem HasDeltaDerivAt.unique {T : TimeScale} {f : ℝ → ℝ} {f₁ f₂ t : ℝ}
    (h₁ : T.HasDeltaDerivAt f f₁ t) (h₂ : T.HasDeltaDerivAt f f₂ t) (ht : t ∈ T.kappa) :
    f₁ = f₂ :=
  ((hasDeltaDerivAt_iff_timeScale ht).mp h₁).eq ((hasDeltaDerivAt_iff_timeScale ht).mp h₂)

/-- The Hilger delta derivative `f^Δ(t)` on `T`, defaulting to `0` when `t ∉ T.kappa` or `f` is
not delta-differentiable at `t`. -/
@[expose] noncomputable def deltaDeriv (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : t ∈ T.kappa ∧ T.DeltaDifferentiableAt f t then h.2.choose else 0

/-- Explicit unfolding of `TimeScale.deltaDeriv`. -/
theorem deltaDeriv_def (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) : T.deltaDeriv f t = by
    classical
    exact if h : t ∈ T.kappa ∧ T.DeltaDifferentiableAt f t then h.2.choose else 0 := rfl

/-- The second Hilger delta derivative `f^{ΔΔ}(t)` on `T`, defined as the delta derivative of
`T.deltaDeriv f` along `T.kappaTimeScale h` when `T.kappa` is nonempty and `0` otherwise. -/
@[expose] noncomputable def deltaDeriv2 (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : T.kappa.Nonempty then (T.kappaTimeScale h).deltaDeriv (T.deltaDeriv f) t else 0

/-- Explicit unfolding of `TimeScale.deltaDeriv2`. -/
theorem deltaDeriv2_def (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) : T.deltaDeriv2 f t = by
    classical
    exact if h : T.kappa.Nonempty then
      (T.kappaTimeScale h).deltaDeriv (T.deltaDeriv f) t else 0 := rfl

/-- When `T.kappa` is nonempty, `T.deltaDeriv2 f t` differentiates `T.deltaDeriv f` along
`T.kappaTimeScale h`. -/
theorem deltaDeriv2_eq_of_nonempty {T : TimeScale} {f : ℝ → ℝ} {t : ℝ} (h : T.kappa.Nonempty) :
    T.deltaDeriv2 f t = (T.kappaTimeScale h).deltaDeriv (T.deltaDeriv f) t := by
  simp [deltaDeriv2_def, h]

/-- When `T.kappa` is empty, `T.deltaDeriv2 f t` vanishes. -/
theorem deltaDeriv2_eq_zero_of_not_nonempty {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ T.kappa.Nonempty) : T.deltaDeriv2 f t = 0 := by simp [deltaDeriv2_def, h]

/-- `HasDeltaDerivAt` implies `DeltaDifferentiableAt`. -/
theorem HasDeltaDerivAt.deltaDifferentiableAt {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) : T.DeltaDifferentiableAt f t := ⟨f', hf⟩

/-- If `t ∈ T.kappa` and `f` is delta-differentiable at `t`, then `T.deltaDeriv f t` is a valid
delta derivative of `f` at `t`. -/
theorem DeltaDifferentiableAt.hasDeltaDerivAt {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ T.kappa) (hf : T.DeltaDifferentiableAt f t) :
    T.HasDeltaDerivAt f (T.deltaDeriv f t) t := by
  have hcond : t ∈ T.kappa ∧ T.DeltaDifferentiableAt f t := ⟨ht, hf⟩
  have heq : T.deltaDeriv f t = hcond.2.choose := by simp [deltaDeriv_def, ht, hf]
  exact heq ▸ hcond.2.choose_spec

/-- On `t ∈ T.kappa`, `T.HasDeltaDerivAt f f' t` determines `T.deltaDeriv f t = f'`. -/
theorem HasDeltaDerivAt.deltaDeriv_eq {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ T.kappa) (hf : T.HasDeltaDerivAt f f' t) : T.deltaDeriv f t = f' :=
  (hf.deltaDifferentiableAt.hasDeltaDerivAt ht).unique hf ht

/-- Outside `T.kappa`, `T.deltaDeriv f t` vanishes by convention. -/
theorem deltaDeriv_eq_zero_of_notMem_kappa {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ T.kappa) : T.deltaDeriv f t = 0 := by simp [deltaDeriv_def, ht]

/-- Outside `T.kappa2`, `T.deltaDeriv2 f t` vanishes by convention. -/
theorem deltaDeriv2_eq_zero_of_notMem_kappa2 {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ T.kappa2) : T.deltaDeriv2 f t = 0 := by
  by_cases h : T.kappa.Nonempty
  · rw [deltaDeriv2_eq_of_nonempty h]
    exact deltaDeriv_eq_zero_of_notMem_kappa (by rwa [kappa_kappaTimeScale])
  · exact deltaDeriv2_eq_zero_of_not_nonempty h

/-- When `f` is not delta-differentiable at `t`, `T.deltaDeriv f t` vanishes. -/
theorem deltaDeriv_eq_zero_of_not_deltaDifferentiableAt {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hf : ¬ T.DeltaDifferentiableAt f t) : T.deltaDeriv f t = 0 := by simp [deltaDeriv_def, hf]

private lemma exists_disjoint_ball_of_notMem {T : TimeScale} {t : ℝ} (ht : t ∉ T) :
    ∃ δ > 0, ∀ s ∈ T, |s - t| < δ → False := by
  rcases Metric.isOpen_iff.mp (isOpen_compl_iff.mpr T.isClosed) t ht with ⟨δ, hδ, hball⟩
  exact ⟨δ, hδ, fun s hs hd ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq]) hs⟩

private lemma hasDeltaDerivAt_of_notMem {T : TimeScale} {t : ℝ} (ht : t ∉ T)
    (f : ℝ → ℝ) (f' : ℝ) : T.HasDeltaDerivAt f f' t := by
  rcases exists_disjoint_ball_of_notMem ht with ⟨δ, hδ, hempty⟩
  exact fun _ _ ↦ ⟨δ, hδ, fun s hs hd ↦ (hempty s hs hd).elim⟩

private lemma eventually_nhdsWithin_iff {T : TimeScale} {t : ℝ} {P : ℝ → Prop} :
    (∀ᶠ s in nhdsWithin t (T : Set ℝ), P s) ↔ ∃ δ > 0, ∀ s ∈ T, |s - t| < δ → P s := by
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  exact exists_congr fun δ ↦ and_congr_right fun _ ↦
    ⟨fun h s hs hd ↦ h ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩,
     fun h s ⟨hd, hs⟩ ↦ h s hs (by rwa [Metric.mem_ball, Real.dist_eq] at hd)⟩

/-- Forward-jump identity `f(σ(t)) = f(t) + μ(t) * f'` for any delta derivative `f'` at `t ∈ T`. -/
theorem HasDeltaDerivAt.sigma_apply {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (ht : t ∈ T) :
    f (T.sigma t) = f t + T.mu t * f' := by
  suffices hzero : |(f (T.sigma t) - f t) - f' * T.mu t| = 0 by linarith [abs_eq_zero.mp hzero]
  refine le_antisymm ?_ (abs_nonneg _)
  by_contra! hpos
  have hμ_nn : 0 ≤ T.mu t := T.mu_nonneg t
  let ε := |(f (T.sigma t) - f t) - f' * T.mu t| / (2 * (T.mu t + 1))
  have hε : 0 < ε := div_pos hpos (by linarith)
  rcases hf ε hε with ⟨δ, hδ, hb⟩
  have hest := hb t ht (by simpa using hδ)
  rw [← mu_def, abs_of_nonneg hμ_nn] at hest
  have h1 : ε * T.mu t ≤ ε * (T.mu t + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h2 : ε * (T.mu t + 1) = |(f (T.sigma t) - f t) - f' * T.mu t| / 2 := by
    dsimp [ε]; field_simp
  linarith

/-- Forward-jump identity `f(σ(t)) = f(t) + μ(t) * f^Δ(t)` for a delta-differentiable function at
`t ∈ T`. -/
theorem DeltaDifferentiableAt.sigma_apply {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (ht : t ∈ T) :
    f (T.sigma t) = f t + T.mu t * T.deltaDeriv f t := by
  by_cases hκ : t ∈ T.kappa
  · exact (hf.hasDeltaDerivAt hκ).sigma_apply ht
  · have hno : ¬ ((T : Set ℝ) ∩ Set.Ioi t).Nonempty := fun hne ↦ hκ ⟨ht, Or.inl hne⟩
    rw [sigma_eq_self hno, mu_def, sigma_eq_self hno, sub_self, zero_mul, add_zero]

/-- Every delta-differentiable function at `t` is continuous within `T` at `t`. -/
theorem HasDeltaDerivAt.continuousWithinAt {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) : ContinuousWithinAt f (T : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]
  by_cases ht : t ∈ T
  · intro ε hε
    have hμ : 0 ≤ T.mu t := T.mu_nonneg t
    let ε₁ := ε / (2 * (T.mu t + 1))
    have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
    rcases hf ε₁ hε₁ with ⟨δ₁, hδ₁, hb⟩
    refine ⟨min δ₁ ((ε / 2) / (ε₁ + |f'| + 1)),
      lt_min hδ₁ (div_pos (half_pos hε) (by positivity)), fun s hs hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hest := hb s hs (hd.trans_le (min_le_left _ _))
    have hid : f s - f t = -((f (T.sigma t) - f s) - f' * (T.sigma t - s)) + f' * (s - t) := by
      rw [hf.sigma_apply ht, mu_def]; ring
    have hσs : |T.sigma t - s| ≤ T.mu t + |s - t| :=
      (show T.sigma t - s = T.mu t + (t - s) by rw [mu_def]; ring) ▸
        (abs_add_le _ _).trans (by rw [abs_of_nonneg hμ, abs_sub_comm])
    have h1 : ε₁ * T.mu t < ε / 2 := by
      have heq : ε₁ * (T.mu t + 1) = ε / 2 := by dsimp [ε₁]; field_simp
      linarith [mul_lt_mul_of_pos_left (by linarith : T.mu t < T.mu t + 1) hε₁]
    have h2 : (ε₁ + |f'|) * |s - t| < ε / 2 := by
      have hd2 := (lt_div_iff₀ (by positivity : 0 < ε₁ + |f'| + 1)).mp
        (hd.trans_le (min_le_right _ _))
      have hle := mul_le_mul_of_nonneg_right (by linarith : ε₁ + |f'| ≤ ε₁ + |f'| + 1)
        (abs_nonneg (s - t))
      linarith
    have habs : |f s - f t| ≤ |(f (T.sigma t) - f s) - f' * (T.sigma t - s)| + |f'| * |s - t| :=
      hid ▸ (abs_add_le _ _).trans (by rw [abs_neg, abs_mul])
    nlinarith
  · rcases exists_disjoint_ball_of_notMem ht with ⟨δ, hδ, hempty⟩
    exact fun _ _ ↦ ⟨δ, hδ, fun s hs hd ↦ (hempty s hs (by rwa [Real.dist_eq] at hd)).elim⟩

/-- Any `f : ℝ → ℝ` that is delta-differentiable on `T.kappa` is continuous on all of `T`. -/
theorem continuousOn_of_deltaDifferentiableOn_kappa {T : TimeScale} {f : ℝ → ℝ}
    (hf : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt f t) : ContinuousOn f (T : Set ℝ) := by
  intro t htT
  by_cases htκ : t ∈ T.kappa
  · exact let ⟨_, hf'⟩ := hf t htκ; hf'.continuousWithinAt
  · rcases notMem_kappa_cases htT htκ with ⟨hmax, ⟨-, hs⟩ | ⟨hrho, -⟩⟩
    · rw [hs]; exact continuousWithinAt_singleton
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨t - T.rho t, sub_pos.mpr hrho,
        fun s hsT hd ↦ ?_⟩
      obtain rfl : s = t := le_antisymm (hmax s hsT) (not_lt.mp fun hst ↦ by
        linarith [le_rho_of_lt hsT hst, (abs_lt.mp (Real.dist_eq s t ▸ hd)).1])
      simpa using hε

/-- At a right-scattered point `t`, continuity of `f` within `T` at `t` implies
`T.HasDeltaDerivAt f ((f (T.sigma t) - f t) / T.mu t) t`. -/
theorem hasDeltaDerivAt_of_isRightScattered {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hrs : T.IsRightScattered t) (hc : ContinuousWithinAt f (T : Set ℝ) t) :
    T.HasDeltaDerivAt f ((f (T.sigma t) - f t) / T.mu t) t := by
  intro ε hε
  have hμ : 0 < T.mu t := mu_pos_iff.mpr hrs
  let f' := (f (T.sigma t) - f t) / T.mu t
  have hf'_mul : f' * (T.sigma t - t) = f (T.sigma t) - f t := by
    dsimp [f']; rw [← mu_def, div_mul_cancel₀ _ hμ.ne']
  rcases (Metric.continuousWithinAt_iff.mp hc) (ε * T.mu t / 4) (by positivity) with ⟨δ₁, hδ₁, hc_e⟩
  refine ⟨min (T.mu t / 2) (min δ₁ ((ε * T.mu t / 4) / (|f'| + 1))),
    lt_min (half_pos hμ) (lt_min hδ₁ (div_pos (by positivity) (by positivity))), fun s hs hd ↦ ?_⟩
  have hd_half : |s - t| < T.mu t / 2 := hd.trans_le (min_le_left _ _)
  have hd₁ : |s - t| < δ₁ := (hd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hd₂ := (lt_div_iff₀ (by positivity : 0 < |f'| + 1)).mp
    ((hd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hσs_ge : T.mu t / 2 ≤ |T.sigma t - s| := (le_abs_self _).trans' (by
    have := (abs_lt.mp hd_half).2; rw [mu_def] at this ⊢; linarith)
  have hid : (f (T.sigma t) - f s) - f' * (T.sigma t - s) = (f t - f s) + f' * (s - t) := by
    linarith [hf'_mul]
  have hf_diff : |f t - f s| < ε * T.mu t / 4 := by
    have := hc_e hs (by rwa [Real.dist_eq]); rwa [Real.dist_eq, abs_sub_comm] at this
  have hf'_term : |f'| * |s - t| < ε * T.mu t / 4 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : |f'| ≤ |f'| + 1) (abs_nonneg (s - t))]
  have habs : |(f (T.sigma t) - f s) - f' * (T.sigma t - s)| ≤ |f t - f s| + |f'| * |s - t| :=
    hid ▸ (abs_add_le _ _).trans (by rw [abs_mul])
  nlinarith

/-- At a right-scattered point `t`, `f` has delta derivative `(f(σ(t)) - f(t)) / μ(t)` at `t`
if and only if `f` is continuous within `T` at `t`. -/
theorem hasDeltaDerivAt_of_isRightScattered_iff {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hrs : T.IsRightScattered t) :
    T.HasDeltaDerivAt f ((f (T.sigma t) - f t) / T.mu t) t ↔
      ContinuousWithinAt f (T : Set ℝ) t :=
  ⟨HasDeltaDerivAt.continuousWithinAt, hasDeltaDerivAt_of_isRightScattered hrs⟩

/-- At a right-scattered point `t ∈ T` where `f` is continuous within `T`,
`T.deltaDeriv f t = (f(σ(t)) - f(t)) / μ(t)`. -/
theorem deltaDeriv_of_isRightScattered {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ T) (hrs : T.IsRightScattered t) (hc : ContinuousWithinAt f (T : Set ℝ) t) :
    T.deltaDeriv f t = (f (T.sigma t) - f t) / T.mu t :=
  (hasDeltaDerivAt_of_isRightScattered hrs hc).deltaDeriv_eq
    (mem_kappa_of_lt ht (T.sigma_mem ht) hrs)

/-- When `T.sigma t = t` (in particular at every right-dense point and every left-dense maximum),
`T.HasDeltaDerivAt f f' t` is equivalent to `HasDerivWithinAt f f' (T : Set ℝ) t`. -/
theorem hasDeltaDerivAt_iff_hasDerivWithinAt {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hsig : T.sigma t = t) :
    T.HasDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (T : Set ℝ) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff, hasDeltaDerivAt_def]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_nhdsWithin_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun s _ ↦ imp_congr_right fun _ ↦ ?_
  rw [hsig, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_sub_comm t s]
  have hid : (f t - f s) - f' * (t - s) = -(f s - f t - (s - t) * f') := by ring
  rw [hid, abs_neg]

/-- Local congruence for `HasDeltaDerivAt`: if `f₁` and `f₂` agree in a relative neighborhood of
`t` in `T` and at `T.sigma t`, then `T.HasDeltaDerivAt f₁ f' t` transfers to `f₂`. -/
theorem HasDeltaDerivAt.congr_of_eventuallyEq {T : TimeScale} {f₁ f₂ : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f₁ f' t) (h : f₁ =ᶠ[nhdsWithin t (T : Set ℝ)] f₂)
    (hσ : f₁ (T.sigma t) = f₂ (T.sigma t)) :
    T.HasDeltaDerivAt f₂ f' t := by
  rcases eventually_nhdsWithin_iff.mp h with ⟨δ₀, hδ₀, heq⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hb⟩
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun s hs hd ↦ ?_⟩
  rw [← hσ, ← heq s hs (hd.trans_le (min_le_left _ _))]
  exact hb s hs (hd.trans_le (min_le_right _ _))

/-- If `f₁` and `f₂` agree everywhere on `T`, then `T.deltaDeriv f₁ t = T.deltaDeriv f₂ t`. -/
theorem deltaDeriv_congr_of_eqOn {T : TimeScale} {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (h : Set.EqOn f₁ f₂ (T : Set ℝ)) : T.deltaDeriv f₁ t = T.deltaDeriv f₂ t := by
  by_cases hκ : t ∈ T.kappa
  · have h_ev : f₁ =ᶠ[nhdsWithin t (T : Set ℝ)] f₂ :=
      eventually_nhdsWithin_of_forall fun s hs ↦ h hs
    have hσ : f₁ (T.sigma t) = f₂ (T.sigma t) := h (T.sigma_mem hκ.1)
    by_cases hd : T.DeltaDifferentiableAt f₁ t
    · exact ((hd.hasDeltaDerivAt hκ).congr_of_eventuallyEq h_ev hσ).deltaDeriv_eq hκ |>.symm
    · have hd₂ : ¬ T.DeltaDifferentiableAt f₂ t := fun ⟨f', hf'⟩ ↦
        hd ⟨f', hf'.congr_of_eventuallyEq h_ev.symm hσ.symm⟩
      rw [deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hd,
        deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hd₂]
  · rw [deltaDeriv_eq_zero_of_notMem_kappa hκ, deltaDeriv_eq_zero_of_notMem_kappa hκ]

/-- When `t ∈ T` satisfies `T.sigma t ∈ T.kappa`, `HasDeltaDerivAt` along `T.kappaTimeScale h` is
equivalent to `HasDeltaDerivAt` along `T`. -/
theorem hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa {T : TimeScale}
    (h : T.kappa.Nonempty) {g : ℝ → ℝ} {g' t : ℝ} (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) :
    (T.kappaTimeScale h).HasDeltaDerivAt g g' t ↔ T.HasDeltaDerivAt g g' t := by
  have hnhds : nhdsWithin t ((T.kappaTimeScale h : TimeScale) : Set ℝ) =
      nhdsWithin t (T : Set ℝ) := nhdsWithin_kappa_eq (mem_kappa_of_le ht hσ (T.le_sigma t))
  rw [hasDeltaDerivAt_def, hasDeltaDerivAt_def, sigma_kappaTimeScale_of_mem_kappa h ht hσ]
  exact forall₂_congr fun _ _ ↦ by
    rw [← eventually_nhdsWithin_iff, ← eventually_nhdsWithin_iff, hnhds]

/-- When `t ∈ T` satisfies `T.sigma t ∈ T.kappa`, `(T.kappaTimeScale h).deltaDeriv g t` agrees with
`T.deltaDeriv g t`. -/
theorem deltaDeriv_kappaTimeScale_of_sigma_mem_kappa {T : TimeScale} (h : T.kappa.Nonempty)
    (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) :
    (T.kappaTimeScale h).deltaDeriv g t = T.deltaDeriv g t := by
  have htκ : t ∈ T.kappa := mem_kappa_of_le ht hσ (T.le_sigma t)
  have htκ2 : t ∈ (T.kappaTimeScale h).kappa := by
    rw [kappa_kappaTimeScale]; exact mem_kappa2_of_sigma_mem_kappa ht hσ
  by_cases hg : T.DeltaDifferentiableAt g t
  · exact ((hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa h ht hσ).mpr
      (hg.hasDeltaDerivAt htκ)).deltaDeriv_eq htκ2
  · have hg' : ¬ (T.kappaTimeScale h).DeltaDifferentiableAt g t := fun ⟨d, hd⟩ ↦
      hg ⟨d, (hasDeltaDerivAt_kappaTimeScale_iff_of_sigma_mem_kappa h ht hσ).mp hd⟩
    rw [deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hg',
      deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hg]

/-- When `t ∈ T` satisfies `T.sigma t ∈ T.kappa`, `T.deltaDeriv2 f t` equals the iterated ambient
delta derivative `T.deltaDeriv (T.deltaDeriv f) t`. -/
theorem deltaDeriv2_eq_deltaDeriv_of_sigma_mem_kappa {T : TimeScale} (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ T) (hσ : T.sigma t ∈ T.kappa) :
    T.deltaDeriv2 f t = T.deltaDeriv (T.deltaDeriv f) t := by
  rw [deltaDeriv2_eq_of_nonempty ⟨T.sigma t, hσ⟩]
  exact deltaDeriv_kappaTimeScale_of_sigma_mem_kappa ⟨T.sigma t, hσ⟩ (T.deltaDeriv f) ht hσ

/-- When `T.kappa = T`, `T.deltaDeriv2 f` coincides globally with
`T.deltaDeriv (T.deltaDeriv f)`. -/
theorem deltaDeriv2_eq_of_kappa_eq_self {T : TimeScale} (hκ : T.kappa = (T : Set ℝ))
    (f : ℝ → ℝ) : T.deltaDeriv2 f = T.deltaDeriv (T.deltaDeriv f) := by
  ext t
  have h : T.kappa.Nonempty := hκ ▸ T.nonempty
  rw [deltaDeriv2_eq_of_nonempty h, kappaTimeScale_eq_self h hκ]

/-! #### Algebraic differentiation rules -/

/-- A constant function has delta derivative `0` at every point. -/
theorem hasDeltaDerivAt_const (T : TimeScale) (c t : ℝ) : T.HasDeltaDerivAt (fun _ ↦ c) 0 t :=
  fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simp only [sub_self, zero_mul, abs_zero]; positivity⟩

@[simp] theorem deltaDeriv_const (T : TimeScale) (c t : ℝ) : T.deltaDeriv (fun _ ↦ c) t = 0 := by
  by_cases ht : t ∈ T.kappa
  · exact (hasDeltaDerivAt_const T c t).deltaDeriv_eq ht
  · exact deltaDeriv_eq_zero_of_notMem_kappa ht

/-- The identity function `x ↦ x` has delta derivative `1` at every point. -/
theorem hasDeltaDerivAt_id (T : TimeScale) (t : ℝ) : T.HasDeltaDerivAt (fun x ↦ x) 1 t :=
  fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simp only [one_mul, sub_self, abs_zero]; positivity⟩

/-- At `t ∈ T.kappa`, the delta derivative of `x ↦ x` equals `1`. -/
theorem deltaDeriv_id {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun x ↦ x) t = 1 := (hasDeltaDerivAt_id T t).deltaDeriv_eq ht

/-- Sum rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.add {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun x ↦ f x + g x) (f' + g') t := by
  intro ε hε
  rcases hf (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hb₁⟩
  rcases hg (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hb₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hd ↦ ?_⟩
  have e₁ := hb₁ s hs (hd.trans_le (min_le_left _ _))
  have e₂ := hb₂ s hs (hd.trans_le (min_le_right _ _))
  have hid : ((f (T.sigma t) + g (T.sigma t)) - (f s + g s)) - (f' + g') * (T.sigma t - s) =
      ((f (T.sigma t) - f s) - f' * (T.sigma t - s)) +
      ((g (T.sigma t) - g s) - g' * (T.sigma t - s)) := by ring
  exact hid ▸ (abs_add_le _ _).trans (by linarith)

/-- Sum rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_add {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.deltaDeriv (fun x ↦ f x + g x) t = T.deltaDeriv f t + T.deltaDeriv g t :=
  ((hf.hasDeltaDerivAt ht).add (hg.hasDeltaDerivAt ht)).deltaDeriv_eq ht

/-- Negation rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.neg {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) : T.HasDeltaDerivAt (fun x ↦ -f x) (-f') t := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun s hs hd ↦ ?_⟩
  have hid : (-f (T.sigma t) - -f s) - -f' * (T.sigma t - s) =
      -((f (T.sigma t) - f s) - f' * (T.sigma t - s)) := by ring
  rw [hid, abs_neg]; exact hb s hs hd

/-- Negation commutes with `deltaDeriv` unconditionally. -/
theorem deltaDeriv_neg (T : TimeScale) (f : ℝ → ℝ) (t : ℝ) :
    T.deltaDeriv (fun x ↦ -f x) t = -T.deltaDeriv f t := by
  by_cases ht : t ∈ T.kappa
  · by_cases hf : T.DeltaDifferentiableAt f t
    · exact (hf.hasDeltaDerivAt ht).neg.deltaDeriv_eq ht
    · have hnf : ¬ T.DeltaDifferentiableAt (fun x ↦ -f x) t := fun ⟨f', hf'⟩ ↦
        hf ⟨-f', by simpa using hf'.neg⟩
      rw [deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hf,
        deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hnf, neg_zero]
  · rw [deltaDeriv_eq_zero_of_notMem_kappa ht, deltaDeriv_eq_zero_of_notMem_kappa ht, neg_zero]

/-- Difference rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.sub {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun x ↦ f x - g x) (f' - g') t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Difference rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_sub {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.deltaDeriv (fun x ↦ f x - g x) t = T.deltaDeriv f t - T.deltaDeriv g t :=
  ((hf.hasDeltaDerivAt ht).sub (hg.hasDeltaDerivAt ht)).deltaDeriv_eq ht

/-- Left scalar multiplication rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.const_mul {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ} (c : ℝ)
    (hf : T.HasDeltaDerivAt f f' t) :
    T.HasDeltaDerivAt (fun x ↦ c * f x) (c * f') t := by
  by_cases hc : c = 0
  · subst hc; simpa using hasDeltaDerivAt_const T 0 t
  · intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    rcases hf (ε / |c|) (div_pos hε hc_pos) with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun s hs hd ↦ ?_⟩
    have hid : (c * f (T.sigma t) - c * f s) - c * f' * (T.sigma t - s) =
        c * ((f (T.sigma t) - f s) - f' * (T.sigma t - s)) := by ring
    rw [hid, abs_mul]
    have := mul_le_mul_of_nonneg_left (hb s hs hd) hc_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne'] at this

/-- Left scalar multiplication commutes with `deltaDeriv` unconditionally. -/
theorem deltaDeriv_const_mul (T : TimeScale) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    T.deltaDeriv (fun x ↦ c * f x) t = c * T.deltaDeriv f t := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases ht : t ∈ T.kappa
    · by_cases hf : T.DeltaDifferentiableAt f t
      · exact ((hf.hasDeltaDerivAt ht).const_mul c).deltaDeriv_eq ht
      · have hcf : ¬ T.DeltaDifferentiableAt (fun x ↦ c * f x) t := fun ⟨f', hf'⟩ ↦
          hf ⟨c⁻¹ * f', by simpa [inv_mul_cancel_left₀ hc] using hf'.const_mul c⁻¹⟩
        rw [deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hf,
          deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hcf, mul_zero]
    · rw [deltaDeriv_eq_zero_of_notMem_kappa ht, deltaDeriv_eq_zero_of_notMem_kappa ht, mul_zero]

/-- Right scalar multiplication rule for `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.mul_const {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (c : ℝ) :
    T.HasDeltaDerivAt (fun x ↦ f x * c) (f' * c) t := by
  simpa only [mul_comm] using hf.const_mul c

/-- Right scalar multiplication commutes with `deltaDeriv` unconditionally. -/
theorem deltaDeriv_mul_const (T : TimeScale) (f : ℝ → ℝ) (c : ℝ) (t : ℝ) :
    T.deltaDeriv (fun x ↦ f x * c) t = T.deltaDeriv f t * c := by
  simpa only [mul_comm] using deltaDeriv_const_mul T c f t

/-- First Hilger product rule: `(f * g)^Δ(t) = f' * g(t) + f(σ(t)) * g'`. -/
theorem HasDeltaDerivAt.mul {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun x ↦ f x * g x) (f' * g t + f (T.sigma t) * g') t := by
  by_cases ht : t ∈ T
  · rcases lt_or_eq_of_le (T.le_sigma t) with hlt | heq
    · have hμ : T.mu t ≠ 0 := (mu_pos_iff.mpr hlt).ne'
      have hd : T.HasDeltaDerivAt (fun x ↦ f x * g x)
          ((f (T.sigma t) * g (T.sigma t) - f t * g t) / T.mu t) t :=
        hasDeltaDerivAt_of_isRightScattered hlt (hf.continuousWithinAt.mul hg.continuousWithinAt)
      have hval : (f (T.sigma t) * g (T.sigma t) - f t * g t) / T.mu t =
          f' * g t + f (T.sigma t) * g' := by
        rw [hf.sigma_apply ht, hg.sigma_apply ht]; field_simp; ring
      rwa [hval] at hd
    · have hsig : T.sigma t = t := heq.symm
      rw [hasDeltaDerivAt_iff_hasDerivWithinAt hsig, hsig]
      exact ((hasDeltaDerivAt_iff_hasDerivWithinAt hsig).mp hf).mul
        ((hasDeltaDerivAt_iff_hasDerivWithinAt hsig).mp hg)
  · exact hasDeltaDerivAt_of_notMem ht _ _

/-- Second Hilger product rule: `(f * g)^Δ(t) = f(t) * g' + f' * g(σ(t))`. -/
theorem HasDeltaDerivAt.mul' {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun x ↦ f x * g x) (f t * g' + f' * g (T.sigma t)) t := by
  have h := hg.mul hf
  have hfn : (fun x ↦ g x * f x) = (fun x ↦ f x * g x) := funext fun x ↦ mul_comm (g x) (f x)
  have hval : g' * f t + g (T.sigma t) * f' = f t * g' + f' * g (T.sigma t) := by ring
  rwa [hfn, hval] at h

/-- First product rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_mul {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.deltaDeriv (fun x ↦ f x * g x) t =
      T.deltaDeriv f t * g t + f (T.sigma t) * T.deltaDeriv g t :=
  ((hf.hasDeltaDerivAt ht).mul (hg.hasDeltaDerivAt ht)).deltaDeriv_eq ht

/-- Second product rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_mul' {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.deltaDeriv (fun x ↦ f x * g x) t =
      f t * T.deltaDeriv g t + T.deltaDeriv f t * g (T.sigma t) :=
  ((hf.hasDeltaDerivAt ht).mul' (hg.hasDeltaDerivAt ht)).deltaDeriv_eq ht

/-- Reciprocal rule for `HasDeltaDerivAt`: when `g t ≠ 0` and `g (T.sigma t) ≠ 0`,
`(g⁻¹)^Δ(t) = -g' / (g(t) * g(σ(t)))`. -/
theorem HasDeltaDerivAt.inv {T : TimeScale} {g : ℝ → ℝ} {g' t : ℝ}
    (hg : T.HasDeltaDerivAt g g' t) (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.HasDeltaDerivAt (fun x ↦ (g x)⁻¹) (-g' / (g t * g (T.sigma t))) t := by
  by_cases ht : t ∈ T
  · rcases lt_or_eq_of_le (T.le_sigma t) with hlt | heq
    · have hμ : T.mu t ≠ 0 := (mu_pos_iff.mpr hlt).ne'
      have hd : T.HasDeltaDerivAt (fun x ↦ (g x)⁻¹)
          (((g (T.sigma t))⁻¹ - (g t)⁻¹) / T.mu t) t :=
        hasDeltaDerivAt_of_isRightScattered hlt (hg.continuousWithinAt.inv₀ hgt)
      have hval : ((g (T.sigma t))⁻¹ - (g t)⁻¹) / T.mu t = -g' / (g t * g (T.sigma t)) := by
        have hj := hg.sigma_apply ht
        field_simp
        linarith
      rwa [hval] at hd
    · have hsig : T.sigma t = t := heq.symm
      rw [hasDeltaDerivAt_iff_hasDerivWithinAt hsig, hsig, ← sq]
      exact ((hasDeltaDerivAt_iff_hasDerivWithinAt hsig).mp hg).inv hgt
  · exact hasDeltaDerivAt_of_notMem ht _ _

/-- Reciprocal rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_inv {T : TimeScale} {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hg : T.DeltaDifferentiableAt g t) (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.deltaDeriv (fun x ↦ (g x)⁻¹) t = -T.deltaDeriv g t / (g t * g (T.sigma t)) :=
  ((hg.hasDeltaDerivAt ht).inv hgt hgσ).deltaDeriv_eq ht

/-- Quotient rule for `HasDeltaDerivAt`: when `g t ≠ 0` and `g (T.sigma t) ≠ 0`,
`(f / g)^Δ(t) = (f' * g(t) - f(t) * g') / (g(t) * g(σ(t)))`. -/
theorem HasDeltaDerivAt.div {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t)
    (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.HasDeltaDerivAt (fun x ↦ f x / g x) ((f' * g t - f t * g') / (g t * g (T.sigma t))) t := by
  have h := hf.mul' (hg.inv hgt hgσ)
  have hfn : (fun x ↦ f x * (g x)⁻¹) = (fun x ↦ f x / g x) :=
    funext fun x ↦ (div_eq_mul_inv (f x) (g x)).symm
  have hval : f t * (-g' / (g t * g (T.sigma t))) + f' * (g (T.sigma t))⁻¹ =
      (f' * g t - f t * g') / (g t * g (T.sigma t)) := by field_simp; ring
  rwa [hfn, hval] at h

/-- Quotient rule for `deltaDeriv` at `t ∈ T.kappa`. -/
theorem deltaDeriv_div {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t)
    (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.deltaDeriv (fun x ↦ f x / g x) t =
      (T.deltaDeriv f t * g t - f t * T.deltaDeriv g t) / (g t * g (T.sigma t)) :=
  ((hf.hasDeltaDerivAt ht).div (hg.hasDeltaDerivAt ht) hgt hgσ).deltaDeriv_eq ht

/-! #### Specializations to `ℝ`, `hℤ`, and `ℤ` -/

/-- On `TimeScale.real`, `HasDeltaDerivAt` coincides with the classical real derivative
`HasDerivAt`. -/
theorem hasDeltaDerivAt_real_iff {f : ℝ → ℝ} {f' t : ℝ} :
    real.HasDeltaDerivAt f f' t ↔ HasDerivAt f f' t :=
  (hasDeltaDerivAt_iff_hasDerivWithinAt (sigma_real t)).trans hasDerivWithinAt_univ

@[simp] theorem deltaDeriv_real (f : ℝ → ℝ) : real.deltaDeriv f = deriv f := by
  ext t
  have ht : t ∈ real.kappa := by simp
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hasDeltaDerivAt_real_iff.mpr hf.hasDerivAt).deltaDeriv_eq ht
  · have hnf : ¬ real.DeltaDifferentiableAt f t := fun ⟨_, hf'⟩ ↦
      hf (hasDeltaDerivAt_real_iff.mp hf').differentiableAt
    rw [deltaDeriv_eq_zero_of_not_deltaDifferentiableAt hnf, deriv_zero_of_not_differentiableAt hf]

/-- Pointwise evaluation of `real.deltaDeriv f` as `deriv f`. -/
theorem deltaDeriv_real_apply (f : ℝ → ℝ) (t : ℝ) : real.deltaDeriv f t = deriv f t :=
  congrFun (deltaDeriv_real f) t

/-- On `TimeScale.real`, the second delta derivative `real.deltaDeriv2 f` coincides with
`deriv (deriv f)`. -/
theorem deltaDeriv2_real (f : ℝ → ℝ) (t : ℝ) :
    real.deltaDeriv2 f t = deriv (deriv f) t := by
  rw [congrFun (deltaDeriv2_eq_of_kappa_eq_self kappa_real f) t, deltaDeriv_real, deltaDeriv_real]

/-- On the uniform grid `step h hh` (`h > 0`), every function `f : ℝ → ℝ` has delta derivative
`(f(t + h) - f(t)) / h` at every grid point `t ∈ step h hh`. -/
theorem hasDeltaDerivAt_step {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ step h hh) :
    (step h hh).HasDeltaDerivAt f ((f (t + h) - f t) / h) t := by
  have hc : ContinuousWithinAt f (step h hh : Set ℝ) t :=
    Metric.continuousWithinAt_iff.mpr fun _ hε ↦ ⟨h, hh, fun s hs hd ↦ by
      rw [Real.dist_eq] at hd; rw [step_eq_of_abs_sub_lt hh hs ht hd, dist_self]; exact hε⟩
  have hd := hasDeltaDerivAt_of_isRightScattered (isRightScattered_step hh ht) hc
  rwa [sigma_step hh ht, mu_step hh ht] at hd

/-- On `step h hh` (`h > 0`), `(step h hh).deltaDeriv f t = (f(t + h) - f(t)) / h` at every grid
point `t ∈ step h hh`. -/
theorem deltaDeriv_step {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ step h hh) :
    (step h hh).deltaDeriv f t = (f (t + h) - f t) / h := by
  have hκ : t ∈ (step h hh).kappa := by rwa [kappa_step]
  exact (hasDeltaDerivAt_step hh f ht).deltaDeriv_eq hκ

/-- On `TimeScale.int`, every function `f : ℝ → ℝ` has delta derivative equal to the forward
difference `f(t + 1) - f(t)` at every integer point `t ∈ int`. -/
theorem hasDeltaDerivAt_int (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ int) :
    int.HasDeltaDerivAt f (f (t + 1) - f t) t := by
  simpa using hasDeltaDerivAt_step zero_lt_one f ht

/-- On `TimeScale.int`, `int.deltaDeriv f t = f(t + 1) - f(t)` at every integer point `t ∈ int`. -/
theorem deltaDeriv_int (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ int) :
    int.deltaDeriv f t = f (t + 1) - f t := by
  simpa using deltaDeriv_step zero_lt_one f ht

/-- If `f₁` and `f₂` agree everywhere on `T`, `T.HasDeltaDerivAt f₁ f' t` at `t ∈ T` transfers to
`f₂`. -/
theorem HasDeltaDerivAt.congr_of_eqOn {T : TimeScale} {f₁ f₂ : ℝ → ℝ} {f' t : ℝ}
    (hf : T.HasDeltaDerivAt f₁ f' t) (h : Set.EqOn f₁ f₂ (T : Set ℝ)) (ht : t ∈ T) :
    T.HasDeltaDerivAt f₂ f' t :=
  hf.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hs ↦ h hs) (h (T.sigma_mem ht))

/-- Constant functions are delta-differentiable everywhere. -/
theorem deltaDifferentiableAt_const (T : TimeScale) (c t : ℝ) :
    T.DeltaDifferentiableAt (fun _ ↦ c) t := ⟨0, hasDeltaDerivAt_const T c t⟩
/-- The identity function is delta-differentiable everywhere. -/
theorem deltaDifferentiableAt_id (T : TimeScale) (t : ℝ) :
    T.DeltaDifferentiableAt (fun x ↦ x) t := ⟨1, hasDeltaDerivAt_id T t⟩
/-- `DeltaDifferentiableAt` is closed under addition. -/
theorem DeltaDifferentiableAt.add {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.DeltaDifferentiableAt (fun x ↦ f x + g x) t :=
  let ⟨f', hf'⟩ := hf; let ⟨g', hg'⟩ := hg; ⟨f' + g', hf'.add hg'⟩
/-- `DeltaDifferentiableAt` is closed under negation. -/
theorem DeltaDifferentiableAt.neg {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) : T.DeltaDifferentiableAt (fun x ↦ -f x) t :=
  let ⟨f', hf'⟩ := hf; ⟨-f', hf'.neg⟩
/-- `DeltaDifferentiableAt` is closed under subtraction. -/
theorem DeltaDifferentiableAt.sub {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.DeltaDifferentiableAt (fun x ↦ f x - g x) t :=
  let ⟨f', hf'⟩ := hf; let ⟨g', hg'⟩ := hg; ⟨f' - g', hf'.sub hg'⟩
/-- `DeltaDifferentiableAt` is closed under left scalar multiplication. -/
theorem DeltaDifferentiableAt.const_mul {T : TimeScale} {f : ℝ → ℝ} {t : ℝ} (c : ℝ)
    (hf : T.DeltaDifferentiableAt f t) : T.DeltaDifferentiableAt (fun x ↦ c * f x) t :=
  let ⟨f', hf'⟩ := hf; ⟨c * f', hf'.const_mul c⟩
/-- `DeltaDifferentiableAt` is closed under right scalar multiplication. -/
theorem DeltaDifferentiableAt.mul_const {T : TimeScale} {f : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (c : ℝ) : T.DeltaDifferentiableAt (fun x ↦ f x * c) t :=
  let ⟨f', hf'⟩ := hf; ⟨f' * c, hf'.mul_const c⟩
/-- `DeltaDifferentiableAt` is closed under multiplication. -/
theorem DeltaDifferentiableAt.mul {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t) :
    T.DeltaDifferentiableAt (fun x ↦ f x * g x) t :=
  let ⟨_, hf'⟩ := hf; let ⟨_, hg'⟩ := hg; ⟨_, hf'.mul hg'⟩
/-- `DeltaDifferentiableAt` is closed under reciprocals when `g t ≠ 0` and `g (T.sigma t) ≠ 0`. -/
theorem DeltaDifferentiableAt.inv {T : TimeScale} {g : ℝ → ℝ} {t : ℝ}
    (hg : T.DeltaDifferentiableAt g t) (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.DeltaDifferentiableAt (fun x ↦ (g x)⁻¹) t :=
  let ⟨_, hg'⟩ := hg; ⟨_, hg'.inv hgt hgσ⟩
/-- `DeltaDifferentiableAt` is closed under division when `g t ≠ 0` and `g (T.sigma t) ≠ 0`. -/
theorem DeltaDifferentiableAt.div {T : TimeScale} {f g : ℝ → ℝ} {t : ℝ}
    (hf : T.DeltaDifferentiableAt f t) (hg : T.DeltaDifferentiableAt g t)
    (hgt : g t ≠ 0) (hgσ : g (T.sigma t) ≠ 0) :
    T.DeltaDifferentiableAt (fun x ↦ f x / g x) t :=
  let ⟨_, hf'⟩ := hf; let ⟨_, hg'⟩ := hg; ⟨_, hf'.div hg' hgt hgσ⟩
/-- On `TimeScale.real`, `DeltaDifferentiableAt` coincides with `DifferentiableAt ℝ`. -/
theorem deltaDifferentiableAt_real_iff {f : ℝ → ℝ} {t : ℝ} :
    real.DeltaDifferentiableAt f t ↔ DifferentiableAt ℝ f t :=
  ⟨fun ⟨_, hf⟩ ↦ (hasDeltaDerivAt_real_iff.mp hf).differentiableAt,
   fun hf ↦ ⟨deriv f t, hasDeltaDerivAt_real_iff.mpr hf.hasDerivAt⟩⟩
/-- Every function `f : ℝ → ℝ` is delta-differentiable at every point of `step h hh`. -/
theorem deltaDifferentiableAt_step {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ step h hh) : (step h hh).DeltaDifferentiableAt f t :=
  ⟨_, hasDeltaDerivAt_step hh f ht⟩
/-- Every function `f : ℝ → ℝ` is delta-differentiable at every point of `TimeScale.int`. -/
theorem deltaDifferentiableAt_int (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ int) :
    int.DeltaDifferentiableAt f t :=
  ⟨_, hasDeltaDerivAt_int f ht⟩

end TimeScale

end PaperLib.Analysis
