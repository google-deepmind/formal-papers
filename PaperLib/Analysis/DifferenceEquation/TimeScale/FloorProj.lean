module

public import PaperLib.Analysis.DifferenceEquation.TimeScale.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Left-Endpoint Floor Projection, Step Extensions, and Mean Value Inequalities

This module constructs the left-endpoint floor projection `s_𝕋 : ℝ → ℝ` onto an arbitrary time
scale `𝕋`, the associated càdlàg step extension `f̃(x) = f(s_𝕋(x))` used to reduce Hilger's definite
delta integral to the Lebesgue integral on half-open real intervals `[a, b)`, and the differential
mean value inequalities on `[a, b]_𝕋`.

## Main definitions and results

* `PaperLib.Analysis.TimeScale.floorProj`: the left-endpoint floor projection `s_𝕋(x) = sup(𝕋 ∩ (-∞,
  x])` (defaulting to `sInf 𝕋` when `𝕋 ∩ (-∞, x]` is empty), together with unconditional membership
  in `𝕋`, monotonicity, gap constancy on `[t, σ(t))`, subinterval invariance, and specializations to
  `ℝ`, `hℤ`, and `ℤ`.
* `PaperLib.Analysis.TimeScale.stepExt`: the càdlàg step extension `f̃(x) = f(s_𝕋(x))` with
  pointwise algebraic rules and agreement on `[t, σ(t))`.
* `PaperLib.Analysis.TimeScale.countable_isRightScattered`,
  `PaperLib.Analysis.TimeScale.countable_isLeftScattered`: countability of the sets of
  right-scattered and left-scattered points of any time scale `𝕋`.
* `PaperLib.Analysis.TimeScale.continuousAt_floorProj_of_isLeftDense`,
  `PaperLib.Analysis.TimeScale.continuousAt_stepExt_of_not_scattered`,
  `PaperLib.Analysis.TimeScale.aestronglyMeasurable_stepExt`,
  `PaperLib.Analysis.TimeScale.integrableOn_stepExt`: continuity of `f̃` away from scattered points
  of `𝕋` and Lebesgue integrability of `f̃` on `[a, b)` for bounded functions continuous at points
  with `σ(t) = t`.
* `PaperLib.Analysis.TimeScale.sub_le_mul_sub_of_deltaDeriv_le`,
  `PaperLib.Analysis.TimeScale.mul_sub_le_sub_of_le_deltaDeriv`,
  `PaperLib.Analysis.TimeScale.abs_sub_le_mul_sub_of_abs_deltaDeriv_le`,
  `PaperLib.Analysis.TimeScale.monotoneOn_icc_of_deltaDeriv_nonneg`,
  `PaperLib.Analysis.TimeScale.eqOn_icc_of_deltaDeriv_eq_zero`,
  `PaperLib.Analysis.TimeScale.eqOn_icc_of_deltaDeriv_eq`: upper, lower, and absolute differential
  mean value inequalities, monotonicity criteria, and constancy/uniqueness of antiderivatives on
  `[a, b]_𝕋`.

## References

* A. Cabada and D. R. Vivero, *Expression of the Lebesgue Δ-integral on time scales as a usual
  Lebesgue integral; application to the calculus of Δ-antiderivatives*, Math. Comput. Modelling
  **43** (2006), 194–207, `doi:10.1016/j.mcm.2005.09.028`.
* G. Sh. Guseinov, *Integration on time scales*, J. Math. Anal. Appl. **285** (2003), 107–127,
  `doi:10.1016/S0022-247X(03)00361-5`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PaperLib.Analysis.TimeScale

/-! ### 1. Left-endpoint floor projection and càdlàg step extension -/

/-- The left-endpoint floor projection `s_𝕋(x) = sup(𝕋 ∩ (-∞, x])` when `𝕋 ∩ (-∞, x]` is
nonempty, defaulting to `sInf 𝕋` when `x` lies strictly below all of `𝕋`. -/
@[expose] noncomputable def floorProj (T : TimeScale) (x : ℝ) : ℝ := by
  classical
  exact if ((T : Set ℝ) ∩ Set.Iic x).Nonempty then sSup ((T : Set ℝ) ∩ Set.Iic x)
    else sInf (T : Set ℝ)

/-- Explicit unfolding of `TimeScale.floorProj`. -/
theorem floorProj_def (T : TimeScale) (x : ℝ) : T.floorProj x = by
    classical
    exact if ((T : Set ℝ) ∩ Set.Iic x).Nonempty then sSup ((T : Set ℝ) ∩ Set.Iic x)
      else sInf (T : Set ℝ) := rfl

private lemma bddAbove_inter_Iic (T : TimeScale) (x : ℝ) : BddAbove ((T : Set ℝ) ∩ Set.Iic x) :=
  ⟨x, fun _ hs ↦ hs.2⟩

private lemma bddBelow_of_not_nonempty_Iic {T : TimeScale} {x : ℝ}
    (h : ¬ ((T : Set ℝ) ∩ Set.Iic x).Nonempty) : BddBelow (T : Set ℝ) :=
  ⟨x, fun t ht ↦ le_of_lt (not_le.mp fun htx ↦ h ⟨t, ht, htx⟩)⟩

/-- When `𝕋 ∩ (-∞, x]` is nonempty, `T.floorProj x` equals `sSup (𝕋 ∩ (-∞, x])`. -/
theorem floorProj_eq_sSup {T : TimeScale} {x : ℝ} (h : ((T : Set ℝ) ∩ Set.Iic x).Nonempty) :
    T.floorProj x = sSup ((T : Set ℝ) ∩ Set.Iic x) := by
  simp [floorProj_def, h]

/-- When `𝕋 ∩ (-∞, x]` is empty, `T.floorProj x` equals `sInf 𝕋`. -/
theorem floorProj_eq_sInf {T : TimeScale} {x : ℝ} (h : ¬ ((T : Set ℝ) ∩ Set.Iic x).Nonempty) :
    T.floorProj x = sInf (T : Set ℝ) := by
  simp [floorProj_def, h]

/-- The floor projection `T.floorProj x` belongs to `T` for every `x : ℝ`. -/
theorem floorProj_mem (T : TimeScale) (x : ℝ) : T.floorProj x ∈ T := by
  by_cases h : ((T : Set ℝ) ∩ Set.Iic x).Nonempty
  · rw [floorProj_eq_sSup h]
    have hm := closure_mono inter_subset_left (csSup_mem_closure h (bddAbove_inter_Iic T x))
    rwa [T.isClosed.closure_eq] at hm
  · rw [floorProj_eq_sInf h]
    have hm := csInf_mem_closure T.nonempty (bddBelow_of_not_nonempty_Iic h)
    rwa [T.isClosed.closure_eq] at hm

/-- Whenever `𝕋 ∩ (-∞, x]` is nonempty, `T.floorProj x ≤ x`. -/
theorem floorProj_le_of_nonempty {T : TimeScale} {x : ℝ}
    (h : ((T : Set ℝ) ∩ Set.Iic x).Nonempty) : T.floorProj x ≤ x := by
  rw [floorProj_eq_sSup h]
  exact csSup_le h fun _ hs ↦ hs.2

/-- If `a ∈ T` satisfies `a ≤ x`, then `T.floorProj x ≤ x`. -/
theorem floorProj_le_of_le {T : TimeScale} {a x : ℝ} (ha : a ∈ T) (hax : a ≤ x) :
    T.floorProj x ≤ x :=
  floorProj_le_of_nonempty ⟨a, ha, hax⟩

/-- Every point `t ∈ T` with `t ≤ x` is bounded above by `T.floorProj x`. -/
theorem le_floorProj_of_mem {T : TimeScale} {t x : ℝ} (ht : t ∈ T) (htx : t ≤ x) :
    t ≤ T.floorProj x := by
  rw [floorProj_eq_sSup ⟨t, ht, htx⟩]
  exact le_csSup (bddAbove_inter_Iic T x) ⟨ht, htx⟩

/-- The floor projection fixes every element of `T`. -/
@[simp, grind =] theorem floorProj_of_mem {T : TimeScale} {t : ℝ} (ht : t ∈ T) :
    T.floorProj t = t :=
  le_antisymm (floorProj_le_of_le ht le_rfl) (le_floorProj_of_mem ht le_rfl)

/-- `T.floorProj` is idempotent on `ℝ`. -/
theorem floorProj_idem (T : TimeScale) (x : ℝ) : T.floorProj (T.floorProj x) = T.floorProj x :=
  floorProj_of_mem (T.floorProj_mem x)

/-- The floor projection `T.floorProj` is monotone on `ℝ`. -/
theorem floorProj_mono (T : TimeScale) : Monotone T.floorProj := fun x y hxy ↦ by
  by_cases hx : ((T : Set ℝ) ∩ Set.Iic x).Nonempty
  · exact le_floorProj_of_mem (T.floorProj_mem x) ((floorProj_le_of_nonempty hx).trans hxy)
  · rw [floorProj_eq_sInf hx]
    exact csInf_le (bddBelow_of_not_nonempty_Iic hx) (T.floorProj_mem y)

/-- Order characterization of `T.floorProj x = t` when `𝕋 ∩ (-∞, x]` is nonempty. -/
theorem floorProj_eq_iff {T : TimeScale} {t x : ℝ}
    (hne : ((T : Set ℝ) ∩ Set.Iic x).Nonempty) :
    T.floorProj x = t ↔ t ∈ T ∧ t ≤ x ∧ ∀ s ∈ T, s ≤ x → s ≤ t := by
  constructor
  · rintro rfl
    exact ⟨T.floorProj_mem x, floorProj_le_of_nonempty hne,
      fun _ hs hsx ↦ le_floorProj_of_mem hs hsx⟩
  · rintro ⟨ht, htx, hmax⟩
    exact le_antisymm (hmax _ (T.floorProj_mem x) (floorProj_le_of_nonempty hne))
      (le_floorProj_of_mem ht htx)

/-- On any right-scattered gap `[t, σ(t))` with `t ∈ T`, `T.floorProj` is constant equal to `t`. -/
theorem floorProj_eq_of_mem_Ico_sigma {T : TimeScale} {t x : ℝ} (ht : t ∈ T)
    (hx : x ∈ Set.Ico t (T.sigma t)) : T.floorProj x = t := by
  refine le_antisymm ?_ (le_floorProj_of_mem ht hx.1)
  by_contra! hlt
  exact notMem_Ioo_sigma (T.floorProj_mem x) ⟨hlt, (floorProj_le_of_le ht hx.1).trans_lt hx.2⟩

/-- If `x ∉ T` lies below `b ∈ T` and above some element of `T`, then `x` lies strictly inside the
gap `(T.floorProj x, T.sigma (T.floorProj x))`. -/
theorem lt_sigma_floorProj_of_notMem {T : TimeScale} {b x : ℝ} (hb : b ∈ T) (hxb : x < b)
    (hxT : x ∉ T) (hne : ((T : Set ℝ) ∩ Set.Iic x).Nonempty) :
    x < T.sigma (T.floorProj x) := by
  set t := T.floorProj x
  have ht : t ∈ T := T.floorProj_mem x
  have htx : t < x := lt_of_le_of_ne (floorProj_le_of_nonempty hne) fun heq ↦ hxT (heq ▸ ht)
  by_contra! hσx
  rcases lt_or_eq_of_le (T.le_sigma t) with hlt | heq
  · exact hlt.not_ge (le_floorProj_of_mem (T.sigma_mem ht) hσx)
  · have hrd : T.IsRightDense t := ⟨ht, ⟨b, hb, htx.trans hxb⟩, heq.symm⟩
    rcases (isRightDense_iff_forall_pos.mp hrd).2 (x - t) (sub_pos.mpr htx) with ⟨s, hsT, hts, hsx⟩
    exact hts.not_ge (le_floorProj_of_mem hsT (by linarith))

/-- For `a ∈ T` and `x ∈ [a, b)`, `T.floorProj x` belongs to `T.ico a b`. -/
theorem floorProj_mem_ico {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hx : x ∈ Set.Ico a b) :
    T.floorProj x ∈ T.ico a b :=
  mem_ico_iff.mpr ⟨T.floorProj_mem x, le_floorProj_of_mem ha hx.1,
    (floorProj_le_of_le ha hx.1).trans_lt hx.2⟩

/-- For `a ∈ T` and `x ∈ [a, b]`, `T.floorProj x` belongs to `T.icc a b`. -/
theorem floorProj_mem_icc {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hx : x ∈ Set.Icc a b) :
    T.floorProj x ∈ T.icc a b :=
  mem_icc_iff.mpr ⟨T.floorProj_mem x, le_floorProj_of_mem ha hx.1,
    (floorProj_le_of_le ha hx.1).trans hx.2⟩

/-- On `[a, b]`, the floor projection of the compact subinterval time scale `[a, b]_𝕋` agrees with
`T.floorProj`. -/
theorem floorProj_subinterval_eq_of_mem_Icc {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    (T.subinterval a b ha hb hab).floorProj x = T.floorProj x := by
  let S := T.subinterval a b ha hb hab
  have haS : a ∈ S := mem_subinterval_iff.mpr ⟨ha, le_rfl, hab⟩
  have ht_icc : T.floorProj x ∈ T.icc a b := floorProj_mem_icc ha hx
  have htS : T.floorProj x ∈ S := mem_subinterval_iff.mpr (mem_icc_iff.mp ht_icc)
  have hS_mem : S.floorProj x ∈ T := (mem_subinterval_iff.mp (S.floorProj_mem x)).1
  exact le_antisymm
    (le_floorProj_of_mem hS_mem (S.floorProj_le_of_le haS hx.1))
    (S.le_floorProj_of_mem htS (floorProj_le_of_le ha hx.1))

/-- On `[a, b)`, the floor projection of `T.subinterval a b ha hb hab` agrees with `T.floorProj`. -/
theorem floorProj_subinterval_eq {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hx : x ∈ Set.Ico a b) :
    (T.subinterval a b ha hb hab).floorProj x = T.floorProj x :=
  floorProj_subinterval_eq_of_mem_Icc ha hb hab (Ico_subset_Icc_self hx)

/-- On the continuous real-line time scale `TimeScale.real`, `floorProj` is the identity. -/
theorem floorProj_real (x : ℝ) : real.floorProj x = x :=
  floorProj_of_mem (mem_real x)

/-- On the uniform grid `step h hh` (`h > 0`), the floor projection equals `⌊x / h⌋ * h`. -/
theorem floorProj_step {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (step h hh).floorProj x = (⌊x / h⌋ : ℝ) * h := by
  have hmem : (⌊x / h⌋ : ℝ) * h ∈ step h hh := mul_mem_step h hh ⌊x / h⌋
  have hle : (⌊x / h⌋ : ℝ) * h ≤ x := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
  have hlt : x < (step h hh).sigma ((⌊x / h⌋ : ℝ) * h) := by
    rw [sigma_step_mul h hh ⌊x / h⌋]
    have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    linarith
  exact floorProj_eq_of_mem_Ico_sigma hmem ⟨hle, hlt⟩

/-- On the integer time scale `TimeScale.int`, the floor projection equals `(⌊x⌋ : ℝ)`. -/
theorem floorProj_int (x : ℝ) : int.floorProj x = (⌊x⌋ : ℝ) := by
  simpa using floorProj_step zero_lt_one x

/-- The càdlàg step extension `f̃(x) = f(s_𝕋(x))` of a function `f : ℝ → ℝ` along a time scale
`T`. -/
@[expose] noncomputable def stepExt (T : TimeScale) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (T.floorProj x)

/-- Explicit unfolding of `TimeScale.stepExt`. -/
theorem stepExt_def (T : TimeScale) (f : ℝ → ℝ) (x : ℝ) : T.stepExt f x = f (T.floorProj x) := rfl

/-- The step extension `T.stepExt f` agrees with `f` at every point `t ∈ T`. -/
@[simp, grind =] theorem stepExt_of_mem {T : TimeScale} {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ T) :
    T.stepExt f t = f t := by
  rw [stepExt_def, floorProj_of_mem ht]

/-- On any gap `[t, σ(t))` with `t ∈ T`, `T.stepExt f` is constant equal to `f t`. -/
theorem stepExt_eq_of_mem_Ico_sigma {T : TimeScale} {f : ℝ → ℝ} {t x : ℝ} (ht : t ∈ T)
    (hx : x ∈ Set.Ico t (T.sigma t)) : T.stepExt f x = f t := by
  rw [stepExt_def, floorProj_eq_of_mem_Ico_sigma ht hx]

/-- Pointwise constant rule for `TimeScale.stepExt`. -/
@[simp] theorem stepExt_const (T : TimeScale) (c x : ℝ) :
    T.stepExt (fun _ ↦ c) x = c := rfl

/-- Pointwise addition rule for `TimeScale.stepExt`. -/
theorem stepExt_add (T : TimeScale) (f g : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ f t + g t) x = T.stepExt f x + T.stepExt g x := rfl

/-- Pointwise subtraction rule for `TimeScale.stepExt`. -/
theorem stepExt_sub (T : TimeScale) (f g : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ f t - g t) x = T.stepExt f x - T.stepExt g x := rfl

/-- Pointwise negation rule for `TimeScale.stepExt`. -/
theorem stepExt_neg (T : TimeScale) (f : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ -f t) x = -T.stepExt f x := rfl

/-- Left scalar multiplication rule for `TimeScale.stepExt`. -/
theorem stepExt_const_mul (T : TimeScale) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ c * f t) x = c * T.stepExt f x := rfl

/-- Right scalar multiplication rule for `TimeScale.stepExt`. -/
theorem stepExt_mul_const (T : TimeScale) (f : ℝ → ℝ) (c : ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ f t * c) x = T.stepExt f x * c := rfl

/-- Pointwise multiplication rule for `TimeScale.stepExt`. -/
theorem stepExt_mul (T : TimeScale) (f g : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ f t * g t) x = T.stepExt f x * T.stepExt g x := rfl

/-- Pointwise absolute value rule for `TimeScale.stepExt`. -/
theorem stepExt_abs (T : TimeScale) (f : ℝ → ℝ) (x : ℝ) :
    T.stepExt (fun t ↦ |f t|) x = |T.stepExt f x| := rfl

/-- If `f` and `g` agree on `T.ico a b` (`a ∈ T`), then their step extensions agree on `[a, b)`. -/
theorem stepExt_eqOn_Ico_of_eqOn_ico {T : TimeScale} {a b : ℝ} (ha : a ∈ T) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (T.ico a b)) : Set.EqOn (T.stepExt f) (T.stepExt g) (Set.Ico a b) :=
  fun _ hx ↦ hfg (floorProj_mem_ico ha hx)

/-- Pointwise monotonicity of `T.stepExt` on `[a, b)` from `f ≤ g` on `T.ico a b` (`a ∈ T`). -/
theorem stepExt_le_of_le_on_ico {T : TimeScale} {a b : ℝ} (ha : a ∈ T) {f g : ℝ → ℝ}
    (hle : ∀ t ∈ T.ico a b, f t ≤ g t) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    T.stepExt f x ≤ T.stepExt g x :=
  hle (T.floorProj x) (floorProj_mem_ico ha hx)

/-- On `[a, b)`, the step extension along `T.subinterval a b ha hb hab` agrees with `T.stepExt`. -/
theorem stepExt_subinterval_eq {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (f : ℝ → ℝ) (hx : x ∈ Set.Ico a b) :
    (T.subinterval a b ha hb hab).stepExt f x = T.stepExt f x := by
  rw [stepExt_def, stepExt_def, floorProj_subinterval_eq ha hb hab hx]

/-- On `TimeScale.real`, `stepExt f` coincides with `f`. -/
@[simp] theorem stepExt_real (f : ℝ → ℝ) : real.stepExt f = f := by
  ext x; exact stepExt_of_mem (mem_real x)

/-- On `step h hh` (`h > 0`), `stepExt f x = f (⌊x / h⌋ * h)`. -/
theorem stepExt_step {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (x : ℝ) :
    (step h hh).stepExt f x = f ((⌊x / h⌋ : ℝ) * h) := by
  rw [stepExt_def, floorProj_step hh x]

/-! ### 2. Countability of scattered points and Lebesgue integrability of `stepExt` -/

/-- Every time scale `T` has at most countably many right-scattered points. -/
theorem countable_isRightScattered (T : TimeScale) :
    {t ∈ (T : Set ℝ) | T.IsRightScattered t}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_Ioo (y := T.sigma) ?_ fun _ ht ↦ ht.2
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (T.sigma_le_of_lt ht₂.1 hlt).not_gt (hz₂.1.trans hz₁.2)
  · exact (T.sigma_le_of_lt ht₁.1 hgt).not_gt (hz₁.1.trans hz₂.2)

/-- Every time scale `T` has at most countably many left-scattered points. -/
theorem countable_isLeftScattered (T : TimeScale) :
    {t ∈ (T : Set ℝ) | T.IsLeftScattered t}.Countable := by
  have hpd : PairwiseDisjoint {t ∈ (T : Set ℝ) | T.IsLeftScattered t}
      (fun t ↦ Set.Ioo (T.rho t) t) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (T.le_rho_of_lt ht₁.1 hlt).not_gt (hz₂.1.trans hz₁.2)
    · exact (T.le_rho_of_lt ht₂.1 hgt).not_gt (hz₁.1.trans hz₂.2)
  exact hpd.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo) fun _ ht ↦ exists_between ht.2

/-- Outside `T`, `T.floorProj` is locally constant (hence continuous) at any point `x` bounded
below by some point of `T` and strictly below some `b ∈ T`. -/
theorem continuousAt_floorProj_of_notMem {T : TimeScale} {b x : ℝ} (hb : b ∈ T) (hxb : x < b)
    (hxT : x ∉ T) (hne : ((T : Set ℝ) ∩ Set.Iic x).Nonempty) :
    ContinuousAt T.floorProj x := by
  set t := T.floorProj x
  have ht : t ∈ T := T.floorProj_mem x
  have htx : t < x := lt_of_le_of_ne (floorProj_le_of_nonempty hne) fun heq ↦ hxT (heq ▸ ht)
  have hxσ : x < T.sigma t := lt_sigma_floorProj_of_notMem hb hxb hxT hne
  have h_ev : T.floorProj =ᶠ[nhds x] fun _ ↦ t :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨htx, hxσ⟩) fun _ hy ↦
      floorProj_eq_of_mem_Ico_sigma ht ⟨hy.1.le, hy.2⟩
  exact continuousAt_const.congr h_ev.symm

/-- At every left-dense point `x` of `T`, `T.floorProj` is continuous at `x`. -/
theorem continuousAt_floorProj_of_isLeftDense {T : TimeScale} {x : ℝ}
    (hld : T.IsLeftDense x) : ContinuousAt T.floorProj x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases (isLeftDense_iff_forall_pos.mp hld).2 ε hε with ⟨s, hsT, hxs, hsx⟩
  refine ⟨min (x - s) ε, lt_min (sub_pos.mpr hsx) hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy
  rw [floorProj_of_mem hld.1, Real.dist_eq, abs_lt]
  have hy_left : |y - x| < x - s := hy.trans_le (min_le_left _ _)
  have hy_right : |y - x| < ε := hy.trans_le (min_le_right _ _)
  have hsy : s ≤ y := by linarith [(abs_lt.mp hy_left).1]
  exact ⟨by linarith [le_floorProj_of_mem hsT hsy],
    by linarith [floorProj_le_of_le hsT hsy, (abs_lt.mp hy_right).2]⟩

/-- At every left-dense point `x` of `T`, `T.floorProj y` tends to `x` within `T` as `y → x`. -/
theorem tendsto_floorProj_nhdsWithin_of_isLeftDense {T : TimeScale} {x : ℝ}
    (hld : T.IsLeftDense x) :
    Filter.Tendsto T.floorProj (nhds x) (nhdsWithin x (T : Set ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall T.floorProj_mem⟩
  simpa only [floorProj_of_mem hld.1] using (continuousAt_floorProj_of_isLeftDense hld).tendsto

/-- At any `x ∈ (a, b) \ T` with `a, b ∈ T`, `T.stepExt f` is locally constant and hence continuous
at `x`. -/
theorem continuousAt_stepExt_of_notMem {T : TimeScale} {a b x : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (f : ℝ → ℝ) (hx : x ∈ Set.Ioo a b) (hxT : x ∉ T) :
    ContinuousAt (T.stepExt f) x := by
  set t := T.floorProj x
  have ht : t ∈ T := T.floorProj_mem x
  have hne : ((T : Set ℝ) ∩ Set.Iic x).Nonempty := ⟨a, ha, hx.1.le⟩
  have htx : t < x := lt_of_le_of_ne (floorProj_le_of_nonempty hne) fun heq ↦ hxT (heq ▸ ht)
  have hxσ : x < T.sigma t := lt_sigma_floorProj_of_notMem hb hx.2 hxT hne
  have h_ev : T.stepExt f =ᶠ[nhds x] fun _ ↦ f t :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨htx, hxσ⟩) fun _ hy ↦
      stepExt_eq_of_mem_Ico_sigma ht ⟨hy.1.le, hy.2⟩
  exact continuousAt_const.congr h_ev.symm

/-- If `f` is continuous within `T` at every `t ∈ T.ico a b` with `T.sigma t = t` (`a, b ∈ T`),
then `T.stepExt f` is continuous at every point `x ∈ (a, b)` outside the right-scattered and
left-scattered points of `T`. -/
theorem continuousAt_stepExt_of_not_scattered {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    {f : ℝ → ℝ} (hcont : ∀ t ∈ T.ico a b, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t)
    {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hx_sc : x ∉ {t ∈ (T : Set ℝ) | T.IsRightScattered t} ∪
      {t ∈ (T : Set ℝ) | T.IsLeftScattered t}) :
    ContinuousAt (T.stepExt f) x := by
  by_cases hxT : x ∈ T
  · have hnrs : ¬ T.IsRightScattered x := fun hrs ↦ hx_sc (Or.inl ⟨hxT, hrs⟩)
    have hnls : ¬ T.IsLeftScattered x := fun hls ↦ hx_sc (Or.inr ⟨hxT, hls⟩)
    have hsig : T.sigma x = x := le_antisymm (not_lt.mp hnrs) (T.le_sigma x)
    have hld : T.IsLeftDense x :=
      (isLeftScattered_or_isLeftDense_of_lt ha hxT hx.1).resolve_left hnls
    have hf_cont : ContinuousWithinAt f (T : Set ℝ) x :=
      hcont x (mem_ico_iff.mpr ⟨hxT, hx.1.le, hx.2⟩) hsig
    change ContinuousAt (f ∘ T.floorProj) x
    rw [ContinuousAt, Function.comp_apply, floorProj_of_mem hxT]
    exact hf_cont.tendsto.comp (tendsto_floorProj_nhdsWithin_of_isLeftDense hld)
  · exact continuousAt_stepExt_of_notMem ha hb f hx hxT

/-- If `f` is continuous within `T` at every `t ∈ T.ico a b` with `T.sigma t = t` (`a, b ∈ T`),
then `T.stepExt f` is almost everywhere strongly measurable on `[a, b)` with respect to Lebesgue
measure. -/
theorem aestronglyMeasurable_stepExt {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    {f : ℝ → ℝ} (hcont : ∀ t ∈ T.ico a b, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t) :
    AEStronglyMeasurable (T.stepExt f) (MeasureTheory.volume.restrict (Set.Ico a b)) := by
  by_cases hab : a < b
  · let D : Set ℝ :=
      {t ∈ (T : Set ℝ) | T.IsRightScattered t} ∪ {t ∈ (T : Set ℝ) | T.IsLeftScattered t}
    have hD_cnt : D.Countable := T.countable_isRightScattered.union T.countable_isLeftScattered
    let S : Set ℝ := Set.Ioo a b \ D
    have hS_meas : MeasurableSet S := measurableSet_Ioo.diff hD_cnt.measurableSet
    have hS_cont : ContinuousOn (T.stepExt f) S := fun x hx ↦
      (continuousAt_stepExt_of_not_scattered ha hb hcont hx.1 hx.2).continuousWithinAt
    have hS_ae : S =ᵐ[MeasureTheory.volume] Set.Ico a b := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub : S \ Set.Ico a b = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ hx.2 (Ioo_subset_Ico_self hx.1.1)
        simp [hsub]
      · have hsub : Set.Ico a b \ S ⊆ insert a D := fun x ⟨hxIco, hxS⟩ ↦ by
          rcases eq_or_lt_of_le hxIco.1 with rfl | hax
          · exact mem_insert a D
          · exact mem_insert_of_mem a (by_contra fun hxD ↦ hxS ⟨⟨hax, hxIco.2⟩, hxD⟩)
        exact ((hD_cnt.insert a).mono hsub).measure_zero MeasureTheory.volume
    rw [← MeasureTheory.Measure.restrict_congr_set hS_ae]
    exact hS_cont.aestronglyMeasurable hS_meas
  · rw [Set.Ico_eq_empty hab, MeasureTheory.Measure.restrict_empty]
    exact aestronglyMeasurable_zero_measure _

/-- If `a, b ∈ T`, `f` is continuous within `T` at every `t ∈ T.ico a b` satisfying `T.sigma t = t`,
and `f` is bounded on `T.ico a b`, then `T.stepExt f` is Lebesgue integrable on `[a, b)`. -/
theorem integrableOn_stepExt {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) {f : ℝ → ℝ}
    (hcont : ∀ t ∈ T.ico a b, T.sigma t = t → ContinuousWithinAt f (T : Set ℝ) t)
    (hbdd : ∃ M, ∀ t ∈ T.ico a b, |f t| ≤ M) :
    MeasureTheory.IntegrableOn (T.stepExt f) (Set.Ico a b) MeasureTheory.volume := by
  rcases hbdd with ⟨M, hM⟩
  refine MeasureTheory.IntegrableOn.of_bound ?_ (aestronglyMeasurable_stepExt ha hb hcont) M ?_
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, stepExt_def]
    exact hM (T.floorProj x) (floorProj_mem_ico ha hx)

/-! ### 3. Differential mean value inequalities -/

/-- Upper differential mean value inequality on a time scale: if `H` is continuous on `[a, b]_𝕋`,
delta-differentiable on `[a, b)_𝕋`, and satisfies `H^Δ(t) ≤ M` for all `t ∈ [a, b)_𝕋` (`a ≤ b` in
`T`), then `H b - H a ≤ M * (b - a)`. -/
theorem sub_le_mul_sub_of_deltaDeriv_le {T : TimeScale} {a b M : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {H : ℝ → ℝ} (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hle : ∀ t ∈ T.ico a b, T.deltaDeriv H t ≤ M) :
    H b - H a ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  suffices hε_bound : ∀ ε > 0, H b - H a ≤ (M + ε) * (b - a) by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    have h1 := hε_bound (η / (2 * (b - a))) (div_pos hη (by linarith))
    have h2 : (M + η / (2 * (b - a))) * (b - a) = M * (b - a) + η / 2 := by field_simp
    linarith
  intro ε hε
  let S : Set ℝ := {t ∈ T.icc a b | ∀ s ∈ T.icc a t, H s - H a ≤ (M + ε) * (s - a)}
  have ha_mem : a ∈ S := ⟨mem_icc_iff.mpr ⟨ha, le_rfl, hab⟩, fun s hs ↦ by
    obtain rfl : s = a := le_antisymm (mem_icc_iff.mp hs).2.2 (mem_icc_iff.mp hs).2.1
    simp⟩
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ (mem_icc_iff.mp ht.1).2.2⟩
  set t₀ := sSup S
  have ht₀_cl : t₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
  have hS_sub : S ⊆ T.icc a b := fun _ ht ↦ ht.1
  have ht₀_icc : t₀ ∈ T.icc a b := by
    have hm := closure_mono hS_sub ht₀_cl
    rwa [(T.isClosed_icc a b).closure_eq] at hm
  obtain ⟨ht₀T, hat₀, ht₀b⟩ := mem_icc_iff.mp ht₀_icc
  have ht₀_mem : t₀ ∈ S := by
    refine ⟨ht₀_icc, fun s hs ↦ ?_⟩
    obtain ⟨hsT, has, hst₀⟩ := mem_icc_iff.mp hs
    rcases lt_or_eq_of_le hst₀ with hlt | rfl
    · rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨t, htS, hst⟩
      exact htS.2 s (mem_icc_iff.mpr ⟨hsT, has, hst.le⟩)
    · let g : ℝ → ℝ := fun u ↦ H u - H a - (M + ε) * (u - a)
      have hg_cont : ContinuousOn g (T.icc a b) :=
        (hcont.sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hne_bot : (nhdsWithin t₀ S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
      have hg_tend : Tendsto g (nhdsWithin t₀ S) (nhds (g t₀)) :=
        (hg_cont t₀ ht₀_icc).mono fun _ ht ↦ ht.1
      have hg_ev : ∀ᶠ u in nhdsWithin t₀ S, g u ≤ 0 :=
        eventually_nhdsWithin_of_forall fun u hu ↦
          sub_nonpos.mpr (hu.2 u (mem_icc_iff.mpr ⟨(mem_icc_iff.mp hu.1).1,
            (mem_icc_iff.mp hu.1).2.1, le_rfl⟩))
      linarith [le_of_tendsto hg_tend hg_ev]
  have ht₀_eq_b : t₀ = b := by
    refine le_antisymm ht₀b ?_
    by_contra! hlt_b
    have ht₀_ico : t₀ ∈ T.ico a b := mem_ico_iff.mpr ⟨ht₀T, hat₀, hlt_b⟩
    have ht₀_κ : t₀ ∈ T.kappa := mem_kappa_of_lt ht₀T hb hlt_b
    have hd_at : T.DeltaDifferentiableAt H t₀ := hdiff t₀ ht₀_ico
    have hle_t₀ : T.deltaDeriv H t₀ ≤ M := hle t₀ ht₀_ico
    have ht₀_val : H t₀ - H a ≤ (M + ε) * (t₀ - a) :=
      ht₀_mem.2 t₀ (mem_icc_iff.mpr ⟨ht₀T, hat₀, le_rfl⟩)
    rcases lt_or_eq_of_le (T.le_sigma t₀) with hrs | heq
    · let u := T.sigma t₀
      have huT : u ∈ T := T.sigma_mem ht₀T
      have hub : u ≤ b := T.sigma_le_of_lt hb hlt_b
      have hu_mem : u ∈ S := by
        refine ⟨mem_icc_iff.mpr ⟨huT, hat₀.trans hrs.le, hub⟩, fun s hs ↦ ?_⟩
        obtain ⟨hsT, has, hsu⟩ := mem_icc_iff.mp hs
        rcases eq_or_lt_of_le hsu with rfl | hsu_lt
        · have hj := hd_at.sigma_apply ht₀T
          have hμ : 0 ≤ T.mu t₀ := T.mu_nonneg t₀
          have hstep : T.mu t₀ * T.deltaDeriv H t₀ ≤ T.mu t₀ * (M + ε) :=
            mul_le_mul_of_nonneg_left (by linarith) hμ
          rw [mu_def] at hj hstep
          linarith
        · have hst₀ : s ≤ t₀ := not_lt.mp fun ht₀s ↦ notMem_Ioo_sigma hsT ⟨ht₀s, hsu_lt⟩
          exact ht₀_mem.2 s (mem_icc_iff.mpr ⟨hsT, has, hst₀⟩)
      exact hrs.not_ge (le_csSup hS_bdd hu_mem)
    · have hsig : T.sigma t₀ = t₀ := heq.symm
      have hrd : T.IsRightDense t₀ := ⟨ht₀T, ⟨b, hb, hlt_b⟩, hsig⟩
      rcases (hasDeltaDerivAt_def T H (T.deltaDeriv H t₀) t₀ ▸ hd_at.hasDeltaDerivAt ht₀_κ) ε hε
        with ⟨δ, hδ, hb_δ⟩
      rcases (isRightDense_iff_forall_pos.mp hrd).2 (min (b - t₀) δ)
        (lt_min (sub_pos.mpr hlt_b) hδ) with ⟨u, huT, ht₀u, hu_min⟩
      have hub : u ≤ b := by linarith [min_le_left (b - t₀) δ]
      have huδ : u < t₀ + δ := by linarith [min_le_right (b - t₀) δ]
      have hu_mem : u ∈ S := by
        refine ⟨mem_icc_iff.mpr ⟨huT, hat₀.trans ht₀u.le, hub⟩, fun s hs ↦ ?_⟩
        obtain ⟨hsT, has, hsu⟩ := mem_icc_iff.mp hs
        rcases le_or_gt s t₀ with hst₀ | ht₀s
        · exact ht₀_mem.2 s (mem_icc_iff.mpr ⟨hsT, has, hst₀⟩)
        · have hsd : |s - t₀| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hest := hb_δ s hsT hsd
          rw [hsig, show |t₀ - s| = s - t₀ by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₀s)]]
            at hest
          have h1 : (H s - H t₀) - T.deltaDeriv H t₀ * (s - t₀) ≤ ε * (s - t₀) := by
            have hid : (H s - H t₀) - T.deltaDeriv H t₀ * (s - t₀) =
                -((H t₀ - H s) - T.deltaDeriv H t₀ * (t₀ - s)) := by ring
            linarith [neg_le_abs ((H t₀ - H s) - T.deltaDeriv H t₀ * (t₀ - s))]
          have h2 : T.deltaDeriv H t₀ * (s - t₀) ≤ M * (s - t₀) :=
            mul_le_mul_of_nonneg_right hle_t₀ (sub_nonneg.mpr ht₀s.le)
          linarith
      exact ht₀u.not_ge (le_csSup hS_bdd hu_mem)
  rw [ht₀_eq_b] at ht₀_mem
  exact ht₀_mem.2 b (mem_icc_iff.mpr ⟨hb, hab, le_rfl⟩)

/-- Lower differential mean value inequality on a time scale: if `H` is continuous on `[a, b]_𝕋`,
delta-differentiable on `[a, b)_𝕋`, and satisfies `m ≤ H^Δ(t)` for all `t ∈ [a, b)_𝕋` (`a ≤ b` in
`T`), then `m * (b - a) ≤ H b - H a`. -/
theorem mul_sub_le_sub_of_le_deltaDeriv {T : TimeScale} {a b m : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {H : ℝ → ℝ} (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hge : ∀ t ∈ T.ico a b, m ≤ T.deltaDeriv H t) :
    m * (b - a) ≤ H b - H a := by
  have hneg := sub_le_mul_sub_of_deltaDeriv_le (H := fun x ↦ -H x) (M := -m) ha hb hab hcont.neg
    (fun t ht ↦ (hdiff t ht).neg) (fun t ht ↦ by rw [deltaDeriv_neg]; linarith [hge t ht])
  linarith

/-- Two-sided differential mean value inequality on a time scale: if `H` is continuous on
`[a, b]_𝕋`, delta-differentiable on `[a, b)_𝕋`, and satisfies `|H^Δ(t)| ≤ M` for all
`t ∈ [a, b)_𝕋` (`a ≤ b` in `T`), then `|H b - H a| ≤ M * (b - a)`. -/
theorem abs_sub_le_mul_sub_of_abs_deltaDeriv_le {T : TimeScale} {a b M : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {H : ℝ → ℝ}
    (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hle : ∀ t ∈ T.ico a b, |T.deltaDeriv H t| ≤ M) :
    |H b - H a| ≤ M * (b - a) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlow := mul_sub_le_sub_of_le_deltaDeriv (m := -M) ha hb hab hcont hdiff
      fun t ht ↦ neg_le_of_abs_le (hle t ht)
    linarith
  · exact sub_le_mul_sub_of_deltaDeriv_le ha hb hab hcont hdiff
      fun t ht ↦ le_of_abs_le (hle t ht)

/-- If `H` is continuous on `[a, b]_𝕋`, delta-differentiable on `[a, b)_𝕋`, and satisfies
`0 ≤ H^Δ(t)` on `[a, b)_𝕋`, then `H` is monotone nondecreasing on `[a, b]_𝕋`. -/
theorem monotoneOn_icc_of_deltaDeriv_nonneg {T : TimeScale} {a b : ℝ} {H : ℝ → ℝ}
    (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hnn : ∀ t ∈ T.ico a b, 0 ≤ T.deltaDeriv H t) :
    MonotoneOn H (T.icc a b) := by
  intro s hs t ht hst
  obtain ⟨hsT, has, _⟩ := mem_icc_iff.mp hs
  obtain ⟨htT, _, htb⟩ := mem_icc_iff.mp ht
  have hsub_icc : T.icc s t ⊆ T.icc a b := fun u hu ↦
    mem_icc_iff.mpr ⟨(mem_icc_iff.mp hu).1, has.trans (mem_icc_iff.mp hu).2.1,
      (mem_icc_iff.mp hu).2.2.trans htb⟩
  have hsub_ico : T.ico s t ⊆ T.ico a b := fun u hu ↦
    mem_ico_iff.mpr ⟨(mem_ico_iff.mp hu).1, has.trans (mem_ico_iff.mp hu).2.1,
      (mem_ico_iff.mp hu).2.2.trans_le htb⟩
  have hle := mul_sub_le_sub_of_le_deltaDeriv hsT htT hst (hcont.mono hsub_icc)
    (fun u hu ↦ hdiff u (hsub_ico hu)) (fun u hu ↦ hnn u (hsub_ico hu))
  linarith

/-- If `H` is continuous on `[a, b]_𝕋`, delta-differentiable on `[a, b)_𝕋`, and satisfies
`H^Δ(t) ≤ 0` on `[a, b)_𝕋`, then `H` is antitone on `[a, b]_𝕋`. -/
theorem antitoneOn_icc_of_deltaDeriv_nonpos {T : TimeScale} {a b : ℝ} {H : ℝ → ℝ}
    (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hnp : ∀ t ∈ T.ico a b, T.deltaDeriv H t ≤ 0) :
    AntitoneOn H (T.icc a b) := by
  intro s hs t ht hst
  have h := monotoneOn_icc_of_deltaDeriv_nonneg (H := fun x ↦ -H x) hcont.neg
    (fun u hu ↦ (hdiff u hu).neg) (fun u hu ↦ by rw [deltaDeriv_neg]; linarith [hnp u hu])
    hs ht hst
  linarith

/-- Zero-derivative constancy on `[a, b]_𝕋`: if `H` is continuous on `[a, b]_𝕋`,
delta-differentiable on `[a, b)_𝕋`, and satisfies `H^Δ(t) = 0` for all `t ∈ [a, b)_𝕋` (`a ≤ b` in
`T`), then `H t = H a` for every `t ∈ [a, b]_𝕋`. -/
theorem eqOn_icc_of_deltaDeriv_eq_zero {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {H : ℝ → ℝ} (hcont : ContinuousOn H (T.icc a b))
    (hdiff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt H t)
    (hzero : ∀ t ∈ T.ico a b, T.deltaDeriv H t = 0) :
    ∀ t ∈ T.icc a b, H t = H a := by
  have hmono : MonotoneOn H (T.icc a b) :=
    monotoneOn_icc_of_deltaDeriv_nonneg hcont hdiff fun t ht ↦ (hzero t ht).symm.le
  have hanti : AntitoneOn H (T.icc a b) :=
    antitoneOn_icc_of_deltaDeriv_nonpos hcont hdiff fun t ht ↦ (hzero t ht).le
  have ha_icc : a ∈ T.icc a b := mem_icc_iff.mpr ⟨ha, le_rfl, hab⟩
  have hb_icc : b ∈ T.icc a b := mem_icc_iff.mpr ⟨hb, hab, le_rfl⟩
  have hba : H b = H a := le_antisymm (hanti ha_icc hb_icc hab) (hmono ha_icc hb_icc hab)
  intro t ht
  exact le_antisymm (hba ▸ hmono ht hb_icc (mem_icc_iff.mp ht).2.2)
    (hmono ha_icc ht (mem_icc_iff.mp ht).2.1)

/-- Uniqueness of delta antiderivatives on `[a, b]_𝕋`: two functions continuous on `[a, b]_𝕋` and
delta-differentiable on `[a, b)_𝕋` with equal delta derivatives on `[a, b)_𝕋` and equal value at
`a` agree everywhere on `[a, b]_𝕋`. -/
theorem eqOn_icc_of_deltaDeriv_eq {T : TimeScale} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF_cont : ContinuousOn F (T.icc a b)) (hG_cont : ContinuousOn G (T.icc a b))
    (hF_diff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt F t)
    (hG_diff : ∀ t ∈ T.ico a b, T.DeltaDifferentiableAt G t)
    (heq : ∀ t ∈ T.ico a b, T.deltaDeriv F t = T.deltaDeriv G t)
    (ha_eq : F a = G a) :
    Set.EqOn F G (T.icc a b) := by
  intro t ht
  have hsub := eqOn_icc_of_deltaDeriv_eq_zero (H := fun x ↦ F x - G x) ha hb hab
    (hF_cont.sub hG_cont)
    (fun u hu ↦ (hF_diff u hu).sub (hG_diff u hu))
    (fun u hu ↦ by
      have hu_κ : u ∈ T.kappa :=
        mem_kappa_of_lt (mem_ico_iff.mp hu).1 hb (mem_ico_iff.mp hu).2.2
      rw [deltaDeriv_sub hu_κ (hF_diff u hu) (hG_diff u hu), heq u hu, sub_self])
    t ht
  linarith

end PaperLib.Analysis.TimeScale
