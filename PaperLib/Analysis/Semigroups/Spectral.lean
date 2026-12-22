module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Data.EReal.Operations

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Growth Abscissa, Uniform Exponential Stability, Spectral Bound, and Feller Renorming

This module develops the extended-real growth abscissa, uniform exponential stability theory,
unbounded real and complex spectral bounds, the fundamental inequality `s(A) ≤ ω₀(S)`, and Feller's
equivalent quasi-contractive renorming for strongly continuous one-parameter semigroups
(`C₀`-semigroups) on normed spaces.

Formulating `StronglyContinuousSemigroup.growthBound` and `spectralBound` / `complexSpectralBound`
in `EReal` avoids `ℝ`'s `sInf = 0` and `sSup = 0` conventions on empty or unbounded sets, ensuring
exact behavior on subsingleton spaces, nilpotent semigroups (`growthBound = ⊥`), and operators with
empty spectrum (`spectralBound = ⊥`).

## Main declarations

* `StronglyContinuousSemigroup.growthBound` — extended-real growth abscissa
  `ω₀(S) = inf {ω ∈ ℝ | ∃ M, S.HasGrowthBound ω M}`, with `growthBound_def`,
  `growthBound_le_of_hasGrowthBound`, `exists_hasGrowthBound_of_growthBound_lt`,
  `growthBound_lt_top`, `growthBound_subsingleton`, `growthBound_id`,
  `ContractionSemigroup.growthBound_nonpos`, `growthBound_ofBounded_le`, `growthBound_expShift`,
  and `growthBound_similar`.
* `StronglyContinuousSemigroup.map_eq_zero_of_le`,
  `StronglyContinuousSemigroup.realOperator_eq_zero_of_le`,
  `StronglyContinuousSemigroup.exists_hasGrowthBound_of_norm_realOperator_le_exp`,
  `growthBound_le_of_norm_realOperator_le_exp`, `growthBound_le_log_norm_div`,
  `growthBound_eq_bot_of_realOperator_eq_zero` — eventual vanishing after a zero operator time,
  global growth bounds, and logarithmic upper bounds from single-time estimates at `t₀ > 0`.
* `StronglyContinuousSemigroup.IsUniformlyExponentiallyStable` — uniform exponential stability
  `∃ ε > 0, ∃ M, S.HasGrowthBound (-ε) M`, with the four-way characterization
  `isUniformlyExponentiallyStable_tfae` and pairwise `iff`s.
* `TauCeti.Semigroups.spectralBound`, `TauCeti.Semigroups.complexSpectralBound` — extended-real
  spectral bounds of real and complex unbounded operators `LinearPMap`, shift laws, and the
  inequalities `StronglyContinuousSemigroup.spectralBound_generator_le_growthBound` and
  `StronglyContinuousSemigroup.complexSpectralBound_complexGenerator_le_growthBound`, with
  stability resolvent corollaries.
* `StronglyContinuousSemigroup.HasGrowthBound.fellerNorm` — Feller's equivalent norm
  `|x|_ω = sup_{t ≥ 0} e^{-ω t} ‖S(t) x‖` (without completeness on `X`), satisfying norm
  equivalence, norm axioms, and exact `(ω, 1)` quasi-contractivity.
* Concrete nontrivial witnesses on `ℝ`: `ofBounded_neg_one_id_isUniformlyExponentiallyStable` and
  `not_id_isUniformlyExponentiallyStable`.
-/

public section

noncomputable section

open scoped NNReal Topology

namespace TauCeti.Semigroups

/-! ### Section 1: Uniform growth bound (growth abscissa) -/

namespace StronglyContinuousSemigroup

section GrowthBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The uniform growth bound (growth abscissa) of a strongly continuous semigroup `S` on `X`,
valued in `EReal`: `ω₀(S) = inf {ω ∈ ℝ | ∃ M, S.HasGrowthBound ω M}`. -/
noncomputable def growthBound (S : StronglyContinuousSemigroup X) : EReal :=
  sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, S.HasGrowthBound ω M})

/-- Unfolding equation for `StronglyContinuousSemigroup.growthBound`. -/
theorem growthBound_def (S : StronglyContinuousSemigroup X) :
    S.growthBound =
      sInf ((fun ω : ℝ ↦ (ω : EReal)) '' {ω : ℝ | ∃ M : ℝ, S.HasGrowthBound ω M}) :=
  (rfl)

/-- Every valid growth exponent `ω` of `S` bounds `S.growthBound` from above. -/
theorem growthBound_le_of_hasGrowthBound {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) : S.growthBound ≤ (ω : EReal) :=
  sInf_le ⟨ω, ⟨M, hb⟩, rfl⟩

/-- Every real number `ω` strictly above `S.growthBound` is a valid growth exponent for `S`. -/
theorem exists_hasGrowthBound_of_growthBound_lt {S : StronglyContinuousSemigroup X} {ω : ℝ}
    (h : S.growthBound < (ω : EReal)) : ∃ M : ℝ, S.HasGrowthBound ω M := by
  obtain ⟨_, ⟨ω', ⟨M, hb⟩, rfl⟩, hy⟩ := sInf_lt_iff.mp h
  exact ⟨M, hb.mono_omega (EReal.coe_lt_coe_iff.mp hy).le⟩

/-- On a complete normed space, the uniform growth bound of any `C₀`-semigroup is `< ⊤`. -/
theorem growthBound_lt_top [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    S.growthBound < ⊤ := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  exact (S.growthBound_le_of_hasGrowthBound hb).trans_lt (EReal.coe_lt_top ω)

/-- On a subsingleton space, every `C₀`-semigroup has uniform growth bound `⊥`. -/
@[simp]
theorem growthBound_subsingleton [Subsingleton X] (S : StronglyContinuousSemigroup X) :
    S.growthBound = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, EReal.eq_bot_iff_forall_lt]
  intro ω
  have hb : S.HasGrowthBound (ω - 1) 1 := hasGrowthBound_of_bound le_rfl fun t _ ↦ by
    rw [Subsingleton.elim (S.realOperator t) 0, norm_zero]
    positivity
  exact (S.growthBound_le_of_hasGrowthBound hb).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))

/-- On a nontrivial normed space, the identity semigroup has uniform growth bound `0`. -/
@[simp]
theorem growthBound_id [Nontrivial X] : (StronglyContinuousSemigroup.id X).growthBound = 0 := by
  refine le_antisymm
    (by simpa only [EReal.coe_zero] using growthBound_le_of_hasGrowthBound (id_hasGrowthBound)) ?_
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  by_contra! hω
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set t : ℝ := (Real.log M + 1) / (-ω)
  have ht_pos : 0 < t := div_pos (by positivity [Real.log_nonneg hb.one_le]) (neg_pos.mpr hω)
  have hid : ‖(StronglyContinuousSemigroup.id X).realOperator t‖ = 1 := by
    rw [← Real.coe_toNNReal t ht_pos.le, realOperator_coe, id_apply, ContinuousLinearMap.norm_id]
  have hbound := hb.bound t ht_pos.le
  have hexp : ω * t = -(Real.log M + 1) := by
    have hne : ω ≠ 0 := hω.ne
    dsimp only [t]
    field_simp
  rw [hid, hexp, Real.exp_neg, Real.exp_add, Real.exp_log hM_pos, mul_inv_rev,
    mul_comm (Real.exp 1)⁻¹, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hbound
  linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)]

end GrowthBound

end StronglyContinuousSemigroup

/-- Every contraction semigroup has nonpositive uniform growth bound `ω₀(S) ≤ 0`. -/
theorem ContractionSemigroup.growthBound_nonpos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : ContractionSemigroup X) :
    S.toStronglyContinuousSemigroup.growthBound ≤ 0 := by
  simpa only [EReal.coe_zero] using
    StronglyContinuousSemigroup.growthBound_le_of_hasGrowthBound S.hasGrowthBound

namespace StronglyContinuousSemigroup

section GrowthBoundCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The uniformly continuous semigroup generated by `A : X →L[ℝ] X` has growth bound `≤ ‖A‖`. -/
theorem growthBound_ofBounded_le [CompleteSpace X] (A : X →L[ℝ] X) :
    (ofBounded A).growthBound ≤ (‖A‖ : EReal) :=
  growthBound_le_of_hasGrowthBound (ofBounded_hasGrowthBound A)

private theorem growthBound_expShift_le (S : StronglyContinuousSemigroup X) (lambda : ℝ) :
    (S.expShift lambda).growthBound ≤ S.growthBound - (lambda : EReal) := by
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot lambda)) (.inl (EReal.coe_ne_top lambda)),
    growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  calc (S.expShift lambda).growthBound + (lambda : EReal)
      ≤ ((ω - lambda : ℝ) : EReal) + (lambda : EReal) :=
        add_le_add_left (growthBound_le_of_hasGrowthBound (hb.expShift (lambda := lambda))) _
    _ = (ω : EReal) := by rw [← EReal.coe_add, sub_add_cancel]

/-- Exponentially shifting `S` by `lambda` shifts its uniform growth bound by `-lambda`. -/
@[simp]
theorem growthBound_expShift (S : StronglyContinuousSemigroup X) (lambda : ℝ) :
    (S.expShift lambda).growthBound = S.growthBound - (lambda : EReal) := by
  refine le_antisymm (growthBound_expShift_le S lambda) ?_
  have hback := growthBound_expShift_le (S.expShift lambda) (-lambda)
  rw [expShift_expShift, add_neg_cancel, expShift_zero, sub_eq_add_neg, ← EReal.coe_neg,
    neg_neg] at hback
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot lambda))
    (.inl (EReal.coe_ne_top lambda))).mpr hback

private theorem hasGrowthBound_similar_aux {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M) (e : X ≃L[ℝ] Y) :
    (S.similar e).HasGrowthBound ω (max 1 (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M)) := by
  refine hasGrowthBound_of_bound (le_max_left _ _) fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hb.one_le]) fun y ↦ ?_
  rw [similar_realOperator_apply]
  have h1 : ‖S.realOperator t (e.symm y)‖ ≤
      (M * Real.exp (ω * t)) * (‖(e.symm : Y →L[ℝ] X)‖ * ‖y‖) :=
    ((S.realOperator t).le_opNorm _).trans
      (mul_le_mul (hb.bound t ht) (ContinuousLinearMap.le_opNorm (e.symm : Y →L[ℝ] X) y)
        (norm_nonneg _) (by positivity [hb.one_le]))
  calc ‖e (S.realOperator t (e.symm y))‖
      ≤ ‖(e : X →L[ℝ] Y)‖ * ‖S.realOperator t (e.symm y)‖ :=
        ContinuousLinearMap.le_opNorm (e : X →L[ℝ] Y) _
    _ ≤ ‖(e : X →L[ℝ] Y)‖ * ((M * Real.exp (ω * t)) * (‖(e.symm : Y →L[ℝ] X)‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) * Real.exp (ω * t) * ‖y‖ := by ring
    _ ≤ max 1 (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) * Real.exp (ω * t) * ‖y‖ := by
        gcongr; exact le_max_right _ _

private theorem growthBound_similar_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).growthBound ≤ S.growthBound := by
  rw [S.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  exact growthBound_le_of_hasGrowthBound (hasGrowthBound_similar_aux hb e)

/-- Similar semigroups have identical uniform growth bounds. -/
@[simp]
theorem growthBound_similar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).growthBound = S.growthBound := by
  refine le_antisymm (growthBound_similar_le S e) ?_
  have hsymm : (S.similar e).similar e.symm = S := by ext t x; simp
  simpa only [hsymm] using growthBound_similar_le (S.similar e) e.symm

end GrowthBoundCalculus

section SingleTimeGrowth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On any normed space, if a `C₀`-semigroup vanishes at time `t₀ : ℝ≥0`, then it vanishes at
every later time `t ≥ t₀`. -/
theorem map_eq_zero_of_le (S : StronglyContinuousSemigroup X) {t₀ t : ℝ≥0}
    (hzero : S t₀ = 0) (ht : t₀ ≤ t) : S t = 0 := by
  rw [← tsub_add_cancel_of_le ht, S.map_add, hzero, ContinuousLinearMap.comp_zero]

/-- On any normed space, if `S.realOperator t₀ = 0` at a nonnegative time `t₀ ≥ 0`, then
`S.realOperator t = 0` for every `t ≥ t₀`. -/
theorem realOperator_eq_zero_of_le (S : StronglyContinuousSemigroup X) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (hzero : S.realOperator t₀ = 0) (ht : t₀ ≤ t) : S.realOperator t = 0 := by
  rw [← sub_add_cancel t t₀, S.realOperator_add (t - t₀) t₀ (sub_nonneg.mpr ht) ht₀, hzero,
    ContinuousLinearMap.comp_zero]

variable [CompleteSpace X]

/-- On a complete normed space, a single-time operator-norm estimate
`‖S.realOperator t₀‖ ≤ exp (ω * t₀)` at `t₀ > 0` propagates to a global growth bound `ω`. -/
theorem exists_hasGrowthBound_of_norm_realOperator_le_exp
    {S : StronglyContinuousSemigroup X} {t₀ ω : ℝ} (ht₀ : 0 < t₀)
    (h : ‖S.realOperator t₀‖ ≤ Real.exp (ω * t₀)) :
    ∃ M : ℝ, S.HasGrowthBound ω M := by
  obtain ⟨ω₁, M₁, hb₁⟩ := S.existsGrowthBound
  set B : ℝ := M₁ * Real.exp (max ω₁ 0 * t₀)
  have hB_pos : 0 < B := mul_pos (zero_lt_one.trans_le hb₁.one_le) (Real.exp_pos _)
  set M : ℝ := max 1 (B * Real.exp (max (-ω) 0 * t₀))
  refine ⟨M, hasGrowthBound_of_bound (le_max_left _ _) fun t ht ↦ ?_⟩
  set n : ℕ := ⌊t / t₀⌋₊
  set r : ℝ := t - (n : ℝ) * t₀
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ ht₀).mp (Nat.floor_le (div_nonneg ht ht₀.le)))
  have hr_lt : r < t₀ := by
    have hmul : t < ((n : ℝ) + 1) * t₀ := (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one (t / t₀))
    dsimp only [r]
    linarith
  have ht_decomp : t = r + (n : ℝ) * t₀ := by dsimp only [r]; ring
  have hr_bound : ‖S.realOperator r‖ ≤ B := hb₁.norm_le_mul_exp_max_zero_mul_of_le hr_nn hr_lt.le
  have ht₀_nn : ‖S t₀.toNNReal‖ ≤ Real.exp (ω * t₀) := by rwa [← S.realOperator_def]
  have hn_bound : ‖S.realOperator ((n : ℝ) * t₀)‖ ≤ Real.exp (ω * (n : ℝ) * t₀) := by
    have hnsmul := S.norm_map_nsmul_le_pow t₀.toNNReal ht₀_nn n
    have hcoe : ((n • t₀.toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * t₀ := by
      rw [NNReal.coe_nsmul, Real.coe_toNNReal t₀ ht₀.le, nsmul_eq_mul]
    rw [← hcoe, S.realOperator_coe]
    exact hnsmul.trans (by rw [← Real.exp_natCast_mul]; exact le_of_eq (by ring_nf))
  have hneg_omega : -ω * r ≤ max (-ω) 0 * t₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn).trans
      (mul_le_mul_of_nonneg_left hr_lt.le (le_max_right _ _))
  have hexp_split : Real.exp (ω * (n : ℝ) * t₀) = Real.exp (-ω * r) * Real.exp (ω * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
  calc ‖S.realOperator t‖
      = ‖S.realOperator (r + (n : ℝ) * t₀)‖ := by rw [← ht_decomp]
    _ ≤ ‖S.realOperator r‖ * ‖S.realOperator ((n : ℝ) * t₀)‖ :=
        S.norm_realOperator_add_le r ((n : ℝ) * t₀) hr_nn (by positivity)
    _ ≤ B * Real.exp (ω * (n : ℝ) * t₀) := mul_le_mul hr_bound hn_bound (norm_nonneg _) hB_pos.le
    _ = (B * Real.exp (-ω * r)) * Real.exp (ω * t) := by rw [hexp_split]; ring
    _ ≤ (B * Real.exp (max (-ω) 0 * t₀)) * Real.exp (ω * t) := by gcongr
    _ ≤ M * Real.exp (ω * t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- On a complete normed space, `‖S.realOperator t₀‖ ≤ exp (ω * t₀)` (`t₀ > 0`) implies
`S.growthBound ≤ ω`. -/
theorem growthBound_le_of_norm_realOperator_le_exp
    {S : StronglyContinuousSemigroup X} {t₀ ω : ℝ} (ht₀ : 0 < t₀)
    (h : ‖S.realOperator t₀‖ ≤ Real.exp (ω * t₀)) :
    S.growthBound ≤ (ω : EReal) := by
  obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_norm_realOperator_le_exp ht₀ h
  exact S.growthBound_le_of_hasGrowthBound hb

/-- Logarithmic upper bound on `S.growthBound` at `t₀ > 0` when `0 < ‖S.realOperator t₀‖`. -/
theorem growthBound_le_log_norm_div
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hpos : 0 < ‖S.realOperator t₀‖) :
    S.growthBound ≤ ((Real.log ‖S.realOperator t₀‖ / t₀ : ℝ) : EReal) := by
  refine S.growthBound_le_of_norm_realOperator_le_exp ht₀ ?_
  rw [div_mul_cancel₀ _ ht₀.ne', Real.exp_log hpos]

/-- On a complete normed space, a `C₀`-semigroup with `S.realOperator t₀ = 0` at some `t₀ > 0`
has uniform growth bound `⊥`. -/
theorem growthBound_eq_bot_of_realOperator_eq_zero
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hzero : S.realOperator t₀ = 0) :
    S.growthBound = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, EReal.eq_bot_iff_forall_lt]
  intro ω
  have hle : ‖S.realOperator t₀‖ ≤ Real.exp ((ω - 1) * t₀) := by
    rw [hzero, norm_zero]
    exact (Real.exp_pos _).le
  exact (S.growthBound_le_of_norm_realOperator_le_exp ht₀ hle).trans_lt
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt ω))

end SingleTimeGrowth

/-! ### Section 2: Uniform exponential stability -/

section UniformExponentialStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform exponential stability of `S`: existence of `ε > 0` and `M` with
`S.HasGrowthBound (-ε) M`. -/
def IsUniformlyExponentiallyStable (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, S.HasGrowthBound (-ε) M

/-- Unfolding equation for `StronglyContinuousSemigroup.IsUniformlyExponentiallyStable`. -/
theorem isUniformlyExponentiallyStable_def (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable = (∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, S.HasGrowthBound (-ε) M) :=
  (rfl)

/-- Logical unfolding of `StronglyContinuousSemigroup.IsUniformlyExponentiallyStable`. -/
@[simp, grind =]
theorem isUniformlyExponentiallyStable_iff (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, S.HasGrowthBound (-ε) M :=
  (Iff.rfl)

/-- Uniform exponential stability is unconditionally equivalent to `S.growthBound < 0`. -/
theorem isUniformlyExponentiallyStable_iff_growthBound_lt_zero
    (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔ S.growthBound < 0 := by
  rw [isUniformlyExponentiallyStable_iff]
  constructor
  · rintro ⟨ε, hε, M, hb⟩
    refine (S.growthBound_le_of_hasGrowthBound hb).trans_lt ?_
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    linarith
  · intro hlt
    rcases eq_or_ne S.growthBound ⊥ with hbot | hne_bot
    · exact ⟨1, zero_lt_one,
        S.exists_hasGrowthBound_of_growthBound_lt (hbot ▸ EReal.bot_lt_coe (-1))⟩
    · have hne_top : S.growthBound ≠ ⊤ := (hlt.trans (by simp)).ne
      set g : ℝ := S.growthBound.toReal
      have hg_coe : (g : EReal) = S.growthBound := EReal.coe_toReal hne_top hne_bot
      have hg_neg : g < 0 := by rwa [← EReal.coe_lt_coe_iff, hg_coe, EReal.coe_zero]
      refine ⟨-g / 2, by linarith, S.exists_hasGrowthBound_of_growthBound_lt ?_⟩
      rw [← hg_coe, EReal.coe_lt_coe_iff]
      linarith

/-- If `S` is uniformly exponentially stable, then `‖S t‖ → 0` as `t → ∞`. -/
theorem IsUniformlyExponentiallyStable.tendsto_norm_atTop_zero
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
  refine squeeze_zero (g := fun t : ℝ≥0 ↦ M * Real.exp (-ε * (t : ℝ)))
    (fun t ↦ norm_nonneg (S t))
    (fun t ↦ by simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg) ?_
  have hcoe : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
    NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
  have hmul : Filter.Tendsto (fun x : ℝ ↦ ε * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hε
  have hexp : Filter.Tendsto (fun t : ℝ≥0 ↦ Real.exp (-ε * (t : ℝ))) Filter.atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmul.comp hcoe)).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]
  simpa only [mul_zero] using hexp.const_mul M

private lemma exists_norm_lt_one_of_tendsto_norm_atTop_zero {S : StronglyContinuousSemigroup X}
    (htend : Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0)) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1 := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨T + 1, add_pos_of_nonneg_of_pos T.coe_nonneg zero_lt_one,
    hT (T + 1) (le_add_right le_rfl)⟩

/-- On a complete normed space, `‖S t₀‖ < 1` at some `t₀ > 0` implies uniform exponential
stability. -/
theorem isUniformlyExponentiallyStable_of_exists_norm_lt_one [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1) :
    S.IsUniformlyExponentiallyStable := by
  obtain ⟨t₀, ht₀, hlt⟩ := h
  have ht₀_real : (0 : ℝ) < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
  set r : ℝ := max ‖S t₀‖ (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt_one : r < 1 := max_lt hlt (by norm_num)
  set ε : ℝ := -Real.log r / (t₀ : ℝ)
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt_one)) ht₀_real
  have hle : ‖S.realOperator (t₀ : ℝ)‖ ≤ Real.exp (-ε * (t₀ : ℝ)) := by
    rw [S.realOperator_coe]
    have hexp : -ε * (t₀ : ℝ) = Real.log r := by dsimp only [ε]; field_simp [ht₀_real.ne']
    rw [hexp, Real.exp_log hr_pos]
    exact le_max_left _ _
  exact S.isUniformlyExponentiallyStable_iff.mpr
    ⟨ε, hε_pos, S.exists_hasGrowthBound_of_norm_realOperator_le_exp ht₀_real hle⟩

/-- Four-way characterization of uniform exponential stability for a `C₀`-semigroup on a complete
normed space: (1) `S.IsUniformlyExponentiallyStable`; (2) `S.growthBound < 0`;
(3) `‖S t‖ → 0` as `t → ∞`; (4) `∃ t₀ > 0, ‖S t₀‖ < 1`. -/
theorem isUniformlyExponentiallyStable_tfae [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    List.TFAE
      [ S.IsUniformlyExponentiallyStable,
        S.growthBound < 0,
        Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0),
        ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1 ] := by
  tfae_have 1 ↔ 2 := S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero
  tfae_have 1 → 3 := fun h ↦ h.tendsto_norm_atTop_zero
  tfae_have 3 → 4 := exists_norm_lt_one_of_tendsto_norm_atTop_zero
  tfae_have 4 → 1 := S.isUniformlyExponentiallyStable_of_exists_norm_lt_one
  tfae_finish

/-- On a complete normed space, `S` is uniformly exponentially stable iff `‖S t‖ → 0` as
`t → ∞`. -/
theorem isUniformlyExponentiallyStable_iff_tendsto_norm_atTop_zero [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔
      Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_norm_atTop_zero,
    fun h ↦ S.isUniformlyExponentiallyStable_of_exists_norm_lt_one
      (exists_norm_lt_one_of_tendsto_norm_atTop_zero h)⟩

/-- On a complete normed space, `S` is uniformly exponentially stable iff `∃ t₀ > 0, ‖S t₀‖ < 1`. -/
theorem isUniformlyExponentiallyStable_iff_exists_norm_lt_one [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔ ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1 :=
  ⟨fun h ↦ exists_norm_lt_one_of_tendsto_norm_atTop_zero h.tendsto_norm_atTop_zero,
    S.isUniformlyExponentiallyStable_of_exists_norm_lt_one⟩

/-- On a complete normed space, `S.growthBound < 0` iff `‖S t‖ → 0` as `t → ∞`. -/
theorem growthBound_lt_zero_iff_tendsto_norm_atTop_zero [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    S.growthBound < 0 ↔ Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) :=
  S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.symm.trans
    S.isUniformlyExponentiallyStable_iff_tendsto_norm_atTop_zero

/-- On a complete normed space, `S.growthBound < 0` iff `∃ t₀ > 0, ‖S t₀‖ < 1`. -/
theorem growthBound_lt_zero_iff_exists_norm_lt_one [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    S.growthBound < 0 ↔ ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1 :=
  S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.symm.trans
    S.isUniformlyExponentiallyStable_iff_exists_norm_lt_one

/-- On a complete normed space, `‖S t‖ → 0` as `t → ∞` iff `∃ t₀ > 0, ‖S t₀‖ < 1`. -/
theorem tendsto_norm_atTop_zero_iff_exists_norm_lt_one [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) ↔
      ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ‖S t₀‖ < 1 :=
  S.isUniformlyExponentiallyStable_iff_tendsto_norm_atTop_zero.symm.trans
    S.isUniformlyExponentiallyStable_iff_exists_norm_lt_one

/-- Transport along a continuous linear equivalence preserves uniform exponential stability. -/
theorem isUniformlyExponentiallyStable_similar {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsUniformlyExponentiallyStable ↔ S.IsUniformlyExponentiallyStable := by
  rw [isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    isUniformlyExponentiallyStable_iff_growthBound_lt_zero, growthBound_similar]

end UniformExponentialStability

end StronglyContinuousSemigroup

/-! ### Section 3: Real and complex spectral bounds and `s(A) ≤ ω₀(S)` -/

section RealSpectralBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The real spectral bound of an unbounded linear operator `A : X →ₗ.[ℝ] X`, valued in `EReal`:
`s_ℝ(A) = sup {λ ∈ ℝ | λ ∈ σ(A)}`. -/
noncomputable def spectralBound (A : X →ₗ.[ℝ] X) : EReal :=
  sSup ((fun lambda : ℝ ↦ (lambda : EReal)) '' LinearPMap.spectrum A)

/-- Unfolding equation for `spectralBound`. -/
theorem spectralBound_def (A : X →ₗ.[ℝ] X) :
    spectralBound A = sSup ((fun lambda : ℝ ↦ (lambda : EReal)) '' LinearPMap.spectrum A) :=
  (rfl)

/-- Every point of the real spectrum `σ(A)` is bounded above by `spectralBound A`. -/
theorem le_spectralBound_of_mem_spectrum {A : X →ₗ.[ℝ] X} {lambda : ℝ}
    (h : lambda ∈ LinearPMap.spectrum A) :
    (lambda : EReal) ≤ spectralBound A :=
  le_sSup ⟨lambda, h, rfl⟩

/-- Every real scalar strictly above `spectralBound A` belongs to
`LinearPMap.continuousResolventSet A`. -/
theorem mem_continuousResolventSet_of_spectralBound_lt {A : X →ₗ.[ℝ] X} {lambda : ℝ}
    (h : spectralBound A < (lambda : EReal)) :
    lambda ∈ LinearPMap.continuousResolventSet A := by
  by_contra hnot
  exact (le_spectralBound_of_mem_spectrum
    ((LinearPMap.mem_spectrum_iff A lambda).mpr hnot)).not_gt h

/-- The real spectral bound of `A` equals `⊥` if and only if `A` has empty real spectrum. -/
@[simp]
theorem spectralBound_eq_bot_iff (A : X →ₗ.[ℝ] X) :
    spectralBound A = ⊥ ↔ LinearPMap.spectrum A = ∅ := by
  rw [spectralBound_def, sSup_eq_bot]
  refine ⟨fun h ↦ ?_, fun hEmpty ↦ by simp [hEmpty]⟩
  ext lambda
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦ EReal.coe_ne_bot lambda (h (lambda : EReal) ⟨lambda, hmem, rfl⟩)

/-- Subtracting a scalar multiple `omega • I` shifts the real spectral bound by `-omega`. -/
@[simp]
theorem spectralBound_subScalar (A : X →ₗ.[ℝ] X) (omega : ℝ) :
    spectralBound (LinearPMap.subScalar A omega) = spectralBound A - (omega : EReal) := by
  have hle : ∀ (B : X →ₗ.[ℝ] X) (μ : ℝ),
      spectralBound (LinearPMap.subScalar B μ) ≤ spectralBound B - (μ : EReal) := fun B μ ↦ by
    rw [spectralBound_def, sSup_le_iff]
    rintro _ ⟨lambda, hmem, rfl⟩
    dsimp only
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot μ)) (.inl (EReal.coe_ne_top μ)),
      ← EReal.coe_add]
    refine le_spectralBound_of_mem_spectrum ?_
    rw [LinearPMap.mem_spectrum_iff] at hmem ⊢
    rwa [← TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff]
  refine le_antisymm (hle A omega) ?_
  have hback := hle (LinearPMap.subScalar A omega) (-omega)
  rw [LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero,
    sub_eq_add_neg, ← EReal.coe_neg, neg_neg] at hback
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot omega))
    (.inl (EReal.coe_ne_top omega))).mpr hback

end RealSpectralBound

section ComplexSpectralBound

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The spectral bound (abscissa of the spectrum) of `A : Z →ₗ.[ℂ] Z`, valued in `EReal`:
`s(A) = sup {Re z | z ∈ σ(A)}`. -/
noncomputable def complexSpectralBound (A : Z →ₗ.[ℂ] Z) : EReal :=
  sSup ((fun z : ℂ ↦ (z.re : EReal)) '' LinearPMap.spectrum A)

/-- Unfolding equation for `complexSpectralBound`. -/
theorem complexSpectralBound_def (A : Z →ₗ.[ℂ] Z) :
    complexSpectralBound A = sSup ((fun z : ℂ ↦ (z.re : EReal)) '' LinearPMap.spectrum A) :=
  (rfl)

/-- For every spectral value `z ∈ σ(A)`, `z.re` is bounded above by `complexSpectralBound A`. -/
theorem le_complexSpectralBound_of_mem_spectrum {A : Z →ₗ.[ℂ] Z} {z : ℂ}
    (h : z ∈ LinearPMap.spectrum A) :
    (z.re : EReal) ≤ complexSpectralBound A :=
  le_sSup ⟨z, h, rfl⟩

/-- Every complex scalar `z` with `complexSpectralBound A < z.re` belongs to
`A.continuousResolventSet`. -/
theorem mem_continuousResolventSet_of_complexSpectralBound_lt {A : Z →ₗ.[ℂ] Z} {z : ℂ}
    (h : complexSpectralBound A < (z.re : EReal)) :
    z ∈ LinearPMap.continuousResolventSet A := by
  by_contra hnot
  exact (le_complexSpectralBound_of_mem_spectrum
    ((LinearPMap.mem_spectrum_iff A z).mpr hnot)).not_gt h

/-- The complex spectral bound of `A` equals `⊥` if and only if `A` has empty spectrum. -/
@[simp]
theorem complexSpectralBound_eq_bot_iff (A : Z →ₗ.[ℂ] Z) :
    complexSpectralBound A = ⊥ ↔ LinearPMap.spectrum A = ∅ := by
  rw [complexSpectralBound_def, sSup_eq_bot]
  refine ⟨fun h ↦ ?_, fun hEmpty ↦ by simp [hEmpty]⟩
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦ EReal.coe_ne_bot z.re (h (z.re : EReal) ⟨z, hmem, rfl⟩)

/-- Subtracting a complex scalar shift `w • I` shifts `complexSpectralBound A` by `-Re w`. -/
@[simp]
theorem complexSpectralBound_subScalar (A : Z →ₗ.[ℂ] Z) (w : ℂ) :
    complexSpectralBound (LinearPMap.subScalar A w) = complexSpectralBound A - (w.re : EReal) := by
  have hle : ∀ (B : Z →ₗ.[ℂ] Z) (u : ℂ),
      complexSpectralBound (LinearPMap.subScalar B u) ≤
        complexSpectralBound B - (u.re : EReal) := fun B u ↦ by
    rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨z, hmem, rfl⟩
    dsimp only
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot u.re)) (.inl (EReal.coe_ne_top u.re)),
      ← EReal.coe_add, ← Complex.add_re]
    refine le_complexSpectralBound_of_mem_spectrum ?_
    rw [LinearPMap.mem_spectrum_iff] at hmem ⊢
    rwa [← TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff]
  refine le_antisymm (hle A w) ?_
  have hback := hle (LinearPMap.subScalar A w) (-w)
  rw [LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero,
    Complex.neg_re, sub_eq_add_neg, ← EReal.coe_neg, neg_neg] at hback
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot w.re))
    (.inl (EReal.coe_ne_top w.re))).mpr hback

end ComplexSpectralBound

namespace StronglyContinuousSemigroup

section SpectralGrowthInequality

/-- For any `C₀`-semigroup `S` on a complete real normed space, the real spectral bound of its
infinitesimal generator satisfies `spectralBound S.generator ≤ S.growthBound`. -/
theorem spectralBound_generator_le_growthBound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    spectralBound S.generator ≤ S.growthBound := by
  rw [S.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  rw [spectralBound_def, sSup_le_iff]
  rintro _ ⟨lambda, hspec, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  exact (LinearPMap.mem_spectrum_iff S.generator lambda).mp hspec
    (S.mem_continuousResolventSet_generator hb hlt)

/-- For any complex-linear `C₀`-semigroup `S` on a complete complex normed space, the spectral
bound of its complex generator satisfies `s(A) ≤ ω₀(S)`. -/
theorem complexSpectralBound_complexGenerator_le_growthBound {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear) :
    complexSpectralBound (S.complexGenerator hS) ≤ S.growthBound := by
  rw [S.growthBound_def]
  refine le_sInf ?_
  rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
  rw [complexSpectralBound_def, sSup_le_iff]
  rintro _ ⟨z, hspec, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  exact (LinearPMap.mem_spectrum_iff (S.complexGenerator hS) z).mp hspec
    (S.mem_continuousResolventSet_complexGenerator hS hb hlt)

/-- The generator of a uniformly exponentially stable `C₀`-semigroup on a complete real normed
space has `spectralBound S.generator < 0`. -/
theorem IsUniformlyExponentiallyStable.spectralBound_generator_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable) :
    spectralBound S.generator < 0 :=
  (S.spectralBound_generator_le_growthBound).trans_lt
    (S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp h)

/-- If `S` is uniformly exponentially stable on a complete real normed space, then every
`lambda ≥ 0` belongs to `LinearPMap.continuousResolventSet S.generator`. -/
theorem IsUniformlyExponentiallyStable.mem_continuousResolventSet_generator_of_nonneg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable)
    {lambda : ℝ} (hlam : 0 ≤ lambda) :
    lambda ∈ LinearPMap.continuousResolventSet S.generator :=
  mem_continuousResolventSet_of_spectralBound_lt
    (h.spectralBound_generator_lt_zero.trans_le (EReal.coe_nonneg.mpr hlam))

/-- If `S` is uniformly exponentially stable on a complete real normed space, then `0` belongs to
the continuous resolvent set of `S.generator`. -/
theorem IsUniformlyExponentiallyStable.zero_mem_continuousResolventSet_generator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable) :
    (0 : ℝ) ∈ LinearPMap.continuousResolventSet S.generator :=
  h.mem_continuousResolventSet_generator_of_nonneg le_rfl

/-- The complex generator of a uniformly exponentially stable complex-linear `C₀`-semigroup on a
complete complex normed space has `complexSpectralBound < 0`. -/
theorem IsUniformlyExponentiallyStable.complexSpectralBound_complexGenerator_lt_zero
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} (h : S.IsUniformlyExponentiallyStable)
    (hS : S.IsComplexLinear) :
    complexSpectralBound (S.complexGenerator hS) < 0 :=
  (S.complexSpectralBound_complexGenerator_le_growthBound hS).trans_lt
    (S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mp h)

/-- If a complex-linear `C₀`-semigroup `S` on a complete complex normed space is uniformly
exponentially stable, then every `z ∈ ℂ` with `0 ≤ z.re` belongs to the continuous resolvent set of
`S.complexGenerator hS`. -/
theorem IsUniformlyExponentiallyStable.mem_continuousResolventSet_complexGenerator_of_re_nonneg
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} (h : S.IsUniformlyExponentiallyStable)
    (hS : S.IsComplexLinear) {z : ℂ} (hz : 0 ≤ z.re) :
    z ∈ LinearPMap.continuousResolventSet (S.complexGenerator hS) :=
  mem_continuousResolventSet_of_complexSpectralBound_lt
    ((h.complexSpectralBound_complexGenerator_lt_zero hS).trans_le (EReal.coe_nonneg.mpr hz))

end SpectralGrowthInequality

/-! ### Section 4: Feller equivalent renorming -/

namespace HasGrowthBound

section FellerNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma fellerTerm_le_mul_norm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (t : ℝ≥0) (x : X) :
    Real.exp (-(ω * (t : ℝ))) * ‖S t x‖ ≤ M * ‖x‖ := by
  calc Real.exp (-(ω * (t : ℝ))) * ‖S t x‖
      ≤ Real.exp (-(ω * (t : ℝ))) * (‖S t‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((S t).le_opNorm x) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(ω * (t : ℝ))) * ((M * Real.exp (ω * (t : ℝ))) * ‖x‖) := by
        gcongr
        simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg
    _ = M * (Real.exp (-(ω * (t : ℝ))) * Real.exp (ω * (t : ℝ))) * ‖x‖ := by ring
    _ = M * ‖x‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma bddAbove_fellerSet {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    BddAbove ((fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ) := by
  refine ⟨M * ‖x‖, ?_⟩
  rintro _ ⟨t, -, rfl⟩
  exact fellerTerm_le_mul_norm hb t x

private lemma fellerSet_nonempty (S : StronglyContinuousSemigroup X) (ω : ℝ) (x : X) :
    ((fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ).Nonempty :=
  ⟨‖x‖, 0, Set.mem_univ 0, by simp⟩

private noncomputable def fellerNormSub {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) : {r : ℝ // ‖x‖ ≤ r} :=
  ⟨sSup ((fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ),
    le_csSup (bddAbove_fellerSet hb x) ⟨0, Set.mem_univ 0, by simp⟩⟩

/-- Feller's equivalent norm associated to `hb : S.HasGrowthBound ω M` (without completeness on
`X`): `hb.fellerNorm x = sup_{t ≥ 0} e^{-ω t} ‖S(t) x‖`. -/
noncomputable def fellerNorm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) : ℝ :=
  (fellerNormSub hb x).val

/-- Unfolding equation for `HasGrowthBound.fellerNorm`. -/
theorem fellerNorm_def {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    hb.fellerNorm x =
      sSup ((fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ) := by
  have hle : ∀ y ∈ (fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ,
      y ≤ sSup ((fun t : ℝ≥0 ↦ Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) '' Set.univ) := by
    rintro _ ⟨t, -, rfl⟩
    exact le_csSup (bddAbove_fellerSet hb x) ⟨t, Set.mem_univ t, rfl⟩
  exact le_antisymm (csSup_le (fellerSet_nonempty S ω x) hle)
    (csSup_le (fellerSet_nonempty S ω x) hle)

private lemma le_fellerNorm_at {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (t : ℝ≥0) (x : X) :
    Real.exp (-(ω * (t : ℝ))) * ‖S t x‖ ≤ hb.fellerNorm x := by
  rw [hb.fellerNorm_def]
  exact le_csSup (bddAbove_fellerSet hb x) ⟨t, Set.mem_univ t, rfl⟩

/-- The original norm is bounded above by the Feller norm (`‖x‖ ≤ hb.fellerNorm x`). -/
theorem norm_le_fellerNorm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    ‖x‖ ≤ hb.fellerNorm x :=
  (fellerNormSub hb x).property

/-- The Feller norm is bounded above by `M * ‖x‖`. -/
theorem fellerNorm_le_mul_norm {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    hb.fellerNorm x ≤ M * ‖x‖ := by
  rw [hb.fellerNorm_def]
  refine csSup_le (fellerSet_nonempty S ω x) ?_
  rintro _ ⟨t, -, rfl⟩
  exact fellerTerm_le_mul_norm hb t x

/-- The Feller norm is nonnegative everywhere. -/
theorem fellerNorm_nonneg {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x : X) :
    0 ≤ hb.fellerNorm x :=
  (norm_nonneg x).trans (hb.norm_le_fellerNorm x)

/-- The Feller norm of `0` is `0`. -/
@[simp]
theorem fellerNorm_zero {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) :
    hb.fellerNorm 0 = 0 :=
  le_antisymm (by simpa using hb.fellerNorm_le_mul_norm 0) (hb.fellerNorm_nonneg 0)

/-- The Feller norm vanishes at `x` if and only if `x = 0`. -/
@[simp]
theorem fellerNorm_eq_zero_iff {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {x : X} :
    hb.fellerNorm x = 0 ↔ x = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.mp ((hb.norm_le_fellerNorm x).trans_eq h),
    fun h ↦ h ▸ hb.fellerNorm_zero⟩

/-- Absolute homogeneity of the Feller norm under real scalar multiplication. -/
theorem fellerNorm_smul {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c : ℝ) (x : X) :
    hb.fellerNorm (c • x) = |c| * hb.fellerNorm x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [hb.fellerNorm_def (c • x)]
      refine csSup_le (fellerSet_nonempty S ω (c • x)) ?_
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      rw [(S t).map_smul, norm_smul, Real.norm_eq_abs]
      calc Real.exp (-(ω * (t : ℝ))) * (|c| * ‖S t x‖)
          = |c| * (Real.exp (-(ω * (t : ℝ))) * ‖S t x‖) := by ring
        _ ≤ |c| * hb.fellerNorm x :=
            mul_le_mul_of_nonneg_left (hb.le_fellerNorm_at t x) hc_pos.le
    · rw [← le_div_iff₀' hc_pos, hb.fellerNorm_def x]
      refine csSup_le (fellerSet_nonempty S ω x) ?_
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos]
      have hterm := hb.le_fellerNorm_at t (c • x)
      rw [(S t).map_smul, norm_smul, Real.norm_eq_abs] at hterm
      linarith

/-- Triangle inequality for the Feller norm. -/
theorem fellerNorm_add_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (x y : X) :
    hb.fellerNorm (x + y) ≤ hb.fellerNorm x + hb.fellerNorm y := by
  rw [hb.fellerNorm_def (x + y)]
  refine csSup_le (fellerSet_nonempty S ω (x + y)) ?_
  rintro _ ⟨t, -, rfl⟩
  dsimp only
  calc Real.exp (-(ω * (t : ℝ))) * ‖S t (x + y)‖
      = Real.exp (-(ω * (t : ℝ))) * ‖S t x + S t y‖ := by rw [(S t).map_add]
    _ ≤ Real.exp (-(ω * (t : ℝ))) * (‖S t x‖ + ‖S t y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)
    _ = Real.exp (-(ω * (t : ℝ))) * ‖S t x‖ + Real.exp (-(ω * (t : ℝ))) * ‖S t y‖ :=
        mul_add _ _ _
    _ ≤ hb.fellerNorm x + hb.fellerNorm y :=
        add_le_add (hb.le_fellerNorm_at t x) (hb.le_fellerNorm_at t y)

/-- Exact `(ω, 1)` quasi-contractivity of `S` in the Feller norm at nonnegative time `t : ℝ≥0`. -/
theorem fellerNorm_apply_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (t : ℝ≥0) (x : X) :
    hb.fellerNorm (S t x) ≤ Real.exp (ω * (t : ℝ)) * hb.fellerNorm x := by
  rw [hb.fellerNorm_def (S t x)]
  refine csSup_le (fellerSet_nonempty S ω (S t x)) ?_
  rintro _ ⟨s, -, rfl⟩
  dsimp only
  have hst := hb.le_fellerNorm_at (s + t) x
  rw [S.map_add_apply, NNReal.coe_add] at hst
  calc Real.exp (-(ω * (s : ℝ))) * ‖S s (S t x)‖
      = Real.exp (ω * (t : ℝ)) *
          (Real.exp (-(ω * ((s : ℝ) + (t : ℝ)))) * ‖S s (S t x)‖) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ Real.exp (ω * (t : ℝ)) * hb.fellerNorm x :=
        mul_le_mul_of_nonneg_left hst (Real.exp_nonneg _)

/-- Exact `(ω, 1)` quasi-contractivity of `S.realOperator t` in the Feller norm for `0 ≤ t`. -/
theorem fellerNorm_realOperator_apply_le {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    hb.fellerNorm (S.realOperator t x) ≤ Real.exp (ω * t) * hb.fellerNorm x := by
  rw [← Real.coe_toNNReal t ht, S.realOperator_coe]
  exact hb.fellerNorm_apply_le t.toNNReal x

end FellerNorm

end HasGrowthBound

end StronglyContinuousSemigroup

/-! ### Section 5: Domain-authentic nontrivial witnesses on `ℝ` -/

section Witnesses

/-- On `ℝ`, the bounded-generator semigroup `exp (-t)` equals the unit exponential shift of the
identity semigroup. -/
theorem ofBounded_neg_one_id_eq_expShift :
    StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
      (StronglyContinuousSemigroup.id ℝ).expShift 1 := by
  refine StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply]
  have h1 : (t : ℝ) • ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
      (-(1 * (t : ℝ))) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [ContinuousLinearMap.one_def, smul_smul]
    congr 1
    ring
  rw [h1, NormedSpace.exp_real_smul_one, ContinuousLinearMap.one_def]
  exact rfl

/-- The damped scalar semigroup `t ↦ exp (-t)` on `ℝ` has exact uniform growth bound `-1`. -/
@[simp]
theorem growthBound_ofBounded_neg_one_id :
    (StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).growthBound =
      (-1 : EReal) := by
  rw [ofBounded_neg_one_id_eq_expShift, StronglyContinuousSemigroup.growthBound_expShift,
    StronglyContinuousSemigroup.growthBound_id]
  simp

/-- Positive nontrivial witness: `ofBounded ((-1 : ℝ) • id)` on `ℝ` is uniformly exponentially
stable, with `growthBound = -1 < 0` and `0` in the resolvent set of its generator. -/
theorem ofBounded_neg_one_id_isUniformlyExponentiallyStable :
    (StronglyContinuousSemigroup.ofBounded
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).IsUniformlyExponentiallyStable := by
  rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    growthBound_ofBounded_neg_one_id]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 0)

/-- Resolvent witness for the damped scalar semigroup on `ℝ`: `0` lies in the continuous resolvent
set of its generator. -/
theorem zero_mem_continuousResolventSet_ofBounded_neg_one_id_generator :
    (0 : ℝ) ∈ LinearPMap.continuousResolventSet
      (StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).generator :=
  ofBounded_neg_one_id_isUniformlyExponentiallyStable.zero_mem_continuousResolventSet_generator

/-- Negative nontrivial witness: on any nontrivial normed space `X`, the identity semigroup is not
uniformly exponentially stable. -/
theorem not_id_isUniformlyExponentiallyStable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ¬ (StronglyContinuousSemigroup.id X).IsUniformlyExponentiallyStable := by
  rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    StronglyContinuousSemigroup.growthBound_id]
  exact lt_irrefl 0

/-- Spectral witness on `ℝ`: `0` belongs to the spectrum of `(id ℝ).generator`. -/
theorem zero_mem_spectrum_id_generator :
    (0 : ℝ) ∈ LinearPMap.spectrum (StronglyContinuousSemigroup.id ℝ).generator := by
  rw [StronglyContinuousSemigroup.id_generator_eq_zero, LinearPMap.mem_spectrum_iff,
    LinearPMap.mem_continuousResolventSet_iff]
  rintro ⟨R, hR⟩
  have h0 := hR.smul_sub_apply (1 : ℝ)
  have hsub : (0 : ℝ) • R (1 : ℝ) -
      (0 : ℝ →ₗ.[ℝ] ℝ) ⟨R (1 : ℝ), hR.mem_domain (1 : ℝ)⟩ = (0 : ℝ) := by simp
  rw [hsub] at h0
  exact zero_ne_one h0

/-- Non-vacuity and non-tautology pair on `ℝ` for `IsUniformlyExponentiallyStable`. -/
theorem exists_and_exists_not_isUniformlyExponentiallyStable :
    (∃ S : StronglyContinuousSemigroup ℝ, S.IsUniformlyExponentiallyStable) ∧
      (∃ S : StronglyContinuousSemigroup ℝ, ¬ S.IsUniformlyExponentiallyStable) :=
  ⟨⟨StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ),
      ofBounded_neg_one_id_isUniformlyExponentiallyStable⟩,
    ⟨StronglyContinuousSemigroup.id ℝ, not_id_isUniformlyExponentiallyStable⟩⟩

end Witnesses

end TauCeti.Semigroups

end

end
