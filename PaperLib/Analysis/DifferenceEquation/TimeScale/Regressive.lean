module

public import PaperLib.Analysis.DifferenceEquation.TimeScale.RdContinuous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regressive Functions, the Hilger Circle Group, and the Cylinder Transform

This module develops Stefan Hilger's regressive function spaces `ℛ(𝕋, ℝ)` and `ℛ⁺(𝕋, ℝ)` on an
arbitrary time scale `𝕋`, the abelian Hilger circle group `(ℛ, ⊕, ⊖, 0)` with positively regressive
subgroup `ℛ⁺`, the real modulus cylinder transform `ξ^re_μ(p)`, and the finite negative-jump sign
count `n_p(t, s)` governing sign changes of the time-scale exponential across right-scattered jumps.

## Main definitions and results

* `PaperLib.Analysis.TimeScale.IsRegressive`, `PaperLib.Analysis.TimeScale.IsPosRegressive`:
  rd-continuous regressive (`1 + μ(t)p(t) ≠ 0`) and positively regressive (`1 + μ(t)p(t) > 0`)
  predicates on `𝕋`, congruence, canonical evaluations on `ℝ`, `hℤ`, and `ℤ`, and restrictions to
  `𝕋^κ` and compact subintervals `[a, b]_𝕋`.
* `PaperLib.Analysis.TimeScale.circleAdd`, `PaperLib.Analysis.TimeScale.circleNeg`,
  `PaperLib.Analysis.TimeScale.circleSub`: Hilger circle addition `p ⊕ q`, circle minus `⊖p`, and
  circle subtraction `p ⊖ q`, pointwise factorizations of `1 + μ(p ⊕ q)` and `1 + μ(⊖p)`,
  abelian-group identities, and closure of `IsRegressive` and `IsPosRegressive`.
* `PaperLib.Analysis.TimeScale.cylRe`: the real modulus cylinder transform `ξ^re_μ(p)(t)`,
  exponential jump recovery `exp(μ(t) ξ^re_μ(p)(t)) = |1 + μ(t) p(t)|`, logarithm-group homomorphism
  identities for `p ⊕ q` and `⊖p`, and rd-continuity `IsRegressive.isRdContinuous_cylRe`.
* `PaperLib.Analysis.TimeScale.negJumpSet`, `PaperLib.Analysis.TimeScale.negJumpCount`: the
  negative-jump set `N_p(t, s)` and sign count `n_p(t, s)`, local positivity of `1 + μ p` near `μ(t)
  = 0` points and left-dense points, finiteness `IsRegressive.finite_negJumpSet`, and the
  sign-factor identities for `σ(t)`, interval concatenation, `p ⊕ q`, and `⊖p`.

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. **18** (1990), 18–56, `doi:10.1007/BF03323153`.
* S. Hilger, *Differential and difference calculus — unified!*, Nonlinear Anal. **30** (1997),
  2683–2694, `doi:10.1016/S0362-546X(96)00204-0`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Analysis.TimeScale

/-! ### 1. Regressive and positively regressive functions -/

/-- Regressivity (`p ∈ ℛ(𝕋, ℝ)`): `p` is right-dense continuous on `T` and satisfies
`1 + T.mu t * p t ≠ 0` at every `t ∈ T`. -/
@[expose] def IsRegressive (T : TimeScale) (p : ℝ → ℝ) : Prop :=
  T.IsRdContinuous p ∧ ∀ t ∈ T, 1 + T.mu t * p t ≠ 0

/-- Explicit unfolding of `TimeScale.IsRegressive`. -/
theorem isRegressive_def (T : TimeScale) (p : ℝ → ℝ) :
    T.IsRegressive p = (T.IsRdContinuous p ∧ ∀ t ∈ T, 1 + T.mu t * p t ≠ 0) := rfl

/-- Logical equivalence unfolding `TimeScale.IsRegressive`. -/
@[grind =] theorem isRegressive_iff {T : TimeScale} {p : ℝ → ℝ} :
    T.IsRegressive p ↔ T.IsRdContinuous p ∧ ∀ t ∈ T, 1 + T.mu t * p t ≠ 0 := Iff.rfl

/-- Every regressive function on `T` is right-dense continuous on `T`. -/
theorem IsRegressive.isRdContinuous {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) : T.IsRdContinuous p :=
  hp.1

/-- For a regressive function `p` on `T`, `1 + T.mu t * p t ≠ 0` at every `t ∈ T`. -/
theorem IsRegressive.one_add_mu_mul_ne_zero {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t : ℝ} (ht : t ∈ T) : 1 + T.mu t * p t ≠ 0 :=
  hp.2 t ht

/-- Regressivity on `T` depends only on the values of `p` on `T`. -/
theorem IsRegressive.congr {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (h : Set.EqOn p q (T : Set ℝ)) : T.IsRegressive q :=
  ⟨hp.1.congr h, fun t ht ↦ h ht ▸ hp.2 t ht⟩

/-- Positive regressivity (`p ∈ ℛ⁺(𝕋, ℝ)`): `p` is right-dense continuous on `T` and satisfies
`0 < 1 + T.mu t * p t` at every `t ∈ T`. -/
@[expose] def IsPosRegressive (T : TimeScale) (p : ℝ → ℝ) : Prop :=
  T.IsRdContinuous p ∧ ∀ t ∈ T, 0 < 1 + T.mu t * p t

/-- Explicit unfolding of `TimeScale.IsPosRegressive`. -/
theorem isPosRegressive_def (T : TimeScale) (p : ℝ → ℝ) :
    T.IsPosRegressive p = (T.IsRdContinuous p ∧ ∀ t ∈ T, 0 < 1 + T.mu t * p t) := rfl

/-- Logical equivalence unfolding `TimeScale.IsPosRegressive`. -/
@[grind =] theorem isPosRegressive_iff {T : TimeScale} {p : ℝ → ℝ} :
    T.IsPosRegressive p ↔ T.IsRdContinuous p ∧ ∀ t ∈ T, 0 < 1 + T.mu t * p t := Iff.rfl

/-- Every positively regressive function on `T` is right-dense continuous on `T`. -/
theorem IsPosRegressive.isRdContinuous {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) : T.IsRdContinuous p :=
  hp.1

/-- For a positively regressive function `p` on `T`, `0 < 1 + T.mu t * p t` at every `t ∈ T`. -/
theorem IsPosRegressive.one_add_mu_mul_pos {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) {t : ℝ} (ht : t ∈ T) : 0 < 1 + T.mu t * p t :=
  hp.2 t ht

/-- Every positively regressive function on `T` is regressive on `T`. -/
theorem IsPosRegressive.isRegressive {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) : T.IsRegressive p :=
  ⟨hp.1, fun t ht ↦ (hp.2 t ht).ne'⟩

/-- Positive regressivity on `T` depends only on the values of `p` on `T`. -/
theorem IsPosRegressive.congr {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (h : Set.EqOn p q (T : Set ℝ)) : T.IsPosRegressive q :=
  ⟨hp.1.congr h, fun t ht ↦ h ht ▸ hp.2 t ht⟩

/-- The zero function is positively regressive on every time scale `T`. -/
theorem isPosRegressive_zero (T : TimeScale) : T.IsPosRegressive 0 :=
  ⟨isRdContinuous_const T 0, fun _ _ ↦ by simp⟩

/-- The zero function is regressive on every time scale `T`. -/
theorem isRegressive_zero (T : TimeScale) : T.IsRegressive 0 :=
  (isPosRegressive_zero T).isRegressive

/-- Every nonnegative constant function `c ≥ 0` is positively regressive on `T`. -/
theorem isPosRegressive_const_of_nonneg {T : TimeScale} {c : ℝ} (hc : 0 ≤ c) :
    T.IsPosRegressive (fun _ ↦ c) :=
  ⟨isRdContinuous_const T c,
   fun t _ ↦ add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (T.mu_nonneg t) hc)⟩

/-- Every nonnegative constant function `c ≥ 0` is regressive on `T`. -/
theorem isRegressive_const_of_nonneg {T : TimeScale} {c : ℝ} (hc : 0 ≤ c) :
    T.IsRegressive (fun _ ↦ c) :=
  (isPosRegressive_const_of_nonneg hc).isRegressive

/-- On `TimeScale.real`, positive regressivity coincides with continuity on `ℝ`. -/
theorem isPosRegressive_real_iff {p : ℝ → ℝ} : real.IsPosRegressive p ↔ Continuous p := by
  rw [isPosRegressive_iff, isRdContinuous_real_iff]
  exact and_iff_left fun _ _ ↦ by simp

/-- On `TimeScale.real`, regressivity coincides with continuity on `ℝ`. -/
theorem isRegressive_real_iff {p : ℝ → ℝ} : real.IsRegressive p ↔ Continuous p := by
  rw [isRegressive_iff, isRdContinuous_real_iff]
  exact and_iff_left fun _ _ ↦ by simp

/-- On the uniform grid `step h hh` (`h > 0`), `p` is regressive iff `1 + h * p t ≠ 0` at every
grid point `t ∈ step h hh`. -/
theorem isRegressive_step_iff {h : ℝ} (hh : 0 < h) {p : ℝ → ℝ} :
    (step h hh).IsRegressive p ↔ ∀ t ∈ step h hh, 1 + h * p t ≠ 0 := by
  rw [isRegressive_iff]
  refine ⟨fun ⟨_, hp⟩ t ht ↦ by simpa only [mu_step hh ht] using hp t ht,
    fun hp ↦ ⟨isRdContinuous_step hh p, fun t ht ↦ by simpa only [mu_step hh ht] using hp t ht⟩⟩

/-- On the uniform grid `step h hh` (`h > 0`), `p` is positively regressive iff `0 < 1 + h * p t`
at every grid point `t ∈ step h hh`. -/
theorem isPosRegressive_step_iff {h : ℝ} (hh : 0 < h) {p : ℝ → ℝ} :
    (step h hh).IsPosRegressive p ↔ ∀ t ∈ step h hh, 0 < 1 + h * p t := by
  rw [isPosRegressive_iff]
  refine ⟨fun ⟨_, hp⟩ t ht ↦ by simpa only [mu_step hh ht] using hp t ht,
    fun hp ↦ ⟨isRdContinuous_step hh p, fun t ht ↦ by simpa only [mu_step hh ht] using hp t ht⟩⟩

/-- On `step h hh` (`h > 0`), the constant `c` is regressive iff `1 + h * c ≠ 0`. -/
theorem isRegressive_step_const_iff {h : ℝ} (hh : 0 < h) {c : ℝ} :
    (step h hh).IsRegressive (fun _ ↦ c) ↔ 1 + h * c ≠ 0 := by
  rw [isRegressive_step_iff hh]
  exact ⟨fun hp ↦ hp 0 ⟨0, by simp⟩, fun hc _ _ ↦ hc⟩

/-- On `step h hh` (`h > 0`), the constant `c` is positively regressive iff `0 < 1 + h * c`. -/
theorem isPosRegressive_step_const_iff {h : ℝ} (hh : 0 < h) {c : ℝ} :
    (step h hh).IsPosRegressive (fun _ ↦ c) ↔ 0 < 1 + h * c := by
  rw [isPosRegressive_step_iff hh]
  exact ⟨fun hp ↦ hp 0 ⟨0, by simp⟩, fun hc _ _ ↦ hc⟩

/-- Sharpness witness on `ℤ`: the constant `-1` fails to be regressive on `TimeScale.int` because
`1 + μ(t) * (-1) = 0` at every integer point. -/
theorem not_isRegressive_int_neg_one : ¬ int.IsRegressive (fun _ ↦ -1) := by
  rw [isRegressive_step_const_iff zero_lt_one]
  norm_num

private lemma mu_eq_zero_of_notMem_kappa {S : TimeScale} {t : ℝ}
    (ht : t ∈ S) (htκ : t ∉ S.kappa) : S.mu t = 0 := by
  refine mu_eq_zero_iff.mpr (sigma_eq_self fun hne ↦ ?_)
  exact htκ (mem_kappa_iff.mpr ⟨ht, Or.inl hne⟩)

/-- Derived-domain restriction: when `∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa` and
`h : T.kappa.Nonempty`, regressivity on `T` restricts to regressivity on `T.kappaTimeScale h`. -/
theorem IsRegressive.kappaTimeScale {T : TimeScale} (h : T.kappa.Nonempty)
    (hσ : ∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa) {p : ℝ → ℝ} (hp : T.IsRegressive p) :
    (T.kappaTimeScale h).IsRegressive p := by
  refine ⟨hp.1.kappaTimeScale h hσ, fun t ht ↦ ?_⟩
  rw [mem_kappaTimeScale_iff] at ht
  by_cases ht2 : t ∈ T.kappa2
  · rw [mu_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) (hσ t ht2)]
    exact hp.2 t (T.kappa_subset ht)
  · have hμ0 : (T.kappaTimeScale h).mu t = 0 :=
      mu_eq_zero_of_notMem_kappa ht (by rwa [kappa_kappaTimeScale])
    simp [hμ0]

/-- Derived-domain restriction: when `∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa` and
`h : T.kappa.Nonempty`, positive regressivity on `T` restricts to `T.kappaTimeScale h`. -/
theorem IsPosRegressive.kappaTimeScale {T : TimeScale} (h : T.kappa.Nonempty)
    (hσ : ∀ t ∈ T.kappa2, T.sigma t ∈ T.kappa) {p : ℝ → ℝ} (hp : T.IsPosRegressive p) :
    (T.kappaTimeScale h).IsPosRegressive p := by
  refine ⟨hp.1.kappaTimeScale h hσ, fun t ht ↦ ?_⟩
  rw [mem_kappaTimeScale_iff] at ht
  by_cases ht2 : t ∈ T.kappa2
  · rw [mu_kappaTimeScale_of_mem_kappa h (T.kappa_subset ht) (hσ t ht2)]
    exact hp.2 t (T.kappa_subset ht)
  · have hμ0 : (T.kappaTimeScale h).mu t = 0 :=
      mu_eq_zero_of_notMem_kappa ht (by rwa [kappa_kappaTimeScale])
    simp [hμ0]

/-- Subinterval restriction for `IsRegressive` under right-endpoint regularity. -/
theorem IsRegressive.subinterval {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {p : ℝ → ℝ} (hp : T.IsRegressive p)
    (hb_reg : T.sigma b = b ∨ ¬ (T.subinterval a b ha hb hab).IsLeftDense b) :
    (T.subinterval a b ha hb hab).IsRegressive p := by
  refine ⟨hp.1.subinterval ha hb hab hb_reg, fun t ht ↦ ?_⟩
  rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
  rcases lt_or_eq_of_le htb with hlt | rfl
  · rw [mu_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨htT, hat, hlt⟩)]
    exact hp.2 t htT
  · simp

/-- Subinterval restriction for `IsPosRegressive` under right-endpoint regularity. -/
theorem IsPosRegressive.subinterval {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {p : ℝ → ℝ} (hp : T.IsPosRegressive p)
    (hb_reg : T.sigma b = b ∨ ¬ (T.subinterval a b ha hb hab).IsLeftDense b) :
    (T.subinterval a b ha hb hab).IsPosRegressive p := by
  refine ⟨hp.1.subinterval ha hb hab hb_reg, fun t ht ↦ ?_⟩
  rcases mem_subinterval_iff.mp ht with ⟨htT, hat, htb⟩
  rcases lt_or_eq_of_le htb with hlt | rfl
  · rw [mu_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨htT, hat, hlt⟩)]
    exact hp.2 t htT
  · simp

/-! ### 2. Hilger circle operations and the regressive group -/

/-- Hilger circle addition `(p ⊕ q)(t) = p(t) + q(t) + μ(t) p(t) q(t)`. -/
@[expose] noncomputable def circleAdd (T : TimeScale) (p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t + q t + T.mu t * p t * q t

/-- Explicit unfolding of `TimeScale.circleAdd`. -/
theorem circleAdd_def (T : TimeScale) (p q : ℝ → ℝ) :
    T.circleAdd p q = fun t ↦ p t + q t + T.mu t * p t * q t := rfl

/-- Pointwise evaluation of `TimeScale.circleAdd`. -/
@[simp] theorem circleAdd_apply (T : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    T.circleAdd p q t = p t + q t + T.mu t * p t * q t := rfl

/-- Hilger circle minus `(⊖p)(t) = -p(t) / (1 + μ(t) p(t))`. -/
@[expose] noncomputable def circleNeg (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -p t / (1 + T.mu t * p t)

/-- Explicit unfolding of `TimeScale.circleNeg`. -/
theorem circleNeg_def (T : TimeScale) (p : ℝ → ℝ) :
    T.circleNeg p = fun t ↦ -p t / (1 + T.mu t * p t) := rfl

/-- Pointwise evaluation of `TimeScale.circleNeg`. -/
theorem circleNeg_apply (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    T.circleNeg p t = -p t / (1 + T.mu t * p t) := rfl

/-- Hilger circle subtraction `(p ⊖ q)(t) = (p ⊕ (⊖q))(t)`. -/
@[expose] noncomputable def circleSub (T : TimeScale) (p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.circleAdd p (T.circleNeg q) t

/-- Explicit unfolding of `TimeScale.circleSub`. -/
theorem circleSub_def (T : TimeScale) (p q : ℝ → ℝ) :
    T.circleSub p q = T.circleAdd p (T.circleNeg q) := rfl

/-- Pointwise evaluation of `TimeScale.circleSub`. -/
theorem circleSub_apply (T : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    T.circleSub p q t = T.circleAdd p (T.circleNeg q) t := rfl

/-- Multiplicativity of the jump factor `1 + μ(t) ·` across `circleAdd`:
`1 + μ(t)(p ⊕ q)(t) = (1 + μ(t)p(t))(1 + μ(t)q(t))`. -/
theorem one_add_mu_mul_circleAdd (T : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    1 + T.mu t * T.circleAdd p q t = (1 + T.mu t * p t) * (1 + T.mu t * q t) := by
  rw [circleAdd_apply]
  ring

/-- Inversion of the jump factor `1 + μ(t) ·` across `circleNeg`: when `1 + μ(t)p(t) ≠ 0`,
`1 + μ(t)(⊖p)(t) = (1 + μ(t)p(t))⁻¹`. -/
theorem one_add_mu_mul_circleNeg {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) :
    1 + T.mu t * T.circleNeg p t = (1 + T.mu t * p t)⁻¹ := by
  rw [circleNeg_apply, inv_eq_one_div]
  field_simp
  ring

/-- Explicit quotient formula for Hilger circle subtraction: when `1 + μ(t)q(t) ≠ 0`,
`(p ⊖ q)(t) = (p(t) - q(t)) / (1 + μ(t)q(t))`. -/
theorem circleSub_eq_div {T : TimeScale} {p q : ℝ → ℝ} {t : ℝ}
    (hq : 1 + T.mu t * q t ≠ 0) :
    T.circleSub p q t = (p t - q t) / (1 + T.mu t * q t) := by
  have hq' : 1 + q t * T.mu t ≠ 0 := by rwa [mul_comm]
  rw [circleSub_apply, circleAdd_apply, circleNeg_apply]
  field_simp
  ring

/-- Hilger circle addition is commutative. -/
theorem circleAdd_comm (T : TimeScale) (p q : ℝ → ℝ) :
    T.circleAdd p q = T.circleAdd q p := by
  ext t
  simp only [circleAdd_apply]
  ring

/-- Hilger circle addition is associative. -/
theorem circleAdd_assoc (T : TimeScale) (p q r : ℝ → ℝ) :
    T.circleAdd (T.circleAdd p q) r = T.circleAdd p (T.circleAdd q r) := by
  ext t
  simp only [circleAdd_apply]
  ring

/-- `0` is a right identity for Hilger circle addition. -/
@[simp] theorem circleAdd_zero (T : TimeScale) (p : ℝ → ℝ) : T.circleAdd p 0 = p := by
  ext t; simp

/-- `0` is a left identity for Hilger circle addition. -/
@[simp] theorem zero_circleAdd (T : TimeScale) (p : ℝ → ℝ) : T.circleAdd 0 p = p := by
  ext t; simp

/-- Hilger circle minus maps `0` to `0`. -/
@[simp] theorem circleNeg_zero (T : TimeScale) : T.circleNeg 0 = 0 := by
  ext t; simp [circleNeg_apply]

/-- Subtracting `0` via `circleSub` leaves `p` unchanged. -/
@[simp] theorem circleSub_zero (T : TimeScale) (p : ℝ → ℝ) : T.circleSub p 0 = p := by
  rw [circleSub_def, circleNeg_zero, circleAdd_zero]

/-- Pointwise right inverse law `(p ⊕ (⊖p))(t) = 0` when `1 + μ(t)p(t) ≠ 0`. -/
theorem circleAdd_circleNeg_of_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) : T.circleAdd p (T.circleNeg p) t = 0 := by
  rw [← circleSub_apply, circleSub_eq_div hp, sub_self, zero_div]

/-- Pointwise left inverse law `((⊖p) ⊕ p)(t) = 0` when `1 + μ(t)p(t) ≠ 0`. -/
theorem circleNeg_circleAdd_of_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) : T.circleAdd (T.circleNeg p) p t = 0 := by
  rw [circleAdd_comm, circleAdd_circleNeg_of_ne_zero hp]

/-- Pointwise involution `(⊖(⊖p))(t) = p(t)` when `1 + μ(t)p(t) ≠ 0`. -/
theorem circleNeg_circleNeg_of_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) : T.circleNeg (T.circleNeg p) t = p t := by
  have hp' : 1 + p t * T.mu t ≠ 0 := by rwa [mul_comm]
  rw [circleNeg_apply, one_add_mu_mul_circleNeg hp, circleNeg_apply]
  field_simp

/-- Pointwise circle-minus homomorphism `(⊖(p ⊕ q))(t) = ((⊖p) ⊕ (⊖q))(t)` when
`1 + μ(t)p(t) ≠ 0` and `1 + μ(t)q(t) ≠ 0`. -/
theorem circleNeg_add_distrib {T : TimeScale} {p q : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) (hq : 1 + T.mu t * q t ≠ 0) :
    T.circleNeg (T.circleAdd p q) t = T.circleAdd (T.circleNeg p) (T.circleNeg q) t := by
  have hp' : 1 + p t * T.mu t ≠ 0 := by rwa [mul_comm]
  have hq' : 1 + q t * T.mu t ≠ 0 := by rwa [mul_comm]
  rw [circleNeg_apply, one_add_mu_mul_circleAdd]
  simp only [circleAdd_apply, circleNeg_apply]
  field_simp
  ring

private lemma tendsto_mu_left {T : TimeScale} {t : ℝ} (ht : t ∈ T) :
    Filter.Tendsto T.mu (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds 0) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun s ⟨hsT, hst⟩ hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h0 : 0 ≤ T.mu s := T.mu_nonneg s
  have hle : T.mu s ≤ t - s := by
    rw [mu_def]
    linarith [T.sigma_le_of_lt ht hst]
  exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hd).1]⟩

private lemma tendsto_one_add_mu_mul_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRdContinuous p) {t : ℝ} (hld : T.IsLeftDense t) :
    Filter.Tendsto (fun τ ↦ 1 + T.mu τ * p τ)
      (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds 1) := by
  have ht : t ∈ T := (isLeftDense_iff.mp hld).1
  rcases hp.exists_tendsto_left hld with ⟨Lp, hLp⟩
  simpa using tendsto_const_nhds.add ((tendsto_mu_left ht).mul hLp)

private lemma isRdContinuous_one_add_mu_mul {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRdContinuous p) : T.IsRdContinuous (fun t ↦ 1 + T.mu t * p t) :=
  (isRdContinuous_const T 1).add ((isRdContinuous_mu T).mul hp)

/-- The regressive space `ℛ(𝕋, ℝ)` is closed under Hilger circle addition `circleAdd`. -/
theorem IsRegressive.circleAdd {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q) :
    T.IsRegressive (T.circleAdd p q) := by
  refine ⟨(hp.1.add hq.1).add (((isRdContinuous_mu T).mul hp.1).mul hq.1), fun t ht ↦ ?_⟩
  rw [one_add_mu_mul_circleAdd]
  exact mul_ne_zero (hp.2 t ht) (hq.2 t ht)

/-- The regressive space `ℛ(𝕋, ℝ)` is closed under Hilger circle minus `circleNeg`. -/
theorem IsRegressive.circleNeg {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) : T.IsRegressive (T.circleNeg p) := by
  refine ⟨hp.1.neg.div (isRdContinuous_one_add_mu_mul hp.1) hp.2 fun t _ hld ↦
    ⟨1, one_ne_zero, tendsto_one_add_mu_mul_left hp.1 hld⟩, fun t ht ↦ ?_⟩
  rw [one_add_mu_mul_circleNeg (hp.2 t ht)]
  exact inv_ne_zero (hp.2 t ht)

/-- The regressive space `ℛ(𝕋, ℝ)` is closed under Hilger circle subtraction `circleSub`. -/
theorem IsRegressive.circleSub {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q) :
    T.IsRegressive (T.circleSub p q) :=
  hp.circleAdd hq.circleNeg

/-- The positively regressive subgroup `ℛ⁺(𝕋, ℝ)` is closed under `circleAdd`. -/
theorem IsPosRegressive.circleAdd {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (hq : T.IsPosRegressive q) :
    T.IsPosRegressive (T.circleAdd p q) := by
  refine ⟨(hp.isRegressive.circleAdd hq.isRegressive).isRdContinuous, fun t ht ↦ ?_⟩
  rw [one_add_mu_mul_circleAdd]
  exact mul_pos (hp.2 t ht) (hq.2 t ht)

/-- The positively regressive subgroup `ℛ⁺(𝕋, ℝ)` is closed under `circleNeg`. -/
theorem IsPosRegressive.circleNeg {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) : T.IsPosRegressive (T.circleNeg p) := by
  refine ⟨hp.isRegressive.circleNeg.isRdContinuous, fun t ht ↦ ?_⟩
  rw [one_add_mu_mul_circleNeg (hp.2 t ht).ne']
  exact inv_pos.mpr (hp.2 t ht)

/-- The positively regressive subgroup `ℛ⁺(𝕋, ℝ)` is closed under `circleSub`. -/
theorem IsPosRegressive.circleSub {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (hq : T.IsPosRegressive q) :
    T.IsPosRegressive (T.circleSub p q) :=
  hp.circleAdd hq.circleNeg

/-! ### 3. Real modulus cylinder transform -/

/-- The real modulus cylinder transform `ξ^re_μ(p)(t)`: equals `p(t)` when `μ(t) = 0` and
`Real.log |1 + μ(t) p(t)| / μ(t)` when `μ(t) ≠ 0`. -/
@[expose] noncomputable def cylRe (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if T.mu t = 0 then p t else Real.log |1 + T.mu t * p t| / T.mu t

/-- Explicit unfolding of `TimeScale.cylRe`. -/
theorem cylRe_def (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    T.cylRe p t = if T.mu t = 0 then p t else Real.log |1 + T.mu t * p t| / T.mu t := rfl

/-- When `T.mu t = 0`, `T.cylRe p t = p t`. -/
theorem cylRe_of_mu_eq_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ} (hμ : T.mu t = 0) :
    T.cylRe p t = p t := by
  simp [cylRe_def, hμ]

/-- When `T.mu t ≠ 0`, `T.cylRe p t = Real.log |1 + T.mu t * p t| / T.mu t`. -/
theorem cylRe_of_mu_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ} (hμ : T.mu t ≠ 0) :
    T.cylRe p t = Real.log |1 + T.mu t * p t| / T.mu t := by
  simp [cylRe_def, hμ]

/-- When `0 < T.mu t`, `T.cylRe p t = Real.log |1 + T.mu t * p t| / T.mu t`. -/
theorem cylRe_of_mu_pos {T : TimeScale} {p : ℝ → ℝ} {t : ℝ} (hμ : 0 < T.mu t) :
    T.cylRe p t = Real.log |1 + T.mu t * p t| / T.mu t :=
  cylRe_of_mu_ne_zero hμ.ne'

/-- The real modulus cylinder transform of `0` is identically `0`. -/
@[simp] theorem cylRe_zero (T : TimeScale) : T.cylRe 0 = 0 := by
  ext t; by_cases hμ : T.mu t = 0 <;> simp [cylRe_def, hμ]

/-- On `TimeScale.real`, `real.cylRe p = p` identically. -/
theorem cylRe_real (p : ℝ → ℝ) : real.cylRe p = p :=
  funext fun t ↦ cylRe_of_mu_eq_zero (mu_real t)

/-- Congruence of `T.cylRe` along `T` under `Set.EqOn`. -/
theorem eqOn_cylRe {T : TimeScale} {p q : ℝ → ℝ} (h : Set.EqOn p q (T : Set ℝ)) :
    Set.EqOn (T.cylRe p) (T.cylRe q) (T : Set ℝ) := fun t ht ↦ by
  simp only [cylRe_def, h ht]

/-- Exponential jump recovery: whenever `1 + μ(t)p(t) ≠ 0`,
`Real.exp (μ(t) * ξ^re_μ(p)(t)) = |1 + μ(t)p(t)|`. -/
theorem exp_mu_mul_cylRe {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) :
    Real.exp (T.mu t * T.cylRe p t) = |1 + T.mu t * p t| := by
  by_cases hμ : T.mu t = 0
  · simp [cylRe_of_mu_eq_zero hμ, hμ]
  · rw [cylRe_of_mu_ne_zero hμ, mul_div_cancel₀ _ hμ, Real.exp_log (abs_pos.mpr hp)]

/-- Pointwise logarithm-group additivity of `cylRe` across `circleAdd`: when `1 + μ(t)p(t) ≠ 0`
and `1 + μ(t)q(t) ≠ 0`, `ξ^re_μ(p ⊕ q)(t) = ξ^re_μ(p)(t) + ξ^re_μ(q)(t)`. -/
theorem cylRe_circleAdd_of_ne_zero {T : TimeScale} {p q : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) (hq : 1 + T.mu t * q t ≠ 0) :
    T.cylRe (T.circleAdd p q) t = T.cylRe p t + T.cylRe q t := by
  by_cases hμ : T.mu t = 0
  · simp [cylRe_of_mu_eq_zero hμ, hμ]
  · rw [cylRe_of_mu_ne_zero hμ, cylRe_of_mu_ne_zero hμ, cylRe_of_mu_ne_zero hμ,
      one_add_mu_mul_circleAdd, abs_mul,
      Real.log_mul (abs_ne_zero.mpr hp) (abs_ne_zero.mpr hq), add_div]

/-- Pointwise logarithm-group inversion of `cylRe` across `circleNeg`: when `1 + μ(t)p(t) ≠ 0`,
`ξ^re_μ(⊖p)(t) = -ξ^re_μ(p)(t)`. -/
theorem cylRe_circleNeg_of_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) :
    T.cylRe (T.circleNeg p) t = -T.cylRe p t := by
  by_cases hμ : T.mu t = 0
  · simp [cylRe_of_mu_eq_zero hμ, circleNeg_apply, hμ]
  · rw [cylRe_of_mu_ne_zero hμ, cylRe_of_mu_ne_zero hμ, one_add_mu_mul_circleNeg hp,
      abs_inv, Real.log_inv, neg_div]

/-- Pointwise logarithm-group subtraction of `cylRe` across `circleSub`: when `1 + μ(t)p(t) ≠ 0`
and `1 + μ(t)q(t) ≠ 0`, `ξ^re_μ(p ⊖ q)(t) = ξ^re_μ(p)(t) - ξ^re_μ(q)(t)`. -/
theorem cylRe_circleSub_of_ne_zero {T : TimeScale} {p q : ℝ → ℝ} {t : ℝ}
    (hp : 1 + T.mu t * p t ≠ 0) (hq : 1 + T.mu t * q t ≠ 0) :
    T.cylRe (T.circleSub p q) t = T.cylRe p t - T.cylRe q t := by
  have hq' : 1 + T.mu t * T.circleNeg q t ≠ 0 := by
    rw [one_add_mu_mul_circleNeg hq]
    exact inv_ne_zero hq
  rw [circleSub_def, cylRe_circleAdd_of_ne_zero hp hq', cylRe_circleNeg_of_ne_zero hq,
    sub_eq_add_neg]

private noncomputable def logSlopeAux (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.log |1 + u| / u

private lemma cylRe_eq_mul_logSlopeAux (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    T.cylRe p t = p t * logSlopeAux (T.mu t * p t) := by
  by_cases hμ : T.mu t = 0
  · simp [cylRe_def, logSlopeAux, hμ]
  · by_cases hp : p t = 0
    · simp [cylRe_def, logSlopeAux, hμ, hp]
    · have hprod : T.mu t * p t ≠ 0 := mul_ne_zero hμ hp
      simp only [cylRe_of_mu_ne_zero hμ, logSlopeAux, hprod, ↓reduceIte]
      field_simp

private lemma continuousAt_logSlopeAux_zero : ContinuousAt logSlopeAux 0 := by
  have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  have hlim : Filter.Tendsto (fun u : ℝ ↦ Real.log |1 + u| / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [Real.log_abs, div_eq_inv_mul] using hslope
  rw [continuousAt_iff_punctured_nhds, show logSlopeAux 0 = 1 by simp [logSlopeAux]]
  exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
    simp [logSlopeAux, Set.mem_compl_singleton_iff.mp hu])

/-- Right-dense continuity is preserved by the real modulus cylinder transform `T.cylRe`. -/
theorem IsRdContinuous.cylRe {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRdContinuous p) : T.IsRdContinuous (T.cylRe p) := by
  have hfac : T.cylRe p = fun t ↦ p t * logSlopeAux (T.mu t * p t) :=
    funext (cylRe_eq_mul_logSlopeAux T p)
  rw [hfac]
  refine ⟨fun t ht hσ ↦ ?_, fun t ht hld ↦ ?_⟩
  · have hμ0 : T.mu t = 0 := mu_eq_zero_iff.mpr hσ
    have hu : ContinuousWithinAt (fun τ ↦ T.mu τ * p τ) (T : Set ℝ) t :=
      ((isRdContinuous_mu T).1 t ht hσ).mul (hp.1 t ht hσ)
    have hcomp : ContinuousWithinAt (fun τ ↦ logSlopeAux (T.mu τ * p τ)) (T : Set ℝ) t := by
      have hc : ContinuousAt logSlopeAux (T.mu t * p t) := by
        simpa [hμ0] using continuousAt_logSlopeAux_zero
      exact ContinuousAt.comp_continuousWithinAt (f := fun τ ↦ T.mu τ * p τ) hc hu
    exact (hp.1 t ht hσ).mul hcomp
  · rcases hp.2 t ht hld with ⟨Lp, hLp⟩
    have hu : Filter.Tendsto (fun τ ↦ T.mu τ * p τ)
        (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds 0) := by
      simpa using (tendsto_mu_left ht).mul hLp
    have h0 : logSlopeAux 0 = 1 := by simp [logSlopeAux]
    have hcomp : Filter.Tendsto (fun τ ↦ logSlopeAux (T.mu τ * p τ))
        (nhdsWithin t ((T : Set ℝ) ∩ Set.Iio t)) (nhds 1) :=
      h0 ▸ continuousAt_logSlopeAux_zero.tendsto.comp hu
    exact ⟨Lp, by simpa using hLp.mul hcomp⟩

/-- For every regressive function `p ∈ ℛ(𝕋, ℝ)`, its real modulus cylinder transform `T.cylRe p`
belongs to `C_rd(𝕋)`. -/
theorem IsRegressive.isRdContinuous_cylRe {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) : T.IsRdContinuous (T.cylRe p) :=
  hp.isRdContinuous.cylRe

/-! ### 4. Negative-jump set, sign count, finiteness, and sign-factor identities -/

/-- The negative-jump set `N_p(t, s) = {τ ∈ [min(s, t), max(s, t))_𝕋 | 1 + μ(τ)p(τ) < 0}`. -/
@[expose] def negJumpSet (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : Set ℝ :=
  {τ ∈ T.ico (min s t) (max s t) | 1 + T.mu τ * p τ < 0}

/-- Explicit unfolding of `TimeScale.negJumpSet`. -/
theorem negJumpSet_def (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.negJumpSet p t s = {τ ∈ T.ico (min s t) (max s t) | 1 + T.mu τ * p τ < 0} := rfl

/-- Membership characterization for `TimeScale.negJumpSet`. -/
@[simp, grind =] theorem mem_negJumpSet_iff {T : TimeScale} {p : ℝ → ℝ} {t s τ : ℝ} :
    τ ∈ T.negJumpSet p t s ↔ τ ∈ T.ico (min s t) (max s t) ∧ 1 + T.mu τ * p τ < 0 := Iff.rfl

/-- At equal endpoints `t = s`, `T.negJumpSet p t t` is empty. -/
@[simp] theorem negJumpSet_self (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    T.negJumpSet p t t = ∅ := by simp [negJumpSet_def]

/-- `T.negJumpSet p t s` is symmetric in `t` and `s`. -/
theorem negJumpSet_swap (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.negJumpSet p t s = T.negJumpSet p s t := by
  simp only [negJumpSet_def, min_comm, max_comm]

/-- When `s ≤ t`, `T.negJumpSet p t s = {τ ∈ T.ico s t | 1 + T.mu τ * p τ < 0}`. -/
theorem negJumpSet_of_le {T : TimeScale} {p : ℝ → ℝ} {t s : ℝ} (hst : s ≤ t) :
    T.negJumpSet p t s = {τ ∈ T.ico s t | 1 + T.mu τ * p τ < 0} := by
  rw [negJumpSet_def, min_eq_left hst, max_eq_right hst]

/-- For a positively regressive function `p`, `T.negJumpSet p t s` is always empty. -/
theorem negJumpSet_eq_empty_of_isPosRegressive {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (t s : ℝ) : T.negJumpSet p t s = ∅ :=
  eq_empty_of_forall_notMem fun τ hτ ↦ (hp.2 τ hτ.1.1).not_gt hτ.2

/-- Subinterval invariance of `negJumpSet`: for `t, s ∈ [a, b]`, `negJumpSet` on
`T.subinterval a b ha hb hab` coincides with `T.negJumpSet p t s`. -/
theorem negJumpSet_subinterval_eq {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (p : ℝ → ℝ) {t s : ℝ}
    (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    (T.subinterval a b ha hb hab).negJumpSet p t s = T.negJumpSet p t s := by
  ext τ
  have hmin : a ≤ min s t := le_min hs.1 ht.1
  have hmax : max s t ≤ b := max_le hs.2 ht.2
  simp only [mem_negJumpSet_iff, mem_ico_iff, mem_subinterval_iff]
  constructor
  · rintro ⟨⟨⟨hτT, haτ, _⟩, h1, h2⟩, hneg⟩
    rw [mu_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨hτT, haτ, h2.trans_le hmax⟩)] at hneg
    exact ⟨⟨hτT, h1, h2⟩, hneg⟩
  · rintro ⟨⟨hτT, h1, h2⟩, hneg⟩
    have haτ : a ≤ τ := hmin.trans h1
    have hτb : τ < b := h2.trans_le hmax
    refine ⟨⟨⟨hτT, haτ, hτb.le⟩, h1, h2⟩, ?_⟩
    rwa [mu_subinterval_of_lt ha hb hab (mem_ico_iff.mpr ⟨hτT, haτ, hτb⟩)]

/-- The negative-jump sign count `n_p(t, s) = |N_p(t, s)|`. -/
@[expose] noncomputable def negJumpCount (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℕ :=
  (T.negJumpSet p t s).ncard

/-- Explicit unfolding of `TimeScale.negJumpCount`. -/
theorem negJumpCount_def (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.negJumpCount p t s = (T.negJumpSet p t s).ncard := rfl

/-- At equal endpoints `t = s`, `T.negJumpCount p t t = 0`. -/
@[simp] theorem negJumpCount_self (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    T.negJumpCount p t t = 0 := by simp [negJumpCount_def]

/-- `T.negJumpCount p t s` is symmetric in `t` and `s`. -/
theorem negJumpCount_swap (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.negJumpCount p t s = T.negJumpCount p s t := by
  rw [negJumpCount_def, negJumpCount_def, negJumpSet_swap]

/-- For a positively regressive function `p`, `T.negJumpCount p t s = 0` for all `t, s`. -/
theorem negJumpCount_eq_zero_of_isPosRegressive {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (t s : ℝ) : T.negJumpCount p t s = 0 := by
  rw [negJumpCount_def, negJumpSet_eq_empty_of_isPosRegressive hp, Set.ncard_empty]

/-- Subinterval invariance of `negJumpCount` for `t, s ∈ [a, b]`. -/
theorem negJumpCount_subinterval_eq {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (p : ℝ → ℝ) {t s : ℝ}
    (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    (T.subinterval a b ha hb hab).negJumpCount p t s = T.negJumpCount p t s := by
  rw [negJumpCount_def, negJumpCount_def, negJumpSet_subinterval_eq ha hb hab p ht hs]

/-- Local positivity near `μ(t) = 0`: if `p` is regressive on `T` and `t ∈ T` satisfies
`T.mu t = 0`, then `1 + T.mu τ * p τ > 0` for all `τ ∈ T` sufficiently close to `t`. -/
theorem IsRegressive.exists_ball_one_add_mu_mul_pos_of_mu_eq_zero {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t : ℝ} (ht : t ∈ T) (hμ : T.mu t = 0) :
    ∃ δ > 0, ∀ τ ∈ T, |τ - t| < δ → 0 < 1 + T.mu τ * p τ := by
  have hσ : T.sigma t = t := mu_eq_zero_iff.mp hμ
  have hc : ContinuousWithinAt (fun τ ↦ 1 + T.mu τ * p τ) (T : Set ℝ) t :=
    (isRdContinuous_one_add_mu_mul hp.1).1 t ht hσ
  rcases Metric.continuousWithinAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun τ hτ hd ↦ ?_⟩
  have hdist := hb hτ (by rwa [Real.dist_eq])
  rw [Real.dist_eq, hμ, zero_mul, add_zero] at hdist
  linarith [(abs_lt.mp hdist).1]

/-- Local left-sided positivity: if `p` is regressive on `T` and `t` is left-dense in `T`, then
`1 + T.mu τ * p τ > 0` for all `τ ∈ T` in a left punctured neighborhood `(t - δ, t)`. -/
theorem IsRegressive.exists_left_one_add_mu_mul_pos {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t : ℝ} (hld : T.IsLeftDense t) :
    ∃ δ > 0, ∀ τ ∈ T, t - δ < τ → τ < t → 0 < 1 + T.mu τ * p τ := by
  rcases Metric.tendsto_nhdsWithin_nhds.mp (tendsto_one_add_mu_mul_left hp.1 hld)
      (1 / 2) (by norm_num) with ⟨δ, hδ, hb⟩
  refine ⟨δ, hδ, fun τ hτ hlow hhi ↦ ?_⟩
  have hd : dist τ t < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdist := hb ⟨hτ, hhi⟩ hd
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).1]

/-- Finiteness of the negative-jump set: for `p ∈ ℛ(𝕋, ℝ)` and `t, s ∈ T`,
`T.negJumpSet p t s` is finite. -/
theorem IsRegressive.finite_negJumpSet {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    (T.negJumpSet p t s).Finite := by
  have ha : min s t ∈ T := (min_choice s t).elim (fun h ↦ h.symm ▸ hs) (fun h ↦ h.symm ▸ ht)
  have hb : max s t ∈ T := (max_choice s t).elim (fun h ↦ h.symm ▸ hs) (fun h ↦ h.symm ▸ ht)
  let a := min s t
  let b := max s t
  rcases hp.1.exists_abs_le_icc ha hb min_le_max with ⟨M, hM0, hM⟩
  have hM1 : 0 < M + 1 := by linarith
  have hgap : ∀ τ ∈ T.negJumpSet p t s, 1 < T.mu τ * (M + 1) := by
    intro τ hτ
    have hτIcc : τ ∈ T.icc a b := T.ico_subset_icc a b hτ.1
    have hpM : |p τ| ≤ M := hM τ hτIcc
    have hμ0 : 0 ≤ T.mu τ := T.mu_nonneg τ
    have h1 : 1 < -(T.mu τ * p τ) := by linarith [hτ.2]
    have h2 : -(T.mu τ * p τ) ≤ T.mu τ * |p τ| := by
      have := le_abs_self (-(T.mu τ * p τ))
      rwa [abs_neg, abs_mul, abs_of_nonneg hμ0] at this
    have h3 : T.mu τ * |p τ| ≤ T.mu τ * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    exact h1.trans_le (h2.trans h3)
  let g : ℝ → ℤ := fun τ ↦ ⌊(τ - a) * (M + 1)⌋
  have hmaps : Set.MapsTo g (T.negJumpSet p t s) (Set.Icc 0 ⌊(b - a) * (M + 1)⌋) := by
    intro τ hτ
    rcases mem_ico_iff.mp hτ.1 with ⟨-, haτ, hτb⟩
    exact ⟨Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr haτ) hM1.le),
      Int.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hτb.le a) hM1.le)⟩
  have hlt_floor : ∀ τ₁ ∈ T.negJumpSet p t s, ∀ τ₂ ∈ T.negJumpSet p t s,
      τ₁ < τ₂ → g τ₁ < g τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    have hσle : T.mu τ₁ ≤ τ₂ - τ₁ := by
      rw [mu_def]
      linarith [T.sigma_le_of_lt (mem_ico_iff.mp hτ₂.1).1 hlt]
    have hstep : (τ₁ - a) * (M + 1) + 1 ≤ (τ₂ - a) * (M + 1) := by
      have hmul : T.mu τ₁ * (M + 1) ≤ (τ₂ - τ₁) * (M + 1) :=
        mul_le_mul_of_nonneg_right hσle hM1.le
      linarith [hgap τ₁ hτ₁]
    have hfl : g τ₁ + 1 ≤ g τ₂ := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono hstep
    omega
  have hinj : Set.InjOn g (T.negJumpSet p t s) := fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
    rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
    · exact absurd heq (hlt_floor τ₁ hτ₁ τ₂ hτ₂ hlt).ne
    · rfl
    · exact absurd heq.symm (hlt_floor τ₂ hτ₂ τ₁ hτ₁ hgt).ne
  exact (Set.finite_Icc (0 : ℤ) ⌊(b - a) * (M + 1)⌋).of_injOn hmaps hinj

/-- Ordered additivity of `negJumpCount` across `s ≤ r ≤ t` in `T`. -/
theorem IsRegressive.negJumpCount_add_of_le {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {s r t : ℝ} (hs : s ∈ T) (hr : r ∈ T) (ht : t ∈ T)
    (hsr : s ≤ r) (hrt : r ≤ t) :
    T.negJumpCount p r s + T.negJumpCount p t r = T.negJumpCount p t s := by
  have hunion : T.negJumpSet p r s ∪ T.negJumpSet p t r = T.negJumpSet p t s := by
    rw [negJumpSet_of_le hsr, negJumpSet_of_le hrt, negJumpSet_of_le (hsr.trans hrt)]
    ext τ
    simp only [Set.mem_union, mem_ofPred, mem_ico_iff]
    constructor
    · rintro (⟨⟨hτT, hsτ, hτr⟩, hneg⟩ | ⟨⟨hτT, hrτ, hτt⟩, hneg⟩)
      · exact ⟨⟨hτT, hsτ, hτr.trans_le hrt⟩, hneg⟩
      · exact ⟨⟨hτT, hsr.trans hrτ, hτt⟩, hneg⟩
    · rintro ⟨⟨hτT, hsτ, hτt⟩, hneg⟩
      rcases lt_or_ge τ r with hτr | hrτ
      · exact Or.inl ⟨⟨hτT, hsτ, hτr⟩, hneg⟩
      · exact Or.inr ⟨⟨hτT, hrτ, hτt⟩, hneg⟩
  have hdisj : Disjoint (T.negJumpSet p r s) (T.negJumpSet p t r) := by
    rw [Set.disjoint_left, negJumpSet_of_le hsr, negJumpSet_of_le hrt]
    exact fun τ h1 h2 ↦ (mem_ico_iff.mp h1.1).2.2.not_ge (mem_ico_iff.mp h2.1).2.1
  rw [negJumpCount_def, negJumpCount_def, negJumpCount_def, ← hunion,
    Set.ncard_union_eq hdisj (hp.finite_negJumpSet hr hs) (hp.finite_negJumpSet ht hr)]

/-- Single-jump sign identity: at `t ∈ T` with `1 + μ(t)p(t) ≠ 0`,
`(-1) ^ n_p(σ(t), t) * |1 + μ(t)p(t)| = 1 + μ(t)p(t)`. -/
theorem neg_one_pow_negJumpCount_sigma {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ T) (hp : 1 + T.mu t * p t ≠ 0) :
    (-1 : ℝ) ^ T.negJumpCount p (T.sigma t) t * |1 + T.mu t * p t| = 1 + T.mu t * p t := by
  rcases eq_or_lt_of_le (T.le_sigma t) with hσ | hrs
  · have hμ0 : T.mu t = 0 := mu_eq_zero_iff.mpr hσ.symm
    rw [← hσ, negJumpCount_self, hμ0]
    norm_num
  · have hset : T.negJumpSet p (T.sigma t) t =
        {τ ∈ ({t} : Set ℝ) | 1 + T.mu τ * p τ < 0} := by
      rw [negJumpSet_of_le hrs.le, ico_sigma_self ht hrs]
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · have hsingleton : T.negJumpSet p (T.sigma t) t = {t} := by
        ext τ
        simp only [hset, mem_ofPred, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ hneg⟩⟩
      rw [negJumpCount_def, hsingleton, Set.ncard_singleton, pow_one, abs_of_neg hneg]
      ring
    · have hempty : T.negJumpSet p (T.sigma t) t = ∅ := by
        ext τ
        simp only [hset, mem_ofPred, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        exact ⟨fun ⟨h, hn⟩ ↦ (h ▸ hn).not_gt hpos, False.elim⟩
      rw [negJumpCount_def, hempty, Set.ncard_empty, pow_zero, one_mul, abs_of_pos hpos]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- Multiplicative cocycle law for the sign factor `(-1) ^ n_p(t, s)` across any three points
`t, r, s ∈ T`. -/
theorem IsRegressive.neg_one_pow_negJumpCount_mul {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t r s : ℝ} (ht : t ∈ T) (hr : r ∈ T) (hs : s ∈ T) :
    (-1 : ℝ) ^ T.negJumpCount p t r * (-1 : ℝ) ^ T.negJumpCount p r s =
      (-1 : ℝ) ^ T.negJumpCount p t s := by
  have hle_case : ∀ {u v : ℝ}, u ∈ T → v ∈ T → v ≤ u →
      (-1 : ℝ) ^ T.negJumpCount p u r * (-1 : ℝ) ^ T.negJumpCount p r v =
        (-1 : ℝ) ^ T.negJumpCount p u v := by
    intro u v hu hv hvu
    have hord : ∀ {a b c : ℝ}, a ∈ T → b ∈ T → c ∈ T → a ≤ b → b ≤ c →
        (-1 : ℝ) ^ T.negJumpCount p c a =
          (-1 : ℝ) ^ T.negJumpCount p c b * (-1 : ℝ) ^ T.negJumpCount p b a := by
      intro a b c ha hb hc hab hbc
      rw [← hp.negJumpCount_add_of_le ha hb hc hab hbc, pow_add, mul_comm]
    rcases le_total r v with hrv | hvr
    · rw [hord hr hv hu hrv hvu, negJumpCount_swap T p r v, mul_assoc,
        neg_one_pow_mul_self, mul_one]
    · rcases le_total r u with hru | hur
      · exact (hord hv hr hu hvr hru).symm
      · rw [hord hv hu hr hvu hur, negJumpCount_swap T p u r, ← mul_assoc,
          neg_one_pow_mul_self, one_mul]
  rcases le_total s t with hst | hts
  · exact hle_case ht hs hst
  · rw [mul_comm, negJumpCount_swap T p r s, negJumpCount_swap T p t r,
      negJumpCount_swap T p t s]
    exact hle_case hs ht hts

/-- Circle-addition homomorphism for the sign factor `(-1) ^ n_p(t, s)`: for `p, q ∈ ℛ(𝕋, ℝ)` and
`t, s ∈ T`, `(-1) ^ n_{p ⊕ q}(t, s) = (-1) ^ n_p(t, s) * (-1) ^ n_q(t, s)`. -/
theorem IsRegressive.neg_one_pow_negJumpCount_circleAdd {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    (-1 : ℝ) ^ T.negJumpCount (T.circleAdd p q) t s =
      (-1 : ℝ) ^ T.negJumpCount p t s * (-1 : ℝ) ^ T.negJumpCount q t s := by
  let A := T.negJumpSet p t s
  let B := T.negJumpSet q t s
  let C := T.negJumpSet (T.circleAdd p q) t s
  have hA : A.Finite := hp.finite_negJumpSet ht hs
  have hB : B.Finite := hq.finite_negJumpSet ht hs
  have hsymm : C = (A \ B) ∪ (B \ A) := by
    ext τ
    simp only [C, A, B, mem_negJumpSet_iff, Set.mem_union, Set.mem_sdiff,
      one_add_mu_mul_circleAdd, mul_neg_iff]
    constructor
    · rintro ⟨hτ, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact Or.inr ⟨⟨hτ, h2⟩, fun ⟨_, ha⟩ ↦ h1.not_gt ha⟩
      · exact Or.inl ⟨⟨hτ, h1⟩, fun ⟨_, hb⟩ ↦ h2.not_gt hb⟩
    · rintro (⟨⟨hτ, ha⟩, hnb⟩ | ⟨⟨hτ, hb⟩, hna⟩)
      · have hqb : 0 < 1 + T.mu τ * q τ :=
          (lt_or_gt_of_ne (hq.2 τ (mem_ico_iff.mp hτ).1)).resolve_left fun hqneg ↦
            hnb ⟨hτ, hqneg⟩
        exact ⟨hτ, Or.inr ⟨ha, hqb⟩⟩
      · have hpa : 0 < 1 + T.mu τ * p τ :=
          (lt_or_gt_of_ne (hp.2 τ (mem_ico_iff.mp hτ).1)).resolve_left fun hpneg ↦
            hna ⟨hτ, hpneg⟩
        exact ⟨hτ, Or.inl ⟨hpa, hb⟩⟩
  have hA_card : A.ncard = (A \ B).ncard + (A ∩ B).ncard := by
    rw [← Set.ncard_union_eq disjoint_sdiff_inter hA.sdiff (hA.inter_of_left B),
      Set.sdiff_union_inter]
  have hB_card : B.ncard = (B \ A).ncard + (A ∩ B).ncard := by
    have hdisj : Disjoint (B \ A) (A ∩ B) := by
      rw [Set.inter_comm]
      exact disjoint_sdiff_inter
    have hunion : (B \ A) ∪ (A ∩ B) = B := by
      rw [Set.inter_comm]
      exact Set.sdiff_union_inter B A
    rw [← Set.ncard_union_eq hdisj hB.sdiff (hA.inter_of_left B), hunion]
  have hC_card : C.ncard = (A \ B).ncard + (B \ A).ncard := by
    rw [hsymm, Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]
  have hsum : A.ncard + B.ncard = C.ncard + 2 * (A ∩ B).ncard := by omega
  change (-1 : ℝ) ^ C.ncard = (-1 : ℝ) ^ A.ncard * (-1 : ℝ) ^ B.ncard
  rw [← pow_add, hsum, pow_add, pow_mul]
  norm_num

/-- Circle-minus invariance of `negJumpSet` when `1 + μ(τ)p(τ) ≠ 0` along
`[min(s, t), max(s, t))_𝕋`. -/
theorem negJumpSet_circleNeg {T : TimeScale} {p : ℝ → ℝ} {t s : ℝ}
    (hp : ∀ τ ∈ T.ico (min s t) (max s t), 1 + T.mu τ * p τ ≠ 0) :
    T.negJumpSet (T.circleNeg p) t s = T.negJumpSet p t s := by
  ext τ
  simp only [mem_negJumpSet_iff]
  refine and_congr_right fun hτ ↦ ?_
  rw [one_add_mu_mul_circleNeg (hp τ hτ), inv_lt_zero]

/-- Circle-minus invariance of `negJumpCount` when `1 + μ(τ)p(τ) ≠ 0` along
`[min(s, t), max(s, t))_𝕋`. -/
theorem negJumpCount_circleNeg {T : TimeScale} {p : ℝ → ℝ} {t s : ℝ}
    (hp : ∀ τ ∈ T.ico (min s t) (max s t), 1 + T.mu τ * p τ ≠ 0) :
    T.negJumpCount (T.circleNeg p) t s = T.negJumpCount p t s := by
  rw [negJumpCount_def, negJumpCount_def, negJumpSet_circleNeg hp]

/-- Circle-minus invariance of the sign factor `(-1) ^ n_p(t, s)` when `1 + μ(τ)p(τ) ≠ 0` along
`[min(s, t), max(s, t))_𝕋`. -/
theorem neg_one_pow_negJumpCount_circleNeg {T : TimeScale} {p : ℝ → ℝ} {t s : ℝ}
    (hp : ∀ τ ∈ T.ico (min s t) (max s t), 1 + T.mu τ * p τ ≠ 0) :
    (-1 : ℝ) ^ T.negJumpCount (T.circleNeg p) t s = (-1 : ℝ) ^ T.negJumpCount p t s := by
  rw [negJumpCount_circleNeg hp]

/-- Circle-minus invariance of the sign factor `(-1) ^ n_p(t, s)` for `p ∈ ℛ(𝕋, ℝ)`. -/
theorem IsRegressive.neg_one_pow_negJumpCount_circleNeg {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) (t s : ℝ) :
    (-1 : ℝ) ^ T.negJumpCount (T.circleNeg p) t s = (-1 : ℝ) ^ T.negJumpCount p t s :=
  TimeScale.neg_one_pow_negJumpCount_circleNeg fun τ hτ ↦ hp.2 τ (mem_ico_iff.mp hτ).1

/-- Circle-subtraction homomorphism for the sign factor `(-1) ^ n_{p ⊖ q}(t, s)`. -/
theorem IsRegressive.neg_one_pow_negJumpCount_circleSub {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    (-1 : ℝ) ^ T.negJumpCount (T.circleSub p q) t s =
      (-1 : ℝ) ^ T.negJumpCount p t s * (-1 : ℝ) ^ T.negJumpCount q t s := by
  rw [circleSub_def, hp.neg_one_pow_negJumpCount_circleAdd hq.circleNeg ht hs,
    hq.neg_one_pow_negJumpCount_circleNeg t s]

end PaperLib.Analysis.TimeScale
