module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Hyers–Ulam Stability of Additive and Logarithmic Functional Equations

Foundational Banach-space and real-analytic theory of **Hyers–Ulam stability** for additive,
multiplicative-to-additive, and logarithmic functional equations following Hyers (1941) and
Forti (1995). Working on arbitrary commutative semigroups without assuming an identity element or
inverses, we construct the canonical Hyers dyadic limit map `NormedSpace.hyersLim`, establish its
geometric convergence rate, additivity, uniform defect bound, and uniqueness among all additive maps
at bounded distance, transfer the theory to multiplicative commutative semigroups, and specialize to
real logarithmic functional equations on `(0, ∞)` (`Real.IsLogarithmicPos`) and `(0, 1)`
(`Real.IsLogarithmicIoo`) together with unique domain extension (`Real.extendLogarithmicIoo`),
boundedness rigidity, and sharpness witnesses.

## Main declarations

- `NormedSpace.hyersDouble`, `NormedSpace.hyersSeq`, `NormedSpace.hyersLim`,
  `NormedSpace.hyersAddHom`, `NormedSpace.cauchySeq_hyersSeq`, `NormedSpace.tendsto_hyersSeq`,
  `NormedSpace.norm_hyersSeq_sub_hyersLim_le`, `NormedSpace.norm_sub_hyersLim_le`,
  `NormedSpace.hyersLim_add`, `NormedSpace.eq_of_add_of_norm_sub_le`,
  `NormedSpace.eq_zero_of_add_of_norm_le`, `NormedSpace.eq_hyersLim_of_add_of_norm_sub_le`,
  `NormedSpace.hyers_ulam_stability_add`, `NormedSpace.hyers_ulam_stability_addHom`,
  `NormedSpace.hyers_ulam_stability_mul`:
  dyadic doubling, Hyers's stability theorem and uniqueness on commutative semigroups into real
  Banach spaces, and its multiplicative-to-additive counterpart.
- `Real.IsLogarithmicPos`, `Real.IsLogarithmicIoo`, `Real.isLogarithmicPos_iff`,
  `Real.isLogarithmicIoo_iff`, `Real.IsLogarithmicPos.isLogarithmicIoo`,
  `Real.IsLogarithmicPos.apply_one`, `Real.IsLogarithmicPos.apply_inv`,
  `Real.IsLogarithmicPos.apply_div`, `Real.IsLogarithmicPos.apply_pow`,
  `Real.IsLogarithmicPos.apply_zpow`:
  logarithmic functional equations on `(0, ∞)` and `(0, 1)` and their algebraic laws.
- `Real.exists_isLogarithmicPos_of_abs_mul_sub_le`,
  `Real.exists_isLogarithmicIoo_of_abs_mul_sub_le`:
  Hyers–Ulam stability and uniqueness for real logarithmic functions on `(0, ∞)` and `(0, 1)`.
- `Real.IsLogarithmicIoo.apply_pow`, `Real.extendLogarithmicIoo`,
  `Real.IsLogarithmicIoo.extendLogarithmicIoo_eq_on_Ioo`,
  `Real.IsLogarithmicIoo.isLogarithmicPos_extendLogarithmicIoo`,
  `Real.IsLogarithmicIoo.extendLogarithmicIoo_inv`,
  `Real.IsLogarithmicIoo.extendLogarithmicIoo_sub_eq`,
  `Real.IsLogarithmicPos.eq_extendLogarithmicIoo`,
  `Real.IsLogarithmicIoo.existsUnique_extension`,
  `Real.IsLogarithmicIoo.eq_zero_of_bdd`, `Real.IsLogarithmicPos.eq_zero_of_bdd`:
  unique extension of logarithmic functions from `(0, 1)` to `(0, ∞)` and boundedness rigidity.
- `Real.isLogarithmicPos_mul_log`, `Real.isLogarithmicIoo_mul_log`,
  `Real.not_exists_abs_mul_log_le_on_Ioo`, `Real.not_exists_abs_mul_log_le_of_pos`,
  `Real.not_isLogarithmicIoo_id`, `Real.not_isLogarithmicPos_id`,
  `Real.abs_log_add_sin_mul_sub_le`, `Real.log_add_sin_apply_one_mul_one_ne`,
  `Real.not_isLogarithmicPos_log_add_sin`, `Real.not_isLogarithmicIoo_log_add_sin`:
  positive, negative, and approximate-logarithmic sharpness witnesses.

## References

* Eszter Gselmann, *Recent results on the stability of the parametric fundamental equation of
  information*, arXiv:1307.0657 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace NormedSpace

/-! ### Iterated Doubling and Hyers's Stability Theorem on Commutative Semigroups -/

section HyersDouble

/-- Iterated dyadic doubling `d_n(x)` on a type equipped with `+`, defined recursively by
`hyersDouble 0 x = x` and `hyersDouble (n + 1) x = hyersDouble n x + hyersDouble n x` without
requiring a zero element. -/
def hyersDouble {S : Type*} [Add S] : ℕ → S → S
  | 0, x => x
  | n + 1, x => hyersDouble n x + hyersDouble n x

@[simp, grind =]
theorem hyersDouble_zero {S : Type*} [Add S] (x : S) : hyersDouble 0 x = x :=
  rfl

@[simp, grind =]
theorem hyersDouble_succ {S : Type*} [Add S] (n : ℕ) (x : S) :
    hyersDouble (n + 1) x = hyersDouble n x + hyersDouble n x :=
  rfl

/-- On an additive monoid, `hyersDouble n x` coincides with scalar multiplication `(2 ^ n) • x`. -/
theorem hyersDouble_eq_nsmul {S : Type*} [AddMonoid S] (n : ℕ) (x : S) :
    hyersDouble n x = (2 ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hyersDouble_succ, ih, pow_succ, mul_two, add_nsmul]

/-- On an additive commutative semigroup, iterated dyadic doubling distributes over addition:
`hyersDouble n (x + y) = hyersDouble n x + hyersDouble n y`. -/
theorem hyersDouble_add {S : Type*} [AddCommSemigroup S] (n : ℕ) (x y : S) :
    hyersDouble n (x + y) = hyersDouble n x + hyersDouble n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hyersDouble_succ, ih, add_add_add_comm, ← hyersDouble_succ, ← hyersDouble_succ]

end HyersDouble

section HyersSeq

variable {S E : Type*} [Add S] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-th **Hyers dyadic rescaling** `((2 : ℝ) ^ n)⁻¹ • f (hyersDouble n x)` of a map
`f : S → E`. -/
noncomputable def hyersSeq (f : S → E) (n : ℕ) (x : S) : E :=
  ((2 : ℝ) ^ n)⁻¹ • f (hyersDouble n x)

/-- Definitional formula for `NormedSpace.hyersSeq`. -/
theorem hyersSeq_def (f : S → E) (n : ℕ) (x : S) :
    hyersSeq f n x = ((2 : ℝ) ^ n)⁻¹ • f (hyersDouble n x) :=
  rfl

@[simp, grind =]
theorem hyersSeq_zero (f : S → E) (x : S) : hyersSeq f 0 x = f x := by
  simp [hyersSeq]

/-- Evaluation of `hyersSeq` at `n + 1`. -/
theorem hyersSeq_succ (f : S → E) (n : ℕ) (x : S) :
    hyersSeq f (n + 1) x = ((2 : ℝ) ^ (n + 1))⁻¹ • f (hyersDouble n x + hyersDouble n x) :=
  rfl

/-- The **Hyers limit map** `hyersLim f : S → E`, defined pointwise as the limit of
`n ↦ hyersSeq f n x` along `Filter.atTop`. -/
noncomputable def hyersLim (f : S → E) (x : S) : E :=
  limUnder atTop (fun n ↦ hyersSeq f n x)

/-- Definitional formula for `NormedSpace.hyersLim`. -/
theorem hyersLim_def (f : S → E) (x : S) :
    hyersLim f x = limUnder atTop (fun n ↦ hyersSeq f n x) :=
  rfl

private lemma map_hyersDouble_of_add {A : S → E} (hA : ∀ x y, A (x + y) = A x + A y)
    (n : ℕ) (x : S) : A (hyersDouble n x) = ((2 : ℝ) ^ n) • A x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hyersDouble_succ, hA, ih, pow_succ, mul_two, add_smul]

/-- Every additive map `A : S → E` is invariant under Hyers dyadic rescaling:
`hyersSeq A n x = A x` for all `n : ℕ` and `x : S`. -/
theorem hyersSeq_eq_of_add {A : S → E} (hA : ∀ x y, A (x + y) = A x + A y) (n : ℕ) (x : S) :
    hyersSeq A n x = A x := by
  rw [hyersSeq_def, map_hyersDouble_of_add hA, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

private lemma tendsto_const_div_two_pow (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ C / (2 : ℝ) ^ n) = fun n : ℕ ↦ C * ((1 / 2 : ℝ) ^ n) := by
    ext n
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [h, ← mul_zero C]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C

private lemma dist_hyersSeq_succ_le {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) (n : ℕ) :
    dist (hyersSeq f n x) (hyersSeq f (n + 1) x) ≤ ε / 2 / 2 ^ n := by
  rw [dist_eq_norm, hyersSeq_def, hyersSeq_succ]
  have hdiff : ((2 : ℝ) ^ n)⁻¹ • f (hyersDouble n x) -
      ((2 : ℝ) ^ (n + 1))⁻¹ • f (hyersDouble n x + hyersDouble n x) =
      -(((2 : ℝ) ^ (n + 1))⁻¹ •
        (f (hyersDouble n x + hyersDouble n x) - f (hyersDouble n x) - f (hyersDouble n x))) := by
    have hpow : ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ * 2 := by
      rw [pow_succ]
      field_simp
    rw [hpow, mul_smul, two_smul, ← smul_sub, ← neg_sub, smul_neg]
    congr 2
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    ((2 : ℝ) ^ (n + 1))⁻¹ *
        ‖f (hyersDouble n x + hyersDouble n x) - f (hyersDouble n x) - f (hyersDouble n x)‖
      ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * ε :=
        mul_le_mul_of_nonneg_left (hf (hyersDouble n x) (hyersDouble n x)) (by positivity)
    _ = ε / 2 / 2 ^ n := by
        rw [pow_succ]
        ring

/-- If `f : S → E` has additive defect bounded by `ε`, then for every `x : S` the Hyers dyadic
sequence `n ↦ hyersSeq f n x` is Cauchy in `E`. -/
theorem cauchySeq_hyersSeq {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) :
    CauchySeq (fun n ↦ hyersSeq f n x) :=
  cauchySeq_of_le_geometric_two (dist_hyersSeq_succ_le hf x)

/-- Two additive maps `A₁, A₂ : S → E` into a real normed space that stay within bounded distance
on `S` are equal. -/
theorem eq_of_add_of_norm_sub_le {A₁ A₂ : S → E}
    (hA₁ : ∀ x y, A₁ (x + y) = A₁ x + A₁ y) (hA₂ : ∀ x y, A₂ (x + y) = A₂ x + A₂ y)
    (hbdd : ∃ C : ℝ, ∀ x : S, ‖A₁ x - A₂ x‖ ≤ C) : A₁ = A₂ := by
  obtain ⟨C, hC⟩ := hbdd
  ext x
  suffices h0 : ‖A₁ x - A₂ x‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_div_two_pow C) (fun n ↦ ?_)
  calc
    ‖A₁ x - A₂ x‖ = ‖hyersSeq A₁ n x - hyersSeq A₂ n x‖ := by
      rw [hyersSeq_eq_of_add hA₁, hyersSeq_eq_of_add hA₂]
    _ = ‖((2 : ℝ) ^ n)⁻¹ • (A₁ (hyersDouble n x) - A₂ (hyersDouble n x))‖ := by
      rw [hyersSeq_def, hyersSeq_def, smul_sub]
    _ = ((2 : ℝ) ^ n)⁻¹ * ‖A₁ (hyersDouble n x) - A₂ (hyersDouble n x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * C :=
      mul_le_mul_of_nonneg_left (hC (hyersDouble n x)) (by positivity)
    _ = C / (2 : ℝ) ^ n := by ring

/-- Every bounded additive map `A : S → E` into a real normed space vanishes identically. -/
theorem eq_zero_of_add_of_norm_le {A : S → E} (hA : ∀ x y, A (x + y) = A x + A y)
    (hbdd : ∃ C : ℝ, ∀ x : S, ‖A x‖ ≤ C) : A = 0 := by
  refine eq_of_add_of_norm_sub_le hA (fun _ _ ↦ (add_zero 0).symm) ?_
  obtain ⟨C, hC⟩ := hbdd
  exact ⟨C, fun x ↦ by simpa only [Pi.zero_apply, sub_zero] using hC x⟩

end HyersSeq

section HyersComplete

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In a real Banach space `E`, if `f : S → E` has additive defect bounded by `ε`, then for every
`x : S` the Hyers dyadic sequence `n ↦ hyersSeq f n x` converges to `hyersLim f x`. -/
theorem tendsto_hyersSeq [Add S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) :
    Tendsto (fun n ↦ hyersSeq f n x) atTop (𝓝 (hyersLim f x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_hyersSeq hf x))

/-- Geometric convergence bound `‖hyersSeq f n x - hyersLim f x‖ ≤ ε / 2 ^ n` for the Hyers dyadic
sequence in a real Banach space. -/
theorem norm_hyersSeq_sub_hyersLim_le [Add S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) (n : ℕ) :
    ‖hyersSeq f n x - hyersLim f x‖ ≤ ε / 2 ^ n := by
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_two_of_tendsto (dist_hyersSeq_succ_le hf x)
    (tendsto_hyersSeq hf x) n

/-- Uniform Hyers–Ulam error bound `‖f x - hyersLim f x‖ ≤ ε` in a real Banach space. -/
theorem norm_sub_hyersLim_le [Add S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) :
    ‖f x - hyersLim f x‖ ≤ ε := by
  simpa only [hyersSeq_zero, pow_zero, div_one] using norm_hyersSeq_sub_hyersLim_le hf x 0

/-- Uniqueness of the Hyers limit map: any additive map `A' : S → E` at bounded distance from `f`
coincides with `hyersLim f`. -/
theorem eq_hyersLim_of_add_of_norm_sub_le [Add S] {f A' : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (hA' : ∀ x y, A' (x + y) = A' x + A' y)
    (hbdd : ∃ C : ℝ, ∀ x : S, ‖f x - A' x‖ ≤ C) : A' = hyersLim f := by
  -- Note: `hyersLim f` only satisfies `x + x` doubling on `[Add S]`, so prove directly via
  -- `hyersSeq A' n x = A' x` and `tendsto_hyersSeq`.
  obtain ⟨C, hC⟩ := hbdd
  ext x
  suffices h0 : ‖A' x - hyersLim f x‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hdist : ∀ n : ℕ, ‖A' x - hyersSeq f n x‖ ≤ C / (2 : ℝ) ^ n := fun n ↦ by
    calc
      ‖A' x - hyersSeq f n x‖ = ‖hyersSeq A' n x - hyersSeq f n x‖ := by
        rw [hyersSeq_eq_of_add hA']
      _ = ((2 : ℝ) ^ n)⁻¹ * ‖A' (hyersDouble n x) - f (hyersDouble n x)‖ := by
        rw [hyersSeq_def, hyersSeq_def, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * C := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hC (hyersDouble n x)) (by positivity)
      _ = C / (2 : ℝ) ^ n := by ring
  have hlim : Tendsto (fun n : ℕ ↦ ‖A' x - hyersSeq f n x‖) atTop (𝓝 ‖A' x - hyersLim f x‖) :=
    (tendsto_const_nhds.sub (tendsto_hyersSeq hf x)).norm
  exact le_of_tendsto_of_tendsto' hlim (tendsto_const_div_two_pow C) hdist

/-- Additivity of the Hyers limit map `hyersLim f` on an additive commutative semigroup `S`. -/
theorem hyersLim_add [AddCommSemigroup S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x y : S) :
    hyersLim f (x + y) = hyersLim f x + hyersLim f y := by
  have hlim1 : Tendsto (fun n ↦ hyersSeq f n (x + y) - (hyersSeq f n x + hyersSeq f n y)) atTop
      (𝓝 (hyersLim f (x + y) - (hyersLim f x + hyersLim f y))) :=
    (tendsto_hyersSeq hf (x + y)).sub ((tendsto_hyersSeq hf x).add (tendsto_hyersSeq hf y))
  have hlim0 : Tendsto (fun n ↦ hyersSeq f n (x + y) - (hyersSeq f n x + hyersSeq f n y)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_two_pow ε)
    have hrew : hyersSeq f n (x + y) - (hyersSeq f n x + hyersSeq f n y) =
        ((2 : ℝ) ^ n)⁻¹ •
          (f (hyersDouble n x + hyersDouble n y) - f (hyersDouble n x) - f (hyersDouble n y)) := by
      rw [hyersSeq_def, hyersSeq_def, hyersSeq_def, hyersDouble_add, ← smul_add, ← smul_sub,
        sub_sub]
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      ((2 : ℝ) ^ n)⁻¹ *
          ‖f (hyersDouble n x + hyersDouble n y) - f (hyersDouble n x) - f (hyersDouble n y)‖
        ≤ ((2 : ℝ) ^ n)⁻¹ * ε :=
          mul_le_mul_of_nonneg_left (hf (hyersDouble n x) (hyersDouble n y)) (by positivity)
      _ = ε / (2 : ℝ) ^ n := by ring
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)

/-- The Hyers limit map bundled as an additive semigroup homomorphism `S →ₙ+ E`. -/
noncomputable def hyersAddHom [AddCommSemigroup S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) : S →ₙ+ E where
  toFun := hyersLim f
  map_add' := hyersLim_add hf

@[simp, grind =]
theorem hyersAddHom_apply [AddCommSemigroup S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) (x : S) :
    hyersAddHom hf x = hyersLim f x :=
  rfl

/-- **Hyers's stability theorem on commutative semigroups** (Hyers 1941, Forti 1995): if `S` is an
additive commutative semigroup, `E` is a real Banach space, and `f : S → E` satisfies
`‖f (x + y) - f x - f y‖ ≤ ε` for all `x, y : S`, then there exists an additive map `A : S → E`
with `‖f x - A x‖ ≤ ε` for all `x : S`, and any additive map `A' : S → E` at bounded distance from
`f` equals `A`. -/
theorem hyers_ulam_stability_add [AddCommSemigroup S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) :
    ∃ A : S → E, (∀ x y : S, A (x + y) = A x + A y) ∧ (∀ x : S, ‖f x - A x‖ ≤ ε) ∧
      ∀ A' : S → E, (∀ x y : S, A' (x + y) = A' x + A' y) →
        (∃ C : ℝ, ∀ x : S, ‖f x - A' x‖ ≤ C) → A' = A :=
  ⟨hyersLim f, hyersLim_add hf, norm_sub_hyersLim_le hf,
    fun _ hA' hbdd ↦ eq_hyersLim_of_add_of_norm_sub_le hf hA' hbdd⟩

/-- Bundled `AddHom` formulation of Hyers's stability theorem on additive commutative semigroups:
`hyersAddHom hf` is the unique `A : S →ₙ+ E` at bounded distance from `f`, and satisfies
`‖f x - A x‖ ≤ ε` for all `x : S`. -/
theorem hyers_ulam_stability_addHom [AddCommSemigroup S] {f : S → E} {ε : ℝ}
    (hf : ∀ x y : S, ‖f (x + y) - f x - f y‖ ≤ ε) :
    ∃ A : S →ₙ+ E, (∀ x : S, ‖f x - A x‖ ≤ ε) ∧
      ∀ A' : S →ₙ+ E, (∃ C : ℝ, ∀ x : S, ‖f x - A' x‖ ≤ C) → A' = A :=
  ⟨hyersAddHom hf, norm_sub_hyersLim_le hf, fun A' hbdd ↦
    DFunLike.coe_injective (eq_hyersLim_of_add_of_norm_sub_le hf A'.map_add' hbdd)⟩

/-- **Multiplicative-to-additive Hyers–Ulam stability** on a commutative multiplicative semigroup
`M` into a real Banach space `E`: if `‖f (x * y) - f x - f y‖ ≤ ε` for all `x, y : M`, then there
exists `L : M → E` satisfying `L (x * y) = L x + L y` and `‖f x - L x‖ ≤ ε` for all `x, y : M`,
unique among all multiplicative-to-additive maps at bounded distance from `f`. -/
theorem hyers_ulam_stability_mul {M : Type*} [CommSemigroup M] {f : M → E} {ε : ℝ}
    (hf : ∀ x y : M, ‖f (x * y) - f x - f y‖ ≤ ε) :
    ∃ L : M → E, (∀ x y : M, L (x * y) = L x + L y) ∧ (∀ x : M, ‖f x - L x‖ ≤ ε) ∧
      ∀ L' : M → E, (∀ x y : M, L' (x * y) = L' x + L' y) →
        (∃ C : ℝ, ∀ x : M, ‖f x - L' x‖ ≤ C) → L' = L := by
  obtain ⟨A, hA_add, hA_err, hA_uniq⟩ :=
    hyers_ulam_stability_add (S := Additive M) (f := fun x ↦ f (Additive.toMul x)) (ε := ε)
      (fun x y ↦ hf (Additive.toMul x) (Additive.toMul y))
  refine ⟨fun x ↦ A (Additive.ofMul x), fun x y ↦ hA_add (Additive.ofMul x) (Additive.ofMul y),
    fun x ↦ hA_err (Additive.ofMul x), fun L' hL' hbdd ↦ ?_⟩
  have hEq : (fun z : Additive M ↦ L' (Additive.toMul z)) = A :=
    hA_uniq (fun z ↦ L' (Additive.toMul z))
      (fun x y ↦ hL' (Additive.toMul x) (Additive.toMul y))
      (let ⟨C, hC⟩ := hbdd; ⟨C, fun z ↦ hC (Additive.toMul z)⟩)
  ext x
  exact congrFun hEq (Additive.ofMul x)

end HyersComplete

end NormedSpace

namespace Real

/-! ### Logarithmic Functional Equations on `(0, ∞)` and `(0, 1)` -/

section Definitions

/-- A function `l : ℝ → ℝ` is **logarithmic on `(0, ∞)`** if `l (x * y) = l x + l y` for all
`x > 0` and `y > 0`. -/
def IsLogarithmicPos (l : ℝ → ℝ) : Prop :=
  ∀ x > 0, ∀ y > 0, l (x * y) = l x + l y

/-- Definitional equality for `Real.IsLogarithmicPos`. -/
theorem isLogarithmicPos_def (l : ℝ → ℝ) :
    IsLogarithmicPos l = ∀ x > 0, ∀ y > 0, l (x * y) = l x + l y :=
  rfl

/-- Characterization of `Real.IsLogarithmicPos` by additivity over multiplication on `(0, ∞)`. -/
@[simp, grind =]
theorem isLogarithmicPos_iff (l : ℝ → ℝ) :
    IsLogarithmicPos l ↔ ∀ x > 0, ∀ y > 0, l (x * y) = l x + l y :=
  Iff.rfl

/-- Congruence for `Real.IsLogarithmicPos` under equality on `(0, ∞)`. -/
theorem isLogarithmicPos_congr {l₁ l₂ : ℝ → ℝ} (h : ∀ x > 0, l₁ x = l₂ x) :
    IsLogarithmicPos l₁ ↔ IsLogarithmicPos l₂ := by
  refine ⟨fun hl x hx y hy ↦ ?_, fun hl x hx y hy ↦ ?_⟩
  · rw [← h (x * y) (mul_pos hx hy), ← h x hx, ← h y hy, hl x hx y hy]
  · rw [h (x * y) (mul_pos hx hy), h x hx, h y hy, hl x hx y hy]

/-- A function `l : ℝ → ℝ` is **logarithmic on `(0, 1)`** if `l (x * y) = l x + l y` for all
`x ∈ Set.Ioo 0 1` and `y ∈ Set.Ioo 0 1`. -/
def IsLogarithmicIoo (l : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, l (x * y) = l x + l y

/-- Definitional equality for `Real.IsLogarithmicIoo`. -/
theorem isLogarithmicIoo_def (l : ℝ → ℝ) :
    IsLogarithmicIoo l = ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, l (x * y) = l x + l y :=
  rfl

/-- Characterization of `Real.IsLogarithmicIoo` by additivity over multiplication on `(0, 1)`. -/
@[simp, grind =]
theorem isLogarithmicIoo_iff (l : ℝ → ℝ) :
    IsLogarithmicIoo l ↔ ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, l (x * y) = l x + l y :=
  Iff.rfl

private lemma Ioo_mul_mem {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    x * y ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1, by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩

/-- Congruence for `Real.IsLogarithmicIoo` under equality on `(0, 1)`. -/
theorem isLogarithmicIoo_congr {l₁ l₂ : ℝ → ℝ} (h : ∀ x ∈ Ioo (0 : ℝ) 1, l₁ x = l₂ x) :
    IsLogarithmicIoo l₁ ↔ IsLogarithmicIoo l₂ := by
  refine ⟨fun hl x hx y hy ↦ ?_, fun hl x hx y hy ↦ ?_⟩
  · rw [← h (x * y) (Ioo_mul_mem hx hy), ← h x hx, ← h y hy, hl x hx y hy]
  · rw [h (x * y) (Ioo_mul_mem hx hy), h x hx, h y hy, hl x hx y hy]

/-- Every function logarithmic on `(0, ∞)` is logarithmic on `(0, 1)`. -/
theorem IsLogarithmicPos.isLogarithmicIoo {l : ℝ → ℝ} (hl : IsLogarithmicPos l) :
    IsLogarithmicIoo l :=
  fun x hx y hy ↦ hl x hx.1 y hy.1

/-- Every function `l` logarithmic on `(0, ∞)` satisfies `l 1 = 0`. -/
theorem IsLogarithmicPos.apply_one {l : ℝ → ℝ} (hl : IsLogarithmicPos l) : l 1 = 0 := by
  have h := hl 1 one_pos 1 one_pos
  rw [mul_one] at h
  linarith

/-- Every function `l` logarithmic on `(0, ∞)` satisfies `l x⁻¹ = -l x` for `x > 0`. -/
theorem IsLogarithmicPos.apply_inv {l : ℝ → ℝ} (hl : IsLogarithmicPos l) {x : ℝ} (hx : 0 < x) :
    l x⁻¹ = -l x := by
  have h := hl x hx x⁻¹ (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ hx.ne', hl.apply_one] at h
  linarith

/-- Every function `l` logarithmic on `(0, ∞)` satisfies `l (x / y) = l x - l y` for `x, y > 0`. -/
theorem IsLogarithmicPos.apply_div {l : ℝ → ℝ} (hl : IsLogarithmicPos l) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : l (x / y) = l x - l y := by
  rw [div_eq_mul_inv, hl x hx y⁻¹ (inv_pos.mpr hy), hl.apply_inv hy, sub_eq_add_neg]

/-- Every function `l` logarithmic on `(0, ∞)` satisfies `l (x ^ n) = n * l x` for `x > 0` and all
`n : ℕ`. -/
theorem IsLogarithmicPos.apply_pow {l : ℝ → ℝ} (hl : IsLogarithmicPos l) {x : ℝ} (hx : 0 < x)
    (n : ℕ) : l (x ^ n) = n * l x := by
  induction n with
  | zero => simp [hl.apply_one]
  | succ n ih =>
    rw [pow_succ, hl (x ^ n) (pow_pos hx n) x hx, ih, Nat.cast_add, Nat.cast_one, add_one_mul]

/-- Every function `l` logarithmic on `(0, ∞)` satisfies `l (x ^ k) = k * l x` for `x > 0` and all
`k : ℤ`. -/
theorem IsLogarithmicPos.apply_zpow {l : ℝ → ℝ} (hl : IsLogarithmicPos l) {x : ℝ} (hx : 0 < x)
    (k : ℤ) : l (x ^ k) = k * l x := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hl.apply_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, hl.apply_inv (pow_pos hx (n + 1)), hl.apply_pow hx (n + 1),
      Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring

end Definitions

/-! ### Hyers–Ulam Stability of Logarithmic Functions on `(0, ∞)` and `(0, 1)` -/

section Stability

private structure PosElem where
  val : ℝ
  pos : 0 < val

private instance : Mul PosElem where
  mul a b := ⟨a.val * b.val, mul_pos a.pos b.pos⟩

private lemma PosElem.mul_def (a b : PosElem) : a * b = ⟨a.val * b.val, mul_pos a.pos b.pos⟩ := rfl

private lemma PosElem.val_mul (a b : PosElem) : (a * b).val = a.val * b.val := rfl

private instance : CommSemigroup PosElem where
  mul_assoc a b c := by simp only [PosElem.mul_def, mul_assoc]
  mul_comm a b := by simp only [PosElem.mul_def, mul_comm]

private structure IooElem where
  val : ℝ
  mem : val ∈ Ioo (0 : ℝ) 1

private instance : Mul IooElem where
  mul a b := ⟨a.val * b.val, Ioo_mul_mem a.mem b.mem⟩

private lemma IooElem.mul_def (a b : IooElem) :
    a * b = ⟨a.val * b.val, Ioo_mul_mem a.mem b.mem⟩ := rfl

private lemma IooElem.val_mul (a b : IooElem) : (a * b).val = a.val * b.val := rfl

private instance : CommSemigroup IooElem where
  mul_assoc a b c := by simp only [IooElem.mul_def, mul_assoc]
  mul_comm a b := by simp only [IooElem.mul_def, mul_comm]

/-- **Hyers–Ulam stability of real logarithmic functions on `(0, ∞)`**: if `g : ℝ → ℝ` satisfies
`|g (x * y) - g x - g y| ≤ ε` for all `x, y > 0`, there exists `l : ℝ → ℝ` logarithmic on `(0, ∞)`
with `l x = 0` for `x ≤ 0` and `|g x - l x| ≤ ε` for all `x > 0`, unique on `(0, ∞)` among all
functions logarithmic on `(0, ∞)` at bounded distance from `g`. -/
theorem exists_isLogarithmicPos_of_abs_mul_sub_le {g : ℝ → ℝ} {ε : ℝ}
    (hg : ∀ x > 0, ∀ y > 0, |g (x * y) - g x - g y| ≤ ε) :
    ∃ l : ℝ → ℝ, IsLogarithmicPos l ∧ (∀ x ≤ 0, l x = 0) ∧ (∀ x > 0, |g x - l x| ≤ ε) ∧
      ∀ l' : ℝ → ℝ, IsLogarithmicPos l' → (∃ C : ℝ, ∀ x > 0, |g x - l' x| ≤ C) →
        ∀ x > 0, l' x = l x := by
  classical
  obtain ⟨L, hL_mul, hL_err, hL_uniq⟩ :=
    NormedSpace.hyers_ulam_stability_mul (M := PosElem) (E := ℝ) (f := fun x ↦ g x.val) (ε := ε)
      (fun x y ↦ by simpa only [Real.norm_eq_abs, PosElem.val_mul] using hg x.val x.pos y.val y.pos)
  let l : ℝ → ℝ := fun x ↦ if hx : 0 < x then L ⟨x, hx⟩ else 0
  refine ⟨l, fun x hx y hy ↦ ?_,
    fun x hx ↦ dite_eq_right_of_eq_false (eq_false (not_lt.mpr hx)),
    fun x hx ↦ ?_, fun l' hl' hbdd x hx ↦ ?_⟩
  · have hxy : 0 < x * y := mul_pos hx hy
    simpa only [l, dite_eq_left_of_eq_true (eq_true hxy), dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_left_of_eq_true (eq_true hy), PosElem.mul_def] using hL_mul ⟨x, hx⟩ ⟨y, hy⟩
  · simpa only [l, dite_eq_left_of_eq_true (eq_true hx), Real.norm_eq_abs] using hL_err ⟨x, hx⟩
  · obtain ⟨C, hC⟩ := hbdd
    have hEq : (fun z : PosElem ↦ l' z.val) = L :=
      hL_uniq (fun z ↦ l' z.val)
        (fun u v ↦ by simpa only [PosElem.val_mul] using hl' u.val u.pos v.val v.pos)
        ⟨C, fun z ↦ by simpa only [Real.norm_eq_abs] using hC z.val z.pos⟩
    simpa only [l, dite_eq_left_of_eq_true (eq_true hx)] using congrFun hEq ⟨x, hx⟩

/-- **Hyers–Ulam stability of real logarithmic functions on `(0, 1)`**: if `g : ℝ → ℝ` satisfies
`|g (x * y) - g x - g y| ≤ ε` for all `x, y ∈ Set.Ioo 0 1`, there exists `l : ℝ → ℝ` logarithmic on
`(0, 1)` with `l x = 0` outside `(0, 1)` and `|g x - l x| ≤ ε` for all `x ∈ Set.Ioo 0 1`, unique on
`(0, 1)` among all functions logarithmic on `(0, 1)` at bounded distance from `g`. -/
theorem exists_isLogarithmicIoo_of_abs_mul_sub_le {g : ℝ → ℝ} {ε : ℝ}
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, |g (x * y) - g x - g y| ≤ ε) :
    ∃ l : ℝ → ℝ, IsLogarithmicIoo l ∧ (∀ x ∉ Ioo (0 : ℝ) 1, l x = 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, |g x - l x| ≤ ε) ∧
      ∀ l' : ℝ → ℝ, IsLogarithmicIoo l' →
        (∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |g x - l' x| ≤ C) →
          ∀ x ∈ Ioo (0 : ℝ) 1, l' x = l x := by
  classical
  obtain ⟨L, hL_mul, hL_err, hL_uniq⟩ :=
    NormedSpace.hyers_ulam_stability_mul (M := IooElem) (E := ℝ) (f := fun x ↦ g x.val) (ε := ε)
      (fun x y ↦ by simpa only [Real.norm_eq_abs, IooElem.val_mul] using hg x.val x.mem y.val y.mem)
  let l : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo (0 : ℝ) 1 then L ⟨x, hx⟩ else 0
  refine ⟨l, fun x hx y hy ↦ ?_, fun x hx ↦ dite_eq_right_of_eq_false (eq_false hx),
    fun x hx ↦ ?_, fun l' hl' hbdd x hx ↦ ?_⟩
  · have hxy : x * y ∈ Ioo (0 : ℝ) 1 := Ioo_mul_mem hx hy
    simpa only [l, dite_eq_left_of_eq_true (eq_true hxy), dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_left_of_eq_true (eq_true hy), IooElem.mul_def] using hL_mul ⟨x, hx⟩ ⟨y, hy⟩
  · simpa only [l, dite_eq_left_of_eq_true (eq_true hx), Real.norm_eq_abs] using hL_err ⟨x, hx⟩
  · obtain ⟨C, hC⟩ := hbdd
    have hEq : (fun z : IooElem ↦ l' z.val) = L :=
      hL_uniq (fun z ↦ l' z.val)
        (fun u v ↦ by simpa only [IooElem.val_mul] using hl' u.val u.mem v.val v.mem)
        ⟨C, fun z ↦ by simpa only [Real.norm_eq_abs] using hC z.val z.mem⟩
    simpa only [l, dite_eq_left_of_eq_true (eq_true hx)] using congrFun hEq ⟨x, hx⟩

end Stability

/-! ### Domain Extension from `(0, 1)` to `(0, ∞)` and Boundedness Rigidity -/

section ExtensionAndRigidity

private lemma pow_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hx.1 n, pow_lt_one₀ hx.1.le hx.2 (by omega)⟩

private lemma div_add_two_mem_Ioo {x : ℝ} (hx : 0 < x) : x / (x + 2) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma one_div_add_two_mem_Ioo {x : ℝ} (hx : 0 < x) : 1 / (x + 2) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Every function `l : ℝ → ℝ` logarithmic on `(0, 1)` satisfies `l (x ^ n) = n * l x` for all
`x ∈ Set.Ioo 0 1` and all integers `n ≥ 1`. -/
theorem IsLogarithmicIoo.apply_pow {l : ℝ → ℝ} (hl : IsLogarithmicIoo l) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) : l (x ^ n) = n * l x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, hl (x ^ k) (pow_mem_Ioo hx hk) x hx, ih, Nat.cast_add, Nat.cast_one, add_one_mul]

/-- Canonical extension `extendLogarithmicIoo l : ℝ → ℝ` of a function `l : ℝ → ℝ` from `(0, 1)` to
`(0, ∞)`, defined by `l (x / (x + 2)) - l (1 / (x + 2))` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def extendLogarithmicIoo (l : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then l (x / (x + 2)) - l (1 / (x + 2)) else 0

/-- Definitional formula for `Real.extendLogarithmicIoo`. -/
theorem extendLogarithmicIoo_def (l : ℝ → ℝ) (x : ℝ) :
    extendLogarithmicIoo l x = if 0 < x then l (x / (x + 2)) - l (1 / (x + 2)) else 0 :=
  rfl

/-- Evaluation of `extendLogarithmicIoo l x` for `x > 0`. -/
theorem extendLogarithmicIoo_of_pos (l : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    extendLogarithmicIoo l x = l (x / (x + 2)) - l (1 / (x + 2)) := by
  simp [extendLogarithmicIoo, hx]

/-- Evaluation of `extendLogarithmicIoo l x` for `x ≤ 0`. -/
theorem extendLogarithmicIoo_of_nonpos (l : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    extendLogarithmicIoo l x = 0 := by
  simp [extendLogarithmicIoo, not_lt.mpr hx]

@[simp, grind =]
theorem extendLogarithmicIoo_zero (l : ℝ → ℝ) : extendLogarithmicIoo l 0 = 0 :=
  extendLogarithmicIoo_of_nonpos l le_rfl

@[simp, grind =]
theorem extendLogarithmicIoo_one (l : ℝ → ℝ) : extendLogarithmicIoo l 1 = 0 := by
  rw [extendLogarithmicIoo_of_pos l one_pos, sub_self]

/-- Multiplier independence for `extendLogarithmicIoo`: if `l` is logarithmic on `(0, 1)`, `x > 0`,
and `b ∈ Set.Ioo 0 1` satisfies `b * x ∈ Set.Ioo 0 1`, then
`extendLogarithmicIoo l x = l (b * x) - l b`. -/
theorem IsLogarithmicIoo.extendLogarithmicIoo_eq_sub {l : ℝ → ℝ} (hl : IsLogarithmicIoo l)
    {x b : ℝ} (hx : 0 < x) (hb : b ∈ Ioo (0 : ℝ) 1) (hbx : b * x ∈ Ioo (0 : ℝ) 1) :
    extendLogarithmicIoo l x = l (b * x) - l b := by
  rw [extendLogarithmicIoo_of_pos l hx]
  have ha : 1 / (x + 2) ∈ Ioo (0 : ℝ) 1 := one_div_add_two_mem_Ioo hx
  have hax : x / (x + 2) ∈ Ioo (0 : ℝ) 1 := div_add_two_mem_Ioo hx
  have hcomm : b * (x / (x + 2)) = 1 / (x + 2) * (b * x) := by ring
  have h1 := hl b hb (x / (x + 2)) hax
  have h2 := hl (1 / (x + 2)) ha (b * x) hbx
  rw [hcomm] at h1
  linarith

/-- If `l` is logarithmic on `(0, 1)`, then `extendLogarithmicIoo l` agrees with `l` on `(0, 1)`. -/
theorem IsLogarithmicIoo.extendLogarithmicIoo_eq_on_Ioo {l : ℝ → ℝ} (hl : IsLogarithmicIoo l)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : extendLogarithmicIoo l x = l x := by
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hbx : (1 / 2 : ℝ) * x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hl.extendLogarithmicIoo_eq_sub hx.1 hb hbx, hl (1 / 2) hb x hx, add_sub_cancel_left]

/-- If `l` is logarithmic on `(0, 1)`, then `extendLogarithmicIoo l` is logarithmic on `(0, ∞)`. -/
theorem IsLogarithmicIoo.isLogarithmicPos_extendLogarithmicIoo {l : ℝ → ℝ}
    (hl : IsLogarithmicIoo l) : IsLogarithmicPos (extendLogarithmicIoo l) := by
  intro x hx y hy
  have hu : 1 / (x + 2) ∈ Ioo (0 : ℝ) 1 := one_div_add_two_mem_Ioo hx
  have hux : x / (x + 2) ∈ Ioo (0 : ℝ) 1 := div_add_two_mem_Ioo hx
  have hv : 1 / (y + 2) ∈ Ioo (0 : ℝ) 1 := one_div_add_two_mem_Ioo hy
  have hvy : y / (y + 2) ∈ Ioo (0 : ℝ) 1 := div_add_two_mem_Ioo hy
  have hb : 1 / (x + 2) * (1 / (y + 2)) ∈ Ioo (0 : ℝ) 1 := Ioo_mul_mem hu hv
  have hbxy_eq : 1 / (x + 2) * (1 / (y + 2)) * (x * y) = x / (x + 2) * (y / (y + 2)) := by ring
  have hbxy : 1 / (x + 2) * (1 / (y + 2)) * (x * y) ∈ Ioo (0 : ℝ) 1 := by
    rw [hbxy_eq]
    exact Ioo_mul_mem hux hvy
  rw [hl.extendLogarithmicIoo_eq_sub (mul_pos hx hy) hb hbxy, hbxy_eq,
    hl (x / (x + 2)) hux (y / (y + 2)) hvy, hl (1 / (x + 2)) hu (1 / (y + 2)) hv,
    extendLogarithmicIoo_of_pos l hx, extendLogarithmicIoo_of_pos l hy]
  ring

/-- Inversion symmetry `extendLogarithmicIoo l x⁻¹ = -extendLogarithmicIoo l x` for `x > 0` when
`l` is logarithmic on `(0, 1)`. -/
theorem IsLogarithmicIoo.extendLogarithmicIoo_inv {l : ℝ → ℝ} (hl : IsLogarithmicIoo l)
    {x : ℝ} (hx : 0 < x) : extendLogarithmicIoo l x⁻¹ = -extendLogarithmicIoo l x :=
  hl.isLogarithmicPos_extendLogarithmicIoo.apply_inv hx

/-- Difference formula `extendLogarithmicIoo l p - extendLogarithmicIoo l q =
l (p / (p + q)) - l (q / (p + q))` for all `p, q > 0` when `l` is logarithmic on `(0, 1)`. -/
theorem IsLogarithmicIoo.extendLogarithmicIoo_sub_eq {l : ℝ → ℝ} (hl : IsLogarithmicIoo l)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    extendLogarithmicIoo l p - extendLogarithmicIoo l q =
      l (p / (p + q)) - l (q / (p + q)) := by
  have hpq : 0 < p + q := add_pos hp hq
  have hp_mem : p / (p + q) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hp hpq, (div_lt_one hpq).mpr (by linarith)⟩
  have hq_mem : q / (p + q) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hq hpq, (div_lt_one hpq).mpr (by linarith)⟩
  have hExt := hl.isLogarithmicPos_extendLogarithmicIoo
  rw [← hl.extendLogarithmicIoo_eq_on_Ioo hp_mem, ← hl.extendLogarithmicIoo_eq_on_Ioo hq_mem,
    hExt.apply_div hp hpq, hExt.apply_div hq hpq]
  ring

/-- Uniqueness on `(0, ∞)` of the logarithmic extension of `l` from `(0, 1)`: any function `L`
logarithmic on `(0, ∞)` that agrees with `l` on `(0, 1)` equals `extendLogarithmicIoo l` at every
`x > 0`. -/
theorem IsLogarithmicPos.eq_extendLogarithmicIoo {l L : ℝ → ℝ} (hL : IsLogarithmicPos L)
    (h_agree : ∀ u ∈ Ioo (0 : ℝ) 1, L u = l u) {x : ℝ} (hx : 0 < x) :
    L x = extendLogarithmicIoo l x := by
  rw [extendLogarithmicIoo_of_pos l hx, ← h_agree (x / (x + 2)) (div_add_two_mem_Ioo hx),
    ← h_agree (1 / (x + 2)) (one_div_add_two_mem_Ioo hx)]
  have hprod : x / (x + 2) = 1 / (x + 2) * x := by ring
  rw [hprod, hL (1 / (x + 2)) (one_div_add_two_mem_Ioo hx).1 x hx]
  ring

/-- Existence and uniqueness of the normalized extension (`L x = 0` for `x ≤ 0`) of a function `l`
logarithmic on `(0, 1)` to a function logarithmic on `(0, ∞)` agreeing with `l` on `(0, 1)`. -/
theorem IsLogarithmicIoo.existsUnique_extension {l : ℝ → ℝ} (hl : IsLogarithmicIoo l) :
    ∃! L : ℝ → ℝ, IsLogarithmicPos L ∧ (∀ x ≤ 0, L x = 0) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, L x = l x := by
  refine ⟨extendLogarithmicIoo l, ⟨hl.isLogarithmicPos_extendLogarithmicIoo,
    fun x hx ↦ extendLogarithmicIoo_of_nonpos l hx,
    fun x hx ↦ hl.extendLogarithmicIoo_eq_on_Ioo hx⟩, ?_⟩
  rintro L ⟨hL_pos, hL_nonpos, hL_agree⟩
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [hL_nonpos x hx, extendLogarithmicIoo_of_nonpos l hx]
  · exact hL_pos.eq_extendLogarithmicIoo hL_agree hx

/-- **Boundedness rigidity on `(0, 1)`**: every function `l : ℝ → ℝ` that is logarithmic on `(0, 1)`
and bounded on `(0, 1)` vanishes identically on `(0, 1)`. -/
theorem IsLogarithmicIoo.eq_zero_of_bdd {l : ℝ → ℝ} (hl : IsLogarithmicIoo l)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |l x| ≤ M) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    l x = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  by_contra hlx
  have hpos : 0 < |l x| := abs_pos.mpr hlx
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |l x|)
  have hn_pos : (0 : ℝ) < n := (div_pos hB_pos hpos).trans hn
  have hn1 : 1 ≤ n := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hn_pos)
  have hpow : |l (x ^ n)| = n * |l x| := by
    rw [hl.apply_pow hx hn1, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hle : n * |l x| ≤ B :=
    (hpow.symm.trans_le (hM (x ^ n) (pow_mem_Ioo hx hn1))).trans (le_max_left M 1)
  have hgt : B < n * |l x| := (div_lt_iff₀ hpos).mp hn
  linarith

/-- **Boundedness rigidity on `(0, ∞)`**: every function `l : ℝ → ℝ` that is logarithmic on `(0, ∞)`
and bounded on `(0, ∞)` vanishes identically on `(0, ∞)`. -/
theorem IsLogarithmicPos.eq_zero_of_bdd {l : ℝ → ℝ} (hl : IsLogarithmicPos l)
    (hbdd : ∃ M : ℝ, ∀ x > 0, |l x| ≤ M) {x : ℝ} (hx : 0 < x) : l x = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have h0_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, l u = 0 := fun u hu ↦
    hl.isLogarithmicIoo.eq_zero_of_bdd ⟨M, fun y hy ↦ hM y hy.1⟩ hu
  have hzero_pos : IsLogarithmicPos (fun _ ↦ 0) := fun _ _ _ _ ↦ (add_zero 0).symm
  exact (hl.eq_extendLogarithmicIoo h0_Ioo hx).trans
    (hzero_pos.eq_extendLogarithmicIoo (fun _ _ ↦ rfl) hx).symm

end ExtensionAndRigidity

/-! ### Positive, Negative, and Approximate-Logarithmic Witnesses -/

section Witnesses

/-- The identically zero function is logarithmic on `(0, ∞)`. -/
theorem isLogarithmicPos_const_zero : IsLogarithmicPos (fun _ ↦ 0) :=
  fun _ _ _ _ ↦ (add_zero 0).symm

/-- The identically zero function is logarithmic on `(0, 1)`. -/
theorem isLogarithmicIoo_const_zero : IsLogarithmicIoo (fun _ ↦ 0) :=
  isLogarithmicPos_const_zero.isLogarithmicIoo

/-- For every `c : ℝ`, `x ↦ c * Real.log x` is logarithmic on `(0, ∞)`. -/
theorem isLogarithmicPos_mul_log (c : ℝ) : IsLogarithmicPos (fun x ↦ c * Real.log x) := by
  intro x hx y hy
  dsimp only
  rw [Real.log_mul hx.ne' hy.ne', mul_add]

/-- For every `c : ℝ`, `x ↦ c * Real.log x` is logarithmic on `(0, 1)`. -/
theorem isLogarithmicIoo_mul_log (c : ℝ) : IsLogarithmicIoo (fun x ↦ c * Real.log x) :=
  (isLogarithmicPos_mul_log c).isLogarithmicIoo

/-- `Real.log` is logarithmic on `(0, ∞)`. -/
theorem isLogarithmicPos_log : IsLogarithmicPos Real.log := by
  simpa only [one_mul] using isLogarithmicPos_mul_log 1

/-- `Real.log` is logarithmic on `(0, 1)`. -/
theorem isLogarithmicIoo_log : IsLogarithmicIoo Real.log :=
  isLogarithmicPos_log.isLogarithmicIoo

/-- For every `c ≠ 0`, `x ↦ c * Real.log x` is unbounded on `(0, 1)`. -/
theorem not_exists_abs_mul_log_le_on_Ioo {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ M : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, |c * Real.log x| ≤ M := by
  intro hbdd
  have h0 : c * Real.log (1 / 2) = 0 :=
    (isLogarithmicIoo_mul_log c).eq_zero_of_bdd hbdd ⟨by norm_num, by norm_num⟩
  have hlog2 : Real.log (1 / 2) ≠ 0 := by
    rw [one_div, Real.log_inv, neg_ne_zero]
    exact (Real.log_pos one_lt_two).ne'
  exact hc ((mul_eq_zero.mp h0).resolve_right hlog2)

/-- For every `c ≠ 0`, `x ↦ c * Real.log x` is unbounded on `(0, ∞)`. -/
theorem not_exists_abs_mul_log_le_of_pos {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ M : ℝ, ∀ x > 0, |c * Real.log x| ≤ M := by
  rintro ⟨M, hM⟩
  exact not_exists_abs_mul_log_le_on_Ioo hc ⟨M, fun x hx ↦ hM x hx.1⟩

/-- The identity function `id : ℝ → ℝ` is not logarithmic on `(0, 1)`. -/
theorem not_isLogarithmicIoo_id : ¬ IsLogarithmicIoo id := by
  intro h
  have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at hhalf

/-- The identity function `id : ℝ → ℝ` is not logarithmic on `(0, ∞)`. -/
theorem not_isLogarithmicPos_id : ¬ IsLogarithmicPos id :=
  fun h ↦ not_isLogarithmicIoo_id h.isLogarithmicIoo

/-- For `ε ≥ 0`, the perturbed logarithm `g x = Real.log x + (ε / 3) * Real.sin x` satisfies the
approximate logarithmic inequality `|g (x * y) - g x - g y| ≤ ε` for all `x, y > 0`. -/
theorem abs_log_add_sin_mul_sub_le {ε : ℝ} (hε : 0 ≤ ε) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |(Real.log (x * y) + ε / 3 * Real.sin (x * y)) -
      (Real.log x + ε / 3 * Real.sin x) -
      (Real.log y + ε / 3 * Real.sin y)| ≤ ε := by
  have hrew : (Real.log (x * y) + ε / 3 * Real.sin (x * y)) -
      (Real.log x + ε / 3 * Real.sin x) - (Real.log y + ε / 3 * Real.sin y) =
      ε / 3 * (Real.sin (x * y) - Real.sin x - Real.sin y) := by
    rw [Real.log_mul hx.ne' hy.ne']
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (x * y) - Real.sin x - Real.sin y| ≤ 3 := by
    calc
      |Real.sin (x * y) - Real.sin x - Real.sin y|
        ≤ |Real.sin (x * y) - Real.sin x| + |Real.sin y| := abs_sub _ _
      _ ≤ |Real.sin (x * y)| + |Real.sin x| + |Real.sin y| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ 1 + 1 + 1 :=
          add_le_add (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
            (Real.abs_sin_le_one _)
      _ = 3 := by norm_num
  nlinarith

/-- When `ε ≠ 0`, `g x = Real.log x + (ε / 3) * Real.sin x` fails exact logarithmic additivity at
`x = y = 1`. -/
theorem log_add_sin_apply_one_mul_one_ne {ε : ℝ} (hε : ε ≠ 0) :
    Real.log (1 * 1) + ε / 3 * Real.sin (1 * 1) ≠
      (Real.log 1 + ε / 3 * Real.sin 1) + (Real.log 1 + ε / 3 * Real.sin 1) := by
  intro heq
  rw [mul_one, Real.log_one, zero_add] at heq
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  have hprod : ε * Real.sin 1 = 0 := by linarith
  exact hε ((mul_eq_zero.mp hprod).resolve_right hsin1.ne')

/-- When `ε ≠ 0`, `x ↦ Real.log x + (ε / 3) * Real.sin x` is not logarithmic on `(0, ∞)`. -/
theorem not_isLogarithmicPos_log_add_sin {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsLogarithmicPos (fun x ↦ Real.log x + ε / 3 * Real.sin x) :=
  fun h ↦ log_add_sin_apply_one_mul_one_ne hε (h 1 one_pos 1 one_pos)

/-- When `ε ≠ 0`, `x ↦ Real.log x + (ε / 3) * Real.sin x` is not logarithmic on `(0, 1)`. -/
theorem not_isLogarithmicIoo_log_add_sin {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsLogarithmicIoo (fun x ↦ Real.log x + ε / 3 * Real.sin x) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq := h (1 / 2) hhalf (1 / 2) hhalf
  have hlog : Real.log (1 / 2 * (1 / 2)) = Real.log (1 / 2) + Real.log (1 / 2) :=
    Real.log_mul (by norm_num) (by norm_num)
  have hsin_eq : ε * (2 * Real.sin (1 / 2) - Real.sin (1 / 4)) = 0 := by
    have hquarter : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    rw [hquarter] at heq hlog
    linarith
  have hsin_pos : 0 < Real.sin (1 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (1 / 4) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith [Real.pi_pos]) (by linarith [Real.two_le_pi])
  have hdouble : Real.sin (1 / 2) = 2 * Real.sin (1 / 4) * Real.cos (1 / 4) := by
    have : (1 / 2 : ℝ) = 2 * (1 / 4) := by norm_num
    rw [this, Real.sin_two_mul]
  have hdiff_pos : 0 < 2 * Real.sin (1 / 2) - Real.sin (1 / 4) := by
    rw [hdouble]
    nlinarith
  exact hε ((mul_eq_zero.mp hsin_eq).resolve_right hdiff_pos.ne')

end Witnesses

end Real
