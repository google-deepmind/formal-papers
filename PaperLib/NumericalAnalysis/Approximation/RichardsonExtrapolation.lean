module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Richardson Extrapolation and Asymptotic Error Elimination

This module develops the algebraic and analytic theory of Richardson extrapolation (Richardson 1910;
Richardson & Gaunt 1927) and recursive Neville--Aitken / Romberg extrapolation tableaux (Romberg
1955; Bauer, Rutishauser & Stiefel 1963) in general modules and normed vector spaces:
single-step affine extrapolation (`NumericalAnalysis.richardsonExtrapStep`) and monomial error
elimination; lower-triangular recursive tableaux (`NumericalAnalysis.richardsonTableau`) and
fixed-column convergence preservation; multi-step product multipliers
(`NumericalAnalysis.richardsonScheduleDenom`), `k`-term asymptotic elimination, sharp
Bauer--Rutishauser--Stiefel perturbation bounds, `O((h₀ / r ^ g) ^ (p k))` remainder bounds, and a
posteriori error certification; constant-denominator affine tableaux
(`NumericalAnalysis.constDenomTableau`) and geometric contraction; and dyadic RK4 / Romberg
specializations and sharpness witnesses.

## Main declarations

* `NumericalAnalysis.richardsonExtrapStep`, `NumericalAnalysis.rpow_sub_one_ne_zero`,
  `NumericalAnalysis.richardsonExtrapStep_rpow_elim`,
  `NumericalAnalysis.richardsonExtrapStep_rpow_smul`,
  `NumericalAnalysis.richardsonExtrapStep_rpow_eq_iff`,
  `NumericalAnalysis.richardsonExtrapStep_rpow_ne_of_ne`,
  `NumericalAnalysis.richardsonExtrapStep_wrong_denom_pow_four`.
* `NumericalAnalysis.richardsonTableau`, `NumericalAnalysis.richardsonTableau_congr`,
  `NumericalAnalysis.richardsonTableau_const_add`,
  `NumericalAnalysis.richardsonTableau_succ_succ_eq_iff`,
  `NumericalAnalysis.tendsto_richardsonTableau_atTop`.
* `NumericalAnalysis.richardsonScheduleDenom`, `NumericalAnalysis.richardsonTableau_rpow_geom`,
  `NumericalAnalysis.richardsonTableau_asymptotic_sum_elim`,
  `NumericalAnalysis.norm_richardsonTableau_le_of_rpow_bound`,
  `NumericalAnalysis.norm_richardsonTableau_sub_le_of_asymptotic_bound`,
  `NumericalAnalysis.norm_richardsonTableau_add_rem_sub_le`,
  `NumericalAnalysis.abs_norm_richardsonTableau_sub_le`.
* `NumericalAnalysis.constDenomTableau`, `NumericalAnalysis.constDenomTableau_geom_mode`,
  `NumericalAnalysis.constDenomTableau_three_half_pow`,
  `NumericalAnalysis.constDenomTableau_three_half_pow_diag`.
* `NumericalAnalysis.rk4ScheduleDenom`, `NumericalAnalysis.rombergScheduleDenom`,
  `NumericalAnalysis.richardsonTableau_rk4_elim`,
  `NumericalAnalysis.richardsonTableau_romberg_elim`,
  `NumericalAnalysis.romberg_quartic_trapezoidal_witness`,
  `NumericalAnalysis.romberg_prod_remainder_witness`, `NumericalAnalysis.romberg_rk4_mismatch_ne`.

## References

* Riccardo Fazio, *A Non-Iterative Transformation Method for an Extended Blasius Problem*,
  arXiv:2003.06264 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Single-Step Affine Extrapolation and Monomial Error Elimination -/

section StepDivisionRing

variable {𝕜 E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Single-step affine Richardson extrapolation `uFine + d⁻¹ • (uFine - uCoarse)` over a division
ring `𝕜` acting on an additive commutative group `E`. -/
def richardsonExtrapStep (d : 𝕜) (uFine uCoarse : E) : E := uFine + d⁻¹ • (uFine - uCoarse)

/-- Definitional expansion of `NumericalAnalysis.richardsonExtrapStep`. -/
theorem richardsonExtrapStep_def (d : 𝕜) (uFine uCoarse : E) :
    richardsonExtrapStep d uFine uCoarse = uFine + d⁻¹ • (uFine - uCoarse) := rfl

@[simp, grind =] theorem richardsonExtrapStep_self (d : 𝕜) (u : E) :
    richardsonExtrapStep d u u = u := by simp [richardsonExtrapStep_def]

@[simp, grind =] theorem richardsonExtrapStep_zero_denom (uFine uCoarse : E) :
    richardsonExtrapStep (0 : 𝕜) uFine uCoarse = uFine := by simp [richardsonExtrapStep_def]

/-- Affine weight decomposition `(1 + d⁻¹) • uFine - d⁻¹ • uCoarse` of `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_eq_sub_smul (d : 𝕜) (uFine uCoarse : E) :
    richardsonExtrapStep d uFine uCoarse = (1 + d⁻¹) • uFine - d⁻¹ • uCoarse := by
  rw [richardsonExtrapStep_def, add_smul, one_smul, smul_sub, add_sub_assoc]

/-- Extrapolation increment identity for `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_sub_left (d : 𝕜) (uFine uCoarse : E) :
    richardsonExtrapStep d uFine uCoarse - uFine = d⁻¹ • (uFine - uCoarse) :=
  add_sub_cancel_left _ _

/-- For `d ≠ 0`, `richardsonExtrapStep d uFine uCoarse = uFine` iff `uFine = uCoarse`. -/
theorem richardsonExtrapStep_eq_left_iff {d : 𝕜} (hd : d ≠ 0) (uFine uCoarse : E) :
    richardsonExtrapStep d uFine uCoarse = uFine ↔ uFine = uCoarse := by
  rw [richardsonExtrapStep_def, add_eq_left, smul_eq_zero, inv_eq_zero]
  simpa [hd] using sub_eq_zero

/-- Additivity of `richardsonExtrapStep` in the pair `(uFine, uCoarse)`. -/
theorem richardsonExtrapStep_add (d : 𝕜) (u₁ v₁ u₂ v₂ : E) :
    richardsonExtrapStep d (u₁ + v₁) (u₂ + v₂) =
      richardsonExtrapStep d u₁ u₂ + richardsonExtrapStep d v₁ v₂ := by
  simp only [richardsonExtrapStep_def, add_sub_add_comm, smul_add]; abel

/-- Negation equivariance of `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_neg (d : 𝕜) (uFine uCoarse : E) :
    richardsonExtrapStep d (-uFine) (-uCoarse) = -richardsonExtrapStep d uFine uCoarse := by
  rw [richardsonExtrapStep_def, richardsonExtrapStep_def, neg_sub_neg, ← neg_sub uFine uCoarse,
    smul_neg, ← neg_add]

/-- Subtraction preservation for `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_sub (d : 𝕜) (u₁ v₁ u₂ v₂ : E) :
    richardsonExtrapStep d (u₁ - v₁) (u₂ - v₂) =
      richardsonExtrapStep d u₁ u₂ - richardsonExtrapStep d v₁ v₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg u₂, richardsonExtrapStep_add, richardsonExtrapStep_neg,
    ← sub_eq_add_neg]

/-- Any `𝕜`-linear map commutes with `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_map (L : E →ₗ[𝕜] F) (d : 𝕜) (uFine uCoarse : E) :
    L (richardsonExtrapStep d uFine uCoarse) = richardsonExtrapStep d (L uFine) (L uCoarse) := by
  simp [richardsonExtrapStep_def, map_sub]

/-- Left affine shift invariance of `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_const_add (d : 𝕜) (uStar eFine eCoarse : E) :
    richardsonExtrapStep d (uStar + eFine) (uStar + eCoarse) =
      uStar + richardsonExtrapStep d eFine eCoarse := by
  rw [richardsonExtrapStep_add, richardsonExtrapStep_self]

/-- Right affine shift invariance of `richardsonExtrapStep`. -/
theorem richardsonExtrapStep_add_const (d : 𝕜) (eFine eCoarse uStar : E) :
    richardsonExtrapStep d (eFine + uStar) (eCoarse + uStar) =
      richardsonExtrapStep d eFine eCoarse + uStar := by
  rw [richardsonExtrapStep_add, richardsonExtrapStep_self]

end StepDivisionRing

section StepField

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Scalar homogeneity of `richardsonExtrapStep` over a commutative field `𝕜`. -/
theorem richardsonExtrapStep_smul (d a : 𝕜) (uFine uCoarse : E) :
    richardsonExtrapStep d (a • uFine) (a • uCoarse) =
      a • richardsonExtrapStep d uFine uCoarse := by
  rw [richardsonExtrapStep_def, richardsonExtrapStep_def, ← smul_sub, smul_comm d⁻¹ a, smul_add]

end StepField

section StepReal

/-- Scalar formula `uFine + (uFine - uCoarse) / d` for `richardsonExtrapStep` on `ℝ`. -/
theorem richardsonExtrapStep_real (d uFine uCoarse : ℝ) :
    richardsonExtrapStep d uFine uCoarse = uFine + (uFine - uCoarse) / d := by
  rw [richardsonExtrapStep_def, smul_eq_mul, div_eq_inv_mul]

/-- For `r > 0` with `r ≠ 1` and any nonzero real exponent `p ≠ 0`, `r ^ p - 1 ≠ 0`. -/
theorem rpow_sub_one_ne_zero {r p : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (hp : p ≠ 0) :
    r ^ p - 1 ≠ 0 := by
  intro hsub
  have hlog : p * Real.log r = 0 := by
    have h1 := congrArg Real.log (sub_eq_zero.mp hsub)
    rwa [Real.log_rpow hr, Real.log_one] at h1
  rcases mul_eq_zero.mp hlog with hp0 | hlog0
  · exact hp hp0
  · rcases Real.log_eq_zero.mp hlog0 with rfl | rfl | hrneg
    · exact lt_irrefl 0 hr
    · exact hr1 rfl
    · linarith

section RealModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma richardsonExtrapStep_rpow_sub_aux {h r d : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hd : d ≠ 0)
    (p : ℝ) (uStar c : E) :
    richardsonExtrapStep d (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) - uStar =
      (((d - (r ^ p - 1)) / d) * (h / r) ^ p) • c := by
  have hdiv : h ^ p = r ^ p * (h / r) ^ p := by
    rw [Real.div_rpow hh hr.le p, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr p).ne']
  rw [richardsonExtrapStep_const_add, add_sub_cancel_left, richardsonExtrapStep_def, hdiv,
    ← sub_smul, smul_smul, ← add_smul]
  congr 1; field_simp [hd]; ring

/-- Exact residual of `richardsonExtrapStep d` on `(h / r) ^ p • c` vs `h ^ p • c` (`0 < h`). -/
theorem richardsonExtrapStep_rpow_sub_const_of_pos {h r d : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hd : d ≠ 0) (p : ℝ) (uStar c : E) :
    richardsonExtrapStep d (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) - uStar =
      (((d - (r ^ p - 1)) / d) * (h / r) ^ p) • c :=
  richardsonExtrapStep_rpow_sub_aux hh.le hr hd p uStar c

/-- Exact residual of `richardsonExtrapStep d` on `(h / r) ^ p • c` vs `h ^ p • c` (`0 ≤ h`). -/
theorem richardsonExtrapStep_rpow_sub_const {h r d p : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 ≤ p)
    (hd : d ≠ 0) (uStar c : E) :
    richardsonExtrapStep d (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) - uStar =
      (((d - (r ^ p - 1)) / d) * (h / r) ^ p) • c := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp [sub_self, div_self hd]
    · simp [Real.zero_rpow hp_pos.ne']
  · exact richardsonExtrapStep_rpow_sub_const_of_pos hh_pos hr hd p uStar c

/-- Single-step monomial error elimination at denominator `r ^ p - 1`. -/
theorem richardsonExtrapStep_rpow_elim {h r p : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hr1 : r ≠ 1)
    (hp : p ≠ 0) (uStar c : E) :
    richardsonExtrapStep (r ^ p - 1) (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) = uStar := by
  refine sub_eq_zero.mp ?_
  rw [richardsonExtrapStep_rpow_sub_aux hh hr (rpow_sub_one_ne_zero hr hr1 hp) p uStar c]; simp

/-- Transformation of real power modes `(h / r) ^ q • c` at denominator `r ^ p - 1` (`0 < h`). -/
theorem richardsonExtrapStep_rpow_smul_of_pos {h r p : ℝ} (hh : 0 < h) (hr : 0 < r) (hr1 : r ≠ 1)
    (hp : p ≠ 0) (q : ℝ) (c : E) :
    richardsonExtrapStep (r ^ p - 1) ((h / r) ^ q • c) (h ^ q • c) =
      ((r ^ p - r ^ q) / (r ^ p - 1)) • ((h / r) ^ q • c) := by
  simpa [sub_sub_sub_cancel_right, mul_smul] using
    richardsonExtrapStep_rpow_sub_const_of_pos hh hr (rpow_sub_one_ne_zero hr hr1 hp) q 0 c

/-- Transformation of nonnegative real power modes `(h / r) ^ q • c` (`0 ≤ q`, `0 ≤ h`). -/
theorem richardsonExtrapStep_rpow_smul {h r p q : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hr1 : r ≠ 1)
    (hp : p ≠ 0) (hq : 0 ≤ q) (c : E) :
    richardsonExtrapStep (r ^ p - 1) ((h / r) ^ q • c) (h ^ q • c) =
      ((r ^ p - r ^ q) / (r ^ p - 1)) • ((h / r) ^ q • c) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp [div_self (rpow_sub_one_ne_zero hr hr1 hp)]
    · simp [Real.zero_rpow hq_pos.ne']
  · exact richardsonExtrapStep_rpow_smul_of_pos hh_pos hr hr1 hp q c

/-- Exact denominator characterization for single-step monomial elimination (`0 < h`, `c ≠ 0`). -/
theorem richardsonExtrapStep_rpow_eq_iff {h r d : ℝ} (hh : 0 < h) (hr : 0 < r) (hd : d ≠ 0) (p : ℝ)
    (uStar : E) {c : E} (hc : c ≠ 0) :
    richardsonExtrapStep d (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) = uStar ↔
      d = r ^ p - 1 := by
  rw [← sub_eq_zero, richardsonExtrapStep_rpow_sub_const_of_pos hh hr hd p uStar c, smul_eq_zero]
  simp [hc, (Real.rpow_pos_of_pos (div_pos hh hr) p).ne', div_eq_zero_iff, hd, sub_eq_zero]

/-- Wrong-denominator sharpness (`d ≠ r ^ p - 1` fails to eliminate `h ^ p • c`). -/
theorem richardsonExtrapStep_rpow_ne_of_ne {h r d : ℝ} (hh : 0 < h) (hr : 0 < r) (hd : d ≠ 0)
    {p : ℝ} (hd_ne : d ≠ r ^ p - 1) (uStar : E) {c : E} (hc : c ≠ 0) :
    richardsonExtrapStep d (uStar + (h / r) ^ p • c) (uStar + h ^ p • c) ≠ uStar :=
  mt (richardsonExtrapStep_rpow_eq_iff hh hr hd p uStar hc).mp hd_ne

end RealModule

/-- Concrete dyadic wrong-denominator residual: applying `d = 3` (`2 ^ 2 - 1`) instead of `15`
(`2 ^ 4 - 1`) to `c * h ^ 4` under step-halving yields `uStar - (1 / 4) * c * h ^ 4`. -/
theorem richardsonExtrapStep_wrong_denom_pow_four (uStar c h : ℝ) :
    richardsonExtrapStep (3 : ℝ) (uStar + c * (h / 2) ^ 4) (uStar + c * h ^ 4) =
      uStar - (1 / 4) * c * h ^ 4 := by rw [richardsonExtrapStep_real]; ring

end StepReal

/-! ### 2. Lower-Triangular Recursive Extrapolation Tableau and Convergence Preservation -/

section TableauDivisionRing

variable {𝕜 E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Lower-triangular recursive Richardson extrapolation tableau `T_{g, k}` associated to a
denominator schedule `denom : ℕ → 𝕜` and base grid sequence `U : ℕ → E`, defined without natural
number subtraction. -/
def richardsonTableau (denom : ℕ → 𝕜) (U : ℕ → E) : ℕ → ℕ → E
  | g, 0 => U g
  | 0, _ + 1 => 0
  | g + 1, k + 1 =>
    richardsonExtrapStep (denom k)
      (richardsonTableau denom U (g + 1) k) (richardsonTableau denom U g k)

/-- Definitional pattern expansion of `NumericalAnalysis.richardsonTableau`. -/
theorem richardsonTableau_def (denom : ℕ → 𝕜) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau denom U g k =
      match g, k with
      | g, 0 => U g
      | 0, _ + 1 => 0
      | g + 1, k + 1 =>
        richardsonExtrapStep (denom k)
          (richardsonTableau denom U (g + 1) k) (richardsonTableau denom U g k) := by
  cases g <;> cases k <;> rfl

@[simp, grind =] theorem richardsonTableau_zero_right (denom : ℕ → 𝕜) (U : ℕ → E) (g : ℕ) :
    richardsonTableau denom U g 0 = U g := rfl

@[simp, grind =] theorem richardsonTableau_zero_left_succ (denom : ℕ → 𝕜) (U : ℕ → E) (k : ℕ) :
    richardsonTableau denom U 0 (k + 1) = 0 := rfl

@[simp, grind =] theorem richardsonTableau_succ_succ (denom : ℕ → 𝕜) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau denom U (g + 1) (k + 1) =
      richardsonExtrapStep (denom k)
        (richardsonTableau denom U (g + 1) k) (richardsonTableau denom U g k) := rfl

@[simp, grind =] theorem richardsonTableau_zero (denom : ℕ → 𝕜) (g k : ℕ) :
    richardsonTableau denom (0 : ℕ → E) g k = 0 := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => cases g with | zero => rfl | succ g => simp [ih]

/-- Global additivity of `richardsonTableau` in the input sequence `U`. -/
theorem richardsonTableau_add (denom : ℕ → 𝕜) (U V : ℕ → E) (g k : ℕ) :
    richardsonTableau denom (U + V) g k =
      richardsonTableau denom U g k + richardsonTableau denom V g k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | zero => simp
    | succ g => rw [richardsonTableau_succ_succ, ih (g + 1), ih g, richardsonExtrapStep_add]; rfl

/-- Global negation equivariance of `richardsonTableau`. -/
theorem richardsonTableau_neg (denom : ℕ → 𝕜) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau denom (-U) g k = -richardsonTableau denom U g k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | zero => simp
    | succ g => rw [richardsonTableau_succ_succ, ih (g + 1), ih g, richardsonExtrapStep_neg]; rfl

/-- Global subtraction preservation for `richardsonTableau`. -/
theorem richardsonTableau_sub (denom : ℕ → 𝕜) (U V : ℕ → E) (g k : ℕ) :
    richardsonTableau denom (U - V) g k =
      richardsonTableau denom U g k - richardsonTableau denom V g k := by
  rw [sub_eq_add_neg, richardsonTableau_add, richardsonTableau_neg, ← sub_eq_add_neg]

/-- Any `𝕜`-linear map commutes with `richardsonTableau`. -/
theorem richardsonTableau_map (L : E →ₗ[𝕜] F) (denom : ℕ → 𝕜) (U : ℕ → E) (g k : ℕ) :
    L (richardsonTableau denom U g k) = richardsonTableau denom (L ∘ U) g k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | zero => simp
    | succ g =>
      rw [richardsonTableau_succ_succ, richardsonExtrapStep_map, ih (g + 1), ih g,
        richardsonTableau_succ_succ]

/-- Finite-stencil locality on `k ≤ g`. -/
theorem richardsonTableau_congr (denom : ℕ → 𝕜) {U V : ℕ → E} {g k : ℕ} (hk : k ≤ g)
    (hUV : ∀ m, g ≤ m + k → m ≤ g → U m = V m) :
    richardsonTableau denom U g k = richardsonTableau denom V g k := by
  induction k generalizing g with
  | zero => exact hUV g (by omega) le_rfl
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
      rw [richardsonTableau_succ_succ, richardsonTableau_succ_succ,
        ih (Nat.le_succ_of_le hk') (fun m _ hm₂ ↦ hUV m (by omega) hm₂),
        ih hk' (fun m _ _ ↦ hUV m (by omega) (by omega))]

/-- On the lower triangle `k ≤ g`, `richardsonTableau` preserves constant sequences. -/
theorem richardsonTableau_const (denom : ℕ → 𝕜) (uStar : E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau denom (fun _ ↦ uStar) g k = uStar := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
      rw [richardsonTableau_succ_succ, ih (Nat.le_succ_of_le hk'), ih hk',
        richardsonExtrapStep_self]

/-- Affine shift invariance of `richardsonTableau` on the lower triangle `k ≤ g`. -/
theorem richardsonTableau_const_add (denom : ℕ → 𝕜) (uStar : E) (err : ℕ → E) {g k : ℕ}
    (hk : k ≤ g) :
    richardsonTableau denom (fun m ↦ uStar + err m) g k =
      uStar + richardsonTableau denom err g k := by
  change richardsonTableau denom ((fun _ ↦ uStar) + err) g k = _
  rw [richardsonTableau_add, richardsonTableau_const denom uStar hk]

/-- Sharpness of `k ≤ g` in `richardsonTableau_const`: at `(0, k + 1)` the entry is `0 ≠ uStar`. -/
theorem richardsonTableau_zero_left_succ_ne_of_ne_zero (denom : ℕ → 𝕜) {uStar : E}
    (hu : uStar ≠ 0) (k : ℕ) :
    richardsonTableau denom (fun _ ↦ uStar) 0 (k + 1) ≠ uStar := by
  rw [richardsonTableau_zero_left_succ]; exact hu.symm

/-- Practical stagnation stopping criterion: when `denom k ≠ 0`, `T_{g + 1, k + 1} = T_{g + 1, k}`
iff `T_{g + 1, k} = T_{g, k}`. -/
theorem richardsonTableau_succ_succ_eq_iff {denom : ℕ → 𝕜} (U : ℕ → E) (g : ℕ) {k : ℕ}
    (hd : denom k ≠ 0) :
    richardsonTableau denom U (g + 1) (k + 1) = richardsonTableau denom U (g + 1) k ↔
      richardsonTableau denom U (g + 1) k = richardsonTableau denom U g k := by
  rw [richardsonTableau_succ_succ]; exact richardsonExtrapStep_eq_left_iff hd _ _

end TableauDivisionRing

section TableauField

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Scalar homogeneity of `richardsonTableau` over a commutative field `𝕜`. -/
theorem richardsonTableau_smul (denom : ℕ → 𝕜) (a : 𝕜) (U : ℕ → E) (g k : ℕ) :
    richardsonTableau denom (a • U) g k = a • richardsonTableau denom U g k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | zero => simp
    | succ g => rw [richardsonTableau_succ_succ, ih (g + 1), ih g, richardsonExtrapStep_smul]; rfl

end TableauField

section TableauConvergence

/-- Fixed-column convergence preservation: in any normed space `E` over a normed field `𝕜`, if `U`
converges to `uStar` as `g → ∞`, then for every fixed `k`, `g ↦ richardsonTableau denom U g k` also
converges to `uStar`. -/
theorem tendsto_richardsonTableau_atTop {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (denom : ℕ → 𝕜) {U : ℕ → E} {uStar : E}
    (hU : Filter.Tendsto U Filter.atTop (nhds uStar)) (k : ℕ) :
    Filter.Tendsto (fun g ↦ richardsonTableau denom U g k) Filter.atTop (nhds uStar) := by
  induction k with
  | zero => exact hU
  | succ k ih =>
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have ih_shift :
        Filter.Tendsto (fun g ↦ richardsonTableau denom U (g + 1) k) Filter.atTop (nhds uStar) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr ih
    have hdiff :
        Filter.Tendsto
          (fun g ↦ (denom k)⁻¹ •
            (richardsonTableau denom U (g + 1) k - richardsonTableau denom U g k))
          Filter.atTop (nhds 0) := by
      simpa [sub_self, smul_zero] using (ih_shift.sub ih).const_smul (denom k)⁻¹
    simpa [richardsonTableau_succ_succ, richardsonExtrapStep_def, add_zero] using
      ih_shift.add hdiff

end TableauConvergence

/-! ### 3. Multi-Step Asymptotic Error Elimination and Quantitative Remainder Bounds -/

/-- Asymptotic Richardson denominator schedule `k ↦ r ^ (p k) - 1` associated to mesh-refinement
ratio `r` and error-exponent sequence `p : ℕ → ℝ`. -/
noncomputable def richardsonScheduleDenom (r : ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ := r ^ (p k) - 1

/-- Definitional expansion of `NumericalAnalysis.richardsonScheduleDenom`. -/
theorem richardsonScheduleDenom_def (r : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    richardsonScheduleDenom r p k = r ^ (p k) - 1 := rfl

/-- Positivity `0 < richardsonScheduleDenom r p k` when `1 < r` and `0 < p k`. -/
theorem richardsonScheduleDenom_pos {r : ℝ} (hr : 1 < r) {p : ℕ → ℝ} {k : ℕ} (hp : 0 < p k) :
    0 < richardsonScheduleDenom r p k := sub_pos.mpr (Real.one_lt_rpow hr hp)

/-- Nonvanishing of `richardsonScheduleDenom r p k` when `0 < r`, `r ≠ 1`, and `p k ≠ 0`. -/
theorem richardsonScheduleDenom_ne_zero {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {p : ℕ → ℝ} {k : ℕ}
    (hp : p k ≠ 0) : richardsonScheduleDenom r p k ≠ 0 := rpow_sub_one_ne_zero hr hr1 hp

section AsymptoticModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact multi-step product multiplier identity for any real power mode `(h₀ / r ^ m) ^ q • c`
when `0 < h₀`, `1 < r`, `∀ i, 0 < p i`, and `k ≤ g`. -/
theorem richardsonTableau_rpow_geom_of_pos {h₀ r : ℝ} (hh₀ : 0 < h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) (c : E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau (richardsonScheduleDenom r p) (fun m ↦ (h₀ / r ^ m) ^ q • c) g k =
      (∏ i ∈ Finset.range k, (r ^ (p i) - r ^ q) / (r ^ (p i) - 1)) • ((h₀ / r ^ g) ^ q • c) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : r ≠ 1 := hr.ne'
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
      set prodK : ℝ := ∏ i ∈ Finset.range k, (r ^ (p i) - r ^ q) / (r ^ (p i) - 1)
      have hstep : h₀ / r ^ (g + 1) = (h₀ / r ^ g) / r := by rw [pow_succ, div_div]
      have hh_pos : 0 < h₀ / r ^ g := div_pos hh₀ (pow_pos hr0 g)
      rw [richardsonTableau_succ_succ, ih (Nat.le_succ_of_le hk'), ih hk',
        smul_comm prodK _ c, smul_comm prodK _ c, hstep, richardsonScheduleDenom_def,
        richardsonExtrapStep_rpow_smul_of_pos hh_pos hr0 hr1 (hp k).ne' q (prodK • c),
        Finset.prod_range_succ, mul_comm prodK, mul_smul, smul_comm _ prodK c]

/-- Exact multi-step product multiplier identity for nonnegative power modes `0 ≤ q` and `0 ≤ h₀`
when `1 < r`, `∀ i, 0 < p i`, and `k ≤ g`. -/
theorem richardsonTableau_rpow_geom {h₀ r q : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (hq : 0 ≤ q) (c : E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau (richardsonScheduleDenom r p) (fun m ↦ (h₀ / r ^ m) ^ q • c) g k =
      (∏ i ∈ Finset.range k, (r ^ (p i) - r ^ q) / (r ^ (p i) - 1)) • ((h₀ / r ^ g) ^ q • c) := by
  rcases eq_or_lt_of_le hh₀ with rfl | hh₀_pos
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp only [zero_div, Real.rpow_zero, one_smul]
      rw [richardsonTableau_const _ c hk, Finset.prod_congr rfl fun i _ ↦
        div_self (rpow_sub_one_ne_zero (zero_lt_one.trans hr) hr.ne' (hp i).ne'),
        Finset.prod_const_one, one_smul]
    · simp only [zero_div, Real.zero_rpow hq_pos.ne', zero_smul, smul_zero]
      exact richardsonTableau_zero (E := E) (richardsonScheduleDenom r p) g k
  · exact richardsonTableau_rpow_geom_of_pos hh₀_pos hr hp q c hk

/-- Exact annihilation of the `j`-th asymptotic error mode `(h₀ / r ^ m) ^ (p j) • c` at every
tableau entry `(g, k)` with `j < k` and `k ≤ g`. -/
theorem richardsonTableau_rpow_geom_eq_zero_of_lt {h₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (c : E) {g k j : ℕ} (hj : j < k) (hk : k ≤ g) :
    richardsonTableau (richardsonScheduleDenom r p)
        (fun m ↦ (h₀ / r ^ m) ^ (p j) • c) g k = 0 := by
  rw [richardsonTableau_rpow_geom hh₀ hr hp (hp j).le c hk]
  have hprod : (∏ i ∈ Finset.range k, (r ^ (p i) - r ^ (p j)) / (r ^ (p i) - 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)
  rw [hprod, zero_smul]

private lemma richardsonTableau_sum_range {𝕜 F : Type*} [DivisionRing 𝕜] [AddCommGroup F]
    [Module 𝕜 F] (denom : ℕ → 𝕜) (n : ℕ) (f : ℕ → ℕ → F) (g k : ℕ) :
    richardsonTableau denom (fun m ↦ ∑ j ∈ Finset.range n, f j m) g k =
      ∑ j ∈ Finset.range n, richardsonTableau denom (f j) g k := by
  induction n with
  | zero => exact richardsonTableau_zero (E := F) denom g k
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    change richardsonTableau denom ((fun m ↦ ∑ j ∈ Finset.range n, f j m) + f n) g k = _
    rw [richardsonTableau_add, ih]

/-- Exact elimination of a `k`-term finite asymptotic error expansion (`k ≤ g`). -/
theorem richardsonTableau_asymptotic_sum_elim {h₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (uStar : E) (c : ℕ → E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau (richardsonScheduleDenom r p)
        (fun m ↦ uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j) g k = uStar := by
  rw [richardsonTableau_const_add _ uStar _ hk, richardsonTableau_sum_range]
  have hzero :
      ∑ j ∈ Finset.range k,
        richardsonTableau (richardsonScheduleDenom r p)
          (fun m ↦ (h₀ / r ^ m) ^ (p j) • c j) g k = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      richardsonTableau_rpow_geom_eq_zero_of_lt hh₀ hr hp (c j) (Finset.mem_range.mp hj) hk
  rw [hzero, add_zero]

end AsymptoticModule

section AsymptoticNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_richardsonTableau_le_of_rpow_bound_aux {h₀ r C q : ℝ} (hh₀ : 0 < h₀)
    (hr : 1 < r) {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {rem : ℕ → E}
    (hrem : ∀ m, ‖rem m‖ ≤ C * (h₀ / r ^ m) ^ q) {g k : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau (richardsonScheduleDenom r p) rem g k‖ ≤
      C * (∏ i ∈ Finset.range k, (r ^ (p i) + r ^ q) / (r ^ (p i) - 1)) * (h₀ / r ^ g) ^ q := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  induction k generalizing g with
  | zero => simpa using hrem g
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
      set d : ℝ := richardsonScheduleDenom r p k
      have hd_pos : 0 < d := richardsonScheduleDenom_pos hr (hp k)
      have hd_inv_nn : 0 ≤ d⁻¹ := inv_nonneg.mpr hd_pos.le
      have h1d_nn : 0 ≤ 1 + d⁻¹ := add_nonneg zero_le_one hd_inv_nn
      set prodK : ℝ := ∏ i ∈ Finset.range k, (r ^ (p i) + r ^ q) / (r ^ (p i) - 1) with hprodK
      let TF := richardsonTableau (richardsonScheduleDenom r p) rem (g + 1) k
      let TC := richardsonTableau (richardsonScheduleDenom r p) rem g k
      have hfine : ‖TF‖ ≤ C * prodK * (h₀ / r ^ (g + 1)) ^ q := ih (Nat.le_succ_of_le hk')
      have hscale : (h₀ / r ^ g) ^ q = r ^ q * (h₀ / r ^ (g + 1)) ^ q := by
        have hstep : h₀ / r ^ (g + 1) = (h₀ / r ^ g) / r := by rw [pow_succ, div_div]
        rw [hstep, Real.div_rpow (div_nonneg hh₀.le (pow_nonneg hr0.le g)) hr0.le q,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr0 q).ne']
      have hcoarse : ‖TC‖ ≤ C * prodK * (r ^ q * (h₀ / r ^ (g + 1)) ^ q) := hscale ▸ ih hk'
      rw [richardsonTableau_succ_succ, richardsonExtrapStep_eq_sub_smul]
      have htri : ‖(1 + d⁻¹) • TF - d⁻¹ • TC‖ ≤
          (1 + d⁻¹) * (C * prodK * (h₀ / r ^ (g + 1)) ^ q) +
            d⁻¹ * (C * prodK * (r ^ q * (h₀ / r ^ (g + 1)) ^ q)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1d_nn, Real.norm_of_nonneg hd_inv_nn]
        exact add_le_add (mul_le_mul_of_nonneg_left hfine h1d_nn)
          (mul_le_mul_of_nonneg_left hcoarse hd_inv_nn)
      refine htri.trans_eq ?_
      have hd_alg : (1 + d⁻¹) + d⁻¹ * r ^ q = (r ^ (p k) + r ^ q) / (r ^ (p k) - 1) := by
        have hd_eq : d = r ^ (p k) - 1 := rfl
        rw [hd_eq]; field_simp [show r ^ (p k) - 1 ≠ 0 from hd_eq ▸ hd_pos.ne']; ring
      rw [Finset.prod_range_succ, ← hprodK, ← hd_alg]; ring

/-- Sharp triangle-inequality stability bound for `richardsonTableau (richardsonScheduleDenom r p)`
on any perturbation sequence satisfying `‖rem m‖ ≤ C * (h₀ / r ^ m) ^ q` (`0 ≤ q`, `k ≤ g`). -/
theorem norm_richardsonTableau_le_of_rpow_bound {h₀ r C q : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    (hq : 0 ≤ q) {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {rem : ℕ → E}
    (hrem : ∀ m, ‖rem m‖ ≤ C * (h₀ / r ^ m) ^ q) {g k : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau (richardsonScheduleDenom r p) rem g k‖ ≤
      C * (∏ i ∈ Finset.range k, (r ^ (p i) + r ^ q) / (r ^ (p i) - 1)) * (h₀ / r ^ g) ^ q := by
  rcases eq_or_lt_of_le hh₀ with rfl | hh₀_pos
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simpa using norm_richardsonTableau_le_of_rpow_bound_aux zero_lt_one hr hp
        (C := C) (q := 0) (fun m ↦ by simpa using hrem m) hk
    · have hzero : rem = 0 := funext fun m ↦ norm_le_zero_iff.mp <| by
        simpa [Real.zero_rpow hq_pos.ne'] using hrem m
      simp [hzero, Real.zero_rpow hq_pos.ne']
  · exact norm_richardsonTableau_le_of_rpow_bound_aux hh₀_pos hr hp hrem hk

/-- Bauer--Rutishauser--Stiefel uniform perturbation / roundoff stability bound (`‖rem m‖ ≤ ε`). -/
theorem norm_richardsonTableau_le_of_uniform_bound {r ε : ℝ} (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {rem : ℕ → E} (hrem : ∀ m, ‖rem m‖ ≤ ε) {g k : ℕ}
    (hk : k ≤ g) :
    ‖richardsonTableau (richardsonScheduleDenom r p) rem g k‖ ≤
      ε * ∏ i ∈ Finset.range k, (r ^ (p i) + 1) / (r ^ (p i) - 1) := by
  simpa using norm_richardsonTableau_le_of_rpow_bound_aux zero_lt_one hr hp
    (C := ε) (q := 0) (fun m ↦ by simpa using hrem m) hk

/-- Quantitative `O((h₀ / r ^ g) ^ (p k))` error bound for `richardsonTableau` when `U` admits a
`k`-term asymptotic expansion with `O((h₀ / r ^ m) ^ (p k))` remainder. -/
theorem norm_richardsonTableau_sub_le_of_asymptotic_bound {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀)
    (hr : 1 < r) {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {U : ℕ → E} {uStar : E} {c : ℕ → E} {k : ℕ}
    (hrem : ∀ m, ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j)‖ ≤
      C * (h₀ / r ^ m) ^ (p k))
    {g : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau (richardsonScheduleDenom r p) U g k - uStar‖ ≤
      C * (∏ i ∈ Finset.range k, (r ^ (p i) + r ^ (p k)) / (r ^ (p i) - 1)) *
        (h₀ / r ^ g) ^ (p k) := by
  let S : ℕ → E := fun m ↦ uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j
  have hU : U = S + fun m ↦ U m - S m := by ext m; exact (add_sub_cancel (S m) (U m)).symm
  rw [hU, richardsonTableau_add, richardsonTableau_asymptotic_sum_elim hh₀ hr hp uStar c hk,
    add_sub_cancel_left]
  exact norm_richardsonTableau_le_of_rpow_bound hh₀ hr (hp k).le hp hrem hk

/-- Quantitative `O((h₀ / r ^ g) ^ (p k))` error bound in explicit additive-remainder form. -/
theorem norm_richardsonTableau_add_rem_sub_le {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) (uStar : E) (c : ℕ → E) {rem : ℕ → E} {k : ℕ}
    (hrem : ∀ m, ‖rem m‖ ≤ C * (h₀ / r ^ m) ^ (p k)) {g : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau (richardsonScheduleDenom r p)
        (fun m ↦ uStar + (∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j) + rem m) g k -
          uStar‖ ≤
      C * (∏ i ∈ Finset.range k, (r ^ (p i) + r ^ (p k)) / (r ^ (p i) - 1)) *
        (h₀ / r ^ g) ^ (p k) :=
  norm_richardsonTableau_sub_le_of_asymptotic_bound (c := c) hh₀ hr hp
    (fun m ↦ by simpa [add_sub_cancel_left] using hrem m) hk

/-- Convergence `T_{g, k} → uStar` as `g → ∞` deduced from the `k`-term asymptotic bound. -/
theorem tendsto_richardsonTableau_of_asymptotic_bound {h₀ r C : ℝ} (hh₀ : 0 ≤ h₀) (hr : 1 < r)
    {p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {U : ℕ → E} {uStar : E} {c : ℕ → E} {k : ℕ}
    (hrem : ∀ m, ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / r ^ m) ^ (p j) • c j)‖ ≤
      C * (h₀ / r ^ m) ^ (p k)) :
    Filter.Tendsto (fun g ↦ richardsonTableau (richardsonScheduleDenom r p) U g k)
      Filter.atTop (nhds uStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hgeom : Filter.Tendsto (fun g : ℕ ↦ ((r ^ (p k))⁻¹) ^ g) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hr (hp k)))
  have hrpow : Filter.Tendsto (fun g : ℕ ↦ (h₀ / r ^ g) ^ (p k)) Filter.atTop (nhds 0) := by
    refine (by simpa [mul_zero] using hgeom.const_mul (h₀ ^ (p k)) :
      Filter.Tendsto (fun g : ℕ ↦ h₀ ^ (p k) * ((r ^ (p k))⁻¹) ^ g) Filter.atTop (nhds 0)).congr
      fun g ↦ ?_
    have hrpow_g : (r ^ g) ^ (p k) = (r ^ (p k)) ^ g := by
      rw [← Real.rpow_natCast r g, ← Real.rpow_mul hr0.le, mul_comm, Real.rpow_mul hr0.le,
        Real.rpow_natCast]
    rw [Real.div_rpow hh₀ (pow_nonneg hr0.le g) (p k), hrpow_g, div_eq_mul_inv, inv_pow]
  set K : ℝ := C * ∏ i ∈ Finset.range k, (r ^ (p i) + r ^ (p k)) / (r ^ (p i) - 1)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [mul_zero] using hrpow.const_mul K)
  filter_upwards [Filter.eventually_ge_atTop k] with g hg
  exact norm_richardsonTableau_sub_le_of_asymptotic_bound hh₀ hr hp hrem hg

end AsymptoticNormed

section APosteriori

/-- Decomposition `richardsonExtrapStep d uFine uCoarse - uStar = (uFine - uStar) +
d⁻¹ • (uFine - uCoarse)` underlying Richardson a posteriori error estimation. -/
theorem richardsonExtrapStep_sub_target {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (d : 𝕜) (uFine uCoarse uStar : E) :
    richardsonExtrapStep d uFine uCoarse - uStar = (uFine - uStar) + d⁻¹ • (uFine - uCoarse) := by
  rw [richardsonExtrapStep_def]; abel

/-- Two-sided a posteriori error bound: `‖d⁻¹ • (uFine - uCoarse)‖` approximates `‖uFine - uStar‖`
within `‖richardsonExtrapStep d uFine uCoarse - uStar‖`. -/
theorem abs_norm_sub_sub_norm_richardsonExtrapStep_le {𝕜 E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (d : 𝕜) (uFine uCoarse uStar : E) :
    |‖uFine - uStar‖ - ‖d⁻¹ • (uFine - uCoarse)‖| ≤
      ‖richardsonExtrapStep d uFine uCoarse - uStar‖ := by
  have h := abs_norm_sub_norm_le (uFine - uStar) (-(d⁻¹ • (uFine - uCoarse)))
  rwa [norm_neg, sub_neg_eq_add, ← richardsonExtrapStep_sub_target] at h

/-- Tableau a posteriori error certification via column-`k` differences. -/
theorem abs_norm_richardsonTableau_sub_le {𝕜 E : Type*} [DivisionRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] (denom : ℕ → 𝕜) (U : ℕ → E) (uStar : E) (g k : ℕ) :
    |‖richardsonTableau denom U (g + 1) k - uStar‖ -
        ‖(denom k)⁻¹ • (richardsonTableau denom U (g + 1) k - richardsonTableau denom U g k)‖| ≤
      ‖richardsonTableau denom U (g + 1) (k + 1) - uStar‖ := by
  rw [richardsonTableau_succ_succ]
  exact abs_norm_sub_sub_norm_richardsonExtrapStep_le (denom k) _ _ uStar

end APosteriori

/-! ### 4. Constant-Denominator Affine Tableaux and Geometric Error Contraction -/

section ConstDenomDivisionRing

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Constant-denominator Richardson extrapolation tableau `richardsonTableau (fun _ ↦ d) U`. -/
def constDenomTableau (d : 𝕜) (U : ℕ → E) : ℕ → ℕ → E := richardsonTableau (fun _ ↦ d) U

/-- Definitional expansion of `NumericalAnalysis.constDenomTableau`. -/
theorem constDenomTableau_def (d : 𝕜) (U : ℕ → E) :
    constDenomTableau d U = richardsonTableau (fun _ ↦ d) U := rfl

@[simp, grind =] theorem constDenomTableau_zero_right (d : 𝕜) (U : ℕ → E) (g : ℕ) :
    constDenomTableau d U g 0 = U g := rfl

@[simp, grind =] theorem constDenomTableau_zero_left_succ (d : 𝕜) (U : ℕ → E) (k : ℕ) :
    constDenomTableau d U 0 (k + 1) = 0 := rfl

@[simp, grind =] theorem constDenomTableau_succ_succ (d : 𝕜) (U : ℕ → E) (g k : ℕ) :
    constDenomTableau d U (g + 1) (k + 1) =
      richardsonExtrapStep d (constDenomTableau d U (g + 1) k) (constDenomTableau d U g k) := rfl

/-- Constant preservation for `constDenomTableau` on `k ≤ g`. -/
theorem constDenomTableau_const (d : 𝕜) (uStar : E) {g k : ℕ} (hk : k ≤ g) :
    constDenomTableau d (fun _ ↦ uStar) g k = uStar := richardsonTableau_const (fun _ ↦ d) uStar hk

/-- Affine shift invariance for `constDenomTableau` on `k ≤ g`. -/
theorem constDenomTableau_const_add (d : 𝕜) (uStar : E) (err : ℕ → E) {g k : ℕ} (hk : k ≤ g) :
    constDenomTableau d (fun m ↦ uStar + err m) g k = uStar + constDenomTableau d err g k :=
  richardsonTableau_const_add (fun _ ↦ d) uStar err hk

end ConstDenomDivisionRing

section ConstDenomField

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Homogeneous geometric-mode formula for `constDenomTableau` (`k ≤ g`). -/
theorem constDenomTableau_pow_smul (d q : 𝕜) (c : E) {g k : ℕ} (hk : k ≤ g) :
    constDenomTableau d (fun m ↦ (q ^ m) • c) g k =
      (((1 + d⁻¹) * q - d⁻¹) ^ k * q ^ (g - k)) • c := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hk' : k ≤ g := Nat.le_of_succ_le_succ hk
      rw [constDenomTableau_succ_succ, ih (Nat.le_succ_of_le hk'), ih hk',
        Nat.succ_sub_succ_eq_sub g k, Nat.succ_sub hk', pow_succ,
        richardsonExtrapStep_eq_sub_smul, smul_smul, smul_smul, ← sub_smul]
      congr 1; ring

/-- Affine geometric-mode formula for `constDenomTableau` over an arbitrary field `𝕜` (`k ≤ g`). -/
theorem constDenomTableau_geom_mode (d q : 𝕜) (uStar c : E) {g k : ℕ} (hk : k ≤ g) :
    constDenomTableau d (fun m ↦ uStar + (q ^ m) • c) g k =
      uStar + (((1 + d⁻¹) * q - d⁻¹) ^ k * q ^ (g - k)) • c := by
  rw [constDenomTableau_const_add d uStar _ hk, constDenomTableau_pow_smul d q c hk]

/-- Main-diagonal (`g = k`) specialization of `constDenomTableau_geom_mode`. -/
theorem constDenomTableau_geom_mode_diag (d q : 𝕜) (uStar c : E) (g : ℕ) :
    constDenomTableau d (fun m ↦ uStar + (q ^ m) • c) g g =
      uStar + (((1 + d⁻¹) * q - d⁻¹) ^ g) • c := by
  simpa using constDenomTableau_geom_mode d q uStar c (le_rfl : g ≤ g)

end ConstDenomField

/-- Dyadic pre-asymptotic contraction for `d = 3` and `q = 1 / 2` on `ℝ` (`k ≤ g`). -/
theorem constDenomTableau_three_half_pow (uStar c : ℝ) {g k : ℕ} (hk : k ≤ g) :
    constDenomTableau (3 : ℝ) (fun m ↦ uStar + c * (1 / 2 : ℝ) ^ m) g k =
      uStar + c * (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ g := by
  have hseq : (fun m ↦ uStar + c * (1 / 2 : ℝ) ^ m) = fun m ↦ uStar + ((1 / 2 : ℝ) ^ m) • c := by
    ext m; simp [smul_eq_mul, mul_comm]
  rw [hseq, constDenomTableau_geom_mode (3 : ℝ) (1 / 2 : ℝ) uStar c hk, smul_eq_mul]
  have hmu : (1 + (3 : ℝ)⁻¹) * (1 / 2 : ℝ) - (3 : ℝ)⁻¹ = (1 / 3 : ℝ) := by norm_num
  have h13 : (1 / 3 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hpow : (1 / 2 : ℝ) ^ g = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (g - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hmu, h13, hpow]; ring

/-- Diagonal (`g = k`) dyadic contraction for `d = 3` and `q = 1 / 2` on `ℝ`. -/
theorem constDenomTableau_three_half_pow_diag (uStar c : ℝ) (g : ℕ) :
    constDenomTableau (3 : ℝ) (fun m ↦ uStar + c * (1 / 2 : ℝ) ^ m) g g =
      uStar + c * (1 / 3 : ℝ) ^ g := by
  rw [constDenomTableau_three_half_pow uStar c (le_rfl : g ≤ g), mul_assoc, ← mul_pow]; norm_num

/-! ### 5. Dyadic Runge--Kutta and Romberg Schedules and Sharpness Witnesses -/

/-- Asymptotic error-exponent sequence `k ↦ 4 + k` for classical fourth-order Runge--Kutta (RK4). -/
def rk4Exponent (k : ℕ) : ℝ := 4 + (k : ℝ)

/-- Definitional expansion of `NumericalAnalysis.rk4Exponent`. -/
theorem rk4Exponent_def (k : ℕ) : rk4Exponent k = 4 + (k : ℝ) := rfl

private lemma rk4Exponent_eq_natCast (k : ℕ) : rk4Exponent k = ((4 + k : ℕ) : ℝ) := by
  simp [rk4Exponent_def]

/-- Positivity of `rk4Exponent k`. -/
theorem rk4Exponent_pos (k : ℕ) : 0 < rk4Exponent k := by rw [rk4Exponent_def]; positivity

/-- Step-halving (`r = 2`) RK4 Richardson denominator schedule `2 ^ (4 + k) - 1` (`15, 31, ...`). -/
noncomputable def rk4ScheduleDenom (k : ℕ) : ℝ := richardsonScheduleDenom 2 rk4Exponent k

/-- Definitional expansion of `NumericalAnalysis.rk4ScheduleDenom`. -/
theorem rk4ScheduleDenom_def (k : ℕ) :
    rk4ScheduleDenom k = richardsonScheduleDenom 2 rk4Exponent k := rfl

/-- Natural-power evaluation `rk4ScheduleDenom k = 2 ^ (4 + k) - 1`. -/
theorem rk4ScheduleDenom_eq_pow (k : ℕ) : rk4ScheduleDenom k = (2 : ℝ) ^ (4 + k) - 1 := by
  rw [rk4ScheduleDenom_def, richardsonScheduleDenom_def, rk4Exponent_eq_natCast, Real.rpow_natCast]

@[simp, grind =] theorem rk4ScheduleDenom_zero : rk4ScheduleDenom 0 = 15 := by
  rw [rk4ScheduleDenom_eq_pow]; norm_num

@[simp, grind =] theorem rk4ScheduleDenom_one : rk4ScheduleDenom 1 = 31 := by
  rw [rk4ScheduleDenom_eq_pow]; norm_num

@[simp, grind =] theorem rk4ScheduleDenom_two : rk4ScheduleDenom 2 = 63 := by
  rw [rk4ScheduleDenom_eq_pow]; norm_num

/-- Even-power Euler--Maclaurin asymptotic exponent sequence `k ↦ 2 * (k + 1)` (`2, 4, 6, ...`). -/
def rombergExponent (k : ℕ) : ℝ := 2 * ((k : ℝ) + 1)

/-- Definitional expansion of `NumericalAnalysis.rombergExponent`. -/
theorem rombergExponent_def (k : ℕ) : rombergExponent k = 2 * ((k : ℝ) + 1) := rfl

private lemma rombergExponent_eq_natCast (k : ℕ) : rombergExponent k = ((2 * (k + 1) : ℕ) : ℝ) := by
  rw [rombergExponent_def]; push_cast; ring

private lemma two_rpow_rombergExponent (k : ℕ) :
    (2 : ℝ) ^ rombergExponent k = (4 : ℝ) ^ (k + 1) := by
  rw [rombergExponent_eq_natCast, Real.rpow_natCast, pow_mul]; norm_num

/-- Positivity of `rombergExponent k`. -/
theorem rombergExponent_pos (k : ℕ) : 0 < rombergExponent k := by
  rw [rombergExponent_def]; positivity

/-- Step-halving (`r = 2`) Romberg denominator schedule `4 ^ (k + 1) - 1` (`3, 15, 63, ...`). -/
noncomputable def rombergScheduleDenom (k : ℕ) : ℝ := richardsonScheduleDenom 2 rombergExponent k

/-- Definitional expansion of `NumericalAnalysis.rombergScheduleDenom`. -/
theorem rombergScheduleDenom_def (k : ℕ) :
    rombergScheduleDenom k = richardsonScheduleDenom 2 rombergExponent k := rfl

/-- Closed-form evaluation `rombergScheduleDenom k = 4 ^ (k + 1) - 1`. -/
theorem rombergScheduleDenom_eq_pow (k : ℕ) : rombergScheduleDenom k = (4 : ℝ) ^ (k + 1) - 1 := by
  rw [rombergScheduleDenom_def, richardsonScheduleDenom_def, two_rpow_rombergExponent]

@[simp, grind =] theorem rombergScheduleDenom_zero : rombergScheduleDenom 0 = 3 := by
  rw [rombergScheduleDenom_eq_pow]; norm_num

@[simp, grind =] theorem rombergScheduleDenom_one : rombergScheduleDenom 1 = 15 := by
  rw [rombergScheduleDenom_eq_pow]; norm_num

@[simp, grind =] theorem rombergScheduleDenom_two : rombergScheduleDenom 2 = 63 := by
  rw [rombergScheduleDenom_eq_pow]; norm_num

section ScheduleCorollaries

/-- Exact elimination of the first `k` RK4 error powers `(h₀ / 2 ^ m) ^ (4 + j)` (`k ≤ g`). -/
theorem richardsonTableau_rk4_elim {E : Type*} [AddCommGroup E] [Module ℝ E] {h₀ : ℝ} (hh₀ : 0 ≤ h₀)
    (uStar : E) (c : ℕ → E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau rk4ScheduleDenom
        (fun m ↦ uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (4 + j) • c j) g k = uStar := by
  rw [show rk4ScheduleDenom = richardsonScheduleDenom 2 rk4Exponent from rfl]
  simpa only [rk4Exponent_eq_natCast, Real.rpow_natCast] using
    richardsonTableau_asymptotic_sum_elim hh₀ one_lt_two rk4Exponent_pos uStar c hk

/-- Quantitative `O((h₀ / 2 ^ g) ^ (4 + k))` rate for dyadic RK4 extrapolation (`k ≤ g`). -/
theorem norm_richardsonTableau_rk4_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h₀ C : ℝ} (hh₀ : 0 ≤ h₀) {U : ℕ → E} {uStar : E} {c : ℕ → E} {k : ℕ}
    (hrem : ∀ m, ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (4 + j) • c j)‖ ≤
      C * (h₀ / (2 : ℝ) ^ m) ^ (4 + k))
    {g : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau rk4ScheduleDenom U g k - uStar‖ ≤
      C * (∏ i ∈ Finset.range k,
          ((2 : ℝ) ^ (4 + i) + (2 : ℝ) ^ (4 + k)) / ((2 : ℝ) ^ (4 + i) - 1)) *
        (h₀ / (2 : ℝ) ^ g) ^ (4 + k) := by
  have hrem' : ∀ m,
      ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (rk4Exponent j) • c j)‖ ≤
        C * (h₀ / (2 : ℝ) ^ m) ^ (rk4Exponent k) := fun m ↦ by
    simpa only [rk4Exponent_eq_natCast, Real.rpow_natCast] using hrem m
  rw [show rk4ScheduleDenom = richardsonScheduleDenom 2 rk4Exponent from rfl]
  simpa only [rk4Exponent_eq_natCast, Real.rpow_natCast] using
    norm_richardsonTableau_sub_le_of_asymptotic_bound hh₀ one_lt_two rk4Exponent_pos hrem' hk

/-- Exact elimination of the first `k` even Euler--Maclaurin error powers (`k ≤ g`). -/
theorem richardsonTableau_romberg_elim {E : Type*} [AddCommGroup E] [Module ℝ E] {h₀ : ℝ}
    (hh₀ : 0 ≤ h₀) (uStar : E) (c : ℕ → E) {g k : ℕ} (hk : k ≤ g) :
    richardsonTableau rombergScheduleDenom
        (fun m ↦ uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (2 * (j + 1)) • c j) g k =
      uStar := by
  rw [show rombergScheduleDenom = richardsonScheduleDenom 2 rombergExponent from rfl]
  simpa only [rombergExponent_eq_natCast, Real.rpow_natCast] using
    richardsonTableau_asymptotic_sum_elim hh₀ one_lt_two rombergExponent_pos uStar c hk

/-- Quantitative `O((h₀ / 2 ^ g) ^ (2 * (k + 1)))` rate for Romberg extrapolation (`k ≤ g`). -/
theorem norm_richardsonTableau_romberg_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h₀ C : ℝ} (hh₀ : 0 ≤ h₀) {U : ℕ → E} {uStar : E} {c : ℕ → E} {k : ℕ}
    (hrem : ∀ m, ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (2 * (j + 1)) • c j)‖ ≤
      C * (h₀ / (2 : ℝ) ^ m) ^ (2 * (k + 1)))
    {g : ℕ} (hk : k ≤ g) :
    ‖richardsonTableau rombergScheduleDenom U g k - uStar‖ ≤
      C * (∏ i ∈ Finset.range k,
          ((4 : ℝ) ^ (i + 1) + (4 : ℝ) ^ (k + 1)) / ((4 : ℝ) ^ (i + 1) - 1)) *
        (h₀ / (2 : ℝ) ^ g) ^ (2 * (k + 1)) := by
  have hrem' : ∀ m,
      ‖U m - (uStar + ∑ j ∈ Finset.range k, (h₀ / (2 : ℝ) ^ m) ^ (rombergExponent j) • c j)‖ ≤
        C * (h₀ / (2 : ℝ) ^ m) ^ (rombergExponent k) := fun m ↦ by
    simpa only [rombergExponent_eq_natCast, Real.rpow_natCast] using hrem m
  have hbound :=
    norm_richardsonTableau_sub_le_of_asymptotic_bound hh₀ one_lt_two rombergExponent_pos hrem' hk
  rw [← show rombergScheduleDenom = richardsonScheduleDenom 2 rombergExponent from rfl] at hbound
  refine hbound.trans_eq ?_
  rw [Finset.prod_congr rfl fun i _ ↦ by rw [two_rpow_rombergExponent, two_rpow_rombergExponent],
    rombergExponent_eq_natCast, Real.rpow_natCast]

end ScheduleCorollaries

section Witnesses

/-- Euler--Maclaurin quartic quadrature benchmark: `T_{0, 0} = 1/2 ≠ 1/5`, Simpson's step
`T_{1, 1} = 5/24 ≠ 1/5`, and Boole's step `T_{2, 2} = 1/5` exactly. -/
theorem romberg_quartic_trapezoidal_witness :
    let U : ℕ → ℝ := fun m ↦
      (1 / 5 : ℝ) + (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2 - (1 / 30 : ℝ) * (1 / (2 : ℝ) ^ m) ^ 4
    richardsonTableau rombergScheduleDenom U 0 0 = 1 / 2 ∧
      richardsonTableau rombergScheduleDenom U 0 0 ≠ 1 / 5 ∧
      richardsonTableau rombergScheduleDenom U 1 1 = 5 / 24 ∧
      richardsonTableau rombergScheduleDenom U 1 1 ≠ 1 / 5 ∧
      richardsonTableau rombergScheduleDenom U 2 2 = 1 / 5 := by
  dsimp only; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  all_goals
    simp only [richardsonTableau_succ_succ, richardsonTableau_zero_right, rombergScheduleDenom_zero,
      rombergScheduleDenom_one, richardsonExtrapStep_real]; norm_num

/-- Non-degenerate vector-valued (`ℝ × ℝ`) two-mode Romberg witness with genuine sixth-order
remainder, jointly instantiating `norm_richardsonTableau_romberg_sub_le` at `k = 2`. -/
theorem romberg_prod_remainder_witness :
    let uStar : ℝ × ℝ := (1, -2)
    let S : ℕ → ℝ × ℝ := fun m ↦ uStar + ((1 / (2 : ℝ) ^ m) ^ 2 • ((3 : ℝ), (-1 : ℝ)) +
      (1 / (2 : ℝ) ^ m) ^ 4 • ((-2 : ℝ), (4 : ℝ)))
    let rem : ℕ → ℝ × ℝ := fun m ↦ (1 / (2 : ℝ) ^ m) ^ 6 • ((-1 : ℝ) ^ m, (1 / 2 : ℝ))
    let V : ℕ → ℝ × ℝ := fun m ↦ S m + rem m
    ‖V 0 - uStar‖ > 0 ∧ (∀ m, ‖V m - S m‖ = (1 / (2 : ℝ) ^ m) ^ 6) ∧
      (∀ g, 2 ≤ g → ‖richardsonTableau rombergScheduleDenom V g 2 - uStar‖ ≤
        (1088 / 9 : ℝ) * (1 / (2 : ℝ) ^ g) ^ 6) := by
  intro uStar S rem V
  have hnorm_rem : ∀ m : ℕ, ‖V m - S m‖ = (1 / (2 : ℝ) ^ m) ^ 6 := fun m ↦ by
    have hunit : ‖((-1 : ℝ) ^ m, (1 / 2 : ℝ))‖ = 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    rw [show V m - S m = rem m from add_sub_cancel_left (S m) (rem m), norm_smul,
      Real.norm_of_nonneg (by positivity), hunit, mul_one]
  refine ⟨?_, hnorm_rem, ?_⟩
  · have hv0 : V 0 - uStar = ((2 : ℝ), (7 / 2 : ℝ)) := by
      ext <;> simp [V, S, rem, uStar] <;> norm_num
    rw [hv0, Prod.norm_def]; norm_num
  · intro g hg
    let c : ℕ → ℝ × ℝ | 0 => (3, -1) | 1 => (-2, 4) | _ + 2 => 0
    have hrem : ∀ m, ‖V m - (uStar + ∑ j ∈ Finset.range 2, (1 / (2 : ℝ) ^ m) ^ (2 * (j + 1)) •
        c j)‖ ≤ 1 * (1 / (2 : ℝ) ^ m) ^ (2 * (2 + 1)) := fun m ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simpa [S, c, zero_add, one_mul] using (hnorm_rem m).le
    have hb := norm_richardsonTableau_romberg_sub_le (h₀ := 1) (C := 1) zero_le_one hrem hg
    refine hb.trans_eq ?_; rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num

/-- Schedule-mismatch residual: applying Romberg denominators (`3, 15`) to a two-mode RK4 expansion
annihilates `h₀ ^ 4` at `(2, 2)` while leaving `(7 / 720) * c₁ * h₀ ^ 5`. -/
theorem romberg_rk4_mismatch_residual (uStar c₀ c₁ h₀ : ℝ) :
    richardsonTableau rombergScheduleDenom
        (fun m ↦ uStar + c₀ * (h₀ / (2 : ℝ) ^ m) ^ 4 + c₁ * (h₀ / (2 : ℝ) ^ m) ^ 5) 2 2 =
      uStar + (7 / 720 : ℝ) * c₁ * h₀ ^ 5 := by
  simp only [richardsonTableau_succ_succ, richardsonTableau_zero_right, rombergScheduleDenom_zero,
    rombergScheduleDenom_one, richardsonExtrapStep_real]; ring

/-- Schedule-mismatch sharpness witness: for `0 < h₀` and `c₁ ≠ 0`, two Romberg steps fail to
eliminate the `h₀ ^ 5` RK4 error mode. -/
theorem romberg_rk4_mismatch_ne (uStar c₀ : ℝ) {c₁ h₀ : ℝ} (hc₁ : c₁ ≠ 0) (hh₀ : 0 < h₀) :
    richardsonTableau rombergScheduleDenom
      (fun m ↦ uStar + c₀ * (h₀ / (2 : ℝ) ^ m) ^ 4 + c₁ * (h₀ / (2 : ℝ) ^ m) ^ 5) 2 2 ≠ uStar := by
  rw [romberg_rk4_mismatch_residual]; intro heq
  exact mul_ne_zero (mul_ne_zero (by norm_num : (7 / 720 : ℝ) ≠ 0) hc₁) (pow_ne_zero 5 hh₀.ne')
    (by linarith)

end Witnesses

end NumericalAnalysis
