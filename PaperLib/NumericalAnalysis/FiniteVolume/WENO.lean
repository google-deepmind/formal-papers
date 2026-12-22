module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import PaperLib.NumericalAnalysis.FiniteVolume.TENO

/-!
# WENO-Z Nonlinear Weights, Compact WENO Reconstruction, and Bivariate Smoothness Indicators

Finite-volume WENO infrastructure built directly on canonical `Fin (m + 1) → ℝ`,
arbitrary real modules `Module ℝ E`, multivariate polynomials `MvPolynomial (Fin 2) ℝ`, and
two-dimensional Lebesgue measure `MeasureTheory.volume` (zero proxy structures):

1. **WENO-Z nonlinear weights and stencil blending** (Borges–Carmona–Costa–Don):
   the global fourth-order oscillation indicator `wenoZTau`, unnormalized weights
   `wenoZRawWeight`, normalized simplex weights `wenoZWeight`, and linear stencil blending
   `wenoZBlend` over any real module. We establish nonnegativity, exact vanishing characterization
   `wenoZTau_eq_zero_iff`, partition of unity (`wenoZWeight_nonneg`, `wenoZWeight_pos`,
   `wenoZWeight_le_one`, `sum_wenoZWeight_eq_one`), recovery of optimal linear weights
   (`wenoZWeight_of_tau_zero`, `wenoZWeight_of_const_si`, `wenoZWeight_of_eq_si`), the exact
   algebraic perturbation identity `wenoZWeight_sub_linear` with sharp perturbation bounds
   (`abs_wenoZWeight_sub_linear_le_of_le`, `abs_wenoZWeight_sub_linear_le`), monotonicity and
   discontinuity weight suppression (`wenoZWeight_div_linear_le_of_le`,
   `wenoZWeight_div_linear_lt_of_lt`, `wenoZWeight_le_ratio_of_le`,
   `wenoZWeight_le_factored_ratio`), constant reproduction (`wenoZBlend_const`), and exact
   preservation of arbitrary linear functionals (`wenoZBlend_map_linear`, covering cell-average
   conservation).
2. **Compact WENO (CWENO) central polynomial reconstruction** (Levy–Puppo–Russo):
   the central stencil reconstruction `cwenoCentral`, assembled stencil family `cwenoStencils`,
   and full nonlinear reconstruction `cwenoRecon` on any real vector space. We establish exact
   recovery of the optimal high-order polynomial under linear weights (`cweno_optimal_combination`),
   constant reproduction (`cwenoCentral_const`, `cwenoRecon_const`), smooth-limit recovery
   (`cwenoRecon_eq_pOpt_of_tau_zero`, `cwenoRecon_eq_pOpt_of_const_si`), the exact reconstruction
   deviation identity `cwenoRecon_sub_pOpt`, and exact preservation of linear functionals
   (`cwenoCentral_map_linear`, `cwenoRecon_map_linear`).
3. **Bivariate Jiang–Shu smoothness indicator on `MvPolynomial (Fin 2) ℝ`**:
   iterated formal partial derivatives `mvPolyPartial` and the 2D $L^2$ smoothness indicator
   `bivSmoothnessIndicator` integrated over any set `V : Set (Fin 2 → ℝ)` with respect to
   `MeasureTheory.volume`, realized as the `d = 2` specializations of `mvPolyMultiPartial` and
   `mvSmoothnessIndicator` (`mvPolyPartial_eq_mvPolyMultiPartial`,
   `bivSmoothnessIndicator_eq_mvSmoothnessIndicator`). We establish nonnegativity
   (`bivSmoothnessIndicator_nonneg`), vanishing on constants (`bivSmoothnessIndicator_C`),
   constant-shift invariance (`bivSmoothnessIndicator_add_C`), quadratic homogeneity
   (`bivSmoothnessIndicator_smul`), and the exact closed-form evaluation on arbitrary bivariate
   affine polynomials (`bivSmoothnessIndicator_affine`, `bivSmoothnessIndicator_affine_pos`,
   `bivSmoothnessIndicator_affine_unitSquare`).

## Main declarations

- WENO-Z weights & blending: `NumericalAnalysis.FiniteVolume.wenoZTau`,
  `NumericalAnalysis.FiniteVolume.wenoZRawWeight`, `NumericalAnalysis.FiniteVolume.wenoZWeight`,
  `NumericalAnalysis.FiniteVolume.wenoZBlend`, `NumericalAnalysis.FiniteVolume.wenoZTau_nonneg`,
  `NumericalAnalysis.FiniteVolume.wenoZTau_const`,
  `NumericalAnalysis.FiniteVolume.wenoZTau_eq_zero_iff`,
  `NumericalAnalysis.FiniteVolume.wenoZTau_ge_of_succ`,
  `NumericalAnalysis.FiniteVolume.wenoZRawWeight_ge_linear`,
  `NumericalAnalysis.FiniteVolume.wenoZRawWeight_pos`,
  `NumericalAnalysis.FiniteVolume.sum_wenoZRawWeight_pos`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_nonneg`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_pos`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_le_one`,
  `NumericalAnalysis.FiniteVolume.sum_wenoZWeight_eq_one`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_of_tau_zero`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_of_const_si`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_of_eq_si`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_sub_linear`,
  `NumericalAnalysis.FiniteVolume.abs_wenoZWeight_sub_linear_le_of_le`,
  `NumericalAnalysis.FiniteVolume.abs_wenoZWeight_sub_linear_le`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_div_linear_le_of_le`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_div_linear_lt_of_lt`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_le_ratio_of_le`,
  `NumericalAnalysis.FiniteVolume.wenoZWeight_le_factored_ratio`,
  `NumericalAnalysis.FiniteVolume.wenoZBlend_const`,
  `NumericalAnalysis.FiniteVolume.wenoZBlend_map_linear`.
- Compact WENO reconstruction: `NumericalAnalysis.FiniteVolume.cwenoCentral`,
  `NumericalAnalysis.FiniteVolume.cwenoStencils`, `NumericalAnalysis.FiniteVolume.cwenoRecon`,
  `NumericalAnalysis.FiniteVolume.cweno_optimal_combination`,
  `NumericalAnalysis.FiniteVolume.cwenoCentral_const`,
  `NumericalAnalysis.FiniteVolume.cwenoCentral_map_linear`,
  `NumericalAnalysis.FiniteVolume.cwenoRecon_eq_pOpt_of_tau_zero`,
  `NumericalAnalysis.FiniteVolume.cwenoRecon_eq_pOpt_of_const_si`,
  `NumericalAnalysis.FiniteVolume.cwenoRecon_const`,
  `NumericalAnalysis.FiniteVolume.cwenoRecon_sub_pOpt`,
  `NumericalAnalysis.FiniteVolume.cwenoRecon_map_linear`.
- Bivariate smoothness indicator: `NumericalAnalysis.FiniteVolume.mvPolyPartial`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator`,
  `NumericalAnalysis.FiniteVolume.mvPolyPartial_eq_mvPolyMultiPartial`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_eq_mvSmoothnessIndicator`,
  `NumericalAnalysis.FiniteVolume.mvPolyPartial_C`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_nonneg`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_C`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_add_C`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_smul`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_affine`,
  `NumericalAnalysis.FiniteVolume.ofReal_bivSmoothnessIndicator_affine`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_affine_pos`,
  `NumericalAnalysis.FiniteVolume.bivSmoothnessIndicator_affine_unitSquare`.

## References

* Philippe G. LeFloch, Carlos Parés, Ernesto Pimentel-García, *A Class of Well-Balanced
  Algorithms for Relativistic Fluids on a Schwarzschild Background*, arXiv:2011.07587 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### WENO-Z Nonlinear Weights and Stencil Blending -/

section WENOZ

/-- Global fourth-order WENO-Z smoothness difference parameter
$$\tau = \left(\frac{1}{m}\sum_{k=1}^{m} |SI_k - SI_0|\right)^4$$
comparing the $m$ directional stencils `k.succ` against the central stencil `0`. -/
noncomputable def wenoZTau {m : ℕ} (si : Fin (m + 1) → ℝ) : ℝ :=
  ((∑ k : Fin m, |si k.succ - si 0|) / (m : ℝ)) ^ 4

/-- Unnormalized WENO-Z weight
$\tilde{\omega}_k = \lambda_k \bigl(1 + \tau / (\varepsilon + SI_k)\bigr)$
associated with linear weight `lam k`, smoothness indicator `si k`, regularization `ε`, and global
oscillation indicator `τ`. -/
noncomputable def wenoZRawWeight {m : ℕ} (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : ℝ :=
  lam k * (1 + τ / (ε + si k))

/-- Normalized WENO-Z nonlinear weight
$$\omega_k = \frac{\tilde{\omega}_k}{\sum_{\ell} \tilde{\omega}_\ell}$$
forming a partition of unity over the `m + 1` stencils when the raw weights have positive sum. -/
noncomputable def wenoZWeight {m : ℕ} (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : ℝ :=
  wenoZRawWeight ε τ lam si k / ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l

/-- Weighted linear combination $\sum_k w_k p_k$ blending `m + 1` stencil elements in a real
module `E`. -/
def wenoZBlend {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (w : Fin (m + 1) → ℝ) (p : Fin (m + 1) → E) : E :=
  ∑ k : Fin (m + 1), w k • p k

theorem wenoZTau_def {m : ℕ} (si : Fin (m + 1) → ℝ) :
    wenoZTau si = ((∑ k : Fin m, |si k.succ - si 0|) / (m : ℝ)) ^ 4 := by rfl

theorem wenoZRawWeight_def {m : ℕ} (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    wenoZRawWeight ε τ lam si k = lam k * (1 + τ / (ε + si k)) := by rfl

theorem wenoZWeight_def {m : ℕ} (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k =
      wenoZRawWeight ε τ lam si k / ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l := by rfl

theorem wenoZBlend_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (w : Fin (m + 1) → ℝ) (p : Fin (m + 1) → E) :
    wenoZBlend w p = ∑ k : Fin (m + 1), w k • p k := by rfl

/-- The WENO-Z global oscillation indicator `wenoZTau` is always nonnegative. -/
theorem wenoZTau_nonneg {m : ℕ} (si : Fin (m + 1) → ℝ) : 0 ≤ wenoZTau si := by
  rw [wenoZTau_def]
  positivity

@[simp]
theorem wenoZTau_const {m : ℕ} (c : ℝ) : wenoZTau (fun _ : Fin (m + 1) ↦ c) = 0 := by
  simp [wenoZTau_def]

/-- If all stencils share the same smoothness indicator `c`, then `wenoZTau` vanishes. -/
theorem wenoZTau_eq_zero_of_const {m : ℕ} {si : Fin (m + 1) → ℝ} {c : ℝ}
    (h : ∀ k, si k = c) : wenoZTau si = 0 := by
  have hfun : si = fun _ ↦ c := funext h
  rw [hfun, wenoZTau_const]

/-- For `0 < m`, `wenoZTau si` vanishes if and only if every directional smoothness indicator
equals the central indicator `si 0`. -/
theorem wenoZTau_eq_zero_iff {m : ℕ} (hm : 0 < m) (si : Fin (m + 1) → ℝ) :
    wenoZTau si = 0 ↔ ∀ k : Fin m, si k.succ = si 0 := by
  rw [wenoZTau_def, pow_eq_zero_iff (by norm_num : 4 ≠ 0),
    div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- For `0 < m`, `wenoZTau si` is strictly positive if and only if some directional stencil differs
in smoothness indicator from the central stencil. -/
theorem wenoZTau_pos_iff {m : ℕ} (hm : 0 < m) (si : Fin (m + 1) → ℝ) :
    0 < wenoZTau si ↔ ∃ k : Fin m, si k.succ ≠ si 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (wenoZTau_nonneg si), ne_comm, ne_eq,
    wenoZTau_eq_zero_iff hm]
  push Not
  rfl

/-- Any single directional stencil's deviation from the central smoothness indicator gives a lower
bound on `wenoZTau`. -/
theorem wenoZTau_ge_of_succ {m : ℕ} (si : Fin (m + 1) → ℝ) (k : Fin m) :
    (|si k.succ - si 0| / (m : ℝ)) ^ 4 ≤ wenoZTau si := by
  rw [wenoZTau_def]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg m)) ?_ 4
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact Finset.single_le_sum (fun l _ ↦ abs_nonneg (si l.succ - si 0)) (Finset.mem_univ k)

@[simp, grind =]
theorem wenoZRawWeight_zero_tau {m : ℕ} (ε : ℝ) (lam si : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    wenoZRawWeight ε 0 lam si k = lam k := by
  simp [wenoZRawWeight_def]

/-- Each unnormalized WENO-Z weight is bounded below by the corresponding optimal linear weight
whenever `lam k ≥ 0`, `τ ≥ 0`, `ε > 0`, and `si k ≥ 0`. -/
theorem wenoZRawWeight_ge_linear {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ} {k : Fin (m + 1)}
    (hlam : 0 ≤ lam k) (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    lam k ≤ wenoZRawWeight ε τ lam si k := by
  rw [wenoZRawWeight_def]
  have hfrac : 0 ≤ τ / (ε + si k) := div_nonneg hτ (by linarith)
  calc
    lam k = lam k * 1 := (mul_one _).symm
    _ ≤ lam k * (1 + τ / (ε + si k)) := mul_le_mul_of_nonneg_left (by linarith) hlam

/-- Each unnormalized WENO-Z weight is nonnegative under nonnegative linear weights, `τ ≥ 0`,
`ε > 0`, and nonnegative smoothness indicators. -/
theorem wenoZRawWeight_nonneg {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ} {k : Fin (m + 1)}
    (hlam : 0 ≤ lam k) (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 ≤ wenoZRawWeight ε τ lam si k :=
  le_trans hlam (wenoZRawWeight_ge_linear hlam hτ hε hsi)

/-- Each unnormalized WENO-Z weight is strictly positive when `lam k > 0`, `τ ≥ 0`, `ε > 0`, and
`si k ≥ 0`. -/
theorem wenoZRawWeight_pos {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ} {k : Fin (m + 1)}
    (hlam : 0 < lam k) (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 < wenoZRawWeight ε τ lam si k :=
  lt_of_lt_of_le hlam (wenoZRawWeight_ge_linear (le_of_lt hlam) hτ hε hsi)

/-- The sum of unnormalized WENO-Z weights is bounded below by the sum of optimal linear weights. -/
theorem sum_lam_le_sum_wenoZRawWeight {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ k, 0 ≤ si k) :
    ∑ k : Fin (m + 1), lam k ≤ ∑ k : Fin (m + 1), wenoZRawWeight ε τ lam si k :=
  Finset.sum_le_sum fun k _ ↦ wenoZRawWeight_ge_linear (hlam k) hτ hε (hsi k)

/-- The sum of unnormalized WENO-Z weights is strictly positive whenever the linear weights are
nonnegative with strictly positive sum. -/
theorem sum_wenoZRawWeight_pos {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (hsum : 0 < ∑ k : Fin (m + 1), lam k)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ k, 0 ≤ si k) :
    0 < ∑ k : Fin (m + 1), wenoZRawWeight ε τ lam si k :=
  lt_of_lt_of_le hsum (sum_lam_le_sum_wenoZRawWeight hlam hτ hε hsi)

/-- Every normalized WENO-Z weight is nonnegative. -/
theorem wenoZWeight_nonneg {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    0 ≤ wenoZWeight ε τ lam si k :=
  div_nonneg (wenoZRawWeight_nonneg (hlam k) hτ hε (hsi k))
    (le_of_lt (sum_wenoZRawWeight_pos hlam hsum hτ hε hsi))

/-- A normalized WENO-Z weight is strictly positive whenever its optimal linear weight `lam k` is
strictly positive. -/
theorem wenoZWeight_pos {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ} {k : Fin (m + 1)}
    (hlam : ∀ l, 0 ≤ lam l) (hlamk : 0 < lam k)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    0 < wenoZWeight ε τ lam si k := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamk (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ k))
  exact div_pos (wenoZRawWeight_pos hlamk hτ hε (hsi k))
    (sum_wenoZRawWeight_pos hlam hsum hτ hε hsi)

/-- Every normalized WENO-Z weight is bounded above by `1`. -/
theorem wenoZWeight_le_one {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k ≤ 1 := by
  rw [wenoZWeight_def, div_le_one (sum_wenoZRawWeight_pos hlam hsum hτ hε hsi)]
  exact Finset.single_le_sum
    (fun l _ ↦ wenoZRawWeight_nonneg (hlam l) hτ hε (hsi l)) (Finset.mem_univ k)

/-- The normalized WENO-Z weights form a partition of unity. -/
theorem sum_wenoZWeight_eq_one {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    ∑ k : Fin (m + 1), wenoZWeight ε τ lam si k = 1 := by
  simp only [wenoZWeight_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_wenoZRawWeight_pos hlam hsum hτ hε hsi))

/-- When `τ = 0` and the linear weights sum to `1`, the WENO-Z weights recover the optimal linear
weights exactly. -/
theorem wenoZWeight_of_tau_zero {m : ℕ} {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ l : Fin (m + 1), lam l = 1) (k : Fin (m + 1)) :
    wenoZWeight ε 0 lam si k = lam k := by
  simp [wenoZWeight_def, hsum]

/-- When all stencils share the same smoothness indicator `c` and the linear weights sum to `1`,
the WENO-Z weights with `τ = wenoZTau si` recover the optimal linear weights exactly. -/
theorem wenoZWeight_of_const_si {m : ℕ} {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ l : Fin (m + 1), lam l = 1) {c : ℝ} (hsi : ∀ l, si l = c) (k : Fin (m + 1)) :
    wenoZWeight ε (wenoZTau si) lam si k = lam k := by
  rw [wenoZTau_eq_zero_of_const hsi, wenoZWeight_of_tau_zero hsum]

/-- For any `τ ≥ 0`, if all stencils share the same smoothness indicator `c` with `0 < ε + c` and
the linear weights sum to `1`, the normalized WENO-Z weights recover the optimal linear weights. -/
theorem wenoZWeight_of_eq_si {m : ℕ} {ε τ c : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ l : Fin (m + 1), lam l = 1) (hτ : 0 ≤ τ) (hεc : 0 < ε + c)
    (hsi : ∀ l, si l = c) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k = lam k := by
  have hfactor : 0 < 1 + τ / (ε + c) := by
    have : 0 ≤ τ / (ε + c) := div_nonneg hτ (le_of_lt hεc)
    linarith
  rw [wenoZWeight_def]
  simp only [wenoZRawWeight_def, hsi, ← Finset.sum_mul, hsum, one_mul]
  exact mul_div_cancel_right₀ (lam k) (ne_of_gt hfactor)

/-- Exact expansion of the sum of unnormalized WENO-Z weights when the linear weights sum to `1`. -/
theorem sum_wenoZRawWeight_eq {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ l : Fin (m + 1), lam l = 1) :
    ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l =
      1 + ∑ l : Fin (m + 1), lam l * (τ / (ε + si l)) := by
  simp only [wenoZRawWeight_def, mul_add, mul_one, Finset.sum_add_distrib, hsum]

/-- Exact algebraic deviation of a normalized WENO-Z weight from its optimal linear weight
(Borges–Carmona–Costa–Don):
$$\omega_k - \lambda_k = \frac{\lambda_k \bigl(\tau / (\varepsilon + SI_k) - S\bigr)}{1 + S},
  \qquad S = \sum_\ell \lambda_\ell \frac{\tau}{\varepsilon + SI_\ell}.$$ -/
theorem wenoZWeight_sub_linear {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k - lam k =
      lam k * (τ / (ε + si k) - ∑ l : Fin (m + 1), lam l * (τ / (ε + si l))) /
        (1 + ∑ l : Fin (m + 1), lam l * (τ / (ε + si l))) := by
  rw [wenoZWeight_def, sum_wenoZRawWeight_eq hsum, wenoZRawWeight_def]
  set S : ℝ := ∑ l : Fin (m + 1), lam l * (τ / (ε + si l))
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hlam l) (div_nonneg hτ (by linarith [hsi l]))
  have hden : 1 + S ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Sharp perturbation bound for WENO-Z weights when all smoothness indicators satisfy a uniform
lower bound `M ≤ si l` (`0 ≤ M`):
$$|\omega_k - \lambda_k| \le \lambda_k \frac{\tau}{\varepsilon + M}.$$ -/
theorem abs_wenoZWeight_sub_linear_le_of_le {m : ℕ} {ε τ M : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hM : 0 ≤ M) (hsi : ∀ l, M ≤ si l) (k : Fin (m + 1)) :
    |wenoZWeight ε τ lam si k - lam k| ≤ lam k * (τ / (ε + M)) := by
  have hsi₀ : ∀ l, 0 ≤ si l := fun l ↦ le_trans hM (hsi l)
  set S : ℝ := ∑ l : Fin (m + 1), lam l * (τ / (ε + si l))
  set B : ℝ := τ / (ε + M)
  have hq_nonneg : ∀ l, 0 ≤ τ / (ε + si l) := fun l ↦ div_nonneg hτ (by linarith [hsi₀ l])
  have hq_le : ∀ l, τ / (ε + si l) ≤ B := fun l ↦
    div_le_div_of_nonneg_left hτ (by linarith) (by linarith [hsi l])
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hlam l) (hq_nonneg l)
  have hS_le : S ≤ B := calc
    S ≤ ∑ l : Fin (m + 1), lam l * B :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hq_le l) (hlam l)
    _ = (∑ l : Fin (m + 1), lam l) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hsum, one_mul]
  have habs_diff : |τ / (ε + si k) - S| ≤ B :=
    abs_sub_le_iff.mpr ⟨by linarith [hq_le k], by linarith [hq_nonneg k]⟩
  rw [wenoZWeight_sub_linear hlam hsum hτ hε hsi₀ k, abs_div, abs_mul,
    abs_of_nonneg (hlam k), abs_of_pos (by linarith : 0 < 1 + S)]
  calc
    lam k * |τ / (ε + si k) - S| / (1 + S) ≤ lam k * |τ / (ε + si k) - S| :=
      div_le_self (mul_nonneg (hlam k) (abs_nonneg _)) (by linarith)
    _ ≤ lam k * B := mul_le_mul_of_nonneg_left habs_diff (hlam k)

/-- Global perturbation bound for WENO-Z weights under nonnegative smoothness indicators:
$$|\omega_k - \lambda_k| \le \lambda_k \frac{\tau}{\varepsilon}.$$ -/
theorem abs_wenoZWeight_sub_linear_le {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    |wenoZWeight ε τ lam si k - lam k| ≤ lam k * (τ / ε) := by
  simpa only [add_zero] using
    abs_wenoZWeight_sub_linear_le_of_le hlam hsum hτ hε le_rfl hsi k

private theorem wenoZWeight_div_linear {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    {i : Fin (m + 1)} (hi : lam i ≠ 0) :
    wenoZWeight ε τ lam si i / lam i =
      (1 + τ / (ε + si i)) / ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l := by
  rw [wenoZWeight_def, wenoZRawWeight_def, div_div, mul_comm (∑ l, _), ← div_div,
    mul_div_cancel_left₀ _ hi]

/-- Antitonicity of the relative WENO-Z weight $\omega_k / \lambda_k$ in the smoothness indicator
$SI_k$: a rougher stencil receives a smaller relative weight than a smoother stencil. -/
theorem wenoZWeight_div_linear_le_of_le {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j k : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j) (hlamk : 0 < lam k)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hjk : si j ≤ si k) :
    wenoZWeight ε τ lam si k / lam k ≤ wenoZWeight ε τ lam si j / lam j := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamj (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ j))
  have hZ : 0 < ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l :=
    sum_wenoZRawWeight_pos hlam hsum hτ hε hsi
  rw [wenoZWeight_div_linear (ne_of_gt hlamk), wenoZWeight_div_linear (ne_of_gt hlamj)]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ)
  have hfrac : τ / (ε + si k) ≤ τ / (ε + si j) :=
    div_le_div_of_nonneg_left hτ (by linarith [hsi j]) (by linarith)
  linarith

/-- Strict antitonicity of the relative WENO-Z weight $\omega_k / \lambda_k$ when `τ > 0` and
`si j < si k`. -/
theorem wenoZWeight_div_linear_lt_of_lt {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j k : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j) (hlamk : 0 < lam k)
    (hτ : 0 < τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hjk : si j < si k) :
    wenoZWeight ε τ lam si k / lam k < wenoZWeight ε τ lam si j / lam j := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamj (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ j))
  have hZ : 0 < ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l :=
    sum_wenoZRawWeight_pos hlam hsum (le_of_lt hτ) hε hsi
  rw [wenoZWeight_div_linear (ne_of_gt hlamk), wenoZWeight_div_linear (ne_of_gt hlamj)]
  refine div_lt_div_of_pos_right ?_ hZ
  have hfrac : τ / (ε + si k) < τ / (ε + si j) :=
    div_lt_div_of_pos_left hτ (by linarith [hsi j]) (by linarith)
  linarith

/-- Discontinuity weight suppression bound against any smooth stencil `j` satisfying `si j ≤ M`
and `0 < lam j`. -/
theorem wenoZWeight_le_ratio_of_le {m : ℕ} {ε τ M : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hM : si j ≤ M) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k ≤
      (lam k * (1 + τ / (ε + si k))) / (lam j * (1 + τ / (ε + M))) := by
  rw [wenoZWeight_def, ← wenoZRawWeight_def]
  have hεM : 0 < ε + M := by linarith [hsi j]
  have hden_pos : 0 < lam j * (1 + τ / (ε + M)) :=
    mul_pos hlamj (by have := div_nonneg hτ (le_of_lt hεM); linarith)
  have hj_le : lam j * (1 + τ / (ε + M)) ≤ wenoZRawWeight ε τ lam si j := by
    rw [wenoZRawWeight_def]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlamj)
    have hfrac : τ / (ε + M) ≤ τ / (ε + si j) :=
      div_le_div_of_nonneg_left hτ (by linarith [hsi j]) (by linarith)
    linarith
  have hden_le : lam j * (1 + τ / (ε + M)) ≤ ∑ l : Fin (m + 1), wenoZRawWeight ε τ lam si l :=
    le_trans hj_le (Finset.single_le_sum
      (fun l _ ↦ wenoZRawWeight_nonneg (hlam l) hτ hε (hsi l)) (Finset.mem_univ j))
  exact div_le_div_of_nonneg_left (wenoZRawWeight_nonneg (hlam k) hτ hε (hsi k)) hden_pos hden_le

/-- Factored discontinuity weight suppression bound against a smooth stencil `j` (`si j ≤ M`):
$$\omega_k \le \frac{\lambda_k}{\lambda_j} \cdot \frac{\varepsilon + M}{\varepsilon + SI_k}
  \cdot \frac{\varepsilon + SI_k + \tau}{\varepsilon + M + \tau}.$$ -/
theorem wenoZWeight_le_factored_ratio {m : ℕ} {ε τ M : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hM : si j ≤ M) (k : Fin (m + 1)) :
    wenoZWeight ε τ lam si k ≤
      (lam k / lam j) * ((ε + M) / (ε + si k)) * ((ε + si k + τ) / (ε + M + τ)) := by
  refine le_trans (wenoZWeight_le_ratio_of_le hlam hlamj hτ hε hsi hM k) ?_
  have hεk : ε + si k ≠ 0 := by linarith [hsi k]
  have hεM : ε + M ≠ 0 := by linarith [hsi j]
  have hεMτ : ε + M + τ ≠ 0 := by linarith [hsi j]
  have hlj : lam j ≠ 0 := ne_of_gt hlamj
  apply le_of_eq
  field_simp [hεk, hεM, hεMτ, hlj]

/-- Blending a constant stencil family with weights summing to `1` reproduces the constant. -/
theorem wenoZBlend_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    {w : Fin (m + 1) → ℝ} (hw : ∑ k : Fin (m + 1), w k = 1) (c : E) :
    wenoZBlend w (fun _ ↦ c) = c := by
  rw [wenoZBlend_def, ← Finset.sum_smul, hw, one_smul]

/-- Any linear map commutes with WENO-Z stencil blending. -/
theorem map_wenoZBlend {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {m : ℕ} (L : E →ₗ[ℝ] F)
    (w : Fin (m + 1) → ℝ) (p : Fin (m + 1) → E) :
    L (wenoZBlend w p) = wenoZBlend w (fun k ↦ L (p k)) := by
  simp [wenoZBlend_def]

/-- Exact linear-functional (cell-average) conservation for stencil blending: if every stencil
element has the same image `v` under a linear map `L` and the weights sum to `1`, then the blended
element also has image `v`. -/
theorem wenoZBlend_map_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {m : ℕ} {w : Fin (m + 1) → ℝ} {p : Fin (m + 1) → E}
    (L : E →ₗ[ℝ] F) {v : F} (hL : ∀ k, L (p k) = v) (hw : ∑ k : Fin (m + 1), w k = 1) :
    L (wenoZBlend w p) = v := by
  rw [map_wenoZBlend]
  simp only [hL]
  exact wenoZBlend_const hw v

/-- Non-vacuity witness on two stencils (`m = 1`): equal linear weights `1/2`, central indicator
`0`, directional indicator `1`, and `ε = 1` yield `wenoZTau = 1` and strictly suppress the rough
stencil relative to the smooth central stencil. -/
private theorem wenoZWeight_twoStencil_witness :
    let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let si : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    wenoZTau si = 1 ∧
      wenoZWeight 1 (wenoZTau si) lam si 1 < wenoZWeight 1 (wenoZTau si) lam si 0 := by
  dsimp only
  have htau : wenoZTau (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) = 1 := by
    rw [wenoZTau_def]
    simp only [Fin.sum_univ_one]
    norm_num
  refine ⟨htau, ?_⟩
  rw [htau, wenoZWeight_def, wenoZWeight_def]
  simp only [wenoZRawWeight_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

end WENOZ

/-! ### Compact WENO (CWENO) Central Polynomial Reconstruction -/

section CWENO

/-- Compact WENO (CWENO) central stencil element
$$p_0 = \frac{1}{\lambda_0}\left(p_{\mathrm{opt}} - \sum_{k=1}^{m} \lambda_k p_k\right)$$
in an arbitrary real vector space `E`, defined so that the optimal linear combination of `p_0`
with the `m` directional stencils `pDir` recovers `pOpt`. -/
noncomputable def cwenoCentral {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) : E :=
  (lam 0)⁻¹ • (pOpt - ∑ k : Fin m, lam k.succ • pDir k)

/-- Full family of `m + 1` CWENO stencil elements, placing `cwenoCentral lam pOpt pDir` at index
`0` and the directional stencils `pDir` at indices `k.succ`. -/
noncomputable def cwenoStencils {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) : Fin (m + 1) → E :=
  Fin.cases (cwenoCentral lam pOpt pDir) pDir

/-- Full nonlinear CWENO-Z reconstruction obtained by blending `cwenoStencils lam pOpt pDir` with
the normalized WENO-Z weights `wenoZWeight ε τ lam si`. -/
noncomputable def cwenoRecon {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) : E :=
  wenoZBlend (wenoZWeight ε τ lam si) (cwenoStencils lam pOpt pDir)

theorem cwenoCentral_def {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) :
    cwenoCentral lam pOpt pDir = (lam 0)⁻¹ • (pOpt - ∑ k : Fin m, lam k.succ • pDir k) := by rfl

theorem cwenoStencils_def {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) :
    cwenoStencils lam pOpt pDir = Fin.cases (cwenoCentral lam pOpt pDir) pDir := by rfl

theorem cwenoRecon_def {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (ε τ : ℝ) (lam si : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) :
    cwenoRecon ε τ lam si pOpt pDir =
      wenoZBlend (wenoZWeight ε τ lam si) (cwenoStencils lam pOpt pDir) := by rfl

@[simp, grind =]
theorem cwenoStencils_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) :
    cwenoStencils lam pOpt pDir 0 = cwenoCentral lam pOpt pDir := by rfl

@[simp, grind =]
theorem cwenoStencils_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (pOpt : E) (pDir : Fin m → E) (k : Fin m) :
    cwenoStencils lam pOpt pDir k.succ = pDir k := by rfl

/-- Exact recovery of the optimal high-order element `pOpt` by combining the CWENO stencils with
their linear weights whenever `lam 0 ≠ 0`. -/
theorem cweno_optimal_combination {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {lam : Fin (m + 1) → ℝ} (hlam0 : lam 0 ≠ 0) (pOpt : E) (pDir : Fin m → E) :
    ∑ k : Fin (m + 1), lam k • cwenoStencils lam pOpt pDir k = pOpt := by
  rw [Fin.sum_univ_succ]
  simp only [cwenoStencils_zero, cwenoStencils_succ, cwenoCentral_def, smul_smul,
    mul_inv_cancel₀ hlam0, one_smul, sub_add_cancel]

/-- The CWENO central element reproduces any constant state `c` when the linear weights sum to `1`
and `lam 0 ≠ 0`. -/
theorem cwenoCentral_const {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {lam : Fin (m + 1) → ℝ} (hsum : ∑ k : Fin (m + 1), lam k = 1) (hlam0 : lam 0 ≠ 0) (c : E) :
    cwenoCentral lam c (fun _ ↦ c) = c := by
  have htail : ∑ k : Fin m, lam k.succ = 1 - lam 0 := by
    have hsplit : lam 0 + ∑ k : Fin m, lam k.succ = 1 := by
      rw [← Fin.sum_univ_succ, hsum]
    linarith
  rw [cwenoCentral_def, ← Finset.sum_smul, htail, sub_smul, one_smul, sub_sub_cancel,
    smul_smul, inv_mul_cancel₀ hlam0, one_smul]

/-- Exact linear-functional (cell-average) conservation of the CWENO central element `cwenoCentral`:
if `pOpt` and all directional stencils `pDir k` share the same image `v` under a linear map `L`,
then `cwenoCentral lam pOpt pDir` also has image `v`. -/
theorem cwenoCentral_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} {lam : Fin (m + 1) → ℝ}
    {pOpt : E} {pDir : Fin m → E} (L : E →ₗ[ℝ] F) {v : F}
    (hsum : ∑ k : Fin (m + 1), lam k = 1) (hlam0 : lam 0 ≠ 0)
    (hOpt : L pOpt = v) (hDir : ∀ k, L (pDir k) = v) :
    L (cwenoCentral lam pOpt pDir) = v := by
  rw [cwenoCentral_def, map_smul, map_sub, map_sum]
  simp only [map_smul, hOpt, hDir]
  exact cwenoCentral_const hsum hlam0 v

/-- When `τ = 0`, the nonlinear CWENO-Z reconstruction reduces identically to the optimal high-order
element `pOpt`. -/
theorem cwenoRecon_eq_pOpt_of_tau_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ k : Fin (m + 1), lam k = 1) (hlam0 : lam 0 ≠ 0) (pOpt : E) (pDir : Fin m → E) :
    cwenoRecon ε 0 lam si pOpt pDir = pOpt := by
  rw [cwenoRecon_def, wenoZBlend_def]
  simp only [wenoZWeight_of_tau_zero hsum]
  exact cweno_optimal_combination hlam0 pOpt pDir

/-- When all stencils share the same smoothness indicator `c`, the nonlinear CWENO-Z reconstruction
with `τ = wenoZTau si` recovers `pOpt` identically. -/
theorem cwenoRecon_eq_pOpt_of_const_si {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {ε c : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hsum : ∑ k : Fin (m + 1), lam k = 1) (hlam0 : lam 0 ≠ 0)
    (hsi : ∀ k, si k = c) (pOpt : E) (pDir : Fin m → E) :
    cwenoRecon ε (wenoZTau si) lam si pOpt pDir = pOpt := by
  rw [wenoZTau_eq_zero_of_const hsi, cwenoRecon_eq_pOpt_of_tau_zero hsum hlam0]

/-- Exact deviation of the nonlinear CWENO-Z reconstruction from the optimal high-order element
`pOpt`, expressed directly in terms of the weight perturbations `wenoZWeight - lam`. -/
theorem cwenoRecon_sub_pOpt {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ} (hlam0 : lam 0 ≠ 0) (pOpt : E) (pDir : Fin m → E) :
    cwenoRecon ε τ lam si pOpt pDir - pOpt =
      ∑ k : Fin (m + 1),
        (wenoZWeight ε τ lam si k - lam k) • cwenoStencils lam pOpt pDir k := by
  rw [cwenoRecon_def, wenoZBlend_def]
  conv_lhs => arg 2; rw [← cweno_optimal_combination hlam0 pOpt pDir]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_smul]

/-- The full nonlinear CWENO-Z reconstruction preserves any constant state `c`. -/
theorem cwenoRecon_const {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1) (hlam0 : lam 0 ≠ 0)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (c : E) :
    cwenoRecon ε τ lam si c (fun _ ↦ c) = c := by
  have hstencils : cwenoStencils lam c (fun _ ↦ c) = fun _ ↦ c := by
    ext k
    refine Fin.cases ?_ (fun _ ↦ rfl) k
    exact cwenoCentral_const hsum hlam0 c
  rw [cwenoRecon_def, hstencils]
  exact wenoZBlend_const (sum_wenoZWeight_eq_one hlam (by linarith) hτ hε hsi) c

/-- Exact linear-functional (cell-average) conservation of the full nonlinear CWENO-Z
reconstruction: if `pOpt` and all directional stencils `pDir k` share the same image `v` under a
linear map `L`, then `cwenoRecon ε τ lam si pOpt pDir` also has image `v`. -/
theorem cwenoRecon_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} {ε τ : ℝ} {lam si : Fin (m + 1) → ℝ}
    {pOpt : E} {pDir : Fin m → E} (L : E →ₗ[ℝ] F) {v : F}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1) (hlam0 : lam 0 ≠ 0)
    (hτ : 0 ≤ τ) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hOpt : L pOpt = v) (hDir : ∀ k, L (pDir k) = v) :
    L (cwenoRecon ε τ lam si pOpt pDir) = v := by
  rw [cwenoRecon_def]
  refine wenoZBlend_map_linear L (fun k ↦ ?_)
    (sum_wenoZWeight_eq_one hlam (by linarith) hτ hε hsi)
  refine Fin.cases ?_ (fun j ↦ hDir j) k
  exact cwenoCentral_map_linear L hsum hlam0 hOpt hDir

end CWENO

/-! ### Bivariate Jiang–Shu Smoothness Indicator on `MvPolynomial (Fin 2) ℝ` -/

section BivariateSmoothnessIndicator

open MeasureTheory

/-- Iterated formal partial derivative $\partial_0^a \partial_1^b p$ of a bivariate real polynomial
`p : MvPolynomial (Fin 2) ℝ`, defined via `mvPolyMultiPartial`. -/
@[expose] noncomputable def mvPolyPartial (a b : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  mvPolyMultiPartial ![a, b] p

/-- Bivariate Jiang–Shu smoothness indicator of polynomial degree bound `r` over a set
`V : Set (Fin 2 → ℝ)`:
$$SI_r(V, p) = \sum_{1 \le a + b \le r}
  \int_V \bigl(\partial_0^a \partial_1^b p(x)\bigr)^2\,dx,$$
realized as the `d = 2` specialization of `mvSmoothnessIndicator`. -/
@[expose] noncomputable def bivSmoothnessIndicator (r : ℕ) (V : Set (Fin 2 → ℝ))
    (p : MvPolynomial (Fin 2) ℝ) : ℝ :=
  mvSmoothnessIndicator (d := 2) r V p

/-- Bridge identifying `mvPolyPartial a b p` with the `d = 2` multi-index formal partial
derivative `mvPolyMultiPartial ![a, b] p`. -/
theorem mvPolyPartial_eq_mvPolyMultiPartial (a b : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    mvPolyPartial a b p = mvPolyMultiPartial ![a, b] p := rfl

/-- Bridge identifying `bivSmoothnessIndicator r V p` with the `d = 2` multidimensional
smoothness indicator `mvSmoothnessIndicator (d := 2) r V p`. -/
theorem bivSmoothnessIndicator_eq_mvSmoothnessIndicator (r : ℕ) (V : Set (Fin 2 → ℝ))
    (p : MvPolynomial (Fin 2) ℝ) :
    bivSmoothnessIndicator r V p = mvSmoothnessIndicator (d := 2) r V p := rfl

theorem mvPolyPartial_def (a b : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    mvPolyPartial a b p =
      ((MvPolynomial.pderiv (0 : Fin 2))^[a]) (((MvPolynomial.pderiv (1 : Fin 2))^[b]) p) := by
  rw [mvPolyPartial, mvPolyMultiPartial_def]
  rfl

theorem bivSmoothnessIndicator_def (r : ℕ) (V : Set (Fin 2 → ℝ)) (p : MvPolynomial (Fin 2) ℝ) :
    bivSmoothnessIndicator r V p =
      ∑ ab ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
          (fun ab ↦ 1 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ r),
        ∫ x in V, (MvPolynomial.eval x (mvPolyPartial ab.1 ab.2 p)) ^ 2 := by
  rw [bivSmoothnessIndicator, mvSmoothnessIndicator_def]
  refine Finset.sum_bij (fun α _ ↦ (α 0, α 1)) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_two] at hα ⊢
    exact ⟨⟨hα.1 0, hα.1 1⟩, hα.2⟩
  · intro α₁ _ α₂ _ heq
    ext i; fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    refine ⟨![ab.1, ab.2], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, hab.2⟩
    fin_cases i <;> simp [hab.1.1, hab.1.2]
  · intro α _
    have hα : ![α 0, α 1] = α := by ext i; fin_cases i <;> rfl
    rw [mvPolyPartial, hα]

@[simp, grind =]
theorem mvPolyPartial_zero_zero (p : MvPolynomial (Fin 2) ℝ) :
    mvPolyPartial 0 0 p = p := by
  have h : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rw [mvPolyPartial, h, mvPolyMultiPartial_zero_index]

@[simp, grind =]
theorem mvPolyPartial_zero (a b : ℕ) :
    mvPolyPartial a b 0 = 0 :=
  mvPolyMultiPartial_zero ![a, b]

/-- Additivity of iterated bivariate formal partial derivatives. -/
theorem mvPolyPartial_add (a b : ℕ) (p q : MvPolynomial (Fin 2) ℝ) :
    mvPolyPartial a b (p + q) = mvPolyPartial a b p + mvPolyPartial a b q :=
  mvPolyMultiPartial_add ![a, b] p q

/-- Scalar homogeneity of iterated bivariate formal partial derivatives. -/
theorem mvPolyPartial_smul (a b : ℕ) (α : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    mvPolyPartial a b (α • p) = α • mvPolyPartial a b p :=
  mvPolyMultiPartial_smul ![a, b] α p

/-- Any non-trivial iterated partial derivative (`1 ≤ a + b`) of a constant polynomial vanishes. -/
theorem mvPolyPartial_C {a b : ℕ} (h : 1 ≤ a + b) (c : ℝ) :
    mvPolyPartial a b (MvPolynomial.C c) = 0 :=
  mvPolyMultiPartial_C (α := ![a, b]) (by simpa [Fin.sum_univ_two] using h) c

@[simp, grind =]
theorem mvPolyPartial_one_zero_X_zero :
    mvPolyPartial 1 0 (MvPolynomial.X (0 : Fin 2)) = 1 :=
  mvPolyMultiPartial_X_single (by ext i; fin_cases i <;> simp)

@[simp, grind =]
theorem mvPolyPartial_zero_one_X_one :
    mvPolyPartial 0 1 (MvPolynomial.X (1 : Fin 2)) = 1 :=
  mvPolyMultiPartial_X_single (by ext i; fin_cases i <;> simp)

/-- Any non-trivial partial derivative of `X 0` other than `(1, 0)` vanishes. -/
theorem mvPolyPartial_X_zero_of_ne {a b : ℕ} (h : 1 ≤ a + b) (hne : (a, b) ≠ (1, 0)) :
    mvPolyPartial a b (MvPolynomial.X (0 : Fin 2)) = 0 :=
  mvPolyMultiPartial_X_of_ne (α := ![a, b]) (by simpa [Fin.sum_univ_two] using h) fun heq ↦
    hne (Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1))

/-- Any non-trivial partial derivative of `X 1` other than `(0, 1)` vanishes. -/
theorem mvPolyPartial_X_one_of_ne {a b : ℕ} (h : 1 ≤ a + b) (hne : (a, b) ≠ (0, 1)) :
    mvPolyPartial a b (MvPolynomial.X (1 : Fin 2)) = 0 :=
  mvPolyMultiPartial_X_of_ne (α := ![a, b]) (by simpa [Fin.sum_univ_two] using h) fun heq ↦
    hne (Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1))

/-- The bivariate Jiang–Shu smoothness indicator is always nonnegative. -/
theorem bivSmoothnessIndicator_nonneg (r : ℕ) (V : Set (Fin 2 → ℝ))
    (p : MvPolynomial (Fin 2) ℝ) :
    0 ≤ bivSmoothnessIndicator r V p :=
  mvSmoothnessIndicator_nonneg r V p

@[simp, grind =]
theorem bivSmoothnessIndicator_zero_order (V : Set (Fin 2 → ℝ)) (p : MvPolynomial (Fin 2) ℝ) :
    bivSmoothnessIndicator 0 V p = 0 :=
  mvSmoothnessIndicator_zero_order V p

/-- Every constant bivariate polynomial has smoothness indicator `0`. -/
@[simp, grind =]
theorem bivSmoothnessIndicator_C (r : ℕ) (V : Set (Fin 2 → ℝ)) (c : ℝ) :
    bivSmoothnessIndicator r V (MvPolynomial.C c) = 0 :=
  mvSmoothnessIndicator_C r V c

@[simp, grind =]
theorem bivSmoothnessIndicator_zero (r : ℕ) (V : Set (Fin 2 → ℝ)) :
    bivSmoothnessIndicator r V 0 = 0 :=
  mvSmoothnessIndicator_zero r V

/-- Adding a constant polynomial leaves the bivariate smoothness indicator unchanged. -/
theorem bivSmoothnessIndicator_add_C (r : ℕ) (V : Set (Fin 2 → ℝ))
    (p : MvPolynomial (Fin 2) ℝ) (c : ℝ) :
    bivSmoothnessIndicator r V (p + MvPolynomial.C c) = bivSmoothnessIndicator r V p :=
  mvSmoothnessIndicator_add_C r V p c

/-- Quadratic homogeneity of the bivariate smoothness indicator under scalar multiplication. -/
theorem bivSmoothnessIndicator_smul (r : ℕ) (V : Set (Fin 2 → ℝ)) (α : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    bivSmoothnessIndicator r V (α • p) = α ^ 2 * bivSmoothnessIndicator r V p :=
  mvSmoothnessIndicator_smul r V α p

/-- Exact closed-form evaluation of the bivariate Jiang–Shu smoothness indicator on an arbitrary
affine polynomial $p(x_0, x_1) = a_0 + a_1 x_0 + a_2 x_1$ for degree bound `1 ≤ r`:
$$SI_r(V, p) = (a_1^2 + a_2^2)\,\mathrm{vol}(V)$$
expressed with the real-valued Lebesgue measure `(volume V).toReal` (for finite-measure `V`, see
also `ofReal_bivSmoothnessIndicator_affine` and `bivSmoothnessIndicator_affine_pos`). -/
theorem bivSmoothnessIndicator_affine {r : ℕ} (hr : 1 ≤ r) (V : Set (Fin 2 → ℝ))
    (a₀ a₁ a₂ : ℝ) :
    bivSmoothnessIndicator r V
        (MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
          MvPolynomial.C a₂ * MvPolynomial.X 1) =
      (a₁ ^ 2 + a₂ ^ 2) * (volume V).toReal := by
  simpa [bivSmoothnessIndicator, Fin.sum_univ_two, add_assoc] using
    mvSmoothnessIndicator_affine (d := 2) hr V a₀ ![a₁, a₂]

/-- Extended-nonnegative exact evaluation of `bivSmoothnessIndicator` on an affine polynomial over
any finite-measure domain `V` (`volume V ≠ ⊤`), guarded against the infinite-measure totalization
of `ENNReal.toReal`. -/
theorem ofReal_bivSmoothnessIndicator_affine {r : ℕ} (hr : 1 ≤ r) {V : Set (Fin 2 → ℝ)}
    (hV : volume V ≠ ⊤) (a₀ a₁ a₂ : ℝ) :
    ENNReal.ofReal (bivSmoothnessIndicator r V
        (MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
          MvPolynomial.C a₂ * MvPolynomial.X 1)) =
      ENNReal.ofReal (a₁ ^ 2 + a₂ ^ 2) * volume V := by
  simpa [bivSmoothnessIndicator, Fin.sum_univ_two, add_assoc] using
    ofReal_mvSmoothnessIndicator_affine (d := 2) hr hV a₀ ![a₁, a₂]

/-- On any measurable-volume domain `V` of strictly positive finite measure (`0 < volume V < ⊤`),
every non-constant bivariate affine polynomial has strictly positive smoothness indicator. -/
theorem bivSmoothnessIndicator_affine_pos {r : ℕ} (hr : 1 ≤ r) {V : Set (Fin 2 → ℝ)}
    (hV₀ : volume V ≠ 0) (hV : volume V ≠ ⊤) {a₀ a₁ a₂ : ℝ} (ha : a₁ ≠ 0 ∨ a₂ ≠ 0) :
    0 < bivSmoothnessIndicator r V
      (MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
        MvPolynomial.C a₂ * MvPolynomial.X 1) := by
  have hc : ∃ i : Fin 2, (![a₁, a₂] : Fin 2 → ℝ) i ≠ 0 := by
    rcases ha with h1 | h2
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simpa using h2⟩
  simpa [bivSmoothnessIndicator, Fin.sum_univ_two, add_assoc] using
    mvSmoothnessIndicator_affine_pos (d := 2) hr hV₀ hV a₀ hc

/-- Concrete non-vacuity evaluation on the unit square $[0, 1]^2$: for `1 ≤ r`, the smoothness
indicator of $a_0 + a_1 x_0 + a_2 x_1$ equals the squared gradient norm $a_1^2 + a_2^2$. -/
theorem bivSmoothnessIndicator_affine_unitSquare {r : ℕ} (hr : 1 ≤ r) (a₀ a₁ a₂ : ℝ) :
    bivSmoothnessIndicator r (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
        (MvPolynomial.C a₀ + MvPolynomial.C a₁ * MvPolynomial.X 0 +
          MvPolynomial.C a₂ * MvPolynomial.X 1) =
      a₁ ^ 2 + a₂ ^ 2 := by
  simpa [bivSmoothnessIndicator, Fin.sum_univ_two, add_assoc] using
    mvSmoothnessIndicator_affine_unitCube (d := 2) hr a₀ ![a₁, a₂]

end BivariateSmoothnessIndicator

end NumericalAnalysis.FiniteVolume
