module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Jiang–Shu Power-Weighted WENO, Targeted ENO Selection, and Multidimensional Smoothness Indicators

Finite-volume reconstruction infrastructure built directly on canonical stencil
vectors `Fin n → ℝ`, arbitrary real modules `Module ℝ E`, multivariate polynomials
`MvPolynomial (Fin d) ℝ`, and $d$-dimensional Lebesgue measure `MeasureTheory.volume` (zero proxy
structures):

1. **Classical Jiang–Shu power-`p` WENO weights and last-central CWENO-JS reconstruction**
   (Jiang–Shu, Levy–Puppo–Russo, Dumbser–Käser): unnormalized weights `wenoJSRawWeight`,
   normalized simplex weights `wenoJSWeight`, and last-index central compact reconstruction
   `cwenoLastOpt` / `cwenoLastRecon` (`0 .. K - 1` directional stencils via `Fin.castSucc` and
   `Fin.last K` central stencil). We prove simplex partition of unity, relative-weight antitonicity,
   power-`p` shock suppression, exact characterization of linear-weight recovery
   `wenoJSWeight_eq_linear_iff_const_si` and central-weight deviation
   `wenoJSWeight_last_ne_linear_of_uniform_small`, optimal recovery, and linear-functional
   conservation.
2. **Targeted ENO (TENO) strong scale separation, sharp cut-off selection, and two-stage
   reconstruction** (Fu–Hu–Adams, Fu, Ji–Fu): `tenoScaleSep`, `tenoNormIndicator`, `tenoCutoff`,
   `tenoEqualWeight`, `tenoSmallBlend`, and `tenoTwoStageRecon`. We prove strict exponent
   monotonicity `tenoScaleSep_ratio_strictMono_exp`, pigeonhole survival
   (`exists_ge_inv_card_of_sum_eq_one`, `tenoNormIndicator_ge_inv_of_min`,
   `exists_tenoCutoff_eq_one`, `one_le_sum_tenoCutoff`), threshold sharpness
   `sum_tenoCutoff_const_eq_zero_of_gt`, exact smooth-regime restoration
   `tenoTwoStageRecon_eq_pLarge_of_ratio_bound`, sharp Stage 1 & 2 shock exclusion
   (`tenoTwoStageRecon_eq_smallBlend_of_shock`, `tenoEqualWeight_eq_zero_of_shock`), unconditional
   conservation (`tenoTwoStageRecon_const`, `tenoTwoStageRecon_map_linear`), and directional
   permutation invariance (`tenoSmallBlend_perm`, `tenoTwoStageRecon_perm`).
3. **Multidimensional ($d$-variate) Jiang–Shu smoothness indicator on `MvPolynomial (Fin d) ℝ`**:
   multi-index formal partial derivatives `mvPolyMultiPartial` and the $d$-dimensional $L^2$
   smoothness indicator `mvSmoothnessIndicator`, establishing nonnegativity, constant annihilation,
   shift invariance, quadratic homogeneity, and the exact $d$-dimensional affine closed form
   `mvSmoothnessIndicator_affine`.

## Main declarations

- Classical Jiang–Shu WENO & CWENO-JS: `NumericalAnalysis.FiniteVolume.wenoJSRawWeight`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight`, `NumericalAnalysis.FiniteVolume.cwenoLastOpt`,
  `NumericalAnalysis.FiniteVolume.cwenoLastRecon`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_pos`,
  `NumericalAnalysis.FiniteVolume.sum_wenoJSWeight_eq_one`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_mul_pow_eq`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_div_linear_le_of_le`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_div_linear_lt_of_lt`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_le_ratio_pow`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_of_const_si`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_eq_linear_iff_const_si`,
  `NumericalAnalysis.FiniteVolume.wenoJSWeight_last_ne_linear_of_uniform_small`,
  `NumericalAnalysis.FiniteVolume.cwenoLast_optimal_combination`,
  `NumericalAnalysis.FiniteVolume.cwenoLastOpt_const`,
  `NumericalAnalysis.FiniteVolume.cwenoLastOpt_map_linear`,
  `NumericalAnalysis.FiniteVolume.cwenoLastRecon_const`,
  `NumericalAnalysis.FiniteVolume.cwenoLastRecon_map_linear`,
  `NumericalAnalysis.FiniteVolume.cwenoLastRecon_eq_pLarge_of_const_si`,
  `NumericalAnalysis.FiniteVolume.cwenoLastRecon_sub_pLarge`.
- Targeted ENO (TENO): `NumericalAnalysis.FiniteVolume.tenoScaleSep`,
  `NumericalAnalysis.FiniteVolume.tenoNormIndicator`, `NumericalAnalysis.FiniteVolume.tenoCutoff`,
  `NumericalAnalysis.FiniteVolume.tenoEqualWeight`, `NumericalAnalysis.FiniteVolume.tenoSmallBlend`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon`,
  `NumericalAnalysis.FiniteVolume.tenoScaleSep_ratio_strictMono_exp`,
  `NumericalAnalysis.FiniteVolume.exists_ge_inv_card_of_sum_eq_one`,
  `NumericalAnalysis.FiniteVolume.tenoNormIndicator_ge_inv_of_min`,
  `NumericalAnalysis.FiniteVolume.exists_tenoCutoff_eq_one`,
  `NumericalAnalysis.FiniteVolume.one_le_sum_tenoCutoff`,
  `NumericalAnalysis.FiniteVolume.sum_tenoCutoff_const_eq_zero_of_gt`,
  `NumericalAnalysis.FiniteVolume.sum_tenoEqualWeight_eq_one`,
  `NumericalAnalysis.FiniteVolume.tenoEqualWeight_eq_zero_iff`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_eq_pLarge_of_ratio_bound`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_eq_pLarge_of_le`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_eq_smallBlend_of_shock`,
  `NumericalAnalysis.FiniteVolume.tenoEqualWeight_eq_zero_of_shock`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_const`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_map_linear`,
  `NumericalAnalysis.FiniteVolume.tenoSmallBlend_perm`,
  `NumericalAnalysis.FiniteVolume.tenoTwoStageRecon_perm`.
- Multidimensional smoothness indicator: `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator`,
  `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_C`,
  `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_X_single`,
  `NumericalAnalysis.FiniteVolume.mvPolyMultiPartial_X_of_ne`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_nonneg`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_C`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_add_C`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_smul`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_affine`,
  `NumericalAnalysis.FiniteVolume.ofReal_mvSmoothnessIndicator_affine`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_affine_pos`,
  `NumericalAnalysis.FiniteVolume.mvSmoothnessIndicator_affine_unitCube`.

## References

* Zhe Ji, Tian Liang, Lin Fu, *A class of new high-order finite-volume TENO schemes for
  hyperbolic conservation laws with unstructured meshes*, arXiv:2105.02127 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### Classical Jiang–Shu Power-`p` WENO Weights and Last-Central CWENO-JS Reconstruction -/

section WENOJS

/-- Unnormalized Jiang–Shu WENO weight $\tilde{\omega}_k = \lambda_k / (SI_k + \varepsilon)^p$. -/
noncomputable def wenoJSRawWeight {m : ℕ} (p : ℕ) (ε : ℝ) (lam si : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : ℝ :=
  lam k / (si k + ε) ^ p

/-- Normalized Jiang–Shu WENO nonlinear weight $\omega_k = \tilde{\omega}_k / \sum_\ell
\tilde{\omega}_\ell$. -/
noncomputable def wenoJSWeight {m : ℕ} (p : ℕ) (ε : ℝ) (lam si : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : ℝ :=
  wenoJSRawWeight p ε lam si k / ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l

/-- Last-index central CWENO optimal element
$p_{\mathrm{opt}} = \lambda_K^{-1}(p_{\mathrm{large}} - \sum_{k=0}^{K-1} \lambda_k p_k)$
indexing directional stencils by `k.castSucc` and the large central stencil by `Fin.last K`. -/
noncomputable def cwenoLastOpt {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (lam : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) : E :=
  (lam (Fin.last K))⁻¹ • (pLarge - ∑ k : Fin K, lam k.castSucc • pSmall k)

/-- Nonlinear CWENO-JS reconstruction blending `cwenoLastOpt` at `Fin.last K` with directional
elements `pSmall` via power-`p` Jiang–Shu weights. -/
noncomputable def cwenoLastRecon {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (p : ℕ) (ε : ℝ) (lam si : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) : E :=
  wenoJSWeight p ε lam si (Fin.last K) • cwenoLastOpt lam pLarge pSmall +
    ∑ k : Fin K, wenoJSWeight p ε lam si k.castSucc • pSmall k

theorem wenoJSRawWeight_def {m : ℕ} (p : ℕ) (ε : ℝ) (lam si : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : wenoJSRawWeight p ε lam si k = lam k / (si k + ε) ^ p := by rfl

theorem wenoJSWeight_def {m : ℕ} (p : ℕ) (ε : ℝ) (lam si : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    wenoJSWeight p ε lam si k =
      wenoJSRawWeight p ε lam si k / ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l := by rfl

theorem cwenoLastOpt_def {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (lam : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) :
    cwenoLastOpt lam pLarge pSmall =
      (lam (Fin.last K))⁻¹ • (pLarge - ∑ k : Fin K, lam k.castSucc • pSmall k) := by rfl

theorem cwenoLastRecon_def {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (p : ℕ) (ε : ℝ) (lam si : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) :
    cwenoLastRecon p ε lam si pLarge pSmall =
      wenoJSWeight p ε lam si (Fin.last K) • cwenoLastOpt lam pLarge pSmall +
        ∑ k : Fin K, wenoJSWeight p ε lam si k.castSucc • pSmall k := by rfl

@[simp, grind =]
theorem wenoJSRawWeight_zero_exp {m : ℕ} (ε : ℝ) (lam si : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    wenoJSRawWeight 0 ε lam si k = lam k := by
  simp [wenoJSRawWeight_def]

/-- Each unnormalized Jiang–Shu weight is nonnegative when `0 ≤ lam k`, `0 < ε`, and `0 ≤ si k`. -/
theorem wenoJSRawWeight_nonneg {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    {k : Fin (m + 1)} (hlam : 0 ≤ lam k) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 ≤ wenoJSRawWeight p ε lam si k :=
  div_nonneg hlam (pow_nonneg (by linarith) p)

/-- Each unnormalized Jiang–Shu weight is strictly positive when `0 < lam k`, `0 < ε`, and
`0 ≤ si k`. -/
theorem wenoJSRawWeight_pos {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    {k : Fin (m + 1)} (hlam : 0 < lam k) (hε : 0 < ε) (hsi : 0 ≤ si k) :
    0 < wenoJSRawWeight p ε lam si k :=
  div_pos hlam (pow_pos (by linarith) p)

/-- The sum of unnormalized Jiang–Shu weights is strictly positive whenever the linear weights are
nonnegative with strictly positive sum, `0 < ε`, and `0 ≤ si l`. -/
theorem sum_wenoJSRawWeight_pos {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    0 < ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l := by
  have hex : ∃ j : Fin (m + 1), 0 < lam j := by
    by_contra h; push Not at h
    linarith [Finset.sum_nonpos (s := Finset.univ) fun l _ ↦ h l]
  rcases hex with ⟨j, hj⟩
  exact lt_of_lt_of_le (wenoJSRawWeight_pos p hj hε (hsi j))
    (Finset.single_le_sum (fun l _ ↦ wenoJSRawWeight_nonneg p (hlam l) hε (hsi l))
      (Finset.mem_univ j))

/-- Every normalized Jiang–Shu WENO weight is nonnegative. -/
theorem wenoJSWeight_nonneg {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    0 ≤ wenoJSWeight p ε lam si k :=
  div_nonneg (wenoJSRawWeight_nonneg p (hlam k) hε (hsi k))
    (le_of_lt (sum_wenoJSRawWeight_pos p hlam hsum hε hsi))

/-- A normalized Jiang–Shu WENO weight is strictly positive whenever `0 < lam k`. -/
theorem wenoJSWeight_pos {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ} {k : Fin (m + 1)}
    (hlam : ∀ l, 0 ≤ lam l) (hlamk : 0 < lam k) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    0 < wenoJSWeight p ε lam si k := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamk (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ k))
  exact div_pos (wenoJSRawWeight_pos p hlamk hε (hsi k))
    (sum_wenoJSRawWeight_pos p hlam hsum hε hsi)

/-- Every normalized Jiang–Shu WENO weight is bounded above by `1`. -/
theorem wenoJSWeight_le_one {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    wenoJSWeight p ε lam si k ≤ 1 := by
  rw [wenoJSWeight_def, div_le_one (sum_wenoJSRawWeight_pos p hlam hsum hε hsi)]
  exact Finset.single_le_sum (fun l _ ↦ wenoJSRawWeight_nonneg p (hlam l) hε (hsi l))
    (Finset.mem_univ k)

/-- The normalized Jiang–Shu WENO weights form a simplex partition of unity. -/
theorem sum_wenoJSWeight_eq_one {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : 0 < ∑ l : Fin (m + 1), lam l)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) :
    ∑ k : Fin (m + 1), wenoJSWeight p ε lam si k = 1 := by
  simp only [wenoJSWeight_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_wenoJSRawWeight_pos p hlam hsum hε hsi))

/-- Pairwise scaling identity $\omega_k \lambda_j (SI_k + \varepsilon)^p =
\omega_j \lambda_k (SI_j + \varepsilon)^p$ for Jiang–Shu WENO weights. -/
theorem wenoJSWeight_mul_pow_eq {m : ℕ} (p : ℕ) {ε : ℝ} (lam : Fin (m + 1) → ℝ)
    {si : Fin (m + 1) → ℝ} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (j k : Fin (m + 1)) :
    wenoJSWeight p ε lam si k * lam j * (si k + ε) ^ p =
      wenoJSWeight p ε lam si j * lam k * (si j + ε) ^ p := by
  have hpk : (si k + ε) ^ p ≠ 0 := ne_of_gt (pow_pos (by linarith [hsi k]) p)
  have hpj : (si j + ε) ^ p ≠ 0 := ne_of_gt (pow_pos (by linarith [hsi j]) p)
  set S : ℝ := ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l
  rw [wenoJSWeight_def, wenoJSWeight_def, wenoJSRawWeight_def, wenoJSRawWeight_def]
  have hk : lam k / (si k + ε) ^ p / S * lam j * (si k + ε) ^ p = (lam k / S) * lam j := by
    rw [div_right_comm, mul_right_comm, div_mul_cancel₀ _ hpk]
  have hj : lam j / (si j + ε) ^ p / S * lam k * (si j + ε) ^ p = (lam j / S) * lam k := by
    rw [div_right_comm, mul_right_comm, div_mul_cancel₀ _ hpj]
  rw [hk, hj]; ring

private theorem wenoJSWeight_div_linear {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    {i : Fin (m + 1)} (hi : lam i ≠ 0) :
    wenoJSWeight p ε lam si i / lam i =
      (1 / (si i + ε) ^ p) / ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l := by
  rw [wenoJSWeight_def, wenoJSRawWeight_def, div_div, mul_comm (∑ l, _), ← div_div,
    div_eq_mul_inv (lam i), mul_div_cancel_left₀ _ hi, one_div]

/-- Antitonicity of the relative Jiang–Shu weight $\omega_k / \lambda_k$ when `si j ≤ si k`. -/
theorem wenoJSWeight_div_linear_le_of_le {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j k : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j) (hlamk : 0 < lam k)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hjk : si j ≤ si k) :
    wenoJSWeight p ε lam si k / lam k ≤ wenoJSWeight p ε lam si j / lam j := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamj (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ j))
  have hZ : 0 < ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l :=
    sum_wenoJSRawWeight_pos p hlam hsum hε hsi
  rw [wenoJSWeight_div_linear p (ne_of_gt hlamk), wenoJSWeight_div_linear p (ne_of_gt hlamj)]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ)
  exact one_div_le_one_div_of_le (pow_pos (by linarith [hsi j]) p)
    (pow_le_pow_left₀ (by linarith [hsi j]) (by linarith) p)

/-- Strict antitonicity of the relative Jiang–Shu weight $\omega_k / \lambda_k$ when `1 ≤ p` and
`si j < si k`. -/
theorem wenoJSWeight_div_linear_lt_of_lt {m p : ℕ} (hp : 1 ≤ p) {ε : ℝ}
    {lam si : Fin (m + 1) → ℝ} {j k : Fin (m + 1)}
    (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j) (hlamk : 0 < lam k)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hjk : si j < si k) :
    wenoJSWeight p ε lam si k / lam k < wenoJSWeight p ε lam si j / lam j := by
  have hsum : 0 < ∑ l : Fin (m + 1), lam l :=
    lt_of_lt_of_le hlamj (Finset.single_le_sum (fun l _ ↦ hlam l) (Finset.mem_univ j))
  have hZ : 0 < ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l :=
    sum_wenoJSRawWeight_pos p hlam hsum hε hsi
  rw [wenoJSWeight_div_linear p (ne_of_gt hlamk), wenoJSWeight_div_linear p (ne_of_gt hlamj)]
  refine div_lt_div_of_pos_right ?_ hZ
  exact one_div_lt_one_div_of_lt (pow_pos (by linarith [hsi j]) p)
    (pow_lt_pow_left₀ (by linarith) (by linarith [hsi j]) (by omega))

/-- Power-`p` shock-suppression bound $\omega_k \le (\lambda_k / \lambda_j)
((SI_j + \varepsilon)/(SI_k + \varepsilon))^p$ against any stencil `j` with `0 < lam j`. -/
theorem wenoJSWeight_le_ratio_pow {m : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hlam : ∀ l, 0 ≤ lam l) (hlamj : 0 < lam j)
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin (m + 1)) :
    wenoJSWeight p ε lam si k ≤ (lam k / lam j) * ((si j + ε) / (si k + ε)) ^ p := by
  have hrawj_pos : 0 < wenoJSRawWeight p ε lam si j := wenoJSRawWeight_pos p hlamj hε (hsi j)
  have hrawj_le : wenoJSRawWeight p ε lam si j ≤ ∑ l : Fin (m + 1), wenoJSRawWeight p ε lam si l :=
    Finset.single_le_sum (fun l _ ↦ wenoJSRawWeight_nonneg p (hlam l) hε (hsi l))
      (Finset.mem_univ j)
  refine le_trans (div_le_div_of_nonneg_left
    (wenoJSRawWeight_nonneg p (hlam k) hε (hsi k)) hrawj_pos hrawj_le) (le_of_eq ?_)
  rw [wenoJSRawWeight_def, wenoJSRawWeight_def, div_pow]
  have hpk : (si k + ε) ^ p ≠ 0 := ne_of_gt (pow_pos (by linarith [hsi k]) p)
  have hpj : (si j + ε) ^ p ≠ 0 := ne_of_gt (pow_pos (by linarith [hsi j]) p)
  field_simp [hpk, hpj, ne_of_gt hlamj]

/-- Constant-`si` linear-weight recovery: when `∀ l, si l = c` (`0 < c + ε`) and `∑ l, lam l = 1`,
`wenoJSWeight` recovers `lam` identically. -/
theorem wenoJSWeight_of_const_si {m : ℕ} (p : ℕ) {ε c : ℝ} {lam si : Fin (m + 1) → ℝ}
    (hεc : 0 < c + ε) (hsum : ∑ l : Fin (m + 1), lam l = 1)
    (hsi : ∀ l, si l = c) (k : Fin (m + 1)) :
    wenoJSWeight p ε lam si k = lam k := by
  have hpow : (c + ε) ^ p ≠ 0 := ne_of_gt (pow_pos hεc p)
  rw [wenoJSWeight_def]
  simp only [wenoJSRawWeight_def, hsi, ← Finset.sum_div, hsum]
  field_simp [hpow]

/-- Exact characterization of linear-weight recovery for Jiang–Shu WENO (`1 ≤ p`, `0 < ε`,
`0 ≤ si l`, `0 < lam l`, `∑ l, lam l = 1`): all nonlinear weights equal the optimal linear weights
if and only if all stencils have identical smoothness indicators. -/
theorem wenoJSWeight_eq_linear_iff_const_si {m p : ℕ} (hp : 1 ≤ p) {ε : ℝ}
    {lam si : Fin (m + 1) → ℝ} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hlam : ∀ l, 0 < lam l) (hsum : ∑ l : Fin (m + 1), lam l = 1) :
    (∀ k, wenoJSWeight p ε lam si k = lam k) ↔ ∀ j k, si j = si k := by
  constructor
  · intro hw j k
    have hmul := wenoJSWeight_mul_pow_eq p lam hε hsi k j
    rw [hw j, hw k] at hmul
    have hprod_ne : lam j * lam k ≠ 0 := ne_of_gt (mul_pos (hlam j) (hlam k))
    have hpow_eq : (si j + ε) ^ p = (si k + ε) ^ p :=
      mul_left_cancel₀ hprod_ne (by linarith)
    linarith [(pow_left_inj₀ (by linarith [hsi j]) (by linarith [hsi k]) (by omega)).mp hpow_eq]
  · intro hconst k
    exact wenoJSWeight_of_const_si p (c := si 0) (by linarith [hsi 0]) hsum
      (fun l ↦ hconst l 0) k

/-- In last-central CWENO-JS (`0 < K`, `1 ≤ p`), whenever all `K` directional stencils share a
common smoothness indicator `c` while `si (Fin.last K) ≠ c`, the central nonlinear weight strictly
deviates from `lam (Fin.last K)`. -/
theorem wenoJSWeight_last_ne_linear_of_uniform_small {K p : ℕ} (hp : 1 ≤ p) (hK : 0 < K)
    {ε c : ℝ} {lam si : Fin (K + 1) → ℝ} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hlam : ∀ l, 0 < lam l) (hsum : ∑ l : Fin (K + 1), lam l = 1)
    (hsmall : ∀ k : Fin K, si k.castSucc = c) (hlast : si (Fin.last K) ≠ c) :
    wenoJSWeight p ε lam si (Fin.last K) ≠ lam (Fin.last K) := by
  intro heq
  let k₀ : Fin K := ⟨0, hK⟩
  have hc_nonneg : 0 ≤ c := by rw [← hsmall k₀]; exact hsi k₀.castSucc
  have hcε_pos : 0 < (c + ε) ^ p := pow_pos (by linarith) p
  have hLε_pos : 0 < (si (Fin.last K) + ε) ^ p := pow_pos (by linarith [hsi (Fin.last K)]) p
  have hsum_pos : 0 < ∑ l : Fin (K + 1), wenoJSRawWeight p ε lam si l :=
    sum_wenoJSRawWeight_pos p (fun l ↦ le_of_lt (hlam l)) (by linarith) hε hsi
  have hS_eq : ∑ l : Fin (K + 1), wenoJSRawWeight p ε lam si l =
      1 / (si (Fin.last K) + ε) ^ p := by
    rw [wenoJSWeight_def, wenoJSRawWeight_def, div_eq_iff (ne_of_gt hsum_pos)] at heq
    apply mul_left_cancel₀ (ne_of_gt (hlam (Fin.last K)))
    rw [← heq, mul_one_div]
  have hlam_small_pos : 0 < ∑ k : Fin K, lam k.castSucc :=
    lt_of_lt_of_le (hlam k₀.castSucc)
      (Finset.single_le_sum (fun k _ ↦ le_of_lt (hlam k.castSucc)) (Finset.mem_univ k₀))
  have hlam_split : (∑ k : Fin K, lam k.castSucc) + lam (Fin.last K) = 1 := by
    rw [← Fin.sum_univ_castSucc, hsum]
  have hraw_split : ∑ l : Fin (K + 1), wenoJSRawWeight p ε lam si l =
      (∑ k : Fin K, lam k.castSucc) / (c + ε) ^ p +
        lam (Fin.last K) / (si (Fin.last K) + ε) ^ p := by
    rw [Fin.sum_univ_castSucc]; simp only [wenoJSRawWeight_def, hsmall, ← Finset.sum_div]
  have hdiff : (∑ k : Fin K, lam k.castSucc) / (c + ε) ^ p =
      (∑ k : Fin K, lam k.castSucc) / (si (Fin.last K) + ε) ^ p := by
    have h1 : 1 - lam (Fin.last K) = ∑ k : Fin K, lam k.castSucc := by linarith
    have h2 : 1 / (si (Fin.last K) + ε) ^ p - lam (Fin.last K) / (si (Fin.last K) + ε) ^ p =
        (1 - lam (Fin.last K)) / (si (Fin.last K) + ε) ^ p := (sub_div _ _ _).symm
    linarith [hS_eq, hraw_split, h2, congrArg (· / (si (Fin.last K) + ε) ^ p) h1]
  rw [div_eq_div_iff (ne_of_gt hcε_pos) (ne_of_gt hLε_pos)] at hdiff
  have hpow_eq := (mul_left_cancel₀ (ne_of_gt hlam_small_pos) hdiff).symm
  have hinj := (pow_left_inj₀ (by linarith) (by linarith [hsi (Fin.last K)]) (by omega)).mp hpow_eq
  exact hlast (by linarith)

/-- Optimal linear combination of `cwenoLastOpt` and `pSmall` recovers `pLarge` identically. -/
theorem cwenoLast_optimal_combination {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {lam : Fin (K + 1) → ℝ} (hlast : lam (Fin.last K) ≠ 0) (pLarge : E) (pSmall : Fin K → E) :
    lam (Fin.last K) • cwenoLastOpt lam pLarge pSmall +
      ∑ k : Fin K, lam k.castSucc • pSmall k = pLarge := by
  rw [cwenoLastOpt_def, smul_smul, mul_inv_cancel₀ hlast, one_smul, sub_add_cancel]

/-- `cwenoLastOpt` reproduces any constant state `c` when `∑ l, lam l = 1` and
`lam (Fin.last K) ≠ 0`. -/
theorem cwenoLastOpt_const {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    {lam : Fin (K + 1) → ℝ} (hsum : ∑ l : Fin (K + 1), lam l = 1)
    (hlast : lam (Fin.last K) ≠ 0) (c : E) :
    cwenoLastOpt lam c (fun _ ↦ c) = c := by
  have hhead : ∑ k : Fin K, lam k.castSucc = 1 - lam (Fin.last K) := by
    have hsplit : (∑ k : Fin K, lam k.castSucc) + lam (Fin.last K) = 1 := by
      rw [← Fin.sum_univ_castSucc, hsum]
    linarith
  rw [cwenoLastOpt_def, ← Finset.sum_smul, hhead, sub_smul, one_smul, sub_sub_cancel,
    smul_smul, inv_mul_cancel₀ hlast, one_smul]

/-- Exact linear-functional conservation of `cwenoLastOpt`. -/
theorem cwenoLastOpt_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {K : ℕ} {lam : Fin (K + 1) → ℝ}
    {pLarge : E} {pSmall : Fin K → E} (L : E →ₗ[ℝ] F) {v : F}
    (hsum : ∑ l : Fin (K + 1), lam l = 1) (hlast : lam (Fin.last K) ≠ 0)
    (hLarge : L pLarge = v) (hSmall : ∀ k, L (pSmall k) = v) :
    L (cwenoLastOpt lam pLarge pSmall) = v := by
  rw [cwenoLastOpt_def, map_smul, map_sub, map_sum]
  simp only [map_smul, hLarge, hSmall]
  exact cwenoLastOpt_const hsum hlast v

/-- Nonlinear `cwenoLastRecon` reproduces any constant state `c`. -/
theorem cwenoLastRecon_const {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (p : ℕ) {ε : ℝ} {lam si : Fin (K + 1) → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (K + 1), lam l = 1)
    (hlast : lam (Fin.last K) ≠ 0) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (c : E) :
    cwenoLastRecon p ε lam si c (fun _ ↦ c) = c := by
  rw [cwenoLastRecon_def, cwenoLastOpt_const hsum hlast c, ← Finset.sum_smul, ← add_smul,
    add_comm, ← Fin.sum_univ_castSucc, sum_wenoJSWeight_eq_one p hlam (by linarith) hε hsi,
    one_smul]

/-- Exact linear-functional (cell-average) conservation of `cwenoLastRecon`. -/
theorem cwenoLastRecon_map_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {K : ℕ} (p : ℕ) {ε : ℝ} {lam si : Fin (K + 1) → ℝ}
    {pLarge : E} {pSmall : Fin K → E} (L : E →ₗ[ℝ] F) {v : F}
    (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin (K + 1), lam l = 1)
    (hlast : lam (Fin.last K) ≠ 0) (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hLarge : L pLarge = v) (hSmall : ∀ k, L (pSmall k) = v) :
    L (cwenoLastRecon p ε lam si pLarge pSmall) = v := by
  rw [cwenoLastRecon_def, map_add, map_smul, map_sum]
  simp only [map_smul, cwenoLastOpt_map_linear L hsum hlast hLarge hSmall, hSmall,
    ← Finset.sum_smul, ← add_smul, add_comm (wenoJSWeight p ε lam si (Fin.last K)),
    ← Fin.sum_univ_castSucc, sum_wenoJSWeight_eq_one p hlam (by linarith) hε hsi, one_smul]

/-- When all stencils share smoothness indicator `c` (`0 < c + ε`), `cwenoLastRecon` recovers
`pLarge` identically. -/
theorem cwenoLastRecon_eq_pLarge_of_const_si {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (p : ℕ) {ε c : ℝ} {lam si : Fin (K + 1) → ℝ} (hεc : 0 < c + ε)
    (hsum : ∑ l : Fin (K + 1), lam l = 1) (hlast : lam (Fin.last K) ≠ 0)
    (hsi : ∀ l, si l = c) (pLarge : E) (pSmall : Fin K → E) :
    cwenoLastRecon p ε lam si pLarge pSmall = pLarge := by
  rw [cwenoLastRecon_def]
  simp only [wenoJSWeight_of_const_si p hεc hsum hsi]
  exact cwenoLast_optimal_combination hlast pLarge pSmall

/-- Exact deviation of `cwenoLastRecon` from `pLarge` in terms of `wenoJSWeight - lam`. -/
theorem cwenoLastRecon_sub_pLarge {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ℕ}
    (p : ℕ) (ε : ℝ) {lam : Fin (K + 1) → ℝ} (si : Fin (K + 1) → ℝ)
    (hlast : lam (Fin.last K) ≠ 0) (pLarge : E) (pSmall : Fin K → E) :
    cwenoLastRecon p ε lam si pLarge pSmall - pLarge =
      (wenoJSWeight p ε lam si (Fin.last K) - lam (Fin.last K)) •
          cwenoLastOpt lam pLarge pSmall +
        ∑ k : Fin K, (wenoJSWeight p ε lam si k.castSucc - lam k.castSucc) • pSmall k := by
  rw [cwenoLastRecon_def]
  conv_lhs => arg 2; rw [← cwenoLast_optimal_combination hlast pLarge pSmall]
  rw [add_sub_add_comm, ← sub_smul, ← Finset.sum_sub_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm)

end WENOJS

/-! ### Targeted ENO (TENO) Scale Separation, Cut-Off Selection, and Two-Stage Reconstruction -/

section TENO

/-- Unnormalized TENO strong scale-separation factor $\gamma_k = 1 / (SI_k + \varepsilon)^q$. -/
noncomputable def tenoScaleSep {n : ℕ} (q : ℕ) (ε : ℝ) (si : Fin n → ℝ) (k : Fin n) : ℝ :=
  1 / (si k + ε) ^ q

/-- Normalized TENO smoothness indicator $\chi_k = \gamma_k / \sum_\ell \gamma_\ell$. -/
noncomputable def tenoNormIndicator {n : ℕ} (q : ℕ) (ε : ℝ) (si : Fin n → ℝ) (k : Fin n) : ℝ :=
  tenoScaleSep q ε si k / ∑ l : Fin n, tenoScaleSep q ε si l

/-- Sharp binary TENO cut-off $\delta_k \in \{0, 1\}$ at threshold `cT`. -/
noncomputable def tenoCutoff {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) : ℝ :=
  if χ k < cT then 0 else 1

/-- Equal-weight renormalization $w_k = \delta_k / \sum_\ell \delta_\ell$ over surviving TENO
stencils. -/
noncomputable def tenoEqualWeight {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) : ℝ :=
  tenoCutoff cT χ k / ∑ l : Fin n, tenoCutoff cT χ l

/-- Stage-2 equal-weight TENO blend across `K` directional candidate stencils. -/
noncomputable def tenoSmallBlend {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siSmall : Fin K → ℝ) (pSmall : Fin K → E) : E :=
  ∑ k : Fin K, tenoEqualWeight cT (tenoNormIndicator q ε siSmall) k • pSmall k

/-- Hierarchical two-stage TENO reconstruction (Ji–Fu): selects `pLarge` when `Fin.last K` passes
the Stage-1 cut-off and falls back to `tenoSmallBlend` on `0 .. K - 1` otherwise. -/
noncomputable def tenoTwoStageRecon {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siFull : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) : E :=
  if tenoCutoff cT (tenoNormIndicator q ε siFull) (Fin.last K) = 1 then pLarge
  else tenoSmallBlend q ε cT (fun k ↦ siFull k.castSucc) pSmall

theorem tenoScaleSep_def {n : ℕ} (q : ℕ) (ε : ℝ) (si : Fin n → ℝ) (k : Fin n) :
    tenoScaleSep q ε si k = 1 / (si k + ε) ^ q := by rfl

theorem tenoNormIndicator_def {n : ℕ} (q : ℕ) (ε : ℝ) (si : Fin n → ℝ) (k : Fin n) :
    tenoNormIndicator q ε si k =
      tenoScaleSep q ε si k / ∑ l : Fin n, tenoScaleSep q ε si l := by rfl

theorem tenoCutoff_def {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) :
    tenoCutoff cT χ k = if χ k < cT then 0 else 1 := by rfl

theorem tenoEqualWeight_def {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) :
    tenoEqualWeight cT χ k = tenoCutoff cT χ k / ∑ l : Fin n, tenoCutoff cT χ l := by rfl

theorem tenoSmallBlend_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siSmall : Fin K → ℝ) (pSmall : Fin K → E) :
    tenoSmallBlend q ε cT siSmall pSmall =
      ∑ k : Fin K, tenoEqualWeight cT (tenoNormIndicator q ε siSmall) k • pSmall k := by rfl

theorem tenoTwoStageRecon_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siFull : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E) :
    tenoTwoStageRecon q ε cT siFull pLarge pSmall =
      if tenoCutoff cT (tenoNormIndicator q ε siFull) (Fin.last K) = 1 then pLarge
      else tenoSmallBlend q ε cT (fun k ↦ siFull k.castSucc) pSmall := by rfl

@[simp, grind =]
theorem tenoCutoff_eq_zero_iff {n : ℕ} {cT : ℝ} {χ : Fin n → ℝ} {k : Fin n} :
    tenoCutoff cT χ k = 0 ↔ χ k < cT := by
  rw [tenoCutoff_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem tenoCutoff_eq_one_iff {n : ℕ} {cT : ℝ} {χ : Fin n → ℝ} {k : Fin n} :
    tenoCutoff cT χ k = 1 ↔ cT ≤ χ k := by
  rw [tenoCutoff_def]; split_ifs with h
  · simp [not_le_of_gt h]
  · simp [not_lt.mp h]

/-- Every TENO binary cut-off value is nonnegative. -/
theorem tenoCutoff_nonneg {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) :
    0 ≤ tenoCutoff cT χ k := by
  rw [tenoCutoff_def]; split_ifs <;> norm_num

/-- Every TENO binary cut-off value is bounded above by `1`. -/
theorem tenoCutoff_le_one {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) :
    tenoCutoff cT χ k ≤ 1 := by
  rw [tenoCutoff_def]; split_ifs <;> norm_num

/-- Each TENO scale-separation factor is strictly positive when `0 < ε` and `0 ≤ si k`. -/
theorem tenoScaleSep_pos {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ} {k : Fin n}
    (hε : 0 < ε) (hsi : 0 ≤ si k) : 0 < tenoScaleSep q ε si k :=
  one_div_pos.mpr (pow_pos (by linarith) q)

/-- Each TENO scale-separation factor is nonnegative when `0 < ε` and `0 ≤ si k`. -/
theorem tenoScaleSep_nonneg {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ} {k : Fin n}
    (hε : 0 < ε) (hsi : 0 ≤ si k) : 0 ≤ tenoScaleSep q ε si k :=
  le_of_lt (tenoScaleSep_pos q hε hsi)

/-- For `0 < n`, `0 < ε`, and `0 ≤ si l`, the sum of TENO scale-separation factors is positive. -/
theorem sum_tenoScaleSep_pos {n : ℕ} (hn : 0 < n) (q : ℕ) {ε : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) : 0 < ∑ l : Fin n, tenoScaleSep q ε si l := by
  let k₀ : Fin n := ⟨0, hn⟩
  exact lt_of_lt_of_le (tenoScaleSep_pos q hε (hsi k₀))
    (Finset.single_le_sum (fun l _ ↦ tenoScaleSep_nonneg q hε (hsi l)) (Finset.mem_univ k₀))

/-- Every normalized TENO smoothness indicator is strictly positive when `0 < ε` and `0 ≤ si l`. -/
theorem tenoNormIndicator_pos {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin n) : 0 < tenoNormIndicator q ε si k :=
  div_pos (tenoScaleSep_pos q hε (hsi k)) (sum_tenoScaleSep_pos k.pos q hε hsi)

/-- Every normalized TENO smoothness indicator is nonnegative when `0 < ε` and `0 ≤ si l`. -/
theorem tenoNormIndicator_nonneg {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin n) : 0 ≤ tenoNormIndicator q ε si k :=
  le_of_lt (tenoNormIndicator_pos q hε hsi k)

/-- Every normalized TENO smoothness indicator is bounded above by `1`. -/
theorem tenoNormIndicator_le_one {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (k : Fin n) : tenoNormIndicator q ε si k ≤ 1 := by
  rw [tenoNormIndicator_def, div_le_one (sum_tenoScaleSep_pos k.pos q hε hsi)]
  exact Finset.single_le_sum (fun l _ ↦ tenoScaleSep_nonneg q hε (hsi l)) (Finset.mem_univ k)

/-- For `0 < n`, the normalized TENO smoothness indicators form a simplex partition of unity. -/
theorem sum_tenoNormIndicator_eq_one {n : ℕ} (hn : 0 < n) (q : ℕ) {ε : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) : ∑ k : Fin n, tenoNormIndicator q ε si k = 1 := by
  simp only [tenoNormIndicator_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_tenoScaleSep_pos hn q hε hsi))

/-- On a constant profile `fun _ ↦ c` (`0 < ε`, `0 ≤ c`), every normalized TENO indicator equals
`1 / n`. -/
theorem tenoNormIndicator_const {n : ℕ} (q : ℕ) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) (k : Fin n) :
    tenoNormIndicator q ε (fun _ : Fin n ↦ c) k = 1 / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt k.pos)
  have hg : tenoScaleSep q ε (fun _ : Fin n ↦ c) k ≠ 0 := ne_of_gt (tenoScaleSep_pos q hε hc)
  have hsum : (∑ l : Fin n, tenoScaleSep q ε (fun _ : Fin n ↦ c) l) =
      (n : ℝ) * tenoScaleSep q ε (fun _ : Fin n ↦ c) k := by simp [tenoScaleSep_def]
  rw [tenoNormIndicator_def, hsum]
  field_simp [hn, hg]

/-- Strict monotonicity of the TENO scale-separation ratio in the exponent `q`: whenever
`0 ≤ si j < si k` and `q₁ < q₂`, $\gamma_j(q_1)/\gamma_k(q_1) < \gamma_j(q_2)/\gamma_k(q_2)$. -/
theorem tenoScaleSep_ratio_strictMono_exp {n q₁ q₂ : ℕ} (hq : q₁ < q₂)
    {ε : ℝ} {si : Fin n → ℝ} {j k : Fin n}
    (hε : 0 < ε) (hsij : 0 ≤ si j) (hjk : si j < si k) :
    tenoScaleSep q₁ ε si j / tenoScaleSep q₁ ε si k <
      tenoScaleSep q₂ ε si j / tenoScaleSep q₂ ε si k := by
  have hj_pos : 0 < si j + ε := by linarith
  have hk_pos : 0 < si k + ε := by linarith
  have hratio_eq : ∀ q : ℕ,
      tenoScaleSep q ε si j / tenoScaleSep q ε si k = ((si k + ε) / (si j + ε)) ^ q := fun q ↦ by
    rw [tenoScaleSep_def, tenoScaleSep_def, div_pow]
    field_simp [ne_of_gt (pow_pos hj_pos q), ne_of_gt (pow_pos hk_pos q)]
  rw [hratio_eq q₁, hratio_eq q₂]
  exact pow_lt_pow_right₀ ((one_lt_div hj_pos).mpr (by linarith)) hq

/-- Simplex pigeonhole principle: for `0 < n`, any unit-sum vector `χ : Fin n → ℝ` has a coordinate
bounded below by `1 / n`. -/
theorem exists_ge_inv_card_of_sum_eq_one {n : ℕ} (hn : 0 < n) {χ : Fin n → ℝ}
    (hsum : ∑ k : Fin n, χ k = 1) : ∃ k : Fin n, 1 / (n : ℝ) ≤ χ k := by
  by_contra h; push Not at h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ k : Fin n, χ k < ∑ _k : Fin n, (1 / (n : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ h k
  have hrhs : (∑ _k : Fin n, (1 / (n : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  linarith

/-- Any smoothest stencil `k₀` (`∀ l, si k₀ ≤ si l`) satisfies `1 / n ≤ tenoNormIndicator`. -/
theorem tenoNormIndicator_ge_inv_of_min {n : ℕ} (q : ℕ) {ε : ℝ} {si : Fin n → ℝ} {k₀ : Fin n}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hmin : ∀ l, si k₀ ≤ si l) :
    1 / (n : ℝ) ≤ tenoNormIndicator q ε si k₀ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr k₀.pos
  have hS_pos : 0 < ∑ l : Fin n, tenoScaleSep q ε si l := sum_tenoScaleSep_pos k₀.pos q hε hsi
  have hle : ∀ l : Fin n, tenoScaleSep q ε si l ≤ tenoScaleSep q ε si k₀ := fun l ↦
    one_div_le_one_div_of_le (pow_pos (by linarith [hsi k₀]) q)
      (pow_le_pow_left₀ (by linarith [hsi k₀]) (by linarith [hmin l]) q)
  have hsum_le : ∑ l : Fin n, tenoScaleSep q ε si l ≤ (n : ℝ) * tenoScaleSep q ε si k₀ := by
    refine le_trans (Finset.sum_le_sum fun l _ ↦ hle l) (le_of_eq ?_)
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [tenoNormIndicator_def, div_le_div_iff₀ hn_pos hS_pos]
  linarith

/-- Smoothest-stencil survival: whenever `0 < n` and `cT ≤ 1 / n`, at least one stencil passes the
TENO cut-off. -/
theorem exists_tenoCutoff_eq_one {n : ℕ} (hn : 0 < n) (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hcT : cT ≤ 1 / (n : ℝ)) :
    ∃ k : Fin n, tenoCutoff cT (tenoNormIndicator q ε si) k = 1 := by
  obtain ⟨k, hk⟩ :=
    exists_ge_inv_card_of_sum_eq_one hn (sum_tenoNormIndicator_eq_one hn q hε hsi)
  exact ⟨k, tenoCutoff_eq_one_iff.mpr (le_trans hcT hk)⟩

/-- Unconditional lower bound `1 ≤ ∑ k, tenoCutoff` whenever `0 < n` and `cT ≤ 1 / n`. -/
theorem one_le_sum_tenoCutoff {n : ℕ} (hn : 0 < n) (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hcT : cT ≤ 1 / (n : ℝ)) :
    1 ≤ ∑ k : Fin n, tenoCutoff cT (tenoNormIndicator q ε si) k := by
  obtain ⟨k₀, hk₀⟩ := exists_tenoCutoff_eq_one hn q hε hsi hcT
  exact hk₀ ▸ Finset.single_le_sum (fun k _ ↦ tenoCutoff_nonneg _ _ k) (Finset.mem_univ k₀)

/-- Strict positivity of the TENO cut-off denominator whenever `0 < n` and `cT ≤ 1 / n`. -/
theorem sum_tenoCutoff_pos {n : ℕ} (hn : 0 < n) (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hcT : cT ≤ 1 / (n : ℝ)) :
    0 < ∑ k : Fin n, tenoCutoff cT (tenoNormIndicator q ε si) k :=
  lt_of_lt_of_le zero_lt_one (one_le_sum_tenoCutoff hn q hε hsi hcT)

/-- Sharpness counterexample for `cT ≤ 1 / n`: when `1 / n < cT`, any constant profile `fun _ ↦ c`
(`0 < ε`, `0 ≤ c`) yields `∑ k, tenoCutoff ... k = 0`. -/
theorem sum_tenoCutoff_const_eq_zero_of_gt {n : ℕ} (q : ℕ) {ε c cT : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c) (hcT : 1 / (n : ℝ) < cT) :
    ∑ k : Fin n, tenoCutoff cT (tenoNormIndicator q ε (fun _ ↦ c)) k = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [tenoCutoff_eq_zero_iff, tenoNormIndicator_const q hε hc k]
  exact hcT

/-- Every equal-weight TENO weight is nonnegative. -/
theorem tenoEqualWeight_nonneg {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ) (k : Fin n) :
    0 ≤ tenoEqualWeight cT χ k :=
  div_nonneg (tenoCutoff_nonneg cT χ k) (Finset.sum_nonneg fun l _ ↦ tenoCutoff_nonneg cT χ l)

/-- Every equal-weight TENO weight is bounded above by `1` when the cut-off sum is positive. -/
theorem tenoEqualWeight_le_one {n : ℕ} {cT : ℝ} {χ : Fin n → ℝ}
    (hpos : 0 < ∑ l : Fin n, tenoCutoff cT χ l) (k : Fin n) :
    tenoEqualWeight cT χ k ≤ 1 := by
  rw [tenoEqualWeight_def, div_le_one hpos]
  exact Finset.single_le_sum (fun l _ ↦ tenoCutoff_nonneg cT χ l) (Finset.mem_univ k)

/-- Whenever the cut-off sum is positive, `tenoEqualWeight` forms a partition of unity. -/
theorem sum_tenoEqualWeight_eq_one_of_pos {n : ℕ} {cT : ℝ} {χ : Fin n → ℝ}
    (hpos : 0 < ∑ l : Fin n, tenoCutoff cT χ l) :
    ∑ k : Fin n, tenoEqualWeight cT χ k = 1 := by
  simp only [tenoEqualWeight_def, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

/-- Under `0 < n`, `0 < ε`, `0 ≤ si l`, and `cT ≤ 1 / n`, `tenoEqualWeight` sums to `1`. -/
theorem sum_tenoEqualWeight_eq_one {n : ℕ} (hn : 0 < n) (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l) (hcT : cT ≤ 1 / (n : ℝ)) :
    ∑ k : Fin n, tenoEqualWeight cT (tenoNormIndicator q ε si) k = 1 :=
  sum_tenoEqualWeight_eq_one_of_pos (sum_tenoCutoff_pos hn q hε hsi hcT)

/-- Exact cut-off zeroing characterization when at least one candidate stencil survives. -/
theorem tenoEqualWeight_eq_zero_iff {n : ℕ} {cT : ℝ} {χ : Fin n → ℝ}
    (hpos : 0 < ∑ l : Fin n, tenoCutoff cT χ l) (k : Fin n) :
    tenoEqualWeight cT χ k = 0 ↔ χ k < cT := by
  rw [tenoEqualWeight_def, div_eq_zero_iff, or_iff_left (ne_of_gt hpos), tenoCutoff_eq_zero_iff]

/-- Smooth-regime lower bound on the normalized central indicator under bounded ratio `B`. -/
theorem tenoNormIndicator_last_ge_of_ratio_bound {K : ℕ} (q : ℕ) {ε cT B : ℝ}
    {siFull : Fin (K + 1) → ℝ} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l) (hB : 0 ≤ B)
    (hratio : ∀ k : Fin K, siFull (Fin.last K) + ε ≤ B * (siFull k.castSucc + ε))
    (hcT : cT * (1 + (K : ℝ) * B ^ q) ≤ 1) :
    cT ≤ tenoNormIndicator q ε siFull (Fin.last K) := by
  set L : Fin (K + 1) := Fin.last K
  have hS_pos : 0 < ∑ l : Fin (K + 1), tenoScaleSep q ε siFull l :=
    sum_tenoScaleSep_pos (Nat.succ_pos K) q hε hsi
  have hden_pos : 0 < 1 + (K : ℝ) * B ^ q := by positivity
  have hterm_le : ∀ k : Fin K,
      tenoScaleSep q ε siFull k.castSucc ≤ B ^ q * tenoScaleSep q ε siFull L := fun k ↦ by
    rw [tenoScaleSep_def, tenoScaleSep_def]
    have hk_pos : 0 < (siFull k.castSucc + ε) ^ q := pow_pos (by linarith [hsi k.castSucc]) q
    have hL_pow_pos : 0 < (siFull L + ε) ^ q := pow_pos (by linarith [hsi L]) q
    have hpow : (siFull L + ε) ^ q ≤ B ^ q * (siFull k.castSucc + ε) ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [hsi L]) (hratio k) q
    rw [mul_one_div, le_div_iff₀ hL_pow_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hk_pos]
    linarith
  have hsum_le : ∑ l : Fin (K + 1), tenoScaleSep q ε siFull l ≤
      (1 + (K : ℝ) * B ^ q) * tenoScaleSep q ε siFull L := by
    rw [Fin.sum_univ_castSucc]
    have hsmall : ∑ k : Fin K, tenoScaleSep q ε siFull k.castSucc ≤
        (K : ℝ) * (B ^ q * tenoScaleSep q ε siFull L) := by
      refine le_trans (Finset.sum_le_sum fun k _ ↦ hterm_le k) (le_of_eq ?_)
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  refine le_trans ((le_div_iff₀ hden_pos).mpr hcT) ?_
  rw [tenoNormIndicator_def, div_le_div_iff₀ hden_pos hS_pos]
  linarith

/-- Under `siFull (Fin.last K) + ε ≤ B * (siFull k.castSucc + ε)` and `cT * (1 + K * B ^ q) ≤ 1`,
the central stencil passes the Stage-1 TENO cut-off. -/
theorem tenoCutoff_last_eq_one_of_ratio_bound {K : ℕ} (q : ℕ) {ε cT B : ℝ}
    {siFull : Fin (K + 1) → ℝ} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l) (hB : 0 ≤ B)
    (hratio : ∀ k : Fin K, siFull (Fin.last K) + ε ≤ B * (siFull k.castSucc + ε))
    (hcT : cT * (1 + (K : ℝ) * B ^ q) ≤ 1) :
    tenoCutoff cT (tenoNormIndicator q ε siFull) (Fin.last K) = 1 :=
  tenoCutoff_eq_one_iff.mpr (tenoNormIndicator_last_ge_of_ratio_bound q hε hsi hB hratio hcT)

/-- Exact smooth-regime restoration of two-stage TENO: under bounded indicator ratio `B` and
`cT * (1 + K * B ^ q) ≤ 1`, `tenoTwoStageRecon` returns `pLarge` identically. -/
theorem tenoTwoStageRecon_eq_pLarge_of_ratio_bound {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : ℕ} (q : ℕ) {ε cT B : ℝ} {siFull : Fin (K + 1) → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l) (hB : 0 ≤ B)
    (hratio : ∀ k : Fin K, siFull (Fin.last K) + ε ≤ B * (siFull k.castSucc + ε))
    (hcT : cT * (1 + (K : ℝ) * B ^ q) ≤ 1) (pLarge : E) (pSmall : Fin K → E) :
    tenoTwoStageRecon q ε cT siFull pLarge pSmall = pLarge := by
  have hcut := tenoCutoff_last_eq_one_of_ratio_bound q hε hsi hB hratio hcT
  simp only [tenoTwoStageRecon_def, hcut, ↓reduceIte]

/-- Smooth-regime restoration when `siFull (Fin.last K) ≤ siFull k.castSucc` and
`cT * (K + 1) ≤ 1`. -/
theorem tenoTwoStageRecon_eq_pLarge_of_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : ℕ} (q : ℕ) {ε cT : ℝ} {siFull : Fin (K + 1) → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l)
    (hle : ∀ k : Fin K, siFull (Fin.last K) ≤ siFull k.castSucc)
    (hcT : cT * ((K : ℝ) + 1) ≤ 1) (pLarge : E) (pSmall : Fin K → E) :
    tenoTwoStageRecon q ε cT siFull pLarge pSmall = pLarge := by
  refine tenoTwoStageRecon_eq_pLarge_of_ratio_bound q hε hsi zero_le_one
    (fun k ↦ by linarith [hle k]) ?_ pLarge pSmall
  simpa only [one_pow, mul_one, add_comm (1 : ℝ)] using hcT

/-- Discontinuity-detection bound: if `(si j + ε) ^ q < cT * (si m + ε) ^ q`, then
`tenoNormIndicator q ε si m < cT`. -/
theorem tenoNormIndicator_lt_of_shock {n : ℕ} (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    {j m : Fin n} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hshock : (si j + ε) ^ q < cT * (si m + ε) ^ q) :
    tenoNormIndicator q ε si m < cT := by
  have hj_pow : 0 < (si j + ε) ^ q := pow_pos (by linarith [hsi j]) q
  have hm_pow : 0 < (si m + ε) ^ q := pow_pos (by linarith [hsi m]) q
  have hj_le_sum : tenoScaleSep q ε si j ≤ ∑ l : Fin n, tenoScaleSep q ε si l :=
    Finset.single_le_sum (fun l _ ↦ tenoScaleSep_nonneg q hε (hsi l)) (Finset.mem_univ j)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (tenoScaleSep_nonneg q hε (hsi m))
    (tenoScaleSep_pos q hε (hsi j)) hj_le_sum) ?_
  have hdiv : tenoScaleSep q ε si m / tenoScaleSep q ε si j =
      (si j + ε) ^ q / (si m + ε) ^ q := by
    rw [tenoScaleSep_def, tenoScaleSep_def]; field_simp [ne_of_gt hj_pow, ne_of_gt hm_pow]
  rw [hdiv, div_lt_iff₀ hm_pow]
  exact hshock

/-- Sharp ENO cut-off rejection when `(si j + ε) ^ q < cT * (si m + ε) ^ q`. -/
theorem tenoCutoff_eq_zero_of_shock {n : ℕ} (q : ℕ) {ε cT : ℝ} {si : Fin n → ℝ}
    {j m : Fin n} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ si l)
    (hshock : (si j + ε) ^ q < cT * (si m + ε) ^ q) :
    tenoCutoff cT (tenoNormIndicator q ε si) m = 0 :=
  tenoCutoff_eq_zero_iff.mpr (tenoNormIndicator_lt_of_shock q hε hsi hshock)

/-- Stage-1 discontinuity rejection of two-stage TENO: if some directional stencil `j` satisfies
`(siFull j.castSucc + ε) ^ q < cT * (siFull (Fin.last K) + ε) ^ q`, then `tenoTwoStageRecon`
switches identically to `tenoSmallBlend`. -/
theorem tenoTwoStageRecon_eq_smallBlend_of_shock {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : ℕ} (q : ℕ) {ε cT : ℝ} {siFull : Fin (K + 1) → ℝ} {j : Fin K}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l)
    (hshock : (siFull j.castSucc + ε) ^ q < cT * (siFull (Fin.last K) + ε) ^ q)
    (pLarge : E) (pSmall : Fin K → E) :
    tenoTwoStageRecon q ε cT siFull pLarge pSmall =
      tenoSmallBlend q ε cT (fun k ↦ siFull k.castSucc) pSmall := by
  have hcut : tenoCutoff cT (tenoNormIndicator q ε siFull) (Fin.last K) = 0 :=
    tenoCutoff_eq_zero_of_shock q hε hsi hshock
  simp only [tenoTwoStageRecon_def, hcut, zero_ne_one, ↓reduceIte]

/-- Stage-2 exact directional shock exclusion: under `cT ≤ 1 / K`, if
`(siSmall j + ε) ^ q < cT * (siSmall m + ε) ^ q`, then `tenoEqualWeight ... m = 0` identically
with strictly positive cut-off denominator. -/
theorem tenoEqualWeight_eq_zero_of_shock {K : ℕ} (q : ℕ) {ε cT : ℝ} {siSmall : Fin K → ℝ}
    {j m : Fin K} (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siSmall l) (hcT : cT ≤ 1 / (K : ℝ))
    (hshock : (siSmall j + ε) ^ q < cT * (siSmall m + ε) ^ q) :
    tenoEqualWeight cT (tenoNormIndicator q ε siSmall) m = 0 := by
  rw [tenoEqualWeight_eq_zero_iff (sum_tenoCutoff_pos j.pos q hε hsi hcT)]
  exact tenoNormIndicator_lt_of_shock q hε hsi hshock

/-- `tenoSmallBlend` reproduces any constant state `c` whenever `0 < K` and `cT ≤ 1 / K`. -/
theorem tenoSmallBlend_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (hK : 0 < K) (q : ℕ) {ε cT : ℝ} {siSmall : Fin K → ℝ}
    (hε : 0 < ε) (hsi : ∀ k, 0 ≤ siSmall k) (hcT : cT ≤ 1 / (K : ℝ)) (c : E) :
    tenoSmallBlend q ε cT siSmall (fun _ ↦ c) = c := by
  rw [tenoSmallBlend_def, ← Finset.sum_smul, sum_tenoEqualWeight_eq_one hK q hε hsi hcT, one_smul]

/-- Any linear map commutes with `tenoSmallBlend`. -/
theorem map_tenoSmallBlend {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {K : ℕ} (L : E →ₗ[ℝ] F)
    (q : ℕ) (ε cT : ℝ) (siSmall : Fin K → ℝ) (pSmall : Fin K → E) :
    L (tenoSmallBlend q ε cT siSmall pSmall) =
      tenoSmallBlend q ε cT siSmall (fun k ↦ L (pSmall k)) := by
  simp [tenoSmallBlend_def]

/-- Exact linear-functional conservation of `tenoSmallBlend` under `0 < K` and `cT ≤ 1 / K`. -/
theorem tenoSmallBlend_map_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {K : ℕ} (L : E →ₗ[ℝ] F) {v : F}
    (hK : 0 < K) (q : ℕ) {ε cT : ℝ} {siSmall : Fin K → ℝ} {pSmall : Fin K → E}
    (hε : 0 < ε) (hsi : ∀ k, 0 ≤ siSmall k) (hcT : cT ≤ 1 / (K : ℝ))
    (hSmall : ∀ k, L (pSmall k) = v) :
    L (tenoSmallBlend q ε cT siSmall pSmall) = v := by
  rw [map_tenoSmallBlend]; simp only [hSmall]
  exact tenoSmallBlend_const hK q hε hsi hcT v

/-- Unconditional constant reproduction of `tenoTwoStageRecon` across both stages whenever `0 < K`
and `cT ≤ 1 / K`. -/
theorem tenoTwoStageRecon_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (hK : 0 < K) (q : ℕ) {ε cT : ℝ} {siFull : Fin (K + 1) → ℝ}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l) (hcT : cT ≤ 1 / (K : ℝ)) (c : E) :
    tenoTwoStageRecon q ε cT siFull c (fun _ ↦ c) = c := by
  rw [tenoTwoStageRecon_def]; split_ifs
  · rfl
  · exact tenoSmallBlend_const hK q hε (fun k ↦ hsi k.castSucc) hcT c

/-- Unconditional linear-functional (cell-average) conservation of `tenoTwoStageRecon` across both
Stage 1 and Stage 2 whenever `0 < K` and `cT ≤ 1 / K`. -/
theorem tenoTwoStageRecon_map_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {K : ℕ} (L : E →ₗ[ℝ] F) {v : F}
    (hK : 0 < K) (q : ℕ) {ε cT : ℝ} {siFull : Fin (K + 1) → ℝ}
    {pLarge : E} {pSmall : Fin K → E}
    (hε : 0 < ε) (hsi : ∀ l, 0 ≤ siFull l) (hcT : cT ≤ 1 / (K : ℝ))
    (hLarge : L pLarge = v) (hSmall : ∀ k, L (pSmall k) = v) :
    L (tenoTwoStageRecon q ε cT siFull pLarge pSmall) = v := by
  rw [tenoTwoStageRecon_def]; split_ifs
  · exact hLarge
  · exact tenoSmallBlend_map_linear L hK q hε (fun k ↦ hsi k.castSucc) hcT hSmall

private theorem tenoNormIndicator_comp_perm {n : ℕ} (q : ℕ) (ε : ℝ) (si : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    tenoNormIndicator q ε (si ∘ σ) = tenoNormIndicator q ε si ∘ σ := by
  ext k; simp only [Function.comp_apply, tenoNormIndicator_def, tenoScaleSep_def]
  congr 1; exact Equiv.sum_comp σ fun l ↦ 1 / (si l + ε) ^ q

private theorem tenoEqualWeight_comp_perm {n : ℕ} (cT : ℝ) (χ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    tenoEqualWeight cT (χ ∘ σ) k = tenoEqualWeight cT χ (σ k) := by
  simp only [tenoEqualWeight_def, tenoCutoff_def, Function.comp_apply]
  congr 1; exact Equiv.sum_comp σ fun l ↦ if χ l < cT then (0 : ℝ) else 1

/-- Permutation invariance of `tenoSmallBlend` under relabeling `σ : Equiv.Perm (Fin K)`. -/
theorem tenoSmallBlend_perm {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siSmall : Fin K → ℝ) (pSmall : Fin K → E) (σ : Equiv.Perm (Fin K)) :
    tenoSmallBlend q ε cT (siSmall ∘ σ) (pSmall ∘ σ) = tenoSmallBlend q ε cT siSmall pSmall := by
  rw [tenoSmallBlend_def, tenoSmallBlend_def, tenoNormIndicator_comp_perm]
  simp_rw [tenoEqualWeight_comp_perm, Function.comp_apply]
  exact Equiv.sum_comp σ fun k ↦
    tenoEqualWeight cT (tenoNormIndicator q ε siSmall) k • pSmall k

/-- Directional-stencil permutation invariance of `tenoTwoStageRecon` under `σ : Equiv.Perm (Fin K)`
fixing the central index `Fin.last K`. -/
theorem tenoTwoStageRecon_perm {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : ℕ}
    (q : ℕ) (ε cT : ℝ) (siFull : Fin (K + 1) → ℝ) (pLarge : E) (pSmall : Fin K → E)
    (σ : Equiv.Perm (Fin K)) :
    tenoTwoStageRecon q ε cT
        (Fin.lastCases (siFull (Fin.last K)) (fun k ↦ siFull (σ k).castSucc))
        pLarge (pSmall ∘ σ) =
      tenoTwoStageRecon q ε cT siFull pLarge pSmall := by
  set siPerm : Fin (K + 1) → ℝ :=
    Fin.lastCases (siFull (Fin.last K)) (fun k ↦ siFull (σ k).castSucc)
  have hsum_sep : ∑ l : Fin (K + 1), tenoScaleSep q ε siPerm l =
      ∑ l : Fin (K + 1), tenoScaleSep q ε siFull l := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin K,
        tenoScaleSep q ε siPerm k.castSucc = tenoScaleSep q ε siFull (σ k).castSucc := fun k ↦ by
      simp [tenoScaleSep_def, siPerm]
    have hlast : tenoScaleSep q ε siPerm (Fin.last K) =
        tenoScaleSep q ε siFull (Fin.last K) := by
      simp [tenoScaleSep_def, siPerm]
    simp_rw [hcast, hlast]
    congr 1
    exact Equiv.sum_comp σ fun k ↦ tenoScaleSep q ε siFull k.castSucc
  have hcut_last : tenoCutoff cT (tenoNormIndicator q ε siPerm) (Fin.last K) =
      tenoCutoff cT (tenoNormIndicator q ε siFull) (Fin.last K) := by
    have hnorm : tenoNormIndicator q ε siPerm (Fin.last K) =
        tenoNormIndicator q ε siFull (Fin.last K) := by
      rw [tenoNormIndicator_def, tenoNormIndicator_def, hsum_sep]
      simp [tenoScaleSep_def, siPerm]
    rw [tenoCutoff_def, tenoCutoff_def, hnorm]
  have hsmall_eq : (fun k : Fin K ↦ siPerm k.castSucc) = (fun k : Fin K ↦ siFull k.castSucc) ∘ σ :=
    funext fun k ↦ by simp [siPerm]
  rw [tenoTwoStageRecon_def, tenoTwoStageRecon_def, hcut_last, hsmall_eq, tenoSmallBlend_perm]

/-- Joint intended-domain benchmark witness (`K = 4` directional stencils + 1 central stencil,
`q = 6`, `p = 2`, `ε = 1`, `cT = 1 / 100`):
1. On `siSmooth = ![1, 1, 1, 1, 2]`, two-stage TENO restores `pLarge` identically whereas the
   Jiang–Shu central weight strictly deviates from `lam (Fin.last 4)`.
2. On `siShock = ![0, 0, 0, 9, 9]`, two-stage TENO rejects `pLarge` in Stage 1 and assigns exact
   weight `0` to the shocked directional stencil `3 : Fin 4` in Stage 2. -/
private theorem teno_vs_wenoJS_benchmark_witness {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (pLarge : E) (pSmall : Fin 4 → E) :
    let lam : Fin 5 → ℝ := ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 2]
    let siSmooth : Fin 5 → ℝ := ![1, 1, 1, 1, 2]
    let siShock : Fin 5 → ℝ := ![0, 0, 0, 9, 9]
    tenoTwoStageRecon 6 1 (1 / 100) siSmooth pLarge pSmall = pLarge ∧
      wenoJSWeight 2 1 lam siSmooth (Fin.last 4) ≠ lam (Fin.last 4) ∧
      tenoTwoStageRecon 6 1 (1 / 100) siShock pLarge pSmall =
        tenoSmallBlend 6 1 (1 / 100) (fun k ↦ siShock k.castSucc) pSmall ∧
      tenoEqualWeight (1 / 100)
        (tenoNormIndicator 6 1 (fun k : Fin 4 ↦ siShock k.castSucc)) 3 = 0 := by
  dsimp only
  have hsiSmooth : ∀ l : Fin 5, 0 ≤ (![(1 : ℝ), 1, 1, 1, 2] : Fin 5 → ℝ) l := by
    intro l; fin_cases l <;> norm_num
  have hsiShock : ∀ l : Fin 5, 0 ≤ (![(0 : ℝ), 0, 0, 9, 9] : Fin 5 → ℝ) l := by
    intro l; fin_cases l <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tenoTwoStageRecon_eq_pLarge_of_ratio_bound 6 (B := 3 / 2)
      zero_lt_one hsiSmooth (by norm_num) ?_ (by norm_num) pLarge pSmall
    intro k; fin_cases k <;> norm_num [Fin.last]
  · refine wenoJSWeight_last_ne_linear_of_uniform_small (c := 1) (by omega) (by omega)
      zero_lt_one hsiSmooth ?_ ?_ ?_ (by norm_num [Fin.last])
    · intro l; fin_cases l <;> norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
    · intro k; fin_cases k <;> norm_num
  · refine tenoTwoStageRecon_eq_smallBlend_of_shock 6 (j := 0)
      zero_lt_one hsiShock ?_ pLarge pSmall
    norm_num [Fin.last]
  · refine tenoEqualWeight_eq_zero_of_shock 6 (j := 0)
      zero_lt_one (fun k ↦ hsiShock k.castSucc) (by norm_num) ?_
    norm_num

end TENO

/-! ### Multidimensional (`d`-Variate) Jiang–Shu Smoothness Indicator on `MvPolynomial (Fin d) ℝ` -/

section MultidimensionalSmoothnessIndicator

open MeasureTheory

/-- Iterated formal partial derivative $\partial^{\alpha} p$ of `p : MvPolynomial (Fin d) ℝ` along
multi-index `α : Fin d → ℕ`. -/
noncomputable def mvPolyMultiPartial {d : ℕ} (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  Fin.foldr d (fun i q ↦ ((MvPolynomial.pderiv i)^[α i]) q) p

/-- $d$-dimensional Jiang–Shu $L^2$ smoothness indicator of derivative order bound `r` over
`V : Set (Fin d → ℝ)`. -/
noncomputable def mvSmoothnessIndicator {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter
      (fun α ↦ 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ r),
    ∫ x in V, (MvPolynomial.eval x (mvPolyMultiPartial α p)) ^ 2

theorem mvPolyMultiPartial_def {d : ℕ} (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℝ) :
    mvPolyMultiPartial α p = Fin.foldr d (fun i q ↦ ((MvPolynomial.pderiv i)^[α i]) q) p := by
  rfl

theorem mvSmoothnessIndicator_def {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) :
    mvSmoothnessIndicator r V p =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter
          (fun α ↦ 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ r),
        ∫ x in V, (MvPolynomial.eval x (mvPolyMultiPartial α p)) ^ 2 := by rfl

private theorem pderiv_iterate_zero {d : ℕ} (i : Fin d) (n : ℕ) :
    ((MvPolynomial.pderiv (R := ℝ) i)^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private noncomputable def foldPartialLinear {m d : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  Fin.foldr m (fun k L ↦ ((MvPolynomial.pderiv (R := ℝ) (ι k)).toLinearMap ^ (β k)).comp L)
    LinearMap.id

private noncomputable def foldPartial {m d : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  Fin.foldr m (fun k q ↦ ((MvPolynomial.pderiv (ι k))^[β k]) q) p

private theorem foldPartialLinear_succ {m d : ℕ} (ι : Fin (m + 1) → Fin d)
    (β : Fin (m + 1) → ℕ) :
    foldPartialLinear ι β =
      ((MvPolynomial.pderiv (R := ℝ) (ι 0)).toLinearMap ^ (β 0)).comp
        (foldPartialLinear (fun k ↦ ι k.succ) (fun k ↦ β k.succ)) :=
  Fin.foldr_succ _ _

private theorem foldPartial_succ {m d : ℕ} (ι : Fin (m + 1) → Fin d) (β : Fin (m + 1) → ℕ)
    (p : MvPolynomial (Fin d) ℝ) :
    foldPartial ι β p =
      ((MvPolynomial.pderiv (ι 0))^[β 0])
        (foldPartial (fun k ↦ ι k.succ) (fun k ↦ β k.succ) p) :=
  Fin.foldr_succ _ _

private theorem foldPartialLinear_apply {m d : ℕ} (ι : Fin m → Fin d) (β : Fin m → ℕ)
    (p : MvPolynomial (Fin d) ℝ) :
    foldPartialLinear ι β p = foldPartial ι β p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldPartialLinear_succ, foldPartial_succ, LinearMap.comp_apply, pow_apply_eq_iterate,
      ih (fun k ↦ ι k.succ) (fun k ↦ β k.succ)]
    rfl

private theorem foldPartial_of_forall_zero {m d : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    (hβ : ∀ k, β k = 0) (p : MvPolynomial (Fin d) ℝ) : foldPartial ι β p = p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldPartial_succ, ih (fun k ↦ ι k.succ) (fun k ↦ hβ k.succ), hβ 0,
      Function.iterate_zero, id_eq]

private theorem foldPartial_C {m d : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    (hβ : 1 ≤ ∑ k : Fin m, β k) (c : ℝ) : foldPartial ι β (MvPolynomial.C c) = 0 := by
  induction m with
  | zero => simp at hβ
  | succ m ih =>
    rw [foldPartial_succ]
    rw [Fin.sum_univ_succ] at hβ
    by_cases htail : 1 ≤ ∑ k : Fin m, β k.succ
    · rw [ih (fun k ↦ ι k.succ) htail, pderiv_iterate_zero]
    · have hsum0 : ∑ k : Fin m, β k.succ = 0 := by omega
      have htail0 : ∀ k : Fin m, β k.succ = 0 :=
        fun k ↦ (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k)
      rw [foldPartial_of_forall_zero (fun k ↦ ι k.succ) htail0]
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ β 0)
      rw [hb, Function.iterate_succ_apply, MvPolynomial.pderiv_C, pderiv_iterate_zero]

private theorem foldPartial_X_eq_one {m d : ℕ} (ι : Fin m → Fin d) {β : Fin m → ℕ}
    {j : Fin d} {k₀ : Fin m} (hι : ι k₀ = j) (hβ₀ : β k₀ = 1)
    (hβ_other : ∀ k, k ≠ k₀ → β k = 0) : foldPartial ι β (MvPolynomial.X j) = 1 := by
  induction m with
  | zero => exact Fin.elim0 k₀
  | succ m ih =>
    rw [foldPartial_succ]
    revert hι hβ₀ hβ_other
    refine Fin.cases ?_ (fun k₁ ↦ ?_) k₀
    · intro hι0 hβ0 hother
      have htail : ∀ k : Fin m, β k.succ = 0 := fun k ↦ hother k.succ (Fin.succ_ne_zero k)
      rw [foldPartial_of_forall_zero (fun k ↦ ι k.succ) htail, hβ0, hι0,
        Function.iterate_one, MvPolynomial.pderiv_X_self]
    · intro hι1 hβ1 hother
      have hb0 : β 0 = 0 := hother 0 (Fin.succ_ne_zero k₁).symm
      have hinner : foldPartial (fun k ↦ ι k.succ) (fun k ↦ β k.succ) (MvPolynomial.X j) = 1 :=
        ih (fun k ↦ ι k.succ) hι1 hβ1
          (fun k hk ↦ hother k.succ (fun h ↦ hk (Fin.succ_injective m h)))
      rw [hinner, hb0, Function.iterate_zero, id_eq]

private theorem foldPartial_X_eq_zero {m d : ℕ} {ι : Fin m → Fin d} (hι : Function.Injective ι)
    {β : Fin m → ℕ} (hsum : 1 ≤ ∑ k : Fin m, β k) (j : Fin d)
    (hnot : ¬ ∃ k₀ : Fin m, ι k₀ = j ∧ β k₀ = 1 ∧ ∀ k, k ≠ k₀ → β k = 0) :
    foldPartial ι β (MvPolynomial.X j) = 0 := by
  induction m with
  | zero => simp at hsum
  | succ m ih =>
    rw [foldPartial_succ]
    rw [Fin.sum_univ_succ] at hsum
    by_cases htail : 1 ≤ ∑ k : Fin m, β k.succ
    · by_cases hex : ∃ k₁ : Fin m,
          ι k₁.succ = j ∧ β k₁.succ = 1 ∧ ∀ k, k ≠ k₁ → β k.succ = 0
      · rcases hex with ⟨k₁, hι1, hβ1, hother1⟩
        rw [foldPartial_X_eq_one (fun k ↦ ι k.succ) hι1 hβ1 hother1]
        have hb0_ne : β 0 ≠ 0 := fun hb0 ↦ hnot ⟨k₁.succ, hι1, hβ1, fun k ↦
          Fin.cases (fun _ ↦ hb0)
            (fun k' hk' ↦ hother1 k' (fun heq ↦ hk' (congrArg Fin.succ heq))) k⟩
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hb0_ne)
        rw [hb, Function.iterate_succ_apply, MvPolynomial.pderiv_one, pderiv_iterate_zero]
      · rw [ih (ι := fun k ↦ ι k.succ) (fun _ _ h ↦ Fin.succ_injective m (hι h)) htail hex,
          pderiv_iterate_zero]
    · have hsum0 : ∑ k : Fin m, β k.succ = 0 := by omega
      have htail0 : ∀ k : Fin m, β k.succ = 0 :=
        fun k ↦ (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k)
      rw [foldPartial_of_forall_zero (fun k ↦ ι k.succ) htail0]
      by_cases hij : ι 0 = j
      · have hb0_ne1 : β 0 ≠ 1 := fun hb1 ↦ hnot ⟨0, hij, hb1, fun k ↦
          Fin.cases (fun h ↦ absurd rfl h) (fun k' _ ↦ htail0 k') k⟩
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ β 0)
        rw [hij, hb, Function.iterate_succ_apply, Function.iterate_succ_apply,
          MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one, pderiv_iterate_zero]
      · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ β 0)
        rw [hb, Function.iterate_succ_apply, MvPolynomial.pderiv_X_of_ne (Ne.symm hij),
          pderiv_iterate_zero]

@[simp, grind =]
theorem mvPolyMultiPartial_zero_index {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    mvPolyMultiPartial 0 p = p :=
  foldPartial_of_forall_zero id (fun _ ↦ rfl) p

@[simp, grind =]
theorem mvPolyMultiPartial_zero {d : ℕ} (α : Fin d → ℕ) :
    mvPolyMultiPartial α 0 = 0 := by
  change foldPartial id α 0 = 0
  rw [← foldPartialLinear_apply, map_zero]

/-- Additivity of $d$-variate iterated formal partial derivatives. -/
theorem mvPolyMultiPartial_add {d : ℕ} (α : Fin d → ℕ) (p q : MvPolynomial (Fin d) ℝ) :
    mvPolyMultiPartial α (p + q) = mvPolyMultiPartial α p + mvPolyMultiPartial α q := by
  change foldPartial id α (p + q) = foldPartial id α p + foldPartial id α q
  simp only [← foldPartialLinear_apply, map_add]

/-- Scalar homogeneity of $d$-variate iterated formal partial derivatives. -/
theorem mvPolyMultiPartial_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    mvPolyMultiPartial α (c • p) = c • mvPolyMultiPartial α p := by
  change foldPartial id α (c • p) = c • foldPartial id α p
  simp only [← foldPartialLinear_apply, map_smul]

/-- Linearity of `mvPolyMultiPartial` across finite sums. -/
theorem mvPolyMultiPartial_sum {d : ℕ} {ι : Type*} (α : Fin d → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) :
    mvPolyMultiPartial α (∑ i ∈ s, f i) = ∑ i ∈ s, mvPolyMultiPartial α (f i) := by
  change foldPartial id α (∑ i ∈ s, f i) = ∑ i ∈ s, foldPartial id α (f i)
  simp only [← foldPartialLinear_apply, map_sum]

/-- Every non-trivial formal partial derivative (`1 ≤ ∑ i, α i`) of a constant polynomial
vanishes. -/
theorem mvPolyMultiPartial_C {d : ℕ} {α : Fin d → ℕ} (hα : 1 ≤ ∑ i : Fin d, α i) (c : ℝ) :
    mvPolyMultiPartial α (MvPolynomial.C c) = 0 :=
  foldPartial_C id hα c

/-- Evaluating `mvPolyMultiPartial` at `Pi.single j 1` on `X j` yields `1`. -/
theorem mvPolyMultiPartial_X_single {d : ℕ} {α : Fin d → ℕ} {j : Fin d}
    (hα : α = Pi.single j 1) : mvPolyMultiPartial α (MvPolynomial.X j) = 1 := by
  subst hα
  exact foldPartial_X_eq_one id rfl (Pi.single_eq_same j 1) (fun k hk ↦ Pi.single_eq_of_ne hk 1)

/-- Every non-trivial formal partial derivative (`1 ≤ ∑ i, α i`) of `X j` at `α ≠ Pi.single j 1`
vanishes. -/
theorem mvPolyMultiPartial_X_of_ne {d : ℕ} {α : Fin d → ℕ} {j : Fin d}
    (hsum : 1 ≤ ∑ i : Fin d, α i) (hne : α ≠ Pi.single j 1) :
    mvPolyMultiPartial α (MvPolynomial.X j) = 0 := by
  refine foldPartial_X_eq_zero Function.injective_id hsum j ?_
  rintro ⟨k₀, hjk₀, hα₀, hother⟩
  dsimp only [id] at hjk₀
  subst hjk₀
  apply hne
  ext k
  by_cases hk : k = k₀
  · subst hk; simp [hα₀]
  · rw [hother k hk, Pi.single_eq_of_ne hk]

/-- The $d$-dimensional Jiang–Shu smoothness indicator is always nonnegative. -/
theorem mvSmoothnessIndicator_nonneg {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) : 0 ≤ mvSmoothnessIndicator r V p := by
  rw [mvSmoothnessIndicator_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem mvSmoothnessIndicator_zero_order {d : ℕ} (V : Set (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) : mvSmoothnessIndicator 0 V p = 0 := by
  rw [mvSmoothnessIndicator_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  simp only [Finset.mem_filter] at hα; omega

/-- Every constant $d$-variate polynomial has smoothness indicator `0`. -/
@[simp, grind =]
theorem mvSmoothnessIndicator_C {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ)) (c : ℝ) :
    mvSmoothnessIndicator r V (MvPolynomial.C c) = 0 := by
  rw [mvSmoothnessIndicator_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  simp only [Finset.mem_filter] at hα
  rw [mvPolyMultiPartial_C hα.2.1]; simp

@[simp, grind =]
theorem mvSmoothnessIndicator_zero {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ)) :
    mvSmoothnessIndicator r V 0 = 0 := by
  simpa only [map_zero] using mvSmoothnessIndicator_C r V 0

/-- Adding a constant polynomial leaves the $d$-dimensional smoothness indicator unchanged. -/
theorem mvSmoothnessIndicator_add_C {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ))
    (p : MvPolynomial (Fin d) ℝ) (c : ℝ) :
    mvSmoothnessIndicator r V (p + MvPolynomial.C c) = mvSmoothnessIndicator r V p := by
  rw [mvSmoothnessIndicator_def, mvSmoothnessIndicator_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [Finset.mem_filter] at hα
  rw [mvPolyMultiPartial_add, mvPolyMultiPartial_C hα.2.1, add_zero]

/-- Quadratic homogeneity of the $d$-dimensional smoothness indicator under scalar
multiplication. -/
theorem mvSmoothnessIndicator_smul {d : ℕ} (r : ℕ) (V : Set (Fin d → ℝ)) (α : ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    mvSmoothnessIndicator r V (α • p) = α ^ 2 * mvSmoothnessIndicator r V p := by
  rw [mvSmoothnessIndicator_def, mvSmoothnessIndicator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have heval : ∀ x : Fin d → ℝ,
      (MvPolynomial.eval x (mvPolyMultiPartial β (α • p))) ^ 2 =
        α ^ 2 * (MvPolynomial.eval x (mvPolyMultiPartial β p)) ^ 2 := fun x ↦ by
    rw [mvPolyMultiPartial_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_pow]
  simp_rw [heval, integral_const_mul]

/-- Exact closed-form evaluation of `mvSmoothnessIndicator` on any $d$-dimensional affine
polynomial $c_0 + \sum_i c_i x_i$ for `1 ≤ r`:
$$SI_r(V, p) = \left(\sum_{i=0}^{d-1} c_i^2\right) \mathrm{vol}(V).$$ -/
theorem mvSmoothnessIndicator_affine {d r : ℕ} (hr : 1 ≤ r) (V : Set (Fin d → ℝ))
    (c₀ : ℝ) (c : Fin d → ℝ) :
    mvSmoothnessIndicator r V
        (MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i) =
      (∑ i : Fin d, (c i) ^ 2) * (volume V).toReal := by
  classical
  set p : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i
  set S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter
      (fun α ↦ 1 ≤ ∑ i, α i ∧ ∑ i, α i ≤ r)
  have hp_partial : ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i →
      mvPolyMultiPartial α p = ∑ i : Fin d, c i • mvPolyMultiPartial α (MvPolynomial.X i) := by
    intro α hα; dsimp only [p]
    rw [mvPolyMultiPartial_add, mvPolyMultiPartial_C hα, zero_add, mvPolyMultiPartial_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← MvPolynomial.smul_eq_C_mul, mvPolyMultiPartial_smul]
  let e : Fin d → (Fin d → ℕ) := fun j ↦ Pi.single j 1
  have he_inj : ∀ j₁ ∈ (Finset.univ : Finset (Fin d)), ∀ j₂ ∈ (Finset.univ : Finset (Fin d)),
      e j₁ = e j₂ → j₁ = j₂ := fun j₁ _ j₂ _ heq ↦ by
    by_contra hne
    have hval := congrFun heq j₁
    simp [e, Pi.single_eq_of_ne hne] at hval
  have he_sum : ∀ j : Fin d, ∑ i : Fin d, e j i = 1 := fun j ↦ by simp [e]
  have hsub : Finset.univ.image e ⊆ S := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i ↦ ?_, by rw [he_sum j], by rw [he_sum j]; exact hr⟩
    by_cases hij : i = j
    · subst hij; simp [e]; omega
    · simp [e, Pi.single_eq_of_ne hij]
  rw [mvSmoothnessIndicator_def]
  have hsum_eq :
      ∑ α ∈ S, ∫ x in V, (MvPolynomial.eval x (mvPolyMultiPartial α p)) ^ 2 =
        ∑ α ∈ Finset.univ.image e,
          ∫ x in V, (MvPolynomial.eval x (mvPolyMultiPartial α p)) ^ 2 := by
    refine (Finset.sum_subset hsub fun α hα hnot ↦ ?_).symm
    simp only [S, Finset.mem_filter] at hα
    have hne : ∀ i : Fin d, α ≠ Pi.single i 1 := fun i hi ↦
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    have hzero : mvPolyMultiPartial α p = 0 := by
      rw [hp_partial α hα.2.1]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [mvPolyMultiPartial_X_of_ne hα.2.1 (hne i), smul_zero]
    simp [hzero]
  rw [hsum_eq, Finset.sum_image he_inj]
  have hterm : ∀ j : Fin d, mvPolyMultiPartial (e j) p = MvPolynomial.C (c j) := fun j ↦ by
    rw [hp_partial (e j) (by rw [he_sum j]), Finset.sum_eq_single j]
    · rw [mvPolyMultiPartial_X_single rfl, MvPolynomial.smul_eq_C_mul, mul_one]
    · intro i _ hij
      have hne_ji : e j ≠ Pi.single i 1 := fun h ↦
        hij (he_inj j (Finset.mem_univ _) i (Finset.mem_univ _) h).symm
      rw [mvPolyMultiPartial_X_of_ne (by rw [he_sum j]) hne_ji, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm, MvPolynomial.eval_C, setIntegral_const, smul_eq_mul, Measure.real]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Extended-nonnegative exact evaluation of `mvSmoothnessIndicator` on an affine polynomial over
any finite-measure domain `V` (`volume V ≠ ⊤`), guarded against infinite-measure totalization. -/
theorem ofReal_mvSmoothnessIndicator_affine {d r : ℕ} (hr : 1 ≤ r) {V : Set (Fin d → ℝ)}
    (hV : volume V ≠ ⊤) (c₀ : ℝ) (c : Fin d → ℝ) :
    ENNReal.ofReal (mvSmoothnessIndicator r V
        (MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i)) =
      ENNReal.ofReal (∑ i : Fin d, (c i) ^ 2) * volume V := by
  rw [mvSmoothnessIndicator_affine hr V c₀ c,
    ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)),
    ENNReal.ofReal_toReal hV]

/-- Strict positivity of `mvSmoothnessIndicator` on any non-constant $d$-variate affine polynomial
(`∃ i, c i ≠ 0`) over a positive finite-measure domain (`0 < volume V < ⊤`). -/
theorem mvSmoothnessIndicator_affine_pos {d r : ℕ} (hr : 1 ≤ r) {V : Set (Fin d → ℝ)}
    (hV₀ : volume V ≠ 0) (hV : volume V ≠ ⊤) (c₀ : ℝ) {c : Fin d → ℝ}
    (hc : ∃ i : Fin d, c i ≠ 0) :
    0 < mvSmoothnessIndicator r V
      (MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i) := by
  rw [mvSmoothnessIndicator_affine hr V c₀ c]
  rcases hc with ⟨i₀, hi₀⟩
  have hgrad : 0 < ∑ i : Fin d, (c i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) (Finset.mem_univ i₀))
  exact mul_pos hgrad (ENNReal.toReal_pos hV₀ hV)

/-- Concrete evaluation on the $d$-dimensional unit hypercube $[0, 1]^d$: for `1 ≤ r`, the
smoothness indicator of $c_0 + \sum_i c_i x_i$ equals $\sum_i c_i^2$. -/
theorem mvSmoothnessIndicator_affine_unitCube {d r : ℕ} (hr : 1 ≤ r) (c₀ : ℝ) (c : Fin d → ℝ) :
    mvSmoothnessIndicator r (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
        (MvPolynomial.C c₀ + ∑ i : Fin d, MvPolynomial.C (c i) * MvPolynomial.X i) =
      ∑ i : Fin d, (c i) ^ 2 := by
  rw [mvSmoothnessIndicator_affine hr, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

end MultidimensionalSmoothnessIndicator

end NumericalAnalysis.FiniteVolume
