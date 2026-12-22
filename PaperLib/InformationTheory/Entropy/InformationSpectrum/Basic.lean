module

public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Information Spectrum and Base-2 Rényi Entropy

Base-2 discrete Rényi entropies $H_\alpha^{\mathrm{bits}}(p) = (\log 2)^{-1} H_\alpha(p)$ on
`PMF X` over arbitrary types $X$, deterministic pushforward contraction across all orders
$\alpha \in [0, \infty]$, pointwise information content $\imath_p(x) = -\log_2 p(x)$, strict and
non-strict information spectra $G_p(t) = \mathbb{P}[\imath_p(X) > t]$ and
$F_p(t) = \mathbb{P}[\imath_p(X) \ge t]$, almost-everywhere agreement on $(0, \infty)$, and the
integral information-spectrum entropy functional recovering $H_\alpha^{\mathrm{bits}}(p)$ for all
$\alpha \in [0, \infty)$.

## Main declarations

- `PaperLib.InformationTheory.pmfRenyiEntropyBits`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_eq_zero_iff`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_anti`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_map_equiv`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_prod`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_fintype`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_le_log2_card`.
- `PaperLib.InformationTheory.pmfRenyiEntropy_map_le`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_map_le`.
- `PaperLib.InformationTheory.pmfInfo`, `PaperLib.InformationTheory.pmfInfo_eq_ofReal`,
  `PaperLib.InformationTheory.pmfSpectrumStrict`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_eq_tsum_lt`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_eq_tsum_le`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_le_one`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_le_one`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_antitone`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_antitone`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_le_nonStrict`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_le_strict_of_lt`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_nonpos`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_nonpos`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_add_compl_eq_one`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_ae_eq_strict`,
  `PaperLib.InformationTheory.pmfSpectrumStrict_map_equiv`,
  `PaperLib.InformationTheory.pmfSpectrumNonStrict_map_equiv`.
- `PaperLib.InformationTheory.spectrumEntropy`,
  `PaperLib.InformationTheory.spectrumEntropy_mono`,
  `PaperLib.InformationTheory.spectrumEntropy_pmfSpectrumStrict`,
  `PaperLib.InformationTheory.spectrumEntropy_pmfSpectrumNonStrict`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_uniform_bool`,
  `PaperLib.InformationTheory.exists_pmfSpectrumStrict_strict_lt`.

## References

- Te Sun Han, *Information-Spectrum Methods in Information Theory*, Springer, Berlin, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, 2006, DOI `10.1002/047174882x`, ISBN `978-0-471-24195-9`.
- Alfréd Rényi, *On Measures of Entropy and Information*, Proc. 4th Berkeley Symp. Math.
  Statist. Probab. 1 (1961), 547–561.
* Yanina Y. Shkel, Anuj Kumar Yadav, *Information Spectrum Converse for Minimum Entropy
  Couplings and Functional Representations*, arXiv:2305.05745 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter _root_.InformationTheory

namespace PaperLib.InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma inv_log_two_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr log_two_pos

private lemma ofReal_inv_log_two_ne_zero : ENNReal.ofReal (Real.log 2)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.mpr inv_log_two_pos).ne'

/-! ### Base-2 Rényi Entropy -/

section BaseTwoRenyi

variable {X Y : Type*}

/-- Base-2 discrete Rényi entropy $H_\alpha^{\mathrm{bits}}(p) = (\log 2)^{-1} H_\alpha(p)
\in [0, \infty]$ of order $\alpha \in [0, \infty]$. -/
def pmfRenyiEntropyBits (α : ℝ≥0∞) (p : PMF X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2)⁻¹ * pmfRenyiEntropy α p

/-- Definitional unfolding of `pmfRenyiEntropyBits`. -/
lemma pmfRenyiEntropyBits_def (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropyBits α p = ENNReal.ofReal (Real.log 2)⁻¹ * pmfRenyiEntropy α p := by rfl

@[simp, grind =] lemma pmfRenyiEntropyBits_zero (p : PMF X) :
    pmfRenyiEntropyBits 0 p = ENNReal.ofReal (Real.log 2)⁻¹ * pmfHartleyEntropy p := by
  simp [pmfRenyiEntropyBits_def]

@[simp, grind =] lemma pmfRenyiEntropyBits_one (p : PMF X) :
    pmfRenyiEntropyBits 1 p = ENNReal.ofReal (Real.log 2)⁻¹ * pmfShannonEntropy p := by
  simp [pmfRenyiEntropyBits_def]

@[simp, grind =] lemma pmfRenyiEntropyBits_top (p : PMF X) :
    pmfRenyiEntropyBits ∞ p = ENNReal.ofReal (Real.log 2)⁻¹ * pmfMinEntropy p := by
  simp [pmfRenyiEntropyBits_def]

@[simp, grind =] lemma pmfRenyiEntropyBits_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (htop : α ≠ ∞) (p : PMF X) :
    pmfRenyiEntropyBits α p =
      ENNReal.ofReal (Real.log 2)⁻¹ *
        (((1 - α.toReal)⁻¹ : ℝ) * ENNReal.log (∑' x, p x ^ α.toReal)).toENNReal := by
  simp [pmfRenyiEntropyBits_def, h0, h1, htop]

@[simp, grind =] lemma pmfRenyiEntropyBits_pure (α : ℝ≥0∞) (a : X) :
    pmfRenyiEntropyBits α (PMF.pure a) = 0 := by
  simp [pmfRenyiEntropyBits_def]

/-- For every order $\alpha \in [0, \infty]$, $H_\alpha^{\mathrm{bits}}(p) = 0$ if and only if
$p$ is a Dirac point mass. -/
theorem pmfRenyiEntropyBits_eq_zero_iff (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropyBits α p = 0 ↔ ∃ a, p = PMF.pure a := by
  rw [pmfRenyiEntropyBits_def, mul_eq_zero, or_iff_right ofReal_inv_log_two_ne_zero,
    pmfRenyiEntropy_eq_zero_iff]

/-- Order antotonicity of base-2 discrete Rényi entropy on $[0, \infty]$. -/
theorem pmfRenyiEntropyBits_anti (p : PMF X) :
    Antitone (fun α : ℝ≥0∞ ↦ pmfRenyiEntropyBits α p) := fun _ _ hab ↦
  mul_le_mul_of_nonneg_left (pmfRenyiEntropy_anti p hab) zero_le

/-- Base-2 discrete Rényi entropy is invariant under pushforward along an equivalence
$e : X \simeq Y$. -/
theorem pmfRenyiEntropyBits_map_equiv (e : X ≃ Y) (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropyBits α (p.map e) = pmfRenyiEntropyBits α p := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropy_map_equiv, ← pmfRenyiEntropyBits_def]

/-- Additivity of base-2 discrete Rényi entropy on independent products for all $\alpha$. -/
theorem pmfRenyiEntropyBits_prod (α : ℝ≥0∞) (p : PMF X) (q : PMF Y) :
    pmfRenyiEntropyBits α (p.prod q) = pmfRenyiEntropyBits α p + pmfRenyiEntropyBits α q := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropy_prod, mul_add, ← pmfRenyiEntropyBits_def,
    ← pmfRenyiEntropyBits_def]

/-- Finite-type sum formula for base-2 discrete Rényi entropy of order
$\alpha \notin \{0, 1, \infty\}$. -/
theorem pmfRenyiEntropyBits_fintype [Fintype X] {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (htop : α ≠ ∞) (p : PMF X) :
    pmfRenyiEntropyBits α p =
      ENNReal.ofReal ((1 - α.toReal)⁻¹ *
        (Real.log (∑ x, (p x).toReal ^ α.toReal) / Real.log 2)) := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropy_fintype h0 h1 htop,
    ← ENNReal.ofReal_mul inv_log_two_pos.le]
  congr 1; ring

/-- Finite-alphabet uniform upper bound $H_\alpha^{\mathrm{bits}}(p) \le \log_2 |X|$ for all
$\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropyBits_le_log2_card [Fintype X] (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropyBits α p ≤ ENNReal.ofReal (Real.log (Fintype.card X) / Real.log 2) := by
  rw [pmfRenyiEntropyBits_def, div_eq_inv_mul, ENNReal.ofReal_mul inv_log_two_pos.le]
  exact mul_le_mul_of_nonneg_left (pmfRenyiEntropy_le_log_card α p) zero_le

end BaseTwoRenyi

/-! ### Deterministic Pushforward Contraction -/

section PushforwardContraction

variable {X Y : Type*}

private lemma map_apply_eq_tsum_fiber (p : PMF X) (f : X → Y) (y : Y) :
    p.map f y = ∑' x : f ⁻¹' {y}, p x := by
  classical
  rw [PMF.map_apply, tsum_subtype (f ⁻¹' {y}) p]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : f x = y
  · simp [hx]
  · simp [hx, Ne.symm hx]

private lemma ennreal_tsum_rpow_le {ι : Type*} (g : ι → ℝ≥0∞) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑' i, g i) ^ r ≤ ∑' i, g i ^ r := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hr0]
  refine iSup_le fun s ↦ ?_
  have hfin : (∑ i ∈ s, g i) ^ r ≤ ∑ i ∈ s, g i ^ r := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hr0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow (g a) (∑ i ∈ s, g i) hr0.le hr1).trans
        (add_le_add le_rfl ih)
  exact hfin.trans (sum_le_tsum s)

private lemma pmfShannonEntropy_map_le (p : PMF X) (f : X → Y) :
    pmfShannonEntropy (p.map f) ≤ pmfShannonEntropy p := by
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def, ← tsum_fiberwise _ f]
  refine tsum_le_tsum fun y ↦ ?_
  let M : ℝ≥0∞ := p.map f y
  by_cases hM : M = 0
  · simp [M, hM]
  · have hM_ne_top : M ≠ ∞ := (p.map f).apply_ne_top y
    have hM_eq : M = ∑' x : f ⁻¹' {y}, p x := map_apply_eq_tsum_fiber p f y
    calc
      ENNReal.ofReal (-M.toReal * Real.log M.toReal)
        = M * ENNReal.ofReal (-Real.log M.toReal) := by
          rw [show -M.toReal * Real.log M.toReal = M.toReal * (-Real.log M.toReal) by ring,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM_ne_top]
      _ = ∑' x : f ⁻¹' {y}, p x * ENNReal.ofReal (-Real.log M.toReal) := by
          rw [hM_eq, ENNReal.tsum_mul_right]
      _ ≤ ∑' x : f ⁻¹' {y}, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) := by
          refine tsum_le_tsum fun x ↦ ?_
          conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top x.val)]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hx : p x.val = 0
          · simp [hx]
          · have hx_pos : 0 < (p x.val).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x.val)
            have hx_le : (p x.val).toReal ≤ M.toReal :=
              ENNReal.toReal_mono hM_ne_top (hM_eq ▸ le_tsum (fun z : f ⁻¹' {y} ↦ p z.val) x)
            have hlog : Real.log (p x.val).toReal ≤ Real.log M.toReal :=
              Real.log_le_log hx_pos hx_le
            nlinarith

/-- Deterministic pushforward contraction of discrete Rényi entropy: for any function $f : X \to Y$
and any order $\alpha \in [0, \infty]$, $H_\alpha(f_* p) \le H_\alpha(p)$. -/
theorem pmfRenyiEntropy_map_le (α : ℝ≥0∞) (p : PMF X) (f : X → Y) :
    pmfRenyiEntropy α (p.map f) ≤ pmfRenyiEntropy α p := by
  by_cases h0 : α = 0
  · subst h0
    rw [pmfRenyiEntropy_zero, pmfRenyiEntropy_zero, pmfHartleyEntropy_def, pmfHartleyEntropy_def,
      PMF.support_map]
    exact EReal.toENNReal_le_toENNReal
      (ENNReal.log_monotone (ENat.toENNReal_mono (Set.encard_image_le f p.support)))
  by_cases h1 : α = 1
  · subst h1
    rw [pmfRenyiEntropy_one, pmfRenyiEntropy_one]
    exact pmfShannonEntropy_map_le p f
  by_cases htop : α = ∞
  · subst htop
    rw [pmfRenyiEntropy_top, pmfRenyiEntropy_top, pmfMinEntropy_def, pmfMinEntropy_def]
    refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone ?_))
    refine iSup_le fun x ↦ le_iSup_of_le (f x) ?_
    classical
    rw [PMF.map_apply]
    exact (le_tsum (fun x' ↦ if f x = f x' then p x' else 0) x).trans_eq' (by simp)
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop]
  refine EReal.toENNReal_le_toENNReal ?_
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · have hsum_le : ∑' y, (p.map f y) ^ α.toReal ≤ ∑' x, p x ^ α.toReal := by
      rw [← tsum_fiberwise (fun x ↦ p x ^ α.toReal) f]
      refine tsum_le_tsum fun y ↦ ?_
      rw [map_apply_eq_tsum_fiber]
      exact ennreal_tsum_rpow_le (fun x : f ⁻¹' {y} ↦ p x.val) hr0 hr_lt.le
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hr_lt).le))
  · have hsum_le : ∑' x, p x ^ α.toReal ≤ ∑' y, (p.map f y) ^ α.toReal := by
      rw [← tsum_fiberwise (fun x ↦ p x ^ α.toReal) f]
      refine tsum_le_tsum fun y ↦ ?_
      let M : ℝ≥0∞ := p.map f y
      have hM_eq : M = ∑' x : f ⁻¹' {y}, p x := map_apply_eq_tsum_fiber p f y
      have hM_ne_top : M ≠ ∞ := (p.map f).apply_ne_top y
      calc
        ∑' x : f ⁻¹' {y}, p x ^ α.toReal
          ≤ ∑' x : f ⁻¹' {y}, p x * M ^ (α.toReal - 1) := by
            refine tsum_le_tsum fun x ↦ ?_
            by_cases hx : p x.val = 0
            · simp [hx, ENNReal.zero_rpow_of_pos hr0]
            · conv_lhs => rw [show α.toReal = 1 + (α.toReal - 1) by ring]
              rw [ENNReal.rpow_add 1 (α.toReal - 1) hx (p.apply_ne_top x.val), ENNReal.rpow_one]
              exact mul_le_mul_of_nonneg_left
                (ENNReal.rpow_le_rpow (hM_eq ▸ le_tsum (fun z : f ⁻¹' {y} ↦ p z.val) x)
                  (sub_nonneg.mpr hr_gt.le)) zero_le
        _ = M * M ^ (α.toReal - 1) := by rw [ENNReal.tsum_mul_right, ← hM_eq]
        _ = M ^ α.toReal := by
            by_cases hM : M = 0
            · simp [hM, ENNReal.zero_rpow_of_pos hr0]
            · conv_rhs => rw [show α.toReal = 1 + (α.toReal - 1) by ring]
              rw [ENNReal.rpow_add 1 (α.toReal - 1) hM hM_ne_top, ENNReal.rpow_one]
    rw [mul_comm (((1 - α.toReal)⁻¹ : ℝ) : EReal), mul_comm (((1 - α.toReal)⁻¹ : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right (ENNReal.log_monotone hsum_le)
      (EReal.coe_nonpos.mpr (inv_nonpos.mpr (sub_nonpos.mpr hr_gt.le)))

/-- Deterministic pushforward contraction of base-2 discrete Rényi entropy: for any function
$f : X \to Y$ and any order $\alpha \in [0, \infty]$,
$H_\alpha^{\mathrm{bits}}(f_* p) \le H_\alpha^{\mathrm{bits}}(p)$. -/
theorem pmfRenyiEntropyBits_map_le (α : ℝ≥0∞) (p : PMF X) (f : X → Y) :
    pmfRenyiEntropyBits α (p.map f) ≤ pmfRenyiEntropyBits α p := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropyBits_def]
  exact mul_le_mul_of_nonneg_left (pmfRenyiEntropy_map_le α p f) zero_le

end PushforwardContraction

/-! ### Information Content and Information Spectrum -/

section InformationContentAndSpectrum

variable {X Y : Type*}

/-- Pointwise base-2 information content (surprisal)
$\imath_p(x) = -\log_2 p(x) \in [0, \infty]$ of a symbol $x : X$ under `p : PMF X`. -/
def pmfInfo (p : PMF X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 2)⁻¹ * (-ENNReal.log (p x)).toENNReal

/-- Definitional unfolding of `pmfInfo`. -/
lemma pmfInfo_def (p : PMF X) (x : X) :
    pmfInfo p x = ENNReal.ofReal (Real.log 2)⁻¹ * (-ENNReal.log (p x)).toENNReal := by rfl

@[simp] lemma pmfInfo_apply_zero {p : PMF X} {x : X} (hx : p x = 0) : pmfInfo p x = ∞ := by
  rw [pmfInfo_def, hx, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top,
    ENNReal.mul_top ofReal_inv_log_two_ne_zero]

@[simp] lemma pmfInfo_apply_one {p : PMF X} {x : X} (hx : p x = 1) : pmfInfo p x = 0 := by
  rw [pmfInfo_def, hx, ENNReal.log_one, neg_zero, EReal.toENNReal_zero, mul_zero]

/-- On positive-probability atoms $p(x) \ne 0$,
$\imath_p(x) = \mathrm{ENNReal.ofReal}(-\log p(x) / \log 2)$. -/
theorem pmfInfo_eq_ofReal {p : PMF X} {x : X} (hx : p x ≠ 0) :
    pmfInfo p x = ENNReal.ofReal (-Real.log (p x).toReal / Real.log 2) := by
  rw [pmfInfo_def, ENNReal.log_pos_real hx (p.apply_ne_top x), ← EReal.coe_neg,
    EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul inv_log_two_pos.le, div_eq_inv_mul, mul_comm]

@[simp] lemma pmfInfo_le_ofReal_iff {p : PMF X} {x : X} {t : ℝ} (ht : 0 ≤ t) :
    pmfInfo p x ≤ ENNReal.ofReal t ↔ (2 : ℝ) ^ (-t) ≤ (p x).toReal := by
  by_cases hx : p x = 0
  · have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
    simp [hx, hrpow_pos.not_ge]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
    rw [pmfInfo_eq_ofReal hx, ENNReal.ofReal_le_ofReal_iff ht, div_le_iff₀ log_two_pos,
      Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hp_pos, Real.exp_le_exp,
      Real.exp_log hp_pos]
    constructor <;> intro h <;> linarith

@[simp] lemma ofReal_lt_pmfInfo_iff {p : PMF X} {x : X} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < pmfInfo p x ↔ (p x).toReal < (2 : ℝ) ^ (-t) := by
  rw [← not_le, pmfInfo_le_ofReal_iff ht, not_le]

@[simp] lemma ofReal_le_pmfInfo_iff {p : PMF X} {x : X} {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t ≤ pmfInfo p x ↔ (p x).toReal ≤ (2 : ℝ) ^ (-t) := by
  by_cases hx : p x = 0
  · have hrpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-t) := (Real.rpow_pos_of_pos (by norm_num) (-t)).le
    simp [hx, hrpow_nn]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
    have hp_le1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    rw [pmfInfo_eq_ofReal hx, ENNReal.ofReal_le_ofReal_iff']
    constructor
    · rintro (h | ht0)
      · rw [le_div_iff₀ log_two_pos] at h
        rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hp_pos, Real.exp_le_exp]
        linarith
      · obtain rfl : 0 = t := ht.antisymm ht0
        simpa using hp_le1
    · intro h
      refine Or.inl ((le_div_iff₀ log_two_pos).mpr ?_)
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hp_pos, Real.exp_le_exp] at h
      linarith

/-- Strict tail information spectrum $G_p(t) = \sum_{x : \imath_p(x) > t^+} p(x)$ of `p : PMF X`. -/
def pmfSpectrumStrict (p : PMF X) (t : ℝ) : ℝ≥0∞ :=
  ∑' x, if ENNReal.ofReal t < pmfInfo p x then p x else 0

/-- Non-strict tail information spectrum $F_p(t) = \sum_{x : \imath_p(x) \ge t^+} p(x)$ of
`p : PMF X`. -/
def pmfSpectrumNonStrict (p : PMF X) (t : ℝ) : ℝ≥0∞ :=
  ∑' x, if ENNReal.ofReal t ≤ pmfInfo p x then p x else 0

/-- Definitional unfolding of `pmfSpectrumStrict`. -/
lemma pmfSpectrumStrict_def (p : PMF X) (t : ℝ) :
    pmfSpectrumStrict p t = ∑' x, if ENNReal.ofReal t < pmfInfo p x then p x else 0 := by rfl

/-- Definitional unfolding of `pmfSpectrumNonStrict`. -/
lemma pmfSpectrumNonStrict_def (p : PMF X) (t : ℝ) :
    pmfSpectrumNonStrict p t = ∑' x, if ENNReal.ofReal t ≤ pmfInfo p x then p x else 0 := by rfl

/-- Threshold probability representation of `pmfSpectrumStrict p t` for $t \ge 0$. -/
theorem pmfSpectrumStrict_eq_tsum_lt {t : ℝ} (ht : 0 ≤ t) (p : PMF X) :
    pmfSpectrumStrict p t = ∑' x, if (p x).toReal < (2 : ℝ) ^ (-t) then p x else 0 := by
  simp [pmfSpectrumStrict_def, ht]

/-- Threshold probability representation of `pmfSpectrumNonStrict p t` for $t \ge 0$. -/
theorem pmfSpectrumNonStrict_eq_tsum_le {t : ℝ} (ht : 0 ≤ t) (p : PMF X) :
    pmfSpectrumNonStrict p t = ∑' x, if (p x).toReal ≤ (2 : ℝ) ^ (-t) then p x else 0 := by
  simp [pmfSpectrumNonStrict_def, ht]

/-- Every strict information-spectrum tail probability is at most $1$. -/
theorem pmfSpectrumStrict_le_one (p : PMF X) (t : ℝ) : pmfSpectrumStrict p t ≤ 1 :=
  p.tsum_coe ▸ tsum_le_tsum fun x ↦ by split_ifs <;> simp

/-- Every non-strict information-spectrum tail probability is at most $1$. -/
theorem pmfSpectrumNonStrict_le_one (p : PMF X) (t : ℝ) : pmfSpectrumNonStrict p t ≤ 1 :=
  p.tsum_coe ▸ tsum_le_tsum fun x ↦ by split_ifs <;> simp

/-- `pmfSpectrumStrict p` is antitone on $\mathbb{R}$. -/
theorem pmfSpectrumStrict_antitone (p : PMF X) : Antitone (pmfSpectrumStrict p) := by
  intro t₁ t₂ ht
  refine tsum_le_tsum fun x ↦ ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd ((ENNReal.ofReal_le_ofReal ht).trans_lt h2) h1
  · exact bot_le
  · exact le_rfl

/-- `pmfSpectrumNonStrict p` is antitone on $\mathbb{R}$. -/
theorem pmfSpectrumNonStrict_antitone (p : PMF X) : Antitone (pmfSpectrumNonStrict p) := by
  intro t₁ t₂ ht
  refine tsum_le_tsum fun x ↦ ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd ((ENNReal.ofReal_le_ofReal ht).trans h2) h1
  · exact bot_le
  · exact le_rfl

/-- Pointwise domination $G_p(t) \le F_p(t)$ between strict and non-strict spectra. -/
theorem pmfSpectrumStrict_le_nonStrict (p : PMF X) (t : ℝ) :
    pmfSpectrumStrict p t ≤ pmfSpectrumNonStrict p t := by
  refine tsum_le_tsum fun x ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.le h2
  · exact bot_le
  · exact le_rfl

/-- For $0 \le t_1 < t_2$, $F_p(t_2) \le G_p(t_1)$. -/
theorem pmfSpectrumNonStrict_le_strict_of_lt {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (p : PMF X) : pmfSpectrumNonStrict p t₂ ≤ pmfSpectrumStrict p t₁ := by
  have hof : ENNReal.ofReal t₁ < ENNReal.ofReal t₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht₁.trans_lt ht)).mpr ht
  refine tsum_le_tsum fun x ↦ ?_
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd (hof.trans_le h2) h1
  · exact bot_le
  · exact le_rfl

/-- For $t \le 0$, `pmfSpectrumStrict p t` equals `pmfSpectrumStrict p 0`. -/
theorem pmfSpectrumStrict_nonpos {t : ℝ} (ht : t ≤ 0) (p : PMF X) :
    pmfSpectrumStrict p t = pmfSpectrumStrict p 0 := by
  rw [pmfSpectrumStrict_def, pmfSpectrumStrict_def,
    ENNReal.ofReal_of_nonpos ht, ENNReal.ofReal_zero]

/-- At $t = 0$, `pmfSpectrumStrict p 0` sums all atoms with mass strictly less than $1$. -/
theorem pmfSpectrumStrict_zero (p : PMF X) :
    pmfSpectrumStrict p 0 = ∑' x, if p x < 1 then p x else 0 := by
  rw [pmfSpectrumStrict_eq_tsum_lt le_rfl]
  refine tsum_congr fun x ↦ ?_
  have hlt_iff : (p x).toReal < (2 : ℝ) ^ (-(0 : ℝ)) ↔ p x < 1 := by
    rw [neg_zero, Real.rpow_zero, ← ENNReal.toReal_one]
    exact ENNReal.toReal_lt_toReal (p.apply_ne_top x) ENNReal.one_ne_top
  simp only [hlt_iff]

/-- For $t \le 0$, `pmfSpectrumNonStrict p t = 1`. -/
theorem pmfSpectrumNonStrict_nonpos {t : ℝ} (ht : t ≤ 0) (p : PMF X) :
    pmfSpectrumNonStrict p t = 1 := by
  rw [pmfSpectrumNonStrict_def, ENNReal.ofReal_of_nonpos ht]
  simp

/-- Partition identity $G_p(t) + \mathbb{P}[\imath_p(X) \le t^+] = 1$. -/
theorem pmfSpectrumStrict_add_compl_eq_one (p : PMF X) (t : ℝ) :
    pmfSpectrumStrict p t +
      (∑' x, if pmfInfo p x ≤ ENNReal.ofReal t then p x else 0) = 1 := by
  rw [pmfSpectrumStrict_def, ← tsum_add]
  refine (tsum_congr fun x ↦ ?_).trans p.tsum_coe
  rcases lt_or_ge (ENNReal.ofReal t) (pmfInfo p x) with hlt | hge
  · simp [hlt, hlt.not_ge]
  · simp [hge, hge.not_gt]

/-- Almost-everywhere agreement $F_p = G_p$ on $(0, \infty)$ with respect to Lebesgue measure. -/
theorem pmfSpectrumNonStrict_ae_eq_strict (p : PMF X) :
    pmfSpectrumNonStrict p =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] pmfSpectrumStrict p := by
  change ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), pmfSpectrumNonStrict p t = pmfSpectrumStrict p t
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(pmfSpectrumStrict_antitone p).countable_not_continuousAt.ae_notMem volume]
    with t ht_cont ht_pos
  rw [not_not] at ht_cont
  refine le_antisymm ?_ (pmfSpectrumStrict_le_nonStrict p t)
  exact ge_of_tendsto ht_cont.continuousWithinAt
    (mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
      pmfSpectrumNonStrict_le_strict_of_lt hs.1.le hs.2 p)

/-- When `p` is not a Dirac point mass, `pmfSpectrumNonStrict p` and `pmfSpectrumStrict p` agree
Lebesgue almost everywhere on all of $\mathbb{R}$. -/
theorem pmfSpectrumNonStrict_ae_eq_strict_of_ne_pure (p : PMF X)
    (hp : ∀ a, p ≠ PMF.pure a) :
    pmfSpectrumNonStrict p =ᵐ[volume] pmfSpectrumStrict p := by
  have hlt1 : ∀ x : X, p x < 1 := fun x ↦ lt_of_le_of_ne (p.coe_le_one x) fun hx1 ↦ by
    apply hp x
    ext y
    by_cases hy : y = x
    · subst hy; simp [hx1]
    · have hsupp : p.support = {x} := (p.apply_eq_one_iff x).mp hx1
      have hpy0 : p y = 0 := (p.apply_eq_zero_iff y).mpr (by simp [hsupp, hy])
      simp [hpy0, PMF.pure_apply, hy]
  have hzero : pmfSpectrumStrict p 0 = 1 := by
    rw [pmfSpectrumStrict_zero]
    exact (tsum_congr fun x ↦ by simp [hlt1 x]).trans p.tsum_coe
  have hpos_ae : ∀ᵐ t ∂volume, t ∈ Set.Ioi (0 : ℝ) →
      pmfSpectrumNonStrict p t = pmfSpectrumStrict p t :=
    (ae_restrict_iff' measurableSet_Ioi).mp (pmfSpectrumNonStrict_ae_eq_strict p)
  have hne0_ae : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hpos_ae, hne0_ae] with t ht_pos ht0
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_gt
  · rw [pmfSpectrumNonStrict_nonpos ht_neg.le, pmfSpectrumStrict_nonpos ht_neg.le, hzero]
  · exact ht_pos ht_gt

/-- Sharpness of restricting `pmfSpectrumNonStrict_ae_eq_strict` to $(0, \infty)$: for any Dirac
point mass `PMF.pure a`, `pmfSpectrumNonStrict` and `pmfSpectrumStrict` differ on $(-\infty, 0]$. -/
theorem not_pmfSpectrumNonStrict_ae_eq_strict_pure (a : X) :
    ¬ (pmfSpectrumNonStrict (PMF.pure a) =ᵐ[volume] pmfSpectrumStrict (PMF.pure a)) := by
  intro hae
  have hsub : Set.Iic (0 : ℝ) ⊆
      {t : ℝ | pmfSpectrumNonStrict (PMF.pure a) t ≠ pmfSpectrumStrict (PMF.pure a) t} := by
    intro t ht
    have hns : pmfSpectrumNonStrict (PMF.pure a) t = 1 := pmfSpectrumNonStrict_nonpos ht _
    have hs : pmfSpectrumStrict (PMF.pure a) t = 0 := by
      rw [pmfSpectrumStrict_nonpos ht, pmfSpectrumStrict_zero]
      refine (tsum_eq_single a fun x hx ↦ ?_).trans (by simp)
      simp [PMF.pure_apply, hx]
    simp [hns, hs]
  have hvol0 : volume (Set.Iic (0 : ℝ)) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  simp at hvol0

private lemma map_equiv_apply (e : X ≃ Y) (p : PMF X) (y : Y) :
    p.map e y = p (e.symm y) := by
  classical
  exact (PMF.map_apply e p y).trans <| (tsum_eq_single (e.symm y) fun x hx ↦
    by simp [show y ≠ e x from fun hye ↦ hx (e.injective (by simpa using hye.symm))]).trans
      (by simp)

private lemma pmfInfo_map_equiv (e : X ≃ Y) (p : PMF X) (y : Y) :
    pmfInfo (p.map e) y = pmfInfo p (e.symm y) := by
  rw [pmfInfo_def, pmfInfo_def, map_equiv_apply]

/-- Invariance of `pmfSpectrumStrict` under pushforward along an equivalence $e : X \simeq Y$. -/
theorem pmfSpectrumStrict_map_equiv (e : X ≃ Y) (p : PMF X) (t : ℝ) :
    pmfSpectrumStrict (p.map e) t = pmfSpectrumStrict p t := by
  rw [pmfSpectrumStrict_def, pmfSpectrumStrict_def]
  simp_rw [pmfInfo_map_equiv, map_equiv_apply]
  exact e.symm.tsum_eq fun x ↦ if ENNReal.ofReal t < pmfInfo p x then p x else 0

/-- Invariance of `pmfSpectrumNonStrict` under pushforward along an equivalence
$e : X \simeq Y$. -/
theorem pmfSpectrumNonStrict_map_equiv (e : X ≃ Y) (p : PMF X) (t : ℝ) :
    pmfSpectrumNonStrict (p.map e) t = pmfSpectrumNonStrict p t := by
  rw [pmfSpectrumNonStrict_def, pmfSpectrumNonStrict_def]
  simp_rw [pmfInfo_map_equiv, map_equiv_apply]
  exact e.symm.tsum_eq fun x ↦ if ENNReal.ofReal t ≤ pmfInfo p x then p x else 0

end InformationContentAndSpectrum

/-! ### Information-Spectrum Entropy Functional -/

section SpectrumEntropyFunctional

variable {X : Type*}

/-- Information-spectrum entropy functional recovering $H_\alpha^{\mathrm{bits}}(p)$ for all
$\alpha \in [0, \infty)$ from a tail spectrum function $g : \mathbb{R} \to [0, \infty]$. -/
def spectrumEntropy (α : ℝ≥0∞) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if α = 1 then
    ∫⁻ t in Set.Ioi (0 : ℝ), g t
  else if α < 1 then
    ENNReal.ofReal ((1 - α.toReal) * Real.log 2)⁻¹ *
      (ENNReal.log (1 + ENNReal.ofReal ((1 - α.toReal) * Real.log 2) *
        ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal
  else if α ≠ ∞ then
    ENNReal.ofReal ((α.toReal - 1) * Real.log 2)⁻¹ *
      (-ENNReal.log (1 - ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
        ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal
  else
    0

/-- Definitional unfolding of `spectrumEntropy`. -/
lemma spectrumEntropy_def (α : ℝ≥0∞) (g : ℝ → ℝ≥0∞) :
    spectrumEntropy α g =
      if α = 1 then
        ∫⁻ t in Set.Ioi (0 : ℝ), g t
      else if α < 1 then
        ENNReal.ofReal ((1 - α.toReal) * Real.log 2)⁻¹ *
          (ENNReal.log (1 + ENNReal.ofReal ((1 - α.toReal) * Real.log 2) *
            ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal
      else if α ≠ ∞ then
        ENNReal.ofReal ((α.toReal - 1) * Real.log 2)⁻¹ *
          (-ENNReal.log (1 - ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
            ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal
      else
        0 := by rfl

@[simp] lemma spectrumEntropy_one (g : ℝ → ℝ≥0∞) :
    spectrumEntropy 1 g = ∫⁻ t in Set.Ioi (0 : ℝ), g t := by
  simp [spectrumEntropy_def]

@[simp] lemma spectrumEntropy_lt_one {α : ℝ≥0∞} (hα : α < 1) (g : ℝ → ℝ≥0∞) :
    spectrumEntropy α g =
      ENNReal.ofReal ((1 - α.toReal) * Real.log 2)⁻¹ *
        (ENNReal.log (1 + ENNReal.ofReal ((1 - α.toReal) * Real.log 2) *
          ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal := by
  rw [spectrumEntropy_def]
  split_ifs with h1
  · exact absurd h1 hα.ne
  · rfl

@[simp] lemma spectrumEntropy_one_lt {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ∞) (g : ℝ → ℝ≥0∞) :
    spectrumEntropy α g =
      ENNReal.ofReal ((α.toReal - 1) * Real.log 2)⁻¹ *
        (-ENNReal.log (1 - ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
          ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)))).toENNReal := by
  rw [spectrumEntropy_def]
  split_ifs with h1_eq hlt
  · exact absurd h1_eq h1.ne'
  · exact absurd hlt (not_lt_of_gt h1)
  · rfl

@[simp] lemma spectrumEntropy_top (g : ℝ → ℝ≥0∞) :
    spectrumEntropy ∞ g = 0 := by
  simp [spectrumEntropy_def]

/-- Monotonicity of `spectrumEntropy` with respect to pointwise domination on $(0, \infty)$. -/
theorem spectrumEntropy_mono {α : ℝ≥0∞} {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg : ∀ t > 0, g₁ t ≤ g₂ t) :
    spectrumEntropy α g₁ ≤ spectrumEntropy α g₂ := by
  have hint_mono : ∀ {c : ℝ},
      ∫⁻ t in Set.Ioi (0 : ℝ), g₁ t * ENNReal.ofReal (2 ^ (c * t)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), g₂ t * ENNReal.ofReal (2 ^ (c * t)) := fun {c} ↦ by
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht ↦ mul_le_mul_of_nonneg_right (hg t ht) zero_le
  by_cases h1 : α = 1
  · subst h1
    rw [spectrumEntropy_one, spectrumEntropy_one]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ hg
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rw [spectrumEntropy_lt_one hlt, spectrumEntropy_lt_one hlt]
    refine mul_le_mul_of_nonneg_left (EReal.toENNReal_le_toENNReal ?_) zero_le
    exact ENNReal.log_monotone
      (add_le_add_right (mul_le_mul_of_nonneg_left hint_mono (zero_le : (0 : ℝ≥0∞) ≤ _)) 1)
  · by_cases htop : α = ∞
    · subst htop
      simp
    · rw [spectrumEntropy_one_lt hgt htop, spectrumEntropy_one_lt hgt htop]
      refine mul_le_mul_of_nonneg_left (EReal.toENNReal_le_toENNReal ?_) zero_le
      exact EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone
        (tsub_le_tsub_left (mul_le_mul_of_nonneg_left hint_mono (zero_le : (0 : ℝ≥0∞) ≤ _)) 1))

private lemma tsum_eq_tsum_support (p : PMF X) (g : X → ℝ≥0∞) (hg : ∀ x ∉ p.support, g x = 0) :
    (∑' x : X, g x) = ∑' x : p.support, g x.val := by
  rw [tsum_subtype p.support g]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ p.support
  · simp [hx]
  · simp [hx, hg x hx]

private lemma lintegral_Ioi_indicator_Iio_exp {a u : ℝ} (ha : a ≠ 0) (hu : 0 ≤ u) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (Set.Iio u).indicator (fun t ↦ ENNReal.ofReal (Real.exp (a * t))) t =
      ENNReal.ofReal ((Real.exp (a * u) - 1) / a) := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hu]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (a * y) / a) (Real.exp (a * t)) t := by
    intro t
    rw [← mul_div_cancel_right₀ (Real.exp (a * t)) ha]
    exact ((Real.hasDerivAt_exp (a * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).div_const a
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun t ↦ (hderiv t).deriv)
    (fun t _ ↦ (hderiv t).differentiableAt) (by fun_prop)]
  simp [sub_div]

private def pmfSupportInfo (p : PMF X) (x : p.support) : ℝ :=
  -Real.log (p x.val).toReal / Real.log 2

private lemma pmfSupportInfo_nonneg (p : PMF X) (x : p.support) :
    0 ≤ pmfSupportInfo p x := by
  have hx_ne : p x.val ≠ 0 := (p.mem_support_iff x.val).mp x.property
  have hx_pos : 0 < (p x.val).toReal := ENNReal.toReal_pos hx_ne (p.apply_ne_top x.val)
  have hx_le1 : (p x.val).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x.val)
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx_le1)) log_two_pos.le

private lemma pmfSpectrumStrict_eq_tsum_support_indicator (p : PMF X) {t : ℝ} (ht : 0 ≤ t) :
    pmfSpectrumStrict p t =
      ∑' x : p.support, p x.val * (Set.Iio (pmfSupportInfo p x)).indicator (fun _ ↦ 1) t := by
  rw [pmfSpectrumStrict_def,
    tsum_eq_tsum_support p (fun y ↦ if ENNReal.ofReal t < pmfInfo p y then p y else 0)
      fun y hy ↦ by simp [(p.apply_eq_zero_iff y).mpr hy]]
  refine tsum_congr fun x ↦ ?_
  have hx_ne : p x.val ≠ 0 := (p.mem_support_iff x.val).mp x.property
  have hlt_iff : ENNReal.ofReal t < pmfInfo p x.val ↔ t < pmfSupportInfo p x := by
    rw [pmfInfo_eq_ofReal hx_ne, ← not_le, ENNReal.ofReal_le_ofReal_iff ht, not_le]; rfl
  simp only [hlt_iff]
  by_cases htu : t < pmfSupportInfo p x <;> simp [htu]

private lemma lintegral_Ioi_pmfSpectrumStrict_mul_rpow (p : PMF X) {r : ℝ} (hr : r ≠ 1) :
    ∫⁻ t in Set.Ioi (0 : ℝ), pmfSpectrumStrict p t * ENNReal.ofReal (2 ^ ((1 - r) * t)) =
      ∑' x : p.support,
        p x * ENNReal.ofReal (((p x).toReal ^ (r - 1) - 1) / ((1 - r) * Real.log 2)) := by
  have _ : Countable p.support := Set.Countable.to_subtype p.support_countable
  let f : p.support → ℝ → ℝ≥0∞ := fun x t ↦
    p x.val * (Set.Iio (pmfSupportInfo p x)).indicator
      (fun s ↦ ENNReal.ofReal (Real.exp (((1 - r) * Real.log 2) * s))) t
  have hf_meas : ∀ x : p.support, Measurable (f x) := fun x ↦
    Measurable.const_mul
      ((ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Iio) _
  have hcongr : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      pmfSpectrumStrict p t * ENNReal.ofReal (2 ^ ((1 - r) * t)) = ∑' x : p.support, f x t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t (ht : 0 < t) ↦ ?_
    rw [pmfSpectrumStrict_eq_tsum_support_indicator p ht.le, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    have hexp_eq : (2 : ℝ) ^ ((1 - r) * t) = Real.exp (((1 - r) * Real.log 2) * t) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1; ring
    dsimp only [f]
    rw [hexp_eq]
    by_cases htu : t < pmfSupportInfo p x <;> simp [htu]
  rw [lintegral_congr_ae hcongr, lintegral_tsum fun x ↦ (hf_meas x).aemeasurable]
  refine tsum_congr fun x ↦ ?_
  have ha : (1 - r) * Real.log 2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hr.symm) log_two_pos.ne'
  dsimp only [f]
  rw [lintegral_const_mul' (p x.val) _ (p.apply_ne_top x.val),
    lintegral_Ioi_indicator_Iio_exp ha (pmfSupportInfo_nonneg p x)]
  congr 2
  have hx_ne : p x.val ≠ 0 := (p.mem_support_iff x.val).mp x.property
  have hx_pos : 0 < (p x.val).toReal := ENNReal.toReal_pos hx_ne (p.apply_ne_top x.val)
  have hprod : ((1 - r) * Real.log 2) * pmfSupportInfo p x =
    Real.log (p x.val).toReal * (r - 1) := by
    dsimp only [pmfSupportInfo]
    have hlog2_ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    field_simp
    ring
  rw [hprod, ← Real.rpow_def_of_pos hx_pos]

private lemma lintegral_Ioi_pmfSpectrumStrict_one (p : PMF X) :
    ∫⁻ t in Set.Ioi (0 : ℝ), pmfSpectrumStrict p t = pmfRenyiEntropyBits 1 p := by
  have _ : Countable p.support := Set.Countable.to_subtype p.support_countable
  let f : p.support → ℝ → ℝ≥0∞ := fun x t ↦
    p x.val * (Set.Iio (pmfSupportInfo p x)).indicator (fun _ ↦ 1) t
  have hcongr : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      pmfSpectrumStrict p t = ∑' x : p.support, f x t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t (ht : 0 < t) ↦ pmfSpectrumStrict_eq_tsum_support_indicator p ht.le
  have hf_meas : ∀ x : p.support, Measurable (f x) := fun x ↦
    Measurable.const_mul (measurable_const.indicator measurableSet_Iio) _
  rw [lintegral_congr_ae hcongr, lintegral_tsum fun x ↦ (hf_meas x).aemeasurable,
    pmfRenyiEntropyBits_one, pmfShannonEntropy_def, ← ENNReal.tsum_mul_left,
    tsum_eq_tsum_support p (fun y ↦ ENNReal.ofReal (Real.log 2)⁻¹ *
      ENNReal.ofReal (-(p y).toReal * Real.log (p y).toReal))
      fun y hy ↦ by simp [(p.apply_eq_zero_iff y).mpr hy]]
  refine tsum_congr fun x ↦ ?_
  dsimp only [f]
  rw [lintegral_const_mul' (p x.val) _ (p.apply_ne_top x.val),
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_one, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul inv_log_two_pos.le]
  have hmul_p : p x.val * ENNReal.ofReal (pmfSupportInfo p x) =
      ENNReal.ofReal ((p x.val).toReal * pmfSupportInfo p x) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top x.val)]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rw [hmul_p]
  congr 1; dsimp only [pmfSupportInfo]; ring

/-- Exact information-spectrum representation `spectrumEntropy α (pmfSpectrumStrict p) =
pmfRenyiEntropyBits α p` for every order $\alpha \in [0, \infty)$. -/
theorem spectrumEntropy_pmfSpectrumStrict {α : ℝ≥0∞} (htop : α ≠ ∞) (p : PMF X) :
    spectrumEntropy α (pmfSpectrumStrict p) = pmfRenyiEntropyBits α p := by
  by_cases h1 : α = 1
  · subst h1
    rw [spectrumEntropy_one]
    exact lintegral_Ioi_pmfSpectrumStrict_one p
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  have hsupp_one : (∑' x : p.support, p x.val) = 1 := by
    rw [tsum_subtype p.support p]
    change ∑' x : X, (Function.support p).indicator p x = 1
    rw [Set.indicator_support, p.tsum_coe]
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · have hα_lt : α < 1 := by
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hr_lt
    rw [spectrumEntropy_lt_one hα_lt, lintegral_Ioi_pmfSpectrumStrict_mul_rpow p hr1]
    have hc_pos : 0 < (1 - α.toReal) * Real.log 2 := mul_pos (sub_pos.mpr hr_lt) log_two_pos
    have hmul_sum : ENNReal.ofReal ((1 - α.toReal) * Real.log 2) *
        (∑' x : p.support, p x.val *
          ENNReal.ofReal (((p x.val).toReal ^ (α.toReal - 1) - 1) /
            ((1 - α.toReal) * Real.log 2))) =
        ∑' x : p.support, (p x.val ^ α.toReal - p x.val) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      have hx_ne : p x.val ≠ 0 := (p.mem_support_iff x.val).mp x.property
      have hx_pos : 0 < (p x.val).toReal := ENNReal.toReal_pos hx_ne (p.apply_ne_top x.val)
      have hmul_c : ENNReal.ofReal ((1 - α.toReal) * Real.log 2) *
          (p x.val * ENNReal.ofReal (((p x.val).toReal ^ (α.toReal - 1) - 1) /
            ((1 - α.toReal) * Real.log 2))) =
          p x.val * ENNReal.ofReal ((p x.val).toReal ^ (α.toReal - 1) - 1) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
      have hid : (p x.val).toReal * ((p x.val).toReal ^ (α.toReal - 1) - 1) =
          (p x.val).toReal ^ α.toReal - (p x.val).toReal := by
        conv_rhs => rw [show α.toReal = 1 + (α.toReal - 1) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]; ring
      have hp_eq : p x.val = ENNReal.ofReal (p x.val).toReal :=
        (ENNReal.ofReal_toReal (p.apply_ne_top x.val)).symm
      rw [hmul_c]
      nth_rw 1 [hp_eq]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hid,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← hp_eq]
    have hadd_one : 1 + ∑' x : p.support, (p x.val ^ α.toReal - p x.val) =
        ∑' x : p.support, p x.val ^ α.toReal := by
      conv_lhs => rw [← hsupp_one]
      rw [← tsum_add]
      refine tsum_congr fun x ↦ ?_
      have hp_le_rpow : p x.val ≤ p x.val ^ α.toReal := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x.val) hr_lt.le
      exact add_tsub_cancel_of_le hp_le_rpow
    rw [hmul_sum, hadd_one]
    by_cases h0 : α = 0
    · subst h0
      simp only [ENNReal.toReal_zero, sub_zero, one_mul, ENNReal.rpow_zero]
      rw [ENNReal.tsum_set_one, pmfRenyiEntropyBits_zero, pmfHartleyEntropy_def]
    · have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
      have htsum_eq : (∑' x : p.support, p x.val ^ α.toReal) = ∑' x : X, p x ^ α.toReal :=
        (tsum_eq_tsum_support p (fun x ↦ p x ^ α.toReal) fun x hx ↦ by
          rw [(p.apply_eq_zero_iff x).mpr hx, ENNReal.zero_rpow_of_pos hr0]).symm
      rw [htsum_eq, pmfRenyiEntropyBits_of_ne h0 h1 htop,
        EReal.toENNReal_mul (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hr_lt).le)),
        EReal.real_coe_toENNReal, ← mul_assoc, ← ENNReal.ofReal_mul inv_log_two_pos.le]
      congr 2; rw [mul_inv, mul_comm]
  · have hα_gt : 1 < α := by
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hr_gt
    have h0 : α ≠ 0 := (zero_lt_one.trans hα_gt).ne'
    have hr0 : 0 < α.toReal := zero_lt_one.trans hr_gt
    rw [spectrumEntropy_one_lt hα_gt htop, lintegral_Ioi_pmfSpectrumStrict_mul_rpow p hr1]
    have hc_pos : 0 < (α.toReal - 1) * Real.log 2 := mul_pos (sub_pos.mpr hr_gt) log_two_pos
    have hmul_sum : ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
        (∑' x : p.support, p x.val *
          ENNReal.ofReal (((p x.val).toReal ^ (α.toReal - 1) - 1) /
            ((1 - α.toReal) * Real.log 2))) =
        ∑' x : p.support, (p x.val - p x.val ^ α.toReal) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      have hx_ne : p x.val ≠ 0 := (p.mem_support_iff x.val).mp x.property
      have hx_pos : 0 < (p x.val).toReal := ENNReal.toReal_pos hx_ne (p.apply_ne_top x.val)
      have hdiv_eq : ((p x.val).toReal ^ (α.toReal - 1) - 1) / ((1 - α.toReal) * Real.log 2) =
          (1 - (p x.val).toReal ^ (α.toReal - 1)) / ((α.toReal - 1) * Real.log 2) := by
        rw [show (1 - α.toReal) * Real.log 2 = -((α.toReal - 1) * Real.log 2) by ring,
          div_neg, ← neg_div, neg_sub]
      have hmul_c : ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
          (p x.val * ENNReal.ofReal ((1 - (p x.val).toReal ^ (α.toReal - 1)) /
            ((α.toReal - 1) * Real.log 2))) =
          p x.val * ENNReal.ofReal (1 - (p x.val).toReal ^ (α.toReal - 1)) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
      have hid : (p x.val).toReal * (1 - (p x.val).toReal ^ (α.toReal - 1)) =
          (p x.val).toReal - (p x.val).toReal ^ α.toReal := by
        conv_rhs => rw [show α.toReal = 1 + (α.toReal - 1) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]; ring
      have hp_eq : p x.val = ENNReal.ofReal (p x.val).toReal :=
        (ENNReal.ofReal_toReal (p.apply_ne_top x.val)).symm
      rw [hdiv_eq, hmul_c]
      nth_rw 1 [hp_eq]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hid,
        ENNReal.ofReal_sub _ (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le, ← hp_eq]
    have hadd_sum : (∑' x : p.support, (p x.val - p x.val ^ α.toReal)) +
        ∑' x : p.support, p x.val ^ α.toReal = 1 := by
      rw [← tsum_add]
      refine (tsum_congr fun x ↦ ?_).trans hsupp_one
      have hrpow_le_p : p x.val ^ α.toReal ≤ p x.val := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x.val) hr_gt.le
      exact tsub_add_cancel_of_le hrpow_le_p
    have hdiff_ne_top : (∑' x : p.support, (p x.val - p x.val ^ α.toReal)) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (tsum_le_tsum fun _ ↦ tsub_le_self)
        (hsupp_one ▸ ENNReal.one_lt_top))
    have hsub_eq : 1 - ENNReal.ofReal ((α.toReal - 1) * Real.log 2) *
        (∑' x : p.support, p x.val *
          ENNReal.ofReal (((p x.val).toReal ^ (α.toReal - 1) - 1) /
            ((1 - α.toReal) * Real.log 2))) =
        ∑' x : X, p x ^ α.toReal := by
      rw [hmul_sum, tsum_eq_tsum_support p (fun x ↦ p x ^ α.toReal) fun x hx ↦ by
        rw [(p.apply_eq_zero_iff x).mpr hx, ENNReal.zero_rpow_of_pos hr0]]
      exact ENNReal.sub_eq_of_eq_add hdiff_ne_top
        (add_comm (∑' x : p.support, (p x.val - p x.val ^ α.toReal))
          (∑' x : p.support, p x.val ^ α.toReal) ▸ hadd_sum).symm
    rw [hsub_eq, pmfRenyiEntropyBits_of_ne h0 h1 htop]
    have hneg_mul : (((1 - α.toReal)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' x, p x ^ α.toReal) =
        (((α.toReal - 1)⁻¹ : ℝ) : EReal) * (-ENNReal.log (∑' x, p x ^ α.toReal)) := by
      rw [show (1 - α.toReal)⁻¹ = -((α.toReal - 1)⁻¹) by
        rw [show 1 - α.toReal = -(α.toReal - 1) by ring, inv_neg],
        EReal.coe_neg, neg_mul, mul_neg]
    rw [hneg_mul,
      EReal.toENNReal_mul (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hr_gt).le)),
      EReal.real_coe_toENNReal, ← mul_assoc, ← ENNReal.ofReal_mul inv_log_two_pos.le]
    congr 2; rw [mul_inv, mul_comm]

/-- For orders $1 < \alpha < \infty$, the non-strict information spectrum `pmfSpectrumNonStrict p`
also recovers `pmfRenyiEntropyBits α p` under `spectrumEntropy`. -/
theorem spectrumEntropy_pmfSpectrumNonStrict {α : ℝ≥0∞} (h1 : 1 < α) (htop : α ≠ ∞)
    (p : PMF X) :
    spectrumEntropy α (pmfSpectrumNonStrict p) = pmfRenyiEntropyBits α p := by
  rw [spectrumEntropy_one_lt h1 htop, ← spectrumEntropy_pmfSpectrumStrict htop p,
    spectrumEntropy_one_lt h1 htop]
  have hint_eq : (∫⁻ t in Set.Ioi (0 : ℝ),
      pmfSpectrumNonStrict p t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t))) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        pmfSpectrumStrict p t * ENNReal.ofReal (2 ^ ((1 - α.toReal) * t)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [pmfSpectrumNonStrict_ae_eq_strict p] with t ht
    rw [ht]
  rw [hint_eq]

/-- Benchmark witness: the uniform distribution on `Bool` has base-2 Rényi entropy equal to $1$
bit for every order $\alpha \in [0, \infty]$. -/
theorem pmfRenyiEntropyBits_uniform_bool (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α (PMF.ofFintype (Function.const Bool 2⁻¹)
      (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)) = 1 := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropy_of_apply_eq_inv_card α (fun _ ↦ rfl),
    Fintype.card_bool, Nat.cast_ofNat, ← ENNReal.ofReal_mul inv_log_two_pos.le,
    inv_mul_cancel₀ log_two_pos.ne', ENNReal.ofReal_one]

/-- Benchmark witness: there exist `p : PMF Bool` and `t : ℝ` such that
$0 < G_p(t) < 1$. -/
theorem exists_pmfSpectrumStrict_strict_lt :
    ∃ (p : PMF Bool) (t : ℝ), 0 < pmfSpectrumStrict p t ∧ pmfSpectrumStrict p t < 1 := by
  let w : Bool → ℝ≥0∞ := fun b ↦ cond b (3 / 4) (1 / 4)
  have hw_sum : ∑ b : Bool, w b = 1 := by
    rw [Fintype.sum_bool]
    dsimp only [w, Bool.cond_true, Bool.cond_false]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let p : PMF Bool := PMF.ofFintype w hw_sum
  have hspec : pmfSpectrumStrict p 1 = 1 / 4 := by
    rw [pmfSpectrumStrict_eq_tsum_lt zero_le_one, tsum_fintype, Fintype.sum_bool]
    have hp_true : (p true).toReal = 3 / 4 := by simp [p, w]
    have hp_false : (p false).toReal = 1 / 4 := by simp [p, w]
    have hrpow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    rw [hp_true, hp_false, hrpow]
    split_ifs <;> simp_all [p, w] <;> norm_num at *
  refine ⟨p, 1, ?_, ?_⟩ <;> rw [hspec] <;> norm_num

end SpectrumEntropyFunctional

end PaperLib.InformationTheory

end
