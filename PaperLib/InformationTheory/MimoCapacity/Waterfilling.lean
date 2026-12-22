module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# MIMO Gaussian Waterfilling Capacity and Cardinality–Power Upper Bound

Waterfilling power allocation across parallel Gaussian subchannels, existence and uniqueness of
the waterlevel via the Intermediate Value Theorem and strict monotonicity above threshold,
Karush–Kuhn–Tucker global optimality of waterfilling, Hermitian Gram matrix spectral capacity for
complex MIMO channels $H \in \mathbb{C}^{N \times N}$, and the sharp branch-wise upper bound
$$C_{\mathrm{WF}}(H, \mathrm{snr}) \le \max_{1 \le \rho \le N} \rho \log_2\!\left(1 +
\frac{\mathrm{snr}}{\rho} \cdot \frac{N^2}{\rho}\right)$$
under the Frobenius trace constraint $\mathrm{Tr}(H H^*) \le N^2$, together with exact branch
attainability and full-degrees-of-freedom collapse to $N \log_2(1 + \mathrm{snr})$ in the
high-SNR regime $\mathrm{snr} \ge 4$.

## Main declarations

- Power allocation: `InformationTheory.waterfillPower`, `InformationTheory.waterfillPower_def`,
  `InformationTheory.waterfillPower_apply`, `InformationTheory.waterfillPower_nonneg`,
  `InformationTheory.waterfillPower_eq_zero_of_nonpos`,
  `InformationTheory.waterfillPower_of_nonpos_level`, `InformationTheory.waterfillPower_pos_iff`,
  `InformationTheory.monotone_waterfillPower`, `InformationTheory.continuous_waterfillPower`.
- Total power and waterlevel: `InformationTheory.waterfillTotalPower`,
  `InformationTheory.waterfillTotalPower_def`, `InformationTheory.waterfillTotalPower_apply`,
  `InformationTheory.waterfillTotalPower_nonneg`,
  `InformationTheory.waterfillTotalPower_of_nonpos`,
  `InformationTheory.continuous_waterfillTotalPower`,
  `InformationTheory.monotone_waterfillTotalPower`, `InformationTheory.existsUnique_waterfillLevel`,
  `InformationTheory.waterfillLevel`, `InformationTheory.waterfillLevel_def`,
  `InformationTheory.waterfillLevel_of_nonpos`,
  `InformationTheory.waterfillLevel_eq_zero_of_nonpos_gains`,
  `InformationTheory.waterfillLevel_nonneg`, `InformationTheory.waterfillLevel_pos`,
  `InformationTheory.waterfillTotalPower_waterfillLevel`,
  `InformationTheory.waterfillLevel_unique`.
- Capacity and Gram spectrum: `InformationTheory.waterfillCapacity`,
  `InformationTheory.waterfillCapacity_def`, `InformationTheory.waterfillCapacity_of_nonpos`,
  `InformationTheory.waterfillCapacity_nonneg`, `InformationTheory.gramEigenvalues`,
  `InformationTheory.gramEigenvalues_def`, `InformationTheory.gramEigenvalues_apply`,
  `InformationTheory.mimoWaterfillCapacity`, `InformationTheory.mimoWaterfillCapacity_def`,
  `InformationTheory.mimoWaterfillCapacity_of_nonpos`,
  `InformationTheory.mimoWaterfillCapacity_nonneg`, `InformationTheory.gramEigenvalues_nonneg`,
  `InformationTheory.sum_gramEigenvalues_eq_trace`,
  `InformationTheory.gramEigenvalues_eq_const_of_mul_conjTranspose_eq_smul`,
  `InformationTheory.sum_logb_le_waterfillCapacity`.
- Cardinality–power bound and high-SNR regime: `InformationTheory.mimoCapacityBranch`,
  `InformationTheory.mimoCapacityBranch_def`, `InformationTheory.mimoCapacityBranch_zero_snr`,
  `InformationTheory.mimoCapacityUpperBound`, `InformationTheory.mimoCapacityUpperBound_def`,
  `InformationTheory.mimoCapacityUpperBound_zero`,
  `InformationTheory.mimoCapacityUpperBound_zero_snr`,
  `InformationTheory.sum_log_one_add_sq_le_branch`,
  `InformationTheory.waterfillCapacity_le_upperBound`,
  `InformationTheory.mimoWaterfillCapacity_le_upperBound`,
  `InformationTheory.exists_gains_waterfillCapacity_eq_branch`,
  `InformationTheory.mimoCapacityUpperBound_eq_of_two_mul_div_le_log`,
  `InformationTheory.mimoCapacityUpperBound_eq_of_high_snr`.

## References

- I. E. Telatar, *Capacity of multi-antenna Gaussian channels*, European Transactions on
  Telecommunications 10 (1999), no. 6, 585–595.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Chapter 9.
- A. Lozano, A. M. Tulino, and S. Verdú, *High-SNR power offset in multiantenna communication*,
  IEEE Transactions on Information Theory 51 (2005), no. 12, 4134–4151.
* Andrea Pizzo, Angel Lozano, Sundeep Rangan, Thomas Marzetta, *Line-of-Sight MIMO via
  Reflection From a Smooth Surface*, arXiv:2205.01213 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace InformationTheory

/-! ### Section 1: Waterfilling Power Allocation and the Waterlevel Equation -/

section WaterfillingLevel

/-- Single-mode waterfilling power allocation `max (ν - lam⁻¹) 0` for positive channel gain
`lam > 0`, and `0` when `lam ≤ 0`. -/
def waterfillPower (ν lam : ℝ) : ℝ := if 0 < lam then max (ν - lam⁻¹) 0 else 0

/-- Definitional unfolding of `waterfillPower`. -/
lemma waterfillPower_def (ν lam : ℝ) :
    waterfillPower ν lam = if 0 < lam then max (ν - lam⁻¹) 0 else 0 := rfl

/-- Pointwise evaluation of `waterfillPower`. -/
@[simp, grind =] theorem waterfillPower_apply (ν lam : ℝ) :
    waterfillPower ν lam = if 0 < lam then max (ν - lam⁻¹) 0 else 0 := rfl

/-- Waterfilling power allocation is always nonnegative. -/
theorem waterfillPower_nonneg (ν lam : ℝ) : 0 ≤ waterfillPower ν lam := by
  rw [waterfillPower_def]; split_ifs <;> simp

/-- Waterfilling power allocation vanishes on nonpositive channel gains `lam ≤ 0`. -/
theorem waterfillPower_eq_zero_of_nonpos {ν lam : ℝ} (hlam : lam ≤ 0) :
    waterfillPower ν lam = 0 := by
  rw [waterfillPower_def]; split_ifs with hpos
  · exact False.elim (not_lt_of_ge hlam hpos)
  · rfl

/-- Waterfilling power allocation vanishes at waterlevel `ν ≤ 0`. -/
theorem waterfillPower_of_nonpos_level {ν : ℝ} (hν : ν ≤ 0) (lam : ℝ) :
    waterfillPower ν lam = 0 := by
  rw [waterfillPower_def]; split_ifs with hlam
  · exact max_eq_right (sub_nonpos.mpr (hν.trans (inv_pos.mpr hlam).le))
  · rfl

/-- Strict positivity of `waterfillPower ν lam` holds iff `0 < lam` and `lam⁻¹ < ν`. -/
theorem waterfillPower_pos_iff {ν lam : ℝ} :
    0 < waterfillPower ν lam ↔ 0 < lam ∧ lam⁻¹ < ν := by
  rw [waterfillPower_def]; split_ifs with hlam <;> simp [hlam, sub_pos]

/-- For fixed channel gain `lam`, `ν ↦ waterfillPower ν lam` is monotone. -/
theorem monotone_waterfillPower (lam : ℝ) : Monotone (fun ν ↦ waterfillPower ν lam) := by
  intro ν₁ ν₂ hν; dsimp only; rw [waterfillPower_def, waterfillPower_def]; split_ifs
  · exact max_le_max_right 0 (sub_le_sub_right hν lam⁻¹)
  · exact le_rfl

/-- For fixed channel gain `lam`, `ν ↦ waterfillPower ν lam` is continuous. -/
theorem continuous_waterfillPower (lam : ℝ) : Continuous (fun ν ↦ waterfillPower ν lam) := by
  by_cases hlam : 0 < lam
  · simp only [waterfillPower_apply, hlam, ↓reduceIte]; fun_prop
  · simp only [waterfillPower_apply, hlam, ↓reduceIte]; exact continuous_const

/-- Total allocated power `∑ i, waterfillPower ν (g i)` across `N` parallel subchannels at
waterlevel `ν`. -/
def waterfillTotalPower {N : ℕ} (g : Fin N → ℝ) (ν : ℝ) : ℝ := ∑ i : Fin N, waterfillPower ν (g i)

/-- Definitional unfolding of `waterfillTotalPower`. -/
lemma waterfillTotalPower_def {N : ℕ} (g : Fin N → ℝ) (ν : ℝ) :
    waterfillTotalPower g ν = ∑ i : Fin N, waterfillPower ν (g i) := rfl

/-- Pointwise evaluation of `waterfillTotalPower`. -/
@[simp, grind =] theorem waterfillTotalPower_apply {N : ℕ} (g : Fin N → ℝ) (ν : ℝ) :
    waterfillTotalPower g ν = ∑ i : Fin N, waterfillPower ν (g i) := rfl

/-- Total waterfilling power is nonnegative for every waterlevel `ν`. -/
theorem waterfillTotalPower_nonneg {N : ℕ} (g : Fin N → ℝ) (ν : ℝ) :
    0 ≤ waterfillTotalPower g ν :=
  Finset.sum_nonneg fun i _ ↦ waterfillPower_nonneg ν (g i)

/-- Total waterfilling power vanishes at waterlevel `ν ≤ 0`. -/
theorem waterfillTotalPower_of_nonpos {N : ℕ} (g : Fin N → ℝ) {ν : ℝ}
    (hν : ν ≤ 0) : waterfillTotalPower g ν = 0 := by
  rw [waterfillTotalPower_def]
  exact Finset.sum_eq_zero fun i _ ↦ waterfillPower_of_nonpos_level hν (g i)

/-- Total waterfilling power depends continuously on the waterlevel `ν`. -/
theorem continuous_waterfillTotalPower {N : ℕ} (g : Fin N → ℝ) :
    Continuous (fun ν ↦ waterfillTotalPower g ν) := by
  simp_rw [waterfillTotalPower_apply]
  have hterm : ∀ i : Fin N, Continuous (fun ν ↦ waterfillPower ν (g i)) :=
    fun i ↦ continuous_waterfillPower (g i)
  fun_prop

/-- Total waterfilling power is monotone in the waterlevel `ν`. -/
theorem monotone_waterfillTotalPower {N : ℕ} (g : Fin N → ℝ) :
    Monotone (fun ν ↦ waterfillTotalPower g ν) := by
  intro ν₁ ν₂ hν; dsimp only; rw [waterfillTotalPower_def, waterfillTotalPower_def]
  exact Finset.sum_le_sum fun i _ ↦ monotone_waterfillPower (g i) hν

private lemma exists_pos_power_of_totalPower_pos {N : ℕ} {g : Fin N → ℝ} {ν : ℝ}
    (h : 0 < waterfillTotalPower g ν) : ∃ i : Fin N, 0 < waterfillPower ν (g i) := by
  by_contra hnone; push Not at hnone
  exact not_lt_of_ge (Finset.sum_nonpos fun i _ ↦ hnone i) h

private lemma waterfillTotalPower_strictMono_of_pos {N : ℕ} (g : Fin N → ℝ)
    {ν₁ ν₂ : ℝ} (hpos : 0 < waterfillTotalPower g ν₁) (hν : ν₁ < ν₂) :
    waterfillTotalPower g ν₁ < waterfillTotalPower g ν₂ := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_power_of_totalPower_pos hpos
  obtain ⟨hg₀, hinv₀⟩ := waterfillPower_pos_iff.mp hi₀
  have hlt : waterfillPower ν₁ (g i₀) < waterfillPower ν₂ (g i₀) := by
    simp only [waterfillPower_def, hg₀, ↓reduceIte,
      max_eq_left (sub_pos.mpr hinv₀).le, max_eq_left (sub_pos.mpr (hinv₀.trans hν)).le]
    exact sub_lt_sub_right hν (g i₀)⁻¹
  rw [waterfillTotalPower_def, waterfillTotalPower_def]
  exact Finset.sum_lt_sum (fun i _ ↦ monotone_waterfillPower (g i) hν.le)
    ⟨i₀, Finset.mem_univ i₀, hlt⟩

/-- Existence and uniqueness of the waterfilling level `ν` solving `waterfillTotalPower g ν = snr`
whenever `snr > 0` and at least one channel gain `g i` is strictly positive. -/
theorem existsUnique_waterfillLevel {N : ℕ} (g : Fin N → ℝ) (hg : ∃ i, 0 < g i)
    {snr : ℝ} (hsnr : 0 < snr) : ∃! ν : ℝ, waterfillTotalPower g ν = snr := by
  obtain ⟨i₀, hi₀⟩ := hg
  let b : ℝ := snr + (g i₀)⁻¹
  have hb_nonneg : 0 ≤ b := add_nonneg hsnr.le (inv_pos.mpr hi₀).le
  have hlow : waterfillTotalPower g 0 ≤ snr :=
    (waterfillTotalPower_of_nonpos g le_rfl).le.trans hsnr.le
  have hhigh : snr ≤ waterfillTotalPower g b := by
    have hterm : snr ≤ waterfillPower b (g i₀) := by
      simp only [waterfillPower_def, hi₀, ↓reduceIte, b, add_sub_cancel_right]
      exact le_max_left snr 0
    rw [waterfillTotalPower_def]
    exact hterm.trans (Finset.single_le_sum (fun i _ ↦ waterfillPower_nonneg b (g i))
      (Finset.mem_univ i₀))
  obtain ⟨ν, _, hν⟩ := intermediate_value_Icc hb_nonneg
    (continuous_waterfillTotalPower g).continuousOn ⟨hlow, hhigh⟩
  dsimp only at hν
  refine ⟨ν, hν, fun ν' hν' ↦ ?_⟩
  rcases lt_trichotomy ν' ν with hlt | rfl | hgt
  · exact False.elim (ne_of_lt (waterfillTotalPower_strictMono_of_pos g (hν'.symm ▸ hsnr) hlt)
      (hν'.trans hν.symm))
  · rfl
  · exact False.elim (ne_of_lt (waterfillTotalPower_strictMono_of_pos g (hν.symm ▸ hsnr) hgt)
      (hν.trans hν'.symm))

/-- Canonical waterfilling level `ν` solving `waterfillTotalPower g ν = snr` when `0 < snr` and
some `g i > 0`, and `0` otherwise. -/
def waterfillLevel {N : ℕ} (g : Fin N → ℝ) (snr : ℝ) : ℝ :=
  if h : 0 < snr ∧ ∃ i, 0 < g i then (existsUnique_waterfillLevel g h.2 h.1).choose else 0

/-- Definitional unfolding of `waterfillLevel`. -/
lemma waterfillLevel_def {N : ℕ} (g : Fin N → ℝ) (snr : ℝ) :
    waterfillLevel g snr =
      if h : 0 < snr ∧ ∃ i, 0 < g i then
        (existsUnique_waterfillLevel g h.2 h.1).choose
      else 0 := rfl

/-- Waterfilling level vanishes when `snr ≤ 0`. -/
@[simp, grind =] theorem waterfillLevel_of_nonpos {N : ℕ} (g : Fin N → ℝ) {snr : ℝ}
    (hsnr : snr ≤ 0) : waterfillLevel g snr = 0 := by
  rw [waterfillLevel_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge hsnr h.1)
  · rfl

/-- Waterfilling level vanishes when no channel gain is strictly positive. -/
theorem waterfillLevel_eq_zero_of_nonpos_gains {N : ℕ} {g : Fin N → ℝ}
    (hg : ∀ i, g i ≤ 0) (snr : ℝ) : waterfillLevel g snr = 0 := by
  rw [waterfillLevel_def]; split_ifs with h
  · obtain ⟨_, i, hi⟩ := h; exact False.elim (not_lt_of_ge (hg i) hi)
  · rfl

/-- Total waterfilling power at `waterfillLevel g snr` equals `snr` whenever `snr > 0` and some
channel gain `g i` is strictly positive. -/
theorem waterfillTotalPower_waterfillLevel {N : ℕ} (g : Fin N → ℝ) {snr : ℝ}
    (hg : ∃ i, 0 < g i) (hsnr : 0 < snr) :
    waterfillTotalPower g (waterfillLevel g snr) = snr := by
  have hspec := (existsUnique_waterfillLevel g hg hsnr).choose_spec.1
  rw [waterfillLevel_def]; split_ifs with h
  · exact hspec
  · exact False.elim (h ⟨hsnr, hg⟩)

/-- Uniqueness characterization of `waterfillLevel`: any `ν` achieving total power `snr > 0`
equals `waterfillLevel g snr`. -/
theorem waterfillLevel_unique {N : ℕ} (g : Fin N → ℝ) {snr ν : ℝ}
    (hsnr : 0 < snr) (hν : waterfillTotalPower g ν = snr) :
    waterfillLevel g snr = ν := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_power_of_totalPower_pos (hν.symm ▸ hsnr)
  obtain ⟨hg₀, _⟩ := waterfillPower_pos_iff.mp hi₀
  have hg : ∃ i, 0 < g i := ⟨i₀, hg₀⟩
  rw [waterfillLevel_def]; split_ifs with h
  · exact ((existsUnique_waterfillLevel g hg hsnr).unique
      (existsUnique_waterfillLevel g hg hsnr).choose_spec.1 hν)
  · exact False.elim (h ⟨hsnr, hg⟩)

/-- When `snr > 0` and some channel gain `g i` is strictly positive, `0 < waterfillLevel g snr`. -/
theorem waterfillLevel_pos {N : ℕ} (g : Fin N → ℝ) {snr : ℝ}
    (hg : ∃ i, 0 < g i) (hsnr : 0 < snr) : 0 < waterfillLevel g snr := by
  obtain ⟨i₀, hi₀⟩ :=
    exists_pos_power_of_totalPower_pos ((waterfillTotalPower_waterfillLevel g hg hsnr).symm ▸ hsnr)
  obtain ⟨hg₀, hinv₀⟩ := waterfillPower_pos_iff.mp hi₀
  exact (inv_pos.mpr hg₀).trans hinv₀

/-- Waterfilling level is always nonnegative. -/
theorem waterfillLevel_nonneg {N : ℕ} (g : Fin N → ℝ) (snr : ℝ) :
    0 ≤ waterfillLevel g snr := by
  by_cases h : 0 < snr ∧ ∃ i, 0 < g i
  · exact (waterfillLevel_pos g h.2 h.1).le
  · rw [waterfillLevel_def]; split_ifs; rfl

end WaterfillingLevel

/-! ### Section 2: Waterfilling Capacity, Hermitian Gram Spectrum, and KKT Optimality -/

section WaterfillingCapacity

/-- Waterfilling Shannon capacity `∑ i, log₂(1 + waterfillPower (waterfillLevel g snr) (g i) * g i)`
in bits per channel use across parallel subchannels with power gains `g`. -/
def waterfillCapacity {N : ℕ} (g : Fin N → ℝ) (snr : ℝ) : ℝ :=
  ∑ i : Fin N, Real.logb 2 (1 + waterfillPower (waterfillLevel g snr) (g i) * g i)

/-- Definitional unfolding of `waterfillCapacity`. -/
lemma waterfillCapacity_def {N : ℕ} (g : Fin N → ℝ) (snr : ℝ) :
    waterfillCapacity g snr =
      ∑ i : Fin N, Real.logb 2 (1 + waterfillPower (waterfillLevel g snr) (g i) * g i) := rfl

/-- Waterfilling capacity vanishes at `snr ≤ 0`. -/
@[simp, grind =] theorem waterfillCapacity_of_nonpos {N : ℕ} (g : Fin N → ℝ) {snr : ℝ}
    (hsnr : snr ≤ 0) : waterfillCapacity g snr = 0 := by
  rw [waterfillCapacity_def, waterfillLevel_of_nonpos g hsnr]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [waterfillPower_of_nonpos_level le_rfl, zero_mul, add_zero, Real.logb_one]

/-- Waterfilling capacity is nonnegative when all subchannel gains are nonnegative. -/
theorem waterfillCapacity_nonneg {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (snr : ℝ) :
    0 ≤ waterfillCapacity g snr := by
  rw [waterfillCapacity_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.logb_nonneg one_lt_two
    (le_add_of_nonneg_right (mul_nonneg (waterfillPower_nonneg _ _) (hg i)))

/-- Eigenvalues of the Hermitian Gram matrix `H * Hᴴ` of a complex `N × N` MIMO channel matrix
`H`. -/
def gramEigenvalues {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℝ :=
  (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian.eigenvalues

/-- Definitional unfolding of `gramEigenvalues`. -/
lemma gramEigenvalues_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    gramEigenvalues H =
      (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian.eigenvalues := rfl

/-- Pointwise evaluation of `gramEigenvalues`. -/
@[simp, grind =] theorem gramEigenvalues_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (i : Fin N) :
    gramEigenvalues H i =
      (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian.eigenvalues i := rfl

/-- MIMO Gaussian channel waterfilling capacity `waterfillCapacity (gramEigenvalues H) snr` for an
`N × N` complex channel matrix `H`. -/
def mimoWaterfillCapacity {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (snr : ℝ) : ℝ :=
  waterfillCapacity (gramEigenvalues H) snr

/-- Definitional unfolding of `mimoWaterfillCapacity`. -/
lemma mimoWaterfillCapacity_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (snr : ℝ) :
    mimoWaterfillCapacity H snr = waterfillCapacity (gramEigenvalues H) snr := rfl

/-- MIMO Gaussian waterfilling capacity vanishes at `snr ≤ 0`. -/
@[simp, grind =] theorem mimoWaterfillCapacity_of_nonpos {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    {snr : ℝ} (hsnr : snr ≤ 0) : mimoWaterfillCapacity H snr = 0 := by
  rw [mimoWaterfillCapacity_def, waterfillCapacity_of_nonpos _ hsnr]

/-- All Gram eigenvalues of `H * Hᴴ` are nonnegative. -/
theorem gramEigenvalues_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    0 ≤ gramEigenvalues H i :=
  (Matrix.posSemidef_self_mul_conjTranspose H).eigenvalues_nonneg i

/-- MIMO Gaussian waterfilling capacity is always nonnegative. -/
theorem mimoWaterfillCapacity_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (snr : ℝ) :
    0 ≤ mimoWaterfillCapacity H snr := by
  rw [mimoWaterfillCapacity_def]
  exact waterfillCapacity_nonneg (gramEigenvalues_nonneg H) snr

/-- The sum of the Gram eigenvalues equals the real trace `(H * Hᴴ).trace.re`. -/
theorem sum_gramEigenvalues_eq_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, gramEigenvalues H i = (H * Hᴴ).trace.re := by
  have htr :=
    (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian.trace_eq_sum_eigenvalues
  simpa [gramEigenvalues_def] using (congrArg Complex.re htr).symm

/-- If `H * Hᴴ = (c : ℂ) • 1` with `0 ≤ c`, then every Gram eigenvalue of `H` equals `c`. -/
theorem gramEigenvalues_eq_const_of_mul_conjTranspose_eq_smul {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (_hc : 0 ≤ c)
    (hH : H * Hᴴ = (c : ℂ) • 1) (i : Fin N) :
    gramEigenvalues H i = c := by
  let hHerm := (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian
  rw [gramEigenvalues_apply, hHerm.eigenvalues_eq i]
  have hmul : (H * Hᴴ) *ᵥ ⇑(hHerm.eigenvectorBasis i) =
      (c : ℂ) • ⇑(hHerm.eigenvectorBasis i) := by
    conv_lhs => arg 1; rw [hH]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hHerm.eigenvectorBasis.orthonormal.1 i]
  simp

private lemma log_one_add_mul_le_kkt {ν lam p : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    Real.log (1 + p * lam) - Real.log (1 + waterfillPower ν lam * lam) ≤
      ν⁻¹ * (p - waterfillPower ν lam) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [waterfillPower_eq_zero_of_nonpos le_rfl]
    simp only [mul_zero, add_zero, Real.log_one, sub_self, sub_zero]
    exact mul_nonneg (inv_pos.mpr hν).le hp
  · set pStar := waterfillPower ν lam
    have hpStar : 0 ≤ pStar := waterfillPower_nonneg ν lam
    have ha_pos : 0 < 1 + pStar * lam := by positivity
    have hb_pos : 0 < 1 + p * lam := by positivity
    have hlog_le : Real.log (1 + p * lam) - Real.log (1 + pStar * lam) ≤
        (p - pStar) * lam / (1 + pStar * lam) := by
      rw [← Real.log_div hb_pos.ne' ha_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)).trans_eq ?_
      field_simp; ring
    refine hlog_le.trans ?_
    by_cases hact : lam⁻¹ ≤ ν
    · have hpStar_eq : pStar = ν - lam⁻¹ := by
        simp only [pStar, waterfillPower_def, hlam_pos, ↓reduceIte,
          max_eq_left (sub_nonneg.mpr hact)]
      have hdenom : 1 + pStar * lam = ν * lam := by rw [hpStar_eq]; field_simp; ring
      rw [hdenom]
      exact (show (p - pStar) * lam / (ν * lam) = ν⁻¹ * (p - pStar) by field_simp).le
    · push Not at hact
      have hpStar_eq : pStar = 0 := by
        simp only [pStar, waterfillPower_def, hlam_pos, ↓reduceIte,
          max_eq_right (sub_nonpos.mpr hact.le)]
      rw [hpStar_eq, zero_mul, add_zero, div_one, sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right ((lt_inv_comm₀ hν hlam_pos).mp hact).le hp

/-- Global KKT optimality of waterfilling: for nonnegative channel gains `g`, power budget
`0 ≤ snr`, and any nonnegative power allocation `p` with `∑ i, p i ≤ snr`, the achieved rate
`∑ i, log₂(1 + p i * g i)` never exceeds `waterfillCapacity g snr`. -/
theorem sum_logb_le_waterfillCapacity {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i)
    {snr : ℝ} (hsnr : 0 ≤ snr) {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin N, p i ≤ snr) :
    ∑ i : Fin N, Real.logb 2 (1 + p i * g i) ≤ waterfillCapacity g snr := by
  by_cases hcase : 0 < snr ∧ ∃ i, 0 < g i
  · obtain ⟨hsnr_pos, hg_pos⟩ := hcase
    set ν := waterfillLevel g snr
    have hν_pos : 0 < ν := waterfillLevel_pos g hg_pos hsnr_pos
    have htot : ∑ i : Fin N, waterfillPower ν (g i) = snr :=
      waterfillTotalPower_waterfillLevel g hg_pos hsnr_pos
    have hlog_sum : ∑ i : Fin N, Real.log (1 + p i * g i) ≤
        ∑ i : Fin N, Real.log (1 + waterfillPower ν (g i) * g i) := by
      have hdiff : ∑ i : Fin N,
          (Real.log (1 + p i * g i) - Real.log (1 + waterfillPower ν (g i) * g i)) ≤ 0 := by
        calc ∑ i : Fin N,
              (Real.log (1 + p i * g i) - Real.log (1 + waterfillPower ν (g i) * g i))
            ≤ ∑ i : Fin N, ν⁻¹ * (p i - waterfillPower ν (g i)) :=
              Finset.sum_le_sum fun i _ ↦ log_one_add_mul_le_kkt hν_pos (hg i) (hp i)
          _ = ν⁻¹ * (∑ i : Fin N, p i - ∑ i : Fin N, waterfillPower ν (g i)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hν_pos).le
              (sub_nonpos.mpr (hsum.trans_eq htot.symm))
      have hsub := Finset.sum_sub_distrib (s := Finset.univ)
        (fun i : Fin N ↦ Real.log (1 + p i * g i))
        (fun i : Fin N ↦ Real.log (1 + waterfillPower ν (g i) * g i))
      linarith
    rw [waterfillCapacity_def]
    simp_rw [Real.logb, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hlog_sum (Real.log_pos one_lt_two).le
  · have hzero : ∀ i : Fin N, p i * g i = 0 := by
      intro i
      by_cases hsnr0 : snr = 0
      · have hsum0 : ∑ j : Fin N, p j = 0 :=
          le_antisymm (hsum.trans_eq hsnr0) (Finset.sum_nonneg fun j _ ↦ hp j)
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp j).mp hsum0 i (Finset.mem_univ i),
          zero_mul]
      · have hsnr_pos : 0 < snr := lt_of_le_of_ne hsnr (Ne.symm hsnr0)
        rw [le_antisymm (le_of_not_gt fun hgt ↦ hcase ⟨hsnr_pos, ⟨i, hgt⟩⟩) (hg i), mul_zero]
    have hle : ∑ i : Fin N, Real.logb 2 (1 + p i * g i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, add_zero, Real.logb_one]
    rw [hle]
    exact waterfillCapacity_nonneg hg snr

end WaterfillingCapacity

/-! ### Section 3: Sharp Cardinality–Power Upper Bound and High-SNR Regime -/

section CardinalityUpperBound

/-- Branch upper bound `ρ * log₂(1 + (snr / ρ) * (N² / ρ))` corresponding to `ρ` active equal
eigenmodes sharing total power `snr` and total channel gain `N²`. -/
def mimoCapacityBranch (N ρ : ℕ) (snr : ℝ) : ℝ :=
  (ρ : ℝ) * Real.logb 2 (1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)))

/-- Definitional unfolding of `mimoCapacityBranch`. -/
lemma mimoCapacityBranch_def (N ρ : ℕ) (snr : ℝ) :
    mimoCapacityBranch N ρ snr =
      (ρ : ℝ) * Real.logb 2 (1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ))) := rfl

/-- Branch capacity vanishes at `snr = 0`. -/
@[simp, grind =] theorem mimoCapacityBranch_zero_snr (N ρ : ℕ) :
    mimoCapacityBranch N ρ 0 = 0 := by
  simp [mimoCapacityBranch_def]

/-- Sharp cardinality–power MIMO capacity upper bound
`max_{1 ≤ ρ ≤ N} ρ * log₂(1 + (snr / ρ) * (N² / ρ))` for `N ≥ 1`, and `0` for `N = 0`. -/
def mimoCapacityUpperBound (N : ℕ) (snr : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun ρ ↦ mimoCapacityBranch N ρ snr)
  else 0

/-- Definitional unfolding of `mimoCapacityUpperBound`. -/
lemma mimoCapacityUpperBound_def (N : ℕ) (snr : ℝ) :
    mimoCapacityUpperBound N snr =
      if hN : 1 ≤ N then
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
          (fun ρ ↦ mimoCapacityBranch N ρ snr)
      else 0 := rfl

/-- The MIMO capacity upper bound vanishes at `N = 0`. -/
@[simp, grind =] theorem mimoCapacityUpperBound_zero (snr : ℝ) :
    mimoCapacityUpperBound 0 snr = 0 := by
  rw [mimoCapacityUpperBound_def]; split_ifs with h
  · exact False.elim (by omega)
  · rfl

/-- The MIMO capacity upper bound vanishes at `snr = 0`. -/
@[simp, grind =] theorem mimoCapacityUpperBound_zero_snr (N : ℕ) :
    mimoCapacityUpperBound N 0 = 0 := by
  rw [mimoCapacityUpperBound_def]; split_ifs with hN
  · refine le_antisymm (Finset.sup'_le _ _ fun ρ _ ↦ by simp) ?_
    exact le_trans (by simp)
      (Finset.le_sup' (fun ρ ↦ mimoCapacityBranch N ρ 0) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  · rfl

private lemma mul_one_add_sq_eq (a b : ℝ) :
    (1 + a ^ 2) * (1 + b ^ 2) = (a * b - 1) ^ 2 + (a + b) ^ 2 := by ring

private lemma two_point_log_one_add_sq_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = a + b ∧
      Real.log (1 + a ^ 2) + Real.log (1 + b ^ 2) <
        Real.log (1 + u ^ 2) + Real.log (1 + v ^ 2) := by
  have ha1 : 0 < 1 + a ^ 2 := by positivity
  have hb1 : 0 < 1 + b ^ 2 := by positivity
  have hprod_lt : 4 * (a * b) < (a + b) ^ 2 := by
    have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    linarith
  have hab_pos : 0 < a * b := mul_pos ha hb
  by_cases hs : (a + b) ^ 2 ≤ 8
  · refine ⟨a + b, 0, (add_pos ha hb).le, le_rfl, add_zero _, ?_⟩
    have hu1 : 0 < 1 + (a + b) ^ 2 := by positivity
    have hv1 : 0 < 1 + (0 : ℝ) ^ 2 := by positivity
    rw [← Real.log_mul ha1.ne' hb1.ne', ← Real.log_mul hu1.ne' hv1.ne']
    refine Real.log_lt_log (mul_pos ha1 hb1) ?_
    rw [mul_one_add_sq_eq, mul_one_add_sq_eq, mul_zero, add_zero]
    have habs : |a * b - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : (a * b - 1) ^ 2 < 1 ^ 2 := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith
  · push Not at hs
    let m : ℝ := (a + b) / 2
    have hm_nonneg : 0 ≤ m := div_nonneg (add_pos ha hb).le zero_le_two
    refine ⟨m, m, hm_nonneg, hm_nonneg, add_halves (a + b), ?_⟩
    have hm1 : 0 < 1 + m ^ 2 := by positivity
    rw [← Real.log_mul ha1.ne' hb1.ne', ← Real.log_mul hm1.ne' hm1.ne']
    refine Real.log_lt_log (mul_pos ha1 hb1) ?_
    rw [mul_one_add_sq_eq, mul_one_add_sq_eq, add_halves (a + b),
      show m * m = (a + b) ^ 2 / 4 by ring]
    have habs : |a * b - 1| < (a + b) ^ 2 / 4 - 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : (a * b - 1) ^ 2 < ((a + b) ^ 2 / 4 - 1) ^ 2 :=
      sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith

private lemma sum_two_coord_update {N : ℕ} (y : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j)
    (u v : ℝ) (f : ℝ → ℝ) :
    let y' : Fin N → ℝ := fun k ↦ if k = i then u else if k = j then v else y k
    ∑ k : Fin N, f (y' k) =
      f u + f v + ∑ k ∈ (Finset.univ.erase i).erase j, f (y k) := by
  intro y'
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f (y' k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ f (y' k)) hj_mem]
  have hy'i : y' i = u := by simp [y']
  have hy'j : y' j = v := by simp [y', hij.symm]
  rw [hy'i, hy'j, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  simp [y', hki, hkj]

private lemma coord_update_self {N : ℕ} (y : Fin N → ℝ) (i j : Fin N) :
    (fun k ↦ if k = i then y i else if k = j then y j else y k) = y := by
  ext k; split_ifs with h1 h2
  · exact h1.symm ▸ rfl
  · exact h2.symm ▸ rfl
  · rfl

/-- Elementary inflection-point simplex bound: for any nonnegative vector `x : Fin N → ℝ` with
positive sum `S = ∑ i, x i > 0`, there exists an active rank `ρ ∈ Finset.Icc 1 N` such that
`∑ i, Real.log (1 + x i ^ 2) ≤ ρ * Real.log (1 + (∑ i, x i) ^ 2 / ρ ^ 2)`. -/
theorem sum_log_one_add_sq_le_branch {N : ℕ} (_hN : 1 ≤ N) {x : Fin N → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx_pos : 0 < ∑ i : Fin N, x i) :
    ∃ ρ ∈ Finset.Icc 1 N,
      ∑ i : Fin N, Real.log (1 + x i ^ 2) ≤
        (ρ : ℝ) * Real.log (1 + (∑ i : Fin N, x i) ^ 2 / (ρ : ℝ) ^ 2) := by
  set S : ℝ := ∑ i : Fin N, x i
  let Δ : Set (Fin N → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i : Fin N, y i = S}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed (⋂ i : Fin N, {y : Fin N → ℝ | 0 ≤ y i}) :=
      isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have hcoord : ∀ i : Fin N, Continuous (fun y : Fin N → ℝ ↦ y i) := continuous_apply
    have hsum_cont : Continuous (fun y : Fin N → ℝ ↦ ∑ i : Fin N, y i) := by fun_prop
    have h2 : IsClosed {y : Fin N → ℝ | ∑ i : Fin N, y i = S} :=
      isClosed_singleton.preimage hsum_cont
    convert h1.inter h2 using 1
    ext y; simp [Δ]
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc 0 S) := fun y hy i _ ↦
    ⟨hy.1 i, (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)).trans_eq hy.2⟩
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let F : (Fin N → ℝ) → ℝ := fun y ↦ ∑ i : Fin N, Real.log (1 + y i ^ 2)
  have hF_term : ∀ i : Fin N, Continuous (fun y : Fin N → ℝ ↦ Real.log (1 + y i ^ 2)) :=
    fun i ↦ (continuous_const.add ((continuous_apply i).pow 2)).log fun y ↦ by positivity
  have hF_cont : Continuous F := by fun_prop
  obtain ⟨y, hyΔ, hyMax⟩ := hΔ_compact.exists_isMaxOn ⟨x, ⟨hx, rfl⟩⟩ hF_cont.continuousOn
  have hy_eq : ∀ i j : Fin N, 0 < y i → 0 < y j → y i = y j := by
    intro i j hyi hyj; by_contra hij_val
    have hij : i ≠ j := fun h ↦ hij_val (h ▸ rfl)
    obtain ⟨u, v, hu, hv, huv, hlog_lt⟩ := two_point_log_one_add_sq_lt hyi hyj hij_val
    let y' : Fin N → ℝ := fun k ↦ if k = i then u else if k = j then v else y k
    have hy'1 : ∀ k, 0 ≤ y' k := fun k ↦ by
      by_cases hki : k = i
      · simp [y', hki, hu]
      · by_cases hkj : k = j
        · subst hkj; simp [y', hij.symm, hv]
        · simp [y', hki, hkj, hyΔ.1 k]
    have hy'2 : ∑ k : Fin N, y' k = S := by
      have h1 := sum_two_coord_update y hij u v id
      have h2 := sum_two_coord_update y hij (y i) (y j) id
      simp only [id_eq, coord_update_self] at h1 h2; linarith [hyΔ.2, huv]
    have hFy_lt : F y < F y' := by
      have h1 := sum_two_coord_update y hij u v (fun t ↦ Real.log (1 + t ^ 2))
      have h2 := sum_two_coord_update y hij (y i) (y j) (fun t ↦ Real.log (1 + t ^ 2))
      rw [coord_update_self] at h2
      change ∑ k : Fin N, Real.log (1 + y k ^ 2) < ∑ k : Fin N, Real.log (1 + y' k ^ 2)
      linarith [hlog_lt]
    exact not_lt_of_ge (hyMax ⟨hy'1, hy'2⟩) hFy_lt
  let A : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0 < y i)
  have hA_ne : A.Nonempty := by
    by_contra hA_empty; rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hy0 : ∀ i, y i = 0 := fun i ↦ le_antisymm (not_lt.mp fun hpos ↦ by
      have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hA_empty] at hmem; exact Finset.notMem_empty i hmem) (hyΔ.1 i)
    exact hx_pos.ne' (hyΔ.2.symm.trans (Finset.sum_eq_zero fun i _ ↦ hy0 i))
  obtain ⟨i₀, hi₀⟩ := hA_ne
  set c : ℝ := y i₀
  have hc_pos : 0 < c := (Finset.mem_filter.mp hi₀).2
  have hy_val : ∀ i : Fin N, y i = if i ∈ A then c else 0 := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]; exact hy_eq i i₀ (Finset.mem_filter.mp hi).2 hc_pos
    · simp only [hi, ↓reduceIte]
      exact le_antisymm (not_lt.mp fun hpos ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (hyΔ.1 i)
  have hρ1 : 1 ≤ A.card := Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
  have hρ_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hρ1
  have hS_eq : S = c * (A.card : ℝ) := by
    rw [← hyΔ.2]; simp_rw [hy_val]; simp [Finset.sum_ite_mem, nsmul_eq_mul, mul_comm]
  have hc_eq : c = S / (A.card : ℝ) := eq_div_of_mul_eq hρ_pos.ne' hS_eq.symm
  have hFy_eq : F y = (A.card : ℝ) * Real.log (1 + S ^ 2 / (A.card : ℝ) ^ 2) := by
    change ∑ i : Fin N, Real.log (1 + y i ^ 2) = _; simp_rw [hy_val]
    have hterm : ∀ i : Fin N,
        Real.log (1 + (if i ∈ A then c else 0) ^ 2) =
          if i ∈ A then Real.log (1 + c ^ 2) else 0 := fun i ↦ by split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hc_eq,
      div_pow]
  refine ⟨A.card, Finset.mem_Icc.mpr ⟨hρ1, (A.card_le_univ).trans_eq (Fintype.card_fin N)⟩, ?_⟩
  rw [← hFy_eq]; exact hyMax ⟨hx, rfl⟩

/-- Sharp cardinality–power upper bound for waterfilling capacity: if `N ≥ 1`, `∀ i, 0 ≤ g i`,
`∑ i, g i ≤ N²`, and `0 ≤ snr`, then `waterfillCapacity g snr ≤ mimoCapacityUpperBound N snr`. -/
theorem waterfillCapacity_le_upperBound {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hg_sum : ∑ i : Fin N, g i ≤ (N : ℝ) ^ 2)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    waterfillCapacity g snr ≤ mimoCapacityUpperBound N snr := by
  let ν : ℝ := waterfillLevel g snr
  let p : Fin N → ℝ := fun i ↦ waterfillPower ν (g i)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ waterfillPower_nonneg ν (g i)
  have hp_sum : ∑ i : Fin N, p i ≤ snr := by
    by_cases hcase : 0 < snr ∧ ∃ i, 0 < g i
    · exact (waterfillTotalPower_waterfillLevel g hcase.2 hcase.1).le
    · have hν0 : ν = 0 := by dsimp only [ν]; rw [waterfillLevel_def]; split_ifs; rfl
      have hp0 : ∑ i : Fin N, p i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [p]; rw [hν0, waterfillPower_of_nonpos_level le_rfl]
      linarith
  let x : Fin N → ℝ := fun i ↦ Real.sqrt (p i * g i)
  have hx : ∀ i, 0 ≤ x i := fun i ↦ Real.sqrt_nonneg _
  have hx_sq : ∀ i, x i ^ 2 = p i * g i := fun i ↦ Real.sq_sqrt (mul_nonneg (hp i) (hg i))
  by_cases hx_pos : 0 < ∑ i : Fin N, x i
  · obtain ⟨ρ, hρ_mem, hbranch⟩ := sum_log_one_add_sq_le_branch hN hx hx_pos
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hρ_mem).1
    have hcs : (∑ i : Fin N, x i) ^ 2 ≤ (∑ i : Fin N, p i) * (∑ i : Fin N, g i) := by
      have hprod : (∑ i : Fin N, x i) ^ 2 =
          (∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (g i)) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Real.sqrt_mul (hp i) (g i)
      rw [hprod]
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (g i))
      have hp_sq : ∑ i : Fin N, Real.sqrt (p i) ^ 2 = ∑ i : Fin N, p i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp i)
      have hg_sq : ∑ i : Fin N, Real.sqrt (g i) ^ 2 = ∑ i : Fin N, g i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hg i)
      rwa [hp_sq, hg_sq] at hcs'
    have hnum_le : (∑ i : Fin N, x i) ^ 2 ≤ snr * (N : ℝ) ^ 2 :=
      hcs.trans (mul_le_mul hp_sum hg_sum (Finset.sum_nonneg fun i _ ↦ hg i) hsnr)
    have harg_le : 1 + (∑ i : Fin N, x i) ^ 2 / (ρ : ℝ) ^ 2 ≤
        1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)) := by
      rw [show (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)) =
        snr * (N : ℝ) ^ 2 / (ρ : ℝ) ^ 2 by ring]
      exact add_le_add_right (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)) 1
    have hlog_le : (ρ : ℝ) * Real.log (1 + (∑ i : Fin N, x i) ^ 2 / (ρ : ℝ) ^ 2) ≤
        (ρ : ℝ) * Real.log (1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) hρ_pos.le
    have hcap_le : waterfillCapacity g snr ≤ mimoCapacityBranch N ρ snr := by
      have hx_sq' : ∀ i : Fin N, waterfillPower (waterfillLevel g snr) (g i) * g i = x i ^ 2 :=
        fun i ↦ (hx_sq i).symm
      rw [waterfillCapacity_def, mimoCapacityBranch_def]
      simp_rw [hx_sq', Real.logb, ← Finset.sum_div]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hbranch.trans hlog_le) (Real.log_pos one_lt_two).le
    refine hcap_le.trans ?_
    rw [mimoCapacityUpperBound_def]; split_ifs
    exact Finset.le_sup' (fun r ↦ mimoCapacityBranch N r snr) hρ_mem
  · have hsum0 : ∑ i : Fin N, x i = 0 :=
      le_antisymm (not_lt.mp hx_pos) (Finset.sum_nonneg fun i _ ↦ hx i)
    have hx0 : ∀ i : Fin N, x i = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hsum0 i (Finset.mem_univ i)
    have hcap0 : waterfillCapacity g snr = 0 := by
      rw [waterfillCapacity_def]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← hx_sq i, hx0 i]; simp
    rw [hcap0, mimoCapacityUpperBound_def]; split_ifs
    refine le_trans ?_
      (Finset.le_sup' (fun r ↦ mimoCapacityBranch N r snr) (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
    rw [mimoCapacityBranch_def]
    exact mul_nonneg (Nat.cast_nonneg 1)
      (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (by positivity)))

/-- Sharp cardinality–power upper bound for complex MIMO channel waterfilling capacity: if `N ≥ 1`,
`(H * Hᴴ).trace.re ≤ N²`, and `0 ≤ snr`, then
`mimoWaterfillCapacity H snr ≤ mimoCapacityUpperBound N snr`. -/
theorem mimoWaterfillCapacity_le_upperBound {N : ℕ} (hN : 1 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : (H * Hᴴ).trace.re ≤ (N : ℝ) ^ 2)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    mimoWaterfillCapacity H snr ≤ mimoCapacityUpperBound N snr := by
  rw [mimoWaterfillCapacity_def]
  exact waterfillCapacity_le_upperBound hN (gramEigenvalues_nonneg H)
    ((sum_gramEigenvalues_eq_trace H).trans_le hH) hsnr

/-- Exact branch attainability: for any `1 ≤ ρ ≤ N` and `0 ≤ snr`, the channel gain profile
`g i = if i.1 < ρ then N² / ρ else 0` satisfies `∑ i, g i = N²` and attains
`waterfillCapacity g snr = mimoCapacityBranch N ρ snr`. -/
theorem exists_gains_waterfillCapacity_eq_branch {N ρ : ℕ} (hρ1 : 1 ≤ ρ) (hρN : ρ ≤ N)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    ∃ g : Fin N → ℝ, (∀ i, 0 ≤ g i) ∧ ∑ i : Fin N, g i = (N : ℝ) ^ 2 ∧
      waterfillCapacity g snr = mimoCapacityBranch N ρ snr := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hρ1.trans hρN)
  set c : ℝ := (N : ℝ) ^ 2 / (ρ : ℝ)
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hN_pos) hρ_pos
  let g : Fin N → ℝ := fun i ↦ if i.val < ρ then c else 0
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ i.val < ρ)).card = ρ := by
    refine Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, hj.trans_le hρN⟩) ?_ ?_ ?_
    · exact fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩
    · exact fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · exact fun j₁ j₂ _ _ h ↦ Fin.val_eq_of_eq h
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ by by_cases hi : i.val < ρ <;> simp [g, hi, hc_pos.le]
  have hg_sum : ∑ i : Fin N, g i = (N : ℝ) ^ 2 := by
    have hite : (∑ i : Fin N, g i) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < ρ), c := by rw [← Finset.sum_filter]
    rw [hite, Finset.sum_const, hcard, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hρ_pos.ne'
  refine ⟨g, hg_nonneg, hg_sum, ?_⟩
  rcases eq_or_lt_of_le hsnr with rfl | hsnr_pos
  · simp
  · set ν : ℝ := snr / (ρ : ℝ) + c⁻¹
    have hν_tot : waterfillTotalPower g ν = snr := by
      rw [waterfillTotalPower_def]
      have hterm : ∀ i : Fin N,
          waterfillPower ν (g i) = if i.val < ρ then snr / (ρ : ℝ) else 0 := fun i ↦ by
        by_cases hi : i.val < ρ
        · have hgi : g i = c := by simp [g, hi]
          simp only [hi, ↓reduceIte, hgi, waterfillPower_def, hc_pos, ν, add_sub_cancel_right]
          exact max_eq_left (div_pos hsnr_pos hρ_pos).le
        · have hgi : g i = 0 := by simp [g, hi]
          simp only [hi, ↓reduceIte, hgi, waterfillPower_eq_zero_of_nonpos le_rfl]
      simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hρ_pos.ne'
    have hν_eq : waterfillLevel g snr = ν := waterfillLevel_unique g hsnr_pos hν_tot
    rw [waterfillCapacity_def, hν_eq, mimoCapacityBranch_def]
    have hcap_term : ∀ i : Fin N,
        Real.logb 2 (1 + waterfillPower ν (g i) * g i) =
          if i.val < ρ then Real.logb 2 (1 + (snr / (ρ : ℝ)) * c) else 0 := fun i ↦ by
      by_cases hi : i.val < ρ
      · have hgi : g i = c := by simp [g, hi]
        have hp_eq : waterfillPower ν (g i) = snr / (ρ : ℝ) := by
          simp only [hgi, waterfillPower_def, hc_pos, ↓reduceIte, ν, add_sub_cancel_right]
          exact max_eq_left (div_pos hsnr_pos hρ_pos).le
        have hite : (if i.val < ρ then Real.logb 2 (1 + (snr / (ρ : ℝ)) * c) else 0) =
            Real.logb 2 (1 + (snr / (ρ : ℝ)) * c) := by simp [hi]
        rw [hite, hp_eq, hgi]
      · have hgi : g i = 0 := by simp [g, hi]
        simp [hi, hgi]
    simp_rw [hcap_term]; rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma hasDerivAt_log_sub_two_mul_div (u : ℝ) (hu : 0 < 1 + u) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - 2 * x / (1 + x))
      ((u - 1) / (1 + u) ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) u :=
    (hasDerivAt_const u 1).add (hasDerivAt_id u)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x))
      ((2 * 1 * (1 + u) - 2 * u * (0 + 1)) / (1 + u) ^ 2) u :=
    ((hasDerivAt_id u).const_mul 2).div h1 hu.ne'
  refine ((h1.log hu.ne').sub hdiv).congr_deriv ?_
  field_simp; ring

private lemma continuousOn_log_sub_two_mul_div {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun u : ℝ ↦ Real.log (1 + u) - 2 * u / (1 + u)) (Set.Ici a) := by
  refine ContinuousOn.sub ?_ ?_
  · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ by linarith [Set.mem_Ici.mp hu]
  · exact ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
      (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ by linarith [Set.mem_Ici.mp hu]

private lemma monotoneOn_log_sub_two_mul_div :
    MonotoneOn (fun u : ℝ ↦ Real.log (1 + u) - 2 * u / (1 + u)) (Set.Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (f' := fun u : ℝ ↦ (u - 1) / (1 + u) ^ 2) (continuousOn_log_sub_two_mul_div zero_le_one)
    ?_ ?_
  · exact fun u hu ↦ (hasDerivAt_log_sub_two_mul_div u
      (by linarith [Set.mem_Ici.mp (interior_subset hu)])).hasDerivWithinAt
  · exact fun u hu ↦ div_nonneg (sub_nonneg.mpr (Set.mem_Ici.mp (interior_subset hu))) (sq_nonneg _)

private lemma one_le_of_two_mul_div_le_log {snr : ℝ} (hsnr_pos : 0 < snr)
    (hsnr : 2 * snr / (1 + snr) ≤ Real.log (1 + snr)) : 1 ≤ snr := by
  by_contra hlt; push Not at hlt
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (1 + x)
  have hcont : ContinuousOn h (Set.Icc 0 snr) :=
    (continuousOn_log_sub_two_mul_div le_rfl).mono fun u hu ↦ Set.mem_Ici.mpr (Set.mem_Icc.mp hu).1
  have hderiv : ∀ u ∈ Set.Ioo 0 snr, HasDerivAt h ((u - 1) / (1 + u) ^ 2) u :=
    fun u hu ↦ hasDerivAt_log_sub_two_mul_div u (by linarith [(Set.mem_Ioo.mp hu).1])
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope h (fun u ↦ (u - 1) / (1 + u) ^ 2) hsnr_pos hcont hderiv
  have hslope_neg : (c - 1) / (1 + c) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((Set.mem_Ioo.mp hc).2.trans hlt))
      (sq_pos_of_pos (by linarith [(Set.mem_Ioo.mp hc).1]))
  have hh0 : h 0 = 0 := by simp [h]
  rw [hslope, hh0] at hslope_neg
  simp only [sub_zero] at hslope_neg
  rw [div_lt_iff₀ hsnr_pos, zero_mul] at hslope_neg
  exact not_lt_of_ge (sub_nonneg.mpr hsnr) hslope_neg

private lemma branch_le_full_of_cond {N ρ : ℕ} (hρ1 : 1 ≤ ρ) (hρN : ρ ≤ N)
    {snr : ℝ} (hsnr_pos : 0 < snr) (hsnr : 2 * snr / (1 + snr) ≤ Real.log (1 + snr)) :
    mimoCapacityBranch N ρ snr ≤ (N : ℝ) * Real.logb 2 (1 + snr) := by
  have h1_snr : 1 ≤ snr := one_le_of_two_mul_div_le_log hsnr_pos hsnr
  let A : ℝ := snr * (N : ℝ) ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hρ1.trans hρN)
  have hA_pos : 0 < A := mul_pos hsnr_pos (sq_pos_of_pos hN_pos)
  let f : ℝ → ℝ := fun r ↦ r * Real.log (1 + A * (r ^ 2)⁻¹)
  have hf_deriv : ∀ r ∈ Set.Icc (1 : ℝ) (N : ℝ),
      HasDerivAt f (Real.log (1 + A / r ^ 2) - 2 * (A / r ^ 2) / (1 + A / r ^ 2)) r := by
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le (Set.mem_Icc.mp hr).1
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + A * (x ^ 2)⁻¹)
        (0 + A * (-(2 * r ^ 1) / (r ^ 2) ^ 2)) r :=
      (hasDerivAt_const r 1).add (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_pos.ne')).const_mul A)
    have harg_pos : 0 < 1 + A * (r ^ 2)⁻¹ := by positivity
    refine ((hasDerivAt_id r).mul (h1.log harg_pos.ne')).congr_deriv ?_
    have harg_div_pos : 0 < 1 + A / r ^ 2 := by positivity
    simp only [id_eq]; rw [div_eq_mul_inv]; field_simp; ring
  have hf_mono : MonotoneOn f (Set.Icc (1 : ℝ) (N : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 (N : ℝ))
      (f' := fun r : ℝ ↦ Real.log (1 + A / r ^ 2) - 2 * (A / r ^ 2) / (1 + A / r ^ 2)) ?_ ?_ ?_
    · refine ContinuousOn.mul continuousOn_id (ContinuousOn.log ?_ fun r hr ↦ ?_)
      · exact ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (continuousOn_pow 2) fun r hr ↦
            pow_ne_zero 2 (zero_lt_one.trans_le (Set.mem_Icc.mp hr).1).ne'))
      · have hr_pos : 0 < r := zero_lt_one.trans_le (Set.mem_Icc.mp hr).1
        have hpos : 0 < 1 + A * (r ^ 2)⁻¹ := by positivity
        exact hpos.ne'
    · exact fun r hr ↦ (hf_deriv r (interior_subset hr)).hasDerivWithinAt
    · intro r hr
      obtain ⟨hr1, hrN⟩ := Set.mem_Icc.mp (interior_subset hr)
      have hu_ge : snr ≤ A / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr1))]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrN) hsnr_pos.le
      exact (sub_nonneg.mpr hsnr).trans (monotoneOn_log_sub_two_mul_div
        (Set.mem_Ici.mpr h1_snr) (Set.mem_Ici.mpr (h1_snr.trans hu_ge)) hu_ge)
  have hf_le : f (ρ : ℝ) ≤ f (N : ℝ) := hf_mono
    ⟨Nat.one_le_cast.mpr hρ1, Nat.cast_le.mpr hρN⟩
    ⟨Nat.one_le_cast.mpr (hρ1.trans hρN), le_rfl⟩ (Nat.cast_le.mpr hρN)
  have hfρ : f (ρ : ℝ) = (ρ : ℝ) * Real.log (1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ))) := by
    simp only [f, A]; congr 2; ring
  have hfN : f (N : ℝ) = (N : ℝ) * Real.log (1 + snr) := by
    simp only [f, A]; congr 2; field_simp
  rw [hfρ, hfN] at hf_le
  rw [mimoCapacityBranch_def]
  simp_rw [Real.logb, ← mul_div_assoc]
  rw [show snr / (ρ : ℝ) * (N : ℝ) ^ 2 / (ρ : ℝ) =
    (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)) by ring]
  exact div_le_div_of_nonneg_right hf_le (Real.log_pos one_lt_two).le

/-- Full-degrees-of-freedom collapse under the general curvature condition
`2 * snr / (1 + snr) ≤ Real.log (1 + snr)` for `0 ≤ snr` and `N ≥ 1`. -/
theorem mimoCapacityUpperBound_eq_of_two_mul_div_le_log {N : ℕ} (hN : 1 ≤ N) {snr : ℝ}
    (hsnr0 : 0 ≤ snr) (hsnr : 2 * snr / (1 + snr) ≤ Real.log (1 + snr)) :
    mimoCapacityUpperBound N snr = (N : ℝ) * Real.logb 2 (1 + snr) := by
  rcases eq_or_lt_of_le hsnr0 with rfl | hsnr_pos
  · simp
  · rw [mimoCapacityUpperBound_def]; split_ifs
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun ρ hρ ↦
        branch_le_full_of_cond (Finset.mem_Icc.mp hρ).1 (Finset.mem_Icc.mp hρ).2 hsnr_pos hsnr
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hfull : (N : ℝ) * Real.logb 2 (1 + snr) = mimoCapacityBranch N N snr := by
        rw [mimoCapacityBranch_def]; congr 2; field_simp
      rw [hfull]
      exact Finset.le_sup' (fun ρ ↦ mimoCapacityBranch N ρ snr) (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)

/-- High-SNR full-degrees-of-freedom theorem: for `N ≥ 1` and `snr ≥ 4`, the cardinality–power
upper bound equals the full-rank AWGN capacity `N * log₂(1 + snr)`. -/
theorem mimoCapacityUpperBound_eq_of_high_snr {N : ℕ} (hN : 1 ≤ N) {snr : ℝ}
    (hsnr : 4 ≤ snr) :
    mimoCapacityUpperBound N snr = (N : ℝ) * Real.logb 2 (1 + snr) := by
  have hexp : Real.exp 8 ≤ (5 : ℝ) ^ 5 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (Real.exp 1) ^ 8
        ≤ (30 / 11 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 8
      _ ≤ (5 : ℝ) ^ 5 := by norm_num
  have hlog5 : (8 : ℝ) / 5 ≤ Real.log 5 := by
    have hlog := Real.log_le_log (Real.exp_pos 8) hexp
    rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith
  have h4_cond : (0 : ℝ) ≤ Real.log (1 + (4 : ℝ)) - 2 * (4 : ℝ) / (1 + (4 : ℝ)) := by
    norm_num; linarith
  have hmono := monotoneOn_log_sub_two_mul_div (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 4))
    (Set.mem_Ici.mpr (by linarith : (1 : ℝ) ≤ snr)) hsnr
  exact mimoCapacityUpperBound_eq_of_two_mul_div_le_log hN (by linarith)
    (sub_nonneg.mp (h4_cond.trans hmono))

end CardinalityUpperBound

end InformationTheory
