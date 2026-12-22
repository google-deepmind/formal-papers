module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rate–Distortion Variational Principle, Information Bottleneck, and Blahut–Arimoto Calculus

Gibbs–Boltzmann channel kernels, exact variational Kullback–Leibler identities and optimality of
the Blahut–Arimoto encoder and marginal updates, Information Bottleneck effective-distortion
equivalence, first-order `HasDerivAt` calculus for channel and downstream mutual information,
interior simplex Karush–Kuhn–Tucker stationarity, and non-vacuity witnesses on `Bool × Bool`.

## Main declarations

- Gibbs kernel & encoder optimality: `gibbsChannel`, `gibbsChannel_def`, `gibbsChannel_nonneg`,
  `gibbsChannel_pos`, `sum_gibbsChannel_eq_one`, `klDiv_add_expectedDistortion_eq_gibbs`,
  `gibbsChannel_klDiv_add_expectedDistortion_eq`,
  `gibbsChannel_klDiv_add_expectedDistortion_sub_eq`,
  `gibbsChannel_le_klDiv_add_expectedDistortion`, `discreteKLDiv_eq_zero_iff_of_pos`,
  `gibbsChannel_lt_klDiv_add_expectedDistortion_of_ne`.
- Marginal projection & Information Bottleneck: `channelMarginal`, `channelMarginal_def`,
  `channelMutualInfoSum`, `channelMutualInfoSum_def`,
  `sum_discreteKLDiv_eq_channelMutualInfoSum_add`, `channelMutualInfoSum_le_sum_discreteKLDiv`,
  `channelMutualInfoSum_sub_mul_downstreamMutualInfoSum_eq`.
- Mutual information calculus & simplex KKT stationarity: `updateMatrixEntry`,
  `hasDerivAt_channelMutualInfoSum_entry`, `hasDerivAt_downstreamMutualInfoSum_entry`,
  `differentiableAt_channelMutualInfoSum`, `exists_rowMultiplier_of_zeroSumDeriv`,
  `exists_rowMultiplier_of_isLocalMin_simplex`, `gibbsChannel_eq_of_isLocalMin_rateDistortion`,
  `exists_bool_gibbsChannel_minimizer`.

## References

* Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, Caili Guo, *Task-Oriented Image Semantic
  Communication Based on Rate-Distortion Theory*, arXiv:2201.10929 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace InformationTheory

/-! ### Gibbs–Boltzmann channel kernel and encoder variational optimality -/

section GibbsChannel

variable {ιX ιXHat : Type*} [Fintype ιXHat]

/-- Gibbs–Boltzmann transition kernel at inverse temperature `βRate` with reference weights `r`
and distortion `d`. -/
def gibbsChannel (r : ιXHat → ℝ) (βRate : ℝ) (d : ιX → ιXHat → ℝ)
    (x : ιX) (xHat : ιXHat) : ℝ :=
  (r xHat * Real.exp (- βRate * d x xHat)) /
    (∑ xHat' : ιXHat, r xHat' * Real.exp (- βRate * d x xHat'))

/-- Definitional unfolding of `gibbsChannel`. -/
lemma gibbsChannel_def (r : ιXHat → ℝ) (βRate : ℝ) (d : ιX → ιXHat → ℝ) (x : ιX) (xHat : ιXHat) :
    gibbsChannel r βRate d x xHat = (r xHat * Real.exp (- βRate * d x xHat)) /
      (∑ xHat' : ιXHat, r xHat' * Real.exp (- βRate * d x xHat')) := by
  unfold gibbsChannel; rfl

/-- Nonnegativity of `gibbsChannel` when `0 ≤ r`. -/
theorem gibbsChannel_nonneg {r : ιXHat → ℝ} (hr : ∀ xHat', 0 ≤ r xHat')
    (βRate : ℝ) (d : ιX → ιXHat → ℝ) (x : ιX) (xHat : ιXHat) :
    0 ≤ gibbsChannel r βRate d x xHat :=
  div_nonneg (mul_nonneg (hr xHat) (Real.exp_nonneg _))
    (Finset.sum_nonneg fun xHat' _ ↦ mul_nonneg (hr xHat') (Real.exp_nonneg _))

/-- Strict positivity of `gibbsChannel` when `0 < r`. -/
theorem gibbsChannel_pos {r : ιXHat → ℝ} (hr : ∀ xHat', 0 < r xHat')
    (βRate : ℝ) (d : ιX → ιXHat → ℝ) (x : ιX) (xHat : ιXHat) :
    0 < gibbsChannel r βRate d x xHat :=
  div_pos (mul_pos (hr xHat) (Real.exp_pos _))
    (Finset.sum_pos (fun xHat' _ ↦ mul_pos (hr xHat') (Real.exp_pos _)) ⟨xHat, Finset.mem_univ _⟩)

/-- Row-stochastic normalization of `gibbsChannel` on a nonempty finite alphabet when `0 < r`. -/
@[simp, grind =] theorem sum_gibbsChannel_eq_one [Nonempty ιXHat] {r : ιXHat → ℝ}
    (hr : ∀ xHat', 0 < r xHat') (βRate : ℝ) (d : ιX → ιXHat → ℝ) (x : ιX) :
    ∑ xHat : ιXHat, gibbsChannel r βRate d x xHat = 1 := by
  simp_rw [gibbsChannel_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun xHat' _ ↦ mul_pos (hr xHat') (Real.exp_pos _))
    Finset.univ_nonempty).ne'

private lemma nonempty_of_sum_eq_one {α : Type*} [Fintype α] {q : α → ℝ}
    (hq : ∑ a, q a = 1) : Nonempty α := by
  by_contra hempty; rw [not_nonempty_iff] at hempty; simp at hq

/-- **Variational Gibbs identity**: on the probability simplex, the penalized KL-distortion
objective equals `lam * discreteKLDiv q (gibbsChannel r lam⁻¹ d x)` minus the log-partition
free energy `lam * Real.log (∑ xHat, r xHat * Real.exp (- lam⁻¹ * d x xHat))`. -/
theorem klDiv_add_expectedDistortion_eq_gibbs
    {q r : ιXHat → ℝ} (hq_nonneg : ∀ xHat, 0 ≤ q xHat) (hq_sum : ∑ xHat, q xHat = 1)
    (hr_pos : ∀ xHat, 0 < r xHat) (d : ιX → ιXHat → ℝ) (x : ιX) {lam : ℝ} (hlam : 0 < lam) :
    lam * discreteKLDiv q r + ∑ xHat, q xHat * d x xHat =
      lam * discreteKLDiv q (gibbsChannel r lam⁻¹ d x) -
        lam * Real.log (∑ xHat, r xHat * Real.exp (- lam⁻¹ * d x xHat)) := by
  set Z : ℝ := ∑ xHat' : ιXHat, r xHat' * Real.exp (- lam⁻¹ * d x xHat')
  have hne : Nonempty ιXHat := nonempty_of_sum_eq_one hq_sum
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun xHat' _ ↦ mul_pos (hr_pos xHat') (Real.exp_pos _)) Finset.univ_nonempty
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, show lam * Real.log Z = ∑ xHat : ιXHat, q xHat * (lam * Real.log Z) by
      rw [← Finset.sum_mul, hq_sum, one_mul], ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  by_cases hq0 : q xHat = 0
  · simp [hq0]
  · have hq_pos : 0 < q xHat := lt_of_le_of_ne (hq_nonneg xHat) (Ne.symm hq0)
    rw [gibbsChannel_def,
      Real.log_div hq_pos.ne' (div_pos (mul_pos (hr_pos xHat) (Real.exp_pos _)) hZ_pos).ne',
      Real.log_div (mul_pos (hr_pos xHat) (Real.exp_pos _)).ne' hZ_pos.ne',
      Real.log_mul (hr_pos xHat).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hq_pos.ne' (hr_pos xHat).ne']
    have := hlam.ne'; field_simp; ring

/-- **Exact value of the penalized KL-distortion objective at `gibbsChannel`**. -/
theorem gibbsChannel_klDiv_add_expectedDistortion_eq [Nonempty ιXHat]
    {r : ιXHat → ℝ} (hr_pos : ∀ xHat, 0 < r xHat) (d : ιX → ιXHat → ℝ) (x : ιX)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
        lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r =
      - lam * Real.log (∑ xHat, r xHat * Real.exp (- lam⁻¹ * d x xHat)) := by
  have h := klDiv_add_expectedDistortion_eq_gibbs
    (fun xHat ↦ gibbsChannel_nonneg (fun y ↦ (hr_pos y).le) lam⁻¹ d x xHat)
    (sum_gibbsChannel_eq_one hr_pos lam⁻¹ d x) hr_pos d x hlam
  rw [discreteKLDiv_self, mul_zero, zero_sub] at h; linarith

/-- **Exact KL drop of the Blahut–Arimoto encoder update**: the excess objective of any
simplex distribution `q` over `gibbsChannel r lam⁻¹ d x` equals
`lam * discreteKLDiv q (gibbsChannel r lam⁻¹ d x)`. -/
theorem gibbsChannel_klDiv_add_expectedDistortion_sub_eq
    {q r : ιXHat → ℝ} (hq_nonneg : ∀ xHat, 0 ≤ q xHat) (hq_sum : ∑ xHat, q xHat = 1)
    (hr_pos : ∀ xHat, 0 < r xHat) (d : ιX → ιXHat → ℝ) (x : ιX) {lam : ℝ} (hlam : 0 < lam) :
    (∑ xHat, q xHat * d x xHat + lam * discreteKLDiv q r) -
        (∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
          lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r) =
      lam * discreteKLDiv q (gibbsChannel r lam⁻¹ d x) := by
  have := nonempty_of_sum_eq_one hq_sum
  linarith [klDiv_add_expectedDistortion_eq_gibbs hq_nonneg hq_sum hr_pos d x hlam,
    gibbsChannel_klDiv_add_expectedDistortion_eq hr_pos d x hlam]

/-- **Variational Gibbs optimality (Blahut–Arimoto encoder update)**: for every `q` on the
probability simplex, `gibbsChannel r lam⁻¹ d x` minimizes
`q ↦ ∑ xHat, q xHat * d x xHat + lam * discreteKLDiv q r`. -/
theorem gibbsChannel_le_klDiv_add_expectedDistortion
    {q r : ιXHat → ℝ} (hq_nonneg : ∀ xHat, 0 ≤ q xHat) (hq_sum : ∑ xHat, q xHat = 1)
    (hr_pos : ∀ xHat, 0 < r xHat) (d : ιX → ιXHat → ℝ) (x : ιX) {lam : ℝ} (hlam : 0 < lam) :
    ∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
        lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r ≤
      ∑ xHat, q xHat * d x xHat + lam * discreteKLDiv q r := by
  have := nonempty_of_sum_eq_one hq_sum
  linarith [gibbsChannel_klDiv_add_expectedDistortion_sub_eq hq_nonneg hq_sum hr_pos d x hlam,
    mul_nonneg hlam.le (discreteKLDiv_nonneg hq_nonneg
      (fun xHat ↦ gibbsChannel_nonneg (fun y ↦ (hr_pos y).le) lam⁻¹ d x xHat) hq_sum
      (sum_gibbsChannel_eq_one hr_pos lam⁻¹ d x)
      (fun xHat hw0 ↦ absurd hw0 (gibbsChannel_pos hr_pos lam⁻¹ d x xHat).ne'))]

/-- On the probability simplex with strictly positive `r`, `discreteKLDiv q r = 0 ↔ q = r`. -/
theorem discreteKLDiv_eq_zero_iff_of_pos
    {q r : ιXHat → ℝ} (hq₀ : ∀ xHat, 0 ≤ q xHat) (hr₀ : ∀ xHat, 0 < r xHat)
    (hq₁ : ∑ xHat, q xHat = 1) (hr₁ : ∑ xHat, r xHat = 1) :
    discreteKLDiv q r = 0 ↔ q = r := by
  refine ⟨fun hkl ↦ ?_, fun hqr ↦ by subst hqr; exact discreteKLDiv_self q⟩
  let ψ : ιXHat → ℝ := fun xHat ↦ q xHat * Real.log (q xHat / r xHat) - (q xHat - r xHat)
  have hψ_nn : ∀ xHat, 0 ≤ ψ xHat := fun xHat ↦ by
    dsimp only [ψ]; by_cases hq0 : q xHat = 0
    · simp [hq0, (hr₀ xHat).le]
    · have hq_pos : 0 < q xHat := lt_of_le_of_ne (hq₀ xHat) (Ne.symm hq0)
      have hlog : - Real.log (q xHat / r xHat) ≤ r xHat / q xHat - 1 := by
        rw [← Real.log_inv, inv_div]; exact Real.log_le_sub_one_of_pos (div_pos (hr₀ xHat) hq_pos)
      have hid : q xHat * (r xHat / q xHat - 1) = r xHat - q xHat := by field_simp [hq_pos.ne']
      linarith [mul_le_mul_of_nonneg_left hlog hq_pos.le]
  have hψ_zero : ∀ xHat ∈ Finset.univ, ψ xHat = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun xHat _ ↦ hψ_nn xHat).1
      (by simp only [ψ, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]; linarith)
  ext xHat; have hx := hψ_zero xHat (Finset.mem_univ xHat); dsimp only [ψ] at hx
  by_cases hq0 : q xHat = 0
  · exact absurd (by simpa [hq0] using hx : r xHat = 0) (hr₀ xHat).ne'
  · have hq_pos : 0 < q xHat := lt_of_le_of_ne (hq₀ xHat) (Ne.symm hq0)
    set u : ℝ := r xHat / q xHat
    have hlog_eq : Real.log u = u - 1 := by
      rw [show Real.log (q xHat / r xHat) = - Real.log u by rw [← inv_div, Real.log_inv]] at hx
      have hid : q xHat * u = r xHat := mul_div_cancel₀ _ hq_pos.ne'
      linarith [(mul_eq_zero.1
        (by linarith : q xHat * (Real.log u - (u - 1)) = 0)).resolve_left hq_pos.ne']
    have hu_one : u = 1 := by_contra fun hu_ne ↦ lt_irrefl u (by
      have hlt := Real.add_one_lt_exp (sub_ne_zero.2 hu_ne)
      rwa [sub_add_cancel, ← hlog_eq, Real.exp_log (div_pos (hr₀ xHat) hq_pos)] at hlt)
    exact ((div_eq_one_iff_eq hq_pos.ne').1 hu_one).symm

/-- **Strict Gibbs optimality**: for any simplex distribution `q ≠ gibbsChannel r lam⁻¹ d x`,
the penalized KL-distortion objective at `gibbsChannel r lam⁻¹ d x` is strictly smaller. -/
theorem gibbsChannel_lt_klDiv_add_expectedDistortion_of_ne
    {q r : ιXHat → ℝ} (hq_nonneg : ∀ xHat, 0 ≤ q xHat) (hq_sum : ∑ xHat, q xHat = 1)
    (hr_pos : ∀ xHat, 0 < r xHat) (d : ιX → ιXHat → ℝ) (x : ιX) {lam : ℝ} (hlam : 0 < lam)
    (hne_q : q ≠ gibbsChannel r lam⁻¹ d x) :
    ∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
        lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r <
      ∑ xHat, q xHat * d x xHat + lam * discreteKLDiv q r := by
  have := nonempty_of_sum_eq_one hq_sum
  have hkl_pos : 0 < discreteKLDiv q (gibbsChannel r lam⁻¹ d x) := lt_of_le_of_ne
    (discreteKLDiv_nonneg hq_nonneg
      (fun y ↦ gibbsChannel_nonneg (fun z ↦ (hr_pos z).le) lam⁻¹ d x y)
      hq_sum (sum_gibbsChannel_eq_one hr_pos lam⁻¹ d x)
      (fun y hw0 ↦ absurd hw0 (gibbsChannel_pos hr_pos lam⁻¹ d x y).ne'))
    fun h0 ↦ hne_q ((discreteKLDiv_eq_zero_iff_of_pos hq_nonneg
      (fun y ↦ gibbsChannel_pos hr_pos lam⁻¹ d x y) hq_sum
      (sum_gibbsChannel_eq_one hr_pos lam⁻¹ d x)).1 h0.symm)
  linarith [gibbsChannel_klDiv_add_expectedDistortion_sub_eq hq_nonneg hq_sum hr_pos d x hlam,
    mul_pos hlam hkl_pos]

end GibbsChannel

/-! ### Variational double-minimization and Information Bottleneck equivalence -/

section VariationalIdentities

variable {ιX ιXHat ιY : Type*}

/-- Output marginal distribution $\hat{q}_M(\hat{x}) = \sum_x p_X(x) M(x, \hat{x})$. -/
def channelMarginal [Fintype ιX] (pX : ιX → ℝ) (M : ιX → ιXHat → ℝ) (xHat : ιXHat) : ℝ :=
  ∑ x, pX x * M x xHat

/-- Definitional unfolding of `channelMarginal`. -/
lemma channelMarginal_def [Fintype ιX] (pX : ιX → ℝ) (M : ιX → ιXHat → ℝ) (xHat : ιXHat) :
    channelMarginal pX M xHat = ∑ x, pX x * M x xHat := by
  unfold channelMarginal; rfl

/-- Discrete channel mutual information sum
$\sum_{x, \hat{x}} p_X(x) M(x, \hat{x}) \log(M(x, \hat{x}) / \hat{q}_M(\hat{x}))$. -/
def channelMutualInfoSum [Fintype ιX] [Fintype ιXHat] (pX : ιX → ℝ) (M : ιX → ιXHat → ℝ) : ℝ :=
  ∑ x, ∑ xHat, pX x * M x xHat * Real.log (M x xHat / channelMarginal pX M xHat)

/-- Definitional unfolding of `channelMutualInfoSum`. -/
lemma channelMutualInfoSum_def [Fintype ιX] [Fintype ιXHat] (pX : ιX → ℝ) (M : ιX → ιXHat → ℝ) :
    channelMutualInfoSum pX M =
      ∑ x, ∑ xHat, pX x * M x xHat * Real.log (M x xHat / channelMarginal pX M xHat) := by
  unfold channelMutualInfoSum; rfl

/-- **Marginal KL projection identity (Blahut–Arimoto decoder update)**:
`∑ x, pX x * discreteKLDiv (M x) r` equals
`channelMutualInfoSum pX M + discreteKLDiv (channelMarginal pX M) r`. -/
theorem sum_discreteKLDiv_eq_channelMutualInfoSum_add [Fintype ιX] [Fintype ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) {M : ιX → ιXHat → ℝ} (hM : ∀ x xHat, 0 < M x xHat)
    {r : ιXHat → ℝ} (hr : ∀ xHat, 0 < r xHat) :
    ∑ x, pX x * discreteKLDiv (M x) r =
      channelMutualInfoSum pX M + discreteKLDiv (channelMarginal pX M) r := by
  by_cases hneX : Nonempty ιX
  · simp_rw [discreteKLDiv_eq_sum, channelMutualInfoSum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xHat _ ↦ ?_
    have hmarg_pos : 0 < channelMarginal pX M xHat :=
      Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hM x xHat)) Finset.univ_nonempty
    rw [channelMarginal_def]; simp_rw [show ∀ x, pX x * (M x xHat * Real.log (M x xHat / r xHat)) =
        pX x * M x xHat * Real.log (M x xHat / channelMarginal pX M xHat) +
          (pX x * M x xHat) * Real.log (channelMarginal pX M xHat / r xHat) from fun x ↦ by
      rw [Real.log_div (hM x xHat).ne' (hr xHat).ne', Real.log_div (hM x xHat).ne' hmarg_pos.ne',
        Real.log_div hmarg_pos.ne' (hr xHat).ne']; ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, channelMarginal_def]
  · rw [not_nonempty_iff] at hneX
    simp [channelMutualInfoSum_def, channelMarginal_def, discreteKLDiv_eq_sum]

/-- **Blahut–Arimoto marginal optimality**:
`channelMutualInfoSum pX M ≤ ∑ x, pX x * discreteKLDiv (M x) r`. -/
theorem channelMutualInfoSum_le_sum_discreteKLDiv [Fintype ιX] [Fintype ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) (hpX_sum : ∑ x, pX x = 1)
    {M : ιX → ιXHat → ℝ} (hM : ∀ x xHat, 0 < M x xHat) (hM_sum : ∀ x, ∑ xHat, M x xHat = 1)
    {r : ιXHat → ℝ} (hr : ∀ xHat, 0 < r xHat) (hr_sum : ∑ xHat, r xHat = 1) :
    channelMutualInfoSum pX M ≤ ∑ x, pX x * discreteKLDiv (M x) r := by
  rw [sum_discreteKLDiv_eq_channelMutualInfoSum_add hpX hM hr]
  have hmarg_sum : ∑ xHat, channelMarginal pX M xHat = 1 := by
    simp_rw [channelMarginal_def]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hM_sum, mul_one, hpX_sum]
  have hkl_nn : 0 ≤ discreteKLDiv (channelMarginal pX M) r := discreteKLDiv_nonneg
    (fun xHat ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x).le (hM x xHat).le)
    (fun xHat ↦ (hr xHat).le) hmarg_sum hr_sum (fun xHat hr0 ↦ absurd hr0 (hr xHat).ne')
  linarith

/-- **Information Bottleneck effective-distortion identity**: under
$Y \leftrightarrow X \leftrightarrow \hat{X}$ with positive laws,
$I(X; \hat{X}) - \beta I(\hat{X}; Y)$ equals
$I(X; \hat{X}) + \beta \sum_{x, \hat{x}} p_X(x) M(x, \hat{x})
D_{\mathrm{KL}}(p_{Y \mid X}(x, \cdot) \Vert p_{Y \mid \hat{X}}(\hat{x}, \cdot)) -
\beta I(X; Y)$. -/
theorem channelMutualInfoSum_sub_mul_downstreamMutualInfoSum_eq
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {M : ιX → ιXHat → ℝ} (hM : ∀ x xHat, 0 < M x xHat) (hM_sum : ∀ x, ∑ xHat, M x xHat = 1)
    (βRate : ℝ) :
    let jointYHat : ιXHat → ιY → ℝ := fun xHat y ↦ ∑ x, pX x * M x xHat * pYGivenX x y
    let pYGivenXHat : ιXHat → ιY → ℝ := fun xHat y ↦ jointYHat xHat y / channelMarginal pX M xHat
    let miYHat : ℝ := ∑ xHat, ∑ y,
      jointYHat xHat y * Real.log (jointYHat xHat y / (channelMarginal pX M xHat * pY y))
    channelMutualInfoSum pX M - βRate * miYHat =
      channelMutualInfoSum pX M +
        βRate * ∑ x, ∑ xHat, pX x * M x xHat * discreteKLDiv (pYGivenX x) (pYGivenXHat xHat) -
        βRate * ∑ x, ∑ y, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
  intro jointYHat pYGivenXHat miYHat
  by_cases hneX : Nonempty ιX
  · have hmarg_pos : ∀ xHat, 0 < channelMarginal pX M xHat := fun xHat ↦
      Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hM x xHat)) Finset.univ_nonempty
    have hcond_pos : ∀ xHat y, 0 < pYGivenXHat xHat y := fun xHat y ↦
      div_pos (Finset.sum_pos (fun x _ ↦ mul_pos (mul_pos (hpX x) (hM x xHat)) (hpYGivenX x y))
        Finset.univ_nonempty) (hmarg_pos xHat)
    have hdown_eq : miYHat =
        (∑ x, ∑ y, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y)) -
          ∑ x, ∑ xHat, pX x * M x xHat * discreteKLDiv (pYGivenX x) (pYGivenXHat xHat) := by
      dsimp only [miYHat]; simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
      rw [show ∑ xHat, ∑ y, jointYHat xHat y * Real.log (jointYHat xHat y /
          (channelMarginal pX M xHat * pY y)) = ∑ xHat, ∑ y, ∑ x,
          (pX x * M x xHat * (pYGivenX x y * Real.log (pYGivenX x y / pY y)) -
            pX x * M x xHat * (pYGivenX x y * Real.log (pYGivenX x y / pYGivenXHat xHat y))) from
        Finset.sum_congr rfl fun xHat _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [show jointYHat xHat y / (channelMarginal pX M xHat * pY y) = pYGivenXHat xHat y / pY y
            by simp [pYGivenXHat, div_div], Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [Real.log_div (hcond_pos xHat y).ne' (hpY y).ne', Real.log_div (hpYGivenX x y).ne'
              (hpY y).ne', Real.log_div (hpYGivenX x y).ne' (hcond_pos xHat y).ne']; ring]
      simp_rw [Finset.sum_sub_distrib]; congr 1
      · rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hM_sum x, mul_one, mul_assoc]
      · conv_rhs => rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun xHat _ ↦ Finset.sum_comm
    rw [hdown_eq]; ring
  · rw [not_nonempty_iff] at hneX; simp [channelMutualInfoSum_def, miYHat, jointYHat]

end VariationalIdentities

/-! ### First-order `HasDerivAt` calculus for discrete mutual information -/

section MutualInfoCalculus

variable {ιX ιXHat ιY : Type*}

/-- Update a single matrix entry `(x₀, xHat₀)` of `q : ιX → ιXHat → ℝ` to `t : ℝ`. -/
def updateMatrixEntry [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) (t : ℝ) : ιX → ιXHat → ℝ :=
  Function.update q x₀ (Function.update (q x₀) xHat₀ t)

/-- Definitional unfolding of `updateMatrixEntry`. -/
lemma updateMatrixEntry_def [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) (t : ℝ) :
    updateMatrixEntry q x₀ xHat₀ t = Function.update q x₀ (Function.update (q x₀) xHat₀ t) := by
  unfold updateMatrixEntry; rfl

/-- Evaluating `updateMatrixEntry q x₀ xHat₀ t` at `(x₀, xHat₀)` returns `t`. -/
@[simp, grind =] lemma updateMatrixEntry_self [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) (t : ℝ) :
    updateMatrixEntry q x₀ xHat₀ t x₀ xHat₀ = t := by simp [updateMatrixEntry_def]

/-- Evaluating `updateMatrixEntry q x₀ xHat₀ t` at `(x, xHat)` with `x ≠ x₀` returns `q x xHat`. -/
@[simp, grind =] lemma updateMatrixEntry_apply_of_ne_left [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) {x₀ x : ιX} (hx : x ≠ x₀) (xHat₀ xHat : ιXHat) (t : ℝ) :
    updateMatrixEntry q x₀ xHat₀ t x xHat = q x xHat := by simp [updateMatrixEntry_def, hx]

/-- Evaluating `updateMatrixEntry q x₀ xHat₀ t` at `(x, xHat)` with `xHat ≠ xHat₀` returns
`q x xHat`. -/
@[simp, grind =] lemma updateMatrixEntry_apply_of_ne_right [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ x : ιX) {xHat₀ xHat : ιXHat} (hxHat : xHat ≠ xHat₀) (t : ℝ) :
    updateMatrixEntry q x₀ xHat₀ t x xHat = q x xHat := by
  by_cases hx : x = x₀ <;> simp [updateMatrixEntry_def, hx, hxHat]

/-- Updating `(x₀, xHat₀)` to its existing value `q x₀ xHat₀` leaves `q` unchanged. -/
@[simp, grind =] lemma updateMatrixEntry_apply_self_val [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) :
    updateMatrixEntry q x₀ xHat₀ (q x₀ xHat₀) = q := by simp [updateMatrixEntry_def]

private lemma hasDerivAt_log_div {u v : ℝ → ℝ} {u' v' t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) (hu₀ : u t₀ ≠ 0) (hv₀ : v t₀ ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (u t / v t)) (u' / u t₀ - v' / v t₀) t₀ := by
  refine ((Real.hasDerivAt_log (div_ne_zero hu₀ hv₀)).comp t₀ (hu.div hv hv₀)).congr_deriv ?_
  field_simp

private lemma hasDerivAt_linear_mul_log_div {a b c d t₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht₀ : 0 < t₀) (hdenom : 0 < c * t₀ + d) :
    HasDerivAt (fun t ↦ (a * t + b) * Real.log ((a * t + b) / (c * t + d)))
      (a * Real.log ((a * t₀ + b) / (c * t₀ + d)) + a -
        c * ((a * t₀ + b) / (c * t₀ + d))) t₀ := by
  have hv : HasDerivAt (fun t : ℝ ↦ c * t + d) c t₀ := by
    simpa using ((hasDerivAt_id t₀).const_mul c).add_const d
  by_cases ha0 : a = 0
  · subst ha0; by_cases hb0 : b = 0
    · subst hb0; simpa using hasDerivAt_const t₀ (0 : ℝ)
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      simpa using ((hasDerivAt_log_div (hasDerivAt_const t₀ b) hv hb_pos.ne'
        hdenom.ne').const_mul b).congr_deriv (by field_simp; ring)
  · have hu : HasDerivAt (fun t : ℝ ↦ a * t + b) a t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul a).add_const b
    exact (hu.mul (hasDerivAt_log_div hu hv (add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha
      (Ne.symm ha0)) ht₀) hb).ne' hdenom.ne')).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_updateMatrixEntry_entry [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ x : ιX) (xHat₀ xHat : ιXHat) :
    HasDerivAt (fun t ↦ updateMatrixEntry q x₀ xHat₀ t x xHat)
      (if x = x₀ ∧ xHat = xHat₀ then 1 else 0) (q x₀ xHat₀) := by
  by_cases hx : x = x₀ <;> by_cases hxHat : xHat = xHat₀
  · subst hx hxHat; simp_rw [updateMatrixEntry_self]
    simp only [and_self, ↓reduceIte]; exact hasDerivAt_id _
  · subst hx; simpa [hxHat] using hasDerivAt_const (q x xHat₀) (q x xHat)
  · subst hxHat; simpa [hx] using hasDerivAt_const (q x₀ xHat) (q x xHat)
  · simpa [hx, hxHat] using hasDerivAt_const (q x₀ xHat₀) (q x xHat)

private lemma qHat_update_linear [Fintype ιX] [DecidableEq ιX] [DecidableEq ιXHat]
    (pX : ιX → ℝ) (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) (t : ℝ) :
    (∑ x, pX x * updateMatrixEntry q x₀ xHat₀ t x xHat₀) =
      pX x₀ * t + ((∑ x, pX x * q x xHat₀) - pX x₀ * q x₀ xHat₀) := by
  have hsub : (∑ x, pX x * updateMatrixEntry q x₀ xHat₀ t x xHat₀) - (∑ x, pX x * q x xHat₀) =
      pX x₀ * t - pX x₀ * q x₀ xHat₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx]
    · intro hnot; exact absurd (Finset.mem_univ x₀) hnot
  linarith

/-- **First-order derivative of discrete channel mutual information**: for positive `pX` and
positive matrix `q`, differentiating `channelMutualInfoSum pX (updateMatrixEntry q x₀ xHat₀ t)`
at `t = q x₀ xHat₀` yields `pX x₀ * Real.log (q x₀ xHat₀ / channelMarginal pX q xHat₀)`. -/
theorem hasDerivAt_channelMutualInfoSum_entry
    [Fintype ιX] [Fintype ιXHat] [DecidableEq ιX] [DecidableEq ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (x₀ : ιX) (xHat₀ : ιXHat) :
    HasDerivAt (fun t ↦ channelMutualInfoSum pX (updateMatrixEntry q x₀ xHat₀ t))
      (pX x₀ * Real.log (q x₀ xHat₀ / channelMarginal pX q xHat₀)) (q x₀ xHat₀) := by
  simp_rw [channelMutualInfoSum_def, channelMarginal_def]
  let qHat : (ιX → ιXHat → ℝ) → ιXHat → ℝ := fun M xHat ↦ ∑ x, pX x * M x xHat
  have hqHat_pos : ∀ xHat, 0 < qHat q xHat := fun xHat ↦
    Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hq x xHat)) ⟨x₀, Finset.mem_univ x₀⟩
  have hterm : ∀ x xHat,
      HasDerivAt (fun t ↦ pX x * updateMatrixEntry q x₀ xHat₀ t x xHat *
        Real.log (updateMatrixEntry q x₀ xHat₀ t x xHat /
          qHat (updateMatrixEntry q x₀ xHat₀ t) xHat))
        (if xHat = xHat₀ then
          (if x = x₀ then pX x₀ * Real.log (q x₀ xHat₀ / qHat q xHat₀) + pX x₀ else 0) -
            pX x₀ * (pX x * q x xHat₀ / qHat q xHat₀)
        else 0) (q x₀ xHat₀) := fun x xHat ↦ by
    by_cases hxHat : xHat = xHat₀
    · subst hxHat
      let a : ℝ := if x = x₀ then pX x₀ else 0
      let b : ℝ := if x = x₀ then 0 else pX x * q x xHat
      have ha : 0 ≤ a := by by_cases hx : x = x₀ <;> simp [a, hx, (hpX x₀).le]
      have hb : 0 ≤ b := by
        by_cases hx : x = x₀ <;> simp [b, hx, mul_nonneg (hpX x).le (hq x xHat).le]
      have hnum : ∀ t, pX x * updateMatrixEntry q x₀ xHat t x xHat = a * t + b := fun t ↦ by
        by_cases hx : x = x₀ <;> simp [a, b, hx]
      have hden : ∀ t, pX x * qHat (updateMatrixEntry q x₀ xHat t) xHat =
          (pX x * pX x₀) * t + pX x * (qHat q xHat - pX x₀ * q x₀ xHat) := fun t ↦ by
        dsimp only [qHat]; rw [qHat_update_linear]; ring
      have hdenom :
          0 < (pX x * pX x₀) * q x₀ xHat + pX x * (qHat q xHat - pX x₀ * q x₀ xHat) := by
        rw [← hden (q x₀ xHat), updateMatrixEntry_apply_self_val]
        exact mul_pos (hpX x) (hqHat_pos xHat)
      refine ((hasDerivAt_linear_mul_log_div ha hb (hq x₀ xHat) hdenom).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · dsimp only; rw [← hnum t, ← hden t, mul_div_mul_left _ _ (hpX x).ne']
      · rw [← hnum (q x₀ xHat), ← hden (q x₀ xHat), updateMatrixEntry_apply_self_val,
          mul_div_mul_left _ _ (hpX x).ne']
        by_cases hx : x = x₀ <;> simp [a, hx] <;> ring
    · have hconst : (fun t ↦ pX x * updateMatrixEntry q x₀ xHat₀ t x xHat *
          Real.log (updateMatrixEntry q x₀ xHat₀ t x xHat /
            qHat (updateMatrixEntry q x₀ xHat₀ t) xHat)) =
          fun _ ↦ pX x * q x xHat * Real.log (q x xHat / qHat q xHat) := funext fun t ↦ by
        simp_rw [qHat, updateMatrixEntry_apply_of_ne_right q x₀ _ hxHat]
      rw [hconst]; simpa [hxHat] using hasDerivAt_const (q x₀ xHat₀)
        (pX x * q x xHat * Real.log (q x xHat / qHat q xHat))
  refine (HasDerivAt.fun_sum fun x _ ↦
    HasDerivAt.fun_sum fun xHat _ ↦ hterm x xHat).congr_deriv ?_
  rw [Finset.sum_comm, Finset.sum_eq_single xHat₀]
  · simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    have hsum_ratio : ∑ x : ιX, pX x₀ * (pX x * q x xHat₀ / qHat q xHat₀) = pX x₀ := by
      simp_rw [show ∀ x : ιX, pX x₀ * (pX x * q x xHat₀ / qHat q xHat₀) = (pX x₀ / qHat q xHat₀) *
        (pX x * q x xHat₀) from fun x ↦ by ring, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ (hqHat_pos xHat₀).ne'
    rw [hsum_ratio, add_sub_cancel_right]
  · intro xHat _ hxHat; simp [hxHat]
  · intro hnot; exact absurd (Finset.mem_univ xHat₀) hnot

/-- **First-order derivative of downstream mutual information**: for positive `pX`, nonnegative
row-stochastic `pYGivenX`, positive `pY`, and positive `q`, differentiating
`miYHat (updateMatrixEntry q x₀ xHat₀ t)` at `t = q x₀ xHat₀` yields
`pX x₀ * ∑ y, pYGivenX x₀ y * Real.log (jointYHat q xHat₀ y / (qHat q xHat₀ * pY y))`. -/
theorem hasDerivAt_downstreamMutualInfoSum_entry
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_nonneg : ∀ x y, 0 ≤ pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (x₀ : ιX) (xHat₀ : ιXHat) :
    let qHat : (ιX → ιXHat → ℝ) → ιXHat → ℝ := fun M xHat ↦ ∑ x, pX x * M x xHat
    let jointYHat : (ιX → ιXHat → ℝ) → ιXHat → ιY → ℝ := fun M xHat y ↦
      ∑ x, pX x * M x xHat * pYGivenX x y
    let miYHat : (ιX → ιXHat → ℝ) → ℝ := fun M ↦
      ∑ xHat, ∑ y, jointYHat M xHat y * Real.log (jointYHat M xHat y / (qHat M xHat * pY y))
    HasDerivAt (fun t ↦ miYHat (updateMatrixEntry q x₀ xHat₀ t))
      (pX x₀ * ∑ y, pYGivenX x₀ y *
        Real.log (jointYHat q xHat₀ y / (qHat q xHat₀ * pY y))) (q x₀ xHat₀) := by
  intro qHat jointYHat miYHat
  have hqHat_pos : ∀ xHat, 0 < qHat q xHat := fun xHat ↦
    Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hq x xHat)) ⟨x₀, Finset.mem_univ x₀⟩
  have hjoint_lin : ∀ y t, jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat₀ y =
      (pX x₀ * pYGivenX x₀ y) * t +
        (jointYHat q xHat₀ y - pX x₀ * q x₀ xHat₀ * pYGivenX x₀ y) := fun y t ↦ by
    have hsub : jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat₀ y - jointYHat q xHat₀ y =
        (pX x₀ * pYGivenX x₀ y) * t - pX x₀ * q x₀ xHat₀ * pYGivenX x₀ y := by
      dsimp only [jointYHat]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x₀]
      · simp; ring
      · intro x _ hx; simp [hx]
      · intro hnot; exact absurd (Finset.mem_univ x₀) hnot
    linarith
  have hterm : ∀ xHat y,
      HasDerivAt (fun t ↦ jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat y *
        Real.log (jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat y /
          (qHat (updateMatrixEntry q x₀ xHat₀ t) xHat * pY y)))
        (if xHat = xHat₀ then
          pX x₀ * pYGivenX x₀ y * Real.log (jointYHat q xHat₀ y / (qHat q xHat₀ * pY y)) +
            pX x₀ * pYGivenX x₀ y - pX x₀ * (jointYHat q xHat₀ y / qHat q xHat₀)
        else 0) (q x₀ xHat₀) := fun xHat y ↦ by
    by_cases hxHat : xHat = xHat₀
    · subst hxHat
      have hb_nn : 0 ≤ jointYHat q xHat y - pX x₀ * q x₀ xHat * pYGivenX x₀ y := by
        linarith [Finset.single_le_sum (fun x _ ↦ mul_nonneg (mul_nonneg (hpX x).le (hq x xHat).le)
          (hpYGivenX_nonneg x y)) (Finset.mem_univ x₀)]
      have hden : ∀ t, qHat (updateMatrixEntry q x₀ xHat t) xHat * pY y =
          (pX x₀ * pY y) * t + (qHat q xHat - pX x₀ * q x₀ xHat) * pY y := fun t ↦ by
        dsimp only [qHat]; rw [qHat_update_linear]; ring
      have hdenom :
          0 < (pX x₀ * pY y) * q x₀ xHat + (qHat q xHat - pX x₀ * q x₀ xHat) * pY y := by
        rw [← hden (q x₀ xHat), updateMatrixEntry_apply_self_val]
        exact mul_pos (hqHat_pos xHat) (hpY y)
      refine ((hasDerivAt_linear_mul_log_div (mul_nonneg (hpX x₀).le (hpYGivenX_nonneg x₀ y))
        hb_nn (hq x₀ xHat) hdenom).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · dsimp only; rw [hjoint_lin y t, hden t]
      · rw [← hjoint_lin y (q x₀ xHat), ← hden (q x₀ xHat), updateMatrixEntry_apply_self_val]
        have hpY_ne : pY y ≠ 0 := (hpY y).ne'; simp only [↓reduceIte]; field_simp
    · have hconst : (fun t ↦ jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat y *
          Real.log (jointYHat (updateMatrixEntry q x₀ xHat₀ t) xHat y /
            (qHat (updateMatrixEntry q x₀ xHat₀ t) xHat * pY y))) =
          fun _ ↦ jointYHat q xHat y * Real.log (jointYHat q xHat y / (qHat q xHat * pY y)) :=
        funext fun t ↦ by
          simp_rw [jointYHat, qHat, updateMatrixEntry_apply_of_ne_right q x₀ _ hxHat]
      rw [hconst]; simpa [hxHat] using hasDerivAt_const (q x₀ xHat₀)
        (jointYHat q xHat y * Real.log (jointYHat q xHat y / (qHat q xHat * pY y)))
  refine (HasDerivAt.fun_sum fun xHat _ ↦ HasDerivAt.fun_sum fun y _ ↦
    hterm xHat y).congr_deriv ?_
  rw [Finset.sum_eq_single xHat₀]
  · simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hpYGivenX_sum x₀, mul_one]
    have hjoint_sum : ∑ y : ιY, jointYHat q xHat₀ y = qHat q xHat₀ := by
      dsimp only [jointYHat, qHat]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hpYGivenX_sum x, mul_one]
    rw [hjoint_sum, div_self (hqHat_pos xHat₀).ne', mul_one, add_sub_cancel_right]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  · intro xHat _ hxHat; simp [hxHat]
  · intro hnot; exact absurd (Finset.mem_univ xHat₀) hnot

/-- Fréchet differentiability of `channelMutualInfoSum pX` at any positive matrix `q`. -/
theorem differentiableAt_channelMutualInfoSum [Fintype ιX] [Fintype ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) :
    DifferentiableAt ℝ (channelMutualInfoSum pX) q := by
  by_cases hne : Nonempty ιX
  · obtain ⟨x₀⟩ := hne
    have hfun : channelMutualInfoSum pX = fun M ↦
        ∑ x : ιX, ∑ xHat : ιXHat,
          pX x * M x xHat * Real.log (M x xHat / channelMarginal pX M xHat) :=
      funext fun M ↦ channelMutualInfoSum_def pX M
    rw [hfun]
    let entryDiff : ∀ x xHat, DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦ M x xHat) q :=
      fun x xHat ↦ (differentiableAt_pi.1 ((differentiableAt_pi.1 differentiableAt_id) x)) xHat
    refine DifferentiableAt.fun_sum fun x _ ↦ DifferentiableAt.fun_sum fun xHat _ ↦ ?_
    have hqh : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦ channelMarginal pX M xHat) q := by
      simp_rw [channelMarginal_def]
      exact DifferentiableAt.fun_sum fun x' _ ↦ (entryDiff x' xHat).const_mul (pX x')
    have hqh_pos : 0 < channelMarginal pX q xHat := by
      rw [channelMarginal_def]
      exact Finset.sum_pos (fun x' _ ↦ mul_pos (hpX x') (hq x' xHat)) ⟨x₀, Finset.mem_univ x₀⟩
    have hdiv :
        DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦ M x xHat / channelMarginal pX M xHat) q := by
      simp_rw [div_eq_mul_inv]; exact (entryDiff x xHat).mul (hqh.inv hqh_pos.ne')
    exact ((entryDiff x xHat).const_mul (pX x)).mul (hdiv.log (div_pos (hq x xHat) hqh_pos).ne')
  · rw [not_nonempty_iff] at hne
    have huniv : (Finset.univ : Finset ιX) = ∅ := (Finset.univ_eq_empty_iff (α := ιX)).mpr hne
    have hzero : channelMutualInfoSum pX = fun _ ↦ 0 :=
      funext fun (M : ιX → ιXHat → ℝ) ↦ by
        rw [channelMutualInfoSum_def, huniv]
        exact Finset.sum_empty
    rw [hzero]
    exact differentiableAt_const (0 : ℝ)

end MutualInfoCalculus

/-! ### Simplex KKT stationarity and Boltzmann fixed-point characterization -/

section SimplexStationarity

variable {ιX ιXHat : Type*}

/-- **Row multiplier from row-constant derivatives**: if `g : ιX → ιXHat → ℝ` is constant along
every row `x`, then there exists `r : ιX → ℝ` such that `g x xHat + r x = 0` for all `x, xHat`. -/
theorem exists_rowMultiplier_of_zeroSumDeriv
    {g : ιX → ιXHat → ℝ} (hg : ∀ x xHat₁ xHat₂, g x xHat₁ = g x xHat₂) :
    ∃ r : ιX → ℝ, ∀ x xHat, g x xHat + r x = 0 := by
  by_cases hne : Nonempty ιXHat
  · refine ⟨fun x ↦ - g x (Classical.arbitrary ιXHat), fun x xHat ↦ ?_⟩
    rw [hg x xHat (Classical.arbitrary ιXHat), add_neg_cancel]
  · exact ⟨fun _ ↦ 0, fun _ xHat ↦ False.elim (hne ⟨xHat⟩)⟩

/-- **Interior simplex local minimizer KKT stationarity**: if `F : (ιX → ιXHat → ℝ) → ℝ` is
differentiable at an interior row-stochastic matrix `q` (`0 < q` and `∑ xHat, q x xHat = 1`)
with partial derivatives `g x xHat`, and `q` is a local minimizer of `F` on the open row-simplex
`{M | (∀ x xHat, 0 < M x xHat) ∧ (∀ x, ∑ xHat, M x xHat = 1)}`, then there exists a row
multiplier `r : ιX → ℝ` such that `g x xHat + r x = 0` for all `x, xHat`. -/
theorem exists_rowMultiplier_of_isLocalMin_simplex
    [Finite ιX] [Fintype ιXHat] [DecidableEq ιX] [DecidableEq ιXHat]
    {F : (ιX → ιXHat → ℝ) → ℝ} {g : ιX → ιXHat → ℝ} {q : ιX → ιXHat → ℝ}
    (hq_pos : ∀ x xHat, 0 < q x xHat) (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    (hF_diff : DifferentiableAt ℝ F q)
    (hF_deriv : ∀ x xHat,
      HasDerivAt (fun t ↦ F (updateMatrixEntry q x xHat t)) (g x xHat) (q x xHat))
    (hmin : ∀ᶠ M in 𝓝 q,
      (∀ x xHat, 0 < M x xHat) → (∀ x, ∑ xHat, M x xHat = 1) → F q ≤ F M) :
    ∃ r : ιX → ℝ, ∀ x xHat, g x xHat + r x = 0 := by
  have : Fintype ιX := Fintype.ofFinite ιX
  refine exists_rowMultiplier_of_zeroSumDeriv fun x xHat₁ xHat₂ ↦ ?_
  by_cases h12 : xHat₁ = xHat₂
  · subst h12; rfl
  · let e : ιX → ιXHat → ℝ := fun x' xHat' ↦ if x' = x ∧ xHat' = xHat₁ then 1 else 0
    let f : ιX → ιXHat → ℝ := fun x' xHat' ↦ if x' = x ∧ xHat' = xHat₂ then 1 else 0
    let v : ιX → ιXHat → ℝ := e - f; let γ : ℝ → (ιX → ιXHat → ℝ) := fun t ↦ q + t • v
    have hγ_zero : γ 0 = q := by simp [γ]
    have hγ_deriv : HasDerivAt γ v 0 := by
      convert (hasDerivAt_const (0 : ℝ) q).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> [rfl; simp]
    have hFγ : HasDerivAt (fun t ↦ F (γ t)) (fderiv ℝ F q v) 0 := by
      simpa [hγ_zero, Function.comp_def] using
        (show DifferentiableAt ℝ F (γ 0) by
          rw [hγ_zero]; exact hF_diff).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have hopen_pos : ∀ᶠ M : ιX → ιXHat → ℝ in 𝓝 q, ∀ x' xHat', 0 < M x' xHat' := by
      rw [eventually_all]; intro x'; rw [eventually_all]; intro xHat'
      exact (continuous_apply xHat' |>.comp (continuous_apply x') |>.continuousAt).eventually
        (Ioi_mem_nhds (hq_pos x' xHat'))
    have hmin_γ : IsLocalMin (fun t ↦ F (γ t)) 0 := by
      have hU : ∀ᶠ M in 𝓝 (γ 0), (∀ x' xHat', 0 < M x' xHat') →
          (∀ x', ∑ xHat', M x' xHat' = 1) → F (γ 0) ≤ F M := by rw [hγ_zero]; exact hmin
      have hopen0 : ∀ᶠ M : ιX → ιXHat → ℝ in 𝓝 (γ 0), ∀ x' xHat', 0 < M x' xHat' := by
        rw [hγ_zero]; exact hopen_pos
      refine ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous γ).tendsto 0 |>.eventually (hU.and hopen0)).mono fun t ⟨hF_le, hpos⟩ ↦
        hF_le hpos fun x' ↦ ?_
      by_cases hx' : x' = x
      · subst hx'
        have hv_sum : ∑ xHat', v x' xHat' = 0 := by simp [v, e, f, Finset.sum_sub_distrib]
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum x', hv_sum]
      · simp [show ∀ xHat', v x' xHat' = 0 from fun xHat' ↦ by simp [v, e, f, hx'], hq_sum x']
    have hderiv_zero : fderiv ℝ F q v = 0 := hmin_γ.hasDerivAt_eq_zero hFγ
    have hpartial : ∀ xHat', fderiv ℝ F q (fun y z ↦ if y = x ∧ z = xHat' then 1 else 0) =
        g x xHat' := fun xHat' ↦ by
      let b : ιX → ιXHat → ℝ := fun y z ↦ if y = x ∧ z = xHat' then 1 else 0
      let g_line : ℝ → (ιX → ιXHat → ℝ) := fun t ↦ q + (t - q x xHat') • b
      have hupd : ∀ t, updateMatrixEntry q x xHat' t = g_line t := fun t ↦ by
        ext y z; by_cases hy : y = x <;> by_cases hz : z = xHat' <;> simp [g_line, b, hy, hz]
      have hline : HasDerivAt g_line b (q x xHat') := by
        convert (hasDerivAt_const (q x xHat') q).add
          (((hasDerivAt_id (q x xHat')).sub_const (q x xHat')).smul_const b) using 1 <;> [rfl; simp]
      have hg0 : g_line (q x xHat') = q := by simp [g_line]
      have hcomp0 : HasDerivAt (F ∘ g_line) (fderiv ℝ F q b) (q x xHat') := by
        simpa [hg0] using (show DifferentiableAt ℝ F (g_line (q x xHat')) by
          rw [hg0]; exact hF_diff).hasFDerivAt.comp_hasDerivAt (q x xHat') hline
      exact (by
        simp_rw [hupd]
        exact hcomp0 : HasDerivAt (fun t ↦ F (updateMatrixEntry q x xHat' t))
          (fderiv ℝ F q b) (q x xHat')).unique (hF_deriv x xHat')
    linarith [show fderiv ℝ F q v = g x xHat₁ - g x xHat₂ by
      rw [show v = e - f from rfl, map_sub, hpartial xHat₁, hpartial xHat₂]]

/-- **Boltzmann fixed-point characterization of interior Rate–Distortion minimizers**:
if `q > 0` is an interior local minimizer of the Rate–Distortion Lagrangian
`M ↦ channelMutualInfoSum pX M + βRate * ∑ x, ∑ xHat, pX x * M x xHat * d x xHat` on the open
row-simplex, then `q` coincides with the Gibbs–Boltzmann channel
`gibbsChannel (channelMarginal pX q) βRate d`. -/
theorem gibbsChannel_eq_of_isLocalMin_rateDistortion
    [Fintype ιX] [Fintype ιXHat] {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (d : ιX → ιXHat → ℝ) (βRate : ℝ) {q : ιX → ιXHat → ℝ}
    (hq_pos : ∀ x xHat, 0 < q x xHat) (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    (hmin : ∀ᶠ M in 𝓝 q, (∀ x xHat, 0 < M x xHat) → (∀ x, ∑ xHat, M x xHat = 1) →
      channelMutualInfoSum pX q + βRate * ∑ x, ∑ xHat, pX x * q x xHat * d x xHat ≤
        channelMutualInfoSum pX M + βRate * ∑ x, ∑ xHat, pX x * M x xHat * d x xHat) :
    q = gibbsChannel (channelMarginal pX q) βRate d := by
  classical
  let F : (ιX → ιXHat → ℝ) → ℝ := fun M ↦
    channelMutualInfoSum pX M + βRate * ∑ x, ∑ xHat, pX x * M x xHat * d x xHat
  let g : ιX → ιXHat → ℝ := fun x xHat ↦
    pX x * (Real.log (q x xHat / channelMarginal pX q xHat) + βRate * d x xHat)
  let entryDiff : ∀ x xHat, DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦ M x xHat) q :=
    fun x xHat ↦ (differentiableAt_pi.1 ((differentiableAt_pi.1 differentiableAt_id) x)) xHat
  have hdist_diff : DifferentiableAt ℝ
      (fun M : ιX → ιXHat → ℝ ↦ βRate * ∑ x, ∑ xHat, pX x * M x xHat * d x xHat) q :=
    (DifferentiableAt.fun_sum fun x _ ↦ DifferentiableAt.fun_sum fun xHat _ ↦
      ((entryDiff x xHat).const_mul (pX x)).mul_const (d x xHat)).const_mul βRate
  have hF_deriv : ∀ x xHat,
      HasDerivAt (fun t ↦ F (updateMatrixEntry q x xHat t)) (g x xHat) (q x xHat) := fun x xHat ↦ by
    have hmi := hasDerivAt_channelMutualInfoSum_entry hpX hq_pos x xHat; have hs : HasDerivAt
        (fun t ↦ ∑ x', ∑ xHat', pX x' * updateMatrixEntry q x xHat t x' xHat' * d x' xHat')
        (∑ x', ∑ xHat', pX x' * (if x' = x ∧ xHat' = xHat then 1 else 0) * d x' xHat')
        (q x xHat) :=
      HasDerivAt.fun_sum fun x' _ ↦ HasDerivAt.fun_sum fun xHat' _ ↦
        ((hasDerivAt_updateMatrixEntry_entry q x x' xHat xHat').const_mul (pX x')).mul_const
          (d x' xHat')
    have hsum_val : (∑ x', ∑ xHat',
        pX x' * (if x' = x ∧ xHat' = xHat then 1 else 0) * d x' xHat') = pX x * d x xHat := by
      rw [Finset.sum_eq_single x, Finset.sum_eq_single xHat] <;> simp_all
    refine (hmi.add ((hs.congr_deriv hsum_val).const_mul βRate)).congr_deriv ?_
    dsimp only [g, channelMarginal]; ring
  ext x xHat
  obtain ⟨r, hr⟩ := exists_rowMultiplier_of_isLocalMin_simplex hq_pos hq_sum
    ((differentiableAt_channelMutualInfoSum hpX hq_pos).add hdist_diff) hF_deriv hmin
  have hmarg_pos : ∀ xHat', 0 < channelMarginal pX q xHat' := fun xHat' ↦
    Finset.sum_pos (fun x' _ ↦ mul_pos (hpX x') (hq_pos x' xHat')) ⟨x, Finset.mem_univ x⟩
  have hq_exp : ∀ xHat', q x xHat' =
      Real.exp (- r x / pX x) * (channelMarginal pX q xHat' * Real.exp (- βRate * d x xHat')) :=
    fun xHat' ↦ by
      have h0 := hr x xHat'; dsimp only [g] at h0; have hpX_ne : pX x ≠ 0 := (hpX x).ne'
      have hlog :
          Real.log (q x xHat' / channelMarginal pX q xHat') = - r x / pX x - βRate * d x xHat' :=
        by rw [add_eq_zero_iff_eq_neg] at h0; rw [← h0]; field_simp; ring
      have hdiv : q x xHat' / channelMarginal pX q xHat' =
          Real.exp (- r x / pX x) * Real.exp (- βRate * d x xHat') := by
        rw [← Real.exp_add,
          show - r x / pX x + - βRate * d x xHat' = - r x / pX x - βRate * d x xHat' by ring,
          ← hlog, Real.exp_log (div_pos (hq_pos x xHat') (hmarg_pos xHat'))]
      rw [div_eq_iff (hmarg_pos xHat').ne'] at hdiv; rw [hdiv]; ring
  have hZ : ∑ xHat', channelMarginal pX q xHat' * Real.exp (- βRate * d x xHat') =
      (Real.exp (- r x / pX x))⁻¹ := eq_inv_of_mul_eq_one_right (by
    have hsum1 := hq_sum x; simp_rw [hq_exp, ← Finset.mul_sum] at hsum1; exact hsum1)
  rw [gibbsChannel_def, hZ, div_inv_eq_mul, mul_comm, hq_exp xHat]

end SimplexStationarity

/-! ### Non-vacuity witness on `Bool × Bool` -/

section Witnesses

/-- **Non-vacuity witness on `Bool × Bool`**: for Hamming distortion `d` on `Bool`, uniform
reference distribution `r = 1/2`, and `lam = 1`, the uniform non-Boltzmann channel `q = 1/2`
strictly exceeds `gibbsChannel r lam⁻¹ d` in penalized KL-distortion objective for every
`x : Bool`, while `gibbsChannel r lam⁻¹ d` attains exact equality with `- lam * Real.log Z`. -/
theorem exists_bool_gibbsChannel_minimizer :
    ∃ (r : Bool → ℝ) (lam : ℝ) (d : Bool → Bool → ℝ) (q : Bool → Bool → ℝ),
      (∀ xHat, 0 < r xHat) ∧ (∑ xHat, r xHat = 1) ∧ 0 < lam ∧
      (∀ x xHat, 0 ≤ q x xHat) ∧ (∀ x, ∑ xHat, q x xHat = 1) ∧
      q ≠ gibbsChannel r lam⁻¹ d ∧
      (∀ x,
        ∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
            lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r <
          ∑ xHat, q x xHat * d x xHat + lam * discreteKLDiv (q x) r) ∧
      (∀ x,
        ∑ xHat, gibbsChannel r lam⁻¹ d x xHat * d x xHat +
            lam * discreteKLDiv (gibbsChannel r lam⁻¹ d x) r =
          - lam * Real.log (∑ xHat, r xHat * Real.exp (- lam⁻¹ * d x xHat))) := by
  let r : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹; let lam : ℝ := 1
  let d : Bool → Bool → ℝ := fun x xHat ↦ if x = xHat then 0 else 1
  let q : Bool → Bool → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  have hr_pos : ∀ xHat, 0 < r xHat := fun _ ↦ by norm_num
  have hq_nn : ∀ x xHat, 0 ≤ q x xHat := fun _ _ ↦ by norm_num
  have hq_sum : ∀ x, ∑ xHat, q x xHat = 1 := fun _ ↦ by simp [q]
  have hne_row : ∀ x, q x ≠ gibbsChannel r lam⁻¹ d x := fun x hrow ↦ by
    have heq := (congrFun hrow false).symm.trans (congrFun hrow true)
    rw [gibbsChannel_def, gibbsChannel_def] at heq
    have hZ_pos : 0 < ∑ xHat' : Bool, r xHat' * Real.exp (- lam⁻¹ * d x xHat') :=
      Finset.sum_pos (fun xHat' _ ↦ mul_pos (hr_pos xHat') (Real.exp_pos _)) Finset.univ_nonempty
    have hnum := mul_right_cancel₀ hZ_pos.ne' ((div_eq_div_iff hZ_pos.ne' hZ_pos.ne').1 heq)
    have hexp_eq : Real.exp (- lam⁻¹ * d x false) = Real.exp (- lam⁻¹ * d x true) :=
      mul_left_cancel₀ (by norm_num [r] : r false ≠ 0) (by simpa [r] using hnum)
    have hd_eq : d x false = d x true := by have := Real.exp_injective hexp_eq; linarith
    cases x <;> simp [d] at hd_eq
  refine ⟨r, lam, d, q, hr_pos, by simp [r], by norm_num, hq_nn, hq_sum,
    fun hmat ↦ hne_row false (congrFun hmat false),
    fun x ↦ gibbsChannel_lt_klDiv_add_expectedDistortion_of_ne
      (hq_nn x) (hq_sum x) hr_pos d x (by norm_num) (hne_row x),
    fun x ↦ gibbsChannel_klDiv_add_expectedDistortion_eq hr_pos d x (by norm_num)⟩

end Witnesses

end InformationTheory

end
