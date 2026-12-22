module

public import PaperLib.Analysis.WalshSeries.DyadicAtom

/-!
# Atomic Synthesis, Predictable Stopping-Time Decomposition, and $H_p(G)$ Characterization

Atomic synthesis and Weisz's atomic decomposition for dyadic Hardy spaces $H_p(G)$
($0 < p \le 1$) on the Cantor dyadic group $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$:

1. **$\ell^p \hookrightarrow \ell^1$ & atomic synthesis**:
   `MeasureTheory.summable_abs_of_summable_rpow` and `atomicMartingale` synthesize a dyadic
   martingale in $H_p(G)$ from simple dyadic $p$-atoms and $\ell^p$ weights with sharp constant
   $C_p = 1$.
2. **Predictable stopping-time decomposition & Weisz characterization**: via the predictable
   stopping times `MeasureTheory.DyadicMartingale.predictableStoppingTime`, bounded $L^2$
   stopped-martingale limits, and a dyadic layer-cake measure estimate, every $F \in H_p(G)$
   admits an atomic decomposition with $\sum_k |\mu_k|^p \le C_p \|F\|_{H_p}^p$, yielding
   `MeasureTheory.DyadicMartingale.memHardy_iff_exists_atomic_decomp` and two-sided infimum
   quasinorm equivalence `MeasureTheory.DyadicMartingale.exists_atomic_sInf_bounds`.

## Main declarations

* `MeasureTheory.summable_abs_of_summable_rpow`,
  `MeasureTheory.DyadicMartingale.atomicMartingale`,
  `MeasureTheory.DyadicMartingale.memHardy_atomicMartingale`,
  `MeasureTheory.DyadicMartingale.hardyENNorm_atomicMartingale_rpow_le`,
  `MeasureTheory.DyadicMartingale.predictableStoppingTime`,
  `MeasureTheory.DyadicMartingale.exists_atomic_decomp_of_memHardy`,
  `MeasureTheory.DyadicMartingale.memHardy_iff_exists_atomic_decomp`,
  `MeasureTheory.DyadicMartingale.atomicENNorm`,
  `MeasureTheory.DyadicMartingale.exists_atomic_sInf_bounds`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### 1. $\ell^p \hookrightarrow \ell^1$ Embeddings and ENNReal $p$-Subadditivity -/

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ k ∈ s, u k) ^ p ≤ ∑ k ∈ s, u k ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right ih _)

private lemma ennreal_tsum_rpow_le {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑' k, u k) ^ p ≤ ∑' k, u k ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp]
  exact iSup_le fun s ↦ (finset_sum_rpow_le_sum_rpow s u hp hp1).trans (sum_le_tsum s)

private lemma finset_sum_abs_le_rpow {ι : Type*} {μ_seq : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) (s : Finset ι) :
    ∑ k ∈ s, |μ_seq k| ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p) := by
  have hsum_nn : 0 ≤ ∑' k, |μ_seq k| ^ p := tsum_nonneg fun _ ↦ by positivity
  have h1 : (∑ k ∈ s, ENNReal.ofReal |μ_seq k|) ^ p ≤
      ENNReal.ofReal (∑' k, |μ_seq k| ^ p) := by
    refine (finset_sum_rpow_le_sum_rpow s _ hp hp1).trans ?_
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hμ.sum_le_tsum s fun _ _ ↦ by positivity)
  have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg hsum_nn (one_div_nonneg.mpr hp.le)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsum_nn _)).mp h2

/-- Embedding $\ell^p \hookrightarrow \ell^1$ for $0 < p \le 1$: if $\sum_k |\mu_k|^p < \infty$,
then $\sum_k |\mu_k| < \infty$. -/
theorem summable_abs_of_summable_rpow {ι : Type*} {μ_seq : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) : Summable (fun k ↦ |μ_seq k|) :=
  summable_of_sum_le (fun _ ↦ abs_nonneg _) (finset_sum_abs_le_rpow hp hp1 hμ)

/-- Quantitative $\ell^p \hookrightarrow \ell^1$ bound $\sum_k |\mu_k| \le (\sum_k |\mu_k|^p)^{1/p}$
for $0 < p \le 1$. -/
theorem tsum_abs_le_tsum_rpow_one_div {ι : Type*} {μ_seq : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) :
    ∑' k, |μ_seq k| ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p) :=
  (summable_abs_of_summable_rpow hp hp1 hμ).tsum_le_of_sum_le (finset_sum_abs_le_rpow hp hp1 hμ)

namespace DyadicMartingale

/-! ### 2. Atomic Synthesis and Sharp Constant-$1$ Upper Bound -/

/-- Pointwise absolute summability of $\sum_{k=0}^\infty \mu_k (S_{2^n} a_k)(x)$ for any sequence of
simple dyadic $p$-atoms ($0 < p \le 1$) and $\ell^p$ weights $(\mu_k)$. -/
theorem summable_abs_mul_walshPartialSum_two_pow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) (n : ℕ) (x : CantorGroup) :
    Summable (fun k ↦ |μ_seq k * walshPartialSum (2 ^ n) (a k) x|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((ha k).abs_walshPartialSum_two_pow_le hp n x)
        (abs_nonneg _))
    ((summable_abs_of_summable_rpow hp hp1 hμ).mul_right ((2 : ℝ) ^ ((n : ℝ) / p)))

/-- Pointwise summability of $\sum_{k=0}^\infty \mu_k (S_{2^n} a_k)(x)$ for simple dyadic $p$-atoms
($0 < p \le 1$) and $\ell^p$ weights. -/
theorem summable_mul_walshPartialSum_two_pow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) (n : ℕ) (x : CantorGroup) :
    Summable (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) :=
  (summable_abs_mul_walshPartialSum_two_pow hp hp1 ha hμ n x).of_abs

private lemma measurable_atomicSeq_aux {a : ℕ → CantorGroup → ℝ} {μ_seq : ℕ → ℝ} (n : ℕ) :
    Measurable[dyadicMeasurableSpace n]
      (fun x ↦ ∑' k, μ_seq k * walshPartialSum (2 ^ n) (a k) x) :=
  measurable_dyadicMeasurableSpace_iff.mpr fun _ _ hy ↦ tsum_congr fun k ↦ by
    rw [← dyadicCondExp_def, dyadicCondExp_const_on_dyadicCylinder n (a k) hy]

/-- Synthesized dyadic martingale $F_n(x) = \sum_{k=0}^\infty \mu_k (S_{2^n} a_k)(x)$ associated to
a sequence of simple dyadic $p$-atoms $(a_k)$ and $\ell^p$ weights $(\mu_k)$ ($0 < p \le 1$). -/
noncomputable def atomicMartingale {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) : DyadicMartingale where
  toSeq n x := ∑' k, μ_seq k * walshPartialSum (2 ^ n) (a k) x
  measurable_level := measurable_atomicSeq_aux
  condExp_eq {n m} hnm := by
    ext x
    have hmeas_m : Measurable[dyadicMeasurableSpace m]
        (fun y ↦ ∑' k, μ_seq k * walshPartialSum (2 ^ m) (a k) y) := measurable_atomicSeq_aux m
    rw [dyadicCondExp_eq_two_pow_mul_setIntegral n
      (integrable_of_measurable_dyadicMeasurableSpace hmeas_m) x]
    have hsum1 := summable_abs_of_summable_rpow hp hp1 hμ
    have htsum_ne_top : (∑' k, ∫⁻ y in dyadicCylinder n x,
        ‖μ_seq k * walshPartialSum (2 ^ m) (a k) y‖ₑ ∂cantorMeasure) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (ENNReal.ofReal_ne_top (r := ∑' k, |μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p))) ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum1.mul_right _)]
      refine tsum_le_tsum fun k ↦ ?_
      calc ∫⁻ y in dyadicCylinder n x, ‖μ_seq k * walshPartialSum (2 ^ m) (a k) y‖ₑ ∂cantorMeasure
          ≤ ∫⁻ _, ENNReal.ofReal (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)) ∂cantorMeasure := by
            refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
            rw [Real.eNorm_eq_ofReal_abs, abs_mul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left ((ha k).abs_walshPartialSum_two_pow_le hp m y)
                (abs_nonneg _))
        _ = ENNReal.ofReal (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)) := by simp
    rw [integral_tsum (fun k ↦ ((measurable_walshPartialSum _ _).const_mul _).aestronglyMeasurable)
      htsum_ne_top, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ n), mul_assoc,
      ← dyadicCondExp_eq_two_pow_mul_setIntegral n (integrable_walshPartialSum _ _) x,
      ← dyadicCondExp_def, dyadicCondExp_dyadicCondExp, min_eq_left hnm, dyadicCondExp_def]

/-- Evaluation of `DyadicMartingale.atomicMartingale`. -/
@[simp, grind =] theorem atomicMartingale_apply {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) (n : ℕ) (x : CantorGroup) :
    atomicMartingale hp hp1 ha hμ n x = ∑' k, μ_seq k * walshPartialSum (2 ^ n) (a k) x := by rfl

/-- Levelwise `HasSum` expansion of `atomicMartingale`. -/
theorem hasSum_atomicMartingale {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) (n : ℕ) (x : CantorGroup) :
    HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x)
      (atomicMartingale hp hp1 ha hμ n x) :=
  (summable_mul_walshPartialSum_two_pow hp hp1 ha hμ n x).hasSum

/-- Any dyadic martingale whose levels are pointwise sums $\sum_k \mu_k S_{2^n} a_k$ coincides with
`atomicMartingale`. -/
theorem eq_atomicMartingale_of_hasSum {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) :
    F = atomicMartingale hp hp1 ha hμ := by
  ext n x; exact (hF n x).tsum_eq.symm

/-- Sharp upper $H_p$ synthesis bound $\|F\|_{H_p}^p \le \sum_{k=0}^\infty |\mu_k|^p$ ($C_p = 1$)
for `atomicMartingale` ($0 < p \le 1$). -/
theorem hardyENNorm_atomicMartingale_rpow_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) :
    (atomicMartingale hp hp1 ha hμ).hardyENNorm p ^ p ≤
      ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) := by
  let M := atomicMartingale hp hp1 ha hμ
  have hmax : ∀ x, M.maximalFun x ≤
      ∑' k, ‖μ_seq k‖ₑ * (regular (a k)).maximalFun x := fun x ↦ by
    rw [maximalFun_def]
    refine iSup_le fun n ↦ ?_
    have habs := summable_abs_mul_walshPartialSum_two_pow hp hp1 ha hμ n x
    have hle_real : |M n x| ≤ ∑' k, |μ_seq k * walshPartialSum (2 ^ n) (a k) x| := by
      have hts := (hasSum_atomicMartingale hp hp1 ha hμ n x).tsum_eq
      change ‖M n x‖ ≤ ∑' k, ‖μ_seq k * walshPartialSum (2 ^ n) (a k) x‖
      rw [← hts]
      exact norm_tsum_le_tsum_norm habs
    calc ‖M n x‖ₑ
        = ENNReal.ofReal |M n x| := Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (∑' k, |μ_seq k * walshPartialSum (2 ^ n) (a k) x|) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ∑' k, ENNReal.ofReal |μ_seq k * walshPartialSum (2 ^ n) (a k) x| :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs
      _ ≤ ∑' k, ‖μ_seq k‖ₑ * (regular (a k)).maximalFun x := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← Real.eNorm_eq_ofReal_abs, eNorm_mul, ← dyadicCondExp_def, ← regular_apply]
          exact mul_le_mul_of_nonneg_left ((regular (a k)).le_maximalFun n x) zero_le
  rw [M.hardyENNorm_rpow_eq_lintegral hp]
  calc ∫⁻ x, M.maximalFun x ^ p ∂cantorMeasure
      ≤ ∫⁻ x, (∑' k, (‖μ_seq k‖ₑ * (regular (a k)).maximalFun x) ^ p) ∂cantorMeasure := by
        refine lintegral_mono fun x ↦
          (ENNReal.rpow_le_rpow (hmax x) hp.le).trans (ennreal_tsum_rpow_le _ hp hp1)
    _ = ∑' k, ∫⁻ x, (‖μ_seq k‖ₑ * (regular (a k)).maximalFun x) ^ p ∂cantorMeasure :=
        lintegral_tsum fun k ↦
          ((regular (a k)).measurable_maximalFun.const_mul _).pow_const p |>.aemeasurable
    _ ≤ ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) := by
        refine tsum_le_tsum fun k ↦ ?_
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [lintegral_const_mul _ ((regular (a k)).measurable_maximalFun.pow_const p),
          ← (regular (a k)).hardyENNorm_rpow_eq_lintegral hp, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        have hreg := ENNReal.rpow_le_rpow ((ha k).hardyENNorm_regular_le hp) hp.le
        rw [ENNReal.one_rpow] at hreg
        exact (mul_le_mul_of_nonneg_left hreg zero_le).trans_eq (mul_one _)

/-- Every `atomicMartingale` ($0 < p \le 1$) belongs to $H_p(G)$. -/
theorem memHardy_atomicMartingale {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) :
    (atomicMartingale hp hp1 ha hμ).MemHardy p := by
  rw [memHardy_iff]
  have hrpow : (atomicMartingale hp hp1 ha hμ).hardyENNorm p ^ p < ⊤ := by
    refine (hardyENNorm_atomicMartingale_rpow_le hp hp1 ha hμ).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ]
    exact ENNReal.ofReal_lt_top
  exact lt_top_iff_ne_top.mpr fun htop ↦ (htop ▸ ENNReal.top_rpow_of_pos hp ▸ hrpow).false

/-- Real-valued $p$-th power synthesis bound $\|F\|_{H_p}^p \le \sum_{k=0}^\infty |\mu_k|^p$ for any
dyadic martingale represented by simple $p$-atoms ($0 < p \le 1$). -/
theorem hardyNorm_rpow_le_of_hasSum {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) :
    F.hardyNorm p ^ p ≤ ∑' k, |μ_seq k| ^ p := by
  rw [eq_atomicMartingale_of_hasSum hp hp1 ha hμ hF]
  have hmem := memHardy_atomicMartingale hp hp1 ha hμ
  have hle := hardyENNorm_atomicMartingale_rpow_le hp hp1 ha hμ
  rw [← ofReal_hardyNorm hmem,
    ENNReal.ofReal_rpow_of_nonneg (by rw [hardyNorm_def]; positivity) hp.le,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp hle

/-! ### 3. Predictable Stopping Times and $L^2$ Stopped-Martingale Limits -/

private lemma siblingMax_const_on_dyadicCylinder (G : DyadicMartingale) (n : ℕ)
    {x y : CantorGroup} (hy : y ∈ dyadicCylinder n x) :
    max |G (n + 1) y| |G (n + 1) (y + cantorBitVec n)| =
      max |G (n + 1) x| |G (n + 1) (x + cantorBitVec n)| := by
  rcases dyadicCylinder_succ_eq_union n x ▸ hy with hy1 | hy2
  · have hy1' : y + cantorBitVec n ∈ dyadicCylinder (n + 1) (x + cantorBitVec n) :=
      mem_dyadicCylinder.mpr fun j hj ↦ by simp [mem_dyadicCylinder.mp hy1 j hj]
    rw [G.const_on_dyadicCylinder (n + 1) hy1, G.const_on_dyadicCylinder (n + 1) hy1']
  · have hy2' : y + cantorBitVec n ∈ dyadicCylinder (n + 1) x :=
      mem_dyadicCylinder.mpr fun j hj ↦ by
        have h := congrArg (· + cantorBitVec n j) (mem_dyadicCylinder.mp hy2 j hj)
        have h2 : cantorBitVec n j + cantorBitVec n j = 0 := CharTwo.add_self_eq_zero _
        simpa [Pi.add_apply, add_assoc, h2] using h
    rw [G.const_on_dyadicCylinder (n + 1) hy2, G.const_on_dyadicCylinder (n + 1) hy2', max_comm]

/-- Predictable dyadic stopping time $\nu_k(x) = \inf\{n \in \mathbb{N} : \max(|G_{n+1}(x)|,
|G_{n+1}(x + e_n)|) > 2^k\}$ ($\inf \emptyset = \infty$) at threshold $2^k$ ($k \in \mathbb{Z}$). -/
noncomputable def predictableStoppingTime (k : ℤ) (G : DyadicMartingale) (x : CantorGroup) : ℕ∞ :=
  by
  classical
  exact if h : ∃ n : ℕ, (2 : ℝ) ^ k < max |G (n + 1) x| |G (n + 1) (x + cantorBitVec n)|
    then (Nat.find h : ℕ∞) else ⊤

/-- Definitional formula for `DyadicMartingale.predictableStoppingTime`. -/
theorem predictableStoppingTime_def (k : ℤ) (G : DyadicMartingale) (x : CantorGroup) :
    G.predictableStoppingTime k x = by
      classical
      exact if h : ∃ n : ℕ, (2 : ℝ) ^ k < max |G (n + 1) x| |G (n + 1) (x + cantorBitVec n)|
        then (Nat.find h : ℕ∞) else ⊤ := by rfl

/-- `G.predictableStoppingTime k` is a dyadic stopping time for every $k \in \mathbb{Z}$. -/
theorem isDyadicStoppingTime_predictableStoppingTime (k : ℤ) (G : DyadicMartingale) :
    IsDyadicStoppingTime (G.predictableStoppingTime k) := by
  classical
  refine (isDyadicStoppingTime_def _).mpr fun n ↦ measurableSet_dyadicMeasurableSpace_iff.mpr ?_
  intro x hx y hy
  have hmax_eq : ∀ m ≤ n,
      max |G (m + 1) y| |G (m + 1) (y + cantorBitVec m)| =
        max |G (m + 1) x| |G (m + 1) (x + cantorBitVec m)| := fun m hm ↦
    siblingMax_const_on_dyadicCylinder G m (dyadicCylinder_anti x hm hy)
  change G.predictableStoppingTime k x = n at hx
  change G.predictableStoppingTime k y = n
  rw [predictableStoppingTime_def] at hx ⊢
  split_ifs at hx with hex
  · have hfind_eq : Nat.find hex = n := ENat.natCast_inj.mp hx
    have hexy : ∃ m : ℕ, (2 : ℝ) ^ k < max |G (m + 1) y| |G (m + 1) (y + cantorBitVec m)| :=
      ⟨n, by rw [hmax_eq n le_rfl]; exact hfind_eq ▸ Nat.find_spec hex⟩
    have hle_n : Nat.find hexy ≤ n :=
      Nat.find_min' hexy (by rw [hmax_eq n le_rfl]; exact hfind_eq ▸ Nat.find_spec hex)
    have hge_n : n ≤ Nat.find hexy := by
      by_contra! hlt
      have hspec_y := Nat.find_spec hexy
      rw [hmax_eq _ hlt.le] at hspec_y
      exact Nat.find_min hex (hfind_eq.symm ▸ hlt) hspec_y
    rw [dite_eq_left hexy, ENat.natCast_inj]
    exact le_antisymm hle_n hge_n
  · exact (ENat.top_ne_natCast n hx).elim

/-- Threshold monotonicity $\nu_k(x) \le \nu_{k + 1}(x)$ of `predictableStoppingTime`. -/
theorem predictableStoppingTime_le_succ (k : ℤ) (G : DyadicMartingale) (x : CantorGroup) :
    G.predictableStoppingTime k x ≤ G.predictableStoppingTime (k + 1) x := by
  classical
  rw [predictableStoppingTime_def, predictableStoppingTime_def]
  by_cases hex1 : ∃ n : ℕ, (2 : ℝ) ^ (k + 1) < max |G (n + 1) x| |G (n + 1) (x + cantorBitVec n)|
  · have hlt_pow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := zpow_lt_zpow_right₀ one_lt_two (by omega)
    have hex0 : ∃ n : ℕ, (2 : ℝ) ^ k < max |G (n + 1) x| |G (n + 1) (x + cantorBitVec n)| :=
      ⟨Nat.find hex1, hlt_pow.trans (Nat.find_spec hex1)⟩
    rw [dite_eq_left hex0, dite_eq_left hex1, ENat.natCast_le_natCast]
    exact Nat.find_min' hex0 (hlt_pow.trans (Nat.find_spec hex1))
  · rw [dite_eq_right hex1]; exact le_top

/-- Uniform $L^\infty$ bound $|G^{\nu_k}_n(x)| \le 2^k$ on the stopped martingale when $G_0 = 0$. -/
theorem abs_stoppedAt_predictableStoppingTime_le (k : ℤ) {G : DyadicMartingale} (hG0 : G 0 = 0)
    (n : ℕ) (x : CantorGroup) :
    |G.stoppedAt (G.predictableStoppingTime k)
      (G.isDyadicStoppingTime_predictableStoppingTime k) n x| ≤ (2 : ℝ) ^ k := by
  classical
  rw [stoppedAt_apply]
  rcases eq_zero_or_pos (min (n : ℕ∞) (G.predictableStoppingTime k x)).toNat with hm0 | hmpos
  · rw [hm0, hG0, Pi.zero_apply, abs_zero]; positivity
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    have hmin_ne_top : min (n : ℕ∞) (G.predictableStoppingTime k x) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)
    have hr_le : ((r + 1 : ℕ) : ℕ∞) ≤ G.predictableStoppingTime k x := by
      have hcast := ENat.natCast_toNat hmin_ne_top
      rw [hr] at hcast
      exact hcast ▸ min_le_right _ _
    have hr_not : ¬ ((2 : ℝ) ^ k < max |G (r + 1) x| |G (r + 1) (x + cantorBitVec r)|) := by
      intro hlt
      have hex : ∃ m : ℕ, (2 : ℝ) ^ k < max |G (m + 1) x| |G (m + 1) (x + cantorBitVec m)| :=
        ⟨r, hlt⟩
      rw [predictableStoppingTime_def, dite_eq_left hex, ENat.natCast_le_natCast] at hr_le
      exact Nat.not_succ_le_self r (hr_le.trans (Nat.find_min' hex hlt))
    rw [hr]
    exact (le_max_left _ _).trans (not_lt.mp hr_not)

private lemma exists_measurable_bdd_condExp_eq_of_bdd (M : DyadicMartingale) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ n x, |M n x| ≤ B) :
    ∃ g : CantorGroup → ℝ, Measurable g ∧ (∀ x, |g x| ≤ B) ∧
      ∀ n, dyadicCondExp n g = M n := by
  let u : ℕ → Lp ℝ 2 cantorMeasure := fun n ↦ (M.memLp n 2).toLp (M n)
  let a : ℕ → ℝ := fun n ↦ ∫ x, (M n x) ^ 2 ∂cantorMeasure
  have ha_sub : ∀ {n m : ℕ}, n ≤ m →
      ∫ x, (M m x - M n x) ^ 2 ∂cantorMeasure = a m - a n := fun {n m} hnm ↦ by
    let D := M - M.stopped n
    have hD_eq : ∀ x, D m x = M m x - M n x := fun x ↦ by simp [D, min_eq_right hnm]
    have hD_sq := D.integral_sq_eq_sum_integral_diff_sq m
    simp_rw [hD_eq] at hD_sq
    have hM_sq_m := M.integral_sq_eq_sum_integral_diff_sq m
    have hM_sq_n := M.integral_sq_eq_sum_integral_diff_sq n
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hnm)] at hD_sq hM_sq_m
    have hzero_low : ∑ j ∈ Finset.range (n + 1), ∫ x, (D.diff j x) ^ 2 ∂cantorMeasure = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdiff0 : ∀ x, D.diff j x = 0 := fun x ↦ by
          cases j with
          | zero => simp [D]
          | succ r => simp [D, min_eq_left hjn, min_eq_left (Nat.le_of_succ_le hjn)]
        simp [hdiff0]
    have heq_hi : ∑ j ∈ Finset.Ico (n + 1) (m + 1), ∫ x, (D.diff j x) ^ 2 ∂cantorMeasure =
        ∑ j ∈ Finset.Ico (n + 1) (m + 1), ∫ x, (M.diff j x) ^ 2 ∂cantorMeasure :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hnj : n < j := (Finset.mem_Ico.mp hj).1
        have hdiff_eq : ∀ x, D.diff j x = M.diff j x := fun x ↦ by
          cases j with
          | zero => omega
          | succ r =>
            have hnr : n ≤ r := by omega
            simp [D, min_eq_right hnj.le, min_eq_right hnr]
        simp_rw [hdiff_eq]
    rw [hzero_low, zero_add, heq_hi] at hD_sq
    dsimp only [a]; linarith
  have ha_mono : Monotone a := fun n m hnm ↦ by
    have hnn : 0 ≤ ∫ x, (M m x - M n x) ^ 2 ∂cantorMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [ha_sub hnm]
  have ha_bdd : BddAbove (Set.range a) := ⟨B ^ 2, by
    rintro _ ⟨n, rfl⟩
    calc ∫ x, (M n x) ^ 2 ∂cantorMeasure
        ≤ ∫ _, B ^ 2 ∂cantorMeasure :=
          integral_mono (integrable_of_measurable_dyadicMeasurableSpace
            ((M.measurable_dyadic n).pow_const 2)) (integrable_const _)
            fun x ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hM n x)
      _ = B ^ 2 := by simp⟩
  have ha_cauchy : CauchySeq a := (tendsto_atTop_ciSup ha_mono ha_bdd).cauchySeq
  have hnorm_sq : ∀ i j : ℕ, ‖u i - u j‖ ^ 2 = |a i - a j| := fun i j ↦ by
    have hinner : ‖u i - u j‖ ^ 2 = ∫ x, (M i x - M j x) ^ 2 ∂cantorMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u i) (u j), (M.memLp i 2).coeFn_toLp,
        (M.memLp j 2).coeFn_toLp] with x hsub hi hj
      rw [hsub, Pi.sub_apply, hi, hj, RCLike.inner_apply, conj_trivial, sq]
    rw [hinner]
    rcases le_total j i with hji | hij
    · rw [ha_sub hji, abs_of_nonneg (sub_nonneg.mpr (ha_mono hji))]
    · rw [show (fun x ↦ (M i x - M j x) ^ 2) = fun x ↦ (M j x - M i x) ^ 2 by ext x; ring,
        ha_sub hij, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr (ha_mono hij))]
  have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp ha_cauchy ((ε / 2) ^ 2) (by positivity)
    refine ⟨N₀, fun i hi j hj ↦ ?_⟩
    have hsq : ‖u i - u j‖ ^ 2 < (ε / 2) ^ 2 := by
      simpa [Real.dist_eq, hnorm_sq i j] using hN₀ i hi j hj
    have hlt : ‖u i - u j‖ < ε / 2 := by nlinarith [norm_nonneg (u i - u j)]
    rw [dist_eq_norm]; linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  let L₀ : CantorGroup → ℝ := (Lp.aestronglyMeasurable L).mk L
  have hL₀_meas : Measurable L₀ := (Lp.aestronglyMeasurable L).stronglyMeasurable_mk.measurable
  let g : CantorGroup → ℝ := fun x ↦ max (-B) (min B (L₀ x))
  have hg_meas : Measurable g := measurable_const.max (measurable_const.min hL₀_meas)
  have hg_bdd : ∀ x, |g x| ≤ B := fun x ↦
    abs_le.mpr ⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B _)⟩
  have hg_int : Integrable g cantorMeasure :=
    Integrable.of_bound hg_meas.aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd x)
  refine ⟨g, hg_meas, hg_bdd, fun n ↦ ?_⟩
  ext x
  by_contra hne
  let δ := |dyadicCondExp n g x - M n x|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := δ / (2 : ℝ) ^ n
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
  let N := max n N₁
  have hdist : ‖u N - L‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ N (le_max_right n N₁)
  have hclamp_sq : ∀ y, (g y - M N y) ^ 2 ≤ (L₀ y - M N y) ^ 2 := fun y ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hM N y)
    refine sq_le_sq.mpr ?_
    dsimp only [g]
    rcases lt_or_ge (L₀ y) (-B) with hlt | hge
    · rw [min_eq_right (by linarith : L₀ y ≤ B), max_eq_left hlt.le,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_or_gt (L₀ y) B with hle | hgt
      · rw [min_eq_right hle, max_eq_right hge]
      · rw [min_eq_left hgt.le, max_eq_right (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  have hint_L₀_sq : Integrable (fun y ↦ (L₀ y - M N y) ^ 2) cantorMeasure := by
    refine ((L2.integrable_inner (𝕜 := ℝ) (u N - L) (u N - L)).congr ?_)
    filter_upwards [Lp.coeFn_sub (u N) L, (M.memLp N 2).coeFn_toLp,
      (Lp.aestronglyMeasurable L).ae_eq_mk] with y hsub huN hLmk
    rw [hsub, Pi.sub_apply, huN, hLmk, RCLike.inner_apply, conj_trivial]; ring
  have hint_g2 : Integrable (fun y ↦ (g y - M N y) ^ 2) cantorMeasure :=
    Integrable.of_bound ((hg_meas.sub (M.measurable N)).pow_const 2).aestronglyMeasurable
      ((2 * B) ^ 2) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq,
          abs_of_nonneg (mul_nonneg zero_le_two hB)]
        exact (abs_sub _ _).trans (by linarith [hg_bdd y, hM N y]))
  have hint_g_sq : ∫ y, (g y - M N y) ^ 2 ∂cantorMeasure ≤ (ε / 2) ^ 2 := by
    have heq_norm : ∫ y, (L₀ y - M N y) ^ 2 ∂cantorMeasure = ‖u N - L‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u N) L, (M.memLp N 2).coeFn_toLp,
        (Lp.aestronglyMeasurable L).ae_eq_mk] with y hsub huN hLmk
      rw [hsub, Pi.sub_apply, huN, hLmk, RCLike.inner_apply, conj_trivial]; ring
    calc ∫ y, (g y - M N y) ^ 2 ∂cantorMeasure
        ≤ ∫ y, (L₀ y - M N y) ^ 2 ∂cantorMeasure := integral_mono hint_g2 hint_L₀_sq hclamp_sq
      _ = ‖u N - L‖ ^ 2 := heq_norm
      _ ≤ (ε / 2) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hdist.le)
  have hint_l1 : ∫ y, |g y - M N y| ∂cantorMeasure ≤ ε / 2 := by
    have hamgm : ∀ y, |g y - M N y| ≤
        (1 / ε) * (g y - M N y) ^ 2 + ε / 4 := fun y ↦ by
      have hsq : 0 ≤ (|g y - M N y| - ε / 2) ^ 2 := sq_nonneg _
      have hexp : (|g y - M N y| - ε / 2) ^ 2 =
          (g y - M N y) ^ 2 - ε * |g y - M N y| + (ε / 2) ^ 2 := by
        rw [sub_sq, sq_abs]; ring
      have hmul : ε * |g y - M N y| ≤ (g y - M N y) ^ 2 + (ε / 2) ^ 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
      rw [mul_div_cancel_left₀ _ hε_pos.ne'] at hdiv
      refine hdiv.trans_eq ?_; field_simp [hε_pos.ne']; ring
    calc ∫ y, |g y - M N y| ∂cantorMeasure
        ≤ ∫ y, ((1 / ε) * (g y - M N y) ^ 2 + ε / 4) ∂cantorMeasure :=
          integral_mono (hg_int.sub (M.integrable N)).abs
            ((hint_g2.const_mul _).add (integrable_const _)) hamgm
      _ = (1 / ε) * (∫ y, (g y - M N y) ^ 2 ∂cantorMeasure) + ε / 4 := by
          rw [integral_add (hint_g2.const_mul _) (integrable_const _), integral_const_mul]; simp
      _ ≤ (1 / ε) * (ε / 2) ^ 2 + ε / 4 := by gcongr
      _ = ε / 2 := by field_simp [hε_pos.ne']; ring
  have hdiff_le : δ ≤ δ / 2 := by
    have hMN_eq : M n x = dyadicCondExp n (M N) x :=
      (congrFun (M.condExp_eq (le_max_left n N₁)) x).symm
    have hce_diff : dyadicCondExp n g x - M n x =
        (2 : ℝ) ^ n * ∫ y in dyadicCylinder n x, (g y - M N y) ∂cantorMeasure := by
      rw [hMN_eq, ← Pi.sub_apply, ← dyadicCondExp_sub n hg_int (M.integrable N),
        dyadicCondExp_eq_two_pow_mul_setIntegral n (hg_int.sub (M.integrable N)) x]
      rfl
    have hset_le : |∫ y in dyadicCylinder n x, (g y - M N y) ∂cantorMeasure| ≤
        ∫ y, |g y - M N y| ∂cantorMeasure := by
      refine abs_integral_le_integral_abs.trans ?_
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set (hg_int.sub (M.integrable N)).abs.integrableOn
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    calc δ = |dyadicCondExp n g x - M n x| := rfl
      _ = (2 : ℝ) ^ n * |∫ y in dyadicCylinder n x, (g y - M N y) ∂cantorMeasure| := by
          rw [hce_diff, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (2 : ℝ) ^ n * (ε / 2) :=
          mul_le_mul_of_nonneg_left (hset_le.trans hint_l1) (by positivity)
      _ = δ / 2 := by
          dsimp only [ε]; have hp2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
          field_simp [hp2]
  linarith

/-! ### 4. Cylinder Partition, Layer-Cake Sum, and Weisz Atomic Characterization -/

private abbrev CylIdx : Type := Σ m : ℕ, Fin m → ZMod 2

private def cylCenter (idx : CylIdx) : CantorGroup :=
  fun j ↦ if hj : j < idx.1 then idx.2 ⟨j, hj⟩ else 0

private def cylSet (idx : CylIdx) : Set CantorGroup :=
  dyadicCylinder idx.1 (cylCenter idx)

private lemma mem_cylSet_mk (m : ℕ) (x : CantorGroup) :
    x ∈ cylSet ⟨m, fun i ↦ x i⟩ :=
  mem_dyadicCylinder.mpr fun j hj ↦ by simp [cylCenter, hj]

private lemma pairwiseDisjoint_active_cylSet (k : ℤ) (G : DyadicMartingale) :
    Set.PairwiseDisjoint
      {idx : CylIdx | G.predictableStoppingTime k (cylCenter idx) = idx.1} cylSet := by
  intro idx₁ h₁ idx₂ h₂ hne
  change Disjoint (cylSet idx₁) (cylSet idx₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hτ₁ := const_on_dyadicCylinder_of_eq (G.isDyadicStoppingTime_predictableStoppingTime k)
    h₁ hx₁
  have hτ₂ := const_on_dyadicCylinder_of_eq (G.isDyadicStoppingTime_predictableStoppingTime k)
    h₂ hx₂
  have hm : idx₁.1 = idx₂.1 := ENat.natCast_inj.mp (hτ₁.symm.trans hτ₂)
  rcases idx₁ with ⟨m₁, q₁⟩; rcases idx₂ with ⟨m₂, q₂⟩
  dsimp only at hm; subst hm
  refine hne (Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_)))
  have heq₁ := mem_dyadicCylinder.mp hx₁ i i.isLt
  have heq₂ := mem_dyadicCylinder.mp hx₂ i i.isLt
  simp only [cylCenter, i.isLt, ↓reduceDIte] at heq₁ heq₂
  exact heq₁.symm.trans heq₂

private lemma biUnion_active_cylSet (k : ℤ) (G : DyadicMartingale) :
    (⋃ idx ∈ {idx : CylIdx | G.predictableStoppingTime k (cylCenter idx) = idx.1}, cylSet idx) =
      {x | G.predictableStoppingTime k x < ⊤} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨idx, hact, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [const_on_dyadicCylinder_of_eq (G.isDyadicStoppingTime_predictableStoppingTime k) hact hx]
    exact ENat.natCast_lt_top idx.1
  · let m := (G.predictableStoppingTime k x).toNat
    have hm : G.predictableStoppingTime k x = m := (ENat.natCast_toNat hx.ne).symm
    let idx : CylIdx := ⟨m, fun i ↦ x i⟩
    have hx_mem : x ∈ cylSet idx := mem_cylSet_mk m x
    have hcenter_mem : cylCenter idx ∈ dyadicCylinder m x := by
      rw [dyadicCylinder_eq_of_mem hx_mem]; exact self_mem_dyadicCylinder m _
    exact ⟨idx, const_on_dyadicCylinder_of_eq (G.isDyadicStoppingTime_predictableStoppingTime k)
      hm hcenter_mem, hx_mem⟩

private lemma cantorMeasure_lt_top_predictableStoppingTime_le (k : ℤ) (G : DyadicMartingale) :
    (∑' idx : CylIdx, if G.predictableStoppingTime k (cylCenter idx) = idx.1
      then cantorMeasure (cylSet idx) else 0) ≤
        2 * cantorMeasure {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x} := by
  classical
  let A : Set CylIdx := {idx | G.predictableStoppingTime k (cylCenter idx) = idx.1}
  let E : Set CantorGroup := {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const G.measurable_maximalFun
  have hcell : ∀ idx ∈ A, cantorMeasure (cylSet idx) ≤ 2 * cantorMeasure (cylSet idx ∩ E) := by
    intro idx hact
    have hact' : G.predictableStoppingTime k (cylCenter idx) = idx.1 := hact
    rw [predictableStoppingTime_def] at hact'
    split_ifs at hact' with hex
    · have hfind : Nat.find hex = idx.1 := ENat.natCast_inj.mp hact'
      have hspec : (2 : ℝ) ^ k < max |G (idx.1 + 1) (cylCenter idx)|
          |G (idx.1 + 1) (cylCenter idx + cantorBitVec idx.1)| := hfind ▸ Nat.find_spec hex
      let z : CantorGroup := if (2 : ℝ) ^ k < |G (idx.1 + 1) (cylCenter idx)|
        then cylCenter idx else cylCenter idx + cantorBitVec idx.1
      have hz_gt : (2 : ℝ) ^ k < |G (idx.1 + 1) z| := by
        dsimp only [z]; split_ifs with h
        · exact h
        · exact (lt_max_iff.mp hspec).resolve_left h
      have hsub : dyadicCylinder (idx.1 + 1) z ⊆ cylSet idx ∩ E := fun y hy ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [cylSet]; rw [dyadicCylinder_succ_eq_union]
          dsimp only [z] at hy; split_ifs at hy
          · exact Or.inl hy
          · exact Or.inr hy
        · change ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun y
          have hy_eq := G.const_on_dyadicCylinder (idx.1 + 1) hy
          have hlt_enorm : ENNReal.ofReal ((2 : ℝ) ^ k) < ‖G (idx.1 + 1) y‖ₑ := by
            rw [hy_eq, Real.eNorm_eq_ofReal_abs]
            exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) < (2 : ℝ) ^ k).trans
              hz_gt)).mpr hz_gt
          exact hlt_enorm.trans_le (G.le_maximalFun (idx.1 + 1) y)
      calc cantorMeasure (cylSet idx)
          = (2⁻¹ : ℝ≥0∞) ^ idx.1 := cantorMeasure_dyadicCylinder _ _
        _ = 2 * cantorMeasure (dyadicCylinder (idx.1 + 1) z) := by
            rw [cantorMeasure_dyadicCylinder, pow_succ', ← mul_assoc,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * cantorMeasure (cylSet idx ∩ E) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    · exact (ENat.top_ne_natCast idx.1 hact').elim
  have hdisj_inter : Pairwise fun i j : A ↦ Disjoint (cylSet i.val ∩ E) (cylSet j.val ∩ E) :=
    fun i j hij ↦
      (pairwiseDisjoint_active_cylSet k G i.property j.property (Subtype.coe_ne_coe.mpr hij)).mono
      Set.inter_subset_left Set.inter_subset_left
  have htsum_sub : (∑' idx : CylIdx, if idx ∈ A then cantorMeasure (cylSet idx) else 0) =
      ∑' idx : A, cantorMeasure (cylSet idx.val) := by
    rw [tsum_subtype A (fun idx ↦ cantorMeasure (cylSet idx))]
    refine tsum_congr fun idx ↦ ?_
    by_cases h : idx ∈ A <;> simp [h]
  calc (∑' idx : CylIdx, if idx ∈ A then cantorMeasure (cylSet idx) else 0)
      = ∑' idx : A, cantorMeasure (cylSet idx.val) := htsum_sub
    _ ≤ ∑' idx : A, 2 * cantorMeasure (cylSet idx.val ∩ E) :=
        tsum_le_tsum fun idx ↦ hcell idx.val idx.property
    _ = 2 * ∑' idx : A, cantorMeasure (cylSet idx.val ∩ E) := ENNReal.tsum_mul_left
    _ = 2 * cantorMeasure (⋃ idx : A, cylSet idx.val ∩ E) := by
        rw [measure_iUnion hdisj_inter fun idx ↦ (measurableSet_dyadicCylinder _ _).inter hE_meas]
    _ ≤ 2 * cantorMeasure E :=
        mul_le_mul_of_nonneg_left
          (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)) zero_le

private lemma sum_Icc_int_sub {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, (g k - g (k - 1)) = g b - g (a - 1) := by
  have hd : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hd]; generalize (b - a).toNat = d
  induction d with
  | zero => simp
  | succ d ih =>
    have hins : Finset.Icc a (a + ((d + 1 : ℕ) : ℤ)) =
        insert (a + ((d + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (d : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih,
      show a + ((d + 1 : ℕ) : ℤ) - 1 = a + (d : ℤ) by omega]
    ring

private lemma sum_Ico_int_succ_sub {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  have hd : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hd]; generalize (b - a).toNat = d
  induction d with
  | zero => simp
  | succ d ih =>
    have hins : Finset.Ico a (a + ((d + 1 : ℕ) : ℤ)) =
        insert (a + (d : ℤ)) (Finset.Ico a (a + (d : ℤ))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih,
      show a + (d : ℤ) + 1 = a + ((d + 1 : ℕ) : ℤ) by omega]
    ring

private lemma dyadic_layer_cake_pointwise {p : ℝ} (hp : 0 < p) (y : ℝ≥0∞) :
    (∑' k : ℤ, if ENNReal.ofReal ((2 : ℝ) ^ k) < y
      then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * y ^ p := by
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · rw [ENNReal.top_rpow_of_pos hp]
    have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
    have hpos : 0 < (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := div_pos (by positivity) (by linarith)
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']; exact le_top
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · let r := y.toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hy0 hy_top
      have hy_eq : y = ENNReal.ofReal r := (ENNReal.ofReal_toReal hy_top).symm
      let g : ℤ → ℝ := fun k ↦ ((2 : ℝ) ^ k) ^ p
      have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
      have h2p_sub_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
      have hg_diff : ∀ k : ℤ, g k - g (k - 1) =
          (((2 : ℝ) ^ p - 1) / (2 : ℝ) ^ p) * g k := fun k ↦ by
        dsimp only [g]
        have hk1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k * 2⁻¹ := by rw [zpow_sub_one₀ two_ne_zero]
        rw [hk1, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two]
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
        field_simp [h2p_ne]
      have hg_diff_nonneg : ∀ k : ℤ, 0 ≤ g k - g (k - 1) := fun k ↦ by
        rw [hg_diff k]; exact mul_nonneg (div_nonneg h2p_sub_pos.le (by positivity)) (by positivity)
      have htele_tsum : (∑' k : ℤ, if ENNReal.ofReal ((2 : ℝ) ^ k) < y
          then ENNReal.ofReal (g k - g (k - 1)) else 0) ≤ y ^ p := by
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        classical
        let s' := s.filter fun k : ℤ ↦ (2 : ℝ) ^ k < r
        have hiff : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) < y ↔ (2 : ℝ) ^ k < r := fun k ↦ by
          rw [hy_eq]; exact ENNReal.ofReal_lt_ofReal_iff hr_pos
        simp_rw [hiff]
        rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hg_diff_nonneg k),
          hy_eq, ENNReal.ofReal_rpow_of_nonneg hr_pos.le hp.le]
        refine ENNReal.ofReal_le_ofReal ?_
        change ∑ k ∈ s', (g k - g (k - 1)) ≤ r ^ p
        rcases s'.eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty]; positivity
        · let a := s'.min' hne; let b := s'.max' hne
          have hsub : s' ⊆ Finset.Icc a b := fun k hk ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le s' k hk, Finset.le_max' s' k hk⟩
          have hb_lt : (2 : ℝ) ^ b < r := (Finset.mem_filter.mp (Finset.max'_mem s' hne)).2
          calc ∑ k ∈ s', (g k - g (k - 1))
              ≤ ∑ k ∈ Finset.Icc a b, (g k - g (k - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hg_diff_nonneg k
            _ = g b - g (a - 1) := sum_Icc_int_sub (Finset.min'_le s' b (Finset.max'_mem s' hne)) g
            _ ≤ g b := sub_le_self _ (by dsimp only [g]; positivity)
            _ ≤ r ^ p := Real.rpow_le_rpow (by positivity) hb_lt.le hp.le
      have hterm_eq : ∀ k : ℤ, (if ENNReal.ofReal ((2 : ℝ) ^ k) < y
          then ENNReal.ofReal (g k) else 0) =
            ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
              (if ENNReal.ofReal ((2 : ℝ) ^ k) < y
                then ENNReal.ofReal (g k - g (k - 1)) else 0) := fun k ↦ by
        split_ifs
        · rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) h2p_sub_pos.le), hg_diff k]
          congr 1; field_simp [h2p_sub_pos.ne']
        · simp only [mul_zero]
      rw [tsum_congr hterm_eq, ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left htele_tsum zero_le

private lemma tsum_int_succ_sub_eq {v : ℤ → ℝ} (hv_sum : Summable (fun k : ℤ ↦ v (k + 1) - v k))
    {L : ℝ} (hhi : ∃ K : ℤ, ∀ k ≥ K, v k = L) (hlo : ∀ k : ℤ, |v k| ≤ (2 : ℝ) ^ k) :
    (∑' k : ℤ, (v (k + 1) - v k)) = L := by
  obtain ⟨K, hK⟩ := hhi
  let S : ℕ → Finset ℤ := fun M ↦ Finset.Ico (-(M : ℤ)) (M : ℤ)
  have hS_top : Tendsto S atTop atTop := Filter.tendsto_atTop_atTop.mpr fun t ↦ by
    refine ⟨t.sup Int.natAbs + 1, fun M hM z hz ↦ Finset.mem_Ico.mpr ?_⟩
    have hz_le : z.natAbs ≤ t.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hz
    omega
  have htend1 : Tendsto (fun M : ℕ ↦ ∑ k ∈ S M, (v (k + 1) - v k)) atTop
      (nhds (∑' k : ℤ, (v (k + 1) - v k))) := hv_sum.hasSum.comp hS_top
  have htend_lo : Tendsto (fun M : ℕ ↦ v (-(M : ℤ))) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun M ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    rw [Real.norm_eq_abs]
    exact (hlo (-(M : ℤ))).trans_eq (by rw [zpow_neg, zpow_natCast, inv_pow])
  have htend2 : Tendsto (fun M : ℕ ↦ ∑ k ∈ S M, (v (k + 1) - v k)) atTop (nhds L) := by
    have hcongr : (fun M : ℕ ↦ L - v (-(M : ℤ))) =ᶠ[atTop]
        fun M : ℕ ↦ ∑ k ∈ S M, (v (k + 1) - v k) := by
      filter_upwards [eventually_ge_atTop K.natAbs] with M hM
      dsimp only [S]
      rw [sum_Ico_int_succ_sub (by omega) v, hK (M : ℤ) (by omega)]
    have htend_sub : Tendsto (fun M : ℕ ↦ L - v (-(M : ℤ))) atTop (nhds L) := by
      simpa using tendsto_const_nhds.sub htend_lo
    exact htend_sub.congr' hcongr
  exact tendsto_nhds_unique htend1 htend2

private lemma equivNatCylIdx : Nonempty (CylIdx ≃ ℕ) :=
  @nonempty_equiv_of_countable CylIdx ℕ inferInstance
    (Infinite.of_injective (fun m : ℕ ↦ (⟨m, fun _ ↦ 0⟩ : CylIdx)) fun _ _ h ↦
      congrArg Sigma.fst h)
    inferInstance inferInstance

private noncomputable def natEquivOptionIntProdCyl : ℕ ≃ Option (ℤ × CylIdx) :=
  let eCyl : CylIdx ≃ ℕ := equivNatCylIdx.some
  let eProd : ℤ × CylIdx ≃ ℕ := (Equiv.intEquivNat.prodCongr eCyl).trans Nat.pairEquiv
  let eOpt : Option (ℤ × CylIdx) ≃ ℕ :=
    (Equiv.optionEquivSumPUnit.{0} _).trans
      ((eProd.sumCongr (Equiv.equivPUnit.{1, 1} Unit)).trans Equiv.natEquivNatSumPUnit.{0}.symm)
  eOpt.symm

private lemma tsum_option_eq {α : Type*} {f : Option α → ℝ}
    (hf : Summable (fun a ↦ f (some a))) :
    Summable f ∧ ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  let e : Option α ≃ α ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit.{0} α
  have hL : Summable (fun a : α ↦ f (e.symm (Sum.inl a))) := by simpa [e] using hf
  have hR : Summable (fun u : PUnit.{1} ↦ f (e.symm (Sum.inr u))) :=
    (hasSum_fintype _).summable
  have hsum_sum : Summable (fun x : α ⊕ PUnit.{1} ↦ f (e.symm x)) :=
    Summable.sum (f := fun x : α ⊕ PUnit.{1} ↦ f (e.symm x)) hL hR
  have hsum : Summable f := (e.symm.summable_iff (f := f)).mp hsum_sum
  refine ⟨hsum, ?_⟩
  have htsum_sum : ∑' x : α ⊕ PUnit.{1}, f (e.symm x) =
      (∑' a : α, f (e.symm (Sum.inl a))) + ∑' u : PUnit.{1}, f (e.symm (Sum.inr u)) :=
    hL.tsum_sum hR
  rw [← e.symm.tsum_eq f, htsum_sum]
  have hnone : ∑' u : PUnit.{1}, f (e.symm (Sum.inr u)) = f none := by simp [e]
  rw [hnone, add_comm]
  rfl

/-- Weisz atomic decomposition of $H_p(G)$ ($0 < p \le 1$): there exists $C_p > 0$ depending only on
$p$ such that every $F \in H_p(G)$ admits simple dyadic $p$-atoms $(a_k)_{k \in \mathbb{N}}$ and
real weights $(\mu_k)_{k \in \mathbb{N}}$ with $\sum_{k=0}^\infty |\mu_k|^p \le C_p \|F\|_{H_p}^p$
and $F_n(x) = \sum_{k=0}^\infty \mu_k (S_{2^n} a_k)(x)$ for all $n \in \mathbb{N}$ and $x \in G$. -/
theorem exists_atomic_decomp_of_memHardy {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C_p > 0, ∀ F : DyadicMartingale, F.MemHardy p →
      ∃ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ),
        (∀ k, IsSimpleDyadicAtom p (a k)) ∧
        Summable (fun k ↦ |μ_seq k| ^ p) ∧
        (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) ∧
        ∑' k, |μ_seq k| ^ p ≤ C_p * F.hardyNorm p ^ p := by
  have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
  have h2p_sub_pos : 0 < (2 : ℝ) ^ p - 1 := by linarith
  let C_zero : ℝ := 2 * (6 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  have hC_zero_pos : 0 < C_zero := div_pos (by positivity) h2p_sub_pos
  let C_p : ℝ := 1 + 2 * C_zero
  refine ⟨C_p, by positivity, fun F hF ↦ ?_⟩
  classical
  let c₀ : ℝ := F 0 0
  have hF0 : ∀ x, F 0 x = c₀ := fun x ↦ F.const_on_dyadicCylinder 0 (by simp)
  have hc₀_le : ENNReal.ofReal (|c₀| ^ p) ≤ F.hardyENNorm p ^ p := by
    rw [F.hardyENNorm_rpow_eq_lintegral hp]
    calc ENNReal.ofReal (|c₀| ^ p)
        = ∫⁻ _, ENNReal.ofReal (|c₀| ^ p) ∂cantorMeasure := by simp
      _ ≤ ∫⁻ x, F.maximalFun x ^ p ∂cantorMeasure := lintegral_mono fun x ↦ by
          rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
            ← Real.eNorm_eq_ofReal_abs, ← hF0 x]
          exact ENNReal.rpow_le_rpow (F.le_maximalFun 0 x) hp.le
  let G : DyadicMartingale := F - const c₀
  have hG0 : G 0 = 0 := by ext x; simp [G, hF0 x]
  have hG_rpow : G.hardyENNorm p ^ p ≤ 2 * F.hardyENNorm p ^ p := by
    have hsub : G = F + (-c₀) • const 1 := by ext n x; simp [G, sub_eq_add_neg]
    have hconst1 : (const (1 : ℝ)).hardyENNorm p = 1 := by
      have hreg : const (1 : ℝ) = regular (fun _ ↦ 1) := by ext n x; simp [regular_apply]
      rw [hreg]
      refine le_antisymm ((isSimpleDyadicAtom_const_one p).hardyENNorm_regular_le hp) ?_
      have h1 : (1 : ℝ≥0∞) ≤ (regular (fun _ ↦ (1 : ℝ))).hardyENNorm p ^ p := by
        rw [(regular _).hardyENNorm_rpow_eq_lintegral hp]
        refine (by simp : (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂cantorMeasure).trans_le (lintegral_mono fun x ↦ ?_)
        have hle := (regular (fun _ ↦ (1 : ℝ))).le_maximalFun 0 x
        simp only [regular_apply, dyadicCondExp_const, eNorm_one] at hle
        exact (ENNReal.one_rpow p).symm.trans_le (ENNReal.rpow_le_rpow hle hp.le)
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.one_rpow] at h2
    calc G.hardyENNorm p ^ p
        ≤ F.hardyENNorm p ^ p + ((-c₀) • const 1).hardyENNorm p ^ p := by
          rw [hsub]; exact hardyENNorm_add_rpow_le hp hp1 _ _
      _ = F.hardyENNorm p ^ p + ENNReal.ofReal (|c₀| ^ p) := by
          rw [hardyENNorm_smul, hconst1, mul_one, Real.eNorm_eq_ofReal_abs, abs_neg,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ ≤ F.hardyENNorm p ^ p + F.hardyENNorm p ^ p := add_le_add_right hc₀_le _
      _ = 2 * F.hardyENNorm p ^ p := (two_mul _).symm
  let Gk : ℤ → DyadicMartingale := fun k ↦
    G.stoppedAt (G.predictableStoppingTime k) (G.isDyadicStoppingTime_predictableStoppingTime k)
  have hGk_ex : ∀ k : ℤ, ∃ g : CantorGroup → ℝ, Measurable g ∧
      (∀ x, |g x| ≤ (2 : ℝ) ^ k) ∧ ∀ n, dyadicCondExp n g = Gk k n := fun k ↦
    exists_measurable_bdd_condExp_eq_of_bdd (Gk k) (by positivity)
      (G.abs_stoppedAt_predictableStoppingTime_le k hG0)
  let g_lim : ℤ → CantorGroup → ℝ := fun k ↦ (hGk_ex k).choose
  have hg_meas : ∀ k, Measurable (g_lim k) := fun k ↦ (hGk_ex k).choose_spec.1
  have hg_bdd : ∀ k x, |g_lim k x| ≤ (2 : ℝ) ^ k := fun k ↦ (hGk_ex k).choose_spec.2.1
  have hg_ce : ∀ k n, dyadicCondExp n (g_lim k) = Gk k n := fun k ↦ (hGk_ex k).choose_spec.2.2
  have hg_int : ∀ k, Integrable (g_lim k) cantorMeasure := fun k ↦
    Integrable.of_bound (hg_meas k).aestronglyMeasurable ((2 : ℝ) ^ k)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd k x)
  let ι := ℤ × CylIdx
  let isAct : ι → Prop := fun p_idx ↦
    G.predictableStoppingTime p_idx.1 (cylCenter p_idx.2) = p_idx.2.1
  let μ_fam : ι → ℝ := fun p_idx ↦
    if isAct p_idx
    then 3 * (2 : ℝ) ^ p_idx.1 * (cantorMeasure.real (cylSet p_idx.2)) ^ (1 / p)
    else 0
  let a_fam : ι → CantorGroup → ℝ := fun p_idx ↦
    if isAct p_idx
    then fun x ↦ (μ_fam p_idx)⁻¹ *
      (cylSet p_idx.2).indicator (g_lim (p_idx.1 + 1) - g_lim p_idx.1) x
    else fun _ ↦ 1
  have hμ_pos : ∀ p_idx : ι, isAct p_idx → 0 < μ_fam p_idx := fun p_idx hact ↦ by
    dsimp only [μ_fam]; rw [ite_eq_left hact]
    have hm_pos : 0 < cantorMeasure.real (cylSet p_idx.2) := by
      rw [cylSet, cantorMeasure_real_dyadicCylinder]; positivity
    positivity
  have hzero_atom : ∀ p_idx : ι, isAct p_idx →
      IsZeroMeanDyadicAtom p p_idx.2.1 (cylCenter p_idx.2) (a_fam p_idx) := fun p_idx hact ↦ by
    dsimp only [a_fam]; rw [ite_eq_left hact]
    let k := p_idx.1; let m := p_idx.2.1; let x₀ := cylCenter p_idx.2
    have hμp := hμ_pos p_idx hact
    refine (isZeroMeanDyadicAtom_def _ _ _ _).mpr
      ⟨measurable_const.mul (((hg_meas (k + 1)).sub (hg_meas k)).indicator
        (measurableSet_dyadicCylinder m x₀)),
      fun x hx ↦ by_contra fun hnot ↦ hx (by simp [cylSet, hnot]), ?_, fun x ↦ ?_⟩
    · change ∫ x in cylSet p_idx.2, (μ_fam p_idx)⁻¹ *
          (cylSet p_idx.2).indicator (g_lim (k + 1) - g_lim k) x ∂cantorMeasure = 0
      rw [integral_const_mul]
      have hset_eq : ∫ x in cylSet p_idx.2, (cylSet p_idx.2).indicator (g_lim (k + 1) - g_lim k) x
            ∂cantorMeasure =
          ∫ x in cylSet p_idx.2, (g_lim (k + 1) x - g_lim k x) ∂cantorMeasure :=
        setIntegral_congr_fun (measurableSet_dyadicCylinder m x₀)
          fun x hx ↦ Set.indicator_of_mem hx (g_lim (k + 1) - g_lim k)
      rw [hset_eq, integral_sub (hg_int (k + 1)).integrableOn (hg_int k).integrableOn]
      have hce_k := congrFun (hg_ce k m) x₀
      have hce_k1 := congrFun (hg_ce (k + 1) m) x₀
      rw [dyadicCondExp_eq_two_pow_mul_setIntegral m (hg_int k) x₀] at hce_k
      rw [dyadicCondExp_eq_two_pow_mul_setIntegral m (hg_int (k + 1)) x₀] at hce_k1
      have hGk_m : Gk k m x₀ = G m x₀ := by
        dsimp only [Gk]; rw [stoppedAt_apply, show G.predictableStoppingTime k x₀ = m from hact,
          min_self, ENat.toNat_natCast]
      have hGk1_m : Gk (k + 1) m x₀ = G m x₀ := by
        have hle_m : (m : ℕ∞) ≤ G.predictableStoppingTime (k + 1) x₀ :=
          hact ▸ G.predictableStoppingTime_le_succ k x₀
        dsimp only [Gk]; rw [stoppedAt_apply, min_eq_left hle_m, ENat.toNat_natCast]
      have heq_int : ∫ u in cylSet p_idx.2, g_lim (k + 1) u ∂cantorMeasure =
          ∫ u in cylSet p_idx.2, g_lim k u ∂cantorMeasure :=
        mul_left_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))
          (by dsimp only [cylSet]; linarith)
      rw [heq_int, sub_self, mul_zero]
    · have hb_le : |(cylSet p_idx.2).indicator (g_lim (k + 1) - g_lim k) x| ≤
          3 * (2 : ℝ) ^ k := by
        by_cases hx : x ∈ cylSet p_idx.2
        · rw [Set.indicator_of_mem hx, Pi.sub_apply]
          calc |g_lim (k + 1) x - g_lim k x|
              ≤ |g_lim (k + 1) x| + |g_lim k x| := abs_sub _ _
            _ ≤ (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ k := add_le_add (hg_bdd _ x) (hg_bdd _ x)
            _ = 3 * (2 : ℝ) ^ k := by rw [zpow_add_one₀ two_ne_zero]; ring
        · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
      have hμ_eq : μ_fam p_idx =
          3 * (2 : ℝ) ^ k * ((2 : ℝ) ^ ((m : ℝ) / p))⁻¹ := by
        dsimp only [μ_fam]; rw [ite_eq_left hact, cylSet, cantorMeasure_real_dyadicCylinder]
        have hpow : ((2⁻¹ : ℝ) ^ m) ^ (1 / p) = ((2 : ℝ) ^ ((m : ℝ) / p))⁻¹ := by
          rw [inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div]
        rw [hpow]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hμp)]
      calc (μ_fam p_idx)⁻¹ * |(cylSet p_idx.2).indicator (g_lim (k + 1) - g_lim k) x|
          ≤ (μ_fam p_idx)⁻¹ * (3 * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hb_le (inv_pos.mpr hμp).le
        _ = (2 : ℝ) ^ ((m : ℝ) / p) := by
            rw [hμ_eq, mul_inv_rev, inv_inv]
            have h3k : (3 * (2 : ℝ) ^ k) ≠ 0 := by positivity
            field_simp [h3k]
  have ha_fam : ∀ p_idx : ι, IsSimpleDyadicAtom p (a_fam p_idx) := fun p_idx ↦ by
    by_cases hact : isAct p_idx
    · exact (hzero_atom p_idx hact).isSimpleDyadicAtom
    · dsimp only [a_fam]; rw [ite_eq_right hact]; exact isSimpleDyadicAtom_const_one p
  have hμ_fam_bound : (∑' p_idx : ι, ENNReal.ofReal (|μ_fam p_idx| ^ p)) ≤
      ENNReal.ofReal C_zero * G.hardyENNorm p ^ p := by
    rw [show (∑' p_idx : ι, ENNReal.ofReal (|μ_fam p_idx| ^ p)) =
        ∑' k : ℤ, ∑' idx : CylIdx, ENNReal.ofReal (|μ_fam (k, idx)| ^ p) from tsum_prod']
    have hinner : ∀ k : ℤ, (∑' idx : CylIdx, ENNReal.ofReal (|μ_fam (k, idx)| ^ p)) ≤
        2 * ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          cantorMeasure {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x} := fun k ↦ by
      have hterm : ∀ idx : CylIdx, ENNReal.ofReal (|μ_fam (k, idx)| ^ p) =
          ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
            (if isAct (k, idx) then cantorMeasure (cylSet idx) else 0) := fun idx ↦ by
        by_cases hact : isAct (k, idx)
        · have hpos := hμ_pos (k, idx) hact
          rw [ite_eq_left hact, abs_of_pos hpos]
          dsimp only [μ_fam]; rw [ite_eq_left hact]
          have hm_nn : 0 ≤ cantorMeasure.real (cylSet idx) := measureReal_nonneg
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hm_nn, one_div_mul_cancel hp.ne', Real.rpow_one,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc]
        · dsimp only [μ_fam]; rw [ite_eq_right hact, ite_eq_right hact, abs_zero,
            Real.zero_rpow hp.ne', ENNReal.ofReal_zero, mul_zero]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left]
      calc (ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) *
            ∑' idx : CylIdx, (if isAct (k, idx) then cantorMeasure (cylSet idx) else 0)
          ≤ (ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) *
              (2 * cantorMeasure {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x}) :=
            mul_le_mul_of_nonneg_left (cantorMeasure_lt_top_predictableStoppingTime_le k G) zero_le
        _ = 2 * ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
              cantorMeasure {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x} := by ring
    calc (∑' k : ℤ, ∑' idx : CylIdx, ENNReal.ofReal (|μ_fam (k, idx)| ^ p))
        ≤ ∑' k : ℤ, (2 * ENNReal.ofReal ((3 : ℝ) ^ p)) *
            (ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
              cantorMeasure {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x}) :=
          tsum_le_tsum fun k ↦ by rw [← mul_assoc]; exact hinner k
      _ = (2 * ENNReal.ofReal ((3 : ℝ) ^ p)) *
            ∑' k : ℤ, ∫⁻ x, (if ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x
              then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) ∂cantorMeasure := by
          rw [ENNReal.tsum_mul_left]; congr 1; refine tsum_congr fun k ↦ ?_
          have hmeas_k : MeasurableSet {x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x} :=
            measurableSet_lt measurable_const G.measurable_maximalFun
          rw [← setLIntegral_const, ← lintegral_indicator hmeas_k]
          exact lintegral_congr fun x ↦ by
            change ({x | ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x}.indicator
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p))) x = _
            by_cases hx : ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x <;> simp [hx]
      _ = (2 * ENNReal.ofReal ((3 : ℝ) ^ p)) *
            ∫⁻ x, (∑' k : ℤ, if ENNReal.ofReal ((2 : ℝ) ^ k) < G.maximalFun x
              then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) ∂cantorMeasure := by
          rw [lintegral_tsum fun k ↦ (measurable_const.ite
            (measurableSet_lt measurable_const G.measurable_maximalFun) measurable_const
              |>.aemeasurable)]
      _ ≤ (2 * ENNReal.ofReal ((3 : ℝ) ^ p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * G.hardyENNorm p ^ p) := by
          rw [G.hardyENNorm_rpow_eq_lintegral hp,
            ← lintegral_const_mul _ (G.measurable_maximalFun.pow_const p)]
          exact mul_le_mul_of_nonneg_left
            (lintegral_mono fun x ↦ dyadic_layer_cake_pointwise hp (G.maximalFun x)) zero_le
      _ = ENNReal.ofReal C_zero * G.hardyENNorm p ^ p := by
          rw [← mul_assoc]; congr 1
          have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [h2_eq, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C_zero]
          have h6 : (6 : ℝ) ^ p = (3 : ℝ) ^ p * (2 : ℝ) ^ p := by
            rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.mul_rpow (by positivity) (by positivity)]
          rw [h6]; ring
  have hG_mem : G.MemHardy p := by
    rw [memHardy_iff]
    have hF_lt : F.hardyENNorm p < ⊤ := (memHardy_iff p F).mp hF
    have hr : G.hardyENNorm p ^ p < ⊤ :=
      hG_rpow.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp.le hF_lt.ne))
    exact lt_top_iff_ne_top.mpr fun ht ↦ (ht ▸ ENNReal.top_rpow_of_pos hp ▸ hr).false
  have hμ_fam_sum : Summable (fun p_idx : ι ↦ |μ_fam p_idx| ^ p) := by
    refine summable_of_sum_le (c := C_zero * G.hardyNorm p ^ p) (fun _ ↦ by positivity) fun s ↦ ?_
    have hG_nn : 0 ≤ G.hardyNorm p := by rw [hardyNorm_def]; positivity
    have h1 : ENNReal.ofReal (∑ p_idx ∈ s, |μ_fam p_idx| ^ p) ≤
        ENNReal.ofReal (C_zero * G.hardyNorm p ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ENNReal.ofReal_mul hC_zero_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg hG_nn hp.le,
        ofReal_hardyNorm hG_mem]
      exact (sum_le_tsum s).trans hμ_fam_bound
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC_zero_pos.le (Real.rpow_nonneg hG_nn p))).mp h1
  have hF_norm_nn : 0 ≤ F.hardyNorm p := by rw [hardyNorm_def]; positivity
  have hμ_fam_tsum_le : ∑' p_idx : ι, |μ_fam p_idx| ^ p ≤ 2 * C_zero * F.hardyNorm p ^ p := by
    have hle_enn : ENNReal.ofReal (∑' p_idx : ι, |μ_fam p_idx| ^ p) ≤
        ENNReal.ofReal (2 * C_zero * F.hardyNorm p ^ p) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ_fam_sum]
      refine hμ_fam_bound.trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hC_zero_pos.le),
        ← ENNReal.ofReal_rpow_of_nonneg hF_norm_nn hp.le, ofReal_hardyNorm hF]
      calc ENNReal.ofReal C_zero * G.hardyENNorm p ^ p
          ≤ ENNReal.ofReal C_zero * (2 * F.hardyENNorm p ^ p) :=
            mul_le_mul_of_nonneg_left hG_rpow zero_le
        _ = ENNReal.ofReal C_zero * (ENNReal.ofReal 2 * F.hardyENNorm p ^ p) := by simp
        _ = ENNReal.ofReal (C_zero * 2) * F.hardyENNorm p ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_zero_pos.le]
        _ = ENNReal.ofReal (2 * C_zero) * F.hardyENNorm p ^ p := by rw [mul_comm 2 C_zero]
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg zero_le_two hC_zero_pos.le) (by positivity))).mp hle_enn
  have hterm_eval : ∀ (k : ℤ) (idx : CylIdx) (n : ℕ) (x : CantorGroup),
      μ_fam (k, idx) * walshPartialSum (2 ^ n) (a_fam (k, idx)) x =
        if isAct (k, idx)
        then (cylSet idx).indicator (Gk (k + 1) n - Gk k n) x
        else 0 := fun k idx n x ↦ by
    by_cases hact : isAct (k, idx)
    · rw [ite_eq_left hact]
      have hμ_ne : μ_fam (k, idx) ≠ 0 := (hμ_pos (k, idx) hact).ne'
      have ha_smul : a_fam (k, idx) =
          (μ_fam (k, idx))⁻¹ • (cylSet idx).indicator (g_lim (k + 1) - g_lim k) := by
        dsimp only [a_fam]; rw [ite_eq_left hact]; rfl
      rcases le_or_gt n idx.1 with hnm | hmn
      · rw [(hzero_atom (k, idx) hact).walshPartialSum_two_pow_eq_zero_of_le hnm, Pi.zero_apply,
          mul_zero]
        by_cases hx : x ∈ cylSet idx
        · rw [Set.indicator_of_mem hx, Pi.sub_apply]
          have hτk : G.predictableStoppingTime k x = idx.1 :=
            const_on_dyadicCylinder_of_eq (G.isDyadicStoppingTime_predictableStoppingTime k)
              hact hx
          have hτk1 : (idx.1 : ℕ∞) ≤ G.predictableStoppingTime (k + 1) x :=
            hτk ▸ G.predictableStoppingTime_le_succ k x
          have hn_le1 : (n : ℕ∞) ≤ G.predictableStoppingTime k x :=
            hτk ▸ ENat.natCast_le_natCast.mpr hnm
          have hn_le2 : (n : ℕ∞) ≤ G.predictableStoppingTime (k + 1) x :=
            (ENat.natCast_le_natCast.mpr hnm).trans hτk1
          dsimp only [Gk]
          rw [stoppedAt_apply, stoppedAt_apply, min_eq_left hn_le2, min_eq_left hn_le1, sub_self]
        · rw [Set.indicator_of_notMem hx]
      · rw [← dyadicCondExp_def, ha_smul, dyadicCondExp_smul, Pi.smul_apply, smul_eq_mul,
          mul_inv_cancel_left₀ hμ_ne]
        dsimp only [cylSet]
        rw [dyadicCondExp_indicator_of_measurableSet
            (measurableSet_dyadicMeasurableSpace_dyadicCylinder hmn.le _)
            ((hg_int (k + 1)).sub (hg_int k)),
          dyadicCondExp_sub n (hg_int (k + 1)) (hg_int k), hg_ce (k + 1) n, hg_ce k n]
    · dsimp only [μ_fam]; rw [ite_eq_right hact, ite_eq_right hact, zero_mul]
  have hterm_summable : ∀ (n : ℕ) (x : CantorGroup),
      Summable (fun p_idx : ι ↦ μ_fam p_idx * walshPartialSum (2 ^ n) (a_fam p_idx) x) :=
    fun n x ↦
    Summable.of_norm_bounded ((summable_abs_of_summable_rpow hp hp1 hμ_fam_sum).mul_right
      ((2 : ℝ) ^ ((n : ℝ) / p))) fun p_idx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((ha_fam p_idx).abs_walshPartialSum_two_pow_le hp n x)
        (abs_nonneg _)
  have hG_hasSum : ∀ (n : ℕ) (x : CantorGroup),
      HasSum (fun p_idx : ι ↦ μ_fam p_idx * walshPartialSum (2 ^ n) (a_fam p_idx) x) (G n x) := by
    intro n x
    have hsum_all := hterm_summable n x
    have htsum_eq : (∑' p_idx : ι, μ_fam p_idx * walshPartialSum (2 ^ n) (a_fam p_idx) x) =
        G n x := by
      have h1 : (∑' p_idx : ι, μ_fam p_idx * walshPartialSum (2 ^ n) (a_fam p_idx) x) =
          ∑' k : ℤ, ∑' idx : CylIdx,
            μ_fam (k, idx) * walshPartialSum (2 ^ n) (a_fam (k, idx)) x :=
        hsum_all.tsum_prod' fun k ↦ hsum_all.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
      rw [h1]
      have hinner_eq : ∀ k : ℤ, (∑' idx : CylIdx,
            μ_fam (k, idx) * walshPartialSum (2 ^ n) (a_fam (k, idx)) x) =
          Gk (k + 1) n x - Gk k n x := fun k ↦ by
        simp_rw [hterm_eval k _ n x]
        by_cases hx_fin : G.predictableStoppingTime k x < ⊤
        · have hx_mem : x ∈ ⋃ idx ∈ {idx : CylIdx |
              G.predictableStoppingTime k (cylCenter idx) = idx.1}, cylSet idx := by
            rw [biUnion_active_cylSet]; exact hx_fin
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx_mem
          obtain ⟨idx₀, hact₀, hx₀⟩ := hx_mem
          rw [tsum_eq_single idx₀]
          · rw [ite_eq_left hact₀, Set.indicator_of_mem hx₀]; rfl
          · intro idx hne
            by_cases hact : isAct (k, idx)
            · rw [ite_eq_left hact, Set.indicator_of_notMem]
              intro hx_in
              exact hne (Set.disjoint_left.mp
                (pairwiseDisjoint_active_cylSet k G hact hact₀ hne) hx_in hx₀ |>.elim)
            · simp [hact]
        · have hzero_fn : (fun idx : CylIdx ↦ if isAct (k, idx)
              then (cylSet idx).indicator (Gk (k + 1) n - Gk k n) x else 0) =
                fun _ ↦ (0 : ℝ) := funext fun idx ↦ by
            by_cases hact : isAct (k, idx)
            · rw [ite_eq_left hact, Set.indicator_of_notMem]
              intro hx_in
              apply hx_fin
              change x ∈ {y | G.predictableStoppingTime k y < ⊤}
              rw [← biUnion_active_cylSet]
              exact Set.mem_biUnion hact hx_in
            · simp [hact]
          rw [hzero_fn, tsum_zero]
          have hx_top : G.predictableStoppingTime k x = ⊤ :=
            eq_top_iff.mpr (not_lt.mp hx_fin)
          have hx_top1 : G.predictableStoppingTime (k + 1) x = ⊤ :=
            top_le_iff.mp (hx_top ▸ G.predictableStoppingTime_le_succ k x)
          dsimp only [Gk]
          rw [stoppedAt_apply, stoppedAt_apply, hx_top, hx_top1]
          simp only [min_top_right, sub_self]
      simp_rw [hinner_eq]
      have hv_sum : Summable (fun k : ℤ ↦ Gk (k + 1) n x - Gk k n x) := by
        have hprod := hsum_all.prod
        simpa [hinner_eq] using hprod
      have hhi : ∃ K : ℤ, ∀ k ≥ K, Gk k n x = G n x := by
        have hmeas_maxN : Measurable[dyadicMeasurableSpace n] (G.maximalFunN n) :=
          measurable_dyadicMeasurableSpace_iff.mpr fun u v huv ↦ by
            simp_rw [maximalFunN_def]
            exact Finset.sup'_congr nonempty_range_add_one rfl fun r hr ↦ by
              rw [G.const_on_dyadicCylinder r
                (dyadicCylinder_anti u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) huv)]
        obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace hmeas_maxN
        obtain ⟨K, hK⟩ := exists_int_gt M
        refine ⟨K, fun k hk ↦ ?_⟩
        have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ K := by
          rcases le_or_gt 0 K with h0 | hneg
          · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
            norm_cast; exact Nat.le_of_lt Nat.lt_two_pow_self
          · exact (Int.cast_nonpos.mpr hneg.le).trans (by positivity)
        have hpow_gt : M < (2 : ℝ) ^ k :=
          hK.trans_le (hK_le.trans (zpow_le_zpow_right₀ one_le_two hk))
        have hn_le_τ : (n : ℕ∞) ≤ G.predictableStoppingTime k x := by
          rw [predictableStoppingTime_def]
          split_ifs with hex
          · rw [ENat.natCast_le_natCast]
            by_contra! hlt
            have hfind_spec := Nat.find_spec hex
            let m₀ := Nat.find hex
            have hm0_le : m₀ + 1 ≤ n := hlt
            have h1 : |G (m₀ + 1) x| ≤ M :=
              (G.abs_le_maximalFunN hm0_le x).trans ((le_abs_self _).trans (hM x))
            have h2 : |G (m₀ + 1) (x + cantorBitVec m₀)| ≤ M :=
              (G.abs_le_maximalFunN hm0_le _).trans ((le_abs_self _).trans (hM _))
            have hmax : max |G (m₀ + 1) x| |G (m₀ + 1) (x + cantorBitVec m₀)| ≤ M :=
              max_le h1 h2
            linarith
          · exact le_top
        dsimp only [Gk]
        rw [stoppedAt_apply, min_eq_left hn_le_τ, ENat.toNat_natCast]
      exact tsum_int_succ_sub_eq hv_sum hhi
        fun k ↦ G.abs_stoppedAt_predictableStoppingTime_le k hG0 n x
    exact htsum_eq ▸ hsum_all.hasSum
  let e : ℕ ≃ Option ι := natEquivOptionIntProdCyl
  let a_opt : Option ι → CantorGroup → ℝ := fun o ↦ match o with
    | none => fun _ ↦ 1
    | some p_idx => a_fam p_idx
  let μ_opt : Option ι → ℝ := fun o ↦ match o with
    | none => c₀
    | some p_idx => μ_fam p_idx
  refine ⟨fun k ↦ a_opt (e k), fun k ↦ μ_opt (e k), ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    rcases he : e k with _ | p_idx
    · simp only [a_opt]; exact isSimpleDyadicAtom_const_one p
    · simp only [a_opt]; exact ha_fam p_idx
  · rw [show (fun k ↦ |μ_opt (e k)| ^ p) = (fun o ↦ |μ_opt o| ^ p) ∘ ⇑e from rfl, e.summable_iff]
    exact (tsum_option_eq (f := fun o ↦ |μ_opt o| ^ p) hμ_fam_sum).1
  · intro n x
    rw [show (fun k ↦ μ_opt (e k) * walshPartialSum (2 ^ n) (a_opt (e k)) x) =
        (fun o ↦ μ_opt o * walshPartialSum (2 ^ n) (a_opt o) x) ∘ ⇑e from rfl, e.hasSum_iff]
    have h_opt := tsum_option_eq (f := fun o ↦ μ_opt o * walshPartialSum (2 ^ n) (a_opt o) x)
      (hterm_summable n x)
    have hsum_opt : (∑' o : Option ι, μ_opt o * walshPartialSum (2 ^ n) (a_opt o) x) = F n x := by
      rw [h_opt.2]
      have hnone : μ_opt none * walshPartialSum (2 ^ n) (a_opt none) x = c₀ := by
        dsimp only [μ_opt, a_opt]
        rw [← dyadicCondExp_def, dyadicCondExp_const, mul_one]
      have hsome : (∑' p_idx : ι, μ_opt (some p_idx) *
          walshPartialSum (2 ^ n) (a_opt (some p_idx)) x) = G n x := (hG_hasSum n x).tsum_eq
      rw [hnone, hsome]; simp [G]
    exact hsum_opt ▸ h_opt.1.hasSum
  · change ∑' c, |μ_opt (e c)| ^ p ≤ C_p * F.hardyNorm p ^ p
    rw [e.tsum_eq (fun o ↦ |μ_opt o| ^ p),
      (tsum_option_eq (f := fun o ↦ |μ_opt o| ^ p) hμ_fam_sum).2]
    have hc₀_real : |c₀| ^ p ≤ F.hardyNorm p ^ p := by
      have hle := hc₀_le
      rw [← ofReal_hardyNorm hF, ENNReal.ofReal_rpow_of_nonneg hF_norm_nn hp.le] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    change |c₀| ^ p + ∑' p_idx : ι, |μ_fam p_idx| ^ p ≤ C_p * F.hardyNorm p ^ p
    calc |c₀| ^ p + ∑' p_idx : ι, |μ_fam p_idx| ^ p
        ≤ F.hardyNorm p ^ p + 2 * C_zero * F.hardyNorm p ^ p :=
          add_le_add hc₀_real hμ_fam_tsum_le
      _ = C_p * F.hardyNorm p ^ p := by dsimp only [C_p]; ring

/-- Weisz atomic characterization of $H_p(G)$ ($0 < p \le 1$): a dyadic martingale $F$ belongs to
$H_p(G)$ iff it admits a representation $F_n = \sum_{k=0}^\infty \mu_k S_{2^n} a_k$ with simple
dyadic $p$-atoms $(a_k)$ and $\sum_{k=0}^\infty |\mu_k|^p < \infty$. -/
theorem memHardy_iff_exists_atomic_decomp {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (F : DyadicMartingale) :
    F.MemHardy p ↔ ∃ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ),
      (∀ k, IsSimpleDyadicAtom p (a k)) ∧
      Summable (fun k ↦ |μ_seq k| ^ p) ∧
      ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x) := by
  refine ⟨fun hF ↦ ?_, fun ⟨a, μ_seq, ha, hμ, hF⟩ ↦ ?_⟩
  · obtain ⟨_, _, hex⟩ := exists_atomic_decomp_of_memHardy hp hp1
    obtain ⟨a, μ_seq, ha, hμ, hsum, _⟩ := hex F hF
    exact ⟨a, μ_seq, ha, hμ, hsum⟩
  · rw [eq_atomicMartingale_of_hasSum hp hp1 ha hμ hF]
    exact memHardy_atomicMartingale hp hp1 ha hμ

/-- Atomic Hardy infimum norm $\inf \bigl(\sum_{k=0}^\infty |\mu_k|^p\bigr)^{1/p}$ over all simple
$p$-atomic representations of $F$ (`⊤` if no representation exists). -/
noncomputable def atomicENNorm (p : ℝ) (F : DyadicMartingale) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ),
    (∀ k, IsSimpleDyadicAtom p (a k)) ∧
    Summable (fun k ↦ |μ_seq k| ^ p) ∧
    (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) ∧
    r = (ENNReal.ofReal (∑' k, |μ_seq k| ^ p)) ^ (1 / p)}

/-- Definitional formula for `DyadicMartingale.atomicENNorm`. -/
theorem atomicENNorm_def (p : ℝ) (F : DyadicMartingale) :
    F.atomicENNorm p = sInf {r : ℝ≥0∞ | ∃ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ),
      (∀ k, IsSimpleDyadicAtom p (a k)) ∧
      Summable (fun k ↦ |μ_seq k| ^ p) ∧
      (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) ∧
      r = (ENNReal.ofReal (∑' k, |μ_seq k| ^ p)) ^ (1 / p)} := by rfl

/-- Sharp upper bound $\|F\|_{H_p} \le \|F\|_{H_p^{\mathrm{atom}}}$ ($C_p = 1$) for $0 < p \le 1$.
-/
theorem hardyENNorm_le_atomicENNorm {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (F : DyadicMartingale) :
    F.hardyENNorm p ≤ F.atomicENNorm p := by
  rw [atomicENNorm_def]
  refine le_sInf fun r hr ↦ ?_
  obtain ⟨a, μ_seq, ha, hμ, hsum, rfl⟩ := hr
  have hle := hardyENNorm_atomicMartingale_rpow_le hp hp1 ha hμ
  rw [← eq_atomicMartingale_of_hasSum hp hp1 ha hμ hsum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ] at hle
  have h1 := ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1

/-- Two-sided infimum quasinorm equivalence for `F.hardyENNorm p` and `F.atomicENNorm p`
($0 < p \le 1$), with sharp upper constant $1$. -/
theorem exists_atomic_sInf_bounds {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ c_p > 0, ∀ F : DyadicMartingale,
      c_p * (F.atomicENNorm p).toReal ≤ F.hardyNorm p ∧
        F.hardyENNorm p ≤ F.atomicENNorm p := by
  obtain ⟨C_p, hC_p_pos, hex⟩ := exists_atomic_decomp_of_memHardy hp hp1
  refine ⟨C_p ^ (-(1 / p)), by positivity, fun F ↦ ?_⟩
  refine ⟨?_, hardyENNorm_le_atomicENNorm hp hp1 F⟩
  by_cases hF : F.MemHardy p
  · obtain ⟨a, μ_seq, ha, hμ, hsum, hbound⟩ := hex F hF
    have hinf_le : F.atomicENNorm p ≤
        (ENNReal.ofReal (∑' k, |μ_seq k| ^ p)) ^ (1 / p) :=
      sInf_le ⟨a, μ_seq, ha, hμ, hsum, rfl⟩
    have htoReal : (F.atomicENNorm p).toReal ≤ (∑' k, |μ_seq k| ^ p) ^ (1 / p) := by
      have hne_top : (ENNReal.ofReal (∑' k, |μ_seq k| ^ p)) ^ (1 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top
      have hle_toReal := ENNReal.toReal_mono hne_top hinf_le
      rwa [ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity)
        (one_div_nonneg.mpr hp.le), ENNReal.toReal_ofReal (by positivity)] at hle_toReal
    have hF_nn : 0 ≤ F.hardyNorm p := by rw [hardyNorm_def]; positivity
    have hpow_le : (∑' k, |μ_seq k| ^ p) ^ (1 / p) ≤
        C_p ^ (1 / p) * F.hardyNorm p := by
      calc (∑' k, |μ_seq k| ^ p) ^ (1 / p)
          ≤ (C_p * F.hardyNorm p ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hbound (one_div_nonneg.mpr hp.le)
        _ = C_p ^ (1 / p) * (F.hardyNorm p ^ p) ^ (1 / p) :=
            Real.mul_rpow hC_p_pos.le (by positivity)
        _ = C_p ^ (1 / p) * F.hardyNorm p := by
            rw [← Real.rpow_mul hF_nn, mul_one_div_cancel hp.ne', Real.rpow_one]
    calc C_p ^ (-(1 / p)) * (F.atomicENNorm p).toReal
        ≤ C_p ^ (-(1 / p)) * (C_p ^ (1 / p) * F.hardyNorm p) :=
          mul_le_mul_of_nonneg_left (htoReal.trans hpow_le) (by positivity)
      _ = F.hardyNorm p := by
          rw [← mul_assoc, ← Real.rpow_add hC_p_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · have htop : F.hardyENNorm p = ⊤ := top_le_iff.mp (not_lt.mp (by rwa [← memHardy_iff]))
    have hatom_top : F.atomicENNorm p = ⊤ :=
      top_le_iff.mp (htop ▸ hardyENNorm_le_atomicENNorm hp hp1 F)
    simp [hardyNorm_def, htop, hatom_top]

end DyadicMartingale

end MeasureTheory
