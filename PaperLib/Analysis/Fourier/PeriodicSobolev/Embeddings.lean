module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

/-!
# Periodic Sobolev Spaces on Scaled Tori: Agmon and Sobolev Embeddings

This module develops general-dimension Hilbert--Schmidt lattice summability for
`2 * s > d`, the decoupled supercritical Sobolev embeddings
$H^m_{\mathrm{per}}([0, L]^d) \hookrightarrow C^0(\mathbb{T}^d) \cap L^\infty \hookrightarrow
L^p([0, L]^d)$ for $2m > d$ and $p \in [0, \infty]$, and the Sobolev embeddings
$H^1_{\mathrm{per}}([0, L]^d) \hookrightarrow L^6([0, L]^d) \hookrightarrow L^p([0, L]^d)$ for
$d \le 3$ and $p \in [0, 6]$ on `UnitAddTorus.PeriodicSobolev d L m`
($H^m_{\mathrm{per}}([0, L]^d)$), together with general-dimension `d ≥ 1` examples.

## Main declarations

* `PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_inv_rpow`,
  `PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow`:
  lattice summability of $(1 + |2\pi k / L|^2)^{-s}$ on $\mathbb{Z}^d$ for real $2s > d$ and
  integer $2m > d$.
* `PaperLib.UnitAddTorus.PeriodicSobolev.exists_continuous_rep_and_sup_bound`,
  `PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_top_le`,
  `PaperLib.UnitAddTorus.PeriodicSobolev.memLp_of_gt_half_dim`,
  `PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_le_of_gt_half_dim`:
  supercritical Sobolev embeddings $H^m_{\mathrm{per}}([0, L]^d) \hookrightarrow C^0(\mathbb{T}^d)
  \cap L^\infty \hookrightarrow L^p([0, L]^d)$ for $2m > d$ and arbitrary $p \in [0, \infty]$.
* `PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one`,
  `PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_le_periodicSobolev_one`:
  Sobolev embeddings $H^1_{\mathrm{per}}([0, L]^d) \hookrightarrow L^6([0, L]^d) \hookrightarrow
  L^p([0, L]^d)$ for $d \le 3$ and $p \le 6$.

## References

* V. G. Maz'ja, *Sobolev Spaces*, Springer, 1985.
* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier-Stokes equations*,
  Comm. Pure Appl. Math. 41 (1988), no. 7, 891--907.
* L. E. Payne, *A bound for the optimal constant in an inequality of Ladyzhenskaya and Solonnikov*,
  IMA J. Appl. Math. 72 (2007), no. 5, 563--569.
* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace PaperLib.UnitAddTorus

/-! ### 1. Shared Real Trigonometric Fourier Helpers -/

section TrigHelpers

private theorem ne_neg_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem mem_symmClosure_iff_emb {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private theorem norm_mFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖mFourier k x‖ = 1 := by
  change ‖∏ i : Fin d, AddCircle.fourier (T := (1 : ℝ)) (k i) (x i)‖ = 1
  simp [AddCircle.fourier_apply, Circle.norm_coe]

private theorem integral_fourier_haarAddCircle_unit (k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier (T := (1 : ℝ)) k x ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, Pi.single_apply, eq_comm] using
    congrFun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) k) 0

private theorem integral_mFourier_vol {d : ℕ} (k : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), mFourier k x = if k = 0 then 1 else 0 := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  change ∫ x : Fin d → UnitAddCircle, (∏ i : Fin d, AddCircle.fourier (T := (1 : ℝ)) (k i) (x i))
      ∂Measure.pi (fun _ : Fin d ↦ AddCircle.haarAddCircle) =
    if k = 0 then 1 else 0
  rw [integral_fintype_prod_eq_prod (fun i (x : UnitAddCircle) ↦ AddCircle.fourier (T :=
      (1 : ℝ)) (k i) x)]
  simp_rw [integral_fourier_haarAddCircle_unit]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem torusCoeff_realMode {d : ℕ} (c s : ℝ) (k n : Fin d → ℤ) :
    let f : UnitAddTorus (Fin d) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin d)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_mFourier_vol, integral_mFourier_vol, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private theorem torusCoeff_finset_realTrigSum {d : ℕ} (T : Finset (Fin d → ℤ))
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin d → ℤ) :
    let F : UnitAddTorus (Fin d) → ℝ := fun z ↦
      ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)
    torusCosCoeff F n = (if n ∈ T then c n else 0) ∧
    torusSinCoeff F n = (if n ∈ T then s n else 0) := by
  intro F
  have hmode (k : Fin d → ℤ) : Continuous fun z : UnitAddTorus (Fin d) ↦
      c k * (mFourier k z).re - s k * (mFourier k z).im := by fun_prop
  have hhs0 : s 0 = 0 := by have := hs 0; simp at this; linarith
  have hpair_sub (hnT : n ∈ T) : ({n, -n} : Finset (Fin d → ℤ)) ⊆ T := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl; exacts [hnT, (hT n).2 hnT]
  constructor
  · have hsum : torusCosCoeff F n = ∑ k ∈ T,
        torusCosCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusCosCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_re.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).1]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp
      · have hne := ne_neg_of_ne_zero hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]; simp [hn0, hne, hc n]
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]
  · have hsum : torusSinCoeff F n = ∑ k ∈ T,
        torusSinCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusSinCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_im.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).2]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp [hhs0]
      · have hne := ne_neg_of_ne_zero hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]; simp [hn0, hne, hs n]
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]

end TrigHelpers

/-! ### 2. General-Dimension Lattice Summability and Supercritical Embeddings -/

section LatticeAndSupercritical

/-- **General-dimension Hilbert--Schmidt lattice summability**: for every dimension `d : ℕ`,
period `L > 0`, and real exponent `s : ℝ` with `2 * s > d`,
`∑_{k ∈ ℤ^d} (1 + |2π k / L|²)^{-s} < ∞`. -/
theorem summable_inv_one_add_periodicFreqSq_inv_rpow {d : ℕ} {L s : ℝ}
    (hL : 0 < L) (hs : (d : ℝ) < 2 * s) :
    Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ (-s) := by
  have hs_pos : 0 < s := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  let box : ℕ → Finset (Fin d → ℤ) := fun j ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)
  let shell : ℕ → Finset (Fin d → ℤ) := fun j ↦
    if j = 0 then box 0 else (box j).filter fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|
  let c : ℝ := (2 * Real.pi / L) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos (by positivity) hL)
  let r : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2 * s)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let B : ℕ → ℝ := fun j ↦ if j = 0 then (box 0).card else (5 : ℝ) ^ d * c ^ (-s) * r ^ j
  have hB_sum : Summable B := by
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity) _) hr_lt_one).mul_left
      ((5 : ℝ) ^ d * c ^ (-s))).congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset fun j hj ↦ ?_
    by_contra hj0
    exact hj (by simp [B, r, show j ≠ 0 from by simpa only [Set.mem_singleton_iff] using hj0])
  have hshell_le (j : ℕ) : ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) ≤ B j := by
    by_cases hj : j = 0
    · subst hj; simp only [shell, B, ↓reduceIte]
      calc ∑ k ∈ box 0, (1 + periodicFreqSq L k) ^ (-s)
          ≤ ∑ _k ∈ box 0, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_periodicFreqSq L k) (by linarith)
        _ = ((box 0).card : ℝ) := by simp
    · simp only [shell, B, hj, ↓reduceIte]
      have hcard_box : ((box j).card : ℝ) ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by
        have hIcc : (Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)).card =
            2 * 2 ^ (j + 1) + 1 := by
          rw [Int.card_Icc, show (2 ^ (j + 1) : ℤ) + 1 - -(2 ^ (j + 1) : ℤ) =
              ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have hbox_card : (box j).card = (2 * 2 ^ (j + 1) + 1) ^ d := by
          simp only [box, Fintype.card_piFinset, hIcc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hbox_card, Nat.cast_pow]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hstep : ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ j := by
          push_cast; rw [pow_succ]; linarith
        calc ((2 * 2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ d
            ≤ (5 * (2 : ℝ) ^ j) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep d
          _ = (5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by rw [mul_pow, ← pow_mul, mul_comm j d, pow_mul]
      have hterm : ∀ k ∈ (box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|),
          (1 + periodicFreqSq L k) ^ (-s) ≤ c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j := fun k hk ↦ by
        obtain ⟨-, ⟨i, hi⟩⟩ := Finset.mem_filter.1 hk
        have hki : (2 : ℝ) ^ j ≤ |(k i : ℝ)| := by exact_mod_cast hi
        have hfreq : c * (4 : ℝ) ^ j ≤ periodicFreqSq L k := by
          have hsq : (4 : ℝ) ^ j ≤ (k i : ℝ) ^ 2 := by
            rw [← sq_abs, show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
              rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
            exact pow_le_pow_left₀ (by positivity) hki 2
          rw [periodicFreqSq_def]
          exact (show c * (4 : ℝ) ^ j ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 by
            rw [show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = c * (k i : ℝ) ^ 2 by dsimp [c]; ring]
            exact mul_le_mul_of_nonneg_left hsq hc_pos.le).trans
            (Finset.single_le_sum (f := fun r : Fin d ↦ (2 * Real.pi * (k r : ℝ) / L) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith :
          c * (4 : ℝ) ^ j ≤ 1 + periodicFreqSq L k) (by linarith)).trans_eq ?_
        rw [Real.mul_rpow hc_pos.le (by positivity)]
        have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ (2 : ℝ)) ^ (j : ℝ) := by
          rw [← Real.rpow_natCast (4 : ℝ) j]; norm_num
        rw [h4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * s)) j, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      have hr_eq : ((2 : ℝ) ^ d) ^ j * ((2 : ℝ) ^ (-2 * s)) ^ j = r ^ j := by
        rw [← mul_pow]; congr 1; dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by positivity)]; congr 1; ring
      calc ∑ k ∈ (box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|),
            (1 + periodicFreqSq L k) ^ (-s)
          ≤ (((box j).filter (fun k ↦ ∃ i : Fin d, (2 ^ j : ℤ) ≤ |k i|)).card : ℝ) *
              (c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j) := by simpa using Finset.sum_le_sum hterm
        _ ≤ ((5 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j) * (c ^ (-s) * ((2 : ℝ) ^ (-2 * s)) ^ j) :=
          mul_le_mul_of_nonneg_right
            ((Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hcard_box) (by positivity)
        _ = (5 : ℝ) ^ d * c ^ (-s) * r ^ j := by rw [← hr_eq]; ring
  have hcover (k : Fin d → ℤ) : ∃ j : ℕ, k ∈ shell j := by
    by_cases h0 : k ∈ box 0
    · exact ⟨0, by simp [shell, h0]⟩
    · let M : ℕ := Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
      have hM_gt2 : 2 < M := by
        by_contra hle; push Not at hle; apply h0
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
        have hi := (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs)
          (Finset.mem_univ i)).trans hle
        exact abs_le.1 (by rw [← Int.natCast_natAbs]; exact_mod_cast hi)
      let j : ℕ := Nat.log 2 M
      have hj_pos : 0 < j := Nat.log_pos (by norm_num) (by omega)
      refine ⟨j, ?_⟩
      simp only [shell, hj_pos.ne', ↓reduceIte, Finset.mem_filter, box, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨fun i ↦ abs_le.1 (by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Finset.le_sup (f := fun r : Fin d ↦ (k r).natAbs)
          (Finset.mem_univ i)).trans (Nat.lt_pow_succ_log_self (by norm_num) M).le), ?_⟩
      rcases isEmpty_or_nonempty (Fin d) with hempty | _
      · exfalso; apply h0; simp only [box, Fintype.mem_piFinset]; exact fun i ↦ hempty.elim i
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun i : Fin d ↦ (k i).natAbs
        refine ⟨i, ?_⟩; rw [← Int.natCast_natAbs]
        exact_mod_cast (hi ▸ Nat.pow_log_le_self 2 (by omega : M ≠ 0) : 2 ^ j ≤ (k i).natAbs)
  refine summable_of_sum_le (c := ∑' j : ℕ, B j) (fun k ↦ Real.rpow_nonneg
    (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le _) fun S ↦ ?_
  choose idx hidx using hcover
  let N := S.sup idx + 1
  have hS_sub : S ⊆ (Finset.range N).biUnion shell := fun k hk ↦
    Finset.mem_biUnion.2
      ⟨idx k, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hk)), hidx k⟩
  have hbiUnion_le : ∀ n : ℕ,
      ∑ k ∈ (Finset.range n).biUnion shell, (1 + periodicFreqSq L k) ^ (-s) ≤
        ∑ j ∈ Finset.range n, ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) := by
    intro n; induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hident := Finset.sum_union_inter (s₁ := shell m)
        (s₂ := (Finset.range m).biUnion shell) (f := fun k ↦ (1 + periodicFreqSq L k) ^ (-s))
      have hge : 0 ≤ ∑ k ∈ shell m ∩ (Finset.range m).biUnion shell,
          (1 + periodicFreqSq L k) ^ (-s) := Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le _
      linarith
  calc ∑ k ∈ S, (1 + periodicFreqSq L k) ^ (-s)
      ≤ ∑ k ∈ (Finset.range N).biUnion shell, (1 + periodicFreqSq L k) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦
          Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le _
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ shell j, (1 + periodicFreqSq L k) ^ (-s) := hbiUnion_le N
    _ ≤ ∑ j ∈ Finset.range N, B j := Finset.sum_le_sum fun j _ ↦ hshell_le j
    _ ≤ ∑' j : ℕ, B j := hB_sum.sum_le_tsum (Finset.range N) fun j _ ↦ by
        dsimp only [B]; split_ifs <;> positivity

/-- **Integer-order lattice summability**: for every dimension `d : ℕ`, order `m : ℕ` with
`d < 2 * m`, and period `L > 0`, `∑_{k ∈ ℤ^d} ((1 + |2π k / L|²)^m)^{-1} < ∞`. -/
theorem summable_inv_one_add_periodicFreqSq_pow {d m : ℕ} (hm : d < 2 * m)
    {L : ℝ} (hL : 0 < L) :
    Summable fun k : Fin d → ℤ ↦ ((1 + periodicFreqSq L k) ^ m)⁻¹ := by
  have hs : (d : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hm
  refine (summable_inv_one_add_periodicFreqSq_inv_rpow hL hs).congr fun k ↦ ?_
  rw [Real.rpow_neg (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)).le,
    Real.rpow_natCast]

namespace PeriodicSobolev

open _root_.UnitAddTorus.PeriodicSobolev

private theorem summable_abs_coeffs_of_gt_half_dim {d m : ℕ} (hm : d < 2 * m)
    {L : ℝ} [hL : Fact (0 < L)] (u : PeriodicSobolev d L m) :
    Summable (fun k : Fin d → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ∧
      ∑' k : Fin d → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        Real.sqrt (2 * (∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹) / L ^ d) *
          ‖u‖ := by
  let Sm : ℝ := ∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹
  have hSm_sum := summable_inv_one_add_periodicFreqSq_pow hm hL.out
  have hSm_pos : 0 < Sm := lt_of_lt_of_le
    (by simp : (0 : ℝ) < ((1 + periodicFreqSq (d := d) L 0) ^ m)⁻¹)
    (hSm_sum.le_tsum 0 fun _ _ ↦ inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m _).le)
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hnorm_sum := (memPeriodicSobolev_iff L m u.val).1 u.mem
  have hpt_amgm (t : ℝ) (ht : 0 < t) (k : Fin d → ℤ) :
      |torusCosCoeff u.val k| + |torusSinCoeff u.val k| ≤
        t * ((1 + periodicFreqSq L k) ^ m)⁻¹ +
          (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hw : 0 < (1 + periodicFreqSq L k) ^ m := one_add_periodicFreqSq_pow_pos L m k
    let a : ℝ := Real.sqrt (t * ((1 + periodicFreqSq L k) ^ m)⁻¹)
    let b : ℝ := Real.sqrt ((2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ m *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)))
    have ha2 : a ^ 2 = t * ((1 + periodicFreqSq L k) ^ m)⁻¹ := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := Real.sq_sqrt (by positivity)
    have h4ab : (2 * a * b) ^ 2 = 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = (4 * t * (2 * t)⁻¹) * (((1 + periodicFreqSq L k) ^ m)⁻¹ *
              (1 + periodicFreqSq L k) ^ m) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by rw [ha2, hb2]; ring
        _ = 2 * 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [inv_mul_cancel₀ hw.ne']; congr 1; field_simp [ht.ne']; ring
        _ = _ := by ring
    have h1 : (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 ≤ (2 * a * b) ^ 2 := by
      rw [h4ab]; nlinarith [sq_nonneg (|torusCosCoeff u.val k| - |torusSinCoeff u.val k|),
        sq_abs (torusCosCoeff u.val k), sq_abs (torusSinCoeff u.val k)]
    have hlin : |torusCosCoeff u.val k| + |torusSinCoeff u.val k| ≤ 2 * a * b := by
      nlinarith [abs_nonneg (torusCosCoeff u.val k), abs_nonneg (torusSinCoeff u.val k),
        mul_nonneg (Real.sqrt_nonneg (t * ((1 + periodicFreqSq L k) ^ m)⁻¹))
          (Real.sqrt_nonneg ((2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ m *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))))]
    nlinarith [sq_nonneg (a - b), ha2, hb2]
  have hsum : Summable fun k : Fin d → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hpt_amgm 1 zero_lt_one)
      ((hSm_sum.mul_left 1).add (hnorm_sum.mul_left (2 * 1)⁻¹))
  refine ⟨hsum, ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · obtain rfl : u = 0 := norm_eq_zero.1 hu0
    have hzero : (fun k : Fin d → ℤ ↦ |torusCosCoeff (0 : PeriodicSobolev d L m).val k| +
        |torusSinCoeff (0 : PeriodicSobolev d L m).val k|) = fun _ ↦ 0 := funext fun k ↦ by
      rw [val_zero, torusCosCoeff_zero_periodic hL.out, torusSinCoeff_zero_periodic hL.out]; simp
    rw [hzero, tsum_zero, hu0, mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hE : ∑' k : Fin d → ℤ, (1 + periodicFreqSq L k) ^ m *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) = ‖u‖ ^ 2 / L ^ d := by
      rw [eq_div_iff hLd_pos.ne', mul_comm, ← norm_sq_eq_tsum u]
    let t : ℝ := Real.sqrt (‖u‖ ^ 2 / (2 * L ^ d * Sm))
    have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have htsum_le : ∑' k : Fin d → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d) := by
      calc ∑' k : Fin d → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|)
          ≤ ∑' k : Fin d → ℤ, (t * ((1 + periodicFreqSq L k) ^ m)⁻¹ +
              (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ m *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
            hsum.tsum_le_tsum (hpt_amgm t ht_pos)
              ((hSm_sum.mul_left t).add (hnorm_sum.mul_left (2 * t)⁻¹))
        _ = t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d) := by
            rw [(hSm_sum.mul_left t).tsum_add (hnorm_sum.mul_left (2 * t)⁻¹),
              tsum_mul_left, tsum_mul_left, hE]
    have hsimp :
        t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d) = Real.sqrt (2 * Sm / L ^ d) * ‖u‖ := by
      have hsq_eq : (t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d)) ^ 2 =
          (Real.sqrt (2 * Sm / L ^ d) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have ht2 : t ^ 2 = ‖u‖ ^ 2 / (2 * L ^ d * Sm) := Real.sq_sqrt (by positivity)
        have hstep : (t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d)) ^ 2 =
            t ^ 2 * Sm ^ 2 + Sm * (‖u‖ ^ 2 / L ^ d) +
              (4 * t ^ 2)⁻¹ * (‖u‖ ^ 2 / L ^ d) ^ 2 := by field_simp [ht_pos.ne']; ring
        rw [hstep, ht2]; field_simp [hLd_pos.ne', hSm_pos.ne', hu_pos.ne']; ring
      nlinarith [show 0 ≤ t * Sm + (2 * t)⁻¹ * (‖u‖ ^ 2 / L ^ d) by positivity,
        show 0 ≤ Real.sqrt (2 * Sm / L ^ d) * ‖u‖ by positivity]
    exact htsum_le.trans_eq hsimp

/-- **Supercritical continuous Sobolev embedding**
$H^m_{\mathrm{per}}([0, L]^d) \hookrightarrow C^0(\mathbb{T}^d)$ for `d < 2 * m`:
there exists a uniform constant `C > 0` (depending only on `d`, `m`, and `L`) such that every
`u : PeriodicSobolev d L m` admits a continuous representative `uCont` agreeing a.e. with `u.val`
on `periodicBoxMeasure d L` and obeying `|uCont x| ≤ C * ‖u‖` everywhere. -/
theorem exists_continuous_rep_and_sup_bound {d m : ℕ} (hm : d < 2 * m)
    (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L m,
      ∃ uCont : C(UnitAddTorus (Fin d), ℝ),
        (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] uCont ∧
        ∀ x : UnitAddTorus (Fin d), |uCont x| ≤ C * ‖u‖ := by
  let Sm : ℝ := ∑' k : Fin d → ℤ, ((1 + periodicFreqSq L k) ^ m)⁻¹
  have hSm_pos : 0 < Sm := lt_of_lt_of_le
    (by simp : (0 : ℝ) < ((1 + periodicFreqSq (d := d) L 0) ^ m)⁻¹)
    ((summable_inv_one_add_periodicFreqSq_pow hm hL.out).le_tsum 0 fun _ _ ↦
      inv_nonneg.2 (one_add_periodicFreqSq_pow_pos L m _).le)
  let C0 : ℝ := Real.sqrt (2 * Sm / L ^ d)
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hC0_pos : 0 < C0 := Real.sqrt_pos.2 (by positivity)
  refine ⟨C0, hC0_pos, fun u ↦ ?_⟩
  obtain ⟨hsum_abs, hsum_bd⟩ := summable_abs_coeffs_of_gt_half_dim hm u
  let term : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im, by fun_prop⟩
  have hterm_norm (k : Fin d → ℤ) :
      ‖term k‖ ≤ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    change |torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im| ≤ _
    have hre : |(mFourier k x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k x)
    have him : |(mFourier k x).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply k x)
    calc |torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im|
        ≤ |torusCosCoeff u.val k| * |(mFourier k x).re| +
            |torusSinCoeff u.val k| * |(mFourier k x).im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by gcongr
      _ = _ := by ring
  have hterm_sum : Summable term := Summable.of_norm_bounded hsum_abs hterm_norm
  let uCont : C(UnitAddTorus (Fin d), ℝ) := ∑' k : Fin d → ℤ, term k
  have huCont_norm : ‖uCont‖ ≤ C0 * ‖u‖ :=
    (tsum_of_norm_bounded hsum_abs.hasSum hterm_norm).trans hsum_bd
  have huCont_pt (x : UnitAddTorus (Fin d)) : |uCont x| ≤ C0 * ‖u‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm uCont x)).trans
      huCont_norm
  have huCont_memLp : MemLp (uCont : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) :=
    uCont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcoeff_cont (w : UnitAddTorus (Fin d) → ℝ) (hw : Continuous w) (hwb : ∀ x, |w x| ≤ 1) :
      Continuous fun f : C(UnitAddTorus (Fin d), ℝ) ↦
        ∫ x : UnitAddTorus (Fin d), w x • f x := by
    let φ : C(UnitAddTorus (Fin d), ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, w x • f x
        map_add' := fun f g ↦ by
          simp only [FunLike.coe_add, Pi.add_apply, smul_add]
          exact integral_add
            ((hw.smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
            ((hw.smul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
        map_smul' := fun c f ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_comm _ c, integral_smul,
            RingHom.id_apply] }
    exact (φ.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      calc ‖∫ x, w x • f x‖ ≤ ∫ x, ‖w x • f x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : UnitAddTorus (Fin d), ‖f‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ by
              change ‖w x • f x‖ ≤ ‖f‖; rw [norm_smul, Real.norm_eq_abs]
              calc |w x| * ‖f x‖ ≤ 1 * ‖f‖ :=
                mul_le_mul (hwb x) (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _) zero_le_one
                _ = ‖f‖ := one_mul _)
        _ = ‖f‖ := by simp).continuous
  have hu_eq_lp : u.val = huCont_memLp.toLp (uCont : UnitAddTorus (Fin d) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin d), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusCosCoeff (f : UnitAddTorus (Fin d) → ℝ) n, by simp [torusCosCoeff_def]⟩,
          fun f g ↦ torusCosCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert hcoeff_cont (fun x ↦ (mFourier (-n) x).re) (by fun_prop) fun x ↦
          (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusCosCoeff_def (f : UnitAddTorus (Fin d) → ℝ) n
      have hhs : HasSum (fun k ↦ φ (term k)) (torusCosCoeff (uCont : UnitAddTorus (Fin d) → ℝ) n) :=
        hterm_sum.hasSum.map φ hφ_cont
      symm; rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        change torusCosCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
          torusSinCoeff u.val k * (mFourier k x).im) n = 0
        rw [(torusCoeff_realMode (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).1]
        simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin d → ℤ), -0} : Finset (Fin d → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusCosCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
          torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode _ _ 0 0).1]; simp
      · have hne := ne_neg_of_ne_zero hn0; rw [Finset.sum_pair hne]
        change torusCosCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
            torusSinCoeff u.val n * (mFourier n x).im) n +
          torusCosCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
            torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode _ _ n n).1, (torusCoeff_realMode _ _ (-n) n).1]
        simp [hn0, hne, torusCosCoeff_neg]
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin d), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusSinCoeff (f : UnitAddTorus (Fin d) → ℝ) n, by simp [torusSinCoeff_def]⟩,
          fun f g ↦ torusSinCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert hcoeff_cont (fun x ↦ (mFourier (-n) x).im) (by fun_prop) fun x ↦
          (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusSinCoeff_def (f : UnitAddTorus (Fin d) → ℝ) n
      have hhs : HasSum (fun k ↦ φ (term k)) (torusSinCoeff (uCont : UnitAddTorus (Fin d) → ℝ) n) :=
        hterm_sum.hasSum.map φ hφ_cont
      symm; rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        change torusSinCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
          torusSinCoeff u.val k * (mFourier k x).im) n = 0
        rw [(torusCoeff_realMode (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).2]
        simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin d → ℤ), -0} : Finset (Fin d → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusSinCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
          torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode _ _ 0 0).2]; simp [torusSinCoeff_zero]
      · have hne := ne_neg_of_ne_zero hn0; rw [Finset.sum_pair hne]
        change torusSinCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
            torusSinCoeff u.val n * (mFourier n x).im) n +
          torusSinCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
            torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode _ _ n n).2, (torusCoeff_realMode _ _ (-n) n).2]
        simp [hn0, hne, torusSinCoeff_neg]
  have hae : (u.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] uCont := by
    rw [hu_eq_lp]; exact huCont_memLp.coeFn_toLp
  exact ⟨uCont, hae, huCont_pt⟩

/-- **Supercritical $L^\infty$ Sobolev embedding**
$H^m_{\mathrm{per}}([0, L]^d) \hookrightarrow L^\infty([0, L]^d)$ for `d < 2 * m`:
every `u : PeriodicSobolev d L m` belongs to `L^∞(periodicBoxMeasure d L)` and satisfies a
uniform `eLpNorm` bound `eLpNorm u.val ∞ ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_top_le {d m : ℕ} (hm : d < 2 * m)
    (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L m,
      MemLp (u.val : UnitAddTorus (Fin d) → ℝ) ∞ (periodicBoxMeasure d L) ∧
      eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) ∞ (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hrep⟩ := exists_continuous_rep_and_sup_bound hm L
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨uCont, hae, hpt⟩ := hrep u
  have hmeas := (Lp.memLp u.val).aestronglyMeasurable
  have hbound_ae : ∀ᵐ x ∂periodicBoxMeasure d L,
      ‖(u.val : UnitAddTorus (Fin d) → ℝ) x‖ ≤ C * ‖u‖ :=
    hae.mono fun x hx ↦ by rw [hx, Real.norm_eq_abs]; exact hpt x
  exact ⟨memLp_top_of_bound hmeas (C * ‖u‖) hbound_ae,
    (eLpNorm_exponent_top hmeas).trans_le (eLpNormEssSup_le_of_ae_bound hbound_ae)⟩

/-- **$L^p$ membership in the supercritical regime**: for `d < 2 * m` and any `p : ℝ≥0∞`, every
`u : PeriodicSobolev d L m` belongs to `L^p(periodicBoxMeasure d L)`. -/
theorem memLp_of_gt_half_dim {d m : ℕ} (hm : d < 2 * m) (p : ℝ≥0∞)
    {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev d L m) :
    MemLp (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L) :=
  ((exists_eLpNorm_top_le hm L).choose_spec.2 u).1.mono_exponent le_top

/-- **Supercritical $L^p$ Sobolev embedding on the finite-measure torus**: for `d < 2 * m`,
any `p : ℝ≥0∞`, and `L > 0`, there exists a uniform constant `C > 0` such that every
`u : PeriodicSobolev d L m` satisfies `MemLp u.val p` and
`eLpNorm u.val p (periodicBoxMeasure d L) ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_le_of_gt_half_dim {d m : ℕ} (hm : d < 2 * m) (p : ℝ≥0∞)
    (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L m,
      MemLp (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L) ∧
      eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨C, hC, htop⟩ := exists_eLpNorm_top_le hm L
    refine ⟨C, hC, fun u ↦ ⟨(htop u).1.mono_exponent le_top, ?_⟩⟩
    exact (eLpNorm_exponent_zero (Lp.memLp u.val).aestronglyMeasurable).trans_le bot_le
  · by_cases hptop : p = (∞ : ℝ≥0∞)
    · subst hptop; exact exists_eLpNorm_top_le hm L
    · obtain ⟨C, hC, hrep⟩ := exists_continuous_rep_and_sup_bound hm L
      have hLd_pos : 0 < L ^ d := pow_pos hL.out d
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      let Cp : ℝ := C * (L ^ d) ^ p.toReal⁻¹
      have hCp_pos : 0 < Cp := mul_pos hC (Real.rpow_pos_of_pos hLd_pos _)
      refine ⟨Cp, hCp_pos, fun u ↦ ?_⟩
      obtain ⟨uCont, hae, hpt⟩ := hrep u
      have hmeas := (Lp.memLp u.val).aestronglyMeasurable
      have hbound_ae : ∀ᵐ x ∂periodicBoxMeasure d L,
          ‖(u.val : UnitAddTorus (Fin d) → ℝ) x‖ ≤ C * ‖u‖ :=
        hae.mono fun x hx ↦ by rw [hx, Real.norm_eq_abs]; exact hpt x
      refine ⟨(memLp_top_of_bound hmeas (C * ‖u‖) hbound_ae).mono_exponent le_top, ?_⟩
      have hbd := eLpNorm_le_of_ae_bound (p := p) hmeas hbound_ae
      rw [periodicBoxMeasure_univ, ENNReal.ofReal_rpow_of_pos hLd_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hLd_pos.le _)] at hbd
      refine hbd.trans_eq ?_
      congr 1; dsimp only [Cp]; ring

end PeriodicSobolev

end LatticeAndSupercritical

/-! ### 3. Sobolev Embeddings $H^1_{\mathrm{per}}([0, L]^d) \hookrightarrow L^p$ ($d \le 3$) -/

section SobolevH1Lp

namespace PeriodicSobolev

open _root_.UnitAddTorus.PeriodicSobolev

private theorem mFourier_div_L_re_im {d : ℕ} {L : ℝ} (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re =
        Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) ∧
    (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im =
        Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) := by
  let θ : ℝ := 2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i
  have hm : mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) =
      Complex.exp ((θ : ℂ) * I) := by
    change ∏ i : Fin d, AddCircle.fourier (T := (1 : ℝ)) (k i) ((x i / L : ℝ) : UnitAddCircle) = _
    simp_rw [AddCircle.fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    dsimp only [θ]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, θ],
    by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, θ]⟩

private theorem lintegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → Set α) (g : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, f i, g x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in f i, g x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le g (f i) (⋃ j ∈ s, f j)).trans (add_le_add le_rfl ih)

private def trigPolyTorus {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) : C(UnitAddTorus (Fin d), ℝ) :=
  ⟨fun z ↦ ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im),
    by fun_prop⟩

private theorem freqTrunc_ae_eq_trigPolyTorus {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L 1) :
    ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      trigPolyTorus S u := by
  have hmem : MemLp (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) :=
    (trigPolyTorus S u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have heq : (freqTrunc S u).val = hmem.toLp (trigPolyTorus S u : UnitAddTorus (Fin d) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        torusCosCoeff_freqTrunc]
      exact (torusCoeff_finset_realTrigSum (S ∪ S.image Neg.neg) (mem_symmClosure_iff_emb S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).1.symm
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        torusSinCoeff_freqTrunc]
      exact (torusCoeff_finset_realTrigSum (S ∪ S.image Neg.neg) (mem_symmClosure_iff_emb S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).2.symm
  rw [heq]; exact hmem.coeFn_toLp

private def trigLift {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  trigPolyTorus S u (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))

private theorem trigLift_eq_sum {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) (x : EuclideanSpace ℝ (Fin d)) :
    trigLift S u x =
      ∑ k ∈ S ∪ S.image Neg.neg,
        (torusCosCoeff u.val k * Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) -
          torusSinCoeff u.val k * Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i)) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [(mFourier_div_L_re_im k x).1, (mFourier_div_L_re_im k x).2]

private theorem contDiff_trigLift {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) : ContDiff ℝ 1 (trigLift S u) := by
  rw [show trigLift S u = fun x ↦ ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) -
        torusSinCoeff u.val k * Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i)) from
    funext (trigLift_eq_sum S u)]
  refine ContDiff.sum fun k _ ↦ ?_
  have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
      2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).sub
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

private theorem gradient_trigLift_apply {d : ℕ} {L : ℝ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d L 1) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∇ (trigLift S u) x) j =
      ∑ k ∈ S ∪ S.image Neg.neg,
        ((-(2 * Real.pi * (k j : ℝ) / L) * torusSinCoeff u.val k) *
            (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).re -
          ((2 * Real.pi * (k j : ℝ) / L) * torusCosCoeff u.val k) *
            (mFourier k (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))).im) := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    WithLp.toLp 2 fun r : Fin d ↦
      ∑ k ∈ S ∪ S.image Neg.neg,
        (2 * Real.pi * (k r : ℝ) / L) *
          (-(torusCosCoeff u.val k *
              Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i)) -
            torusSinCoeff u.val k *
              Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i))
  have hgrad : HasGradientAt (trigLift S u) (g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, show trigLift S u = fun y ↦
        ∑ k ∈ S ∪ S.image Neg.neg,
          (torusCosCoeff u.val k * Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i) -
            torusSinCoeff u.val k *
              Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i)) from
      funext (trigLift_eq_sum S u)]
    have hterm (k : Fin d → ℤ) :
        let θ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
          2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * y i
        let v_k : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 fun r : Fin d ↦ 2 * Real.pi * (k r : ℝ) / L
        HasFDerivAt
          (fun y ↦ torusCosCoeff u.val k * Real.cos (θ y) -
            torusSinCoeff u.val k * Real.sin (θ y))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            ((-(torusCosCoeff u.val k * Real.sin (θ x)) -
              torusSinCoeff u.val k * Real.cos (θ x)) • v_k)) x := by
      intro θ v_k
      have hθ : HasFDerivAt θ
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v_k) x := by
        rw [show θ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v_k :
            EuclideanSpace ℝ (Fin d) → ℝ) from funext fun y ↦ by
          rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
          dsimp only [θ, v_k, dotProduct]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by simp only [star_trivial]; ring]
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v_k).hasFDerivAt
      have hcomb := (((Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hθ).const_mul
        (torusCosCoeff u.val k)).sub
        (((Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hθ).const_mul (torusSinCoeff u.val k))
      have hderiv_eq :
          (torusCosCoeff u.val k) • ((-Real.sin (θ x)) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v_k) -
            (torusSinCoeff u.val k) • ((Real.cos (θ x)) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v_k) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            ((-(torusCosCoeff u.val k * Real.sin (θ x)) -
              torusSinCoeff u.val k * Real.cos (θ x)) • v_k) := by
        ext y
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
          InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        ring
      rwa [hderiv_eq] at hcomb
    have hsum := HasFDerivAt.fun_sum (u := S ∪ S.image Neg.neg) fun k _ ↦ hterm k
    have hsum_eq :
        ∑ k ∈ S ∪ S.image Neg.neg,
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            ((-(torusCosCoeff u.val k *
                Real.sin (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i)) -
              torusSinCoeff u.val k *
                Real.cos (2 * Real.pi / L * ∑ i : Fin d, (k i : ℝ) * x i)) •
              WithLp.toLp 2 fun r : Fin d ↦ 2 * Real.pi * (k r : ℝ) / L) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g x) := by
      ext y
      rw [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [g, dotProduct, star_trivial, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hsum_eq] at hsum
  rw [hgrad.gradient]; change (g x) j = _; dsimp only [g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(mFourier_div_L_re_im k x).1, (mFourier_div_L_re_im k x).2]; ring

private theorem setLIntegral_cube_eq_periodicBoxMeasure {d : ℕ} {L : ℝ} (hL : 0 < L)
    (f : UnitAddTorus (Fin d) → ℝ≥0∞) (a : Fin d → ℝ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (a i) (a i + L)},
        f (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) =
      ∫⁻ z : UnitAddTorus (Fin d), f z ∂(periodicBoxMeasure d L) := by
  let Q : Set (Fin d → ℝ) := {y | ∀ i : Fin d, y i ∈ Set.Ioc (a i) (a i + L)}
  have hstep1 :
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (a i) (a i + L)},
        f (fun i ↦ ((x i / L : ℝ) : UnitAddCircle)) =
      ∫⁻ y in Q, f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) := by
    simpa [Q] using (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ ↦ f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) Q
  rw [hstep1]
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  have he_map : Measure.map e (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (L ^ d) • (volume : Measure (Fin d → ℝ)) := by
    change Measure.map (fun y : Fin d → ℝ ↦ L⁻¹ • y) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne'), Module.finrank_pi,
      Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL d)]
  let Q1 : Set (Fin d → ℝ) :=
    {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (a i / L) (a i / L + 1)}
  have hpre : e ⁻¹' Q1 = Q := by
    ext y; simp only [Q, Q1, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    change a i / L < L⁻¹ * y i ∧ L⁻¹ * y i ≤ a i / L + 1 ↔ a i < y i ∧ y i ≤ a i + L
    have hl : a i / L = L⁻¹ * a i := div_eq_inv_mul (a i) L
    have hr : a i / L + 1 = L⁻¹ * (a i + L) := by field_simp [hL.ne']
    rw [hr, hl, mul_lt_mul_iff_right₀ (inv_pos.2 hL), mul_le_mul_iff_right₀ (inv_pos.2 hL)]
  have hfn (y : Fin d → ℝ) :
      f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) =
        f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) := by
    congr 1; funext i; change ((y i / L : ℝ) : UnitAddCircle) = ((L⁻¹ * y i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  simp_rw [hfn]
  have hmap_eq : ∫⁻ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
      ∫⁻ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map
      (fun z : Fin d → ℝ ↦ f (fun i ↦ ((z i : ℝ) : UnitAddCircle)))]
  rw [← hpre, hmap_eq, he_map, Measure.restrict_smul, lintegral_smul_measure,
    periodicBoxMeasure_def, lintegral_smul_measure]
  congr 1; rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (lintegral_preimage f (fun i ↦ a i / L)).symm

private theorem ofReal_lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    ENNReal.ofReal ((eLpNorm f 2 μ).toReal ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hrepr : eLpNorm f 2 μ =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable
  rw [hrepr]
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≠ (∞ : ℝ≥0∞) := by
    have hm := hf.eLpNorm_lt_top; rw [hrepr] at hm
    simp only [ENNReal.toReal_ofNat] at hm
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hm |>.ne
  simp only [ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_toReal hfin]

private theorem enorm_rpow_two_eq_ofReal_sq {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num), Real.rpow_two]

private theorem lintegral_norm_gradient_trigLift_sq {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin d → ℤ)) (u : PeriodicSobolev d L 1) (a : Fin d → ℝ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioc (a i) (a i + L)},
        ‖∇ (trigLift S u) x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (periodicGradEnergy d L (freqTrunc S u)) := by
  let T : Finset (Fin d → ℤ) := S ∪ S.image Neg.neg
  let c_g : Fin d → (Fin d → ℤ) → ℝ := fun j k ↦
    -(2 * Real.pi * (k j : ℝ) / L) * torusSinCoeff u.val k
  let s_g : Fin d → (Fin d → ℤ) → ℝ := fun j k ↦
    (2 * Real.pi * (k j : ℝ) / L) * torusCosCoeff u.val k
  let g : Fin d → C(UnitAddTorus (Fin d), ℝ) := fun j ↦
    ⟨fun z ↦ ∑ k ∈ T, (c_g j k * (mFourier k z).re - s_g j k * (mFourier k z).im), by fun_prop⟩
  have hnorm_eq (x : EuclideanSpace ℝ (Fin d)) :
      ‖∇ (trigLift S u) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∑ j : Fin d, (g j (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))) ^ 2) := by
    rw [enorm_rpow_two_eq_ofReal_sq]; congr 1; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, gradient_trigLift_apply S u x j]; rfl
  simp_rw [hnorm_eq]
  rw [setLIntegral_cube_eq_periodicBoxMeasure hL.out
    (fun z ↦ ENNReal.ofReal (∑ j : Fin d, (g j z) ^ 2)) a]
  have hint_sum : Integrable (fun z : UnitAddTorus (Fin d) ↦ ∑ j : Fin d, (g j z) ^ 2)
      (periodicBoxMeasure d L) :=
    (show Continuous (fun z ↦ ∑ j : Fin d, (g j z) ^ 2) by fun_prop)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  rw [integral_finsetSum (f := fun j z ↦ (g j z) ^ 2) Finset.univ fun j _ ↦
    ((g j).continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)]
  have hgj (j : Fin d) :
      ∫ z : UnitAddTorus (Fin d), (g j z) ^ 2 ∂(periodicBoxMeasure d L) =
        ∑ k ∈ T, L ^ d * (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
    have hmem : MemLp (g j : UnitAddTorus (Fin d) → ℝ) 2 (periodicBoxMeasure d L) :=
      (g j).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
    let G := hmem.toLp (g j : UnitAddTorus (Fin d) → ℝ)
    have hnorm_G : ∫ z, (g j z) ^ 2 ∂(periodicBoxMeasure d L) = ‖G‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun z hz ↦ by
        simp only [RCLike.inner_apply, conj_trivial, sq]; change (g j z) * (g j z) = (G z) * (G z)
        rw [hz])
    have hcoeff (n : Fin d → ℤ) :
        torusCosCoeff G n = (if n ∈ T then c_g j n else 0) ∧
        torusSinCoeff G n = (if n ∈ T then s_g j n else 0) := by
      rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp)]
      exact torusCoeff_finset_realTrigSum T (mem_symmClosure_iff_emb S) (c_g j) (s_g j)
        (fun k ↦ by simp [c_g, torusSinCoeff_neg]; ring)
        (fun k ↦ by simp [s_g, torusCosCoeff_neg]; ring) n
    rw [hnorm_G, ← (hasSum_norm_sq_periodicBoxMeasure hL.out G).tsum_eq,
      tsum_eq_sum (s := T) fun k hk ↦ by rw [(hcoeff k).1, (hcoeff k).2]; simp [hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(hcoeff k).1, (hcoeff k).2]; simp only [hk, ↓reduceIte, c_g, s_g]; ring
  simp_rw [hgj]
  rw [Finset.sum_comm, periodicGradEnergy_def, tsum_eq_sum (s := T) fun k hk ↦ by
    simp [torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, T, hk]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [torusCosCoeff_freqTrunc, torusSinCoeff_freqTrunc, periodicFreqSq_def]
  simp only [T, hk, ↓reduceIte]; rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem exists_eLpNorm_six_le_freqTrunc {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ (u : PeriodicSobolev d L 1) (S : Finset (Fin d → ℤ)),
      eLpNorm ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖freqTrunc S u‖) := by
  let V : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Ioc 0 L}
  let K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Icc 0 L}
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Ioo (-L) (2 * L)}
  have hK_cpt : IsCompact K := by
    rw [show K = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 L) by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Ioo (-L) (2 * L) by ext x; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  obtain ⟨χ, M, hχ_diff, -, hχ_one, hχ_cpt, hχ_tsupp, -, hχ_bd, hgradχ_bd⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds hU_open
      (fun x hx i ↦ ⟨by linarith [(hx i).1, hL.out], by linarith [(hx i).2, hL.out]⟩)
  have hV_cl_cpt : IsCompact (closure V) :=
    hK_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx i ↦ ⟨(hx i).1.le, (hx i).2⟩) hK_cpt.isClosed)
  have hsob : ∃ C_sob : ℝ≥0,
      ∀ w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
        eLpNorm (TauCeti.W1p.value w) 6 (volume.restrict V) ≤ (C_sob : ℝ≥0∞) * ‖w‖ₑ := by
    by_cases hd3eq : d = 3
    · have hexp :
          (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ =
            (2 : ℝ≥0∞)⁻¹ := by
        rw [finrank_euclideanSpace_fin, hd3eq]
        have h : ((1 / 6 : ℝ≥0) : ℝ≥0∞) + ((1 / 3 : ℝ≥0) : ℝ≥0∞) =
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_cast; norm_num
        simpa [one_div] using h
      exact TauCeti.W1p.exists_eLpNorm_value_le_of_isCompact_closure (mu := volume)
        (Omega := ⊤) (p := 2) (pstar := 6) (by simp) hexp hV_cl_cpt (Set.subset_univ _) le_rfl
    · have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - ((6 : ℝ≥0) : ℝ)⁻¹ <
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ := by
        rw [finrank_euclideanSpace_fin]
        have hinv : (2 : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hd1)
          (by exact_mod_cast Nat.le_of_lt_succ (lt_of_le_of_ne hd3 hd3eq))
        norm_num at hinv ⊢; linarith
      have : Fact ((1 : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      exact TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume) (Ω := ⊤)
        (q := 2) (s := 6) (by norm_num) hgap hV_cl_cpt (Set.subset_univ _)
  obtain ⟨C_sob, hC_sob⟩ := hsob
  let shifts : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 1
  let cube (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Ioc ((m i : ℝ) * L) ((m i : ℝ) * L + L)}
  have hU_cover : U ⊆ ⋃ m ∈ shifts, cube m := fun x hx ↦ by
    rw [Set.mem_iUnion₂]
    let m : Fin d → ℤ := fun i ↦ if x i ≤ 0 then -1 else if x i ≤ L then 0 else 1
    refine ⟨m, by
      simp only [shifts, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i; dsimp [m]; split_ifs <;> omega, fun i ↦ ?_⟩
    have hi : -L < x i ∧ x i < 2 * L := hx i
    dsimp only [m]; split_ifs <;> push_cast <;> constructor <;> linarith
  have hshifts_card : (shifts.card : ℝ) = (3 : ℝ) ^ d := by
    have hc : shifts.card = 3 ^ d := by
      simp only [shifts, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; rfl
    rw [hc, Nat.cast_pow]; norm_num
  let C_cut : ℝ := Real.sqrt ((3 : ℝ) ^ d * (3 * M ^ 2))
  let C : ℝ := max 1 ((C_sob : ℝ) * C_cut)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u S ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * trigLift S u x
  have hf_diff : ContDiff ℝ 1 f := (hχ_diff.of_le (by simp)).mul (contDiff_trigLift S u)
  have hf_cpt : HasCompactSupport f := hχ_cpt.mul_right
  obtain ⟨w, hw_val, -, hw_val_norm, hw_grad_norm⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
      hf_diff hf_cpt
  have hLHS : eLpNorm ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) 6
      (periodicBoxMeasure d L) ≤ eLpNorm (TauCeti.W1p.value w) 6 (volume.restrict V) := by
    rw [eLpNorm_congr_ae (freqTrunc_ae_eq_trigPolyTorus S u),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
        (trigPolyTorus S u).continuous.aestronglyMeasurable,
      ← setLIntegral_cube_eq_periodicBoxMeasure hL.out _ 0,
      show {x : EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin d, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + L)} = V by
        ext x; simp [V]]
    have heq6 : eLpNorm (trigLift S u) 6 (volume.restrict V) =
        (∫⁻ x in V, ‖trigLift S u x‖ₑ ^ (6 : ℝ≥0∞).toReal) ^
          (1 / (6 : ℝ≥0∞).toReal) :=
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
        (contDiff_trigLift S u).continuous.aestronglyMeasurable
    have hrew : (∫⁻ x in V,
          ‖trigPolyTorus S u (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))‖ₑ ^
            (6 : ℝ≥0∞).toReal) ^ (1 / (6 : ℝ≥0∞).toReal) =
        eLpNorm (trigLift S u) 6 (volume.restrict V) := heq6.symm
    rw [hrew]; refine le_of_eq (eLpNorm_congr_ae ?_)
    have hV_meas : MeasurableSet V := by
      rw [show V = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioc 0 L by
        ext x; simp [V]]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    filter_upwards [ae_restrict_of_ae hw_val, ae_restrict_mem hV_meas] with x hwx hxV
    have hχ1 : χ x = 1 := interior_subset (hχ_one fun i ↦ ⟨(hxV i).1.le, (hxV i).2⟩)
    rw [hwx]; change trigLift S u x = χ x * trigLift S u x; rw [hχ1, one_mul]
  have hlintegral_cover (h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hzero : ∀ x ∉ U, h x = 0) :
      ∫⁻ x, h x ≤ ∑ m ∈ shifts, ∫⁻ x in cube m, h x := by
    rw [show ∫⁻ x, h x = ∫⁻ x in U, h x by
      rw [← lintegral_indicator hU_open.measurableSet]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ U <;> simp [hx, hzero]]
    exact (lintegral_mono_set hU_cover).trans (lintegral_biUnion_finset_le shifts _ h)
  have hsupp_zero (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ U) : f x = 0 ∧ ∇ f x = 0 := by
    have hev : f =ᶠ[𝓝 x] Function.const _ (0 : ℝ) :=
      (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hχ_tsupp h)).mono fun y hy ↦ by simp [f, hy]
    exact ⟨hev.eq_of_nhds, by rw [hev.gradient_eq, gradient_const]⟩
  have hcube_val (m : Fin d → ℤ) :
      ∫⁻ x in cube m, ‖trigLift S u x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖toL2 (freqTrunc S u)‖ ^ 2) := by
    change ∫⁻ x in cube m,
        ‖trigPolyTorus S u (fun i ↦ ((x i / L : ℝ) : UnitAddCircle))‖ₑ ^ (2 : ℝ) = _
    rw [setLIntegral_cube_eq_periodicBoxMeasure hL.out
      (fun z ↦ ‖trigPolyTorus S u z‖ₑ ^ (2 : ℝ)) (fun i ↦ (m i : ℝ) * L),
      toL2_apply, Lp.norm_def, ofReal_lp_norm_sq (Lp.memLp (freqTrunc S u).val)]
    exact lintegral_congr_ae ((freqTrunc_ae_eq_trigPolyTorus S u).mono fun z hz ↦ by
      dsimp only; rw [hz])
  have hval_sq :
      ‖TauCeti.W1p.value w‖ ^ 2 ≤ (3 : ℝ) ^ d * M ^ 2 * ‖toL2 (freqTrunc S u)‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hw_val_norm,
      ofReal_lp_norm_sq (hf_diff.continuous.memLp_of_hasCompactSupport hf_cpt)]
    calc ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)
        ≤ ∑ m ∈ shifts, ∫⁻ x in cube m, ‖f x‖ₑ ^ (2 : ℝ) :=
          hlintegral_cover _ fun x hx ↦ by rw [(hsupp_zero x hx).1]; simp
      _ ≤ ∑ m ∈ shifts, ∫⁻ x in cube m, ENNReal.ofReal (M ^ 2) * ‖trigLift S u x‖ₑ ^ (2 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ lintegral_mono fun x ↦ by
          rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
            ← ENNReal.ofReal_mul (sq_nonneg M)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          change (χ x * trigLift S u x) ^ 2 ≤ M ^ 2 * (trigLift S u x) ^ 2; rw [mul_pow]
          have hχ2 : (χ x) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs (χ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ_bd x) 2
          exact mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)
      _ = ENNReal.ofReal ((3 : ℝ) ^ d * M ^ 2 * ‖toL2 (freqTrunc S u)‖ ^ 2) := by
        have hterm (m : Fin d → ℤ) :
            ∫⁻ x in cube m, ENNReal.ofReal (M ^ 2) * ‖trigLift S u x‖ₑ ^ (2 : ℝ) =
              ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖toL2 (freqTrunc S u)‖ ^ 2) := by
          rw [lintegral_const_mul _
            ((contDiff_trigLift S u).continuous.measurable.eNorm.pow_const _), hcube_val m]
        simp_rw [hterm]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hshifts_card,
          ← ENNReal.ofReal_mul (sq_nonneg M), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hnorm_grad (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
      ‖∇ h y‖ = ‖fderiv ℝ h y‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map _
  have hgrad_sq : ‖TauCeti.W1p.gradient w‖ ^ 2 ≤
      (3 : ℝ) ^ d * (2 * M ^ 2 * ‖toL2 (freqTrunc S u)‖ ^ 2 +
        2 * M ^ 2 * periodicGradEnergy d L (freqTrunc S u)) := by
    have hgrad_cont : Continuous (∇ (trigLift S u)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((contDiff_trigLift S u).continuous_fderiv one_ne_zero)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (periodicGradEnergy_nonneg _)))),
      hw_grad_norm, ofReal_lp_norm_sq (hf_cpt.memLp_gradient hf_diff)]
    calc ∫⁻ x, ‖∇ f x‖ₑ ^ (2 : ℝ)
        ≤ ∑ m ∈ shifts, ∫⁻ x in cube m, ‖∇ f x‖ₑ ^ (2 : ℝ) :=
          hlintegral_cover _ fun x hx ↦ by rw [(hsupp_zero x hx).2]; simp
      _ ≤ ∑ m ∈ shifts, ∫⁻ x in cube m,
          (ENNReal.ofReal (2 * M ^ 2) * ‖trigLift S u x‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (2 * M ^ 2) * ‖∇ (trigLift S u) x‖ₑ ^ (2 : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ lintegral_mono fun x ↦ by
          rw [enorm_rpow_two_eq_ofReal_sq, enorm_rpow_two_eq_ofReal_sq,
            enorm_rpow_two_eq_ofReal_sq, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Real.norm_eq_abs, sq_abs]
          have h1 : ‖∇ f x‖ ≤ M * |trigLift S u x| + M * ‖∇ (trigLift S u) x‖ := by
            rw [hnorm_grad]
            have hfderiv : HasFDerivAt f
                (χ x • fderiv ℝ (trigLift S u) x + trigLift S u x • fderiv ℝ χ x) x :=
              ((hχ_diff.differentiable (by simp)) x).hasFDerivAt.mul
                (((contDiff_trigLift S u).differentiable one_ne_zero) x).hasFDerivAt
            rw [hfderiv.fderiv]
            calc ‖χ x • fderiv ℝ (trigLift S u) x + trigLift S u x • fderiv ℝ χ x‖
                ≤ ‖χ x • fderiv ℝ (trigLift S u) x‖ +
                    ‖trigLift S u x • fderiv ℝ χ x‖ := norm_add_le _ _
              _ = |χ x| * ‖∇ (trigLift S u) x‖ + |trigLift S u x| * ‖∇ χ x‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    hnorm_grad, hnorm_grad]
              _ ≤ M * ‖∇ (trigLift S u) x‖ + |trigLift S u x| * M :=
                  add_le_add (mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_left (hgradχ_bd x) (abs_nonneg _))
              _ = _ := by ring
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hsq2 : (M * |trigLift S u x| + M * ‖∇ (trigLift S u) x‖) ^ 2 ≤
              2 * M ^ 2 * (trigLift S u x) ^ 2 + 2 * M ^ 2 * ‖∇ (trigLift S u) x‖ ^ 2 := by
            have := sq_nonneg (M * |trigLift S u x| - M * ‖∇ (trigLift S u) x‖)
            nlinarith [sq_abs (trigLift S u x)]
          exact hsq1.trans hsq2
      _ = ENNReal.ofReal ((3 : ℝ) ^ d * (2 * M ^ 2 * ‖toL2 (freqTrunc S u)‖ ^ 2 +
            2 * M ^ 2 * periodicGradEnergy d L (freqTrunc S u))) := by
        have hterm (m : Fin d → ℤ) :
            ∫⁻ x in cube m, (ENNReal.ofReal (2 * M ^ 2) * ‖trigLift S u x‖ₑ ^ (2 : ℝ) +
                ENNReal.ofReal (2 * M ^ 2) * ‖∇ (trigLift S u) x‖ₑ ^ (2 : ℝ)) =
            ENNReal.ofReal (2 * M ^ 2) * ENNReal.ofReal (‖toL2 (freqTrunc S u)‖ ^ 2) +
              ENNReal.ofReal (2 * M ^ 2) *
                ENNReal.ofReal (periodicGradEnergy d L (freqTrunc S u)) := by
          rw [lintegral_add_right _ (by fun_prop : Measurable fun x ↦
              ENNReal.ofReal (2 * M ^ 2) * ‖∇ (trigLift S u) x‖ₑ ^ (2 : ℝ)),
            lintegral_const_mul _ ((contDiff_trigLift S u).continuous.measurable.eNorm.pow_const _),
            lintegral_const_mul _ (hgrad_cont.measurable.eNorm.pow_const _),
            hcube_val m, lintegral_norm_gradient_trigLift_sq S u (fun i ↦ (m i : ℝ) * L)]
        simp_rw [hterm]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hshifts_card,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (periodicGradEnergy_nonneg _)),
          ← ENNReal.ofReal_mul (by positivity)]
  have hw_norm_le : ‖w‖ ≤ C_cut * ‖freqTrunc S u‖ := by
    have hsq : ‖w‖ ^ 2 ≤ (C_cut * ‖freqTrunc S u‖) ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w, mul_pow,
        Real.sq_sqrt (by positivity), norm_sq_one_eq_L2_add_periodicGradEnergy]
      have hge0 : 0 ≤ (3 : ℝ) ^ d * M ^ 2 * periodicGradEnergy d L (freqTrunc S u) :=
        mul_nonneg (by positivity) (periodicGradEnergy_nonneg _)
      linarith
    have hnn : 0 ≤ C_cut * ‖freqTrunc S u‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (freqTrunc S u))
    nlinarith [norm_nonneg w]
  calc eLpNorm ((freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L)
      ≤ eLpNorm (TauCeti.W1p.value w) 6 (volume.restrict V) := hLHS
    _ ≤ (C_sob : ℝ≥0∞) * ‖w‖ₑ := hC_sob w
    _ = ENNReal.ofReal ((C_sob : ℝ) * ‖w‖) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_sob)]
    _ ≤ ENNReal.ofReal (C * ‖freqTrunc S u‖) := ENNReal.ofReal_le_ofReal (by
        calc (C_sob : ℝ) * ‖w‖ ≤ ((C_sob : ℝ) * C_cut) * ‖freqTrunc S u‖ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw_norm_le (NNReal.coe_nonneg C_sob)
          _ ≤ C * ‖freqTrunc S u‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Sobolev embedding $H^1_{\mathrm{per}}([0, L]^d) \hookrightarrow L^6([0, L]^d)$ for
$d \le 3$**:
there exists a uniform constant `C > 0` (depending only on `d` and `L`) such that every
`u : PeriodicSobolev d L 1` satisfies `MemLp u.val 6 (periodicBoxMeasure d L)` and
`eLpNorm u.val 6 (periodicBoxMeasure d L) ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_six_le_periodicSobolev_one {d : ℕ} (hd : d ≤ 3)
    (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L 1,
      MemLp (u.val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L) ∧
      eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    let c : ℝ := u.val (fun i ↦ Fin.elim0 i)
    have hae : (u.val : UnitAddTorus (Fin 0) → ℝ) = fun _ ↦ c :=
      funext fun x ↦ congrArg (u.val : UnitAddTorus (Fin 0) → ℝ) (Subsingleton.elim x _)
    have hnorm_c : |c| ≤ ‖u‖ := by
      have h1 : ‖toL2 u‖ = |c| := by
        have hsq : ‖toL2 u‖ ^ 2 = |c| ^ 2 := by
          rw [toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def, hae]
          simp [integral_periodicBoxMeasure_real hL.out.le, sq]
        nlinarith [norm_nonneg (toL2 u), abs_nonneg c]
      exact h1 ▸ norm_toL2_le u
    have hmeas := (Lp.memLp u.val).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂periodicBoxMeasure 0 L,
        ‖(u.val : UnitAddTorus (Fin 0) → ℝ) x‖ ≤ ‖u‖ :=
      Eventually.of_forall fun x ↦ by rw [hae, Real.norm_eq_abs]; exact hnorm_c
    refine ⟨(memLp_top_of_bound hmeas ‖u‖ hbd).mono_exponent le_top, ?_⟩
    simpa [one_mul, periodicBoxMeasure_univ] using eLpNorm_le_of_ae_bound (p := 6) hmeas hbd
  · obtain ⟨C, hC, htrunc_bd⟩ := exists_eLpNorm_six_le_freqTrunc (Nat.pos_of_ne_zero hd0) hd L
    refine ⟨C, hC, fun u ↦ ?_⟩
    have hex : ∀ n : ℕ,
        ∃ S : Finset (Fin d → ℤ), dist (freqTrunc S u) u < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 (tendsto_freqTrunc u) (1 / ((n : ℝ) + 1))
        (by positivity)
      exact ⟨S₀, hS₀ S₀ le_rfl⟩
    choose S hS_dist using hex
    have hS : Tendsto (fun n ↦ freqTrunc (S n) u) atTop (𝓝 u) :=
      Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
        ⟨N, fun n hn ↦ lt_trans (hS_dist n) (lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
          hN)⟩
    have hL2_tend : Tendsto (fun n ↦ eLpNorm
        (((freqTrunc (S n) u).val : UnitAddTorus (Fin d) → ℝ) -
          (u.val : UnitAddTorus (Fin d) → ℝ)) 2 (periodicBoxMeasure d L))
        atTop (𝓝 0) := by
      have hcont := Metric.tendsto_atTop.1
        (((toL2 (d := d) (L := L) (m := 1)).continuous.tendsto u).comp hS)
      rw [ENNReal.tendsto_atTop_zero]; intro ε hε
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact ⟨0, fun _ _ ↦ le_top⟩
      · obtain ⟨N, hN⟩ := hcont ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hd_lt := hN n hn
        simp only [Function.comp_apply, toL2_apply, dist_eq_norm] at hd_lt
        have hsub : eLpNorm
            (((freqTrunc (S n) u).val : UnitAddTorus (Fin d) → ℝ) -
              (u.val : UnitAddTorus (Fin d) → ℝ)) 2 (periodicBoxMeasure d L) =
            ENNReal.ofReal ‖(freqTrunc (S n) u).val - u.val‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
        rw [hsub, ← ENNReal.ofReal_toReal hε_top]
        exact ENNReal.ofReal_le_ofReal hd_lt.le
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        hL2_tend).exists_seq_tendsto_ae
    have h6_bound : eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖u‖) := by
      have hlint : ∫⁻ x, ‖(u.val : UnitAddTorus (Fin d) → ℝ) x‖ₑ ^ (6 : ℝ)
            ∂(periodicBoxMeasure d L) ≤ ENNReal.ofReal (C * ‖u‖) ^ (6 : ℝ) := by
        rw [lintegral_congr_ae (hφ_ae.mono fun x hx ↦
          (((ENNReal.continuous_rpow_const (y := (6 : ℝ))).tendsto _).comp
            ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm)]
        refine (lintegral_liminf_le' fun j ↦
          ((Lp.memLp (freqTrunc (S (φ j)) u).val).aestronglyMeasurable.eNorm.pow_const _)).trans ?_
        have hnorm_tend :
            Tendsto (fun j ↦ ENNReal.ofReal (C * ‖freqTrunc (S (φ j)) u‖) ^ (6 : ℝ))
              atTop (𝓝 (ENNReal.ofReal (C * ‖u‖) ^ (6 : ℝ))) :=
          ((ENNReal.continuous_rpow_const (y := (6 : ℝ))).tendsto _).comp
            ((ENNReal.continuous_ofReal.tendsto _).comp
              (((continuous_norm.tendsto u).comp (hS.comp hφ_mono.tendsto_atTop)).const_mul C))
        refine (liminf_le_liminf (Eventually.of_forall fun j ↦ ?_) (by isBoundedDefault)
          (by isBoundedDefault)).trans_eq hnorm_tend.liminf_eq
        have hbj := htrunc_bd u (S (φ j))
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
          (Lp.memLp _).aestronglyMeasurable] at hbj
        simp only [ENNReal.toReal_ofNat, one_div] at hbj
        rwa [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 6)] at hbj
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
        (Lp.memLp u.val).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      exact (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 6)).2 hlint
    exact ⟨(memLp_iff_eLpNorm_of_pos (by norm_num)).2
      (lt_of_le_of_lt h6_bound ENNReal.ofReal_lt_top), h6_bound⟩

/-- **Subcritical $L^p$ Sobolev embedding for $H^1_{\mathrm{per}}([0, L]^d)$**: for `d ≤ 3`,
any `p ≤ 6`, and `L > 0`, there exists a uniform constant `C > 0` such that every
`u : PeriodicSobolev d L 1` satisfies `MemLp u.val p (periodicBoxMeasure d L)` and
`eLpNorm u.val p (periodicBoxMeasure d L) ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_le_periodicSobolev_one {d : ℕ} (hd : d ≤ 3)
    {p : ℝ≥0∞} (hp : p ≤ 6) (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev d L 1,
      MemLp (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L) ∧
      eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C6, hC6_pos, h6⟩ := exists_eLpNorm_six_le_periodicSobolev_one hd L
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨C6, hC6_pos, fun u ↦ ⟨(h6 u).1.mono_exponent hp, ?_⟩⟩
    exact (eLpNorm_exponent_zero (Lp.memLp u.val).aestronglyMeasurable).trans_le bot_le
  · have hLd_pos : 0 < L ^ d := pow_pos hL.out d
    let exp : ℝ := 1 / p.toReal - 1 / 6
    let Cp : ℝ := C6 * (L ^ d) ^ exp
    have hCp_pos : 0 < Cp := mul_pos hC6_pos (Real.rpow_pos_of_pos hLd_pos _)
    refine ⟨Cp, hCp_pos, fun u ↦ ?_⟩
    obtain ⟨hmem6, hbd6⟩ := h6 u
    refine ⟨hmem6.mono_exponent hp, ?_⟩
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      (Lp.memLp u.val).aestronglyMeasurable
    have hpow_eq : (6 : ℝ≥0∞).toReal = 6 := by norm_num
    rw [periodicBoxMeasure_univ, hpow_eq, ENNReal.ofReal_rpow_of_pos hLd_pos] at hle
    calc eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) p (periodicBoxMeasure d L)
        ≤ eLpNorm (u.val : UnitAddTorus (Fin d) → ℝ) 6 (periodicBoxMeasure d L) *
            ENNReal.ofReal ((L ^ d) ^ exp) := hle
      _ ≤ ENNReal.ofReal (C6 * ‖u‖) * ENNReal.ofReal ((L ^ d) ^ exp) :=
          mul_le_mul_of_nonneg_right hbd6 bot_le
      _ = ENNReal.ofReal (Cp * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC6_pos.le (norm_nonneg u))]
          congr 1; dsimp only [Cp]; ring

end PeriodicSobolev

end SobolevH1Lp

/-! ### 4. General-Dimension Non-Vacuity Examples -/

section Examples

open _root_.UnitAddTorus.PeriodicSobolev in
-- In any dimension `d ≥ 1`, period `L > 0`, and regularity `m : ℕ`, a pure first-coordinate
-- cosine mode is nonzero with zero mean while a unit constant mode is nonzero with nonzero mean.
example {d : ℕ} (hd : 1 ≤ d) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ∃ (uZeroMean uConst : PeriodicSobolev d L m),
      uZeroMean ≠ 0 ∧ IsPeriodicZeroMean (toL2 uZeroMean) ∧
      uConst ≠ 0 ∧ ¬ IsPeriodicZeroMean (toL2 uConst) := by
  let i0 : Fin d := ⟨0, hd⟩
  let k1 : Fin d → ℤ := Pi.single i0 1
  have hk1_ne0 : k1 ≠ 0 := fun h ↦ by have := congrFun h i0; simp [k1] at this
  let uZeroMean : PeriodicSobolev d L m :=
    ofRealFourierCoeffs
      (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0)
      (fun k ↦ by
        by_cases h1 : k = k1
        · subst h1; simp
        · by_cases h2 : k = -k1
          · subst h2; simp
          · simp [h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
              show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)])
      (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2])
  let uConst : PeriodicSobolev d L m :=
    ofRealFourierCoeffs
      (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0)
      (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) (fun _ ↦ by simp)
      (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk])
  have huZeroMean_k1 : torusCosCoeff uZeroMean.val k1 = 1 := by
    simpa only [true_or, ↓reduceIte] using
      torusCosCoeff_ofRealFourierCoeffs (d := d) (L := L) (m := m)
        (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ k1
  have huZeroMean_0 : torusCosCoeff uZeroMean.val 0 = 0 := by
    simpa only [hk1_ne0.symm, (neg_ne_zero.2 hk1_ne0).symm, or_self, ↓reduceIte] using
      torusCosCoeff_ofRealFourierCoeffs (d := d) (L := L) (m := m)
        (fun k ↦ if k = k1 ∨ k = -k1 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ 0
  have huConst_0 : torusCosCoeff uConst.val 0 = 1 := by
    simpa only [↓reduceIte] using
      torusCosCoeff_ofRealFourierCoeffs (d := d) (L := L) (m := m)
        (fun k ↦ if k = 0 then (1 : ℝ) else 0) (fun _ ↦ 0) _ _ _ 0
  refine ⟨uZeroMean, uConst, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun w : PeriodicSobolev d L m ↦ torusCosCoeff w.val k1) h0
    rw [val_zero, torusCosCoeff_zero_periodic hL.out, huZeroMean_k1] at hc; linarith
  · rw [toL2_apply, isPeriodicZeroMean_iff]; exact huZeroMean_0
  · intro h0
    have hc := congrArg (fun w : PeriodicSobolev d L m ↦ torusCosCoeff w.val 0) h0
    rw [val_zero, torusCosCoeff_zero_periodic hL.out, huConst_0] at hc; linarith
  · rw [toL2_apply, isPeriodicZeroMean_iff, huConst_0]; norm_num

end Examples

end PaperLib.UnitAddTorus
