module

public import PaperLib.Analysis.PDE.KimuraDrift.SpectralBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Series Regularity, Forward Interior Density, and Spatial Green Identity

Termwise Fréchet differentiation and $C^\infty$ smoothness for spectral series on convex sets,
the forward Kimura spectral interior density $r(t, x)$, classical satisfaction of the forward
Fokker–Planck PDE on $(0, \infty) \times (0, 1)$, uniform exponential decay at rate
$\lambda_0 > 0$, and boundary-aware spatial integration by parts on $[0, 1]$.

## Main declarations

* `KimuraDrift.hasFDerivWithinAt_tsum_of_convex`, `KimuraDrift.hasDerivWithinAt_tsum_of_convex`,
  `KimuraDrift.contDiffOn_spectral_series`, `KimuraDrift.kimuraBackwardOpWithin_tsum_eigenEta`:
  termwise differentiation, joint $C^\infty$ smoothness, and backward operator action on rapidly
  decaying spectral series.
* `KimuraDrift.kimuraModeCoeff`, `KimuraDrift.kimuraInteriorDensity`,
  `KimuraDrift.contDiffOn_kimuraInteriorDensity`,
  `KimuraDrift.deriv_kimuraInteriorDensity_add_kimuraForwardOp_eq_zero`,
  `KimuraDrift.exists_abs_kimuraInteriorDensity_le_exp`: forward interior density
  $r(t, x) = \sum_j \hat f_j e^{-\lambda_j t} \alpha_j(x)$, joint smoothness on
  $(0, \infty) \times [0, 1]$, classical forward PDE $\partial_t r + \mathcal{K} r = 0$ on
  $(0, \infty) \times (0, 1)$, and uniform exponential decay on $[1, \infty) \times [0, 1]$.
* `KimuraDrift.kimuraBackwardOpWithin_const`,
  `KimuraDrift.kimuraBackwardOpWithin_kimuraFixationProb`,
  `KimuraDrift.integral_kimuraBackwardOpWithin_mul_eq`: harmonicity of $1$ and $\theta$ on
  $[0, 1]$ and spatial Green identity with exact boundary flux terms $\rho(0)f(0) + \rho(1)f(1)$.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff Interval

/-! ### Termwise convex-set series differentiation and joint $C^\infty$ smoothness -/

/-- Termwise Fréchet differentiation of a series on a convex set `s` under uniform summable
derivative bounds. -/
theorem hasFDerivWithinAt_tsum_of_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : Convex ℝ s) {f : ℕ → E → F} {f' : ℕ → E → E →L[ℝ] F} {u : ℕ → ℝ}
    (hu : Summable u) (hf : ∀ n, ∀ x ∈ s, HasFDerivWithinAt (f n) (f' n x) s x)
    (hbound : ∀ n, ∀ x ∈ s, ‖f' n x‖ ≤ u n)
    (hsum : ∀ x ∈ s, Summable (fun n ↦ f n x)) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) s x := by
  have hf'_sum : Summable (fun n ↦ f' n x) := Summable.of_norm_bounded hu (fun n ↦ hbound n x hx)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : {k : ℕ // k ∉ Finset.range N}, u n) atTop (𝓝 0) := by
    simp_rw [fun N ↦ eq_sub_of_add_eq' (hu.sum_add_tsum_subtype_compl (Finset.range N))]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' n, u n)).sub hu.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c / 4))).exists
  let sN : Finset ℕ := Finset.range N
  have hfin : HasFDerivWithinAt (fun y ↦ ∑ n ∈ sN, f n y) (∑ n ∈ sN, f' n x) s x := by
    simpa [FunLike.coe_sum, Finset.sum_apply] using
      HasFDerivWithinAt.fun_sum (u := sN) (fun n _ ↦ hf n x hx)
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hfin
  filter_upwards [hfin (show 0 < c / 2 by positivity), self_mem_nhdsWithin] with y hy_fin hy
  have hsub_eq : ((∑' n, f n y) - (∑' n, f n x) - (∑' n, f' n x) (y - x)) =
      ((∑ n ∈ sN, f n y) - (∑ n ∈ sN, f n x) - (∑ n ∈ sN, f' n x) (y - x)) +
      ((∑' n : {k : ℕ // k ∉ sN}, (f n y - f n x)) -
        (∑' n : {k : ℕ // k ∉ sN}, f' n x) (y - x)) := by
    have hs1 : (∑' n : {k : ℕ // k ∉ sN}, f n y) - (∑' n : {k : ℕ // k ∉ sN}, f n x) =
        ∑' n : {k : ℕ // k ∉ sN}, (f n y - f n x) :=
      (((hsum y hy).subtype _).tsum_sub ((hsum x hx).subtype _)).symm
    have hs2 : ((∑' n, f' n x) - (∑ n ∈ sN, f' n x)) (y - x) =
        (∑' n, f' n x) (y - x) - (∑ n ∈ sN, f' n x) (y - x) := rfl
    rw [← hs1, ← sub_eq_of_eq_add' ((hsum y hy).sum_add_tsum_subtype_compl sN).symm,
      ← sub_eq_of_eq_add' ((hsum x hx).sum_add_tsum_subtype_compl sN).symm,
      ← sub_eq_of_eq_add' (hf'_sum.sum_add_tsum_subtype_compl sN).symm, hs2]; abel
  have hmv : ∀ n : {k : ℕ // k ∉ sN}, ‖f n y - f n x‖ ≤ u n * ‖y - x‖ := fun n ↦
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf n) (hbound n) hx hy
  have hsn1 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmv ((hu.subtype _).mul_right _)
  have htail_diff : ‖∑' n : {k : ℕ // k ∉ sN}, (f n y - f n x)‖ ≤
      (∑' n : {k : ℕ // k ∉ sN}, u n) * ‖y - x‖ :=
    (norm_tsum_le_tsum_norm hsn1).trans
      ((Summable.tsum_le_tsum hmv hsn1 ((hu.subtype _).mul_right _)).trans_eq tsum_mul_right)
  have hsn2 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n : {k : ℕ // k ∉ sN} ↦ hbound n x hx) (hu.subtype _)
  have htail_d : ‖(∑' n : {k : ℕ // k ∉ sN}, f' n x) (y - x)‖ ≤
      (∑' n : {k : ℕ // k ∉ sN}, u n) * ‖y - x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_tsum_le_tsum_norm hsn2).trans
        (Summable.tsum_le_tsum (fun n ↦ hbound n x hx) hsn2 (hu.subtype _))) (norm_nonneg _))
  rw [hsub_eq]; have hlt : ∑' n : {k : ℕ // k ∉ sN}, u n ≤ c / 4 := le_of_lt hN
  calc ‖((∑ n ∈ sN, f n y) - (∑ n ∈ sN, f n x) - (∑ n ∈ sN, f' n x) (y - x)) +
        ((∑' n : {k : ℕ // k ∉ sN}, (f n y - f n x)) -
          (∑' n : {k : ℕ // k ∉ sN}, f' n x) (y - x))‖
      ≤ ‖(∑ n ∈ sN, f n y) - (∑ n ∈ sN, f n x) - (∑ n ∈ sN, f' n x) (y - x)‖ +
        (‖∑' n : {k : ℕ // k ∉ sN}, (f n y - f n x)‖ +
          ‖(∑' n : {k : ℕ // k ∉ sN}, f' n x) (y - x)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ (c / 2) * ‖y - x‖ + ((c / 4) * ‖y - x‖ + (c / 4) * ‖y - x‖) :=
        add_le_add hy_fin (add_le_add (htail_diff.trans (by gcongr)) (htail_d.trans (by gcongr)))
    _ = c * ‖y - x‖ := by ring

/-- Termwise one-dimensional differentiation on a convex subset `s ⊆ ℝ`. -/
theorem hasDerivWithinAt_tsum_of_convex {s : Set ℝ} (hs : Convex ℝ s)
    {f f' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ n, ∀ x ∈ s, HasDerivWithinAt (f n) (f' n x) s x)
    (hbound : ∀ n, ∀ x ∈ s, |f' n x| ≤ u n)
    (hsum : ∀ x ∈ s, Summable (fun n ↦ f n x)) {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt (fun y ↦ ∑' n, f n y) (∑' n, f' n x) s x := by
  have hb : ∀ n y, y ∈ s → ‖ContinuousLinearMap.toSpanSingleton ℝ (f' n y)‖ ≤ u n :=
    fun n y hy ↦ by
      rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      exact hbound n y hy
  have hfd := hasFDerivWithinAt_tsum_of_convex hs hu
    (fun n y hy ↦ (hf n y hy).hasFDerivWithinAt) hb hsum hx
  have hmap := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_tsum
    (f := fun n ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' n x))
    (Summable.of_norm_bounded hu (fun n ↦ hb n x hx))
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul] at hmap
  exact hfd.hasDerivWithinAt.congr_deriv hmap

private lemma iteratedFDerivWithin_tsum_and_contDiffOn_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : ℕ → E → F} {v : ℕ → ℕ → ℝ} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s)
    (hv : ∀ k : ℕ, Summable (v k))
    (hbound : ∀ k n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f n) s x‖ ≤ v k n) :
    (∀ k : ℕ, ∀ x ∈ s, iteratedFDerivWithin ℝ k (fun y ↦ ∑' n, f n y) s x =
        ∑' n, iteratedFDerivWithin ℝ k (f n) s x) ∧
    ContDiffOn ℝ ∞ (fun y ↦ ∑' n, f n y) s := by
  have hdiff_n : ∀ k n, ∀ y ∈ s, HasFDerivWithinAt (iteratedFDerivWithin ℝ k (f n) s)
      (fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) s) s y) s y := fun k n y hy ↦
    (((hf n).differentiableOn_iteratedFDerivWithin (m := k)
      (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _)) hu) y hy).hasFDerivWithinAt
  have hbound_n : ∀ k n, ∀ y ∈ s,
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) s) s y‖ ≤ v (k + 1) n := fun k n y hy ↦ by
    rw [fderivWithin_iteratedFDerivWithin, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hbound (k + 1) n y hy
  have hiter : ∀ k : ℕ, ∀ x ∈ s, iteratedFDerivWithin ℝ k (fun y ↦ ∑' n, f n y) s x =
      ∑' n, iteratedFDerivWithin ℝ k (f n) s x := by
    intro k; induction k with
    | zero =>
      intro x hx; ext m; simp only [iteratedFDerivWithin_zero_apply]
      have hsum := Summable.of_norm_bounded (hv 0) (fun n ↦ hbound 0 n x hx)
      simpa [iteratedFDerivWithin_zero_apply] using
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) F m).map_tsum hsum).symm
    | succ k ih =>
      intro x hx; let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
      have hderiv := hasFDerivWithinAt_tsum_of_convex hs (hv (k + 1)) (hdiff_n k)
        (hbound_n k) (fun y hy ↦ Summable.of_norm_bounded (hv k) (fun n ↦ hbound k n y hy)) hx
      have heq1 : e (iteratedFDerivWithin ℝ (k + 1) (fun y ↦ ∑' n, f n y) s x) =
          ∑' n, e (iteratedFDerivWithin ℝ (k + 1) (f n) s x) := by
        change fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun y ↦ ∑' n, f n y) s) s x =
          ∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) s) s x
        rw [fderivWithin_congr (fun y hy ↦ ih y hy) (ih x hx)]; exact hderiv.fderivWithin (hu x hx)
      have hmap := (e.toContinuousLinearEquiv.toContinuousLinearMap).map_tsum
        (Summable.of_norm_bounded (hv (k + 1)) (fun n ↦ hbound (k + 1) n x hx))
      exact e.injective (heq1.trans (by simpa using hmap.symm))
  refine ⟨hiter, (contDiffOn_iff_continuousOn_differentiableOn hu).2 ⟨fun m _ ↦
    (continuousOn_tsum (fun n ↦ (hf n).continuousOn_iteratedFDerivWithin (by simp) hu)
      (hv m) (fun n x hx ↦ hbound m n x hx)).congr (fun x hx ↦ hiter m x hx), fun m _ x hx ↦
    ((hasFDerivWithinAt_tsum_of_convex hs (hv (m + 1)) (hdiff_n m) (hbound_n m)
      (fun y hy ↦ Summable.of_norm_bounded (hv m) (fun n ↦ hbound m n y hy)) hx).congr
      (fun y hy ↦ hiter m y hy) (hiter m x hx)).differentiableWithinAt⟩⟩

private lemma norm_iteratedFDerivWithin_comp_clm_le {S : Set (ℝ × ℝ)} {u : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hu : UniqueDiffOn ℝ u) (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g u) (hmap : MapsTo L S u) {p : ℝ × ℝ} (hp : p ∈ S)
    (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (g ∘ L) S p‖ ≤ |iteratedDerivWithin k g u (L p)| := by
  have hts : HasFTaylorSeriesUpToOn k (g ∘ L)
      (fun x i ↦ (iteratedFDerivWithin ℝ i g u (L x)).compContinuousLinearMap fun _ ↦ L) S :=
    (((hg.of_le (WithTop.coe_le_coe.2 le_top)).ftaylorSeriesWithin hu).compContinuousLinearMap
      L).mono hmap
  rw [(hts.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hS hp).symm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDerivWithin ℝ k g u (L p)‖ * ∏ _i : Fin k, ‖L‖
      ≤ ‖iteratedFDerivWithin ℝ k g u (L p)‖ * ∏ _i : Fin k, (1 : ℝ) := by gcongr
    _ = |iteratedDerivWithin k g u (L p)| := by
        rw [Finset.prod_const_one, mul_one, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          Real.norm_eq_abs]

private lemma iteratedDeriv_exp_neg_mul (lam_val t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s ↦ Real.exp (-lam_val * s)) t =
      (-lam_val) ^ k * Real.exp (-lam_val * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s ↦ Real.exp (-lam_val * s)) =
        fun s ↦ (-lam_val) ^ k * Real.exp (-lam_val * s) from funext ih]
    have h1 : HasDerivAt (fun s ↦ Real.exp (-lam_val * s))
        (Real.exp (-lam_val * t) * (-lam_val)) t :=
      ((Real.hasDerivAt_exp (-lam_val * t)).comp t
        ((hasDerivAt_id t).const_mul (-lam_val))).congr_deriv (by ring)
    exact (by convert h1.const_mul ((-lam_val) ^ k) using 1; ring :
      HasDerivAt (fun s ↦ (-lam_val) ^ k * Real.exp (-lam_val * s))
        ((-lam_val) ^ (k + 1) * Real.exp (-lam_val * t)) t).deriv

/-- Joint $C^\infty(T_{\mathrm{set}} \times [0, 1])$ smoothness for a spectral series
$\sum_j c_j e^{-\lambda_j t} f_j(x)$. -/
theorem contDiffOn_spectral_series {Tset : Set ℝ}
    (hT_conv : Convex ℝ Tset) (hT_uniq : UniqueDiffOn ℝ Tset)
    {lam : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j) {c : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (Icc (0 : ℝ) 1))
    {Mf : ℕ → ℝ} (hMf_pos : ∀ k, 0 < Mf k)
    (hf_bound : ∀ k j, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin k (f j) (Icc (0 : ℝ) 1) x| ≤ Mf k * (1 + lam j) ^ (k + 2))
    {M : ℕ → ℕ → ℝ} (hM_sum : ∀ k, Summable (M k))
    (hM_bound : ∀ k j, ∀ t ∈ Tset,
      |c j| * (1 + lam j) ^ (k + 2) * Real.exp (-lam j * t) ≤ M k j) :
    ContDiffOn ℝ ∞
      (Function.uncurry fun t x ↦ ∑' j, c j * Real.exp (-lam j * t) * f j x)
      (Tset ×ˢ Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Tset ×ˢ Icc (0 : ℝ) 1
  have hS_uniq : UniqueDiffOn ℝ S := hT_uniq.prod (uniqueDiffOn_Icc zero_lt_one)
  let term : ℕ → ℝ × ℝ → ℝ := fun j p ↦ c j * Real.exp (-lam j * p.1) * f j p.2
  have hterm_cd : ∀ j, ContDiffOn ℝ ∞ (term j) S := fun j ↦
    (contDiffOn_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn).mul
      ((hf j).comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2))
  let Mmax : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).sup' ⟨0, by simp⟩ Mf
  have hMmax_ge : ∀ k i, i ≤ k → Mf i ≤ Mmax k := fun k i hi ↦
    Finset.le_sup' Mf (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hMmax_pos : ∀ k, 0 < Mmax k := fun k ↦ (hMf_pos 0).trans_le (hMmax_ge k 0 (Nat.zero_le k))
  let v : ℕ → ℕ → ℝ := fun k j ↦ (2 : ℝ) ^ k * Mmax k * M k j
  have hbound : ∀ k j, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k (term j) S p‖ ≤ v k j := by
    intro k j p hp; have hlam := hlam_pos j
    have hg1_cd : ContDiffOn ℝ ∞ (fun t ↦ c j * Real.exp (-lam j * t)) Tset :=
      contDiffOn_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have h1_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ c j * Real.exp (-lam j * q.1)) S :=
      hg1_cd.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
    have h2_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ f j q.2) S :=
      (hf j).comp contDiff_snd.contDiffOn (fun _ hq ↦ hq.2)
    refine (norm_iteratedFDerivWithin_mul_le h1_cd h2_cd hS_uniq hp (n := k) (by simp)).trans ?_
    have hterm_le : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ ↦ c j * Real.exp (-lam j * q.1)) S p‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun q : ℝ × ℝ ↦ f j q.2) S p‖ ≤
        (k.choose i : ℝ) * (Mmax k * M k j) := fun i hi ↦ by
      have hA : ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ ↦ c j * Real.exp (-lam j * q.1)) S p‖ ≤
          |c j| * (1 + lam j) ^ i * Real.exp (-lam j * p.1) := by
        refine (norm_iteratedFDerivWithin_comp_clm_le hS_uniq hT_uniq
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
          hg1_cd (fun _ hq ↦ hq.1) hp i).trans ?_
        have hglobal : ContDiff ℝ ∞ (fun t ↦ c j * Real.exp (-lam j * t)) :=
          contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        change |iteratedDerivWithin i (fun t ↦ c j * Real.exp (-lam j * t)) Tset p.1| ≤ _
        rw [iteratedDerivWithin_eq_iteratedDeriv hT_uniq
          ((hglobal.contDiffAt (n := ∞)).of_le (WithTop.coe_le_coe.2 le_top)) hp.1,
          iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_mul, abs_mul, abs_mul, abs_pow,
          abs_neg, abs_of_pos hlam, abs_of_pos (Real.exp_pos _), mul_assoc]
        have hpow : lam j ^ i ≤ (1 + lam j) ^ i := by gcongr; linarith
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (abs_nonneg (c j))
      have hB : ‖iteratedFDerivWithin ℝ (k - i) (fun q : ℝ × ℝ ↦ f j q.2) S p‖ ≤
          Mmax k * (1 + lam j) ^ (k - i + 2) :=
        (norm_iteratedFDerivWithin_comp_clm_le hS_uniq (uniqueDiffOn_Icc zero_lt_one)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
          (hf j) (fun _ hq ↦ hq.2) hp (k - i)).trans ((hf_bound (k - i) j p.2 hp.2).trans
            (mul_le_mul_of_nonneg_right (hMmax_ge k (k - i) (Nat.sub_le k i)) (by positivity)))
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow_add : (1 + lam j) ^ i * (1 + lam j) ^ (k - i + 2) = (1 + lam j) ^ (k + 2) := by
        rw [← pow_add]; congr 1; omega
      have hprod := (mul_le_mul hA hB (norm_nonneg _) (by positivity)).trans <| by
        calc (|c j| * (1 + lam j) ^ i * Real.exp (-lam j * p.1)) *
              (Mmax k * (1 + lam j) ^ (k - i + 2))
            = Mmax k * (|c j| * ((1 + lam j) ^ i * (1 + lam j) ^ (k - i + 2)) *
                Real.exp (-lam j * p.1)) := by ring
          _ ≤ Mmax k * M k j := by
              rw [hpow_add]
              exact mul_le_mul_of_nonneg_left (hM_bound k j p.1 hp.1) (hMmax_pos k).le
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun q : ℝ × ℝ ↦ c j * Real.exp (-lam j * q.1)) S p‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q : ℝ × ℝ ↦ f j q.2) S p‖
        ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Mmax k * M k j) :=
          (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_mul _ _ _).symm
      _ = v k j := by
          rw [(by exact_mod_cast Nat.sum_range_choose k :
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k)]; simp only [v]; ring
  exact (iteratedFDerivWithin_tsum_and_contDiffOn_of_convex (hT_conv.prod (convex_Icc 0 1))
    hS_uniq hterm_cd (fun k ↦ (hM_sum k).mul_left _) hbound).2

/-- Termwise action of `kimuraBackwardOpWithin η β` on a rapidly decaying eigenfunction series
$\sum_j a_j \eta_j(x)$ on $[0, 1]$. -/
theorem kimuraBackwardOpWithin_tsum_eigenEta (η β : ℝ)
    {a : ℕ → ℝ} (ha : Summable (fun j ↦ |a j| * (1 + kimuraEigenval η β j) ^ 4))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β (fun y ↦ ∑' j, a j * eigenEta η β j y) x =
      ∑' j, a j * (-kimuraEigenval η β j * eigenEta η β j x) := by
  obtain ⟨C0, hC0, hη0⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
  obtain ⟨C1, hC1, hη1⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 1
  obtain ⟨C2, _, hη2⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 2
  have hpow_le : ∀ (k : ℕ) (_ : k ≤ 4) (j : ℕ),
      (1 + kimuraEigenval η β j) ^ k ≤ (1 + kimuraEigenval η β j) ^ 4 := fun k hk j ↦
    pow_le_pow_right₀ (by linarith [kimuraEigenval_pos η β j]) hk
  have hb0 : ∀ j, ∀ y ∈ Icc (0 : ℝ) 1,
      |a j * eigenEta η β j y| ≤ C0 * (|a j| * (1 + kimuraEigenval η β j) ^ 4) := fun j y hy ↦ by
    have h2 := hη0 j y hy; simp only [iteratedDerivWithin_zero, zero_add] at h2; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (hpow_le 2 (by omega) j) hC0.le)) (abs_nonneg _)).trans_eq (by ring)
  have hb1 : ∀ j, ∀ y ∈ Icc (0 : ℝ) 1,
      |a j * derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) y| ≤
        C1 * (|a j| * (1 + kimuraEigenval η β j) ^ 4) := fun j y hy ↦ by
    have h2 := hη1 j y hy; rw [iteratedDerivWithin_one] at h2; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (hpow_le 3 (by omega) j) hC1.le)) (abs_nonneg _)).trans_eq (by ring)
  have hb2 : ∀ j, ∀ y ∈ Icc (0 : ℝ) 1,
      |a j * derivWithin (derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) y| ≤
        C2 * (|a j| * (1 + kimuraEigenval η β j) ^ 4) := fun j y hy ↦ by
    have h2 := hη2 j y hy; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at h2
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
  have hsum0 : ∀ y ∈ Icc (0 : ℝ) 1, Summable (fun j ↦ a j * eigenEta η β j y) := fun y hy ↦
    Summable.of_norm_bounded (ha.mul_left C0) fun j ↦ by simpa [Real.norm_eq_abs] using hb0 j y hy
  have hsum1 : ∀ y ∈ Icc (0 : ℝ) 1,
      Summable (fun j ↦ a j * derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) y) := fun y hy ↦
    Summable.of_norm_bounded (ha.mul_left C1) fun j ↦ by simpa [Real.norm_eq_abs] using hb1 j y hy
  have hsum2 : Summable (fun j ↦
      a j * derivWithin (derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x) :=
    Summable.of_norm_bounded (ha.mul_left C2) fun j ↦ by simpa [Real.norm_eq_abs] using hb2 j x hx
  have hdx1 : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun z ↦ ∑' j, a j * eigenEta η β j z)
      (∑' j, a j * derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) y) (Icc (0 : ℝ) 1) y :=
    fun y hy ↦ hasDerivWithinAt_tsum_of_convex (convex_Icc 0 1) (ha.mul_left C1)
      (fun j z hz ↦ (((contDiffOn_eigenEta η β j).differentiableOn (by decide) z
        hz).hasDerivWithinAt).const_mul _) hb1 hsum0 hy
  have hdx2 : HasDerivWithinAt
      (derivWithin (fun z ↦ ∑' j, a j * eigenEta η β j z) (Icc (0 : ℝ) 1))
      (∑' j, a j *
        derivWithin (derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x)
      (Icc (0 : ℝ) 1) x := by
    have h2 := hasDerivWithinAt_tsum_of_convex (convex_Icc 0 1) (ha.mul_left C2) (fun j z hz ↦
      ((((contDiffOn_eigenEta η β j).derivWithin (uniqueDiffOn_Icc zero_lt_one)
        (WithTop.coe_le_coe.2 le_top)).differentiableOn (by decide : (1 : ℕ∞ω) ≠ 0) z
        hz).hasDerivWithinAt).const_mul _) hb2 hsum1 hx
    have hcongr : EqOn (derivWithin (fun z ↦ ∑' j, a j * eigenEta η β j z) (Icc (0 : ℝ) 1))
        (fun y ↦ ∑' j, a j * derivWithin (eigenEta η β j) (Icc (0 : ℝ) 1) y) (Icc (0 : ℝ) 1) :=
      fun y hy ↦ (hdx1 y hy).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)
    exact h2.congr hcongr (hcongr hx)
  rw [kimuraBackwardOpWithin_def, (hdx1 x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
    hdx2.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx), ← tsum_mul_left, ← tsum_mul_left,
    ← (hsum2.mul_left _).tsum_add ((hsum1 x hx).mul_left _)]
  congr 1; ext j
  have heig := kimuraBackwardOpWithin_eigenEta η β j hx
  rw [kimuraBackwardOpWithin_def] at heig
  linear_combination a j * heig

/-! ### Forward spectral interior density, classical forward PDE, and exponential decay -/

/-- Spectral expansion coefficient $\hat f_j = \int_{(0, 1)} \eta_j(x)\,df_0(x)$ of a measure
$f_0$ on $[0, 1]$. -/
def kimuraModeCoeff (η β : ℝ) (f₀ : Measure ℝ) (j : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, eigenEta η β j x ∂f₀

lemma kimuraModeCoeff_def (η β : ℝ) (f₀ : Measure ℝ) (j : ℕ) :
    kimuraModeCoeff η β f₀ j = ∫ x in Ioo (0 : ℝ) 1, eigenEta η β j x ∂f₀ := rfl

/-- Agreement of `kimuraModeCoeff` with integration over $[0, 1]$
since $\eta_j(0) = \eta_j(1) = 0$. -/
theorem kimuraModeCoeff_eq_setIntegral_Icc (η β : ℝ) (f₀ : Measure ℝ) (j : ℕ) :
    kimuraModeCoeff η β f₀ j = ∫ x in Icc (0 : ℝ) 1, eigenEta η β j x ∂f₀ := by
  rw [kimuraModeCoeff_def, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp [indicator_of_mem hx, indicator_of_mem (Ioo_subset_Icc_self hx)]
  · by_cases hxI : x ∈ Icc (0 : ℝ) 1
    · rcases eq_or_lt_of_le hxI.1 with rfl | hx0
      · simp
      · rcases eq_or_lt_of_le hxI.2 with rfl | hx1
        · simp
        · exact absurd ⟨hx0, hx1⟩ hx
    · simp [indicator_of_notMem hx, indicator_of_notMem hxI]

/-- Forward spectral interior density
$r(t, x) = \sum_{j=0}^\infty \hat f_j e^{-\lambda_j t} \alpha_j(x)$. -/
def kimuraInteriorDensity (η β : ℝ) (f₀ : Measure ℝ) (t x : ℝ) : ℝ :=
  ∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) * eigenAlpha η β j x

lemma kimuraInteriorDensity_def (η β : ℝ) (f₀ : Measure ℝ) (t x : ℝ) :
    kimuraInteriorDensity η β f₀ t x =
      ∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        eigenAlpha η β j x := rfl

/-- Uniform polynomial bound on $|\hat f_j|$ for any finite Borel measure $f_0$. -/
theorem exists_abs_kimuraModeCoeff_le (η β : ℝ) :
    ∃ C > 0, ∀ (f₀ : Measure ℝ) [IsFiniteMeasure f₀] (j : ℕ),
      |kimuraModeCoeff η β f₀ j| ≤
        C * (1 + kimuraEigenval η β j) ^ 2 * (f₀ (Ioo (0 : ℝ) 1)).toReal := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
  refine ⟨C, hC, fun f₀ _ j ↦ ?_⟩
  rw [kimuraModeCoeff_def]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := f₀) (s := Ioo (0 : ℝ) 1)
    (f := eigenEta η β j) (C := C * (1 + kimuraEigenval η β j) ^ 2) (hs := measure_lt_top f₀ _)
    (hC := fun x hx ↦ by
      have hb := hbound j x (Ioo_subset_Icc_self hx)
      simpa only [iteratedDerivWithin_zero, zero_add, Real.norm_eq_abs] using hb)
  rw [Real.norm_eq_abs, measureReal_def] at h1; linarith

/-- Joint $C^\infty((0, \infty) \times [0, 1])$ smoothness of `kimuraInteriorDensity η β f₀`
up to the spatial boundary $\{0, 1\}$. -/
theorem contDiffOn_kimuraInteriorDensity (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ContDiffOn ℝ ∞ (Function.uncurry (kimuraInteriorDensity η β f₀))
      (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  let δ : ℝ := t₀ / 2; have hδ : 0 < δ := half_pos ht₀
  have hcd_δ : ContDiffOn ℝ ∞ (Function.uncurry (kimuraInteriorDensity η β f₀))
      (Ici δ ×ˢ Icc (0 : ℝ) 1) := by
    obtain ⟨C₀, _, hcoeff⟩ := exists_abs_kimuraModeCoeff_le η β
    let M : ℕ → ℕ → ℝ := fun k j ↦ C₀ * (f₀ (Ioo (0 : ℝ) 1)).toReal *
      ((1 + kimuraEigenval η β j) ^ (k + 4) * Real.exp (-kimuraEigenval η β j * δ))
    refine contDiffOn_spectral_series (convex_Ici δ) (uniqueDiffOn_Ici δ) (kimuraEigenval_pos η β)
      (contDiffOn_eigenAlpha η β)
      (fun k ↦ (exists_iteratedDerivWithin_eigenAlpha_bound η β k).choose_spec.1)
      (fun k j x hx ↦ (exists_iteratedDerivWithin_eigenAlpha_bound η β k).choose_spec.2 j x hx)
      (M := M) (fun k ↦ (summable_pow_mul_exp_neg_kimuraEigenval η β (k + 4) hδ).mul_left _)
      fun k j t ht ↦ ?_
    have hlam := kimuraEigenval_pos η β j
    have hexp : Real.exp (-kimuraEigenval η β j * t) ≤ Real.exp (-kimuraEigenval η β j * δ) :=
      Real.exp_le_exp.2 (by nlinarith [ht.out])
    have hpow : (1 + kimuraEigenval η β j) ^ 2 * (1 + kimuraEigenval η β j) ^ (k + 2) =
        (1 + kimuraEigenval η β j) ^ (k + 4) := by rw [← pow_add]; congr 1; omega
    calc |kimuraModeCoeff η β f₀ j| * (1 + kimuraEigenval η β j) ^ (k + 2) *
          Real.exp (-kimuraEigenval η β j * t)
        ≤ (C₀ * (1 + kimuraEigenval η β j) ^ 2 * (f₀ (Ioo (0 : ℝ) 1)).toReal) *
            (1 + kimuraEigenval η β j) ^ (k + 2) * Real.exp (-kimuraEigenval η β j * δ) := by
          gcongr; exact hcoeff f₀ j
      _ = M k j := by dsimp [M]; rw [← hpow]; ring
  have hnhds : Ici δ ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝[Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1] (t₀, x₀) := by
    rw [mem_nhdsWithin]
    exact ⟨Ioi δ ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨half_lt_self ht₀, trivial⟩,
      fun _ ⟨⟨ht, _⟩, ⟨_, hx⟩⟩ ↦ ⟨ht.le, hx⟩⟩
  exact (hcd_δ (t₀, x₀) ⟨(half_lt_self ht₀).le, hx₀⟩).mono_of_mem_nhdsWithin hnhds

/-- Classical forward Fokker–Planck PDE $\partial_t r(t, x) + \mathcal{K} r(t, x) = 0$
on $(0, \infty) \times (0, 1)$. -/
theorem deriv_kimuraInteriorDensity_add_kimuraForwardOp_eq_zero (η β : ℝ)
    (f₀ : Measure ℝ) [IsFiniteMeasure f₀] {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (fun s ↦ kimuraInteriorDensity η β f₀ s x) t +
      kimuraForwardOp (kimuraSelectionDrift η β) (kimuraInteriorDensity η β f₀ t) x = 0 := by
  obtain ⟨C₀, _, hcoeff⟩ := exists_abs_kimuraModeCoeff_le η β
  obtain ⟨Cα0, hCα0, hα0⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 0
  obtain ⟨Cα1, hCα1, hα1⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 1
  obtain ⟨Cα2, hCα2, hα2⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 2
  let δ : ℝ := t / 2; have hδ : 0 < δ := half_pos ht; have hδ_le : δ ≤ t := (half_lt_self ht).le
  have hbound_k : ∀ (s : ℝ), δ ≤ s → ∀ (m : ℕ) (C : ℝ), 0 ≤ C → ∀ j,
      |kimuraModeCoeff η β f₀ j| * Real.exp (-kimuraEigenval η β j * s) *
          (C * (1 + kimuraEigenval η β j) ^ m) ≤
        C₀ * (f₀ (Ioo (0 : ℝ) 1)).toReal * C *
          ((1 + kimuraEigenval η β j) ^ (m + 2) * Real.exp (-kimuraEigenval η β j * δ)) := by
    intro s hs m C hC j; have hlam := kimuraEigenval_pos η β j
    have hexp : Real.exp (-kimuraEigenval η β j * s) ≤ Real.exp (-kimuraEigenval η β j * δ) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hpow : (1 + kimuraEigenval η β j) ^ 2 * (1 + kimuraEigenval η β j) ^ m =
        (1 + kimuraEigenval η β j) ^ (m + 2) := by rw [← pow_add]; congr 1; omega
    calc |kimuraModeCoeff η β f₀ j| * Real.exp (-kimuraEigenval η β j * s) *
          (C * (1 + kimuraEigenval η β j) ^ m)
        ≤ (C₀ * (1 + kimuraEigenval η β j) ^ 2 * (f₀ (Ioo (0 : ℝ) 1)).toReal) *
            Real.exp (-kimuraEigenval η β j * δ) * (C * (1 + kimuraEigenval η β j) ^ m) := by
          gcongr; exact hcoeff f₀ j
      _ = _ := by rw [← hpow]; ring
  have hb_alpha : ∀ (m : ℕ) (C : ℝ) (_ : 0 ≤ C) (j : ℕ) (v : ℝ),
      |v| ≤ C * (1 + kimuraEigenval η β j) ^ m →
      ‖kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) * v‖ ≤
        C₀ * (f₀ (Ioo (0 : ℝ) 1)).toReal * C *
          ((1 + kimuraEigenval η β j) ^ (m + 2) * Real.exp (-kimuraEigenval η β j * δ)) :=
    fun m C hC j v hv ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (hbound_k t hδ_le m C hC j)
  have hS0 : ∀ y ∈ Ioo (0 : ℝ) 1, Summable (fun j ↦ kimuraModeCoeff η β f₀ j *
      Real.exp (-kimuraEigenval η β j * t) * eigenAlpha η β j y) := fun y hy ↦
    Summable.of_norm_bounded ((summable_pow_mul_exp_neg_kimuraEigenval η β 4 hδ).mul_left _)
      fun j ↦ hb_alpha 2 Cα0 hCα0.le j _ (by simpa using hα0 j y (Ioo_subset_Icc_self hy))
  have hdt : HasDerivAt (fun s ↦ kimuraInteriorDensity η β f₀ s x)
      (∑' j, (-kimuraEigenval η β j) * kimuraModeCoeff η β f₀ j *
        Real.exp (-kimuraEigenval η β j * t) * eigenAlpha η β j x) t := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi δ) (y₀ := t)
      (g := fun j s ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * s) *
        eigenAlpha η β j x)
      (g' := fun j s ↦ (-kimuraEigenval η β j) * kimuraModeCoeff η β f₀ j *
        Real.exp (-kimuraEigenval η β j * s) * eigenAlpha η β j x)
      ((summable_pow_mul_exp_neg_kimuraEigenval η β 5 hδ).mul_left _) isOpen_Ioi isPreconnected_Ioi
      (fun j s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ Real.exp (-kimuraEigenval η β j * r))
            (Real.exp (-kimuraEigenval η β j * s) * (-kimuraEigenval η β j)) s :=
          ((Real.hasDerivAt_exp (-kimuraEigenval η β j * s)).comp s
            ((hasDerivAt_id s).const_mul (-kimuraEigenval η β j))).congr_deriv (by ring)
        convert (h1.const_mul (kimuraModeCoeff η β f₀ j)).mul_const (eigenAlpha η β j x) using 1
        ring)
      (fun j s hs ↦ by
        have hlam := kimuraEigenval_pos η β j
        have hle1 : kimuraEigenval η β j ≤ 1 + kimuraEigenval η β j := by linarith
        have h2 := hα0 j x (Ioo_subset_Icc_self hx); simp only [iteratedDerivWithin_zero] at h2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam,
          abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)) (Real.exp_pos _).le)
          h2 (abs_nonneg _) (by positivity)).trans
          ((by ring : (1 + kimuraEigenval η β j) * |kimuraModeCoeff η β f₀ j| *
            Real.exp (-kimuraEigenval η β j * s) * (Cα0 * (1 + kimuraEigenval η β j) ^ 2) =
            |kimuraModeCoeff η β f₀ j| * Real.exp (-kimuraEigenval η β j * s) *
              (Cα0 * (1 + kimuraEigenval η β j) ^ 3)).symm ▸ hbound_k s hs.out.le 3 Cα0 hCα0.le j))
      (half_lt_self ht) (hS0 x hx) (half_lt_self ht)
  have h1_bound : ∀ j z, z ∈ Ioo (0 : ℝ) 1 →
      |deriv (eigenAlpha η β j) z| ≤ Cα1 * (1 + kimuraEigenval η β j) ^ 3 := fun j z hz ↦ by
    have h2 := hα1 j z (Ioo_subset_Icc_self hz)
    rwa [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] at h2
  have hdx1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (kimuraInteriorDensity η β f₀ t)
      (∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        deriv (eigenAlpha η β j) y) y := fun y hy ↦
    hasDerivAt_tsum_of_isPreconnected (t := Ioo (0 : ℝ) 1) (y₀ := y)
      (g := fun j z ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        eigenAlpha η β j z)
      (g' := fun j z ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        deriv (eigenAlpha η β j) z)
      ((summable_pow_mul_exp_neg_kimuraEigenval η β 5 hδ).mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun j z hz ↦ ((((contDiffOn_eigenAlpha η β j).differentiableOn (by decide) z
        (Ioo_subset_Icc_self hz)).differentiableAt
        (Icc_mem_nhds hz.1 hz.2)).hasDerivAt).const_mul _)
      (fun j z hz ↦ hb_alpha 3 Cα1 hCα1.le j _ (h1_bound j z hz)) hy (hS0 y hy) hy
  have hS1 : Summable (fun j ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
      deriv (eigenAlpha η β j) x) :=
    Summable.of_norm_bounded ((summable_pow_mul_exp_neg_kimuraEigenval η β 5 hδ).mul_left _)
      fun j ↦ hb_alpha 3 Cα1 hCα1.le j _ (h1_bound j x hx)
  have hev_deriv : ∀ j z, z ∈ Ioo (0 : ℝ) 1 →
      derivWithin (eigenAlpha η β j) (Icc (0 : ℝ) 1) =ᶠ[𝓝 z] deriv (eigenAlpha η β j) :=
    fun j z hz ↦ Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo 0 1, Ioo_mem_nhds hz.1 hz.2,
      fun _ hw ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2)⟩
  have h2_bound : ∀ j z, z ∈ Ioo (0 : ℝ) 1 →
      |deriv (deriv (eigenAlpha η β j)) z| ≤ Cα2 * (1 + kimuraEigenval η β j) ^ 4 :=
    fun j z hz ↦ by
      have h2 := hα2 j z (Ioo_subset_Icc_self hz)
      rwa [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2), (hev_deriv j z hz).deriv_eq] at h2
  have hdx2 : HasDerivAt (deriv (kimuraInteriorDensity η β f₀ t))
      (∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        deriv (deriv (eigenAlpha η β j)) x) x := by
    let g : ℕ → ℝ → ℝ := fun j z ↦
      kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) * deriv (eigenAlpha η β j) z
    have hd := hasDerivAt_tsum_of_isPreconnected (g := g)
      (g' := fun j z ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        deriv (deriv (eigenAlpha η β j)) z)
      (t := Ioo (0 : ℝ) 1) (y₀ := x)
      ((summable_pow_mul_exp_neg_kimuraEigenval η β 6 hδ).mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun j z hz ↦ by
        have hcd1 : ContDiffOn ℝ 1 (derivWithin (eigenAlpha η β j) (Icc (0 : ℝ) 1)) (Icc 0 1) :=
          (contDiffOn_eigenAlpha η β j).derivWithin (uniqueDiffOn_Icc zero_lt_one)
            (WithTop.coe_le_coe.2 le_top)
        have hd' := ((hcd1.differentiableOn (by decide : (1 : ℕ∞ω) ≠ 0) z
          (Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2)).hasDerivAt
        exact ((hd'.congr_of_eventuallyEq (hev_deriv j z hz).symm).congr_deriv
          (hev_deriv j z hz).deriv_eq).const_mul _)
      (fun j z hz ↦ hb_alpha 4 Cα2 hCα2.le j _ (h2_bound j z hz)) hx hS1 hx
    have hev : (fun y ↦ ∑' j, g j y) =ᶠ[𝓝 x] deriv (kimuraInteriorDensity η β f₀ t) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2,
        fun y hy ↦ (hdx1 y hy).deriv.symm⟩
    exact hd.congr_of_eventuallyEq hev.symm
  have hS2 : Summable (fun j ↦ kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
      deriv (deriv (eigenAlpha η β j)) x) :=
    Summable.of_norm_bounded ((summable_pow_mul_exp_neg_kimuraEigenval η β 6 hδ).mul_left _)
      fun j ↦ hb_alpha 4 Cα2 hCα2.le j _ (h2_bound j x hx)
  have hM1 : HasDerivAt (kimuraSelectionDrift η β) (deriv (kimuraSelectionDrift η β) x) x :=
    ((contDiff_kimuraSelectionDrift η β (n := (1 : ℕ))).differentiable one_ne_zero x).hasDerivAt
  have ha2 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub
      (((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one _))).congr_deriv (by ring)
  set A₀ := -2 - deriv (kimuraSelectionDrift η β) x
  set A₁ := 2 * (1 - 2 * x) - kimuraSelectionDrift η β x
  set A₂ := kimuraDiffCoeff x
  have hfwd_expand : ∀ (g : ℝ → ℝ), ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) →
      kimuraForwardOp (kimuraSelectionDrift η β) g x =
        -(A₀ * g x + A₁ * deriv g x + A₂ * deriv (deriv g) x) := fun g hg ↦ by
    have hg_at := hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)
    have hg1 := (hg_at.differentiableAt (by decide)).hasDerivAt
    have hg1_cd : ContDiffAt ℝ 1 (deriv g) x := by
      simpa using hg_at.derivWithin (m := 1) (by simp)
    have hg2 := (hg1_cd.differentiableAt one_ne_zero).hasDerivAt
    have hag1 : ∀ᶠ y in 𝓝 x,
        deriv (fun z ↦ kimuraDiffCoeff z * g z) y =
          (1 - 2 * y) * g y + kimuraDiffCoeff y * deriv g y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact ((hasDerivAt_kimuraDiffCoeff y).fun_mul
        ((hg.contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt (by decide)).hasDerivAt).deriv
    have h12 : HasDerivAt (fun y ↦ (1 - 2 * y) * g y + kimuraDiffCoeff y * deriv g y)
        ((-2 * g x + (1 - 2 * x) * deriv g x) +
          ((1 - 2 * x) * deriv g x + kimuraDiffCoeff x * deriv (deriv g) x)) x :=
      (ha2.fun_mul hg1).fun_add ((hasDerivAt_kimuraDiffCoeff x).fun_mul hg2)
    rw [kimuraForwardOp_apply, Filter.EventuallyEq.deriv_eq hag1, h12.deriv,
      (hM1.fun_mul hg1).deriv]
    dsimp only [A₀, A₁, A₂]; ring
  have hρ_cd : ContDiffOn ℝ ∞ (kimuraInteriorDensity η β f₀ t) (Icc (0 : ℝ) 1) :=
    (contDiffOn_kimuraInteriorDensity η β f₀).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨ht, hy⟩)
  have hsum_eq : deriv (fun s ↦ kimuraInteriorDensity η β f₀ s x) t =
      (A₀ * kimuraInteriorDensity η β f₀ t x +
        A₁ * deriv (kimuraInteriorDensity η β f₀ t) x +
        A₂ * deriv (deriv (kimuraInteriorDensity η β f₀ t)) x) := by
    rw [hdt.deriv, kimuraInteriorDensity_def, (hdx1 x hx).deriv, hdx2.deriv,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((hS0 x hx).mul_left A₀).tsum_add (hS1.mul_left A₁),
      ← (((hS0 x hx).mul_left A₀).add (hS1.mul_left A₁)).tsum_add (hS2.mul_left A₂)]
    congr 1; ext j
    have heig := kimuraForwardOp_eigenAlpha η β j hx
    rw [hfwd_expand _ (contDiffOn_eigenAlpha η β j)] at heig
    linear_combination kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) * heig
  rw [hfwd_expand _ hρ_cd, hsum_eq]
  ring

/-- Uniform exponential decay of `kimuraInteriorDensity η β f₀ t x` at rate $\lambda_0 > 0$
for $t \ge 1$ and $x \in [0, 1]$. -/
theorem exists_abs_kimuraInteriorDensity_le_exp (η β : ℝ) (f₀ : Measure ℝ) [IsFiniteMeasure f₀] :
    ∃ C₀ ≥ 0, ∀ {t x : ℝ}, 1 ≤ t → x ∈ Icc (0 : ℝ) 1 →
      |kimuraInteriorDensity η β f₀ t x| ≤ C₀ * Real.exp (-kimuraEigenval η β 0 * t) := by
  obtain ⟨Cm, hCm, hcoeff⟩ := exists_abs_kimuraModeCoeff_le η β
  obtain ⟨Cα, hCα, hα0⟩ := exists_iteratedDerivWithin_eigenAlpha_bound η β 0
  have hsum1 := summable_pow_mul_exp_neg_kimuraEigenval η β 4 zero_lt_one
  set S := ∑' j, (1 + kimuraEigenval η β j) ^ 4 * Real.exp (-kimuraEigenval η β j * 1)
  have hS_nn : 0 ≤ S := tsum_nonneg fun j ↦
    mul_nonneg (pow_nonneg (by linarith [kimuraEigenval_pos η β j]) 4) (Real.exp_pos _).le
  set K := Cm * (f₀ (Ioo (0 : ℝ) 1)).toReal * Cα * Real.exp (kimuraEigenval η β 0)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K * S, mul_nonneg hK_nn hS_nn, fun {t x} ht1 hx ↦ ?_⟩
  let u : ℕ → ℝ := fun j ↦ (K * Real.exp (-kimuraEigenval η β 0 * t)) *
    ((1 + kimuraEigenval η β j) ^ 4 * Real.exp (-kimuraEigenval η β j * 1))
  have hu_sum : Summable u := hsum1.mul_left _
  have hterm : ∀ j, ‖kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
      eigenAlpha η β j x‖ ≤ u j := fun j ↦ by
    have hlam0 : kimuraEigenval η β 0 ≤ kimuraEigenval η β j :=
      monotone_kimuraEigenval η β (Nat.zero_le j)
    have hexp_le : Real.exp (-kimuraEigenval η β j * t) ≤
        Real.exp (kimuraEigenval η β 0) * Real.exp (-kimuraEigenval η β 0 * t) *
          Real.exp (-kimuraEigenval η β j * 1) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hαx := hα0 j x hx; simp only [iteratedDerivWithin_zero, zero_add] at hαx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |kimuraModeCoeff η β f₀ j| * Real.exp (-kimuraEigenval η β j * t) * |eigenAlpha η β j x|
        ≤ (Cm * (1 + kimuraEigenval η β j) ^ 2 * (f₀ (Ioo (0 : ℝ) 1)).toReal) *
            (Real.exp (kimuraEigenval η β 0) * Real.exp (-kimuraEigenval η β 0 * t) *
              Real.exp (-kimuraEigenval η β j * 1)) *
            (Cα * (1 + kimuraEigenval η β j) ^ 2) :=
          mul_le_mul (mul_le_mul (hcoeff f₀ j) hexp_le (Real.exp_pos _).le (by positivity))
            hαx (abs_nonneg _) (by positivity)
      _ = u j := by dsimp [u, K]; ring
  have hsn : Summable (fun j ↦ ‖kimuraModeCoeff η β f₀ j *
      Real.exp (-kimuraEigenval η β j * t) * eigenAlpha η β j x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hu_sum
  rw [kimuraInteriorDensity_def, ← Real.norm_eq_abs]
  calc ‖∑' j, kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
        eigenAlpha η β j x‖
      ≤ ∑' j, ‖kimuraModeCoeff η β f₀ j * Real.exp (-kimuraEigenval η β j * t) *
          eigenAlpha η β j x‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j, u j := Summable.tsum_le_tsum hterm hsn hu_sum
    _ = K * S * Real.exp (-kimuraEigenval η β 0 * t) := by
        dsimp [u, S]; rw [tsum_mul_left]; ring

/-! ### Harmonicity of $1$ and $\theta$, and boundary-aware spatial Green identity -/

/-- Vanishing of `kimuraBackwardOpWithin η β` on constant functions on $[0, 1]$. -/
theorem kimuraBackwardOpWithin_const (η β c x : ℝ) :
    kimuraBackwardOpWithin η β (fun _ ↦ c) x = 0 := by
  have hd1 : derivWithin (fun _ : ℝ ↦ c) (Icc (0 : ℝ) 1) = fun _ ↦ 0 :=
    derivWithin_const (Icc (0 : ℝ) 1) c
  have hd2 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) = fun _ ↦ 0 :=
    derivWithin_const (Icc (0 : ℝ) 1) (0 : ℝ)
  simp [kimuraBackwardOpWithin_def, hd1, hd2]

/-- Harmonicity $\mathcal{K}^* \theta = 0$ of `kimuraFixationProb η β` on $[0, 1]$. -/
theorem kimuraBackwardOpWithin_kimuraFixationProb (η β : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    kimuraBackwardOpWithin η β (kimuraFixationProb η β) x = 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [kimuraBackwardOpWithin_def]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [kimuraBackwardOpWithin_def]
  rw [kimuraBackwardOpWithin_eq_on_Ioo η β _ ⟨hx0, hx1⟩]
  exact kimuraBackwardOp_kimuraFixationProb η β x

private lemma contDiffOn_derivWithin_Icc {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (derivWithin g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)

private lemma hasDerivAt_Ioo_of_contDiffOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt g (deriv g x) x :=
  ((hg.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).hasDerivAt

/-- Spatial integration by parts on $[0, 1]$ linking `kimuraBackwardOpWithin η β` and
`kimuraForwardOp (kimuraSelectionDrift η β)` with boundary flux
$\rho(0) f(0) + \rho(1) f(1)$. -/
theorem integral_kimuraBackwardOpWithin_mul_eq (η β : ℝ) {f ρ : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (hρ : ContDiffOn ℝ ∞ ρ (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, kimuraBackwardOpWithin η β f x * ρ x =
      -(∫ x in (0 : ℝ)..1, f x * kimuraForwardOp (kimuraSelectionDrift η β) ρ x) +
        ρ 0 * f 0 + ρ 1 * f 1 := by
  let f' := derivWithin f (Icc (0 : ℝ) 1)
  let aρ' := derivWithin (fun y ↦ kimuraDiffCoeff y * ρ y) (Icc (0 : ℝ) 1)
  let G : ℝ → ℝ := fun x ↦
    kimuraDiffCoeff x * ρ x * f' x - aρ' x * f x + kimuraSelectionDrift η β x * ρ x * f x
  have ha_cd : ContDiffOn ℝ ∞ kimuraDiffCoeff (Icc (0 : ℝ) 1) :=
    contDiff_kimuraDiffCoeff.contDiffOn
  have hM_cd : ContDiffOn ℝ ∞ (kimuraSelectionDrift η β) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraSelectionDrift η β).contDiffOn
  have hf'_cd : ContDiffOn ℝ ∞ f' (Icc (0 : ℝ) 1) := contDiffOn_derivWithin_Icc hf
  have haρ_cd : ContDiffOn ℝ ∞ (fun y ↦ kimuraDiffCoeff y * ρ y) (Icc (0 : ℝ) 1) := ha_cd.mul hρ
  have haρ'_cd : ContDiffOn ℝ ∞ aρ' (Icc (0 : ℝ) 1) := contDiffOn_derivWithin_Icc haρ_cd
  have hMρ_cd : ContDiffOn ℝ ∞ (fun y ↦ kimuraSelectionDrift η β y * ρ y) (Icc (0 : ℝ) 1) :=
    hM_cd.mul hρ
  have hG_cd : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1) :=
    ((haρ_cd.mul hf'_cd).sub (haρ'_cd.mul hf)).add (hMρ_cd.mul hf)
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G
        (kimuraBackwardOpWithin η β f x * ρ x +
          f x * kimuraForwardOp (kimuraSelectionDrift η β) ρ x) x := by
    intro x hx
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hderiv_ev : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) →
        HasDerivAt (derivWithin g (Icc (0 : ℝ) 1)) (deriv (deriv g) x) x := by
      intro g hg
      have hev : derivWithin g (Icc (0 : ℝ) 1) =ᶠ[𝓝 x] deriv g :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo 0 1, hIoo, fun _ hy ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)⟩
      have hd := hasDerivAt_Ioo_of_contDiffOn (contDiffOn_derivWithin_Icc hg) hx
      rwa [hev.deriv_eq] at hd
    have haρx := hasDerivAt_Ioo_of_contDiffOn haρ_cd hx
    have haρ'x := hderiv_ev haρ_cd
    have hf'x := hderiv_ev hf
    have hfx := hasDerivAt_Ioo_of_contDiffOn hf hx
    have hMρx := hasDerivAt_Ioo_of_contDiffOn hMρ_cd hx
    have hdG := ((haρx.fun_mul hf'x).fun_sub (haρ'x.fun_mul hfx)).fun_add (hMρx.fun_mul hfx)
    rw [kimuraBackwardOpWithin_eq_on_Ioo η β f hx, kimuraBackwardOp_apply, kimuraForwardOp_apply]
    refine hdG.congr_deriv ?_
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    ring
  let fwdWithin : ℝ → ℝ := fun x ↦
    -(derivWithin aρ' (Icc (0 : ℝ) 1) x) +
      derivWithin (fun y ↦ kimuraSelectionDrift η β y * ρ y) (Icc (0 : ℝ) 1) x
  have hfwd_eq : EqOn (kimuraForwardOp (kimuraSelectionDrift η β) ρ) fwdWithin (Ioo (0 : ℝ) 1) := by
    intro x hx
    have h1' : deriv (fun y ↦ kimuraDiffCoeff y * ρ y) =ᶠ[𝓝 x] aρ' :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2, fun _ hy ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm⟩
    rw [kimuraForwardOp_apply, h1'.deriv_eq]
    dsimp only [fwdWithin]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hback_cont : ContinuousOn (fun x ↦ kimuraBackwardOpWithin η β f x * ρ x) (Icc (0 : ℝ) 1) :=
    (((ha_cd.mul (contDiffOn_derivWithin_Icc hf'_cd)).add (hM_cd.mul hf'_cd)).continuousOn).mul
      hρ.continuousOn
  have hfwd_cont : ContinuousOn (fun x ↦ f x * fwdWithin x) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.mul (((contDiffOn_derivWithin_Icc haρ'_cd).neg.add
      (contDiffOn_derivWithin_Icc hMρ_cd)).continuousOn)
  have hftc : ∫ x in (0 : ℝ)..1, (kimuraBackwardOpWithin η β f x * ρ x + f x * fwdWithin x) =
      G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cd.continuousOn
      (fun x hx ↦ by rw [← hfwd_eq hx]; exact hG_deriv x hx)
      ((hback_cont.add hfwd_cont).intervalIntegrable_of_Icc zero_le_one)
  have hadd_int : ∫ x in (0 : ℝ)..1, (kimuraBackwardOpWithin η β f x * ρ x + f x * fwdWithin x) =
      (∫ x in (0 : ℝ)..1, kimuraBackwardOpWithin η β f x * ρ x) +
        ∫ x in (0 : ℝ)..1, f x * fwdWithin x :=
    intervalIntegral.integral_add (hback_cont.intervalIntegrable_of_Icc zero_le_one)
      (hfwd_cont.intervalIntegrable_of_Icc zero_le_one)
  have hcongr_fwd : ∫ x in (0 : ℝ)..1, f x * fwdWithin x =
      ∫ x in (0 : ℝ)..1, f x * kimuraForwardOp (kimuraSelectionDrift η β) ρ x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hfwd_eq hx]
  have haρ'_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      aρ' x = (1 - 2 * x) * ρ x + kimuraDiffCoeff x * derivWithin ρ (Icc (0 : ℝ) 1) x :=
    fun x hx ↦ (((hasDerivAt_kimuraDiffCoeff x).hasDerivWithinAt).fun_mul
      ((hρ.differentiableOn (by simp) x hx).hasDerivWithinAt)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hG0 : G 0 = -(ρ 0 * f 0) := by
    have h0 : aρ' 0 = ρ 0 := by
      rw [haρ'_eq 0 (left_mem_Icc.2 zero_le_one)]; simp
    simp only [G, kimuraDiffCoeff_zero, kimuraSelectionDrift_zero_left, zero_mul, h0]; ring
  have hG1 : G 1 = ρ 1 * f 1 := by
    have h1 : aρ' 1 = -ρ 1 := by
      rw [haρ'_eq 1 (right_mem_Icc.2 zero_le_one)]; simp; ring
    simp only [G, kimuraDiffCoeff_one, kimuraSelectionDrift_zero_right, zero_mul, h1]; ring
  linarith [hftc, hadd_int, hcongr_fwd, hG0, hG1]

end KimuraDrift
