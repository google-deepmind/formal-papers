module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Locally Absolutely Continuous Derivative Commutation and Weighted One-Dimensional Mollification

This module develops local absolute continuity on open subsets $U \subseteq \mathbb{R}$,
integration-by-parts derivative commutation $(\varphi * u)' = \varphi * u'$ for locally absolutely
continuous functions, and weighted $L^r(\omega\,\mathrm{d}x)$ convergence of one-dimensional smooth
bump mollifications for both bounded and $L^r$ Banach-space-valued profiles and for weighted
derivatives.

## Main declarations

- `MeasureTheory.LocallyAbsolutelyContinuousOn`,
  `MeasureTheory.locallyAbsolutelyContinuousOn_iff`,
  `MeasureTheory.LocallyAbsolutelyContinuousOn.of_tsupport_subset`,
  `MeasureTheory.LocallyAbsolutelyContinuousOn.locallyIntegrable_deriv`: local absolute continuity
  on open subsets $U \subseteq \mathbb{R}$, zero-extension upgrade from $\mathrm{tsupp}(u) \subseteq
  U$ to $\mathbb{R}$, and $u' \in L^1_{\mathrm{loc}}(\mathbb{R})$.
- `MeasureTheory.hasDerivAt_convolution_of_locallyAbsolutelyContinuous`,
  `MeasureTheory.deriv_convolution_of_locallyAbsolutelyContinuous`: integration-by-parts derivative
  commutation $(\varphi * u)'(x) = (\varphi * u')(x)$ for every $\varphi \in C_c^1(\mathbb{R})$.
- `MeasureTheory.rescaledBump1D`, `MeasureTheory.intervalMollify`,
  `MeasureTheory.hasDerivAt_intervalMollify_of_locallyAbsolutelyContinuousOn`,
  `MeasureTheory.deriv_intervalMollify_of_locallyAbsolutelyContinuousOn`: rescaled one-dimensional
  kernel $\eta_\varepsilon(x) = \varepsilon^{-1}\eta(x/\varepsilon)$, mollification $u_\varepsilon =
  \eta_\varepsilon * u$, and $(u_\varepsilon)' = (u')_\varepsilon$.
- `MeasureTheory.tendsto_setIntegral_norm_rpow_intervalMollify_sub_of_memLp_top`,
  `MeasureTheory.tendsto_setIntegral_norm_rpow_intervalMollify_sub_of_memLp`,
  `MeasureTheory.memLp_deriv_of_locallyAbsolutelyContinuousOn_of_integrableOn_mul_weight`,
  `MeasureTheory.tendsto_setIntegral_abs_rpow_deriv_intervalMollify_sub`: weighted
  $L^r(\omega\,\mathrm{d}x)$ convergence $\lim_{\varepsilon \to 0^+} \int_S \|v_\varepsilon - v\|^r
  \omega = 0$ in both $L^\infty$ and $L^r$ regimes and weighted derivative convergence
  $\lim_{\varepsilon \to 0^+} \int_S |(u_\varepsilon)' - u'|^r \omega = 0$.
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter Topology ContinuousLinearMap Metric Function
open scoped ENNReal NNReal Convolution

/-! ### 1. Local absolute continuity on open subsets of `ℝ` -/

section LocalAbsoluteContinuity

/-- A function $u \colon \mathbb{R} \to E$ is locally absolutely continuous on $U \subseteq
\mathbb{R}$ if it is absolutely continuous on every compact interval $[a, b] \subseteq U$ with
$a \le b$. -/
def LocallyAbsolutelyContinuousOn {E : Type*} [PseudoMetricSpace E] (u : ℝ → E) (U : Set ℝ) :
    Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval u a b

/-- Definitional characterization of `MeasureTheory.LocallyAbsolutelyContinuousOn`. -/
@[simp, grind =]
theorem locallyAbsolutelyContinuousOn_iff {E : Type*} [PseudoMetricSpace E] {u : ℝ → E}
    {U : Set ℝ} :
    LocallyAbsolutelyContinuousOn u U ↔
      ∀ ⦃a b : ℝ⦄, a ≤ b → Icc a b ⊆ U → AbsolutelyContinuousOnInterval u a b :=
  Iff.rfl

/-- Antitonicity of `LocallyAbsolutelyContinuousOn` in the domain $U$. -/
theorem LocallyAbsolutelyContinuousOn.mono {E : Type*} [PseudoMetricSpace E] {u : ℝ → E}
    {U V : Set ℝ} (hu : LocallyAbsolutelyContinuousOn u U) (hVU : V ⊆ U) :
    LocallyAbsolutelyContinuousOn u V :=
  fun _ _ hab hsub ↦ hu hab (hsub.trans hVU)

/-- Every globally Lipschitz map on $\mathbb{R}$ is locally absolutely continuous on every
$U \subseteq \mathbb{R}$. -/
theorem _root_.LipschitzWith.locallyAbsolutelyContinuousOn {E : Type*} [PseudoMetricSpace E]
    {K : ℝ≥0} {u : ℝ → E} (hu : LipschitzWith K u) (U : Set ℝ) :
    LocallyAbsolutelyContinuousOn u U :=
  fun _ _ _ _ ↦ hu.lipschitzOnWith.absolutelyContinuousOnInterval

/-- On `univ`, `LocallyAbsolutelyContinuousOn u univ` gives `AbsolutelyContinuousOnInterval u a b`
for all $a, b \in \mathbb{R}$. -/
theorem LocallyAbsolutelyContinuousOn.absolutelyContinuousOnInterval {E : Type*}
    [PseudoMetricSpace E] {u : ℝ → E} (hu : LocallyAbsolutelyContinuousOn u univ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval u a b := by
  rcases le_total a b with hab | hba
  · exact hu hab (subset_univ _)
  · exact (hu hba (subset_univ _)).symm

/-- Continuity of $u$ on an open set $U$ when $u$ is locally absolutely continuous on $U$. -/
theorem LocallyAbsolutelyContinuousOn.continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {u : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hu : LocallyAbsolutelyContinuousOn u U) :
    ContinuousOn u U := by
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  have hle : x - r / 2 ≤ x + r / 2 := by linarith
  have hsub : Icc (x - r / 2) (x + r / 2) ⊆ U := fun y hy ↦ hr_sub (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hcont : ContinuousOn u (Icc (x - r / 2) (x + r / 2)) := by
    simpa [uIcc_of_le hle] using (hu hle hsub).continuousOn
  exact ((hcont x ⟨by linarith, by linarith⟩).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- Upgrading local absolute continuity from an open set $U \subseteq \mathbb{R}$ containing
$\mathrm{tsupp}(u)$ to all of $\mathbb{R}$. -/
theorem LocallyAbsolutelyContinuousOn.of_tsupport_subset {E : Type*} [SeminormedAddCommGroup E]
    {u : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hu : LocallyAbsolutelyContinuousOn u U)
    (hsupp : tsupport u ⊆ U) :
    LocallyAbsolutelyContinuousOn u univ := by
  intro a b hab _
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact AbsolutelyContinuousOnInterval.refl u a
  · let cov : Bool → Set ℝ := fun i ↦ cond i U (tsupport u)ᶜ
    have hcov_open : ∀ i : Bool, IsOpen (cov i) := fun i ↦ by
      cases i
      · exact (isClosed_tsupport u).isOpen_compl
      · exact hU
    have hcov_univ : Icc a b ⊆ ⋃ i : Bool, cov i := fun x _ ↦ by
      by_cases hx : x ∈ tsupport u
      · exact mem_iUnion.mpr ⟨true, hsupp hx⟩
      · exact mem_iUnion.mpr ⟨false, hx⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_univ
    obtain ⟨N, hN_lt⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      by_contra! hN0
      have h0 : N = 0 := Nat.le_zero.mp hN0
      simp only [h0, Nat.cast_zero] at hN_lt
      linarith [div_pos (sub_pos.mpr hab_lt) hδ_pos]
    let s : Fin (N + 1) → ℝ := fun j ↦ a + (j : ℝ) / (N : ℝ) * (b - a)
    have hs0 : s 0 = a := by simp [s]
    have hsN : s (Fin.last N) = b := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      simp [s, div_self hN_ne]
    have hcells : ∀ i : Fin N, AbsolutelyContinuousOnInterval u (s i.castSucc) (s i.succ) := by
      intro i
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hstep : s i.succ - s i.castSucc = (b - a) / (N : ℝ) := by
        dsimp only [s, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      have hle_i : s i.castSucc ≤ s i.succ := by
        linarith [div_pos (sub_pos.mpr hab_lt) hN_posR]
      have hlen_lt : s i.succ - s i.castSucc < δ := by
        rw [hstep, div_lt_iff₀ hN_posR, mul_comm]
        exact (div_lt_iff₀ hδ_pos).mp hN_lt
      let mid : ℝ := (s i.castSucc + s i.succ) / 2
      have hmid_mem : mid ∈ Icc a b := by
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi1 : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast i.isLt
        have hc_ge : a ≤ s i.castSucc := by
          dsimp only [s, Fin.val_castSucc]
          linarith [mul_nonneg (div_nonneg hi0 hN_posR.le) (sub_nonneg.mpr hab)]
        have hs_le : s i.succ ≤ b := by
          dsimp only [s, Fin.val_succ]; push_cast
          have hdiv1 : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr hi1
          nlinarith [sub_nonneg.mpr hab]
        dsimp only [mid]; constructor <;> linarith
      have hcell_sub_ball : Icc (s i.castSucc) (s i.succ) ⊆ ball mid δ := fun y hy ↦ by
        rw [mem_ball, Real.dist_eq, abs_lt]
        dsimp only [mid]; constructor <;> linarith [hy.1, hy.2]
      obtain ⟨idx, hball_sub⟩ := hleb mid hmid_mem
      cases idx
      · have hzero : EqOn u 0 (Icc (s i.castSucc) (s i.succ)) := fun y hy ↦
          image_eq_zero_of_notMem_tsupport (hball_sub (hcell_sub_ball hy))
        exact (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
          (by rw [uIcc_of_le hle_i]; exact hzero.symm)
      · exact hu hle_i (hcell_sub_ball.trans hball_sub)
    simpa only [hs0, hsN] using AbsolutelyContinuousOnInterval.of_subdivision hcells

/-- Every globally locally absolutely continuous function is continuous and hence locally
integrable on $\mathbb{R}$. -/
theorem LocallyAbsolutelyContinuousOn.locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} (hu : LocallyAbsolutelyContinuousOn u univ) :
    LocallyIntegrable u volume :=
  (continuousOn_univ.mp (hu.continuousOn isOpen_univ)).locallyIntegrable

/-- Every globally locally absolutely continuous real-valued function has a locally integrable
classical derivative $u' \in L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem LocallyAbsolutelyContinuousOn.locallyIntegrable_deriv {u : ℝ → ℝ}
    (hu : LocallyAbsolutelyContinuousOn u univ) :
    LocallyIntegrable (deriv u) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hsub : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hxR := hR_sub hx
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hxR
    have hRM : R ≤ M := (le_max_left R 0).trans (by dsimp [M]; linarith)
    exact ⟨by linarith [hxR.1], by linarith [hxR.2]⟩
  have hint_Icc : IntegrableOn (deriv u) (Icc (-M) M) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -M ≤ M)).mp
      (hu.absolutelyContinuousOnInterval (-M) M).intervalIntegrable_deriv
  exact hint_Icc.mono_set hsub

/-- Positive witness: $x \mapsto |x|$ is locally absolutely continuous on $\mathbb{R}$ while not
differentiable at $0$. -/
theorem locallyAbsolutelyContinuousOn_abs :
    LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ |x|) univ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub x y
  exact ⟨hlip.locallyAbsolutelyContinuousOn univ, by simpa using not_differentiableAt_abs_zero⟩

/-- Negative witness: the Heaviside jump indicator $\mathbf{1}_{[0, \infty)}$ is not locally
absolutely continuous on $\mathbb{R}$. -/
theorem not_locallyAbsolutelyContinuousOn_indicator_Ici_zero :
    ¬ LocallyAbsolutelyContinuousOn ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) univ := by
  intro hu
  have hcont : Continuous ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) :=
    continuousOn_univ.mp (hu.continuousOn isOpen_univ)
  let g : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hlim : Tendsto g (𝓝[<] 0) (𝓝 (g 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : g 0 = 1 := indicator_of_mem (mem_Ici.mpr le_rfl) _
  rw [h0] at hlim
  have hev : g =ᶠ[𝓝[<] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    exact indicator_of_notMem (fun h : 0 ≤ x ↦ hx.not_ge h) _
  have h10 : (0 : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
  norm_num at h10

end LocalAbsoluteContinuity

/-! ### 2. Integration-by-parts derivative commutation for convolutions -/

section DerivativeCommutation

/-- Integration-by-parts derivative commutation: if $u \colon \mathbb{R} \to \mathbb{R}$ is
locally absolutely continuous on $\mathbb{R}$, then for every $\varphi \in C_c^1(\mathbb{R})$ and
$x \in \mathbb{R}$, $\varphi * u$ has derivative $(\varphi * u')(x)$ at $x$. -/
theorem hasDerivAt_convolution_of_locallyAbsolutelyContinuous {φ u : ℝ → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_c1 : ContDiff ℝ 1 φ)
    (hu : LocallyAbsolutelyContinuousOn u univ) (x : ℝ) :
    HasDerivAt (φ ⋆[lsmul ℝ ℝ, volume] u) ((φ ⋆[lsmul ℝ ℝ, volume] deriv u) x) x := by
  have hu_loc : LocallyIntegrable u volume := hu.locallyIntegrable
  have hderiv_left : HasDerivAt (φ ⋆[lsmul ℝ ℝ, volume] u)
      ((deriv φ ⋆[lsmul ℝ ℝ, volume] u) x) x :=
    hφ_cs.hasDerivAt_convolution_left (lsmul ℝ ℝ) hφ_c1 hu_loc x
  suffices heq : (deriv φ ⋆[lsmul ℝ ℝ, volume] u) x = (φ ⋆[lsmul ℝ ℝ, volume] deriv u) x by
    rwa [heq] at hderiv_left
  obtain ⟨R, hR_sub⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + |x| + 1
  have hM_pos : 0 < M := by positivity
  have hle_M : -M ≤ M := by linarith
  have hφ_out : ∀ z : ℝ, z ∉ Ioo (-M) M → φ (x - z) = 0 ∧ deriv φ (x - z) = 0 := by
    intro z hz
    have hxz_gt : R < |x - z| := by
      have hRM : R ≤ max R 0 := le_max_left R 0
      by_contra! hle
      rw [abs_le] at hle
      have hx_abs := le_abs_self x
      have hnx_abs := neg_le_abs x
      exact hz ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
    have hnot_tsupp : x - z ∉ tsupport φ := fun hmem ↦ by
      have hc := hR_sub hmem
      rw [mem_closedBall, Real.dist_eq, sub_zero] at hc
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hnot_tsupp,
      deriv_of_notMem_tsupport hnot_tsupp⟩
  let ψ : ℝ → ℝ := fun z ↦ φ (x - z)
  have hψ_c1 : ContDiff ℝ 1 ψ := hφ_c1.comp (contDiff_const.sub contDiff_id)
  have hψ_deriv : ∀ z : ℝ, deriv ψ z = -deriv φ (x - z) := fun z ↦ by
    have hd := ((hφ_c1.differentiable one_ne_zero (x - z)).hasDerivAt.comp z
      ((hasDerivAt_const z x).sub (hasDerivAt_id z)))
    simpa [ψ, Function.comp_def] using hd.deriv
  have hψ_ac : AbsolutelyContinuousOnInterval ψ (-M) M :=
    hψ_c1.contDiffOn.absolutelyContinuousOnInterval
  have hu_ac : AbsolutelyContinuousOnInterval u (-M) M :=
    hu.absolutelyContinuousOnInterval (-M) M
  have hibp := hψ_ac.integral_mul_deriv_eq_deriv_mul hu_ac
  have hψ_negM : ψ (-M) = 0 := (hφ_out (-M) (fun h ↦ lt_irrefl _ h.1)).1
  have hψ_posM : ψ M = 0 := (hφ_out M (fun h ↦ lt_irrefl _ h.2)).1
  rw [hψ_negM, hψ_posM, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hlhs : (φ ⋆[lsmul ℝ ℝ, volume] deriv u) x = ∫ z in (-M)..M, ψ z * deriv u z := by
    rw [convolution_eq_swap, intervalIntegral.integral_of_le hle_M,
      integral_Ioc_eq_integral_Ioo]
    have hswap : (∫ t : ℝ, (lsmul ℝ ℝ) (φ (x - t)) (deriv u t)) =
        ∫ z : ℝ, ψ z * deriv u z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [ψ])
    rw [hswap]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [ψ, (hφ_out z hz).1]).symm
  have hrhs : (deriv φ ⋆[lsmul ℝ ℝ, volume] u) x = -∫ z in (-M)..M, deriv ψ z * u z := by
    rw [convolution_eq_swap, intervalIntegral.integral_of_le hle_M,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ z in Ioo (-M) M, deriv ψ z * u z =
        -∫ z in Ioo (-M) M, deriv φ (x - z) * u z := by
      simp_rw [hψ_deriv, neg_mul, integral_neg]
    rw [hcongr, neg_neg]
    have hswap : (∫ t : ℝ, (lsmul ℝ ℝ) (deriv φ (x - t)) (u t)) =
        ∫ z : ℝ, deriv φ (x - z) * u z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp)
    rw [hswap]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [(hφ_out z hz).2]).symm
  linarith [hibp, hlhs, hrhs]

/-- Pointwise derivative identity $(\varphi * u)'(x) = (\varphi * u')(x)$ for locally absolutely
continuous $u \colon \mathbb{R} \to \mathbb{R}$ and $\varphi \in C_c^1(\mathbb{R})$. -/
theorem deriv_convolution_of_locallyAbsolutelyContinuous {φ u : ℝ → ℝ}
    (hφ_cs : HasCompactSupport φ) (hφ_c1 : ContDiff ℝ 1 φ)
    (hu : LocallyAbsolutelyContinuousOn u univ) (x : ℝ) :
    deriv (φ ⋆[lsmul ℝ ℝ, volume] u) x = (φ ⋆[lsmul ℝ ℝ, volume] deriv u) x :=
  (hasDerivAt_convolution_of_locallyAbsolutelyContinuous hφ_cs hφ_c1 hu x).deriv

end DerivativeCommutation

/-! ### 3. One-dimensional rescaled smooth bump mollifiers -/

section IntervalMollifier

/-- One-dimensional rescaled mollifier kernel $\eta_\varepsilon(x) = \varepsilon^{-1}
\eta(x / \varepsilon)$. -/
def rescaledBump1D (η : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε⁻¹ * η (x / ε)

/-- Definitional formula for `MeasureTheory.rescaledBump1D`. -/
theorem rescaledBump1D_def (η : ℝ → ℝ) (ε : ℝ) :
    rescaledBump1D η ε = fun x ↦ ε⁻¹ * η (x / ε) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.rescaledBump1D`. -/
@[simp, grind =]
theorem rescaledBump1D_apply (η : ℝ → ℝ) (ε x : ℝ) :
    rescaledBump1D η ε x = ε⁻¹ * η (x / ε) := by
  rfl

/-- One-dimensional convolution mollification $u_\varepsilon = \eta_\varepsilon * u$ on a normed
space $E$. -/
def intervalMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → ℝ) (ε : ℝ) (u : ℝ → E) : ℝ → E :=
  rescaledBump1D η ε ⋆[lsmul ℝ ℝ, volume] u

/-- Definitional formula for `MeasureTheory.intervalMollify`. -/
theorem intervalMollify_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → ℝ) (ε : ℝ) (u : ℝ → E) :
    intervalMollify η ε u = rescaledBump1D η ε ⋆[lsmul ℝ ℝ, volume] u := by
  rfl

/-- Pointwise integral evaluation of `MeasureTheory.intervalMollify`. -/
@[simp, grind =]
theorem intervalMollify_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → ℝ) (ε : ℝ) (u : ℝ → E) (x : ℝ) :
    intervalMollify η ε u x = ∫ y : ℝ, rescaledBump1D η ε y • u (x - y) := by
  rw [intervalMollify_def, convolution_lsmul]

/-- At unit scale $\varepsilon = 1$, `rescaledBump1D η 1 = η`. -/
@[simp]
theorem rescaledBump1D_one (η : ℝ → ℝ) : rescaledBump1D η 1 = η := by
  ext x; simp [rescaledBump1D_apply]

/-- Nonnegativity of `rescaledBump1D` for $\varepsilon \ge 0$ and $\eta \ge 0$. -/
theorem rescaledBump1D_nonneg {η : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hη : ∀ x, 0 ≤ η x) (x : ℝ) :
    0 ≤ rescaledBump1D η ε x :=
  mul_nonneg (inv_nonneg.mpr hε) (hη (x / ε))

/-- Vanishing of `rescaledBump1D` outside $[-\varepsilon, \varepsilon]$ when $\eta$ vanishes
outside $[-1, 1]$ and $\varepsilon > 0$. -/
theorem rescaledBump1D_eq_zero_of_lt_abs {η : ℝ → ℝ} {ε x : ℝ} (hε : 0 < ε)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hx : ε < |x|) :
    rescaledBump1D η ε x = 0 := by
  rw [rescaledBump1D_apply, hη_supp (x / ε) (by
    rw [abs_div, abs_of_pos hε, one_lt_div hε]; exact hx), mul_zero]

/-- Compact support of `rescaledBump1D` inside $[-\varepsilon, \varepsilon]$ for $\varepsilon > 0$
when $\eta$ vanishes outside $[-1, 1]$. -/
theorem hasCompactSupport_rescaledBump1D {η : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) :
    HasCompactSupport (rescaledBump1D η ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
  intro x hx
  by_contra hx_not
  have habs : ε < |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx_not
    rw [lt_abs]
    rcases hx_not with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl h2
  exact hx (rescaledBump1D_eq_zero_of_lt_abs hε hη_supp habs)

private lemma hasCompactSupport_of_one_lt_abs {η : ℝ → ℝ} (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) :
    HasCompactSupport η :=
  rescaledBump1D_one η ▸ hasCompactSupport_rescaledBump1D zero_lt_one hη_supp

/-- Smoothness preservation of `rescaledBump1D` for any $n \in \mathbb{N}_\infty$. -/
theorem contDiff_rescaledBump1D {n : ℕ∞} {η : ℝ → ℝ} (ε : ℝ) (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (rescaledBump1D η ε) := by
  rw [rescaledBump1D_def]
  exact contDiff_const.mul (hη.comp (contDiff_id.div_const ε))

/-- Integrability of `rescaledBump1D` when $\varepsilon > 0$ and $\eta \in L^1(\mathbb{R})$. -/
theorem integrable_rescaledBump1D {η : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hη : Integrable η volume) :
    Integrable (rescaledBump1D η ε) volume := by
  have heq : rescaledBump1D η ε = fun x ↦ ε⁻¹ * η (ε⁻¹ • x) := by
    ext x; simp [rescaledBump1D_apply, div_eq_inv_mul]
  rw [heq]
  exact (hη.comp_smul (inv_ne_zero hε.ne')).const_mul ε⁻¹

/-- Mass conservation $\int_{\mathbb{R}} \eta_\varepsilon(x)\,\mathrm{d}x = \int_{\mathbb{R}}
\eta(x)\,\mathrm{d}x$ for $\varepsilon > 0$. -/
theorem integral_rescaledBump1D {η : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, rescaledBump1D η ε x = ∫ x : ℝ, η x := by
  have heq : rescaledBump1D η ε = fun x ↦ ε⁻¹ * η (ε⁻¹ • x) := by
    ext x; simp [rescaledBump1D_apply, div_eq_inv_mul]
  rw [heq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume η ε⁻¹ (hR := inv_nonneg.mpr hε.le)]
  simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]

/-- Derivative commutation $(u_\varepsilon)'(x) = (u')_\varepsilon(x)$ for $u$ locally absolutely
continuous on an open set $U \subseteq \mathbb{R}$ containing $\mathrm{tsupp}(u)$. -/
theorem hasDerivAt_intervalMollify_of_locallyAbsolutelyContinuousOn {η u : ℝ → ℝ} {U : Set ℝ}
    {ε : ℝ} (hε : 0 < ε) (hη_c1 : ContDiff ℝ 1 η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hU : IsOpen U) (hu : LocallyAbsolutelyContinuousOn u U) (hsupp : tsupport u ⊆ U) (x : ℝ) :
    HasDerivAt (intervalMollify η ε u) (intervalMollify η ε (deriv u) x) x :=
  hasDerivAt_convolution_of_locallyAbsolutelyContinuous
    (hasCompactSupport_rescaledBump1D hε hη_supp) (contDiff_rescaledBump1D ε hη_c1)
    (hu.of_tsupport_subset hU hsupp) x

/-- Pointwise derivative commutation $(u_\varepsilon)'(x) = (u')_\varepsilon(x)$ when $u$ is
locally absolutely continuous on an open neighborhood $U$ of $\mathrm{tsupp}(u)$. -/
theorem deriv_intervalMollify_of_locallyAbsolutelyContinuousOn {η u : ℝ → ℝ} {U : Set ℝ}
    {ε : ℝ} (hε : 0 < ε) (hη_c1 : ContDiff ℝ 1 η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hU : IsOpen U) (hu : LocallyAbsolutelyContinuousOn u U) (hsupp : tsupport u ⊆ U) (x : ℝ) :
    deriv (intervalMollify η ε u) x = intervalMollify η ε (deriv u) x :=
  (hasDerivAt_intervalMollify_of_locallyAbsolutelyContinuousOn hε hη_c1 hη_supp hU hu hsupp x).deriv

end IntervalMollifier

/-! ### 4. Weighted $L^r(\omega\,\mathrm{d}x)$ convergence of one-dimensional mollification -/

section WeightedConvergence

private lemma intervalMollify_eq_zero_outside_thickened_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℝ → ℝ} {v : ℝ → E} {a b δ ε x : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ δ) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hv_supp : ∀ y : ℝ, y ∉ Icc a b → v y = 0) (hx : x ∉ Icc (a - δ) (b + δ)) :
    intervalMollify η ε v x = 0 := by
  rw [intervalMollify_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : ε < |y|
  · rw [rescaledBump1D_eq_zero_of_lt_abs hε_pos hη_supp hy, zero_smul]
  · push Not at hy
    rw [abs_le] at hy
    have hxy_not : x - y ∉ Icc a b := fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    simp [hv_supp (x - y) hxy_not]

private lemma norm_intervalMollify_le_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ℝ → ℝ} {v : ℝ → E} {B ε : ℝ}
    (hε : 0 < ε) (hη_nn : ∀ y, 0 ≤ η y) (hη_int : Integrable η volume)
    (hη_one : ∫ y : ℝ, η y = 1) (hv_le : ∀ᵐ y : ℝ ∂volume, ‖v y‖ ≤ B) (x : ℝ) :
    ‖intervalMollify η ε v x‖ ≤ B := by
  rw [intervalMollify_apply]
  have hηε_int : Integrable (rescaledBump1D η ε) volume := integrable_rescaledBump1D hε hη_int
  have hv_shift_le : ∀ᵐ y : ℝ ∂volume, ‖v (x - y)‖ ≤ B :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae.eventually hv_le
  have hdom : ∀ᵐ y : ℝ ∂volume, ‖rescaledBump1D η ε y • v (x - y)‖ ≤ rescaledBump1D η ε y * B := by
    filter_upwards [hv_shift_le] with y hy
    rw [norm_smul, Real.norm_of_nonneg (rescaledBump1D_nonneg hε.le hη_nn y)]
    exact mul_le_mul_of_nonneg_left hy (rescaledBump1D_nonneg hε.le hη_nn y)
  calc
    ‖∫ y : ℝ, rescaledBump1D η ε y • v (x - y)‖
      ≤ ∫ y : ℝ, rescaledBump1D η ε y * B :=
      norm_integral_le_of_norm_le (hηε_int.mul_const B) hdom
    _ = (∫ y : ℝ, rescaledBump1D η ε y) * B := integral_mul_const B _
    _ = B := by rw [integral_rescaledBump1D hε, hη_one, one_mul]

/-- Pointwise convergence at Lebesgue points: for any continuous normalized kernel $\eta$
vanishing outside $[-1, 1]$ and $v \in L^1_{\mathrm{loc}}(\mathbb{R}; E)$,
$v_\varepsilon(x) \to v(x)$ as $\varepsilon \to 0^+$ for Lebesgue-almost every
$x \in \mathbb{R}$. -/
theorem ae_tendsto_intervalMollify_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hη_one : ∫ y : ℝ, η y = 1) {v : ℝ → E} (hv : LocallyIntegrable v volume) :
    ∀ᵐ x₀ : ℝ ∂volume, Tendsto (fun ε : ℝ ↦ intervalMollify η ε v x₀) (𝓝[>] 0) (𝓝 (v x₀)) := by
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη_cont.continuousOn (s := Icc (-1) 1))
  let C : ℝ := max M 0
  have hη_le : ∀ y : ℝ, |η y| ≤ C := fun y ↦ by
    by_cases hy : |y| ≤ 1
    · exact (Real.norm_eq_abs _ ▸ hM_bound y (abs_le.mp hy)).trans (le_max_left M 0)
    · push Not at hy; rw [hη_supp y hy, abs_zero]; exact le_max_right M 0
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hv]
    with x₀ hx₀
  have havg : Tendsto (fun ε : ℝ ↦ ⨍ y in closedBall x₀ ε, ‖v y - v x₀‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) :=
    hx₀.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x₀)
  have hlim := tendsto_integral_smul_of_tendsto_average_norm_sub
    (μ := volume) (a := fun ε : ℝ ↦ closedBall x₀ ε) (l := 𝓝[>] 0) (f := v) (c := v x₀)
    (g := fun ε y ↦ rescaledBump1D η ε (x₀ - y)) (2 * C) havg
    (Eventually.of_forall fun ε ↦ hv.integrableOn_isCompact (isCompact_closedBall x₀ ε))
    (tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [integral_sub_left_eq_self (rescaledBump1D η ε) volume x₀, integral_rescaledBump1D hε,
        hη_one])
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) y hy
      by_contra hy_not
      rw [mem_closedBall, Real.dist_eq, abs_sub_comm, not_le] at hy_not
      exact hy (rescaledBump1D_eq_zero_of_lt_abs hε hη_supp hy_not))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) y
      have hvol : (volume : Measure ℝ).real (closedBall x₀ ε) = 2 * ε := by
        rw [Real.closedBall_eq_Icc, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [hvol, rescaledBump1D_apply, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      calc
        ε⁻¹ * |η ((x₀ - y) / ε)| ≤ ε⁻¹ * C :=
          mul_le_mul_of_nonneg_left (hη_le _) (inv_nonneg.mpr hε.le)
        _ = 2 * C / (2 * ε) := by field_simp [hε.ne'])
  refine hlim.congr fun ε ↦ ?_
  rw [intervalMollify_apply]
  have hsub := integral_sub_left_eq_self (fun y : ℝ ↦ rescaledBump1D η ε y • v (x₀ - y)) volume x₀
  simpa only [sub_sub_cancel] using hsub

/-- Strong $L^r(\mathbb{R}; E)$ approximate-identity convergence
$\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \|v_\varepsilon(x) - v(x)\|^r\,\mathrm{d}x = 0$ for
$1 \le r < \infty$ and $v \in L^r(\mathbb{R}; E)$. -/
theorem tendsto_integral_norm_rpow_intervalMollify_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hη_one : ∫ y : ℝ, η y = 1) {r : ℝ} (hr : 1 ≤ r) {v : ℝ → E}
    (hv : MemLp v (ENNReal.ofReal r) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, ‖intervalMollify η ε v x - v x‖ ^ r) (𝓝[>] 0) (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  have hp_pos : 0 < r := zero_lt_one.trans_le hr
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hp_ne_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = r := ENNReal.toReal_ofReal hp_pos.le
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_one_lt_abs hη_supp)
  let f : Lp E p volume := hv.toLp v
  have hf_cont : Continuous (fun h : ℝ ↦ (volume : Measure ℝ).translateLp p h f) :=
    Measure.continuous_translateLp hp_ne_top f
  have hnorm_tendsto : Tendsto (fun ε : ℝ ↦ ‖TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε)
      volume f - f‖) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (γ / 2) (half_pos hγ)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hηε_int : Integrable (rescaledBump1D η ε) volume := integrable_rescaledBump1D hε.1 hη_int
    have hf_eq : f = ∫ y : ℝ, rescaledBump1D η ε y • f := by
      rw [integral_smul_const, integral_rescaledBump1D hε.1, hη_one, one_smul]
    have hdiff_eq : TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f - f =
        ∫ y : ℝ, rescaledBump1D η ε y • ((volume : Measure ℝ).translateLp p (-y) f - f) := by
      rw [TauCeti.convolutionLp_apply hp_ne_top hηε_int f]
      conv_lhs => rhs; rw [hf_eq]
      rw [← integral_sub (TauCeti.integrable_smul_translateLp hp_ne_top hηε_int f)
        (hηε_int.smul_const f)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
    rw [hdiff_eq]
    have hdom : ∀ y : ℝ, ‖rescaledBump1D η ε y •
        ((volume : Measure ℝ).translateLp p (-y) f - f)‖ ≤ rescaledBump1D η ε y * (γ / 2) := by
      intro y
      by_cases hy : ε < |y|
      · rw [rescaledBump1D_eq_zero_of_lt_abs hε.1 hη_supp hy, zero_smul, norm_zero, zero_mul]
      · push Not at hy
        rw [norm_smul, Real.norm_of_nonneg (rescaledBump1D_nonneg hε.1.le hη_nn y)]
        refine mul_le_mul_of_nonneg_left ?_ (rescaledBump1D_nonneg hε.1.le hη_nn y)
        have hdist : dist (-y) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_neg]; exact hy.trans_lt hε.2
        have hlt := hδ hdist
        rw [Measure.translateLp_zero, dist_eq_norm] at hlt
        exact hlt.le
    calc
      ‖∫ y : ℝ, rescaledBump1D η ε y • ((volume : Measure ℝ).translateLp p (-y) f - f)‖
        ≤ ∫ y : ℝ, rescaledBump1D η ε y * (γ / 2) :=
        norm_integral_le_of_norm_le (hηε_int.mul_const (γ / 2)) (Eventually.of_forall hdom)
      _ = (∫ y : ℝ, rescaledBump1D η ε y) * (γ / 2) := integral_mul_const _ _
      _ = γ / 2 := by rw [integral_rescaledBump1D hε.1, hη_one, one_mul]
      _ < γ := half_lt_self hγ
  have hrpow_tendsto : Tendsto (fun ε : ℝ ↦ ‖TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε)
      volume f - f‖ ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hp_pos.ne'] using
      (Real.continuousAt_rpow_const 0 r (Or.inr hp_pos.le)).tendsto.comp hnorm_tendsto
  refine hrpow_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hηε_int : Integrable (rescaledBump1D η ε) volume := integrable_rescaledBump1D hε hη_int
  have hae_conv := TauCeti.convolutionLp_ae_eq_convolution hp_ne_top hηε_int hv
  have hae_sub : (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f - f :
      Lp E p volume) =ᵐ[volume] fun x ↦ intervalMollify η ε v x - v x := by
    filter_upwards [Lp.coeFn_sub (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f) f,
      hae_conv, hv.coeFn_toLp] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2, intervalMollify_def]
  have hmem_diff : MemLp (fun x ↦ intervalMollify η ε v x - v x) p volume :=
    (Lp.memLp (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f - f)).ae_eq hae_sub
  have hnorm_rpow_int : Integrable (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r) volume := by
    simpa [hp_toReal] using hmem_diff.integrable_norm_rpow hp_ne_zero hp_ne_top
  rw [Lp.norm_def, eLpNorm_congr_ae hae_sub,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hmem_diff.aestronglyMeasurable,
    hp_toReal, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have heq_lint : (∫⁻ x : ℝ, ‖intervalMollify η ε v x - v x‖ₑ ^ r) =
      ENNReal.ofReal (∫ x : ℝ, ‖intervalMollify η ε v x - v x‖ ^ r) := by
    have hpt : ∀ x : ℝ, ‖intervalMollify η ε v x - v x‖ₑ ^ r =
        ‖‖intervalMollify η ε v x - v x‖ ^ r‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    simp_rw [hpt, ← ofReal_integral_norm_eq_lintegral_eNorm hnorm_rpow_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  rw [heq_lint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)]

/-- Weighted $L^r(\omega\,\mathrm{d}x)$ mollification convergence in the $L^\infty$ regime: if
$v \in L^\infty(\mathbb{R}; E)$ vanishes outside $[a, b]$ and $\omega \in L^1([a - \delta, b +
\delta])$ ($\delta > 0$), then $\lim_{\varepsilon \to 0^+} \int_S \|v_\varepsilon(x) - v(x)\|^r
\omega(x)\,\mathrm{d}x = 0$ for every $r \ge 1$ and $S \subseteq \mathbb{R}$. -/
theorem tendsto_setIntegral_norm_rpow_intervalMollify_sub_of_memLp_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hη_one : ∫ y : ℝ, η y = 1) {r a b δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    {v : ℝ → E} (hv_supp : ∀ x : ℝ, x ∉ Icc a b → v x = 0) (hv_top : MemLp v ⊤ volume)
    {ω : ℝ → ℝ} (hω : IntegrableOn ω (Icc (a - δ) (b + δ)) volume) (S : Set ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, ‖intervalMollify η ε v x - v x‖ ^ r * ω x) (𝓝[>] 0) (𝓝 0) := by
  let J : Set ℝ := Icc (a - δ) (b + δ)
  let B : ℝ := (eLpNorm v ⊤ volume).toReal
  have hv_le : ∀ᵐ x : ℝ ∂volume, ‖v x‖ ≤ B := by
    have h1 := ae_le_eLpNormEssSup (f := v) (μ := volume)
    rw [← eLpNorm_exponent_top hv_top.aestronglyMeasurable] at h1
    filter_upwards [h1] with x hx
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hv_top.eLpNorm_lt_top.ne).mp hx
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_one_lt_abs hη_supp)
  have hv_loc : LocallyIntegrable v volume := hv_top.locallyIntegrable le_top
  have hae_lim : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun ε : ℝ ↦ intervalMollify η ε v x) (𝓝[>] 0) (𝓝 (v x)) :=
    ae_tendsto_intervalMollify_of_locallyIntegrable hη_cont hη_supp hη_one hv_loc
  let bound : ℝ → ℝ := J.indicator fun x ↦ (2 * B) ^ r * ‖ω x‖
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hω.norm.const_mul ((2 * B) ^ r))
  have hdom_ind : ∀ {ε : ℝ}, 0 < ε → ε < δ →
      Integrable (J.indicator fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) volume := by
    intro ε hε_pos _
    have hconv_cont : Continuous (intervalMollify η ε v) := by
      rw [intervalMollify_def]
      exact (hasCompactSupport_rescaledBump1D hε_pos hη_supp).continuous_convolution_left
        (lsmul ℝ ℝ) (contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous hv_loc
    have hm : AEStronglyMeasurable
        (J.indicator fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (((((hconv_cont.aestronglyMeasurable.sub
          hv_top.aestronglyMeasurable).norm).aemeasurable.pow_const
          r).aestronglyMeasurable.restrict).mul hω.norm.aestronglyMeasurable)
    refine hbound_int.mono' hm ?_
    filter_upwards [hv_le] with x hx
    by_cases hxJ : x ∈ J
    · dsimp only [bound]
      rw [indicator_of_mem hxJ, indicator_of_mem hxJ, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) (norm_nonneg _))]
      have hsub_le : ‖intervalMollify η ε v x - v x‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans
          (by linarith [norm_intervalMollify_le_of_ae_bound hε_pos hη_nn hη_int hη_one hv_le x])
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hsub_le (zero_le_one.trans hr)) (norm_nonneg _)
    · dsimp only [bound]; simp [indicator_of_notMem hxJ]
  have hlim_abs : Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ, J.indicator (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) x)
      (𝓝[>] 0) (𝓝 0) := by
    have hdct : Tendsto
        (fun ε : ℝ ↦ ∫ x : ℝ, J.indicator (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) x)
        (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        exact (hdom_ind hε.1 hε.2).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        filter_upwards [hv_le] with x hx
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) (norm_nonneg _)) x)]
        by_cases hxJ : x ∈ J
        · dsimp only [bound]; rw [indicator_of_mem hxJ, indicator_of_mem hxJ]
          have hsub_le : ‖intervalMollify η ε v x - v x‖ ≤ 2 * B :=
            (norm_sub_le _ _).trans
              (by linarith [norm_intervalMollify_le_of_ae_bound hε.1 hη_nn hη_int hη_one hv_le x])
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hsub_le (zero_le_one.trans hr)) (norm_nonneg _)
        · dsimp only [bound]; simp [indicator_of_notMem hxJ]
      · filter_upwards [hae_lim] with x hx_lim
        by_cases hxJ : x ∈ J
        · simp only [indicator_of_mem hxJ]
          have hr_pos : 0 < r := zero_lt_one.trans_le hr
          have hsub_tendsto : Tendsto (fun ε : ℝ ↦ ‖intervalMollify η ε v x - v x‖ ^ r)
              (𝓝[>] 0) (𝓝 0) := by
            simpa only [Function.comp_def, sub_self, norm_zero, Real.zero_rpow hr_pos.ne'] using
              ((Real.continuousAt_rpow_const 0 r (Or.inr hr_pos.le)).tendsto.comp
                (tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr hx_lim)))
          simpa only [zero_mul] using hsub_tendsto.mul_const ‖ω x‖
        · simp [indicator_of_notMem hxJ]
    simpa only [integral_zero] using hdct
  refine squeeze_zero_norm' ?_ hlim_abs
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hout : ∀ x : ℝ, x ∉ J → intervalMollify η ε v x - v x = 0 := fun x hxJ ↦ by
    have hx_ab : x ∉ Icc a b := fun hmem ↦ hxJ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [intervalMollify_eq_zero_outside_thickened_Icc hε.1 hε.2.le hη_supp hv_supp hxJ,
      hv_supp x hx_ab, sub_self]
  have heq_norm : (fun x : ℝ ↦ ‖‖intervalMollify η ε v x - v x‖ ^ r * ω x‖) =
      J.indicator fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖ := by
    ext x
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
    · rw [indicator_of_notMem hxJ, hout x hxJ, norm_zero,
        Real.zero_rpow (zero_lt_one.trans_le hr).ne', zero_mul, norm_zero]
  calc
    ‖∫ x in S, ‖intervalMollify η ε v x - v x‖ ^ r * ω x‖
      ≤ ∫ x in S, ‖‖intervalMollify η ε v x - v x‖ ^ r * ω x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in S, J.indicator (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) x := by
      rw [heq_norm]
    _ ≤ ∫ x : ℝ, J.indicator (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ‖ω x‖) x :=
      setIntegral_le_integral (hdom_ind hε.1 hε.2) (Eventually.of_forall fun x ↦
        indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) r) (norm_nonneg _))
          x)

/-- Weighted $L^r(\omega\,\mathrm{d}x)$ mollification convergence in the $L^r$ regime: if
$v \in L^r(\mathbb{R}; E)$ ($1 \le r < \infty$) vanishes outside $[a, b]$ and $|\omega| \le M$
almost everywhere on $[a - \delta, b + \delta]$ ($\delta > 0$), then
$\lim_{\varepsilon \to 0^+} \int_S \|v_\varepsilon(x) - v(x)\|^r \omega(x)\,\mathrm{d}x = 0$ for
every $S \subseteq \mathbb{R}$. -/
theorem tendsto_setIntegral_norm_rpow_intervalMollify_sub_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    (hη_one : ∫ y : ℝ, η y = 1) {r a b δ M : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    {v : ℝ → E} (hv_supp : ∀ x : ℝ, x ∉ Icc a b → v x = 0)
    (hv_lp : MemLp v (ENNReal.ofReal r) volume)
    {ω : ℝ → ℝ} (hω_le : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a - δ) (b + δ)), |ω x| ≤ M)
    (S : Set ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, ‖intervalMollify η ε v x - v x‖ ^ r * ω x) (𝓝[>] 0) (𝓝 0) := by
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hlim_lr : Tendsto (fun ε : ℝ ↦ M' * ∫ x : ℝ, ‖intervalMollify η ε v x - v x‖ ^ r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_norm_rpow_intervalMollify_sub hη_cont hη_nn hη_supp hη_one hr
        hv_lp).const_mul M'
  refine squeeze_zero_norm' ?_ hlim_lr
  let J : Set ℝ := Icc (a - δ) (b + δ)
  have hω_all : ∀ᵐ x : ℝ ∂volume, x ∈ J → |ω x| ≤ M' := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hω_le] with x hx hxJ
    exact (hx hxJ).trans (le_max_left M 0)
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_one_lt_abs hη_supp)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hp1 : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  have hp_ne_zero : ENNReal.ofReal r ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have hp_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (zero_le_one.trans hr)
  have hηε_int : Integrable (rescaledBump1D η ε) volume := integrable_rescaledBump1D hε.1 hη_int
  let f : Lp E (ENNReal.ofReal r) volume := hv_lp.toLp v
  have hae_conv := TauCeti.convolutionLp_ae_eq_convolution hp_ne_top hηε_int hv_lp
  have hae_diff : (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f - f :
      Lp E (ENNReal.ofReal r) volume) =ᵐ[volume] fun x ↦ intervalMollify η ε v x - v x := by
    filter_upwards [Lp.coeFn_sub (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f) f,
      hae_conv, hv_lp.coeFn_toLp] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2, intervalMollify_def]
  have hmem_diff : MemLp (fun x ↦ intervalMollify η ε v x - v x) (ENNReal.ofReal r) volume :=
    (Lp.memLp (TauCeti.convolutionLp hp_ne_top (rescaledBump1D η ε) volume f - f)).ae_eq hae_diff
  have hint_rpow : Integrable (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r) volume := by
    simpa [hp_toReal] using hmem_diff.integrable_norm_rpow hp_ne_zero hp_ne_top
  have hout : ∀ x : ℝ, x ∉ J → intervalMollify η ε v x - v x = 0 := fun x hxJ ↦ by
    have hx_ab : x ∉ Icc a b := fun hmem ↦ hxJ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [intervalMollify_eq_zero_outside_thickened_Icc hε.1 hε.2.le hη_supp hv_supp hxJ,
      hv_supp x hx_ab, sub_self]
  by_cases hint_w : IntegrableOn (fun x ↦ ‖intervalMollify η ε v x - v x‖ ^ r * ω x) S volume
  · calc
      ‖∫ x in S, ‖intervalMollify η ε v x - v x‖ ^ r * ω x‖
        ≤ ∫ x in S, M' * ‖intervalMollify η ε v x - v x‖ ^ r := by
          refine norm_integral_le_of_norm_le (hint_rpow.const_mul M').integrableOn ?_
          filter_upwards [ae_restrict_of_ae hω_all] with x hxω
          by_cases hxJ : x ∈ J
          · rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r),
              Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hxω hxJ) (Real.rpow_nonneg (norm_nonneg _) r)
          · rw [hout x hxJ, norm_zero, Real.zero_rpow (zero_lt_one.trans_le hr).ne', zero_mul,
              norm_zero, mul_zero]
      _ ≤ M' * ∫ x : ℝ, ‖intervalMollify η ε v x - v x‖ ^ r := by
        rw [← integral_const_mul]
        exact setIntegral_le_integral (hint_rpow.const_mul M')
          (Eventually.of_forall fun _ ↦ mul_nonneg hM'_nn (Real.rpow_nonneg (norm_nonneg _) r))
  · rw [integral_undef hint_w, norm_zero]
    exact mul_nonneg hM'_nn (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)

/-- Upgrading weighted derivative integrability $|u'|^r \omega \in L^1(U)$ to global $u' \in
L^r(\mathbb{R})$ when $u$ has compact support $\mathrm{tsupp}(u) \subseteq U$ and $\omega$ is
continuous and strictly positive on the open set $U$. -/
theorem memLp_deriv_of_locallyAbsolutelyContinuousOn_of_integrableOn_mul_weight
    {U : Set ℝ} (hU : IsOpen U) {r : ℝ} (hr : 1 ≤ r) {u : ℝ → ℝ}
    (hu_ac : LocallyAbsolutelyContinuousOn u U) (hu_cs : HasCompactSupport u)
    (hu_supp : tsupport u ⊆ U) {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω U)
    (hω_pos : ∀ x ∈ U, 0 < ω x)
    (h_wint : IntegrableOn (fun x ↦ |deriv u x| ^ r * ω x) U volume) :
    MemLp (deriv u) (ENNReal.ofReal r) volume := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hu_univ : LocallyAbsolutelyContinuousOn u univ := hu_ac.of_tsupport_subset hU hu_supp
  have hderiv_meas : AEStronglyMeasurable (deriv u) volume :=
    hu_univ.locallyIntegrable_deriv.aestronglyMeasurable
  have hderiv_out : ∀ x : ℝ, x ∉ tsupport u → deriv u x = 0 :=
    fun _ hx ↦ deriv_of_notMem_tsupport hx
  rcases (tsupport u).eq_empty_or_nonempty with hempty | hne
  · have hzero : deriv u = 0 := funext fun x ↦ hderiv_out x (by simp [hempty])
    rw [hzero]; exact MemLp.zero
  · obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
      hu_cs.isCompact.exists_isMinOn hne (hω_cont.mono hu_supp)
    let m : ℝ := ω x_min
    have hm_pos : 0 < m := hω_pos x_min (hu_supp hx_min_mem)
    have h_int_rpow : Integrable (fun x : ℝ ↦ ‖deriv u x‖ ^ r) volume := by
      have hdom : Integrable (U.indicator fun x ↦ m⁻¹ * (|deriv u x| ^ r * ω x)) volume :=
        (integrable_indicator_iff hU.measurableSet).mpr (h_wint.const_mul m⁻¹)
      have hm_rpow : AEStronglyMeasurable (fun x : ℝ ↦ ‖deriv u x‖ ^ r) volume :=
        (hderiv_meas.norm.aemeasurable.pow_const r).aestronglyMeasurable
      refine hdom.mono' hm_rpow (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r), Real.norm_eq_abs]
      by_cases hx_ts : x ∈ tsupport u
      · have hxU : x ∈ U := hu_supp hx_ts
        rw [indicator_of_mem hxU]
        have hm_le : m ≤ ω x := hx_min hx_ts
        calc
          |deriv u x| ^ r = m⁻¹ * (|deriv u x| ^ r * m) := by field_simp [hm_pos.ne']
          _ ≤ m⁻¹ * (|deriv u x| ^ r * ω x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg (abs_nonneg _) r))
              (inv_nonneg.mpr hm_pos.le)
      · rw [hderiv_out x hx_ts, abs_zero, Real.zero_rpow hr_pos.ne']
        exact indicator_nonneg (fun y hyU ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (hω_pos y hyU).le)) x
    have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hpt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← integrable_norm_rpow_iff hderiv_meas hp0 hpt, ENNReal.toReal_ofReal hr_pos.le]
    exact h_int_rpow

/-- Weighted derivative convergence $\lim_{\varepsilon \to 0^+} \int_S |(u_\varepsilon)'(x) -
u'(x)|^r \omega(x)\,\mathrm{d}x = 0$ for compactly supported locally absolutely continuous $u$ on
an open set $U \subseteq \mathbb{R}$ with $|u'|^r \omega \in L^1(U)$. -/
theorem tendsto_setIntegral_abs_rpow_deriv_intervalMollify_sub
    {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {U : Set ℝ} (hU : IsOpen U) {r : ℝ} (hr : 1 ≤ r) {u : ℝ → ℝ}
    (hu_ac : LocallyAbsolutelyContinuousOn u U) (hu_cs : HasCompactSupport u)
    (hu_supp : tsupport u ⊆ U) {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω U)
    (hω_pos : ∀ x ∈ U, 0 < ω x)
    (h_wint : IntegrableOn (fun x ↦ |deriv u x| ^ r * ω x) U volume) (S : Set ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in S, |deriv (intervalMollify η ε u) x - deriv u x| ^ r * ω x)
      (𝓝[>] 0) (𝓝 0) := by
  have hmem_du : MemLp (deriv u) (ENNReal.ofReal r) volume :=
    memLp_deriv_of_locallyAbsolutelyContinuousOn_of_integrableOn_mul_weight hU hr hu_ac hu_cs
      hu_supp hω_cont hω_pos h_wint
  rcases (tsupport u).eq_empty_or_nonempty with hempty | hne
  · have hu_zero : u = 0 := funext fun x ↦
      image_eq_zero_of_notMem_tsupport (by simp [hempty])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hmoll_zero : intervalMollify η ε u = 0 := by
      ext x; simp [hu_zero, intervalMollify_apply]
    rw [hmoll_zero, hu_zero]
    simp [Real.zero_rpow (zero_lt_one.trans_le hr).ne']
  · obtain ⟨δ, hδ_pos, hcthick_sub⟩ :=
      hu_cs.isCompact.exists_cthickening_subset_open hU hu_supp
    let a : ℝ := sInf (tsupport u)
    let b : ℝ := sSup (tsupport u)
    have hbdd_below : BddBelow (tsupport u) := hu_cs.isCompact.bddBelow
    have hbdd_above : BddAbove (tsupport u) := hu_cs.isCompact.bddAbove
    have hts_sub_ab : tsupport u ⊆ Icc a b :=
      fun x hx ↦ ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩
    have hdu_supp : ∀ x : ℝ, x ∉ Icc a b → deriv u x = 0 := fun x hx ↦
      deriv_of_notMem_tsupport (fun hts ↦ hx (hts_sub_ab hts))
    let Kδ : Set ℝ := Metric.cthickening δ (tsupport u)
    have hKδ_cpt : IsCompact Kδ := hu_cs.isCompact.cthickening
    obtain ⟨M, hM⟩ := hKδ_cpt.exists_bound_of_continuousOn (hω_cont.mono hcthick_sub)
    let ω₀ : ℝ → ℝ := Kδ.indicator ω
    have hω₀_le : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a - δ) (b + δ)), |ω₀ x| ≤ max M 0 := by
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [ω₀]
      by_cases hxK : x ∈ Kδ
      · rw [indicator_of_mem hxK, ← Real.norm_eq_abs]
        exact (hM x hxK).trans (le_max_left M 0)
      · rw [indicator_of_notMem hxK, abs_zero]; exact le_max_right M 0
    have hlim₀ := tendsto_setIntegral_norm_rpow_intervalMollify_sub_of_memLp
      (hη_c1.continuous) hη_nn hη_supp hη_one hr hδ_pos hdu_supp hmem_du hω₀_le S
    refine hlim₀.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [ω₀]
    rw [deriv_intervalMollify_of_locallyAbsolutelyContinuousOn hε.1 hη_c1 hη_supp hU hu_ac
      hu_supp x, Real.norm_eq_abs]
    by_cases hxK : x ∈ Kδ
    · rw [indicator_of_mem hxK]
    · have hmoll0 : intervalMollify η ε (deriv u) x = 0 := by
        rw [intervalMollify_apply]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Pi.zero_apply]
        by_cases hy : ε < |y|
        · rw [rescaledBump1D_eq_zero_of_lt_abs hε.1 hη_supp hy, zero_smul]
        · push Not at hy
          have hxy_not : x - y ∉ tsupport u := fun hmem ↦ hxK <| by
            refine Metric.mem_cthickening_of_dist_le x (x - y) δ (tsupport u) hmem ?_
            rw [Real.dist_eq, sub_sub_cancel]
            exact hy.trans hε.2.le
          rw [deriv_of_notMem_tsupport hxy_not, smul_zero]
      have hx_not_ts : x ∉ tsupport u :=
        fun hmem ↦ hxK (Metric.self_subset_cthickening (tsupport u) hmem)
      rw [hmoll0, deriv_of_notMem_tsupport hx_not_ts,
        sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hr).ne', zero_mul, zero_mul]

end WeightedConvergence

end MeasureTheory
