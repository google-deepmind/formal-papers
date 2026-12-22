module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Russo's Hausdorff–Young Theorem for Integral Operators

For $\sigma$-finite (more generally, $s$-finite) measure spaces $(X, \mu)$ and $(Y, \nu)$,
$2 \le p < \infty$, Hölder conjugate $q$ ($1 / p + 1 / q = 1$), and an a.e. strongly measurable
kernel $K \colon X \times Y \to \mathbb{C}$, define the mixed Lebesgue gauge
$\|K\|_{L^p_y(L^q_x)} = (\int_Y (\int_X |K(x, y)|^q \, d\mu)^{p / q} d\nu)^{1 / p} \in [0, \infty]$
and adjoint kernel $K^*(y, x) = \overline{K(x, y)}$. Russo's Hausdorff–Young theorem bounds the
Schatten $p$-gauge of any bounded operator $T \colon L^2(Y, \nu) \to L^2(X, \mu)$ represented
weakly on finite-measure indicators by $K$:
\[
  \|T\|_{\mathcal{S}_p} \le \bigl(\|K\|_{L^p_y(L^q_x)} \, \|K^*\|_{L^p_x(L^q_y)}\bigr)^{1 / 2}.
\]
For additive Hankel kernels $K(x, y) = g(x + y) \mathbf{1}_\Omega(x) \mathbf{1}_\Omega(y)$,
Minkowski's integral inequality with exponent $p / q \ge 1$ yields the slice-measure Schatten bound
$\|T\|_{\mathcal{S}_p} \le (\int |g(z)|^q \, |\Omega \cap (z - \Omega)|^{q / p} \, dz)^{1 / q}$.

## Main declarations

- `MeasureTheory.mixedKernelENorm`, `MeasureTheory.adjointKernel`,
  `MeasureTheory.mixedKernelENorm_two_two`, `MeasureTheory.mixedKernelENorm_eq_zero_iff`:
  mixed-norm kernel gauge in $\mathbb{R}_{\ge 0}^\infty$, conjugate transpose, $p = 2$
  Hilbert–Schmidt $L^2$ identity, and a.e.-vanishing characterization.
- `TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_isStarProjection_finiteDimensional`:
  determination of the Schatten $p$-gauge by finite-rank orthogonal projection compressions.
- `TauCeti.OperatorIdealFamily.weightedMatrixCLM`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_weightedMatrixCLM_le`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_toEuclideanLin_le`:
  weighted and unweighted finite-matrix Russo inequalities via Hadamard's three-lines theorem.
- `MeasureTheory.gauge_schatten_le_mixedKernelENorm`:
  general integral-operator Russo Hausdorff–Young theorem.
- `MeasureTheory.mixedKernelENorm_hankel_le`,
  `MeasureTheory.mixedKernelENorm_adjointKernel_hankel_le`,
  `MeasureTheory.gauge_schatten_hankel_le`, `MeasureTheory.gauge_schatten_hankel_ite_le`:
  Hankel-kernel Minkowski slice-measure bound and Schatten $p$-gauge corollaries.
- `MeasureTheory.exists_unitIcc_rankOne_russo_sharp`:
  nontrivial rank-one integral operator on $(\mathbb{R}, \mathrm{volume})$ attaining sharpness.

## References

* Konstantinos Bampouras, *Nehari's Theorem and Hardy's inequality for Paley--Wiener spaces*,
  arXiv:2504.05986 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset Filter Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### Mixed-norm integral kernel gauge and conjugate-transposed kernel -/
namespace MeasureTheory

section AdjointKernel
variable {X Y : Type*}

/-- Conjugate-transposed integral kernel $K^*(y, x) = \overline{K(x, y)}$. -/
@[expose] def adjointKernel (K : X → Y → ℂ) : Y → X → ℂ := fun y x ↦ star (K x y)

/-- Explicit formula for `MeasureTheory.adjointKernel`. -/
theorem adjointKernel_def (K : X → Y → ℂ) : adjointKernel K = fun y x ↦ star (K x y) := rfl

@[simp, grind =]
theorem adjointKernel_apply (K : X → Y → ℂ) (y : Y) (x : X) :
    adjointKernel K y x = star (K x y) := rfl

@[simp, grind =]
theorem adjointKernel_adjointKernel (K : X → Y → ℂ) : adjointKernel (adjointKernel K) = K := by
  ext x y; simp [adjointKernel]

theorem enorm_adjointKernel (K : X → Y → ℂ) (y : Y) (x : X) :
    ‖adjointKernel K y x‖ₑ = ‖K x y‖ₑ := by simp [adjointKernel]

end AdjointKernel

section MixedKernelENorm
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Mixed-norm integral kernel gauge
$\|K\|_{L^p_y(L^q_x)} = (\int_Y (\int_X \|K(x, y)\|_e^q \, d\mu)^{p / q} \, d\nu)^{1 / p}$. -/
def mixedKernelENorm (μ : Measure X) (ν : Measure Y) (q p : ℝ) (K : X → Y → ℂ) : ℝ≥0∞ :=
  (∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ^ q ∂μ) ^ (p / q) ∂ν) ^ (1 / p)

/-- Explicit formula for `MeasureTheory.mixedKernelENorm`. -/
theorem mixedKernelENorm_def (μ : Measure X) (ν : Measure Y) (q p : ℝ) (K : X → Y → ℂ) :
    mixedKernelENorm μ ν q p K =
      (∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ^ q ∂μ) ^ (p / q) ∂ν) ^ (1 / p) := by rw [mixedKernelENorm]

@[simp]
theorem mixedKernelENorm_zero (μ : Measure X) (ν : Measure Y) {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    mixedKernelENorm μ ν q p 0 = 0 := by
  simp [mixedKernelENorm, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (div_pos hp hq),
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

/-- Pointwise domination in extended norm preserves `MeasureTheory.mixedKernelENorm`. -/
theorem mixedKernelENorm_mono {μ : Measure X} {ν : Measure Y} {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    {K₁ K₂ : X → Y → ℂ} (h : ∀ x y, ‖K₁ x y‖ₑ ≤ ‖K₂ x y‖ₑ) :
    mixedKernelENorm μ ν q p K₁ ≤ mixedKernelENorm μ ν q p K₂ := by
  have := div_nonneg hp hq; have := one_div_nonneg.mpr hp
  unfold mixedKernelENorm; gcongr with y x; exact h x y

private lemma ae_ae_symm_of_ae_prod {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P : X × Y → Prop} (h : ∀ᵐ z : X × Y ∂μ.prod ν, P z) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod <|
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h

/-- Almost-everywhere domination on `μ.prod ν` preserves `MeasureTheory.mixedKernelENorm`. -/
theorem mixedKernelENorm_mono_ae {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) {K₁ K₂ : X → Y → ℂ}
    (h : ∀ᵐ z : X × Y ∂μ.prod ν, ‖K₁ z.1 z.2‖ₑ ≤ ‖K₂ z.1 z.2‖ₑ) :
    mixedKernelENorm μ ν q p K₁ ≤ mixedKernelENorm μ ν q p K₂ :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_ae_symm_of_ae_prod h).mono fun _ hy ↦
    ENNReal.rpow_le_rpow (lintegral_mono_ae (hy.mono fun _ hx ↦ ENNReal.rpow_le_rpow hx hq))
      (div_nonneg hp hq))) (one_div_nonneg.mpr hp)

/-- `MeasureTheory.mixedKernelENorm` respects `(μ.prod ν)`-a.e. equality. -/
theorem mixedKernelENorm_congr_ae {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {q p : ℝ} {K₁ K₂ : X → Y → ℂ} (h : uncurry K₁ =ᵐ[μ.prod ν] uncurry K₂) :
    mixedKernelENorm μ ν q p K₁ = mixedKernelENorm μ ν q p K₂ :=
  congrArg (· ^ (1 / p)) <| lintegral_congr_ae <| (ae_ae_symm_of_ae_prod h).mono fun y hy ↦
    congrArg (· ^ (p / q)) <| lintegral_congr_ae <| hy.mono fun x hx ↦ by
      change K₁ x y = K₂ x y at hx; dsimp only; rw [hx]

/-- Positive homogeneity of `MeasureTheory.mixedKernelENorm` under scalar multiplication. -/
theorem mixedKernelENorm_const_mul (μ : Measure X) (ν : Measure Y) {q p : ℝ}
    (hq : 0 < q) (hp : 0 < p) (c : ℂ) (K : X → Y → ℂ) :
    mixedKernelENorm μ ν q p (fun x y ↦ c * K x y) = ‖c‖ₑ * mixedKernelENorm μ ν q p K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, eNorm_zero]; exact mixedKernelENorm_zero μ ν hq hp
  unfold mixedKernelENorm
  have h_in : ∀ y, (∫⁻ x, ‖c * K x y‖ₑ ^ q ∂μ) ^ (p / q) =
      ‖c‖ₑ ^ p * (∫⁻ x, ‖K x y‖ₑ ^ q ∂μ) ^ (p / q) := fun y ↦ by
    simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp hq).le, ← ENNReal.rpow_mul,
      mul_div_cancel₀ p hq.ne']
  simp_rw [h_in]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

@[simp]
theorem mixedKernelENorm_smul (μ : Measure X) (ν : Measure Y) {q p : ℝ}
    (hq : 0 < q) (hp : 0 < p) (c : ℂ) (K : X → Y → ℂ) :
    mixedKernelENorm μ ν q p (c • K) = ‖c‖ₑ * mixedKernelENorm μ ν q p K :=
  mixedKernelENorm_const_mul μ ν hq hp c K

/-- **Hilbert–Schmidt $L^2$ identity:** at $p = q = 2$, `mixedKernelENorm μ ν 2 2 K` coincides
with `eLpNorm (uncurry K) 2 (μ.prod ν)`. -/
theorem mixedKernelENorm_two_two {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {K : X → Y → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) :
    mixedKernelENorm μ ν 2 2 K = eLpNorm (uncurry K) 2 (μ.prod ν) := by
  rw [mixedKernelENorm_def, div_self two_ne_zero,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hK]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_one]
  exact congrArg (· ^ (1 / (2 : ℝ))) (lintegral_prod_symm _ (hK.eNorm.pow_const 2)).symm

/-- At $p = q = 2$, the conjugate-transposed kernel has the same $(2, 2)$ gauge as $K$. -/
theorem mixedKernelENorm_adjointKernel_two_two {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {K : X → Y → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) :
    mixedKernelENorm ν μ 2 2 (adjointKernel K) = mixedKernelENorm μ ν 2 2 K := by
  rw [mixedKernelENorm_two_two hK, mixedKernelENorm_def, div_self two_ne_zero,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hK]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_one, enorm_adjointKernel]
  exact congrArg (· ^ (1 / (2 : ℝ))) (lintegral_prod _ (hK.eNorm.pow_const 2)).symm

/-- For positive exponents and an a.e. strongly measurable kernel, `mixedKernelENorm` vanishes iff
the kernel vanishes `(μ.prod ν)`-almost everywhere. -/
theorem mixedKernelENorm_eq_zero_iff {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {q p : ℝ} (hq : 0 < q) (hp : 0 < p) {K : X → Y → ℂ}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) :
    mixedKernelENorm μ ν q p K = 0 ↔ uncurry K =ᵐ[μ.prod ν] 0 := by
  constructor
  · intro h0; rw [mixedKernelENorm_def, ENNReal.rpow_eq_zero_iff] at h0
    have h_out := (h0.resolve_right fun h ↦ absurd h.2 (not_lt_of_gt (one_div_pos.mpr hp))).1
    have hy0 : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ^ q ∂μ = 0 :=
      ((lintegral_eq_zero_iff' (((hK.eNorm.pow_const q).lintegral_prod_left').pow_const
        (p / q))).mp h_out).mono fun _ hy ↦ ((ENNReal.rpow_eq_zero_iff.mp hy).resolve_right
          fun h ↦ absurd h.2 (not_lt_of_gt (div_pos hp hq))).1
    have h_tot : ∫⁻ z, ‖uncurry K z‖ₑ ^ q ∂μ.prod ν = 0 := by
      rw [lintegral_prod_symm _ (hK.eNorm.pow_const q)]
      simp only [uncurry_apply_pair]; rw [lintegral_congr_ae hy0, lintegral_zero]
    exact ((lintegral_eq_zero_iff' (hK.eNorm.pow_const q)).mp h_tot).mono fun _ hz ↦
      eNorm_eq_zero.mp
        (((ENNReal.rpow_eq_zero_iff.mp hz).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hq)).1)
  · exact fun hae ↦
      (mixedKernelENorm_congr_ae (K₂ := 0) hae).trans (mixedKernelENorm_zero μ ν hq hp)

end MixedKernelENorm
end MeasureTheory

/-! ### Finite-rank orthogonal projection approximation for Schatten gauges -/
namespace TauCeti.OperatorIdealFamily

section FiniteRankProjection
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Finite-rank subspace projection principle for Schatten gauges:** if every compression
`U.starProjection ∘L T ∘L V.starProjection` to finite-dimensional subspaces `U ≤ H₂` and `V ≤ H₁`
has Schatten `p`-gauge at most `M`, then `(schatten 𝕜 p hp).gauge T ≤ M`. -/
theorem gauge_schatten_le_of_forall_finiteDimensional_starProjection
    {p : ℝ} (hp : 1 ≤ p) (T : H₁ →L[𝕜] H₂) {M : ℝ≥0∞}
    (hM : ∀ (U : Submodule 𝕜 H₂) [FiniteDimensional 𝕜 U]
      (V : Submodule 𝕜 H₁) [FiniteDimensional 𝕜 V],
      (schatten 𝕜 p hp).gauge (U.starProjection ∘L T ∘L V.starProjection) ≤ M) :
    (schatten 𝕜 p hp).gauge T ≤ M := by
  rcases eq_top_or_lt_top M with rfl | hM_lt; · exact le_top
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [gauge_schatten, one_div, ENNReal.rpow_inv_le_iff hp0, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun k ↦ ?_
  have hcont : Continuous
      (fun δ : ℝ ↦ ∑ n ∈ range k, ENNReal.ofReal ((T.singularValue n : ℝ) - δ) ^ p) := by
    have : ∀ n : ℕ, Continuous (fun δ : ℝ ↦ ENNReal.ofReal ((T.singularValue n : ℝ) - δ) ^ p) :=
      fun _ ↦ ENNReal.continuous_rpow_const.comp
        (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))
    fun_prop
  have hlim : Tendsto
      (fun δ : ℝ ↦ ∑ n ∈ range k, ENNReal.ofReal ((T.singularValue n : ℝ) - δ) ^ p)
      (𝓝[>] 0) (𝓝 (∑ n ∈ range k, (T.singularValue n : ℝ≥0∞) ^ p)) := by
    simpa [ENNReal.ofReal_coe_nnreal] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
  obtain ⟨V, hV_fin, hV⟩ := (HasMinMaxLowerBound.of_completeSpace
    (𝕜 := 𝕜) (E := H₁) (F := H₂)).exists_singularValue_le_compression T k hδ
  let W : Submodule 𝕜 H₂ := V.map (T : H₁ →ₗ[𝕜] H₂)
  have : FiniteDimensional 𝕜 V := hV_fin
  have : FiniteDimensional 𝕜 W := Module.Finite.map V (T : H₁ →ₗ[𝕜] H₂)
  let P_T := W.starProjection ∘L T ∘L V.starProjection
  let C := W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL
  have hfac : C = W.orthogonalProjectionOnto ∘L P_T ∘L V.subtypeL := by
    ext x
    have hx : V.starProjection (x : H₁) = x := Submodule.starProjection_eq_self_iff.mpr x.property
    have hTx : W.starProjection (T x) = T x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map_of_mem x.property)
    simp [C, P_T, ContinuousLinearMap.comp_apply, hx, hTx,
      Submodule.coe_orthogonalProjectionOnto_apply]
  have hC_le : ∀ n, C.singularValue n ≤ P_T.singularValue n := fun n ↦ by
    rw [hfac]
    calc (W.orthogonalProjectionOnto ∘L P_T ∘L V.subtypeL).singularValue n
        ≤ ‖W.orthogonalProjectionOnto‖₊ * P_T.singularValue n * ‖V.subtypeL‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le _ _ _ n
      _ ≤ 1 * P_T.singularValue n * 1 := by
          gcongr
          · exact Submodule.orthogonalProjectionOnto_norm_le W
          · exact V.norm_subtypeL_le
      _ = P_T.singularValue n := by simp
  have hsum : ∑ n ∈ range k, (P_T.singularValue n : ℝ≥0∞) ^ p ≤ M ^ p :=
    (sum_le_tsum (range k)).trans <| by
      have hPM := hM W V; rwa [gauge_schatten, one_div, ENNReal.rpow_inv_le_iff hp0] at hPM
  refine (Finset.sum_le_sum fun n hn ↦ ENNReal.rpow_le_rpow ?_ hp0.le).trans hsum
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr (hV n (Finset.mem_range.mp hn)))).trans
    (by rw [ENNReal.ofReal_coe_nnreal]; exact mod_cast hC_le n)

/-- **Finite-rank orthogonal projection principle for Schatten gauges:** if
`(schatten 𝕜 p hp).gauge (P ∘L T ∘L Q) ≤ M` holds for all finite-rank orthogonal projections
`P` on `H₂` and `Q` on `H₁`, then `(schatten 𝕜 p hp).gauge T ≤ M`. -/
theorem gauge_schatten_le_of_forall_isStarProjection_finiteDimensional
    {p : ℝ} (hp : 1 ≤ p) (T : H₁ →L[𝕜] H₂) {M : ℝ≥0∞}
    (hM : ∀ (P : H₂ →L[𝕜] H₂) (Q : H₁ →L[𝕜] H₁),
      IsStarProjection P → FiniteDimensional 𝕜 P.range →
      IsStarProjection Q → FiniteDimensional 𝕜 Q.range →
      (schatten 𝕜 p hp).gauge (P ∘L T ∘L Q) ≤ M) :
    (schatten 𝕜 p hp).gauge T ≤ M :=
  gauge_schatten_le_of_forall_finiteDimensional_starProjection hp T fun U _ V _ ↦
    hM U.starProjection V.starProjection isStarProjection_starProjection
      (by rwa [Submodule.range_starProjection]) isStarProjection_starProjection
      (by rwa [Submodule.range_starProjection])

end FiniteRankProjection

/-! ### Weighted finite-matrix Russo inequality via Hadamard's three-lines theorem -/
section FiniteMatrixRusso
open Complex Complex.HadamardThreeLines MeasureTheory

/-- Bounded linear operator `EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I` with weighted matrix
entries `(i, j) ↦ √(w i) * √(v j) * K i j`. -/
def weightedMatrixCLM {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → ℝ) (v : J → ℝ) (K : I → J → ℂ) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ I :=
  LinearMap.toContinuousLinearMap <| Matrix.toEuclideanLin <|
    Matrix.of fun i j ↦ ((Real.sqrt (w i) * Real.sqrt (v j) : ℝ) : ℂ) * K i j

private lemma weightedMatrixCLM_ofLp_apply {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → ℝ) (v : J → ℝ) (K : I → J → ℂ) (x : EuclideanSpace ℂ J) (i : I) :
    (weightedMatrixCLM w v K x).ofLp i =
      ∑ j, (((Real.sqrt (w i) * Real.sqrt (v j) : ℝ) : ℂ) * K i j) * x.ofLp j := by
  simp [weightedMatrixCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sum_norm_sq_weightedMatrixCLM_orthonormalBasis
    {I J ι : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype ι]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    (K : I → J → ℂ) (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ J)) :
    ∑ r, ‖weightedMatrixCLM w v K (e r)‖ ^ 2 = ∑ i, ∑ j, w i * v j * ‖K i j‖ ^ 2 := by
  let rowVec : I → EuclideanSpace ℂ J := fun i ↦
    WithLp.toLp 2 fun j ↦ star (((Real.sqrt (w i) * Real.sqrt (v j) : ℝ) : ℂ) * K i j)
  have h_coord : ∀ r i, (weightedMatrixCLM w v K (e r)).ofLp i = ⟪rowVec i, e r⟫_ℂ := fun r i ↦ by
    rw [weightedMatrixCLM_ofLp_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [rowVec, mul_comm]
  calc ∑ r, ‖weightedMatrixCLM w v K (e r)‖ ^ 2
      = ∑ r, ∑ i, ‖⟪rowVec i, e r⟫_ℂ‖ ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [h_coord]
    _ = ∑ i, ∑ r, ‖⟪e r, rowVec i⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by rw [norm_inner_symm]
    _ = ∑ i, ‖rowVec i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ e.sum_sq_norm_inner_right (rowVec i)
    _ = ∑ i, ∑ j, w i * v j * ‖K i j‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [rowVec, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hv j)]

private def weightedSliceNorm {I : Type*} [Fintype I] (w : I → ℝ) (q : ℝ) (f : I → ℂ) : ℝ :=
  (∑ i, w i * ‖f i‖ ^ q) ^ (1 / q)

private lemma weightedSliceNorm_nonneg {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (q : ℝ) (f : I → ℂ) : 0 ≤ weightedSliceNorm w q f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)) _

private lemma weightedSliceNorm_rpow {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {q : ℝ} (hq : 0 < q) (f : I → ℂ) : weightedSliceNorm w q f ^ q = ∑ i, w i * ‖f i‖ ^ q := by
  unfold weightedSliceNorm; rw [one_div, Real.rpow_inv_rpow
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)) hq.ne']

private lemma weightedSliceNorm_pos {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (q : ℝ) {f : I → ℂ} {i : I} (hfi : f i ≠ 0) : 0 < weightedSliceNorm w q f :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le (mul_pos (hw i) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfi)
    q)) (Finset.single_le_sum (f := fun i' ↦ w i' * ‖f i'‖ ^ q)
      (fun i' _ ↦ mul_nonneg (hw i').le (Real.rpow_nonneg (norm_nonneg _) _)) (mem_univ i))) _

private def weightedMixedNorm {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (q p : ℝ) (k : I → J → ℂ) : ℝ :=
  (∑ j, v j * weightedSliceNorm w q (k · j) ^ p) ^ (1 / p)

private lemma weightedMixedNorm_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    (q p : ℝ) (k : I → J → ℂ) : 0 ≤ weightedMixedNorm w v q p k :=
  Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hv j).le (Real.rpow_nonneg (weightedSliceNorm_nonneg hw q (k · j)) _)) _

private lemma weightedMixedNorm_rpow {I J : Type*} [Fintype I] [Fintype J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    (q : ℝ) {p : ℝ} (hp : 0 < p) (k : I → J → ℂ) :
    weightedMixedNorm w v q p k ^ p = ∑ j, v j * weightedSliceNorm w q (k · j) ^ p := by
  unfold weightedMixedNorm; rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hv j).le (Real.rpow_nonneg (weightedSliceNorm_nonneg hw q (k · j)) _)) hp.ne']

private def russoKernelInterp {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (q p : ℝ) (k : I → J → ℂ) (z : ℂ) (i : I) (j : J) : ℂ :=
  let α : ℂ := (q : ℂ) - ((q / 2 : ℝ) : ℂ) * z
  let β : ℂ := -((q / 2 : ℝ) : ℂ) * (1 - z) + (((p - q) / 4 : ℝ) : ℂ) * z
  if k i j = 0 then 0
  else (k i j / (‖k i j‖ : ℂ)) * Complex.exp (α * (Real.log ‖k i j‖ : ℂ) +
    β * (Real.log (weightedSliceNorm w q (k · j)) : ℂ) +
    β * (Real.log (weightedSliceNorm v q (k i)) : ℂ))

private lemma norm_russoKernelInterp_of_ne_zero {I J : Type*} [Fintype I] [Fintype J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {q : ℝ} (p : ℝ) (k : I → J → ℂ) (z : ℂ) {i : I} {j : J} (hne : k i j ≠ 0) :
    ‖russoKernelInterp w v q p k z i j‖ =
      ‖k i j‖ ^ (q - q / 2 * z.re) *
        weightedSliceNorm w q (k · j) ^ (-(q / 2) * (1 - z.re) + (p - q) / 4 * z.re) *
        weightedSliceNorm v q (k i) ^ (-(q / 2) * (1 - z.re) + (p - q) / 4 * z.re) := by
  have hk_pos : 0 < ‖k i j‖ := norm_pos_iff.mpr hne
  simp only [russoKernelInterp, hne, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, div_self hk_pos.ne', one_mul, Complex.norm_exp]
  have hre : (((q : ℂ) - ((q / 2 : ℝ) : ℂ) * z) * (Real.log ‖k i j‖ : ℂ) +
      (-((q / 2 : ℝ) : ℂ) * (1 - z) + (((p - q) / 4 : ℝ) : ℂ) * z) *
        (Real.log (weightedSliceNorm w q (k · j)) : ℂ) +
      (-((q / 2 : ℝ) : ℂ) * (1 - z) + (((p - q) / 4 : ℝ) : ℂ) * z) *
        (Real.log (weightedSliceNorm v q (k i)) : ℂ)).re =
      Real.log ‖k i j‖ * (q - q / 2 * z.re) +
        Real.log (weightedSliceNorm w q (k · j)) * (-(q / 2) * (1 - z.re) + (p - q) / 4 * z.re) +
        Real.log (weightedSliceNorm v q (k i)) * (-(q / 2) * (1 - z.re) + (p - q) / 4 * z.re) := by
    simp [Complex.add_re, Complex.mul_re]; ring
  rw [hre, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hk_pos,
    ← Real.rpow_def_of_pos (weightedSliceNorm_pos hw q hne),
    ← Real.rpow_def_of_pos (weightedSliceNorm_pos hv q hne)]

private lemma opNorm_weightedMatrixCLM_russoKernelInterp_re_zero
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {p q : ℝ} (hq_pos : 0 < q) (k : I → J → ℂ) {z : ℂ} (hz0 : z.re = 0) :
    ‖weightedMatrixCLM w v (russoKernelInterp w v q p k z)‖ ≤ 1 := by
  let A : J → ℝ := fun j ↦ weightedSliceNorm w q (k · j)
  let B : I → ℝ := fun i ↦ weightedSliceNorm v q (k i)
  have hα0 : q - q / 2 * z.re = q := by rw [hz0]; ring
  have hβ0 : -(q / 2) * (1 - z.re) + (p - q) / 4 * z.re = -(q / 2) := by rw [hz0]; ring
  have hrpow_le : ∀ {x : ℝ}, 0 ≤ x → x ^ q * x ^ (-q) ≤ 1 := fun {x} hx ↦ by
    rcases hx.eq_or_lt with rfl | hpos
    · rw [Real.zero_rpow hq_pos.ne', zero_mul]; exact zero_le_one
    · rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg x), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have h_row : ∀ i, ‖(weightedMatrixCLM w v (russoKernelInterp w v q p k z) x).ofLp i‖ ^ 2 ≤
      ∑ j, w i * ‖k i j‖ ^ q * A j ^ (-q) * ‖x.ofLp j‖ ^ 2 := fun i ↦ by
    let u : J → ℝ := fun j ↦ Real.sqrt (v j * ‖k i j‖ ^ q) * B i ^ (-(q / 2))
    let t : J → ℝ := fun j ↦ Real.sqrt (w i * ‖k i j‖ ^ q) * A j ^ (-(q / 2)) * ‖x.ofLp j‖
    have h1 : ‖(weightedMatrixCLM w v (russoKernelInterp w v q p k z) x).ofLp i‖ ≤
        ∑ j, u j * t j := by
      rw [weightedMatrixCLM_ofLp_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hkj : k i j = 0
      · simp [u, t, russoKernelInterp, hkj, Real.zero_rpow hq_pos.ne']
      · rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          norm_russoKernelInterp_of_ne_zero hw hv p k z hkj, hα0, hβ0]
        change Real.sqrt (w i) * Real.sqrt (v j) *
          (‖k i j‖ ^ q * A j ^ (-(q / 2)) * B i ^ (-(q / 2))) * ‖x.ofLp j‖ ≤ u j * t j
        have h_sq : Real.sqrt (v j * ‖k i j‖ ^ q) * Real.sqrt (w i * ‖k i j‖ ^ q) =
            Real.sqrt (w i) * Real.sqrt (v j) * ‖k i j‖ ^ q := by
          rw [Real.sqrt_mul (hv j).le, Real.sqrt_mul (hw i).le]
          calc _ = Real.sqrt (w i) * Real.sqrt (v j) *
              (Real.sqrt (‖k i j‖ ^ q) * Real.sqrt (‖k i j‖ ^ q)) := by ring
            _ = _ := by rw [Real.mul_self_sqrt (Real.rpow_nonneg (norm_nonneg _) _)]
        refine le_of_eq ?_; dsimp only [u, t]
        calc _ = (Real.sqrt (w i) * Real.sqrt (v j) * ‖k i j‖ ^ q) *
            B i ^ (-(q / 2)) * A j ^ (-(q / 2)) * ‖x.ofLp j‖ := by ring
          _ = _ := by rw [← h_sq]; ring
    have hu_le : ∑ j, u j ^ 2 ≤ 1 := by
      rw [show ∑ j, u j ^ 2 = (∑ j, v j * ‖k i j‖ ^ q) * (B i ^ (-(q / 2))) ^ 2 by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [u]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hv j).le (Real.rpow_nonneg (norm_nonneg _) _))],
        ← weightedSliceNorm_rpow hv hq_pos (k i), ← Real.rpow_natCast (B i ^ _),
        ← Real.rpow_mul (weightedSliceNorm_nonneg hv q (k i)),
        show -(q / 2) * ((2 : ℕ) : ℝ) = -q by ring]
      exact hrpow_le (weightedSliceNorm_nonneg hv q (k i))
    have ht_eq : ∑ j, t j ^ 2 = ∑ j, w i * ‖k i j‖ ^ q * A j ^ (-q) * ‖x.ofLp j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [t]; rw [mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)),
          ← Real.rpow_natCast (A j ^ _), ← Real.rpow_mul (weightedSliceNorm_nonneg hw q (k · j)),
          show -(q / 2) * ((2 : ℕ) : ℝ) = -q by ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans <|
      (Finset.sum_mul_sq_le_sq_mul_sq _ u t).trans <|
        (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu_le).trans_eq ht_eq
  refine (Finset.sum_le_sum fun i _ ↦ h_row i).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show (∑ i, w i * ‖k i j‖ ^ q * A j ^ (-q) * ‖x.ofLp j‖ ^ 2) =
      (A j ^ q * A j ^ (-q)) * ‖x.ofLp j‖ ^ 2 by
    rw [weightedSliceNorm_rpow hw hq_pos (k · j), Finset.sum_mul, Finset.sum_mul]]
  exact mul_le_of_le_one_left (sq_nonneg _) (hrpow_le (weightedSliceNorm_nonneg hw q (k · j)))

private lemma sum_weighted_slice_rpow_le {α β : Type*} [Fintype α] [Fintype β]
    {wa : α → ℝ} (hwa : ∀ a, 0 < wa a) {vb : β → ℝ} (hvb : ∀ b, 0 < vb b)
    {p q : ℝ} (hq_pos : 0 < q) (F : α → β → ℂ) :
    ∑ x : α × β, (Real.sqrt (wa x.1 * vb x.2 * ‖F x.1 x.2‖ ^ q) *
        weightedSliceNorm wa q (F · x.2) ^ ((p - q) / 2)) ^ 2 ≤
      ∑ b, vb b * weightedSliceNorm wa q (F · b) ^ p := by
  let A : β → ℝ := fun b ↦ weightedSliceNorm wa q (F · b)
  rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : ∃ a, F a b ≠ 0
  · obtain ⟨a₀, ha₀⟩ := hb
    have hAb : 0 < A b := weightedSliceNorm_pos hwa q (f := (F · b)) ha₀
    rw [show (∑ a, (Real.sqrt (wa a * vb b * ‖F a b‖ ^ q) * A b ^ ((p - q) / 2)) ^ 2) =
        vb b * A b ^ (p - q) * ∑ a, wa a * ‖F a b‖ ^ q by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by have := hwa a; have := hvb b; positivity),
        ← Real.rpow_natCast (A b ^ _), ← Real.rpow_mul hAb.le,
        show (p - q) / 2 * ((2 : ℕ) : ℝ) = p - q by ring]; ring,
      ← weightedSliceNorm_rpow hwa hq_pos (F · b), mul_assoc, ← Real.rpow_add hAb, sub_add_cancel]
  · push Not at hb
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [hb a, Real.zero_rpow hq_pos.ne']]
    exact mul_nonneg (hvb b).le (Real.rpow_nonneg (weightedSliceNorm_nonneg hwa q (F · b)) _)

private lemma sum_norm_sq_weightedMatrixCLM_russoKernelInterp_re_one
    {I J ι : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype ι]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {p q : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q) (k : I → J → ℂ)
    (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ J)) {z : ℂ} (hz1 : z.re = 1) :
    ∑ r, ‖weightedMatrixCLM w v (russoKernelInterp w v q p k z) (e r)‖ ^ 2 ≤
      weightedMixedNorm w v q p k ^ (p / 2) *
        weightedMixedNorm v w q p (fun j i ↦ k i j) ^ (p / 2) := by
  let A : J → ℝ := fun j ↦ weightedSliceNorm w q (k · j)
  let B : I → ℝ := fun i ↦ weightedSliceNorm v q (k i)
  set N₁ := weightedMixedNorm w v q p k; set N₂ := weightedMixedNorm v w q p (fun j i ↦ k i j)
  have hN₁_nn := weightedMixedNorm_nonneg hw hv q p k
  have hN₂_nn := weightedMixedNorm_nonneg hv hw q p (fun j i ↦ k i j)
  rw [sum_norm_sq_weightedMatrixCLM_orthonormalBasis (fun i ↦ (hw i).le) (fun j ↦ (hv j).le)
    (russoKernelInterp w v q p k z) e]
  let f₁ : I × J → ℝ := fun x ↦
    Real.sqrt (w x.1 * v x.2 * ‖k x.1 x.2‖ ^ q) * A x.2 ^ ((p - q) / 2)
  let f₂ : I × J → ℝ := fun x ↦
    Real.sqrt (w x.1 * v x.2 * ‖k x.1 x.2‖ ^ q) * B x.1 ^ ((p - q) / 2)
  have h_rw : (∑ i, ∑ j, w i * v j * ‖russoKernelInterp w v q p k z i j‖ ^ 2) =
      ∑ x : I × J, f₁ x * f₂ x := by
    rw [← Fintype.sum_prod_type
      (f := fun x : I × J ↦ w x.1 * v x.2 * ‖russoKernelInterp w v q p k z x.1 x.2‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hne : k x.1 x.2 = 0
    · simp [f₁, russoKernelInterp, hne, Real.zero_rpow hq_pos.ne']
    · have hAj : 0 < A x.2 := weightedSliceNorm_pos hw q (f := (k · x.2)) hne
      have hBi : 0 < B x.1 := weightedSliceNorm_pos hv q hne
      have hk_pos : 0 < ‖k x.1 x.2‖ := norm_pos_iff.mpr hne
      rw [norm_russoKernelInterp_of_ne_zero hw hv p k z hne,
        show q - q / 2 * z.re = q / 2 by rw [hz1]; ring,
        show -(q / 2) * (1 - z.re) + (p - q) / 4 * z.re = (p - q) / 4 by rw [hz1]; ring]
      change w x.1 * v x.2 *
        (‖k x.1 x.2‖ ^ (q / 2) * A x.2 ^ ((p - q) / 4) * B x.1 ^ ((p - q) / 4)) ^ 2 = _
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hAj.le, ← Real.rpow_mul hBi.le,
        show q / 2 * ((2 : ℕ) : ℝ) = q by ring,
        show (p - q) / 4 * ((2 : ℕ) : ℝ) = (p - q) / 2 by ring]
      simp only [f₁, f₂]
      have hsqrt := Real.mul_self_sqrt (x := w x.1 * v x.2 * ‖k x.1 x.2‖ ^ q)
        (by have := hw x.1; have := hv x.2; positivity)
      calc _ = (Real.sqrt (w x.1 * v x.2 * ‖k x.1 x.2‖ ^ q) *
          Real.sqrt (w x.1 * v x.2 * ‖k x.1 x.2‖ ^ q)) *
          A x.2 ^ ((p - q) / 2) * B x.1 ^ ((p - q) / 2) := by rw [hsqrt]; ring
        _ = _ := by ring
  have h_sum_nn : 0 ≤ ∑ x : I × J, f₁ x * f₂ x := Finset.sum_nonneg fun x _ ↦ by
    by_cases h0 : k x.1 x.2 = 0
    · simp [f₁, h0, Real.zero_rpow hq_pos.ne']
    · have := weightedSliceNorm_pos hw q (f := (k · x.2)) h0
      have := weightedSliceNorm_pos hv q h0; dsimp only [f₁, f₂]; positivity
  rw [h_rw, ← sq_le_sq₀ h_sum_nn
    (mul_nonneg (Real.rpow_nonneg hN₁_nn _) (Real.rpow_nonneg hN₂_nn _))]
  refine (Finset.sum_mul_sq_le_sq_mul_sq univ f₁ f₂).trans ?_
  have hf₁_le : ∑ x : I × J, f₁ x ^ 2 ≤ N₁ ^ p :=
    (weightedMixedNorm_rpow hw hv q hp_pos k).symm ▸ sum_weighted_slice_rpow_le hw hv hq_pos k
  have hf₂_le : ∑ x : I × J, f₂ x ^ 2 ≤ N₂ ^ p := by
    rw [weightedMixedNorm_rpow hv hw q hp_pos (fun j i ↦ k i j)]
    refine (?_ : ∑ x : I × J, f₂ x ^ 2 = ∑ y : J × I,
        (Real.sqrt (v y.1 * w y.2 * ‖k y.2 y.1‖ ^ q) * B y.2 ^ ((p - q) / 2)) ^ 2).trans_le
      (sum_weighted_slice_rpow_le hv hw hq_pos (fun j i ↦ k i j))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [f₂]; rw [mul_comm (w i) (v j)]
  calc (∑ x : I × J, f₁ x ^ 2) * (∑ x : I × J, f₂ x ^ 2)
      ≤ N₁ ^ p * N₂ ^ p := mul_le_mul hf₁_le hf₂_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.rpow_nonneg hN₁_nn _)
    _ = (N₁ ^ (p / 2) * N₂ ^ (p / 2)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (N₁ ^ _), ← Real.rpow_natCast (N₂ ^ _),
            ← Real.rpow_mul hN₁_nn, ← Real.rpow_mul hN₂_nn,
            show p / 2 * ((2 : ℕ) : ℝ) = p by ring]

private lemma diffContOnCl_and_bddAbove_russoTrace {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {p q : ℝ} (k : I → J → ℂ) (S : ℝ) :
    let L := (weightedMatrixCLM w v k : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I)
    let d := Module.finrank ℂ (EuclideanSpace ℂ J)
    let σ : Fin d → ℝ := fun r ↦ L.singularValues r
    let Φ : ℂ → ℂ := fun z ↦ ∑ r : Fin d with 0 < σ r,
      Complex.exp ((p : ℂ) * (1 - z / 2) * (Real.log (σ r / S) : ℂ)) *
        ⟪L.leftSingularVector r,
          weightedMatrixCLM w v (russoKernelInterp w v q p k z) (L.rightSingularBasis r)⟫_ℂ
    DiffContOnCl ℂ Φ (verticalStrip 0 1) ∧ BddAbove ((norm ∘ Φ) '' verticalClosedStrip 0 1) := by
  classical
  intro L d σ Φ
  let kz := russoKernelInterp w v q p k
  let δ : ℂ → ℂ := fun z ↦ (p : ℂ) * (1 - z / 2)
  have hΦ_exp : ∀ z, Φ z = ∑ r : Fin d with 0 < σ r,
      Complex.exp (δ z * (Real.log (σ r / S) : ℂ)) * ∑ i, ∑ j,
        star ((L.leftSingularVector r).ofLp i) *
          ((((Real.sqrt (w i) * Real.sqrt (v j) : ℝ) : ℂ) * kz z i j) *
            (L.rightSingularBasis r).ofLp j) := fun z ↦
    Finset.sum_congr rfl fun r _ ↦ congrArg _ <| by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, mul_comm _ (star _),
        weightedMatrixCLM_ofLp_apply, Finset.mul_sum]
  have hkz_diff : ∀ i j, Differentiable ℂ (fun z ↦ kz z i j) := fun i j ↦ by
    by_cases h0 : k i j = 0
    · simp [kz, russoKernelInterp, h0]
    · simp only [kz, russoKernelInterp, h0, ↓reduceIte]; fun_prop
  have hΦ_diff : Differentiable ℂ Φ := by
    rw [funext hΦ_exp]
    refine Differentiable.fun_sum fun r _ ↦ Differentiable.mul (by fun_prop) ?_
    exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦ by
      have := hkz_diff i j; fun_prop
  have hkz_re : ∀ z i j, ‖kz z i j‖ = ‖kz (z.re : ℂ) i j‖ := fun z i j ↦ by
    by_cases h0 : k i j = 0
    · simp [kz, russoKernelInterp, h0]
    · simp [kz, russoKernelInterp, h0, Complex.norm_exp, Complex.add_re, Complex.mul_re]
  let ψ : ℝ → ℝ := fun t ↦ ∑ r : Fin d with 0 < σ r,
    Real.exp (p * (1 - t / 2) * Real.log (σ r / S)) * ∑ i, ∑ j,
      ‖(L.leftSingularVector r).ofLp i‖ *
        (Real.sqrt (w i) * Real.sqrt (v j) * ‖kz (t : ℂ) i j‖ * ‖(L.rightSingularBasis r).ofLp j‖)
  have hψ_cont : Continuous ψ := by
    have : ∀ i j, Continuous (fun z : ℂ ↦ kz z i j) := fun i j ↦ (hkz_diff i j).continuous
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 1) hψ_cont.continuousOn
  refine ⟨hΦ_diff.diffContOnCl, M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (?_ : ‖Φ z‖ ≤ ψ z.re).trans (hM ⟨z.re, ⟨hz.1, hz.2⟩, rfl⟩)
  rw [hΦ_exp z]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (δ z * (Real.log (σ r / S) : ℂ)).re =
    p * (1 - z.re / 2) * Real.log (σ r / S) by simp [δ, Complex.mul_re]]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_) (Real.exp_nonneg _)
  have := hw i; have := hv j
  rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hkz_re]

private lemma rpow_sum_singularValues_weightedMatrixCLM_le
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q) (k : I → J → ℂ) :
    let L := (weightedMatrixCLM w v k : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I)
    (∑ r : Fin (Module.finrank ℂ (EuclideanSpace ℂ J)), L.singularValues r ^ p) ^ (1 / p) ≤
      (weightedMixedNorm w v q p k *
        weightedMixedNorm v w q p (fun j i ↦ k i j)) ^ (1 / 2 : ℝ) := by
  classical
  intro L
  let d := Module.finrank ℂ (EuclideanSpace ℂ J)
  let σ : Fin d → ℝ := fun r ↦ L.singularValues r
  have hσ_nn : ∀ r, 0 ≤ σ r := fun r ↦ L.singularValues_nonneg r
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2; have hq_pos : 0 < q := hpq.symm.pos
  have hp_add_q : p + q = p * q := by
    have h := hpq.inv_add_inv_eq_one; field_simp [hp_pos.ne', hq_pos.ne'] at h; linarith
  set N₁ := weightedMixedNorm w v q p k; set N₂ := weightedMixedNorm v w q p (fun j i ↦ k i j)
  have hN₁_nn := weightedMixedNorm_nonneg hw hv q p k
  have hN₂_nn := weightedMixedNorm_nonneg hv hw q p (fun j i ↦ k i j)
  set S : ℝ := (∑ r : Fin d, σ r ^ p) ^ (1 / p)
  rcases le_or_gt S 0 with hS0 | hS_pos
  · exact hS0.trans (Real.rpow_nonneg (mul_nonneg hN₁_nn hN₂_nn) _)
  have hSp_pos : (∑ r : Fin d with 0 < σ r, σ r ^ p) = S ^ p := by
    rw [show S ^ p = ∑ r : Fin d, σ r ^ p by
      dsimp only [S]; rw [one_div, Real.rpow_inv_rpow
        (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hσ_nn r) _) hp_pos.ne']]
    exact Finset.sum_filter_of_ne fun r _ hne ↦
      (hσ_nn r).lt_of_ne' fun hr0 ↦ hne (by rw [hr0, Real.zero_rpow hp_pos.ne'])
  let kz := russoKernelInterp w v q p k
  let Φ : ℂ → ℂ := fun z ↦ ∑ r : Fin d with 0 < σ r,
    Complex.exp ((p : ℂ) * (1 - z / 2) * (Real.log (σ r / S) : ℂ)) *
      ⟪L.leftSingularVector r, weightedMatrixCLM w v (kz z) (L.rightSingularBasis r)⟫_ℂ
  obtain ⟨hΦ_dc, hΦ_bdd⟩ := diffContOnCl_and_bddAbove_russoTrace (q := q) hw hv k S
  have h_re0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖Φ z‖ ≤ 1 := fun z hz ↦ by
    have hz0 : z.re = 0 := hz
    have hop := opNorm_weightedMatrixCLM_russoKernelInterp_re_zero (p := p) hw hv hq_pos k hz0
    calc ‖Φ z‖ ≤ ∑ r : Fin d with 0 < σ r, (σ r / S) ^ p * 1 :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r hr ↦ by
            have hσr : 0 < σ r := (Finset.mem_filter.mp hr).2
            rw [norm_mul, Complex.norm_exp, show ((p : ℂ) * (1 - z / 2) *
              (Real.log (σ r / S) : ℂ)).re = Real.log (σ r / S) * p by
                simp [Complex.mul_re, hz0, mul_comm], ← Real.rpow_def_of_pos (div_pos hσr hS_pos)]
            gcongr; exact (norm_inner_le_norm _ _).trans <|
              (mul_le_mul (L.norm_leftSingularVector_le_one r) ((ContinuousLinearMap.le_opNorm
                _ _).trans (by rw [L.rightSingularBasis.norm_eq_one, mul_one]; exact hop))
                (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (∑ r : Fin d with 0 < σ r, σ r ^ p) / S ^ p := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [mul_one, Real.div_rpow (hσ_nn r) hS_pos.le]
      _ = 1 := by rw [hSp_pos, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
  have h_re1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖Φ z‖ ≤ N₁ ^ (p / 4) * N₂ ^ (p / 4) :=
    fun z hz ↦ by
    have hz1 : z.re = 1 := hz
    let s_pos : Finset (Fin d) := univ.filter fun r ↦ 0 < σ r
    let a_r : Fin d → ℝ := fun r ↦ (σ r / S) ^ (p / 2)
    let b_r : Fin d → ℝ := fun r ↦
      ‖⟪L.leftSingularVector r, weightedMatrixCLM w v (kz z) (L.rightSingularBasis r)⟫_ℂ‖
    have h1 : ‖Φ z‖ ≤ ∑ r ∈ s_pos, a_r r * b_r r :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r hr ↦ by
        have hσr : 0 < σ r := (Finset.mem_filter.mp hr).2
        rw [norm_mul, Complex.norm_exp, show ((p : ℂ) * (1 - z / 2) *
          (Real.log (σ r / S) : ℂ)).re = Real.log (σ r / S) * (p / 2) by
            simp [Complex.mul_re, hz1]; ring, ← Real.rpow_def_of_pos (div_pos hσr hS_pos)]
    have ha_sum : ∑ r ∈ s_pos, a_r r ^ 2 = 1 := by
      rw [show ∑ r ∈ s_pos, a_r r ^ 2 = ∑ r ∈ s_pos, σ r ^ p / S ^ p from
        Finset.sum_congr rfl fun r hr ↦ by
          have hσr : 0 < σ r := (Finset.mem_filter.mp hr).2
          dsimp only [a_r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hσr hS_pos).le,
            show p / 2 * ((2 : ℕ) : ℝ) = p by ring, Real.div_rpow hσr.le hS_pos.le],
        ← Finset.sum_div, hSp_pos, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    have hb_sum : ∑ r ∈ s_pos, b_r r ^ 2 ≤ N₁ ^ (p / 2) * N₂ ^ (p / 2) :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans <|
        (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
            (L.norm_leftSingularVector_le_one r) (norm_nonneg _)).trans_eq (one_mul _))) 2).trans
          (sum_norm_sq_weightedMatrixCLM_russoKernelInterp_re_one
            hw hv hp_pos hq_pos k L.rightSingularBasis hz1)
    rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hN₁_nn _) (Real.rpow_nonneg hN₂_nn _)),
      mul_pow, ← Real.rpow_natCast (N₁ ^ _), ← Real.rpow_natCast (N₂ ^ _),
      ← Real.rpow_mul hN₁_nn, ← Real.rpow_mul hN₂_nn,
      show p / 4 * ((2 : ℕ) : ℝ) = p / 2 by ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq s_pos a_r b_r).trans (by rw [ha_sum, one_mul]; exact hb_sum))
  let z₀ : ℂ := ((2 / p : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ verticalClosedStrip 0 1 :=
    ⟨by simp only [z₀, Complex.ofReal_re]; positivity,
     by simp only [z₀, Complex.ofReal_re]; rw [div_le_one hp_pos]; exact hp2⟩
  have hkz_z₀ : kz z₀ = k := by
    ext i j; by_cases h0 : k i j = 0
    · simp [kz, russoKernelInterp, h0]
    · have hk_pos : 0 < ‖k i j‖ := norm_pos_iff.mpr h0
      have hα_z₀ : (q : ℂ) - ((q / 2 : ℝ) : ℂ) * z₀ = 1 := by
        have hr : q - (q / 2) * (2 / p) = 1 := by field_simp [hp_pos.ne']; linarith [hp_add_q]
        dsimp only [z₀]; exact_mod_cast hr
      have hβ_z₀ : -((q / 2 : ℝ) : ℂ) * (1 - z₀) + (((p - q) / 4 : ℝ) : ℂ) * z₀ = 0 := by
        have hr : -(q / 2) * (1 - 2 / p) + ((p - q) / 4) * (2 / p) = 0 := by
          field_simp [hp_pos.ne']; linarith [hp_add_q]
        dsimp only [z₀]; exact_mod_cast hr
      simp only [kz, russoKernelInterp, h0, ↓reduceIte, hα_z₀, hβ_z₀, one_mul, zero_mul, add_zero,
        ← Complex.ofReal_exp, Real.exp_log hk_pos]
      exact div_mul_cancel₀ _ (by exact_mod_cast hk_pos.ne')
  have hΦ_z₀ : Φ z₀ = (S : ℂ) := by
    have hδ_z₀ : (p : ℂ) * (1 - z₀ / 2) = ((p - 1 : ℝ) : ℂ) := by
      have hr : p * (1 - (2 / p) / 2) = p - 1 := by field_simp [hp_pos.ne']
      dsimp only [z₀]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul]; exact congrArg Complex.ofReal hr
    rw [show Φ z₀ = ∑ r : Fin d with 0 < σ r, ((σ r ^ p / S ^ (p - 1) : ℝ) : ℂ) from
      Finset.sum_congr rfl fun r hr ↦ by
        have hσr : 0 < σ r := (Finset.mem_filter.mp hr).2
        have hσr' : L.singularValues r ≠ 0 := hσr.ne'
        have h_in : ⟪L.leftSingularVector r,
            weightedMatrixCLM w v (kz z₀) (L.rightSingularBasis r)⟫_ℂ = (σ r : ℂ) := by
          rw [hkz_z₀]
          change ⟪L.leftSingularVector r, L (L.rightSingularBasis r)⟫_ℂ = (L.singularValues r : ℂ)
          rw [L.apply_rightSingularBasis r, inner_smul_right, L.inner_leftSingularVector r r]
          simp [hσr']
        rw [h_in, hδ_z₀, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          show (p - 1) * Real.log (σ r / S) = Real.log (σ r / S) * (p - 1) by ring,
          ← Real.rpow_def_of_pos (div_pos hσr hS_pos), ← Complex.ofReal_mul,
          Real.div_rpow hσr.le hS_pos.le, div_mul_eq_mul_div, ← Real.rpow_add_one hσr.ne',
          sub_add_cancel],
      ← Complex.ofReal_sum, ← Finset.sum_div, hSp_pos]; congr 1
    rw [div_eq_iff (Real.rpow_pos_of_pos hS_pos (p - 1)).ne', mul_comm S _,
      ← Real.rpow_add_one hS_pos.ne', sub_add_cancel]
  have h_had := norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ hz₀_mem hΦ_dc hΦ_bdd h_re0 h_re1
  rw [hΦ_z₀, Complex.norm_real, Real.norm_of_nonneg hS_pos.le, Complex.ofReal_re, Real.one_rpow,
    one_mul, Real.mul_rpow (Real.rpow_nonneg hN₁_nn _) (Real.rpow_nonneg hN₂_nn _),
    ← Real.rpow_mul hN₁_nn, ← Real.rpow_mul hN₂_nn,
    show p / 4 * (2 / p) = 1 / 2 by field_simp [hp_pos.ne']; norm_num,
    ← Real.mul_rpow hN₁_nn hN₂_nn] at h_had
  exact h_had

/-- **Weighted finite-matrix Russo Hausdorff–Young inequality:** for positive weights `w` and `v`,
`2 ≤ p`, and `p.HolderConjugate q`, the Schatten `p`-gauge of `weightedMatrixCLM w v k` is bounded
by the geometric mean of the weighted `(q, p)` matrix norms of `k` and its transpose. -/
theorem gauge_schatten_weightedMatrixCLM_le
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q) (k : I → J → ℂ)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    let A : J → ℝ := fun j ↦ (∑ i, w i * ‖k i j‖ ^ q) ^ (1 / q)
    let B : I → ℝ := fun i ↦ (∑ j, v j * ‖k i j‖ ^ q) ^ (1 / q)
    (schatten ℂ p hp).gauge (weightedMatrixCLM w v k) ≤
      ENNReal.ofReal
        (((∑ j, v j * A j ^ p) ^ (1 / p) * (∑ i, w i * B i ^ p) ^ (1 / p)) ^ (1 / 2 : ℝ)) := by
  intro A B; have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  let M := weightedMatrixCLM w v k
  let L : EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ I := (M : EuclideanSpace ℂ J →ₗ[ℂ] _)
  let d := Module.finrank ℂ (EuclideanSpace ℂ J)
  have h_tsum : (∑' n, (M.singularValue n : ℝ≥0∞) ^ p) =
      ENNReal.ofReal (∑ r : Fin d, L.singularValues r ^ p) := by
    rw [tsum_eq_sum (s := range d) fun n hn ↦ by
      have hdn : d ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      have h0 : (M.singularValue n : ℝ≥0∞) = 0 := mod_cast NNReal.eq
        ((M.singularValue_eq_linearMap_singularValues n).trans (L.singularValues_of_finrank_le hdn))
      rw [h0, ENNReal.zero_rpow_of_pos hp_pos]]
    rw [ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun r : Fin d ↦ L.singularValues r ^ p)
      (fun r _ ↦ Real.rpow_nonneg (L.singularValues_nonneg r) _),
      ← Fin.sum_univ_eq_sum_range (fun n ↦ (M.singularValue n : ℝ≥0∞) ^ p) d]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (L.singularValues_nonneg r) hp_pos.le,
      ← M.singularValue_eq_linearMap_singularValues r, ENNReal.ofReal_coe_nnreal]
  have h_sum_nn : 0 ≤ ∑ r : Fin d, L.singularValues r ^ p :=
    Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (L.singularValues_nonneg r) _
  rw [gauge_schatten, h_tsum, ENNReal.ofReal_rpow_of_nonneg h_sum_nn (one_div_pos.mpr hp_pos).le]
  exact ENNReal.ofReal_le_ofReal (rpow_sum_singularValues_weightedMatrixCLM_le hw hv hp2 hpq k)

private lemma ofReal_weightedMixedNorm_eq {α β : Type*} [Fintype α] [Fintype β]
    {q p : ℝ} (hq_pos : 0 < q) (hp_pos : 0 < p)
    {wa : α → ℝ} {ma : α → ℝ≥0∞} (hwa : ∀ a, 0 < wa a) (hma : ∀ a, ENNReal.ofReal (wa a) = ma a)
    {vb : β → ℝ} {mb : β → ℝ≥0∞} (hvb : ∀ b, 0 < vb b) (hmb : ∀ b, ENNReal.ofReal (vb b) = mb b)
    (F : α → β → ℂ) :
    ENNReal.ofReal (weightedMixedNorm wa vb q p F) =
      (∑ b, mb b * ((∑ a, ma a * ‖F a b‖ₑ ^ q) ^ (1 / q)) ^ p) ^ (1 / p) := by
  unfold weightedMixedNorm weightedSliceNorm
  have h_in : ∀ b, 0 ≤ ∑ a, wa a * ‖F a b‖ ^ q := fun _ ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hwa a).le (Real.rpow_nonneg (norm_nonneg _) _)
  have h_out : 0 ≤ ∑ b, vb b * ((∑ a, wa a * ‖F a b‖ ^ q) ^ (1 / q)) ^ p :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hvb b).le
      (Real.rpow_nonneg (Real.rpow_nonneg (h_in b) _) _)
  rw [← ENNReal.ofReal_rpow_of_nonneg h_out (one_div_pos.mpr hp_pos).le]; congr 1
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg (hvb b).le
    (Real.rpow_nonneg (Real.rpow_nonneg (h_in b) _) _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ENNReal.ofReal_mul (hvb b).le, hmb b,
    ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (h_in b) _) hp_pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (h_in b) (one_div_pos.mpr hq_pos).le]; congr 3
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    mul_nonneg (hwa a).le (Real.rpow_nonneg (norm_nonneg _) _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_mul (hwa a).le, hma a,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]

private lemma ofReal_count_weightedMixedNorm_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {q p : ℝ} (hq_pos : 0 < q) (hp_pos : 0 < p) (F : α → β → ℂ) :
    ENNReal.ofReal (weightedMixedNorm (fun _ : α ↦ 1) (fun _ : β ↦ 1) q p F) =
      mixedKernelENorm Measure.count Measure.count q p F := by
  rw [ofReal_weightedMixedNorm_eq hq_pos hp_pos (fun _ ↦ zero_lt_one) (fun _ ↦ ENNReal.ofReal_one)
    (fun _ ↦ zero_lt_one) (fun _ ↦ ENNReal.ofReal_one) F, mixedKernelENorm_def, lintegral_fintype]
  simp_rw [lintegral_fintype, Measure.count_singleton, mul_one, one_mul,
    ← ENNReal.rpow_mul, one_div_mul_eq_div]

/-- **Unweighted finite-matrix Russo Hausdorff–Young inequality:** for any finite matrix
`K : Matrix I J ℂ`, `2 ≤ p`, and `p.HolderConjugate q`, the Schatten `p`-gauge of
`(Matrix.toEuclideanLin K).toContinuousLinearMap` is bounded by the geometric mean of the
counting-measure `(q, p)` mixed norms of `K` and `adjointKernel K`. -/
theorem gauge_schatten_toEuclideanLin_le
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q) (K : Matrix I J ℂ)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    (schatten ℂ p hp).gauge (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K)) ≤
      (mixedKernelENorm Measure.count Measure.count q p (fun i j ↦ K i j) *
        mixedKernelENorm Measure.count Measure.count q p (adjointKernel fun i j ↦ K i j)) ^
        (1 / 2 : ℝ) := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2; have hq_pos : 0 < q := hpq.symm.pos
  let k : I → J → ℂ := fun i j ↦ K i j
  rw [show LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K) =
      weightedMatrixCLM (fun _ : I ↦ 1) (fun _ : J ↦ 1) k by
    ext x i; simp [weightedMatrixCLM, k, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]]
  refine (gauge_schatten_weightedMatrixCLM_le (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
    hp2 hpq k hp).trans_eq ?_
  change ENNReal.ofReal ((weightedMixedNorm (fun _ ↦ 1) (fun _ ↦ 1) q p k *
      weightedMixedNorm (fun _ ↦ 1) (fun _ ↦ 1) q p (fun j i ↦ k i j)) ^ (1 / 2 : ℝ)) = _
  have hN₁_nn := weightedMixedNorm_nonneg (fun _ : I ↦ zero_lt_one) (fun _ : J ↦ zero_lt_one) q p k
  have hN₂_nn := weightedMixedNorm_nonneg (fun _ : J ↦ zero_lt_one) (fun _ : I ↦ zero_lt_one) q p
    (fun j i ↦ k i j)
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hN₁_nn hN₂_nn) (by norm_num),
    ENNReal.ofReal_mul hN₁_nn, show weightedMixedNorm (fun _ : J ↦ 1) (fun _ : I ↦ 1) q p
      (fun j i ↦ k i j) = weightedMixedNorm (fun _ : J ↦ 1) (fun _ : I ↦ 1) q p (adjointKernel k)
      by simp [weightedMixedNorm, weightedSliceNorm],
    ofReal_count_weightedMixedNorm_eq hq_pos hp_pos k,
    ofReal_count_weightedMixedNorm_eq hq_pos hp_pos (adjointKernel k)]

end FiniteMatrixRusso
end TauCeti.OperatorIdealFamily

/-! ### General integral-operator Russo Hausdorff–Young theorem -/
namespace MeasureTheory

section IntegralOperatorRusso
universe u_1 u_2
open TauCeti.OperatorIdealFamily

local instance instFiniteDimensionalSpanRange {H I : Type*} [AddCommGroup H] [Module ℂ H]
    [Finite I] (f : I → H) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range f)

private lemma mul_inv_setLIntegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hs_top : μ s ≠ ∞) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict s)) {r : ℝ} (hr : 1 < r) :
    μ s * ((μ s)⁻¹ * ∫⁻ x in s, f x ∂μ) ^ r ≤ ∫⁻ x in s, f x ^ r ∂μ := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr' : r.HolderConjugate r.conjExponent := .conjExponent hr
  have h_hold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hr' hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h_hold
  have h2 : (∫⁻ x in s, f x ∂μ) ^ r ≤ (∫⁻ x in s, f x ^ r ∂μ) * μ s ^ (r / r.conjExponent) :=
    (ENNReal.rpow_le_rpow h_hold hr_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div]
  have hexp : 1 + r / r.conjExponent = r := by
    have h := hr'.inv_add_inv_eq_one; field_simp [hr_pos.ne', hr'.symm.pos.ne'] at h ⊢; linarith
  have h_pow : μ s * μ s ^ (r / r.conjExponent) = μ s ^ r := by
    conv_lhs => arg 1; rw [← ENNReal.rpow_one (μ s)]
    rw [← ENNReal.rpow_add _ _ hs0 hs_top, hexp]
  have h_c : μ s ^ r * (μ s)⁻¹ ^ r = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_inv_cancel hs0 hs_top,
      ENNReal.one_rpow]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
  calc μ s * ((μ s)⁻¹ ^ r * (∫⁻ x in s, f x ∂μ) ^ r)
      ≤ μ s * ((μ s)⁻¹ ^ r * ((∫⁻ x in s, f x ^ r ∂μ) * μ s ^ (r / r.conjExponent))) := by gcongr
    _ = ((μ s * μ s ^ (r / r.conjExponent)) * (μ s)⁻¹ ^ r) * ∫⁻ x in s, f x ^ r ∂μ := by ring
    _ = ∫⁻ x in s, f x ^ r ∂μ := by rw [h_pow, h_c, one_mul]

private lemma disjointRect_mixedSum_le
    {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {F : X → Y → ℝ≥0∞} (hF : AEMeasurable (uncurry F) (μ.prod ν))
    {A : I → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hA_pos : ∀ i, μ (A i) ≠ 0) (hA_fin : ∀ i, μ (A i) ≠ ∞) (hA_disj : Pairwise (Disjoint on A))
    {B : J → Set Y} (hB : ∀ j, MeasurableSet (B j))
    (hB_pos : ∀ j, ν (B j) ≠ 0) (hB_fin : ∀ j, ν (B j) ≠ ∞) (hB_disj : Pairwise (Disjoint on B)) :
    let c : I → J → ℝ≥0∞ := fun i j ↦
      (μ (A i) * ν (B j))⁻¹ * ∫⁻ x in A i, ∫⁻ y in B j, F x y ∂ν ∂μ
    (∑ j, ν (B j) * ((∑ i, μ (A i) * c i j ^ q) ^ (1 / q)) ^ p) ^ (1 / p) ≤
      (∫⁻ y, (∫⁻ x, F x y ^ q ∂μ) ^ (p / q) ∂ν) ^ (1 / p) := by
  classical
  intro c; let F₀ : X → Y → ℝ≥0∞ := curry (hF.mk (uncurry F))
  have hF₀ : Measurable (uncurry F₀) := by simpa [F₀] using hF.measurable_mk
  have h_ae : ∀ᵐ z ∂μ.prod ν, uncurry F z = uncurry F₀ z := by
    filter_upwards [hF.ae_eq_mk] with z hz; simpa [F₀] using hz
  have hp1 : 1 < p := one_lt_two.trans_le hp2; have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  have hq1 : 1 < q := hpq.symm.lt; have hq_pos : 0 < q := hpq.symm.pos
  let G : I → Y → ℝ≥0∞ := fun i y ↦ (μ (A i))⁻¹ * ∫⁻ x in A i, F₀ x y ∂μ
  have hG_meas : ∀ i, Measurable (G i) := fun i ↦
    measurable_const.mul (hF₀.lintegral_prod_left' (μ := μ.restrict (A i)))
  let H : Y → ℝ≥0∞ := fun y ↦ (∫⁻ x, F₀ x y ^ q ∂μ) ^ (1 / q)
  have hH_meas : Measurable H := ((hF₀.pow_const q).lintegral_prod_left' (μ := μ)).pow_const (1 / q)
  have hc_eq : ∀ i j, c i j = (ν (B j))⁻¹ * ∫⁻ y in B j, G i y ∂ν := fun i j ↦ by
    have : IsFiniteMeasure (μ.restrict (A i)) := isFiniteMeasure_restrict.2 (hA_fin i)
    have : IsFiniteMeasure (ν.restrict (B j)) := isFiniteMeasure_restrict.2 (hB_fin j)
    have h_rect : ∀ᵐ z ∂(μ.restrict (A i)).prod (ν.restrict (B j)), uncurry F z = uncurry F₀ z :=
      Measure.prod_restrict (μ := μ) (ν := ν) (A i) (B j) ▸ ae_restrict_of_ae h_ae
    have h_sw : ∫⁻ x in A i, ∫⁻ y in B j, F x y ∂ν ∂μ = ∫⁻ x in A i, ∫⁻ y in B j, F₀ x y ∂ν ∂μ := by
      have h1 := lintegral_prod (μ := μ.restrict (A i)) (ν := ν.restrict (B j)) (uncurry F)
        (Measure.prod_restrict (μ := μ) (ν := ν) (A i) (B j) ▸ hF.restrict)
      have h2 := lintegral_prod (μ := μ.restrict (A i)) (ν := ν.restrict (B j)) (uncurry F₀)
        hF₀.aemeasurable
      simp only [uncurry_apply_pair] at h1 h2; rw [← h1, lintegral_congr_ae h_rect, h2]
    dsimp only [c, G]
    rw [h_sw, ENNReal.mul_inv (Or.inl (hA_pos i)) (Or.inl (hA_fin i)), mul_comm (μ (A i))⁻¹,
      mul_assoc, lintegral_lintegral_swap hF₀.aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hA_pos i))]
  have h_col : ∀ j, (∑ i, μ (A i) * c i j ^ q) ^ (1 / q) ≤ (ν (B j))⁻¹ * ∫⁻ y in B j, H y ∂ν :=
    fun j ↦ by
    rw [show (∑ i, μ (A i) * c i j ^ q) ^ (1 / q) =
        (ν (B j))⁻¹ * (∑ i, (∫⁻ y in B j, μ (A i) ^ (1 / q) * G i y ∂ν) ^ q) ^ (1 / q) by
      rw [show (∑ i, μ (A i) * c i j ^ q) =
          (ν (B j))⁻¹ ^ q * ∑ i, (∫⁻ y in B j, μ (A i) ^ (1 / q) * G i y ∂ν) ^ q by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc_eq i j, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          lintegral_const_mul _ (hG_meas i), ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]; ring,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]]
    gcongr; let _ : MeasurableSpace I := ⊤; have : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
    have : IsFiniteMeasure (ν.restrict (B j)) := isFiniteMeasure_restrict.2 (hB_fin j)
    let f : I → Y → ℝ≥0∞ := fun i y ↦ μ (A i) ^ (1 / q) * G i y
    have hf_meas : Measurable (uncurry f) := by
      rw [show uncurry f = fun p : I × Y ↦
        ∑ i' : I, if p.1 = i' then μ (A i') ^ (1 / q) * G i' p.2 else 0 by ext ⟨i, y⟩; simp [f]]
      exact Finset.measurable_sum univ fun i' _ ↦
        Measurable.ite (measurable_fst (measurableSet_singleton i'))
          (measurable_const.mul ((hG_meas i').comp measurable_snd)) measurable_const
    have hmink := TauCeti.lintegral_Lp_lintegral_le
      (μ := (Measure.count : Measure I)) (ν := ν.restrict (B j)) hf_meas.aemeasurable hq1.le
    simp_rw [lintegral_fintype, Measure.count_singleton, mul_one] at hmink
    refine hmink.trans (lintegral_mono fun y ↦ ?_); dsimp only [H]; gcongr
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      ((lintegral_biUnion_finset (fun i _ i' _ hii' ↦ hA_disj hii')
        (fun i _ ↦ hA i) _).symm.trans_le (setLIntegral_le_lintegral _ _))
    dsimp only [f, G]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    exact mul_inv_setLIntegral_rpow_le (hA_pos i) (hA_fin i)
      (hF₀.comp measurable_prodMk_right).aemeasurable hq1
  rw [show ∫⁻ y, (∫⁻ x, F x y ^ q ∂μ) ^ (p / q) ∂ν = ∫⁻ y, (∫⁻ x, F₀ x y ^ q ∂μ) ^ (p / q) ∂ν from
    lintegral_congr_ae <| (ae_ae_symm_of_ae_prod h_ae).mono fun y hy ↦ congrArg (· ^ (p / q)) <|
      lintegral_congr_ae <| hy.mono fun x hx ↦ by change F x y = F₀ x y at hx; dsimp only; rw [hx]]
  gcongr
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    ((lintegral_biUnion_finset (fun j _ j' _ hjj' ↦ hB_disj hjj')
      (fun j _ ↦ hB j) _).symm.trans_le (setLIntegral_le_lintegral _ _))
  exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (h_col j) hp_pos.le)).trans
    ((mul_inv_setLIntegral_rpow_le (hB_pos j) (hB_fin j) hH_meas.aemeasurable hp1).trans_eq
      (lintegral_congr fun y ↦ by dsimp only [H]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]))

private lemma orthonormal_normalizedIndicator {Z I : Type*} [MeasurableSpace Z] {π : Measure Z}
    {A : I → Set Z} (hA : ∀ i, MeasurableSet (A i))
    (hA_pos : ∀ i, π (A i) ≠ 0) (hA_fin : ∀ i, π (A i) ≠ ∞) (hA_disj : Pairwise (Disjoint on A)) :
    Orthonormal ℂ (fun i ↦
      ((Real.sqrt (π.real (A i)))⁻¹ : ℂ) • indicatorConstLp 2 (hA i) (hA_fin i) (1 : ℂ)) := by
  classical
  rw [orthonormal_iff_ite]; intro i₁ i₂
  simp only [inner_smul_left, inner_smul_right,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one, map_inv₀, Complex.conj_ofReal]
  by_cases h12 : i₁ = i₂
  · subst h12; simp only [Set.inter_self, ↓reduceIte]
    have hw : 0 < π.real (A i₁) := ENNReal.toReal_pos (hA_pos i₁) (hA_fin i₁)
    have hr : (Real.sqrt (π.real (A i₁)))⁻¹ * ((Real.sqrt (π.real (A i₁)))⁻¹ * π.real (A i₁)) = 1 :=
      by field_simp [(Real.sqrt_pos.mpr hw).ne']; exact (Real.sq_sqrt hw.le).symm
    simpa using congrArg Complex.ofReal hr
  · simp [h12, (hA_disj h12).inter_eq, measureReal_empty]

private lemma synthesisMapIsometry_comp_adjoint {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I] {e : I → H} (he : Orthonormal ℂ e) :
    he.synthesisMapIsometry.toContinuousLinearMap ∘L
        he.synthesisMapIsometry.toContinuousLinearMap.adjoint =
      (Submodule.span ℂ (Set.range e)).starProjection :=
  ContinuousLinearMap.ext fun u ↦ by
    change he.synthesisMapIsometry (he.synthesisMapIsometry.toContinuousLinearMap.adjoint u) = _
    rw [he.synthesisMapIsometry_apply, he.starProjection_apply_eq_sum rfl]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (he.synthesisMapIsometry.toContinuousLinearMap.adjoint u).ofLp i • e i = _
      rw [he.adjoint_synthesisMapIsometry_apply]

private lemma gauge_schatten_disjoint_indicator_le
    {X : Type u_1} {Y : Type u_2} {I : Type u_1} {J : Type u_2}
    [MeasurableSpace X] [MeasurableSpace Y] [Finite I] [Finite J]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {K : X → Y → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ (A : Set X) (hA : MeasurableSet A) (hA_fin : μ A ≠ ∞)
      (B : Set Y) (hB : MeasurableSet B) (hB_fin : ν B ≠ ∞),
      ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
        ∫ x in A, ∫ y in B, K x y ∂ν ∂μ)
    {A : I → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hA_pos : ∀ i, μ (A i) ≠ 0) (hA_fin : ∀ i, μ (A i) ≠ ∞) (hA_disj : Pairwise (Disjoint on A))
    {B : J → Set Y} (hB : ∀ j, MeasurableSet (B j))
    (hB_pos : ∀ j, ν (B j) ≠ 0) (hB_fin : ∀ j, ν (B j) ≠ ∞) (hB_disj : Pairwise (Disjoint on B))
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    let eA : I → Lp ℂ 2 μ := fun i ↦
      ((Real.sqrt (μ.real (A i)))⁻¹ : ℂ) • indicatorConstLp 2 (hA i) (hA_fin i) (1 : ℂ)
    let eB : J → Lp ℂ 2 ν := fun j ↦
      ((Real.sqrt (ν.real (B j)))⁻¹ : ℂ) • indicatorConstLp 2 (hB j) (hB_fin j) (1 : ℂ)
    (schatten ℂ p hp).gauge ((Submodule.span ℂ (Set.range eA)).starProjection ∘L T ∘L
        (Submodule.span ℂ (Set.range eB)).starProjection) ≤
      (mixedKernelENorm μ ν q p K * mixedKernelENorm ν μ q p (adjointKernel K)) ^ (1 / 2 : ℝ) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I; let _ : Fintype J := Fintype.ofFinite J
  intro eA eB
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2; have hq_pos : 0 < q := hpq.symm.pos
  let w : I → ℝ := fun i ↦ μ.real (A i); let v : J → ℝ := fun j ↦ ν.real (B j)
  have hw : ∀ i, 0 < w i := fun i ↦ ENNReal.toReal_pos (hA_pos i) (hA_fin i)
  have hv : ∀ j, 0 < v j := fun j ↦ ENNReal.toReal_pos (hB_pos j) (hB_fin j)
  have heA : Orthonormal ℂ eA := orthonormal_normalizedIndicator hA hA_pos hA_fin hA_disj
  have heB : Orthonormal ℂ eB := orthonormal_normalizedIndicator hB hB_pos hB_fin hB_disj
  let ΦA := heA.synthesisMapIsometry.toContinuousLinearMap
  let ΦB := heB.synthesisMapIsometry.toContinuousLinearMap
  let k : I → J → ℂ := fun i j ↦ (((w i * v j)⁻¹ : ℝ) : ℂ) * ∫ x in A i, ∫ y in B j, K x y ∂ν ∂μ
  have h_mat : ΦA.adjoint ∘L T ∘L ΦB = weightedMatrixCLM w v k := by
    ext x i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      weightedMatrixCLM_ofLp_apply]
    change (ΦA.adjoint (T (heB.synthesisMapIsometry x))) i = _
    rw [heA.adjoint_synthesisMapIsometry_apply, heB.synthesisMapIsometry_apply, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪eA i, T (x.ofLp j • eB j)⟫_ℂ = _
    simp only [eA, eB, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      hT (A i) (hA i) (hA_fin i) (B j) (hB j) (hB_fin j), k]
    have h_alg : ((Real.sqrt (μ.real (A i)))⁻¹ : ℂ) * (((Real.sqrt (ν.real (B j)))⁻¹ : ℂ) * 1) =
        ((Real.sqrt (μ.real (A i)) * Real.sqrt (ν.real (B j)) : ℝ) : ℂ) *
          (((μ.real (A i) * ν.real (B j))⁻¹ : ℝ) : ℂ) := by
      have hr : (Real.sqrt (w i))⁻¹ * (Real.sqrt (v j))⁻¹ =
          (Real.sqrt (w i) * Real.sqrt (v j)) * (w i * v j)⁻¹ := by
        have hwi := hw i; have hvj := hv j
        have := Real.mul_self_sqrt hwi.le; have := Real.mul_self_sqrt hvj.le
        field_simp [(Real.sqrt_pos.mpr hwi).ne', (Real.sqrt_pos.mpr hvj).ne', hwi.ne', hvj.ne']
        nlinarith
      simpa [w, v] using congrArg Complex.ofReal hr
    dsimp only [w, v]
    calc _ = (((Real.sqrt (μ.real (A i)))⁻¹ : ℂ) * (((Real.sqrt (ν.real (B j)))⁻¹ : ℂ) * 1)) *
        (∫ x in A i, ∫ y in B j, K x y ∂ν ∂μ) * x.ofLp j := by ring
      _ = _ := by rw [h_alg]; ring
  have h_proj : (Submodule.span ℂ (Set.range eA)).starProjection ∘L T ∘L
      (Submodule.span ℂ (Set.range eB)).starProjection =
      ΦA ∘L weightedMatrixCLM w v k ∘L ΦB.adjoint := by
    rw [← synthesisMapIsometry_comp_adjoint heA, ← synthesisMapIsometry_comp_adjoint heB, ← h_mat]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hΦB_le : ‖ΦB.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map ΦB).trans_le
    heB.synthesisMapIsometry.norm_toContinuousLinearMap_le
  refine (h_proj ▸ ((schatten ℂ p hp).gauge_comp_left_le_self
      heA.synthesisMapIsometry.norm_toContinuousLinearMap_le _).trans
      ((schatten ℂ p hp).gauge_comp_right_le_self _ hΦB_le)).trans
    ((gauge_schatten_weightedMatrixCLM_le hw hv hp2 hpq k hp).trans ?_)
  change ENNReal.ofReal ((weightedMixedNorm w v q p k *
    weightedMixedNorm v w q p (fun j i ↦ k i j)) ^ (1 / 2 : ℝ)) ≤ _
  have hN₁_nn := weightedMixedNorm_nonneg hw hv q p k
  have hN₂_nn := weightedMixedNorm_nonneg hv hw q p (fun j i ↦ k i j)
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hN₁_nn hN₂_nn) (by norm_num),
    ENNReal.ofReal_mul hN₁_nn]
  have h_w_eq : ∀ i, ENNReal.ofReal (w i) = μ (A i) := fun i ↦ ENNReal.ofReal_toReal (hA_fin i)
  have h_v_eq : ∀ j, ENNReal.ofReal (v j) = ν (B j) := fun j ↦ ENNReal.ofReal_toReal (hB_fin j)
  have hk_bd : ∀ i j, ‖k i j‖ₑ ≤
      (μ (A i) * ν (B j))⁻¹ * ∫⁻ x in A i, ∫⁻ y in B j, ‖K x y‖ₑ ∂ν ∂μ := fun i j ↦ by
    have hinv : ‖(((w i * v j)⁻¹ : ℝ) : ℂ)‖ₑ = (μ (A i) * ν (B j))⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos (hw i) (hv j)).le),
        ENNReal.ofReal_inv_of_pos (mul_pos (hw i) (hv j)), ENNReal.ofReal_mul (hw i).le,
        h_w_eq i, h_v_eq j]
    dsimp only [k]; rw [eNorm_mul, hinv]; gcongr
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _)
  have hk_bd_adj : ∀ i j, ‖k i j‖ₑ ≤
      (ν (B j) * μ (A i))⁻¹ * ∫⁻ y in B j, ∫⁻ x in A i, ‖adjointKernel K y x‖ₑ ∂μ ∂ν :=
    fun i j ↦ (hk_bd i j).trans_eq <| by
      have : IsFiniteMeasure (μ.restrict (A i)) := isFiniteMeasure_restrict.2 (hA_fin i)
      have : IsFiniteMeasure (ν.restrict (B j)) := isFiniteMeasure_restrict.2 (hB_fin j)
      rw [mul_comm (μ (A i)) (ν (B j)), lintegral_lintegral_swap
        (Measure.prod_restrict (μ := μ) (ν := ν) (A i) (B j) ▸ hK.eNorm.restrict)]
      simp only [enorm_adjointKernel]
  have hN₁_le : ENNReal.ofReal (weightedMixedNorm w v q p k) ≤ mixedKernelENorm μ ν q p K := by
    rw [ofReal_weightedMixedNorm_eq hq_pos hp_pos hw h_w_eq hv h_v_eq k]
    exact (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl <|
      ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl <|
        ENNReal.rpow_le_rpow (hk_bd i j) hq_pos.le) (one_div_pos.mpr hq_pos).le) hp_pos.le)
      (one_div_pos.mpr hp_pos).le).trans
      (disjointRect_mixedSum_le hp2 hpq hK.eNorm hA hA_pos hA_fin hA_disj hB hB_pos hB_fin hB_disj)
  have hN₂_le : ENNReal.ofReal (weightedMixedNorm v w q p (fun j i ↦ k i j)) ≤
      mixedKernelENorm ν μ q p (adjointKernel K) := by
    rw [ofReal_weightedMixedNorm_eq hq_pos hp_pos hv h_v_eq hw h_w_eq (fun j i ↦ k i j)]
    have hK_adj : AEMeasurable (uncurry fun y x ↦ ‖adjointKernel K y x‖ₑ) (ν.prod μ) := by
      rw [show (uncurry fun y x ↦ ‖adjointKernel K y x‖ₑ) =
        (uncurry fun x y ↦ ‖K x y‖ₑ) ∘ Prod.swap by ext ⟨y, x⟩; simp]
      exact hK.eNorm.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
    exact (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl <|
      ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl <|
        ENNReal.rpow_le_rpow (hk_bd_adj i j) hq_pos.le) (one_div_pos.mpr hq_pos).le) hp_pos.le)
      (one_div_pos.mpr hp_pos).le).trans
      (disjointRect_mixedSum_le hp2 hpq hK_adj hB hB_pos hB_fin hB_disj hA hA_pos hA_fin hA_disj)
  gcongr

private lemma exists_disjoint_indicator_span_approx
    {Z : Type u_1} [MeasurableSpace Z] {π : Measure Z}
    (U : Submodule ℂ (Lp ℂ 2 π)) [FiniteDimensional ℂ U] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Type u_1) (_ : Finite I) (A : I → Set Z) (hA : ∀ i, MeasurableSet (A i))
      (hA_fin : ∀ i, π (A i) ≠ ∞),
      (∀ i, π (A i) ≠ 0) ∧ Pairwise (Disjoint on A) ∧
      ‖(1 - (Submodule.span ℂ (Set.range fun i : I ↦
          ((Real.sqrt (π.real (A i)))⁻¹ : ℂ) •
            indicatorConstLp 2 (hA i) (hA_fin i) (1 : ℂ))).starProjection)
          ∘L U.starProjection‖ ≤ δ := by
  classical
  let d := Module.finrank ℂ U; let b : OrthonormalBasis (Fin d) ℂ U := stdOrthonormalBasis ℂ U
  let η : ℝ := δ / ((d : ℝ) + 1); have hη : 0 < η := div_pos hδ (by positivity)
  have hg_ex : ∀ r : Fin d, ∃ g : Lp.simpleFunc ℂ 2 π,
      ‖(b r : Lp ℂ 2 π) - (g : Lp ℂ 2 π)‖ < η := fun r ↦ by
    obtain ⟨u, hu_mem, hu_lt⟩ := Metric.mem_closure_iff.mp
      ((Lp.simpleFunc.dense (E := ℂ) (μ := π) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).closure_eq ▸
        Set.mem_univ (b r : Lp ℂ 2 π)) η hη
    rw [dist_eq_norm] at hu_lt; exact ⟨⟨u, hu_mem⟩, hu_lt⟩
  choose g hg_lt using hg_ex
  let φ : Fin d → SimpleFunc Z ℂ := fun r ↦ Lp.simpleFunc.toSimpleFunc (g r)
  let G : SimpleFunc Z (Fin d → ℂ) := ∑ r : Fin d, (φ r).map (Pi.single r)
  have hG_apply : ∀ z r, G z r = φ r z := fun z r ↦ by
    have hsum : ∀ s : Finset (Fin d), (∑ r' ∈ s, (φ r').map (Pi.single r')) z =
        ∑ r' ∈ s, ((φ r').map (Pi.single r')) z := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [show G z r = (∑ r' ∈ univ, (φ r').map (Pi.single r')) z r from rfl, hsum]
    simp [Finset.sum_apply, Pi.single_apply]
  have hG_fin : ∀ w : Fin d → ℂ, w ≠ 0 → π (G ⁻¹' {w}) ≠ ∞ := fun w hw ↦ by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw
    exact ((measure_mono fun z hz ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
        rw [← hG_apply z r₀, hz]).trans_lt <|
      (SimpleFunc.memLp_iff (by norm_num)).mp
        (Lp.simpleFunc.memLp (g r₀)) (w r₀) hr₀).ne
  let S₀ : Finset (Fin d → ℂ) := G.range.filter (· ≠ 0)
  let S : Finset (Fin d → ℂ) := G.range.filter fun w ↦ w ≠ 0 ∧ π (G ⁻¹' {w}) ≠ 0
  let I : Type u_1 := ULift.{u_1} S; let A : I → Set Z := fun i ↦ G ⁻¹' {i.down.val}
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ G.measurableSet_fiber i.down.val
  have hA_pos : ∀ i, π (A i) ≠ 0 := fun i ↦ (Finset.mem_filter.mp i.down.property).2.2
  have hA_fin : ∀ i, π (A i) ≠ ∞ :=
    fun i ↦ hG_fin i.down.val (Finset.mem_filter.mp i.down.property).2.1
  refine ⟨I, inferInstance, A, hA, hA_fin, hA_pos, fun i₁ i₂ h12 ↦ Set.disjoint_left.mpr
    fun z hz1 hz2 ↦ h12 <| ULift.ext <| Subtype.ext <|
      (Set.mem_singleton_iff.mp hz1).symm.trans (Set.mem_singleton_iff.mp hz2), ?_⟩
  set U_A := Submodule.span ℂ (Set.range fun i : I ↦
    ((Real.sqrt (π.real (A i)))⁻¹ : ℂ) • indicatorConstLp 2 (hA i) (hA_fin i) (1 : ℂ))
  let Q : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π := 1 - U_A.starProjection
  have hS₀_fin : ∀ w : S₀, π (G ⁻¹' {w.val}) ≠ ∞ :=
    fun w ↦ hG_fin w.val (Finset.mem_filter.mp w.property).2
  have hg_mem : ∀ r : Fin d, (g r : Lp ℂ 2 π) ∈ U_A := fun r ↦ by
    rw [TauCeti.eq_sum_indicatorConstLp_fiber (p := 2) (μ := π) (G := G) (φ := (· r)) (S := S₀)
      (fun z hz ↦ by
        have h0 : G z = 0 := by
          by_contra hne; exact hz (Finset.mem_filter.mpr ⟨G.mem_range_self z, hne⟩)
        simp [h0]) hS₀_fin
      ((Lp.simpleFunc.toSimpleFunc_eq_toFun (g r)).symm.trans
        (Eventually.of_forall fun z ↦ (hG_apply z r).symm))]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    by_cases hw0 : π (G ⁻¹' {w.val}) = 0
    · rw [show indicatorConstLp 2 (G.measurableSet_fiber w.val) (hS₀_fin w) (w.val r) = 0 by
        rw [← norm_eq_zero, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp [Measure.real, hw0]]; exact U_A.zero_mem
    · let i : I := ULift.up ⟨w.val, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp w.property).1, (Finset.mem_filter.mp w.property).2, hw0⟩⟩
      have h_pos : 0 < Real.sqrt (π.real (A i)) :=
        Real.sqrt_pos.mpr (ENNReal.toReal_pos (hA_pos i) (hA_fin i))
      rw [show indicatorConstLp 2 (G.measurableSet_fiber w.val) (hS₀_fin w) (w.val r) =
          (i.down.val r * (Real.sqrt (π.real (A i)) : ℂ)) •
            (((Real.sqrt (π.real (A i)))⁻¹ : ℂ) • indicatorConstLp 2 (hA i) (hA_fin i) 1) by
        change indicatorConstLp 2 (hA i) (hA_fin i) (i.down.val r) = _
        conv_lhs => rw [show i.down.val r = (i.down.val r : ℂ) • (1 : ℂ) from (mul_one _).symm]
        rw [TauCeti.indicatorConstLp_smul, smul_smul, mul_assoc, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, mul_inv_cancel₀ h_pos.ne', Complex.ofReal_one, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hQ_norm : ‖Q‖ ≤ 1 := by
    dsimp only [Q]; rw [← Submodule.starProjection_orthogonal']; exact U_Aᗮ.starProjection_norm_le
  have hb_err : ∀ r : Fin d, ‖Q (b r : Lp ℂ 2 π)‖ ≤ η := fun r ↦ by
    rw [show Q (b r : Lp ℂ 2 π) = Q ((b r : Lp ℂ 2 π) - (g r : Lp ℂ 2 π)) by
      rw [map_sub, show Q (g r) = 0 by
        simp [Q, Submodule.starProjection_eq_self_iff.mpr (hg_mem r)], sub_zero]]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hQ_norm)).trans (hg_lt r).le
  refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun x ↦ ?_
  have hU_sum : U.starProjection x = ∑ r : Fin d, ⟪(b r : Lp ℂ 2 π), x⟫_ℂ • (b r : Lp ℂ 2 π) := by
    have h_coe := congrArg (Subtype.val : U → Lp ℂ 2 π)
      (b.sum_repr ⟨U.starProjection x, U.starProjection_apply_mem x⟩).symm
    rw [Submodule.coe_sum] at h_coe; refine h_coe.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner,
      ← U.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (b r).property]
  change ‖Q (U.starProjection x)‖ ≤ δ * ‖x‖; rw [hU_sum, map_sum]
  calc ‖∑ r : Fin d, Q (⟪(b r : Lp ℂ 2 π), x⟫_ℂ • (b r : Lp ℂ 2 π))‖
      ≤ ∑ _r : Fin d, η * ‖x‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
          rw [map_smul, norm_smul]
          exact (mul_le_mul ((norm_inner_le_norm _ _).trans_eq
            (by rw [Submodule.norm_coe, b.norm_eq_one, one_mul])) (hb_err r)
            (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = ((d : ℝ) * η) * ‖x‖ := by simp [mul_assoc]
    _ ≤ δ * ‖x‖ := by
          gcongr; dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith

/-- **Russo's Hausdorff–Young theorem for integral operators:** let `(X, μ)` and `(Y, ν)` be
`SFinite` (in particular, `SigmaFinite`) measure spaces, `2 ≤ p`, and `p.HolderConjugate q`. If
`K : X → Y → ℂ` is `(μ.prod ν)`-a.e. strongly measurable and `T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ`
satisfies `⟪1_A, T 1_B⟫_ℂ = ∫ x in A, ∫ y in B, K x y ∂ν ∂μ` on all measurable sets `A ⊆ X`,
`B ⊆ Y` of finite measure, then
`(schatten ℂ p hp).gauge T ≤ (mixedKernelENorm μ ν q p K * mixedKernelENorm ν μ q p K*) ^ (1 / 2)`.
-/
theorem gauge_schatten_le_mixedKernelENorm
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {K : X → Y → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν))
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ (A : Set X) (hA : MeasurableSet A) (hA_fin : μ A ≠ ∞)
      (B : Set Y) (hB : MeasurableSet B) (hB_fin : ν B ≠ ∞),
      ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
        ∫ x in A, ∫ y in B, K x y ∂ν ∂μ)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    (schatten ℂ p hp).gauge T ≤
      (mixedKernelENorm μ ν q p K * mixedKernelENorm ν μ q p (adjointKernel K)) ^ (1 / 2 : ℝ) := by
  set R := (mixedKernelENorm μ ν q p K * mixedKernelENorm ν μ q p (adjointKernel K)) ^ (1 / 2 : ℝ)
  refine gauge_schatten_le_of_forall_finiteDimensional_starProjection hp T fun U _ V _ ↦ ?_
  let A₀ := U.starProjection ∘L T ∘L V.starProjection; refine not_lt.mp fun hlt ↦ ?_
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (lowerSemicontinuous_gauge_schatten p hp A₀ R hlt)
  let δ : ℝ := ε / (2 * (‖T‖ + 1))
  have hδ : 0 < δ := div_pos hε (by have := norm_nonneg T; positivity)
  obtain ⟨I, _, AX, hAX, hAX_fin, hAX_pos, hAX_disj, hUA_approx⟩ :=
    exists_disjoint_indicator_span_approx U hδ
  obtain ⟨J, _, BY, hBY, hBY_fin, hBY_pos, hBY_disj, hVB_approx⟩ :=
    exists_disjoint_indicator_span_approx V hδ
  let UA := Submodule.span ℂ (Set.range fun i : I ↦
    ((Real.sqrt (μ.real (AX i)))⁻¹ : ℂ) • indicatorConstLp 2 (hAX i) (hAX_fin i) (1 : ℂ))
  let VB := Submodule.span ℂ (Set.range fun j : J ↦
    ((Real.sqrt (ν.real (BY j)))⁻¹ : ℂ) • indicatorConstLp 2 (hBY j) (hBY_fin j) (1 : ℂ))
  let S := U.starProjection ∘L (UA.starProjection ∘L T ∘L VB.starProjection) ∘L V.starProjection
  have hS_gauge : (schatten ℂ p hp).gauge S ≤ R :=
    (((schatten ℂ p hp).gauge_comp_left_le_self U.starProjection_norm_le _).trans
      ((schatten ℂ p hp).gauge_comp_right_le_self _ V.starProjection_norm_le)).trans
      (gauge_schatten_disjoint_indicator_le hp2 hpq hK T hT
        hAX hAX_pos hAX_fin hAX_disj hBY hBY_pos hBY_fin hBY_disj hp)
  have hU_adj : ‖U.starProjection ∘L (1 - UA.starProjection)‖ ≤ δ := by
    rw [show U.starProjection ∘L (1 - UA.starProjection) =
        ((1 - UA.starProjection) ∘L U.starProjection).adjoint by
      rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
        (isSelfAdjoint_starProjection UA).adjoint_eq, (isSelfAdjoint_starProjection U).adjoint_eq],
      ContinuousLinearMap.adjoint.norm_map]; exact hUA_approx
  have hdist : dist S A₀ < ε := by
    rw [dist_comm, dist_eq_norm, show A₀ - S =
        (U.starProjection ∘L (1 - UA.starProjection)) ∘L T ∘L V.starProjection +
          U.starProjection ∘L UA.starProjection ∘L T ∘L
            ((1 - VB.starProjection) ∘L V.starProjection) from
      ContinuousLinearMap.ext fun x ↦ by simp [A₀, S, ContinuousLinearMap.comp_apply,
        sub_add_sub_cancel]]
    have h1 : ‖(U.starProjection ∘L (1 - UA.starProjection)) ∘L T ∘L V.starProjection‖ ≤
        δ * ‖T‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul hU_adj (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _) hδ.le).trans ?_
      simpa using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left V.starProjection_norm_le (norm_nonneg T)) hδ.le
    have h2 : ‖U.starProjection ∘L UA.starProjection ∘L T ∘L
        ((1 - VB.starProjection) ∘L V.starProjection)‖ ≤ ‖T‖ * δ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) U.starProjection_norm_le).trans <|
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            (mul_le_of_le_one_left (norm_nonneg _) UA.starProjection_norm_le).trans <|
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hVB_approx (norm_nonneg T))
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add h1 h2)) ?_
    calc δ * ‖T‖ + ‖T‖ * δ = 2 * ‖T‖ * (ε / (2 * (‖T‖ + 1))) := by dsimp only [δ]; ring
      _ < 2 * (‖T‖ + 1) * (ε / (2 * (‖T‖ + 1))) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by have := norm_nonneg T; positivity)
  exact not_le_of_gt (hball hdist) hS_gauge

end IntegralOperatorRusso

/-! ### Hankel-kernel Minkowski slice-measure bound and Schatten corollaries -/
section HankelKernel
open TauCeti.OperatorIdealFamily
variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]

/-- **Minkowski slice-measure bound for Hankel integral kernels:** on an additive commutative
measurable group `E` (in particular, any finite-dimensional real inner product space equipped with
`volume`) carrying a right-invariant `SFinite` measure `μ`, for `2 ≤ p`, `p.HolderConjugate q`,
`g : E → ℂ` measurable, and `Ω : Set E` measurable,
`mixedKernelENorm μ μ q p (fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y)` is bounded by
`(∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q)`. -/
theorem mixedKernelENorm_hankel_le {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {g : E → ℂ} (hg : Measurable g) {Ω : Set E} (hΩ : MeasurableSet Ω) :
    mixedKernelENorm μ μ q p (fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y) ≤
      (∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2; have hq_pos : 0 < q := hpq.symm.pos
  have hr1 : 1 ≤ p / q := (one_le_div hq_pos).mpr <| by
    have h := hpq.inv_add_inv_eq_one
    have hp_inv : p⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ hp_pos zero_lt_two).mpr hp2
    exact ((inv_le_inv₀ zero_lt_two hq_pos).mp (by linarith)).trans hp2
  let R : E → E → Prop := fun y z ↦ y ∈ Ω ∧ z - y ∈ Ω
  have hR : MeasurableSet {w : E × E | R w.1 w.2} :=
    (hΩ.preimage measurable_fst).inter (hΩ.preimage (measurable_snd.sub measurable_fst))
  have hslice : ∀ y : E, ∫⁻ x, ‖g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y‖ₑ ^ q ∂μ =
      ∫⁻ z in {z | R y z}, ‖g z‖ₑ ^ q ∂μ := fun y ↦ by
    let φ : E → ℝ≥0∞ := {z | R y z}.indicator fun z ↦ ‖g z‖ₑ ^ q
    have hpt : ∀ x, ‖g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y‖ₑ ^ q = φ (x + y) := fun x ↦ by
      by_cases h : x ∈ Ω ∧ y ∈ Ω
      · have hmem : x + y ∈ {z | R y z} := ⟨h.2, by simpa [add_sub_cancel_right] using h.1⟩
        simp [φ, h.1, h.2, Set.indicator_of_mem hmem]
      · have hnot : x + y ∉ {z | R y z} :=
          fun hm ↦ h ⟨by simpa [add_sub_cancel_right] using hm.2, hm.1⟩
        rcases not_and_or.mp h with hx | hy
        · simp [φ, hx, ENNReal.zero_rpow_of_pos hq_pos, Set.indicator_of_notMem hnot]
        · simp [φ, hy, ENNReal.zero_rpow_of_pos hq_pos, Set.indicator_of_notMem hnot]
    simp_rw [hpt]; rw [lintegral_add_right_eq_self φ y]
    exact lintegral_indicator (measurable_prodMk_left hR) _
  have hmink := TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := μ) (μ := μ) hR
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (hg.eNorm.pow_const q).aemeasurable hr1
  simp_rw [one_mul, ← hslice, inv_div] at hmink; rw [mixedKernelENorm_def]
  refine (ENNReal.rpow_le_rpow hmink (one_div_pos.mpr hp_pos).le).trans_eq ?_
  rw [← ENNReal.rpow_mul, show p / q * (1 / p) = 1 / q by field_simp [hp_pos.ne']]
  congr 1; refine lintegral_congr fun z ↦ ?_
  have hz_meas : MeasurableSet {y : E | R y z} := measurable_prodMk_right hR
  change ‖g z‖ₑ ^ q * (∫⁻ y, {y | R y z}.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μ) ^ (q / p) = _
  rw [lintegral_indicator_fun_one hz_meas]; rfl

/-- Same Minkowski slice-measure bound for the conjugate-transposed Hankel kernel `K*`. -/
theorem mixedKernelENorm_adjointKernel_hankel_le {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {g : E → ℂ} (hg : Measurable g) {Ω : Set E} (hΩ : MeasurableSet Ω) :
    mixedKernelENorm μ μ q p
        (adjointKernel fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y) ≤
      (∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q) := by
  rw [show mixedKernelENorm μ μ q p
      (adjointKernel fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y) =
      mixedKernelENorm μ μ q p (fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y) from
    congrArg (· ^ (1 / p)) <| lintegral_congr fun x ↦ congrArg (· ^ (p / q)) <|
      lintegral_congr fun y ↦ by
        rw [enorm_adjointKernel]; dsimp only; rw [add_comm y x, mul_right_comm (g (x + y))]]
  exact mixedKernelENorm_hankel_le hp2 hpq hg hΩ

/-- **Hankel-kernel Schatten Hausdorff–Young corollary:** any bounded operator
`T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` represented on finite-measure indicators by the Hankel kernel
`(x, y) ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y` (in particular, on `Lp ℂ 2 volume` for a
finite-dimensional real inner product space) has Schatten `p`-gauge at most
`(∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q)`. -/
theorem gauge_schatten_hankel_le {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {g : E → ℂ} (hg : Measurable g) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ (A : Set E) (hA : MeasurableSet A) (hA_fin : μ A ≠ ∞)
      (B : Set E) (hB : MeasurableSet B) (hB_fin : μ B ≠ ∞),
      ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
        ∫ x in A, ∫ y in B, g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y ∂μ ∂μ)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    (schatten ℂ p hp).gauge T ≤
      (∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q) := by
  have hK_meas : Measurable (uncurry fun x y ↦ g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y) :=
    ((hg.comp measurable_add).mul ((measurable_const.indicator hΩ).comp measurable_fst)).mul
      ((measurable_const.indicator hΩ).comp measurable_snd)
  refine (gauge_schatten_le_mixedKernelENorm hp2 hpq hK_meas.aestronglyMeasurable T hT hp).trans ?_
  exact (ENNReal.rpow_le_rpow (mul_le_mul' (mixedKernelENorm_hankel_le hp2 hpq hg hΩ)
    (mixedKernelENorm_adjointKernel_hankel_le hp2 hpq hg hΩ)) (by norm_num)).trans_eq <| by
      rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- Piecewise-`ite` variant of `MeasureTheory.gauge_schatten_hankel_le` for the kernel
`(x, y) ↦ if x ∈ Ω ∧ y ∈ Ω then g (x + y) else 0`. -/
theorem gauge_schatten_hankel_ite_le {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    {g : E → ℂ} (hg : Measurable g) {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : MeasurableSet Ω)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ (A : Set E) (hA : MeasurableSet A) (hA_fin : μ A ≠ ∞)
      (B : Set E) (hB : MeasurableSet B) (hB_fin : μ B ≠ ∞),
      ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
        ∫ x in A, ∫ y in B, (if x ∈ Ω ∧ y ∈ Ω then g (x + y) else 0) ∂μ ∂μ)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    (schatten ℂ p hp).gauge T ≤
      (∫⁻ z, ‖g z‖ₑ ^ q * μ (Ω ∩ {y | z - y ∈ Ω}) ^ (q / p) ∂μ) ^ (1 / q) := by
  have hpt : ∀ x y, (if x ∈ Ω ∧ y ∈ Ω then g (x + y) else 0) =
      g (x + y) * Ω.indicator 1 x * Ω.indicator 1 y := fun x y ↦ by
    by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω <;> simp [hx, hy]
  simp_rw [hpt] at hT; exact gauge_schatten_hankel_le hp2 hpq hg hΩ T hT hp

end HankelKernel

/-! ### Non-vacuity and sharpness witness -/
section SharpnessWitness
open TauCeti.OperatorIdealFamily

/-- **Non-vacuity and sharpness of Russo's Hausdorff–Young theorem:** for every `2 ≤ p` with Hölder
conjugate `q`, the rank-one integral operator on `L²(ℝ, volume)` with kernel
`K x y = (Set.Icc 0 1).indicator 1 x * (Set.Icc 0 1).indicator 1 y` is nonzero and attains exact
equality `(schatten ℂ p hp).gauge T = 1 = (mixedKernelENorm ... K * mixedKernelENorm ... K*)^(1/2)`.
-/
theorem exists_unitIcc_rankOne_russo_sharp {p q : ℝ} (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q)
    (hp : 1 ≤ p := one_le_two.trans hp2) :
    ∃ (K : ℝ → ℝ → ℂ) (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      T ≠ 0 ∧ AEStronglyMeasurable (uncurry K) ((volume : Measure ℝ).prod volume) ∧
      (∀ (A : Set ℝ) (hA : MeasurableSet A) (hA_fin : volume A ≠ ∞)
        (B : Set ℝ) (hB : MeasurableSet B) (hB_fin : volume B ≠ ∞),
        ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
          ∫ x in A, ∫ y in B, K x y ∂volume ∂volume) ∧
      (schatten ℂ p hp).gauge T = 1 ∧
      (mixedKernelENorm volume volume q p K *
        mixedKernelENorm volume volume q p (adjointKernel K)) ^ (1 / 2 : ℝ) = 1 := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2; have hq_pos : 0 < q := hpq.symm.pos
  let I₀ : Set ℝ := Set.Icc 0 1; have hI₀ : MeasurableSet I₀ := measurableSet_Icc
  have hI₀_vol : volume I₀ = 1 := by simp [I₀, Real.volume_Icc]
  have hI₀_fin : volume I₀ ≠ ∞ := by simp [hI₀_vol]
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hI₀ hI₀_fin (1 : ℂ)
  let K : ℝ → ℝ → ℂ := fun x y ↦ I₀.indicator 1 x * I₀.indicator 1 y
  let T := InnerProductSpace.rankOne ℂ u₀ u₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp [Measure.real, hI₀_vol]
  have hT_norm : ‖T‖ = 1 := by simp [T, hu₀_norm]
  have hK_meas : AEStronglyMeasurable (uncurry K) ((volume : Measure ℝ).prod volume) :=
    (((measurable_const.indicator hI₀).comp measurable_fst).mul
      ((measurable_const.indicator hI₀).comp measurable_snd)).aestronglyMeasurable
  have hT_rep : ∀ (A : Set ℝ) (hA : MeasurableSet A) (hA_fin : volume A ≠ ∞)
      (B : Set ℝ) (hB : MeasurableSet B) (hB_fin : volume B ≠ ∞),
      ⟪indicatorConstLp 2 hA hA_fin (1 : ℂ), T (indicatorConstLp 2 hB hB_fin (1 : ℂ))⟫_ℂ =
        ∫ x in A, ∫ y in B, K x y ∂volume ∂volume := fun A _ _ B _ _ ↦ by
    have h_ind_int : ∀ S : Set ℝ,
        ∫ x in S, I₀.indicator (1 : ℝ → ℂ) x ∂volume = (volume.real (S ∩ I₀) : ℂ) := fun S ↦ by
      rw [setIntegral_indicator hI₀]; simp
    simp only [T, u₀, InnerProductSpace.rankOne_apply, inner_smul_right,
      L2.inner_indicatorConstLp_one_indicatorConstLp_one, K]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [h_ind_int A, h_ind_int B, Set.inter_comm I₀ B]; exact mul_comm _ _
  have hK_norm : mixedKernelENorm volume volume q p K = 1 := by
    rw [mixedKernelENorm_def]
    have h_in : ∀ y : ℝ, (∫⁻ x, ‖K x y‖ₑ ^ q ∂volume) ^ (p / q) =
        I₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hy : y ∈ I₀
      · rw [show (fun x ↦ ‖K x y‖ₑ ^ q) = I₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) by
          ext x; by_cases hx : x ∈ I₀ <;> simp [K, hy, hx, ENNReal.zero_rpow_of_pos hq_pos]]
        rw [lintegral_indicator_fun_one hI₀, hI₀_vol, ENNReal.one_rpow, Set.indicator_of_mem hy]
      · simp [K, hy, ENNReal.zero_rpow_of_pos hq_pos,
          ENNReal.zero_rpow_of_pos (div_pos hp_pos hq_pos)]
    simp_rw [h_in]; rw [lintegral_indicator_fun_one hI₀, hI₀_vol, ENNReal.one_rpow]
  have hR_one : (mixedKernelENorm volume volume q p K *
      mixedKernelENorm volume volume q p (adjointKernel K)) ^ (1 / 2 : ℝ) = 1 := by
    rw [show adjointKernel K = K by
      ext y x; by_cases hx : x ∈ I₀ <;> by_cases hy : y ∈ I₀ <;> simp [adjointKernel, K, hx, hy],
      hK_norm, mul_one, ENNReal.one_rpow]
  have hT_ge : 1 ≤ (schatten ℂ p hp).gauge T := by
    have henorm : ‖T‖ₑ = 1 := by rw [← ofReal_norm, hT_norm, ENNReal.ofReal_one]
    exact henorm ▸ (schatten ℂ p hp).enorm_le_gauge T
  exact ⟨K, T, fun h0 ↦ by simp [h0] at hT_norm, hK_meas, hT_rep,
    le_antisymm (hR_one ▸ gauge_schatten_le_mixedKernelENorm hp2 hpq hK_meas T hT_rep hp) hT_ge,
    hR_one⟩

end SharpnessWitness
end MeasureTheory
end
