module

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.TailBound
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Exact Hilbert–Schmidt Kernels, Bessel Multipliers, and Elementary Cwikel Bounds

Exact Hilbert–Schmidt norms for $L^2$-kernel integral operators and spatially localized Fourier
multipliers, together with the elementary frequency-splitting Cwikel weak-Schatten singular-value
bounds for homogeneous-decay and Bessel symbols on finite-dimensional Euclidean spaces.

## Main declarations

- `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite`,
  `MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite`:
  exact Hilbert–Schmidt energy and norm
  $\|\mathcal{T}_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \nu)}$ of $L^2$-kernel integral
  operators.
- `MeasureTheory.Lp.indicatorMulCLM`: spatial multiplication operator $\mathbf{1}_S$ on
  $L^2(\mu, F)$.
- `MeasureTheory.Lp.besselSymbol`, `MeasureTheory.Lp.besselMultiplierCLM`: the Bessel symbol
  $\langle \xi \rangle^{-s} = (1 + \|\xi\|^2)^{-s/2} \in L^\infty(E)$ and multiplier
  $\langle D \rangle^{-s}$.
- `MeasureTheory.Lp.hilbertSchmidtEnergy_indicatorMulCLM_comp_fourierMultiplierCLM`,
  `MeasureTheory.Lp.sq_hilbertSchmidtNorm_indicatorMulCLM_comp_fourierMultiplierCLM`: Plancherel–
  Hilbert–Schmidt identity
  $\|\mathbf{1}_S \circ T_m\|_{\mathrm{HS}}^2 = \mathrm{vol}(S) \int_E \|m(\xi)\|^2\,d\xi$.
- `MeasureTheory.Lp.cwikelConstant`,
  `MeasureTheory.Lp.mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le`,
  `MeasureTheory.Lp.mul_singularValue_indicatorMulCLM_comp_besselMultiplierCLM_le`,
  `MeasureTheory.Lp.mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le_of_compl_ball`:
  elementary Cwikel singular-value bounds for homogeneous-decay, Bessel, and asymptotically
  decaying symbols.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal FourierTransform
  InnerProduct InnerProductSpace NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section ExactHilbertSchmidtIntegral

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem inner_star_Lp_eq (u w : Lp 𝕜 2 ν) : ⟪star u, star w⟫_𝕜 = ⟪w, u⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ((Lp.coeFn_star u).mp ((Lp.coeFn_star w).mono fun y hyw hyu ↦ ?_))
  simp only [hyu, hyw, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

private def hilbertBasisStar {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) :
    HilbertBasis ι 𝕜 (Lp 𝕜 2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i : ι ↦ star (b i))
    (by
      classical
      refine orthonormal_iff_ite.2 fun i j ↦ ?_
      rw [inner_star_Lp_eq, orthonormal_iff_ite.1 b.orthonormal j i]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h])
    (by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hstar : ∀ i : ι, ⟪b i, star u⟫_𝕜 = 0 := fun i ↦ by
        have h0 := (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨i, rfl⟩)
        have hiso := (inner_star_Lp_eq (star u) (b i)).symm
        rw [star_star] at hiso
        exact hiso.trans h0
      have hrepr : b.repr (star u) = 0 := by
        ext i; rw [b.repr_apply_apply, hstar i]; rfl
      simpa using congrArg star (b.repr.injective (by simpa using hrepr)))

private theorem inner_hilbertSchmidtIntegralCLM_eq_inner_prodMul [SFinite μ] [SFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) (v : Lp 𝕜 2 μ) (u : Lp 𝕜 2 ν) :
    ⟪v, hilbertSchmidtIntegralCLM K u⟫_𝕜 = ⟪Lp.prodMul v (star u), K⟫_𝕜 := by
  rw [inner_hilbertSchmidtIntegralCLM_right, L2.inner_def]
  have hstar_ae : ((star u : Lp 𝕜 2 ν) : β → 𝕜) =ᵐ[ν] fun y ↦ starRingEnd 𝕜 (u y) :=
    (Lp.coeFn_star u).mono fun y hy ↦ by rw [hy, Pi.star_apply, RCLike.star_def]
  have hsnd := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae_eq_comp hstar_ae)
  refine (integral_congr_ae ?_).symm
  filter_upwards [Lp.coeFn_prodMul v (star u), hsnd] with p hp1 hp2
  have hp2' : star u p.2 = starRingEnd 𝕜 (u p.2) := hp2
  change inner 𝕜 (Lp.prodMul v (star u) p) (K p) = starRingEnd 𝕜 (v p.1) * K p * u p.2
  rw [hp1, hp2', RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- **Exact Hilbert–Schmidt energy of $L^2$-kernel integral operators**: for $\sigma$-finite
measures $\mu, \nu$, every Hilbert basis $b$ of $L^2(\nu)$, and every kernel
$K \in L^2(\mu \otimes \nu)$, $E_b(\mathcal{T}_K) = \|K\|_{L^2(\mu \otimes \nu)}^2$. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite
    [SigmaFinite μ] [SigmaFinite ν]
    {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  obtain ⟨κ, ⟨c⟩⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  rw [hilbertSchmidtEnergy_eq_tsum_tsum _ b c]
  have hterm : ∀ i j, ‖⟪c j, hilbertSchmidtIntegralCLM K (b i)⟫_𝕜‖ₑ ^ 2 =
      ‖⟪(c.prod (hilbertBasisStar b)) (j, i), K⟫_𝕜‖ₑ ^ 2 := fun i j ↦ by
    simp [HilbertBasis.prod_apply, hilbertBasisStar,
      inner_hilbertSchmidtIntegralCLM_eq_inner_prodMul]
  simp_rw [hterm]
  rw [tsum_comm, ← tsum_prod, (c.prod (hilbertBasisStar b)).tsum_eNorm_inner_sq K]

/-- **Exact Hilbert–Schmidt norm of $L^2$-kernel integral operators**: for $\sigma$-finite
measures $\mu, \nu$ and $K \in L^2(\mu \otimes \nu)$,
$\|\mathcal{T}_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \nu)}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite
    [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite b K,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg K), ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg K)]

end ExactHilbertSchmidtIntegral

end MeasureTheory

namespace MeasureTheory.Lp

section IndicatorMul

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Multiplication operator $\mathbf{1}_S \colon L^2(\mu, F) \to L^2(\mu, F)$ by the indicator
of a measurable set $S \subseteq \alpha$. -/
def indicatorMulCLM (S : Set α) (hS : MeasurableSet S) : Lp F 2 μ →L[ℂ] Lp F 2 μ :=
  multiplicationOperator (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator μ ℝ S hS))

theorem indicatorMulCLM_def (S : Set α) (hS : MeasurableSet S) :
    indicatorMulCLM (μ := μ) (F := F) S hS =
      multiplicationOperator (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator μ ℝ S hS)) := by
  rw [indicatorMulCLM]

theorem coeFn_indicatorMulCLM {S : Set α} (hS : MeasurableSet S) (f : Lp F 2 μ) :
    indicatorMulCLM S hS f =ᵐ[μ] S.indicator f := by
  rw [indicatorMulCLM_def]
  filter_upwards [multiplicationOperator_ae
      (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator μ ℝ S hS)) f,
    Complex.ofRealCLM.coeFn_compLp (TauCeti.linftyIndicator μ ℝ S hS),
    TauCeti.coeFn_linftyIndicator (μ := μ) (R := ℝ) hS] with x hmul hre hind
  rw [hmul, hre, Complex.ofRealCLM_apply, hind]; by_cases hx : x ∈ S <;> simp [hx]

theorem indicatorMulCLM_of_measure_eq_zero {S : Set α} (hS : MeasurableSet S) (h0 : μ S = 0) :
    indicatorMulCLM (μ := μ) (F := F) S hS = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hS f, measure_eq_zero_iff_ae_notMem.mp h0,
    Lp.coeFn_zero F 2 μ] with x hx hnot hzero
  rw [hx, Set.indicator_of_notMem hnot, zero_apply, hzero, Pi.zero_apply]

@[simp, grind =]
theorem indicatorMulCLM_empty :
    indicatorMulCLM (μ := μ) (F := F) ∅ MeasurableSet.empty = 0 :=
  indicatorMulCLM_of_measure_eq_zero MeasurableSet.empty measure_empty

@[simp, grind =]
theorem indicatorMulCLM_univ :
    indicatorMulCLM (μ := μ) (F := F) Set.univ MeasurableSet.univ =
      ContinuousLinearMap.id ℂ (Lp F 2 μ) := by
  ext f; filter_upwards [coeFn_indicatorMulCLM (μ := μ) (F := F) MeasurableSet.univ f] with x hx
  simp [hx]

theorem norm_indicatorMulCLM_apply_le {S : Set α} (hS : MeasurableSet S) (f : Lp F 2 μ) :
    ‖indicatorMulCLM S hS f‖ ≤ ‖f‖ :=
  Lp.norm_le_norm_of_ae_le ((coeFn_indicatorMulCLM hS f).mono fun x hx ↦
    hx ▸ norm_indicator_le_norm_self f x)

theorem norm_indicatorMulCLM_le {S : Set α} (hS : MeasurableSet S) :
    ‖indicatorMulCLM (μ := μ) (F := F) S hS‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun f ↦ by simpa using norm_indicatorMulCLM_apply_le hS f

@[simp, grind =]
theorem indicatorMulCLM_comp_self {S : Set α} (hS : MeasurableSet S) :
    indicatorMulCLM (μ := μ) (F := F) S hS ∘L indicatorMulCLM S hS = indicatorMulCLM S hS := by
  ext f; filter_upwards [coeFn_indicatorMulCLM hS (indicatorMulCLM S hS f),
    coeFn_indicatorMulCLM hS f] with x hx1 hx2
  by_cases hx : x ∈ S <;> simp [hx1, hx2, hx]

theorem adjoint_indicatorMulCLM {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {S : Set α} (hS : MeasurableSet S) :
    (indicatorMulCLM (μ := μ) (F := G) S hS)† = indicatorMulCLM S hS := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ((coeFn_indicatorMulCLM hS f).mp ((coeFn_indicatorMulCLM hS g).mono
    fun x hg hf ↦ by by_cases hx : x ∈ S <;> simp [hf, hg, hx]))

end IndicatorMul

section BesselAndCwikel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Essential boundedness of the Bessel symbol $\langle \xi \rangle^{-s}$ for $s \ge 0$ (and $0$
for $s < 0$). -/
theorem memLp_top_besselSymbolFun (s : ℝ) :
    MemLp (fun ξ : E ↦ if 0 ≤ s then (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) else 0) ∞
      (volume : Measure E) := by
  by_cases hs : 0 ≤ s
  · refine memLp_top_of_bound ?_ 1 (.of_forall fun ξ ↦ ?_)
    · have hc : Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne')
      simpa [hs] using hc.aestronglyMeasurable
    · have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖ξ‖)
      simp only [hs, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  · simp [hs]

variable (E) in
/-- Symbol $\langle \xi \rangle^{-s} = (1 + \|\xi\|^2)^{-s/2} \in L^\infty(E)$ of the Bessel
potential of order $-s$ for $s \ge 0$ (and $0$ for $s < 0$). -/
def besselSymbol (s : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_besselSymbolFun (E := E) s).toLp
    (fun ξ : E ↦ if 0 ≤ s then (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) else 0)

theorem besselSymbol_def (s : ℝ) :
    besselSymbol E s = (memLp_top_besselSymbolFun (E := E) s).toLp
      (fun ξ : E ↦ if 0 ≤ s then (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) else 0) := by
  rw [besselSymbol]

theorem coeFn_besselSymbol_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    besselSymbol E s =ᵐ[volume] fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) :=
  (memLp_top_besselSymbolFun (E := E) s).coeFn_toLp.mono fun _ hξ ↦ by
    simpa [besselSymbol_def, hs] using hξ

@[simp, grind =]
theorem besselSymbol_of_neg {s : ℝ} (hs : s < 0) : besselSymbol E s = 0 := by
  refine Lp.ext ?_
  filter_upwards [(memLp_top_besselSymbolFun (E := E) s).coeFn_toLp,
    Lp.coeFn_zero ℂ ∞ (volume : Measure E)] with ξ hξ h0
  rw [besselSymbol_def, hξ, h0]; simp [not_le.mpr hs]

theorem norm_besselSymbol_le (s : ℝ) : ‖besselSymbol E s‖ ≤ 1 := by
  by_cases hs : 0 ≤ s
  · refine Lp.norm_le_of_ae_bound_top zero_le_one
      ((coeFn_besselSymbol_of_nonneg hs).mono fun ξ hξ ↦ ?_)
    have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖ξ‖)
    rw [hξ, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
  · simp [besselSymbol_of_neg (not_le.mp hs)]

variable (F) in
/-- The **Bessel Fourier multiplier**
$\langle D \rangle^{-s} = \mathcal{F}^{-1}(1 + \|\xi\|^2)^{-s/2}\mathcal{F}$
on $L^2(E, F)$ for $s \ge 0$ (and $0$ for $s < 0$). -/
def besselMultiplierCLM (s : ℝ) : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  fourierMultiplierCLM F (besselSymbol E s)

theorem besselMultiplierCLM_def (s : ℝ) :
    besselMultiplierCLM (E := E) F s = fourierMultiplierCLM F (besselSymbol E s) := by
  rw [besselMultiplierCLM]

@[simp, grind =]
theorem fourier_besselMultiplierCLM (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (besselMultiplierCLM F s f) = (besselSymbol E s • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  rw [besselMultiplierCLM_def, fourier_fourierMultiplierCLM]

@[simp, grind =]
theorem besselMultiplierCLM_of_neg {s : ℝ} (hs : s < 0) :
    besselMultiplierCLM (E := E) F s = 0 := by simp [besselMultiplierCLM_def, hs]

@[simp, grind =]
theorem besselMultiplierCLM_zero :
    besselMultiplierCLM (E := E) F 0 = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure E)) := by
  rw [besselMultiplierCLM_def]
  exact (fourierMultiplierCLM_of_ae_eq_const
    ((coeFn_besselSymbol_of_nonneg (E := E) le_rfl).mono fun _ hξ ↦ by simp [hξ])).trans
    (one_smul _ _)

theorem norm_besselMultiplierCLM_le (s : ℝ) : ‖besselMultiplierCLM (E := E) F s‖ ≤ 1 :=
  (norm_fourierMultiplierCLM_le (besselSymbol E s)).trans (norm_besselSymbol_le s)

theorem adjoint_besselMultiplierCLM (s : ℝ) :
    (besselMultiplierCLM (E := E) F s)† = besselMultiplierCLM F s := by
  rw [besselMultiplierCLM_def, adjoint_fourierMultiplierCLM]; congr 1
  by_cases hs : 0 ≤ s
  · refine Lp.ext ((Lp.coeFn_star (besselSymbol E s)).mp
      ((coeFn_besselSymbol_of_nonneg (E := E) hs).mono fun _ hξ hstar ↦ by simp [hstar, hξ]))
  · simp [besselSymbol_of_neg (not_le.mp hs)]

/-! ### Exact Hilbert–Schmidt energy of localized Fourier multipliers -/

private theorem coeFn_fourierInv_toLp_of_integrable {g : E → ℂ}
    (hg1 : Integrable g (volume : Measure E)) (hg2 : MemLp g 2 (volume : Measure E)) :
    ⇑(𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ g :=
  ae_eq_of_toTemperedDistribution_apply_eq _ hg1.continuous_fourierInv.locallyIntegrable fun φ ↦ by
    rw [← fourierInv_toTemperedDistribution_eq]
    exact fourierInv_toTemperedDistribution_apply (hg2.toLp g) hg1 hg2.coeFn_toLp φ

private theorem eq_hilbertSchmidtIntegralCLM_indicator_fourierInv_mul
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    (m : Lp ℂ ∞ (volume : Measure E)) (hm2 : MemLp m 2 (volume : Measure E)) :
    ∃ K : Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)),
      indicatorMulCLM S hS ∘L fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E)) ∘L
          multiplicationOperator m = hilbertSchmidtIntegralCLM K ∧
        ‖K‖ₑ ^ 2 = volume S * ∫⁻ ξ, ‖m ξ‖ₑ ^ 2 := by
  set k : E × E → ℂ := fun p ↦ S.indicator (fun x ↦ (𝐞 ⟪x, p.2⟫ : ℂ) * m p.2) p.1
  have hk_meas : AEStronglyMeasurable k ((volume : Measure E).prod (volume : Measure E)) := by
    have hcont : Continuous fun p : E × E ↦ (𝐞 ⟪p.1, p.2⟫ : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_snd))
    have hm_snd := (Lp.aestronglyMeasurable m).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have heq : k = (S ×ˢ (Set.univ : Set E)).indicator
        (fun p : E × E ↦ (𝐞 ⟪p.1, p.2⟫ : ℂ) * m p.2) := by
      ext ⟨x, ξ⟩; by_cases hx : x ∈ S <;> simp [k, hx]
    exact heq ▸ (hcont.aestronglyMeasurable.mul hm_snd).indicator (hS.prod MeasurableSet.univ)
  have hk_lint : ∫⁻ p, ‖k p‖ₑ ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) =
      volume S * ∫⁻ ξ, ‖m ξ‖ₑ ^ 2 := by
    simp_rw [show ∀ p : E × E, ‖k p‖ₑ ^ 2 = S.indicator (1 : E → ℝ≥0∞) p.1 * ‖m p.2‖ₑ ^ 2 from
      fun ⟨x, ξ⟩ ↦ by by_cases hx : x ∈ S <;> simp [k, hx, eNorm_mul]]
    rw [lintegral_prod_mul (f := S.indicator (1 : E → ℝ≥0∞))
      (measurable_one.indicator hS).aemeasurable
      ((Lp.aestronglyMeasurable m).eNorm.pow_const 2), lintegral_indicator_one hS]
  have hm_lint_lt : (∫⁻ ξ, ‖m ξ‖ₑ ^ 2) < ⊤ := by
    have h := hm2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable m)] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h)
  have hk2 : MemLp k 2 ((volume : Measure E).prod (volume : Measure E)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hk_meas]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hk_lint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top hS_fin hm_lint_lt.ne)
  refine ⟨hk2.toLp k, eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hk2 fun f ↦ ?_, ?_⟩
  · have hmf1 : Integrable (fun ξ : E ↦ m ξ * f ξ) volume := hm2.integrable_mul (Lp.memLp f)
    have hmf2 : MemLp (fun ξ : E ↦ m ξ * f ξ) 2 volume :=
      (Lp.memLp (multiplicationOperator m f)).ae_eq (multiplicationOperator_ae m f)
    have hfinv : ⇑(fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E))
        (multiplicationOperator m f)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ * f ξ) := by
      rw [fourierInvCLM_apply,
        Lp.ext ((multiplicationOperator_ae m f).trans hmf2.coeFn_toLp.symm)]
      exact coeFn_fourierInv_toLp_of_integrable hmf1 hmf2
    filter_upwards [coeFn_indicatorMulCLM hS
      (fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E)) (multiplicationOperator m f)), hfinv]
      with x hx1 hx2
    simp only [comp_apply]; rw [hx1]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, hx2, Real.fourierInv_eq]
      exact integral_congr_ae (.of_forall fun ξ ↦ by
        simp [k, hxS, real_inner_comm, Circle.smul_def, smul_eq_mul, mul_assoc])
    · simp [k, hxS]
  · rw [← ofReal_norm, Lp.norm_def, eLpNorm_congr_ae hk2.coeFn_toLp,
      ENNReal.ofReal_toReal hk2.eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hk_meas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one, hk_lint]

/-- **Exact Hilbert–Schmidt energy of a spatially localized Fourier multiplier**: for any
measurable set $S \subseteq E$ with $\mathrm{vol}(S) < \infty$ and any symbol
$m \in L^\infty(E) \cap L^2(E)$, the operator $\mathbf{1}_S \circ T_m$ on $L^2(E)$ has
Hilbert–Schmidt energy $\mathrm{vol}(S) \int_E \|m(\xi)\|^2 \, d\xi$ (under Mathlib's unitary
Fourier transform $\mathcal{F}f(\xi) = \int_E e^{-2\pi i \langle x, \xi \rangle} f(x)\,dx$). -/
theorem hilbertSchmidtEnergy_indicatorMulCLM_comp_fourierMultiplierCLM {ι : Type*}
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} (hm2 : MemLp m 2 (volume : Measure E))
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure E))) :
    (indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).hilbertSchmidtEnergy b =
      volume S * ∫⁻ ξ, ‖m ξ‖ₑ ^ 2 := by
  have hfactor : indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m =
      (indicatorMulCLM S hS ∘L fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E)) ∘L
        multiplicationOperator m) ∘L fourierCLM ℂ (Lp ℂ 2 (volume : Measure E)) := by
    ext1 f; simp [fourierMultiplierCLM_apply, multiplicationOperator_apply]
  have hcoiso : ∀ g : Lp ℂ 2 (volume : Measure E),
      ‖adjoint (fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))) g‖ = ‖g‖ := fun g ↦ by
    have hadj : adjoint (fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))) g = 𝓕⁻ g :=
      ext_inner_left ℂ fun h ↦ by
        rw [adjoint_inner_right, fourierCLM_apply, ← inner_fourier_eq h (𝓕⁻ g),
          fourier_fourierInv_eq]
    rw [hadj, ← norm_fourier_eq (𝓕⁻ g), fourier_fourierInv_eq]
  obtain ⟨K, hK_eq, hK_norm⟩ :=
    eq_hilbertSchmidtIntegralCLM_indicator_fourierInv_mul hS hS_fin m hm2
  rw [hfactor, hilbertSchmidtEnergy_comp_coisometry _ _ hcoiso b b, hK_eq,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_sigmaFinite b K, hK_norm]

/-- **Exact squared Hilbert–Schmidt norm of a spatially localized Fourier multiplier**: for any
measurable set $S \subseteq E$ with $\mathrm{vol}(S) < \infty$ and any symbol
$m \in L^\infty(E) \cap L^2(E)$,
$\|\mathbf{1}_S \circ T_m\|_{\mathrm{HS}}^2 = \mathrm{vol}(S) \int_E \|m(\xi)\|^2 \, d\xi$. -/
theorem sq_hilbertSchmidtNorm_indicatorMulCLM_comp_fourierMultiplierCLM
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} (hm2 : MemLp m 2 (volume : Measure E)) :
    (indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).hilbertSchmidtNorm ^ 2 =
      volume.real S * ∫ ξ, ‖m ξ‖ ^ 2 := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  have hlint : (∫⁻ ξ, ‖m ξ‖ₑ ^ 2) = ENNReal.ofReal (∫ ξ, ‖m ξ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hm2.integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ξ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hilbertSchmidtNorm_eq_sqrt _ b, Real.sq_sqrt ENNReal.toReal_nonneg,
    hilbertSchmidtEnergy_indicatorMulCLM_comp_fourierMultiplierCLM hS hS_fin hm2 b, hlint,
    ENNReal.toReal_mul, Measure.real, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-! ### Elementary Cwikel weak-Schatten singular value bounds -/

variable (E) in
/-- Explicit geometric constant $1 + \sqrt{\frac{d\,\mathrm{vol}(B(0, 1))}{d - 2s}}$ in the
elementary Cwikel weak-Schatten singular value bound on a finite-dimensional real inner product
space $E$ of dimension $d = \mathrm{finrank}_{\mathbb{R}} E$. -/
def cwikelConstant (s : ℝ) : ℝ :=
  1 + Real.sqrt ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
    ((Module.finrank ℝ E : ℝ) - 2 * s))

theorem cwikelConstant_def (s : ℝ) :
    cwikelConstant E s = 1 + Real.sqrt ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
      ((Module.finrank ℝ E : ℝ) - 2 * s)) := by
  rw [cwikelConstant]

theorem cwikelConstant_pos (s : ℝ) : 0 < cwikelConstant E s :=
  add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

private theorem mul_linftyIndicator_ae {S : Set E} (hS : MeasurableSet S)
    (m : Lp ℂ ∞ (volume : Measure E)) :
    (TauCeti.linftyIndicator volume ℂ S hS * m :
      Lp ℂ ∞ (volume : Measure E)) =ᵐ[volume] S.indicator m := by
  filter_upwards [Lp.coeFn_mul (TauCeti.linftyIndicator volume ℂ S hS) m,
    TauCeti.coeFn_linftyIndicator (μ := volume) (R := ℂ) (s := S) hS] with ξ hmul hind
  rw [hmul, Pi.mul_apply, hind]
  by_cases hξ : ξ ∈ S <;> simp [hξ]

/-- **Elementary Cwikel weak-Schatten singular value bound for homogeneous-decay symbols**:
let $E$ be a nontrivial finite-dimensional real inner product space of dimension
$d = \mathrm{finrank}_{\mathbb{R}} E$, let $0 < s < d / 2$, let $S \subseteq E$ be measurable with
$\mathrm{vol}(S) < \infty$, and let $m \in L^\infty(E)$ satisfy $\|m(\xi)\| \le M \|\xi\|^{-s}$
a.e. on $E \setminus \{0\}$ with $M \ge 0$. Then for every $n \in \mathbb{N}$,
$(n + 1)^{s / d}\, s_n(\mathbf{1}_S \circ T_m) \le M\, C_{E, s}\, (\mathrm{vol}(S))^{s / d}$. -/
theorem mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → ‖m ξ‖ ≤ M * ‖ξ‖ ^ (-s)) (n : ℕ) :
    ((n : ℝ) + 1) ^ (s / (Module.finrank ℝ E : ℝ)) *
        ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
      M * cwikelConstant E s * (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hd2s : 0 < d - 2 * s := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hvol0 : volume S = 0
  · rw [indicatorMulCLM_of_measure_eq_zero hS hvol0, zero_comp, zero_singularValue,
      NNReal.coe_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hM (cwikelConstant_pos (E := E) s).le)
      (Real.rpow_nonneg measureReal_nonneg _)
  have hvol_pos : 0 < volume.real S := ENNReal.toReal_pos hvol0 hS_fin
  set Λ : ℝ := (((n : ℝ) + 1) / volume.real S) ^ (1 / d)
  have hΛ_pos : 0 < Λ := Real.rpow_pos_of_pos (div_pos hn1_pos hvol_pos) _
  set mLow : Lp ℂ ∞ (volume : Measure E) :=
    TauCeti.linftyIndicator volume ℂ (ball (0 : E) Λ) measurableSet_ball * m
  set mHigh : Lp ℂ ∞ (volume : Measure E) :=
    TauCeti.linftyIndicator volume ℂ (ball (0 : E) Λ)ᶜ measurableSet_ball.compl * m
  have hmLow_ae := mul_linftyIndicator_ae (S := ball (0 : E) Λ) measurableSet_ball m
  have hmHigh_ae := mul_linftyIndicator_ae (S := (ball (0 : E) Λ)ᶜ) measurableSet_ball.compl m
  have hm_split : m = mLow + mHigh := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add mLow mHigh, hmLow_ae, hmHigh_ae] with ξ hadd hL hH
    rw [hadd, Pi.add_apply, hL, hH]; by_cases hξ : ξ ∈ ball (0 : E) Λ <;> simp [hξ]
  set TLow := indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ mLow
  set THigh := indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ mHigh
  have hT_split : indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m = TLow + THigh := by
    rw [hm_split, fourierMultiplierCLM_add, comp_add]
  have hrpow_int : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ (-2 * s)) (ball (0 : E) Λ) volume :=
    TauCeti.integrableOn_norm_rpow_ball (mu := volume) (by linarith : -d < -2 * s)
  have hmLow_bound_sq : ∀ᵐ ξ ∂(volume : Measure E),
      ‖mLow ξ‖ ^ 2 ≤ (ball (0 : E) Λ).indicator (fun x ↦ M ^ 2 * ‖x‖ ^ (-2 * s)) ξ := by
    filter_upwards [hmLow_ae, hm, compl_mem_ae_iff.mpr (measure_singleton (0 : E))]
      with ξ hL hbound hne0
    rw [hL]; by_cases hξ : ξ ∈ ball (0 : E) Λ
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
      have hpos_x : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
      calc ‖m ξ‖ ^ 2 ≤ (M * ‖ξ‖ ^ (-s)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound hne0) 2
        _ = M ^ 2 * ‖ξ‖ ^ (-2 * s) := by
            rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ (-s)) 2, ← Real.rpow_mul hpos_x.le]; ring_nf
    · simp [hξ]
  have hint_env : Integrable
      ((ball (0 : E) Λ).indicator (fun x : E ↦ M ^ 2 * ‖x‖ ^ (-2 * s))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (hrpow_int.const_mul (M ^ 2))
  have hmLow2 : MemLp mLow 2 (volume : Measure E) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable mLow)).mpr
      (Integrable.mono' hint_env (((Lp.aestronglyMeasurable mLow).norm).pow 2)
        (hmLow_bound_sq.mono fun ξ hξ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  have hTLow_E_ne_top : TLow.hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [hilbertSchmidtEnergy_indicatorMulCLM_comp_fourierMultiplierCLM hS hS_fin hmLow2 b]
    have h := hmLow2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable mLow)] at h
    exact ENNReal.mul_ne_top hS_fin ((ENNReal.rpow_lt_top_iff_of_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h)).ne
  have hTLow_HS_sq : TLow.hilbertSchmidtNorm ^ 2 ≤
      volume.real S * (M ^ 2 * (d * volume.real (ball (0 : E) 1) *
        (Λ ^ (d + (-2 * s)) / (d + (-2 * s))))) := by
    rw [sq_hilbertSchmidtNorm_indicatorMulCLM_comp_fourierMultiplierCLM hS hS_fin hmLow2]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    calc ∫ ξ, ‖mLow ξ‖ ^ 2
        ≤ ∫ ξ, (ball (0 : E) Λ).indicator (fun x : E ↦ M ^ 2 * ‖x‖ ^ (-2 * s)) ξ :=
          integral_mono_ae (hmLow2.integrable_norm_pow two_ne_zero) hint_env hmLow_bound_sq
      _ = M ^ 2 * ∫ ξ in ball (0 : E) Λ, ‖ξ‖ ^ (-2 * s) := by
          rw [integral_indicator measurableSet_ball, integral_const_mul]
      _ = M ^ 2 * (d * volume.real (ball (0 : E) 1) * (Λ ^ (d + (-2 * s)) / (d + (-2 * s)))) := by
          rw [TauCeti.integral_norm_rpow_ball (mu := volume) (by linarith : -d < -2 * s) hΛ_pos.le]
  set C₁ : ℝ := Real.sqrt (d * volume.real (ball (0 : E) 1) / (d - 2 * s))
  have hTLow_HS : TLow.hilbertSchmidtNorm ≤
      M * C₁ * Real.sqrt (volume.real S) * Λ ^ ((d - 2 * s) / 2) := by
    have hsq_eq : (M * C₁ * Real.sqrt (volume.real S) * Λ ^ ((d - 2 * s) / 2)) ^ 2 =
        volume.real S * (M ^ 2 * (d * volume.real (ball (0 : E) 1) *
          (Λ ^ (d + (-2 * s)) / (d + (-2 * s))))) := by
      have hc1_nonneg : 0 ≤ d * volume.real (ball (0 : E) 1) / (d - 2 * s) :=
        div_nonneg (mul_nonneg hd_pos.le measureReal_nonneg) hd2s.le
      have hrpow_sq : (Λ ^ ((d - 2 * s) / 2)) ^ 2 = Λ ^ (d + (-2 * s)) := by
        rw [← Real.rpow_natCast (Λ ^ _) 2, ← Real.rpow_mul hΛ_pos.le]; congr 1; ring
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc1_nonneg, Real.sq_sqrt hvol_pos.le, hrpow_sq,
        show d + (-2 * s) = d - 2 * s by ring]; ring
    exact le_of_sq_le_sq (hTLow_HS_sq.trans_eq hsq_eq.symm) (by positivity)
  have hmHigh_norm : ‖mHigh‖ ≤ M * Λ ^ (-s) := by
    refine Lp.norm_le_of_ae_bound_top (mul_nonneg hM (Real.rpow_nonneg hΛ_pos.le _)) ?_
    filter_upwards [hmHigh_ae, hm] with ξ hH hbound
    rw [hH]; by_cases hξ : ξ ∈ (ball (0 : E) Λ)ᶜ
    · rw [Set.indicator_of_mem hξ]
      have hΛ_le : Λ ≤ ‖ξ‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hξ
      have hne0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hΛ_le; linarith
      exact (hbound hne0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hΛ_pos hΛ_le (by linarith)) hM)
    · simpa [hξ] using mul_nonneg hM (Real.rpow_nonneg hΛ_pos.le _)
  have hTHigh_norm : ‖THigh‖ ≤ M * Λ ^ (-s) :=
    (opNorm_comp_le _ _).trans <|
      (mul_le_mul (norm_indicatorMulCLM_le hS) (norm_fourierMultiplierCLM_le mHigh)
        (norm_nonneg _) zero_le_one).trans <| (one_mul _).le.trans hmHigh_norm
  have h_sv_split : ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
      (TLow.singularValue n : ℝ) + ‖THigh‖ := by
    rw [hT_split]
    have hadd := singularValue_add_index_le TLow THigh n 0
    rw [add_zero, singularValue_zero] at hadd; exact_mod_cast hadd
  have hdiv_pos : 0 < ((n : ℝ) + 1) / volume.real S := div_pos hn1_pos hvol_pos
  have h_sv_low : (TLow.singularValue n : ℝ) ≤
      M * C₁ * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) := by
    have h_ratio : Real.sqrt (volume.real S) / Real.sqrt ((n : ℝ) + 1) =
        (((n : ℝ) + 1) / volume.real S) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_div hvol_pos.le, Real.sqrt_eq_rpow, ← inv_div, Real.inv_rpow hdiv_pos.le,
        ← Real.rpow_neg hdiv_pos.le]
    have hΛ_pow : Λ ^ ((d - 2 * s) / 2) = (((n : ℝ) + 1) / volume.real S) ^ (1 / 2 - s / d) := by
      rw [← Real.rpow_mul hdiv_pos.le]; congr 1; field_simp [hd_pos.ne']
    calc (TLow.singularValue n : ℝ)
        ≤ (M * C₁ * Real.sqrt (volume.real S) * Λ ^ ((d - 2 * s) / 2)) /
            Real.sqrt ((n : ℝ) + 1) :=
          (singularValue_le_hilbertSchmidtNorm_div_sqrt TLow b hTLow_E_ne_top n).trans
            (div_le_div_of_nonneg_right hTLow_HS (Real.sqrt_nonneg _))
      _ = M * C₁ * ((Real.sqrt (volume.real S) / Real.sqrt ((n : ℝ) + 1)) *
            Λ ^ ((d - 2 * s) / 2)) := by ring
      _ = M * C₁ * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) := by
          rw [h_ratio, hΛ_pow, ← Real.rpow_add hdiv_pos]; congr 2; ring
  have hΛ_high : Λ ^ (-s) = (((n : ℝ) + 1) / volume.real S) ^ (-s / d) := by
    rw [← Real.rpow_mul hdiv_pos.le]; congr 1; ring
  have h_sv_total : ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
      M * cwikelConstant E s * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) := by
    calc ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)
        ≤ M * C₁ * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) +
            M * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) :=
          h_sv_split.trans (add_le_add h_sv_low (hΛ_high ▸ hTHigh_norm))
      _ = M * cwikelConstant E s * (((n : ℝ) + 1) / volume.real S) ^ (-s / d) := by
          rw [cwikelConstant_def]; ring
  calc ((n : ℝ) + 1) ^ (s / d) *
        ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)
      ≤ ((n : ℝ) + 1) ^ (s / d) *
          (M * cwikelConstant E s * (((n : ℝ) + 1) / volume.real S) ^ (-s / d)) :=
        mul_le_mul_of_nonneg_left h_sv_total (Real.rpow_nonneg hn1_pos.le _)
    _ = M * cwikelConstant E s *
          (((n : ℝ) + 1) ^ (s / d) * ((volume.real S / ((n : ℝ) + 1)) ^ (s / d))) := by
        rw [show -s / d = -(s / d) by ring, Real.rpow_neg hdiv_pos.le, ← Real.inv_rpow hdiv_pos.le,
          inv_div]; ring
    _ = M * cwikelConstant E s * (volume.real S) ^ (s / d) := by
        rw [Real.div_rpow hvol_pos.le hn1_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn1_pos _).ne']

/-- **Elementary Cwikel singular value bound for $\mathbf{1}_S \circ \langle D \rangle^{-s}$**:
for $0 < s < d / 2$ ($d = \mathrm{finrank}_{\mathbb{R}} E \ge 1$) and any measurable set
$S \subseteq E$ with $\mathrm{vol}(S) < \infty$,
$(n + 1)^{s / d}\, s_n(\mathbf{1}_S \circ \langle D \rangle^{-s}) \le
  C_{E, s}\, (\mathrm{vol}(S))^{s / d}$. -/
theorem mul_singularValue_indicatorMulCLM_comp_besselMultiplierCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤) (n : ℕ) :
    ((n : ℝ) + 1) ^ (s / (Module.finrank ℝ E : ℝ)) *
        ((indicatorMulCLM S hS ∘L besselMultiplierCLM ℂ s).singularValue n : ℝ) ≤
      cwikelConstant E s * (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ)) := by
  rw [besselMultiplierCLM_def]
  simpa only [one_mul] using
    mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le hs0 hsd hS hS_fin zero_le_one
      (m := besselSymbol E s) (M := 1)
      ((coeFn_besselSymbol_of_nonneg (E := E) hs0.le).mono fun ξ hξ hne0 ↦ by
        have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
        have hrp : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) := Real.rpow_nonneg (by positivity) _
        rw [hξ, Complex.norm_real, Real.norm_of_nonneg hrp, one_mul]
        calc (1 + ‖ξ‖ ^ 2) ^ (-s / 2)
            ≤ (‖ξ‖ ^ 2) ^ (-s / 2) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos)
              (le_add_of_nonneg_left zero_le_one) (by linarith)
          _ = ‖ξ‖ ^ (-s) := by
              rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hpos.le]; congr 1; ring)
      n

/-- **Elementary Cwikel singular value bound for asymptotically decaying symbols**: if
$m \in L^\infty(E)$ satisfies $\|m(\xi)\| \le M \|\xi\|^{-s}$ a.e. on $\|\xi\| \ge R$ for some
$R \ge 0$ and $M \ge 0$, with $0 < s < d / 2$, then for every $n \in \mathbb{N}$,
$(n + 1)^{s / d}\, s_n(\mathbf{1}_S \circ T_m) \le
  \max(M, \|m\|_{L^\infty} R^s)\, C_{E, s}\, (\mathrm{vol}(S))^{s / d}$. -/
theorem mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le_of_compl_ball
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} {M R : ℝ} (hM : 0 ≤ M)
    (hm : ∀ᵐ ξ ∂(volume : Measure E), R ≤ ‖ξ‖ → ‖m ξ‖ ≤ M * ‖ξ‖ ^ (-s)) (n : ℕ) :
    ((n : ℝ) + 1) ^ (s / (Module.finrank ℝ E : ℝ)) *
        ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
      max M (‖m‖ * R ^ s) * cwikelConstant E s *
        (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ)) := by
  refine mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le hs0 hsd hS hS_fin
    (le_max_of_le_left hM) ?_ n
  filter_upwards [hm, Lp.ae_norm_le_norm_top m] with ξ hξ htop hne0
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
  by_cases hRξ : R ≤ ‖ξ‖
  · exact (hξ hRξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
  · push Not at hRξ
    have hRs : ‖m ξ‖ ≤ (‖m‖ * R ^ s) * ‖ξ‖ ^ (-s) := by
      calc ‖m ξ‖ ≤ ‖m‖ := htop
        _ = ‖m‖ * (‖ξ‖ ^ s * ‖ξ‖ ^ (-s)) := by
            rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ ‖m‖ * (R ^ s * ‖ξ‖ ^ (-s)) := by gcongr
        _ = (‖m‖ * R ^ s) * ‖ξ‖ ^ (-s) := by ring
    exact hRs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _))

end BesselAndCwikel

end MeasureTheory.Lp

end
