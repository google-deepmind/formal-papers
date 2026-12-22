module

public import PaperLib.Analysis.Sobolev.Rellich
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Real-Even $L^\infty$ Fourier Multipliers and Biharmonic Plate Propagators

This module develops real-valued $L^\infty$ Fourier multiplier infrastructure on
$L^2(E; \mathbb{R})$ and specializes it to the biharmonic plate operators on an arbitrary
finite-dimensional real inner product space $E$:

1. **Complexification and conjugation symmetry** (`TauCeti.PDE.fourier_star_ae_eq`,
   `TauCeti.PDE.toComplexLp_injective`, `TauCeti.PDE.inner_toComplexLp`):
   for $h \in L^2(E; \mathbb{C})$, $\widehat{\overline{h}}(\xi) = \overline{\widehat{h}(-\xi)}$,
   and complexification $\iota_{\mathbb{C}} : L^2(E; \mathbb{R}) \to L^2(E; \mathbb{C})$ is
   injective and preserves inner products and linear structure.
2. **Real-even $L^\infty$ Fourier multipliers** (`TauCeti.PDE.realEvenFourierMultiplier`,
   `TauCeti.PDE.toComplexLp_realEvenFourierMultiplier`,
   `TauCeti.PDE.fourier_toComplexLp_realEvenFourierMultiplier_ae_eq`,
   `TauCeti.PDE.norm_realEvenFourierMultiplier_apply_le`):
   every essentially bounded real-valued symbol $m : E \to \mathbb{R}$ satisfying
   $m(-\xi) = m(\xi)$ almost everywhere preserves the real subspace of $L^2(E; \mathbb{C})$ and
   defines a bounded real-linear operator on $L^2(E; \mathbb{R})$.
3. **Biharmonic plate propagators** (`TauCeti.PDE.plateCosOp`, `TauCeti.PDE.plateSincOp`,
   `TauCeti.PDE.plateSinOp`):
   specializations with dispersion frequency $\omega(\xi) = 4\pi^2 \|\xi\|^2$ and symbols
   $\cos(t\omega(\xi))$, $t\,\mathrm{sinc}(t\omega(\xi))$, and $\sin(t\omega(\xi))$.

## Main declarations

* `TauCeti.PDE.toComplexLp_neg`, `TauCeti.PDE.toComplexLp_sub`,
  `TauCeti.PDE.toComplexLp_injective`, `TauCeti.PDE.inner_toComplexLp`.
* `TauCeti.PDE.fourier_star_ae_eq`, `TauCeti.PDE.complexToRealLp`,
  `TauCeti.PDE.complexToRealLp_def`, `TauCeti.PDE.norm_complexToRealLp_fourierMultiplierCLM_le`,
  `TauCeti.PDE.realEvenFourierMultiplier`, `TauCeti.PDE.realEvenFourierMultiplier_apply`,
  `TauCeti.PDE.realEvenFourierMultiplier_def`,
  `TauCeti.PDE.toComplexLp_realEvenFourierMultiplier`,
  `TauCeti.PDE.fourier_toComplexLp_realEvenFourierMultiplier_ae_eq`,
  `TauCeti.PDE.norm_realEvenFourierMultiplier_apply_le`.
* `TauCeti.PDE.plateCosOp`, `TauCeti.PDE.plateSincOp`, `TauCeti.PDE.plateSinOp`,
  `TauCeti.PDE.plateCosOp_def`, `TauCeti.PDE.plateSincOp_def`, `TauCeti.PDE.plateSinOp_def`,
  `TauCeti.PDE.plateCosOp_zero`, `TauCeti.PDE.plateSincOp_zero`, `TauCeti.PDE.plateSinOp_zero`,
  `TauCeti.PDE.fourier_toComplexLp_plateCosOp_ae_eq`,
  `TauCeti.PDE.fourier_toComplexLp_plateSincOp_ae_eq`,
  `TauCeti.PDE.fourier_toComplexLp_plateSinOp_ae_eq`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace SchwartzMap

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-! ### Complexification Helpers and Conjugation Invariance on `L²` -/

section RealEvenMultipliers

private lemma volume_restrict_top_eq :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = (volume : Measure E) := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- `TauCeti.toComplexLp` preserves negation. -/
theorem toComplexLp_neg
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp (-f) = -toComplexLp f := by
  rw [← neg_one_smul ℝ f, toComplexLp_smul]; simp

/-- `TauCeti.toComplexLp` preserves subtraction. -/
theorem toComplexLp_sub
    (f g : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp (f - g) = toComplexLp f - toComplexLp g := by
  rw [sub_eq_add_neg, toComplexLp_add, toComplexLp_neg, ← sub_eq_add_neg]

/-- `TauCeti.toComplexLp` is injective. -/
theorem toComplexLp_injective : Function.Injective (toComplexLp (E := E)) := by
  intro f g h
  refine Lp.ext ?_
  have heq : ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
      ae (volume : Measure E) := by rw [volume_restrict_top_eq]
  rw [Filter.EventuallyEq, heq]
  filter_upwards [coeFn_toComplexLp f, coeFn_toComplexLp g] with x hf hg
  have hfg : (toComplexLp f : E → ℂ) x = (toComplexLp g : E → ℂ) x := by rw [h]
  rw [hf, hg] at hfg
  exact Complex.ofReal_injective hfg

/-- The complex $L^2$ inner product of complexified real $L^2$ elements equals the embedded real
inner product. -/
theorem inner_toComplexLp
    (f g : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ⟪toComplexLp f, toComplexLp g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  have hL2 :
      (⟪f, g⟫_ℝ : ℝ) = ∫ x : E, (f : E → ℝ) x * (g : E → ℝ) x ∂(volume : Measure E) := by
    rw [L2.inner_def]
    have hcon :
        ∫ x : E, ⟪(f : E → ℝ) x, (g : E → ℝ) x⟫_ℝ
            ∂((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) =
          ∫ x : E, ⟪(f : E → ℝ) x, (g : E → ℝ) x⟫_ℝ ∂(volume : Measure E) := by
      congr 1; exact volume_restrict_top_eq
    rw [hcon]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [L2.inner_def, hL2, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toComplexLp f, coeFn_toComplexLp g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

private lemma star_toComplexLp
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    star (toComplexLp f) = toComplexLp f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (toComplexLp f), coeFn_toComplexLp f] with x h1 h2
  rw [h1, Pi.star_apply, h2, Complex.star_def, Complex.conj_ofReal]

private def negLp :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun ξ : E ↦ -ξ)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

private lemma coeFn_negLp (g : Lp ℂ 2 (volume : Measure E)) :
    (negLp g : E → ℂ) =ᵐ[volume] fun ξ ↦ (g : E → ℂ) (-ξ) :=
  Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)

private lemma fourier_star_eq (h : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (star h) = star (negLp (𝓕 h)) := by
  have hcontL : Continuous fun g : Lp ℂ 2 (volume : Measure E) ↦ 𝓕 (star g) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star
  have hcontR : Continuous fun g : Lp ℂ 2 (volume : Measure E) ↦ star (negLp (𝓕 g)) :=
    continuous_star.comp (negLp.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  refine (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).induction_on h
    (isClosed_eq hcontL hcontR) fun φ ↦ ?_
  let φbar : 𝓢(E, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hstar_φ : star (φ.toLp 2 (volume : Measure E)) = φbar.toLp 2 volume := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (φ.toLp 2 (volume : Measure E)), φ.coeFn_toLp two_ne_zero volume,
      φbar.coeFn_toLp two_ne_zero volume] with x h1 h2 h3
    rw [h1, Pi.star_apply, h2, h3, SchwartzMap.postcompCLM_apply]
    rfl
  have hpt (ξ : E) : 𝓕 φbar ξ = star (𝓕 φ (-ξ)) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hchar : starRingEnd ℂ ((𝐞 (-⟪x, -ξ⟫_ℝ) : Circle) : ℂ) = (𝐞 (-⟪x, ξ⟫_ℝ) : Circle) := by
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]
    simp only [φbar, SchwartzMap.postcompCLM_apply, Circle.smul_def, smul_eq_mul, map_mul, hchar]
    rfl
  rw [SchwartzMap.toLpCLM_apply, hstar_φ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 φbar).coeFn_toLp two_ne_zero volume,
    Lp.coeFn_star (negLp ((𝓕 φ).toLp 2 volume)),
    coeFn_negLp ((𝓕 φ).toLp 2 volume),
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp two_ne_zero volume)] with ξ h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h4
  rw [h1, h2, Pi.star_apply, h3, h4, hpt]

/-- **Fourier conjugation symmetry on $L^2(E; \mathbb{C})$**:
$\widehat{\overline{h}}(\xi) = \overline{\widehat{h}(-\xi)}$ for almost every $\xi \in E$. -/
theorem fourier_star_ae_eq (h : Lp ℂ 2 (volume : Measure E)) :
    ((𝓕 (star h) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ star (((𝓕 h : Lp ℂ 2 (volume : Measure E)) : E → ℂ) (-ξ)) := by
  rw [fourier_star_eq]
  filter_upwards [Lp.coeFn_star (negLp (𝓕 h)), coeFn_negLp (𝓕 h)] with ξ h1 h2
  rw [h1, Pi.star_apply, h2]

private lemma memLp_ofReal {m : E → ℝ} (hm : MemLp m ∞ (volume : Measure E)) :
    MemLp (fun ξ ↦ (m ξ : ℂ)) ∞ (volume : Measure E) :=
  hm.ofReal (K := ℂ)

private lemma star_fourierMultiplierCLM_toComplexLp
    {m : E → ℝ} (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    star (Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
        (toComplexLp f)) =
      Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
        (toComplexLp f) := by
  let hmC : MemLp (fun ξ ↦ (m ξ : ℂ)) ∞ (volume : Measure E) := hm.ofReal (K := ℂ)
  let mℂ : Lp ℂ ∞ (volume : Measure E) := hmC.toLp fun ξ ↦ (m ξ : ℂ)
  let g : Lp ℂ 2 (volume : Measure E) := Lp.fourierMultiplierCLM ℂ mℂ (toComplexLp f)
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change 𝓕 (star g) = 𝓕 g
  refine Lp.ext ?_
  have hmp := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  have hstar_f : ((𝓕 (toComplexLp f) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ star (((𝓕 (toComplexLp f) : Lp ℂ 2 volume) : E → ℂ) (-ξ)) := by
    have h1 := fourier_star_ae_eq (toComplexLp f)
    rw [star_toComplexLp f] at h1
    exact h1
  filter_upwards [fourier_star_ae_eq g, Lp.coeFn_lpSMul (r := 2) mℂ (𝓕 (toComplexLp f)),
    hmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) mℂ (𝓕 (toComplexLp f))),
    hmC.coeFn_toLp, hmp.ae_eq_comp hmC.coeFn_toLp, hm_even, hstar_f]
    with ξ h1 h2 h3 hm1 hm2 heven hsf
  dsimp only [Function.comp_apply] at h3 hm2
  have h3' : ((𝓕 (Lp.fourierMultiplierCLM ℂ mℂ (toComplexLp f)) : Lp ℂ 2 volume) : E → ℂ) (-ξ) =
      mℂ (-ξ) * ((𝓕 (toComplexLp f) : Lp ℂ 2 volume) : E → ℂ) (-ξ) := by
    simpa only [Lp.fourier_fourierMultiplierCLM, Pi.smul_apply', smul_eq_mul] using h3
  have h2' : ((𝓕 g : Lp ℂ 2 volume) : E → ℂ) ξ =
      mℂ ξ * ((𝓕 (toComplexLp f) : Lp ℂ 2 volume) : E → ℂ) ξ := by
    simpa only [g, Lp.fourier_fourierMultiplierCLM, Pi.smul_apply', smul_eq_mul] using h2
  have hm_eq : star (mℂ (-ξ)) = mℂ ξ := by
    rw [hm2, hm1, Complex.star_def, Complex.conj_ofReal, heven]
  rw [h1, h3', star_mul', hm_eq, ← hsf, h2']

/-- Continuous real-part projection from `Lp ℂ 2 volume` into `Lp ℝ 2 (volume.restrict ⊤)`. -/
@[expose] def complexToRealLp :
    Lp ℂ 2 (volume : Measure E) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (by rw [Opens.coe_top, Measure.restrict_univ])).symm.toLinearIsometry
    |>.toContinuousLinearMap).comp
    (Complex.reCLM.compLpL 2 (volume : Measure E))

/-- Definitional unfolding of `TauCeti.PDE.complexToRealLp`. -/
theorem complexToRealLp_def :
    complexToRealLp (E := E) =
      ((castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
          (by rw [Opens.coe_top, Measure.restrict_univ])).symm.toLinearIsometry
        |>.toContinuousLinearMap).comp
        (Complex.reCLM.compLpL 2 (volume : Measure E)) :=
  rfl

private lemma toComplexLp_complexToRealLp_of_star_eq {g : Lp ℂ 2 (volume : Measure E)}
    (hg : star g = g) : toComplexLp (complexToRealLp g) = g := by
  refine Lp.ext ?_
  have hre_ae : ∀ᵐ x ∂(volume : Measure E), star (g x) = g x := by
    filter_upwards [Lp.coeFn_star g] with x hx
    rw [Pi.star_apply] at hx
    exact hx.symm.trans (congrArg (fun k : Lp ℂ 2 volume ↦ (k : E → ℂ) x) hg)
  filter_upwards [coeFn_toComplexLp (complexToRealLp g),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure E)) g, hre_ae] with x h1 h2 h3
  have hcast :
      ((complexToRealLp g :
          Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) : E → ℝ) x =
        ((Complex.reCLM.compLpL 2 (volume : Measure E) g : Lp ℝ 2 volume) : E → ℝ) x := by
    rw [complexToRealLp_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      castLpₗᵢ_symm]
    exact coeFn_castLpₗᵢ (volume_restrict_top_eq (E := E)).symm _ x
  rw [h1, hcast, h2, Complex.reCLM_apply]
  exact Complex.conj_eq_iff_re.mp h3

/-- Norm bound for `complexToRealLp` composed with a real-even complex $L^2$ Fourier multiplier. -/
theorem norm_complexToRealLp_fourierMultiplierCLM_le
    {m : E → ℝ} (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ‖complexToRealLp
        (Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
          (toComplexLp f))‖ ≤
      ‖(hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ)‖ * ‖f‖ := by
  have hstar := star_fourierMultiplierCLM_toComplexLp hm hm_even f
  have htoC := toComplexLp_complexToRealLp_of_star_eq hstar
  rw [← norm_toComplexLp, htoC, ← norm_toComplexLp f]
  exact Lp.norm_fourierMultiplierCLM_apply_le _ _

/-- A **real-even $L^\infty$ Fourier multiplier** acting on real $L^2(E)$ functions: for any
essentially bounded real symbol $m : E \to \mathbb{R}$ satisfying $m(-\xi) = m(\xi)$ almost
everywhere, the complex $L^2$ multiplier with symbol $m$ leaves the real subspace invariant and
defines a bounded real-linear operator on `Lp ℝ 2 (volume.restrict ⊤)`. -/
@[expose] def realEvenFourierMultiplier
    (m : E → ℝ) (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ) :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ complexToRealLp
        (Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
          (toComplexLp f))
      map_add' := fun f g ↦ by
        rw [toComplexLp_add, map_add, map_add]
      map_smul' := fun c f ↦ by
        rw [toComplexLp_smul, map_smul, show (c : ℂ) • _ = c • _ from (algebraMap_smul ℂ c _).symm,
          map_smul, RingHom.id_apply] }
    ‖(hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ)‖
    (norm_complexToRealLp_fourierMultiplierCLM_le hm hm_even)

/-- Pointwise evaluation formula for `TauCeti.PDE.realEvenFourierMultiplier`. -/
theorem realEvenFourierMultiplier_apply
    (m : E → ℝ) (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    realEvenFourierMultiplier m hm hm_even f =
      complexToRealLp
        (Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
          (toComplexLp f)) :=
  rfl

/-- Definitional unfolding of `TauCeti.PDE.realEvenFourierMultiplier`. -/
theorem realEvenFourierMultiplier_def
    (m : E → ℝ) (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ) :
    realEvenFourierMultiplier m hm hm_even =
      LinearMap.mkContinuous
        { toFun := fun f ↦ complexToRealLp
            (Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ))
              (toComplexLp f))
          map_add' := fun f g ↦ by
            rw [toComplexLp_add, map_add, map_add]
          map_smul' := fun c f ↦ by
            rw [toComplexLp_smul, map_smul,
              show (c : ℂ) • _ = c • _ from (algebraMap_smul ℂ c _).symm,
              map_smul, RingHom.id_apply] }
        ‖(hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ)‖
        (norm_complexToRealLp_fourierMultiplierCLM_le hm hm_even) :=
  rfl

/-- Complexifying `realEvenFourierMultiplier m hm hm_even f` recovers the complex $L^2$
Fourier multiplier `Lp.fourierMultiplierCLM ℂ` applied to `toComplexLp f`. -/
@[grind =]
theorem toComplexLp_realEvenFourierMultiplier
    (m : E → ℝ) (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    toComplexLp (realEvenFourierMultiplier m hm hm_even f) =
      Lp.fourierMultiplierCLM ℂ ((hm.ofReal (K := ℂ)).toLp fun ξ ↦ (m ξ : ℂ)) (toComplexLp f) :=
  toComplexLp_complexToRealLp_of_star_eq (star_fourierMultiplierCLM_toComplexLp hm hm_even f)

/-- Pointwise a.e. Fourier-side representation of `realEvenFourierMultiplier`. -/
theorem fourier_toComplexLp_realEvenFourierMultiplier_ae_eq
    (m : E → ℝ) (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ((𝓕 (toComplexLp (realEvenFourierMultiplier m hm hm_even f)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℂ) • ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  rw [toComplexLp_realEvenFourierMultiplier, Lp.fourier_fourierMultiplierCLM]
  have hmC : MemLp (fun ξ ↦ (m ξ : ℂ)) ∞ (volume : Measure E) := hm.ofReal (K := ℂ)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmC.toLp fun ξ ↦ (m ξ : ℂ)) (𝓕 (toComplexLp f)),
    hmC.coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2]

/-- Operator bound for `realEvenFourierMultiplier` from a uniform pointwise symbol bound. -/
theorem norm_realEvenFourierMultiplier_apply_le
    {m : E → ℝ} (hm : MemLp m ∞ (volume : Measure E))
    (hm_even : ∀ᵐ ξ ∂(volume : Measure E), m (-ξ) = m ξ)
    {C : ℝ} (hC : 0 ≤ C) (hm_le : ∀ ξ : E, |m ξ| ≤ C)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ‖realEvenFourierMultiplier m hm hm_even f‖ ≤ C * ‖f‖ := by
  rw [← norm_toComplexLp, toComplexLp_realEvenFourierMultiplier, ← norm_toComplexLp f]
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))
  have hmC : MemLp (fun ξ ↦ (m ξ : ℂ)) ∞ (volume : Measure E) := hm.ofReal (K := ℂ)
  rw [Lp.norm_toLp _ hmC, eLpNorm_exponent_top hmC.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall
    fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hm_le ξ))

end RealEvenMultipliers

/-! ### Plate Fourier Propagator Operators -/

section PlateOperators

private lemma memLp_plateCos (t : ℝ) :
    MemLp (fun ξ : E ↦ Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) ∞ (volume : Measure E) :=
  memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma even_plateCos (t : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure E),
      Real.cos (t * (4 * π ^ 2 * ‖-ξ‖ ^ 2)) = Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) :=
  Eventually.of_forall fun ξ ↦ by rw [norm_neg]

private lemma memLp_plateSinc (t : ℝ) :
    MemLp (fun ξ : E ↦ t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) ∞ (volume : Measure E) :=
  memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable |t|
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _))

private lemma even_plateSinc (t : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure E),
      t * Real.sinc (t * (4 * π ^ 2 * ‖-ξ‖ ^ 2)) = t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) :=
  Eventually.of_forall fun ξ ↦ by rw [norm_neg]

private lemma memLp_plateSin (t : ℝ) :
    MemLp (fun ξ : E ↦ Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2))) ∞ (volume : Measure E) :=
  memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private lemma even_plateSin (t : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure E),
      Real.sin (t * (4 * π ^ 2 * ‖-ξ‖ ^ 2)) = Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) :=
  Eventually.of_forall fun ξ ↦ by rw [norm_neg]

/-- The cosine propagator $\cos(t\Delta)$ on $L^2(E; \mathbb{R})$ with Fourier symbol
$\cos(4\pi^2 t \|\xi\|^2)$. -/
@[expose] def plateCosOp (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  realEvenFourierMultiplier (fun ξ ↦ Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
    (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
    (Eventually.of_forall fun ξ ↦ by rw [norm_neg])

/-- The sinc propagator $t\,\mathrm{sinc}(t\Delta)$ on $L^2(E; \mathbb{R})$ with Fourier symbol
$t\,\mathrm{sinc}(4\pi^2 t \|\xi\|^2)$. -/
@[expose] def plateSincOp (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  realEvenFourierMultiplier (fun ξ ↦ t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
    (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable |t|
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)))
    (Eventually.of_forall fun ξ ↦ by rw [norm_neg])

/-- The sine propagator $\sin(-t\Delta)$ on $L^2(E; \mathbb{R})$ with Fourier symbol
$\sin(4\pi^2 t \|\xi\|^2)$. -/
@[expose] def plateSinOp (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  realEvenFourierMultiplier (fun ξ ↦ Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
    (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
    (Eventually.of_forall fun ξ ↦ by rw [norm_neg])

/-- Definitional unfolding of `TauCeti.PDE.plateCosOp`. -/
theorem plateCosOp_def (t : ℝ) :
    plateCosOp (E := E) t =
      realEvenFourierMultiplier (fun ξ ↦ Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
          (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
        (Eventually.of_forall fun ξ ↦ by rw [norm_neg]) :=
  rfl

/-- Definitional unfolding of `TauCeti.PDE.plateSincOp`. -/
theorem plateSincOp_def (t : ℝ) :
    plateSincOp (E := E) t =
      realEvenFourierMultiplier (fun ξ ↦ t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable |t|
          (Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)))
        (Eventually.of_forall fun ξ ↦ by rw [norm_neg]) :=
  rfl

/-- Definitional unfolding of `TauCeti.PDE.plateSinOp`. -/
theorem plateSinOp_def (t : ℝ) :
    plateSinOp (E := E) t =
      realEvenFourierMultiplier (fun ξ ↦ Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)))
        (memLp_top_of_bound (by fun_prop : Continuous fun ξ : E ↦ _).aestronglyMeasurable 1
          (Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
        (Eventually.of_forall fun ξ ↦ by rw [norm_neg]) :=
  rfl

/-- Fourier-side evaluation of `TauCeti.PDE.plateCosOp`. -/
theorem fourier_toComplexLp_plateCosOp_ae_eq (t : ℝ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ((𝓕 (toComplexLp (plateCosOp t f)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.cos (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
        ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
  fourier_toComplexLp_realEvenFourierMultiplier_ae_eq _ (memLp_plateCos t) (even_plateCos t) f

/-- Fourier-side evaluation of `TauCeti.PDE.plateSincOp`. -/
theorem fourier_toComplexLp_plateSincOp_ae_eq (t : ℝ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ((𝓕 (toComplexLp (plateSincOp t f)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((t * Real.sinc (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) •
        ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
  fourier_toComplexLp_realEvenFourierMultiplier_ae_eq _ (memLp_plateSinc t) (even_plateSinc t) f

/-- Fourier-side evaluation of `TauCeti.PDE.plateSinOp`. -/
theorem fourier_toComplexLp_plateSinOp_ae_eq (t : ℝ)
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    ((𝓕 (toComplexLp (plateSinOp t f)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.sin (t * (4 * π ^ 2 * ‖ξ‖ ^ 2)) : ℂ) •
        ((𝓕 (toComplexLp f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ :=
  fourier_toComplexLp_realEvenFourierMultiplier_ae_eq _ (memLp_plateSin t) (even_plateSin t) f

/-- At $t = 0$, `plateCosOp 0` is the identity operator. -/
@[simp, grind =]
theorem plateCosOp_zero :
    plateCosOp (E := E) 0 =
      ContinuousLinearMap.id ℝ
        (Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) := by
  ext1 f
  apply toComplexLp_injective
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change 𝓕 (toComplexLp (plateCosOp 0 f)) = 𝓕 (toComplexLp f)
  refine Lp.ext ?_
  filter_upwards [fourier_toComplexLp_plateCosOp_ae_eq 0 f] with ξ hξ
  simpa using hξ

/-- At $t = 0$, `plateSincOp 0` is the zero operator. -/
@[simp, grind =]
theorem plateSincOp_zero :
    plateSincOp (E := E) 0 = 0 := by
  ext1 f
  apply toComplexLp_injective
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change 𝓕 (toComplexLp (plateSincOp 0 f)) = 𝓕 (toComplexLp (0 : _))
  rw [toComplexLp_zero]
  change 𝓕 (toComplexLp (plateSincOp 0 f)) = (Lp.fourierTransformₗᵢ E ℂ) 0
  rw [map_zero (Lp.fourierTransformₗᵢ E ℂ)]
  refine Lp.ext ?_
  filter_upwards [fourier_toComplexLp_plateSincOp_ae_eq 0 f,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ hz
  simpa [hz] using hξ

/-- At $t = 0$, `plateSinOp 0` is the zero operator. -/
@[simp, grind =]
theorem plateSinOp_zero :
    plateSinOp (E := E) 0 = 0 := by
  ext1 f
  apply toComplexLp_injective
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change 𝓕 (toComplexLp (plateSinOp 0 f)) = 𝓕 (toComplexLp (0 : _))
  rw [toComplexLp_zero]
  change 𝓕 (toComplexLp (plateSinOp 0 f)) = (Lp.fourierTransformₗᵢ E ℂ) 0
  rw [map_zero (Lp.fourierTransformₗᵢ E ℂ)]
  refine Lp.ext ?_
  filter_upwards [fourier_toComplexLp_plateSinOp_ae_eq 0 f,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ hz
  simpa [hz] using hξ

end PlateOperators

end TauCeti.PDE
