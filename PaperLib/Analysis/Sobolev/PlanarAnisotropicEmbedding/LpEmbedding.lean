module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.EmbeddingSymbols
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicSpace

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Planar Anisotropic KP-II Energy Space $L^q(\mathbb{R}^2)$ Embeddings ($2 \le q \le 6$)

Continuous anisotropic Sobolev embeddings `PlanarKPEnergy ↪ L^q(ℝ²)` for `2 ≤ q ≤ 6` on
`E₂ := EuclideanSpace ℝ (Fin 2)` (cf. Willem, *Minimax Theorems*, Chapter 7):

1. **Endpoint $L^6$ embedding via Lizorkin multipliers**:
   `lpSixCLM : PlanarKPEnergy →L[ℝ] Lp ℝ (ENNReal.ofReal 6) volume` is assembled from the three
   real $(L^2, L^6)$ Fourier multipliers `anisotropicEmbedSym0`, `anisotropicEmbedSym1`,
   `anisotropicEmbedSym2` acting on `(u.val, u.dx, u.antiderivDy)`. On Schwartz potentials
   `u = ofSchwartz g`, Fourier inversion recovers `u.val` almost everywhere (`coeFn_lpSixCLM_ae`),
   extending by density and convergence in measure to all `u : PlanarKPEnergy`.
2. **Interpolated $L^q$ embeddings ($2 \le q \le 6$)**:
   Hölder interpolation between `L²` and `L⁶` yields `memLp_val_of_two_le_le_six`,
   `exists_eLpNorm_val_le_of_two_le_le_six`, the continuous linear embedding `toLpCLM`, the
   integral power bound `exists_integral_abs_rpow_le_of_two_le_le_six`, and the weighted energy
   bound `weighted_lp_embedding`.
3. **Non-vacuity and sharpness witnesses**:
   `exists_nonzero_lpSixCLM` exhibits a nonzero element with strictly positive `L⁶` norm and
   integral; `exists_memLp_two_not_memLp_six` constructs an explicit function in
   `L²(ℝ²) \ L⁶(ℝ²)`, showing that `L²` membership alone does not yield `L⁶` regularity.

## Main declarations

* `TauCeti.PlanarKPEnergy.lpSixCLM`, `TauCeti.PlanarKPEnergy.coeFn_lpSixCLM_ae`,
  `TauCeti.PlanarKPEnergy.lpSixCLM_injective`
* `TauCeti.PlanarKPEnergy.val_memLp_six`, `TauCeti.PlanarKPEnergy.exists_norm_lpSix_le`
* `TauCeti.PlanarKPEnergy.memLp_val_of_two_le_le_six`,
  `TauCeti.PlanarKPEnergy.exists_eLpNorm_val_le_of_two_le_le_six`
* `TauCeti.PlanarKPEnergy.toLpCLM`, `TauCeti.PlanarKPEnergy.toLpCLM_apply`,
  `TauCeti.PlanarKPEnergy.coeFn_toLpCLM_ae`, `TauCeti.PlanarKPEnergy.toLpCLM_injective`,
  `TauCeti.PlanarKPEnergy.exists_norm_toLpCLM_le`, `TauCeti.PlanarKPEnergy.toLpCLM_six_eq_lpSixCLM`
* `TauCeti.PlanarKPEnergy.exists_integral_abs_rpow_le_of_two_le_le_six`,
  `TauCeti.PlanarKPEnergy.weighted_lp_embedding`
* `TauCeti.PlanarKPEnergy.exists_nonzero_lpSixCLM`,
  `TauCeti.PlanarKPEnergy.exists_memLp_two_not_memLp_six`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PlanarKPEnergy

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real SchwartzMap Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

local instance instFactOneLeOfRealTwo_LpEmbedding : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

local instance instFactOneLeOfRealSix_LpEmbedding : Fact (1 ≤ ENNReal.ofReal (6 : ℝ)) :=
  PaperLib.Analysis.Fourier.fact_one_le_ofReal (by norm_num)

/-! ### Section 1: Endpoint $L^6$ Continuous Linear Embedding -/

section EndpointLpSix

open PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding

private def lpRealCastCLE {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q) :
    Lp ℝ p (volume : Measure E₂) ≃L[ℝ] Lp ℝ q (volume : Measure E₂) := by
  subst hpq; exact ContinuousLinearEquiv.refl ℝ _

private lemma lpRealCastCLE_toLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p = q)
    (f : 𝓢(E₂, ℝ)) : lpRealCastCLE hpq (f.toLp p volume) = f.toLp q volume := by
  subst hpq; rfl

private abbrev lp2CastCLM :
    Lp ℝ 2 (volume : Measure E₂) →L[ℝ] Lp ℝ (ENNReal.ofReal 2) (volume : Measure E₂) :=
  (lpRealCastCLE (ENNReal.ofReal_ofNat (n := 2)).symm).toContinuousLinearMap

private lemma lp2CastCLM_toLp (f : 𝓢(E₂, ℝ)) :
    lp2CastCLM (f.toLp 2 volume) = f.toLp (ENNReal.ofReal 2) volume :=
  lpRealCastCLE_toLp (ENNReal.ofReal_ofNat (n := 2)).symm f

private lemma kpEmbed_hm0 :
    TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6
      exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.1.choose
      anisotropicEmbedSym0 :=
  exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.1.choose_spec

private lemma kpEmbed_hm1 :
    TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6
      exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.2.1.choose
      anisotropicEmbedSym1 :=
  exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.2.1.choose_spec

private lemma kpEmbed_hm2 :
    TauCeti.PDE.IsEuclideanLpMultiplier 2 2 6
      exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.2.2.choose
      anisotropicEmbedSym2 :=
  exists_isEuclideanLpMultiplier_anisotropicEmbedSyms.2.2.choose_spec

/-- Continuous linear embedding `PlanarKPEnergy →L[ℝ] Lp ℝ (ENNReal.ofReal 6) volume`
constructed from the three anisotropic $(L^2, L^6)$ Fourier multipliers. -/
def lpSixCLM : PlanarKPEnergy →L[ℝ] Lp ℝ (ENNReal.ofReal 6) (volume : Measure E₂) :=
  (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm0 ∘L lp2CastCLM ∘L valCLM) +
  (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm1 ∘L lp2CastCLM ∘L dxCLM) +
  (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm2 ∘L
    lp2CastCLM ∘L antiderivDyCLM)

private lemma kpEmbed_symbol_algebraic_identity (φ : 𝓢(E₂, ℂ)) {ξ : E₂} (hξ : ξ 0 ≠ 0) :
    anisotropicEmbedSym0 ξ * 𝓕 (∂_{e₀} φ) ξ +
      anisotropicEmbedSym1 ξ * 𝓕 (∂_{e₀} (∂_{e₀} φ)) ξ +
      anisotropicEmbedSym2 ξ * 𝓕 (∂_{e₁} φ) ξ = 𝓕 (∂_{e₀} φ) ξ := by
  have hDne : (anisotropicDenom ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by linarith [one_le_anisotropicDenom ξ])
  have hξc : (ξ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  have hi0 : ⟪ξ, e₀⟫_ℝ = ξ 0 := by simp [PiLp.inner_apply]
  have hi1 : ⟪ξ, e₁⟫_ℝ = ξ 1 := by simp [PiLp.inner_apply]
  have hSym0 : anisotropicEmbedSym0 ξ = ((1 / anisotropicDenom ξ : ℝ) : ℂ) := rfl
  have hSym1 : anisotropicEmbedSym1 ξ =
      (-2 * π * Complex.I * (ξ 0 : ℂ)) / (anisotropicDenom ξ : ℂ) := rfl
  have hSym2 : anisotropicEmbedSym2 ξ =
      (((ξ 1 / ξ 0) / anisotropicDenom ξ : ℝ) : ℂ) := rfl
  have hD_real : anisotropicDenom ξ = 1 + (2 * π * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2 := rfl
  have hD : (anisotropicDenom ξ : ℂ) =
      1 + (2 * (π : ℂ) * (ξ 0 : ℂ)) ^ 2 + ((ξ 1 : ℂ) / (ξ 0 : ℂ)) ^ 2 := by
    rw [hD_real]; push_cast; rfl
  rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
    SchwartzMap.fourier_lineDerivOp_apply, hi0, hi1, hSym0, hSym1, hSym2]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp [hDne, hξc]
  rw [hD]
  field_simp [hξc]

private lemma volume_coord_zero_eq_zero : (volume : Measure E₂) {ξ : E₂ | ξ 0 = 0} = 0 :=
  Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap) fun htop ↦ by
      have : e₀ ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap :=
        htop ▸ Submodule.mem_top
      simp at this

private lemma ofRealCLM_compLpL_schwartz_toLp (f : 𝓢(E₂, ℝ)) :
    Complex.ofRealCLM.compLpL (ENNReal.ofReal 2) (volume : Measure E₂)
        (f.toLp (ENNReal.ofReal 2) volume) =
      (f.postcompCLM Complex.ofRealCLM).toLp (ENNReal.ofReal 2) volume := Lp.ext <| by
  have h2ne : ENNReal.ofReal 2 ≠ 0 := by norm_num
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM
      (f.toLp (ENNReal.ofReal 2) volume),
    f.coeFn_toLp (p := ENNReal.ofReal 2) h2ne volume,
    (f.postcompCLM Complex.ofRealCLM).coeFn_toLp (p := ENNReal.ofReal 2) h2ne volume]
    with z h1 h2 h3
  rw [h1, h2, h3]
  rfl

private lemma coeFn_lpSixCLM_ofSchwartz (g : 𝓢(E₂, ℝ)) :
    (lpSixCLM (ofSchwartz g) : E₂ → ℝ) =ᵐ[volume] (ofSchwartz g).val := by
  let φ : 𝓢(E₂, ℂ) := g.postcompCLM Complex.ofRealCLM
  let ofR6 := Complex.ofRealCLM.compLpL (ENNReal.ofReal 6) (volume : Measure E₂)
  let t0 := PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm0
    (lp2CastCLM (ofSchwartz g).val)
  let t1 := PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm1
    (lp2CastCLM (ofSchwartz g).dx)
  let t2 := PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm2
    (lp2CastCLM (ofSchwartz g).antiderivDy)
  have ht0 : (ofR6 t0 : E₂ → ℂ) =ᵐ[volume]
      TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym0 (∂_{e₀} φ) := by
    change (ofR6 (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm0
      (lp2CastCLM (ofSchwartz g).val)) : E₂ → ℂ) =ᵐ[volume] _
    rw [PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM kpEmbed_hm0
      anisotropicEmbedSym0_neg, ofSchwartz_val, lp2CastCLM_toLp,
      ofRealCLM_compLpL_schwartz_toLp, ← SchwartzMap.lineDerivOp_postcompCLM]
    exact PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp kpEmbed_hm0 (∂_{e₀} φ)
  have ht1 : (ofR6 t1 : E₂ → ℂ) =ᵐ[volume]
      TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym1 (∂_{e₀} (∂_{e₀} φ)) := by
    change (ofR6 (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm1
      (lp2CastCLM (ofSchwartz g).dx)) : E₂ → ℂ) =ᵐ[volume] _
    rw [PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM kpEmbed_hm1
      anisotropicEmbedSym1_neg, ofSchwartz_dx, lp2CastCLM_toLp,
      ofRealCLM_compLpL_schwartz_toLp, ← SchwartzMap.lineDerivOp_postcompCLM,
      ← SchwartzMap.lineDerivOp_postcompCLM]
    exact PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp kpEmbed_hm1
      (∂_{e₀} (∂_{e₀} φ))
  have ht2 : (ofR6 t2 : E₂ → ℂ) =ᵐ[volume]
      TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym2 (∂_{e₁} φ) := by
    change (ofR6 (PaperLib.Analysis.Fourier.realEuclideanLpMultiplierCLM kpEmbed_hm2
      (lp2CastCLM (ofSchwartz g).antiderivDy)) : E₂ → ℂ) =ᵐ[volume] _
    rw [PaperLib.Analysis.Fourier.ofRealCLM_compLpL_realEuclideanLpMultiplierCLM kpEmbed_hm2
      anisotropicEmbedSym2_neg, ofSchwartz_antiderivDy, lp2CastCLM_toLp,
      ofRealCLM_compLpL_schwartz_toLp, ← SchwartzMap.lineDerivOp_postcompCLM]
    exact PaperLib.Analysis.Fourier.coeFn_euclideanLpMultiplierCLM_toLp kpEmbed_hm2 (∂_{e₁} φ)
  have hsum_pt : ∀ x : E₂,
      TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym0 (∂_{e₀} φ) x +
        TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym1 (∂_{e₀} (∂_{e₀} φ)) x +
        TauCeti.PDE.euclideanFourierMultiplierOp anisotropicEmbedSym2 (∂_{e₁} φ) x =
      ((∂_{e₀} g x : ℝ) : ℂ) := fun x ↦ by
    have hint_char : ∀ {m : E₂ → ℂ} {ψ : 𝓢(E₂, ℂ)},
        Integrable (fun ξ ↦ m ξ * 𝓕 ψ ξ) volume →
        Integrable (fun ξ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • (m ξ * 𝓕 ψ ξ)) volume := fun h ↦
      h.norm.mono' ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const)).aestronglyMeasurable.smul h.aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ by simp [Circle.smul_def, Circle.norm_coe])
    have hi0 := hint_char ((TauCeti.PDE.isEuclideanLpMultiplier_iff.1 kpEmbed_hm0).2 (∂_{e₀} φ)).1
    have hi1 :=
      hint_char ((TauCeti.PDE.isEuclideanLpMultiplier_iff.1 kpEmbed_hm1).2 (∂_{e₀} (∂_{e₀} φ))).1
    have hi2 := hint_char ((TauCeti.PDE.isEuclideanLpMultiplier_iff.1 kpEmbed_hm2).2 (∂_{e₁} φ)).1
    have hi01 : Integrable (fun ξ : E₂ ↦
        Real.fourierChar ⟪ξ, x⟫_ℝ • (anisotropicEmbedSym0 ξ * 𝓕 (∂_{e₀} φ) ξ) +
          Real.fourierChar ⟪ξ, x⟫_ℝ • (anisotropicEmbedSym1 ξ * 𝓕 (∂_{e₀} (∂_{e₀} φ)) ξ))
        volume := hi0.add hi1
    simp only [TauCeti.PDE.euclideanFourierMultiplierOp_apply, Real.fourierInv_eq]
    rw [← integral_add hi0 hi1, ← integral_add hi01 hi2]
    have hae_int : (fun ξ : E₂ ↦
          Real.fourierChar ⟪ξ, x⟫_ℝ • (anisotropicEmbedSym0 ξ * 𝓕 (∂_{e₀} φ) ξ) +
            Real.fourierChar ⟪ξ, x⟫_ℝ • (anisotropicEmbedSym1 ξ * 𝓕 (∂_{e₀} (∂_{e₀} φ)) ξ) +
            Real.fourierChar ⟪ξ, x⟫_ℝ • (anisotropicEmbedSym2 ξ * 𝓕 (∂_{e₁} φ) ξ)) =ᵐ[volume]
        fun ξ : E₂ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 (∂_{e₀} φ) ξ := by
      filter_upwards [ae_iff.mpr (by simpa using volume_coord_zero_eq_zero :
        volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ hξ
      rw [← smul_add, ← smul_add, kpEmbed_symbol_algebraic_identity φ hξ]
    rw [integral_congr_ae hae_int, ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe,
      FourierPair.fourierInv_fourier_eq (∂_{e₀} φ),
      show ∂_{e₀} φ = (∂_{e₀} g).postcompCLM Complex.ofRealCLM from
        SchwartzMap.lineDerivOp_postcompCLM g Complex.ofRealCLM e₀]
    rfl
  have hofR6_eq : ofR6 (lpSixCLM (ofSchwartz g)) = ofR6 t0 + ofR6 t1 + ofR6 t2 := by
    have hsplit : lpSixCLM (ofSchwartz g) = t0 + t1 + t2 := by
      simp only [lpSixCLM, add_apply, ContinuousLinearMap.comp_apply,
        valCLM_apply, dxCLM_apply, antiderivDyCLM_apply, t0, t1, t2]
    rw [hsplit, map_add, map_add]
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (lpSixCLM (ofSchwartz g)),
    Lp.coeFn_add (ofR6 t0) (ofR6 t1), Lp.coeFn_add (ofR6 t0 + ofR6 t1) (ofR6 t2),
    ht0, ht1, ht2, ofSchwartz_val_ae g] with x hx ha1 ha2 h0 h1 h2 hval
  apply Complex.ofReal_injective
  have hlhs : ((lpSixCLM (ofSchwartz g) x : ℝ) : ℂ) =
      (ofR6 (lpSixCLM (ofSchwartz g)) : E₂ → ℂ) x := by simpa [ofR6] using hx.symm
  rw [hlhs, hofR6_eq, ha2, Pi.add_apply, ha1, Pi.add_apply, h0, h1, h2, hsum_pt x, hval]

/-- Almost-everywhere identification `(lpSixCLM u : E₂ → ℝ) =ᵐ[volume] u.val` for every
`u : PlanarKPEnergy`. -/
theorem coeFn_lpSixCLM_ae (u : PlanarKPEnergy) :
    (lpSixCLM u : E₂ → ℝ) =ᵐ[volume] u.val := by
  have hex : ∀ n : ℕ, ∃ g : 𝓢(E₂, ℝ), dist (ofSchwartz g) u < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨g, rfl⟩, hlt⟩ := Metric.mem_closure_iff.mp
      (by rw [denseRange_ofSchwartz.closure_eq]; exact mem_univ u)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨g, by rwa [dist_comm]⟩
  choose g hg using hex
  have htend : Tendsto (fun n : ℕ ↦ ofSchwartz (g n)) atTop (𝓝 u) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hg n).trans_le ((one_div_le_one_div (by positivity)
        (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hN.le)⟩
  have h6 : TendstoInMeasure volume (fun n ↦ (lpSixCLM (ofSchwartz (g n)) : E₂ → ℝ))
      atTop (lpSixCLM u : E₂ → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp ((lpSixCLM.continuous.tendsto u).comp htend)
  have hval_tend : Tendsto (fun n : ℕ ↦ (ofSchwartz (g n)).val) atTop (𝓝 u.val) := by
    simpa only [Function.comp_def, valCLM_apply] using (valCLM.continuous.tendsto u).comp htend
  have h2 : TendstoInMeasure volume (fun n ↦ ((ofSchwartz (g n)).val : E₂ → ℝ))
      atTop (u.val : E₂ → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hval_tend
  exact tendstoInMeasure_ae_unique (h6.congr_left fun n ↦ coeFn_lpSixCLM_ofSchwartz (g n)) h2

/-- Injectivity of `lpSixCLM`. -/
theorem lpSixCLM_injective : Function.Injective lpSixCLM := fun u v huv ↦ by
  apply val_injective; apply Lp.ext
  filter_upwards [coeFn_lpSixCLM_ae u, coeFn_lpSixCLM_ae v] with z hu hv
  rw [← hu, huv, hv]

/-- Every element `u : PlanarKPEnergy` satisfies `u.val ∈ L⁶(ℝ²)`. -/
theorem val_memLp_six (u : PlanarKPEnergy) :
    MemLp (u.val : E₂ → ℝ) 6 (volume : Measure E₂) := by
  have h6 : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := ENNReal.ofReal_ofNat (n := 6)
  exact h6 ▸ (Lp.memLp (lpSixCLM u)).ae_eq (coeFn_lpSixCLM_ae u)

/-- Uniform $L^6$ Sobolev embedding bound on `PlanarKPEnergy`:
there exists `C > 0` such that `eLpNorm u.val 6 volume ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_norm_lpSix_le :
    ∃ C > 0, ∀ u : PlanarKPEnergy,
      eLpNorm (u.val : E₂ → ℝ) 6 (volume : Measure E₂) ≤ ENNReal.ofReal (C * ‖u‖) := by
  refine ⟨max ‖lpSixCLM‖ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u ↦ ?_⟩
  have h6 : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := ENNReal.ofReal_ofNat (n := 6)
  rw [← h6, ← eLpNorm_congr_ae (coeFn_lpSixCLM_ae u),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (lpSixCLM u)), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal ((lpSixCLM.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))

end EndpointLpSix

/-! ### Section 2: Interpolated $L^q$ Embeddings ($2 \le q \le 6$) -/

section InterpolatedLp

private lemma eLpNorm_interp_two_six {f : E₂ → ℝ} (hf2 : MemLp f 2 (volume : Measure E₂))
    (hf6 : MemLp f 6 (volume : Measure E₂)) {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    eLpNorm f (ENNReal.ofReal q) (volume : Measure E₂) ≤
      (eLpNorm f 2 (volume : Measure E₂)) ^ ((6 - q) / (2 * q)) *
        (eLpNorm f 6 (volume : Measure E₂)) ^ ((3 * q - 6) / (2 * q)) := by
  rcases hq2.eq_or_lt with rfl | hq2_lt
  · rw [ENNReal.ofReal_ofNat (n := 2)]; norm_num
  rcases hq6.eq_or_lt with rfl | hq6_lt
  · rw [ENNReal.ofReal_ofNat (n := 6)]; norm_num
  have hq0 : 0 < q := by linarith
  set α : ℝ := (6 - q) / 4
  set β : ℝ := (q - 2) / 4
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hαβ : α + β = 1 := by dsimp [α, β]; ring
  have hpq : (1 / α).HolderConjugate (1 / β) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_div, one_lt_inv₀ hα]; linarith, by
      simp only [one_div, inv_inv]; exact hαβ⟩
  have hmeas : AEMeasurable (fun z : E₂ ↦ ‖f z‖ₑ) volume := hf2.aestronglyMeasurable.eNorm
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hf2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf6.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofNat, one_div]
  have hsplit : (fun z : E₂ ↦ ‖f z‖ₑ ^ q) =
      fun z ↦ ‖f z‖ₑ ^ (2 * α) * ‖f z‖ₑ ^ (6 * β) := funext fun z ↦ by
    rw [← ENNReal.rpow_add_of_nonneg (2 * α) (6 * β) (by positivity) (by positivity)]
    congr 1; dsimp [α, β]; ring
  have hholder : ∫⁻ z : E₂, ‖f z‖ₑ ^ q ≤
      (∫⁻ z : E₂, ‖f z‖ₑ ^ (2 : ℝ)) ^ α * (∫⁻ z : E₂, ‖f z‖ₑ ^ (6 : ℝ)) ^ β := by
    rw [hsplit]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq (hmeas.pow_const _)
      (hmeas.pow_const _)).trans_eq ?_
    simp only [one_div, inv_inv]
    congr 2 <;> refine lintegral_congr fun z ↦ ?_
    · rw [← ENNReal.rpow_mul]; congr 1; field_simp [hα.ne']
    · rw [← ENNReal.rpow_mul]; congr 1; field_simp [hβ.ne']
  calc (∫⁻ z : E₂, ‖f z‖ₑ ^ q) ^ q⁻¹
      ≤ ((∫⁻ z : E₂, ‖f z‖ₑ ^ (2 : ℝ)) ^ α * (∫⁻ z : E₂, ‖f z‖ₑ ^ (6 : ℝ)) ^ β) ^ q⁻¹ :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = ((∫⁻ z : E₂, ‖f z‖ₑ ^ (2 : ℝ)) ^ α) ^ q⁻¹ *
          ((∫⁻ z : E₂, ‖f z‖ₑ ^ (6 : ℝ)) ^ β) ^ q⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ((∫⁻ z : E₂, ‖f z‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ ((6 - q) / (2 * q)) *
          ((∫⁻ z : E₂, ‖f z‖ₑ ^ (6 : ℝ)) ^ (6 : ℝ)⁻¹) ^ ((3 * q - 6) / (2 * q)) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> [skip; skip] <;> (dsimp [α, β]; field_simp [hq0.ne']; ring)

/-- Uniform $L^q(\mathbb{R}^2)$ Sobolev embedding bound for `2 ≤ q ≤ 6` on `PlanarKPEnergy`. -/
theorem exists_eLpNorm_val_le_of_two_le_le_six {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    ∃ C > 0, ∀ u : PlanarKPEnergy,
      eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal q) (volume : Measure E₂) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C₆, hC₆, hbd6⟩ := exists_norm_lpSix_le
  set C : ℝ := max C₆ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun u ↦ ?_⟩
  have h2 : eLpNorm (u.val : E₂ → ℝ) 2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.val), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal ((norm_val_le u).trans (by nlinarith [norm_nonneg u]))
  have h6 : eLpNorm (u.val : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal (C * ‖u‖) :=
    (hbd6 u).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))
  have hθ1 : 0 ≤ (6 - q) / (2 * q) := div_nonneg (by linarith) (by linarith)
  have hθ2 : 0 ≤ (3 * q - 6) / (2 * q) := div_nonneg (by linarith) (by linarith)
  have hθsum : (6 - q) / (2 * q) + (3 * q - 6) / (2 * q) = 1 := by
    field_simp [show q ≠ 0 by linarith]; ring
  calc eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal q) volume
      ≤ (eLpNorm (u.val : E₂ → ℝ) 2 volume) ^ ((6 - q) / (2 * q)) *
          (eLpNorm (u.val : E₂ → ℝ) 6 volume) ^ ((3 * q - 6) / (2 * q)) :=
        eLpNorm_interp_two_six (Lp.memLp u.val) (val_memLp_six u) hq2 hq6
    _ ≤ (ENNReal.ofReal (C * ‖u‖)) ^ ((6 - q) / (2 * q)) *
          (ENNReal.ofReal (C * ‖u‖)) ^ ((3 * q - 6) / (2 * q)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h2 hθ1) (ENNReal.rpow_le_rpow h6 hθ2)
    _ = ENNReal.ofReal (C * ‖u‖) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hθ1 hθ2, hθsum, ENNReal.rpow_one]

/-- Every element `u : PlanarKPEnergy` satisfies `u.val ∈ L^q(ℝ²)` for `2 ≤ q ≤ 6`. -/
theorem memLp_val_of_two_le_le_six {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) (u : PlanarKPEnergy) :
    MemLp (u.val : E₂ → ℝ) (ENNReal.ofReal q) (volume : Measure E₂) := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_val_le_of_two_le_le_six hq2 hq6
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith))).mpr
    ((hC u).trans_lt ENNReal.ofReal_lt_top)

private def toLpLM (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    PlanarKPEnergy →ₗ[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E₂) where
  toFun u := (memLp_val_of_two_le_le_six hq2 hq6 u).toLp (u.val : E₂ → ℝ)
  map_add' u v := Lp.ext <| by
    filter_upwards [(memLp_val_of_two_le_le_six hq2 hq6 (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_val_of_two_le_le_six hq2 hq6 u).toLp _)
        ((memLp_val_of_two_le_le_six hq2 hq6 v).toLp _),
      (memLp_val_of_two_le_le_six hq2 hq6 u).coeFn_toLp,
      (memLp_val_of_two_le_le_six hq2 hq6 v).coeFn_toLp,
      Lp.coeFn_add u.val v.val] with z h1 ha h2 h3 huv
    rw [h1, val_add, huv, ha, Pi.add_apply, Pi.add_apply, h2, h3]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_val_of_two_le_le_six hq2 hq6 (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_val_of_two_le_le_six hq2 hq6 u).toLp _),
      (memLp_val_of_two_le_le_six hq2 hq6 u).coeFn_toLp,
      Lp.coeFn_smul c u.val] with z h1 hs h2 hcu
    rw [h1, val_smul, hcu, RingHom.id_apply, hs, Pi.smul_apply, Pi.smul_apply, h2]

/-- Continuous linear embedding `PlanarKPEnergy →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume`
for `2 ≤ q ≤ 6`. -/
def toLpCLM (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) [Fact (1 ≤ ENNReal.ofReal q)] :
    PlanarKPEnergy →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E₂) :=
  (toLpLM q hq2 hq6).mkContinuous
    (exists_eLpNorm_val_le_of_two_le_le_six hq2 hq6).choose fun u ↦ by
    have hC := (exists_eLpNorm_val_le_of_two_le_le_six hq2 hq6).choose_spec
    have hle := hC.2 u
    change ‖(memLp_val_of_two_le_le_six hq2 hq6 u).toLp (u.val : E₂ → ℝ)‖ ≤ _
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_val_of_two_le_le_six hq2 hq6 u).coeFn_toLp]
    exact (ENNReal.toReal_le_toReal (memLp_val_of_two_le_le_six hq2 hq6 u).eLpNorm_ne_top
      ENNReal.ofReal_ne_top).mpr hle |>.trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.1.le (norm_nonneg u)))

/-- Evaluation formula for `toLpCLM`. -/
theorem toLpCLM_apply (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : PlanarKPEnergy) :
    toLpCLM q hq2 hq6 u = (memLp_val_of_two_le_le_six hq2 hq6 u).toLp (u.val : E₂ → ℝ) := by
  rfl

/-- Almost-everywhere agreement `(toLpCLM q hq2 hq6 u : E₂ → ℝ) =ᵐ[volume] u.val`. -/
theorem coeFn_toLpCLM_ae (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : PlanarKPEnergy) : (toLpCLM q hq2 hq6 u : E₂ → ℝ) =ᵐ[volume] u.val :=
  (memLp_val_of_two_le_le_six hq2 hq6 u).coeFn_toLp

/-- Injectivity of `toLpCLM`. -/
theorem toLpCLM_injective (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) [Fact (1 ≤ ENNReal.ofReal q)] :
    Function.Injective (toLpCLM q hq2 hq6) := fun u v huv ↦ by
  apply val_injective; apply Lp.ext
  filter_upwards [coeFn_toLpCLM_ae q hq2 hq6 u, coeFn_toLpCLM_ae q hq2 hq6 v] with z hu hv
  rw [← hu, huv, hv]

/-- Operator norm bound for `toLpCLM q hq2 hq6`. -/
theorem exists_norm_toLpCLM_le (q : ℝ) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C > 0, ∀ u : PlanarKPEnergy, ‖toLpCLM q hq2 hq6 u‖ ≤ C * ‖u‖ :=
  ⟨max ‖toLpCLM q hq2 hq6‖ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u ↦
    ((toLpCLM q hq2 hq6).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))⟩

/-- At the endpoint `q = 6`, `toLpCLM` coincides with `lpSixCLM`. -/
theorem toLpCLM_six_eq_lpSixCLM : toLpCLM 6 (by norm_num) le_rfl = lpSixCLM := by
  ext1 u; apply Lp.ext
  exact (coeFn_toLpCLM_ae 6 (by norm_num) le_rfl u).trans (coeFn_lpSixCLM_ae u).symm

/-- Integral power bound: for `2 ≤ q ≤ 6`, there exists `C > 0` such that every
`u : PlanarKPEnergy` has `|u.val|^q` integrable with `∫ z, |u.val z|^q ≤ C * ‖u‖^q`. -/
theorem exists_integral_abs_rpow_le_of_two_le_le_six {q : ℝ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    ∃ C > 0, ∀ u : PlanarKPEnergy,
      Integrable (fun z ↦ |u.val z| ^ q) (volume : Measure E₂) ∧
        ∫ z, |u.val z| ^ q ≤ C * ‖u‖ ^ q := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_eLpNorm_val_le_of_two_le_le_six hq2 hq6
  have hq0 : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨C₀ ^ q, Real.rpow_pos_of_pos hC₀ q, fun u ↦ ?_⟩
  have hmem := memLp_val_of_two_le_le_six hq2 hq6 u
  have hint : Integrable (fun z ↦ |u.val z| ^ q) (volume : Measure E₂) := by
    have h := (integrable_norm_rpow_iff (Lp.aestronglyMeasurable u.val) hq_ne0 hq_top).mpr hmem
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using h
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ z, |u.val z| ^ q) ≤ ENNReal.ofReal (C₀ ^ q * ‖u‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z ↦ by positivity)]
    have hlin : (∫⁻ z, ENNReal.ofReal (|u.val z| ^ q)) =
        (eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal q) volume) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top (Lp.aestronglyMeasurable u.val),
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    rw [hlin, ← Real.mul_rpow hC₀.le (norm_nonneg u),
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀.le (norm_nonneg u)) hq0.le]
    exact ENNReal.rpow_le_rpow (hbd u) hq0.le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal

/-- Weighted $L^q(\mathbb{R}^2)$ Sobolev embedding bound (`2 ≤ q ≤ 6`): if `W` is a.e. strongly
measurable with `0 < V₀ ≤ W z ≤ V₁` almost everywhere, then
`∫ |u.val|^q ≤ C * (weightedNormSq W u)^(q/2)`. -/
theorem weighted_lp_embedding {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W (volume : Measure E₂))
    {V₀ V₁ q : ℝ} (hV₀ : 0 < V₀) (hlo : ∀ᵐ z ∂(volume : Measure E₂), V₀ ≤ W z)
    (hhi : ∀ᵐ z ∂(volume : Measure E₂), W z ≤ V₁) (hq2 : 2 ≤ q) (hq6 : q ≤ 6) :
    ∃ C > 0, ∀ u : PlanarKPEnergy,
      Integrable (fun z ↦ |u.val z| ^ q) (volume : Measure E₂) ∧
        ∫ z, |u.val z| ^ q ≤ C * (weightedNormSq W u) ^ (q / 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_abs_rpow_le_of_two_le_le_six hq2 hq6
  set m : ℝ := min 1 V₀
  have hm : 0 < m := lt_min one_pos hV₀
  refine ⟨C₀ * m⁻¹ ^ (q / 2), mul_pos hC₀ (Real.rpow_pos_of_pos (inv_pos.mpr hm) _), fun u ↦ ?_⟩
  obtain ⟨hint, hint_le⟩ := hbd u
  obtain ⟨_, hlo_w, _⟩ := weightedNormSq_equiv hWm hV₀ hlo hhi u
  have hsq : ‖u‖ ^ 2 ≤ m⁻¹ * weightedNormSq W u := by
    rw [inv_mul_eq_div, le_div_iff₀ hm]; linarith
  have hw0 : 0 ≤ weightedNormSq W u := (mul_nonneg hm.le (sq_nonneg ‖u‖)).trans hlo_w
  refine ⟨hint, hint_le.trans ?_⟩
  have hrpow : ‖u‖ ^ q ≤ m⁻¹ ^ (q / 2) * (weightedNormSq W u) ^ (q / 2) := by
    calc ‖u‖ ^ q = (‖u‖ ^ (2 : ℕ)) ^ (q / 2) := by
          rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
          congr 1; push_cast; ring
      _ ≤ (m⁻¹ * weightedNormSq W u) ^ (q / 2) :=
          Real.rpow_le_rpow (sq_nonneg ‖u‖) hsq (by linarith)
      _ = m⁻¹ ^ (q / 2) * (weightedNormSq W u) ^ (q / 2) :=
          Real.mul_rpow (inv_nonneg.mpr hm.le) hw0
  calc C₀ * ‖u‖ ^ q ≤ C₀ * (m⁻¹ ^ (q / 2) * (weightedNormSq W u) ^ (q / 2)) :=
        mul_le_mul_of_nonneg_left hrpow hC₀.le
    _ = C₀ * m⁻¹ ^ (q / 2) * (weightedNormSq W u) ^ (q / 2) := by ring

end InterpolatedLp

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: there exists `u : PlanarKPEnergy` with strictly positive
`L⁶` norm `‖lpSixCLM u‖` and strictly positive integral `∫ z, |u.val z| ^ 6`. -/
theorem exists_nonzero_lpSixCLM :
    ∃ u : PlanarKPEnergy, 0 < ‖lpSixCLM u‖ ∧ 0 < ∫ z, |u.val z| ^ (6 : ℝ) := by
  obtain ⟨u, _, hval_pos, _⟩ := exists_nonzero_ofCompactSupport
  have hne : lpSixCLM u ≠ 0 := fun h0 ↦ by
    have hv0 : u.val = 0 := Lp.ext <| by
      filter_upwards [coeFn_lpSixCLM_ae u, Lp.coeFn_zero ℝ (ENNReal.ofReal 6) volume,
        Lp.coeFn_zero ℝ 2 volume] with z h1 h2 h3
      rw [← h1, h0, h2, h3]
    simp [hv0] at hval_pos
  have hnorm_pos : 0 < ‖lpSixCLM u‖ := norm_pos_iff.mpr hne
  have hint : Integrable (fun z ↦ |u.val z| ^ (6 : ℝ)) (volume : Measure E₂) :=
    ((exists_integral_abs_rpow_le_of_two_le_le_six (q := 6) (by norm_num) le_rfl).choose_spec.2
      u).1
  have heq_ofReal : ENNReal.ofReal (∫ z, |u.val z| ^ (6 : ℝ)) =
      ENNReal.ofReal (‖lpSixCLM u‖ ^ (6 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    have h6_ne0 : ENNReal.ofReal (6 : ℝ) ≠ 0 := by norm_num
    have h6_top : ENNReal.ofReal (6 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
    have hlin : (∫⁻ z, ENNReal.ofReal (|u.val z| ^ (6 : ℝ))) =
        (eLpNorm (u.val : E₂ → ℝ) (ENNReal.ofReal 6) volume) ^ (6 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h6_ne0 h6_top (Lp.aestronglyMeasurable u.val),
        ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      refine lintegral_congr fun z ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [hlin, ← eLpNorm_congr_ae (coeFn_lpSixCLM_ae u),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (lpSixCLM u)), ← Lp.norm_def,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hint_eq : ∫ z, |u.val z| ^ (6 : ℝ) = ‖lpSixCLM u‖ ^ (6 : ℝ) :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity) (by positivity)).mp
      heq_ofReal
  exact ⟨u, hnorm_pos, hint_eq ▸ Real.rpow_pos_of_pos hnorm_pos 6⟩

private def planarToProd : E₂ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planarToProd :
    MeasurePreserving planarToProd (volume : Measure E₂) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma planarToProd_symm_coord0 (x y : ℝ) : (planarToProd.symm (x, y)) 0 = x := rfl

/-- Negative sharpness witness: there exists a function `f ∈ L²(ℝ²) \ L⁶(ℝ²)`, showing that
`L²` membership alone does not imply `L⁶` integrability without the anisotropic derivatives
of `PlanarKPEnergy`. -/
theorem exists_memLp_two_not_memLp_six :
    ∃ f : E₂ → ℝ, MemLp f 2 (volume : Measure E₂) ∧ ¬ MemLp f 6 (volume : Measure E₂) := by
  let S : Set E₂ := planarToProd ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  let f : E₂ → ℝ := S.indicator fun z ↦ (z 0) ^ (-1 / 3 : ℝ)
  have hS : MeasurableSet S :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage planarToProd.measurable
  have hf_meas : AEStronglyMeasurable f (volume : Measure E₂) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.pow_const
      (-1 / 3 : ℝ)).indicator hS).aestronglyMeasurable
  have hfactor : ∀ (p : ℝ) (hp : 0 < p),
      (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ p) =
        fun q : ℝ × ℝ ↦
          (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-1 / 3 : ℝ) * p)) q.1 *
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.2 := fun p hp ↦ by
    ext ⟨x, y⟩
    have hmem : planarToProd.symm (x, y) ∈ S ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 := by
      simp [S]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hy, mul_one]
      have hfm : f (planarToProd.symm (x, y)) = x ^ (-1 / 3 : ℝ) := by
        simp only [f, indicator_of_mem (hmem.mpr ⟨hx, hy⟩), planarToProd_symm_coord0]
      rw [hfm, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
    · simp [f, hmem, hx, hy, Real.zero_rpow hp.ne']
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  refine ⟨f, ?_, ?_⟩
  · rw [← integrable_norm_rpow_iff hf_meas two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← volume_preserving_planarToProd.symm.integrable_comp_emb
      planarToProd.symm.measurableEmbedding]
    change Integrable (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ (2 : ℝ)) volume
    rw [hfactor 2 two_pos, Measure.volume_eq_prod]
    have hx_int : Integrable
        ((Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-1 / 3 : ℝ) * 2))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    have hy_int : Integrable ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const hvol_Ioo.ne
    exact hx_int.mul_prod hy_int
  · intro hf6
    have hint6 := (integrable_norm_rpow_iff hf_meas (by norm_num) ENNReal.ofNat_ne_top).mpr hf6
    simp only [ENNReal.toReal_ofNat] at hint6
    rw [← volume_preserving_planarToProd.symm.integrable_comp_emb
      planarToProd.symm.measurableEmbedding] at hint6
    change Integrable (fun q : ℝ × ℝ ↦ ‖f (planarToProd.symm q)‖ ^ (6 : ℝ)) volume at hint6
    rw [hfactor 6 (by norm_num), Measure.volume_eq_prod] at hint6
    have hae_y := hint6.prod_left_ae
    have hpos_Ioo : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Real.volume_Ioo]; norm_num
    obtain ⟨y, hy_mem, hy_int⟩ : ∃ y ∈ Set.Ioo (0 : ℝ) 1,
        Integrable (fun x : ℝ ↦
          (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ ((-1 / 3 : ℝ) * 6)) x *
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) y) volume := by
      by_contra h
      push Not at h
      exact hpos_Ioo (measure_mono_null (fun y hy ↦ h y hy) (ae_iff.mp hae_y))
    simp only [indicator_of_mem hy_mem, mul_one] at hy_int
    rw [integrable_indicator_iff measurableSet_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hy_int
    norm_num at hy_int

end Witnesses

end TauCeti.PlanarKPEnergy
