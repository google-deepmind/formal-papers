module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Lebesgue Measures and First-Order Weighted Hilbert–Sobolev Spaces

Develops weighted Lebesgue measures `MeasureTheory.weightedLebesgue`, the Cauchy–Schwarz local
embedding $L^2(\Omega, w\,dx) \hookrightarrow L^1_{\mathrm{loc}}(\Omega)$, and the complete
Hilbert–Sobolev space `WeightedSobolev.WeightedH1` with constructors and unit-weight isometry

## References

* A. Canale, *Multipolar potentials and weighted Hardy inequalities*, arXiv:2212.00835 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Weighted Lebesgue measure and Cauchy–Schwarz local embedding -/

namespace MeasureTheory

section WeightedMeasureBasic

variable {E : Type*} [MeasureSpace E]

/-- Weighted Lebesgue measure `w(x) dx` on `E` via `volume.withDensity (ENNReal.ofReal ∘ w)`. -/
@[expose] def weightedLebesgue (w : E → ℝ) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Defining formula for `MeasureTheory.weightedLebesgue`. -/
theorem weightedLebesgue_def (w : E → ℝ) :
    weightedLebesgue w = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

/-- The weighted Lebesgue measure with zero weight is zero. -/
@[simp, grind =] theorem weightedLebesgue_zero : weightedLebesgue (0 : E → ℝ) = 0 := by
  simp [weightedLebesgue_def]

/-- The weighted Lebesgue measure with constant unit weight equals `volume`. -/
@[simp, grind =] theorem weightedLebesgue_const_one :
    weightedLebesgue (fun _ : E ↦ (1 : ℝ)) = volume := by simp [weightedLebesgue_def]

/-- Lower Lebesgue integration against `weightedLebesgue w`. -/
theorem lintegral_weightedLebesgue {w : E → ℝ} (hw : AEMeasurable w volume) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂weightedLebesgue w = ∫⁻ x, ENNReal.ofReal (w x) * f x ∂volume :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hw.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- Bochner integration against `weightedLebesgue w` for a.e. nonnegative `w`. -/
theorem integral_weightedLebesgue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → ℝ} (hw_meas : AEMeasurable w volume) (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x)
    (f : E → F) : ∫ x, f x ∂weightedLebesgue w = ∫ x, w x • f x ∂volume := by
  rw [weightedLebesgue_def, integral_withDensity_eq_integral_toReal_smul₀ hw_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw_nonneg.mono fun _ hx ↦ by dsimp; rw [ENNReal.toReal_ofReal hx])

/-- Scalar Bochner integration against `weightedLebesgue w` for a.e. nonnegative `w`. -/
theorem integral_weightedLebesgue_real {w : E → ℝ} (hw_meas : AEMeasurable w volume)
    (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x) (g : E → ℝ) :
    ∫ x, g x ∂weightedLebesgue w = ∫ x, g x * w x ∂volume :=
  (integral_weightedLebesgue hw_meas hw_nonneg g).trans
    (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

/-- Integrability under `weightedLebesgue w` iff `w • f` is integrable under `volume`. -/
theorem integrable_weightedLebesgue_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → ℝ} {f : E → F} (hw_meas : AEStronglyMeasurable w volume)
    (hw_nonneg : ∀ᵐ x ∂volume, 0 ≤ w x) :
    Integrable f (weightedLebesgue w) ↔ Integrable (fun x ↦ w x • f x) volume := by
  rw [weightedLebesgue_def, integrable_withDensity_iff_integrable_smul₀'
    hw_meas.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (hw_nonneg.mono fun _ hx ↦ by dsimp; rw [ENNReal.toReal_ofReal hx])

/-- Global mutual absolute continuity between `weightedLebesgue w` and `volume` when `w > 0` a.e. -/
theorem ae_weightedLebesgue_iff {w : E → ℝ} {P : E → Prop} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume, 0 < w x) :
    (∀ᵐ x ∂weightedLebesgue w, P x) ↔ ∀ᵐ x ∂volume, P x := by
  rw [weightedLebesgue_def, ae_withDensity_iff' hw_meas.ennreal_ofReal]
  exact ⟨fun h ↦ (h.and hw_pos).mono fun _ ⟨hx, hp⟩ ↦ hx (ENNReal.ofReal_pos.mpr hp).ne',
    fun h ↦ h.mono fun _ hx _ ↦ hx⟩

end WeightedMeasureBasic

section WeightedMeasureRestrict

variable {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]

/-- Set lower Lebesgue integration against `weightedLebesgue w`. -/
theorem setLIntegral_weightedLebesgue {w : E → ℝ} (hw : AEMeasurable w volume)
    (f : E → ℝ≥0∞) (s : Set E) :
    ∫⁻ x in s, f x ∂weightedLebesgue w = ∫⁻ x in s, ENNReal.ofReal (w x) * f x ∂volume :=
  setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' volume s
    hw.ennreal_ofReal.restrict f (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)

/-- Restricted mutual absolute continuity between `(weightedLebesgue w).restrict Ω` and
`volume.restrict Ω` when `w > 0` a.e. on `Ω`. -/
theorem ae_restrict_weightedLebesgue_iff {w : E → ℝ} {Ω : Set E} {P : E → Prop}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) :
    (∀ᵐ x ∂(weightedLebesgue w).restrict Ω, P x) ↔ ∀ᵐ x ∂volume.restrict Ω, P x := by
  rw [weightedLebesgue_def, restrict_withDensity' Ω,
    ae_withDensity_iff' hw_meas.ennreal_ofReal.restrict]
  exact ⟨fun h ↦ (h.and hw_pos).mono fun _ ⟨hx, hp⟩ ↦ hx (ENNReal.ofReal_pos.mpr hp).ne',
    fun h ↦ h.mono fun _ hx _ ↦ hx⟩

end WeightedMeasureRestrict

section EuclideanMeasureEmbeddings

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Totalization-safe criterion for `w > 0` a.e. and `w⁻¹ ∈ L¹_loc(E)`. -/
theorem ae_pos_and_locallyIntegrable_inv_iff_setLIntegral_inv_lt_top {w : E → ℝ}
    (hw_meas : AEMeasurable w volume) :
    ((∀ᵐ x ∂volume, 0 < w x) ∧ LocallyIntegrable (fun x ↦ (w x)⁻¹) volume) ↔
      ∀ K : Set E, IsCompact K → ∫⁻ x in K, (ENNReal.ofReal (w x))⁻¹ ∂volume < ⊤ := by
  refine ⟨fun ⟨hw_pos, hloc⟩ K hK ↦ ?_, fun hK_fin ↦ ?_⟩
  · have hae : (fun x ↦ (ENNReal.ofReal (w x))⁻¹) =ᵐ[volume.restrict K] fun x ↦ ‖(w x)⁻¹‖ₑ :=
      (ae_restrict_of_ae hw_pos).mono fun x hx ↦ by
        dsimp only; rw [← ENNReal.ofReal_inv_of_pos hx, Real.eNorm_eq_ofReal (inv_nonneg.mpr hx.le)]
    rw [lintegral_congr_ae hae]; exact (hloc.integrableOn_isCompact hK).hasFiniteIntegral
  · have hw_pos : ∀ᵐ x ∂volume, 0 < w x := by
      have huniv : ∀ᵐ x ∂volume.restrict (⋃ n : ℕ, compactCovering E n), 0 < w x :=
        (ae_restrict_iUnion_iff _ _).mpr fun n ↦ (ae_lt_top' hw_meas.ennreal_ofReal.inv.restrict
          (hK_fin _ (isCompact_compactCovering E n)).ne).mono fun _ hx ↦
            ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (ENNReal.inv_ne_top.mp hx.ne))
      simpa only [iUnion_compactCovering, Measure.restrict_univ] using huniv
    refine ⟨hw_pos, fun x ↦ ?_⟩
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
    refine ⟨K, hKn, hw_meas.inv.aestronglyMeasurable.restrict, ?_⟩
    have hae : (fun y ↦ ‖(w y)⁻¹‖ₑ) =ᵐ[volume.restrict K] fun y ↦ (ENNReal.ofReal (w y))⁻¹ :=
      (ae_restrict_of_ae hw_pos).mono fun y hy ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hy.le), ENNReal.ofReal_inv_of_pos hy]
    change ∫⁻ y in K, ‖(w y)⁻¹‖ₑ ∂volume < ⊤
    rw [lintegral_congr_ae hae]; exact hK_fin K hKc

private theorem absolutelyContinuous_restrict_weightedLebesgue {w : E → ℝ} {Ω : Opens E}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) :
    volume.restrict Ω ≪ (weightedLebesgue w).restrict Ω :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ by
    rwa [measure_eq_zero_iff_ae_notMem, ← ae_restrict_weightedLebesgue_iff hw_meas hw_pos,
      ← measure_eq_zero_iff_ae_notMem]

/-- Quantitative Cauchy–Schwarz bound on subsets `K ⊆ Ω` for `weightedLebesgue w`. -/
theorem setLIntegral_enorm_le_eLpNorm_weightedLebesgue_mul {F : Type*} [NormedAddCommGroup F]
    {w : E → ℝ} {Ω : Opens E} {K : Set E} {u : E → F} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (hKΩ : K ⊆ (Ω : Set E))
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    ∫⁻ x in K, ‖u x‖ₑ ∂volume ≤ eLpNorm u 2 ((weightedLebesgue w).restrict Ω) *
      (∫⁻ x in K, ENNReal.ofReal ((w x)⁻¹) ∂volume) ^ (1 / 2 : ℝ) := by
  have hcongr : (fun x ↦ ‖u x‖ₑ) =ᵐ[volume.restrict K] fun x ↦
      (ENNReal.ofReal (w x) * ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (w⁻¹ x) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_mono (Measure.restrict_mono hKΩ le_rfl) hw_pos] with x hx
    rw [Pi.inv_apply, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, ENNReal.rpow_one, mul_comm _ ‖u x‖ₑ, mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hx.le,
      mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
  rw [lintegral_congr_ae hcongr]
  refine (ENNReal.lintegral_mul_norm_pow_le (hw_meas.ennreal_ofReal.restrict.mul
    ((hu.mono_measure (Measure.restrict_mono hKΩ le_rfl)).eNorm.pow_const 2))
    hw_meas.inv.ennreal_ofReal.restrict (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by ring)).trans ?_
  simp only [Pi.inv_apply]; gcongr
  have hu_w : AEStronglyMeasurable u ((weightedLebesgue w).restrict Ω) := by
    rw [weightedLebesgue_def, restrict_withDensity' (Ω : Set E)]
    exact hu.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_w,
    ENNReal.toReal_ofNat, one_div, setLIntegral_weightedLebesgue hw_meas]
  simp only [Pi.mul_apply, ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow (lintegral_mono' (Measure.restrict_mono hKΩ le_rfl) le_rfl)
    (by positivity)

/-- Cauchy–Schwarz embedding `L²(Ω, w dx) ↪ L¹_loc(Ω, dx)` under `w > 0` a.e. and
`w⁻¹ ∈ L¹_loc(Ω)`. -/
theorem locallyIntegrableOn_of_memLp_weightedLebesgue {F : Type*} [NormedAddCommGroup F]
    {w : E → ℝ} {Ω : Opens E} {u : E → F} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x)
    (hw_inv : LocallyIntegrableOn (fun x ↦ (w x)⁻¹) Ω volume)
    (hu : MemLp u 2 ((weightedLebesgue w).restrict Ω)) : LocallyIntegrableOn u Ω volume := by
  have hu_vol := hu.aestronglyMeasurable.mono_ac
    (absolutelyContinuous_restrict_weightedLebesgue hw_meas hw_pos)
  refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦
    ⟨hu_vol.mono_measure (Measure.restrict_mono hKΩ le_rfl),
      (setLIntegral_enorm_le_eLpNorm_weightedLebesgue_mul hw_meas hw_pos hKΩ hu_vol).trans_lt ?_⟩
  exact ENNReal.mul_lt_top hu.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
        (hw_inv.integrableOn_compact_subset hKΩ hK).hasFiniteIntegral).ne)

end EuclideanMeasureEmbeddings

end MeasureTheory

/-! ### Distributional weighted Hilbert–Sobolev space `WeightedH1 w Ω` -/

namespace WeightedSobolev

section WeightedH1Context

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

private lemma memLp_assembleJet {μ : Measure E} {Ω : Opens E}
    (u : Lp ℝ 2 (μ.restrict Ω)) (g : Lp E 2 (μ.restrict Ω)) :
    MemLp (fun x ↦ WithLp.toLp 2 (u x, g x)) 2 (μ.restrict Ω) :=
  MemLp.of_fst_of_snd_prodLp ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private def assembleJet {μ : Measure E} {Ω : Opens E}
    (u : Lp ℝ 2 (μ.restrict Ω)) (g : Lp E 2 (μ.restrict Ω)) : Sobolev1JetLp μ Ω 2 :=
  (memLp_assembleJet u g).toLp fun x ↦ WithLp.toLp 2 (u x, g x)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma value_assembleJet {μ : Measure E} {Ω : Opens E}
    (u : Lp ℝ 2 (μ.restrict Ω)) (g : Lp E 2 (μ.restrict Ω)) :
    Sobolev1JetLp.value (assembleJet u g) = u := Lp.ext <| by
  filter_upwards [Sobolev1JetLp.value_apply_ae (assembleJet u g),
    (memLp_assembleJet u g).coeFn_toLp] with x hv ha; rw [hv, assembleJet, ha, WithLp.toLp_fst]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma gradient_assembleJet {μ : Measure E} {Ω : Opens E}
    (u : Lp ℝ 2 (μ.restrict Ω)) (g : Lp E 2 (μ.restrict Ω)) :
    Sobolev1JetLp.gradient (assembleJet u g) = g := Lp.ext <| by
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (assembleJet u g),
    (memLp_assembleJet u g).coeFn_toLp] with x hg ha; rw [hg, assembleJet, ha, WithLp.toLp_snd]

/-- Membership predicate for `H¹(Ω, w dx)`. -/
def MemWeightedH1 (w : E → ℝ) (Ω : Opens E) (u : E → ℝ) : Prop :=
  MemLp u 2 ((weightedLebesgue w).restrict Ω) ∧
    ∃ g : E → E, MemLp g 2 ((weightedLebesgue w).restrict Ω) ∧
      HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))

/-- Unfolding characterization of `WeightedSobolev.MemWeightedH1`. -/
theorem memWeightedH1_def {w : E → ℝ} {Ω : Opens E} {u : E → ℝ} :
    MemWeightedH1 w Ω u ↔ MemLp u 2 ((weightedLebesgue w).restrict Ω) ∧
      ∃ g : E → E, MemLp g 2 ((weightedLebesgue w).restrict Ω) ∧
        HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) := Iff.rfl

/-- Submodule of `Sobolev1JetLp (weightedLebesgue w) Ω 2` representing `H¹(Ω, w dx)`. -/
def weightedH1Submodule (w : E → ℝ) (Ω : Opens E) :
    Submodule ℝ (Sobolev1JetLp (weightedLebesgue w) Ω 2) where
  carrier := {J | ∃ (u₀ : E → ℝ) (g₀ : E → E),
    (⇑(Sobolev1JetLp.value J) =ᵐ[(weightedLebesgue w).restrict Ω] u₀) ∧
    (⇑(Sobolev1JetLp.gradient J) =ᵐ[(weightedLebesgue w).restrict Ω] g₀) ∧
    HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))}
  zero_mem' := ⟨0, 0, by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _,
    by rw [map_zero]; exact Lp.coeFn_zero E 2 _,
    by convert hasWeakFDerivOn_zero (μ := volume) (Ω := Ω) (F := ℝ) with x; simp⟩
  add_mem' := by
    rintro J₁ J₂ ⟨u₁, g₁, hu₁, hg₁, hd₁⟩ ⟨u₂, g₂, hu₂, hg₂, hd₂⟩
    refine ⟨u₁ + u₂, g₁ + g₂, ?_, ?_, by convert hd₁.add hd₂ using 1; ext x v; simp [map_add]⟩
    · simpa [map_add] using (Lp.coeFn_add _ _).trans (hu₁.add hu₂)
    · simpa [map_add] using (Lp.coeFn_add _ _).trans (hg₁.add hg₂)
  smul_mem' := by
    rintro c J ⟨u₀, g₀, hu₀, hg₀, hd₀⟩
    refine ⟨c • u₀, c • g₀, ?_, ?_, by convert hd₀.const_smul c using 1; ext x v; simp [map_smul]⟩
    · simpa [map_smul] using (Lp.coeFn_smul _ _).trans (hu₀.const_smul c)
    · simpa [map_smul] using (Lp.coeFn_smul _ _).trans (hg₀.const_smul c)

/-- Characterization of `weightedH1Submodule w Ω` via unweighted `HasWeakFDerivOn` when `w > 0`
a.e. on `Ω`. -/
theorem mem_weightedH1Submodule_iff_hasWeakFDerivOn {w : E → ℝ} {Ω : Opens E}
    {J : Sobolev1JetLp (weightedLebesgue w) Ω 2}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) :
    J ∈ weightedH1Submodule w Ω ↔ HasWeakFDerivOn volume Ω (Sobolev1JetLp.value J)
      (fun x ↦ innerSL ℝ (Sobolev1JetLp.gradient J x)) :=
  ⟨fun ⟨_, _, hu₀, hg₀, hd⟩ ↦
    (hd.congr_ae (((ae_restrict_weightedLebesgue_iff hw_meas hw_pos).mp hu₀).mono fun _ h ↦
      h.symm)).congr_ae_deriv (((ae_restrict_weightedLebesgue_iff hw_meas hw_pos).mp hg₀).mono
        fun _ h ↦ congrArg (innerSL ℝ) h.symm),
    fun hd ↦ ⟨_, _, EventuallyEq.rfl, EventuallyEq.rfl, hd⟩⟩

private theorem tendsto_setLIntegral_enorm_sub_of_tendsto_weightedLp
    {F : Type*} [NormedAddCommGroup F] {w : E → ℝ} {Ω V : Opens E}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x)
    (hw_inv : LocallyIntegrableOn (fun x ↦ (w x)⁻¹) Ω volume)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω)
    {f_seq : ℕ → Lp F 2 ((weightedLebesgue w).restrict Ω)}
    {f : Lp F 2 ((weightedLebesgue w).restrict Ω)} (htend : Tendsto f_seq atTop (𝓝 f)) :
    Tendsto (fun n ↦ ∫⁻ x in (V : Set E), ‖f_seq n x - f x‖ₑ ∂volume) atTop (𝓝 0) := by
  set C : ℝ≥0∞ := (∫⁻ x in closure (V : Set E), ENNReal.ofReal ((w x)⁻¹) ∂volume) ^ (1 / 2 : ℝ)
  have hC_lt_top : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
        (hw_inv.integrableOn_compact_subset hVΩ hVc).hasFiniteIntegral).ne
  have hbound : ∀ n, ∫⁻ x in (V : Set E), ‖f_seq n x - f x‖ₑ ∂volume ≤
      eLpNorm (f_seq n - f) 2 ((weightedLebesgue w).restrict Ω) * C := fun n ↦ by
    have hsub_ae_V : (fun x ↦ ‖f_seq n x - f x‖ₑ) =ᵐ[volume.restrict (V : Set E)]
        fun x ↦ ‖(f_seq n - f) x‖ₑ := by
      filter_upwards [ae_mono (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)
        ((ae_restrict_weightedLebesgue_iff hw_meas hw_pos).mp (Lp.coeFn_sub (f_seq n) f))]
        with _ hx; rw [hx, Pi.sub_apply]
    calc ∫⁻ x in (V : Set E), ‖f_seq n x - f x‖ₑ ∂volume
        = ∫⁻ x in (V : Set E), ‖(f_seq n - f) x‖ₑ ∂volume := lintegral_congr_ae hsub_ae_V
      _ ≤ ∫⁻ x in closure (V : Set E), ‖(f_seq n - f) x‖ₑ ∂volume :=
          lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
      _ ≤ eLpNorm (f_seq n - f) 2 ((weightedLebesgue w).restrict Ω) * C :=
          setLIntegral_enorm_le_eLpNorm_weightedLebesgue_mul hw_meas hw_pos hVΩ
            ((Lp.aestronglyMeasurable _).mono_ac
              (absolutelyContinuous_restrict_weightedLebesgue hw_meas hw_pos))
  have heLp : Tendsto (fun n ↦ eLpNorm (f_seq n - f) 2 ((weightedLebesgue w).restrict Ω))
      atTop (𝓝 0) := by
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp htend)
    rw [ENNReal.ofReal_zero] at hofReal
    exact hofReal.congr fun n ↦ by simp only [Function.comp_apply, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f_seq n - f))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
  simpa using ENNReal.Tendsto.mul_const heLp (Or.inr hC_lt_top.ne)

/-- Under `w > 0` a.e. on `Ω` and `w⁻¹ ∈ L¹_loc(Ω)`, `weightedH1Submodule w Ω` is closed. -/
theorem isClosed_weightedH1Submodule {w : E → ℝ} {Ω : Opens E}
    (hw_meas : AEMeasurable w volume) (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x)
    (hw_inv : LocallyIntegrableOn (fun x ↦ (w x)⁻¹) Ω volume) :
    IsClosed (weightedH1Submodule w Ω : Set (Sobolev1JetLp (weightedLebesgue w) Ω 2)) := by
  refine IsSeqClosed.isClosed fun J_seq J hmem htend ↦ ?_
  rw [SetLike.mem_coe, mem_weightedH1Submodule_iff_hasWeakFDerivOn hw_meas hw_pos,
    hasWeakFDerivOn_iff_forall_isCompact_closure]; intro V hVc hVΩ
  have hVO : (V : Set E) ⊆ Ω := subset_closure.trans hVΩ
  have hg_loc := (locallyIntegrableOn_of_memLp_weightedLebesgue hw_meas hw_pos hw_inv
    (Lp.memLp (Sobolev1JetLp.gradient J))).mono_set hVO
  refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((locallyIntegrableOn_of_memLp_weightedLebesgue hw_meas hw_pos hw_inv
      (Lp.memLp (Sobolev1JetLp.value J))).mono_set hVO)
    (fun v ↦ by simpa only [Function.comp_def, innerSLFlip_apply_apply, innerSL_apply_apply] using
      (innerSLFlip ℝ v).locallyIntegrableOn_comp hg_loc)
    (fun n ↦ ((mem_weightedH1Submodule_iff_hasWeakFDerivOn hw_meas hw_pos).mp (hmem n)).mono hVO)
    (tendsto_setLIntegral_enorm_sub_of_tendsto_weightedLp hw_meas hw_pos hw_inv hVc hVΩ
      ((Sobolev1JetLp.value.continuous.tendsto J).comp htend)) ?_
  refine (tendsto_setLIntegral_enorm_sub_of_tendsto_weightedLp hw_meas hw_pos hw_inv hVc hVΩ
    ((Sobolev1JetLp.gradient.continuous.tendsto J).comp htend)).congr
    fun _ ↦ lintegral_congr fun _ ↦ by
      rw [Function.comp_apply, ← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-- The first-order weighted Hilbert–Sobolev space `H¹(Ω, w dx)`. -/
@[expose] def WeightedH1 (w : E → ℝ) (Ω : Opens E) : Type _ := weightedH1Submodule w Ω

/-- Normed additive commutative group structure on `WeightedH1 w Ω`. -/
instance instNormedAddCommGroupWeightedH1 {w : E → ℝ} {Ω : Opens E} :
    NormedAddCommGroup (WeightedH1 w Ω) :=
  inferInstanceAs (NormedAddCommGroup (weightedH1Submodule w Ω))

/-- Real inner product space structure on `WeightedH1 w Ω`. -/
instance instInnerProductSpaceRealWeightedH1 {w : E → ℝ} {Ω : Opens E} :
    InnerProductSpace ℝ (WeightedH1 w Ω) :=
  inferInstanceAs (InnerProductSpace ℝ (weightedH1Submodule w Ω))

namespace WeightedH1

section WeightedH1Space

variable {w : E → ℝ} {Ω : Opens E}

/-- Completeness of `WeightedH1 w Ω` when `w > 0` a.e. on `Ω` and `w⁻¹ ∈ L¹_loc(Ω)`. -/
theorem completeSpace (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x)
    (hw_inv : LocallyIntegrableOn (fun x ↦ (w x)⁻¹) Ω volume) : CompleteSpace (WeightedH1 w Ω) :=
  (isClosed_weightedH1Submodule hw_meas hw_pos hw_inv).completeSpace_coe

/-- Canonical linear isometric embedding of `WeightedH1 w Ω` into `Sobolev1JetLp`. -/
def subtypeₗᵢ : WeightedH1 w Ω →ₗᵢ[ℝ] Sobolev1JetLp (weightedLebesgue w) Ω 2 :=
  (weightedH1Submodule w Ω).subtypeₗᵢ

/-- Continuous linear projection from `WeightedH1 w Ω` to its value component. -/
@[expose] def valueL : WeightedH1 w Ω →L[ℝ] Lp ℝ 2 ((weightedLebesgue w).restrict Ω) :=
  Sobolev1JetLp.value.comp (weightedH1Submodule w Ω).subtypeL

/-- The weighted `L²` value component of `u : WeightedH1 w Ω`. -/
@[expose] def value (u : WeightedH1 w Ω) : Lp ℝ 2 ((weightedLebesgue w).restrict Ω) := valueL u

private lemma value_eq_jet_value (u : WeightedH1 w Ω) :
    value u = Sobolev1JetLp.value u.val := rfl

/-- `WeightedH1.valueL` applied to `u` equals `WeightedH1.value u`. -/
@[simp, grind =] theorem valueL_apply (u : WeightedH1 w Ω) : valueL u = value u := rfl

/-- Value component of `0 : WeightedH1 w Ω`. -/
@[simp, grind =] theorem value_zero : value (0 : WeightedH1 w Ω) = 0 := map_zero valueL

/-- Value component of a sum in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem value_add (u v : WeightedH1 w Ω) :
    value (u + v) = value u + value v := map_add valueL u v

/-- Value component of a negation in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem value_neg (u : WeightedH1 w Ω) : value (-u) = -value u := map_neg valueL u

/-- Value component of a difference in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem value_sub (u v : WeightedH1 w Ω) :
    value (u - v) = value u - value v := map_sub valueL u v

/-- Value component of a scalar multiple in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem value_smul (c : ℝ) (u : WeightedH1 w Ω) :
    value (c • u) = c • value u := map_smul valueL c u

/-- Continuous linear projection from `WeightedH1 w Ω` to its weak-gradient component. -/
@[expose] def gradientL : WeightedH1 w Ω →L[ℝ] Lp E 2 ((weightedLebesgue w).restrict Ω) :=
  Sobolev1JetLp.gradient.comp (weightedH1Submodule w Ω).subtypeL

/-- The weighted `L²` weak-gradient component of `u : WeightedH1 w Ω`. -/
@[expose] def gradient (u : WeightedH1 w Ω) : Lp E 2 ((weightedLebesgue w).restrict Ω) :=
  gradientL u

private lemma gradient_eq_jet_gradient (u : WeightedH1 w Ω) :
    gradient u = Sobolev1JetLp.gradient u.val := rfl

/-- `WeightedH1.gradientL` applied to `u` equals `WeightedH1.gradient u`. -/
@[simp, grind =] theorem gradientL_apply (u : WeightedH1 w Ω) : gradientL u = gradient u := rfl

/-- Weak-gradient component of `0 : WeightedH1 w Ω`. -/
@[simp, grind =] theorem gradient_zero : gradient (0 : WeightedH1 w Ω) = 0 := map_zero gradientL

/-- Weak-gradient component of a sum in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem gradient_add (u v : WeightedH1 w Ω) :
    gradient (u + v) = gradient u + gradient v := map_add gradientL u v

/-- Weak-gradient component of a negation in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem gradient_neg (u : WeightedH1 w Ω) :
    gradient (-u) = -gradient u := map_neg gradientL u

/-- Weak-gradient component of a difference in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem gradient_sub (u v : WeightedH1 w Ω) :
    gradient (u - v) = gradient u - gradient v := map_sub gradientL u v

/-- Weak-gradient component of a scalar multiple in `WeightedH1 w Ω`. -/
@[simp, grind =] theorem gradient_smul (c : ℝ) (u : WeightedH1 w Ω) :
    gradient (c • u) = c • gradient u := map_smul gradientL c u

/-- Jet value of `WeightedH1.subtypeₗᵢ u` equals `WeightedH1.value u`. -/
@[simp, grind =] theorem value_subtypeₗᵢ (u : WeightedH1 w Ω) :
    Sobolev1JetLp.value (subtypeₗᵢ u) = value u := (value_eq_jet_value u).symm

/-- Jet gradient of `WeightedH1.subtypeₗᵢ u` equals `WeightedH1.gradient u`. -/
@[simp, grind =] theorem gradient_subtypeₗᵢ (u : WeightedH1 w Ω) :
    Sobolev1JetLp.gradient (subtypeₗᵢ u) = gradient u := (gradient_eq_jet_gradient u).symm

/-- Extensionality for `WeightedH1 w Ω` in terms of value and gradient components. -/
@[ext] theorem ext {u v : WeightedH1 w Ω} (hvalue : value u = value v)
    (hgradient : gradient u = gradient v) : u = v := Subtype.ext <|
  Sobolev1JetLp.ext (by rwa [← value_eq_jet_value, ← value_eq_jet_value])
    (by rwa [← gradient_eq_jet_gradient, ← gradient_eq_jet_gradient])

/-- When `w > 0` a.e. on `Ω`, `value u` has unweighted weak derivative `gradient u` on `Ω`. -/
theorem hasWeakFDerivOn (u : WeightedH1 w Ω) (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) :
    HasWeakFDerivOn volume Ω (value u) (fun x ↦ innerSL ℝ (gradient u x)) := by
  rw [value_eq_jet_value, gradient_eq_jet_gradient]
  exact (mem_weightedH1Submodule_iff_hasWeakFDerivOn hw_meas hw_pos).mp u.property

/-- Uniqueness of `u : WeightedH1 w Ω` by `WeightedH1.value u` when `w > 0` a.e. on `Ω`. -/
theorem ext_value {u v : WeightedH1 w Ω} (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) (hvalue : value u = value v) : u = v :=
  ext hvalue (Lp.ext <| (ae_restrict_weightedLebesgue_iff hw_meas hw_pos).mpr <|
    ((u.hasWeakFDerivOn hw_meas hw_pos).ae_eq (by
      simpa only [hvalue] using v.hasWeakFDerivOn hw_meas hw_pos)).mono fun _ h ↦ innerSL_inj.mp h)

/-- Value representative of `u : WeightedH1 w Ω` satisfies `MemWeightedH1 w Ω`. -/
theorem memWeightedH1 (u : WeightedH1 w Ω) (hw_meas : AEMeasurable w volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < w x) : MemWeightedH1 w Ω (value u) :=
  ⟨Lp.memLp _, gradient u, Lp.memLp _, u.hasWeakFDerivOn hw_meas hw_pos⟩

/-- Norm bound `‖WeightedH1.value u‖ ≤ ‖u‖`. -/
theorem norm_value_le (u : WeightedH1 w Ω) : ‖value u‖ ≤ ‖u‖ :=
  value_eq_jet_value u ▸ Sobolev1JetLp.norm_value_le u.val

/-- Norm bound `‖WeightedH1.gradient u‖ ≤ ‖u‖`. -/
theorem norm_gradient_le (u : WeightedH1 w Ω) : ‖gradient u‖ ≤ ‖u‖ :=
  gradient_eq_jet_gradient u ▸ Sobolev1JetLp.norm_gradient_le u.val

/-- Triangle bound `‖u‖ ≤ ‖WeightedH1.value u‖ + ‖WeightedH1.gradient u‖`. -/
theorem norm_le_norm_value_add_norm_gradient (u : WeightedH1 w Ω) :
    ‖u‖ ≤ ‖value u‖ + ‖gradient u‖ :=
  value_eq_jet_value u ▸ gradient_eq_jet_gradient u ▸
    Sobolev1JetLp.norm_le_norm_value_add_norm_gradient u.val

/-- Squared graph norm identity `‖u‖² = ‖WeightedH1.value u‖² + ‖WeightedH1.gradient u‖²`. -/
theorem norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : WeightedH1 w Ω) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖gradient u‖ ^ 2 :=
  value_eq_jet_value u ▸ gradient_eq_jet_gradient u ▸
    Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val

/-- Squared graph norm identity on `Ω` as weighted `L²` integrals. -/
theorem norm_sq_eq (u : WeightedH1 w Ω) : ‖u‖ ^ 2 =
    (∫ x in Ω, (value u x) ^ 2 ∂weightedLebesgue w) +
      ∫ x in Ω, ‖gradient u x‖ ^ 2 ∂weightedLebesgue w := by
  rw [u.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← Lp.integral_norm_sq_eq_norm_sq (value u), ← Lp.integral_norm_sq_eq_norm_sq (gradient u)]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Convergence in `WeightedH1 w Ω` iff weighted `L²` convergence of value and gradient. -/
theorem tendsto_iff_value_gradient {I : Type*} {l : Filter I} {v : I → WeightedH1 w Ω}
    {u : WeightedH1 w Ω} : Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ value (v i)) l (𝓝 (value u)) ∧
        Tendsto (fun i ↦ gradient (v i)) l (𝓝 (gradient u)) := by
  refine ⟨fun h ↦ ⟨by simpa only [Function.comp_def, valueL_apply] using
      (valueL.continuous.tendsto u).comp h,
    by simpa only [Function.comp_def, gradientL_apply] using
      (gradientL.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hv.add hg)
  simpa only [← value_sub, ← gradient_sub] using (v i - u).norm_le_norm_value_add_norm_gradient

/-! ### Constructors for `WeightedH1` -/

/-- Construct `WeightedH1 w Ω` from `MemLp` functions `(u₀, g₀)` and unweighted weak derivative. -/
def mkOfMemLp (u₀ : E → ℝ) (g₀ : E → E) (hu : MemLp u₀ 2 ((weightedLebesgue w).restrict Ω))
    (hg : MemLp g₀ 2 ((weightedLebesgue w).restrict Ω))
    (hd : HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))) : WeightedH1 w Ω :=
  ⟨assembleJet (hu.toLp u₀) (hg.toLp g₀), u₀, g₀,
    by rw [value_assembleJet]; exact hu.coeFn_toLp,
    by rw [gradient_assembleJet]; exact hg.coeFn_toLp, hd⟩

/-- Value component of `WeightedH1.mkOfMemLp`. -/
@[simp, grind =] theorem value_mkOfMemLp (u₀ : E → ℝ) (g₀ : E → E)
    (hu : MemLp u₀ 2 ((weightedLebesgue w).restrict Ω))
    (hg : MemLp g₀ 2 ((weightedLebesgue w).restrict Ω))
    (hd : HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))) :
    value (mkOfMemLp u₀ g₀ hu hg hd) = hu.toLp u₀ :=
  (value_eq_jet_value _).trans (value_assembleJet _ _)

/-- Gradient component of `WeightedH1.mkOfMemLp`. -/
@[simp, grind =] theorem gradient_mkOfMemLp (u₀ : E → ℝ) (g₀ : E → E)
    (hu : MemLp u₀ 2 ((weightedLebesgue w).restrict Ω))
    (hg : MemLp g₀ 2 ((weightedLebesgue w).restrict Ω))
    (hd : HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))) :
    gradient (mkOfMemLp u₀ g₀ hu hg hd) = hg.toLp g₀ :=
  (gradient_eq_jet_gradient _).trans (gradient_assembleJet _ _)

/-- A.e. value formula for `WeightedH1.mkOfMemLp`. -/
theorem value_mkOfMemLp_ae (u₀ : E → ℝ) (g₀ : E → E)
    (hu : MemLp u₀ 2 ((weightedLebesgue w).restrict Ω))
    (hg : MemLp g₀ 2 ((weightedLebesgue w).restrict Ω))
    (hd : HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))) :
    ⇑(value (mkOfMemLp u₀ g₀ hu hg hd)) =ᵐ[(weightedLebesgue w).restrict Ω] u₀ := by
  rw [value_mkOfMemLp]; exact hu.coeFn_toLp

/-- A.e. weak-gradient formula for `WeightedH1.mkOfMemLp`. -/
theorem gradient_mkOfMemLp_ae (u₀ : E → ℝ) (g₀ : E → E)
    (hu : MemLp u₀ 2 ((weightedLebesgue w).restrict Ω))
    (hg : MemLp g₀ 2 ((weightedLebesgue w).restrict Ω))
    (hd : HasWeakFDerivOn volume Ω u₀ (fun x ↦ innerSL ℝ (g₀ x))) :
    ⇑(gradient (mkOfMemLp u₀ g₀ hu hg hd)) =ᵐ[(weightedLebesgue w).restrict Ω] g₀ := by
  rw [gradient_mkOfMemLp]; exact hg.coeFn_toLp

private theorem memLp_weightedLebesgue_of_continuous_of_tsupport_subset
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {K : Set E} (hf : Continuous f)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hsupp : ∀ x ∉ K, f x = 0)
    (hw_loc : LocallyIntegrableOn w Ω volume) : MemLp f 2 ((weightedLebesgue w).restrict Ω) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hKm := hK.isClosed.measurableSet
  have hwK : ((weightedLebesgue w).restrict Ω) K < ⊤ := (Measure.restrict_apply_le _ K).trans_lt <|
    by rw [weightedLebesgue_def, withDensity_apply _ hKm]
       exact (lintegral_mono fun _ ↦ by
         rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
         (hw_loc.integrableOn_compact_subset hKΩ hK).hasFiniteIntegral
  refine (lintegral_mono (g := K.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2))) fun x ↦ ?_).trans_lt
    (by rw [lintegral_indicator hKm, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          univ_inter]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwK)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hC x hx) 2)
  · simp [hsupp x hx, hx]

/-- Embed a `C¹` compactly supported function `φ` with `tsupport φ ⊆ Ω` into `WeightedH1 w Ω` when
`w ∈ L¹_loc(Ω)`. -/
def ofContDiffCompactSupport (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) (hw_loc : LocallyIntegrableOn w Ω volume) : WeightedH1 w Ω :=
  mkOfMemLp φ (∇ φ)
    (memLp_weightedLebesgue_of_continuous_of_tsupport_subset hφ.continuous hφc hφΩ
      (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) hw_loc)
    (memLp_weightedLebesgue_of_continuous_of_tsupport_subset
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero))
      hφc hφΩ (fun _ hx ↦ (InnerProductSpace.toDual ℝ E).injective
        (by rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero])) hw_loc)
    (hasWeakFDerivOn_gradient_of_contDiffOn hφ.contDiffOn)

/-- A.e. value formula for `WeightedH1.ofContDiffCompactSupport`. -/
theorem value_ofContDiffCompactSupport_ae (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (hw_loc : LocallyIntegrableOn w Ω volume) :
    ⇑(value (ofContDiffCompactSupport φ hφ hφc hφΩ hw_loc)) =ᵐ[
      (weightedLebesgue w).restrict Ω] φ := value_mkOfMemLp_ae _ _ _ _ _

/-- A.e. weak-gradient formula for `WeightedH1.ofContDiffCompactSupport`. -/
theorem gradient_ofContDiffCompactSupport_ae (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (hw_loc : LocallyIntegrableOn w Ω volume) :
    ⇑(gradient (ofContDiffCompactSupport φ hφ hφc hφΩ hw_loc)) =ᵐ[
      (weightedLebesgue w).restrict Ω] ∇ φ := gradient_mkOfMemLp_ae _ _ _ _ _

end WeightedH1Space

/-- Whole-space squared graph norm identity on `WeightedH1 w ⊤`. -/
theorem norm_sq_eq_top {w : E → ℝ} (u : WeightedH1 w ⊤) :
    ‖u‖ ^ 2 = (∫ x, (value u x) ^ 2 ∂weightedLebesgue w) +
      ∫ x, ‖gradient u x‖ ^ 2 ∂weightedLebesgue w := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using u.norm_sq_eq

/-! ### Isometric equivalence with unweighted `W1p` for unit weight -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private def jetCast {μ ν : Measure E} (hμν : μ = ν) (Ω : Opens E) :
    Sobolev1JetLp μ Ω 2 ≃ₗᵢ[ℝ] Sobolev1JetLp ν Ω 2 := by
  subst hμν; exact LinearIsometryEquiv.refl _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma jetCast_components {μ ν : Measure E} (hμν : μ = ν) (Ω : Opens E)
    (J : Sobolev1JetLp μ Ω 2) :
    ⇑(Sobolev1JetLp.value (jetCast hμν Ω J)) = ⇑(Sobolev1JetLp.value J) ∧
      ⇑(Sobolev1JetLp.gradient (jetCast hμν Ω J)) = ⇑(Sobolev1JetLp.gradient J) := by
  subst hμν; exact ⟨rfl, rfl⟩

/-- Linear isometric equivalence between `WeightedH1 (fun _ ↦ 1) Ω` and `W1p volume Ω 2`. -/
def equivW1pConstOne {Ω : Opens E} :
    WeightedH1 (fun _ : E ↦ (1 : ℝ)) Ω ≃ₗᵢ[ℝ] W1p volume Ω 2 :=
  let e := jetCast (weightedLebesgue_const_one (E := E)) Ω
  { toFun u := ⟨e u.val, (mem_w1pSubmodule_iff_hasWeakFDerivOn _).mpr <| by
      have hd := u.hasWeakFDerivOn measurable_const.aemeasurable (ae_of_all _ fun _ ↦ zero_lt_one)
      have hc := jetCast_components weightedLebesgue_const_one Ω u.val
      rw [value_eq_jet_value, gradient_eq_jet_gradient, ← hc.1, ← hc.2] at hd
      exact hd.congr_ae_deriv (Eventually.of_forall fun _ ↦
        (Sobolev1JetLp.candidateWeakFDeriv_def _ _).symm)⟩
    map_add' u v := Subtype.ext (map_add e u.val v.val)
    map_smul' c u := Subtype.ext (map_smul e c u.val)
    invFun v := ⟨e.symm v.val, (mem_weightedH1Submodule_iff_hasWeakFDerivOn
      measurable_const.aemeasurable (ae_of_all _ fun _ ↦ zero_lt_one)).mpr <| by
      have hc := jetCast_components weightedLebesgue_const_one Ω (e.symm v.val)
      rw [e.apply_symm_apply v.val] at hc
      have hd := W1p.hasWeakFDerivOn v
      rw [W1p.value_coe, W1p.gradient_coe, hc.1, hc.2] at hd; exact hd⟩
    left_inv u := Subtype.ext (e.symm_apply_apply u.val)
    right_inv v := Subtype.ext (e.apply_symm_apply v.val)
    norm_map' u := e.norm_map u.val }

/-- Value component compatibility for `WeightedH1.equivW1pConstOne`. -/
theorem value_equivW1pConstOne_ae {Ω : Opens E} (u : WeightedH1 (fun _ : E ↦ (1 : ℝ)) Ω) :
    ⇑(W1p.value (equivW1pConstOne u)) =ᵐ[volume.restrict Ω] value u :=
  EventuallyEq.of_eq <| by
    rw [W1p.value_coe, value_eq_jet_value]
    exact (jetCast_components weightedLebesgue_const_one Ω u.val).1

/-- Weak-gradient component compatibility for `WeightedH1.equivW1pConstOne`. -/
theorem gradient_equivW1pConstOne_ae {Ω : Opens E} (u : WeightedH1 (fun _ : E ↦ (1 : ℝ)) Ω) :
    ⇑(W1p.gradient (equivW1pConstOne u)) =ᵐ[volume.restrict Ω] gradient u :=
  EventuallyEq.of_eq <| by
    rw [W1p.gradient_coe, gradient_eq_jet_gradient]
    exact (jetCast_components weightedLebesgue_const_one Ω u.val).2

end WeightedH1

end WeightedH1Context

end WeightedSobolev

end
