module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree

/-!
# Local Additive and Multiplicative Tamagawa Measures on Completions of Number Fields

For a number field $K$, this module defines the local discriminant scaling factors
$\lvert \mathrm{disc}(\mathcal{O}_{K_v}/\mathbb{Z}_p) \rvert_p^{1/2}$, the local additive Tamagawa
measures $\nu_v$ at every finite and infinite place $v$ of $K$, and the corresponding local
multiplicative Tamagawa measures $\mu_v$ on $K_v^\times$.

At an infinite place $w$ of $K$, the local additive Tamagawa measure is Lebesgue measure on
$\mathbb{R}$ when $w$ is real and $2\,\mathrm{d}x\,\mathrm{d}y$ on $\mathbb{C}$ when $w$ is
complex, transported along the canonical ring isomorphism; multiplication by $u \in K_w^\times$
scales $\nu_w$ by the normalized absolute value $\lvert u \rvert_w$, so
$\mu_w = \lvert x \rvert_w^{-1}\,\mathrm{d}\nu_w(x)$ is a multiplicative Haar measure on
$K_w^\times$.

At a finite place $v$ of $K$, the local discriminant factor is
$$d_v = \left(\mathrm{N}(v)^{\mathrm{ord}_v(\mathfrak{d}_K)}\right)^{-1/2}
  = \lvert \mathrm{disc}(\mathcal{O}_{K_v}/\mathbb{Z}_p) \rvert_p^{1/2},$$
with global product $\prod_v d_v = \lvert \mathrm{disc}(K) \rvert^{-1/2}$. The local additive and
multiplicative Tamagawa measures are $\nu_v = d_v \cdot \mu_{K_v}$ and
$\mu_v = d_v \cdot \mu_{K_v}^\times$, so $\nu_v(\mathcal{O}_{K_v}) = d_v$ and
$\mu_v(\mathcal{O}_{K_v}^\times) = d_v$. Relating the two via the unit-group density gives
$$\mu_v = \frac{\mathrm{N}(v)}{\mathrm{N}(v) - 1}\,\lvert x \rvert_v^{-1}\,\mathrm{d}\nu_v(x).$$

## Main declarations

* `TauCeti.GlobalNumberFields.localDiscrFactor`: local discriminant factor
  $\lvert \mathrm{disc}(\mathcal{O}_{K_v}/\mathbb{Z}_p) \rvert_p^{1/2}$ at a finite place $v$,
  with positivity, finiteness, power representation, bridge to `TauCeti.discriminantExponent`,
  cofinite triviality, and global product `finprod_localDiscrFactor`.
* `TauCeti.GlobalNumberFields.localInfAddTamagawa`,
  `TauCeti.GlobalNumberFields.localFiniteAddTamagawa`: local additive Tamagawa measures $\nu_v$
  at infinite and finite places, with `IsAddHaarMeasure` instances, explicit real/complex
  evaluations, archimedean scaling law `localInfAddTamagawa_smul`, and integer-ring volumes.
* `TauCeti.GlobalNumberFields.localInfMulTamagawa`,
  `TauCeti.GlobalNumberFields.localFiniteMulTamagawa`: local multiplicative Tamagawa measures
  $\mu_v$ at infinite and finite places, with `IsHaarMeasure` instances, integral-unit volume and
  uniqueness, and real/complex pushforward formulas.
* `TauCeti.GlobalNumberFields.localFiniteMulTamagawa_eq_withDensity`,
  `TauCeti.GlobalNumberFields.setLIntegral_inv_norm_integralUnits`: comparison between $\mu_v$ and
  $\lvert x \rvert_v^{-1}\,\mathrm{d}\nu_v(x)$ at a finite place $v$.
* `TauCeti.GlobalNumberFields.localDiscrFactor_rat`,
  `TauCeti.GlobalNumberFields.localFiniteMulTamagawa_rat_integralUnits`,
  `TauCeti.GlobalNumberFields.localInfMulTamagawa_rat_pos_Icc`: concrete evaluations over
  $\mathbb{Q}$.
-/

public section

open Filter IsDedekindDomain MeasureTheory Measure NumberField Set Topology ValuativeRel
open scoped AdicCompletionExtension ENNReal NNReal NumberField Pointwise WithZero

namespace TauCeti.GlobalNumberFields

section LocalDiscriminantFactor

variable {K : Type*} [Field K] [NumberField K]

/-- Local discriminant factor $\lvert \mathrm{disc}(\mathcal{O}_{K_v}/\mathbb{Z}_p)\rvert_p^{1/2}$
at a finite place $v$ of a number field $K$, defined as
$(\sqrt{\mathrm{N}(v)^{\mathrm{ord}_v(\mathfrak{d}_K)}})^{-1} \in \mathbb{R}_{\ge 0}^\infty$. -/
@[expose] noncomputable def localDiscrFactor (v : HeightOneSpectrum (𝓞 K)) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((Real.sqrt ((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹)

/-- Defining formula for `localDiscrFactor`. -/
theorem localDiscrFactor_def (v : HeightOneSpectrum (𝓞 K)) :
    localDiscrFactor v =
      ENNReal.ofReal
        ((Real.sqrt
          ((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹) :=
  rfl

private lemma absNorm_pos_real (v : HeightOneSpectrum (𝓞 K)) :
    (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero
    ((Ideal.absNorm_ne_zero_iff v.asIdeal).mpr (Ring.HasFiniteQuotients.finiteQuotient v.ne_bot))

/-- Every local discriminant factor is strictly positive. -/
theorem localDiscrFactor_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < localDiscrFactor v := by
  rw [localDiscrFactor_def, ENNReal.ofReal_pos]
  have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := absNorm_pos_real v
  positivity

/-- Every local discriminant factor is nonzero. -/
theorem localDiscrFactor_ne_zero (v : HeightOneSpectrum (𝓞 K)) : localDiscrFactor v ≠ 0 :=
  (localDiscrFactor_pos v).ne'

/-- Every local discriminant factor is finite. -/
theorem localDiscrFactor_ne_top (v : HeightOneSpectrum (𝓞 K)) : localDiscrFactor v ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- Power form of the local discriminant factor:
$d_v = \mathrm{N}(v)^{-\mathrm{ord}_v(\mathfrak{d}_K)/2}$. -/
theorem localDiscrFactor_eq_rpow (v : HeightOneSpectrum (𝓞 K)) :
    localDiscrFactor v =
      ENNReal.ofReal
        ((v.asIdeal.absNorm : ℝ) ^
          (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) : ℝ) / 2)) := by
  rw [localDiscrFactor_def]
  congr 1
  have hq : (0 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := (absNorm_pos_real v).le
  set d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1
  ring

/-- Identification of `localDiscrFactor v` with the local discriminant exponent of the completion
extension $K_v / \mathbb{Q}_p$: $d_v = p^{-\delta(K_v / \mathbb{Q}_p)/2}$. -/
theorem localDiscrFactor_eq_localDiscr (v : HeightOneSpectrum (𝓞 K)) :
    localDiscrFactor v =
      ENNReal.ofReal
        (((v.under (𝓞 ℚ)).asIdeal.absNorm : ℝ) ^
          (-(TauCeti.discriminantExponent
            ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion K) : ℝ) / 2)) := by
  let p : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have _ : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hnorm : v.asIdeal.absNorm = p.asIdeal.absNorm ^ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    rw [← v.natCard_residueField_adicCompletion_eq_absNorm (K := K),
      ← p.natCard_residueField_adicCompletion_eq_absNorm (K := ℚ)]
    exact HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg
      (K := ℚ) (L := K) p v
  have hdisc :
      TauCeti.discriminantExponent (p.adicCompletion ℚ) (v.adicCompletion K) =
        v.asIdeal.inertiaDeg (𝓞 ℚ) * multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) := by
    rw [HeightOneSpectrum.discriminantExponent_adicCompletion p v,
      TauCeti.differentIdeal_ringOfIntegers_rat_eq_int]
  rw [localDiscrFactor_eq_rpow, hnorm, hdisc]
  congr 1
  have hp : (0 : ℝ) ≤ (p.asIdeal.absNorm : ℝ) := (absNorm_pos_real p).le
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
  congr 1
  ring

private lemma localDiscrFactor_eq_one_of_maxPowDividing_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hmax : v.maxPowDividing (differentIdeal ℤ (𝓞 K)) = 1) :
    localDiscrFactor v = 1 := by
  have hmul : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) = 0 := by
    by_contra hne
    rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity, Ideal.one_eq_top] at hmax
    exact ((Ideal.pow_eq_top_iff.mp hmax).resolve_right hne |> v.isPrime.ne_top)
  simp [localDiscrFactor_def, hmul]

/-- Almost all finite places have local discriminant factor equal to $1$. -/
theorem eventually_localDiscrFactor_eq_one :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, localDiscrFactor v = 1 := by
  have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      v.maxPowDividing (differentIdeal ℤ (𝓞 K))).Finite :=
    Ideal.hasFiniteMulSupport (differentIdeal ℤ (𝓞 K))
  refine hfin.subset ?_
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
  simp only [Function.mem_mulSupport, ne_eq]
  intro hmax
  exact hv (localDiscrFactor_eq_one_of_maxPowDividing_eq_one v hmax)

/-- Global discriminant product formula:
$\prod_v \lvert \mathrm{disc}(\mathcal{O}_{K_v}/\mathbb{Z}_p) \rvert_p^{1/2}
= \lvert \mathrm{disc}(K) \rvert^{-1/2}$. -/
theorem finprod_localDiscrFactor :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), localDiscrFactor v =
      ENNReal.ofReal ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹) := by
  classical
  have hD : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hsupp_fac : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      v.maxPowDividing (differentIdeal ℤ (𝓞 K))).Finite :=
    Ideal.hasFiniteMulSupport (differentIdeal ℤ (𝓞 K))
  set S : Finset (HeightOneSpectrum (𝓞 K)) := hsupp_fac.toFinset
  have hsupp_sub : (Function.mulSupport (localDiscrFactor (K := K))) ⊆ (S : Set _) := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    simp only [S, Set.Finite.coe_toFinset, Function.mem_mulSupport, ne_eq]
    intro hmax
    exact hv (localDiscrFactor_eq_one_of_maxPowDividing_eq_one v hmax)
  have hprod_ideals :
      ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) =
        differentIdeal ℤ (𝓞 K) := by
    have hfac := Ideal.finprod_heightOneSpectrum_factorization hD
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by rw [Set.Finite.coe_toFinset])] at hfac
    simpa [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity] using hfac
  have hprod_norms :
      ∏ v ∈ S, v.asIdeal.absNorm ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) =
        (NumberField.discr K).natAbs := by
    have h := congrArg Ideal.absNorm hprod_ideals
    rw [map_prod, NumberField.absNorm_differentIdeal K (𝓞 K)] at h
    simpa [map_pow] using h
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp_sub]
  have hprod_ofReal :
      ∏ v ∈ S, localDiscrFactor v =
        ENNReal.ofReal
          (∏ v ∈ S,
            (Real.sqrt
              ((v.asIdeal.absNorm : ℝ) ^
                multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹) := by
    simp_rw [localDiscrFactor_def]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  rw [hprod_ofReal]
  congr 1
  rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun _ _ ↦ by positivity)]
  congr 2
  have hcast :
      ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) =
        ((∏ v ∈ S, v.asIdeal.absNorm ^
          multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hprod_norms, Nat.cast_natAbs, Int.cast_abs]

end LocalDiscriminantFactor

/-! ### Local Additive Tamagawa Measures -/

section LocalInfAddTamagawa

variable {K : Type*} [Field K]

/-- Local additive Tamagawa measure $\nu_w$ on the completion $K_w$ at an infinite place $w$:
Lebesgue measure on $\mathbb{R}$ when $w$ is real, and $2\,\mathrm{d}x\,\mathrm{d}y$ on
$\mathbb{C}$ when $w$ is complex, transported along the canonical ring isomorphism. -/
@[expose] noncomputable def localInfAddTamagawa (w : InfinitePlace K)
    [MeasurableSpace w.Completion] : Measure w.Completion :=
  @dite _ w.IsReal (Classical.propDecidable _)
    (fun hw ↦ (volume : Measure ℝ).map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm)
    (fun hw ↦ ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm)

/-- Explicit formula for `localInfAddTamagawa` at a real infinite place. -/
theorem localInfAddTamagawa_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    [MeasurableSpace w.Completion] :
    localInfAddTamagawa w =
      (volume : Measure ℝ).map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm := by
  classical
  simp [localInfAddTamagawa, hw]

/-- Explicit formula for `localInfAddTamagawa` at a complex infinite place. -/
theorem localInfAddTamagawa_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] :
    localInfAddTamagawa w =
      ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm := by
  classical
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [localInfAddTamagawa, hnr]

private lemma isAddHaarMeasure_two_smul_complex_volume :
    IsAddHaarMeasure ((2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
  IsAddHaarMeasure.smul (volume : Measure ℂ) (by norm_num) (by norm_num)

/-- `localInfAddTamagawa w` is an additive Haar measure on $K_w$. -/
instance instIsAddHaarMeasureLocalInfAddTamagawa (w : InfinitePlace K)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    IsAddHaarMeasure (localInfAddTamagawa w) := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [localInfAddTamagawa_of_isReal hw]
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let i := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    exact e.symm.toAddEquiv.isAddHaarMeasure_map (volume : Measure ℝ)
      i.symm.continuous i.continuous
  · rw [localInfAddTamagawa_of_isComplex hw]
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let i := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    have _ : IsAddHaarMeasure ((2 : ℝ≥0∞) • (volume : Measure ℂ)) :=
      isAddHaarMeasure_two_smul_complex_volume
    exact e.symm.toAddEquiv.isAddHaarMeasure_map ((2 : ℝ≥0∞) • (volume : Measure ℂ))
      i.symm.continuous i.continuous

private lemma complex_volume_mul_left (z : ℂ) (s : Set ℂ) :
    (volume : Measure ℂ) ((z * ·) '' s) = ENNReal.ofReal (‖z‖ ^ 2) * volume s := by
  let f : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ z
  have hf : (z * ·) '' s = f '' s := rfl
  rw [hf, Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det f = ‖z‖ ^ 2 := by
    change Algebra.norm ℝ z = ‖z‖ ^ 2
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  rw [hdet, abs_of_nonneg (sq_nonneg _)]

/-- Archimedean modular scaling law: multiplication by $u \in K_w^\times$ scales
`localInfAddTamagawa w` by the normalized absolute value `completionNormalizedAbsValue w u`. -/
theorem localInfAddTamagawa_smul (w : InfinitePlace K) [MeasurableSpace w.Completion]
    [BorelSpace w.Completion] (u : w.Completionˣ) (E : Set w.Completion) :
    localInfAddTamagawa w ((u : w.Completion) • E) =
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w u) *
        localInfAddTamagawa w E := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [localInfAddTamagawa_of_isReal hw]
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let i := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let me : ℝ ≃ᵐ w.Completion := i.symm.toHomeomorph.toMeasurableEquiv
    have hmap (S : Set w.Completion) :
        (volume : Measure ℝ).map e.symm S = volume (e '' S) := by
      change (volume : Measure ℝ).map me S = volume (e '' S)
      rw [me.map_apply]
      congr 1
      ext r
      refine ⟨fun hr ↦ ⟨e.symm r, hr, e.apply_symm_apply r⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ S
      rwa [e.symm_apply_apply]
    have himg : e '' ((u : w.Completion) • E) = (e u) • (e '' E) := by
      ext r
      simp only [mem_image, mem_smul_set, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, (map_mul e _ _).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(u : w.Completion) * x, ⟨x, hx, rfl⟩, map_mul e _ _⟩
    have hnorm : |e u| = InfinitePlace.completionNormalizedAbsValue w u := by
      rw [InfinitePlace.completionNormalizedAbsValue_of_isReal w hw, ← Real.norm_eq_abs]
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) (u : w.Completion)
    rw [hmap, hmap, himg, Measure.addHaar_smul, Module.finrank_self, pow_one, hnorm]
  · rw [localInfAddTamagawa_of_isComplex hw]
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    let i := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    let me : ℂ ≃ᵐ w.Completion := i.symm.toHomeomorph.toMeasurableEquiv
    have hmap (S : Set w.Completion) :
        ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map e.symm S =
          (2 : ℝ≥0∞) * volume (e '' S) := by
      change ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map me S = _
      rw [me.map_apply, smul_apply, smul_eq_mul]
      congr 2
      ext z
      refine ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ S
      rwa [e.symm_apply_apply]
    have himg : e '' ((u : w.Completion) • E) = (e u * ·) '' (e '' E) := by
      ext z
      simp only [mem_image, mem_smul_set, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, (map_mul e _ _).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(u : w.Completion) * x, ⟨x, hx, rfl⟩, map_mul e _ _⟩
    have hnorm : ‖e u‖ ^ 2 = InfinitePlace.completionNormalizedAbsValue w u := by
      rw [InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw]
      congr 1
      exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (u : w.Completion)
    rw [hmap, hmap, himg, complex_volume_mul_left, hnorm]
    ring

end LocalInfAddTamagawa

section LocalFiniteAddTamagawa

variable {K : Type*} [Field K] [NumberField K]

/-- Local additive Tamagawa measure $\nu_v$ on $K_v$ at a finite place $v$, defined as
$d_v \cdot \mu_{K_v}$ where $\mu_{K_v}$ is normalized by $\mu_{K_v}(\mathcal{O}_{K_v}) = 1$. -/
@[expose] noncomputable def localFiniteAddTamagawa (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    Measure (v.adicCompletion K) :=
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  localDiscrFactor v • TauCeti.localAddHaar (v.adicCompletion K)

/-- Defining formula for `localFiniteAddTamagawa`. -/
theorem localFiniteAddTamagawa_def (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    localFiniteAddTamagawa v = localDiscrFactor v • TauCeti.localAddHaar (v.adicCompletion K) :=
  rfl

/-- `localFiniteAddTamagawa v` is an additive Haar measure on $K_v$. -/
instance instIsAddHaarMeasureLocalFiniteAddTamagawa (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    IsAddHaarMeasure (localFiniteAddTamagawa v) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact IsAddHaarMeasure.smul (TauCeti.localAddHaar (v.adicCompletion K))
    (localDiscrFactor_ne_zero v) (localDiscrFactor_ne_top v)

/-- The valuation ring $\mathcal{O}[K_v]$ has `localFiniteAddTamagawa` volume
`localDiscrFactor v`. -/
@[simp, grind =]
theorem localFiniteAddTamagawa_valuationRing (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    localFiniteAddTamagawa v (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) =
      localDiscrFactor v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  change (localDiscrFactor v • TauCeti.localAddHaar (v.adicCompletion K))
    (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) = localDiscrFactor v
  rw [smul_apply, smul_eq_mul, TauCeti.localAddHaar_integer, mul_one]

/-- The local ring of integers `v.adicCompletionIntegers K` has `localFiniteAddTamagawa` volume
`localDiscrFactor v`. -/
@[simp, grind =]
theorem localFiniteAddTamagawa_integer (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    localFiniteAddTamagawa v (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
      localDiscrFactor v := by
  have hset : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
      (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
    rw [v.integer_eq_adicCompletionIntegers (K := K)]
    rfl
  rw [hset, localFiniteAddTamagawa_valuationRing]

end LocalFiniteAddTamagawa

/-! ### Local Multiplicative Tamagawa Measures -/

private lemma isMulLeftInvariant_withDensity_comap_units
    {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]
    [T1Space F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (ν : Measure F) (φ : F →*₀ ℝ) (hφ_cont : Continuous φ)
    (hφ_pos : ∀ u : Fˣ, 0 < φ u)
    (hν_smul : ∀ (u : Fˣ) (E : Set F), ν ((u : F) • E) = ENNReal.ofReal (φ u) * ν E) :
    ((ν.withDensity (fun x : F ↦ ENNReal.ofReal (φ x)⁻¹)).comap Units.val).IsMulLeftInvariant := by
  have hemb : MeasurableEmbedding (Units.val : Fˣ → F) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).measurableEmbedding
  have hdens_meas : Measurable (fun x : F ↦ ENNReal.ofReal (φ x)⁻¹) :=
    ENNReal.continuous_ofReal.measurable.comp hφ_cont.measurable.inv
  constructor
  intro u
  ext E hE
  rw [Measure.map_apply (continuous_const_mul u).measurable hE,
    hemb.comap_apply, MeasureTheory.withDensity_apply _
      (hemb.measurableSet_image.mpr ((continuous_const_mul u).measurable hE)),
    hemb.comap_apply, MeasureTheory.withDensity_apply _ (hemb.measurableSet_image.mpr hE)]
  have himg : Units.val '' ((u * ·) ⁻¹' E) = ((u⁻¹ : Fˣ) : F) • (Units.val '' E) := by
    ext x
    simp only [mem_image, mem_preimage, mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨((u * y : Fˣ) : F), ⟨u * y, hy, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨u⁻¹ * y, by simpa using hy, by simp⟩
  have hmap : ν.map (fun x : F ↦ ((u⁻¹ : Fˣ) : F) * x) = ENNReal.ofReal (φ u) • ν := by
    ext s hs
    rw [Measure.map_apply (continuous_const_mul _).measurable hs, smul_apply, smul_eq_mul]
    have hpre : (fun x : F ↦ ((u⁻¹ : Fˣ) : F) * x) ⁻¹' s = (u : F) • s := by
      ext x
      simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      refine ⟨fun hx ↦ ⟨((u⁻¹ : Fˣ) : F) * x, hx, by simp⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      simpa [← mul_assoc] using hy
    rw [hpre, hν_smul u s]
  have hsmul_meas : MeasurableSet (((u⁻¹ : Fˣ) : F) • (Units.val '' E)) := by
    simpa [Units.smul_def] using (hemb.measurableSet_image.mpr hE).const_smul u⁻¹
  have hpre : (fun x : F ↦ ((u⁻¹ : Fˣ) : F) * x) ⁻¹' (((u⁻¹ : Fˣ) : F) • (Units.val '' E)) =
      Units.val '' E := by
    ext x
    simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hxy⟩
    have : y = x := mul_left_cancel₀ u⁻¹.ne_zero hxy
    rwa [← this]
  have hchange := MeasureTheory.setLIntegral_map (μ := ν)
    (g := fun x : F ↦ ((u⁻¹ : Fˣ) : F) * x) (f := fun x : F ↦ ENNReal.ofReal (φ x)⁻¹)
    hsmul_meas hdens_meas (continuous_const_mul _).measurable
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hpre] at hchange
  have hu_pos : 0 < φ u := hφ_pos u
  calc
    ∫⁻ x in Units.val '' ((u * ·) ⁻¹' E), ENNReal.ofReal (φ x)⁻¹ ∂ν
      = ∫⁻ x in ((u⁻¹ : Fˣ) : F) • (Units.val '' E), ENNReal.ofReal (φ x)⁻¹ ∂ν := by rw [himg]
    _ = ENNReal.ofReal (φ u)⁻¹ *
          (ENNReal.ofReal (φ u) *
            ∫⁻ x in ((u⁻¹ : Fˣ) : F) • (Units.val '' E), ENNReal.ofReal (φ x)⁻¹ ∂ν) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (φ u)⁻¹ *
          ∫⁻ x in Units.val '' E, ENNReal.ofReal (φ (((u⁻¹ : Fˣ) : F) * x))⁻¹ ∂ν := by
          rw [hchange]
    _ = ∫⁻ x in Units.val '' E,
          ENNReal.ofReal (φ u)⁻¹ * ENNReal.ofReal (φ (((u⁻¹ : Fˣ) : F) * x))⁻¹ ∂ν :=
          (lintegral_const_mul _ (hdens_meas.comp (continuous_const_mul _).measurable)).symm
    _ = ∫⁻ x in Units.val '' E, ENNReal.ofReal (φ x)⁻¹ ∂ν := by
          refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hE) fun x _ ↦ ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hu_pos.le)]
          congr 1
          rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_inv, inv_inv,
            ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]

section LocalInfMulTamagawa

variable {K : Type*} [Field K]

/-- Local multiplicative Tamagawa measure $\mu_w$ on $K_w^\times$ at an infinite place $w$,
defined by pulling back $\lvert x \rvert_w^{-1}\,\mathrm{d}\nu_w(x)$ along `Units.val`. -/
@[expose] noncomputable def localInfMulTamagawa (w : InfinitePlace K)
    [MeasurableSpace w.Completion] [MeasurableSpace w.Completionˣ] :
    Measure w.Completionˣ :=
  ((localInfAddTamagawa w).withDensity
    (fun x ↦ ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹)).comap Units.val

/-- Defining formula for `localInfMulTamagawa`. -/
theorem localInfMulTamagawa_def (w : InfinitePlace K)
    [MeasurableSpace w.Completion] [MeasurableSpace w.Completionˣ] :
    localInfMulTamagawa w =
      ((localInfAddTamagawa w).withDensity
        (fun x ↦ ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹)).comap
          Units.val :=
  rfl

/-- Evaluation of `localInfMulTamagawa w` on a measurable set $E \subseteq K_w^\times$. -/
theorem localInfMulTamagawa_apply (w : InfinitePlace K)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    {E : Set w.Completionˣ} (hE : MeasurableSet E) :
    localInfMulTamagawa w E =
      ∫⁻ x in Units.val '' E,
        ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹
          ∂(localInfAddTamagawa w) := by
  have hemb : MeasurableEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).measurableEmbedding
  rw [localInfMulTamagawa_def, hemb.comap_apply,
    MeasureTheory.withDensity_apply _ (hemb.measurableSet_image.mpr hE)]

/-- `localInfMulTamagawa w` is a multiplicative Haar measure on $K_w^\times$. -/
instance instIsHaarMeasureLocalInfMulTamagawa (w : InfinitePlace K)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    IsHaarMeasure (localInfMulTamagawa w) := by
  have hopen_emb : Topology.IsOpenEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)
  have hemb : MeasurableEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    hopen_emb.measurableEmbedding
  have hdens_meas : Measurable (fun x : w.Completion ↦
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((InfinitePlace.continuous_completionNormalizedAbsValue w).measurable.inv)
  have hinv : (localInfMulTamagawa w).IsMulLeftInvariant :=
    isMulLeftInvariant_withDensity_comap_units (localInfAddTamagawa w)
      (InfinitePlace.completionNormalizedAbsValue w)
      (InfinitePlace.continuous_completionNormalizedAbsValue w)
      (fun u ↦ by
        rw [InfinitePlace.completionNormalizedAbsValue_apply]
        exact pow_pos (norm_pos_iff.mpr u.ne_zero) _)
      (localInfAddTamagawa_smul w)
  refine
    { map_mul_left_eq_self := hinv.map_mul_left_eq_self
      lt_top_of_isCompact := fun C hC ↦ ?_
      open_pos := fun U hU hUne ↦ ?_ }
  · have hC_img : IsCompact (Units.val '' C) := hC.image Units.continuous_val
    have hC_meas : MeasurableSet C := hC.isClosed.measurableSet
    rw [localInfMulTamagawa_apply w hC_meas]
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp
    · have hcont : ContinuousOn (fun x : w.Completion ↦
          (InfinitePlace.completionNormalizedAbsValue w x)⁻¹) (Units.val '' C) := by
        refine (InfinitePlace.continuous_completionNormalizedAbsValue w).continuousOn.inv₀ ?_
        rintro _ ⟨u, _, rfl⟩
        rw [InfinitePlace.completionNormalizedAbsValue_apply]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr u.ne_zero)
      obtain ⟨M, hM⟩ := hC_img.exists_bound_of_continuousOn hcont
      have hle :
          ∫⁻ x in Units.val '' C,
              ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹
                ∂(localInfAddTamagawa w) ≤
            ∫⁻ _ in Units.val '' C, ENNReal.ofReal M ∂(localInfAddTamagawa w) := by
        refine setLIntegral_mono' (hemb.measurableSet_image.mpr hC_meas) fun x hx ↦ ?_
        refine ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_img.measure_lt_top
  · rw [localInfMulTamagawa_apply w hU.measurableSet]
    have hUimg_open : IsOpen (Units.val '' U) := hopen_emb.isOpenMap _ hU
    have hUimg_ne : (Units.val '' U).Nonempty := hUne.image _
    intro hzero
    rw [setLIntegral_eq_zero_iff' hUimg_open.measurableSet hdens_meas.aemeasurable] at hzero
    rw [ae_iff] at hzero
    have hsub : Units.val '' U ⊆
        {x : w.Completion |
          ¬ (x ∈ Units.val '' U →
            ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹ = 0)} := by
      intro x hx
      simp only [mem_ofPred_eq, not_imp]
      refine ⟨hx, ?_⟩
      rcases hx with ⟨u, _, rfl⟩
      have hpos : 0 < InfinitePlace.completionNormalizedAbsValue w u := by
        rw [InfinitePlace.completionNormalizedAbsValue_apply]
        exact pow_pos (norm_pos_iff.mpr u.ne_zero) _
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos)).ne'
    exact hUimg_open.measure_ne_zero (localInfAddTamagawa w) hUimg_ne
      (measure_mono_null hsub hzero)

private lemma borelSpace_units_of_field (F : Type*) [Field F] [TopologicalSpace F]
    [ContinuousInv₀ F] [MeasurableSpace F] [BorelSpace F] :
    BorelSpace Fˣ := by
  refine ⟨?_⟩
  change MeasurableSpace.comap (Units.val : Fˣ → F) ‹MeasurableSpace F› = borel Fˣ
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap]
  congr 1
  exact (Units.isEmbedding_val₀ (G₀ := F)).eq_induced.symm

private lemma localInfMulTamagawa_map_ringEquiv {w : InfinitePlace K}
    {F : Type*} [Field F] [TopologicalSpace F] [ContinuousInv₀ F] [T1Space F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (e : w.Completion ≃+* F) (he_cont : Continuous e) (he_symm_cont : Continuous e.symm)
    (νF : Measure F) (hν : localInfAddTamagawa w = νF.map e.symm)
    (g : F → ℝ)
    (hg : ∀ y : F, InfinitePlace.completionNormalizedAbsValue w (e.symm y) = g y) :
    (localInfMulTamagawa w).map (Units.map e.toMonoidHom) =
      (νF.withDensity (fun y : F ↦ ENNReal.ofReal (g y)⁻¹)).comap Units.val := by
  have _ : BorelSpace Fˣ := borelSpace_units_of_field F
  let eu : w.Completionˣ →* Fˣ := Units.map e.toMonoidHom
  have heu_cont : Continuous eu := Continuous.units_map _ he_cont
  have hval_emb : MeasurableEmbedding (Units.val : Fˣ → F) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).measurableEmbedding
  have hw_emb : MeasurableEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).measurableEmbedding
  ext E hE
  rw [Measure.map_apply heu_cont.measurable hE,
    localInfMulTamagawa_apply w (heu_cont.measurable hE),
    hval_emb.comap_apply, MeasureTheory.withDensity_apply _ (hval_emb.measurableSet_image.mpr hE),
    hν]
  have hpre : e.symm ⁻¹' (Units.val '' (eu ⁻¹' E)) = Units.val '' E := by
    ext y
    simp only [mem_preimage, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hyu⟩
      refine ⟨eu u, hu, ?_⟩
      change e u = y
      rw [hyu]
      exact e.apply_symm_apply y
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Units.map e.symm.toMonoidHom u, ?_, rfl⟩
      have : eu (Units.map e.symm.toMonoidHom u) = u := by
        ext; simp [eu]
      rwa [this]
  have hmeas_f : Measurable (fun x : w.Completion ↦
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((InfinitePlace.continuous_completionNormalizedAbsValue w).measurable.inv)
  rw [MeasureTheory.setLIntegral_map
    (hw_emb.measurableSet_image.mpr (heu_cont.measurable hE)) hmeas_f he_symm_cont.measurable, hpre]
  refine setLIntegral_congr_fun (hval_emb.measurableSet_image.mpr hE) fun y _ ↦ ?_
  rw [hg y]

/-- Pushforward of `localInfMulTamagawa w` along `ringEquivRealOfIsReal` at a real place $w$
equals `volume.withDensity (fun x ↦ ENNReal.ofReal |x|⁻¹)` pulled back to $\mathbb{R}^\times$. -/
theorem localInfMulTamagawa_map_ringEquivReal {w : InfinitePlace K} (hw : w.IsReal)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    (localInfMulTamagawa w).map
      (Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toMonoidHom) =
      ((volume : Measure ℝ).withDensity (fun x : ℝ ↦ ENNReal.ofReal |x|⁻¹)).comap Units.val := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let i := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
  refine localInfMulTamagawa_map_ringEquiv e i.continuous i.symm.continuous volume
    (localInfAddTamagawa_of_isReal hw) (fun x : ℝ ↦ |x|) fun r ↦ ?_
  rw [InfinitePlace.completionNormalizedAbsValue_of_isReal w hw,
    ← (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _)]
  change ‖e (e.symm r)‖ = |r|
  rw [e.apply_symm_apply, Real.norm_eq_abs]

/-- Pushforward of `localInfMulTamagawa w` along `ringEquivComplexOfIsComplex` at a complex place
$w$ equals `((2 : ℝ≥0∞) • volume).withDensity (fun z ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)` pulled back
to $\mathbb{C}^\times$. -/
theorem localInfMulTamagawa_map_ringEquivComplex {w : InfinitePlace K} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    (localInfMulTamagawa w).map
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).toMonoidHom) =
      (((2 : ℝ≥0∞) • (volume : Measure ℂ)).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)).comap Units.val := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let i := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
  refine localInfMulTamagawa_map_ringEquiv e i.continuous i.symm.continuous
    ((2 : ℝ≥0∞) • (volume : Measure ℂ)) (localInfAddTamagawa_of_isComplex hw)
    (fun z : ℂ ↦ ‖z‖ ^ 2) fun z ↦ ?_
  rw [InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw,
    ← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
  change ‖e (e.symm z)‖ ^ 2 = ‖z‖ ^ 2
  rw [e.apply_symm_apply]

end LocalInfMulTamagawa

section LocalFiniteMulTamagawa

variable {K : Type*} [Field K] [NumberField K]

/-- Local multiplicative Tamagawa measure $\mu_v$ on $K_v^\times$ at a finite place $v$, defined as
$d_v \cdot \mu_{K_v}^\times$ where $\mu_{K_v}^\times(\mathcal{O}_{K_v}^\times) = 1$. -/
@[expose] noncomputable def localFiniteMulTamagawa (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    Measure (v.adicCompletion K)ˣ :=
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  localDiscrFactor v • TauCeti.localMulHaar (v.adicCompletion K)

/-- Defining formula for `localFiniteMulTamagawa`. -/
theorem localFiniteMulTamagawa_def (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    localFiniteMulTamagawa v = localDiscrFactor v • TauCeti.localMulHaar (v.adicCompletion K) :=
  rfl

/-- `localFiniteMulTamagawa v` is a multiplicative Haar measure on $K_v^\times$. -/
instance instIsHaarMeasureLocalFiniteMulTamagawa (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    IsHaarMeasure (localFiniteMulTamagawa v) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact IsHaarMeasure.smul (TauCeti.localMulHaar (v.adicCompletion K))
    (localDiscrFactor_ne_zero v) (localDiscrFactor_ne_top v)

private lemma integralUnits_eq_unitFiltration_zero (v : HeightOneSpectrum (𝓞 K)) :
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) =
      (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  ext u
  rw [SetLike.mem_coe, SetLike.mem_coe,
    HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
  exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one

/-- The group of local integral units $\mathcal{O}_{K_v}^\times$ has `localFiniteMulTamagawa`
volume equal to `localDiscrFactor v`. -/
@[simp, grind =]
theorem localFiniteMulTamagawa_integralUnits (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    localFiniteMulTamagawa v
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) =
      localDiscrFactor v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [integralUnits_eq_unitFiltration_zero v]
  change (localDiscrFactor v • TauCeti.localMulHaar (v.adicCompletion K))
    (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ) = _
  rw [smul_apply, smul_eq_mul, TauCeti.localMulHaar_unitFiltration_zero_raw, mul_one]

/-- Uniqueness of `localFiniteMulTamagawa v`: any multiplicative Haar measure on $K_v^\times$
assigning mass `localDiscrFactor v` to $\mathcal{O}_{K_v}^\times$ equals
`localFiniteMulTamagawa v`. -/
theorem eq_localFiniteMulTamagawa_of_measure_integralUnits (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (μ : Measure (v.adicCompletion K)ˣ) [μ.IsHaarMeasure]
    (hμ : μ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) = localDiscrFactor v) :
    μ = localFiniteMulTamagawa v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hU0 : μ (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ) =
      localDiscrFactor v := by
    rwa [← integralUnits_eq_unitFiltration_zero v]
  have huniq := Measure.haarMeasure_unique μ
    (TauCeti.unitFiltrationZeroPositiveCompacts (v.adicCompletion K))
  rw [TauCeti.coe_unitFiltrationZeroPositiveCompacts, hU0] at huniq
  exact huniq

/-! ### Comparison Between Additive and Multiplicative Measures at Finite Places -/

private lemma norm_adicCompletion_eq_normalizedAbsoluteValue (v : HeightOneSpectrum (𝓞 K))
    [Finite (𝓞 K ⧸ v.asIdeal)] (x : v.adicCompletion K) :
    ‖x‖ = (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) x : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hx,
      TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx, NNRat.cast_zpow, NNRat.cast_natCast,
      v.natCard_residueField_adicCompletion_eq_absNorm]
    congr 1
    have hval :
        (TauCeti.normalizedValuation (v.adicCompletion K) (Units.mk0 x hx) : ℤᵐ⁰) =
          (Valued.v x)⁻¹ := by
      have h := v.normalizedValuationWithZero_adicCompletion (K := K) x
      rw [show x = ((Units.mk0 x hx : (v.adicCompletion K)ˣ) : v.adicCompletion K) from rfl,
        TauCeti.normalizedValuationWithZero_coe] at h
      exact h
    have hlog := congrArg WithZero.log hval
    rw [WithZero.log_inv] at hlog
    set m := TauCeti.normalizedValuation (v.adicCompletion K) (Units.mk0 x hx)
    have hlog_lhs : WithZero.log (m : ℤᵐ⁰) = m.toAdd := by
      rw [← ofAdd_toAdd m, ← WithZero.exp_eq_coe_ofAdd, WithZero.log_exp, toAdd_ofAdd]
    rw [hlog_lhs] at hlog
    omega

/-- Integral of $\lvert x \rvert_v^{-1}$ against the local additive Tamagawa measure over
$\mathcal{O}_{K_v}^\times$:
$\int_{\mathcal{O}_{K_v}^\times} \lvert x \rvert_v^{-1}\,\mathrm{d}\nu_v(x)
= (1 - \mathrm{N}(v)^{-1})\,d_v$. -/
theorem setLIntegral_inv_norm_integralUnits (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    ∫⁻ x in Units.val '' ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ),
      ENNReal.ofReal ‖x‖⁻¹ ∂(localFiniteAddTamagawa v) =
    (1 - (v.asIdeal.absNorm : ℝ≥0∞)⁻¹) * localDiscrFactor v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hUeq : Units.val '' ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ) =
      Units.val '' (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ) := by
    rw [integralUnits_eq_unitFiltration_zero v]
  rw [hUeq]
  have hmeas : MeasurableSet (Units.val ''
      (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ)) := by
    rw [TauCeti.image_unitFiltration_zero_eq_valuationSphere_zero]
    rw [TauCeti.valuationSphere_eq_sdiff]
    have hopen0 : IsOpen (TauCeti.valuationBall (v.adicCompletion K) 0) := by
      rw [TauCeti.valuationBall_zero]
      exact Valuation.isOpen_integer
    obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion K) (.ofAdd 1)
    have hcl1 : IsClosed (TauCeti.valuationBall (v.adicCompletion K) 1) := by
      rw [TauCeti.valuationBall_eq_smul_integer hϖ 1]
      exact ((IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1).image
        (continuous_const_smul _)).isClosed
    exact (hopen0.sdiff hcl1).measurableSet
  have hcongr :
      ∫⁻ x in Units.val '' (TauCeti.unitFiltration (v.adicCompletion K) 0 :
            Set (v.adicCompletion K)ˣ),
          ENNReal.ofReal ‖x‖⁻¹ ∂(localFiniteAddTamagawa v) =
        ∫⁻ _ in Units.val '' (TauCeti.unitFiltration (v.adicCompletion K) 0 :
            Set (v.adicCompletion K)ˣ),
          (1 : ℝ≥0∞) ∂(localFiniteAddTamagawa v) := by
    refine setLIntegral_congr_fun hmeas fun x hx ↦ ?_
    rcases hx with ⟨u, hu, rfl⟩
    have hv1 : Valued.v (u : v.adicCompletion K) = 1 :=
      (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v).mp hu
    have hnorm1 : ‖(u : v.adicCompletion K)‖ = 1 := by
      rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v u.ne_zero, hv1,
        WithZero.log_one, zpow_zero]
    rw [hnorm1, inv_one, ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_const, one_mul]
  change (localDiscrFactor v • TauCeti.localAddHaar (v.adicCompletion K))
    (Units.val '' (TauCeti.unitFiltration (v.adicCompletion K) 0 : Set (v.adicCompletion K)ˣ)) = _
  rw [smul_apply, smul_eq_mul, TauCeti.localAddHaar_image_unitFiltration_zero,
    v.natCard_residueField_adicCompletion_eq_absNorm, mul_comm]

/-- Relation between the local multiplicative and additive Tamagawa measures at a finite place $v$:
$\mu_v = \frac{\mathrm{N}(v)}{\mathrm{N}(v) - 1}\,\lvert x \rvert_v^{-1}\,\mathrm{d}\nu_v(x)$. -/
theorem localFiniteMulTamagawa_eq_withDensity (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    localFiniteMulTamagawa v =
      ((v.asIdeal.absNorm : ℝ≥0∞) / ((v.asIdeal.absNorm : ℝ≥0∞) - 1)) •
        ((localFiniteAddTamagawa v).withDensity
          (fun x : v.adicCompletion K ↦ ENNReal.ofReal ‖x‖⁻¹)).comap Units.val := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set q : ℝ≥0∞ := (v.asIdeal.absNorm : ℝ≥0∞)
  have hq_gt_one : (1 : ℝ≥0∞) < q := by
    have h1 : 1 < Nat.card 𝓀[v.adicCompletion K] := Finite.one_lt_card
    rw [v.natCard_residueField_adicCompletion_eq_absNorm] at h1
    exact Nat.one_lt_cast.mpr h1
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq_gt_one).ne'
  have hqtop : q ≠ ∞ := ENNReal.natCast_ne_top _
  have hqsub0 : q - 1 ≠ 0 := (tsub_pos_of_lt hq_gt_one).ne'
  have hqsub_top : q - 1 ≠ ∞ := ne_top_of_le_ne_top hqtop tsub_le_self
  have hfac0 : q / (q - 1) ≠ 0 := (ENNReal.div_pos hq0 hqsub_top).ne'
  have hfactop : q / (q - 1) ≠ ∞ := ENNReal.div_ne_top hqtop hqsub0
  let ρ : Measure (v.adicCompletion K)ˣ :=
    ((localFiniteAddTamagawa v).withDensity
      (fun x : v.adicCompletion K ↦ ENNReal.ofReal ‖x‖⁻¹)).comap Units.val
  have hemb : MeasurableEmbedding (Units.val : (v.adicCompletion K)ˣ → v.adicCompletion K) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion K)).measurableEmbedding
  have hρ_inv : ρ.IsMulLeftInvariant :=
    isMulLeftInvariant_withDensity_comap_units (localFiniteAddTamagawa v) normHom
      continuous_norm (fun u ↦ norm_pos_iff.mpr u.ne_zero) fun u E ↦ by
        rw [TauCeti.addHaar_smul_units (localFiniteAddTamagawa v) u E]
        congr 1
        have hna := norm_adicCompletion_eq_normalizedAbsoluteValue v (u : v.adicCompletion K)
        change (((TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℚ≥0) : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ‖(u : v.adicCompletion K)‖
        rw [hna, show ((TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℝ)) =
          (((TauCeti.normalizedAbsoluteValue (v.adicCompletion K) u : ℚ≥0) : ℝ≥0) : ℝ) from rfl,
          ENNReal.ofReal_coe_nnreal]
  have hρ_U : ρ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ) =
      (1 - q⁻¹) * localDiscrFactor v := by
    have hUmeas : MeasurableSet
        ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) := by
      rw [integralUnits_eq_unitFiltration_zero v]
      exact (TauCeti.isOpen_unitFiltration 0).measurableSet
    rw [hemb.comap_apply, MeasureTheory.withDensity_apply _ (hemb.measurableSet_image.mpr hUmeas),
      setLIntegral_inv_norm_integralUnits v]
  have hmul_id : (q / (q - 1)) * (1 - q⁻¹) = 1 := by
    have hsub : (1 : ℝ≥0∞) - q⁻¹ = (q - 1) / q := by
      rw [ENNReal.sub_div (fun _ _ ↦ hq0), ENNReal.div_self hq0 hqtop, one_div]
    calc
      (q / (q - 1)) * (1 - q⁻¹) = (q * (q - 1)⁻¹) * ((q - 1) * q⁻¹) := by
        rw [hsub, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_comm q (q - 1)⁻¹,
          mul_comm (q - 1) q⁻¹]
      _ = (q * q⁻¹) * ((q - 1)⁻¹ * (q - 1)) := by ring
      _ = 1 := by
        rw [ENNReal.mul_inv_cancel hq0 hqtop, ENNReal.inv_mul_cancel hqsub0 hqsub_top, one_mul]
  have hρ_U_ne_zero : ρ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) ≠ 0 := by
    rw [hρ_U]
    have hpos : (0 : ℝ≥0∞) < 1 - q⁻¹ := tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hq_gt_one)
    exact mul_ne_zero hpos.ne' (localDiscrFactor_ne_zero v)
  have hρ_U_ne_top : ρ ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
      Set (v.adicCompletion K)ˣ) ≠ ∞ := by
    rw [hρ_U]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      (localDiscrFactor_ne_top v)
  have hρ_haar : ρ.IsHaarMeasure := by
    have hK_comp : IsCompact ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ) := by
      rw [integralUnits_eq_unitFiltration_zero v]
      exact TauCeti.isCompact_unitFiltration 0
    have hK_int : (interior ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ)).Nonempty := by
      rw [integralUnits_eq_unitFiltration_zero v, (TauCeti.isOpen_unitFiltration 0).interior_eq]
      exact ⟨1, one_mem _⟩
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior ρ _ hK_comp hK_int
      hρ_U_ne_zero hρ_U_ne_top
  have hsmul_haar : ((q / (q - 1)) • ρ).IsHaarMeasure :=
    IsHaarMeasure.smul ρ hfac0 hfactop
  refine (eq_localFiniteMulTamagawa_of_measure_integralUnits v ((q / (q - 1)) • ρ) ?_).symm
  rw [smul_apply, smul_eq_mul, hρ_U, ← mul_assoc, hmul_id, one_mul]

end LocalFiniteMulTamagawa

/-! ### Concrete Evaluations Over $\mathbb{Q}$ -/

section RatWitnesses

/-- At every finite place of $\mathbb{Q}$, the local discriminant factor equals $1$. -/
@[simp]
theorem localDiscrFactor_rat (v : HeightOneSpectrum (𝓞 ℚ)) : localDiscrFactor v = 1 := by
  have hdiscr : (NumberField.discr ℚ).natAbs = 1 := by
    rw [Rat.numberField_discr]
    rfl
  have hD : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
    rw [← Ideal.absNorm_eq_one_iff, NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), hdiscr]
  have hmul : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 ℚ)) = 0 := by
    rw [hD]
    exact multiplicity_eq_zero_of_not_dvd fun hdvd ↦
      v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hdvd))
  simp [localDiscrFactor_def, hmul]

/-- At every finite place $v$ of $\mathbb{Q}$, the local multiplicative Tamagawa measure assigns
volume $1$ to $\mathbb{Z}_p^\times$. -/
theorem localFiniteMulTamagawa_rat_integralUnits (v : HeightOneSpectrum (𝓞 ℚ))
    [MeasurableSpace (v.adicCompletion ℚ)ˣ] [BorelSpace (v.adicCompletion ℚ)ˣ] :
    localFiniteMulTamagawa v
      ((Submonoid.ofClass (v.adicCompletionIntegers ℚ)).units : Set (v.adicCompletion ℚ)ˣ) = 1 := by
  rw [localFiniteMulTamagawa_integralUnits, localDiscrFactor_rat]

/-- At the infinite place of $\mathbb{Q}$, the units mapping into $[1, e]$ under the canonical real
embedding have `localInfMulTamagawa` measure $1$. -/
theorem localInfMulTamagawa_rat_pos_Icc :
    let _ : MeasurableSpace Rat.infinitePlace.Completion := borel Rat.infinitePlace.Completion
    let _ : MeasurableSpace Rat.infinitePlace.Completionˣ := borel Rat.infinitePlace.Completionˣ
    localInfMulTamagawa Rat.infinitePlace
      {u : Rat.infinitePlace.Completionˣ |
        InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace (u : _) ∈
          Set.Icc (1 : ℝ) (Real.exp 1)} = 1 := by
  intro _ _
  have _ : BorelSpace Rat.infinitePlace.Completion := ⟨rfl⟩
  have _ : BorelSpace Rat.infinitePlace.Completionˣ := ⟨rfl⟩
  have _ : BorelSpace ℝˣ := borelSpace_units_of_field ℝ
  let hw := Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let i := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
  let eu : Rat.infinitePlace.Completionˣ →* ℝˣ := Units.map e.toMonoidHom
  let E : Set ℝˣ := {u : ℝˣ | (u : ℝ) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage Units.continuous_val.measurable
  have hpre :
      {u : Rat.infinitePlace.Completionˣ |
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (u : _) ∈
          Set.Icc (1 : ℝ) (Real.exp 1)} = eu ⁻¹' E := by
    ext u
    rfl
  rw [hpre]
  have hmap := localInfMulTamagawa_map_ringEquivReal hw
  have hmeas_eu : Measurable eu := (Continuous.units_map _ i.continuous).measurable
  have hval := congrArg (fun m ↦ m E) hmap
  rw [Measure.map_apply hmeas_eu hE_meas] at hval
  rw [hval]
  have hval_emb : MeasurableEmbedding (Units.val : ℝˣ → ℝ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding
  have himg : Units.val '' E = Set.Icc (1 : ℝ) (Real.exp 1) := by
    ext r
    simp only [mem_image, E, mem_ofPred_eq, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · rintro ⟨hr1, hre⟩
      have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
      exact ⟨Units.mk0 r hr0, ⟨hr1, hre⟩, Units.val_mk0 hr0⟩
  rw [hval_emb.comap_apply,
    MeasureTheory.withDensity_apply _ (hval_emb.measurableSet_image.mpr hE_meas), himg]
  have hcongr :
      ∫⁻ x in Set.Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal |x|⁻¹ ∂(volume : Measure ℝ) =
        ∫⁻ x in Set.Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal x⁻¹ ∂(volume : Measure ℝ) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [abs_of_pos (zero_lt_one.trans_le hx.1)]
  rw [hcongr]
  have hle : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Icc 1 (Real.exp 1)) volume := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_inv₀.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      inv_nonneg.mpr (zero_le_one.trans hx.1))]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle,
    integral_inv_of_pos zero_lt_one (Real.exp_pos 1),
    div_one, Real.log_exp, ENNReal.ofReal_one]

end RatWitnesses

end TauCeti.GlobalNumberFields
