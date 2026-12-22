module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.GroupTheory.Amenable.MeanConvolution
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.GroupTheory.Amenable.Discrete

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Radon–Nikodym Densities of Invariant Means on Compact Closures

Given discrete additive abelian `G`, compact Hausdorff Borel additive abelian `K`, dense-range
`τ : G →ₜ+ K`, and left-invariant `ν : TauCeti.Mean (Multiplicative G)`, each `f : G → [0, 1]`
determines a regular Borel measure `TopologicalAddGroup.rnMeasure τ ν f hf ≤
TopologicalAddGroup.addHaarProb K` and a measurable density
`TopologicalAddGroup.rnDensity τ ν f hf : K → [0, 1]` (`TopologicalAddGroup.setRnDensity` for
`1_A`). We prove existence, domination, uniqueness, support, partition/cover sums, pushforward and
surjective Fourier equivariance, and endomorphism domination (with Bohr specialization); subgroup
extensions, scaling laws, and the mean–compact convolution bridge appear in
`PaperLib.GroupTheory.Amenable.SubgroupDensity`.

## Main declarations

* `TauCeti.UCB.ofAddUnit`, `TopologicalAddGroup.setIndicatorUCB`,
  `TauCeti.ComplexUCB.compAddDenseHom`, `TopologicalAddGroup.conjCharCMap`.
* `TopologicalAddGroup.rnMeasure`, `TopologicalAddGroup.rnMeasure_le_addHaarProb`,
  `TopologicalAddGroup.rnDensity`, `TopologicalAddGroup.measurable_rnDensity`,
  `TopologicalAddGroup.rnDensity_mem_Icc`, `TopologicalAddGroup.memLp_rnDensity`,
  `TopologicalAddGroup.integral_mul_rnDensity`,
  `TopologicalAddGroup.integral_mul_rnDensity_complex`, `TopologicalAddGroup.rnDensity_ae_unique`,
  `TopologicalAddGroup.rnDensity_add_ae`, `TopologicalAddGroup.rnDensity_mono_ae`,
  `TopologicalAddGroup.rnDensity_zero_ae`, `TopologicalAddGroup.rnDensity_one_ae`,
  `TopologicalAddGroup.rnDensity_neg_invConj_ae`.
* `TopologicalAddGroup.setRnDensity`, `TopologicalAddGroup.integral_setRnDensity`,
  `TopologicalAddGroup.setRnDensity_ae_eq_zero_compl_closure`,
  `TopologicalAddGroup.sum_setRnDensity_ae_eq_one`,
  `TopologicalAddGroup.one_le_sum_setRnDensity_ae`.
* `TopologicalAddGroup.pushforwardAddMean`, `TauCeti.Mean.IsLeftInvariant.pushforwardAddMean`,
  `TopologicalAddGroup.rnDensity_comp_ae_eq_comp`, `TopologicalAddGroup.rangeClosedAddSubgroup`,
  `TopologicalAddGroup.setRnDensity_le_pushforward_comp_ae`,
  `TopologicalAddGroup.setRnDensity_le_pushforward_comp_ae_bohr`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise

/-! ### 1. Additive unit-interval functions, indicators, and complex compact pullbacks -/

namespace TauCeti.UCB
section DiscreteAdditiveUCB
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- View `f : G → ℝ` valued in `[0, 1]` as an element of `UCB (Multiplicative G)`. -/
def ofAddUnit (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : UCB (Multiplicative G) :=
  ofBounded (f ∘ Multiplicative.toAdd) 1 fun x ↦ by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hf x.toAdd).1]; exact (hf x.toAdd).2

/-- Definitional expansion of `TauCeti.UCB.ofAddUnit`. -/
theorem ofAddUnit_def (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    ofAddUnit f hf = ofBounded (f ∘ Multiplicative.toAdd) 1 fun x ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hf x.toAdd).1]
      exact (hf x.toAdd).2 := (rfl)

@[simp, grind =] theorem ofAddUnit_apply (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1)
    (x : Multiplicative G) : (ofAddUnit f hf : Multiplicative G →ᵇ ℝ) x = f x.toAdd := by
  simp [ofAddUnit_def]
end DiscreteAdditiveUCB
end TauCeti.UCB

namespace TopologicalAddGroup
open TauCeti
section DiscreteAdditiveIndicator
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- The indicator function `1_A` of `A ⊆ G` in `UCB (Multiplicative G)`. -/
def setIndicatorUCB (A : Set G) : UCB (Multiplicative G) :=
  UCB.ofAddUnit (A.indicator 1) fun g ↦ by
    classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]

/-- Definitional expansion of `TopologicalAddGroup.setIndicatorUCB`. -/
theorem setIndicatorUCB_def (A : Set G) :
    setIndicatorUCB A = UCB.ofAddUnit (A.indicator 1)
      fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg] := (rfl)

@[simp, grind =] theorem setIndicatorUCB_apply (A : Set G) (x : Multiplicative G) :
    (setIndicatorUCB A : Multiplicative G →ᵇ ℝ) x = A.indicator (1 : G → ℝ) x.toAdd := by
  simp [setIndicatorUCB_def]

@[simp] theorem setIndicatorUCB_empty : setIndicatorUCB (∅ : Set G) = 0 := UCB.ext fun _ ↦ by simp

@[simp] theorem setIndicatorUCB_univ : setIndicatorUCB (Set.univ : Set G) = 1 :=
  UCB.ext fun _ ↦ by simp
end DiscreteAdditiveIndicator
end TopologicalAddGroup

namespace TauCeti.ComplexUCB
section ComplexPullback
variable {G K : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]

/-- Complex additive pullback `h ↦ h ∘ τ` of `C(K, ℂ)` into `ComplexUCB (Multiplicative G)`. -/
def compAddDenseHom (τ : G →ₜ+ K) (h : C(K, ℂ)) : ComplexUCB (Multiplicative G) :=
  ofReal (UCB.compAddDenseHom τ ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩) +
    Complex.I •
      ofReal (UCB.compAddDenseHom τ ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩)

/-- Definitional expansion of `TauCeti.ComplexUCB.compAddDenseHom`. -/
theorem compAddDenseHom_def (τ : G →ₜ+ K) (h : C(K, ℂ)) :
    compAddDenseHom τ h =
      ofReal (UCB.compAddDenseHom τ ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩) +
        Complex.I • ofReal
          (UCB.compAddDenseHom τ ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩) :=
  (rfl)

@[simp, grind =] theorem compAddDenseHom_apply (τ : G →ₜ+ K) (h : C(K, ℂ))
    (x : Multiplicative G) :
    (compAddDenseHom τ h : Multiplicative G →ᵇ ℂ) x = h (τ x.toAdd) := by
  apply Complex.ext <;> simp [compAddDenseHom_def]
end ComplexPullback
end TauCeti.ComplexUCB

namespace TopologicalAddGroup
open TauCeti

/-! ### 2. Riesz measure, absolute continuity, and Radon–Nikodym densities -/

section FourierUniqueness
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The conjugated continuous character `x ↦ star (χ x)` in `C(K, ℂ)`. -/
def conjCharCMap (χ : PontryaginDual (Multiplicative K)) : C(K, ℂ) :=
  ⟨fun x ↦ star (χ (Multiplicative.ofAdd x) : ℂ),
    continuous_star.comp (continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd))⟩

omit [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
@[simp, grind =] theorem conjCharCMap_apply (χ : PontryaginDual (Multiplicative K)) (x : K) :
    conjCharCMap χ x = star (χ (Multiplicative.ofAdd x) : ℂ) := (rfl)

private lemma integrable_continuous_mul_of_memLp {u : K → ℝ}
    (hu : MemLp u 2 (TopologicalAddGroup.addHaarProb K)) (h : C(K, ℝ)) :
    Integrable (fun x ↦ h x * u x) (TopologicalAddGroup.addHaarProb K) :=
  (hu.integrable one_le_two).bdd_mul (c := ‖h‖) h.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ h.norm_coe_le_norm x)

private lemma integral_complex_split {u : K → ℝ}
    (hu : MemLp u 2 (TopologicalAddGroup.addHaarProb K)) (h : C(K, ℂ)) :
    ∫ x, h x * (u x : ℂ) ∂(TopologicalAddGroup.addHaarProb K) =
      ((∫ x, (h x).re * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) +
        ((∫ x, (h x).im * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) * Complex.I := by
  let hre : C(K, ℝ) := ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩
  let him : C(K, ℝ) := ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩
  have h1 : Integrable (fun x ↦ ((hre x * u x : ℝ) : ℂ)) (TopologicalAddGroup.addHaarProb K) :=
    (integrable_continuous_mul_of_memLp hu hre).ofReal
  have h2 : Integrable (fun x ↦ ((him x * u x : ℝ) : ℂ) * Complex.I)
      (TopologicalAddGroup.addHaarProb K) :=
    ((integrable_continuous_mul_of_memLp hu him).ofReal).mul_const Complex.I
  rw [show (fun x ↦ h x * (u x : ℂ)) = fun x ↦
      ((hre x * u x : ℝ) : ℂ) + ((him x * u x : ℝ) : ℂ) * Complex.I from
      funext fun x ↦ Complex.ext (by simp [hre, him]) (by simp [hre, him]),
    integral_add h1 h2, integral_mul_const,
    show (∫ x, ((hre x * u x : ℝ) : ℂ) ∂(TopologicalAddGroup.addHaarProb K)) =
      ((∫ x, hre x * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) from integral_ofReal,
    show (∫ x, ((him x * u x : ℝ) : ℂ) ∂(TopologicalAddGroup.addHaarProb K)) =
      ((∫ x, him x * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) from integral_ofReal]
  rfl

/-- **`L²` Fourier uniqueness** on compact abelian groups. -/
theorem ae_eq_of_haarFourierCoeff_eq {f g : K → ℂ}
    (hf : MemLp f 2 (TopologicalAddGroup.addHaarProb K))
    (hg : MemLp g 2 (TopologicalAddGroup.addHaarProb K))
    (heq : ∀ γ : PontryaginDual (Multiplicative K),
      TopologicalAddGroup.haarFourierCoeff f γ = TopologicalAddGroup.haarFourierCoeff g γ) :
    f =ᵐ[TopologicalAddGroup.addHaarProb K] g := by
  have hsub : MemLp (f - g) 2 (TopologicalAddGroup.addHaarProb K) := hf.sub hg
  have hcoeff : ∀ γ, TopologicalAddGroup.haarFourierCoeff (f - g) γ = 0 := fun γ ↦ by
    rw [show (f - g) = f + (-1 : ℂ) • g from by ext x; simp [sub_eq_add_neg],
      TopologicalAddGroup.haarFourierCoeff_add (hf.integrable one_le_two)
        ((hg.integrable one_le_two).smul (-1 : ℂ)), TopologicalAddGroup.haarFourierCoeff_smul,
      heq γ]; ring
  have hint0 : ∫ x, ‖(f - g) x‖ ^ 2 ∂(TopologicalAddGroup.addHaarProb K) = 0 := by
    rw [← TopologicalAddGroup.tsum_norm_haarFourierCoeff_sq hsub]; simp [hcoeff]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ sq_nonneg ‖(f - g) x‖)
    (hsub.integrable_norm_pow (by norm_num))).mp hint0] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-- Real `L²` uniqueness against continuous test functions on `K`. -/
theorem ae_eq_of_integral_continuous_mul_eq {f g : K → ℝ}
    (hf : MemLp f 2 (TopologicalAddGroup.addHaarProb K))
    (hg : MemLp g 2 (TopologicalAddGroup.addHaarProb K))
    (heq : ∀ h : C(K, ℝ),
      ∫ x, h x * f x ∂(TopologicalAddGroup.addHaarProb K) =
        ∫ x, h x * g x ∂(TopologicalAddGroup.addHaarProb K)) :
    f =ᵐ[TopologicalAddGroup.addHaarProb K] g := by
  have hce : (fun x ↦ (f x : ℂ)) =ᵐ[TopologicalAddGroup.addHaarProb K] fun x ↦ (g x : ℂ) := by
    refine ae_eq_of_haarFourierCoeff_eq (Complex.ofRealCLM.comp_memLp' hf)
      (Complex.ofRealCLM.comp_memLp' hg) fun γ ↦ ?_
    let cRe : C(K, ℝ) := ⟨fun x ↦ (conjCharCMap γ x).re,
      Complex.continuous_re.comp (conjCharCMap γ).continuous⟩
    let cIm : C(K, ℝ) := ⟨fun x ↦ (conjCharCMap γ x).im,
      Complex.continuous_im.comp (conjCharCMap γ).continuous⟩
    have hc : ∀ (u : K → ℝ), MemLp u 2 (TopologicalAddGroup.addHaarProb K) →
        TopologicalAddGroup.haarFourierCoeff (fun x ↦ (u x : ℂ)) γ =
          ((∫ x, cRe x * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) +
            ((∫ x, cIm x * u x ∂(TopologicalAddGroup.addHaarProb K) : ℝ) : ℂ) * Complex.I :=
      fun u hu ↦ by
        rw [TopologicalAddGroup.haarFourierCoeff_def,
          show (fun x ↦ (u x : ℂ) * star (γ (Multiplicative.ofAdd x) : ℂ)) =
            fun x ↦ conjCharCMap γ x * (u x : ℂ) from funext fun _ ↦ mul_comm _ _]
        exact integral_complex_split hu (conjCharCMap γ)
    rw [hc f hf, hc g hg, heq cRe, heq cIm]
  filter_upwards [hce] with x hx; exact Complex.ofReal_injective hx
end FourierUniqueness

section RadonNikodym
variable {G K : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

private lemma apply_compAddDenseHom_topHaar {ν : Mean (Multiplicative G)}
    (hν : ν.IsLeftInvariant) {τ : G →ₜ+ K} (hτ : DenseRange τ) (h : C(K, ℝ)) :
    ν (UCB.compAddDenseHom τ h) = ∫ x, h x ∂(TopologicalAddGroup.addHaarProb K) := by
  rw [hν.apply_compAddDenseHom hτ h,
    TopologicalAddGroup.eq_addHaarProb_of_isAddLeftInvariant K (BohrCompactification.addHaarProb K)]

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private def rnFunctional (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun h := ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf)
  map_add' _ _ := by rw [map_add, add_mul, map_add]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc, map_smul, RingHom.id_apply]

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma rnFunctional_nonneg (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (h : C(K, ℝ)) (hh : 0 ≤ h) :
    0 ≤ rnFunctional τ ν f hf h :=
  map_nonneg ν <| UCB.le_def.2 fun x ↦ by
    have h1 : 0 ≤ (UCB.compAddDenseHom τ h : Multiplicative G →ᵇ ℝ) x := by
      simpa using hh (τ x.toAdd)
    have h2 : 0 ≤ (UCB.ofAddUnit f hf : Multiplicative G →ᵇ ℝ) x := by simpa using (hf x.toAdd).1
    simpa using mul_nonneg h1 h2

/-- Regular Borel measure on `K` representing `h ↦ ν ((h ∘ τ) · f)` via Riesz–Markov–Kakutani. -/
def rnMeasure (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : Measure K :=
  (LinearMap.exists_regular_integral_eq (rnFunctional τ ν f hf)
    (rnFunctional_nonneg τ ν f hf)).choose

/-- `rnMeasure τ ν f hf` is regular. -/
instance rnMeasure_regular (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : (rnMeasure τ ν f hf).Regular :=
  (LinearMap.exists_regular_integral_eq (rnFunctional τ ν f hf)
    (rnFunctional_nonneg τ ν f hf)).choose_spec.1

/-- `rnMeasure τ ν f hf` is finite on compact `K`. -/
instance isFiniteMeasure_rnMeasure (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : IsFiniteMeasure (rnMeasure τ ν f hf) :=
  ⟨isCompact_univ.measure_lt_top⟩

/-- Riesz–Markov–Kakutani integral identity for `TopologicalAddGroup.rnMeasure`. -/
theorem integral_rnMeasure (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (h : C(K, ℝ)) :
    ∫ x, h x ∂(rnMeasure τ ν f hf) = ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf) :=
  (LinearMap.exists_regular_integral_eq (rnFunctional τ ν f hf)
    (rnFunctional_nonneg τ ν f hf)).choose_spec.2 h

omit [AddCommGroup K] [IsTopologicalAddGroup K] [T2Space K] in
private lemma measure_real_le_integral_of_eqOn_one {μ : Measure K} [IsFiniteMeasure μ]
    {V : Set K} (hV : IsClosed V) {g : C(K, ℝ)} (hgV : EqOn g 1 V) (hg0 : ∀ x, 0 ≤ g x) :
    μ.real V ≤ ∫ x, g x ∂μ := by
  rw [← integral_indicator_one hV.measurableSet]
  refine integral_mono ((integrable_indicator_iff hV.measurableSet).2 (integrable_const 1))
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun x ↦ by
      by_cases hx : x ∈ V
      · rw [Set.indicator_of_mem hx, Pi.one_apply, hgV hx, Pi.one_apply]
      · rw [Set.indicator_of_notMem hx]; exact hg0 x

/-- **Domination by Haar probability**: `rnMeasure τ ν f hf ≤ TopologicalAddGroup.addHaarProb K`. -/
theorem rnMeasure_le_addHaarProb {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    rnMeasure τ ν f hf ≤ TopologicalAddGroup.addHaarProb K := by
  let μ₁ := rnMeasure τ ν f hf; let μ₂ := TopologicalAddGroup.addHaarProb K
  refine Measure.le_iff.2 fun B hB ↦ ?_
  rw [hB.measure_eq_iSup_isCompact (μ := μ₁)]
  refine iSup_le fun V ↦ iSup_le fun hVB ↦ iSup_le fun hV ↦ ?_
  rw [B.measure_eq_iInf_isOpen (μ := μ₂)]
  refine le_iInf fun U ↦ le_iInf fun hBU ↦ le_iInf fun hU ↦ ?_
  obtain ⟨g, hgU, hgV, hg01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hV.isClosed (Set.disjoint_compl_left_iff_subset.mpr (hVB.trans hBU))
  have hle_int : ∫ x, g x ∂μ₁ ≤ ∫ x, g x ∂μ₂ := by
    rw [integral_rnMeasure, ← apply_compAddDenseHom_topHaar hν hτ g]
    exact OrderHomClass.mono ν <| UCB.le_def.2 fun x ↦ by
      simpa using mul_le_of_le_one_right (hg01 (τ x.toAdd)).1 (hf x.toAdd).2
  have hle_U : ∫ x, g x ∂μ₂ ≤ μ₂.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((integrable_indicator_iff hU.measurableSet).2 (integrable_const 1)) fun x ↦ by
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact (hg01 x).2
        · rw [Set.indicator_of_notMem hx, hgU hx, Pi.zero_apply]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ V), ← ENNReal.ofReal_toReal (measure_ne_top μ₂ U)]
  exact ENNReal.ofReal_le_ofReal
    ((measure_real_le_integral_of_eqOn_one hV.isClosed hgV fun x ↦ (hg01 x).1).trans
      (hle_int.trans hle_U))

/-- Absolute continuity `rnMeasure τ ν f hf ≪ TopologicalAddGroup.addHaarProb K`. -/
theorem rnMeasure_absolutelyContinuous {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    rnMeasure τ ν f hf ≪ TopologicalAddGroup.addHaarProb K :=
  Measure.absolutelyContinuous_of_le (rnMeasure_le_addHaarProb hτ hν f hf)

/-- The **Radon–Nikodym density** `ρ_f^ν : K → [0, 1]`. -/
def rnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (x : K) : ℝ :=
  min 1 (((rnMeasure τ ν f hf).rnDeriv (TopologicalAddGroup.addHaarProb K) x).toReal)

/-- Definitional expansion of `TopologicalAddGroup.rnDensity`. -/
theorem rnDensity_def (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (x : K) :
    rnDensity τ ν f hf x =
      min 1 (((rnMeasure τ ν f hf).rnDeriv (TopologicalAddGroup.addHaarProb K) x).toReal) := (rfl)

/-- `rnDensity τ ν f hf` is Borel measurable. -/
theorem measurable_rnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) : Measurable (rnDensity τ ν f hf) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Pointwise bounds `rnDensity τ ν f hf x ∈ [0, 1]`. -/
theorem rnDensity_mem_Icc (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (x : K) :
    rnDensity τ ν f hf x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left 1 _⟩

/-- `rnDensity τ ν f hf` lies in `L^p(addHaarProb K)`. -/
theorem memLp_rnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G))
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (p : ℝ≥0∞) :
    MemLp (rnDensity τ ν f hf) p (TopologicalAddGroup.addHaarProb K) :=
  MemLp.of_bound (measurable_rnDensity τ ν f hf).aestronglyMeasurable 1 <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rnDensity_mem_Icc τ ν f hf x).1]
      exact (rnDensity_mem_Icc τ ν f hf x).2

private lemma rnDensity_ae_eq_toReal_rnDeriv {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity τ ν f hf =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun x ↦ ((rnMeasure τ ν f hf).rnDeriv (TopologicalAddGroup.addHaarProb K) x).toReal := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (rnMeasure_le_addHaarProb hτ hν f hf)] with x hx
  exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx)

/-- **Real defining identity of `rnDensity`**. -/
theorem integral_mul_rnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (h : C(K, ℝ)) :
    ∫ x, h x * rnDensity τ ν f hf x ∂(TopologicalAddGroup.addHaarProb K) =
      ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf) := by
  have hcongr : (fun x ↦ h x * rnDensity τ ν f hf x) =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun x ↦ ((rnMeasure τ ν f hf).rnDeriv (TopologicalAddGroup.addHaarProb K) x).toReal • h x :=
    (rnDensity_ae_eq_toReal_rnDeriv hτ hν f hf).mono fun x hx ↦ by
      dsimp only; rw [hx, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hcongr,
    integral_rnDeriv_smul (rnMeasure_absolutelyContinuous hτ hν f hf), integral_rnMeasure]

/-- **Complex defining identity of `rnDensity`**. -/
theorem integral_mul_rnDensity_complex {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) (h : C(K, ℂ)) :
    ∫ x, h x * (rnDensity τ ν f hf x : ℂ) ∂(TopologicalAddGroup.addHaarProb K) =
      ν.toComplexMean
        (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) := by
  let hre : C(K, ℝ) := ⟨fun x ↦ (h x).re, Complex.continuous_re.comp h.continuous⟩
  let him : C(K, ℝ) := ⟨fun x ↦ (h x).im, Complex.continuous_im.comp h.continuous⟩
  have hre_eq : ∫ x, (h x).re * rnDensity τ ν f hf x ∂(TopologicalAddGroup.addHaarProb K) =
      ν (UCB.compAddDenseHom τ hre * UCB.ofAddUnit f hf) := integral_mul_rnDensity hτ hν f hf hre
  have him_eq : ∫ x, (h x).im * rnDensity τ ν f hf x ∂(TopologicalAddGroup.addHaarProb K) =
      ν (UCB.compAddDenseHom τ him * UCB.ofAddUnit f hf) := integral_mul_rnDensity hτ hν f hf him
  have hre_ucb : ComplexUCB.re
      (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
      UCB.compAddDenseHom τ hre * UCB.ofAddUnit f hf := UCB.ext fun _ ↦ by simp [hre]
  have him_ucb : ComplexUCB.im
      (ComplexUCB.compAddDenseHom τ h * ComplexUCB.ofReal (UCB.ofAddUnit f hf)) =
      UCB.compAddDenseHom τ him * UCB.ofAddUnit f hf := UCB.ext fun _ ↦ by simp [him]
  rw [integral_complex_split (memLp_rnDensity τ ν f hf 2) h, hre_eq, him_eq,
    Mean.toComplexMean_apply, hre_ucb, him_ucb]

/-- Fourier coefficient formula for `rnDensity`. -/
theorem haarFourierCoeff_rnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1)
    (χ : PontryaginDual (Multiplicative K)) :
    TopologicalAddGroup.haarFourierCoeff (fun x ↦ (rnDensity τ ν f hf x : ℂ)) χ =
      ν.toComplexMean
        (ComplexUCB.compAddDenseHom τ (conjCharCMap χ) *
          ComplexUCB.ofReal (UCB.ofAddUnit f hf)) := by
  rw [TopologicalAddGroup.haarFourierCoeff_def, ← integral_mul_rnDensity_complex hτ hν f hf]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp [mul_comm]

/-- Almost-everywhere uniqueness of `rnDensity` among `L²(addHaarProb K)` functions. -/
theorem rnDensity_ae_unique_of_memLp {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1)
    {ρ : K → ℝ} (hρ : MemLp ρ 2 (TopologicalAddGroup.addHaarProb K))
    (hint : ∀ h : C(K, ℝ),
      ∫ x, h x * ρ x ∂(TopologicalAddGroup.addHaarProb K) =
        ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf)) :
    ρ =ᵐ[TopologicalAddGroup.addHaarProb K] rnDensity τ ν f hf :=
  ae_eq_of_integral_continuous_mul_eq hρ (memLp_rnDensity τ ν f hf 2) fun h ↦
    (hint h).trans (integral_mul_rnDensity hτ hν f hf h).symm

/-- Almost-everywhere uniqueness of `rnDensity` among measurable `[0, 1]`-valued functions. -/
theorem rnDensity_ae_unique {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1)
    {ρ : K → ℝ} (hρ_meas : AEStronglyMeasurable ρ (TopologicalAddGroup.addHaarProb K))
    (hρ_Icc : ∀ᵐ x ∂(TopologicalAddGroup.addHaarProb K), ρ x ∈ Set.Icc (0 : ℝ) 1)
    (hint : ∀ h : C(K, ℝ),
      ∫ x, h x * ρ x ∂(TopologicalAddGroup.addHaarProb K) =
        ν (UCB.compAddDenseHom τ h * UCB.ofAddUnit f hf)) :
    ρ =ᵐ[TopologicalAddGroup.addHaarProb K] rnDensity τ ν f hf :=
  rnDensity_ae_unique_of_memLp hτ hν f hf
    (MemLp.of_bound hρ_meas 1 (hρ_Icc.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)) hint

/-- Additivity of `rnDensity` when `f₁ + f₂` remains valued in `[0, 1]`. -/
theorem rnDensity_add_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {f₁ f₂ : G → ℝ} (hf₁ : ∀ g, f₁ g ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ g, f₂ g ∈ Set.Icc (0 : ℝ) 1) (hf₁₂ : ∀ g, (f₁ + f₂) g ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity τ ν (f₁ + f₂) hf₁₂ =ᵐ[TopologicalAddGroup.addHaarProb K]
      rnDensity τ ν f₁ hf₁ + rnDensity τ ν f₂ hf₂ := by
  refine (rnDensity_ae_unique_of_memLp hτ hν (f₁ + f₂) hf₁₂
    ((memLp_rnDensity τ ν f₁ hf₁ 2).add (memLp_rnDensity τ ν f₂ hf₂ 2)) fun h ↦ ?_).symm
  have hsum : UCB.ofAddUnit (f₁ + f₂) hf₁₂ = UCB.ofAddUnit f₁ hf₁ + UCB.ofAddUnit f₂ hf₂ :=
    UCB.ext fun _ ↦ by simp
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_continuous_mul_of_memLp (memLp_rnDensity τ ν f₁ hf₁ 2) h)
      (integrable_continuous_mul_of_memLp (memLp_rnDensity τ ν f₂ hf₂ 2) h),
    integral_mul_rnDensity hτ hν f₁ hf₁ h, integral_mul_rnDensity hτ hν f₂ hf₂ h,
    ← map_add, ← mul_add, ← hsum]

/-- Monotonicity of `rnDensity` in `f`. -/
theorem rnDensity_mono_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {f₁ f₂ : G → ℝ} (hf₁ : ∀ g, f₁ g ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ g, f₂ g ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ g, f₁ g ≤ f₂ g) :
    rnDensity τ ν f₁ hf₁ ≤ᵐ[TopologicalAddGroup.addHaarProb K] rnDensity τ ν f₂ hf₂ := by
  let d : G → ℝ := fun g ↦ f₂ g - f₁ g
  have hd : ∀ g, d g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦
    ⟨sub_nonneg.2 (hle g), by linarith [(hf₁ g).1, (hf₂ g).2]⟩
  have hsum : f₁ + d = f₂ := funext fun g ↦ add_sub_cancel _ _
  filter_upwards [rnDensity_add_ae hτ hν hf₁ hd (hsum.symm ▸ hf₂)] with x hx
  have h1 : rnDensity τ ν f₂ hf₂ x = rnDensity τ ν f₁ hf₁ x + rnDensity τ ν d hd x := by
    simpa only [hsum, Pi.add_apply] using hx
  linarith [(rnDensity_mem_Icc τ ν d hd x).1]

/-- The Radon–Nikodym density of `0` vanishes almost everywhere. -/
theorem rnDensity_zero_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) :
    rnDensity τ ν (0 : G → ℝ) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) =ᵐ[TopologicalAddGroup.addHaarProb K]
      0 := by
  refine (rnDensity_ae_unique_of_memLp hτ hν (0 : G → ℝ) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    MemLp.zero fun h ↦ ?_).symm
  have h0 : UCB.ofAddUnit (0 : G → ℝ) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) = 0 :=
    UCB.ext fun x ↦ (UCB.ofAddUnit_apply _ _ x).trans rfl
  simp [h0]

/-- The Radon–Nikodym density of `1` is `1` almost everywhere. -/
theorem rnDensity_one_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) :
    rnDensity τ ν (1 : G → ℝ) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) =ᵐ[TopologicalAddGroup.addHaarProb K]
      1 := by
  refine (rnDensity_ae_unique_of_memLp hτ hν (1 : G → ℝ) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (memLp_const 1) fun h ↦ ?_).symm
  have h1 : UCB.ofAddUnit (1 : G → ℝ) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) = 1 :=
    UCB.ext fun x ↦ (UCB.ofAddUnit_apply _ _ x).trans rfl
  simp [h1, apply_compAddDenseHom_topHaar hν hτ h]

/-- **Reflection identity**: reversing `f` and conjugating `ν` reflects `rnDensity` across `-z`. -/
theorem rnDensity_neg_invConj_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : G → ℝ) (hf : ∀ g : G, f g ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity τ ν.invConj (fun g ↦ f (-g)) (fun g ↦ hf (-g)) =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun z ↦ rnDensity τ ν f hf (-z) := by
  refine (rnDensity_ae_unique_of_memLp hτ hν.invConj (fun g ↦ f (-g)) (fun g ↦ hf (-g))
    ((memLp_rnDensity τ ν f hf 2).comp_measurePreserving (Measure.measurePreserving_neg _))
    fun h ↦ ?_).symm
  let hneg : C(K, ℝ) := ⟨fun z ↦ h (-z), h.continuous.comp continuous_neg⟩
  have hucb : UCB.invComp (UCB.compAddDenseHom τ h *
      UCB.ofAddUnit (fun g ↦ f (-g)) (fun g ↦ hf (-g))) =
      UCB.compAddDenseHom τ hneg * UCB.ofAddUnit f hf := UCB.ext fun _ ↦ by simp [hneg]
  calc ∫ z, h z * rnDensity τ ν f hf (-z) ∂(TopologicalAddGroup.addHaarProb K)
      = ∫ z, hneg z * rnDensity τ ν f hf z ∂(TopologicalAddGroup.addHaarProb K) := by
        rw [← TopologicalAddGroup.integral_addHaarProb_neg]; simp [hneg]
    _ = ν (UCB.compAddDenseHom τ hneg * UCB.ofAddUnit f hf) :=
        integral_mul_rnDensity hτ hν f hf hneg
    _ = ν.invConj (UCB.compAddDenseHom τ h * UCB.ofAddUnit (fun g ↦ f (-g)) (fun g ↦ hf (-g))) := by
        rw [Mean.invConj_apply, hucb]

/-! ### 3. Set Radon–Nikodym densities, support, and partition/cover sums -/

/-- The Radon–Nikodym density `ρ_A^ν : K → [0, 1]` of a subset `A ⊆ G`. -/
def setRnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G)) (A : Set G) (x : K) : ℝ :=
  rnDensity τ ν (A.indicator 1)
    (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]) x

/-- Definitional expansion of `TopologicalAddGroup.setRnDensity`. -/
theorem setRnDensity_def (τ : G →ₜ+ K) (ν : Mean (Multiplicative G)) (A : Set G) (x : K) :
    setRnDensity τ ν A x = rnDensity τ ν (A.indicator 1)
      (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]) x := (rfl)

theorem measurable_setRnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G)) (A : Set G) :
    Measurable (setRnDensity τ ν A) := measurable_rnDensity τ ν _ _

theorem setRnDensity_mem_Icc (τ : G →ₜ+ K) (ν : Mean (Multiplicative G)) (A : Set G) (x : K) :
    setRnDensity τ ν A x ∈ Set.Icc (0 : ℝ) 1 := rnDensity_mem_Icc τ ν _ _ x

theorem memLp_setRnDensity (τ : G →ₜ+ K) (ν : Mean (Multiplicative G)) (A : Set G) (p : ℝ≥0∞) :
    MemLp (setRnDensity τ ν A) p (TopologicalAddGroup.addHaarProb K) := memLp_rnDensity τ ν _ _ p

/-- Defining integral identity for `TopologicalAddGroup.setRnDensity`. -/
theorem integral_mul_setRnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) (h : C(K, ℝ)) :
    ∫ x, h x * setRnDensity τ ν A x ∂(TopologicalAddGroup.addHaarProb K) =
      ν (UCB.compAddDenseHom τ h * setIndicatorUCB A) := integral_mul_rnDensity hτ hν _ _ h

/-- Total Haar integral of `setRnDensity`: `∫ x, setRnDensity τ ν A x = ν (1_A)`. -/
theorem integral_setRnDensity {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    ∫ x, setRnDensity τ ν A x ∂(TopologicalAddGroup.addHaarProb K) = ν (setIndicatorUCB A) := by
  simpa using integral_mul_setRnDensity hτ hν A 1

/-- Monotonicity of `setRnDensity` under set inclusion. -/
theorem setRnDensity_mono_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) {A B : Set G} (hAB : A ⊆ B) :
    setRnDensity τ ν A ≤ᵐ[TopologicalAddGroup.addHaarProb K] setRnDensity τ ν B :=
  rnDensity_mono_ae hτ hν _ _ fun g ↦ by
    classical by_cases hg : g ∈ A
    · simp [Set.indicator_of_mem hg, Set.indicator_of_mem (hAB hg)]
    · by_cases hB : g ∈ B <;> simp [Set.indicator, hg, hB]

/-- Reflection of `setRnDensity`. -/
theorem setRnDensity_neg_invConj_ae {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    setRnDensity τ ν.invConj (-A) =ᵐ[TopologicalAddGroup.addHaarProb K]
      fun z ↦ setRnDensity τ ν A (-z) := by
  have hind : ((-A).indicator (1 : G → ℝ)) = fun g ↦ A.indicator (1 : G → ℝ) (-g) := by
    ext g; classical simp [Set.indicator, Set.mem_neg]
  have h1 : setRnDensity τ ν.invConj (-A) =
      rnDensity τ ν.invConj (fun g ↦ A.indicator (1 : G → ℝ) (-g))
        (fun g ↦ by classical by_cases hg : -g ∈ A <;> simp [Set.indicator, hg]) := by
    funext x; simp only [setRnDensity_def, hind]
  rw [h1]
  exact rnDensity_neg_invConj_ae hτ hν (A.indicator 1)
    fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]

/-- **Support of `setRnDensity`**: `setRnDensity τ ν A` vanishes a.e. outside `closure (τ '' A)`. -/
theorem setRnDensity_ae_eq_zero_compl_closure {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    ∀ᵐ x ∂(TopologicalAddGroup.addHaarProb K), x ∉ closure (τ '' A) → setRnDensity τ ν A x = 0 := by
  let hfA : ∀ g : G, A.indicator (1 : G → ℝ) g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg]
  let μ : Measure K := rnMeasure τ ν (A.indicator 1) hfA
  let S : Set K := (closure (τ '' A))ᶜ
  have hS_meas : MeasurableSet S := isClosed_closure.isOpen_compl.measurableSet
  have hμS : μ S = 0 := by
    rw [hS_meas.measure_eq_iSup_isCompact (μ := μ)]
    refine le_antisymm (iSup_le fun V ↦ iSup_le fun hVS ↦ iSup_le fun hV ↦ ?_) (by simp)
    have hdisj : Disjoint (closure (τ '' A)) V :=
      Set.disjoint_left.2 fun _ hx hxV ↦ hVS hxV hx
    obtain ⟨h, hhC, hhV, hh01⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      hV.isClosed hdisj
    have hprod0 : UCB.compAddDenseHom τ h * setIndicatorUCB A = 0 := UCB.ext fun x ↦ by
      classical by_cases hx : x.toAdd ∈ A
      · simp [hhC (subset_closure ⟨x.toAdd, hx, rfl⟩)]
      · simp [Set.indicator_of_notMem hx]
    have hint0 : ∫ x, h x ∂μ = 0 := by
      change ∫ x, h x ∂(rnMeasure τ ν (A.indicator 1) hfA) = 0
      rw [integral_rnMeasure, ← setIndicatorUCB_def, hprod0, map_zero]
    have hreal0 : μ.real V = 0 := le_antisymm
      ((measure_real_le_integral_of_eqOn_one hV.isClosed hhV fun x ↦ (hh01 x).1).trans_eq hint0)
      ENNReal.toReal_nonneg
    exact le_of_eq
      (((ENNReal.toReal_eq_zero_iff (μ V)).mp hreal0).resolve_right (measure_ne_top μ V))
  have hsetInt0 : ∫ x in S, setRnDensity τ ν A x ∂(TopologicalAddGroup.addHaarProb K) = 0 := by
    have hcongr : setRnDensity τ ν A =ᵐ[(TopologicalAddGroup.addHaarProb K).restrict S]
        fun x ↦ (μ.rnDeriv (TopologicalAddGroup.addHaarProb K) x).toReal • (1 : ℝ) :=
      (ae_restrict_of_ae (rnDensity_ae_eq_toReal_rnDeriv hτ hν _ hfA)).mono fun _ hx ↦ by
        simpa [setRnDensity_def, μ] using hx
    rw [integral_congr_ae hcongr,
      setIntegral_rnDeriv_smul (rnMeasure_absolutelyContinuous hτ hν _ hfA) hS_meas,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hμS, ENNReal.toReal_zero]
  exact (ae_restrict_iff' hS_meas).mp <|
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (Eventually.of_forall fun x ↦ (setRnDensity_mem_Icc τ ν A x).1))
      ((memLp_setRnDensity τ ν A 2).integrable one_le_two).integrableOn).mp hsetInt0

/-- **Partition sum identity**: if `A : ι → Set G` partitions `G`, then
`∑ i, setRnDensity τ ν (A i) = 1` almost everywhere. -/
theorem sum_setRnDensity_ae_eq_one {ι : Type*} [Fintype ι] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {A : ι → Set G} (hcover : ⋃ i, A i = Set.univ) (hdisj : Pairwise (Disjoint on A)) :
    (fun x ↦ ∑ i, setRnDensity τ ν (A i) x) =ᵐ[TopologicalAddGroup.addHaarProb K] 1 := by
  have hmem : MemLp (fun x ↦ ∑ i, setRnDensity τ ν (A i) x) 2 (TopologicalAddGroup.addHaarProb K) :=
    MemLp.of_bound
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_setRnDensity τ ν (A i)).aestronglyMeasurable) (Fintype.card ι : ℝ) <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (Finset.sum_nonneg fun i _ ↦ (setRnDensity_mem_Icc τ ν (A i) x).1)]
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          (setRnDensity_mem_Icc τ ν (A i) x).2
  refine ae_eq_of_integral_continuous_mul_eq hmem (memLp_const 1) fun h ↦ ?_
  have hsum_ind : ∑ i, setIndicatorUCB (A i) = 1 := UCB.ext fun x ↦ by
    classical
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover.symm ▸ trivial : x.toAdd ∈ ⋃ i, A i)
    have hval : ((∑ i, setIndicatorUCB (A i) : UCB (Multiplicative G)) :
        Multiplicative G →ᵇ ℝ) x = ∑ i, (setIndicatorUCB (A i) : Multiplicative G →ᵇ ℝ) x := by simp
    rw [hval, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hi₀]
    · intro j _ hj; simp [Set.indicator_of_notMem fun hxj ↦ Set.disjoint_left.mp (hdisj hj) hxj hi₀]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  calc ∫ x, h x * ∑ i, setRnDensity τ ν (A i) x ∂(TopologicalAddGroup.addHaarProb K)
      = ∫ x, ∑ i, h x * setRnDensity τ ν (A i) x ∂(TopologicalAddGroup.addHaarProb K) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i, ∫ x, h x * setRnDensity τ ν (A i) x ∂(TopologicalAddGroup.addHaarProb K) :=
        integral_finsetSum _ fun i _ ↦
          integrable_continuous_mul_of_memLp (memLp_setRnDensity τ ν (A i) 2) h
    _ = ∑ i, ν (UCB.compAddDenseHom τ h * setIndicatorUCB (A i)) :=
        Finset.sum_congr rfl fun i _ ↦ integral_mul_setRnDensity hτ hν (A i) h
    _ = ν (UCB.compAddDenseHom τ h * ∑ i, setIndicatorUCB (A i)) := by
        rw [← map_sum, ← Finset.mul_sum]
    _ = ∫ x, h x * (1 : K → ℝ) x ∂(TopologicalAddGroup.addHaarProb K) := by
        rw [hsum_ind, mul_one]; simpa using apply_compAddDenseHom_topHaar hν hτ h

/-- **Finite cover lower bound**: for any finite cover `⋃ i, A i = univ`, `1 ≤ ∑ i, ρ_{A i}` a.e. -/
theorem one_le_sum_setRnDensity_ae {ι : Type*} [Fintype ι] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    {A : ι → Set G} (hcover : ⋃ i, A i = Set.univ) :
    (1 : K → ℝ) ≤ᵐ[TopologicalAddGroup.addHaarProb K] fun x ↦ ∑ i, setRnDensity τ ν (A i) x := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Set G :=
    fun k ↦ A (e.symm k) \ ⋃ (j : Fin (Fintype.card ι)) (_ : j < k), A (e.symm j)
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.2 fun x hxi hxj ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact Set.disjoint_right.2 fun x hxj hxi ↦ hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hB_cover : ⋃ k, B k = Set.univ := by
    classical
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hex : ∃ n : ℕ, ∃ hn : n < Fintype.card ι, x ∈ A (e.symm ⟨n, hn⟩) := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ trivial : x ∈ ⋃ i, A i)
      exact ⟨(e i).val, (e i).isLt, by simpa using hi⟩
    obtain ⟨hn, hxn⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hn⟩, hxn, fun hmem ↦ ?_⟩
    obtain ⟨j, hjlt, hxj⟩ := Set.mem_iUnion₂.mp hmem; exact Nat.find_min hex hjlt ⟨j.isLt, hxj⟩
  filter_upwards [sum_setRnDensity_ae_eq_one hτ hν hB_cover hB_disj,
    ae_all_iff.mpr fun k ↦ setRnDensity_mono_ae hτ hν (Set.sdiff_subset : B k ⊆ A (e.symm k))]
    with x hpx hmx
  rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]
  exact hpx.symm.le.trans (Finset.sum_le_sum fun k _ ↦ hmx k)
end RadonNikodym

/-! ### 4. Pushforward means, surjective density equivariance, and endomorphism domination -/

section PushforwardAndSurjective
variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]

/-- Pushforward of a mean `ν` on `Multiplicative G` along `φ : G →+ H`. -/
def pushforwardAddMean (φ : G →+ H) (ν : Mean (Multiplicative G)) : Mean (Multiplicative H) :=
  ν.mapOfDiscrete fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd)

/-- Definitional expansion of `TopologicalAddGroup.pushforwardAddMean`. -/
theorem pushforwardAddMean_def (φ : G →+ H) (ν : Mean (Multiplicative G)) :
    pushforwardAddMean φ ν =
      ν.mapOfDiscrete fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd) := (rfl)

@[simp] theorem pushforwardAddMean_apply (φ : G →+ H) (ν : Mean (Multiplicative G))
    (f : UCB (Multiplicative H)) :
    pushforwardAddMean φ ν f = ν (UCB.compRightAlgHomOfDiscrete
      (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd)) f) :=
  Mean.mapOfDiscrete_apply _ ν f
end PushforwardAndSurjective
end TopologicalAddGroup

namespace TauCeti.Mean
section PushforwardInvariant
variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]

/-- The pushforward of a left-invariant mean along a surjection `φ : G →+ H` is left-invariant. -/
theorem IsLeftInvariant.pushforwardAddMean {φ : G →+ H} (hφ : Surjective φ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) :
    (TopologicalAddGroup.pushforwardAddMean φ ν).IsLeftInvariant := by
  refine isLeftInvariant_iff.2 fun y f ↦ ?_
  obtain ⟨g, hg⟩ := hφ y.toAdd
  have htrans : UCB.compRightAlgHomOfDiscrete
      (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd)) (UCB.leftTranslation y f) =
      UCB.leftTranslation (Multiplicative.ofAdd g) (UCB.compRightAlgHomOfDiscrete
        (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd)) f) :=
    UCB.ext fun x ↦ by
      simp only [UCB.compRightAlgHomOfDiscrete_apply, UCB.leftTranslation_apply]
      congr 1; apply Multiplicative.toAdd.injective; simp [← hg]
  rw [TopologicalAddGroup.pushforwardAddMean_apply, TopologicalAddGroup.pushforwardAddMean_apply,
    htrans, hν.apply_leftTranslation]
end PushforwardInvariant
end TauCeti.Mean

namespace TopologicalAddGroup
open TauCeti
section PushforwardAndSurjective
variable {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup H] [TopologicalSpace H] [DiscreteTopology H]

private lemma exists_ker_char_ne_one_of_not_factor_compact {K₁ K₂ : Type*}
    [AddCommGroup K₁] [TopologicalSpace K₁] [CompactSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂] [T2Space K₂]
    {φT : K₁ →ₜ+ K₂} (hφT : Surjective φT) {χ : PontryaginDual (Multiplicative K₁)}
    (hnot : ¬ ∃ χ' : PontryaginDual (Multiplicative K₂),
      ∀ x : K₁, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd (φT x))) :
    ∃ k : K₁, φT k = 0 ∧ χ (Multiplicative.ofAdd k) ≠ 1 := by
  by_contra hker; push Not at hker
  let f : K₂ → Circle := fun y ↦ χ (Multiplicative.ofAdd (Function.surjInv hφT y))
  have hf_comp : ∀ x : K₁, f (φT x) = χ (Multiplicative.ofAdd x) := fun x ↦ by
    have h1 := hker (Function.surjInv hφT (φT x) - x)
      (by rw [map_sub, Function.surjInv_eq hφT, sub_self])
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
  have hf_cont : Continuous f := by
    rw [(φT.continuous.isClosedMap.isQuotientMap φT.continuous hφT).continuous_iff]
    change Continuous (f ∘ (φT : K₁ → K₂))
    rw [show f ∘ (φT : K₁ → K₂) = fun x ↦ χ (Multiplicative.ofAdd x) from funext hf_comp]
    exact χ.continuous.comp continuous_ofAdd
  exact hnot ⟨{ toFun := fun y ↦ f y.toAdd
                map_one' := by
                  have h0 : φT 0 = 0 := map_zero φT
                  have h1 : f 0 = χ (Multiplicative.ofAdd 0) := by rw [← h0, hf_comp 0]
                  change f 0 = 1; rw [h1]; exact map_one χ
                map_mul' := fun y₁ y₂ ↦ by
                  obtain ⟨x₁, hx₁⟩ := hφT y₁.toAdd; obtain ⟨x₂, hx₂⟩ := hφT y₂.toAdd
                  have hadd : φT (x₁ + x₂) = (y₁ * y₂).toAdd := by rw [map_add, hx₁, hx₂]; rfl
                  rw [← hadd, hf_comp, ofAdd_add, map_mul, ← hf_comp x₁, ← hf_comp x₂, hx₁, hx₂]
                continuous_toFun := hf_cont.comp continuous_toAdd },
    fun x ↦ (hf_comp x).symm⟩

private lemma haarFourierCoeff_comp_eq_zero_of_ker {K₁ K₂ : Type*}
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂] [T2Space K₂]
    {φT : K₁ →ₜ+ K₂} (hφT : Surjective φT) (ρ₂ : K₂ → ℝ)
    {χ : PontryaginDual (Multiplicative K₁)}
    (hnot : ¬ ∃ χ' : PontryaginDual (Multiplicative K₂),
      ∀ x : K₁, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd (φT x))) :
    TopologicalAddGroup.haarFourierCoeff (fun x ↦ (ρ₂ (φT x) : ℂ)) χ = 0 := by
  obtain ⟨k, hk0, hχk⟩ := exists_ker_char_ne_one_of_not_factor_compact hφT hnot
  have hrot : TopologicalAddGroup.haarFourierCoeff (fun x ↦ (ρ₂ (φT x) : ℂ)) χ =
      TopologicalAddGroup.haarFourierCoeff (fun x ↦ (ρ₂ (φT x) : ℂ)) χ *
        star (χ (Multiplicative.ofAdd k) : ℂ) := by
    rw [TopologicalAddGroup.haarFourierCoeff_def, ← integral_mul_const]
    calc ∫ x, (ρ₂ (φT x) : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)
          ∂(TopologicalAddGroup.addHaarProb K₁)
        = ∫ x, (ρ₂ (φT (x + k)) : ℂ) * star (χ (Multiplicative.ofAdd (x + k)) : ℂ)
            ∂(TopologicalAddGroup.addHaarProb K₁) :=
          (TopologicalAddGroup.integral_addHaarProb_add_right k _).symm
      _ = ∫ x, (ρ₂ (φT x) : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) *
            star (χ (Multiplicative.ofAdd k) : ℂ) ∂(TopologicalAddGroup.addHaarProb K₁) :=
          integral_congr_ae <| Eventually.of_forall fun x ↦ by
            dsimp only; rw [map_add, hk0, add_zero, ofAdd_add, map_mul, Circle.coe_mul, star_mul]
            ring
  have hne : (star (χ (Multiplicative.ofAdd k) : ℂ)) ≠ 1 := fun h1 ↦
    hχk <| Circle.coe_injective <| by simpa using congrArg star h1
  exact (mul_eq_zero.mp (show _ * (1 - star (χ (Multiplicative.ofAdd k) : ℂ)) = 0 by
    linear_combination hrot)).resolve_right (sub_ne_zero.mpr hne.symm)

private lemma haarFourierCoeff_rnDensity_comp_eq_zero_of_not_factor {K₁ K₂ : Type*}
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂]
    {φ : G →+ H} (hφ : Surjective φ) {τ₁ : G →ₜ+ K₁} (hτ₁ : DenseRange τ₁)
    {τ₂ : H →ₜ+ K₂} {φT : K₁ →ₜ+ K₂} (hcomm : ∀ g : G, φT (τ₁ g) = τ₂ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K₁)) (ψ : PontryaginDual (Multiplicative H)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ₁ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K₂),
          ∀ h : H, ψ (Multiplicative.ofAdd h) = χ' (Multiplicative.ofAdd (τ₂ h)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) {χ : PontryaginDual (Multiplicative K₁)}
    (hnot : ¬ ∃ χ' : PontryaginDual (Multiplicative K₂),
      ∀ x : K₁, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd (φT x))) :
    TopologicalAddGroup.haarFourierCoeff
      (fun x ↦ (rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g)) x : ℂ)) χ = 0 := by
  have hker : ∃ g : G, φ g = 0 ∧ χ (Multiplicative.ofAdd (τ₁ g)) ≠ 1 := by
    by_contra hall; push Not at hall
    let ψfun : H → Circle := fun h ↦ χ (Multiplicative.ofAdd (τ₁ (Function.surjInv hφ h)))
    have hψ_comp : ∀ g : G, ψfun (φ g) = χ (Multiplicative.ofAdd (τ₁ g)) := fun g ↦ by
      have h1 := hall (Function.surjInv hφ (φ g) - g)
        (by rw [map_sub, Function.surjInv_eq hφ, sub_self])
      rw [map_sub, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    let ψ : PontryaginDual (Multiplicative H) :=
      { toFun := fun y ↦ ψfun y.toAdd
        map_one' := by
          have h0 : φ 0 = 0 := map_zero φ
          have h1 : ψfun 0 = χ (Multiplicative.ofAdd (τ₁ 0)) := by rw [← h0, hψ_comp 0]
          change ψfun 0 = 1; rw [h1, map_zero]; exact map_one χ
        map_mul' := fun y₁ y₂ ↦ by
          obtain ⟨g₁, hg₁⟩ := hφ y₁.toAdd; obtain ⟨g₂, hg₂⟩ := hφ y₂.toAdd
          have hadd : φ (g₁ + g₂) = (y₁ * y₂).toAdd := by rw [map_add, hg₁, hg₂]; rfl
          rw [← hadd, hψ_comp, map_add, ofAdd_add, map_mul, ← hψ_comp g₁, ← hψ_comp g₂, hg₁, hg₂]
        continuous_toFun := continuous_of_discreteTopology }
    obtain ⟨χ', hχ'⟩ := hchar χ ψ fun g ↦ (hψ_comp g).symm
    have heq_f : (fun z : K₁ ↦ χ (Multiplicative.ofAdd z)) =
        fun z : K₁ ↦ χ' (Multiplicative.ofAdd (φT z)) :=
      hτ₁.equalizer (χ.continuous.comp continuous_ofAdd)
        (χ'.continuous.comp (continuous_ofAdd.comp φT.continuous)) <| funext fun g ↦ by
          change χ (Multiplicative.ofAdd (τ₁ g)) = χ' (Multiplicative.ofAdd (φT (τ₁ g)))
          rw [hcomm g, ← hχ' (φ g)]; exact (hψ_comp g).symm
    exact hnot ⟨χ', fun x ↦ congrFun heq_f x⟩
  obtain ⟨g, hg0, hχg⟩ := hker
  rw [haarFourierCoeff_rnDensity hτ₁ hν _ _ χ]
  let F := ComplexUCB.compAddDenseHom τ₁ (conjCharCMap χ) *
    ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun x ↦ hf (φ x))
  have hL : ComplexUCB.leftTranslation (Multiplicative.ofAdd g) F =
      (χ (Multiplicative.ofAdd (τ₁ g)) : ℂ) • F := ComplexUCB.ext fun x ↦ by
    have hneg : ((Multiplicative.ofAdd g)⁻¹ * x).toAdd = x.toAdd - g := by
      simp [sub_eq_add_neg, add_comm]
    have hsub : φ (x.toAdd - g) = φ x.toAdd := by rw [map_sub, hg0, sub_zero]
    have hcm : star (χ (Multiplicative.ofAdd (τ₁ (x.toAdd - g))) : ℂ) =
        (χ (Multiplicative.ofAdd (τ₁ g)) : ℂ) *
          star (χ (Multiplicative.ofAdd (τ₁ x.toAdd)) : ℂ) := by
      rw [map_sub, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv,
        Circle.coe_mul, Circle.coe_inv_eq_conj, ← RCLike.star_def, star_mul, star_star, mul_comm]
    rw [ComplexUCB.leftTranslation_apply]
    simp only [F, Subalgebra.coe_mul, Subalgebra.coe_smul, FunLike.coe_mul, FunLike.coe_smul,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ComplexUCB.compAddDenseHom_apply,
      ComplexUCB.ofReal_apply, UCB.ofAddUnit_apply, Function.comp_apply, hneg, hsub,
      conjCharCMap_apply, hcm, mul_assoc]
  have hinv : ν.toComplexMean F = (χ (Multiplicative.ofAdd (τ₁ g)) : ℂ) * ν.toComplexMean F := by
    have := (Mean.isLeftInvariant_toComplexMean_iff.2 hν).apply_leftTranslation
      (Multiplicative.ofAdd g) F
    rw [hL, map_smul, smul_eq_mul] at this; exact this.symm
  have hne : (χ (Multiplicative.ofAdd (τ₁ g)) : ℂ) ≠ 1 := fun h1 ↦ hχg (Circle.coe_injective h1)
  exact (mul_eq_zero.mp (show ν.toComplexMean F * (1 - (χ (Multiplicative.ofAdd (τ₁ g)) : ℂ)) = 0
    by linear_combination hinv)).resolve_right (sub_ne_zero.mpr hne.symm)

/-- **Surjective Radon–Nikodym equivariance**: under compatible dense embeddings `τ₁ : G →ₜ+ K₁`,
`τ₂ : H →ₜ+ K₂`, surjections `φ : G →+ H`, `φT : K₁ →ₜ+ K₂` with `φT ∘ τ₁ = τ₂ ∘ φ`, and
character closure, `rnDensity τ₁ ν (f ∘ φ) =ᵐ (rnDensity τ₂ (φ_* ν) f) ∘ φT`. -/
theorem rnDensity_comp_ae_eq_comp {K₁ K₂ : Type*}
    [AddCommGroup K₁] [TopologicalSpace K₁] [IsTopologicalAddGroup K₁] [CompactSpace K₁]
    [T2Space K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [AddCommGroup K₂] [TopologicalSpace K₂] [IsTopologicalAddGroup K₂] [CompactSpace K₂]
    [T2Space K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    {φ : G →+ H} (hφ : Surjective φ) {τ₁ : G →ₜ+ K₁} (hτ₁ : DenseRange τ₁)
    {τ₂ : H →ₜ+ K₂} (hτ₂ : DenseRange τ₂) {φT : K₁ →ₜ+ K₂} (hφT : Surjective φT)
    (hcomm : ∀ g : G, φT (τ₁ g) = τ₂ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K₁)) (ψ : PontryaginDual (Multiplicative H)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ₁ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K₂),
          ∀ h : H, ψ (Multiplicative.ofAdd h) = χ' (Multiplicative.ofAdd (τ₂ h)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant)
    (f : H → ℝ) (hf : ∀ h : H, f h ∈ Set.Icc (0 : ℝ) 1) :
    rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g)) =ᵐ[TopologicalAddGroup.addHaarProb K₁]
      fun x ↦ rnDensity τ₂ (pushforwardAddMean φ ν) f hf (φT x) := by
  let ρ₁ := rnDensity τ₁ ν (f ∘ φ) (fun g ↦ hf (φ g))
  let ρ₂ := rnDensity τ₂ (pushforwardAddMean φ ν) f hf
  have hν_push : (pushforwardAddMean φ ν).IsLeftInvariant := hν.pushforwardAddMean hφ
  have hmem₂ : MemLp (fun x ↦ (ρ₂ (φT x) : ℂ)) 2 (TopologicalAddGroup.addHaarProb K₁) :=
    MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp
      ((measurable_rnDensity τ₂ _ f hf).comp φT.continuous.measurable)).aestronglyMeasurable) 1 <|
      Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (rnDensity_mem_Icc τ₂ _ f hf (φT x)).1]
        exact (rnDensity_mem_Icc τ₂ _ f hf (φT x)).2
  have hce : (fun x ↦ (ρ₁ x : ℂ)) =ᵐ[TopologicalAddGroup.addHaarProb K₁]
      fun x ↦ (ρ₂ (φT x) : ℂ) := by
    refine ae_eq_of_haarFourierCoeff_eq
      (Complex.ofRealCLM.comp_memLp' (memLp_rnDensity τ₁ ν _ _ 2)) hmem₂ fun χ ↦ ?_
    by_cases hfac : ∃ χ' : PontryaginDual (Multiplicative K₂),
        ∀ x : K₁, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd (φT x))
    · obtain ⟨χ', hχ'⟩ := hfac
      have hlhs : TopologicalAddGroup.haarFourierCoeff (fun x ↦ (ρ₁ x : ℂ)) χ =
          TopologicalAddGroup.haarFourierCoeff (fun y ↦ (ρ₂ y : ℂ)) χ' := by
        rw [haarFourierCoeff_rnDensity hτ₁ hν _ _ χ,
          haarFourierCoeff_rnDensity hτ₂ hν_push f hf χ', Mean.toComplexMean_apply,
          Mean.toComplexMean_apply, pushforwardAddMean_apply, pushforwardAddMean_apply]
        have hre : ComplexUCB.re (ComplexUCB.compAddDenseHom τ₁ (conjCharCMap χ) *
            ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g))) =
            UCB.compRightAlgHomOfDiscrete
              (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd))
              (ComplexUCB.re (ComplexUCB.compAddDenseHom τ₂ (conjCharCMap χ') *
                ComplexUCB.ofReal (UCB.ofAddUnit f hf))) :=
          UCB.ext fun x ↦ by simp [hχ' (τ₁ x.toAdd), hcomm x.toAdd]
        have him : ComplexUCB.im (ComplexUCB.compAddDenseHom τ₁ (conjCharCMap χ) *
            ComplexUCB.ofReal (UCB.ofAddUnit (f ∘ φ) fun g ↦ hf (φ g))) =
            UCB.compRightAlgHomOfDiscrete
              (fun x : Multiplicative G ↦ Multiplicative.ofAdd (φ x.toAdd))
              (ComplexUCB.im (ComplexUCB.compAddDenseHom τ₂ (conjCharCMap χ') *
                ComplexUCB.ofReal (UCB.ofAddUnit f hf))) :=
          UCB.ext fun x ↦ by simp [hχ' (τ₁ x.toAdd), hcomm x.toAdd]
        rw [hre, him]
      have hrhs : TopologicalAddGroup.haarFourierCoeff (fun x ↦ (ρ₂ (φT x) : ℂ)) χ =
          TopologicalAddGroup.haarFourierCoeff (fun y ↦ (ρ₂ y : ℂ)) χ' := by
        let g₂ : K₂ → ℂ := fun y ↦ (ρ₂ y : ℂ) * star (χ' (Multiplicative.ofAdd y) : ℂ)
        have hg₂m : Measurable g₂ :=
          (Complex.continuous_ofReal.measurable.comp (measurable_rnDensity τ₂ _ f hf)).mul
            (conjCharCMap χ').continuous.measurable
        have himap : ∫ y, g₂ y ∂(TopologicalAddGroup.addHaarProb K₂) =
            ∫ x, g₂ (φT x) ∂(TopologicalAddGroup.addHaarProb K₁) := by
          rw [← TopologicalAddGroup.map_addHaarProb_eq φT hφT]
          exact integral_map (φ := (φT : K₁ → K₂)) (map_continuous φT).aemeasurable
            hg₂m.aestronglyMeasurable
        rw [TopologicalAddGroup.haarFourierCoeff_def, TopologicalAddGroup.haarFourierCoeff_def]
        exact (integral_congr_ae <| Eventually.of_forall fun x ↦ by simp [g₂, hχ' x]).trans
          himap.symm
      rw [hlhs, hrhs]
    · rw [haarFourierCoeff_rnDensity_comp_eq_zero_of_not_factor hφ hτ₁ hcomm hchar hν f hf hfac,
        haarFourierCoeff_comp_eq_zero_of_ker hφT ρ₂ hfac]
  filter_upwards [hce] with x hx; exact Complex.ofReal_injective hx

private lemma exists_pontryaginDual_extend_of_injective {A B : Type*}
    [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    {ι : A →+ B} (hι : Injective ι) (ψ : PontryaginDual (Multiplicative A)) :
    ∃ ψ' : PontryaginDual (Multiplicative B),
      ∀ a : A, ψ' (Multiplicative.ofAdd (ι a)) = ψ (Multiplicative.ofAdd a) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_add : ∀ u v : UnitAddCircle, e (u + v) = e u * e v := fun u v ↦ by
    simpa [e, AddCircle.homeomorphCircle_apply] using AddCircle.toCircle_add u v
  let α : A →+ UnitAddCircle :=
    { toFun := fun a ↦ e.symm (ψ (Multiplicative.ofAdd a))
      map_zero' := e.injective <| by
        rw [e.apply_symm_apply]; simp [e, AddCircle.homeomorphCircle_apply]
      map_add' := fun a b ↦ e.injective <| by
        rw [he_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, ofAdd_add,
          map_mul] }
  obtain ⟨β, hβ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hι α
  refine ⟨{ toFun := fun x ↦ e (β x.toAdd)
            map_one' := by simp [e, AddCircle.homeomorphCircle_apply]
            map_mul' := fun x y ↦ by
              change e (β (x.toAdd + y.toAdd)) = e (β x.toAdd) * e (β y.toAdd)
              rw [map_add, he_add]
            continuous_toFun := continuous_of_discreteTopology }, fun a ↦ ?_⟩
  have hba : β (ι a) = α a := DFunLike.congr_fun hβ a
  change e (β (ι a)) = ψ (Multiplicative.ofAdd a)
  rw [hba]; exact e.apply_symm_apply _

/-- Range of `φT : K →ₜ+ K'` from compact `K` into Hausdorff `K'` as a `ClosedAddSubgroup K'`. -/
def rangeClosedAddSubgroup {K K' : Type*}
    [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup K'] [TopologicalSpace K'] [T2Space K']
    (φT : K →ₜ+ K') : ClosedAddSubgroup K' :=
  ⟨φT.toAddMonoidHom.range, (isCompact_range φT.continuous).isClosed⟩

@[simp] theorem mem_rangeClosedAddSubgroup_iff {K K' : Type*}
    [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
    [AddCommGroup K'] [TopologicalSpace K'] [T2Space K']
    (φT : K →ₜ+ K') (y : K') : y ∈ rangeClosedAddSubgroup φT ↔ ∃ x : K, φT x = y := Iff.rfl

/-- Restricted dense-range homomorphism `φ.range →ₜ+ rangeClosedAddSubgroup φT`. -/
def restrictRangeDenseHom {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (τ : G →ₜ+ K) (φ : G →+ G) (φT : K →ₜ+ K) (hcomm : ∀ g : G, φT (τ g) = τ (φ g)) :
    φ.range →ₜ+ rangeClosedAddSubgroup φT where
  toFun y := ⟨τ y.val, (mem_rangeClosedAddSubgroup_iff φT (τ y.val)).mpr <| by
    obtain ⟨g, hg⟩ := y.property; exact ⟨τ g, by rw [hcomm, hg]⟩⟩
  map_zero' := Subtype.ext (map_zero τ)
  map_add' _ _ := Subtype.ext (map_add τ _ _)
  continuous_toFun := continuous_of_discreteTopology

@[simp] theorem restrictRangeDenseHom_apply {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (τ : G →ₜ+ K) (φ : G →+ G) (φT : K →ₜ+ K) (hcomm : ∀ g : G, φT (τ g) = τ (φ g))
    (y : φ.range) :
    ((restrictRangeDenseHom τ φ φT hcomm y : rangeClosedAddSubgroup φT) : K) = τ y.val := (rfl)

/-- A closed additive subgroup of a topological additive group is a topological additive group. -/
scoped instance instIsTopologicalAddGroupClosedAddSubgroup {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (L : ClosedAddSubgroup K) : IsTopologicalAddGroup L :=
  IsInducing.subtypeVal.isTopologicalAddGroup L.toAddSubgroup.subtype

open scoped TopologicalAddGroup

/-- **Endomorphism Radon–Nikodym domination**. -/
theorem setRnDensity_le_pushforward_comp_ae {K : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {φ : G →+ G} {φT : K →ₜ+ K} (hcomm : ∀ g : G, φT (τ g) = τ (φ g))
    (hchar : ∀ (χ : PontryaginDual (Multiplicative K)) (ψ : PontryaginDual (Multiplicative G)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ g)) = ψ (Multiplicative.ofAdd (φ g))) →
        ∃ χ' : PontryaginDual (Multiplicative K),
          ∀ g : G, ψ (Multiplicative.ofAdd g) = χ' (Multiplicative.ofAdd (τ g)))
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    setRnDensity τ ν A ≤ᵐ[TopologicalAddGroup.addHaarProb K]
      fun x ↦ setRnDensity (restrictRangeDenseHom τ φ φT hcomm)
        (pushforwardAddMean φ.rangeRestrict ν) (Subtype.val ⁻¹' (φ '' A))
        ⟨φT x, (mem_rangeClosedAddSubgroup_iff φT (φT x)).mpr ⟨x, rfl⟩⟩ := by
  let K₂ := rangeClosedAddSubgroup φT
  let φT_surj : K →ₜ+ K₂ :=
    ⟨⟨⟨fun x ↦ ⟨φT x, (mem_rangeClosedAddSubgroup_iff φT (φT x)).mpr ⟨x, rfl⟩⟩,
      Subtype.ext (map_zero φT)⟩, fun _ _ ↦ Subtype.ext (map_add φT _ _)⟩,
      φT.continuous.subtype_mk _⟩
  have hφT_surj : Surjective φT_surj := by
    rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := (mem_rangeClosedAddSubgroup_iff φT y).mp hy
    exact ⟨x, Subtype.ext rfl⟩
  have hcomm₂ : ∀ g : G, φT_surj (τ g) = restrictRangeDenseHom τ φ φT hcomm (φ.rangeRestrict g) :=
    fun g ↦ Subtype.ext (hcomm g)
  have hτ₂ : DenseRange (restrictRangeDenseHom τ φ φT hcomm) :=
    (hφT_surj.denseRange.comp hτ φT_surj.continuous).mono <| by
      rintro _ ⟨g, rfl⟩; exact ⟨φ.rangeRestrict g, (hcomm₂ g).symm⟩
  have hchar₂ : ∀ (χ : PontryaginDual (Multiplicative K))
      (ψ : PontryaginDual (Multiplicative φ.range)),
      (∀ g : G, χ (Multiplicative.ofAdd (τ g)) = ψ (Multiplicative.ofAdd (φ.rangeRestrict g))) →
        ∃ χ' : PontryaginDual (Multiplicative K₂),
          ∀ y : φ.range, ψ (Multiplicative.ofAdd y) =
            χ' (Multiplicative.ofAdd (restrictRangeDenseHom τ φ φT hcomm y)) := by
    intro χ ψ hχψ
    obtain ⟨ψ₀, hψ₀⟩ := exists_pontryaginDual_extend_of_injective φ.range.subtype_injective ψ
    obtain ⟨χ₀, hχ₀⟩ := hchar χ ψ₀ fun g ↦ by rw [hχψ g, ← hψ₀ (φ.rangeRestrict g)]; rfl
    refine ⟨TopologicalAddGroup.compChar K₂.toAddSubgroup.subtype continuous_subtypeVal χ₀,
      fun y ↦ ?_⟩
    have hy : ψ₀ (Multiplicative.ofAdd y.val) = ψ (Multiplicative.ofAdd y) := hψ₀ y
    rw [← hy, hχ₀ y.val]; rfl
  let B : Set φ.range := Subtype.val ⁻¹' (φ '' A)
  have hB_Icc : ∀ y : φ.range, B.indicator (1 : φ.range → ℝ) y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    classical by_cases hy : y ∈ B <;> simp [Set.indicator, hy]
  have hA_le : ∀ g : G,
      A.indicator (1 : G → ℝ) g ≤ (B.indicator (1 : φ.range → ℝ) ∘ φ.rangeRestrict) g := by
    intro g; classical by_cases hg : g ∈ A
    · have hm : φ.rangeRestrict g ∈ B := ⟨g, hg, rfl⟩
      simp [Set.indicator_of_mem hg, Set.indicator_of_mem hm]
    · by_cases hmem : φ.rangeRestrict g ∈ B <;> simp [Set.indicator, hg, hmem]
  filter_upwards [rnDensity_mono_ae hτ hν
      (fun g ↦ by classical by_cases hg : g ∈ A <;> simp [Set.indicator, hg])
      (fun g ↦ hB_Icc (φ.rangeRestrict g)) hA_le,
    rnDensity_comp_ae_eq_comp φ.rangeRestrict_surjective hτ hτ₂ hφT_surj hcomm₂ hchar₂
      hν (B.indicator 1) hB_Icc] with x hmx hex
  exact hmx.trans_eq hex

/-- **Bohr-compactification endomorphism domination**. -/
theorem setRnDensity_le_pushforward_comp_ae_bohr (φ : G →+ G)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    setRnDensity (AddBohrCompactification.of G) ν A ≤ᵐ[
        TopologicalAddGroup.addHaarProb (AddBohrCompactification G)]
      fun x ↦ setRnDensity
        (restrictRangeDenseHom (AddBohrCompactification.of G) φ
          (AddBohrCompactification.mapDiscrete φ) (AddBohrCompactification.mapDiscrete_of φ))
        (pushforwardAddMean φ.rangeRestrict ν) (Subtype.val ⁻¹' (φ '' A))
        ⟨AddBohrCompactification.mapDiscrete φ x,
          (mem_rangeClosedAddSubgroup_iff _ _).mpr ⟨x, rfl⟩⟩ :=
  setRnDensity_le_pushforward_comp_ae (AddBohrCompactification.denseRange_of G)
    (AddBohrCompactification.mapDiscrete_of φ)
    (fun _ ψ _ ↦ ⟨(AddBohrCompactification.charEquiv G).symm ψ, fun g ↦ by
      have h1 := congrArg (fun ξ : PontryaginDual (Multiplicative G) ↦ ξ (Multiplicative.ofAdd g))
        ((AddBohrCompactification.charEquiv G).apply_symm_apply ψ)
      exact h1.symm.trans (AddBohrCompactification.charEquiv_apply _ _)⟩)
    hν A
end PushforwardAndSurjective

end TopologicalAddGroup
