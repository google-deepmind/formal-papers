module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import TauCeti.MeasureTheory.Measure.Vague

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Vague Topology on Locally Finite Measures and Kallenberg's Laplace Convergence Theorem

This module constructs the canonical topological and measurable space of locally finite measures
`MeasureTheory.LocallyFiniteMeasure X` equipped with the vague topology (induced by integration
against compactly supported continuous real test functions `C_c(X, ℝ)`), establishes its
metrizability, second countability, Borel–Giry σ-algebra identity, and vague compactness on
locally compact second-countable Hausdorff (LCSC) Borel spaces, and proves Kallenberg's Laplace
functional convergence theorem together with a dense-test approximation criterion.

## Main declarations

* `MeasureTheory.LocallyFiniteMeasure`, `MeasureTheory.LocallyFiniteMeasure.toMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.dirac`: bundled locally finite measures with algebraic
  operations (`0`, `+`, `ℝ≥0`-scaling, finite sums) and Dirac point masses.
* `MeasureTheory.LocallyFiniteMeasure.instTopologicalSpace`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto`,
  `MeasureTheory.LocallyFiniteMeasure.continuous_integral`,
  `MeasureTheory.LocallyFiniteMeasure.continuous_exp_neg_integral`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_measure_of_null_frontier`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier`: vague topology,
  continuity of linear and Laplace test functionals, and continuity-set Portmanteau evaluation.
* `MeasureTheory.LocallyFiniteMeasure.tendsto_dirac_zero_of_tendsto_cocompact`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_dirac_inv_Ioi_zero`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_dirac_neg_nat_zero`,
  `MeasureTheory.LocallyFiniteMeasure.not_exists_tendsto_probabilityMeasure_dirac_neg_nat`:
  cocompact escape-to-zero and positive/negative separation witnesses contrasting vague and weak
  convergence.
* `MeasureTheory.LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod`,
  `MeasureTheory.LocallyFiniteMeasure.instT2Space`,
  `MeasureTheory.LocallyFiniteMeasure.instSecondCountableTopology`,
  `MeasureTheory.LocallyFiniteMeasure.instMetrizableSpace`,
  `MeasureTheory.LocallyFiniteMeasure.instMeasurableSpace`,
  `MeasureTheory.LocallyFiniteMeasure.instBorelSpace`,
  `MeasureTheory.LocallyFiniteMeasure.borel_eq_comap_toMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.measurable_toMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.measurable_iff_toMeasure`:
  embedding of `LocallyFiniteMeasure X` into `(ℕ × ℕ) → ℝ` on LCSC Hausdorff Borel spaces and
  identification of the vague Borel σ-algebra with the Giry subspace σ-algebra.
* `MeasureTheory.LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le`,
  `MeasureTheory.LocallyFiniteMeasure.isCompact_setOf_forall_integral_le`,
  `MeasureTheory.LocallyFiniteMeasure.isCompact_setOf_forall_measure_interior_le`:
  vague compactness of exhaustion-bounded closures, continuous-test-bounded sets, and
  open-exhaustion-bounded sets.
* `ProbabilityTheory.probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported`,
  `ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported`,
  `ProbabilityTheory.tendsto_laplace_of_dense_of_bdd_expected_compact`,
  `ProbabilityTheory.tendsto_probabilityMeasure_map_of_dense_laplace_of_bdd_expected_compact`:
  Laplace uniqueness on nonnegative `C_c(X, ℝ)`, Kallenberg's vague convergence theorem via
  Laplace functionals, and the dense-test approximation criterion.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Bundled locally finite measures and algebraic operations -/

section Bundled

/-- The type of locally finite measures on a topological measurable space `X`, bundled as the
subtype of measures satisfying `IsLocallyFiniteMeasure`. -/
def LocallyFiniteMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Type _ :=
  { μ : Measure X // IsLocallyFiniteMeasure μ }

namespace LocallyFiniteMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Coercion from `LocallyFiniteMeasure X` to `Measure X`. -/
@[coe]
def toMeasure (μ : LocallyFiniteMeasure X) : Measure X := μ.val

/-- Every locally finite measure coerces to its underlying `Measure X`. -/
instance instCoeOut : CoeOut (LocallyFiniteMeasure X) (Measure X) := ⟨toMeasure⟩

/-- The underlying measure of a `LocallyFiniteMeasure X` is locally finite. -/
instance instIsLocallyFiniteMeasure (μ : LocallyFiniteMeasure X) :
    IsLocallyFiniteMeasure (μ : Measure X) := μ.prop

/-- Definitional unfolding of `LocallyFiniteMeasure.toMeasure`. -/
theorem toMeasure_def (μ : LocallyFiniteMeasure X) : μ.toMeasure = μ.val := rfl

@[simp, grind =]
theorem val_eq_toMeasure (μ : LocallyFiniteMeasure X) : μ.val = (μ : Measure X) := rfl

@[simp, norm_cast]
theorem toMeasure_mk (μ : Measure X) (h : IsLocallyFiniteMeasure μ) :
    ((⟨μ, h⟩ : LocallyFiniteMeasure X) : Measure X) = μ := rfl

/-- The coercion `LocallyFiniteMeasure X → Measure X` is injective. -/
theorem toMeasure_injective : Injective ((↑) : LocallyFiniteMeasure X → Measure X) :=
  Subtype.coe_injective

/-- Extensionality for `LocallyFiniteMeasure X` via equality on measurable sets. -/
@[ext]
theorem ext {μ ν : LocallyFiniteMeasure X}
    (h : ∀ s : Set X, MeasurableSet s → (μ : Measure X) s = (ν : Measure X) s) : μ = ν :=
  toMeasure_injective (Measure.ext h)

/-- The zero locally finite measure. -/
instance instZero : Zero (LocallyFiniteMeasure X) := ⟨⟨0, inferInstance⟩⟩

/-- Default inhabitant of `LocallyFiniteMeasure X` is `0`. -/
instance instInhabited : Inhabited (LocallyFiniteMeasure X) := ⟨0⟩

/-- Addition of locally finite measures. -/
instance instAdd : Add (LocallyFiniteMeasure X) :=
  ⟨fun μ ν ↦ ⟨(μ : Measure X) + (ν : Measure X), ⟨fun x ↦ by
    obtain ⟨s, hs, hμs⟩ := (μ : Measure X).finiteAt_nhds x
    obtain ⟨t, ht, hνt⟩ := (ν : Measure X).finiteAt_nhds x
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμs,
      (measure_mono inter_subset_right).trans_lt hνt⟩⟩⟩⟩

/-- Natural-number scalar multiplication on locally finite measures. -/
instance instSMulNat : SMul ℕ (LocallyFiniteMeasure X) :=
  ⟨fun n μ ↦ ⟨n • (μ : Measure X), by
    have h : n • (μ : Measure X) = (n : ℝ≥0) • (μ : Measure X) := by
      ext s _; simp
    rw [h]; infer_instance⟩⟩

/-- Nonnegative real scalar multiplication on locally finite measures. -/
instance instSMulNNReal : SMul ℝ≥0 (LocallyFiniteMeasure X) :=
  ⟨fun c μ ↦ ⟨c • (μ : Measure X), inferInstance⟩⟩

@[simp, norm_cast, grind =]
theorem toMeasure_zero : ((0 : LocallyFiniteMeasure X) : Measure X) = 0 := rfl

@[simp, norm_cast, grind =]
theorem toMeasure_add (μ ν : LocallyFiniteMeasure X) :
    ((μ + ν : LocallyFiniteMeasure X) : Measure X) = (μ : Measure X) + (ν : Measure X) := rfl

@[simp, norm_cast, grind =]
theorem toMeasure_nsmul (n : ℕ) (μ : LocallyFiniteMeasure X) :
    ((n • μ : LocallyFiniteMeasure X) : Measure X) = n • (μ : Measure X) := rfl

@[simp, norm_cast, grind =]
theorem toMeasure_smul (c : ℝ≥0) (μ : LocallyFiniteMeasure X) :
    ((c • μ : LocallyFiniteMeasure X) : Measure X) = c • (μ : Measure X) := rfl

/-- `LocallyFiniteMeasure X` forms an additive commutative monoid under measure addition. -/
instance instAddCommMonoid : AddCommMonoid (LocallyFiniteMeasure X) :=
  toMeasure_injective.addCommMonoid toMeasure toMeasure_zero toMeasure_add fun μ n ↦
    toMeasure_nsmul n μ

/-- Coercion to `Measure X` as an additive monoid homomorphism. -/
def toMeasureAddMonoidHom : LocallyFiniteMeasure X →+ Measure X where
  toFun := toMeasure
  map_zero' := toMeasure_zero
  map_add' := toMeasure_add

@[simp, grind =]
theorem toMeasureAddMonoidHom_apply (μ : LocallyFiniteMeasure X) :
    toMeasureAddMonoidHom μ = (μ : Measure X) := rfl

@[simp, norm_cast, grind =]
theorem toMeasure_sum {ι : Type*} (s : Finset ι) (μ : ι → LocallyFiniteMeasure X) :
    ((∑ i ∈ s, μ i : LocallyFiniteMeasure X) : Measure X) = ∑ i ∈ s, (μ i : Measure X) :=
  map_sum toMeasureAddMonoidHom μ s

/-- `LocallyFiniteMeasure X` is an `ℝ≥0`-module. -/
instance instModuleNNReal : Module ℝ≥0 (LocallyFiniteMeasure X) where
  one_smul μ := toMeasure_injective (one_smul ℝ≥0 (μ : Measure X))
  mul_smul a b μ := toMeasure_injective (mul_smul a b (μ : Measure X))
  smul_zero a := toMeasure_injective (smul_zero a)
  smul_add a μ ν := toMeasure_injective (smul_add a (μ : Measure X) (ν : Measure X))
  add_smul a b μ := toMeasure_injective (add_smul a b (μ : Measure X))
  zero_smul μ := toMeasure_injective (zero_smul ℝ≥0 (μ : Measure X))

/-- Dirac point mass at `x : X` as a `LocallyFiniteMeasure X`. -/
def dirac (x : X) : LocallyFiniteMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

/-- Definitional unfolding of `LocallyFiniteMeasure.dirac`. -/
theorem dirac_def (x : X) : dirac x = ⟨Measure.dirac x, inferInstance⟩ := rfl

@[simp, norm_cast, grind =]
theorem toMeasure_dirac (x : X) : ((dirac x : LocallyFiniteMeasure X) : Measure X) =
    Measure.dirac x := rfl

end LocallyFiniteMeasure

end Bundled

/-! ### Vague topology, Portmanteau evaluation, and cocompact escape -/

namespace LocallyFiniteMeasure

section VagueTopology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The **vague topology** on `LocallyFiniteMeasure X`, induced by the linear integration pairings
`μ ↦ ∫ x, f x ∂(μ : Measure X)` as `f` ranges over `C_c(X, ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace (LocallyFiniteMeasure X) :=
  TopologicalSpace.induced
    (fun (μ : LocallyFiniteMeasure X) (f : C_c(X, ℝ)) ↦ ∫ x, f x ∂(μ : Measure X))
    inferInstance

/-- Vague convergence is equivalent to pointwise convergence of integrals against every compactly
supported continuous real test function. -/
@[simp, grind =]
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure X} {μ : LocallyFiniteMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C_c(X, ℝ),
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure X)) l (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hind : IsInducing
      (fun (ν : LocallyFiniteMeasure X) (f : C_c(X, ℝ)) ↦ ∫ x, f x ∂(ν : Measure X)) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- Integration against a fixed `f : C_c(X, ℝ)` is vaguely continuous. -/
@[fun_prop]
theorem continuous_integral (f : C_c(X, ℝ)) :
    Continuous (fun μ : LocallyFiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) :=
  (continuous_apply f).comp
    (continuous_induced_dom (f := fun (μ : LocallyFiniteMeasure X) (g : C_c(X, ℝ)) ↦
      ∫ x, g x ∂(μ : Measure X)))

/-- The Laplace test functional `μ ↦ Real.exp (- ∫ x, f x ∂μ)` is vaguely continuous for every
`f : C_c(X, ℝ)`. -/
@[fun_prop]
theorem continuous_exp_neg_integral (f : C_c(X, ℝ)) :
    Continuous (fun μ : LocallyFiniteMeasure X ↦ Real.exp (- ∫ x, f x ∂(μ : Measure X))) :=
  Real.continuous_exp.comp (continuous_integral f).neg

/-- Vague continuity of evaluation on a relatively compact measurable continuity set via
`TauCeti.MeasureTheory.Measure.Vague`. -/
theorem tendsto_measure_of_null_frontier [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure X} {μ : LocallyFiniteMeasure X}
    (h : Tendsto μs l (𝓝 μ)) {s : Set X} (hs : MeasurableSet s)
    (hsc : IsCompact (closure s)) (hboundary : (μ : Measure X) (frontier s) = 0) :
    Tendsto (fun i ↦ (μs i : Measure X) s) l (𝓝 ((μ : Measure X) s)) :=
  Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
    (tendsto_iff_forall_integral_tendsto.mp h) hs hsc hboundary

/-- Real-valued version of Portmanteau evaluation on relatively compact measurable continuity sets
under vague convergence. -/
theorem tendsto_measureReal_of_null_frontier [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    [HasOuterApproxClosed X] {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure X} {μ : LocallyFiniteMeasure X}
    (h : Tendsto μs l (𝓝 μ)) {s : Set X} (hs : MeasurableSet s)
    (hsc : IsCompact (closure s)) (hboundary : (μ : Measure X) (frontier s) = 0) :
    Tendsto (fun i ↦ (μs i : Measure X).real s) l (𝓝 ((μ : Measure X).real s)) := by
  have hfin : (μ : Measure X) s ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hsc.measure_lt_top).ne
  exact (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_of_null_frontier h hs hsc hboundary)

/-- If points `x i` escape every compact set (`Tendsto x l (cocompact X)`), then their Dirac
masses converge vaguely to `0` in `LocallyFiniteMeasure X`. -/
theorem tendsto_dirac_zero_of_tendsto_cocompact [OpensMeasurableSpace X] {ι : Type*} {l : Filter ι}
    {x : ι → X} (hx : Tendsto x l (cocompact X)) :
    Tendsto (fun i ↦ dirac (x i)) l (𝓝 (0 : LocallyFiniteMeasure X)) := by
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [toMeasure_zero, integral_zero_measure]
  have hev : ∀ᶠ i in l, x i ∈ (tsupport f)ᶜ := hx (f.hasCompactSupport.compl_mem_cocompact)
  refine tendsto_const_nhds.congr' (hev.mono fun i hi ↦ ?_)
  dsimp only
  rw [toMeasure_dirac, integral_dirac' (f : X → ℝ) (x i) f.continuous.stronglyMeasurable,
    image_eq_zero_of_notMem_tsupport hi]

end VagueTopology

/-! ### Positive and negative escape witnesses -/

section EscapeWitnesses

/-- Concrete boundary-escape witness on `(0, ∞)`: Dirac masses at `1 / (n + 1)` converge vaguely to
`0` in `LocallyFiniteMeasure (Set.Ioi (0 : ℝ))`. -/
theorem tendsto_dirac_inv_Ioi_zero :
    Tendsto (fun n : ℕ ↦
        dirac (⟨1 / (n + 1 : ℝ), show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity⟩ : Set.Ioi (0 : ℝ)))
      atTop (𝓝 (0 : LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))) := by
  refine tendsto_dirac_zero_of_tendsto_cocompact ?_
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  by_cases hKne : K.Nonempty
  · have hK_im : IsCompact (((↑) : Set.Ioi (0 : ℝ) → ℝ) '' K) :=
      hK.image continuous_subtypeVal
    obtain ⟨a, ha_mem, ha_min⟩ := hK_im.exists_isMinOn (hKne.image _) continuousOn_id
    obtain ⟨y, hyK, rfl⟩ := ha_mem
    have hy_pos : (0 : ℝ) < y.val := y.prop
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy_pos
    filter_upwards [Filter.eventually_ge_atTop N] with n hn hmem
    have hle : y.val ≤ 1 / (n + 1 : ℝ) := ha_min ⟨_, hmem, rfl⟩
    have hlt : 1 / (n + 1 : ℝ) < y.val :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    exact Eventually.of_forall fun _ h ↦ h

/-- Concrete escape-to-infinity witness on `ℝ`: Dirac masses at `-(n : ℝ)` converge vaguely to `0`
in `LocallyFiniteMeasure ℝ`. -/
theorem tendsto_dirac_neg_nat_zero :
    Tendsto (fun n : ℕ ↦ dirac (-(n : ℝ))) atTop (𝓝 (0 : LocallyFiniteMeasure ℝ)) := by
  refine tendsto_dirac_zero_of_tendsto_cocompact ?_
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
  have hdist : (fun n : ℕ ↦ dist (-(n : ℝ)) (0 : ℝ)) = fun n : ℕ ↦ (n : ℝ) := by
    ext n; simp
  rw [hdist]
  exact tendsto_natCast_atTop_atTop

/-- Negative weak-convergence witness on `ℝ`: unlike vague convergence in `LocallyFiniteMeasure ℝ`,
the Dirac probability measures `δ_{-n}` admit no weak limit in `ProbabilityMeasure ℝ`. -/
theorem not_exists_tendsto_probabilityMeasure_dirac_neg_nat :
    ¬ ∃ μ : ProbabilityMeasure ℝ,
        Tendsto (fun n : ℕ ↦ (Measure.dirac (-(n : ℝ))).toProbabilityMeasure) atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  have hzero (f : C_c(ℝ, ℝ)) : ∫ x, f x ∂(μ : Measure ℝ) = 0 := by
    have hweak :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) f.toBoundedContinuousFunction
    have hvague := (tendsto_iff_forall_integral_tendsto.mp tendsto_dirac_neg_nat_zero) f
    simp only [toMeasure_dirac, toMeasure_zero, integral_zero_measure] at hvague
    exact tendsto_nhds_unique hweak (by simpa using hvague)
  have hμ_zero : (μ : Measure ℝ) = 0 :=
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ by simp [hzero f]
  have h1 : (μ : Measure ℝ) univ = 1 := measure_univ
  simp [hμ_zero] at h1

end EscapeWitnesses

/-! ### Countable test embedding, metrizability, and Borel–Giry identity on LCSC spaces -/

section LCSC

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

private lemma integral_abs_sub_le_of_tsupport_subset {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {f g : C_c(X, ℝ)} {ε : ℝ}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε * μ.real K := by
  rw [← integral_sub f.integrable g.integrable]
  calc |∫ x, (f x - g x) ∂μ|
      ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, K.indicator (fun _ ↦ ε) x ∂μ := by
        refine integral_mono (f.integrable.sub g.integrable).norm
          ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
            hK.isClosed.measurableSet) fun x ↦ ?_
        by_cases hx : x ∈ K
        · simp [hx, hfg x]
        · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf hm)
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg hm)
          simp [hx, hf0, hg0]
    _ = ε * μ.real K := by
        rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

private lemma measureReal_le_integral_of_eqOn_one {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {χ : C_c(X, ℝ)} (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : Set.EqOn χ 1 K) : μ.real K ≤ ∫ x, χ x ∂μ := by
  have hind : μ.real K = ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]
  refine integral_mono
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.isClosed.measurableSet) χ.integrable fun x ↦ ?_
  by_cases hx : x ∈ K
  · simp [hx, hχ1 hx]
  · simp [hx, hχ0 x]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_countable_dense_compactlySupported :
    ∃ G : ℕ → ℕ → C_c(X, ℝ),
      (∀ n, (∀ x, 0 ≤ G n 0 x) ∧
        Set.EqOn (G n 0) 1 ((CompactExhaustion.choice X) (n + 1))) ∧
      (∀ n (f : C_c(X, ℝ)), tsupport f ⊆ (CompactExhaustion.choice X) n → ∀ ε > 0, ∃ k,
        tsupport (G n k) ⊆ (CompactExhaustion.choice X) (n + 1) ∧
        ∀ x, |f x - G n k x| ≤ ε) := by
  let K := CompactExhaustion.choice X
  have hcut : ∀ n, ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K (n + 1)) ∧
      tsupport χ ⊆ interior (K (n + 2)) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact (n + 1)) isOpen_interior (K.subset_interior_succ (n + 1))
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose χ hχ1 hχsupp hχIcc using hcut
  have hcut0 : ∀ n, ∃ ψ : C_c(X, ℝ), Set.EqOn ψ 1 (K n) ∧
      tsupport ψ ⊆ interior (K (n + 1)) ∧ ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose ψ hψ1 hψsupp hψIcc using hcut0
  have hdense : ∀ n, ∃ d : ℕ → C_c(X, ℝ),
      (∀ k, tsupport (d k) ⊆ K (n + 1)) ∧
      ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K n → ∀ ε > 0, ∃ k, ∀ x, |f x - d k x| ≤ ε := fun n ↦ by
    have : CompactSpace ↥(K (n + 1)) := isCompact_iff_compactSpace.mp (K.isCompact (n + 1))
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq C(↥(K (n + 1)), ℝ)
    have hext : ∀ k, ∃ h : C(X, ℝ), ∀ x : ↥(K (n + 1)), h x = u k x := fun k ↦ by
      obtain ⟨h, hh⟩ := (u k).exists_restrict_eq (K.isCompact (n + 1)).isClosed
      exact ⟨h, fun x ↦ by simpa using congrFun (congrArg DFunLike.coe hh) x⟩
    choose h hh using hext
    let d : ℕ → C_c(X, ℝ) := fun k ↦
      ⟨⟨fun x ↦ ψ n x * h k x, (ψ n).continuous.mul (h k).continuous⟩,
        (ψ n).hasCompactSupport.mul_right⟩
    refine ⟨d, fun k ↦ (tsupport_mul_subset_left (f := ⇑(ψ n)) (g := ⇑(h k))).trans
      ((hψsupp n).trans interior_subset), fun f hf ε hε ↦ ?_⟩
    let fK : C(↥(K (n + 1)), ℝ) := f.toContinuousMap.restrict (K (n + 1))
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu fK ε hε
    refine ⟨k, fun x ↦ ?_⟩
    by_cases hx : x ∈ K (n + 1)
    · have hfx : f x = ψ n x * f x := by
        by_cases hxn : x ∈ K n
        · rw [hψ1 n hxn, Pi.one_apply, one_mul]
        · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxn (hf hmem)
          simp [hfz]
      have hdist : |h k x - f x| < ε := by
        have h1 : dist (u k ⟨x, hx⟩) (fK ⟨x, hx⟩) ≤ dist (u k) fK :=
          ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : ↥(K (n + 1)))
        have h2 := h1.trans_lt (by rwa [dist_comm])
        rw [← hh k ⟨x, hx⟩, Real.dist_eq] at h2
        exact h2
      have hsub : f x - d k x = ψ n x * (f x - h k x) := by
        change f x - ψ n x * h k x = ψ n x * (f x - h k x)
        conv_lhs => rw [hfx]
        ring
      calc |f x - d k x| = |ψ n x * (f x - h k x)| := by rw [hsub]
        _ = |ψ n x| * |f x - h k x| := abs_mul _ _
        _ ≤ 1 * ε := by
            rw [abs_of_nonneg (hψIcc n x).1, abs_sub_comm]
            exact mul_le_mul (hψIcc n x).2 hdist.le (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · have hf0 : f x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (K.subset_succ n (hf hmem))
      have hd0 : d k x = 0 := by
        have hψ0 : ψ n x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (interior_subset (hψsupp n hmem))
        simp [d, hψ0]
      simp [hf0, hd0, hε.le]
  choose d hd_supp hd_approx using hdense
  let G : ℕ → ℕ → C_c(X, ℝ) := fun n k ↦ Nat.casesOn k (χ n) (d n)
  refine ⟨G, fun n ↦ ⟨fun x ↦ (hχIcc n x).1, hχ1 n⟩, fun n f hf ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := hd_approx n f hf ε hε
  exact ⟨k + 1, hd_supp n k, hk⟩

/-- On an LCSC Hausdorff Borel space `X`, `LocallyFiniteMeasure X` embeds topologically into the
countable product `(ℕ × ℕ) → ℝ` via integration against a countable approximating family in
`C_c(X, ℝ)`. -/
theorem exists_isEmbedding_pi_nat_prod :
    ∃ G : ℕ → ℕ → C_c(X, ℝ),
      IsEmbedding (fun (μ : LocallyFiniteMeasure X) (p : ℕ × ℕ) ↦
        ∫ x, G p.1 p.2 x ∂(μ : Measure X)) := by
  obtain ⟨G, hG0, hGapprox⟩ := exists_countable_dense_compactlySupported (X := X)
  let K := CompactExhaustion.choice X
  let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ :=
    fun μ p ↦ ∫ x, G p.1 p.2 x ∂(μ : Measure X)
  have hΦ_cont : Continuous Φ := continuous_pi fun p ↦ continuous_integral (G p.1 p.2)
  have hΦ_tendsto : ∀ {ι : Type _} {l : Filter ι} {μs : ι → LocallyFiniteMeasure X}
      {μ : LocallyFiniteMeasure X},
      Tendsto (Φ ∘ μs) l (𝓝 (Φ μ)) → Tendsto μs l (𝓝 μ) := by
    intro ι l μs μ hlim
    rw [tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨n, hfn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
    have hM_nn : 0 ≤ ∫ x, G n 0 x ∂(μ : Measure X) := integral_nonneg (hG0 n).1
    let M : ℝ := (∫ x, G n 0 x ∂(μ : Measure X)) + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := δ / (3 * M)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨k, hGnk, happrox⟩ := hGapprox n f hfn ε hε_pos
    have hχ_ev := Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp hlim) (n, 0)) 1 zero_lt_one
    have hg_ev := Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp hlim) (n, k)) (δ / 3) (by positivity)
    filter_upwards [hχ_ev, hg_ev] with i hiχ hig
    rw [Real.dist_eq] at hiχ hig ⊢
    dsimp only [Φ, Function.comp_apply] at hiχ hig
    have hμ_mass : (μ : Measure X).real (K (n + 1)) ≤ M := by
      have h1 := measureReal_le_integral_of_eqOn_one (μ := (μ : Measure X))
        (K.isCompact (n + 1)) (hG0 n).1 (hG0 n).2
      dsimp only [M]; linarith
    have hμi_mass : (μs i : Measure X).real (K (n + 1)) ≤ M := by
      have h1 := measureReal_le_integral_of_eqOn_one (μ := (μs i : Measure X))
        (K.isCompact (n + 1)) (hG0 n).1 (hG0 n).2
      have h2 : ∫ x, G n 0 x ∂(μs i : Measure X) < M := by
        dsimp only [M]; linarith [(abs_lt.mp hiχ).2]
      linarith
    have herr_i : |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| ≤ ε * M :=
      (integral_abs_sub_le_of_tsupport_subset (μ := (μs i : Measure X))
        (K.isCompact (n + 1)) (hfn.trans (K.subset_succ n)) hGnk happrox).trans
          (mul_le_mul_of_nonneg_left hμi_mass hε_pos.le)
    have herr_0 : |∫ x, f x ∂(μ : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| ≤ ε * M :=
      (integral_abs_sub_le_of_tsupport_subset (μ := (μ : Measure X))
        (K.isCompact (n + 1)) (hfn.trans (K.subset_succ n)) hGnk happrox).trans
          (mul_le_mul_of_nonneg_left hμ_mass hε_pos.le)
    have hεM : ε * M = δ / 3 := by dsimp only [ε]; field_simp
    calc |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)|
        ≤ |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
          |∫ x, G n k x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)| :=
            abs_sub_le _ _ _
      _ ≤ |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
            (|∫ x, G n k x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| +
              |∫ x, G n k x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)|) := by
            gcongr; exact abs_sub_le _ _ _
      _ = |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
            (|∫ x, G n k x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| +
              |∫ x, f x ∂(μ : Measure X) - ∫ x, G n k x ∂(μ : Measure X)|) := by
            rw [abs_sub_comm (∫ x, G n k x ∂(μ : Measure X))]
      _ < δ := by linarith
  have hind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro μ
    refine le_antisymm (hΦ_cont.continuousAt.tendsto.le_comap) ?_
    exact hΦ_tendsto (l := Filter.comap Φ (𝓝 (Φ μ))) (μs := id) (μ := μ) tendsto_comap
  have hinj : Injective Φ := by
    intro μ ν hμν
    refine toMeasure_injective (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_)
    have hconv : Tendsto (fun _ : LocallyFiniteMeasure X ↦ μ) ⊤ (𝓝 ν) :=
      hΦ_tendsto (by simp [Function.comp_def, hμν])
    have hf : Tendsto (fun _ : LocallyFiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) ⊤
        (𝓝 (∫ x, f x ∂(ν : Measure X))) := (tendsto_iff_forall_integral_tendsto.mp hconv) f
    exact tendsto_nhds_unique (f := fun _ : LocallyFiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X))
      (l := (⊤ : Filter (LocallyFiniteMeasure X))) tendsto_const_nhds hf
  exact ⟨G, ⟨hind, hinj⟩⟩

/-- On an LCSC Hausdorff Borel space `X`, the vague topology on `LocallyFiniteMeasure X` is
Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.t2Space

/-- On an LCSC Hausdorff Borel space `X`, the vague topology on `LocallyFiniteMeasure X` is
second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.secondCountableTopology

/-- On an LCSC Hausdorff Borel space `X`, the vague topology on `LocallyFiniteMeasure X` is
metrizable. -/
instance instMetrizableSpace : MetrizableSpace (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.metrizableSpace

/-- On a topological measurable space `Y`, equip `LocallyFiniteMeasure Y` with the Borel σ-algebra
of its vague topology. -/
instance instMeasurableSpace {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] :
    MeasurableSpace (LocallyFiniteMeasure Y) :=
  borel (LocallyFiniteMeasure Y)

/-- `LocallyFiniteMeasure Y` is a `BorelSpace` for its vague topology. -/
instance instBorelSpace {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] :
    BorelSpace (LocallyFiniteMeasure Y) :=
  ⟨rfl⟩

/-- On an LCSC Hausdorff Borel space `X`, the Borel σ-algebra of the vague topology on
`LocallyFiniteMeasure X` coincides with the Giry subspace σ-algebra pulled back along
`LocallyFiniteMeasure.toMeasure`. -/
theorem borel_eq_comap_toMeasure :
    borel (LocallyFiniteMeasure X) =
      MeasurableSpace.comap (toMeasure : LocallyFiniteMeasure X → Measure X) inferInstance := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG⟩ := exists_isEmbedding_pi_nat_prod (X := X)
    let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ :=
      fun μ p ↦ ∫ x, G p.1 p.2 x ∂(μ : Measure X)
    have hborel_eq : borel (LocallyFiniteMeasure X) =
        MeasurableSpace.comap Φ (borel ((ℕ × ℕ) → ℝ)) := by
      rw [hG.isInducing.eq_induced, borel_comap]
    rw [hborel_eq, ← BorelSpace.measurable_eq (α := (ℕ × ℕ) → ℝ)]
    refine @Measurable.comap_le _ _ (MeasurableSpace.comap toMeasure inferInstance) _ Φ ?_
    let : MeasurableSpace (LocallyFiniteMeasure X) :=
      MeasurableSpace.comap toMeasure inferInstance
    refine measurable_pi_iff.mpr fun p ↦ ?_
    let f : C_c(X, ℝ) := G p.1 p.2
    have heq : (fun μ : LocallyFiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) =
        fun μ : LocallyFiniteMeasure X ↦
          (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal -
          (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal :=
      funext fun μ ↦ integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.integrable
    rw [heq]
    have hm_to : @Measurable (LocallyFiniteMeasure X) (Measure X)
        (MeasurableSpace.comap toMeasure inferInstance) _ toMeasure :=
      measurable_iff_comap_le.mpr le_rfl
    have h1 : @Measurable (LocallyFiniteMeasure X) ℝ
        (MeasurableSpace.comap toMeasure inferInstance) _
        (fun μ ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal) :=
      ((Measure.measurable_lintegral (f.continuous.measurable.ennreal_ofReal)).comp
        hm_to).ennreal_toReal
    have h2 : @Measurable (LocallyFiniteMeasure X) ℝ
        (MeasurableSpace.comap toMeasure inferInstance) _
        (fun μ ↦ (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal) :=
      ((Measure.measurable_lintegral (f.continuous.neg.measurable.ennreal_ofReal)).comp
        hm_to).ennreal_toReal
    exact h1.sub h2
  · refine Measurable.comap_le (f := toMeasure) ?_
    let K := CompactExhaustion.choice X
    have hgen : (inferInstance : MeasurableSpace X) =
        MeasurableSpace.generateFrom {C : Set X | IsCompact C} := by
      rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun C hC ↦
        MeasurableSpace.measurableSet_generateFrom hC.isClosed)
      refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
      have hF_eq : F = ⋃ n, F ∩ K n := by
        ext x; simp only [mem_iUnion, mem_inter_iff]
        exact ⟨fun hx ↦ let ⟨n, hn⟩ := K.exists_mem x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
      rw [hF_eq]
      exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom ((K.isCompact n).inter_left hF)
    have hpi : IsPiSystem {C : Set X | IsCompact C} := fun _ hA _ hB _ ↦ hA.inter hB
    refine Measurable.measure_of_isPiSystem_of_iUnion hgen hpi (fun n ↦ K.isCompact n) K.iUnion_eq
      (fun μ n ↦ (K.isCompact n).measure_lt_top.ne) fun C hC ↦ ?_
    obtain ⟨χ, hχ1, hχcomp, -, hχIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (subset_univ C)
    let g : ℕ → C_c(X, ℝ) := fun m ↦
      ⟨⟨fun x ↦ χ x * (hC.isClosed.apprSeq m x : ℝ),
          χ.continuous.mul (NNReal.continuous_coe.comp (hC.isClosed.apprSeq m).continuous)⟩,
        HasCompactSupport.mul_right hχcomp⟩
    have hg_nonneg (m : ℕ) (x : X) : 0 ≤ g m x :=
      mul_nonneg (hχIcc x).1 (NNReal.coe_nonneg _)
    have hg_lim (μ : LocallyFiniteMeasure X) :
        Tendsto (fun m ↦ ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X))) atTop
          (𝓝 ((μ : Measure X) C)) := by
      let w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ x)
      have hw : Measurable w := χ.continuous.measurable.ennreal_ofReal
      have : IsFiniteMeasure ((μ : Measure X).withDensity w) := isFiniteMeasure_withDensity <|
        (lintegral_ofReal_ne_top_iff_integrable χ.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ (hχIcc x).1)).2 (χ.continuous.integrable_of_hasCompactSupport hχcomp)
      have hC_eq : (μ : Measure X).withDensity w C = (μ : Measure X) C := by
        rw [withDensity_apply _ hC.isClosed.measurableSet]
        calc ∫⁻ x in C, w x ∂(μ : Measure X)
            = ∫⁻ _ in C, 1 ∂(μ : Measure X) :=
                setLIntegral_congr_fun hC.isClosed.measurableSet fun x hx ↦ by simp [w, hχ1 hx]
          _ = (μ : Measure X) C := by simp
      have hm_eq (m : ℕ) : ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X)) =
          ∫⁻ x, (hC.isClosed.apprSeq m x : ℝ≥0∞) ∂((μ : Measure X).withDensity w) := by
        rw [ofReal_integral_eq_lintegral_ofReal (g m).integrable (ae_of_all _ (hg_nonneg m)),
          lintegral_withDensity_eq_lintegral_mul (μ : Measure X) hw
            (g := fun x ↦ (hC.isClosed.apprSeq m x : ℝ≥0∞))
            (ENNReal.continuous_coe.comp (hC.isClosed.apprSeq m).continuous).measurable]
        refine lintegral_congr fun x ↦ ?_
        simp only [g, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, w,
          Pi.mul_apply, ENNReal.ofReal_mul (hχIcc x).1, ENNReal.ofReal_coe_nnreal]
      simp_rw [hm_eq, ← hC_eq]
      exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hC.isClosed
        ((μ : Measure X).withDensity w)
    have hrw : (fun μ : LocallyFiniteMeasure X ↦ (μ : Measure X) C) =
        fun μ : LocallyFiniteMeasure X ↦
          liminf (fun m ↦ ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X))) atTop :=
      funext fun μ ↦ (hg_lim μ).liminf_eq.symm
    rw [hrw]
    exact Measurable.liminf fun m ↦
      ENNReal.measurable_ofReal.comp (continuous_integral (g m)).measurable

/-- On an LCSC Hausdorff Borel space `X`, the coercion `LocallyFiniteMeasure.toMeasure` is
measurable into the Giry measurable space `Measure X`. -/
@[fun_prop]
theorem measurable_toMeasure :
    Measurable (toMeasure : LocallyFiniteMeasure X → Measure X) :=
  measurable_iff_comap_le.mpr borel_eq_comap_toMeasure.ge

/-- On an LCSC Hausdorff Borel space `X`, a map `ξ : Ω → LocallyFiniteMeasure X` is Borel
measurable if and only if `ω ↦ (ξ ω : Measure X)` is Giry measurable. -/
theorem measurable_iff_toMeasure {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → LocallyFiniteMeasure X} :
    Measurable ξ ↔ Measurable (fun ω ↦ (ξ ω : Measure X)) := by
  refine ⟨fun h ↦ measurable_toMeasure.comp h, fun h ↦ ?_⟩
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ξ (borel (LocallyFiniteMeasure X)) ≤ _
  rw [borel_eq_comap_toMeasure, MeasurableSpace.comap_comp]
  exact h.comap_le

/-! ### Vague compactness of exhaustion-bounded sets -/

private lemma exists_vague_subseq_of_forall_measure_le (K : CompactExhaustion X) (M : ℕ → ℝ≥0)
    (μs : ℕ → LocallyFiniteMeasure X) (hμs : ∀ n m, (μs n : Measure X) (K m) ≤ M m) :
    ∃ (μ : LocallyFiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have hbump : ∀ m, ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K m) ∧
      tsupport χ ⊆ interior (K (m + 1)) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact m) isOpen_interior (K.subset_interior_succ m)
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose χ hχ1 hχsupp hχIcc using hbump
  let c : ℕ → ℝ := fun m ↦ ((1 / 2 : ℝ) ^ m) / ((M (m + 1) : ℝ) + 1)
  have hc_pos (m : ℕ) : 0 < c m := by
    have hden : (0 : ℝ) < (M (m + 1) : ℝ) + 1 := by positivity
    positivity
  have hc_le (m : ℕ) : c m ≤ (1 / 2 : ℝ) ^ m := by
    have hden : (1 : ℝ) ≤ (M (m + 1) : ℝ) + 1 := by linarith [NNReal.coe_nonneg (M (m + 1))]
    exact div_le_self (by positivity) hden
  have hc_sum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let wR : X → ℝ := fun x ↦ ∑' m, c m * χ m x
  have hwR_cont : Continuous wR := by
    refine continuous_tsum (fun m ↦ continuous_const.mul (χ m).continuous) hc_sum fun m x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc_pos m).le (hχIcc m x).1)]
    exact (mul_le_of_le_one_right (hc_pos m).le (hχIcc m x).2).trans (hc_le m)
  have hwR_summable (x : X) : Summable (fun m ↦ c m * χ m x) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hc_pos m).le (hχIcc m x).1) (fun m ↦ ?_)
      hc_sum
    exact (mul_le_of_le_one_right (hc_pos m).le (hχIcc m x).2).trans (hc_le m)
  have hwR_pos (x : X) : 0 < wR x := by
    obtain ⟨m, hm⟩ := K.exists_mem x
    have hterm : 0 < c m * χ m x := by rw [hχ1 m hm, Pi.one_apply, mul_one]; exact hc_pos m
    exact hterm.trans_le (Summable.le_tsum (hwR_summable x) m fun j _ ↦
      mul_nonneg (hc_pos j).le (hχIcc j x).1)
  let w : X → ℝ≥0 := fun x ↦ (wR x).toNNReal
  have hw_cont : Continuous w := continuous_real_toNNReal.comp hwR_cont
  have hw_pos (x : X) : 0 < w x := Real.toNNReal_pos.mpr (hwR_pos x)
  have hw_coe (x : X) : (w x : ℝ≥0∞) = ∑' m, ENNReal.ofReal (c m * χ m x) := by
    change ENNReal.ofReal (wR x) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hc_pos m).le (hχIcc m x).1)
      (hwR_summable x)]
  have hterm_meas (m : ℕ) : Measurable (fun x : X ↦ ENNReal.ofReal (c m * χ m x)) :=
    (continuous_const.mul (χ m).continuous).measurable.ennreal_ofReal
  have hterm_le (n m : ℕ) :
      ∫⁻ x, ENNReal.ofReal (c m * χ m x) ∂(μs n : Measure X) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    have hle_ind (x : X) : ENNReal.ofReal (c m * χ m x) ≤
        (K (m + 1)).indicator (fun _ ↦ ENNReal.ofReal (c m)) x := by
      by_cases hx : x ∈ K (m + 1)
      · simp only [hx, indicator_of_mem]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hc_pos m).le (hχIcc m x).2)
      · have hχ0 : χ m x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (interior_subset (hχsupp m hm))
        simp [hx, hχ0]
    calc ∫⁻ x, ENNReal.ofReal (c m * χ m x) ∂(μs n : Measure X)
        ≤ ∫⁻ x, (K (m + 1)).indicator (fun _ ↦ ENNReal.ofReal (c m)) x ∂(μs n : Measure X) :=
          lintegral_mono hle_ind
      _ = ENNReal.ofReal (c m) * (μs n : Measure X) (K (m + 1)) :=
          lintegral_indicator_const (K.isCompact (m + 1)).isClosed.measurableSet _
      _ ≤ ENNReal.ofReal (c m) * (M (m + 1) : ℝ≥0∞) := by gcongr; exact hμs n (m + 1)
      _ = ENNReal.ofReal (c m * (M (m + 1) : ℝ)) := by
          rw [ENNReal.ofReal_mul (hc_pos m).le, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [c]
          have hden : (0 : ℝ) < (M (m + 1) : ℝ) + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          nlinarith [NNReal.coe_nonneg (M (m + 1)), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
  have hmass (n : ℕ) :
      ((μs n : Measure X).withDensity fun x ↦ (w x : ℝ≥0∞)) univ ≤ ((2 : ℝ≥0) : ℝ≥0∞) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hw_coe]
    rw [lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
    calc ∑' m, ∫⁻ x, ENNReal.ofReal (c m * χ m x) ∂(μs n : Measure X)
        ≤ ∑' m, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := tsum_le_tsum (hterm_le n)
      _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hc_sum).symm
      _ = ((2 : ℝ≥0) : ℝ≥0∞) := by rw [tsum_geometric_two]; simp
  have hTight : IsTightMeasureSet
      (Set.range fun n ↦ (μs n : Measure X).withDensity fun x ↦ (w x : ℝ≥0∞)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hε_top : ε = ∞
    · exact ⟨∅, isCompact_empty, by rintro - ⟨n, rfl⟩; simp [hε_top]⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N)) atTop (𝓝 0) := by
      have heq (N : ℕ) : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N) = 2 * (1 / 2 : ℝ) ^ N := by
        simp_rw [pow_add, tsum_mul_right, tsum_geometric_two]
      simp_rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
    obtain ⟨N, hN⟩ := (htail_lim.eventually (gt_mem_nhds hε_pos)).exists
    refine ⟨K N, K.isCompact N, ?_⟩
    rintro - ⟨n, rfl⟩
    rw [withDensity_apply _ (K.isCompact N).isClosed.measurableSet.compl]
    simp_rw [hw_coe]
    rw [lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
    have hlow (m : ℕ) (hm : m < N) :
        ∫⁻ x in (K N)ᶜ, ENNReal.ofReal (c m * χ m x) ∂(μs n : Measure X) = 0 :=
      setLIntegral_eq_zero (K.isCompact N).isClosed.measurableSet.compl fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx (K.subset (Nat.succ_le_of_lt hm) (interior_subset (hχsupp m hmem)))]
    calc ∑' m : ℕ, ∫⁻ x in (K N)ᶜ, ENNReal.ofReal (c m * χ m x) ∂(μs n : Measure X)
        ≤ ∑' m : ℕ, (if m < N then (0 : ℝ≥0∞) else ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) :=
          tsum_le_tsum fun m ↦ by
            split_ifs with hm
            · rw [hlow m hm]
            · exact (setLIntegral_le_lintegral _ _).trans (hterm_le n m)
      _ = ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + N)) :=
          tsum_eq_tsum_of_ne_zero_bij (fun m ↦ m.val + N)
            (fun _ _ h ↦ Subtype.ext (add_right_cancel h))
            (fun m hm ↦ ⟨⟨m - N, by simp⟩, Nat.sub_add_cancel <| by
              by_contra hlt; simp only [not_le] at hlt; simp [hlt] at hm⟩)
            (fun m ↦ ite_eq_right fun _ ↦ by omega)
      _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg (by norm_num) _)
            (hc_sum.comp_injective (add_left_injective N))).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hN.le
      _ = ε := ENNReal.ofReal_toReal hε_top
  obtain ⟨μ, φ, hμ_lf, hφ_mono, _, hφ_lim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_withDensity
      (fun n ↦ (μs n : Measure X)) w hw_cont hw_pos 2
      (by rintro _ ⟨n, rfl⟩; exact hmass n) hTight (.of_forall fun n ↦ ⟨n, rfl⟩)
  exact ⟨⟨μ, hμ_lf⟩, φ, hφ_mono, tendsto_iff_forall_integral_tendsto.mpr hφ_lim⟩

/-- **Vague relative compactness of exhaustion-bounded sets**: on an LCSC Hausdorff Borel space
`X`, for any compact exhaustion `K` and bounds `M : ℕ → ℝ≥0`, the vague closure of
`{μ | ∀ m, μ (K m) ≤ M m}` is compact. -/
theorem isCompact_closure_setOf_forall_measure_le (K : CompactExhaustion X) (M : ℕ → ℝ≥0) :
    IsCompact (closure {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (K m) ≤ M m}) := by
  let S : Set (LocallyFiniteMeasure X) := {μ | ∀ m, (μ : Measure X) (K m) ≤ M m}
  have hcl_sub : closure S ⊆
      {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (K m) ≤ M (m + 1)} := by
    intro μ hμ m
    obtain ⟨νs, hνs_mem, hνs_lim⟩ := mem_closure_iff_seq_limit.mp hμ
    exact (K.isCompact m).measure_le_of_tendsto_integral isOpen_interior (K.subset_interior_succ m)
      (Eventually.of_forall fun n ↦ (measure_mono interior_subset).trans (hνs_mem n (m + 1)))
      (tendsto_iff_forall_integral_tendsto.mp hνs_lim)
  rw [isCompact_iff_isSeqCompact]
  intro μs hμs
  obtain ⟨μ, φ, hφ_mono, hφ_lim⟩ :=
    exists_vague_subseq_of_forall_measure_le K (fun m ↦ M (m + 1)) μs
      fun n m ↦ hcl_sub (hμs n) m
  exact ⟨μ, isClosed_closure.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hμs (φ k)),
    φ, hφ_mono, hφ_lim⟩

/-- **Vague compactness of cutoff-bounded sets**: for a compact exhaustion `K`, nonnegative
`χ : ℕ → C_c(X, ℝ)` with `χ m = 1` on `K m`, and real bounds `B : ℕ → ℝ`, the set
`{μ | ∀ m, ∫ x, χ m x ∂μ ≤ B m}` is compact in the vague topology. -/
theorem isCompact_setOf_forall_integral_le (K : CompactExhaustion X)
    {χ : ℕ → C_c(X, ℝ)} (hχ0 : ∀ m x, 0 ≤ χ m x) (hχ1 : ∀ m, Set.EqOn (χ m) 1 (K m))
    (B : ℕ → ℝ) :
    IsCompact {μ : LocallyFiniteMeasure X | ∀ m, ∫ x, χ m x ∂(μ : Measure X) ≤ B m} := by
  let S : Set (LocallyFiniteMeasure X) := {μ | ∀ m, ∫ x, χ m x ∂(μ : Measure X) ≤ B m}
  have hS_eq : S = ⋂ m, {μ : LocallyFiniteMeasure X | ∫ x, χ m x ∂(μ : Measure X) ≤ B m} := by
    ext μ; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_iInter fun m ↦ isClosed_le (continuous_integral (χ m)) continuous_const
  have hS_sub : S ⊆
      {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (K m) ≤ (B m).toNNReal} := by
    intro μ hμ m
    have hreal : (μ : Measure X).real (K m) ≤ B m :=
      (measureReal_le_integral_of_eqOn_one (K.isCompact m) (hχ0 m) (hχ1 m)).trans (hμ m)
    have hne : (μ : Measure X) (K m) ≠ ∞ := (K.isCompact m).measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_le_ofReal hreal).trans (by simp [ENNReal.ofReal])
  exact (isCompact_closure_setOf_forall_measure_le K (fun m ↦ (B m).toNNReal)).of_isClosed_subset
    hS_closed (hS_sub.trans subset_closure)

/-- **Vague compactness of open-exhaustion-bounded sets**: for any compact exhaustion `K` and
bounds `M : ℕ → ℝ≥0`, the set `{μ | ∀ m, μ (interior (K m)) ≤ M m}` is compact in the vague
topology. -/
theorem isCompact_setOf_forall_measure_interior_le (K : CompactExhaustion X) (M : ℕ → ℝ≥0) :
    IsCompact {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (interior (K m)) ≤ M m} := by
  let S : Set (LocallyFiniteMeasure X) := {μ | ∀ m, (μ : Measure X) (interior (K m)) ≤ M m}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro μs μ hμs hlim m
    rw [isOpen_interior.measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hC_sub ↦ iSup_le fun hC ↦ ?_
    exact hC.measure_le_of_tendsto_integral isOpen_interior hC_sub
      (Eventually.of_forall fun n ↦ hμs n m) (tendsto_iff_forall_integral_tendsto.mp hlim)
  have hS_sub : S ⊆ {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (K m) ≤ M (m + 1)} :=
    fun μ hμ m ↦ (measure_mono (K.subset_interior_succ m)).trans (hμ (m + 1))
  exact (isCompact_closure_setOf_forall_measure_le K (fun m ↦ M (m + 1))).of_isClosed_subset
    hS_closed (hS_sub.trans subset_closure)

end LCSC

end LocallyFiniteMeasure

end MeasureTheory

/-! ### Laplace uniqueness, Kallenberg's convergence theorem, and dense-test approximation -/

namespace ProbabilityTheory

section Kallenberg

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

private def laplaceTestBCF {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    BoundedContinuousFunction (LocallyFiniteMeasure X) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ν ↦ Real.exp (- ∫ x, f x ∂(ν : Measure X)),
      LocallyFiniteMeasure.continuous_exp_neg_integral f⟩ 1 fun ν₁ ν₂ ↦ by
    change dist (Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)))
      (Real.exp (- ∫ x, f x ∂(ν₂ : Measure X))) ≤ 1
    have h1 : 0 ≤ Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)) := (Real.exp_pos _).le
    have h1' : Real.exp (- ∫ x, f x ∂(ν₁ : Measure X)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
    have h2 : 0 ≤ Real.exp (- ∫ x, f x ∂(ν₂ : Measure X)) := (Real.exp_pos _).le
    have h2' : Real.exp (- ∫ x, f x ∂(ν₂ : Measure X)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma integrable_laplace_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → LocallyFiniteMeasure X} (hξ : Measurable ξ)
    {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂(ξ ω : Measure X))) P := by
  refine Integrable.of_bound
    ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp hξ).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] in
private lemma exp_neg_integral_eq_expNeg_lintegral (μ : LocallyFiniteMeasure X)
    {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (Real.exp (- ∫ x, f x ∂(μ : Measure X))) =
      (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) : ℝ≥0∞) := by
  have hnn : 0 ≤ ∫ x, f x ∂(μ : Measure X) := integral_nonneg hf
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X) =
      ENNReal.ofReal (∫ x, f x ∂(μ : Measure X)) :=
    (ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf)).symm
  rw [hlint, ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
    ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe]
  congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] in
private lemma lintegral_expNeg_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → LocallyFiniteMeasure X}
    (hξ : Measurable ξ) {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    P.laplaceFunctional (fun ω ↦ (ξ ω : Measure X)) (fun x ↦ ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ ω, Real.exp (- ∫ x, f x ∂(ξ ω : Measure X)) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_laplace_test hξ hf)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), Measure.laplaceFunctional_def]
  exact lintegral_congr fun ω ↦ (exp_neg_integral_eq_expNeg_lintegral (ξ ω) hf).symm

/-- **Laplace uniqueness on nonnegative `C_c(X, ℝ)`**: on an LCSC Hausdorff Borel space `X`, two
random locally finite measures `ξ₁` (under `P₁`) and `ξ₂` (under `P₂`) have the same law in
`ProbabilityMeasure (LocallyFiniteMeasure X)` if and only if their Laplace functionals agree on all
nonnegative compactly supported continuous functions `f : C_c(X, ℝ)`. -/
theorem probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ξ₁ : Ω₁ → LocallyFiniteMeasure X} {ξ₂ : Ω₂ → LocallyFiniteMeasure X}
    (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) :
    (ProbabilityMeasure.map ⟨P₁, inferInstance⟩ ξ₁ : ProbabilityMeasure (LocallyFiniteMeasure X)) =
      ProbabilityMeasure.map ⟨P₂, inferInstance⟩ ξ₂ ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        ∫ ω, Real.exp (- ∫ x, f x ∂(ξ₁ ω : Measure X)) ∂P₁ =
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ₂ ω : Measure X)) ∂P₂ := by
  constructor
  · intro heq f _
    have hmap : P₁.map ξ₁ = P₂.map ξ₂ := congrArg ProbabilityMeasure.toMeasure heq
    have hm1 : AEStronglyMeasurable (fun μ : LocallyFiniteMeasure X ↦
        Real.exp (- ∫ x, f x ∂(μ : Measure X))) (P₁.map ξ₁) :=
      (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun μ : LocallyFiniteMeasure X ↦
        Real.exp (- ∫ x, f x ∂(μ : Measure X))) (P₂.map ξ₂) :=
      (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.aestronglyMeasurable
    rw [← integral_map hξ₁.aemeasurable hm1, hmap, integral_map hξ₂.aemeasurable hm2]
  · intro hlap
    have hlap_enn (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
        P₁.laplaceFunctional (fun ω ↦ (ξ₁ ω : Measure X)) (fun x ↦ ENNReal.ofReal (f x)) =
          P₂.laplaceFunctional (fun ω ↦ (ξ₂ ω : Measure X)) (fun x ↦ ENNReal.ofReal (f x)) := by
      rw [lintegral_expNeg_eq_ofReal_integral hξ₁ hf, lintegral_expNeg_eq_ofReal_integral hξ₂ hf,
        hlap f hf]
    obtain ⟨G, hG⟩ := LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := X)
    let H : (ℕ × ℕ) × Bool → C_c(X, ℝ) := fun q ↦
      if q.2 then
        ⟨⟨fun x ↦ max (G q.1.1 q.1.2 x) 0, (G q.1.1 q.1.2).continuous.max continuous_const⟩,
          HasCompactSupport.comp_left (g := fun t : ℝ ↦ max t 0)
            (G q.1.1 q.1.2).hasCompactSupport (max_self 0)⟩
      else
        ⟨⟨fun x ↦ max (-(G q.1.1 q.1.2 x)) 0,
            (G q.1.1 q.1.2).continuous.neg.max continuous_const⟩,
          HasCompactSupport.comp_left (g := fun t : ℝ ↦ max t 0)
            (G q.1.1 q.1.2).hasCompactSupport.neg (max_self 0)⟩
    have hH_nn (q : (ℕ × ℕ) × Bool) (x : X) : 0 ≤ H q x := by
      dsimp only [H]; split_ifs <;> exact le_max_right _ _
    let Ψ : LocallyFiniteMeasure X → ((ℕ × ℕ) × Bool) → ℝ≥0∞ :=
      fun μ q ↦ ENNReal.ofReal (∫ x, H q x ∂(μ : Measure X))
    have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun q ↦
      ENNReal.measurable_ofReal.comp (LocallyFiniteMeasure.continuous_integral (H q)).measurable
    have hborel_eq : (inferInstance : MeasurableSpace (LocallyFiniteMeasure X)) =
        MeasurableSpace.comap Ψ inferInstance := by
      refine le_antisymm ?_ hΨ_meas.comap_le
      let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ :=
        fun μ p ↦ ∫ x, G p.1 p.2 x ∂(μ : Measure X)
      have h1 : borel (LocallyFiniteMeasure X) =
          MeasurableSpace.comap Φ (borel ((ℕ × ℕ) → ℝ)) := by
        rw [hG.isInducing.eq_induced, borel_comap]
      change borel (LocallyFiniteMeasure X) ≤ _
      rw [h1, ← BorelSpace.measurable_eq (α := (ℕ × ℕ) → ℝ)]
      let diff : (((ℕ × ℕ) × Bool) → ℝ≥0∞) → (ℕ × ℕ) → ℝ :=
        fun v p ↦ (v (p, true)).toReal - (v (p, false)).toReal
      have hdiff_meas : Measurable diff := measurable_pi_iff.mpr fun p ↦
        ((measurable_pi_apply (p, true)).ennreal_toReal).sub
          ((measurable_pi_apply (p, false)).ennreal_toReal)
      have hΦ_eq : Φ = diff ∘ Ψ := by
        funext μ p
        dsimp only [Φ, diff, Ψ, Function.comp_apply]
        rw [ENNReal.toReal_ofReal (integral_nonneg (hH_nn (p, true))),
          ENNReal.toReal_ofReal (integral_nonneg (hH_nn (p, false))),
          ← integral_sub (H (p, true)).integrable (H (p, false)).integrable]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change G p.1 p.2 x = max (G p.1 p.2 x) 0 - max (-(G p.1 p.2 x)) 0
        exact (max_zero_sub_max_neg_zero_eq_self (G p.1 p.2 x)).symm
      rw [hΦ_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hdiff_meas.comap_le
    let Q₁ : Measure (LocallyFiniteMeasure X) := P₁.map ξ₁
    let Q₂ : Measure (LocallyFiniteMeasure X) := P₂.map ξ₂
    have : IsProbabilityMeasure Q₁ :=
      (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure Q₂ :=
      (Measure.isProbabilityMeasure_map_iff hξ₂.aemeasurable).mpr inferInstance
    have hfin_eq (I : Finset ((ℕ × ℕ) × Bool)) :
        Q₁.map (fun μ (q : I) ↦ Ψ μ q.val) = Q₂.map (fun μ (q : I) ↦ Ψ μ q.val) := by
      have hmI : Measurable (fun μ : LocallyFiniteMeasure X ↦ fun q : I ↦ Ψ μ q.val) :=
        measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.val).comp hΨ_meas
      have : IsFiniteMeasure (Q₁.map (fun μ (q : I) ↦ Ψ μ q.val)) :=
        Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure (Q₂.map (fun μ (q : I) ↦ Ψ μ q.val)) :=
        Measure.isFiniteMeasure_map _ _
      refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun c ↦ ?_
      have hprod : Measurable (fun v : I → ℝ≥0∞ ↦ ∏ q, EReal.exp (-(v q : EReal)) ^ c q) := by
        fun_prop
      rw [lintegral_map hprod hmI, lintegral_map hprod hmI]
      let f : C_c(X, ℝ) := ∑ q : I, (c q : ℝ) • H q.val
      have hf_nn (x : X) : 0 ≤ f x := by
        change 0 ≤ (∑ q : I, (c q : ℝ) • H q.val) x
        rw [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply]
        exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hH_nn q.val x)
      have hpt (μ : LocallyFiniteMeasure X) :
          (∏ q : I, EReal.exp (-(Ψ μ q.val : EReal)) ^ c q) =
            (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) : ℝ≥0∞) := by
        have hint_sum : ∫ x, f x ∂(μ : Measure X) =
            ∑ q : I, (c q : ℝ) * ∫ x, H q.val x ∂(μ : Measure X) := by
          change ∫ x, (∑ q : I, (c q : ℝ) • H q.val) x ∂(μ : Measure X) = _
          simp_rw [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply]
          rw [integral_finsetSum _ fun q _ ↦ ((H q.val).integrable).smul _]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change ∫ x, (c q : ℝ) * H q.val x ∂(μ : Measure X) = _
          rw [integral_const_mul]
        rw [← exp_neg_integral_eq_expNeg_lintegral μ hf_nn, hint_sum, ← Finset.sum_neg_distrib,
          Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun q _ ↦ (Real.exp_pos _).le)]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hnn_q : 0 ≤ ∫ x, H q.val x ∂(μ : Measure X) := integral_nonneg (hH_nn q.val)
        rw [show -((c q : ℝ) * ∫ x, H q.val x ∂(μ : Measure X)) =
            (c q : ℝ) * (-(∫ x, H q.val x ∂(μ : Measure X))) by ring,
          Real.exp_natCast_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
        congr 1
        dsimp only [Ψ]
        rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
          ENNReal.ofReal_eq_coe_nnreal hnn_q, ← ENNReal.coe_expNeg, ENNReal.expNeg_coe]
        congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simp_rw [hpt]
      have hmeas_int : Measurable (fun μ : LocallyFiniteMeasure X ↦
          (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) : ℝ≥0∞)) :=
        Measure.measurable_expNeg_lintegral LocallyFiniteMeasure.measurable_toMeasure
          f.continuous.measurable.ennreal_ofReal
      rw [lintegral_map hmeas_int hξ₁, lintegral_map hmeas_int hξ₂]
      simpa only [Measure.laplaceFunctional_def] using hlap_enn f hf_nn
    have hmaps : Q₁.map Ψ = Q₂.map Ψ := by
      refine IsProjectiveLimit.unique (P := fun I ↦ Q₁.map (fun μ (q : I) ↦ Ψ μ q.val)) ?_ ?_
      · intro I; rw [Measure.map_map (Finset.measurable_restrict I) hΨ_meas]; rfl
      · intro I; rw [Measure.map_map (Finset.measurable_restrict I) hΨ_meas]; exact (hfin_eq I).symm
    refine ProbabilityMeasure.toMeasure_injective ?_
    change Q₁ = Q₂
    ext B hB
    have hB' : MeasurableSet[MeasurableSpace.comap Ψ inferInstance] B := hborel_eq ▸ hB
    obtain ⟨C, hC, rfl⟩ := hB'
    simpa only [Measure.map_apply hΨ_meas hC] using congrArg (fun R ↦ R C) hmaps

private lemma tendsto_probabilityMeasure_of_isTight_of_subseq
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [FirstCountableTopology (ProbabilityMeasure E)]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)))
    (hsub : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E),
      StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 ν) → ν = μ) :
    Tendsto μs atTop (𝓝 μ) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
  obtain ⟨ψ, hψ_mono, hψ_out⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot_ev)
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet (hTight.subset ?_)
    rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, θ, hθ_mono, hlim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self (ψ k))
  have hν_eq : ν = μ := hsub (ψ ∘ θ) ν (hψ_mono.comp hθ_mono) hlim
  subst hν_eq
  obtain ⟨k, hk⟩ := (hlim.eventually hU_nhds).exists
  exact hψ_out (θ k) hk

/-- **Kallenberg's vague convergence theorem via Laplace functionals**: on an LCSC Hausdorff Borel
space `X`, a sequence of random locally finite measures `ξ_n : Ω_n → LocallyFiniteMeasure X`
converges in distribution in the vague topology to `ξ : Ω → LocallyFiniteMeasure X` if and only if
the Laplace functionals `∫ ω, exp (- ∫ x, f x ∂ξ_n ω) ∂P_n` converge to
`∫ ω, exp (- ∫ x, f x ∂ξ ω) ∂P` for every nonnegative `f : C_c(X, ℝ)`. -/
theorem tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {ξ' : Ω' → LocallyFiniteMeasure X}
    (hξ : ∀ n, Measurable (ξ n)) (hξ' : Measurable ξ') :
    Tendsto
        (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
          ProbabilityMeasure (LocallyFiniteMeasure X)))
        atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ')) ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n)) atTop
          (𝓝 (∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P')) := by
  let μn : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X) :=
    fun n ↦ ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n)
  let μ : ProbabilityMeasure (LocallyFiniteMeasure X) :=
    ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ'
  constructor
  · intro hlim f hf
    let F := laplaceTestBCF hf
    have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
    have hmap_n (n : ℕ) : ∫ ν, F ν ∂(μn n : Measure (LocallyFiniteMeasure X)) =
        ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) :=
      integral_map (hξ n).aemeasurable F.continuous.aestronglyMeasurable
    have hmap_lim : ∫ ν, F ν ∂(μ : Measure (LocallyFiniteMeasure X)) =
        ∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P' :=
      integral_map hξ'.aemeasurable F.continuous.aestronglyMeasurable
    exact hF.congr (fun n ↦ hmap_n n) |>.trans (by rw [hmap_lim])
  · intro hlap
    refine tendsto_probabilityMeasure_of_isTight_of_subseq ?_ ?_
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      by_cases hε_top : ε = ∞
      · refine ⟨∅, isCompact_empty, ?_⟩
        rintro - ⟨n, rfl⟩; simp [hε_top]
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let K := CompactExhaustion.choice X
      have hcut (m : ℕ) : ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K m) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
        obtain ⟨g, hg1, hgcomp, -, hgIcc⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
          (K.isCompact m) isOpen_univ (subset_univ _)
        exact ⟨⟨g, hgcomp⟩, hg1, hgIcc⟩
      choose χ hχ1 hχIcc using hcut
      have hbound (m : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
          (μn n : Measure (LocallyFiniteMeasure X))
            {ν : LocallyFiniteMeasure X | B < ∫ x, χ m x ∂(ν : Measure X)} ≤
              ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := by
        let δ : ℝ := ε.toReal / 2 ^ (m + 1)
        have hδ_pos : 0 < δ := by positivity
        have hscale (t : ℝ) (ν : LocallyFiniteMeasure X) :
            ∫ x, (t • χ m) x ∂(ν : Measure X) = t * ∫ x, χ m x ∂(ν : Measure X) :=
          integral_const_mul t _
        have hlim0 : Tendsto (fun k : ℕ ↦
            ∫ ω, Real.exp (- ((1 / (k + 1 : ℝ)) * ∫ x, χ m x ∂(ξ' ω : Measure X))) ∂P')
            atTop (𝓝 1) := by
          have h1 : (1 : ℝ) = ∫ _ : Ω', (1 : ℝ) ∂P' := by simp
          rw [h1]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun k ↦ ((LocallyFiniteMeasure.continuous_exp_neg_integral
              ((1 / (k + 1 : ℝ)) • χ m)).measurable.comp hξ').aestronglyMeasurable.congr
                (ae_of_all _ fun ω ↦ by
                  dsimp only [Function.comp_apply]; rw [hscale, ← h1]))
            (integrable_const 1)
            (fun k ↦ ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg (by positivity) (integral_nonneg fun x ↦ (hχIcc m x).1))))
            (ae_of_all _ fun ω ↦ by
              have h0 : Tendsto (fun k : ℕ ↦
                  -((1 / (k + 1 : ℝ)) * ∫ x, χ m x ∂(ξ' ω : Measure X))) atTop (𝓝 0) := by
                simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
                  (∫ x, χ m x ∂(ξ' ω : Measure X))).neg
              have hexp0 : Tendsto (fun k : ℕ ↦
                  Real.exp (-((1 / (k + 1 : ℝ)) * ∫ x, χ m x ∂(ξ' ω : Measure X)))) atTop
                    (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp h0
              simpa [Real.exp_zero, ← h1] using hexp0)
        obtain ⟨k, hk⟩ := (hlim0.eventually (lt_mem_nhds (by linarith : 1 - δ / 4 < 1))).exists
        let t : ℝ := 1 / (k + 1 : ℝ)
        have ht_pos : 0 < t := by positivity
        let f : C_c(X, ℝ) := t • χ m
        have hf_nn (x : X) : 0 ≤ f x := mul_nonneg ht_pos.le (hχIcc m x).1
        have hlap_f := hlap f hf_nn
        have hf_eq (ν : LocallyFiniteMeasure X) :
            ∫ x, f x ∂(ν : Measure X) = t * ∫ x, χ m x ∂(ν : Measure X) := hscale t ν
        simp_rw [hf_eq] at hlap_f
        obtain ⟨N, hN⟩ := (hlap_f.eventually (lt_mem_nhds
          (show 1 - δ / 2 < ∫ ω, Real.exp (-(t * ∫ x, χ m x ∂(ξ' ω : Measure X))) ∂P' by
            linarith))).exists_forall_of_atTop
        have hfin_bound (n : ℕ) (_ : n < N) : ∃ R : ℝ, 0 < R ∧
            (μn n : Measure (LocallyFiniteMeasure X))
              {ν : LocallyFiniteMeasure X | R < ∫ x, χ m x ∂(ν : Measure X)} ≤
                ENNReal.ofReal δ := by
          have htail : Tendsto (fun j : ℕ ↦ (μn n : Measure (LocallyFiniteMeasure X))
              {ν : LocallyFiniteMeasure X | (j : ℝ) < ∫ x, χ m x ∂(ν : Measure X)})
              atTop (𝓝 0) := by
            have hinter : (⋂ j : ℕ, {ν : LocallyFiniteMeasure X |
                (j : ℝ) < ∫ x, χ m x ∂(ν : Measure X)}) = ∅ := by
              ext ν; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false,
                not_forall, not_lt]; exact exists_nat_ge _
            have h1 := tendsto_measure_iInter_atTop (μ := (μn n : Measure (LocallyFiniteMeasure X)))
              (fun j ↦ (isOpen_lt continuous_const
                (LocallyFiniteMeasure.continuous_integral (χ m))).measurableSet.nullMeasurableSet)
              (fun a b hab ν hν ↦ lt_of_le_of_lt (Nat.cast_le.mpr hab) hν)
              ⟨0, measure_ne_top _ _⟩
            rwa [hinter, measure_empty] at h1
          obtain ⟨j, hj⟩ := (htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
          refine ⟨(j : ℝ) + 1, by positivity, (measure_mono fun ν hν ↦ ?_).trans hj.le⟩
          exact lt_trans (show (j : ℝ) < (j : ℝ) + 1 by linarith) hν
        let Rfin : ℕ → ℝ := fun n ↦ if h : n < N then (hfin_bound n h).choose else 0
        let B : ℝ := max (1 / t) (∑ n ∈ Finset.range N, Rfin n)
        refine ⟨B, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
        by_cases hn : n < N
        · have hR_le_B : Rfin n ≤ B := (Finset.single_le_sum (fun j _ ↦ by
              dsimp only [Rfin]; split_ifs with hj
              · exact (hfin_bound j hj).choose_spec.1.le
              · exact le_rfl) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
          have hspec := (hfin_bound n hn).choose_spec.2
          rw [← show Rfin n = (hfin_bound n hn).choose from dite_eq_left hn] at hspec
          exact (measure_mono fun ν hν ↦ lt_of_le_of_lt hR_le_B hν).trans hspec
        · have hlap_n := hN n (not_lt.mp hn)
          let E : Set (LocallyFiniteMeasure X) :=
            {ν : LocallyFiniteMeasure X | B < ∫ x, χ m x ∂(ν : Measure X)}
          have hE_meas : MeasurableSet E :=
            (isOpen_lt continuous_const
              (LocallyFiniteMeasure.continuous_integral (χ m))).measurableSet
          have hexp_int : Integrable
              (fun ω ↦ Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X)))) (P n) := by
            simpa only [hf_eq] using integrable_laplace_test (hξ n) hf_nn
          have hmarkov : (1 / 2 : ℝ) * (μn n : Measure (LocallyFiniteMeasure X)).real E ≤
              ∫ ω, (1 - Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X)))) ∂(P n) := by
            have hE_pre : (μn n : Measure (LocallyFiniteMeasure X)).real E =
                (P n).real (ξ n ⁻¹' E) := by
              change ((P n).map (ξ n) E).toReal = ((P n) (ξ n ⁻¹' E)).toReal
              rw [Measure.map_apply (hξ n) hE_meas]
            rw [hE_pre, show (1 / 2 : ℝ) * (P n).real (ξ n ⁻¹' E) =
                ∫ ω, (ξ n ⁻¹' E).indicator (fun _ ↦ (1 / 2 : ℝ)) ω ∂(P n) by
              rw [integral_indicator (hξ n hE_meas), setIntegral_const, smul_eq_mul, mul_comm]]
            refine integral_mono ((integrable_const (1 / 2 : ℝ)).indicator (hξ n hE_meas))
              ((integrable_const 1).sub hexp_int) fun ω ↦ ?_
            by_cases hω : ω ∈ ξ n ⁻¹' E
            · simp only [hω, indicator_of_mem]
              have h1_lt : 1 < t * ∫ x, χ m x ∂(ξ n ω : Measure X) := by
                have := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_left _ _) hω) ht_pos
                rwa [mul_one_div_cancel ht_pos.ne'] at this
              have hexp_le : Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X))) ≤ 1 / 2 :=
                (Real.exp_le_exp.mpr
                  (by linarith : -(t * ∫ x, χ m x ∂(ξ n ω : Measure X)) ≤ -1)).trans <| by
                    rw [Real.exp_neg]
                    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
                      (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans (by norm_num)
              linarith
            · simp only [hω, not_false_eq_true, indicator_of_notMem]
              have hexp1 : Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                  (mul_nonneg ht_pos.le (integral_nonneg fun x ↦ (hχIcc m x).1)))
              linarith
          have hrhs_eq :
              ∫ ω, (1 - Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X)))) ∂(P n) =
                1 - ∫ ω, Real.exp (-(t * ∫ x, χ m x ∂(ξ n ω : Measure X))) ∂(P n) := by
            rw [integral_sub (integrable_const 1) hexp_int, integral_const]; simp
          have hreal_le : (μn n : Measure (LocallyFiniteMeasure X)).real E ≤ δ := by linarith
          rw [← ENNReal.ofReal_toReal (measure_ne_top (μn n : Measure (LocallyFiniteMeasure X)) E)]
          exact ENNReal.ofReal_le_ofReal hreal_le
      choose B _ hB_le using hbound
      let C : Set (LocallyFiniteMeasure X) :=
        {ν : LocallyFiniteMeasure X | ∀ m, ∫ x, χ m x ∂(ν : Measure X) ≤ B m}
      refine ⟨C, LocallyFiniteMeasure.isCompact_setOf_forall_integral_le K
        (fun m x ↦ (hχIcc m x).1) hχ1 B, ?_⟩
      rintro - ⟨n, rfl⟩
      have hcompl_eq : Cᶜ = ⋃ m : ℕ,
          {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)} := by
        ext ν; simp [C]
      rw [hcompl_eq]
      calc (μn n : Measure (LocallyFiniteMeasure X))
            (⋃ m : ℕ, {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)})
          ≤ ∑' m : ℕ, (μn n : Measure (LocallyFiniteMeasure X))
              {ν : LocallyFiniteMeasure X | B m < ∫ x, χ m x ∂(ν : Measure X)} :=
            measure_iUnion_le _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) :=
            tsum_le_tsum fun m ↦ hB_le m n
        _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 / 2 ^ m) := by
            have heq (m : ℕ) : ε.toReal / 2 ^ (m + 1) = ε.toReal / 2 / 2 ^ m := by
              rw [pow_succ', div_div]
            simp_rw [heq]
            exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
              (summable_geometric_two' ε.toReal)).symm
        _ = ε := by rw [tsum_geometric_two', ENNReal.ofReal_toReal hε_top]
    · intro φ ν hφ_mono hφ_lim
      have hν_eq : ν = ProbabilityMeasure.map ⟨(ν : Measure (LocallyFiniteMeasure X)), ν.prop⟩ id :=
        ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
      rw [hν_eq]
      refine (probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
        measurable_id hξ').mpr fun f hf ↦ ?_
      let F := laplaceTestBCF hf
      have hsub1 : Tendsto (fun k ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ (φ k) ω : Measure X)) ∂(P (φ k)))
          atTop (𝓝 (∫ η, Real.exp (- ∫ x, f x ∂(η : Measure X))
            ∂(ν : Measure (LocallyFiniteMeasure X)))) := by
        have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) F
        have hmap_k (k : ℕ) : ∫ η, F η ∂(μn (φ k) : Measure (LocallyFiniteMeasure X)) =
            ∫ ω, Real.exp (- ∫ x, f x ∂(ξ (φ k) ω : Measure X)) ∂(P (φ k)) :=
          integral_map (hξ (φ k)).aemeasurable F.continuous.aestronglyMeasurable
        exact hF.congr fun k ↦ hmap_k k
      have hsub2 : Tendsto (fun k ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ (φ k) ω : Measure X)) ∂(P (φ k)))
          atTop (𝓝 (∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P')) :=
        (hlap f hf).comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique hsub1 hsub2

/-! ### Dense-test approximation criterion for Laplace convergence -/

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := fun u v hu huv ↦ by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]
    rw [hfac]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 b a hb hba

private lemma abs_laplace_sub_le_of_lintegral_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {η : Ω₀ → LocallyFiniteMeasure X} (hη : Measurable η)
    {K : Set X} (hK : IsCompact K) {C : ℝ≥0}
    (hC : ∫⁻ ω, (η ω : Measure X) K ∂Q ≤ C)
    {f g : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {ε : ℝ} (hε : 0 < ε) (hfs : tsupport f ⊆ K) (hgs : tsupport g ⊆ K)
    (hfg : ∀ x, |f x - g x| ≤ ε) :
    |∫ ω, Real.exp (- ∫ x, f x ∂(η ω : Measure X)) ∂Q -
      ∫ ω, Real.exp (- ∫ x, g x ∂(η ω : Measure X)) ∂Q| ≤ ε * C := by
  have hint_f := integrable_laplace_test (P := Q) hη hf
  have hint_g := integrable_laplace_test (P := Q) hη hg
  have hmeas_K : Measurable (fun ω ↦ (η ω : Measure X).real K) :=
    ((Measure.measurable_coe hK.isClosed.measurableSet).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp hη)).ennreal_toReal
  have hint_K : Integrable (fun ω ↦ (η ω : Measure X).real K) Q := by
    refine ⟨hmeas_K.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono fun ω ↦ ?_).trans_lt (hC.trans_lt ENNReal.coe_lt_top)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
  have hint_K_le : ∫ ω, (η ω : Measure X).real K ∂Q ≤ (C : ℝ) := by
    have h1 : ENNReal.ofReal (∫ ω, (η ω : Measure X).real K ∂Q) ≤ (C : ℝ≥0∞) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ fun _ ↦ measureReal_nonneg)]
      refine (lintegral_mono fun ω ↦ ?_).trans hC
      rw [Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C)).mp (by simpa using h1)
  rw [← integral_sub hint_f hint_g]
  calc |∫ ω, (Real.exp (- ∫ x, f x ∂(η ω : Measure X)) -
          Real.exp (- ∫ x, g x ∂(η ω : Measure X))) ∂Q|
      ≤ ∫ ω, |Real.exp (- ∫ x, f x ∂(η ω : Measure X)) -
          Real.exp (- ∫ x, g x ∂(η ω : Measure X))| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ε * (η ω : Measure X).real K ∂Q := by
        refine integral_mono (hint_f.sub hint_g).norm (hint_K.const_mul ε) fun ω ↦ ?_
        calc |Real.exp (- ∫ x, f x ∂(η ω : Measure X)) -
                Real.exp (- ∫ x, g x ∂(η ω : Measure X))|
            ≤ |∫ x, f x ∂(η ω : Measure X) - ∫ x, g x ∂(η ω : Measure X)| :=
              abs_exp_neg_sub_exp_neg_le (integral_nonneg hf) (integral_nonneg hg)
          _ ≤ ε * (η ω : Measure X).real K :=
              LocallyFiniteMeasure.integral_abs_sub_le_of_tsupport_subset hK hfs hgs hfg
    _ = ε * ∫ ω, (η ω : Measure X).real K ∂Q := integral_const_mul _ _
    _ ≤ ε * C := mul_le_mul_of_nonneg_left hint_K_le hε.le

/-- **Dense-test approximation for Laplace functionals**: if every nonnegative `f : C_c(X, ℝ)`
admits a compact set `K ⊇ tsupport f` inside which functions in `𝒟 ⊆ {g : C_c(X, ℝ) | g ≥ 0}`
approximate `f` uniformly, the expected compact masses `∫⁻ ω, ξ_n ω K ∂P_n` and
`∫⁻ ω, ξ' ω K ∂P'` are bounded for every compact `K`, and the Laplace functionals converge on `𝒟`,
then the Laplace functionals converge on all nonnegative `f : C_c(X, ℝ)`. -/
theorem tendsto_laplace_of_dense_of_bdd_expected_compact
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {ξ' : Ω' → LocallyFiniteMeasure X}
    (hξ : ∀ n, Measurable (ξ n)) (hξ' : Measurable ξ')
    {𝒟 : Set C_c(X, ℝ)} (h𝒟_nn : ∀ g ∈ 𝒟, ∀ x, 0 ≤ g x)
    (h𝒟_dense : ∀ (f : C_c(X, ℝ)), (∀ x, 0 ≤ f x) →
      ∃ K : Set X, IsCompact K ∧ tsupport f ⊆ K ∧
        ∀ ε > 0, ∃ g ∈ 𝒟, tsupport g ⊆ K ∧ ∀ x, |f x - g x| ≤ ε)
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ n in atTop, ∫⁻ ω, (ξ n ω : Measure X) K ∂(P n) ≤ C) ∧
      ∫⁻ ω, (ξ' ω : Measure X) K ∂P' ≤ C)
    (hlap : ∀ g ∈ 𝒟,
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n)) atTop
        (𝓝 (∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P'))) :
    ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n)) atTop
        (𝓝 (∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P')) := by
  intro f hf
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨K, hK, hfs, happrox⟩ := h𝒟_dense f hf
  obtain ⟨C, hCn, hC'⟩ := hbdd K hK
  let M : ℝ := (C : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := δ / (3 * M)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨g, hg𝒟, hgs, hfg⟩ := happrox ε hε_pos
  have hg_nn : ∀ x, 0 ≤ g x := h𝒟_nn g hg𝒟
  have hg_ev := Metric.tendsto_nhds.mp (hlap g hg𝒟) (δ / 3) (by positivity)
  filter_upwards [hCn, hg_ev] with n hC_n hgn
  rw [Real.dist_eq] at hgn ⊢
  have he_n := abs_laplace_sub_le_of_lintegral_le (hξ n) hK hC_n hf hg_nn hε_pos hfs hgs hfg
  have he' := abs_laplace_sub_le_of_lintegral_le hξ' hK hC' hf hg_nn hε_pos hfs hgs hfg
  have hεC : ε * C < δ / 3 := by
    have hCM : (C : ℝ) < M := by dsimp only [M]; linarith
    calc ε * C < ε * M := mul_lt_mul_of_pos_left hCM hε_pos
      _ = δ / 3 := by dsimp only [ε]; field_simp
  calc |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P'|
      ≤ |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n)| +
        |∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P'| := abs_sub_le _ _ _
    _ ≤ |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n)| +
        (|∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P'| +
        |∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P' -
          ∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P'|) := by
        gcongr; exact abs_sub_le _ _ _
    _ = |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n)| +
        (|∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n) -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P'| +
        |∫ ω, Real.exp (- ∫ x, f x ∂(ξ' ω : Measure X)) ∂P' -
          ∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P'|) := by
        rw [abs_sub_comm (∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P')]
    _ < δ := by linarith

/-- **Vague convergence from dense Laplace convergence and bounded compact intensities**: combining
`tendsto_laplace_of_dense_of_bdd_expected_compact` with Kallenberg's convergence theorem yields
weak convergence of random locally finite measures in `ProbabilityMeasure (LocallyFiniteMeasure X)`
from Laplace convergence on a locally uniformly dense nonnegative test class `𝒟 ⊆ C_c(X, ℝ)`. -/
theorem tendsto_probabilityMeasure_map_of_dense_laplace_of_bdd_expected_compact
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} {ξ' : Ω' → LocallyFiniteMeasure X}
    (hξ : ∀ n, Measurable (ξ n)) (hξ' : Measurable ξ')
    {𝒟 : Set C_c(X, ℝ)} (h𝒟_nn : ∀ g ∈ 𝒟, ∀ x, 0 ≤ g x)
    (h𝒟_dense : ∀ (f : C_c(X, ℝ)), (∀ x, 0 ≤ f x) →
      ∃ K : Set X, IsCompact K ∧ tsupport f ⊆ K ∧
        ∀ ε > 0, ∃ g ∈ 𝒟, tsupport g ⊆ K ∧ ∀ x, |f x - g x| ≤ ε)
    (hbdd : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0,
      (∀ᶠ n in atTop, ∫⁻ ω, (ξ n ω : Measure X) K ∂(P n) ≤ C) ∧
      ∫⁻ ω, (ξ' ω : Measure X) K ∂P' ≤ C)
    (hlap : ∀ g ∈ 𝒟,
      Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, g x ∂(ξ n ω : Measure X)) ∂(P n)) atTop
        (𝓝 (∫ ω, Real.exp (- ∫ x, g x ∂(ξ' ω : Measure X)) ∂P'))) :
    Tendsto
        (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
          ProbabilityMeasure (LocallyFiniteMeasure X)))
        atTop (𝓝 (ProbabilityMeasure.map ⟨P', inferInstance⟩ ξ')) :=
  (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported hξ hξ').mpr
    (tendsto_laplace_of_dense_of_bdd_expected_compact hξ hξ' h𝒟_nn h𝒟_dense hbdd hlap)

end Kallenberg

end ProbabilityTheory
