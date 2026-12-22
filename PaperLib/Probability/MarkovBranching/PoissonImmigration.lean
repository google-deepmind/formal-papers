module

public import PaperLib.Probability.MarkovBranching.GeneratingFunction
public import PaperLib.Probability.MarkovBranching.Tree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.PointProcess.SubgraphCoupling.TotalVariation
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Markov Branching Processes with Non-Homogeneous Poisson Immigration

Constructs the marked Poisson random measure representation of a continuous-time Markov branching
process with non-homogeneous Poisson immigration (MBPNPI), proves almost-sure non-explosion even
when the batch-size distribution has infinite mean, and establishes the Sevastyanov--Yanev
probability generating function identity $\Phi(t; s) = \exp(-I(t; s))$ together with conditional
generating functions and Laplace transforms.

## Main declarations

- `ProbabilityTheory.ImmigrationMark`, `ProbabilityTheory.immigrationTreeSeqMeasure`,
  `ProbabilityTheory.immigrationBatchLaw`, `ProbabilityTheory.immigrationTimeIntensity`,
  `ProbabilityTheory.sigmaFinite_immigrationTimeIntensity`,
  `ProbabilityTheory.immigrationIntensity`, `ProbabilityTheory.sigmaFinite_immigrationIntensity`.
- `ProbabilityTheory.immigrationResponseENN`, `ProbabilityTheory.measurable_immigrationResponseENN`,
  `ProbabilityTheory.immigrationBranchingCountENN`,
  `ProbabilityTheory.measurable_immigrationBranchingCountENN`,
  `ProbabilityTheory.immigrationBranchingCount`,
  `ProbabilityTheory.measurable_immigrationBranchingCount`.
- `ProbabilityTheory.ae_lt_top_immigrationBranchingCountENN`,
  `ProbabilityTheory.ae_natCast_immigrationBranchingCount`.
- `ProbabilityTheory.branchingImmigrationQ`, `ProbabilityTheory.branchingImmigrationI`,
  `ProbabilityTheory.immigrationPGF`.
- `ProbabilityTheory.pgf_immigrationBranchingCount_eq`,
  `ProbabilityTheory.prob_pos_immigrationBranchingCount_eq`,
  `ProbabilityTheory.condPGF_immigrationBranchingCount_eq`,
  `ProbabilityTheory.laplace_immigrationBranchingCount_eq`,
  `ProbabilityTheory.condLaplace_immigrationBranchingCount_eq`.

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Marked Poisson Intensity Space and Population Count -/

section MarkedPoissonProcess

/-- Marked immigration point `(u, k, ξ)` recording arrival time `u`, batch size `k`, and i.i.d.
descendant branching trees `ξ`. -/
abbrev ImmigrationMark : Type := ℝ × ℕ × (ℕ → ContinuousBranchingSample)

/-- Countable product probability measure on sequences of independent continuous-time branching
trees. -/
@[expose] def immigrationTreeSeqMeasure (μ : ℝ) (ν : PMF ℕ) :
    Measure (ℕ → ContinuousBranchingSample) :=
  Measure.infinitePi fun _ : ℕ ↦ continuousBranchingMeasure μ ν

/-- Definitional unfolding of `ProbabilityTheory.immigrationTreeSeqMeasure`. -/
theorem immigrationTreeSeqMeasure_def (μ : ℝ) (ν : PMF ℕ) :
    immigrationTreeSeqMeasure μ ν =
      Measure.infinitePi fun _ : ℕ ↦ continuousBranchingMeasure μ ν :=
  rfl

/-- When $\mu > 0$, `ProbabilityTheory.immigrationTreeSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasureImmigrationTreeSeqMeasure (μ : ℝ) [Fact (0 < μ)] (ν : PMF ℕ) :
    IsProbabilityMeasure (immigrationTreeSeqMeasure μ ν) := by
  have := isProbabilityMeasure_continuousBranchingMeasure (Fact.out : 0 < μ) ν
  rw [immigrationTreeSeqMeasure_def]; infer_instance

/-- When $\mu > 0$, `ProbabilityTheory.immigrationTreeSeqMeasure` is a probability measure. -/
theorem isProbabilityMeasure_immigrationTreeSeqMeasure {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) :
    IsProbabilityMeasure (immigrationTreeSeqMeasure μ ν) :=
  let _ : Fact (0 < μ) := ⟨hμ⟩; inferInstance

/-- Joint mark probability measure $\eta \otimes \mathbb{P}_{\mu, \nu}^{\otimes \mathbb{N}}$
governing batch sizes and descendant trees at each immigration event. -/
@[expose] def immigrationBatchLaw (μ : ℝ) (ν η : PMF ℕ) :
    Measure (ℕ × (ℕ → ContinuousBranchingSample)) :=
  η.toMeasure.prod (immigrationTreeSeqMeasure μ ν)

/-- Definitional unfolding of `ProbabilityTheory.immigrationBatchLaw`. -/
theorem immigrationBatchLaw_def (μ : ℝ) (ν η : PMF ℕ) :
    immigrationBatchLaw μ ν η = η.toMeasure.prod (immigrationTreeSeqMeasure μ ν) := rfl

/-- When $\mu > 0$, `ProbabilityTheory.immigrationBatchLaw` is a probability measure. -/
instance instIsProbabilityMeasureImmigrationBatchLaw (μ : ℝ) [Fact (0 < μ)] (ν η : PMF ℕ) :
    IsProbabilityMeasure (immigrationBatchLaw μ ν η) := by
  have := isProbabilityMeasure_immigrationTreeSeqMeasure (Fact.out : 0 < μ) ν
  rw [immigrationBatchLaw_def]; infer_instance

/-- When $\mu > 0$, `ProbabilityTheory.immigrationBatchLaw` is a probability measure. -/
theorem isProbabilityMeasure_immigrationBatchLaw {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ) :
    IsProbabilityMeasure (immigrationBatchLaw μ ν η) :=
  let _ : Fact (0 < μ) := ⟨hμ⟩; inferInstance

/-- Inhomogeneous temporal arrival intensity measure $\mathbf{1}_{[0, \infty)}(u) r(u)\,\mathrm{d}u$
on $\mathbb{R}$. -/
@[expose] def immigrationTimeIntensity (r : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (r u)

/-- Definitional unfolding of `ProbabilityTheory.immigrationTimeIntensity`. -/
theorem immigrationTimeIntensity_def (r : ℝ → ℝ) :
    immigrationTimeIntensity r =
      (volume.restrict (Ici (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (r u) :=
  rfl

/-- For any Borel measurable function $r$, `ProbabilityTheory.immigrationTimeIntensity` $r$ is
$\sigma$-finite. -/
theorem sigmaFinite_immigrationTimeIntensity {r : ℝ → ℝ} (hr : Measurable r) :
    SigmaFinite (immigrationTimeIntensity r) :=
  TauCeti.Probability.sigmaFinite_withDensity_ofReal (volume.restrict (Ici (0 : ℝ))) hr

/-- Evaluation of `ProbabilityTheory.immigrationTimeIntensity` on $(0, t]$ for $t \ge 0$. -/
theorem immigrationTimeIntensity_Ioc_eq {r : ℝ → ℝ}
    (hr_loc : LocallyIntegrableOn r (Ici 0) volume) (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    {t : ℝ} (ht : 0 ≤ t) :
    immigrationTimeIntensity r (Ioc 0 t) = ENNReal.ofReal (∫ u in (0 : ℝ)..t, r u) := by
  rw [immigrationTimeIntensity_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self),
    intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal
      ((hr_loc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hr_nn u hu.1.le)]

/-- Marked Poisson intensity measure on $\mathbb{R} \times \mathbb{N} \times
\Omega_{\mathrm{tree}}^{\mathbb{N}}$. -/
@[expose] def immigrationIntensity (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) : Measure ImmigrationMark :=
  (immigrationTimeIntensity r).prod (immigrationBatchLaw μ ν η)

/-- Definitional unfolding of `ProbabilityTheory.immigrationIntensity`. -/
theorem immigrationIntensity_def (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) :
    immigrationIntensity μ ν η r = (immigrationTimeIntensity r).prod (immigrationBatchLaw μ ν η) :=
  rfl

/-- For $\mu > 0$ and measurable $r$, `ProbabilityTheory.immigrationIntensity` is
$\sigma$-finite. -/
theorem sigmaFinite_immigrationIntensity {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    {r : ℝ → ℝ} (hr : Measurable r) :
    SigmaFinite (immigrationIntensity μ ν η r) := by
  have := sigmaFinite_immigrationTimeIntensity hr
  have := isProbabilityMeasure_immigrationBatchLaw hμ ν η
  rw [immigrationIntensity_def]; infer_instance

/-- Extended-natural response $\mathbf{1}_{(0, t]}(u) \sum_{j = 0}^{k - 1} Z_\infty(t - u, \xi_j)$
of a single marked immigration point at time $t$. -/
@[expose] def immigrationResponseENN (t : ℝ) (p : ImmigrationMark) : ℕ∞ :=
  if p.1 ∈ Ioc 0 t then
    ∑ j ∈ Finset.range p.2.1, continuousBranchingCountENN (t - p.1) (p.2.2 j)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.immigrationResponseENN`. -/
theorem immigrationResponseENN_def (t : ℝ) (p : ImmigrationMark) :
    immigrationResponseENN t p =
      if p.1 ∈ Ioc 0 t then
        ∑ j ∈ Finset.range p.2.1, continuousBranchingCountENN (t - p.1) (p.2.2 j)
      else 0 :=
  rfl

/-- Points arriving outside $(0, t]$ contribute zero to
`ProbabilityTheory.immigrationResponseENN`. -/
@[simp, grind =] theorem immigrationResponseENN_of_notMem {t : ℝ} {p : ImmigrationMark}
    (hp : p.1 ∉ Ioc 0 t) : immigrationResponseENN t p = 0 :=
  ite_eq_right hp

private lemma measurable_enat_of_toENNReal {X : Type*} [MeasurableSpace X] {f : X → ℕ∞}
    (hf : Measurable (fun x ↦ ENat.toENNReal (f x))) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = (fun x ↦ ENat.toENNReal (f x)) ⁻¹' (ENat.toENNReal '' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨f x, hx, rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦ ENat.toENNReal_inj.mp hy_eq ▸ hy⟩
  rw [hpre]
  exact hf ((Set.to_countable s).image ENat.toENNReal).measurableSet

/-- Measurability of `ProbabilityTheory.immigrationResponseENN` $t$ on `ImmigrationMark`. -/
@[fun_prop] theorem measurable_immigrationResponseENN (t : ℝ) :
    Measurable (immigrationResponseENN t) := by
  have hcast : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  have hS : MeasurableSet {p : ImmigrationMark | p.1 ∈ Set.Ioc 0 t} :=
    measurable_fst measurableSet_Ioc
  let toENNAddHom : ℕ∞ →+ ℝ≥0∞ :=
    { toFun := ENat.toENNReal
      map_zero' := ENat.toENNReal_zero
      map_add' := ENat.toENNReal_add }
  have h_toENN_sum : ∀ (S : Finset ℕ) (g : ℕ → ℕ∞),
      ENat.toENNReal (∑ j ∈ S, g j) = ∑ j ∈ S, ENat.toENNReal (g j) :=
    fun S g ↦ map_sum toENNAddHom g S
  refine measurable_enat_of_toENNReal ?_
  intro s hs
  have h_term : ∀ k : ℕ, Measurable (fun p : ImmigrationMark ↦
      if p.1 ∈ Set.Ioc 0 t then
        ∑ j ∈ Finset.range k,
          ENat.toENNReal (continuousBranchingCountENN (t - p.1) (p.2.2 j))
      else 0) := fun k ↦ by
    refine Measurable.ite hS ?_ measurable_const
    exact Finset.measurable_sum (Finset.range k) fun j _ ↦
      hcast.comp (measurable_uncurry_continuousBranchingCountENN.comp
        ((measurable_const.sub measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd.snd)))
  have h_pre : (fun p : ImmigrationMark ↦ ENat.toENNReal (immigrationResponseENN t p)) ⁻¹' s =
      ⋃ k : ℕ, {p : ImmigrationMark | p.2.1 = k} ∩
        ((fun p : ImmigrationMark ↦
          if p.1 ∈ Set.Ioc 0 t then
            ∑ j ∈ Finset.range k,
              ENat.toENNReal (continuousBranchingCountENN (t - p.1) (p.2.2 j))
          else 0) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      immigrationResponseENN_def]
    constructor
    · intro hp
      refine ⟨p.2.1, rfl, ?_⟩
      split_ifs at hp ⊢
      · rwa [← h_toENN_sum]
      · simpa using hp
    · rintro ⟨k, rfl, hp⟩
      split_ifs at hp ⊢
      · rwa [h_toENN_sum]
      · simpa using hp
  rw [h_pre]
  exact MeasurableSet.iUnion fun k ↦
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (h_term k hs)

/-- Extended-real population count $Y_\infty(t, M) = \int \phi_t\,\mathrm{d}M$ of a marked point
measure $M$ at time $t$. -/
@[expose] def immigrationBranchingCountENN (t : ℝ) (M : Measure ImmigrationMark) : ℝ≥0∞ :=
  ∫⁻ p, ENat.toENNReal (immigrationResponseENN t p) ∂M

/-- Definitional unfolding of `ProbabilityTheory.immigrationBranchingCountENN`. -/
theorem immigrationBranchingCountENN_def (t : ℝ) (M : Measure ImmigrationMark) :
    immigrationBranchingCountENN t M = ∫⁻ p, ENat.toENNReal (immigrationResponseENN t p) ∂M := rfl

/-- Measurability of `ProbabilityTheory.immigrationBranchingCountENN` $t$ with respect to the
Giry measurable structure on measures. -/
@[fun_prop] theorem measurable_immigrationBranchingCountENN (t : ℝ) :
    Measurable (immigrationBranchingCountENN t) :=
  Measure.measurable_lintegral ((measurable_of_countable (ENat.toENNReal : ℕ∞ → ℝ≥0∞)).comp
    (measurable_immigrationResponseENN t))

/-- For non-positive times $t \le 0$, `ProbabilityTheory.immigrationBranchingCountENN` vanishes. -/
@[simp, grind =] theorem immigrationBranchingCountENN_of_nonpos {t : ℝ} (ht : t ≤ 0)
    (M : Measure ImmigrationMark) : immigrationBranchingCountENN t M = 0 := by
  simp [immigrationBranchingCountENN_def, Set.Ioc_eq_empty ht.not_gt]

/-- Natural-number MBPNPI population size
$Y(t, M) = \lfloor Y_\infty(t, M).\mathrm{toReal} \rfloor$. -/
@[expose] def immigrationBranchingCount (t : ℝ) (M : Measure ImmigrationMark) : ℕ :=
  Nat.floor (immigrationBranchingCountENN t M).toReal

/-- Definitional unfolding of `ProbabilityTheory.immigrationBranchingCount`. -/
theorem immigrationBranchingCount_def (t : ℝ) (M : Measure ImmigrationMark) :
    immigrationBranchingCount t M = Nat.floor (immigrationBranchingCountENN t M).toReal := rfl

/-- Measurability of `ProbabilityTheory.immigrationBranchingCount` $t$. -/
@[fun_prop] theorem measurable_immigrationBranchingCount (t : ℝ) :
    Measurable (immigrationBranchingCount t) :=
  (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
    (ENNReal.measurable_toReal.comp (measurable_immigrationBranchingCountENN t))

/-- For non-positive times $t \le 0$, `ProbabilityTheory.immigrationBranchingCount` vanishes. -/
@[simp, grind =] theorem immigrationBranchingCount_of_nonpos {t : ℝ} (ht : t ≤ 0)
    (M : Measure ImmigrationMark) : immigrationBranchingCount t M = 0 := by
  simp [immigrationBranchingCount_def, ht]

end MarkedPoissonProcess

/-! ### 2. Non-Explosion and Sevastyanov--Yanev Generating Functional Identity -/

section GeneratingFunctional

private lemma lintegral_natCast_eq_toNat_of_isIntegerValued {X : Type*} [MeasurableSpace X]
    {M : Measure X} (hM : M.IsIntegerValued) {f : X → ℕ∞} (hf : Measurable f)
    (hlt : (∫⁻ x, ENat.toENNReal (f x) ∂M) < ∞) :
    ((Nat.floor (∫⁻ x, ENat.toENNReal (f x) ∂M).toReal : ℕ) : ℝ≥0∞) =
      ∫⁻ x, ENat.toENNReal (f x) ∂M := by
  set ρ : Measure ℕ∞ := M.map f
  have hρ : ρ.IsIntegerValued := hM.map
  have hcast : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  have hlint : (∫⁻ x, ENat.toENNReal (f x) ∂M) = ∫⁻ k : ℕ∞, ENat.toENNReal k ∂ρ :=
    (lintegral_map hcast hf).symm
  rw [hlint] at hlt ⊢
  have htop0 : ρ {⊤} = 0 := by
    by_contra hne
    have h1 : (1 : ℝ≥0∞) ≤ ρ {⊤} := hρ.one_le_apply hne
    have hle : (⊤ : ℝ≥0∞) ≤ ∫⁻ k : ℕ∞, ENat.toENNReal k ∂ρ := by
      have hge := mul_meas_ge_le_lintegral (μ := ρ) hcast ⊤
      have hsub : {⊤} ⊆ {k : ℕ∞ | (⊤ : ℝ≥0∞) ≤ ENat.toENNReal k} := by
        intro k hk; simp only [Set.mem_singleton_iff] at hk; subst hk; simp
      calc (⊤ : ℝ≥0∞) = ⊤ * 1 := by simp
        _ ≤ ⊤ * ρ {⊤} := mul_le_mul_right h1 ⊤
        _ ≤ ⊤ * ρ {k : ℕ∞ | (⊤ : ℝ≥0∞) ≤ ENat.toENNReal k} :=
            mul_le_mul_right (measure_mono hsub) ⊤
        _ ≤ ∫⁻ k : ℕ∞, ENat.toENNReal k ∂ρ := hge
    exact hlt.not_ge hle
  have huniv : (⋃ n : ℕ, ({(n : ℕ∞)} : Set ℕ∞)) = ({⊤} : Set ℕ∞)ᶜ := by
    ext k; cases k <;> simp
  have h_eq_tsum : (∫⁻ k : ℕ∞, ENat.toENNReal k ∂ρ) = ∑' n : ℕ, (n : ℝ≥0∞) * ρ {(n : ℕ∞)} := by
    rw [← lintegral_add_compl (fun k : ℕ∞ ↦ ENat.toENNReal k) (measurableSet_singleton ⊤),
      lintegral_singleton, ENat.toENNReal_top, htop0, mul_zero, zero_add, ← huniv,
      lintegral_iUnion (fun n : ℕ ↦ measurableSet_singleton (n : ℕ∞))
        (fun m n hmn ↦ Set.disjoint_singleton.mpr (Nat.cast_injective.ne hmn))]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_singleton, ENat.toENNReal_coe]
  rw [h_eq_tsum] at hlt ⊢
  let S : Set ℕ := {n : ℕ | 1 ≤ (n : ℝ≥0∞) * ρ {(n : ℕ∞)}}
  have hS_fin : S.Finite := ENNReal.finite_const_le_of_tsum_ne_top hlt.ne one_ne_zero
  have h_sum_eq : (∑' n : ℕ, (n : ℝ≥0∞) * ρ {(n : ℕ∞)}) =
      ∑ n ∈ hS_fin.toFinset, (n : ℝ≥0∞) * ρ {(n : ℕ∞)} := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Set.Finite.mem_toFinset] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hρn0 : ρ {(n : ℕ∞)} = 0 := by
        by_contra hne
        exact hn (one_le_mul (by exact_mod_cast Nat.pos_of_ne_zero hn0) (hρ.one_le_apply hne))
      simp [hρn0]
  have h_nat : ∀ n ∈ hS_fin.toFinset, ∃ m : ℕ, ρ {(n : ℕ∞)} = m := fun n hn ↦ by
    rw [Set.Finite.mem_toFinset] at hn
    have hlt_n : (n : ℝ≥0∞) * ρ {(n : ℕ∞)} < ∞ := (le_tsum _ n).trans_lt hlt
    have hn0 : n ≠ 0 := by rintro rfl; simp [S] at hn
    have hρ_lt : ρ {(n : ℕ∞)} < ∞ := by
      by_contra! htop
      rw [top_le_iff.mp htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hn0)] at hlt_n
      exact lt_irrefl ∞ hlt_n
    exact hρ.exists_eq_natCast (measurableSet_singleton (n : ℕ∞)) hρ_lt
  choose m hm using h_nat
  have h_fin_eq : (∑ n ∈ hS_fin.toFinset, (n : ℝ≥0∞) * ρ {(n : ℕ∞)}) =
      ((∑ n ∈ hS_fin.toFinset.attach, n.val * m n.val n.property : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_sum, ← Finset.sum_attach hS_fin.toFinset]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hm n.val n.property, Nat.cast_mul]
  rw [h_sum_eq, h_fin_eq, ENNReal.toReal_natCast, Nat.floor_natCast]

private noncomputable def pgfParam (s : ℝ) : ℝ≥0∞ :=
  if s ≤ 0 then ∞ else ENNReal.ofReal (-Real.log s)

private lemma coe_expNeg_pgfParam_mul_natCast {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (ENNReal.expNeg (pgfParam s * n) : ℝ≥0∞) = ENNReal.ofReal (s ^ n) := by
  rw [ENNReal.expNeg_mul_natCast, ENNReal.coe_pow]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [pgfParam]
  · have hpos : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs.2)
    rw [pgfParam, ite_eq_right hs0.not_ge, ENNReal.ofReal, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ hpos, neg_neg, Real.exp_log hs0, ← ENNReal.ofReal,
      ← ENNReal.ofReal_pow hs0.le]

private noncomputable def pmfPGFClamped (η : PMF ℕ) (x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id η.toMeasure (max 0 (min 1 x))

private lemma measurable_pmfPGFClamped (η : PMF ℕ) : Measurable (pmfPGFClamped η) := by
  have hmaps : Set.MapsTo (fun x : ℝ ↦ max 0 (min 1 x)) Set.univ (Set.Icc (0 : ℝ) 1) :=
    fun x _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hcont : Continuous (pmfPGFClamped η) :=
    (continuousOn_pmf_pgf_Icc η).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) (fun x ↦ hmaps (Set.mem_univ x))
  exact hcont.measurable

private lemma pmfPGFClamped_eq_of_mem {η : PMF ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pmfPGFClamped η x = TauCeti.Probability.pgf id η.toMeasure x := by
  simp [pmfPGFClamped, min_eq_right hx.2, max_eq_right hx.1]

private lemma measurable_continuousBranchingPGF_time {μ : ℝ} (hμ : 0 < μ) (ν : PMF ℕ) (s : ℝ) :
    Measurable (fun τ : ℝ ↦ continuousBranchingPGF μ ν τ s) := by
  have := isProbabilityMeasure_continuousBranchingMeasure hμ ν
  have h_eq : (fun τ : ℝ ↦ continuousBranchingPGF μ ν τ s) =
      fun τ : ℝ ↦ ∫ ω : ContinuousBranchingSample,
        s ^ continuousBranchingCount τ ω ∂continuousBranchingMeasure μ ν := by
    ext τ; rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def]
  rw [h_eq]
  exact (StronglyMeasurable.integral_prod_right
    (f := fun (τ : ℝ) (ω : ContinuousBranchingSample) ↦ s ^ continuousBranchingCount τ ω)
    (measurable_const.pow measurable_uncurry_continuousBranchingCount).stronglyMeasurable
    ).measurable

private lemma pmf_pgf_nonneg (η : PMF ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ TauCeti.Probability.pgf id η.toMeasure x := by
  rw [TauCeti.Probability.pgf_def]
  exact integral_nonneg fun k ↦ pow_nonneg hx k

private lemma pmf_pgf_le_one (η : PMF ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id η.toMeasure x ≤ 1 := by
  rw [TauCeti.Probability.pgf_def]
  calc (∫ k : ℕ, x ^ k ∂η.toMeasure)
      ≤ ∫ _ : ℕ, (1 : ℝ) ∂η.toMeasure := integral_mono
        (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
          (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
        (integrable_const 1) fun k ↦ pow_le_one₀ hx.1 hx.2
    _ = 1 := by simp

private lemma lintegral_expNeg_response_eq {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) (r : ℝ → ℝ)
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u) {t : ℝ} (ht : 0 ≤ t) {θ : ℝ≥0∞} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hθ : ∀ n : ℕ, (ENNReal.expNeg (θ * n) : ℝ≥0∞) = ENNReal.ofReal (s ^ n)) :
    (∫⁻ p, 1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)
      ∂immigrationIntensity μ ν η r) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..t,
        r (t - u) *
          (1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν u s))) := by
  have hprob_tree : IsProbabilityMeasure (continuousBranchingMeasure μ ν) :=
    isProbabilityMeasure_continuousBranchingMeasure hμ ν
  have hprob_seq : IsProbabilityMeasure (immigrationTreeSeqMeasure μ ν) :=
    isProbabilityMeasure_immigrationTreeSeqMeasure hμ ν
  have hprob_batch : IsProbabilityMeasure (immigrationBatchLaw μ ν η) :=
    isProbabilityMeasure_immigrationBatchLaw hμ ν η
  have hresp_meas : Measurable (immigrationResponseENN t) := measurable_immigrationResponseENN t
  have hcast : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  have hG_meas : Measurable (fun p : ImmigrationMark ↦
      1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul (hcast.comp hresp_meas))))
  rw [immigrationIntensity_def, lintegral_prod _ hG_meas.aemeasurable]
  let φ : ℝ → ℝ≥0∞ := fun u ↦
    if u ∈ Set.Ioc 0 t then ENNReal.ofReal (1 - pmfPGFClamped η
      (continuousBranchingPGF μ ν (t - u) s)) else 0
  have h_outer : (fun u : ℝ ↦ ∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
      1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, q))) : ℝ≥0∞)
      ∂immigrationBatchLaw μ ν η) = φ := by
    ext u; dsimp only [φ]
    by_cases hu : u ∈ Set.Ioc 0 t
    · rw [ite_eq_left hu]
      have hF_mem : continuousBranchingPGF μ ν (t - u) s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨continuousBranchingPGF_nonneg μ ν (t - u) hs.1,
          continuousBranchingPGF_le_one hμ ν (t - u) hs⟩
      rw [pmfPGFClamped_eq_of_mem hF_mem]
      have hg_le := pmf_pgf_le_one η hF_mem
      have h_inner_meas : Measurable (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦
          (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, q))) : ℝ≥0∞)) :=
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (measurable_const.mul (hcast.comp hresp_meas)))).comp measurable_prodMk_left
      have h_lint_sub : (∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
          1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, q))) : ℝ≥0∞)
          ∂immigrationBatchLaw μ ν η) =
          1 - ∫⁻ q : ℕ × (ℕ → ContinuousBranchingSample),
            (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, q))) : ℝ≥0∞)
            ∂immigrationBatchLaw μ ν η := by
        rw [lintegral_sub h_inner_meas
          (ne_of_lt (lt_of_le_of_lt (lintegral_mono fun _ ↦
            ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
            (by simp)))
          (Eventually.of_forall fun q ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
          lintegral_one, measure_univ]
      rw [h_lint_sub, immigrationBatchLaw_def, lintegral_prod _ h_inner_meas.aemeasurable]
      have h_k : ∀ k : ℕ, (∫⁻ ξ : ℕ → ContinuousBranchingSample,
          (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, k, ξ))) : ℝ≥0∞)
          ∂immigrationTreeSeqMeasure μ ν) =
          ENNReal.ofReal ((continuousBranchingPGF μ ν (t - u) s) ^ k) := fun k ↦ by
        have hae_fin : ∀ᵐ ξ ∂immigrationTreeSeqMeasure μ ν,
            ∀ j ∈ Finset.range k, continuousBranchingCountENN (t - u) (ξ j) < ⊤ := by
          have hall : ∀ᵐ ξ ∂immigrationTreeSeqMeasure μ ν,
              ∀ j : ℕ, continuousBranchingCountENN (t - u) (ξ j) < ⊤ := by
            rw [MeasureTheory.ae_all_iff]; intro j
            have hmap : (immigrationTreeSeqMeasure μ ν).map
                (fun ξ : ℕ → ContinuousBranchingSample ↦ ξ j) = continuousBranchingMeasure μ ν :=
              Measure.infinitePi_map_eval (fun _ : ℕ ↦ continuousBranchingMeasure μ ν) j
            exact ae_of_ae_map (measurable_pi_apply j).aemeasurable
              (hmap.symm ▸ ae_lt_top_continuousBranchingCountENN hμ ν hν (t - u))
          filter_upwards [hall] with ξ hξ j _
          exact hξ j
        have h_ae_eq : (fun ξ : ℕ → ContinuousBranchingSample ↦
            (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, k, ξ))) : ℝ≥0∞)) =ᵐ[
            immigrationTreeSeqMeasure μ ν]
            fun ξ ↦ ENNReal.ofReal (∏ j ∈ Finset.range k,
              s ^ continuousBranchingCount (t - u) (ξ j)) := by
          filter_upwards [hae_fin] with ξ hξ
          rw [immigrationResponseENN_def, ite_eq_left hu]
          have h_sum_cast : ∀ m ≤ k, ENat.toENNReal (∑ j ∈ Finset.range m,
              continuousBranchingCountENN (t - u) (ξ j)) =
              ∑ j ∈ Finset.range m, (continuousBranchingCount (t - u) (ξ j) : ℝ≥0∞) := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              have hm_lt := hξ m (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm))
              rw [Finset.sum_range_succ, ENat.toENNReal_add, Finset.sum_range_succ,
                ih (Nat.le_of_succ_le hm)]
              congr 1
              rw [continuousBranchingCount_def, ← ENat.toENNReal_coe,
                ENat.natCast_toNat hm_lt.ne]
          rw [h_sum_cast k le_rfl, Finset.mul_sum, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
          simp_rw [hθ]
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ pow_nonneg hs.1 _]
        rw [lintegral_congr_ae h_ae_eq]
        have h_prod_int : Integrable (fun ξ : ℕ → ContinuousBranchingSample ↦
            ∏ j ∈ Finset.range k, s ^ continuousBranchingCount (t - u) (ξ j))
            (immigrationTreeSeqMeasure μ ν) := by
          refine (integrable_const 1).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
          · exact (Finset.measurable_prod (Finset.range k) fun j _ ↦
              measurable_const.pow ((measurable_continuousBranchingCount (t - u)).comp
                (measurable_pi_apply j))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_prod]
            induction Finset.range k using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha]
              calc |s ^ continuousBranchingCount (t - u) (ξ a)| *
                    ∏ x ∈ S, |s ^ continuousBranchingCount (t - u) (ξ x)|
                  ≤ 1 * 1 := mul_le_mul
                    (by rw [abs_pow, abs_of_nonneg hs.1]; exact pow_le_one₀ hs.1 hs.2)
                    ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
                _ = 1 := mul_one 1
        rw [← ofReal_integral_eq_lintegral_ofReal h_prod_int
          (Eventually.of_forall fun ξ ↦ prod_nonneg fun j _ ↦ pow_nonneg hs.1 _)]
        congr 1
        let X : ℕ → (ℕ → ContinuousBranchingSample) → ℕ :=
          fun j ξ ↦ continuousBranchingCount (t - u) (ξ j)
        have h_indep : iIndepFun X (immigrationTreeSeqMeasure μ ν) :=
          iIndepFun_infinitePi (P := fun _ : ℕ ↦ continuousBranchingMeasure μ ν)
            (X := fun _ ↦ continuousBranchingCount (t - u))
            (fun _ ↦ measurable_continuousBranchingCount (t - u))
        have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        have h_sum := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one h_indep (Finset.range k)
          (fun j _ ↦ (measurable_continuousBranchingCount (t - u)).aemeasurable.comp_measurable
            (measurable_pi_apply j)) habs
        rw [show (fun ξ : ℕ → ContinuousBranchingSample ↦
            ∏ j ∈ Finset.range k, s ^ continuousBranchingCount (t - u) (ξ j)) =
            fun ξ ↦ s ^ ((∑ j ∈ Finset.range k, X j) ξ) from by
          ext ξ; simp [X, Finset.prod_pow_eq_pow_sum], ← TauCeti.Probability.pgf_def, h_sum]
        have h_term : ∀ j : ℕ, TauCeti.Probability.pgf (X j) (immigrationTreeSeqMeasure μ ν) s =
            continuousBranchingPGF μ ν (t - u) s := fun j ↦ by
          have hmap : (immigrationTreeSeqMeasure μ ν).map
              (fun ξ : ℕ → ContinuousBranchingSample ↦ ξ j) = continuousBranchingMeasure μ ν :=
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ continuousBranchingMeasure μ ν) j
          rw [continuousBranchingPGF_def, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def,
            ← hmap, integral_map (measurable_pi_apply j).aemeasurable
              (measurable_const.pow
                (measurable_continuousBranchingCount (t - u))).aestronglyMeasurable]
        simp [h_term]
      simp_rw [h_k]
      have h_eta_int : Integrable (fun k : ℕ ↦ (continuousBranchingPGF μ ν (t - u) s) ^ k)
          η.toMeasure :=
        TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
          (abs_le.mpr ⟨by linarith [hF_mem.1], hF_mem.2⟩)
      have hg_nn := pmf_pgf_nonneg η hF_mem.1
      have h_pgf_eq : (∫ k : ℕ, (continuousBranchingPGF μ ν (t - u) s) ^ k ∂η.toMeasure) =
          TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν (t - u) s) := by
        rw [TauCeti.Probability.pgf_def]; rfl
      rw [← ofReal_integral_eq_lintegral_ofReal h_eta_int
        (Eventually.of_forall fun k ↦ pow_nonneg hF_mem.1 k), h_pgf_eq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hg_nn]
    · rw [ite_eq_right hu]
      have h0 : (fun q : ℕ × (ℕ → ContinuousBranchingSample) ↦
          1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t (u, q))) : ℝ≥0∞)) =
          fun _ ↦ 0 := funext fun q ↦ by rw [immigrationResponseENN_of_notMem hu]; simp
      simp [h0]
  have h_phi_meas : Measurable φ :=
    Measurable.ite measurableSet_Ioc (ENNReal.measurable_ofReal.comp
      (measurable_const.sub ((measurable_pmfPGFClamped η).comp
        ((measurable_continuousBranchingPGF_time hμ ν s).comp
          (measurable_const.sub measurable_id))))) measurable_const
  rw [h_outer, immigrationTimeIntensity_def,
    lintegral_withDensity_eq_lintegral_mul _ (hr_meas.ennreal_ofReal) h_phi_meas]
  simp only [Pi.mul_apply]
  let ψ : ℝ → ℝ := fun u ↦
    r u * (1 - pmfPGFClamped η (continuousBranchingPGF μ ν (t - u) s))
  have h_ind : (fun u : ℝ ↦ ENNReal.ofReal (r u) * φ u) =
      (Set.Ioc 0 t).indicator fun u ↦ ENNReal.ofReal (ψ u) := by
    ext u; dsimp only [φ, ψ]
    by_cases hu : u ∈ Set.Ioc 0 t
    · rw [ite_eq_left hu, Set.indicator_of_mem hu, ← ENNReal.ofReal_mul (hr_nn u hu.1.le)]
    · rw [ite_eq_right hu, mul_zero, Set.indicator_of_notMem hu]
  have hIoc_sub_Ici : Set.Ioc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [h_ind, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hIoc_sub_Ici]
  have hψ_meas : Measurable ψ := hr_meas.mul
    (measurable_const.sub ((measurable_pmfPGFClamped η).comp
      ((measurable_continuousBranchingPGF_time hμ ν s).comp
        (measurable_const.sub measurable_id))))
  have hψ_nn : ∀ u ∈ Set.Ioc 0 t, 0 ≤ ψ u := fun u hu ↦ by
    have hF_mem : continuousBranchingPGF μ ν (t - u) s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨continuousBranchingPGF_nonneg μ ν (t - u) hs.1,
        continuousBranchingPGF_le_one hμ ν (t - u) hs⟩
    dsimp only [ψ]
    rw [pmfPGFClamped_eq_of_mem hF_mem]
    exact mul_nonneg (hr_nn u hu.1.le) (sub_nonneg.mpr (pmf_pgf_le_one η hF_mem))
  have hψ_int : IntegrableOn ψ (Set.Ioc 0 t) volume := by
    refine ((hr_loc.integrableOn_compact_subset Set.Icc_subset_Ici_self
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).mono'
      hψ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn u hu)]
    have hF_mem : continuousBranchingPGF μ ν (t - u) s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨continuousBranchingPGF_nonneg μ ν (t - u) hs.1,
        continuousBranchingPGF_le_one hμ ν (t - u) hs⟩
    dsimp only [ψ]
    rw [pmfPGFClamped_eq_of_mem hF_mem]
    calc r u * (1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν (t - u) s))
        ≤ r u * 1 := mul_le_mul_of_nonneg_left
          (sub_le_self 1 (pmf_pgf_nonneg η hF_mem.1)) (hr_nn u hu.1.le)
      _ = r u := mul_one _
  have hψ_eq : Set.EqOn ψ (fun u ↦ r u *
      (1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν (t - u) s)))
      (Set.Ioc 0 t) := fun u hu ↦ by
    have hF_mem : continuousBranchingPGF μ ν (t - u) s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨continuousBranchingPGF_nonneg μ ν (t - u) hs.1,
        continuousBranchingPGF_le_one hμ ν (t - u) hs⟩
    simp only [ψ, pmfPGFClamped_eq_of_mem hF_mem]
  rw [← ofReal_integral_eq_lintegral_ofReal hψ_int
    ((ae_restrict_mem measurableSet_Ioc).mono hψ_nn),
    setIntegral_congr_fun measurableSet_Ioc hψ_eq,
    ← intervalIntegral.integral_of_le ht]
  congr 1
  have h_sub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun u ↦ r (t - u) *
      (1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν u s)))
    t
  simp only [sub_self, sub_zero, sub_sub_cancel] at h_sub
  exact h_sub

/-- Kernel $q(t; s) = 1 - g(F(t; s))$ of a Markov branching process with immigration. -/
@[expose] def branchingImmigrationQ (μ : ℝ) (ν η : PMF ℕ) (t s : ℝ) : ℝ :=
  1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν t s)

/-- Definitional unfolding of `ProbabilityTheory.branchingImmigrationQ`. -/
theorem branchingImmigrationQ_def (μ : ℝ) (ν η : PMF ℕ) (t s : ℝ) :
    branchingImmigrationQ μ ν η t s =
      1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν t s) :=
  rfl

/-- Convolution exponent $I(t; s) = \int_0^t r(t - u) q(u; s)\,\mathrm{d}u$. -/
@[expose] def branchingImmigrationI (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, r (t - u) * branchingImmigrationQ μ ν η u s

/-- Definitional unfolding of `ProbabilityTheory.branchingImmigrationI`. -/
theorem branchingImmigrationI_def (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    branchingImmigrationI μ ν η r t s =
      ∫ u in (0 : ℝ)..t, r (t - u) * branchingImmigrationQ μ ν η u s :=
  rfl

/-- Sevastyanov--Yanev generating functional $\Phi(t; s) = \exp(-I(t; s))$. -/
@[expose] def immigrationPGF (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) (t s : ℝ) : ℝ :=
  Real.exp (-branchingImmigrationI μ ν η r t s)

/-- Definitional unfolding of `ProbabilityTheory.immigrationPGF`. -/
theorem immigrationPGF_def (μ : ℝ) (ν η : PMF ℕ) (r : ℝ → ℝ) (t s : ℝ) :
    immigrationPGF μ ν η r t s = Real.exp (-branchingImmigrationI μ ν η r t s) :=
  rfl

/-- Almost sure finiteness $Y_\infty(t, N) < \infty$ of the MBPNPI population count. -/
theorem ae_lt_top_immigrationBranchingCountENN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (t : ℝ) :
    ∀ᵐ ω ∂P, immigrationBranchingCountENN t (N ω) < ∞ := by
  have hprobP := hN.isProbabilityMeasure
  rcases le_or_gt t 0 with ht | ht
  · exact Eventually.of_forall fun ω ↦ by simp [ht]
  have hcast : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  have h_lap : ∀ n : ℕ,
      (∫⁻ ω, (ENNReal.expNeg (((n + 1 : ℝ≥0∞)⁻¹) * immigrationBranchingCountENN t (N ω)) :
        ℝ≥0∞) ∂P) =
        ENNReal.ofReal (immigrationPGF μ ν η r t (Real.exp (-((n + 1 : ℝ)⁻¹)))) := fun n ↦ by
    let θ : ℝ≥0∞ := (n + 1 : ℝ≥0∞)⁻¹
    let s : ℝ := Real.exp (-((n + 1 : ℝ)⁻¹))
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [inv_nonneg.mpr hpos1.le])⟩
    have hθ_eq : θ = pgfParam s := by
      have hs0 : ¬ s ≤ 0 := not_le.mpr (Real.exp_pos _)
      simp only [pgfParam, ite_eq_right hs0, s, Real.log_exp, neg_neg, θ]
      rw [ENNReal.ofReal_inv_of_pos hpos1, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have h1 := hN.laplaceFunctional_eq_expNeg
      (measurable_const.mul (hcast.comp (measurable_immigrationResponseENN t)) :
        Measurable fun p : ImmigrationMark ↦ θ * ENat.toENNReal (immigrationResponseENN t p))
    rw [Measure.laplaceFunctional_def] at h1
    simp only [Pi.mul_apply] at h1
    have h_lin : ∀ M : Measure ImmigrationMark,
        (∫⁻ p, θ * ENat.toENNReal (immigrationResponseENN t p) ∂M) =
          θ * immigrationBranchingCountENN t M := fun M ↦ by
      rw [immigrationBranchingCountENN_def]
      exact lintegral_const_mul θ (hcast.comp (measurable_immigrationResponseENN t))
    have h1' : (∫⁻ ω, (ENNReal.expNeg (θ * immigrationBranchingCountENN t (N ω)) : ℝ≥0∞) ∂P) =
        (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (θ *
          ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)
          ∂immigrationIntensity μ ν η r) : ℝ≥0∞) :=
      (lintegral_congr fun ω ↦ by rw [h_lin]).trans h1
    have h2 : (∫⁻ p, 1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)
        ∂immigrationIntensity μ ν η r) =
        ENNReal.ofReal (branchingImmigrationI μ ν η r t s) :=
      lintegral_expNeg_response_eq hμ ν η hν r hr_meas hr_loc hr_nn ht.le hs
        fun k ↦ hθ_eq ▸ coe_expNeg_pgfParam_mul_natCast hs k
    rw [h2] at h1'
    simp only [branchingImmigrationI_def, branchingImmigrationQ_def] at h1'
    simp only [immigrationPGF_def, branchingImmigrationI_def, branchingImmigrationQ_def]
    rw [h1', ENNReal.ofReal, ENNReal.expNeg_coe]
    congr 1
    have hI_nn : 0 ≤ ∫ u in (0 : ℝ)..t, r (t - u) *
        (1 - TauCeti.Probability.pgf id η.toMeasure (continuousBranchingPGF μ ν u s)) := by
      refine intervalIntegral.integral_nonneg ht.le fun u hu ↦ ?_
      have hF_mem : continuousBranchingPGF μ ν u s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨continuousBranchingPGF_nonneg μ ν u hs.1, continuousBranchingPGF_le_one hμ ν u hs⟩
      exact mul_nonneg (hr_nn (t - u) (sub_nonneg.mpr hu.2))
        (sub_nonneg.mpr (pmf_pgf_le_one η hF_mem))
    rw [Real.coe_toNNReal _ hI_nn]
  have hI_tendsto : Tendsto (fun n : ℕ ↦
      branchingImmigrationI μ ν η r t (Real.exp (-((n + 1 : ℝ)⁻¹)))) atTop (𝓝 0) := by
    have h_eq_clamped : ∀ n : ℕ,
        branchingImmigrationI μ ν η r t (Real.exp (-((n + 1 : ℝ)⁻¹))) =
          ∫ u in (0 : ℝ)..t, r (t - u) * (1 - pmfPGFClamped η
            (continuousBranchingPGF μ ν u (Real.exp (-((n + 1 : ℝ)⁻¹))))) := fun n ↦ by
      rw [branchingImmigrationI_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hu
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsn : Real.exp (-((n + 1 : ℝ)⁻¹)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [inv_nonneg.mpr hpos1.le])⟩
      have hF_mem :
          continuousBranchingPGF μ ν u (Real.exp (-((n + 1 : ℝ)⁻¹))) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨continuousBranchingPGF_nonneg μ ν u hsn.1, continuousBranchingPGF_le_one hμ ν u hsn⟩
      rw [branchingImmigrationQ_def, pmfPGFClamped_eq_of_mem hF_mem]
    simp_rw [h_eq_clamped]
    suffices Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..t, r (t - u) * (1 - pmfPGFClamped η
        (continuousBranchingPGF μ ν u (Real.exp (-((n + 1 : ℝ)⁻¹)))))) atTop
        (𝓝 (∫ _ in (0 : ℝ)..t, (0 : ℝ))) by
      simpa using this
    have h_bound_int : IntervalIntegrable (fun u ↦ r (t - u)) volume 0 t := by
      have h1 : IntervalIntegrable r volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
        exact (hr_loc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      simpa using (h1.comp_sub_left t).symm
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ r (t - u))
      (Eventually.of_forall fun n ↦ (hr_meas.comp (measurable_const.sub measurable_id)).mul
        (measurable_const.sub ((measurable_pmfPGFClamped η).comp
          (measurable_continuousBranchingPGF_time hμ ν _))) |>.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun u hu ↦ ?_)
      h_bound_int
      (Eventually.of_forall fun u _ ↦ ?_)
    · rw [Set.uIoc_of_le ht.le] at hu
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let sn : ℝ := Real.exp (-((n + 1 : ℝ)⁻¹))
      have hsn : sn ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [inv_nonneg.mpr hpos1.le])⟩
      have hF_mem : continuousBranchingPGF μ ν u sn ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨continuousBranchingPGF_nonneg μ ν u hsn.1, continuousBranchingPGF_le_one hμ ν u hsn⟩
      rw [pmfPGFClamped_eq_of_mem hF_mem, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hr_nn (t - u) (sub_nonneg.mpr hu.2)),
        abs_of_nonneg (sub_nonneg.mpr (pmf_pgf_le_one η hF_mem))]
      exact mul_le_of_le_one_right (hr_nn (t - u) (sub_nonneg.mpr hu.2))
        (sub_le_self 1 (pmf_pgf_nonneg η hF_mem.1))
    · have hs_tend : Tendsto (fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ)⁻¹))) atTop (𝓝 1) := by
        have h_add : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
        have h_neg : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using h_add.inv_tendsto_atTop.neg
        have h_c := (Real.continuous_exp.tendsto 0).comp h_neg
        rwa [Real.exp_zero] at h_c
      have hF_tend : Tendsto (fun n : ℕ ↦
          continuousBranchingPGF μ ν u (Real.exp (-((n + 1 : ℝ)⁻¹)))) atTop (𝓝 1) := by
        have hF1 : continuousBranchingPGF μ ν u 1 = 1 := continuousBranchingPGF_one_arg hμ ν u
        have h_within : Tendsto (fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ)⁻¹))) atTop
            (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
            (Eventually.of_forall fun n ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
              (by linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)])⟩)
        have h_comp := ((continuousOn_continuousBranchingPGF_arg hμ ν u) 1
          ⟨zero_le_one, le_rfl⟩).tendsto.comp h_within
        rwa [hF1] at h_comp
      have hg_tend : Tendsto (fun n : ℕ ↦ pmfPGFClamped η
          (continuousBranchingPGF μ ν u (Real.exp (-((n + 1 : ℝ)⁻¹))))) atTop (𝓝 1) := by
        have h1 : pmfPGFClamped η 1 = 1 := by
          rw [pmfPGFClamped_eq_of_mem ⟨zero_le_one, le_rfl⟩]; simp [TauCeti.Probability.pgf_one]
        have hcont : Continuous (pmfPGFClamped η) := by
          have hmaps : Set.MapsTo (fun x : ℝ ↦ max 0 (min 1 x)) Set.univ (Set.Icc (0 : ℝ) 1) :=
            fun x _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
          exact (continuousOn_pmf_pgf_Icc η).comp_continuous
            (continuous_const.max (continuous_const.min continuous_id))
            (fun x ↦ hmaps (Set.mem_univ x))
        have h_comp := (hcont.tendsto 1).comp hF_tend
        rwa [h1] at h_comp
      have h_mul := (tendsto_const_nhds (x := r (t - u))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hg_tend)
      simpa using h_mul
  have h_lim_one : Tendsto (fun n : ℕ ↦ ∫⁻ ω,
      (ENNReal.expNeg (((n + 1 : ℝ≥0∞)⁻¹) * immigrationBranchingCountENN t (N ω)) :
        ℝ≥0∞) ∂P) atTop (𝓝 1) := by
    simp_rw [h_lap]
    have h_exp : Tendsto (fun n : ℕ ↦
        immigrationPGF μ ν η r t (Real.exp (-((n + 1 : ℝ)⁻¹)))) atTop (𝓝 1) := by
      have hneg : Tendsto (fun n : ℕ ↦
          -branchingImmigrationI μ ν η r t (Real.exp (-((n + 1 : ℝ)⁻¹)))) atTop (𝓝 0) := by
        simpa using hI_tendsto.neg
      simp_rw [immigrationPGF_def]
      have h_c := (Real.continuous_exp.tendsto 0).comp hneg
      rwa [Real.exp_zero] at h_c
    have h_ofR := (ENNReal.continuous_ofReal.tendsto 1).comp h_exp
    rwa [ENNReal.ofReal_one] at h_ofR
  have h_meas_set : MeasurableSet {ω | immigrationBranchingCountENN t (N ω) < ∞} :=
    measurableSet_lt ((measurable_immigrationBranchingCountENN t).comp hN.measurable)
      measurable_const
  have h_mono : Tendsto (fun n : ℕ ↦ ∫⁻ ω,
      (ENNReal.expNeg (((n + 1 : ℝ≥0∞)⁻¹) * immigrationBranchingCountENN t (N ω)) :
        ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ ω, Set.indicator {ω | immigrationBranchingCountENN t (N ω) < ∞}
        (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ (Eventually.of_forall fun ω ↦ ?_)
    · intro n
      exact (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_immigrationBranchingCountENN t).const_mul _ |>.comp
          hN.measurable))).aemeasurable
    · refine Eventually.of_forall fun ω m n hmn ↦ ?_
      refine ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
        (mul_le_mul_of_nonneg_right ?_ (by simp)))
      exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.succ_le_succ hmn)
    · rcases eq_top_or_lt_top (immigrationBranchingCountENN t (N ω)) with htop | hfin
      · simp only [htop, Set.mem_ofPred_eq, lt_self_iff_false, not_false_eq_true,
          Set.indicator_of_notMem]
        have h_eq0 : (fun n : ℕ ↦ (ENNReal.expNeg (((n + 1 : ℝ≥0∞)⁻¹) * ∞) : ℝ≥0∞)) =
            fun _ ↦ 0 := funext fun n ↦ by
          rw [ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp)),
            ENNReal.expNeg_top, ENNReal.coe_zero]
        rw [h_eq0]; exact tendsto_const_nhds
      · rw [Set.indicator_of_mem
            (show ω ∈ {ω | immigrationBranchingCountENN t (N ω) < ∞} from hfin)]
        have h_tend0 : Tendsto (fun n : ℕ ↦
            ((n + 1 : ℝ≥0∞)⁻¹) * immigrationBranchingCountENN t (N ω)) atTop (𝓝 0) := by
          have h_mul_c := ENNReal.Tendsto.mul_const
            (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
            (Or.inr hfin.ne)
          simpa [zero_mul] using h_mul_c
        have h_c := (ENNReal.continuous_coe.tendsto (ENNReal.expNeg 0)).comp
          ((ENNReal.continuous_expNeg.tendsto 0).comp h_tend0)
        rwa [ENNReal.expNeg_zero, ENNReal.coe_one] at h_c
  have h_eq_meas : P {ω | immigrationBranchingCountENN t (N ω) < ∞} = 1 := by
    have h_uniq := tendsto_nhds_unique h_lim_one h_mono
    rw [lintegral_indicator_const h_meas_set, one_mul] at h_uniq
    exact h_uniq.symm
  rw [ae_iff]
  have h_compl : {ω | ¬ immigrationBranchingCountENN t (N ω) < ∞} =
      {ω | immigrationBranchingCountENN t (N ω) < ∞}ᶜ := rfl
  rw [h_compl, measure_compl h_meas_set (measure_ne_top P _), h_eq_meas, measure_univ, tsub_self]

/-- Almost sure natural-number identity $Y_\infty(t, N) = (Y(t, N) : \mathbb{R}_{\ge 0\infty})$. -/
theorem ae_natCast_immigrationBranchingCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (t : ℝ) :
    ∀ᵐ ω ∂P, (immigrationBranchingCount t (N ω) : ℝ≥0∞) =
      immigrationBranchingCountENN t (N ω) := by
  have : SigmaFinite (immigrationIntensity μ ν η r) :=
    sigmaFinite_immigrationIntensity hμ ν η hr_meas
  filter_upwards [ae_lt_top_immigrationBranchingCountENN hμ ν η hν hr_meas hr_loc hr_nn hN t,
    hN.ae_isIntegerValued] with ω hfin hInt
  rw [immigrationBranchingCountENN_def] at hfin
  rw [immigrationBranchingCount_def, immigrationBranchingCountENN_def]
  exact lintegral_natCast_eq_toNat_of_isIntegerValued hInt
    (measurable_immigrationResponseENN t) hfin

/-- Sevastyanov--Yanev PGF formula $\mathbb{E}[s^{Y(t, N)}] = \Phi(t; s)$ for $s \in [0, 1]$ and
$t \ge 0$. -/
theorem pgf_immigrationBranchingCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω)) P s =
      immigrationPGF μ ν η r t s := by
  have hprobP := hN.isProbabilityMeasure
  have hcast : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  let θ : ℝ≥0∞ := pgfParam s
  have h1 := hN.laplaceFunctional_eq_expNeg
    (measurable_const.mul (hcast.comp (measurable_immigrationResponseENN t)) :
      Measurable fun p : ImmigrationMark ↦ θ * ENat.toENNReal (immigrationResponseENN t p))
  rw [Measure.laplaceFunctional_def] at h1
  simp only [Pi.mul_apply] at h1
  have h_lin : ∀ M : Measure ImmigrationMark,
      (∫⁻ p, θ * ENat.toENNReal (immigrationResponseENN t p) ∂M) =
        θ * immigrationBranchingCountENN t M := fun M ↦ by
    rw [immigrationBranchingCountENN_def]
    exact lintegral_const_mul θ (hcast.comp (measurable_immigrationResponseENN t))
  have h1' : (∫⁻ ω, (ENNReal.expNeg (θ * immigrationBranchingCountENN t (N ω)) : ℝ≥0∞) ∂P) =
      (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (θ *
        ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)
        ∂immigrationIntensity μ ν η r) : ℝ≥0∞) :=
    (lintegral_congr fun ω ↦ by rw [h_lin]).trans h1
  have h2 : (∫⁻ p, 1 - (ENNReal.expNeg (θ * ENat.toENNReal (immigrationResponseENN t p)) : ℝ≥0∞)
      ∂immigrationIntensity μ ν η r) =
      ENNReal.ofReal (branchingImmigrationI μ ν η r t s) :=
    lintegral_expNeg_response_eq hμ ν η hν r hr_meas hr_loc hr_nn ht hs
      (coe_expNeg_pgfParam_mul_natCast hs)
  rw [h2] at h1'
  have hI_nn : 0 ≤ branchingImmigrationI μ ν η r t s := by
    rw [branchingImmigrationI_def]
    refine intervalIntegral.integral_nonneg ht fun u hu ↦ ?_
    have hF_mem : continuousBranchingPGF μ ν u s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨continuousBranchingPGF_nonneg μ ν u hs.1, continuousBranchingPGF_le_one hμ ν u hs⟩
    exact mul_nonneg (hr_nn (t - u) (sub_nonneg.mpr hu.2))
      (sub_nonneg.mpr (pmf_pgf_le_one η hF_mem))
  have h_ae : (fun ω ↦
      (ENNReal.expNeg (θ *
        immigrationBranchingCountENN t (N ω)) : ℝ≥0∞)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (s ^ immigrationBranchingCount t (N ω)) := by
    filter_upwards
      [ae_natCast_immigrationBranchingCount hμ ν η hν hr_meas hr_loc hr_nn hN t] with ω hω
    rw [← hω]
    exact coe_expNeg_pgfParam_mul_natCast hs _
  rw [lintegral_congr_ae h_ae] at h1'
  have h_int : Integrable (fun ω ↦ s ^ immigrationBranchingCount t (N ω)) P := by
    refine (integrable_const 1).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.pow
        ((measurable_immigrationBranchingCount t).comp hN.measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs.1]; exact pow_le_one₀ hs.1 hs.2
  rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (Eventually.of_forall fun ω ↦ pow_nonneg hs.1 _), ← TauCeti.Probability.pgf_def] at h1'
  have h_rhs : (ENNReal.expNeg (ENNReal.ofReal (branchingImmigrationI μ ν η r t s)) : ℝ≥0∞) =
      ENNReal.ofReal (immigrationPGF μ ν η r t s) := by
    rw [immigrationPGF_def, ENNReal.ofReal, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ hI_nn, ← ENNReal.ofReal]
  rw [h_rhs] at h1'
  exact (ENNReal.ofReal_eq_ofReal_iff
    (by rw [TauCeti.Probability.pgf_def]; exact integral_nonneg fun ω ↦ pow_nonneg hs.1 _)
    (Real.exp_pos _).le).mp h1'

/-- Non-extinction probability $\mathbb{P}\{Y(t, N) > 0\} = 1 - \Phi(t; 0) = 1 - \exp(-I(t; 0))$. -/
theorem prob_pos_immigrationBranchingCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 0 < immigrationBranchingCount t (N ω)} =
      1 - immigrationPGF μ ν η r t 0 := by
  have hprobP := hN.isProbabilityMeasure
  have h0 := pgf_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h_meas0 : MeasurableSet {ω | immigrationBranchingCount t (N ω) = 0} :=
    measurableSet_eq_fun ((measurable_immigrationBranchingCount t).comp hN.measurable)
      measurable_const
  rw [TauCeti.Probability.pgf_def] at h0
  simp only [zero_pow_eq (M₀ := ℝ)] at h0
  have h_ind0 : (fun ω ↦ if immigrationBranchingCount t (N ω) = 0 then (1 : ℝ) else 0) =
      {ω | immigrationBranchingCount t (N ω) = 0}.indicator (fun _ ↦ 1) := by
    ext ω; simp [Set.indicator]
  rw [h_ind0] at h0
  change (∫ ω, {ω | immigrationBranchingCount t (N ω) = 0}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
    immigrationPGF μ ν η r t 0 at h0
  rw [integral_indicator_const (1 : ℝ) h_meas0, smul_eq_mul, mul_one] at h0
  have h_compl : ({ω | 0 < immigrationBranchingCount t (N ω)} : Set Ω) =
      {ω | immigrationBranchingCount t (N ω) = 0}ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  rw [h_compl, Measure.real, measure_compl h_meas0 (measure_ne_top P _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← Measure.real, h0]

/-- Conditional PGF $\mathbb{E}[s^{Y(t, N)} \mid Y(t, N) > 0] =
1 - (1 - \Phi(t; s))/(1 - \Phi(t; 0))$. -/
theorem condPGF_immigrationBranchingCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)})
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
      (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s =
      1 - (1 - immigrationPGF μ ν η r t s) / (1 - immigrationPGF μ ν η r t 0) := by
  have hprobP := hN.isProbabilityMeasure
  let A : Set Ω := {ω | 0 < immigrationBranchingCount t (N ω)}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_immigrationBranchingCount t).comp hN.measurable)
  have h_int_s : Integrable (fun ω ↦ s ^ immigrationBranchingCount t (N ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_const.pow
        ((measurable_immigrationBranchingCount t).comp hN.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs.1]; exact pow_le_one₀ hs.1 hs.2)
  have h_split : TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω)) P s =
      P.real A * TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω)) (P[|A]) s +
        P.real Aᶜ := by
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    rw [← integral_add_compl hA h_int_s]
    congr 1
    · simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
        Measure.real, smul_eq_mul]
      have hA_ne : (P A).toReal ≠ 0 := hpos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hA_ne, one_mul]
    · have h_on_compl :
          Set.EqOn (fun ω ↦ s ^ immigrationBranchingCount t (N ω)) (fun _ ↦ 1) Aᶜ := by
        intro ω hω; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Nat.le_zero] at hω
        simp [hω]
      rw [setIntegral_congr_fun hA.compl h_on_compl, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
  have hAc : P.real Aᶜ = 1 - P.real A := by
    rw [Measure.real, Measure.real, measure_compl hA (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [pgf_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht hs,
    hAc, prob_pos_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht] at h_split
  have hden : 1 - immigrationPGF μ ν η r t 0 ≠ 0 := by
    rw [← prob_pos_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht]
    exact hpos.ne'
  field_simp [hden] at h_split ⊢
  linarith

/-- Unconditional normalized Laplace transform $\mathbb{E}[e^{-\lambda Y(t, N) / a}] =
\Phi(t; e^{-\lambda / a})$. -/
theorem laplace_immigrationBranchingCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) :
    (∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) / a)) ∂P) =
      immigrationPGF μ ν η r t (Real.exp (-lam / a)) := by
  have hs : Real.exp (-lam / a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ha.le)⟩
  rw [← pgf_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht hs,
    TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Conditional normalized Laplace transform
$\mathbb{E}[e^{-\lambda Y(t, N) / a} \mid Y(t, N) > 0]$. -/
theorem condLaplace_immigrationBranchingCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} {μ : ℝ} (hμ : 0 < μ) (ν η : PMF ℕ)
    (hν : HasFiniteOffspringMean ν.toMeasure) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_loc : LocallyIntegrableOn r (Set.Ici 0) volume)
    (hr_nn : ∀ u ≥ 0, 0 ≤ r u)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)})
    {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) :
    (∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) / a))
      ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}])) =
      1 - (1 - immigrationPGF μ ν η r t (Real.exp (-lam / a))) /
        (1 - immigrationPGF μ ν η r t 0) := by
  have hs : Real.exp (-lam / a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) ha.le)⟩
  rw [← condPGF_immigrationBranchingCount_eq hμ ν η hν hr_meas hr_loc hr_nn hN ht hpos hs,
    TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Real.exp_natCast_mul]; congr 1; ring

end GeneratingFunctional

end ProbabilityTheory
