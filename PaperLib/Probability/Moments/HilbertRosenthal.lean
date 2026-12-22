module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert-Space Rosenthal Inequality and `L²` Pythagorean Identity for `p ≥ 2`

This module establishes the `L²` Pythagorean identity and explicit real-exponent (`p ≥ 2`)
Rosenthal moment inequality for finite and countably convergent sums of mutually independent
centered random variables taking values in an arbitrary real Hilbert space `H`, without requiring
`[SecondCountableTopology H]`:

- **Explicit Hilbert–Rosenthal constant**:
  `hilbertRosenthalConst p = √(p * (p - 1) * 2 ^ (p - 2))`, together with definitional unfolding,
  nonnegativity, strict positivity, evaluation at `p = 2`, and power identities.
- **Separability-free Hilbert orthogonality and `L²` Pythagoras**:
  finite-sum independence (`iIndepFun.indepFun_finsetSum_of_aestronglyMeasurable`) via
  `StronglyMeasurable` range separability, inner-product orthogonality
  (`IndepFun.integral_inner_eq_zero_of_holderConjugate`) via continuous bilinear integration
  (`IndepFun.integral_bilin`), and the Hilbert `L²` Pythagorean identities
  (`iIndepFun.integral_norm_sum_sq_eq_hilbert`, `iIndepFun.eLpNorm_sum_two_eq_hilbert`).
- **Regularized `C²` Taylor proof for `p ≥ 2`**:
  smoothing `‖x‖^p` by `(‖x‖^2 + ε)^(p/2)`, proving second-order monotonicity and quadratic/power
  increment bounds, inducting over `Finset ι`, absorbing the `A_ε^(p - 2)` self-term, and letting
  `ε → 0⁺` to obtain both `eLpNorm_sum_le_hilbert_rosenthal` and
  `integral_norm_pow_sum_le_hilbert_rosenthal`.
- **Supremum and countable-series limit extensions**:
  `iSup_eLpNorm_finsetSum_le_hilbert_rosenthal`, `eLpNorm_two_eq_tsum_of_tendsto_eLpNorm_two`,
  `eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm_two`,
  `eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm`, and
  `eLpNorm_le_hilbert_rosenthal_of_tendsto_ae`.
- **Non-vacuity and sharpness witnesses**:
  `exists_nontrivial_hilbert_rosenthal_witness` on `EuclideanSpace ℝ (Fin 2)` with orthogonal
  Rademacher coordinates and a centering-sharpness counterexample.

## Main declarations

- `ProbabilityTheory.hilbertRosenthalConst`, `ProbabilityTheory.hilbertRosenthalConst_def`,
  `ProbabilityTheory.hilbertRosenthalConst_nonneg`,
  `ProbabilityTheory.hilbertRosenthalConst_pos`, `ProbabilityTheory.hilbertRosenthalConst_two`,
  `ProbabilityTheory.hilbertRosenthalConst_sq`, `ProbabilityTheory.hilbertRosenthalConst_rpow`,
  `ProbabilityTheory.one_le_hilbertRosenthalConst`.
- `ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_aestronglyMeasurable`,
  `ProbabilityTheory.IndepFun.integral_inner_eq_zero_of_holderConjugate`,
  `ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq_hilbert`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_two_eq_hilbert`.
- `ProbabilityTheory.integral_norm_pow_sum_le_hilbert_rosenthal`,
  `ProbabilityTheory.eLpNorm_sum_le_hilbert_rosenthal`.
- `ProbabilityTheory.iSup_eLpNorm_finsetSum_le_hilbert_rosenthal`,
  `ProbabilityTheory.eLpNorm_two_eq_tsum_of_tendsto_eLpNorm_two`,
  `ProbabilityTheory.eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm_two`,
  `ProbabilityTheory.eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm`,
  `ProbabilityTheory.eLpNorm_le_hilbert_rosenthal_of_tendsto_ae`.
- `ProbabilityTheory.exists_nontrivial_hilbert_rosenthal_witness`.

## References

* Annika Lang, Andrea Papini, Verena Schwarz, *Approximation of the Lévy-driven stochastic heat
  equation on the sphere*, arXiv:2507.05005 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Explicit Hilbert–Rosenthal constant -/

section

/-- Explicit constant `√(p * (p - 1) * 2 ^ (p - 2))` in the Hilbert-space Rosenthal inequality
for real exponents `p ≥ 2`. -/
noncomputable def hilbertRosenthalConst (p : ℝ) : ℝ :=
  Real.sqrt (p * (p - 1) * (2 : ℝ) ^ (p - 2))

/-- Definitional unfolding of `hilbertRosenthalConst`. -/
theorem hilbertRosenthalConst_def (p : ℝ) :
    hilbertRosenthalConst p = Real.sqrt (p * (p - 1) * (2 : ℝ) ^ (p - 2)) := by
  rfl

/-- `hilbertRosenthalConst p` is nonnegative for all `p : ℝ`. -/
theorem hilbertRosenthalConst_nonneg (p : ℝ) : 0 ≤ hilbertRosenthalConst p :=
  Real.sqrt_nonneg _

private lemma two_le_hilbert_rosenthal_radicand {p : ℝ} (hp : 2 ≤ p) :
    2 ≤ p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
  have h1 : 1 ≤ p - 1 := by linarith
  have h2 : 1 ≤ (2 : ℝ) ^ (p - 2) := Real.one_le_rpow (by norm_num) (by linarith)
  have h12 : 2 ≤ p * (p - 1) := by nlinarith
  nlinarith

/-- `hilbertRosenthalConst p` is strictly positive for every `p ≥ 2`. -/
theorem hilbertRosenthalConst_pos {p : ℝ} (hp : 2 ≤ p) : 0 < hilbertRosenthalConst p := by
  rw [hilbertRosenthalConst_def]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_hilbert_rosenthal_radicand hp))

/-- At `p = 2`, `hilbertRosenthalConst 2 = √2`. -/
@[simp, grind =]
theorem hilbertRosenthalConst_two : hilbertRosenthalConst 2 = Real.sqrt 2 := by
  rw [hilbertRosenthalConst_def]
  norm_num

/-- Square of `hilbertRosenthalConst p` for `p ≥ 2`. -/
theorem hilbertRosenthalConst_sq {p : ℝ} (hp : 2 ≤ p) :
    hilbertRosenthalConst p ^ 2 = p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
  rw [hilbertRosenthalConst_def]
  exact Real.sq_sqrt (by linarith [two_le_hilbert_rosenthal_radicand hp])

/-- `p`-th power of `hilbertRosenthalConst p` for `p ≥ 2`. -/
theorem hilbertRosenthalConst_rpow {p : ℝ} (hp : 2 ≤ p) :
    hilbertRosenthalConst p ^ p = (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) := by
  have hrad : 0 ≤ p * (p - 1) * (2 : ℝ) ^ (p - 2) := by
    linarith [two_le_hilbert_rosenthal_radicand hp]
  rw [hilbertRosenthalConst_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hrad]
  ring_nf

/-- For every `p ≥ 2`, `1 ≤ hilbertRosenthalConst p`. -/
theorem one_le_hilbertRosenthalConst {p : ℝ} (hp : 2 ≤ p) : 1 ≤ hilbertRosenthalConst p := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (p * (p - 1) * (2 : ℝ) ^ (p - 2)) :=
      Real.sqrt_le_sqrt (by linarith [two_le_hilbert_rosenthal_radicand hp])
    _ = hilbertRosenthalConst p := (hilbertRosenthalConst_def p).symm

end

/-! ### Separability-free finite-sum independence, orthogonality, and `L²` Pythagoras -/

section

private lemma finset_stronglyMeasurable_sum {Ω H ι : Type*} {m : MeasurableSpace Ω}
    [AddCommMonoid H] [TopologicalSpace H] [ContinuousAdd H]
    (s : Finset ι) {f : ι → Ω → H} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.stronglyMeasurable_fun_sum (m := m) s hf

/-- For any mutually independent family `X : ι → Ω → H` whose members on `s` and at `k ∉ s`
are `AEStronglyMeasurable`, the partial sum `∑ i ∈ s, X i` is independent of `X k`, without
assuming `[SecondCountableTopology H]`. -/
theorem iIndepFun.indepFun_finsetSum_of_aestronglyMeasurable
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [AddCommMonoid H] [TopologicalSpace H] [ContinuousAdd H]
    [TopologicalSpace.PseudoMetrizableSpace H] [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} (h_indep : iIndepFun X P) {s : Finset ι} {k : ι}
    (hk : k ∉ s) (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hXk : AEStronglyMeasurable (X k) P) :
    IndepFun (fun ω ↦ ∑ i ∈ s, X i ω) (X k) P := by
  classical
  let t : Finset ι := insert k s
  have hXt : ∀ i ∈ t, AEStronglyMeasurable (X i) P := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hXk
    · exact hX i his
  let Y : t → Ω → H := fun i ↦ (hXt i.val i.property).mk (X i.val)
  have hY_sm : ∀ i : t, StronglyMeasurable (Y i) :=
    fun i ↦ (hXt i.val i.property).stronglyMeasurable_mk
  have hY_ae : ∀ i : t, X i.val =ᵐ[P] Y i := fun i ↦ (hXt i.val i.property).ae_eq_mk
  have h_indep_Y : iIndepFun Y P := (h_indep.precomp Subtype.val_injective).congr hY_ae
  let m : t → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (Y i) inferInstance
  have hm_le : ∀ i : t, m i ≤ mΩ := fun i ↦ (hY_sm i).measurable.comap_le
  let S' : Set t := {i | i.val ∈ s}
  let T' : Set t := {⟨k, Finset.mem_insert_self k s⟩}
  have hST' : Disjoint S' T' := Set.disjoint_left.mpr fun i hiS hiT ↦ by
    simp only [S', T', Set.mem_ofPred_eq, Set.mem_singleton_iff] at hiS hiT
    rw [hiT] at hiS
    exact hk hiS
  have hind_sup : Indep (⨆ i ∈ S', m i) (⨆ i ∈ T', m i) P :=
    indep_iSup_of_disjoint hm_le h_indep_Y.iIndep hST'
  let k₀ : t := ⟨k, Finset.mem_insert_self k s⟩
  have hind_k : Indep (⨆ i ∈ S', m i) (m k₀) P :=
    indep_of_indep_of_le_right hind_sup (le_biSup m (rfl : k₀ ∈ T'))
  let mS : MeasurableSpace Ω := ⨆ i ∈ S', m i
  have hY_sm_mS : ∀ j : s, StronglyMeasurable[mS] (Y ⟨j.val,
    Finset.mem_insert_of_mem j.property⟩) := by
    intro j
    let j' : t := ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    have hmeas : Measurable[mS] (Y j') :=
      Measurable.mono (Measurable.of_comap_le le_rfl) (le_biSup m (j.property : j' ∈ S')) le_rfl
    exact stronglyMeasurable_iff_measurable_separable.2 ⟨hmeas, (hY_sm j').isSeparable_range⟩
  have hsum_sm :
      StronglyMeasurable[mS] (fun ω ↦ ∑ j : s, Y ⟨j.val, Finset.mem_insert_of_mem j.property⟩ ω) :=
    finset_stronglyMeasurable_sum Finset.univ fun j _ ↦ hY_sm_mS j
  have hsum_meas : Measurable[mS] (fun ω ↦ ∑ j : s, Y ⟨j.val,
    Finset.mem_insert_of_mem j.property⟩ ω) :=
    hsum_sm.measurable
  have hind_sum_Y :
      IndepFun (fun ω ↦ ∑ j : s, Y ⟨j.val, Finset.mem_insert_of_mem j.property⟩ ω) (Y k₀) P :=
    indep_of_indep_of_le_left hind_k hsum_meas.comap_le
  have hsum_ae :
      (fun ω ↦ ∑ j : s, Y ⟨j.val, Finset.mem_insert_of_mem j.property⟩ ω) =ᵐ[P]
        fun ω ↦ ∑ i ∈ s, X i ω := by
    have h_all : ∀ᵐ ω ∂P, ∀ j : s, Y ⟨j.val, Finset.mem_insert_of_mem j.property⟩ ω = X j.val ω :=
      ae_all_iff.mpr fun j ↦ (hY_ae ⟨j.val, Finset.mem_insert_of_mem j.property⟩).symm
    filter_upwards [h_all] with ω hω
    rw [← Finset.sum_attach s (fun i ↦ X i ω)]
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  exact hind_sum_Y.congr hsum_ae (hY_ae k₀).symm

private lemma integrable_inner_of_memLp
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p q : ℝ≥0∞} (hpq : ENNReal.HolderConjugate p q)
    {U V : Ω → H} (hU : MemLp U q P) (hV : MemLp V p P) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P := by
  have : ENNReal.HolderConjugate q p := hpq.symm
  have hnorm_int : Integrable (fun ω ↦ ‖U ω‖ * ‖V ω‖) P := hU.norm.integrable_mul hV.norm
  have h_aesm : AEStronglyMeasurable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable₂ hU.aestronglyMeasurable hV.aestronglyMeasurable
  exact hnorm_int.mono' h_aesm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (U ω) (V ω))

/-- **Hilbert-space inner-product orthogonality under independence**: if `U, V : Ω → H` are
independent with `U ∈ L^q(P)`, `V ∈ L^p(P)` for conjugate exponents `p, q` and `∫ V = 0`, then
`∫ ⟪U, V⟫_ℝ = 0`, without requiring `[SecondCountableTopology H]`. -/
theorem IndepFun.integral_inner_eq_zero_of_holderConjugate
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {p q : ℝ≥0∞} (hpq : ENNReal.HolderConjugate p q)
    {U V : Ω → H} (hUV : IndepFun U V P)
    (hU : MemLp U q P) (hV : MemLp V p P) (hV_mean : ∫ ω, V ω ∂P = 0) :
    ∫ ω, ⟪U ω, V ω⟫_ℝ ∂P = 0 := by
  have : ENNReal.HolderConjugate q p := hpq.symm
  have hU_int : Integrable U P := hU.integrable (ENNReal.HolderConjugate.one_le q p)
  have hV_int : Integrable V P := hV.integrable (ENNReal.HolderConjugate.one_le p q)
  have h := hUV.integral_bilin hU_int hV_int (innerSL ℝ)
  simpa [hV_mean, innerSL_apply_apply ℝ] using h

/-- **Hilbert `L²` Pythagorean expectation identity**: for mutually independent centered `L²`
random variables `(X i)_{i ∈ s}` taking values in a real Hilbert space `H`,
`∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P`. -/
theorem iIndepFun.integral_norm_sum_sq_eq_hilbert
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} (h_indep : iIndepFun X P) {s : Finset ι}
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hmean_t : ∀ i ∈ t, ∫ ω, X i ω ∂P = 0 := fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi)
    have hL2_t : ∀ i ∈ t, MemLp (X i) 2 P := fun i hi ↦ hL2 i (Finset.mem_insert_of_mem hi)
    have hmean_a : ∫ ω, X a ω ∂P = 0 := hmean a (Finset.mem_insert_self a t)
    have hL2_a : MemLp (X a) 2 P := hL2 a (Finset.mem_insert_self a t)
    have hS_L2 : MemLp (fun ω ↦ ∑ i ∈ t, X i ω) 2 P := memLp_finsetSum t hL2_t
    have hind : IndepFun (fun ω ↦ ∑ i ∈ t, X i ω) (X a) P :=
      h_indep.indepFun_finsetSum_of_aestronglyMeasurable ha
        (fun i hi ↦ (hL2_t i hi).aestronglyMeasurable) hL2_a.aestronglyMeasurable
    have hcross : ∫ ω, ⟪∑ i ∈ t, X i ω, X a ω⟫_ℝ ∂P = 0 :=
      hind.integral_inner_eq_zero_of_holderConjugate inferInstance hS_L2 hL2_a hmean_a
    have hpt : (fun ω ↦ ‖∑ i ∈ insert a t, X i ω‖ ^ 2) =
        fun ω ↦ ‖∑ i ∈ t, X i ω‖ ^ 2 + 2 * ⟪∑ i ∈ t, X i ω, X a ω⟫_ℝ + ‖X a ω‖ ^ 2 := by
      ext ω; rw [Finset.sum_insert ha, add_comm (X a ω), norm_add_sq_real]
    have hS_sq : Integrable (fun ω ↦ ‖∑ i ∈ t, X i ω‖ ^ 2) P := by
      simpa using hS_L2.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have ha_sq : Integrable (fun ω ↦ ‖X a ω‖ ^ 2) P := by
      simpa using hL2_a.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have h_inner_int : Integrable (fun ω ↦ 2 * ⟪∑ i ∈ t, X i ω, X a ω⟫_ℝ) P :=
      (integrable_inner_of_memLp inferInstance hS_L2 hL2_a).const_mul 2
    have hsum_int :
        Integrable (fun ω ↦ ‖∑ i ∈ t, X i ω‖ ^ 2 + 2 * ⟪∑ i ∈ t, X i ω, X a ω⟫_ℝ) P :=
      hS_sq.add h_inner_int
    rw [hpt, integral_add hsum_int ha_sq, integral_add hS_sq h_inner_int,
      integral_const_mul, hcross, mul_zero, add_zero, ih hmean_t hL2_t, Finset.sum_insert ha,
      add_comm (∫ ω, ‖X a ω‖ ^ 2 ∂P)]

private lemma eLpNorm_rpow_eq_ofReal_integral {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] {f : Ω → H} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P) ^ p = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂P) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- **Hilbert `L²` Pythagorean norm identity**: for mutually independent centered `L²` random
variables `(X i)_{i ∈ s}` taking values in a real Hilbert space `H`,
`eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P = (∑ i ∈ s, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem iIndepFun.eLpNorm_sum_two_eq_hilbert
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} (h_indep : iIndepFun X P) {s : Finset ι}
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P =
      (∑ i ∈ s, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hS_L2 : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 P := memLp_finsetSum s hL2
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hS_sq : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂P) := by
    have h := eLpNorm_rpow_eq_ofReal_integral (p := 2) (by norm_num) (h2 ▸ hS_L2)
    simp only [Real.rpow_two] at h; rwa [← h2] at h
  have h_each : ∀ i ∈ s, (eLpNorm (X i) 2 P) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ ω, ‖X i ω‖ ^ 2 ∂P) := fun i hi ↦ by
    have h := eLpNorm_rpow_eq_ofReal_integral (p := 2) (by norm_num) (h2 ▸ hL2 i hi)
    simp only [Real.rpow_two] at h; rwa [← h2] at h
  have hsum_sq : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ (2 : ℝ) =
      ∑ i ∈ s, (eLpNorm (X i) 2 P) ^ (2 : ℝ) := by
    rw [hS_sq, h_indep.integral_norm_sum_sq_eq_hilbert hmean hL2,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun i hi ↦ (h_each i hi).symm
  rw [← hsum_sq, ← ENNReal.rpow_mul]; norm_num

end

/-! ### `C²` regularized-norm Taylor proof of the Hilbert-space Rosenthal inequality (`p ≥ 2`) -/

section

private lemma hasDerivAt_regNormPow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε : ℝ} (hε : 0 < ε) (x y : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (‖x + u • y‖ ^ 2 + ε) ^ (p / 2))
      (p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x + t • y, y⟫_ℝ) t := by
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hq : HasDerivAt (fun u : ℝ ↦ ‖x + u • y‖ ^ 2 + ε) (2 * ⟪x + t • y, y⟫_ℝ) t := by
    simpa using hline.norm_sq.add_const ε
  have hq_pos : 0 < ‖x + t • y‖ ^ 2 + ε := by positivity
  convert hq.rpow_const (p := p / 2) (Or.inl hq_pos.ne') using 1
  ring

private lemma hasDerivAt_regNormPow_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε : ℝ} (hε : 0 < ε) (x y : H) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ p * (‖x + u • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x + u • y, y⟫_ℝ)
      (p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
        ((p - 2) * ⟪x + t • y, y⟫_ℝ ^ 2 + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2)) t := by
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hq : HasDerivAt (fun u : ℝ ↦ ‖x + u • y‖ ^ 2 + ε) (2 * ⟪x + t • y, y⟫_ℝ) t := by
    simpa using hline.norm_sq.add_const ε
  have hq_pos : 0 < ‖x + t • y‖ ^ 2 + ε := by positivity
  have hp1 := hq.rpow_const (p := p / 2 - 1) (Or.inl hq_pos.ne')
  have hin : HasDerivAt (fun u : ℝ ↦ ⟪x + u • y, y⟫_ℝ) (‖y‖ ^ 2) t := by
    convert hline.inner ℝ (hasDerivAt_const t y) using 1
    simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
  have hprod := (hp1.const_mul p).mul hin
  have hpow : (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) =
      (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖x + t • y‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one hq_pos.ne']; ring_nf
  have hsub : p / 2 - 1 - 1 = p / 2 - 2 := by ring
  convert hprod using 1
  rw [hsub, hpow]
  ring

private lemma regNormPow_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y : H) :
    (‖x‖ ^ 2 + ε) ^ (p / 2) + p * (‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x, y⟫_ℝ ≤
      (‖x + y‖ ^ 2 + ε) ^ (p / 2) := by
  let g : ℝ → ℝ := fun u ↦ (‖x + u • y‖ ^ 2 + ε) ^ (p / 2)
  let g' : ℝ → ℝ := fun u ↦ p * (‖x + u • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x + u • y, y⟫_ℝ
  have hg'_mono : MonotoneOn g' (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u _ ↦ (hasDerivAt_regNormPow_deriv hε x y u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hasDerivAt_regNormPow_deriv hε x y u).hasDerivWithinAt) fun u _ ↦ ?_
    have hq_pos : 0 < ‖x + u • y‖ ^ 2 + ε := by positivity
    have h1 : 0 ≤ p * (‖x + u • y‖ ^ 2 + ε) ^ (p / 2 - 2) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hq_pos.le _)
    have h2 : 0 ≤ (p - 2) * ⟪x + u • y, y⟫_ℝ ^ 2 + (‖x + u • y‖ ^ 2 + ε) * ‖y‖ ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hq_pos.le (sq_nonneg _))
    exact mul_nonneg h1 h2
  have hdiff_mono : MonotoneOn (fun u ↦ g u - g' 0 * u) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u _ ↦ ((hasDerivAt_regNormPow hε x y u).sub
        ((hasDerivAt_id u).const_mul (g' 0))).continuousAt.continuousWithinAt)
      (fun u _ ↦ ((hasDerivAt_regNormPow hε x y u).sub
        ((hasDerivAt_id u).const_mul (g' 0))).hasDerivWithinAt) fun u hu ↦ ?_
    have hge := hg'_mono (Set.left_mem_Icc.mpr zero_le_one) (interior_subset hu)
      (interior_subset hu).1
    simpa using sub_nonneg.mpr hge
  have hle := hdiff_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [g, g', zero_smul, add_zero, one_smul, mul_zero, sub_zero, mul_one] at hle
  linarith

private lemma regNormPow_second_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y : H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
        ((p - 2) * ⟪x + t • y, y⟫_ℝ ^ 2 + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2) ≤
      p * (p - 1) * (2 : ℝ) ^ (p - 2) *
        ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 + ‖y‖ ^ p) := by
  have hp_nn : 0 ≤ p := by linarith
  have hp2_nn : 0 ≤ p - 2 := by linarith
  have hq_pos : 0 < ‖x + t • y‖ ^ 2 + ε := by positivity
  have hcs : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (x + t • y) y
    have h2 : ⟪x + t • y, y⟫_ℝ ^ 2 ≤ (‖x + t • y‖ * ‖y‖) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    nlinarith [sq_nonneg ‖y‖]
  have hpow : (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) =
      (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖x + t • y‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one hq_pos.ne']; ring_nf
  have hstep1 :
      p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
          ((p - 2) * ⟪x + t • y, y⟫_ℝ ^ 2 + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2) ≤
        p * (p - 1) * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 := by
    calc p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
            ((p - 2) * ⟪x + t • y, y⟫_ℝ ^ 2 + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2)
        ≤ p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
            ((p - 2) * ((‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2) + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2) := by
          gcongr
      _ = p * (p - 1) *
            ((‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) * (‖x + t • y‖ ^ 2 + ε)) * ‖y‖ ^ 2 := by ring
      _ = p * (p - 1) * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 := by rw [← hpow]
  let u : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = ‖x‖ ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hnx_le_u : ‖x‖ ≤ u := by
    rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt (by linarith [hε])
  have hnorm_t : ‖x + t • y‖ ≤ ‖x‖ + ‖y‖ := by
    calc ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le _ _
      _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x‖ + 1 * ‖y‖ := by gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
      _ = ‖x‖ + ‖y‖ := by rw [one_mul]
  have hq_le_uv : ‖x + t • y‖ ^ 2 + ε ≤ (u + ‖y‖) ^ 2 := by
    calc ‖x + t • y‖ ^ 2 + ε
        ≤ (‖x‖ + ‖y‖) ^ 2 + ε := by gcongr
      _ = ‖x‖ ^ 2 + ε + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 := by ring
      _ ≤ u ^ 2 + 2 * u * ‖y‖ + ‖y‖ ^ 2 := by rw [hu_sq]; gcongr
      _ = (u + ‖y‖) ^ 2 := by ring
  have hrpow_q : (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) ≤
      (2 : ℝ) ^ (p - 2) * ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) + ‖y‖ ^ (p - 2)) := by
    have hpow2 : ((u + ‖y‖) ^ 2) ^ (p / 2 - 1) = (u + ‖y‖) ^ (p - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    have hmax_le : u + ‖y‖ ≤ 2 * max u ‖y‖ := by linarith [le_max_left u ‖y‖, le_max_right u ‖y‖]
    have hrpow_max : (max u ‖y‖) ^ (p - 2) ≤ u ^ (p - 2) + ‖y‖ ^ (p - 2) := by
      rcases le_total u ‖y‖ with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu_nn (p - 2)]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg y) (p - 2)]
    have hu_rpow : u ^ (p - 2) = (‖x‖ ^ 2 + ε) ^ (p / 2 - 1) := by
      dsimp only [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    calc (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1)
        ≤ ((u + ‖y‖) ^ 2) ^ (p / 2 - 1) := Real.rpow_le_rpow hq_pos.le hq_le_uv (by linarith)
      _ = (u + ‖y‖) ^ (p - 2) := hpow2
      _ ≤ (2 * max u ‖y‖) ^ (p - 2) := Real.rpow_le_rpow (by positivity) hmax_le hp2_nn
      _ = (2 : ℝ) ^ (p - 2) * (max u ‖y‖) ^ (p - 2) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ (p - 2) * ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) + ‖y‖ ^ (p - 2)) := by
          gcongr; rw [← hu_rpow]; exact hrpow_max
  have hy_pow : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
    by_cases hy0 : ‖y‖ = 0
    · simp [hy0, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add (norm_pos_iff.mpr (norm_ne_zero_iff.mp hy0))]
      ring_nf
  calc p * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 2) *
          ((p - 2) * ⟪x + t • y, y⟫_ℝ ^ 2 + (‖x + t • y‖ ^ 2 + ε) * ‖y‖ ^ 2)
      ≤ p * (p - 1) * (‖x + t • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 := hstep1
    _ ≤ p * (p - 1) * ((2 : ℝ) ^ (p - 2) *
          ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) + ‖y‖ ^ (p - 2))) * ‖y‖ ^ 2 := by
        gcongr; exact mul_nonneg hp_nn (by linarith)
    _ = p * (p - 1) * (2 : ℝ) ^ (p - 2) *
          ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 + ‖y‖ ^ (p - 2) * ‖y‖ ^ 2) := by ring
    _ = p * (p - 1) * (2 : ℝ) ^ (p - 2) *
          ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 + ‖y‖ ^ p) := by rw [hy_pow]

private lemma regNormPow_upper_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y : H) :
    (‖x + y‖ ^ 2 + ε) ^ (p / 2) - (‖x‖ ^ 2 + ε) ^ (p / 2) -
        p * (‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x, y⟫_ℝ ≤
      (1 / 2 : ℝ) * p * (p - 1) * (2 : ℝ) ^ (p - 2) *
        ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 + ‖y‖ ^ p) := by
  let g : ℝ → ℝ := fun u ↦ (‖x + u • y‖ ^ 2 + ε) ^ (p / 2)
  let g' : ℝ → ℝ := fun u ↦ p * (‖x + u • y‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪x + u • y, y⟫_ℝ
  let C : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2) *
    ((‖x‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖y‖ ^ 2 + ‖y‖ ^ p)
  have h1_anti : AntitoneOn (fun u ↦ g' u - C * u) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun u _ ↦ ((hasDerivAt_regNormPow_deriv hε x y u).sub
        ((hasDerivAt_id u).const_mul C)).continuousAt.continuousWithinAt)
      (fun u _ ↦ ((hasDerivAt_regNormPow_deriv hε x y u).sub
        ((hasDerivAt_id u).const_mul C)).hasDerivWithinAt) fun u hu ↦ ?_
    simpa using sub_nonpos.mpr (regNormPow_second_deriv_le hp hε x y (interior_subset hu))
  have h2_anti : AntitoneOn (fun u ↦ g u - g' 0 * u - (C / 2) * u ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun u _ ↦ (((hasDerivAt_regNormPow hε x y u).sub ((hasDerivAt_id u).const_mul (g' 0))).sub
        ((hasDerivAt_pow 2 u).const_mul (C / 2))).continuousAt.continuousWithinAt)
      (fun u _ ↦ (((hasDerivAt_regNormPow hε x y u).sub ((hasDerivAt_id u).const_mul (g' 0))).sub
        ((hasDerivAt_pow 2 u).const_mul (C / 2))).hasDerivWithinAt) fun u hu ↦ ?_
    have h := h1_anti (Set.left_mem_Icc.mpr zero_le_one) (interior_subset hu) (interior_subset hu).1
    simp only [mul_zero, sub_zero] at h
    dsimp only [g'] at h
    linarith [show C / 2 * ((2 : ℕ) * u ^ (2 - 1)) = C * u by push_cast; ring]
  have hfin := h2_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [g, g', zero_smul, add_zero, one_smul, mul_zero, sub_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow] at hfin
  dsimp only [C] at hfin; linarith

private lemma integrable_regNormPow {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] {v : Ω → H} {p ε : ℝ} (hp : 2 ≤ p)
    (hε : 0 ≤ ε) (hv : MemLp v (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ (‖v ω‖ ^ 2 + ε) ^ (p / 2)) P := by
  have hp_pos : 0 < p := by linarith
  have h_aesm : AEStronglyMeasurable (fun ω ↦ (‖v ω‖ ^ 2 + ε) ^ (p / 2)) P :=
    ((by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2 + ε).rpow_const fun _ ↦
      Or.inr (by linarith : 0 ≤ p / 2)).comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (p / 2) * (‖v ω‖ ^ p + ε ^ (p / 2))) P := by
    have hv_p : Integrable (fun ω ↦ ‖v ω‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hv.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
    exact (hv_p.add (integrable_const (ε ^ (p / 2)))).const_mul ((2 : ℝ) ^ (p / 2))
  refine hdom.mono' h_aesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hmax : (max (‖v ω‖ ^ 2) ε) ^ (p / 2) ≤ (‖v ω‖ ^ 2) ^ (p / 2) + ε ^ (p / 2) := by
    rcases le_total (‖v ω‖ ^ 2) ε with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (sq_nonneg ‖v ω‖) (p / 2)]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hε (p / 2)]
  have hnorm_p : (‖v ω‖ ^ 2) ^ (p / 2) = ‖v ω‖ ^ p := by
    rw [← Real.rpow_natCast ‖v ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  have hsum_le : ‖v ω‖ ^ 2 + ε ≤ 2 * max (‖v ω‖ ^ 2) ε := by
    linarith [le_max_left (‖v ω‖ ^ 2) ε, le_max_right (‖v ω‖ ^ 2) ε]
  calc (‖v ω‖ ^ 2 + ε) ^ (p / 2)
      ≤ (2 * max (‖v ω‖ ^ 2) ε) ^ (p / 2) := Real.rpow_le_rpow (by positivity) hsum_le (by linarith)
    _ = (2 : ℝ) ^ (p / 2) * (max (‖v ω‖ ^ 2) ε) ^ (p / 2) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (2 : ℝ) ^ (p / 2) * (‖v ω‖ ^ p + ε ^ (p / 2)) := by rw [← hnorm_p]; gcongr

private lemma holder_regNormPow_sub_one {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] {v : Ω → H} {p ε : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hv : MemLp v (ENNReal.ofReal p) P) :
    ∫ ω, (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1) ∂P ≤
      (∫ ω, (‖v ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp_gt
  set r : ℝ := p / (p - 2)
  set s : ℝ := p / 2
  have hrs : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hp2_pos).mpr (by linarith), ?_⟩
    dsimp only [r, s]; field_simp [hp_pos.ne', hp2_pos.ne']; ring
  let f : Ω → ℝ := fun ω ↦ (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1)
  have hf_aesm : AEStronglyMeasurable f P :=
    ((by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2 + ε).rpow_const fun x ↦
      Or.inl (by positivity : ‖x‖ ^ 2 + ε ≠ 0)).comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hf_pow : (fun ω ↦ ‖f ω‖ ^ r) = fun ω ↦ (‖v ω‖ ^ 2 + ε) ^ (p / 2) := by
    ext ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    dsimp only [f, r]
    rw [← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hp2_pos.ne']
  have hf_Lp : MemLp f (ENNReal.ofReal r) P := by
    rw [← integrable_norm_rpow_iff hf_aesm (by simp [hrs.pos]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hrs.pos.le, hf_pow]
    exact integrable_regNormPow hp hε.le hv
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg hrs
    (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (by positivity) _)
    (Eventually.of_forall fun _ ↦ zero_le_one) hf_Lp (memLp_const 1)
  simp only [mul_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul] at hmul
  have hpow' : (fun ω ↦ f ω ^ r) = fun ω ↦ (‖v ω‖ ^ 2 + ε) ^ (p / 2) := by
    ext ω; dsimp only [f, r]; rw [← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hp2_pos.ne']
  have hr_inv : 1 / r = (p - 2) / p := by dsimp only [r]; field_simp [hp_pos.ne', hp2_pos.ne']
  rwa [hpow', hr_inv] at hmul

private lemma memLp_regNormPow_grad_smul {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Ω → H} {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hv : MemLp v (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ (p * (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1)) • v ω) (ENNReal.ofReal (p / (p - 1))) P := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  let φ : H → H := fun x ↦ (p * (‖x‖ ^ 2 + ε) ^ (p / 2 - 1)) • x
  have hφ_cont : Continuous φ :=
    (continuous_const.mul ((by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2 + ε).rpow_const fun x ↦
      Or.inl (by positivity : ‖x‖ ^ 2 + ε ≠ 0))).smul continuous_id
  have h_aesm : AEStronglyMeasurable (fun ω ↦ φ (v ω)) P :=
    hφ_cont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff h_aesm (by simp [hq_pos]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  have hdom : Integrable (fun ω ↦ p ^ q * (‖v ω‖ ^ 2 + ε) ^ (p / 2)) P :=
    (integrable_regNormPow hp hε.le hv).const_mul (p ^ q)
  have hnorm_aesm : AEStronglyMeasurable (fun ω ↦ ‖φ (v ω)‖ ^ q) P :=
    ((continuous_norm.comp hφ_cont).rpow_const fun _ ↦
      Or.inr hq_pos.le).comp_aestronglyMeasurable hv.aestronglyMeasurable
  refine hdom.mono' hnorm_aesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have h_pt : ‖φ (v ω)‖ ≤ p * (‖v ω‖ ^ 2 + ε) ^ ((p - 1) / 2) := by
    have hbase_pos : 0 < ‖v ω‖ ^ 2 + ε := by positivity
    have hnorm_le : ‖v ω‖ ≤ (‖v ω‖ ^ 2 + ε) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [hε])
    have hsc_nn : 0 ≤ p * (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1) :=
      mul_nonneg hp_pos.le (Real.rpow_nonneg hbase_pos.le _)
    calc ‖φ (v ω)‖
        = p * (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1) * ‖v ω‖ := by
          dsimp only [φ]; rw [norm_smul, Real.norm_of_nonneg hsc_nn]
      _ ≤ p * (‖v ω‖ ^ 2 + ε) ^ (p / 2 - 1) * (‖v ω‖ ^ 2 + ε) ^ (1 / 2 : ℝ) := by gcongr
      _ = p * (‖v ω‖ ^ 2 + ε) ^ ((p - 1) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hbase_pos]; congr 2; ring
  calc ‖φ (v ω)‖ ^ q
      ≤ (p * (‖v ω‖ ^ 2 + ε) ^ ((p - 1) / 2)) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) h_pt hq_pos.le
    _ = p ^ q * ((‖v ω‖ ^ 2 + ε) ^ ((p - 1) / 2)) ^ q :=
        Real.mul_rpow hp_pos.le (Real.rpow_nonneg (by positivity) _)
    _ = p ^ q * (‖v ω‖ ^ 2 + ε) ^ (p / 2) := by
        rw [← Real.rpow_mul (by positivity)]; congr 2; dsimp only [q]; field_simp [hp1_pos.ne']

private lemma holderConjugate_ennreal_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos hp1_pos
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one]
  congr 1; field_simp [hp_pos.ne', hp1_pos.ne']; ring

private lemma integral_regNormPow_inductive {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} (h_indep : iIndepFun X P) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (t : Finset ι) (hmean : ∀ i ∈ t, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i ∈ t, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, (‖∑ i ∈ t, X i ω‖ ^ 2 + ε) ^ (p / 2) ∂P ≤
      ε ^ (p / 2) +
        (1 / 2 : ℝ) * p * (p - 1) * (2 : ℝ) ^ (p - 2) *
          ((∫ ω, (‖∑ i ∈ t, X i ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
              (∑ i ∈ t, ∫ ω, ‖X i ω‖ ^ 2 ∂P) +
            ∑ i ∈ t, ∫ ω, ‖X i ω‖ ^ p ∂P) := by
  classical
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hpq := holderConjugate_ennreal_of_two_le hp
  set K : ℝ := (1 / 2 : ℝ) * p * (p - 1) * (2 : ℝ) ^ (p - 2)
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ p - 1 := by linarith
    dsimp only [K]; positivity
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero,
      le_refl]
  | insert a s ha ih =>
    have hmean_s : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0 := fun i hi ↦ hmean i (Finset.mem_insert_of_mem hi)
    have hLp_s : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P :=
      fun i hi ↦ hLp i (Finset.mem_insert_of_mem hi)
    have hmean_a : ∫ ω, X a ω ∂P = 0 := hmean a (Finset.mem_insert_self a s)
    have hLp_a : MemLp (X a) (ENNReal.ofReal p) P := hLp a (Finset.mem_insert_self a s)
    have hS_Lp : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P := memLp_finsetSum s hLp_s
    have hS'_Lp : MemLp (fun ω ↦ ∑ i ∈ insert a s, X i ω) (ENNReal.ofReal p) P :=
      memLp_finsetSum (insert a s) hLp
    let S : Ω → H := fun ω ↦ ∑ i ∈ s, X i ω
    let S' : Ω → H := fun ω ↦ ∑ i ∈ insert a s, X i ω
    have hS'_eq : ∀ ω, S' ω = S ω + X a ω := fun ω ↦ by
      dsimp only [S', S]; rw [Finset.sum_insert ha, add_comm]
    have hind_SX : IndepFun S (X a) P :=
      h_indep.indepFun_finsetSum_of_aestronglyMeasurable ha
        (fun i hi ↦ (hLp_s i hi).aestronglyMeasurable) hLp_a.aestronglyMeasurable
    let φ : H → H := fun x ↦ (p * (‖x‖ ^ 2 + ε) ^ (p / 2 - 1)) • x
    have hφ_cont : Continuous φ :=
      (continuous_const.mul ((by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2 + ε).rpow_const fun x ↦
        Or.inl (by positivity))).smul continuous_id
    let U : Ω → H := fun ω ↦ φ (S ω)
    have hU_Lp : MemLp U (ENNReal.ofReal (p / (p - 1))) P :=
      memLp_regNormPow_grad_smul hp hε hS_Lp
    have hind_UX : IndepFun U (X a) P := hind_SX.comp hφ_cont.measurable measurable_id
    have hU_inner_zero : ∫ ω, ⟪U ω, X a ω⟫_ℝ ∂P = 0 :=
      hind_UX.integral_inner_eq_zero_of_holderConjugate hpq hU_Lp hLp_a hmean_a
    have hU_inner_int : Integrable (fun ω ↦ ⟪U ω, X a ω⟫_ℝ) P :=
      integrable_inner_of_memLp hpq hU_Lp hLp_a
    have hU_inner_eq : ∀ ω, ⟪U ω, X a ω⟫_ℝ = p * (‖S ω‖ ^ 2 + ε) ^ (p / 2 - 1) * ⟪S ω, X a ω⟫_ℝ :=
      fun ω ↦ by dsimp only [U, φ]; rw [real_inner_smul_left]
    have hF_S_int : Integrable (fun ω ↦ (‖S ω‖ ^ 2 + ε) ^ (p / 2)) P :=
      integrable_regNormPow hp hε.le hS_Lp
    have hF_S'_int : Integrable (fun ω ↦ (‖S' ω‖ ^ 2 + ε) ^ (p / 2)) P :=
      integrable_regNormPow hp hε.le hS'_Lp
    have hmono : ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P ≤
        ∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P := by
      have h_lhs : ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P =
          ∫ ω, ((‖S ω‖ ^ 2 + ε) ^ (p / 2) + ⟪U ω, X a ω⟫_ℝ) ∂P := by
        rw [integral_add hF_S_int hU_inner_int, hU_inner_zero, add_zero]
      rw [h_lhs]
      refine integral_mono (hF_S_int.add hU_inner_int) hF_S'_int fun ω ↦ ?_
      rw [hS'_eq ω, hU_inner_eq ω]
      exact regNormPow_lower_bound hp hε (S ω) (X a ω)
    let ψ₁ : H → ℝ := fun x ↦ (‖x‖ ^ 2 + ε) ^ (p / 2 - 1)
    let ψ₂ : H → ℝ := fun x ↦ ‖x‖ ^ 2
    have hψ₁_cont : Continuous ψ₁ :=
      (by fun_prop : Continuous fun x : H ↦ ‖x‖ ^ 2 + ε).rpow_const fun x ↦ Or.inl (by positivity)
    have hψ₂_cont : Continuous ψ₂ := by fun_prop
    have hψ₁_aesm : AEStronglyMeasurable (fun ω ↦ ψ₁ (S ω)) P :=
      hψ₁_cont.comp_aestronglyMeasurable hS_Lp.aestronglyMeasurable
    have hψ₂_aesm : AEStronglyMeasurable (fun ω ↦ ψ₂ (X a ω)) P :=
      hψ₂_cont.comp_aestronglyMeasurable hLp_a.aestronglyMeasurable
    have hind_cross : IndepFun (fun ω ↦ ψ₁ (S ω)) (fun ω ↦ ψ₂ (X a ω)) P :=
      hind_SX.comp hψ₁_cont.measurable hψ₂_cont.measurable
    have hψ₁_int : Integrable (fun ω ↦ ψ₁ (S ω)) P := by
      rcases eq_or_lt_of_le hp with rfl | hp_gt
      · simp [ψ₁]
      · have hp_r : MemLp (fun ω ↦ ψ₁ (S ω)) (ENNReal.ofReal (p / (p - 2))) P := by
          have hp2_pos : 0 < p - 2 := sub_pos.mpr hp_gt
          have hq_pos : 0 < p / (p - 2) := div_pos hp_pos hp2_pos
          rw [← integrable_norm_rpow_iff hψ₁_aesm (by simp [hq_pos]) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hq_pos.le]
          refine hF_S_int.congr (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [ψ₁]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
          congr 1; field_simp [hp2_pos.ne']
        have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 2)) := by
          simpa using ENNReal.ofReal_le_ofReal ((one_le_div (sub_pos.mpr hp_gt)).mpr (by linarith))
        exact hp_r.integrable h1_le
    have hψ₂_int : Integrable (fun ω ↦ ψ₂ (X a ω)) P := by
      simpa [ψ₂] using (hLp_a.mono_exponent h2le).integrable_norm_rpow (by norm_num)
        ENNReal.ofNat_ne_top
    have hcross_int : Integrable (fun ω ↦ ψ₁ (S ω) * ψ₂ (X a ω)) P :=
      hind_cross.integrable_mul hψ₁_int hψ₂_int
    have hcross_eq : ∫ ω, ψ₁ (S ω) * ψ₂ (X a ω) ∂P =
        (∫ ω, ψ₁ (S ω) ∂P) * ∫ ω, ψ₂ (X a ω) ∂P :=
      hind_cross.integral_fun_mul_eq_mul_integral hψ₁_aesm hψ₂_aesm
    have ha_p_int : Integrable (fun ω ↦ ‖X a ω‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        hLp_a.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
    have hstep_int :
        ∫ ω, ((‖S' ω‖ ^ 2 + ε) ^ (p / 2) - (‖S ω‖ ^ 2 + ε) ^ (p / 2) - ⟪U ω, X a ω⟫_ℝ) ∂P ≤
          ∫ ω, K * (ψ₁ (S ω) * ψ₂ (X a ω) + ‖X a ω‖ ^ p) ∂P := by
      refine integral_mono ((hF_S'_int.sub hF_S_int).sub hU_inner_int)
        ((hcross_int.add ha_p_int).const_mul K) fun ω ↦ ?_
      rw [hS'_eq ω, hU_inner_eq ω]
      exact regNormPow_upper_bound hp hε (S ω) (X a ω)
    have hdiff_int :
        Integrable (fun ω ↦ (‖S' ω‖ ^ 2 + ε) ^ (p / 2) - (‖S ω‖ ^ 2 + ε) ^ (p / 2)) P :=
      hF_S'_int.sub hF_S_int
    rw [integral_sub hdiff_int hU_inner_int, integral_sub hF_S'_int hF_S_int,
      hU_inner_zero, sub_zero, integral_const_mul, integral_add hcross_int ha_p_int, hcross_eq]
      at hstep_int
    have h_holder := holder_regNormPow_sub_one hp hε hS_Lp
    have h_mono_pow : (∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) ≤
        (∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) hmono
        (div_nonneg (by linarith) hp_pos.le)
    have h_ih := ih hmean_s hLp_s
    have h_ih' : ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P ≤
        ε ^ (p / 2) + K * ((∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
            (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) + ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P) := by
      refine h_ih.trans ?_
      have hs2_nn : 0 ≤ ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      gcongr
    have h_xa2_nn : 0 ≤ ∫ ω, ‖X a ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : (∫ ω, ψ₁ (S ω) ∂P) * ∫ ω, ψ₂ (X a ω) ∂P ≤
        (∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) * ∫ ω, ‖X a ω‖ ^ 2 ∂P :=
      mul_le_mul_of_nonneg_right (h_holder.trans h_mono_pow) h_xa2_nn
    have hstep_bound :
        ∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P - ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P ≤
          K * ((∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
            ∫ ω, ‖X a ω‖ ^ 2 ∂P + ∫ ω, ‖X a ω‖ ^ p ∂P) :=
      hstep_int.trans (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) hK_nn)
    calc ∫ ω, (‖∑ i ∈ insert a s, X i ω‖ ^ 2 + ε) ^ (p / 2) ∂P
        = ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P +
            (∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P - ∫ ω, (‖S ω‖ ^ 2 + ε) ^ (p / 2) ∂P) := by
          dsimp only [S']; ring
      _ ≤ (ε ^ (p / 2) + K * ((∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
              (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) + ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P)) +
            K * ((∫ ω, (‖S' ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
              ∫ ω, ‖X a ω‖ ^ 2 ∂P + ∫ ω, ‖X a ω‖ ^ p ∂P) :=
          add_le_add h_ih' hstep_bound
      _ = ε ^ (p / 2) +
            K * ((∫ ω, (‖∑ i ∈ insert a s, X i ω‖ ^ 2 + ε) ^ (p / 2) ∂P) ^ ((p - 2) / p) *
                (∑ i ∈ insert a s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) +
              ∑ i ∈ insert a s, ∫ ω, ‖X i ω‖ ^ p ∂P) := by
          dsimp only [S']; rw [Finset.sum_insert ha, Finset.sum_insert ha]; ring

private lemma integral_norm_pow_sum_le_max_hilbert {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P ≤
      max ((p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) *
          (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ (p / 2))
        ((p * (p - 1) * (2 : ℝ) ^ (p - 2)) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P) := by
  have hp_pos : 0 < p := by linarith
  set M : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2)
  set B2 : ℝ := ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P
  set Bp : ℝ := ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P
  set R : ℝ := max (M ^ (p / 2) * B2 ^ (p / 2)) (M * Bp)
  have hS_Lp : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P := memLp_finsetSum s hLp
  have hS_int : Integrable (fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      hS_Lp.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
  have h_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P ≤ R + 2 * ε ^ (p / 2) := by
    intro ε hε
    have h_ind := integral_regNormPow_inductive h_indep hp hε s hmean hLp
    set I : ℝ := ∫ ω, (‖∑ i ∈ s, X i ω‖ ^ 2 + ε) ^ (p / 2) ∂P
    set A : ℝ := I ^ (1 / p)
    have hF_int : Integrable (fun ω ↦ (‖∑ i ∈ s, X i ω‖ ^ 2 + ε) ^ (p / 2)) P :=
      integrable_regNormPow hp hε.le hS_Lp
    have hI_ge : ε ^ (p / 2) ≤ I := by
      have hconst := integral_const (μ := P) (ε ^ (p / 2))
      rw [probReal_univ, one_smul] at hconst
      rw [← hconst]
      exact integral_mono (integrable_const _) hF_int fun ω ↦
        Real.rpow_le_rpow hε.le (by linarith [sq_nonneg ‖∑ i ∈ s, X i ω‖]) (by linarith)
    have hI_pos : 0 < I := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hI_ge
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hI_pos _
    have hAp_eq : A ^ p = I := by
      dsimp only [A]; rw [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hAp2_eq : A ^ (p - 2) = I ^ ((p - 2) / p) := by
      dsimp only [A]; rw [← Real.rpow_mul hI_pos.le]; congr 1; field_simp [hp_pos.ne']
    have h_lhs_le : ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P ≤ A ^ p := by
      rw [hAp_eq]
      refine integral_mono hS_int hF_int fun ω ↦ ?_
      have h_eq : ‖∑ i ∈ s, X i ω‖ ^ p = (‖∑ i ∈ s, X i ω‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
      rw [h_eq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
    have h_alg : A ^ p ≤ ε ^ (p / 2) + (1 / 2 : ℝ) * M * (A ^ (p - 2) * B2 + Bp) := by
      rw [hAp_eq, hAp2_eq]; refine h_ind.trans_eq ?_; dsimp only [M, B2, Bp]; ring
    have hA_bound : A ^ p ≤ R + 2 * ε ^ (p / 2) := by
      by_cases hsplit : (1 / 2 : ℝ) * M * A ^ (p - 2) * B2 ≤ (1 / 2 : ℝ) * A ^ p
      · have h1 : A ^ p ≤ 2 * ε ^ (p / 2) + M * Bp := by linarith
        linarith [le_max_right (M ^ (p / 2) * B2 ^ (p / 2)) (M * Bp)]
      · push Not at hsplit
        have hAp_split : A ^ p = A ^ 2 * A ^ (p - 2) := by
          rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA_pos]; ring_nf
        have hAp2_pos : 0 < A ^ (p - 2) := Real.rpow_pos_of_pos hA_pos _
        have h2 : (1 / 2 : ℝ) * A ^ 2 < (1 / 2 : ℝ) * M * B2 := by
          nlinarith [show (1 / 2 : ℝ) * A ^ p = ((1 / 2 : ℝ) * A ^ 2) * A ^ (p - 2) by
            rw [hAp_split]; ring,
            show (1 / 2 : ℝ) * M * A ^ (p - 2) * B2 = ((1 / 2 : ℝ) * M * B2) * A ^ (p - 2) by
              ring]
        have hA2_le : A ^ 2 ≤ M * B2 := by linarith
        have hM_nn : 0 ≤ M := by linarith [two_le_hilbert_rosenthal_radicand hp]
        have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hrpow : A ^ p ≤ M ^ (p / 2) * B2 ^ (p / 2) := by
          calc A ^ p = (A ^ 2) ^ (p / 2) := by
                rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]; ring_nf
            _ ≤ (M * B2) ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg _) hA2_le (by linarith)
            _ = M ^ (p / 2) * B2 ^ (p / 2) := Real.mul_rpow hM_nn hB2_nn
        have hε_nn : 0 ≤ 2 * ε ^ (p / 2) := by positivity
        linarith [le_max_left (M ^ (p / 2) * B2 ^ (p / 2)) (M * Bp)]
    exact h_lhs_le.trans hA_bound
  by_contra! hlt
  set δ : ℝ := (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P) - R
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε : ℝ := min 1 (δ / 4)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith)
  have hε_pow : ε ^ (p / 2) ≤ ε := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε_pos (min_le_left 1 (δ / 4)) (by linarith : 1 ≤ p / 2)
  have h_le := h_eps ε hε_pos
  have : ε ≤ δ / 4 := min_le_right 1 (δ / 4)
  linarith

/-- **Hilbert-space Rosenthal moment inequality (`p`-th moment sum form, `p ≥ 2`)**: for any
finite mutually independent centered `L^p` family `(X i)_{i ∈ s}` taking values in a real
Hilbert space `H` (without requiring `[SecondCountableTopology H]`),
`∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P` is bounded by
`(p * (p - 1) * 2 ^ (p - 2)) ^ (p / 2) * (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ (p / 2)`
plus `(p * (p - 1) * 2 ^ (p - 2)) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P`. -/
theorem integral_norm_pow_sum_le_hilbert_rosenthal
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P ≤
      (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) *
          (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ (p / 2) +
        (p * (p - 1) * (2 : ℝ) ^ (p - 2)) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P := by
  have ha : 0 ≤ (p * (p - 1) * (2 : ℝ) ^ (p - 2)) ^ (p / 2) *
      (∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P) ^ (p / 2) :=
    mul_nonneg (Real.rpow_nonneg (by linarith [two_le_hilbert_rosenthal_radicand hp]) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _)
  have hb : 0 ≤ (p * (p - 1) * (2 : ℝ) ^ (p - 2)) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P :=
    mul_nonneg (by linarith [two_le_hilbert_rosenthal_radicand hp])
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  exact (integral_norm_pow_sum_le_max_hilbert hp h_indep hmean hLp).trans
    (max_le_add_of_nonneg ha hb)

/-- **Hilbert-space Rosenthal `L^p` norm inequality (`p ≥ 2`)**: for any finite mutually
independent centered `L^p` family `(X i)_{i ∈ s}` taking values in a real Hilbert space `H`
(without requiring `[SecondCountableTopology H]`), `‖∑ i ∈ s, X i‖_p` is bounded by
`ENNReal.ofReal (hilbertRosenthalConst p)` times
`max (‖∑ i ∈ s, X i‖_2) ((∑ i ∈ s, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_sum_le_hilbert_rosenthal
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} {s : Finset ι} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hilbertRosenthalConst p) *
        max (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P)
          ((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)) := by
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 P := fun i hi ↦ (hLp i hi).mono_exponent h2le
  have hS_Lp : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P := memLp_finsetSum s hLp
  set M : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2)
  have hM_ge1 : 1 ≤ M := by linarith [two_le_hilbert_rosenthal_radicand hp]
  have hM_le : M ≤ M ^ (p / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith : 1 ≤ p / 2)
  set B2 : ℝ := ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P
  set Bp : ℝ := ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂P
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hBp_nn : 0 ≤ Bp := Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h_real_max : ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂P ≤ M ^ (p / 2) * max (B2 ^ (p / 2)) Bp := by
    refine (integral_norm_pow_sum_le_max_hilbert hp h_indep hmean hLp).trans (max_le ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    · exact (mul_le_mul_of_nonneg_right hM_le hBp_nn).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  have h_enn : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P) ^ p ≤
      ENNReal.ofReal (M ^ (p / 2)) * max (ENNReal.ofReal (B2 ^ (p / 2))) (ENNReal.ofReal Bp) := by
    rw [eLpNorm_rpow_eq_ofReal_integral hp_pos hS_Lp]
    refine (ENNReal.ofReal_le_ofReal h_real_max).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ENNReal.ofReal_max]
  have hB2_enn : ENNReal.ofReal (B2 ^ (p / 2)) = (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ p := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hS_2sq : (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ (2 : ℝ) = ENNReal.ofReal B2 := by
      dsimp only [B2]; rw [← h_indep.integral_norm_sum_sq_eq_hilbert hmean hL2]
      have h := eLpNorm_rpow_eq_ofReal_integral (p := 2) (by norm_num) (h2 ▸ memLp_finsetSum s hL2)
      simp only [Real.rpow_two] at h; rwa [← h2] at h
    calc ENNReal.ofReal (B2 ^ (p / 2))
        = (ENNReal.ofReal B2) ^ (p / 2) :=
          (ENNReal.ofReal_rpow_of_nonneg hB2_nn (by linarith)).symm
      _ = ((eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ (2 : ℝ)) ^ (p / 2) := by rw [hS_2sq]
      _ = (eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) 2 P) ^ p := by rw [← ENNReal.rpow_mul]; ring_nf
  have hBp_enn : ENNReal.ofReal Bp =
      (((∑ i ∈ s, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p))) ^ p := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    dsimp only [Bp]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun i hi ↦ (eLpNorm_rpow_eq_ofReal_integral hp_pos (hLp i hi)).symm
  have hC_enn : ENNReal.ofReal (M ^ (p / 2)) = (ENNReal.ofReal (hilbertRosenthalConst p)) ^ p := by
    rw [← hilbertRosenthalConst_rpow hp,
      ENNReal.ofReal_rpow_of_nonneg (hilbertRosenthalConst_nonneg p) hp_pos.le]
  rw [hB2_enn, hBp_enn, hC_enn, ← ENNReal.monotone_rpow_of_nonneg hp_pos.le |>.map_max,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at h_enn
  have hpow := ENNReal.rpow_le_rpow h_enn (by positivity : 0 ≤ 1 / p)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] using hpow

end

/-! ### Countable-series, supremum, and `L²`/`L^p` limit corollaries -/

section

/-- **Supremum form of the Hilbert-space Rosenthal inequality**: for any mutually independent
centered `L^p` family `X : ι → Ω → H` (`p ≥ 2`), the supremum over finite partial sums `s` of
`‖∑ i ∈ s, X i‖_p` is bounded by `hilbertRosenthalConst p` times the maximum of the `ℓ²` and
`ℓ^p` norm series. -/
theorem iSup_eLpNorm_finsetSum_le_hilbert_rosenthal
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} {p : ℝ} (hp : 2 ≤ p) (h_indep : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal p) P) :
    ⨆ s : Finset ι, eLpNorm (fun ω ↦ ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hilbertRosenthalConst p) *
        max ((∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          ((∑' i, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)) := by
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine iSup_le fun s ↦ (eLpNorm_sum_le_hilbert_rosenthal hp h_indep (fun i _ ↦ hmean i)
    (fun i _ ↦ hLp i)).trans ?_
  rw [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i)
    (fun i _ ↦ (hLp i).mono_exponent h2le)]
  gcongr
  · exact sum_le_tsum _
  · exact sum_le_tsum _

private lemma exists_monotone_tendsto_finset_atTop {ι : Type*} [Countable ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ Tendsto s atTop atTop := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ι)
  let step : ℕ → Finset ι → Finset ι := fun n acc ↦ match e n with
    | none => acc
    | some i => insert i acc
  let s : ℕ → Finset ι := Nat.rec ∅ step
  have hs_succ : ∀ n, s (n + 1) = step n (s n) := fun _ ↦ rfl
  have hstep_sub : ∀ n acc, acc ⊆ step n acc := fun n acc ↦ by
    dsimp only [step]
    cases e n with
    | none => exact le_rfl
    | some i => exact Finset.subset_insert i acc
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    rw [hs_succ]; exact hstep_sub n (s n)
  refine ⟨s, hs_mono, Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_⟩
  choose f hf using fun i : t ↦ he (some i.val)
  refine ⟨t.attach.sup (fun i ↦ f i + 1), fun n hn i hi ↦ ?_⟩
  have hlt : f ⟨i, hi⟩ + 1 ≤ n := (Finset.le_sup (Finset.mem_attach t ⟨i, hi⟩)).trans hn
  have hmem : i ∈ s (f ⟨i, hi⟩ + 1) := by
    rw [hs_succ]; dsimp only [step]; rw [hf ⟨i, hi⟩]; exact Finset.mem_insert_self i _
  exact hs_mono hlt hmem

private lemma tendsto_eLpNorm_two_neg_sub {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] {X : ι → Ω → H} {Y : Ω → H} {s : ℕ → Finset ι}
    (hs_top : Tendsto s atTop atTop)
    (hlim : Tendsto (fun t : Finset ι ↦ eLpNorm (fun ω ↦ Y ω - ∑ i ∈ t, X i ω) 2 P)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∑ i ∈ s n, X i ω - Y ω) 2 P) atTop (𝓝 0) := by
  refine (hlim.comp hs_top).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hfn : (fun ω ↦ ∑ i ∈ s n, X i ω - Y ω) = -(fun ω ↦ Y ω - ∑ i ∈ s n, X i ω) := by
    ext ω; simp
  rw [hfn, eLpNorm_neg]

/-- **Countable `L²` Pythagorean norm identity**: if `[Countable ι]` and the finite partial sums
`∑ i ∈ s, X i` converge in `L²(P)` to `Y` along `atTop : Filter (Finset ι)`, then
`eLpNorm Y 2 P = (∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_two_eq_tsum_of_tendsto_eLpNorm_two
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [Countable ι] {X : ι → Ω → H} {Y : Ω → H}
    (h_indep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hL2 : ∀ i, MemLp (X i) 2 P)
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun ω ↦ Y ω - ∑ i ∈ s, X i ω) 2 P)
      atTop (𝓝 0)) :
    eLpNorm Y 2 P = (∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨s, _, hs_top⟩ := exists_monotone_tendsto_finset_atTop (ι := ι)
  have hlim_seq := tendsto_eLpNorm_two_neg_sub hs_top hlim
  have h_im : TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s n, X i ω) atTop Y :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim_seq
  have hS_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s n, X i ω) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (s n) fun i _ ↦ (hL2 i).aestronglyMeasurable
  have h_each_le : ∀ t : Finset ι,
      eLpNorm (fun ω ↦ ∑ i ∈ t, X i ω) 2 P ≤ eLpNorm Y 2 P := fun t ↦ by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hs_top t
    have h_ge : ∀ n ≥ N, eLpNorm (fun ω ↦ ∑ i ∈ t, X i ω) 2 P ≤
        eLpNorm Y 2 P + eLpNorm (fun ω ↦ ∑ i ∈ s n, X i ω - Y ω) 2 P := fun n hn ↦ by
      have ht_le : eLpNorm (fun ω ↦ ∑ i ∈ t, X i ω) 2 P ≤
          eLpNorm (fun ω ↦ ∑ i ∈ s n, X i ω) 2 P := by
        rw [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i),
          h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i)]
        gcongr; exact hN n hn
      have h_eq : (Y + fun ω ↦ ∑ i ∈ s n, X i ω - Y ω) = fun ω ↦ ∑ i ∈ s n, X i ω := by
        ext ω; simp
      exact ht_le.trans (h_eq ▸ eLpNorm_add_le (p := 2) (μ := P) one_le_two)
    have h_ten : Tendsto (fun n ↦ eLpNorm Y 2 P + eLpNorm (fun ω ↦ ∑ i ∈ s n, X i ω - Y ω) 2 P)
        atTop (𝓝 (eLpNorm Y 2 P + 0)) := tendsto_const_nhds.add hlim_seq
    rw [add_zero] at h_ten
    exact ge_of_tendsto h_ten (eventually_atTop.mpr ⟨N, h_ge⟩)
  have h_le1 : (∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ eLpNorm Y 2 P := by
    have hsum_le : ∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ) ≤ (eLpNorm Y 2 P) ^ (2 : ℝ) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun t ↦ ?_
      have hpow := ENNReal.rpow_le_rpow (h_each_le t) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i),
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hpow
    calc (∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((eLpNorm Y 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = eLpNorm Y 2 P := by rw [← ENNReal.rpow_mul]; norm_num
  have h_le2 : eLpNorm Y 2 P ≤ (∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n ↦ ?_) h_im hS_aesm
    rw [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i)]
    gcongr; exact sum_le_tsum _
  exact le_antisymm h_le2 h_le1

/-- **Countable `L²`-limit Hilbert-space Rosenthal inequality (`p ≥ 2`)**: if `[Countable ι]`,
`X : ι → Ω → H` are mutually independent centered `L^p(P)` random variables, and
`∑ i ∈ s, X i → Y` in `L²(P)` along `atTop : Filter (Finset ι)`, then `‖Y‖_p` is bounded by
`ENNReal.ofReal (hilbertRosenthalConst p) * max ‖Y‖_2 ((∑' i, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm_two
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [Countable ι] {X : ι → Ω → H} {Y : Ω → H} {p : ℝ} (hp : 2 ≤ p)
    (h_indep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hlim : Tendsto (fun s : Finset ι ↦ eLpNorm (fun ω ↦ Y ω - ∑ i ∈ s, X i ω) 2 P)
      atTop (𝓝 0)) :
    eLpNorm Y (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hilbertRosenthalConst p) *
        max (eLpNorm Y 2 P) ((∑' i, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)) := by
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i ↦ (hLp i).mono_exponent h2le
  obtain ⟨s, _, hs_top⟩ := exists_monotone_tendsto_finset_atTop (ι := ι)
  have h_im : TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s n, X i ω) atTop Y :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (tendsto_eLpNorm_two_neg_sub hs_top hlim)
  have hS_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s n, X i ω) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (s n) fun i _ ↦ (hL2 i).aestronglyMeasurable
  have hY2_eq := eLpNorm_two_eq_tsum_of_tendsto_eLpNorm_two h_indep hmean hL2 hlim
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun n ↦ ?_) h_im hS_aesm
  refine (eLpNorm_sum_le_hilbert_rosenthal hp h_indep (fun i _ ↦ hmean i)
    (fun i _ ↦ hLp i)).trans ?_
  rw [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i), hY2_eq]
  gcongr
  · exact sum_le_tsum _
  · exact sum_le_tsum _

/-- **Countable `L^p`-limit Hilbert-space Rosenthal inequality (`p ≥ 2`)**: if `[Countable ι]`,
`X : ι → Ω → H` are mutually independent centered `L^p(P)` random variables, and
`∑ i ∈ s, X i → Y` in `L^p(P)` along `atTop : Filter (Finset ι)`, then `‖Y‖_p` is bounded by
`ENNReal.ofReal (hilbertRosenthalConst p) * max ‖Y‖_2 ((∑' i, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [Countable ι] {X : ι → Ω → H} {Y : Ω → H} {p : ℝ} (hp : 2 ≤ p)
    (h_indep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hlim : Tendsto (fun s : Finset ι ↦
        eLpNorm (fun ω ↦ Y ω - ∑ i ∈ s, X i ω) (ENNReal.ofReal p) P)
      atTop (𝓝 0)) :
    eLpNorm Y (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hilbertRosenthalConst p) *
        max (eLpNorm Y 2 P) ((∑' i, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)) := by
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hlim2 : Tendsto (fun s : Finset ι ↦ eLpNorm (fun ω ↦ Y ω - ∑ i ∈ s, X i ω) 2 P)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le h2le
  exact eLpNorm_le_hilbert_rosenthal_of_tendsto_eLpNorm_two hp h_indep hmean hLp hlim2

/-- **Almost-everywhere exhaustion Hilbert-space Rosenthal inequality (`p ≥ 2`)**: if
`s : ℕ → Finset ι` and `∑ i ∈ s n, X i → Y` almost surely, then `‖Y‖_p` is bounded by
`ENNReal.ofReal (hilbertRosenthalConst p)` times
`max ((∑' i, ‖X i‖_2 ^ 2) ^ (1 / 2)) ((∑' i, ‖X i‖_p ^ p) ^ (1 / p))`. -/
theorem eLpNorm_le_hilbert_rosenthal_of_tendsto_ae
    {Ω ι H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} {Y : Ω → H} {s : ℕ → Finset ι} {p : ℝ} (hp : 2 ≤ p)
    (h_indep : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ s n, X i ω) atTop (𝓝 (Y ω))) :
    eLpNorm Y (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (hilbertRosenthalConst p) *
        max ((∑' i, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          ((∑' i, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)) := by
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i ↦ (hLp i).mono_exponent h2le
  have hS_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s n, X i ω) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (s n) fun i _ ↦ (hL2 i).aestronglyMeasurable
  have hY_aesm : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop hS_aesm hae
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_) hS_aesm hY_aesm hae
  refine (eLpNorm_sum_le_hilbert_rosenthal hp h_indep (fun i _ ↦ hmean i)
    (fun i _ ↦ hLp i)).trans ?_
  rw [h_indep.eLpNorm_sum_two_eq_hilbert (fun i _ ↦ hmean i) (fun i _ ↦ hL2 i)]
  gcongr
  · exact sum_le_tsum _
  · exact sum_le_tsum _

end

/-! ### Non-vacuity and centering-sharpness witnesses -/

section

private lemma eLpNorm_id_rademacherMeasure {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    eLpNorm (id : ℝ → ℝ) q rademacherMeasure = 1 := by
  have hnorm : ∀ᵐ x ∂rademacherMeasure, ‖(id : ℝ → ℝ) x‖ = ‖(1 : ℝ)‖ :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono fun x hx ↦ by
      rcases hx with rfl | rfl <;> simp
  rw [eLpNorm_congr_norm_ae aestronglyMeasurable_id aestronglyMeasurable_const hnorm,
    eLpNorm_const (1 : ℝ) hq0 (NeZero.ne rademacherMeasure)]
  simp

/-- **Nontrivial 2D Hilbert-space witness and centering sharpness**:
1. On `(Fin 2 → ℝ, Measure.pi (fun _ ↦ rademacherMeasure))`, the orthogonal Rademacher
   variables `X i ω = ω i • EuclideanSpace.single i 1` (`EuclideanSpace ℝ (Fin 2)`) are
   mutually independent, centered, non-collinear (`⟪X 0 ω, X 1 ω⟫_ℝ = 0` with nonzero values),
   and in `L^p` for all `p ≥ 2`, with strictly positive sum norm satisfying the Hilbert–Rosenthal
   inequality.
2. Centering cannot be omitted: for every `p ≥ 2` and every finite constant `C < ⊤`, there exists
   `n : ℕ` for which the mutually independent constant variables `X _ _ = EuclideanSpace.single 0 1`
   on `(ℝ, rademacherMeasure)` belong to `L^p` yet violate the Hilbert–Rosenthal inequality with
   factor `C`. -/
theorem exists_nontrivial_hilbert_rosenthal_witness :
    (∃ (P : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P)
        (X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      iIndepFun X P ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∃ ω, ⟪X 0 ω, X 1 ω⟫_ℝ = 0 ∧ X 0 ω ≠ 0 ∧ X 1 ω ≠ 0) ∧
      ∀ p : ℝ, 2 ≤ p →
        (∀ i, MemLp (X i) (ENNReal.ofReal p) P) ∧
        0 < eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (hilbertRosenthalConst p) *
            max (eLpNorm (fun ω ↦ ∑ i, X i ω) 2 P)
              ((∑ i, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p))) ∧
    (∀ p : ℝ, 2 ≤ p → ∀ C : ℝ≥0∞, C < ⊤ →
      ∃ (n : ℕ) (X : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)),
        iIndepFun X rademacherMeasure ∧
        (∀ i, MemLp (X i) (ENNReal.ofReal p) rademacherMeasure) ∧
        C * max ((∑ i, (eLpNorm (X i) 2 rademacherMeasure) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
            ((∑ i, (eLpNorm (X i) (ENNReal.ofReal p) rademacherMeasure) ^ p) ^ (1 / p)) <
          eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) rademacherMeasure) := by
  refine ⟨?_, ?_⟩
  · let ν : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
    let P : Measure (Fin 2 → ℝ) := Measure.pi ν
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let X : Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ ω i • e i
    have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by simp [e]
    have hcoord_indep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hindep : iIndepFun X P :=
      hcoord_indep.comp (fun i r ↦ r • e i) fun i ↦
        (continuous_id.smul continuous_const).measurable
    have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
      have hmp := measurePreserving_eval ν i
      have hf_cont : Continuous (fun r : ℝ ↦ r • e i) := continuous_id.smul continuous_const
      change ∫ ω, (fun r : ℝ ↦ r • e i) (Function.eval i ω) ∂(Measure.pi ν) = 0
      rw [← integral_map hmp.aemeasurable hf_cont.aestronglyMeasurable, hmp.map_eq,
        integral_smul_const, integral_id_rademacherMeasure, zero_smul]
    have heLp_q : ∀ (q : ℝ≥0∞), q ≠ 0 → ∀ i : Fin 2, eLpNorm (X i) q P = 1 := fun q hq0 i ↦ by
      have hmp := measurePreserving_eval ν i
      have hnorm : ∀ᵐ ω ∂P, ‖X i ω‖ = ‖Function.eval i ω‖ := Eventually.of_forall fun ω ↦ by
        simp [X, norm_smul, he_norm i]
      have hX_aesm : AEStronglyMeasurable (X i) P :=
        (continuous_id.smul continuous_const).comp_aestronglyMeasurable
          hmp.aemeasurable.aestronglyMeasurable
      rw [eLpNorm_congr_norm_ae hX_aesm hmp.aemeasurable.aestronglyMeasurable hnorm]
      change eLpNorm (id ∘ Function.eval i) q (Measure.pi ν) = 1
      rw [← eLpNorm_map_measure aestronglyMeasurable_id hmp.aemeasurable, hmp.map_eq]
      exact eLpNorm_id_rademacherMeasure hq0
    have hnoncol : ∃ ω, ⟪X 0 ω, X 1 ω⟫_ℝ = 0 ∧ X 0 ω ≠ 0 ∧ X 1 ω ≠ 0 := by
      refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
      · simp [X, e, PiLp.inner_apply]
      · intro h0; have := congrArg norm h0; simp [X, he_norm 0] at this
      · intro h1; have := congrArg norm h1; simp [X, he_norm 1] at this
    refine ⟨P, inferInstance, X, hindep, hmean, hnoncol, fun p hp ↦ ?_⟩
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    have hLp : ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal p) P := fun i ↦ by
      rw [memLp_iff_eLpNorm_of_ne_zero hp0, heLp_q (ENNReal.ofReal p) hp0 i]
      exact ENNReal.one_lt_top
    have hpos : 0 < eLpNorm (fun ω ↦ ∑ i, X i ω) (ENNReal.ofReal p) P := by
      refine lt_of_lt_of_le ?_ (eLpNorm_le_eLpNorm_of_exponent_le (μ := P) h2le)
      rw [hindep.eLpNorm_sum_two_eq_hilbert (s := Finset.univ)
        (fun i _ ↦ hmean i) (fun i _ ↦ (hLp i).mono_exponent h2le)]
      simp only [heLp_q 2 (by norm_num), ENNReal.one_rpow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
      exact ENNReal.rpow_pos (by norm_num) (by norm_num)
    exact ⟨hLp, hpos, eLpNorm_sum_le_hilbert_rosenthal hp hindep (fun i _ ↦ hmean i)
      (fun i _ ↦ hLp i)⟩
  · intro p hp C hC_lt_top
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
    obtain ⟨m, hm⟩ := exists_nat_gt C.toReal
    let n : ℕ := (m + 1) ^ 2
    have hn_pos : (0 : ℝ) < n := by positivity
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let X : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
    have hindep : iIndepFun X rademacherMeasure := by
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_
      by_cases hall : ∀ i ∈ S, e₀ ∈ sets i
      · have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
        have hR : ∀ i ∈ S, rademacherMeasure (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
          rw [show X i ⁻¹' sets i = Set.univ by ext ω; simp [X, hall i hi], measure_univ]
        rw [hL, measure_univ, Finset.prod_eq_one hR]
      · push Not at hall
        obtain ⟨i₀, hi₀S, hi₀⟩ := hall
        have hL : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨i₀, hi₀S, hi₀⟩
        have hzero : rademacherMeasure (X i₀ ⁻¹' sets i₀) = 0 := by
          rw [show X i₀ ⁻¹' sets i₀ = ∅ by ext ω; simp [X, hi₀], measure_empty]
        rw [hL, measure_empty, Finset.prod_eq_zero hi₀S hzero]
    have hLp : ∀ i : Fin n, MemLp (X i) (ENNReal.ofReal p) rademacherMeasure :=
      fun _ ↦ memLp_const e₀
    have hX_norm : ∀ (q : ℝ≥0∞), q ≠ 0 → ∀ i : Fin n, eLpNorm (X i) q rademacherMeasure = 1 :=
      fun q hq0 i ↦ by
        rw [show X i = fun _ ↦ e₀ from rfl, eLpNorm_const _ hq0 (NeZero.ne _),
          ← ofReal_norm, he₀, ENNReal.ofReal_one, measure_univ, ENNReal.one_rpow, mul_one]
    have hsum_val : eLpNorm (fun ω ↦ ∑ i : Fin n, X i ω) (ENNReal.ofReal p) rademacherMeasure =
        ENNReal.ofReal (n : ℝ) := by
      have hfn : (fun ω : ℝ ↦ ∑ i : Fin n, X i ω) = fun _ ↦ (n : ℝ) • e₀ := by
        ext; simp [X, Finset.sum_const, nsmul_eq_mul]
      rw [hfn, eLpNorm_const _ hp0 (NeZero.ne _), ← ofReal_norm, norm_smul,
        Real.norm_of_nonneg hn_pos.le, he₀, mul_one, measure_univ, ENNReal.one_rpow, mul_one]
    have hmax_eq :
        max ((∑ i : Fin n, (eLpNorm (X i) 2 rademacherMeasure) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
            ((∑ i : Fin n, (eLpNorm (X i) (ENNReal.ofReal p) rademacherMeasure) ^ p) ^ (1 / p)) =
          ENNReal.ofReal ((m : ℝ) + 1) := by
      simp only [hX_norm 2 (by norm_num), hX_norm (ENNReal.ofReal p) hp0, ENNReal.one_rpow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
      have h12 : (ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((m : ℝ) + 1) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hn_pos.le (by norm_num)]
        congr 1; dsimp only [n]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h1p : (ENNReal.ofReal (n : ℝ)) ^ (1 / p) ≤ (ENNReal.ofReal (n : ℝ)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow_of_exponent_le ?_ (one_div_le_one_div_of_le (by norm_num) hp)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m))
      rw [hcast, max_eq_left h1p, h12]
    refine ⟨n, X, hindep, hLp, ?_⟩
    rw [hsum_val, hmax_eq, ← ENNReal.ofReal_toReal hC_lt_top.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr ?_
    have hmul : C.toReal * ((m : ℝ) + 1) < ((m : ℝ) + 1) * ((m : ℝ) + 1) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    dsimp only [n]; push_cast; linarith [sq ((m : ℝ) + 1)]

end

end ProbabilityTheory
