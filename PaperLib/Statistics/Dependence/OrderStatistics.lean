module

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Order Statistics Joint Densities and Conditional Dependence

Foundational definitions and exact pushforward density theorems for order statistics of independent
and identically distributed real random variables, together with positive regression dependence
(`IsPosRegressionDep`) and conditional increasingness in sequence (`IsCondIncInSeq`):

1. **Conditional Dependence Concepts**:
   - `ProbabilityTheory.IsStochInc`: canonical positive regression dependence / stochastic
     increasingness (Lehmann 1966), requiring the conditional upper-tail probability
     `x ↦ (κ x).real (Set.Ioi y)` to be monotone on `ℝ` for every real threshold `y : ℝ`.
   - `ProbabilityTheory.IsPosRegressionDep`: nonnegative-threshold variant of positive regression
     dependence restricting the threshold `y` to `0 ≤ y` (implied by `IsStochInc`, and
     equivalent when the conditional kernel is supported on `[0, ∞)`).
   - `ProbabilityTheory.IsCondIncInSeq`: conditionally increasing in sequence (CIS), requiring
     each coordinate `X i` (`i > 0`) to have a Markov conditional distribution kernel given
     `(X 0, ..., X (i - 1))` whose upper-tail probability `z ↦ (κ z).real (Set.Ioi t)` is
     coordinatewise monotone for every `t : ℝ`.
2. **Order-Statistic Joint Density Formulas**:
   - `ProbabilityTheory.orderStatDensity`: joint Lebesgue density `d! * ∏ k, f (x k)` on the
     monotone simplex `{x : Fin d → ℝ | Monotone x}` for a sample of size `d`.
   - `ProbabilityTheory.orderStatInitDensity`: joint Lebesgue density of the first `r` order
     statistics (`0 < r ≤ d`), `(d! / (d - r)!) * S_μ(x_{r-1})^{d - r} * ∏_{k < r} f(x_k)`.
   - `ProbabilityTheory.orderStatPairDensity`: joint Lebesgue density of a pair `(X_{(i)}, X_{(j)})`
     (`i < j < d`), `(d! / (i! * (j - i - 1)! * (d - j - 1)!)) * F_μ(u)^i *
     (F_μ(v) - F_μ(u))^{j - i - 1} * S_μ(v)^{d - j - 1} * f(u) * f(v)`.
3. **Full Order-Statistic Vector Pushforward Density**:
   - `ProbabilityTheory.orderStatVec`: the sorted vector `fun k ↦ TauCeti.orderStatistic k (X · ω)`.
   - `ProbabilityTheory.map_orderStatVec_eq_withDensity`: pushforward law of `orderStatVec X`.

## Main declarations

- `ProbabilityTheory.IsStochInc`, `ProbabilityTheory.isStochInc_def`,
  `ProbabilityTheory.IsStochInc.of_hasCondDistrib`,
  `ProbabilityTheory.IsStochInc.of_hasCondDistrib_nonneg`,
  `ProbabilityTheory.IsStochInc.of_indepFun`, `ProbabilityTheory.IsStochInc.isPosRegressionDep`:
  canonical full-threshold stochastic increasingness / positive regression dependence.
- `ProbabilityTheory.IsPosRegressionDep`, `ProbabilityTheory.isPosRegressionDep_def`,
  `ProbabilityTheory.isPosRegressionDep_iff`,
  `ProbabilityTheory.IsPosRegressionDep.of_hasCondDistrib`,
  `ProbabilityTheory.IsPosRegressionDep.of_indepFun`: nonnegative-threshold positive regression
  dependence.
- `ProbabilityTheory.IsCondIncInSeq`, `ProbabilityTheory.isCondIncInSeq_def`,
  `ProbabilityTheory.isCondIncInSeq_iff`, `ProbabilityTheory.IsCondIncInSeq.of_hasCondDistrib`,
  `ProbabilityTheory.isCondIncInSeq_of_le_one`, `ProbabilityTheory.IsCondIncInSeq.of_iIndepFun`:
  conditionally increasing in sequence.
- `ProbabilityTheory.orderStatDensity`, `ProbabilityTheory.orderStatInitDensity`,
  `ProbabilityTheory.orderStatPairDensity`: explicit order-statistic joint densities and their
  nonnegativity, measurability, and support properties.
- `ProbabilityTheory.orderStatVec`, `ProbabilityTheory.map_orderStatVec_eq_withDensity`: full
  order-statistic vector and its exact pushforward Lebesgue density.

## References

* Enrique de Amo, José Juan Quesada-Molina, Manuel Úbeda-Flores, *Total positivity and
  dependence of order statistics*, arXiv:2501.08939 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Conditional dependence concepts: PRD and CIS -/

section ConditionalDependence

/-- Positive regression dependence / stochastic increasingness (Lehmann 1966): `Y` is
stochastically increasing in `X` through a Markov conditional distribution kernel `κ`, meaning
`x ↦ (κ x).real (Set.Ioi y)` is nondecreasing on `ℝ` for every real threshold `y : ℝ`. -/
@[expose] def IsStochInc {Ω : Type*} [MeasurableSpace Ω] (Y X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ HasCondDistrib Y X κ P ∧
    ∀ y : ℝ, Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y)

/-- Definitional expansion of `IsStochInc`. -/
theorem isStochInc_def {Ω : Type*} [MeasurableSpace Ω] (Y X : Ω → ℝ) (P : Measure Ω) :
    IsStochInc Y X P ↔
      ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ HasCondDistrib Y X κ P ∧
        ∀ y : ℝ, Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y) :=
  Iff.rfl

/-- Construct `IsStochInc Y X P` from an explicit Markov conditional distribution kernel whose
upper-tail probabilities are nondecreasing in `x` for every threshold `y : ℝ`. -/
theorem IsStochInc.of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hcond : HasCondDistrib Y X κ P)
    (hmono : ∀ y : ℝ, Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y)) :
    IsStochInc Y X P :=
  ⟨κ, inferInstance, hcond, hmono⟩

/-- For a Markov conditional distribution kernel supported on `[0, ∞)` (`κ x (Set.Iio 0) = 0` for
every `x`), monotonicity of `x ↦ (κ x).real (Set.Ioi y)` for nonnegative thresholds `y ≥ 0`
already implies full stochastic increasingness `IsStochInc Y X P`. -/
theorem IsStochInc.of_hasCondDistrib_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hcond : HasCondDistrib Y X κ P)
    (hsupp : ∀ x : ℝ, κ x (Set.Iio 0) = 0)
    (hmono : ∀ y : ℝ, 0 ≤ y → Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y)) :
    IsStochInc Y X P := by
  refine ⟨κ, inferInstance, hcond, fun y ↦ ?_⟩
  by_cases hy : 0 ≤ y
  · exact hmono y hy
  · have hval : ∀ x : ℝ, (κ x).real (Set.Ioi y) = 1 := by
      intro x
      have hsub : (Set.Ioi y)ᶜ ⊆ Set.Iio 0 := by
        intro t ht
        simp only [mem_compl_iff, mem_Ioi, not_lt] at ht
        exact Set.mem_Iio.mpr (lt_of_le_of_lt ht (not_le.mp hy))
      have hzero : κ x (Set.Ioi y)ᶜ = 0 := measure_mono_null hsub (hsupp x)
      have hdisj : Disjoint (Set.Ioi y) (Set.Ioi y)ᶜ := disjoint_compl_right
      have hadd : κ x (Set.Ioi y) + κ x (Set.Ioi y)ᶜ = κ x Set.univ := by
        rw [← measure_union hdisj measurableSet_Ioi.compl, Set.union_compl_self]
      rw [hzero, add_zero, measure_univ] at hadd
      rw [measureReal_def, hadd, ENNReal.toReal_one]
    intro x₁ x₂ _
    exact le_of_eq ((hval x₁).trans (hval x₂).symm)

/-- Independent measurable real random variables under a probability measure are stochastically
increasing via the constant marginal kernel. -/
theorem IsStochInc.of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : IndepFun X Y P) :
    IsStochInc Y X P := by
  have hprobY : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨Kernel.const ℝ (P.map Y), inferInstance, ⟨hX.prodMk hY, ?_⟩, fun _ _ _ _ ↦ le_rfl⟩
  rw [Measure.compProd_const, hindep.map_prod_eq_prod_map_map hX hY]

/-- Nonnegative-threshold positive regression dependence: `Y` has a Markov conditional
distribution kernel `κ` given `X` whose upper-tail probability `x ↦ (κ x).real (Set.Ioi y)` is
nondecreasing on `ℝ` for every nonnegative threshold `y ≥ 0`. For Lehmann's unrestricted
real-threshold definition (`∀ y : ℝ`), see `IsStochInc`. -/
@[expose] def IsPosRegressionDep {Ω : Type*} [MeasurableSpace Ω] (Y X : Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ HasCondDistrib Y X κ P ∧
    ∀ y : ℝ, 0 ≤ y → Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y)

/-- Definitional expansion of `IsPosRegressionDep`. -/
theorem isPosRegressionDep_def {Ω : Type*} [MeasurableSpace Ω] (Y X : Ω → ℝ) (P : Measure Ω) :
    IsPosRegressionDep Y X P ↔
      ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ HasCondDistrib Y X κ P ∧
        ∀ y : ℝ, 0 ≤ y → Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y) :=
  Iff.rfl

/-- Characterization of `IsPosRegressionDep` via a Markov conditional distribution kernel whose
upper-tail probabilities are nondecreasing in `x` for every threshold `y ≥ 0`. -/
theorem isPosRegressionDep_iff {Ω : Type*} [MeasurableSpace Ω] {Y X : Ω → ℝ} {P : Measure Ω} :
    IsPosRegressionDep Y X P ↔
      ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ HasCondDistrib Y X κ P ∧
        ∀ y : ℝ, 0 ≤ y → Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y) :=
  Iff.rfl

/-- Construct `IsPosRegressionDep Y X P` from an explicit Markov conditional distribution kernel
whose upper-tail probabilities are nondecreasing in `x` for every threshold `y ≥ 0`. -/
theorem IsPosRegressionDep.of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hcond : HasCondDistrib Y X κ P)
    (hmono : ∀ y : ℝ, 0 ≤ y → Monotone fun x : ℝ ↦ (κ x).real (Set.Ioi y)) :
    IsPosRegressionDep Y X P :=
  ⟨κ, inferInstance, hcond, hmono⟩

/-- Full-threshold stochastic increasingness (`IsStochInc`) implies the nonnegative-threshold
predicate `IsPosRegressionDep`. -/
theorem IsStochInc.isPosRegressionDep {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} (h : IsStochInc Y X P) :
    IsPosRegressionDep Y X P :=
  let ⟨κ, hmarkov, hcond, hmono⟩ := h
  ⟨κ, hmarkov, hcond, fun y _ ↦ hmono y⟩

/-- Independent measurable real random variables under a probability measure satisfy
`IsPosRegressionDep` (via `IsStochInc.of_indepFun`). -/
theorem IsPosRegressionDep.of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {Y X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : IndepFun X Y P) :
    IsPosRegressionDep Y X P :=
  (IsStochInc.of_indepFun hX hY hindep).isPosRegressionDep

/-- Conditionally increasing in sequence (CIS): for every index `i > 0`, the conditional
distribution of `X i` given `(X 0, ..., X (i - 1))` is represented by a Markov kernel `κ` whose
upper-tail probabilities `z ↦ (κ z).real (Set.Ioi t)` are monotone in `z` for all `t : ℝ`. -/
@[expose] def IsCondIncInSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Fin d → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∀ i : Fin d, 0 < (i : ℕ) →
    ∃ κ : Kernel (Fin i → ℝ) ℝ, IsMarkovKernel κ ∧
      HasCondDistrib (X i) (fun ω (j : Fin i) ↦ X ⟨j, lt_trans j.isLt i.isLt⟩ ω) κ P ∧
      ∀ t : ℝ, Monotone fun z : Fin i → ℝ ↦ (κ z).real (Set.Ioi t)

/-- Definitional expansion of `IsCondIncInSeq`. -/
theorem isCondIncInSeq_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (X : Fin d → Ω → ℝ)
    (P : Measure Ω) :
    IsCondIncInSeq X P ↔
      ∀ i : Fin d, 0 < (i : ℕ) →
        ∃ κ : Kernel (Fin i → ℝ) ℝ, IsMarkovKernel κ ∧
          HasCondDistrib (X i) (fun ω (j : Fin i) ↦ X ⟨j, lt_trans j.isLt i.isLt⟩ ω) κ P ∧
          ∀ t : ℝ, Monotone fun z : Fin i → ℝ ↦ (κ z).real (Set.Ioi t) :=
  Iff.rfl

/-- Characterization of `IsCondIncInSeq` via Markov conditional distribution kernels with monotone
upper-tail probabilities. -/
theorem isCondIncInSeq_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {X : Fin d → Ω → ℝ}
    {P : Measure Ω} :
    IsCondIncInSeq X P ↔
      ∀ i : Fin d, 0 < (i : ℕ) →
        ∃ κ : Kernel (Fin i → ℝ) ℝ, IsMarkovKernel κ ∧
          HasCondDistrib (X i) (fun ω (j : Fin i) ↦ X ⟨j, lt_trans j.isLt i.isLt⟩ ω) κ P ∧
          ∀ t : ℝ, Monotone fun z : Fin i → ℝ ↦ (κ z).real (Set.Ioi t) :=
  Iff.rfl

/-- Construct `IsCondIncInSeq X P` from a family of Markov conditional distribution kernels for
each coordinate `i > 0` given its strict predecessors. -/
theorem IsCondIncInSeq.of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Fin d → Ω → ℝ} {P : Measure Ω}
    (κ : ∀ (i : Fin d), 0 < (i : ℕ) → Kernel (Fin i → ℝ) ℝ)
    (hmarkov : ∀ (i : Fin d) (hi : 0 < (i : ℕ)), IsMarkovKernel (κ i hi))
    (hcond : ∀ (i : Fin d) (hi : 0 < (i : ℕ)),
      HasCondDistrib (X i) (fun ω (j : Fin i) ↦ X ⟨j, lt_trans j.isLt i.isLt⟩ ω) (κ i hi) P)
    (hmono : ∀ (i : Fin d) (hi : 0 < (i : ℕ)) (t : ℝ),
      Monotone fun z : Fin i → ℝ ↦ (κ i hi z).real (Set.Ioi t)) :
    IsCondIncInSeq X P :=
  fun i hi ↦ ⟨κ i hi, hmarkov i hi, hcond i hi, hmono i hi⟩

/-- Any sequence of length `d ≤ 1` is vacuously conditionally increasing in sequence. -/
theorem isCondIncInSeq_of_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : d ≤ 1)
    (X : Fin d → Ω → ℝ) (P : Measure Ω) : IsCondIncInSeq X P :=
  fun i hi ↦ absurd (lt_of_lt_of_le hi (Nat.le_of_lt_succ (lt_of_lt_of_le i.isLt hd))) (lt_irrefl _)

/-- An independent family of measurable real random variables under a probability measure is
conditionally increasing in sequence. -/
theorem IsCondIncInSeq.of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Fin d → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P) :
    IsCondIncInSeq X P := by
  intro i _hi
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hprob : IsProbabilityMeasure (P.map (X i)) :=
      ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let prefixX : Ω → Fin i → ℝ := fun ω (j : Fin i) ↦ X ⟨j, lt_trans j.isLt i.isLt⟩ ω
    have hprefix_meas : Measurable prefixX :=
      measurable_pi_iff.mpr fun j ↦ hX ⟨j, lt_trans j.isLt i.isLt⟩
    have hlaw_all : HasLaw (fun ω k ↦ X k ω) (Measure.pi fun k ↦ P.map (X k)) P :=
      (iIndepFun_iff_hasLaw_pi_pi fun k ↦ ⟨(hX k).aemeasurable, rfl⟩).mp hindep
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let restProj : (Fin n → ℝ) → (Fin i → ℝ) :=
      fun r (j : Fin i) ↦ r ⟨j, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
    have hrest_meas : Measurable restProj :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hsucc : ∀ (j : Fin i),
        i.succAbove ⟨j, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩ =
          ⟨j, lt_trans j.isLt i.isLt⟩ := by
      intro j
      have h1 := Fin.succAbove_of_castSucc_lt i
        ⟨j, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩ (Fin.mk_lt_mk.mpr j.isLt)
      ext
      exact congrArg Fin.val h1
    have hfactor : (fun ω ↦ (prefixX ω, X i ω)) =
        (MeasurableEquiv.prodComm ∘ Prod.map id restProj) ∘ (e ∘ fun ω k ↦ X k ω) := by
      ext ω j
      · change prefixX ω j = Fin.removeNth i (fun k ↦ X k ω)
          ⟨j, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
        rw [Fin.removeNth_apply, hsucc]
      · rfl
    have hmp := measurePreserving_piFinSuccAbove (fun k : Fin (n + 1) ↦ P.map (X k)) i
    have hlaw_e : HasLaw (e ∘ fun ω k ↦ X k ω)
        ((P.map (X i)).prod (Measure.pi fun j : Fin n ↦ P.map (X (i.succAbove j)))) P := by
      refine ⟨e.measurable.aemeasurable.comp_aemeasurable hlaw_all.aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hlaw_all.aemeasurable,
        hlaw_all.map_eq, hmp.map_eq]
    let swapEquiv : ℝ × (Fin i → ℝ) ≃ᵐ (Fin i → ℝ) × ℝ := MeasurableEquiv.prodComm
    have hpost_meas : Measurable (swapEquiv ∘ Prod.map id restProj) :=
      swapEquiv.measurable.comp (measurable_id.prodMap hrest_meas)
    have hmap_pair : P.map (fun ω ↦ (prefixX ω, X i ω)) = (P.map prefixX).prod (P.map (X i)) := by
      have h1 : P.map (fun ω ↦ (prefixX ω, X i ω)) =
          ((Measure.pi fun j : Fin n ↦ P.map (X (i.succAbove j))).map restProj).prod
            (P.map (X i)) := by
        rw [hfactor]
        rw [← AEMeasurable.map_map_of_aemeasurable hpost_meas.aemeasurable hlaw_e.aemeasurable,
          hlaw_e.map_eq]
        have hcomm : (MeasurableEquiv.prodComm : ℝ × (Fin i → ℝ) → (Fin i → ℝ) × ℝ) ∘
            Prod.map id restProj = Prod.map restProj id ∘ MeasurableEquiv.prodComm := rfl
        rw [hcomm, ← Measure.map_map (hrest_meas.prodMap measurable_id)
          (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ)).measurable]
        change Measure.map (Prod.map restProj id)
          (Measure.map Prod.swap _) = _
        rw [(Measure.measurePreserving_swap).map_eq,
          ← Measure.map_prod_map _ _ hrest_meas measurable_id, Measure.map_id]
      have h2 : P.map prefixX =
          (Measure.pi fun j : Fin n ↦ P.map (X (i.succAbove j))).map restProj := by
        have hfst : prefixX = Prod.fst ∘ (fun ω ↦ (prefixX ω, X i ω)) := rfl
        rw [hfst, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hprefix_meas.aemeasurable.prodMk (hX i).aemeasurable), h1, Measure.map_fst_prod]
        simp
      rw [h1, h2]
    refine ⟨Kernel.const (Fin i → ℝ) (P.map (X i)), inferInstance,
      ⟨hprefix_meas.aemeasurable.prodMk (hX i).aemeasurable, ?_⟩, fun _ _ _ _ ↦ le_rfl⟩
    rw [Measure.compProd_const, hmap_pair]

end ConditionalDependence

/-! ### Textbook order-statistic joint density formulas -/

section DensityFormulas

/-- Joint Lebesgue density of the full vector of order statistics `(X_{(0)}, ..., X_{(d-1)})` of
an i.i.d. sample of size `d` with marginal density `f`:
`d! * ∏ k, f (x k)` on the monotone simplex `{x | Monotone x}` and `0` elsewhere. -/
@[expose] noncomputable def orderStatDensity (d : ℕ) (f : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  if Monotone x then (d.factorial : ℝ) * ∏ k : Fin d, f (x k) else 0

/-- Definitional expansion of `orderStatDensity`. -/
theorem orderStatDensity_def (d : ℕ) (f : ℝ → ℝ) (x : Fin d → ℝ) :
    orderStatDensity d f x =
      if Monotone x then (d.factorial : ℝ) * ∏ k : Fin d, f (x k) else 0 :=
  rfl

/-- Evaluation of `orderStatDensity` on a monotone tuple. -/
@[simp]
theorem orderStatDensity_of_monotone {d : ℕ} {f : ℝ → ℝ} {x : Fin d → ℝ} (hx : Monotone x) :
    orderStatDensity d f x = (d.factorial : ℝ) * ∏ k : Fin d, f (x k) := by
  simp only [orderStatDensity_def, hx, ↓reduceIte]

/-- `orderStatDensity` vanishes outside the monotone simplex `{x | Monotone x}`. -/
@[simp]
theorem orderStatDensity_of_not_monotone {d : ℕ} {f : ℝ → ℝ} {x : Fin d → ℝ} (hx : ¬ Monotone x) :
    orderStatDensity d f x = 0 := by
  simp only [orderStatDensity_def, hx, ↓reduceIte]

/-- `orderStatDensity` is everywhere nonnegative whenever `f ≥ 0`. -/
theorem orderStatDensity_nonneg {d : ℕ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (x : Fin d → ℝ) :
    0 ≤ orderStatDensity d f x := by
  rw [orderStatDensity_def]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun k _ ↦ hf (x k))
  · exact le_rfl

/-- The monotone simplex `{x : Fin d → ℝ | Monotone x}` is Borel measurable. -/
theorem measurableSet_monotone_fin (d : ℕ) : MeasurableSet {x : Fin d → ℝ | Monotone x} := by
  have heq : {x : Fin d → ℝ | Monotone x} =
      ⋂ (i : Fin d), ⋂ (j : Fin d), ⋂ (_ : i ≤ j), {x : Fin d → ℝ | x i ≤ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i j hij ↦ hx hij, fun hx i j hij ↦ hx i j hij⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- `orderStatDensity d f` is Borel measurable whenever `f` is measurable. -/
@[fun_prop]
theorem measurable_orderStatDensity {d : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (orderStatDensity d f) := by
  unfold orderStatDensity
  exact (measurable_const.mul (Finset.measurable_prod _ fun k _ ↦
    hf.comp (measurable_pi_apply k))).ite (measurableSet_monotone_fin d) measurable_const

/-- Joint Lebesgue density of the first `r` order statistics `(X_{(0)}, ..., X_{(r-1)})` of an
i.i.d. sample of size `d` with law `μ` and marginal density `f`:
`(d! / (d - r)!) * S_μ(x_{r-1})^{d-r} * ∏_{k < r} f(x_k)` for `0 < r ≤ d` and `Monotone x`, and `0`
elsewhere. -/
@[expose] noncomputable def orderStatInitDensity (d r : ℕ) (μ : Measure ℝ) (f : ℝ → ℝ)
    (x : Fin r → ℝ) : ℝ :=
  if hr : 0 < r ∧ r ≤ d then
    if Monotone x then
      ((d.factorial / (d - r).factorial : ℕ) : ℝ) *
        survivalFun μ (x ⟨r - 1, Nat.sub_lt hr.1 Nat.zero_lt_one⟩) ^ (d - r) *
        ∏ k : Fin r, f (x k)
    else 0
  else 0

/-- Definitional expansion of `orderStatInitDensity`. -/
theorem orderStatInitDensity_def (d r : ℕ) (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin r → ℝ) :
    orderStatInitDensity d r μ f x =
      if hr : 0 < r ∧ r ≤ d then
        if Monotone x then
          ((d.factorial / (d - r).factorial : ℕ) : ℝ) *
            survivalFun μ (x ⟨r - 1, Nat.sub_lt hr.1 Nat.zero_lt_one⟩) ^ (d - r) *
            ∏ k : Fin r, f (x k)
        else 0
      else 0 :=
  rfl

/-- Evaluation of `orderStatInitDensity` on a monotone tuple for `0 < r ≤ d`. -/
theorem orderStatInitDensity_of_monotone {d r : ℕ} (hr0 : 0 < r) (hrd : r ≤ d)
    {μ : Measure ℝ} {f : ℝ → ℝ} {x : Fin r → ℝ} (hx : Monotone x) :
    orderStatInitDensity d r μ f x =
      ((d.factorial / (d - r).factorial : ℕ) : ℝ) *
        survivalFun μ (x ⟨r - 1, Nat.sub_lt hr0 Nat.zero_lt_one⟩) ^ (d - r) *
        ∏ k : Fin r, f (x k) := by
  simp only [orderStatInitDensity_def, hr0, hrd, and_self, hx, ↓reduceDIte, ↓reduceIte]

/-- `orderStatInitDensity` vanishes outside `{x | Monotone x}`. -/
@[simp]
theorem orderStatInitDensity_of_not_monotone {d r : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ}
    {x : Fin r → ℝ} (hx : ¬ Monotone x) :
    orderStatInitDensity d r μ f x = 0 := by
  rw [orderStatInitDensity_def]
  split_ifs
  · rfl
  · rfl

/-- `orderStatInitDensity` vanishes when `¬ (0 < r ∧ r ≤ d)`. -/
theorem orderStatInitDensity_of_not_bounds {d r : ℕ} (hr : ¬ (0 < r ∧ r ≤ d))
    (μ : Measure ℝ) (f : ℝ → ℝ) (x : Fin r → ℝ) :
    orderStatInitDensity d r μ f x = 0 := by
  simp only [orderStatInitDensity_def, hr, dite_false]

/-- `orderStatInitDensity` is everywhere nonnegative whenever `f ≥ 0`. -/
theorem orderStatInitDensity_nonneg {d r : ℕ} (μ : Measure ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (x : Fin r → ℝ) :
    0 ≤ orderStatInitDensity d r μ f x := by
  rw [orderStatInitDensity_def]
  split_ifs with hr hx
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (survivalFun_nonneg μ _) _)) (Finset.prod_nonneg fun k _ ↦ hf (x k))
  · exact le_rfl
  · exact le_rfl

/-- `orderStatInitDensity d r μ f` is Borel measurable whenever `f` is measurable. -/
@[fun_prop]
theorem measurable_orderStatInitDensity {d r : ℕ} (μ : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (orderStatInitDensity d r μ f) := by
  unfold orderStatInitDensity
  split_ifs with hr
  · refine Measurable.ite (measurableSet_monotone_fin r) ?_ measurable_const
    exact (measurable_const.mul
      (((measurable_survivalFun μ).comp (measurable_pi_apply _)).pow_const _)).mul
      (Finset.measurable_prod _ fun k _ ↦ hf.comp (measurable_pi_apply k))
  · exact measurable_const

/-- Joint Lebesgue density of the pair `(X_{(i)}, X_{(j)})` (`i < j < d`) of order statistics of
an i.i.d. sample of size `d` with law `μ` and marginal density `f`:
`(d! / (i! * (j - i - 1)! * (d - j - 1)!)) * F_μ(u)^i * (F_μ(v) - F_μ(u))^{j - i - 1} *
S_μ(v)^{d - j - 1} * f(u) * f(v)` for `i < j < d` and `u ≤ v`, and `0` elsewhere. -/
@[expose] noncomputable def orderStatPairDensity (d i j : ℕ) (μ : Measure ℝ) (f : ℝ → ℝ)
    (u v : ℝ) : ℝ :=
  if i < j ∧ j < d then
    if u ≤ v then
      ((d.factorial / (i.factorial * (j - i - 1).factorial * (d - j - 1).factorial) : ℕ) : ℝ) *
        cdf μ u ^ i * (cdf μ v - cdf μ u) ^ (j - i - 1) * survivalFun μ v ^ (d - j - 1) *
        f u * f v
    else 0
  else 0

/-- Definitional expansion of `orderStatPairDensity`. -/
theorem orderStatPairDensity_def (d i j : ℕ) (μ : Measure ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    orderStatPairDensity d i j μ f u v =
      if i < j ∧ j < d then
        if u ≤ v then
          ((d.factorial /
            (i.factorial * (j - i - 1).factorial * (d - j - 1).factorial) : ℕ) : ℝ) *
            cdf μ u ^ i * (cdf μ v - cdf μ u) ^ (j - i - 1) * survivalFun μ v ^ (d - j - 1) *
            f u * f v
        else 0
      else 0 :=
  rfl

/-- Evaluation of `orderStatPairDensity` on `u ≤ v` when `i < j < d`. -/
theorem orderStatPairDensity_of_le {d i j : ℕ} (hij : i < j) (hjd : j < d)
    {μ : Measure ℝ} {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) :
    orderStatPairDensity d i j μ f u v =
      ((d.factorial / (i.factorial * (j - i - 1).factorial * (d - j - 1).factorial) : ℕ) : ℝ) *
        cdf μ u ^ i * (cdf μ v - cdf μ u) ^ (j - i - 1) * survivalFun μ v ^ (d - j - 1) *
        f u * f v := by
  simp only [orderStatPairDensity_def, hij, hjd, and_self, huv, ↓reduceIte]

/-- `orderStatPairDensity` vanishes when `v < u`. -/
@[simp]
theorem orderStatPairDensity_of_gt {d i j : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {u v : ℝ}
    (huv : v < u) :
    orderStatPairDensity d i j μ f u v = 0 := by
  rw [orderStatPairDensity_def]
  split_ifs with hij hle
  · exact absurd hle (not_le.mpr huv)
  · rfl
  · rfl

/-- `orderStatPairDensity` vanishes when `¬ (i < j ∧ j < d)`. -/
theorem orderStatPairDensity_of_not_bounds {d i j : ℕ} (hij : ¬ (i < j ∧ j < d))
    (μ : Measure ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    orderStatPairDensity d i j μ f u v = 0 := by
  simp only [orderStatPairDensity_def, hij, ↓reduceIte]

/-- `orderStatPairDensity` is everywhere nonnegative whenever `f ≥ 0`. -/
theorem orderStatPairDensity_nonneg {d i j : ℕ} (μ : Measure ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (u v : ℝ) :
    0 ≤ orderStatPairDensity d i j μ f u v := by
  rw [orderStatPairDensity_def]
  split_ifs with hij huv
  · refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (cdf_nonneg μ u) _))
      (pow_nonneg (sub_nonneg.mpr (monotone_cdf μ huv)) _))
      (pow_nonneg (survivalFun_nonneg μ v) _)) (hf u)) (hf v)
  · exact le_rfl
  · exact le_rfl

/-- `orderStatPairDensity d i j μ f` is jointly Borel measurable on `ℝ × ℝ` whenever `f` is
measurable. -/
@[fun_prop]
theorem measurable_orderStatPairDensity {d i j : ℕ} (μ : Measure ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ ↦ orderStatPairDensity d i j μ f p.1 p.2 := by
  unfold orderStatPairDensity
  split_ifs with hij
  · refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
    have hcdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
    have hsurv : Measurable (survivalFun μ) := measurable_survivalFun μ
    exact (((((measurable_const.mul ((hcdf.comp measurable_fst).pow_const _)).mul
      (((hcdf.comp measurable_snd).sub (hcdf.comp measurable_fst)).pow_const _)).mul
      ((hsurv.comp measurable_snd).pow_const _)).mul
      (hf.comp measurable_fst)).mul (hf.comp measurable_snd))
  · exact measurable_const

end DensityFormulas

/-! ### Order-statistic vector and Weyl-chamber pushforward density -/

section PushforwardDensities

/-- Vector of all `d` order statistics `(X_{(0)}, ..., X_{(d-1)})` of a `d`-tuple of real
random variables `X : Fin d → Ω → ℝ`. -/
@[expose] noncomputable def orderStatVec {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) :
    Fin d → ℝ :=
  fun k ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)

/-- Definitional expansion of `orderStatVec`. -/
theorem orderStatVec_def {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) :
    orderStatVec X ω = fun k ↦ TauCeti.orderStatistic k (fun i ↦ X i ω) :=
  rfl

/-- Coordinate evaluation of `orderStatVec`. -/
@[simp, grind =]
theorem orderStatVec_apply {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) (ω : Ω) (k : Fin d) :
    orderStatVec X ω k = TauCeti.orderStatistic k (fun i ↦ X i ω) :=
  rfl

/-- `orderStatVec X` is measurable whenever each coordinate `X i` is measurable. -/
@[fun_prop]
theorem measurable_orderStatVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Fin d → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (orderStatVec X) :=
  measurable_pi_iff.mpr fun k ↦
    (TauCeti.measurable_orderStatistic k).comp (measurable_pi_iff.mpr hX)

/-- Diagonal tie hyperplane set `{x : Fin d → ℝ | ∃ a ≠ b, x a = x b}`. -/
private def tieSet (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∃ a b : Fin d, a ≠ b ∧ x a = x b}

private theorem volume_pi_tieSet (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦ volume) (tieSet d) = 0 := by
  have heq : tieSet d =
      ⋃ (a : Fin d), ⋃ (b : Fin d), ⋃ (_ : a ≠ b), {x : Fin d → ℝ | x a = x b} := by
    ext x
    simp [tieSet]
  rw [heq]
  refine measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦ measure_iUnion_null fun hab ↦ ?_
  cases d with
  | zero => exact Fin.elim0 a
  | succ n =>
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hab.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) a
    have hpre : {x : Fin (n + 1) → ℝ | x a = x b} =
        e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 b'} := by
      ext x
      simp [e, Fin.removeNth_apply, hb']
    have hmeas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 b'} :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply b').comp measurable_snd)
    dsimp only [e] at hpre
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply_symm hmeas]
    have hzero : ∀ y : Fin n → ℝ,
        volume ((fun t : ℝ ↦ (t, y)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 b'}) = 0 := by
      intro y
      have hslice : (fun t : ℝ ↦ (t, y)) ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 b'} = {y b'} := by
        ext t; simp
      rw [hslice, Real.volume_singleton]
    simp_rw [hzero, lintegral_zero]

/-- Strict Weyl chamber `{x : Fin d → ℝ | StrictMono (x ∘ σ)}` indexed by
`σ : Equiv.Perm (Fin d)`. -/
private def weylChamber {d : ℕ} (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) :=
  {x | StrictMono (x ∘ σ)}

private theorem measurableSet_weylChamber {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    MeasurableSet (weylChamber σ) := by
  have heq : weylChamber σ =
      ⋂ (i : Fin d), ⋂ (j : Fin d), ⋂ (_ : i < j), {x : Fin d → ℝ | x (σ i) < x (σ j)} := by
    ext x
    simp only [weylChamber, Set.mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i j hij ↦ hx hij, fun hx i j hij ↦ hx i j hij⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private theorem pairwise_disjoint_weylChamber (d : ℕ) :
    Pairwise (Disjoint on (weylChamber (d := d))) := by
  intro σ₁ σ₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have heq : x ∘ σ₁ = x ∘ σ₂ := Tuple.unique_monotone hx₁.monotone hx₂.monotone
  have hinj : Function.Injective x := by
    simpa [Function.comp_def] using hx₁.injective.comp σ₁.symm.injective
  exact hne (Equiv.ext fun i ↦ hinj (congrFun heq i))

private theorem iUnion_weylChamber_eq_compl_tieSet (d : ℕ) :
    (⋃ σ : Equiv.Perm (Fin d), weylChamber σ) = (tieSet d)ᶜ := by
  ext x
  simp only [mem_iUnion, weylChamber, Set.mem_ofPred_eq, mem_compl_iff, tieSet]
  constructor
  · rintro ⟨σ, hσ⟩ ⟨a, b, hab, hxeq⟩
    have hinj : Function.Injective x := fun u v huv ↦ by
      obtain ⟨u', rfl⟩ := σ.surjective u
      obtain ⟨v', rfl⟩ := σ.surjective v
      exact congrArg σ (hσ.injective huv)
    exact hab (hinj hxeq)
  · intro hnotie
    have hinj : Function.Injective x := by
      intro a b hxeq
      by_contra hab
      exact hnotie ⟨a, b, hab, hxeq⟩
    exact ⟨Tuple.sort x,
      (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)⟩

private theorem weylChamber_one_ae_eq_monotone (d : ℕ) :
    weylChamber (1 : Equiv.Perm (Fin d)) =ᵐ[Measure.pi fun _ : Fin d ↦ volume]
      {x : Fin d → ℝ | Monotone x} := by
  have hdiff : {x : Fin d → ℝ | Monotone x} \ weylChamber (1 : Equiv.Perm (Fin d)) ⊆ tieSet d := by
    intro x ⟨hmono, hnotstrict⟩
    simp only [weylChamber, Equiv.Perm.coe_one, Function.comp_id, Set.mem_ofPred_eq, StrictMono,
      not_forall, not_lt] at hnotstrict
    obtain ⟨a, b, hab, hba⟩ := hnotstrict
    exact ⟨a, b, hab.ne, le_antisymm (hmono hab.le) hba⟩
  refine Filter.eventuallyEqSet_iff.mpr ?_
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(tieSet d)ᶜ, ?_, fun x hx ↦ ?_⟩
  · rw [mem_ae_iff, compl_compl]
    exact volume_pi_tieSet d
  · simp only [weylChamber, Equiv.Perm.coe_one, Function.comp_id, Set.mem_ofPred_eq]
    exact ⟨fun hs ↦ hs.monotone, fun hm ↦ by
      by_contra hns
      exact hx (hdiff ⟨hm, hns⟩)⟩

/-- Weyl-chamber symmetry identity: for any permutation-invariant measurable set `B` and
permutation-invariant measurable integrand `G`, the lower integral of `G` over `B` equals
`m! * ∫⁻ x in B ∩ {x | Monotone x}, G x`. -/
theorem lintegral_symm_eq_factorial_mul {m : ℕ} {B : Set (Fin m → ℝ)}
    (hBm : MeasurableSet B) (hBperm : ∀ σ : Equiv.Perm (Fin m), (fun x ↦ x ∘ σ) ⁻¹' B = B)
    {G : (Fin m → ℝ) → ℝ≥0∞} (hGm : Measurable G)
    (hGperm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), G (x ∘ σ) = G x) :
    ∫⁻ x in B, G x ∂(Measure.pi fun _ : Fin m ↦ volume) =
      (m.factorial : ℝ≥0∞) *
        ∫⁻ x in B ∩ {x : Fin m → ℝ | Monotone x}, G x ∂(Measure.pi fun _ : Fin m ↦ volume) := by
  let volPi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ volume
  have hnull : volPi (tieSet m) = 0 := volume_pi_tieSet m
  have hae_compl : B =ᵐ[volPi] B ∩ (tieSet m)ᶜ := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨(tieSet m)ᶜ, ?_, fun x hx ↦ ?_⟩
    · rw [mem_ae_iff, compl_compl]
      exact hnull
    · simp [hx]
  have hsplit : B ∩ (tieSet m)ᶜ = ⋃ σ : Equiv.Perm (Fin m), (B ∩ weylChamber σ) := by
    rw [← iUnion_weylChamber_eq_compl_tieSet m, inter_iUnion]
  have hdisj : Pairwise (Disjoint on fun σ : Equiv.Perm (Fin m) ↦ B ∩ weylChamber σ) :=
    fun σ₁ σ₂ hne ↦
      (pairwise_disjoint_weylChamber m hne).mono inter_subset_right inter_subset_right
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ∫⁻ x in B ∩ weylChamber σ, G x ∂volPi =
        ∫⁻ y in B ∩ weylChamber (1 : Equiv.Perm (Fin m)), G y ∂volPi := by
    intro σ
    let eσ := (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ).symm
    have hmp : MeasurePreserving eσ volPi volPi :=
      (measurePreserving_piCongrLeft (fun _ : Fin m ↦ volume) σ).symm
    have heσ_apply : ∀ x, eσ x = x ∘ σ := fun _ ↦ rfl
    have hpre : eσ ⁻¹' (B ∩ weylChamber (1 : Equiv.Perm (Fin m))) = B ∩ weylChamber σ := by
      ext x
      simp only [mem_preimage, mem_inter_iff, heσ_apply, weylChamber, Equiv.Perm.coe_one,
        Function.comp_id, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxB, hxS⟩
        rw [← hBperm σ]
        exact ⟨hxB, hxS⟩
      · rintro ⟨hxB, hxS⟩
        rw [← hBperm σ] at hxB
        exact ⟨hxB, hxS⟩
    have hmeas1 : MeasurableSet (B ∩ weylChamber (1 : Equiv.Perm (Fin m))) :=
      hBm.inter (measurableSet_weylChamber 1)
    calc ∫⁻ x in B ∩ weylChamber σ, G x ∂volPi
        = ∫⁻ x in eσ ⁻¹' (B ∩ weylChamber (1 : Equiv.Perm (Fin m))), G (eσ x) ∂volPi := by
          rw [hpre]
          exact setLIntegral_congr_fun (hBm.inter (measurableSet_weylChamber σ))
            fun x _ ↦ (hGperm σ x).symm
      _ = ∫⁻ y in B ∩ weylChamber (1 : Equiv.Perm (Fin m)), G y ∂(volPi.map eσ) :=
          (setLIntegral_map hmeas1 hGm hmp.measurable).symm
      _ = ∫⁻ y in B ∩ weylChamber (1 : Equiv.Perm (Fin m)), G y ∂volPi := by
          rw [hmp.map_eq]
  have hae_mono : B ∩ weylChamber (1 : Equiv.Perm (Fin m)) =ᵐ[volPi]
      B ∩ {x : Fin m → ℝ | Monotone x} :=
    Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl (weylChamber_one_ae_eq_monotone m)
  calc ∫⁻ x in B, G x ∂volPi
      = ∫⁻ x in B ∩ (tieSet m)ᶜ, G x ∂volPi := setLIntegral_congr hae_compl
    _ = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin m), (B ∩ weylChamber σ), G x ∂volPi := by rw [hsplit]
    _ = ∑' σ : Equiv.Perm (Fin m), ∫⁻ x in B ∩ weylChamber σ, G x ∂volPi :=
        lintegral_iUnion (fun σ ↦ hBm.inter (measurableSet_weylChamber σ)) hdisj G
    _ = ∑ σ : Equiv.Perm (Fin m), ∫⁻ x in B ∩ weylChamber σ, G x ∂volPi := tsum_fintype _
    _ = ∑ _σ : Equiv.Perm (Fin m),
          ∫⁻ y in B ∩ weylChamber (1 : Equiv.Perm (Fin m)), G y ∂volPi :=
        Finset.sum_congr rfl fun σ _ ↦ hterm σ
    _ = (m.factorial : ℝ≥0∞) *
          ∫⁻ y in B ∩ weylChamber (1 : Equiv.Perm (Fin m)), G y ∂volPi := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (m.factorial : ℝ≥0∞) *
          ∫⁻ y in B ∩ {x : Fin m → ℝ | Monotone x}, G y ∂volPi := by
        rw [setLIntegral_congr hae_mono]

/-- Simplex integral formula on `Fin m → ℝ` over any measurable set `I : Set ℝ`:
`m! * ∫⁻ z in {z | (∀ k, z k ∈ I) ∧ Monotone z}, ∏ k, g (z k) = (∫⁻ t in I, g t) ^ m`. -/
theorem lintegral_monotone_simplex {m : ℕ} {I : Set ℝ} (hIm : MeasurableSet I)
    {g : ℝ → ℝ≥0∞} (hgm : Measurable g) :
    (m.factorial : ℝ≥0∞) *
        ∫⁻ z in {z : Fin m → ℝ | (∀ k, z k ∈ I) ∧ Monotone z}, ∏ k : Fin m, g (z k)
          ∂(Measure.pi fun _ : Fin m ↦ volume) =
      (∫⁻ t in I, g t) ^ m := by
  let volPi : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ volume
  let B : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ I
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ hIm
  have hBperm : ∀ σ : Equiv.Perm (Fin m), (fun z ↦ z ∘ σ) ⁻¹' B = B := by
    intro σ
    ext z
    simp only [B, mem_preimage, mem_univ_pi, Function.comp_apply]
    exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
  have hGm : Measurable fun z : Fin m → ℝ ↦ ∏ k : Fin m, g (z k) :=
    Finset.measurable_prod _ fun k _ ↦ hgm.comp (measurable_pi_apply k)
  have hGperm : ∀ (σ : Equiv.Perm (Fin m)) (z : Fin m → ℝ),
      ∏ k : Fin m, g (z (σ k)) = ∏ k : Fin m, g (z k) :=
    fun σ z ↦ Equiv.prod_comp σ fun k ↦ g (z k)
  have hsymm := lintegral_symm_eq_factorial_mul hBm hBperm hGm hGperm
  have hB_inter : B ∩ {z : Fin m → ℝ | Monotone z} =
      {z : Fin m → ℝ | (∀ k, z k ∈ I) ∧ Monotone z} := by
    ext z
    simp [B]
  rw [hB_inter] at hsymm
  rw [← hsymm]
  have hind : ∀ z : Fin m → ℝ, B.indicator (fun z ↦ ∏ k : Fin m, g (z k)) z =
      ∏ k : Fin m, I.indicator g (z k) := by
    intro z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun k _ ↦ (Set.indicator_of_mem (hz k trivial) g).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [B, mem_univ_pi, not_forall] at hz
      obtain ⟨k, hk⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk g)).symm
  rw [← lintegral_indicator hBm, lintegral_congr hind,
    TauCeti.lintegral_fintype_prod_eq_prod _ fun _ ↦ hgm.indicator hIm]
  simp [lintegral_indicator hIm]

/-- Representation of `ENNReal.ofReal (cdf μ u)` as the Lebesgue integral of the density over
`(-∞, u]`. -/
theorem ofReal_cdf_eq_setLIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (u : ℝ) :
    ENNReal.ofReal (cdf μ u) = ∫⁻ t in Set.Iic u, ENNReal.ofReal (f t) := by
  rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _), hμ,
    withDensity_apply _ measurableSet_Iic]

/-- Representation of `ENNReal.ofReal (survivalFun μ v)` as the Lebesgue integral of the density
over `(v, ∞)`. -/
theorem ofReal_survivalFun_eq_setLIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (v : ℝ) :
    ENNReal.ofReal (survivalFun μ v) = ∫⁻ t in Set.Ioi v, ENNReal.ofReal (f t) := by
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    hμ, withDensity_apply _ measurableSet_Ioi]

/-- Representation of `ENNReal.ofReal (survivalFun μ v)` as the Lebesgue integral of the density
over `[v, ∞)`. -/
theorem ofReal_survivalFun_eq_setLIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (v : ℝ) :
    ENNReal.ofReal (survivalFun μ v) = ∫⁻ t in Set.Ici v, ENNReal.ofReal (f t) := by
  rw [ofReal_survivalFun_eq_setLIntegral hμ v]
  exact setLIntegral_congr Ioi_ae_eq_Ici

/-- Representation of `ENNReal.ofReal (cdf μ v - cdf μ u)` (`u ≤ v`) as the Lebesgue integral of
the density over `[u, v]`. -/
theorem ofReal_cdf_sub_eq_setLIntegral_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {u v : ℝ} (huv : u ≤ v) :
    ENNReal.ofReal (cdf μ v - cdf μ u) = ∫⁻ t in Set.Icc u v, ENNReal.ofReal (f t) := by
  have hdisj : Disjoint (Set.Iic u) (Set.Ioc u v) := Set.Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic u ∪ Set.Ioc u v = Set.Iic v := Set.Iic_union_Ioc_eq_Iic huv
  have hadd : μ (Set.Iic u) + μ (Set.Ioc u v) = μ (Set.Iic v) := by
    rw [← measure_union hdisj measurableSet_Ioc, hunion]
  have htoReal : (μ (Set.Ioc u v)).toReal = cdf μ v - cdf μ u := by
    have h1 := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h1
    simp only [cdf_eq_real, measureReal_def]
    linarith
  rw [← htoReal, ENNReal.ofReal_toReal (measure_ne_top μ _), hμ,
    withDensity_apply _ measurableSet_Ioc]
  exact setLIntegral_congr Ioc_ae_eq_Icc

/-- **Exact joint Lebesgue density of all `d` order statistics.** For an i.i.d. sample
`X : Fin d → Ω → ℝ` whose common probability law `μ` has nonnegative measurable Lebesgue density
`f`, the pushforward law of `orderStatVec X` has Lebesgue density `orderStatDensity d f`. -/
theorem map_orderStatVec_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    P.map (orderStatVec X) =
      (Measure.pi fun _ : Fin d ↦ volume).withDensity fun x ↦
        ENNReal.ofReal (orderStatDensity d f x) := by
  let volPi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ volume
  let sortTuple : (Fin d → ℝ) → (Fin d → ℝ) := fun x k ↦ TauCeti.orderStatistic k x
  have hsort_meas : Measurable sortTuple :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k
  have hX_meas : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hlaw_all : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin d ↦ μ) P :=
    (iIndepFun_iff_hasLaw_pi_pi hlaw).mp hindep
  have hsigma : SigmaFinite (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) := by
    rw [← hμ]; infer_instance
  have hpi_dens : Measure.pi (fun _ : Fin d ↦ μ) =
      volPi.withDensity fun x ↦ ENNReal.ofReal (∏ k : Fin d, f (x k)) := by
    have h1 := TauCeti.pi_withDensity (fun _ : Fin d ↦ volume)
      (f := fun _ t ↦ ENNReal.ofReal (f t)) (fun _ ↦ hfm.ennreal_ofReal)
    simp only [← hμ] at h1
    rw [h1]
    congr 1 with x
    exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hf_nn (x k)).symm
  have hmap1 : P.map (orderStatVec X) =
      (volPi.withDensity fun x ↦ ENNReal.ofReal (∏ k : Fin d, f (x k))).map sortTuple := by
    have hcomp : orderStatVec X = sortTuple ∘ (fun ω i ↦ X i ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsort_meas.aemeasurable hX_meas,
      hlaw_all.map_eq, hpi_dens]
  rw [hmap1]
  ext S hS
  have hGm : Measurable fun x : Fin d → ℝ ↦ ENNReal.ofReal (∏ k : Fin d, f (x k)) :=
    (Finset.measurable_prod _ fun k _ ↦ hfm.comp (measurable_pi_apply k)).ennreal_ofReal
  rw [Measure.map_apply hsort_meas hS, withDensity_apply _ (hsort_meas hS),
    withDensity_apply _ hS]
  have hBperm : ∀ σ : Equiv.Perm (Fin d),
      (fun x ↦ x ∘ σ) ⁻¹' (sortTuple ⁻¹' S) = sortTuple ⁻¹' S := by
    intro σ
    ext x
    simp only [mem_preimage, sortTuple, TauCeti.orderStatistic_comp_perm]
  have hGperm : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ),
      ENNReal.ofReal (∏ k : Fin d, f (x (σ k))) = ENNReal.ofReal (∏ k : Fin d, f (x k)) := by
    intro σ x
    congr 1
    exact Equiv.prod_comp σ fun k ↦ f (x k)
  rw [lintegral_symm_eq_factorial_mul (hsort_meas hS) hBperm hGm hGperm]
  have hinter : (sortTuple ⁻¹' S) ∩ {x : Fin d → ℝ | Monotone x} =
      S ∩ {x : Fin d → ℝ | Monotone x} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
    have hsort_of_mono : Monotone x → sortTuple x = x := by
      intro hmono
      have hmono1 : Monotone (x ∘ (1 : Equiv.Perm (Fin d))) := fun _ _ h ↦ hmono h
      ext k
      dsimp only [sortTuple]
      rw [TauCeti.orderStatistic_def]
      exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hmono1) k
    exact ⟨fun ⟨hxS, hmono⟩ ↦ ⟨hsort_of_mono hmono ▸ hxS, hmono⟩,
      fun ⟨hxS, hmono⟩ ↦ ⟨by rwa [hsort_of_mono hmono], hmono⟩⟩
  rw [hinter, ← lintegral_indicator (hS.inter (measurableSet_monotone_fin d)),
    ← lintegral_indicator hS, ← lintegral_const_mul _
      (hGm.indicator (hS.inter (measurableSet_monotone_fin d)))]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxS : x ∈ S
  · by_cases hmono : Monotone x
    · have hmem : x ∈ S ∩ {x : Fin d → ℝ | Monotone x} := ⟨hxS, hmono⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxS, orderStatDensity_of_monotone hmono,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hf_nn (x k)]
    · have hnmem : x ∉ S ∩ {x : Fin d → ℝ | Monotone x} := fun h ↦ hmono h.2
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hxS,
        orderStatDensity_of_not_monotone hmono, ENNReal.ofReal_zero, mul_zero]
  · have hnmem : x ∉ S ∩ {x : Fin d → ℝ | Monotone x} := fun h ↦ hxS h.1
    rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hxS, mul_zero]

end PushforwardDensities

end ProbabilityTheory
