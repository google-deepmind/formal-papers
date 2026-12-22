/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Statistics.Asymptotic.Contiguity.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Remote Contiguity and Rescaled Likelihood-Ratio Tightness

This module develops asymptotic remote contiguity (`MeasureTheory.IsRemotelyContiguous`) of
indexed measure families at arbitrary rate sequences `d : ι → ℝ` along filters, together with its
real-mass event characterization, comparison with classical contiguity
(`MeasureTheory.IsContiguous`) at constant unit rate, quantitative sequential `ε`-`δ`
characterization along `atTop`, the rescaled extended-real inverse Radon–Nikodym ratio
`MeasureTheory.rescaledInvRnDeriv`, Prokhorov subsequential weak convergence on `ℝ≥0∞` with
`ℝ≥0`-supported sublimits (`MeasureTheory.HasTightRescaledInvRnDerivSubseq`), and concrete
Bernoulli/Dirac separation and sharpness witnesses on `Bool`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MeasureTheory.IsRemotelyContiguous`: `[0, 1]` test-function remote contiguity of indexed measure
  families at rate `d` along a filter `l`.
- `MeasureTheory.invRnDerivENNReal`: extended-real inverse `(P.rnDeriv Q ω)⁻¹` in `ℝ≥0∞`.
- `MeasureTheory.rescaledInvRnDeriv`: rescaled inverse Radon–Nikodym ratio
  `ENNReal.ofReal d * (P.rnDeriv Q ω)⁻¹` in `ℝ≥0∞`.
- `MeasureTheory.HasTightRescaledInvRnDerivSubseq`: Prokhorov subsequential weak-convergence
  condition on `ℝ≥0∞` with `ℝ≥0`-supported sublimits.
- `MeasureTheory.bernoulliInvAddTwoBool`: weighted Bernoulli measure on `Bool` placing mass
  `(n + 2)⁻¹` on `true`.

## Main results

- `MeasureTheory.IsRemotelyContiguous.tendsto_measureReal`,
  `MeasureTheory.isRemotelyContiguous_iff_measureReal_isLittleO`,
  `MeasureTheory.isRemotelyContiguous_const_one_iff_isContiguous`: event specialization, measurable
  `o(d)` characterization, and equivalence with `IsContiguous` at unit rate.
- `MeasureTheory.IsRemotelyContiguous.refl_one`, `MeasureTheory.isRemotelyContiguous_bot`,
  `MeasureTheory.IsRemotelyContiguous.of_isBigO`,
  `MeasureTheory.IsRemotelyContiguous.refl_of_isBigO_one`,
  `MeasureTheory.IsRemotelyContiguous.of_isContiguous_of_isBigO_one`,
  `MeasureTheory.IsRemotelyContiguous.congr`, `MeasureTheory.IsRemotelyContiguous.mono_filter`,
  `MeasureTheory.IsRemotelyContiguous.comp_tendsto`,
  `MeasureTheory.IsRemotelyContiguous.comp_strictMono`,
  `MeasureTheory.IsRemotelyContiguous.of_measureReal_le_mul`,
  `MeasureTheory.isRemotelyContiguous_atTop_iff_forall_pos_exists_lt`: structural laws and
  sequential `ε`-`δ` characterization.
- `MeasureTheory.tendsto_integral_of_rescaledInvRnDeriv_tight`,
  `MeasureTheory.isRemotelyContiguous_of_rescaledInvRnDeriv_tight`,
  `MeasureTheory.isRemotelyContiguous_of_forall_rescaledInvRnDeriv_lt`,
  `MeasureTheory.isRemotelyContiguous_of_eventually_rnDeriv_lt_mul`,
  `MeasureTheory.isRemotelyContiguous_of_eventually_rnDeriv_ge`: asymptotic tail-tightness and
  lower-tail Radon–Nikodym criteria for remote contiguity.
- `MeasureTheory.hasTightRescaledInvRnDerivSubseq_iff_eventually_tail_lt`,
  `MeasureTheory.isRemotelyContiguous_atTop_of_hasTightRescaledInvRnDerivSubseq`: Prokhorov
  subsequential weak-convergence equivalence on `ℝ≥0∞` and Kleijn's remote contiguity lemma.
- `MeasureTheory.exists_isRemotelyContiguous_not_isContiguous_bool`,
  `MeasureTheory.not_isRemotelyContiguous_singular_dirac_bool`,
  `MeasureTheory.tendsto_map_rescaledInvRnDeriv_singular_dirac_bool`,
  `MeasureTheory.not_hasTightRescaledInvRnDerivSubseq_singular_dirac_bool`: separation and
  `ℝ≥0` vs. `ℝ≥0∞` sharpness witnesses on `Bool`.

## References

- S. L. van der Pas, B. J. K. Kleijn, and A. W. van der Vaart, *The horseshoe estimator: Posterior
  concentration around nearly black vectors*, Electron. J. Stat. **8** (2014), no. 2, 2585–2618,
  `doi:10.1214/14-ejs962`.
- S. Ghosal and A. W. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*, Cambridge
  Series in Statistical and Probabilistic Mathematics **44**, Cambridge University Press,
  Cambridge, 2017, `doi:10.1017/9781139029834`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge Series in Statistical and Probabilistic
  Mathematics **3**, Cambridge University Press, Cambridge, 1998,
  `doi:10.1017/cbo9780511802256`, ISBN 978-0-521-78450-4.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley Series in Probability and
  Statistics, John Wiley & Sons, New York, 1999, `doi:10.1002/9780470316962`.
* B. J. K. Kleijn, J. van Waaij, *Asymptotic uncertainty quantification for communities in
  sparse planted bi-section models*, arXiv:1810.09533 (2018) (source licensed under CC BY 4.0).

## Tags

remote contiguity, contiguity, Le Cam first lemma, Radon-Nikodym derivative, Prokhorov theorem,
tightness, weak convergence
-/

public section

open Asymptotics BoundedContinuousFunction Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Defs
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- An indexed measure family `Q` is **remotely contiguous** with respect to `P` at rate `d` along
a filter `l` if every family of `[0, 1]`-valued measurable test functions `φ` satisfying
`(fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d` satisfies `Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0)`. -/
@[expose]
def IsRemotelyContiguous (l : Filter ι) (d : ι → ℝ) (Q P : (i : ι) → Measure (Ω i)) : Prop :=
  ∀ φ : (i : ι) → Ω i → ℝ, (∀ i, Measurable (φ i)) → (∀ i ω, φ i ω ∈ Set.Icc 0 1) →
    (fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d → Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0)

/-- Unfolding lemma for `IsRemotelyContiguous`. -/
theorem isRemotelyContiguous_def (l : Filter ι) (d : ι → ℝ) (Q P : (i : ι) → Measure (Ω i)) :
    IsRemotelyContiguous l d Q P = ∀ φ : (i : ι) → Ω i → ℝ, (∀ i, Measurable (φ i)) →
      (∀ i ω, φ i ω ∈ Set.Icc 0 1) → (fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d →
        Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0) := rfl

/-- Characterization of `IsRemotelyContiguous`. -/
@[simp, grind =]
theorem isRemotelyContiguous_iff {l : Filter ι} {d : ι → ℝ} {Q P : (i : ι) → Measure (Ω i)} :
    IsRemotelyContiguous l d Q P ↔ ∀ φ : (i : ι) → Ω i → ℝ, (∀ i, Measurable (φ i)) →
      (∀ i ω, φ i ω ∈ Set.Icc 0 1) → (fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d →
        Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0) := Iff.rfl

private lemma integrable_of_measurable_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ ω, f ω ∈ Set.Icc 0 1) :
    Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable 1 <| ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (hf_mem ω).1]; exact (hf_mem ω).2

/-- Event specialization of remote contiguity: if `IsRemotelyContiguous l d Q P` holds and
`(fun i ↦ (P i).real (A i)) =o[l] d` for measurable events `A i`, then
`Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0)`. -/
theorem IsRemotelyContiguous.tendsto_measureReal {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)}
    (hQP : IsRemotelyContiguous l d Q P) {A : (i : ι) → Set (Ω i)}
    (hA : ∀ i, MeasurableSet (A i)) (hP : (fun i ↦ (P i).real (A i)) =o[l] d) :
    Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) := by
  let φ : (i : ι) → Ω i → ℝ := fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ)
  have hφ_meas (i : ι) : Measurable (φ i) := measurable_const.indicator (hA i)
  have hφ_mem (i : ι) (ω : Ω i) : φ i ω ∈ Set.Icc 0 1 := by
    dsimp only [φ]; by_cases hω : ω ∈ A i <;> simp [hω]
  have hint_eq {μ : (i : ι) → Measure (Ω i)} (i : ι) : ∫ ω, φ i ω ∂μ i = (μ i).real (A i) := by
    simp [φ, integral_indicator (hA i)]
  simpa only [hint_eq] using hQP φ hφ_meas hφ_mem (by simpa only [hint_eq] using hP)

/-- Measurable-event characterization of remote contiguity when `P` consists of finite measures and
`Q` consists of probability measures. -/
theorem isRemotelyContiguous_iff_measureReal_isLittleO {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    IsRemotelyContiguous l d Q P ↔
      ∀ A : (i : ι) → Set (Ω i), (∀ i, MeasurableSet (A i)) →
        (fun i ↦ (P i).real (A i)) =o[l] d → Tendsto (fun i ↦ (Q i).real (A i)) l (𝓝 0) := by
  refine ⟨fun hQP A hA hPA ↦ hQP.tendsto_measureReal hA hPA, fun hA φ hφ_meas hφ_mem hφ_o ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let A : (i : ι) → Set (Ω i) := fun i ↦ {ω | ε / 2 ≤ φ i ω}
  have hA_meas (i : ι) : MeasurableSet (A i) := measurableSet_le measurable_const (hφ_meas i)
  have hPA_bigO : (fun i ↦ (P i).real (A i)) =O[l] fun i ↦ ∫ ω, φ i ω ∂P i := by
    refine IsBigO.of_bound (ε / 2)⁻¹ (Eventually.of_forall fun i ↦ ?_)
    have hP_int := integrable_of_measurable_mem_Icc (P i) (hφ_meas i) (hφ_mem i)
    rw [Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg (integral_nonneg fun ω ↦ (hφ_mem i ω).1)]
    refine (le_inv_mul_iff₀ hε2).mpr ?_
    calc (ε / 2) * (P i).real (A i)
      _ = ∫ _ in A i, (ε / 2) ∂P i := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A i, φ i ω ∂P i :=
        setIntegral_mono_on integrableOn_const hP_int.integrableOn (hA_meas i) fun _ hω ↦ hω
      _ ≤ ∫ ω, φ i ω ∂P i :=
        setIntegral_le_integral hP_int (ae_of_all _ fun ω ↦ (hφ_mem i ω).1)
  filter_upwards [(hA A hA_meas (hPA_bigO.trans_isLittleO hφ_o)).eventually (gt_mem_nhds hε2)]
    with i hi
  have hQ_int := integrable_of_measurable_mem_Icc (Q i) (hφ_meas i) (hφ_mem i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ (hφ_mem i ω).1),
    ← integral_add_compl (hA_meas i) hQ_int]
  have h1 : ∫ ω in A i, φ i ω ∂Q i ≤ (Q i).real (A i) :=
    (setIntegral_mono hQ_int.integrableOn integrableOn_const fun ω ↦ (hφ_mem i ω).2).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  have h2 : ∫ ω in (A i)ᶜ, φ i ω ∂Q i ≤ ε / 2 := by
    calc ∫ ω in (A i)ᶜ, φ i ω ∂Q i
      _ ≤ ∫ _ in (A i)ᶜ, (ε / 2) ∂Q i :=
        setIntegral_mono_on hQ_int.integrableOn integrableOn_const (hA_meas i).compl fun ω hω ↦
          le_of_lt (not_le.mp hω)
      _ = (Q i).real (A i)ᶜ * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 2) := by gcongr; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      _ = ε / 2 := one_mul _
  linarith

/-- At constant unit rate `d = 1`, remote contiguity is equivalent to classical contiguity
`IsContiguous` when `P` consists of finite measures and `Q` consists of probability measures. -/
theorem isRemotelyContiguous_const_one_iff_isContiguous {l : Filter ι}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    IsRemotelyContiguous l (fun _ ↦ (1 : ℝ)) Q P ↔ IsContiguous l Q P := by
  simp only [isRemotelyContiguous_iff_measureReal_isLittleO, isContiguous_iff_tendsto_measureReal,
    isLittleO_one_iff]

end Defs

section BasicProperties
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

private lemma exists_strictMono_of_antitone_pred {P : ℕ → ℕ → Prop}
    (hanti : ∀ {n k₁ k₂}, k₁ ≤ k₂ → P n k₂ → P n k₁)
    (hex : ∀ k N, ∃ n ≥ N, P n k) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) k := by
  choose φ hφ_ge hφ_P using fun k : ℕ ↦ hex k k
  let ψ : ℕ → ℕ := fun k ↦ Nat.recOn k (φ 0) (fun m prev ↦ φ (max (m + 1) (prev + 1)))
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦
      (Nat.lt_succ_self (ψ k)).trans_le ((le_max_right (k + 1) (ψ k + 1)).trans (hφ_ge _)),
    fun k ↦ ?_⟩
  cases k with
  | zero => exact hφ_P 0
  | succ k => exact hanti (le_max_left (k + 1) (ψ k + 1)) (hφ_P _)

/-- Every indexed measure family is remotely contiguous with respect to itself at unit rate `1`. -/
theorem IsRemotelyContiguous.refl_one (l : Filter ι) (P : (i : ι) → Measure (Ω i)) :
    IsRemotelyContiguous l (fun _ ↦ (1 : ℝ)) P P := fun _ _ _ hφ ↦ (isLittleO_one_iff ℝ).mp hφ

/-- Every measure family is vacuously remotely contiguous along the bottom filter `⊥`. -/
theorem isRemotelyContiguous_bot (d : ι → ℝ) (Q P : (i : ι) → Measure (Ω i)) :
    IsRemotelyContiguous (⊥ : Filter ι) d Q P := fun _ _ _ _ ↦ tendsto_bot

/-- Monotonicity of remote contiguity in the rate sequence: if `IsRemotelyContiguous l d₁ Q P`
and `d₂ =O[l] d₁`, then `IsRemotelyContiguous l d₂ Q P`. -/
theorem IsRemotelyContiguous.of_isBigO {l : Filter ι} {d₁ d₂ : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} (hQP : IsRemotelyContiguous l d₁ Q P) (hd : d₂ =O[l] d₁) :
    IsRemotelyContiguous l d₂ Q P :=
  fun φ hφ_meas hφ_mem hφ_o ↦ hQP φ hφ_meas hφ_mem (hφ_o.trans_isBigO hd)

/-- Reflexivity of remote contiguity at any bounded rate `d =O[l] 1`. -/
theorem IsRemotelyContiguous.refl_of_isBigO_one {l : Filter ι} {d : ι → ℝ}
    (P : (i : ι) → Measure (Ω i)) (hd : d =O[l] fun _ ↦ (1 : ℝ)) :
    IsRemotelyContiguous l d P P := (IsRemotelyContiguous.refl_one l P).of_isBigO hd

/-- Classical contiguity `IsContiguous l Q P` implies remote contiguity at any bounded rate
`d =O[l] 1` for finite measures `P` and probability measures `Q`. -/
theorem IsRemotelyContiguous.of_isContiguous_of_isBigO_one {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hQP : IsContiguous l Q P) (hd : d =O[l] fun _ ↦ (1 : ℝ)) : IsRemotelyContiguous l d Q P :=
  (isRemotelyContiguous_const_one_iff_isContiguous.mpr hQP).of_isBigO hd

/-- Eventual congruence in the rate sequence `d` and measure families `Q`, `P` preserves remote
contiguity. -/
theorem IsRemotelyContiguous.congr {l : Filter ι} {d₁ d₂ : ι → ℝ}
    {Q₁ Q₂ P₁ P₂ : (i : ι) → Measure (Ω i)} (hQP : IsRemotelyContiguous l d₁ Q₁ P₁)
    (hd : d₁ =ᶠ[l] d₂) (hQ : ∀ᶠ i in l, Q₁ i = Q₂ i) (hP : ∀ᶠ i in l, P₁ i = P₂ i) :
    IsRemotelyContiguous l d₂ Q₂ P₂ := by
  intro φ hφ_meas hφ_mem hφ_o
  have hP_eq : (fun i ↦ ∫ ω, φ i ω ∂P₁ i) =ᶠ[l] fun i ↦ ∫ ω, φ i ω ∂P₂ i := by
    filter_upwards [hP] with i hi using by rw [hi]
  have hQ_eq : (fun i ↦ ∫ ω, φ i ω ∂Q₁ i) =ᶠ[l] fun i ↦ ∫ ω, φ i ω ∂Q₂ i := by
    filter_upwards [hQ] with i hi using by rw [hi]
  exact (hQP φ hφ_meas hφ_mem (hφ_o.congr' hP_eq.symm hd.symm)).congr' hQ_eq

/-- Remote contiguity is preserved when restricting a filter `l` to any principal subset
`s : Set ι`. -/
theorem IsRemotelyContiguous.mono_filter {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} (hQP : IsRemotelyContiguous l d Q P) (s : Set ι) :
    IsRemotelyContiguous (l ⊓ 𝓟 s) d Q P := by
  intro φ hφ_meas hφ_mem hφ_o; classical
  let φ' : (i : ι) → Ω i → ℝ := fun i ↦ if i ∈ s then φ i else fun _ ↦ 0
  have hφ'_meas (i : ι) : Measurable (φ' i) := by
    dsimp only [φ']; split_ifs <;> [exact hφ_meas i; exact measurable_const]
  have hφ'_mem (i : ι) (ω : Ω i) : φ' i ω ∈ Set.Icc 0 1 := by
    dsimp only [φ']; split_ifs <;> [exact hφ_mem i ω; exact ⟨le_rfl, zero_le_one⟩]
  have hφ'_o : (fun i ↦ ∫ ω, φ' i ω ∂P i) =o[l] d := by
    rw [isLittleO_iff]; intro c hc
    obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := mem_inf_iff.mp (isLittleO_iff.mp hφ_o hc)
    filter_upwards [ht₁] with i hi; dsimp only [φ']
    by_cases his : i ∈ s
    · rw [ite_eq_left his]
      exact show i ∈ {j | ‖∫ ω, φ j ω ∂P j‖ ≤ c * ‖d j‖} from hsub ▸ ⟨hi, ht₂ his⟩
    · rw [ite_eq_right his, integral_zero, norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)
  refine ((hQP φ' hφ'_meas hφ'_mem hφ'_o).mono_left inf_le_left).congr' ?_
  filter_upwards [inf_le_right (b := 𝓟 s) (mem_principal_self s)] with i hi using by simp [φ', hi]

/-- Pullback of remote contiguity along an injective index map `u : ι' → ι` satisfying
`Tendsto u l' l` and `comap u l ≤ l'` (equivalently `comap u l = l'`). -/
theorem IsRemotelyContiguous.comp_tendsto {ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {d : ι → ℝ} {Q P : (i : ι) → Measure (Ω i)} (hQP : IsRemotelyContiguous l d Q P)
    {u : ι' → ι} (hu_inj : Function.Injective u) (hu_tendsto : Tendsto u l' l)
    (hu_comap : comap u l ≤ l') :
    IsRemotelyContiguous l' (d ∘ u) (fun j ↦ Q (u j)) (fun j ↦ P (u j)) := by
  intro φ' hφ'_meas hφ'_mem hφ'_o; classical
  let φ : (i : ι) → Ω i → ℝ := fun i ↦
    if h : ∃ j, u j = i then Eq.rec (motive := fun x _ ↦ Ω x → ℝ) (φ' h.choose) h.choose_spec
    else fun _ ↦ 0
  have hcast (j₁ j : ι') (h₁ : u j₁ = u j) :
      Eq.rec (motive := fun x _ ↦ Ω x → ℝ) (φ' j₁) h₁ = φ' j := by cases hu_inj h₁; rfl
  have hφ_comp (j : ι') : φ (u j) = φ' j := by
    have hex : ∃ j', u j' = u j := ⟨j, rfl⟩
    dsimp only [φ]; rw [dite_eq_left hex]; exact hcast hex.choose j hex.choose_spec
  have hφ_meas (i : ι) : Measurable (φ i) := by
    by_cases h : ∃ j, u j = i
    · obtain ⟨j, rfl⟩ := h; rw [hφ_comp j]; exact hφ'_meas j
    · dsimp only [φ]; rw [dite_eq_right h]; exact measurable_const
  have hφ_mem (i : ι) (ω : Ω i) : φ i ω ∈ Set.Icc 0 1 := by
    by_cases h : ∃ j, u j = i
    · obtain ⟨j, rfl⟩ := h; rw [hφ_comp j]; exact hφ'_mem j ω
    · dsimp only [φ]; rw [dite_eq_right h]; exact ⟨le_rfl, zero_le_one⟩
  have hφ_o : (fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d := by
    rw [isLittleO_iff]; intro c hc
    obtain ⟨S, hS_mem, hS_sub⟩ := mem_comap.mp (hu_comap (isLittleO_iff.mp hφ'_o hc))
    filter_upwards [hS_mem] with i hi
    by_cases h : ∃ j, u j = i
    · obtain ⟨j, rfl⟩ := h; rw [hφ_comp j]; exact hS_sub hi
    · dsimp only [φ]; rw [dite_eq_right h, integral_zero, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
  exact ((hQP φ hφ_meas hφ_mem hφ_o).comp hu_tendsto).congr fun j ↦ by simp [hφ_comp j]

/-- Sequential remote contiguity along `atTop` is preserved along any strictly monotone
subsequence `φ : ℕ → ℕ`. -/
theorem IsRemotelyContiguous.comp_strictMono {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    {d : ℕ → ℝ} {Q P : (n : ℕ) → Measure (Ωₙ n)} (hQP : IsRemotelyContiguous atTop d Q P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsRemotelyContiguous atTop (fun k ↦ d (φ k)) (fun k ↦ Q (φ k)) (fun k ↦ P (φ k)) := by
  refine hQP.comp_tendsto hφ.injective hφ.tendsto_atTop fun t ht ↦ ?_
  obtain ⟨K, hK⟩ := mem_atTop_sets.mp ht
  exact ⟨Set.Ici (φ K), Ici_mem_atTop _, fun k hk ↦ hK k (hφ.le_iff_le.mp hk)⟩

/-- Rate-scaled domination law for remote contiguity: if `Q` is `d`-remotely contiguous with
respect to `R`, `0 < c i` eventually, and `c i * (R i).real A ≤ (P i).real A` eventually for all
measurable `A`, then `Q` is `(c * d)`-remotely contiguous with respect to `P`. -/
theorem IsRemotelyContiguous.of_measureReal_le_mul {l : Filter ι} {c d : ι → ℝ}
    {Q R P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (R i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hQR : IsRemotelyContiguous l d Q R)
    (hc : ∀ᶠ i in l, 0 < c i)
    (hle : ∀ᶠ i in l, ∀ A : Set (Ω i), MeasurableSet A → c i * (R i).real A ≤ (P i).real A) :
    IsRemotelyContiguous l (fun i ↦ c i * d i) Q P := by
  rw [isRemotelyContiguous_iff_measureReal_isLittleO] at hQR ⊢
  intro A hA hPA; refine hQR A hA (isLittleO_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [hc, hle, isLittleO_iff.mp hPA hε] with i hci hlei hPAi
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs, abs_mul, abs_of_pos hci] at hPAi
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
  exact le_of_mul_le_mul_left ((hlei (A i) (hA i)).trans (by linarith)) hci

/-- Quantitative `ε`-`δ` characterization of sequential remote contiguity along `atTop` for finite
measures `P` and probability measures `Q`. -/
theorem isRemotelyContiguous_atTop_iff_forall_pos_exists_lt {Ωₙ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωₙ n)] {d : ℕ → ℝ} {Q P : (n : ℕ) → Measure (Ωₙ n)}
    [∀ n, IsFiniteMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] :
    IsRemotelyContiguous atTop d Q P ↔ ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Set (Ωₙ n),
      MeasurableSet A → (P n).real A ≤ δ * |d n| → (Q n).real A < ε := by
  rw [isRemotelyContiguous_iff_measureReal_isLittleO]
  refine ⟨fun hQP ↦ ?_, fun h A hA hPA ↦ ?_⟩
  · by_contra! hbad; obtain ⟨ε₀, hε₀, hbad⟩ := hbad
    let Good (n k : ℕ) : Prop :=
      ∃ B : Set (Ωₙ n), MeasurableSet B ∧ (P n).real B ≤ (1 / 2 : ℝ) ^ k * |d n| ∧
        ε₀ ≤ (Q n).real B
    obtain ⟨ψ, hψ_strict, hψ_good⟩ := exists_strictMono_of_antitone_pred (P := Good)
      (fun {n k₁ k₂} hk ⟨B, hBm, hBP, hBQ⟩ ↦ ⟨B, hBm, hBP.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by norm_num) hk)
          (abs_nonneg _)), hBQ⟩) (fun k N ↦ hbad ((1 / 2 : ℝ) ^ k) (by positivity) N)
    classical
    let A : (n : ℕ) → Set (Ωₙ n) := fun n ↦
      if h : ∃ k : ℕ, ψ k = n ∧ Good n k then h.choose_spec.2.choose else ∅
    have hA_pos (n : ℕ) (hex : ∃ k : ℕ, ψ k = n ∧ Good n k) : A n = hex.choose_spec.2.choose :=
      dite_eq_left hex
    have hA_neg (n : ℕ) (hn : ¬ ∃ k : ℕ, ψ k = n ∧ Good n k) : A n = ∅ := dite_eq_right hn
    have hA_meas (n : ℕ) : MeasurableSet (A n) := by
      by_cases hex : ∃ k : ℕ, ψ k = n ∧ Good n k
      · rw [hA_pos n hex]; exact hex.choose_spec.2.choose_spec.1
      · rw [hA_neg n hex]; exact MeasurableSet.empty
    have hA_P : (fun n ↦ (P n).real (A n)) =o[atTop] d := by
      rw [isLittleO_iff]; intro c hc
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
      refine eventually_atTop.mpr ⟨ψ K, fun n hn ↦ ?_⟩
      rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
      by_cases hex : ∃ k : ℕ, ψ k = n ∧ Good n k
      · rw [hA_pos n hex]
        have hkK : K ≤ hex.choose := hψ_strict.le_iff_le.mp (hex.choose_spec.1.symm ▸ hn)
        exact hex.choose_spec.2.choose_spec.2.1.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_of_le_one (by positivity) (by norm_num) hkK).trans hK.le) (abs_nonneg _))
      · rw [hA_neg n hex, measureReal_empty]; exact mul_nonneg hc.le (abs_nonneg _)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      ((hQP A hA_meas hA_P).comp hψ_strict.tendsto_atTop) ε₀ hε₀
    have hQK := hK K le_rfl
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hQK
    have hex_K : ∃ k : ℕ, ψ k = ψ K ∧ Good (ψ K) k := ⟨K, rfl, hψ_good K⟩
    linarith [show ε₀ ≤ (Q (ψ K)).real (A (ψ K)) by
      rw [hA_pos (ψ K) hex_K]; exact hex_K.choose_spec.2.choose_spec.2.2]
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, N₁, hN₁⟩ := h ε hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (isLittleO_iff.mp hPA hδ)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hPn := hN₂ n (le_of_max_le_right hn)
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs] at hPn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hN₁ n (le_of_max_le_left hn) (A n) (hA n) hPn

end BasicProperties

section RadonNikodymAndProkhorov

section SingleSpace
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real inverse `(P.rnDeriv Q ω)⁻¹ : ℝ≥0∞` of the Radon–Nikodym derivative of `P` with
respect to `Q`, taking the value `⊤` where `P.rnDeriv Q ω = 0` and `0` where `P.rnDeriv Q ω = ⊤`. -/
@[expose] noncomputable def invRnDerivENNReal (P Q : Measure Ω) (ω : Ω) : ℝ≥0∞ := (P.rnDeriv Q ω)⁻¹

/-- Unfolding lemma for `invRnDerivENNReal`. -/
theorem invRnDerivENNReal_def (P Q : Measure Ω) :
    invRnDerivENNReal P Q = fun ω ↦ (P.rnDeriv Q ω)⁻¹ := rfl

/-- Pointwise evaluation of `invRnDerivENNReal`. -/
@[simp, grind =]
theorem invRnDerivENNReal_apply (P Q : Measure Ω) (ω : Ω) :
    invRnDerivENNReal P Q ω = (P.rnDeriv Q ω)⁻¹ := rfl

/-- `invRnDerivENNReal P Q` is measurable for any pair of measures `P`, `Q`. -/
@[fun_prop]
theorem measurable_invRnDerivENNReal (P Q : Measure Ω) : Measurable (invRnDerivENNReal P Q) :=
  (Measure.measurable_rnDeriv P Q).inv

/-- Rescaled extended-real inverse Radon–Nikodym ratio
`ENNReal.ofReal d * (P.rnDeriv Q ω)⁻¹ : ℝ≥0∞`. -/
@[expose] noncomputable def rescaledInvRnDeriv (d : ℝ) (P Q : Measure Ω) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal d * invRnDerivENNReal P Q ω

/-- Unfolding lemma for `rescaledInvRnDeriv`. -/
theorem rescaledInvRnDeriv_def (d : ℝ) (P Q : Measure Ω) :
    rescaledInvRnDeriv d P Q = fun ω ↦ ENNReal.ofReal d * invRnDerivENNReal P Q ω := rfl

/-- Pointwise evaluation of `rescaledInvRnDeriv`. -/
@[simp, grind =]
theorem rescaledInvRnDeriv_apply (d : ℝ) (P Q : Measure Ω) (ω : Ω) :
    rescaledInvRnDeriv d P Q ω = ENNReal.ofReal d * (P.rnDeriv Q ω)⁻¹ := rfl

/-- `rescaledInvRnDeriv d P Q` is measurable for any scale `d` and measures `P`, `Q`. -/
@[fun_prop]
theorem measurable_rescaledInvRnDeriv (d : ℝ) (P Q : Measure Ω) :
    Measurable (rescaledInvRnDeriv d P Q) :=
  measurable_const.mul (measurable_invRnDerivENNReal P Q)

private lemma ofReal_le_coe_mul_rnDeriv_of_rescaledInvRnDeriv_le {d : ℝ} (hd : 0 < d)
    {M : ℝ≥0} (hM : 0 < M) {P Q : Measure Ω} {ω : Ω}
    (hle : rescaledInvRnDeriv d P Q ω ≤ (M : ℝ≥0∞)) :
    ENNReal.ofReal d ≤ (M : ℝ≥0∞) * P.rnDeriv Q ω := by
  rw [rescaledInvRnDeriv_apply] at hle
  rcases eq_or_ne (P.rnDeriv Q ω) 0 with hr0 | hr0
  · rw [hr0, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne'] at hle
    exact absurd hle (not_le_of_gt ENNReal.coe_lt_top)
  · rcases eq_or_ne (P.rnDeriv Q ω) ⊤ with hrt | hrt
    · rw [hrt, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hM.ne')]; exact le_top
    · calc ENNReal.ofReal d
        _ = ENNReal.ofReal d * ((P.rnDeriv Q ω)⁻¹ * P.rnDeriv Q ω) := by
          rw [ENNReal.inv_mul_cancel hr0 hrt, mul_one]
        _ = (ENNReal.ofReal d * (P.rnDeriv Q ω)⁻¹) * P.rnDeriv Q ω := (mul_assoc _ _ _).symm
        _ ≤ (M : ℝ≥0∞) * P.rnDeriv Q ω := by gcongr

end SingleSpace

section TailCriteria
variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Asymptotic tightness of `rescaledInvRnDeriv (d i) (P i) (Q i)` under `Q i` implies
`Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0)` for every `[0, 1]`-valued `P i`-integrable measurable
family `φ` satisfying `(fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d`. -/
theorem tendsto_integral_of_rescaledInvRnDeriv_tight {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)] (hd : ∀ᶠ i in l, 0 < d i)
    (htight : ∀ ε > 0, ∃ M : ℝ≥0, ∀ᶠ i in l,
      (Q i).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω} < ε)
    {φ : (i : ι) → Ω i → ℝ} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_mem : ∀ i ω, φ i ω ∈ Set.Icc 0 1) (hφ_int : ∀ i, Integrable (φ i) (P i))
    (hφ_o : (fun i ↦ ∫ ω, φ i ω ∂P i) =o[l] d) :
    Tendsto (fun i ↦ ∫ ω, φ i ω ∂Q i) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  -- Step 1: Choose `M = M₀ + 1` bounding the upper tail of `rescaledInvRnDeriv` by `ε / 2`
  obtain ⟨M₀, hM₀⟩ := htight (ε / 2) (half_pos hε)
  let M : ℝ≥0 := M₀ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos M₀.val_nonneg zero_lt_one
  have hM_real_pos : 0 < (M : ℝ) := NNReal.coe_pos.mpr hM_pos
  have hc_pos : 0 < ε / (2 * (M : ℝ)) := div_pos hε (mul_pos zero_lt_two hM_real_pos)
  filter_upwards [hd, hM₀, isLittleO_iff.mp hφ_o hc_pos] with i hdi hM₀i hφi
  let T : Set (Ω i) := {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω}
  have hT_meas : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_rescaledInvRnDeriv _ _ _)
  have hQT_lt : (Q i).real T < ε / 2 := (measureReal_mono fun ω hω ↦
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)) hω).trans_lt hM₀i
  -- Step 2: Split `∫ φ i d(Q i)` into the tail set `T` (`< ε / 2`) and its complement `Tᶜ`
  have hQ_int := integrable_of_measurable_mem_Icc (Q i) (hφ_meas i) (hφ_mem i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ (hφ_mem i ω).1),
    ← integral_add_compl hT_meas hQ_int]
  have h_head : ∫ ω in T, φ i ω ∂Q i ≤ (Q i).real T :=
    (setIntegral_mono hQ_int.integrableOn integrableOn_const fun ω ↦ (hφ_mem i ω).2).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  -- Step 3: Bound `d i * ∫ in Tᶜ, φ i d(Q i)` via the Lebesgue decomposition `Q i * rnDeriv ≤ P i`
  have h_lint : ENNReal.ofReal (d i * ∫ ω in Tᶜ, φ i ω ∂Q i) ≤
      ENNReal.ofReal ((M : ℝ) * ∫ ω, φ i ω ∂P i) := by
    rw [ENNReal.ofReal_mul hdi.le, ENNReal.ofReal_mul (NNReal.coe_nonneg M),
      ENNReal.ofReal_coe_nnreal,
      ofReal_integral_eq_lintegral_ofReal hQ_int.integrableOn (ae_of_all _ fun ω ↦ (hφ_mem i ω).1),
      ofReal_integral_eq_lintegral_ofReal (hφ_int i) (ae_of_all _ fun ω ↦ (hφ_mem i ω).1),
      ← lintegral_const_mul _ (hφ_meas i).ennreal_ofReal]
    calc ∫⁻ ω in Tᶜ, ENNReal.ofReal (d i) * ENNReal.ofReal (φ i ω) ∂Q i
      _ ≤ ∫⁻ ω in Tᶜ, (M : ℝ≥0∞) * (((P i).rnDeriv (Q i) ω) * ENNReal.ofReal (φ i ω)) ∂Q i := by
        refine setLIntegral_mono (measurable_const.mul
          ((Measure.measurable_rnDeriv _ _).mul (hφ_meas i).ennreal_ofReal)) fun ω hω ↦ ?_
        have hpt := ofReal_le_coe_mul_rnDeriv_of_rescaledInvRnDeriv_le hdi hM_pos (not_lt.mp hω)
        exact (by gcongr : ENNReal.ofReal (d i) * ENNReal.ofReal (φ i ω) ≤
          ((M : ℝ≥0∞) * (P i).rnDeriv (Q i) ω) * ENNReal.ofReal (φ i ω)).trans_eq (mul_assoc _ _ _)
      _ = (M : ℝ≥0∞) *
            ∫⁻ ω in Tᶜ, ((P i).rnDeriv (Q i) * fun ω' ↦ ENNReal.ofReal (φ i ω')) ω ∂Q i :=
        lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).mul (hφ_meas i).ennreal_ofReal)
      _ = (M : ℝ≥0∞) *
            ∫⁻ ω in Tᶜ, ENNReal.ofReal (φ i ω) ∂(Q i).withDensity ((P i).rnDeriv (Q i)) := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul (Q i) (Measure.measurable_rnDeriv _ _)
          (hφ_meas i).ennreal_ofReal hT_meas.compl]
      _ ≤ (M : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (φ i ω) ∂(Q i).withDensity ((P i).rnDeriv (Q i)) := by
        gcongr; exact Measure.restrict_le_self
      _ ≤ (M : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (φ i ω) ∂P i := by
        gcongr; exact Measure.withDensity_rnDeriv_le (P i) (Q i)
  have hP_nn : 0 ≤ ∫ ω, φ i ω ∂P i := integral_nonneg fun ω ↦ (hφ_mem i ω).1
  have h_real_le : d i * ∫ ω in Tᶜ, φ i ω ∂Q i ≤ (M : ℝ) * ∫ ω, φ i ω ∂P i :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg M) hP_nn)).mp h_lint
  rw [Real.norm_of_nonneg hP_nn, Real.norm_of_nonneg hdi.le] at hφi
  have h_tail : ∫ ω in Tᶜ, φ i ω ∂Q i ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hφi (NNReal.coe_nonneg M)
    have h2 : (M : ℝ) * (ε / (2 * (M : ℝ)) * d i) = (ε / 2) * d i := by field_simp [hM_real_pos.ne']
    exact le_of_mul_le_mul_left (by linarith) hdi
  linarith

/-- **Radon–Nikodym Tail Criterion for Remote Contiguity**: if `0 < d i` eventually and the
rescaled inverse Radon–Nikodym ratios `rescaledInvRnDeriv (d i) (P i) (Q i)` have uniformly small
upper tails under `Q i` eventually along `l`, then `IsRemotelyContiguous l d Q P`. -/
theorem isRemotelyContiguous_of_rescaledInvRnDeriv_tight {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hd : ∀ᶠ i in l, 0 < d i)
    (htight : ∀ ε > 0, ∃ M : ℝ≥0, ∀ᶠ i in l,
      (Q i).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω} < ε) :
    IsRemotelyContiguous l d Q P :=
  fun _ hφ_meas hφ_mem hφ_o ↦ tendsto_integral_of_rescaledInvRnDeriv_tight hd htight hφ_meas
    hφ_mem (fun i ↦ integrable_of_measurable_mem_Icc (P i) (hφ_meas i) (hφ_mem i)) hφ_o

/-- Uniform-supremum tail specialization: if for every `ε > 0` there exists `M : ℝ≥0` such that
`(Q i).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω} < ε` holds for all `i`, and
`0 < d i` eventually, then `IsRemotelyContiguous l d Q P`. -/
theorem isRemotelyContiguous_of_forall_rescaledInvRnDeriv_lt {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hd : ∀ᶠ i in l, 0 < d i)
    (htight : ∀ ε > 0, ∃ M : ℝ≥0, ∀ i,
      (Q i).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω} < ε) :
    IsRemotelyContiguous l d Q P :=
  isRemotelyContiguous_of_rescaledInvRnDeriv_tight hd fun ε hε ↦
    let ⟨M, hM⟩ := htight ε hε; ⟨M, Eventually.of_forall hM⟩

/-- Lower-tail Radon–Nikodym criterion: if `0 < d i` eventually and for every `ε > 0` there exists
`δ > 0` such that `(Q i).real {ω | ((P i).rnDeriv (Q i) ω).toReal < δ * d i} < ε` eventually,
then `IsRemotelyContiguous l d Q P`. -/
theorem isRemotelyContiguous_of_eventually_rnDeriv_lt_mul {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hd : ∀ᶠ i in l, 0 < d i)
    (hlow : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l,
      (Q i).real {ω | ((P i).rnDeriv (Q i) ω).toReal < δ * d i} < ε) :
    IsRemotelyContiguous l d Q P := by
  refine isRemotelyContiguous_of_rescaledInvRnDeriv_tight hd fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_ev⟩ := hlow ε hε
  let M : ℝ≥0 := Real.toNNReal δ⁻¹ + 1
  have hδM : 1 < δ * (M : ℝ) := (inv_lt_iff_one_lt_mul₀' hδ).mp <| by
    have hle : δ⁻¹ ≤ (M : ℝ) - 1 := by simp [M, add_sub_cancel_right]
    linarith
  refine ⟨M, ?_⟩; filter_upwards [hd, hδ_ev] with i hdi hi
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hi
  change (M : ℝ≥0∞) < rescaledInvRnDeriv (d i) (P i) (Q i) ω at hω
  rw [rescaledInvRnDeriv_apply] at hω; set r := (P i).rnDeriv (Q i) ω; change r.toReal < δ * d i
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0, ENNReal.toReal_zero]; exact mul_pos hδ hdi
  · rcases eq_or_ne r ⊤ with hrt | hrt
    · simp [hrt] at hω
    · have hmr : r * (M : ℝ≥0∞) < ENNReal.ofReal (d i) :=
        (ENNReal.mul_lt_mul_right hr0 hrt hω).trans_eq <| by
          rw [← mul_assoc, mul_comm r, mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, mul_one]
      have hreal : r.toReal * (M : ℝ) < d i := by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdi.le] using
          (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hrt ENNReal.coe_ne_top)
            ENNReal.ofReal_ne_top).mpr hmr
      exact (show r.toReal ≤ δ * (r.toReal * (M : ℝ)) by
        nlinarith [ENNReal.toReal_nonneg (a := r)]).trans_lt (mul_lt_mul_of_pos_left hreal hδ)

/-- Single-threshold (`δ = 1`) Radon–Nikodym criterion: if `0 < d i` eventually and for every
`ε > 0`, `(Q i).real {ω | ((P i).rnDeriv (Q i) ω).toReal < d i} < ε` eventually along `l`, then
`IsRemotelyContiguous l d Q P`. -/
theorem isRemotelyContiguous_of_eventually_rnDeriv_ge {l : Filter ι} {d : ι → ℝ}
    {Q P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hd : ∀ᶠ i in l, 0 < d i)
    (hge : ∀ ε > 0, ∀ᶠ i in l, (Q i).real {ω | ((P i).rnDeriv (Q i) ω).toReal < d i} < ε) :
    IsRemotelyContiguous l d Q P :=
  isRemotelyContiguous_of_eventually_rnDeriv_lt_mul hd fun ε hε ↦
    ⟨1, zero_lt_one, by simpa only [one_mul] using hge ε hε⟩

end TailCriteria

section ProkhorovSubsequential
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Sequential tightness / subsequential weak-convergence condition on `ℝ≥0∞` (Kleijn): every
subsequence `φ` of the pushforward laws of `rescaledInvRnDeriv (d n) (P n) (Q n)` under `Q n`
admits a further subsequence `ψ` converging weakly in `ProbabilityMeasure ℝ≥0∞` to the pushforward
along `((↑) : ℝ≥0 → ℝ≥0∞)` of a Borel probability measure `μ` supported on finite reals `ℝ≥0`. -/
@[expose] def HasTightRescaledInvRnDerivSubseq (d : ℕ → ℝ) (P Q : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (Q n)] : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ (ψ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ≥0), StrictMono ψ ∧
      Tendsto (fun k ↦ ProbabilityMeasure.map ⟨Q (φ (ψ k)), inferInstance⟩
          (rescaledInvRnDeriv (d (φ (ψ k))) (P (φ (ψ k))) (Q (φ (ψ k)))))
        atTop (𝓝 (ProbabilityMeasure.map μ ((↑) : ℝ≥0 → ℝ≥0∞)))

/-- Unfolding lemma for `HasTightRescaledInvRnDerivSubseq`. -/
theorem hasTightRescaledInvRnDerivSubseq_def (d : ℕ → ℝ) (P Q : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (Q n)] :
    HasTightRescaledInvRnDerivSubseq d P Q = ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ≥0), StrictMono ψ ∧
        Tendsto (fun k ↦ ProbabilityMeasure.map ⟨Q (φ (ψ k)), inferInstance⟩
            (rescaledInvRnDeriv (d (φ (ψ k))) (P (φ (ψ k))) (Q (φ (ψ k)))))
          atTop (𝓝 (ProbabilityMeasure.map μ ((↑) : ℝ≥0 → ℝ≥0∞))) := rfl

@[simp, grind =]
theorem hasTightRescaledInvRnDerivSubseq_iff {d : ℕ → ℝ} {P Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] :
    HasTightRescaledInvRnDerivSubseq d P Q ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ≥0), StrictMono ψ ∧
        Tendsto (fun k ↦ ProbabilityMeasure.map ⟨Q (φ (ψ k)), inferInstance⟩
            (rescaledInvRnDeriv (d (φ (ψ k))) (P (φ (ψ k))) (Q (φ (ψ k)))))
          atTop (𝓝 (ProbabilityMeasure.map μ ((↑) : ℝ≥0 → ℝ≥0∞))) := Iff.rfl

private lemma tailCutoffBCF_upper (m : ℕ) (x : ℝ≥0∞) :
    (min x (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toReal ≤ (m : ℝ) + 1 := by
  have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top
    (min_le_right x (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞))
  rwa [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h1

private noncomputable def tailCutoffBCF (m : ℕ) : ℝ≥0∞ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 ((min x (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toReal - (m : ℝ)))
    (continuous_const.max <|
      (ENNReal.continuousOn_toReal.comp_continuous (continuous_id.min continuous_const) fun x ↦
        ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.coe_lt_top)).sub continuous_const)
    1 fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (by linarith [tailCutoffBCF_upper m x])

@[simp] private lemma tailCutoffBCF_apply (m : ℕ) (x : ℝ≥0∞) :
    tailCutoffBCF m x = max 0 ((min x (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞)).toReal - (m : ℝ)) := rfl

private lemma tailCutoffBCF_nonneg (m : ℕ) (x : ℝ≥0∞) : 0 ≤ tailCutoffBCF m x := le_max_left 0 _

private lemma tailCutoffBCF_le_one (m : ℕ) (x : ℝ≥0∞) : tailCutoffBCF m x ≤ 1 :=
  max_le zero_le_one (by linarith [tailCutoffBCF_upper m x])

private lemma tailCutoffBCF_coe_eq_zero_of_le {m : ℕ} {y : ℝ≥0} (hy : y ≤ (m : ℝ≥0)) :
    tailCutoffBCF m (y : ℝ≥0∞) = 0 := by
  have hmin : min (y : ℝ≥0∞) (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) = (y : ℝ≥0∞) :=
    min_eq_left (ENNReal.coe_le_coe.mpr (hy.trans (le_add_of_nonneg_right zero_le_one)))
  rw [tailCutoffBCF_apply, hmin, ENNReal.coe_toReal]
  exact max_eq_left (by linarith [show (y : ℝ) ≤ m by exact_mod_cast hy])

private lemma tailCutoffBCF_eq_one_of_le {m : ℕ} {x : ℝ≥0∞}
    (hx : (((m : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) ≤ x) : tailCutoffBCF m x = 1 := by
  rw [tailCutoffBCF_apply, min_eq_right hx, ENNReal.coe_toReal, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_one]; norm_num

/-- **Prokhorov Equivalence for Rescaled Inverse Radon–Nikodym Ratios**: every subsequence of
`rescaledInvRnDeriv (d n) (P n) (Q n)` under `Q n` has a further subsequence converging weakly on
`ℝ≥0∞` to a probability measure supported on `ℝ≥0` if and only if for every `ε > 0` there exists a
finite threshold `M : ℝ≥0` such that `(Q n).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv ...} < ε`
eventually as `n → ∞`. -/
theorem hasTightRescaledInvRnDerivSubseq_iff_eventually_tail_lt {d : ℕ → ℝ}
    {P Q : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)] :
    HasTightRescaledInvRnDerivSubseq d P Q ↔
      ∀ ε > 0, ∃ M : ℝ≥0, ∀ᶠ n in atTop,
        (Q n).real {ω | (M : ℝ≥0∞) < rescaledInvRnDeriv (d n) (P n) (Q n) ω} < ε := by
  let R : (n : ℕ) → Ω n → ℝ≥0∞ := fun n ↦ rescaledInvRnDeriv (d n) (P n) (Q n)
  have hR_meas (n : ℕ) : Measurable (R n) := measurable_rescaledInvRnDeriv (d n) (P n) (Q n)
  refine ⟨fun hsub ↦ ?_, fun htail φ hφ ↦ ?_⟩
  · -- Step 1: Forward direction (subsequential tightness implies tail tightness) by contradiction
    by_contra! hbad
    obtain ⟨ε₀, hε₀, hbad⟩ := hbad
    obtain ⟨φ, hφ_strict, hφ_bad⟩ := exists_strictMono_of_antitone_pred
      (P := fun n k ↦ ε₀ ≤ (Q n).real {ω | ((k : ℝ≥0) : ℝ≥0∞) < R n ω})
      (fun {n k₁ k₂} hk h ↦ h.trans (measureReal_mono fun ω hω ↦
        lt_of_le_of_lt (by exact_mod_cast hk) (Set.mem_ofPred_eq.mp hω)))
      (fun k N ↦ (frequently_atTop.mp (hbad (k : ℝ≥0))) N)
    obtain ⟨ψ, μ, hψ_strict, hlim⟩ := hsub φ hφ_strict
    have h_iInter : (⋂ m : ℕ, Set.Ioi (m : ℝ≥0)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy ↦
        let ⟨m, hm⟩ := exists_nat_gt y; not_lt_of_ge hm.le (mem_iInter.mp hy m)
    have hμ_tail_zero : Tendsto (fun m : ℕ ↦ (μ : Measure ℝ≥0).real (Set.Ioi (m : ℝ≥0)))
        atTop (𝓝 0) := by
      have h0 := tendsto_measure_iInter_atTop (μ := (μ : Measure ℝ≥0))
        (s := fun m : ℕ ↦ Set.Ioi (m : ℝ≥0)) (fun _ ↦ measurableSet_Ioi.nullMeasurableSet)
        (fun a b hab ↦ Set.Ioi_subset_Ioi (by exact_mod_cast hab)) ⟨0, measure_ne_top _ _⟩
      rw [h_iInter, measure_empty] at h0
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    obtain ⟨m, hm_lt⟩ := (hμ_tail_zero.eventually (gt_mem_nhds (half_pos hε₀))).exists
    have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (tailCutoffBCF m)
    have hlim_rhs : ∫ z, tailCutoffBCF m z ∂(ProbabilityMeasure.map μ ((↑) : ℝ≥0 → ℝ≥0∞) :
        Measure ℝ≥0∞) < ε₀ / 2 := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map ENNReal.continuous_coe.aemeasurable (by fun_prop)]
      have hμ_int : Integrable (fun y : ℝ≥0 ↦ tailCutoffBCF m (y : ℝ≥0∞)) (μ : Measure ℝ≥0) :=
        integrable_of_measurable_mem_Icc (μ : Measure ℝ≥0)
          ((tailCutoffBCF m).continuous.measurable.comp ENNReal.continuous_coe.measurable)
          fun y ↦ ⟨tailCutoffBCF_nonneg m _, tailCutoffBCF_le_one m _⟩
      rw [← integral_add_compl (s := Set.Ioi (m : ℝ≥0)) measurableSet_Ioi hμ_int]
      have h_compl : ∫ y in (Set.Ioi (m : ℝ≥0))ᶜ, tailCutoffBCF m (y : ℝ≥0∞)
          ∂(μ : Measure ℝ≥0) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun _ hy ↦
        tailCutoffBCF_coe_eq_zero_of_le (not_lt.mp hy)
      have h_tail : ∫ y in Set.Ioi (m : ℝ≥0), tailCutoffBCF m (y : ℝ≥0∞) ∂(μ : Measure ℝ≥0) ≤
          (μ : Measure ℝ≥0).real (Set.Ioi (m : ℝ≥0)) :=
        (setIntegral_mono hμ_int.integrableOn integrableOn_const
          fun _ ↦ tailCutoffBCF_le_one m _).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one])
      linarith
    have hge_ev : ∀ᶠ j in atTop, ε₀ ≤ ∫ z, tailCutoffBCF m z
        ∂(ProbabilityMeasure.map ⟨Q (φ (ψ j)), inferInstance⟩ (R (φ (ψ j))) : Measure ℝ≥0∞) := by
      filter_upwards [Ici_mem_atTop (m + 1)] with j hj
      change ε₀ ≤ ∫ z, tailCutoffBCF m z ∂((Q (φ (ψ j))).map (R (φ (ψ j))))
      rw [integral_map (hR_meas (φ (ψ j))).aemeasurable (by fun_prop)]
      let E : Set (Ω (φ (ψ j))) := {ω | ((ψ j : ℝ≥0) : ℝ≥0∞) < R (φ (ψ j)) ω}
      have hE_meas : MeasurableSet E := measurableSet_lt measurable_const (hR_meas _)
      have hQ_int : Integrable (fun ω ↦ tailCutoffBCF m (R (φ (ψ j)) ω)) (Q (φ (ψ j))) :=
        integrable_of_measurable_mem_Icc (Q (φ (ψ j)))
          ((tailCutoffBCF m).continuous.measurable.comp (hR_meas _))
          fun _ ↦ ⟨tailCutoffBCF_nonneg m _, tailCutoffBCF_le_one m _⟩
      calc ε₀
        _ ≤ (Q (φ (ψ j))).real E := hφ_bad (ψ j)
        _ = ∫ _ in E, (1 : ℝ) ∂Q (φ (ψ j)) := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ ω in E, tailCutoffBCF m (R (φ (ψ j)) ω) ∂Q (φ (ψ j)) := by
          refine setIntegral_mono_on integrableOn_const hQ_int.integrableOn hE_meas fun ω hω ↦ ?_
          have hj_le : ((m : ℝ≥0) + 1 : ℝ≥0) ≤ (ψ j : ℝ≥0) := by
            exact_mod_cast hj.trans (hψ_strict.id_le j)
          exact (tailCutoffBCF_eq_one_of_le
            (le_of_lt (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hj_le) (Set.mem_ofPred_eq.mp hω)))).ge
        _ ≤ ∫ ω, tailCutoffBCF m (R (φ (ψ j)) ω) ∂Q (φ (ψ j)) :=
          setIntegral_le_integral hQ_int (ae_of_all _ fun _ ↦ tailCutoffBCF_nonneg m _)
    linarith [ge_of_tendsto hconv hge_ev]
  · -- Step 2: Converse direction via Prokhorov compactness of restricted finite-part laws `σ`
    let F : (k : ℕ) → Set (Ω (φ k)) := fun k ↦ {ω | R (φ k) ω < ⊤}
    have hF_meas (k : ℕ) : MeasurableSet (F k) := measurableSet_lt (hR_meas (φ k)) measurable_const
    let rNN : (k : ℕ) → Ω (φ k) → ℝ≥0 := fun k ω ↦ (R (φ k) ω).toNNReal
    have hrNN_meas (k : ℕ) : Measurable (rNN k) := ENNReal.measurable_toNNReal.comp (hR_meas (φ k))
    let σ : ℕ → Measure ℝ≥0 := fun k ↦ ((Q (φ k)).restrict (F k)).map (rNN k)
    have hσ_mass (k : ℕ) : σ k univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [Measure.map_apply (hrNN_meas k) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
      exact (measure_mono (subset_univ _)).trans_eq (by simp)
    have hσ_tight : IsTightMeasureSet (Set.range σ) := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
      rcases lt_or_ge 1 ε with hε1 | hε1
      · refine ⟨∅, isCompact_empty, ?_⟩
        rintro _ ⟨k, rfl⟩; rw [compl_empty]; exact (hσ_mass k).trans hε1.le
      have hε_ne_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
      obtain ⟨M₀, hM₀_ev⟩ := htail ε.toReal (ENNReal.toReal_pos hε.ne' hε_ne_top)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hM₀_ev
      have hfin_k (i : Fin N) : ∃ m : ℕ, σ i (Set.Icc 0 (m : ℝ≥0))ᶜ ≤ ε := by
        have h_inter : (⋂ m : ℕ, (Set.Icc (0 : ℝ≥0) (m : ℝ≥0))ᶜ) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun y hy ↦
            let ⟨m, hm⟩ := exists_nat_gt y; mem_iInter.mp hy m ⟨zero_le, hm.le⟩
        have h0 := tendsto_measure_iInter_atTop (μ := σ i)
          (s := fun m : ℕ ↦ (Set.Icc (0 : ℝ≥0) (m : ℝ≥0))ᶜ)
          (fun _ ↦ isClosed_Icc.measurableSet.compl.nullMeasurableSet)
          (fun a b hab ↦ compl_subset_compl.mpr (Set.Icc_subset_Icc_right (by exact_mod_cast hab)))
          ⟨0, ((measure_mono (subset_univ _)).trans_lt
            ((hσ_mass i).trans_lt ENNReal.coe_lt_top)).ne⟩
        rw [h_inter, measure_empty] at h0; exact (h0.eventually (ge_mem_nhds hε)).exists
      choose m_fin hm_fin using hfin_k
      let B : ℝ≥0 := max M₀ (Finset.univ.sup fun i : Fin N ↦ (m_fin i : ℝ≥0))
      refine ⟨Set.Icc 0 B, isCompact_Icc, ?_⟩; rintro _ ⟨k, rfl⟩
      by_cases hk : k < N
      · have hle_B : (m_fin ⟨k, hk⟩ : ℝ≥0) ≤ B :=
          (Finset.le_sup (f := fun i : Fin N ↦ (m_fin i : ℝ≥0)) (Finset.mem_univ ⟨k, hk⟩)).trans
            (le_max_right _ _)
        exact (measure_mono (compl_subset_compl.mpr (Set.Icc_subset_Icc_right hle_B))).trans
          (hm_fin ⟨k, hk⟩)
      · have hφk : N ≤ φ k := (not_lt.mp hk).trans (hφ.id_le k)
        rw [Measure.map_apply (hrNN_meas k) isClosed_Icc.measurableSet.compl,
          Measure.restrict_apply ((hrNN_meas k) isClosed_Icc.measurableSet.compl)]
        have hsub_ev : rNN k ⁻¹' (Set.Icc 0 B)ᶜ ∩ F k ⊆ {ω | (M₀ : ℝ≥0∞) < R (φ k) ω} := by
          rintro ω ⟨hω_pre, hω_lt_top⟩
          have hB_lt : B < (R (φ k) ω).toNNReal := not_le.mp fun hle ↦ hω_pre ⟨zero_le, hle⟩
          have hcoe : (B : ℝ≥0∞) < R (φ k) ω :=
            (ENNReal.coe_toNNReal (ne_of_lt hω_lt_top)) ▸ ENNReal.coe_lt_coe.mpr hB_lt
          exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (le_max_left _ _)) hcoe
        refine (measure_mono hsub_ev).trans ?_
        rw [← ENNReal.ofReal_toReal hε_ne_top,
          ← ENNReal.ofReal_toReal (measure_ne_top (Q (φ k)) {ω | (M₀ : ℝ≥0∞) < R (φ k) ω})]
        exact ENNReal.ofReal_le_ofReal (hN (φ k) hφk).le
    -- Step 3: Extract weakly convergent subsequence `μ₀` on `ℝ≥0` and verify total mass `1`
    obtain ⟨μ₀, ψ, hμ₀_fin, hψ_strict, -, -, hlim_σ⟩ :=
      TauCeti.exists_subseq_tendsto_integral_of_isTightMeasureSet σ 1
        (by rintro _ ⟨k, rfl⟩; exact hσ_mass k) hσ_tight
        (Filter.Frequently.of_forall fun k ↦ Set.mem_range_self k)
    let _ : IsFiniteMeasure μ₀ := hμ₀_fin
    have hF_compl (k : ℕ) : (F k)ᶜ = {ω | R (φ k) ω = ⊤} := by
      ext ω; simp only [F, mem_compl_iff, mem_ofPred_eq, not_lt, top_le_iff]
    have htop_zero : Tendsto (fun n ↦ (Q n).real {ω | R n ω = ⊤}) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨M, hM⟩ := htail ε hε
      filter_upwards [hM] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      refine (measureReal_mono (μ := Q n) (s₁ := {ω | R n ω = ⊤})
        (s₂ := {ω | (M : ℝ≥0∞) < R n ω}) fun ω hω ↦ ?_).trans_lt hn
      change (M : ℝ≥0∞) < R n ω; rw [Set.mem_ofPred_eq.mp hω]; exact ENNReal.coe_lt_top
    have hprob_μ₀ : IsProbabilityMeasure μ₀ := by
      rw [isProbabilityMeasure_iff_real]
      have h1_lim := hlim_σ (BoundedContinuousFunction.const ℝ≥0 (1 : ℝ))
      simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
        mul_one] at h1_lim
      have hσ_univ (j : ℕ) : (σ (ψ j)).real univ =
          1 - (Q (φ (ψ j))).real {ω | R (φ (ψ j)) ω = ⊤} := by
        have hmap : σ (ψ j) univ = Q (φ (ψ j)) (F (ψ j)) := by
          rw [Measure.map_apply (hrNN_meas (ψ j)) MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ]
        have hsum : (Q (φ (ψ j))).real (F (ψ j)) + (Q (φ (ψ j))).real (F (ψ j))ᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right (hF_meas (ψ j)).compl, union_compl_self,
            probReal_univ]
        rw [hF_compl (ψ j)] at hsum
        linarith [show (σ (ψ j)).real univ = (Q (φ (ψ j))).real (F (ψ j)) by
          simp [measureReal_def, hmap]]
      have h1_rhs : Tendsto (fun j ↦ (σ (ψ j)).real univ) atTop (𝓝 1) := by
        simpa [hσ_univ] using tendsto_const_nhds.sub
          (htop_zero.comp (hφ.comp hψ_strict).tendsto_atTop)
      exact tendsto_nhds_unique h1_lim h1_rhs
    -- Step 4: Lift convergence from `σ` on `ℝ≥0` to pushforward laws on `ℝ≥0∞`
    let μ : ProbabilityMeasure ℝ≥0 := ⟨μ₀, hprob_μ₀⟩
    refine ⟨ψ, μ, hψ_strict, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_⟩
    let g : ℝ≥0 →ᵇ ℝ := f.compContinuous ⟨((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.continuous_coe⟩
    have h_rhs : ∫ z, f z ∂(ProbabilityMeasure.map μ ((↑) : ℝ≥0 → ℝ≥0∞) : Measure ℝ≥0∞) =
        ∫ y, g y ∂μ₀ := by
      change ∫ z, f z ∂(μ₀.map ((↑) : ℝ≥0 → ℝ≥0∞)) = ∫ y, g y ∂μ₀
      rw [integral_map ENNReal.continuous_coe.aemeasurable (by fun_prop)]; rfl
    rw [h_rhs, ← add_zero (∫ y, g y ∂μ₀)]
    have h_lhs_split (j : ℕ) :
        ∫ z, f z ∂(ProbabilityMeasure.map ⟨Q (φ (ψ j)), inferInstance⟩ (R (φ (ψ j))) :
          Measure ℝ≥0∞) =
          ∫ y, g y ∂σ (ψ j) + ∫ ω in (F (ψ j))ᶜ, f (R (φ (ψ j)) ω) ∂Q (φ (ψ j)) := by
      change ∫ z, f z ∂((Q (φ (ψ j))).map (R (φ (ψ j)))) = _
      rw [integral_map (hR_meas (φ (ψ j))).aemeasurable (by fun_prop)]
      have hf_int : Integrable (fun ω ↦ f (R (φ (ψ j)) ω)) (Q (φ (ψ j))) :=
        Integrable.of_bound (f.continuous.measurable.comp (hR_meas _)).aestronglyMeasurable ‖f‖
          (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
      rw [← integral_add_compl (hF_meas (ψ j)) hf_int]; congr 1
      rw [integral_map (hrNN_meas (ψ j)).aemeasurable (by fun_prop)]
      refine setIntegral_congr_fun (hF_meas (ψ j)) fun ω hω ↦ ?_
      change f (R (φ (ψ j)) ω) = f (((R (φ (ψ j)) ω).toNNReal : ℝ≥0∞))
      rw [ENNReal.coe_toNNReal (ne_of_lt hω)]
    have h_rem_zero : Tendsto (fun j ↦ ∫ ω in (F (ψ j))ᶜ, f (R (φ (ψ j)) ω) ∂Q (φ (ψ j)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun j ↦ ‖f‖ * (Q (φ (ψ j))).real {ω | R (φ (ψ j)) ω = ⊤}) (fun j ↦ ?_) ?_
      · calc ‖∫ ω in (F (ψ j))ᶜ, f (R (φ (ψ j)) ω) ∂Q (φ (ψ j))‖
          _ ≤ ∫ ω in (F (ψ j))ᶜ, ‖f (R (φ (ψ j)) ω)‖ ∂Q (φ (ψ j)) :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ _ in (F (ψ j))ᶜ, ‖f‖ ∂Q (φ (ψ j)) := setIntegral_mono
              (Integrable.of_bound
                (f.continuous.measurable.comp (hR_meas _)).aestronglyMeasurable.norm ‖f‖
                (ae_of_all _ fun _ ↦ by rw [norm_norm]; exact f.norm_coe_le_norm _)).integrableOn
              integrableOn_const fun _ ↦ f.norm_coe_le_norm _
          _ = ‖f‖ * (Q (φ (ψ j))).real {ω | R (φ (ψ j)) ω = ⊤} := by
            rw [hF_compl (ψ j), setIntegral_const, smul_eq_mul, mul_comm]
      · simpa using (htop_zero.comp (hφ.comp hψ_strict).tendsto_atTop).const_mul ‖f‖
    exact ((hlim_σ g).add h_rem_zero).congr fun j ↦ (h_lhs_split j).symm

/-- **Kleijn's Remote Contiguity First Lemma**: if `0 < d n` eventually as `n → ∞` and every
subsequence of `rescaledInvRnDeriv (d n) (P n) (Q n)` under `Q n` has a further subsequence
converging weakly on `ℝ≥0∞` to a probability measure supported on `ℝ≥0`, then `Q` is `d`-remotely
contiguous with respect to `P` along `atTop`. -/
theorem isRemotelyContiguous_atTop_of_hasTightRescaledInvRnDerivSubseq {d : ℕ → ℝ}
    {P Q : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hd : ∀ᶠ n in atTop, 0 < d n) (hsub : HasTightRescaledInvRnDerivSubseq d P Q) :
    IsRemotelyContiguous atTop d Q P :=
  isRemotelyContiguous_of_rescaledInvRnDeriv_tight hd
    (hasTightRescaledInvRnDerivSubseq_iff_eventually_tail_lt.mp hsub)

end ProkhorovSubsequential

end RadonNikodymAndProkhorov

section Witnesses

/-- Weighted Bernoulli probability measure on `Bool` placing mass `((n + 2 : ℝ))⁻¹` on `true` and
`1 - ((n + 2 : ℝ))⁻¹` on `false`. -/
@[expose] noncomputable def bernoulliInvAddTwoBool (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (((n : ℝ) + 2)⁻¹) • Measure.dirac true +
    ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹) • Measure.dirac false

private lemma inv_nat_add_two_mem_Ioo (n : ℕ) : ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Each `bernoulliInvAddTwoBool n` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliInvAddTwoBool (n : ℕ) :
    IsProbabilityMeasure (bernoulliInvAddTwoBool n) := by
  rw [isProbabilityMeasure_iff]; obtain ⟨hp0, hp1⟩ := inv_nat_add_two_mem_Ioo n
  simp only [bernoulliInvAddTwoBool, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp0.le (sub_nonneg.mpr hp1.le), add_sub_cancel, ENNReal.ofReal_one]

/-- Mass of `{true}` under `bernoulliInvAddTwoBool n`. -/
@[simp]
theorem bernoulliInvAddTwoBool_real_singleton_true (n : ℕ) :
    (bernoulliInvAddTwoBool n).real {true} = ((n : ℝ) + 2)⁻¹ := by
  obtain ⟨hp0, _⟩ := inv_nat_add_two_mem_Ioo n
  simp [bernoulliInvAddTwoBool, measureReal_def, ENNReal.toReal_ofReal hp0.le]

/-- Positive witness on `Bool`: the constant point mass `Measure.dirac true` is remotely
contiguous at rate `((n + 2 : ℝ))⁻¹` with respect to `bernoulliInvAddTwoBool n` along `atTop`. -/
theorem isRemotelyContiguous_bernoulliInvAddTwoBool_dirac :
    IsRemotelyContiguous atTop (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹)
      (fun _ : ℕ ↦ Measure.dirac true) bernoulliInvAddTwoBool := by
  rw [isRemotelyContiguous_iff_measureReal_isLittleO]; intro A _ hPA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (isLittleO_iff.mp hPA (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hbound := hN n hn
  obtain ⟨hp0, _⟩ := inv_nat_add_two_mem_Ioo n
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg hp0.le] at hbound
  have hnot_true : true ∉ A n := fun hmem ↦ by
    have hge : ((n : ℝ) + 2)⁻¹ ≤ (bernoulliInvAddTwoBool n).real (A n) := by
      rw [← bernoulliInvAddTwoBool_real_singleton_true n]
      exact measureReal_mono (singleton_subset_iff.mpr hmem)
    linarith
  simp [measureReal_def, Measure.dirac_apply' true trivial, Set.indicator_of_notMem hnot_true]

/-- Negative witness on `Bool`: `Measure.dirac true` is not classically contiguous with respect to
`bernoulliInvAddTwoBool n` along `atTop`. -/
theorem not_isContiguous_bernoulliInvAddTwoBool_dirac :
    ¬ IsContiguous atTop (fun _ : ℕ ↦ Measure.dirac true) bernoulliInvAddTwoBool := by
  intro hcont
  have hP_zero : Tendsto (fun n : ℕ ↦ (bernoulliInvAddTwoBool n).real {true}) atTop (𝓝 0) := by
    simp only [bernoulliInvAddTwoBool_real_singleton_true]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQ_zero := (hcont.tendsto_measureReal (fun _ ↦ trivial) hP_zero).congr
    (f₂ := fun _ : ℕ ↦ (1 : ℝ)) fun _ ↦ by simp [measureReal_def]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hQ_zero)

/-- Concrete separation witness on `Bool`: there exist probability measure sequences `P` and `Q` on
`Bool` such that `(P n).real {true} = ((n + 2 : ℝ))⁻¹`, `Q` is `((n + 2 : ℝ))⁻¹`-remotely
contiguous with respect to `P` along `atTop`, yet `Q` is not classically contiguous with respect to
`P` along `atTop`. -/
theorem exists_isRemotelyContiguous_not_isContiguous_bool :
    ∃ (P Q : ℕ → Measure Bool),
      (∀ n, IsProbabilityMeasure (P n)) ∧ (∀ n, IsProbabilityMeasure (Q n)) ∧
      (∀ n, (P n).real {true} = ((n : ℝ) + 2)⁻¹) ∧
      IsRemotelyContiguous atTop (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Q P ∧ ¬ IsContiguous atTop Q P :=
  ⟨bernoulliInvAddTwoBool, fun _ ↦ Measure.dirac true, inferInstance, fun _ ↦ inferInstance,
    bernoulliInvAddTwoBool_real_singleton_true,
    isRemotelyContiguous_bernoulliInvAddTwoBool_dirac,
    not_isContiguous_bernoulliInvAddTwoBool_dirac⟩

/-- Singular Dirac negative witness on `Bool`: for `P n = Measure.dirac false` and
`Q n = Measure.dirac true`, `Q` fails to be `d`-remotely contiguous with respect to `P` along
`atTop` for every rate sequence `d : ℕ → ℝ`. -/
theorem not_isRemotelyContiguous_singular_dirac_bool (d : ℕ → ℝ) :
    ¬ IsRemotelyContiguous atTop d
        (fun _ : ℕ ↦ Measure.dirac true) (fun _ : ℕ ↦ Measure.dirac false) := by
  intro hrc
  have hP_zero : (fun _ : ℕ ↦ (Measure.dirac false).real ({true} : Set Bool)) =o[atTop] d := by
    simp [measureReal_def]
  have hQ_zero := (hrc.tendsto_measureReal (fun _ ↦ trivial) hP_zero).congr
    (f₂ := fun _ : ℕ ↦ (1 : ℝ)) fun _ ↦ by simp [measureReal_def]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hQ_zero)

/-- For mutually singular Dirac measures `Measure.dirac false` and `Measure.dirac true` on `Bool`
and any positive scale `0 < d`, `rescaledInvRnDeriv d (Measure.dirac false) (Measure.dirac true)`
is `Measure.dirac true`-almost everywhere equal to `⊤`. -/
theorem rescaledInvRnDeriv_dirac_false_true_ae_eq_top {d : ℝ} (hd : 0 < d) :
    rescaledInvRnDeriv d (Measure.dirac false) (Measure.dirac true) =ᵐ[Measure.dirac true]
      fun _ ↦ ⊤ := by
  have hsing : Measure.dirac false ⟂ₘ Measure.dirac true := ⟨{false}ᶜ, trivial, by simp, by simp⟩
  filter_upwards [(Measure.rnDeriv_eq_zero _ _).mpr hsing] with ω hω
  change ENNReal.ofReal d * ((Measure.dirac false).rnDeriv (Measure.dirac true) ω)⁻¹ = ⊤
  rw [hω, Pi.zero_apply, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne']

/-- Sharpness witness for `ℝ≥0` vs. `ℝ≥0∞` sublimits: when `0 < d n` eventually, the law of
`rescaledInvRnDeriv (d n) (Measure.dirac false) (Measure.dirac true)` under `Measure.dirac true`
converges weakly in `ProbabilityMeasure ℝ≥0∞` to `Measure.dirac ⊤`, even though remote contiguity
fails at every rate `d`. -/
theorem tendsto_map_rescaledInvRnDeriv_singular_dirac_bool {d : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, 0 < d n) :
    Tendsto (fun n ↦ ProbabilityMeasure.map (⟨Measure.dirac true, inferInstance⟩ :
        ProbabilityMeasure Bool)
        (rescaledInvRnDeriv (d n) (Measure.dirac false) (Measure.dirac true)))
      atTop (𝓝 ⟨Measure.dirac (⊤ : ℝ≥0∞), inferInstance⟩) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [hd] with n hdn
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.dirac (⊤ : ℝ≥0∞) =
    (Measure.dirac true).map (rescaledInvRnDeriv (d n) (Measure.dirac false) (Measure.dirac true))
  have hae := rescaledInvRnDeriv_dirac_false_true_ae_eq_top hdn
  rw [Filter.EventuallyEq, ae_dirac_eq] at hae
  rw [Measure.map_dirac' (measurable_rescaledInvRnDeriv _ _ _), hae]

/-- The singular pair `P n = Measure.dirac false`, `Q n = Measure.dirac true` fails
`HasTightRescaledInvRnDerivSubseq` whenever `0 < d n` eventually. -/
theorem not_hasTightRescaledInvRnDerivSubseq_singular_dirac_bool {d : ℕ → ℝ}
    (hd : ∀ᶠ n in atTop, 0 < d n) :
    ¬ HasTightRescaledInvRnDerivSubseq d
        (fun _ : ℕ ↦ Measure.dirac false) (fun _ : ℕ ↦ Measure.dirac true) :=
  fun hsub ↦ not_isRemotelyContiguous_singular_dirac_bool d
    (isRemotelyContiguous_atTop_of_hasTightRescaledInvRnDerivSubseq hd hsub)

end Witnesses

end MeasureTheory

end
