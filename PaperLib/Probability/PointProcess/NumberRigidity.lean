module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Number Rigidity, Asymptotically Uncorrelated Weak Laws, and Semigroup Trace Criteria

General, domain-agnostic point-process number rigidity theory following Ghosh–Peres (2017),
Holroyd–Soo (2013), and the Laplace-trace bounded-variance and vanishing-covariance criterion,
covering `IsNumberRigidAt`/`IsNumberRigid`/`IsNumberRigidAbove`, the Ghosh–Peres linear statistics
approximation theorem, the asymptotically uncorrelated L² weak law of large numbers along a
strictly increasing subsequence, the Laplace-trace semigroup criteria for sequences diverging to
`+∞`, and domain-authentic `[Nontrivial]` positive (shifted half-lattice) and negative (homogeneous
Poisson random measure) witnesses.

## Main declarations

- `ProbabilityTheory.IsNumberRigidAt`, `ProbabilityTheory.IsNumberRigid`,
  `ProbabilityTheory.IsNumberRigidAbove`, `ProbabilityTheory.IsNumberRigidAbove.isNumberRigid`.
- `ProbabilityTheory.measurable_toReal_setLIntegral_compl`,
  `ProbabilityTheory.isNumberRigidAt_of_tendsto_variance_zero`,
  `ProbabilityTheory.isNumberRigidAt_of_tendstoUniformlyOn_variance_zero`.
- `ProbabilityTheory.exists_strictMono_tendsto_l2_average_zero`.
- `ProbabilityTheory.pointProcessOfSeq`, `ProbabilityTheory.measurable_pointProcessOfSeq`,
  `ProbabilityTheory.laplaceTrace`, `ProbabilityTheory.integral_exp_neg_mul_pointProcessOfSeq`,
  `ProbabilityTheory.integral_exp_neg_mul_split`,
  `ProbabilityTheory.tendsto_setIntegral_exp_neg_mul_pointProcessOfSeq`,
  `ProbabilityTheory.isNumberRigidAbove_pointProcessOfSeq_of_bounded_var_vanishing_cov`,
  `ProbabilityTheory.isNumberRigid_pointProcessOfSeq_of_bounded_var_vanishing_cov`,
  `ProbabilityTheory.isNumberRigidAbove_pointProcessOfSeq_of_limsup_var_lt_top`,
  `ProbabilityTheory.isNumberRigidAbove_pointProcessOfSeq_of_vanishing_var`.
- `ProbabilityTheory.exists_nontrivial_numberRigidAbove_witness`,
  `ProbabilityTheory.not_isNumberRigidAt_poisson_Icc`,
  `ProbabilityTheory.exists_nontrivial_nonRigid_poisson_witness`.

## References

* Pierre Yves Gaudreau Lamarre, Promit Ghosal, Wenxuan Li, Yuchen Liao, *Rigidity of the
  Stochastic Airy Operator*, arXiv:2112.10607 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Number rigidity predicates -/

section Predicates

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A random measure `M : Ω → Measure X` under `P` is number rigid at a set `B ⊆ X` if its real
mass `(M ω).real B` is `P`-almost surely a measurable function of the exterior restriction
`(M ω).restrict Bᶜ`. -/
def IsNumberRigidAt (P : Measure Ω) (M : Ω → Measure X) (B : Set X) : Prop :=
  ∃ F : Measure X → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, (M ω).real B = F ((M ω).restrict Bᶜ)

theorem isNumberRigidAt_def {P : Measure Ω} {M : Ω → Measure X} {B : Set X} :
    IsNumberRigidAt P M B ↔
      ∃ F : Measure X → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, (M ω).real B = F ((M ω).restrict Bᶜ) :=
  Iff.rfl

@[grind =]
theorem isNumberRigidAt_iff {P : Measure Ω} {M : Ω → Measure X} {B : Set X} :
    IsNumberRigidAt P M B ↔
      ∃ F : Measure X → ℝ, Measurable F ∧ ∀ᵐ ω ∂P, (M ω).real B = F ((M ω).restrict Bᶜ) :=
  Iff.rfl

/-- Number rigidity at `B` is invariant under `P`-almost everywhere modification of `M`. -/
theorem IsNumberRigidAt.congr_ae {P : Measure Ω} {M M' : Ω → Measure X} {B : Set X}
    (h : IsNumberRigidAt P M B) (hM : M =ᵐ[P] M') : IsNumberRigidAt P M' B := by
  rcases h with ⟨F, hF, hae⟩
  exact ⟨F, hF, by filter_upwards [hae, hM] with ω hω hEq; rwa [← hEq]⟩

/-- A random measure whose real mass on `B` is `P`-almost surely constant is number rigid at `B`. -/
theorem IsNumberRigidAt.of_ae_const {P : Measure Ω} {M : Ω → Measure X} {B : Set X} {c : ℝ}
    (hc : ∀ᵐ ω ∂P, (M ω).real B = c) : IsNumberRigidAt P M B :=
  ⟨fun _ ↦ c, measurable_const, hc⟩

@[simp]
theorem isNumberRigidAt_empty (P : Measure Ω) (M : Ω → Measure X) : IsNumberRigidAt P M ∅ :=
  IsNumberRigidAt.of_ae_const (c := 0) (Eventually.of_forall fun _ ↦ by simp)

/-- A random measure `M : Ω → Measure X` on a bornological measurable space is number rigid if it
is number rigid at every bounded measurable set `B ⊆ X`. -/
def IsNumberRigid [Bornology X] (P : Measure Ω) (M : Ω → Measure X) : Prop :=
  ∀ B : Set X, MeasurableSet B → IsBounded B → IsNumberRigidAt P M B

theorem isNumberRigid_def [Bornology X] {P : Measure Ω} {M : Ω → Measure X} :
    IsNumberRigid P M ↔ ∀ B : Set X, MeasurableSet B → IsBounded B → IsNumberRigidAt P M B :=
  Iff.rfl

@[grind =]
theorem isNumberRigid_iff [Bornology X] {P : Measure Ω} {M : Ω → Measure X} :
    IsNumberRigid P M ↔ ∀ B : Set X, MeasurableSet B → IsBounded B → IsNumberRigidAt P M B :=
  Iff.rfl

/-- Number rigidity is invariant under `P`-almost everywhere modification of `M`. -/
theorem IsNumberRigid.congr_ae [Bornology X] {P : Measure Ω} {M M' : Ω → Measure X}
    (h : IsNumberRigid P M) (hM : M =ᵐ[P] M') : IsNumberRigid P M' :=
  fun B hBm hBb ↦ (h B hBm hBb).congr_ae hM

/-- A random measure `M : Ω → Measure ℝ` is number rigid above if it is number rigid at every
measurable set `B ⊆ ℝ` that is bounded above. -/
def IsNumberRigidAbove (P : Measure Ω) (M : Ω → Measure ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → BddAbove B → IsNumberRigidAt P M B

theorem isNumberRigidAbove_def {P : Measure Ω} {M : Ω → Measure ℝ} :
    IsNumberRigidAbove P M ↔ ∀ B : Set ℝ, MeasurableSet B → BddAbove B → IsNumberRigidAt P M B :=
  Iff.rfl

@[grind =]
theorem isNumberRigidAbove_iff {P : Measure Ω} {M : Ω → Measure ℝ} :
    IsNumberRigidAbove P M ↔ ∀ B : Set ℝ, MeasurableSet B → BddAbove B → IsNumberRigidAt P M B :=
  Iff.rfl

/-- Number rigidity above is invariant under `P`-almost everywhere modification of `M`. -/
theorem IsNumberRigidAbove.congr_ae {P : Measure Ω} {M M' : Ω → Measure ℝ}
    (h : IsNumberRigidAbove P M) (hM : M =ᵐ[P] M') : IsNumberRigidAbove P M' :=
  fun B hBm hBb ↦ (h B hBm hBb).congr_ae hM

/-- Number rigidity on all measurable sets bounded above implies standard number rigidity on all
bounded measurable sets of `ℝ`. -/
theorem IsNumberRigidAbove.isNumberRigid {P : Measure Ω} {M : Ω → Measure ℝ}
    (h : IsNumberRigidAbove P M) : IsNumberRigid P M :=
  fun B hBm hBb ↦ h B hBm hBb.bddAbove

end Predicates

/-! ### Ghosh–Peres linear statistics criterion -/

section GhoshPeres

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- For a measurable nonnegative function `g : X → ℝ` and a measurable set `B ⊆ X`, the exterior
integral functional `ν ↦ (∫⁻ x in Bᶜ, ENNReal.ofReal (g x) ∂ν).toReal` is measurable on
`Measure X`. -/
theorem measurable_toReal_setLIntegral_compl {B : Set X} (hB : MeasurableSet B)
    {g : X → ℝ} (hg : Measurable g) :
    Measurable fun ν : Measure X ↦ (∫⁻ x in Bᶜ, ENNReal.ofReal (g x) ∂ν).toReal := by
  have heq : (fun ν : Measure X ↦ (∫⁻ x in Bᶜ, ENNReal.ofReal (g x) ∂ν).toReal) =
      fun ν ↦ (∫⁻ x, Bᶜ.indicator (fun y ↦ ENNReal.ofReal (g y)) x ∂ν).toReal :=
    funext fun ν ↦ congrArg ENNReal.toReal (lintegral_indicator hB.compl _).symm
  rw [heq]
  exact (Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp hg).indicator hB.compl)).ennreal_toReal

private lemma tendstoInMeasure_sub_mean_of_variance_tendsto_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hL2 : ∀ n, MemLp (Z n) 2 P)
    (hvar : Tendsto (fun n ↦ variance (Z n) P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ Z n ω - ∫ ω', Z n ω' ∂P) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim_enn : Tendsto (fun n ↦ ENNReal.ofReal (variance (Z n) P / ε ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hvar.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
    (fun _ ↦ zero_le) fun n ↦ ?_
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
    meas_ge_le_variance_div_sq (hL2 n) hε

/-- **Ghosh–Peres linear statistics criterion for number rigidity.** If a sequence of nonnegative
measurable test functions `f n : X → ℝ` approximates `1_B` along `M ω` in the sense that
`∫ x in B, f n x ∂(M ω) → (M ω).real B` almost surely while the global linear statistics
`Z n ω := ∫ x, f n x ∂(M ω)` belong to `L²(P)` with `Var[Z n; P] → 0`, then `M` is number rigid
at `B`. -/
theorem isNumberRigidAt_of_tendsto_variance_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure X} {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, M ω B < ∞)
    {f : ℕ → X → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hf_int : ∀ᵐ ω ∂P, ∀ n, Integrable (f n) (M ω))
    (hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ x in B, f n x ∂(M ω)) atTop (𝓝 ((M ω).real B)))
    (hZ_L2 : ∀ n, MemLp (fun ω ↦ ∫ x, f n x ∂(M ω)) 2 P)
    (hZ_var : Tendsto (fun n ↦ variance (fun ω ↦ ∫ x, f n x ∂(M ω)) P) atTop (𝓝 0)) :
    IsNumberRigidAt P M B := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∫ x, f n x ∂(M ω)
  let m : ℕ → ℝ := fun n ↦ ∫ ω, Z n ω ∂P
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_sub_mean_of_variance_tendsto_zero hZ_L2 hZ_var).exists_seq_tendsto_ae
  let g : ℕ → Measure X → EReal := fun k ν ↦
    ((m (φ k) - (∫⁻ x in Bᶜ, ENNReal.ofReal (f (φ k) x) ∂ν).toReal : ℝ) : EReal)
  let F : Measure X → ℝ := fun ν ↦ EReal.toReal (Filter.liminf (fun k ↦ g k ν) atTop)
  refine ⟨F, Measurable.ereal_toReal (Measurable.liminf fun k ↦
    (measurable_const.sub
      (measurable_toReal_setLIntegral_compl hB (hf_meas (φ k)))).coe_real_ereal), ?_⟩
  filter_upwards [hfin, hf_int, hf_lim, hφ_ae] with ω _ hω_int hω_lim hω_sub
  have hsplit (k : ℕ) :
      m (φ k) - (∫⁻ x in Bᶜ, ENNReal.ofReal (f (φ k) x) ∂((M ω).restrict Bᶜ)).toReal =
        (∫ x in B, f (φ k) x ∂(M ω)) - (Z (φ k) ω - m (φ k)) := by
    have hcompl : ∫ x in Bᶜ, f (φ k) x ∂(M ω) =
        (∫⁻ x in Bᶜ, ENNReal.ofReal (f (φ k) x) ∂((M ω).restrict Bᶜ)).toReal := by
      rw [Measure.restrict_restrict_of_subset Subset.rfl,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hf_nonneg (φ k)))
          (hω_int (φ k)).aestronglyMeasurable.restrict]
    linarith [integral_add_compl hB (hω_int (φ k))]
  have hlim_real : Tendsto (fun k ↦ m (φ k) -
      (∫⁻ x in Bᶜ, ENNReal.ofReal (f (φ k) x) ∂((M ω).restrict Bᶜ)).toReal)
      atTop (𝓝 ((M ω).real B)) := by
    simp_rw [hsplit]
    have h1 : Tendsto (fun k ↦ ∫ x in B, f (φ k) x ∂(M ω)) atTop (𝓝 ((M ω).real B)) :=
      hω_lim.comp hφ_mono.tendsto_atTop
    have h2 : Tendsto (fun k ↦ Z (φ k) ω - m (φ k)) atTop (𝓝 0) := hω_sub
    simpa only [sub_zero] using h1.sub h2
  have hg_lim :
      Tendsto (fun k ↦ g k ((M ω).restrict Bᶜ)) atTop (𝓝 (((M ω).real B : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hlim_real
  dsimp only [F]
  rw [hg_lim.liminf_eq, EReal.toReal_coe]

/-- Uniform-convergence specialization of the Ghosh–Peres linear statistics criterion: if `f n`
converges uniformly to `1` on `B` while `M ω B < ∞` almost surely, `∫ x in B, f n x ∂(M ω)`
automatically converges to `(M ω).real B`. -/
theorem isNumberRigidAt_of_tendstoUniformlyOn_variance_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure X} {B : Set X} (hB : MeasurableSet B) (hfin : ∀ᵐ ω ∂P, M ω B < ∞)
    {f : ℕ → X → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf_nonneg : ∀ n x, 0 ≤ f n x)
    (hf_int : ∀ᵐ ω ∂P, ∀ n, Integrable (f n) (M ω))
    (hf_unif : TendstoUniformlyOn f (fun _ ↦ (1 : ℝ)) atTop B)
    (hZ_L2 : ∀ n, MemLp (fun ω ↦ ∫ x, f n x ∂(M ω)) 2 P)
    (hZ_var : Tendsto (fun n ↦ variance (fun ω ↦ ∫ x, f n x ∂(M ω)) P) atTop (𝓝 0)) :
    IsNumberRigidAt P M B := by
  refine isNumberRigidAt_of_tendsto_variance_zero hB hfin hf_meas hf_nonneg hf_int ?_ hZ_L2 hZ_var
  filter_upwards [hfin, hf_int] with ω hω_fin hω_int
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hB0 : (M ω).real B = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hμ0 : M ω B = 0 := by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hω_fin.ne] at hB0
    simp [hB0, Measure.restrict_eq_zero.mpr hμ0, hε]
  · have hBpos : 0 < (M ω).real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hB0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / (2 * (M ω).real B)) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have : IsFiniteMeasure ((M ω).restrict B) := isFiniteMeasure_restrict.mpr hω_fin.ne
    have hsub : (∫ x in B, f n x ∂(M ω)) - (M ω).real B = ∫ x in B, (f n x - 1) ∂(M ω) := by
      rw [show (M ω).real B = ∫ _x in B, (1 : ℝ) ∂(M ω) by simp [Measure.real],
        ← integral_sub (hω_int n).integrableOn (integrable_const 1)]
    have hnorm : ‖∫ x in B, (f n x - 1) ∂(M ω)‖ ≤
        (ε / (2 * (M ω).real B)) * ((M ω).restrict B).real univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [ae_restrict_mem hB] with x hx
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
      exact (hN n hn x hx).le
    rw [measureReal_restrict_apply_univ, Real.norm_eq_abs] at hnorm
    have hcalc : (ε / (2 * (M ω).real B)) * (M ω).real B = ε / 2 := by field_simp [hBpos.ne']
    rw [Real.dist_eq, hsub]; linarith

end GhoshPeres

/-! ### Asymptotically uncorrelated L² weak law of large numbers -/

section AsymptoticallyUncorrelatedWLLN

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_next_small_cov {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0))
    (prev : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, prev n < m ∧ ∀ k ≤ n, |∫ ω, X (prev k) ω * X m ω ∂P| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  have hfin : ∀ k : Fin (n + 1), ∃ N_k : ℕ, ∀ m ≥ N_k,
      |∫ ω, X (prev k.val) ω * X m ω ∂P| ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun k ↦ by
    obtain ⟨N_k, hNk⟩ := Metric.tendsto_atTop.mp (hcov (prev k.val))
      (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
    exact ⟨N_k, fun m hm ↦ by simpa only [Real.dist_eq, sub_zero] using (hNk m hm).le⟩
  choose N hN using hfin
  let M : ℕ := max (prev n + 1) ((Finset.univ : Finset (Fin (n + 1))).sup N)
  refine ⟨M, lt_of_lt_of_le (Nat.lt_succ_self (prev n)) (le_max_left _ _), fun k hk ↦ ?_⟩
  let kf : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact hN kf M (le_trans (Finset.le_sup (f := N) (Finset.mem_univ kf)) (le_max_right _ _))

private def decCovSeq {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0)) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Classical.choose (exists_next_small_cov hcov (fun k ↦ decCovSeq hcov (min k n)) n)

private lemma decCovSeq_strictMono {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0)) :
    StrictMono (decCovSeq hcov) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simpa only [decCovSeq, min_self] using
      (Classical.choose_spec (exists_next_small_cov hcov (fun k ↦ decCovSeq hcov (min k n)) n)).1

private lemma decCovSeq_cov_le {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0)) {k j : ℕ} (hkj : k < j) :
    |∫ ω, X (decCovSeq hcov k) ω * X (decCovSeq hcov j) ω ∂P| ≤ 1 / (j : ℝ) := by
  cases j with
  | zero => exact (Nat.not_lt_zero k hkj).elim
  | succ n =>
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hkj
    have hbound := (Classical.choose_spec
      (exists_next_small_cov hcov (fun i ↦ decCovSeq hcov (min i n)) n)).2 k hkn
    rw [min_eq_left hkn] at hbound
    simpa only [decCovSeq, Nat.cast_succ] using hbound

private lemma sum_range_inv_le_one (j : ℕ) : ∑ _i ∈ Finset.range j, (1 / (j : ℝ)) ≤ 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hj : j = 0
  · simp [hj]
  · rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hj)]

private lemma sum_offdiag_inv_le (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) := by
  have hswap : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), ∑ _i ∈ Finset.range j, (1 / (j : ℝ)) := by
    have h1 : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), if i < j then (1 / (j : ℝ)) else 0 := fun i _ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; omega
    have h2 : ∀ j ∈ Finset.range (n + 1), ∑ _i ∈ Finset.range j, (1 / (j : ℝ)) =
        ∑ i ∈ Finset.range (n + 1), if i < j then (1 / (j : ℝ)) else 0 := fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj ↦ (h2 j hj).symm
  rw [hswap]
  exact (Finset.sum_le_sum fun j _ ↦ sum_range_inv_le_one j).trans_eq (by simp)

private lemma sum_cov_decCovSeq_le {P : Measure Ω} {X : ℕ → Ω → ℝ} {C : ℝ}
    (hsq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂P ≤ C)
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0)) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ∫ ω, X (decCovSeq hcov i) ω * X (decCovSeq hcov j) ω ∂P ≤
      (C + 2) * ((n + 1 : ℕ) : ℝ) := by
  let r := decCovSeq hcov
  have hrow (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ∑ j ∈ Finset.range (n + 1), ∫ ω, X (r i) ω * X (r j) ω ∂P ≤
        C + 1 + ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) := by
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    have hdecomp : Finset.range (n + 1) = Finset.range i ∪ ({i} ∪ Finset.Ioo i (n + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hdisj1 : Disjoint (Finset.range i) ({i} ∪ Finset.Ioo i (n + 1)) := by
      rw [Finset.disjoint_left]; intro j hj h2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo] at hj h2
      omega
    have hdisj2 : Disjoint ({i} : Finset ℕ) (Finset.Ioo i (n + 1)) := by
      rw [Finset.disjoint_left]; intro j hj h2
      simp only [Finset.mem_singleton, Finset.mem_Ioo] at hj h2; omega
    rw [hdecomp, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hdiag : ∫ ω, X (r i) ω * X (r i) ω ∂P ≤ C := by simpa only [sq] using hsq (r i)
    have hlow : ∑ j ∈ Finset.range i, ∫ ω, X (r i) ω * X (r j) ω ∂P ≤ 1 :=
      (Finset.sum_le_sum (g := fun _ ↦ 1 / (i : ℝ)) fun j hj ↦ by
        rw [show (∫ ω, X (r i) ω * X (r j) ω ∂P) = ∫ ω, X (r j) ω * X (r i) ω ∂P by
          congr 1; ext ω; ring]
        exact (le_abs_self _).trans (decCovSeq_cov_le hcov (Finset.mem_range.mp hj))).trans
        (sum_range_inv_le_one i)
    have hhigh : ∑ j ∈ Finset.Ioo i (n + 1), ∫ ω, X (r i) ω * X (r j) ω ∂P ≤
        ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) :=
      Finset.sum_le_sum fun j hj ↦
        (le_abs_self _).trans (decCovSeq_cov_le hcov (Finset.mem_Ioo.mp hj).1)
    linarith
  calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∫ ω, X (r i) ω * X (r j) ω ∂P
      ≤ ∑ i ∈ Finset.range (n + 1), (C + 1 + ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ))) :=
        Finset.sum_le_sum hrow
    _ = ∑ _i ∈ Finset.range (n + 1), (C + 1) +
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ioo i (n + 1), (1 / (j : ℝ)) :=
        Finset.sum_add_distrib
    _ ≤ (C + 1) * ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (C + 1)]
        exact add_le_add le_rfl (sum_offdiag_inv_le n)
    _ = (C + 2) * ((n + 1 : ℕ) : ℝ) := by ring

/-- **Asymptotically uncorrelated L² weak law of large numbers.** Given a sequence of centered,
uniformly L²-bounded real random variables `X n` whose pairwise correlations vanish as the
second index tends to infinity, there exists a strictly increasing subsequence `r : ℕ → ℕ` whose
Cesàro averages converge to `0` in `L²(P)` and in `P`-measure, and a further strictly increasing
subsequence `s : ℕ → ℕ` along which those Cesàro averages converge to `0` `P`-almost surely. -/
theorem exists_strictMono_tendsto_l2_average_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {C : ℝ} (hL2 : ∀ n, MemLp (X n) 2 P) (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hsq : ∀ n, ∫ ω, (X n ω) ^ 2 ∂P ≤ C)
    (hcov : ∀ i, Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω, ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), X (r k) ω) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      TendstoInMeasure P
        (fun n ω ↦ (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), X (r k) ω) atTop 0 ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P,
        Tendsto (fun m : ℕ ↦
          (1 / ((s m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (s m + 1), X (r k) ω) atTop (𝓝 0) := by
  let r : ℕ → ℕ := decCovSeq hcov
  let A : ℕ → Ω → ℝ := fun n ω ↦
    (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), X (r k) ω
  have hA_L2 (n : ℕ) : MemLp (A n) 2 P :=
    (memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦ hL2 (r k)).const_mul _
  have hA_mean (n : ℕ) : ∫ ω, A n ω ∂P = 0 := by
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hL2 (r k)).integrable one_le_two]
    simp [hmean]
  have hA_sq_bound (n : ℕ) : ∫ ω, (A n ω) ^ 2 ∂P ≤ (C + 2) / ((n + 1 : ℕ) : ℝ) := by
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hmul_int (i j : ℕ) : Integrable (fun ω ↦ X (r i) ω * X (r j) ω) P :=
      (hL2 (r i)).integrable_mul (hL2 (r j))
    have hexpand (ω : Ω) : (A n ω) ^ 2 = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), X (r i) ω * X (r j) ω := by
      dsimp only [A]; rw [mul_pow, sq (∑ k ∈ Finset.range (n + 1), X (r k) ω), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hint_eq : ∫ ω, (A n ω) ^ 2 ∂P = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ∫ ω, X (r i) ω * X (r j) ω ∂P := by
      simp_rw [hexpand]
      rw [integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul_int i j]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hmul_int i j
    rw [hint_eq]
    exact (mul_le_mul_of_nonneg_left (sum_cov_decCovSeq_le hsq hcov n) (sq_nonneg _)).trans_eq
      (by field_simp [hNpos.ne'])
  have hl2_zero : Tendsto (fun n : ℕ ↦ ∫ ω, (A n ω) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hA_sq_bound
  have hvar_zero : Tendsto (fun n ↦ variance (A n) P) atTop (𝓝 0) := by
    have hvar (n : ℕ) : variance (A n) P = ∫ ω, (A n ω) ^ 2 ∂P :=
      variance_of_integral_eq_zero (hA_L2 n).aemeasurable (hA_mean n)
    simpa only [hvar] using hl2_zero
  have hmeas_zero : TendstoInMeasure P A atTop 0 := by
    simpa only [hA_mean, sub_zero] using
      tendstoInMeasure_sub_mean_of_variance_tendsto_zero hA_L2 hvar_zero
  obtain ⟨s, hs_mono, hs_ae⟩ := hmeas_zero.exists_seq_tendsto_ae
  exact ⟨r, decCovSeq_strictMono hcov, hl2_zero, hmeas_zero, s, hs_mono, hs_ae⟩

end AsymptoticallyUncorrelatedWLLN

/-! ### Laplace-trace bounded-variance and vanishing-covariance rigidity criteria -/

section LaplaceTraceCriteria

variable {Ω : Type*}

/-- Counting random measure associated with a sequence of real-valued random points
`Λ : ℕ → Ω → ℝ`, defined by `Measure.sum (fun k ↦ Measure.dirac (Λ k ω))`. -/
def pointProcessOfSeq (Λ : ℕ → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  Measure.sum (fun k ↦ Measure.dirac (Λ k ω))

/-- Defining equation for `pointProcessOfSeq`. -/
theorem pointProcessOfSeq_def (Λ : ℕ → Ω → ℝ) (ω : Ω) :
    pointProcessOfSeq Λ ω = Measure.sum (fun k ↦ Measure.dirac (Λ k ω)) := rfl

/-- If each coordinate `Λ k : Ω → ℝ` is measurable, then `pointProcessOfSeq Λ : Ω → Measure ℝ` is
measurable for the Giry evaluation `σ`-algebra. -/
@[fun_prop]
theorem measurable_pointProcessOfSeq [MeasurableSpace Ω] {Λ : ℕ → Ω → ℝ}
    (hΛ : ∀ k, Measurable (Λ k)) : Measurable (pointProcessOfSeq Λ) :=
  TauCeti.MeasureTheory.measurable_sum_dirac.comp (measurable_pi_iff.mpr hΛ)

/-- The Laplace trace (semigroup trace) `laplaceTrace Λ t ω := ∑' k, Real.exp (-t * Λ k ω)` of a
real-valued point sequence `Λ : ℕ → Ω → ℝ` at inverse temperature `t : ℝ`. -/
def laplaceTrace (Λ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' k, Real.exp (-t * Λ k ω)

/-- Defining equation for `laplaceTrace`. -/
theorem laplaceTrace_def (Λ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    laplaceTrace Λ t ω = ∑' k, Real.exp (-t * Λ k ω) := rfl

/-- For a fixed realization `ω`, when `∑' k, Real.exp (-t * Λ k ω)` is summable,
`x ↦ Real.exp (-t * x)` is integrable with respect to `pointProcessOfSeq Λ ω` and its integral
equals `laplaceTrace Λ t ω`. -/
theorem integral_exp_neg_mul_pointProcessOfSeq {Λ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hsum : Summable (fun k ↦ Real.exp (-t * Λ k ω))) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (pointProcessOfSeq Λ ω) ∧
      ∫ x, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω) = laplaceTrace Λ t ω := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-t * x)) := by fun_prop
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (pointProcessOfSeq Λ ω) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, pointProcessOfSeq_def, lintegral_sum_measure]
    have hterm (k : ℕ) : ∫⁻ x, ‖Real.exp (-t * x)‖ₑ ∂Measure.dirac (Λ k ω) =
        ENNReal.ofReal (Real.exp (-t * Λ k ω)) := by
      rw [lintegral_dirac' _ hmeas.eNorm, Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.exp_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [pointProcessOfSeq_def] at hint ⊢
  rw [integral_sum_measure hint, laplaceTrace_def]
  exact tsum_congr fun k ↦ integral_dirac' _ _ hmeas.stronglyMeasurable

/-- Decomposition of `laplaceTrace Λ t ω` into interior (`B`) and exterior (`Bᶜ`) set integrals
against `pointProcessOfSeq Λ ω`. -/
theorem integral_exp_neg_mul_split {Λ : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω} {B : Set ℝ}
    (hB : MeasurableSet B) (hsum : Summable (fun k ↦ Real.exp (-t * Λ k ω))) :
    (∫ x in B, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω)) +
        (∫ x in Bᶜ, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω)) =
      laplaceTrace Λ t ω := by
  obtain ⟨hint, heq⟩ := integral_exp_neg_mul_pointProcessOfSeq hsum
  rw [integral_add_compl hB hint, heq]

private lemma count_pointProcessOfSeq_of_eventually_notMem {Λ : ℕ → Ω → ℝ} {ω : Ω} {B : Set ℝ}
    [DecidablePred (fun k ↦ Λ k ω ∈ B)] (hB : MeasurableSet B) {N : ℕ}
    (hnotmem : ∀ k, N ≤ k → Λ k ω ∉ B) :
    pointProcessOfSeq Λ ω B = ((Finset.range N).filter (fun k ↦ Λ k ω ∈ B)).card := by
  rw [pointProcessOfSeq_def, Measure.sum_apply _ hB,
    tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      rw [Measure.dirac_apply' _ hB,
        indicator_of_notMem (hnotmem k (not_lt.mp (Finset.mem_range.not.mp hk)))]]
  simp_rw [Measure.dirac_apply' _ hB]; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hkB : Λ k ω ∈ B <;> simp [hkB]

/-- If `Λ k ω → +∞` as `k → ∞` and `B ⊆ ℝ` is measurable and bounded above, then
`pointProcessOfSeq Λ ω B < ∞` and `∫ x in B, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω)` converges
to `(pointProcessOfSeq Λ ω).real B` as `t → 0+`. -/
theorem tendsto_setIntegral_exp_neg_mul_pointProcessOfSeq {Λ : ℕ → Ω → ℝ} {ω : Ω} {B : Set ℝ}
    (hB : MeasurableSet B) (hBb : BddAbove B) (h_atTop : Tendsto (fun k ↦ Λ k ω) atTop atTop) :
    pointProcessOfSeq Λ ω B < ∞ ∧
      Tendsto (fun t : ℝ ↦ ∫ x in B, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω))
        (𝓝[>] 0) (𝓝 ((pointProcessOfSeq Λ ω).real B)) := by
  classical
  obtain ⟨M, hM⟩ := hBb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_atTop.eventually_gt_atTop M)
  have hnotmem (k : ℕ) (hk : N ≤ k) : Λ k ω ∉ B := fun hmem ↦ (hN k hk).not_ge (hM hmem)
  have hcard := count_pointProcessOfSeq_of_eventually_notMem hB hnotmem
  refine ⟨hcard ▸ ENNReal.natCast_lt_top _, ?_⟩
  have hreal : (pointProcessOfSeq Λ ω).real B =
      ∑ _k ∈ (Finset.range N).filter (fun k ↦ Λ k ω ∈ B), (1 : ℝ) := by
    rw [measureReal_def, hcard, ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdirac_res (k : ℕ) : (Measure.dirac (Λ k ω)).restrict B =
      if Λ k ω ∈ B then Measure.dirac (Λ k ω) else 0 := by
    ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hB)]
    split_ifs with hkB
    · rw [Measure.dirac_apply' _ hs]
      by_cases hmem : Λ k ω ∈ s
      · simp [hmem, show Λ k ω ∈ s ∩ B from ⟨hmem, hkB⟩]
      · simp [hmem, show Λ k ω ∉ s ∩ B from fun h ↦ hmem h.1]
    · simp [show Λ k ω ∉ s ∩ B from fun h ↦ hkB h.2]
  have hsum_fin : (pointProcessOfSeq Λ ω).restrict B =
      ∑ k ∈ (Finset.range N).filter (fun k ↦ Λ k ω ∈ B), Measure.dirac (Λ k ω) := by
    ext s hs
    rw [pointProcessOfSeq_def, Measure.restrict_sum_of_countable, Measure.sum_apply _ hs]
    have hfin_apply :
        (∑ k ∈ (Finset.range N).filter (fun k ↦ Λ k ω ∈ B), Measure.dirac (Λ k ω)) s =
          ∑ k ∈ (Finset.range N).filter (fun k ↦ Λ k ω ∈ B), Measure.dirac (Λ k ω) s := by
      induction (Finset.range N).filter (fun k ↦ Λ k ω ∈ B) using Finset.induction with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    have hzero (k : ℕ) (hk : k ∉ Finset.range N) : (Measure.dirac (Λ k ω)).restrict B s = 0 := by
      rw [hdirac_res, ite_eq_right
        (fun h ↦ (hnotmem k (not_lt.mp (Finset.mem_range.not.mp hk)) h).elim)]; rfl
    rw [hfin_apply, tsum_eq_sum hzero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hdirac_res]; split_ifs <;> rfl
  have hsetInt (t : ℝ) : ∫ x in B, Real.exp (-t * x) ∂(pointProcessOfSeq Λ ω) =
      ∑ k ∈ (Finset.range N).filter (fun k ↦ Λ k ω ∈ B), Real.exp (-t * Λ k ω) := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-t * x)) := by fun_prop
    rw [hsum_fin, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    exact Finset.sum_congr rfl fun k _ ↦ integral_dirac' _ _ hmeas.stronglyMeasurable
  simp_rw [hsetInt, hreal]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-t * Λ k ω) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

variable [MeasurableSpace Ω]

/-- **Laplace-trace bounded-variance and vanishing-covariance criterion for number rigidity.**
If `Λ : ℕ → Ω → ℝ` diverges almost surely to `+∞`, its Laplace traces `laplaceTrace Λ t` are
almost surely summable and in `L²(P)` for every `t > 0`, their variances remain bounded as `t → 0+`,
and their covariances `cov[laplaceTrace Λ t, laplaceTrace Λ u; P]` vanish as `t → 0+` for each
fixed `u > 0`, then `pointProcessOfSeq Λ` is number rigid above (and hence number rigid). -/
theorem isNumberRigidAbove_pointProcessOfSeq_of_bounded_var_vanishing_cov
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℕ → Ω → ℝ}
    (h_atTop : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Λ k ω) atTop atTop)
    (h_summable : ∀ t > 0, ∀ᵐ ω ∂P, Summable (fun k ↦ Real.exp (-t * Λ k ω)))
    (h_memLp : ∀ t > 0, MemLp (laplaceTrace Λ t) 2 P)
    (h_bdd_var : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), variance (laplaceTrace Λ t) P ≤ C)
    (h_vanish_cov : ∀ u > 0,
      Tendsto (fun t ↦ cov[laplaceTrace Λ t, laplaceTrace Λ u; P]) (𝓝[>] 0) (𝓝 0)) :
    IsNumberRigidAbove P (pointProcessOfSeq Λ) := by
  obtain ⟨C, hC_ev⟩ := h_bdd_var
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC_ev)
  have hδ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ) : variance (laplaceTrace Λ t) P ≤ C :=
    hδ_ball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using htδ) ht0
  let tseq : ℕ → ℝ := fun n ↦ δ / (2 * ((n + 1 : ℕ) : ℝ))
  have htseq_pos (n : ℕ) : 0 < tseq n := by dsimp only [tseq]; positivity
  have htseq_lt (n : ℕ) : tseq n < δ := by
    dsimp only [tseq]; rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have htseq_lim : Tendsto tseq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop zero_lt_two
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
      (Eventually.of_forall htseq_pos)
  let X : ℕ → Ω → ℝ := fun n ω ↦ laplaceTrace Λ (tseq n) ω - ∫ ω', laplaceTrace Λ (tseq n) ω' ∂P
  have hX_L2 (n : ℕ) : MemLp (X n) 2 P := (h_memLp (tseq n) (htseq_pos n)).sub (memLp_const _)
  have hX_mean (n : ℕ) : ∫ ω, X n ω ∂P = 0 := by
    dsimp only [X]
    rw [integral_sub ((h_memLp (tseq n) (htseq_pos n)).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_sq (n : ℕ) : ∫ ω, (X n ω) ^ 2 ∂P ≤ C := by
    rw [← variance_eq_integral (h_memLp (tseq n) (htseq_pos n)).aemeasurable]
    exact hδ (tseq n) (htseq_pos n) (htseq_lt n)
  have hX_cov (i : ℕ) : Tendsto (fun j ↦ ∫ ω, X i ω * X j ω ∂P) atTop (𝓝 0) := by
    have hcov_eq (j : ℕ) : ∫ ω, X i ω * X j ω ∂P =
        cov[laplaceTrace Λ (tseq j), laplaceTrace Λ (tseq i); P] := by rw [covariance_comm]; rfl
    simp_rw [hcov_eq]; exact (h_vanish_cov (tseq i) (htseq_pos i)).comp htseq_lim
  obtain ⟨r, hr_mono, hr_l2, _, _⟩ :=
    exists_strictMono_tendsto_l2_average_zero hX_L2 hX_mean hX_sq hX_cov
  let f : ℕ → ℝ → ℝ := fun n x ↦
    (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), Real.exp (-tseq (r k) * x)
  have hf_meas (n : ℕ) : Measurable (f n) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ ↦ by fun_prop)
  have hf_nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hsum_all : ∀ᵐ ω ∂P, ∀ k, Summable (fun j ↦ Real.exp (-tseq (r k) * Λ j ω)) :=
    ae_all_iff.mpr fun k ↦ h_summable (tseq (r k)) (htseq_pos (r k))
  have hf_int : ∀ᵐ ω ∂P, ∀ n, Integrable (f n) (pointProcessOfSeq Λ ω) := by
    filter_upwards [hsum_all] with ω hω n
    exact (integrable_finsetSum _ fun k _ ↦
      (integral_exp_neg_mul_pointProcessOfSeq (hω k)).1).const_mul _
  have hZ_ae (n : ℕ) : (fun ω ↦ ∫ x, f n x ∂(pointProcessOfSeq Λ ω)) =ᵐ[P]
      fun ω ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), laplaceTrace Λ (tseq (r k)) ω := by
    filter_upwards [hsum_all] with ω hω
    dsimp only [f]
    rw [integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (integral_exp_neg_mul_pointProcessOfSeq (hω k)).1]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (integral_exp_neg_mul_pointProcessOfSeq (hω k)).2
  have hZ_L2 (n : ℕ) : MemLp (fun ω ↦ ∫ x, f n x ∂(pointProcessOfSeq Λ ω)) 2 P :=
    MemLp.ae_eq (hZ_ae n).symm
      ((memLp_finsetSum _ fun k _ ↦ h_memLp (tseq (r k)) (htseq_pos (r k))).const_mul _)
  have hZ_var : Tendsto (fun n ↦ variance (fun ω ↦ ∫ x, f n x ∂(pointProcessOfSeq Λ ω)) P)
      atTop (𝓝 0) := by
    have hvar_eq (n : ℕ) : variance (fun ω ↦ ∫ x, f n x ∂(pointProcessOfSeq Λ ω)) P =
        ∫ ω, ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), X (r k) ω) ^ 2 ∂P := by
      let Y : Ω → ℝ := fun ω ↦
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), laplaceTrace Λ (tseq (r k)) ω
      have hY_L2 : MemLp Y 2 P :=
        (memLp_finsetSum _ fun k _ ↦ h_memLp (tseq (r k)) (htseq_pos (r k))).const_mul _
      have hY_mean : ∫ ω, Y ω ∂P = (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), ∫ ω, laplaceTrace Λ (tseq (r k)) ω ∂P := by
        dsimp only [Y]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
          (h_memLp (tseq (r k)) (htseq_pos (r k))).integrable one_le_two]
      rw [variance_congr (hZ_ae n), variance_eq_integral hY_L2.aemeasurable, hY_mean]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Y, X]; rw [← mul_sub, ← Finset.sum_sub_distrib]
    simpa only [hvar_eq] using hr_l2
  intro B hB hBb
  have hfin : ∀ᵐ ω ∂P, pointProcessOfSeq Λ ω B < ∞ := by
    filter_upwards [h_atTop] with ω hω
    exact (tendsto_setIntegral_exp_neg_mul_pointProcessOfSeq hB hBb hω).1
  have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ x in B, f n x ∂(pointProcessOfSeq Λ ω))
      atTop (𝓝 ((pointProcessOfSeq Λ ω).real B)) := by
    filter_upwards [h_atTop, hsum_all] with ω hω hω_sum
    have hbase : Tendsto (fun k ↦ ∫ x in B, Real.exp (-tseq (r k) * x) ∂(pointProcessOfSeq Λ ω))
        atTop (𝓝 ((pointProcessOfSeq Λ ω).real B)) :=
      (tendsto_setIntegral_exp_neg_mul_pointProcessOfSeq hB hBb hω).2.comp
        (htseq_lim.comp hr_mono.tendsto_atTop)
    have hces : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1),
        ∫ x in B, Real.exp (-tseq (r k) * x) ∂(pointProcessOfSeq Λ ω))
        atTop (𝓝 ((pointProcessOfSeq Λ ω).real B)) := hbase.cesaro.comp (tendsto_add_atTop_nat 1)
    have hfn_eq (n : ℕ) : ∫ x in B, f n x ∂(pointProcessOfSeq Λ ω) =
        (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1),
          ∫ x in B, Real.exp (-tseq (r k) * x) ∂(pointProcessOfSeq Λ ω) := by
      dsimp only [f]; rw [one_div, integral_const_mul, integral_finsetSum _ fun k _ ↦
        (integral_exp_neg_mul_pointProcessOfSeq (hω_sum k)).1.integrableOn]
    simpa only [hfn_eq] using hces
  exact isNumberRigidAt_of_tendsto_variance_zero
    hB hfin hf_meas hf_nonneg hf_int hf_lim hZ_L2 hZ_var

/-- Bounded-variance and vanishing-covariance Laplace-trace criterion implies standard number
rigidity on all bounded measurable sets of `ℝ`. -/
theorem isNumberRigid_pointProcessOfSeq_of_bounded_var_vanishing_cov
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℕ → Ω → ℝ}
    (h_atTop : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Λ k ω) atTop atTop)
    (h_summable : ∀ t > 0, ∀ᵐ ω ∂P, Summable (fun k ↦ Real.exp (-t * Λ k ω)))
    (h_memLp : ∀ t > 0, MemLp (laplaceTrace Λ t) 2 P)
    (h_bdd_var : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), variance (laplaceTrace Λ t) P ≤ C)
    (h_vanish_cov : ∀ u > 0,
      Tendsto (fun t ↦ cov[laplaceTrace Λ t, laplaceTrace Λ u; P]) (𝓝[>] 0) (𝓝 0)) :
    IsNumberRigid P (pointProcessOfSeq Λ) :=
  (isNumberRigidAbove_pointProcessOfSeq_of_bounded_var_vanishing_cov
    h_atTop h_summable h_memLp h_bdd_var h_vanish_cov).isNumberRigid

/-- `limsup`-formulation of the bounded-variance and vanishing-covariance Laplace-trace criterion:
`Filter.limsup (fun t ↦ (variance (laplaceTrace Λ t) P : EReal)) (𝓝[>] 0) < ⊤` suffices for
number rigidity above. -/
theorem isNumberRigidAbove_pointProcessOfSeq_of_limsup_var_lt_top
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℕ → Ω → ℝ}
    (h_atTop : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Λ k ω) atTop atTop)
    (h_summable : ∀ t > 0, ∀ᵐ ω ∂P, Summable (fun k ↦ Real.exp (-t * Λ k ω)))
    (h_memLp : ∀ t > 0, MemLp (laplaceTrace Λ t) 2 P)
    (h_limsup : Filter.limsup (fun t ↦ (variance (laplaceTrace Λ t) P : EReal)) (𝓝[>] 0) < ⊤)
    (h_vanish_cov : ∀ u > 0,
      Tendsto (fun t ↦ cov[laplaceTrace Λ t, laplaceTrace Λ u; P]) (𝓝[>] 0) (𝓝 0)) :
    IsNumberRigidAbove P (pointProcessOfSeq Λ) := by
  obtain ⟨C, hC⟩ := EReal.exists_between_coe_real h_limsup
  exact isNumberRigidAbove_pointProcessOfSeq_of_bounded_var_vanishing_cov
    h_atTop h_summable h_memLp
    ⟨C, (Filter.eventually_lt_of_limsup_lt hC.1).mono fun _ ht ↦ (EReal.coe_lt_coe_iff.mp ht).le⟩
    h_vanish_cov

/-- **Vanishing-variance semigroup trace criterion for number rigidity.** If
`Var[laplaceTrace Λ t; P] → 0` as `t → 0+`, then both bounded variance and vanishing covariance
hold automatically (by Cauchy–Schwarz), yielding `IsNumberRigidAbove P (pointProcessOfSeq Λ)`. -/
theorem isNumberRigidAbove_pointProcessOfSeq_of_vanishing_var
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℕ → Ω → ℝ}
    (h_atTop : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Λ k ω) atTop atTop)
    (h_summable : ∀ t > 0, ∀ᵐ ω ∂P, Summable (fun k ↦ Real.exp (-t * Λ k ω)))
    (h_memLp : ∀ t > 0, MemLp (laplaceTrace Λ t) 2 P)
    (h_var_zero : Tendsto (fun t ↦ variance (laplaceTrace Λ t) P) (𝓝[>] 0) (𝓝 0)) :
    IsNumberRigidAbove P (pointProcessOfSeq Λ) := by
  have h_bdd_var : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), variance (laplaceTrace Λ t) P ≤ C :=
    ⟨1, (h_var_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le⟩
  refine isNumberRigidAbove_pointProcessOfSeq_of_bounded_var_vanishing_cov
    h_atTop h_summable h_memLp h_bdd_var fun u hu ↦ ?_
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), |cov[laplaceTrace Λ t, laplaceTrace Λ u; P]| ≤
      Real.sqrt (variance (laplaceTrace Λ t) P) * Real.sqrt (variance (laplaceTrace Λ u) P) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht_c : MemLp (fun ω ↦ laplaceTrace Λ t ω - ∫ ω', laplaceTrace Λ t ω' ∂P) 2 P :=
      (h_memLp t ht).sub (memLp_const _)
    have hu_c : MemLp (fun ω ↦ laplaceTrace Λ u ω - ∫ ω', laplaceTrace Λ u ω' ∂P) 2 P :=
      (h_memLp u hu).sub (memLp_const _)
    have hcs := abs_real_inner_le_norm (ht_c.toLp _) (hu_c.toLp _)
    have hinner : inner ℝ (ht_c.toLp _) (hu_c.toLp _) =
        cov[laplaceTrace Λ t, laplaceTrace Λ u; P] := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [ht_c.coeFn_toLp, hu_c.coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_eq (s : ℝ) (hs : 0 < s)
        (hs_c : MemLp (fun ω ↦ laplaceTrace Λ s ω - ∫ ω', laplaceTrace Λ s ω' ∂P) 2 P) :
        ‖hs_c.toLp _‖ = Real.sqrt (variance (laplaceTrace Λ s) P) := by
      have hsq_eq : ‖hs_c.toLp _‖ ^ 2 = variance (laplaceTrace Λ s) P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def,
          variance_eq_integral (h_memLp s hs).aemeasurable]
        refine integral_congr_ae ?_; filter_upwards [hs_c.coeFn_toLp] with ω hω
        rw [hω, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    rwa [hinner, hnorm_eq t ht ht_c, hnorm_eq u hu hu_c] at hcs
  have hrhs : Tendsto (fun t ↦ Real.sqrt (variance (laplaceTrace Λ t) P) *
      Real.sqrt (variance (laplaceTrace Λ u) P)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h_var_zero).mul_const
      (Real.sqrt (variance (laplaceTrace Λ u) P))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrhs (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

end LaplaceTraceCriteria

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma shiftedHalfLattice_rigidAbove :
    IsNumberRigidAbove (volume.restrict (Ico (0 : ℝ) 1))
      (pointProcessOfSeq (fun (k : ℕ) (u : ℝ) ↦ (k : ℝ) + u)) := by
  classical
  let Λ : ℕ → ℝ → ℝ := fun k u ↦ (k : ℝ) + u
  intro B hB ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0)
  have hM_lt_N : M < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  let I : Set ℝ := Ico (N : ℝ) ((N : ℝ) + 1)
  have hI_meas : MeasurableSet I := measurableSet_Ico
  have hI_sub : I ⊆ Bᶜ := fun x hx hxB ↦ (lt_of_lt_of_le hM_lt_N hx.1).not_ge (hM hxB)
  let u_rec : Measure ℝ → ℝ := fun ν ↦ (∫⁻ x in I, ENNReal.ofReal (x - (N : ℝ)) ∂ν).toReal
  have hu_rec_meas : Measurable u_rec := by
    have heq : u_rec = fun ν ↦
        (∫⁻ x, I.indicator (fun y ↦ ENNReal.ofReal (y - (N : ℝ))) x ∂ν).toReal :=
      funext fun ν ↦ congrArg ENNReal.toReal (lintegral_indicator hI_meas _).symm
    rw [heq]
    exact (Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)).indicator
        hI_meas)).ennreal_toReal
  let F : Measure ℝ → ℝ := fun ν ↦
    ∑ k ∈ Finset.range N, B.indicator (fun _ : ℝ ↦ (1 : ℝ)) ((k : ℝ) + u_rec ν)
  refine ⟨F, Finset.measurable_fun_sum _ fun _ _ ↦
    (measurable_const.indicator hB).comp (measurable_const.add hu_rec_meas), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  have hu_eq : u_rec ((pointProcessOfSeq Λ u).restrict Bᶜ) = u := by
    have hres : ((pointProcessOfSeq Λ u).restrict Bᶜ).restrict I =
        Measure.dirac ((N : ℝ) + u) := by
      rw [Measure.restrict_restrict_of_subset hI_sub, pointProcessOfSeq_def,
        Measure.restrict_sum_of_countable]
      ext s hs; rw [Measure.sum_apply _ hs]
      refine (tsum_eq_single N fun k hk ↦ ?_).trans ?_
      · rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hI_meas)]
        have hnotI : (k : ℝ) + u ∉ I := fun hmem ↦ by
          rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
          · have hle : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [hu.2, hmem.1]
          · have hge : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith [hu.1, hmem.2]
        exact indicator_of_notMem (fun h : (k : ℝ) + u ∈ s ∩ I ↦ hnotI h.2) _
      · rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hI_meas),
          Measure.dirac_apply' _ hs]
        have hinI : (N : ℝ) + u ∈ I := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        by_cases hmem : (N : ℝ) + u ∈ s
        · rw [indicator_of_mem (show Λ N u ∈ s ∩ I from ⟨hmem, hinI⟩), indicator_of_mem hmem]
        · rw [indicator_of_notMem (fun h : Λ N u ∈ s ∩ I ↦ hmem h.1), indicator_of_notMem hmem]
    dsimp only [u_rec]
    rw [hres, lintegral_dirac' _ (by fun_prop), add_sub_cancel_left, ENNReal.toReal_ofReal hu.1]
  have hnotmem (k : ℕ) (hk : N ≤ k) : Λ k u ∉ B := fun hmem ↦ by
    have hge : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle := hM hmem; dsimp only [Λ] at hle; linarith [hu.1, hM_lt_N]
  have hcount := count_pointProcessOfSeq_of_eventually_notMem hB hnotmem
  dsimp only [F]
  rw [measureReal_def, hcount, ENNReal.toReal_natCast, hu_eq, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : Λ k u ∈ B <;> simp [Λ, hk]

/-- **Positive `[Nontrivial]` witness for number rigidity above with non-constant count**:
the randomly shifted half-lattice `Λ k u = k + u` with `u ~ Uniform([0, 1))` on `ℝ` is number
rigid above (`IsNumberRigidAbove`), while the count on `[1/2, 1]` is non-degenerate with strictly
positive variance (`1/4`). -/
theorem exists_nontrivial_numberRigidAbove_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Λ : ℕ → Ω → ℝ),
      (∀ k, Measurable (Λ k)) ∧ IsNumberRigidAbove P (pointProcessOfSeq Λ) ∧
        0 < variance (fun ω ↦ (pointProcessOfSeq Λ ω).real (Icc (1 / 2 : ℝ) 1)) P := by
  let P : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let Λ : ℕ → ℝ → ℝ := fun k u ↦ (k : ℝ) + u
  refine ⟨ℝ, inferInstance, inferInstance, P, hP_prob, Λ, fun _ ↦ by dsimp only [Λ]; fun_prop,
    shiftedHalfLattice_rigidAbove, ?_⟩
  let C : Set ℝ := Icc (1 / 2 : ℝ) 1
  let g : ℝ → ℝ := (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hcnt_ae : (fun u : ℝ ↦ (pointProcessOfSeq Λ u).real C) =ᵐ[P] g := by
    have hne0 : ∀ᵐ u ∂P, u ≠ (0 : ℝ) := ae_iff.mpr (by simp [P])
    have hne_half : ∀ᵐ u ∂P, u ≠ (1 / 2 : ℝ) := ae_iff.mpr (by simp [P])
    filter_upwards [ae_restrict_mem measurableSet_Ico, hne0, hne_half] with u hu hu0 hu_half
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hmu : pointProcessOfSeq Λ u C = if (1 / 2 : ℝ) ≤ u then 1 else 0 := by
      rw [pointProcessOfSeq_def, Measure.sum_apply _ measurableSet_Icc,
        tsum_eq_single 0 fun k hk ↦ ?_]
      · rw [Measure.dirac_apply' _ measurableSet_Icc]
        have h0 : Λ 0 u ∈ C ↔ (1 / 2 : ℝ) ≤ u := by
          simp only [Λ, Nat.cast_zero, zero_add, C, mem_Icc]
          exact ⟨And.left, fun h ↦ ⟨h, hu.2.le⟩⟩
        split_ifs with h
        · rw [indicator_of_mem (h0.mpr h), Pi.one_apply]
        · rw [indicator_of_notMem (fun hm ↦ h (h0.mp hm))]
      · rw [Measure.dirac_apply' _ measurableSet_Icc]
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        exact indicator_of_notMem (fun hm ↦ by simp only [Λ, mem_Icc] at hm; linarith) _
    rw [measureReal_def, hmu]; dsimp only [g]; split_ifs with h
    · rw [indicator_of_mem (show u ∈ Ioo (1 / 2 : ℝ) 1 from
        ⟨lt_of_le_of_ne h (Ne.symm hu_half), hu.2⟩), ENNReal.toReal_one]
    · rw [indicator_of_notMem (fun hmem : u ∈ Ioo (1 / 2 : ℝ) 1 ↦ h hmem.1.le),
        ENNReal.toReal_zero]
  have hg_L2 : MemLp g 2 P := memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun u ↦ by
    by_cases hu : u ∈ Ioo (1 / 2 : ℝ) 1
    · rw [Set.mem_Icc, indicator_of_mem hu]; norm_num
    · rw [Set.mem_Icc, indicator_of_notMem hu]; norm_num)
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable 2
  have hg_int : ∫ u, g u ∂P = 1 / 2 := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left (by norm_num))),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hsq_eq : (fun u : ℝ ↦ (g u) ^ 2) = g := by
    ext u; by_cases hu : u ∈ Ioo (1 / 2 : ℝ) 1
    · rw [show g u = 1 from indicator_of_mem hu _, one_pow]
    · rw [show g u = 0 from indicator_of_notMem hu _]; norm_num
  rw [variance_congr hcnt_ae, variance_eq_sub hg_L2]
  simp only [Pi.pow_apply]; rw [hsq_eq, hg_int]; norm_num

/-- For any Poisson random measure `N` on `ℝ` with intensity `volume` under `P`, `N` is not number
rigid at `[0, 1]`. -/
theorem not_isNumberRigidAt_poisson_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure ℝ} (hN : IsPoissonRandomMeasure P N volume) :
    ¬ IsNumberRigidAt P N (Icc (0 : ℝ) 1) := by
  let _ := hN.isProbabilityMeasure
  rintro ⟨F, hF, hae⟩
  let B : Set ℝ := Icc (0 : ℝ) 1
  have hB : MeasurableSet B := measurableSet_Icc
  have hvolB : volume B < ∞ := by simp [B]
  have hind : IndepFun (fun ω ↦ (N ω).real B) (fun ω ↦ F ((N ω).restrict Bᶜ)) P := by
    refine ((hN.indepFun_restrict hB hB.compl disjoint_compl_right).comp
      ((Measure.measurable_coe hB).ennreal_toReal) hF).congr
      (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp [Measure.real, Measure.restrict_apply_self]
  have hind_self := hind.congr EventuallyEq.rfl (EventuallyEq.symm hae)
  have hlaw := hN.hasLaw_natFloor hB hvolB
  have hlaw' : HasLaw (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ))
      (poissonMeasure 1 |>.map Nat.cast) P := by
    rw [show (volume B).toNNReal = 1 by simp [B]] at hlaw
    exact (hasLaw_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp
      hlaw
  have hreal_ae : (fun ω ↦ (N ω).real B) =ᵐ[P] fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ) := by
    filter_upwards [hN.ae_natCast_natFloor_eq hB hvolB] with ω hω
    rw [measureReal_def, ← hω, ENNReal.toReal_natCast, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hL2 : MemLp (fun ω ↦ (N ω).real B) 2 P := by
    have hm : MemLp (id : ℝ → ℝ) 2 (Measure.map (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ)) P) := by
      rw [hlaw'.map_eq]; exact memLp_id_map_cast_poissonMeasure 1 2
    exact (hm.comp_of_map hlaw'.aemeasurable).ae_eq hreal_ae.symm
  have hvar0 : variance (fun ω ↦ (N ω).real B) P = 0 := by
    rw [← covariance_self hL2.aemeasurable, hind_self.covariance_eq_zero hL2 hL2]
  have hvar1 : variance (fun ω ↦ (N ω).real B) P = 1 := by
    rw [variance_congr hreal_ae]; simpa using variance_of_hasLaw_map_cast_poissonMeasure hlaw'
  linarith

/-- **Negative `[Nontrivial]` separation witness**: the canonical unit-intensity Poisson random
measure `id` on `Measure ℝ` under `volume.poissonLaw` is not number rigid. -/
theorem exists_nontrivial_nonRigid_poisson_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (N : Ω → Measure ℝ),
      Measurable N ∧ IsPoissonRandomMeasure P N volume ∧ ¬ IsNumberRigid P N := by
  have hN : IsPoissonRandomMeasure (volume : Measure ℝ).poissonLaw id volume :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
      Measure.laplaceFunctional_poissonLaw volume hf
  have hnt : Nontrivial (Measure ℝ) := ⟨⟨0, Measure.dirac 0, fun h ↦ by
    have := congrArg (fun μ : Measure ℝ ↦ μ univ) h; simp at this⟩⟩
  exact ⟨Measure ℝ, hnt, inferInstance, (volume : Measure ℝ).poissonLaw,
    hN.isProbabilityMeasure, id, measurable_id, hN, fun hrig ↦
      not_isNumberRigidAt_poisson_Icc hN
        (hrig (Icc 0 1) measurableSet_Icc (Metric.isBounded_Icc 0 1))⟩

end Witnesses

end ProbabilityTheory
