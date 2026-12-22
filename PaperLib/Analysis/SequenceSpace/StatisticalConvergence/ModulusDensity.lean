module

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Ideal

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Modulus Functions, Modulus Density, and Density Ideals

This module develops the order-ideal formulation of classical one-dimensional statistical
convergence (`PaperLib.Order.Ideal.fin`, `PaperLib.Order.Ideal.statisticalIdeal`), the theory of
Nakano–Ruckle–Maddox modulus functions and unbounded modulus functions
(`PaperLib.Filter.IsModulusFunction`, `PaperLib.Filter.IsUnboundedModulus`) on `ℝ≥0` together
with canonical examples and piecewise-linear interpolation of discrete subadditive sequences
(`PaperLib.Filter.natLinearModulus`), and the Aizpuru–Listán-García–Rambla-Barreno modulus
densities (`PaperLib.Filter.HasModulusDensity`) and modulus ideals
(`PaperLib.Order.Ideal.modulusIdeal`) interpolating between the Fréchet ideal and the statistical
ideal, all under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Ideal.fin`, `PaperLib.Order.Ideal.statisticalIdeal`: the Fréchet ideal of
  finite sets and the statistical ideal of asymptotic natural-density-zero sets on `ℕ`.
* `PaperLib.Filter.IsModulusFunction`, `PaperLib.Filter.IsUnboundedModulus`: Nakano–Ruckle–Maddox
  modulus functions and unbounded modulus functions on `ℝ≥0`.
* `PaperLib.Filter.boundedFracModulus`, `PaperLib.Filter.rpowModulus`,
  `PaperLib.Filter.logOneAddModulus`, `PaperLib.Filter.natLinearModulus`: canonical bounded and
  unbounded concrete moduli and piecewise-linear interpolation of discrete subadditive sequences.
* `PaperLib.Filter.HasModulusDensity`, `PaperLib.Order.Ideal.modulusIdeal`:
  Aizpuru–Listán-García–Rambla-Barreno $f$-density and the modulus density ideal $\mathcal{I}_f$.

## Main results

* `PaperLib.Order.Ideal.instIsProperFin`,
  `PaperLib.Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc`,
  `PaperLib.Order.Ideal.instIsProperStatisticalIdeal`,
  `PaperLib.Order.Ideal.fin_le_statisticalIdeal`,
  `PaperLib.Order.Ideal.fin_lt_statisticalIdeal`,
  `PaperLib.Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal`: properness, strict
  Fréchet inclusion, and ideal characterization of one-dimensional statistical convergence.
* `PaperLib.Filter.IsModulusFunction.nsmul_le`,
  `PaperLib.Filter.IsModulusFunction.natCast_mul_le`,
  `PaperLib.Filter.IsModulusFunction.two_mul_le`,
  `PaperLib.Filter.IsModulusFunction.div_two_mul_bounds`,
  `PaperLib.Filter.IsModulusFunction.abs_coe_sub_le`,
  `PaperLib.Filter.IsModulusFunction.uniformContinuous`,
  `PaperLib.Filter.IsModulusFunction.continuous`,
  `PaperLib.Filter.isUnboundedModulus_iff_five`,
  `PaperLib.Filter.IsUnboundedModulus.tendsto_atTop`: integer sublinearity, doubling ratio bounds,
  global uniform continuity, and divergence of unbounded modulus functions.
* `PaperLib.Filter.isUnboundedModulus_id`,
  `PaperLib.Filter.isModulusFunction_boundedFracModulus`,
  `PaperLib.Filter.not_isUnboundedModulus_boundedFracModulus`,
  `PaperLib.Filter.isUnboundedModulus_rpowModulus`,
  `PaperLib.Filter.isUnboundedModulus_logOneAddModulus`,
  `PaperLib.Filter.continuous_natLinearModulus`, `PaperLib.Filter.monotone_natLinearModulus`,
  `PaperLib.Filter.natLinearModulus_add_le`,
  `PaperLib.Filter.isUnboundedModulus_natLinearModulus`: properties of standard concrete moduli
  and the piecewise-linear extension theorem.
* `PaperLib.Filter.hasModulusDensity_iff_tendsto_prefixCard`,
  `PaperLib.Filter.hasModulusDensity_zero_of_finite`,
  `PaperLib.Filter.hasModulusDensity_id_iff`,
  `PaperLib.Filter.HasModulusDensity.hasAsymptoticDensity_zero`,
  `PaperLib.Filter.hasModulusDensity_singleton_boundedFracModulus`,
  `PaperLib.Filter.not_hasModulusDensity_singleton_boundedFracModulus_zero`,
  `PaperLib.Order.Ideal.instIsProperModulusIdeal`,
  `PaperLib.Order.Ideal.fin_le_modulusIdeal`,
  `PaperLib.Order.Ideal.modulusIdeal_le_statisticalIdeal`,
  `PaperLib.Order.Ideal.modulusIdeal_id`: convention equivalence, sharpness of unboundedness on
  finite sets, inclusion in natural density zero, and the modulus ideal hierarchy.

## References

* H. Nakano, *Concave modulars*, J. Math. Soc. Japan **5** (1953).
* W. H. Ruckle, *FK spaces in which the sequence of coordinate vectors is bounded*, Canad. J. Math.
  **25** (1973).
* I. J. Maddox, *Sequence spaces defined by a modulus*, Math. Proc. Cambridge Philos. Soc. **100**
  (1986), no. 1, 161–166, `doi:10.1017/s0305004100065968`.
* J. Connor, *On strong matrix summability with respect to a modulus and statistical convergence*,
  Canad. Math. Bull. **32** (1989), no. 2, 194–198, `doi:10.4153/cmb-1989-029-3`.
* A. Aizpuru, M. C. Listán-García, and F. Rambla-Barreno, *Density by moduli and statistical
  convergence*, Quaest. Math. **37** (2014), no. 4, 525–530, `doi:10.2989/16073606.2014.981683`.
* E. Savas and P. Das, *A generalized statistical convergence via ideals*, Appl. Math. Lett. **24**
  (2011), no. 6, 826–830, `doi:10.1016/j.aml.2010.12.022`.
* Dmytro Seliutin, *On relation between statistical ideal and ideal generated by a modulus
  function*, arXiv:2110.02292 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal Topology

namespace PaperLib.Order.Ideal

open _root_.Order.Ideal _root_.ProbabilityTheory

/-! ### Finite-set ideal and statistical ideal -/

section FiniteAndStatisticalIdeals

/-- The Fréchet ideal `fin Ω` of finite subsets of `Ω`, viewed as an `Order.Ideal (Set Ω)`. -/
@[expose] def fin (Ω : Type*) : _root_.Order.Ideal (Set Ω) where
  carrier := {A : Set Ω | A.Finite}
  lower' {_ _} hsub hB := hB.subset hsub
  nonempty' := ⟨∅, Set.finite_empty⟩
  directed' A hA B hB := ⟨A ∪ B, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Underlying carrier characterization of `PaperLib.Order.Ideal.fin`. -/
lemma fin_def (Ω : Type*) : (fin Ω : Set (Set Ω)) = {A : Set Ω | A.Finite} := rfl

/-- Membership characterization for `PaperLib.Order.Ideal.fin`. -/
@[simp, grind =]
lemma mem_fin_iff {Ω : Type*} {A : Set Ω} : A ∈ fin Ω ↔ A.Finite := Iff.rfl

/-- On any infinite type `Ω`, the Fréchet ideal `PaperLib.Order.Ideal.fin Ω` is proper
(`Set.univ ∉ fin Ω`). -/
instance instIsProperFin {Ω : Type*} [Infinite Ω] : (fin Ω).IsProper :=
  isProper_iff_top_notMem.mpr fun htop ↦ Set.infinite_univ (mem_fin_iff.mp htop)

/-- The family of subsets of `ℕ` with asymptotic natural density `0` is an order ideal. -/
theorem isIdeal_setOf_hasAsymptoticDensity_zero :
    _root_.Order.IsIdeal {A : Set ℕ | HasAsymptoticDensity A 0} where
  IsLowerSet {_ _} hsub hB := PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero hsub hB
  Nonempty := ⟨∅, hasAsymptoticDensity_empty⟩
  Directed A hA B hB :=
    ⟨A ∪ B, PaperLib.ProbabilityTheory.HasAsymptoticDensity.union_zero hA hB,
      Set.subset_union_left, Set.subset_union_right⟩

/-- The statistical ideal `statisticalIdeal` on `ℕ`, consisting of all subsets `A ⊆ ℕ` of
asymptotic natural density `0`. -/
@[expose] noncomputable def statisticalIdeal : _root_.Order.Ideal (Set ℕ) :=
  isIdeal_setOf_hasAsymptoticDensity_zero.toIdeal

/-- Underlying carrier characterization of `PaperLib.Order.Ideal.statisticalIdeal`. -/
lemma statisticalIdeal_def :
    (statisticalIdeal : Set (Set ℕ)) =
      {A : Set ℕ | HasAsymptoticDensity A 0} := rfl

/-- Membership characterization for `PaperLib.Order.Ideal.statisticalIdeal`. -/
@[simp, grind =]
lemma mem_statisticalIdeal_iff {A : Set ℕ} :
    A ∈ statisticalIdeal ↔ HasAsymptoticDensity A 0 := Iff.rfl

/-- Positive-interval limit characterization of membership in
`PaperLib.Order.Ideal.statisticalIdeal`. -/
theorem mem_statisticalIdeal_iff_tendsto_prefixCardIcc {A : Set ℕ} :
    A ∈ statisticalIdeal ↔
      _root_.Filter.Tendsto (fun n : ℕ ↦ (Dynamics.prefixCardIcc A n : ℝ) / (n : ℝ))
        _root_.Filter.atTop (𝓝 0) := by
  rw [mem_statisticalIdeal_iff,
    PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]

/-- The statistical ideal `PaperLib.Order.Ideal.statisticalIdeal` on `ℕ` is proper. -/
instance instIsProperStatisticalIdeal : statisticalIdeal.IsProper :=
  isProper_iff_top_notMem.mpr fun htop ↦
    zero_ne_one ((mem_statisticalIdeal_iff.mp htop).unique hasAsymptoticDensity_univ)

/-- Every finite subset of `ℕ` belongs to `PaperLib.Order.Ideal.statisticalIdeal`. -/
theorem fin_le_statisticalIdeal : fin ℕ ≤ statisticalIdeal :=
  fun _ hA ↦ (mem_fin_iff.mp hA).hasAsymptoticDensity_zero

/-- The Fréchet ideal `fin ℕ` is strictly contained in `PaperLib.Order.Ideal.statisticalIdeal`,
witnessed by the infinite density-zero set of positive squares. -/
theorem fin_lt_statisticalIdeal : fin ℕ < statisticalIdeal := by
  refine lt_of_le_of_ne fin_le_statisticalIdeal fun heq ↦ ?_
  let S : Set ℕ := {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ k = m ^ 2}
  have hmem : S ∈ statisticalIdeal := PaperLib.ProbabilityTheory.hasAsymptoticDensity_posSq
  have hfin : S.Finite := mem_fin_iff.mp (heq ▸ hmem)
  have hinj : Function.Injective (fun m : ℕ ↦ (m + 1) ^ 2) := fun m n hmn ↦ by
    have hpow : m + 1 = n + 1 := Nat.pow_left_injective (by decide : 2 ≠ 0) hmn
    omega
  have hsub : Set.range (fun m : ℕ ↦ (m + 1) ^ 2) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m + 1, Nat.succ_pos m, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hsub hfin

end FiniteAndStatisticalIdeals

end PaperLib.Order.Ideal

namespace PaperLib.Filter

open _root_.Filter _root_.ProbabilityTheory

/-- Ideal characterization of one-dimensional statistical convergence: `x` statistically converges
to `a` if and only if `{k : ℕ | ε ≤ dist (x k) a}` belongs to
`PaperLib.Order.Ideal.statisticalIdeal` for every `ε > 0`. -/
theorem isStatisticallyConvergentTo_iff_mem_statisticalIdeal {X : Type*}
    [PseudoMetricSpace X] {x : ℕ → X} {a : X} :
    IsStatisticallyConvergentTo x a ↔
      ∀ ε > 0, {k : ℕ | ε ≤ dist (x k) a} ∈ PaperLib.Order.Ideal.statisticalIdeal := by
  simp only [isStatisticallyConvergentTo_iff_compl_zero,
    PaperLib.Order.Ideal.mem_statisticalIdeal_iff]

/-! ### Modulus functions and unbounded modulus functions -/

section ModulusFunctions

/-- A map `f : ℝ≥0 → ℝ≥0` is a *modulus function* (Nakano 1953; Ruckle 1973; Maddox 1986) if it
vanishes only at `0`, is subadditive, is monotone, and is continuous at `0`. -/
@[expose] def IsModulusFunction (f : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ x : ℝ≥0, f x = 0 ↔ x = 0) ∧ (∀ x y : ℝ≥0, f (x + y) ≤ f x + f y) ∧
    Monotone f ∧ ContinuousAt f 0

/-- Definitional unfolding of `PaperLib.Filter.IsModulusFunction`. -/
lemma isModulusFunction_def (f : ℝ≥0 → ℝ≥0) :
    IsModulusFunction f =
      ((∀ x : ℝ≥0, f x = 0 ↔ x = 0) ∧ (∀ x y : ℝ≥0, f (x + y) ≤ f x + f y) ∧
        Monotone f ∧ ContinuousAt f 0) := rfl

/-- Characterization of `PaperLib.Filter.IsModulusFunction`. -/
@[grind =]
lemma isModulusFunction_iff {f : ℝ≥0 → ℝ≥0} :
    IsModulusFunction f ↔
      (∀ x : ℝ≥0, f x = 0 ↔ x = 0) ∧ (∀ x y : ℝ≥0, f (x + y) ≤ f x + f y) ∧
        Monotone f ∧ ContinuousAt f 0 := Iff.rfl

/-- A modulus function vanishes at `x` if and only if `x = 0`. -/
theorem IsModulusFunction.eq_zero_iff {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {x : ℝ≥0} :
    f x = 0 ↔ x = 0 := hf.1 x

/-- Every modulus function maps `0` to `0`. -/
theorem IsModulusFunction.map_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) : f 0 = 0 :=
  hf.eq_zero_iff.mpr rfl

/-- A modulus function is nonzero at `x` if and only if `x ≠ 0`. -/
theorem IsModulusFunction.ne_zero_iff {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {x : ℝ≥0} :
    f x ≠ 0 ↔ x ≠ 0 := hf.eq_zero_iff.not

/-- A modulus function is strictly positive at `x` if and only if `0 < x`. -/
theorem IsModulusFunction.pos_iff {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {x : ℝ≥0} :
    0 < f x ↔ 0 < x := pos_iff_ne_zero.trans (hf.ne_zero_iff.trans pos_iff_ne_zero.symm)

/-- Real-coerced positivity characterization for a modulus function: `0 < (f x : ℝ) ↔ 0 < x`. -/
theorem IsModulusFunction.coe_pos_iff {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {x : ℝ≥0} :
    0 < (f x : ℝ) ↔ 0 < x := NNReal.coe_pos.trans hf.pos_iff

/-- Subadditivity of a modulus function: `f (x + y) ≤ f x + f y`. -/
theorem IsModulusFunction.add_le {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) (x y : ℝ≥0) :
    f (x + y) ≤ f x + f y := hf.2.1 x y

/-- Monotonicity of a modulus function. -/
theorem IsModulusFunction.mono {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) : Monotone f :=
  hf.2.2.1

/-- Continuity of a modulus function at `0 : ℝ≥0`. -/
theorem IsModulusFunction.continuousAt_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    ContinuousAt f 0 := hf.2.2.2

/-- Right-continuity of a modulus function at `0` viewed on `ℝ`. -/
theorem IsModulusFunction.tendsto_nhdsWithin_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    Tendsto (fun x : ℝ ↦ (f x.toNNReal : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
  have hcoe : Tendsto (fun y : ℝ≥0 ↦ (f y : ℝ)) (𝓝 0) (𝓝 0) :=
    NNReal.tendsto_coe.mpr (hf.map_zero ▸ hf.continuousAt_zero.tendsto)
  have hreal : Tendsto (fun x : ℝ ↦ (f x.toNNReal : ℝ)) (𝓝 0) (𝓝 0) := by
    have h0 : Real.toNNReal 0 = 0 := Real.toNNReal_zero
    exact hcoe.comp (h0 ▸ continuous_real_toNNReal.continuousAt.tendsto)
  exact hreal.mono_left nhdsWithin_le_nhds

/-- Integer scalar sublinearity of a modulus function: `f (m • x) ≤ m • f x`. -/
theorem IsModulusFunction.nsmul_le {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) (m : ℕ)
    (x : ℝ≥0) : f (m • x) ≤ m • f x := by
  induction m with
  | zero => simp [hf.map_zero]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (hf.add_le (m • x) x).trans (add_le_add ih le_rfl)

/-- Natural-multiple sublinearity of a modulus function: `f (m * x) ≤ m * f x`. -/
theorem IsModulusFunction.natCast_mul_le {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) (m : ℕ)
    (x : ℝ≥0) : f ((m : ℝ≥0) * x) ≤ (m : ℝ≥0) * f x := by
  simpa only [nsmul_eq_mul] using hf.nsmul_le m x

/-- Doubling subadditivity bound for a modulus function: `f (2 * x) ≤ 2 * f x`. -/
theorem IsModulusFunction.two_mul_le {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) (x : ℝ≥0) :
    f (2 * x) ≤ 2 * f x := by
  simpa using hf.natCast_mul_le 2 x

/-- Doubling ratio bounds for a modulus function at any nonzero `x : ℝ≥0`:
`1 / 2 ≤ f x / f (2 * x) ≤ 1`. -/
theorem IsModulusFunction.div_two_mul_bounds {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f)
    {x : ℝ≥0} (hx : x ≠ 0) :
    1 / 2 ≤ (f x : ℝ) / (f (2 * x) : ℝ) ∧ (f x : ℝ) / (f (2 * x) : ℝ) ≤ 1 := by
  have hx_pos : 0 < x := pos_iff_ne_zero.mpr hx
  have h2x_pos : 0 < (f (2 * x) : ℝ) := hf.coe_pos_iff.mpr (mul_pos two_pos hx_pos)
  have hle_two : (f (2 * x) : ℝ) ≤ 2 * (f x : ℝ) := by exact_mod_cast hf.two_mul_le x
  have hmono : (f x : ℝ) ≤ (f (2 * x) : ℝ) :=
    NNReal.coe_le_coe.mpr (hf.mono (by simp [two_mul]))
  refine ⟨?_, (div_le_one h2x_pos).mpr hmono⟩
  rw [div_le_div_iff₀ two_pos h2x_pos]
  linarith

/-- Modulus difference inequality: `|f x - f y| ≤ f |x - y|` for all `x, y : ℝ≥0`. -/
theorem IsModulusFunction.abs_coe_sub_le {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f)
    (x y : ℝ≥0) : |(f x : ℝ) - (f y : ℝ)| ≤ (f (Real.toNNReal |(x : ℝ) - (y : ℝ)|) : ℝ) := by
  wlog hyx : y ≤ x generalizing x y
  · simpa only [abs_sub_comm] using this y x (le_of_not_ge hyx)
  have hfx : (f x : ℝ) ≤ (f y : ℝ) + (f (x - y) : ℝ) := by
    have h := hf.add_le y (x - y); rw [add_tsub_cancel_of_le hyx] at h; exact_mod_cast h
  have hfy : (f y : ℝ) ≤ (f x : ℝ) := NNReal.coe_le_coe.mpr (hf.mono hyx)
  have habs_x : Real.toNNReal |(x : ℝ) - (y : ℝ)| = x - y := by
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hyx)), ← NNReal.coe_sub hyx,
      Real.toNNReal_coe]
  rw [abs_of_nonneg (sub_nonneg.mpr hfy), habs_x]
  linarith

/-- Every modulus function is globally uniformly continuous on `ℝ≥0`. -/
theorem IsModulusFunction.uniformContinuous {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h0⟩ := Metric.continuousAt_iff.mp hf.continuousAt_zero ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  rw [NNReal.dist_eq] at hxy ⊢
  let z : ℝ≥0 := Real.toNNReal |(x : ℝ) - (y : ℝ)|
  have hz_coe : (z : ℝ) = |(x : ℝ) - (y : ℝ)| := Real.coe_toNNReal _ (abs_nonneg _)
  have hz_dist : dist z 0 < δ := by
    simpa [NNReal.dist_eq, hz_coe] using hxy
  have hfz : dist (f z) (f 0) < ε := h0 hz_dist
  rw [hf.map_zero, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (f z).coe_nonneg]
    at hfz
  exact (hf.abs_coe_sub_le x y).trans_lt hfz

/-- Every modulus function is continuous on `ℝ≥0`. -/
theorem IsModulusFunction.continuous {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    Continuous f :=
  hf.uniformContinuous.continuous

/-- A map `f : ℝ≥0 → ℝ≥0` is an *unbounded modulus function* if it is a modulus function and
`f n → ∞` as `n → ∞` in `ℕ`. -/
@[expose] def IsUnboundedModulus (f : ℝ≥0 → ℝ≥0) : Prop :=
  IsModulusFunction f ∧ Tendsto (fun n : ℕ ↦ (f n : ℝ)) atTop atTop

/-- Definitional unfolding of `PaperLib.Filter.IsUnboundedModulus`. -/
lemma isUnboundedModulus_def (f : ℝ≥0 → ℝ≥0) :
    IsUnboundedModulus f =
      (IsModulusFunction f ∧ Tendsto (fun n : ℕ ↦ (f n : ℝ)) atTop atTop) := rfl

/-- Characterization of `PaperLib.Filter.IsUnboundedModulus`. -/
@[grind =]
lemma isUnboundedModulus_iff {f : ℝ≥0 → ℝ≥0} :
    IsUnboundedModulus f ↔
      IsModulusFunction f ∧ Tendsto (fun n : ℕ ↦ (f n : ℝ)) atTop atTop := Iff.rfl

/-- Flat five-condition characterization of `PaperLib.Filter.IsUnboundedModulus`. -/
theorem isUnboundedModulus_iff_five {f : ℝ≥0 → ℝ≥0} :
    IsUnboundedModulus f ↔
      (∀ x : ℝ≥0, f x = 0 ↔ x = 0) ∧ (∀ x y : ℝ≥0, f (x + y) ≤ f x + f y) ∧
        Monotone f ∧ ContinuousAt f 0 ∧ Tendsto (fun n : ℕ ↦ (f n : ℝ)) atTop atTop := by
  rw [isUnboundedModulus_iff, isModulusFunction_iff]; tauto

/-- Every unbounded modulus function is a modulus function. -/
theorem IsUnboundedModulus.isModulusFunction {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f) :
    IsModulusFunction f := hf.1

/-- An unbounded modulus function diverges to `+∞` along natural numbers. -/
theorem IsUnboundedModulus.tendsto_natCast_atTop {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ)) atTop atTop := hf.2

/-- An unbounded modulus function diverges to `atTop` over all real-nonnegative arguments
`x : ℝ≥0`. -/
theorem IsUnboundedModulus.tendsto_atTop {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hf.tendsto_natCast_atTop) (b : ℝ)
  refine ⟨(N : ℝ≥0), fun x hx ↦ ?_⟩
  have hbN : b ≤ f N := NNReal.coe_le_coe.mp (hN N le_rfl)
  exact hbN.trans (hf.isModulusFunction.mono hx)

/-- Real-coerced divergence of an unbounded modulus function as `x → ∞` in `ℝ≥0`. -/
theorem IsUnboundedModulus.tendsto_coe_atTop {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f) :
    Tendsto (fun x : ℝ≥0 ↦ (f x : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr hf.tendsto_atTop

/-- Equivalence between sequential unboundedness along `ℕ` and continuous unboundedness along
`ℝ≥0` for modulus functions. -/
theorem isUnboundedModulus_iff_tendsto_atTop {f : ℝ≥0 → ℝ≥0} :
    IsUnboundedModulus f ↔ IsModulusFunction f ∧ Tendsto f atTop atTop :=
  ⟨fun hf ↦ ⟨hf.isModulusFunction, hf.tendsto_atTop⟩, fun ⟨hf, htop⟩ ↦
    ⟨hf, (NNReal.tendsto_coe_atTop.mpr htop).comp tendsto_natCast_atTop_atTop⟩⟩

end ModulusFunctions

/-! ### Standard concrete moduli and discrete piecewise-linear interpolation -/

section ConcreteModuli

/-- The identity map `id : ℝ≥0 → ℝ≥0` is a modulus function. -/
theorem isModulusFunction_id : IsModulusFunction id :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ le_rfl, monotone_id, continuousAt_id⟩

/-- The identity map `id : ℝ≥0 → ℝ≥0` is an unbounded modulus function. -/
theorem isUnboundedModulus_id : IsUnboundedModulus id :=
  ⟨isModulusFunction_id, tendsto_natCast_atTop_atTop⟩

/-- The canonical bounded modulus function `x ↦ x / (1 + x)` on `ℝ≥0`. -/
@[expose] noncomputable def boundedFracModulus (x : ℝ≥0) : ℝ≥0 :=
  x / (1 + x)

/-- Definitional unfolding of `PaperLib.Filter.boundedFracModulus`. -/
lemma boundedFracModulus_def (x : ℝ≥0) : boundedFracModulus x = x / (1 + x) := rfl

/-- Evaluation of `PaperLib.Filter.boundedFracModulus`. -/
@[grind =]
lemma boundedFracModulus_apply (x : ℝ≥0) : boundedFracModulus x = x / (1 + x) := rfl

/-- `PaperLib.Filter.boundedFracModulus x` is strictly bounded above by `1` for every
`x : ℝ≥0`. -/
theorem boundedFracModulus_lt_one (x : ℝ≥0) : boundedFracModulus x < 1 := by
  rw [boundedFracModulus_apply, div_lt_one (by positivity)]; exact lt_one_add x

/-- `PaperLib.Filter.boundedFracModulus` (`x ↦ x / (1 + x)`) is a modulus function. -/
theorem isModulusFunction_boundedFracModulus : IsModulusFunction boundedFracModulus := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · rw [boundedFracModulus_apply, div_eq_zero_iff]
    have hpos : (1 : ℝ≥0) + x ≠ 0 := by positivity
    tauto
  · rw [← NNReal.coe_le_coe]
    simp only [boundedFracModulus_apply, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
    have hx1 : (0 : ℝ) < 1 + (x : ℝ) := by positivity
    have hy1 : (0 : ℝ) < 1 + (y : ℝ) := by positivity
    have hxy1 : (0 : ℝ) < 1 + ((x : ℝ) + (y : ℝ)) := by positivity
    rw [div_add_div _ _ hx1.ne' hy1.ne', div_le_div_iff₀ hxy1 (mul_pos hx1 hy1)]
    have hdiff :
        ((x : ℝ) * (1 + (y : ℝ)) + (1 + (x : ℝ)) * (y : ℝ)) * (1 + ((x : ℝ) + (y : ℝ))) -
          ((x : ℝ) + (y : ℝ)) * ((1 + (x : ℝ)) * (1 + (y : ℝ))) =
        (x : ℝ) * (y : ℝ) * (2 + (x : ℝ) + (y : ℝ)) := by ring
    linarith [show 0 ≤ (x : ℝ) * (y : ℝ) * (2 + (x : ℝ) + (y : ℝ)) by positivity]
  · rw [← NNReal.coe_le_coe] at hxy ⊢
    simp only [boundedFracModulus_apply, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [ContinuousAt, boundedFracModulus_apply, zero_div, ← NNReal.tendsto_coe]
    have hcont : ContinuousAt (fun x : ℝ≥0 ↦ (x : ℝ) / (1 + (x : ℝ))) 0 :=
      NNReal.continuous_coe.continuousAt.div
        (continuousAt_const.add NNReal.continuous_coe.continuousAt) (by norm_num)
    simpa [boundedFracModulus_apply] using hcont.tendsto

/-- `PaperLib.Filter.boundedFracModulus` (`x ↦ x / (1 + x)`) is bounded and therefore not an
unbounded modulus function. -/
theorem not_isUnboundedModulus_boundedFracModulus :
    ¬ IsUnboundedModulus boundedFracModulus := fun hf ↦ by
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hf.tendsto_natCast_atTop) 1
  exact not_lt_of_ge (hn n le_rfl) (by exact_mod_cast boundedFracModulus_lt_one n)

/-- The real-power map `x ↦ x ^ p` on `ℝ≥0`. -/
@[expose] noncomputable def rpowModulus (p : ℝ) (x : ℝ≥0) : ℝ≥0 := x ^ p

/-- Definitional unfolding of `PaperLib.Filter.rpowModulus`. -/
lemma rpowModulus_def (p : ℝ) (x : ℝ≥0) : rpowModulus p x = x ^ p := rfl

/-- Evaluation of `PaperLib.Filter.rpowModulus`. -/
@[grind =]
lemma rpowModulus_apply (p : ℝ) (x : ℝ≥0) : rpowModulus p x = x ^ p := rfl

private lemma self_le_rpow_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {t : ℝ≥0}
    (ht : t ≤ 1) : t ≤ t ^ p := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [NNReal.zero_rpow hp0.ne']
  · simpa only [NNReal.rpow_one] using
      NNReal.rpow_le_rpow_of_exponent_ge (pos_iff_ne_zero.mpr ht0) ht hp1

/-- For every `p ∈ (0, 1]`, `PaperLib.Filter.rpowModulus p` (`x ↦ x ^ p`) is a modulus
function. -/
theorem isModulusFunction_rpowModulus {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    IsModulusFunction (rpowModulus p) := by
  rcases hp with ⟨hp0, hp1⟩
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ NNReal.rpow_le_rpow hxy hp0.le, ?_⟩
  · simp [rpowModulus_apply, NNReal.rpow_eq_zero_iff, hp0.ne']
  · simp only [rpowModulus_apply]
    rcases eq_or_ne (x + y) 0 with hxy0 | hxy_ne
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hxy0
      simp [NNReal.zero_rpow hp0.ne']
    · set s : ℝ≥0 := x + y
      have hs_pos : 0 < s := pos_iff_ne_zero.mpr hxy_ne
      have hsp_pos : 0 < s ^ p := NNReal.rpow_pos hs_pos
      have hxs : x / s ≤ 1 := (div_le_one hs_pos).mpr le_self_add
      have hys : y / s ≤ 1 := (div_le_one hs_pos).mpr le_add_self
      have hsum : (1 : ℝ≥0) ≤ (x ^ p + y ^ p) / s ^ p := by
        calc (1 : ℝ≥0) = s / s := (div_self hxy_ne).symm
          _ = x / s + y / s := add_div x y s
          _ ≤ (x / s) ^ p + (y / s) ^ p :=
            add_le_add (self_le_rpow_of_le_one hp0 hp1 hxs) (self_le_rpow_of_le_one hp0 hp1 hys)
          _ = x ^ p / s ^ p + y ^ p / s ^ p := by
            rw [NNReal.div_rpow, NNReal.div_rpow]
          _ = (x ^ p + y ^ p) / s ^ p := (add_div _ _ _).symm
      simpa only [one_mul] using (le_div_iff₀ hsp_pos).mp hsum
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun {x} hx ↦ ?_⟩
    rw [rpowModulus_apply, rpowModulus_apply, NNReal.zero_rpow hp0.ne', NNReal.dist_eq,
      NNReal.coe_zero, sub_zero, abs_of_nonneg (x ^ p).coe_nonneg, NNReal.coe_rpow]
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg x.coe_nonneg] at hx
    calc (x : ℝ) ^ p
        < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow x.coe_nonneg hx hp0
      _ = ε ^ (1 / p * p) := (Real.rpow_mul hε.le (1 / p) p).symm
      _ = ε := by rw [one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- For every `p ∈ (0, 1]`, `PaperLib.Filter.rpowModulus p` (`x ↦ x ^ p`) is an unbounded modulus
function. -/
theorem isUnboundedModulus_rpowModulus {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    IsUnboundedModulus (rpowModulus p) := by
  refine ⟨isModulusFunction_rpowModulus hp, ?_⟩
  have hfun : (fun n : ℕ ↦ (rpowModulus p n : ℝ)) = fun n : ℕ ↦ (n : ℝ) ^ p := by
    ext n; simp [rpowModulus_apply]
  rw [hfun]; exact (tendsto_rpow_atTop hp.1).comp tendsto_natCast_atTop_atTop

/-- The logarithmic modulus function `x ↦ log (1 + x)` on `ℝ≥0`. -/
@[expose] noncomputable def logOneAddModulus (x : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.log (1 + (x : ℝ)))

/-- Definitional unfolding of `PaperLib.Filter.logOneAddModulus`. -/
lemma logOneAddModulus_def (x : ℝ≥0) :
    logOneAddModulus x = Real.toNNReal (Real.log (1 + (x : ℝ))) := rfl

/-- Real coercion of `PaperLib.Filter.logOneAddModulus`:
`(logOneAddModulus x : ℝ) = Real.log (1 + x)`. -/
@[simp, grind =]
lemma coe_logOneAddModulus (x : ℝ≥0) :
    (logOneAddModulus x : ℝ) = Real.log (1 + (x : ℝ)) :=
  Real.coe_toNNReal _ (Real.log_nonneg (by linarith [x.coe_nonneg]))

/-- `PaperLib.Filter.logOneAddModulus` (`x ↦ log (1 + x)`) is a modulus function. -/
theorem isModulusFunction_logOneAddModulus : IsModulusFunction logOneAddModulus := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · rw [← NNReal.coe_eq_zero, coe_logOneAddModulus, Real.log_eq_zero]
    refine ⟨?_, fun h ↦ by subst h; exact Or.inr (Or.inl (by simp))⟩
    rintro (h0 | h1 | hm1)
    · linarith [x.coe_nonneg]
    · exact NNReal.coe_eq_zero.mp (by linarith)
    · linarith [x.coe_nonneg]
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_logOneAddModulus, coe_logOneAddModulus,
      coe_logOneAddModulus, NNReal.coe_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [x.coe_nonneg, y.coe_nonneg])
  · rw [← NNReal.coe_le_coe, coe_logOneAddModulus, coe_logOneAddModulus]
    exact Real.log_le_log (by positivity) (by linarith [NNReal.coe_le_coe.mpr hxy])
  · rw [ContinuousAt, ← NNReal.tendsto_coe]
    have hcont : ContinuousAt (fun x : ℝ≥0 ↦ Real.log (1 + (x : ℝ))) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.add NNReal.continuous_coe.continuousAt)
    simpa only [coe_logOneAddModulus] using hcont.tendsto

/-- `PaperLib.Filter.logOneAddModulus` (`x ↦ log (1 + x)`) is an unbounded modulus function. -/
theorem isUnboundedModulus_logOneAddModulus : IsUnboundedModulus logOneAddModulus := by
  refine ⟨isModulusFunction_logOneAddModulus, ?_⟩
  have hfun : (fun n : ℕ ↦ (logOneAddModulus n : ℝ)) = fun n : ℕ ↦ Real.log (1 + (n : ℝ)) :=
    funext fun n ↦ coe_logOneAddModulus n
  rw [hfun]
  exact Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)

/-- Unit-interval piecewise-linear interpolation of a sequence `a : ℕ → ℝ≥0` onto `ℝ≥0`:
`x ↦ a ⌊x⌋₊ + (x - ⌊x⌋₊) * (a (⌊x⌋₊ + 1) - a ⌊x⌋₊)`. -/
@[expose] noncomputable def natLinearModulus (a : ℕ → ℝ≥0) (x : ℝ≥0) : ℝ≥0 :=
  a ⌊(x : ℝ)⌋₊ + (x - ⌊(x : ℝ)⌋₊) * (a (⌊(x : ℝ)⌋₊ + 1) - a ⌊(x : ℝ)⌋₊)

/-- Definitional unfolding of `PaperLib.Filter.natLinearModulus`. -/
lemma natLinearModulus_def (a : ℕ → ℝ≥0) (x : ℝ≥0) :
    natLinearModulus a x =
      a ⌊(x : ℝ)⌋₊ + (x - ⌊(x : ℝ)⌋₊) * (a (⌊(x : ℝ)⌋₊ + 1) - a ⌊(x : ℝ)⌋₊) := rfl

/-- `PaperLib.Filter.natLinearModulus a` extends `a` on natural numbers:
`natLinearModulus a n = a n`. -/
@[simp, grind =]
theorem natLinearModulus_natCast (a : ℕ → ℝ≥0) (n : ℕ) : natLinearModulus a n = a n := by
  simp [natLinearModulus_def]

/-- At `0`, `PaperLib.Filter.natLinearModulus a 0 = a 0`. -/
@[simp, grind =]
lemma natLinearModulus_zero (a : ℕ → ℝ≥0) : natLinearModulus a 0 = a 0 := by
  simpa using natLinearModulus_natCast a 0

/-- Exact real-valued formula for `PaperLib.Filter.natLinearModulus a` when `a` is monotone (so no
truncated subtraction occurs in `ℝ≥0`). -/
theorem coe_natLinearModulus_of_mono {a : ℕ → ℝ≥0} (ha : Monotone a) (x : ℝ≥0) :
    (natLinearModulus a x : ℝ) =
      (a ⌊(x : ℝ)⌋₊ : ℝ) +
        ((x : ℝ) - ⌊(x : ℝ)⌋₊) * ((a (⌊(x : ℝ)⌋₊ + 1) : ℝ) - (a ⌊(x : ℝ)⌋₊ : ℝ)) := by
  have hfl : (⌊(x : ℝ)⌋₊ : ℝ≥0) ≤ x := NNReal.coe_le_coe.mp (Nat.floor_le x.coe_nonneg)
  rw [natLinearModulus_def, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hfl,
    NNReal.coe_sub (ha (Nat.le_succ _)), NNReal.coe_natCast]

private lemma coe_natLinearModulus_eq_on_Icc {a : ℕ → ℝ≥0} (ha : Monotone a) (n : ℕ)
    {x : ℝ≥0} (hx : x ∈ Set.Icc (n : ℝ≥0) (n + 1)) :
    (natLinearModulus a x : ℝ) =
      (a n : ℝ) + ((x : ℝ) - (n : ℝ)) * ((a (n + 1) : ℝ) - (a n : ℝ)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hn1 : ((n : ℝ≥0) + 1) = ((n + 1 : ℕ) : ℝ≥0) := by push_cast; rfl
    rw [hn1, natLinearModulus_natCast]; push_cast; ring
  · have hfl : ⌊(x : ℝ)⌋₊ = n :=
      (Nat.floor_eq_iff x.coe_nonneg).mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hlt⟩
    rw [coe_natLinearModulus_of_mono ha x, hfl]

private lemma continuousOn_coe_natLinearModulus_Icc {a : ℕ → ℝ≥0} (ha : Monotone a) (n : ℕ) :
    ContinuousOn (fun x : ℝ≥0 ↦ (natLinearModulus a x : ℝ)) (Set.Icc (n : ℝ≥0) (n + 1)) := by
  have haff : ContinuousOn
      (fun x : ℝ≥0 ↦ (a n : ℝ) + ((x : ℝ) - (n : ℝ)) * ((a (n + 1) : ℝ) - (a n : ℝ)))
      (Set.Icc (n : ℝ≥0) (n + 1)) :=
    (continuous_const.add ((NNReal.continuous_coe.sub continuous_const).mul
      continuous_const)).continuousOn
  exact haff.congr fun x hx ↦ coe_natLinearModulus_eq_on_Icc ha n hx

/-- If `a : ℕ → ℝ≥0` is monotone, then `PaperLib.Filter.natLinearModulus a` is continuous on
`ℝ≥0`. -/
theorem continuous_natLinearModulus {a : ℕ → ℝ≥0} (ha : Monotone a) :
    Continuous (natLinearModulus a) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, ← NNReal.tendsto_coe]
  suffices ContinuousAt (fun x : ℝ≥0 ↦ (natLinearModulus a x : ℝ)) x₀ from this.tendsto
  rcases lt_or_ge x₀ 1 with hx₀ | hx₀
  · have hc0 : ContinuousOn (fun x : ℝ≥0 ↦ (natLinearModulus a x : ℝ)) (Set.Icc 0 1) := by
      simpa using continuousOn_coe_natLinearModulus_Icc ha 0
    have hmem : Set.Icc (0 : ℝ≥0) 1 ∈ 𝓝 x₀ :=
      mem_of_superset (Iio_mem_nhds hx₀) fun _ hy ↦ ⟨zero_le, le_of_lt hy⟩
    exact hc0.continuousAt hmem
  · have hn_ge1 : 1 ≤ ⌊(x₀ : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hx₀)
    let k : ℕ := ⌊(x₀ : ℝ)⌋₊ - 1
    have hk_eq : k + 1 = ⌊(x₀ : ℝ)⌋₊ := Nat.sub_add_cancel hn_ge1
    have hc1 := continuousOn_coe_natLinearModulus_Icc ha k
    have hc2 : ContinuousOn (fun x : ℝ≥0 ↦ (natLinearModulus a x : ℝ))
        (Set.Icc ((k : ℝ≥0) + 1) ((k : ℝ≥0) + 2)) := by
      simpa [add_assoc, one_add_one_eq_two] using
        continuousOn_coe_natLinearModulus_Icc ha (k + 1)
    have hcu : ContinuousOn (fun x : ℝ≥0 ↦ (natLinearModulus a x : ℝ))
        (Set.Icc (k : ℝ≥0) ((k : ℝ≥0) + 2)) := by
      have hunion : Set.Icc (k : ℝ≥0) ((k : ℝ≥0) + 1) ∪
          Set.Icc ((k : ℝ≥0) + 1) ((k : ℝ≥0) + 2) = Set.Icc (k : ℝ≥0) ((k : ℝ≥0) + 2) :=
        Set.Icc_union_Icc_eq_Icc (by simp) (add_le_add_right (by norm_num : (1 : ℝ≥0) ≤ 2) _)
      exact hunion ▸ hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hk_lt : (k : ℝ≥0) < x₀ := by
      rw [← NNReal.coe_lt_coe]
      have hfl_le : ((k + 1 : ℕ) : ℝ) ≤ (x₀ : ℝ) := hk_eq.symm ▸ Nat.floor_le x₀.coe_nonneg
      push_cast at hfl_le ⊢; linarith
    have hx₀_lt : x₀ < (k : ℝ≥0) + 2 := by
      rw [← NNReal.coe_lt_coe]
      have hlt_fl : (x₀ : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := hk_eq.symm ▸ Nat.lt_floor_add_one (x₀ : ℝ)
      push_cast at hlt_fl ⊢; linarith
    exact hcu.continuousAt (Icc_mem_nhds hk_lt hx₀_lt)

/-- If `a : ℕ → ℝ≥0` is monotone, then `PaperLib.Filter.natLinearModulus a` is monotone on
`ℝ≥0`. -/
theorem monotone_natLinearModulus {a : ℕ → ℝ≥0} (ha : Monotone a) :
    Monotone (natLinearModulus a) := by
  intro x y hxy
  rw [← NNReal.coe_le_coe, coe_natLinearModulus_of_mono ha x, coe_natLinearModulus_of_mono ha y]
  set m : ℕ := ⌊(x : ℝ)⌋₊; set k : ℕ := ⌊(y : ℝ)⌋₊
  have hmk : m ≤ k := Nat.floor_mono (NNReal.coe_le_coe.mpr hxy)
  rcases eq_or_lt_of_le hmk with heq | hlt
  · rw [heq]
    linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right (NNReal.coe_le_coe.mpr hxy) (k : ℝ))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ha (Nat.le_succ k))))]
  · have hx_lt : (x : ℝ) - (m : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (x : ℝ)]
    have hdiff_m : 0 ≤ (a (m + 1) : ℝ) - (a m : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ha (Nat.le_succ m)))
    have hm1_le_k : (a (m + 1) : ℝ) ≤ (a k : ℝ) :=
      NNReal.coe_le_coe.mpr (ha (Nat.succ_le_of_lt hlt))
    have hy_nonneg : 0 ≤ ((y : ℝ) - (k : ℝ)) * ((a (k + 1) : ℝ) - (a k : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr (Nat.floor_le y.coe_nonneg))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ha (Nat.le_succ k))))
    linarith [mul_le_mul_of_nonneg_right hx_lt hdiff_m]

/-- Barycentric real subadditivity of `PaperLib.Filter.natLinearModulus a`: if `a : ℕ → ℝ≥0` is
monotone and subadditive on `ℕ`, then `natLinearModulus a` is subadditive on `ℝ≥0`. -/
theorem natLinearModulus_add_le {a : ℕ → ℝ≥0} (ha_mono : Monotone a)
    (ha_sub : ∀ m k : ℕ, a (m + k) ≤ a m + a k) (x y : ℝ≥0) :
    natLinearModulus a (x + y) ≤ natLinearModulus a x + natLinearModulus a y := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_natLinearModulus_of_mono ha_mono (x + y),
    coe_natLinearModulus_of_mono ha_mono x, coe_natLinearModulus_of_mono ha_mono y]
  set m : ℕ := ⌊(x : ℝ)⌋₊
  set k : ℕ := ⌊(y : ℝ)⌋₊
  set u : ℝ := (x : ℝ) - (m : ℝ)
  set v : ℝ := (y : ℝ) - (k : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le x.coe_nonneg)
  have hu1 : u < 1 := by
    have h := Nat.lt_floor_add_one (x : ℝ)
    dsimp only [u, m]
    linarith
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Nat.floor_le y.coe_nonneg)
  have hv1 : v < 1 := by
    have h := Nat.lt_floor_add_one (y : ℝ)
    dsimp only [v, k]
    linarith
  have hxy_coe : ((x + y : ℝ≥0) : ℝ) = (m : ℝ) + (k : ℝ) + (u + v) := by
    dsimp only [u, v]; push_cast; ring
  have h00 : (a (m + k) : ℝ) ≤ (a m : ℝ) + (a k : ℝ) := by exact_mod_cast ha_sub m k
  have h10 : (a (m + k + 1) : ℝ) ≤ (a (m + 1) : ℝ) + (a k : ℝ) := by
    have h := (show m + 1 + k = m + k + 1 by omega) ▸ ha_sub (m + 1) k
    exact_mod_cast h
  have h01 : (a (m + k + 1) : ℝ) ≤ (a m : ℝ) + (a (k + 1) : ℝ) := by
    have h := (show m + (k + 1) = m + k + 1 by omega) ▸ ha_sub m (k + 1)
    exact_mod_cast h
  have h11 : (a (m + k + 2) : ℝ) ≤ (a (m + 1) : ℝ) + (a (k + 1) : ℝ) := by
    have h := (show (m + 1) + (k + 1) = m + k + 2 by omega) ▸ ha_sub (m + 1) (k + 1)
    exact_mod_cast h
  rcases lt_or_ge (u + v) 1 with huv | huv
  · have hfl : ⌊((x + y : ℝ≥0) : ℝ)⌋₊ = m + k := by
      refine (Nat.floor_eq_iff (x + y).coe_nonneg).mpr ⟨?_, ?_⟩ <;>
        · rw [hxy_coe]; push_cast; linarith
    rw [hfl, hxy_coe]; push_cast
    linarith [mul_le_mul_of_nonneg_left h00 (show 0 ≤ 1 - u - v by linarith),
      mul_le_mul_of_nonneg_left h10 hu0, mul_le_mul_of_nonneg_left h01 hv0]
  · have hfl : ⌊((x + y : ℝ≥0) : ℝ)⌋₊ = m + k + 1 := by
      refine (Nat.floor_eq_iff (x + y).coe_nonneg).mpr ⟨?_, ?_⟩ <;>
        · rw [hxy_coe]; push_cast; linarith
    rw [hfl, show m + k + 1 + 1 = m + k + 2 by omega, hxy_coe]; push_cast
    linarith [mul_le_mul_of_nonneg_left h10 (show 0 ≤ 1 - v by linarith),
      mul_le_mul_of_nonneg_left h01 (show 0 ≤ 1 - u by linarith),
      mul_le_mul_of_nonneg_left h11 (show 0 ≤ u + v - 1 by linarith)]

/-- If `a : ℕ → ℝ≥0` satisfies `a 0 = 0`, `0 < a n` for `n ≥ 1`, integer subadditivity, and
monotonicity, then `PaperLib.Filter.natLinearModulus a` is a modulus function. -/
theorem isModulusFunction_natLinearModulus {a : ℕ → ℝ≥0} (ha0 : a 0 = 0)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (ha_sub : ∀ m k : ℕ, a (m + k) ≤ a m + a k)
    (ha_mono : Monotone a) : IsModulusFunction (natLinearModulus a) := by
  refine ⟨fun x ↦ ?_, natLinearModulus_add_le ha_mono ha_sub, monotone_natLinearModulus ha_mono,
    (continuous_natLinearModulus ha_mono).continuousAt⟩
  refine ⟨fun hx0 ↦ ?_, fun hx ↦ by rw [hx, natLinearModulus_zero, ha0]⟩
  by_contra hx_ne
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hfl : ⌊(x : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by exact_mod_cast hx1)
    rw [natLinearModulus_def, hfl, ha0, zero_add, Nat.cast_zero, tsub_zero, zero_add,
      tsub_zero] at hx0
    exact mul_ne_zero hx_ne (ha_pos 1 le_rfl).ne' hx0
  · have h1 : natLinearModulus a 1 = a 1 := by simpa using natLinearModulus_natCast a 1
    exact (lt_of_lt_of_le (ha_pos 1 le_rfl)
      (h1 ▸ monotone_natLinearModulus ha_mono hx1)).ne' hx0

/-- Piecewise-linear extension theorem: for any sequence `a : ℕ → ℝ≥0` with `a 0 = 0`, `0 < a n`
for `n ≥ 1`, `a (m + k) ≤ a m + a k`, `Monotone a`, and `a n → +∞`,
`PaperLib.Filter.natLinearModulus a` is an unbounded modulus function extending `a`. -/
theorem isUnboundedModulus_natLinearModulus {a : ℕ → ℝ≥0} (ha0 : a 0 = 0)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n) (ha_sub : ∀ m k : ℕ, a (m + k) ≤ a m + a k)
    (ha_mono : Monotone a) (ha_top : Tendsto (fun n : ℕ ↦ (a n : ℝ)) atTop atTop) :
    IsUnboundedModulus (natLinearModulus a) :=
  ⟨isModulusFunction_natLinearModulus ha0 ha_pos ha_sub ha_mono,
    by simpa only [natLinearModulus_natCast] using ha_top⟩

end ConcreteModuli

/-! ### Modulus density (`f`-density) -/

section ModulusDensity

/-- A subset `A ⊆ ℕ` has *modulus density* (or *$f$-density*, Aizpuru–Listán-García–Rambla-Barreno
2014) equal to `d : ℝ` with respect to `f : ℝ≥0 → ℝ≥0` if
`f (|A ∩ {1, …, n}|) / f n → d` as `n → ∞`. -/
@[expose] def HasModulusDensity (f : ℝ≥0 → ℝ≥0) (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (f (Dynamics.prefixCardIcc A n) : ℝ) / (f n : ℝ)) atTop (𝓝 d)

/-- Definitional unfolding of `PaperLib.Filter.HasModulusDensity`. -/
lemma hasModulusDensity_def (f : ℝ≥0 → ℝ≥0) (A : Set ℕ) (d : ℝ) :
    HasModulusDensity f A d =
      Tendsto (fun n : ℕ ↦ (f (Dynamics.prefixCardIcc A n) : ℝ) / (f n : ℝ)) atTop (𝓝 d) := rfl

/-- Characterization of `PaperLib.Filter.HasModulusDensity`. -/
@[simp, grind =]
lemma hasModulusDensity_iff {f : ℝ≥0 → ℝ≥0} {A : Set ℕ} {d : ℝ} :
    HasModulusDensity f A d ↔
      Tendsto (fun n : ℕ ↦ (f (Dynamics.prefixCardIcc A n) : ℝ) / (f n : ℝ)) atTop (𝓝 d) := Iff.rfl

/-- For any unbounded modulus function `f`, one-based `{1, …, n}` and zero-based `[0, n)` prefix
counts yield the exact same modulus density `HasModulusDensity f A d`. -/
theorem hasModulusDensity_iff_tendsto_prefixCard {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f)
    {A : Set ℕ} {d : ℝ} :
    HasModulusDensity f A d ↔
      Tendsto (fun n : ℕ ↦ (f (Dynamics.prefixCard A n) : ℝ) / (f n : ℝ)) atTop (𝓝 d) := by
  rw [hasModulusDensity_iff]
  let diff : ℕ → ℝ := fun n ↦
    ((f (Dynamics.prefixCard A n) : ℝ) - (f (Dynamics.prefixCardIcc A n) : ℝ)) / (f n : ℝ)
  have hdiff_abs : Tendsto (fun n : ℕ ↦ |diff n|) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ (f 1 : ℝ) / (f n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hf.tendsto_natCast_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [diff]
    rw [abs_div, abs_of_nonneg (f n).coe_nonneg]
    refine div_le_div_of_nonneg_right ?_ (f n).coe_nonneg
    have habs_le : Real.toNNReal |(Dynamics.prefixCard A n : ℝ) -
        (Dynamics.prefixCardIcc A n : ℝ)| ≤ 1 :=
      Real.toNNReal_le_one.mpr (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one A n)
    exact (hf.isModulusFunction.abs_coe_sub_le _ _).trans
      (NNReal.coe_le_coe.mpr (hf.isModulusFunction.mono habs_le))
  have hdiff : Tendsto diff atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_abs
  refine ⟨fun hIcc ↦ ?_, fun h0 ↦ ?_⟩
  · refine (by simpa only [add_zero] using hIcc.add hdiff : Tendsto _ atTop (𝓝 d)).congr fun n ↦ ?_
    dsimp only [diff]; ring
  · refine (by simpa only [sub_zero] using h0.sub hdiff : Tendsto _ atTop (𝓝 d)).congr fun n ↦ ?_
    dsimp only [diff]; ring

/-- Uniqueness of modulus density in `ℝ`. -/
theorem HasModulusDensity.unique {f : ℝ≥0 → ℝ≥0} {A : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasModulusDensity f A d₁) (h₂ : HasModulusDensity f A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every modulus density is nonnegative. -/
theorem HasModulusDensity.nonneg {f : ℝ≥0 → ℝ≥0} {A : Set ℕ} {d : ℝ}
    (h : HasModulusDensity f A d) : 0 ≤ d :=
  ge_of_tendsto' h fun _ ↦ by positivity

/-- For any modulus function `f`, any modulus density `d` of `A ⊆ ℕ` satisfies `d ≤ 1`. -/
theorem HasModulusDensity.le_one {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {A : Set ℕ} {d : ℝ}
    (h : HasModulusDensity f A d) : d ≤ 1 := by
  refine le_of_tendsto' h fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf.map_zero]
  · have hfn_pos : 0 < (f n : ℝ) :=
      hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hle : (f (Dynamics.prefixCardIcc A n) : ℝ) ≤ (f n : ℝ) :=
      NNReal.coe_le_coe.mpr (hf.mono (Nat.cast_le.mpr (Dynamics.prefixCardIcc_le A n)))
    exact (div_le_one hfn_pos).mpr hle

/-- For any modulus function `f`, the empty set has `f`-density `0`. -/
theorem hasModulusDensity_empty {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    HasModulusDensity f ∅ 0 := by
  rw [hasModulusDensity_iff]
  simp [hf.map_zero]

/-- For any modulus function `f`, `Set.univ : Set ℕ` has `f`-density `1`. -/
theorem hasModulusDensity_univ {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) :
    HasModulusDensity f Set.univ 1 := by
  rw [hasModulusDensity_iff]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfn : (f n : ℝ) ≠ 0 := (hf.coe_pos_iff.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [Dynamics.prefixCardIcc_univ, div_self hfn]

/-- For any unbounded modulus function `f`, every finite subset `A ⊆ ℕ` has `f`-density `0`. -/
theorem hasModulusDensity_zero_of_finite {f : ℝ≥0 → ℝ≥0} (hf : IsUnboundedModulus f)
    {A : Set ℕ} (hA : A.Finite) : HasModulusDensity f A 0 := by
  rw [hasModulusDensity_iff]
  have htop : Tendsto (fun n : ℕ ↦ (f A.ncard : ℝ) / (f n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf.tendsto_natCast_atTop
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) htop
  have hcard : Dynamics.prefixCardIcc A n ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hA
  exact div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (hf.isModulusFunction.mono (Nat.cast_le.mpr hcard))) (f n).coe_nonneg

/-- Downward heredity of modulus density `0`: if `A ⊆ B` and `B` has `f`-density `0`, then `A` has
`f`-density `0`. -/
theorem HasModulusDensity.mono_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {A B : Set ℕ}
    (hsub : A ⊆ B) (hB : HasModulusDensity f B 0) : HasModulusDensity f A 0 := by
  rw [hasModulusDensity_iff] at hB ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hB
  exact div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (hf.mono (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono hsub n))))
    (f n).coe_nonneg

/-- Binary-union closure of modulus density `0`: if `A` and `B` both have `f`-density `0`, then
`A ∪ B` has `f`-density `0`. -/
theorem HasModulusDensity.union_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f) {A B : Set ℕ}
    (hA : HasModulusDensity f A 0) (hB : HasModulusDensity f B 0) :
    HasModulusDensity f (A ∪ B) 0 := by
  rw [hasModulusDensity_iff] at hA hB ⊢
  have hsum : Tendsto (fun n : ℕ ↦
      (f (Dynamics.prefixCardIcc A n) : ℝ) / (f n : ℝ) +
        (f (Dynamics.prefixCardIcc B n) : ℝ) / (f n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using hA.add hB
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (f n).coe_nonneg
  have hunion_card : Dynamics.prefixCardIcc (A ∪ B) n ≤
      Dynamics.prefixCardIcc A n + Dynamics.prefixCardIcc B n := by
    rw [Dynamics.prefixCardIcc_def, Set.union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  have hle : f (Dynamics.prefixCardIcc (A ∪ B) n) ≤
      f (Dynamics.prefixCardIcc A n) + f (Dynamics.prefixCardIcc B n) :=
    (hf.mono (by exact_mod_cast hunion_card)).trans
      (hf.add_le (Dynamics.prefixCardIcc A n) (Dynamics.prefixCardIcc B n))
  exact_mod_cast hle

/-- For the identity modulus `id`, `HasModulusDensity id A d` coincides with classical asymptotic
natural density `ProbabilityTheory.HasAsymptoticDensity A d`. -/
theorem hasModulusDensity_id_iff {A : Set ℕ} {d : ℝ} :
    HasModulusDensity id A d ↔ HasAsymptoticDensity A d := by
  rw [hasModulusDensity_iff,
    PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  rfl

/-- **Aizpuru–Listán-García–Rambla-Barreno Theorem** (2014): for any modulus function `f`, if
`A ⊆ ℕ` has `f`-density `0`, then `A` has classical asymptotic natural density `0`. -/
theorem HasModulusDensity.hasAsymptoticDensity_zero {f : ℝ≥0 → ℝ≥0} (hf : IsModulusFunction f)
    {A : Set ℕ} (hA : HasModulusDensity f A 0) : HasAsymptoticDensity A 0 := by
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc,
    Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (hasModulusDensity_iff.mp hA) (1 / (m : ℝ)) (by positivity))
  refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hfn_pos : 0 < (f n : ℝ) := hf.coe_pos_iff.mpr (Nat.cast_pos.mpr hn_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Dynamics.prefixCardIcc_div_nonneg A n)]
  refine lt_trans ?_ (by simpa [m] using hk : 1 / (m : ℝ) < ε)
  by_contra! hge
  have hmul_nnreal : (n : ℝ≥0) ≤ (m : ℝ≥0) * (Dynamics.prefixCardIcc A n : ℝ≥0) := by
    have h := (div_le_div_iff₀ hm_pos (Nat.cast_pos.mpr hn_pos)).mp hge
    exact_mod_cast (show (n : ℝ) ≤ (m : ℝ) * (Dynamics.prefixCardIcc A n : ℝ) by linarith)
  have hf_bound : (f n : ℝ) ≤ (m : ℝ) * (f (Dynamics.prefixCardIcc A n) : ℝ) := by
    exact_mod_cast (hf.mono hmul_nnreal).trans (hf.natCast_mul_le m (Dynamics.prefixCardIcc A n))
  have hfn_lt : (f (Dynamics.prefixCardIcc A n) : ℝ) / (f n : ℝ) < 1 / (m : ℝ) := by
    have h := hN₀ n ((le_max_left N₀ 1).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hcontra := (div_lt_div_iff₀ hfn_pos hm_pos).mp hfn_lt
  linarith

/-- Under the bounded modulus `boundedFracModulus` (`x ↦ x / (1 + x)`), the singleton `{1}` has
modulus density `1 / 2` (showing sharpness of unboundedness in
`PaperLib.Filter.hasModulusDensity_zero_of_finite`). -/
theorem hasModulusDensity_singleton_boundedFracModulus :
    HasModulusDensity boundedFracModulus {1} (1 / 2) := by
  rw [hasModulusDensity_iff]
  have hlim_denom : Tendsto (fun n : ℕ ↦ (boundedFracModulus n : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ n : ℕ in atTop, (boundedFracModulus n : ℝ) = 1 - 1 / (1 + (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [boundedFracModulus_apply, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
        NNReal.coe_natCast]
      have hpos : (1 : ℝ) + (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    refine Tendsto.congr' (heq.mono fun _ hn ↦ hn.symm) ?_
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (1 + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hinv
  have hcongr : ∀ᶠ n : ℕ in atTop,
      (boundedFracModulus (Dynamics.prefixCardIcc ({1} : Set ℕ) n) : ℝ) /
          (boundedFracModulus n : ℝ) = (1 / 2 : ℝ) / (boundedFracModulus n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hset : ({1} : Set ℕ) ∩ Set.Icc 1 n = {1} := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega
    have hcard : Dynamics.prefixCardIcc ({1} : Set ℕ) n = 1 := by
      rw [Dynamics.prefixCardIcc_def, hset, Set.ncard_singleton]
    rw [hcard]; norm_num [boundedFracModulus_apply]
  refine Tendsto.congr' (hcongr.mono fun _ hn ↦ hn.symm) ?_
  have hdiv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / (boundedFracModulus n : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) / 1)) := tendsto_const_nhds.div hlim_denom one_ne_zero
  simpa only [div_one] using hdiv

/-- Under `boundedFracModulus`, the finite set `{1}` does not have modulus density `0`. -/
theorem not_hasModulusDensity_singleton_boundedFracModulus_zero :
    ¬ HasModulusDensity boundedFracModulus {1} 0 := fun h0 ↦ by
  have heq := h0.unique hasModulusDensity_singleton_boundedFracModulus; norm_num at heq

end ModulusDensity

end PaperLib.Filter

namespace PaperLib.Order.Ideal

open _root_.Order.Ideal

/-! ### Modulus density ideals `PaperLib.Order.Ideal.modulusIdeal` -/

section ModulusIdeal

/-- The modulus density ideal $\mathcal{I}_f = \{A \subseteq \mathbb{N} : d_f(A) = 0\}$ associated
to an unbounded modulus function `f` (Aizpuru–Listán-García–Rambla-Barreno 2014). -/
@[expose] noncomputable def modulusIdeal (f : ℝ≥0 → ℝ≥0)
    (hf : PaperLib.Filter.IsUnboundedModulus f) : _root_.Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | PaperLib.Filter.HasModulusDensity f A 0}
  lower' {_ _} hsub hB := hB.mono_zero hf.isModulusFunction hsub
  nonempty' := ⟨∅, PaperLib.Filter.hasModulusDensity_empty hf.isModulusFunction⟩
  directed' A hA B hB :=
    ⟨A ∪ B, hA.union_zero hf.isModulusFunction hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Underlying carrier characterization of `PaperLib.Order.Ideal.modulusIdeal`. -/
lemma modulusIdeal_def (f : ℝ≥0 → ℝ≥0) (hf : PaperLib.Filter.IsUnboundedModulus f) :
    (modulusIdeal f hf : Set (Set ℕ)) =
      {A : Set ℕ | PaperLib.Filter.HasModulusDensity f A 0} := rfl

/-- Membership characterization for `PaperLib.Order.Ideal.modulusIdeal`. -/
@[simp, grind =]
lemma mem_modulusIdeal_iff {f : ℝ≥0 → ℝ≥0} {hf : PaperLib.Filter.IsUnboundedModulus f}
    {A : Set ℕ} :
    A ∈ modulusIdeal f hf ↔ PaperLib.Filter.HasModulusDensity f A 0 := Iff.rfl

/-- For every unbounded modulus function `f`, the modulus ideal
`PaperLib.Order.Ideal.modulusIdeal f hf` is proper (`Set.univ ∉ modulusIdeal f hf`). -/
instance instIsProperModulusIdeal (f : ℝ≥0 → ℝ≥0) (hf : PaperLib.Filter.IsUnboundedModulus f) :
    (modulusIdeal f hf).IsProper :=
  isProper_iff_top_notMem.mpr fun htop ↦
    zero_ne_one ((mem_modulusIdeal_iff.mp htop).unique
      (PaperLib.Filter.hasModulusDensity_univ hf.isModulusFunction))

/-- For every unbounded modulus function `f`, the Fréchet ideal `fin ℕ` is contained in
`PaperLib.Order.Ideal.modulusIdeal f hf`. -/
theorem fin_le_modulusIdeal (f : ℝ≥0 → ℝ≥0) (hf : PaperLib.Filter.IsUnboundedModulus f) :
    fin ℕ ≤ modulusIdeal f hf :=
  fun _ hA ↦ PaperLib.Filter.hasModulusDensity_zero_of_finite hf (mem_fin_iff.mp hA)

/-- **Aizpuru–Listán-García–Rambla-Barreno Ideal Inclusion** (2014): for every unbounded modulus
function `f`, `PaperLib.Order.Ideal.modulusIdeal f hf ≤ PaperLib.Order.Ideal.statisticalIdeal`. -/
theorem modulusIdeal_le_statisticalIdeal (f : ℝ≥0 → ℝ≥0)
    (hf : PaperLib.Filter.IsUnboundedModulus f) :
    modulusIdeal f hf ≤ statisticalIdeal :=
  fun _ hA ↦ (mem_modulusIdeal_iff.mp hA).hasAsymptoticDensity_zero hf.isModulusFunction

/-- At the identity modulus `id`,
`PaperLib.Order.Ideal.modulusIdeal id PaperLib.Filter.isUnboundedModulus_id` coincides with
`PaperLib.Order.Ideal.statisticalIdeal`. -/
@[simp]
theorem modulusIdeal_id :
    modulusIdeal id PaperLib.Filter.isUnboundedModulus_id = statisticalIdeal := by
  ext A
  simp only [SetLike.mem_coe, mem_modulusIdeal_iff, mem_statisticalIdeal_iff,
    PaperLib.Filter.hasModulusDensity_id_iff]

end ModulusIdeal

end PaperLib.Order.Ideal
