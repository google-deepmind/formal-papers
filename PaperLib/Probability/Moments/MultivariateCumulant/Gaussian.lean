module

public import PaperLib.Probability.Moments.MultivariateCumulant.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Converse Cumulant-to-Gaussianity Theorems and Banach-Space Gaussianity Bridge

Establishes the converse cumulant-to-Gaussianity theorems across univariate random variables,
finite random vectors, stochastic processes, and real Banach-space-valued random variables without
second-countability hypotheses on the ambient Banach space:

1. **1D cumulant converse**: deduces `hasGaussianLaw_of_forall_three_le_diagCumulant_eq_zero`
   (together with the `MemLp` characterization
   `hasGaussianLaw_iff_forall_three_le_diagCumulant_eq_zero`) from centering, the moment–cumulant
   expansion, `tendsto_integral_pow_gaussianReal_of_cumulants`, and moment determinacy of
   `gaussianReal` (`TauCeti.Probability.isMomentDeterminate_gaussianReal`).
2. **Multivariate & process cumulant converse**: characterizes finite jointly Gaussian vectors
   (`hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero`) and Gaussian stochastic processes
   (`isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero`,
   `isGaussianProcess_iff_forall_three_le_jointCumulant_eq_zero`) via vanishing of all joint
   cumulants of order `r ≥ 3`.
3. **Almost-everywhere limit closure of 1D Gaussians**: proves `hasGaussianLaw_of_tendsto_ae` via
   dominated convergence of characteristic functions, variance convergence at a small nonvanishing
   frequency, and an oscillatory-integral bound for the means.
4. **Banach-space Gaussianity bridge without second countability**: proves
   `hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable`,
   `memLp_of_isGaussianProcess_of_aestronglyMeasurable`, and
   `integrable_of_isGaussianProcess_of_aestronglyMeasurable` for any `AEStronglyMeasurable` map into
   an arbitrary real Banach space whose evaluations along a point-separating dual family form a
   Gaussian process, by passing to a separable closed subspace and combining Zorn's lemma,
   weak-*-metrizability of the dual unit ball, Krein–Šmulian, and Hahn–Banach separation.
5. **Concrete sharpness checks**: separates standard Gaussian from Rademacher fourth cumulants
   (`not_forall_three_le_diagCumulant_eq_zero_rademacherMeasure`).

## Main declarations

* `PaperLib.ProbabilityTheory.hasGaussianLaw_of_forall_three_le_diagCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.hasGaussianLaw_iff_forall_three_le_diagCumulant_eq_zero`.
* `PaperLib.ProbabilityTheory.hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.hasGaussianLaw_iff_forall_three_le_jointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isGaussianProcess_iff_forall_three_le_jointCumulant_eq_zero`.
* `PaperLib.ProbabilityTheory.hasGaussianLaw_of_tendsto_ae`.
* `PaperLib.ProbabilityTheory.hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable`,
  `PaperLib.ProbabilityTheory.memLp_of_isGaussianProcess_of_aestronglyMeasurable`,
  `PaperLib.ProbabilityTheory.integrable_of_isGaussianProcess_of_aestronglyMeasurable`.
* `PaperLib.ProbabilityTheory.not_forall_three_le_diagCumulant_eq_zero_rademacherMeasure`.

## References

* E. Lukacs and E. P. King, *A Property of the Normal Distribution*, Ann. Math. Statist. **25**
  (1954), 389--394, `doi:10.1214/aoms/1177728796`.
* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs **62**, Amer. Math.
  Soc., 1998, `doi:10.1090/surv/062`.
* T. P. Speed, *Cumulants and Partition Lattices*, Austral. J. Statist. **25** (1983), 378--388,
  `doi:10.1111/j.1467-842x.1983.tb00391.x`.
* G. Peccati and M. S. Taqqu, *Wiener Chaos: Moments, Cumulants and Diagrams*, Springer, 2011,
  `doi:10.1007/978-88-470-1679-8`.
* Tadashi Matsumoto, T. J. Sullivan, *Images of Gaussian and other stochastic processes under
  closed, densely-defined, unbounded linear operators*, arXiv:2305.03594 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. 1D Cumulant-to-Gaussianity Converse -/

section UnivariateConverse

private lemma integrable_pow_of_memLp_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {k : ℕ} (hX : MemLp X k P) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hnorm := (hX.norm_rpow (Nat.cast_ne_zero.mpr hk)
      (ENNReal.natCast_ne_top k)).integrable le_rfl
    refine hnorm.mono' (hX.aestronglyMeasurable.pow k) (ae_of_all _ fun ω ↦ ?_)
    simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]

private lemma memLp_nat_of_forall_integrable_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_int : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P) (k : ℕ) :
    MemLp X k P := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Nat.cast_zero]
    exact memLp_zero_iff.mpr ⟨hX.aestronglyMeasurable, measure_lt_top P _⟩
  · refine (memLp_norm_rpow_iff hX.aestronglyMeasurable (Nat.cast_ne_zero.mpr hk)
      (ENNReal.natCast_ne_top k)).mp ?_
    rw [ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k),
      memLp_one_iff_integrable]
    have hae : AEStronglyMeasurable (fun ω ↦ ‖X ω‖ ^ (k : ℝ)) P :=
      (hX.aestronglyMeasurable.norm.pow k).congr
        (ae_of_all _ fun ω ↦ (Real.rpow_natCast ‖X ω‖ k).symm)
    refine ((integrable_const (1 : ℝ)).add (hX_int (2 * k))).mono' hae (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      abs_of_nonneg (pow_nonneg (abs_nonneg (X ω)) k)]
    have hx2k : 0 ≤ X ω ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    rcases le_or_gt |X ω| 1 with hle | hgt
    · linarith [pow_le_one₀ (abs_nonneg (X ω)) hle (n := k)]
    · have hle2 : |X ω| ^ k ≤ |X ω| ^ (2 * k) := pow_le_pow_right₀ hgt.le (by omega)
      rw [(even_two_mul k).pow_abs (X ω)] at hle2
      linarith

/-- **Univariate cumulant converse**: on a probability space, if `X : Ω → ℝ` is `AEMeasurable`, has
finite polynomial moments of all orders `k : ℕ`, and satisfies `diagCumulant r X P = 0` for all
`r ≥ 3`, then `HasGaussianLaw X P` (with `P.map X = gaussianReal P[X] Var[X; P].toNNReal`). -/
theorem hasGaussianLaw_of_forall_three_le_diagCumulant_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_int : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P)
    (hcum : ∀ r : ℕ, 3 ≤ r → diagCumulant r X P = 0) :
    HasGaussianLaw X P := by
  have hX_mem : ∀ k : ℕ, MemLp X k P := memLp_nat_of_forall_integrable_pow hX hX_int
  let m : ℝ := P[X]
  let v : ℝ≥0 := Var[X; P].toNNReal
  let Y : Ω → ℝ := fun ω ↦ X ω - m
  have hY_meas : AEMeasurable Y P := hX.sub_const m
  have hY_mem : ∀ k : ℕ, MemLp Y k P := fun k ↦ (hX_mem k).sub (memLp_const m)
  have hY_int : ∀ k : ℕ, Integrable (fun ω ↦ Y ω ^ k) P :=
    fun k ↦ integrable_pow_of_memLp_nat (hY_mem k)
  have hv_coe : (v : ℝ) = Var[X; P] := Real.coe_toNNReal _ (variance_nonneg X P)
  have hvar_eq : diagCumulant 2 X P = Var[X; P] := by
    rw [diagCumulant_two, variance_eq_sub (hX_mem 2)]; rfl
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    rw [integral_sub (by simpa using hX_int 1) (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self]
  have hY_var : ∫ ω, Y ω ^ 2 ∂P = (v : ℝ) := by
    have h2 := diagCumulant_two Y P
    rw [hY_mean, sq, zero_mul, sub_zero, diagCumulant_sub_const_of_two_le (hX_mem 2) m (by omega),
      hvar_eq, ← hv_coe] at h2
    exact h2.symm
  have hY_cum : ∀ r ≥ 3, diagCumulant r Y P = 0 := fun r hr ↦ by
    rw [diagCumulant_sub_const_of_two_le (hX_mem r) m (by omega), hcum r hr]
  have hY_mom : ∀ n : ℕ, ∫ ω, Y ω ^ n ∂P = ∫ x : ℝ, x ^ n ∂gaussianReal 0 v := fun n ↦ by
    have htend := tendsto_integral_pow_gaussianReal_of_cumulants (ι := Unit) (Ω := fun _ ↦ Ω)
      (P := fun _ ↦ P) (X := fun _ ↦ Y) (l := pure ()) v
      (by simpa only [hY_mean] using
        (tendsto_const_nhds : Tendsto (fun _ : Unit ↦ (0 : ℝ)) (pure ()) (𝓝 0)))
      (by simpa only [hY_var] using
        (tendsto_const_nhds : Tendsto (fun _ : Unit ↦ (v : ℝ)) (pure ()) (𝓝 (v : ℝ))))
      (fun r hr ↦ by simpa only [hY_cum r hr] using
        (tendsto_const_nhds : Tendsto (fun _ : Unit ↦ (0 : ℝ)) (pure ()) (𝓝 0)))
      n
    exact tendsto_nhds_unique tendsto_const_nhds htend
  have hmapY_eq : P.map Y = gaussianReal 0 v :=
    (TauCeti.Probability.isMomentDeterminate_gaussianReal 0 v).eq_of_forall_integral_pow_eq
      (fun k ↦ (integrable_map_measure (continuous_pow k).aestronglyMeasurable hY_meas).mpr
        (hY_int k))
      (fun k ↦ by
        rw [integral_map hY_meas (continuous_pow k).aestronglyMeasurable]
        exact hY_mom k)
  have hmapX_eq : P.map X = gaussianReal m v := by
    have hcomp : X = (· + m) ∘ Y := by ext ω; simp [Y]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY_meas,
      hmapY_eq, gaussianReal_map_add_const, zero_add]
  exact ⟨hX, by rw [hmapX_eq]; infer_instance⟩

/-- **Cumulant characterization of 1D Gaussianity**: under finite `L^k` moments of all orders,
`HasGaussianLaw X P` holds if and only if `diagCumulant r X P = 0` for all `r ≥ 3`. -/
theorem hasGaussianLaw_iff_forall_three_le_diagCumulant_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_mem : ∀ k : ℕ, MemLp X k P) :
    HasGaussianLaw X P ↔ ∀ r : ℕ, 3 ≤ r → diagCumulant r X P = 0 :=
  ⟨fun h _ hr ↦ HasGaussianLaw.diagCumulant_eq_zero h hr,
   fun hcum ↦ hasGaussianLaw_of_forall_three_le_diagCumulant_eq_zero
     (hX_mem 0).aestronglyMeasurable.aemeasurable
     (fun k ↦ integrable_pow_of_memLp_nat (hX_mem k)) hcum⟩

end UnivariateConverse

/-! ### 2. Multivariate and Stochastic-Process Cumulant-to-Gaussianity -/

section MultivariateAndProcessConverse

/-- **Multivariate cumulant converse**: on a probability space, a finite family `X : ι → Ω → ℝ`
with `AEMeasurable (X i) P` and `MemLp (X i) k P` for all `i : ι` and `k : ℕ` has jointly Gaussian
law `HasGaussianLaw (fun ω i ↦ X i ω) P` whenever all joint cumulants of order `r ≥ 3` vanish. -/
theorem hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i : ι, AEMeasurable (X i) P) (hX_mem : ∀ (i : ι) (k : ℕ), MemLp (X i) k P)
    (hcum : ∀ r : ℕ, 3 ≤ r → ∀ idx : Fin r → ι,
      jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0) :
    HasGaussianLaw (fun ω i ↦ X i ω) P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hvec_meas : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  refine ⟨hvec_meas, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq (x : ι → ℝ) : L x = ∑ i : ι, c i * x i := by
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let Z : Ω → ℝ := fun ω ↦ ∑ i : ι, c i * X i ω
  have hZ_eq : L ∘ (fun ω i ↦ X i ω) = Z := funext fun ω ↦ hL_eq (fun i ↦ X i ω)
  have hZ_meas : AEMeasurable Z P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hX i).const_mul (c i)
  have hZ_mem (k : ℕ) : MemLp Z k P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hX_mem i k).const_mul (c i)
  have hZ_cum : ∀ r : ℕ, 3 ≤ r → diagCumulant r Z P = 0 := fun r hr ↦ by
    rw [show Z = fun ω ↦ ∑ i ∈ Finset.univ, c i * X i ω from rfl,
      diagCumulant_sum r Finset.univ c X fun i _ ↦ hX_mem i r]
    exact Finset.sum_eq_zero fun idx _ ↦ by
      rw [hcum r hr (fun k ↦ (idx k).val), mul_zero]
  have hZ_gauss : HasGaussianLaw Z P :=
    hasGaussianLaw_of_forall_three_le_diagCumulant_eq_zero hZ_meas
      (fun k ↦ integrable_pow_of_memLp_nat (hZ_mem k)) hZ_cum
  have hmap_eq : (P.map (fun ω i ↦ X i ω)).map L = P.map Z := by
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hvec_meas, hZ_eq]
  rw [hmap_eq]
  exact hZ_gauss.isGaussian_map

/-- **Cumulant characterization of finite jointly Gaussian families**: under finite `L^k` moments of
all orders, `HasGaussianLaw (fun ω i ↦ X i ω) P` holds if and only if all joint cumulants of order
`r ≥ 3` vanish. -/
theorem hasGaussianLaw_iff_forall_three_le_jointCumulant_eq_zero {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : ∀ i : ι, AEMeasurable (X i) P) (hX_mem : ∀ (i : ι) (k : ℕ), MemLp (X i) k P) :
    HasGaussianLaw (fun ω i ↦ X i ω) P ↔
      ∀ r : ℕ, 3 ≤ r → ∀ idx : Fin r → ι,
        jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0 :=
  ⟨fun h _ hr idx ↦ HasGaussianLaw.jointCumulant_eq_zero h hr idx,
   fun hcum ↦ hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero hX hX_mem hcum⟩

/-- **Stochastic-process cumulant converse**: a real stochastic process `X : T → Ω → ℝ` with
`AEMeasurable (X t) P` and `MemLp (X t) k P` for all `t : T` and `k : ℕ` is a Gaussian process
`IsGaussianProcess X P` whenever all joint cumulants of order `r ≥ 3` vanish. -/
theorem isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero {T Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hX : ∀ t : T, AEMeasurable (X t) P) (hX_mem : ∀ (t : T) (k : ℕ), MemLp (X t) k P)
    (hcum : ∀ r : ℕ, 3 ≤ r → ∀ idx : Fin r → T,
      jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0) :
    IsGaussianProcess X P where
  hasGaussianLaw I :=
    hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero (ι := I)
      (fun i ↦ hX i.val) (fun i k ↦ hX_mem i.val k)
      (fun r hr idx ↦ hcum r hr fun k ↦ (idx k).val)

/-- **Cumulant characterization of Gaussian stochastic processes**: under `AEMeasurable (X t) P` and
`MemLp (X t) k P` for all `t : T` and `k : ℕ`, `X` is a Gaussian process under `P` if and only if
every joint cumulant of order `r ≥ 3` vanishes. -/
theorem isGaussianProcess_iff_forall_three_le_jointCumulant_eq_zero {T Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hX : ∀ t : T, AEMeasurable (X t) P) (hX_mem : ∀ (t : T) (k : ℕ), MemLp (X t) k P) :
    IsGaussianProcess X P ↔
      ∀ r : ℕ, 3 ≤ r → ∀ idx : Fin r → T,
        jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0 :=
  ⟨fun h _ hr idx ↦ IsGaussianProcess.jointCumulant_eq_zero h hr idx,
   fun hcum ↦ isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero hX hX_mem hcum⟩

end MultivariateAndProcessConverse

/-! ### 3. Almost-Everywhere Limit Closure of 1D Gaussian Random Variables -/

section LimitClosure

private lemma tendsto_charFun_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n : ℕ, AEMeasurable (Y n) P)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) (t : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map Z) t)) := by
  have hmap_n (n : ℕ) :
      charFun (P.map (Y n)) t = ∫ ω, Complex.exp ((t : ℂ) * (Y n ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map (hY n) (by fun_prop)]
  have hmap_Z :
      charFun (P.map Z) t = ∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hZ (by fun_prop)]
  simp_rw [hmap_n, hmap_Z]
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (fun n ↦ (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)).comp_aestronglyMeasurable (hY n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [show (t : ℂ) * (Y n ω : ℂ) * Complex.I = ((t * Y n ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]) ?_
  filter_upwards [htend] with ω hω
  exact ((Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).continuousAt.tendsto.comp hω)

private lemma norm_intervalIntegral_cexp_le {δ a : ℝ} (ha : a ≠ 0) :
    ‖∫ t in (0 : ℝ)..δ, Complex.exp ((t : ℂ) * a * Complex.I)‖ ≤ 2 / |a| := by
  have hci : (a : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
  have hder : ∀ t ∈ Set.uIcc 0 δ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * a * Complex.I) / ((a : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * a * Complex.I)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * a * Complex.I)) ((1 : ℂ) * a * Complex.I) t :=
      ((Complex.ofRealCLM.hasDerivAt).mul_const _).mul_const _
    convert (h1.cexp.div_const ((a : ℂ) * Complex.I)) using 1
    simp [mul_div_cancel_right₀ _ hci]
  have hint_val : ∫ t in (0 : ℝ)..δ, Complex.exp ((t : ℂ) * a * Complex.I) =
      (Complex.exp ((δ : ℂ) * a * Complex.I) - 1) / ((a : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((show Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * a * Complex.I) by
        fun_prop).intervalIntegrable 0 δ)]
    simp [sub_div]
  rw [hint_val, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  calc ‖Complex.exp ((δ : ℂ) * a * Complex.I) - 1‖
      ≤ ‖Complex.exp (((δ * a : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := by
          simpa using norm_sub_le (Complex.exp ((δ : ℂ) * a * Complex.I)) 1
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

/-- **Sequential a.e. limit closure of 1D Gaussians**: if `Y : ℕ → Ω → ℝ` satisfies
`∀ n, HasGaussianLaw (Y n) P`, `Z : Ω → ℝ` is `AEMeasurable`, and `Y n ω → Z ω` almost everywhere,
then `HasGaussianLaw Z P`. -/
theorem hasGaussianLaw_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n : ℕ, HasGaussianLaw (Y n) P)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
    HasGaussianLaw Z P := by
  let m : ℕ → ℝ := fun n ↦ P[Y n]
  let v : ℕ → ℝ≥0 := fun n ↦ Var[Y n; P].toNNReal
  have hY_cf (n : ℕ) (t : ℝ) :
      charFun (P.map (Y n)) t = Complex.exp (t * m n * Complex.I - (v n : ℝ) * t ^ 2 / 2) := by
    rw [(hY n).map_eq_gaussianReal, charFun_gaussianReal]
  have htend_cf (t : ℝ) :=
    tendsto_charFun_of_tendsto_ae (fun n ↦ (hY n).aemeasurable) hZ htend t
  let φ : ℝ → ℂ := charFun (P.map Z)
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hφ_cont : Continuous φ := continuous_charFun
  have hφ_zero : φ 0 = 1 := by simp [φ]
  have hφ_ne : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ≠ 0 :=
    hφ_cont.continuousAt.eventually_ne (by rw [hφ_zero]; exact one_ne_zero)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hφ_ne
  let t₀ : ℝ := δ₀ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ₀_pos
  have hφ_t₀_ne : φ t₀ ≠ 0 := hδ₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact half_lt_self hδ₀_pos)
  have hnorm_tend (t : ℝ) :
      Tendsto (fun n ↦ Real.exp (-(v n : ℝ) * t ^ 2 / 2)) atTop (𝓝 ‖φ t‖) := by
    have h1 := (htend_cf t).norm
    refine h1.congr fun n ↦ ?_
    rw [hY_cf n t, Complex.norm_exp]
    congr 1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.div_ofNat_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_zero,
      zero_sub]
    ring
  have hv_log : Tendsto (fun n ↦ -(v n : ℝ) * t₀ ^ 2 / 2) atTop (𝓝 (Real.log ‖φ t₀‖)) := by
    have hlog :=
      (Real.continuousAt_log (norm_pos_iff.mpr hφ_t₀_ne).ne').tendsto.comp (hnorm_tend t₀)
    simpa [Function.comp_def, Real.log_exp] using hlog
  let vLim : ℝ := -2 * Real.log ‖φ t₀‖ / t₀ ^ 2
  have hv_tend : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 vLim) := by
    have ht0_sq : t₀ ^ 2 ≠ 0 := (pow_pos ht₀_pos 2).ne'
    have hmul := hv_log.const_mul (-2 / t₀ ^ 2)
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
    · field_simp [ht0_sq]
    · simp only [vLim]; ring_nf; rfl
  have hvLim_nn : 0 ≤ vLim :=
    ge_of_tendsto hv_tend (Eventually.of_forall fun n ↦ (v n).val_nonneg)
  let v₀ : ℝ≥0 := ⟨vLim, hvLim_nn⟩
  let g : ℝ → ℂ := fun t ↦ Complex.exp (((v₀ : ℝ) : ℂ) * t ^ 2 / 2) * φ t
  have hg_cont : Continuous g := by fun_prop
  have hg_zero : g 0 = 1 := by simp [g, hφ_zero]
  have hm_exp_tend (t : ℝ) :
      Tendsto (fun n ↦ Complex.exp ((t : ℂ) * m n * Complex.I)) atTop (𝓝 (g t)) := by
    have hv_cexp : Tendsto (fun n ↦ Complex.exp (((v n : ℝ) : ℂ) * t ^ 2 / 2)) atTop
        (𝓝 (Complex.exp (((v₀ : ℝ) : ℂ) * t ^ 2 / 2))) :=
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp continuous_id).mul continuous_const).div_const 2)).tendsto
        _ |>.comp hv_tend
    refine (hv_cexp.mul (htend_cf t)).congr fun n ↦ ?_
    rw [hY_cf n t, ← Complex.exp_add]
    congr 1
    ring
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (1 / 2) (by norm_num)
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hg_re_ge : ∀ t ∈ Set.Icc 0 δ, (1 / 2 : ℝ) ≤ (g t).re := fun t ht ↦ by
    have hlt : ‖g t - 1‖ < 1 / 2 := by
      have ht_ball : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans_lt (half_lt_self hδ₁_pos)
      simpa [hg_zero, dist_eq_norm] using hδ₁ ht_ball
    have hre : |(g t - 1).re| ≤ ‖g t - 1‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp (hre.trans hlt.le)).1]
  have hnorm_int_g : δ / 2 ≤ ‖∫ t in (0 : ℝ)..δ, g t‖ := by
    have hint_g : IntervalIntegrable g volume 0 δ := hg_cont.intervalIntegrable 0 δ
    have hre_le : δ / 2 ≤ ∫ t in (0 : ℝ)..δ, RCLike.re (g t) := by
      have h1 : ∫ t in (0 : ℝ)..δ, (1 / 2 : ℝ) = δ / 2 := by simp; ring
      rw [← h1]
      exact intervalIntegral.integral_mono_on hδ_pos.le
        intervalIntegrable_const ((Complex.continuous_re.comp hg_cont).intervalIntegrable 0 δ)
        hg_re_ge
    rw [intervalIntegral.intervalIntegral_re hint_g] at hre_le
    exact hre_le.trans (Complex.re_le_norm _)
  have hint_tend : Tendsto (fun n ↦ ‖∫ t in (0 : ℝ)..δ, Complex.exp ((t : ℂ) * m n * Complex.I)‖)
      atTop (𝓝 ‖∫ t in (0 : ℝ)..δ, g t‖) := by
    have hIoc_eq (f : ℝ → ℂ) : ∫ t in (0 : ℝ)..δ, f t = ∫ t in Set.Ioc 0 δ, f t :=
      intervalIntegral.integral_of_le hδ_pos.le
    simp_rw [hIoc_eq]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 δ)) := ⟨by simp⟩
    refine (tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 δ))
      (fun _ : ℝ ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul
          continuous_const)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ ae_of_all _ fun t ↦ by
        dsimp only [Function.comp_def, Pi.mul_apply]
        rw [show (t : ℂ) * m n * Complex.I = ((t * m n : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (ae_of_all _ fun t ↦ hm_exp_tend t)).norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hint_tend.eventually (lt_mem_nhds (by linarith : δ / 4 < ‖∫ t in (0 : ℝ)..δ, g t‖)))
  have hm_bdd : ∀ n ≥ N, |m n| ≤ 8 / δ := fun n hn ↦ by
    by_cases hmn : m n = 0
    · rw [hmn, abs_zero]; positivity
    · have hcmp : δ / 4 ≤ 2 / |m n| :=
        (hN n hn).le.trans (norm_intervalIntegral_cexp_le hmn)
      rw [le_div_iff₀ (abs_pos.mpr hmn)] at hcmp
      rw [le_div_iff₀ hδ_pos]
      linarith
  obtain ⟨m₀, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_Icc (a := -(8 / δ)) (b := 8 / δ)).tendsto_subseq
      (x := fun n ↦ m (n + N)) fun n ↦ Set.mem_Icc.mpr (abs_le.mp (hm_bdd (n + N) (by omega)))
  have hg_eq (t : ℝ) : g t = Complex.exp ((t : ℂ) * m₀ * Complex.I) := by
    have ht1 : Tendsto (fun k ↦ Complex.exp ((t : ℂ) * m (ψ k + N) * Complex.I)) atTop
        (𝓝 (Complex.exp ((t : ℂ) * m₀ * Complex.I))) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).tendsto _ |>.comp
          hψ_tend
    have hshift : Tendsto (fun k ↦ ψ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hψ_mono.tendsto_atTop
    have ht2 : Tendsto (fun k ↦ Complex.exp ((t : ℂ) * m (ψ k + N) * Complex.I)) atTop (𝓝 (g t)) :=
      (hm_exp_tend t).comp hshift
    exact tendsto_nhds_unique ht2 ht1
  have hcf_eq : charFun (P.map Z) = charFun (gaussianReal m₀ v₀) := by
    ext t
    have hmul := congrArg (Complex.exp (-(((v₀ : ℝ) : ℂ) * t ^ 2 / 2)) * ·) (hg_eq t)
    dsimp only [g] at hmul
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
    change φ t = _
    rw [hmul, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    ring
  have hmap_eq : P.map Z = gaussianReal m₀ v₀ := Measure.ext_of_charFun hcf_eq
  exact ⟨hZ, by rw [hmap_eq]; infer_instance⟩

end LimitClosure

/-! ### 4. Banach-Space Gaussianity Bridge Without Second Countability -/

section BanachBridge

private lemma isSeparable_topologicalClosure_span {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {S : Set U} (hS : TopologicalSpace.IsSeparable S) :
    TopologicalSpace.IsSeparable ((Submodule.span ℝ S).topologicalClosure : Set U) := by
  obtain ⟨D, hD_count, hSD⟩ := hS
  have _ : Countable D := hD_count.to_subtype
  let eval : List (D × ℚ) → U := List.foldr (fun p acc ↦ (p.2 : ℝ) • (p.1 : U) + acc) 0
  have heval_append (l₁ l₂ : List (D × ℚ)) : eval (l₁ ++ l₂) = eval l₁ + eval l₂ := by
    induction l₁ with
    | nil => simp [eval]
    | cons a l₁ ih => simp [eval, ih, add_assoc]
  have heval_smul (q : ℚ) (l : List (D × ℚ)) :
      eval (l.map fun p ↦ (p.1, q * p.2)) = (q : ℝ) • eval l := by
    induction l with
    | nil => simp [eval]
    | cons a l ih => simp [eval, ih, smul_add, mul_smul]
  let qSpan : Set U := Set.range eval
  have hadd_sub : (fun p : U × U ↦ p.1 + p.2) '' (qSpan ×ˢ qSpan) ⊆ qSpan := by
    rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩; exact ⟨l₁ ++ l₂, heval_append l₁ l₂⟩
  have hsmul_sub : (fun p : ℝ × U ↦ p.1 • p.2) ''
      ((Set.range ((↑) : ℚ → ℝ)) ×ˢ qSpan) ⊆ qSpan := by
    rintro _ ⟨⟨_, _⟩, ⟨⟨q, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩
    exact ⟨l.map fun p ↦ (p.1, q * p.2), heval_smul q l⟩
  let Msub : Submodule ℝ U :=
    { carrier := closure qSpan
      zero_mem' := subset_closure ⟨[], rfl⟩
      add_mem' := fun {x y} hx hy ↦ closure_mono hadd_sub
        (image_closure_subset_closure_image continuous_add
          ⟨(x, y), by rw [closure_prod_eq]; exact ⟨hx, hy⟩, rfl⟩)
      smul_mem' := fun c {x} hx ↦ closure_mono hsmul_sub
        (image_closure_subset_closure_image continuous_smul
          ⟨(c, x), by rw [closure_prod_eq]; exact ⟨Rat.denseRange_cast c, hx⟩, rfl⟩) }
  have hS_sub : S ⊆ (Msub : Set U) := hSD.trans <| closure_mono fun d hd ↦
    ⟨[(⟨d, hd⟩, 1)], by simp [eval]⟩
  exact ⟨qSpan, Set.countable_range eval,
    closure_minimal (Submodule.span_le.mpr hS_sub) isClosed_closure⟩

private lemma weakDual_isClosed_of_isSeqClosed_closedBall {U₀ : Type*}
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] [CompleteSpace U₀]
    [TopologicalSpace.SeparableSpace U₀] (V : Submodule ℝ (WeakDual ℝ U₀))
    (hVB_seq : IsSeqClosed
      (((↑) : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ U₀) 1 :
          Set (WeakDual ℝ U₀)) → WeakDual ℝ U₀) ⁻¹' (V : Set (WeakDual ℝ U₀)))) :
    IsClosed (V : Set (WeakDual ℝ U₀)) := by
  let B : Set (WeakDual ℝ U₀) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hB_closed : IsClosed B := WeakDual.isClosed_closedBall 0 1
  let _ : Nonempty (Metric.closedBall (0 : U₀) 1) := ⟨⟨0, by simp⟩⟩
  let mB : MetricSpace B := WeakDual.metricSpaceOfDenseSeq (WeakDual.isCompact_closedBall 0 1)
    (TopologicalSpace.denseRange_denseSeq (Metric.closedBall (0 : U₀) 1))
  have hmB_top := WeakDual.metricSpaceOfDenseSeq_toTopologicalSpace
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ U₀) 1)
    (TopologicalSpace.denseRange_denseSeq (Metric.closedBall (0 : U₀) 1))
  have hSB_closed : IsClosed (((↑) : B → WeakDual ℝ U₀) ⁻¹' (V : Set (WeakDual ℝ U₀))) := by
    have hVB_seq' : @IsSeqClosed B mB.toUniformSpace.toTopologicalSpace
        (((↑) : B → WeakDual ℝ U₀) ⁻¹' (V : Set (WeakDual ℝ U₀))) :=
      Eq.mpr (congrArg (fun τ ↦ @IsSeqClosed B τ _) hmB_top) hVB_seq
    exact Eq.mp (congrArg (fun τ ↦ @IsClosed B τ _) hmB_top)
      (@IsSeqClosed.isClosed B mB.toUniformSpace.toTopologicalSpace
        (@FrechetUrysohnSpace.to_sequentialSpace B mB.toUniformSpace.toTopologicalSpace
          (@FirstCountableTopology.frechetUrysohnSpace B mB.toUniformSpace.toTopologicalSpace
            (@UniformSpace.firstCountableTopology B mB.toUniformSpace
              (@EMetric.instIsCountablyGeneratedUniformity B mB.toPseudoEMetricSpace))))
        _ hVB_seq')
  have himg : ((↑) : B → WeakDual ℝ U₀) ''
      (((↑) : B → WeakDual ℝ U₀) ⁻¹' (V : Set (WeakDual ℝ U₀))) =
      (V : Set (WeakDual ℝ U₀)) ∩ B := by
    ext L
    exact ⟨fun ⟨x, hxV, hxL⟩ ↦ hxL ▸ ⟨hxV, x.property⟩, fun ⟨hV, hB⟩ ↦ ⟨⟨L, hB⟩, hV, rfl⟩⟩
  have hVB_closed : IsClosed ((V : Set (WeakDual ℝ U₀)) ∩ B) := by
    rw [← himg]
    exact hB_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hSB_closed
  exact (Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one V).mpr hVB_closed

private lemma weakDual_eq_top_of_isClosed_of_pointSeparating {U ι : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U₀ : Submodule ℝ U}
    {F : ι → StrongDual ℝ U} (hF : ∀ x : U, (∀ i, F i x = 0) → x = 0)
    {V : Submodule ℝ (WeakDual ℝ U₀)} (hV_closed : IsClosed (V : Set (WeakDual ℝ U₀)))
    (hWV : ∀ i : ι, StrongDual.toWeakDual ((F i).comp U₀.subtypeL) ∈ V) :
    V = ⊤ := by
  by_contra hne
  have hnot : ∃ L₀ : WeakDual ℝ U₀, L₀ ∉ V := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun L _ ↦ hall L)
  obtain ⟨L₀, hL₀⟩ := hnot
  obtain ⟨Λ, c, hΛ_lt, hΛ_gt⟩ :=
    geometric_hahn_banach_closed_point V.convex hV_closed hL₀
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply Λ
  have hc_pos : 0 < c := by
    have h0 : Λ 0 < c := hΛ_lt 0 V.zero_mem
    rwa [hx 0, ← WeakDual.toStrongDual_apply, map_zero, zero_apply] at h0
  have hVx : ∀ a ∈ V, a x = 0 := fun a ha ↦ by
    by_contra hax
    have hlt : ((c / a x) • a) x < c := by
      rw [← hx ((c / a x) • a)]
      exact hΛ_lt ((c / a x) • a) (V.smul_mem (c / a x) ha)
    rw [← WeakDual.toStrongDual_apply, map_smul, smul_apply, smul_eq_mul,
      WeakDual.toStrongDual_apply, div_mul_cancel₀ _ hax] at hlt
    exact lt_irrefl c hlt
  have hx_zero : (x : U) = 0 := hF (x : U) fun i ↦ hVx _ (hWV i)
  have hx0 : x = 0 := Subtype.ext hx_zero
  have hL₀_zero : Λ L₀ = 0 := by rw [hx L₀, hx0, ← WeakDual.toStrongDual_apply, map_zero]
  linarith

private lemma exists_separable_subspace_hasGaussianLaw {Ω U ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {u : Ω → U} (hu : AEStronglyMeasurable u P)
    {F : ι → StrongDual ℝ U} (hF : ∀ x : U, (∀ i, F i x = 0) → x = 0)
    (hgp : IsGaussianProcess (fun i ω ↦ F i (u ω)) P) :
    ∃ (U₀ : Submodule ℝ U) (uSub : Ω → U₀),
      IsClosed (U₀ : Set U) ∧ TopologicalSpace.SeparableSpace U₀ ∧
        HasGaussianLaw uSub P ∧ (fun ω ↦ (uSub ω : U)) =ᵐ[P] u := by
  classical
  have _ : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let u₀ : Ω → U := hu.mk u
  have hu₀_sm : StronglyMeasurable u₀ := hu.stronglyMeasurable_mk
  have hu_eq : u =ᵐ[P] u₀ := hu.ae_eq_mk
  let U₀ : Submodule ℝ U := (Submodule.span ℝ (Set.range u₀)).topologicalClosure
  have hU₀_closed : IsClosed (U₀ : Set U) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace U₀ := hU₀_closed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace U₀ :=
    (isSeparable_topologicalClosure_span hu₀_sm.isSeparable_range).separableSpace
  have _ : SecondCountableTopology U₀ := UniformSpace.secondCountable_of_separable U₀
  let uSub : Ω → U₀ := fun ω ↦
    ⟨u₀ ω, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, rfl⟩)⟩
  have huSub_meas : Measurable uSub := hu₀_sm.measurable.subtype_mk
  let W : Submodule ℝ (WeakDual ℝ U₀) :=
    Submodule.span ℝ (Set.range fun i : ι ↦ StrongDual.toWeakDual ((F i).comp U₀.subtypeL))
  let 𝒮 : Set (Submodule ℝ (WeakDual ℝ U₀)) :=
    {V : Submodule ℝ (WeakDual ℝ U₀) | W ≤ V ∧ ∀ L ∈ V, HasGaussianLaw (fun ω ↦ L (uSub ω)) P}
  have hW_mem : W ∈ 𝒮 := by
    refine ⟨le_rfl, fun L hL ↦ ?_⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hL
    obtain ⟨c, rfl⟩ := hL
    let M : (c.support → ℝ) →L[ℝ] ℝ := ∑ i : c.support, c i.val • ContinuousLinearMap.proj i
    have hM_gauss : HasGaussianLaw (M ∘ fun ω ↦ c.support.restrict (fun i ↦ F i (u ω))) P :=
      (hgp.hasGaussianLaw c.support).map M
    refine hM_gauss.congr ?_
    filter_upwards [hu_eq] with ω hω
    rw [← WeakDual.toStrongDual_apply _ (uSub ω), Finsupp.sum, map_sum]
    simp only [M, Function.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      Finset.restrict_def, smul_eq_mul, map_smul,
      StrongDual.toStrongDual_toWeakDual, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, uSub]
    rw [Finset.sum_coe_sort c.support (fun i ↦ c i * F i (u ω))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hω]
  have hchain : ∀ C ⊆ 𝒮, IsChain (· ≤ ·) C → ∃ ub ∈ 𝒮, ∀ V ∈ C, V ≤ ub := by
    intro C hC hC_chain
    rcases C.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
    · exact ⟨W, hW_mem, fun _ h ↦ h.elim⟩
    · let ub : Submodule ℝ (WeakDual ℝ U₀) :=
        { carrier := ⋃ V ∈ C, (V : Set (WeakDual ℝ U₀))
          zero_mem' := Set.mem_iUnion₂.mpr ⟨V₀, hV₀, V₀.zero_mem⟩
          add_mem' := by
            rintro x y hx hy
            obtain ⟨V₁, hV₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨V₂, hV₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
            rcases hC_chain.total hV₁ hV₂ with h12 | h21
            · exact Set.mem_iUnion₂.mpr ⟨V₂, hV₂, V₂.add_mem (h12 hx₁) hy₂⟩
            · exact Set.mem_iUnion₂.mpr ⟨V₁, hV₁, V₁.add_mem hx₁ (h21 hy₂)⟩
          smul_mem' := by
            rintro r x hx
            obtain ⟨V₁, hV₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨V₁, hV₁, V₁.smul_mem r hx₁⟩ }
      have hub_mem : ub ∈ 𝒮 := by
        refine ⟨(hC hV₀).1.trans fun x hx ↦ Set.mem_iUnion₂.mpr ⟨V₀, hV₀, hx⟩, fun L hL ↦ ?_⟩
        obtain ⟨V₁, hV₁, hLV₁⟩ := Set.mem_iUnion₂.mp hL
        exact (hC hV₁).2 L hLV₁
      exact ⟨ub, hub_mem, fun V hV x hx ↦ Set.mem_iUnion₂.mpr ⟨V, hV, hx⟩⟩
  obtain ⟨V, hV_mem, hV_max⟩ := zorn_le₀ 𝒮 hchain
  let B : Set (WeakDual ℝ U₀) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hVB_seq : IsSeqClosed (((↑) : B → WeakDual ℝ U₀) ⁻¹' (V : Set (WeakDual ℝ U₀))) := by
    intro Lseq Llim hLseq hLlim
    have hLlim_pt : ∀ x : U₀,
        Tendsto (fun n ↦ (Lseq n : WeakDual ℝ U₀) x) atTop (𝓝 ((Llim : WeakDual ℝ U₀) x)) :=
      fun x ↦ (WeakDual.continuous_eval continuous_subtypeVal x).continuousAt.tendsto.comp hLlim
    let V' : Submodule ℝ (WeakDual ℝ U₀) := V ⊔ Submodule.span ℝ {(Llim : WeakDual ℝ U₀)}
    have hV'_mem : V' ∈ 𝒮 := by
      refine ⟨hV_mem.1.trans le_sup_left, fun M hM ↦ ?_⟩
      obtain ⟨N, hN, K, hK, rfl⟩ := Submodule.mem_sup.mp hM
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hK
      have hseq_gauss : ∀ n : ℕ,
          HasGaussianLaw (fun ω ↦ (N + c • (Lseq n : WeakDual ℝ U₀)) (uSub ω)) P := fun n ↦
        hV_mem.2 _ (V.add_mem hN (V.smul_mem c (hLseq n)))
      let Lc : StrongDual ℝ U₀ := WeakDual.toStrongDual (N + c • (Llim : WeakDual ℝ U₀))
      have hlim_meas : AEMeasurable (fun ω ↦ (N + c • (Llim : WeakDual ℝ U₀)) (uSub ω)) P :=
        Lc.continuous.measurable.comp_aemeasurable huSub_meas.aemeasurable
      refine hasGaussianLaw_of_tendsto_ae hseq_gauss hlim_meas (ae_of_all _ fun ω ↦ ?_)
      simp_rw [← WeakDual.toStrongDual_apply _ (uSub ω)]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, WeakDual.toStrongDual_apply]
      exact tendsto_const_nhds.add ((hLlim_pt (uSub ω)).const_mul c)
    have hle : V' ≤ V := hV_max hV'_mem le_sup_left
    exact hle (le_sup_right (a := V) (Submodule.mem_span_singleton_self _))
  have hV_closed : IsClosed (V : Set (WeakDual ℝ U₀)) :=
    weakDual_isClosed_of_isSeqClosed_closedBall V hVB_seq
  have hV_top : V = ⊤ :=
    weakDual_eq_top_of_isClosed_of_pointSeparating hF hV_closed
      fun i ↦ hV_mem.1 (Submodule.subset_span ⟨i, rfl⟩)
  have huSub_gauss : HasGaussianLaw uSub P := by
    refine ⟨huSub_meas.aemeasurable, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
    have hL_gauss : HasGaussianLaw (L ∘ uSub) P :=
      hV_mem.2 (StrongDual.toWeakDual L) (hV_top ▸ Submodule.mem_top)
    rw [Measure.map_map L.continuous.measurable huSub_meas]
    exact hL_gauss.isGaussian_map
  exact ⟨U₀, uSub, hU₀_closed, inferInstance, huSub_gauss, hu_eq.symm⟩

/-- **Banach-space Gaussianity bridge (without second countability)**: if `u : Ω → U` into an
arbitrary real Banach space `U` is `AEStronglyMeasurable` under `P` and `(i, ω) ↦ F i (u ω)` is a
Gaussian process for a point-separating family `F : ι → StrongDual ℝ U`, then `HasGaussianLaw u P`.
-/
theorem hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable {Ω U ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {u : Ω → U} (hu : AEStronglyMeasurable u P)
    {F : ι → StrongDual ℝ U} (hF : ∀ x : U, (∀ i, F i x = 0) → x = 0)
    (hgp : IsGaussianProcess (fun i ω ↦ F i (u ω)) P) :
    HasGaussianLaw u P := by
  obtain ⟨U₀, uSub, -, -, huSub, hu_eq⟩ :=
    exists_separable_subspace_hasGaussianLaw hu hF hgp
  exact (huSub.map U₀.subtypeL).congr hu_eq

/-- **Banach-space Fernique moments (without second countability)**: under the hypotheses of
`hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable`, `u` belongs to `MemLp u p P` for
every `p ≠ ∞`. -/
theorem memLp_of_isGaussianProcess_of_aestronglyMeasurable {Ω U ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
    [BorelSpace U] {u : Ω → U} (hu : AEStronglyMeasurable u P) {F : ι → StrongDual ℝ U}
    (hF : ∀ x : U, (∀ i, F i x = 0) → x = 0)
    (hgp : IsGaussianProcess (fun i ω ↦ F i (u ω)) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp u p P := by
  obtain ⟨U₀, uSub, hU₀_closed, hU₀_sep, huSub, hu_eq⟩ :=
    exists_separable_subspace_hasGaussianLaw hu hF hgp
  have _ : CompleteSpace U₀ := hU₀_closed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace U₀ := hU₀_sep
  have _ : SecondCountableTopology U₀ := UniformSpace.secondCountable_of_separable U₀
  exact (U₀.subtypeL.comp_memLp' (huSub.memLp hp)).ae_eq hu_eq

/-- **Banach-space Bochner integrability (without second countability)**: under the hypotheses of
`hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable`, `u` is Bochner integrable under `P`.
-/
theorem integrable_of_isGaussianProcess_of_aestronglyMeasurable {Ω U ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace U] [BorelSpace U] {u : Ω → U} (hu : AEStronglyMeasurable u P)
    {F : ι → StrongDual ℝ U} (hF : ∀ x : U, (∀ i, F i x = 0) → x = 0)
    (hgp : IsGaussianProcess (fun i ω ↦ F i (u ω)) P) :
    Integrable u P :=
  memLp_one_iff_integrable.mp
    (memLp_of_isGaussianProcess_of_aestronglyMeasurable hu hF hgp ENNReal.one_ne_top)

end BanachBridge

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Checks -/

section Witnesses

/-- Non-Gaussian sharpness check for the 1D cumulant converse: the symmetric Rademacher law has
all polynomial moments finite, yet fails `∀ r ≥ 3, diagCumulant r id rademacherMeasure = 0` at
`r = 4` (`-2 ≠ 0`), consistent with `¬ HasGaussianLaw id rademacherMeasure`. -/
theorem not_forall_three_le_diagCumulant_eq_zero_rademacherMeasure :
    ¬ (∀ r : ℕ, 3 ≤ r → diagCumulant r id TauCeti.Probability.rademacherMeasure = 0) := by
  intro h
  have h4 := h 4 (by decide)
  rw [diagCumulant_four_id_rademacherMeasure] at h4
  norm_num at h4

/-- Concrete `[Nontrivial]` witness exercising all main converse theorems:
1. the symmetric Rademacher law is non-Gaussian (`not_hasGaussianLaw_rademacherMeasure`) and fails
   vanishing of fourth cumulant (`diagCumulant 4 id rademacherMeasure = -2 ≠ 0`);
2. a correlated bivariate family on `ℝ × ℝ` whose joint cumulants of order `≥ 3` vanish is
   certified jointly Gaussian (`HasGaussianLaw`) and a Gaussian process (`IsGaussianProcess`) via
   the cumulant converse;
3. an affine Gaussian path `u : ℝ × ℝ → C(unitInterval, ℝ)` is certified `HasGaussianLaw` and
   `MemLp u p` (`p ≠ ∞`) via the Banach-space Gaussianity bridge along point evaluations
   `ContinuousMap.evalCLM ℝ t`. -/
private theorem exists_cumulant_gaussian_converse_witness :
    Nontrivial C(unitInterval, ℝ) ∧
      (¬ (∀ r : ℕ, 3 ≤ r → diagCumulant r id TauCeti.Probability.rademacherMeasure = 0)) ∧
      (let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
       let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.1 + p.2
       HasGaussianLaw (fun p i ↦ X i p) P ∧ IsGaussianProcess X P) ∧
      (let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
       let u : ℝ × ℝ → C(unitInterval, ℝ) :=
         fun p ↦ ⟨fun t : unitInterval ↦ p.1 + (t : ℝ) * p.2, by fun_prop⟩
       HasGaussianLaw u P ∧ (∀ p : ℝ≥0∞, p ≠ ∞ → MemLp u p P) ∧ Integrable u P) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h1_mem (k : ℕ) : MemLp (fun p : ℝ × ℝ ↦ p.1) k P :=
    (memLp_id_gaussianReal' k (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (MeasureTheory.measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  have h2_mem (k : ℕ) : MemLp (fun p : ℝ × ℝ ↦ p.2) k P :=
    (memLp_id_gaussianReal' k (ENNReal.natCast_ne_top k)).comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1))
  let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.1 + p.2
  have hX_meas (i : Fin 2) : AEMeasurable (X i) P := by
    fin_cases i <;> simp only [X] <;> fun_prop
  have hX_mem (i : Fin 2) (k : ℕ) : MemLp (X i) k P := by
    fin_cases i
    · simpa [X] using h1_mem k
    · simpa [X, Pi.add_def] using (h1_mem k).add (h2_mem k)
  have hX_cum : ∀ r : ℕ, 3 ≤ r → ∀ idx : Fin r → Fin 2,
      jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0 := by
    intro r hr idx
    let L : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then .fst ℝ ℝ ℝ else .fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ
    have hcomp : (fun p i ↦ X i p) = L ∘ id := by
      ext p i; fin_cases i <;> simp [X, L]
    have hG : HasGaussianLaw (fun p i ↦ X i p) P := by
      rw [hcomp]
      exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
    exact HasGaussianLaw.jointCumulant_eq_zero hG hr idx
  have hX_gauss : HasGaussianLaw (fun p i ↦ X i p) P :=
    hasGaussianLaw_of_forall_three_le_jointCumulant_eq_zero hX_meas hX_mem hX_cum
  have hX_proc : IsGaussianProcess X P :=
    isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero hX_meas hX_mem hX_cum
  let u : ℝ × ℝ → C(unitInterval, ℝ) :=
    fun p ↦ ⟨fun t : unitInterval ↦ p.1 + (t : ℝ) * p.2, by fun_prop⟩
  have hu_cont : Continuous u := by
    have h1 : (u : ℝ × ℝ → C(unitInterval, ℝ)) =
        fun p ↦ p.1 • 1 + p.2 • ⟨Subtype.val, continuous_subtypeVal⟩ := by
      ext p t; simp [u, mul_comm]
    rw [h1]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hu_meas : AEStronglyMeasurable u P := hu_cont.aestronglyMeasurable
  let F : unitInterval → StrongDual ℝ C(unitInterval, ℝ) := fun t ↦ ContinuousMap.evalCLM ℝ t
  have hF_sep : ∀ f : C(unitInterval, ℝ), (∀ t, F t f = 0) → f = 0 := fun f hf ↦ by
    ext t; exact hf t
  have hgp_u : IsGaussianProcess (fun t p ↦ F t (u p)) P := by
    refine isGaussianProcess_of_forall_three_le_jointCumulant_eq_zero
      (fun t ↦ by
        have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 + (t : ℝ) * p.2) :=
          measurable_fst.add (measurable_const.mul measurable_snd)
        simpa [F, u] using hm.aemeasurable)
      (fun t k ↦ by
        simpa [F, u, Pi.add_def] using (h1_mem k).add ((h2_mem k).const_mul (t : ℝ)))
      fun r hr idx ↦ ?_
    have hgauss_fin : HasGaussianLaw (fun p : ℝ × ℝ ↦ fun k : Fin r ↦ F (idx k) (u p)) P := by
      let L : (ℝ × ℝ) →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.pi fun k ↦
        ContinuousLinearMap.fst ℝ ℝ ℝ + ((idx k : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hcomp : (fun p : ℝ × ℝ ↦ fun k : Fin r ↦ F (idx k) (u p)) = L ∘ id := by
        ext p k; simp [F, u, L]
      rw [hcomp]
      exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
    exact HasGaussianLaw.jointCumulant_eq_zero hgauss_fin hr id
  have hu_gauss : HasGaussianLaw u P :=
    hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u
  have hu_memLp : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp u p P := fun _ hp ↦
    memLp_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u hp
  have hu_int : Integrable u P :=
    integrable_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u
  refine ⟨⟨⟨0, 1, fun h ↦ by simpa using DFunLike.congr_fun h 0⟩⟩,
    not_forall_three_le_diagCumulant_eq_zero_rademacherMeasure,
    ⟨hX_gauss, hX_proc⟩, ⟨hu_gauss, hu_memLp, hu_int⟩⟩

/-- Concrete non-separable Banach-space Gaussian witness: on `lp (fun _ : ℝ ↦ ℝ) 2` (equipped
with its Borel σ-algebra), `¬ SecondCountableTopology` holds, yet the Gaussian process bridge
certifies `HasGaussianLaw`, `MemLp _ p` (`p ≠ ∞`), and `Integrable` for a nondegenerate Gaussian
vector supported on a coordinate ray. -/
private theorem exists_nonseparable_lp_gaussian_witness :
    let U := lp (fun _ : ℝ ↦ ℝ) 2
    let _ : MeasurableSpace U := borel U
    let _ : BorelSpace U := ⟨rfl⟩
    let P : Measure ℝ := gaussianReal 0 1
    let u : ℝ → U := fun x ↦ x • lp.single 2 (0 : ℝ) 1
    Nontrivial U ∧ ¬ SecondCountableTopology U ∧
      HasGaussianLaw u P ∧ (∀ p : ℝ≥0∞, p ≠ ∞ → MemLp u p P) ∧ Integrable u P := by
  let U := lp (fun _ : ℝ ↦ ℝ) 2
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let P : Measure ℝ := gaussianReal 0 1
  let u : ℝ → U := fun x ↦ x • lp.single 2 (0 : ℝ) 1
  have hnot_sep : ¬ TopologicalSpace.SeparableSpace U := by
    intro hsep
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense U
    let e : ℝ → U := fun t ↦ lp.single 2 t (1 : ℝ)
    have hball_ne (t : ℝ) : (Metric.ball (e t) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (e t) (1 / 2)) Metric.isOpen_ball
        ⟨e t, Metric.mem_ball_self (by norm_num)⟩
    choose d hd_mem using hball_ne
    have hd_inj : Function.Injective d := fun t s hts ↦ by
      by_contra hne
      have hdist_ge : (1 : ℝ) ≤ dist (e t) (e s) := by
        rw [dist_eq_norm]
        have h1 : ‖(e t - e s) t‖ ≤ ‖e t - e s‖ :=
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (e t - e s) t
        have heval : (e t - e s) t = 1 := by
          dsimp only [e]
          rw [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_single, lp.coeFn_single,
            Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero]
        simpa [heval] using h1
      have hdt := Metric.mem_ball.mp (hd_mem t).1
      have hds := Metric.mem_ball.mp (hd_mem s).1
      rw [hts] at hdt
      have htri : dist (e t) (e s) ≤ dist (e t) (d s) + dist (d s) (e s) := dist_triangle _ _ _
      rw [dist_comm (e t) (d s)] at htri
      linarith
    have hcount_D : Countable D := hD_count.to_subtype
    have hcount_R : Countable ℝ :=
      Function.Injective.countable (f := fun t : ℝ ↦ (⟨d t, (hd_mem t).2⟩ : D))
        fun t s h ↦ hd_inj (congrArg Subtype.val h)
    exact not_countable hcount_R
  have hnot_sc : ¬ SecondCountableTopology U := fun hsc ↦
    hnot_sep inferInstance
  have hu_cont : Continuous u := continuous_id.smul continuous_const
  have hu_meas : AEStronglyMeasurable u P := hu_cont.aestronglyMeasurable
  let F : ℝ → StrongDual ℝ U := fun t ↦ lp.evalCLM ℝ (fun _ : ℝ ↦ ℝ) 2 t
  have hF_sep : ∀ x : U, (∀ t, F t x = 0) → x = 0 := fun x hx ↦
    lp.ext (funext fun t ↦ hx t)
  have hgp_u : IsGaussianProcess (fun t x ↦ F t (u x)) P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t : I ↦
      if t.val = 0 then ContinuousLinearMap.id ℝ ℝ else 0
    have hcomp : (fun x ↦ I.restrict (fun t ↦ F t (u x))) = L ∘ id := by
      ext x t
      simp only [Finset.restrict_def, Function.comp_apply, id_eq, L, ContinuousLinearMap.pi_apply]
      have heval_u (r : ℝ) : F r (u x) = x * (Pi.single (0 : ℝ) (1 : ℝ) : ℝ → ℝ) r := by
        change (lp.evalₗ (fun _ : ℝ ↦ ℝ) 2 r) (x • lp.single 2 (0 : ℝ) 1) = _
        rw [lp.evalₗ_apply, FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, smul_eq_mul]
      rw [heval_u]
      by_cases ht : t.val = 0
      · simp [ht]
      · simp [ht]
    rw [hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
  refine ⟨⟨⟨0, lp.single 2 (0 : ℝ) 1, fun h ↦ by
      have h0 := congrArg (fun x : lp (fun _ : ℝ ↦ ℝ) 2 ↦ x 0) h
      simp at h0⟩⟩,
    hnot_sc,
    hasGaussianLaw_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u,
    fun _ hp ↦ memLp_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u hp,
    integrable_of_isGaussianProcess_of_aestronglyMeasurable hu_meas hF_sep hgp_u⟩

end Witnesses

end PaperLib.ProbabilityTheory
