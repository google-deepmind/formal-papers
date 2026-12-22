module

public import PaperLib.Probability.FunctionalLimit.Modulus
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Holder

/-!
# Weak Convergence, Tightness, and Affine-Drift Slutsky on `C(ℝ, ℝ)`

This module develops reusable path-space weak convergence, tightness, multivariate Gaussian
convergence, affine-drift continuous mapping, and conditional-independence product tools on the
Polish Fréchet space `C(ℝ, ℝ)` of continuous real-valued functions on the real line equipped with
the compact-open topology:

1. **Polish structure and compact-interval restrictions on `C(ℝ, ℝ)`**:
   `ContinuousMap.instPolishSpaceReal` equips `C(ℝ, ℝ)` with `PolishSpace`;
   `ContinuousMap.restrictIcc a b : C(ℝ, ℝ) → C(Set.Icc a b, ℝ)` restricts paths to `[a, b]`
   continuously and Borel-measurably; and
   `ContinuousMap.tendsto_iff_forall_tendstoUniformlyOn_Icc` characterizes convergence in
   `C(ℝ, ℝ)` as uniform convergence on every symmetric compact interval `[-M, M]`.
2. **Compact-exhaustion tightness on `C(ℝ, ℝ)`**:
   `MeasureTheory.isTightMeasureSet_continuousMap_real_iff_forall_restrictIcc` characterizes
   tightness of a family of Borel measures on `C(ℝ, ℝ)` by tightness of its restrictions to
   `C(Set.Icc (-(M : ℝ)) M, ℝ)` for every `M : ℕ`.
3. **Kolmogorov–Chentsov tightness criteria**:
   `MeasureTheory.isTightMeasureSet_continuousMap_Icc_of_moment_bound` (with arbitrary-basepoint
   and Bochner-integral variants) proves tightness on `C(Set.Icc a b, ℝ)` for arbitrary measures
   `P i : Measure (Ω i)` (not restricted to probability measures) from basepoint tightness and
   uniform power-moment increment bounds `∫ |W_i(s) - W_i(t)|^β ∂P_i ≤ K |s - t|^γ` (`β > 0`,
   `γ > 1`), lifting via compact exhaustion to
   `MeasureTheory.isTightMeasureSet_continuousMap_real_of_moment_bound` and
   `MeasureTheory.isTightMeasureSet_continuousMap_real_image_of_moment_bound` on `C(ℝ, ℝ)`.
4. **Prokhorov–Billingsley weak convergence on `C(ℝ, ℝ)` along countably generated filters**:
   `MeasureTheory.ProbabilityMeasure.tendsto_continuousMap_real_of_isTight_of_fdd` deduces weak
   convergence along any countably generated filter `l` (including `atTop : Filter ℝ`) from
   tightness on an `l`-eventually large set `S ∈ l` and finite-dimensional convergence.
5. **Multivariate centered Gaussian FDD convergence**:
   `ProbabilityTheory.tendsto_gaussian_finset_of_tendsto_covariance` proves weak convergence of
   centered finite-dimensional Gaussian vectors along any countably generated filter from
   entrywise convergence of covariances.
6. **Continuous affine-drift composition and conditional independence factorization**:
   `ContinuousMap.continuous_affineDrift` and
   `MeasureTheory.ProbabilityMeasure.tendsto_affineDrift_continuousMap_real` prove weak stability
   of `(x, w) ↦ w + x • g_i + d_i` on `C(ℝ, ℝ)`;
   `ProbabilityTheory.map_prod_cond_of_indepFun` (and its `ProbabilityMeasure` form) factorizes
   the joint conditional law of independent random variables `(U, V)` given `U ∈ A`.
7. **Examples and counterexamples**:
   a concrete convergent Gaussian family on `C(ℝ, ℝ)` verified via
   `tendsto_continuousMap_real_of_isTight_of_fdd`, and an escaping constant-path example showing
   that unbounded paths are not tight in `C(ℝ, ℝ)`.

## Main declarations

* `ContinuousMap.instPolishSpaceReal`, `ContinuousMap.restrictIcc`,
  `ContinuousMap.restrictIcc_def`, `ContinuousMap.restrictIcc_apply`,
  `ContinuousMap.continuous_restrictIcc`, `ContinuousMap.measurable_restrictIcc`,
  `ContinuousMap.tendsto_iff_forall_tendstoUniformlyOn_Icc`.
* `MeasureTheory.isTightMeasureSet_continuousMap_real_iff_forall_restrictIcc`.
* `MeasureTheory.isTightMeasureSet_continuousMap_Icc_of_moment_bound`,
  `MeasureTheory.isTightMeasureSet_continuousMap_Icc_of_moment_bound_at`,
  `MeasureTheory.isTightMeasureSet_continuousMap_Icc_of_integral_moment_bound`,
  `MeasureTheory.isTightMeasureSet_continuousMap_real_image_of_moment_bound`,
  `MeasureTheory.isTightMeasureSet_continuousMap_real_of_moment_bound`,
  `MeasureTheory.isTightMeasureSet_continuousMap_real_image_of_integral_moment_bound`,
  `MeasureTheory.isTightMeasureSet_continuousMap_real_of_integral_moment_bound`.
* `MeasureTheory.ProbabilityMeasure.tendsto_continuousMap_real_of_isTight_of_fdd`.
* `ProbabilityTheory.tendsto_gaussian_finset_of_tendsto_covariance`,
  `ProbabilityTheory.tendsto_gaussian_finset_of_eventually_tendsto_covariance`.
* `ContinuousMap.continuous_affineDrift`,
  `MeasureTheory.ProbabilityMeasure.tendsto_affineDrift_continuousMap_real`.
* `ProbabilityTheory.map_prod_cond_of_indepFun`,
  `ProbabilityTheory.map_prod_cond_toProbabilityMeasure_of_indepFun`.
* `MeasureTheory.ProbabilityMeasure.exists_tendsto_gaussian_continuousMap_real`,
  `MeasureTheory.not_isTightMeasureSet_dirac_const_real`.

## References

* Arijit Chakrabarty, Manish Pandey, Sukrit Chakraborty, *Length of stationary Gaussian
  excursions*, arXiv:2111.13206 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Polish space structure and compact-interval restriction on `C(ℝ, ℝ)` -/

namespace ContinuousMap

/-- `C(ℝ, ℝ)` with the compact-open topology is a Polish space. -/
instance instPolishSpaceReal : PolishSpace C(ℝ, ℝ) := by
  have : CompleteSpace C(ℝ, ℝ) := inferInstance
  have : MetrizableSpace C(ℝ, ℝ) := inferInstance
  have : SecondCountableTopology C(ℝ, ℝ) := inferInstance
  let := UniformSpace.metricSpace C(ℝ, ℝ)
  infer_instance

/-- Restriction of a continuous function on `ℝ` to the closed interval `Set.Icc a b`. -/
def restrictIcc (a b : ℝ) (f : C(ℝ, ℝ)) : C(Set.Icc a b, ℝ) :=
  f.restrict (Set.Icc a b)

/-- Definitional expansion of `ContinuousMap.restrictIcc`. -/
theorem restrictIcc_def (a b : ℝ) (f : C(ℝ, ℝ)) :
    restrictIcc a b f = f.restrict (Set.Icc a b) := by
  rfl

/-- Pointwise evaluation of `ContinuousMap.restrictIcc`. -/
@[simp, grind =]
theorem restrictIcc_apply (a b : ℝ) (f : C(ℝ, ℝ)) (t : Set.Icc a b) :
    restrictIcc a b f t = f t := by
  rfl

/-- `ContinuousMap.restrictIcc a b : C(ℝ, ℝ) → C(Set.Icc a b, ℝ)` is continuous with respect to
the compact-open topologies. -/
@[continuity, fun_prop]
theorem continuous_restrictIcc (a b : ℝ) : Continuous (restrictIcc a b) := by
  change Continuous fun f : C(ℝ, ℝ) ↦ f.comp ⟨Subtype.val, continuous_subtypeVal⟩
  exact ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtypeVal⟩

/-- `ContinuousMap.restrictIcc a b : C(ℝ, ℝ) → C(Set.Icc a b, ℝ)` is Borel-measurable. -/
@[fun_prop]
theorem measurable_restrictIcc (a b : ℝ) : Measurable (restrictIcc a b) :=
  (continuous_restrictIcc a b).measurable

/-- Convergence of a filter of functions in `C(ℝ, ℝ)` (with the compact-open topology) is
equivalent to uniform convergence on every symmetric compact interval `[-M, M]`. -/
theorem tendsto_iff_forall_tendstoUniformlyOn_Icc {ι : Type*} {l : Filter ι}
    {f : ι → C(ℝ, ℝ)} {f₀ : C(ℝ, ℝ)} :
    Tendsto f l (𝓝 f₀) ↔
      ∀ M : ℝ, TendstoUniformlyOn (fun i t ↦ f i t) f₀ l (Set.Icc (-M) M) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  refine ⟨fun h M ↦ h (Set.Icc (-M) M) isCompact_Icc, fun h K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine (h (max R 0)).mono fun x hx ↦ ?_
  have hxR : |x| ≤ R := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR hx)
  have hM : |x| ≤ max R 0 := hxR.trans (le_max_left R 0)
  exact abs_le.mp hM

end ContinuousMap

/-! ### 2. Compact-exhaustion tightness on `C(ℝ, ℝ)` -/

namespace MeasureTheory

/-- **Compact-exhaustion tightness characterization on `C(ℝ, ℝ)`**: a family `S` of Borel measures
on `C(ℝ, ℝ)` is tight if and only if for every `M : ℕ`, the family of restricted laws under
`ContinuousMap.restrictIcc (-(M : ℝ)) M` is tight on `C(Set.Icc (-(M : ℝ)) M, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_real_iff_forall_restrictIcc
    {S : Set (Measure C(ℝ, ℝ))} :
    IsTightMeasureSet S ↔
      ∀ M : ℕ, IsTightMeasureSet
        ((fun P : Measure C(ℝ, ℝ) ↦ P.map (ContinuousMap.restrictIcc (-(M : ℝ)) M)) '' S) := by
  refine ⟨fun hS M ↦ hS.map (ContinuousMap.continuous_restrictIcc (-(M : ℝ)) M), fun hM ↦ ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hpick : ∀ M : ℕ, ∃ K : Set C(Set.Icc (-(M : ℝ)) M, ℝ), IsCompact K ∧
      ∀ P ∈ S, P.map (ContinuousMap.restrictIcc (-(M : ℝ)) M) Kᶜ ≤ (δ M : ℝ≥0∞) := fun M ↦ by
    obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hM M)
      (δ M : ℝ≥0∞) (by exact_mod_cast hδ_pos M)
    exact ⟨K, hK, fun P hP ↦ hKS _ ⟨P, hP, rfl⟩⟩
  choose K hK_comp hK_tail using hpick
  let A : Set C(ℝ, ℝ) := ⋂ M : ℕ, ContinuousMap.restrictIcc (-(M : ℝ)) M ⁻¹' K M
  have hA_closed : IsClosed A :=
    isClosed_iInter fun M ↦ (hK_comp M).isClosed.preimage (ContinuousMap.continuous_restrictIcc _ _)
  have hA_equi : Equicontinuous (fun f : A ↦ ⇑(f : C(ℝ, ℝ))) := by
    intro t
    obtain ⟨M, hM_gt⟩ := exists_nat_gt |t|
    have ht_Ioo : t ∈ Set.Ioo (-(M : ℝ)) M := abs_lt.mp hM_gt
    have ht_Icc : t ∈ Set.Icc (-(M : ℝ)) M := Set.Ioo_subset_Icc_self ht_Ioo
    have hK_equi := (hK_comp M).equicontinuous ⟨t, ht_Icc⟩
    intro U hU
    have hnhds : ∀ᶠ x : Set.Icc (-(M : ℝ)) M in 𝓝 ⟨t, ht_Icc⟩,
        ∀ g : K M, (g.val ⟨t, ht_Icc⟩, g.val x) ∈ U := hK_equi U hU
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hnhds
    obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds.exists_mem
    filter_upwards [Filter.inter_mem hV_nhds (isOpen_Ioo.mem_nhds ht_Ioo)] with x ⟨hxV, hxIoo⟩
    rintro ⟨f, hfA⟩
    have hfM : ContinuousMap.restrictIcc (-(M : ℝ)) M f ∈ K M := Set.mem_iInter.mp hfA M
    have hx_Icc : x ∈ Set.Icc (-(M : ℝ)) M := Set.Ioo_subset_Icc_self hxIoo
    exact hV_sub x hxV ⟨x, hx_Icc⟩ rfl ⟨ContinuousMap.restrictIcc (-(M : ℝ)) M f, hfM⟩
  have hA_tb : ∀ t ∈ (Set.univ : Set ℝ), TotallyBounded ((fun f : C(ℝ, ℝ) ↦ f t) '' A) := by
    intro t _
    obtain ⟨M, hM_gt⟩ := exists_nat_gt |t|
    have ht_Icc : t ∈ Set.Icc (-(M : ℝ)) M := Set.Ioo_subset_Icc_self (abs_lt.mp hM_gt)
    refine ((hK_comp M).image (continuous_eval_const ⟨t, ht_Icc⟩)).totallyBounded.subset ?_
    rintro _ ⟨f, hfA, rfl⟩
    exact ⟨ContinuousMap.restrictIcc (-(M : ℝ)) M f, Set.mem_iInter.mp hfA M, rfl⟩
  have hA_comp : IsCompact A := by
    have hcl := ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ
      hA_equi hA_tb
    rwa [hA_closed.closure_eq] at hcl
  refine ⟨A, hA_comp, fun P hP ↦ ?_⟩
  have hcompl : Aᶜ = ⋃ M : ℕ, ContinuousMap.restrictIcc (-(M : ℝ)) M ⁻¹' (K M)ᶜ := by
    simp [A, Set.compl_iInter, Set.preimage_compl]
  rw [hcompl]
  refine (measure_iUnion_le _).trans ?_
  refine (tsum_le_tsum fun M ↦ ?_).trans hδ_sum.le
  rw [← Measure.map_apply (ContinuousMap.measurable_restrictIcc (-(M : ℝ)) M)
    (hK_comp M).isClosed.measurableSet.compl]
  exact hK_tail M P hP

end MeasureTheory

/-! ### 3. Kolmogorov–Chentsov tightness criteria on `C(Set.Icc a b, ℝ)` and `C(ℝ, ℝ)` -/

namespace MeasureTheory

section KolmogorovTightness

private lemma holder_from_dyadic_adjacent {a b C₀ : ℝ} {θ : ℝ≥0} (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hθ : 0 < θ) (γ : C(Set.Icc a b, ℝ))
    (hadj : ∀ (n : ℕ) (k : ℕ) (hk : k < 2 ^ n),
      |γ (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) -
        γ (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)| ≤
        C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ))) :
    ∀ s t : Set.Icc a b,
      dist (γ s) (γ t) ≤
        2 * (2 : ℝ) ^ (θ : ℝ) / (1 - (2 : ℝ) ^ (-(θ : ℝ))) * C₀ * (b - a) ^ (-(θ : ℝ)) *
          dist s t ^ (θ : ℝ) := by
  have hθ_pos : (0 : ℝ) < θ := hθ
  have hL : 0 < b - a := sub_pos.mpr hab
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(θ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ_pos))
  set K : ℝ := 2 * (2 : ℝ) ^ (θ : ℝ) / (1 - (2 : ℝ) ^ (-(θ : ℝ))) * C₀ * (b - a) ^ (-(θ : ℝ))
  have hK_nonneg : 0 ≤ K := by positivity
  have hdyad : ∀ s ∈ dyadicGridSet a b, ∀ t ∈ dyadicGridSet a b,
      dist (γ s) (γ t) ≤ K * dist s t ^ (θ : ℝ) := by
    intro s hs t ht
    have hst : dist s t ≤ (2⁻¹ : ℝ) ^ (0 : ℕ) * (b - a) := by
      rw [pow_zero, one_mul, Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
    exact dist_le_of_dyadicPoint_bound_short hab hC₀ hθ (n₀ := 0)
      (fun n _ k hk ↦ by simpa only [Real.dist_eq] using hadj n k hk) hs ht hst
  have hholder_on : HolderOnWith K.toNNReal θ γ (dyadicGridSet a b) :=
    HolderOnWith.of_dist_le fun s hs t ht ↦ by
      rw [Real.coe_toNNReal K hK_nonneg]
      exact hdyad s hs t ht
  obtain ⟨g, hg_holder, hEqOn⟩ := hholder_on.extend_of_dense (dense_dyadicGridSet hab.le)
  have hg_eq : g = γ :=
    (hg_holder.continuous hθ).ext_on (dense_dyadicGridSet hab.le) γ.continuous hEqOn.symm
  intro s t
  have hdist := hg_holder.dist_le s t
  rw [hg_eq, Real.coe_toNNReal K hK_nonneg] at hdist
  exact hdist

private lemma lintegral_dyadic_bad_event_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b β γ K A : ℝ} {θ : ℝ≥0} (hab : a < b) (hβ : 0 < β)
    (hK : 0 ≤ K) (hA : 0 < A) (hθ_lt : (θ : ℝ) * β < γ - 1)
    {W : Ω → C(Set.Icc a b, ℝ)} (hW : AEMeasurable W P)
    (hmom : ∀ s t : Set.Icc a b,
      ∫⁻ ω, ENNReal.ofReal (|W ω s - W ω t| ^ β) ∂P ≤
        ENNReal.ofReal (K * |(s : ℝ) - (t : ℝ)| ^ γ)) :
    P {ω | ∃ (n : ℕ) (k : ℕ) (hk : k < 2 ^ n),
        A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) <
          |W ω (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) -
            W ω (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)|} ≤
      ENNReal.ofReal (K * (b - a) ^ γ / A ^ β /
        (1 - (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β))) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hexp : 0 < γ - 1 - (θ : ℝ) * β := by linarith
  set r : ℝ := (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt_one
  set C : ℝ := K * (b - a) ^ γ / A ^ β
  have hC_nonneg : 0 ≤ C := by positivity
  have hsub_outer :
      {ω | ∃ (n : ℕ) (k : ℕ) (hk : k < 2 ^ n),
        A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) <
          |W ω (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) -
            W ω (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)|} ⊆
      ⋃ n : ℕ, ⋃ k : Fin (2 ^ n),
        {ω | A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) ≤
          |W ω (TauCeti.dyadicPoint hab.le n ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) -
            W ω (TauCeti.dyadicPoint hab.le n ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)|} := by
    rintro ω ⟨n, k, hk, hlt⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hlt.le⟩⟩
  refine (measure_mono hsub_outer).trans ((measure_iUnion_le _).trans ?_)
  have hlevel (n : ℕ) :
      P (⋃ k : Fin (2 ^ n),
        {ω | A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) ≤
          |W ω (TauCeti.dyadicPoint hab.le n ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) -
            W ω (TauCeti.dyadicPoint hab.le n ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)|}) ≤
        ENNReal.ofReal (C * r ^ n) := by
    refine (measure_iUnion_fintype_le P _).trans ?_
    have hterm (k : Fin (2 ^ n)) :
        P {ω | A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) ≤
          |W ω (TauCeti.dyadicPoint hab.le n ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) -
            W ω (TauCeti.dyadicPoint hab.le n ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)|} ≤
          ENNReal.ofReal (C * ((2⁻¹ : ℝ) ^ n) * r ^ n) := by
      set s₁ := TauCeti.dyadicPoint hab.le n ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
      set s₀ := TauCeti.dyadicPoint hab.le n ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
      set t : ℝ := A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ))
      have ht_pos : 0 < t := by positivity
      have htb_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos β
      have hsub_pow : {ω | t ≤ |W ω s₁ - W ω s₀|} ⊆
          {ω | ENNReal.ofReal (t ^ β) ≤ ENNReal.ofReal (|W ω s₁ - W ω s₀| ^ β)} := by
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht_pos.le hω hβ.le)
      have hmeas_fn : AEMeasurable (fun ω ↦ ENNReal.ofReal (|W ω s₁ - W ω s₀| ^ β)) P := by
        have h1 : AEMeasurable (fun ω ↦ W ω s₁) P :=
          (ContinuousMap.measurable_eval s₁).comp_aemeasurable hW
        have h0 : AEMeasurable (fun ω ↦ W ω s₀) P :=
          (ContinuousMap.measurable_eval s₀).comp_aemeasurable hW
        exact ((continuous_abs.measurable.comp_aemeasurable (h1.sub h0)).pow_const β).ennreal_ofReal
      have hmarkov := meas_ge_le_lintegral_div hmeas_fn
        (ENNReal.ofReal_pos.mpr htb_pos).ne' ENNReal.ofReal_ne_top
      have hdist_s : |(s₁ : ℝ) - (s₀ : ℝ)| = (2⁻¹ : ℝ) ^ n * (b - a) := by
        simp only [s₁, s₀, TauCeti.coe_dyadicPoint]
        rw [TauCeti.dyadicNode_succ, add_sub_cancel_left, abs_of_pos (by positivity), inv_pow]
        ring
      refine (measure_mono hsub_pow).trans (hmarkov.trans ?_)
      refine (ENNReal.div_le_div_right (hmom s₁ s₀) _).trans ?_
      rw [hdist_s, ← ENNReal.ofReal_div_of_pos htb_pos]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hpow1 : ((2⁻¹ : ℝ) ^ n * (b - a)) ^ γ =
          (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) * (b - a) ^ γ := by
        rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_natCast (2⁻¹ : ℝ) n,
          ← Real.rpow_mul (by norm_num)]
      have hpow2 : t ^ β = A ^ β * (2⁻¹ : ℝ) ^ ((n : ℝ) * ((θ : ℝ) * β)) := by
        simp only [t]
        rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (by norm_num), mul_assoc]
      have hpow3 : ((2⁻¹ : ℝ) ^ n) * r ^ n =
          (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ - (θ : ℝ) * β)) := by
        simp only [r]
        rw [← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ _) n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2⁻¹)]
        congr 1; ring
      have hpow4 : (2⁻¹ : ℝ) ^ ((n : ℝ) * γ) / (2⁻¹ : ℝ) ^ ((n : ℝ) * ((θ : ℝ) * β)) =
          (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ - (θ : ℝ) * β)) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2⁻¹)]
        congr 1; ring
      rw [hpow1, hpow2, mul_assoc C, hpow3, ← hpow4]
      simp only [C]
      ring
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast (2 ^ n), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    have h2 : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc
      (2 : ℝ) ^ n * (C * (2⁻¹ : ℝ) ^ n * r ^ n) = C * ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n) * r ^ n := by
        ring
      _ = C * r ^ n := by rw [h2, mul_one]
  refine (tsum_le_tsum hlevel).trans ?_
  have hsum : HasSum (fun n : ℕ ↦ C * r ^ n) (C / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left C
  have htsum_eq : (∑' n : ℕ, ENNReal.ofReal (C * r ^ n)) = ENNReal.ofReal (C / (1 - r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC_nonneg (pow_nonneg hr_nonneg n))
      hsum.summable, hsum.tsum_eq]
  rw [htsum_eq]

/-- **Kolmogorov–Chentsov tightness criterion on `C(Set.Icc a b, ℝ)`** (arbitrary basepoint
`t₀ ∈ Set.Icc a b`, arbitrary measures `P i : Measure (Ω i)`): a family of measurable maps
`W i : Ω i → C(Set.Icc a b, ℝ)` (`a < b`) with tight pushforward marginals at `t₀` and a uniform
power-moment increment bound `∫⁻ |W i ω s - W i ω t| ^ β ∂(P i) ≤ K * |s - t| ^ γ` (`β > 0`,
`γ > 1`, `K ≥ 0`) has a tight family of pushforward measures on `C(Set.Icc a b, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_Icc_of_moment_bound_at
    {a b β γ K : ℝ} (hab : a < b) (hβ : 0 < β) (hγ : 1 < γ) (hK : 0 ≤ K)
    (t₀ : Set.Icc a b)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(Set.Icc a b, ℝ)}
    (hW_meas : ∀ i, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ W i ω t₀)))
    (hmom : ∀ i (s t : Set.Icc a b),
      ∫⁻ ω, ENNReal.ofReal (|W i ω s - W i ω t| ^ β) ∂(P i) ≤
        ENNReal.ofReal (K * |(s : ℝ) - (t : ℝ)| ^ γ)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (W i)) := by
  have hθ_pos_real : 0 < (γ - 1) / (2 * β) := div_pos (sub_pos.mpr hγ) (mul_pos two_pos hβ)
  let θ : ℝ≥0 := ⟨(γ - 1) / (2 * β), hθ_pos_real.le⟩
  have hθ_pos : (0 : ℝ) < θ := hθ_pos_real
  have hθ_nnpos : 0 < θ := hθ_pos_real
  have hθ_lt : (θ : ℝ) * β < γ - 1 := by
    have hEq : (θ : ℝ) * β = (γ - 1) / 2 := by
      change ((γ - 1) / (2 * β)) * β = (γ - 1) / 2
      field_simp [hβ.ne']
    linarith
  have hL : 0 < b - a := sub_pos.mpr hab
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(θ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hθ_pos))
  have h1r : 0 < 1 - (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  set C_hold : ℝ := 2 * (2 : ℝ) ^ (θ : ℝ) / (1 - (2 : ℝ) ^ (-(θ : ℝ))) * (b - a) ^ (-(θ : ℝ))
  have hC_hold_pos : 0 < C_hold := by positivity
  set C_prob : ℝ := K * (b - a) ^ γ / (1 - (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β))
  have hC_prob_nonneg : 0 ≤ C_prob := by positivity
  have hmod : ∀ η > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ Q ∈ Set.range (fun i ↦ (P i).map (W i)),
        Q {f : C(Set.Icc a b, ℝ) | η ≤ f.modulusOfContinuity δ} ≤ ε := by
    intro η hη ε hε
    have hε_real : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨r, hr_pos, hr_le⟩ := hε_real
    set A : ℝ := ((C_prob / r) + 1) ^ β⁻¹
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
    have hAb : A ^ β = C_prob / r + 1 := by
      simp only [A]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
    have hprob_le : ENNReal.ofReal (K * (b - a) ^ γ / A ^ β /
        (1 - (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β))) ≤ ε := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans hr_le
      have hEq : K * (b - a) ^ γ / A ^ β / (1 - (2⁻¹ : ℝ) ^ (γ - 1 - (θ : ℝ) * β)) =
          C_prob / A ^ β := by
        simp only [C_prob]; ring
      rw [hEq, hAb, div_le_iff₀ (by positivity)]
      have h1 : C_prob = (C_prob / r) * r := by field_simp [hr_pos.ne']
      nlinarith
    set δ : ℝ := (η / (2 * C_hold * A)) ^ (θ : ℝ)⁻¹
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ_pos, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hmeas_mod : MeasurableSet {f : C(Set.Icc a b, ℝ) | η ≤ f.modulusOfContinuity δ} :=
      isClosed_le continuous_const (ContinuousMap.continuous_modulusOfContinuity δ) |>.measurableSet
    rw [Measure.map_apply_of_aemeasurable (hW_meas i) hmeas_mod]
    have hsub : W i ⁻¹' {f : C(Set.Icc a b, ℝ) | η ≤ f.modulusOfContinuity δ} ⊆
        {ω | ∃ (n : ℕ) (k : ℕ) (hk : k < 2 ^ n),
          A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) <
            |W i ω (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) -
              W i ω (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)|} := by
      intro ω hω
      by_contra hnot
      have hnot' : ∀ (n : ℕ) (k : ℕ) (hk : k < 2 ^ n),
          |W i ω (TauCeti.dyadicPoint hab.le n ⟨k + 1, Nat.succ_lt_succ hk⟩) -
            W i ω (TauCeti.dyadicPoint hab.le n ⟨k, Nat.lt_succ_of_lt hk⟩)| ≤
            A * (2⁻¹ : ℝ) ^ ((n : ℝ) * (θ : ℝ)) := fun n k hk ↦
        le_of_not_gt fun hgt ↦ hnot ⟨n, k, hk, hgt⟩
      have hhold := holder_from_dyadic_adjacent hab hA_pos.le hθ_nnpos (W i ω) hnot'
      have hmod_le : (W i ω).modulusOfContinuity δ ≤ C_hold * A * δ ^ (θ : ℝ) := by
        refine ((W i ω).modulusOfContinuity_le_iff hδ_pos.le (by positivity)).mpr fun s t hst ↦ ?_
        calc
          dist (W i ω s) (W i ω t)
              ≤ 2 * (2 : ℝ) ^ (θ : ℝ) / (1 - (2 : ℝ) ^ (-(θ : ℝ))) * A * (b - a) ^ (-(θ : ℝ)) *
                  dist s t ^ (θ : ℝ) := hhold s t
          _ = C_hold * A * dist s t ^ (θ : ℝ) := by simp only [C_hold]; ring
          _ ≤ C_hold * A * δ ^ (θ : ℝ) := by
            gcongr
      have hδθ : δ ^ (θ : ℝ) = η / (2 * C_hold * A) := by
        simp only [δ]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ_pos.ne', Real.rpow_one]
      have hlt : C_hold * A * δ ^ (θ : ℝ) < η := by
        rw [hδθ]
        have hEq : C_hold * A * (η / (2 * C_hold * A)) = η / 2 := by
          field_simp [hC_hold_pos.ne', hA_pos.ne']
        linarith
      exact hlt.not_ge ((show η ≤ (W i ω).modulusOfContinuity δ from hω).trans hmod_le)
    exact (measure_mono hsub).trans
      ((lintegral_dyadic_bad_event_bound hab hβ hK hA_pos hθ_lt (hW_meas i)
        (hmom i)).trans hprob_le)
  rw [isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus hab.le]
  refine ⟨?_, hmod⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K₀, hK₀_comp, hK₀_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h0_tight (ε / 2) hε2
  obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨δ, hδ_pos, hδ_tail⟩ := hmod 1 zero_lt_one (ε / 2) hε2
  let N : ℕ := ⌊(b - a) / δ⌋₊ + 1
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  refine ⟨Metric.closedBall (0 : ℝ) ((N : ℝ) + R₀), isCompact_closedBall (0 : ℝ) _, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  dsimp only
  have hmeas_a₀ : Measurable (fun f : C(Set.Icc a b, ℝ) ↦ f a₀) :=
    ContinuousMap.measurable_eval a₀
  have hmeas_t₀ : Measurable (fun f : C(Set.Icc a b, ℝ) ↦ f t₀) :=
    ContinuousMap.measurable_eval t₀
  rw [Measure.map_apply hmeas_a₀ isClosed_closedBall.measurableSet.compl,
    Measure.map_apply_of_aemeasurable (hW_meas i)
      (hmeas_a₀ isClosed_closedBall.measurableSet.compl)]
  have hsub : (fun ω ↦ W i ω a₀) ⁻¹' (Metric.closedBall (0 : ℝ) ((N : ℝ) + R₀))ᶜ ⊆
      (fun ω ↦ W i ω t₀) ⁻¹' K₀ᶜ ∪
        W i ⁻¹' {f : C(Set.Icc a b, ℝ) | 1 ≤ f.modulusOfContinuity δ} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_or, not_not, not_le] at hnot
    have ht₀_ball : dist (W i ω t₀) 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hnot.1)
    have hstep : dist (W i ω t₀) (W i ω a₀) ≤ N :=
      (ContinuousMap.dist_apply_sub_left_le_mul_modulusOfContinuity hab.le (W i ω) hδ_pos t₀).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg N) hnot.2.le)
    rw [dist_comm] at hstep
    exact hω (Metric.mem_closedBall.mpr
      ((dist_triangle (W i ω a₀) (W i ω t₀) 0).trans (add_le_add hstep ht₀_ball)))
  have htail₀ : P i ((fun ω ↦ W i ω t₀) ⁻¹' K₀ᶜ) ≤ ε / 2 := by
    have hmeas_eval_t₀ : AEMeasurable (fun ω ↦ W i ω t₀) (P i) :=
      hmeas_t₀.comp_aemeasurable (hW_meas i)
    rw [← Measure.map_apply_of_aemeasurable hmeas_eval_t₀ hK₀_comp.isClosed.measurableSet.compl]
    exact hK₀_tail _ ⟨i, rfl⟩
  have htail_mod :
      P i (W i ⁻¹' {f : C(Set.Icc a b, ℝ) | 1 ≤ f.modulusOfContinuity δ}) ≤ ε / 2 := by
    rw [← Measure.map_apply_of_aemeasurable (hW_meas i)
      (isClosed_le continuous_const (ContinuousMap.continuous_modulusOfContinuity δ)).measurableSet]
    exact hδ_tail _ ⟨i, rfl⟩
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans ((add_le_add htail₀ htail_mod).trans_eq (ENNReal.add_halves ε)))

/-- **Kolmogorov–Chentsov tightness criterion on `C(Set.Icc a b, ℝ)`** anchored at the left
endpoint `a` (for arbitrary measures `P i : Measure (Ω i)`): a family
`W i : Ω i → C(Set.Icc a b, ℝ)` (`a < b`) with tight pushforward marginals at `a` and a uniform
`lintegral` power-moment increment bound (`β > 0`, `γ > 1`, `K ≥ 0`) has a tight family of
pushforward measures on `C(Set.Icc a b, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_Icc_of_moment_bound
    {a b β γ K : ℝ} (hab : a < b) (hβ : 0 < β) (hγ : 1 < γ) (hK : 0 ≤ K)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(Set.Icc a b, ℝ)}
    (hW_meas : ∀ i, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet
      (Set.range fun i ↦ (P i).map (fun ω ↦ W i ω ⟨a, Set.left_mem_Icc.mpr hab.le⟩)))
    (hmom : ∀ i (s t : Set.Icc a b),
      ∫⁻ ω, ENNReal.ofReal (|W i ω s - W i ω t| ^ β) ∂(P i) ≤
        ENNReal.ofReal (K * |(s : ℝ) - (t : ℝ)| ^ γ)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (W i)) :=
  isTightMeasureSet_continuousMap_Icc_of_moment_bound_at hab hβ hγ hK
    ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hW_meas h0_tight hmom

/-- **Kolmogorov–Chentsov tightness criterion on `C(Set.Icc a b, ℝ)`** (Bochner-integral form, for
arbitrary measures `P i : Measure (Ω i)`): tight pushforward marginals at `t₀ ∈ Set.Icc a b`
together with integrable power increments satisfying
`∫ ω, |W i ω s - W i ω t| ^ β ∂(P i) ≤ K * |s - t| ^ γ` (`β > 0`, `γ > 1`, `K ≥ 0`) imply
tightness of the pushforward measures on `C(Set.Icc a b, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_Icc_of_integral_moment_bound
    {a b β γ K : ℝ} (hab : a < b) (hβ : 0 < β) (hγ : 1 < γ) (hK : 0 ≤ K)
    (t₀ : Set.Icc a b)
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(Set.Icc a b, ℝ)}
    (hW_meas : ∀ i, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ W i ω t₀)))
    (hint : ∀ i (s t : Set.Icc a b), Integrable (fun ω ↦ |W i ω s - W i ω t| ^ β) (P i))
    (hmom : ∀ i (s t : Set.Icc a b),
      ∫ ω, |W i ω s - W i ω t| ^ β ∂(P i) ≤ K * |(s : ℝ) - (t : ℝ)| ^ γ) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (W i)) := by
  refine isTightMeasureSet_continuousMap_Icc_of_moment_bound_at hab hβ hγ hK t₀ hW_meas
    h0_tight fun i s t ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint i s t) (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (hmom i s t)

/-- **Kolmogorov–Chentsov tightness criterion on `C(ℝ, ℝ)`** over an index subset `S : Set ι`
(for arbitrary measures `P i : Measure (Ω i)`): if `W i : Ω i → C(ℝ, ℝ)` (`i ∈ S`) has tight
time-`0` pushforward marginals and satisfies local Kolmogorov `lintegral` moment bounds on every
symmetric compact interval `[-M, M]` (`1 ≤ M`), then `{(P i).map (W i) | i ∈ S}` is tight on
`C(ℝ, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_real_image_of_moment_bound
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(ℝ, ℝ)} {S : Set ι}
    (hW_meas : ∀ i ∈ S, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet ((fun i ↦ (P i).map (fun ω ↦ W i ω 0)) '' S))
    (hmom : ∀ M : ℕ, 1 ≤ M → ∃ β γ K : ℝ, 0 < β ∧ 1 < γ ∧ 0 ≤ K ∧
      ∀ i ∈ S, ∀ s ∈ Set.Icc (-(M : ℝ)) M, ∀ t ∈ Set.Icc (-(M : ℝ)) M,
        ∫⁻ ω, ENNReal.ofReal (|W i ω s - W i ω t| ^ β) ∂(P i) ≤
          ENNReal.ofReal (K * |s - t| ^ γ)) :
    IsTightMeasureSet ((fun i ↦ (P i).map (W i)) '' S) := by
  rw [isTightMeasureSet_continuousMap_real_iff_forall_restrictIcc]
  intro M
  rcases eq_or_ne M 0 with rfl | hM_ne
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K₀, hK₀, hK₀_tail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h0_tight ε hε
    let ι₀ : ℝ → C(Set.Icc (-(0 : ℕ) : ℝ) (0 : ℕ), ℝ) := ContinuousMap.const _
    have hι₀_cont : Continuous ι₀ := ContinuousMap.continuous_const'
    refine ⟨ι₀ '' K₀, hK₀.image hι₀_cont, ?_⟩
    rintro _ ⟨_, ⟨i, hiS, rfl⟩, rfl⟩
    dsimp only
    have hcomp : ContinuousMap.restrictIcc (-(0 : ℕ) : ℝ) (0 : ℕ) ∘ W i =
        ι₀ ∘ fun ω ↦ W i ω 0 := by
      ext ω ⟨t, ht1, ht2⟩
      have ht0 : t = 0 := by simp at ht1 ht2; linarith
      simp [ι₀, ht0]
    have hmeas_eval0 : AEMeasurable (fun ω ↦ W i ω 0) (P i) :=
      (ContinuousMap.measurable_eval (0 : ℝ)).comp_aemeasurable (hW_meas i hiS)
    rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_restrictIcc _ _).aemeasurable (hW_meas i hiS), hcomp,
      ← AEMeasurable.map_map_of_aemeasurable hι₀_cont.measurable.aemeasurable hmeas_eval0,
      Measure.map_apply hι₀_cont.measurable (hK₀.image hι₀_cont).isClosed.measurableSet.compl]
    have hpre : ι₀ ⁻¹' (ι₀ '' K₀)ᶜ ⊆ K₀ᶜ := by
      rw [Set.preimage_compl]
      exact Set.compl_subset_compl.mpr (Set.subset_preimage_image ι₀ K₀)
    exact (measure_mono hpre).trans (hK₀_tail _ ⟨i, hiS, rfl⟩)
  · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM_ne
    obtain ⟨β, γ, K, hβ, hγ, hK, hbound⟩ := hmom M hM_pos
    have hlt : (-(M : ℝ)) < (M : ℝ) := by
      have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(M : ℝ)) M := by
      have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      exact ⟨by linarith, hM_nonneg⟩
    have htight_sub : IsTightMeasureSet
        (Set.range fun j : S ↦ (P j.val).map (ContinuousMap.restrictIcc
            (-(M : ℝ)) M ∘ W j.val)) := by
      refine isTightMeasureSet_continuousMap_Icc_of_moment_bound_at hlt hβ hγ hK ⟨0, h0_mem⟩
        (fun j ↦ (ContinuousMap.measurable_restrictIcc _ _).comp_aemeasurable
            (hW_meas j.val j.property))
        ?_ (fun j s t ↦ hbound j.val j.property s.val s.property t.val t.property)
      refine h0_tight.subset ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    refine htight_sub.subset ?_
    rintro _ ⟨_, ⟨i, hiS, rfl⟩, rfl⟩
    refine ⟨⟨i, hiS⟩, ?_⟩
    exact (AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_restrictIcc (-(M : ℝ)) M).aemeasurable (hW_meas i hiS)).symm

/-- **Kolmogorov–Chentsov tightness criterion on `C(ℝ, ℝ)`** (range form, for arbitrary measures
`P i : Measure (Ω i)`): if `W i : Ω i → C(ℝ, ℝ)` has tight time-`0` pushforward marginals and
satisfies local Kolmogorov `lintegral` moment bounds on every symmetric compact interval `[-M, M]`
(`1 ≤ M`), then `Set.range (fun i ↦ (P i).map (W i))` is tight on `C(ℝ, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_real_of_moment_bound
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(ℝ, ℝ)}
    (hW_meas : ∀ i, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ W i ω 0)))
    (hmom : ∀ M : ℕ, 1 ≤ M → ∃ β γ K : ℝ, 0 < β ∧ 1 < γ ∧ 0 ≤ K ∧
      ∀ i, ∀ s ∈ Set.Icc (-(M : ℝ)) M, ∀ t ∈ Set.Icc (-(M : ℝ)) M,
        ∫⁻ ω, ENNReal.ofReal (|W i ω s - W i ω t| ^ β) ∂(P i) ≤
          ENNReal.ofReal (K * |s - t| ^ γ)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (W i)) := by
  rw [← Set.image_univ] at h0_tight ⊢
  exact isTightMeasureSet_continuousMap_real_image_of_moment_bound (fun i _ ↦ hW_meas i) h0_tight
    fun M hM ↦ by
      obtain ⟨β, γ, K, hβ, hγ, hK, hb⟩ := hmom M hM
      exact ⟨β, γ, K, hβ, hγ, hK, fun i _ ↦ hb i⟩

/-- **Kolmogorov–Chentsov tightness criterion on `C(ℝ, ℝ)`** (Bochner-integral image form, for
arbitrary measures `P i : Measure (Ω i)`). -/
theorem isTightMeasureSet_continuousMap_real_image_of_integral_moment_bound
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(ℝ, ℝ)} {S : Set ι}
    (hW_meas : ∀ i ∈ S, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet ((fun i ↦ (P i).map (fun ω ↦ W i ω 0)) '' S))
    (hmom : ∀ M : ℕ, 1 ≤ M → ∃ β γ K : ℝ, 0 < β ∧ 1 < γ ∧ 0 ≤ K ∧
      ∀ i ∈ S, ∀ s ∈ Set.Icc (-(M : ℝ)) M, ∀ t ∈ Set.Icc (-(M : ℝ)) M,
        Integrable (fun ω ↦ |W i ω s - W i ω t| ^ β) (P i) ∧
          ∫ ω, |W i ω s - W i ω t| ^ β ∂(P i) ≤ K * |s - t| ^ γ) :
    IsTightMeasureSet ((fun i ↦ (P i).map (W i)) '' S) := by
  refine isTightMeasureSet_continuousMap_real_image_of_moment_bound hW_meas h0_tight fun M hM ↦ ?_
  obtain ⟨β, γ, K, hβ, hγ, hK, hb⟩ := hmom M hM
  refine ⟨β, γ, K, hβ, hγ, hK, fun i hi s hs t ht ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hb i hi s hs t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Kolmogorov–Chentsov tightness criterion on `C(ℝ, ℝ)`** (Bochner-integral range form, for
arbitrary measures `P i : Measure (Ω i)`). -/
theorem isTightMeasureSet_continuousMap_real_of_integral_moment_bound
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {W : (i : ι) → Ω i → C(ℝ, ℝ)}
    (hW_meas : ∀ i, AEMeasurable (W i) (P i))
    (h0_tight : IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ W i ω 0)))
    (hmom : ∀ M : ℕ, 1 ≤ M → ∃ β γ K : ℝ, 0 < β ∧ 1 < γ ∧ 0 ≤ K ∧
      ∀ i, ∀ s ∈ Set.Icc (-(M : ℝ)) M, ∀ t ∈ Set.Icc (-(M : ℝ)) M,
        Integrable (fun ω ↦ |W i ω s - W i ω t| ^ β) (P i) ∧
          ∫ ω, |W i ω s - W i ω t| ^ β ∂(P i) ≤ K * |s - t| ^ γ) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (W i)) := by
  rw [← Set.image_univ] at h0_tight ⊢
  exact isTightMeasureSet_continuousMap_real_image_of_integral_moment_bound
    (fun i _ ↦ hW_meas i) h0_tight fun M hM ↦ by
      obtain ⟨β, γ, K, hβ, hγ, hK, hb⟩ := hmom M hM
      exact ⟨β, γ, K, hβ, hγ, hK, fun i _ ↦ hb i⟩

end KolmogorovTightness

end MeasureTheory

/-! ### 4. Prokhorov–Billingsley weak convergence on `C(ℝ, ℝ)` along countably generated filters -/

namespace MeasureTheory.ProbabilityMeasure

/-- **Prokhorov–Billingsley weak convergence on `C(ℝ, ℝ)` along any countably generated filter**:
if `l` is a countably generated filter on `ι`, `μs : ι → ProbabilityMeasure C(ℝ, ℝ)` is tight on
some set `S ∈ l`, and all finite-dimensional marginals `(μs i).map (ContinuousMap.evalFinset I)`
converge weakly along `l` to `μ.map (ContinuousMap.evalFinset I)`, then `Tendsto μs l (𝓝 μ)`. -/
theorem tendsto_continuousMap_real_of_isTight_of_fdd {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure C(ℝ, ℝ)}
    {μ : ProbabilityMeasure C(ℝ, ℝ)} {S : Set ι} (hS : S ∈ l)
    (hTight : IsTightMeasureSet ((fun i ↦ (μs i : Measure C(ℝ, ℝ))) '' S))
    (hfdd : ∀ I : Finset ℝ,
      Tendsto (fun i ↦ (μs i).map (ContinuousMap.evalFinset I)) l
        (𝓝 (μ.map (ContinuousMap.evalFinset I)))) :
    Tendsto μs l (𝓝 μ) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hEv : ∀ᶠ n : ℕ in atTop, u n ∈ S := hu.eventually hS
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
  have htail : Tendsto (fun k : ℕ ↦ μs (u (k + N))) atTop (𝓝 μ) := by
    refine tendsto_of_isTightMeasureSet_of_subseq_tendsto ?_ fun φ ν hφ hν ↦ ?_
    · refine hTight.subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨u (k + N), hN (k + N) (Nat.le_add_left N k), rfl⟩
    · rw [eq_iff_forall_finset_map_evalFinset_eq]
      intro I
      have hν_fdd := ((continuous_map_of_measurable (ContinuousMap.continuous_evalFinset I)
        (ContinuousMap.measurable_evalFinset I)).tendsto ν).comp hν
      have hμ_fdd := (hfdd I).comp (hu.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop))
      exact tendsto_nhds_unique hν_fdd hμ_fdd
  exact (tendsto_add_atTop_iff_nat N).mp htail

end MeasureTheory.ProbabilityMeasure

/-! ### 5. Multivariate centered Gaussian FDD convergence -/

namespace ProbabilityTheory

private lemma charFun_toLp_centered_gaussian {I Ω₀ : Type*} [Fintype I] [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : Ω₀ → (I → ℝ)}
    (hZ : HasGaussianLaw Z P₀) (hZ_mean : ∀ s : I, ∫ ω, Z ω s ∂P₀ = 0)
    (ξ : EuclideanSpace ℝ I) :
    charFun (P₀.map (fun ω ↦ toLp 2 (Z ω))) ξ =
      Complex.exp (-((∑ s : I, ∑ t : I, ξ s * ξ t *
        cov[fun ω ↦ Z ω s, fun ω ↦ Z ω t; P₀] : ℝ) : ℂ) / 2) := by
  have hZ_lp : HasGaussianLaw (fun ω ↦ toLp 2 (Z ω)) P₀ :=
    hZ.map_equiv (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  have hinner (ω : Ω₀) : ⟪ξ, toLp 2 (Z ω)⟫ = ∑ s : I, ξ s * Z ω s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, mul_comm]
  have hZ_mem (s : I) : MemLp (fun ω ↦ Z ω s) 2 P₀ :=
    (hZ.map_of_measurable (.proj s) (measurable_pi_apply s)).memLp_two
  have hZ_int (s : I) : Integrable (fun ω ↦ Z ω s) P₀ := (hZ_mem s).integrable one_le_two
  have hmean_lin : ∫ ω, ⟪ξ, toLp 2 (Z ω)⟫ ∂P₀ = 0 := by
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun s _ ↦ (hZ_int s).const_mul (ξ s)]
    simp [integral_const_mul, hZ_mean]
  have hvar_lin : Var[fun ω ↦ ⟪ξ, toLp 2 (Z ω)⟫; P₀] =
      ∑ s : I, ∑ t : I, ξ s * ξ t * cov[fun ω ↦ Z ω s, fun ω ↦ Z ω t; P₀] := by
    simp_rw [hinner]
    have hmem_sum : MemLp (fun ω ↦ ∑ s : I, ξ s * Z ω s) 2 P₀ :=
      memLp_finsetSum Finset.univ fun s _ ↦ (hZ_mem s).const_mul (ξ s)
    rw [← covariance_self hmem_sum.aemeasurable]
    rw [covariance_fun_sum_fun_sum (fun s ↦ (hZ_mem s).const_mul (ξ s))
      (fun t ↦ (hZ_mem t).const_mul (ξ t))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hZ_lp.charFun_map_eq ξ, hmean_lin, hvar_lin]
  simp [neg_div]

/-- **Multivariate centered Gaussian FDD convergence along any countably generated filter**:
if centered Gaussian random vectors `V i : Ω i → (I → ℝ)` (on a finite index type `I`) have
entrywise covariances converging along a countably generated filter `l` to those of a centered
Gaussian vector `W : Ω' → (I → ℝ)`, then the pushforward probability laws of `V i` converge weakly
along `l` to the law of `W`. -/
theorem tendsto_gaussian_finset_of_tendsto_covariance
    {I ι : Type*} [Finite I] {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {V : (i : ι) → Ω i → (I → ℝ)}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → (I → ℝ)}
    (hV_gauss : ∀ i, HasGaussianLaw (V i) (P i))
    (hW_gauss : HasGaussianLaw W P')
    (hV_mean : ∀ i (s : I), ∫ ω, V i ω s ∂(P i) = 0)
    (hW_mean : ∀ s : I, ∫ ω, W ω s ∂P' = 0)
    (hcov : ∀ s t : I,
      Tendsto (fun i ↦ cov[fun ω ↦ V i ω s, fun ω ↦ V i ω t; P i]) l
        (𝓝 (cov[fun ω ↦ W ω s, fun ω ↦ W ω t; P']))) :
    Tendsto (fun i ↦ ((P i).map (V i)).toProbabilityMeasure) l
      (𝓝 ((P'.map W).toProbabilityMeasure)) := by
  let _ : Fintype I := Fintype.ofFinite I
  have hchar_tendsto : ∀ ξ : EuclideanSpace ℝ I,
      Tendsto (fun i ↦ charFun ((P i).map (fun ω ↦ toLp 2 (V i ω))) ξ) l
        (𝓝 (charFun (P'.map (fun ω ↦ toLp 2 (W ω))) ξ)) := by
    intro ξ
    simp_rw [charFun_toLp_centered_gaussian (hV_gauss _) (hV_mean _),
      charFun_toLp_centered_gaussian hW_gauss hW_mean]
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp ?_).neg).div_const 2
    refine tendsto_finsetSum _ fun s _ ↦ tendsto_finsetSum _ fun t _ ↦ ?_
    exact (hcov s t).const_mul (ξ s * ξ t)
  have hlp_tendsto :
      Tendsto (fun i ↦ ((P i).map (fun ω ↦ toLp 2 (V i ω))).toProbabilityMeasure) l
        (𝓝 ((P'.map (fun ω ↦ toLp 2 (W ω))).toProbabilityMeasure)) := by
    refine tendsto_of_seq_tendsto fun u hu ↦ ?_
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ (hchar_tendsto ξ).comp hu
  have hofLp_cont : Continuous (ofLp : EuclideanSpace ℝ I → (I → ℝ)) :=
    PiLp.continuous_ofLp 2 _
  have hmap_tendsto :=
    ((ProbabilityMeasure.continuous_map_of_measurable hofLp_cont hofLp_cont.measurable).tendsto
      ((P'.map (fun ω ↦ toLp 2 (W ω))).toProbabilityMeasure)).comp hlp_tendsto
  have hlim_eq : ((P'.map (fun ω ↦ toLp 2 (W ω))).toProbabilityMeasure).map ofLp =
      (P'.map W).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure]
      change (P'.map (toLp 2 ∘ W)).map ofLp = P'.map W
      rw [AEMeasurable.map_map_of_aemeasurable hofLp_cont.measurable.aemeasurable
        ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hW_gauss.aemeasurable)]
      rfl
  rw [hlim_eq] at hmap_tendsto
  refine hmap_tendsto.congr fun i ↦ ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [Function.comp_def]
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure]
  change (P i |>.map (toLp 2 ∘ V i)).map ofLp = (P i).map (V i)
  rw [AEMeasurable.map_map_of_aemeasurable hofLp_cont.measurable.aemeasurable
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hV_gauss i).aemeasurable)]
  rfl

/-- **Multivariate centered Gaussian FDD convergence** (eventually-Gaussian form): if `V i` is
eventually centered Gaussian along a countably generated filter `l` and its entrywise covariances
converge along `l` to those of a centered Gaussian vector `W`, then the pushforward laws of `V i`
converge weakly along `l` to the law of `W`. -/
theorem tendsto_gaussian_finset_of_eventually_tendsto_covariance
    {I ι : Type*} [Finite I] {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {V : (i : ι) → Ω i → (I → ℝ)}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → (I → ℝ)}
    (hV_gauss : ∀ᶠ i in l, HasGaussianLaw (V i) (P i))
    (hW_gauss : HasGaussianLaw W P')
    (hV_mean : ∀ᶠ i in l, ∀ s : I, ∫ ω, V i ω s ∂(P i) = 0)
    (hW_mean : ∀ s : I, ∫ ω, W ω s ∂P' = 0)
    (hcov : ∀ s t : I,
      Tendsto (fun i ↦ cov[fun ω ↦ V i ω s, fun ω ↦ V i ω t; P i]) l
        (𝓝 (cov[fun ω ↦ W ω s, fun ω ↦ W ω t; P']))) :
    Tendsto (fun i ↦ ((P i).map (V i)).toProbabilityMeasure) l
      (𝓝 ((P'.map W).toProbabilityMeasure)) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hEv : ∀ᶠ n : ℕ in atTop,
      HasGaussianLaw (V (u n)) (P (u n)) ∧ ∀ s : I, ∫ ω, V (u n) ω s ∂(P (u n)) = 0 :=
    hu.eventually (hV_gauss.and hV_mean)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEv
  have htail : Tendsto (fun k : ℕ ↦ ((P (u (k + N))).map (V (u (k + N)))).toProbabilityMeasure)
      atTop (𝓝 ((P'.map W).toProbabilityMeasure)) :=
    tendsto_gaussian_finset_of_tendsto_covariance
      (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1) hW_gauss
      (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2) hW_mean
      (fun s t ↦ (hcov s t).comp (hu.comp (tendsto_add_atTop_nat N)))
  exact (tendsto_add_atTop_iff_nat N).mp htail

end ProbabilityTheory

/-! ### 6. Continuous affine-drift composition and conditional independence factorization -/

namespace ContinuousMap

/-- Joint continuity of the affine-drift action
`((g, d), (x, w)) ↦ w + x • g + d` on `(C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × C(ℝ, ℝ))`. -/
@[continuity, fun_prop]
theorem continuous_affineDrift :
    Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × C(ℝ, ℝ)) ↦ q.2.2 + q.2.1 • q.1.1 + q.1.2) := by
  have hadd : Continuous (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) ↦ p.1 + p.2) := continuous_add
  have hsmul : Continuous (fun p : ℝ × C(ℝ, ℝ) ↦ p.1 • p.2) := continuous_smul
  have h1 : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × C(ℝ, ℝ)) ↦ q.2.1 • q.1.1) :=
    hsmul.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × C(ℝ, ℝ)) ↦ q.2.2 + q.2.1 • q.1.1) :=
    hadd.comp ((continuous_snd.comp continuous_snd).prodMk h1)
  exact hadd.comp (h2.prodMk (continuous_snd.comp continuous_fst))

end ContinuousMap

namespace MeasureTheory.ProbabilityMeasure

/-- **Affine-drift Slutsky weak convergence on `C(ℝ, ℝ)`**: if `μs → μ` weakly in
`ProbabilityMeasure (ℝ × C(ℝ, ℝ))` along `l`, `g → g₀` in `C(ℝ, ℝ)`, and `d → d₀` in `C(ℝ, ℝ)`,
then the pushforwards under `(x, w) ↦ w + x • g i + d i` converge weakly along `l` to the
pushforward of `μ` under `(x, w) ↦ w + x • g₀ + d₀`. -/
theorem tendsto_affineDrift_continuousMap_real {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (ℝ × C(ℝ, ℝ))} {μ : ProbabilityMeasure (ℝ × C(ℝ, ℝ))}
    {g d : ι → C(ℝ, ℝ)} {g₀ d₀ : C(ℝ, ℝ)}
    (hμ : Tendsto μs l (𝓝 μ)) (hg : Tendsto g l (𝓝 g₀)) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i ↦ (μs i).map (fun p : ℝ × C(ℝ, ℝ) ↦ p.2 + p.1 • g i + d i)) l
      (𝓝 (μ.map (fun p : ℝ × C(ℝ, ℝ) ↦ p.2 + p.1 • g₀ + d₀))) := by
  let Φ : (C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × C(ℝ, ℝ)) → C(ℝ, ℝ) :=
    fun q ↦ q.2.2 + q.2.1 • q.1.1 + q.1.2
  have hΦ_cont : Continuous Φ := ContinuousMap.continuous_affineDrift
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hdirac : Tendsto (fun i ↦ diracProba (g i, d i)) l (𝓝 (diracProba (g₀, d₀))) :=
    (continuous_diracProba.tendsto (g₀, d₀)).comp (hg.prodMk_nhds hd)
  have hprod : Tendsto (fun i ↦ (diracProba (g i, d i)).prod (μs i)) l
      (𝓝 ((diracProba (g₀, d₀)).prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hdirac.prodMk_nhds hμ)
  have hmap := ((continuous_map_of_measurable hΦ_cont hΦ_meas).tendsto _).comp hprod
  have hfactor : ∀ (a b : C(ℝ, ℝ)) (ν : ProbabilityMeasure (ℝ × C(ℝ, ℝ))),
      ((diracProba (a, b)).prod ν).map Φ =
        ν.map (fun p : ℝ × C(ℝ, ℝ) ↦ p.2 + p.1 • a + b) := by
    intro a b ν
    refine toMeasure_injective ?_
    have hd_eq : (diracProba (a, b)).toMeasure = Measure.dirac (a, b) := rfl
    rw [toMeasure_map, toMeasure_prod, toMeasure_map, hd_eq, Measure.dirac_prod,
      Measure.map_map hΦ_meas measurable_prodMk_left]
    rfl
  simpa only [Function.comp_def, hfactor] using hmap

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory

/-- **Product conditional law under independence**: if `U : Ω → α` and `V : Ω → β` are independent
measurable maps on a probability space `(Ω, P)` and `A : Set α` is measurable with
`P (U ⁻¹' A) ≠ 0`, then the joint law of `(U, V)` under the conditional probability measure
`P[|U ⁻¹' A]` equals the product `((P.map U)[|A]).prod (P.map V)`. -/
theorem map_prod_cond_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    {A : Set α} (hA : MeasurableSet A) (hPA : P (U ⁻¹' A) ≠ 0) :
    (P[|U ⁻¹' A]).map (fun ω ↦ (U ω, V ω)) = ((P.map U)[|A]).prod (P.map V) := by
  have hPA_map : (P.map U) A ≠ 0 := by rwa [Measure.map_apply hU hA]
  have : IsProbabilityMeasure ((P.map U)[|A]) := cond_isProbabilityMeasure hPA_map
  have : IsProbabilityMeasure (P[|U ⁻¹' A]) := cond_isProbabilityMeasure hPA
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hU.prodMk hV) (hs.prod ht), cond_apply (hU hA), cond_apply hA,
    Measure.map_apply hU hA, Measure.map_apply hU (hA.inter hs), Measure.map_apply hV ht]
  have hpre : (U ⁻¹' A) ∩ (fun ω ↦ (U ω, V ω)) ⁻¹' (s ×ˢ t) = (U ⁻¹' (A ∩ s)) ∩ (V ⁻¹' t) := by
    ext ω; simp [and_assoc]
  rw [hpre, hind.measure_inter_preimage_eq_mul (A ∩ s) t (hA.inter hs) ht, mul_assoc]

/-- `ProbabilityMeasure` form of `ProbabilityTheory.map_prod_cond_of_indepFun`. -/
theorem map_prod_cond_toProbabilityMeasure_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) (hind : IndepFun U V P)
    {A : Set α} (hA : MeasurableSet A) (hPA : P (U ⁻¹' A) ≠ 0) :
    have : IsProbabilityMeasure (P[|U ⁻¹' A]) := cond_isProbabilityMeasure hPA
    have : IsProbabilityMeasure ((P.map U)[|A]) :=
      cond_isProbabilityMeasure (by rwa [Measure.map_apply hU hA])
    ((P[|U ⁻¹' A]).map (fun ω ↦ (U ω, V ω))).toProbabilityMeasure =
      ((P.map U)[|A]).toProbabilityMeasure.prod (P.map V).toProbabilityMeasure := by
  have : IsProbabilityMeasure (P[|U ⁻¹' A]) := cond_isProbabilityMeasure hPA
  have : IsProbabilityMeasure ((P.map U)[|A]) :=
    cond_isProbabilityMeasure (by rwa [Measure.map_apply hU hA])
  exact ProbabilityMeasure.toMeasure_injective (map_prod_cond_of_indepFun hU hV hind hA hPA)

end ProbabilityTheory

/-! ### 7. Concrete examples and counterexamples on `C(ℝ, ℝ)` -/

namespace MeasureTheory.ProbabilityMeasure

private def scaledLinearPath (c ω : ℝ) : C(ℝ, ℝ) := ⟨fun t ↦ c * ω * t, by fun_prop⟩

private lemma measurable_scaledLinearPath (c : ℝ) : Measurable (scaledLinearPath c) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ by
    change Measurable fun ω : ℝ ↦ c * ω * t
    fun_prop

private lemma hasGaussianLaw_evalFinset_scaledLinearPath (c : ℝ) (I : Finset ℝ) :
    HasGaussianLaw (fun ω : ℝ ↦ ContinuousMap.evalFinset I (scaledLinearPath c ω))
      (gaussianReal 0 1) := by
  let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun s : I ↦
    (c * (s : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  have hEq : (fun ω : ℝ ↦ ContinuousMap.evalFinset I (scaledLinearPath c ω)) = L ∘ id := by
    ext ω s; simp [scaledLinearPath, L]; ring
  rw [hEq]
  exact (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map L

/-- **Convergent Gaussian example on `C(ℝ, ℝ)`**: the scaled Gaussian linear paths
`W n ω : t ↦ (1 + 1 / (n + 1)) * ω * t` under `gaussianReal 0 1` have path laws pairwise distinct
from the limit `W₀ ω : t ↦ ω * t`, form a tight family on `C(ℝ, ℝ)` by the Kolmogorov–Chentsov
criterion, converge in all finite-dimensional distributions via covariance convergence, and
converge weakly in `ProbabilityMeasure C(ℝ, ℝ)` via
`tendsto_continuousMap_real_of_isTight_of_fdd`. -/
theorem exists_tendsto_gaussian_continuousMap_real :
    ∃ (μs : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (μ : ProbabilityMeasure C(ℝ, ℝ)),
      (∀ n, μs n ≠ μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure C(ℝ, ℝ))) ∧
      (∀ I : Finset ℝ,
        Tendsto (fun n ↦ (μs n).map (ContinuousMap.evalFinset I)) atTop
          (𝓝 (μ.map (ContinuousMap.evalFinset I)))) ∧
      Tendsto μs atTop (𝓝 μ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let c (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hc_pos (n : ℕ) : 0 < c n := by positivity
  have hc_le (n : ℕ) : c n ≤ 2 := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    linarith
  have hc_tendsto : Tendsto c atTop (𝓝 1) := by
    simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let μs (n : ℕ) : ProbabilityMeasure C(ℝ, ℝ) :=
    (γ.map (scaledLinearPath (c n))).toProbabilityMeasure
  let μ : ProbabilityMeasure C(ℝ, ℝ) := (γ.map (scaledLinearPath 1)).toProbabilityMeasure
  have hint2 : Integrable (fun ω : ℝ ↦ |ω| ^ (2 : ℝ)) γ :=
    ((IsGaussian.hasGaussianLaw_id (μ := γ)).memLp_two.integrable_sq).congr
      (.of_forall fun ω ↦ by dsimp only [id_eq]; rw [Real.rpow_two, sq_abs])
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure C(ℝ, ℝ))) := by
    refine isTightMeasureSet_continuousMap_real_of_integral_moment_bound
      (fun n ↦ (measurable_scaledLinearPath (c n)).aemeasurable) ?_ ?_
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      refine fun ε _ ↦ ⟨{(0 : ℝ)}, isCompact_singleton, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have h0 : (fun ω : ℝ ↦ scaledLinearPath (c n) ω 0) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [scaledLinearPath]
      rw [h0, Measure.map_const, measure_univ, one_smul,
        Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
      simp
    · intro M _
      refine ⟨2, 2, 4 * ∫ ω : ℝ, |ω| ^ (2 : ℝ) ∂γ, two_pos, one_lt_two,
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity), fun n s _ t _ ↦ ?_⟩
      have heq : (fun ω : ℝ ↦ |scaledLinearPath (c n) ω s - scaledLinearPath (c n) ω t| ^ (2 : ℝ)) =
          fun ω : ℝ ↦ ((c n) ^ 2 * |s - t| ^ (2 : ℝ)) * |ω| ^ (2 : ℝ) := by
        ext ω
        simp only [scaledLinearPath, ContinuousMap.coe_mk]
        rw [show c n * ω * s - c n * ω * t = c n * (s - t) * ω by ring, abs_mul, abs_mul,
          abs_of_pos (hc_pos n), Real.mul_rpow (by positivity) (abs_nonneg ω),
          Real.mul_rpow (hc_pos n).le (abs_nonneg _), Real.rpow_two]
      rw [heq]
      refine ⟨hint2.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hc2 : (c n) ^ 2 ≤ 4 := by nlinarith [hc_pos n, hc_le n]
      have hint_nonneg : 0 ≤ ∫ ω : ℝ, |ω| ^ (2 : ℝ) ∂γ := integral_nonneg fun _ ↦ by positivity
      calc
        (c n) ^ 2 * |s - t| ^ (2 : ℝ) * ∫ ω : ℝ, |ω| ^ (2 : ℝ) ∂γ
            ≤ 4 * |s - t| ^ (2 : ℝ) * ∫ ω : ℝ, |ω| ^ (2 : ℝ) ∂γ := by gcongr
        _ = 4 * (∫ ω : ℝ, |ω| ^ (2 : ℝ) ∂γ) * |s - t| ^ (2 : ℝ) := by ring
  have hfdd : ∀ I : Finset ℝ,
      Tendsto (fun n ↦ (μs n).map (ContinuousMap.evalFinset I)) atTop
        (𝓝 (μ.map (ContinuousMap.evalFinset I))) := by
    intro I
    have heval (a : ℝ) (u : I) :
        (fun ω : ℝ ↦ ContinuousMap.evalFinset I (scaledLinearPath a ω) u) =
          fun ω ↦ (a * (u : ℝ)) * ω := by
      ext ω; simp [scaledLinearPath]; ring
    have hmean (a : ℝ) (s : I) :
        ∫ ω : ℝ, ContinuousMap.evalFinset I (scaledLinearPath a ω) s ∂γ = 0 := by
      rw [heval, integral_const_mul]; simp [γ]
    have hcov (s t : I) :
        Tendsto (fun n ↦ cov[fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath (c n) ω) s,
            fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath (c n) ω) t; γ]) atTop
          (𝓝 (cov[fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath 1 ω) s,
            fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath 1 ω) t; γ])) := by
      have hcov_a (a : ℝ) :
          cov[fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath a ω) s,
            fun ω ↦ ContinuousMap.evalFinset I (scaledLinearPath a ω) t; γ] =
            a * (s : ℝ) * (a * (t : ℝ) * cov[fun ω ↦ ω, fun ω ↦ ω; γ]) := by
        rw [heval a s, heval a t, covariance_const_mul_left, covariance_const_mul_right]
      simp_rw [hcov_a]
      exact (hc_tendsto.mul_const _).mul ((hc_tendsto.mul_const _).mul_const _)
    have ht := tendsto_gaussian_finset_of_tendsto_covariance
      (fun n ↦ hasGaussianLaw_evalFinset_scaledLinearPath (c n) I)
      (hasGaussianLaw_evalFinset_scaledLinearPath 1 I)
      (fun n ↦ hmean (c n)) (hmean 1) hcov
    have hmap_eq (a : ℝ) :
        (γ.map (scaledLinearPath a)).toProbabilityMeasure.map (ContinuousMap.evalFinset I) =
          (γ.map (fun ω ↦
            ContinuousMap.evalFinset I (scaledLinearPath a ω))).toProbabilityMeasure :=
      toMeasure_injective <| by
        rw [toMeasure_map, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
          Measure.map_map (ContinuousMap.measurable_evalFinset I) (measurable_scaledLinearPath a)]
        rfl
    simpa only [μs, μ, hmap_eq] using ht
  have hconv : Tendsto μs atTop (𝓝 μ) :=
    tendsto_continuousMap_real_of_isTight_of_fdd Filter.univ_mem
      (by simpa [Set.image_univ] using htight) hfdd
  have hne (n : ℕ) : μs n ≠ μ := by
    intro heq
    have hvar_eq := congrArg (fun ν : ProbabilityMeasure C(ℝ, ℝ) ↦
      Var[fun f : C(ℝ, ℝ) ↦ f 1; (ν : Measure C(ℝ, ℝ))]) heq
    have hvar_a (a : ℝ) :
        Var[fun f : C(ℝ, ℝ) ↦ f 1; ((γ.map (scaledLinearPath a)).toProbabilityMeasure :
          Measure C(ℝ, ℝ))] = a ^ 2 := by
      change Var[fun f : C(ℝ, ℝ) ↦ f 1; γ.map (scaledLinearPath a)] = a ^ 2
      rw [variance_map (ContinuousMap.measurable_eval 1).aemeasurable
        (measurable_scaledLinearPath a).aemeasurable]
      have hEq : ((fun f : C(ℝ, ℝ) ↦ f 1) ∘ scaledLinearPath a) = fun ω : ℝ ↦ a * ω := by
        ext ω; simp [scaledLinearPath]
      rw [hEq, variance_const_mul]; simp [γ]
    rw [hvar_a (c n), hvar_a 1] at hvar_eq
    have hc_gt : 1 < c n := by
      simp only [c]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    nlinarith
  exact ⟨μs, μ, hne, htight, hfdd, hconv⟩

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

/-- **Sharpness witness on `C(ℝ, ℝ)`**: the Dirac laws at the escaping constant functions
`ContinuousMap.const ℝ (n : ℝ)` have vanishing modulus of continuity on every compact interval yet
fail to form a tight set of measures on `C(ℝ, ℝ)`. -/
theorem not_isTightMeasureSet_dirac_const_real :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦ Measure.dirac (ContinuousMap.const ℝ (n : ℝ))) := by
  intro hTight
  obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (hTight.map (continuous_eval_const (0 : ℝ))) (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnK : (n : ℝ) ∈ K := by
    by_contra hnK
    have hle := hKS _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only at hle
    rw [Measure.map_dirac' (continuous_eval_const (0 : ℝ)).measurable] at hle
    have h0 : ContinuousMap.const ℝ (n : ℝ) 0 = (n : ℝ) := rfl
    rw [h0, Measure.dirac_apply_of_mem hnK] at hle
    norm_num at hle
  have hball := Metric.mem_closedBall.mp (hR hnK)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hball
  linarith

end MeasureTheory
