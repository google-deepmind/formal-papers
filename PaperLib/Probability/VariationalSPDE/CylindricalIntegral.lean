module

public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Normal Cylindrical Brownian Motions, Progressive Processes, and Hilbert–Schmidt Step Integrals

Foundational probabilistic infrastructure for variational stochastic partial differential equations
directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in `ProbabilityTheory`:

1. **Normal cylindrical Brownian motions (`ProbabilityTheory.IsNormalCylindricalBrownian`)**:
   probability-measure cylindrical pre-Brownian families with continuous paths, mutually independent
   coordinate paths, ambient $\mathcal{F}_0$-null completeness, and right-continuous filtrations,
   plus stability under ambient null augmentation and right-continuous enlargement and unconditional
   realization in arbitrary universe.
2. **Strong progressivity on $[0, T]$ and continuous sup-moment processes
   (`ProbabilityTheory.IsStronglyProgressiveOn`, `ProbabilityTheory.HasContinuousSupMoment`)**:
   finite-horizon progressive measurability with algebraic closure, indicator measurability, and
   Carathéodory composition, plus continuous $L^p$ running-supremum processes, expected-energy
   continuity, Fubini energy swap, and product-$L^p$ membership.
3. **Radial ball clamping and Hilbert–Schmidt step approximants (`ProbabilityTheory.clampBall`,
   `ProbabilityTheory.hsStepApprox`)**: continuous radial ball retraction and piecewise-constant
   finite-mode operator approximants with exact squared Hilbert–Schmidt integral identity.

## Main declarations

* `ProbabilityTheory.IsNormalCylindricalBrownian`,
  `ProbabilityTheory.IsCylindricalPreBrownian.ambientNullAugmentation`,
  `ProbabilityTheory.IsCylindricalPreBrownian.rightCont`,
  `ProbabilityTheory.exists_isNormalCylindricalBrownian`,
  `ProbabilityTheory.not_isNormalCylindricalBrownian_const_of_nontrivial`
* `ProbabilityTheory.IsStronglyProgressiveOn`,
  `ProbabilityTheory.IsStronglyProgressiveOn.comp_caratheodory`,
  `ProbabilityTheory.HasContinuousSupMoment`, `ProbabilityTheory.measurable_sSup_norm_image_Iic`,
  `ProbabilityTheory.continuousOn_integral_norm_sq_of_hasContinuousSupMoment`,
  `ProbabilityTheory.integral_setIntegral_norm_sq_swap_of_hasContinuousSupMoment`,
  `ProbabilityTheory.HasContinuousSupMoment.memLp_prod`
* `ProbabilityTheory.clampBall`, `ProbabilityTheory.norm_clampBall_le`,
  `ProbabilityTheory.continuous_clampBall`, `ProbabilityTheory.hsStepApprox`,
  `ProbabilityTheory.integral_hilbertSchmidtNorm_sq_hsStepApprox`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Normal cylindrical Brownian motions -/

section NormalCylindricalBrownian

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- A family `β : κ → ℝ≥0 → Ω → ℝ` is a **normal cylindrical Brownian motion** relative to
`ℱ` under `P` if `P` is a probability measure, `β` is a cylindrical filtered pre-Brownian family
with everywhere-continuous trajectories and mutually independent coordinate paths, `ℱ 0` contains
all `mΩ`-measurable `P`-null sets, and `ℱ` is right-continuous. -/
def IsNormalCylindricalBrownian {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  IsProbabilityMeasure P ∧ IsCylindricalPreBrownian ℱ β P ∧
    (∀ k : κ, ∀ ω : Ω, Continuous (β k · ω)) ∧ iIndepFun (fun k ω t ↦ β k t ω) P ∧
    (∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[ℱ 0] N) ∧
    ℱ.IsRightContinuous

/-- Definitional equality unfolding `ProbabilityTheory.IsNormalCylindricalBrownian`. -/
theorem isNormalCylindricalBrownian_def (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) :
    IsNormalCylindricalBrownian ℱ β P =
      (IsProbabilityMeasure P ∧ IsCylindricalPreBrownian ℱ β P ∧
        (∀ k : κ, ∀ ω : Ω, Continuous (β k · ω)) ∧ iIndepFun (fun k ω t ↦ β k t ω) P ∧
        (∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[ℱ 0] N) ∧
        ℱ.IsRightContinuous) := rfl

/-- Characterization of `ProbabilityTheory.IsNormalCylindricalBrownian` by its defining
conditions. -/
@[simp, grind =]
theorem isNormalCylindricalBrownian_iff :
    IsNormalCylindricalBrownian ℱ β P ↔
      IsProbabilityMeasure P ∧ IsCylindricalPreBrownian ℱ β P ∧
        (∀ k : κ, ∀ ω : Ω, Continuous (β k · ω)) ∧ iIndepFun (fun k ω t ↦ β k t ω) P ∧
        (∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[ℱ 0] N) ∧
        ℱ.IsRightContinuous := Iff.rfl

/-- The underlying measure `P` of a normal cylindrical Brownian motion is a probability measure. -/
theorem IsNormalCylindricalBrownian.isProbabilityMeasure
    (hβ : IsNormalCylindricalBrownian ℱ β P) : IsProbabilityMeasure P := hβ.1

/-- A normal cylindrical Brownian motion is a cylindrical filtered pre-Brownian family. -/
theorem IsNormalCylindricalBrownian.isCylindricalPreBrownian
    (hβ : IsNormalCylindricalBrownian ℱ β P) : IsCylindricalPreBrownian ℱ β P := hβ.2.1

/-- Every coordinate trajectory `t ↦ β k t ω` of a normal cylindrical Brownian motion is
continuous. -/
theorem IsNormalCylindricalBrownian.continuous_path (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k : κ) (ω : Ω) : Continuous (β k · ω) := hβ.2.2.1 k ω

/-- The coordinate path processes `k ↦ (ω ↦ β k · ω)` of a normal cylindrical Brownian motion are
mutually independent under `P`. -/
theorem IsNormalCylindricalBrownian.iIndepFun (hβ : IsNormalCylindricalBrownian ℱ β P) :
    iIndepFun (fun k ω t ↦ β k t ω) P := hβ.2.2.2.1

/-- The initial σ-algebra `ℱ 0` of a normal cylindrical Brownian motion contains every
`mΩ`-measurable `P`-null set. -/
theorem IsNormalCylindricalBrownian.measurableSet_zero_of_null
    (hβ : IsNormalCylindricalBrownian ℱ β P) {N : Set Ω} (hN : MeasurableSet[mΩ] N)
    (hPN : P N = 0) : MeasurableSet[ℱ 0] N := hβ.2.2.2.2.1 hN hPN

/-- The filtration `ℱ` of a normal cylindrical Brownian motion is right-continuous. -/
theorem IsNormalCylindricalBrownian.isRightContinuous (hβ : IsNormalCylindricalBrownian ℱ β P) :
    ℱ.IsRightContinuous := hβ.2.2.2.2.2

/-- Every coordinate mode `β k` of a normal cylindrical Brownian motion is a standard real
Brownian motion (`ProbabilityTheory.IsBrownianReal`). -/
theorem IsNormalCylindricalBrownian.isBrownianReal (hβ : IsNormalCylindricalBrownian ℱ β P)
    (k : κ) : IsBrownianReal (β k) P :=
  ⟨hβ.isCylindricalPreBrownian.isPreBrownianReal k, Eventually.of_forall (hβ.continuous_path k)⟩

/-- Ambient null augmentation (`MeasureTheory.Filtration.ambientNullAugmentation`) preserves
`ProbabilityTheory.IsCylindricalPreBrownian`. -/
theorem IsCylindricalPreBrownian.ambientNullAugmentation (hβ : IsCylindricalPreBrownian ℱ β P) :
    IsCylindricalPreBrownian (ℱ.ambientNullAugmentation P) β P := by
  refine ⟨hβ.isPreBrownianReal,
    fun k t ↦ (hβ.adapted k t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t) le_rfl,
    ?_, fun _ _ hkl _ _ hst ↦ hβ.indepFun_sub_of_ne hkl hst⟩
  intro s t hst
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨_, C, hC, hBC⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s B).mp hB
  rw [measure_congr (EventuallyEqSet.rfl.inter hBC), measure_congr hBC]
  exact (Indep_iff _ _ _).mp (hβ.indep_pi_sub hst) A C hA hC

/-- Right-continuous filtration enlargement (`MeasureTheory.Filtration.rightCont`) preserves
`ProbabilityTheory.IsCylindricalPreBrownian` under a probability measure whenever every coordinate
trajectory is continuous. -/
theorem IsCylindricalPreBrownian.rightCont [IsProbabilityMeasure P]
    (hβ : IsCylindricalPreBrownian ℱ β P) (hcont : ∀ k : κ, ∀ ω : Ω, Continuous (β k · ω)) :
    IsCylindricalPreBrownian ℱ.rightCont β P := by
  refine ⟨hβ.isPreBrownianReal, fun k t ↦ (hβ.adapted k t).mono (ℱ.le_rightCont t) le_rfl, ?_,
    fun _ _ hkl _ _ hst ↦ hβ.indepFun_sub_of_ne hkl hst⟩
  intro s t hst
  have hmeas (k : κ) (u : ℝ≥0) : Measurable (β k u) := (hβ.adapted k u).mono (ℱ.le u) le_rfl
  refine Indep.symm (indep_comap_process_of_bcf (ℱ.rightCont.le s)
    (fun k ↦ ((hmeas k t).sub (hmeas k s)).aemeasurable) ?_)
  intro A hA I f
  rcases hst.eq_or_lt with rfl | hlt
  · have hzero : (fun ω : Ω ↦ f fun x : I ↦ β x s ω - β x s ω) = fun _ ↦ f 0 := by
      ext ω; congr with x; simp
    rw [hzero, setIntegral_const, smul_eq_mul, integral_const, probReal_univ, one_smul]
  · let sn : ℕ → ℝ≥0 := fun n ↦ s + (t - s) / ((n : ℝ≥0) + 2)
    have hts : (0 : ℝ≥0) < t - s := tsub_pos_of_lt hlt
    have hsn_gt (n : ℕ) : s < sn n := lt_add_of_pos_right s (div_pos hts (by positivity))
    have hsn_le (n : ℕ) : sn n ≤ t := by
      have hden : (1 : ℝ≥0) ≤ (n : ℝ≥0) + 2 := by
        exact_mod_cast (show (1 : ℕ) ≤ n + 2 by omega)
      have hdiv : (t - s) / ((n : ℝ≥0) + 2) ≤ t - s :=
        (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right (zero_le (a := t - s)) hden)
      exact (add_le_add_right hdiv s).trans_eq (add_tsub_cancel_of_le hlt.le)
    have hsn_lim : Tendsto sn atTop (𝓝 s) := by
      rw [← NNReal.tendsto_coe]
      have hcoe : (fun n : ℕ ↦ (sn n : ℝ)) = fun n : ℕ ↦ (s : ℝ) + ((t - s : ℝ≥0) : ℝ) / (n + 2) :=
        funext fun n ↦ by simp [sn]
      rw [hcoe]
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := ((t - s : ℝ≥0) : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hA_sn (n : ℕ) : MeasurableSet[ℱ (sn n)] A := by
      have hle : ℱ.rightCont s ≤ ℱ (sn n) := by
        rw [Filtration.rightCont_eq]
        exact iInf₂_le (sn n) (hsn_gt n)
      exact hle A hA
    have h_eq (n : ℕ) : ∫ ω in A, f (fun x : I ↦ β x t ω - β x (sn n) ω) ∂P =
        P.real A * ∫ ω, f (fun x : I ↦ β x t ω - β x (sn n) ω) ∂P := by
      let Xn : Ω → (I → ℝ) := fun ω x ↦ β x t ω - β x (sn n) ω
      have hXn_meas : Measurable Xn :=
        measurable_pi_iff.mpr fun x ↦ (hmeas x t).sub (hmeas x (sn n))
      have hind_n : Indep (ℱ (sn n)) (MeasurableSpace.comap Xn inferInstance) P := by
        refine Indep.symm (indep_of_indep_of_le_left (hβ.indep_pi_sub (hsn_le n)) ?_)
        have hcomp : Xn = (fun (g : κ → ℝ) (x : I) ↦ g x) ∘ (fun ω k ↦ β k t ω - β k (sn n) ω) :=
          rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.val).comap_le
      exact hind_n.setIntegral_eq_mul (ℱ.le (sn n)) hXn_meas.aemeasurable (hA_sn n)
        f.continuous.measurable.aestronglyMeasurable
    have h_pt (ω : Ω) : Tendsto (fun n ↦ f (fun x : I ↦ β x t ω - β x (sn n) ω)) atTop
        (𝓝 (f (fun x : I ↦ β x t ω - β x s ω))) :=
      (f.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun x ↦
        tendsto_const_nhds.sub (((hcont x ω).tendsto s).comp hsn_lim))
    have h_meas_n (n : ℕ) : AEStronglyMeasurable
        (fun ω ↦ f (fun x : I ↦ β x t ω - β x (sn n) ω)) P :=
      (f.continuous.measurable.comp (measurable_pi_iff.mpr fun x ↦
        (hmeas x t).sub (hmeas x (sn n)))).aestronglyMeasurable
    have h_lim_full := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) h_meas_n
      (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall h_pt)
    have h_lim_set := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ ↦ ‖f‖)
      (fun n ↦ (h_meas_n n).restrict) (integrable_const _)
      (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _) (Eventually.of_forall h_pt)
    exact tendsto_nhds_unique h_lim_set
      ((h_lim_full.const_mul (P.real A)).congr fun n ↦ (h_eq n).symm)

private lemma indepFun_infinitePi_gluedWienerProcess_shift {κ : Type*} {s t : ℝ≥0} (hst : s ≤ t) :
    let P₀ : Measure (κ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : κ ↦ stdWienerInfinitePi
    IndepFun (fun η (k : κ) ↦ gluedWienerProcess t (η k) - gluedWienerProcess s (η k))
      (fun η (p : Set.Iic s × κ) ↦ gluedWienerProcess p.1 (η p.2)) P₀ := by
  classical
  intro P₀
  let W := gluedWienerProcess
  let μ := stdWienerInfinitePi
  have hsingle : IndepFun (fun x ↦ W t x - W s x) (fun x (u : Set.Iic s) ↦ W u x) μ := by
    have hcomp : (fun x ↦ W t x - W s x) =
        (fun f : ℝ≥0 → ℝ ↦ f (t - s)) ∘ (fun x u ↦ W (s + u) x - W s x) := by
      ext x; simp [W, add_tsub_cancel_of_le hst]
    rw [hcomp]
    exact (isPreBrownianReal_gluedWienerProcess.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
  have hmeas_inc (k : κ) : Measurable fun η : κ → ℕ → C(unitInterval, ℝ) ↦
      W t (η k) - W s (η k) :=
    ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comp
      (measurable_pi_apply k)
  have hmeas_past (p : Set.Iic s × κ) : Measurable fun η : κ → ℕ → C(unitInterval, ℝ) ↦
      W p.1 (η p.2) :=
    (measurable_gluedWienerProcess p.1).comp (measurable_pi_apply p.2)
  refine process_indepFun_process_of_prod_bcf (fun k ↦ (hmeas_inc k).aemeasurable)
    (fun p ↦ (hmeas_past p).aemeasurable) fun I J f g ↦ ?_
  let K : Finset κ := I ∪ J.image Prod.snd
  let Fk (k : κ) (x : ℕ → C(unitInterval, ℝ)) : ℝ :=
    if h : k ∈ I then f ⟨k, h⟩ (W t x - W s x) else 1
  let Gk (k : κ) (x : ℕ → C(unitInterval, ℝ)) : ℝ :=
    ∏ j ∈ J.attach.filter (fun j ↦ j.val.2 = k), g j (W j.val.1 x)
  have hFk_meas (k : κ) : Measurable (Fk k) := by
    by_cases hk : k ∈ I
    · simp only [Fk, hk, ↓reduceDIte]
      exact (f ⟨k, hk⟩).continuous.measurable.comp
        ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s))
    · simp only [Fk, hk, ↓reduceDIte]; exact measurable_const
  have hGk_meas (k : κ) : Measurable (Gk k) :=
    Finset.measurable_prod _ fun j _ ↦
      (g j).continuous.measurable.comp (measurable_gluedWienerProcess j.val.1)
  have hFk_int (k : κ) : Integrable (Fk k) μ := by
    by_cases hk : k ∈ I
    · refine Integrable.of_bound (hFk_meas k).aestronglyMeasurable ‖f ⟨k, hk⟩‖
        (Eventually.of_forall fun x ↦ by simpa [Fk, hk] using (f ⟨k, hk⟩).norm_coe_le_norm _)
    · simp only [Fk, hk, ↓reduceDIte]; exact integrable_const 1
  have hGk_int (k : κ) : Integrable (Gk k) μ := by
    refine Integrable.of_bound (hGk_meas k).aestronglyMeasurable
      (∏ j ∈ J.attach.filter (fun j ↦ j.val.2 = k), ‖g j‖) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_prod]
    gcongr with j _
    exact (g j).norm_coe_le_norm _
  have hprod_F (η : κ → ℕ → C(unitInterval, ℝ)) :
      (∏ i : I, f i (W t (η i) - W s (η i))) = ∏ k : K, Fk k (η k) := by
    rw [Finset.prod_coe_sort K (fun k ↦ Fk k (η k)),
      ← Finset.prod_subset (Finset.subset_union_left (s₂ := J.image Prod.snd))
        (fun k _ hk ↦ by simp [Fk, hk]), ← Finset.prod_attach I]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Fk, i.property]
  have hprod_G (η : κ → ℕ → C(unitInterval, ℝ)) :
      (∏ j : J, g j (W j.val.1 (η j.val.2))) = ∏ k : K, Gk k (η k) := by
    rw [Finset.prod_coe_sort K (fun k ↦ Gk k (η k))]
    have hmap : ∀ j ∈ J.attach, j.val.2 ∈ K := fun j _ ↦
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩)
    symm
    calc ∏ k ∈ K, ∏ j ∈ J.attach.filter (fun j ↦ j.val.2 = k), g j (W j.val.1 (η k))
        = ∏ k ∈ K, ∏ j ∈ J.attach.filter (fun j ↦ j.val.2 = k), g j (W j.val.1 (η j.val.2)) :=
          Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j hj ↦ by
            rw [(Finset.mem_filter.mp hj).2]
      _ = ∏ j ∈ J.attach, g j (W j.val.1 (η j.val.2)) := Finset.prod_fiberwise_of_maps_to hmap _
      _ = ∏ j : J, g j (W j.val.1 (η j.val.2)) := by rw [← Finset.univ_eq_attach]
  have hindK : iIndepFun (fun (k : K) (η : κ → ℕ → C(unitInterval, ℝ)) ↦ η k) P₀ :=
    (iIndepFun_infinitePi (P := fun _ : κ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp
      Subtype.val_injective
  have hfact_K (H : κ → (ℕ → C(unitInterval, ℝ)) → ℝ) (hHm : ∀ k, Measurable (H k)) :
      P₀[fun η ↦ ∏ k : K, H k (η k)] = ∏ k : K, μ[H k] := by
    have hi : iIndepFun (fun (k : K) η ↦ H k (η k)) P₀ :=
      hindK.comp (fun k ↦ H k) (fun k ↦ hHm k)
    rw [hi.integral_fun_prod_eq_prod_integral
      (fun k ↦ ((hHm k).comp (measurable_pi_apply _)).aestronglyMeasurable)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have himg := integral_map (measurable_pi_apply k.val).aemeasurable (hHm k).aestronglyMeasurable
      (μ := P₀)
    rw [(measurePreserving_eval_infinitePi (fun _ : κ ↦ μ) k.val).map_eq] at himg
    exact himg.symm
  have hsingle_k (k : K) : μ[fun x ↦ Fk k x * Gk k x] = μ[Fk k] * μ[Gk k] := by
    have hind_fg : IndepFun (Fk k) (Gk k) μ := by
      let φ : ℝ → ℝ := fun r ↦ if h : k.val ∈ I then f ⟨k.val, h⟩ r else 1
      let ψ : (Set.Iic s → ℝ) → ℝ := fun p ↦
        ∏ j ∈ J.attach.filter (fun j ↦ j.val.2 = k.val), g j (p j.val.1)
      have hφ : Measurable φ := by
        by_cases hk : k.val ∈ I
        · simp only [φ, hk, ↓reduceDIte]; exact (f ⟨k.val, hk⟩).continuous.measurable
        · simp only [φ, hk, ↓reduceDIte]; exact measurable_const
      exact hsingle.comp hφ (Finset.measurable_prod _ fun j _ ↦
        (g j).continuous.measurable.comp (measurable_pi_apply j.val.1))
    simpa only [ContinuousLinearMap.mul_apply'] using
      hind_fg.integral_bilin (hFk_int k) (hGk_int k) (ContinuousLinearMap.mul ℝ ℝ)
  have hF_eq : (∏ i : I, (f i) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W t (η i) - W s (η i)) =
      fun η ↦ ∏ k : K, Fk k (η k) := by
    ext η; simp only [Finset.prod_apply, Function.comp_apply]; exact hprod_F η
  have hG_eq : (∏ j : J, (g j) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W j.val.1 (η j.val.2)) =
      fun η ↦ ∏ k : K, Gk k (η k) := by
    ext η; simp only [Finset.prod_apply, Function.comp_apply]; exact hprod_G η
  have hlhs_eq :
      ((∏ i : I, (f i) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W t (η i) - W s (η i)) *
        (∏ j : J, (g j) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W j.val.1 (η j.val.2))) =
      fun η ↦ ∏ k : K, (Fk k (η k) * Gk k (η k)) := by
    ext η; rw [Pi.mul_apply, hF_eq, hG_eq, Finset.prod_mul_distrib]
  change P₀[(∏ i : I, (f i) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W t (η i) - W s (η i)) *
      (∏ j : J, (g j) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W j.val.1 (η j.val.2))] =
    P₀[∏ i : I, (f i) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W t (η i) - W s (η i)] *
      P₀[∏ j : J, (g j) ∘ fun η : κ → ℕ → C(unitInterval, ℝ) ↦ W j.val.1 (η j.val.2)]
  rw [hlhs_eq, hF_eq, hG_eq,
    hfact_K (fun k x ↦ Fk k x * Gk k x) (fun k ↦ (hFk_meas k).mul (hGk_meas k)),
    hfact_K Fk hFk_meas, hfact_K Gk hGk_meas, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ hsingle_k k

/-- **Unconditional realization of a normal cylindrical Brownian motion.** For any index type
`κ : Type u`, there exist a nontrivial probability space `(Ω, mΩ, P)` in the same universe `u`,
a right-continuous ambient-null-augmented filtration `ℱ`, and a normal cylindrical Brownian motion
`β : κ → ℝ≥0 → Ω → ℝ`. -/
theorem exists_isNormalCylindricalBrownian.{u} (κ : Type u) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ),
      @IsNormalCylindricalBrownian Ω κ mΩ ℱ β P := by
  let mB : MeasurableSpace (ULift.{u} Bool) := ⊤
  let Ω := ULift.{u} Bool × (κ → ℕ → C(unitInterval, ℝ))
  let mΩ : MeasurableSpace Ω := mB.prod inferInstance
  let P₀ : Measure (κ → ℕ → C(unitInterval, ℝ)) :=
    Measure.infinitePi fun _ : κ ↦ stdWienerInfinitePi
  let P : @Measure Ω mΩ :=
    @Measure.prod (ULift.{u} Bool) (κ → ℕ → C(unitInterval, ℝ)) mB inferInstance
      (@Measure.dirac (ULift.{u} Bool) mB (ULift.up true)) P₀
  have hNontriv : Nontrivial Ω :=
    ⟨(ULift.up true, fun _ _ ↦ 0), (ULift.up false, fun _ _ ↦ 0),
      fun h ↦ Bool.noConfusion (congrArg (fun p : Ω ↦ p.1.down) h)⟩
  let : MeasurableSpace (ULift.{u} Bool) := mB
  have hP_prob : @IsProbabilityMeasure Ω mΩ P := Measure.prod.instIsProbabilityMeasure _ _
  let β : κ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ gluedWienerProcess t (ω.2 k)
  have hmp_snd : MeasurePreserving (Prod.snd : Ω → (κ → ℕ → C(unitInterval, ℝ))) P P₀ :=
    MeasureTheory.measurePreserving_snd
  have hmeas_β (k : κ) (t : ℝ≥0) : Measurable (β k t) :=
    (measurable_gluedWienerProcess t).comp ((measurable_pi_apply k).comp measurable_snd)
  let ℱ₀ : Filtration ℝ≥0 mΩ :=
    { seq t := ⨆ u ≤ t, ⨆ k : κ, MeasurableSpace.comap (β k u) inferInstance
      mono' s t hst := iSup₂_le fun u hus ↦ le_iSup₂_of_le u (hus.trans hst) le_rfl
      le' t := iSup₂_le fun u _ ↦ iSup_le fun k ↦ (hmeas_β k u).comap_le }
  have hiIndep_paths : iIndepFun (fun k ω t ↦ β k t ω) P := by
    let Y (k : κ) (η : κ → ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) : ℝ := gluedWienerProcess t (η k)
    have hYm (k : κ) : Measurable (Y k) :=
      measurable_pi_iff.mpr fun t ↦ (measurable_gluedWienerProcess t).comp (measurable_pi_apply k)
    have h0 : iIndepFun Y P₀ :=
      iIndepFun_infinitePi (P := fun _ : κ ↦ stdWienerInfinitePi)
        (X := fun _ x t ↦ gluedWienerProcess t x)
        (fun _ ↦ measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h0 ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, (fun ω t ↦ β i t ω) ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) := by ext ω; simp [β, Y]
    have hms : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ hYm i (hsets i hi)
    rw [hpre, hmp_snd.measure_preimage hms.nullMeasurableSet, h0 S (sets := sets) hsets]
    exact Finset.prod_congr rfl fun i hi ↦
      (hmp_snd.measure_preimage (hYm i (hsets i hi)).nullMeasurableSet).symm
  have hpre : IsCylindricalPreBrownian ℱ₀ β P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      have hmp_k : MeasurePreserving (fun ω : Ω ↦ ω.2 k) P stdWienerInfinitePi :=
        (measurePreserving_eval_infinitePi (fun _ : κ ↦ stdWienerInfinitePi) k).comp hmp_snd
      exact ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp_k.hasLaw⟩
    · intro k t
      exact Measurable.of_comap_le (le_iSup₂_of_le t le_rfl
        (le_iSup (fun j : κ ↦ MeasurableSpace.comap (β j t) inferInstance) k))
    · intro s t hst
      let X₀ : (κ → ℕ → C(unitInterval, ℝ)) → (κ → ℝ) :=
        fun η k ↦ gluedWienerProcess t (η k) - gluedWienerProcess s (η k)
      let Z₀ : (κ → ℕ → C(unitInterval, ℝ)) → (Set.Iic s × κ → ℝ) :=
        fun η p ↦ gluedWienerProcess p.1 (η p.2)
      have hX₀m : Measurable X₀ := measurable_pi_iff.mpr fun k ↦
        ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comp
          (measurable_pi_apply k)
      have hZ₀m : Measurable Z₀ := measurable_pi_iff.mpr fun p ↦
        (measurable_gluedWienerProcess p.1).comp (measurable_pi_apply p.2)
      have hind0 : IndepFun (X₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd) P := by
        have h := indepFun_infinitePi_gluedWienerProcess_shift (κ := κ) hst
        rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
        intro A B hA hB
        rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
          hmp_snd.measure_preimage ((hX₀m hA).inter (hZ₀m hB)).nullMeasurableSet,
          hmp_snd.measure_preimage (hX₀m hA).nullMeasurableSet,
          hmp_snd.measure_preimage (hZ₀m hB).nullMeasurableSet]
        exact h A B hA hB
      have hind1 : Indep (.comap (fun ω (k : κ) ↦ β k t ω - β k s ω) inferInstance)
          (.comap (fun ω (p : Set.Iic s × κ) ↦ β p.2 p.1 ω) inferInstance) P :=
        (IndepFun_iff_Indep _ _ _).mp hind0
      refine indep_of_indep_of_le_right hind1 (iSup₂_le fun u hus ↦ iSup_le fun k ↦ ?_)
      have hcomp : β k u = (fun f : Set.Iic s × κ → ℝ ↦ f (⟨u, hus⟩, k)) ∘
          (fun ω (p : Set.Iic s × κ) ↦ β p.2 p.1 ω) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply ((⟨u, hus⟩ : Set.Iic s), k)).comap_le
    · intro k l hkl s t _
      exact (hiIndep_paths.indepFun hkl).comp
        ((measurable_pi_apply t).sub (measurable_pi_apply s))
        ((measurable_pi_apply t).sub (measurable_pi_apply s))
  have hcont (k : κ) (ω : Ω) : Continuous (β k · ω) := continuous_gluedWienerProcess (ω.2 k)
  let ℱ : Filtration ℝ≥0 mΩ := (ℱ₀.ambientNullAugmentation P).rightCont
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, β, hP_prob,
    hpre.ambientNullAugmentation.rightCont hcont, hcont, hiIndep_paths, ?_, inferInstance⟩
  intro N hN hPN
  exact (ℱ₀.ambientNullAugmentation P).le_rightCont 0 N
    (ℱ₀.measurableSet_ambientNullAugmentation_of_null P 0 hN hPN)

/-- Negative non-tautology witness: repeating a single scalar process `W` across any nontrivial
mode index type `κ` fails `ProbabilityTheory.IsNormalCylindricalBrownian`. -/
theorem not_isNormalCylindricalBrownian_const_of_nontrivial [Nontrivial κ]
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    ¬ IsNormalCylindricalBrownian ℱ (fun _ : κ ↦ W) P := by
  intro hβ
  obtain ⟨k⟩ := (inferInstance : Nonempty κ)
  exact not_isCylindricalPreBrownian_const_of_nontrivial
    (hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal k) hβ.isCylindricalPreBrownian

end NormalCylindricalBrownian

/-! ### Strong progressivity on `[0, T]` and continuous sup-moment processes -/

section StronglyProgressiveOn

variable {Ω E F V : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- A process `u : ℝ≥0 → Ω → E` is **strongly progressive on `[0, T]`** relative to `ℱ` if for
every `t ≤ T`, the restriction `(s, ω) ↦ u s ω` on `Set.Iic t × Ω` is strongly measurable with
respect to `Subtype.instMeasurableSpace.prod (ℱ t)`. -/
def IsStronglyProgressiveOn [TopologicalSpace E] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (u : ℝ≥0 → Ω → E) : Prop :=
  ∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
    (fun p : Set.Iic t × Ω ↦ u p.1 p.2)

/-- Definitional equality unfolding `ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem isStronglyProgressiveOn_def [TopologicalSpace E] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (u : ℝ≥0 → Ω → E) :
    IsStronglyProgressiveOn ℱ T u =
      (∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ u p.1 p.2)) := rfl

/-- Characterization of `ProbabilityTheory.IsStronglyProgressiveOn` by joint strong measurability
on `Set.Iic t × Ω` for every `t ≤ T`. -/
@[simp, grind =]
theorem isStronglyProgressiveOn_iff [TopologicalSpace E] {u : ℝ≥0 → Ω → E} :
    IsStronglyProgressiveOn ℱ T u ↔
      ∀ t ≤ T, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Set.Iic t × Ω ↦ u p.1 p.2) := Iff.rfl

/-- Every constant process is strongly progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_const [TopologicalSpace E] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (x : E) : IsStronglyProgressiveOn ℱ T (fun _ _ ↦ x) :=
  fun _ _ ↦ stronglyMeasurable_const

/-- Global strong progressivity restricts to strong progressivity on `[0, T]`. -/
theorem IsStronglyProgressiveOn.of_isStronglyProgressive [TopologicalSpace E] {u : ℝ≥0 → Ω → E}
    (hu : IsStronglyProgressive ℱ u) : IsStronglyProgressiveOn ℱ T u :=
  fun t _ ↦ hu t

/-- A process strongly progressive on `[0, T]` is `ℱ t`-strongly measurable at every `t ≤ T`. -/
theorem IsStronglyProgressiveOn.stronglyAdapted [TopologicalSpace E] {u : ℝ≥0 → Ω → E}
    (hu : IsStronglyProgressiveOn ℱ T u) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (u t) := by
  have hcomp : u t = (fun p : Set.Iic t × Ω ↦ u p.1 p.2) ∘
      fun ω ↦ (⟨t, Set.mem_Iic.mpr le_rfl⟩, ω) := rfl
  rw [hcomp]
  exact (hu t ht).comp_measurable (@measurable_prodMk_left _ _ Subtype.instMeasurableSpace (ℱ t) _)

/-- Composing a process strongly progressive on `[0, T]` with a continuous map preserves strong
progressivity on `[0, T]`. -/
theorem IsStronglyProgressiveOn.comp_continuous [TopologicalSpace E] [TopologicalSpace F]
    {u : ℝ≥0 → Ω → E} {f : E → F} (hu : IsStronglyProgressiveOn ℱ T u) (hf : Continuous f) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ f (u t ω)) :=
  fun t ht ↦ hf.comp_stronglyMeasurable (hu t ht)

/-- Pointwise addition preserves `ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem IsStronglyProgressiveOn.add [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {u v : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) (hv : IsStronglyProgressiveOn ℱ T v) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ u t ω + v t ω) :=
  fun t ht ↦ (hu t ht).add (hv t ht)

/-- Pointwise subtraction preserves `ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem IsStronglyProgressiveOn.sub [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {u v : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) (hv : IsStronglyProgressiveOn ℱ T v) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ u t ω - v t ω) :=
  fun t ht ↦ (hu t ht).sub (hv t ht)

/-- Pointwise scalar multiplication by a strongly progressive real process preserves
`ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem IsStronglyProgressiveOn.smul [TopologicalSpace E] [SMul ℝ E] [ContinuousSMul ℝ E]
    {c : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → E} (hc : IsStronglyProgressiveOn ℱ T c)
    (hu : IsStronglyProgressiveOn ℱ T u) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ c t ω • u t ω) :=
  fun t ht ↦ (hc t ht).smul (hu t ht)

/-- Pointwise norm preserves `ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem IsStronglyProgressiveOn.norm [SeminormedAddCommGroup E] {u : ℝ≥0 → Ω → E}
    (hu : IsStronglyProgressiveOn ℱ T u) : IsStronglyProgressiveOn ℱ T (fun t ω ↦ ‖u t ω‖) :=
  fun t ht ↦ (hu t ht).norm

/-- Pointwise real inner product preserves `ProbabilityTheory.IsStronglyProgressiveOn`. -/
theorem IsStronglyProgressiveOn.inner [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) (hv : IsStronglyProgressiveOn ℱ T v) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ ⟪u t ω, v t ω⟫_ℝ) :=
  fun t ht ↦ (hu t ht).inner (hv t ht)

/-- Extending a strongly progressive process on `[0, T]` by `0` outside `[0, T]` yields a jointly
strongly measurable map on `ℝ × Ω`. -/
theorem IsStronglyProgressiveOn.stronglyMeasurable_indicator_Icc [TopologicalSpace E] [Zero E]
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) :
    StronglyMeasurable
      (fun p : ℝ × Ω ↦ (Set.Icc (0 : ℝ) T).indicator (fun s ↦ u s.toNNReal p.2) p.1) := by
  let φ : ℝ × Ω → Set.Iic T × Ω := fun p ↦ (⟨min p.1.toNNReal T, min_le_right _ _⟩, p.2)
  have hφ : Measurable φ :=
    (((continuous_real_toNNReal.measurable.comp measurable_fst).min
      measurable_const).subtype_mk).prodMk measurable_snd
  have hbase : StronglyMeasurable (fun p : ℝ × Ω ↦ u (min p.1.toNNReal T) p.2) :=
    ((hu T le_rfl).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable hφ
  have hind := hbase.indicator (s := Set.Icc (0 : ℝ) T ×ˢ Set.univ)
    (measurableSet_Icc.prod MeasurableSet.univ)
  have heq : ((Set.Icc (0 : ℝ) T ×ˢ Set.univ).indicator
      (fun p : ℝ × Ω ↦ u (min p.1.toNNReal T) p.2)) =
      fun p : ℝ × Ω ↦ (Set.Icc (0 : ℝ) T).indicator (fun s ↦ u s.toNNReal p.2) p.1 := by
    ext p
    by_cases hp : p.1 ∈ Set.Icc (0 : ℝ) T
    · have hmem : p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set Ω) := ⟨hp, trivial⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hp,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hp.2)]
    · have hnot : p ∉ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set Ω) := fun h ↦ hp h.1
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hp]
  exact heq ▸ hind

/-- **Carathéodory composition theorem for strongly progressive processes.** If
`g : ℝ≥0 → Ω → V → E` is strongly progressive on `[0, T]` for each `v : V` and continuous in `v`
for all `t ≤ T` and `ω : Ω`, and `u` is strongly progressive on `[0, T]`, then
`(t, ω) ↦ g t ω (u t ω)` is strongly progressive on `[0, T]`. -/
theorem IsStronglyProgressiveOn.comp_caratheodory [TopologicalSpace V] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {g : ℝ≥0 → Ω → V → E} {u : ℝ≥0 → Ω → V}
    (hg_prog : ∀ v : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ g t ω v))
    (hg_cont : ∀ t ≤ T, ∀ ω : Ω, Continuous (g t ω))
    (hu : IsStronglyProgressiveOn ℱ T u) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ g t ω (u t ω)) := by
  intro t ht
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hu_t : StronglyMeasurable[m] (fun p : Set.Iic t × Ω ↦ u p.1 p.2) := hu t ht
  let un := hu_t.approx
  refine @stronglyMeasurable_of_tendsto (Set.Iic t × Ω) E ℕ m _ _ atTop _ _
    (fun n p ↦ g p.1 p.2 (un n p)) _ (fun n ↦ ?_) ?_
  · let mR : MeasurableSpace (un n).range := ⊤
    let : MeasurableSpace (Set.Iic t × Ω) := m
    let : MeasurableSpace (un n).range := mR
    have : MeasurableSingletonClass (un n).range := ⟨fun _ ↦ trivial⟩
    have : Countable (un n).range := Finset.countable_toSet _
    have hunc : StronglyMeasurable[mR.prod m]
        (Function.uncurry fun (v : (un n).range) (p : Set.Iic t × Ω) ↦ g p.1 p.2 v.val) :=
      @stronglyMeasurable_uncurry_of_countable _ _ _ mR _ _ m _ _ fun v ↦ hg_prog v.val t ht
    have hpair : Measurable (fun p : Set.Iic t × Ω ↦
        ((⟨un n p, SimpleFunc.mem_range_self _ _⟩ : (un n).range), p)) := by
      refine Measurable.prodMk ?_ measurable_id
      intro S _
      have heq : (fun p : Set.Iic t × Ω ↦ (⟨un n p, SimpleFunc.mem_range_self _ _⟩ :
          (un n).range)) ⁻¹' S = ⋃ v ∈ (un n).range, ⋃ (_ : ∃ h, ⟨v, h⟩ ∈ S), un n ⁻¹' {v} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hp ↦ ⟨un n p, SimpleFunc.mem_range_self _ _, ⟨_, hp⟩, rfl⟩,
          fun ⟨v, _, ⟨_, hvp⟩, hpv⟩ ↦ by subst hpv; exact hvp⟩
      rw [heq]
      exact MeasurableSet.biUnion (un n).range.countable_toSet fun v _ ↦
        MeasurableSet.iUnion fun _ ↦ (un n).measurableSet_fiber v
    exact hunc.comp_measurable hpair
  · rw [tendsto_pi_nhds]
    intro p
    exact ((hg_cont p.1 (p.1.property.trans ht) p.2).tendsto (u p.1 p.2)).comp
        (hu_t.tendsto_approx p)

end StronglyProgressiveOn

section ContinuousSupMoment

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ≥0∞}

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Set.Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

/-- A process `X : ℝ≥0 → Ω → E` has **continuous `L^p` sup-moment on `[0, T]`** relative to
`(ℱ, P)` if `X t` is `ℱ t`-strongly measurable for all `t ≤ T`, every trajectory `t ↦ X t ω` is
continuous on `Set.Iic T`, and the running supremum `ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Iic T)`
belongs to `L^p(P)`. -/
def HasContinuousSupMoment (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (p : ℝ≥0∞)
    (X : ℝ≥0 → Ω → E) : Prop :=
  (∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) p P

/-- Definitional equality unfolding `ProbabilityTheory.HasContinuousSupMoment`. -/
theorem hasContinuousSupMoment_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (p : ℝ≥0∞)
    (X : ℝ≥0 → Ω → E) :
    HasContinuousSupMoment ℱ P T p X =
      ((∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
        MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) p P) := rfl

/-- Characterization of `ProbabilityTheory.HasContinuousSupMoment` by adaptedness, pathwise
continuity on `Set.Iic T`, and `L^p(P)` membership of the running supremum norm. -/
@[simp, grind =]
theorem hasContinuousSupMoment_iff {X : ℝ≥0 → Ω → E} :
    HasContinuousSupMoment ℱ P T p X ↔
      (∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) ∧
        MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) p P := Iff.rfl

/-- A `HasContinuousSupMoment` process on `[0, T]` is `ℱ t`-strongly measurable at every
`t ≤ T`. -/
theorem HasContinuousSupMoment.stronglyAdapted {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (X t) := hX.1 t ht

/-- Every trajectory `t ↦ X t ω` of a `HasContinuousSupMoment` process is continuous on
`Set.Iic T`. -/
theorem HasContinuousSupMoment.continuousOn_path {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T) := hX.2.1 ω

/-- The running supremum `ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Iic T)` of a `HasContinuousSupMoment`
process belongs to `L^p(P)`. -/
theorem HasContinuousSupMoment.memLp_sSup_norm {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) p P := hX.2.2

/-- Measurability of the running supremum `ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Iic T)` for any
strongly measurable process with continuous paths on `Set.Iic T`. -/
theorem measurable_sSup_norm_image_Iic {X : ℝ≥0 → Ω → E}
    (hX : ∀ t ≤ T, StronglyMeasurable (X t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Iic T)) :
    Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T)) := by
  have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  have heq (ω : Ω) :
      sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T) = ⨆ n : ℕ, ‖X (q n) ω‖ := by
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Set.Iic T) :=
      ((isCompact_Iic_nnreal T).image_of_continuousOn
        (continuous_norm.comp_continuousOn (hcont ω))).bddAbove
    have hbdd_q : BddAbove (Set.range fun n : ℕ ↦ ‖X (q n) ω‖) :=
      hbdd.mono (by rintro _ ⟨n, rfl⟩; exact Set.mem_image_of_mem _ (q n).property)
    refine le_antisymm (csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_)
      (ciSup_le fun n ↦ le_csSup hbdd (Set.mem_image_of_mem _ (q n).property))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hq_dense ⟨t, ht⟩)
    have hlim : Tendsto (fun k ↦ ‖X (u k) ω‖) atTop (𝓝 ‖X t ω‖) :=
      (((continuous_norm.comp_continuousOn (hcont ω)).domRestrict).tendsto ⟨t, ht⟩).comp hu_lim
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨n, hn⟩ := hu_mem k; exact hn ▸ le_ciSup hbdd_q n
  simp_rw [heq]
  exact Measurable.iSup fun n ↦ (hX (q n) (q n).property).norm.measurable

/-- The zero process satisfies `ProbabilityTheory.HasContinuousSupMoment` for every `p`. -/
theorem hasContinuousSupMoment_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (p : ℝ≥0∞) : HasContinuousSupMoment ℱ P T p (0 : ℝ≥0 → Ω → E) :=
  ⟨fun _ _ ↦ stronglyMeasurable_zero, fun _ ↦ continuousOn_const, by
    simp [Set.Nonempty.image_const (Set.nonempty_Iic (a := T))]⟩

/-- Every constant process satisfies `ProbabilityTheory.HasContinuousSupMoment` under a finite
measure `P`. -/
theorem hasContinuousSupMoment_const [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (p : ℝ≥0∞) (x : E) : HasContinuousSupMoment ℱ P T p (fun _ _ ↦ x) :=
  ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ ↦ continuousOn_const, by
    simpa [Set.Nonempty.image_const (Set.nonempty_Iic (a := T))] using
      (memLp_const ‖x‖ : MemLp (fun _ : Ω ↦ ‖x‖) p P)⟩

/-- Evaluating a `HasContinuousSupMoment` process at any `t ≤ T` gives an `L^p(P)` random
variable. -/
theorem HasContinuousSupMoment.memLp_eval {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) {t : ℝ≥0} (ht : t ≤ T) : MemLp (X t) p P := by
  refine hX.memLp_sSup_norm.mono' ((hX.stronglyAdapted ht).mono (ℱ.le t)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic T) :=
    ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hX.continuousOn_path ω))).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- Pointwise addition preserves `ProbabilityTheory.HasContinuousSupMoment`. -/
theorem HasContinuousSupMoment.add {X Y : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) (hY : HasContinuousSupMoment ℱ P T p Y) :
    HasContinuousSupMoment ℱ P T p (fun t ω ↦ X t ω + Y t ω) := by
  refine ⟨fun t ht ↦ (hX.1 t ht).add (hY.1 t ht), fun ω ↦ (hX.2.1 ω).add (hY.2.1 ω), ?_⟩
  have hmeas := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ ((hX.1 t ht).add (hY.1 t ht)).mono (ℱ.le t))
    (fun ω ↦ (hX.2.1 ω).add (hY.2.1 ω))
  refine (hX.2.2.add hY.2.2).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖X t ω + Y t ω‖) '' Set.Iic T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  refine csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨t, ht, hr⟩ ↦ ?_
  subst hr
  have hbx := ((isCompact_Iic_nnreal T).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hX.2.1 ω))).bddAbove
  have hby := ((isCompact_Iic_nnreal T).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hY.2.1 ω))).bddAbove
  exact (norm_add_le _ _).trans (add_le_add (le_csSup hbx (Set.mem_image_of_mem _ ht))
    (le_csSup hby (Set.mem_image_of_mem _ ht)))

/-- Pointwise subtraction preserves `ProbabilityTheory.HasContinuousSupMoment`. -/
theorem HasContinuousSupMoment.sub {X Y : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) (hY : HasContinuousSupMoment ℱ P T p Y) :
    HasContinuousSupMoment ℱ P T p (fun t ω ↦ X t ω - Y t ω) := by
  have hneg : HasContinuousSupMoment ℱ P T p (fun t ω ↦ -Y t ω) :=
    ⟨fun t ht ↦ (hY.1 t ht).neg, fun ω ↦ (hY.2.1 ω).neg, by simpa only [norm_neg] using hY.2.2⟩
  simpa only [sub_eq_add_neg] using hX.add hneg

/-- Every `HasContinuousSupMoment` process on `[0, T]` is strongly progressive on `[0, T]`. -/
theorem HasContinuousSupMoment.isStronglyProgressiveOn {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) : IsStronglyProgressiveOn ℱ T X := fun t ht ↦
  @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω E (Set.Iic t)
    _ _ _ _ _ _ _ (ℱ t) (fun (s : Set.Iic t) ω ↦ X s ω)
    (fun ω ↦ ((hX.2.1 ω).mono (Set.Iic_subset_Iic.mpr ht)).domRestrict)
    (fun s ↦ (hX.1 s (s.property.trans ht)).mono (ℱ.mono s.property))

/-- Continuity on `[0, T]` of the expected squared norm `t ↦ ∫ ω, ‖X t.toNNReal ω‖ ^ 2 ∂P` for
any `HasContinuousSupMoment` process with `p = 2`. -/
theorem continuousOn_integral_norm_sq_of_hasContinuousSupMoment {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T 2 X) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, ‖X t.toNNReal ω‖ ^ 2 ∂P) (Set.Icc (0 : ℝ) T) := by
  let U : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic T)
  have hU_int : Integrable (fun ω ↦ U ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hX.2.2.aestronglyMeasurable).mp hX.2.2
  rw [continuousOn_iff_continuous_domRestrict]
  refine MeasureTheory.continuous_of_dominated (bound := fun ω ↦ U ω ^ 2)
    (fun t ↦
      (hX.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr t.property.2)).aestronglyMeasurable.norm.pow
          2)
    (fun t ↦ Eventually.of_forall fun ω ↦ ?_) hU_int (Eventually.of_forall fun ω ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hX.2.1 ω))).bddAbove
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_csSup hbdd (Set.mem_image_of_mem _ (Real.toNNReal_le_iff_le_coe.mpr t.property.2))) 2
  · have hmaps : Set.MapsTo Real.toNNReal (Set.Icc (0 : ℝ) T) (Set.Iic T) :=
      fun s hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact ((((continuous_pow 2).comp continuous_norm).comp_continuousOn (hX.2.1 ω)).comp
      continuous_real_toNNReal.continuousOn hmaps).domRestrict

/-- Fubini swap `∫ ω, (∫ s in [0, t], ‖X s.toNNReal ω‖ ^ 2) ∂P =
∫ s in [0, t], (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P)` for `t ≤ T` and `HasContinuousSupMoment`
with `p = 2`. -/
theorem integral_setIntegral_norm_sq_swap_of_hasContinuousSupMoment [IsFiniteMeasure P]
    {t : ℝ≥0} (ht : t ≤ T) {X : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X) :
    ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖X s.toNNReal ω‖ ^ 2) ∂P =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) := by
  let U : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic T)
  have hU_int : Integrable (fun ω ↦ U ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hX.2.2.aestronglyMeasurable).mp hX.2.2
  let μt := volume.restrict (Set.Icc (0 : ℝ) t)
  have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Icc]⟩
  let g : Ω × ℝ → ℝ :=
    fun q ↦ ‖(Set.Icc (0 : ℝ) T).indicator (fun s ↦ X s.toNNReal q.1) q.2‖ ^ 2
  have hg_sm : StronglyMeasurable g :=
    (((hX.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc).comp_measurable
      measurable_swap).norm).pow 2
  have hg_int : Integrable g (P.prod μt) := by
    refine Integrable.mono' (hU_int.mul_prod (integrable_const (1 : ℝ) (μ := μt)))
      hg_sm.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
    by_cases hs : q.2 ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem hs]
      have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
        (continuous_norm.comp_continuousOn (hX.2.1 q.1))).bddAbove
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_csSup hbdd (Set.mem_image_of_mem _ (Real.toNNReal_le_iff_le_coe.mpr hs.2))) 2
    · rw [Set.indicator_of_notMem hs, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hswap := integral_integral_swap (f := fun ω s ↦ g (ω, s)) hg_int
  have hlhs : (∫ ω, (∫ s, g (ω, s) ∂μt) ∂P) =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖X s.toNNReal ω‖ ^ 2) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp [g, Set.indicator_of_mem (hsub hs)])
  have hrhs : (∫ s, (∫ ω, g (ω, s) ∂P) ∂μt) =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [g, Set.indicator_of_mem (hsub hs)]
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- Product-space `L^p` membership of a `HasContinuousSupMoment` process on
`(volume.restrict [0, T]).prod P`. -/
theorem HasContinuousSupMoment.memLp_prod [SFinite P] {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T p X) :
    MemLp (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2) p
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) := by
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  let U : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Set.Iic T)
  have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2) (μT.prod P) := by
    refine hX.isStronglyProgressiveOn.stronglyMeasurable_indicator_Icc.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with q hq
    exact Set.indicator_of_mem hq _
  have hU_prod : MemLp (fun q : ℝ × Ω ↦ U q.2) p (μT.prod P) := by
    have hU_asm : AEStronglyMeasurable U (Measure.map Prod.snd (μT.prod P)) := by
      rw [Measure.map_snd_prod]
      exact hX.2.2.aestronglyMeasurable.smul_measure _
    refine (memLp_map_measure_iff hU_asm measurable_snd.aemeasurable).mp ?_
    rw [Measure.map_snd_prod]
    exact hX.2.2.smul_measure (measure_ne_top μT Set.univ)
  refine hU_prod.mono' hsm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
    with q hq
  have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
    (continuous_norm.comp_continuousOn (hX.2.1 q.2))).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ (Real.toNNReal_le_iff_le_coe.mpr hq.2))

end ContinuousSupMoment

/-! ### Radial ball clamp and Hilbert–Schmidt step approximants -/

section ClampBall

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Radial retraction onto the closed ball of radius `r` centered at `0` in a real normed space. -/
noncomputable def clampBall (r : ℝ) (x : H) : H :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

/-- Definitional equality unfolding `ProbabilityTheory.clampBall`. -/
theorem clampBall_def (r : ℝ) (x : H) :
    clampBall r x = if ‖x‖ ≤ r then x else (r / ‖x‖) • x := rfl

/-- Radial ball clamping fixes the origin `0` for every radius `r`. -/
@[simp]
theorem clampBall_zero (r : ℝ) : clampBall r (0 : H) = 0 := by
  rw [clampBall_def]; split_ifs <;> simp

/-- For `r ≥ 0`, `clampBall r x` lies in the closed ball of radius `r`. -/
theorem norm_clampBall_le {r : ℝ} (hr : 0 ≤ r) (x : H) : ‖clampBall r x‖ ≤ r := by
  rw [clampBall_def]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖x‖ := hr.trans_lt (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ r hpos.ne']

/-- For `r ≥ 0`, the radial ball clamp `clampBall r : H → H` is continuous. -/
theorem continuous_clampBall {r : ℝ} (hr : 0 ≤ r) : Continuous (clampBall (H := H) r) := by
  rcases hr.eq_or_lt with rfl | hpos
  · have h0 : clampBall (H := H) 0 = 0 := by
      ext x; rw [clampBall_def]; split_ifs with h
      · exact norm_eq_zero.mp (le_antisymm h (norm_nonneg x))
      · simp
    rw [h0]; exact continuous_const
  · have heq : clampBall (H := H) r = fun x ↦ (r / max r ‖x‖) • x := by
      ext x; rw [clampBall_def]; split_ifs with h
      · rw [max_eq_left h, div_self hpos.ne', one_smul]
      · rw [max_eq_right (le_of_not_ge h)]
    rw [heq]
    exact (continuous_const.div (continuous_const.max continuous_norm)
      fun x ↦ (hpos.trans_le (le_max_left _ _)).ne').smul continuous_id

end ClampBall

section StepApprox

variable {Ω κ U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Piecewise-constant finite-mode Hilbert–Schmidt step operator approximant on half-open intervals
`(τ i, τ (i + 1)]` projected onto `F : Finset κ` in an orthonormal Hilbert basis `e`. -/
noncomputable def hsStepApprox (e : HilbertBasis κ ℝ U) (F : Finset κ) (τ : ℕ → ℝ≥0)
    (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) : U →L[ℝ] H :=
  ∑ i ∈ Finset.range n,
    (Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)).indicator
      (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i ω (e k))) s

/-- Definitional equality unfolding `ProbabilityTheory.hsStepApprox`. -/
theorem hsStepApprox_def (e : HilbertBasis κ ℝ U) (F : Finset κ) (τ : ℕ → ℝ≥0)
    (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) :
    hsStepApprox e F τ Ψ n s ω =
      ∑ i ∈ Finset.range n,
        (Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)).indicator
          (fun _ ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i ω (e k))) s := rfl

/-- The Hilbert–Schmidt step approximant of the zero integrand vanishes identically. -/
@[simp]
theorem hsStepApprox_zero_integrand (e : HilbertBasis κ ℝ U) (F : Finset κ) (τ : ℕ → ℝ≥0)
    (n : ℕ) (s : ℝ) (ω : Ω) : hsStepApprox e F τ (0 : ℕ → Ω → (U →L[ℝ] H)) n s ω = 0 := by
  simp [hsStepApprox_def]

end StepApprox

section StepApproxIntegral

variable {Ω κ U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma finiteRank_hilbertSchmidtNorm_sq (e : HilbertBasis κ ℝ U) (F : Finset κ)
    (v : κ → H) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)).hilbertSchmidtNorm ^ 2 =
      ∑ k ∈ F, ‖v k‖ ^ 2 := by
  let _ := ‹CompleteSpace H›
  classical
  let T : U →L[ℝ] H := ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)
  have hTe (j : κ) : T (e j) = if j ∈ F then v j else 0 := by
    simp only [T, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have horth (k : κ) : ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 :=
      orthonormal_iff_ite.mp e.orthonormal k j
    simp_rw [horth]
    by_cases hj : j ∈ F
    · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd hj h)]; simp [hj]
    · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]]; simp [hj]
  have hHS : T.IsHilbertSchmidt := by
    rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have htsum : (∑' j : κ, ‖T (e j)‖ₑ ^ 2) = ∑ j ∈ F, ‖v j‖ₑ ^ 2 := by
      rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [hTe j, hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hTe j, hj]
    rw [htsum]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top
  rw [← hHS.tsum_norm_sq_apply e, tsum_eq_sum (s := F) fun j hj ↦ by simp [hTe j, hj]]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hTe j, hj]

/-- **Exact squared Hilbert–Schmidt integral identity for `ProbabilityTheory.hsStepApprox`.** -/
theorem integral_hilbertSchmidtNorm_sq_hsStepApprox (e : HilbertBasis κ ℝ U) (F : Finset κ)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) (Ψ : ℕ → Ω → (U →L[ℝ] H))
    (t : ℝ≥0) (ω : Ω) :
    ∫ s in Set.Icc (0 : ℝ) t, (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 =
      ∑ i ∈ Finset.range n,
        ((min (τ (i + 1)) t : ℝ) - (min (τ i) t : ℝ)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 := by
  classical
  let I : ℕ → Set ℝ := fun i ↦ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  let T : ℕ → (U →L[ℝ] H) := fun i ↦ ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i ω (e k))
  have hdisj : Pairwise fun i j : Finset.range n ↦ Disjoint (I i.val) (I j.val) := by
    intro a b hab
    have hlt_disj {i j : ℕ} (hij : i < j) (hj : j < n) : Disjoint (I i) (I j) := by
      rw [Set.disjoint_left]
      intro s hsi hsj
      have hle : τ (i + 1) ≤ τ j :=
        hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hij).trans hj.le)) (Set.mem_Iic.mpr hj.le)
          (Nat.succ_le_of_lt hij)
      exact hsj.1.not_ge (hsi.2.trans (NNReal.coe_le_coe.mpr hle))
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hab) with h | h
    · exact hlt_disj h (Finset.mem_range.mp b.property)
    · exact (hlt_disj h (Finset.mem_range.mp a.property)).symm
  have hpt (s : ℝ) : (hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2 =
      ∑ i ∈ Finset.range n, (I i).indicator (fun _ ↦ ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2) s := by
    by_cases hmem : ∃ i ∈ Finset.range n, s ∈ I i
    · obtain ⟨i₀, hi₀, hsi₀⟩ := hmem
      have hnot (j : ℕ) (hj : j ∈ Finset.range n) (hji : j ≠ i₀) : s ∉ I j :=
        fun hsj ↦ Set.disjoint_left.mp
          (hdisj (show (⟨i₀, hi₀⟩ : Finset.range n) ≠ ⟨j, hj⟩ from
            fun h ↦ hji (congrArg Subtype.val h).symm))
          hsi₀ hsj
      have hlhs : hsStepApprox e F τ Ψ n s ω = T i₀ := by
        rw [hsStepApprox_def, Finset.sum_eq_single i₀
          (fun j hj hji ↦ Set.indicator_of_notMem (hnot j hj hji) _)
          (fun h ↦ absurd hi₀ h), Set.indicator_of_mem hsi₀]
      rw [hlhs, finiteRank_hilbertSchmidtNorm_sq, Finset.sum_eq_single i₀
        (fun j hj hji ↦ Set.indicator_of_notMem (hnot j hj hji) _)
        (fun h ↦ absurd hi₀ h), Set.indicator_of_mem hsi₀]
    · push Not at hmem
      have hlhs : hsStepApprox e F τ Ψ n s ω = 0 := by
        rw [hsStepApprox_def]
        exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hmem i hi) _
      rw [hlhs, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      exact (Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hmem i hi) _).symm
  simp_rw [hpt]
  rw [integral_finsetSum (Finset.range n) fun i _ ↦
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hstep : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)
  have hinter : Set.Icc (0 : ℝ) t ∩ I i =
      Set.Ioc ((min (τ i) t : ℝ)) ((min (τ (i + 1)) t : ℝ)) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, I, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hst⟩, h1, h2⟩
      exact ⟨min_lt_iff.mpr (Or.inl h1), le_min h2 hst⟩
    · rintro ⟨h1, h2⟩
      have hst : s ≤ t := h2.trans (min_le_right _ _)
      have hτi_lt : (τ i : ℝ) < s := by
        rcases min_lt_iff.mp h1 with h | h
        · exact h
        · linarith
      exact ⟨⟨(τ i).coe_nonneg.trans hτi_lt.le, hst⟩, hτi_lt, h2.trans (min_le_left _ _)⟩
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, hinter, smul_eq_mul,
    Real.volume_real_Ioc_of_le (min_le_min_right (t : ℝ) (NNReal.coe_le_coe.mpr hstep))]

end StepApproxIntegral

end ProbabilityTheory
