module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshPeeling

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multivariate Walsh Coefficient Decay and Pointwise Walsh Series

This module combines the 1D `b`-adic Walsh peeling identity (`WalshPeeling.lean`) with the
unanchored higher-order Sobolev spaces (`UnanchoredSobolev.lean`) to prove:

- The exact tensor-product peeling representation `QMC.walshCoeffMulti_eq_sum_peel` for mixed
  `C^α` functions on `[0, 1]^s`.
- Dick's multivariate Walsh coefficient decay bounds `QMC.norm_walshCoeffMulti_le` and
  `QMC.norm_walshCoeffMulti_le_sobolevNorm` in terms of the weighted Sobolev norm
  `‖F‖_{s, α, γ, q, ∞}` (`1 ≤ q ≤ ∞`).
- Absolute summability `QMC.summable_norm_walshCoeffMulti` and exact pointwise Walsh-series
  representation `QMC.walshMulti_tsum_eq` on `[0, 1)^s` for `α ≥ 2`.

## Main declarations

- `QMC.freqSupport`, `QMC.dickWeightMulti`, `QMC.walshPeelTensor`: multivariate frequency support,
  Dick weight, and tensor-product peeling kernel.
- `QMC.walshCoeffMulti_eq_sum_peel`: exact multivariate tensor-product peeling identity.
- `QMC.norm_walshCoeffMulti_le`, `QMC.norm_walshCoeffMulti_le_sobolevNorm`: Dick's higher-order
  multivariate Walsh coefficient decay bounds.
- `QMC.summable_norm_walshCoeffMulti`, `QMC.summable_walshCoeffMulti_mul`,
  `QMC.walshMulti_tsum_eq`: absolute summability and exact pointwise Walsh-series expansion on
  `[0, 1)^s`.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace QMC

/-! ### Multivariate frequency support, Dick weight, and peeling tensor -/

/-- Support of a frequency vector `k : Fin s → ℕ`, i.e., coordinates with `k j ≠ 0`. -/
@[expose]
def freqSupport {s : ℕ} (k : Fin s → ℕ) : Finset (Fin s) :=
  Finset.univ.filter fun j ↦ k j ≠ 0

lemma freqSupport_def {s : ℕ} (k : Fin s → ℕ) :
    freqSupport k = Finset.univ.filter fun j ↦ k j ≠ 0 := rfl

@[simp, grind =]
lemma mem_freqSupport {s : ℕ} {k : Fin s → ℕ} {j : Fin s} :
    j ∈ freqSupport k ↔ k j ≠ 0 := by
  simp [freqSupport]

@[simp, grind =]
lemma freqSupport_zero {s : ℕ} : freqSupport (0 : Fin s → ℕ) = ∅ := by
  ext j; simp

/-- Multivariate Dick weight `μ_{b, α}(k) = ∑_{j : Fin s} μ_{b, α}(k j)`. -/
@[expose]
def dickWeightMulti (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) : ℕ :=
  ∑ j : Fin s, dickWeight b α (k j)

lemma dickWeightMulti_def (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) :
    dickWeightMulti b α k = ∑ j : Fin s, dickWeight b α (k j) := rfl

@[simp, grind =]
lemma dickWeightMulti_zero (b α : ℕ) {s : ℕ} : dickWeightMulti b α (0 : Fin s → ℕ) = 0 := by
  simp [dickWeightMulti]

lemma dickWeightMulti_cons (b α : ℕ) {s : ℕ} (k₀ : ℕ) (k' : Fin s → ℕ) :
    dickWeightMulti b α (Fin.cons k₀ k') = dickWeight b α k₀ + dickWeightMulti b α k' := by
  simp [dickWeightMulti, Fin.sum_univ_succ]

/-- Tensor-product peeling weight `W_{b, α, k}(v, τ, y)` for `v ⊆ supp k` and
`τ ∈ sobolevTauSet α (supp k) v`: multiplies `walshPeelCoeff b α (k j) (τ j)` for `j ∈ supp k \ v`
and `walshPeelKernel b α (k j) (y j)` for `j ∈ v`. -/
@[expose]
noncomputable def walshPeelTensor (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) (v : Finset (Fin s))
    (τ : Fin s → ℕ) (y : Fin s → ℝ) : ℂ :=
  (∏ j ∈ freqSupport k \ v, walshPeelCoeff b α (k j) (τ j)) *
    (∏ j ∈ v, walshPeelKernel b α (k j) (y j))

lemma walshPeelTensor_def (b α : ℕ) {s : ℕ} (k : Fin s → ℕ) (v : Finset (Fin s))
    (τ : Fin s → ℕ) (y : Fin s → ℝ) :
    walshPeelTensor b α k v τ y =
      (∏ j ∈ freqSupport k \ v, walshPeelCoeff b α (k j) (τ j)) *
        (∏ j ∈ v, walshPeelKernel b α (k j) (y j)) := rfl

@[simp, grind =]
lemma walshPeelTensor_zero_dim (b α : ℕ) (k : Fin 0 → ℕ) (v : Finset (Fin 0))
    (τ : Fin 0 → ℕ) (y : Fin 0 → ℝ) :
    walshPeelTensor b α k v τ y = 1 := by
  have hv : v = ∅ := Finset.eq_empty_of_isEmpty v
  have hk : freqSupport k = ∅ := Finset.eq_empty_of_isEmpty _
  simp [walshPeelTensor, hv, hk]

lemma integrableOn_walshMulti_mul {b s : ℕ} (hb : 1 < b) (k : Fin s → ℕ)
    {F : (Fin s → ℝ) → ℝ} (hF : ContinuousOn F (unitCube s)) :
    IntegrableOn (fun x ↦ (F x : ℂ) * star (walshMulti b k x)) (unitCube s) volume := by
  have hmeas_w : AEStronglyMeasurable (fun x : Fin s → ℝ ↦ star (walshMulti b k x))
      (volume.restrict (unitCube s)) := by
    rw [show (fun x : Fin s → ℝ ↦ star (walshMulti b k x)) =
        fun x ↦ ∏ j : Fin s, star (walsh b (k j) (x j)) by
      ext x; simp [walshMulti_def]]
    refine Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin s)) fun j _ ↦ ?_
    have hj := aestronglyMeasurable_walsh_Icc (b := b) (k := k j) hb
    have hconj : AEStronglyMeasurable (fun t : ℝ ↦ star (walsh b (k j) t))
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable hj
    exact hconj.comp_measurePreserving (measurePreserving_eval_unitCube j)
  have hmeas_F : AEStronglyMeasurable (fun x : Fin s → ℝ ↦ (F x : ℂ))
      (volume.restrict (unitCube s)) :=
    (Complex.continuous_ofReal.comp_continuousOn hF).aestronglyMeasurable (measurableSet_unitCube s)
  have hcont_norm : ContinuousOn (fun x ↦ |F x|) (unitCube s) :=
    continuous_abs.comp_continuousOn hF
  refine (integrableOn_unitCube_of_continuousOn hcont_norm).mono'
    (AEStronglyMeasurable.mul (α := Fin s → ℝ) (β := ℂ) hmeas_F hmeas_w) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_walshMulti, mul_one]

/-- Integrability of `walshPeelTensor` against any continuous function on `unitCube s`. -/
private lemma integrableOn_walshPeelTensor_mul {b α : ℕ} (hb : 1 < b) (hα : 1 ≤ α) :
    ∀ {s : ℕ} (k : Fin s → ℕ) (v : Finset (Fin s)), v ⊆ freqSupport k → ∀ (τ : Fin s → ℕ)
      {H : (Fin s → ℝ) → ℝ}, ContinuousOn H (unitCube s) →
      IntegrableOn (fun y ↦ (H y : ℂ) * walshPeelTensor b α k v τ y) (unitCube s) volume
  | 0, k, v, _, τ, H, _ =>
    integrableOn_unitCube_of_continuousOn
      (G := fun y : Fin 0 → ℝ ↦ (H y : ℂ) * walshPeelTensor b α k v τ y)
      continuous_of_discreteTopology.continuousOn
  | s + 1, k, v, hv, τ, H, hH => by
    have hmeas_p : AEStronglyMeasurable
        (fun y : Fin (s + 1) → ℝ ↦ ∏ j ∈ v, walshPeelKernel b α (k j) (y j))
        (volume.restrict (unitCube (s + 1))) := by
      refine Finset.aestronglyMeasurable_fun_prod v fun j hj ↦ ?_
      have hint := (walshPeel_bounds hb α hα (mem_freqSupport.1 (hv hj))).2.2
      have hmeas1 : AEStronglyMeasurable (walshPeelKernel b α (k j))
          (volume.restrict (Icc (0 : ℝ) 1)) := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).1
          hint).aestronglyMeasurable
      exact hmeas1.comp_measurePreserving (measurePreserving_eval_unitCube j)
    have hmeas_t : AEStronglyMeasurable (walshPeelTensor b α k v τ)
        (volume.restrict (unitCube (s + 1))) := hmeas_p.const_mul _
    have hmeas_H : AEStronglyMeasurable (fun y : Fin (s + 1) → ℝ ↦ (H y : ℂ))
        (volume.restrict (unitCube (s + 1))) :=
      (Complex.continuous_ofReal.comp_continuousOn hH).aestronglyMeasurable
        (measurableSet_unitCube (s + 1))
    set C := ‖∏ j ∈ freqSupport k \ v, walshPeelCoeff b α (k j) (τ j)‖ *
      ∏ j ∈ v, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ)))
    have hcont_dom : ContinuousOn (fun y ↦ |H y| * C) (unitCube (s + 1)) :=
      (continuous_abs.comp_continuousOn hH).mul continuousOn_const
    refine (integrableOn_unitCube_of_continuousOn hcont_dom).mono'
      (AEStronglyMeasurable.mul (α := Fin (s + 1) → ℝ) (β := ℂ) hmeas_H hmeas_t) ?_
    refine ae_restrict_of_forall_mem (measurableSet_unitCube (s + 1)) fun y hy ↦ ?_
    rw [walshPeelTensor_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (abs_nonneg _)
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    have hyj : y j ∈ Icc (0 : ℝ) 1 := by rw [unitCube_def] at hy; exact hy j (Set.mem_univ _)
    exact (walshPeel_bounds hb α hα (mem_freqSupport.1 (hv hj))).2.1 (y j) hyj

/-- Pointwise bound on `‖walshPeelTensor b α k v τ y‖` on `[0, 1]^s`. -/
lemma norm_walshPeelTensor_le {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k : Fin s → ℕ) {v : Finset (Fin s)} (hv : v ⊆ freqSupport k) (τ : Fin s → ℕ)
    {y : Fin s → ℝ} (hy : y ∈ unitCube s) :
    ‖walshPeelTensor b α k v τ y‖ ≤
      (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [walshPeelTensor_def, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ j ∈ freqSupport k \ v, ‖walshPeelCoeff b α (k j) (τ j)‖ ≤
      ∏ j ∈ freqSupport k \ v, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
      (walshPeel_bounds hb α hα (mem_freqSupport.1 (Finset.mem_sdiff.1 hj).1)).1 (τ j)
  have h2 : ∏ j ∈ v, ‖walshPeelKernel b α (k j) (y j)‖ ≤
      ∏ j ∈ v, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
      (walshPeel_bounds hb α hα (mem_freqSupport.1 (hv hj))).2.1 (y j)
        (by rw [unitCube_def] at hy; exact hy j (Set.mem_univ _))
  calc (∏ j ∈ freqSupport k \ v, ‖walshPeelCoeff b α (k j) (τ j)‖) *
        (∏ j ∈ v, ‖walshPeelKernel b α (k j) (y j)‖)
      ≤ (∏ j ∈ freqSupport k \ v, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ)))) *
        (∏ j ∈ v, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ)))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (dickConst_pos hb α).le (by positivity))
    _ = ∏ j ∈ freqSupport k, (dickConst b α * (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ))) := by
        rw [Finset.prod_sdiff hv]
    _ = (dickConst b α) ^ (freqSupport k).card *
        ∏ j ∈ freqSupport k, (b : ℝ) ^ (-(dickWeight b α (k j) : ℤ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) := by
        congr 1
        have hsum_eq : ∑ j ∈ freqSupport k, (-(dickWeight b α (k j) : ℤ)) =
            -(dickWeightMulti b α k : ℤ) := by
          rw [dickWeightMulti_def, Finset.sum_neg_distrib, Nat.cast_sum]
          congr 1
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hkj0 : k j = 0 := by simpa [mem_freqSupport] using hj
          simp [hkj0]
        rw [← hsum_eq]
        clear hsum_eq
        induction (freqSupport k) using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.sum_insert hat, zpow_add₀ hbpos.ne', ih]

/-- Helper: lift `∫_0^1 (∫_{unitCube s} pc(t, y) * T(y) dy) * w(t) dt` to `unitCube (s + 1)`. -/
private lemma peel_fubini_lift {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k' : Fin s → ℕ) {v' : Finset (Fin s)} (hv' : v' ⊆ freqSupport k') (τ' : Fin s → ℕ)
    {G : (Fin (s + 1) → ℝ) → ℝ} (hG : ContinuousOn G (unitCube (s + 1)))
    {w : ℝ → ℂ} (hw : IntervalIntegrable w volume 0 1)
    {Cw : ℝ} (hCw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ Cw) :
    ∫ t in (0 : ℝ)..1,
        (∫ y in unitCube s,
          (partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y : ℂ) *
            walshPeelTensor b α k' v' τ' y) * w t =
      ∫ x in unitCube (s + 1),
        (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ) *
          (w (x 0) * walshPeelTensor b α k' v' τ' (Fin.tail x)) := by
  have hGj : ContinuousOn (Function.uncurry fun t z ↦ G (Fin.cons t z))
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) :=
    hG.comp (continuous_finCons continuous_fst continuous_snd).continuousOn
      fun p hp ↦ cons_mem_unitCube hp.1 hp.2
  have hpc := continuousOn_partialCubeIntegral_param isCompact_Icc v' hGj
  have hpc_x : ContinuousOn (fun x : Fin (s + 1) → ℝ ↦
      partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x)) (unitCube (s + 1)) :=
    hpc.comp ((continuous_apply 0).prodMk
      (continuous_pi fun i ↦ continuous_apply i.succ)).continuousOn
      fun x hx ↦ ⟨by rw [unitCube_def] at hx; exact hx 0 (Set.mem_univ _), tail_mem_unitCube hx⟩
  have hmeas_pc : AEStronglyMeasurable (fun x : Fin (s + 1) → ℝ ↦
      (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ))
      (volume.restrict (unitCube (s + 1))) :=
    (Complex.continuous_ofReal.comp_continuousOn hpc_x).aestronglyMeasurable
      (measurableSet_unitCube (s + 1))
  have hmeas_w0 : AEStronglyMeasurable (fun x : Fin (s + 1) → ℝ ↦ w (x 0))
      (volume.restrict (unitCube (s + 1))) := by
    have hw1 : AEStronglyMeasurable w (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).1
        hw).aestronglyMeasurable
    exact hw1.comp_measurePreserving (measurePreserving_eval_unitCube 0)
  have hmeas_tens : AEStronglyMeasurable
      (fun x : Fin (s + 1) → ℝ ↦ walshPeelTensor b α k' v' τ' (Fin.tail x))
      (volume.restrict (unitCube (s + 1))) := by
    have ht1 : AEStronglyMeasurable (walshPeelTensor b α k' v' τ')
        (volume.restrict (unitCube s)) := by
      simpa using (integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ'
        (H := fun _ ↦ (1 : ℝ)) continuousOn_const).aestronglyMeasurable
    exact ht1.comp_measurePreserving (measurePreserving_tail_unitCube s)
  set C := (dickConst b α) ^ (freqSupport k').card * (b : ℝ) ^ (-(dickWeightMulti b α k' : ℤ))
  have hdom : ContinuousOn (fun x ↦
      |partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x)| * (|Cw| * C))
      (unitCube (s + 1)) :=
    (continuous_abs.comp_continuousOn hpc_x).mul continuousOn_const
  have hint_x : IntegrableOn (fun x : Fin (s + 1) → ℝ ↦
      (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ) *
        (w (x 0) * walshPeelTensor b α k' v' τ' (Fin.tail x))) (unitCube (s + 1)) volume := by
    refine (integrableOn_unitCube_of_continuousOn hdom).mono'
      (AEStronglyMeasurable.mul (α := Fin (s + 1) → ℝ) (β := ℂ) hmeas_pc
        (AEStronglyMeasurable.mul (α := Fin (s + 1) → ℝ) (β := ℂ) hmeas_w0 hmeas_tens)) ?_
    refine ae_restrict_of_forall_mem (measurableSet_unitCube (s + 1)) fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖w (x 0)‖ ≤ |Cw| :=
      (hCw (x 0) (by rw [unitCube_def] at hx; exact hx 0 (Set.mem_univ _))).trans (le_abs_self Cw)
    exact mul_le_mul h1 (norm_walshPeelTensor_le hb hα k' hv' τ' (tail_mem_unitCube hx))
      (norm_nonneg _) (abs_nonneg Cw)
  rw [setIntegral_unitCube_succ hint_x]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Fin.cons_zero, Fin.tail_cons, ← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ by ring

/-- Helper: move `∫_0^1` inside `partialCubeIntegral` when `0 ∉ v`. -/
private lemma peel_fubini_mean {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k' : Fin s → ℕ) {v' : Finset (Fin s)} (hv' : v' ⊆ freqSupport k') (τ' : Fin s → ℕ)
    {G : (Fin (s + 1) → ℝ) → ℝ} (hG : ContinuousOn G (unitCube (s + 1))) :
    ∫ t in (0 : ℝ)..1,
        ∫ y in unitCube s,
          (partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y : ℂ) *
            walshPeelTensor b α k' v' τ' y =
      ∫ x in unitCube (s + 1),
        (((∫ t in (0 : ℝ)..1,
            partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) (Fin.tail x)) : ℝ) : ℂ) *
          walshPeelTensor b α k' v' τ' (Fin.tail x) := by
  have h1 := peel_fubini_lift hb hα k' hv' τ' hG (w := fun _ ↦ (1 : ℂ)) intervalIntegrable_const
    (Cw := 1) fun _ _ ↦ by simp
  simp only [mul_one, one_mul] at h1
  have hGj : ContinuousOn (Function.uncurry fun t z ↦ G (Fin.cons t z))
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) :=
    hG.comp (continuous_finCons continuous_fst continuous_snd).continuousOn
      fun p hp ↦ cons_mem_unitCube hp.1 hp.2
  have hpc := continuousOn_partialCubeIntegral_param isCompact_Icc v' hGj
  have hpc_x : ContinuousOn (fun x : Fin (s + 1) → ℝ ↦
      partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x)) (unitCube (s + 1)) :=
    hpc.comp ((continuous_apply 0).prodMk
      (continuous_pi fun i ↦ continuous_apply i.succ)).continuousOn
      fun x hx ↦ ⟨by rw [unitCube_def] at hx; exact hx 0 (Set.mem_univ _), tail_mem_unitCube hx⟩
  have hmeas_pc : AEStronglyMeasurable (fun x : Fin (s + 1) → ℝ ↦
      (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ))
      (volume.restrict (unitCube (s + 1))) :=
    (Complex.continuous_ofReal.comp_continuousOn hpc_x).aestronglyMeasurable
      (measurableSet_unitCube (s + 1))
  have hmeas_tens : AEStronglyMeasurable
      (fun x : Fin (s + 1) → ℝ ↦ walshPeelTensor b α k' v' τ' (Fin.tail x))
      (volume.restrict (unitCube (s + 1))) := by
    have ht1 : AEStronglyMeasurable (walshPeelTensor b α k' v' τ')
        (volume.restrict (unitCube s)) := by
      simpa using (integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ'
        (H := fun _ ↦ (1 : ℝ)) continuousOn_const).aestronglyMeasurable
    exact ht1.comp_measurePreserving (measurePreserving_tail_unitCube s)
  set C := (dickConst b α) ^ (freqSupport k').card * (b : ℝ) ^ (-(dickWeightMulti b α k' : ℤ))
  have hint_x : IntegrableOn (fun x : Fin (s + 1) → ℝ ↦
      (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ) *
        walshPeelTensor b α k' v' τ' (Fin.tail x)) (unitCube (s + 1)) volume := by
    have hdom : ContinuousOn (fun x ↦
        |partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x)| * C)
        (unitCube (s + 1)) :=
      (continuous_abs.comp_continuousOn hpc_x).mul continuousOn_const
    refine (integrableOn_unitCube_of_continuousOn hdom).mono'
      (AEStronglyMeasurable.mul (α := Fin (s + 1) → ℝ) (β := ℂ) hmeas_pc hmeas_tens) ?_
    refine ae_restrict_of_forall_mem (measurableSet_unitCube (s + 1)) fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_walshPeelTensor_le hb hα k' hv' τ' (tail_mem_unitCube hx)) (abs_nonneg _)
  have hL : ∫ x in unitCube (s + 1),
      (partialCubeIntegral v' (fun z ↦ G (Fin.cons (x 0) z)) (Fin.tail x) : ℂ) *
        walshPeelTensor b α k' v' τ' (Fin.tail x) =
      ∫ y in unitCube s,
        (((∫ t in (0 : ℝ)..1, partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y) : ℝ) : ℂ) *
          walshPeelTensor b α k' v' τ' y := by
    rw [setIntegral_unitCube_succ_swap hint_x]
    refine setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ ?_
    simp only [Fin.cons_zero, Fin.tail_cons, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
  have hR : ∫ x in unitCube (s + 1),
      (((∫ t in (0 : ℝ)..1,
          partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) (Fin.tail x)) : ℝ) : ℂ) *
        walshPeelTensor b α k' v' τ' (Fin.tail x) =
      ∫ y in unitCube s,
        (((∫ t in (0 : ℝ)..1, partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y) : ℝ) : ℂ) *
          walshPeelTensor b α k' v' τ' y := by
    have hcont_mean : ContinuousOn (fun y : Fin s → ℝ ↦
        ∫ t in (0 : ℝ)..1, partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y) (unitCube s) := by
      have hc := continuousOn_partialCubeIntegral (v := v'.map ⟨Fin.succ, Fin.succ_injective s⟩) hG
      have hpre : (v'.map ⟨Fin.succ, Fin.succ_injective s⟩).preimage Fin.succ
          (Fin.succ_injective s).injOn = v' := by ext i; simp
      have h0not : (0 : Fin (s + 1)) ∉ v'.map ⟨Fin.succ, Fin.succ_injective s⟩ := by simp
      refine (hc.comp (continuous_finCons continuous_const continuous_id).continuousOn
        fun y hy ↦ cons_mem_unitCube ⟨le_rfl, zero_le_one⟩ hy).congr fun y _ ↦ ?_
      simp [partialCubeIntegral_succ_def, h0not, hpre]
    have hint_y : Integrable (fun y ↦
        (((∫ t in (0 : ℝ)..1, partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) y) : ℝ) : ℂ) *
          walshPeelTensor b α k' v' τ' y) (volume.restrict (unitCube s)) :=
      integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ' hcont_mean
    have hint_rhs : IntegrableOn (fun x : Fin (s + 1) → ℝ ↦
        (((∫ t in (0 : ℝ)..1,
            partialCubeIntegral v' (fun z ↦ G (Fin.cons t z)) (Fin.tail x)) : ℝ) : ℂ) *
          walshPeelTensor b α k' v' τ' (Fin.tail x)) (unitCube (s + 1)) volume :=
      (MeasurePreserving.integrable_comp_of_integrable
        (measurePreserving_tail_unitCube s) hint_y)
    rw [setIntegral_unitCube_succ hint_rhs]
    simp only [Fin.tail_cons, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h1, hL, hR]

/-- Continuity of `t ↦ ∫_{unitCube s} pc(t, y) * walshPeelTensor(y) dy` for continuous `G`. -/
private lemma peel_slice_continuousOn {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k' : Fin s → ℕ) {v' : Finset (Fin s)} (hv' : v' ⊆ freqSupport k') (τ' : Fin s → ℕ)
    {G : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ unitCube s)) :
    ContinuousOn (fun t ↦ ∫ y in unitCube s,
        (partialCubeIntegral v' (G t) y : ℂ) * walshPeelTensor b α k' v' τ' y)
      (Icc (0 : ℝ) 1) := by
  set C := (dickConst b α) ^ (freqSupport k').card * (b : ℝ) ^ (-(dickWeightMulti b α k' : ℤ))
  have hC_pos : 0 < C := mul_pos (pow_pos (dickConst_pos hb α) _) (by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    positivity)
  have hpc := continuousOn_partialCubeIntegral_param isCompact_Icc v' hG
  have huc := (isCompact_Icc.prod (isCompact_unitCube s)).uniformContinuousOn_of_continuous hpc
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / (2 * C)) (by positivity)
  refine ⟨δ, hδ, fun t ht htt₀ ↦ ?_⟩
  have hInt : ∀ u ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun y ↦ (partialCubeIntegral v' (G u) y : ℂ) *
          walshPeelTensor b α k' v' τ' y) (unitCube s) volume := fun u hu ↦
    integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ'
      (hpc.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hu, hy⟩)
  rw [dist_eq_norm, ← integral_sub (hInt t ht) (hInt t₀ ht₀)]
  have hpt : ∀ y ∈ unitCube s,
      ‖(partialCubeIntegral v' (G t) y : ℂ) * walshPeelTensor b α k' v' τ' y -
        (partialCubeIntegral v' (G t₀) y : ℂ) * walshPeelTensor b α k' v' τ' y‖ ≤ ε / 2 :=
    fun y hy ↦ by
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |partialCubeIntegral v' (G t) y - partialCubeIntegral v' (G t₀) y| ≤
          ε / (2 * C) := by
        have hd : dist (t, y) (t₀, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htt₀
        exact (hδ_spec (t, y) ⟨ht, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd).le
      calc _ ≤ (ε / (2 * C)) * C :=
            mul_le_mul h1 (norm_walshPeelTensor_le hb hα k' hv' τ' hy) (norm_nonneg _)
              (by positivity)
        _ = ε / 2 := by field_simp
  calc ‖∫ y in unitCube s, _‖
      ≤ ∫ y in unitCube s,
          ‖(partialCubeIntegral v' (G t) y : ℂ) * walshPeelTensor b α k' v' τ' y -
            (partialCubeIntegral v' (G t₀) y : ℂ) * walshPeelTensor b α k' v' τ' y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in unitCube s, (ε / 2) :=
        setIntegral_mono_on ((hInt t ht).sub (hInt t₀ ht₀)).norm
          (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
          (measurableSet_unitCube s) hpt
    _ = ε / 2 := by simp [Measure.real, volume_unitCube]
    _ < ε := by linarith

/-- Coordinate-0 derivative of `t ↦ ∫_{unitCube s} pc(t, y) * walshPeelTensor(y) dy`. -/
private lemma peel_slice_hasDerivAt {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k' : Fin s → ℕ) {v' : Finset (Fin s)} (hv' : v' ⊆ freqSupport k') (τ' : Fin s → ℕ)
    {G G' : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ unitCube s))
    (hG' : ContinuousOn (Function.uncurry G') (Icc (0 : ℝ) 1 ×ˢ unitCube s))
    (hderiv : ∀ z ∈ unitCube s, ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun w ↦ G w z) (G' u z) u)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun u ↦ ∫ y in unitCube s, (partialCubeIntegral v' (G u) y : ℂ) *
        walshPeelTensor b α k' v' τ' y)
      (∫ y in unitCube s, (partialCubeIntegral v' (G' t) y : ℂ) *
        walshPeelTensor b α k' v' τ' y) t := by
  set C := (dickConst b α) ^ (freqSupport k').card * (b : ℝ) ^ (-(dickWeightMulti b α k' : ℤ))
  have hpcG := continuousOn_partialCubeIntegral_param isCompact_Icc v' hG
  have hpcG' := continuousOn_partialCubeIntegral_param isCompact_Icc v' hG'
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod (isCompact_unitCube s)).image_of_continuousOn
    (continuous_abs.comp_continuousOn hG')).bddAbove
  have hInt : ∀ u ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun y ↦ (partialCubeIntegral v' (G u) y : ℂ) *
          walshPeelTensor b α k' v' τ' y) (unitCube s) volume := fun u hu ↦
    integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ'
      (hpcG.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hu, hy⟩)
  have hInt' : IntegrableOn (fun y ↦ (partialCubeIntegral v' (G' t) y : ℂ) *
        walshPeelTensor b α k' v' τ' y) (unitCube s) volume :=
    integrableOn_walshPeelTensor_mul hb hα k' v' hv' τ'
      (hpcG'.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨Set.Ioo_subset_Icc_self ht, hy⟩)
  let F_int : ℝ → (Fin s → ℝ) → ℂ := fun u y ↦
    (partialCubeIntegral v' (G u) y : ℂ) * walshPeelTensor b α k' v' τ' y
  let F'_int : ℝ → (Fin s → ℝ) → ℂ := fun u y ↦
    (partialCubeIntegral v' (G' u) y : ℂ) * walshPeelTensor b α k' v' τ' y
  have hdom : ∀ᵐ y ∂(volume : Measure (Fin s → ℝ)).restrict (unitCube s),
      ∀ u ∈ Ioo (0 : ℝ) 1, ‖F'_int u y‖ ≤ M * C :=
    ae_restrict_of_forall_mem (measurableSet_unitCube s) fun y hy u hu ↦ by
      dsimp only [F'_int]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_partialCubeIntegral_le v' (fun z hz ↦
        hM ⟨(u, z), ⟨Set.Ioo_subset_Icc_self hu, hz⟩, rfl⟩) y hy
      exact mul_le_mul h1 (norm_walshPeelTensor_le hb hα k' hv' τ' hy) (norm_nonneg _)
        ((abs_nonneg _).trans (hM ⟨(u, y), ⟨Set.Ioo_subset_Icc_self hu, hy⟩, rfl⟩))
  have hpt_deriv : ∀ᵐ y ∂(volume : Measure (Fin s → ℝ)).restrict (unitCube s),
      ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun w ↦ F_int w y) (F'_int u y) u :=
    ae_restrict_of_forall_mem (measurableSet_unitCube s) fun y hy u hu ↦
      ((hasDerivAt_partialCubeIntegral_param v' hG hG' hderiv y hy u hu).ofReal_comp).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
      (hInt u (Set.Ioo_subset_Icc_self hu)).aestronglyMeasurable)
    (hInt t (Set.Ioo_subset_Icc_self ht))
    hInt'.aestronglyMeasurable
    hdom
    (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
    hpt_deriv).2

/-- Continuity and coordinate-0 differentiability of the `(v', τ')`-slice peeling jet `Φ`. -/
private lemma peel_slice_jet_props {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    (k' : Fin s → ℕ) {v' : Finset (Fin s)} (hv' : v' ⊆ freqSupport k')
    {τ' : Fin s → ℕ} (hτ' : τ' ∈ sobolevTauSet α (freqSupport k') v')
    {F : (Fin (s + 1) → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    let Φ : ℕ → ℝ → ℂ := fun j t ↦
      ∫ y in unitCube s,
        (partialCubeIntegral v'
          (fun z ↦ mixedPartialDeriv (Fin.cons j (sobolevMultiIndex α (freqSupport k') v' τ'))
            F (Fin.cons t z)) y : ℂ) *
          walshPeelTensor b α k' v' τ' y
    (∀ j ≤ α, ContinuousOn (Φ j) (Icc (0 : ℝ) 1)) ∧
    (∀ j < α, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Φ j) (Φ (j + 1) t) t) := by
  intro Φ
  set ν' := sobolevMultiIndex α (freqSupport k') v' τ'
  have hν'_le : ∀ l, ν' l ≤ α :=
    sobolevMultiIndex_le fun r hr ↦ ((mem_sobolevTauSet.1 hτ' r).1 hr).2
  have hG_cont : ∀ j ≤ α, ContinuousOn
      (Function.uncurry fun t z ↦ mixedPartialDeriv (Fin.cons j ν') F (Fin.cons t z))
      (Icc (0 : ℝ) 1 ×ˢ unitCube s) := fun j hj ↦
    (hF.1 (Fin.cons j ν') fun i ↦ Fin.cases hj hν'_le i).comp
      (continuous_finCons continuous_fst continuous_snd).continuousOn
      fun p hp ↦ cons_mem_unitCube hp.1 hp.2
  refine ⟨fun j hj ↦ peel_slice_continuousOn hb hα k' hv' τ' (hG_cont j hj),
    fun j hj t ht ↦ peel_slice_hasDerivAt hb hα k' hv' τ' (hG_cont j hj.le) (hG_cont (j + 1) hj)
      (fun z hz u hu ↦ hF.2.1 j ν' hj hν'_le z hz u hu) ht⟩

/-- Helper bijection lifting `v' ⊆ u'` to `v ⊆ u'.map succ`. -/
private lemma sum_powerset_map_succ {s : ℕ} (u' : Finset (Fin s)) (f : Finset (Fin (s + 1)) → ℂ) :
    ∑ v ∈ (u'.map ⟨Fin.succ, Fin.succ_injective s⟩).powerset, f v =
      ∑ v' ∈ u'.powerset, f (v'.map ⟨Fin.succ, Fin.succ_injective s⟩) := by
  refine (Finset.sum_nbij' (fun v' ↦ v'.map ⟨Fin.succ, Fin.succ_injective s⟩)
    (fun v ↦ v.preimage Fin.succ (Fin.succ_injective s).injOn) ?_ ?_ ?_ ?_ ?_).symm
  · intro v' hv'; rw [Finset.mem_powerset] at hv' ⊢; exact Finset.map_subset_map.2 hv'
  · intro v hv; rw [Finset.mem_powerset] at hv ⊢
    intro i hi; have := hv (Finset.mem_preimage.1 hi); simpa using this
  · intro v' _; ext i; simp
  · intro v hv; rw [Finset.mem_powerset] at hv
    ext i; refine Fin.cases ?_ (fun j ↦ by simp) i
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk,
      Fin.succ_ne_zero, and_false, exists_false, false_iff]
    intro h0; have := hv h0; simp at this
  · intro _ _; rfl

/-- Helper bijection lifting `v' ⊆ u'` to `insert 0 (v'.map succ)`. -/
private lemma sum_powerset_insert_zero {s : ℕ} (u' : Finset (Fin s))
    (f : Finset (Fin (s + 1)) → ℂ) :
    ∑ v ∈ Finset.image (insert 0) (u'.map ⟨Fin.succ, Fin.succ_injective s⟩).powerset, f v =
      ∑ v' ∈ u'.powerset, f (insert 0 (v'.map ⟨Fin.succ, Fin.succ_injective s⟩)) := by
  refine (Finset.sum_nbij' (fun v' ↦ insert 0 (v'.map ⟨Fin.succ, Fin.succ_injective s⟩))
    (fun v ↦ v.preimage Fin.succ (Fin.succ_injective s).injOn) ?_ ?_ ?_ ?_ ?_).symm
  · intro v' hv'; rw [Finset.mem_powerset] at hv'
    exact Finset.mem_image.2 ⟨v'.map ⟨Fin.succ, Fin.succ_injective s⟩,
      Finset.mem_powerset.2 (Finset.map_subset_map.2 hv'), rfl⟩
  · intro v hv; rw [Finset.mem_image] at hv
    rcases hv with ⟨w, hw, rfl⟩; rw [Finset.mem_powerset] at hw ⊢
    intro i hi; have := hw (by simpa using Finset.mem_preimage.1 hi); simpa using this
  · intro v' _; ext i; simp
  · intro v hv; rw [Finset.mem_image] at hv
    rcases hv with ⟨w, hw, rfl⟩; rw [Finset.mem_powerset] at hw
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  · intro _ _; rfl

/-- Exact multivariate tensor-product peeling representation of `walshCoeffMulti b k F` for a
mixed `C^α` function `F` on `[0, 1]^s` (exact linear identity in `F`). -/
theorem walshCoeffMulti_eq_sum_peel {b α : ℕ} (hb : 1 < b) (hα : 1 ≤ α) :
    ∀ {s : ℕ} (k : Fin s → ℕ) {F : (Fin s → ℝ) → ℝ}, IsMixedSmooth α F →
      walshCoeffMulti b k F =
        ∑ v ∈ (freqSupport k).powerset, ∑ τ ∈ sobolevTauSet α (freqSupport k) v,
          ∫ y in unitCube s,
            (partialCubeIntegral v
              (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y : ℂ) *
              walshPeelTensor b α k v τ y
  | 0, k, F, _ => by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [walshCoeffMulti_def, setIntegral_unitCube_zero]
    simp only [walshMulti_zero, star_one, mul_one, freqSupport_zero, Finset.powerset_empty,
      Finset.sum_singleton]
    have htau : sobolevTauSet α (∅ : Finset (Fin 0)) ∅ = {0} := by
      ext τ; simp [mem_sobolevTauSet, Subsingleton.elim τ 0]
    rw [htau, Finset.sum_singleton, setIntegral_unitCube_zero, partialCubeIntegral_zero_dim,
      mixedPartialDeriv_zero_dim, walshPeelTensor_zero_dim, mul_one]
  | s + 1, k, F, hF => by
    set k₀ := k 0
    set k' := Fin.tail k
    have hk_eq : k = Fin.cons k₀ k' := (Fin.cons_self_tail k).symm
    have hF_cont := isMixedSmooth_continuousOn hF
    rw [walshCoeffMulti_def, setIntegral_unitCube_succ (integrableOn_walshMulti_mul hb k hF_cont)]
    have hinner : ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ y in unitCube s, (F (Fin.cons t y) : ℂ) * star (walshMulti b k (Fin.cons t y)) =
          (walshCoeffMulti b k' (fun y ↦ F (Fin.cons t y))) * star (walsh b k₀ t) := fun t _ ↦ by
      rw [walshCoeffMulti_def, ← integral_mul_const]
      refine setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ ?_
      rw [hk_eq, walshMulti_cons, star_mul']; ring
    rw [intervalIntegral.integral_congr fun t ht ↦ hinner t (by rwa [uIcc_of_le zero_le_one] at ht)]
    have hih : ∀ t ∈ Icc (0 : ℝ) 1,
        walshCoeffMulti b k' (fun y ↦ F (Fin.cons t y)) =
          ∑ v' ∈ (freqSupport k').powerset, ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
            ∫ y in unitCube s,
              (partialCubeIntegral v'
                (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k') v' τ')
                  (fun z ↦ F (Fin.cons t z))) y : ℂ) *
                walshPeelTensor b α k' v' τ' y := fun t ht ↦
      walshCoeffMulti_eq_sum_peel hb hα k' (hF.2.2 t ht)
    let Φ : Finset (Fin s) → (Fin s → ℕ) → ℕ → ℝ → ℂ := fun v' τ' j t ↦
      ∫ y in unitCube s,
        (partialCubeIntegral v'
          (fun z ↦ mixedPartialDeriv (Fin.cons j (sobolevMultiIndex α (freqSupport k') v' τ'))
            F (Fin.cons t z)) y : ℂ) *
          walshPeelTensor b α k' v' τ' y
    have hΦ0 : ∀ v' τ' t,
        (∫ y in unitCube s,
          (partialCubeIntegral v'
            (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k') v' τ')
              (fun z ↦ F (Fin.cons t z))) y : ℂ) *
            walshPeelTensor b α k' v' τ' y) = Φ v' τ' 0 t := fun v' τ' t ↦ by
      simp only [Φ]
      refine setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ ?_
      have heq : (fun z ↦ mixedPartialDeriv
          (Fin.cons (0 : ℕ) (sobolevMultiIndex α (freqSupport k') v' τ')) F (Fin.cons t z)) =
          mixedPartialDeriv (sobolevMultiIndex α (freqSupport k') v' τ')
            (fun z ↦ F (Fin.cons t z)) := by
        ext z; rw [mixedPartialDeriv_cons, iteratedDeriv_zero]
      rw [heq]
    have hΦ_props : ∀ v' ∈ (freqSupport k').powerset,
        ∀ τ' ∈ sobolevTauSet α (freqSupport k') v',
        (∀ j ≤ α, ContinuousOn (Φ v' τ' j) (Icc (0 : ℝ) 1)) ∧
        (∀ j < α, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (Φ v' τ' j) (Φ v' τ' (j + 1) t) t) :=
      fun v' hv' τ' hτ' ↦ peel_slice_jet_props hb hα k' (Finset.mem_powerset.1 hv') hτ' hF
    have hint_walsh : IntervalIntegrable (fun t ↦ star (walsh b k₀ t)) volume 0 1 :=
      have hw := intervalIntegrable_walsh (b := b) (k := k₀) hb
      ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hw.1,
       Complex.conjCLE.toContinuousLinearMap.integrable_comp hw.2⟩
    have hrew : ∫ t in (0 : ℝ)..1,
        walshCoeffMulti b k' (fun y ↦ F (Fin.cons t y)) * star (walsh b k₀ t) =
        ∑ v' ∈ (freqSupport k').powerset, ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
          ∫ t in (0 : ℝ)..1, Φ v' τ' 0 t * star (walsh b k₀ t) := by
      have hcongr : ∫ t in (0 : ℝ)..1,
          walshCoeffMulti b k' (fun y ↦ F (Fin.cons t y)) * star (walsh b k₀ t) =
          ∫ t in (0 : ℝ)..1, ∑ v' ∈ (freqSupport k').powerset,
            ∑ τ' ∈ sobolevTauSet α (freqSupport k') v', Φ v' τ' 0 t * star (walsh b k₀ t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [hih t (by rwa [uIcc_of_le zero_le_one] at ht), Finset.sum_mul]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun τ' _ ↦ by rw [hΦ0]
      rw [hcongr, intervalIntegral.integral_finsetSum fun v' hv' ↦ by
        have hsum_raw := IntervalIntegrable.sum (sobolevTauSet α (freqSupport k') v')
          (f := fun τ' t ↦ Φ v' τ' 0 t * star (walsh b k₀ t)) (μ := volume) (a := 0) (b := 1)
          fun τ' hτ' ↦ hint_walsh.continuousOn_mul (by
            rw [uIcc_of_le (zero_le_one' ℝ)]
            exact (hΦ_props v' hv' τ' hτ').1 0 (Nat.zero_le _))
        exact ⟨hsum_raw.1.congr (Filter.Eventually.of_forall fun t ↦ Finset.sum_apply t _ _),
          hsum_raw.2.congr (Filter.Eventually.of_forall fun t ↦ Finset.sum_apply t _ _)⟩]
      refine Finset.sum_congr rfl fun v' hv' ↦
        intervalIntegral.integral_finsetSum fun τ' hτ' ↦
          hint_walsh.continuousOn_mul (by
            rw [uIcc_of_le (zero_le_one' ℝ)]
            exact (hΦ_props v' hv' τ' hτ').1 0 (Nat.zero_le _))
    rw [hrew]
    by_cases hk0 : k₀ = 0
    · have hsupp : freqSupport k = (freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩ := by
        ext i; refine Fin.cases (by simp [mem_freqSupport, k₀, hk0])
          (fun j ↦ by simp [mem_freqSupport, k', Fin.tail]) i
      rw [hsupp, sum_powerset_map_succ]
      refine Finset.sum_congr rfl fun v' hv' ↦ ?_
      set v := v'.map ⟨Fin.succ, Fin.succ_injective s⟩
      have hv_pre : v.preimage Fin.succ (Fin.succ_injective s).injOn = v' := by ext i; simp [v]
      have h0_not_v : (0 : Fin (s + 1)) ∉ v := by simp [v]
      have hbij_tau : ∀ f : (Fin (s + 1) → ℕ) → ℂ,
          ∑ τ ∈ sobolevTauSet α ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩) v, f τ =
            ∑ τ' ∈ sobolevTauSet α (freqSupport k') v', f (Fin.cons 0 τ') := by
        intro f
        refine (Finset.sum_nbij' (fun τ' ↦ Fin.cons 0 τ') Fin.tail ?_ ?_ ?_ ?_ ?_).symm
        · intro τ' hτ'; rw [mem_sobolevTauSet] at hτ' ⊢
          intro i; refine Fin.cases (by simp [v]) (fun j ↦ by simpa [v] using hτ' j) i
        · intro τ hτ; rw [mem_sobolevTauSet] at hτ ⊢
          intro j; simpa [v, Fin.tail] using hτ j.succ
        · intro τ' _; ext j; simp
        · intro τ hτ; rw [mem_sobolevTauSet] at hτ
          ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
          simp only [Fin.cons_zero]; exact ((hτ 0).2 (by simp [v])).symm
        · intro _ _; rfl
      rw [hbij_tau]
      refine Finset.sum_congr rfl fun τ' hτ' ↦ ?_
      simp only [hk0, walsh_zero, star_one, mul_one]
      have hν_le :
          ∀ i, (@Fin.cons s (fun _ ↦ ℕ) 0 (sobolevMultiIndex α (freqSupport k') v' τ')) i ≤ α := by
        intro i; refine Fin.cases (Nat.zero_le _) (fun l ↦ ?_) i
        exact sobolevMultiIndex_le (fun r hr ↦ ((mem_sobolevTauSet.1 hτ' r).1 hr).2) l
      rw [peel_fubini_mean hb hα k' (Finset.mem_powerset.1 hv') τ' (hF.1 _ hν_le)]
      refine setIntegral_congr_fun (measurableSet_unitCube (s + 1)) fun x _ ↦ ?_
      have hmi : sobolevMultiIndex α ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩) v
          (Fin.cons 0 τ') = Fin.cons 0 (sobolevMultiIndex α (freqSupport k') v' τ') := by
        ext i; refine Fin.cases (by simp [sobolevMultiIndex_def, v])
          (fun j ↦ by simp [sobolevMultiIndex_def, v]) i
      have hpc_eq : partialCubeIntegral v
          (mixedPartialDeriv (Fin.cons 0 (sobolevMultiIndex α (freqSupport k') v' τ')) F) x =
          ∫ t in (0 : ℝ)..1, partialCubeIntegral v'
            (fun z ↦ mixedPartialDeriv (Fin.cons 0 (sobolevMultiIndex α (freqSupport k') v' τ'))
              F (Fin.cons t z)) (Fin.tail x) := by
        simp [partialCubeIntegral_succ_def, h0_not_v, hv_pre]
      have htens_eq : walshPeelTensor b α k v (Fin.cons 0 τ') x =
          walshPeelTensor b α k' v' τ' (Fin.tail x) := by
        simp only [walshPeelTensor_def, hsupp, v]
        have hsdiff : (freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩ \
            v'.map ⟨Fin.succ, Fin.succ_injective s⟩ =
            (freqSupport k' \ v').map ⟨Fin.succ, Fin.succ_injective s⟩ := by
          ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
        rw [hsdiff, Finset.prod_map, Finset.prod_map]; rfl
      rw [hmi, hpc_eq, htens_eq]
    · have hsupp : freqSupport k =
          insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩) := by
        ext i; refine Fin.cases (by simp [mem_freqSupport, k₀, hk0])
          (fun j ↦ by simp [mem_freqSupport, k', Fin.tail]) i
      have h0_not_map :
          (0 : Fin (s + 1)) ∉ (freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩ := by
        simp
      have hsum_peel :
          ∑ v' ∈ (freqSupport k').powerset, ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
            ∫ t in (0 : ℝ)..1, Φ v' τ' 0 t * star (walsh b k₀ t) =
          (∑ v' ∈ (freqSupport k').powerset, ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
            ∑ m ∈ Finset.Ico 1 α, walshPeelCoeff b α k₀ m * ∫ t in (0 : ℝ)..1, Φ v' τ' m t) +
          (∑ v' ∈ (freqSupport k').powerset, ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
            ∫ t in (0 : ℝ)..1, Φ v' τ' α t * walshPeelKernel b α k₀ t) := by
        rw [Finset.sum_congr rfl fun v' hv' ↦ Finset.sum_congr rfl fun τ' hτ' ↦
              walshCoeffC_eq_peel_sum_jet hb α hα hk0 (g := Φ v' τ')
                (hΦ_props v' hv' τ' hτ').1 (hΦ_props v' hv' τ' hτ').2]
        simp_rw [Finset.sum_add_distrib]
      rw [hsum_peel, hsupp, Finset.powerset_insert, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rw [Finset.mem_powerset] at hv1; rw [Finset.mem_image] at hv2
        rcases hv2 with ⟨w, _, rfl⟩; exact h0_not_map (hv1 (Finset.mem_insert_self 0 w)))]
      congr 1
      · rw [sum_powerset_map_succ]
        refine Finset.sum_congr rfl fun v' hv' ↦ ?_
        set v := v'.map ⟨Fin.succ, Fin.succ_injective s⟩
        have hv_pre : v.preimage Fin.succ (Fin.succ_injective s).injOn = v' := by ext i; simp [v]
        have h0_not_v : (0 : Fin (s + 1)) ∉ v := by simp [v]
        have hbij_tau : ∀ f : (Fin (s + 1) → ℕ) → ℂ,
            ∑ τ ∈ sobolevTauSet α
              (insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩)) v, f τ =
            ∑ τ' ∈ sobolevTauSet α (freqSupport k') v',
              ∑ m ∈ Finset.Icc 1 α, f (Fin.cons m τ') := by
          intro f
          rw [← Finset.sum_product']
          refine (Finset.sum_nbij' (fun p : (Fin s → ℕ) × ℕ ↦ Fin.cons p.2 p.1)
            (fun τ ↦ (Fin.tail τ, τ 0)) ?_ ?_ ?_ ?_ ?_).symm
          · intro p hp
            rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
            rw [mem_sobolevTauSet] at hp1 ⊢
            intro i; refine Fin.cases ?_ (fun j ↦ by simpa [v] using hp1 j) i
            simp only [Fin.cons_zero, Finset.mem_sdiff, Finset.mem_insert_self, h0_not_v,
              not_false_eq_true, and_self, true_implies, not_true_eq_false, false_implies, and_true]
            exact Finset.mem_Icc.1 hp2
          · intro τ hτ; rw [mem_sobolevTauSet] at hτ
            refine Finset.mem_product.2 ⟨?_, ?_⟩
            · rw [mem_sobolevTauSet]; intro j; simpa [v, Fin.tail] using hτ j.succ
            · exact Finset.mem_Icc.2
                ((hτ 0).1 (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, h0_not_v⟩))
          · intro p _; ext <;> simp
          · intro τ _; ext i; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i
          · intro _ _; rfl
        rw [hbij_tau]
        refine Finset.sum_congr rfl fun τ' hτ' ↦ ?_
        have hIcc : Finset.Icc 1 α = insert α (Finset.Ico 1 α) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hzero_term :
            ∫ x in unitCube (s + 1),
              (partialCubeIntegral v
                (mixedPartialDeriv
                  (sobolevMultiIndex α
                    (insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩)) v
                    (Fin.cons α τ')) F) x : ℂ) *
                walshPeelTensor b α k v (Fin.cons α τ') x = 0 := by
          have htens0 : ∀ x, walshPeelTensor b α k v (Fin.cons α τ') x = 0 := fun x ↦ by
            rw [walshPeelTensor_def]
            have h0in : (0 : Fin (s + 1)) ∈ freqSupport k \ v :=
              Finset.mem_sdiff.2 ⟨mem_freqSupport.2 hk0, h0_not_v⟩
            rw [Finset.prod_eq_zero h0in (by simp), zero_mul]
          simp [htens0]
        rw [hzero_term, zero_add]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ α := (Finset.mem_Ico.1 hm).2.le
        have hν_le : ∀ i,
            (@Fin.cons s (fun _ ↦ ℕ) m (sobolevMultiIndex α (freqSupport k') v' τ')) i ≤ α := by
          intro i; refine Fin.cases hm_le (fun l ↦ ?_) i
          exact sobolevMultiIndex_le (fun r hr ↦ ((mem_sobolevTauSet.1 hτ' r).1 hr).2) l
        rw [peel_fubini_mean hb hα k' (Finset.mem_powerset.1 hv') τ' (hF.1 _ hν_le),
          ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_unitCube (s + 1)) fun x _ ↦ ?_
        have hmi : sobolevMultiIndex α
            (insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩)) v (Fin.cons m τ') =
            Fin.cons m (sobolevMultiIndex α (freqSupport k') v' τ') := by
          ext i; refine Fin.cases (by simp [sobolevMultiIndex_def, h0_not_v])
            (fun j ↦ by simp [sobolevMultiIndex_def, v]) i
        have hpc_eq : partialCubeIntegral v
            (mixedPartialDeriv (Fin.cons m (sobolevMultiIndex α (freqSupport k') v' τ')) F) x =
            ∫ t in (0 : ℝ)..1, partialCubeIntegral v'
              (fun z ↦ mixedPartialDeriv (Fin.cons m (sobolevMultiIndex α (freqSupport k') v' τ'))
                F (Fin.cons t z)) (Fin.tail x) := by
          simp [partialCubeIntegral_succ_def, h0_not_v, hv_pre]
        have htens_eq : walshPeelTensor b α k v (Fin.cons m τ') x =
            walshPeelCoeff b α k₀ m * walshPeelTensor b α k' v' τ' (Fin.tail x) := by
          simp only [walshPeelTensor_def, hsupp, v]
          have hsdiff : insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩) \
              v'.map ⟨Fin.succ, Fin.succ_injective s⟩ =
              insert 0 ((freqSupport k' \ v').map ⟨Fin.succ, Fin.succ_injective s⟩) := by
            ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [hsdiff, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]
          simp only [Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ]
          change (walshPeelCoeff b α k₀ m *
              ∏ j ∈ freqSupport k' \ v', walshPeelCoeff b α (k' j) (τ' j)) *
              ∏ j ∈ v', walshPeelKernel b α (k' j) (Fin.tail x j) = _
          ring
        rw [hmi, hpc_eq, htens_eq]; ring
      · rw [sum_powerset_insert_zero]
        refine Finset.sum_congr rfl fun v' hv' ↦ ?_
        set v := insert (0 : Fin (s + 1)) (v'.map ⟨Fin.succ, Fin.succ_injective s⟩)
        have hv_pre : v.preimage Fin.succ (Fin.succ_injective s).injOn = v' := by ext i; simp [v]
        have h0_in_v : (0 : Fin (s + 1)) ∈ v := Finset.mem_insert_self _ _
        have hbij_tau : ∀ f : (Fin (s + 1) → ℕ) → ℂ,
            ∑ τ ∈ sobolevTauSet α
              (insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩)) v, f τ =
            ∑ τ' ∈ sobolevTauSet α (freqSupport k') v', f (Fin.cons 0 τ') := by
          intro f
          refine (Finset.sum_nbij' (fun τ' ↦ Fin.cons 0 τ') Fin.tail ?_ ?_ ?_ ?_ ?_).symm
          · intro τ' hτ'; rw [mem_sobolevTauSet] at hτ' ⊢
            intro i; refine Fin.cases (by simp [v]) (fun j ↦ by simpa [v] using hτ' j) i
          · intro τ hτ; rw [mem_sobolevTauSet] at hτ ⊢
            intro j; simpa [v, Fin.tail] using hτ j.succ
          · intro τ' _; ext j; simp
          · intro τ hτ; rw [mem_sobolevTauSet] at hτ
            ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
            simp only [Fin.cons_zero]; exact ((hτ 0).2 (by simp [v])).symm
          · intro _ _; rfl
        rw [hbij_tau]
        refine Finset.sum_congr rfl fun τ' hτ' ↦ ?_
        obtain ⟨_, hk_bd, hk_int⟩ := walshPeel_bounds hb α hα hk0
        have hν_le : ∀ i,
            (@Fin.cons s (fun _ ↦ ℕ) α (sobolevMultiIndex α (freqSupport k') v' τ')) i ≤ α := by
          intro i; refine Fin.cases le_rfl (fun l ↦ ?_) i
          exact sobolevMultiIndex_le (fun r hr ↦ ((mem_sobolevTauSet.1 hτ' r).1 hr).2) l
        rw [peel_fubini_lift hb hα k' (Finset.mem_powerset.1 hv') τ' (hF.1 _ hν_le) hk_int hk_bd]
        refine setIntegral_congr_fun (measurableSet_unitCube (s + 1)) fun x _ ↦ ?_
        have hmi : sobolevMultiIndex α
            (insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩)) v (Fin.cons 0 τ') =
            Fin.cons α (sobolevMultiIndex α (freqSupport k') v' τ') := by
          ext i; refine Fin.cases (by simp [sobolevMultiIndex_def, h0_in_v])
            (fun j ↦ by simp [sobolevMultiIndex_def, v]) i
        have hpc_eq : partialCubeIntegral v
            (mixedPartialDeriv (Fin.cons α (sobolevMultiIndex α (freqSupport k') v' τ')) F) x =
            partialCubeIntegral v'
              (fun z ↦ mixedPartialDeriv (Fin.cons α (sobolevMultiIndex α (freqSupport k') v' τ'))
                F (Fin.cons (x 0) z)) (Fin.tail x) := by
          simp [partialCubeIntegral_succ_def, h0_in_v, hv_pre]
        have htens_eq : walshPeelTensor b α k v (Fin.cons 0 τ') x =
            walshPeelKernel b α k₀ (x 0) * walshPeelTensor b α k' v' τ' (Fin.tail x) := by
          simp only [walshPeelTensor_def, hsupp, v]
          have hsdiff : insert 0 ((freqSupport k').map ⟨Fin.succ, Fin.succ_injective s⟩) \
              insert 0 (v'.map ⟨Fin.succ, Fin.succ_injective s⟩) =
              (freqSupport k' \ v').map ⟨Fin.succ, Fin.succ_injective s⟩ := by
            ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [hsdiff, Finset.prod_insert (by simp), Finset.prod_map, Finset.prod_map]
          simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
          change (∏ j ∈ freqSupport k' \ v', walshPeelCoeff b α (k' j) (τ' j)) *
              (walshPeelKernel b α k₀ (x 0) *
                ∏ j ∈ v', walshPeelKernel b α (k' j) (Fin.tail x j)) = _
          ring
        rw [hmi, hpc_eq, htens_eq]

/-- Multivariate Dick Walsh coefficient decay bound: for a mixed `C^α` function `F` on `[0, 1]^s`,
`‖walshCoeffMulti b k F‖` decays as `dickConst b α ^ |supp k| * b ^ (-μ_{b, α}(k))` times the
sum of `L^1` norms of the partial cube integrals over `v ⊆ supp k` and
`τ ∈ sobolevTauSet α (supp k) v`. -/
theorem norm_walshCoeffMulti_le {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α) (k : Fin s → ℕ)
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    ‖walshCoeffMulti b k F‖ ≤
      (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) *
        ∑ v ∈ (freqSupport k).powerset, ∑ τ ∈ sobolevTauSet α (freqSupport k) v,
          ∫ y in unitCube s,
            |partialCubeIntegral v
              (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y| := by
  rw [walshCoeffMulti_eq_sum_peel hb hα k hF, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
  set C := (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ))
  have hv_sub : v ⊆ freqSupport k := Finset.mem_powerset.1 hv
  have hcont : ContinuousOn (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F)
      (unitCube s) := by
    cases s with
    | zero => exact continuous_of_discreteTopology.continuousOn
    | succ s =>
      exact hF.1 _ (sobolevMultiIndex_le fun j hj ↦ ((mem_sobolevTauSet.1 hτ j).1 hj).2)
  have hpc_cont := continuousOn_partialCubeIntegral v hcont
  have hint_lhs := integrableOn_walshPeelTensor_mul hb hα k v hv_sub τ hpc_cont
  have hint_rhs : IntegrableOn (fun y ↦ C * |partialCubeIntegral v
      (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y|) (unitCube s) volume :=
    (integrableOn_unitCube_of_continuousOn (continuous_abs.comp_continuousOn hpc_cont)).const_mul C
  calc ‖∫ y in unitCube s,
          (partialCubeIntegral v
            (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y : ℂ) *
            walshPeelTensor b α k v τ y‖
      ≤ ∫ y in unitCube s,
          ‖(partialCubeIntegral v
            (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y : ℂ) *
            walshPeelTensor b α k v τ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in unitCube s, C * |partialCubeIntegral v
          (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y| := by
        refine setIntegral_mono_on hint_lhs.norm hint_rhs (measurableSet_unitCube s) fun y hy ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (norm_walshPeelTensor_le hb hα k hv_sub τ hy) (abs_nonneg _)
    _ = C * ∫ y in unitCube s,
          |partialCubeIntegral v
            (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y| :=
        integral_const_mul _ _

/-- Dick's Walsh coefficient decay bound in terms of the weighted unanchored Sobolev norm
`‖F‖_{s, α, γ, q, ∞}` (for any `1 ≤ q ≤ ∞` and positive weights `γ`). -/
theorem norm_walshCoeffMulti_le_sobolevNorm {b α s : ℕ} (hb : 1 < b) (hα : 1 ≤ α)
    {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, 0 < γ u) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (k : Fin s → ℕ) {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    ‖walshCoeffMulti b k F‖ ≤
      (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ (freqSupport k).card *
        γ (freqSupport k) * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) *
        sobolevNorm α γ q F := by
  have h1 := norm_walshCoeffMulti_le hb hα k hF
  have hcard : (∑ v ∈ (freqSupport k).powerset, (sobolevTauSet α (freqSupport k) v).card : ℕ) =
      (α + 1) ^ (freqSupport k).card := by
    have htau_card : ∀ v ∈ (freqSupport k).powerset,
        (sobolevTauSet α (freqSupport k) v).card = α ^ ((freqSupport k).card - v.card) := by
      intro v hv
      rw [sobolevTauSet_def, Fintype.card_piFinset]
      have hprod : ∏ j : Fin s, (if j ∈ freqSupport k \ v then Finset.Icc 1 α else {0}).card =
          ∏ j ∈ freqSupport k \ v, α := by
        rw [← Finset.prod_subset (Finset.subset_univ (freqSupport k \ v)) fun j _ hj ↦ by
          simp [hj]]
        refine Finset.prod_congr rfl fun j hj ↦ by simp [hj, Nat.card_Icc]
      rw [hprod, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hv)]
    rw [Finset.sum_congr rfl htau_card]
    simpa [one_pow, one_mul, add_comm] using Finset.sum_pow_mul_eq_add_pow (1 : ℕ) α (freqSupport k)
  have hblock_le : sobolevBlock α q (freqSupport k) F ≤
      γ (freqSupport k) * sobolevNorm α γ q F := by
    have hsup : (γ (freqSupport k))⁻¹ * sobolevBlock α q (freqSupport k) F ≤
        sobolevNorm α γ q F :=
      Finset.le_sup' (f := fun u : Finset (Fin s) ↦ (γ u)⁻¹ * sobolevBlock α q u F)
        (Finset.mem_univ (freqSupport k))
    have hγpos := hγ (freqSupport k)
    calc sobolevBlock α q (freqSupport k) F
        = γ (freqSupport k) * ((γ (freqSupport k))⁻¹ * sobolevBlock α q (freqSupport k) F) := by
          field_simp
      _ ≤ γ (freqSupport k) * sobolevNorm α γ q F :=
          mul_le_mul_of_nonneg_left hsup hγpos.le
  have hsum_le :
      ∑ v ∈ (freqSupport k).powerset, ∑ τ ∈ sobolevTauSet α (freqSupport k) v,
        ∫ y in unitCube s,
          |partialCubeIntegral v
            (mixedPartialDeriv (sobolevMultiIndex α (freqSupport k) v τ) F) y| ≤
      (((α + 1 : ℕ) : ℝ) ^ (freqSupport k).card) * (γ (freqSupport k) * sobolevNorm α γ q F) := by
    calc _ ≤ ∑ v ∈ (freqSupport k).powerset, ∑ _ ∈ sobolevTauSet α (freqSupport k) v,
            sobolevBlock α q (freqSupport k) F :=
          Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun τ hτ ↦
            partialCubeIntegral_l1_le_sobolevBlock hq (Finset.mem_powerset.1 hv) hτ hF
      _ = ((∑ v ∈ (freqSupport k).powerset, (sobolevTauSet α (freqSupport k) v).card : ℕ) : ℝ) *
            sobolevBlock α q (freqSupport k) F := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      _ = (((α + 1 : ℕ) : ℝ) ^ (freqSupport k).card) * sobolevBlock α q (freqSupport k) F := by
          rw [hcard]; push_cast; rfl
      _ ≤ (((α + 1 : ℕ) : ℝ) ^ (freqSupport k).card) *
            (γ (freqSupport k) * sobolevNorm α γ q F) :=
          mul_le_mul_of_nonneg_left hblock_le (by positivity)
  have hC0 :
      0 ≤ (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) :=
    mul_nonneg (pow_nonneg (dickConst_pos hb α).le _) (by
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      positivity)
  calc ‖walshCoeffMulti b k F‖
      ≤ (dickConst b α) ^ (freqSupport k).card * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) *
          ((((α + 1 : ℕ) : ℝ) ^ (freqSupport k).card) *
            (γ (freqSupport k) * sobolevNorm α γ q F)) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum_le hC0)
    _ = (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ (freqSupport k).card *
          γ (freqSupport k) * (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) *
          sobolevNorm α γ q F := by
        rw [mul_pow]; ring

/-! ### Absolute summability and pointwise Walsh series on `[0, 1)^s` -/

lemma summable_dickWeightMulti_rpow {b α : ℕ} {lam : ℝ} (hb : 1 < b) (hα : 1 ≤ α)
    (hlam : 1 / (α : ℝ) < lam) :
    ∀ s : ℕ, Summable fun k : Fin s → ℕ ↦ (b : ℝ) ^ (-lam * (dickWeightMulti b α k : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h1d_raw := summable_dickWeight_rpow hb hα hlam
  have h1d : Summable fun m : ℕ ↦ (b : ℝ) ^ (-lam * (dickWeight b α m : ℝ)) := by
    have hdiff : Summable fun m : ℕ ↦
        (b : ℝ) ^ (-lam * (dickWeight b α m : ℝ)) -
          (if m = 0 then (0 : ℝ) else ((b : ℝ) ^ (-(dickWeight b α m : ℤ))) ^ lam) := by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.notMem_singleton.1 hm
      simp only [hm0, ↓reduceIte, sub_eq_zero]
      rw [← Real.rpow_intCast, ← Real.rpow_mul hbpos.le]
      push_cast; ring_nf
    simpa using hdiff.add h1d_raw
  intro s
  induction s with
  | zero => exact (hasSum_fintype _).summable
  | succ s ih =>
    have hprod : Summable fun p : ℕ × (Fin s → ℕ) ↦
        (b : ℝ) ^ (-lam * (dickWeight b α p.1 : ℝ)) *
          (b : ℝ) ^ (-lam * (dickWeightMulti b α p.2 : ℝ)) :=
      Summable.mul_of_nonneg h1d ih (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    let e : (Fin (s + 1) → ℕ) ≃ ℕ × (Fin s → ℕ) :=
      { toFun := fun k ↦ (k 0, Fin.tail k)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ Fin.cons_self_tail k
        right_inv := fun p ↦ by ext <;> simp }
    refine (hprod.comp_injective e.injective).congr fun k ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, ← Real.rpow_add hbpos]
    congr 1
    have hdw : dickWeightMulti b α k =
        dickWeight b α (k 0) + dickWeightMulti b α (Fin.tail k) := by
      conv_lhs => rw [← Fin.cons_self_tail k]
      exact dickWeightMulti_cons b α (k 0) (Fin.tail k)
    rw [hdw]; push_cast; ring

/-- Absolute summability of the multivariate Walsh coefficients of a mixed `C^α` function
(`α ≥ 2`) on `[0, 1]^s`. -/
theorem summable_norm_walshCoeffMulti {b α s : ℕ} (hb : 1 < b) (hα : 2 ≤ α)
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) :
    Summable fun k : Fin s → ℕ ↦ ‖walshCoeffMulti b k F‖ := by
  have hlam : 1 / (α : ℝ) < (1 : ℝ) := by
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < α))]
    exact_mod_cast (by omega : 1 < α)
  set C := (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ s *
    sobolevNorm α (fun _ : Finset (Fin s) ↦ (1 : ℝ)) ⊤ F
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_dickWeightMulti_rpow hb (by omega) hlam s).mul_left C)
  have hbd := norm_walshCoeffMulti_le_sobolevNorm hb (by omega)
    (γ := fun _ : Finset (Fin s) ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (q := ⊤) le_top k hF
  have h1le : (1 : ℝ) ≤ dickConst b α * ((α + 1 : ℕ) : ℝ) := by
    have hdc1 : (1 : ℝ) ≤ dickConst b α := by
      have := dickConst_mono hb (show 0 ≤ α from Nat.zero_le α)
      simpa using this
    have hα1 : (1 : ℝ) ≤ ((α + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ α + 1)
    nlinarith
  have hpow_le : (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ (freqSupport k).card ≤
      (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ s :=
    pow_le_pow_right₀ h1le (by simpa using Finset.card_le_univ (freqSupport k))
  have hrpow : (b : ℝ) ^ (-(dickWeightMulti b α k : ℤ)) =
      (b : ℝ) ^ (-(1 : ℝ) * (dickWeightMulti b α k : ℝ)) := by
    rw [neg_one_mul, ← Real.rpow_intCast]; push_cast; rfl
  rw [hrpow, mul_one] at hbd
  calc ‖walshCoeffMulti b k F‖
      ≤ (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ (freqSupport k).card *
          (b : ℝ) ^ (-(1 : ℝ) * (dickWeightMulti b α k : ℝ)) *
          sobolevNorm α (fun _ ↦ (1 : ℝ)) ⊤ F := hbd
    _ ≤ (dickConst b α * ((α + 1 : ℕ) : ℝ)) ^ s *
          (b : ℝ) ^ (-(1 : ℝ) * (dickWeightMulti b α k : ℝ)) *
          sobolevNorm α (fun _ ↦ (1 : ℝ)) ⊤ F := by
        gcongr
        exact sobolevNorm_nonneg (fun _ ↦ zero_le_one) hF
    _ = C * (b : ℝ) ^ (-(1 : ℝ) * (dickWeightMulti b α k : ℝ)) := by ring

theorem summable_walshCoeffMulti_mul {b α s : ℕ} (hb : 1 < b) (hα : 2 ≤ α)
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F) (x : Fin s → ℝ) :
    Summable fun k : Fin s → ℕ ↦ walshCoeffMulti b k F * walshMulti b k x := by
  refine Summable.of_norm ?_
  simpa [norm_mul, norm_walshMulti] using summable_norm_walshCoeffMulti hb hα hF

private lemma realDigit_eq_iff_floor_eq {b M : ℕ} (hb : 1 < b) {x t : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    (∀ a < M, realDigit b x a = realDigit b t a) ↔
      Nat.floor (x * (b : ℝ) ^ M) = Nat.floor (t * (b : ℝ) ^ M) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hx0 : 0 ≤ x := hx.1
  have ht0 : 0 ≤ t := ht.1
  set cx := Nat.floor (x * (b : ℝ) ^ M)
  set ct := Nat.floor (t * (b : ℝ) ^ M)
  have hcx_lt : cx < b ^ M := (Nat.floor_lt (by positivity)).2 (by
    calc x * (b : ℝ) ^ M < 1 * (b : ℝ) ^ M := mul_lt_mul_of_pos_right hx.2 (by positivity)
      _ = ((b ^ M : ℕ) : ℝ) := by simp)
  have hct_lt : ct < b ^ M := (Nat.floor_lt (by positivity)).2 (by
    calc t * (b : ℝ) ^ M < 1 * (b : ℝ) ^ M := mul_lt_mul_of_pos_right ht.2 (by positivity)
      _ = ((b ^ M : ℕ) : ℝ) := by simp)
  have hx_cell : (cx : ℝ) / (b : ℝ) ^ M ≤ x ∧ x < ((cx + 1 : ℕ) : ℝ) / (b : ℝ) ^ M :=
    ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)),
     (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
  have ht_cell : (ct : ℝ) / (b : ℝ) ^ M ≤ t ∧ t < ((ct + 1 : ℕ) : ℝ) / (b : ℝ) ^ M :=
    ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)),
     (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
  have hdx : ∀ a < M, realDigit b x a = digit b cx (M - 1 - a) := fun a ha ↦
    realDigit_of_mem_cell hb ha hx_cell.1 hx_cell.2
  have hdt : ∀ a < M, realDigit b t a = digit b ct (M - 1 - a) := fun a ha ↦
    realDigit_of_mem_cell hb ha ht_cell.1 ht_cell.2
  constructor
  · intro h
    refine nat_eq_of_digit_eq hb fun j ↦ ?_
    by_cases hj : j < M
    · have ha : M - 1 - j < M := by omega
      have h1 := hdx (M - 1 - j) ha
      have h2 := hdt (M - 1 - j) ha
      have hsub : M - 1 - (M - 1 - j) = j := by omega
      rw [hsub] at h1 h2
      rw [← h1, ← h2, h (M - 1 - j) ha]
    · rw [digit_eq_zero_of_lt (hcx_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
        digit_eq_zero_of_lt (hct_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro heq a ha
    rw [hdx a ha, hdt a ha, heq]

/-- Pointwise Walsh-series representation on `[0, 1)^s` for mixed `C^α` functions (`α ≥ 2`):
`∑' k, walshCoeffMulti b k F * walshMulti b k x = (F x : ℂ)` for every `x ∈ [0, 1)^s`. -/
theorem walshMulti_tsum_eq {b α s : ℕ} (hb : 1 < b) (hα : 2 ≤ α)
    {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F)
    {x : Fin s → ℝ} (hx : x ∈ halfOpenUnitCube s) :
    ∑' k : Fin s → ℕ, walshCoeffMulti b k F * walshMulti b k x = (F x : ℂ) := by
  classical
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hx_mem : ∀ j : Fin s, x j ∈ Ico (0 : ℝ) 1 := fun j ↦ by
    rw [halfOpenUnitCube_def] at hx; exact hx j (Set.mem_univ _)
  have hx_cube : x ∈ unitCube s := by
    rw [unitCube_def]; intro j _; exact Set.Ico_subset_Icc_self (hx_mem j)
  have hF_cont := isMixedSmooth_continuousOn hF
  have hsum := summable_walshCoeffMulti_mul hb hα hF x
  let B : ℕ → Finset (Fin s → ℕ) := fun M ↦ Fintype.piFinset fun _ : Fin s ↦ Finset.range (b ^ M)
  have h_tendsto_sum : Filter.Tendsto
      (fun M ↦ ∑ k ∈ B M, walshCoeffMulti b k F * walshMulti b k x)
      Filter.atTop (nhds (∑' k : Fin s → ℕ, walshCoeffMulti b k F * walshMulti b k x)) := by
    refine hsum.hasSum.comp ?_
    change Filter.Tendsto B Filter.atTop Filter.atTop
    rw [Filter.tendsto_atTop_atTop]
    intro S
    let Mmax := S.sup fun k ↦ Finset.univ.sup fun j : Fin s ↦ digitLen b (k j)
    refine ⟨Mmax, fun M hM k hk ↦ ?_⟩
    rw [Fintype.mem_piFinset]
    intro j; rw [Finset.mem_range]
    have hle : digitLen b (k j) ≤ M :=
      le_trans (Finset.le_sup (f := fun j : Fin s ↦ digitLen b (k j)) (Finset.mem_univ j))
        (le_trans (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun j : Fin s ↦ digitLen b (k j)) hk)
          hM)
    exact (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) hle)
  let cell : ℕ → Set (Fin s → ℝ) := fun M ↦
    Set.pi Set.univ fun j : Fin s ↦
      Ico ((Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M)
          (((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M)
  have hcell_sub : ∀ M, cell M ⊆ halfOpenUnitCube s := by
    intro M t ht
    rw [halfOpenUnitCube_def]; intro j _
    have htj := ht j (Set.mem_univ _)
    have hxj0 : 0 ≤ x j := (hx_mem j).1
    have hcj_lt : Nat.floor (x j * (b : ℝ) ^ M) < b ^ M := (Nat.floor_lt (by positivity)).2 (by
      calc x j * (b : ℝ) ^ M < 1 * (b : ℝ) ^ M :=
            mul_lt_mul_of_pos_right (hx_mem j).2 (by positivity)
        _ = ((b ^ M : ℕ) : ℝ) := by simp)
    refine ⟨le_trans (by positivity) htj.1, lt_of_lt_of_le htj.2 ?_⟩
    rw [div_le_one (by positivity)]; exact_mod_cast hcj_lt
  have hcell_sub_cube : ∀ M, cell M ⊆ unitCube s := fun M t ht ↦ by
    have h := hcell_sub M ht
    rw [halfOpenUnitCube_def] at h; rw [unitCube_def]
    intro j _; exact Set.Ico_subset_Icc_self (h j (Set.mem_univ _))
  have hcell_meas : ∀ M, MeasurableSet (cell M) := fun M ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcell_vol : ∀ M, (volume : Measure (Fin s → ℝ)) (cell M) =
      ENNReal.ofReal ((1 / (b : ℝ) ^ M) ^ s) := by
    intro M
    simp only [cell, volume_pi_pi, Real.volume_Ico]
    have hlen : ∀ j : Fin s,
        (((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M) -
          (Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M = 1 / (b : ℝ) ^ M := fun j ↦ by
      push_cast; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have h_ae_cube : (unitCube s : Set (Fin s → ℝ)) =ᵐ[volume] halfOpenUnitCube s := by
    have hdiff : volume (unitCube s \ halfOpenUnitCube s) = 0 := by
      have hsub : unitCube s \ halfOpenUnitCube s ⊆
          ⋃ j : Fin s, ({t : Fin s → ℝ | t j = 1} ∩ unitCube s) := by
        intro t ⟨ht1, ht2⟩
        rw [halfOpenUnitCube_def, Set.mem_pi] at ht2
        push Not at ht2
        rcases ht2 with ⟨j, _, hj⟩
        rw [unitCube_def] at ht1
        have ht1j := ht1 j (Set.mem_univ _)
        refine Set.mem_iUnion.2 ⟨j, ?_, ht1⟩
        by_contra hne
        exact hj ⟨ht1j.1, lt_of_le_of_ne ht1j.2 hne⟩
      refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
      have hmeas_eq : {t : Fin s → ℝ | t j = 1} ∩ unitCube s =
          Set.pi Set.univ (fun i : Fin s ↦ if i = j then ({1} : Set ℝ) else Icc (0 : ℝ) 1) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, unitCube_def, Set.mem_pi,
          Set.mem_univ, forall_true_left]
        constructor
        · intro ⟨heq, hcube⟩ i; split_ifs with hij
          · subst hij; exact heq
          · exact hcube i
        · intro h
          refine ⟨by simpa using h j, fun i ↦ ?_⟩
          have hi := h i; split_ifs at hi with hij
          · rw [Set.mem_singleton_iff.1 hi]; exact ⟨zero_le_one, le_rfl⟩
          · exact hi
      rw [hmeas_eq, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    exact MeasureTheory.ae_eq_set.2 ⟨hdiff, measure_mono_null (by
      intro t ht; exfalso; exact ht.2 (by
        rw [halfOpenUnitCube_def] at ht; rw [unitCube_def]; intro j _
        exact Set.Ico_subset_Icc_self (ht.1 j (Set.mem_univ _)))) measure_empty⟩
  have hcell_avg : ∀ M : ℕ,
      ∑ k ∈ B M, walshCoeffMulti b k F * walshMulti b k x =
        ((b ^ M : ℕ) : ℂ) ^ s * ∫ t in cell M, (F t : ℂ) := by
    intro M
    have hrew : ∑ k ∈ B M, walshCoeffMulti b k F * walshMulti b k x =
        ∫ t in unitCube s,
          (F t : ℂ) * ∑ k ∈ B M, walshMulti b k x * star (walshMulti b k t) := by
      simp_rw [walshCoeffMulti_def, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ ↦ (integrableOn_walshMulti_mul hb k hF_cont).mul_const _]
      refine setIntegral_congr_fun (measurableSet_unitCube s) fun t _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, setIntegral_congr_set h_ae_cube]
    have hdir : ∀ t ∈ halfOpenUnitCube s,
        ∑ k ∈ B M, walshMulti b k x * star (walshMulti b k t) =
          if t ∈ cell M then ((b ^ M : ℕ) : ℂ) ^ s else 0 := by
      intro t ht
      have hprod_sum : ∑ k ∈ B M, walshMulti b k x * star (walshMulti b k t) =
          ∏ j : Fin s, ∑ m ∈ Finset.range (b ^ M), walsh b m (x j) * star (walsh b m (t j)) := by
        rw [Finset.prod_sum]
        refine Finset.sum_nbij' (fun k ↦ fun j _ ↦ k j) (fun f j ↦ f j (Finset.mem_univ j))
          ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_pi]; intro j _; exact (Fintype.mem_piFinset.1 hk) j
        · intro f hf; rw [Fintype.mem_piFinset]
          intro j; exact Finset.mem_pi.1 hf j (Finset.mem_univ j)
        · intro k _; rfl
        · intro f _; ext j _; rfl
        · intro k _; simp [walshMulti_def, Finset.prod_mul_distrib]
      rw [hprod_sum]
      simp_rw [sum_walsh_dirichletKernel hb M]
      have hiff :
          (∀ j : Fin s, ∀ a < M, realDigit b (x j) a = realDigit b (t j) a) ↔ t ∈ cell M := by
        constructor
        · intro h j _
          have ht_j : t j ∈ Ico (0 : ℝ) 1 := by
            rw [halfOpenUnitCube_def] at ht; exact ht j (Set.mem_univ _)
          have ht0 : 0 ≤ t j := ht_j.1
          have hfl := (realDigit_eq_iff_floor_eq hb (hx_mem j) ht_j).1 (h j)
          dsimp only
          rw [hfl]
          exact ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)),
            (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)⟩
        · intro hmem j
          have ht_j : t j ∈ Ico (0 : ℝ) 1 := by
            rw [halfOpenUnitCube_def] at ht; exact ht j (Set.mem_univ _)
          have ht0 : 0 ≤ t j := ht_j.1
          have htj : t j ∈ Ico ((Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M)
              (((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M) :=
            hmem j (Set.mem_univ _)
          have hfl : Nat.floor (t j * (b : ℝ) ^ M) = Nat.floor (x j * (b : ℝ) ^ M) := by
            rw [Nat.floor_eq_iff (by positivity)]
            exact ⟨(div_le_iff₀ (by positivity)).1 htj.1,
              by simpa using (lt_div_iff₀ (by positivity)).1 htj.2⟩
          exact (realDigit_eq_iff_floor_eq hb (hx_mem j) ht_j).2 hfl.symm
      by_cases hmem : t ∈ cell M
      · have hall := hiff.2 hmem
        simp only [hmem, ↓reduceIte]
        have hcongr_p :
            ∏ j : Fin s, (if ∀ a < M, realDigit b (x j) a = realDigit b (t j) a
              then ((b ^ M : ℕ) : ℂ) else 0) =
            ∏ _ : Fin s, ((b ^ M : ℕ) : ℂ) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.2 fun h ↦ absurd (hall j) h
        rw [hcongr_p, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · simp only [hmem, ↓reduceIte]
        have hex : ∃ j : Fin s, ¬ ∀ a < M, realDigit b (x j) a = realDigit b (t j) a := by
          by_contra hall; push Not at hall; exact hmem (hiff.1 hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (ite_eq_right_iff.2 fun h ↦ absurd h hj)
    have hmeas_ho : MeasurableSet (halfOpenUnitCube s) := by
      rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    rw [setIntegral_congr_fun hmeas_ho fun t ht ↦ by rw [hdir t ht]]
    have hind_eq : (fun t : Fin s → ℝ ↦
        (F t : ℂ) * if t ∈ cell M then ((b ^ M : ℕ) : ℂ) ^ s else 0) =
        (cell M).indicator (fun t ↦ (F t : ℂ) * ((b ^ M : ℕ) : ℂ) ^ s) := by
      ext t; by_cases h : t ∈ cell M <;> simp [h]
    have hinter : halfOpenUnitCube s ∩ cell M = cell M := Set.inter_eq_right.2 (hcell_sub M)
    rw [hind_eq, setIntegral_indicator (hcell_meas M), hinter, integral_mul_const, mul_comm]
  have h_tendsto_Fx : Filter.Tendsto
      (fun M ↦ ((b ^ M : ℕ) : ℂ) ^ s * ∫ t in cell M, (F t : ℂ))
      Filter.atTop (nhds (F x : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousOn_iff.1 hF_cont x hx_cube) (ε / 2) (by linarith)
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hδ (show (1 : ℝ) / (b : ℝ) < 1 by
      rw [div_lt_one hbpos]; exact_mod_cast hb)
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have hvol_real : (volume : Measure (Fin s → ℝ)).real (cell M) = (1 / (b : ℝ) ^ M) ^ s := by
      rw [Measure.real, hcell_vol M, ENNReal.toReal_ofReal (by positivity)]
    have hconst_int : ((b ^ M : ℕ) : ℂ) ^ s * ∫ _ in cell M, (F x : ℂ) = (F x : ℂ) := by
      rw [setIntegral_const, hvol_real, Complex.real_smul]
      push_cast
      have hbc : ((b : ℂ) ^ M) ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.2 (by omega))
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hbc, one_pow, one_mul]
    rw [dist_eq_norm, ← hconst_int, ← mul_sub]
    have hInt_F : IntegrableOn (fun t : Fin s → ℝ ↦ (F t : ℂ)) (cell M) volume :=
      (integrableOn_unitCube_of_continuousOn
        (Complex.continuous_ofReal.comp_continuousOn hF_cont)).mono_set (hcell_sub_cube M)
    have hInt_c : IntegrableOn (fun _ : Fin s → ℝ ↦ (F x : ℂ)) (cell M) volume :=
      integrableOn_const (by rw [hcell_vol M]; exact ENNReal.ofReal_ne_top)
    rw [← integral_sub hInt_F hInt_c, norm_mul, norm_pow, Complex.norm_natCast]
    have hle_pt : ∀ t ∈ cell M, ‖(F t : ℂ) - (F x : ℂ)‖ ≤ ε / 2 := fun t ht ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hd : dist t x < δ := by
        rw [dist_pi_lt_iff hδ]
        intro j
        have hxj0 : 0 ≤ x j := (hx_mem j).1
        have htj : t j ∈ Ico ((Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M)
            (((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M) :=
          ht j (Set.mem_univ _)
        have hxj1 : (Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M ≤ x j :=
          (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))
        have hxj2 : x j < ((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M :=
          (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)
        have hlen : ((Nat.floor (x j * (b : ℝ) ^ M) + 1 : ℕ) : ℝ) / (b : ℝ) ^ M -
            (Nat.floor (x j * (b : ℝ) ^ M) : ℝ) / (b : ℝ) ^ M = 1 / (b : ℝ) ^ M := by
          push_cast; ring
        have habs : |t j - x j| ≤ 1 / (b : ℝ) ^ M :=
          abs_sub_le_iff.2 ⟨by linarith [htj.2, hxj1, hlen], by linarith [htj.1, hxj2, hlen]⟩
        calc dist (t j) (x j) = |t j - x j| := Real.dist_eq _ _
          _ ≤ 1 / (b : ℝ) ^ M := habs
          _ = ((1 : ℝ) / (b : ℝ)) ^ M := by rw [one_div_pow]
          _ ≤ ((1 : ℝ) / (b : ℝ)) ^ M₀ :=
              pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hbpos]; exact_mod_cast hb.le)
                hM
          _ < δ := hM₀
      exact (hδ_spec t (hcell_sub_cube M ht) hd).le
    have hnorm_int :
        ‖∫ t in cell M, ((F t : ℂ) - (F x : ℂ))‖ ≤ (ε / 2) * (1 / (b : ℝ) ^ M) ^ s := by
      calc ‖∫ t in cell M, ((F t : ℂ) - (F x : ℂ))‖
          ≤ ∫ t in cell M, ‖(F t : ℂ) - (F x : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in cell M, (ε / 2) :=
            setIntegral_mono_on (hInt_F.sub hInt_c).norm
              (integrableOn_const (by rw [hcell_vol M]; exact ENNReal.ofReal_ne_top))
              (hcell_meas M) hle_pt
        _ = (ε / 2) * (1 / (b : ℝ) ^ M) ^ s := by
            rw [setIntegral_const, hvol_real, smul_eq_mul, mul_comm]
    calc ((b ^ M : ℕ) : ℝ) ^ s * ‖∫ t in cell M, ((F t : ℂ) - (F x : ℂ))‖
        ≤ ((b ^ M : ℕ) : ℝ) ^ s * ((ε / 2) * (1 / (b : ℝ) ^ M) ^ s) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = ε / 2 := by
          push_cast
          have hbr : (b : ℝ) ^ M ≠ 0 := by positivity
          rw [← mul_assoc, mul_comm (((b : ℝ) ^ M) ^ s), mul_assoc, ← mul_pow,
            mul_one_div_cancel hbr, one_pow, mul_one]
      _ < ε := by linarith
  have h_tendsto_eq : Filter.Tendsto
      (fun M ↦ ∑ k ∈ B M, walshCoeffMulti b k F * walshMulti b k x)
      Filter.atTop (nhds (F x : ℂ)) := by
    simpa only [hcell_avg] using h_tendsto_Fx
  exact tendsto_nhds_unique h_tendsto_sum h_tendsto_eq

end QMC
