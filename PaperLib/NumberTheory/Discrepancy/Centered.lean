module

public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hickernell's Centered $L_2$ Discrepancy

Geometric definition, closed-form kernel identity, hyperoctahedral symmetry, center-cluster
evaluations, and exact uniform-cube mean-square expectations for Hickernell's unnormalized centered
$L_2$ discrepancy $\mathrm{CD}_{2, N}(\mathcal{P})$ of $N$-point configurations
$\mathcal{P} : \mathrm{Fin}\,N \to \mathbb{R}^d$.

## Main declarations

* `NumberTheory.Discrepancy.centeredIco`, `NumberTheory.Discrepancy.centeredProjBox`,
  `NumberTheory.Discrepancy.centeredBox`, `NumberTheory.Discrepancy.volume_real_centeredIco`,
  `NumberTheory.Discrepancy.min_one_sub`, `NumberTheory.Discrepancy.volume_real_centeredProjBox`:
  corner-anchored intervals $J(t)$, projected boxes $J_u(\mathbf{t})$, and Lebesgue volumes.
* `NumberTheory.Discrepancy.l2CenteredDiscrepancySq`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancy`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_comp_equiv`,
  `NumberTheory.Discrepancy.localDiscrepancy_centeredProjBox_empty`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_eq_sum_univ`: geometric centered $L_2$
  discrepancies, permutation invariance, and full-powerset sum representation on $[0, 1)^d$.
* `NumberTheory.Discrepancy.setIntegral_centeredIco_volume_sq`,
  `NumberTheory.Discrepancy.setIntegral_centeredIco_indicator_mul_volume`,
  `NumberTheory.Discrepancy.setIntegral_centeredIco_indicator_mul_indicator`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_eq_hickernell`: 1D centered kernel integrals
  and Hickernell's closed-form formula in all dimensions $d \in \mathbb{N}$.
* `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_reflect_finset`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_one_sub`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_comp_coord_equiv`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_one_sub_ne_quarter_two`,
  `NumberTheory.Discrepancy.l2CenteredDiscrepancySq_const_half`,
  `NumberTheory.Discrepancy.l2StarDiscrepancySq_const_half`: hyperoctahedral symmetry, reflection
  asymmetry of star discrepancy, and cube-center evaluations.
* `NumberTheory.Discrepancy.integral_l2CenteredDiscrepancySq_uniformCube`,
  `NumberTheory.Discrepancy.integral_l2StarDiscrepancySq_uniformCube`: exact mean-square
  expectations under the i.i.d. uniform measure on $([0, 1]^d)^N$.

## References

* Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
  High-Dimensional Numerical Optimization*, arXiv:2511.07836 (2025) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Corner-Anchored Intervals and Projected Boxes -/

/-- The one-dimensional corner-anchored half-open interval $J(t)$: $[0, t)$ when $t \le 1 / 2$,
and $[t, 1)$ when $t > 1 / 2$. -/
@[expose] noncomputable def centeredIco (t : ℝ) : Set ℝ :=
  if t ≤ 1 / 2 then Set.Ico 0 t else Set.Ico t 1

theorem centeredIco_def (t : ℝ) :
    centeredIco t = if t ≤ 1 / 2 then Set.Ico 0 t else Set.Ico t 1 := rfl

@[simp, grind =] theorem mem_centeredIco {t x : ℝ} :
    x ∈ centeredIco t ↔ if t ≤ 1 / 2 then x ∈ Set.Ico 0 t else x ∈ Set.Ico t 1 := by
  rw [centeredIco_def]; split_ifs <;> rfl

/-- Every corner-anchored interval `centeredIco t` is Borel measurable. -/
@[measurability] theorem measurableSet_centeredIco (t : ℝ) : MeasurableSet (centeredIco t) := by
  rw [centeredIco_def]; split_ifs <;> exact measurableSet_Ico

/-- Algebraic identity $\min(t, 1 - t) = 1 / 2 - |t - 1 / 2|$ for all $t \in \mathbb{R}$. -/
theorem min_one_sub (t : ℝ) : min t (1 - t) = 1 / 2 - |t - 1 / 2| := by
  by_cases h : t ≤ 1 / 2
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Real-valued Lebesgue measure of `centeredIco t` for $t \in [0, 1]$. -/
theorem volume_real_centeredIco {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (centeredIco t) = min t (1 - t) := by
  rw [measureReal_def, centeredIco_def]
  split_ifs with h
  · rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht.1, min_eq_left (by linarith)]
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), min_eq_right (by linarith)]

/-- Absolute-value representation of `volume.real (centeredIco t)` for $t \in [0, 1]$. -/
theorem volume_real_centeredIco_eq_sub_abs {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (centeredIco t) = 1 / 2 - |t - 1 / 2| := by
  rw [volume_real_centeredIco ht, min_one_sub]

/-- Projected corner-anchored box $J_u(\mathbf{t}) = \prod_{i \in u} J(t_i) \times
\prod_{i \notin u} [0, 1) \subset \mathbb{R}^d$. -/
@[expose] noncomputable def centeredProjBox {d : ℕ} (u : Finset (Fin d)) (t : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ if i ∈ u then centeredIco (t i) else Set.Ico 0 1

theorem centeredProjBox_def {d : ℕ} (u : Finset (Fin d)) (t : Fin d → ℝ) :
    centeredProjBox u t =
      Set.pi Set.univ fun i ↦ if i ∈ u then centeredIco (t i) else Set.Ico 0 1 := rfl

theorem mem_centeredProjBox {d : ℕ} {u : Finset (Fin d)} {t x : Fin d → ℝ} :
    x ∈ centeredProjBox u t ↔
      ∀ i, if i ∈ u then x i ∈ centeredIco (t i) else x i ∈ Set.Ico 0 1 := by
  rw [centeredProjBox_def, Set.mem_univ_pi]; exact forall_congr' fun _ ↦ by split_ifs <;> rfl

/-- Every projected corner-anchored box `centeredProjBox u t` is Borel measurable. -/
@[measurability] theorem measurableSet_centeredProjBox {d : ℕ} (u : Finset (Fin d))
    (t : Fin d → ℝ) : MeasurableSet (centeredProjBox u t) := by
  rw [centeredProjBox_def]; refine MeasurableSet.univ_pi fun i ↦ ?_
  split_ifs <;> [exact measurableSet_centeredIco (t i); exact measurableSet_Ico]

/-- On the empty coordinate set $u = \emptyset$, `centeredProjBox ∅ t` is `unitCube d`. -/
@[simp, grind =] theorem centeredProjBox_empty {d : ℕ} (t : Fin d → ℝ) :
    centeredProjBox ∅ t = unitCube d := by ext x; simp [mem_centeredProjBox, mem_unitCube]

/-- Real-valued Lebesgue volume of `centeredProjBox u t` when $t_i \in [0, 1]$ for all $i$. -/
theorem volume_real_centeredProjBox {d : ℕ} (u : Finset (Fin d)) {t : Fin d → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (centeredProjBox u t) = ∏ i ∈ u, min (t i) (1 - t i) := by
  rw [measureReal_def, centeredProjBox_def, volume_pi_pi, ENNReal.toReal_prod]
  have hterm (i : Fin d) :
      (volume (if i ∈ u then centeredIco (t i) else Set.Ico (0 : ℝ) 1)).toReal =
        if i ∈ u then min (t i) (1 - t i) else 1 := by
    split_ifs
    · rw [← measureReal_def, volume_real_centeredIco (ht i)]
    · rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  simp_rw [hterm]; rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Full-dimensional corner-anchored box $J(\mathbf{t}) = \prod_{i=1}^d J(t_i)$. -/
@[expose] noncomputable def centeredBox {d : ℕ} (t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  centeredProjBox Finset.univ t

theorem centeredBox_def {d : ℕ} (t : Fin d → ℝ) :
    centeredBox t = centeredProjBox Finset.univ t := rfl

theorem mem_centeredBox {d : ℕ} {t x : Fin d → ℝ} :
    x ∈ centeredBox t ↔ ∀ i, x i ∈ centeredIco (t i) := by
  simp [centeredBox_def, mem_centeredProjBox]

/-- Every full-dimensional corner-anchored box `centeredBox t` is Borel measurable. -/
@[measurability] theorem measurableSet_centeredBox {d : ℕ} (t : Fin d → ℝ) :
    MeasurableSet (centeredBox t) := measurableSet_centeredProjBox Finset.univ t

/-- Real-valued Lebesgue volume of `centeredBox t` when $t_i \in [0, 1]$ for all $i$. -/
theorem volume_real_centeredBox {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (centeredBox t) = ∏ i : Fin d, min (t i) (1 - t i) := by
  rw [centeredBox_def, volume_real_centeredProjBox Finset.univ ht]

/-! ### 2. Geometric Centered $L_2$ Discrepancy -/

/-- Squared unnormalized centered $L_2$ discrepancy
$(\mathrm{CD}_{2, N}(\mathcal{P}))^2 = \sum_{\emptyset \neq u \subseteq \mathrm{Fin}\,d}
\int_{[0, 1)^d} \Delta(\mathcal{P}, J_u(\mathbf{t}))^2\, d\mathbf{t}$. -/
@[expose] noncomputable def l2CenteredDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
    ∫ t in PaperLib.MeasureTheory.unitCube d, (localDiscrepancy P (centeredProjBox u t)) ^ 2

theorem l2CenteredDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2CenteredDiscrepancySq P =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
        ∫ t in unitCube d, (localDiscrepancy P (centeredProjBox u t)) ^ 2 := rfl

/-- Unnormalized centered $L_2$ discrepancy $\mathrm{CD}_{2, N}(\mathcal{P})$. -/
@[expose] noncomputable def l2CenteredDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (l2CenteredDiscrepancySq P)

theorem l2CenteredDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2CenteredDiscrepancy P = Real.sqrt (l2CenteredDiscrepancySq P) := rfl

/-- Nonnegativity of `l2CenteredDiscrepancySq`. -/
theorem l2CenteredDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2CenteredDiscrepancySq P :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `l2CenteredDiscrepancy`. -/
theorem l2CenteredDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2CenteredDiscrepancy P := Real.sqrt_nonneg _

@[simp, grind =] theorem l2CenteredDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2CenteredDiscrepancy P ^ 2 = l2CenteredDiscrepancySq P :=
  Real.sq_sqrt (l2CenteredDiscrepancySq_nonneg P)

/-- Permutation invariance of `l2CenteredDiscrepancySq`. -/
theorem l2CenteredDiscrepancySq_comp_equiv {d N : ℕ} (σ : Fin N ≃ Fin N)
    (P : Fin N → Fin d → ℝ) :
    l2CenteredDiscrepancySq (P ∘ σ) = l2CenteredDiscrepancySq P := by
  simp_rw [l2CenteredDiscrepancySq_def, localDiscrepancy_comp_equiv]

/-- Permutation invariance of `l2CenteredDiscrepancy`. -/
theorem l2CenteredDiscrepancy_comp_equiv {d N : ℕ} (σ : Fin N ≃ Fin N)
    (P : Fin N → Fin d → ℝ) :
    l2CenteredDiscrepancy (P ∘ σ) = l2CenteredDiscrepancy P := by
  rw [l2CenteredDiscrepancy_def, l2CenteredDiscrepancy_def, l2CenteredDiscrepancySq_comp_equiv]

/-- When every point of `P` lies in `unitCube d`, `centeredProjBox ∅ t` has zero discrepancy. -/
theorem localDiscrepancy_centeredProjBox_empty {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) (t : Fin d → ℝ) :
    localDiscrepancy P (centeredProjBox ∅ t) = 0 := by
  rw [centeredProjBox_empty, localDiscrepancy_def, cast_pointCount_eq_sum_indicator,
    volume_real_unitCube, mul_one,
    Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (hP k) (1 : (Fin d → ℝ) → ℝ)]; simp

/-- When every point of `P` lies in `unitCube d`, the sum over nonempty subsets in
`l2CenteredDiscrepancySq P` equals the sum over all subsets `u : Finset (Fin d)`. -/
theorem l2CenteredDiscrepancySq_eq_sum_univ {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    l2CenteredDiscrepancySq P = ∑ u : Finset (Fin d),
      ∫ t in PaperLib.MeasureTheory.unitCube d, (localDiscrepancy P (centeredProjBox u t)) ^ 2 := by
  rw [l2CenteredDiscrepancySq_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
  have h0 :
      ∫ t in unitCube d, (localDiscrepancy P (centeredProjBox ∅ t)) ^ 2 = 0 := by
    simp_rw [localDiscrepancy_centeredProjBox_empty hP]; simp
  rw [h0, zero_add]

/-! ### 3. One-Dimensional Kernel Integrals and Hickernell's Formula -/

private lemma measurable_indicator_centeredIco (x : ℝ) :
    Measurable fun t : ℝ ↦ (centeredIco t).indicator (1 : ℝ → ℝ) x := by
  rw [show (fun t : ℝ ↦ (centeredIco t).indicator (1 : ℝ → ℝ) x) =
      fun t ↦ if t ≤ 1 / 2 then (Set.Ico 0 t).indicator (1 : ℝ → ℝ) x
        else (Set.Ico t 1).indicator (1 : ℝ → ℝ) x by
    ext t; rw [centeredIco_def]; split_ifs <;> rfl]
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · by_cases hx0 : 0 ≤ x
    · rw [show (fun t : ℝ ↦ (Set.Ico 0 t).indicator (1 : ℝ → ℝ) x) = (Set.Ioi x).indicator 1 by
        ext t; by_cases hxt : x < t <;> simp [Set.mem_Ico, Set.mem_Ioi, hx0, hxt]]
      exact measurable_const.indicator measurableSet_Ioi
    · rw [show (fun t : ℝ ↦ (Set.Ico 0 t).indicator (1 : ℝ → ℝ) x) = 0 by
        ext t; simp [Set.mem_Ico, hx0]]; exact measurable_const
  · by_cases hx1 : x < 1
    · rw [show (fun t : ℝ ↦ (Set.Ico t 1).indicator (1 : ℝ → ℝ) x) = (Set.Iic x).indicator 1 by
        ext t; by_cases htx : t ≤ x <;> simp [Set.mem_Ico, Set.mem_Iic, hx1, htx]]
      exact measurable_const.indicator measurableSet_Iic
    · rw [show (fun t : ℝ ↦ (Set.Ico t 1).indicator (1 : ℝ → ℝ) x) = 0 by
        ext t; simp [Set.mem_Ico, hx1]]; exact measurable_const

private lemma indicator_centeredIco_of_lt_half {x t : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (centeredIco t).indicator (1 : ℝ → ℝ) x = (Set.Ioo x (1 / 2)).indicator 1 t := by
  rw [centeredIco_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h]
  by_cases hxt : x < t <;>
    [(rw [Set.indicator_of_mem (s := Set.Ico 0 t) ⟨hx.1, hxt⟩,
        Set.indicator_of_mem (s := Set.Ioo x (1 / 2)) ⟨hxt, ht.2⟩]; rfl);
     rw [Set.indicator_of_notMem (s := Set.Ico 0 t) fun h ↦ hxt h.2,
        Set.indicator_of_notMem (s := Set.Ioo x (1 / 2)) fun h ↦ hxt h.1]]

private lemma indicator_centeredIco_of_half_lt {x t : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (centeredIco t).indicator (1 : ℝ → ℝ) x = (Set.Ioc (1 / 2) x).indicator 1 t := by
  rw [centeredIco_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1)]
  by_cases htx : t ≤ x <;>
    [(rw [Set.indicator_of_mem (s := Set.Ico t 1) ⟨htx, hx.2⟩,
        Set.indicator_of_mem (s := Set.Ioc (1 / 2) x) ⟨ht.1, htx⟩]; rfl);
     rw [Set.indicator_of_notMem (s := Set.Ico t 1) fun h ↦ htx h.1,
        Set.indicator_of_notMem (s := Set.Ioc (1 / 2) x) fun h ↦ htx h.2]]

private lemma integrableOn_Ico_of_bdd {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, |f t| ≤ 1) :
    IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; norm_num) hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht

private lemma setIntegral_Ico_zero_one_split {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) :
    ∫ t in Set.Ico (0 : ℝ) 1, f t =
      (∫ t in Set.Ico (0 : ℝ) (1 / 2), f t) + ∫ t in Set.Ioo (1 / 2 : ℝ) 1, f t := by
  rw [show Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 from
      (Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm,
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      (hf.mono_set (Set.Ico_subset_Ico_right (by norm_num)))
      (hf.mono_set (Set.Ico_subset_Ico_left (by norm_num))),
    setIntegral_congr_set (Ioo_ae_eq_Ico (a := (1 / 2 : ℝ)) (b := 1)).symm]

private lemma setIntegral_Ico_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ico a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma setIntegral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_quad (c₂ c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₂ * t ^ 2 + c₁ * t + c₀) =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma intervalIntegral_lin (c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₁ * t + c₀) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  simpa using intervalIntegral_quad 0 c₁ c₀ a b

/-- One-dimensional centered volume-squared integral $\int_0^1 \lambda(J(t))^2\, dt = 1 / 12$. -/
theorem setIntegral_centeredIco_volume_sq :
    ∫ t in Set.Ico (0 : ℝ) 1, (volume.real (centeredIco t)) ^ 2 = 1 / 12 := by
  have hint : IntegrableOn (fun t : ℝ ↦ (min t (1 - t)) ^ 2) (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_bdd (by fun_prop) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [le_min ht.1 (by linarith [ht.2] : 0 ≤ 1 - t),
        (min_le_left t (1 - t)).trans ht.2.le]
  rw [setIntegral_congr_fun (g := fun t ↦ (min t (1 - t)) ^ 2) measurableSet_Ico
      (fun t ht ↦ by dsimp only; rw [volume_real_centeredIco (Set.Ico_subset_Icc_self ht)]),
    setIntegral_Ico_zero_one_split hint]
  have hL : ∫ t in Set.Ico (0 : ℝ) (1 / 2), (min t (1 - t)) ^ 2 = 1 / 24 := by
    rw [setIntegral_congr_fun (g := fun t : ℝ ↦ t ^ 2) measurableSet_Ico
        (fun t ht ↦ by dsimp only; rw [min_eq_left (by linarith [ht.2])]),
      setIntegral_Ico_eq_interval (by norm_num), integral_pow]; norm_num
  have hR : ∫ t in Set.Ioo (1 / 2 : ℝ) 1, (min t (1 - t)) ^ 2 = 1 / 24 := by
    rw [setIntegral_congr_fun (g := fun t : ℝ ↦ (1 - t) ^ 2) measurableSet_Ioo
        (fun t ht ↦ by dsimp only; rw [min_eq_right (by linarith [ht.1])]),
      setIntegral_Ioo_eq_interval (by norm_num),
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) 1, integral_pow]; norm_num
  rw [hL, hR]; norm_num

/-- One-dimensional centered cross integral
$\int_0^1 \mathbf{1}_{J(t)}(x)\, \lambda(J(t))\, dt =
\frac{1}{2}|x - \frac{1}{2}| - \frac{1}{2}|x - \frac{1}{2}|^2$ for $x \in [0, 1)$. -/
theorem setIntegral_centeredIco_indicator_mul_volume {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∫ t in Set.Ico (0 : ℝ) 1,
      (centeredIco t).indicator (1 : ℝ → ℝ) x * volume.real (centeredIco t) =
      1 / 2 * |x - 1 / 2| - 1 / 2 * |x - 1 / 2| ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (centeredIco t).indicator (1 : ℝ → ℝ) x * min t (1 - t)
  have hint : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_bdd
      ((measurable_indicator_centeredIco x).mul
        (continuous_id.min (continuous_const.sub continuous_id)).measurable)
      fun t ht ↦ by
        dsimp only [g]; rw [abs_mul]
        have hind : |(centeredIco t).indicator (1 : ℝ → ℝ) x| ≤ 1 := by
          by_cases h : x ∈ centeredIco t <;> simp [h]
        have hmin : |min t (1 - t)| ≤ 1 := by
          rw [abs_of_nonneg (le_min ht.1 (by linarith [ht.2]))]
          exact (min_le_left _ _).trans ht.2.le
        nlinarith [abs_nonneg ((centeredIco t).indicator (1 : ℝ → ℝ) x), abs_nonneg (min t (1 - t))]
  rw [setIntegral_congr_fun (g := g) measurableSet_Ico (fun t ht ↦ by
      dsimp only [g]; rw [volume_real_centeredIco (Set.Ico_subset_Icc_self ht)]),
    setIntegral_Ico_zero_one_split hint]
  have hL : ∫ t in Set.Ico (0 : ℝ) (1 / 2), g t = ∫ t in Set.Ioo x (1 / 2), t := by
    have hc : Set.EqOn g ((Set.Ioo x (1 / 2)).indicator fun t ↦ t) (Set.Ico 0 (1 / 2)) :=
      fun t ht ↦ by
        dsimp only [g]
        rw [indicator_centeredIco_of_lt_half hx ht, min_eq_left (by linarith [ht.2])]
        by_cases h : t ∈ Set.Ioo x (1 / 2)
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_indicator measurableSet_Ioo,
      (Set.inter_eq_right (s := Set.Ico 0 (1 / 2)) (t := Set.Ioo x (1 / 2))).mpr
        fun _ ht ↦ ⟨hx.1.trans ht.1.le, ht.2⟩]
  have hR : ∫ t in Set.Ioo (1 / 2 : ℝ) 1, g t = ∫ t in Set.Ioc (1 / 2) x, ((-1 : ℝ) * t + 1) := by
    have hc : Set.EqOn g ((Set.Ioc (1 / 2) x).indicator fun t ↦ (-1 : ℝ) * t + 1)
        (Set.Ioo (1 / 2) 1) := fun t ht ↦ by
      dsimp only [g]
      rw [indicator_centeredIco_of_half_lt hx ht, min_eq_right (by linarith [ht.1])]
      by_cases h : t ∈ Set.Ioc (1 / 2) x
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply]; ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_indicator measurableSet_Ioc,
      (Set.inter_eq_right (s := Set.Ioo (1 / 2) 1) (t := Set.Ioc (1 / 2) x)).mpr
        fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hx.2⟩]
  rw [hL, hR]
  by_cases hxh : x < 1 / 2
  · rw [Set.Ioc_eq_empty (by linarith), setIntegral_empty, add_zero,
      setIntegral_Ioo_eq_interval hxh.le, integral_id, abs_of_neg (by linarith)]; ring
  · push Not at hxh
    rw [Set.Ioo_eq_empty (by linarith), setIntegral_empty, zero_add,
      ← intervalIntegral.integral_of_le hxh, intervalIntegral_lin,
      abs_of_nonneg (by linarith)]; ring

private lemma setIntegral_centeredIco_indicator_mul_indicator_of_le {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (hxy : x ≤ y) :
    ∫ t in Set.Ico (0 : ℝ) 1,
      (centeredIco t).indicator (1 : ℝ → ℝ) x * (centeredIco t).indicator (1 : ℝ → ℝ) y =
      1 / 2 * |x - 1 / 2| + 1 / 2 * |y - 1 / 2| - 1 / 2 * |x - y| := by
  let g : ℝ → ℝ := fun t ↦
    (centeredIco t).indicator (1 : ℝ → ℝ) x * (centeredIco t).indicator (1 : ℝ → ℝ) y
  have hint : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_bdd
      ((measurable_indicator_centeredIco x).mul (measurable_indicator_centeredIco y)) fun t _ ↦ by
        dsimp only [g]
        by_cases hx' : x ∈ centeredIco t <;> by_cases hy' : y ∈ centeredIco t <;> simp [hx', hy']
  change ∫ t in Set.Ico (0 : ℝ) 1, g t = _
  rw [setIntegral_Ico_zero_one_split hint]
  have hL : ∫ t in Set.Ico (0 : ℝ) (1 / 2), g t = volume.real (Set.Ioo y (1 / 2)) := by
    have hc : Set.EqOn g ((Set.Ioo y (1 / 2)).indicator fun _ ↦ (1 : ℝ))
        (Set.Ico 0 (1 / 2)) := fun t ht ↦ by
      dsimp only [g]
      rw [indicator_centeredIco_of_lt_half hx ht, indicator_centeredIco_of_lt_half hy ht]
      by_cases h : t ∈ Set.Ioo y (1 / 2)
      · rw [Set.indicator_of_mem (s := Set.Ioo x (1 / 2)) ⟨hxy.trans_lt h.1, h.2⟩,
          Set.indicator_of_mem h, Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico hc, setIntegral_indicator measurableSet_Ioo,
      (Set.inter_eq_right (s := Set.Ico 0 (1 / 2)) (t := Set.Ioo y (1 / 2))).mpr
        fun _ ht ↦ ⟨hy.1.trans ht.1.le, ht.2⟩, setIntegral_const, smul_eq_mul, mul_one]
  have hR : ∫ t in Set.Ioo (1 / 2 : ℝ) 1, g t = volume.real (Set.Ioc (1 / 2) x) := by
    have hc : Set.EqOn g ((Set.Ioc (1 / 2) x).indicator fun _ ↦ (1 : ℝ))
        (Set.Ioo (1 / 2) 1) := fun t ht ↦ by
      dsimp only [g]
      rw [indicator_centeredIco_of_half_lt hx ht, indicator_centeredIco_of_half_lt hy ht]
      by_cases h : t ∈ Set.Ioc (1 / 2) x
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (s := Set.Ioc (1 / 2) y) ⟨h.1, h.2.trans hxy⟩,
          Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_indicator measurableSet_Ioc,
      (Set.inter_eq_right (s := Set.Ioo (1 / 2) 1) (t := Set.Ioc (1 / 2) x)).mpr
        fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hx.2⟩, setIntegral_const, smul_eq_mul, mul_one]
  rw [hL, hR, measureReal_def, Real.volume_Ioo, measureReal_def, Real.volume_Ioc,
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  by_cases hyh : y < 1 / 2
  · rw [ENNReal.toReal_ofReal (by linarith), ENNReal.ofReal_eq_zero.mpr (by linarith),
      ENNReal.toReal_zero, abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring
  · by_cases hxh : x < 1 / 2
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.ofReal_eq_zero.mpr (by linarith),
        ENNReal.toReal_zero, abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; ring

/-- One-dimensional centered pairwise indicator integral
$\int_0^1 \mathbf{1}_{J(t)}(x)\, \mathbf{1}_{J(t)}(y)\, dt =
\frac{1}{2}|x - \frac{1}{2}| + \frac{1}{2}|y - \frac{1}{2}| - \frac{1}{2}|x - y|$ for
$x, y \in [0, 1)$. -/
theorem setIntegral_centeredIco_indicator_mul_indicator {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∫ t in Set.Ico (0 : ℝ) 1,
      (centeredIco t).indicator (1 : ℝ → ℝ) x * (centeredIco t).indicator (1 : ℝ → ℝ) y =
      1 / 2 * |x - 1 / 2| + 1 / 2 * |y - 1 / 2| - 1 / 2 * |x - y| := by
  rcases le_total x y with hxy | hyx
  · exact setIntegral_centeredIco_indicator_mul_indicator_of_le hx hy hxy
  · simp_rw [mul_comm ((centeredIco _).indicator (1 : ℝ → ℝ) x)]
    rw [setIntegral_centeredIco_indicator_mul_indicator_of_le hy hx hyx, abs_sub_comm y x]; ring

private lemma integral_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x - g x + h x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  rw [show ∫ x, (f x - g x + h x) ∂μ = (∫ x, (f x - g x) ∂μ) + ∫ x, h x ∂μ from
    integral_add (hf.sub hg) hh, integral_sub hf hg]

private lemma setIntegral_unitCube_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ x in PaperLib.MeasureTheory.unitCube d, ∏ i, f i (x i) =
      ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, f i t := by
  rw [unitCube_def, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma integrableOn_unitCube_prod {d : ℕ} {h : Fin d → ℝ → ℝ}
    (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 1, |h i t| ≤ 1) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i : Fin d, h i (x i))
      (PaperLib.MeasureTheory.unitCube d) volume := by
  refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    (Finset.measurable_prod _ fun i _ ↦ (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hb i (x i) (mem_unitCube.mp hx i)

private lemma indicator_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma setIntegral_unitCube_sq_sum_sub_mul {d N : ℕ}
    (v : Fin d → ℝ → ℝ) (a : Fin N → Fin d → ℝ → ℝ)
    (hv_m : ∀ i, Measurable (v i)) (ha_m : ∀ k i, Measurable (a k i))
    (hv_b : ∀ i, ∀ t ∈ Set.Ico (0 : ℝ) 1, |v i t| ≤ 1) (ha_b : ∀ k i t, |a k i t| ≤ 1) :
    ∫ x in PaperLib.MeasureTheory.unitCube d,
      ((∑ k : Fin N, ∏ i : Fin d, a k i (x i)) - (N : ℝ) * ∏ i : Fin d, v i (x i)) ^ 2 =
      ((N : ℝ) ^ 2 * (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, (v i t) ^ 2) -
        2 * (N : ℝ) * (∑ k : Fin N, ∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, v i t * a k i t)) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, a k i t * a l i t := by
  have h1 := (integrableOn_unitCube_prod (h := fun i t ↦ (v i t) ^ 2)
    (fun i ↦ (hv_m i).pow_const 2) fun i t ht ↦ by
      rw [abs_sq, ← sq_abs]; nlinarith [hv_b i t ht, abs_nonneg (v i t)]).const_mul ((N : ℝ) ^ 2)
  have h2 (k : Fin N) := integrableOn_unitCube_prod (h := fun i t ↦ v i t * a k i t)
    (fun i ↦ (hv_m i).mul (ha_m k i)) fun i t ht ↦ by
      rw [abs_mul]; nlinarith [hv_b i t ht, ha_b k i t, abs_nonneg (v i t), abs_nonneg (a k i t)]
  have h3 (k l : Fin N) := integrableOn_unitCube_prod (h := fun i t ↦ a k i t * a l i t)
    (fun i ↦ (ha_m k i).mul (ha_m l i)) fun i t _ ↦ by
      rw [abs_mul]; nlinarith [ha_b k i t, ha_b l i t, abs_nonneg (a k i t), abs_nonneg (a l i t)]
  have h2s := (integrable_finsetSum Finset.univ fun k _ ↦ h2 k).const_mul (2 * (N : ℝ))
  have h3s := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ h3 k l
  have hExp : (fun x : Fin d → ℝ ↦
      ((∑ k : Fin N, ∏ i : Fin d, a k i (x i)) - (N : ℝ) * ∏ i : Fin d, v i (x i)) ^ 2) =
      fun x ↦ ((N : ℝ) ^ 2 * (∏ i : Fin d, (v i (x i)) ^ 2) -
        2 * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d, v i (x i) * a k i (x i)) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, a k i (x i) * a l i (x i) := by
    ext x
    have hmul : (∏ i : Fin d, v i (x i)) * ∑ k : Fin N, ∏ i : Fin d, a k i (x i) =
        ∑ k : Fin N, ∏ i : Fin d, v i (x i) * a k i (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm
    have hsq : (∑ k : Fin N, ∏ i : Fin d, a k i (x i)) ^ 2 =
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, a k i (x i) * a l i (x i) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm)
    rw [← hmul, ← hsq, Finset.prod_pow Finset.univ 2 fun i ↦ v i (x i)]; ring
  rw [hExp, integral_sub_add h1 h2s h3s, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ h2 k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ h3 k l,
    setIntegral_unitCube_prod (fun i t ↦ (v i t) ^ 2)]
  have hS2 (k : Fin N) := setIntegral_unitCube_prod (fun i t ↦ v i t * a k i t)
  have hS3 (k : Fin N) : ∫ x in unitCube d, ∑ l, ∏ i, a k i (x i) * a l i (x i) =
      ∑ l, ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, a k i t * a l i t := by
    rw [integral_finsetSum _ fun l _ ↦ h3 k l]
    exact Finset.sum_congr rfl fun l _ ↦ setIntegral_unitCube_prod (fun i t ↦ a k i t * a l i t)
  simp_rw [hS2, hS3]

private lemma prod_setIntegral_ite_mem {d : ℕ} (u : Finset (Fin d))
    (h : Fin d → ℝ → ℝ) (w : Fin d → ℝ)
    (hw : ∀ i, ∫ t in Set.Ico (0 : ℝ) 1, h i t = w i) :
    (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, if i ∈ u then h i t else 1) = ∏ i ∈ u, w i := by
  have hi (i : Fin d) :
      (∫ t in Set.Ico (0 : ℝ) 1, if i ∈ u then h i t else 1) = if i ∈ u then w i else 1 := by
    split_ifs <;> [exact hw i;
      (rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico]; norm_num)]
  simp_rw [hi]; rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma setIntegral_centeredProjBox_sq {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) (u : Finset (Fin d)) :
    ∫ t in PaperLib.MeasureTheory.unitCube d, (localDiscrepancy P (centeredProjBox u t)) ^ 2 =
      ((N : ℝ) ^ 2 * (∏ _i ∈ u, (1 / 12 : ℝ)) -
        2 * (N : ℝ) * ∑ k : Fin N,
          ∏ i ∈ u, (1 / 2 * |P k i - 1 / 2| - 1 / 2 * |P k i - 1 / 2| ^ 2)) +
        ∑ k : Fin N, ∑ l : Fin N,
          ∏ i ∈ u,
            (1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|) := by
  let v : Fin d → ℝ → ℝ := fun i t ↦ if i ∈ u then min t (1 - t) else 1
  let a : Fin N → Fin d → ℝ → ℝ := fun k i t ↦
    if i ∈ u then (centeredIco t).indicator (1 : ℝ → ℝ) (P k i) else 1
  have hEq : ∫ t in unitCube d, (localDiscrepancy P (centeredProjBox u t)) ^ 2 =
      ∫ t in PaperLib.MeasureTheory.unitCube d,
        ((∑ k : Fin N, ∏ i : Fin d, a k i (t i)) - (N : ℝ) * ∏ i : Fin d, v i (t i)) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
    have hvol : volume.real (centeredProjBox u t) = ∏ i : Fin d, v i (t i) := by
      rw [volume_real_centeredProjBox u fun i ↦ Set.Ico_subset_Icc_self (mem_unitCube.mp ht i)]
      dsimp only [v]; rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hcnt (k : Fin N) : (centeredProjBox u t).indicator (1 : (Fin d → ℝ) → ℝ) (P k) =
        ∏ i : Fin d, a k i (t i) := by
      rw [centeredProjBox_def, indicator_pi_eq_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [a]; split_ifs <;> [rfl; exact Set.indicator_of_mem (mem_unitCube.mp (hP k) i) 1]
    rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, hvol]; simp_rw [hcnt]
  rw [hEq, setIntegral_unitCube_sq_sum_sub_mul v a
    (fun i ↦ by dsimp only [v]; split_ifs <;>
      [exact (continuous_id.min (continuous_const.sub continuous_id)).measurable;
       exact measurable_const])
    (fun k i ↦ by dsimp only [a]; split_ifs <;>
      [exact measurable_indicator_centeredIco (P k i); exact measurable_const])
    (fun i t ht ↦ by
      dsimp only [v]; split_ifs
      · rw [abs_of_nonneg (le_min ht.1 (by linarith [ht.2]))]; exact (min_le_left _ _).trans ht.2.le
      · norm_num)
    (fun k i t ↦ by
      dsimp only [a]; split_ifs
      · by_cases h : P k i ∈ centeredIco t <;> simp [h]
      · norm_num)]
  have h1 : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, (v i t) ^ 2) = ∏ _i ∈ u, (1 / 12 : ℝ) := by
    simp_rw [show ∀ (i : Fin d) (t : ℝ), (v i t) ^ 2 =
      if i ∈ u then (min t (1 - t)) ^ 2 else 1 by intro i t; dsimp only [v]; split_ifs <;> simp]
    exact prod_setIntegral_ite_mem u _ _ fun _ ↦ setIntegral_centeredIco_volume_sq ▸
      setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
        rw [volume_real_centeredIco (Set.Ico_subset_Icc_self ht)]
  have h2 (k : Fin N) : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, v i t * a k i t) =
      ∏ i ∈ u, (1 / 2 * |P k i - 1 / 2| - 1 / 2 * |P k i - 1 / 2| ^ 2) := by
    simp_rw [show ∀ (i : Fin d) (t : ℝ), v i t * a k i t = if i ∈ u then
        min t (1 - t) * (centeredIco t).indicator (1 : ℝ → ℝ) (P k i) else 1 by
      intro i t; dsimp only [v, a]; split_ifs <;> simp]
    exact prod_setIntegral_ite_mem u _ _ fun i ↦
      (setIntegral_centeredIco_indicator_mul_volume (mem_unitCube.mp (hP k) i)) ▸
        setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
          rw [volume_real_centeredIco (Set.Ico_subset_Icc_self ht), mul_comm]
  have h3 (k l : Fin N) : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, a k i t * a l i t) =
      ∏ i ∈ u, (1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|) := by
    simp_rw [show ∀ (i : Fin d) (t : ℝ), a k i t * a l i t = if i ∈ u then
        (centeredIco t).indicator (1 : ℝ → ℝ) (P k i) *
          (centeredIco t).indicator (1 : ℝ → ℝ) (P l i) else 1 by
      intro i t; dsimp only [a]; split_ifs <;> simp]
    exact prod_setIntegral_ite_mem u _ _ fun i ↦ setIntegral_centeredIco_indicator_mul_indicator
      (mem_unitCube.mp (hP k) i) (mem_unitCube.mp (hP l) i)
  rw [h1]; simp_rw [h2, h3]

private lemma sum_finset_prod_eq_prod_one_add {d : ℕ} (f : Fin d → ℝ) :
    ∑ u : Finset (Fin d), ∏ i ∈ u, f i = ∏ i : Fin d, (1 + f i) := by
  rw [Finset.prod_one_add, show (Finset.univ : Finset (Fin d)).powerset = Finset.univ by ext; simp]

/-- **Hickernell's closed-form formula** for the squared unnormalized centered $L_2$ discrepancy of
any $N$-point configuration in $[0, 1)^d$ (valid for all $d, N \in \mathbb{N}$). -/
theorem l2CenteredDiscrepancySq_eq_hickernell {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    l2CenteredDiscrepancySq P =
      (N : ℝ) ^ 2 * (13 / 12 : ℝ) ^ d
        - 2 * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d,
            (1 + 1 / 2 * |P k i - 1 / 2| - 1 / 2 * |P k i - 1 / 2| ^ 2)
        + ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d,
            (1 + 1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|) := by
  rw [l2CenteredDiscrepancySq_eq_sum_univ hP]
  simp_rw [setIntegral_centeredProjBox_sq hP]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ u : Finset (Fin d), ∏ _i ∈ u, (1 / 12 : ℝ) = (13 / 12 : ℝ) ^ d := by
    rw [sum_finset_prod_eq_prod_one_add (fun _ ↦ (1 / 12 : ℝ)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; norm_num
  have hsum {ι : Type} [Fintype ι] (g : ι → Fin d → ℝ) :
      ∑ u : Finset (Fin d), ∑ x : ι, ∏ i ∈ u, g x i = ∑ x : ι, ∏ i : Fin d, (1 + g x i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ sum_finset_prod_eq_prod_one_add (g x)
  have h2 := hsum fun k : Fin N ↦ fun i ↦ 1 / 2 * |P k i - 1 / 2| - 1 / 2 * |P k i - 1 / 2| ^ 2
  have h3 : ∑ u : Finset (Fin d), ∑ k : Fin N, ∑ l : Fin N,
      ∏ i ∈ u, (1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|) =
      ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d,
        (1 + 1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (hsum fun l i ↦
      1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; congr 3
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring

/-! ### 4. Reflection Symmetry, Center Cluster Evaluations & Uniform Cube Expectations -/

/-- Reflecting any subset $s \subseteq \mathrm{Fin}\,d$ of coordinates across $1 / 2$ preserves
`l2CenteredDiscrepancySq` for every configuration in $(0, 1)^d$. -/
theorem l2CenteredDiscrepancySq_reflect_finset {d N : ℕ} (s : Finset (Fin d))
    {P : Fin N → Fin d → ℝ} (hP : ∀ k i, P k i ∈ Set.Ioo (0 : ℝ) 1) :
    l2CenteredDiscrepancySq (fun k i ↦ if i ∈ s then 1 - P k i else P k i) =
      l2CenteredDiscrepancySq P := by
  let Q : Fin N → Fin d → ℝ := fun k i ↦ if i ∈ s then 1 - P k i else P k i
  have hQ_uc : ∀ k, Q k ∈ PaperLib.MeasureTheory.unitCube d := fun k ↦ mem_unitCube.mpr fun i ↦ by
    dsimp only [Q]; split_ifs <;>
      [exact ⟨by linarith [(hP k i).2], by linarith [(hP k i).1]⟩;
       exact ⟨(hP k i).1.le, (hP k i).2⟩]
  have habs1 (k : Fin N) (i : Fin d) : |Q k i - 1 / 2| = |P k i - 1 / 2| := by
    dsimp only [Q]; split_ifs <;>
      [rw [show 1 - P k i - 1 / 2 = -(P k i - 1 / 2) by ring, abs_neg]; rfl]
  have habs2 (k l : Fin N) (i : Fin d) : |Q k i - Q l i| = |P k i - P l i| := by
    dsimp only [Q]; split_ifs <;>
      [rw [show (1 - P k i) - (1 - P l i) = -(P k i - P l i) by ring, abs_neg]; rfl]
  change l2CenteredDiscrepancySq Q = l2CenteredDiscrepancySq P
  rw [l2CenteredDiscrepancySq_eq_hickernell hQ_uc,
    l2CenteredDiscrepancySq_eq_hickernell fun k ↦ mem_unitCube.mpr fun i ↦
      ⟨(hP k i).1.le, (hP k i).2⟩]
  simp_rw [habs1, habs2]

/-- Global reflection `x ↦ 1 - x` preserves `l2CenteredDiscrepancySq` on $(0, 1)^d$. -/
theorem l2CenteredDiscrepancySq_one_sub {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k i, P k i ∈ Set.Ioo (0 : ℝ) 1) :
    l2CenteredDiscrepancySq (fun k i ↦ 1 - P k i) = l2CenteredDiscrepancySq P := by
  simpa using l2CenteredDiscrepancySq_reflect_finset Finset.univ hP

/-- Global reflection `x ↦ 1 - x` preserves `l2CenteredDiscrepancy` on $(0, 1)^d$. -/
theorem l2CenteredDiscrepancy_one_sub {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k i, P k i ∈ Set.Ioo (0 : ℝ) 1) :
    l2CenteredDiscrepancy (fun k i ↦ 1 - P k i) = l2CenteredDiscrepancy P := by
  rw [l2CenteredDiscrepancy_def, l2CenteredDiscrepancy_def, l2CenteredDiscrepancySq_one_sub hP]

/-- Coordinate permutation invariance of `l2CenteredDiscrepancySq` on `unitCube d`. -/
theorem l2CenteredDiscrepancySq_comp_coord_equiv {d N : ℕ} (τ : Fin d ≃ Fin d)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    l2CenteredDiscrepancySq (fun k i ↦ P k (τ i)) = l2CenteredDiscrepancySq P := by
  rw [l2CenteredDiscrepancySq_eq_hickernell
      (fun k ↦ mem_unitCube.mpr fun i ↦ mem_unitCube.mp (hP k) (τ i)),
    l2CenteredDiscrepancySq_eq_hickernell hP]
  have h1 (k : Fin N) :=
    τ.prod_comp fun i ↦ 1 + 1 / 2 * |P k i - 1 / 2| - 1 / 2 * |P k i - 1 / 2| ^ 2
  have h2 (k l : Fin N) := τ.prod_comp fun i ↦
    1 + 1 / 2 * |P k i - 1 / 2| + 1 / 2 * |P l i - 1 / 2| - 1 / 2 * |P k i - P l i|
  simp_rw [h1, h2]

/-- Squared $L_2$ star discrepancy of $((1 / 4, 1 / 4))$ ($d = 2, N = 1$) equals $1079 / 4608$. -/
theorem l2StarDiscrepancySq_singleton_quarter_two :
    l2StarDiscrepancySq (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ)) = 1079 / 4608 := by
  rw [l2StarDiscrepancySq_eq_warnock fun _ ↦ mem_unitCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Squared $L_2$ star discrepancy of $((3 / 4, 3 / 4))$ ($d = 2, N = 1$) equals $359 / 4608$. -/
theorem l2StarDiscrepancySq_singleton_three_quarters_two :
    l2StarDiscrepancySq (fun (_ : Fin 1) (_ : Fin 2) ↦ (3 / 4 : ℝ)) = 359 / 4608 := by
  rw [l2StarDiscrepancySq_eq_warnock fun _ ↦ mem_unitCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Concrete interior witness ($d = 2, N = 1$, $x = (1 / 4, 1 / 4)$ vs $1 - x = (3 / 4, 3 / 4)$)
showing that `l2StarDiscrepancySq` is not invariant under reflection across $1 / 2$. -/
theorem l2StarDiscrepancySq_one_sub_ne_quarter_two :
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    l2StarDiscrepancySq (fun k i ↦ 1 - P k i) ≠ l2StarDiscrepancySq P := by
  intro P
  rw [show (fun (k : Fin 1) (i : Fin 2) ↦ 1 - P k i) = fun _ _ ↦ (3 / 4 : ℝ) by
      ext; dsimp [P]; norm_num,
    l2StarDiscrepancySq_singleton_three_quarters_two, l2StarDiscrepancySq_singleton_quarter_two]
  norm_num

/-- Exact evaluation of `l2CenteredDiscrepancySq` at the cube center $(1 / 2, \dots, 1 / 2)$. -/
theorem l2CenteredDiscrepancySq_const_half (d N : ℕ) :
    l2CenteredDiscrepancySq (fun _ : Fin N ↦ fun _ : Fin d ↦ (1 / 2 : ℝ)) =
      (N : ℝ) ^ 2 * ((13 / 12 : ℝ) ^ d - 1) := by
  rw [l2CenteredDiscrepancySq_eq_hickernell
    fun _ ↦ mem_unitCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩]
  simp only [sub_self, abs_zero, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]; ring

/-- Exact evaluation of `l2StarDiscrepancySq` when all $N$ points sit at the cube center
$(1 / 2, \dots, 1 / 2)$. -/
theorem l2StarDiscrepancySq_const_half (d N : ℕ) :
    l2StarDiscrepancySq (fun _ : Fin N ↦ fun _ : Fin d ↦ (1 / 2 : ℝ)) =
      (N : ℝ) ^ 2 * ((1 / 3 : ℝ) ^ d - 2 * (3 / 8 : ℝ) ^ d + (1 / 2 : ℝ) ^ d) := by
  rw [l2StarDiscrepancySq_eq_warnock fun _ ↦ mem_unitCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩]
  simp only [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num,
    show (1 : ℝ) - max (1 / 2 : ℝ) (1 / 2) = 1 / 2 by norm_num, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  rw [show (2 * (N : ℝ) / (2 : ℝ) ^ d) * ((N : ℝ) * (3 / 4 : ℝ) ^ d) =
      2 * (N : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ d * (3 / 4 : ℝ) ^ d) by rw [one_div, inv_pow]; ring,
    ← mul_pow, show (1 / 2 : ℝ) * (3 / 4) = 3 / 8 by norm_num,
    show (N : ℝ) ^ 2 / (3 : ℝ) ^ d = (N : ℝ) ^ 2 * (1 / 3 : ℝ) ^ d by
      rw [one_div, inv_pow, div_eq_mul_inv]]; ring

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

private lemma ae_forall_pi_uniformCubeMeasure {d N : ℕ} {s : Set (Fin d → ℝ)}
    (hs : ∀ᵐ u ∂uniformCubeMeasure d, u ∈ s) :
    ∀ᵐ P ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d), ∀ k : Fin N, P k ∈ s :=
  ae_all_iff.mpr fun k ↦
    (measurePreserving_eval (fun _ : Fin N ↦ uniformCubeMeasure d) k).quasiMeasurePreserving.ae hs

private lemma measurePreserving_pair_pi_uniformCubeMeasure (d N : ℕ) {k l : Fin N}
    (hkl : k ≠ l) :
    MeasurePreserving (fun P : Fin N → Fin d → ℝ ↦ (P k, P l))
      (Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d)
      ((uniformCubeMeasure d).prod (uniformCubeMeasure d)) := by
  let μN : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d
  have hind : IndepFun (fun P : Fin N → Fin d → ℝ ↦ P k) (fun P ↦ P l) μN :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ uniformCubeMeasure d)
      (fun _ ↦ aemeasurable_id)).indepFun hkl
  refine ⟨(measurable_pi_apply k).prodMk (measurable_pi_apply l), ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
      (measurable_pi_apply l).aemeasurable).mp hind,
    (measurePreserving_eval (fun _ : Fin N ↦ uniformCubeMeasure d) k).map_eq,
    (measurePreserving_eval (fun _ : Fin N ↦ uniformCubeMeasure d) l).map_eq]

private lemma measurable_prod_pair_coord {d : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, g (q.1 i) (q.2 i) :=
  Finset.measurable_prod _ fun i _ ↦ by
    change Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ Function.uncurry g (q.1 i, q.2 i)
    exact hg.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

private lemma integrable_of_ae_prod_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ} {h : α → Fin d → ℝ} (hm : Measurable fun a ↦ ∏ i : Fin d, h a i)
    {B : ℝ} (hb : ∀ᵐ a ∂μ, ∀ i : Fin d, |h a i| ≤ B) :
    Integrable (fun a ↦ ∏ i : Fin d, h a i) μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable (B ^ d) (hb.mono fun a ha ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ha i).trans_eq
    (by simp [Finset.prod_const])

private lemma sum_pair_const {N : ℕ} (diag off : ℝ) :
    (∑ k : Fin N, ∑ l : Fin N, if k = l then diag else off) =
      (N : ℝ) * diag + (N : ℝ) * ((N : ℝ) - 1) * off := by
  have hrow (k : Fin N) : (∑ l : Fin N, if k = l then diag else off) =
      diag + ((N : ℝ) - 1) * off := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_congr rfl fun l hl ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hl) :
          (if k = l then diag else off) = off),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos k), Nat.cast_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_closedForm_uniformCube {d N : ℕ} {F : (Fin N → Fin d → ℝ) → ℝ}
    (c₀ c₁ : ℝ) {f₁ : ℝ → ℝ} {f₂ : ℝ → ℝ → ℝ}
    (hf₁_c : Continuous f₁) (hf₂_c : Continuous (Function.uncurry f₂)) {B : ℝ}
    (hf₁_b : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f₁ x| ≤ B)
    (hf₂_b : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f₂ x y| ≤ B)
    (hF : ∀ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) →
      F P = (c₀ - c₁ * ∑ k : Fin N, ∏ i : Fin d, f₁ (P k i)) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, f₂ (P k i) (P l i)) :
    ∫ P, F P ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) =
      c₀ - c₁ * (N : ℝ) * (∫ x in Set.Icc (0 : ℝ) 1, f₁ x) ^ d +
        (N : ℝ) * (∫ x in Set.Icc (0 : ℝ) 1, f₂ x x) ^ d +
        (N : ℝ) * ((N : ℝ) - 1) *
          (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, f₂ x y) ^ d := by
  let μN : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d
  have hi1 (k : Fin N) : Integrable (fun P : Fin N → Fin d → ℝ ↦ ∏ i : Fin d, f₁ (P k i)) μN :=
    integrable_of_ae_prod_le (Finset.measurable_prod _ fun i _ ↦
        hf₁_c.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply k)))
      ((ae_forall_pi_uniformCubeMeasure (ae_mem_Icc_uniformCubeMeasure d)).mono fun P hP i ↦
        hf₁_b (P k i) ⟨(hP k).1 i, (hP k).2 i⟩)
  have hi2 (k l : Fin N) :
      Integrable (fun P : Fin N → Fin d → ℝ ↦ ∏ i : Fin d, f₂ (P k i) (P l i)) μN :=
    integrable_of_ae_prod_le (by
        change Measurable ((fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, f₂ (q.1 i) (q.2 i)) ∘
          fun P : Fin N → Fin d → ℝ ↦ (P k, P l))
        exact (measurable_prod_pair_coord hf₂_c).comp
          ((measurable_pi_apply k).prodMk (measurable_pi_apply l)))
      ((ae_forall_pi_uniformCubeMeasure (ae_mem_Icc_uniformCubeMeasure d)).mono fun P hP i ↦
        hf₂_b (P k i) ⟨(hP k).1 i, (hP k).2 i⟩ (P l i) ⟨(hP l).1 i, (hP l).2 i⟩)
  have hsingle {g : ℝ → ℝ} (hg : Continuous g) (k : Fin N) :
      ∫ P, (∏ i : Fin d, g (P k i)) ∂μN = (∫ x in Set.Icc (0 : ℝ) 1, g x) ^ d := by
    rw [integral_comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N ↦ uniformCubeMeasure d) k)
        (f := fun u : Fin d → ℝ ↦ ∏ i : Fin d, g (u i))
        (Finset.measurable_prod _ fun i _ ↦ hg.measurable.comp
          (measurable_pi_apply i)).aestronglyMeasurable,
      uniformCubeMeasure_def, integral_fintype_prod_eq_prod]
    simp [Finset.prod_const]
  have hpair_int : Integrable
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, f₂ (q.1 i) (q.2 i))
      ((uniformCubeMeasure d).prod (uniformCubeMeasure d)) :=
    integrable_of_ae_prod_le (measurable_prod_pair_coord hf₂_c)
      (((Measure.ae_prod_iff_ae_ae
        ((isClosed_Icc.measurableSet.preimage measurable_fst).inter
          (isClosed_Icc.measurableSet.preimage measurable_snd))).mpr
        ((ae_mem_Icc_uniformCubeMeasure d).mono fun _ hu ↦
          (ae_mem_Icc_uniformCubeMeasure d).mono fun _ hv ↦ ⟨hu, hv⟩)).mono
        fun q ⟨hu, hv⟩ i ↦ hf₂_b (q.1 i) ⟨hu.1 i, hu.2 i⟩ (q.2 i) ⟨hv.1 i, hv.2 i⟩)
  have hpair (k l : Fin N) : ∫ P, (∏ i : Fin d, f₂ (P k i) (P l i)) ∂μN =
      if k = l then (∫ x in Set.Icc (0 : ℝ) 1, f₂ x x) ^ d
      else (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, f₂ x y) ^ d := by
    split_ifs with hkl
    · subst hkl; exact hsingle (hf₂_c.comp (continuous_id.prodMk continuous_id)) k
    · rw [integral_comp_measurePreserving (measurePreserving_pair_pi_uniformCubeMeasure d N hkl)
          (f := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ i : Fin d, f₂ (q.1 i) (q.2 i))
          (measurable_prod_pair_coord hf₂_c).aestronglyMeasurable, integral_prod _ hpair_int]
      simp_rw [show ∀ u : Fin d → ℝ, ∫ v, (∏ i : Fin d, f₂ (u i) (v i)) ∂uniformCubeMeasure d =
        ∏ i : Fin d, ∫ y in Set.Icc (0 : ℝ) 1, f₂ (u i) y by
          intro _; rw [uniformCubeMeasure_def, integral_fintype_prod_eq_prod]]
      rw [uniformCubeMeasure_def,
        integral_fintype_prod_eq_prod (f := fun _ x ↦ ∫ y in Set.Icc (0 : ℝ) 1, f₂ x y)]
      simp [Finset.prod_const]
  have hi1s := (integrable_finsetSum Finset.univ fun k _ ↦ hi1 k).const_mul c₁
  have hi2s := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hi2 k l
  change ∫ P, F P ∂μN = _
  rw [integral_congr_ae
      ((ae_forall_pi_uniformCubeMeasure (ae_mem_unitCube_uniformCubeMeasure d)).mono hF),
    integral_sub_add (integrable_const _) hi1s hi2s, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ fun k _ ↦ hi1 k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi2 k l]
  simp_rw [hsingle hf₁_c, integral_finsetSum _ fun l _ ↦ hi2 _ l, hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_pair_const]; ring

private lemma setIntegral_Icc_split_quad {f : ℝ → ℝ} (hf : Continuous f) {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (a₂ a₁ a₀ b₂ b₁ b₀ : ℝ)
    (hL : ∀ x ∈ Set.Ioc 0 m, f x = a₂ * x ^ 2 + a₁ * x + a₀)
    (hR : ∀ x ∈ Set.Ioc m 1, f x = b₂ * x ^ 2 + b₁ * x + b₀) :
    ∫ x in Set.Icc (0 : ℝ) 1, f x =
      (a₂ * m ^ 3 / 3 + a₁ * m ^ 2 / 2 + a₀ * m) +
        (b₂ * (1 - m ^ 3) / 3 + b₁ * (1 - m ^ 2) / 2 + b₀ * (1 - m)) := by
  rw [setIntegral_Icc_eq_interval zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 m) (hf.intervalIntegrable m 1)]
  have h1 : ∫ x in (0 : ℝ)..m, f x = a₂ * m ^ 3 / 3 + a₁ * m ^ 2 / 2 + a₀ * m := by
    rw [intervalIntegral.integral_of_le hm.1, setIntegral_congr_fun measurableSet_Ioc hL,
      ← intervalIntegral.integral_of_le hm.1, intervalIntegral_quad]; ring
  have h2 : ∫ x in m..(1 : ℝ), f x =
      b₂ * (1 - m ^ 3) / 3 + b₁ * (1 - m ^ 2) / 2 + b₀ * (1 - m) := by
    rw [intervalIntegral.integral_of_le hm.2, setIntegral_congr_fun measurableSet_Ioc hR,
      ← intervalIntegral.integral_of_le hm.2, intervalIntegral_quad]; ring
  rw [h1, h2]

private lemma setIntegral_Icc_abs_sub_half :
    ∫ x in Set.Icc (0 : ℝ) 1, |x - 1 / 2| = 1 / 4 := by
  rw [setIntegral_Icc_split_quad (by fun_prop) (m := 1 / 2) ⟨by norm_num, by norm_num⟩
    0 (-1) (1 / 2) 0 1 (-1 / 2)
    (fun x hx ↦ by rw [abs_of_nonpos (by linarith [hx.2])]; ring)
    (fun x hx ↦ by rw [abs_of_nonneg (by linarith [hx.1])]; ring)]; norm_num

private lemma setIntegral_Icc_abs_sub_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in Set.Icc (0 : ℝ) 1, |x - y| = x ^ 2 - x + 1 / 2 := by
  rw [setIntegral_Icc_split_quad (by fun_prop) hx 0 (-1) x 0 1 (-x)
    (fun y hy ↦ by rw [abs_of_nonneg (by linarith [hy.2])]; ring)
    (fun y hy ↦ by rw [abs_of_nonpos (by linarith [hy.1])]; ring)]; ring

/-- **Exact expectation of squared centered $L_2$ discrepancy** under the $N$-fold i.i.d. uniform
product measure on $([0, 1]^d)^N$. -/
theorem integral_l2CenteredDiscrepancySq_uniformCube (d N : ℕ) :
    ∫ P, l2CenteredDiscrepancySq P
      ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) =
      (N : ℝ) * ((5 / 4 : ℝ) ^ d - (13 / 12 : ℝ) ^ d) := by
  let f1 : ℝ → ℝ := fun x ↦ 1 + 1 / 2 * |x - 1 / 2| - 1 / 2 * |x - 1 / 2| ^ 2
  let f2 : ℝ → ℝ → ℝ :=
    fun x y ↦ 1 + 1 / 2 * |x - 1 / 2| + 1 / 2 * |y - 1 / 2| - 1 / 2 * |x - y|
  have hf1_c : Continuous f1 := by fun_prop
  have hf2_c : Continuous (Function.uncurry f2) := by
    rw [show Function.uncurry f2 = fun p : ℝ × ℝ ↦
      1 + 1 / 2 * |p.1 - 1 / 2| + 1 / 2 * |p.2 - 1 / 2| - 1 / 2 * |p.1 - p.2| from rfl]
    fun_prop
  rw [integral_closedForm_uniformCube ((N : ℝ) ^ 2 * (13 / 12 : ℝ) ^ d) (2 * (N : ℝ))
    (f₁ := f1) (f₂ := f2) (B := 2) hf1_c hf2_c
    (fun x hx ↦ by
      have h : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp only [f1]; rw [abs_le]; constructor <;> nlinarith [abs_nonneg (x - 1 / 2)])
    (fun x hx y hy ↦ by
      have hx' : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hy' : |y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hxy' : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      dsimp only [f2]; rw [abs_le]
      constructor <;>
        nlinarith [abs_nonneg (x - 1 / 2), abs_nonneg (y - 1 / 2), abs_nonneg (x - y)])
    (fun _ hP ↦ l2CenteredDiscrepancySq_eq_hickernell hP)]
  have h1d_f1 : ∫ x in Set.Icc (0 : ℝ) 1, f1 x = 13 / 12 := by
    rw [setIntegral_Icc_split_quad hf1_c (m := 1 / 2) ⟨by norm_num, by norm_num⟩
      (-1 / 2) 0 (9 / 8) (-1 / 2) 1 (5 / 8)
      (fun x hx ↦ by dsimp only [f1]; rw [abs_of_nonpos (by linarith [hx.2])]; ring)
      (fun x hx ↦ by dsimp only [f1]; rw [abs_of_nonneg (by linarith [hx.1])]; ring)]; norm_num
  have h1d_diag : ∫ x in Set.Icc (0 : ℝ) 1, f2 x x = 5 / 4 := by
    rw [setIntegral_Icc_split_quad (f := fun x ↦ f2 x x) (by dsimp [f2]; fun_prop)
      (m := 1 / 2) ⟨by norm_num, by norm_num⟩ 0 (-1) (3 / 2) 0 1 (1 / 2)
      (fun x hx ↦ by
        dsimp only [f2]; rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.2])]; ring)
      (fun x hx ↦ by
        dsimp only [f2]; rw [sub_self, abs_zero, abs_of_nonneg (by linarith [hx.1])]; ring)]
    norm_num
  have h1d_off : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, f2 x y = 13 / 12 := by
    have hinner : Set.EqOn (fun x : ℝ ↦ ∫ y in Set.Icc (0 : ℝ) 1, f2 x y) f1 (Set.Icc 0 1) :=
      fun x hx ↦ by
        dsimp only [f1]
        have ha1 : IntegrableOn (fun y : ℝ ↦ |y - 1 / 2|) (Set.Icc 0 1) volume :=
          (by fun_prop : Continuous _).integrableOn_Icc
        have ha2 : IntegrableOn (fun y : ℝ ↦ |x - y|) (Set.Icc 0 1) volume :=
          (by fun_prop : Continuous _).integrableOn_Icc
        rw [show (fun y : ℝ ↦ f2 x y) =
            fun y ↦ (1 + 1 / 2 * |x - 1 / 2|) - 1 / 2 * |x - y| + 1 / 2 * |y - 1 / 2| by
              ext y; dsimp [f2]; ring,
          integral_sub_add continuous_const.integrableOn_Icc (ha2.const_mul _) (ha1.const_mul _),
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def,
          Real.volume_Icc, setIntegral_Icc_abs_sub_half, setIntegral_Icc_abs_sub_eq hx, sub_zero,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_mul, sq_abs]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hinner, h1d_f1]
  rw [h1d_f1, h1d_diag, h1d_off]; ring

/-- **Exact expectation of squared standard $L_2$ star discrepancy** under the $N$-fold i.i.d.
uniform product measure on $([0, 1]^d)^N$. -/
theorem integral_l2StarDiscrepancySq_uniformCube (d N : ℕ) :
    ∫ P, l2StarDiscrepancySq P ∂(Measure.pi fun _ : Fin N ↦ uniformCubeMeasure d) =
      (N : ℝ) * ((1 / 2 : ℝ) ^ d - (1 / 3 : ℝ) ^ d) := by
  let g1 : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let g2 : ℝ → ℝ → ℝ := fun x y ↦ 1 - max x y
  rw [integral_closedForm_uniformCube ((N : ℝ) ^ 2 / (3 : ℝ) ^ d) (2 * (N : ℝ) / (2 : ℝ) ^ d)
    (f₁ := g1) (f₂ := g2) (B := 1) (by fun_prop)
    (continuous_const.sub (continuous_fst.max continuous_snd))
    (fun x hx ↦ by
      dsimp only [g1]; rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x])
    (fun x hx y hy ↦ by
      dsimp only [g2]; rw [abs_le]
      constructor <;> linarith [hx.1.trans (le_max_left x y), max_le hx.2 hy.2])
    (fun _ hP ↦ l2StarDiscrepancySq_eq_warnock hP)]
  have h1d_g1 : ∫ x in Set.Icc (0 : ℝ) 1, g1 x = 2 / 3 := by
    rw [show g1 = fun x : ℝ ↦ (-1 : ℝ) * x ^ 2 + 0 * x + 1 by ext x; dsimp [g1]; ring,
      setIntegral_Icc_eq_interval zero_le_one, intervalIntegral_quad]; norm_num
  have h1d_diag : ∫ x in Set.Icc (0 : ℝ) 1, g2 x x = 1 / 2 := by
    rw [show (fun x : ℝ ↦ g2 x x) = fun x ↦ (-1 : ℝ) * x + 1 by ext x; dsimp [g2]; simp; ring,
      setIntegral_Icc_eq_interval zero_le_one, intervalIntegral_lin]; norm_num
  have h1d_off : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, g2 x y = 1 / 3 := by
    rw [setIntegral_congr_fun (g := fun x : ℝ ↦ (-1 / 2 : ℝ) * x ^ 2 + 0 * x + 1 / 2)
        measurableSet_Icc (fun x hx ↦ by
          dsimp only [g2]
          rw [setIntegral_Icc_split_quad (by fun_prop) hx 0 0 (1 - x) 0 (-1) 1
            (fun y hy ↦ by rw [max_eq_left hy.2]; ring)
            (fun y hy ↦ by rw [max_eq_right hy.1.le]; ring)]; ring),
      setIntegral_Icc_eq_interval zero_le_one, intervalIntegral_quad]; norm_num
  rw [h1d_g1, h1d_diag, h1d_off,
    show (N : ℝ) ^ 2 / (3 : ℝ) ^ d = (N : ℝ) ^ 2 * (1 / 3 : ℝ) ^ d by
      rw [one_div, inv_pow, div_eq_mul_inv],
    show 2 * (N : ℝ) / (2 : ℝ) ^ d * (N : ℝ) * (2 / 3 : ℝ) ^ d =
      2 * (N : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ d * (2 / 3 : ℝ) ^ d) by rw [one_div, inv_pow]; ring,
    ← mul_pow, show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num]; ring

end NumberTheory.Discrepancy
