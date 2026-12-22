/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBetaEndpoints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knizhnik–Zamolodchikov Differential Equations and Configuration Constancy

This module proves that for real exponents $a_k > 2$ and strictly increasing configurations
$z_0 < \dots < z_{n-1}$, the real chamber Beta integrals `Real.arrangementBetaEntry` satisfy the
one-dimensional Knizhnik–Zamolodchikov differential equations with respect to each point
coordinate $z_i$. Combining the endpoint cases from `ArrangementBetaEndpoints` with the interior
case and the Stokes row-sum identity, it shows that both the $(n - 1) \times (n - 1)$ Beta
determinant and `Real.arrangementPairProd` satisfy
$\partial_{z_i} Y = \left(\sum_{k \ne i} \frac{a_i + a_k}{z_i - z_k}\right) Y$, so their quotient
is independent of the strictly increasing configuration $z$.

## Main declarations

* `Real.arrangementBetaEntry_hasDerivAt_update_ne`,
  `Real.arrangementBetaEntry_hasDerivAt_update_self`: coordinatewise Knizhnik–Zamolodchikov
  derivative identities for `Real.arrangementBetaEntry` when $a_k > 2$.
* `Real.det_arrangementBetaEntry_hasDerivAt_update`, `Real.arrangementPairProd_hasDerivAt_update`:
  matching first-order logarithmic derivative equations for the $(n - 1) \times (n - 1)$ Beta
  determinant and `Real.arrangementPairProd`.
* `Real.det_arrangementBetaEntry_div_pairProd_eq_of_update`,
  `Real.det_arrangementBetaEntry_div_pairProd_eq`: independence of the normalized Beta determinant
  from the strictly increasing configuration $z$ for $a_k > 2$.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

namespace Real

/-! ### 1. Local Coordinate Neighborhoods and Interior Beta Differentiation -/

private noncomputable def nbhdLo {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then (z ⟨i.val - 1, by omega⟩ + z i) / 2 else z i - 1

private noncomputable def nbhdHi {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then (z i + z ⟨i.val + 1, by omega⟩) / 2 else z i + 1

private lemma nbhdLo_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    nbhdLo z i < z i := by
  dsimp only [nbhdLo]
  split_ifs with h
  · have hlt : z ⟨i.val - 1, by omega⟩ < z i := hz (by simp [Fin.lt_def]; omega)
    linarith
  · linarith

private lemma lt_nbhdHi {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    z i < nbhdHi z i := by
  dsimp only [nbhdHi]
  split_ifs with h
  · have hlt : z i < z ⟨i.val + 1, by omega⟩ := hz (by simp [Fin.lt_def])
    linarith
  · linarith

private lemma mem_Ioo_nbhd {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (i : Fin n) :
    z i ∈ Set.Ioo (nbhdLo z i) (nbhdHi z i) :=
  ⟨nbhdLo_lt hz i, lt_nbhdHi hz i⟩

private lemma nbhdLo_gt_of_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) {i k : Fin n}
    (hki : k < i) : z k < nbhdLo z i := by
  have h0 : 0 < i.val := by have := Fin.lt_def.mp hki; omega
  have hkle : k ≤ ⟨i.val - 1, by omega⟩ := by
    simp only [Fin.le_def]; have := Fin.lt_def.mp hki; omega
  have hzk : z k ≤ z ⟨i.val - 1, by omega⟩ := hz.monotone hkle
  have hlt : z ⟨i.val - 1, by omega⟩ < z i := hz (by simp [Fin.lt_def]; omega)
  dsimp only [nbhdLo]
  split_ifs
  linarith

private lemma nbhdHi_lt_of_lt {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) {i k : Fin n}
    (hik : i < k) : nbhdHi z i < z k := by
  have hn : i.val + 1 < n := by have := Fin.lt_def.mp hik; omega
  have hlek : ⟨i.val + 1, by omega⟩ ≤ k := by
    simp only [Fin.le_def]; have := Fin.lt_def.mp hik; omega
  have hzk : z ⟨i.val + 1, by omega⟩ ≤ z k := hz.monotone hlek
  have hlt : z i < z ⟨i.val + 1, by omega⟩ := hz (by simp [Fin.lt_def])
  dsimp only [nbhdHi]
  split_ifs
  linarith

private lemma strictMono_update_nbhd {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (i : Fin n) {x : ℝ} (hx : x ∈ Set.Icc (nbhdLo z i) (nbhdHi z i)) :
    StrictMono (Function.update z i x) := by
  intro a b hab
  by_cases ha : a = i
  · subst ha
    rw [Function.update_self, Function.update_of_ne hab.ne']
    exact lt_of_le_of_lt hx.2 (nbhdHi_lt_of_lt hz hab)
  · by_cases hb : b = i
    · subst hb
      rw [Function.update_of_ne ha, Function.update_self]
      exact lt_of_lt_of_le (nbhdLo_gt_of_lt hz hab) hx.1
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hz hab

private lemma hasDerivAt_intervalIntegral_of_continuousOn {a b lo hi x₀ : ℝ}
    (hab : a ≤ b) (hx₀ : x₀ ∈ Set.Ioo lo hi) {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc a b))
    (h_diff : ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · t) (F' x t) x) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Set.Icc lo hi ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hslice_F : ∀ x ∈ Set.Ioo lo hi, ContinuousOn (F x) (Set.Icc a b) := fun x hx ↦
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Ioo_subset_Icc_self hx, ht⟩
  have hslice_F' : ContinuousOn (F' x₀) (Set.Icc a b) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have hF_meas : ∀ᶠ x in nhds x₀,
      AEStronglyMeasurable (F x) (volume.restrict (uIoc a b)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    exact ((hslice_F x hx).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl)
  have hF_int : IntervalIntegrable (F x₀) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hslice_F x₀ hx₀).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (uIoc a b)) :=
    (hslice_F'.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) le_rfl)
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ x ∈ Set.Ioo lo hi, ‖F' x t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact hM (x, t) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self ht⟩
  have h_diff_ae : ∀ᵐ t ∂volume,
      t ∈ uIoc a b → ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [uIoc_of_le hab] at ht
    exact h_diff t (Ioc_subset_Icc_self ht) x hx
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hx₀) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff_ae).2

private lemma continuous_abs_rpow_gt {a : ℝ} (ha : 1 < a) : Continuous (fun u : ℝ ↦ |u| ^ a) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (arrangement_hasDerivAt_abs_rpow ha u).differentiableAt.continuousAt

private lemma continuous_abs_rpow_div_gt {a : ℝ} (ha : 2 < a) :
    Continuous (fun u : ℝ ↦ |u| ^ a / u) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (arrangement_hasDerivAt_abs_rpow_div ha u).differentiableAt.continuousAt

private noncomputable def masterDivWithout {n : ℕ} (z a : Fin n → ℝ) (i l : Fin n)
    (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, if k = l then |t - z k| ^ a k / (t - z k) else |t - z k| ^ a k

private lemma continuous_masterDivWithout {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 2 < a k) (i l : Fin n) : Continuous (masterDivWithout z a i l) := by
  refine continuous_finsetProd _ fun k _ ↦ ?_
  split_ifs
  · exact (continuous_abs_rpow_div_gt (ha k)).comp (continuous_id.sub continuous_const)
  · exact (continuous_abs_rpow_gt (by linarith [ha k])).comp
      (continuous_id.sub continuous_const)

private lemma mul_masterDivWithout_eq {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) {i l : Fin n} (hil : i ≠ l) (x t : ℝ) :
    |t - x| ^ a i * masterDivWithout z a i l t =
      arrangementMasterFn (Function.update z i x) a t / (t - z l) := by
  have hl_mem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
  rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self, masterDivWithout, ← Finset.mul_prod_erase _ _ hl_mem,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hl_mem, ite_eq_left rfl,
    Function.update_of_ne hil.symm]
  have hrem :
      (∏ k ∈ (Finset.univ.erase i).erase l,
        if k = l then |t - z k| ^ a k / (t - z k) else |t - z k| ^ a k) =
        ∏ k ∈ (Finset.univ.erase i).erase l, |t - Function.update z i x k| ^ a k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [ite_eq_right hk.1, Function.update_of_ne hk.2.1]
  rw [hrem]
  by_cases htl : t - z l = 0
  · simp [htl, Real.zero_rpow (ha l).ne']
  · field_simp [htl]

private lemma arrangementBetaEntry_hasDerivAt_interior {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) {i l : Fin n} (hil : i ≠ l)
    (j : Fin (n - 1)) (hi₀ : i.val ≠ j.val) (hi₁ : i.val ≠ j.val + 1) :
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j l)
      ((a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
        (z i - z l)) (z i) := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hj₀₁ : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  let lo : ℝ := nbhdLo z i
  let hi : ℝ := nbhdHi z i
  have hzi : z i ∈ Set.Ioo lo hi := mem_Ioo_nbhd hz i
  have hneq_it : ∀ x ∈ Set.Icc lo hi, ∀ t ∈ Set.Icc (z j₀) (z j₁), t - x ≠ 0 := by
    intro x hx t ht
    have hij₀ : i ≠ j₀ := fun h ↦ hi₀ (congrArg Fin.val h)
    have hij₁ : i ≠ j₁ := fun h ↦ hi₁ (congrArg Fin.val h)
    rcases lt_or_gt_of_ne hij₀ with hlt | hgt
    · have hi_lt : x < t := lt_of_lt_of_le (hx.2.trans_lt (nbhdHi_lt_of_lt hz hlt)) ht.1
      linarith
    · have hj₁i : j₁ < i := Fin.lt_def.mpr <| by
        have : j₀.val < i.val := hgt
        have : i.val ≠ j₁.val := fun h ↦ hij₁ (Fin.ext h)
        dsimp [j₀, j₁] at *; omega
      have ht_lt : t < x := lt_of_le_of_lt ht.2 ((nbhdLo_gt_of_lt hz hj₁i).trans_le hx.1)
      linarith
  have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
  have ha0 : ∀ k, 0 < a k := fun k ↦ by linarith [ha k]
  let F : ℝ → ℝ → ℝ := fun x t ↦ a l * (|t - x| ^ a i * masterDivWithout z a i l t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦
    -(a i * a l) * ((|t - x| ^ a i / (t - x)) * masterDivWithout z a i l t)
  have hF_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc (z j₀) (z j₁)) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (((continuous_abs_rpow_gt (ha1 i)).comp
      (continuous_snd.sub continuous_fst)).mul
      ((continuous_masterDivWithout z ha i l).comp continuous_snd))
  have hF'_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Set.Icc lo hi ×ˢ Set.Icc (z j₀) (z j₁)) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.mul (((continuous_abs_rpow_div_gt (ha i)).comp
      (continuous_snd.sub continuous_fst)).mul
      ((continuous_masterDivWithout z ha i l).comp continuous_snd))
  have hdiff :
      ∀ t ∈ Set.Icc (z j₀) (z j₁), ∀ x ∈ Set.Ioo lo hi, HasDerivAt (F · t) (F' x t) x := by
    intro t _ x _
    have hd_pow : HasDerivAt (fun s : ℝ ↦ |t - s| ^ a i)
        (-a i * (|t - x| ^ a i / (t - x))) x := by
      refine ((arrangement_hasDerivAt_abs_rpow (ha1 i) (t - x)).comp x
        ((hasDerivAt_const x t).sub (hasDerivAt_id x))).congr_deriv ?_
      ring
    refine (hd_pow.mul_const _ |>.const_mul (a l)).congr_deriv ?_
    dsimp only [F']
    ring
  have hd_int := hasDerivAt_intervalIntegral_of_continuousOn hj₀₁.le hzi hF_cont hF'_cont hdiff
  have heq_fn : (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j l) =
      fun x : ℝ ↦ ∫ t in z j₀..z j₁, F x t := by
    funext x
    rw [arrangementBetaEntry_apply, Function.update_of_ne hil.symm,
      Function.update_of_ne (fun h ↦ hi₀ (congrArg Fin.val h).symm),
      Function.update_of_ne (fun h ↦ hi₁ (congrArg Fin.val h).symm),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F]
    rw [mul_masterDivWithout_eq z ha0 hil x t]
  have hderiv_val : (∫ t in z j₀..z j₁, F' (z i) t) =
      (a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
        (z i - z l) := by
    have hz_ne : z i - z l ≠ 0 := sub_ne_zero.mpr (hz.injective.ne hil)
    have hpt : ∀ t ∈ Set.Icc (z j₀) (z j₁), F' (z i) t =
        (a i * (a l * (arrangementMasterFn z a t / (t - z l))) -
          a l * (a i * (arrangementMasterFn z a t / (t - z i)))) / (z i - z l) := by
      intro t ht
      by_cases htl : t = z l
      · have hΦ0 : arrangementMasterFn z a t = 0 := by
          rw [arrangementMasterFn_apply, Finset.prod_eq_zero (Finset.mem_univ l)]
          simp [htl, Real.zero_rpow (ha0 l).ne']
        have hm0 : masterDivWithout z a i l t = 0 := by
          have hl_mem : l ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
          rw [masterDivWithout, Finset.prod_eq_zero hl_mem]
          simp [htl, Real.zero_rpow (ha0 l).ne']
        simp [F', hm0, hΦ0]
      · have htl_ne : t - z l ≠ 0 := sub_ne_zero.mpr htl
        have hti_ne : t - z i ≠ 0 := hneq_it (z i) (Ioo_subset_Icc_self hzi) t ht
        have hm := mul_masterDivWithout_eq z ha0 hil (z i) t
        rw [Function.update_eq_self] at hm
        dsimp only [F']
        calc
          -(a i * a l) * ((|t - z i| ^ a i / (t - z i)) * masterDivWithout z a i l t)
            = -(a i * a l) * ((|t - z i| ^ a i * masterDivWithout z a i l t) / (t - z i)) := by
              ring
          _ = -(a i * a l) * ((arrangementMasterFn z a t / (t - z l)) / (t - z i)) := by
              rw [hm]
          _ = (a i * (a l * (arrangementMasterFn z a t / (t - z l))) -
                a l * (a i * (arrangementMasterFn z a t / (t - z i)))) / (z i - z l) := by
              field_simp [hz_ne, htl_ne, hti_ne]
              ring
    rw [intervalIntegral.integral_congr (uIcc_of_le hj₀₁.le ▸ hpt),
      intervalIntegral.integral_div, intervalIntegral.integral_sub]
    · simp_rw [intervalIntegral.integral_const_mul, arrangementBetaEntry_apply]
      rfl
    · exact ((continuous_const.mul (continuous_const.mul
        (continuous_arrangementMasterFn_div z ha1 l))).intervalIntegrable _ _)
    · exact ((continuous_const.mul (continuous_const.mul
        (continuous_arrangementMasterFn_div z ha1 i))).intervalIntegrable _ _)
  rw [heq_fn, ← hderiv_val]
  exact hd_int

/-! ### 2. Coordinatewise Knizhnik–Zamolodchikov Equations for `arrangementBetaEntry` -/

/-- **Off-diagonal Knizhnik–Zamolodchikov derivative of `Real.arrangementBetaEntry`**:
for strictly increasing $z$ and exponents $a_k > 2$, differentiating $B^{\mathbb{R}}_{j, l}(z)$
with respect to $z_i$ ($i \ne l$) yields
$\frac{a_i B^{\mathbb{R}}_{j, l} - a_l B^{\mathbb{R}}_{j, i}}{z_i - z_l}$. -/
theorem arrangementBetaEntry_hasDerivAt_update_ne {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) {i l : Fin n} (hil : i ≠ l) (j : Fin (n - 1)) :
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j l)
      ((a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
        (z i - z l)) (z i) := by
  by_cases hi₀ : i.val = j.val
  · have hi_eq : i = ⟨j.val, by omega⟩ := Fin.ext hi₀
    have hl₀ : l.val ≠ j.val := fun h ↦ hil (Fin.ext (h.trans hi₀.symm)).symm
    by_cases hl₁ : l.val = j.val + 1
    · have hl_eq : l = ⟨j.val + 1, by omega⟩ := Fin.ext hl₁
      have hres := arrangementBetaEntry_hasDerivAt_left_succ hz ha j
      dsimp only at hres
      rwa [← hi_eq, ← hl_eq] at hres
    · have hres := arrangementBetaEntry_hasDerivAt_left_other hz ha j hl₀ hl₁
      dsimp only at hres
      rwa [← hi_eq] at hres
  · by_cases hi₁ : i.val = j.val + 1
    · have hi_eq : i = ⟨j.val + 1, by omega⟩ := Fin.ext hi₁
      have hl₁ : l.val ≠ j.val + 1 := fun h ↦ hil (Fin.ext (h.trans hi₁.symm)).symm
      by_cases hl₀ : l.val = j.val
      · have hl_eq : l = ⟨j.val, by omega⟩ := Fin.ext hl₀
        have hres := arrangementBetaEntry_hasDerivAt_right_pred hz ha j
        dsimp only at hres
        rwa [← hi_eq, ← hl_eq] at hres
      · have hres := arrangementBetaEntry_hasDerivAt_right_other hz ha j hl₀ hl₁
        dsimp only at hres
        rwa [← hi_eq] at hres
    · exact arrangementBetaEntry_hasDerivAt_interior hz ha hil j hi₀ hi₁

/-- **Diagonal Knizhnik–Zamolodchikov derivative of `Real.arrangementBetaEntry`**:
by differentiating the Stokes row-sum identity $\sum_l B^{\mathbb{R}}_{j, l} = 0$,
$\partial_{z_i} B^{\mathbb{R}}_{j, i} = \sum_{k \ne i}
\frac{a_k B^{\mathbb{R}}_{j, i} - a_i B^{\mathbb{R}}_{j, k}}{z_i - z_k}$. -/
theorem arrangementBetaEntry_hasDerivAt_update_self {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (i : Fin n) (j : Fin (n - 1)) :
    HasDerivAt (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j i)
      (∑ k ∈ Finset.univ.erase i,
        (a k * arrangementBetaEntry z a j i - a i * arrangementBetaEntry z a j k) /
          (z i - z k)) (z i) := by
  have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ -∑ l ∈ Finset.univ.erase i,
        arrangementBetaEntry (Function.update z i x) a j l)
      (-∑ l ∈ Finset.univ.erase i,
        (a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
          (z i - z l)) (z i) := by
    refine (HasDerivAt.fun_sum fun l hl ↦ ?_).neg
    exact arrangementBetaEntry_hasDerivAt_update_ne hz ha (Finset.ne_of_mem_erase hl).symm j
  have heq : Set.EqOn
      (fun x : ℝ ↦ arrangementBetaEntry (Function.update z i x) a j i)
      (fun x : ℝ ↦ -∑ l ∈ Finset.univ.erase i,
        arrangementBetaEntry (Function.update z i x) a j l)
      (Set.Ioo (nbhdLo z i) (nbhdHi z i)) := by
    intro x hx
    have hz_upd : StrictMono (Function.update z i x) :=
      strictMono_update_nbhd hz i (Ioo_subset_Icc_self hx)
    have hrow := sum_arrangementBetaEntry_eq_zero hz_upd ha1 j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
    exact eq_neg_of_add_eq_zero_left hrow
  have hderiv_eq :
      (-∑ l ∈ Finset.univ.erase i,
        (a i * arrangementBetaEntry z a j l - a l * arrangementBetaEntry z a j i) /
          (z i - z l)) =
      ∑ k ∈ Finset.univ.erase i,
        (a k * arrangementBetaEntry z a j i - a i * arrangementBetaEntry z a j k) /
          (z i - z k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [← hderiv_eq]
  exact hsum.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (mem_Ioo_nbhd hz i)) heq)

/-! ### 3. Scalar KZ Equations for Determinant and Pairwise Product, and Configuration Constancy -/

private lemma hasDerivAt_matrix_det {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {A' : Matrix (Fin m) (Fin m) ℝ} {x₀ : ℝ}
    (hA : ∀ j l : Fin m, HasDerivAt (fun x ↦ A x j l) (A' j l) x₀) :
    HasDerivAt (fun x ↦ (A x).det)
      (∑ c : Fin m, ((A x₀).updateCol c (fun j ↦ A' j c)).det) x₀ := by
  have hdet_fn : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, A x (σ j) j := by
    funext x
    rw [Matrix.det_apply']
  rw [hdet_fn]
  have hd : HasDerivAt
      (fun x ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, A x (σ j) j)
      (∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ c : Fin m,
          (A' (σ c) c * ∏ j ∈ Finset.univ.erase c, A x₀ (σ j) j)) x₀ := by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    refine (HasDerivAt.fun_finsetProd fun j _ ↦ hA (σ j) j).const_mul _ |>.congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  refine hd.congr_deriv ?_
  have hrhs :
      (∑ c : Fin m, ((A x₀).updateCol c (fun j ↦ A' j c)).det) =
        ∑ c : Fin m, ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (A' (σ c) c * ∏ j ∈ Finset.univ.erase c, A x₀ (σ j) j) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    simp only [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Scalar Knizhnik–Zamolodchikov equation for the Beta determinant**:
for strictly increasing $z$ and $a_k > 2$, differentiating the $(n - 1) \times (n - 1)$ determinant
$\det(B^{\mathbb{R}}_{j, l})$ with respect to $z_i$ yields
$\left(\sum_{k \ne i} \frac{a_i + a_k}{z_i - z_k}\right) \det(B^{\mathbb{R}}_{j, l})$. -/
theorem det_arrangementBetaEntry_hasDerivAt_update {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (i : Fin n) :
    HasDerivAt
      (fun x : ℝ ↦ (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry (Function.update z i x) a j ⟨l.val, by omega⟩).det)
      ((∑ k ∈ Finset.univ.erase i, (a i + a k) / (z i - z k)) *
        (Matrix.of fun j l : Fin (n - 1) ↦
          arrangementBetaEntry z a j ⟨l.val, by omega⟩).det) (z i) := by
  rcases n with _ | m
  · exact i.elim0
  · let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun x ↦
      Matrix.of fun j l : Fin m ↦ arrangementBetaEntry (Function.update z i x) a j l.castSucc
    let M₀ : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j l : Fin m ↦ arrangementBetaEntry z a j l.castSucc
    have hAx : A (z i) = M₀ := by
      ext j l
      simp [A, M₀, Function.update_eq_self]
    let A' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j c : Fin m ↦
      if c.castSucc = i then
        ∑ k ∈ Finset.univ.erase i,
          (a k * arrangementBetaEntry z a j i - a i * arrangementBetaEntry z a j k) / (z i - z k)
      else
        (a i * arrangementBetaEntry z a j c.castSucc -
          a c.castSucc * arrangementBetaEntry z a j i) / (z i - z c.castSucc)
    have hA : ∀ j c : Fin m, HasDerivAt (fun x ↦ A x j c) (A' j c) (z i) := by
      intro j c
      dsimp only [A, A', Matrix.of_apply]
      split_ifs with hci
      · rw [hci]
        exact arrangementBetaEntry_hasDerivAt_update_self hz ha i j
      · exact arrangementBetaEntry_hasDerivAt_update_ne hz ha (Ne.symm hci) j
    have hd := hasDerivAt_matrix_det hA
    rw [hAx] at hd
    change HasDerivAt (fun x ↦ (A x).det) _ (z i)
    refine hd.congr_deriv ?_
    have ha1 : ∀ k, 1 < a k := fun k ↦ by linarith [ha k]
    have hlast_sum : ∀ j : Fin m,
        arrangementBetaEntry z a j (Fin.last m) = -∑ d : Fin m, M₀ j d := by
      intro j
      have hrow := sum_arrangementBetaEntry_eq_zero hz ha1 j
      rw [Fin.sum_univ_castSucc] at hrow
      dsimp only [M₀, Matrix.of_apply]
      exact eq_neg_of_add_eq_zero_right hrow
    have hcol_ne : ∀ c : Fin m, c.castSucc ≠ i → ∀ i₀ : Fin m, i₀.castSucc = i →
        (M₀.updateCol c (fun j ↦ A' j c)).det = (a i / (z i - z c.castSucc)) * M₀.det := by
      intro c hci i₀ hi₀
      have hic : i₀ ≠ c := fun h ↦ hci (h ▸ hi₀)
      have hcol_eq : (fun j : Fin m ↦ A' j c) =
          (a i / (z i - z c.castSucc)) • (fun j : Fin m ↦ M₀ j c) +
          (-(a c.castSucc / (z i - z c.castSucc))) • (fun j : Fin m ↦ M₀ j i₀) := by
        ext j
        simp only [A', Matrix.of_apply, ite_eq_right hci, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, M₀, hi₀]
        ring
      rw [hcol_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
        Matrix.det_updateCol_smul, Matrix.updateCol_eq_self,
        Matrix.det_updateCol_eq_zero hic, mul_zero, add_zero]
    by_cases hi_last : i = Fin.last m
    · subst hi_last
      have hne_all : ∀ c : Fin m, c.castSucc ≠ Fin.last m := fun c ↦ Fin.castSucc_lt_last c |>.ne
      have hterm : ∀ c : Fin m,
          (M₀.updateCol c (fun j ↦ A' j c)).det =
            ((a (Fin.last m) + a c.castSucc) / (z (Fin.last m) - z c.castSucc)) * M₀.det := by
        intro c
        have hcol_eq : (fun j : Fin m ↦ A' j c) =
            (a (Fin.last m) / (z (Fin.last m) - z c.castSucc)) • (fun j : Fin m ↦ M₀ j c) +
            fun j : Fin m ↦
              ∑ d : Fin m, (a c.castSucc / (z (Fin.last m) - z c.castSucc)) • M₀ j d := by
          ext j
          simp only [A', Matrix.of_apply, ite_eq_right (hne_all c), Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hlast_sum j, M₀]
          rw [← Finset.mul_sum]
          ring
        rw [hcol_eq, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
          Matrix.updateCol_eq_self, Matrix.det_updateCol_sum, smul_eq_mul]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_bij (fun c _ ↦ c.castSucc) (fun c _ ↦
        Finset.mem_erase.mpr ⟨Fin.castSucc_lt_last c |>.ne, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      have hk_ne : k ≠ Fin.last m := Finset.ne_of_mem_erase hk
      exact ⟨⟨k.val, by have := k.isLt; have : k.val ≠ m := fun e ↦ hk_ne (Fin.ext e); omega⟩,
        Finset.mem_univ _, rfl⟩
    · have hi_lt : i.val < m := by
        have := i.isLt
        have : i.val ≠ m := fun h ↦ hi_last (Fin.ext h)
        omega
      let i₀ : Fin m := ⟨i.val, hi_lt⟩
      have hi₀_eq : i₀.castSucc = i := Fin.ext rfl
      have herase_split :
          Finset.univ.erase i =
            insert (Fin.last m) ((Finset.univ.erase i₀).image Fin.castSucc) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hk
          by_cases hkl : k = Fin.last m
          · exact Or.inl hkl
          · right
            have hk_lt : k.val < m := by
              have := k.isLt; have : k.val ≠ m := fun e ↦ hkl (Fin.ext e); omega
            refine ⟨⟨k.val, hk_lt⟩, fun e ↦ hk ?_, Fin.ext rfl⟩
            exact Fin.ext (by simpa [i₀] using congrArg Fin.val e)
        · rintro (rfl | ⟨c, hc, rfl⟩)
          · exact Ne.symm hi_last
          · exact fun e ↦ hc (Fin.ext (by simpa [i₀] using congrArg Fin.val e))
      have hnotmem : Fin.last m ∉ (Finset.univ.erase i₀).image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
          not_and]
        intro c _ h
        exact Fin.castSucc_lt_last c |>.ne h
      have hinj : ∀ c₁ ∈ Finset.univ.erase i₀, ∀ c₂ ∈ Finset.univ.erase i₀,
          Fin.castSucc c₁ = Fin.castSucc c₂ → c₁ = c₂ :=
        fun _ _ _ _ h ↦ Fin.castSucc_injective m h
      let w : Fin m → ℝ := fun c ↦
        if c = i₀ then
          (∑ k ∈ Finset.univ.erase i, a k / (z i - z k)) + a i / (z i - z (Fin.last m))
        else a i / (z i - z (Fin.last m)) - a i / (z i - z c.castSucc)
      have hself_col : (fun j : Fin m ↦ A' j i₀) =
          fun j : Fin m ↦ ∑ c : Fin m, w c • M₀ j c := by
        ext j
        have hsum_w : (∑ c : Fin m, w c • M₀ j c) =
            ((∑ k ∈ Finset.univ.erase i, a k / (z i - z k)) +
              a i / (z i - z (Fin.last m))) * M₀ j i₀ +
              ∑ c ∈ Finset.univ.erase i₀,
                (a i / (z i - z (Fin.last m)) - a i / (z i - z c.castSucc)) * M₀ j c := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [w, ite_true, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
        have hlast_split : a i / (z i - z (Fin.last m)) * arrangementBetaEntry z a j i +
            ∑ c ∈ Finset.univ.erase i₀,
              a i / (z i - z (Fin.last m)) * arrangementBetaEntry z a j c.castSucc =
            -(a i / (z i - z (Fin.last m)) * arrangementBetaEntry z a j (Fin.last m)) := by
          have hs := hlast_sum j
          dsimp only [M₀, Matrix.of_apply] at hs
          rw [hs, ← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            hi₀_eq]
          ring
        have hsplit : ∀ k : Fin (m + 1),
            (a k * arrangementBetaEntry z a j i - a i * arrangementBetaEntry z a j k) /
              (z i - z k) =
            (a k / (z i - z k)) * arrangementBetaEntry z a j i -
              (a i / (z i - z k)) * arrangementBetaEntry z a j k := fun k ↦ by ring
        rw [hsum_w]
        dsimp only [M₀, Matrix.of_apply]
        simp only [A', Matrix.of_apply, hi₀_eq, ↓reduceIte, hsplit, Finset.sum_sub_distrib,
          ← Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, add_mul]
        have hrhs2 : (∑ k ∈ Finset.univ.erase i,
              a i / (z i - z k) * arrangementBetaEntry z a j k) =
            a i / (z i - z (Fin.last m)) * arrangementBetaEntry z a j (Fin.last m) +
              ∑ c ∈ Finset.univ.erase i₀,
                a i / (z i - z c.castSucc) * arrangementBetaEntry z a j c.castSucc := by
          rw [herase_split, Finset.sum_insert hnotmem, Finset.sum_image hinj]
        rw [hrhs2]
        linear_combination -hlast_split
      have hself_det : (M₀.updateCol i₀ (fun j ↦ A' j i₀)).det =
          ((∑ k ∈ Finset.univ.erase i, a k / (z i - z k)) +
            a i / (z i - z (Fin.last m))) * M₀.det := by
        rw [hself_col, Matrix.det_updateCol_sum, smul_eq_mul]
        simp [w]
      have hother_sum : ∑ c ∈ Finset.univ.erase i₀, (M₀.updateCol c (fun j ↦ A' j c)).det =
          (∑ c ∈ Finset.univ.erase i₀, a i / (z i - z c.castSucc)) * M₀.det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hci : c.castSucc ≠ i := fun h ↦
          Finset.ne_of_mem_erase hc (Fin.castSucc_injective m (h.trans hi₀_eq.symm))
        exact hcol_ne c hci i₀ hi₀_eq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hself_det, hother_sum,
        ← add_mul]
      congr 1
      have hsum_ai : a i / (z i - z (Fin.last m)) +
          ∑ c ∈ Finset.univ.erase i₀, a i / (z i - z c.castSucc) =
          ∑ k ∈ Finset.univ.erase i, a i / (z i - z k) := by
        rw [herase_split, Finset.sum_insert hnotmem, Finset.sum_image hinj]
      rw [add_assoc, hsum_ai, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

private lemma hasDerivAt_abs_sub_rpow_of_ne {x₀ c p : ℝ} (hne : x₀ ≠ c) :
    HasDerivAt (fun x : ℝ ↦ |x - c| ^ p) ((p / (x₀ - c)) * |x₀ - c| ^ p) x₀ := by
  have hsub_ne : x₀ - c ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
  · have hev : (fun x : ℝ ↦ |x - c| ^ p) =ᶠ[nhds x₀] fun x : ℝ ↦ (c + -x) ^ p := by
      filter_upwards [eventually_lt_nhds (sub_lt_zero.mp hneg)] with x hx
      rw [abs_of_neg (sub_neg.mpr hx), neg_sub, sub_eq_add_neg]
    have hlin : HasDerivAt (fun x : ℝ ↦ c + -x) (-1) x₀ :=
      ((hasDerivAt_id' x₀).neg.const_add c)
    have hc_pos : 0 < c - x₀ := sub_pos.mpr (sub_lt_zero.mp hneg)
    have hc_pos' : c + -x₀ ≠ 0 := by rw [← sub_eq_add_neg]; exact hc_pos.ne'
    have hd := (hlin.rpow_const (p := p) (Or.inl hc_pos')).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    have hpow : (c - x₀) ^ p = (c - x₀) ^ (p - 1) * (c - x₀) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hc_pos, Real.rpow_one]
    rw [abs_of_neg hneg, neg_sub, ← sub_eq_add_neg, hpow]
    field_simp [hsub_ne]
    ring
  · have hev : (fun x : ℝ ↦ |x - c| ^ p) =ᶠ[nhds x₀] fun x : ℝ ↦ (x - c) ^ p := by
      filter_upwards [eventually_gt_nhds (sub_pos.mp hpos)] with x hx
      rw [abs_of_pos (sub_pos.mpr hx)]
    have hlin : HasDerivAt (fun x : ℝ ↦ x - c) 1 x₀ := (hasDerivAt_id' x₀).sub_const c
    have hd := (hlin.rpow_const (p := p) (Or.inl hpos.ne')).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    have hpow : (x₀ - c) ^ p = (x₀ - c) ^ (p - 1) * (x₀ - c) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [abs_of_pos hpos, hpow]
    field_simp [hsub_ne]

private lemma hasDerivAt_finsetProd_logDeriv {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {d : ι → ℝ} {x₀ : ℝ} (hderiv : ∀ k ∈ s, HasDerivAt (f k) (d k * f k x₀) x₀) :
    HasDerivAt (fun x ↦ ∏ k ∈ s, f k x) ((∑ k ∈ s, d k) * ∏ k ∈ s, f k x₀) x₀ := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using hasDerivAt_const x₀ (1 : ℝ)
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons, Finset.sum_cons]
    have ha_d := hderiv a (Finset.mem_cons_self a s)
    have hs_d := ih fun k hk ↦ hderiv k (Finset.mem_cons_of_mem hk)
    refine (ha_d.mul hs_d).congr_deriv ?_
    ring

/-- **Scalar Knizhnik–Zamolodchikov equation for `Real.arrangementPairProd`**:
for strictly increasing $z$ and arbitrary exponents $a : \mathrm{Fin}\,n \to \mathbb{R}$,
differentiating $\prod_{j \ne l} |z_j - z_l|^{a_l}$ with respect to $z_i$ yields
$\left(\sum_{k \ne i} \frac{a_i + a_k}{z_i - z_k}\right) \Pi(z, a)$. -/
theorem arrangementPairProd_hasDerivAt_update {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (a : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun x : ℝ ↦ arrangementPairProd (Function.update z i x) a)
      ((∑ k ∈ Finset.univ.erase i, (a i + a k) / (z i - z k)) *
        arrangementPairProd z a) (z i) := by
  let c : Fin n → Fin n → ℝ := fun j l ↦
    if j = i then a l / (z i - z l) else if l = i then a i / (z i - z j) else 0
  let f : Fin n → Fin n → ℝ → ℝ := fun j l x ↦
    |Function.update z i x j - Function.update z i x l| ^ a l
  have hf_val : ∀ j l : Fin n, f j l (z i) = |z j - z l| ^ a l := fun j l ↦ by
    simp [f, Function.update_eq_self]
  have hf_deriv : ∀ j : Fin n, ∀ l ∈ Finset.univ.erase j,
      HasDerivAt (f j l) (c j l * f j l (z i)) (z i) := by
    intro j l hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    rw [hf_val]
    by_cases hji : j = i
    · subst hji
      have hli : l ≠ j := hlj
      have hfn : f j l = fun x : ℝ ↦ |x - z l| ^ a l := by
        funext x; dsimp only [f]; rw [Function.update_self, Function.update_of_ne hli]
      rw [hfn]
      simp only [c, ite_true]
      exact hasDerivAt_abs_sub_rpow_of_ne (hz.injective.ne hli.symm)
    · by_cases hli : l = i
      · subst hli
        have hfn : f j l = fun x : ℝ ↦ |x - z j| ^ a l := by
          funext x
          dsimp only [f]
          rw [Function.update_self, Function.update_of_ne hji, abs_sub_comm]
        rw [hfn, abs_sub_comm (z j) (z l)]
        simp only [c, ite_eq_right hji, ite_true]
        exact hasDerivAt_abs_sub_rpow_of_ne (hz.injective.ne (Ne.symm hji))
      · have hfn : f j l = fun _ : ℝ ↦ |z j - z l| ^ a l := by
          funext x; dsimp only [f]; rw [Function.update_of_ne hji, Function.update_of_ne hli]
        rw [hfn]
        simp only [c, ite_eq_right hji, ite_eq_right hli, zero_mul]
        exact hasDerivAt_const (z i) _
  have hrow : ∀ j ∈ Finset.univ,
      HasDerivAt (fun x ↦ ∏ l ∈ Finset.univ.erase j, f j l x)
        ((∑ l ∈ Finset.univ.erase j, c j l) *
          ∏ l ∈ Finset.univ.erase j, f j l (z i)) (z i) :=
    fun j _ ↦ hasDerivAt_finsetProd_logDeriv (Finset.univ.erase j) (hf_deriv j)
  have hprod := hasDerivAt_finsetProd_logDeriv Finset.univ hrow
  have hprod_eq : (fun x : ℝ ↦ arrangementPairProd (Function.update z i x) a) =
      fun x : ℝ ↦ ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, f j l x := by
    funext x
    rw [arrangementPairProd_def]
  have hprod_val : (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, f j l (z i)) =
      arrangementPairProd z a := by
    rw [arrangementPairProd_def]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun l _ ↦ hf_val j l
  have hsum_eq : (∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, c j l) =
      ∑ k ∈ Finset.univ.erase i, (a i + a k) / (z i - z k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hfst : ∑ l ∈ Finset.univ.erase i, c i l =
        ∑ k ∈ Finset.univ.erase i, a k / (z i - z k) :=
      Finset.sum_congr rfl fun l _ ↦ by simp [c]
    have hsnd : ∑ j ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, c j l =
        ∑ k ∈ Finset.univ.erase i, a i / (z i - z k) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hij]
      have hrest : ∑ l ∈ (Finset.univ.erase j).erase i, c j l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp [c, hji, hli]
      rw [hrest, add_zero]
      simp [c, hji]
    rw [hfst, hsnd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hprod_eq, ← hprod_val, ← hsum_eq]
  exact hprod

/-- Moving a single coordinate $z_i$ between two values $x_0$ and $x_1$ that both preserve strict
monotonicity leaves the ratio $\det(B^{\mathbb{R}}) / \Pi(z, a)$ unchanged when $a_k > 2$. -/
theorem det_arrangementBetaEntry_div_pairProd_eq_of_update {n : ℕ} {z : Fin n → ℝ}
    (hz : StrictMono z) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) (i : Fin n) {x₀ x₁ : ℝ}
    (hx₀ : StrictMono (Function.update z i x₀)) (hx₁ : StrictMono (Function.update z i x₁)) :
    (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry (Function.update z i x₀) a j ⟨l.val, by omega⟩).det /
        arrangementPairProd (Function.update z i x₀) a =
      (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry (Function.update z i x₁) a j ⟨l.val, by omega⟩).det /
        arrangementPairProd (Function.update z i x₁) a := by
  let lo : ℝ := if h : 0 < i.val then z ⟨i.val - 1, by omega⟩ else min x₀ x₁ - 1
  let hi : ℝ := if h : i.val + 1 < n then z ⟨i.val + 1, by omega⟩ else max x₀ x₁ + 1
  have hmem_Ioo : ∀ {x : ℝ}, StrictMono (Function.update z i x) →
      min x₀ x₁ - 1 < x → x < max x₀ x₁ + 1 → x ∈ Set.Ioo lo hi := by
    intro x hzx hxmin hxmax
    constructor
    · dsimp only [lo]
      split_ifs with h0
      · have hlt : (⟨i.val - 1, by omega⟩ : Fin n) < i := by simp [Fin.lt_def]; omega
        have hstep := hzx hlt
        rw [Function.update_of_ne hlt.ne, Function.update_self] at hstep
        exact hstep
      · exact hxmin
    · dsimp only [hi]
      split_ifs with hn
      · have hlt : i < (⟨i.val + 1, by omega⟩ : Fin n) := by simp [Fin.lt_def]
        have hstep := hzx hlt
        rw [Function.update_self, Function.update_of_ne hlt.ne'] at hstep
        exact hstep
      · exact hxmax
  have hx₀_mem : x₀ ∈ Set.Ioo lo hi :=
    hmem_Ioo hx₀ (by linarith [min_le_left x₀ x₁]) (by linarith [le_max_left x₀ x₁])
  have hx₁_mem : x₁ ∈ Set.Ioo lo hi :=
    hmem_Ioo hx₁ (by linarith [min_le_right x₀ x₁]) (by linarith [le_max_right x₀ x₁])
  have hupd_mono : ∀ x ∈ Set.Ioo lo hi, StrictMono (Function.update z i x) := by
    intro x hx c d hcd
    by_cases hc : c = i
    · subst hc
      rw [Function.update_self, Function.update_of_ne hcd.ne']
      have hn : c.val + 1 < n := by have := Fin.lt_def.mp hcd; omega
      have hle : (⟨c.val + 1, by omega⟩ : Fin n) ≤ d := by
        simp only [Fin.le_def]; have := Fin.lt_def.mp hcd; omega
      have hhi : hi = z ⟨c.val + 1, by omega⟩ := by
        dsimp [hi]
        split_ifs
        rfl
      exact lt_of_lt_of_le (hx.2.trans_eq hhi) (hz.monotone hle)
    · by_cases hd : d = i
      · subst hd
        rw [Function.update_of_ne hc, Function.update_self]
        have h0 : 0 < d.val := by have := Fin.lt_def.mp hcd; omega
        have hle : c ≤ ⟨d.val - 1, by omega⟩ := by
          simp only [Fin.le_def]; have := Fin.lt_def.mp hcd; omega
        have hlo : lo = z ⟨d.val - 1, by omega⟩ := by
          dsimp [lo]
          split_ifs
          rfl
        exact lt_of_le_of_lt (hz.monotone hle) (hlo ▸ hx.1)
      · rw [Function.update_of_ne hc, Function.update_of_ne hd]
        exact hz hcd
  let num : ℝ → ℝ := fun x ↦ (Matrix.of fun j l : Fin (n - 1) ↦
    arrangementBetaEntry (Function.update z i x) a j ⟨l.val, by omega⟩).det
  let den : ℝ → ℝ := fun x ↦ arrangementPairProd (Function.update z i x) a
  have hq_deriv : ∀ x ∈ Set.Ioo lo hi, HasDerivAt (fun t ↦ num t / den t) 0 x := by
    intro x hx
    have hzx : StrictMono (Function.update z i x) := hupd_mono x hx
    have hnum_raw := det_arrangementBetaEntry_hasDerivAt_update hzx ha i
    have hden_raw := arrangementPairProd_hasDerivAt_update hzx a i
    have hupd_idem : (fun t : ℝ ↦ Function.update (Function.update z i x) i t) =
        Function.update z i := by
      funext t k
      by_cases hk : k = i <;> simp [hk]
    have hnum : HasDerivAt num
        ((∑ k ∈ Finset.univ.erase i, (a i + a k) / (x - Function.update z i x k)) * num x) x := by
      simpa only [hupd_idem, Function.update_self, num] using hnum_raw
    have hden : HasDerivAt den
        ((∑ k ∈ Finset.univ.erase i, (a i + a k) / (x - Function.update z i x k)) * den x) x := by
      simpa only [hupd_idem, Function.update_self, den] using hden_raw
    have hden_ne : den x ≠ 0 := (arrangementPairProd_pos hzx a).ne'
    refine (hnum.div hden hden_ne).congr_deriv ?_
    field_simp [hden_ne]
    ring
  have hdiff : DifferentiableOn ℝ (fun t ↦ num t / den t) (Set.Ioo lo hi) :=
    fun x hx ↦ (hq_deriv x hx).differentiableAt.differentiableWithinAt
  have hderiv0 : Set.EqOn (deriv (fun t ↦ num t / den t)) 0 (Set.Ioo lo hi) :=
    fun x hx ↦ (hq_deriv x hx).deriv
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0 hx₀_mem hx₁_mem

/-- **Configuration constancy of the normalized Beta determinant**: for any two strictly
increasing configurations $z, w : \mathrm{Fin}\,n \to \mathbb{R}$ and real exponents $a_k > 2$,
$\det(B^{\mathbb{R}}(z, a)) / \Pi(z, a) = \det(B^{\mathbb{R}}(w, a)) / \Pi(w, a)$. -/
theorem det_arrangementBetaEntry_div_pairProd_eq {n : ℕ} {z w : Fin n → ℝ}
    (hz : StrictMono z) (hw : StrictMono w) {a : Fin n → ℝ} (ha : ∀ k, 2 < a k) :
    (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry z a j ⟨l.val, by omega⟩).det /
        arrangementPairProd z a =
      (Matrix.of fun j l : Fin (n - 1) ↦
        arrangementBetaEntry w a j ⟨l.val, by omega⟩).det /
        arrangementPairProd w a := by
  rcases n with _ | m
  · have hzw : z = w := Subsingleton.elim z w
    subst hzw
    rfl
  · let M : ℝ := max (z (Fin.last m)) (w (Fin.last m)) + 1
    let u : Fin (m + 1) → ℝ := fun k ↦ M + (k : ℝ)
    have hu : StrictMono u := by
      intro j k hjk
      dsimp only [u]
      linarith [show (j : ℝ) < (k : ℝ) from Nat.cast_lt.mpr (Fin.lt_def.mp hjk)]
    have hzu : ∀ k : Fin (m + 1), z k < u k := fun k ↦ by
      have hk : z k ≤ z (Fin.last m) := hz.monotone (Fin.le_last k)
      have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
      dsimp only [u, M]
      linarith [le_max_left (z (Fin.last m)) (w (Fin.last m))]
    have hwu : ∀ k : Fin (m + 1), w k < u k := fun k ↦ by
      have hk : w k ≤ w (Fin.last m) := hw.monotone (Fin.le_last k)
      have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
      dsimp only [u, M]
      linarith [le_max_right (z (Fin.last m)) (w (Fin.last m))]
    have h_up : ∀ v : Fin (m + 1) → ℝ, StrictMono v → (∀ k, v k < u k) →
        (Matrix.of fun j l : Fin m ↦ arrangementBetaEntry v a j ⟨l.val, by omega⟩).det /
            arrangementPairProd v a =
          (Matrix.of fun j l : Fin m ↦ arrangementBetaEntry u a j ⟨l.val, by omega⟩).det /
            arrangementPairProd u a := by
      intro v hv hvu
      let blend : ℕ → Fin (m + 1) → ℝ := fun r k ↦ if k.val < r then v k else u k
      have hblend_mono : ∀ r : ℕ, StrictMono (blend r) := by
        intro r j k hjk
        dsimp only [blend]
        split_ifs with hj hk₁ hk₂
        · exact hv hjk
        · exact (hv hjk).trans (hvu k)
        · exact False.elim (hj (lt_trans (Fin.lt_def.mp hjk) hk₂))
        · exact hu hjk
      have hconst : ∀ r : ℕ, r ≤ m + 1 →
          (Matrix.of fun j l : Fin m ↦
              arrangementBetaEntry (blend r) a j ⟨l.val, by omega⟩).det /
              arrangementPairProd (blend r) a =
            (Matrix.of fun j l : Fin m ↦ arrangementBetaEntry u a j ⟨l.val, by omega⟩).det /
              arrangementPairProd u a := by
        intro r hr
        induction r with
        | zero =>
          have hb0 : blend 0 = u := by funext k; simp [blend]
          rw [hb0]
        | succ r ih =>
          let i : Fin (m + 1) := ⟨r, hr⟩
          have hr_le : r ≤ m + 1 := Nat.le_of_succ_le hr
          have hupd_v : blend (r + 1) = Function.update (blend r) i (v i) := by
            funext k
            by_cases hki : k = i
            · subst hki; simp [blend, i]
            · rw [Function.update_of_ne hki]
              have hval : k.val ≠ r := fun e ↦ hki (Fin.ext e)
              dsimp only [blend]
              have hlt_iff : k.val < r + 1 ↔ k.val < r := by omega
              simp only [hlt_iff]
          have hupd_u : blend r = Function.update (blend r) i (u i) := by
            funext k
            by_cases hki : k = i
            · subst hki; simp [blend, i]
            · rw [Function.update_of_ne hki]
          have heq_step := det_arrangementBetaEntry_div_pairProd_eq_of_update (hblend_mono r) ha i
            (hupd_v ▸ hblend_mono (r + 1)) (hupd_u ▸ hblend_mono r)
          rw [← hupd_v, ← hupd_u] at heq_step
          exact heq_step.trans (ih hr_le)
      have hfull : blend (m + 1) = v := by
        funext k; simp [blend, k.isLt]
      simpa only [hfull] using hconst (m + 1) le_rfl
    exact (h_up z hz hzu).trans (h_up w hw hwu).symm

end Real
end
