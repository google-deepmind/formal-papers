module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Local and Compact-Set Integrability of `log |f|` for Real-Analytic Functions

This module proves that if `f` is a real-analytic function on an open preconnected domain `U` in
`Fin n → ℝ` or any finite-dimensional real normed space `E` and `f` does not vanish identically
on `U`, then `x ↦ Real.log |f x|` is locally Lebesgue-integrable on `U`, integrable on every
compact subset `K ⊆ U` with respect to any additive Haar measure, and integrable against any
bounded measurable density supported in a compact subset of `U`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Real.integrableOn_log_abs_sub_Icc`: 1D integrability of `t ↦ Real.log |t - a|` on
  `[a - r, a + r]`.
* `AnalyticOnNhd.integrableOn_log_abs_local`: local integrability of `x ↦ Real.log |f x|` near
  any point of `U` in `Fin n → ℝ`.
* `AnalyticOnNhd.integrableOn_log_abs_of_isCompact`: integrability of `x ↦ Real.log |f x|` on
  compact subsets `K ⊆ U` in `Fin n → ℝ`.
* `AnalyticOnNhd.integrableOn_log_abs_euclidean_of_isCompact`: Haar-measure integrability on
  compact subsets `K ⊆ U` of any finite-dimensional real normed space `E`.
* `AnalyticOnNhd.integrable_log_abs_withDensity`: global integrability against a bounded
  measurable density supported on a compact subset `K ⊆ U`.
* `AnalyticOnNhd.ae_exp_log_abs_eq`: `Real.exp (Real.log |f x|) = |f x|` almost everywhere on `U`.
* `AnalyticOnNhd.integrableOn_log_abs_unitBox_finTwo`: positive singular example on `[0, 1]^2`.
* `Real.not_integrableOn_log_abs_expNegInvGlue`: sharpness showing smooth (`C^∞`) functions need
  not satisfy local integrability of `Real.log |f|`.

## References

* Linara Adilova, Henning Petzka, Asja Fischer, Bernhard C. Geiger, *Geometric and Information
  Compression of Representations in Deep Learning*, arXiv:2606.21593 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Polynomial

namespace Real

/-- One-dimensional integrability of `t ↦ Real.log |t - a|` on `[a - r, a + r]`. -/
theorem integrableOn_log_abs_sub_Icc (a r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.log |t - a|) (Set.Icc (a - r) (a + r)) volume := by
  have hbase : IntegrableOn (fun u : ℝ ↦ Real.log |u|) (Set.Icc (-r) r) volume := by
    have hloc := (TauCeti.locallyIntegrable_log_norm (E := ℝ) (μ := volume)).integrableOn_isCompact
      (isCompact_Icc (a := -r) (b := r))
    simpa [Real.norm_eq_abs] using hloc
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (-a)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume (-a)
  have hpre : e ⁻¹' Set.Icc (-r) r = Set.Icc (a - r) (a + r) := by
    ext t
    simp only [mem_preimage, mem_Icc, e, Homeomorph.toMeasurableEquiv_coe,
      Homeomorph.coe_addRight]
    constructor <;> intro h <;> constructor <;> linarith
  have heq : (fun t : ℝ ↦ Real.log |t - a|) = (fun u : ℝ ↦ Real.log |u|) ∘ e := by
    ext t
    simp [e, sub_eq_add_neg]
  rw [heq, ← hpre]
  exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hbase

/-- Sharpness witness: `expNegInvGlue` is smooth (`C^∞`) and does not vanish identically
on `ℝ`, yet `x ↦ Real.log |expNegInvGlue x|` fails to be integrable on `[0, 1]`. -/
theorem not_integrableOn_log_abs_expNegInvGlue :
    ContDiff ℝ ∞ expNegInvGlue ∧ expNegInvGlue 1 ≠ 0 ∧
      ¬ IntegrableOn (fun x : ℝ ↦ Real.log |expNegInvGlue x|) (Set.Icc 0 1) volume := by
  refine ⟨expNegInvGlue.contDiff, (expNegInvGlue.pos_of_pos zero_lt_one).ne', ?_⟩
  intro hint
  have hint_ioc : IntegrableOn (fun x : ℝ ↦ Real.log |expNegInvGlue x|) (Set.Ioc 0 1) volume :=
    hint.mono_set Ioc_subset_Icc_self
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) volume := by
    have hneg : IntegrableOn (fun x : ℝ ↦ -Real.log |expNegInvGlue x|) (Set.Ioc 0 1) volume :=
      hint_ioc.neg
    refine hneg.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    have hxpos : 0 < x := hx.1
    change -Real.log |expNegInvGlue x| = x⁻¹
    rw [Real.log_abs]
    simp [expNegInvGlue, hxpos.not_ge]
  have hii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv
  rcases intervalIntegrable_inv_iff.mp hii with h0 | h1
  · norm_num at h0
  · exact h1 (by simp)

end Real

namespace AnalyticOnNhd

/-- Uniform finite constant bounding the negative part of `log |t - a|` on `ℝ`. -/
private noncomputable def unifLogNegBound : ℝ≥0∞ :=
  ∫⁻ u in Set.Icc (-1 : ℝ) 1, ‖Real.log |u|‖ₑ ∂volume

private theorem unifLogNegBound_lt_top : unifLogNegBound < ⊤ := by
  have hint := Real.integrableOn_log_abs_sub_Icc 0 1
  have hfin : ∫⁻ t in Set.Icc (0 - 1 : ℝ) (0 + 1), ‖Real.log |t - 0|‖ₑ ∂volume < ⊤ :=
    hint.hasFiniteIntegral
  simpa [unifLogNegBound] using hfin

private theorem lintegral_ofReal_max_neg_log_abs_sub_le (s : Set ℝ) (a : ℝ) :
    ∫⁻ t in s, ENNReal.ofReal (max (-Real.log |t - a|) 0) ∂volume ≤ unifLogNegBound := by
  calc
    ∫⁻ t in s, ENNReal.ofReal (max (-Real.log |t - a|) 0) ∂volume
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (max (-Real.log |t - a|) 0) ∂volume :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ u : ℝ, ENNReal.ofReal (max (-Real.log |u|) 0) ∂volume := by
        have hcomp := lintegral_add_right_eq_self
          (μ := volume) (fun u : ℝ ↦ ENNReal.ofReal (max (-Real.log |u|) 0)) (-a)
        simpa [sub_eq_add_neg] using hcomp
    _ = ∫⁻ u in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (max (-Real.log |u|) 0) ∂volume := by
        symm
        refine setLIntegral_eq_of_support_subset fun u hu ↦ ?_
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
          lt_max_iff] at hu
        have hneg : Real.log |u| < 0 := by
          rcases hu with hlt | hlt
          · linarith
          · exact False.elim (lt_irrefl (0 : ℝ) hlt)
        have hu1 : |u| < 1 := by
          by_contra hge
          push Not at hge
          linarith [Real.log_nonneg hge]
        exact abs_lt.mp hu1 |>.imp le_of_lt le_of_lt
    _ ≤ unifLogNegBound := by
        refine setLIntegral_mono_ae' measurableSet_Icc (.of_forall fun u _ ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        exact max_le (neg_le_abs _) (abs_nonneg _)

/-- Multiset-sum interchange for `lintegral` on `ℝ`. -/
private theorem lintegral_multiset_sum_log {s : Set ℝ} (m : Multiset ℂ) :
    ∫⁻ t in s, (m.map fun w ↦ ENNReal.ofReal (max (-Real.log |t - w.re|) 0)).sum ∂volume =
      (m.map fun w ↦ ∫⁻ t in s, ENNReal.ofReal (max (-Real.log |t - w.re|) 0) ∂volume).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons w m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal (max (-Real.log |t - w.re|) 0) := by
      fun_prop
    rw [lintegral_add_left hm1, ih]

private theorem norm_multiset_prod_complex (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons w m ih => simp [ih]

private theorem ofReal_multiset_sum_nonneg {m : Multiset ℝ} (hm : ∀ x ∈ m, 0 ≤ x) :
    ENNReal.ofReal m.sum = (m.map ENNReal.ofReal).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha : 0 ≤ a := hm a (Multiset.mem_cons_self _ _)
    have hm' : ∀ x ∈ m, 0 ≤ x := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.map_cons]
    rw [ENNReal.ofReal_add ha (Multiset.sum_nonneg hm'), ih hm']

private theorem multiset_sum_le_sum {α : Type*} {m : Multiset α} {f g : α → ℝ}
    (h : ∀ x ∈ m, f x ≤ g x) : (m.map f).sum ≤ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private theorem multiset_sum_le_sum_ennreal {α : Type*} {m : Multiset α} {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ m, f x ≤ g x) : (m.map f).sum ≤ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

/-- Uniform bound for the negative part of `log |P(t)|` for any monic polynomial `P` of
degree `d`. -/
private theorem lintegral_max_neg_log_abs_monicOfCoeff_le {d : ℕ} (c : Fin d → ℝ) (s : Set ℝ) :
    ∫⁻ t in s,
        ENNReal.ofReal (max (-Real.log |(TauCeti.Polynomial.monicOfCoeff c).eval t|) 0) ∂volume ≤
      d * unifLogNegBound := by
  let P : ℝ[X] := TauCeti.Polynomial.monicOfCoeff c
  let Q : ℂ[X] := P.map Complex.ofRealHom
  have hQm : Q.Monic := (TauCeti.Polynomial.monic_monicOfCoeff c).map Complex.ofRealHom
  have hQd : Q.natDegree = d := by
    simp [Q, P, TauCeti.Polynomial.map_monicOfCoeff, TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hQs : Q.Splits := IsAlgClosed.splits Q
  have hQcard : Q.roots.card = d := by
    rw [← hQd, hQs.natDegree_eq_card_roots]
  have heval : ∀ t : ℝ, |P.eval t| = (Q.roots.map fun w : ℂ ↦ ‖(t : ℂ) - w‖).prod := by
    intro t
    have hc_eq : ((P.eval t : ℝ) : ℂ) = (Q.roots.map ((t : ℂ) - ·)).prod := by
      have h1 : ((P.eval t : ℝ) : ℂ) = Q.eval (t : ℂ) := by
        calc
          ((P.eval t : ℝ) : ℂ) = Complex.ofRealHom (P.eval t) := rfl
          _ = P.eval₂ Complex.ofRealHom (t : ℂ) := by
            rw [Polynomial.eval_eq_sum_range, map_sum, Polynomial.eval₂_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
          _ = Q.eval (t : ℂ) := (Polynomial.eval_map Complex.ofRealHom (t : ℂ)).symm
      rw [h1, hQs.eval_eq_prod_roots_of_monic hQm]
    have hnorm := congrArg norm hc_eq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_multiset_prod_complex, Multiset.map_map] at hnorm
    simpa [Function.comp_def] using hnorm
  have hae_not_mem : ∀ᵐ t ∂(volume.restrict s), t ∉ (Q.roots.map Complex.re).toFinset := by
    have hnull : (volume : Measure ℝ) ((Q.roots.map Complex.re).toFinset : Set ℝ) = 0 :=
      (Q.roots.map Complex.re).toFinset.finite_toSet.measure_zero volume
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (Q.roots.map Complex.re).toFinset := by
      rw [ae_iff]
      convert hnull using 2
      ext t
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map, Polynomial.mem_roots',
        ne_eq, Polynomial.IsRoot.def, mem_ofPred_eq, not_not]
    exact ae_restrict_of_ae hae
  have hpt :
      (fun t : ℝ ↦ ENNReal.ofReal (max (-Real.log |P.eval t|) 0)) ≤ᵐ[volume.restrict s]
        fun t : ℝ ↦ (Q.roots.map fun w : ℂ ↦ ENNReal.ofReal (max (-Real.log |t -
          w.re|) 0)).sum := by
    filter_upwards [hae_not_mem] with t ht
    have hsum_nonneg : ∀ w ∈ Q.roots, 0 ≤ max (-Real.log |t - w.re|) 0 := fun _ _ ↦ le_max_right _ _
    have hle_real : max (-Real.log |P.eval t|) 0 ≤
        (Q.roots.map fun w : ℂ ↦ max (-Real.log |t - w.re|) 0).sum := by
      refine max_le ?_ (Multiset.sum_nonneg fun x hx ↦ ?_)
      · by_cases hP0 : P.eval t = 0
        · simp only [hP0, abs_zero, Real.log_zero, neg_zero]
          exact Multiset.sum_nonneg fun x hx ↦ by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
            exact le_max_right _ _
        · have hprod0 : (Q.roots.map fun w : ℂ ↦ ‖(t : ℂ) - w‖).prod ≠ 0 := by
            rw [← heval t]
            exact abs_ne_zero.mpr hP0
          have hw0 : ∀ w ∈ Q.roots, ‖(t : ℂ) - w‖ ≠ 0 := fun w hw hnorm0 ↦
            hprod0 (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w, hw, hnorm0⟩))
          have hlog_prod : Real.log |P.eval t| =
              (Q.roots.map fun w : ℂ ↦ Real.log ‖(t : ℂ) - w‖).sum := by
            rw [heval t, Real.log_multiset_prod, Multiset.map_map]
            · rfl
            · intro x hx
              obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
              exact hw0 w hw
          rw [hlog_prod, ← Multiset.sum_map_neg]
          refine multiset_sum_le_sum fun w hw ↦ ?_
          have hre_ne : t - w.re ≠ 0 := by
            intro h0
            apply ht
            exact Multiset.mem_toFinset.mpr
              (Multiset.mem_map.mpr ⟨w, hw, (sub_eq_zero.mp h0).symm⟩)
          have hlog_le : Real.log |t - w.re| ≤ Real.log ‖(t : ℂ) - w‖ :=
            Real.log_le_log (abs_pos.mpr hre_ne) (by
              simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((t : ℂ) - w))
          exact le_trans (neg_le_neg hlog_le) (le_max_left _ _)
      · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
        exact hsum_nonneg w hw
    calc
      ENNReal.ofReal (max (-Real.log |P.eval t|) 0)
        ≤ ENNReal.ofReal (Q.roots.map fun w : ℂ ↦ max (-Real.log |t - w.re|) 0).sum :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = (Q.roots.map fun w : ℂ ↦ ENNReal.ofReal (max (-Real.log |t - w.re|) 0)).sum := by
          rw [ofReal_multiset_sum_nonneg]
          · simp only [Multiset.map_map, Function.comp_def]
          · intro x hx
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
            exact le_max_right _ _
  calc
    ∫⁻ t in s, ENNReal.ofReal (max (-Real.log |P.eval t|) 0) ∂volume
      ≤ ∫⁻ t in s,
          (Q.roots.map fun w : ℂ ↦ ENNReal.ofReal (max (-Real.log |t - w.re|) 0)).sum ∂volume :=
        lintegral_mono_ae hpt
    _ = (Q.roots.map fun w : ℂ ↦
          ∫⁻ t in s, ENNReal.ofReal (max (-Real.log |t - w.re|) 0) ∂volume).sum :=
        lintegral_multiset_sum_log Q.roots
    _ ≤ (Q.roots.map fun _ ↦ unifLogNegBound).sum := by
        refine multiset_sum_le_sum_ennreal fun w _ ↦ lintegral_ofReal_max_neg_log_abs_sub_le s w.re
    _ = d * unifLogNegBound := by
        simp [Multiset.map_const', hQcard]

/-- Transfer `IntegrableOn` along a `ContinuousLinearEquiv` between finite-dimensional real normed
spaces with additive Haar measures. -/
private theorem integrableOn_comp_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [ν.IsAddHaarMeasure]
    (L : E ≃L[ℝ] F) {h : F → ℝ} {B : Set E}
    (hint : IntegrableOn (h ∘ L) B μ) :
    IntegrableOn h (L '' B) ν := by
  let e : E ≃ᵐ F := L.toHomeomorph.toMeasurableEquiv
  have he_map : (μ.map e).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have hν_eq : ν = (Measure.addHaarScalarFactor ν (μ.map e) : ℝ≥0∞) • (μ.map e) :=
    Measure.isAddLeftInvariant_eq_smul ν (μ.map e)
  have hmp : MeasurePreserving e μ (μ.map e) := e.measurable.measurePreserving μ
  have hpre : e ⁻¹' (L '' B) = B := by
    ext x
    simp [e]
  have hint_map : IntegrableOn h (L '' B) (μ.map e) := by
    refine (hmp.integrableOn_comp_preimage (f := h) (s := L '' B) e.measurableEmbedding).mp ?_
    rw [hpre]
    exact hint
  rw [IntegrableOn, hν_eq, Measure.restrict_smul]
  exact hint_map.smul_measure ENNReal.coe_ne_top

/-- Transfer `IntegrableOn` along left translation on a space with additive Haar measure. -/
private theorem integrableOn_comp_add_left
    {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (p : E) {h : E → ℝ} {S : Set E}
    (hint : IntegrableOn (fun y ↦ h (p + y)) S μ) :
    IntegrableOn h ((fun y ↦ p + y) '' S) μ := by
  let e : E ≃ᵐ E := (Homeomorph.addLeft p).toMeasurableEquiv
  have hmp : MeasurePreserving e μ μ := measurePreserving_add_left μ p
  have hpre : e ⁻¹' ((fun y ↦ p + y) '' S) = S := by
    ext y
    simp [e]
  have hint' : IntegrableOn (h ∘ e) (e ⁻¹' ((fun y ↦ p + y) '' S)) μ := by
    rw [hpre]
    exact hint
  exact (hmp.integrableOn_comp_preimage (f := h) (s := (fun y ↦ p + y) '' S)
    e.measurableEmbedding).mp hint'

/-- Construct a `ContinuousLinearEquiv` `((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)` sending
`(0, 1)` to a prescribed nonzero vector `v`. -/
private noncomputable def dirCoordEquiv {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) :
    ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  let i₀ : Fin (m + 1) := Classical.choose (Function.ne_iff.mp hv)
  have hi₀ : v i₀ ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hv)
  let toFun : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun p ↦ p.2 • v + Fin.insertNth i₀ (0 : ℝ) p.1
      map_add' := fun p q ↦ by
        ext i
        refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
        · simp [Fin.insertNth_apply_same]
          ring
        · simp [Fin.insertNth_apply_succAbove]
          ring
      map_smul' := fun c p ↦ by
        ext i
        refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
        · simp [Fin.insertNth_apply_same, mul_assoc]
        · simp [Fin.insertNth_apply_succAbove]
          ring }
  let invFun : (Fin (m + 1) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ) :=
    { toFun := fun y ↦ (Fin.removeNth i₀ (y - (y i₀ / v i₀) • v), y i₀ / v i₀)
      map_add' := fun y z ↦ by
        ext j
        · simp [Fin.removeNth_apply, add_div]
          ring
        · simp [add_div]
      map_smul' := fun c y ↦ by
        ext j
        · simp [Fin.removeNth_apply, mul_div_assoc]
          ring
        · simp [mul_div_assoc] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toFun
      invFun := invFun
      left_inv := fun ⟨x', t⟩ ↦ by
        ext j
        · simp [toFun, invFun, Fin.insertNth_apply_same, hi₀]
        · simp [toFun, invFun, hi₀]
      right_inv := fun y ↦ by
        ext i
        refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
        · simp [toFun, invFun, hi₀]
        · simp [toFun, invFun] }

private theorem dirCoordEquiv_apply_zero_one {m : ℕ} (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) :
    dirCoordEquiv v hv (0, 1) = v := by
  ext i
  simp [dirCoordEquiv]

private theorem integrableOn_log_abs_local_succ {m : ℕ}
    {f : (Fin (m + 1) → ℝ) → ℝ} {U : Set (Fin (m + 1) → ℝ)}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) {p : Fin (m + 1) → ℝ} (hp : p ∈ U) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IntegrableOn (fun x ↦ Real.log |f x|) V volume := by
  by_cases hfp : f p ≠ 0
  · have hcont : ContinuousAt (fun x ↦ Real.log |f x|) p :=
      (hf p hp).continuousAt.abs.log (abs_ne_zero.mpr hfp)
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU p hp
    have hball_nhds : Metric.ball p r₁ ∈ 𝓝 p := Metric.ball_mem_nhds p hr₁
    have hne_nhds : {x | f x ≠ 0} ∈ 𝓝 p := (hf p hp).continuousAt.eventually_ne hfp
    have hbd_nhds : {x | abs (Real.log |f x| - Real.log |f p|) < 1} ∈ 𝓝 p := by
      have hmem := hcont.preimage_mem_nhds (Metric.ball_mem_nhds (Real.log |f p|) zero_lt_one)
      refine Filter.mem_of_superset hmem fun x hx ↦ ?_
      change abs (Real.log |f x| - Real.log |f p|) < 1
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hx
    obtain ⟨r, hr, hsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hball_nhds (Filter.inter_mem hne_nhds hbd_nhds))
    refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun x hx ↦ hr₁U (hsub hx).1, ?_⟩
    have hcontOn : ContinuousOn (fun x ↦ Real.log |f x|) (Metric.ball p r) := fun x hx ↦
      ((hf x (hr₁U (hsub hx).1)).continuousAt.abs.log
        (abs_ne_zero.mpr (hsub hx).2.1)).continuousWithinAt
    have hball_fin : (volume : Measure (Fin (m + 1) → ℝ)) (Metric.ball p r) ≠ ⊤ := by
      rw [Real.volume_pi_ball p hr]
      exact ENNReal.ofReal_ne_top
    have hconst : IntegrableOn (fun _ : Fin (m + 1) → ℝ ↦ abs (Real.log |f p|) + 1)
        (Metric.ball p r) volume := integrableOn_const hball_fin
    refine hconst.mono' (hcontOn.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    have hdiff : abs (Real.log |f x| - Real.log |f p|) < 1 := (hsub hx).2.2
    linarith [abs_sub_abs_le_abs_sub (Real.log |f x|) (Real.log |f p|)]
  · push Not at hfp
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU p hp
    have hne_ball : ∃ q ∈ Metric.ball p r, f q ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hsub_zero : Metric.ball p r ⊆ {x ∈ U | f x = 0} := fun x hx ↦ ⟨hrU hx, hzero x hx⟩
      have hsub_int : Metric.ball p r ⊆ interior {x ∈ U | f x = 0} :=
        interior_maximal hsub_zero Metric.isOpen_ball
      rw [hf.interior_setOf_eq_zero_eq_empty hconn hne, subset_empty_iff] at hsub_int
      exact (Metric.nonempty_ball.mpr hr).ne_empty hsub_int
    obtain ⟨q, hq_ball, hfq⟩ := hne_ball
    let v : Fin (m + 1) → ℝ := q - p
    have hv : v ≠ 0 := by
      intro hv0
      apply hfq
      have hqp : q = p := sub_eq_zero.mp hv0
      simpa [hqp] using hfp
    let L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := dirCoordEquiv v hv
    let g : (Fin m → ℝ) × ℝ → ℝ := fun z ↦ f (p + L z)
    have hL0 : L (0, 0) = 0 := L.map_zero
    have hT_an : AnalyticAt ℝ (fun z : (Fin m → ℝ) × ℝ ↦ p + L z) (0, 0) :=
      analyticAt_const.add (L.toContinuousLinearMap.analyticAt (0, 0))
    have hg_an : AnalyticAt ℝ g (0, 0) :=
      AnalyticAt.comp (g := f) (f := fun z : (Fin m → ℝ) × ℝ ↦ p + L z)
        (hf (p + L (0, 0)) (by simpa [hL0] using hp)) hT_an
    let R : ℝ := r / ‖v‖
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1_lt_R : 1 < R := by
      rw [lt_div_iff₀ hv_norm_pos, one_mul]
      simpa [v, dist_eq_norm] using Metric.mem_ball.mp hq_ball
    let φ : ℝ → ℝ := fun t ↦ g (0, t)
    have hφ_an : AnalyticOnNhd ℝ φ (Metric.ball 0 R) := by
      intro t ht
      have hmemU : p + L (0, t) ∈ U := by
        refine hrU ?_
        have hLt : L (0, t) = t • v := by
          have h0t : (0, t) = t • ((0 : Fin m → ℝ), (1 : ℝ)) := by ext <;> simp
          rw [h0t, L.map_smul, dirCoordEquiv_apply_zero_one]
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hLt, norm_smul, Real.norm_eq_abs]
        have ht_lt : |t| < r / ‖v‖ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
        exact (lt_div_iff₀ hv_norm_pos).mp ht_lt
      have hslice_an : AnalyticAt ℝ (fun s : ℝ ↦ p + L (0, s)) t :=
        analyticAt_const.add
          ((L.toContinuousLinearMap.analyticAt (0, t)).comp (analyticAt_const.prod analyticAt_id))
      exact AnalyticAt.comp (g := f) (f := fun s : ℝ ↦ p + L (0, s))
        (hf (p + L (0, t)) hmemU) hslice_an
    have hφ_ne_top : analyticOrderAt φ 0 ≠ ⊤ := by
      have hφ1 : φ 1 ≠ 0 := by
        dsimp [φ, g]
        rw [dirCoordEquiv_apply_zero_one]
        dsimp [v]
        rwa [add_sub_cancel]
      have h1_ne : analyticOrderAt φ 1 ≠ ⊤ := by
        have hord0 : analyticOrderAt φ 1 = 0 :=
          (hφ_an 1 (by simpa [Real.dist_eq] using h1_lt_R)).analyticOrderAt_eq_zero.mpr hφ1
        simp [hord0]
      exact hφ_an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R).isPreconnected
        (by simpa [Real.dist_eq] using h1_lt_R)
        (Metric.mem_ball_self (zero_lt_one.trans h1_lt_R)) h1_ne
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hφ_ne_top
    obtain ⟨c, u, _, _, hu_an, hu0, hfac⟩ :=
      hg_an.exists_weierstrassPreparation_real (by simpa [φ] using hd.symm)
    have hfac' : ∀ᶠ z in 𝓝 (0, 0),
        g z = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z.1)).eval z.2 * u z := by
      filter_upwards [hfac] with z hz
      simpa using hz
    have hU_nhds : {z : (Fin m → ℝ) × ℝ | p + L z ∈ U} ∈ 𝓝 (0, 0) :=
      hT_an.continuousAt.preimage_mem_nhds (by simpa [hL0] using hU.mem_nhds hp)
    have hu_nhds : {z : (Fin m → ℝ) × ℝ | |u (0, 0)| / 2 ≤ |u z|} ∈ 𝓝 (0, 0) :=
      hu_an.continuousAt.abs.preimage_mem_nhds (Ici_mem_nhds (half_lt_self (abs_pos.mpr hu0)))
    have hg_bd_nhds : {z : (Fin m → ℝ) × ℝ | |g z| ≤ |g (0, 0)| + 1} ∈ 𝓝 (0, 0) :=
      hg_an.continuousAt.abs.preimage_mem_nhds (Iic_mem_nhds (lt_add_one _))
    have hbox_nhds :
        ({z : (Fin m → ℝ) × ℝ | p + L z ∈ U} ∩
          ({z | |u (0, 0)| / 2 ≤ |u z|} ∩
            ({z | |g z| ≤ |g (0, 0)| + 1} ∩
              {z | g z = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z.1)).eval z.2 * u z})))
          ∈ 𝓝 (0, 0) :=
      Filter.inter_mem hU_nhds (Filter.inter_mem hu_nhds (Filter.inter_mem hg_bd_nhds hfac'))
    rw [nhds_prod_eq] at hbox_nhds
    obtain ⟨S₁, hS₁, S₂, hS₂, hS_sub⟩ := Filter.mem_prod_iff.mp hbox_nhds
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hS₁
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hS₂
    let Bx : Set (Fin m → ℝ) := Metric.ball 0 r₀
    let It : Set ℝ := Set.Ioo (-δ) δ
    let B : Set ((Fin m → ℝ) × ℝ) := Bx ×ˢ It
    have hIt_eq : It = Metric.ball (0 : ℝ) δ := by
      ext t
      simp [It, Metric.mem_ball, abs_lt]
    have hB_sub : ∀ z ∈ B,
        p + L z ∈ U ∧ |u (0, 0)| / 2 ≤ |u z| ∧ |g z| ≤ |g (0, 0)| + 1 ∧
        g z = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z.1)).eval z.2 * u z := by
      intro z hz
      have hz1 : z.1 ∈ S₁ := hr₀_sub hz.1
      have hz2 : z.2 ∈ S₂ := hδ_sub (by simpa [← hIt_eq] using hz.2)
      have hmem := hS_sub (mk_mem_prod hz1 hz2)
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩
    have hB_open : IsOpen B := Metric.isOpen_ball.prod isOpen_Ioo
    have hg_contOn : ContinuousOn g B := by
      intro z hz
      have hT_cont : ContinuousAt (fun w : (Fin m → ℝ) × ℝ ↦ p + L w) z :=
        (continuous_const.add L.continuous).continuousAt
      exact (ContinuousAt.comp (g := f) (f := fun w ↦ p + L w)
        (hf (p + L z) (hB_sub z hz).1).continuousAt hT_cont).continuousWithinAt
    have hlog_meas : AEStronglyMeasurable (fun z ↦ Real.log |g z|)
        ((volume.prod volume).restrict B) := by
      have hg_meas : AEMeasurable g ((volume.prod volume).restrict B) :=
        (hg_contOn.aestronglyMeasurable hB_open.measurableSet).aemeasurable
      exact ((Real.measurable_log.comp continuous_abs.measurable).comp_aemeasurable hg_meas)
        |>.aestronglyMeasurable
    let Mg : ℝ := |g (0, 0)| + 1
    let cu : ℝ := |u (0, 0)| / 2
    have hMg_ge_one : 1 ≤ Mg := le_add_of_nonneg_left (abs_nonneg _)
    have hcu_pos : 0 < cu := by positivity
    let Ctop : ℝ≥0∞ := ENNReal.ofReal (Real.log Mg) + ENNReal.ofReal (max (-Real.log cu) 0)
    have hCtop_lt : Ctop < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    have hinner_bd : ∀ x' ∈ Bx,
        ∫⁻ t in It, ‖Real.log |g (x', t)|‖ₑ ∂volume ≤
          volume It * Ctop + d * unifLogNegBound := by
      intro x' hx'
      have hpt : ∀ t ∈ It,
          ‖Real.log |g (x', t)|‖ₑ ≤
            Ctop + ENNReal.ofReal
              (max (-Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0) := by
        intro t ht
        obtain ⟨_, hu_ge, hg_le, hfac_pt⟩ := hB_sub (x', t) ⟨hx', ht⟩
        rw [Real.eNorm_eq_ofReal_abs]
        have habs_le : abs (Real.log |g (x', t)|) ≤
            Real.log Mg + max (-Real.log cu) 0 +
              max (-Real.log
                |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0 := by
          have hpos_part : Real.log |g (x', t)| ≤ Real.log Mg := by
            by_cases h0 : g (x', t) = 0
            · simp [h0, Real.log_nonneg hMg_ge_one]
            · exact Real.log_le_log (abs_pos.mpr h0) hg_le
          have hneg_part : -Real.log |g (x', t)| ≤
              max (-Real.log cu) 0 +
                max (-Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0 := by
            by_cases h0 : g (x', t) = 0
            · simp only [h0, abs_zero, Real.log_zero, neg_zero]
              exact add_nonneg (le_max_right _ _) (le_max_right _ _)
            · have hP0 : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t ≠ 0 := by
                intro hP
                apply h0
                rw [hfac_pt, hP, zero_mul]
              have hu0' : u (x', t) ≠ 0 := by
                intro hu00
                apply h0
                rw [hfac_pt, hu00, mul_zero]
              have hlog_mul : Real.log |g (x', t)| =
                  Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t| +
                    Real.log |u (x', t)| := by
                rw [hfac_pt, abs_mul, Real.log_mul (abs_ne_zero.mpr hP0) (abs_ne_zero.mpr hu0')]
              have hlog_u : -Real.log |u (x', t)| ≤ max (-Real.log cu) 0 :=
                le_trans (neg_le_neg (Real.log_le_log hcu_pos hu_ge)) (le_max_left _ _)
              have hlog_P : -Real.log
                  (abs ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t)) ≤
                  max (-Real.log
                    (abs ((TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t))) 0 :=
                le_max_left _ _
              linarith
          have h0le1 : 0 ≤ Real.log Mg := Real.log_nonneg hMg_ge_one
          have h0le2 : 0 ≤ max (-Real.log cu) 0 := le_max_right _ _
          have h0le3 : 0 ≤ max (-Real.log |(TauCeti.Polynomial.monicOfCoeff
              (fun i ↦ c i x')).eval t|) 0 := le_max_right _ _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          ENNReal.ofReal (abs (Real.log |g (x', t)|))
            ≤ ENNReal.ofReal (Real.log Mg + max (-Real.log cu) 0 +
                max (-Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0) :=
              ENNReal.ofReal_le_ofReal habs_le
          _ = Ctop + ENNReal.ofReal
                (max (-Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0)
                  := by
              rw [ENNReal.ofReal_add (add_nonneg (Real.log_nonneg hMg_ge_one) (le_max_right _ _))
                (le_max_right _ _),
                ENNReal.ofReal_add (Real.log_nonneg hMg_ge_one) (le_max_right _ _)]
      calc
        ∫⁻ t in It, ‖Real.log |g (x', t)|‖ₑ ∂volume
          ≤ ∫⁻ t in It, Ctop + ENNReal.ofReal
              (max (-Real.log |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0)
              ∂volume := setLIntegral_mono_ae' isOpen_Ioo.measurableSet
                (.of_forall fun t ht ↦ hpt t ht)
        _ = (∫⁻ _ in It, Ctop ∂volume) +
              ∫⁻ t in It, ENNReal.ofReal
                (max (-Real.log
                  |(TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x')).eval t|) 0)
                ∂volume := lintegral_add_left measurable_const _
        _ ≤ volume It * Ctop + d * unifLogNegBound := by
            gcongr
            · simp [mul_comm]
            · exact lintegral_max_neg_log_abs_monicOfCoeff_le (fun i ↦ c i x') It
    have hprod_fin : ∫⁻ z in B, ‖Real.log |g z|‖ₑ ∂(volume.prod volume) < ⊤ := by
      have hae_enorm : AEMeasurable (fun z : (Fin m → ℝ) × ℝ ↦ ‖Real.log |g z|‖ₑ)
          ((volume.prod volume).restrict B) :=
        hlog_meas.eNorm
      rw [setLIntegral_prod _ hae_enorm]
      have hC_lt : volume It * Ctop + d * unifLogNegBound < ⊤ := by
        have hIt_lt : volume It < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top
        exact ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top hIt_lt hCtop_lt,
            ENNReal.mul_lt_top (ENNReal.natCast_ne_top d).lt_top unifLogNegBound_lt_top⟩
      have hBx_lt : volume Bx < ⊤ := by
        rw [Real.volume_pi_ball _ hr₀]
        exact ENNReal.ofReal_lt_top
      calc
        ∫⁻ x' in Bx, ∫⁻ t in It, ‖Real.log |g (x', t)|‖ₑ ∂volume ∂volume
          ≤ ∫⁻ _ in Bx, (volume It * Ctop + d * unifLogNegBound) ∂volume :=
            setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet (.of_forall hinner_bd)
        _ = (volume It * Ctop + d * unifLogNegBound) * volume Bx := by simp
        _ < ⊤ := ENNReal.mul_lt_top hC_lt hBx_lt
    have hg_int : IntegrableOn (fun z ↦ Real.log |g z|) B (volume.prod volume) :=
      ⟨hlog_meas, hprod_fin⟩
    have hL_int : IntegrableOn (fun y ↦ Real.log |f (p + y)|) (L '' B) volume :=
      integrableOn_comp_continuousLinearEquiv (μ := volume.prod volume) (ν := volume) L hg_int
    have hV_int : IntegrableOn (fun x ↦ Real.log |f x|) ((fun y ↦ p + y) '' (L '' B)) volume :=
      integrableOn_comp_add_left p hL_int
    let V : Set (Fin (m + 1) → ℝ) := (fun y ↦ p + y) '' (L '' B)
    have hV_open : IsOpen V :=
      (Homeomorph.addLeft p).isOpenMap _ (L.toHomeomorph.isOpenMap _ hB_open)
    have h0B : (0 : (Fin m → ℝ) × ℝ) ∈ B :=
      ⟨Metric.mem_ball_self hr₀, ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
    have hpV : p ∈ V := ⟨0, ⟨(0, 0), h0B, hL0⟩, add_zero p⟩
    have hVU : V ⊆ U := by
      rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact (hB_sub z hz).1
    exact ⟨V, hV_open, hpV, hVU, hV_int⟩

/-- **Local logarithmic integrability** for a non-identically-zero real-analytic function on an
open preconnected domain in `Fin n → ℝ`. -/
theorem integrableOn_log_abs_local {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) {p : Fin n → ℝ} (hp : p ∈ U) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IntegrableOn (fun x ↦ Real.log |f x|) V volume := by
  cases n with
  | zero =>
    refine ⟨U, hU, hp, Subset.rfl, ?_⟩
    have hvol : (volume : Measure (Fin 0 → ℝ)) U < ⊤ :=
      (measure_mono (subset_univ U)).trans_lt (by simp)
    have hconst : (fun x : Fin 0 → ℝ ↦ Real.log |f x|) = fun _ ↦ Real.log |f p| := by
      ext x
      rw [Subsingleton.elim x p]
    rw [hconst]
    exact integrableOn_const hvol.ne
  | succ m =>
    exact integrableOn_log_abs_local_succ hf hU hconn hne hp

/-- **Compact-set logarithmic integrability** on `Fin n → ℝ`: if `f` is real-analytic on an open
preconnected set `U` and does not vanish identically on `U`, then `x ↦ Real.log |f x|` is
Lebesgue-integrable on every compact subset `K ⊆ U`. -/
theorem integrableOn_log_abs_of_isCompact {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {U K : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun x ↦ Real.log |f x|) K volume := by
  choose V hV_open hpV _ hV_int using
    fun p : U ↦ hf.integrableOn_log_abs_local hU hconn hne p.property
  have hcover : K ⊆ ⋃ p : U, V p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hKU hx⟩, hpV ⟨x, hKU hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : U ↦ V p) hV_open hcover
  have hint_union : IntegrableOn (fun x ↦ Real.log |f x|) (⋃ p ∈ t, V p) volume := by
    classical
    clear ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hV_int a).union ih
  exact hint_union.mono_set ht

/-- **Compact-set logarithmic integrability with respect to any additive Haar measure** on a
finite-dimensional real normed space `E`. -/
theorem integrableOn_log_abs_euclidean_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {U K : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun x ↦ Real.log |f x|) K μ := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let g : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := f ∘ e.symm
  have hg : AnalyticOnNhd ℝ g (e '' U) := by
    rintro _ ⟨x, hxU, rfl⟩
    exact (by simpa using hf x hxU : AnalyticAt ℝ f (e.symm (e x))).comp
      (e.symm.toContinuousLinearMap.analyticAt (e x))
  have hU' : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hconn' : IsPreconnected (e '' U) := hconn.image e e.continuous.continuousOn
  have hne' : ∃ y ∈ e '' U, g y ≠ 0 := by
    obtain ⟨x, hxU, hfx⟩ := hne
    exact ⟨e x, mem_image_of_mem e hxU, by simpa [g] using hfx⟩
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hKU' : e '' K ⊆ e '' U := image_mono hKU
  have hint_g : IntegrableOn (fun y ↦ Real.log |g y|) (e '' K) volume :=
    hg.integrableOn_log_abs_of_isCompact hU' hconn' hne' hK' hKU'
  have hint_comp := integrableOn_comp_continuousLinearEquiv
    (μ := (volume : Measure (Fin (Module.finrank ℝ E) → ℝ))) (ν := μ) e.symm
    (by simpa [Function.comp_def, g] using hint_g :
      IntegrableOn ((fun x ↦ Real.log |f x|) ∘ e.symm) (e '' K) volume)
  rwa [e.symm_image_image] at hint_comp

/-- **Weighted logarithmic integrability**: for a bounded measurable density `p` supported on a
compact subset `K ⊆ U`, the product `x ↦ p x * Real.log |f x|` is globally `μ`-integrable. -/
theorem integrable_log_abs_withDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {U K : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U)
    {p : E → ℝ} (hp_meas : AEStronglyMeasurable p (μ.restrict K))
    (hp_bdd : ∃ C : ℝ, ∀ x ∈ K, |p x| ≤ C) (hp_supp : ∀ x ∉ K, p x = 0) :
    Integrable (fun x ↦ p x * Real.log |f x|) μ := by
  obtain ⟨C, hC⟩ := hp_bdd
  have hlog_int : IntegrableOn (fun x ↦ Real.log |f x|) K μ :=
    hf.integrableOn_log_abs_euclidean_of_isCompact hU hconn hne hK hKU
  have hprod_on : IntegrableOn (fun x ↦ p x * Real.log |f x|) K μ := by
    have hsm : IntegrableOn (fun x ↦ (max C 0) * ‖Real.log |f x|‖) K μ :=
      hlog_int.norm.const_mul (max C 0)
    have hmeas : AEStronglyMeasurable (fun x ↦ p x * Real.log |f x|) (μ.restrict K) :=
      hp_meas.mul hlog_int.aestronglyMeasurable
    refine hsm.mono' hmeas (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul ((hC x hx).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  refine (integrableOn_iff_integrable_of_support_subset (f := fun x ↦ p x * Real.log |f x|)
    (s := K) (μ := μ) fun x hx ↦ ?_).mp hprod_on
  by_contra hxK
  simp only [Function.mem_support, ne_eq, hp_supp x hxK, zero_mul, not_true_eq_false] at hx

/-- Almost everywhere on `U`, `Real.exp (Real.log |f x|) = |f x|` when `f` does not vanish
identically on the preconnected set `U`. -/
theorem ae_exp_log_abs_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {U : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    ∀ᵐ x ∂(μ.restrict U), Real.exp (Real.log |f x|) = |f x| := by
  obtain ⟨x₀, hx₀U, hfx₀⟩ := hne
  let V : Set E := connectedComponentIn {y | AnalyticAt ℝ f y} x₀
  have hV_open : IsOpen V := (isOpen_analyticAt ℝ f).connectedComponentIn
  have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
  have hUV : U ⊆ V := hconn.subset_connectedComponentIn hx₀U hf
  have hfV : AnalyticOnNhd ℝ f V := connectedComponentIn_subset _ _
  have hneV : ∃ x ∈ V, f x ≠ 0 := ⟨x₀, hUV hx₀U, hfx₀⟩
  have hzeroV : μ {x ∈ V | f x = 0} = 0 := hfV.measure_setOf_eq_zero hV_conn hneV
  have haeV : ∀ᵐ x ∂μ, x ∉ {x ∈ V | f x = 0} := by
    rw [ae_iff]
    simpa [not_not] using hzeroV
  have hrestrictV : ∀ᵐ x ∂(μ.restrict V), Real.exp (Real.log |f x|) = |f x| := by
    rw [ae_restrict_iff' hV_open.measurableSet]
    filter_upwards [haeV] with x hx hxV
    have hfx : f x ≠ 0 := fun h0 ↦ hx ⟨hxV, h0⟩
    exact Real.exp_log (abs_pos.mpr hfx)
  exact hrestrictV.filter_mono (ae_mono (μ.restrict_mono_set hUV))

/-- Positive singular witness in `ℝ²`: `(x ↦ Real.log |(x 0) ^ 2 - (x 1) ^ 2|)` is
Lebesgue-integrable on `[0, 1]^2` despite vanishing along the diagonal `x 0 = x 1`. -/
theorem integrableOn_log_abs_unitBox_finTwo :
    IntegrableOn (fun x : Fin 2 → ℝ ↦ Real.log |(x 0) ^ 2 - (x 1) ^ 2|)
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) volume := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt x).pow 2).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt x).pow 2)
  have hne : ∃ x ∈ (Set.univ : Set (Fin 2 → ℝ)), f x ≠ 0 :=
    ⟨![1, 0], mem_univ _, by simp [f]⟩
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hf.integrableOn_log_abs_of_isCompact isOpen_univ isPreconnected_univ hne hK (subset_univ _)

end AnalyticOnNhd
