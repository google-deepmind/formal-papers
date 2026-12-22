module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.Defs

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Whole-Space Fubini Currying Equivalence for Bochner `L^r` Spaces

Constructs the isometric currying equivalence
`uncurryWholeSpaceEquiv : L^r(ℝ; L^r(ℝ^N)) ≃ₗᵢ[ℝ] L^r(ℝ^N × ℝ)` (`1 ≤ r < ∞`) and its
`Fin 1 → ℝ` transport `uncurryFinOneEquiv`, together with slice identification, mixed-norm
identification, translation conjugation, and Bochner-integral representation of spatial
convolutions lifted to `L^r(Fin 1 → ℝ; L^r(ℝ^N))`.

## Main declarations

* `PDE.uncurryWholeSpaceEquiv`, `PDE.uncurryFinOneEquiv`
* `PDE.coeFn_uncurryFinOneEquiv_slice`, `PDE.coeFn_uncurryFinOneEquiv_symm_slice`
* `PDE.eLpNorm_uncurryFinOneEquiv_symm`
* `PDE.spatialTranslateCLM`
* `PDE.uncurryFinOneEquiv_symm_translateLp`
* `PDE.compLpL_convolutionLp_eq_integral`

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE Real TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev LpX (N : ℕ) (r : ℝ≥0∞) := Lp ℝ r (volume : Measure (Euc N))

section WholeSpaceCurry

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul

/-- Auxiliary `MemLp` for finite sums of real-valued functions. -/
private lemma memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ S, f i x) p μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `eLpNorm` of a function on `ℝ^N × ℝ` equals its outer `L^r(ℝ)` norm of spatial `L^r(ℝ^N)`
slice norms. -/
private lemma eLpNorm_prod_eq_outer_time {N : ℕ} {p : ℝ≥0∞} {f : Euc N × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure (Euc N × ℝ))) :
    eLpNorm f p (volume : Measure (Euc N × ℝ)) =
      eLpNorm (fun t : ℝ => eLpNorm (fun x : Euc N => f (x, t)) p volume) p volume := by
  rw [Measure.volume_eq_prod] at hf ⊢
  exact (eMixedLpNorm_eq_eLpNorm_prod hf p).symm

/-- If two a.e.-strongly measurable functions on `ℝ^N × ℝ` agree a.e. in space on a.e. time slice,
then they agree a.e. on `ℝ^N × ℝ`. -/
private lemma ae_eq_prod_of_ae_slice {N : ℕ} {f g : Euc N × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure (Euc N × ℝ)))
    (hg : AEStronglyMeasurable g (volume : Measure (Euc N × ℝ)))
    (h : ∀ᵐ t ∂(volume : Measure ℝ),
      (fun x : Euc N => f (x, t)) =ᵐ[volume] fun x : Euc N => g (x, t)) :
    f =ᵐ[volume] g := by
  have hsub_meas : AEStronglyMeasurable (f - g) ((volume : Measure (Euc N)).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hf.sub hg
  have h0 : eLpNorm (f - g) 1 ((volume : Measure (Euc N)).prod volume) = 0 := by
    rw [← eMixedLpNorm_eq_eLpNorm_prod hsub_meas 1, eMixedLpNorm_def]
    refine eLpNorm_eq_zero_of_ae_zero (h.mono fun t ht => ?_)
    exact eLpNorm_eq_zero_of_ae_zero (ht.mono fun x hx => by simp [hx])
  rw [← Measure.volume_eq_prod] at h0
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).1 h0] with z hz
  exact sub_eq_zero.1 hz

/-- Each simple function `s ∈ Lp.simpleFunc (L^r(ℝ^N)) r ℝ` uncurries to an element of
`MemLp · r (ℝ^N × ℝ)`. -/
private lemma memLp_uncurrySimple {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    MemLp (fun z : Euc N × ℝ => (Lp.simpleFunc.toSimpleFunc s z.2 : Euc N → ℝ) z.1) r
      (volume : Measure (Euc N × ℝ)) := by
  set sf := Lp.simpleFunc.toSimpleFunc s
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have heq : (fun z : Euc N × ℝ => (sf z.2 : Euc N → ℝ) z.1) = fun z : Euc N × ℝ =>
      ∑ v ∈ sf.range, (sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) z.2 * (v : Euc N → ℝ) z.1 := by
    funext z
    rw [Finset.sum_eq_single (sf z.2)]
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 rfl), one_mul]
    · intro v _ hv; rw [Set.indicator_of_notMem (by simp [hv.symm]), zero_mul]
    · intro hnot; exact absurd (SimpleFunc.mem_range_self sf z.2) hnot
  rw [heq]
  refine memLp_finset_sum_real sf.range fun v _ => ?_
  by_cases hv : v = 0
  · subst hv
    have hzero : (fun z : Euc N × ℝ =>
        (sf ⁻¹' {0}).indicator (fun _ => (1 : ℝ)) z.2 *
          ((0 : LpX N r) : Euc N → ℝ) z.1) =ᵐ[volume] (0 : Euc N × ℝ → ℝ) := by
      rw [Measure.volume_eq_prod]
      have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Euc N)))
        (ν := (volume : Measure ℝ))).ae (Lp.coeFn_zero ℝ r (volume : Measure (Euc N)))
      filter_upwards [hfst] with z hz
      have hz' : ((0 : LpX N r) : Euc N → ℝ) z.1 = 0 := hz
      rw [hz', mul_zero]; rfl
    exact MemLp.zero.ae_eq hzero.symm
  · have hfin : volume (sf ⁻¹' {v}) < ⊤ := by
      have hmem_s : MemLp sf r (volume : Measure ℝ) :=
        (Lp.memLp s.val).ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
      have hle : ∀ t : ℝ, ‖(sf ⁻¹' {v}).indicator (fun _ => ‖v‖ₑ) t‖ₑ ≤ ‖‖sf t‖ₑ‖ₑ := fun t => by
        simp only [eNorm_eq_self]
        by_cases ht : t ∈ sf ⁻¹' {v}
        · have hsf : sf t = v := Set.mem_singleton_iff.1 (Set.mem_preimage.1 ht)
          rw [Set.indicator_of_mem ht, hsf]
        · rw [Set.indicator_of_notMem ht]; exact zero_le
      have hmeas_ind : AEStronglyMeasurable ((sf ⁻¹' {v}).indicator (fun _ => ‖v‖ₑ))
          (volume : Measure ℝ) :=
        (measurable_const.indicator (sf.measurableSet_fiber v)).aestronglyMeasurable
      have h1 : ‖v‖ₑ * volume (sf ⁻¹' {v}) ^ (1 / r.toReal) ≤ eLpNorm sf r volume := by
        calc ‖v‖ₑ * volume (sf ⁻¹' {v}) ^ (1 / r.toReal)
            = eLpNorm ((sf ⁻¹' {v}).indicator (fun _ => ‖v‖ₑ)) r volume := by
              rw [eLpNorm_indicator_const (sf.measurableSet_fiber v).nullMeasurableSet hr0 hrt,
                eNorm_eq_self]
          _ ≤ eLpNorm (fun t => ‖sf t‖ₑ) r volume := eLpNorm_mono_eNorm hmeas_ind hle
          _ = eLpNorm sf r volume := eLpNorm_eNorm _ sf.aestronglyMeasurable
      have hlt : ‖v‖ₑ * volume (sf ⁻¹' {v}) ^ (1 / r.toReal) < ⊤ :=
        h1.trans_lt hmem_s.eLpNorm_lt_top
      have hv0 : ‖v‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hv
      have hpow_lt : volume (sf ⁻¹' {v}) ^ (1 / r.toReal) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hv0] at hlt
        exact lt_irrefl ⊤ hlt
      have hpos : 0 < 1 / r.toReal := one_div_pos.2 (ENNReal.toReal_pos hr0 hrt)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hpos] at hpow_lt
      exact lt_irrefl ⊤ hpow_lt
    have hind : MemLp ((sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ))) r (volume : Measure ℝ) :=
      memLp_indicator_const r (sf.measurableSet_fiber v).nullMeasurableSet (1 : ℝ) (Or.inr hfin.ne)
    rw [memLp_iff_eLpNorm_of_ne_zero hr0, Measure.volume_eq_prod]
    have hprod := TauCeti.eLpNorm_prod_smul (p := r) (μ := (volume : Measure (Euc N)))
      (ν := (volume : Measure ℝ)) (Lp.aestronglyMeasurable v) hind.aestronglyMeasurable
    have hcomm : (fun z : Euc N × ℝ =>
        (sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) z.2 * (v : Euc N → ℝ) z.1) =
        fun z : Euc N × ℝ => (v : Euc N → ℝ) z.1 •
          (sf ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) z.2 := by
      ext z; simp [mul_comm]
    rw [hcomm, hprod]
    exact ENNReal.mul_lt_top (Lp.memLp v).eLpNorm_lt_top hind.eLpNorm_lt_top

/-- Underlying function of `uncurrySimpleMap`. -/
private def uncurrySimpleFun {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
  (memLp_uncurrySimple hrt s).toLp _

private lemma coeFn_uncurrySimpleFun {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    (uncurrySimpleFun hrt s : Euc N × ℝ → ℝ) =ᵐ[volume]
      fun z => (Lp.simpleFunc.toSimpleFunc s z.2 : Euc N → ℝ) z.1 :=
  (memLp_uncurrySimple hrt s).coeFn_toLp

private lemma uncurrySimpleFun_add {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s₁ s₂ : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    uncurrySimpleFun hrt (s₁ + s₂) = uncurrySimpleFun hrt s₁ + uncurrySimpleFun hrt s₂ := by
  have h1 := coeFn_uncurrySimpleFun hrt (s₁ + s₂)
  have h2 := coeFn_uncurrySimpleFun hrt s₁
  have h3 := coeFn_uncurrySimpleFun hrt s₂
  have h12 : (Lp.simpleFunc.toSimpleFunc (s₁ + s₂) : ℝ → LpX N r) =ᵐ[volume]
      ((s₁.val + s₂.val : Lp (LpX N r) r (volume : Measure ℝ)) : ℝ → LpX N r) :=
    Lp.simpleFunc.toSimpleFunc_eq_toFun (s₁ + s₂)
  have hadd_t : ∀ᵐ t ∂(volume : Measure ℝ),
      (Lp.simpleFunc.toSimpleFunc (s₁ + s₂) t : Euc N → ℝ) =ᵐ[volume]
        fun x => (Lp.simpleFunc.toSimpleFunc s₁ t : Euc N → ℝ) x +
          (Lp.simpleFunc.toSimpleFunc s₂ t : Euc N → ℝ) x := by
    filter_upwards [h12, Lp.simpleFunc.toSimpleFunc_eq_toFun s₁,
      Lp.simpleFunc.toSimpleFunc_eq_toFun s₂, Lp.coeFn_add s₁.val s₂.val] with t ht12 ht1 ht2 hta
    have heq : Lp.simpleFunc.toSimpleFunc (s₁ + s₂) t =
        Lp.simpleFunc.toSimpleFunc s₁ t + Lp.simpleFunc.toSimpleFunc s₂ t := by
      rw [ht12, hta, Pi.add_apply, ht1, ht2]
    rw [heq]
    exact Lp.coeFn_add (Lp.simpleFunc.toSimpleFunc s₁ t) (Lp.simpleFunc.toSimpleFunc s₂ t)
  have hprod_ae := ae_eq_prod_of_ae_slice
    (memLp_uncurrySimple hrt (s₁ + s₂)).aestronglyMeasurable
    ((memLp_uncurrySimple hrt s₁).aestronglyMeasurable.add
      (memLp_uncurrySimple hrt s₂).aestronglyMeasurable) hadd_t
  have hadd_lp := Lp.coeFn_add (uncurrySimpleFun hrt s₁) (uncurrySimpleFun hrt s₂)
  exact Lp.ext (h1.trans (hprod_ae.trans (by
    filter_upwards [h2, h3, hadd_lp] with z hz2 hz3 hza
    change (Lp.simpleFunc.toSimpleFunc s₁ z.2 : Euc N → ℝ) z.1 +
      (Lp.simpleFunc.toSimpleFunc s₂ z.2 : Euc N → ℝ) z.1 = _
    rw [hza, Pi.add_apply, hz2, hz3])))

private lemma uncurrySimpleFun_smul {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (c : ℝ) (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    uncurrySimpleFun hrt (c • s) = c • uncurrySimpleFun hrt s := by
  have h1 := coeFn_uncurrySimpleFun hrt (c • s)
  have h2 := coeFn_uncurrySimpleFun hrt s
  have hcs : (Lp.simpleFunc.toSimpleFunc (c • s) : ℝ → LpX N r) =ᵐ[volume]
      ((c • s.val : Lp (LpX N r) r (volume : Measure ℝ)) : ℝ → LpX N r) :=
    Lp.simpleFunc.toSimpleFunc_eq_toFun (c • s)
  have hsm_t : ∀ᵐ t ∂(volume : Measure ℝ),
      (Lp.simpleFunc.toSimpleFunc (c • s) t : Euc N → ℝ) =ᵐ[volume]
        fun x => c * (Lp.simpleFunc.toSimpleFunc s t : Euc N → ℝ) x := by
    filter_upwards [hcs, Lp.simpleFunc.toSimpleFunc_eq_toFun s,
      Lp.coeFn_smul c s.val] with t ht1 ht2 hts
    have heq : Lp.simpleFunc.toSimpleFunc (c • s) t = c • Lp.simpleFunc.toSimpleFunc s t := by
      rw [ht1, hts, Pi.smul_apply, ht2]
    rw [heq]
    filter_upwards [Lp.coeFn_smul c (Lp.simpleFunc.toSimpleFunc s t)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hprod_ae := ae_eq_prod_of_ae_slice
    (memLp_uncurrySimple hrt (c • s)).aestronglyMeasurable
    ((memLp_uncurrySimple hrt s).aestronglyMeasurable.const_mul c) hsm_t
  have hsm_lp := Lp.coeFn_smul c (uncurrySimpleFun hrt s)
  exact Lp.ext (h1.trans (hprod_ae.trans (by
    filter_upwards [h2, hsm_lp] with z hz2 hzs
    rw [hzs, Pi.smul_apply, smul_eq_mul, hz2])))

/-- Linear uncurrying map on simple functions `Lp.simpleFunc (L^r(ℝ^N)) r ℝ →ₗ L^r(ℝ^N × ℝ)`. -/
private def uncurrySimpleMap (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    Lp.simpleFunc (LpX N r) r (volume : Measure ℝ) →ₗ[ℝ]
      Lp ℝ r (volume : Measure (Euc N × ℝ)) where
  toFun := uncurrySimpleFun hrt
  map_add' := uncurrySimpleFun_add hrt
  map_smul' := uncurrySimpleFun_smul hrt

private lemma norm_uncurrySimpleMap (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    ‖uncurrySimpleMap N r hrt s‖ = ‖s.val‖ := by
  change ‖uncurrySimpleFun hrt s‖ = ‖s.val‖
  rw [uncurrySimpleFun, Lp.norm_toLp, Lp.norm_def]
  congr 1
  rw [eLpNorm_prod_eq_outer_time (memLp_uncurrySimple hrt s).aestronglyMeasurable,
    ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable s.val)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun s] with t ht
  rw [ht, ← Lp.eNorm_def]

/-- Isometric uncurrying CLM `L^r(ℝ; L^r(ℝ^N)) →L[ℝ] L^r(ℝ^N × ℝ)` (`1 ≤ r < ∞`). -/
private def uncurryWholeSpaceL (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    Lp (LpX N r) r (volume : Measure ℝ) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
  (uncurrySimpleMap N r hrt).extendOfNorm
    (Lp.simpleFunc.coeToLp (α := ℝ) (E := LpX N r) (p := r) (μ := volume) (𝕜 := ℝ))

private lemma uncurryWholeSpaceL_simpleFunc (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    uncurryWholeSpaceL N r hrt s.val = uncurrySimpleMap N r hrt s :=
  LinearMap.extendOfNorm_eq (Lp.simpleFunc.denseRange hrt)
    ⟨1, fun s' => by rw [one_mul]; exact (norm_uncurrySimpleMap N r hrt s').le⟩ s

private lemma norm_uncurryWholeSpaceL (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (F : Lp (LpX N r) r (volume : Measure ℝ)) :
    ‖uncurryWholeSpaceL N r hrt F‖ = ‖F‖ := by
  refine (Lp.simpleFunc.denseRange hrt).induction_on F
    (isClosed_eq ((uncurryWholeSpaceL N r hrt).continuous.norm) continuous_norm) fun s => ?_
  exact (congrArg norm (uncurryWholeSpaceL_simpleFunc N r hrt s)).trans
    (norm_uncurrySimpleMap N r hrt s)

/-- Auxiliary slice-error `eLpNorm` identity for a function in `MemLp · r (ℝ^N × ℝ)`. -/
private lemma eLpNorm_toReal_slice_eq {N : ℕ} {r : ℝ≥0∞} {h : Euc N × ℝ → ℝ}
    (hh : MemLp h r (volume : Measure (Euc N × ℝ))) :
    eLpNorm (fun t : ℝ => (eLpNorm (fun x : Euc N => h (x, t)) r volume).toReal) r volume =
      eLpNorm h r volume := by
  have hm_prod : MemLp h r ((volume : Measure (Euc N)).prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hmeas_en : AEStronglyMeasurable (fun t : ℝ => eLpNorm (fun x : Euc N => h (x, t)) r volume)
      (volume : Measure ℝ) := hm_prod.aestronglyMeasurable.eLpNorm_prod_left
  have hmeas_real : AEStronglyMeasurable
      (fun t : ℝ => (eLpNorm (fun x : Euc N => h (x, t)) r volume).toReal) volume :=
    (ENNReal.measurable_toReal.comp_aemeasurable hmeas_en.aemeasurable).aestronglyMeasurable
  have hslice_mem : ∀ᵐ t ∂(volume : Measure ℝ), MemLp (fun x : Euc N => h (x, t)) r volume :=
    (hm_prod.comp_measurePreserving Measure.measurePreserving_swap).ae_memLp_prod_right
  rw [eLpNorm_prod_eq_outer_time hh.aestronglyMeasurable, ← eLpNorm_eNorm _ hmeas_real]
  refine eLpNorm_congr_ae (hslice_mem.mono fun t ht => ?_)
  dsimp only
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]

/-- Pointwise norm equality linking `‖uncurryWholeSpaceL s - uncurryWholeSpaceL F‖` to the
slice-difference `eLpNorm`. -/
private lemma ofReal_norm_sub_uncurrySimple_eq {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (F : Lp (LpX N r) r (volume : Measure ℝ))
    (s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ)) :
    ENNReal.ofReal ‖uncurryWholeSpaceL N r hrt s.val - uncurryWholeSpaceL N r hrt F‖ =
      eLpNorm (fun t : ℝ => (eLpNorm (fun x : Euc N =>
        (Lp.simpleFunc.toSimpleFunc s t : Euc N → ℝ) x -
          (uncurryWholeSpaceL N r hrt F : Euc N × ℝ → ℝ) (x, t)) r volume).toReal)
        r (volume : Measure ℝ) := by
  have heq : uncurryWholeSpaceL N r hrt s.val = uncurrySimpleFun hrt s :=
    uncurryWholeSpaceL_simpleFunc N r hrt s
  rw [heq]
  generalize hu : uncurryWholeSpaceL N r hrt F = u
  have hdiff_mem : MemLp (fun z : Euc N × ℝ =>
      (Lp.simpleFunc.toSimpleFunc s z.2 : Euc N → ℝ) z.1 - (u : Euc N × ℝ → ℝ) z) r volume :=
    (memLp_uncurrySimple hrt s).sub (Lp.memLp u)
  have hs_coe := coeFn_uncurrySimpleFun hrt s
  have hsub_ae := Lp.coeFn_sub (uncurrySimpleFun hrt s) u
  have hdiff_ae : ((uncurrySimpleFun hrt s - u : Lp ℝ r volume) : Euc N × ℝ → ℝ) =ᵐ[volume]
      fun z => (Lp.simpleFunc.toSimpleFunc s z.2 : Euc N → ℝ) z.1 - (u : Euc N × ℝ → ℝ) z := by
    filter_upwards [hsub_ae, hs_coe] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_congr_ae hdiff_ae, ← eLpNorm_toReal_slice_eq hdiff_mem]

/-- Helper: if `s_k → F t` in `L^r(ℝ^N)` and `‖s_k - u_t‖_r → 0`, then `F t = u_t` a.e. -/
private lemma ae_eq_of_tendsto_slice_zero_aux {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u : LpX N r) {g : Euc N → ℝ} {ψ : ℕ → LpX N r}
    (h1 : Tendsto (fun k => ψ k) atTop (𝓝 u))
    (h2 : Tendsto (fun k => (eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume).toReal)
      atTop (𝓝 0))
    (hfin : ∀ k, eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume ≠ ⊤) :
    (u : Euc N → ℝ) =ᵐ[volume] g := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have ht1 : Tendsto (fun k =>
      eLpNorm (fun x : Euc N => (u : Euc N → ℝ) x - (ψ k : Euc N → ℝ) x) r volume)
      atTop (𝓝 0) := by
    have hof : Tendsto (fun k => ENNReal.ofReal ‖ψ k - u‖) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.1 h1)
      rwa [ENNReal.ofReal_zero] at h
    refine hof.congr fun k => ?_
    rw [norm_sub_rev, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub u (ψ k))
  have ht2 : Tendsto (fun k =>
      eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume) atTop (𝓝 0) := by
    have hof : Tendsto (fun k =>
        ENNReal.ofReal (eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      rwa [ENNReal.ofReal_zero] at h
    exact hof.congr fun k => ENNReal.ofReal_toReal (hfin k)
  have hsum : Tendsto (fun k =>
      eLpNorm (fun x : Euc N => (u : Euc N → ℝ) x - (ψ k : Euc N → ℝ) x) r volume +
      eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  have hle : ∀ k, eLpNorm (fun x : Euc N => (u : Euc N → ℝ) x - g x) r volume ≤
      eLpNorm (fun x : Euc N => (u : Euc N → ℝ) x - (ψ k : Euc N → ℝ) x) r volume +
      eLpNorm (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) r volume := fun k => by
    have heq : (fun x : Euc N => (u : Euc N → ℝ) x - g x) =
        (fun x : Euc N => (u : Euc N → ℝ) x - (ψ k : Euc N → ℝ) x) +
        (fun x : Euc N => (ψ k : Euc N → ℝ) x - g x) := by funext x; simp [Pi.add_apply]
    rw [heq]; exact eLpNorm_add_le Fact.out
  have hzero : eLpNorm (fun x : Euc N => (u : Euc N → ℝ) x - g x) r volume = 0 :=
    le_antisymm (ge_of_tendsto' hsum hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff hr0).1 hzero] with x hx
  exact sub_eq_zero.1 hx

/-- Almost every time slice of `uncurryWholeSpaceL F` agrees a.e. in space with `F t`. -/
private lemma coeFn_uncurryWholeSpaceL_slice {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (F : Lp (LpX N r) r (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (F t : Euc N → ℝ) =ᵐ[volume]
        fun x => (uncurryWholeSpaceL N r hrt F : Euc N × ℝ → ℝ) (x, t) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hex : ∀ n : ℕ, ∃ s : Lp.simpleFunc (LpX N r) r (volume : Measure ℝ),
      dist s.val F < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨s, hs⟩ := Metric.mem_closure_range_iff.1 (Lp.simpleFunc.denseRange hrt F)
      (1 / ((n : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos n))
    exact ⟨s, by rwa [dist_comm]⟩
  choose s hs using hex
  have hs_tend : Tendsto (fun n => (s n).val) atTop (𝓝 F) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
    exact ⟨n₀, fun n hn => (hs n).trans_le ((one_div_le_one_div (Nat.cast_add_one_pos n)
      (Nat.cast_add_one_pos n₀)).2 (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hn₀.le)⟩
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hs_tend).exists_seq_tendsto_ae
  have hu_tend : Tendsto (fun k =>
      eLpNorm (fun t : ℝ => (eLpNorm (fun x : Euc N =>
        (Lp.simpleFunc.toSimpleFunc (s (ns₁ k)) t : Euc N → ℝ) x -
          (uncurryWholeSpaceL N r hrt F : Euc N × ℝ → ℝ) (x, t)) r volume).toReal)
      r (volume : Measure ℝ)) atTop (𝓝 0) := by
    have hc := ((uncurryWholeSpaceL N r hrt).continuous.tendsto F).comp
      (hs_tend.comp hns₁_mono.tendsto_atTop)
    have hof : Tendsto (fun k => ENNReal.ofReal
        ‖uncurryWholeSpaceL N r hrt (s (ns₁ k)).val - uncurryWholeSpaceL N r hrt F‖)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.1 hc)
      rwa [ENNReal.ofReal_zero] at h
    exact hof.congr fun k => ofReal_norm_sub_uncurrySimple_eq hrt F (s (ns₁ k))
  generalize huF : uncurryWholeSpaceL N r hrt F = uF at hu_tend ⊢
  have hu_tend' : Tendsto (fun k =>
      eLpNorm ((fun t : ℝ => (eLpNorm (fun x : Euc N =>
        (Lp.simpleFunc.toSimpleFunc (s (ns₁ k)) t : Euc N → ℝ) x -
          (uF : Euc N × ℝ → ℝ) (x, t)) r volume).toReal) - (0 : ℝ → ℝ))
      r (volume : Measure ℝ)) atTop (𝓝 0) :=
    hu_tend.congr fun k => by rw [sub_zero]
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hr0 hu_tend').exists_seq_tendsto_ae
  have hsf_ae : ∀ k, ∀ᵐ t ∂(volume : Measure ℝ),
      Lp.simpleFunc.toSimpleFunc (s (ns₁ (ns₂ k))) t = (s (ns₁ (ns₂ k))).val t :=
    fun k => Lp.simpleFunc.toSimpleFunc_eq_toFun (s (ns₁ (ns₂ k)))
  have hfin_ae : ∀ k, ∀ᵐ t ∂(volume : Measure ℝ),
      eLpNorm (fun x : Euc N =>
        (Lp.simpleFunc.toSimpleFunc (s (ns₁ (ns₂ k))) t : Euc N → ℝ) x -
          (uF : Euc N × ℝ → ℝ) (x, t)) r volume ≠ ⊤ := fun k => by
    have hdm : MemLp (fun z : Euc N × ℝ =>
        (Lp.simpleFunc.toSimpleFunc (s (ns₁ (ns₂ k))) z.2 : Euc N → ℝ) z.1 -
          (uF : Euc N × ℝ → ℝ) z) r
        ((volume : Measure (Euc N)).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (memLp_uncurrySimple hrt (s (ns₁ (ns₂ k)))).sub (Lp.memLp uF)
    exact ((hdm.comp_measurePreserving Measure.measurePreserving_swap).ae_memLp_prod_right).mono
      fun t ht => ht.eLpNorm_ne_top
  filter_upwards [hns₁_ae, hns₂_ae, ae_all_iff.2 hsf_ae, ae_all_iff.2 hfin_ae]
    with t ht1 ht2 hsf hfin
  exact ae_eq_of_tendsto_slice_zero_aux (F t)
    ((ht1.comp hns₂_mono.tendsto_atTop).congr fun k => (hsf k).symm) ht2 hfin

/-- Surjectivity of `uncurryWholeSpaceL`: compactly supported continuous functions lie in its
range, and the range is closed since `uncurryWholeSpaceL` is an isometry. -/
private lemma uncurryWholeSpaceL_bijective (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    Function.Bijective (uncurryWholeSpaceL N r hrt) := by
  have hiso : Isometry (uncurryWholeSpaceL N r hrt) :=
    AddMonoidHomClass.isometry_of_norm (uncurryWholeSpaceL N r hrt)
      (norm_uncurryWholeSpaceL N r hrt)
  refine ⟨hiso.injective, fun f => ?_⟩
  have hclosed : IsClosed (Set.range (uncurryWholeSpaceL N r hrt)) :=
    hiso.isUniformInducing.isComplete_range.isClosed
  suffices hmem : f ∈ Set.range (uncurryWholeSpaceL N r hrt) from hmem
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hgc, hfg, hcont, hgmem⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hrt
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have hG_mem : MemLp (sliceLp (p := r) hcont hgc) r (volume : Measure ℝ) :=
    (continuous_sliceLp hcont hgc).memLp_of_hasCompactSupport (hasCompactSupport_sliceLp hcont hgc)
  set G : Lp (LpX N r) r (volume : Measure ℝ) := hG_mem.toLp _
  have hUG : uncurryWholeSpaceL N r hrt G = hgmem.toLp g := by
    apply Lp.ext
    have hslice : ∀ᵐ t ∂(volume : Measure ℝ),
        (fun x : Euc N => (uncurryWholeSpaceL N r hrt G : Euc N × ℝ → ℝ) (x, t)) =ᵐ[volume]
          fun x : Euc N => g (x, t) := by
      filter_upwards [coeFn_uncurryWholeSpaceL_slice hrt G, hG_mem.coeFn_toLp] with t ht1 ht2
      have h3 := coeFn_sliceLp (p := r) hcont hgc t
      filter_upwards [ht1, h3] with x hx1 hx3
      have hGx : (G t : Euc N → ℝ) x = (sliceLp (p := r) hcont hgc t : Euc N → ℝ) x := by
        rw [ht2]
      rw [← hx1, hGx, hx3]
    exact (ae_eq_prod_of_ae_slice (Lp.aestronglyMeasurable _)
      hgmem.aestronglyMeasurable hslice).trans hgmem.coeFn_toLp.symm
  refine ⟨uncurryWholeSpaceL N r hrt G, ⟨G, rfl⟩, ?_⟩
  rw [hUG, dist_eq_norm, Lp.norm_def]
  have hsub : ((f - hgmem.toLp g : Lp ℝ r volume) : Euc N × ℝ → ℝ) =ᵐ[volume]
      (f : Euc N × ℝ → ℝ) - g := by
    filter_upwards [Lp.coeFn_sub f (hgmem.toLp g), hgmem.coeFn_toLp] with z h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
  rw [eLpNorm_congr_ae hsub]
  exact ENNReal.toReal_lt_of_lt_ofReal (hfg.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)))

/-- Linear isometry equivalence `L^r(ℝ; L^r(ℝ^N)) ≃ₗᵢ[ℝ] L^r(ℝ^N × ℝ)` (`1 ≤ r < ∞`). -/
def uncurryWholeSpaceEquiv (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r (volume : Measure ℝ) ≃ₗᵢ[ℝ]
      Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) where
  toLinearEquiv := LinearEquiv.ofBijective (uncurryWholeSpaceL N r hrt).toLinearMap
    (uncurryWholeSpaceL_bijective N r hrt)
  norm_map' := norm_uncurryWholeSpaceL N r hrt

theorem coeFn_uncurryWholeSpaceEquiv_slice {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (F : Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (F t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        fun x => (uncurryWholeSpaceEquiv N r hrt F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) :=
  coeFn_uncurryWholeSpaceL_slice hrt F

theorem coeFn_uncurryWholeSpaceEquiv_symm_slice {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (f : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      ((uncurryWholeSpaceEquiv N r hrt).symm f t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) := by
  have h := coeFn_uncurryWholeSpaceL_slice hrt ((uncurryWholeSpaceEquiv N r hrt).symm f)
  have heq : uncurryWholeSpaceL N r hrt ((uncurryWholeSpaceEquiv N r hrt).symm f) = f :=
    (uncurryWholeSpaceEquiv N r hrt).apply_symm_apply f
  rwa [heq] at h

/-- Linear isometry equivalence `L^r(Fin 1 → ℝ; X) ≃ₗᵢ[ℝ] L^r(ℝ; X)`. -/
private def lpFinOneEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp X r (volume : Measure (Fin 1 → ℝ)) ≃ₗᵢ[ℝ] Lp X r (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))
    (volume_preserving_funUnique (Fin 1) ℝ)
    (ae_of_all _ fun t => (MeasurableEquiv.funUnique (Fin 1) ℝ).symm_apply_apply t)

/-- Combined isometric equivalence `L^r(Fin 1 → ℝ; L^r(ℝ^N)) ≃ₗᵢ[ℝ] L^r(ℝ^N × ℝ)`. -/
def uncurryFinOneEquiv (N : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hrt : r ≠ ⊤) :
    Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r (volume : Measure (Fin 1 → ℝ))
      ≃ₗᵢ[ℝ] Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) :=
  (lpFinOneEquiv (LpX N r) r).trans (uncurryWholeSpaceEquiv N r hrt)

theorem coeFn_uncurryFinOneEquiv_slice {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (F : Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r
      (volume : Measure (Fin 1 → ℝ))) :
    ∀ᵐ t ∂(volume : Measure (Fin 1 → ℝ)),
      (F t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        fun x => (uncurryFinOneEquiv N r hrt F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t 0) := by
  have h1 := coeFn_uncurryWholeSpaceEquiv_slice hrt (lpFinOneEquiv (LpX N r) r F)
  have h2 : (lpFinOneEquiv (LpX N r) r F : ℝ → LpX N r) =ᵐ[volume]
      fun s => F ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
      ((volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ))
      (volume_preserving_funUnique (Fin 1) ℝ)
      (ae_of_all _ fun t => (MeasurableEquiv.funUnique (Fin 1) ℝ).symm_apply_apply t) F
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  filter_upwards [hmp.quasiMeasurePreserving.ae h1, hmp.quasiMeasurePreserving.ae h2] with t ht1 ht2
  have ht2' : (lpFinOneEquiv (LpX N r) r F : ℝ → LpX N r) (t 0) = F t := by
    have he : (MeasurableEquiv.funUnique (Fin 1) ℝ) t = t 0 := rfl
    have hs : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm (t 0) = t := by
      rw [← he]; exact (MeasurableEquiv.funUnique (Fin 1) ℝ).symm_apply_apply t
    change (lpFinOneEquiv (LpX N r) r F : ℝ → LpX N r) ((MeasurableEquiv.funUnique (Fin 1) ℝ) t) =
      F ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ((MeasurableEquiv.funUnique (Fin 1) ℝ) t))
      at ht2
    rwa [he, hs] at ht2
  rw [← ht2']
  exact ht1

theorem coeFn_uncurryFinOneEquiv_symm_slice {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (f : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))) :
    ∀ᵐ t ∂(volume : Measure (Fin 1 → ℝ)),
      ((uncurryFinOneEquiv N r hrt).symm f t : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
        fun x => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t 0) := by
  have h := coeFn_uncurryFinOneEquiv_slice hrt ((uncurryFinOneEquiv N r hrt).symm f)
  rwa [(uncurryFinOneEquiv N r hrt).apply_symm_apply f] at h

/-- `eLpNorm` of `(uncurryFinOneEquiv).symm f` in `L^m(Fin 1 → ℝ; L^r(ℝ^N))` equals
`eMixedLpNorm f r m volume volume`. -/
@[simp]
theorem eLpNorm_uncurryFinOneEquiv_symm {N : ℕ} {r m : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (f : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ))) :
    eLpNorm ((uncurryFinOneEquiv N r hrt).symm f) m (volume : Measure (Fin 1 → ℝ)) =
      eMixedLpNorm (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) r m volume volume := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  rw [eMixedLpNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  have hcongr : (fun t : Fin 1 → ℝ => ‖((uncurryFinOneEquiv N r hrt).symm f) t‖ₑ) =ᵐ[volume]
      fun t : Fin 1 → ℝ => eLpNorm (fun x : Euc N => (f : Euc N × ℝ → ℝ) (x, t 0)) r volume := by
    filter_upwards [coeFn_uncurryFinOneEquiv_symm_slice hrt f] with t ht
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ht
  rw [eLpNorm_congr_ae hcongr]
  have hf_meas : AEStronglyMeasurable (f : Euc N × ℝ → ℝ)
      ((volume : Measure (Euc N)).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable f
  exact eLpNorm_comp_measurePreserving (hf_meas.eLpNorm_prod_left (p := r)) hmp

/-- Spatial translation as a continuous linear map on `L^r(ℝ^N)`. -/
def spatialTranslateCLM {N : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (h : EuclideanSpace ℝ (Fin N)) :
    Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N))) →L[ℝ]
      Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  ((volume : Measure (Euc N)).translateLp r h).toLinearIsometry.toContinuousLinearMap

private lemma norm_spatialTranslateCLM_le {N : ℕ} (r : ℝ≥0∞) [Fact (1 ≤ r)] (h : Euc N) :
    ‖spatialTranslateCLM r h‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

/-- Translation on `ℝ^N × ℝ` conjugated by `uncurryFinOneEquiv` acts by spatial translation on
slices composed with temporal translation on `Fin 1 → ℝ`. -/
theorem uncurryFinOneEquiv_symm_translateLp {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (q : EuclideanSpace ℝ (Fin N) × ℝ)
    (b : Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r
      (volume : Measure (Fin 1 → ℝ))) :
    (uncurryFinOneEquiv N r hrt).symm
        ((volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)).translateLp r (-q)
          (uncurryFinOneEquiv N r hrt b)) =
      (spatialTranslateCLM r (-q.1)).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => q.2)) b) := by
  let E := uncurryFinOneEquiv N r hrt
  let Lx : LpX N r →L[ℝ] LpX N r := spatialTranslateCLM r (-q.1)
  let trB : Lp (LpX N r) r (volume : Measure (Fin 1 → ℝ)) :=
    (volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => q.2)) b
  let trEb : Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
    (volume : Measure (Euc N × ℝ)).translateLp r (-q) (E b)
  have htr_prod : (trEb : Euc N × ℝ → ℝ) =ᵐ[(volume : Measure (Euc N)).prod volume]
      fun z => (E b : Euc N × ℝ → ℝ) (z.1 - q.1, z.2 - q.2) := by
    have htr := Measure.coeFn_translateLp (mu := (volume : Measure (Euc N × ℝ)))
      (p := r) (-q) (E b)
    have htr' : (trEb : Euc N × ℝ → ℝ) =ᵐ[volume]
        fun z => (E b : Euc N × ℝ → ℝ) (z.1 - q.1, z.2 - q.2) := by
      filter_upwards [htr] with z hz
      rw [hz, Function.comp_apply]
      exact congrArg (E b : Euc N × ℝ → ℝ) (Prod.ext (sub_eq_add_neg z.1 q.1).symm
        (sub_eq_add_neg z.2 q.2).symm)
    exact Measure.volume_eq_prod (Euc N) ℝ ▸ htr'
  have hslice_tr : ∀ᵐ t : Fin 1 → ℝ,
      ((E.symm trEb) t : Euc N → ℝ) =ᵐ[volume]
        fun x => (E b : Euc N × ℝ → ℝ) (x - q.1, t 0 - q.2) := by
    have hswap : ∀ᵐ s : ℝ, ∀ᵐ x : Euc N,
        (trEb : Euc N × ℝ → ℝ) (x, s) = (E b : Euc N × ℝ → ℝ) (x - q.1, s - q.2) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae htr_prod)
    have hmp := volume_preserving_funUnique (Fin 1) ℝ
    filter_upwards [coeFn_uncurryFinOneEquiv_symm_slice hrt trEb,
      hmp.quasiMeasurePreserving.ae hswap] with t ht1 ht2
    exact ht1.trans ht2
  have hmp_t : MeasurePreserving (fun t : Fin 1 → ℝ => t + -(fun _ : Fin 1 => q.2)) volume volume :=
    measurePreserving_add_right volume (-(fun _ : Fin 1 => q.2))
  have htr_b : (trB : (Fin 1 → ℝ) → LpX N r) =ᵐ[volume] fun t => b (t + -(fun _ : Fin 1 => q.2)) :=
    Measure.coeFn_translateLp (mu := (volume : Measure (Fin 1 → ℝ))) (p := r)
      (-(fun _ : Fin 1 => q.2)) b
  have hcomp_b :
      ((Lx.compLpL r (volume : Measure (Fin 1 → ℝ)) trB) : (Fin 1 → ℝ) → LpX N r) =ᵐ[volume]
        fun t => Lx (trB t) := Lx.coeFn_compLpL trB
  apply Lp.ext
  filter_upwards [hslice_tr, hcomp_b, htr_b,
    hmp_t.quasiMeasurePreserving.ae (coeFn_uncurryFinOneEquiv_slice hrt b)] with t ht1 ht2 ht3 ht4
  change (E.symm trEb) t = (Lx.compLpL r (volume : Measure (Fin 1 → ℝ)) trB) t
  rw [ht2, ht3]
  apply Lp.ext
  have hx_tr : (Lx (b (t + -(fun _ : Fin 1 => q.2))) : Euc N → ℝ) =ᵐ[volume]
      fun x => (b (t + -(fun _ : Fin 1 => q.2)) : Euc N → ℝ) (x - q.1) := by
    have h := Measure.coeFn_translateLp (mu := (volume : Measure (Euc N))) (p := r)
      (-q.1) (b (t + -(fun _ : Fin 1 => q.2)))
    filter_upwards [h] with x hx
    change ((volume : Measure (Euc N)).translateLp r (-q.1) (b (t + -(fun _ : Fin 1 => q.2))) :
      Euc N → ℝ) x = _
    rw [hx, Function.comp_apply, sub_eq_add_neg]
  have hmp_x : MeasurePreserving (fun x : Euc N => x - q.1) volume volume :=
    measurePreserving_sub_right volume q.1
  have ht4' : (fun x : Euc N => (b (t + -(fun _ : Fin 1 => q.2)) : Euc N → ℝ) (x - q.1))
      =ᵐ[volume] fun x : Euc N => (E b : Euc N × ℝ → ℝ) (x - q.1, t 0 - q.2) := by
    filter_upwards [hmp_x.quasiMeasurePreserving.ae ht4] with x hx
    simpa [sub_eq_add_neg] using hx
  exact ht1.trans (hx_tr.trans ht4').symm

/-- Continuity of `y' ↦ (spatialTranslateCLM r (-y')).compLpL g` as a map
`ℝ^N → L^r(Fin 1 → ℝ; L^r(ℝ^N))`. -/
private lemma continuous_compLpL_spatialTranslateCLM {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hrt : r ≠ ⊤) (g : Lp (LpX N r) r (volume : Measure (Fin 1 → ℝ))) :
    Continuous (fun y' : Euc N =>
      (spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g) := by
  let trX : Euc N → Lp (LpX N r) r (volume : Measure (Fin 1 → ℝ)) :=
    fun y' => (spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g
  change Continuous trX
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ y' : Euc N, dist y' y₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (trX y') (trX y₀) :=
    fun n => hnot (1 / ((n : ℝ) + 1)) (one_div_pos.2 (Nat.cast_add_one_pos n))
  choose yn hyn_dist hyn_ge using hex
  have hyn_lim : Tendsto yn atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
    exact ⟨n₀, fun n hn => (hyn_dist n).trans_le ((one_div_le_one_div (Nat.cast_add_one_pos n)
      (Nat.cast_add_one_pos n₀)).2 (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hn₀.le)⟩
  have hae_lim : ∀ᵐ t : Fin 1 → ℝ,
      Tendsto (fun n : ℕ => (trX (yn n) : (Fin 1 → ℝ) → LpX N r) t)
        atTop (𝓝 ((trX y₀ : (Fin 1 → ℝ) → LpX N r) t)) := by
    filter_upwards [ae_all_iff.2 fun n => (spatialTranslateCLM r (-(yn n))).coeFn_compLpL g,
      (spatialTranslateCLM r (-y₀)).coeFn_compLpL g] with t htn ht0
    rw [ht0]
    have hcont_t := ((Measure.continuous_translateLp (mu := (volume : Measure (Euc N)))
      (p := r) hrt (g t)).comp continuous_neg).continuousAt.tendsto.comp hyn_lim
    exact hcont_t.congr fun n => (htn n).symm
  have hdom : ∀ n : ℕ, ∀ᵐ t : Fin 1 → ℝ,
      ‖(trX (yn n) : (Fin 1 → ℝ) → LpX N r) t - (trX y₀ : (Fin 1 → ℝ) → LpX N r) t‖ₑ ≤
        (2 : ℝ≥0) * ‖(trX y₀ : (Fin 1 → ℝ) → LpX N r) t‖ₑ := by
    intro n
    filter_upwards [(spatialTranslateCLM r (-(yn n))).coeFn_compLpL g,
      (spatialTranslateCLM r (-y₀)).coeFn_compLpL g] with t h1 h2
    rw [h1, h2]
    calc ‖spatialTranslateCLM r (-(yn n)) (g t) - spatialTranslateCLM r (-y₀) (g t)‖ₑ
        ≤ ‖spatialTranslateCLM r (-(yn n)) (g t)‖ₑ + ‖spatialTranslateCLM r (-y₀) (g t)‖ₑ :=
          eNorm_sub_le
      _ = ‖spatialTranslateCLM r (-y₀) (g t)‖ₑ + ‖spatialTranslateCLM r (-y₀) (g t)‖ₑ := by
          simp only [← ofReal_norm, spatialTranslateCLM, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
      _ = (2 : ℝ≥0) * ‖spatialTranslateCLM r (-y₀) (g t)‖ₑ := by
          rw [← two_mul]; rfl
  have h0 := tendsto_eLpNorm_sub_of_ae_tendsto (q := r) (C := (2 : ℝ≥0)) hrt
    (Eventually.of_forall fun n => Lp.aestronglyMeasurable (trX (yn n))) (Lp.memLp (trX y₀))
    (Eventually.of_forall hdom) hae_lim
  have hlim_dist : Tendsto (fun n : ℕ => dist (trX (yn n)) (trX y₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 h0)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim_dist ε hε
  have hlt := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  exact not_lt.2 (hyn_ge n) hlt

/-- Helper: for any finite-measure `B ⊆ Fin 1 → ℝ`, the set integral of
`(convolutionLp k).compLpL g` agrees with that of
`∫ y', k y' • (spatialTranslateCLM (-y')).compLpL g`. -/
private lemma setIntegral_compLpL_convolutionLp_eq {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    {k : Euc N → ℝ} (hk : Integrable k (volume : Measure (Euc N)))
    (g : Lp (LpX N r) r (volume : Measure (Fin 1 → ℝ)))
    (hint_g : Integrable (fun y' : Euc N => k y' •
      ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g)) volume)
    (B : Set (Fin 1 → ℝ)) (hB : volume B < ⊤) :
    ∫ t in B, ((convolutionLp (F := ℝ) (p := r) hrt k volume).compLpL r
        (volume : Measure (Fin 1 → ℝ)) g) t =
      ∫ t in B, (∫ y' : Euc N, k y' •
        ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g)) t := by
  have hB_fin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
  have hg_B : Integrable (g : (Fin 1 → ℝ) → LpX N r) (volume.restrict B) :=
    ((Lp.memLp g).restrict B).integrable Fact.out
  let Ck : LpX N r →L[ℝ] LpX N r := convolutionLp (F := ℝ) (p := r) hrt k volume
  have hLHS_B : ∫ t in B, (Ck.compLpL r (volume : Measure (Fin 1 → ℝ)) g) t =
      Ck (∫ t in B, g t) := by
    rw [integral_congr_ae (ae_restrict_of_ae (Ck.coeFn_compLpL g))]
    exact Ck.integral_comp_comm hg_B
  let S_B : Lp (LpX N r) r (volume : Measure (Fin 1 → ℝ)) →L[ℝ] LpX N r :=
    Set.setIntegralLp (𝕜 := ℝ) (F := LpX N r) (p := r)
      (μ := (volume : Measure (Fin 1 → ℝ))) B hB
  have hRHS_B : ∫ t in B, (∫ y' : Euc N, k y' •
      ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g)) t =
      ∫ y' : Euc N, k y' • spatialTranslateCLM r (-y') (∫ t in B, g t) := by
    rw [← Set.setIntegralLp_apply (𝕜 := ℝ) B hB, ← S_B.integral_comp_comm hint_g]
    refine integral_congr_ae (ae_of_all _ fun y' => ?_)
    dsimp only
    rw [map_smul, Set.setIntegralLp_apply (𝕜 := ℝ) B hB]
    congr 1
    rw [integral_congr_ae (ae_restrict_of_ae ((spatialTranslateCLM r (-y')).coeFn_compLpL g)),
      (spatialTranslateCLM r (-y')).integral_comp_comm hg_B]
  rw [hLHS_B, hRHS_B, convolutionLp_apply hrt hk]
  exact integral_congr_ae (ae_of_all _ fun _ => rfl)

/-- Spatial convolution `convolutionLp k` lifted pointwise to `L^r(Fin 1 → ℝ; L^r(ℝ^N))` equals
the Bochner integral `∫ y', k y' • (spatialTranslateCLM r (-y')).compLpL g`. -/
theorem compLpL_convolutionLp_eq_integral {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    {k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : Integrable k (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (g : Lp (Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N)))) r
      (volume : Measure (Fin 1 → ℝ))) :
    (convolutionLp (F := ℝ) (p := r) hrt k volume).compLpL r (volume : Measure (Fin 1 → ℝ)) g =
      ∫ y' : EuclideanSpace ℝ (Fin N), k y' •
        ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g) := by
  have hint_g : Integrable (fun y' : Euc N => k y' •
      ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) g)) volume := by
    refine (hk.norm.mul_const ‖g‖).mono'
      (hk.aestronglyMeasurable.smul
        (continuous_compLpL_spatialTranslateCLM hrt g).aestronglyMeasurable)
      (ae_of_all _ fun y' => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (ContinuousLinearMap.norm_compLp_le (spatialTranslateCLM r (-y')) g).trans ?_
    exact (mul_le_mul_of_nonneg_right (norm_spatialTranslateCLM_le r (-y')) (norm_nonneg _)).trans
      (one_mul _).le
  apply Lp.ext
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun B _ hB => by
      have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
      exact ((Lp.memLp _).restrict B).integrable Fact.out)
    (fun B _ hB => by
      have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
      exact ((Lp.memLp _).restrict B).integrable Fact.out)
    (fun B _ hB => setIntegral_compLpL_convolutionLp_eq hrt hk g hint_g B hB)

end WholeSpaceCurry

end PDE
