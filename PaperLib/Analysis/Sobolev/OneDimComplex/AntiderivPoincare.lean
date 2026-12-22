module

public import PaperLib.Analysis.Sobolev.OneDimComplex.Interval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Antiderivatives, `C^k` Embeddings, Poincaré Inequalities, and Witnesses on `HkOpen1D`

Under standard Lean axioms, this module builds the bounded-interval antiderivative, smooth
embedding, and Poincaré-inequality infrastructure on
`Sobolev.intervalOpens a b = ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`):

1. **Bounded-linear left and right antiderivative operators**:
   `Sobolev.leftAntiderivHkL` (`x ↦ ∫ s in a..x, d s`) and
   `Sobolev.rightAntiderivHkL` (`x ↦ ∫ s in b..x, d s`), together with constant lifts and the `C^k`
   function constructor `Sobolev.hkOfContDiff`.
2. **One-sided and clamped Poincaré inequalities**:
   - Sharp one-sided first-order Poincaré inequalities
     (`Sobolev.norm_sq_hkValueL_le_of_eval_left_eq_zero`,
     `Sobolev.norm_sq_hkValueL_le_of_eval_right_eq_zero`).
   - Left-clamped and right-clamped `H²` Poincaré inequalities with explicit positive constant
     `Sobolev.hkClampedPoincareConst`.
3. **Nontrivial positive and negative witnesses on `(0, 1)`**:
   - Clamped quartic polynomial witness `Sobolev.complexQuarticWitness` in `H⁴((0, 1); ℂ)`.
   - Complex step obstruction (`H⁰ \ H¹`), ramp inclusion (`H¹`), and ramp `H²` obstruction
     (`H¹ \ H²`).

## Main declarations

* `Sobolev.leftAntiderivHkL`, `Sobolev.rightAntiderivHkL`, `Sobolev.hkOfContDiff`
* `Sobolev.hkClampedPoincareConst`, `Sobolev.norm_sq_hkValueL_le_of_eval_left_eq_zero`,
  `Sobolev.norm_sq_hkValueL_le_of_eval_right_eq_zero`,
  `Sobolev.norm_hkOpen1D_two_le_of_clamped_left`,
  `Sobolev.norm_hkOpen1D_two_le_of_clamped_right`
* `Sobolev.complexQuarticWitness`, `Sobolev.not_exists_hkValueL_one_ae_eq_step`,
  `Sobolev.exists_hkValueL_one_ae_eq_ramp`, `Sobolev.not_exists_hkValueL_two_ae_eq_ramp`

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

section IntervalAntiderivPoincare

variable {a b : ℝ}

private def liftWkpAntiderivCLM {Ω₁ Ω₂ : Opens ℝ} {k₁ k₂ : ℕ}
    (T : Wkp (volume : Measure ℝ) Ω₁ 2 k₁ →L[ℝ] Wkp (volume : Measure ℝ) Ω₂ 2 k₂) :
    HkOpen1D Ω₁ k₁ →L[ℂ] HkOpen1D Ω₂ k₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T f.re, T f.im⟩
      map_add' := fun f g ↦ by ext <;> simp
      map_smul' := fun c f ↦ by ext <;> simp [map_sub, map_add, map_smul] }
    ‖T‖ fun f ↦ by
      have hre : ‖T f.re‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.re‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.re) 2
      have him : ‖T f.im‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f.im‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f.im) 2
      have hsq : ‖(⟨T f.re, T f.im⟩ : HkOpen1D Ω₂ k₂)‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        rw [HkOpen1D.norm_sq_eq, mul_pow, HkOpen1D.norm_sq_eq, mul_add]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-! ### 1. Bounded-Linear Antiderivatives, Constant Lift, and `hkOfContDiff` -/

private def orthonormalBasis1D : OrthonormalBasis Unit ℝ ℝ :=
  OrthonormalBasis.mk
    ⟨fun _ ↦ norm_one, fun _ _ h ↦ (h rfl).elim⟩
    (by
      rw [Set.range_const]
      intro x _
      rw [Submodule.mem_span_singleton]
      exact ⟨x, by simp⟩)

@[simp]
private lemma orthonormalBasis1D_apply (i : Unit) : orthonormalBasis1D i = (1 : ℝ) := by
  simp [orthonormalBasis1D, OrthonormalBasis.mk]

private lemma memLp_leftPrimitive_real (hab : a < b)
    (g : Lp ℝ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    MemLp (fun x ↦ ∫ s in a..x, g s) 2 ((volume : Measure ℝ).restrict (intervalOpens a b)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Ioo a b) volume :=
    (Lp.memLp g).integrable one_le_two
  have hI : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg_int
  have hcont : ContinuousOn (fun x ↦ ∫ s in a..x, g s) (Set.Icc a b) :=
    Set.uIcc_of_le hab.le ▸ intervalIntegral.continuousOn_primitive_interval' hI Set.left_mem_uIcc
  change MemLp (fun x ↦ ∫ s in a..x, g s) 2 (volume.restrict (Set.Ioo a b))
  rw [memLp_two_iff_integrable_sq_norm
    ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hcont.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self

private lemma norm_leftPrimitive_toLp_le (hab : a < b)
    (g : Lp ℝ 2 ((volume : Measure ℝ).restrict (intervalOpens a b))) :
    ‖(memLp_leftPrimitive_real hab g).toLp (fun x ↦ ∫ s in a..x, g s)‖ ≤ (b - a) * ‖g‖ := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  set P := (memLp_leftPrimitive_real hab g).toLp (fun x ↦ ∫ s in a..x, g s)
  have hL : 0 < b - a := sub_pos.mpr hab
  have hA : ∫ s in Set.Ioo a b, ‖g s‖ ≤ Real.sqrt (b - a) * ‖g‖ := by
    have h := Lp.integral_norm_le_mul_norm g
    simp only [Measure.restrict_apply_univ, coe_intervalOpens, Real.volume_Ioo] at h
    have hexp : (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        Real.sqrt (b - a) := by
      have h12 : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      rw [h12, Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le]
    rwa [hexp] at h
  have hbound : ∀ x ∈ Set.Ioo a b, ‖∫ s in a..x, g s‖ ≤ Real.sqrt (b - a) * ‖g‖ := fun x hx ↦ by
    have hsub : Set.Ioc a x ⊆ Set.Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hx.2⟩
    have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Ioo a b) volume :=
      (Lp.memLp g).integrable one_le_two
    calc
      ‖∫ s in a..x, g s‖ = ‖∫ s in Set.Ioc a x, g s‖ := by
        rw [intervalIntegral.integral_of_le hx.1.le]
      _ ≤ ∫ s in Set.Ioc a x, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioo a b, ‖g s‖ :=
        setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hsub hs)
      _ ≤ Real.sqrt (b - a) * ‖g‖ := hA
  have hPsq : ‖P‖ ^ 2 ≤ ((b - a) * ‖g‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq P]
    have hae : (fun x ↦ ‖P x‖ ^ 2) ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        fun _ ↦ (Real.sqrt (b - a) * ‖g‖) ^ 2 := by
      filter_upwards [(memLp_leftPrimitive_real hab g).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound x hxI) 2
    calc
      ∫ x, ‖P x‖ ^ 2 ∂(volume : Measure ℝ).restrict (intervalOpens a b)
          ≤ ∫ _, (Real.sqrt (b - a) * ‖g‖) ^ 2 ∂(volume : Measure ℝ).restrict (Set.Ioo a b) :=
        integral_mono_ae (Lp.memLp P).norm.integrable_sq (integrable_const _) hae
      _ = (b - a) * (Real.sqrt (b - a) * ‖g‖) ^ 2 := by
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
      _ = ((b - a) * ‖g‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL.le]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL.le (norm_nonneg g)) hPsq

private def leftAntiderivWkpSpec (hab : a < b) (k : ℕ)
    (d : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k) :
    { w : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 (k + 1) //
      Wkp.value (k + 1) w =
        (memLp_leftPrimitive_real hab (Wkp.value k d)).toLp
          (fun x ↦ ∫ s in a..x, Wkp.value k d s) } := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  let g := Wkp.value k d
  let u := (memLp_leftPrimitive_real hab g).toLp (fun x ↦ ∫ s in a..x, g s)
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Ioo a b) volume :=
    (Lp.memLp g).integrable one_le_two
  have hweak : HasWeakLineDerivOn (volume : Measure ℝ) (intervalOpens a b) u (Wkp.value k d) 1 :=
    (hasWeakLineDerivOn_intervalIntegral_left hg_int).congr_ae
      (memLp_leftPrimitive_real hab g).coeFn_toLp.symm
  have hex := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn orthonormalBasis1D u k
    fun i ↦ ⟨d, by simpa using hweak⟩
  exact ⟨hex.choose, hex.choose_spec⟩

/-- Bounded `ℝ`-linear left antiderivative operator on `W^{k,2}(a, b)`. -/
def leftAntiderivWkpL (hab : a < b) (k : ℕ) :
    Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k →L[ℝ]
      Wkp (volume : Measure ℝ) (intervalOpens a b) 2 (k + 1) :=
  LinearMap.mkContinuous
    { toFun := fun d ↦ (leftAntiderivWkpSpec hab k d).val
      map_add' := fun d₁ d₂ ↦ by
        have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
        apply Wkp.ext (k + 1)
        have hlhs : Wkp.value (k + 1) (leftAntiderivWkpSpec hab k (d₁ + d₂)).val =
            (memLp_leftPrimitive_real hab (Wkp.value k (d₁ + d₂))).toLp
              (fun x ↦ ∫ s in a..x, Wkp.value k (d₁ + d₂) s) :=
          (leftAntiderivWkpSpec hab k (d₁ + d₂)).property
        have hrhs1 : Wkp.value (k + 1) (leftAntiderivWkpSpec hab k d₁).val =
            (memLp_leftPrimitive_real hab (Wkp.value k d₁)).toLp
              (fun x ↦ ∫ s in a..x, Wkp.value k d₁ s) :=
          (leftAntiderivWkpSpec hab k d₁).property
        have hrhs2 : Wkp.value (k + 1) (leftAntiderivWkpSpec hab k d₂).val =
            (memLp_leftPrimitive_real hab (Wkp.value k d₂)).toLp
              (fun x ↦ ∫ s in a..x, Wkp.value k d₂ s) :=
          (leftAntiderivWkpSpec hab k d₂).property
        rw [hlhs, Wkp.value_add (k + 1), hrhs1, hrhs2]
        apply Lp.ext
        have hI₁ : IntervalIntegrable (Wkp.value k d₁ : ℝ → ℝ) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
            ((Lp.memLp _).integrable one_le_two)
        have hI₂ : IntervalIntegrable (Wkp.value k d₂ : ℝ → ℝ) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
            ((Lp.memLp _).integrable one_le_two)
        have hae_add := Lp.coeFn_add (Wkp.value k d₁) (Wkp.value k d₂)
        filter_upwards [(memLp_leftPrimitive_real hab (Wkp.value k (d₁ + d₂))).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_leftPrimitive_real hab (Wkp.value k d₁)).toLp _)
            ((memLp_leftPrimitive_real hab (Wkp.value k d₂)).toLp _),
          (memLp_leftPrimitive_real hab (Wkp.value k d₁)).coeFn_toLp,
          (memLp_leftPrimitive_real hab (Wkp.value k d₂)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hx12 hxadd hx1 hx2 hxI
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
        have hsub : uIcc a x ⊆ uIcc a b :=
          uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hxI)
        have hcongr : ∫ s in a..x, Wkp.value k (d₁ + d₂) s =
            ∫ s in a..x, (Wkp.value k d₁ s + Wkp.value k d₂ s) := by
          rw [Wkp.value_add]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_add] with s hs hsI
          rw [uIoc_of_le hxI.1.le] at hsI
          exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩
        rw [hcongr, intervalIntegral.integral_add (hI₁.mono_set hsub) (hI₂.mono_set hsub)]
      map_smul' := fun c d ↦ by
        apply Wkp.ext (k + 1)
        have hcd : Wkp.value (k + 1) (leftAntiderivWkpSpec hab k (c • d)).val =
            (memLp_leftPrimitive_real hab (Wkp.value k (c • d))).toLp
              (fun x ↦ ∫ s in a..x, Wkp.value k (c • d) s) :=
          (leftAntiderivWkpSpec hab k (c • d)).property
        have hd : Wkp.value (k + 1) (leftAntiderivWkpSpec hab k d).val =
            (memLp_leftPrimitive_real hab (Wkp.value k d)).toLp
              (fun x ↦ ∫ s in a..x, Wkp.value k d s) :=
          (leftAntiderivWkpSpec hab k d).property
        rw [RingHom.id_apply, hcd, Wkp.value_smul (k + 1), hd]
        apply Lp.ext
        have hae_smul := Lp.coeFn_smul c (Wkp.value k d)
        filter_upwards [(memLp_leftPrimitive_real hab (Wkp.value k (c • d))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_leftPrimitive_real hab (Wkp.value k d)).toLp _),
          (memLp_leftPrimitive_real hab (Wkp.value k d)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hxcd hxsm hxd hxI
        rw [hxcd, hxsm, Pi.smul_apply, smul_eq_mul, hxd]
        have hcongr : ∫ s in a..x, Wkp.value k (c • d) s =
            ∫ s in a..x, c * Wkp.value k d s := by
          rw [Wkp.value_smul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_smul] with s hs hsI
          rw [uIoc_of_le hxI.1.le] at hsI
          simpa only [Pi.smul_apply, smul_eq_mul] using hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩
        rw [hcongr, intervalIntegral.integral_const_mul] }
    (b - a + 1) fun d ↦ by
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
      set w := (leftAntiderivWkpSpec hab k d).val
      have hw_val := (leftAntiderivWkpSpec hab k d).property
      have hw_deriv : wkpOpenDeriv1D (intervalOpens a b) k w = d := by
        apply wkpOpenDeriv1D_eq_of_hasWeakLineDerivOn
        rw [hw_val]
        exact (hasWeakLineDerivOn_intervalIntegral_left
          ((Lp.memLp (Wkp.value k d)).integrable one_le_two)).congr_ae
          (memLp_leftPrimitive_real hab (Wkp.value k d)).coeFn_toLp.symm
      have hsq : ‖w‖ ^ 2 ≤ ((b - a + 1) * ‖d‖) ^ 2 := by
        rw [norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D (intervalOpens a b) (k + 1) w,
          Fin.sum_univ_succ]
        have h0 : ‖wkpOpenIterDeriv1D (intervalOpens a b) 0 (k + 1) (Nat.zero_le _) w‖ ≤
            (b - a) * ‖d‖ := by
          rw [wkpOpenIterDeriv1D_zero, Wkp.valueL_apply, hw_val]
          exact (norm_leftPrimitive_toLp_le hab (Wkp.value k d)).trans
            (mul_le_mul_of_nonneg_left (Wkp.norm_value_le k d) (sub_pos.mpr hab).le)
        have htail : (∑ i : Fin (k + 1),
            ‖wkpOpenIterDeriv1D (intervalOpens a b) (Fin.succ i).val (k + 1)
              (Nat.lt_succ_iff.mp (Fin.succ i).isLt) w‖ ^ 2) = ‖d‖ ^ 2 := by
          rw [norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D (intervalOpens a b) k d, ← hw_deriv]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖wkpOpenIterDeriv1D (intervalOpens a b) (i.val + 1) (k + 1) _ w‖ ^ 2 = _
          rw [wkpOpenIterDeriv1D_succ_apply]
        rw [htail]
        have h0sq : ‖wkpOpenIterDeriv1D (intervalOpens a b) 0 (k + 1) (Nat.zero_le _) w‖ ^ 2 ≤
            ((b - a) * ‖d‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h0 2
        have hL : 0 < b - a := sub_pos.mpr hab
        change ‖wkpOpenIterDeriv1D (intervalOpens a b) 0 (k + 1) (Nat.zero_le _) w‖ ^ 2 +
            ‖d‖ ^ 2 ≤ ((b - a + 1) * ‖d‖) ^ 2
        have hcross : 0 ≤ 2 * (b - a) * ‖d‖ ^ 2 := by positivity
        nlinarith [show ((b - a + 1) * ‖d‖) ^ 2 =
          ((b - a) * ‖d‖) ^ 2 + ‖d‖ ^ 2 + 2 * (b - a) * ‖d‖ ^ 2 by ring]
      have hC : 0 ≤ (b - a + 1) * ‖d‖ := mul_nonneg (by linarith [hab]) (norm_nonneg d)
      exact le_of_pow_le_pow_left₀ two_ne_zero hC hsq

private lemma wkpOpenDeriv1D_leftAntiderivWkpL (hab : a < b) (k : ℕ)
    (d : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k) :
    wkpOpenDeriv1D (intervalOpens a b) k (leftAntiderivWkpL hab k d) = d := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  apply wkpOpenDeriv1D_eq_of_hasWeakLineDerivOn
  have hw := (leftAntiderivWkpSpec hab k d).property
  have heq : (leftAntiderivWkpL hab k d) = (leftAntiderivWkpSpec hab k d).val := rfl
  rw [heq, hw]
  exact (hasWeakLineDerivOn_intervalIntegral_left
    ((Lp.memLp (Wkp.value k d)).integrable one_le_two)).congr_ae
    (memLp_leftPrimitive_real hab (Wkp.value k d)).coeFn_toLp.symm

private lemma value_leftAntiderivWkpL_ae (hab : a < b) (k : ℕ)
    (d : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k) :
    (Wkp.value (k + 1) (leftAntiderivWkpL hab k d) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun x ↦ ∫ s in a..x, Wkp.value k d s := by
  have heq : (leftAntiderivWkpL hab k d) = (leftAntiderivWkpSpec hab k d).val := rfl
  rw [heq, (leftAntiderivWkpSpec hab k d).property]
  exact (memLp_leftPrimitive_real hab (Wkp.value k d)).coeFn_toLp

/-- Bounded `ℂ`-linear left antiderivative operator
`I_{a,k} : H^k((a, b); ℂ) →L[ℂ] H^{k+1}((a, b); ℂ)` representing `x ↦ ∫ s in a..x, d s`. -/
def leftAntiderivHkL (hab : a < b) (k : ℕ) :
    HkOpen1D (intervalOpens a b) k →L[ℂ] HkOpen1D (intervalOpens a b) (k + 1) :=
  liftWkpAntiderivCLM (leftAntiderivWkpL hab k)

theorem leftAntiderivHkL_def (hab : a < b) (k : ℕ) (d : HkOpen1D (intervalOpens a b) k) :
    leftAntiderivHkL hab k d = ⟨leftAntiderivWkpL hab k d.re, leftAntiderivWkpL hab k d.im⟩ := by
  rfl

@[simp, grind =]
theorem hkDerivL_leftAntiderivHkL (hab : a < b) (k : ℕ) (d : HkOpen1D (intervalOpens a b) k) :
    hkDerivL (intervalOpens a b) k (leftAntiderivHkL hab k d) = d := by
  apply HkOpen1D.ext
  · rw [re_hkDerivL, leftAntiderivHkL_def, wkpOpenDeriv1D_leftAntiderivWkpL]
  · rw [im_hkDerivL, leftAntiderivHkL_def, wkpOpenDeriv1D_leftAntiderivWkpL]

theorem hkValueL_leftAntiderivHkL_ae (hab : a < b) (k : ℕ)
    (d : HkOpen1D (intervalOpens a b) k) :
    (hkValueL (intervalOpens a b) (k + 1) (leftAntiderivHkL hab k d) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun x ↦ ∫ s in a..x, hkValueL (intervalOpens a b) k d s := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  have hIRe_all : IntervalIntegrable (Wkp.value k d.re : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp _).integrable one_le_two)
  have hIIm_all : IntervalIntegrable (Wkp.value k d.im : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp _).integrable one_le_two)
  have hd_ae := (ae_restrict_iff' measurableSet_Ioo).mp
    (hkValueL_apply_ae (intervalOpens a b) k d)
  filter_upwards [hkValueL_apply_ae (intervalOpens a b) (k + 1) (leftAntiderivHkL hab k d),
    value_leftAntiderivWkpL_ae hab k d.re, value_leftAntiderivWkpL_ae hab k d.im,
    ae_restrict_mem measurableSet_Ioo] with x hval hre him hxI
  rw [hval, leftAntiderivHkL_def, hre, him]
  have hsub : uIcc a x ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hxI)
  have hcongr : ∫ s in a..x, hkValueL (intervalOpens a b) k d s =
      ∫ s in a..x, ((Wkp.value k d.re s : ℂ) + Complex.I * (Wkp.value k d.im s : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd_ae] with s hs hsI
    rw [uIoc_of_le hxI.1.le] at hsI
    exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩
  have hReC : IntervalIntegrable (fun s ↦ (Wkp.value k d.re s : ℂ)) volume a x :=
    ⟨(hIRe_all.mono_set hsub).1.ofReal, (hIRe_all.mono_set hsub).2.ofReal⟩
  have hImC_base : IntervalIntegrable (fun s ↦ (Wkp.value k d.im s : ℂ)) volume a x :=
    ⟨(hIIm_all.mono_set hsub).1.ofReal, (hIIm_all.mono_set hsub).2.ofReal⟩
  have hImC : IntervalIntegrable (fun s ↦ Complex.I * (Wkp.value k d.im s : ℂ)) volume a x :=
    hImC_base.const_mul Complex.I
  rw [hcongr, intervalIntegral.integral_add hReC hImC, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

/-- Pointwise evaluation of `leftAntiderivHkL hab k d` at any `x : Set.Icc a b`. -/
theorem hkIterEvalL_zero_leftAntiderivHkL (hab : a < b) (k : ℕ) (x : Set.Icc a b)
    (d : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab (Nat.zero_lt_succ k) x (leftAntiderivHkL hab k d) =
      ∫ s in a..x.val, hkValueL (intervalOpens a b) k d s := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  have hg_int : IntegrableOn (hkValueL (intervalOpens a b) k d : ℝ → ℂ) (Set.Ioo a b) volume :=
    (Lp.memLp _).integrable one_le_two
  have hI : IntervalIntegrable (hkValueL (intervalOpens a b) k d : ℝ → ℂ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg_int
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, hkValueL (intervalOpens a b) k d s)
      (Set.Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hI Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hab.le] at hc
  let w : C(Set.Icc a b, ℂ) := ⟨fun y ↦ ∫ s in a..y.val, hkValueL (intervalOpens a b) k d s,
    hcont.comp_continuous continuous_subtypeVal fun y ↦ y.property⟩
  have hrep : hkRepL hab (Nat.succ_pos k) (leftAntiderivHkL hab k d) = w := by
    rw [hkRepL_eq_iff]
    filter_upwards [hkValueL_leftAntiderivHkL_ae hab k d,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]
    simp [w, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self htI)]
  rw [hkIterEvalL_def, hkIterRepL_zero, hrep]
  rfl

@[simp, grind =]
theorem hkIterEvalL_zero_leftAntiderivHkL_left (hab : a < b) (k : ℕ)
    (d : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab (Nat.zero_lt_succ k) ⟨a, Set.left_mem_Icc.mpr hab.le⟩
      (leftAntiderivHkL hab k d) = 0 := by
  rw [hkIterEvalL_zero_leftAntiderivHkL, intervalIntegral.integral_same]

/-! #### Constant lift on `(a, b)` and `rightAntiderivHkL` -/

private lemma memLp_const_intervalOpens (a b : ℝ) (c : ℝ) :
    MemLp (fun _ : ℝ ↦ c) 2 ((volume : Measure ℝ).restrict (intervalOpens a b)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  exact memLp_const c

private def wkpConstIntervalSpec (_hab : a < b) :
    (k : ℕ) → (c : ℝ) →
      { w : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k //
        Wkp.value k w = (memLp_const_intervalOpens a b c).toLp (fun _ ↦ c) }
  | 0, c => by
    refine ⟨(memLp_const_intervalOpens a b c).toLp (fun _ ↦ c), ?_⟩
    rw [Wkp.value_zero]
  | k + 1, c => by
    let u₀ := (memLp_const_intervalOpens a b c).toLp (fun _ ↦ c)
    have h0 : Wkp.value k (0 : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    have hweak : HasWeakLineDerivOn (volume : Measure ℝ) (intervalOpens a b) u₀
        (Wkp.value k (0 : Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k)) 1 := by
      rw [h0]
      exact ((hasWeakLineDerivOn_const (μ := volume) (Ω := intervalOpens a b)
        (v := (1 : ℝ)) c).congr_ae (memLp_const_intervalOpens a b c).coeFn_toLp.symm
        ).congr_ae_deriv (Lp.coeFn_zero ℝ 2 _).symm
    have hex := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn orthonormalBasis1D u₀ k
      fun i ↦ ⟨0, by simpa using hweak⟩
    exact ⟨hex.choose, hex.choose_spec⟩

private lemma wkpOpenDeriv1D_wkpConstIntervalSpec (hab : a < b) (k : ℕ) (c : ℝ) :
    wkpOpenDeriv1D (intervalOpens a b) k (wkpConstIntervalSpec hab (k + 1) c).val = 0 := by
  apply wkpOpenDeriv1D_eq_of_hasWeakLineDerivOn
  rw [(wkpConstIntervalSpec hab (k + 1) c).property, ← Wkp.valueL_apply, map_zero]
  exact ((hasWeakLineDerivOn_const (μ := volume) (Ω := intervalOpens a b)
    (v := (1 : ℝ)) c).congr_ae (memLp_const_intervalOpens a b c).coeFn_toLp.symm
    ).congr_ae_deriv (Lp.coeFn_zero ℝ 2 _).symm

/-- Bounded `ℝ`-linear constant-function embedding into `W^{k,2}(a, b)`. -/
def wkpConstIntervalL (hab : a < b) (k : ℕ) :
    ℝ →L[ℝ] Wkp (volume : Measure ℝ) (intervalOpens a b) 2 k :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (wkpConstIntervalSpec hab k c).val
      map_add' := fun c₁ c₂ ↦ by
        apply Wkp.ext k
        rw [Wkp.value_add, (wkpConstIntervalSpec hab k (c₁ + c₂)).property,
          (wkpConstIntervalSpec hab k c₁).property, (wkpConstIntervalSpec hab k c₂).property]
        apply Lp.ext
        filter_upwards [(memLp_const_intervalOpens a b (c₁ + c₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const_intervalOpens a b c₁).toLp _)
            ((memLp_const_intervalOpens a b c₂).toLp _),
          (memLp_const_intervalOpens a b c₁).coeFn_toLp,
          (memLp_const_intervalOpens a b c₂).coeFn_toLp] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
      map_smul' := fun r c ↦ by
        apply Wkp.ext k
        rw [RingHom.id_apply, Wkp.value_smul, (wkpConstIntervalSpec hab k (r • c)).property,
          (wkpConstIntervalSpec hab k c).property]
        apply Lp.ext
        filter_upwards [(memLp_const_intervalOpens a b (r • c)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_const_intervalOpens a b c).toLp _),
          (memLp_const_intervalOpens a b c).coeFn_toLp] with x hrc hsm hc
        rw [hrc, hsm, Pi.smul_apply, hc] }
    (Real.sqrt (b - a)) fun c ↦ by
      set w := (wkpConstIntervalSpec hab k c).val
      have hL : 0 < b - a := sub_pos.mpr hab
      have hval_sq : ‖Wkp.value k w‖ ^ 2 = (b - a) * c ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value k w)]
        have hae : (fun x ↦ ‖Wkp.value k w x‖ ^ 2) =ᵐ[
            (volume : Measure ℝ).restrict (intervalOpens a b)] fun _ ↦ c ^ 2 := by
          rw [(wkpConstIntervalSpec hab k c).property]
          filter_upwards [(memLp_const_intervalOpens a b c).coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hae]
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
      have hsq : ‖w‖ ^ 2 = (Real.sqrt (b - a) * ‖c‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL.le, Real.norm_eq_abs, sq_abs, ← hval_sq]
        cases k with
        | zero => rw [Wkp.value_zero]
        | succ m =>
          rw [norm_sq_wkp_eq_sum_wkpOpenIterDeriv1D (intervalOpens a b) (m + 1) w,
            Fin.sum_univ_succ]
          have h0w : ‖wkpOpenIterDeriv1D (intervalOpens a b) (0 : Fin (m + 2)).val (m + 1)
              (Nat.lt_succ_iff.mp (0 : Fin (m + 2)).isLt) w‖ ^ 2 = ‖Wkp.value (m + 1) w‖ ^ 2 := by
            change ‖wkpOpenIterDeriv1D (intervalOpens a b) 0 (m + 1) (Nat.zero_le _) w‖ ^ 2 = _
            rw [wkpOpenIterDeriv1D_zero, Wkp.valueL_apply]
          rw [h0w]
          have htail : (∑ i : Fin (m + 1),
              ‖wkpOpenIterDeriv1D (intervalOpens a b) (Fin.succ i).val (m + 1)
                (Nat.lt_succ_iff.mp (Fin.succ i).isLt) w‖ ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            change ‖wkpOpenIterDeriv1D (intervalOpens a b) (i.val + 1) (m + 1) _ w‖ ^ 2 = 0
            rw [wkpOpenIterDeriv1D_succ_apply, wkpOpenDeriv1D_wkpConstIntervalSpec, map_zero,
              norm_zero, sq]
            ring
          rw [htail, add_zero]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c))
        hsq.le

private lemma opNorm_wkpConstIntervalL_le (hab : a < b) (k : ℕ) :
    ‖wkpConstIntervalL hab k‖ ≤ Real.sqrt (b - a) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Bounded `ℂ`-linear constant-function embedding into `HkOpen1D (intervalOpens a b) k`. -/
def hkConstIntervalL (hab : a < b) (k : ℕ) :
    ℂ →L[ℂ] HkOpen1D (intervalOpens a b) k :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨wkpConstIntervalL hab k c.re, wkpConstIntervalL hab k c.im⟩
      map_add' := fun c d ↦ by
        apply HkOpen1D.ext
        · simp [map_add]
        · simp [map_add]
      map_smul' := fun z c ↦ by
        apply HkOpen1D.ext
        · change wkpConstIntervalL hab k (z * c).re =
            z.re • wkpConstIntervalL hab k c.re - z.im • wkpConstIntervalL hab k c.im
          rw [Complex.mul_re, map_sub, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul]
        · change wkpConstIntervalL hab k (z * c).im =
            z.im • wkpConstIntervalL hab k c.re + z.re • wkpConstIntervalL hab k c.im
          rw [Complex.mul_im, map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul,
            add_comm] }
    (Real.sqrt (b - a)) fun c ↦ by
      have hre := (wkpConstIntervalL hab k).le_opNorm c.re
      have him := (wkpConstIntervalL hab k).le_opNorm c.im
      have hop : ‖wkpConstIntervalL hab k‖ ≤ Real.sqrt (b - a) :=
        opNorm_wkpConstIntervalL_le hab k
      have hre' : ‖wkpConstIntervalL hab k c.re‖ ≤ Real.sqrt (b - a) * |c.re| := by
        simpa [Real.norm_eq_abs] using
          hre.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg c.re))
      have him' : ‖wkpConstIntervalL hab k c.im‖ ≤ Real.sqrt (b - a) * |c.im| := by
        simpa [Real.norm_eq_abs] using
          him.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg c.im))
      have hsq : ‖(⟨wkpConstIntervalL hab k c.re, wkpConstIntervalL hab k c.im⟩ :
          HkOpen1D (intervalOpens a b) k)‖ ^ 2 ≤ (Real.sqrt (b - a) * ‖c‖) ^ 2 := by
        rw [HkOpen1D.norm_sq_eq, mul_pow, Complex.sq_norm, Complex.normSq_apply, mul_add]
        have hs1 := pow_le_pow_left₀ (norm_nonneg _) hre' 2
        have hs2 := pow_le_pow_left₀ (norm_nonneg _) him' 2
        rw [mul_pow, sq_abs] at hs1 hs2
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c)) hsq

@[simp]
private lemma hkDerivL_hkConstIntervalL (hab : a < b) (k : ℕ) (c : ℂ) :
    hkDerivL (intervalOpens a b) k (hkConstIntervalL hab (k + 1) c) = 0 := by
  have hre : (hkConstIntervalL hab (k + 1) c).re =
      (wkpConstIntervalSpec hab (k + 1) c.re).val := rfl
  have him : (hkConstIntervalL hab (k + 1) c).im =
      (wkpConstIntervalSpec hab (k + 1) c.im).val := rfl
  apply HkOpen1D.ext
  · rw [re_hkDerivL, HkOpen1D.zero_re, hre]
    exact wkpOpenDeriv1D_wkpConstIntervalSpec hab k c.re
  · rw [im_hkDerivL, HkOpen1D.zero_im, him]
    exact wkpOpenDeriv1D_wkpConstIntervalSpec hab k c.im

private lemma hkValueL_hkConstIntervalL_ae (hab : a < b) (k : ℕ) (c : ℂ) :
    (hkValueL (intervalOpens a b) k (hkConstIntervalL hab k c) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun _ ↦ c := by
  have hre_ae : (Wkp.value k (hkConstIntervalL hab k c).re : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun _ ↦ c.re := by
    have hre1 : (hkConstIntervalL hab k c).re = (wkpConstIntervalSpec hab k c.re).val := rfl
    rw [hre1, (wkpConstIntervalSpec hab k c.re).property]
    exact (memLp_const_intervalOpens a b c.re).coeFn_toLp
  have him_ae : (Wkp.value k (hkConstIntervalL hab k c).im : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun _ ↦ c.im := by
    have him1 : (hkConstIntervalL hab k c).im = (wkpConstIntervalSpec hab k c.im).val := rfl
    rw [him1, (wkpConstIntervalSpec hab k c.im).property]
    exact (memLp_const_intervalOpens a b c.im).coeFn_toLp
  filter_upwards [hkValueL_apply_ae (intervalOpens a b) k (hkConstIntervalL hab k c),
    hre_ae, him_ae] with x hval hre him
  rw [hval, hre, him]
  simp [mul_comm Complex.I]

@[simp]
private lemma hkIterEvalL_zero_hkConstIntervalL (hab : a < b) {k : ℕ} (hk : 0 < k)
    (x : Set.Icc a b) (c : ℂ) :
    hkIterEvalL hab hk x (hkConstIntervalL hab k c) = c := by
  have hrep : hkRepL hab hk (hkConstIntervalL hab k c) = ContinuousMap.const (Set.Icc a b) c := by
    rw [hkRepL_eq_iff]
    exact hkValueL_hkConstIntervalL_ae hab k c
  rw [hkIterEvalL_def, hkIterRepL_zero, hrep, ContinuousMap.const_apply]

/-- Bounded `ℂ`-linear right antiderivative operator
`I_{b,k} : H^k((a, b); ℂ) →L[ℂ] H^{k+1}((a, b); ℂ)` representing `x ↦ ∫ s in b..x, d s`. -/
def rightAntiderivHkL (hab : a < b) (k : ℕ) :
    HkOpen1D (intervalOpens a b) k →L[ℂ] HkOpen1D (intervalOpens a b) (k + 1) :=
  leftAntiderivHkL hab k -
    (hkConstIntervalL hab (k + 1)).comp
      ((hkIterEvalL hab (Nat.zero_lt_succ k) ⟨b, Set.right_mem_Icc.mpr hab.le⟩).comp
        (leftAntiderivHkL hab k))

theorem rightAntiderivHkL_def (hab : a < b) (k : ℕ) (d : HkOpen1D (intervalOpens a b) k) :
    rightAntiderivHkL hab k d =
      leftAntiderivHkL hab k d -
        hkConstIntervalL hab (k + 1)
          (hkIterEvalL hab (Nat.zero_lt_succ k) ⟨b, Set.right_mem_Icc.mpr hab.le⟩
            (leftAntiderivHkL hab k d)) := by
  rfl

@[simp, grind =]
theorem hkDerivL_rightAntiderivHkL (hab : a < b) (k : ℕ) (d : HkOpen1D (intervalOpens a b) k) :
    hkDerivL (intervalOpens a b) k (rightAntiderivHkL hab k d) = d := by
  rw [rightAntiderivHkL_def, map_sub, hkDerivL_leftAntiderivHkL, hkDerivL_hkConstIntervalL,
    sub_zero]

/-- Pointwise evaluation of `rightAntiderivHkL hab k d` at any `x : Set.Icc a b`. -/
theorem hkIterEvalL_zero_rightAntiderivHkL (hab : a < b) (k : ℕ) (x : Set.Icc a b)
    (d : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab (Nat.zero_lt_succ k) x (rightAntiderivHkL hab k d) =
      ∫ s in b..x.val, hkValueL (intervalOpens a b) k d s := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
  have hI : IntervalIntegrable (hkValueL (intervalOpens a b) k d : ℝ → ℂ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp _).integrable one_le_two)
  have hsub : uIcc a x.val ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (Set.mem_uIcc_of_le x.property.1 x.property.2)
  have hIx : IntervalIntegrable (hkValueL (intervalOpens a b) k d : ℝ → ℂ) volume a x.val :=
    hI.mono_set hsub
  rw [rightAntiderivHkL_def, map_sub, hkIterEvalL_zero_hkConstIntervalL,
    hkIterEvalL_zero_leftAntiderivHkL, hkIterEvalL_zero_leftAntiderivHkL]
  exact intervalIntegral.integral_interval_sub_left hIx hI

@[simp, grind =]
theorem hkIterEvalL_zero_rightAntiderivHkL_right (hab : a < b) (k : ℕ)
    (d : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab (Nat.zero_lt_succ k) ⟨b, Set.right_mem_Icc.mpr hab.le⟩
      (rightAntiderivHkL hab k d) = 0 := by
  rw [hkIterEvalL_zero_rightAntiderivHkL, intervalIntegral.integral_same]

theorem hkValueL_rightAntiderivHkL_ae (hab : a < b) (k : ℕ)
    (d : HkOpen1D (intervalOpens a b) k) :
    (hkValueL (intervalOpens a b) (k + 1) (rightAntiderivHkL hab k d) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)]
      fun x ↦ ∫ s in b..x, hkValueL (intervalOpens a b) k d s := by
  filter_upwards [hkValueL_ae_eq_hkRepL hab (Nat.succ_pos k) (rightAntiderivHkL hab k d),
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hxI)]
  exact hkIterEvalL_zero_rightAntiderivHkL hab k ⟨x, Set.Ioo_subset_Icc_self hxI⟩ d

/-- Every continuous function `F : ℝ → ℂ` belongs to `L²((a, b); ℂ)`. -/
theorem memLp_continuous_intervalOpens {F : ℝ → ℂ} (hF : Continuous F) :
    MemLp F 2 ((volume : Measure ℝ).restrict (intervalOpens a b)) := by
  change MemLp F 2 (volume.restrict (Set.Ioo a b))
  rw [memLp_two_iff_integrable_sq_norm
    ((hF.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hF.continuousOn.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- Constructor embedding a globally `C^k` function `F : ℝ → ℂ` into
`HkOpen1D (intervalOpens a b) k` (`a < b`). -/
@[expose] def hkOfContDiff (hab : a < b) :
    (k : ℕ) → (F : ℝ → ℂ) → ContDiff ℝ k F → HkOpen1D (intervalOpens a b) k
  | 0, F, hF =>
    (hkZeroEquivLp (intervalOpens a b)).symm
      ((memLp_continuous_intervalOpens hF.continuous).toLp F)
  | k + 1, F, hF =>
    let hF' : ContDiff ℝ k (deriv F) :=
      (contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF |>.2.2
    hkConstIntervalL hab (k + 1) (F a) + leftAntiderivHkL hab k (hkOfContDiff hab k (deriv F) hF')

theorem hkOfContDiff_zero_def (hab : a < b) (F : ℝ → ℂ) (hF : ContDiff ℝ 0 F) :
    hkOfContDiff hab 0 F hF =
      (hkZeroEquivLp (intervalOpens a b)).symm
        ((memLp_continuous_intervalOpens hF.continuous).toLp F) := rfl

theorem hkOfContDiff_succ_def (hab : a < b) (k : ℕ) (F : ℝ → ℂ)
    (hF : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) F) :
    hkOfContDiff hab (k + 1) F hF =
      hkConstIntervalL hab (k + 1) (F a) +
        leftAntiderivHkL hab k
          (hkOfContDiff hab k (deriv F)
            ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF).2.2) := rfl

@[simp, grind =]
theorem hkDerivL_hkOfContDiff (hab : a < b) (k : ℕ) (F : ℝ → ℂ)
    (hF : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) F) :
    hkDerivL (intervalOpens a b) k (hkOfContDiff hab (k + 1) F hF) =
      hkOfContDiff hab k (deriv F) ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF).2.2 := by
  rw [hkOfContDiff_succ_def, map_add, hkDerivL_hkConstIntervalL, zero_add,
    hkDerivL_leftAntiderivHkL]

private lemma hkValueL_hkOfContDiff_ae_aux (hab : a < b) :
    ∀ (k : ℕ) (F : ℝ → ℂ) (hF : ContDiff ℝ (k : ℕ∞) F),
      (hkValueL (intervalOpens a b) k (hkOfContDiff hab k F hF) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo a b)] F
  | 0, F, hF => by
    dsimp only [hkOfContDiff]
    rw [hkValueL_zero_symm_hkZeroEquivLp]
    exact (memLp_continuous_intervalOpens hF.continuous).coeFn_toLp
  | k + 1, F, hF => by
    have hsucc := (contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF
    set hF' : ContDiff ℝ (k : ℕ∞) (deriv F) := hsucc.2.2
    have hdiff : Differentiable ℝ F := hsucc.1
    have hcont' : Continuous (deriv F) := hF'.continuous
    have ih := (ae_restrict_iff' measurableSet_Ioo).mp (hkValueL_hkOfContDiff_ae_aux hab k _ hF')
    rw [hkOfContDiff_succ_def, map_add]
    filter_upwards [Lp.coeFn_add
        (hkValueL (intervalOpens a b) (k + 1) (hkConstIntervalL hab (k + 1) (F a)))
        (hkValueL (intervalOpens a b) (k + 1)
          (leftAntiderivHkL hab k (hkOfContDiff hab k (deriv F) hF'))),
      hkValueL_hkConstIntervalL_ae hab (k + 1) (F a),
      hkValueL_leftAntiderivHkL_ae hab k (hkOfContDiff hab k (deriv F) hF'),
      ae_restrict_mem measurableSet_Ioo] with x hadd hc hant hxI
    rw [hadd, Pi.add_apply, hc, hant]
    have hcongr : ∫ s in a..x, hkValueL (intervalOpens a b) k (hkOfContDiff hab k (deriv F) hF') s =
        ∫ s in a..x, deriv F s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ih] with s hs hsI
      rw [uIoc_of_le hxI.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hdiff s)
      (hcont'.intervalIntegrable a x)]
    abel

/-- Pointwise evaluation of `hkOfContDiff hab k F hF` recovers `iteratedDeriv j F x.1`. -/
@[simp, grind =]
theorem hkIterEvalL_hkOfContDiff (hab : a < b) :
    ∀ {j k : ℕ} (hjk : j < k) (x : Set.Icc a b) (F : ℝ → ℂ) (hF : ContDiff ℝ (k : ℕ∞) F),
      hkIterEvalL hab hjk x (hkOfContDiff hab k F hF) = iteratedDeriv j F x.val
  | 0, k + 1, hk, x, F, hF => by
    have hrep : hkRepL hab hk (hkOfContDiff hab (k + 1) F hF) =
        ⟨fun y ↦ F y.val, hF.continuous.comp continuous_subtypeVal⟩ := by
      rw [hkRepL_eq_iff]
      filter_upwards [hkValueL_hkOfContDiff_ae_aux hab (k + 1) F hF,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht]
      simp [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self htI)]
    rw [hkIterEvalL_def, hkIterRepL_zero, hrep, iteratedDeriv_zero]
    rfl
  | j + 1, k + 1, hjk, x, F, hF => by
    have hF' : ContDiff ℝ (k : ℕ∞) (deriv F) :=
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF).2.2
    rw [hkIterEvalL_succ_apply, hkDerivL_hkOfContDiff,
      hkIterEvalL_hkOfContDiff hab (Nat.lt_of_succ_lt_succ hjk) x (deriv F) hF',
      ← iteratedDeriv_succ']

/-- Almost everywhere on `(a, b)`, `hkIterDerivL` of `hkOfContDiff hab k F hF` agrees with
`iteratedDeriv j F`. -/
theorem hkIterDerivL_hkOfContDiff_ae (hab : a < b) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (F : ℝ → ℂ) (hF : ContDiff ℝ (k : ℕ∞) F),
      (hkIterDerivL (intervalOpens a b) j k hjk (hkOfContDiff hab k F hF) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo a b)] iteratedDeriv j F
  | 0, k, _, F, hF => by
    simpa only [hkIterDerivL_zero, iteratedDeriv_zero] using hkValueL_hkOfContDiff_ae_aux hab k F hF
  | j + 1, k + 1, hjk, F, hF => by
    have hF' : ContDiff ℝ (k : ℕ∞) (deriv F) :=
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF).2.2
    rw [hkIterDerivL_succ_apply, hkDerivL_hkOfContDiff]
    filter_upwards [hkIterDerivL_hkOfContDiff_ae hab (Nat.le_of_succ_le_succ hjk) (deriv F) hF']
      with x hx
    rwa [iteratedDeriv_succ']

/-! ### 2. One-Sided and Clamped Poincaré Inequalities on `(a, b)` -/

/-- **Sharp one-sided first-order Poincaré inequality (vanishing at left endpoint `a`)**:
if `f(a) = 0`, then `‖hkValueL _ k f‖² ≤ ((b - a)² / 2) * ‖hkIterDerivL _ 1 k hk f‖²`. -/
theorem norm_sq_hkValueL_le_of_eval_left_eq_zero (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k)
    (ha : hkIterEvalL hab hk ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖hkValueL (intervalOpens a b) k f‖ ^ 2 ≤
      ((b - a) ^ 2 / 2) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ ^ 2 := by
  let Ω := intervalOpens a b
  let u' := hkIterDerivL Ω 1 k hk f
  let N : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) := (Lp.memLp u').norm.toLp (fun s ↦ ‖u' s‖)
  have hN_norm : ‖N‖ = ‖u'‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u'), ← Lp.norm_def]
  have hpt : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ^ 2 ≤ (x - a) * ‖u'‖ ^ 2 := fun x hx ↦ by
    have hftc := hkIterEvalL_sub_eq_intervalIntegral hab hk
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ⟨x, Set.Ioo_subset_Icc_self hx⟩ f
    rw [ha, sub_zero, hkIterEvalL_def, hkIterRepL_zero] at hftc
    have hsub : Set.Ioc a x ⊆ Set.Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hx.2⟩
    have hfin : ((volume : Measure ℝ).restrict (Ω : Set ℝ)) (Set.Ioc a x) ≠ ⊤ := by
      rw [Measure.restrict_apply measurableSet_Ioc, coe_intervalOpens,
        Set.inter_eq_self_of_subset_left hsub]
      simp [Real.volume_Ioc]
    let ind : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) :=
      indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ)
    have hinner : ⟪ind, N⟫_ℝ = ∫ s in Set.Ioc a x, ‖u' s‖ := by
      rw [L2.inner_indicatorConstLp_one measurableSet_Ioc hfin N,
        Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Set.Ioc a x ∩ (Ω : Set ℝ) = Set.Ioc a x :=
        Set.inter_eq_self_of_subset_left hsub
      rw [hinter]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.memLp u').norm.coeFn_toLp]
        with s hs hsI using hs (hsub hsI)
    have hind_sq : ‖ind‖ ^ 2 = x - a := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
        Set.inter_self, RCLike.ofReal_real_eq_id, id_eq, Measure.real,
        Measure.restrict_apply measurableSet_Ioc,
        show (Ω : Set ℝ) = Set.Ioo a b from rfl,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1.le)]
    have hle1 : ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ≤ ‖ind‖ * ‖N‖ := by
      calc
        ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖
            = ‖∫ s in Set.Ioc a x, u' s‖ := by
          rw [hftc, intervalIntegral.integral_of_le hx.1.le]
        _ ≤ ∫ s in Set.Ioc a x, ‖u' s‖ := norm_integral_le_integral_norm _
        _ = ⟪ind, N⟫_ℝ := hinner.symm
        _ ≤ ‖ind‖ * ‖N‖ := real_inner_le_norm ind N
    calc
      ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ^ 2
          ≤ (‖ind‖ * ‖N‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      _ = (x - a) * ‖u'‖ ^ 2 := by rw [mul_pow, hind_sq, hN_norm]
  rw [← Lp.integral_norm_sq_eq_norm_sq (hkValueL Ω k f)]
  have hae : (fun x ↦ ‖hkValueL Ω k f x‖ ^ 2) ≤ᵐ[(volume : Measure ℝ).restrict Ω]
      fun x ↦ (x - a) * ‖u'‖ ^ 2 := by
    filter_upwards [hkValueL_ae_eq_hkRepL hab hk f, ae_restrict_mem measurableSet_Ioo]
      with x hx hxI
    rw [hx, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hxI)]
    exact hpt x hxI
  have hint_rhs : IntegrableOn (fun x ↦ (x - a) * ‖u'‖ ^ 2) (Set.Ioo a b) volume :=
    (((continuous_id.sub continuous_const).mul continuous_const).continuousOn :
      ContinuousOn (fun x ↦ (x - a) * ‖u'‖ ^ 2) (Set.Icc a b)).integrableOn_compact
      isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
  calc
    ∫ x, ‖hkValueL Ω k f x‖ ^ 2 ∂(volume : Measure ℝ).restrict Ω
        ≤ ∫ x in Set.Ioo a b, (x - a) * ‖u'‖ ^ 2 :=
      integral_mono_ae (Lp.memLp _).norm.integrable_sq hint_rhs hae
    _ = ∫ x in a..b, (x - a) * ‖u'‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    _ = ((b - a) ^ 2 / 2) * ‖u'‖ ^ 2 := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (x - a) x := fun x ↦ by
        have hd := (((hasDerivAt_id x).sub_const a).pow 2).div_const (2 : ℝ)
        simpa [mul_comm] using hd
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          ((continuous_id.sub continuous_const).intervalIntegrable a b)]
      ring

/-- One-sided norm Poincaré inequality at `a`:
`‖hkValueL _ k f‖ ≤ (b - a) * ‖hkIterDerivL _ 1 k hk f‖`. -/
theorem norm_hkValueL_le_of_eval_left_eq_zero (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k)
    (ha : hkIterEvalL hab hk ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖hkValueL (intervalOpens a b) k f‖ ≤
      (b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ := by
  have hsq := norm_sq_hkValueL_le_of_eval_left_eq_zero hab hk f ha
  have hle : ((b - a) ^ 2 / 2) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ ^ 2 ≤
      ((b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (b - a), sq_nonneg ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖]
  have hC : 0 ≤ (b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ :=
    mul_nonneg (sub_pos.mpr hab).le (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero hC (hsq.trans hle)

/-- **Sharp one-sided first-order Poincaré inequality (vanishing at right endpoint `b`)**:
if `f(b) = 0`, then `‖hkValueL _ k f‖² ≤ ((b - a)² / 2) * ‖hkIterDerivL _ 1 k hk f‖²`. -/
theorem norm_sq_hkValueL_le_of_eval_right_eq_zero (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k)
    (hb : hkIterEvalL hab hk ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖hkValueL (intervalOpens a b) k f‖ ^ 2 ≤
      ((b - a) ^ 2 / 2) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ ^ 2 := by
  let Ω := intervalOpens a b
  let u' := hkIterDerivL Ω 1 k hk f
  let N : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) := (Lp.memLp u').norm.toLp (fun s ↦ ‖u' s‖)
  have hN_norm : ‖N‖ = ‖u'‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u'), ← Lp.norm_def]
  have hpt : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ^ 2 ≤ (b - x) * ‖u'‖ ^ 2 := fun x hx ↦ by
    have hftc := hkIterEvalL_sub_eq_intervalIntegral hab hk
      ⟨x, Set.Ioo_subset_Icc_self hx⟩ ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f
    rw [hb, zero_sub, hkIterEvalL_def, hkIterRepL_zero] at hftc
    have hftc' : hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩ = -∫ s in x..b, u' s :=
      neg_eq_iff_eq_neg.mp hftc
    have hsub : Set.Ioo x b ⊆ Set.Ioo a b := fun s hs ↦ ⟨hx.1.trans hs.1, hs.2⟩
    have hfin : ((volume : Measure ℝ).restrict (Ω : Set ℝ)) (Set.Ioo x b) ≠ ⊤ := by
      rw [Measure.restrict_apply measurableSet_Ioo, coe_intervalOpens,
        Set.inter_eq_self_of_subset_left hsub]
      simp [Real.volume_Ioo]
    let ind : Lp ℝ 2 ((volume : Measure ℝ).restrict Ω) :=
      indicatorConstLp 2 measurableSet_Ioo hfin (1 : ℝ)
    have hinner : ⟪ind, N⟫_ℝ = ∫ s in Set.Ioo x b, ‖u' s‖ := by
      rw [L2.inner_indicatorConstLp_one measurableSet_Ioo hfin N,
        Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Set.Ioo x b ∩ (Ω : Set ℝ) = Set.Ioo x b :=
        Set.inter_eq_self_of_subset_left hsub
      rw [hinter]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.memLp u').norm.coeFn_toLp]
        with s hs hsI using hs (hsub hsI)
    have hind_sq : ‖ind‖ ^ 2 = b - x := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
        Set.inter_self, RCLike.ofReal_real_eq_id, id_eq, Measure.real,
        Measure.restrict_apply measurableSet_Ioo,
        show (Ω : Set ℝ) = Set.Ioo a b from rfl,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2.le)]
    have hle1 : ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ≤ ‖ind‖ * ‖N‖ := by
      calc
        ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖
            = ‖∫ s in Set.Ioo x b, u' s‖ := by
          rw [hftc', norm_neg, intervalIntegral.integral_of_le hx.2.le,
            ← restrict_Ioo_eq_restrict_Ioc]
        _ ≤ ∫ s in Set.Ioo x b, ‖u' s‖ := norm_integral_le_integral_norm _
        _ = ⟪ind, N⟫_ℝ := hinner.symm
        _ ≤ ‖ind‖ * ‖N‖ := real_inner_le_norm ind N
    calc
      ‖hkRepL hab hk f ⟨x, Set.Ioo_subset_Icc_self hx⟩‖ ^ 2
          ≤ (‖ind‖ * ‖N‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      _ = (b - x) * ‖u'‖ ^ 2 := by rw [mul_pow, hind_sq, hN_norm]
  rw [← Lp.integral_norm_sq_eq_norm_sq (hkValueL Ω k f)]
  have hae : (fun x ↦ ‖hkValueL Ω k f x‖ ^ 2) ≤ᵐ[(volume : Measure ℝ).restrict Ω]
      fun x ↦ (b - x) * ‖u'‖ ^ 2 := by
    filter_upwards [hkValueL_ae_eq_hkRepL hab hk f, ae_restrict_mem measurableSet_Ioo]
      with x hx hxI
    rw [hx, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hxI)]
    exact hpt x hxI
  have hint_rhs : IntegrableOn (fun x ↦ (b - x) * ‖u'‖ ^ 2) (Set.Ioo a b) volume :=
    (((continuous_const.sub continuous_id).mul continuous_const).continuousOn :
      ContinuousOn (fun x ↦ (b - x) * ‖u'‖ ^ 2) (Set.Icc a b)).integrableOn_compact
      isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
  calc
    ∫ x, ‖hkValueL Ω k f x‖ ^ 2 ∂(volume : Measure ℝ).restrict Ω
        ≤ ∫ x in Set.Ioo a b, (b - x) * ‖u'‖ ^ 2 :=
      integral_mono_ae (Lp.memLp _).norm.integrable_sq hint_rhs hae
    _ = ∫ x in a..b, (b - x) * ‖u'‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    _ = ((b - a) ^ 2 / 2) * ‖u'‖ ^ 2 := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -((b - t) ^ 2 / 2)) (b - x) x := fun x ↦ by
        have hd := ((((hasDerivAt_id x).const_sub b).pow 2).div_const (2 : ℝ)).neg
        convert hd using 1
        · ext t; simp
        · simp only [id_eq, Nat.add_one_sub_one, pow_one]; ring
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          ((continuous_const.sub continuous_id).intervalIntegrable a b)]
      ring

/-- One-sided norm Poincaré inequality at `b`:
`‖hkValueL _ k f‖ ≤ (b - a) * ‖hkIterDerivL _ 1 k hk f‖`. -/
theorem norm_hkValueL_le_of_eval_right_eq_zero (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k)
    (hb : hkIterEvalL hab hk ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖hkValueL (intervalOpens a b) k f‖ ≤
      (b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ := by
  have hsq := norm_sq_hkValueL_le_of_eval_right_eq_zero hab hk f hb
  have hle : ((b - a) ^ 2 / 2) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ ^ 2 ≤
      ((b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (b - a), sq_nonneg ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖]
  have hC : 0 ≤ (b - a) * ‖hkIterDerivL (intervalOpens a b) 1 k hk f‖ :=
    mul_nonneg (sub_pos.mpr hab).le (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero hC (hsq.trans hle)

/-- Explicit positive Poincaré constant `√(1 + (b - a)² / 2 + (b - a)⁴ / 4)` for left-clamped and
right-clamped `H²((a, b); ℂ)` functions. -/
@[expose] def hkClampedPoincareConst (a b : ℝ) : ℝ :=
  Real.sqrt (1 + (b - a) ^ 2 / 2 + (b - a) ^ 4 / 4)

theorem hkClampedPoincareConst_def (a b : ℝ) :
    hkClampedPoincareConst a b = Real.sqrt (1 + (b - a) ^ 2 / 2 + (b - a) ^ 4 / 4) := rfl

theorem hkClampedPoincareConst_pos (a b : ℝ) : 0 < hkClampedPoincareConst a b :=
  Real.sqrt_pos.mpr (by positivity)

theorem hkClampedPoincareConst_sq (a b : ℝ) :
    hkClampedPoincareConst a b ^ 2 = 1 + (b - a) ^ 2 / 2 + (b - a) ^ 4 / 4 :=
  Real.sq_sqrt (by positivity)

/-- **Left-clamped `H²` Poincaré inequality**: if `f(a) = 0` and `f'(a) = 0` for
`f : HkOpen1D (intervalOpens a b) 2`, then
`‖f‖ ≤ hkClampedPoincareConst a b * ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl f‖`. -/
theorem norm_hkOpen1D_two_le_of_clamped_left (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 2)
    (ha0 : hkIterEvalL hab (by omega : 0 < 2) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f = 0)
    (ha1 : hkIterEvalL hab (by omega : 1 < 2) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖f‖ ≤ hkClampedPoincareConst a b * ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl f‖ := by
  let Ω := intervalOpens a b
  have hd1 : ‖hkIterDerivL Ω 1 2 (by omega) f‖ ^ 2 ≤
      ((b - a) ^ 2 / 2) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    simpa only [hkIterDerivL_succ_apply, hkIterDerivL_zero] using
      norm_sq_hkValueL_le_of_eval_left_eq_zero hab le_rfl (hkDerivL Ω 1 f) ha1
  have hd0 : ‖hkValueL Ω 2 f‖ ^ 2 ≤
      ((b - a) ^ 4 / 4) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    have h0 := norm_sq_hkValueL_le_of_eval_left_eq_zero hab (by omega) f ha0
    have hmul := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ (b - a) ^ 2 / 2)
    linarith [show ((b - a) ^ 2 / 2) * (((b - a) ^ 2 / 2) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2) =
      ((b - a) ^ 4 / 4) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 by ring]
  have hsum : ‖f‖ ^ 2 = ‖hkValueL Ω 2 f‖ ^ 2 + ‖hkIterDerivL Ω 1 2 (by omega) f‖ ^ 2 +
      ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    simpa [Fin.sum_univ_three] using norm_sq_hkOpen1D_eq_sum Ω 2 f
  have hsq : ‖f‖ ^ 2 ≤ (hkClampedPoincareConst a b * ‖hkIterDerivL Ω 2 2 le_rfl f‖) ^ 2 := by
    rw [hsum, mul_pow, hkClampedPoincareConst_sq]
    linarith
  have hC : 0 ≤ hkClampedPoincareConst a b * ‖hkIterDerivL Ω 2 2 le_rfl f‖ :=
    mul_nonneg (hkClampedPoincareConst_pos a b).le (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero hC hsq

/-- **Right-clamped `H²` Poincaré inequality**: if `f(b) = 0` and `f'(b) = 0` for
`f : HkOpen1D (intervalOpens a b) 2`, then
`‖f‖ ≤ hkClampedPoincareConst a b * ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl f‖`. -/
theorem norm_hkOpen1D_two_le_of_clamped_right (hab : a < b)
    (f : HkOpen1D (intervalOpens a b) 2)
    (hb0 : hkIterEvalL hab (by omega : 0 < 2) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f = 0)
    (hb1 : hkIterEvalL hab (by omega : 1 < 2) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f = 0) :
    ‖f‖ ≤ hkClampedPoincareConst a b * ‖hkIterDerivL (intervalOpens a b) 2 2 le_rfl f‖ := by
  let Ω := intervalOpens a b
  have hd1 : ‖hkIterDerivL Ω 1 2 (by omega) f‖ ^ 2 ≤
      ((b - a) ^ 2 / 2) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    simpa only [hkIterDerivL_succ_apply, hkIterDerivL_zero] using
      norm_sq_hkValueL_le_of_eval_right_eq_zero hab le_rfl (hkDerivL Ω 1 f) hb1
  have hd0 : ‖hkValueL Ω 2 f‖ ^ 2 ≤
      ((b - a) ^ 4 / 4) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    have h0 := norm_sq_hkValueL_le_of_eval_right_eq_zero hab (by omega) f hb0
    have hmul := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ (b - a) ^ 2 / 2)
    linarith [show ((b - a) ^ 2 / 2) * (((b - a) ^ 2 / 2) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2) =
      ((b - a) ^ 4 / 4) * ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 by ring]
  have hsum : ‖f‖ ^ 2 = ‖hkValueL Ω 2 f‖ ^ 2 + ‖hkIterDerivL Ω 1 2 (by omega) f‖ ^ 2 +
      ‖hkIterDerivL Ω 2 2 le_rfl f‖ ^ 2 := by
    simpa [Fin.sum_univ_three] using norm_sq_hkOpen1D_eq_sum Ω 2 f
  have hsq : ‖f‖ ^ 2 ≤ (hkClampedPoincareConst a b * ‖hkIterDerivL Ω 2 2 le_rfl f‖) ^ 2 := by
    rw [hsum, mul_pow, hkClampedPoincareConst_sq]
    linarith
  have hC : 0 ≤ hkClampedPoincareConst a b * ‖hkIterDerivL Ω 2 2 le_rfl f‖ :=
    mul_nonneg (hkClampedPoincareConst_pos a b).le (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero hC hsq

end IntervalAntiderivPoincare

/-! ### 3. Nontrivial Positive and Negative Witnesses on `(0, 1)` -/

section Witnesses

/-- Clamped quartic polynomial `x ↦ (1 + I) * x^2 * (x - 1)^2` on `ℝ`. -/
@[expose] def complexQuarticPoly (x : ℝ) : ℂ :=
  (1 + Complex.I) * (x : ℂ) ^ 2 * ((x : ℂ) - 1) ^ 2

theorem contDiff_complexQuarticPoly : ContDiff ℝ 4 complexQuarticPoly := by
  have hof : ContDiff ℝ 4 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hpoly : ContDiff ℝ 4 (fun x : ℝ ↦ (1 + Complex.I) * (x : ℂ) ^ 2 * ((x : ℂ) - 1) ^ 2) :=
    ((contDiff_const.mul (hof.pow 2)).mul ((hof.sub contDiff_const).pow 2))
  exact hpoly

/-- Concrete nontrivial complex polynomial witness `x ↦ (1 + I) * x^2 * (x - 1)^2` in
`HkOpen1D (intervalOpens 0 1) 4`. -/
@[expose] def complexQuarticWitness : HkOpen1D (intervalOpens 0 1) 4 :=
  hkOfContDiff zero_lt_one 4 complexQuarticPoly contDiff_complexQuarticPoly

theorem complexQuarticWitness_def :
    complexQuarticWitness =
      hkOfContDiff zero_lt_one 4
        (fun x : ℝ ↦ (1 + Complex.I) * (x : ℂ) ^ 2 * ((x : ℂ) - 1) ^ 2)
        contDiff_complexQuarticPoly := rfl

private lemma hasDerivAt_ofReal_complex (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
  have h := Complex.ofRealCLM.hasDerivAt (x := x)
  change HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x
  exact h

private lemma deriv_complexQuarticPoly :
    deriv complexQuarticPoly =
      fun x : ℝ ↦ (1 + Complex.I) * (4 * (x : ℂ) ^ 3 - 6 * (x : ℂ) ^ 2 + 2 * (x : ℂ)) := by
  ext x
  have h1 := hasDerivAt_ofReal_complex x
  have hpoly : HasDerivAt complexQuarticPoly
      ((1 + Complex.I) * (4 * (x : ℂ) ^ 3 - 6 * (x : ℂ) ^ 2 + 2 * (x : ℂ))) x := by
    unfold complexQuarticPoly
    have hmul := (((h1.pow 2).const_mul (1 + Complex.I)).mul ((h1.sub_const (1 : ℂ)).pow 2))
    convert hmul using 1
    simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  exact hpoly.deriv

theorem complexQuarticWitness_eval_half :
    hkIterEvalL zero_lt_one (by omega : 0 < 4)
      ⟨1 / 2, by constructor <;> norm_num⟩ complexQuarticWitness =
      (1 + Complex.I) / 16 := by
  rw [complexQuarticWitness, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero]
  dsimp [complexQuarticPoly]
  apply Complex.ext <;> norm_num

theorem complexQuarticWitness_ne_zero : complexQuarticWitness ≠ 0 := by
  intro h0
  have hval := complexQuarticWitness_eval_half
  rw [h0, map_zero] at hval
  have hre := congrArg Complex.re hval
  norm_num at hre

theorem complexQuarticWitness_clamped :
    hkIterEvalL zero_lt_one (by omega : 0 < 4) ⟨0, by norm_num⟩ complexQuarticWitness = 0 ∧
    hkIterEvalL zero_lt_one (by omega : 1 < 4) ⟨0, by norm_num⟩ complexQuarticWitness = 0 ∧
    hkIterEvalL zero_lt_one (by omega : 0 < 4) ⟨1, by norm_num⟩ complexQuarticWitness = 0 ∧
    hkIterEvalL zero_lt_one (by omega : 1 < 4) ⟨1, by norm_num⟩ complexQuarticWitness = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [complexQuarticWitness, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero]
    simp [complexQuarticPoly]
  · rw [complexQuarticWitness, hkIterEvalL_hkOfContDiff, iteratedDeriv_one,
      deriv_complexQuarticPoly]
    simp
  · rw [complexQuarticWitness, hkIterEvalL_hkOfContDiff, iteratedDeriv_zero]
    simp [complexQuarticPoly]
  · rw [complexQuarticWitness, hkIterEvalL_hkOfContDiff, iteratedDeriv_one,
      deriv_complexQuarticPoly]
    norm_num

theorem complexQuarticWitness_fourthDeriv_ae :
    (hkIterDerivL (intervalOpens 0 1) 4 4 le_rfl complexQuarticWitness : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo 0 1)] fun _ ↦ 24 * (1 + Complex.I) := by
  have hd2 : deriv (deriv complexQuarticPoly) =
      fun x : ℝ ↦ (1 + Complex.I) * (12 * (x : ℂ) ^ 2 - 12 * (x : ℂ) + 2) := by
    rw [deriv_complexQuarticPoly]
    ext x
    have h1 := hasDerivAt_ofReal_complex x
    have hd : HasDerivAt
        (fun t : ℝ ↦ (1 + Complex.I) * (4 * (t : ℂ) ^ 3 - 6 * (t : ℂ) ^ 2 + 2 * (t : ℂ)))
        ((1 + Complex.I) * (12 * (x : ℂ) ^ 2 - 12 * (x : ℂ) + 2)) x := by
      convert ((((h1.pow 3).const_mul 4).sub ((h1.pow 2).const_mul 6)).add
        (h1.const_mul 2)).const_mul (1 + Complex.I) using 1
      simp only [mul_one]
      ring
    exact hd.deriv
  have hd3 : deriv (deriv (deriv complexQuarticPoly)) =
      fun x : ℝ ↦ (1 + Complex.I) * (24 * (x : ℂ) - 12) := by
    rw [hd2]
    ext x
    have h1 := hasDerivAt_ofReal_complex x
    have hd : HasDerivAt
        (fun t : ℝ ↦ (1 + Complex.I) * (12 * (t : ℂ) ^ 2 - 12 * (t : ℂ) + 2))
        ((1 + Complex.I) * (24 * (x : ℂ) - 12)) x := by
      convert ((((h1.pow 2).const_mul 12).sub (h1.const_mul 12)).add
        (hasDerivAt_const x (2 : ℂ))).const_mul (1 + Complex.I) using 1
      simp only [Nat.add_one_sub_one, pow_one, mul_one, add_zero]
      ring
    exact hd.deriv
  have hd4 : iteratedDeriv 4 complexQuarticPoly = fun _ : ℝ ↦ 24 * (1 + Complex.I) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd3]
    ext x
    have h1 := hasDerivAt_ofReal_complex x
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + Complex.I) * (24 * (t : ℂ) - 12))
        (24 * (1 + Complex.I)) x := by
      convert (((h1.const_mul 24).sub (hasDerivAt_const x (12 : ℂ))).const_mul
        (1 + Complex.I)) using 1
      simp only [mul_one, sub_zero]
      ring
    exact hd.deriv
  rw [← hd4]
  exact hkIterDerivL_hkOfContDiff_ae zero_lt_one le_rfl complexQuarticPoly
    contDiff_complexQuarticPoly

/-- **Step negative witness (`H⁰ \ H¹`)**: the complex step function
`x ↦ if x < 1 / 2 then 0 else 1 + I` lies in `L²((0, 1); ℂ)`, yet does not agree almost
everywhere on `(0, 1)` with `hkValueL (intervalOpens 0 1) 1 f` for any
`f : HkOpen1D (intervalOpens 0 1) 1`. -/
theorem not_exists_hkValueL_one_ae_eq_step :
    MemLp (fun x : ℝ ↦ if x < (1 / 2 : ℝ) then (0 : ℂ) else 1 + Complex.I) 2
        (volume.restrict (Set.Ioo 0 1)) ∧
      ¬ ∃ f : HkOpen1D (intervalOpens 0 1) 1,
        (hkValueL (intervalOpens 0 1) 1 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          fun x : ℝ ↦ if x < (1 / 2 : ℝ) then (0 : ℂ) else 1 + Complex.I := by
  let S : ℝ → ℂ := fun x ↦ if x < (1 / 2 : ℝ) then 0 else 1 + Complex.I
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable S :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    refine Integrable.mono'
      (integrableOn_const (C := (4 : ℝ)) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤))
      (hmeas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [S]
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      norm_num
  · rintro ⟨f, hf⟩
    set w := hkRepL zero_lt_one le_rfl f
    set F : ℝ → ℂ := fun t ↦ w (Set.projIcc 0 1 zero_le_one t)
    have hFcont : Continuous F := w.continuous.comp continuous_projIcc
    have hFS : F =ᵐ[volume.restrict (Set.Ioo 0 1)] S :=
      (hkValueL_ae_eq_hkRepL zero_lt_one le_rfl f).symm.trans hf
    have hEqL : EqOn F (fun _ ↦ (0 : ℂ)) (Set.Ioo 0 (1 / 2)) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        hFcont.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) hFS,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hxI.2 h
    have hEqR : EqOn F (fun _ ↦ 1 + Complex.I) (Set.Ioo (1 / 2) 1) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        hFcont.continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hFS,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hxI.1 (not_lt.mpr h.le)
    have hlimL : Tendsto F (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        exact (hEqL hx).symm
    have hlimR : Tendsto F (𝓝[>] (1 / 2 : ℝ)) (𝓝 (1 + Complex.I)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
        exact (hEqR hx).symm
    have h1 : (0 : ℂ) = F (1 / 2) :=
      tendsto_nhds_unique hlimL (hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 : 1 + Complex.I = F (1 / 2) :=
      tendsto_nhds_unique hlimR (hFcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hre := congrArg Complex.re (h1.trans h2.symm)
    norm_num at hre

/-- **Ramp positive `H¹` witness**: the complex piecewise-linear ramp
`x ↦ (1 + I) * max (1 / 2 - x) 0` arises as `hkValueL (intervalOpens 0 1) 1 f` for an element
`f : HkOpen1D (intervalOpens 0 1) 1`. -/
theorem exists_hkValueL_one_ae_eq_ramp :
    ∃ f : HkOpen1D (intervalOpens 0 1) 1,
      (hkValueL (intervalOpens 0 1) 1 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun x : ℝ ↦ (1 + Complex.I) * ((max (1 / 2 - x) 0 : ℝ) : ℂ) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens (0 : ℝ) 1)) := ⟨by simp⟩
  let g' : ℝ → ℂ := fun x ↦ if x < (1 / 2 : ℝ) then -(1 + Complex.I) else 0
  have hg'_lp : MemLp g' 2 (volume.restrict (intervalOpens 0 1)) := by
    have hmeas : Measurable g' :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    refine Integrable.mono'
      (integrableOn_const (C := (4 : ℝ)) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤))
      (hmeas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [g']
    split_ifs
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_neg, Complex.sq_norm, Complex.normSq_apply]
      norm_num
    · simp
  let d₀ : HkOpen1D (intervalOpens 0 1) 0 :=
    (hkZeroEquivLp (intervalOpens 0 1)).symm (hg'_lp.toLp g')
  let f : HkOpen1D (intervalOpens 0 1) 1 :=
    hkConstIntervalL zero_lt_one 1 ((1 + Complex.I) / 2) +
      leftAntiderivHkL zero_lt_one 0 d₀
  refine ⟨f, ?_⟩
  have hd₀_ae : (hkValueL (intervalOpens 0 1) 0 d₀ : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo 0 1)] g' := by
    rw [show hkValueL (intervalOpens 0 1) 0 d₀ = hg'_lp.toLp g' from
      hkValueL_zero_symm_hkZeroEquivLp _ _]
    exact hg'_lp.coeFn_toLp
  have hI : IntervalIntegrable g' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hg'_lp.integrable one_le_two)
  filter_upwards [Lp.coeFn_add
      (hkValueL (intervalOpens 0 1) 1 (hkConstIntervalL zero_lt_one 1 ((1 + Complex.I) / 2)))
      (hkValueL (intervalOpens 0 1) 1 (leftAntiderivHkL zero_lt_one 0 d₀)),
    hkValueL_hkConstIntervalL_ae zero_lt_one 1 ((1 + Complex.I) / 2),
    hkValueL_leftAntiderivHkL_ae zero_lt_one 0 d₀,
    ae_restrict_mem measurableSet_Ioo] with x hadd hc hant hxI
  change hkValueL (intervalOpens 0 1) 1
      (hkConstIntervalL zero_lt_one 1 ((1 + Complex.I) / 2) +
        leftAntiderivHkL zero_lt_one 0 d₀) x = _
  rw [map_add, hadd, Pi.add_apply, hc, hant]
  have hcongr : ∫ s in (0 : ℝ)..x, hkValueL (intervalOpens 0 1) 0 d₀ s =
      ∫ s in (0 : ℝ)..x, g' s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd₀_ae] with s hs hsI
    rw [uIoc_of_le hxI.1.le] at hsI
    exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩
  rw [hcongr]
  rcases le_or_gt x (1 / 2) with hle | hgt
  · have hleft : ∫ s in (0 : ℝ)..x, g' s = -(1 + Complex.I) * (x : ℂ) := by
      have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) x → g' s = -(1 + Complex.I) := by
        filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
        rw [uIoc_of_le hxI.1.le] at hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne (hs.2.trans hle) hne) h
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const,
        Complex.real_smul, sub_zero]
      ring
    rw [hleft, max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
    push_cast; ring
  · have hx_uIcc : x ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc_of_le hxI.1.le hxI.2.le
    have hhalf_uIcc : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) x :=
      Set.mem_uIcc_of_le (by norm_num) hgt.le
    have hIx : IntervalIntegrable g' volume 0 x :=
      hI.mono_set (uIcc_subset_uIcc left_mem_uIcc hx_uIcc)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIx.mono_set (uIcc_subset_uIcc left_mem_uIcc hhalf_uIcc))
      (hIx.mono_set (uIcc_subset_uIcc hhalf_uIcc right_mem_uIcc))
    have h1 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), g' s = -((1 + Complex.I) / 2) := by
      have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) (1 / 2 : ℝ) → g' s = -(1 + Complex.I) := by
        filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs.2 hne) h
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const,
        Complex.real_smul, sub_zero]
      push_cast; ring
    have h2 : ∫ s in (1 / 2 : ℝ)..x, g' s = 0 := by
      have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc (1 / 2 : ℝ) x → g' s = 0 := by
        filter_upwards with s hs
        rw [uIoc_of_le hgt.le] at hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h.le)
      rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_zero]
    rw [← hsplit, h1, h2, max_eq_right (by linarith : 1 / 2 - x ≤ 0)]
    simp

/-- **Ramp negative `H²` witness (`H¹ \ H²`)**: the complex ramp
`x ↦ (1 + I) * max (1 / 2 - x) 0` does NOT agree almost everywhere on `(0, 1)` with
`hkValueL (intervalOpens 0 1) 2 f` for any `f : HkOpen1D (intervalOpens 0 1) 2`. -/
theorem not_exists_hkValueL_two_ae_eq_ramp :
    ¬ ∃ f : HkOpen1D (intervalOpens 0 1) 2,
      (hkValueL (intervalOpens 0 1) 2 f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun x : ℝ ↦ (1 + Complex.I) * ((max (1 / 2 - x) 0 : ℝ) : ℂ) := by
  rintro ⟨f, hf⟩
  let g : ℝ → ℝ := fun x ↦ max (1 / 2 - x) 0
  have hre : (Wkp.value 2 f.re : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] g := by
    filter_upwards [re_hkValueL_ae (intervalOpens 0 1) 2 f, hf] with x hx1 hx2
    rw [← hx1, hx2]
    simp [g]
  have hg_cont : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hL : Tendsto (deriv g) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (-1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1 / 2)
    have heq : g =ᶠ[𝓝 x] fun t ↦ 1 / 2 - t := by
      filter_upwards [Iio_mem_nhds hx] with t (ht : t < 1 / 2)
      exact max_eq_left (by linarith)
    rw [heq.deriv_eq]
    exact ((hasDerivAt_id x).const_sub (1 / 2 : ℝ)).deriv.symm
  have hR : Tendsto (deriv g) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 / 2 < x)
    have heq : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 1 / 2 < t)
      exact max_eq_right (by linarith)
    rw [heq.deriv_eq, deriv_const]
  exact Wkp.not_exists_value_ae_eq_of_deriv_jump (p := 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hg_cont.continuousOn hg_cont.continuousOn hL hR (by norm_num) ⟨f.re, hre⟩

end Witnesses

end Sobolev

end
