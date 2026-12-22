module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.Analysis.Sobolev.OneDimComplex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded-Interval Compactness, Representatives, FTC, and IBP on `HkOpen1D`

Under standard Lean axioms, this module develops Rellich--Kondrachov compactness, continuous
representatives, pointwise traces, interior classical differentiability, the fundamental theorem of
calculus, and higher-order sesquilinear integration by parts on bounded open intervals
`Sobolev.intervalOpens a b = ⟨Set.Ioo a b, isOpen_Ioo⟩` (`a < b`).

## Main declarations

* `Sobolev.intervalOpens`, `Sobolev.isCompactOperator_hkLowerOrderL`,
  `Sobolev.isCompactOperator_hkValueL`
* `Sobolev.hkRepL`, `Sobolev.hkIterRepL`, `Sobolev.hkIterEvalL`
* `Sobolev.hkIterDerivL_ae_eq_hkIterRepL`, `Sobolev.isInH1Interval_hkIterRepL`,
  `Sobolev.hasDerivAt_hkIterRepL`, `Sobolev.deriv_hkIterRepL_eq`,
  `Sobolev.hkIterEvalL_sub_eq_intervalIntegral`
* `Sobolev.inner_hkIterDerivL_succ_left`, `Sobolev.inner_hkIterDerivL_succ_right`

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### 1. Bounded Open Interval `intervalOpens a b` and Rellich--Kondrachov Compactness -/

/-- The bounded open interval `(a, b) ⊂ ℝ` viewed as an element of `Opens ℝ`. -/
@[expose] def intervalOpens (a b : ℝ) : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩

theorem intervalOpens_def (a b : ℝ) : intervalOpens a b = ⟨Set.Ioo a b, isOpen_Ioo⟩ := rfl

@[simp, grind =]
theorem coe_intervalOpens (a b : ℝ) : ((intervalOpens a b : Opens ℝ) : Set ℝ) = Set.Ioo a b := rfl

@[simp, grind =]
theorem mem_intervalOpens_iff {a b x : ℝ} : x ∈ intervalOpens a b ↔ a < x ∧ x < b := Iff.rfl

section IntervalCalculus

variable {a b : ℝ}

private def reHkIntervalCLM (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 k :=
  LinearMap.mkContinuous
    { toFun := HkOpen1D.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by simp }
    1 fun f ↦ by simpa using HkOpen1D.norm_re_le f

private def imHkIntervalCLM (Ω : Opens ℝ) (k : ℕ) :
    HkOpen1D Ω k →L[ℝ] Wkp (volume : Measure ℝ) Ω 2 k :=
  LinearMap.mkContinuous
    { toFun := HkOpen1D.im
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r f ↦ by simp }
    1 fun f ↦ by simpa using HkOpen1D.norm_im_le f

private def ofReHkIntervalCLM (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] HkOpen1D Ω k :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun r u ↦ by ext <;> simp }
    1 fun u ↦ by
      have hsq : ‖(⟨u, 0⟩ : HkOpen1D Ω k)‖ ^ 2 = ‖u‖ ^ 2 := by simp [HkOpen1D.norm_sq_eq]
      have hR : 0 ≤ (1 : ℝ) * ‖u‖ := by positivity
      exact le_of_pow_le_pow_left₀ two_ne_zero hR (by simpa [one_mul] using hsq.le)

private def ofImHkIntervalCLM (Ω : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] HkOpen1D Ω k :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨0, v⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun r v ↦ by ext <;> simp }
    1 fun v ↦ by
      have hsq : ‖(⟨0, v⟩ : HkOpen1D Ω k)‖ ^ 2 = ‖v‖ ^ 2 := by simp [HkOpen1D.norm_sq_eq]
      have hR : 0 ≤ (1 : ℝ) * ‖v‖ := by positivity
      exact le_of_pow_le_pow_left₀ two_ne_zero hR (by simpa [one_mul] using hsq.le)

/-- **Higher-order Rellich--Kondrachov compactness on `(a, b)`**: for `a < b` and every `k : ℕ`,
`hkLowerOrderL (intervalOpens a b) k` is a compact operator. -/
theorem isCompactOperator_hkLowerOrderL (hab : a < b) (k : ℕ) :
    IsCompactOperator (hkLowerOrderL (intervalOpens a b) k) := by
  let Ω := intervalOpens a b
  have hreal : IsCompactOperator (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) k) :=
    Wkp.isCompactOperator_lowerOrderL_interval ENNReal.ofNat_ne_top hab k
  have hRe : IsCompactOperator
      ((ofReHkIntervalCLM Ω k).comp ((Wkp.lowerOrderL k).comp (reHkIntervalCLM Ω (k + 1)))) :=
    (hreal.comp_clm (reHkIntervalCLM Ω (k + 1))).clm_comp (ofReHkIntervalCLM Ω k)
  have hIm : IsCompactOperator
      ((ofImHkIntervalCLM Ω k).comp ((Wkp.lowerOrderL k).comp (imHkIntervalCLM Ω (k + 1)))) :=
    (hreal.comp_clm (imHkIntervalCLM Ω (k + 1))).clm_comp (ofImHkIntervalCLM Ω k)
  have hsplit : (hkLowerOrderL Ω k : HkOpen1D Ω (k + 1) → HkOpen1D Ω k) =
      ((ofReHkIntervalCLM Ω k).comp ((Wkp.lowerOrderL k).comp (reHkIntervalCLM Ω (k + 1)))) +
        ((ofImHkIntervalCLM Ω k).comp ((Wkp.lowerOrderL k).comp (imHkIntervalCLM Ω (k + 1)))) := by
    funext f
    apply HkOpen1D.ext
    · simp [ofReHkIntervalCLM, ofImHkIntervalCLM, reHkIntervalCLM, imHkIntervalCLM,
        ← Wkp.lowerOrderL_apply]
    · simp [ofReHkIntervalCLM, ofImHkIntervalCLM, reHkIntervalCLM, imHkIntervalCLM,
        ← Wkp.lowerOrderL_apply]
  rw [hsplit]
  exact hRe.add hIm

/-- **Compactness of `hkValueL` on `(a, b)` for `1 ≤ k`**. -/
theorem isCompactOperator_hkValueL (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    IsCompactOperator (hkValueL (intervalOpens a b) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hcomp : hkValueL (intervalOpens a b) (m + 1) =
      (hkValueL (intervalOpens a b) m).comp (hkLowerOrderL (intervalOpens a b) m) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, hkValueL_hkLowerOrderL]
  rw [hcomp]
  exact (isCompactOperator_hkLowerOrderL hab m).clm_comp (hkValueL (intervalOpens a b) m)

/-! ### 2. Continuous Representatives, Traces, `IsInH1Interval`, `HasDerivAt`, FTC, and IBP -/

/-- Continuous linear lower-order truncation `W^{k,2}(Ω) →L[ℝ] W^{1,2}(Ω)` (`1 ≤ k`). -/
@[expose] def wkpLowerOrderLe1L (Ω : Opens ℝ) : {k : ℕ} → 1 ≤ k →
    Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] W1p (volume : Measure ℝ) Ω 2
  | 1, _ => ContinuousLinearMap.id ℝ _
  | k + 2, _ => (wkpLowerOrderLe1L Ω (Nat.succ_pos k)).comp (Wkp.lowerOrderL (k + 1))

private lemma value_wkpLowerOrderLe1L (Ω : Opens ℝ) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (u : Wkp (volume : Measure ℝ) Ω 2 k),
      W1p.value (wkpLowerOrderLe1L Ω hk u) = Wkp.value k u
  | 1, _, u => (Wkp.value_one u).symm
  | k + 2, _, u => by
    rw [wkpLowerOrderLe1L, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply,
      value_wkpLowerOrderLe1L Ω (Nat.succ_pos k), ← Wkp.value_succ]

private lemma gradient_wkpLowerOrderLe1L (Ω : Opens ℝ) :
    ∀ {k : ℕ} (hk : 1 ≤ k) (u : Wkp (volume : Measure ℝ) Ω 2 k),
      W1p.gradient (wkpLowerOrderLe1L Ω hk u) = wkpOpenIterDeriv1D Ω 1 k hk u
  | 1, _, u => by
    change W1p.gradient u = wkpOpenIterDeriv1D Ω 1 1 le_rfl u
    rw [wkpOpenIterDeriv1D_succ_apply, wkpOpenIterDeriv1D_zero_apply, value_wkpOpenDeriv1D,
      Wkp.firstOrder_zero]
  | k + 2, _, u => by
    rw [wkpLowerOrderLe1L, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply,
      gradient_wkpLowerOrderLe1L Ω (Nat.succ_pos k), wkpOpenIterDeriv1D_lowerOrder]

private def liftToContIccCLM {Ω : Opens ℝ} {k : ℕ}
    (R : Wkp (volume : Measure ℝ) Ω 2 k →L[ℝ] C(Set.Icc a b, ℝ)) :
    HkOpen1D Ω k →L[ℂ] C(Set.Icc a b, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ (R f.re x : ℂ) + Complex.I * (R f.im x : ℂ), by fun_prop⟩
      map_add' := fun f g ↦ by
        ext x; simp [map_add]; ring
      map_smul' := fun c f ↦ by
        ext x
        simp only [RingHom.id_apply, ContinuousMap.coe_mk, smul_apply,
          HkOpen1D.smul_re, HkOpen1D.smul_im, map_sub, map_add, map_smul, sub_apply,
          add_apply, smul_eq_mul]
        apply Complex.ext
        · simp
        · simp; ring }
    (2 * ‖R‖) fun f ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
      change ‖(R f.re x : ℂ) + Complex.I * (R f.im x : ℂ)‖ ≤ _
      have htri : ‖(R f.re x : ℂ) + Complex.I * (R f.im x : ℂ)‖ ≤
          ‖R f.re x‖ + ‖R f.im x‖ :=
        (norm_add_le _ _).trans_eq (by simp)
      have h1 : ‖R f.re x‖ ≤ ‖R‖ * ‖f‖ :=
        (ContinuousMap.norm_coe_le_norm (R f.re) x).trans
          ((R.le_opNorm f.re).trans (mul_le_mul_of_nonneg_left f.norm_re_le (norm_nonneg R)))
      have h2 : ‖R f.im x‖ ≤ ‖R‖ * ‖f‖ :=
        (ContinuousMap.norm_coe_le_norm (R f.im) x).trans
          ((R.le_opNorm f.im).trans (mul_le_mul_of_nonneg_left f.norm_im_le (norm_nonneg R)))
      linarith

/-- The bounded `ℂ`-linear continuous-representative operator
`H^k((a, b); ℂ) →L[ℂ] C([a, b], ℂ)` for `1 ≤ k`. -/
def hkRepL (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    HkOpen1D (intervalOpens a b) k →L[ℂ] C(Set.Icc a b, ℂ) :=
  liftToContIccCLM
    ((W1p.intervalRepresentativeL (p := 2) hab).comp
      (wkpLowerOrderLe1L (intervalOpens a b) hk))

theorem hkRepL_def (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k) (x : Set.Icc a b) :
    hkRepL hab hk f x =
      (W1p.intervalRepresentativeL (p := 2) hab
          (wkpLowerOrderLe1L (intervalOpens a b) hk f.re) x : ℂ) +
        Complex.I *
          (W1p.intervalRepresentativeL (p := 2) hab
            (wkpLowerOrderLe1L (intervalOpens a b) hk f.im) x : ℂ) := by
  simp only [hkRepL, liftToContIccCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousMap.coe_mk]
  rfl

theorem hkValueL_ae_eq_hkRepL (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k) :
    (hkValueL (intervalOpens a b) k f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t ↦ hkRepL hab hk f (Set.projIcc a b hab.le t) := by
  have hre := W1p.value_ae_eq_intervalRepresentativeL (p := 2) hab
    (wkpLowerOrderLe1L (intervalOpens a b) hk f.re)
  have him := W1p.value_ae_eq_intervalRepresentativeL (p := 2) hab
    (wkpLowerOrderLe1L (intervalOpens a b) hk f.im)
  change (W1p.value ((wkpLowerOrderLe1L (intervalOpens a b) hk) f.re) : ℝ → ℝ) =ᵐ[_] _ at hre
  change (W1p.value ((wkpLowerOrderLe1L (intervalOpens a b) hk) f.im) : ℝ → ℝ) =ᵐ[_] _ at him
  rw [value_wkpLowerOrderLe1L] at hre him
  filter_upwards [hkValueL_apply_ae (intervalOpens a b) k f, hre, him] with t hval hr hi
  rw [hval]
  rw [hr, hi, hkRepL_def]

/-- Characterization and uniqueness of `hkRepL hab hk f` as the unique continuous function on
`[a, b]` agreeing a.e. on `(a, b)` with `hkValueL (intervalOpens a b) k f`. -/
theorem hkRepL_eq_iff (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (f : HkOpen1D (intervalOpens a b) k) (w : C(Set.Icc a b, ℂ)) :
    hkRepL hab hk f = w ↔
      (hkValueL (intervalOpens a b) k f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun t ↦ w (Set.projIcc a b hab.le t) := by
  refine ⟨fun h ↦ h ▸ hkValueL_ae_eq_hkRepL hab hk f, fun h ↦ ?_⟩
  have hae := (hkValueL_ae_eq_hkRepL hab hk f).symm.trans h
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((hkRepL hab hk f).continuous.comp continuous_projIcc).continuousOn
    (w.continuous.comp continuous_projIcc).continuousOn
  ext t
  simpa only [Set.projIcc_of_mem hab.le t.property] using heq t.property

/-- The bounded `ℂ`-linear continuous representative of the `j`-th spatial derivative
`H^k((a, b); ℂ) →L[ℂ] C([a, b], ℂ)` for `j < k`. -/
@[expose] def hkIterRepL (hab : a < b) : {j k : ℕ} → j < k →
    HkOpen1D (intervalOpens a b) k →L[ℂ] C(Set.Icc a b, ℂ)
  | 0, _, hk => hkRepL hab hk
  | _ + 1, k + 1, hjk =>
    (hkIterRepL hab (Nat.lt_of_succ_lt_succ hjk)).comp (hkDerivL (intervalOpens a b) k)

theorem hkIterRepL_def (hab : a < b) {j k : ℕ} (hjk : j < k) :
    hkIterRepL hab hjk =
      match j, k, hjk with
      | 0, _, hk => hkRepL hab hk
      | _ + 1, k + 1, hjk =>
        (hkIterRepL hab (Nat.lt_of_succ_lt_succ hjk)).comp (hkDerivL (intervalOpens a b) k) := by
  cases j <;> cases k
  · omega
  · rfl
  · omega
  · rfl

@[simp, grind =]
theorem hkIterRepL_zero (hab : a < b) {k : ℕ} (hk : 0 < k) :
    hkIterRepL hab hk = hkRepL hab hk := rfl

@[simp, grind =]
theorem hkIterRepL_succ_apply (hab : a < b) {j k : ℕ} (hjk : j + 1 < k + 1)
    (f : HkOpen1D (intervalOpens a b) (k + 1)) :
    hkIterRepL hab hjk f =
      hkIterRepL hab (Nat.lt_of_succ_lt_succ hjk) (hkDerivL (intervalOpens a b) k f) := rfl

/-- Pointwise evaluation functional `ev_{j,k,x} : H^k((a, b); ℂ) →L[ℂ] ℂ` for `j < k` and
`x : Set.Icc a b`. -/
@[expose] def hkIterEvalL (hab : a < b) {j k : ℕ} (hjk : j < k) (x : Set.Icc a b) :
    HkOpen1D (intervalOpens a b) k →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ x).comp (hkIterRepL hab hjk)

theorem hkIterEvalL_def (hab : a < b) {j k : ℕ} (hjk : j < k) (x : Set.Icc a b)
    (f : HkOpen1D (intervalOpens a b) k) :
    hkIterEvalL hab hjk x f = hkIterRepL hab hjk f x := rfl

theorem hkIterEvalL_succ_apply (hab : a < b) {j k : ℕ} (hjk : j + 1 < k + 1)
    (x : Set.Icc a b) (f : HkOpen1D (intervalOpens a b) (k + 1)) :
    hkIterEvalL hab hjk x f =
      hkIterEvalL hab (Nat.lt_of_succ_lt_succ hjk) x (hkDerivL (intervalOpens a b) k f) := rfl

/-- **(a) Almost-everywhere agreement**: on `(a, b)`, `hkIterDerivL` agrees almost everywhere with
`hkIterRepL`. -/
theorem hkIterDerivL_ae_eq_hkIterRepL (hab : a < b) :
    ∀ {j k : ℕ} (hjk : j < k) (f : HkOpen1D (intervalOpens a b) k),
      (hkIterDerivL (intervalOpens a b) j k (Nat.le_of_lt hjk) f : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo a b)]
        fun t ↦ hkIterRepL hab hjk f (Set.projIcc a b hab.le t)
  | 0, _, hk, f => hkValueL_ae_eq_hkRepL hab hk f
  | j + 1, k + 1, hjk, f => by
    rw [hkIterDerivL_succ_apply]
    exact hkIterDerivL_ae_eq_hkIterRepL hab (Nat.lt_of_succ_lt_succ hjk)
      (hkDerivL (intervalOpens a b) k f)

/-- **(c) Fundamental theorem of calculus on `[a, b]`**: for `j < k` and `x, y : Set.Icc a b`,
`hkIterEvalL hab hjk y f - hkIterEvalL hab hjk x f` equals
`∫ s in x.1..y.1, hkIterDerivL _ (j+1) k hjk f s`. -/
theorem hkIterEvalL_sub_eq_intervalIntegral (hab : a < b) :
    ∀ {j k : ℕ} (hjk : j < k) (x y : Set.Icc a b) (f : HkOpen1D (intervalOpens a b) k),
      hkIterEvalL hab hjk y f - hkIterEvalL hab hjk x f =
        ∫ s in x.val..y.val, hkIterDerivL (intervalOpens a b) (j + 1) k hjk f s
  | 0, k, hk, x, y, f => by
    let uRe := wkpLowerOrderLe1L (intervalOpens a b) hk f.re
    let uIm := wkpLowerOrderLe1L (intervalOpens a b) hk f.im
    have hftcRe := W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hab uRe x y
    have hftcIm := W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hab uIm x y
    change ∫ s in x.val..y.val, (W1p.gradient uRe : ℝ → ℝ) s = _ at hftcRe
    change ∫ s in x.val..y.val, (W1p.gradient uIm : ℝ → ℝ) s = _ at hftcIm
    rw [gradient_wkpLowerOrderLe1L] at hftcRe hftcIm
    have hsub_Icc : uIoc x.val y.val ⊆ Set.Icc a b := fun s hs ↦ by
      rcases le_total x.val y.val with hxy | hyx
      · rw [uIoc_of_le hxy] at hs
        exact ⟨le_trans x.property.1 hs.1.le, le_trans hs.2 y.property.2⟩
      · rw [uIoc_of_ge hyx] at hs
        exact ⟨le_trans y.property.1 hs.1.le, le_trans hs.2 x.property.2⟩
    have hae_raw := (ae_restrict_iff' measurableSet_Ioo).mp
      (hkIterDerivL_apply_ae (intervalOpens a b) 1 k hk f)
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc x.val y.val →
        hkIterDerivL (intervalOpens a b) 1 k hk f s =
          (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.re s : ℂ) +
            Complex.I * (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.im s : ℂ) := by
      filter_upwards [hae_raw, volume.ae_ne a, volume.ae_ne b] with s hs hna hnb hsI
      have hcc := hsub_Icc hsI
      exact hs ⟨lt_of_le_of_ne hcc.1 hna.symm, lt_of_le_of_ne hcc.2 hnb⟩
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens a b)) := ⟨by simp⟩
    have hIntRe_all : IntervalIntegrable
        (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.re : ℝ → ℝ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp _).integrable one_le_two)
    have hIntIm_all : IntervalIntegrable
        (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.im : ℝ → ℝ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp _).integrable one_le_two)
    have hxy_sub : uIcc x.val y.val ⊆ uIcc a b :=
      uIcc_subset_uIcc (Set.mem_uIcc_of_le x.property.1 x.property.2)
          (Set.mem_uIcc_of_le y.property.1 y.property.2)
    have hIntRe : IntervalIntegrable
        (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.re : ℝ → ℝ) volume x.val y.val :=
      hIntRe_all.mono_set hxy_sub
    have hIntIm : IntervalIntegrable
        (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.im : ℝ → ℝ) volume x.val y.val :=
      hIntIm_all.mono_set hxy_sub
    have hIntReC : IntervalIntegrable
        (fun s ↦ (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.re s : ℂ)) volume x.val y.val :=
      ⟨hIntRe.1.ofReal, hIntRe.2.ofReal⟩
    have hIntImC_base : IntervalIntegrable
        (fun s ↦ (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.im s : ℂ)) volume x.val y.val :=
      ⟨hIntIm.1.ofReal, hIntIm.2.ofReal⟩
    have hIntImC : IntervalIntegrable
        (fun s ↦ Complex.I * (wkpOpenIterDeriv1D (intervalOpens a b) 1 k hk f.im s : ℂ))
        volume x.val y.val :=
      hIntImC_base.const_mul Complex.I
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hIntReC hIntImC,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, hftcRe, hftcIm]
    simp only [hkIterEvalL_def, hkIterRepL_zero, hkRepL_def, uRe, uIm]
    push_cast
    ring
  | j + 1, k + 1, hjk, x, y, f =>
    hkIterEvalL_sub_eq_intervalIntegral hab (Nat.lt_of_succ_lt_succ hjk) x y
      (hkDerivL (intervalOpens a b) k f)

/-- **(b.1) `IsInH1Interval` bridge**: the `Set.projIcc a b hab.le` extension of
`hkIterRepL hab hjk f` belongs to `IsInH1Interval a b`. -/
theorem isInH1Interval_hkIterRepL (hab : a < b) {j k : ℕ} (hjk : j < k)
    (f : HkOpen1D (intervalOpens a b) k) :
    IsInH1Interval a b (fun t ↦ hkIterRepL hab hjk f (Set.projIcc a b hab.le t)) := by
  refine isInH1Interval_of_integral_eq_sub
    ((hkIterRepL hab hjk f).continuous.comp continuous_projIcc).continuousOn
    (Lp.memLp (hkIterDerivL (intervalOpens a b) (j + 1) k hjk f)) fun t ht ↦ ?_
  have hftc := hkIterEvalL_sub_eq_intervalIntegral hab hjk
    ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ⟨t, Set.Ioo_subset_Icc_self ht⟩ f
  simpa only [hkIterEvalL_def, Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le),
    Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht)] using hftc.symm

/-- **(b.2) Classical interior differentiability**: when `j + 1 < k`, at every `x ∈ Set.Ioo a b`,
the `projIcc` extension of `hkIterRepL hab hjk f` has classical derivative
`hkIterRepL hab hjk_succ f ⟨x, _⟩`. -/
theorem hasDerivAt_hkIterRepL (hab : a < b) {j k : ℕ} (hjk : j < k) (hjk_succ : j + 1 < k)
    (f : HkOpen1D (intervalOpens a b) k) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ hkIterRepL hab hjk f (Set.projIcc a b hab.le t))
      (hkIterRepL hab hjk_succ f ⟨x, Set.Ioo_subset_Icc_self hx⟩) x := by
  set F : ℝ → ℂ := fun t ↦ hkIterRepL hab hjk f (Set.projIcc a b hab.le t)
  set G : ℝ → ℂ := fun t ↦ hkIterRepL hab hjk_succ f (Set.projIcc a b hab.le t)
  have hGcont : Continuous G :=
    (hkIterRepL hab hjk_succ f).continuous.comp continuous_projIcc
  have hGae := hkIterDerivL_ae_eq_hkIterRepL hab hjk_succ f
  have hprim : HasDerivAt (fun t ↦ F a + ∫ s in a..t, G s) (G x) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hGcont.intervalIntegrable a x)
      (hGcont.stronglyMeasurableAtFilter volume (𝓝 x)) hGcont.continuousAt
    simpa using h1.const_add (F a)
  have hEq : F =ᶠ[𝓝 x] fun t ↦ F a + ∫ s in a..t, G s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hftc := hkIterEvalL_sub_eq_intervalIntegral hab hjk
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ⟨t, Set.Ioo_subset_Icc_self ht⟩ f
    have hint : ∫ s in a..t, hkIterDerivL (intervalOpens a b) (j + 1) k hjk f s =
        ∫ s in a..t, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).mp hGae
      filter_upwards [hae] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    have hFa : F a = hkIterEvalL hab hjk ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f := by
      simp only [F, hkIterEvalL_def, Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le)]
    have hFt : F t = hkIterEvalL hab hjk ⟨t, Set.Ioo_subset_Icc_self ht⟩ f := by
      simp only [F, hkIterEvalL_def, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht)]
    change F t = F a + ∫ s in a..t, G s
    rw [hFt, hFa, ← hint]
    linear_combination hftc
  have hGx : G x = hkIterRepL hab hjk_succ f ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    simp only [G, Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)]
  rw [← hGx]
  exact hprim.congr_of_eventuallyEq hEq

/-- **(b.3) Classical `deriv` formula on `Set.Ioo a b`** when `j + 1 < k`. -/
theorem deriv_hkIterRepL_eq (hab : a < b) {j k : ℕ} (hjk : j < k) (hjk_succ : j + 1 < k)
    (f : HkOpen1D (intervalOpens a b) k) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    deriv (fun t ↦ hkIterRepL hab hjk f (Set.projIcc a b hab.le t)) x =
      hkIterRepL hab hjk_succ f ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
  (hasDerivAt_hkIterRepL hab hjk hjk_succ f hx).deriv

/-- **(d.1) Sesquilinear integration by parts (`j₁ + 1` in the first slot)**:
`⟪D^{j₁+1} f, D^{j₂} g⟫_ℂ` equals boundary terms minus `⟪D^{j₁} f, D^{j₂+1} g⟫_ℂ`. -/
theorem inner_hkIterDerivL_succ_left (hab : a < b) {j₁ k₁ j₂ k₂ : ℕ}
    (hj₁ : j₁ + 1 ≤ k₁) (hj₂ : j₂ + 1 ≤ k₂)
    (f : HkOpen1D (intervalOpens a b) k₁) (g : HkOpen1D (intervalOpens a b) k₂) :
    ⟪hkIterDerivL (intervalOpens a b) (j₁ + 1) k₁ hj₁ f,
        hkIterDerivL (intervalOpens a b) j₂ k₂ (Nat.le_of_succ_le hj₂) g⟫_ℂ =
      star (hkIterEvalL hab hj₁ ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f) *
          hkIterEvalL hab (Nat.lt_of_succ_le hj₂) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ g -
        star (hkIterEvalL hab hj₁ ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f) *
          hkIterEvalL hab (Nat.lt_of_succ_le hj₂) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ g -
        ⟪hkIterDerivL (intervalOpens a b) j₁ k₁ (Nat.le_of_succ_le hj₁) f,
          hkIterDerivL (intervalOpens a b) (j₂ + 1) k₂ hj₂ g⟫_ℂ := by
  set F : ℝ → ℂ := fun t ↦ hkIterRepL hab hj₁ f (Set.projIcc a b hab.le t)
  set G : ℝ → ℂ := fun t ↦ hkIterRepL hab (Nat.lt_of_succ_le hj₂) g (Set.projIcc a b hab.le t)
  have hF : IsInH1Interval a b F := isInH1Interval_hkIterRepL hab hj₁ f
  have hG : IsInH1Interval a b G := isInH1Interval_hkIterRepL hab (Nat.lt_of_succ_le hj₂) g
  have hF0_ae := hkIterDerivL_ae_eq_hkIterRepL hab hj₁ f
  have hG0_ae := hkIterDerivL_ae_eq_hkIterRepL hab (Nat.lt_of_succ_le hj₂) g
  have hF1_ae : (hkIterDerivL (intervalOpens a b) (j₁ + 1) k₁ hj₁ f : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)] deriv F :=
    hF.ae_eq_deriv
      ((hasWeakLineDerivOn_hkIterDerivL (intervalOpens a b) j₁ k₁ hj₁ f).congr_ae hF0_ae)
  have hG1_ae : (hkIterDerivL (intervalOpens a b) (j₂ + 1) k₂ hj₂ g : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo a b)] deriv G :=
    hG.ae_eq_deriv
      ((hasWeakLineDerivOn_hkIterDerivL (intervalOpens a b) j₂ k₂ hj₂ g).congr_ae hG0_ae)
  have hL : ⟪hkIterDerivL (intervalOpens a b) (j₁ + 1) k₁ hj₁ f,
      hkIterDerivL (intervalOpens a b) j₂ k₂ (Nat.le_of_succ_le hj₂) g⟫_ℂ =
      ∫ t in a..b, deriv (fun y ↦ star (F y)) t * star (star (G t)) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hF1_ae, hG0_ae] with t ht1 ht0
    rw [RCLike.inner_apply, ht1, ht0, deriv_star_complex, star_star, Complex.star_def]
    exact mul_comm _ _
  have hR : ⟪hkIterDerivL (intervalOpens a b) j₁ k₁ (Nat.le_of_succ_le hj₁) f,
      hkIterDerivL (intervalOpens a b) (j₂ + 1) k₂ hj₂ g⟫_ℂ =
      ∫ t in a..b, star (F t) * star (deriv (fun y ↦ star (G y)) t) := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hF0_ae, hG1_ae] with t ht0 ht1
    rw [RCLike.inner_apply, ht0, ht1, deriv_star_complex, star_star, Complex.star_def]
    exact mul_comm _ _
  have hibp := integral_deriv_mul_star_eq_sub hab.le hF.star hG.star
  rw [hL, hR, hibp]
  simp only [star_star, F, G, hkIterEvalL_def,
    Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le),
    Set.projIcc_of_mem hab.le (Set.right_mem_Icc.mpr hab.le)]

/-- **(d.2) Symmetric sesquilinear integration by parts (`j₂ + 1` in the second slot)**. -/
theorem inner_hkIterDerivL_succ_right (hab : a < b) {j₁ k₁ j₂ k₂ : ℕ}
    (hj₁ : j₁ + 1 ≤ k₁) (hj₂ : j₂ + 1 ≤ k₂)
    (f : HkOpen1D (intervalOpens a b) k₁) (g : HkOpen1D (intervalOpens a b) k₂) :
    ⟪hkIterDerivL (intervalOpens a b) j₁ k₁ (Nat.le_of_succ_le hj₁) f,
        hkIterDerivL (intervalOpens a b) (j₂ + 1) k₂ hj₂ g⟫_ℂ =
      star (hkIterEvalL hab hj₁ ⟨b, Set.right_mem_Icc.mpr hab.le⟩ f) *
          hkIterEvalL hab (Nat.lt_of_succ_le hj₂) ⟨b, Set.right_mem_Icc.mpr hab.le⟩ g -
        star (hkIterEvalL hab hj₁ ⟨a, Set.left_mem_Icc.mpr hab.le⟩ f) *
          hkIterEvalL hab (Nat.lt_of_succ_le hj₂) ⟨a, Set.left_mem_Icc.mpr hab.le⟩ g -
        ⟪hkIterDerivL (intervalOpens a b) (j₁ + 1) k₁ hj₁ f,
          hkIterDerivL (intervalOpens a b) j₂ k₂ (Nat.le_of_succ_le hj₂) g⟫_ℂ := by
  rw [inner_hkIterDerivL_succ_left hab hj₁ hj₂ f g]
  ring

end IntervalCalculus

end Sobolev

end
