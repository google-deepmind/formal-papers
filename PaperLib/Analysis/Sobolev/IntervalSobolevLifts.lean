module

public import PaperLib.Analysis.Sobolev.IntervalThirdOrder
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Classical, Test-Function, and Boundary-Jet Lifts into `IntervalH3`

This module constructs elements of the third-order one-dimensional Hilbert Sobolev space
`IntervalH3 a b = W^{3,2}(a, b)` from scalar weak derivatives, classical `C³` regularity,
compactly supported smooth test functions, and prescribed boundary Hermite jets:

1. **Weak-derivative constructor**: assembling `u ∈ IntervalH3 a b` from four `L²(a, b)` functions
   linked by weak line derivatives along `1 : ℝ` (`exists_intervalH3_of_hasWeakLineDerivOn`).
2. **Classical `C³([a, b])` and `C³(ℝ)` constructors**: lifting `ContDiffOn ℝ 3 f (Icc a b)` and
   `ContDiff ℝ 3 f` to `u ∈ IntervalH3 a b` whose continuous representatives `valRepH3L`,
   `derivRepH3L`, and `secondDerivRepH3L` agree pointwise on `[a, b]` with `f`, `f'`, and `f''`,
   while `Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u` agrees almost everywhere on `(a, b)`
   with `f'''` (`exists_intervalH3_of_contDiffOn`, `exists_intervalH3_of_contDiff`).
3. **Test-function lift**: embedding any `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)` into
   `H³(a, b) ∩ H¹₀(a, b)` with vanishing boundary first and second derivatives
   (`exists_intervalH3_of_testFunction`).
4. **Quintic Hermite boundary-jet lift**: constructing `u ∈ H³(a, b) ∩ H¹₀(a, b)` with arbitrary
   prescribed endpoint derivative data `(u'(a), u'(b), u''(a), u''(b)) = (da, db, sa, sb)`
   (`exists_intervalH3_w1p0_boundary_jet`).

## Main declarations

* `IntervalSobolev.exists_intervalH3_of_hasWeakLineDerivOn`: weak-derivative constructor for `H³`.
* `IntervalSobolev.exists_intervalH3_of_contDiffOn`,
  `IntervalSobolev.exists_intervalH3_of_contDiff`: classical `C³` constructors for `H³`.
* `IntervalSobolev.exists_intervalH3_of_testFunction`: test-function lift with vanishing 2-jet.
* `IntervalSobolev.exists_intervalH3_w1p0_boundary_jet`: quintic Hermite boundary-jet lift.

## References

* Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz, *Feedback boundary stabilization for the
  Hirota-Satsuma system with time-delay*, arXiv:2408.15705 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Real Topology
open TauCeti

namespace IntervalSobolev

section ThirdOrderLifts

variable {a b : ℝ}

private lemma innerSL_one_eq_id_lifts : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [RCLike.inner_apply]

/-- **One-dimensional `IntervalH3 a b` constructor from scalar weak derivatives.**
Given `f₀, f₁, f₂, f₃ ∈ L²(a, b)` with `f₁ = ∂f₀`, `f₂ = ∂f₁`, and `f₃ = ∂f₂` weakly on `(a, b)`,
there exists `u ∈ IntervalH3 a b` whose value and weak derivatives up to order `3` agree almost
everywhere on `(a, b)` with `f₀`, `f₁`, `f₂`, and `f₃`. -/
theorem exists_intervalH3_of_hasWeakLineDerivOn {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : MemLp f₀ 2 (volume.restrict (Ioo a b)))
    (h₁ : MemLp f₁ 2 (volume.restrict (Ioo a b)))
    (h₂ : MemLp f₂ 2 (volume.restrict (Ioo a b)))
    (h₃ : MemLp f₃ 2 (volume.restrict (Ioo a b)))
    (hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f₀ f₁ 1)
    (hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f₁ f₂ 1)
    (hd₃ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f₂ f₃ 1) :
    ∃ u : IntervalH3 a b,
      (Wkp.value 3 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f₀ ∧
      (W1p.gradient (Wkp.firstOrder 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f₁ ∧
      (W1p.value (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) : ℝ → ℝ) =ᵐ[volume.restrict
        (Ioo a b)] f₂ ∧
      (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict
        (Ioo a b)] f₃ := by
  let e : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  have he : ∀ i : Unit, e i = (1 : ℝ) :=
    fun i ↦ OrthonormalBasis.singleton_apply (ι := Unit) (𝕜 := ℝ) i
  let u₃ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 0 := h₃.toLp f₃
  obtain ⟨u₂, hu₂_val, hu₂_der⟩ :=
    Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) e (h₂.toLp f₂) 0 (fun _ ↦ u₃)
      fun i ↦ by
        rw [he i, Wkp.value_zero]
        exact (hd₃.congr_ae h₂.coeFn_toLp.symm).congr_ae_deriv h₃.coeFn_toLp.symm
  obtain ⟨u₁, hu₁_val, hu₁_der⟩ :=
    Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) e (h₁.toLp f₁) 1 (fun _ ↦ u₂)
      fun i ↦ by
        rw [he i, hu₂_val]
        exact (hd₂.congr_ae h₁.coeFn_toLp.symm).congr_ae_deriv h₂.coeFn_toLp.symm
  obtain ⟨u, hu_val, hu_der⟩ :=
    Wkp.exists_value_eq_and_lineDerivL_eq_of_forall_hasWeakLineDerivOn
      (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) e (h₀.toLp f₀) 2 (fun _ ↦ u₁)
      fun i ↦ by
        rw [he i, hu₁_val]
        exact (hd₁.congr_ae h₀.coeFn_toLp.symm).congr_ae_deriv h₁.coeFn_toLp.symm
  have hd_u : Wkp.lineDerivL (1 : ℝ) 2 u = u₁ := by simpa only [he ()] using hu_der ()
  have hd_u₁ : Wkp.lineDerivL (1 : ℝ) 1 u₁ = u₂ := by simpa only [he ()] using hu₁_der ()
  have hd_u₂ : Wkp.lineDerivL (1 : ℝ) 0 u₂ = u₃ := by simpa only [he ()] using hu₂_der ()
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [hu_val]
    exact h₀.coeFn_toLp
  · have hgrad : W1p.gradient (Wkp.firstOrder 2 u) = Wkp.value 2 u₁ := by
      rw [← hd_u, Wkp.value_lineDerivL, innerSL_one_eq_id_lifts, ContinuousLinearMap.id_compLp]
    rw [hgrad, hu₁_val]
    exact h₁.coeFn_toLp
  · have h2 : Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u = u₂ := by
      rw [Wkp.iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply, Wkp.iteratedLineDerivL_one]
      change Wkp.lineDerivL (1 : ℝ) 1 (Wkp.lineDerivL (1 : ℝ) 2 u) = u₂
      rw [hd_u, hd_u₁]
    rw [h2, ← Wkp.value_one, hu₂_val]
    exact h₂.coeFn_toLp
  · have h3 : Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u = u₃ := by
      rw [Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Wkp.iteratedLineDerivZeroL_succ, ContinuousLinearMap.comp_apply,
        Wkp.iteratedLineDerivZeroL_one]
      change Wkp.lineDerivL (1 : ℝ) 0 (Wkp.lineDerivL (1 : ℝ) 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) = u₃
      rw [hd_u, hd_u₁, hd_u₂]
    rw [h3]
    exact h₃.coeFn_toLp

/-- **Classical `ContDiffOn ℝ 3` constructor for `IntervalH3 a b`.**
If `a < b` and `f : ℝ → ℝ` is `C³` on `[a, b]`, there exists `u ∈ IntervalH3 a b` whose
continuous representatives `valRepH3L`, `derivRepH3L`, `secondDerivRepH3L` agree pointwise on
`[a, b]` with `f`, `derivWithin f (Icc a b)`, `iteratedDerivWithin 2 f (Icc a b)`, and whose
`Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u` agrees almost everywhere on `(a, b)` with
`iteratedDerivWithin 3 f (Icc a b)`. -/
theorem exists_intervalH3_of_contDiffOn (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∃ u : IntervalH3 a b,
      (∀ x : Icc a b, valRepH3L hab u x = f x) ∧
      (∀ x : Icc a b, derivRepH3L hab u x = derivWithin f (Icc a b) x) ∧
      (∀ x : Icc a b, secondDerivRepH3L hab u x = iteratedDerivWithin 2 f (Icc a b) x) ∧
      (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDerivWithin 3 f (Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let d₀ := iteratedDerivWithin 0 f (Icc a b)
  let d₁ := iteratedDerivWithin 1 f (Icc a b)
  let d₂ := iteratedDerivWithin 2 f (Icc a b)
  let d₃ := iteratedDerivWithin 3 f (Icc a b)
  have hc₀ : ContinuousOn d₀ (Icc a b) := hf.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hc₁ : ContinuousOn d₁ (Icc a b) := hf.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hc₂ : ContinuousOn d₂ (Icc a b) := hf.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hc₃ : ContinuousOn d₃ (Icc a b) := hf.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hm₀ : MemLp d₀ 2 (volume.restrict (Ioo a b)) :=
    hc₀.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₁ : MemLp d₁ 2 (volume.restrict (Ioo a b)) :=
    hc₁.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₂ : MemLp d₂ 2 (volume.restrict (Ioo a b)) :=
    hc₂.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hm₃ : MemLp d₃ 2 (volume.restrict (Ioo a b)) :=
    hc₃.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hw_step : ∀ m : ℕ, (m : ℕ∞ω) < 3 →
      ContinuousOn (iteratedDerivWithin m f (Icc a b)) (Icc a b) →
      ContinuousOn (iteratedDerivWithin (m + 1) f (Icc a b)) (Icc a b) →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (iteratedDerivWithin m f (Icc a b)) (iteratedDerivWithin (m + 1) f (Icc a b)) 1 := by
    intro m hm hcm hcm1
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((hcm.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hcm1.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdiff_w : DifferentiableWithinAt ℝ (iteratedDerivWithin m f (Icc a b)) (Icc a b) x :=
      (hf.differentiableOn_iteratedDerivWithin hm hud) x (Ioo_subset_Icc_self hx)
    have hdiff : DifferentiableAt ℝ (iteratedDerivWithin m f (Icc a b)) x :=
      hdiff_w.differentiableAt hnhds
    have hder : iteratedDerivWithin (m + 1) f (Icc a b) x =
        deriv (iteratedDerivWithin m f (Icc a b)) x := by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hnhds]
    rw [hder]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ d₀ d₁ 1 :=
    hw_step 0 (by norm_num) hc₀ hc₁
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ d₁ d₂ 1 :=
    hw_step 1 (by norm_num) hc₁ hc₂
  have hd₃ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ d₂ d₃ 1 :=
    hw_step 2 (by norm_num) hc₂ hc₃
  obtain ⟨u, hu₀, hu₁, hu₂, hu₃⟩ :=
    exists_intervalH3_of_hasWeakLineDerivOn hm₀ hm₁ hm₂ hm₃ hd₁ hd₂ hd₃
  have hrep_eq : ∀ (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (g : ℝ → ℝ)
      (hg : ContinuousOn g (Icc a b)),
      (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g →
      ∀ x : Icc a b, W1p.intervalRepresentativeL hab v x = g x := by
    intro v g hg hae x
    let gMap : C(Icc a b, ℝ) := ⟨fun y ↦ g y, hg.domRestrict⟩
    have hEq : W1p.intervalRepresentativeL hab v = gMap := by
      apply (W1p.intervalRepresentativeL_eq_iff hab v gMap).2
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
      rfl
    exact congrArg (fun φ : C(Icc a b, ℝ) ↦ φ x) hEq
  refine ⟨u, ?_, ?_, ?_, hu₃⟩
  · intro x
    rw [valRepH3L_def]
    have h := hrep_eq (Wkp.firstOrder 2 u) d₀ hc₀ (by rw [Wkp.value_firstOrder]; exact hu₀) x
    simpa only [d₀, iteratedDerivWithin_zero] using h
  · intro x
    rw [derivRepH3L_def]
    have hval1 : W1p.value (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) =
        W1p.gradient (Wkp.firstOrder 2 u) := by
      rw [Wkp.value_firstOrder 1, Wkp.value_lineDerivL, innerSL_one_eq_id_lifts,
        ContinuousLinearMap.id_compLp]
    have h := hrep_eq (Wkp.firstOrder 1 (Wkp.lineDerivL (1 : ℝ) 2 u)) d₁ hc₁
      (by rw [hval1]; exact hu₁) x
    simpa only [d₁, iteratedDerivWithin_one] using h
  · intro x
    rw [secondDerivRepH3L_def]
    exact hrep_eq (Wkp.iteratedLineDerivL 1 2 (fun _ ↦ (1 : ℝ)) u) d₂ hc₂ hu₂ x

/-- **Classical `ContDiff ℝ 3` constructor for `IntervalH3 a b`.**
If `a < b` and `f : ℝ → ℝ` is `C³` on `ℝ`, there exists `u ∈ IntervalH3 a b` whose continuous
representatives `valRepH3L`, `derivRepH3L`, `secondDerivRepH3L` agree pointwise on `[a, b]` with
`f`, `deriv f`, `iteratedDeriv 2 f`, and whose `Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u`
agrees almost everywhere on `(a, b)` with `iteratedDeriv 3 f`. -/
theorem exists_intervalH3_of_contDiff (hab : a < b) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ∃ u : IntervalH3 a b,
      (∀ x : Icc a b, valRepH3L hab u x = f x) ∧
      (∀ x : Icc a b, derivRepH3L hab u x = deriv f x) ∧
      (∀ x : Icc a b, secondDerivRepH3L hab u x = iteratedDeriv 2 f x) ∧
      (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 3 f := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨u, h0, h1, h2, h3⟩ := exists_intervalH3_of_contDiffOn hab hf.contDiffOn
  refine ⟨u, h0, ?_, ?_, ?_⟩
  · intro x
    rw [h1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num)) x.property,
      iteratedDeriv_one]
  · intro x
    rw [h2 x,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num)) x.property]
  · refine h3.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact iteratedDerivWithin_eq_iteratedDeriv hud hf.contDiffAt (Ioo_subset_Icc_self ht)

/-- **Test-function lift to `IntervalH3 a b ∩ H¹₀(a, b)` with vanishing boundary 2-jet.**
Every compactly supported smooth test function `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)` (`a < b`) lifts
to `u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule`, `u'(a) = u'(b) = 0`,
`u''(a) = u''(b) = 0`, and derivatives agreeing with `φ`, `deriv φ`, `iteratedDeriv 2 φ`,
`iteratedDeriv 3 φ`. -/
theorem exists_intervalH3_of_testFunction (hab : a < b)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∃ u : IntervalH3 a b,
      Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      (∀ x : Icc a b, valRepH3L hab u x = φ x) ∧
      (∀ x : Icc a b, derivRepH3L hab u x = deriv (φ : ℝ → ℝ) x) ∧
      (∀ x : Icc a b, secondDerivRepH3L hab u x = iteratedDeriv 2 (φ : ℝ → ℝ) x) ∧
      (Wkp.iteratedLineDerivZeroL 3 (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDeriv 3 (φ : ℝ → ℝ) ∧
      derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
      secondDerivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      secondDerivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  obtain ⟨u, h0, h1, h2, h3⟩ := exists_intervalH3_of_contDiff hab (φ.contDiff.of_le (by simp))
  have hiter_zero : ∀ k : ℕ, iteratedDeriv k (0 : ℝ → ℝ) = 0 := by
    intro k
    induction k with
    | zero => ext t; simp only [iteratedDeriv_zero, Pi.zero_apply]
    | succ k ih =>
        ext t
        rw [iteratedDeriv_succ, ih]
        exact deriv_const t (0 : ℝ)
  have hout : ∀ t, t ∉ Ioo a b → ∀ k : ℕ, iteratedDeriv k (φ : ℝ → ℝ) t = 0 := by
    intro t ht k
    have hnot : t ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ ht (φ.tsupport_subset hmem)
    have hzero : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    rw [hzero.iteratedDeriv_eq k, hiter_zero k, Pi.zero_apply]
  have ha_not : a ∉ Ioo a b := fun h ↦ h.1.ne rfl
  have hb_not : b ∉ Ioo a b := fun h ↦ h.2.ne rfl
  have hu_w1p0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hab, W1p.intervalTraceL_apply,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rw [← valRepH3L_def, h0 ⟨a, left_mem_Icc.2 hab.le⟩]
      simpa only [iteratedDeriv_zero] using hout a ha_not 0
    · rw [← valRepH3L_def, h0 ⟨b, right_mem_Icc.2 hab.le⟩]
      simpa only [iteratedDeriv_zero] using hout b hb_not 0
  refine ⟨u, hu_w1p0, h0, h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · rw [h1 ⟨a, left_mem_Icc.2 hab.le⟩, ← iteratedDeriv_one]
    exact hout a ha_not 1
  · rw [h1 ⟨b, right_mem_Icc.2 hab.le⟩, ← iteratedDeriv_one]
    exact hout b hb_not 1
  · rw [h2 ⟨a, left_mem_Icc.2 hab.le⟩]
    exact hout a ha_not 2
  · rw [h2 ⟨b, right_mem_Icc.2 hab.le⟩]
    exact hout b hb_not 2

/-- **Quintic Hermite boundary-jet lift in `IntervalH3 a b ∩ H¹₀(a, b)`.**
For `a < b` and arbitrary boundary first and second derivatives `da db sa sb : ℝ`, there exists
`u ∈ IntervalH3 a b` with `Wkp.firstOrder 2 u ∈ w1p0Submodule` (`u(a) = u(b) = 0`) and
`(u'(a), u'(b), u''(a), u''(b)) = (da, db, sa, sb)`. -/
theorem exists_intervalH3_w1p0_boundary_jet (hab : a < b) (da db sa sb : ℝ) :
    ∃ u : IntervalH3 a b,
      Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      derivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = da ∧
      derivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = db ∧
      secondDerivRepH3L hab u ⟨a, left_mem_Icc.2 hab.le⟩ = sa ∧
      secondDerivRepH3L hab u ⟨b, right_mem_Icc.2 hab.le⟩ = sb := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.2 hab
  have hL0 : L ≠ 0 := hL.ne'
  let α : ℝ := L * da
  let β : ℝ := L * db
  let γ : ℝ := L ^ 2 * sa
  let δ : ℝ := L ^ 2 * sb
  let c₂ : ℝ := (1 / 2 : ℝ) * γ + 2 * α + β
  let c₃ : ℝ := (1 / 2 : ℝ) * (δ - γ) - 3 * (α + β)
  let σ : ℝ → ℝ := fun x ↦ (x - a) / L
  let f : ℝ → ℝ := fun x ↦
    α * σ x * (1 - σ x) ^ 2 + β * σ x ^ 2 * (σ x - 1) +
      c₂ * σ x ^ 2 * (1 - σ x) ^ 2 + c₃ * σ x ^ 3 * (1 - σ x) ^ 2
  let f₁ : ℝ → ℝ := fun x ↦
    (α * ((1 - σ x) ^ 2 - 2 * σ x * (1 - σ x)) +
      β * (2 * σ x * (σ x - 1) + σ x ^ 2) +
      c₂ * (2 * σ x * (1 - σ x) ^ 2 - 2 * σ x ^ 2 * (1 - σ x)) +
      c₃ * (3 * σ x ^ 2 * (1 - σ x) ^ 2 - 2 * σ x ^ 3 * (1 - σ x))) / L
  let f₂ : ℝ → ℝ := fun x ↦
    (α * (-4 + 6 * σ x) + β * (-2 + 6 * σ x) +
      c₂ * (2 - 12 * σ x + 12 * σ x ^ 2) +
      c₃ * (6 * σ x - 24 * σ x ^ 2 + 20 * σ x ^ 3)) / L ^ 2
  have hσ_der : ∀ x : ℝ, HasDerivAt σ (1 / L) x := fun x ↦ by
    dsimp only [σ]
    exact ((hasDerivAt_id' x).sub_const a).div_const L
  have hf_der1 : ∀ x : ℝ, HasDerivAt f (f₁ x) x := fun x ↦ by
    have hs := hσ_der x
    have hms : HasDerivAt (fun y ↦ 1 - σ y) (-(1 / L)) x := hs.const_sub 1
    have hsm1 : HasDerivAt (fun y ↦ σ y - 1) (1 / L) x := hs.sub_const 1
    have hs2 : HasDerivAt (fun y ↦ σ y ^ 2) (2 * σ x * (1 / L)) x := by
      convert hs.pow 2 using 1
      push_cast
      ring
    have hs3 : HasDerivAt (fun y ↦ σ y ^ 3) (3 * σ x ^ 2 * (1 / L)) x := by
      convert hs.pow 3 using 1
    have hms2 : HasDerivAt (fun y ↦ (1 - σ y) ^ 2) (-2 * (1 - σ x) * (1 / L)) x := by
      convert hms.pow 2 using 1
      push_cast
      ring
    have ht1 := (hs.const_mul α).mul hms2
    have ht2 := (hs2.const_mul β).mul hsm1
    have ht3 := (hs2.const_mul c₂).mul hms2
    have ht4 := (hs3.const_mul c₃).mul hms2
    convert ((ht1.add ht2).add ht3).add ht4 using 1
    dsimp only [f₁]
    field_simp [hL0]
    ring
  have hf_der2 : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x := fun x ↦ by
    have hs := hσ_der x
    have hs2 : HasDerivAt (fun y ↦ σ y ^ 2) (2 * σ x * (1 / L)) x := by
      convert hs.pow 2 using 1
      push_cast
      ring
    have hs3 : HasDerivAt (fun y ↦ σ y ^ 3) (3 * σ x ^ 2 * (1 / L)) x := by
      convert hs.pow 3 using 1
    have hs4 : HasDerivAt (fun y ↦ σ y ^ 4) (4 * σ x ^ 3 * (1 / L)) x := by
      convert hs.pow 4 using 1
    have hf₁_eq : f₁ = fun y ↦
        (α + (-4 * α - 2 * β + 2 * c₂) * σ y +
          (3 * α + 3 * β - 6 * c₂ + 3 * c₃) * σ y ^ 2 +
          (4 * c₂ - 8 * c₃) * σ y ^ 3 + 5 * c₃ * σ y ^ 4) / L := by
      ext y
      dsimp only [f₁]
      ring
    rw [hf₁_eq]
    have hp1 := hs.const_mul (-4 * α - 2 * β + 2 * c₂)
    have hp2 := hs2.const_mul (3 * α + 3 * β - 6 * c₂ + 3 * c₃)
    have hp3 := hs3.const_mul (4 * c₂ - 8 * c₃)
    have hp4 := hs4.const_mul (5 * c₃)
    have hsum := ((((hasDerivAt_const x α).add hp1).add hp2).add hp3).add hp4
    convert hsum.div_const L using 1
    dsimp only [f₂]
    field_simp [hL0]
    ring
  have hf_contDiff : ContDiff ℝ 3 f := by
    dsimp only [f, σ]
    fun_prop
  obtain ⟨u, h0, h1, h2, -⟩ := exists_intervalH3_of_contDiff hab hf_contDiff
  have hderiv1 : deriv f = f₁ := funext fun x ↦ (hf_der1 x).deriv
  have hderiv2 : iteratedDeriv 2 f = f₂ := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, (hf_der2 x).deriv]
  have hσa : σ a = 0 := by
    dsimp only [σ]
    rw [sub_self, zero_div]
  have hσb : σ b = 1 := by
    dsimp only [σ, L]
    exact div_self hL0
  have hu_w1p0 : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hab, W1p.intervalTraceL_apply,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rw [← valRepH3L_def, h0 ⟨a, left_mem_Icc.2 hab.le⟩]
      dsimp only [f]
      rw [hσa]
      ring
    · rw [← valRepH3L_def, h0 ⟨b, right_mem_Icc.2 hab.le⟩]
      dsimp only [f]
      rw [hσb]
      ring
  refine ⟨u, hu_w1p0, ?_, ?_, ?_, ?_⟩
  · rw [h1 ⟨a, left_mem_Icc.2 hab.le⟩, hderiv1]
    dsimp only [f₁, α]
    rw [hσa]
    field_simp [hL0]
    ring
  · rw [h1 ⟨b, right_mem_Icc.2 hab.le⟩, hderiv1]
    dsimp only [f₁, β]
    rw [hσb]
    field_simp [hL0]
    ring
  · rw [h2 ⟨a, left_mem_Icc.2 hab.le⟩, hderiv2]
    dsimp only [f₂, c₂, α, β, γ]
    rw [hσa]
    field_simp [hL0]
    ring
  · rw [h2 ⟨b, right_mem_Icc.2 hab.le⟩, hderiv2]
    dsimp only [f₂, c₂, c₃, α, β, γ, δ]
    rw [hσb]
    field_simp [hL0]
    ring

end ThirdOrderLifts

end IntervalSobolev

end
