/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Local Sobolev Spaces and Weak-to-AC Regularity on the Real Line

This module develops the one-dimensional local Lebesgue and Sobolev spaces `TauCeti.MemLpLocReal`
(`L^p_{loc}(U)`) and `TauCeti.MemWkpLocReal` (`W^{k,p}_{loc}(U)`) on subsets `U ⊆ ℝ`, together
with whole-line and punctured-line `W^{2,p}` constructors and `W^{1,\infty}_{loc}` calculus:

1. **Local `L^p` membership on `ℝ` (`MemLpLocReal`)**: restriction, a.e. congruence, exponent
   monotonicity, linear and `L^\infty_{loc}` multiplicative closure, inversion/division away from
   zeros, and identification with `LocallyIntegrableOn` at `p = 1`.
2. **Local `W^{k,p}` membership on `ℝ` (`MemWkpLocReal`)**: iterated weak line derivatives on
   `Opens.interior U` with `MemLpLocReal` bounds, linear/exponent/domain stability, smooth `C^k`
   inclusion, and an open-domain `Wkp` constructor `Wkp.exists_two_of_hasWeakLineDerivOn_opens`
   plus punctured-line splitting `{x | x ≠ a} = (-∞, a) ∪ (a, ∞)`.
3. **Weak-to-AC and AC-to-weak bridges on `ℝ`**: equivalence between `MemWkpLocReal p univ 1`
   on continuous functions and local absolute continuity with `L^p_{loc}` classical a.e.
   derivatives, plus `W^{1,\infty}_{loc}(ℝ)` product, reciprocal, quotient, and logarithmic rules,
   and `W^{2,\infty}_{loc}(ℝ)` propagation under `Real.log`.
4. **Nontrivial witnesses**: `|x| ∈ W^{1,\infty}_{loc}(ℝ) \ W^{2,1}_{loc}(ℝ)`,
   `x |x| ∈ W^{2,\infty}_{loc}(ℝ)`, and `1 ∈ W^{2,\infty}_{loc}(ℝ)`.

## Main declarations

* `TauCeti.MemLpLocReal`, `TauCeti.memLpLocReal_def`, `TauCeti.memLpLocReal_iff`,
  `TauCeti.MemLpLocReal.locallyIntegrableOn`, `TauCeti.memLpLocReal_one_iff_locallyIntegrableOn`,
  `TauCeti.MemLpLocReal.mul`, `TauCeti.MemLpLocReal.div_of_continuousOn`,
  `TauCeti.memLpLocReal_univ_iff_forall_Icc`.
* `TauCeti.MemWkpLocReal`, `TauCeti.memWkpLocReal_zero_iff`, `TauCeti.memWkpLocReal_succ_iff`,
  `TauCeti.memWkpLocReal_succ_iff_of_isOpen`,
  `TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn_opens`, `TauCeti.hasWeakLineDerivOn_ne_iff`,
  `TauCeti.memLp_ne_iff`.
* `TauCeti.hasWeakLineDerivOn_top_of_absolutelyContinuousOnInterval`,
  `TauCeti.memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval`,
  `TauCeti.MemWkpLocReal.absolutelyContinuousOnInterval_of_continuous`,
  `TauCeti.MemWkpLocReal.ae_hasDerivAt_of_continuous`,
  `TauCeti.MemWkpLocReal.integral_eq_sub_of_continuous`,
  `TauCeti.MemWkpLocReal.mul_top_one`, `TauCeti.MemWkpLocReal.inv_top_one`,
  `TauCeti.MemWkpLocReal.div_top_one`, `TauCeti.MemWkpLocReal.log_top_one`,
  `TauCeti.memWkpLocReal_two_univ_of_contDiff`, `TauCeti.MemWkpLocReal.log_top_two`.
* `TauCeti.memWkpLocReal_top_one_abs`, `TauCeti.not_memWkpLocReal_one_two_abs`,
  `TauCeti.memWkpLocReal_top_two_id_mul_abs`, `TauCeti.memWkpLocReal_top_two_const_one`.

## References

* Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka, *Two-step minimization approach to
  Sobolev-type inequality with bounded potential in 1D*, arXiv:2311.00708 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace TauCeti

/-! ### Local `L^p` spaces on subsets of `ℝ` -/

section MemLpLocReal

variable {F : Type*} [NormedAddCommGroup F] {p q : ℝ≥0∞} {U V : Set ℝ} {f g : ℝ → F}

/-- Local `L^p` membership on `U ⊆ ℝ`: `f ∈ L^p(K)` for every compact `K ⊆ U`. -/
def MemLpLocReal (p : ℝ≥0∞) (U : Set ℝ) (f : ℝ → F) : Prop :=
  ∀ K : Set ℝ, K ⊆ U → IsCompact K → MemLp f p (volume.restrict K)

/-- Definitional formula for `TauCeti.MemLpLocReal`. -/
theorem memLpLocReal_def (p : ℝ≥0∞) (U : Set ℝ) (f : ℝ → F) :
    MemLpLocReal p U f =
      (∀ K : Set ℝ, K ⊆ U → IsCompact K → MemLp f p (volume.restrict K)) := rfl

/-- Characterization of `TauCeti.MemLpLocReal`. -/
@[simp, grind =]
theorem memLpLocReal_iff : MemLpLocReal p U f ↔
    ∀ K : Set ℝ, K ⊆ U → IsCompact K → MemLp f p (volume.restrict K) := Iff.rfl

/-- Local `L^p` membership restricts to smaller sets. -/
theorem MemLpLocReal.mono_set (hf : MemLpLocReal p U f) (hVU : V ⊆ U) : MemLpLocReal p V f :=
  fun K hK hc ↦ hf K (hK.trans hVU) hc

/-- Almost-everywhere equality on `U` preserves local `L^p` membership. -/
theorem MemLpLocReal.congr_ae (hf : MemLpLocReal p U f)
    (hfg : f =ᵐ[volume.restrict U] g) : MemLpLocReal p U g := fun K hK hc ↦
  (hf K hK hc).ae_eq (ae_mono (Measure.restrict_mono_set volume hK) hfg)

/-- Local `L^p` membership on `U` gives `L^p` membership on any set whose compact closure lies
in `U`. -/
theorem MemLpLocReal.memLp_of_closure_subset (hf : MemLpLocReal p U f)
    (hV : IsCompact (closure V)) (hVU : closure V ⊆ U) : MemLp f p (volume.restrict V) :=
  (hf _ hVU hV).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- The zero function belongs to `MemLpLocReal p U`. -/
theorem memLpLocReal_zero : MemLpLocReal p U (0 : ℝ → F) := fun _ _ _ ↦ MemLp.zero

/-- Addition preserves `MemLpLocReal`. -/
theorem MemLpLocReal.add (hf : MemLpLocReal p U f) (hg : MemLpLocReal p U g) :
    MemLpLocReal p U (f + g) := fun K hK hc ↦ (hf K hK hc).add (hg K hK hc)

/-- Negation preserves `MemLpLocReal`. -/
theorem MemLpLocReal.neg (hf : MemLpLocReal p U f) : MemLpLocReal p U (-f) :=
  fun K hK hc ↦ (hf K hK hc).neg

/-- Subtraction preserves `MemLpLocReal`. -/
theorem MemLpLocReal.sub (hf : MemLpLocReal p U f) (hg : MemLpLocReal p U g) :
    MemLpLocReal p U (f - g) := fun K hK hc ↦ (hf K hK hc).sub (hg K hK hc)

/-- Scalar multiplication preserves `MemLpLocReal`. -/
theorem MemLpLocReal.const_smul [NormedSpace ℝ F] (hf : MemLpLocReal p U f) (c : ℝ) :
    MemLpLocReal p U (c • f) := fun K hK hc ↦ (hf K hK hc).const_smul c

/-- Decreasing the exponent preserves `MemLpLocReal`. -/
theorem MemLpLocReal.mono_exponent (hf : MemLpLocReal p U f) (hqp : q ≤ p) :
    MemLpLocReal q U f := by
  intro K hK hc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (hf K hK hc).mono_exponent hqp

/-- A function continuous on `U` belongs to `MemLpLocReal p U` for every `p`. -/
theorem _root_.ContinuousOn.memLpLocReal (hf : ContinuousOn f U) : MemLpLocReal p U f :=
  fun _K hK hc ↦ (hf.mono hK).memLp_restrict_of_subset_isCompact hc hc.measurableSet subset_rfl p

/-- Constant functions belong to `MemLpLocReal p U` for every `p`. -/
theorem memLpLocReal_const (c : F) : MemLpLocReal p U (fun _ ↦ c) :=
  continuousOn_const.memLpLocReal

/-- Global `L^p(U)` membership implies `MemLpLocReal p U`. -/
theorem _root_.MeasureTheory.MemLp.memLpLocReal (hf : MemLp f p (volume.restrict U)) :
    MemLpLocReal p U f :=
  fun _K hK _ ↦ hf.mono_measure (Measure.restrict_mono hK le_rfl)

/-- A locally `L^p` function on a locally closed set is locally integrable when `1 ≤ p`. -/
theorem MemLpLocReal.locallyIntegrableOn (hf : MemLpLocReal p U f) (hp : 1 ≤ p)
    (hU : IsLocallyClosed U) : LocallyIntegrableOn f U volume :=
  (locallyIntegrableOn_iff hU).2 fun K hK hc ↦
    memLp_one_iff_integrable.1 ((hf.mono_exponent hp) K hK hc)

/-- On a locally closed set `U ⊆ ℝ`, `MemLpLocReal 1 U f` is equivalent to
`LocallyIntegrableOn f U volume`. -/
theorem memLpLocReal_one_iff_locallyIntegrableOn (hU : IsLocallyClosed U) :
    MemLpLocReal 1 U f ↔ LocallyIntegrableOn f U volume :=
  ⟨fun hf ↦ hf.locallyIntegrableOn le_rfl hU,
    fun hf _K hK hc ↦ memLp_one_iff_integrable.2 (hf.integrableOn_compact_subset hK hc)⟩

/-- On `univ`, `MemLpLocReal p univ f` is equivalent to `MemLp f p` on every compact interval
`[a, b]`. -/
theorem memLpLocReal_univ_iff_forall_Icc :
    MemLpLocReal p univ f ↔ ∀ a b : ℝ, a ≤ b → MemLp f p (volume.restrict (Icc a b)) := by
  refine ⟨fun hf a b _ ↦ hf (Icc a b) (subset_univ _) isCompact_Icc, fun h K _ hc ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [MemLp]
  have hK : K ⊆ Icc (sInf K) (sSup K) := fun x hx ↦
    ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  have hle : sInf K ≤ sSup K := by
    obtain ⟨x, hx⟩ := hne
    exact (csInf_le hc.bddBelow hx).trans (le_csSup hc.bddAbove hx)
  exact (h (sInf K) (sSup K) hle).mono_measure (Measure.restrict_mono hK le_rfl)

/-- Product of an `L^\infty_{loc}(U)` function and an `L^p_{loc}(U)` function is in
`L^p_{loc}(U)`. -/
theorem MemLpLocReal.mul {f g : ℝ → ℝ} (hf : MemLpLocReal ⊤ U f) (hg : MemLpLocReal p U g) :
    MemLpLocReal p U (fun x ↦ f x * g x) :=
  fun K hK hc ↦ (hf K hK hc).smul (hg K hK hc)

/-- Product of an `L^p_{loc}(U)` function and an `L^\infty_{loc}(U)` function is in
`L^p_{loc}(U)`. -/
theorem MemLpLocReal.mul_right {f g : ℝ → ℝ} (hf : MemLpLocReal p U f) (hg : MemLpLocReal ⊤ U g) :
    MemLpLocReal p U (fun x ↦ f x * g x) :=
  fun K hK hc ↦ (hg K hK hc).smul (hf K hK hc) |>.ae_eq
    (Eventually.of_forall fun x ↦ mul_comm (g x) (f x))

/-- Quotient of an `L^p_{loc}(U)` function by a continuous nonvanishing function on `U` is in
`L^p_{loc}(U)`. -/
theorem MemLpLocReal.div_of_continuousOn {f g : ℝ → ℝ} (hf : MemLpLocReal p U f)
    (hg : ContinuousOn g U) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    MemLpLocReal p U (fun x ↦ f x / g x) := by
  have hinv : MemLpLocReal ⊤ U (fun x ↦ (g x)⁻¹) := (hg.inv₀ hg0).memLpLocReal
  simpa only [div_eq_mul_inv] using hf.mul_right hinv

end MemLpLocReal

/-! ### Local Sobolev spaces `MemWkpLocReal` on subsets of `ℝ` -/

section MemWkpLocReal

variable {p q : ℝ≥0∞} {U V : Set ℝ} {Ω : Opens ℝ} {k l : ℕ} {f g : ℝ → ℝ}

/-- Local scalar Sobolev space `W^{k,p}_{loc}(U)` on `U ⊆ ℝ`: `f` and its iterated weak line
derivatives up to order `k` on `interior U` lie in `L^p_{loc}(U)`. -/
def MemWkpLocReal (p : ℝ≥0∞) (U : Set ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => MemLpLocReal p U f
  | k + 1, f => MemLpLocReal p U f ∧
      ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume (Opens.interior U) f D 1 ∧ MemWkpLocReal p U k D

/-- At order zero, `MemWkpLocReal p U 0 f` is `MemLpLocReal p U f`. -/
@[simp, grind =]
theorem memWkpLocReal_zero_iff : MemWkpLocReal p U 0 f ↔ MemLpLocReal p U f := Iff.rfl

/-- Successor-order characterization of `MemWkpLocReal`. -/
theorem memWkpLocReal_succ_iff :
    MemWkpLocReal p U (k + 1) f ↔ MemLpLocReal p U f ∧
      ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume (Opens.interior U) f D 1 ∧
        MemWkpLocReal p U k D := Iff.rfl

/-- On an open domain `Ω : Opens ℝ`, the weak derivative in `MemWkpLocReal` is tested on `Ω`. -/
theorem memWkpLocReal_succ_iff_of_isOpen :
    MemWkpLocReal p Ω (k + 1) f ↔ MemLpLocReal p Ω f ∧
      ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume Ω f D 1 ∧ MemWkpLocReal p Ω k D := by
  simp only [memWkpLocReal_succ_iff, Opens.interior_coe]

/-- Every local Sobolev function is locally `L^p`. -/
theorem MemWkpLocReal.memLpLocReal (hf : MemWkpLocReal p U k f) : MemLpLocReal p U f := by
  cases k with
  | zero => exact hf
  | succ _ => exact hf.1

/-- A positive-order local Sobolev function admits a weak derivative on `interior U` in the
preceding order. -/
theorem MemWkpLocReal.exists_weakLineDeriv (hf : MemWkpLocReal p U (k + 1) f) :
    ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume (Opens.interior U) f D 1 ∧
      MemWkpLocReal p U k D := hf.2

/-- On an open domain `Ω`, positive-order local Sobolev membership yields a weak derivative
on `Ω`. -/
theorem MemWkpLocReal.exists_weakLineDeriv_of_isOpen (hf : MemWkpLocReal p Ω (k + 1) f) :
    ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume Ω f D 1 ∧ MemWkpLocReal p Ω k D :=
  (memWkpLocReal_succ_iff_of_isOpen.mp hf).2

private lemma interior_univ_opens : Opens.interior (univ : Set ℝ) = ⊤ :=
  SetLike.coe_injective (by simp)

/-- On `univ`, positive-order local Sobolev membership yields a global weak derivative
`HasWeakLineDerivOn volume ⊤ f D 1`. -/
theorem MemWkpLocReal.exists_weakLineDeriv_univ (hf : MemWkpLocReal p univ (k + 1) f) :
    ∃ D : ℝ → ℝ, HasWeakLineDerivOn volume ⊤ f D 1 ∧ MemWkpLocReal p univ k D := by
  obtain ⟨D, hD, hk⟩ := hf.exists_weakLineDeriv
  rw [interior_univ_opens] at hD
  exact ⟨D, hD, hk⟩

/-- Any weak derivative of a member of `MemWkpLocReal p Ω 1` is locally `L^p` on `Ω`. -/
theorem MemWkpLocReal.memLpLocReal_of_hasWeakLineDerivOn (hf : MemWkpLocReal p Ω 1 f)
    {D : ℝ → ℝ} (hD : HasWeakLineDerivOn volume Ω f D 1) : MemLpLocReal p Ω D := by
  obtain ⟨D', hD', hD'p⟩ := hf.exists_weakLineDeriv_of_isOpen
  exact (memWkpLocReal_zero_iff.1 hD'p).congr_ae (hD'.ae_eq hD)

/-- Restriction to a smaller set preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.mono (hf : MemWkpLocReal p U k f) (hVU : V ⊆ U) :
    MemWkpLocReal p V k f := by
  induction k generalizing f with
  | zero => exact hf.mono_set hVU
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp.mono_set hVU, D, hD.mono (interior_mono hVU), ih hk⟩

/-- Almost-everywhere equality on `U` preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.congr_ae (hf : MemWkpLocReal p U k f)
    (hfg : f =ᵐ[volume.restrict U] g) : MemWkpLocReal p U k g := by
  cases k with
  | zero => exact hf.congr_ae hfg
  | succ k =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp.congr_ae hfg, D,
      hD.congr_ae (ae_mono (Measure.restrict_mono_set volume interior_subset) hfg), hk⟩

/-- Decreasing the exponent preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.mono_exponent (hf : MemWkpLocReal p U k f) (hqp : q ≤ p) :
    MemWkpLocReal q U k f := by
  induction k generalizing f with
  | zero => exact hf.mono_exponent hqp
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp.mono_exponent hqp, D, hD, ih hk⟩

/-- Dropping the top derivative preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.of_succ (hf : MemWkpLocReal p U (k + 1) f) : MemWkpLocReal p U k f := by
  induction k generalizing f with
  | zero => exact hf.1
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp, D, hD, ih hk⟩

/-- Membership at any lower order follows from membership at a higher order. -/
theorem MemWkpLocReal.of_le (hf : MemWkpLocReal p U k f) (hlk : l ≤ k) :
    MemWkpLocReal p U l f := by
  induction hlk with
  | refl => exact hf
  | step _ ih => exact ih hf.of_succ

/-- The zero function belongs to `MemWkpLocReal p U k`. -/
@[simp]
theorem memWkpLocReal_zero_fun : MemWkpLocReal p U k (0 : ℝ → ℝ) := by
  induction k with
  | zero => exact memLpLocReal_zero
  | succ _ ih => exact ⟨memLpLocReal_zero, 0, hasWeakLineDerivOn_zero, ih⟩

/-- Addition preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.add (hf : MemWkpLocReal p U k f) (hg : MemWkpLocReal p U k g) :
    MemWkpLocReal p U k (f + g) := by
  induction k generalizing f g with
  | zero => exact hf.add hg
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    obtain ⟨hq, D', hD', hk'⟩ := hg
    exact ⟨hp.add hq, D + D', hD.add hD', ih hk hk'⟩

/-- Negation preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.neg (hf : MemWkpLocReal p U k f) : MemWkpLocReal p U k (-f) := by
  induction k generalizing f with
  | zero => exact hf.neg
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp.neg, -D, hD.neg, ih hk⟩

/-- Subtraction preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.sub (hf : MemWkpLocReal p U k f) (hg : MemWkpLocReal p U k g) :
    MemWkpLocReal p U k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves `MemWkpLocReal`. -/
theorem MemWkpLocReal.const_smul (hf : MemWkpLocReal p U k f) (c : ℝ) :
    MemWkpLocReal p U k (c • f) := by
  induction k generalizing f with
  | zero => exact hf.const_smul c
  | succ k ih =>
    obtain ⟨hp, D, hD, hk⟩ := hf
    exact ⟨hp.const_smul c, c • D, hD.const_smul c, ih hk⟩

/-- Constant functions belong to `MemWkpLocReal p U k`. -/
@[simp]
theorem memWkpLocReal_const (c : ℝ) : MemWkpLocReal p U k (fun _ ↦ c) := by
  cases k with
  | zero => exact memLpLocReal_const c
  | succ k =>
    exact ⟨memLpLocReal_const c, 0,
      hasWeakLineDerivOn_const (μ := volume) (Ω := Opens.interior U) (v := 1) c,
      memWkpLocReal_zero_fun⟩

/-- A function that is `C^k` on an open neighborhood `Ω ⊇ U` belongs to `MemWkpLocReal p U k`. -/
theorem _root_.ContDiffOn.memWkpLocReal (hf : ContDiffOn ℝ k f (Ω : Set ℝ)) (hU : U ⊆ Ω) :
    MemWkpLocReal p U k f := by
  induction k generalizing f with
  | zero => exact (hf.continuousOn.mono hU).memLpLocReal
  | succ k ih =>
    have hD : ContDiffOn ℝ k (deriv f) (Ω : Set ℝ) :=
      hf.deriv_of_isOpen Ω.isOpen (by simp)
    refine ⟨(hf.continuousOn.mono hU).memLpLocReal, deriv f, ?_, ih hD⟩
    have hweak : HasWeakLineDerivOn volume Ω f (deriv f) 1 := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
        (hD.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦ ?_
      have hdiff : DifferentiableAt ℝ f x :=
        (hf.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact hweak.mono (interior_subset.trans hU)

end MemWkpLocReal

/-! ### Open-domain `W^{2,p}` constructor and punctured-line splitting -/

section OpenConstructors

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Open-domain `W^{2,p}` constructor on `ℝ`.**
Given an arbitrary open set `Ω : Opens ℝ` and `u, u', u'' ∈ L^p(Ω)` with `u' = ∂u` and
`u'' = ∂u'` weakly on `Ω`, there exists `w ∈ W^{2,p}(Ω)` whose value, weak first derivative, and
weak second derivative agree almost everywhere on `Ω` with `u`, `u'`, and `u''`. -/
theorem Wkp.exists_two_of_hasWeakLineDerivOn_opens (Ω : Opens ℝ) {u u' u'' : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict Ω))
    (hu' : MemLp u' p (volume.restrict Ω))
    (hu'' : MemLp u'' p (volume.restrict Ω))
    (hd₁ : HasWeakLineDerivOn volume Ω u u' 1)
    (hd₂ : HasWeakLineDerivOn volume Ω u' u'' 1) :
    ∃ w : Wkp volume Ω p 2,
      Wkp.value 2 w =ᵐ[volume.restrict Ω] u ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict Ω] u' ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict Ω] u'' := by
  have hF₁ : HasWeakFDerivOn volume Ω (hu.toLp u) (fun x ↦ innerSL ℝ (hu'.toLp u' x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd₁.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let w₁ : W1p volume Ω p := W1p.mk (hu.toLp u) (hu'.toLp u') hF₁
  have hw₁_val : W1p.value w₁ = hu.toLp u := W1p.value_mk _ _ _
  have hw₁_grad : W1p.gradient w₁ = hu'.toLp u' := W1p.gradient_mk _ _ _
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let D : Lp (ℝ →L[ℝ] ℝ) p (volume.restrict (Ω : Set ℝ)) :=
    smulOne.compLpL p (volume.restrict (Ω : Set ℝ)) (hu''.toLp u'')
  have hDae : (D : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u'' x) := by
    filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict Ω) (p := p) (hu''.toLp u''),
      hu''.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have hF₂ : HasWeakFDerivOn volume Ω
      (Wkp.iteratedGradient 0 (w₁ : Wkp volume Ω p 1)) D := by
    rw [Wkp.iteratedGradient_zero (w₁ : Wkp volume Ω p 1), hw₁_grad]
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hd₂.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hDae] with x hx
    rw [hx]
    simp [Pi.smul_apply, smul_eq_mul]
  let w : Wkp volume Ω p 2 := Wkp.mk 0 w₁ D hF₂
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [Wkp.value_mk 0 w₁ D hF₂, Wkp.value_one w₁, hw₁_val]
    exact hu.coeFn_toLp
  · rw [Wkp.lowerOrder_mk 0 w₁ D hF₂, hw₁_grad]
    exact hu'.coeFn_toLp
  · rw [Wkp.iteratedGradient_mk 0 w₁ D hF₂]
    filter_upwards [hDae] with x hx
    rw [hx]
    change (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) • u'' x = u'' x
    simp

/-- Punctured-line splitting of weak line derivatives: `u'` is the weak derivative of `u` on
`ℝ \ {a}` if and only if it is the weak derivative on `(-∞, a)` and on `(a, ∞)`. -/
theorem hasWeakLineDerivOn_ne_iff (a : ℝ) {u u' : ℝ → ℝ} :
    HasWeakLineDerivOn volume ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ u u' 1 ↔
      HasWeakLineDerivOn volume ⟨Iio a, isOpen_Iio⟩ u u' 1 ∧
        HasWeakLineDerivOn volume ⟨Ioi a, isOpen_Ioi⟩ u u' 1 := by
  let V : Bool → Opens ℝ := fun b ↦
    if b then ⟨Iio a, isOpen_Iio⟩ else ⟨Ioi a, isOpen_Ioi⟩
  have hsup : (⨆ b : Bool, V b) = ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ := by
    apply SetLike.coe_injective
    ext x
    simp only [Opens.coe_iSup, mem_iUnion, Bool.exists_bool, Opens.coe_mk, Set.mem_ofPred_eq,
      V, ne_iff_lt_or_gt]
    constructor
    · rintro (h | h) <;> [exact Or.inr h; exact Or.inl h]
    · rintro (h | h) <;> [exact Or.inr h; exact Or.inl h]
  rw [← hsup, hasWeakLineDerivOn_iSup_iff]
  exact ⟨fun h ↦ ⟨h true, h false⟩, fun h b ↦ by cases b <;> simp [V, h.1, h.2]⟩

/-- Punctured-line splitting of `L^p` membership: `MemLp f p (volume.restrict {x | x ≠ a})`
is equivalent to `MemLp` on `(-∞, a)` and `(a, ∞)`. -/
theorem memLp_ne_iff {F : Type*} [NormedAddCommGroup F] (a : ℝ) {f : ℝ → F} (p : ℝ≥0∞) :
    MemLp f p (volume.restrict {x : ℝ | x ≠ a}) ↔
      MemLp f p (volume.restrict (Iio a)) ∧ MemLp f p (volume.restrict (Ioi a)) := by
  have hset : {x : ℝ | x ≠ a} = Iio a ∪ Ioi a := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt]
  rw [hset, Measure.restrict_union (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_gt h2 h1)
    measurableSet_Ioi]
  exact ⟨fun h ↦ ⟨h.mono_measure (Measure.le_add_right le_rfl),
    h.mono_measure (Measure.le_add_left le_rfl)⟩, fun h ↦ h.1.add_measure h.2⟩

end OpenConstructors

/-! ### Weak-to-AC bridge on `ℝ` and `W^{1,\infty}_{loc}` calculus -/

section ACBridge

/-- **Whole-line AC-to-weak criterion**: if `f` is absolutely continuous on every compact interval
and has classical derivative `g` almost everywhere with `g` locally integrable on `ℝ`, then `g` is
the weak derivative of `f` on all of `ℝ`. -/
theorem hasWeakLineDerivOn_top_of_absolutelyContinuousOnInterval {f g : ℝ → ℝ}
    (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : LocallyIntegrable g volume) (hderiv : ∀ᵐ t ∂volume, HasDerivAt f (g t) t) :
    HasWeakLineDerivOn volume ⊤ f g 1 := by
  refine hasWeakLineDerivOn_iff_locally.2 fun x _ ↦ ?_
  let V : Opens ℝ := ⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩
  refine ⟨V, ⟨by linarith, by linarith⟩, ?_⟩
  have hle : x - 1 ≤ x + 1 := by linarith
  have hVx : x ∈ Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hg_loc : LocallyIntegrableOn g (Ioo (x - 1) (x + 1)) volume :=
    hg.locallyIntegrableOn _
  refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hg_loc hVx).2 ⟨f x, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : uIcc x t ⊆ uIcc (x - 1) (x + 1) := by
    rw [uIcc_of_le hle]
    exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨ht.1.le, ht.2.le⟩
  have hACxt : AbsolutelyContinuousOnInterval f x t := (hac (x - 1) (x + 1) hle).mono hsub
  have hderiv_xt : ∀ᵐ s, s ∈ uIoc x t → HasDerivAt f (g s) s := by
    filter_upwards [hderiv] with s hs _
    exact hs
  have hint := hACxt.integral_eq_sub_of_ae_hasDerivAt hderiv_xt
  linarith

/-- Sufficient criterion for `MemWkpLocReal p univ 1 f`: local absolute continuity on every
compact interval with a.e. classical derivative `g ∈ L^p_{loc}(ℝ)`. -/
theorem memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : ℝ → ℝ} (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hg : MemLpLocReal p univ g) (hderiv : ∀ᵐ t ∂volume, HasDerivAt f (g t) t) :
    MemWkpLocReal p univ 1 f := by
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    have hcontOn : ContinuousOn f (Icc (x - 1) (x + 1)) := by
      simpa only [uIcc_of_le (by linarith : x - 1 ≤ x + 1)] using
        (hac (x - 1) (x + 1) (by linarith)).continuousOn'
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hg_loc : LocallyIntegrable g volume := by
    rw [← locallyIntegrableOn_univ]
    exact hg.locallyIntegrableOn Fact.out isOpen_univ.isLocallyClosed
  refine ⟨hf_cont.continuousOn.memLpLocReal, g, ?_, hg⟩
  rw [interior_univ_opens]
  exact hasWeakLineDerivOn_top_of_absolutelyContinuousOnInterval hac hg_loc hderiv

/-- A continuous function in `W^{1,p}_{loc}(ℝ)` (`1 ≤ p`) is locally absolutely continuous and
satisfies FTC and `HasDerivAt f (D t) t` almost everywhere for any weak derivative `D`. -/
theorem MemWkpLocReal.absolutelyContinuousOnInterval_of_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f D : ℝ → ℝ} (hf : MemWkpLocReal p univ 1 f) (hf_cont : Continuous f)
    (hD : HasWeakLineDerivOn volume ⊤ f D 1) {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hD_loc : MemLpLocReal p univ D := by
    have hf' : MemWkpLocReal p (⊤ : Opens ℝ) 1 f := hf
    exact hf'.memLpLocReal_of_hasWeakLineDerivOn hD
  have hD_int : IntegrableOn D (Ioo (a - 1) (b + 1)) volume := by
    have hloc : LocallyIntegrableOn D univ volume :=
      hD_loc.locallyIntegrableOn Fact.out isOpen_univ.isLocallyClosed
    exact (hloc.integrableOn_compact_subset (subset_univ _) isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hD_weak : HasWeakLineDerivOn volume ⟨Ioo (a - 1) (b + 1), isOpen_Ioo⟩ f D 1 :=
    hD.mono le_top
  have hAC := hD_weak.absolutelyContinuousOnInterval hD_int hf_cont.continuousOn EventuallyEq.rfl
    (by linarith : a - 1 ≤ b + 1)
  refine hAC.mono ?_
  rw [uIcc_of_le (by linarith : a - 1 ≤ b + 1)]
  exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

/-- Fundamental theorem of calculus on `ℝ` for continuous functions in `W^{1,p}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.integral_eq_sub_of_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f D : ℝ → ℝ} (hf : MemWkpLocReal p univ 1 f) (hf_cont : Continuous f)
    (hD : HasWeakLineDerivOn volume ⊤ f D 1) (a b : ℝ) :
    ∫ t in a..b, D t = f b - f a := by
  have hD_loc : MemLpLocReal p univ D := by
    have hf' : MemWkpLocReal p (⊤ : Opens ℝ) 1 f := hf
    exact hf'.memLpLocReal_of_hasWeakLineDerivOn hD
  let m : ℝ := min a b - 1
  let M : ℝ := max a b + 1
  have hD_int : IntegrableOn D (Ioo m M) volume :=
    ((hD_loc.locallyIntegrableOn Fact.out
      isOpen_univ.isLocallyClosed).integrableOn_compact_subset (subset_univ _)
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hD_weak : HasWeakLineDerivOn volume ⟨Ioo m M, isOpen_Ioo⟩ f D 1 := hD.mono le_top
  exact hD_weak.integral_eq_sub hD_int hf_cont.continuousOn EventuallyEq.rfl
    ⟨by dsimp only [m]; linarith [min_le_left a b], by dsimp only [M]; linarith [le_max_left a b]⟩
    ⟨by dsimp only [m]; linarith [min_le_right a b], by dsimp only [M]; linarith [le_max_right a b]⟩

/-- Almost-everywhere classical differentiability on `ℝ` of a continuous function in
`W^{1,p}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.ae_hasDerivAt_of_continuous {p : ℝ≥0∞}
    {f D : ℝ → ℝ} (_hf : MemWkpLocReal p univ 1 f) (hf_cont : Continuous f)
    (hD : HasWeakLineDerivOn volume ⊤ f D 1) :
    ∀ᵐ t ∂volume, HasDerivAt f (D t) t := by
  have hn : ∀ n : ℕ, ∀ᵐ t ∂volume,
      t ∈ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) → HasDerivAt f (D t) t := fun n ↦ by
    have hle : -(n : ℝ) - 1 ≤ (n : ℝ) + 1 := by linarith
    have hweak : HasWeakLineDerivOn volume ⟨Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1), isOpen_Ioo⟩
        f D 1 := hD.mono le_top
    simpa only [uIoc_of_le hle] using hweak.ae_hasDerivAt hf_cont.continuousOn EventuallyEq.rfl hle
  filter_upwards [ae_all_iff.2 hn] with t ht
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |t|
  have hmem : t ∈ Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    have := abs_lt.1 hn_gt
    exact ⟨by linarith, by linarith⟩
  exact ht n hmem

/-- Almost-everywhere agreement between weak derivative and classical `deriv` for a continuous
function in `W^{1,p}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.ae_eq_deriv_of_continuous {p : ℝ≥0∞}
    {f D : ℝ → ℝ} (hf : MemWkpLocReal p univ 1 f) (hf_cont : Continuous f)
    (hD : HasWeakLineDerivOn volume ⊤ f D 1) :
    D =ᵐ[volume] deriv f := by
  filter_upwards [hf.ae_hasDerivAt_of_continuous hf_cont hD] with t ht
  exact ht.deriv.symm

/-- Every `f ∈ W^{1,p}_{loc}(ℝ)` agrees a.e. on `ℝ` with a continuous representative that
is locally absolutely continuous on every compact interval. -/
theorem MemWkpLocReal.exists_continuous_ae_eq {p : ℝ≥0∞}
    {f : ℝ → ℝ} (hf : MemWkpLocReal p univ 1 f) :
    ∃ g : ℝ → ℝ, Continuous g ∧ f =ᵐ[volume] g ∧ MemWkpLocReal p univ 1 g := by
  obtain ⟨D, hD, hDp⟩ := hf.exists_weakLineDeriv_univ
  obtain ⟨c, hc⟩ := hD.exists_ae_eq_add_intervalIntegral_top 0
  let g : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, D s
  have hD_loc : LocallyIntegrable D volume := by
    rw [← locallyIntegrableOn_univ]
    exact hD.locallyIntegrableOn_deriv
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    have hcontOn : ContinuousOn g (Icc (min 0 x - 1) (max 0 x + 1)) := by
      have hint : IntervalIntegrable D volume (min 0 x - 1) (max 0 x + 1) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le
          (by linarith [(min_le_max : min (0 : ℝ) x ≤ max 0 x)])).2
            (hD_loc.integrableOn_isCompact isCompact_Icc)
      have h0mem : (0 : ℝ) ∈ uIcc (min 0 x - 1) (max 0 x + 1) :=
        Icc_subset_uIcc ⟨by linarith [min_le_left (0 : ℝ) x], by linarith [le_max_left (0 : ℝ) x]⟩
      refine continuousOn_const.add ?_
      exact (continuousOn_primitive_interval' hint h0mem).mono Icc_subset_uIcc
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [min_le_right (0 : ℝ) x])
      (by linarith [le_max_right (0 : ℝ) x]))
  refine ⟨g, hg_cont, hc, ?_⟩
  refine ⟨hg_cont.continuousOn.memLpLocReal, D, ?_, hDp⟩
  rw [interior_univ_opens]
  exact hD.congr_ae (ae_restrict_of_ae hc)

/-- Product of two continuous `W^{1,\infty}_{loc}(ℝ)` functions belongs to `W^{1,\infty}_{loc}(ℝ)`
with weak derivative `f' * g + f * g'`. -/
theorem MemWkpLocReal.mul_top_one {f g : ℝ → ℝ}
    (hf : MemWkpLocReal ⊤ univ 1 f) (hf_cont : Continuous f)
    (hg : MemWkpLocReal ⊤ univ 1 g) (hg_cont : Continuous g) :
    MemWkpLocReal ⊤ univ 1 (fun x ↦ f x * g x) := by
  obtain ⟨f', hf', hf'p⟩ := hf.exists_weakLineDeriv_univ
  obtain ⟨g', hg', hg'p⟩ := hg.exists_weakLineDeriv_univ
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (fun x ↦ f x * g x) a b :=
    fun a b hab ↦
      (hf.absolutelyContinuousOnInterval_of_continuous hf_cont hf' hab).mul
        (hg.absolutelyContinuousOnInterval_of_continuous hg_cont hg' hab)
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt (fun x ↦ f x * g x) (f' t * g t + f t * g' t) t := by
    filter_upwards [hf.ae_hasDerivAt_of_continuous hf_cont hf',
      hg.ae_hasDerivAt_of_continuous hg_cont hg'] with t htf htg
    exact htf.mul htg
  have hprod_lp : MemLpLocReal ⊤ univ (fun x ↦ f' x * g x + f x * g' x) :=
    ((memWkpLocReal_zero_iff.1 hf'p).mul_right hg_cont.continuousOn.memLpLocReal).add
      (hf_cont.continuousOn.memLpLocReal.mul (memWkpLocReal_zero_iff.1 hg'p))
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval hac hprod_lp hderiv

/-- Reciprocal of a nonvanishing continuous `W^{1,\infty}_{loc}(ℝ)` function belongs to
`W^{1,\infty}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.inv_top_one {g : ℝ → ℝ}
    (hg : MemWkpLocReal ⊤ univ 1 g) (hg_cont : Continuous g) (hg0 : ∀ x : ℝ, g x ≠ 0) :
    MemWkpLocReal ⊤ univ 1 (fun x ↦ (g x)⁻¹) := by
  obtain ⟨g', hg', hg'p⟩ := hg.exists_weakLineDeriv_univ
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (fun x ↦ (g x)⁻¹) a b :=
    fun a b hab ↦
      (hg.absolutelyContinuousOnInterval_of_continuous hg_cont hg' hab).inv
        fun t _ ↦ hg0 t
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt (fun x ↦ (g x)⁻¹) (-(g' t) / (g t) ^ 2) t := by
    filter_upwards [hg.ae_hasDerivAt_of_continuous hg_cont hg'] with t htg
    exact htg.inv (hg0 t)
  have hderiv_lp : MemLpLocReal ⊤ univ (fun x ↦ -(g' x) / (g x) ^ 2) :=
    (memWkpLocReal_zero_iff.1 hg'p).neg.div_of_continuousOn (hg_cont.pow 2).continuousOn
      fun x _ ↦ pow_ne_zero 2 (hg0 x)
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval hac hderiv_lp hderiv

/-- Quotient of two continuous `W^{1,\infty}_{loc}(ℝ)` functions with nonvanishing denominator
belongs to `W^{1,\infty}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.div_top_one {f g : ℝ → ℝ}
    (hf : MemWkpLocReal ⊤ univ 1 f) (hf_cont : Continuous f)
    (hg : MemWkpLocReal ⊤ univ 1 g) (hg_cont : Continuous g) (hg0 : ∀ x : ℝ, g x ≠ 0) :
    MemWkpLocReal ⊤ univ 1 (fun x ↦ f x / g x) := by
  simpa only [div_eq_mul_inv] using
    hf.mul_top_one hf_cont (hg.inv_top_one hg_cont hg0) (hg_cont.inv₀ hg0)

/-- Logarithm of a positive continuous `W^{1,\infty}_{loc}(ℝ)` function belongs to
`W^{1,\infty}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.log_top_one {f : ℝ → ℝ}
    (hf : MemWkpLocReal ⊤ univ 1 f) (hf_cont : Continuous f) (hf_pos : ∀ x : ℝ, 0 < f x) :
    MemWkpLocReal ⊤ univ 1 (fun x ↦ Real.log (f x)) := by
  obtain ⟨f', hf', hf'p⟩ := hf.exists_weakLineDeriv_univ
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (fun x ↦ Real.log (f x)) a b :=
    fun a b hab ↦
      (hf.absolutelyContinuousOnInterval_of_continuous hf_cont hf' hab).log
        fun t _ ↦ (hf_pos t).ne'
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt (fun x ↦ Real.log (f x)) (f' t / f t) t := by
    filter_upwards [hf.ae_hasDerivAt_of_continuous hf_cont hf'] with t htf
    exact htf.log (hf_pos t).ne'
  have hderiv_lp : MemLpLocReal ⊤ univ (fun x ↦ f' x / f x) :=
    (memWkpLocReal_zero_iff.1 hf'p).div_of_continuousOn hf_cont.continuousOn
      fun x _ ↦ (hf_pos x).ne'
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval hac hderiv_lp hderiv

/-- Assemble `MemWkpLocReal p univ 2 f` from `ContDiff ℝ 1 f` and
`MemWkpLocReal p univ 1 (deriv f)`. -/
theorem memWkpLocReal_two_univ_of_contDiff {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hdf : MemWkpLocReal p univ 1 (deriv f)) :
    MemWkpLocReal p univ 2 f := by
  have hweak : HasWeakLineDerivOn volume ⊤ f (deriv f) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hf.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((hf.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hf.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  refine ⟨hf.continuous.continuousOn.memLpLocReal, deriv f, ?_, hdf⟩
  rw [interior_univ_opens]
  exact hweak

/-- Logarithm of a positive `C¹` function in `W^{2,\infty}_{loc}(ℝ)` belongs to
`W^{2,\infty}_{loc}(ℝ)`. -/
theorem MemWkpLocReal.log_top_two {f : ℝ → ℝ}
    (hf : MemWkpLocReal ⊤ univ 2 f) (hf_c1 : ContDiff ℝ 1 f) (hf_pos : ∀ x : ℝ, 0 < f x) :
    MemWkpLocReal ⊤ univ 2 (fun x ↦ Real.log (f x)) := by
  obtain ⟨D, hD, hD1⟩ := hf.exists_weakLineDeriv_univ
  have hderiv_weak : HasWeakLineDerivOn volume ⊤ f (deriv f) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hf_c1.continuous.locallyIntegrable.locallyIntegrableOn _)
      ((hf_c1.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hf_c1.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hderiv_w1 : MemWkpLocReal ⊤ univ 1 (deriv f) := by
    refine hD1.congr_ae ?_
    filter_upwards [hD.ae_eq hderiv_weak] with x hx
    exact hx
  have hlog_c1 : ContDiff ℝ 1 (fun x ↦ Real.log (f x)) :=
    hf_c1.log fun x ↦ (hf_pos x).ne'
  have hlog_deriv : deriv (fun x ↦ Real.log (f x)) = fun x ↦ deriv f x / f x := by
    ext x
    exact ((hf_c1.differentiable one_ne_zero x).hasDerivAt.log (hf_pos x).ne').deriv
  refine memWkpLocReal_two_univ_of_contDiff hlog_c1 ?_
  rw [hlog_deriv]
  exact hderiv_w1.div_top_one (hf_c1.continuous_deriv le_rfl) hf.of_succ hf_c1.continuous
    fun x ↦ (hf_pos x).ne'

end ACBridge

/-! ### Nontrivial positive and negative local Sobolev witnesses -/

section Witnesses

/-- **Positive `W^{1,\infty}_{loc}` witness:** `abs : ℝ → ℝ` belongs to
`MemWkpLocReal ⊤ univ 1`. -/
theorem memWkpLocReal_top_one_abs : MemWkpLocReal ⊤ univ 1 (abs : ℝ → ℝ) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
  have hg_lp : MemLpLocReal ⊤ univ g := by
    refine memLpLocReal_univ_iff_forall_Icc.2 fun a b _ ↦ ?_
    have hmeas : Measurable g :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]; split_ifs <;> norm_num
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt (abs : ℝ → ℝ) (g t) t := by
    filter_upwards [volume.ae_ne 0] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hif : g t = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
      rw [hif]
      have hfun : (abs : ℝ → ℝ) =ᶠ[𝓝 t] fun s ↦ -s :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s hs ↦ abs_of_neg hs
      exact (hasDerivAt_id' t).neg.congr_of_eventuallyEq hfun
    · have hif : g t = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h
      rw [hif]
      have hfun : (abs : ℝ → ℝ) =ᶠ[𝓝 t] fun s ↦ s :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ abs_of_pos hs
      exact (hasDerivAt_id' t).congr_of_eventuallyEq hfun
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (abs : ℝ → ℝ) a b :=
    fun a b _ ↦ LipschitzWith.lipschitzOnWith (K := (1 : ℝ≥0))
      (fun x y ↦ by simpa only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] using
        ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub x y)) |>.absolutelyContinuousOnInterval
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval hac hg_lp hderiv

/-- **Negative `W^{2,1}_{loc}` witness:** `abs : ℝ → ℝ` does NOT belong to
`MemWkpLocReal 1 univ 2`, because its weak first derivative jumps from `-1` to `+1` at `0`. -/
theorem not_memWkpLocReal_one_two_abs : ¬ MemWkpLocReal 1 univ 2 (abs : ℝ → ℝ) := by
  intro h
  obtain ⟨D, hD, hD1⟩ := h.exists_weakLineDeriv_univ
  have hae : D =ᵐ[volume] deriv (abs : ℝ → ℝ) :=
    h.of_succ.ae_eq_deriv_of_continuous continuous_abs hD
  obtain ⟨D', hD', _⟩ := hD1.exists_weakLineDeriv_univ
  have hD'_int : IntegrableOn D' (Ioo (-1 : ℝ) 1) volume :=
    ((hD'.locallyIntegrableOn_deriv).integrableOn_compact_subset (subset_univ _)
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨v, hv_cont, hv_ae⟩ :=
    (hD'.mono (Ω' := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) le_top).exists_continuousOn_ae_eq hD'_int
  have hveq : v =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] deriv (abs : ℝ → ℝ) :=
    hv_ae.symm.trans (ae_restrict_of_ae hae)
  have hv_neg : EqOn v (fun _ ↦ (-1 : ℝ)) (Ioo (-1 : ℝ) 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Ioo_right zero_le_one |>.trans Ioo_subset_Icc_self))
      continuousOn_const
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hveq
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hfun : (abs : ℝ → ℝ) =ᶠ[𝓝 x] fun s ↦ -s :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hmem.2) fun s hs ↦ abs_of_neg hs
    rw [hx, ((hasDerivAt_id' x).neg.congr_of_eventuallyEq hfun).deriv]
  have hv_pos : EqOn v (fun _ ↦ (1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0) |>.trans Ioo_subset_Icc_self))
      continuousOn_const
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hveq
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hfun : (abs : ℝ → ℝ) =ᶠ[𝓝 x] fun s ↦ s :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hmem.1) fun s hs ↦ abs_of_pos hs
    rw [hx, ((hasDerivAt_id' x).congr_of_eventuallyEq hfun).deriv]
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv0_cont : ContinuousWithinAt v (Icc (-1 : ℝ) 1) 0 := hv_cont 0 h0_mem
  have hL : Tendsto v (𝓝[<] 0) (𝓝 (-1 : ℝ)) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (by norm_num))
      fun x hx ↦ (hv_neg hx).symm)
  have hR : Tendsto v (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one)
      fun x hx ↦ (hv_pos hx).symm)
  have hL_tend : Tendsto v (𝓝[<] 0) (𝓝 (v 0)) := by
    refine hv0_cont.tendsto.mono_left (le_inf inf_le_left ?_)
    intro s hs
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) fun x hx ↦
      hs ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hR_tend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
    refine hv0_cont.tendsto.mono_left (le_inf inf_le_left ?_)
    intro s hs
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦
      hs ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩
  have hL0 : v 0 = -1 := tendsto_nhds_unique hL_tend hL
  have hR0 : v 0 = 1 := tendsto_nhds_unique hR_tend hR
  linarith

/-- **Positive `W^{2,\infty}_{loc}` witness:** `x ↦ x * |x|` belongs to
`MemWkpLocReal ⊤ univ 2` (despite failing to be `C²` at `0`). -/
theorem memWkpLocReal_top_two_id_mul_abs :
    MemWkpLocReal ⊤ univ 2 (fun x : ℝ ↦ x * |x|) := by
  have hderiv : deriv (fun x : ℝ ↦ x * |x|) = fun x : ℝ ↦ 2 * |x| := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · have hfun : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ -(t ^ 2) := by
        filter_upwards [Iio_mem_nhds h] with t ht
        rw [abs_of_neg ht]; ring
      rw [hfun.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x :=
        ((hasDerivAt_pow 2 x).neg).congr_deriv (by ring)
      rw [hd.deriv, abs_of_neg h]; ring
    · have hd : HasDerivAt (fun t : ℝ ↦ t * |t|) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hslope : (fun t : ℝ ↦ ‖slope (fun s : ℝ ↦ s * |s|) 0 t‖) =ᶠ[𝓝[≠] 0]
            fun t : ℝ ↦ |t| := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
          simp only [slope_def_field, zero_mul, sub_zero, mul_div_cancel_left₀ _ ht,
            Real.norm_eq_abs, abs_abs]
        rw [tendsto_congr' hslope]
        simpa only [abs_zero] using
          ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      rw [hd.deriv, abs_zero, mul_zero]
    · have hfun : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 := by
        filter_upwards [Ioi_mem_nhds h] with t ht
        rw [abs_of_pos ht]; ring
      rw [hfun.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      rw [hd.deriv, abs_of_pos h]
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ x * |x|) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ ?_, by simp, ?_⟩
    · rcases lt_trichotomy x 0 with h | rfl | h
      · have hfun : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ -(t ^ 2) := by
          filter_upwards [Iio_mem_nhds h] with t ht; rw [abs_of_neg ht]; ring
        exact ((hasDerivAt_pow 2 x).neg.differentiableAt.congr_of_eventuallyEq hfun)
      · have hd : HasDerivAt (fun t : ℝ ↦ t * |t|) 0 0 := by
          rw [hasDerivAt_iff_tendsto_slope]
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hslope : (fun t : ℝ ↦ ‖slope (fun s : ℝ ↦ s * |s|) 0 t‖) =ᶠ[𝓝[≠] 0]
              fun t : ℝ ↦ |t| := by
            filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
            simp only [slope_def_field, zero_mul, sub_zero, mul_div_cancel_left₀ _ ht,
              Real.norm_eq_abs, abs_abs]
          rw [tendsto_congr' hslope]
          simpa only [abs_zero] using
            ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        exact hd.differentiableAt
      · have hfun : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 := by
          filter_upwards [Ioi_mem_nhds h] with t ht; rw [abs_of_pos ht]; ring
        exact ((hasDerivAt_pow 2 x).differentiableAt.congr_of_eventuallyEq hfun)
    · rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero, hderiv]
      exact continuous_const.mul continuous_abs
  refine memWkpLocReal_two_univ_of_contDiff hc1 ?_
  rw [hderiv]
  exact memWkpLocReal_top_one_abs.const_smul 2

/-- Constant `1` belongs to `MemWkpLocReal ⊤ univ 2` (despite failing to belong to `L²(ℝ)`). -/
theorem memWkpLocReal_top_two_const_one : MemWkpLocReal ⊤ univ 2 (fun _ : ℝ ↦ (1 : ℝ)) :=
  memWkpLocReal_const 1

end Witnesses

end TauCeti

end
