/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.MorseSpacetime.Basic

import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Logic.Relation
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Broken Timelike Curves, Causal Continuity, and the Borde--Sorkin Conjecture

This module develops the broken causal order and causal continuity hierarchy for Morse spacetimes:
* **Morse timelike arcs and piecewise broken curves**: `IsMorseFutureArcOn`, `IsMorsePastArcOn`,
  `IsMorseFutureTimelikePieceOn`, `IsMorsePastTimelikePieceOn`, `morseFuture`, `morsePast`.
* **Smooth local flow and open-cone push-forward**: `exists_mem_nhds_mem_morseFuture`,
  `exists_mem_nhds_mem_morsePast`, and open-cone push-forward along interior timelike arcs.
* **Causal continuity and witnesses**: `IsMorseDistinguishing`, `IsMorseOuterContinuous`,
  `IsMorseApproximating`, `IsMorseReflective`, `IsMorseCausallyContinuous`,
  `not_isMorseOuterContinuous_of_witness`, `isMorseReflective_at_of_isMorseOuterContinuous`,
  and unconditional positive (`(ℝ, id)`) and negative (slit plane) witnesses under standard Lean
  axioms.
* **Borde--Sorkin conjecture**: `BordeSorkinConjecture` (false in general in dimension four).

## Main declarations

* `Lorentzian.IsMorseFutureArcOn`, `Lorentzian.IsMorsePastArcOn`
* `Lorentzian.IsMorseFutureTimelikePieceOn`, `Lorentzian.IsMorsePastTimelikePieceOn`
* `Lorentzian.morseFuture`, `Lorentzian.morsePast`
* `Lorentzian.exists_mem_nhds_mem_morseFuture`, `Lorentzian.exists_mem_nhds_mem_morsePast`
* `Lorentzian.IsMorseDistinguishing`, `Lorentzian.IsMorseOuterContinuous`,
  `Lorentzian.IsMorseApproximating`, `Lorentzian.IsMorseReflective`,
  `Lorentzian.IsMorseCausallyContinuous`
* `Lorentzian.not_isMorseOuterContinuous_of_witness`,
  `Lorentzian.isMorseReflective_at_of_isMorseOuterContinuous`
* `Lorentzian.isMorseCausallyContinuous_real_id`,
  `Lorentzian.not_isMorseOuterContinuous_slitPlane`
* `Lorentzian.BordeSorkinConjecture`

## References

* Lucas Dahinden, Liang Jin, *On the causal discontinuity of Morse spacetimes*, arXiv:2402.16571
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace Lorentzian

open TauCeti TauCeti.Manifold

/-! ### 1. Morse Future and Past Arcs -/

section Arcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A curve `γ` is a **Morse future-timelike arc** on `[a, b]` if `a < b`, `γ` is continuous on
`[a, b]`, `C^∞` with Morse future-timelike velocity on `(a, b)`, and at each regular endpoint `a`
or `b` is `C^∞` within the half-line with one-sided Morse future-timelike velocity. -/
def IsMorseFutureArcOn (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
    (∀ t ∈ Ioo a b, IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
    (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
      IsMorseFutureTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
    (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
      IsMorseFutureTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b))

/-- A curve `γ` is a **Morse past-timelike arc** on `[a, b]` if `a < b`, `γ` is continuous on
`[a, b]`, `C^∞` with Morse past-timelike velocity on `(a, b)`, and at each regular endpoint `a` or
`b` is `C^∞` within the half-line with one-sided Morse past-timelike velocity. -/
def IsMorsePastArcOn (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
    (∀ t ∈ Ioo a b, IsMorsePastTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
    (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
      IsMorsePastTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
    (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
      IsMorsePastTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b))

variable {I}

theorem isMorseFutureArcOn_def (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorseFutureArcOn I f ζ γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
      (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
        IsMorseFutureTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
      (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
        IsMorseFutureTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b)) := by
  rw [IsMorseFutureArcOn]

@[simp, grind =]
theorem isMorseFutureArcOn_iff (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorseFutureArcOn I f ζ γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
      (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
        IsMorseFutureTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
      (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
        IsMorseFutureTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b)) :=
  isMorseFutureArcOn_def f ζ γ a b

theorem isMorsePastArcOn_def (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastArcOn I f ζ γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, IsMorsePastTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
      (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
        IsMorsePastTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
      (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
        IsMorsePastTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b)) := by
  rw [IsMorsePastArcOn]

@[simp, grind =]
theorem isMorsePastArcOn_iff (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastArcOn I f ζ γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, IsMorsePastTimelikeVector I f ζ (γ t) (curveVelocity I γ t)) ∧
      (mvfderiv I f (γ a) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Ici a) a ∧
        IsMorsePastTimelikeVector I f ζ (γ a) (curveVelocityWithin I γ (Ici a) a)) ∧
      (mvfderiv I f (γ b) ≠ 0 → ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ (Iic b) b ∧
        IsMorsePastTimelikeVector I f ζ (γ b) (curveVelocityWithin I γ (Iic b) b)) :=
  isMorsePastArcOn_def f ζ γ a b

theorem IsMorseFutureArcOn.lt {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) : a < b := ((isMorseFutureArcOn_iff f ζ γ a b).1 h).1

theorem IsMorseFutureArcOn.continuousOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) : ContinuousOn γ (Icc a b) :=
  ((isMorseFutureArcOn_iff f ζ γ a b).1 h).2.1

theorem IsMorseFutureArcOn.contMDiffOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) :=
  ((isMorseFutureArcOn_iff f ζ γ a b).1 h).2.2.1

theorem IsMorseFutureArcOn.vel_Ioo {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b t : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) (ht : t ∈ Ioo a b) :
    IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocity I γ t) :=
  ((isMorseFutureArcOn_iff f ζ γ a b).1 h).2.2.2.1 t ht

theorem IsMorsePastArcOn.lt {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) : a < b := ((isMorsePastArcOn_iff f ζ γ a b).1 h).1

theorem IsMorsePastArcOn.continuousOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) : ContinuousOn γ (Icc a b) :=
  ((isMorsePastArcOn_iff f ζ γ a b).1 h).2.1

theorem IsMorsePastArcOn.contMDiffOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo a b) :=
  ((isMorsePastArcOn_iff f ζ γ a b).1 h).2.2.1

theorem isMorsePastArcOn_iff_neg (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastArcOn I f ζ γ a b ↔ IsMorseFutureArcOn I (-f) ζ γ a b := by
  simp only [isMorsePastArcOn_iff, isMorseFutureArcOn_iff, mvfderiv_neg, neg_ne_zero,
    isMorseFutureTimelikeVector_neg_iff]

theorem IsMorseFutureArcOn.of_contMDiffOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b,
      IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocityWithin I γ (Icc a b) t)) :
    IsMorseFutureArcOn I f ζ γ a b := by
  have ha_mem : Icc a b ∈ 𝓝[Ici a] a := mem_of_superset (Ico_mem_nhdsGE hab) Ico_subset_Icc_self
  have hb_mem : Icc a b ∈ 𝓝[Iic b] b := mem_of_superset (Ioc_mem_nhdsLE hab) Ioc_subset_Icc_self
  have hva : curveVelocityWithin I γ (Ici a) a = curveVelocityWithin I γ (Icc a b) a := by
    have hmd := (hγ a (left_mem_Icc.mpr hab.le)).mdifferentiableWithinAt (by simp)
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      (hmd.hasMFDerivWithinAt.mono_of_mem_nhdsWithin ha_mem).mfderivWithin
        (uniqueDiffWithinAt_Ici a).uniqueMDiffWithinAt]
  have hvb : curveVelocityWithin I γ (Iic b) b = curveVelocityWithin I γ (Icc a b) b := by
    have hmd := (hγ b (right_mem_Icc.mpr hab.le)).mdifferentiableWithinAt (by simp)
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      (hmd.hasMFDerivWithinAt.mono_of_mem_nhdsWithin hb_mem).mfderivWithin
        (uniqueDiffWithinAt_Iic b).uniqueMDiffWithinAt]
  rw [isMorseFutureArcOn_iff]
  refine ⟨hab, hγ.continuousOn, hγ.mono Ioo_subset_Icc_self, fun t ht ↦ ?_,
    fun _ ↦ ⟨(hγ a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin ha_mem,
      hva ▸ hvel a (left_mem_Icc.mpr hab.le)⟩,
    fun _ ↦ ⟨(hγ b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hb_mem,
      hvb ▸ hvel b (right_mem_Icc.mpr hab.le)⟩⟩
  simpa only [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] using
    hvel t (Ioo_subset_Icc_self ht)

theorem IsMorsePastArcOn.of_contMDiffOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b,
      IsMorsePastTimelikeVector I f ζ (γ t) (curveVelocityWithin I γ (Icc a b) t)) :
    IsMorsePastArcOn I f ζ γ a b :=
  (isMorsePastArcOn_iff_neg f ζ γ a b).2 <| IsMorseFutureArcOn.of_contMDiffOn hab hγ fun t ht ↦
    (isMorseFutureTimelikeVector_neg_iff f ζ (γ t) _).2 (hvel t ht)

private theorem isMorseFutureTimelikeVector_curveVelocityWithin_congr
    {f : M → ℝ} {ζ : ℝ} {γ δ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hev : δ =ᶠ[𝓝[s] t] γ) (ht : δ t = γ t)
    (h : IsMorseFutureTimelikeVector I f ζ (γ t) (curveVelocityWithin I γ s t)) :
    IsMorseFutureTimelikeVector I f ζ (δ t) (curveVelocityWithin I δ s t) := by
  have hl : curveVelocityLiftWithin I δ s t = curveVelocityLiftWithin I γ s t :=
    hev.curveVelocityLiftWithin_eq ht
  have hp : ∀ {p q : TangentBundle I M}, p = q →
      IsMorseFutureTimelikeVector I f ζ p.proj p.snd →
        IsMorseFutureTimelikeVector I f ζ q.proj q.snd := by rintro p _ rfl h'; exact h'
  have h' : IsMorseFutureTimelikeVector I f ζ (curveVelocityLiftWithin I γ s t).proj
      (curveVelocityLiftWithin I γ s t).snd := by
    rw [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd]; exact h
  have h'' : IsMorseFutureTimelikeVector I f ζ (curveVelocityLiftWithin I δ s t).proj
      (curveVelocityLiftWithin I δ s t).snd := hp hl.symm h'
  rwa [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd] at h''

theorem IsMorseFutureArcOn.congr {f : M → ℝ} {ζ : ℝ} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) (hEq : EqOn δ γ (Icc a b)) :
    IsMorseFutureArcOn I f ζ δ a b := by
  rw [isMorseFutureArcOn_iff] at h ⊢
  rcases h with ⟨hab, hcont, hsm, hvel, ha, hb⟩
  have hda : δ a = γ a := hEq (left_mem_Icc.mpr hab.le)
  have hdb : δ b = γ b := hEq (right_mem_Icc.mpr hab.le)
  have hev_a : δ =ᶠ[𝓝[Ici a] a] γ := Filter.eventuallyEq_of_mem
    (mem_of_superset (Ico_mem_nhdsGE hab) Ico_subset_Icc_self) hEq
  have hev_b : δ =ᶠ[𝓝[Iic b] b] γ := Filter.eventuallyEq_of_mem
    (mem_of_superset (Ioc_mem_nhdsLE hab) Ioc_subset_Icc_self) hEq
  refine ⟨hab, hcont.congr hEq, hsm.congr fun t ht ↦ hEq (Ioo_subset_Icc_self ht),
    fun t ht ↦ ?_, fun hfa ↦ ?_, fun hfb ↦ ?_⟩
  · have hev_t : δ =ᶠ[𝓝 t] γ := Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hEq
    have hcon := isMorseFutureTimelikeVector_curveVelocityWithin_congr
      (f := f) (ζ := ζ) (s := Set.univ) (by simpa) (hEq (Ioo_subset_Icc_self ht))
      (by simpa only [curveVelocityWithin_univ] using hvel t ht)
    simpa only [curveVelocityWithin_univ] using hcon
  · obtain ⟨hca, hva⟩ := ha (hda ▸ hfa)
    exact ⟨hca.congr_of_eventuallyEq hev_a hda,
      isMorseFutureTimelikeVector_curveVelocityWithin_congr hev_a hda hva⟩
  · obtain ⟨hcb, hvb⟩ := hb (hdb ▸ hfb)
    exact ⟨hcb.congr_of_eventuallyEq hev_b hdb,
      isMorseFutureTimelikeVector_curveVelocityWithin_congr hev_b hdb hvb⟩

theorem IsMorsePastArcOn.congr {f : M → ℝ} {ζ : ℝ} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) (hEq : EqOn δ γ (Icc a b)) :
    IsMorsePastArcOn I f ζ δ a b :=
  (isMorsePastArcOn_iff_neg f ζ δ a b).2 (((isMorsePastArcOn_iff_neg f ζ γ a b).1 h).congr hEq)

theorem IsMorseFutureArcOn.mono {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsMorseFutureArcOn I f ζ γ s t := by
  rw [isMorseFutureArcOn_iff] at h ⊢
  rcases h with ⟨-, hcont, hsm, hvel, ha, hb⟩
  refine ⟨hst, hcont.mono (Icc_subset_Icc has htb), hsm.mono (Ioo_subset_Ioo has htb),
    fun r hr ↦ hvel r (Ioo_subset_Ioo has htb hr), fun hfs ↦ ?_, fun hft ↦ ?_⟩
  · rcases eq_or_lt_of_le has with rfl | has'
    · exact ha hfs
    · have hs_oo : s ∈ Ioo a b := ⟨has', hst.trans_le htb⟩
      have hcs := hsm.contMDiffAt (isOpen_Ioo.mem_nhds hs_oo)
      refine ⟨hcs.contMDiffWithinAt, ?_⟩
      have hmd := (hcs.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := Ici s)
      rw [curveVelocityWithin_apply,
        hmd.mfderivWithin (uniqueDiffWithinAt_Ici s).uniqueMDiffWithinAt, ← curveVelocity_apply]
      exact hvel s hs_oo
  · rcases eq_or_lt_of_le htb with rfl | htb'
    · exact hb hft
    · have ht_oo : t ∈ Ioo a b := ⟨has.trans_lt hst, htb'⟩
      have hct := hsm.contMDiffAt (isOpen_Ioo.mem_nhds ht_oo)
      refine ⟨hct.contMDiffWithinAt, ?_⟩
      have hmd := (hct.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := Iic t)
      rw [curveVelocityWithin_apply,
        hmd.mfderivWithin (uniqueDiffWithinAt_Iic t).uniqueMDiffWithinAt, ← curveVelocity_apply]
      exact hvel t ht_oo

theorem IsMorsePastArcOn.mono {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsMorsePastArcOn I f ζ γ s t :=
  (isMorsePastArcOn_iff_neg f ζ γ s t).2
    (((isMorsePastArcOn_iff_neg f ζ γ a b).1 h).mono has hst htb)

theorem IsMorseFutureArcOn.comp_affine {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b c d : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) (hc : 0 < c) :
    IsMorseFutureArcOn I f ζ (fun t ↦ γ (c * t + d)) ((a - d) / c) ((b - d) / c) := by
  rw [isMorseFutureArcOn_iff] at h ⊢; rcases h with ⟨hab, hcont, hsm, hvel, ha, hb⟩
  set φ : ℝ → ℝ := fun t ↦ c * t + d
  have hφ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ :=
    (contDiff_const.mul contDiff_id |>.add contDiff_const).contMDiff
  have hφ_d (t : ℝ) : HasDerivAt φ c t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).add_const d
  have ha' : φ ((a - d) / c) = a := by dsimp only [φ]; field_simp [hc.ne']; ring
  have hb' : φ ((b - d) / c) = b := by dsimp only [φ]; field_simp [hc.ne']; ring
  have hca_eq : c * ((a - d) / c) = a - d := by field_simp [hc.ne']
  have hcb_eq : c * ((b - d) / c) = b - d := by field_simp [hc.ne']
  have hm_cc : MapsTo φ (Icc ((a - d) / c) ((b - d) / c)) (Icc a b) := fun t ht ↦
    ⟨by linarith [hca_eq, mul_le_mul_of_nonneg_left ht.1 hc.le],
      by linarith [hcb_eq, mul_le_mul_of_nonneg_left ht.2 hc.le]⟩
  have hm_oo : MapsTo φ (Ioo ((a - d) / c) ((b - d) / c)) (Ioo a b) := fun t ht ↦
    ⟨by linarith [hca_eq, mul_lt_mul_of_pos_left ht.1 hc],
      by linarith [hcb_eq, mul_lt_mul_of_pos_left ht.2 hc]⟩
  have hm_ci : MapsTo φ (Ici ((a - d) / c)) (Ici a) := fun t ht ↦
    show a ≤ c * t + d from by linarith [hca_eq, mul_le_mul_of_nonneg_left ht hc.le]
  have hm_ic : MapsTo φ (Iic ((b - d) / c)) (Iic b) := fun t ht ↦
    show c * t + d ≤ b from by linarith [hcb_eq, mul_le_mul_of_nonneg_left ht hc.le]
  refine ⟨div_lt_div_of_pos_right (sub_lt_sub_right hab d) hc,
    hcont.comp hφ_sm.continuous.continuousOn hm_cc, hsm.comp hφ_sm.contMDiffOn hm_oo,
    fun t ht ↦ ?_, fun hfa ↦ ?_, fun hfb ↦ ?_⟩
  · have hmd := (hsm.contMDiffAt (isOpen_Ioo.mem_nhds (hm_oo ht))).mdifferentiableAt (by simp)
    change IsMorseFutureTimelikeVector I f ζ ((γ ∘ φ) t) (curveVelocity I (γ ∘ φ) t)
    rw [curveVelocity_comp (hφ_d t) hmd]; exact (hvel (φ t) (hm_oo ht)).smul hc
  · change mvfderiv I f (γ (φ ((a - d) / c))) ≠ 0 at hfa; rw [ha'] at hfa
    obtain ⟨hca, hva⟩ := ha hfa
    refine ⟨hca.comp_of_eq (hφ_sm _).contMDiffWithinAt hm_ci ha', ?_⟩
    have hmda : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Ici a) (φ ((a - d) / c)) := by
      rw [ha']; exact hca.mdifferentiableWithinAt (by simp)
    change IsMorseFutureTimelikeVector I f ζ (γ (φ ((a - d) / c)))
      (curveVelocityWithin I (γ ∘ φ) (Ici ((a - d) / c)) ((a - d) / c))
    rw [curveVelocityWithin_comp (hφ_d _).hasDerivWithinAt hm_ci hmda
      (uniqueDiffWithinAt_Ici _), ha']
    exact hva.smul hc
  · change mvfderiv I f (γ (φ ((b - d) / c))) ≠ 0 at hfb; rw [hb'] at hfb
    obtain ⟨hcb, hvb⟩ := hb hfb
    refine ⟨hcb.comp_of_eq (hφ_sm _).contMDiffWithinAt hm_ic hb', ?_⟩
    have hmdb : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Iic b) (φ ((b - d) / c)) := by
      rw [hb']; exact hcb.mdifferentiableWithinAt (by simp)
    change IsMorseFutureTimelikeVector I f ζ (γ (φ ((b - d) / c)))
      (curveVelocityWithin I (γ ∘ φ) (Iic ((b - d) / c)) ((b - d) / c))
    rw [curveVelocityWithin_comp (hφ_d _).hasDerivWithinAt hm_ic hmdb
      (uniqueDiffWithinAt_Iic _), hb']
    exact hvb.smul hc

theorem IsMorseFutureArcOn.comp_add_const {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b d : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) :
    IsMorseFutureArcOn I f ζ (fun t ↦ γ (t + d)) (a - d) (b - d) := by
  simpa only [one_mul, div_one] using h.comp_affine (c := 1) (d := d) zero_lt_one

theorem isMorsePastArcOn_iff_comp_neg (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastArcOn I f ζ γ a b ↔ IsMorseFutureArcOn I f ζ (fun t ↦ γ (-t)) (-b) (-a) := by
  have hrev : ∀ (g : M → ℝ) (δ : ℝ → M) (u v : ℝ), IsMorseFutureArcOn I g ζ δ u v →
      IsMorsePastArcOn I g ζ (fun t ↦ δ (-t)) (-v) (-u) := by
    intro g δ u v h; rw [isMorseFutureArcOn_iff] at h; rw [isMorsePastArcOn_iff]
    rcases h with ⟨huv, hcont, hsm, hvel, hu, hv⟩
    have hnsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ -t) := contDiff_neg.contMDiff
    have hnd (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have hm_cc : MapsTo (fun t : ℝ ↦ -t) (Icc (-v) (-u)) (Icc u v) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm_oo : MapsTo (fun t : ℝ ↦ -t) (Ioo (-v) (-u)) (Ioo u v) :=
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm_ci : MapsTo (fun t : ℝ ↦ -t) (Ici (-v)) (Iic v) := fun t ht ↦
      show -t ≤ v from by linarith [show -v ≤ t from ht]
    have hm_ic : MapsTo (fun t : ℝ ↦ -t) (Iic (-u)) (Ici u) := fun t ht ↦
      show u ≤ -t from by linarith [show t ≤ -u from ht]
    refine ⟨by linarith, hcont.comp hnsm.continuous.continuousOn hm_cc,
      hsm.comp hnsm.contMDiffOn hm_oo, fun t ht ↦ ?_, fun hfv ↦ ?_, fun hfu ↦ ?_⟩
    · have hmd := (hsm.contMDiffAt (isOpen_Ioo.mem_nhds (hm_oo ht))).mdifferentiableAt (by simp)
      change IsMorsePastTimelikeVector I g ζ ((δ ∘ fun x ↦ -x) t)
        (curveVelocity I (δ ∘ fun x ↦ -x) t)
      rw [curveVelocity_comp (hnd t) hmd]; exact (hvel (-t) (hm_oo ht)).smul_neg (by norm_num)
    · change mvfderiv I g (δ (-(-v))) ≠ 0 at hfv; rw [neg_neg] at hfv
      obtain ⟨hcv, hvv⟩ := hv hfv
      refine ⟨hcv.comp_of_eq (hnsm _).contMDiffWithinAt hm_ci (neg_neg v), ?_⟩
      have hmdv : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I δ (Iic v) (-(-v)) := by
        rw [neg_neg]; exact hcv.mdifferentiableWithinAt (by simp)
      change IsMorsePastTimelikeVector I g ζ (δ (-(-v)))
        (curveVelocityWithin I (δ ∘ fun x ↦ -x) (Ici (-v)) (-v))
      rw [curveVelocityWithin_comp (hnd (-v)).hasDerivWithinAt hm_ci hmdv
        (uniqueDiffWithinAt_Ici _), neg_neg]
      exact hvv.smul_neg (by norm_num)
    · change mvfderiv I g (δ (-(-u))) ≠ 0 at hfu; rw [neg_neg] at hfu
      obtain ⟨hcu, hvu⟩ := hu hfu
      refine ⟨hcu.comp_of_eq (hnsm _).contMDiffWithinAt hm_ic (neg_neg u), ?_⟩
      have hmdu : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I δ (Ici u) (-(-u)) := by
        rw [neg_neg]; exact hcu.mdifferentiableWithinAt (by simp)
      change IsMorsePastTimelikeVector I g ζ (δ (-(-u)))
        (curveVelocityWithin I (δ ∘ fun x ↦ -x) (Iic (-u)) (-u))
      rw [curveVelocityWithin_comp (hnd (-u)).hasDerivWithinAt hm_ic hmdu
        (uniqueDiffWithinAt_Iic _), neg_neg]
      exact hvu.smul_neg (by norm_num)
  refine ⟨fun hp ↦ ?_, fun hf ↦ ?_⟩
  · rw [isMorsePastArcOn_iff_neg] at hp
    have h1 := hrev (-f) γ a b hp; rw [isMorsePastArcOn_iff_neg, neg_neg] at h1; exact h1
  · simpa only [neg_neg] using hrev f (fun t ↦ γ (-t)) (-b) (-a) hf

theorem IsMorsePastArcOn.comp_affine {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b c d : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) (hc : 0 < c) :
    IsMorsePastArcOn I f ζ (fun t ↦ γ (c * t + d)) ((a - d) / c) ((b - d) / c) :=
  (isMorsePastArcOn_iff_neg f ζ _ _ _).2 (((isMorsePastArcOn_iff_neg f ζ γ a b).1 h).comp_affine hc)

theorem IsMorsePastArcOn.comp_add_const {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b d : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) :
    IsMorsePastArcOn I f ζ (fun t ↦ γ (t + d)) (a - d) (b - d) := by
  simpa only [one_mul, div_one] using h.comp_affine (c := 1) (d := d) zero_lt_one

theorem strictMonoOn_comp_of_isMorseFutureArcOn {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {ζ : ℝ} {γ : ℝ → M} {a b : ℝ} (h : IsMorseFutureArcOn I f ζ γ a b) :
    StrictMonoOn (f ∘ γ) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (hf.continuous.comp_continuousOn h.continuousOn)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hγ_md := (h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  rw [(hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity hγ_md)).deriv]
  exact ((isMorseFutureTimelikeVector_iff f ζ (γ t) (curveVelocity I γ t)).1 (h.vel_Ioo ht)).2

theorem strictAntiOn_comp_of_isMorsePastArcOn {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {ζ : ℝ} {γ : ℝ → M} {a b : ℝ} (h : IsMorsePastArcOn I f ζ γ a b) :
    StrictAntiOn (f ∘ γ) (Icc a b) := by
  have hs := strictMonoOn_comp_of_isMorseFutureArcOn hf.neg
    ((isMorsePastArcOn_iff_neg f ζ γ a b).1 h)
  intro s hs' t ht' hst; simpa [Function.comp_apply] using hs hs' ht' hst

end Arcs

/-! ### 2. Piecewise Broken Curves and Transitive Futures / Pasts -/

section BrokenCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A curve `γ` is **piecewise Morse future-timelike** on `[a, b]` if there is a finite strict
partition of `[a, b]` on each subinterval of which `γ` is a Morse future-timelike arc. -/
def IsMorseFutureTimelikePieceOn (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorseFutureArcOn I f ζ γ (p i.castSucc) (p i.succ)

/-- A curve `γ` is **piecewise Morse past-timelike** on `[a, b]` if there is a finite strict
partition of `[a, b]` on each subinterval of which `γ` is a Morse past-timelike arc. -/
def IsMorsePastTimelikePieceOn (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorsePastArcOn I f ζ γ (p i.castSucc) (p i.succ)

/-- The **broken Morse future** `I⁺(x)` of `x : M`. -/
def morseFuture (f : M → ℝ) (ζ : ℝ) (x : M) : Set M :=
  {y : M | Relation.TransGen
    (fun u v ↦ ∃ γ a b, IsMorseFutureArcOn I f ζ γ a b ∧ γ a = u ∧ γ b = v) x y}

/-- The **broken Morse past** `I⁻(x)` of `x : M`. -/
def morsePast (f : M → ℝ) (ζ : ℝ) (x : M) : Set M :=
  {y : M | Relation.TransGen
    (fun u v ↦ ∃ γ a b, IsMorsePastArcOn I f ζ γ a b ∧ γ a = u ∧ γ b = v) x y}

variable {I}

theorem isMorseFutureTimelikePieceOn_def (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorseFutureTimelikePieceOn I f ζ γ a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorseFutureArcOn I f ζ γ (p i.castSucc) (p i.succ) := Iff.rfl

theorem isMorsePastTimelikePieceOn_def (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastTimelikePieceOn I f ζ γ a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorsePastArcOn I f ζ γ (p i.castSucc) (p i.succ) := Iff.rfl

theorem isMorseFutureTimelikePieceOn_iff (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorseFutureTimelikePieceOn I f ζ γ a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorseFutureArcOn I f ζ γ (p i.castSucc) (p i.succ) :=
  isMorseFutureTimelikePieceOn_def f ζ γ a b

theorem isMorsePastTimelikePieceOn_iff (f : M → ℝ) (ζ : ℝ) (γ : ℝ → M) (a b : ℝ) :
    IsMorsePastTimelikePieceOn I f ζ γ a b ↔ ∃ (k : ℕ) (p : Fin (k + 2) → ℝ), p 0 = a ∧
      p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      ∀ i : Fin (k + 1), IsMorsePastArcOn I f ζ γ (p i.castSucc) (p i.succ) :=
  isMorsePastTimelikePieceOn_def f ζ γ a b

theorem IsMorseFutureTimelikePieceOn.of_arc {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) : IsMorseFutureTimelikePieceOn I f ζ γ a b :=
  (isMorseFutureTimelikePieceOn_iff f ζ γ a b).2
    ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 h.lt, Fin.forall_fin_one.2 h⟩

theorem IsMorsePastTimelikePieceOn.of_arc {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) : IsMorsePastTimelikePieceOn I f ζ γ a b :=
  (isMorsePastTimelikePieceOn_iff f ζ γ a b).2
    ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 h.lt, Fin.forall_fin_one.2 h⟩

theorem IsMorseFutureTimelikePieceOn.induction_on {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) {P : ℝ → ℝ → Prop}
    (single : ∀ u v, IsMorseFutureArcOn I f ζ γ u v → P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  rw [isMorseFutureTimelikePieceOn_iff] at h; obtain ⟨k, p, rfl, rfl, hp, harcs⟩ := h
  induction k with
  | zero => exact single _ _ (harcs 0)
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hp (Fin.castSucc_pos Fin.last_pos'))
      (hp (Fin.last (k + 1))) ?_ (single _ _ (harcs (Fin.last (k + 1))))
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
      fun i ↦ by simpa only [Fin.succ_castSucc] using harcs i.castSucc

theorem IsMorseFutureTimelikePieceOn.lt {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) : a < b :=
  h.induction_on (fun _ _ ha ↦ ha.lt) fun _ _ _ huv hvw _ _ ↦ huv.trans hvw

theorem IsMorseFutureTimelikePieceOn.continuousOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) : ContinuousOn γ (Icc a b) :=
  h.induction_on (fun _ _ ha ↦ ha.continuousOn) fun _ _ _ huv hvw h₁ h₂ ↦
    Icc_union_Icc_eq_Icc huv.le hvw.le ▸ h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

theorem IsMorseFutureTimelikePieceOn.trans_arc {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b c : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) (hc : IsMorseFutureArcOn I f ζ γ b c) :
    IsMorseFutureTimelikePieceOn I f ζ γ a c := by
  rw [isMorseFutureTimelikePieceOn_iff] at h ⊢; obtain ⟨k, p, hpa, hpb, hp, harcs⟩ := h
  refine ⟨k + 1, Fin.snoc p c, by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hpa,
    Fin.snoc_last _ _, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last,
      hpb] using hc.lt) (fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp j) i
  · refine Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last,
      hpb] using hc) (fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using harcs j) i

theorem IsMorseFutureTimelikePieceOn.trans {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b c : ℝ}
    (h₁ : IsMorseFutureTimelikePieceOn I f ζ γ a b)
    (h₂ : IsMorseFutureTimelikePieceOn I f ζ γ b c) : IsMorseFutureTimelikePieceOn I f ζ γ a c :=
  h₂.induction_on (P := fun u v ↦ IsMorseFutureTimelikePieceOn I f ζ γ a u →
    IsMorseFutureTimelikePieceOn I f ζ γ a v)
    (fun _ _ hc h ↦ h.trans_arc hc) (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h₁

theorem IsMorseFutureTimelikePieceOn.mono {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b s t : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsMorseFutureTimelikePieceOn I f ζ γ s t :=
  h.induction_on (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v →
      IsMorseFutureTimelikePieceOn I f ζ γ s t)
    (fun _ _ ha s t hus hst htv ↦ .of_arc (ha.mono hus hst htv))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt
      · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv
      · exact ih₂ s t hvs hst htw
      · exact (ih₁ s v hus hsv le_rfl).trans (ih₂ v t le_rfl hvt htw)) s t has hst htb

theorem IsMorseFutureTimelikePieceOn.congr {f : M → ℝ} {ζ : ℝ} {γ δ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) (hEq : EqOn δ γ (Icc a b)) :
    IsMorseFutureTimelikePieceOn I f ζ δ a b :=
  h.induction_on (P := fun u v ↦ EqOn δ γ (Icc u v) → IsMorseFutureTimelikePieceOn I f ζ δ u v)
    (fun _ _ ha he ↦ .of_arc (ha.congr he))
    (fun _ _ _ huv hvw ih₁ ih₂ he ↦ (ih₁ (he.mono (Icc_subset_Icc_right hvw.le))).trans
      (ih₂ (he.mono (Icc_subset_Icc_left huv.le)))) hEq

theorem strictMonoOn_comp_of_isMorseFutureTimelikePieceOn {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {ζ : ℝ} {γ : ℝ → M} {a b : ℝ} (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) :
    StrictMonoOn (f ∘ γ) (Icc a b) := by
  refine h.induction_on (fun _ _ ha ↦ strictMonoOn_comp_of_isMorseFutureArcOn hf ha)
    fun u v w huv hvw ih₁ ih₂ s hs t ht hst ↦ ?_
  rcases le_or_gt t v with htv | hvt
  · exact ih₁ ⟨hs.1, hst.le.trans htv⟩ ⟨hs.1.trans hst.le, htv⟩ hst
  rcases le_or_gt v s with hvs | hsv
  · exact ih₂ ⟨hvs, hst.le.trans ht.2⟩ ⟨hvs.trans_lt hst |>.le, ht.2⟩ hst
  · exact (ih₁ ⟨hs.1, hsv.le⟩ ⟨huv.le, le_rfl⟩ hsv).trans (ih₂ ⟨le_rfl, hvw.le⟩ ⟨hvt.le, ht.2⟩ hvt)

theorem mem_morseFuture_iff (f : M → ℝ) (ζ : ℝ) (x y : M) : y ∈ morseFuture I f ζ x ↔
    Relation.TransGen (fun u v ↦ ∃ γ a b, IsMorseFutureArcOn I f ζ γ a b ∧ γ a = u ∧ γ b = v)
      x y := by rw [morseFuture]; rfl

theorem mem_morsePast_iff (f : M → ℝ) (ζ : ℝ) (x y : M) : y ∈ morsePast I f ζ x ↔
    Relation.TransGen (fun u v ↦ ∃ γ a b, IsMorsePastArcOn I f ζ γ a b ∧ γ a = u ∧ γ b = v)
      x y := by rw [morsePast]; rfl

theorem mem_morsePast_iff_mem_morseFuture (f : M → ℝ) (ζ : ℝ) (x y : M) :
    y ∈ morsePast I f ζ x ↔ x ∈ morseFuture I f ζ y := by
  rw [mem_morsePast_iff, mem_morseFuture_iff]
  have hrel : ∀ u v : M, (∃ γ a b, IsMorsePastArcOn I f ζ γ a b ∧ γ a = u ∧ γ b = v) ↔
      (∃ δ a' b', IsMorseFutureArcOn I f ζ δ a' b' ∧ δ a' = v ∧ δ b' = u) := fun u v ↦
    ⟨fun ⟨γ, a, b, hp, ha, hb⟩ ↦ ⟨fun t ↦ γ (-t), -b, -a,
      (isMorsePastArcOn_iff_comp_neg f ζ γ a b).1 hp, by simp [hb], by simp [ha]⟩,
     fun ⟨δ, a', b', hf, ha, hb⟩ ↦ ⟨fun t ↦ δ (-t), -b', -a',
      (isMorsePastArcOn_iff_comp_neg f ζ _ (-b') (-a')).2 (by simpa only [neg_neg] using hf),
      by simp [hb], by simp [ha]⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single h1 => exact Relation.TransGen.single ((hrel _ _).1 h1)
    | tail _ h2 ih => exact (Relation.TransGen.single ((hrel _ _).1 h2)).trans ih
  · induction h with
    | single h1 => exact Relation.TransGen.single ((hrel _ _).2 h1)
    | tail _ h2 ih => exact (Relation.TransGen.single ((hrel _ _).2 h2)).trans ih

theorem mem_morseFuture_trans {f : M → ℝ} {ζ : ℝ} {x y z : M}
    (hxy : y ∈ morseFuture I f ζ x) (hyz : z ∈ morseFuture I f ζ y) :
    z ∈ morseFuture I f ζ x := by rw [mem_morseFuture_iff] at hxy hyz ⊢; exact hxy.trans hyz

theorem mem_morsePast_trans {f : M → ℝ} {ζ : ℝ} {x y z : M}
    (hxy : y ∈ morsePast I f ζ x) (hyz : z ∈ morsePast I f ζ y) :
    z ∈ morsePast I f ζ x := by rw [mem_morsePast_iff] at hxy hyz ⊢; exact hxy.trans hyz

theorem morseFuture_of_isMorseFutureArcOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureArcOn I f ζ γ a b) : γ b ∈ morseFuture I f ζ (γ a) := by
  rw [mem_morseFuture_iff]; exact Relation.TransGen.single ⟨γ, a, b, h, rfl, rfl⟩

theorem morsePast_of_isMorsePastArcOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorsePastArcOn I f ζ γ a b) : γ b ∈ morsePast I f ζ (γ a) := by
  rw [mem_morsePast_iff]; exact Relation.TransGen.single ⟨γ, a, b, h, rfl, rfl⟩

theorem morseFuture_of_isMorseFutureTimelikePieceOn {f : M → ℝ} {ζ : ℝ} {γ : ℝ → M} {a b : ℝ}
    (h : IsMorseFutureTimelikePieceOn I f ζ γ a b) : γ b ∈ morseFuture I f ζ (γ a) :=
  h.induction_on (fun _ _ ha ↦ morseFuture_of_isMorseFutureArcOn ha)
    fun _ _ _ _ _ h₁ h₂ ↦ mem_morseFuture_trans h₁ h₂

theorem exists_isMorseFutureTimelikePieceOn_of_mem_morseFuture {f : M → ℝ} {ζ : ℝ} {x y : M}
    (h : y ∈ morseFuture I f ζ x) :
    ∃ γ a b, IsMorseFutureTimelikePieceOn I f ζ γ a b ∧ γ a = x ∧ γ b = y := by
  rw [mem_morseFuture_iff] at h
  induction h with
  | single h1 => rcases h1 with ⟨γ, a, b, harc, ha, hb⟩; exact ⟨γ, a, b, .of_arc harc, ha, hb⟩
  | tail _ h2 ih =>
    rcases ih with ⟨γ₁, a₁, b₁, hp₁, ha₁, hb₁⟩; rcases h2 with ⟨γ₂, a₂, b₂, harc₂, ha₂, hb₂⟩
    classical
    let γ₂' : ℝ → M := fun t ↦ γ₂ (t + (a₂ - b₁))
    have hshift : IsMorseFutureArcOn I f ζ γ₂' b₁ (b₁ + (b₂ - a₂)) := by
      have hs := harc₂.comp_add_const (d := a₂ - b₁)
      rwa [show a₂ - (a₂ - b₁) = b₁ by ring, show b₂ - (a₂ - b₁) = b₁ + (b₂ - a₂) by ring] at hs
    let γ : ℝ → M := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
    have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun t ht ↦ by simp only [γ, ht.2, ↓reduceIte]
    have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₁ + (b₂ - a₂))) := fun t ht ↦ by
      by_cases htb : t ≤ b₁
      · obtain rfl := le_antisymm htb ht.1
        simp only [γ, le_rfl, ↓reduceIte, γ₂', add_sub_cancel, hb₁, ha₂]
      · simp only [γ, htb, ↓reduceIte]
    refine ⟨γ, a₁, b₁ + (b₂ - a₂), (hp₁.congr hγ₁).trans_arc (hshift.congr hγ₂), ?_, ?_⟩
    · rw [hγ₁ (left_mem_Icc.mpr hp₁.lt.le), ha₁]
    · rw [hγ₂ (right_mem_Icc.mpr hshift.lt.le)]
      simp only [γ₂', show b₁ + (b₂ - a₂) + (a₂ - b₁) = b₂ by ring, hb₂]

theorem apply_lt_of_mem_morseFuture {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} {x y : M}
    (h : y ∈ morseFuture I f ζ x) : f x < f y := by
  rw [mem_morseFuture_iff] at h
  induction h with
  | single h1 =>
    rcases h1 with ⟨γ, a, b, harc, rfl, rfl⟩
    exact strictMonoOn_comp_of_isMorseFutureArcOn hf harc
      (left_mem_Icc.mpr harc.lt.le) (right_mem_Icc.mpr harc.lt.le) harc.lt
  | tail _ h2 ih =>
    rcases h2 with ⟨γ, a, b, harc, rfl, rfl⟩
    exact ih.trans (strictMonoOn_comp_of_isMorseFutureArcOn hf harc
      (left_mem_Icc.mpr harc.lt.le) (right_mem_Icc.mpr harc.lt.le) harc.lt)

theorem apply_lt_of_mem_morsePast {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} {x y : M}
    (h : y ∈ morsePast I f ζ x) : f y < f x :=
  apply_lt_of_mem_morseFuture hf ((mem_morsePast_iff_mem_morseFuture f ζ x y).1 h)

theorem notMem_morseFuture_self {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (x : M) :
    x ∉ morseFuture I f ζ x := fun h ↦ (apply_lt_of_mem_morseFuture hf h).false

theorem notMem_morsePast_self {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {ζ : ℝ} (x : M) :
    x ∉ morsePast I f ζ x := fun h ↦ (apply_lt_of_mem_morsePast hf h).false

theorem mem_morseFuture_const_sq_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : c ≠ 0) (x y : M) :
    y ∈ morseFuture I (c ^ 2 • f) ζ x ↔ y ∈ morseFuture I f ζ x := by
  have hnz (z : M) : mvfderiv I (c ^ 2 • f) z ≠ 0 ↔ mvfderiv I f z ≠ 0 := by
    rw [mvfderiv_const_smul_field]; exact smul_ne_zero_iff.trans (and_iff_right (pow_ne_zero 2 hc))
  simp only [mem_morseFuture_iff, isMorseFutureArcOn_iff, hnz,
    isMorseFutureTimelikeVector_const_sq_smul_iff hc]

theorem mem_morsePast_const_sq_smul_iff {f : M → ℝ} {ζ c : ℝ} (hc : c ≠ 0) (x y : M) :
    y ∈ morsePast I (c ^ 2 • f) ζ x ↔ y ∈ morsePast I f ζ x := by
  rw [mem_morsePast_iff_mem_morseFuture, mem_morsePast_iff_mem_morseFuture,
    mem_morseFuture_const_sq_smul_iff hc]

theorem mem_morseFuture_neg_iff (f : M → ℝ) (ζ : ℝ) (x y : M) :
    y ∈ morseFuture I (-f) ζ x ↔ y ∈ morsePast I f ζ x := by
  simp only [mem_morseFuture_iff, mem_morsePast_iff, isMorsePastArcOn_iff_neg]

theorem mem_morsePast_neg_iff (f : M → ℝ) (ζ : ℝ) (x y : M) :
    y ∈ morsePast I (-f) ζ x ↔ y ∈ morseFuture I f ζ x := by
  rw [mem_morsePast_iff_mem_morseFuture, mem_morseFuture_neg_iff,
    mem_morsePast_iff_mem_morseFuture]

end BrokenCurves

/-! ### 3. Smooth Local Flow and Open-Cone Push-Forward -/

section LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- At any interior regular point `x`, every neighborhood of `x` meets `morseFuture I f ζ x`. -/
theorem exists_mem_nhds_mem_morseFuture {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ζ : ℝ} (hζ : 1 < ζ) {x : M} (hx_int : I.IsInteriorPoint x) (hx_reg : mvfderiv I f x ≠ 0)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ morseFuture I f ζ x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : ContMDiff I I.tangent ∞
      (fun y : M ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) :=
    contMDiff_mgradient (I := I) (n := ∞) hf
  obtain ⟨γ, hγ0, hγ_int⟩ := exists_isMIntegralCurveAt_of_contMDiffAt 0
    ((hgrad x).of_le (by simp)) hx_int
  obtain ⟨s, hs, hγ_on⟩ := isMIntegralCurveAt_iff.mp hγ_int
  have hreg_open : IsOpen {y : M | mvfderiv I f y ≠ 0} := by
    convert (isClosed_criticalPoints (hf.of_le (by simp))).isOpen_compl using 1
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_criticalPoints]
  have hint_open : IsOpen {y : M | I.IsInteriorPoint y} :=
    I.isOpen_interior (n := (1 : WithTop ℕ∞)) one_ne_zero
  have hpre : γ ⁻¹' (U ∩ {y : M | mvfderiv I f y ≠ 0} ∩ {y : M | I.IsInteriorPoint y}) ∈
      𝓝 (0 : ℝ) :=
    (hγ_on.continuousOn.continuousAt hs).preimage_mem_nhds <| Filter.inter_mem (Filter.inter_mem
      (hγ0 ▸ hU) (hreg_open.mem_nhds (by simpa [hγ0] using hx_reg)))
      (hint_open.mem_nhds (by simpa [hγ0] using hx_int))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs hpre)
  have hγ_int_on : IsMIntegralCurveOn γ (mgradient I f) (Ioo (-δ) δ) :=
    hγ_on.mono fun t ht ↦ (hδball (by simpa [Real.ball_eq_Ioo] using ht)).1
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo (-δ) δ) := by
    rw [contMDiffOn_infty]; intro k
    let _ : IsManifold I (k + 1 : ℕ) M := IsManifold.of_le (n := ∞) (by simp)
    exact (contMDiffOn_succ_of_isMIntegralCurveOn k hγ_int_on
      (fun t ht ↦ (hδball (by simpa [Real.ball_eq_Ioo] using ht)).2.2)
      (fun _ _ ↦ (hgrad.of_le (by simp)).contMDiffAt)).of_le (by exact_mod_cast Nat.le_succ k)
  set b : ℝ := δ / 2; have hb_eq : b = δ / 2 := rfl; have hbpos : 0 < b := half_pos hδpos
  have hIcc_sub : Icc 0 b ⊆ Ioo (-δ) δ :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hb_eq]⟩
  refine ⟨γ b,
    (hδball (by simpa [Real.ball_eq_Ioo] using hIcc_sub (right_mem_Icc.mpr hbpos.le))).2.1.1,
    hγ0 ▸ morseFuture_of_isMorseFutureArcOn (IsMorseFutureArcOn.of_contMDiffOn hbpos
      (hγ_smooth.mono hIcc_sub) fun t ht ↦ ?_)⟩
  have ht_oo : t ∈ Ioo (-δ) δ := hIcc_sub ht
  rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
    ((hγ_int_on t ht_oo).hasMFDerivAt (isOpen_Ioo.mem_nhds ht_oo)).hasMFDerivWithinAt
    (uniqueDiffOn_Icc hbpos t ht)]
  exact isMorseFutureTimelikeVector_mgradient hζ
    (hδball (by simpa [Real.ball_eq_Ioo] using ht_oo)).2.1.2

/-- At any interior regular point `x`, every neighborhood of `x` meets `morsePast I f ζ x`. -/
theorem exists_mem_nhds_mem_morsePast {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ζ : ℝ} (hζ : 1 < ζ) {x : M} (hx_int : I.IsInteriorPoint x) (hx_reg : mvfderiv I f x ≠ 0)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ morsePast I f ζ x := by
  have hx_reg' : mvfderiv I (-f) x ≠ 0 := by rwa [mvfderiv_neg, neg_ne_zero]
  obtain ⟨y, hyU, hy⟩ := exists_mem_nhds_mem_morseFuture hf.neg hζ hx_int hx_reg' hU
  exact ⟨y, hyU, (mem_morseFuture_neg_iff f ζ x y).1 hy⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_tangent_heq {p q : M} (hpq : p = q)
    {v₁ v₂ : TangentSpace I p} {w₁ w₂ : TangentSpace I q}
    (h1 : HEq v₁ w₁) (h2 : HEq v₂ w₂) : inner ℝ v₁ v₂ = inner ℝ w₁ w₂ := by
  subst hpq; obtain rfl := eq_of_heq h1; obtain rfl := eq_of_heq h2; rfl

private theorem exists_mem_morsePast_nhds_morseFuture_of_isMorseFutureArcOn
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ζ : ℝ}
    {δ : ℝ → M} {a b : ℝ} (harc : IsMorseFutureArcOn I f ζ δ a b)
    (ha_int : I.IsInteriorPoint (δ a)) :
    ∃ r₁ ∈ morsePast I f ζ (δ b), morseFuture I f ζ (δ a) ∈ 𝓝 r₁ := by
  have hint_open : IsOpen {y : M | I.IsInteriorPoint y} :=
    I.isOpen_interior (n := (1 : WithTop ℕ∞)) one_ne_zero
  obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((harc.continuousOn a (left_mem_Icc.mpr harc.lt.le)).preimage_mem_nhdsWithin
      (hint_open.mem_nhds ha_int))
  obtain ⟨t₀, ht₀_V, ht₀_oo⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds hV₀_nhds) (Ioo_mem_nhdsGT harc.lt))
  have ht₀_int : I.IsInteriorPoint (δ t₀) := hV₀_sub ⟨ht₀_V, Ioo_subset_Icc_self ht₀_oo⟩
  set r₀ : M := δ t₀
  have hr₀_fut : r₀ ∈ morseFuture I f ζ (δ a) :=
    morseFuture_of_isMorseFutureArcOn (harc.mono le_rfl ht₀_oo.1 ht₀_oo.2.le)
  have hδ_md := (harc.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht₀_oo)).mdifferentiableAt
    (by simp)
  set w₀ : TangentSpace I r₀ := curveVelocity I δ t₀
  have hw₀ : IsMorseFutureTimelikeVector I f ζ r₀ w₀ := harc.vel_Ioo ht₀_oo
  set ψ := extChartAt I r₀; set z₀ : E := ψ r₀; set u₀ : E := mfderiv I 𝓘(ℝ, E) ψ r₀ w₀
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hz₀_int : z₀ ∈ interior ψ.target := (I.isInteriorPoint_iff (x := r₀)).1 ht₀_int
  have hψs_sm : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ.symm (interior ψ.target) :=
    (contMDiffOn_extChartAt_symm r₀).mono interior_subset
  have hψs_at (z : E) (hz : z ∈ interior ψ.target) : ContMDiffAt 𝓘(ℝ, E) I 1 ψ.symm z :=
    (hψs_sm.of_le (by simp)).contMDiffAt (isOpen_interior.mem_nhds hz)
  have hsz : ψ.symm z₀ = r₀ := ψ.left_inv (mem_extChartAt_source r₀)
  have hu₀_eq : HEq (mfderiv 𝓘(ℝ, E) I ψ.symm z₀ u₀) w₀ := by
    have hcomp_id : ψ.symm ∘ ψ =ᶠ[𝓝 r₀] id :=
      Filter.eventuallyEq_of_mem (extChartAt_source_mem_nhds r₀) fun y hy ↦ ψ.left_inv hy
    have h1 := ((hψs_at z₀ hz₀_int).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp r₀
      (mdifferentiableAt_extChartAt (mem_chart_source H r₀)).hasMFDerivAt
    have h2 : HasMFDerivAt I I (ψ.symm ∘ ψ) r₀ (ContinuousLinearMap.id ℝ (TangentSpace I r₀)) :=
      (hasMFDerivAt_id r₀).congr_of_eventuallyEq hcomp_id
    exact heq_of_eq (congrArg (fun L : TangentSpace I r₀ →L[ℝ] TangentSpace I r₀ ↦ L w₀)
      (h1.mfderiv.symm.trans h2.mfderiv))
  let V : E × E → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E (ψ.symm p.1) (mfderiv 𝓘(ℝ, E) I ψ.symm p.1 p.2)
  have hV_cont : ContinuousAt V (z₀, u₀) := by
    have hmap : ContinuousAt (tangentMap 𝓘(ℝ, E) I ψ.symm)
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (z₀, u₀)) :=
      (hψs_at z₀ hz₀_int).continuousAt_tangentMap le_rfl
    exact (hmap.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.continuousAt).congr
      (Filter.Eventually.of_forall fun _ ↦ TotalSpace.ext rfl (heq_of_eq rfl))
  have hψs_cont : ContinuousAt ψ.symm z₀ :=
    hψs_sm.continuousOn.continuousAt (isOpen_interior.mem_nhds hz₀_int)
  have hsymm_fst : ContinuousAt (fun p : E × E ↦ ψ.symm p.1) (z₀, u₀) :=
    ContinuousAt.comp (f := fun p : E × E ↦ p.1) (g := ψ.symm) hψs_cont continuousAt_fst
  have hgradV_cont : ContinuousAt
      (fun p : E × E ↦ (⟨ψ.symm p.1, mgradient I f (ψ.symm p.1)⟩ : TangentBundle I M))
      (z₀, u₀) :=
    (contMDiff_mgradient (I := I) (n := ∞) hf).continuous.continuousAt.comp hsymm_fst
  have hΦ₁_cont : ContinuousAt (fun p : E × E ↦
      ‖mgradient I f (ψ.symm p.1)‖ ^ 2 * inner ℝ (V p).snd (V p).snd -
        ζ * (inner ℝ (mgradient I f (ψ.symm p.1)) (V p).snd) ^ 2) (z₀, u₀) :=
    (((continuous_norm_sq_mgradient (I := I) (hf.of_le (by simp))).continuousAt.comp
      hsymm_fst).mul (ContinuousAt.inner_bundle (E := fun y : M ↦ TangentSpace I y)
        (b := fun p : E × E ↦ ψ.symm p.1) hV_cont hV_cont)).sub
      (continuousAt_const.mul ((ContinuousAt.inner_bundle (E := fun y : M ↦ TangentSpace I y)
        (b := fun p : E × E ↦ ψ.symm p.1) hgradV_cont hV_cont).pow 2))
  have hΦ₂_cont : ContinuousAt
      (fun p : E × E ↦ inner ℝ (mgradient I f (ψ.symm p.1)) (V p).snd) (z₀, u₀) :=
    ContinuousAt.inner_bundle (E := fun y : M ↦ TangentSpace I y)
      (b := fun p : E × E ↦ ψ.symm p.1) hgradV_cont hV_cont
  have hgrad_heq : HEq (mgradient I f (ψ.symm z₀)) (mgradient I f r₀) := by rw [hsz]
  have hw₀' := (isMorseFutureTimelikeVector_iff f ζ r₀ w₀).1 hw₀
  have hΦ₁_val : ‖mgradient I f (ψ.symm z₀)‖ ^ 2 * inner ℝ (V (z₀, u₀)).snd (V (z₀, u₀)).snd -
      ζ * (inner ℝ (mgradient I f (ψ.symm z₀)) (V (z₀, u₀)).snd) ^ 2 < 0 := by
    change ‖mgradient I f (ψ.symm z₀)‖ ^ 2 *
        inner ℝ (mfderiv 𝓘(ℝ, E) I ψ.symm z₀ u₀) (mfderiv 𝓘(ℝ, E) I ψ.symm z₀ u₀) -
      ζ * (inner ℝ (mgradient I f (ψ.symm z₀)) (mfderiv 𝓘(ℝ, E) I ψ.symm z₀ u₀)) ^ 2 < 0
    rw [inner_tangent_heq hsz hu₀_eq hu₀_eq, inner_tangent_heq hsz hgrad_heq hu₀_eq, hsz]
    simpa only [morseLorentzianBilin_apply_eq_inner, real_inner_self_eq_norm_sq, sq, mul_assoc]
      using hw₀'.1
  have hΦ₂_val : 0 < inner ℝ (mgradient I f (ψ.symm z₀)) (V (z₀, u₀)).snd := by
    change 0 < inner ℝ (mgradient I f (ψ.symm z₀)) (mfderiv 𝓘(ℝ, E) I ψ.symm z₀ u₀)
    rw [inner_tangent_heq hsz hgrad_heq hu₀_eq, inner_mgradient]; exact hw₀'.2
  have hopen := Filter.inter_mem
    (continuousAt_fst.preimage_mem_nhds (isOpen_interior.mem_nhds hz₀_int))
    (Filter.inter_mem (hΦ₁_cont.eventually_lt continuousAt_const hΦ₁_val)
      (hΦ₂_cont.eventually (lt_mem_nhds hΦ₂_val)))
  rw [nhds_prod_eq] at hopen
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Filter.mem_prod_iff.1 hopen
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.1 hS₁
  obtain ⟨η₂, hη₂, hball₂⟩ := Metric.mem_nhds_iff.1 hS₂
  have hslope : Tendsto (fun t : ℝ ↦ (t - t₀)⁻¹ • (ψ (δ t) - z₀)) (𝓝[>] t₀) (𝓝 u₀) := by
    have hd_ψδ : HasDerivAt (ψ ∘ δ) u₀ t₀ := by
      simpa only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply, u₀] using
        hasDerivAt_comp_curve (mdifferentiableAt_extChartAt (mem_chart_source H r₀))
          (hasMFDerivAt_curveVelocity hδ_md)
    have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] t₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩
      have hc_sub : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ := continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hc_sub.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] t₀ ≤ 𝓝 t₀)
    exact (hd_ψδ.tendsto_slope_zero_right.comp htend).congr fun t ↦ by
      dsimp only [Function.comp_apply, z₀, r₀]; rw [add_sub_cancel]
  have hψδ_cont : ContinuousAt (ψ ∘ δ) t₀ :=
    (continuousAt_extChartAt (I := I) r₀).comp hδ_md.continuousAt
  obtain ⟨t₁, ht₁_oo, ht₁_src, ht₁_ball, ht₁_slope⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsGT ht₀_oo.2)
      (Filter.inter_mem ((hδ_md.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (extChartAt_source_mem_nhds (I := I) r₀))
        (Filter.inter_mem ((hψδ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Metric.ball_mem_nhds z₀ hη₁))
          (hslope.eventually (Metric.ball_mem_nhds u₀ hη₂)))))
  set r₁ : M := δ t₁; have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht₁_oo.1
  have hψ_cont : ContinuousAt ψ r₁ := continuousAt_extChartAt' (by simpa [ψ] using ht₁_src)
  have hV₁ : ψ.source ∈ 𝓝 r₁ := (isOpen_extChartAt_source r₀).mem_nhds ht₁_src
  have hV₂ : (fun y : M ↦ ψ y) ⁻¹' Metric.ball z₀ η₁ ∈ 𝓝 r₁ :=
    hψ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht₁_ball)
  have hV₃ : (fun y : M ↦ (t₁ - t₀)⁻¹ • (ψ y - z₀)) ⁻¹' Metric.ball u₀ η₂ ∈ 𝓝 r₁ :=
    (continuousAt_const.smul (hψ_cont.sub continuousAt_const)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds ht₁_slope)
  refine ⟨r₁, (mem_morsePast_iff_mem_morseFuture f ζ (δ b) r₁).2
      (morseFuture_of_isMorseFutureArcOn (harc.mono (ht₀_oo.1.trans ht₁_oo.1).le ht₁_oo.2 le_rfl)),
    Filter.mem_of_superset (Filter.inter_mem hV₁ (Filter.inter_mem hV₂ hV₃))
      fun y ⟨hy_src, hy_ball, hy_slope⟩ ↦ ?_⟩
  set α : ℝ → M := fun s ↦ ψ.symm (z₀ + s • (ψ y - z₀))
  have hy_dist : ‖ψ y - z₀‖ < η₁ := by simpa only [dist_eq_norm] using Metric.mem_ball.1 hy_ball
  have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • (ψ y - z₀) ∈ Metric.ball z₀ η₁ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hy_dist
  have hseg_int : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • (ψ y - z₀) ∈ interior ψ.target := fun s hs ↦
    (hS₁₂ (mk_mem_prod (hball₁ (hseg_ball s hs)) (hball₂ hy_slope))).1
  have harc_α : IsMorseFutureArcOn I f ζ α 0 1 := by
    refine IsMorseFutureArcOn.of_contMDiffOn zero_lt_one
      (hψs_sm.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
        hseg_int) fun s hs ↦ ?_
    have hline_d : HasDerivAt (fun r : ℝ ↦ z₀ + r • (ψ y - z₀)) (ψ y - z₀) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (ψ y - z₀)).const_add z₀
    let z_s : E := z₀ + s • (ψ y - z₀)
    have hvel_eq : mfderiv 𝓘(ℝ, E) I ψ.symm z_s
        ((NormedSpace.fromTangentSpace z_s).symm (ψ y - z₀)) =
        (t₁ - t₀) • (V (z_s, (t₁ - t₀)⁻¹ • (ψ y - z₀))).snd := by
      let v₀ : TangentSpace 𝓘(ℝ, E) z_s :=
        (NormedSpace.fromTangentSpace z_s).symm ((t₁ - t₀)⁻¹ • (ψ y - z₀))
      have hsm_arg : (NormedSpace.fromTangentSpace z_s).symm (ψ y - z₀) = (t₁ - t₀) • v₀ := by
        apply (NormedSpace.fromTangentSpace z_s).injective
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hdt.ne', one_smul]
      rw [hsm_arg, map_smul]; rfl
    have hhas_vel : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I α (Icc 0 1) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((t₁ - t₀) • (V (z_s, (t₁ - t₀)⁻¹ • (ψ y - z₀))).snd)) := by
      have hcomp := (((hψs_at _ (hseg_int s hs)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp s
        hline_d.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Icc 0 1)
      refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun c ↦ ?_)
      let c' : ℝ := (1 : ℝ →L[ℝ] ℝ) c
      change mfderiv 𝓘(ℝ, E) I ψ.symm z_s
          ((NormedSpace.fromTangentSpace z_s).symm (c' • (ψ y - z₀))) =
        c' • ((t₁ - t₀) • (V (z_s, (t₁ - t₀)⁻¹ • (ψ y - z₀))).snd)
      rw [map_smul, map_smul, hvel_eq]
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hhas_vel (uniqueDiffOn_Icc zero_lt_one s hs)]
    refine IsMorseFutureTimelikeVector.smul hdt ?_
    have hpt := hS₁₂ (mk_mem_prod (hball₁ (hseg_ball s hs)) (hball₂ hy_slope))
    rw [isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply_eq_inner]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, ← sq]; exact hpt.2.1
    · rw [← inner_mgradient]; exact hpt.2.2
  exact mem_morseFuture_trans hr₀_fut (by
    have h0 : α 0 = r₀ := by simp [α, z₀, hsz]
    have h1 : α 1 = y := by simp [α, z₀, ψ.left_inv hy_src]
    exact h0 ▸ h1 ▸ morseFuture_of_isMorseFutureArcOn harc_α)

end LocalFlow

/-! ### 4. Causal Continuity Predicates and Structural Bridges -/

section CausalContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Morse spacetime is **distinguishing** if `I⁺` and `I⁻` are injective on points. -/
def IsMorseDistinguishing (f : M → ℝ) (ζ : ℝ) : Prop :=
  (∀ p q : M, morseFuture I f ζ p = morseFuture I f ζ q → p = q) ∧
    (∀ p q : M, morsePast I f ζ p = morsePast I f ζ q → p = q)

/-- A Morse spacetime is **outer continuous** if whenever a compact set `K` is disjoint from
`closure (I±(q))`, it stays disjoint from `closure (I±(p))` for all `p` in a neighborhood of `q`. -/
def IsMorseOuterContinuous (f : M → ℝ) (ζ : ℝ) : Prop :=
  (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morseFuture I f ζ q)) K →
    ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morseFuture I f ζ p)) K) ∧
  (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morsePast I f ζ q)) K →
    ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morsePast I f ζ p)) K)

/-- A Morse spacetime is **approximating** if at every point with nonempty past/future, `I⁺(q)` is
the interior of `{x | I⁻(q) ⊆ I⁻(x)}` and `I⁻(q)` is the interior of `{x | I⁺(q) ⊆ I⁺(x)}`. -/
def IsMorseApproximating (f : M → ℝ) (ζ : ℝ) : Prop :=
  (∀ q : M, (morsePast I f ζ q).Nonempty →
    morseFuture I f ζ q = interior {x : M | morsePast I f ζ q ⊆ morsePast I f ζ x}) ∧
  (∀ q : M, (morseFuture I f ζ q).Nonempty →
    morsePast I f ζ q = interior {x : M | morseFuture I f ζ q ⊆ morseFuture I f ζ x})

/-- A Morse spacetime is **reflective** if `I⁺(p) ⊆ I⁺(q) ↔ I⁻(q) ⊆ I⁻(p)` for all `p, q`. -/
def IsMorseReflective (f : M → ℝ) (ζ : ℝ) : Prop :=
  ∀ p q : M, morseFuture I f ζ p ⊆ morseFuture I f ζ q ↔ morsePast I f ζ q ⊆ morsePast I f ζ p

/-- A Morse spacetime is **causally continuous** (`def:CausalContinuity`) if it is
distinguishing and outer continuous. -/
def IsMorseCausallyContinuous (f : M → ℝ) (ζ : ℝ) : Prop :=
  IsMorseDistinguishing I f ζ ∧ IsMorseOuterContinuous I f ζ

variable {I}

theorem isMorseDistinguishing_def (f : M → ℝ) (ζ : ℝ) : IsMorseDistinguishing I f ζ ↔
    (∀ p q : M, morseFuture I f ζ p = morseFuture I f ζ q → p = q) ∧
      (∀ p q : M, morsePast I f ζ p = morsePast I f ζ q → p = q) := by rw [IsMorseDistinguishing]

@[simp, grind =]
theorem isMorseDistinguishing_iff (f : M → ℝ) (ζ : ℝ) : IsMorseDistinguishing I f ζ ↔
    (∀ p q : M, morseFuture I f ζ p = morseFuture I f ζ q → p = q) ∧
      (∀ p q : M, morsePast I f ζ p = morsePast I f ζ q → p = q) := isMorseDistinguishing_def f ζ

theorem isMorseOuterContinuous_def (f : M → ℝ) (ζ : ℝ) : IsMorseOuterContinuous I f ζ ↔
    (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morseFuture I f ζ q)) K →
      ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morseFuture I f ζ p)) K) ∧
    (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morsePast I f ζ q)) K →
      ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morsePast I f ζ p)) K) := Iff.rfl

@[simp, grind =]
theorem isMorseOuterContinuous_iff (f : M → ℝ) (ζ : ℝ) : IsMorseOuterContinuous I f ζ ↔
    (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morseFuture I f ζ q)) K →
      ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morseFuture I f ζ p)) K) ∧
    (∀ (q : M) (K : Set M), IsCompact K → Disjoint (closure (morsePast I f ζ q)) K →
      ∃ U ∈ 𝓝 q, ∀ p ∈ U, Disjoint (closure (morsePast I f ζ p)) K) :=
  isMorseOuterContinuous_def f ζ

theorem isMorseApproximating_def (f : M → ℝ) (ζ : ℝ) : IsMorseApproximating I f ζ ↔
    (∀ q : M, (morsePast I f ζ q).Nonempty →
      morseFuture I f ζ q = interior {x : M | morsePast I f ζ q ⊆ morsePast I f ζ x}) ∧
    (∀ q : M, (morseFuture I f ζ q).Nonempty →
      morsePast I f ζ q = interior {x : M | morseFuture I f ζ q ⊆ morseFuture I f ζ x}) := Iff.rfl

@[simp, grind =]
theorem isMorseApproximating_iff (f : M → ℝ) (ζ : ℝ) : IsMorseApproximating I f ζ ↔
    (∀ q : M, (morsePast I f ζ q).Nonempty →
      morseFuture I f ζ q = interior {x : M | morsePast I f ζ q ⊆ morsePast I f ζ x}) ∧
    (∀ q : M, (morseFuture I f ζ q).Nonempty →
      morsePast I f ζ q = interior {x : M | morseFuture I f ζ q ⊆ morseFuture I f ζ x}) :=
  isMorseApproximating_def f ζ

theorem isMorseReflective_def (f : M → ℝ) (ζ : ℝ) : IsMorseReflective I f ζ ↔
    ∀ p q : M, morseFuture I f ζ p ⊆ morseFuture I f ζ q ↔
      morsePast I f ζ q ⊆ morsePast I f ζ p := Iff.rfl

@[simp, grind =]
theorem isMorseReflective_iff (f : M → ℝ) (ζ : ℝ) : IsMorseReflective I f ζ ↔
    ∀ p q : M, morseFuture I f ζ p ⊆ morseFuture I f ζ q ↔
      morsePast I f ζ q ⊆ morsePast I f ζ p := isMorseReflective_def f ζ

theorem isMorseCausallyContinuous_def (f : M → ℝ) (ζ : ℝ) : IsMorseCausallyContinuous I f ζ ↔
    IsMorseDistinguishing I f ζ ∧ IsMorseOuterContinuous I f ζ := by rw [IsMorseCausallyContinuous]

@[simp, grind =]
theorem isMorseCausallyContinuous_iff (f : M → ℝ) (ζ : ℝ) : IsMorseCausallyContinuous I f ζ ↔
    IsMorseDistinguishing I f ζ ∧ IsMorseOuterContinuous I f ζ := isMorseCausallyContinuous_def f ζ

theorem IsMorseCausallyContinuous.distinguishing {f : M → ℝ} {ζ : ℝ}
    (h : IsMorseCausallyContinuous I f ζ) : IsMorseDistinguishing I f ζ :=
  (isMorseCausallyContinuous_iff f ζ).1 h |>.1

theorem IsMorseCausallyContinuous.outerContinuous {f : M → ℝ} {ζ : ℝ}
    (h : IsMorseCausallyContinuous I f ζ) : IsMorseOuterContinuous I f ζ :=
  (isMorseCausallyContinuous_iff f ζ).1 h |>.2

/-- **Non-reflecting witness breaks outer continuity**: if `I⁺(p) ⊆ I⁺(q)`, `r ∈ I⁻(q)`,
`r ∉ closure (I⁻(p))`, and `p` admits arbitrarily close points in `I⁺(p)`, then outer continuity
fails. -/
theorem not_isMorseOuterContinuous_of_witness {f : M → ℝ} {ζ : ℝ} {p q r : M}
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q)
    (hrq : r ∈ morsePast I f ζ q) (hrp : r ∉ closure (morsePast I f ζ p))
    (hp_fut : ∀ U ∈ 𝓝 p, ∃ p' ∈ U, p' ∈ morseFuture I f ζ p) :
    ¬ IsMorseOuterContinuous I f ζ := by
  intro houter; rw [isMorseOuterContinuous_iff] at houter
  obtain ⟨U, hU, hU_disj⟩ :=
    houter.2 p {r} isCompact_singleton (Set.disjoint_singleton_right.mpr hrp)
  obtain ⟨p', hp'U, hp'fut⟩ := hp_fut U hU
  exact (Set.disjoint_singleton_right.1 (hU_disj p' hp'U)) (subset_closure
    (mem_morsePast_trans ((mem_morsePast_iff_mem_morseFuture f ζ p' q).2 (hpq hp'fut)) hrq))

theorem not_isMorseCausallyContinuous_of_witness {f : M → ℝ} {ζ : ℝ} {p q r : M}
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q)
    (hrq : r ∈ morsePast I f ζ q) (hrp : r ∉ closure (morsePast I f ζ p))
    (hp_fut : ∀ U ∈ 𝓝 p, ∃ p' ∈ U, p' ∈ morseFuture I f ζ p) :
    ¬ IsMorseCausallyContinuous I f ζ :=
  fun hcc ↦ not_isMorseOuterContinuous_of_witness hpq hrq hrp hp_fut hcc.outerContinuous

theorem not_isMorseApproximating_of_witness {f : M → ℝ} {ζ : ℝ} {p q r : M}
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q)
    (hrq : r ∈ morsePast I f ζ q) (hrp : r ∉ closure (morsePast I f ζ p))
    (hp_fut : ∀ U ∈ 𝓝 p, ∃ p' ∈ U, p' ∈ morseFuture I f ζ p) :
    ¬ IsMorseApproximating I f ζ := by
  intro happ; rw [isMorseApproximating_iff] at happ
  obtain ⟨p', -, hp'fut⟩ := hp_fut Set.univ Filter.univ_mem
  have hrq' : r ∈ interior {x : M | morseFuture I f ζ q ⊆ morseFuture I f ζ x} := by
    rw [← happ.2 q ⟨p', hpq hp'fut⟩]; exact hrq
  have hrp' := interior_mono (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hpq.trans hx) hrq'
  rw [← happ.2 p ⟨p', hp'fut⟩] at hrp'; exact hrp (subset_closure hrp')

theorem not_isMorseReflective_of_witness {f : M → ℝ} {ζ : ℝ} {p q r : M}
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q)
    (hrq : r ∈ morsePast I f ζ q) (hrp : r ∉ closure (morsePast I f ζ p)) :
    ¬ IsMorseReflective I f ζ := by
  intro href; rw [isMorseReflective_iff] at href
  exact hrp (subset_closure (((href p q).1 hpq) hrq))

section Bridges

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Under outer continuity, `I⁺(p) ⊆ I⁺(q)` at an interior regular point `p` forces
`I⁻(q) ⊆ closure (I⁻(p))`. -/
theorem mem_closure_morsePast_of_isMorseOuterContinuous {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ζ : ℝ} (hζ : 1 < ζ) (houter : IsMorseOuterContinuous I f ζ) {p q : M}
    (hp_int : I.IsInteriorPoint p) (hp_reg : mvfderiv I f p ≠ 0)
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q) :
    morsePast I f ζ q ⊆ closure (morsePast I f ζ p) := fun r hrq ↦ by
  by_contra hrp
  exact not_isMorseOuterContinuous_of_witness hpq hrq hrp
    (fun _ hU ↦ exists_mem_nhds_mem_morseFuture hf hζ hp_int hp_reg hU) houter

/-- Under outer continuity, `I⁺(p) ⊆ I⁺(q)` at an interior regular point `p` gives
`r ∈ I⁻(p)` for every interior point `r ∈ I⁻(q)`. -/
theorem mem_morsePast_of_isMorseOuterContinuous {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {ζ : ℝ} (hζ : 1 < ζ) (houter : IsMorseOuterContinuous I f ζ) {p q r : M}
    (hp_int : I.IsInteriorPoint p) (hp_reg : mvfderiv I f p ≠ 0)
    (hpq : morseFuture I f ζ p ⊆ morseFuture I f ζ q)
    (hrq : r ∈ morsePast I f ζ q) (hr_int : I.IsInteriorPoint r) :
    r ∈ morsePast I f ζ p := by
  have hcl := mem_closure_morsePast_of_isMorseOuterContinuous hf hζ houter hp_int hp_reg hpq
  have hqr : q ∈ morseFuture I f ζ r := (mem_morsePast_iff_mem_morseFuture f ζ q r).1 hrq
  rw [mem_morseFuture_iff] at hqr
  obtain ⟨u, huv, hu⟩ : ∃ u : M, (∃ γ a b, IsMorseFutureArcOn I f ζ γ a b ∧ γ a = r ∧ γ b = u) ∧
      (u = q ∨ u ∈ morsePast I f ζ q) := by
    induction hqr using Relation.TransGen.head_induction_on with
    | single h1 => exact ⟨q, h1, Or.inl rfl⟩
    | head h1 htail _ => exact ⟨_, h1, Or.inr ((mem_morsePast_iff_mem_morseFuture f ζ q _).2 htail)⟩
  rcases huv with ⟨δ, a, b, harc, rfl, rfl⟩
  obtain ⟨r₁, hr₁_past, hr₁_nhds⟩ :=
    exists_mem_morsePast_nhds_morseFuture_of_isMorseFutureArcOn hf harc hr_int
  have hr₁_q : r₁ ∈ morsePast I f ζ q :=
    hu.elim (fun h ↦ h ▸ hr₁_past) fun h ↦ mem_morsePast_trans h hr₁_past
  obtain ⟨y, hy_fut, hy_past⟩ := (mem_closure_iff_nhds.1 (hcl hr₁_q)) _ hr₁_nhds
  exact mem_morsePast_trans hy_past ((mem_morsePast_iff_mem_morseFuture f ζ y (δ a)).2 hy_fut)

/-- **Outer continuity implies reflectivity at regular points** on a boundaryless smooth
manifold. -/
theorem isMorseReflective_at_of_isMorseOuterContinuous [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {ζ : ℝ} (hζ : 1 < ζ)
    (houter : IsMorseOuterContinuous I f ζ) {p q : M}
    (hp_reg : mvfderiv I f p ≠ 0) (hq_reg : mvfderiv I f q ≠ 0) :
    morseFuture I f ζ p ⊆ morseFuture I f ζ q ↔ morsePast I f ζ q ⊆ morsePast I f ζ p := by
  refine ⟨fun hpq r hrq ↦ mem_morsePast_of_isMorseOuterContinuous hf hζ houter
    BoundarylessManifold.isInteriorPoint hp_reg hpq hrq BoundarylessManifold.isInteriorPoint,
    fun hqp s hps ↦ ?_⟩
  have houter_neg : IsMorseOuterContinuous I (-f) ζ := by
    have hf_eq (x : M) : morseFuture I (-f) ζ x = morsePast I f ζ x :=
      Set.ext (mem_morseFuture_neg_iff f ζ x)
    have hp_eq (x : M) : morsePast I (-f) ζ x = morseFuture I f ζ x :=
      Set.ext (mem_morsePast_neg_iff f ζ x)
    rw [isMorseOuterContinuous_iff] at houter ⊢; simp only [hf_eq, hp_eq]
    exact ⟨houter.2, houter.1⟩
  exact (mem_morsePast_neg_iff f ζ q s).1 <| mem_morsePast_of_isMorseOuterContinuous hf.neg hζ
    houter_neg BoundarylessManifold.isInteriorPoint
    (show mvfderiv I (-f) q ≠ 0 by rwa [mvfderiv_neg, neg_ne_zero])
    (fun x hx ↦ (mem_morseFuture_neg_iff f ζ p x).2 (hqp ((mem_morseFuture_neg_iff f ζ q x).1 hx)))
    ((mem_morsePast_neg_iff f ζ p s).2 hps) BoundarylessManifold.isInteriorPoint

end Bridges
end CausalContinuity

/-! ### 5. Unconditional Positive and Negative Witnesses -/
section Witnesses

/-- On `(ℝ, id)`, `isBoundaryFreeMorse` holds trivially (no critical points). -/
theorem isBoundaryFreeMorse_real_id : IsBoundaryFreeMorse 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  rw [isBoundaryFreeMorse_iff]
  refine ⟨contMDiff_id, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
  · exfalso
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ ↦
      L ((NormedSpace.fromTangentSpace x).symm 1)) hx
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_id, ContinuousLinearMap.id_apply,
      zero_apply] at h1
    norm_num at h1

theorem morseFuture_real_id {ζ : ℝ} (hζ : 1 < ζ) (x : ℝ) :
    morseFuture 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ζ x = Ioi x := by
  ext y
  refine ⟨fun hy ↦ apply_lt_of_mem_morseFuture (contMDiff_id (n := 1)) hy, fun hxy ↦ ?_⟩
  refine morseFuture_of_isMorseFutureArcOn (IsMorseFutureArcOn.of_contMDiffOn hxy
    contMDiff_id.contMDiffOn fun t ht ↦ ?_)
  have hvel : curveVelocityWithin 𝓘(ℝ, ℝ) id (Icc x y) t =
      (NormedSpace.fromTangentSpace t).symm 1 := by
    rw [curveVelocityWithin_eq_derivWithin]
    exact derivWithin_id' t (Icc x y) (uniqueDiffOn_Icc hxy t ht)
  have hgrad : mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t = (NormedSpace.fromTangentSpace t).symm 1 := by
    apply ext_inner_right ℝ; intro v
    rw [inner_mgradient, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_id,
      ContinuousLinearMap.id_apply]
    change (NormedSpace.fromTangentSpace t) v =
      inner ℝ (NormedSpace.fromTangentSpace t ((NormedSpace.fromTangentSpace t).symm 1))
        (NormedSpace.fromTangentSpace t v)
    rw [ContinuousLinearEquiv.apply_symm_apply]; simp
  rw [isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply]; dsimp only [id_eq]
  rw [hvel, hgrad, real_inner_self_eq_norm_sq, norm_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, norm_one, mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_id, ContinuousLinearMap.id_apply,
    one_pow, mul_one]
  exact ⟨by linarith, zero_lt_one⟩

theorem morsePast_real_id {ζ : ℝ} (hζ : 1 < ζ) (x : ℝ) :
    morsePast 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ζ x = Iio x := by
  ext y; rw [mem_morsePast_iff_mem_morseFuture, morseFuture_real_id hζ]; rfl

/-- `(ℝ, id)` is causally continuous for every `ζ > 1`. -/
theorem isMorseCausallyContinuous_real_id {ζ : ℝ} (hζ : 1 < ζ) :
    IsMorseCausallyContinuous 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ζ := by
  rw [isMorseCausallyContinuous_iff, isMorseDistinguishing_iff, isMorseOuterContinuous_iff]
  refine ⟨⟨fun p q hpq ↦ Set.Ioi_injective (by simpa [morseFuture_real_id hζ] using hpq),
      fun p q hpq ↦ Set.Iio_injective (by simpa [morsePast_real_id hζ] using hpq)⟩,
    ⟨fun q K hK hdisj ↦ ?_, fun q K hK hdisj ↦ ?_⟩⟩
  · rw [morseFuture_real_id hζ, closure_Ioi] at hdisj
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ disjoint_empty _⟩
    · obtain ⟨m, hmK, hmmax⟩ := hK.exists_isMaxOn hKne continuousOn_id
      refine ⟨Ioi m, isOpen_Ioi.mem_nhds (lt_of_not_ge fun hqm ↦
        Set.disjoint_left.1 hdisj hqm hmK), fun p hp ↦ ?_⟩
      rw [morseFuture_real_id hζ, closure_Ioi, Set.disjoint_left]
      exact fun z hzp hzK ↦ by
        have hzm : z ≤ m := hmmax hzK
        linarith [mem_Ioi.1 hp, mem_Ici.1 hzp]
  · rw [morsePast_real_id hζ, closure_Iio] at hdisj
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ disjoint_empty _⟩
    · obtain ⟨m, hmK, hmmin⟩ := hK.exists_isMinOn hKne continuousOn_id
      refine ⟨Iio m, isOpen_Iio.mem_nhds (lt_of_not_ge fun hmq ↦
        Set.disjoint_left.1 hdisj hmq hmK), fun p hp ↦ ?_⟩
      rw [morsePast_real_id hζ, closure_Iio, Set.disjoint_left]
      exact fun z hzp hzK ↦ by
        have hmz : m ≤ z := hmmin hzK
        linarith [mem_Iio.1 hp, mem_Iic.1 hzp]

section SlitPlane

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The closed left horizontal ray `(-∞, 0] × {0}` in `ℝ²`. -/
def slitRay : Set E2 := {z | z 1 = 0 ∧ z 0 ≤ 0}

theorem isClosed_slitRay : IsClosed slitRay :=
  (isClosed_singleton.preimage (EuclideanSpace.proj 1).continuous).inter
    (isClosed_Iic.preimage (EuclideanSpace.proj 0).continuous)

/-- The slit plane `ℝ² \ ((-∞, 0] × {0})` as an open submanifold. -/
def slitPlane : Opens E2 := ⟨slitRayᶜ, isClosed_slitRay.isOpen_compl⟩

/-- The height coordinate on `slitPlane`. -/
def slitHeight (z : slitPlane) : ℝ := (z : E2) 1

private noncomputable def slitTangent (z : slitPlane) (v : TangentSpace (𝓡 2) z) : E2 :=
  NormedSpace.fromTangentSpace (z : E2) (tangentSpaceOpenEquiv (I := 𝓡 2) z v)

private theorem contMDiff_slitHeight : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ slitHeight :=
  ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff.contMDiff).comp contMDiff_subtypeVal

private theorem mvfderiv_slitHeight (z : slitPlane) (v : TangentSpace (𝓡 2) z) :
    mvfderiv (𝓡 2) slitHeight z v = (slitTangent z v) 1 := by
  have hfun : slitHeight = (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) ∘ (Subtype.val : slitPlane → E2) :=
    rfl
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, hfun,
    mfderiv_comp z
    (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    mfderiv_eq_fderiv]
  have hf1 : fderiv ℝ (EuclideanSpace.proj 1 : E2 → ℝ) (z : E2) = EuclideanSpace.proj 1 :=
    (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [hf1]; rfl

private theorem slitTangent_mgradient_slitHeight (z : slitPlane)
    (hinner : ∀ a b : TangentSpace (𝓡 2) z,
      inner ℝ a b = inner ℝ (slitTangent z a) (slitTangent z b)) :
    slitTangent z (mgradient (𝓡 2) slitHeight z) = EuclideanSpace.single 1 1 := by
  set u : TangentSpace (𝓡 2) z := (tangentSpaceOpenEquiv (I := 𝓡 2) z).symm
    ((NormedSpace.fromTangentSpace (z : E2)).symm (EuclideanSpace.single 1 1))
  have hm : mgradient (𝓡 2) slitHeight z = u := by
    symm; rw [eq_mgradient_iff]; intro v
    rw [hinner]
    have hu : slitTangent z u = EuclideanSpace.single 1 1 := by
      simp only [slitTangent, u, ContinuousLinearEquiv.apply_symm_apply]
    rw [hu, PiLp.inner_apply, Fin.sum_univ_two, PiLp.single_apply, PiLp.single_apply]
    simp only [Fin.isValue, ↓reduceIte, mul_zero, zero_add, zero_ne_one, mul_one,
      RCLike.inner_apply, conj_trivial]
    exact (mvfderiv_slitHeight z v).symm
  rw [hm]; simp only [slitTangent, u, ContinuousLinearEquiv.apply_symm_apply]

private theorem isMorseFutureTimelikeVector_slitHeight_iff (z : slitPlane)
    (v : TangentSpace (𝓡 2) z)
    (hinner : ∀ a b : TangentSpace (𝓡 2) z,
      inner ℝ a b = inner ℝ (slitTangent z a) (slitTangent z b))
    (hnorm : ∀ w : TangentSpace (𝓡 2) z, ‖w‖ = ‖slitTangent z w‖) :
    IsMorseFutureTimelikeVector (𝓡 2) slitHeight 2 z v ↔
      |(slitTangent z v) 0| < (slitTangent z v) 1 := by
  have hgnorm : ‖mgradient (𝓡 2) slitHeight z‖ = 1 := by
    rw [hnorm, slitTangent_mgradient_slitHeight z hinner, PiLp.norm_single, norm_one]
  have hvnorm : ‖v‖ ^ 2 = (slitTangent z v) 0 ^ 2 + (slitTangent z v) 1 ^ 2 := by
    rw [hnorm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply, hgnorm, one_pow, one_mul,
    real_inner_self_eq_norm_sq, hvnorm, mvfderiv_slitHeight]
  exact ⟨fun ⟨h1, h2⟩ ↦ abs_lt.2 (abs_lt_of_sq_lt_sq' (by linarith) h2.le),
    fun h ↦ ⟨by linarith [sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2], (abs_nonneg _).trans_lt h⟩⟩

private theorem mvfderiv_slitHeight_ne_zero (z : slitPlane) :
    mvfderiv (𝓡 2) slitHeight z ≠ 0 := by
  intro hz
  have hd := congrArg (fun L ↦ L ((tangentSpaceOpenEquiv (I := 𝓡 2) z).symm
    ((NormedSpace.fromTangentSpace (z : E2)).symm (EuclideanSpace.single 1 1)))) hz
  rw [mvfderiv_slitHeight, zero_apply] at hd
  have h1 : slitTangent z ((tangentSpaceOpenEquiv (I := 𝓡 2) z).symm
      ((NormedSpace.fromTangentSpace (z : E2)).symm (EuclideanSpace.single 1 1))) =
      EuclideanSpace.single 1 1 := by
    simp only [slitTangent, ContinuousLinearEquiv.apply_symm_apply]
  rw [h1, PiLp.single_apply] at hd; norm_num at hd

theorem isBoundaryFreeMorse_slitHeight : IsBoundaryFreeMorse (𝓡 2) slitHeight := by
  rw [isBoundaryFreeMorse_iff]
  exact ⟨contMDiff_slitHeight, fun _ _ ↦ BoundarylessManifold.isInteriorPoint,
    fun z hz ↦ (mvfderiv_slitHeight_ne_zero z hz).elim⟩

private theorem slitPlane_arc_cone {γ : ℝ → slitPlane} {a b : ℝ}
    (h : IsMorseFutureArcOn (𝓡 2) slitHeight 2 γ a b) :
    |((γ b : E2) 0) - ((γ a : E2) 0)| < ((γ b : E2) 1) - ((γ a : E2) 1) := by
  let x₀ : ℝ → ℝ := fun t ↦ (γ t : E2) 0; let x₁ : ℝ → ℝ := fun t ↦ (γ t : E2) 1
  have hderiv_pos : ∀ t ∈ Ioo a b, 0 < deriv (x₁ - x₀) t ∧ 0 < deriv (x₁ + x₀) t := by
    intro t ht
    have hγ_md := (h.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
    set w := slitTangent (γ t) (curveVelocity (𝓡 2) γ t)
    have hval_md := (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).comp t hγ_md
    have hvel_val : HasDerivAt (fun s ↦ (γ s : E2)) w t := by
      have hw : curveVelocity (𝓡 2) (Subtype.val ∘ γ) t =
          (NormedSpace.fromTangentSpace (γ t : E2)).symm w := by
        rw [curveVelocity_apply, mfderiv_comp t
          (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hγ_md]
        change (mfderiv (𝓡 2) (𝓡 2) Subtype.val (γ t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = _
        rw [mfderiv_subtype_val]; dsimp only [w, slitTangent]
        rw [ContinuousLinearEquiv.symm_apply_apply, curveVelocity_apply]; rfl
      have hhas := hasMFDerivAt_curveVelocity hval_md; rw [hw] at hhas
      exact hasDerivAt_iff_hasFDerivAt.2 hhas.hasFDerivAt
    have hd₀ : HasDerivAt x₀ (w 0) t :=
      (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hvel_val
    have hd₁ : HasDerivAt x₁ (w 1) t :=
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hvel_val
    have hcone := (isMorseFutureTimelikeVector_slitHeight_iff (γ t) _
      (fun a b ↦ by rw [inner_tangentSpace_open (I := 𝓡 2) slitPlane (γ t)]; rfl)
      (fun a ↦ by rw [norm_tangentSpace_open, norm_tangentSpace_vectorSpace]; rfl)).1
      (h.vel_Ioo ht)
    rw [(hd₁.sub hd₀).deriv, (hd₁.add hd₀).deriv]
    exact ⟨by linarith [(abs_lt.1 hcone).2], by linarith [(abs_lt.1 hcone).1]⟩
  have hc0 : ContinuousOn x₀ (Icc a b) :=
    (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).continuous.comp_continuousOn
      (continuous_subtypeVal.comp_continuousOn h.continuousOn)
  have hc1 : ContinuousOn x₁ (Icc a b) :=
    (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).continuous.comp_continuousOn
      (continuous_subtypeVal.comp_continuousOn h.continuousOn)
  have h1 := (strictMonoOn_of_deriv_pos (convex_Icc a b) (hc1.sub hc0) fun t ht ↦
    (hderiv_pos t (by rwa [← interior_Icc])).1)
      (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt
  have h2 := (strictMonoOn_of_deriv_pos (convex_Icc a b) (hc1.add hc0) fun t ht ↦
    (hderiv_pos t (by rwa [← interior_Icc])).2)
      (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2; exact abs_lt.2 ⟨by linarith, by linarith⟩

private theorem slitPlane_morseFuture_cone {u w : slitPlane}
    (h : w ∈ morseFuture (𝓡 2) slitHeight 2 u) :
    |((w : E2) 0) - ((u : E2) 0)| < ((w : E2) 1) - ((u : E2) 1) := by
  rw [mem_morseFuture_iff] at h
  induction h with
  | single h1 => rcases h1 with ⟨γ, a, b, harc, rfl, rfl⟩; exact slitPlane_arc_cone harc
  | tail _ h2 ih =>
    rcases h2 with ⟨γ, a, b, harc, hga, hgb⟩
    have hstep := slitPlane_arc_cone harc; rw [hga, hgb] at hstep
    simpa only [sub_add_sub_cancel] using (abs_add_le _ _).trans_lt (add_lt_add hstep ih)

private theorem slitPlane_morseFuture_of_segment {u w : slitPlane}
    (hcone : |((w : E2) 0) - ((u : E2) 0)| < ((w : E2) 1) - ((u : E2) 1))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (u : E2) + t • ((w : E2) - u) ∈ slitPlane) :
    w ∈ morseFuture (𝓡 2) slitHeight 2 u := by
  let γ : ℝ → slitPlane := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) 1 then ⟨(u : E2) + t • ((w : E2) - u), hseg t ht⟩ else u
  have hval : EqOn (Subtype.val ∘ γ) (fun t : ℝ ↦ (u : E2) + t • ((w : E2) - u)) (Icc 0 1) :=
    fun t ht ↦ by simp only [Function.comp_apply, γ]; split_ifs; rfl
  have hsm_val : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (Subtype.val ∘ γ) (Icc 0 1) :=
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn).congr hval
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc 0 1) := fun t ht ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ (Icc 0 1) t).1 (hsm_val t ht)
  have harc := IsMorseFutureArcOn.of_contMDiffOn zero_lt_one hsm fun t ht ↦ by
    rw [isMorseFutureTimelikeVector_slitHeight_iff (γ t) _
      (fun a b ↦ by rw [inner_tangentSpace_open (I := 𝓡 2) slitPlane (γ t)]; rfl)
      (fun a ↦ by rw [norm_tangentSpace_open, norm_tangentSpace_vectorSpace]; rfl)]
    have hd_line : HasDerivAt (fun s : ℝ ↦ (u : E2) + s • ((w : E2) - u)) ((w : E2) - u) t := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const ((w : E2) - u)).const_add (u : E2)
    have hval_deriv : HasDerivWithinAt (Subtype.val ∘ γ) ((w : E2) - u) (Icc 0 1) t :=
      hd_line.hasDerivWithinAt.congr hval (hval ht)
    have hhas := (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt t (hasMFDerivWithinAt_curveVelocityWithin
        ((hsm t ht).mdifferentiableWithinAt (by simp)))
    have h1 : HasDerivWithinAt (Subtype.val ∘ γ)
        (slitTangent (γ t) (curveVelocityWithin (𝓡 2) γ (Icc 0 1) t)) (Icc 0 1) t := by
      refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (hhas.congr_mfderiv
        (ContinuousLinearMap.ext fun c ↦ ?_)).hasFDerivWithinAt
      let r : ℝ := (1 : ℝ →L[ℝ] ℝ) c
      change (mfderiv (𝓡 2) (𝓡 2) Subtype.val (γ t))
        (r • curveVelocityWithin (𝓡 2) γ (Icc 0 1) t) =
        r • slitTangent (γ t) (curveVelocityWithin (𝓡 2) γ (Icc 0 1) t)
      rw [map_smul, mfderiv_subtype_val]; rfl
    have hud := uniqueDiffOn_Icc zero_lt_one t ht
    rw [(h1.derivWithin hud).symm.trans (hval_deriv.derivWithin hud)]
    simpa only [PiLp.sub_apply] using hcone
  have h0 : γ 0 = u := by ext1; simp [γ]
  have h1 : γ 1 = w := by ext1; simp [γ]
  exact h0 ▸ h1 ▸ morseFuture_of_isMorseFutureArcOn harc

/-- The slit plane `ℝ² \ ((-∞, 0] × {0})` is an unconditional negative witness for outer
continuity (and hence causal continuity), approximating, and reflectivity. -/
theorem not_isMorseOuterContinuous_slitPlane : ¬ IsMorseOuterContinuous (𝓡 2) slitHeight 2 := by
  have hmk : ∀ a b : ℝ, ¬ (b = 0 ∧ a ≤ 0) → (!₂[a, b] : E2) ∈ slitPlane :=
    fun a b h ⟨h1, h0⟩ ↦ h ⟨by simpa using h1, by simpa using h0⟩
  let p : slitPlane := ⟨!₂[-1, 1], hmk _ _ (by norm_num)⟩
  let q : slitPlane := ⟨!₂[0, -1], hmk _ _ (by norm_num)⟩
  let r : slitPlane := ⟨!₂[0, -2], hmk _ _ (by norm_num)⟩
  have hpq : morseFuture (𝓡 2) slitHeight 2 p ⊆ morseFuture (𝓡 2) slitHeight 2 q := by
    intro z hz; have hcone := slitPlane_morseFuture_cone hz
    change |((z : E2) 0) - -1| < ((z : E2) 1) - 1 at hcone
    set z0 : ℝ := (z : E2) 0; set z1 : ℝ := (z : E2) 1
    set x₀ : ℝ := (max 0 (z0 - z1) + min 1 (z0 + z1)) / 2
    have hmax_lt : max 0 (z0 - z1) < min 1 (z0 + z1) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [(abs_lt.1 hcone).1]⟩,
        ⟨by linarith [(abs_lt.1 hcone).2], by linarith [(abs_nonneg (z0 - -1)).trans_lt hcone]⟩⟩
    have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; linarith [le_max_left 0 (z0 - z1), hmax_lt]
    have hx₀_lt1 : x₀ < 1 := by dsimp only [x₀]; linarith [min_le_left 1 (z0 + z1), hmax_lt]
    have hx₀_gt : z0 - z1 < x₀ := by dsimp only [x₀]; linarith [le_max_right 0 (z0 - z1), hmax_lt]
    have hx₀_lt : x₀ < z0 + z1 := by dsimp only [x₀]; linarith [min_le_right 1 (z0 + z1), hmax_lt]
    let m₀ : slitPlane := ⟨!₂[x₀, 0], hmk _ _ fun ⟨_, hle⟩ ↦ by change x₀ ≤ 0 at hle; linarith⟩
    have hcone_m₀ : |x₀ - 0| < 0 - (-1) := abs_lt.2 ⟨by linarith, by linarith⟩
    have hm₀ : m₀ ∈ morseFuture (𝓡 2) slitHeight 2 q := by
      refine slitPlane_morseFuture_of_segment hcone_m₀ fun t _ ⟨ht1, ht0⟩ ↦ ?_
      dsimp only [m₀, q] at ht1 ht0; change -1 + t * (0 - (-1)) = 0 at ht1
      change 0 + t * (x₀ - 0) ≤ 0 at ht0; have ht_eq : t = 1 := by linarith
      subst ht_eq; linarith
    have hcone_zm : |z0 - x₀| < z1 - 0 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hzm : z ∈ morseFuture (𝓡 2) slitHeight 2 m₀ := by
      refine slitPlane_morseFuture_of_segment hcone_zm fun t _ ⟨ht1, ht0⟩ ↦ ?_
      dsimp only [m₀] at ht1 ht0; change 0 + t * (z1 - 0) = 0 at ht1
      change x₀ + t * (z0 - x₀) ≤ 0 at ht0
      have hz1_gt : 1 < z1 := by linarith [(abs_nonneg (z0 - -1)).trans_lt hcone]
      have ht_eq : t = 0 := (mul_eq_zero.1 (show t * z1 = 0 by linarith)).resolve_right
        (by linarith); subst ht_eq; linarith
    exact mem_morseFuture_trans hm₀ hzm
  have hrq : r ∈ morsePast (𝓡 2) slitHeight 2 q := by
    rw [mem_morsePast_iff_mem_morseFuture]
    refine slitPlane_morseFuture_of_segment (by change |(0 : ℝ) - 0| < -1 - (-2); norm_num)
      fun t ht ⟨ht1, _⟩ ↦ by change -2 + t * (-1 - (-2)) = 0 at ht1; linarith [ht.1, ht.2]
  have hrp : r ∉ closure (morsePast (𝓡 2) slitHeight 2 p) := by
    have hsub : morsePast (𝓡 2) slitHeight 2 p ⊆ {w : slitPlane | 0 < (w : E2) 1} := by
      intro w hw; by_contra hwle; have hwle' : (w : E2) 1 ≤ 0 := not_lt.1 (by simpa using hwle)
      rw [mem_morsePast_iff_mem_morseFuture] at hw
      obtain ⟨γ, a, b, hpiece, ha, hb⟩ := exists_isMorseFutureTimelikePieceOn_of_mem_morseFuture hw
      have hcont : ContinuousOn (fun t ↦ (γ t : E2) 1) (Icc a b) :=
        (EuclideanSpace.proj 1).continuous.comp_continuousOn
          (continuous_subtypeVal.comp_continuousOn hpiece.continuousOn)
      obtain ⟨t₀, ht₀, ht₀_eq⟩ := intermediate_value_Icc hpiece.lt.le hcont
        (show (0 : ℝ) ∈ Icc ((fun t ↦ (γ t : E2) 1) a) ((fun t ↦ (γ t : E2) 1) b) from
          ⟨by dsimp only; rw [ha]; exact hwle',
            by dsimp only; rw [hb]; change (0 : ℝ) ≤ 1; norm_num⟩)
      have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀.2 fun htb ↦ by
        dsimp only at ht₀_eq; rw [htb, hb] at ht₀_eq
        change (1 : ℝ) = 0 at ht₀_eq; norm_num at ht₀_eq
      have hp_fut : p ∈ morseFuture (𝓡 2) slitHeight 2 (γ t₀) :=
        hb ▸ morseFuture_of_isMorseFutureTimelikePieceOn (hpiece.mono ht₀.1 ht₀_lt le_rfl)
      have hcone := slitPlane_morseFuture_cone hp_fut
      change |-1 - (γ t₀ : E2) 0| < 1 - (γ t₀ : E2) 1 at hcone
      rw [show (γ t₀ : E2) 1 = 0 from ht₀_eq] at hcone
      exact (γ t₀).property ⟨ht₀_eq, (by linarith [(abs_lt.1 hcone).1] : (γ t₀ : E2) 0 ≤ 0)⟩
    have hcl := closure_minimal (hsub.trans fun _ hw ↦ hw.le)
      (isClosed_Ici.preimage ((EuclideanSpace.proj 1).continuous.comp continuous_subtypeVal))
    intro hmem; have hr1 : 0 ≤ (r : E2) 1 := hcl hmem; change (0 : ℝ) ≤ -2 at hr1; norm_num at hr1
  exact not_isMorseOuterContinuous_of_witness hpq hrq hrp fun _ hU ↦
    exists_mem_nhds_mem_morseFuture contMDiff_slitHeight one_lt_two
      BoundarylessManifold.isInteriorPoint (mvfderiv_slitHeight_ne_zero p) hU

end SlitPlane
end Witnesses

/-! ### 6. The Borde--Sorkin Conjecture -/
section BordeSorkin
/-- **The Borde--Sorkin conjecture** (shown false in dimension four): a compact connected
boundary-free Morse spacetime `(M, h, f, ζ)` (`ζ > 1`) is causally continuous if and only if
every critical point of `f` has Morse index and Morse coindex both different from `1`. -/
def BordeSorkinConjecture.{u, v} : Prop := ∀ (n : ℕ) [NeZero n] (H : Type u) (M : Type v)
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (ζ : ℝ), IsBoundaryFreeMorse I f → 1 < ζ → (IsMorseCausallyContinuous I f ζ ↔
      ∀ x : M, mvfderiv I f x = 0 → manifoldMorseIndex I f x ≠ 1 ∧ morseCoindex I f x ≠ 1)

theorem bordeSorkinConjecture_def.{u, v} :
    BordeSorkinConjecture.{u, v} ↔ ∀ (n : ℕ) [NeZero n] (H : Type u) (M : Type v)
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (ζ : ℝ), IsBoundaryFreeMorse I f → 1 < ζ → (IsMorseCausallyContinuous I f ζ ↔
      ∀ x : M, mvfderiv I f x = 0 → manifoldMorseIndex I f x ≠ 1 ∧ morseCoindex I f x ≠ 1) :=
  Iff.rfl

theorem bordeSorkinConjecture_iff.{u, v} :
    BordeSorkinConjecture.{u, v} ↔ ∀ (n : ℕ) [NeZero n] (H : Type u) (M : Type v)
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (ζ : ℝ), IsBoundaryFreeMorse I f → 1 < ζ → (IsMorseCausallyContinuous I f ζ ↔
      ∀ x : M, mvfderiv I f x = 0 → manifoldMorseIndex I f x ≠ 1 ∧ morseCoindex I f x ≠ 1) :=
  bordeSorkinConjecture_def

end BordeSorkin
end Lorentzian
end
