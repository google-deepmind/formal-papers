module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.SphereMap

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Iteration, Escaping Sets, Singular Values, Class $\mathcal{B}$, and Critical Exponents

This module develops the foundational dynamical objects for transcendental and rational meromorphic
maps $f : \mathbb{C} \to \widehat{\mathbb{C}}$ represented on $\mathbb{C}$:

1. Normal-form iteration via `Dynamics.meroEval` (`toMeromorphicNFOn f Set.univ`), infinite
   pole-free forward orbits `Dynamics.HasInfiniteMeromorphicOrbit`, analyticity of iterates along
   infinite orbits, and exact bridges to `TauCeti.RiemannSurface.sphereMap`.
2. Escaping sets `Dynamics.meromorphicEscapingSet`, threshold eventually-large sets
   `Dynamics.meromorphicEventuallyLargeSet` (formulated via `Filter.liminf` in `ℝ≥0∞`), and
   orbit-restricted escaping sets `Dynamics.meromorphicOrbitInSet`, together with the intersection
   identities $\bigcap_{R > 0} \mathcal{I}_R(f) = \bigcap_{k \in \mathbb{N}} \mathcal{I}_k(f) =
   \mathcal{I}(f)$.
3. Finite-value critical points `Dynamics.meromorphicCriticalPoints`, critical values
   `Dynamics.meromorphicCriticalValues`, asymptotic values in `OnePoint ℂ`
   `Dynamics.IsMeromorphicAsymptoticValue`, finite asymptotic and singular sets
   `Dynamics.finiteAsymptoticValues` and `Dynamics.finiteSingularValues`, the Eremenko–Lyubich
   bounded-type class `Dynamics.InClassB`, and explicit membership/non-membership witnesses
   (`Complex.exp`, `z ↦ z / 2`, `z ↦ (z - 1)⁻¹`, and `z ↦ Complex.exp z - z`).
4. Pole sets `Dynamics.meromorphicPoles` and `Dynamics.meromorphicPolesLE`, the principal-part pole
   scale `Dynamics.poleScale` with its limit characterization, cofinite multiplicity upper limits
   `Dynamics.maxPoleMultiplicityLimsup` and `Dynamics.poleMultiplicityLimsupLE`, and the
   Bergweiler–Kotus–Mayer–Urbański pole series `Dynamics.poleSeriesSummable` and critical exponents
   `Dynamics.poleSeriesCriticalExponentOn`, `Dynamics.poleSeriesCriticalExponent`, and
   `Dynamics.poleSeriesCriticalExponentLE`.

## Main declarations

* `Dynamics.meroEval`, `Dynamics.HasInfiniteMeromorphicOrbit`,
  `Dynamics.meroEval_eq_self`, `Dynamics.analyticAt_meroEval`,
  `Dynamics.sphereMap_eq_infty_iff_poleMultiplicity_pos`,
  `Dynamics.sphereMap_eq_coe_meroEval`, `Dynamics.meroEval_eq_affineChart_sphereMap`
* `Dynamics.meromorphicEscapingSet`, `Dynamics.meromorphicEventuallyLargeSet`,
  `Dynamics.meromorphicOrbitInSet`,
  `Dynamics.biInter_pos_meromorphicEventuallyLargeSet_eq_escapingSet`,
  `Dynamics.iInter_nat_meromorphicEventuallyLargeSet_eq_escapingSet`
* `Dynamics.meromorphicCriticalPoints`, `Dynamics.meromorphicCriticalValues`,
  `Dynamics.IsMeromorphicAsymptoticValue`, `Dynamics.finiteAsymptoticValues`,
  `Dynamics.finiteSingularValues`, `Dynamics.InClassB`,
  `Dynamics.inClassB_exp`, `Dynamics.inClassB_div_two`, `Dynamics.inClassB_inv_sub_one`,
  `Dynamics.not_inClassB_exp_sub_id`
* `Dynamics.meromorphicPoles`, `Dynamics.meromorphicPolesLE`, `Dynamics.poleScale`,
  `Dynamics.maxPoleMultiplicityLimsup`, `Dynamics.poleMultiplicityLimsupLE`,
  `Dynamics.poleSeriesSummable`, `Dynamics.poleSeriesCriticalExponentOn`,
  `Dynamics.poleSeriesCriticalExponent`, `Dynamics.poleSeriesCriticalExponentLE`,
  `Dynamics.not_poleSeriesSummable_of_nonpos`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1.1: Normal-Form Evaluation, Sphere-Map Bridge, and Infinite Orbits -/

section MeroEval

private lemma differentiable_analyticAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    AnalyticAt ℂ f z :=
  hf.differentiableOn.analyticAt (s := Set.univ) (z := z) Filter.univ_mem

private lemma differentiable_meromorphicOn {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MeromorphicOn f Set.univ :=
  fun z _ ↦ (differentiable_analyticAt hf z).meromorphicAt

/-- Canonical normal-form evaluation $f_{\mathrm{nf}} : \mathbb{C} \to \mathbb{C}$ of a map
$f : \mathbb{C} \to \mathbb{C}$, defined as `toMeromorphicNFOn f Set.univ`. At every non-pole of a
meromorphic function it fills any removable singularity analytically; at poles it takes `0`. -/
noncomputable def meroEval (f : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn f Set.univ

/-- Definitional formula for `Dynamics.meroEval`. -/
theorem meroEval_def (f : ℂ → ℂ) : meroEval f = toMeromorphicNFOn f Set.univ := by rfl

/-- Characterization of when `Dynamics.meroEval f` equals `f` globally. -/
@[simp]
theorem meroEval_eq_self_iff {f : ℂ → ℂ} : meroEval f = f ↔ MeromorphicNFOn f Set.univ := by
  rw [meroEval_def, toMeromorphicNFOn_eq_self]

/-- If `f` is already in meromorphic normal form on `ℂ`, then `meroEval f = f`. -/
theorem meroEval_eq_self {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) : meroEval f = f :=
  meroEval_eq_self_iff.mpr hf

/-- `meroEval f` is always in meromorphic normal form on `ℂ`. -/
theorem meromorphicNFOn_meroEval (f : ℂ → ℂ) : MeromorphicNFOn (meroEval f) Set.univ := by
  rw [meroEval_def]; exact meromorphicNFOn_toMeromorphicNFOn f Set.univ

/-- `meroEval` is idempotent. -/
@[simp]
theorem meroEval_meroEval (f : ℂ → ℂ) : meroEval (meroEval f) = meroEval f :=
  meroEval_eq_self (meromorphicNFOn_meroEval f)

/-- Every globally complex-differentiable (entire) map equals its `meroEval`. -/
theorem _root_.Differentiable.meroEval_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    meroEval f = f :=
  meroEval_eq_self fun z _ ↦ (differentiable_analyticAt hf z).meromorphicNFAt

/-- `meroEval` of a constant map is that constant map. -/
@[simp]
theorem meroEval_const (c : ℂ) : meroEval (fun _ ↦ c) = fun _ ↦ c :=
  (differentiable_const c).meroEval_eq

/-- `meroEval` of the identity map is the identity map. -/
@[simp]
theorem meroEval_id : meroEval (id : ℂ → ℂ) = id :=
  differentiable_id.meroEval_eq

/-- If `f` is meromorphic on `ℂ`, then `meroEval f` is meromorphic on `ℂ`. -/
theorem _root_.MeromorphicOn.meromorphicOn_meroEval {f : ℂ → ℂ} (_hf : MeromorphicOn f Set.univ) :
    MeromorphicOn (meroEval f) Set.univ :=
  (meromorphicNFOn_meroEval f).meromorphicOn

/-- If `f` is meromorphic on `ℂ`, `meroEval f` agrees with `f` on a punctured neighborhood of every
point `z : ℂ`. -/
theorem _root_.MeromorphicOn.meroEval_eventuallyEq_nhdsNE {f : ℂ → ℂ}
    (hf : MeromorphicOn f Set.univ) (z : ℂ) :
    meroEval f =ᶠ[𝓝[≠] z] f := by
  rw [meroEval_def]; exact hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)

private lemma poleMultiplicity_eq_zero_iff_meromorphicOrderAt_nonneg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicOn f Set.univ) :
    poleMultiplicity f z = 0 ↔ 0 ≤ meromorphicOrderAt f z := by
  rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hf (mem_univ z)]
  rcases eq_or_ne (meromorphicOrderAt f z) ⊤ with htop | hne
  · simp [htop]
  · lift meromorphicOrderAt f z to ℤ using hne with k hk
    simp only [WithTop.untop₀_coe, Int.toNat_eq_zero, WithTop.coe_nonneg]; omega

private lemma poleMultiplicity_pos_iff_meromorphicOrderAt_neg {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicOn f Set.univ) :
    0 < poleMultiplicity f z ↔ meromorphicOrderAt f z < 0 := by
  rw [← not_le (a := (0 : WithTop ℤ)),
    ← poleMultiplicity_eq_zero_iff_meromorphicOrderAt_nonneg hf]
  omega

/-- Whenever `poleMultiplicity f z = 0`, `meroEval f` is complex analytic at `z`. -/
theorem analyticAt_meroEval {f : ℂ → ℂ} {z : ℂ} (hz : poleMultiplicity f z = 0) :
    AnalyticAt ℂ (meroEval f) z := by
  by_cases hf : MeromorphicOn f Set.univ
  · have hord : 0 ≤ meromorphicOrderAt (meroEval f) z := by
      rw [meroEval_def, meromorphicOrderAt_toMeromorphicNFOn hf (mem_univ z)]
      exact (poleMultiplicity_eq_zero_iff_meromorphicOrderAt_nonneg hf).mp hz
    exact ((meromorphicNFOn_meroEval f) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      hord
  · rw [meroEval_def, toMeromorphicNFOn_of_not_meromorphicOn hf]; exact analyticAt_const

/-- For `f` meromorphic on `ℂ`, `meroEval f` is analytic at `z` iff `poleMultiplicity f z = 0`. -/
theorem analyticAt_meroEval_iff {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicOn f Set.univ) :
    AnalyticAt ℂ (meroEval f) z ↔ poleMultiplicity f z = 0 := by
  refine ⟨fun han ↦ ?_, analyticAt_meroEval⟩
  rw [poleMultiplicity_eq_zero_iff_meromorphicOrderAt_nonneg hf,
    ← meromorphicOrderAt_toMeromorphicNFOn hf (mem_univ z), ← meroEval_def]
  exact ((meromorphicNFOn_meroEval f) (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mpr han

/-- At any pole (`0 < poleMultiplicity f z`), `meroEval f z = 0`. -/
theorem meroEval_eq_zero_of_poleMultiplicity_pos {f : ℂ → ℂ} {z : ℂ}
    (hz : 0 < poleMultiplicity f z) : meroEval f z = 0 := by
  by_cases hf : MeromorphicOn f Set.univ
  · rcases meromorphicNFAt_iff_analyticAt_or.mp ((meromorphicNFOn_meroEval f) (mem_univ z)) with
      han | ⟨_, _, hz0⟩
    · exact absurd ((analyticAt_meroEval_iff hf).mp han) hz.ne'
    · exact hz0
  · simp [meroEval_def, hf]

/-- Passing from `f` to `meroEval f` preserves pole multiplicities everywhere when `f` is
meromorphic on `ℂ`. -/
@[simp]
theorem poleMultiplicity_meroEval {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (z : ℂ) :
    poleMultiplicity (meroEval f) z = poleMultiplicity f z := by
  rw [poleMultiplicity_def, poleMultiplicity_def, meroEval_def,
    MeromorphicOn.divisor_of_toMeromorphicNFOn hf]

private lemma rs_meromorphicAt_of_meromorphicOn {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (z : ℂ) : TauCeti.RiemannSurface.MeromorphicAt f z := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def]; simpa using hf z (mem_univ z)

private lemma rs_meromorphicOrderAt_eq_of_complex (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.RiemannSurface.meromorphicOrderAt f z = meromorphicOrderAt f z := by
  simp [TauCeti.RiemannSurface.meromorphicOrderAt_def]

/-- For `f` meromorphic on `ℂ`, `TauCeti.RiemannSurface.sphereMap f z = ∞` iff
`0 < poleMultiplicity f z`. -/
theorem sphereMap_eq_infty_iff_poleMultiplicity_pos {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (z : ℂ) :
    TauCeti.RiemannSurface.sphereMap f z = (∞ : OnePoint ℂ) ↔ 0 < poleMultiplicity f z := by
  rw [TauCeti.RiemannSurface.sphereMap_eq_infty_iff (rs_meromorphicAt_of_meromorphicOn hf z),
    rs_meromorphicOrderAt_eq_of_complex, poleMultiplicity_pos_iff_meromorphicOrderAt_neg hf]

/-- At a non-pole (`poleMultiplicity f z = 0`) of a meromorphic function `f` on `ℂ`,
`TauCeti.RiemannSurface.sphereMap f z` equals `(meroEval f z : OnePoint ℂ)`. -/
theorem sphereMap_eq_coe_meroEval {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {z : ℂ}
    (hz : poleMultiplicity f z = 0) :
    TauCeti.RiemannSurface.sphereMap f z = (meroEval f z : OnePoint ℂ) := by
  rw [TauCeti.RiemannSurface.sphereMap_eq_coe_iff (rs_meromorphicAt_of_meromorphicOn hf z)]
  exact (((analyticAt_meroEval hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hf.meroEval_eventuallyEq_nhdsNE z))

/-- For `f` meromorphic on `ℂ`, `meroEval f z` is everywhere the `OnePoint.affineChart` reading of
`TauCeti.RiemannSurface.sphereMap f z`. -/
theorem meroEval_eq_affineChart_sphereMap {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (z : ℂ) :
    meroEval f z = OnePoint.affineChart (TauCeti.RiemannSurface.sphereMap f z) := by
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z) with hz0 | hzpos
  · rw [sphereMap_eq_coe_meroEval hf hz0, OnePoint.affineChart_coe]
  · rw [meroEval_eq_zero_of_poleMultiplicity_pos hzpos,
      (sphereMap_eq_infty_iff_poleMultiplicity_pos hf z).mpr hzpos, OnePoint.affineChart_infty]

/-- Replacing `f` by `meroEval f` leaves `TauCeti.RiemannSurface.sphereMap` unchanged at every
point when `f` is meromorphic on `ℂ`. -/
@[simp]
theorem sphereMap_meroEval {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (z : ℂ) :
    TauCeti.RiemannSurface.sphereMap (meroEval f) z = TauCeti.RiemannSurface.sphereMap f z := by
  rcases Nat.eq_zero_or_pos (poleMultiplicity f z) with hz0 | hzpos
  · have hz0' : poleMultiplicity (meroEval f) z = 0 := by rwa [poleMultiplicity_meroEval hf]
    rw [sphereMap_eq_coe_meroEval hf.meromorphicOn_meroEval hz0', meroEval_meroEval,
      sphereMap_eq_coe_meroEval hf hz0]
  · have hzpos' : 0 < poleMultiplicity (meroEval f) z := by rwa [poleMultiplicity_meroEval hf]
    rw [(sphereMap_eq_infty_iff_poleMultiplicity_pos hf.meromorphicOn_meroEval z).mpr hzpos',
      (sphereMap_eq_infty_iff_poleMultiplicity_pos hf z).mpr hzpos]

/-- A point $z \in \mathbb{C}$ has an infinite meromorphic forward orbit under $f$ if none of its
forward iterates $(f_{\mathrm{nf}})^{[n]}(z)$ ($n \in \mathbb{N}$) is a pole of $f$. -/
def HasInfiniteMeromorphicOrbit (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ n : ℕ, poleMultiplicity f ((meroEval f)^[n] z) = 0

/-- Definitional formula for `Dynamics.HasInfiniteMeromorphicOrbit`. -/
theorem hasInfiniteMeromorphicOrbit_def (f : ℂ → ℂ) (z : ℂ) :
    HasInfiniteMeromorphicOrbit f z = ∀ n : ℕ, poleMultiplicity f ((meroEval f)^[n] z) = 0 := by
  rfl

/-- Characterization of `Dynamics.HasInfiniteMeromorphicOrbit`. -/
@[simp, grind =]
theorem hasInfiniteMeromorphicOrbit_iff {f : ℂ → ℂ} {z : ℂ} :
    HasInfiniteMeromorphicOrbit f z ↔ ∀ n : ℕ, poleMultiplicity f ((meroEval f)^[n] z) = 0 := by
  rfl

/-- Along an infinite meromorphic forward orbit, every iterate avoids poles. -/
theorem HasInfiniteMeromorphicOrbit.poleMultiplicity_iterate_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hz : HasInfiniteMeromorphicOrbit f z) (n : ℕ) :
    poleMultiplicity f ((meroEval f)^[n] z) = 0 := hz n

/-- One-step characterization of `Dynamics.HasInfiniteMeromorphicOrbit`. -/
theorem hasInfiniteMeromorphicOrbit_step_iff {f : ℂ → ℂ} {z : ℂ} :
    HasInfiniteMeromorphicOrbit f z ↔
      poleMultiplicity f z = 0 ∧ HasInfiniteMeromorphicOrbit f (meroEval f z) := by
  rw [hasInfiniteMeromorphicOrbit_iff, hasInfiniteMeromorphicOrbit_iff]
  refine ⟨fun h ↦ ⟨h 0, fun n ↦ ?_⟩, fun ⟨h0, hstep⟩ n ↦ ?_⟩
  · simpa only [Function.iterate_succ_apply] using h (n + 1)
  · cases n with
    | zero => exact h0
    | succ n => simpa only [Function.iterate_succ_apply] using hstep n

/-- If `z` has an infinite meromorphic forward orbit under `f`, then `(meroEval f)^[n]` is complex
analytic at `z` for every `n : ℕ`. -/
theorem HasInfiniteMeromorphicOrbit.analyticAt_iterate {f : ℂ → ℂ} {z : ℂ}
    (hz : HasInfiniteMeromorphicOrbit f z) (n : ℕ) :
    AnalyticAt ℂ ((meroEval f)^[n]) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih => rw [Function.iterate_succ']; exact (analyticAt_meroEval (hz n)).comp ih

/-- Every globally complex-differentiable (entire) map has infinite meromorphic forward orbits at
every point of `ℂ`. -/
theorem _root_.Differentiable.hasInfiniteMeromorphicOrbit {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (z : ℂ) : HasInfiniteMeromorphicOrbit f z := fun n ↦
  poleMultiplicity_eq_zero_of_analyticAt (differentiable_analyticAt hf ((meroEval f)^[n] z))

/-- Positive witness for `Dynamics.HasInfiniteMeromorphicOrbit`. -/
theorem exists_hasInfiniteMeromorphicOrbit :
    ∃ (f : ℂ → ℂ) (z : ℂ), HasInfiniteMeromorphicOrbit f z :=
  ⟨Complex.exp, 0, Complex.differentiable_exp.hasInfiniteMeromorphicOrbit 0⟩

private lemma meromorphicOrderAt_inv_sub_const (a : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ (z - a)⁻¹) a = (-1 : ℤ) := by
  have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - a) a := analyticAt_id.sub analyticAt_const
  have hord : meromorphicOrderAt (fun z : ℂ ↦ z - a) a = (1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hsub.meromorphicAt]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, by filter_upwards; simp⟩
  rw [fun_meromorphicOrderAt_inv, hord]; rfl

private lemma meromorphicOn_inv_sub_const (a : ℂ) :
    MeromorphicOn (fun z : ℂ ↦ (z - a)⁻¹) Set.univ := fun _ _ ↦
  ((analyticAt_id.sub analyticAt_const).meromorphicAt).fun_inv

private lemma poleMultiplicity_inv_sub_self (a : ℂ) :
    poleMultiplicity (fun z : ℂ ↦ (z - a)⁻¹) a = 1 := by
  rw [poleMultiplicity_def,
    MeromorphicOn.divisor_apply (meromorphicOn_inv_sub_const a) (mem_univ a),
    meromorphicOrderAt_inv_sub_const a]
  rfl

/-- Negative witness for `Dynamics.HasInfiniteMeromorphicOrbit`: the pole `1` of `z ↦ (z - 1)⁻¹`
terminates immediately at step `0`. -/
theorem not_hasInfiniteMeromorphicOrbit_inv_sub_one :
    ¬ HasInfiniteMeromorphicOrbit (fun z : ℂ ↦ (z - 1)⁻¹) 1 := by
  intro h
  have h0 := hasInfiniteMeromorphicOrbit_iff.mp h 0
  simp only [Function.iterate_zero_apply, poleMultiplicity_inv_sub_self] at h0
  exact one_ne_zero h0

/-- Negative witness existence for `Dynamics.HasInfiniteMeromorphicOrbit`. -/
theorem exists_not_hasInfiniteMeromorphicOrbit :
    ∃ (f : ℂ → ℂ) (z : ℂ), ¬ HasInfiniteMeromorphicOrbit f z :=
  ⟨fun z ↦ (z - 1)⁻¹, 1, not_hasInfiniteMeromorphicOrbit_inv_sub_one⟩

end MeroEval

/-! ### Section 1.2: Escaping Sets, Eventually Large Sets, and Orbit-Restricted Escaping Sets -/

section EscapingSets

/-- The meromorphic escaping set $\mathcal{I}(f)$ of $f : \mathbb{C} \to \mathbb{C}$: all points
$z \in \mathbb{C}$ with an infinite meromorphic forward orbit whose iterates diverge in norm to
$+\infty$. -/
def meromorphicEscapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
    Tendsto (fun n : ℕ ↦ ‖(meroEval f)^[n] z‖) atTop atTop}

/-- Definitional formula for `Dynamics.meromorphicEscapingSet`. -/
theorem meromorphicEscapingSet_def (f : ℂ → ℂ) :
    meromorphicEscapingSet f =
      {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
        Tendsto (fun n : ℕ ↦ ‖(meroEval f)^[n] z‖) atTop atTop} := by rfl

/-- Membership characterization for `Dynamics.meromorphicEscapingSet`. -/
@[simp, grind =]
theorem mem_meromorphicEscapingSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ meromorphicEscapingSet f ↔
      HasInfiniteMeromorphicOrbit f z ∧
        Tendsto (fun n : ℕ ↦ ‖(meroEval f)^[n] z‖) atTop atTop := by rfl

/-- One-step invariance characterization of `Dynamics.meromorphicEscapingSet`. -/
theorem mem_meromorphicEscapingSet_step_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ meromorphicEscapingSet f ↔
      poleMultiplicity f z = 0 ∧ meroEval f z ∈ meromorphicEscapingSet f := by
  rw [mem_meromorphicEscapingSet_iff, mem_meromorphicEscapingSet_iff,
    hasInfiniteMeromorphicOrbit_step_iff, and_assoc]
  refine and_congr_right' (and_congr_right fun _ ↦ ?_)
  simpa only [Function.iterate_succ_apply] using
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ ‖(meroEval f)^[n] z‖) 1).symm

/-- For an entire function `f`, `meromorphicEscapingSet f` is simply `{z | ‖f^[n] z‖ → ∞}`. -/
theorem _root_.Differentiable.mem_meromorphicEscapingSet_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} :
    z ∈ meromorphicEscapingSet f ↔ Tendsto (fun n : ℕ ↦ ‖f^[n] z‖) atTop atTop := by
  rw [Dynamics.mem_meromorphicEscapingSet_iff, hf.meroEval_eq]
  exact and_iff_right (hf.hasInfiniteMeromorphicOrbit z)

/-- The eventually large set $\mathcal{I}_R(f)$ at threshold $R \in \mathbb{R}$, defined via
`Filter.liminf` in `ℝ≥0∞` to avoid conditionally complete real `liminf` coboundedness issues. -/
def meromorphicEventuallyLargeSet (f : ℂ → ℂ) (R : ℝ) : Set ℂ :=
  {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
    ENNReal.ofReal R ≤ Filter.liminf (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) atTop}

/-- Definitional formula for `Dynamics.meromorphicEventuallyLargeSet`. -/
theorem meromorphicEventuallyLargeSet_def (f : ℂ → ℂ) (R : ℝ) :
    meromorphicEventuallyLargeSet f R =
      {z : ℂ | HasInfiniteMeromorphicOrbit f z ∧
        ENNReal.ofReal R ≤ Filter.liminf (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) atTop} := by
  rfl

/-- Membership characterization for `Dynamics.meromorphicEventuallyLargeSet`. -/
@[simp, grind =]
theorem mem_meromorphicEventuallyLargeSet_iff {f : ℂ → ℂ} {R : ℝ} {z : ℂ} :
    z ∈ meromorphicEventuallyLargeSet f R ↔
      HasInfiniteMeromorphicOrbit f z ∧
        ENNReal.ofReal R ≤ Filter.liminf (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) atTop := by
  rfl

/-- `meromorphicEventuallyLargeSet f R` is antitone in `R`. -/
theorem antitone_meromorphicEventuallyLargeSet (f : ℂ → ℂ) :
    Antitone (meromorphicEventuallyLargeSet f) := fun _ _ hR _ h ↦ by
  rw [mem_meromorphicEventuallyLargeSet_iff] at h ⊢
  exact ⟨h.1, (ENNReal.ofReal_le_ofReal hR).trans h.2⟩

/-- Every escaping point lies in `meromorphicEventuallyLargeSet f R` for every `R : ℝ`. -/
theorem meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet (f : ℂ → ℂ) (R : ℝ) :
    meromorphicEscapingSet f ⊆ meromorphicEventuallyLargeSet f R := by
  intro z hz
  rw [mem_meromorphicEscapingSet_iff] at hz
  rw [mem_meromorphicEventuallyLargeSet_iff]
  refine ⟨hz.1, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal R ≤ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞) := by
    filter_upwards [hz.2 (Filter.Ici_mem_atTop R)] with n hn
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    simpa using hn
  simpa only [liminf_const] using liminf_le_liminf hev

/-- One-step invariance characterization of `Dynamics.meromorphicEventuallyLargeSet`. -/
theorem mem_meromorphicEventuallyLargeSet_step_iff {f : ℂ → ℂ} {R : ℝ} {z : ℂ} :
    z ∈ meromorphicEventuallyLargeSet f R ↔
      poleMultiplicity f z = 0 ∧ meroEval f z ∈ meromorphicEventuallyLargeSet f R := by
  rw [mem_meromorphicEventuallyLargeSet_iff, mem_meromorphicEventuallyLargeSet_iff,
    hasInfiniteMeromorphicOrbit_step_iff, and_assoc]
  refine and_congr_right' (and_congr_right fun _ ↦ ?_)
  have hshift := Filter.liminf_nat_add (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) 1
  simp only [Function.iterate_succ_apply] at hshift
  rw [← hshift]

/-- For an entire function `f`, `z ∈ meromorphicEventuallyLargeSet f R` omits the vacuous pole-free
orbit condition. -/
theorem _root_.Differentiable.mem_meromorphicEventuallyLargeSet_iff {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {R : ℝ} {z : ℂ} :
    z ∈ meromorphicEventuallyLargeSet f R ↔
      ENNReal.ofReal R ≤ Filter.liminf (fun n : ℕ ↦ (‖f^[n] z‖₊ : ℝ≥0∞)) atTop := by
  rw [Dynamics.mem_meromorphicEventuallyLargeSet_iff, hf.meroEval_eq]
  exact and_iff_right (hf.hasInfiniteMeromorphicOrbit z)

/-- The intersection of `meromorphicEventuallyLargeSet f R` over all `R > 0` equals
`meromorphicEscapingSet f`. -/
theorem biInter_pos_meromorphicEventuallyLargeSet_eq_escapingSet (f : ℂ → ℂ) :
    (⋂ (R : ℝ) (_ : 0 < R), meromorphicEventuallyLargeSet f R) = meromorphicEscapingSet f := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_iInter₂ fun R _ ↦ meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet f R)
  simp only [mem_iInter, mem_meromorphicEventuallyLargeSet_iff] at hz
  rw [mem_meromorphicEscapingSet_iff]
  refine ⟨(hz 1 one_pos).1, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  let R : ℝ := max 1 (M + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hlt : ENNReal.ofReal M < Filter.liminf (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) atTop :=
    lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr
        (lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)))
      (hz R hR_pos).2
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with n hn
  have hle : ENNReal.ofReal M ≤ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞) := hn.le
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at hle
  simpa using hle

/-- The countable intersection $\bigcap_{k \in \mathbb{N}} \mathcal{I}_k(f)$ equals
`meromorphicEscapingSet f`. -/
theorem iInter_nat_meromorphicEventuallyLargeSet_eq_escapingSet (f : ℂ → ℂ) :
    (⋂ k : ℕ, meromorphicEventuallyLargeSet f k) = meromorphicEscapingSet f := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_iInter fun k ↦ meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet f k)
  simp only [mem_iInter, mem_meromorphicEventuallyLargeSet_iff] at hz
  rw [mem_meromorphicEscapingSet_iff]
  refine ⟨(hz 0).1, Filter.tendsto_atTop.mpr fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 M)
  have hk_pos : (0 : ℝ) < k := (le_max_left 0 M).trans_lt hk
  have hlt : ENNReal.ofReal M < Filter.liminf (fun n : ℕ ↦ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞)) atTop :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr ((le_max_right 0 M).trans_lt hk))
      (hz k).2
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with n hn
  have hle : ENNReal.ofReal M ≤ (‖(meroEval f)^[n] z‖₊ : ℝ≥0∞) := hn.le
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at hle
  simpa using hle

/-- The countable intersection $\bigcap_{k \in \mathbb{N}} \mathcal{I}_{k + 1}(f)$ equals
`meromorphicEscapingSet f`. -/
theorem iInter_nat_add_one_meromorphicEventuallyLargeSet_eq_escapingSet (f : ℂ → ℂ) :
    (⋂ k : ℕ, meromorphicEventuallyLargeSet f ((k : ℝ) + 1)) = meromorphicEscapingSet f := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (subset_iInter fun k ↦
      meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet f ((k : ℝ) + 1))
  rw [← iInter_nat_meromorphicEventuallyLargeSet_eq_escapingSet]
  simp only [mem_iInter] at hz ⊢
  intro k
  cases k with
  | zero =>
    simpa using antitone_meromorphicEventuallyLargeSet f zero_le_one (by simpa using hz 0)
  | succ k => simpa [Nat.cast_add, Nat.cast_one] using hz k

/-- The orbit-restricted escaping set $\mathcal{I}(f, U)$ consisting of escaping points whose
forward iterates $(f_{\mathrm{nf}})^{[n]}(z)$ lie in $U$ for all $n \ge N$ for some $N \ge 1$. -/
def meromorphicOrbitInSet (f : ℂ → ℂ) (U : Set ℂ) : Set ℂ :=
  {z ∈ meromorphicEscapingSet f | ∃ N ≥ 1, ∀ n ≥ N, (meroEval f)^[n] z ∈ U}

/-- Definitional formula for `Dynamics.meromorphicOrbitInSet`. -/
theorem meromorphicOrbitInSet_def (f : ℂ → ℂ) (U : Set ℂ) :
    meromorphicOrbitInSet f U =
      {z ∈ meromorphicEscapingSet f | ∃ N ≥ 1, ∀ n ≥ N, (meroEval f)^[n] z ∈ U} := by rfl

/-- Membership characterization for `Dynamics.meromorphicOrbitInSet`. -/
@[simp, grind =]
theorem mem_meromorphicOrbitInSet_iff {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ} :
    z ∈ meromorphicOrbitInSet f U ↔
      z ∈ meromorphicEscapingSet f ∧ ∃ N ≥ 1, ∀ n ≥ N, (meroEval f)^[n] z ∈ U := by rfl

/-- Every point of `meromorphicOrbitInSet f U` belongs to `meromorphicEscapingSet f`. -/
theorem meromorphicOrbitInSet_subset_escapingSet (f : ℂ → ℂ) (U : Set ℂ) :
    meromorphicOrbitInSet f U ⊆ meromorphicEscapingSet f := fun _ h ↦
  (mem_meromorphicOrbitInSet_iff.mp h).1

/-- `meromorphicOrbitInSet f U` is monotone in the target region `U`. -/
theorem meromorphicOrbitInSet_mono {f : ℂ → ℂ} {U V : Set ℂ} (hUV : U ⊆ V) :
    meromorphicOrbitInSet f U ⊆ meromorphicOrbitInSet f V := fun _ h ↦ by
  rcases mem_meromorphicOrbitInSet_iff.mp h with ⟨hesc, N, hN1, hN⟩
  exact mem_meromorphicOrbitInSet_iff.mpr ⟨hesc, N, hN1, fun n hn ↦ hUV (hN n hn)⟩

/-- Restricting orbits to `Set.univ` recovers the full escaping set. -/
@[simp]
theorem meromorphicOrbitInSet_univ (f : ℂ → ℂ) :
    meromorphicOrbitInSet f Set.univ = meromorphicEscapingSet f := by
  ext z; simp only [mem_meromorphicOrbitInSet_iff, mem_univ, implies_true, and_true]
  exact and_iff_left ⟨1, le_rfl⟩

/-- Restricting orbits to `∅` gives the empty set. -/
@[simp]
theorem meromorphicOrbitInSet_empty (f : ℂ → ℂ) : meromorphicOrbitInSet f ∅ = ∅ := by
  ext z; simp only [mem_meromorphicOrbitInSet_iff, mem_empty_iff_false, iff_false, not_and,
    not_exists]
  exact fun _ N hN1 hN ↦ hN N le_rfl

/-- Positive non-vacuity witness: `1` escapes under `z ↦ 2 * z`. -/
theorem one_mem_meromorphicEscapingSet_mul_two :
    (1 : ℂ) ∈ meromorphicEscapingSet (fun z : ℂ ↦ 2 * z) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ 2 * z) := differentiable_id.const_mul 2
  rw [hd.mem_meromorphicEscapingSet_iff]
  have hit : ∀ n : ℕ, ((fun z : ℂ ↦ 2 * z)^[n] 1) = (2 : ℂ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ', Function.comp_apply, ih, pow_succ']
  simp_rw [hit, norm_pow, Complex.norm_ofNat]
  exact tendsto_pow_atTop_atTop_of_one_lt one_lt_two

/-- Negative non-tautology witness: `0` is fixed by `z ↦ 2 * z` and hence does not escape. -/
theorem zero_notMem_meromorphicEscapingSet_mul_two :
    (0 : ℂ) ∉ meromorphicEscapingSet (fun z : ℂ ↦ 2 * z) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ 2 * z) := differentiable_id.const_mul 2
  rw [hd.mem_meromorphicEscapingSet_iff]
  have hit : ∀ n : ℕ, ((fun z : ℂ ↦ 2 * z)^[n] 0) = 0 := fun n ↦
    Function.IsFixedPt.iterate (by simp [Function.IsFixedPt]) n
  simp_rw [hit, norm_zero]
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds

end EscapingSets

/-! ### Section 1.3: Singular Values and Eremenko–Lyubich Class $\mathcal{B}$ -/

section ClassB

/-- Finite-value critical points $\mathcal{C}(f)$ of $f$: when $f$ is meromorphic on $\mathbb{C}$,
those non-poles $c \in \mathbb{C}$ where $(f_{\mathrm{nf}})'(c) = 0$. -/
def meromorphicCriticalPoints (f : ℂ → ℂ) : Set ℂ :=
  {c : ℂ | MeromorphicOn f Set.univ ∧ poleMultiplicity f c = 0 ∧ deriv (meroEval f) c = 0}

/-- Definitional formula for `Dynamics.meromorphicCriticalPoints`. -/
theorem meromorphicCriticalPoints_def (f : ℂ → ℂ) :
    meromorphicCriticalPoints f =
      {c : ℂ | MeromorphicOn f Set.univ ∧ poleMultiplicity f c = 0 ∧ deriv (meroEval f) c = 0} := by
  rfl

/-- Membership characterization for `Dynamics.meromorphicCriticalPoints`. -/
@[simp, grind =]
theorem mem_meromorphicCriticalPoints_iff {f : ℂ → ℂ} {c : ℂ} :
    c ∈ meromorphicCriticalPoints f ↔
      MeromorphicOn f Set.univ ∧ poleMultiplicity f c = 0 ∧ deriv (meroEval f) c = 0 := by rfl

/-- Finite critical values $\mathrm{CV}(f) := f_{\mathrm{nf}}(\mathcal{C}(f))$ of $f$. -/
noncomputable def meromorphicCriticalValues (f : ℂ → ℂ) : Set ℂ :=
  meroEval f '' meromorphicCriticalPoints f

/-- Definitional formula for `Dynamics.meromorphicCriticalValues`. -/
theorem meromorphicCriticalValues_def (f : ℂ → ℂ) :
    meromorphicCriticalValues f = meroEval f '' meromorphicCriticalPoints f := by rfl

/-- Membership characterization for `Dynamics.meromorphicCriticalValues`. -/
@[simp, grind =]
theorem mem_meromorphicCriticalValues_iff {f : ℂ → ℂ} {w : ℂ} :
    w ∈ meromorphicCriticalValues f ↔ ∃ c ∈ meromorphicCriticalPoints f, meroEval f c = w := by rfl

/-- For an entire function `f`, `meromorphicCriticalPoints f = {c | deriv f c = 0}`. -/
theorem _root_.Differentiable.meromorphicCriticalPoints_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    meromorphicCriticalPoints f = {c : ℂ | deriv f c = 0} := by
  ext c
  simp [mem_meromorphicCriticalPoints_iff, differentiable_meromorphicOn hf, hf.meroEval_eq,
    poleMultiplicity_eq_zero_of_analyticAt (differentiable_analyticAt hf c)]

/-- For an entire function `f`, `meromorphicCriticalValues f = f '' {c | deriv f c = 0}`. -/
theorem _root_.Differentiable.meromorphicCriticalValues_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    meromorphicCriticalValues f = f '' {c : ℂ | deriv f c = 0} := by
  rw [meromorphicCriticalValues_def, hf.meromorphicCriticalPoints_eq, hf.meroEval_eq]

/-- A point $b \in \widehat{\mathbb{C}}$ (`OnePoint ℂ`) is a meromorphic asymptotic value of $f$ if
$f$ is meromorphic on $\mathbb{C}$ and there exists a continuous curve $\gamma : \mathbb{R} \to
\mathbb{C}$ diverging to $\infty$ in norm along which `TauCeti.RiemannSurface.sphereMap f (γ t)`
converges to $b$ as $t \to +\infty$. -/
def IsMeromorphicAsymptoticValue (f : ℂ → ℂ) (b : OnePoint ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧
    ∃ γ : ℝ → ℂ, Continuous γ ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
      Tendsto (fun t ↦ TauCeti.RiemannSurface.sphereMap f (γ t)) atTop (𝓝 b)

/-- Definitional formula for `Dynamics.IsMeromorphicAsymptoticValue`. -/
theorem isMeromorphicAsymptoticValue_def (f : ℂ → ℂ) (b : OnePoint ℂ) :
    IsMeromorphicAsymptoticValue f b =
      (MeromorphicOn f Set.univ ∧
        ∃ γ : ℝ → ℂ, Continuous γ ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
          Tendsto (fun t ↦ TauCeti.RiemannSurface.sphereMap f (γ t)) atTop (𝓝 b)) := by rfl

/-- Characterization of `Dynamics.IsMeromorphicAsymptoticValue`. -/
@[simp, grind =]
theorem isMeromorphicAsymptoticValue_iff {f : ℂ → ℂ} {b : OnePoint ℂ} :
    IsMeromorphicAsymptoticValue f b ↔
      MeromorphicOn f Set.univ ∧
        ∃ γ : ℝ → ℂ, Continuous γ ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
          Tendsto (fun t ↦ TauCeti.RiemannSurface.sphereMap f (γ t)) atTop (𝓝 b) := by rfl

/-- Set of finite asymptotic values $\mathrm{AV}_{\mathrm{fin}}(f) \subseteq \mathbb{C}$ of $f$. -/
def finiteAsymptoticValues (f : ℂ → ℂ) : Set ℂ :=
  {w : ℂ | IsMeromorphicAsymptoticValue f (w : OnePoint ℂ)}

/-- Definitional formula for `Dynamics.finiteAsymptoticValues`. -/
theorem finiteAsymptoticValues_def (f : ℂ → ℂ) :
    finiteAsymptoticValues f = {w : ℂ | IsMeromorphicAsymptoticValue f (w : OnePoint ℂ)} := by rfl

/-- Membership characterization for `Dynamics.finiteAsymptoticValues`. -/
@[simp, grind =]
theorem mem_finiteAsymptoticValues_iff {f : ℂ → ℂ} {w : ℂ} :
    w ∈ finiteAsymptoticValues f ↔ IsMeromorphicAsymptoticValue f (w : OnePoint ℂ) := by rfl

/-- Characterization of finite asymptotic values via continuous pole-free curves tending to $\infty$
along which `meroEval f` converges in `ℂ`. -/
theorem mem_finiteAsymptoticValues_iff_exists_pole_free_curve {f : ℂ → ℂ}
    (hf : MeromorphicOn f Set.univ) {w : ℂ} :
    w ∈ finiteAsymptoticValues f ↔
      ∃ γ : ℝ → ℂ, Continuous γ ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
        (∀ t, poleMultiplicity f (γ t) = 0) ∧ Tendsto (fun t ↦ meroEval f (γ t)) atTop (𝓝 w) := by
  rw [mem_finiteAsymptoticValues_iff, isMeromorphicAsymptoticValue_iff]
  refine ⟨fun ⟨_, γ, hγc, hγ_inf, hγw⟩ ↦ ?_,
    fun ⟨γ, hγc, hγ_inf, hγp, hγw⟩ ↦ ⟨hf, γ, hγc, hγ_inf, ?_⟩⟩
  · have hev : ∀ᶠ t in atTop, TauCeti.RiemannSurface.sphereMap f (γ t) ≠ (∞ : OnePoint ℂ) :=
      hγw.eventually (isClosed_infty.isOpen_compl.mem_nhds (coe_ne_infty w))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    let γ' : ℝ → ℂ := fun t ↦ γ (max t T)
    have hmax_top : Tendsto (fun t : ℝ ↦ max t T) atTop atTop :=
      Filter.tendsto_atTop_mono (fun t ↦ le_max_left t T) tendsto_id
    have hp : ∀ t, poleMultiplicity f (γ' t) = 0 := fun t ↦ by
      by_contra hne
      exact hT (max t T) (le_max_right t T)
        ((sphereMap_eq_infty_iff_poleMultiplicity_pos hf (γ' t)).mpr (Nat.pos_of_ne_zero hne))
    refine ⟨γ', hγc.comp (continuous_id.max continuous_const), hγ_inf.comp hmax_top, hp, ?_⟩
    have hcoe : Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ fun t ↦ meroEval f (γ' t))
        atTop (𝓝 (w : OnePoint ℂ)) :=
      (hγw.comp hmax_top).congr fun t ↦ sphereMap_eq_coe_meroEval hf (hp t)
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.mpr hcoe
  · exact ((OnePoint.continuous_coe.tendsto w).comp hγw).congr fun t ↦
      (sphereMap_eq_coe_meroEval hf (hγp t)).symm

/-- Set of finite singular values $S_{\mathrm{fin}}(f) := \mathrm{CV}(f) \cup
\mathrm{AV}_{\mathrm{fin}}(f) \subseteq \mathbb{C}$. -/
noncomputable def finiteSingularValues (f : ℂ → ℂ) : Set ℂ :=
  meromorphicCriticalValues f ∪ finiteAsymptoticValues f

/-- Definitional formula for `Dynamics.finiteSingularValues`. -/
theorem finiteSingularValues_def (f : ℂ → ℂ) :
    finiteSingularValues f = meromorphicCriticalValues f ∪ finiteAsymptoticValues f := by rfl

/-- Membership characterization for `Dynamics.finiteSingularValues`. -/
@[simp, grind =]
theorem mem_finiteSingularValues_iff {f : ℂ → ℂ} {w : ℂ} :
    w ∈ finiteSingularValues f ↔
      w ∈ meromorphicCriticalValues f ∨ w ∈ finiteAsymptoticValues f := by rfl

/-- A map $f : \mathbb{C} \to \mathbb{C}$ belongs to the Eremenko–Lyubich class $\mathcal{B}$ (or is
of bounded singular type) if it is meromorphic on $\mathbb{C}$ and its set of finite singular values
$S_{\mathrm{fin}}(f)$ is bounded. -/
def InClassB (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ Bornology.IsBounded (finiteSingularValues f)

/-- Definitional formula for `Dynamics.InClassB`. -/
theorem inClassB_def (f : ℂ → ℂ) :
    InClassB f = (MeromorphicOn f Set.univ ∧ Bornology.IsBounded (finiteSingularValues f)) := by rfl

/-- Characterization of `Dynamics.InClassB`. -/
@[simp, grind =]
theorem inClassB_iff {f : ℂ → ℂ} :
    InClassB f ↔ MeromorphicOn f Set.univ ∧ Bornology.IsBounded (finiteSingularValues f) := by rfl

/-- Every function in class $\mathcal{B}$ is meromorphic on `ℂ`. -/
theorem InClassB.meromorphicOn {f : ℂ → ℂ} (hf : InClassB f) : MeromorphicOn f Set.univ :=
  (inClassB_iff.mp hf).1

/-- Every function in class $\mathcal{B}$ has bounded finite singular set. -/
theorem InClassB.isBounded_finiteSingularValues {f : ℂ → ℂ} (hf : InClassB f) :
    Bornology.IsBounded (finiteSingularValues f) :=
  (inClassB_iff.mp hf).2

/-- Every function in class $\mathcal{B}$ has bounded `closure (finiteSingularValues f)`. -/
theorem InClassB.isBounded_closure_finiteSingularValues {f : ℂ → ℂ} (hf : InClassB f) :
    Bornology.IsBounded (closure (finiteSingularValues f)) :=
  hf.isBounded_finiteSingularValues.closure

/-- Every function in class $\mathcal{B}$ admits a positive radius $R_0 > 0$ such that
`finiteSingularValues f ⊆ Metric.ball 0 (R₀ / 2)` and
`closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀`. -/
theorem InClassB.exists_radius_finiteSingularValues_subset_ball {f : ℂ → ℂ} (hf : InClassB f) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ finiteSingularValues f ⊆ Metric.ball 0 (R₀ / 2) ∧
      closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀ := by
  obtain ⟨r, hr⟩ := hf.isBounded_finiteSingularValues.subset_ball (0 : ℂ)
  let R₀ : ℝ := 2 * max r 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hsub : finiteSingularValues f ⊆ Metric.ball 0 (R₀ / 2) :=
    hr.trans (Metric.ball_subset_ball (by dsimp [R₀]; linarith [le_max_left r 1]))
  have hcl : closure (finiteSingularValues f) ⊆ Metric.ball 0 R₀ :=
    (closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (half_lt_self hR₀_pos))
  exact ⟨R₀, hR₀_pos, hsub, hcl⟩

/-- At any non-pole `z` of a meromorphic function `f` whose value `meroEval f z` avoids
`meromorphicCriticalValues f`, the derivative `deriv (meroEval f) z` is nonzero. -/
theorem _root_.MeromorphicOn.deriv_meroEval_ne_zero {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {z : ℂ} (hz : poleMultiplicity f z = 0) (hnc : meroEval f z ∉ meromorphicCriticalValues f) :
    deriv (meroEval f) z ≠ 0 := fun hd ↦
  hnc (mem_meromorphicCriticalValues_iff.mpr ⟨z, mem_meromorphicCriticalPoints_iff.mpr ⟨hf, hz, hd⟩,
    rfl⟩)

/-! #### Explicit examples in and outside class $\mathcal{B}$ -/

/-- `Complex.exp` has no critical points. -/
@[simp]
theorem meromorphicCriticalPoints_exp : meromorphicCriticalPoints Complex.exp = ∅ := by
  rw [Complex.differentiable_exp.meromorphicCriticalPoints_eq]; ext c; simp [Complex.exp_ne_zero]

/-- `Complex.exp` has no critical values. -/
@[simp]
theorem meromorphicCriticalValues_exp : meromorphicCriticalValues Complex.exp = ∅ := by
  simp [meromorphicCriticalValues_def]

/-- `∞` is a meromorphic asymptotic value of `Complex.exp`. -/
theorem isMeromorphicAsymptoticValue_exp_infty :
    IsMeromorphicAsymptoticValue Complex.exp (∞ : OnePoint ℂ) := by
  rw [isMeromorphicAsymptoticValue_iff]
  refine ⟨differentiable_meromorphicOn Complex.differentiable_exp, fun t : ℝ ↦ (t : ℂ),
    Complex.continuous_ofReal, ?_, ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_abs_atTop_atTop.congr fun t ↦ (Complex.norm_real t).symm
  · have hcoe : ∀ t : ℝ,
        TauCeti.RiemannSurface.sphereMap Complex.exp (t : ℂ) = (Complex.exp t : OnePoint ℂ) :=
      fun _ ↦ TauCeti.RiemannSurface.sphereMap_of_continuousAt Complex.continuous_exp.continuousAt
    simp_rw [hcoe]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact.symm,
      ← tendsto_norm_atTop_iff_cobounded]
    exact Real.tendsto_exp_atTop.congr fun t ↦ by simp [Complex.norm_exp]

/-- The finite asymptotic value set of `Complex.exp` is `{0}`. -/
@[simp]
theorem finiteAsymptoticValues_exp : finiteAsymptoticValues Complex.exp = {0} := by
  have hm := differentiable_meromorphicOn Complex.differentiable_exp
  ext w
  rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve hm,
    Complex.differentiable_exp.meroEval_eq]
  refine ⟨fun ⟨γ, hγc, hγ_inf, _, hγw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [mem_singleton_iff]
    by_contra hw0
    have hdiv : Tendsto (fun t ↦ Complex.exp (γ t) / w) atTop (𝓝 1) := by
      simpa [div_self hw0] using hγw.div_const w
    have hball_slit : Metric.ball (1 : ℂ) (1 / 2) ⊆ Complex.slitPlane := fun z hz ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |(z - 1).re| < 1 / 2 :=
        (Complex.abs_re_le_norm (z - 1)).trans_lt (by simpa [dist_eq_norm] using hz)
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith [(abs_lt.mp hre).1]
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      (hdiv (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
    let I_T := Ici T
    let L : I_T → ℂ := fun t ↦ Complex.log (Complex.exp (γ t.val) / w)
    have hLc : Continuous L := Continuous.clog
      ((Complex.continuous_exp.comp (hγc.comp continuous_subtypeVal)).div_const w)
      (fun t ↦ hball_slit (hT t.val t.property))
    let k : I_T → ℂ := fun t ↦ (γ t.val - Complex.log w - L t) / (2 * Real.pi * Complex.I)
    have hkc : Continuous k :=
      (((hγc.comp continuous_subtypeVal).sub continuous_const).sub hLc).div_const _
    have hk_int : ∀ t : I_T, ∃ n : ℤ, k t = n := fun t ↦ by
      have hne0 : Complex.exp (γ t.val) / w ≠ 0 :=
        div_ne_zero (Complex.exp_ne_zero _) hw0
      have hexp1 : Complex.exp (γ t.val - Complex.log w - L t) = 1 := by
        rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hw0, Complex.exp_log hne0]
        field_simp [hw0, Complex.exp_ne_zero (γ t.val)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      exact ⟨n, by dsimp [k]; rw [hn]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]⟩
    have hk_loc : IsLocallyConstant k := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro t
      obtain ⟨n, hn⟩ := hk_int t
      filter_upwards [hkc.continuousAt
        (Metric.ball_mem_nhds (k t) (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
      obtain ⟨m, hm'⟩ := hk_int s
      rw [Set.mem_preimage, Metric.mem_ball, hn, hm'] at hs
      rw [hn, hm']
      have hmn : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
        simpa [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] using hs
      have h1 : |(m - n : ℤ)| < (1 : ℤ) := by
        exact_mod_cast hmn.trans (by norm_num : (1 / 2 : ℝ) < 1)
      rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp h1)]
    have : PreconnectedSpace I_T := Subtype.preconnectedSpace isPreconnected_Ici
    have hk_const : ∀ t : I_T, k t = k ⟨T, le_rfl⟩ := fun t ↦
      hk_loc.apply_eq_of_preconnectedSpace t ⟨T, le_rfl⟩
    have hL_lim : Tendsto (fun t : ℝ ↦ Complex.log (Complex.exp (γ t) / w)) atTop (𝓝 0) := by
      simpa only [Complex.log_one] using hdiv.clog Complex.one_mem_slitPlane
    let c₀ : ℂ := Complex.log w + k ⟨T, le_rfl⟩ * (2 * Real.pi * Complex.I)
    have hγ_lim : Tendsto γ atTop (𝓝 c₀) := by
      refine (by simpa using tendsto_const_nhds.add hL_lim :
        Tendsto (fun t : ℝ ↦ c₀ + Complex.log (Complex.exp (γ t) / w)) atTop (𝓝 c₀)).congr' ?_
      filter_upwards [Filter.Ici_mem_atTop T] with t ht
      have hkt := hk_const ⟨t, ht⟩
      dsimp [k, L] at hkt
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hsub := (div_eq_iff hpi).mp hkt
      dsimp [c₀]; linear_combination -hsub
    exact not_tendsto_atTop_of_tendsto_nhds hγ_lim.norm
      (tendsto_norm_atTop_iff_cobounded.mpr hγ_inf)
  · rw [mem_singleton_iff] at hw; subst hw
    refine ⟨fun t : ℝ ↦ -(t : ℂ), Complex.continuous_ofReal.neg, ?_,
      fun t ↦ Complex.differentiable_exp.hasInfiniteMeromorphicOrbit (-(t : ℂ)) 0, ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_abs_atTop_atTop.congr fun t ↦ by simp
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t ↦ by simp [Complex.norm_exp]

/-- The finite singular value set of `Complex.exp` is `{0}`. -/
@[simp]
theorem finiteSingularValues_exp : finiteSingularValues Complex.exp = {0} := by
  simp [finiteSingularValues_def]

/-- `Complex.exp` belongs to the Eremenko–Lyubich class $\mathcal{B}$. -/
theorem inClassB_exp : InClassB Complex.exp :=
  inClassB_iff.mpr ⟨differentiable_meromorphicOn Complex.differentiable_exp, by simp⟩

/-- The linear contraction `z ↦ z / 2` has empty finite singular set. -/
@[simp]
theorem finiteSingularValues_div_two : finiteSingularValues (fun z : ℂ ↦ z / 2) = ∅ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ z / 2) := differentiable_id.div_const (2 : ℂ)
  have hm := differentiable_meromorphicOn hd
  rw [finiteSingularValues_def, hd.meromorphicCriticalValues_eq]
  ext w
  simp only [mem_union, mem_image, mem_ofPred, mem_empty_iff_false, iff_false, not_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hderiv, _⟩
    have h12 : deriv (fun z : ℂ ↦ z / 2) c = 1 / 2 := ((hasDerivAt_id c).div_const (2 : ℂ)).deriv
    rw [h12] at hderiv; norm_num at hderiv
  · rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve hm, hd.meroEval_eq]
    rintro ⟨γ, _, hγ_inf, _, hγw⟩
    have hγ_lim : Tendsto γ atTop (𝓝 (2 * w)) :=
      (hγw.const_mul (2 : ℂ)).congr fun t ↦ by ring
    exact not_tendsto_atTop_of_tendsto_nhds hγ_lim.norm
      (tendsto_norm_atTop_iff_cobounded.mpr hγ_inf)

/-- `z ↦ z / 2` belongs to class $\mathcal{B}$. -/
theorem inClassB_div_two : InClassB (fun z : ℂ ↦ z / 2) :=
  inClassB_iff.mpr ⟨differentiable_meromorphicOn (differentiable_id.div_const (2 : ℂ)), by simp⟩

private lemma meromorphicNFOn_inv_sub_const (a : ℂ) :
    MeromorphicNFOn (fun z : ℂ ↦ (z - a)⁻¹) Set.univ := by
  intro z _
  rw [meromorphicNFAt_iff_analyticAt_or]
  rcases eq_or_ne z a with rfl | hne
  · right
    exact ⟨meromorphicOn_inv_sub_const z z (mem_univ z),
      by rw [meromorphicOrderAt_inv_sub_const]; decide, by simp⟩
  · left
    exact (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)

/-- `∞` is *not* a meromorphic asymptotic value of `z ↦ (z - 1)⁻¹`. -/
theorem not_isMeromorphicAsymptoticValue_inv_sub_one_infty :
    ¬ IsMeromorphicAsymptoticValue (fun z : ℂ ↦ (z - 1)⁻¹) (∞ : OnePoint ℂ) := by
  rw [isMeromorphicAsymptoticValue_iff]
  rintro ⟨_, γ, _, hγ_inf, hγ_lim⟩
  have hlarge : ∀ᶠ t in atTop, 2 ≤ ‖γ t‖ :=
    (tendsto_norm_atTop_iff_cobounded.mpr hγ_inf) (Filter.Ici_mem_atTop 2)
  have hfar : ∀ᶠ t in atTop,
      TauCeti.RiemannSurface.sphereMap (fun z : ℂ ↦ (z - 1)⁻¹) (γ t) ∈
        ((↑) '' Metric.closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
    filter_upwards [hlarge] with t ht
    have hne : γ t ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at ht; norm_num at ht
    have hcont : ContinuousAt (fun z : ℂ ↦ (z - 1)⁻¹) (γ t) :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne)
    rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt hcont]
    refine ⟨(γ t - 1)⁻¹, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    have htri := norm_sub_norm_le (γ t) (1 : ℂ)
    rw [norm_one] at htri
    exact inv_le_one_of_one_le₀ (by linarith)
  have hopen : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) 1 : Set (OnePoint ℂ))ᶜ) :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨t, ht1, ht2⟩ :=
    (hfar.and (hγ_lim (hopen.mem_nhds OnePoint.infty_notMem_image_coe))).exists
  exact ht2 ht1

/-- The finite singular value set of `z ↦ (z - 1)⁻¹` is `{0}`. -/
@[simp]
theorem finiteSingularValues_inv_sub_one :
    finiteSingularValues (fun z : ℂ ↦ (z - 1)⁻¹) = {0} := by
  have hm := meromorphicOn_inv_sub_const 1
  have hnf := meroEval_eq_self (meromorphicNFOn_inv_sub_const 1)
  have hcrit : meromorphicCriticalValues (fun z : ℂ ↦ (z - 1)⁻¹) = ∅ := by
    ext w
    simp only [mem_meromorphicCriticalValues_iff, mem_meromorphicCriticalPoints_iff, hnf,
      mem_empty_iff_false, iff_false]
    rintro ⟨c, ⟨_, hc0, hderiv⟩, _⟩
    have hne : c ≠ 1 := fun h1 ↦ by
      rw [h1, poleMultiplicity_inv_sub_self] at hc0; exact one_ne_zero hc0
    have hd : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-1 / (c - 1) ^ 2) c :=
      ((hasDerivAt_id c).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hne)
    rw [hd.deriv] at hderiv
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hderiv
  rw [finiteSingularValues_def, hcrit, empty_union]
  ext w
  rw [mem_finiteAsymptoticValues_iff_exists_pole_free_curve hm, hnf, mem_singleton_iff]
  refine ⟨fun ⟨γ, _, hγ_inf, _, hγw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have h0 : Tendsto (fun t ↦ (γ t - 1)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_inv]
      refine tendsto_inv_atTop_zero.comp ?_
      have hnorm := tendsto_norm_atTop_iff_cobounded.mpr hγ_inf
      exact Filter.tendsto_atTop_mono (fun t ↦ by
        have := norm_sub_norm_le (γ t) (1 : ℂ); rw [norm_one] at this; linarith)
        (hnorm.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    exact tendsto_nhds_unique hγw h0
  · subst hw
    refine ⟨fun t : ℝ ↦ ((max t (2 : ℝ) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_id.max continuous_const), ?_, ?_, ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      refine Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_) tendsto_id
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (le_max_left t 2).trans (le_abs_self _)
    · intro t
      have hne : ((max t (2 : ℝ) : ℝ) : ℂ) ≠ 1 := fun heq ↦ by
        have hre : max t (2 : ℝ) = 1 := by simpa using congrArg Complex.re heq
        linarith [le_max_right t (2 : ℝ)]
      have han : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ((max t (2 : ℝ) : ℝ) : ℂ) :=
        (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)
      exact poleMultiplicity_eq_zero_of_analyticAt han
    · rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_inv]
      refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono (fun t : ℝ ↦ ?_)
        (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      have h2 : (2 : ℝ) ≤ max t 2 := le_max_right t 2
      have ht : t ≤ max t 2 := le_max_left t 2
      have hnorm : ‖((max t (2 : ℝ) : ℝ) : ℂ) - 1‖ = max t 2 - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      dsimp only [id]; rw [hnorm]; linarith

/-- `z ↦ (z - 1)⁻¹` belongs to class $\mathcal{B}$. -/
theorem inClassB_inv_sub_one : InClassB (fun z : ℂ ↦ (z - 1)⁻¹) :=
  inClassB_iff.mpr ⟨meromorphicOn_inv_sub_const 1, by simp⟩

/-- Negative witness for `Dynamics.InClassB`: the entire function `z ↦ Complex.exp z - z` has
unbounded critical values `1 - 2πik` (`k : ℤ`) and therefore does not belong to class
$\mathcal{B}$. -/
theorem not_inClassB_exp_sub_id : ¬ InClassB (fun z : ℂ ↦ Complex.exp z - z) := by
  intro hB
  have hbdd := hB.isBounded_finiteSingularValues
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.exp z - z) :=
    Complex.differentiable_exp.sub differentiable_id
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℂ)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let c : ℂ := 2 * Real.pi * (k : ℂ) * Complex.I
  have hexp : Complex.exp c = 1 := by
    simpa [c, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (k : ℤ)
  have hd_at : HasDerivAt (fun z : ℂ ↦ Complex.exp z - z) (Complex.exp c - 1) c :=
    (Complex.hasDerivAt_exp c).sub (hasDerivAt_id c)
  have hderiv_c : deriv (fun z : ℂ ↦ Complex.exp z - z) c = 0 := by
    rw [hd_at.deriv, hexp, sub_self]
  have hcv : Complex.exp c - c ∈ finiteSingularValues (fun z : ℂ ↦ Complex.exp z - z) := by
    rw [mem_finiteSingularValues_iff, hd.meromorphicCriticalValues_eq]
    exact Or.inl ⟨c, hderiv_c, rfl⟩
  have hlt : ‖Complex.exp c - c‖ < R := mem_ball_zero_iff.mp (hR hcv)
  rw [hexp] at hlt
  have him : |(1 - c).im| ≤ ‖1 - c‖ := Complex.abs_im_le_norm (1 - c)
  have him_val : (1 - c).im = -(2 * Real.pi * k) := by simp [c]
  rw [him_val, abs_neg, abs_of_nonneg (by positivity)] at him
  nlinarith [Real.two_le_pi]

/-- Existence of a meromorphic function on `ℂ` outside class $\mathcal{B}$. -/
theorem exists_meromorphicOn_not_inClassB :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧ ¬ InClassB f :=
  ⟨fun z ↦ Complex.exp z - z,
    differentiable_meromorphicOn (Complex.differentiable_exp.sub differentiable_id),
    not_inClassB_exp_sub_id⟩

end ClassB

/-! ### Section 1.4: Poles, Pole Scale, Multiplicity Upper Limits, and Critical Exponents -/

section PolesAndCriticalExponent

/-- Pole set $\mathcal{P}(f) := \{a \in \mathbb{C} \mid 0 < m_f(a)\}$ of $f : \mathbb{C} \to
\mathbb{C}$. -/
def meromorphicPoles (f : ℂ → ℂ) : Set ℂ :=
  {a : ℂ | 0 < poleMultiplicity f a}

/-- Definitional formula for `Dynamics.meromorphicPoles`. -/
theorem meromorphicPoles_def (f : ℂ → ℂ) :
    meromorphicPoles f = {a : ℂ | 0 < poleMultiplicity f a} := by rfl

/-- Membership characterization for `Dynamics.meromorphicPoles`. -/
@[simp, grind =]
theorem mem_meromorphicPoles_iff {f : ℂ → ℂ} {a : ℂ} :
    a ∈ meromorphicPoles f ↔ 0 < poleMultiplicity f a := by rfl

/-- Bounded-multiplicity pole set $\mathcal{P}_{\le M}(f) := \{a \in \mathcal{P}(f) \mid
m_f(a) \le M\}$. -/
def meromorphicPolesLE (f : ℂ → ℂ) (M : ℕ) : Set ℂ :=
  {a ∈ meromorphicPoles f | poleMultiplicity f a ≤ M}

/-- Definitional formula for `Dynamics.meromorphicPolesLE`. -/
theorem meromorphicPolesLE_def (f : ℂ → ℂ) (M : ℕ) :
    meromorphicPolesLE f M = {a ∈ meromorphicPoles f | poleMultiplicity f a ≤ M} := by rfl

/-- Membership characterization for `Dynamics.meromorphicPolesLE`. -/
@[simp, grind =]
theorem mem_meromorphicPolesLE_iff {f : ℂ → ℂ} {M : ℕ} {a : ℂ} :
    a ∈ meromorphicPolesLE f M ↔ 0 < poleMultiplicity f a ∧ poleMultiplicity f a ≤ M := by rfl

/-- At bound `M = 0`, `meromorphicPolesLE f 0` is empty. -/
@[simp]
theorem meromorphicPolesLE_zero (f : ℂ → ℂ) : meromorphicPolesLE f 0 = ∅ := by
  ext a; simp; omega

/-- Every bounded-multiplicity pole belongs to `meromorphicPoles f`. -/
theorem meromorphicPolesLE_subset (f : ℂ → ℂ) (M : ℕ) :
    meromorphicPolesLE f M ⊆ meromorphicPoles f := fun _ h ↦
  mem_meromorphicPoles_iff.mpr (mem_meromorphicPolesLE_iff.mp h).1

/-- `meromorphicPolesLE f M` is monotone in `M`. -/
theorem meromorphicPolesLE_mono {f : ℂ → ℂ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    meromorphicPolesLE f M₁ ⊆ meromorphicPolesLE f M₂ := fun _ h ↦ by
  rcases mem_meromorphicPolesLE_iff.mp h with ⟨hp, hle⟩
  exact mem_meromorphicPolesLE_iff.mpr ⟨hp, hle.trans hM⟩

/-- The union of `meromorphicPolesLE f M` over all `M : ℕ` exhausts `meromorphicPoles f`. -/
theorem iUnion_meromorphicPolesLE (f : ℂ → ℂ) :
    (⋃ M : ℕ, meromorphicPolesLE f M) = meromorphicPoles f := by
  ext a; simp only [mem_iUnion, mem_meromorphicPolesLE_iff, mem_meromorphicPoles_iff]
  exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ⟨poleMultiplicity f a, hp, le_rfl⟩⟩

/-- The pole set of `z ↦ (z - 1)⁻¹` is `{1}`. -/
@[simp]
theorem meromorphicPoles_inv_sub_one :
    meromorphicPoles (fun z : ℂ ↦ (z - 1)⁻¹) = {1} := by
  ext z; rw [mem_meromorphicPoles_iff, mem_singleton_iff]
  rcases eq_or_ne z 1 with rfl | hne
  · simp [poleMultiplicity_inv_sub_self]
  · have han : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)
    rw [poleMultiplicity_eq_zero_of_analyticAt han]
    simp [hne]

/-- Every closed ball `Metric.closedBall (0 : ℂ) r` contains at most finitely many poles of `f`. -/
theorem finite_meromorphicPoles_inter_closedBall (f : ℂ → ℂ) (r : ℝ) :
    (meromorphicPoles f ∩ Metric.closedBall (0 : ℂ) r).Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport
    ((MeromorphicOn.divisor f Set.univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z ⟨hp, hzr⟩ ↦ ?_
  have hzr' : z ∈ Metric.closedBall (0 : ℂ) |r| :=
    closedBall_subset_closedBall (le_abs_self r) hzr
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr']
  intro h0
  rw [mem_meromorphicPoles_iff, poleMultiplicity_def, h0] at hp; simp at hp

/-- Every compact subset of `ℂ` contains at most finitely many poles of `f`. -/
theorem _root_.IsCompact.finite_meromorphicPoles_inter {K : Set ℂ} (hK : IsCompact K)
    (f : ℂ → ℂ) : (meromorphicPoles f ∩ K).Finite := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (finite_meromorphicPoles_inter_closedBall f r).subset (inter_subset_inter_right _ hr)

/-- The pole set `meromorphicPoles f` is countable. -/
theorem countable_meromorphicPoles (f : ℂ → ℂ) : (meromorphicPoles f).Countable := by
  have heq : meromorphicPoles f =
      ⋃ n : ℕ, (meromorphicPoles f ∩ Metric.closedBall (0 : ℂ) n) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨fun hp ↦ ⟨⌈‖z‖⌉₊, hp, Nat.le_ceil ‖z‖⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  rw [heq]; exact countable_iUnion fun n ↦ (finite_meromorphicPoles_inter_closedBall f n).countable

/-- For `f` meromorphic on `ℂ`, `meromorphicPoles f` is a closed subset of `ℂ`. -/
theorem isClosed_meromorphicPoles {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) :
    IsClosed (meromorphicPoles f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z hz
  have hz0 : poleMultiplicity f z = 0 :=
    Nat.eq_zero_of_not_pos (by simpa [mem_meromorphicPoles_iff] using hz)
  filter_upwards [(analyticAt_meroEval hz0).eventually_analyticAt] with w hw
  rw [mem_compl_iff, mem_meromorphicPoles_iff, not_lt, Nat.le_zero]
  exact (analyticAt_meroEval_iff hf).mp hw

/-- Pole moduli `‖a‖` diverge to `+∞` along the cofinite filter on any `S ⊆ meromorphicPoles f`. -/
theorem tendsto_norm_cofinite_of_subset_meromorphicPoles {f : ℂ → ℂ} {S : Set ℂ}
    (hS : S ⊆ meromorphicPoles f) :
    Tendsto (fun a : S ↦ ‖(a : ℂ)‖) Filter.cofinite atTop := by
  rw [Filter.tendsto_atTop]; intro R; rw [Filter.eventually_cofinite]
  have hfin : (S ∩ Metric.closedBall (0 : ℂ) R).Finite :=
    (finite_meromorphicPoles_inter_closedBall f R).subset (inter_subset_inter_left _ hS)
  exact (hfin.preimage Subtype.coe_injective.injOn).subset fun a ha ↦
    ⟨a.property, mem_closedBall_zero_iff.mpr (le_of_not_ge ha)⟩

/-- Pole moduli `‖a‖` diverge to `+∞` along the cofinite filter on `meromorphicPoles f`. -/
theorem tendsto_norm_cofinite_meromorphicPoles (f : ℂ → ℂ) :
    Tendsto (fun a : meromorphicPoles f ↦ ‖(a : ℂ)‖) Filter.cofinite atTop :=
  tendsto_norm_cofinite_of_subset_meromorphicPoles Subset.rfl

/-- Principal-part pole scale $|b_a| = \sigma_f(a) := |c_f(a)|^{1 / m_f(a)}$ at a pole $a$ of
multiplicity $m_f(a) > 0$ with meromorphic trailing coefficient $c_f(a)$, and $0$ otherwise. -/
noncomputable def poleScale (f : ℂ → ℂ) (a : ℂ) : ℝ :=
  if 0 < poleMultiplicity f a then
    ‖meromorphicTrailingCoeffAt f a‖ ^ (1 / (poleMultiplicity f a : ℝ))
  else 0

/-- Definitional formula for `Dynamics.poleScale`. -/
theorem poleScale_def (f : ℂ → ℂ) (a : ℂ) :
    poleScale f a =
      if 0 < poleMultiplicity f a then
        ‖meromorphicTrailingCoeffAt f a‖ ^ (1 / (poleMultiplicity f a : ℝ))
      else 0 := by rfl

/-- Formula for `poleScale f a` at a pole (`0 < poleMultiplicity f a`). -/
theorem poleScale_of_poleMultiplicity_pos {f : ℂ → ℂ} {a : ℂ} (ha : 0 < poleMultiplicity f a) :
    poleScale f a = ‖meromorphicTrailingCoeffAt f a‖ ^ (1 / (poleMultiplicity f a : ℝ)) := by
  rw [poleScale_def]; split_ifs; rfl

/-- At any non-pole (`poleMultiplicity f a = 0`), `poleScale f a = 0`. -/
@[simp]
theorem poleScale_of_poleMultiplicity_eq_zero {f : ℂ → ℂ} {a : ℂ}
    (ha : poleMultiplicity f a = 0) : poleScale f a = 0 := by
  rw [poleScale_def]; split_ifs with h
  · omega
  · rfl

/-- `poleScale f a` is nonnegative everywhere. -/
theorem poleScale_nonneg (f : ℂ → ℂ) (a : ℂ) : 0 ≤ poleScale f a := by
  rw [poleScale_def]; split_ifs
  · positivity
  · exact le_rfl

/-- At every pole `a ∈ meromorphicPoles f` of a meromorphic function `f` on `ℂ`,
`0 < poleScale f a`. -/
theorem poleScale_pos {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) {a : ℂ}
    (ha : a ∈ meromorphicPoles f) : 0 < poleScale f a := by
  have hp := mem_meromorphicPoles_iff.mp ha
  rw [poleScale_of_poleMultiplicity_pos hp]
  have hneg := (poleMultiplicity_pos_iff_meromorphicOrderAt_neg hf).mp hp
  have hne : meromorphicTrailingCoeffAt f a ≠ 0 :=
    (hf a (mem_univ a)).meromorphicTrailingCoeffAt_ne_zero hneg.ne_top
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _

/-- Raising `poleScale f a` to `poleMultiplicity f a` recovers `‖meromorphicTrailingCoeffAt f a‖` at
every pole. -/
theorem poleScale_pow_poleMultiplicity {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ meromorphicPoles f) :
    poleScale f a ^ poleMultiplicity f a = ‖meromorphicTrailingCoeffAt f a‖ := by
  have hp := mem_meromorphicPoles_iff.mp ha
  rw [poleScale_of_poleMultiplicity_pos hp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have hm : (poleMultiplicity f a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [one_div_mul_cancel hm, Real.rpow_one]

/-- Limit characterization of `poleScale`: at a pole $a$ of multiplicity $m = m_f(a) \ge 1$,
$\lim_{z \to a,\, z \ne a} \|(z - a)^m f(z)\|^{1/m} = \mathrm{poleScale}\,f\,a$. -/
theorem tendsto_norm_sub_pow_mul_rpow_poleScale {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {a : ℂ} (ha : a ∈ meromorphicPoles f) :
    Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * f z‖ ^
        (1 / (poleMultiplicity f a : ℝ)))
      (𝓝[≠] a) (𝓝 (poleScale f a)) := by
  have hp := mem_meromorphicPoles_iff.mp ha
  rw [poleScale_of_poleMultiplicity_pos hp]
  have hm_pos : 0 < (poleMultiplicity f a : ℝ) := Nat.cast_pos.mpr hp
  have hord : -(meromorphicOrderAt f a).untop₀ = (poleMultiplicity f a : ℤ) := by
    have hneg := (poleMultiplicity_pos_iff_meromorphicOrderAt_neg hf).mp hp
    rw [poleMultiplicity_def, MeromorphicOn.divisor_apply hf (mem_univ a)]
    lift meromorphicOrderAt f a to ℤ using hneg.ne_top with k hk
    rw [WithTop.coe_lt_zero] at hneg
    simp only [WithTop.untop₀_coe]; omega
  have ht := (hf a (mem_univ a)).tendsto_nhds_meromorphicTrailingCoeffAt
  rw [hord] at ht
  have ht' : Tendsto (fun z : ℂ ↦ ‖(z - a) ^ poleMultiplicity f a * f z‖)
      (𝓝[≠] a) (𝓝 ‖meromorphicTrailingCoeffAt f a‖) :=
    ht.norm.congr' (by filter_upwards with z; simp [zpow_natCast, smul_eq_mul])
  exact (Real.continuousAt_rpow_const _ _ (Or.inr (one_div_pos.mpr hm_pos).le)).tendsto.comp ht'

/-- Passing from `f` to `meroEval f` preserves `poleScale` everywhere when `f` is meromorphic on
`ℂ`. -/
@[simp]
theorem poleScale_meroEval {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ) (a : ℂ) :
    poleScale (meroEval f) a = poleScale f a := by
  rw [poleScale_def, poleScale_def, poleMultiplicity_meroEval hf,
    meromorphicTrailingCoeffAt_congr_nhdsNE (hf.meroEval_eventuallyEq_nhdsNE a)]

/-- Asymptotic maximal pole multiplicity $M(f) := \limsup_{a \in \mathcal{P}(f)} m_f(a)$ along the
cofinite filter. -/
noncomputable def maxPoleMultiplicityLimsup (f : ℂ → ℂ) : ℕ :=
  Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ meromorphicPoles f)

/-- Definitional formula for `Dynamics.maxPoleMultiplicityLimsup`. -/
theorem maxPoleMultiplicityLimsup_def (f : ℂ → ℂ) :
    maxPoleMultiplicityLimsup f =
      Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ meromorphicPoles f) := by rfl

/-- Truncated asymptotic pole multiplicity $\mu_M(f) := \limsup_{a \in \mathcal{P}_{\le M}(f)}
m_f(a)$ along the cofinite filter. -/
noncomputable def poleMultiplicityLimsupLE (f : ℂ → ℂ) (M : ℕ) : ℕ :=
  Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ meromorphicPolesLE f M)

/-- Definitional formula for `Dynamics.poleMultiplicityLimsupLE`. -/
theorem poleMultiplicityLimsupLE_def (f : ℂ → ℂ) (M : ℕ) :
    poleMultiplicityLimsupLE f M =
      Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ meromorphicPolesLE f M) := by rfl

private lemma blimsup_poleMultiplicity_props {f : ℂ → ℂ} {P : Set ℂ} {B : ℕ}
    (hP_sub : P ⊆ meromorphicPoles f) (hP_inf : P.Infinite)
    (hB : {a ∈ P | B < poleMultiplicity f a}.Finite) :
    let L := Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ P)
    1 ≤ L ∧ L ≤ B ∧ {a ∈ P | L < poleMultiplicity f a}.Finite ∧
      {a ∈ P | poleMultiplicity f a = L}.Infinite := by
  let S : Set ℕ := {b : ℕ | ∀ᶠ a in Filter.cofinite, a ∈ P → poleMultiplicity f a ≤ b}
  have hmem_S : ∀ b : ℕ, b ∈ S ↔ {a ∈ P | b < poleMultiplicity f a}.Finite := fun b ↦ by
    simp only [S, mem_ofPred, Filter.eventually_cofinite, not_imp, not_le]
  have hB_mem : B ∈ S := (hmem_S B).mpr hB
  have hL_eq : Filter.blimsup (poleMultiplicity f) Filter.cofinite (· ∈ P) = sInf S :=
    Filter.blimsup_eq
  set L := sInf S
  have hL_mem : L ∈ S := Nat.sInf_mem ⟨B, hB_mem⟩
  have hL_le : L ≤ B := csInf_le (OrderBot.bddBelow S) hB_mem
  have h0_notMem : 0 ∉ S := by
    rw [hmem_S]; intro hfin
    exact hP_inf (hfin.subset fun a ha ↦ ⟨ha, mem_meromorphicPoles_iff.mp (hP_sub ha)⟩)
  have h1_le : 1 ≤ L := by
    by_contra hlt; exact h0_notMem (Nat.lt_one_iff.mp (not_le.mp hlt) ▸ hL_mem)
  have hfin_gt : {a ∈ P | L < poleMultiplicity f a}.Finite := (hmem_S L).mp hL_mem
  have hprev_notMem : L - 1 ∉ S := fun hprev ↦
    not_le.mpr (Nat.sub_lt h1_le one_pos) (csInf_le (OrderBot.bddBelow S) hprev)
  have hinf_ge : {a ∈ P | L - 1 < poleMultiplicity f a}.Infinite := by
    rwa [hmem_S, Set.not_finite] at hprev_notMem
  have hdecomp : {a ∈ P | L - 1 < poleMultiplicity f a} \
      {a ∈ P | L < poleMultiplicity f a} ⊆ {a ∈ P | poleMultiplicity f a = L} :=
    fun a ⟨⟨haP, hgt⟩, hnot⟩ ↦
      ⟨haP, by simp only [mem_ofPred, haP, true_and, not_lt] at hnot; omega⟩
  exact ⟨hL_eq ▸ h1_le, hL_eq ▸ hL_le, hL_eq ▸ hfin_gt,
    hL_eq ▸ (hinf_ge.sdiff hfin_gt).mono hdecomp⟩

/-- If `meromorphicPoles f` is infinite and at most finitely many poles have multiplicity exceeding
`B`, then `1 ≤ maxPoleMultiplicityLimsup f ≤ B`. -/
theorem one_le_maxPoleMultiplicityLimsup {f : ℂ → ℂ} {B : ℕ}
    (hinf : (meromorphicPoles f).Infinite)
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    1 ≤ maxPoleMultiplicityLimsup f ∧ maxPoleMultiplicityLimsup f ≤ B := by
  rw [maxPoleMultiplicityLimsup_def]
  have h := blimsup_poleMultiplicity_props Subset.rfl hinf hB
  exact ⟨h.1, h.2.1⟩

/-- If `meromorphicPoles f` is infinite and cofinite-bounded by `B`, at most finitely many poles
have multiplicity strictly greater than `maxPoleMultiplicityLimsup f`. -/
theorem finite_gt_maxPoleMultiplicityLimsup {f : ℂ → ℂ} {B : ℕ}
    (hinf : (meromorphicPoles f).Infinite)
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    {a ∈ meromorphicPoles f | maxPoleMultiplicityLimsup f < poleMultiplicity f a}.Finite := by
  rw [maxPoleMultiplicityLimsup_def]
  exact (blimsup_poleMultiplicity_props Subset.rfl hinf hB).2.2.1

/-- If `meromorphicPoles f` is infinite and cofinite-bounded by `B`, infinitely many poles achieve
multiplicity equal to `maxPoleMultiplicityLimsup f`. -/
theorem infinite_eq_maxPoleMultiplicityLimsup {f : ℂ → ℂ} {B : ℕ}
    (hinf : (meromorphicPoles f).Infinite)
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    {a ∈ meromorphicPoles f | poleMultiplicity f a = maxPoleMultiplicityLimsup f}.Infinite := by
  rw [maxPoleMultiplicityLimsup_def]
  exact (blimsup_poleMultiplicity_props Subset.rfl hinf hB).2.2.2

/-- Whenever `meromorphicPolesLE f M` is infinite, `1 ≤ poleMultiplicityLimsupLE f M ≤ M`, at most
finitely many `a ∈ meromorphicPolesLE f M` exceed `poleMultiplicityLimsupLE f M`, and infinitely
many achieve it. -/
theorem poleMultiplicityLimsupLE_spec {f : ℂ → ℂ} {M : ℕ}
    (hinf : (meromorphicPolesLE f M).Infinite) :
    1 ≤ poleMultiplicityLimsupLE f M ∧ poleMultiplicityLimsupLE f M ≤ M ∧
      {a ∈ meromorphicPolesLE f M | poleMultiplicityLimsupLE f M < poleMultiplicity f a}.Finite ∧
      {a ∈ meromorphicPolesLE f M | poleMultiplicity f a = poleMultiplicityLimsupLE f M}.Infinite :=
  by
  rw [poleMultiplicityLimsupLE_def]
  refine blimsup_poleMultiplicity_props (meromorphicPolesLE_subset f M) hinf ?_
  exact finite_empty.subset fun a ⟨hmem, hgt⟩ ↦
    absurd (mem_meromorphicPolesLE_iff.mp hmem).2 (not_le.mpr hgt)

/-- When at most finitely many poles of `f` have multiplicity exceeding `M`,
`poleMultiplicityLimsupLE f M = maxPoleMultiplicityLimsup f`. -/
theorem poleMultiplicityLimsupLE_eq_maxPoleMultiplicityLimsup {f : ℂ → ℂ} {M : ℕ}
    (hfin : {a ∈ meromorphicPoles f | M < poleMultiplicity f a}.Finite) :
    poleMultiplicityLimsupLE f M = maxPoleMultiplicityLimsup f := by
  rw [poleMultiplicityLimsupLE_def, maxPoleMultiplicityLimsup_def, Filter.blimsup_eq,
    Filter.blimsup_eq]
  congr 1; ext b
  simp only [mem_ofPred, Filter.eventually_cofinite, not_imp]
  refine ⟨fun h ↦ (h.union hfin).subset fun a ⟨hp, hb⟩ ↦ ?_,
    fun h ↦ h.subset fun a ⟨hp, hb⟩ ↦ ⟨meromorphicPolesLE_subset f M hp, hb⟩⟩
  by_cases hle : poleMultiplicity f a ≤ M
  · exact Or.inl ⟨mem_meromorphicPolesLE_iff.mpr ⟨mem_meromorphicPoles_iff.mp hp, hle⟩, hb⟩
  · exact Or.inr ⟨hp, not_le.mp hle⟩

/-- Summability predicate for the Bergweiler–Kotus–Mayer–Urbański pole series
$\sum_{a \in S \setminus \{0\}} (\sigma_f(a) / |a|^{1 + 1/\mu})^t$. -/
def poleSeriesSummable (f : ℂ → ℂ) (S : Set ℂ) (μ : ℕ) (t : ℝ) : Prop :=
  Summable fun a : ↥(S \ {0}) ↦ (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t

/-- Definitional formula for `Dynamics.poleSeriesSummable`. -/
theorem poleSeriesSummable_def (f : ℂ → ℂ) (S : Set ℂ) (μ : ℕ) (t : ℝ) :
    poleSeriesSummable f S μ t =
      Summable fun a : ↥(S \ {0}) ↦
        (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t := by rfl

/-- Characterization of `Dynamics.poleSeriesSummable`. -/
@[simp, grind =]
theorem poleSeriesSummable_iff {f : ℂ → ℂ} {S : Set ℂ} {μ : ℕ} {t : ℝ} :
    poleSeriesSummable f S μ t ↔
      Summable fun a : ↥(S \ {0}) ↦
        (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t := by rfl

/-- Critical exponent $\delta(f, S, \mu) := \inf\{t \in \mathbb{R} \mid \Sigma(f, S, \mu, t)
\text{ is summable}\}$. -/
noncomputable def poleSeriesCriticalExponentOn (f : ℂ → ℂ) (S : Set ℂ) (μ : ℕ) : ℝ :=
  sInf {t : ℝ | poleSeriesSummable f S μ t}

/-- Definitional formula for `Dynamics.poleSeriesCriticalExponentOn`. -/
theorem poleSeriesCriticalExponentOn_def (f : ℂ → ℂ) (S : Set ℂ) (μ : ℕ) :
    poleSeriesCriticalExponentOn f S μ = sInf {t : ℝ | poleSeriesSummable f S μ t} := by rfl

/-- Global pole-series critical exponent $\delta(f) := \delta(f, \mathcal{P}(f), M(f))$. -/
noncomputable def poleSeriesCriticalExponent (f : ℂ → ℂ) : ℝ :=
  poleSeriesCriticalExponentOn f (meromorphicPoles f) (maxPoleMultiplicityLimsup f)

/-- Definitional formula for `Dynamics.poleSeriesCriticalExponent`. -/
theorem poleSeriesCriticalExponent_def (f : ℂ → ℂ) :
    poleSeriesCriticalExponent f =
      poleSeriesCriticalExponentOn f (meromorphicPoles f) (maxPoleMultiplicityLimsup f) := by rfl

/-- Truncated pole-series critical exponent
$\delta_M(f) := \delta(f, \mathcal{P}_{\le M}(f), \mu_M(f))$. -/
noncomputable def poleSeriesCriticalExponentLE (f : ℂ → ℂ) (M : ℕ) : ℝ :=
  poleSeriesCriticalExponentOn f (meromorphicPolesLE f M) (poleMultiplicityLimsupLE f M)

/-- Definitional formula for `Dynamics.poleSeriesCriticalExponentLE`. -/
theorem poleSeriesCriticalExponentLE_def (f : ℂ → ℂ) (M : ℕ) :
    poleSeriesCriticalExponentLE f M =
      poleSeriesCriticalExponentOn f (meromorphicPolesLE f M) (poleMultiplicityLimsupLE f M) := by
  rfl

/-- Summability of `poleSeriesSummable f S μ t` restricts to subsets `S₁ ⊆ S₂`. -/
theorem poleSeriesSummable_mono_set {f : ℂ → ℂ} {S₁ S₂ : Set ℂ} {μ : ℕ} {t : ℝ}
    (h : poleSeriesSummable f S₂ μ t) (hsub : S₁ ⊆ S₂) :
    poleSeriesSummable f S₁ μ t := by
  let g : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
  have h2 : Summable (fun a : ↥(S₂ \ {0}) ↦ g a) := poleSeriesSummable_iff.mp h
  have h1 : Summable (fun a : ↥(S₁ \ {0}) ↦ g a) :=
    (h2.comp_injective (Set.inclusion_injective (sdiff_subset_sdiff_left hsub))).congr fun _ ↦ rfl
  exact poleSeriesSummable_iff.mpr h1

/-- Modifying the pole subset `S` at finitely many points preserves `poleSeriesSummable`. -/
theorem poleSeriesSummable_congr_symmDiff_finite {f : ℂ → ℂ} {S₁ S₂ : Set ℂ}
    (hfin : (symmDiff S₁ S₂).Finite) (μ : ℕ) (t : ℝ) :
    poleSeriesSummable f S₁ μ t ↔ poleSeriesSummable f S₂ μ t := by
  let g : ℂ → ℝ := fun a ↦ (poleScale f a / ‖a‖ ^ (1 + 1 / (μ : ℝ))) ^ t
  rw [poleSeriesSummable_iff, poleSeriesSummable_iff]
  change Summable (g ∘ Subtype.val) ↔ Summable (g ∘ Subtype.val)
  rw [summable_subtype_iff_indicator, summable_subtype_iff_indicator]
  refine summable_congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine hfin.subset fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp at hz
  · by_cases h1 : z ∈ S₁ <;> by_cases h2 : z ∈ S₂
    · simp [h1, h2, hz0] at hz
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · simp [h1, h2, hz0] at hz

/-- Modifying `S` at finitely many points preserves `poleSeriesCriticalExponentOn`. -/
theorem poleSeriesCriticalExponentOn_congr_symmDiff_finite {f : ℂ → ℂ} {S₁ S₂ : Set ℂ}
    (hfin : (symmDiff S₁ S₂).Finite) (μ : ℕ) :
    poleSeriesCriticalExponentOn f S₁ μ = poleSeriesCriticalExponentOn f S₂ μ := by
  simp_rw [poleSeriesCriticalExponentOn_def, poleSeriesSummable_congr_symmDiff_finite hfin μ]

/-- When at most finitely many poles of `f` have multiplicity exceeding `M`,
`poleSeriesCriticalExponentLE f M = poleSeriesCriticalExponent f`. -/
theorem poleSeriesCriticalExponentLE_eq_poleSeriesCriticalExponent {f : ℂ → ℂ} {M : ℕ}
    (hfin : {a ∈ meromorphicPoles f | M < poleMultiplicity f a}.Finite) :
    poleSeriesCriticalExponentLE f M = poleSeriesCriticalExponent f := by
  rw [poleSeriesCriticalExponentLE_def, poleSeriesCriticalExponent_def,
    poleMultiplicityLimsupLE_eq_maxPoleMultiplicityLimsup hfin]
  refine poleSeriesCriticalExponentOn_congr_symmDiff_finite (hfin.subset fun a ha ↦ ?_) _
  rcases ha with ⟨hp_le, hnp⟩ | ⟨hp, hnle⟩
  · exact absurd (meromorphicPolesLE_subset f M hp_le) hnp
  · exact ⟨hp, not_le.mp fun hle ↦ hnle (mem_meromorphicPolesLE_iff.mpr
      ⟨mem_meromorphicPoles_iff.mp hp, hle⟩)⟩

/-- At `t = 0`, `poleSeriesSummable f S μ 0` diverges whenever `S` is infinite. -/
theorem not_poleSeriesSummable_zero_of_infinite (f : ℂ → ℂ) {S : Set ℂ} (hS : S.Infinite)
    (μ : ℕ) : ¬ poleSeriesSummable f S μ 0 := by
  rw [poleSeriesSummable_iff]; intro hsum
  have : Infinite ↥(S \ {0}) := (hS.sdiff (finite_singleton 0)).to_subtype
  have hlim := hsum.tendsto_cofinite_zero
  simp only [Real.rpow_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- For any meromorphic function `f` on `ℂ`, infinite subset `S ⊆ meromorphicPoles f`, and `t ≤ 0`,
if `poleScale f a ≤ C * ‖a‖ ^ (1 + 1 / μ)` for cofinitely many `a ∈ S \ {0}` with `C > 0`, then
`poleSeriesSummable f S μ t` diverges. -/
theorem not_poleSeriesSummable_of_nonpos {f : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    {S : Set ℂ} (hS_sub : S ⊆ meromorphicPoles f) (hS_inf : S.Infinite) {μ : ℕ} {C : ℝ}
    (hC_pos : 0 < C)
    (hC : ∀ᶠ a : ↥(S \ {0}) in Filter.cofinite,
      poleScale f (a : ℂ) ≤ C * ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ)))
    {t : ℝ} (ht : t ≤ 0) :
    ¬ poleSeriesSummable f S μ t := by
  rw [poleSeriesSummable_iff]; intro hsum
  have : Infinite ↥(S \ {0}) := (hS_inf.sdiff (finite_singleton 0)).to_subtype
  have hlow : ∀ᶠ a : ↥(S \ {0}) in Filter.cofinite,
      C ^ t ≤ (poleScale f (a : ℂ) / ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ))) ^ t := by
    filter_upwards [hC] with a ha
    have hden_pos : 0 < ‖(a : ℂ)‖ ^ (1 + 1 / (μ : ℝ)) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr a.property.2) _
    exact Real.rpow_le_rpow_of_nonpos (div_pos (poleScale_pos hf (hS_sub a.property.1)) hden_pos)
      ((div_le_iff₀ hden_pos).mpr ha) ht
  obtain ⟨_, hle, hlt_a⟩ :=
    (hlow.and (hsum.tendsto_cofinite_zero (Iio_mem_nhds (Real.rpow_pos_of_pos hC_pos t)))).exists
  exact lt_irrefl _ (hle.trans_lt hlt_a)

end PolesAndCriticalExponent

end Dynamics
