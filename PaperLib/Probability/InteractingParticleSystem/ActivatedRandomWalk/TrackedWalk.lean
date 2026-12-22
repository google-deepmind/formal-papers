/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.TrackedInvolution
public import PaperLib.Probability.RandomWalk.PolyaDimension
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tracked-Particle Walk Law, Conditional Fractional Mass, and Escape-Mass Bounds for ARW

Probability-theoretic bridge connecting synchronous ARW toppling and the finite-horizon tracked-
particle involution (`TrackedInvolution`) to simple symmetric random walks (`LatticeWalk.Basic`)
and Pólya recurrence (`PolyaDimension`):

1. **Uniform `[0, 1]` selection law `uniformSeqMeasure`**: builds on
   `ProbabilityTheory.uniformUnitMeasure` (`KmtEmpiricalBridge`), establishes measurability of the
   tracked-particle dynamics, and proves the exact conditional identity
   `fracMass d η₀ (stackOfDir dir sleep) t 0 y = (η₀ 0 : ℝ) * ℙ(trackedPos ... t = y)`
   together with its escape-mass corollary outside `latticeBox d R`.
2. **Direction-stack law and uniform law of `paddedDir`**: defines `dirStepMeasure`,
   `dirStackMeasure`, and `dummyDirMeasure`, identifies `(dirStackMeasure d).prod
   (sleepStackMeasure (Fin d → ℤ) lam)` under `stackOfDir` with `arwStackMeasure
   (latticeNeighbors d) lam`, and derives the exact i.i.d. uniform law of `paddedDir` on
   `Fin n → Fin d × Bool`.
3. **Origin-visit comparison, Pólya recurrence (`1 ≤ d ≤ 2`), and escape-mass bound**: proves
   `trackedPos t = dirWalk (paddedDir T p) (trackedMoveCount t)`, the origin-visit lower bound on
   `syncMoveOdom`, the Pólya vanishing of
   `(dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L}` for `1 ≤ d ≤ 2`, and the main
   expectation inequality `integral_sum_fracMass_outside_le`.

## Main declarations

In `namespace ProbabilityTheory`:
- `uniformUnitMeasure_Iio`, `uniformUnitMeasure_real_Iio`, `uniformUnitMeasure_real_Ici`,
  `uniformSeqMeasure`, `uniformSeqMeasure_def`,
  `measurable_trackedPos_U`, `measurable_trackedMoved_U`, `measurable_trackedMoveCount_U`,
  `measurable_paddedDir_U`, `fracMass_zero_eq_mul_measureReal_trackedPos`,
  `sum_fracMass_outside_eq_mul_measureReal`.
- `dirStepMeasure`, `dirStackMeasure`, `dummyDirMeasure`, `dirStepMeasure_def`,
  `dirStackMeasure_def`, `dummyDirMeasure_def`, `measurable_stackOfDir`,
  `map_stackOfDir_eq_arwStackMeasure`, `map_paddedDir_eq_pi`,
  `measure_paddedDir_preimage_eq_dummyDirMeasure`.
- `dirWalk`, `dirWalk_zero`, `dirWalk_succ`, `dirWalk_eq_sum`, `siteInfNorm_dirWalk_le`,
  `dirWalkZeroVisits`, `dirWalkZeroVisits_def`, `trackedPos_eq_dirWalk_trackedMoveCount`,
  `dirWalkZeroVisits_trackedMoveCount_le_syncMoveOdom`,
  `dirWalkZeroVisits_le_syncMoveOdom_of_escape`, `hasLaw_dirWalk_markovChainLaw`,
  `ae_forall_exists_lt_dirWalkZeroVisits`, `tendsto_measureReal_dirWalkZeroVisits_le`,
  `measurable_syncMoveOdom`, `measurable_fracMass`, `integral_sum_fracMass_outside_le`.

## References

* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti.Probability PaperLib.ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Uniform `[0, 1]` Choice Sequence and Conditional Fractional Mass Identity -/

section UniformChoice

/-- Exact measure of `{u : ℝ | u < r}` under `uniformUnitMeasure` for `r ≤ 1`. -/
theorem uniformUnitMeasure_Iio {r : ℝ} (hr1 : r ≤ 1) :
    uniformUnitMeasure (Set.Iio r) = ENNReal.ofReal r := by
  rw [uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio r ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) r := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr1⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero]

/-- Real-valued probability of `{u : ℝ | u < r}` under `uniformUnitMeasure` for `r ∈ [0, 1]`. -/
theorem uniformUnitMeasure_real_Iio {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    uniformUnitMeasure.real (Set.Iio r) = r := by
  rw [measureReal_def, uniformUnitMeasure_Iio hr1, ENNReal.toReal_ofReal hr0]

/-- Real-valued probability of `{u : ℝ | r ≤ u}` under `uniformUnitMeasure` for `r ∈ [0, 1]`. -/
theorem uniformUnitMeasure_real_Ici {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    uniformUnitMeasure.real (Set.Ici r) = 1 - r := by
  have _ := isProbabilityMeasure_uniformUnitMeasure
  have hcompl : Set.Ici r = (Set.Iio r)ᶜ := by ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iio, uniformUnitMeasure_real_Iio hr0 hr1]

/-- Canonical product probability law on `ℕ → ℝ` of i.i.d. uniform `[0, 1]` variables. -/
noncomputable def uniformSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure

/-- Definitional expansion of `uniformSeqMeasure`. -/
theorem uniformSeqMeasure_def :
    uniformSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformUnitMeasure := rfl

/-- `uniformSeqMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureUniformSeqMeasure : IsProbabilityMeasure uniformSeqMeasure := by
  have _ := isProbabilityMeasure_uniformUnitMeasure
  rw [uniformSeqMeasure_def]; infer_instance

private lemma trackedPos_depends_on_prefix {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) :
    ∀ t : ℕ, ∃ f : (Fin t → ℝ) → Fin d → ℤ, Measurable f ∧
      ∀ U : ℕ → ℝ, trackedPos d η₀ sleep U dir t = f (fun i : Fin t ↦ U i.val) := by
  intro t
  induction t with
  | zero => exact ⟨fun _ ↦ 0, measurable_const, fun _ ↦ trackedPos_zero d η₀ sleep _ dir⟩
  | succ t ih =>
    rcases ih with ⟨f, hf, hfeq⟩
    let ω := stackOfDir dir sleep
    let proj : (Fin (t + 1) → ℝ) → Fin d → ℤ :=
      fun v ↦ f (fun i : Fin t ↦ v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let p_thr (z : Fin d → ℤ) : ℝ := 1 / ((syncConfig d η₀ ω t z).particleCount : ℝ)
    let g : (Fin (t + 1) → ℝ) → Fin d → ℤ := fun v ↦
      if syncMoves d η₀ ω t (proj v) ∧ v ⟨t, Nat.lt_succ_self t⟩ < p_thr (proj v) then
        ω.move (proj v) (syncMoveOdom d η₀ ω t (proj v))
      else proj v
    have hproj : Measurable proj := hf.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hcond : MeasurableSet {v : Fin (t + 1) → ℝ |
        syncMoves d η₀ ω t (proj v) ∧ v ⟨t, Nat.lt_succ_self t⟩ < p_thr (proj v)} :=
      (hproj (MeasurableSet.of_discrete : MeasurableSet {z | syncMoves d η₀ ω t z})).inter
        (measurableSet_lt (measurable_pi_apply _)
          ((Measurable.of_discrete (f := p_thr)).comp hproj))
    refine ⟨g, Measurable.ite hcond ((Measurable.of_discrete (f := fun z : Fin d → ℤ ↦
      ω.move z (syncMoveOdom d η₀ ω t z))).comp hproj) hproj, fun U ↦ ?_⟩
    have hpu : proj (fun i : Fin (t + 1) ↦ U i.val) = trackedPos d η₀ sleep U dir t :=
      (hfeq U).symm
    rw [trackedPos_succ]; dsimp only [g, p_thr, ω]; rw [hpu]
    by_cases hm : trackedMoved d η₀ sleep U dir t = true
    · rw [ite_eq_left hm, ite_eq_left ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mp hm)]
    · rw [ite_eq_right hm,
        ite_eq_right fun h ↦ hm ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mpr h)]

/-- Measurability of `U ↦ trackedPos d η₀ sleep U dir t` for fixed `(η₀, sleep, dir)`. -/
theorem measurable_trackedPos_U {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ trackedPos d η₀ sleep U dir t) := by
  rcases trackedPos_depends_on_prefix η₀ sleep dir t with ⟨f, hf, hfeq⟩
  rw [show (fun U ↦ trackedPos d η₀ sleep U dir t) =
      fun U ↦ f (fun i : Fin t ↦ U i.val) from funext hfeq]
  exact hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)

/-- Measurability of `U ↦ trackedMoved d η₀ sleep U dir t` for fixed `(η₀, sleep, dir)`. -/
theorem measurable_trackedMoved_U {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ trackedMoved d η₀ sleep U dir t) := by
  let ω := stackOfDir dir sleep
  let p_thr (z : Fin d → ℤ) : ℝ := 1 / ((syncConfig d η₀ ω t z).particleCount : ℝ)
  have hpos := measurable_trackedPos_U η₀ sleep dir t
  have hcond : MeasurableSet {U : ℕ → ℝ | syncMoves d η₀ ω t (trackedPos d η₀ sleep U dir t) ∧
      U t < p_thr (trackedPos d η₀ sleep U dir t)} :=
    (hpos (MeasurableSet.of_discrete : MeasurableSet {z | syncMoves d η₀ ω t z})).inter
      (measurableSet_lt (measurable_pi_apply t) ((Measurable.of_discrete (f := p_thr)).comp hpos))
  rw [show (fun U ↦ trackedMoved d η₀ sleep U dir t) = fun U ↦
      if syncMoves d η₀ ω t (trackedPos d η₀ sleep U dir t) ∧
        U t < p_thr (trackedPos d η₀ sleep U dir t) then true else false from
      funext fun U ↦ trackedMoved_def d η₀ sleep U dir t]
  exact Measurable.ite hcond measurable_const measurable_const

/-- Measurability of `U ↦ trackedMoveCount d η₀ sleep U dir t`. -/
theorem measurable_trackedMoveCount_U {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ trackedMoveCount d η₀ sleep U dir t) := by
  induction t with
  | zero =>
    rw [show (fun U ↦ trackedMoveCount d η₀ sleep U dir 0) = fun _ ↦ 0 from
      funext fun _ ↦ trackedMoveCount_zero d η₀ sleep _ dir]
    exact measurable_const
  | succ t ih =>
    rw [show (fun U ↦ trackedMoveCount d η₀ sleep U dir (t + 1)) =
        fun U ↦ trackedMoveCount d η₀ sleep U dir t +
          if trackedMoved d η₀ sleep U dir t = true then 1 else 0 from
      funext fun U ↦ trackedMoveCount_succ d η₀ sleep U dir t]
    exact ih.add (Measurable.ite
      (measurable_trackedMoved_U η₀ sleep dir t (measurableSet_singleton true))
      measurable_const measurable_const)

/-- Measurability of `U ↦ paddedDir d η₀ sleep U t p k`. -/
theorem measurable_paddedDir_U {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) (t k : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ paddedDir d η₀ sleep U t p k) := by
  induction t with
  | zero =>
    rw [show (fun U ↦ paddedDir d η₀ sleep U 0 p k) = fun _ ↦ p.2 k from
      funext fun _ ↦ paddedDir_zero d η₀ sleep _ p k]
    exact measurable_const
  | succ t ih =>
    rw [show (fun U ↦ paddedDir d η₀ sleep U (t + 1) p k) =
        fun U ↦ if trackedMoved d η₀ sleep U p.1 t = true ∧
            trackedMoveCount d η₀ sleep U p.1 t = k then
          p.1 (trackedPos d η₀ sleep U p.1 t)
            (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t (trackedPos d η₀ sleep U p.1 t))
        else paddedDir d η₀ sleep U t p k from
      funext fun U ↦ paddedDir_succ d η₀ sleep U t p k]
    exact Measurable.ite
      ((measurable_trackedMoved_U η₀ sleep p.1 t (measurableSet_singleton true)).inter
        (measurable_trackedMoveCount_U η₀ sleep p.1 t (measurableSet_singleton k)))
      ((Measurable.of_discrete (f := fun z : Fin d → ℤ ↦
        p.1 z (syncMoveOdom d η₀ (stackOfDir p.1 sleep) t z))).comp
        (measurable_trackedPos_U η₀ sleep p.1 t)) ih

private lemma indepFun_trackedPos_eval_U {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (t : ℕ) :
    IndepFun (fun U : ℕ → ℝ ↦ trackedPos d η₀ sleep U dir t)
      (fun U : ℕ → ℝ ↦ U t) uniformSeqMeasure := by
  have _ := isProbabilityMeasure_uniformUnitMeasure
  rcases trackedPos_depends_on_prefix η₀ sleep dir t with ⟨f, hf, hfeq⟩
  have hind : iIndepFun (fun (i : ℕ) (U : ℕ → ℝ) ↦ U i) uniformSeqMeasure := by
    rw [uniformSeqMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformUnitMeasure)
  rw [show (fun U ↦ trackedPos d η₀ sleep U dir t) = f ∘ (fun U (i : Fin t) ↦ U i.val) from
    funext hfeq]
  exact (hind.indepFun_prefix (fun i ↦ measurable_pi_apply i) t).comp hf measurable_id

private lemma particleCount_pos_of_syncMoves {d : ℕ} {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {t : ℕ} {z : Fin d → ℤ} (h : syncMoves d η₀ ω t z) :
    0 < (syncConfig d η₀ ω t z).particleCount := by
  rcases ARWState.isActive_iff_exists.mp ((syncMoves_def d η₀ ω t z).mp h).1 with ⟨n, hn⟩
  rw [hn]; simp

/-- Exact conditional fractional-mass identity: for every fixed instruction stack
`stackOfDir dir sleep`, round `t`, and site `y`,
`fracMass d η₀ (stackOfDir dir sleep) t 0 y = (η₀ 0 : ℝ) * ℙ(trackedPos ... t = y)`. -/
theorem fracMass_zero_eq_mul_measureReal_trackedPos {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ)
    (t : ℕ) (y : Fin d → ℤ) :
    fracMass d η₀ (stackOfDir dir sleep) t 0 y =
      (η₀ 0 : ℝ) * uniformSeqMeasure.real {U | trackedPos d η₀ sleep U dir t = y} := by
  have _ := isProbabilityMeasure_uniformUnitMeasure
  let ω := stackOfDir dir sleep
  induction t generalizing y with
  | zero =>
    rw [fracMass_zero]
    by_cases hy : y = 0
    · subst hy
      have hu : {U : ℕ → ℝ | trackedPos d η₀ sleep U dir 0 = 0} = Set.univ := by
        ext U; simp [trackedPos_zero]
      rw [ite_eq_left rfl, hu, probReal_univ, mul_one]
    · have he : {U : ℕ → ℝ | trackedPos d η₀ sleep U dir 0 = y} = ∅ := by
        ext U; simp [trackedPos_zero, Ne.symm hy]
      rw [ite_eq_right hy, he, measureReal_empty, mul_zero]
  | succ t ih =>
    have hind := indepFun_trackedPos_eval_U η₀ sleep dir t
    have hpos_m := measurable_trackedPos_U η₀ sleep dir t
    have hprob_inter (z : Fin d → ℤ) (s : Set ℝ) (hs : MeasurableSet s) :
        uniformSeqMeasure.real
          ({U : ℕ → ℝ | trackedPos d η₀ sleep U dir t = z} ∩ {U | U t ∈ s}) =
        uniformSeqMeasure.real {U : ℕ → ℝ | trackedPos d η₀ sleep U dir t = z} *
          uniformUnitMeasure.real s := by
      have h1 := hind.measure_inter_preimage_eq_mul (s := {z}) (t := s)
        (measurableSet_singleton z) hs
      have hU : uniformSeqMeasure ((fun U : ℕ → ℝ ↦ U t) ⁻¹' s) = uniformUnitMeasure s := by
        rw [← Measure.map_apply (measurable_pi_apply t) hs, uniformSeqMeasure_def,
          Measure.infinitePi_map_eval]
      have hs1 : (fun U : ℕ → ℝ ↦ trackedPos d η₀ sleep U dir t) ⁻¹' {z} =
          {U | trackedPos d η₀ sleep U dir t = z} := by ext U; rfl
      have hs2 : (fun U : ℕ → ℝ ↦ U t) ⁻¹' s = {U | U t ∈ s} := rfl
      rw [measureReal_def, ← hs1, ← hs2, h1, hU, ENNReal.toReal_mul, hs1,
        ← measureReal_def, ← measureReal_def]
    let Estay : Set (ℕ → ℝ) :=
      {U | trackedPos d η₀ sleep U dir t = y ∧ trackedMoved d η₀ sleep U dir t ≠ true}
    let Emove (z : Fin d → ℤ) : Set (ℕ → ℝ) :=
      {U | trackedPos d η₀ sleep U dir t = z ∧ trackedMoved d η₀ sleep U dir t = true ∧
        ω.move z (syncMoveOdom d η₀ ω t z) = y}
    have hdecomp : {U : ℕ → ℝ | trackedPos d η₀ sleep U dir (t + 1) = y} =
        Estay ∪ ⋃ z ∈ latticeNeighbors d y, Emove z := by
      ext U; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Estay, Emove]
      rw [trackedPos_succ]
      constructor
      · intro h
        by_cases hm : trackedMoved d η₀ sleep U dir t = true
        · rw [ite_eq_left hm] at h
          refine Or.inr ⟨trackedPos d η₀ sleep U dir t, ?_, rfl, hm, h⟩
          exact latticeNeighbors_symm.mp
            (h ▸ stackOfDir_move_mem_latticeNeighbors dir sleep _ _)
        · rw [ite_eq_right hm] at h; exact Or.inl ⟨h, hm⟩
      · rintro (⟨hpos, hm⟩ | ⟨z, _, hpos, hm, hmv⟩)
        · rw [ite_eq_right hm, hpos]
        · rw [ite_eq_left hm, hpos]; exact hmv
    have hEmove_meas : ∀ z, MeasurableSet (Emove z) := fun z ↦
      (hpos_m (measurableSet_singleton z)).inter
        ((measurable_trackedMoved_U η₀ sleep dir t (measurableSet_singleton true)).inter
          (MeasurableSet.const _))
    have hdisj_stay : Disjoint Estay (⋃ z ∈ latticeNeighbors d y, Emove z) := by
      rw [Set.disjoint_left]; intro U hU1 hU2
      rcases Set.mem_iUnion₂.mp hU2 with ⟨_, _, _, hm, _⟩; exact hU1.2 hm
    have hdisj_move :
        Set.PairwiseDisjoint (↑(latticeNeighbors d y) : Set (Fin d → ℤ)) Emove :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hmeas_union : uniformSeqMeasure.real {U | trackedPos d η₀ sleep U dir (t + 1) = y} =
        uniformSeqMeasure.real Estay +
          ∑ z ∈ latticeNeighbors d y, uniformSeqMeasure.real (Emove z) := by
      rw [hdecomp, measureReal_union hdisj_stay
          (Finset.measurableSet_biUnion _ fun z _ ↦ hEmove_meas z)
          (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_biUnion_finset hdisj_move (fun z _ ↦ hEmove_meas z)]
    have hstay_val : uniformSeqMeasure.real Estay =
        (if syncMoves d η₀ ω t y then
          1 - 1 / ((syncConfig d η₀ ω t y).particleCount : ℝ) else 1) *
          uniformSeqMeasure.real {U | trackedPos d η₀ sleep U dir t = y} := by
      by_cases hm : syncMoves d η₀ ω t y
      · have hpos_c := particleCount_pos_of_syncMoves hm
        let r : ℝ := 1 / ((syncConfig d η₀ ω t y).particleCount : ℝ)
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r ≤ 1 := by rw [div_le_one (by exact_mod_cast hpos_c)]; exact_mod_cast hpos_c
        have hEq : Estay = {U | trackedPos d η₀ sleep U dir t = y} ∩ {U | U t ∈ Set.Ici r} := by
          ext U; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Estay, r]
          refine and_congr_right fun hpos ↦ ?_
          rw [ne_eq, trackedMoved_eq_true_iff, hpos]
          exact ⟨fun h ↦ not_lt.mp fun hlt ↦ h ⟨hm, hlt⟩, fun hle ⟨_, hlt⟩ ↦ not_lt.mpr hle hlt⟩
        rw [ite_eq_left hm, hEq, hprob_inter y _ measurableSet_Ici,
          uniformUnitMeasure_real_Ici hr0 hr1, mul_comm]
      · have hEq : Estay = {U | trackedPos d η₀ sleep U dir t = y} := by
          ext U; simp only [Set.mem_ofPred_eq, Estay, and_iff_left_iff_imp]
          intro hpos htm
          exact hm (hpos ▸ ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mp htm).1)
        rw [ite_eq_right hm, one_mul, hEq]
    have hmove_val : ∀ z ∈ latticeNeighbors d y, uniformSeqMeasure.real (Emove z) =
        if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          uniformSeqMeasure.real {U | trackedPos d η₀ sleep U dir t = z} /
            ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0 := by
      intro z _
      by_cases hc : (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y
      · have hmv : syncMoves d η₀ ω t z :=
          (syncMoves_iff_exists_move d η₀ ω t z).mpr ⟨hc.1, y, hc.2⟩
        have htarget : ω.move z (syncMoveOdom d η₀ ω t z) = y := by
          rw [syncInstr_def] at hc; exact ((flatInstr_eq_move_iff _ _ _ _).mp hc.2).2
        have hpos_c := particleCount_pos_of_syncMoves hmv
        let r : ℝ := 1 / ((syncConfig d η₀ ω t z).particleCount : ℝ)
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r ≤ 1 := by rw [div_le_one (by exact_mod_cast hpos_c)]; exact_mod_cast hpos_c
        have hEq : Emove z = {U | trackedPos d η₀ sleep U dir t = z} ∩ {U | U t ∈ Set.Iio r} := by
          ext U; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iio, Emove, r]
          refine and_congr_right fun hpos ↦ ?_
          rw [trackedMoved_eq_true_iff, hpos]
          exact ⟨fun ⟨⟨_, hlt⟩, _⟩ ↦ hlt, fun hlt ↦ ⟨⟨hmv, hlt⟩, htarget⟩⟩
        rw [ite_eq_left hc, hEq, hprob_inter z _ measurableSet_Iio,
          uniformUnitMeasure_real_Iio hr0 hr1, mul_one_div]
      · have hEmpty : Emove z = ∅ := by
          ext U; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Emove]
          rintro ⟨hpos, htm, hmv_eq⟩
          have hmv : syncMoves d η₀ ω t z :=
            hpos ▸ ((trackedMoved_eq_true_iff d η₀ sleep U dir t).mp htm).1
          rcases (syncMoves_iff_exists_move d η₀ ω t z).mp hmv with ⟨ha, w, hw⟩
          have hwy : w = y := by
            rw [syncInstr_def] at hw
            exact (((flatInstr_eq_move_iff _ _ _ _).mp hw).2).symm.trans hmv_eq
          exact hc ⟨ha, hwy ▸ hw⟩
        rw [ite_eq_right hc, hEmpty, measureReal_empty]
    rw [fracMass_succ, ih y, hmeas_union, mul_add, hstay_val, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [ih z, hmove_val z hz]; split_ifs <;> ring

/-- Escape-mass identity: fractional mass originating at `0` outside `latticeBox d R` at round `t`
equals `(η₀ 0 : ℝ) * uniformSeqMeasure.real {U | R < siteInfNorm (trackedPos ... t)}`. -/
theorem sum_fracMass_outside_eq_mul_measureReal {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ) (R t : ℕ) :
    ∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η₀ (stackOfDir dir sleep) t 0 y =
      (η₀ 0 : ℝ) *
        uniformSeqMeasure.real {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} := by
  have hpos_m := measurable_trackedPos_U η₀ sleep dir t
  have hcover : {U : ℕ → ℝ | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} =
      ⋃ y ∈ latticeBox d t \ latticeBox d R, {U | trackedPos d η₀ sleep U dir t = y} := by
    ext U; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_sdiff, mem_latticeBox_iff]
    exact ⟨fun hR ↦ ⟨_, ⟨siteInfNorm_trackedPos_le d η₀ sleep U dir t, not_le.mpr hR⟩, rfl⟩,
      fun ⟨_, ⟨_, hyR⟩, hpos⟩ ↦ hpos ▸ not_le.mp hyR⟩
  have hdisj : Set.PairwiseDisjoint (↑(latticeBox d t \ latticeBox d R) : Set (Fin d → ℤ))
      (fun y ↦ {U : ℕ → ℝ | trackedPos d η₀ sleep U dir t = y}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hcover, measureReal_biUnion_finset hdisj
      (fun y _ ↦ hpos_m (measurableSet_singleton y)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦
    fracMass_zero_eq_mul_measureReal_trackedPos η₀ dir sleep t y

end UniformChoice

/-! ### 2. Direction Product Measures and Uniform Law of `paddedDir` -/

section DirectionLaw

/-- Single-step uniform probability measure on signed basis directions `Fin d × Bool`. -/
noncomputable def dirStepMeasure (d : ℕ) : Measure (Fin d × Bool) :=
  uniformOn (Set.univ : Set (Fin d × Bool))

/-- Definitional expansion of `dirStepMeasure`. -/
theorem dirStepMeasure_def (d : ℕ) :
    dirStepMeasure d = uniformOn (Set.univ : Set (Fin d × Bool)) := rfl

/-- `dirStepMeasure d` is a probability measure whenever `d ≥ 1`. -/
instance instIsProbabilityMeasureDirStepMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (dirStepMeasure d) := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  rw [dirStepMeasure_def]; infer_instance

/-- Every direction `p : Fin d × Bool` has mass `(2 * d)⁻¹` under `dirStepMeasure d`. -/
@[simp] theorem dirStepMeasure_singleton (d : ℕ) [NeZero d] (p : Fin d × Bool) :
    dirStepMeasure d {p} = (2 * (d : ℝ≥0∞))⁻¹ := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  rw [dirStepMeasure_def, uniformOn_univ, Measure.count_singleton]
  simp [Fintype.card_prod, mul_comm (d : ℝ≥0∞) 2, one_div]

/-- Product measure of i.i.d. uniform direction stacks on `(Fin d → ℤ) → ℕ → Fin d × Bool`. -/
noncomputable def dirStackMeasure (d : ℕ) : Measure ((Fin d → ℤ) → ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d

/-- Definitional expansion of `dirStackMeasure`. -/
theorem dirStackMeasure_def (d : ℕ) :
    dirStackMeasure d =
      Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d := rfl

/-- `dirStackMeasure d` is a probability measure whenever `d ≥ 1`. -/
instance instIsProbabilityMeasureDirStackMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (dirStackMeasure d) := by
  rw [dirStackMeasure_def]; infer_instance

/-- Product measure of i.i.d. uniform dummy directions on `ℕ → Fin d × Bool`. -/
noncomputable def dummyDirMeasure (d : ℕ) : Measure (ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d

/-- Definitional expansion of `dummyDirMeasure`. -/
theorem dummyDirMeasure_def (d : ℕ) :
    dummyDirMeasure d = Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d := rfl

/-- `dummyDirMeasure d` is a probability measure whenever `d ≥ 1`. -/
instance instIsProbabilityMeasureDummyDirMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (dummyDirMeasure d) := by
  rw [dummyDirMeasure_def]; infer_instance

/-- Measurability of `fun p ↦ stackOfDir p.1 p.2`. -/
theorem measurable_stackOfDir (d : ℕ) :
    Measurable (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × ((Fin d → ℤ) → ℕ → ℕ) ↦
      stackOfDir p.1 p.2) := by
  have hm : Measurable
      (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × ((Fin d → ℤ) → ℕ → ℕ) ↦
        (fun x k ↦ x + latticeSignedBasis d (p.1 x k), p.2)) :=
    (Measurable.of_eval fun x ↦ Measurable.of_eval fun k ↦
      (Measurable.of_discrete (f := fun b : Fin d × Bool ↦ x + latticeSignedBasis d b)).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst))).prodMk
      measurable_snd
  exact (arwStackMeasurableEquiv (Fin d → ℤ)).symm.measurable.comp hm

/-- Pushing `(dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam)` forward along
`fun p ↦ stackOfDir p.1 p.2` equals `arwStackMeasure (latticeNeighbors d) lam`. -/
theorem map_stackOfDir_eq_arwStackMeasure (d : ℕ) [NeZero d] (lam : ℝ) :
    ((dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam)).map
        (fun p ↦ stackOfDir p.1 p.2) =
      arwStackMeasure (latticeNeighbors d) lam := by
  let step (x : Fin d → ℤ) : Fin d × Bool → Fin d → ℤ := fun b ↦ x + latticeSignedBasis d b
  have hstep (x : Fin d → ℤ) :
      (dirStepMeasure d).map (step x) = siteMoveStepMeasure (latticeNeighbors d) x := by
    refine Set.BijOn.map_uniformOn
      ⟨fun b _ ↦ add_latticeSignedBasis_mem_latticeNeighbors x b,
       fun _ _ _ _ h ↦ latticeSignedBasis_injective d (add_left_cancel h),
       fun y hy ↦ ?_⟩
    rcases mem_latticeNeighbors_iff.mp (Finset.mem_coe.mp hy) with ⟨b, hb⟩
    exact ⟨b, Set.mem_univ b, hb⟩
  let siteMap (x : Fin d → ℤ) : (ℕ → Fin d × Bool) → ℕ → Fin d → ℤ := fun s k ↦ step x (s k)
  have hmSite (x : Fin d → ℤ) : Measurable (siteMap x) :=
    Measurable.of_eval fun k ↦
      (Measurable.of_discrete (f := step x)).comp (measurable_pi_apply k)
  have hsite (x : Fin d → ℤ) :
      (Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d).map (siteMap x) =
        siteMoveStackMeasure (latticeNeighbors d) x := by
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ (Measurable.of_discrete : Measurable (step x)))]
    change Measure.infinitePi (fun _ : ℕ ↦ (dirStepMeasure d).map (step x)) =
      Measure.infinitePi (fun _ : ℕ ↦ siteMoveStepMeasure (latticeNeighbors d) x)
    congr 1; funext _; exact hstep x
  let dirMap : ((Fin d → ℤ) → ℕ → Fin d × Bool) → (Fin d → ℤ) → ℕ → Fin d → ℤ :=
    fun dir x ↦ siteMap x (dir x)
  have hmDir : Measurable dirMap :=
    Measurable.of_eval fun x ↦ (hmSite x).comp (measurable_pi_apply x)
  have hmove : (dirStackMeasure d).map dirMap = moveStackMeasure (latticeNeighbors d) := by
    rw [dirStackMeasure_def, Measure.infinitePi_map_pi _ hmSite]
    change Measure.infinitePi (fun x ↦ (Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d).map
        (siteMap x)) = Measure.infinitePi (siteMoveStackMeasure (latticeNeighbors d))
    congr 1; funext x; exact hsite x
  change ((dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam)).map
      ((arwStackMeasurableEquiv (Fin d → ℤ)).symm ∘ Prod.map dirMap id) = _
  rw [← Measure.map_map (arwStackMeasurableEquiv (Fin d → ℤ)).symm.measurable
      (hmDir.prodMap measurable_id),
    ← Measure.map_prod_map (dirStackMeasure d) (sleepStackMeasure (Fin d → ℤ) lam) hmDir
      measurable_id,
    Measure.map_id, hmove]
  rfl

private lemma pi_dirStepMeasure_eq_uniformOn {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι ↦ dirStepMeasure d) =
      uniformOn (Set.univ : Set (ι → Fin d × Bool)) := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  refine Measure.ext_of_singleton fun f ↦ ?_
  have hsing : ({f} : Set (ι → Fin d × Bool)) = Set.univ.pi (fun i ↦ {f i}) := by
    ext g; simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  simp only [dirStepMeasure_singleton, Finset.prod_const, Finset.card_univ]
  rw [← hsing, uniformOn_univ, Measure.count_singleton]
  simp [Fintype.card_prod, mul_comm (d : ℝ≥0∞) 2, ENNReal.inv_pow, one_div]

private lemma map_restrictBox_dirStackMeasure (d T : ℕ) [NeZero d] :
    (dirStackMeasure d).map
        (fun (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
          (q : ↥(latticeBox d (2 * T)) × Fin T) ↦ dir q.1.val q.2.val) =
      uniformOn (Set.univ : Set ((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool)) := by
  have hind : iIndepFun (fun q : ↥(latticeBox d (2 * T)) × Fin T ↦
      fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val)
      (dirStackMeasure d) := by
    have hall : iIndepFun (fun p : (Fin d → ℤ) × ℕ ↦
        fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir p.1 p.2) (dirStackMeasure d) := by
      rw [dirStackMeasure_def]
      exact iIndepFun_uncurry_infinitePi'
        (μ := fun (_ : Fin d → ℤ) (_ : ℕ) ↦ dirStepMeasure d)
        (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
    have hinj : Function.Injective
        (fun q : ↥(latticeBox d (2 * T)) × Fin T ↦ (q.1.val, q.2.val)) := by
      rintro ⟨⟨x₁, _⟩, ⟨k₁, _⟩⟩ ⟨⟨x₂, _⟩, ⟨k₂, _⟩⟩ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)
    exact hall.precomp hinj
  have hmarg (q : ↥(latticeBox d (2 * T)) × Fin T) :
      (dirStackMeasure d).map (fun dir ↦ dir q.1.val q.2.val) = dirStepMeasure d := by
    change (dirStackMeasure d).map ((fun s : ℕ → Fin d × Bool ↦ s q.2.val) ∘
      (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val)) = _
    rw [← Measure.map_map (measurable_pi_apply q.2.val) (measurable_pi_apply q.1.val),
      dirStackMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmeas : ∀ q : ↥(latticeBox d (2 * T)) × Fin T,
      AEMeasurable (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val)
        (dirStackMeasure d) := fun q ↦
    ((measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind, ← pi_dirStepMeasure_eq_uniformOn]
  congr 1; funext q; exact hmarg q

private lemma map_restrictDummy_dummyDirMeasure (d n : ℕ) [NeZero d] :
    (dummyDirMeasure d).map (fun (γ : ℕ → Fin d × Bool) (j : Fin n) ↦ γ j.val) =
      uniformOn (Set.univ : Set (Fin n → Fin d × Bool)) := by
  have hind : iIndepFun (fun j : Fin n ↦ fun γ : ℕ → Fin d × Bool ↦ γ j.val)
      (dummyDirMeasure d) := by
    have hall : iIndepFun (fun k : ℕ ↦ fun γ : ℕ → Fin d × Bool ↦ γ k)
        (dummyDirMeasure d) := by
      rw [dummyDirMeasure_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ dirStepMeasure d)
    exact hall.precomp Fin.val_injective
  have hmarg (j : Fin n) :
      (dummyDirMeasure d).map (fun γ : ℕ → Fin d × Bool ↦ γ j.val) = dirStepMeasure d := by
    rw [dummyDirMeasure_def]; exact Measure.infinitePi_map_eval _ j.val
  rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun j : Fin n ↦ (measurable_pi_apply j.val).aemeasurable)).mp hind,
    ← pi_dirStepMeasure_eq_uniformOn]
  congr 1; funext j; exact hmarg j

private lemma paddedDir_factor_fin {d : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ) (T n : ℕ) :
    (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool) ↦
        fun j : Fin n ↦ paddedDir d η₀ sleep U T p j.val) =
      paddedDirFin η₀ sleep U T n T ∘ Prod.map
        (fun dir (q : ↥(latticeBox d (2 * T)) × Fin T) ↦ dir q.1.val q.2.val)
        (fun γ (j : Fin n) ↦ γ j.val) :=
  funext fun ⟨dir, γ⟩ ↦ funext fun j ↦
    (paddedDirFin_eq_paddedDir_of_eq_on_box η₀ sleep U T n dir γ
      (fun q ↦ dir q.1.val q.2.val, fun i ↦ γ i.val)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) T le_rfl j).symm

/-- Exact finite-horizon uniform law of `paddedDir`: for fixed `(η₀, sleep, U)` and `T, n : ℕ`,
the first `n` coordinates of `paddedDir ... T` have law `Measure.pi (fun _ ↦ dirStepMeasure d)`. -/
theorem map_paddedDir_eq_pi {d : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ) (T n : ℕ) :
    ((dirStackMeasure d).prod (dummyDirMeasure d)).map
        (fun p (j : Fin n) ↦ paddedDir d η₀ sleep U T p j.val) =
      Measure.pi (fun _ : Fin n ↦ dirStepMeasure d) := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  let φ : ((Fin d → ℤ) → ℕ → Fin d × Bool) →
      (↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool := fun dir q ↦ dir q.1.val q.2.val
  let ψ : (ℕ → Fin d × Bool) → Fin n → Fin d × Bool := fun γ j ↦ γ j.val
  have hφ : Measurable φ := Measurable.of_eval fun q ↦
    (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)
  have hψ : Measurable ψ := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have hprod_unif : ((dirStackMeasure d).prod (dummyDirMeasure d)).map (Prod.map φ ψ) =
      uniformOn (Set.univ : Set (((↥(latticeBox d (2 * T)) × Fin T) → Fin d × Bool) ×
        (Fin n → Fin d × Bool))) := by
    rw [← Measure.map_prod_map (dirStackMeasure d) (dummyDirMeasure d) hφ hψ,
      map_restrictBox_dirStackMeasure, map_restrictDummy_dummyDirMeasure]
    refine Measure.ext_of_singleton fun ⟨f, g⟩ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
      uniformOn_univ, uniformOn_univ, uniformOn_univ, Measure.count_singleton,
      Measure.count_singleton, Measure.count_singleton]
    simp only [Fintype.card_prod, Nat.cast_mul, one_div]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [paddedDir_factor_fin η₀ sleep U T n,
    ← Measure.map_map Measurable.of_discrete (hφ.prodMap hψ), hprod_unif]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), uniformOn_univ,
    pi_dirStepMeasure_eq_uniformOn, uniformOn_univ, Measure.count_singleton]
  have hpre : paddedDirFin η₀ sleep U T n T ⁻¹' {w} =
      ↑(Finset.univ.filter (fun p ↦ paddedDirFin η₀ sleep U T n T p = w)) := by ext p; simp
  rw [hpre, Measure.count_apply_finset, card_paddedDirFin_eq_pow]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_bool, mul_comm d 2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  set a : ℝ≥0∞ := (2 * (d : ℝ≥0∞)) ^ ((latticeBox d (2 * T)).card * T)
  set b : ℝ≥0∞ := (2 * (d : ℝ≥0∞)) ^ n
  have ha0 : a ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne d)))
  have hat : a ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_comm a⁻¹ b⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel ha0 hat, mul_one, one_div]

/-- Exact equality of event probabilities for functions of the first `n` steps of `paddedDir`
compared against `dummyDirMeasure d`. -/
theorem measure_paddedDir_preimage_eq_dummyDirMeasure {d : ℕ} [NeZero d]
    (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ) (T n : ℕ)
    (A : Set (Fin n → Fin d × Bool)) :
    ((dirStackMeasure d).prod (dummyDirMeasure d))
        {p | (fun j : Fin n ↦ paddedDir d η₀ sleep U T p j.val) ∈ A} =
      (dummyDirMeasure d) {w | (fun j : Fin n ↦ w j.val) ∈ A} := by
  have hφ : Measurable (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool) ↦
      fun j : Fin n ↦ paddedDir d η₀ sleep U T p j.val) := by
    rw [paddedDir_factor_fin η₀ sleep U T n]
    exact Measurable.of_discrete.comp
      ((Measurable.of_eval fun q : ↥(latticeBox d (2 * T)) × Fin T ↦
        (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)).prodMap
        (Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply j.val))
  have hψ : Measurable (fun γ : ℕ → Fin d × Bool ↦ fun j : Fin n ↦ γ j.val) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  change ((dirStackMeasure d).prod (dummyDirMeasure d))
      ((fun p (j : Fin n) ↦ paddedDir d η₀ sleep U T p j.val) ⁻¹' A) =
    (dummyDirMeasure d) ((fun γ (j : Fin n) ↦ γ j.val) ⁻¹' A)
  rw [← Measure.map_apply hφ MeasurableSet.of_discrete,
    ← Measure.map_apply hψ MeasurableSet.of_discrete,
    map_paddedDir_eq_pi, map_restrictDummy_dummyDirMeasure, pi_dirStepMeasure_eq_uniformOn]

end DirectionLaw

/-! ### 3. Displacement Walk, Origin-Visit Comparison, Pólya Recurrence, and Escape Bound -/

section DisplacementWalk

/-- Cumulative displacement walk in `Fin d → ℤ` built from a direction sequence `w`. -/
def dirWalk (d : ℕ) (w : ℕ → Fin d × Bool) : ℕ → Fin d → ℤ
  | 0 => 0
  | k + 1 => dirWalk d w k + latticeSignedBasis d (w k)

/-- At step `0`, `dirWalk` starts at `0`. -/
@[simp, grind =] theorem dirWalk_zero (d : ℕ) (w : ℕ → Fin d × Bool) :
    dirWalk d w 0 = 0 := rfl

/-- One-step recurrence for `dirWalk`. -/
@[simp, grind =] theorem dirWalk_succ (d : ℕ) (w : ℕ → Fin d × Bool) (k : ℕ) :
    dirWalk d w (k + 1) = dirWalk d w k + latticeSignedBasis d (w k) := rfl

/-- Closed-form partial-sum formula for `dirWalk`. -/
theorem dirWalk_eq_sum (d : ℕ) (w : ℕ → Fin d × Bool) (k : ℕ) :
    dirWalk d w k = ∑ j ∈ Finset.range k, latticeSignedBasis d (w j) := by
  induction k with | zero => simp | succ k ih => rw [dirWalk_succ, ih, Finset.sum_range_succ]

/-- `dirWalk` agrees up to step `k` when direction sequences agree strictly before `k`. -/
theorem dirWalk_congr {d : ℕ} {w₁ w₂ : ℕ → Fin d × Bool} {k : ℕ}
    (h : ∀ j < k, w₁ j = w₂ j) : dirWalk d w₁ k = dirWalk d w₂ k := by
  rw [dirWalk_eq_sum, dirWalk_eq_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

/-- Each step of `dirWalk` changes `siteInfNorm` by at most `1`, so `siteInfNorm ≤ k`. -/
theorem siteInfNorm_dirWalk_le (d : ℕ) (w : ℕ → Fin d × Bool) (k : ℕ) :
    siteInfNorm (dirWalk d w k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dirWalk_succ]
    exact le_trans (siteInfNorm_add_latticeSignedBasis_le _ _) (Nat.add_le_add_right ih 1)

/-- Number of origin visits of `dirWalk d w` during steps `0, …, R - 1`. -/
def dirWalkZeroVisits (d : ℕ) (w : ℕ → Fin d × Bool) (R : ℕ) : ℕ :=
  ((Finset.range R).filter (fun k ↦ dirWalk d w k = 0)).card

/-- Definitional expansion of `dirWalkZeroVisits`. -/
theorem dirWalkZeroVisits_def (d : ℕ) (w : ℕ → Fin d × Bool) (R : ℕ) :
    dirWalkZeroVisits d w R = ((Finset.range R).filter (fun k ↦ dirWalk d w k = 0)).card := rfl

/-- `dirWalkZeroVisits d w R` is monotone in `R`. -/
theorem dirWalkZeroVisits_mono (d : ℕ) (w : ℕ → Fin d × Bool) {R₁ R₂ : ℕ}
    (h : R₁ ≤ R₂) : dirWalkZeroVisits d w R₁ ≤ dirWalkZeroVisits d w R₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- `dirWalkZeroVisits d w R` depends only on the first `R` entries of `w`. -/
theorem dirWalkZeroVisits_congr {d R : ℕ} {w₁ w₂ : ℕ → Fin d × Bool}
    (h : ∀ j < R, w₁ j = w₂ j) : dirWalkZeroVisits d w₁ R = dirWalkZeroVisits d w₂ R := by
  rw [dirWalkZeroVisits_def, dirWalkZeroVisits_def]
  congr 1; refine Finset.filter_congr fun k hk ↦ ?_
  rw [dirWalk_congr fun j hj ↦ h j (lt_trans hj (Finset.mem_range.mp hk))]

/-- Deterministic trajectory invariant: for all `t ≤ T`, the tracked particle sits at
`dirWalk d (paddedDir d η₀ sleep U T p) (trackedMoveCount d η₀ sleep U p.1 t)`. -/
theorem trackedPos_eq_dirWalk_trackedMoveCount {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) {T : ℕ} :
    ∀ t ≤ T, trackedPos d η₀ sleep U p.1 t =
      dirWalk d (paddedDir d η₀ sleep U T p) (trackedMoveCount d η₀ sleep U p.1 t) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_le : t ≤ T := Nat.le_of_succ_le ht
    rw [trackedPos_succ, trackedMoveCount_succ]
    by_cases hm : trackedMoved d η₀ sleep U p.1 t = true
    · rw [ite_eq_left hm, ite_eq_left hm, dirWalk_succ, ← ih ht_le, stackOfDir_move,
        paddedDir_eq_of_trackedMoved ht hm rfl]
    · rw [ite_eq_right hm, ite_eq_right hm, add_zero, ih ht_le]

private lemma exists_round_of_lt_trackedMoveCount {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ) (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    {T k : ℕ} (hk : k < trackedMoveCount d η₀ sleep U dir T) :
    ∃ s < T, trackedMoved d η₀ sleep U dir s = true ∧
      trackedMoveCount d η₀ sleep U dir s = k := by
  induction T with
  | zero => simp at hk
  | succ T ih =>
    rw [trackedMoveCount_succ] at hk
    by_cases hm : trackedMoved d η₀ sleep U dir T = true
    · rw [ite_eq_left hm] at hk
      by_cases heq : k = trackedMoveCount d η₀ sleep U dir T
      · exact ⟨T, Nat.lt_succ_self T, hm, heq.symm⟩
      · rcases ih (by omega) with ⟨s, hs, hms, hcs⟩
        exact ⟨s, Nat.lt_succ_of_lt hs, hms, hcs⟩
    · rw [ite_eq_right hm, add_zero] at hk
      rcases ih hk with ⟨s, hs, hms, hcs⟩; exact ⟨s, Nat.lt_succ_of_lt hs, hms, hcs⟩

private lemma syncMoveOdom_eq_card_moves {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (T : ℕ) (x : Fin d → ℤ) :
    syncMoveOdom d η₀ ω T x =
      ((Finset.range T).filter (fun s ↦ syncMoves d η₀ ω s x)).card := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [syncMoveOdom_succ, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Deterministic origin-visit bound: the number of origin visits of `dirWalk (paddedDir T p)`
before `trackedMoveCount T` is at most `syncMoveOdom ... T 0`. -/
theorem dirWalkZeroVisits_trackedMoveCount_le_syncMoveOdom {d : ℕ}
    (η₀ : (Fin d → ℤ) → ℕ) (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) (T : ℕ) :
    dirWalkZeroVisits d (paddedDir d η₀ sleep U T p) (trackedMoveCount d η₀ sleep U p.1 T) ≤
      syncMoveOdom d η₀ (stackOfDir p.1 sleep) T 0 := by
  classical
  rw [dirWalkZeroVisits_def, syncMoveOdom_eq_card_moves]
  let hex := @exists_round_of_lt_trackedMoveCount d η₀ sleep U p.1 T
  let f : ℕ → ℕ := fun k ↦
    if hk : k < trackedMoveCount d η₀ sleep U p.1 T then Classical.choose (hex hk) else 0
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro k hk
    have hkf := Finset.mem_filter.mp hk
    have hkr : k < trackedMoveCount d η₀ sleep U p.1 T := Finset.mem_range.mp hkf.1
    have hspec := Classical.choose_spec (hex hkr)
    have hf_eq : f k = Classical.choose (hex hkr) := dite_eq_left hkr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, hf_eq]
    refine ⟨hspec.1, ?_⟩
    have hpos : trackedPos d η₀ sleep U p.1 (f k) = 0 := by
      rw [hf_eq, trackedPos_eq_dirWalk_trackedMoveCount η₀ sleep U p _ (le_of_lt hspec.1),
        hspec.2.2, hkf.2]
    have hmv := ((trackedMoved_eq_true_iff d η₀ sleep U p.1 (f k)).mp (hf_eq ▸ hspec.2.1)).1
    rw [hpos] at hmv; exact hf_eq ▸ hmv
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁r : k₁ < trackedMoveCount d η₀ sleep U p.1 T :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1
    have hk₂r : k₂ < trackedMoveCount d η₀ sleep U p.1 T :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
    have hs₁ := Classical.choose_spec (hex hk₁r)
    have hs₂ := Classical.choose_spec (hex hk₂r)
    have hf₁ : f k₁ = Classical.choose (hex hk₁r) := dite_eq_left hk₁r
    have hf₂ : f k₂ = Classical.choose (hex hk₂r) := dite_eq_left hk₂r
    exact hs₁.2.2.symm.trans
      ((congrArg (trackedMoveCount d η₀ sleep U p.1) (hf₁.symm.trans (heq.trans hf₂))).trans
        hs₂.2.2)

/-- Escape-implies-visit bound: if the tracked particle escapes outside `latticeBox d R` by round
`T`, then `dirWalkZeroVisits d (paddedDir d η₀ sleep U T p) R ≤ syncMoveOdom ... T 0`. -/
theorem dirWalkZeroVisits_le_syncMoveOdom_of_escape {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (U : ℕ → ℝ)
    (p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) {R T : ℕ}
    (hesc : R < siteInfNorm (trackedPos d η₀ sleep U p.1 T)) :
    dirWalkZeroVisits d (paddedDir d η₀ sleep U T p) R ≤
      syncMoveOdom d η₀ (stackOfDir p.1 sleep) T 0 := by
  have hR_le : R ≤ trackedMoveCount d η₀ sleep U p.1 T := by
    have hnorm : siteInfNorm (trackedPos d η₀ sleep U p.1 T) ≤
        trackedMoveCount d η₀ sleep U p.1 T := by
      rw [trackedPos_eq_dirWalk_trackedMoveCount η₀ sleep U p T le_rfl]
      exact siteInfNorm_dirWalk_le d _ _
    omega
  exact (dirWalkZeroVisits_mono d _ hR_le).trans
    (dirWalkZeroVisits_trackedMoveCount_le_syncMoveOdom η₀ sleep U p T)

/-- Under `dummyDirMeasure d`, the displacement walk `dirWalk d` has the exact Markov-chain path
law `markovChainLaw (Measure.dirac 0) (latticeWalk d)`. -/
theorem hasLaw_dirWalk_markovChainLaw (d : ℕ) [NeZero d] :
    HasLaw (dirWalk d) (markovChainLaw (Measure.dirac 0) (latticeWalk d)) (dummyDirMeasure d) := by
  have hU_meas (n : ℕ) : Measurable (fun w : ℕ → Fin d × Bool ↦ latticeSignedBasis d (w n)) :=
    Measurable.of_discrete.comp (measurable_pi_apply n)
  have hind_eval :
      iIndepFun (fun (n : ℕ) (w : ℕ → Fin d × Bool) ↦ w n) (dummyDirMeasure d) := by
    rw [dummyDirMeasure_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ dirStepMeasure d)
  have hind : iIndepFun (fun (n : ℕ) (w : ℕ → Fin d × Bool) ↦ latticeSignedBasis d (w n))
      (dummyDirMeasure d) :=
    hind_eval.comp (fun _ ↦ latticeSignedBasis d) (fun _ ↦ Measurable.of_discrete)
  have hlaw : ∀ n : ℕ, HasLaw (fun w : ℕ → Fin d × Bool ↦ latticeSignedBasis d (w n))
      (latticeStepMeasure d) (dummyDirMeasure d) := fun n ↦ by
    refine ⟨(hU_meas n).aemeasurable, ?_⟩
    rw [show (fun w : ℕ → Fin d × Bool ↦ latticeSignedBasis d (w n)) =
        latticeSignedBasis d ∘ (fun w : ℕ → Fin d × Bool ↦ w n) from rfl,
      ← Measure.map_map (Measurable.of_discrete (f := latticeSignedBasis d))
        (measurable_pi_apply n),
      dummyDirMeasure_def, Measure.infinitePi_map_eval, dirStepMeasure_def, latticeStepMeasure_def]
  have hps :=
    TauCeti.Probability.hasLaw_markovChainLaw_partialSums hind hlaw (0 : Fin d → ℤ)
  have hmk : markovChainLaw (Measure.dirac 0) (latticeWalk d) =
      markovChainLaw (Measure.dirac 0) (latticeStepMeasure d).additiveWalk := by
    have hcongr : ∀ {κ₁ κ₂ : Kernel (Fin d → ℤ) (Fin d → ℤ)}
        [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
        κ₁ = κ₂ → markovChainLaw (Measure.dirac 0) κ₁ = markovChainLaw (Measure.dirac 0) κ₂ := by
      rintro κ _ _ _ rfl; rfl
    exact hcongr (latticeWalk_def d)
  have hps' : HasLaw (fun w n ↦ (0 : Fin d → ℤ) + ∑ j ∈ Finset.range n, latticeSignedBasis d (w j))
      (markovChainLaw (Measure.dirac 0) (latticeWalk d)) (dummyDirMeasure d) :=
    ⟨hps.aemeasurable, hps.map_eq.trans hmk.symm⟩
  refine hps'.congr (Filter.Eventually.of_forall fun w ↦ funext fun k ↦ ?_)
  dsimp only; rw [zero_add, dirWalk_eq_sum]

/-- In dimensions `1 ≤ d ≤ 2`, almost every direction sequence under `dummyDirMeasure d` makes
unboundedly many origin visits. -/
theorem ae_forall_exists_lt_dirWalkZeroVisits {d : ℕ} [NeZero d] (hd : d ≤ 2) :
    ∀ᵐ w ∂dummyDirMeasure d, ∀ L : ℕ, ∃ R : ℕ, L < dirWalkZeroVisits d w R := by
  have hlaw := hasLaw_dirWalk_markovChainLaw d
  have hinf := latticeWalk_ae_forall_infinite_visits hd (Measure.dirac (0 : Fin d → ℤ))
  rw [← hlaw.map_eq] at hinf
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hinf] with w hw L
  obtain ⟨S, hSsub, hScard⟩ := (hw 0).exists_subset_card_eq (L + 1)
  refine ⟨S.sup id + 1, ?_⟩
  have hsub : S ⊆ (Finset.range (S.sup id + 1)).filter (fun k ↦ dirWalk d w k = 0) :=
    fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hSsub hk⟩
  rw [dirWalkZeroVisits_def]
  have hle := Finset.card_le_card hsub; omega

/-- In dimensions `1 ≤ d ≤ 2`, for every threshold `L : ℕ`, the probability that the first `R`
steps of `dirWalk d` visit the origin at most `L` times tends to `0` as `R → ∞`. -/
theorem tendsto_measureReal_dirWalkZeroVisits_le {d : ℕ} [NeZero d] (hd : d ≤ 2) (L : ℕ) :
    Tendsto (fun R : ℕ ↦ (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L})
      atTop (𝓝 0) := by
  let A : ℕ → Set (ℕ → Fin d × Bool) := fun R ↦ {w | dirWalkZeroVisits d w R ≤ L}
  have hA_meas : ∀ R, MeasurableSet (A R) := fun R ↦ by
    have hfact : (fun w : ℕ → Fin d × Bool ↦ dirWalkZeroVisits d w R) =
        (fun v : Fin R → Fin d × Bool ↦
          dirWalkZeroVisits d (fun j ↦ if hj : j < R then v ⟨j, hj⟩ else (0, true)) R) ∘
        (fun w (j : Fin R) ↦ w j.val) :=
      funext fun w ↦ dirWalkZeroVisits_congr fun j hj ↦ by simp [hj]
    have hfun : Measurable (fun w : ℕ → Fin d × Bool ↦ dirWalkZeroVisits d w R) := by
      rw [hfact]
      exact Measurable.of_discrete.comp (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)
    exact hfun (MeasurableSet.of_discrete : MeasurableSet {m : ℕ | m ≤ L})
  have hanti : Antitone A := fun _ _ h w hw ↦ le_trans (dirWalkZeroVisits_mono d w h) hw
  have hinter : dummyDirMeasure d (⋂ R, A R) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_forall_exists_lt_dirWalkZeroVisits hd] with w hw hmem
    rcases hw L with ⟨R, hR⟩
    have hle : dirWalkZeroVisits d w R ≤ L := Set.mem_iInter.mp hmem R; omega
  have htend_enn : Tendsto (fun R ↦ dummyDirMeasure d (A R)) atTop (𝓝 0) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun R ↦ (hA_meas R).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
  simpa only [Function.comp_def, ENNReal.toReal_zero, ← measureReal_def] using ht

private lemma arw_box_factor {d R K : ℕ} {α : Type*} [MeasurableSpace α]
    (g : ARWStack (Fin d → ℤ) → α)
    (hg : ∀ ω₁ ω₂ : ARWStack (Fin d → ℤ),
      (∀ y ∈ latticeBox d R, ∀ k < K, ω₁.move y k = ω₂.move y k) →
      (∀ y ∈ latticeBox d R, ∀ k < K, ω₁.sleep y k = ω₂.sleep y k) →
      g ω₁ = g ω₂) :
    Measurable g := by
  let B := latticeBox d R
  let proj : ARWStack (Fin d → ℤ) → (↥B × Fin K → Fin d → ℤ) × (↥B × Fin K → ℕ) :=
    fun ω ↦ (fun q ↦ ω.move q.1.val q.2.val, fun q ↦ ω.sleep q.1.val q.2.val)
  have hproj : Measurable proj :=
    (Measurable.of_eval fun q : ↥B × Fin K ↦
      (measurable_pi_apply q.2.val).comp
        ((measurable_pi_apply q.1.val).comp measurable_move)).prodMk
    (Measurable.of_eval fun q : ↥B × Fin K ↦
      (measurable_pi_apply q.2.val).comp
        ((measurable_pi_apply q.1.val).comp measurable_sleep))
  let extS : (↥B × Fin K → Fin d → ℤ) × (↥B × Fin K → ℕ) → ARWStack (Fin d → ℤ) :=
    fun q ↦
      ⟨fun y k ↦ if hy : y ∈ B then if hk : k < K then q.1 (⟨y, hy⟩, ⟨k, hk⟩) else 0 else 0,
       fun y k ↦ if hy : y ∈ B then if hk : k < K then q.2 (⟨y, hy⟩, ⟨k, hk⟩) else 0 else 0⟩
  have hfact : g = (fun q ↦ g (extS q)) ∘ proj := funext fun ω ↦ hg ω (extS (proj ω))
    (fun y hy k hk ↦ by simp [extS, proj, B, hy, hk])
    (fun y hy k hk ↦ by simp [extS, proj, B, hy, hk])
  rw [hfact]; exact Measurable.of_discrete.comp hproj

/-- For fixed `η₀`, round `t`, and site `x`, `ω ↦ syncMoveOdom d η₀ ω t x` is measurable. -/
theorem measurable_syncMoveOdom {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ syncMoveOdom d η₀ ω t x) := by
  refine arw_box_factor (R := siteInfNorm x + t) (K := t + 1) _ fun ω₁ ω₂ hm hs ↦ ?_
  have hsync := sync_eq_of_eq_on_box (d := d) (R := siteInfNorm x) (t := t)
    (η₁ := η₀) (η₂ := η₀) (fun _ _ ↦ rfl)
    (fun y hy k hk ↦ hs y hy k (Nat.lt_succ_of_lt hk))
    (fun y hy k hk ↦ hm y hy k (Nat.lt_succ_of_lt hk)) t le_rfl x (mem_latticeBox_iff.mpr le_rfl)
  rw [syncMoveOdom_def, syncMoveOdom_def, hsync.1]
  have hbx : x ∈ latticeBox d (siteInfNorm x + t) := mem_latticeBox_iff.mpr (Nat.le_add_right _ _)
  exact blockIndex_congr fun j hj ↦
    hs x hbx j (Nat.lt_succ_of_le (hj.trans (syncFlatOdom_le d η₀ ω₂ t x)))

/-- For fixed `η₀`, round `t`, and sites `x, y`, `ω ↦ fracMass d η₀ ω t x y` is measurable. -/
theorem measurable_fracMass {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ) (t : ℕ) (x y : Fin d → ℤ) :
    Measurable (fun ω : ARWStack (Fin d → ℤ) ↦ fracMass d η₀ ω t x y) :=
  arw_box_factor (R := siteInfNorm y + t) (K := t) _ fun _ _ hm hs ↦
    fracMass_eq_of_eq_on_box d (R := siteInfNorm y) (t := t) (fun _ _ ↦ rfl) hs hm t le_rfl x y
      (mem_latticeBox_iff.mpr (by omega))

private noncomputable def dirEscapeInd {d : ℕ} (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (L R t : ℕ)
    (q : (((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) × (ℕ → ℝ)) : ℝ :=
  if syncMoveOdom d η₀ (stackOfDir q.1.1 sleep) t 0 ≤ L ∧
      R < siteInfNorm (trackedPos d η₀ sleep q.2 q.1.1 t) then 1 else 0

private lemma measurable_dirEscapeInd {d : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (L R t : ℕ) :
    Measurable (dirEscapeInd η₀ sleep L R t) := by
  let φ : ((Fin d → ℤ) → ℕ → Fin d × Bool) →
      (↥(latticeBox d (2 * t)) × Fin t) → Fin d × Bool := fun dir q ↦ dir q.1.val q.2.val
  have hφ : Measurable φ := Measurable.of_eval fun q ↦
    (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)
  have hG_ext : ∀ p U,
      dirEscapeInd η₀ sleep L R t (p, U) =
        dirEscapeInd η₀ sleep L R t ((extendLatticeDir (φ p.1), p.2), U) := fun p U ↦ by
    have hsync := sync_eq_of_eq_on_box (d := d) (R := t) (t := t) (η₁ := η₀) (η₂ := η₀)
      (ω₁ := stackOfDir (extendLatticeDir (φ p.1)) sleep) (ω₂ := stackOfDir p.1 sleep)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) fun y hy k hk ↦ by
        have hy' : y ∈ latticeBox d (2 * t) := by simpa [two_mul] using hy
        simp only [stackOfDir_move, extendLatticeDir_apply_of_mem _ hy' hk]; rfl
    have htr := tracked_congr_of_sync (d := d) (t := t) (η₀ := η₀) (sleep := sleep) (U := U)
      (dir₁ := extendLatticeDir (φ p.1)) (dir₂ := p.1)
      (fun s hs z hzn ↦ hsync s hs z (mem_latticeBox_iff.mpr (hzn.trans hs)))
      (fun s hs z hzn _ ↦ by
        have hz2 : z ∈ latticeBox d (2 * t) := mem_latticeBox_iff.mpr (by omega)
        have hml : syncMoveOdom d η₀ (stackOfDir (extendLatticeDir (φ p.1)) sleep) s z < t :=
          lt_of_le_of_lt (syncMoveOdom_le _ _ _ _ _) hs
        rw [extendLatticeDir_apply_of_mem _ hz2 hml])
    have hmo : syncMoveOdom d η₀ (stackOfDir (extendLatticeDir (φ p.1)) sleep) t 0 =
        syncMoveOdom d η₀ (stackOfDir p.1 sleep) t 0 := by
      have hss : (stackOfDir (extendLatticeDir (φ p.1)) sleep).sleep 0 =
          (stackOfDir p.1 sleep).sleep 0 := funext fun k ↦ by simp
      rw [syncMoveOdom_def, syncMoveOdom_def, hss, (hsync t le_rfl 0 (zero_mem_latticeBox d t)).1]
    simp only [dirEscapeInd, hmo, (htr t le_rfl).1]
  let S : Set ((((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) × (ℕ → ℝ)) :=
    ⋃ df : (↥(latticeBox d (2 * t)) × Fin t) → Fin d × Bool,
      ((fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool) ↦ φ p.1) ⁻¹' {df}) ×ˢ
      ({U : ℕ → ℝ | syncMoveOdom d η₀ (stackOfDir (extendLatticeDir df) sleep) t 0 ≤ L} ∩
        ((fun U ↦ siteInfNorm (trackedPos d η₀ sleep U (extendLatticeDir df) t)) ⁻¹'
          {m : ℕ | R < m}))
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun df ↦
    ((hφ.comp measurable_fst) (measurableSet_singleton df)).prod
      ((MeasurableSet.const _).inter
        (((Measurable.of_discrete (f := siteInfNorm (d := d))).comp
          (measurable_trackedPos_U η₀ sleep (extendLatticeDir df) t)) MeasurableSet.of_discrete))
  have hfun : dirEscapeInd η₀ sleep L R t = S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ⟨p, U⟩; rw [hG_ext p U]
    by_cases hc :
        syncMoveOdom d η₀ (stackOfDir (extendLatticeDir (φ p.1)) sleep) t 0 ≤ L ∧
          R < siteInfNorm (trackedPos d η₀ sleep U (extendLatticeDir (φ p.1)) t)
    · have hmem : (p, U) ∈ S :=
        Set.mem_iUnion.mpr ⟨φ p.1, Set.mem_prod.mpr ⟨rfl, ⟨hc.1, hc.2⟩⟩⟩
      rw [Set.indicator_of_mem hmem]; exact ite_eq_left hc
    · have hnot : (p, U) ∉ S := fun hmem ↦ by
        rcases Set.mem_iUnion.mp hmem with ⟨df, h1, h2⟩
        have heq : φ p.1 = df := h1; exact hc (heq ▸ h2)
      rw [Set.indicator_of_notMem hnot]; exact ite_eq_right hc
  rw [hfun]; exact measurable_const.indicator hS_meas

private lemma integral_dirEscapeInd_le_dummyDirMeasure {d : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (L R t : ℕ) (U : ℕ → ℝ) :
    ∫ p, dirEscapeInd η₀ sleep L R t (p, U) ∂((dirStackMeasure d).prod (dummyDirMeasure d)) ≤
      (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
  let φ : ((Fin d → ℤ) → ℕ → Fin d × Bool) →
      (↥(latticeBox d (2 * t)) × Fin t) → Fin d × Bool := fun dir q ↦ dir q.1.val q.2.val
  have hφ : Measurable φ := Measurable.of_eval fun q ↦
    (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)
  let A : Set (Fin R → Fin d × Bool) :=
    {v | dirWalkZeroVisits d (fun j ↦ if hj : j < R then v ⟨j, hj⟩ else (0, true)) R ≤ L}
  let Ep : Set (((Fin d → ℤ) → ℕ → Fin d × Bool) × (ℕ → Fin d × Bool)) :=
    {p | (fun j : Fin R ↦ paddedDir d η₀ sleep U t p j.val) ∈ A}
  have hEp_meas : MeasurableSet Ep := by
    change MeasurableSet ((fun p (j : Fin R) ↦ paddedDir d η₀ sleep U t p j.val) ⁻¹' A)
    rw [paddedDir_factor_fin η₀ sleep U t R]
    exact (Measurable.of_discrete.comp
      (hφ.prodMap (Measurable.of_eval fun j : Fin R ↦ measurable_pi_apply j.val)))
      MeasurableSet.of_discrete
  have hpt_U : ∀ p, dirEscapeInd η₀ sleep L R t (p, U) ≤ Ep.indicator (fun _ ↦ (1 : ℝ)) p :=
    fun p ↦ by
      dsimp only [dirEscapeInd]; split_ifs with hc
      · have hv := (dirWalkZeroVisits_le_syncMoveOdom_of_escape η₀ sleep U p hc.2).trans hc.1
        have hmem : p ∈ Ep := by
          change dirWalkZeroVisits d _ R ≤ L
          rwa [dirWalkZeroVisits_congr
            (w₂ := paddedDir d η₀ sleep U t p) fun j hj ↦ by simp [hj]]
        rw [Set.indicator_of_mem hmem]
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p
  have hG_U_int : Integrable (fun p ↦ dirEscapeInd η₀ sleep L R t (p, U))
      ((dirStackMeasure d).prod (dummyDirMeasure d)) :=
    Integrable.of_bound ((measurable_dirEscapeInd η₀ sleep L R t).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by dsimp only [dirEscapeInd]; split_ifs <;> norm_num)
  have hEq_w : {w : ℕ → Fin d × Bool | (fun j : Fin R ↦ w j.val) ∈ A} =
      {w : ℕ → Fin d × Bool | dirWalkZeroVisits d w R ≤ L} := by
    ext w; simp only [Set.mem_ofPred_eq, A]
    rw [dirWalkZeroVisits_congr (w₂ := w) fun j hj ↦ by simp [hj]]
  calc ∫ p, dirEscapeInd η₀ sleep L R t (p, U) ∂((dirStackMeasure d).prod (dummyDirMeasure d))
      ≤ ∫ p, Ep.indicator (fun _ ↦ (1 : ℝ)) p ∂((dirStackMeasure d).prod (dummyDirMeasure d)) :=
        integral_mono hG_U_int ((integrable_const (1 : ℝ)).indicator hEp_meas) hpt_U
    _ = ((dirStackMeasure d).prod (dummyDirMeasure d)).real Ep := by
        rw [integral_indicator_const (1 : ℝ) hEp_meas, smul_eq_mul, mul_one]
    _ = (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
        rw [measureReal_def, measure_paddedDir_preimage_eq_dummyDirMeasure η₀ sleep U t R A,
          hEq_w, measureReal_def]

private lemma integral_dir_outside_bound {d : ℕ} [NeZero d] (η₀ : (Fin d → ℤ) → ℕ)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (L R t : ℕ) :
    ∫ dir, (∑ y ∈ latticeBox d t \ latticeBox d R,
        fracMass d η₀ (stackOfDir dir sleep) t 0 y) ∂dirStackMeasure d ≤
      (η₀ 0 : ℝ) * (dirStackMeasure d).real
        {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0} +
      (η₀ 0 : ℝ) * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
  let μ_dir := dirStackMeasure d
  let μ_dum := dummyDirMeasure d
  let μ_U := uniformSeqMeasure
  let F : ((Fin d → ℤ) → ℕ → Fin d × Bool) → ℝ := fun dir ↦
    ∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η₀ (stackOfDir dir sleep) t 0 y
  let G := dirEscapeInd η₀ sleep L R t
  have hG_int : Integrable G ((μ_dir.prod μ_dum).prod μ_U) :=
    Integrable.of_bound (measurable_dirEscapeInd η₀ sleep L R t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by dsimp only [G, dirEscapeInd]; split_ifs <;> norm_num)
  let E_odom : Set ((Fin d → ℤ) → ℕ → Fin d × Bool) :=
    {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0}
  have hE_odom_meas : MeasurableSet E_odom :=
    ((measurable_syncMoveOdom η₀ t 0).comp
      ((measurable_stackOfDir d).comp (measurable_id.prodMk measurable_const)))
      (MeasurableSet.of_discrete : MeasurableSet {m | L < m})
  have hF_le : ∀ dir, 0 ≤ F dir ∧ F dir ≤ (η₀ 0 : ℝ) := fun dir ↦ by
    rw [show F dir = (η₀ 0 : ℝ) *
        μ_U.real {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} from
      sum_fracMass_outside_eq_mul_measureReal η₀ dir sleep R t]
    have hle1 : μ_U.real {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} ≤ 1 := by
      simpa only [probReal_univ] using
        measureReal_mono (μ := μ_U) (Set.subset_univ _) (measure_ne_top _ _)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg,
      (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)).trans (mul_one _).le⟩
  have hF_int : Integrable F μ_dir :=
    Integrable.of_bound ((Finset.measurable_sum _ fun y _ ↦ measurable_fracMass η₀ t 0 y).comp
      ((measurable_stackOfDir d).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (η₀ 0 : ℝ) (Filter.Eventually.of_forall fun dir ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_le dir).1]; exact (hF_le dir).2)
  have hpt : ∀ dir, F dir ≤ (η₀ 0 : ℝ) * E_odom.indicator (fun _ ↦ (1 : ℝ)) dir +
      (η₀ 0 : ℝ) * ∫ γ, (∫ U, G ((dir, γ), U) ∂μ_U) ∂μ_dum := fun dir ↦ by
    by_cases hL : L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0
    · have h2 : 0 ≤ (η₀ 0 : ℝ) * ∫ γ, (∫ U, G ((dir, γ), U) ∂μ_U) ∂μ_dum :=
        mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by
          dsimp only [G, dirEscapeInd]; split_ifs <;> norm_num)
      rw [Set.indicator_of_mem hL, mul_one]; linarith [(hF_le dir).2]
    · have hL_le : syncMoveOdom d η₀ (stackOfDir dir sleep) t 0 ≤ L := not_lt.mp hL
      rw [Set.indicator_of_notMem hL, mul_zero, zero_add,
        show F dir = (η₀ 0 : ℝ) *
            μ_U.real {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} from
          sum_fracMass_outside_eq_mul_measureReal η₀ dir sleep R t]
      have hinner : ∀ γ, ∫ U, G ((dir, γ), U) ∂μ_U =
          μ_U.real {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)} := fun γ ↦ by
        let E_esc : Set (ℕ → ℝ) := {U | R < siteInfNorm (trackedPos d η₀ sleep U dir t)}
        have hset_m : MeasurableSet E_esc :=
          ((Measurable.of_discrete (f := siteInfNorm (d := d))).comp
            (measurable_trackedPos_U η₀ sleep dir t))
            (MeasurableSet.of_discrete : MeasurableSet {m | R < m})
        have hfun : (fun U ↦ G ((dir, γ), U)) = E_esc.indicator (fun _ ↦ (1 : ℝ)) := by
          funext U; dsimp only [G, dirEscapeInd]
          by_cases hR : R < siteInfNorm (trackedPos d η₀ sleep U dir t)
          · rw [ite_eq_left ⟨hL_le, hR⟩, Set.indicator_of_mem hR]
          · rw [ite_eq_right fun h ↦ hR h.2, Set.indicator_of_notMem hR]
        rw [hfun, integral_indicator_const (1 : ℝ) hset_m, smul_eq_mul, mul_one]
      simp_rw [hinner]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hG_p_int : Integrable (fun p ↦ ∫ U, G (p, U) ∂μ_U) (μ_dir.prod μ_dum) :=
    hG_int.integral_prod_left
  have hG_dir_int :
      Integrable (fun dir ↦ ∫ γ, (∫ U, G ((dir, γ), U) ∂μ_U) ∂μ_dum) μ_dir :=
    hG_p_int.integral_prod_left
  have hterm1_int :
      Integrable (fun dir ↦ (η₀ 0 : ℝ) * E_odom.indicator (fun _ ↦ (1 : ℝ)) dir) μ_dir :=
    ((integrable_const (1 : ℝ)).indicator hE_odom_meas).const_mul (η₀ 0 : ℝ)
  have hG_fubini : ∫ dir, (∫ γ, (∫ U, G ((dir, γ), U) ∂μ_U) ∂μ_dum) ∂μ_dir =
      ∫ U, (∫ p, G (p, U) ∂(μ_dir.prod μ_dum)) ∂μ_U := by
    rw [← integral_prod _ hG_p_int, ← integral_prod G hG_int, integral_prod_symm G hG_int]
  have hG_int_bound : ∫ U, (∫ p, G (p, U) ∂(μ_dir.prod μ_dum)) ∂μ_U ≤
      μ_dum.real {w | dirWalkZeroVisits d w R ≤ L} := by
    calc ∫ U, (∫ p, G (p, U) ∂(μ_dir.prod μ_dum)) ∂μ_U
        ≤ ∫ _U, μ_dum.real {w | dirWalkZeroVisits d w R ≤ L} ∂μ_U :=
          integral_mono hG_int.integral_prod_right (integrable_const _)
            (integral_dirEscapeInd_le_dummyDirMeasure η₀ sleep L R t)
      _ = μ_dum.real {w | dirWalkZeroVisits d w R ≤ L} := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc ∫ dir, F dir ∂μ_dir
      ≤ ∫ dir, ((η₀ 0 : ℝ) * E_odom.indicator (fun _ ↦ (1 : ℝ)) dir +
          (η₀ 0 : ℝ) * ∫ γ, (∫ U, G ((dir, γ), U) ∂μ_U) ∂μ_dum) ∂μ_dir :=
        integral_mono hF_int (hterm1_int.add (hG_dir_int.const_mul _)) hpt
    _ = (η₀ 0 : ℝ) * μ_dir.real E_odom +
          (η₀ 0 : ℝ) * ∫ U, (∫ p, G (p, U) ∂(μ_dir.prod μ_dum)) ∂μ_U := by
        rw [integral_add hterm1_int (hG_dir_int.const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator_const (1 : ℝ) hE_odom_meas, smul_eq_mul, mul_one,
          hG_fubini]
    _ ≤ (η₀ 0 : ℝ) * μ_dir.real E_odom +
          (η₀ 0 : ℝ) * μ_dum.real {w | dirWalkZeroVisits d w R ≤ L} :=
        add_le_add_right (mul_le_mul_of_nonneg_left hG_int_bound (Nat.cast_nonneg _)) _

/-- Main escape-mass expectation bound for synchronous ARW in arbitrary dimension `d ≥ 1`:
the expected fractional mass originating at `0` that lies outside `latticeBox d R` at round `t`
is bounded above by `(η₀ 0 : ℝ)` times the sum of the odometer exceedance probability
`ℙ(L < syncMoveOdom ... t 0)` and the simple symmetric random walk low-visit probability
`ℙ(dirWalkZeroVisits d w R ≤ L)`. -/
theorem integral_sum_fracMass_outside_le {d : ℕ} [NeZero d] (lam : ℝ)
    (η₀ : (Fin d → ℤ) → ℕ) (L R t : ℕ) :
    ∫ ω, (∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η₀ ω t 0 y)
        ∂arwStackMeasure (latticeNeighbors d) lam ≤
      (η₀ 0 : ℝ) * (arwStackMeasure (latticeNeighbors d) lam).real
        {ω | L < syncMoveOdom d η₀ ω t 0} +
      (η₀ 0 : ℝ) * (dummyDirMeasure d).real {w | dirWalkZeroVisits d w R ≤ L} := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ_arw := arwStackMeasure (latticeNeighbors d) lam
  let μ_dir := dirStackMeasure d
  let μ_sl := sleepStackMeasure (Fin d → ℤ) lam
  let μ_dum := dummyDirMeasure d
  let F : ARWStack (Fin d → ℤ) → ℝ :=
    fun ω ↦ ∑ y ∈ latticeBox d t \ latticeBox d R, fracMass d η₀ ω t 0 y
  have hF_meas : Measurable F := Finset.measurable_sum _ fun y _ ↦ measurable_fracMass η₀ t 0 y
  have hF_int :
      Integrable (fun p : ((Fin d → ℤ) → ℕ → Fin d × Bool) × ((Fin d → ℤ) → ℕ → ℕ) ↦
        F (stackOfDir p.1 p.2)) (μ_dir.prod μ_sl) :=
    Integrable.of_bound
      (hF_meas.comp (measurable_stackOfDir d)).aestronglyMeasurable (η₀ 0 : ℝ)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [show F (stackOfDir p.1 p.2) = (η₀ 0 : ℝ) *
            uniformSeqMeasure.real {U | R < siteInfNorm (trackedPos d η₀ p.2 U p.1 t)} from
          sum_fracMass_outside_eq_mul_measureReal η₀ p.1 p.2 R t]
        have hle1 : uniformSeqMeasure.real
            {U | R < siteInfNorm (trackedPos d η₀ p.2 U p.1 t)} ≤ 1 := by
          simpa only [probReal_univ] using
            measureReal_mono (μ := uniformSeqMeasure) (Set.subset_univ _) (measure_ne_top _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
        exact (mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)).trans (mul_one _).le)
  let E_all : Set (((Fin d → ℤ) → ℕ → Fin d × Bool) × ((Fin d → ℤ) → ℕ → ℕ)) :=
    {p | L < syncMoveOdom d η₀ (stackOfDir p.1 p.2) t 0}
  have hE_all_meas : MeasurableSet E_all :=
    ((measurable_syncMoveOdom η₀ t 0).comp (measurable_stackOfDir d))
      (MeasurableSet.of_discrete : MeasurableSet {m | L < m})
  have hE_all_int : Integrable (E_all.indicator (fun _ ↦ (1 : ℝ))) (μ_dir.prod μ_sl) :=
    (integrable_const (1 : ℝ)).indicator hE_all_meas
  have hsec : ∀ sleep, μ_dir.real {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0} =
      ∫ dir, E_all.indicator (fun _ ↦ (1 : ℝ)) (dir, sleep) ∂μ_dir := fun sleep ↦ by
    let E_sec : Set ((Fin d → ℤ) → ℕ → Fin d × Bool) :=
      {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0}
    have hsec_m : MeasurableSet E_sec :=
      ((measurable_syncMoveOdom η₀ t 0).comp
        ((measurable_stackOfDir d).comp (measurable_id.prodMk measurable_const)))
        (MeasurableSet.of_discrete : MeasurableSet {m | L < m})
    have hfun : (fun dir ↦ E_all.indicator (fun _ ↦ (1 : ℝ)) (dir, sleep)) =
        E_sec.indicator (fun _ ↦ (1 : ℝ)) := by
      funext dir; by_cases h : L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0 <;>
        simp [E_all, E_sec, h]
    rw [hfun, integral_indicator_const (1 : ℝ) hsec_m, smul_eq_mul, mul_one]
  have hsl_odom : ∫ sleep, μ_dir.real {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0}
      ∂μ_sl = μ_arw.real {ω | L < syncMoveOdom d η₀ ω t 0} := by
    have hE_arw : MeasurableSet {ω : ARWStack (Fin d → ℤ) | L < syncMoveOdom d η₀ ω t 0} :=
      (measurable_syncMoveOdom η₀ t 0) (MeasurableSet.of_discrete : MeasurableSet {m | L < m})
    simp_rw [hsec]
    rw [← integral_prod_symm _ hE_all_int, integral_indicator_const (1 : ℝ) hE_all_meas,
      smul_eq_mul, mul_one, measureReal_def, measureReal_def,
      show μ_arw = (μ_dir.prod μ_sl).map (fun p ↦ stackOfDir p.1 p.2) from
        (map_stackOfDir_eq_arwStackMeasure d lam).symm,
      Measure.map_apply (measurable_stackOfDir d) hE_arw]
    rfl
  have hsl_rhs1_int : Integrable (fun sleep ↦
      (η₀ 0 : ℝ) * μ_dir.real {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0}) μ_sl :=
    (hE_all_int.integral_prod_right.const_mul (η₀ 0 : ℝ)).congr
      (Filter.Eventually.of_forall fun sleep ↦ by dsimp only; rw [hsec sleep])
  have hlhs :
      ∫ ω, F ω ∂μ_arw = ∫ sleep, (∫ dir, F (stackOfDir dir sleep) ∂μ_dir) ∂μ_sl := by
    rw [show μ_arw = (μ_dir.prod μ_sl).map (fun p ↦ stackOfDir p.1 p.2) from
        (map_stackOfDir_eq_arwStackMeasure d lam).symm,
      integral_map (measurable_stackOfDir d).aemeasurable hF_meas.aestronglyMeasurable,
      integral_prod_symm _ hF_int]
  change ∫ ω, F ω ∂μ_arw ≤
    (η₀ 0 : ℝ) * μ_arw.real {ω | L < syncMoveOdom d η₀ ω t 0} +
    (η₀ 0 : ℝ) * μ_dum.real {w | dirWalkZeroVisits d w R ≤ L}
  rw [hlhs]
  calc ∫ sleep, (∫ dir, F (stackOfDir dir sleep) ∂μ_dir) ∂μ_sl
      ≤ ∫ sleep, ((η₀ 0 : ℝ) * μ_dir.real
            {dir | L < syncMoveOdom d η₀ (stackOfDir dir sleep) t 0} +
          (η₀ 0 : ℝ) * μ_dum.real {w | dirWalkZeroVisits d w R ≤ L}) ∂μ_sl :=
        integral_mono hF_int.integral_prod_right (hsl_rhs1_int.add (integrable_const _))
          (fun sleep ↦ integral_dir_outside_bound η₀ sleep L R t)
    _ = (η₀ 0 : ℝ) * μ_arw.real {ω | L < syncMoveOdom d η₀ ω t 0} +
          (η₀ 0 : ℝ) * μ_dum.real {w | dirWalkZeroVisits d w R ≤ L} := by
        rw [integral_add hsl_rhs1_int (integrable_const _), integral_const_mul, hsl_odom,
          integral_const, probReal_univ, smul_eq_mul, one_mul]

end DisplacementWalk

end ProbabilityTheory
