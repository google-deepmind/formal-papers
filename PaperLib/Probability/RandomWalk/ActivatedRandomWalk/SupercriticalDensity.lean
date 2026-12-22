/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.FreezingWalkCoupling
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.TrackedWalk

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Supercritical Activity Above Density `1` for Activated Random Walk in Every Dimension

Unconditional proof under standard Lean axioms that Activated Random Walk on `ℤ^d` stays active
almost surely in every dimension `d ≥ 1` and for every sleep rate `lam : ℝ` whenever the
`ℤ^d`-ergodic initial law has particle density `ζ > 1`, yielding `arwCriticalDensity d lam ≤ 1`
and supercritical activity for every density `ζ > arwCriticalDensity d lam`.

## Main declarations

In `namespace PaperLib.ProbabilityTheory`:
- `integral_freezingUnsettled_sq_le_of_le`: uniform `L^2` upper bound `𝔼[s_t(0)^2] ≤ K + K^2`
  under `dirStackMeasure d` for any initial configuration bounded by `K`.
- `integral_freezingTotalCount_eq`: conservation of expected total particle count at the origin
  along the freezing dynamics under any shift-invariant bounded initial law.
- `staysActive_ae_of_gt_one_all_dim`: almost-sure activity in all dimensions `d ≥ 1` for every
  `ℤ^d`-ergodic initial law of density `ζ > 1`.
- `arwCriticalDensity_le_one_all_dim`: `arwCriticalDensity d lam ≤ 1` for all `d ≥ 1` and `lam`.
- `staysActive_ae_of_arwCriticalDensity_lt_all_dim`: almost-sure activity in all dimensions `d ≥ 1`
  for every `ℤ^d`-ergodic initial law of density `ζ > arwCriticalDensity d lam`.

## References

* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Uniform Second-Moment Bound under `dirStackMeasure d` -/

section SecondMoment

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

private lemma map_proj_dirStackMeasure (d R M : ℕ) [NeZero d] :
    (dirStackMeasure d).map
        (fun (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
          (q : ↥(latticeBox d R) × Fin M) ↦ dir q.1.val q.2.val) =
      uniformOn (Set.univ : Set ((↥(latticeBox d R) × Fin M) → Fin d × Bool)) := by
  have hind : iIndepFun (fun q : ↥(latticeBox d R) × Fin M ↦
      fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val)
      (dirStackMeasure d) := by
    have hall : iIndepFun (fun p : (Fin d → ℤ) × ℕ ↦
        fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir p.1 p.2) (dirStackMeasure d) := by
      rw [dirStackMeasure_def]
      exact iIndepFun_uncurry_infinitePi'
        (μ := fun (_ : Fin d → ℤ) (_ : ℕ) ↦ dirStepMeasure d)
        (X := fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
    have hinj : Function.Injective
        (fun q : ↥(latticeBox d R) × Fin M ↦ (q.1.val, q.2.val)) := by
      rintro ⟨⟨x₁, _⟩, ⟨k₁, _⟩⟩ ⟨⟨x₂, _⟩, ⟨k₂, _⟩⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Fin.ext h.2)
    exact hall.precomp hinj
  have hmarg (q : ↥(latticeBox d R) × Fin M) :
      (dirStackMeasure d).map (fun dir ↦ dir q.1.val q.2.val) = dirStepMeasure d := by
    change (dirStackMeasure d).map ((fun s : ℕ → Fin d × Bool ↦ s q.2.val) ∘
      (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val)) = _
    rw [← Measure.map_map (measurable_pi_apply q.2.val) (measurable_pi_apply q.1.val),
      dirStackMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmeas : ∀ q : ↥(latticeBox d R) × Fin M,
      AEMeasurable (fun dir : (Fin d → ℤ) → ℕ → Fin d × Bool ↦ dir q.1.val q.2.val)
        (dirStackMeasure d) := fun q ↦
    ((measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hind, ← pi_dirStepMeasure_eq_uniformOn]
  congr 1; funext q; exact hmarg q

private lemma integral_uniformOn_univ_eq_avg {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℝ) :
    ∫ x, f x ∂uniformOn (Set.univ : Set α) = (∑ x : α, f x) / (Fintype.card α : ℝ) := by
  have hunif : uniformOn (Set.univ : Set α) = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := by
    refine Measure.ext fun s _ ↦ ?_
    rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hunif, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_inv_mul]

/-- Uniform `L^2` upper bound for the unsettled particle count at the origin at any round `t`
under `dirStackMeasure d` for any initial configuration uniformly bounded by `K`. -/
theorem integral_freezingUnsettled_sq_le_of_le (d : ℕ) [NeZero d] (t K : ℕ)
    {η₀ : (Fin d → ℤ) → ℕ} (hηK : ∀ x, η₀ x ≤ K) :
    ∫ dir, (freezingUnsettled d η₀ dir t 0 : ℝ) ^ 2 ∂dirStackMeasure d ≤ (K : ℝ) + (K : ℝ) ^ 2 := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  let M : ℕ := max ((latticeBox d t).card * K * t) (t * (2 * d + 1) ^ t * K)
  let proj : ((Fin d → ℤ) → ℕ → Fin d × Bool) →
      ((↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool) := fun dir q ↦ dir q.1.val q.2.val
  have hproj_m : Measurable proj := Measurable.of_eval fun q ↦
    (measurable_pi_apply q.2.val).comp (measurable_pi_apply q.1.val)
  have hEq : ∀ dir : (Fin d → ℤ) → ℕ → Fin d × Bool,
      freezingUnsettled d η₀ dir t 0 =
        freezingUnsettled d η₀ (extendBoxDir d t M (proj dir)) t 0 := fun dir ↦
    (freezingState_eq_of_eq_on_box (R := 0) (T := t) (M := M) (fun _ _ ↦ rfl)
      (fun z hz k hk ↦ by
        have hz2 : z ∈ latticeBox d (2 * t) := latticeBox_mono (by omega) hz
        rw [extendBoxDir_apply_of_mem d t M (proj dir) hz2 hk])
      (fun z _ ↦ (freezingUsed_le_mul_pow d dir hηK t z).trans (le_max_right _ _))
      t le_rfl 0 (zero_mem_latticeBox d _)).2.2
  let f : ((↥(latticeBox d (2 * t)) × Fin M) → Fin d × Bool) → ℝ :=
    fun D ↦ (freezingUnsettled d η₀ (extendBoxDir d t M D) t 0 : ℝ) ^ 2
  have hIntEq : (∫ dir, (freezingUnsettled d η₀ dir t 0 : ℝ) ^ 2 ∂dirStackMeasure d) =
      ∫ dir, f (proj dir) ∂dirStackMeasure d :=
    integral_congr_ae (Filter.Eventually.of_forall fun dir ↦ by dsimp only [f]; rw [hEq dir])
  rw [hIntEq, ← integral_map hproj_m.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    map_proj_dirStackMeasure d (2 * t) M, integral_uniformOn_univ_eq_avg]
  exact avg_freezingUnsettled_sq_le d t K M hηK (le_max_left _ _)

end SecondMoment

/-! ### 2. Measurability, Integrability, and Mass Conservation for the Freezing Dynamics -/

section MassConservation

private abbrev FreezeSpace (d : ℕ) :=
  ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ → Fin d × Bool)

private def edgeFlowAt (d : ℕ) (y x : Fin d → ℤ) (u s : ℕ) (σ : ℕ → Fin d × Bool) : ℕ :=
  ((Finset.range s).filter fun j ↦ y + latticeSignedBasis d (σ (u + j)) = x).card

private lemma measurable_edgeFlowAt (d : ℕ) (y x : Fin d → ℤ) :
    Measurable (fun p : (ℕ × ℕ) × (ℕ → Fin d × Bool) ↦ edgeFlowAt d y x p.1.1 p.1.2 p.2) := by
  intro A _
  have hpre : (fun p : (ℕ × ℕ) × (ℕ → Fin d × Bool) ↦ edgeFlowAt d y x p.1.1 p.1.2 p.2) ⁻¹' A =
      ⋃ us : ℕ × ℕ,
        ({us} : Set (ℕ × ℕ)) ×ˢ {σ : ℕ → Fin d × Bool | edgeFlowAt d y x us.1 us.2 σ ∈ A} := by
    ext ⟨us, σ⟩; simp
  rw [hpre]
  refine MeasurableSet.iUnion fun ⟨u, s⟩ ↦ (measurableSet_singleton (u, s)).prod ?_
  have hm : Measurable (fun σ : ℕ → Fin d × Bool ↦ edgeFlowAt d y x u s σ) := by
    have hsum : (fun σ : ℕ → Fin d × Bool ↦ edgeFlowAt d y x u s σ) =
        fun σ ↦ ∑ j ∈ Finset.range s,
          if y + latticeSignedBasis d (σ (u + j)) = x then (1 : ℕ) else 0 :=
      funext fun σ ↦ by unfold edgeFlowAt; rw [Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact Measurable.ite
      (((Measurable.of_discrete (f := fun b : Fin d × Bool ↦ y + latticeSignedBasis d b)).comp
        (measurable_pi_apply (u + j))) (measurableSet_singleton x))
      measurable_const measurable_const
  exact hm MeasurableSet.of_discrete

private lemma measurable_freezingEdgeFlow_comp {d : ℕ}
    {u s : FreezeSpace d → (Fin d → ℤ) → ℕ} {y : Fin d → ℤ}
    (hu : Measurable fun q ↦ u q y) (hs : Measurable fun q ↦ s q y) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingEdgeFlow d q.2 (u q) (s q) y x) := by
  have hEq : (fun q : FreezeSpace d ↦ freezingEdgeFlow d q.2 (u q) (s q) y x) =
      (fun p : (ℕ × ℕ) × (ℕ → Fin d × Bool) ↦ edgeFlowAt d y x p.1.1 p.1.2 p.2) ∘
        fun q ↦ ((u q y, s q y), q.2 y) :=
    funext fun q ↦ freezingEdgeFlow_def d q.2 (u q) (s q) y x
  rw [hEq]
  exact (measurable_edgeFlowAt d y x).comp
    ((hu.prodMk hs).prodMk ((measurable_pi_apply y).comp measurable_snd))

private lemma measurable_freezingInCount_comp {d : ℕ}
    {u s : FreezeSpace d → (Fin d → ℤ) → ℕ}
    (hu : ∀ y, Measurable fun q ↦ u q y) (hs : ∀ y, Measurable fun q ↦ s q y) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingInCount d q.2 (u q) (s q) x) := by
  have hEq : (fun q : FreezeSpace d ↦ freezingInCount d q.2 (u q) (s q) x) =
      fun q ↦ ∑ y ∈ latticeNeighbors d x, freezingEdgeFlow d q.2 (u q) (s q) y x :=
    funext fun q ↦ freezingInCount_def d q.2 (u q) (s q) x
  rw [hEq]
  exact Finset.measurable_sum _ fun y _ ↦ measurable_freezingEdgeFlow_comp (hu y) (hs y) x

private lemma measurable_freezingState_all (d t : ℕ) :
    (∀ x, Measurable (fun q : FreezeSpace d ↦ freezingUsed d q.1 q.2 t x)) ∧
    (∀ x, Measurable (fun q : FreezeSpace d ↦ freezingFrozen d q.1 q.2 t x)) ∧
    (∀ x, Measurable (fun q : FreezeSpace d ↦ freezingUnsettled d q.1 q.2 t x)) := by
  induction t with
  | zero =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp_rw [freezingUsed_zero]; exact measurable_const
    · simp_rw [freezingFrozen_zero]
      exact (Measurable.of_discrete (f := fun n : ℕ ↦ decide (0 < n))).comp
        ((measurable_pi_apply x).comp measurable_fst)
    · simp_rw [freezingUnsettled_zero]
      exact (Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp
        ((measurable_pi_apply x).comp measurable_fst)
  | succ t ih =>
    rcases ih with ⟨ihu, ihf, ihs⟩
    have hin : ∀ x, Measurable (fun q : FreezeSpace d ↦
        freezingInCount d q.2 (freezingUsed d q.1 q.2 t) (freezingUnsettled d q.1 q.2 t) x) :=
      fun x ↦ measurable_freezingInCount_comp ihu ihs x
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp_rw [freezingUsed_succ]; exact (ihu x).add (ihs x)
    · simp_rw [freezingFrozen_succ]
      exact (Measurable.of_discrete (f := fun p : Bool × ℕ ↦ p.1 || decide (0 < p.2))).comp
        ((ihf x).prodMk (hin x))
    · simp_rw [freezingUnsettled_succ]
      exact Measurable.ite ((ihf x) (measurableSet_singleton true)) (hin x)
        ((Measurable.of_discrete (f := fun n : ℕ ↦ n - 1)).comp (hin x))

private lemma measurable_freezingUsed (d t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingUsed d q.1 q.2 t x) :=
  (measurable_freezingState_all d t).1 x

private lemma measurable_freezingFrozen (d t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingFrozen d q.1 q.2 t x) :=
  (measurable_freezingState_all d t).2.1 x

private lemma measurable_freezingUnsettled (d t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingUnsettled d q.1 q.2 t x) :=
  (measurable_freezingState_all d t).2.2 x

private lemma measurable_freezingTotalCount (d t : ℕ) (x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦ freezingTotalCount d q.1 q.2 t x) := by
  simp_rw [freezingTotalCount_def]
  exact (Measurable.ite ((measurable_freezingFrozen d t x) (measurableSet_singleton true))
    measurable_const measurable_const).add (measurable_freezingUnsettled d t x)

private lemma measurable_freezingEdgeFlow_at (d t : ℕ) (y x : Fin d → ℤ) :
    Measurable (fun q : FreezeSpace d ↦
      freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t) (freezingUnsettled d q.1 q.2 t) y x) :=
  measurable_freezingEdgeFlow_comp (measurable_freezingUsed d t y)
    (measurable_freezingUnsettled d t y) x

private lemma integrable_natCast_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℕ} (hf : Measurable f) {C : ℕ} (hbd : ∀ᵐ ω ∂P, f ω ≤ C) :
    Integrable (fun ω ↦ (f ω : ℝ)) P :=
  (integrable_const (C : ℝ)).mono'
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp hf).aestronglyMeasurable
    (hbd.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω)

private lemma neg_mem_latticeNeighbors_zero {d : ℕ} {y : Fin d → ℤ}
    (hy : y ∈ latticeNeighbors d 0) : -y ∈ latticeNeighbors d 0 := by
  have h1 : (0 : Fin d → ℤ) ∈ latticeNeighbors d y := latticeNeighbors_symm.mp hy
  have h2 : (0 : Fin d → ℤ) + (-y) ∈ latticeNeighbors d (y + (-y)) := by
    rw [latticeNeighbors_add]
    exact Finset.mem_image_of_mem (· + (-y)) h1
  simpa using h2

/-- Conservation of expected total particle count at the origin along the deterministic freezing
dynamics under any shift-invariant uniformly bounded initial law `ν`. -/
theorem integral_freezingTotalCount_eq (d : ℕ) [NeZero d]
    {ν : Measure ((Fin d → ℤ) → ℕ)} [IsProbabilityMeasure ν]
    (hshift : IsLatticeShiftInvariant d ν) {K : ℕ} (hK : ∀ᵐ η ∂ν, ∀ x, η x ≤ K) (t : ℕ) :
    ∫ q, (freezingTotalCount d q.1 q.2 t 0 : ℝ) ∂ν.prod (dirStackMeasure d) =
      ∫ η, (η 0 : ℝ) ∂ν := by
  let P : Measure (FreezeSpace d) := ν.prod (dirStackMeasure d)
  have hK_prod : ∀ᵐ q ∂P, ∀ x, q.1 x ≤ K :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hK
  have hint_tot (s : ℕ) (x : Fin d → ℤ) :
      Integrable (fun q : FreezeSpace d ↦ (freezingTotalCount d q.1 q.2 s x : ℝ)) P :=
    integrable_natCast_of_ae_le (measurable_freezingTotalCount d s x)
      (hK_prod.mono fun q hq ↦ freezingTotalCount_le_pow_mul d q.2 hq s x)
  have hint_uns (s : ℕ) (x : Fin d → ℤ) :
      Integrable (fun q : FreezeSpace d ↦ (freezingUnsettled d q.1 q.2 s x : ℝ)) P :=
    integrable_natCast_of_ae_le (measurable_freezingUnsettled d s x)
      (hK_prod.mono fun q hq ↦ freezingUnsettled_le_pow_mul d q.2 hq s x)
  have hint_flow (s : ℕ) (y x : Fin d → ℤ) :
      Integrable (fun q : FreezeSpace d ↦
        (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 s)
          (freezingUnsettled d q.1 q.2 s) y x : ℝ)) P :=
    integrable_natCast_of_ae_le (measurable_freezingEdgeFlow_at d s y x)
      (hK_prod.mono fun q hq ↦ le_trans
        (by rw [freezingEdgeFlow_def]
            exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
        (freezingUnsettled_le_pow_mul d q.2 hq s y))
  have hdir_shift : IsLatticeShiftInvariant d (dirStackMeasure d) := by
    rw [dirStackMeasure_def]
    exact measurePreserving_latticeShift_infinitePi
      (Measure.infinitePi fun _ : ℕ ↦ dirStepMeasure d)
  have hmp (h : Fin d → ℤ) : MeasurePreserving (prodLatticeShiftMeasurableEquiv h) P P :=
    measurePreserving_prodLatticeShift hshift hdir_shift h
  induction t with
  | zero =>
    have h0 : ∫ q, (freezingTotalCount d q.1 q.2 0 0 : ℝ) ∂P =
        ∫ q : FreezeSpace d, (q.1 0 : ℝ) ∂P := by
      simp_rw [freezingTotalCount_zero]
    rw [h0, integral_prod _ (by simpa [freezingTotalCount_zero] using hint_tot 0 0)]
    simp
  | succ t ih =>
    have hbal : (∫ q, (freezingTotalCount d q.1 q.2 (t + 1) 0 : ℝ) ∂P) +
        (∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P) =
        (∫ q, (freezingTotalCount d q.1 q.2 t 0 : ℝ) ∂P) +
          (∫ q, (freezingInCount d q.2 (freezingUsed d q.1 q.2 t)
            (freezingUnsettled d q.1 q.2 t) 0 : ℝ) ∂P) := by
      have hint_in : Integrable (fun q : FreezeSpace d ↦
          (freezingInCount d q.2 (freezingUsed d q.1 q.2 t)
            (freezingUnsettled d q.1 q.2 t) 0 : ℝ)) P := by
        simp_rw [freezingInCount_def, Nat.cast_sum]
        exact integrable_finsetSum _ fun y _ ↦ hint_flow t y 0
      rw [← integral_add (hint_tot (t + 1) 0) (hint_uns t 0),
        ← integral_add (hint_tot t 0) hint_in]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only
      exact_mod_cast freezingTotalCount_succ_add_unsettled d q.1 q.2 t 0
    have hflow_shift (y : Fin d → ℤ) :
        ∫ q, (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t)
          (freezingUnsettled d q.1 q.2 t) y 0 : ℝ) ∂P =
        ∫ q, (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t)
          (freezingUnsettled d q.1 q.2 t) 0 (-y) : ℝ) ∂P := by
      rw [← (hmp y).integral_comp' (g := fun q : FreezeSpace d ↦
        (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t)
          (freezingUnsettled d q.1 q.2 t) 0 (-y) : ℝ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨η, dir⟩ ↦ ?_)
      simp only [prodLatticeShiftMeasurableEquiv_apply, prodLatticeShift_apply, Nat.cast_inj]
      have hu : freezingUsed d (latticeShift y η) (latticeShift y dir) t =
          latticeShift y (freezingUsed d η dir t) :=
        funext fun z ↦ freezingUsed_shift d y η dir t z
      have hs : freezingUnsettled d (latticeShift y η) (latticeShift y dir) t =
          latticeShift y (freezingUnsettled d η dir t) :=
        funext fun z ↦ freezingUnsettled_shift d y η dir t z
      rw [hu, hs]
      have hsh := freezingEdgeFlow_shift d y dir (freezingUsed d η dir t)
        (freezingUnsettled d η dir t) 0 (-y)
      simpa [latticeShift_def] using hsh.symm
    have hin_eq : ∫ q, (freezingInCount d q.2 (freezingUsed d q.1 q.2 t)
          (freezingUnsettled d q.1 q.2 t) 0 : ℝ) ∂P =
        ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P := by
      simp_rw [freezingInCount_def, Nat.cast_sum]
      rw [integral_finsetSum _ fun y _ ↦ hint_flow t y 0]
      simp_rw [hflow_shift]
      have hsum_neg : ∑ y ∈ latticeNeighbors d 0,
          ∫ q, (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t)
            (freezingUnsettled d q.1 q.2 t) 0 (-y) : ℝ) ∂P =
          ∑ x ∈ latticeNeighbors d 0,
            ∫ q, (freezingEdgeFlow d q.2 (freezingUsed d q.1 q.2 t)
              (freezingUnsettled d q.1 q.2 t) 0 x : ℝ) ∂P :=
        Finset.sum_equiv (Equiv.neg (Fin d → ℤ))
          (fun y ↦ ⟨neg_mem_latticeNeighbors_zero, fun h ↦ by
            simpa using neg_mem_latticeNeighbors_zero h⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_neg, ← integral_finsetSum _ fun x _ ↦ hint_flow t 0 x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only
      exact_mod_cast sum_freezingEdgeFlow_eq_unsettled d q.2
        (freezingUsed d q.1 q.2 t) (freezingUnsettled d q.1 q.2 t) 0
    linarith

end MassConservation

/-! ### 3. Supercritical Activity Above Density `1` in Every Dimension -/

section SupercriticalActivity

private lemma le_min_add_sq_div {u M : ℝ} (hu : 0 ≤ u) (hM : 0 < M) :
    u ≤ min u M + u ^ 2 / M := by
  by_cases h : u ≤ M
  · rw [min_eq_left h]
    have : 0 ≤ u ^ 2 / M := div_nonneg (sq_nonneg u) hM.le
    linarith
  · push Not at h
    rw [min_eq_right h.le]
    have h1 : u ≤ u ^ 2 / M := by
      rw [le_div_iff₀ hM]; nlinarith
    linarith

/-- Almost-sure supercritical activity in every dimension `d ≥ 1` and for every sleep rate `lam`:
every `ℤ^d`-ergodic initial law of density `ζ > 1` stays active almost surely. -/
theorem staysActive_ae_of_gt_one_all_dim (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : 1 < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  have _ := hν.1.isProbabilityMeasure
  have hadj := latticeNeighbors_nonempty d
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  by_contra hna
  have hfix : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2 :=
    (staysActive_ae_or_fixatesLocally_ae hν.1 lam).resolve_left hna
  -- Step 1: Truncate the initial configuration at level `K` preserving density `> 1`.
  have htend_trunc : Tendsto (fun K : ℕ ↦ ∫ η, ((min (η 0) K : ℕ) : ℝ) ∂ν) atTop (𝓝 ζ) := by
    rw [← hν.2.2]
    refine tendsto_integral_of_dominated_convergence (fun η ↦ (η 0 : ℝ))
      (fun K ↦ ((Measurable.of_discrete (f := fun n : ℕ ↦ ((min n K : ℕ) : ℝ))).comp
        (measurable_pi_apply 0)).aestronglyMeasurable)
      hν.2.1
      (fun K ↦ Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.min_le_left (η 0) K)
      (Filter.Eventually.of_forall fun η ↦ tendsto_const_nhds.congr' <|
        Filter.eventually_atTop.mpr ⟨η 0, fun K hK ↦ by
          dsimp only; rw [Nat.min_eq_left hK]⟩)
  obtain ⟨K, hK_gt⟩ := (htend_trunc.eventually (Ioi_mem_nhds hζ)).exists
  let trunc : ((Fin d → ℤ) → ℕ) → ((Fin d → ℤ) → ℕ) := fun η x ↦ min (η x) K
  have htrunc_m : Measurable trunc := Measurable.of_eval fun x ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ min n K)).comp (measurable_pi_apply x)
  let ν' : Measure ((Fin d → ℤ) → ℕ) := ν.map trunc
  have _ : IsProbabilityMeasure ν' :=
    ⟨by rw [Measure.map_apply htrunc_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hshift' : IsLatticeShiftInvariant d ν' := fun h ↦ by
    refine ⟨measurable_latticeShift h, ?_⟩
    rw [Measure.map_map (measurable_latticeShift h) htrunc_m]
    have hcomm : latticeShift h ∘ trunc = trunc ∘ latticeShift h := rfl
    rw [hcomm, ← Measure.map_map htrunc_m (measurable_latticeShift h),
      (hν.1.isLatticeShiftInvariant h).map_eq]
  have hK' : ∀ᵐ η ∂ν', ∀ x, η x ≤ K := by
    have hset : MeasurableSet {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ K} := by
      rw [show {η : (Fin d → ℤ) → ℕ | ∀ x, η x ≤ K} =
          ⋂ x : Fin d → ℤ, (fun η ↦ η x) ⁻¹' Set.Iic K by ext η; simp]
      exact MeasurableSet.iInter fun x ↦ measurable_pi_apply x MeasurableSet.of_discrete
    exact (ae_map_iff htrunc_m.aemeasurable hset).mpr
      (Filter.Eventually.of_forall fun η x ↦ Nat.min_le_right (η x) K)
  let ζ' : ℝ := ∫ η, (η 0 : ℝ) ∂ν'
  have hζ' : 1 < ζ' := by
    have hEq : ζ' = ∫ η, ((min (η 0) K : ℕ) : ℝ) ∂ν := by
      dsimp only [ζ', ν']
      exact integral_map htrunc_m.aemeasurable
        (f := fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ))
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
          (measurable_pi_apply 0)).aestronglyMeasurable
    exact hEq ▸ hK_gt
  -- Step 2: Push local fixation to `ν'` and extract a.e. vanishing of `freezingUnsettled`.
  have hfix' : ∀ᵐ q ∂ν'.prod (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocally d q.1 q.2 := by
    have hmap : ν'.prod (arwStackMeasure (latticeNeighbors d) lam) =
        (ν.prod (arwStackMeasure (latticeNeighbors d) lam)).map (Prod.map trunc id) := by
      rw [← Measure.map_prod_map ν (arwStackMeasure (latticeNeighbors d) lam)
        htrunc_m measurable_id, Measure.map_id]
    rw [hmap]
    exact (ae_map_iff (htrunc_m.prodMap measurable_id).aemeasurable
      (measurableSet_fixatesLocally d)).mpr
      (hfix.mono fun q hq ↦ hq.anti fun x ↦ Nat.min_le_left (q.1 x) K)
  let P' : Measure (FreezeSpace d) := ν'.prod (dirStackMeasure d)
  have hfix_dir : ∀ᵐ q ∂ν'.prod ((dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam)),
      FixatesLocally d q.1 (stackOfDir q.2.1 q.2.2) := by
    have hmap : ν'.prod (arwStackMeasure (latticeNeighbors d) lam) =
        (ν'.prod ((dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam))).map
          (Prod.map id (fun p ↦ stackOfDir p.1 p.2)) := by
      rw [← Measure.map_prod_map ν' ((dirStackMeasure d).prod (sleepStackMeasure (Fin d → ℤ) lam))
        measurable_id (measurable_stackOfDir d), Measure.map_id,
        map_stackOfDir_eq_arwStackMeasure d lam]
    rw [hmap] at hfix'
    exact (ae_map_iff (measurable_id.prodMap (measurable_stackOfDir d)).aemeasurable
      (measurableSet_fixatesLocally d)).mp hfix'
  have hU_zero : ∀ᵐ q ∂P', ∀ᶠ t : ℕ in atTop, freezingUnsettled d q.1 q.2 t 0 = 0 := by
    have hset : MeasurableSet
        {q : FreezeSpace d | ∀ᶠ t : ℕ in atTop, freezingUnsettled d q.1 q.2 t 0 = 0} := by
      rw [show {q : FreezeSpace d | ∀ᶠ t : ℕ in atTop, freezingUnsettled d q.1 q.2 t 0 = 0} =
          ⋃ T : ℕ, ⋂ t : ℕ, ⋂ (_ : T ≤ t),
            (fun q : FreezeSpace d ↦ freezingUnsettled d q.1 q.2 t 0) ⁻¹' {0} by
        ext q; simp [Filter.eventually_atTop]]
      exact MeasurableSet.iUnion fun T ↦ MeasurableSet.iInter fun t ↦
        MeasurableSet.iInter fun _ ↦ measurable_freezingUnsettled d t 0 (measurableSet_singleton 0)
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hfix_dir] with η hη
    filter_upwards [Measure.ae_ae_of_ae_prod hη] with dir hdir
    obtain ⟨sleep, hsleep⟩ := hdir.exists
    exact eventually_freezingUnsettled_eq_zero_of_fixatesLocally hsleep 0
  -- Step 3: Uniform `L^2` bound under `P'` and truncation contradiction.
  have hK'_prod : ∀ᵐ q ∂P', ∀ x, q.1 x ≤ K :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hK'
  have hint_uns (t : ℕ) :
      Integrable (fun q : FreezeSpace d ↦ (freezingUnsettled d q.1 q.2 t 0 : ℝ)) P' :=
    integrable_natCast_of_ae_le (measurable_freezingUnsettled d t 0)
      (hK'_prod.mono fun q hq ↦ freezingUnsettled_le_pow_mul d q.2 hq t 0)
  have hint_sq (t : ℕ) :
      Integrable (fun q : FreezeSpace d ↦ (freezingUnsettled d q.1 q.2 t 0 : ℝ) ^ 2) P' := by
    refine (integrable_const (((2 * d + 1) ^ t * K : ℝ) ^ 2)).mono'
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).comp
        (measurable_freezingUnsettled d t 0))).aestronglyMeasurable ?_
    filter_upwards [hK'_prod] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    exact_mod_cast freezingUnsettled_le_pow_mul d q.2 hq t 0
  have hL2 (t : ℕ) :
      ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ^ 2 ∂P' ≤ (K : ℝ) + (K : ℝ) ^ 2 := by
    rw [integral_prod _ (hint_sq t)]
    calc ∫ η, (∫ dir, (freezingUnsettled d η dir t 0 : ℝ) ^ 2 ∂dirStackMeasure d) ∂ν'
        ≤ ∫ _η, ((K : ℝ) + (K : ℝ) ^ 2) ∂ν' := by
          refine integral_mono_ae ((hint_sq t).integral_prod_left) (integrable_const _) ?_
          filter_upwards [hK'] with η hη
          exact integral_freezingUnsettled_sq_le_of_le d t K hη
      _ = (K : ℝ) + (K : ℝ) ^ 2 := by simp
  let M : ℝ := 2 * ((K : ℝ) + (K : ℝ) ^ 2 + 1) / (ζ' - 1)
  have hM_pos : 0 < M := by
    have hnum : 0 < 2 * ((K : ℝ) + (K : ℝ) ^ 2 + 1) := by positivity
    exact div_pos hnum (sub_pos.mpr hζ')
  have htail : ((K : ℝ) + (K : ℝ) ^ 2) / M < (ζ' - 1) / 2 := by
    have hK_nn : 0 ≤ (K : ℝ) + (K : ℝ) ^ 2 := by positivity
    have hden : 0 < (K : ℝ) + (K : ℝ) ^ 2 + 1 := by linarith
    have hM_eq : ((K : ℝ) + (K : ℝ) ^ 2) / M =
        ((K : ℝ) + (K : ℝ) ^ 2) / ((K : ℝ) + (K : ℝ) ^ 2 + 1) * ((ζ' - 1) / 2) := by
      dsimp only [M]; field_simp
    rw [hM_eq]
    have hfrac : ((K : ℝ) + (K : ℝ) ^ 2) / ((K : ℝ) + (K : ℝ) ^ 2 + 1) < 1 := by
      rw [div_lt_one hden]; linarith
    nlinarith
  have htend_min :
      Tendsto (fun t : ℕ ↦ ∫ q, min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M ∂P') atTop (𝓝 0) := by
    rw [← show ∫ _q, (0 : ℝ) ∂P' = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun t ↦ (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_freezingUnsettled d t 0)).min measurable_const).aestronglyMeasurable)
      (integrable_const M)
      (fun t ↦ Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) hM_pos.le)]
        exact min_le_right _ _) ?_
    filter_upwards [hU_zero] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq] with t ht
    simp [ht, hM_pos.le]
  obtain ⟨t, ht_lt⟩ :=
    (htend_min.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (ζ' - 1) / 2))).exists
  have hint_min : Integrable (fun q : FreezeSpace d ↦
      min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M) P' :=
    (integrable_const M).mono'
      (((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_freezingUnsettled d t 0)).min measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) hM_pos.le)]
        exact min_le_right _ _)
  have htot_eq : ζ' = ∫ q, (freezingTotalCount d q.1 q.2 t 0 : ℝ) ∂P' :=
    (integral_freezingTotalCount_eq d hshift' hK' t).symm
  have htot_le : ∫ q, (freezingTotalCount d q.1 q.2 t 0 : ℝ) ∂P' ≤
      1 + ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P' := by
    have hint_tot :
        Integrable (fun q : FreezeSpace d ↦ (freezingTotalCount d q.1 q.2 t 0 : ℝ)) P' :=
      integrable_natCast_of_ae_le (measurable_freezingTotalCount d t 0)
        (hK'_prod.mono fun q hq ↦ freezingTotalCount_le_pow_mul d q.2 hq t 0)
    calc ∫ q, (freezingTotalCount d q.1 q.2 t 0 : ℝ) ∂P'
        ≤ ∫ q, ((1 : ℝ) + (freezingUnsettled d q.1 q.2 t 0 : ℝ)) ∂P' :=
          integral_mono hint_tot ((integrable_const (1 : ℝ)).add (hint_uns t)) fun q ↦ by
            exact_mod_cast freezingTotalCount_le_one_add_unsettled d q.1 q.2 t 0
      _ = 1 + ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P' := by
          rw [integral_add (integrable_const (1 : ℝ)) (hint_uns t)]; simp
  have huns_le : ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P' ≤
      (∫ q, min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M ∂P') + ((K : ℝ) + (K : ℝ) ^ 2) / M := by
    calc ∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ∂P'
        ≤ ∫ q, (min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M +
            (freezingUnsettled d q.1 q.2 t 0 : ℝ) ^ 2 / M) ∂P' :=
          integral_mono (hint_uns t) (hint_min.add ((hint_sq t).div_const M)) fun q ↦
            le_min_add_sq_div (Nat.cast_nonneg _) hM_pos
      _ = (∫ q, min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M ∂P') +
            (∫ q, (freezingUnsettled d q.1 q.2 t 0 : ℝ) ^ 2 ∂P') / M := by
          rw [integral_add hint_min ((hint_sq t).div_const M), integral_div]
      _ ≤ (∫ q, min (freezingUnsettled d q.1 q.2 t 0 : ℝ) M ∂P') +
            ((K : ℝ) + (K : ℝ) ^ 2) / M := by
          gcongr; exact hL2 t
  linarith

/-- The ARW critical density satisfies `arwCriticalDensity d lam ≤ 1` in every dimension `d ≥ 1`
and for every sleep rate `lam : ℝ`. -/
theorem arwCriticalDensity_le_one_all_dim (d : ℕ) [NeZero d] (lam : ℝ) :
    arwCriticalDensity d lam ≤ 1 :=
  arwCriticalDensity_le_of_forall_staysActive d lam zero_le_one
    fun _ _ hν hζ ↦ staysActive_ae_of_gt_one_all_dim d lam hν hζ

/-- Supercritical activity above `arwCriticalDensity` in every dimension `d ≥ 1`: every
`ℤ^d`-ergodic initial law of density `ζ > arwCriticalDensity d lam` stays active almost surely. -/
theorem staysActive_ae_of_arwCriticalDensity_lt_all_dim (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 :=
  staysActive_ae_of_arwCriticalDensity_lt d lam
    ⟨1, zero_le_one, fun _ _ hν' hζ' ↦ staysActive_ae_of_gt_one_all_dim d lam hν' hζ'⟩ hν hζ

end SupercriticalActivity

end PaperLib.ProbabilityTheory
