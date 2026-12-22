/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.ActivatedRandomWalk.CapExcess

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Symmetric Poisson Comparison and Universal Subcritical Fixation for ARW in All Dimensions

Unconditional proof under standard Lean axioms that in every dimension `d ≥ 1` (`[NeZero d]`) and
for every sleep parameter `lam : ℝ`:
- if an ergodic initial configuration law `ν` of density `ζ` fixates locally almost surely under
  `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`, then for every intensity `r : ℝ≥0` with
  `(r : ℝ) < ζ`, `poissonLatticeLaw d r` also fixates locally almost surely (and contrapositively,
  almost-sure activity of `poissonLatticeLaw d r` transfers to every ergodic initial law of density
  `ζ > (r : ℝ)`);
- symmetrically, if `poissonLatticeLaw d r` fixates locally almost surely, then every ergodic
  initial law `ν` of density `ζ < (r : ℝ)` fixates locally almost surely;
- consequently, every `ℤ^d`-ergodic initial law `ν` of finite mean density
  `ζ < arwCriticalDensity d lam` fixates locally almost surely.

## Main definitions

- `PaperLib.ProbabilityTheory.TripleSpace`: joint product space of capacity, initial configuration,
  and ARW instruction stack.

## Main results

- `PaperLib.ProbabilityTheory.ae_iSup_capExcessOdom_lt_top`: almost-sure finiteness of the infinite-
  horizon capacity-excess movement odometer when `(r : ℝ) < ζ`.
- `PaperLib.ProbabilityTheory.fixatesLocally_poissonLatticeLaw_of_lt`: local fixation transfers from
  any ergodic law of density `ζ` to `poissonLatticeLaw d r` for every `(r : ℝ) < ζ`.
- `PaperLib.ProbabilityTheory.staysActive_ergodic_of_staysActive_poissonLatticeLaw`: supercritical
  activity transfers from `poissonLatticeLaw d r` to every ergodic initial law of density `ζ > r`.
- `PaperLib.ProbabilityTheory.fixatesLocally_ergodic_of_fixatesLocally_poissonLatticeLaw`: local
  fixation transfers from `poissonLatticeLaw d r` to every ergodic initial law of density `ζ < r`.
- `PaperLib.ProbabilityTheory.fixatesLocally_ae_of_lt_arwCriticalDensity_all_dim`: universal
  subcritical local fixation below `arwCriticalDensity d lam` in every dimension `d ≥ 1`.

## References

* L. T. Rolla, V. Sidoravicius, and O. Zindy, *Universality and sharpness in activated random
  walks*, Ann. Henri Poincaré 20 (2019), 1823–1835, Lemma 2 and Theorem 1.
* L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. Henri
  Poincaré Probab. Stat. 54 (2018), 938–951.
* Lionel Levine, Vittoria Silvestri, *Universality Conjectures for Activated Random Walk*,
  arXiv:2306.01698 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Joint Measurability, Ergodicity, Mass Conservation, and Saturation -/

section CapExcessFiniteness

/-- Joint product carrier `((ℤ^d → ℕ) × (ℤ^d → ℕ)) × ARWStack (ℤ^d)`. -/
abbrev TripleSpace (d : ℕ) :=
  (((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ)) × ARWStack (Fin d → ℤ)

private def shiftTriple {d : ℕ} (h : Fin d → ℤ) (q : TripleSpace d) : TripleSpace d :=
  ((latticeShift h q.1.1, latticeShift h q.1.2), arwLatticeShift h q.2)

private lemma neg_mem_latticeNeighbors_zero_aux {d : ℕ} {y : Fin d → ℤ}
    (hy : y ∈ latticeNeighbors d 0) : -y ∈ latticeNeighbors d 0 := by
  have h1 : (0 : Fin d → ℤ) ∈ latticeNeighbors d y := latticeNeighbors_symm.mp hy
  have h2 : (0 : Fin d → ℤ) + (-y) ∈ latticeNeighbors d (y + (-y)) := by
    rw [latticeNeighbors_add]
    exact Finset.mem_image_of_mem (· + (-y)) h1
  simpa using h2

private lemma mp_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ :=
  ⟨measurable_fst, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply measurable_fst hs, show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, measure_univ, mul_one]⟩

private lemma mp_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  ⟨measurable_snd, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply measurable_snd hs, show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext; simp,
      Measure.prod_prod, measure_univ, one_mul]⟩

private lemma capExcess_shift {d : ℕ} (h : Fin d → ℤ) (cap η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (t : ℕ) :
    (∀ x, capExcessCount d (latticeShift h cap) (latticeShift h η) (arwLatticeShift h ω) t x =
      capExcessCount d cap η ω t (x + h)) ∧
    (∀ x, capExcessOdom d (latticeShift h cap) (latticeShift h η) (arwLatticeShift h ω) t x =
      capExcessOdom d cap η ω t (x + h)) := by
  induction t with
  | zero => exact ⟨fun x ↦ by simp [latticeShift_apply], fun x ↦ by simp⟩
  | succ t ih =>
    have hf_sh : ∀ y, capExcessFires (latticeShift h cap)
        (capExcessCount d (latticeShift h cap) (latticeShift h η) (arwLatticeShift h ω) t) y =
        capExcessFires cap (capExcessCount d cap η ω t) (y + h) := fun y ↦ by
      simp [capExcessFires_def, ih.1 y]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [capExcessCount_succ, capExcessCount_succ, ih.1 x, hf_sh x]
      congr 1
      refine Finset.card_bij (fun y _ ↦ y + h) (fun y hy ↦ ?_)
        (fun _ _ _ _ heq ↦ add_right_cancel heq) fun z hz ↦ ?_
      · rcases Finset.mem_filter.mp hy with ⟨hyn, hfy, hmv⟩
        rw [hf_sh y] at hfy
        rw [arwLatticeShift_move, ih.2 y, sub_eq_iff_eq_add] at hmv
        refine Finset.mem_filter.mpr ⟨?_, hfy, hmv⟩
        rw [latticeNeighbors_add]; exact Finset.mem_image_of_mem (· + h) hyn
      · rcases Finset.mem_filter.mp hz with ⟨hzn, hfz, hmvz⟩
        rw [latticeNeighbors_add] at hzn
        rcases Finset.mem_image.mp hzn with ⟨y, hyn, rfl⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨hyn, ?_, ?_⟩, rfl⟩
        · rwa [hf_sh y]
        · rw [arwLatticeShift_move, ih.2 y, hmvz, add_sub_cancel_right]
    · rw [capExcessOdom_succ, capExcessOdom_succ, ih.2 x, hf_sh x]

private lemma measurable_evalMoveAt {d : ℕ} (y x : Fin d → ℤ)
    {u : TripleSpace d → ℕ} (hu : Measurable u) :
    Measurable (fun q : TripleSpace d ↦ decide (q.2.move y (u q) = x)) := by
  have hset : MeasurableSet {q : TripleSpace d | q.2.move y (u q) = x} := by
    rw [show {q : TripleSpace d | q.2.move y (u q) = x} =
        ⋃ k : ℕ, (u ⁻¹' {k}) ∩ ((fun q : TripleSpace d ↦ q.2.move y k) ⁻¹' {x}) by
      ext q; simp]
    exact MeasurableSet.iUnion fun k ↦ (hu (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp ((measurable_pi_apply y).comp
        (measurable_move.comp measurable_snd))) (measurableSet_singleton x))
  have hfun : (fun q : TripleSpace d ↦ decide (q.2.move y (u q) = x)) =
      fun q ↦ if q.2.move y (u q) = x then true else false :=
    funext fun q ↦ by by_cases h : q.2.move y (u q) = x <;> simp [h]
  rw [hfun]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_capExcess_all (d t : ℕ) :
    (∀ x, Measurable (fun q : TripleSpace d ↦ capExcessCount d q.1.1 q.1.2 q.2 t x)) ∧
    (∀ x, Measurable (fun q : TripleSpace d ↦ capExcessOdom d q.1.1 q.1.2 q.2 t x)) := by
  induction t with
  | zero =>
    exact ⟨fun x ↦ by
        simp_rw [capExcessCount_zero]
        exact (measurable_pi_apply x).comp (measurable_snd.comp measurable_fst),
      fun x ↦ by
        simp_rw [capExcessOdom_zero]
        exact measurable_const⟩
  | succ t ih =>
    have hfires : ∀ y, Measurable (fun q : TripleSpace d ↦
        capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y) := fun y ↦ by
      simp_rw [capExcessFires_def]
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ decide (p.1 < p.2))).comp
        (((measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)).prodMk (ih.1 y))
    have hin : ∀ x, Measurable (fun q : TripleSpace d ↦
        ((latticeNeighbors d x).filter fun y ↦
          capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
            q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = x).card) := fun x ↦ by
      have hsum : (fun q : TripleSpace d ↦
          ((latticeNeighbors d x).filter fun y ↦
            capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
              q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = x).card) =
          fun q ↦ ∑ y ∈ latticeNeighbors d x,
            if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
              q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = x then 1 else 0 :=
        funext fun _ ↦ Finset.card_filter _ _
      rw [hsum]
      refine Finset.measurable_sum _ fun y _ ↦ Measurable.ite ?_ measurable_const measurable_const
      rw [show {q : TripleSpace d |
          capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
            q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = x} =
          ((fun q : TripleSpace d ↦
            capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y) ⁻¹' {true}) ∩
          ((fun q : TripleSpace d ↦
            decide (q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = x)) ⁻¹' {true}) by
        ext q; simp]
      exact ((hfires y) (measurableSet_singleton true)).inter
        ((measurable_evalMoveAt y x (ih.2 y)) (measurableSet_singleton true))
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp_rw [capExcessCount_succ]
      exact ((Measurable.of_discrete (f := fun p : ℕ × Bool ↦ p.1 - if p.2 then 1 else 0)).comp
        ((ih.1 x).prodMk (hfires x))).add (hin x)
    · simp_rw [capExcessOdom_succ]
      exact (ih.2 x).add (Measurable.ite ((hfires x) (measurableSet_singleton true))
        measurable_const measurable_const)

private lemma map_zip_prod_infinitePi_aux {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  let Q := (Measure.infinitePi μ).prod (Measure.infinitePi ν)
  let f : ι → (ι → α) × (ι → β) → α × β := fun i p ↦ (p.1 i, p.2 i)
  have hf : ∀ i, Measurable (f i) := fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hmarg : ∀ i, Q.map (f i) = (μ i).prod (ν i) := fun i ↦ by
    change Q.map (Prod.map (fun x : ι → α ↦ x i) (fun y : ι → β ↦ y i)) = _
    rw [← Measure.map_prod_map (Measure.infinitePi μ) (Measure.infinitePi ν)
      (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hind : iIndepFun f Q := by
    let R : Set (Set (α × β)) :=
      Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
    let π (i : ι) : Set (Set ((ι → α) × (ι → β))) := (fun s ↦ f i ⁻¹' s) '' R
    refine iIndepSets.iIndep (fun i ↦ (hf i).comap_le) π (fun i ↦ isPiSystem_prod.comap (f i))
      (fun i ↦ by rw [← MeasurableSpace.comap_generateFrom, generateFrom_prod]) ?_
    rw [iIndepSets_iff]; intro s E hE
    classical
    have hex : ∀ i, ∃ A : Set α, ∃ B : Set β, MeasurableSet A ∧ MeasurableSet B ∧
        (i ∈ s → E i = f i ⁻¹' (A ×ˢ B)) := fun i ↦ by
      by_cases hi : i ∈ s
      · rcases hE i hi with ⟨_, ⟨A, hA, B, hB, rfl⟩, ht⟩; exact ⟨A, B, hA, hB, fun _ ↦ ht.symm⟩
      · exact ⟨Set.univ, Set.univ, .univ, .univ, fun h ↦ (hi h).elim⟩
    choose A B hA hB hEq using hex
    have hinter : (⋂ i ∈ s, E i) = ((s : Set ι).pi A) ×ˢ ((s : Set ι).pi B) := by
      ext ⟨x, y⟩; simp only [Set.mem_iInter, Set.mem_prod, Set.mem_pi, Finset.mem_coe]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (hEq i hi ▸ h i hi).1, fun i hi ↦ (hEq i hi ▸ h i hi).2⟩,
        fun ⟨hx, hy⟩ i hi ↦ by rw [hEq i hi]; exact ⟨hx i hi, hy i hi⟩⟩
    rw [hinter, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ hA i),
      Measure.infinitePi_pi _ (fun i _ ↦ hB i), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hEq i hi, ← Measure.map_apply (hf i) ((hA i).prod (hB i)), hmarg i, Measure.prod_prod]
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hf).mp hind]; congr 1; funext i; exact hmarg i

private lemma triple_ergodic_zero_one {d : ℕ} [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicLatticeShift d ν) (r : ℝ≥0) (lam : ℝ)
    {E : Set (TripleSpace d)} (hE : MeasurableSet E)
    (hE_inv : ∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E = E) :
    ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 0 ∨
      ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 1 := by
  have hadj := latticeNeighbors_nonempty d
  have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := isProbabilityMeasure_siteMoveStackMeasure (hadj 0)
  let ρ_ω := (siteMoveStackMeasure (latticeNeighbors d) 0).prod (siteSleepStackMeasure lam)
  let ρ := (poissonMeasure r).prod ρ_ω
  let β := ℕ × ((ℕ → Fin d → ℤ) × (ℕ → ℕ))
  let zipEquiv : (((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → (ℕ → Fin d → ℤ) × (ℕ → ℕ))) ≃ᵐ
      ((Fin d → ℤ) → β) :=
    { toFun := fun p x ↦ (p.1 x, p.2 x)
      invFun := fun g ↦ (fun x ↦ (g x).1, fun x ↦ (g x).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_eval fun x ↦
        ((measurable_pi_apply x).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp measurable_snd)
      measurable_invFun :=
        (Measurable.of_eval fun x ↦ measurable_fst.comp (measurable_pi_apply x)).prodMk
          (Measurable.of_eval fun x ↦ measurable_snd.comp (measurable_pi_apply x)) }
  let e : TripleSpace d ≃ᵐ (((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → β)) :=
    (MeasurableEquiv.prodAssoc).trans
      ((MeasurableEquiv.refl ((Fin d → ℤ) → ℕ)).prodCongr
        (((MeasurableEquiv.refl ((Fin d → ℤ) → ℕ)).prodCongr
          (arwStackIncrementEquiv (Fin d → ℤ))).trans zipEquiv))
  have hmp_zip : MeasurePreserving zipEquiv
      ((poissonLatticeLaw d r).prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ_ω))
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) := by
    refine ⟨zipEquiv.measurable, ?_⟩
    rw [poissonLatticeLaw_def]
    exact map_zip_prod_infinitePi_aux (fun _ ↦ poissonMeasure r) (fun _ ↦ ρ_ω)
  have hmp_e : MeasurePreserving e
      ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam))
      (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) := by
    have hmp_assoc : MeasurePreserving MeasurableEquiv.prodAssoc
        ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam))
        (ν.prod ((poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam))) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have hmp_right : MeasurePreserving
        (((MeasurableEquiv.refl ((Fin d → ℤ) → ℕ)).prodCongr
          (arwStackIncrementEquiv (Fin d → ℤ))).trans zipEquiv)
        ((poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam))
        (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) :=
      hmp_zip.comp ((MeasurePreserving.id _).prod
        (measurePreserving_arwStackIncrementEquiv_latticeNeighbors d lam))
    exact ((MeasurePreserving.id ν).prod hmp_right).comp hmp_assoc
  let E' := e.symm ⁻¹' E
  have hE'_m : MeasurableSet E' := e.symm.measurable hE
  have hE'_inv : ∀ h : Fin d → ℤ, prodLatticeShift h ⁻¹' E' = E' := fun h ↦ by
    ext ⟨cap, g⟩
    have hconj : (arwStackIncrementEquiv (Fin d → ℤ)).symm
        (fun x ↦ (latticeShift h g x).2) =
        arwLatticeShift h ((arwStackIncrementEquiv (Fin d → ℤ)).symm (fun x ↦ (g x).2)) :=
      (arwStackIncrementEquiv (Fin d → ℤ)).injective (by
        rw [MeasurableEquiv.apply_symm_apply, arwStackIncrementEquiv_arwLatticeShift]
        funext x; rw [MeasurableEquiv.apply_symm_apply]; rfl)
    have hsymm : e.symm (prodLatticeShift h (cap, g)) = shiftTriple h (e.symm (cap, g)) := by
      change ((latticeShift h cap, fun x ↦ (latticeShift h g x).1),
        (arwStackIncrementEquiv (Fin d → ℤ)).symm (fun x ↦ (latticeShift h g x).2)) =
        shiftTriple h ((cap, fun x ↦ (g x).1),
          (arwStackIncrementEquiv (Fin d → ℤ)).symm (fun x ↦ (g x).2))
      rw [hconj]; rfl
    have hmem := congrArg (fun S ↦ e.symm (cap, g) ∈ S) (hE_inv h)
    simp only [E', Set.mem_preimage, hsymm]; exact hmem.to_iff
  have hEq : (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E' =
      ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam)) E := by
    rw [← hmp_e.measure_preimage hE'_m.nullMeasurableSet]; congr 1; ext q; simp [E']
  rw [← hEq]
  exact prod_infinitePi_ergodic_zero_one hν ρ hE'_m hE'_inv

private lemma triple_ergodic_zero_one_swap {d : ℕ} [NeZero d] (r : ℝ≥0)
    {ν : Measure ((Fin d → ℤ) → ℕ)} (hν : IsErgodicLatticeShift d ν) (lam : ℝ)
    {E : Set (TripleSpace d)} (hE : MeasurableSet E)
    (hE_inv : ∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E = E) :
    (((poissonLatticeLaw d r).prod ν).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 0 ∨
      (((poissonLatticeLaw d r).prod ν).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 1 := by
  have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let sw : TripleSpace d ≃ᵐ TripleSpace d :=
    (MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)
  have hmp_sw : MeasurePreserving sw
      (((poissonLatticeLaw d r).prod ν).prod (arwStackMeasure (latticeNeighbors d) lam))
      ((ν.prod (poissonLatticeLaw d r)).prod (arwStackMeasure (latticeNeighbors d) lam)) :=
    ⟨sw.measurable, by
      change ((((poissonLatticeLaw d r).prod ν).prod
        (arwStackMeasure (latticeNeighbors d) lam)).map (Prod.map Prod.swap id)) = _
      rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap,
        Measure.map_id]⟩
  have hsw_symm : ∀ a b ω, sw.symm ((a, b), ω) = ((b, a), ω) := fun _ _ _ ↦ rfl
  let E' := sw.symm ⁻¹' E
  have hE'_m : MeasurableSet E' := sw.symm.measurable hE
  have hE'_inv : ∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E' = E' := fun h ↦ by
    ext ⟨⟨η, cap⟩, ω⟩
    have hmem := congrArg (fun S ↦ ((cap, η), ω) ∈ S) (hE_inv h)
    simpa [E', hsw_symm, shiftTriple] using hmem.to_iff
  have hEq : ((ν.prod (poissonLatticeLaw d r)).prod
      (arwStackMeasure (latticeNeighbors d) lam)) E' =
      (((poissonLatticeLaw d r).prod ν).prod (arwStackMeasure (latticeNeighbors d) lam)) E := by
    rw [← hmp_sw.measure_preimage hE'_m.nullMeasurableSet]
    exact congrArg _ (by ext ⟨⟨cap, η⟩, ω⟩; rfl)
  rw [← hEq]
  exact triple_ergodic_zero_one hν r lam hE'_m hE'_inv

private lemma measurePreserving_shiftTriple {d : ℕ} [NeZero d]
    {ν₁ ν₂ : Measure ((Fin d → ℤ) → ℕ)} [SFinite ν₁] [SFinite ν₂]
    (hν₁ : IsLatticeShiftInvariant d ν₁) (hν₂ : IsLatticeShiftInvariant d ν₂)
    (lam : ℝ) (h : Fin d → ℤ) :
    MeasurePreserving (shiftTriple h)
      ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam))
      ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  exact ((hν₁ h).prod (hν₂ h)).prod (measurePreserving_arwLatticeShift_latticeNeighbors d lam h)

private lemma lintegral_capExcessCount_eq {d : ℕ} [NeZero d]
    {ν₁ ν₂ : Measure ((Fin d → ℤ) → ℕ)} {ζ₂ : ℝ}
    [IsProbabilityMeasure ν₁] (hν₁ : IsLatticeShiftInvariant d ν₁)
    (hν₂ : IsErgodicInitialLawOfDensity d ν₂ ζ₂) (lam : ℝ) (t : ℕ) :
    ∫⁻ q : TripleSpace d, (capExcessCount d q.1.1 q.1.2 q.2 t 0 : ℝ≥0∞)
      ∂((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) =
      ENNReal.ofReal ζ₂ := by
  have hadj := latticeNeighbors_nonempty d
  have _ := hν₂.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let Q := (ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)
  have hω_Q : ∀ᵐ q ∂Q, ∀ z k, q.2.move z k ∈ latticeNeighbors d z :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_forall_move_mem_adj hadj lam)
  induction t with
  | zero =>
    have hproj : MeasurePreserving (fun q : TripleSpace d ↦ q.1.2) Q ν₂ :=
      (mp_snd_prob ν₁ ν₂).comp
        (mp_fst_prob (ν₁.prod ν₂) (arwStackMeasure (latticeNeighbors d) lam))
    have hlin_p : ∫⁻ η, (η 0 : ℝ≥0∞) ∂ν₂ = ENNReal.ofReal ζ₂ := by
      rw [← hν₂.2.2, ofReal_integral_eq_lintegral_ofReal hν₂.2.1
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact lintegral_congr fun η ↦ (ENNReal.ofReal_natCast (η 0)).symm
    have hcomp := hproj.lintegral_comp (f := fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ≥0∞))
      ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp (measurable_pi_apply 0))
    simpa [capExcessCount_zero, hlin_p] using hcomp
  | succ t ih =>
    let fOut (q : TripleSpace d) : ℝ≥0∞ :=
      if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true then 1 else 0
    let fIn (y : Fin d → ℤ) (q : TripleSpace d) : ℝ≥0∞ :=
      if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
        q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = 0 then 1 else 0
    let fFrom0 (z : Fin d → ℤ) (q : TripleSpace d) : ℝ≥0∞ :=
      if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true ∧
        q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) = z then 1 else 0
    have hm_c1 : Measurable (fun q : TripleSpace d ↦
        (capExcessCount d q.1.1 q.1.2 q.2 (t + 1) 0 : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
        ((measurable_capExcess_all d (t + 1)).1 0)
    have hm_c0 : Measurable (fun q : TripleSpace d ↦
        (capExcessCount d q.1.1 q.1.2 q.2 t 0 : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp
        ((measurable_capExcess_all d t).1 0)
    have hfires_m (y : Fin d → ℤ) : Measurable (fun q : TripleSpace d ↦
        capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y) := by
      simp_rw [capExcessFires_def]
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ decide (p.1 < p.2))).comp
        (((measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_capExcess_all d t).1 y))
    have hm_in (y : Fin d → ℤ) : Measurable (fIn y) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      rw [show {q : TripleSpace d |
          capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
            q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = 0} =
          ((fun q : TripleSpace d ↦
            capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y) ⁻¹' {true}) ∩
          ((fun q : TripleSpace d ↦
            decide (q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = 0)) ⁻¹' {true}) by
        ext q; simp]
      exact ((hfires_m y) (measurableSet_singleton true)).inter
        ((measurable_evalMoveAt y 0 ((measurable_capExcess_all d t).2 y))
          (measurableSet_singleton true))
    have hm_from0 (z : Fin d → ℤ) : Measurable (fFrom0 z) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      rw [show {q : TripleSpace d |
          capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true ∧
            q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) = z} =
          ((fun q : TripleSpace d ↦
            capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0) ⁻¹' {true}) ∩
          ((fun q : TripleSpace d ↦
            decide (q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) = z)) ⁻¹' {true}) by
        ext q; simp]
      exact ((hfires_m 0) (measurableSet_singleton true)).inter
        ((measurable_evalMoveAt 0 z ((measurable_capExcess_all d t).2 0))
          (measurableSet_singleton true))
    have hpt_bal : ∀ q : TripleSpace d,
        (capExcessCount d q.1.1 q.1.2 q.2 (t + 1) 0 : ℝ≥0∞) + fOut q =
        (capExcessCount d q.1.1 q.1.2 q.2 t 0 : ℝ≥0∞) + ∑ y ∈ latticeNeighbors d 0, fIn y q :=
      fun q ↦ by
        rw [capExcessCount_succ, Finset.card_filter]
        have hfO : fOut q = ((if capExcessFires q.1.1
            (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true then 1 else 0 : ℕ) : ℝ≥0∞) := by
          dsimp only [fOut]; split_ifs <;> simp
        have hfI : ∑ y ∈ latticeNeighbors d 0, fIn y q =
            ((∑ y ∈ latticeNeighbors d 0,
              if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) y = true ∧
                q.2.move y (capExcessOdom d q.1.1 q.1.2 q.2 t y) = 0
                then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [fIn]; split_ifs <;> simp
        rw [hfO, hfI, ← Nat.cast_add, ← Nat.cast_add]
        refine congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) ?_
        have hle_sub :
            (if capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true then 1 else 0) ≤
              capExcessCount d q.1.1 q.1.2 q.2 t 0 := by
          split_ifs with hf
          · have hlt : q.1.1 0 < capExcessCount d q.1.1 q.1.2 q.2 t 0 := by
              simpa [capExcessFires_def] using hf
            omega
          · exact Nat.zero_le _
        omega
    have hshift_in (y : Fin d → ℤ) : ∫⁻ q, fIn y q ∂Q = ∫⁻ q, fFrom0 (-y) q ∂Q := by
      have hmp := measurePreserving_shiftTriple hν₁ hν₂.1.isLatticeShiftInvariant lam (-y)
      rw [← hmp.lintegral_comp (hm_in y)]
      refine lintegral_congr fun q ↦ ?_
      dsimp only [Function.comp_apply, shiftTriple, fIn, fFrom0]
      have hc := (capExcess_shift (-y) q.1.1 q.1.2 q.2 t)
      have hf_eq : capExcessFires (latticeShift (-y) q.1.1)
          (capExcessCount d (latticeShift (-y) q.1.1) (latticeShift (-y) q.1.2)
            (arwLatticeShift (-y) q.2) t) y =
          capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 := by
        simp [capExcessFires_def, hc.1 y]
      have hm_eq : ((arwLatticeShift (-y) q.2).move y
          (capExcessOdom d (latticeShift (-y) q.1.1) (latticeShift (-y) q.1.2)
            (arwLatticeShift (-y) q.2) t y) = 0) ↔
          (q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) = -y) := by
        rw [arwLatticeShift_move, hc.2 y, add_neg_cancel]
        exact ⟨fun h ↦ by
            ext i; have hi := congrFun h i
            dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega,
          fun h ↦ by rw [h]; abel⟩
      rw [hf_eq]
      by_cases h1 : capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true
      · by_cases h2 : q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) = -y
        · rw [ite_eq_left ⟨h1, hm_eq.mpr h2⟩, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_right (fun h ↦ h2 (hm_eq.mp h.2)), ite_eq_right (fun h ↦ h2 h.2)]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h1 h.1)]
    have hsum_in_eq : ∫⁻ q, (∑ y ∈ latticeNeighbors d 0, fIn y q) ∂Q = ∫⁻ q, fOut q ∂Q := by
      rw [lintegral_finsetSum _ fun y _ ↦ hm_in y]
      simp_rw [hshift_in]
      have hbij : ∑ y ∈ latticeNeighbors d 0, ∫⁻ q, fFrom0 (-y) q ∂Q =
          ∑ z ∈ latticeNeighbors d 0, ∫⁻ q, fFrom0 z q ∂Q :=
        Finset.sum_nbij (fun y ↦ -y) (fun _ hy ↦ neg_mem_latticeNeighbors_zero_aux hy)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun z hz ↦ ⟨-z, neg_mem_latticeNeighbors_zero_aux (Finset.mem_coe.mp hz), neg_neg z⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← lintegral_finsetSum _ fun z _ ↦ hm_from0 z]
      refine lintegral_congr_ae (hω_Q.mono fun q hω ↦ ?_)
      dsimp only [fFrom0, fOut]
      by_cases hf : capExcessFires q.1.1 (capExcessCount d q.1.1 q.1.2 q.2 t) 0 = true
      · have hmem : q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0) ∈ latticeNeighbors d 0 :=
          hω 0 _
        rw [ite_eq_left hf, Finset.sum_eq_single (q.2.move 0 (capExcessOdom d q.1.1 q.1.2 q.2 t 0))]
        · simp [hf]
        · intro z _ hne; simp [hf, Ne.symm hne]
        · intro hnot; exact (hnot hmem).elim
      · simp [hf]
    have hfOut_lt_top : (∫⁻ q, fOut q ∂Q) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt
        (lintegral_mono (g := fun _ : TripleSpace d ↦ (1 : ℝ≥0∞)) fun q ↦ ?_) ?_)
      · dsimp only [fOut]; split_ifs <;> norm_num
      · simp
    have hadd_eq : (∫⁻ q, (capExcessCount d q.1.1 q.1.2 q.2 (t + 1) 0 : ℝ≥0∞) ∂Q) +
        ∫⁻ q, fOut q ∂Q = ENNReal.ofReal ζ₂ + ∫⁻ q, fOut q ∂Q := by
      rw [← lintegral_add_left hm_c1, lintegral_congr hpt_bal, lintegral_add_left hm_c0, ih,
        hsum_in_eq]
    exact (ENNReal.add_left_inj hfOut_lt_top).mp hadd_eq

private lemma capExcessOdom_eq_top_propagate {d : ℕ} {cap η : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {x y : Fin d → ℤ} (hy_nbr : y ∈ latticeNeighbors d x)
    (htend : Tendsto (stepCount ω.move x y) atTop atTop)
    (hx : (⨆ t : ℕ, (capExcessOdom d cap η ω t x : ℕ∞)) = ⊤) :
    (⨆ t : ℕ, (capExcessOdom d cap η ω t y : ℕ∞)) = ⊤ := by
  by_contra hy_ne
  let B := (⨆ t : ℕ, (capExcessOdom d cap η ω t y : ℕ∞)).toNat
  have hB : ∀ t : ℕ, capExcessOdom d cap η ω t y ≤ B := fun t ↦ ENat.natCast_le_natCast.mp <| by
    rw [(ENat.natCast_toNat hy_ne)]
    exact le_iSup (fun s : ℕ ↦ (capExcessOdom d cap η ω s y : ℕ∞)) t
  obtain ⟨M, hM⟩ := (tendsto_stepCount_iff_forall_exists ω x y).mp htend (cap y + B + 1)
  have hex_t : ∃ t₀ : ℕ, M ≤ capExcessOdom d cap η ω t₀ x := by
    by_contra hno; push Not at hno
    have hle : (⨆ t : ℕ, (capExcessOdom d cap η ω t x : ℕ∞)) ≤ (M : ℕ∞) :=
      iSup_le fun t ↦ ENat.natCast_le_natCast.mpr (le_of_lt (hno t))
    rw [hx] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  rcases hex_t with ⟨t₀, ht₀⟩
  have hx_nbr_y : x ∈ latticeNeighbors d y := latticeNeighbors_symm.mp hy_nbr
  have hgrow : ∀ k : ℕ, capExcessOdom d cap η ω t₀ y + k ≤
      capExcessOdom d cap η ω (t₀ + k) y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc t₀ k 1, capExcessOdom_succ]
      have hbal := capExcess_mass_balance d cap η ω (t₀ + k) y
      have hux : M ≤ capExcessOdom d cap η ω (t₀ + k) x :=
        ht₀.trans (capExcessOdom_mono d cap η ω x (Nat.le_add_right t₀ k))
      have hstep : cap y + B + 1 <
          ∑ z ∈ latticeNeighbors d y,
            stepCount ω.move z y (capExcessOdom d cap η ω (t₀ + k) z) :=
        lt_of_lt_of_le hM ((stepCount_mono ω.move x y hux).trans
          (Finset.single_le_sum
            (f := fun z ↦ stepCount ω.move z y (capExcessOdom d cap η ω (t₀ + k) z))
            (fun _ _ ↦ Nat.zero_le _) hx_nbr_y))
      have huy_B := hB (t₀ + k)
      have hfy : capExcessFires cap (capExcessCount d cap η ω (t₀ + k)) y = true := by
        simp only [capExcessFires_def, decide_eq_true_eq]; omega
      rw [ite_eq_left hfy]; omega
  have := hgrow (B + 1)
  have := hB (t₀ + (B + 1))
  omega

private lemma coord_connected_all {d : ℕ} {P : (Fin d → ℤ) → Prop}
    (hstep : ∀ x y, y ∈ latticeNeighbors d x → P x → P y) {x₀ : Fin d → ℤ} (hx₀ : P x₀)
    (y : Fin d → ℤ) : P y := by
  have hcoord : ∀ (k : ℕ), k ≤ d → ∀ (z : Fin d → ℤ),
      (∀ i : Fin d, k ≤ i.val → z i = x₀ i) → P z := by
    intro k; induction k with
    | zero => intro _ z hz; exact (funext fun i ↦ hz i (Nat.zero_le _) : z = x₀) ▸ hx₀
    | succ k ih =>
      intro hk z hz
      let i₀ : Fin d := ⟨k, hk⟩; let w : Fin d → ℤ := Function.update z i₀ (x₀ i₀)
      have hw : P w := ih (Nat.le_of_succ_le hk) w fun i hi ↦ by
        by_cases hEq : i = i₀
        · subst hEq; simp [w]
        · have hne : i.val ≠ k := fun h ↦ hEq (Fin.ext h)
          simp only [w, Function.update_of_ne hEq]; exact hz i (by omega)
      have hshift (n : ℕ) (b : Bool) :
          P (w + n • latticeSignedBasis d (i₀, b)) := by
        induction n with
        | zero => simpa using hw
        | succ n ihn =>
          have heq : (w + n • latticeSignedBasis d (i₀, b)) +
              latticeSignedBasis d (i₀, b) =
              w + (n + 1) • latticeSignedBasis d (i₀, b) := by
            rw [add_nsmul, one_nsmul, add_assoc]
          exact heq ▸ hstep _ _ (add_latticeSignedBasis_mem_latticeNeighbors _ _) ihn
      by_cases hle : x₀ i₀ ≤ z i₀
      · have hnn : ((z i₀ - x₀ i₀).toNat : ℤ) = z i₀ - x₀ i₀ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        refine (show z = w + (z i₀ - x₀ i₀).toNat •
            latticeSignedBasis d (i₀, true) by
          ext i; rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
            latticeSignedBasis_apply]
          by_cases hEq : i = i₀
          · subst hEq; simp only [w, Function.update_self, ↓reduceIte, mul_one, hnn, add_sub_cancel]
          · simp [w, hEq]) ▸ hshift (z i₀ - x₀ i₀).toNat true
      · have hnn : ((x₀ i₀ - z i₀).toNat : ℤ) = x₀ i₀ - z i₀ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (not_le.mp hle).le)
        refine (show z = w + (x₀ i₀ - z i₀).toNat •
            latticeSignedBasis d (i₀, false) by
          ext i; rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
            latticeSignedBasis_apply]
          by_cases hEq : i = i₀
          · subst hEq
            simp only [w, Function.update_self, ↓reduceIte, Bool.false_eq_true, hnn]; ring
          · simp [w, hEq]) ▸ hshift (x₀ i₀ - z i₀).toNat false
  exact hcoord d le_rfl y fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

private lemma ae_iSup_capExcessOdom_lt_top_of_ergodic (d : ℕ) [NeZero d] (lam : ℝ)
    {ν₁ ν₂ : Measure ((Fin d → ℤ) → ℕ)} {ζ₁ ζ₂ : ℝ}
    (hν₁ : IsErgodicInitialLawOfDensity d ν₁ ζ₁)
    (hν₂ : IsErgodicInitialLawOfDensity d ν₂ ζ₂)
    (hζ : ζ₂ < ζ₁)
    (herg : ∀ {E : Set (TripleSpace d)}, MeasurableSet E →
      (∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E = E) →
      ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 0 ∨
        ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 1) :
    ∀ᵐ q : TripleSpace d ∂((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)),
      (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) < ⊤ := by
  have _ := hν₁.1.isProbabilityMeasure
  have _ := hν₂.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let Q := (ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)
  have hm_top (x : Fin d → ℤ) : MeasurableSet
      {q : TripleSpace d | (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞)) = ⊤} := by
    have heq : {q : TripleSpace d | (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞)) = ⊤} =
        ⋂ L : ℕ, ⋃ t : ℕ, ((fun q : TripleSpace d ↦ capExcessOdom d q.1.1 q.1.2 q.2 t x) ⁻¹'
          {n : ℕ | L < n}) := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
      refine ⟨fun htop L ↦ ?_, fun hall ↦ ?_⟩
      · have hlt : (L : ℕ∞) < ⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞) := by
          rw [htop]; exact ENat.natCast_lt_top L
        rcases lt_iSup_iff.mp hlt with ⟨t, ht⟩
        exact ⟨t, ENat.natCast_lt_natCast.mp ht⟩
      · cases hv : (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞)) with
        | top => rfl
        | coe m =>
          rcases hall m with ⟨t, ht⟩
          have hle := le_iSup (fun s : ℕ ↦ (capExcessOdom d q.1.1 q.1.2 q.2 s x : ℕ∞)) t
          rw [hv, ENat.natCast_le_natCast] at hle; omega
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun t ↦
      ((measurable_capExcess_all d t).2 x) MeasurableSet.of_discrete
  let E_any : Set (TripleSpace d) :=
    {q | ∃ x : Fin d → ℤ, (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞)) = ⊤}
  have hE_any_m : MeasurableSet E_any := by
    rw [show E_any = ⋃ x : Fin d → ℤ,
        {q | (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t x : ℕ∞)) = ⊤} by ext q; simp [E_any]]
    exact MeasurableSet.iUnion hm_top
  have hE_any_inv : ∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E_any = E_any := fun h ↦ by
    ext q; simp only [Set.mem_preimage, E_any, Set.mem_ofPred_eq, shiftTriple]
    have hsh : ∀ t x, capExcessOdom d (latticeShift h q.1.1) (latticeShift h q.1.2)
        (arwLatticeShift h q.2) t x = capExcessOdom d q.1.1 q.1.2 q.2 t (x + h) :=
      fun t x ↦ (capExcess_shift h q.1.1 q.1.2 q.2 t).2 x
    simp_rw [hsh]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x + h, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y - h, by simpa [sub_add_cancel] using hy⟩⟩
  rcases herg hE_any_m hE_any_inv with hQ0 | hQ1
  · have hnot : ∀ᵐ q ∂Q, q ∉ E_any := by rw [ae_iff]; simpa using hQ0
    exact hnot.mono fun q hq ↦ lt_top_iff_ne_top.mpr fun htop ↦ hq ⟨0, htop⟩
  · exfalso
    have htend_Q : ∀ᵐ q ∂Q, ∀ x, ∀ y ∈ latticeNeighbors d x,
        Tendsto (stepCount q.2.move x y) atTop atTop :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_forall_tendsto_stepCount_latticeNeighbors d lam)
    have hmem_any : ∀ᵐ q ∂Q, q ∈ E_any := by
      rw [ae_iff]; have hc := measure_compl hE_any_m (measure_ne_top Q _)
      rw [measure_univ, hQ1, tsub_self] at hc; exact hc
    have h0_top_ae : ∀ᵐ q ∂Q,
        (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) = ⊤ := by
      filter_upwards [htend_Q, hmem_any] with q htend ⟨x₀, hx₀⟩
      exact coord_connected_all
        (fun x y hy hx ↦ capExcessOdom_eq_top_propagate hy (htend x y hy) hx) hx₀ 0
    have hsat_ae : ∀ᵐ q ∂Q,
        (⨆ t : ℕ, Nat.cast (R := ℝ≥0∞) (min (capExcessCount d q.1.1 q.1.2 q.2 t 0) (q.1.1 0))) =
          (q.1.1 0 : ℝ≥0∞) := by
      filter_upwards [h0_top_ae] with q htop
      refine le_antisymm (iSup_le fun t ↦ Nat.cast_le.mpr (min_le_right _ _)) ?_
      have hex1 : ∃ t : ℕ, 1 ≤ capExcessOdom d q.1.1 q.1.2 q.2 t 0 := by
        by_contra hno; push Not at hno
        have hle0 : (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) ≤ 0 :=
          iSup_le fun t ↦ by have := hno t; simp [Nat.lt_one_iff.mp this]
        rw [htop] at hle0; exact absurd (top_le_iff.mp hle0) ENat.top_ne_zero.symm
      rcases hex1 with ⟨t₁, ht₁⟩
      conv_lhs => rw [← min_capExcessCount_eq_of_odom_pos ht₁]
      exact le_iSup
        (fun t : ℕ ↦ Nat.cast (R := ℝ≥0∞) (min (capExcessCount d q.1.1 q.1.2 q.2 t 0) (q.1.1 0)))
        t₁
    have hproj₁ : MeasurePreserving (fun q : TripleSpace d ↦ q.1.1) Q ν₁ :=
      (mp_fst_prob ν₁ ν₂).comp
        (mp_fst_prob (ν₁.prod ν₂) (arwStackMeasure (latticeNeighbors d) lam))
    have hlin_cap : ∫⁻ q : TripleSpace d, (q.1.1 0 : ℝ≥0∞) ∂Q = ENNReal.ofReal ζ₁ := by
      have hcomp := hproj₁.lintegral_comp (f := fun cap : (Fin d → ℤ) → ℕ ↦ (cap 0 : ℝ≥0∞))
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp (measurable_pi_apply 0))
      rw [← hν₁.2.2, ofReal_integral_eq_lintegral_ofReal hν₁.2.1
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      rw [show (∫⁻ cap, ENNReal.ofReal (cap 0 : ℝ) ∂ν₁) = ∫⁻ cap, (cap 0 : ℝ≥0∞) ∂ν₁ from
        lintegral_congr fun cap ↦ ENNReal.ofReal_natCast (cap 0)]
      exact hcomp
    have hm_min (t : ℕ) : Measurable (fun q : TripleSpace d ↦
        Nat.cast (R := ℝ≥0∞) (min (capExcessCount d q.1.1 q.1.2 q.2 t 0) (q.1.1 0))) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ Nat.cast (R := ℝ≥0∞) (min p.1 p.2))).comp
        (((measurable_capExcess_all d t).1 0).prodMk
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)))
    have hmono_min : Monotone (fun (t : ℕ) (q : TripleSpace d) ↦
        Nat.cast (R := ℝ≥0∞) (min (capExcessCount d q.1.1 q.1.2 q.2 t 0) (q.1.1 0))) :=
      fun t₁ t₂ ht q ↦ Nat.cast_le.mpr (min_capExcessCount_mono d q.1.1 q.1.2 q.2 0 ht)
    have hle_zeta : ENNReal.ofReal ζ₁ ≤ ENNReal.ofReal ζ₂ := by
      rw [← hlin_cap, ← lintegral_congr_ae hsat_ae, lintegral_iSup hm_min hmono_min]
      refine iSup_le fun t ↦ ?_
      rw [← lintegral_capExcessCount_eq hν₁.1.isLatticeShiftInvariant hν₂ lam t]
      exact lintegral_mono fun q ↦ Nat.cast_le.mpr (min_le_left _ _)
    have hlt_r : ENNReal.ofReal ζ₂ < ENNReal.ofReal ζ₁ :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hν₂.density_nonneg hζ)).mpr hζ
    exact not_le_of_gt hlt_r hle_zeta

/-- **Almost-sure finiteness of the infinite-horizon capacity-excess odometer**: whenever `ν` is an
ergodic initial law of density `ζ` and `(r : ℝ) < ζ`, `⨆ t, capExcessOdom d q.1.1 q.1.2 q.2 t 0 < ⊤`
holds almost surely under `(ν.prod (poissonLatticeLaw d r)).prod ℙ_λ`. -/
theorem ae_iSup_capExcessOdom_lt_top (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    {r : ℝ≥0} (hr : (r : ℝ) < ζ) :
    ∀ᵐ q : TripleSpace d ∂((ν.prod (poissonLatticeLaw d r)).prod
      (arwStackMeasure (latticeNeighbors d) lam)),
      (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) < ⊤ :=
  ae_iSup_capExcessOdom_lt_top_of_ergodic d lam hν
    (isErgodicInitialLawOfDensity_poissonLatticeLaw d r) hr
    (fun hE hinv ↦ triple_ergodic_zero_one hν.1 r lam hE hinv)

end CapExcessFiniteness

/-! ### 2. Sub-Density Poisson Fixation and Supercritical Activity Transfer -/

section PoissonFixationTransfer

private lemma fiber_infiniteMoveOdometer_tail_le {d : ℕ} [NeZero d] (lam : ℝ)
    (cap η : (Fin d → ℤ) → ℕ) (L : ℕ) :
    let μ := arwStackMeasure (latticeNeighbors d) lam
    μ {ω | ((2 * L + 1 : ℕ) : ℕ∞) ≤ infiniteMoveOdometer d η ω 0} ≤
      μ {ω | (L : ℕ∞) < ⨆ t : ℕ, (capExcessOdom d cap η ω t 0 : ℕ∞)} +
      μ {ω | (L : ℕ∞) < infiniteMoveOdometer d cap ω 0} := by
  intro μ
  have hadj := latticeNeighbors_nonempty d
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  let B (N : ℕ) : Set (ARWStack (Fin d → ℤ)) :=
    {ω | ((2 * L + 1 : ℕ) : ℕ∞) ≤ leastActionMoveOdometer (latticeBox d N) (initConfig η) ω 0}
  have hB_meas (N : ℕ) : MeasurableSet (B N) := by
    change MeasurableSet ((fun ω ↦ leastActionMoveOdometer (latticeBox d N) (initConfig η) ω 0) ⁻¹'
      {a : ℕ∞ | ((2 * L + 1 : ℕ) : ℕ∞) ≤ a})
    exact (measurable_leastActionMoveOdometer (latticeBox d N) (initConfig η) 0)
      MeasurableSet.of_discrete
  have hB_mono : Monotone B := fun N₁ N₂ hN ω hω ↦
    hω.trans (leastActionMoveOdometer_mono (latticeBox_mono hN)
      (restrictConfig_mono (latticeBox_mono hN) le_rfl) ω 0)
  have hUnion : {ω | ((2 * L + 1 : ℕ) : ℕ∞) ≤ infiniteMoveOdometer d η ω 0} = ⋃ N : ℕ, B N := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B, infiniteMoveOdometer_def]
    refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦ hN.trans
      (le_iSup (fun M ↦ leastActionMoveOdometer (latticeBox d M) (initConfig η) ω 0) N)⟩
    by_contra hno; push Not at hno
    have hle : (⨆ N : ℕ, leastActionMoveOdometer (latticeBox d N) (initConfig η) ω 0) ≤
        ((2 * L : ℕ) : ℕ∞) := iSup_le fun N ↦ by
      have hlt := hno N
      cases hv : leastActionMoveOdometer (latticeBox d N) (initConfig η) ω 0 with
      | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe m =>
        rw [hv, ENat.natCast_lt_natCast] at hlt
        exact ENat.natCast_le_natCast.mpr (by omega)
    exact absurd (ENat.natCast_le_natCast.mp (h.trans hle)) (by omega)
  rw [hUnion]
  refine le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hB_mono) tendsto_const_nhds
    fun N ↦ ?_
  let Λ := latticeBox d N
  have hEsc := hasEscapePaths_latticeBox d N
  let e : Fin Λ.card ≃ ↥Λ := (Λ.equivFin).symm
  let S : Finset (Fin d → ℤ) := Λ ∪ Λ.biUnion (latticeNeighbors d)
  let good (ws : List ↥S) : Prop := (capReplay Λ e cap η 0 (ws.map Subtype.val)).isSome
  have hgood_ex : ∀ ws : {ws : List ↥S // good ws},
      ∃ p : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ℕ),
        capReplay Λ e cap η 0 (ws.val.map Subtype.val) = some p :=
    fun ws ↦ Option.isSome_iff_exists.mp ws.property
  choose p hp using hgood_ex
  let E : {ws : List ↥S // good ws} → Set (ARWStack (Fin d → ℤ)) := fun ws ↦
    capTraceEvent Λ e cap η 0 (ws.val.map Subtype.val)
  have hE_meas : ∀ ws, MeasurableSet (E ws) := fun ws ↦
    (measurable_movePrefix Λ (p ws).2).comap_le _
      (capTraceEvent_comap_movePrefix (ws.val.map Subtype.val) η 0 (p ws).1 (p ws).2 (hp ws))
  have hE_disj : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := fun ws₁ ws₂ hne ↦
    capTraceEvent_disjoint _ _ η 0 _ _ _ _ (hp ws₁) (hp ws₂) fun heq ↦
      hne (Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective heq))
  have hadj_ae := ae_forall_move_mem_adj hadj lam
  have htend_ae := ae_forall_tendsto_stepCount_latticeNeighbors d lam
  have hfull_ae : ∀ᵐ ω ∂μ, (∀ x k, ω.move x k ∈ latticeNeighbors d x) ∧
      (∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) ∧
      ω ∈ ⋃ ws, E ws := by
    filter_upwards [hadj_ae, htend_ae] with ω hmem htend
    rcases exists_capReplay_support e cap hEsc (fun x _ k ↦ hmem x k)
      (fun x _ y hy ↦ htend x y hy) η with ⟨ws, ηf, mf, hr, hω⟩
    exact ⟨hmem, htend, Set.mem_iUnion.mpr ⟨⟨ws, Option.isSome_iff_exists.mpr ⟨(ηf, mf), hr⟩⟩, hω⟩⟩
  let A_exc : Set (ARWStack (Fin d → ℤ)) :=
    {ω | (L : ℕ∞) < ⨆ t : ℕ, (capExcessOdom d cap η ω t 0 : ℕ∞)}
  have hA_exc_m : MeasurableSet A_exc := by
    have heq : A_exc = ⋃ t : ℕ, ((fun ω : ARWStack (Fin d → ℤ) ↦ capExcessOdom d cap η ω t 0) ⁻¹'
        {n : ℕ | L < n}) := by
      ext ω; simp only [A_exc, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, lt_iSup_iff,
        ENat.natCast_lt_natCast]
    rw [heq]
    refine MeasurableSet.iUnion fun t ↦ ?_
    change MeasurableSet (((fun q : TripleSpace d ↦ capExcessOdom d q.1.1 q.1.2 q.2 t 0) ∘
      fun ω : ARWStack (Fin d → ℤ) ↦ ((cap, η), id ω)) ⁻¹' {n : ℕ | L < n})
    exact (((measurable_capExcess_all d t).2 0).comp
      (measurable_const.prodMk measurable_id)) MeasurableSet.of_discrete
  let A_inf : Set (ARWStack (Fin d → ℤ)) := {ω | (L : ℕ∞) < infiniteMoveOdometer d cap ω 0}
  have hA_inf_m : MeasurableSet A_inf := by
    change MeasurableSet (((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      infiniteMoveOdometer d q.1 q.2 0) ∘ fun ω ↦ (cap, ω)) ⁻¹' {a : ℕ∞ | (L : ℕ∞) < a})
    exact ((measurable_infiniteMoveOdometer (d := d) 0).comp
      (measurable_const.prodMk measurable_id)) MeasurableSet.of_discrete
  have hBN_le : μ (B N) ≤ ∑' ws, μ (B N ∩ E ws) := by
    have h1 : μ (B N) ≤ μ (B N ∩ ⋃ ws, E ws) := measure_mono_ae <| by
      filter_upwards [hfull_ae] with ω hω hBN; exact ⟨hBN, hω.2.2⟩
    rw [Set.inter_iUnion, measure_iUnion
      (fun _ _ hij ↦ (hE_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun ws ↦ (hB_meas N).inter (hE_meas ws))] at h1
    exact h1
  have hws_le : ∀ ws : {ws : List ↥S // good ws},
      μ (B N ∩ E ws) ≤ μ (A_exc ∩ E ws) + μ (E ws) * μ A_inf := fun ws ↦ by
    let ηf := (p ws).1; let mf := (p ws).2
    by_cases hmfL : L < mf 0
    · refine le_trans ?_ le_self_add
      refine measure_mono_ae <| by
        filter_upwards [hadj_ae] with ω hmem ⟨_, hωE⟩
        refine ⟨?_, hωE⟩
        have hdom := capReplay_le_capExcessOdom (cap := cap) hmem _ η ηf mf (hp ws) hωE 0
        exact (ENat.natCast_lt_natCast.mpr (lt_of_lt_of_le hmfL hdom)).trans_le
          (le_iSup (fun t : ℕ ↦ (capExcessOdom d cap η ω t 0 : ℕ∞)) _)
    · push Not at hmfL
      refine le_trans ?_ le_add_self
      have hsub_ae : (B N ∩ E ws : Set _) ≤ᵐ[μ] (E ws ∩ shiftStack mf ⁻¹' A_inf) := by
        filter_upwards [hadj_ae, htend_ae] with ω hmem htend ⟨hBN, hωE⟩
        refine ⟨hωE, ?_⟩
        have hcap_le : ∀ x ∈ Λ, ηf x ≤ cap x := (capReplay_le_cap_and_mono _ η 0 ηf mf (hp ws)).1
        have hod_le := leastActionMoveOdometer_le_of_capReplay hEsc hmem htend _ η ηf mf
          (hp ws) hωE 0
        have hmono_cap : leastActionMoveOdometer Λ (initConfig ηf) (shiftStack mf ω) 0 ≤
            infiniteMoveOdometer d cap (shiftStack mf ω) 0 := by
          let ηf' : (Fin d → ℤ) → ℕ := fun z ↦ if z ∈ Λ then ηf z else 0
          have hrestr_le : restrictConfig Λ (initConfig ηf) ≤ restrictConfig Λ (initConfig cap) :=
            fun z ↦ by
              by_cases hz : z ∈ Λ
              · have hle' : ηf' ≤ cap := fun u ↦ by
                  by_cases hu : u ∈ Λ
                  · simp [ηf', hu, hcap_le u hu]
                  · simp [ηf', hu]
                have h1 : initConfig ηf' z ≤ initConfig cap z := initConfig_mono hle' z
                simpa [restrictConfig_apply, ηf', hz] using h1
              · simp [restrictConfig_apply, hz]
          exact (leastActionMoveOdometer_mono Finset.Subset.rfl hrestr_le (shiftStack mf ω) 0).trans
            (leastActionMoveOdometer_le_infiniteMoveOdometer Λ cap (shiftStack mf ω) 0)
        have htot : ((2 * L + 1 : ℕ) : ℕ∞) ≤
            (L : ℕ∞) + infiniteMoveOdometer d cap (shiftStack mf ω) 0 :=
          hBN.trans (hod_le.trans (add_le_add (ENat.natCast_le_natCast.mpr hmfL) hmono_cap))
        change (L : ℕ∞) < infiniteMoveOdometer d cap (shiftStack mf ω) 0
        cases hv : infiniteMoveOdometer d cap (shiftStack mf ω) 0 with
        | top => exact ENat.natCast_lt_top L
        | coe m =>
          rw [hv, ← Nat.cast_add, ENat.natCast_le_natCast] at htot
          exact ENat.natCast_lt_natCast.mpr (by omega)
      have hind := indepFun_movePrefix_shiftStack hadj lam Λ mf
      rcases capTraceEvent_comap_movePrefix _ η 0 ηf mf (hp ws) with ⟨U, hU, hEU⟩
      have hEU' : movePrefix Λ mf ⁻¹' U = E ws := hEU
      have hprod := hind.measure_inter_preimage_eq_mul U A_inf hU hA_inf_m
      have hmp : μ (shiftStack mf ⁻¹' A_inf) = μ A_inf :=
        (measurePreserving_shiftStack hadj lam mf).measure_preimage hA_inf_m.nullMeasurableSet
      calc μ (B N ∩ E ws)
          ≤ μ (E ws ∩ shiftStack mf ⁻¹' A_inf) := measure_mono_ae hsub_ae
        _ = μ (E ws) * μ A_inf := by rw [← hEU', hprod, hEU', hmp]
  calc μ (B N)
      ≤ ∑' ws, μ (B N ∩ E ws) := hBN_le
    _ ≤ ∑' ws, (μ (A_exc ∩ E ws) + μ (E ws) * μ A_inf) := tsum_le_tsum hws_le
    _ = (∑' ws, μ (A_exc ∩ E ws)) + (∑' ws, μ (E ws)) * μ A_inf := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ μ A_exc + 1 * μ A_inf := by
        have htsum1 : (∑' ws, μ (E ws)) ≤ 1 := by
          rw [← measure_iUnion hE_disj hE_meas]
          exact prob_le_one
        refine add_le_add ?_ (mul_le_mul' htsum1 le_rfl)
        rw [← measure_iUnion
          (fun _ _ hij ↦ (hE_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
          (fun ws ↦ hA_exc_m.inter (hE_meas ws)), ← Set.inter_iUnion]
        exact measure_mono Set.inter_subset_left
    _ = μ A_exc + μ A_inf := by rw [one_mul]

private lemma fixatesLocally_of_fixatesLocally_of_ergodic (d : ℕ) [NeZero d] (lam : ℝ)
    {ν₁ ν₂ : Measure ((Fin d → ℤ) → ℕ)} {ζ₁ ζ₂ : ℝ}
    (hν₁ : IsErgodicInitialLawOfDensity d ν₁ ζ₁)
    (hν₂ : IsErgodicInitialLawOfDensity d ν₂ ζ₂)
    (hfix₁ : ∀ᵐ p ∂ν₁.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d p.1 p.2)
    (hζ : ζ₂ < ζ₁)
    (herg : ∀ {E : Set (TripleSpace d)}, MeasurableSet E →
      (∀ h : Fin d → ℤ, shiftTriple h ⁻¹' E = E) →
      ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 0 ∨
        ((ν₁.prod ν₂).prod (arwStackMeasure (latticeNeighbors d) lam)) E = 1) :
    ∀ᵐ p ∂ν₂.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d p.1 p.2 := by
  have _ := hν₁.1.isProbabilityMeasure
  have _ := hν₂.1.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let μ := arwStackMeasure (latticeNeighbors d) lam
  let Q := (ν₁.prod ν₂).prod μ
  rcases staysActive_ae_or_fixatesLocally_ae hν₂.1 lam with hact₂ | hfix₂
  · exfalso
    have htop₂ : ∀ᵐ p ∂ν₂.prod μ, infiniteMoveOdometer d p.1 p.2 0 = ⊤ :=
      (staysActive_ae_iff_origin_eq_top_ae hν₂.1 lam).mp hact₂
    have hm_top_p : MeasurableSet
        {p : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
          infiniteMoveOdometer d p.1 p.2 0 = ⊤} :=
      (measurable_infiniteMoveOdometer (d := d) 0) (measurableSet_singleton ⊤)
    have hprob1 : (ν₂.prod μ) {p | infiniteMoveOdometer d p.1 p.2 0 = ⊤} = 1 := by
      have hc := measure_compl hm_top_p (measure_ne_top (ν₂.prod μ) _)
      have h0 : (ν₂.prod μ) {p | infiniteMoveOdometer d p.1 p.2 0 = ⊤}ᶜ = 0 := ae_iff.mp htop₂
      rw [measure_univ, h0] at hc
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hc.symm)
    let E_exc (L : ℕ) : Set (TripleSpace d) :=
      {q | (L : ℕ∞) < ⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)}
    let E_inf (L : ℕ) : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :=
      {p | (L : ℕ∞) < infiniteMoveOdometer d p.1 p.2 0}
    have hE_exc_m (L : ℕ) : MeasurableSet (E_exc L) := by
      have heq : E_exc L = ⋃ t : ℕ,
          ((fun q : TripleSpace d ↦ capExcessOdom d q.1.1 q.1.2 q.2 t 0) ⁻¹' {n : ℕ | L < n}) := by
        ext q; simp only [E_exc, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, lt_iSup_iff,
          ENat.natCast_lt_natCast]
      rw [heq]
      exact MeasurableSet.iUnion fun t ↦
        ((measurable_capExcess_all d t).2 0) MeasurableSet.of_discrete
    have hE_inf_m (L : ℕ) : MeasurableSet (E_inf L) := by
      change MeasurableSet ((fun p : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
        infiniteMoveOdometer d p.1 p.2 0) ⁻¹' {a : ℕ∞ | (L : ℕ∞) < a})
      exact (measurable_infiniteMoveOdometer (d := d) 0) MeasurableSet.of_discrete
    have hmp₂₃ : MeasurePreserving (Prod.map Prod.snd id) Q (ν₂.prod μ) :=
      (mp_snd_prob ν₁ ν₂).prod (MeasurePreserving.id μ)
    have hmp₁₃ : MeasurePreserving (Prod.map Prod.fst id) Q (ν₁.prod μ) :=
      (mp_fst_prob ν₁ ν₂).prod (MeasurePreserving.id μ)
    have hle_L (L : ℕ) : (1 : ℝ≥0∞) ≤ Q (E_exc L) + (ν₁.prod μ) (E_inf L) := by
      let A_2L : Set (TripleSpace d) :=
        {q | ((2 * L + 1 : ℕ) : ℕ∞) ≤ infiniteMoveOdometer d q.1.2 q.2 0}
      have hA_2L_m : MeasurableSet A_2L := by
        change MeasurableSet (((fun p : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
          infiniteMoveOdometer d p.1 p.2 0) ∘
          fun q : TripleSpace d ↦ ((Prod.snd ∘ Prod.fst) q, q.2)) ⁻¹'
          {a : ℕ∞ | ((2 * L + 1 : ℕ) : ℕ∞) ≤ a})
        exact ((measurable_infiniteMoveOdometer (d := d) 0).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) MeasurableSet.of_discrete
      have h1_le : (1 : ℝ≥0∞) ≤ Q A_2L := by
        rw [← hprob1, ← hmp₂₃.measure_preimage hm_top_p.nullMeasurableSet]
        exact measure_mono fun q hq ↦ by
          change infiniteMoveOdometer d q.1.2 q.2 0 = ⊤ at hq
          change ((2 * L + 1 : ℕ) : ℕ∞) ≤ infiniteMoveOdometer d q.1.2 q.2 0
          rw [hq]; exact le_top
      have hQ_A2L : Q A_2L ≤ Q (E_exc L) + Q (Prod.map Prod.fst id ⁻¹' E_inf L) := by
        rw [Measure.prod_apply hA_2L_m, Measure.prod_apply (hE_exc_m L),
          Measure.prod_apply (hmp₁₃.measurable (hE_inf_m L)), ← lintegral_add_left
            (measurable_measure_prodMk_left (hE_exc_m L))]
        exact lintegral_mono fun ⟨cap, η⟩ ↦ fiber_infiniteMoveOdometer_tail_le lam cap η L
      rw [hmp₁₃.measure_preimage (hE_inf_m L).nullMeasurableSet] at hQ_A2L
      exact h1_le.trans hQ_A2L
    have h_exc_lim : Tendsto (fun L : ℕ ↦ Q (E_exc L)) atTop (nhds 0) := by
      have hinter : (⋂ L : ℕ, E_exc L) =
          {q : TripleSpace d | (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) = ⊤} := by
        ext q; simp only [Set.mem_iInter, E_exc, Set.mem_ofPred_eq]
        refine ⟨fun hall ↦ ?_, fun htop L ↦ by rw [htop]; exact ENat.natCast_lt_top L⟩
        cases hv : (⨆ t : ℕ, (capExcessOdom d q.1.1 q.1.2 q.2 t 0 : ℕ∞)) with
        | top => rfl
        | coe m =>
          have hm := hall m; rw [hv] at hm; exact absurd hm (lt_irrefl _)
      have h0 : Q (⋂ L : ℕ, E_exc L) = 0 := by
        rw [hinter]
        have h1 := ae_iff.mp ((ae_iSup_capExcessOdom_lt_top_of_ergodic d lam hν₁ hν₂ hζ
          herg).mono fun _ h ↦ h.ne)
        simpa only [Classical.not_not] using h1
      rw [← h0]
      exact tendsto_measure_iInter_atTop (fun L ↦ (hE_exc_m L).nullMeasurableSet)
        (fun L₁ L₂ hL q hq ↦ lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hL) hq)
        ⟨0, measure_ne_top Q _⟩
    have h_inf_lim : Tendsto (fun L : ℕ ↦ (ν₁.prod μ) (E_inf L)) atTop (nhds 0) := by
      have hinter : (⋂ L : ℕ, E_inf L) =
          {p : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) |
            infiniteMoveOdometer d p.1 p.2 0 = ⊤} := by
        ext p; simp only [Set.mem_iInter, E_inf, Set.mem_ofPred_eq]
        refine ⟨fun hall ↦ ?_, fun htop L ↦ by rw [htop]; exact ENat.natCast_lt_top L⟩
        cases hv : infiniteMoveOdometer d p.1 p.2 0 with
        | top => rfl
        | coe m =>
          have hm := hall m; rw [hv] at hm; exact absurd hm (lt_irrefl _)
      have h0 : (ν₁.prod μ) (⋂ L : ℕ, E_inf L) = 0 := by
        rw [hinter]
        have h1 := ae_iff.mp (hfix₁.mono fun _ hp ↦ (hp 0).ne)
        simpa only [Classical.not_not] using h1
      rw [← h0]
      exact tendsto_measure_iInter_atTop (fun L ↦ (hE_inf_m L).nullMeasurableSet)
        (fun L₁ L₂ hL p hp ↦ lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hL) hp)
        ⟨0, measure_ne_top (ν₁.prod μ) _⟩
    have hsum_lim : Tendsto (fun L : ℕ ↦ Q (E_exc L) + (ν₁.prod μ) (E_inf L)) atTop (nhds 0) := by
      simpa using h_exc_lim.add h_inf_lim
    have h1_le_0 : (1 : ℝ≥0∞) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim hle_L
    exact not_lt_of_ge h1_le_0 zero_lt_one
  · exact hfix₂

/-- **Sub-density Poisson fixation comparison in all dimensions (`d ≥ 1`)**: if an ergodic initial
law `ν` of density `ζ` fixates locally almost surely under `ν.prod ℙ_λ`, then for every intensity
`r : ℝ≥0` with `(r : ℝ) < ζ`, `poissonLatticeLaw d r` also fixates locally almost surely under
`(poissonLatticeLaw d r).prod ℙ_λ`. -/
theorem fixatesLocally_poissonLatticeLaw_of_lt (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hfix : ∀ᵐ p ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d p.1 p.2)
    {r : ℝ≥0} (hr : (r : ℝ) < ζ) :
    ∀ᵐ p ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocally d p.1 p.2 :=
  fixatesLocally_of_fixatesLocally_of_ergodic d lam hν
    (isErgodicInitialLawOfDensity_poissonLatticeLaw d r) hfix hr
    (fun hE hinv ↦ triple_ergodic_zero_one hν.1 r lam hE hinv)

/-- **Supercritical activity transfer from `poissonLatticeLaw d r`**: if `poissonLatticeLaw d r`
stays active almost surely under `(poissonLatticeLaw d r).prod ℙ_λ`, then every ergodic initial law
`ν` of density `ζ > (r : ℝ)` stays active almost surely under `ν.prod ℙ_λ`. -/
theorem staysActive_ergodic_of_staysActive_poissonLatticeLaw (d : ℕ) [NeZero d] (lam : ℝ)
    {r : ℝ≥0}
    (hact_r : ∀ᵐ p ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam),
      StaysActive d p.1 p.2)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hr : (r : ℝ) < ζ) :
    ∀ᵐ p ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d p.1 p.2 := by
  rcases staysActive_ae_or_fixatesLocally_ae hν.1 lam with hact | hfix
  · exact hact
  · exfalso
    have hfix_r := fixatesLocally_poissonLatticeLaw_of_lt d lam hν hfix hr
    exact ((staysActive_ae_iff_not_fixatesLocally_ae
      (isErgodicLatticeShift_poissonLatticeLaw d r) lam).mp hact_r) hfix_r

/-- **Subcritical local fixation transfer from `poissonLatticeLaw d r`** (`d ≥ 1`): if
`poissonLatticeLaw d r` fixates locally almost surely under `(poissonLatticeLaw d r).prod ℙ_λ`,
then every `ℤ^d`-ergodic initial law `ν` of density `ζ < (r : ℝ)` fixates locally almost surely
under `ν.prod ℙ_λ`. -/
theorem fixatesLocally_ergodic_of_fixatesLocally_poissonLatticeLaw (d : ℕ) [NeZero d] (lam : ℝ)
    {r : ℝ≥0}
    (hfix_r : ∀ᵐ p ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocally d p.1 p.2)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ} (hν : IsErgodicInitialLawOfDensity d ν ζ)
    (hζ : ζ < (r : ℝ)) :
    ∀ᵐ p ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d p.1 p.2 :=
  fixatesLocally_of_fixatesLocally_of_ergodic d lam
    (isErgodicInitialLawOfDensity_poissonLatticeLaw d r) hν hfix_r hζ
    (fun hE hinv ↦ triple_ergodic_zero_one_swap r hν.1 lam hE hinv)

/-- **Universal subcritical local fixation in all dimensions (`d ≥ 1`)** (proved unconditionally
under standard Lean axioms): for every sleep parameter `lam : ℝ` and every `ℤ^d`-ergodic initial
law `ν` of finite mean density `ζ < arwCriticalDensity d lam`, `(η₀, ω)` fixates locally almost
surely under `ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem fixatesLocally_ae_of_lt_arwCriticalDensity_all_dim (d : ℕ) [NeZero d] (lam : ℝ)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : ζ < arwCriticalDensity d lam) :
    ∀ᵐ p ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d p.1 p.2 := by
  have hζ0 : 0 ≤ ζ := hν.density_nonneg
  let r : ℝ≥0 := ⟨(ζ + arwCriticalDensity d lam) / 2, by linarith⟩
  have hζ_lt_r : ζ < (r : ℝ) := by change ζ < (ζ + arwCriticalDensity d lam) / 2; linarith
  have hr_lt_c : (r : ℝ) < arwCriticalDensity d lam := by
    change (ζ + arwCriticalDensity d lam) / 2 < arwCriticalDensity d lam; linarith
  have hfix_r : ∀ᵐ p ∂(poissonLatticeLaw d r).prod (arwStackMeasure (latticeNeighbors d) lam),
      FixatesLocally d p.1 p.2 := by
    rcases staysActive_ae_or_fixatesLocally_ae (isErgodicLatticeShift_poissonLatticeLaw d r) lam
      with hact_r | hfix_r
    · exfalso
      have hle : arwCriticalDensity d lam ≤ (r : ℝ) :=
        arwCriticalDensity_le_of_forall_staysActive d lam r.val_nonneg fun _ _ hν' hζ' ↦
          staysActive_ergodic_of_staysActive_poissonLatticeLaw d lam hact_r hν' hζ'
      exact not_le_of_gt hr_lt_c hle
    · exact hfix_r
  exact fixatesLocally_ergodic_of_fixatesLocally_poissonLatticeLaw d lam hfix_r hν hζ_lt_r

end PoissonFixationTransfer

end PaperLib.ProbabilityTheory
