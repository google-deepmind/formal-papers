module

public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Defs

import PaperLib.Probability.SpinGlassConformalKPZ.GreedyTuran
import PaperLib.Probability.SpinGlassConformalKPZ.OverlapKernel
import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity
import Mathlib.Data.Rat.Init
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Field

/-!
# Overlap Cloning and Panchenko Ultrametricity

Pure-proof under standard Lean axioms of ultrametricity (`hasUltrametricSupport_of_replica_gg`)
from
`TalagrandPositivity`, `OverlapKernel`, and `GreedyTuran`:

1. **Universal Cloning Lemma** (`kernel_cloning_pos`): given a symmetric overlap kernel
   `r : I → I → I → ℝ` representing `μ`, a base event `B` on `Fin b`, and a pivot condition `P`
   with all overlaps `≤ c` where `μ.real {Q_{0, 1} ≤ c} > 0`, positive probability of the
   `(b + 1)`-vertex event implies positive probability of cloning the pivot `k` times with
   pairwise clone overlaps `≤ c`. If the cloned event had measure zero, `GreedyTuran` would yield
   `(m + 1) * μ.real (polyaEvent (b + 1) S₀ c m) ≤ k - 1`, contradicting the Pólya urn divergence
   in `TalagrandPositivity`.
2. **Three-Block PSD Contradiction** (`psd_three_block_contradiction`): any symmetric PSD array
   exhibiting three `k`-vertex blocks `A, B, C` with the cloned non-ultrametric bounds forces
   `0 ≤ 3 * k + k^2 * (-(q₂ - q₁)^2 / q₂ + 9 * δ) < 0` for `k > 6 * q₂ / (q₂ - q₁)^2` and
   `δ < (q₂ - q₁)^2 / 18`.
3. **Three-Step Cloning + Rational Covering**: three successive calls to `kernel_cloning_pos`
   (with pivots automatically rotated into index `0` without permuting vertices) rule out every
   rational non-ultrametric box `(q₁, q₂, q₃, δ)`. Countable union over `ℚ⁴` combined with
   `ae_nonneg_overlapCoord_zero_one` yields `HasUltrametricSupport μ`.

## Main declarations

* `ProbabilityTheory.hasUltrametricSupport_of_replica_gg`
-/

public section

open MeasureTheory Set unitInterval

namespace ProbabilityTheory

private lemma cast_fin_measure_eq {m n : ℕ} (hmn : m = n)
    (ν : Measure I) (S : Set (I × (Fin n → I))) :
    (ν.prod (Measure.pi fun _ : Fin m ↦ ν))
        ((fun p : I × (Fin m → I) ↦ (p.1, fun i : Fin n ↦ p.2 (i.cast hmn.symm))) ⁻¹' S) =
      (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) S := by
  subst hmn
  rfl

private lemma fin_add_measurePreserving (a b : ℕ) :
    MeasurePreserving
      (fun y : Fin (a + b) → I ↦
        (fun i : Fin a ↦ y (Fin.castAdd b i), fun j : Fin b ↦ y (Fin.natAdd a j)))
      (Measure.pi fun _ : Fin (a + b) ↦ (volume : Measure I))
      ((Measure.pi fun _ : Fin a ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : Fin b ↦ (volume : Measure I))) := by
  let e_add : Fin (a + b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b ↦ I) e_add
  let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ I)
  have mp1 : MeasurePreserving e1
      (Measure.pi fun _ : Fin (a + b) ↦ (volume : Measure I))
      (Measure.pi fun _ : Fin a ⊕ Fin b ↦ (volume : Measure I)) :=
    measurePreserving_piCongrLeft (fun _ : Fin a ⊕ Fin b ↦ (volume : Measure I)) e_add
  have mp2 : MeasurePreserving e2
      (Measure.pi fun _ : Fin a ⊕ Fin b ↦ (volume : Measure I))
      ((Measure.pi fun _ : Fin a ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : Fin b ↦ (volume : Measure I))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ (volume : Measure I))
  have hcomp : (e2 ∘ e1 : (Fin (a + b) → I) → (Fin a → I) × (Fin b → I)) =
      fun y ↦ (fun i : Fin a ↦ y (Fin.castAdd b i), fun j : Fin b ↦ y (Fin.natAdd a j)) := by
    funext y
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · dsimp only [Function.comp_apply, e1, e2]
      rw [MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft]
      change (e_add.piCongrLeft (fun _ ↦ I) y) (Sum.inl i) = y (Fin.castAdd b i)
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp [e_add]
    · dsimp only [Function.comp_apply, e1, e2]
      rw [MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft]
      change (e_add.piCongrLeft (fun _ ↦ I) y) (Sum.inr j) = y (Fin.natAdd a j)
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp [e_add]
  rw [← hcomp]
  exact mp2.comp mp1

private lemma fin_split_measurePreserving (b m : ℕ) :
    MeasurePreserving
      (fun p : I × (Fin ((b + 1) + m) → I) ↦
        ((p.1, fun i : Fin b ↦ p.2 (Fin.castAdd m i.succ)),
          (p.2 0, fun j : Fin m ↦ p.2 (Fin.natAdd (b + 1) j))))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin ((b + 1) + m) ↦ (volume : Measure I)))
      (((volume : Measure I).prod (Measure.pi fun _ : Fin b ↦ (volume : Measure I))).prod
        ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) ↦ I) 0)
      (Measure.pi fun _ : Fin (b + 1) ↦ (volume : Measure I))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin b ↦ (volume : Measure I))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) ↦ (volume : Measure I)) 0
  have h_sum := fin_add_measurePreserving (b + 1) m
  let step1 := (MeasurePreserving.id (volume : Measure I)).prod h_sum
  let step2 := (MeasurePreserving.id (volume : Measure I)).prod
    (h1.prod (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ (volume : Measure I))))
  let regroup : I × ((I × (Fin b → I)) × (Fin m → I)) →
      (I × (Fin b → I)) × (I × (Fin m → I)) :=
    fun q ↦ ((q.1, q.2.1.2), (q.2.1.1, q.2.2))
  have hreg : MeasurePreserving regroup
      ((volume : Measure I).prod
        (((volume : Measure I).prod (Measure.pi fun _ : Fin b ↦ (volume : Measure I))).prod
          (Measure.pi fun _ : Fin m ↦ (volume : Measure I))))
      (((volume : Measure I).prod (Measure.pi fun _ : Fin b ↦ (volume : Measure I))).prod
        ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))) := by
    have mp_swap := Measure.measurePreserving_swap
      (μ := (volume : Measure I))
      (ν := Measure.pi fun _ : Fin b ↦ (volume : Measure I))
    have mp_id_m := MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ (volume : Measure I))
    have mp_assoc1 := measurePreserving_prodAssoc
      (Measure.pi fun _ : Fin b ↦ (volume : Measure I))
      (volume : Measure I)
      (Measure.pi fun _ : Fin m ↦ (volume : Measure I))
    have m1 := (MeasurePreserving.id (volume : Measure I)).prod
      (mp_assoc1.comp (mp_swap.prod mp_id_m))
    have m2 := (measurePreserving_prodAssoc
      (volume : Measure I)
      (Measure.pi fun _ : Fin b ↦ (volume : Measure I))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))).symm
    exact m2.comp m1
  have hfinal : regroup ∘ (Prod.map id (Prod.map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) ↦ I) 0) id)) ∘
      (Prod.map id fun y : Fin ((b + 1) + m) → I ↦
        (fun a : Fin (b + 1) ↦ y (Fin.castAdd m a),
          fun j : Fin m ↦ y (Fin.natAdd (b + 1) j))) =
      fun p : I × (Fin ((b + 1) + m) → I) ↦
        ((p.1, fun i : Fin b ↦ p.2 (Fin.castAdd m i.succ)),
          (p.2 0, fun j : Fin m ↦ p.2 (Fin.natAdd (b + 1) j))) := by
    funext p
    refine Prod.ext (Prod.ext rfl (funext fun i ↦ rfl)) (Prod.ext ?_ rfl)
    change p.2 (Fin.castAdd m 0) = p.2 0
    congr 1
  rw [← hfinal]
  exact hreg.comp (step2.comp step1)

private lemma fin_bk_measurePreserving (b k : ℕ) :
    MeasurePreserving
      (fun p : I × (Fin (b + k) → I) ↦
        ((p.1, fun i : Fin b ↦ p.2 (Fin.castAdd k i)),
          fun t : Fin k ↦ p.2 (Fin.natAdd b t)))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin (b + k) ↦ (volume : Measure I)))
      (((volume : Measure I).prod (Measure.pi fun _ : Fin b ↦ (volume : Measure I))).prod
        (Measure.pi fun _ : Fin k ↦ (volume : Measure I))) := by
  have hstep1 := (MeasurePreserving.id (volume : Measure I)).prod (fin_add_measurePreserving b k)
  have hstep2 := (measurePreserving_prodAssoc
    (volume : Measure I)
    (Measure.pi fun _ : Fin b ↦ (volume : Measure I))
    (Measure.pi fun _ : Fin k ↦ (volume : Measure I))).symm
  exact hstep2.comp hstep1

private lemma offDiag_kernel_law {r : I → I → I → ℝ} {μ : ProbabilityMeasure OverlapArray}
    (hker : ∀ (m : ℕ) (S : Set (Fin m × Fin m → ℝ)),
      MeasurableSet S →
      (∀ A B : Fin m × Fin m → ℝ,
        (∀ i j : Fin m, i ≠ j → A (i, j) = B (i, j)) → (A ∈ S ↔ B ∈ S)) →
      (μ : Measure OverlapArray)
          {Q | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 Q) ∈ S} =
        ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))
          {p | (fun q : Fin m × Fin m ↦ r p.1 (p.2 q.1) (p.2 q.2)) ∈ S})
    {b : ℕ} (hb : 1 ≤ b)
    {B : Set (Fin b × Fin b → ℝ)} (hB : MeasurableSet B)
    (hB_off : ∀ A A' : Fin b × Fin b → ℝ,
      (∀ i j : Fin b, i ≠ j → A (i, j) = A' (i, j)) → (A ∈ B ↔ A' ∈ B))
    {P : Set (Fin b → ℝ)} (hP : MeasurableSet P) {c : ℝ} (m : ℕ) :
    let S₀ : Set (Fin (b + 1) × Fin (b + 1) → Set.Icc (-1 : ℝ) 1) :=
      {A | (fun p : Fin b × Fin b ↦ (A (p.1.succ, p.2.succ) : ℝ)) ∈ B ∧
        (fun i : Fin b ↦ (A (0, i.succ) : ℝ)) ∈ P}
    (μ : Measure OverlapArray) (polyaEvent (b + 1) S₀ c m) =
      ((volume : Measure I).prod (Measure.pi fun _ : Fin ((b + 1) + m) ↦ (volume : Measure I)))
        {p | (fun q : Fin b × Fin b ↦
              r p.1 (p.2 (Fin.castAdd m q.1.succ)) (p.2 (Fin.castAdd m q.2.succ))) ∈ B ∧
          (fun i : Fin b ↦ r p.1 (p.2 0) (p.2 (Fin.castAdd m i.succ))) ∈ P ∧
          ∀ j : Fin m, r p.1 (p.2 0) (p.2 (Fin.natAdd (b + 1) j)) ≤ c} := by
  intro S₀
  let T : Set (Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ) :=
    {M | (fun q : Fin b × Fin b ↦
          M (Fin.castAdd m q.1.succ, Fin.castAdd m q.2.succ)) ∈ B ∧
      (fun i : Fin b ↦ M (0, Fin.castAdd m i.succ)) ∈ P ∧
      ∀ j : Fin m, M (0, Fin.natAdd (b + 1) j) ≤ c}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {M : Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ |
        (fun q : Fin b × Fin b ↦ M (Fin.castAdd m q.1.succ, Fin.castAdd m q.2.succ)) ∈ B} :=
      hB.preimage (Measurable.of_eval fun q ↦ measurable_pi_apply _)
    have h2 : MeasurableSet {M : Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ |
        (fun i : Fin b ↦ M (0, Fin.castAdd m i.succ)) ∈ P} :=
      hP.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    have h3 : MeasurableSet {M : Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ |
        ∀ j : Fin m, M (0, Fin.natAdd (b + 1) j) ≤ c} := by
      have heq : {M : Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ |
          ∀ j : Fin m, M (0, Fin.natAdd (b + 1) j) ≤ c} =
          ⋂ j : Fin m, {M | M (0, Fin.natAdd (b + 1) j) ≤ c} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply _) measurable_const
    exact h1.inter (h2.inter h3)
  have hT_off : ∀ A A' : Fin ((b + 1) + m) × Fin ((b + 1) + m) → ℝ,
      (∀ i j : Fin ((b + 1) + m), i ≠ j → A (i, j) = A' (i, j)) → (A ∈ T ↔ A' ∈ T) := by
    intro A A' hAA'
    have hB_eq : (fun q : Fin b × Fin b ↦ A (Fin.castAdd m q.1.succ, Fin.castAdd m q.2.succ)) ∈ B ↔
        (fun q : Fin b × Fin b ↦ A' (Fin.castAdd m q.1.succ, Fin.castAdd m q.2.succ)) ∈ B :=
      hB_off _ _ fun i j hij ↦ hAA' _ _ fun heq ↦ hij (Fin.succ_injective b (by
        have hv : (i.succ : ℕ) = (j.succ : ℕ) := by
          simpa [Fin.val_castAdd] using congrArg Fin.val heq
        exact Fin.ext hv))
    have hP_eq : (fun i : Fin b ↦ A (0, Fin.castAdd m i.succ)) =
        (fun i : Fin b ↦ A' (0, Fin.castAdd m i.succ)) := by
      funext i
      exact hAA' _ _ fun heq ↦ by
        have hv : (0 : ℕ) = i.val + 1 := by
          simpa [Fin.val_castAdd] using congrArg Fin.val heq
        omega
    have hC_eq : ∀ j : Fin m, A (0, Fin.natAdd (b + 1) j) = A' (0, Fin.natAdd (b + 1) j) :=
      fun j ↦ hAA' _ _ fun heq ↦ by
        have hv : (0 : ℕ) = (b + 1) + j.val := by
          simpa [Fin.val_natAdd] using congrArg Fin.val heq
        omega
    simp only [T, mem_ofPred_eq, hB_eq, hP_eq, hC_eq]
  have hpolya_eq : polyaEvent (b + 1) S₀ c m =
      {Q : OverlapArray | (fun p : Fin ((b + 1) + m) × Fin ((b + 1) + m) ↦
        overlapCoord p.1 p.2 Q) ∈ T} := by
    ext Q
    simp only [mem_polyaEvent_iff, S₀, T, mem_ofPred_eq, overlapPrincipal_apply,
      overlapCoord_apply, Fin.val_zero, Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ]
    exact and_assoc
  rw [hpolya_eq]
  exact hker ((b + 1) + m) T hT_meas hT_off

/-- **Universal Cloning Lemma**: if a `(b + 1)`-vertex base-and-pivot event has strictly positive
measure under `r` (where every pivot-to-base overlap is `≤ c` and `μ.real {Q_{0, 1} ≤ c} > 0`),
then for every `k ≥ 1`, cloning the pivot `k` times with pairwise clone overlaps `≤ c` also has
strictly positive measure under `r`. -/
private theorem kernel_cloning_pos {μ : ProbabilityMeasure OverlapArray}
    (hgg : SatisfiesGhirlandaGuerra μ)
    {r : I → I → I → ℝ}
    (hr_meas : Measurable (fun p : I × I × I ↦ r p.1 p.2.1 p.2.2))
    (hr_sym : ∀ u x y, r u x y = r u y x)
    (hker : ∀ (m : ℕ) (S : Set (Fin m × Fin m → ℝ)),
      MeasurableSet S →
      (∀ A B : Fin m × Fin m → ℝ,
        (∀ i j : Fin m, i ≠ j → A (i, j) = B (i, j)) → (A ∈ S ↔ B ∈ S)) →
      (μ : Measure OverlapArray)
          {Q | (fun p : Fin m × Fin m ↦ overlapCoord p.1 p.2 Q) ∈ S} =
        ((volume : Measure I).prod (Measure.pi fun _ : Fin m ↦ (volume : Measure I)))
          {p | (fun q : Fin m × Fin m ↦ r p.1 (p.2 q.1) (p.2 q.2)) ∈ S})
    {b : ℕ} (hb : 1 ≤ b)
    {B : Set (Fin b × Fin b → ℝ)} (hB : MeasurableSet B)
    (hB_off : ∀ A A' : Fin b × Fin b → ℝ,
      (∀ i j : Fin b, i ≠ j → A (i, j) = A' (i, j)) → (A ∈ B ↔ A' ∈ B))
    {P : Set (Fin b → ℝ)} (hP : MeasurableSet P) {c : ℝ}
    (hPc : ∀ v ∈ P, ∀ i : Fin b, v i ≤ c)
    (hθ : 0 < (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c})
    (hpos : 0 < ((volume : Measure I).prod (Measure.pi fun _ : Fin (b + 1) ↦ (volume : Measure I)))
      {p | (fun q : Fin b × Fin b ↦ r p.1 (p.2 q.1.succ) (p.2 q.2.succ)) ∈ B ∧
        (fun i : Fin b ↦ r p.1 (p.2 0) (p.2 i.succ)) ∈ P})
    (k' : ℕ) :
    0 < ((volume : Measure I).prod
        (Measure.pi fun _ : Fin (b + (k' + 1)) ↦ (volume : Measure I)))
      {p | (fun q : Fin b × Fin b ↦
            r p.1 (p.2 (Fin.castAdd (k' + 1) q.1)) (p.2 (Fin.castAdd (k' + 1) q.2))) ∈ B ∧
        (∀ t : Fin (k' + 1),
          (fun i : Fin b ↦
            r p.1 (p.2 (Fin.natAdd b t)) (p.2 (Fin.castAdd (k' + 1) i))) ∈ P) ∧
        (∀ s t : Fin (k' + 1), s ≠ t →
          r p.1 (p.2 (Fin.natAdd b s)) (p.2 (Fin.natAdd b t)) ≤ c)} := by
  let μb : Measure (Fin b → I) := Measure.pi fun _ : Fin b ↦ (volume : Measure I)
  let μU : Measure (I × (Fin b → I)) := (volume : Measure I).prod μb
  let k : ℕ := k' + 1
  let μk : Measure (Fin k → I) := Measure.pi fun _ : Fin k ↦ (volume : Measure I)
  by_contra hzero_not
  have hzero : ((volume : Measure I).prod (Measure.pi fun _ : Fin (b + k) ↦ (volume : Measure I)))
      {p | (fun q : Fin b × Fin b ↦
            r p.1 (p.2 (Fin.castAdd k q.1)) (p.2 (Fin.castAdd k q.2))) ∈ B ∧
        (∀ t : Fin k,
          (fun i : Fin b ↦
            r p.1 (p.2 (Fin.natAdd b t)) (p.2 (Fin.castAdd k i))) ∈ P) ∧
        (∀ s t : Fin k, s ≠ t →
          r p.1 (p.2 (Fin.natAdd b s)) (p.2 (Fin.natAdd b t)) ≤ c)} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hzero_not)
  let E : I → Set (I × I) := fun u ↦ {q | c < r u q.1 q.2}
  let S_fib : I × (Fin b → I) → Set I := fun q ↦ {x | (fun i : Fin b ↦ r q.1 x (q.2 i)) ∈ P}
  let B_set : Set (I × (Fin b → I)) :=
    {q | (fun a : Fin b × Fin b ↦ r q.1 (q.2 a.1) (q.2 a.2)) ∈ B}
  have hE_meas : ∀ u : I, MeasurableSet (E u) := fun u ↦
    measurableSet_lt measurable_const
      (hr_meas.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hE_sym : ∀ u x y, (x, y) ∈ E u → (y, x) ∈ E u := fun u x y h ↦ by
    change c < r u y x
    rwa [hr_sym u y x]
  have hS_meas : ∀ q : I × (Fin b → I), MeasurableSet (S_fib q) := fun q ↦
    hP.preimage (Measurable.of_eval fun i ↦
      hr_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have hB_set_meas : MeasurableSet B_set := by
    refine hB.preimage (Measurable.of_eval fun a ↦ ?_)
    have harg : Measurable (fun c : I × (Fin b → I) ↦ (c.1, c.2 a.1, c.2 a.2)) :=
      measurable_fst.prodMk (((measurable_pi_apply a.1).comp measurable_snd).prodMk
        ((measurable_pi_apply a.2).comp measurable_snd))
    exact hr_meas.comp harg
  let W_clone : Set ((I × (Fin b → I)) × (Fin k → I)) :=
    {q | q.1 ∈ B_set ∧ q.2 ∈ graphIndepSet k (E q.1.1) (S_fib q.1)}
  have hW_meas : MeasurableSet W_clone := by
    have h1 : MeasurableSet {q : (I × (Fin b → I)) × (Fin k → I) | q.1 ∈ B_set} :=
      hB_set_meas.preimage measurable_fst
    have h2 : MeasurableSet {q : (I × (Fin b → I)) × (Fin k → I) |
        ∀ t : Fin k, q.2 t ∈ S_fib q.1} := by
      have heq : {q : (I × (Fin b → I)) × (Fin k → I) | ∀ t : Fin k, q.2 t ∈ S_fib q.1} =
          ⋂ t : Fin k, {q | (fun i : Fin b ↦ r q.1.1 (q.2 t) (q.1.2 i)) ∈ P} := by
        ext q; simp [S_fib]
      rw [heq]
      refine MeasurableSet.iInter fun t ↦ hP.preimage (Measurable.of_eval fun i ↦ ?_)
      have harg : Measurable (fun q : (I × (Fin b → I)) × (Fin k → I) ↦
          (q.1.1, q.2 t, q.1.2 i)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (((measurable_pi_apply t).comp measurable_snd).prodMk
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
      exact hr_meas.comp harg
    have h3 : MeasurableSet {q : (I × (Fin b → I)) × (Fin k → I) |
        ∀ s t : Fin k, s ≠ t → (q.2 s, q.2 t) ∉ E q.1.1} := by
      have heq : {q : (I × (Fin b → I)) × (Fin k → I) |
          ∀ s t : Fin k, s ≠ t → (q.2 s, q.2 t) ∉ E q.1.1} =
          ⋂ s : Fin k, ⋂ t : Fin k, ⋂ (_ : s ≠ t),
            {q | r q.1.1 (q.2 s) (q.2 t) ≤ c} := by
        ext q; simp [E, not_lt]
      rw [heq]
      refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦
        MeasurableSet.iInter fun _ ↦ ?_
      have harg : Measurable (fun q : (I × (Fin b → I)) × (Fin k → I) ↦
          (q.1.1, q.2 s, q.2 t)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (((measurable_pi_apply s).comp measurable_snd).prodMk
            ((measurable_pi_apply t).comp measurable_snd))
      exact measurableSet_le (hr_meas.comp harg) measurable_const
    have hEq : W_clone = {q | q.1 ∈ B_set} ∩
        ({q | ∀ t : Fin k, q.2 t ∈ S_fib q.1} ∩
          {q | ∀ s t : Fin k, s ≠ t → (q.2 s, q.2 t) ∉ E q.1.1}) := by
      ext q; simp [W_clone, mem_graphIndepSet_iff]
    rw [hEq]
    exact h1.inter (h2.inter h3)
  have hmp_bk := fin_bk_measurePreserving b k
  have hW_zero : (μU.prod μk) W_clone = 0 := by
    have h1 := hmp_bk.measure_preimage hW_meas.nullMeasurableSet
    rw [← h1]
    convert hzero using 2
    ext p
    simp only [mem_preimage, W_clone, B_set, S_fib, E, mem_ofPred_eq, mem_graphIndepSet_iff,
      not_lt]
  rw [Measure.prod_apply hW_meas] at hW_zero
  have hae_indep : ∀ᵐ q ∂μU, q ∈ B_set → μk (graphIndepSet k (E q.1) (S_fib q)) = 0 := by
    have hae0 : ∀ᵐ q ∂μU, μk (Prod.mk q ⁻¹' W_clone) = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_left hW_meas)).mp hW_zero
    filter_upwards [hae0] with q hq hqB
    have hslice : Prod.mk q ⁻¹' W_clone = graphIndepSet k (E q.1) (S_fib q) := by
      ext z; simp [W_clone, hqB]
    rwa [← hslice]
  let S₀ : Set (Fin (b + 1) × Fin (b + 1) → Set.Icc (-1 : ℝ) 1) :=
    {A | (fun p : Fin b × Fin b ↦ (A (p.1.succ, p.2.succ) : ℝ)) ∈ B ∧
      (fun i : Fin b ↦ (A (0, i.succ) : ℝ)) ∈ P}
  have hS₀_meas : MeasurableSet S₀ := by
    have h1 : MeasurableSet {A : Fin (b + 1) × Fin (b + 1) → Set.Icc (-1 : ℝ) 1 |
        (fun p : Fin b × Fin b ↦ (A (p.1.succ, p.2.succ) : ℝ)) ∈ B} :=
      hB.preimage (Measurable.of_eval fun p ↦
        continuous_subtypeVal.measurable.comp (measurable_pi_apply _))
    have h2 : MeasurableSet {A : Fin (b + 1) × Fin (b + 1) → Set.Icc (-1 : ℝ) 1 |
        (fun i : Fin b ↦ (A (0, i.succ) : ℝ)) ∈ P} :=
      hP.preimage (Measurable.of_eval fun i ↦
        continuous_subtypeVal.measurable.comp (measurable_pi_apply _))
    exact h1.inter h2
  have hSub : ∀ A ∈ S₀, ∀ ℓ : Fin (b + 1), 1 ≤ (ℓ : ℕ) →
      (A (⟨0, by omega⟩, ℓ) : ℝ) ≤ c := by
    intro A hA ℓ hℓ
    have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
      have : (ℓ : ℕ) = 0 := congrArg Fin.val h0
      omega
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hℓ_ne
    exact hPc _ hA.2 i
  have hpos0 : 0 < (μ : Measure OverlapArray).real (polyaEvent (b + 1) S₀ c 0) := by
    have h0 := offDiag_kernel_law hker hb hB hB_off hP (c := c) 0
    have heq_set : ((volume : Measure I).prod
        (Measure.pi fun _ : Fin ((b + 1) + 0) ↦ (volume : Measure I)))
        {p | (fun q : Fin b × Fin b ↦
              r p.1 (p.2 (Fin.castAdd 0 q.1.succ)) (p.2 (Fin.castAdd 0 q.2.succ))) ∈ B ∧
          (fun i : Fin b ↦ r p.1 (p.2 0) (p.2 (Fin.castAdd 0 i.succ))) ∈ P ∧
          ∀ j : Fin 0, r p.1 (p.2 0) (p.2 (Fin.natAdd (b + 1) j)) ≤ c} =
        ((volume : Measure I).prod (Measure.pi fun _ : Fin (b + 1) ↦ (volume : Measure I)))
          {p | (fun q : Fin b × Fin b ↦ r p.1 (p.2 q.1.succ) (p.2 q.2.succ)) ∈ B ∧
            (fun i : Fin b ↦ r p.1 (p.2 0) (p.2 i.succ)) ∈ P} := by
      congr 1; ext p; simp
    have hm_pos : 0 < (μ : Measure OverlapArray) (polyaEvent (b + 1) S₀ c 0) := by
      rw [h0, heq_set]; exact hpos
    exact ENNReal.toReal_pos hm_pos.ne' (measure_ne_top _ _)
  obtain ⟨m, hm⟩ := exists_mul_polyaEvent_gt μ hgg (n := b + 1) (by omega) hS₀_meas hSub
    hpos0 hθ (k' : ℝ)
  have hm_ub : (μ : Measure OverlapArray).real (polyaEvent (b + 1) S₀ c m) ≤
      (k' : ℝ) / ((m : ℝ) + 1) := by
    have hlaw := offDiag_kernel_law hker hb hB hB_off hP (c := c) m
    let μm : Measure (Fin m → I) := Measure.pi fun _ : Fin m ↦ (volume : Measure I)
    let W_m : Set ((I × (Fin b → I)) × (I × (Fin m → I))) :=
      {q | q.1 ∈ B_set ∧ q.2.1 ∈ S_fib q.1 ∧ ∀ j : Fin m, r q.1.1 q.2.1 (q.2.2 j) ≤ c}
    have hWm_meas : MeasurableSet W_m := by
      have h1 : MeasurableSet {q : (I × (Fin b → I)) × (I × (Fin m → I)) | q.1 ∈ B_set} :=
        hB_set_meas.preimage measurable_fst
      have h2 : MeasurableSet {q : (I × (Fin b → I)) × (I × (Fin m → I)) |
          q.2.1 ∈ S_fib q.1} :=
        hP.preimage (Measurable.of_eval fun i ↦ hr_meas.comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))))
      have h3 : MeasurableSet {q : (I × (Fin b → I)) × (I × (Fin m → I)) |
          ∀ j : Fin m, r q.1.1 q.2.1 (q.2.2 j) ≤ c} := by
        have heq : {q : (I × (Fin b → I)) × (I × (Fin m → I)) |
            ∀ j : Fin m, r q.1.1 q.2.1 (q.2.2 j) ≤ c} =
            ⋂ j : Fin m, {q | r q.1.1 q.2.1 (q.2.2 j) ≤ c} := by
          ext q; simp
        rw [heq]
        exact MeasurableSet.iInter fun j ↦ measurableSet_le
          (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))))
          measurable_const
      exact h1.inter (h2.inter h3)
    have hmp := fin_split_measurePreserving b m
    have hrew : (μ : Measure OverlapArray) (polyaEvent (b + 1) S₀ c m) =
        (μU.prod ((volume : Measure I).prod μm)) W_m := by
      rw [hlaw, ← hmp.measure_preimage hWm_meas.nullMeasurableSet]
      rfl
    rw [Measure.prod_apply hWm_meas] at hrew
    have hle_enn : (μ : Measure OverlapArray) (polyaEvent (b + 1) S₀ c m) ≤
        ENNReal.ofReal ((k' : ℝ) / ((m : ℝ) + 1)) := by
      rw [hrew]
      have hbound_ae : ∀ᵐ q ∂μU,
          ((volume : Measure I).prod μm) (Prod.mk q ⁻¹' W_m) ≤
            ENNReal.ofReal ((k' : ℝ) / ((m : ℝ) + 1)) := by
        filter_upwards [hae_indep] with q hq
        by_cases hqB : q ∈ B_set
        · have hslice_meas : MeasurableSet (Prod.mk q ⁻¹' W_m) :=
            hWm_meas.preimage (measurable_const.prodMk measurable_id)
          rw [Measure.prod_apply hslice_meas]
          have hfiber : ∀ x : I, μm (Prod.mk x ⁻¹' (Prod.mk q ⁻¹' W_m)) =
              (S_fib q).indicator
                (fun x ↦ ENNReal.ofReal ((1 - graphDegree (volume : Measure I) (E q.1) x) ^ m))
                x := by
            intro x
            by_cases hx : x ∈ S_fib q
            · rw [indicator_of_mem hx]
              have hbox : Prod.mk x ⁻¹' (Prod.mk q ⁻¹' W_m) =
                  Set.univ.pi (fun _ : Fin m ↦ {z : I | r q.1 x z ≤ c}) := by
                ext w
                simp [W_m, hqB, hx]
              rw [hbox, Measure.pi_pi]
              have hcompl : {z : I | r q.1 x z ≤ c} = ({z : I | (x, z) ∈ E q.1})ᶜ := by
                ext z; simp [E]
              have hvol_compl : (volume : Measure I) {z : I | r q.1 x z ≤ c} =
                  ENNReal.ofReal (1 - graphDegree (volume : Measure I) (E q.1) x) := by
                have hEm : MeasurableSet {z : I | (x, z) ∈ E q.1} :=
                  (hE_meas q.1).preimage (measurable_const.prodMk measurable_id)
                rw [hcompl, prob_compl_eq_one_sub hEm, graphDegree_apply]
                have hne : (volume : Measure I) {z : I | (x, z) ∈ E q.1} ≠ ⊤ :=
                  measure_ne_top _ _
                rw [measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
                  ENNReal.ofReal_one, ENNReal.ofReal_toReal hne]
              simp_rw [hvol_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [ENNReal.ofReal_pow (sub_nonneg.mpr (graphDegree_mem_Icc volume (E q.1) x).2)]
            · rw [indicator_of_notMem hx]
              have hempty : Prod.mk x ⁻¹' (Prod.mk q ⁻¹' W_m) = ∅ := by
                ext w; simp [W_m, hx]
              rw [hempty, measure_empty]
          simp_rw [hfiber]
          rw [lintegral_indicator (hS_meas q)]
          have hw_meas : Measurable (graphDegree (volume : Measure I) (E q.1)) :=
            measurable_graphDegree volume (hE_meas q.1)
          have hint_fib : IntegrableOn
              (fun x : I ↦ (1 - graphDegree (volume : Measure I) (E q.1) x) ^ m)
              (S_fib q) (volume : Measure I) := by
            refine (Integrable.of_bound
              ((measurable_const.sub hw_meas).pow_const m).aestronglyMeasurable 1
              (.of_forall fun x ↦ ?_)).integrableOn
            have h0 := (graphDegree_mem_Icc (volume : Measure I) (E q.1) x).1
            have h1 := (graphDegree_mem_Icc (volume : Measure I) (E q.1) x).2
            rw [Real.norm_eq_abs]
            change |(1 - graphDegree (volume : Measure I) (E q.1) x) ^ m| ≤ 1
            rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) m)]
            exact pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)
          have hnn : ∀ᵐ x ∂((volume : Measure I).restrict (S_fib q)),
              0 ≤ (1 - graphDegree (volume : Measure I) (E q.1) x) ^ m :=
            .of_forall fun x ↦ pow_nonneg
              (sub_nonneg.mpr (graphDegree_mem_Icc (volume : Measure I) (E q.1) x).2) m
          rw [← ofReal_integral_eq_lintegral_ofReal hint_fib hnn]
          exact ENNReal.ofReal_le_ofReal
            (integral_one_sub_graphDegree_pow_le volume (hE_meas q.1) (hE_sym q.1) k'
              (hS_meas q) (hq hqB) m)
        · have hempty : Prod.mk q ⁻¹' W_m = ∅ := by
            ext z; simp [W_m, hqB]
          rw [hempty, measure_empty]
          exact bot_le
      calc ∫⁻ q, ((volume : Measure I).prod μm) (Prod.mk q ⁻¹' W_m) ∂μU
          ≤ ∫⁻ _q, ENNReal.ofReal ((k' : ℝ) / ((m : ℝ) + 1)) ∂μU := lintegral_mono_ae hbound_ae
        _ = ENNReal.ofReal ((k' : ℝ) / ((m : ℝ) + 1)) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hnonneg_rhs : 0 ≤ (k' : ℝ) / ((m : ℝ) + 1) := by positivity
    calc (μ : Measure OverlapArray).real (polyaEvent (b + 1) S₀ c m)
        ≤ (ENNReal.ofReal ((k' : ℝ) / ((m : ℝ) + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      _ = (k' : ℝ) / ((m : ℝ) + 1) := ENNReal.toReal_ofReal hnonneg_rhs
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmul_le : ((m : ℝ) + 1) * (μ : Measure OverlapArray).real (polyaEvent (b + 1) S₀ c m) ≤
      (k' : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_ub hm_pos.le
    rwa [mul_div_cancel₀ _ hm_pos.ne'] at h
  linarith

private lemma sum_diag_off_bound {k : ℕ} {a b : ℝ} (hb : 0 ≤ b)
    {M : Fin k → Fin k → ℝ} (hdiag : ∀ i, M i i ≤ a)
    (hoff : ∀ i j, i ≠ j → M i j ≤ b) :
    ∑ i : Fin k, ∑ j : Fin k, M i j ≤ (k : ℝ) * a + (k : ℝ) ^ 2 * b := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hinner : ∀ i : Fin k, ∑ j : Fin k, M i j ≤ a + ((k : ℝ) - 1) * b := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j) (Finset.mem_univ i)]
      have h1 : ∑ j ∈ Finset.univ.erase i, M i j ≤ ((k : ℝ) - 1) * b := by
        calc ∑ j ∈ Finset.univ.erase i, M i j
            ≤ ∑ _j ∈ Finset.univ.erase i, b :=
              Finset.sum_le_sum fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
          _ = ((Finset.univ.erase i).card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((k : ℝ) - 1) * b := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub (Nat.pos_of_ne_zero hk), Nat.cast_one]
      linarith [hdiag i]
    have hsum : ∑ i : Fin k, ∑ j : Fin k, M i j ≤ (k : ℝ) * (a + ((k : ℝ) - 1) * b) := by
      calc ∑ i : Fin k, ∑ j : Fin k, M i j
          ≤ ∑ _i : Fin k, (a + ((k : ℝ) - 1) * b) := Finset.sum_le_sum fun i _ ↦ hinner i
        _ = (k : ℝ) * (a + ((k : ℝ) - 1) * b) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : (k : ℝ) * (a + ((k : ℝ) - 1) * b) ≤ (k : ℝ) * a + (k : ℝ) ^ 2 * b := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact hsum.trans hle

private lemma psd_three_block_contradiction {Q : OverlapArray} (hQ : Q ∈ psdOverlapCone)
    {q₁ q₂ q₃ δ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁₂ : q₁ < q₂) (hq₂₃ : q₂ ≤ q₃) (hq₃1 : q₃ ≤ 1)
    (hδ0 : 0 < δ) (hδ : 18 * δ < (q₂ - q₁) ^ 2)
    {k : ℕ} (hk0 : 0 < k) (hk : 6 * q₂ < (k : ℝ) * (q₂ - q₁) ^ 2)
    (hAA : ∀ i i' : Fin k, i ≠ i' → overlapCoord i i' Q ≤ q₂ + δ)
    (hBB : ∀ j j' : Fin k, j ≠ j' → overlapCoord (k + j) (k + j') Q ≤ q₃ + δ)
    (hCC : ∀ r r' : Fin k, r ≠ r' → overlapCoord (k + k + r) (k + k + r') Q ≤ q₃ + δ)
    (hAB : ∀ i j : Fin k, overlapCoord (k + j) i Q ≤ q₁ + δ)
    (hAC : ∀ i r : Fin k, q₂ - δ ≤ overlapCoord (k + k + r) i Q)
    (hBC : ∀ j r : Fin k, q₃ - δ ≤ overlapCoord (k + k + r) (k + j) Q) :
    False := by
  obtain ⟨hsym, hpsd⟩ := mem_psdOverlapCone_iff.mp hQ
  have hq₂_pos : 0 < q₂ := lt_of_le_of_lt hq₁0 hq₁₂
  have hq₂_le1 : q₂ ≤ 1 := hq₂₃.trans hq₃1
  have hq₃_pos : 0 < q₃ := lt_of_lt_of_le hq₂_pos hq₂₃
  let t : ℝ := (q₂ - q₁) / q₂
  have ht0 : 0 < t := div_pos (sub_pos.mpr hq₁₂) hq₂_pos
  have ht1 : t ≤ 1 := (div_le_one hq₂_pos).mpr (by linarith)
  let v : Fin ((k + k) + k) → ℝ := fun a ↦
    if a.val < k then t else if a.val < k + k then 1 else -1
  have hvA : ∀ i : Fin k, v (Fin.castAdd k (Fin.castAdd k i)) = t := fun i ↦ by
    simp [v, i.isLt]
  have hvB : ∀ j : Fin k, v (Fin.castAdd k (Fin.natAdd k j)) = 1 := fun j ↦ by
    simp [v]
  have hvC : ∀ r : Fin k, v (Fin.natAdd (k + k) r) = -1 := fun r ↦ by
    have h1 : ¬ (k + k + r.val < k) := by omega
    have h2 : ¬ (k + k + r.val < k + k) := by omega
    simp [v, h1, h2]
  have hnonneg : 0 ≤ ∑ a : Fin ((k + k) + k), ∑ b : Fin ((k + k) + k),
      v a * v b * overlapCoord a b Q := hpsd ((k + k) + k) v
  have hsplit : ∀ f : Fin ((k + k) + k) → ℝ,
      ∑ a : Fin ((k + k) + k), f a =
        ((∑ i : Fin k, f (Fin.castAdd k (Fin.castAdd k i))) +
          ∑ j : Fin k, f (Fin.castAdd k (Fin.natAdd k j))) +
          ∑ r : Fin k, f (Fin.natAdd (k + k) r) := fun f ↦ by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hsym_coord : ∀ a b : ℕ, overlapCoord a b Q = overlapCoord b a Q := fun a b ↦ by
    simp only [overlapCoord_apply, hsym a b]
  have hdiag_le : ∀ a : ℕ, overlapCoord a a Q ≤ 1 := fun a ↦ by
    rw [overlapCoord_apply]; exact (Q (a, a)).property.2
  have h_AA : ∑ i : Fin k, ∑ i' : Fin k,
        t * t * overlapCoord i i' Q ≤
      (k : ℝ) * t ^ 2 + (k : ℝ) ^ 2 * (t ^ 2 * (q₂ + δ)) := by
    have h := sum_diag_off_bound (a := t ^ 2) (b := t ^ 2 * (q₂ + δ))
      (mul_nonneg (sq_nonneg t) (by linarith))
      (M := fun i i' : Fin k ↦ t * t * overlapCoord i i' Q)
      (fun i ↦ by rw [← sq]; exact mul_le_of_le_one_right (sq_nonneg t) (hdiag_le i))
      (fun i i' hij ↦ by rw [← sq]; exact mul_le_mul_of_nonneg_left (hAA i i' hij) (sq_nonneg t))
    exact h
  have h_BB : ∑ j : Fin k, ∑ j' : Fin k,
        1 * 1 * overlapCoord (k + j) (k + j') Q ≤
      (k : ℝ) + (k : ℝ) ^ 2 * (q₃ + δ) := by
    have h := sum_diag_off_bound (a := 1) (b := q₃ + δ) (by linarith)
      (M := fun j j' : Fin k ↦ 1 * 1 * overlapCoord (k + j) (k + j') Q)
      (fun j ↦ by simpa using hdiag_le (k + j))
      (fun j j' hjj' ↦ by simpa using hBB j j' hjj')
    linarith
  have h_CC : ∑ r : Fin k, ∑ r' : Fin k,
        (-1) * (-1) * overlapCoord (k + k + r) (k + k + r') Q ≤
      (k : ℝ) + (k : ℝ) ^ 2 * (q₃ + δ) := by
    have h := sum_diag_off_bound (a := 1) (b := q₃ + δ) (by linarith)
      (M := fun r r' : Fin k ↦ (-1) * (-1) * overlapCoord (k + k + r) (k + k + r') Q)
      (fun r ↦ by simpa using hdiag_le (k + k + r))
      (fun r r' hrr' ↦ by simpa using hCC r r' hrr')
    linarith
  have h_rect : ∀ (M : Fin k → Fin k → ℝ) (B : ℝ),
      (∀ i j, M i j ≤ B) → ∑ i : Fin k, ∑ j : Fin k, M i j ≤ (k : ℝ) ^ 2 * B := by
    intro M B hM
    calc ∑ i : Fin k, ∑ j : Fin k, M i j
        ≤ ∑ _i : Fin k, ∑ _j : Fin k, B :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM i j
      _ = (k : ℝ) * ((k : ℝ) * B) := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (k : ℝ) ^ 2 * B := by ring
  have h_AB : ∑ i : Fin k, ∑ j : Fin k, t * 1 * overlapCoord i (k + j) Q ≤
      (k : ℝ) ^ 2 * (t * (q₁ + δ)) :=
    h_rect _ _ fun i j ↦ by
      rw [mul_one, hsym_coord i (k + j)]
      exact mul_le_mul_of_nonneg_left (hAB i j) ht0.le
  have h_BA : ∑ j : Fin k, ∑ i : Fin k, 1 * t * overlapCoord (k + j) i Q ≤
      (k : ℝ) ^ 2 * (t * (q₁ + δ)) :=
    h_rect _ _ fun j i ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (hAB i j) ht0.le
  have h_AC : ∑ i : Fin k, ∑ r : Fin k, t * (-1) * overlapCoord i (k + k + r) Q ≤
      (k : ℝ) ^ 2 * (-t * (q₂ - δ)) :=
    h_rect _ _ fun i r ↦ by
      rw [hsym_coord i (k + k + r)]
      have := mul_le_mul_of_nonneg_left (hAC i r) ht0.le
      linarith
  have h_CA : ∑ r : Fin k, ∑ i : Fin k, (-1) * t * overlapCoord (k + k + r) i Q ≤
      (k : ℝ) ^ 2 * (-t * (q₂ - δ)) :=
    h_rect _ _ fun r i ↦ by
      have := mul_le_mul_of_nonneg_left (hAC i r) ht0.le
      linarith
  have h_BC : ∑ j : Fin k, ∑ r : Fin k, 1 * (-1) * overlapCoord (k + j) (k + k + r) Q ≤
      (k : ℝ) ^ 2 * (-(q₃ - δ)) :=
    h_rect _ _ fun j r ↦ by
      rw [hsym_coord (k + j) (k + k + r)]
      linarith [hBC j r]
  have h_CB : ∑ r : Fin k, ∑ j : Fin k, (-1) * 1 * overlapCoord (k + k + r) (k + j) Q ≤
      (k : ℝ) ^ 2 * (-(q₃ - δ)) :=
    h_rect _ _ fun r j ↦ by linarith [hBC j r]
  rw [hsplit] at hnonneg
  simp_rw [hsplit, hvA, hvB, hvC, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib]
    at hnonneg
  have htot : 0 ≤ (k : ℝ) * (t ^ 2 + 2) +
      (k : ℝ) ^ 2 * (t ^ 2 * (q₂ + δ) + 2 * (q₃ + δ) + 2 * t * (q₁ + δ) -
        2 * t * (q₂ - δ) - 2 * (q₃ - δ)) := by
    linarith
  have halg : t ^ 2 * (q₂ + δ) + 2 * (q₃ + δ) + 2 * t * (q₁ + δ) -
      2 * t * (q₂ - δ) - 2 * (q₃ - δ) =
      -((q₂ - q₁) ^ 2 / q₂) + (t + 2) ^ 2 * δ := by
    simp only [t]
    field_simp [hq₂_pos.ne']
    ring
  rw [halg] at htot
  have ht2_le : t ^ 2 + 2 ≤ 3 := by nlinarith
  have ht_add_le : (t + 2) ^ 2 ≤ 9 := by nlinarith
  have hδ_bound : (t + 2) ^ 2 * δ ≤ 9 * δ := mul_le_mul_of_nonneg_right ht_add_le hδ0.le
  have h9δ : 9 * δ < (q₂ - q₁) ^ 2 / (2 * q₂) := by
    have h1 : 9 * δ < (q₂ - q₁) ^ 2 / 2 := by linarith
    have h2 : (q₂ - q₁) ^ 2 / 2 ≤ (q₂ - q₁) ^ 2 / (2 * q₂) := by
      have hnum : 0 ≤ (q₂ - q₁) ^ 2 := sq_nonneg _
      have hden : 2 * q₂ ≤ 2 := by linarith
      exact div_le_div_of_nonneg_left hnum (by positivity) hden
    exact lt_of_lt_of_le h1 h2
  have hcoeff_lt : -((q₂ - q₁) ^ 2 / q₂) + (t + 2) ^ 2 * δ < -((q₂ - q₁) ^ 2 / (2 * q₂)) := by
    have hhalf : (q₂ - q₁) ^ 2 / q₂ - (q₂ - q₁) ^ 2 / (2 * q₂) =
        (q₂ - q₁) ^ 2 / (2 * q₂) := by
      field_simp [hq₂_pos.ne']; ring
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hbound2 : (k : ℝ) * (t ^ 2 + 2) +
      (k : ℝ) ^ 2 * (-((q₂ - q₁) ^ 2 / q₂) + (t + 2) ^ 2 * δ) <
      (k : ℝ) * 3 - (k : ℝ) ^ 2 * ((q₂ - q₁) ^ 2 / (2 * q₂)) := by
    have h1 : (k : ℝ) * (t ^ 2 + 2) ≤ (k : ℝ) * 3 := mul_le_mul_of_nonneg_left ht2_le hk_pos.le
    have h2 : (k : ℝ) ^ 2 * (-((q₂ - q₁) ^ 2 / q₂) + (t + 2) ^ 2 * δ) <
        (k : ℝ) ^ 2 * (-((q₂ - q₁) ^ 2 / (2 * q₂))) :=
      mul_lt_mul_of_pos_left hcoeff_lt (sq_pos_of_pos hk_pos)
    linarith
  have hneg : (k : ℝ) * 3 - (k : ℝ) ^ 2 * ((q₂ - q₁) ^ 2 / (2 * q₂)) < 0 := by
    have hmul : 6 * q₂ < (k : ℝ) * (q₂ - q₁) ^ 2 := hk
    have hdiv : 3 < (k : ℝ) * ((q₂ - q₁) ^ 2 / (2 * q₂)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q₂)]
      linarith
    have hmulk := mul_lt_mul_of_pos_left hdiv hk_pos
    nlinarith
  linarith

private lemma measurableSet_offDiag_le {m : ℕ} (a b : Fin m) (c : ℝ) :
    MeasurableSet {M : Fin m × Fin m → ℝ | M (a, b) ≤ c} :=
  measurableSet_le (measurable_pi_apply (a, b)) measurable_const

private lemma measurableSet_offDiag_ge {m : ℕ} (a b : Fin m) (c : ℝ) :
    MeasurableSet {M : Fin m × Fin m → ℝ | c ≤ M (a, b)} :=
  measurableSet_le measurable_const (measurable_pi_apply (a, b))

private lemma nonultrametric_box_measure_zero (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ)
    {q₁ q₂ q₃ δ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁₂ : q₁ < q₂) (hq₂₃ : q₂ ≤ q₃) (hq₃1 : q₃ ≤ 1)
    (hδ0 : 0 < δ) (hδ : 18 * δ < (q₂ - q₁) ^ 2) :
    (μ : Measure OverlapArray) {Q |
      |overlapCoord 0 1 Q - q₁| ≤ δ ∧
      |overlapCoord 0 2 Q - q₂| ≤ δ ∧
      |overlapCoord 1 2 Q - q₃| ≤ δ} = 0 := by
  obtain ⟨r, hr_meas, hr_sym, -, hker⟩ := exists_symmetric_overlapKernel μ hrep
  by_contra hne
  let Box : Set OverlapArray := {Q |
    |overlapCoord 0 1 Q - q₁| ≤ δ ∧
    |overlapCoord 0 2 Q - q₂| ≤ δ ∧
    |overlapCoord 1 2 Q - q₃| ≤ δ}
  have hBox_pos : 0 < (μ : Measure OverlapArray) Box := pos_iff_ne_zero.mpr hne
  have hθ_of_ge : ∀ c : ℝ, q₁ + δ ≤ c →
      0 < (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c} := by
    intro c hc
    have hsub : Box ⊆ {Q | overlapCoord 0 1 Q ≤ c} := fun Q hQ ↦ by
      have h := abs_le.mp hQ.1
      change overlapCoord 0 1 Q ≤ c
      linarith
    have hpos : 0 < (μ : Measure OverlapArray) {Q | overlapCoord 0 1 Q ≤ c} :=
      lt_of_lt_of_le hBox_pos (measure_mono hsub)
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hθA : 0 < (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ q₂ + δ} :=
    hθ_of_ge (q₂ + δ) (by linarith)
  have hθBC : 0 < (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ q₃ + δ} :=
    hθ_of_ge (q₃ + δ) (by linarith)
  obtain ⟨k', hk'⟩ := exists_nat_gt (6 * q₂ / (q₂ - q₁) ^ 2)
  let k : ℕ := k' + 1
  have hk_cond : 6 * q₂ < (k : ℝ) * (q₂ - q₁) ^ 2 := by
    have hsq : 0 < (q₂ - q₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq₁₂)
    have hlt : 6 * q₂ / (q₂ - q₁) ^ 2 < (k : ℝ) := by
      have : (k' : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self k'
      linarith
    have h := mul_lt_mul_of_pos_right hlt hsq
    rwa [div_mul_cancel₀ _ hsq.ne'] at h
  -- Initial 3-vertex box (0 = α, 1 = β, 2 = γ)
  let B₀ : Set (Fin 2 × Fin 2 → ℝ) := {M | q₃ - δ ≤ M (0, 1) ∧ M (0, 1) ≤ q₃ + δ}
  let P₀ : Set (Fin 2 → ℝ) := {v | v 0 ≤ q₁ + δ ∧ q₂ - δ ≤ v 1 ∧ v 1 ≤ q₂ + δ}
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_offDiag_ge 0 1 (q₃ - δ)).inter (measurableSet_offDiag_le 0 1 (q₃ + δ))
  have hB₀_off : ∀ A A' : Fin 2 × Fin 2 → ℝ,
      (∀ i j : Fin 2, i ≠ j → A (i, j) = A' (i, j)) → (A ∈ B₀ ↔ A' ∈ B₀) := by
    intro A A' h
    have h01 := h 0 1 (by decide)
    simp only [B₀, mem_ofPred_eq, h01]
  have hP₀_meas : MeasurableSet P₀ :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_le (measurable_pi_apply 1) measurable_const))
  have hP₀_c : ∀ v ∈ P₀, ∀ i : Fin 2, v i ≤ q₂ + δ := by
    intro v hv i
    fin_cases i
    · change v 0 ≤ q₂ + δ
      linarith [hv.1]
    · exact hv.2.2
  have hstep0 : 0 < ((volume : Measure I).prod (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)))
      {p | (fun q : Fin 2 × Fin 2 ↦ r p.1 (p.2 q.1.succ) (p.2 q.2.succ)) ∈ B₀ ∧
        (fun i : Fin 2 ↦ r p.1 (p.2 0) (p.2 i.succ)) ∈ P₀} := by
    let T0 : Set (Fin 3 × Fin 3 → ℝ) :=
      {M | (q₃ - δ ≤ M (1, 2) ∧ M (1, 2) ≤ q₃ + δ) ∧
        (M (0, 1) ≤ q₁ + δ ∧ q₂ - δ ≤ M (0, 2) ∧ M (0, 2) ≤ q₂ + δ)}
    have hT0_meas : MeasurableSet T0 :=
      ((measurableSet_offDiag_ge 1 2 (q₃ - δ)).inter (measurableSet_offDiag_le 1 2 (q₃ + δ))).inter
        ((measurableSet_offDiag_le 0 1 (q₁ + δ)).inter
          ((measurableSet_offDiag_ge 0 2 (q₂ - δ)).inter (measurableSet_offDiag_le 0 2 (q₂ + δ))))
    have hT0_off : ∀ A A' : Fin 3 × Fin 3 → ℝ,
        (∀ i j : Fin 3, i ≠ j → A (i, j) = A' (i, j)) → (A ∈ T0 ↔ A' ∈ T0) := by
      intro A A' h
      simp only [T0, mem_ofPred_eq, h 1 2 (by decide), h 0 1 (by decide), h 0 2 (by decide)]
    have hsub : Box ⊆ {Q | (fun p : Fin 3 × Fin 3 ↦ overlapCoord p.1 p.2 Q) ∈ T0} := by
      intro Q hQ
      have h1 := abs_le.mp hQ.1
      have h2 := abs_le.mp hQ.2.1
      have h3 := abs_le.mp hQ.2.2
      change (q₃ - δ ≤ overlapCoord 1 2 Q ∧ overlapCoord 1 2 Q ≤ q₃ + δ) ∧
        (overlapCoord 0 1 Q ≤ q₁ + δ ∧ q₂ - δ ≤ overlapCoord 0 2 Q ∧
          overlapCoord 0 2 Q ≤ q₂ + δ)
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
    have hpos_T0 : 0 < (μ : Measure OverlapArray)
        {Q | (fun p : Fin 3 × Fin 3 ↦ overlapCoord p.1 p.2 Q) ∈ T0} :=
      lt_of_lt_of_le hBox_pos (measure_mono hsub)
    rw [hker 3 T0 hT0_meas hT0_off] at hpos_T0
    exact hpos_T0
  -- Clone 1: clone α k times against base (β, γ) with c = q₂ + δ
  have hclone1 := kernel_cloning_pos hgg hr_meas hr_sym hker (b := 2) (by omega)
    hB₀_meas hB₀_off hP₀_meas hP₀_c hθA hstep0 k'
  -- Reinterpret Fin (2 + k) as Fin ((k + 1) + 1): 0 = β, 1 = γ, 2 + i = α_i
  let B₁ : Set (Fin (k + 1) × Fin (k + 1) → ℝ) :=
    {M | (∀ i : Fin k, q₂ - δ ≤ M (i.succ, 0) ∧ M (i.succ, 0) ≤ q₂ + δ) ∧
      (∀ i i' : Fin k, i ≠ i' → M (i.succ, i'.succ) ≤ q₂ + δ)}
  let P₁ : Set (Fin (k + 1) → ℝ) :=
    {v | (q₃ - δ ≤ v 0 ∧ v 0 ≤ q₃ + δ) ∧ ∀ i : Fin k, v i.succ ≤ q₁ + δ}
  have hB₁_meas : MeasurableSet B₁ := by
    have h1 : MeasurableSet {M : Fin (k + 1) × Fin (k + 1) → ℝ |
        ∀ i : Fin k, q₂ - δ ≤ M (i.succ, 0) ∧ M (i.succ, 0) ≤ q₂ + δ} := by
      have heq : {M : Fin (k + 1) × Fin (k + 1) → ℝ |
          ∀ i : Fin k, q₂ - δ ≤ M (i.succ, 0) ∧ M (i.succ, 0) ≤ q₂ + δ} =
          ⋂ i : Fin k, {M | q₂ - δ ≤ M (i.succ, 0)} ∩ {M | M (i.succ, 0) ≤ q₂ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_offDiag_ge i.succ 0 (q₂ - δ)).inter
          (measurableSet_offDiag_le i.succ 0 (q₂ + δ))
    have h2 : MeasurableSet {M : Fin (k + 1) × Fin (k + 1) → ℝ |
        ∀ i i' : Fin k, i ≠ i' → M (i.succ, i'.succ) ≤ q₂ + δ} := by
      have heq : {M : Fin (k + 1) × Fin (k + 1) → ℝ |
          ∀ i i' : Fin k, i ≠ i' → M (i.succ, i'.succ) ≤ q₂ + δ} =
          ⋂ i : Fin k, ⋂ i' : Fin k, ⋂ (_ : i ≠ i'), {M | M (i.succ, i'.succ) ≤ q₂ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le i.succ i'.succ (q₂ + δ)
    exact h1.inter h2
  have hB₁_off : ∀ A A' : Fin (k + 1) × Fin (k + 1) → ℝ,
      (∀ i j : Fin (k + 1), i ≠ j → A (i, j) = A' (i, j)) → (A ∈ B₁ ↔ A' ∈ B₁) := by
    intro A A' h
    have h1 : ∀ i : Fin k, A (i.succ, 0) = A' (i.succ, 0) :=
      fun i ↦ h i.succ 0 (Fin.succ_ne_zero i)
    have h2 : ∀ i i' : Fin k, i ≠ i' → A (i.succ, i'.succ) = A' (i.succ, i'.succ) :=
      fun i i' hij ↦ h i.succ i'.succ ((Fin.succ_injective k).ne hij)
    simp only [B₁, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun i ↦ by rw [← h1 i]; exact ha i,
        fun i i' hij ↦ by rw [← h2 i i' hij]; exact hb i i' hij⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun i ↦ by rw [h1 i]; exact ha i,
        fun i i' hij ↦ by rw [h2 i i' hij]; exact hb i i' hij⟩
  have hP₁_meas : MeasurableSet P₁ := by
    have h1 : MeasurableSet {v : Fin (k + 1) → ℝ | q₃ - δ ≤ v 0 ∧ v 0 ≤ q₃ + δ} :=
      (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_le (measurable_pi_apply 0) measurable_const)
    have h2 : MeasurableSet {v : Fin (k + 1) → ℝ | ∀ i : Fin k, v i.succ ≤ q₁ + δ} := by
      have heq : {v : Fin (k + 1) → ℝ | ∀ i : Fin k, v i.succ ≤ q₁ + δ} =
          ⋂ i : Fin k, {v | v i.succ ≤ q₁ + δ} := by
        ext v; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_pi_apply i.succ) measurable_const
    exact h1.inter h2
  have hP₁_c : ∀ v ∈ P₁, ∀ i : Fin (k + 1), v i ≤ q₃ + δ := by
    intro v hv i
    cases i using Fin.cases with
    | zero => exact hv.1.2
    | succ j => linarith [hv.2 j]
  have hstep1 : 0 < ((volume : Measure I).prod
      (Measure.pi fun _ : Fin ((k + 1) + 1) ↦ (volume : Measure I)))
      {p | (fun q : Fin (k + 1) × Fin (k + 1) ↦ r p.1 (p.2 q.1.succ) (p.2 q.2.succ)) ∈ B₁ ∧
        (fun i : Fin (k + 1) ↦ r p.1 (p.2 0) (p.2 i.succ)) ∈ P₁} := by
    have hdim : 2 + k = (k + 1) + 1 := by omega
    rw [← cast_fin_measure_eq hdim (volume : Measure I)]
    refine lt_of_lt_of_le hclone1 (measure_mono ?_)
    intro p hp
    rcases hp with ⟨h01, hα, hαα⟩
    have hc0 : ((0 : Fin ((k + 1) + 1)).cast hdim.symm) = Fin.castAdd k (0 : Fin 2) :=
      Fin.ext rfl
    have hc1 : (((0 : Fin (k + 1)).succ : Fin ((k + 1) + 1)).cast hdim.symm) =
        Fin.castAdd k (1 : Fin 2) := Fin.ext rfl
    have hci : ∀ i : Fin k, ((i.succ.succ : Fin ((k + 1) + 1)).cast hdim.symm) =
        Fin.natAdd 2 i := fun i ↦ Fin.ext (by simp; omega)
    refine ⟨⟨fun i ↦ ?_, fun i i' hii' ↦ ?_⟩, ⟨?_, fun i ↦ ?_⟩⟩
    · simp only [hci i, hc1]
      exact (hα i).2
    · simp only [hci i, hci i']
      exact hαα i i' hii'
    · simp only [hc0, hc1]
      exact h01
    · simp only [hc0, hci i]
      rw [hr_sym]
      exact (hα i).1
  -- Clone 2: clone β k times against base (γ, α_0..α_{k-1}) with c = q₃ + δ
  have hclone2 := kernel_cloning_pos hgg hr_meas hr_sym hker (b := k + 1) (by omega)
    hB₁_meas hB₁_off hP₁_meas hP₁_c hθBC hstep1 k'
  -- Reinterpret Fin ((k + 1) + k) as Fin ((k + k) + 1): 0 = γ, i+1 = α_i, k+1+j = β_j
  let B₂ : Set (Fin (k + k) × Fin (k + k) → ℝ) :=
    {M | (∀ i i' : Fin k, i ≠ i' → M (Fin.castAdd k i, Fin.castAdd k i') ≤ q₂ + δ) ∧
      (∀ j j' : Fin k, j ≠ j' → M (Fin.natAdd k j, Fin.natAdd k j') ≤ q₃ + δ) ∧
      (∀ i j : Fin k, M (Fin.natAdd k j, Fin.castAdd k i) ≤ q₁ + δ)}
  let P₂ : Set (Fin (k + k) → ℝ) :=
    {v | (∀ i : Fin k, q₂ - δ ≤ v (Fin.castAdd k i) ∧ v (Fin.castAdd k i) ≤ q₂ + δ) ∧
      (∀ j : Fin k, q₃ - δ ≤ v (Fin.natAdd k j) ∧ v (Fin.natAdd k j) ≤ q₃ + δ)}
  have hB₂_meas : MeasurableSet B₂ := by
    have h1 : MeasurableSet {M : Fin (k + k) × Fin (k + k) → ℝ |
        ∀ i i' : Fin k, i ≠ i' → M (Fin.castAdd k i, Fin.castAdd k i') ≤ q₂ + δ} := by
      have heq : {M : Fin (k + k) × Fin (k + k) → ℝ |
          ∀ i i' : Fin k, i ≠ i' → M (Fin.castAdd k i, Fin.castAdd k i') ≤ q₂ + δ} =
          ⋂ i : Fin k, ⋂ i' : Fin k, ⋂ (_ : i ≠ i'),
            {M | M (Fin.castAdd k i, Fin.castAdd k i') ≤ q₂ + δ} := by ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le _ _ (q₂ + δ)
    have h2 : MeasurableSet {M : Fin (k + k) × Fin (k + k) → ℝ |
        ∀ j j' : Fin k, j ≠ j' → M (Fin.natAdd k j, Fin.natAdd k j') ≤ q₃ + δ} := by
      have heq : {M : Fin (k + k) × Fin (k + k) → ℝ |
          ∀ j j' : Fin k, j ≠ j' → M (Fin.natAdd k j, Fin.natAdd k j') ≤ q₃ + δ} =
          ⋂ j : Fin k, ⋂ j' : Fin k, ⋂ (_ : j ≠ j'),
            {M | M (Fin.natAdd k j, Fin.natAdd k j') ≤ q₃ + δ} := by ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun j' ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le _ _ (q₃ + δ)
    have h3 : MeasurableSet {M : Fin (k + k) × Fin (k + k) → ℝ |
        ∀ i j : Fin k, M (Fin.natAdd k j, Fin.castAdd k i) ≤ q₁ + δ} := by
      have heq : {M : Fin (k + k) × Fin (k + k) → ℝ |
          ∀ i j : Fin k, M (Fin.natAdd k j, Fin.castAdd k i) ≤ q₁ + δ} =
          ⋂ i : Fin k, ⋂ j : Fin k,
            {M | M (Fin.natAdd k j, Fin.castAdd k i) ≤ q₁ + δ} := by ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_offDiag_le _ _ (q₁ + δ)
    exact h1.inter (h2.inter h3)
  have hB₂_off : ∀ A A' : Fin (k + k) × Fin (k + k) → ℝ,
      (∀ i j : Fin (k + k), i ≠ j → A (i, j) = A' (i, j)) → (A ∈ B₂ ↔ A' ∈ B₂) := by
    intro A A' h
    have hAA : ∀ i i' : Fin k, i ≠ i' →
        A (Fin.castAdd k i, Fin.castAdd k i') = A' (Fin.castAdd k i, Fin.castAdd k i') :=
      fun i i' hij ↦ h _ _ fun heq ↦ hij (Fin.ext (by
        simpa [Fin.val_castAdd] using congrArg Fin.val heq))
    have hBB : ∀ j j' : Fin k, j ≠ j' →
        A (Fin.natAdd k j, Fin.natAdd k j') = A' (Fin.natAdd k j, Fin.natAdd k j') :=
      fun j j' hjj' ↦ h _ _ fun heq ↦ hjj' (Fin.ext (by
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega))
    have hBA : ∀ i j : Fin k,
        A (Fin.natAdd k j, Fin.castAdd k i) = A' (Fin.natAdd k j, Fin.castAdd k i) :=
      fun i j ↦ h _ _ fun heq ↦ by
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    simp only [B₂, mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact ⟨fun i i' hij ↦ by rw [← hAA i i' hij]; exact ha i i' hij,
        fun j j' hjj' ↦ by rw [← hBB j j' hjj']; exact hb j j' hjj',
        fun i j ↦ by rw [← hBA i j]; exact hc i j⟩
    · rintro ⟨ha, hb, hc⟩
      exact ⟨fun i i' hij ↦ by rw [hAA i i' hij]; exact ha i i' hij,
        fun j j' hjj' ↦ by rw [hBB j j' hjj']; exact hb j j' hjj',
        fun i j ↦ by rw [hBA i j]; exact hc i j⟩
  have hP₂_meas : MeasurableSet P₂ := by
    have h1 : MeasurableSet {v : Fin (k + k) → ℝ |
        ∀ i : Fin k, q₂ - δ ≤ v (Fin.castAdd k i) ∧ v (Fin.castAdd k i) ≤ q₂ + δ} := by
      have heq : {v : Fin (k + k) → ℝ |
          ∀ i : Fin k, q₂ - δ ≤ v (Fin.castAdd k i) ∧ v (Fin.castAdd k i) ≤ q₂ + δ} =
          ⋂ i : Fin k, {v | q₂ - δ ≤ v (Fin.castAdd k i)} ∩
            {v | v (Fin.castAdd k i) ≤ q₂ + δ} := by ext v; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_le measurable_const (measurable_pi_apply _)).inter
          (measurableSet_le (measurable_pi_apply _) measurable_const)
    have h2 : MeasurableSet {v : Fin (k + k) → ℝ |
        ∀ j : Fin k, q₃ - δ ≤ v (Fin.natAdd k j) ∧ v (Fin.natAdd k j) ≤ q₃ + δ} := by
      have heq : {v : Fin (k + k) → ℝ |
          ∀ j : Fin k, q₃ - δ ≤ v (Fin.natAdd k j) ∧ v (Fin.natAdd k j) ≤ q₃ + δ} =
          ⋂ j : Fin k, {v | q₃ - δ ≤ v (Fin.natAdd k j)} ∩
            {v | v (Fin.natAdd k j) ≤ q₃ + δ} := by ext v; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        (measurableSet_le measurable_const (measurable_pi_apply _)).inter
          (measurableSet_le (measurable_pi_apply _) measurable_const)
    exact h1.inter h2
  have hP₂_c : ∀ v ∈ P₂, ∀ ℓ : Fin (k + k), v ℓ ≤ q₃ + δ := by
    intro v hv ℓ
    by_cases hlt : ℓ.val < k
    · have hℓ : ℓ = Fin.castAdd k ⟨ℓ.val, hlt⟩ := Fin.ext rfl
      rw [hℓ]
      linarith [(hv.1 ⟨ℓ.val, hlt⟩).2]
    · have hℓ : ℓ = Fin.natAdd k ⟨ℓ.val - k, by omega⟩ := Fin.ext (by simp; omega)
      rw [hℓ]
      exact (hv.2 ⟨ℓ.val - k, by omega⟩).2
  have hstep2 : 0 < ((volume : Measure I).prod
      (Measure.pi fun _ : Fin ((k + k) + 1) ↦ (volume : Measure I)))
      {p | (fun q : Fin (k + k) × Fin (k + k) ↦ r p.1 (p.2 q.1.succ) (p.2 q.2.succ)) ∈ B₂ ∧
        (fun i : Fin (k + k) ↦ r p.1 (p.2 0) (p.2 i.succ)) ∈ P₂} := by
    have hdim : (k + 1) + k = (k + k) + 1 := by omega
    rw [← cast_fin_measure_eq hdim (volume : Measure I)]
    refine lt_of_lt_of_le hclone2 (measure_mono ?_)
    intro p hp
    rcases hp with ⟨⟨hαγ, hαα⟩, hβ, hββ⟩
    have hc0 : ((0 : Fin ((k + k) + 1)).cast hdim.symm) = Fin.castAdd k (0 : Fin (k + 1)) :=
      Fin.ext rfl
    have hcA : ∀ i : Fin k, (((Fin.castAdd k i).succ : Fin ((k + k) + 1)).cast hdim.symm) =
        Fin.castAdd k i.succ := fun i ↦ Fin.ext (by simp)
    have hcB : ∀ j : Fin k, (((Fin.natAdd k j).succ : Fin ((k + k) + 1)).cast hdim.symm) =
        Fin.natAdd (k + 1) j := fun j ↦ Fin.ext (by simp; omega)
    refine ⟨⟨fun i i' hii' ↦ ?_, fun j j' hjj' ↦ ?_, fun i j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · simp only [hcA i, hcA i']; exact hαα i i' hii'
    · simp only [hcB j, hcB j']; exact hββ j j' hjj'
    · simp only [hcB j, hcA i]; exact (hβ j).2 i
    · simp only [hc0, hcA i]; rw [hr_sym]; exact hαγ i
    · simp only [hc0, hcB j]; rw [hr_sym]; exact (hβ j).1
  -- Clone 3: clone γ k times against base (α_0..α_{k-1}, β_0..β_{k-1}) with c = q₃ + δ
  have hclone3 := kernel_cloning_pos hgg hr_meas hr_sym hker (b := k + k) (by omega)
    hB₂_meas hB₂_off hP₂_meas hP₂_c hθBC hstep2 k'
  -- Pull back cloned event on Fin ((k + k) + k) to μ via hker
  let E₃ : Set (Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ) :=
    {M | (∀ i i' : Fin k, i ≠ i' →
          M (Fin.castAdd k (Fin.castAdd k i), Fin.castAdd k (Fin.castAdd k i')) ≤ q₂ + δ) ∧
      (∀ j j' : Fin k, j ≠ j' →
          M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.natAdd k j')) ≤ q₃ + δ) ∧
      (∀ t t' : Fin k, t ≠ t' →
          M (Fin.natAdd (k + k) t, Fin.natAdd (k + k) t') ≤ q₃ + δ) ∧
      (∀ i j : Fin k,
          M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.castAdd k i)) ≤ q₁ + δ) ∧
      (∀ i t : Fin k,
          q₂ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.castAdd k i))) ∧
      (∀ j t : Fin k,
          q₃ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.natAdd k j)))}
  have hE₃_meas : MeasurableSet E₃ := by
    have h1 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ i i' : Fin k, i ≠ i' →
          M (Fin.castAdd k (Fin.castAdd k i), Fin.castAdd k (Fin.castAdd k i')) ≤ q₂ + δ} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ i i' : Fin k, i ≠ i' →
            M (Fin.castAdd k (Fin.castAdd k i), Fin.castAdd k (Fin.castAdd k i')) ≤ q₂ + δ} =
          ⋂ i : Fin k, ⋂ i' : Fin k, ⋂ (_ : i ≠ i'),
            {M | M (Fin.castAdd k (Fin.castAdd k i),
              Fin.castAdd k (Fin.castAdd k i')) ≤ q₂ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le _ _ _
    have h2 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ j j' : Fin k, j ≠ j' →
          M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.natAdd k j')) ≤ q₃ + δ} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ j j' : Fin k, j ≠ j' →
            M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.natAdd k j')) ≤ q₃ + δ} =
          ⋂ j : Fin k, ⋂ j' : Fin k, ⋂ (_ : j ≠ j'),
            {M | M (Fin.castAdd k (Fin.natAdd k j),
              Fin.castAdd k (Fin.natAdd k j')) ≤ q₃ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le _ _ _
    have h3 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ t t' : Fin k, t ≠ t' →
          M (Fin.natAdd (k + k) t, Fin.natAdd (k + k) t') ≤ q₃ + δ} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ t t' : Fin k, t ≠ t' →
            M (Fin.natAdd (k + k) t, Fin.natAdd (k + k) t') ≤ q₃ + δ} =
          ⋂ t : Fin k, ⋂ t' : Fin k, ⋂ (_ : t ≠ t'),
            {M | M (Fin.natAdd (k + k) t, Fin.natAdd (k + k) t') ≤ q₃ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ measurableSet_offDiag_le _ _ _
    have h4 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ i j : Fin k,
          M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.castAdd k i)) ≤ q₁ + δ} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ i j : Fin k,
            M (Fin.castAdd k (Fin.natAdd k j), Fin.castAdd k (Fin.castAdd k i)) ≤ q₁ + δ} =
          ⋂ i : Fin k, ⋂ j : Fin k,
            {M | M (Fin.castAdd k (Fin.natAdd k j),
              Fin.castAdd k (Fin.castAdd k i)) ≤ q₁ + δ} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_offDiag_le _ _ _
    have h5 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ i t : Fin k,
          q₂ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.castAdd k i))} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ i t : Fin k,
            q₂ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.castAdd k i))} =
          ⋂ i : Fin k, ⋂ t : Fin k,
            {M | q₂ - δ ≤ M (Fin.natAdd (k + k) t,
              Fin.castAdd k (Fin.castAdd k i))} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_offDiag_ge _ _ _
    have h6 : MeasurableSet {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
        ∀ j t : Fin k,
          q₃ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.natAdd k j))} := by
      have heq : {M : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ |
          ∀ j t : Fin k,
            q₃ - δ ≤ M (Fin.natAdd (k + k) t, Fin.castAdd k (Fin.natAdd k j))} =
          ⋂ j : Fin k, ⋂ t : Fin k,
            {M | q₃ - δ ≤ M (Fin.natAdd (k + k) t,
              Fin.castAdd k (Fin.natAdd k j))} := by
        ext M; simp
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_offDiag_ge _ _ _
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hE₃_off : ∀ A A' : Fin ((k + k) + k) × Fin ((k + k) + k) → ℝ,
      (∀ a b : Fin ((k + k) + k), a ≠ b → A (a, b) = A' (a, b)) → (A ∈ E₃ ↔ A' ∈ E₃) := by
    intro A A' h
    have ne1 : ∀ i i' : Fin k, i ≠ i' →
        Fin.castAdd k (Fin.castAdd k i) ≠ Fin.castAdd k (Fin.castAdd k i') := fun i i' hij heq ↦
      hij (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
    have ne2 : ∀ j j' : Fin k, j ≠ j' →
        Fin.castAdd k (Fin.natAdd k j) ≠ Fin.castAdd k (Fin.natAdd k j') := fun j j' hij heq ↦
      hij (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
    have ne3 : ∀ t t' : Fin k, t ≠ t' →
        Fin.natAdd (k + k) t ≠ Fin.natAdd (k + k) t' := fun t t' hij heq ↦
      hij (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
    have ne4 : ∀ i j : Fin k,
        Fin.castAdd k (Fin.natAdd k j) ≠ Fin.castAdd k (Fin.castAdd k i) := fun i j heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    have ne5 : ∀ i t : Fin k,
        Fin.natAdd (k + k) t ≠ Fin.castAdd k (Fin.castAdd k i) := fun i t heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    have ne6 : ∀ j t : Fin k,
        Fin.natAdd (k + k) t ≠ Fin.castAdd k (Fin.natAdd k j) := fun j t heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp only [E₃, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨fun i i' hij ↦ by rw [← h _ _ (ne1 i i' hij)]; exact h1 i i' hij,
        fun j j' hjj' ↦ by rw [← h _ _ (ne2 j j' hjj')]; exact h2 j j' hjj',
        fun t t' htt' ↦ by rw [← h _ _ (ne3 t t' htt')]; exact h3 t t' htt',
        fun i j ↦ by rw [← h _ _ (ne4 i j)]; exact h4 i j,
        fun i t ↦ by rw [← h _ _ (ne5 i t)]; exact h5 i t,
        fun j t ↦ by rw [← h _ _ (ne6 j t)]; exact h6 j t⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨fun i i' hij ↦ by rw [h _ _ (ne1 i i' hij)]; exact h1 i i' hij,
        fun j j' hjj' ↦ by rw [h _ _ (ne2 j j' hjj')]; exact h2 j j' hjj',
        fun t t' htt' ↦ by rw [h _ _ (ne3 t t' htt')]; exact h3 t t' htt',
        fun i j ↦ by rw [h _ _ (ne4 i j)]; exact h4 i j,
        fun i t ↦ by rw [h _ _ (ne5 i t)]; exact h5 i t,
        fun j t ↦ by rw [h _ _ (ne6 j t)]; exact h6 j t⟩
  have hE₃_pos_ker : 0 < ((volume : Measure I).prod
      (Measure.pi fun _ : Fin ((k + k) + k) ↦ (volume : Measure I)))
      {p | (fun q : Fin ((k + k) + k) × Fin ((k + k) + k) ↦ r p.1 (p.2 q.1) (p.2 q.2)) ∈ E₃} := by
    refine lt_of_lt_of_le hclone3 (measure_mono ?_)
    intro p hp
    rcases hp with ⟨⟨hAA, hBB, hBA⟩, hγ, hCC⟩
    exact ⟨hAA, hBB, hCC, hBA, fun i t ↦ ((hγ t).1 i).1, fun j t ↦ ((hγ t).2 j).1⟩
  have hE₃_pos : 0 < (μ : Measure OverlapArray)
      {Q | (fun p : Fin ((k + k) + k) × Fin ((k + k) + k) ↦ overlapCoord p.1 p.2 Q) ∈ E₃} := by
    rw [hker ((k + k) + k) E₃ hE₃_meas hE₃_off]
    exact hE₃_pos_ker
  have hpsd_one : (μ : Measure OverlapArray) psdOverlapCone = 1 :=
    (isReplicaOverlapLaw_iff.mp hrep).2
  have hnonempty : ({Q : OverlapArray |
      (fun p : Fin ((k + k) + k) × Fin ((k + k) + k) ↦ overlapCoord p.1 p.2 Q) ∈ E₃} ∩
      psdOverlapCone).Nonempty := by
    by_contra hempty
    have hsub : {Q : OverlapArray |
        (fun p : Fin ((k + k) + k) × Fin ((k + k) + k) ↦ overlapCoord p.1 p.2 Q) ∈ E₃} ⊆
        psdOverlapConeᶜ := by
      intro Q hQ hpsdQ
      exact hempty ⟨Q, hQ, hpsdQ⟩
    have hcompl_zero : (μ : Measure OverlapArray) psdOverlapConeᶜ = 0 := by
      rw [prob_compl_eq_zero_iff isClosed_psdOverlapCone.measurableSet]
      exact hpsd_one
    exact hE₃_pos.ne' (measure_mono_null hsub hcompl_zero)
  obtain ⟨Q, hQE₃, hQpsd⟩ := hnonempty
  rcases hQE₃ with ⟨hAA, hBB, hCC, hBA, hAC, hBC⟩
  exact psd_three_block_contradiction hQpsd hq₁0 hq₁₂ hq₂₃ hq₃1 hδ0 hδ (Nat.succ_pos k') hk_cond
    (fun i i' hij ↦ by simpa only [Fin.val_castAdd] using hAA i i' hij)
    (fun j j' hjj' ↦ by simpa only [Fin.val_castAdd, Fin.val_natAdd] using hBB j j' hjj')
    (fun t t' htt' ↦ by simpa only [Fin.val_natAdd] using hCC t t' htt')
    (fun i j ↦ by simpa only [Fin.val_castAdd, Fin.val_natAdd] using hBA i j)
    (fun i t ↦ by simpa only [Fin.val_castAdd, Fin.val_natAdd] using hAC i t)
    (fun j t ↦ by simpa only [Fin.val_castAdd, Fin.val_natAdd] using hBC j t)

private lemma exists_rat_box_of_ordered {x₁ x₂ x₃ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ ≤ x₃) (hx₃ : x₃ ≤ 1) :
    ∃ (q₁ q₂ q₃ δ : ℚ),
      0 ≤ (q₁ : ℝ) ∧ (q₁ : ℝ) < (q₂ : ℝ) ∧ (q₂ : ℝ) ≤ (q₃ : ℝ) ∧ (q₃ : ℝ) ≤ 1 ∧
      0 < (δ : ℝ) ∧ 18 * (δ : ℝ) < ((q₂ : ℝ) - (q₁ : ℝ)) ^ 2 ∧
      |x₁ - (q₁ : ℝ)| ≤ (δ : ℝ) ∧ |x₂ - (q₂ : ℝ)| ≤ (δ : ℝ) ∧ |x₃ - (q₃ : ℝ)| ≤ (δ : ℝ) := by
  let Δ : ℝ := x₂ - x₁
  have hΔ : 0 < Δ := sub_pos.mpr hx₁₂
  let bound : ℝ := min (Δ / 8) (Δ ^ 2 / 72)
  have hbound : 0 < bound := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ0, hδ_lt⟩ := exists_rat_btwn hbound
  have hδ_pos : 0 < (δ : ℝ) := by linarith
  have hδ1 : (δ : ℝ) < Δ / 8 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ2 : (δ : ℝ) < Δ ^ 2 / 72 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show x₁ < x₁ + (δ : ℝ) by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x₂ - (δ : ℝ) < x₂ by linarith)
  have hq_gap : Δ / 2 < (q₂ : ℝ) - (q₁ : ℝ) := by linarith
  have hq₁₂ : (q₁ : ℝ) < (q₂ : ℝ) := by linarith
  have hsq : 18 * (δ : ℝ) < ((q₂ : ℝ) - (q₁ : ℝ)) ^ 2 := by
    have h1 : (Δ / 2) ^ 2 < ((q₂ : ℝ) - (q₁ : ℝ)) ^ 2 := by nlinarith
    have h2 : 18 * (δ : ℝ) < (Δ / 2) ^ 2 := by linarith
    exact lt_trans h2 h1
  by_cases hx3_eq : x₃ = 1
  · refine ⟨q₁, q₂, 1, δ, by linarith, hq₁₂, by push_cast; linarith, by norm_num, hδ_pos, hsq,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [hx3_eq, Rat.cast_one, sub_self, abs_zero]
    exact hδ_pos.le
  · have hx3_lt : x₃ < 1 := lt_of_le_of_ne hx₃ hx3_eq
    have hmin_gt : x₃ < min 1 (x₃ + (δ : ℝ)) := lt_min hx3_lt (by linarith)
    obtain ⟨q₃, hq₃_lo, hq₃_hi⟩ := exists_rat_btwn hmin_gt
    have hq₃_1 : (q₃ : ℝ) ≤ 1 := (lt_of_lt_of_le hq₃_hi (min_le_left _ _)).le
    have hq₃_hi' : (q₃ : ℝ) < x₃ + (δ : ℝ) := lt_of_lt_of_le hq₃_hi (min_le_right _ _)
    refine ⟨q₁, q₂, q₃, δ, by linarith, hq₁₂, by linarith, hq₃_1, hδ_pos, hsq,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma finite_support_swap_01 : {k : ℕ | Equiv.swap 0 1 k ≠ k}.Finite :=
  ({0, 1} : Finset ℕ).finite_toSet.subset fun k hk ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hk (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

/-- **Panchenko Ultrametricity** (support part): every exchangeable replica overlap law satisfying
the Ghirlanda–Guerra identities has ultrametric overlap support `HasUltrametricSupport μ`. -/
theorem hasUltrametricSupport_of_replica_gg (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ) :
    HasUltrametricSupport μ := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  obtain ⟨hexch, hpsd⟩ := isReplicaOverlapLaw_iff.mp hrep
  have hnonneg : ∀ᵐ Q ∂μ0, 0 ≤ overlapCoord 0 1 Q :=
    ae_nonneg_overlapCoord_zero_one μ hrep hgg
  have hae_psd : ∀ᵐ Q ∂μ0, Q ∈ psdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_psdOverlapCone.measurableSet).mpr hpsd
  let Bad : Set OverlapArray :=
    {Q | 0 ≤ overlapCoord 0 1 Q ∧ overlapCoord 0 1 Q < overlapCoord 0 2 Q ∧
      overlapCoord 0 2 Q ≤ overlapCoord 1 2 Q}
  have hBad_zero : μ0 Bad = 0 := by
    let I_idx := {p : ℚ × ℚ × ℚ × ℚ //
      0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ (p.2.2.1 : ℝ) ∧
        (p.2.2.1 : ℝ) ≤ 1 ∧ 0 < (p.2.2.2 : ℝ) ∧
        18 * (p.2.2.2 : ℝ) < ((p.2.1 : ℝ) - (p.1 : ℝ)) ^ 2}
    have hsub : Bad ⊆ ⋃ s : I_idx, {Q : OverlapArray |
        |overlapCoord 0 1 Q - (s.val.1 : ℝ)| ≤ (s.val.2.2.2 : ℝ) ∧
        |overlapCoord 0 2 Q - (s.val.2.1 : ℝ)| ≤ (s.val.2.2.2 : ℝ) ∧
        |overlapCoord 1 2 Q - (s.val.2.2.1 : ℝ)| ≤ (s.val.2.2.2 : ℝ)} := by
      intro Q hQ
      have h12_le : overlapCoord 1 2 Q ≤ 1 := by
        rw [overlapCoord_apply]; exact (Q (1, 2)).property.2
      obtain ⟨q₁, q₂, q₃, δ, h1, h2, h3, h4, h5, h6, hb1, hb2, hb3⟩ :=
        exists_rat_box_of_ordered hQ.1 hQ.2.1 hQ.2.2 h12_le
      exact mem_iUnion.mpr ⟨⟨(q₁, q₂, q₃, δ), h1, h2, h3, h4, h5, h6⟩, hb1, hb2, hb3⟩
    refine measure_mono_null hsub (measure_iUnion_null fun s ↦ ?_)
    exact nonultrametric_box_measure_zero μ hrep hgg s.property.1 s.property.2.1 s.property.2.2.1
        s.property.2.2.2.1
      s.property.2.2.2.2.1 s.property.2.2.2.2.2
  have hBad_meas : MeasurableSet Bad :=
    (measurableSet_le measurable_const (measurable_overlapCoord 0 1)).inter
      ((measurableSet_lt (measurable_overlapCoord 0 1) (measurable_overlapCoord 0 2)).inter
        (measurableSet_le (measurable_overlapCoord 0 2) (measurable_overlapCoord 1 2)))
  let A : Set OverlapArray :=
    {Q | overlapCoord 0 1 Q < overlapCoord 0 2 Q ∧ overlapCoord 0 2 Q ≤ overlapCoord 1 2 Q}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt (measurable_overlapCoord 0 1) (measurable_overlapCoord 0 2)).inter
      (measurableSet_le (measurable_overlapCoord 0 2) (measurable_overlapCoord 1 2))
  have hA_zero : μ0 A = 0 := by
    have hsub : A ⊆ Bad ∪ {Q | ¬ 0 ≤ overlapCoord 0 1 Q} := by
      intro Q hQ
      by_cases h0 : 0 ≤ overlapCoord 0 1 Q
      · exact Or.inl ⟨h0, hQ.1, hQ.2⟩
      · exact Or.inr h0
    refine measure_mono_null hsub (measure_union_null hBad_zero (ae_iff.mp hnonneg))
  let τ : Equiv.Perm ℕ := Equiv.swap 0 1
  have hmapτ : μ0.map (permOverlap τ) = μ0 := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure
        ((isWeaklyExchangeable_iff.mp hexch) τ finite_support_swap_01)
  have hA_swap_zero : μ0 (permOverlap τ ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (measurable_permOverlap τ) hA_meas, hmapτ]
    exact hA_zero
  rw [hasUltrametricSupport_iff, ← prob_compl_eq_zero_iff isClosed_ultrametricSet012.measurableSet]
  have hsub_compl : ultrametricSet012ᶜ ⊆ A ∪ (permOverlap τ ⁻¹' A) ∪ psdOverlapConeᶜ := by
    intro Q hQ
    by_cases hQp : Q ∈ psdOverlapCone
    · have hlt : overlapCoord 0 1 Q < min (overlapCoord 0 2 Q) (overlapCoord 1 2 Q) := by
        rw [mem_compl_iff, mem_ultrametricSet012_iff] at hQ
        have hnot : ¬ min (Q (0, 2) : ℝ) (Q (1, 2) : ℝ) ≤ (Q (0, 1) : ℝ) := hQ
        simpa [overlapCoord_apply] using lt_of_not_ge hnot
      have hlt1 : overlapCoord 0 1 Q < overlapCoord 0 2 Q := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt2 : overlapCoord 0 1 Q < overlapCoord 1 2 Q := lt_of_lt_of_le hlt (min_le_right _ _)
      by_cases hle : overlapCoord 0 2 Q ≤ overlapCoord 1 2 Q
      · exact Or.inl (Or.inl ⟨hlt1, hle⟩)
      · have hle' : overlapCoord 1 2 Q ≤ overlapCoord 0 2 Q := le_of_not_ge hle
        have hsym01 : Q (1, 0) = Q (0, 1) := (mem_psdOverlapCone_iff.mp hQp).1 1 0
        refine Or.inl (Or.inr ?_)
        change overlapCoord 0 1 (permOverlap τ Q) < overlapCoord 0 2 (permOverlap τ Q) ∧
          overlapCoord 0 2 (permOverlap τ Q) ≤ overlapCoord 1 2 (permOverlap τ Q)
        simp only [overlapCoord_apply, permOverlap_apply, τ, Equiv.swap_apply_left,
          Equiv.swap_apply_right, show Equiv.swap 0 1 2 = 2 by decide, hsym01]
        simpa only [overlapCoord_apply] using And.intro hlt2 hle'
    · exact Or.inr hQp
  have hpsd_compl_zero : μ0 psdOverlapConeᶜ = 0 := by
    rw [prob_compl_eq_zero_iff isClosed_psdOverlapCone.measurableSet]
    exact hpsd
  exact measure_mono_null hsub_compl
    (measure_union_null (measure_union_null hA_zero hA_swap_zero) hpsd_compl_zero)

end ProbabilityTheory
