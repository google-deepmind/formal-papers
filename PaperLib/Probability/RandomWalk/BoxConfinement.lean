module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.PolyaDimension

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Product.Basic

/-!
# Box Confinement Lower Bounds and Two-Replica Collision Estimates for Lattice Walks

We develop exit times, unconditional diffusive box-confinement lower bounds, and two-replica
collision exponential moment estimates for `latticeWalk d` on `Fin d → ℤ`.

## Main declarations

- `TauCeti.Probability.boxExitTime`, `TauCeti.Probability.displacementExitTime`: box and
  displacement exit times.
- `TauCeti.Probability.latticeWalk_markovChainLaw_map_add`,
  `TauCeti.Probability.latticeWalk_markovChainLaw_map_flipCoords`: translation and coordinate
  sign-flip invariances of `markovChainLaw (Measure.dirac x) (latticeWalk d)`.
- `TauCeti.Probability.latticeWalk_kolmogorov_max_ineq`: Kolmogorov `L²` maximal tail bound.
- `TauCeti.Probability.latticeWalk_boxConfinement_lower`,
  `TauCeti.Probability.latticeWalk_displacementConfinement_lower`: unconditional exponential lower
  bounds `exp (-c * n / R ^ 2)` on box and displacement confinement probabilities.
- `TauCeti.Probability.twoReplicaWalkMeasure`, `TauCeti.Probability.latticeCollisionProb`,
  `TauCeti.Probability.latticeReplicaMoment`, `TauCeti.Probability.latticeReplicaMoment_le_inv_sub`:
  independent two-replica path measure, collision probabilities, and first-collision renewal bound.
- `TauCeti.Probability.exists_pos_latticeReplicaMoment_three_uniform_bound`: `d = 3` witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set Combinatorics.Grid
open scoped ENNReal NNReal Finset

namespace TauCeti.Probability

/-! ### Box Exit Times and Displacement Exit Times -/

section ExitTimes

private lemma measurable_enat_of_le {α : Type*} [MeasurableSpace α] (f : α → ℕ∞)
    (hf : ∀ n : ℕ, MeasurableSet {a | (n : ℕ∞) ≤ f a}) : Measurable f := by
  rw [ENat.measurable_iff]; intro n
  rw [show f ⁻¹' {(n : ℕ∞)} = {a | (n : ℕ∞) ≤ f a} ∩ {a | ((n + 1 : ℕ) : ℕ∞) ≤ f a}ᶜ by
    ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    cases h : f a with | top => simp | coe m => norm_cast; omega]
  exact (hf n).inter (hf (n + 1)).compl

/-- First exit time of `ω : ℕ → V` from `B : Set V`, valued in `ℕ∞`,
via `Function.hittingAfter` of `Bᶜ`. -/
def boxExitTime {V : Type*} (B : Set V) (ω : ℕ → V) : ℕ∞ :=
  Function.hittingAfter ω Bᶜ 0

/-- Definitional expansion of `boxExitTime`. -/
theorem boxExitTime_def {V : Type*} (B : Set V) (ω : ℕ → V) :
    boxExitTime B ω = (Function.hittingAfter ω Bᶜ 0 : ℕ∞) := (rfl)

/-- Characterization of `boxExitTime B ω ≤ n`: some time `k ≤ n` leaves `B`. -/
@[simp, grind =]
theorem boxExitTime_le_iff {V : Type*} (B : Set V) (ω : ℕ → V) (n : ℕ) :
    boxExitTime B ω ≤ n ↔ ∃ k ≤ n, ω k ∉ B := by
  simpa only [Set.mem_Icc, zero_le, true_and, Set.mem_compl_iff] using
    (show (boxExitTime B ω ≤ n) ↔ _ from
      Function.hittingAfter_le_iff (f := ω) (A := Bᶜ) (t₀ := 0) (t := n))

/-- Characterization of `boxExitTime B ω < n`: some time `k < n` leaves `B`. -/
@[simp, grind =]
theorem boxExitTime_lt_iff {V : Type*} (B : Set V) (ω : ℕ → V) (n : ℕ) :
    boxExitTime B ω < n ↔ ∃ k < n, ω k ∉ B := by
  simpa only [Set.mem_Ico, zero_le, true_and, Set.mem_compl_iff] using
    (show (boxExitTime B ω < n) ↔ _ from
      Function.hittingAfter_lt_iff (f := ω) (A := Bᶜ) (t₀ := 0) (t := n))

/-- Characterization of `(n : ℕ∞) ≤ boxExitTime B ω`: `ω` remains in `B` for all `k < n`. -/
@[simp, grind =]
theorem le_boxExitTime_iff {V : Type*} (B : Set V) (ω : ℕ → V) (n : ℕ) :
    (n : ℕ∞) ≤ boxExitTime B ω ↔ ∀ k < n, ω k ∈ B := by
  rw [← not_lt, boxExitTime_lt_iff]; push Not; rfl

/-- Characterization of `(n : ℕ∞) < boxExitTime B ω`: `ω` remains in `B` for all `k ≤ n`. -/
@[simp, grind =]
theorem lt_boxExitTime_iff {V : Type*} (B : Set V) (ω : ℕ → V) (n : ℕ) :
    (n : ℕ∞) < boxExitTime B ω ↔ ∀ k ≤ n, ω k ∈ B := by
  rw [← not_le, boxExitTime_le_iff]; push Not; rfl

/-- `boxExitTime B ω = ⊤` iff `ω` stays inside `B` at every time `k : ℕ`. -/
@[simp, grind =]
theorem boxExitTime_eq_top_iff {V : Type*} (B : Set V) (ω : ℕ → V) :
    boxExitTime B ω = ⊤ ↔ ∀ k : ℕ, ω k ∈ B := by
  simpa only [zero_le, true_implies, Set.mem_compl_iff, not_not] using
    (show (boxExitTime B ω = ⊤) ↔ _ from
      Function.hittingAfter_eq_top_iff (f := ω) (A := Bᶜ) (t₀ := 0))

/-- Monotonicity of `boxExitTime` with respect to set inclusion `B₁ ⊆ B₂`. -/
theorem boxExitTime_mono {V : Type*} {B₁ B₂ : Set V} (h : B₁ ⊆ B₂) (ω : ℕ → V) :
    boxExitTime B₁ ω ≤ boxExitTime B₂ ω :=
  Function.hittingAfter_set_antitone ω 0 (Set.compl_subset_compl.mpr h)

/-- Measurability of `{ω | (n : ℕ∞) ≤ boxExitTime B ω}` for a measurable subset `B`. -/
theorem measurableSet_le_boxExitTime {V : Type*} [MeasurableSpace V] {B : Set V}
    (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet {ω : ℕ → V | (n : ℕ∞) ≤ boxExitTime B ω} := by
  rw [show {ω : ℕ → V | (n : ℕ∞) ≤ boxExitTime B ω} =
      ⋂ k ∈ Finset.range n, (fun ω : ℕ → V ↦ ω k) ⁻¹' B by ext; simp]
  exact Finset.measurableSet_biInter _ fun k _ ↦ hB.preimage (measurable_pi_apply k)

/-- Measurability of `boxExitTime B` for any measurable subset `B : Set V`. -/
theorem measurable_boxExitTime {V : Type*} [MeasurableSpace V] {B : Set V}
    (hB : MeasurableSet B) : Measurable (boxExitTime B) :=
  measurable_enat_of_le (boxExitTime B) (measurableSet_le_boxExitTime hB)

/-- First time `ω : ℕ → (Fin d → ℤ)` has `ℓ_∞` displacement from `ω 0` strictly exceeding `L`. -/
def displacementExitTime (d : ℕ) (L : ℝ) (ω : ℕ → (Fin d → ℤ)) : ℕ∞ :=
  boxExitTime {y : Fin d → ℤ | (intLInfDist y (ω 0) : ℝ) ≤ L} ω

/-- Definitional expansion of `displacementExitTime`. -/
theorem displacementExitTime_def (d : ℕ) (L : ℝ) (ω : ℕ → (Fin d → ℤ)) :
    displacementExitTime d L ω =
      boxExitTime {y : Fin d → ℤ | (intLInfDist y (ω 0) : ℝ) ≤ L} ω := (rfl)

/-- Characterization of `(n : ℕ∞) ≤ displacementExitTime d L ω`. -/
@[simp, grind =]
theorem le_displacementExitTime_iff (d : ℕ) (L : ℝ) (ω : ℕ → (Fin d → ℤ)) (n : ℕ) :
    (n : ℕ∞) ≤ displacementExitTime d L ω ↔
      ∀ k < n, (intLInfDist (ω k) (ω 0) : ℝ) ≤ L := by
  rw [displacementExitTime_def, le_boxExitTime_iff]; rfl

/-- Characterization of `displacementExitTime d L ω < n`. -/
@[simp, grind =]
theorem displacementExitTime_lt_iff (d : ℕ) (L : ℝ) (ω : ℕ → (Fin d → ℤ)) (n : ℕ) :
    displacementExitTime d L ω < n ↔ ∃ k < n, L < (intLInfDist (ω k) (ω 0) : ℝ) := by
  rw [← not_le, le_displacementExitTime_iff]; push Not; rfl

/-- Monotonicity of `displacementExitTime` in the real radius `L`. -/
theorem displacementExitTime_mono {d : ℕ} {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) (ω : ℕ → (Fin d → ℤ)) :
    displacementExitTime d L₁ ω ≤ displacementExitTime d L₂ ω :=
  boxExitTime_mono (fun _ hy ↦ le_trans hy hL) ω

/-- Translation invariance of `displacementExitTime`. -/
@[simp]
theorem displacementExitTime_add_left (d : ℕ) (L : ℝ) (x : Fin d → ℤ) (ω : ℕ → (Fin d → ℤ)) :
    displacementExitTime d L (fun k ↦ x + ω k) = displacementExitTime d L ω := by
  have hle (u v : ℕ∞) (h : ∀ n : ℕ, (n : ℕ∞) ≤ u → (n : ℕ∞) ≤ v) : u ≤ v := by
    cases u with
    | top =>
      cases v with
      | top => exact le_rfl
      | coe m => exact absurd (h (m + 1) le_top) (by norm_cast; omega)
    | coe n => exact h n le_rfl
  exact le_antisymm (hle _ _ fun n hn ↦ by simpa using hn) (hle _ _ fun n hn ↦ by simpa using hn)

/-- For `ω 0 = x` and `R : ℕ`, `boxExitTime (intLInfBall x R) ω = displacementExitTime d R ω`. -/
theorem boxExitTime_intLInfBall_eq_displacementExitTime {d : ℕ} {x : Fin d → ℤ} {R : ℕ}
    {ω : ℕ → (Fin d → ℤ)} (h0 : ω 0 = x) :
    boxExitTime (intLInfBall x R : Set (Fin d → ℤ)) ω = displacementExitTime d (R : ℝ) ω := by
  rw [displacementExitTime_def]; congr 1; ext y
  simp only [Finset.mem_coe, mem_intLInfBall, Set.mem_ofPred_eq, h0, intLInfDist_comm x y]
  exact_mod_cast Iff.rfl

/-- Measurability of `{ω | (n : ℕ∞) ≤ displacementExitTime d L ω}`. -/
theorem measurableSet_le_displacementExitTime (d : ℕ) (L : ℝ) (n : ℕ) :
    MeasurableSet {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) ≤ displacementExitTime d L ω} := by
  rw [show {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) ≤ displacementExitTime d L ω} =
      ⋂ k ∈ Finset.range n, (fun ω : ℕ → (Fin d → ℤ) ↦ (ω k, ω 0)) ⁻¹'
        {p : (Fin d → ℤ) × (Fin d → ℤ) | (intLInfDist p.1 p.2 : ℝ) ≤ L} by ext; simp]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    MeasurableSet.of_discrete.preimage ((measurable_pi_apply k).prodMk (measurable_pi_apply 0))

/-- Measurability of `displacementExitTime d L`. -/
theorem measurable_displacementExitTime (d : ℕ) (L : ℝ) :
    Measurable (displacementExitTime d L) :=
  measurable_enat_of_le (displacementExitTime d L) (measurableSet_le_displacementExitTime d L)

end ExitTimes

/-! ### Path Symmetries of `latticeWalk d` -/

section PathSymmetries

/-- Coordinate sign-flip involution on `Fin d → ℤ` indexed by `σ : Fin d → Bool`. -/
def flipCoords {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ if σ i then -x i else x i

/-- Definitional expansion of `flipCoords`. -/
theorem flipCoords_def {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ) :
    flipCoords σ x = fun i ↦ if σ i then -x i else x i := (rfl)

/-- Coordinate evaluation of `flipCoords`. -/
@[simp, grind =]
theorem flipCoords_apply {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ) (i : Fin d) :
    flipCoords σ x i = if σ i then -x i else x i := (rfl)

/-- `flipCoords σ` fixes the origin `0`. -/
@[simp, grind =]
theorem flipCoords_zero {d : ℕ} (σ : Fin d → Bool) : flipCoords σ 0 = 0 := by
  ext i; cases h : σ i <;> simp [h]

/-- `flipCoords σ` is additive. -/
@[simp, grind =]
theorem flipCoords_add {d : ℕ} (σ : Fin d → Bool) (x y : Fin d → ℤ) :
    flipCoords σ (x + y) = flipCoords σ x + flipCoords σ y := by
  ext i; cases h : σ i <;> simp [h]; ring

/-- `flipCoords σ` is an involution. -/
@[simp, grind =]
theorem flipCoords_involutive {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ) :
    flipCoords σ (flipCoords σ x) = x := by
  ext i; cases h : σ i <;> simp [h]

/-- `flipCoords σ` preserves the `ℓ_∞` norm `intLInfNorm`. -/
@[simp, grind =]
theorem intLInfNorm_flipCoords {d : ℕ} (σ : Fin d → Bool) (x : Fin d → ℤ) :
    intLInfNorm (flipCoords σ x) = intLInfNorm x := by
  rw [intLInfNorm_def, intLInfNorm_def]
  exact Finset.sup_congr rfl fun i _ ↦ by cases h : σ i <;> simp [h]

private lemma latticeStepMeasure_map_flipCoords (d : ℕ) (σ : Fin d → Bool) :
    (latticeStepMeasure d).map (flipCoords σ) = latticeStepMeasure d := by
  let e : (Fin d × Bool) ≃ (Fin d × Bool) :=
    { toFun := fun p ↦ (p.1, xor (σ p.1) p.2), invFun := fun p ↦ (p.1, xor (σ p.1) p.2)
      left_inv := fun ⟨i, b⟩ ↦ by ext <;> [rfl; (cases h : σ i <;> cases b <;> simp [h])]
      right_inv := fun ⟨i, b⟩ ↦ by ext <;> [rfl; (cases h : σ i <;> cases b <;> simp [h])] }
  have hcomp : flipCoords σ ∘ latticeSignedBasis d = latticeSignedBasis d ∘ e := by
    ext ⟨i, b⟩ j; simp only [Function.comp_apply, flipCoords_apply, latticeSignedBasis_apply, e]
    by_cases hj : j = i
    · subst hj; cases h : σ j <;> cases b <;> simp [h]
    · cases σ j <;> simp [hj]
  rw [latticeStepMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcomp,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, uniformOn_univ, uniformOn_univ,
    Measure.count_apply (hs.preimage Measurable.of_discrete), Measure.count_apply hs]
  congr 1; rw [← e.image_symm_eq_preimage, e.symm.injective.encard_image]

/-- Translation invariance of the canonical path law of `latticeWalk d`. -/
theorem latticeWalk_markovChainLaw_map_add (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).map
        (fun ω n ↦ x + ω n) =
      markovChainLaw (Measure.dirac x) (latticeWalk d) := by
  have h := Measure.markovChainLaw_map_comp
    (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) (latticeWalk d)
    (f := fun y : Fin d → ℤ ↦ x + y) Measurable.of_discrete fun s ↦ by
      rw [latticeWalk_apply, latticeWalk_apply,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext z; simp [Function.comp_apply, add_assoc]
  simpa [Measure.map_dirac' (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ x + y))] using h

/-- Coordinate sign-flip invariance of the canonical path law of `latticeWalk d` started at `0`. -/
theorem latticeWalk_markovChainLaw_map_flipCoords (d : ℕ) [NeZero d] (σ : Fin d → Bool) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).map
        (fun ω n ↦ flipCoords σ (ω n)) =
      markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) := by
  have h := Measure.markovChainLaw_map_comp
    (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) (latticeWalk d)
    (f := flipCoords σ) Measurable.of_discrete fun s ↦ by
      rw [latticeWalk_apply, latticeWalk_apply,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        show flipCoords σ ∘ (fun z ↦ s + z) = (fun z ↦ flipCoords σ s + z) ∘ flipCoords σ by
          ext z i; simp only [Function.comp_apply, flipCoords_add],
        ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        latticeStepMeasure_map_flipCoords]
  simpa [Measure.map_dirac' (Measurable.of_discrete (f := flipCoords σ))] using h

end PathSymmetries

/-! ### Kolmogorov `L²` Maximal Inequality for `latticeWalk d`
-/

section KolmogorovMax

private lemma latticeWalk_coord_step_sq_integral (d : ℕ) [NeZero d] (i : Fin d)
    (x : Fin d → ℤ) :
    ∫ y, (y i : ℝ) ^ 2 ∂(latticeWalk d x) = (x i : ℝ) ^ 2 + 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [latticeWalk_apply_eq_sum, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦
      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))]
  simp only [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  have hterm (j : Fin d) :
      ((((x + (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) : ℤ) : ℝ) ^ 2 +
        ((((x - (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) : ℤ) : ℝ) ^ 2 =
        2 * (x i : ℝ) ^ 2 + if j = i then 2 else 0 := by
    by_cases hj : j = i
    · subst hj; simp [Pi.add_apply, Pi.sub_apply]; ring
    · simp [Pi.add_apply, Pi.sub_apply, hj, Ne.symm hj]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

private lemma latticeWalk_coord_sq_integrable_and_integral (d : ℕ) [NeZero d] (i : Fin d) (m : ℕ) :
    Integrable (fun ω : ℕ → (Fin d → ℤ) ↦ (ω m i : ℝ) ^ 2)
        (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) ∧
      ∫ ω, (ω m i : ℝ) ^ 2
        ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) = (m : ℝ) / (d : ℝ) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  induction m with
  | zero =>
    have h0 : (fun ω : ℕ → (Fin d → ℤ) ↦ (ω 0 i : ℝ) ^ 2) =ᵐ[P] 0 := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) (0 : Fin d → ℤ)]
        with ω hω; simp [hω]
    exact ⟨(integrable_zero _ _ _).congr h0.symm, by rw [integral_congr_ae h0]; simp⟩
  | succ m ih =>
    have hpair := markovChainLaw_map_pair_succ (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) m
    have hmp : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (ω m, ω (m + 1)) :=
      (measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))
    let f : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦ (p.2 i : ℝ) ^ 2
    have hint_cp : Integrable f ((P.map fun ω ↦ ω m) ⊗ₘ latticeWalk d) := by
      refine (Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun x ↦ by
          rw [latticeWalk_apply_eq_sum]
          exact (integrable_finsetSum_measure.mpr fun _ _ ↦
            (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
              (ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num)
                (Nat.cast_ne_zero.mpr (NeZero.ne d)))), ?_⟩
      simp_rw [show ∀ x : Fin d → ℤ, ∫ y, ‖f (x, y)‖ ∂(latticeWalk d x) =
          (x i : ℝ) ^ 2 + 1 / (d : ℝ) from fun x ↦ by
        simpa [f, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using
          latticeWalk_coord_step_sq_integral d i x]
      exact ((integrable_map_measure (g := fun x : Fin d → ℤ ↦ (x i : ℝ) ^ 2)
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply m).aemeasurable).mpr ih.1).add (integrable_const _)
    refine ⟨(integrable_map_measure (g := f) Measurable.of_discrete.aestronglyMeasurable
      hmp.aemeasurable).mp (hpair ▸ hint_cp), ?_⟩
    rw [(integral_map (f := f) hmp.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm,
      hpair, Measure.integral_compProd hint_cp]
    simp_rw [f, latticeWalk_coord_step_sq_integral]
    rw [integral_map (measurable_pi_apply m).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_add ih.1 (integrable_const _), integral_const, ih.2]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, Nat.cast_add, Nat.cast_one]
    ring

private lemma latticeWalk_coord_setIntegral_le (d : ℕ) [NeZero d] (i : Fin d) (k : ℕ)
    {A : Set (ℕ → (Fin d → ℤ))} (hA : MeasurableSet[Filtration.piLE k] A) (m : ℕ) (hkm : k ≤ m) :
    ∫ ω in A, (ω k i : ℝ) ^ 2 ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) ≤
      ∫ ω in A, (ω m i : ℝ) ^ 2
        ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
    refine ih.trans ?_
    have hA' : MeasurableSet[Filtration.piLE (k + r)] A :=
      Filtration.piLE.mono (Nat.le_add_right k r) _ hA
    rw [Filtration.piLE_eq_comap_prefix] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    let n := k + r
    have hpre : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ fun j : Fin (n + 1) ↦ ω j.val := by fun_prop
    have hpm : Measurable fun ω : ℕ → (Fin d → ℤ) ↦
        ((fun j : Fin (n + 1) ↦ ω j.val), ω (n + 1)) := hpre.prodMk (measurable_pi_apply (n + 1))
    have hcomp := markovChainLaw_map_prefix_succ_eq_compProd
      (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) n
    let g2 : (Fin (n + 1) → Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦ (p.2 i : ℝ) ^ 2
    let g1 : (Fin (n + 1) → Fin d → ℤ) → ℝ := fun w ↦ (w (Fin.last n) i : ℝ) ^ 2
    have hint_n1 : Integrable g2
        ((P.map fun ω (j : Fin (n + 1)) ↦ ω j.val) ⊗ₘ
          (latticeWalk d).comap (fun w : Fin (n + 1) → Fin d → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply _)) := by
      rw [← hcomp]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hpm.aemeasurable).mpr (latticeWalk_coord_sq_integrable_and_integral d i (n + 1)).1
    have hmap := setIntegral_map (f := g2) (hB.prod MeasurableSet.univ)
      (by rw [hcomp]; exact hint_n1.1) hpm.aemeasurable
    rw [show (fun ω : ℕ → (Fin d → ℤ) ↦ ((fun j : Fin (n + 1) ↦ ω j.val), ω (n + 1))) ⁻¹'
        (B ×ˢ Set.univ) = (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B by ext; simp] at hmap
    have hlhs : ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B, (ω n i : ℝ) ^ 2 ∂P =
        ∫ w in B, g1 w ∂(P.map fun ω (j : Fin (n + 1)) ↦ ω j.val) :=
      (setIntegral_map (f := g1) hB Measurable.of_discrete.aestronglyMeasurable
        hpre.aemeasurable).symm
    have hrhs : ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B, (ω (n + 1) i : ℝ) ^ 2 ∂P =
        ∫ w in B, ∫ y, (y i : ℝ) ^ 2 ∂(latticeWalk d (w (Fin.last n)))
          ∂(P.map fun ω (j : Fin (n + 1)) ↦ ω j.val) := by
      rw [← hmap, hcomp, Measure.setIntegral_compProd hB MeasurableSet.univ hint_n1.integrableOn]
      simp [g2, Kernel.comap_apply]
    change ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B, (ω n i : ℝ) ^ 2 ∂P ≤
      ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.val) ⁻¹' B, (ω (n + 1) i : ℝ) ^ 2 ∂P
    rw [hlhs, hrhs]
    refine setIntegral_mono_on
      ((integrable_map_measure (g := g1) Measurable.of_discrete.aestronglyMeasurable
        hpre.aemeasurable).mpr (latticeWalk_coord_sq_integrable_and_integral d i n).1).integrableOn
      (by simpa [g2, Kernel.comap_apply] using hint_n1.integral_compProd.integrableOn (s := B))
      hB fun w _ ↦ by
        dsimp [g1]; rw [latticeWalk_coord_step_sq_integral]
        linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity]

private lemma latticeWalk_coord_kolmogorov_max_ineq (d : ℕ) [NeZero d] (i : Fin d) (m : ℕ)
    {t : ℝ} (ht : 0 < t) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
        {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|} ≤ (m : ℝ) / ((d : ℝ) * t ^ 2) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let A (k : ℕ) : Set (ℕ → (Fin d → ℤ)) := {ω | t < |(ω k i : ℝ)| ∧ ∀ j < k, |(ω j i : ℝ)| ≤ t}
  have hA_piLE (k : ℕ) : MeasurableSet[Filtration.piLE k] (A k) := by
    rw [Filtration.piLE_eq_comap_prefix]
    refine ⟨{w : Fin (k + 1) → Fin d → ℤ |
      t < |(w (Fin.last k) i : ℝ)| ∧ ∀ j : Fin (k + 1), j.val < k → |(w j i : ℝ)| ≤ t},
      MeasurableSet.of_discrete, ?_⟩
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, A]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, by omega⟩ hj⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 j.val hj⟩⟩
  have hA_meas (k : ℕ) : MeasurableSet (A k) := Filtration.le _ k _ (hA_piLE k)
  have hdisj : PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) A := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.1, h2.2 k₁ hlt]
    · linarith [h2.1, h1.2 k₂ hgt]
  have hunion : {ω : ℕ → (Fin d → ℤ) | ∃ k ≤ m, t < |(ω k i : ℝ)|} =
      ⋃ k ∈ Finset.range (m + 1), A k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hex ↦ by classical
      have hspec := Nat.find_spec hex
      refine ⟨Nat.find hex, hspec.1, hspec.2, fun j hj ↦ ?_⟩
      by_contra hlt; push Not at hlt; exact Nat.find_min hex hj ⟨le_trans hj.le hspec.1, hlt⟩,
      fun ⟨k, hkm, hk, _⟩ ↦ ⟨k, hkm, hk⟩⟩
  have htotal : t ^ 2 * P.real {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|} ≤ (m : ℝ) / (d : ℝ) :=
    calc t ^ 2 * P.real {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|}
        = ∑ k ∈ Finset.range (m + 1), t ^ 2 * P.real (A k) := by
          rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦ hA_meas k, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∫ ω in A k, (ω m i : ℝ) ^ 2 ∂P :=
          Finset.sum_le_sum fun k hk ↦
            calc t ^ 2 * P.real (A k)
                = ∫ _ in A k, t ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ ∫ ω in A k, (ω k i : ℝ) ^ 2 ∂P :=
                  setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                    (latticeWalk_coord_sq_integrable_and_integral d i k).1.integrableOn (hA_meas k)
                    fun ω hω ↦ by
                      rw [← sq_abs (ω k i : ℝ)]; exact sq_le_sq' (by linarith [hω.1]) hω.1.le
              _ ≤ ∫ ω in A k, (ω m i : ℝ) ^ 2 ∂P :=
                  latticeWalk_coord_setIntegral_le d i k (hA_piLE k) m
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ∫ ω in (⋃ k ∈ Finset.range (m + 1), A k), (ω m i : ℝ) ^ 2 ∂P := by
          rw [integral_biUnion_finset _ (fun k _ ↦ hA_meas k) hdisj
            (fun k _ ↦ (latticeWalk_coord_sq_integrable_and_integral d i m).1.integrableOn)]
      _ ≤ ∫ ω, (ω m i : ℝ) ^ 2 ∂P :=
          setIntegral_le_integral (latticeWalk_coord_sq_integrable_and_integral d i m).1
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = (m : ℝ) / (d : ℝ) := (latticeWalk_coord_sq_integrable_and_integral d i m).2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [le_div_iff₀ (mul_pos hd_pos (sq_pos_of_pos ht))]
  have hmul := mul_le_mul_of_nonneg_left htotal hd_pos.le
  rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul; linarith

/-- **Kolmogorov `L²` maximal inequality for `latticeWalk d`**: for every dimension `d ≥ 1`,
horizon `m : ℕ`, and threshold `t > 0`, `P_0(∃ k ≤ m, t < ‖ω k‖_∞) ≤ m / t ^ 2`. -/
theorem latticeWalk_kolmogorov_max_ineq (d : ℕ) [NeZero d] (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
        {ω | ∃ k ≤ m, t < (intLInfNorm (ω k) : ℝ)} ≤ (m : ℝ) / t ^ 2 := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  have hsub : {ω : ℕ → (Fin d → ℤ) | ∃ k ≤ m, t < (intLInfNorm (ω k) : ℝ)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|} := by
    intro ω ⟨k, hkm, hlt⟩
    obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (Nat.pos_of_ne_zero (NeZero.ne d)) (ω k)
    refine Set.mem_biUnion (Finset.mem_univ i) ⟨k, hkm, ?_⟩
    rwa [show |(ω k i : ℝ)| = (intLInfNorm (ω k) : ℝ) by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hi, Int.cast_natCast]]
  calc P.real {ω | ∃ k ≤ m, t < (intLInfNorm (ω k) : ℝ)}
      ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin d, P.real {ω | ∃ k ≤ m, t < |(ω k i : ℝ)|} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _i : Fin d, (m : ℝ) / ((d : ℝ) * t ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ latticeWalk_coord_kolmogorov_max_ineq d i m ht
    _ = (m : ℝ) / t ^ 2 := by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end KolmogorovMax

/-! ### Unconditional Exponential Lower Bound on Box Confinement
-/

section BoxConfinement

private def stayBox (d R m : ℕ) : Set (ℕ → (Fin d → ℤ)) :=
  {ω | (∀ k ≤ m, ω k ∈ intLInfBall (0 : Fin d → ℤ) R) ∧
    ω m ∈ intLInfBall (0 : Fin d → ℤ) (R / 2)}

private lemma measurableSet_ballPrefix (d R m : ℕ) :
    MeasurableSet {ω : ℕ → (Fin d → ℤ) | ∀ k ≤ m, intLInfNorm (ω k) ≤ R} := by
  rw [show {ω : ℕ → (Fin d → ℤ) | ∀ k ≤ m, intLInfNorm (ω k) ≤ R} =
      ⋂ k ∈ Finset.range (m + 1),
        (fun ω : ℕ → (Fin d → ℤ) ↦ ω k) ⁻¹' {y | intLInfNorm y ≤ R} by ext; simp]
  exact Finset.measurableSet_biInter _ fun k _ ↦
    MeasurableSet.of_discrete.preimage (measurable_pi_apply k)

private lemma measurableSet_stayBox (d R m : ℕ) : MeasurableSet (stayBox d R m) := by
  rw [show stayBox d R m = {ω | ∀ k ≤ m, intLInfNorm (ω k) ≤ R} ∩
      ((fun ω : ℕ → (Fin d → ℤ) ↦ ω m) ⁻¹' (intLInfBall (0 : Fin d → ℤ) (R / 2) : Set _)) by
        ext; simp [stayBox, mem_intLInfBall]]
  exact (measurableSet_ballPrefix d R m).inter
    (MeasurableSet.of_discrete.preimage (measurable_pi_apply m))

private lemma one_sub_ge_exp_neg_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 ≤ Real.exp (2 * u) * (1 - u) := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 + 2 * u ≤ Real.exp (2 * u) by linarith [Real.add_one_le_exp (2 * u)])
      (show 0 ≤ 1 - u by linarith)]
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  have hpos := Real.exp_pos (2 * u)
  calc (Real.exp (2 * u))⁻¹ ≤ (Real.exp (2 * u))⁻¹ * (Real.exp (2 * u) * (1 - u)) := by
        simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = 1 - u := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma latticeWalk_orthant_confinement_step (d : ℕ) [NeZero d] {R m : ℕ}
    (hP : (1 / 2 : ℝ) ≤ (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
        {ω | ∀ k ≤ m, intLInfNorm (ω k) ≤ R / 4})
    {x : Fin d → ℤ} (hx : x ∈ intLInfBall (0 : Fin d → ℤ) (R / 2)) :
    ((2 : ℝ) ^ (d + 1))⁻¹ ≤
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (stayBox d R m) := by
  let P0 := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let E : Set (ℕ → (Fin d → ℤ)) := {ω | ∀ k ≤ m, intLInfNorm (ω k) ≤ R / 4}
  let Q (σ : Fin d → Bool) : Set (ℕ → (Fin d → ℤ)) :=
    (fun ω : ℕ → (Fin d → ℤ) ↦ ω m) ⁻¹' {y | ∀ i : Fin d, if σ i then y i ≤ 0 else 0 ≤ y i}
  let s : Fin d → Bool := fun i ↦ decide (0 < x i)
  have hflip_eq (σ : Fin d → Bool) : P0.real (E ∩ Q σ) = P0.real (E ∩ Q s) := by
    let τ : Fin d → Bool := fun i ↦ xor (σ i) (s i)
    have hpre : (fun ω n ↦ flipCoords τ (ω n)) ⁻¹' (E ∩ Q σ) = E ∩ Q s := by
      ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E, Q,
        intLInfNorm_flipCoords, flipCoords_apply, τ]
      exact and_congr Iff.rfl (forall_congr' fun i ↦ by cases σ i <;> cases s i <;> simp)
    have hmf : Measurable fun (ω : ℕ → (Fin d → ℤ)) (n : ℕ) ↦ flipCoords τ (ω n) :=
      measurable_pi_iff.mpr fun n ↦
        (Measurable.of_discrete (f := flipCoords τ)).comp (measurable_pi_apply n)
    calc P0.real (E ∩ Q σ)
        = (P0.map (fun ω n ↦ flipCoords τ (ω n))).real (E ∩ Q σ) := by
          rw [latticeWalk_markovChainLaw_map_flipCoords d τ]
      _ = P0.real ((fun ω n ↦ flipCoords τ (ω n)) ⁻¹' (E ∩ Q σ)) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hmf
            ((measurableSet_ballPrefix d (R / 4) m).inter
              (MeasurableSet.of_discrete.preimage (measurable_pi_apply m)))]
      _ = P0.real (E ∩ Q s) := by rw [hpre]
  have hQs_ge : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ P0.real (E ∩ Q s) := by
    have hcover : E ⊆ ⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), (E ∩ Q σ) := fun ω hω ↦
      Set.mem_biUnion (Finset.mem_univ (fun i ↦ decide (ω m i ≤ 0))) ⟨hω, fun i ↦ by
        by_cases h : ω m i ≤ 0
        · simp [h]
        · simp [h]; omega⟩
    have hsum_ge : P0.real E ≤ ∑ σ : Fin d → Bool, P0.real (E ∩ Q σ) :=
      (measureReal_mono hcover (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le (μ := P0) Finset.univ _)
    simp_rw [hflip_eq] at hsum_ge
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_ge
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [pow_succ', mul_inv]
    nlinarith [hP.trans hsum_ge, inv_mul_cancel₀ h2d.ne', inv_pos.mpr h2d]
  have hsub : E ∩ Q s ⊆ (fun ω n ↦ x + ω n) ⁻¹' (stayBox d R m) := by
    intro ω ⟨hE, hQ⟩
    simp only [Set.mem_preimage, stayBox, Set.mem_ofPred_eq, mem_intLInfBall, intLInfDist_zero_left]
    have hx_norm : intLInfNorm x ≤ R / 2 := by simpa [mem_intLInfBall] using hx
    refine ⟨fun k hkm ↦ (intLInfNorm_add_le x (ω k)).trans
      ((Nat.add_le_add hx_norm (hE k hkm)).trans (by omega)), intLInfNorm_le_iff.mpr fun i ↦ ?_⟩
    have hxi := (natAbs_le_intLInfNorm x i).trans hx_norm
    have hwi := (natAbs_le_intLInfNorm (ω m) i).trans (hE m le_rfl)
    have hqi := hQ i
    by_cases hpos : 0 < x i <;> simp only [s, hpos, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hqi <;> simp only [Pi.add_apply] <;> omega
  have hma : Measurable fun (ω : ℕ → (Fin d → ℤ)) (n : ℕ) ↦ x + ω n :=
    measurable_pi_iff.mpr fun n ↦
      (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ x + y)).comp (measurable_pi_apply n)
  calc ((2 : ℝ) ^ (d + 1))⁻¹ ≤ P0.real (E ∩ Q s) := hQs_ge
    _ ≤ P0.real ((fun ω n ↦ x + ω n) ⁻¹' (stayBox d R m)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (stayBox d R m) := by
        rw [measureReal_def, measureReal_def, ← latticeWalk_markovChainLaw_map_add d x,
          Measure.map_apply hma (measurableSet_stayBox d R m)]

private lemma latticeWalk_epoch_markov_iter (d : ℕ) [NeZero d] {R m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hstep : ∀ x ∈ intLInfBall (0 : Fin d → ℤ) (R / 2),
      p ≤ (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (stayBox d R m)) (q : ℕ) :
    ∀ x ∈ intLInfBall (0 : Fin d → ℤ) (R / 2),
      p ^ q ≤ (markovChainLaw (Measure.dirac x) (latticeWalk d)).real (stayBox d R (q * m)) := by
  induction q with
  | zero =>
    intro x hx
    let Px := markovChainLaw (Measure.dirac x) (latticeWalk d)
    have hset : (stayBox d R (0 * m) : Set _) =ᵐ[Px] Set.univ := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x] with ω hω
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ by
        simp only [stayBox, Set.mem_ofPred_eq, zero_mul, Nat.le_zero, forall_eq, hω]
        exact ⟨intLInfBall_mono 0 (Nat.div_le_self R 2) hx, hx⟩⟩
    rw [pow_zero, measureReal_def, measure_congr hset, measure_univ, ENNReal.toReal_one]
  | succ q ih =>
    intro x hx
    let Px := markovChainLaw (Measure.dirac x) (latticeWalk d)
    let A : Set (Fin (q * m + 1) → Fin d → ℤ) :=
      {w | (∀ j : Fin (q * m + 1), w j ∈ intLInfBall (0 : Fin d → ℤ) R) ∧
        w (Fin.last (q * m)) ∈ intLInfBall (0 : Fin d → ℤ) (R / 2)}
    let H : Set (ℕ → (Fin d → ℤ)) :=
        (fun (ω : ℕ → (Fin d → ℤ)) (j : Fin (q * m + 1)) ↦ ω j.val) ⁻¹' A
    have hH_eq : H = stayBox d R (q * m) := by
      ext ω; simp only [H, A, stayBox, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 ⟨k, Nat.lt_succ_of_le hk⟩, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j.val (Nat.lt_succ_iff.mp j.isLt), h2⟩⟩
    have hsub : H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m) ⊆
        stayBox d R ((q + 1) * m) := by
      intro ω ⟨hH, hG⟩; rw [hH_eq] at hH
      simp only [Set.mem_preimage, stayBox, Set.mem_ofPred_eq, shift_iterate_apply] at hG
      refine ⟨fun k hk ↦ ?_, by simpa [Nat.succ_mul, Nat.add_comm] using hG.2⟩
      by_cases hle : k ≤ q * m
      · exact hH.1 k hle
      · have hk' : k - q * m ≤ m := by rw [Nat.succ_mul] at hk; omega
        simpa [show k - q * m + q * m = k by omega] using hG.1 (k - q * m) hk'
    have hmarkov := Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac x) (latticeWalk d) (q * m) (A := A) MeasurableSet.of_discrete
    have hG_meas := measurableSet_stayBox d R m
    have hlb_enn : ENNReal.ofReal p * Px H ≤
        Px (H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m)) := by
      rw [show Px (H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m)) =
            ∫⁻ ω in H, markovChainLaw (Measure.dirac (ω (q * m))) (latticeWalk d)
              (stayBox d R m) ∂Px by
            rw [show Px (H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m)) =
                ((Px.restrict H).map (shift (Fin d → ℤ))^[q * m]) (stayBox d R m) by
                  rw [Measure.map_apply (measurable_shift_iterate (q * m)) hG_meas,
                    Measure.restrict_apply (hG_meas.preimage (measurable_shift_iterate (q * m))),
                    Set.inter_comm],
              hmarkov, Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hG_meas (Kernel.aemeasurable _),
              lintegral_map (Kernel.measurable_coe _ hG_meas) (measurable_pi_apply (q * m))]
            exact lintegral_congr fun ω ↦ by simp [Measure.markovChainLaw_eq_comp],
          ← setLIntegral_const]
      refine setLIntegral_mono' (hH_eq ▸ measurableSet_stayBox d R (q * m)) fun ω hω ↦ ?_
      rw [hH_eq] at hω
      have hs := hstep (ω (q * m)) hω.2; rw [measureReal_def] at hs
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hs
    have hlb_real : p * Px.real H ≤
        Px.real (H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m)) := by
      have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hlb_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ← measureReal_def, ← measureReal_def]
        at htoReal
    calc p ^ (q + 1) = p * p ^ q := by rw [pow_succ']
      _ ≤ p * Px.real H := mul_le_mul_of_nonneg_left (hH_eq ▸ ih x hx) hp
      _ ≤ Px.real (H ∩ (shift (Fin d → ℤ))^[q * m] ⁻¹' (stayBox d R m)) := hlb_real
      _ ≤ Px.real (stayBox d R ((q + 1) * m)) := measureReal_mono hsub (measure_ne_top _ _)

/-- **Unconditional exponential lower bound on box confinement**: for every `d ≥ 1` (`[NeZero d]`),
there exists `c > 0` depending only on `d` such that for all `n ≥ 1` and `R ≥ 10`,
`exp (-c * n / R ^ 2) ≤ P_0(boxExitTime (intLInfBall 0 R) ≥ n)`. -/
theorem latticeWalk_boxConfinement_lower (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (R : ℕ), 1 ≤ n → 10 ≤ R →
      Real.exp (-c * (n : ℝ) / ((R : ℝ) ^ 2)) ≤
        (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
          {ω | (n : ℕ∞) ≤ boxExitTime (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) ω} := by
  let c : ℝ := max 2 (288 * ((d : ℝ) + 1) * Real.log 2)
  refine ⟨c, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n R hn hR ↦ ?_⟩
  let P0 := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let m : ℕ := R ^ 2 / 72
  have hm_ge1 : 1 ≤ m := Nat.le_div_iff_mul_le (by omega : 0 < 72) |>.mpr (by nlinarith)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  by_cases hnm : n ≤ m
  · have hsub : {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) ≤
        boxExitTime (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) ω}ᶜ ⊆
        {ω : ℕ → (Fin d → ℤ) | ∃ k ≤ n, (R : ℝ) < (intLInfNorm (ω k) : ℝ)} := by
      intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, le_boxExitTime_iff,
        Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left] at hω
      push Not at hω; obtain ⟨k, hkn, hgt⟩ := hω; exact ⟨k, hkn.le, by exact_mod_cast hgt⟩
    have hcompl := probReal_compl_eq_one_sub (μ := P0)
      (measurableSet_le_boxExitTime (B := (intLInfBall (0 : Fin d → ℤ) R : Set _))
        MeasurableSet.of_discrete n)
    have htail := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (latticeWalk_kolmogorov_max_ineq d n hR_pos)
    have hu_le : (n : ℝ) / (R : ℝ) ^ 2 ≤ 1 / 2 := by
      have h72m := Nat.mul_div_le (R ^ 2) 72
      have h72n : (72 : ℝ) * (n : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (by omega : 72 * n ≤ R ^ 2)
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]; linarith
    calc Real.exp (-c * (n : ℝ) / (R : ℝ) ^ 2)
        ≤ Real.exp (-2 * ((n : ℝ) / (R : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by
          rw [show -c * (n : ℝ) / (R : ℝ) ^ 2 = -c * ((n : ℝ) / (R : ℝ) ^ 2) by ring]
          nlinarith [le_max_left 2 (288 * ((d : ℝ) + 1) * Real.log 2),
            show (0 : ℝ) ≤ (n : ℝ) / (R : ℝ) ^ 2 by positivity])
      _ ≤ 1 - (n : ℝ) / (R : ℝ) ^ 2 := one_sub_ge_exp_neg_two_mul (by positivity) hu_le
      _ ≤ P0.real {ω | (n : ℕ∞) ≤
            boxExitTime (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) ω} := by linarith
  · have hR4_pos : (0 : ℝ) < ((R / 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_Em : (1 / 2 : ℝ) ≤ P0.real {ω | ∀ k ≤ m, intLInfNorm (ω k) ≤ R / 4} := by
      have hkol := latticeWalk_kolmogorov_max_ineq d m hR4_pos
      have h4 := Nat.div_add_mod R 4; have hlt4 := Nat.mod_lt R (by omega : 0 < 4)
      have hR4_ge : (R : ℝ) / 6 ≤ ((R / 4 : ℕ) : ℝ) := by
        have hnat : R ≤ 6 * (R / 4) := by omega
        linarith [show (R : ℝ) ≤ 6 * ((R / 4 : ℕ) : ℝ) by exact_mod_cast hnat]
      have h72m : (m : ℝ) ≤ (R : ℝ) ^ 2 / 72 := by
        linarith [show (72 : ℝ) * (m : ℝ) ≤ (R : ℝ) ^ 2 by exact_mod_cast Nat.mul_div_le (R ^ 2) 72]
      have hdiv_le : (m : ℝ) / ((R / 4 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR4_pos)]
        nlinarith [sq_le_sq' (by linarith) hR4_ge]
      have hcomp := probReal_compl_eq_one_sub (μ := P0) (measurableSet_ballPrefix d (R / 4) m)
      rw [show ({ω : ℕ → (Fin d → ℤ) | ∀ k ≤ m, intLInfNorm (ω k) ≤ R / 4}ᶜ) =
          {ω | ∃ k ≤ m, ((R / 4 : ℕ) : ℝ) < (intLInfNorm (ω k) : ℝ)} by
            ext ω; simp [Nat.cast_lt]] at hcomp
      linarith
    let q : ℕ := (n + m - 1) / m
    have hnqm : n ≤ q * m := by
      have hlt := Nat.lt_div_mul_add (a := n + m - 1) (b := m) (by omega)
      have hsucc : (q + 1) * m = q * m + m := by rw [Nat.add_mul, one_mul]
      dsimp [q] at hsucc ⊢; omega
    have hq_le_real : (q : ℝ) ≤ 288 * (n : ℝ) / (R : ℝ) ^ 2 := by
      have hqm_le2 : q * m ≤ 2 * n := by
        have hdiv : q * m ≤ n + m - 1 := Nat.div_mul_le_self (n + m - 1) m; omega
      have h144m : R ^ 2 ≤ 144 * m := by
        have := Nat.div_add_mod (R ^ 2) 72; have := Nat.mod_lt (R ^ 2) (by omega : 0 < 72)
        dsimp [m] at *; omega
      rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
      exact_mod_cast (show q * R ^ 2 ≤ 288 * n by have := Nat.mul_le_mul_left q h144m; linarith)
    have harg_le : -c * (n : ℝ) / (R : ℝ) ^ 2 ≤ -((q : ℝ) * (((d : ℝ) + 1) * Real.log 2)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right hq_le_real
        (show (0 : ℝ) ≤ ((d : ℝ) + 1) * Real.log 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 2 (288 * ((d : ℝ) + 1) * Real.log 2))
        (show (0 : ℝ) ≤ (n : ℝ) / (R : ℝ) ^ 2 by positivity)
      rw [show -c * (n : ℝ) / (R : ℝ) ^ 2 = -(c * ((n : ℝ) / (R : ℝ) ^ 2)) by ring]
      nlinarith [show (288 * (n : ℝ) / (R : ℝ) ^ 2) * (((d : ℝ) + 1) * Real.log 2) =
        (288 * ((d : ℝ) + 1) * Real.log 2) * ((n : ℝ) / (R : ℝ) ^ 2) by ring]
    calc Real.exp (-c * (n : ℝ) / (R : ℝ) ^ 2)
        ≤ Real.exp (-((q : ℝ) * (((d : ℝ) + 1) * Real.log 2))) := Real.exp_le_exp.mpr harg_le
      _ = (((2 : ℝ) ^ (d + 1))⁻¹) ^ q := by
          rw [inv_pow, ← pow_mul, Real.exp_neg, ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 2; push_cast; ring
      _ ≤ P0.real (stayBox d R (q * m)) :=
          latticeWalk_epoch_markov_iter d (by positivity)
            (fun x hx ↦ latticeWalk_orthant_confinement_step d hP_Em hx)
            q 0 (self_mem_intLInfBall 0 (R / 2))
      _ ≤ P0.real {ω | (n : ℕ∞) ≤
            boxExitTime (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) ω} :=
          measureReal_mono (fun ω ⟨hall, _⟩ ↦ by
            rw [Set.mem_ofPred_eq, le_boxExitTime_iff]; exact fun k hkn ↦ hall k (by omega))
            (measure_ne_top _ _)

/-- **Real-radius, arbitrary-start box confinement lower bound**: for every `d ≥ 1` (`[NeZero d]`),
there exists `c > 0` depending only on `d` such that for all `x : Fin d → ℤ`, `n ≥ 1`, and
`L ≥ 10`, `exp (-c * n / L ^ 2) ≤ P_x(displacementExitTime d L ≥ n)`. -/
theorem latticeWalk_displacementConfinement_lower (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin d → ℤ) (n : ℕ) (L : ℝ), 1 ≤ n → 10 ≤ L →
      Real.exp (-c * (n : ℝ) / L ^ 2) ≤
        (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | (n : ℕ∞) ≤ displacementExitTime d L ω} := by
  obtain ⟨c₀, hc₀_pos, hbox⟩ := latticeWalk_boxConfinement_lower d
  refine ⟨4 * c₀, by positivity, fun x n L hn hL ↦ ?_⟩
  let R : ℕ := Nat.floor L
  have hR10 : 10 ≤ R := Nat.le_floor (by exact_mod_cast hL)
  have hR_le : (R : ℝ) ≤ L := Nat.floor_le (by linarith)
  have harg : -(4 * c₀) * (n : ℝ) / L ^ 2 ≤ -c₀ * (n : ℝ) / (R : ℝ) ^ 2 := by
    have hL_le : L ≤ 2 * (R : ℝ) := by
      linarith [Nat.lt_floor_add_one L, show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast (by omega : 1 ≤ R)]
    have hsq : L ^ 2 ≤ 4 * (R : ℝ) ^ 2 := by nlinarith
    have hdiv : c₀ * (n : ℝ) / (R : ℝ) ^ 2 ≤ (4 * c₀) * (n : ℝ) / L ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))
        (sq_pos_of_pos (by linarith))]
      nlinarith [mul_nonneg hc₀_pos.le (Nat.cast_nonneg (α := ℝ) n)]
    rw [show -(4 * c₀) * (n : ℝ) / L ^ 2 = -((4 * c₀) * (n : ℝ) / L ^ 2) by ring,
      show -c₀ * (n : ℝ) / (R : ℝ) ^ 2 = -(c₀ * (n : ℝ) / (R : ℝ) ^ 2) by ring]; linarith
  calc Real.exp (-(4 * c₀) * (n : ℝ) / L ^ 2)
      ≤ Real.exp (-c₀ * (n : ℝ) / (R : ℝ) ^ 2) := Real.exp_le_exp.mpr harg
    _ ≤ (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
          {ω | (n : ℕ∞) ≤ boxExitTime (intLInfBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) ω} :=
        hbox n R hn hR10
    _ ≤ (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
          {ω | (n : ℕ∞) ≤ displacementExitTime d L ω} := by
        rw [measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) (0 : Fin d → ℤ)]
          with ω hω0 hle
        rw [boxExitTime_intLInfBall_eq_displacementExitTime hω0] at hle
        exact hle.trans (displacementExitTime_mono hR_le ω)
    _ = (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | (n : ℕ∞) ≤ displacementExitTime d L ω} := by
        have hma : Measurable fun (ω : ℕ → (Fin d → ℤ)) (k : ℕ) ↦ x + ω k :=
          measurable_pi_iff.mpr fun k ↦
            (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ x + y)).comp (measurable_pi_apply k)
        rw [measureReal_def, measureReal_def, ← latticeWalk_markovChainLaw_map_add d x,
          Measure.map_apply hma (measurableSet_le_displacementExitTime d L n)]
        congr 2; ext ω; simp

end BoxConfinement

/-! ### Two-Replica Collision Probability and First-Collision Renewal Bound
-/

section TwoReplicaCollision

/-- Independent two-replica path measure for two independent `latticeWalk d` trajectories started
at `z` and `z'`. -/
def twoReplicaWalkMeasure (d : ℕ) [NeZero d] (z z' : Fin d → ℤ) :
    Measure ((ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ))) :=
  (markovChainLaw (Measure.dirac z) (latticeWalk d)).prod
    (markovChainLaw (Measure.dirac z') (latticeWalk d))

/-- Definitional expansion of `twoReplicaWalkMeasure`. -/
theorem twoReplicaWalkMeasure_def (d : ℕ) [NeZero d] (z z' : Fin d → ℤ) :
    twoReplicaWalkMeasure d z z' =
      (markovChainLaw (Measure.dirac z) (latticeWalk d)).prod
        (markovChainLaw (Measure.dirac z') (latticeWalk d)) := (rfl)

/-- `twoReplicaWalkMeasure d z z'` is a probability measure whenever `[NeZero d]`. -/
instance instIsProbabilityMeasureTwoReplicaWalkMeasure (d : ℕ) [NeZero d] (z z' : Fin d → ℤ) :
    IsProbabilityMeasure (twoReplicaWalkMeasure d z z') := by
  rw [twoReplicaWalkMeasure_def]; infer_instance

/-- Even-time diagonal return probability `((latticeWalk d ^ (2 * k)) 0).real {0}`. -/
def latticeCollisionProb (d : ℕ) (k : ℕ) : ℝ :=
  ((latticeWalk d ^ (2 * k)) (0 : Fin d → ℤ)).real {0}

/-- Definitional expansion of `latticeCollisionProb`. -/
theorem latticeCollisionProb_def (d : ℕ) (k : ℕ) :
    latticeCollisionProb d k = ((latticeWalk d ^ (2 * k)) (0 : Fin d → ℤ)).real {0} := (rfl)

/-- Nonnegativity of `latticeCollisionProb d k`. -/
@[simp]
theorem latticeCollisionProb_nonneg (d : ℕ) (k : ℕ) : 0 ≤ latticeCollisionProb d k :=
  measureReal_nonneg

/-- At `k = 0`, `latticeCollisionProb d 0 = 1`. -/
@[simp, grind =]
theorem latticeCollisionProb_zero (d : ℕ) : latticeCollisionProb d 0 = 1 := by
  rw [latticeCollisionProb_def, mul_zero, pow_zero, measureReal_def]
  change (Kernel.id (0 : Fin d → ℤ) {0}).toReal = 1; simp [Kernel.id_apply]

/-- Off-diagonal even-step transition bound: `(latticeWalk d ^ (2 * k)) z {z'} ≤ ... 0 {0}`. -/
theorem latticeWalk_pow_two_mul_singleton_le_diag (d : ℕ) [NeZero d] (k : ℕ)
    (z z' : Fin d → ℤ) :
    (latticeWalk d ^ (2 * k)) z {z'} ≤ (latticeWalk d ^ (2 * k)) 0 {0} := by
  have henn_ck (u v : Fin d → ℤ) : (latticeWalk d ^ (2 * k)) u {v} =
      ∑' w : Fin d → ℤ, (latticeWalk d ^ k) u {w} * (latticeWalk d ^ k) v {w} := by
    rw [two_mul, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton v),
      lintegral_countable']
    exact tsum_congr fun w ↦ by rw [latticeWalk_pow_symm d k w v, mul_comm]
  have hck (u v : Fin d → ℤ) : ((latticeWalk d ^ (2 * k)) u).real {v} =
      ∑' w : Fin d → ℤ, ((latticeWalk d ^ k) u).real {w} * ((latticeWalk d ^ k) v).real {w} := by
    rw [measureReal_def, henn_ck u v, ENNReal.tsum_toReal_eq fun _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hsum_sq (u : Fin d → ℤ) :
      Summable (fun w : Fin d → ℤ ↦ ((latticeWalk d ^ k) u).real {w} ^ 2) :=
    (ENNReal.summable_toReal (henn_ck u u ▸ measure_ne_top _ _)).congr fun _ ↦ by
      rw [ENNReal.toReal_mul, sq, measureReal_def]
  have hsum_prod : Summable (fun w : Fin d → ℤ ↦
      ((latticeWalk d ^ k) z).real {w} * ((latticeWalk d ^ k) z').real {w}) :=
    ((hsum_sq z).add (hsum_sq z')).of_nonneg_of_le (fun _ ↦ by positivity) fun w ↦ by
      nlinarith [sq_nonneg (((latticeWalk d ^ k) z).real {w} - ((latticeWalk d ^ k) z').real {w})]
  have h2 := Summable.tsum_le_tsum (fun w ↦ show 2 * (((latticeWalk d ^ k) z).real {w} *
        ((latticeWalk d ^ k) z').real {w}) ≤ ((latticeWalk d ^ k) z).real {w} ^ 2 +
        ((latticeWalk d ^ k) z').real {w} ^ 2 by
      nlinarith [sq_nonneg (((latticeWalk d ^ k) z).real {w} - ((latticeWalk d ^ k) z').real {w})])
    (hsum_prod.mul_left 2) ((hsum_sq z).add (hsum_sq z'))
  rw [tsum_mul_left, (hsum_sq z).tsum_add (hsum_sq z')] at h2
  have hdiag (u : Fin d → ℤ) : ∑' w : Fin d → ℤ, ((latticeWalk d ^ k) u).real {w} ^ 2 =
      ((latticeWalk d ^ (2 * k)) 0).real {0} := by
    simp_rw [sq, ← hck u u, measureReal_def, latticeWalk_pow_self_eq_zero]
  rw [hdiag z, hdiag z'] at h2
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (by rw [← measureReal_def, ← measureReal_def, hck z z']; linarith)

/-- Exact two-replica collision probability at time `k`: `P_{z, z'}(X_k = Y_k) = p_{2k}(z, z')`. -/
theorem latticeWalk_twoReplica_collision_prob_eq (d : ℕ) [NeZero d] (k : ℕ)
    (z z' : Fin d → ℤ) :
    (twoReplicaWalkMeasure d z z').real {p | p.1 k = p.2 k} =
      ((latticeWalk d ^ (2 * k)) z).real {z'} := by
  let cell (w : Fin d → ℤ) : Set ((ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ))) :=
    {ω : ℕ → (Fin d → ℤ) | ω k = w} ×ˢ {ω : ℕ → (Fin d → ℤ) | ω k = w}
  have hunion : {p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) | p.1 k = p.2 k} = ⋃ w, cell w := by
    ext p; simp only [cell, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun h ↦ ⟨p.1 k, rfl, h.symm⟩, fun ⟨w, h1, h2⟩ ↦ h1.trans h2.symm⟩
  have hdisj : Pairwise (fun w₁ w₂ ↦ Disjoint (cell w₁) (cell w₂)) := fun w₁ w₂ hne ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have heval (u w : Fin d → ℤ) :
      markovChainLaw (Measure.dirac u) (latticeWalk d) {ω | ω k = w} =
        (latticeWalk d ^ k) u {w} := by
    change markovChainLaw (Measure.dirac u) (latticeWalk d) ((fun ω ↦ ω k) ⁻¹' {w}) = _
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton w),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  rw [measureReal_def, measureReal_def]; congr 1
  rw [hunion, measure_iUnion hdisj fun w ↦
    ((measurableSet_singleton w).preimage (measurable_pi_apply k)).prod
      ((measurableSet_singleton w).preimage (measurable_pi_apply k))]
  simp_rw [cell, twoReplicaWalkMeasure_def, Measure.prod_prod, heval]
  rw [two_mul, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton z'),
    lintegral_countable']
  exact tsum_congr fun w ↦ by rw [latticeWalk_pow_symm d k w z', mul_comm]

/-- Uniform upper bound on the two-replica collision probability at time `k`. -/
theorem latticeWalk_twoReplica_collision_prob_le (d : ℕ) [NeZero d] (k : ℕ)
    (z z' : Fin d → ℤ) :
    (twoReplicaWalkMeasure d z z').real {p | p.1 k = p.2 k} ≤ latticeCollisionProb d k := by
  rw [latticeWalk_twoReplica_collision_prob_eq, latticeCollisionProb_def, measureReal_def,
    measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (latticeWalk_pow_two_mul_singleton_le_diag d k z z')

/-- In dimensions `d ≥ 3`, the collision probabilities `latticeCollisionProb d` are summable. -/
theorem summable_latticeCollisionProb {d : ℕ} (hd : 3 ≤ d) [NeZero d] :
    Summable (latticeCollisionProb d) := by
  have hfin := (latticeWalk_tsum_pow_apply_self_lt_top_iff d 0).mpr hd
  exact ((ENNReal.summable_toReal hfin.ne).congr fun _ ↦ rfl).comp_injective
    (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))

/-- Whenever `latticeCollisionProb d` is summable, `∑' k, latticeCollisionProb d (k + 1) > 0`. -/
theorem tsum_latticeCollisionProb_succ_pos {d : ℕ} [NeZero d]
    (hs : Summable (latticeCollisionProb d)) :
    0 < ∑' k : ℕ, latticeCollisionProb d (k + 1) := by
  have hpos1 : 0 < latticeCollisionProb d 1 := by
    rw [latticeCollisionProb_def, mul_one, measureReal_def]
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    have hinv : 0 < ((2 : ℝ≥0∞) * (d : ℝ≥0∞))⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
    refine Kernel.pow_add_apply_pos (m := 1) (n := 1) (y := latticeSignedBasis d (0, true)) ?_ ?_
    · rw [pow_one, ← zero_add (latticeSignedBasis d (0, true)), latticeWalk_apply_add_signedBasis]
      exact hinv
    · rw [pow_one, ← show latticeSignedBasis d (0, true) + latticeSignedBasis d (0, false) = 0 by
        ext; simp, latticeWalk_apply_add_signedBasis]; exact hinv
  exact lt_of_lt_of_le hpos1
    (((summable_nat_add_iff 1).mpr hs).le_tsum 0 fun _ _ ↦ latticeCollisionProb_nonneg d _)

/-- Finite-horizon two-replica collision exponential moment:
`E_{z, z'}[exp (γ * ∑_{k=1}^m 1_{X_k = Y_k})]`. -/
def latticeReplicaMoment (d : ℕ) [NeZero d] (γ : ℝ) (m : ℕ) (z z' : Fin d → ℤ) : ℝ :=
  ∫ p, (∏ k ∈ Finset.Icc 1 m, if p.1 k = p.2 k then Real.exp γ else (1 : ℝ))
    ∂(twoReplicaWalkMeasure d z z')

/-- Definitional expansion of `latticeReplicaMoment`. -/
theorem latticeReplicaMoment_def (d : ℕ) [NeZero d] (γ : ℝ) (m : ℕ) (z z' : Fin d → ℤ) :
    latticeReplicaMoment d γ m z z' =
      ∫ p, (∏ k ∈ Finset.Icc 1 m, if p.1 k = p.2 k then Real.exp γ else (1 : ℝ))
        ∂(twoReplicaWalkMeasure d z z') := (rfl)

/-- At horizon `m = 0`, `latticeReplicaMoment d γ 0 z z' = 1` whenever `[NeZero d]`. -/
@[simp, grind =]
theorem latticeReplicaMoment_zero (d : ℕ) [NeZero d] (γ : ℝ) (z z' : Fin d → ℤ) :
    latticeReplicaMoment d γ 0 z z' = 1 := by
  rw [latticeReplicaMoment_def]; simp

private lemma prod_one_add_eq_one_add_sum (m : ℕ) (c : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc 1 m, (1 + c j) =
      1 + ∑ k ∈ Finset.Icc 1 m, c k * ∏ j ∈ Finset.Icc (k + 1) m, (1 + c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc (a : ℕ) (ha : a ≤ m + 1) :
        Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc 1 (by omega), Finset.prod_insert (by simp), Finset.sum_insert (by simp), ih,
      show Finset.Icc (m + 1 + 1) (m + 1) = ∅ by ext; simp, Finset.prod_empty, mul_one,
      show ∑ k ∈ Finset.Icc 1 m, c k * ∏ j ∈ Finset.Icc (k + 1) (m + 1), (1 + c j) =
          (1 + c (m + 1)) * ∑ k ∈ Finset.Icc 1 m, c k * ∏ j ∈ Finset.Icc (k + 1) m, (1 + c j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hIcc (k + 1) (by have := (Finset.mem_Icc.mp hk).2; omega),
          Finset.prod_insert (by simp)]; ring]
    ring

private lemma measurableSet_twoReplica_eq (d j : ℕ) :
    MeasurableSet {p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) | p.1 j = p.2 j} :=
  MeasurableSet.of_discrete.preimage (t := {q : (Fin d → ℤ) × (Fin d → ℤ) | q.1 = q.2})
    (f := fun p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) ↦ (p.1 j, p.2 j))
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

private lemma prod_ite_exp_le_max_pow (γ : ℝ) {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] :
    ∏ j ∈ s, (if P j then Real.exp γ else (1 : ℝ)) ≤ (max (Real.exp γ) 1) ^ s.card := by
  calc ∏ j ∈ s, (if P j then Real.exp γ else (1 : ℝ))
      ≤ ∏ _j ∈ s, max (Real.exp γ) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> positivity) fun _ _ ↦ by
          split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
    _ = (max (Real.exp γ) 1) ^ s.card := by simp

private lemma latticeReplicaMoment_integrand_integrable (d : ℕ) [NeZero d] (γ : ℝ)
    (a b : ℕ) (z z' : Fin d → ℤ) :
    Integrable (fun p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) ↦
        ∏ j ∈ Finset.Icc a b, if p.1 j = p.2 j then Real.exp γ else (1 : ℝ))
      (twoReplicaWalkMeasure d z z') :=
  Integrable.of_bound
    (Finset.measurable_prod _ fun j _ ↦ Measurable.ite (measurableSet_twoReplica_eq d j)
      measurable_const measurable_const).aestronglyMeasurable
    ((max (Real.exp γ) 1) ^ (Finset.Icc a b).card)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
      exact prod_ite_exp_le_max_pow γ (Finset.Icc a b) fun j ↦ p.1 j = p.2 j)

private lemma latticeReplicaMoment_collision_shift_integral (d : ℕ) [NeZero d] (γ : ℝ)
    (k r : ℕ) (z z' : Fin d → ℤ) :
    ∫ p, (if p.1 k = p.2 k then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.Icc (k + 1) (k + r), if p.1 j = p.2 j then Real.exp γ else (1 : ℝ))
      ∂(twoReplicaWalkMeasure d z z') =
      (twoReplicaWalkMeasure d z z').real {p | p.1 k = p.2 k} *
        latticeReplicaMoment d γ r 0 0 := by
  let P2 := twoReplicaWalkMeasure d z z'
  let zip : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) → (ℕ → (Fin d → ℤ) × (Fin d → ℤ)) :=
    fun p n ↦ (p.1 n, p.2 n)
  have hzip_meas : Measurable zip := measurable_pi_iff.mpr fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  let κ2 := latticeWalk d ∥ₖ latticeWalk d
  have hpar (u v : Fin d → ℤ) :
      markovChainLaw (Measure.dirac (u, v)) κ2 = (twoReplicaWalkMeasure d u v).map zip := by
    simpa [Measure.dirac_prod_dirac, twoReplicaWalkMeasure_def] using
      Measure.markovChainLaw_parallelComp (Measure.dirac u) (Measure.dirac v)
        (latticeWalk d) (latticeWalk d)
  have htrans (w : Fin d → ℤ) :
      latticeReplicaMoment d γ r w w = latticeReplicaMoment d γ r 0 0 := by
    rw [latticeReplicaMoment_def, latticeReplicaMoment_def, twoReplicaWalkMeasure_def,
      twoReplicaWalkMeasure_def, ← latticeWalk_markovChainLaw_map_add d w]
    have hma : Measurable fun (ω : ℕ → (Fin d → ℤ)) (n : ℕ) ↦ w + ω n :=
      measurable_pi_iff.mpr fun n ↦
        (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ w + y)).comp (measurable_pi_apply n)
    rw [Measure.map_prod_map _ _ hma hma, integral_map (hma.prodMap hma).aemeasurable
      (Finset.measurable_prod _ fun j _ ↦ Measurable.ite (measurableSet_twoReplica_eq d j)
        measurable_const measurable_const).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      Finset.prod_congr rfl fun _ _ ↦ by simp)
  let F : (ℕ → (Fin d → ℤ) × (Fin d → ℤ)) → ℝ := fun q ↦
    ∏ j ∈ Finset.Icc 1 r, if (q j).1 = (q j).2 then Real.exp γ else (1 : ℝ)
  have hF_meas : Measurable F := Finset.measurable_prod _ fun j _ ↦
    Measurable.ite (MeasurableSet.of_discrete.preimage (t := {v : (Fin d → ℤ) × (Fin d → ℤ) |
      v.1 = v.2}) (measurable_pi_apply j)) measurable_const measurable_const
  let A : Set (Fin (k + 1) → (Fin d → ℤ) × (Fin d → ℤ)) :=
    {w | (w (Fin.last k)).1 = (w (Fin.last k)).2}
  let H : Set (ℕ → (Fin d → ℤ) × (Fin d → ℤ)) :=
    (fun (q : ℕ → (Fin d → ℤ) × (Fin d → ℤ)) (i : Fin (k + 1)) ↦ q i.val) ⁻¹' A
  have hH_eq : H = {q | (q k).1 = (q k).2} := by ext q; simp [H, A]
  have hH_meas : MeasurableSet H := hH_eq ▸ MeasurableSet.of_discrete.preimage
    (t := {v : (Fin d → ℤ) × (Fin d → ℤ) | v.1 = v.2}) (measurable_pi_apply k)
  let Q := markovChainLaw (Measure.dirac (z, z')) κ2
  have hlhs_eq :
      ∫ p, (if p.1 k = p.2 k then (1 : ℝ) else 0) *
          (∏ j ∈ Finset.Icc (k + 1) (k + r), if p.1 j = p.2 j then Real.exp γ else (1 : ℝ))
        ∂P2 =
      ∫ q in H, F ((shift ((Fin d → ℤ) × (Fin d → ℤ)))^[k] q) ∂Q := by
    let g : (ℕ → (Fin d → ℤ) × (Fin d → ℤ)) → ℝ :=
      H.indicator fun q ↦ F ((shift ((Fin d → ℤ) × (Fin d → ℤ)))^[k] q)
    have hind (p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ))) :
        (if p.1 k = p.2 k then (1 : ℝ) else 0) *
          (∏ j ∈ Finset.Icc (k + 1) (k + r), if p.1 j = p.2 j then Real.exp γ else (1 : ℝ)) =
        g (zip p) := by
      have hsh : F ((shift ((Fin d → ℤ) × (Fin d → ℤ)))^[k] (zip p)) =
          ∏ j ∈ Finset.Icc (k + 1) (k + r), if p.1 j = p.2 j then Real.exp γ else (1 : ℝ) := by
        dsimp only [F, zip]; simp only [shift_iterate_apply]
        exact Finset.prod_bij (fun j _ ↦ j + k)
          (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - k, by simp only [Finset.mem_Icc] at hj ⊢; omega,
            by simp only [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
      simp only [g, hH_eq, Set.indicator_apply, Set.mem_ofPred_eq, hsh, zip]; split_ifs <;> simp
    simp_rw [hind]
    have hQ_eq : Q = P2.map zip := hpar z z'
    rw [← integral_map (f := g) hzip_meas.aemeasurable
        ((hF_meas.comp (measurable_shift_iterate k)).indicator hH_meas).aestronglyMeasurable,
      ← hQ_eq, integral_indicator hH_meas]
  have hmarkov := Measure.markovChainLaw_restrict_map_shift_iterate
    (Measure.dirac (z, z')) κ2 k (A := A) MeasurableSet.of_discrete
  have hF_int_Q : Integrable F ((Q.restrict H).map (shift ((Fin d → ℤ) × (Fin d → ℤ)))^[k]) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable ((max (Real.exp γ) 1) ^ r)
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)]
        simpa [F] using prod_ite_exp_le_max_pow γ (Finset.Icc 1 r) fun j ↦ (q j).1 = (q j).2)
  have hconst_on_H : ∀ q ∈ H,
      ∫ y, F y ∂(κ2.markovChainKernel (q k)) = latticeReplicaMoment d γ r 0 0 := by
    intro q hq; rw [hH_eq] at hq
    rw [show κ2.markovChainKernel (q k) = markovChainLaw (Measure.dirac (q k)) κ2 by
      simp [Measure.markovChainLaw_eq_comp], ← Prod.eta (q k), hpar,
      integral_map hzip_meas.aemeasurable hF_meas.aestronglyMeasurable, hq,
      ← latticeReplicaMoment_def, htrans]
  rw [hlhs_eq,
    ← integral_map (measurable_shift_iterate k).aemeasurable hF_meas.aestronglyMeasurable,
    hmarkov, Measure.markovChainLaw_eq_comp,
    Measure.integral_bind (Kernel.aemeasurable _) (by
      rw [← Measure.markovChainLaw_eq_comp, ← hmarkov]; exact hF_int_Q),
    integral_map (measurable_pi_apply k).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    setIntegral_congr_fun hH_meas hconst_on_H, setIntegral_const, smul_eq_mul]
  congr 1
  rw [measureReal_def, measureReal_def, hpar z z', Measure.map_apply hzip_meas hH_meas,
    show zip ⁻¹' H = {p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) | p.1 k = p.2 k} by
      ext p; simp [hH_eq, zip]]

/-- **First-Collision Renewal Bound** for two independent `latticeWalk d` replicas:
if `0 ≤ γ`, `Summable (latticeCollisionProb d)`, and
`ρ := (Real.exp γ - 1) * ∑' k, latticeCollisionProb d (k + 1) < 1`, then for every horizon `m : ℕ`
and all starting points `z, z' : Fin d → ℤ`, `latticeReplicaMoment d γ m z z' ≤ (1 - ρ)⁻¹`. -/
theorem latticeReplicaMoment_le_inv_sub {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 ≤ γ)
    (hs : Summable (latticeCollisionProb d))
    (hρ : (Real.exp γ - 1) * ∑' k : ℕ, latticeCollisionProb d (k + 1) < 1)
    (m : ℕ) (z z' : Fin d → ℤ) :
    latticeReplicaMoment d γ m z z' ≤
      (1 - (Real.exp γ - 1) * ∑' k : ℕ, latticeCollisionProb d (k + 1))⁻¹ := by
  set ρ := (Real.exp γ - 1) * ∑' k : ℕ, latticeCollisionProb d (k + 1)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hexp_ge : 0 ≤ Real.exp γ - 1 := sub_nonneg.mpr (Real.one_le_exp hγ)
  induction m using Nat.strongRecOn generalizing z z' with
  | ind m ih =>
    rw [latticeReplicaMoment_def]
    let c (p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ))) (j : ℕ) : ℝ :=
      if p.1 j = p.2 j then Real.exp γ - 1 else 0
    simp_rw [show ∀ p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)),
        (∏ j ∈ Finset.Icc 1 m, if p.1 j = p.2 j then Real.exp γ else (1 : ℝ)) =
          1 + ∑ k ∈ Finset.Icc 1 m, c p k *
            ∏ j ∈ Finset.Icc (k + 1) m, if p.1 j = p.2 j then Real.exp γ else (1 : ℝ) from
      fun p ↦ by
        simp_rw [show ∀ j, (if p.1 j = p.2 j then Real.exp γ else (1 : ℝ)) = 1 + c p j from
          fun j ↦ by dsimp [c]; split_ifs <;> ring]
        exact prod_one_add_eq_one_add_sum m (c p)]
    have hint_k (k : ℕ) : Integrable
        (fun p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) ↦
          c p k * ∏ j ∈ Finset.Icc (k + 1) m, if p.1 j = p.2 j then Real.exp γ else (1 : ℝ))
        (twoReplicaWalkMeasure d z z') :=
      (latticeReplicaMoment_integrand_integrable d γ (k + 1) m z z').bdd_mul (c := Real.exp γ - 1)
        (Measurable.ite (measurableSet_twoReplica_eq d k) measurable_const
          measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
            dsimp [c]; split_ifs
            · simp [abs_of_nonneg hexp_ge]
            · simp [hexp_ge])
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hint_k k),
      integral_const, integral_finsetSum _ fun k _ ↦ hint_k k]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hsum_le : ∑ k ∈ Finset.Icc 1 m, latticeCollisionProb d k ≤
        ∑' k : ℕ, latticeCollisionProb d (k + 1) := by
      rw [show ∑ k ∈ Finset.Icc 1 m, latticeCollisionProb d k =
          ∑ k ∈ Finset.range m, latticeCollisionProb d (k + 1) from
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun a ha b hb h ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])]
      exact ((summable_nat_add_iff 1).mpr hs).sum_le_tsum (Finset.range m)
        fun _ _ ↦ latticeCollisionProb_nonneg d _
    calc 1 + ∑ k ∈ Finset.Icc 1 m,
            ∫ p, c p k *
              ∏ j ∈ Finset.Icc (k + 1) m, (if p.1 j = p.2 j then Real.exp γ else (1 : ℝ))
              ∂(twoReplicaWalkMeasure d z z')
        ≤ 1 + ∑ k ∈ Finset.Icc 1 m, (Real.exp γ - 1) * latticeCollisionProb d k * (1 - ρ)⁻¹ := by
          gcongr with k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          rw [show (fun p : (ℕ → (Fin d → ℤ)) × (ℕ → (Fin d → ℤ)) ↦
                c p k * ∏ j ∈ Finset.Icc (k + 1) m,
                  if p.1 j = p.2 j then Real.exp γ else (1 : ℝ)) =
              fun p ↦ (Real.exp γ - 1) * ((if p.1 k = p.2 k then (1 : ℝ) else 0) *
                ∏ j ∈ Finset.Icc (k + 1) (k + (m - k)),
                  if p.1 j = p.2 j then Real.exp γ else (1 : ℝ)) by
                ext p; rw [Nat.add_sub_of_le hkm]; dsimp [c]; split_ifs <;> ring,
            integral_const_mul, latticeReplicaMoment_collision_shift_integral d γ k (m - k) z z',
            mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (latticeWalk_twoReplica_collision_prob_le d k z z') (ih (m - k) (by omega) 0 0)
            (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)
            (latticeCollisionProb_nonneg d k)) hexp_ge
      _ = 1 + (Real.exp γ - 1) * (∑ k ∈ Finset.Icc 1 m, latticeCollisionProb d k) * (1 - ρ)⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 1 + ρ * (1 - ρ)⁻¹ := by gcongr; exact mul_le_mul_of_nonneg_left hsum_le hexp_ge
      _ = (1 - ρ)⁻¹ := by field_simp [h1ρ_pos.ne']; ring

end TwoReplicaCollision

/-! ### Non-Vacuity Witness at `d = 3` -/

section Witnesses

/-- Non-vacuity witness at `d = 3`: there exists `γ > 0` with
`(Real.exp γ - 1) * ∑' k, latticeCollisionProb 3 (k + 1) < 1`, giving a uniform finite bound on
`latticeReplicaMoment 3 γ m z z'` across all horizons `m` and all starting sites `z, z'`. -/
theorem exists_pos_latticeReplicaMoment_three_uniform_bound :
    ∃ (γ M : ℝ), 0 < γ ∧ 0 < M ∧
      (Real.exp γ - 1) * ∑' k : ℕ, latticeCollisionProb 3 (k + 1) < 1 ∧
      ∀ (m : ℕ) (z z' : Fin 3 → ℤ), latticeReplicaMoment 3 γ m z z' ≤ M := by
  have hs : Summable (latticeCollisionProb 3) := summable_latticeCollisionProb (d := 3) le_rfl
  set S := ∑' k : ℕ, latticeCollisionProb 3 (k + 1)
  have hS_pos : 0 < S := tsum_latticeCollisionProb_succ_pos hs
  let γ : ℝ := Real.log (1 + (2 * S)⁻¹)
  have hγ_pos : 0 < γ := Real.log_pos (by linarith [inv_pos.mpr (mul_pos two_pos hS_pos)])
  have hρ : (Real.exp γ - 1) * S < 1 := by
    rw [Real.exp_log (by linarith [inv_pos.mpr (mul_pos two_pos hS_pos)])]
    linarith [show (1 + (2 * S)⁻¹ - 1) * S = 1 / 2 by field_simp [hS_pos.ne']; ring]
  exact ⟨γ, (1 - (Real.exp γ - 1) * S)⁻¹, hγ_pos, inv_pos.mpr (sub_pos.mpr hρ), hρ,
    fun m z z' ↦ latticeReplicaMoment_le_inv_sub hγ_pos.le hs hρ m z z'⟩

end Witnesses

end TauCeti.Probability
