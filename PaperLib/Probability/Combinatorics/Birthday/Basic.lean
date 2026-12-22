module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.UniformSampling

/-!
# Exact Birthday Collision and Fixed-Target Match Probabilities

This module develops finite-sample birthday collision and fixed-target match probabilities for
uniform random maps `f : ι → κ` under `ProbabilityTheory.uniformOn Set.univ`, building directly on
Mathlib's `ProbabilityTheory.uniformOn`, `ProbabilityTheory.cond`, `ProbabilityTheory.IndepSet`,
`ProbabilityTheory.iIndepSet`, and `ProbabilityTheory.iIndepFun`, together with
`TauCeti.Probability.UniformSampling`.

## Main declarations

- `PaperLib.ProbabilityTheory.indepSet_iff_cond_eq`,
  `PaperLib.ProbabilityTheory.indepSet_iff_cond_eq_right`:
  conditional probability characterization of event independence on probability spaces.
- `PaperLib.ProbabilityTheory.map_eval_uniformOn_univ`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_uniformOn_univ`:
  each coordinate projection of `uniformOn (Set.univ : Set (ι → κ))` is uniform on `κ` and the
  coordinates are mutually independent.
- `PaperLib.ProbabilityTheory.distinctFromPrevEvent`,
  `PaperLib.ProbabilityTheory.prefixDistinctEvent`: sequential
  non-collision and prefix-injectivity events on `Fin n → κ`, with `_def` and `@[grind =]`
  membership characterizations, prefix-intersection identities, and exact sequential formulas
  (`PaperLib.ProbabilityTheory.uniformOn_prefixDistinctEvent_eq`,
  `PaperLib.ProbabilityTheory.cond_distinctFromPrevEvent_prefixDistinctEvent`,
  `PaperLib.ProbabilityTheory.uniformOn_injective_eq_prod_cond`).
- `PaperLib.ProbabilityTheory.uniformOn_injective_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_injective_toReal_eq_prod`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_toReal_eq_one_sub_prod`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_eq_one_of_lt`,
  `PaperLib.ProbabilityTheory.uniformOn_not_injective_toReal_eq_one_of_lt`: exact real-valued
  and extended-real birthday formulas and pigeonhole certainty.
- `PaperLib.ProbabilityTheory.descFactorial_div_pow_antitone`,
  `PaperLib.ProbabilityTheory.one_sub_descFactorial_div_pow_monotone`,
  `PaperLib.ProbabilityTheory.one_sub_descFactorial_div_pow_strictMonoOn`: monotonicity and strict
  monotonicity of the birthday collision probability in the sample size.
- `PaperLib.ProbabilityTheory.not_indepSet_distinctFromPrevEvent_one_two`: failure of independence
  for the sequential non-collision events at indices `1` and `2`.
- `PaperLib.ProbabilityTheory.fixedMatchEvent`, `PaperLib.ProbabilityTheory.personMatchEvent`:
  fixed-target and distinguished-person match events with exact formulas
  (`PaperLib.ProbabilityTheory.iIndepSet_eval_ne_uniformOn_univ`,
  `PaperLib.ProbabilityTheory.uniformOn_compl_fixedMatchEvent_eq`,
  `PaperLib.ProbabilityTheory.uniformOn_fixedMatchEvent_eq`,
  `PaperLib.ProbabilityTheory.uniformOn_compl_fixedMatchEvent_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_fixedMatchEvent_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_compl_personMatchEvent_eq`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_eq`,
  `PaperLib.ProbabilityTheory.uniformOn_compl_personMatchEvent_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_toReal`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_eq_fixedMatchEvent`) and weak,
  equality, and strict domination comparisons with all-pairs collisions
  (`PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_le_not_injective`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_toReal_le_not_injective`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_eq_not_injective_of_card_eq_one`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_eq_not_injective_of_card_eq_two`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_lt_not_injective`,
  `PaperLib.ProbabilityTheory.uniformOn_personMatchEvent_toReal_lt_not_injective`).

## References

* John Haslegrave, *Lonely passengers: a short proof*, arXiv:2503.05363 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Conditional Independence and Coordinate Uniformity -/

section CondIndep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, two measurable events `s` and `t` with `μ t ≠ 0` are independent
if and only if the conditional probability `μ[s | t]` equals `μ s`. -/
theorem indepSet_iff_cond_eq {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (ht0 : μ t ≠ 0) : IndepSet s t μ ↔ μ[s | t] = μ s := by
  rw [indepSet_iff_measure_inter_eq_mul hs ht μ, cond_apply ht, Set.inter_comm t s]
  have httop : μ t ≠ ∞ := measure_ne_top μ t
  constructor
  · intro h
    rw [h, mul_comm (μ s), ← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
  · intro h
    calc
      μ (s ∩ t) = μ t * ((μ t)⁻¹ * μ (s ∩ t)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ht0 httop, one_mul]
      _ = μ t * μ s := by rw [h]
      _ = μ s * μ t := mul_comm _ _

/-- Symmetric conditional characterization of event independence: when `μ s ≠ 0`, measurable
events `s` and `t` are independent if and only if `μ[t | s] = μ t`. -/
theorem indepSet_iff_cond_eq_right {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs0 : μ s ≠ 0) : IndepSet s t μ ↔ μ[t | s] = μ t := by
  rw [indepSet_iff_measure_inter_eq_mul hs ht μ, Set.inter_comm, mul_comm (μ s),
    ← indepSet_iff_measure_inter_eq_mul ht hs μ]
  exact indepSet_iff_cond_eq ht hs hs0

end CondIndep

section CoordUniform

private theorem uniformOn_univ_eq_pi {ι κ : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    uniformOn (Set.univ : Set (ι → κ)) =
      Measure.pi (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) := by
  have hpi : (Set.univ : Set (ι → κ)) = Set.univ.pi (fun _ : ι ↦ (Set.univ : Set κ)) := by
    ext f; simp
  rw [hpi, uniformOn_pi]

/-- Each coordinate evaluation `fun f : ι → κ ↦ f i` pushes forward `uniformOn Set.univ` on
`ι → κ` to `uniformOn Set.univ` on `κ`. -/
theorem map_eval_uniformOn_univ {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (i : ι) :
    (uniformOn (Set.univ : Set (ι → κ))).map (fun f : ι → κ ↦ f i) =
      uniformOn (Set.univ : Set κ) := by
  cases nonempty_fintype ι
  rw [uniformOn_univ_eq_pi]
  exact (measurePreserving_eval (fun _ : ι ↦ uniformOn (Set.univ : Set κ)) i).map_eq

/-- Coordinate evaluations on `ι → κ` are mutually independent under `uniformOn Set.univ`. -/
theorem iIndepFun_eval_uniformOn_univ {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    iIndepFun (fun (i : ι) (f : ι → κ) ↦ f i) (uniformOn (Set.univ : Set (ι → κ))) := by
  cases nonempty_fintype ι
  rw [uniformOn_univ_eq_pi]
  exact iIndepFun_pi (X := fun (_ : ι) ↦ (id : κ → κ)) (fun _ ↦ aemeasurable_id)

end CoordUniform

/-! ### Sequential Non-Collision Events and Exact Birthday Formulas -/

section SequentialEvents

/-- The event that the `k`-th sample in `Fin n → κ` is distinct from all strictly earlier
samples `j < k`. -/
@[expose]
def distinctFromPrevEvent (n : ℕ) (κ : Type*) (k : Fin n) : Set (Fin n → κ) :=
  {f | ∀ j : Fin n, j < k → f k ≠ f j}

theorem distinctFromPrevEvent_def (n : ℕ) (κ : Type*) (k : Fin n) :
    distinctFromPrevEvent n κ k = {f | ∀ j : Fin n, j < k → f k ≠ f j} :=
  rfl

@[grind =]
theorem mem_distinctFromPrevEvent_iff {n : ℕ} {κ : Type*} {k : Fin n} {f : Fin n → κ} :
    f ∈ distinctFromPrevEvent n κ k ↔ ∀ j : Fin n, j < k → f k ≠ f j :=
  Iff.rfl

/-- At index `0`, there are no strictly earlier indices, so `distinctFromPrevEvent` is
`Set.univ`. -/
@[simp]
theorem distinctFromPrevEvent_zero {n : ℕ} (κ : Type*) (hn : 0 < n) :
    distinctFromPrevEvent n κ ⟨0, hn⟩ = Set.univ := by
  ext f
  simp only [mem_distinctFromPrevEvent_iff, Set.mem_univ, iff_true]
  exact fun j hj ↦ absurd hj (Nat.not_lt_zero j.val)

/-- The event that the first `k` coordinates of `f : Fin n → κ` are pairwise distinct. -/
@[expose]
def prefixDistinctEvent (n : ℕ) (κ : Type*) (k : ℕ) : Set (Fin n → κ) :=
  {f | ∀ i j : Fin n, i.val < k → j.val < k → f i = f j → i = j}

theorem prefixDistinctEvent_def (n : ℕ) (κ : Type*) (k : ℕ) :
    prefixDistinctEvent n κ k =
      {f | ∀ i j : Fin n, i.val < k → j.val < k → f i = f j → i = j} :=
  rfl

@[grind =]
theorem mem_prefixDistinctEvent_iff {n : ℕ} {κ : Type*} {k : ℕ} {f : Fin n → κ} :
    f ∈ prefixDistinctEvent n κ k ↔
      ∀ i j : Fin n, i.val < k → j.val < k → f i = f j → i = j :=
  Iff.rfl

/-- The empty prefix `k = 0` imposes no collisions, so `prefixDistinctEvent n κ 0 = Set.univ`. -/
@[simp]
theorem prefixDistinctEvent_zero (n : ℕ) (κ : Type*) :
    prefixDistinctEvent n κ 0 = Set.univ := by
  ext f; simp [mem_prefixDistinctEvent_iff]

/-- A prefix of length `k + 1` is pairwise distinct if and only if the length-`k` prefix is
pairwise distinct and the `k`-th coordinate differs from all earlier ones. -/
theorem prefixDistinctEvent_succ {n : ℕ} (κ : Type*) (k : Fin n) :
    prefixDistinctEvent n κ (k.val + 1) =
      prefixDistinctEvent n κ k.val ∩ distinctFromPrevEvent n κ k := by
  ext f
  simp only [mem_prefixDistinctEvent_iff, Set.mem_inter_iff, mem_distinctFromPrevEvent_iff]
  constructor
  · intro hf
    refine ⟨fun i j hi hj hij ↦ hf i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hij,
      fun j hjk hEq ↦ ?_⟩
    exact hjk.ne (hf k j (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hjk) hEq).symm
  · rintro ⟨hpref, hdist⟩ i j hi hj hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact hpref i j hi' hj' hij
      · have hjk : j = k := Fin.ext hj'
        subst hjk
        exact absurd hij.symm (hdist i hi')
    · have hik : i = k := Fin.ext hi'
      subst hik
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact absurd hij (hdist j hj')
      · exact (Fin.ext hj').symm

/-- Pairwise distinctness on the prefix of length `k` equals the intersection of the sequential
non-collision events over indices `j.val < k`. -/
theorem prefixDistinctEvent_eq_iInter_distinctFromPrevEvent (n : ℕ) (κ : Type*) (k : ℕ) :
    prefixDistinctEvent n κ k = ⋂ (j : Fin n) (_ : j.val < k), distinctFromPrevEvent n κ j := by
  ext f
  simp only [mem_prefixDistinctEvent_iff, Set.mem_iInter, mem_distinctFromPrevEvent_iff]
  constructor
  · intro hf i hi j hji hEq
    exact hji.ne (hf i j hi (lt_trans hji hi) hEq).symm
  · intro hf i j hi hj hEq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hEq.symm (hf j hj i hij)
    · rfl
    · exact absurd hEq (hf i hi j hji)

/-- Pairwise distinctness on all `n` coordinates coincides with `Function.Injective`. -/
theorem prefixDistinctEvent_self_eq_injective (n : ℕ) (κ : Type*) :
    prefixDistinctEvent n κ n = {f : Fin n → κ | Function.Injective f} := by
  ext f; simp [mem_prefixDistinctEvent_iff, Function.Injective]

/-- Injectivity on `Fin n → κ` equals the intersection of all sequential non-collision events. -/
theorem injective_eq_iInter_distinctFromPrevEvent (n : ℕ) (κ : Type*) :
    {f : Fin n → κ | Function.Injective f} = ⋂ k : Fin n, distinctFromPrevEvent n κ k := by
  rw [← prefixDistinctEvent_self_eq_injective, prefixDistinctEvent_eq_iInter_distinctFromPrevEvent]
  ext f; simp

private noncomputable def prefixDistinctEquiv {n k : ℕ} (hk : k ≤ n) (κ : Type*) :
    {f : Fin n → κ // f ∈ prefixDistinctEvent n κ k} ≃
      (Fin k ↪ κ) × (Fin (n - k) → κ) :=
  { toFun := fun ⟨f, hf⟩ ↦
      (⟨fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun i j hEq ↦
        Fin.ext (Fin.mk.inj (hf ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ i.isLt j.isLt hEq))⟩,
      fun j ↦ f ⟨k + j.val, by omega⟩)
    invFun := fun ⟨e, g⟩ ↦
      ⟨fun i ↦ if hi : i.val < k then e ⟨i.val, hi⟩ else g ⟨i.val - k, by omega⟩,
        fun i j hi hj hEq ↦ by
          simp only [dite_eq_left hi, dite_eq_left hj] at hEq
          exact Fin.ext (Fin.mk.inj (e.injective hEq))⟩
    left_inv := fun ⟨f, _⟩ ↦ by
      apply Subtype.ext; funext i
      by_cases hi : i.val < k
      · simp only [dite_eq_left hi]; rfl
      · simp only [dite_eq_right hi]
        congr 1; apply Fin.ext; change k + (i.val - k) = i.val; omega
    right_inv := fun ⟨e, g⟩ ↦ by
      apply Prod.ext
      · ext i; simp
      · funext j
        have hj : ¬ (k + j.val < k) := by omega
        simp only [dite_eq_right hj]
        congr 1; apply Fin.ext; change k + j.val - k = j.val; omega }

private theorem ennreal_div_mul_div_comm (a b c d : ℝ≥0∞)
    (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inl hb0) (.inl hbtop)]
  ring

private theorem ennreal_div_pow_of_ne_zero_ne_top (a b : ℝ≥0∞) (m : ℕ)
    (hb0 : b ≠ 0) (hbtop : b ≠ ∞) :
    (a / b) ^ m = a ^ m / b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih,
      ennreal_div_mul_div_comm _ _ _ _ (pow_ne_zero m hb0) (ENNReal.pow_ne_top hbtop)]

/-- Exact probability that the first `k` coordinates of a uniform map `Fin n → κ` are pairwise
distinct, for any `k ≤ n`. -/
theorem uniformOn_prefixDistinctEvent_eq {n k : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (hk : k ≤ n) :
    uniformOn (Set.univ : Set (Fin n → κ)) (prefixDistinctEvent n κ k) =
      (Fintype.card κ).descFactorial k / (Fintype.card κ : ℝ≥0∞) ^ k := by
  classical
  have hcard : Fintype.card {f : Fin n → κ // f ∈ prefixDistinctEvent n κ k} =
      (Fintype.card κ).descFactorial k * Fintype.card κ ^ (n - k) := by
    rw [Fintype.card_congr (prefixDistinctEquiv hk κ), Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  have hpow0 : (Fintype.card κ : ℝ≥0∞) ^ (n - k) ≠ 0 := pow_ne_zero _ hκ0
  have hpowtop : (Fintype.card κ : ℝ≥0∞) ^ (n - k) ≠ ∞ := by simp
  rw [uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Set.fintypeCard_eq_ncard,
    hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hden : (Fintype.card κ : ℝ≥0∞) ^ n =
      (Fintype.card κ : ℝ≥0∞) ^ k * (Fintype.card κ : ℝ≥0∞) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hden]
  exact ENNReal.mul_div_mul_right _ _ hpow0 hpowtop

/-- Exact conditional step probability that the `k`-th sample avoids all `k` earlier samples given
that the first `k` samples are pairwise distinct, provided `k < Fintype.card κ`. -/
theorem cond_distinctFromPrevEvent_prefixDistinctEvent {n : ℕ} {κ : Type*} [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (k : Fin n) (hk : k.val < Fintype.card κ) :
    (uniformOn (Set.univ : Set (Fin n → κ)))[
        distinctFromPrevEvent n κ k | prefixDistinctEvent n κ k.val] =
      ((Fintype.card κ - k.val : ℕ) : ℝ≥0∞) / Fintype.card κ := by
  have hmeas : MeasurableSet (prefixDistinctEvent n κ k.val) := (Set.toFinite _).measurableSet
  rw [cond_apply hmeas, ← prefixDistinctEvent_succ,
    uniformOn_prefixDistinctEvent_eq (Nat.le_of_lt k.isLt),
    uniformOn_prefixDistinctEvent_eq k.isLt,
    Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  have hdf0 : ((Fintype.card κ).descFactorial k.val : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_of_lt hk)).ne'
  have hpow0 : (Fintype.card κ : ℝ≥0∞) ^ k.val ≠ 0 := pow_ne_zero _ hκ0
  have hpowtop : (Fintype.card κ : ℝ≥0∞) ^ k.val ≠ ∞ := by simp
  have hquot_ne0 :
      ((Fintype.card κ).descFactorial k.val : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ k.val ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hdf0, hpowtop⟩
  have hquot_netop :
      ((Fintype.card κ).descFactorial k.val : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ k.val ≠ ∞ :=
    ENNReal.div_ne_top (by simp) hpow0
  calc
    (((Fintype.card κ).descFactorial k.val : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ k.val)⁻¹ *
        (((Fintype.card κ - k.val : ℕ) : ℝ≥0∞) * ((Fintype.card κ).descFactorial k.val : ℝ≥0∞) /
          ((Fintype.card κ : ℝ≥0∞) ^ k.val * Fintype.card κ))
      = (((Fintype.card κ).descFactorial k.val : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ k.val)⁻¹ *
          ((((Fintype.card κ).descFactorial k.val : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ k.val) *
            (((Fintype.card κ - k.val : ℕ) : ℝ≥0∞) / Fintype.card κ)) := by
        congr 1
        rw [ennreal_div_mul_div_comm _ _ _ _ hpow0 hpowtop,
          mul_comm ((Fintype.card κ).descFactorial k.val : ℝ≥0∞)]
    _ = ((Fintype.card κ - k.val : ℕ) : ℝ≥0∞) / Fintype.card κ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hquot_ne0 hquot_netop, one_mul]

/-- Chain-rule product factorization of the injectivity probability into sequential conditional
non-collision probabilities for `n ≤ Fintype.card κ`. -/
theorem uniformOn_injective_eq_prod_cond {n : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (hn : n ≤ Fintype.card κ) :
    uniformOn (Set.univ : Set (Fin n → κ)) {f | Function.Injective f} =
      ∏ k : Fin n, (uniformOn (Set.univ : Set (Fin n → κ)))[
        distinctFromPrevEvent n κ k | prefixDistinctEvent n κ k.val] := by
  have hprod :
      ∏ k : Fin n, (uniformOn (Set.univ : Set (Fin n → κ)))[
          distinctFromPrevEvent n κ k | prefixDistinctEvent n κ k.val] =
        ∏ k : Fin n, ((Fintype.card κ - k.val : ℕ) : ℝ≥0∞) / Fintype.card κ :=
    Finset.prod_congr rfl fun k _ ↦
      cond_distinctFromPrevEvent_prefixDistinctEvent k (lt_of_lt_of_le k.isLt hn)
  rw [hprod, Fin.prod_univ_eq_prod_range
    (fun k ↦ ((Fintype.card κ - k : ℕ) : ℝ≥0∞) / Fintype.card κ),
    TauCeti.Probability.uniformOn_injective_apply_eq, Fintype.card_fin]
  have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  have hκtop : (Fintype.card κ : ℝ≥0∞) ≠ ∞ := by simp
  have haux : ∀ m : ℕ,
      ((Fintype.card κ).descFactorial m : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) ^ m =
        ∏ k ∈ Finset.range m, ((Fintype.card κ - k : ℕ) : ℝ≥0∞) / Fintype.card κ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ,
        ennreal_div_mul_div_comm _ _ _ _ (pow_ne_zero m hκ0) (ENNReal.pow_ne_top hκtop),
        mul_comm ((Fintype.card κ).descFactorial m : ℝ≥0∞)]
  exact haux n

/-- Exact real-valued probability that a uniform random map `ι → κ` is injective. -/
theorem uniformOn_injective_toReal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | Function.Injective f}).toReal =
      ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  rw [TauCeti.Probability.uniformOn_injective_apply_eq, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Exact real-valued probability that a uniform random map `ι → κ` has a collision. -/
theorem uniformOn_not_injective_toReal {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal =
      1 - ((Fintype.card κ).descFactorial (Fintype.card ι) : ℝ) /
        (Fintype.card κ : ℝ) ^ Fintype.card ι := by
  rw [TauCeti.Probability.uniformOn_not_injective_apply_eq,
    ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [← TauCeti.Probability.uniformOn_injective_apply_eq]
  exact prob_le_one

private theorem descFactorial_div_pow_eq_prod (N m : ℕ) (hN : 0 < N) :
    (N.descFactorial m : ℝ) / (N : ℝ) ^ m =
      ∏ k ∈ Finset.range m, (1 - (k : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    by_cases hm : m ≤ N
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hm, pow_succ]
      have hfac : (1 : ℝ) - (m : ℝ) / (N : ℝ) = ((N : ℝ) - (m : ℝ)) / (N : ℝ) := by
        field_simp [hN0]
      rw [hfac]; ring
    · have hlt : N < m := Nat.lt_of_not_ge hm
      rw [Nat.descFactorial_of_lt (Nat.lt_succ_of_lt hlt), Nat.descFactorial_of_lt hlt]
      simp

/-- Product form of the exact real-valued injectivity probability, valid for all finite types
`ι` and nonempty finite `κ` (including the pigeonhole regime `Fintype.card κ < Fintype.card ι`). -/
theorem uniformOn_injective_toReal_eq_prod {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | Function.Injective f}).toReal =
      ∏ k ∈ Finset.range (Fintype.card ι), (1 - (k : ℝ) / (Fintype.card κ : ℝ)) := by
  rw [uniformOn_injective_toReal]
  exact descFactorial_div_pow_eq_prod (Fintype.card κ) (Fintype.card ι) Fintype.card_pos

/-- Product form of the exact real-valued birthday collision probability, valid for all finite
types `ι` and nonempty finite `κ`. -/
theorem uniformOn_not_injective_toReal_eq_one_sub_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal =
      1 - ∏ k ∈ Finset.range (Fintype.card ι), (1 - (k : ℝ) / (Fintype.card κ : ℝ)) := by
  rw [uniformOn_not_injective_toReal,
    descFactorial_div_pow_eq_prod (Fintype.card κ) (Fintype.card ι) Fintype.card_pos]

/-- Pigeonhole certainty in `ℝ≥0∞`: if `Fintype.card κ < Fintype.card ι`, a uniform random map
`ι → κ` collides with probability `1`. -/
theorem uniformOn_not_injective_eq_one_of_lt {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (h : Fintype.card κ < Fintype.card ι) :
    uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} = 1 := by
  rw [TauCeti.Probability.uniformOn_not_injective_apply_eq, Nat.descFactorial_of_lt h]; simp

/-- Pigeonhole certainty in `ℝ`: if `Fintype.card κ < Fintype.card ι`, the real-valued collision
probability is `1`. -/
theorem uniformOn_not_injective_toReal_eq_one_of_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (h : Fintype.card κ < Fintype.card ι) :
    (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal = 1 := by
  rw [uniformOn_not_injective_eq_one_of_lt h, ENNReal.toReal_one]

/-- For a positive alphabet size `N`, the no-collision ratio `N.descFactorial m / N ^ m` is
antitone in the sample size `m`. -/
theorem descFactorial_div_pow_antitone {N : ℕ} (hN : 0 < N) :
    Antitone (fun m : ℕ ↦ (N.descFactorial m : ℝ) / (N : ℝ) ^ m) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  have hdiv :
      ((N - m : ℕ) : ℝ) * (N.descFactorial m : ℝ) / ((N : ℝ) ^ m * (N : ℝ)) =
        (((N - m : ℕ) : ℝ) / (N : ℝ)) * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m) := by
    ring
  rw [hdiv]
  have hfac : ((N - m : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]; exact_mod_cast Nat.sub_le N m
  have hnonneg : 0 ≤ (N.descFactorial m : ℝ) / (N : ℝ) ^ m := by positivity
  calc
    (((N - m : ℕ) : ℝ) / (N : ℝ)) * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m)
      ≤ 1 * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m) := mul_le_mul_of_nonneg_right hfac hnonneg
    _ = (N.descFactorial m : ℝ) / (N : ℝ) ^ m := one_mul _

/-- For a positive alphabet size `N`, the birthday collision probability
`1 - N.descFactorial m / N ^ m` is monotone in the sample size `m`. -/
theorem one_sub_descFactorial_div_pow_monotone {N : ℕ} (hN : 0 < N) :
    Monotone (fun m : ℕ ↦ 1 - (N.descFactorial m : ℝ) / (N : ℝ) ^ m) :=
  fun _ _ hmn ↦ sub_le_sub_left (descFactorial_div_pow_antitone hN hmn) 1

/-- Strict monotonicity of the birthday collision probability on `1 ≤ m < n ≤ N + 1` whenever
`2 ≤ N`. -/
theorem one_sub_descFactorial_div_pow_strictMonoOn {N m n : ℕ} (hN : 2 ≤ N)
    (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N + 1) :
    1 - (N.descFactorial m : ℝ) / (N : ℝ) ^ m <
      1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
  have hNpos : 0 < N := by omega
  have hstep :
      (N.descFactorial (m + 1) : ℝ) / (N : ℝ) ^ (m + 1) <
        (N.descFactorial m : ℝ) / (N : ℝ) ^ m := by
    have hNRpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hmN : m ≤ N := by omega
    have hdfpos : (0 : ℝ) < (N.descFactorial m : ℝ) / (N : ℝ) ^ m :=
      div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmN)) (pow_pos hNRpos m)
    have hfac : ((N - m : ℕ) : ℝ) / (N : ℝ) < 1 := by
      rw [div_lt_one hNRpos]; exact_mod_cast Nat.sub_lt hNpos hm
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have hdiv :
        ((N - m : ℕ) : ℝ) * (N.descFactorial m : ℝ) / ((N : ℝ) ^ m * (N : ℝ)) =
          (((N - m : ℕ) : ℝ) / (N : ℝ)) * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m) := by
      ring
    rw [hdiv]
    calc
      (((N - m : ℕ) : ℝ) / (N : ℝ)) * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m)
        < 1 * ((N.descFactorial m : ℝ) / (N : ℝ) ^ m) := mul_lt_mul_of_pos_right hfac hdfpos
      _ = (N.descFactorial m : ℝ) / (N : ℝ) ^ m := one_mul _
  have hle :
      (N.descFactorial n : ℝ) / (N : ℝ) ^ n ≤
        (N.descFactorial (m + 1) : ℝ) / (N : ℝ) ^ (m + 1) :=
    descFactorial_div_pow_antitone hNpos (Nat.succ_le_of_lt hmn)
  linarith

private noncomputable def distinctAtTwoEquiv {n : ℕ} (hn : 3 ≤ n) (κ : Type*) :
    {f : Fin n → κ // f ∈ distinctFromPrevEvent n κ ⟨2, by omega⟩} ≃
      {p : κ × κ × κ // p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1} × (Fin (n - 3) → κ) :=
  { toFun := fun ⟨f, hf⟩ ↦
      (⟨(f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩),
        ⟨hf ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)),
         hf ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))⟩⟩,
        fun j ↦ f ⟨3 + j.val, by omega⟩)
    invFun := fun ⟨⟨(a, b, c), hc⟩, g⟩ ↦
      ⟨fun i ↦
        if hi0 : i.val = 0 then a
        else if hi1 : i.val = 1 then b
        else if hi2 : i.val = 2 then c
        else g ⟨i.val - 3, by omega⟩,
        fun j hj ↦ by
          have hj2 : j.val < 2 := hj
          by_cases hj0 : j.val = 0
          · simp [hj0, hc.1]
          · have hj1 : j.val = 1 := by omega
            simp [hj1, hc.2]⟩
    left_inv := fun ⟨f, _⟩ ↦ by
      apply Subtype.ext; funext i
      by_cases h0 : i.val = 0
      · simp only [dite_eq_left h0]; congr 1; exact Fin.ext h0.symm
      · by_cases h1 : i.val = 1
        · simp only [dite_eq_right h0, dite_eq_left h1]; congr 1; exact Fin.ext h1.symm
        · by_cases h2 : i.val = 2
          · simp only [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
            congr 1; exact Fin.ext h2.symm
          · simp only [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
            congr 1; apply Fin.ext; change 3 + (i.val - 3) = i.val; omega
    right_inv := fun ⟨⟨(a, b, c), hc⟩, g⟩ ↦ by
      apply Prod.ext
      · apply Subtype.ext; simp
      · funext j
        have h0 : ¬ (3 + j.val = 0) := by omega
        have h1 : ¬ (3 + j.val = 1) := by omega
        have h2 : ¬ (3 + j.val = 2) := by omega
        simp only [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
        congr 1; apply Fin.ext; change 3 + j.val - 3 = j.val; omega }

private theorem card_triple_third_ne (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Fintype.card {p : κ × κ × κ // p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1} =
      Fintype.card κ * (Fintype.card κ - 1) ^ 2 := by
  let e : {p : κ × κ × κ // p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1} ≃
      Σ c : κ, {a : κ // a ≠ c} × {b : κ // b ≠ c} :=
    { toFun := fun ⟨(a, b, c), ha, hb⟩ ↦ ⟨c, ⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩
      invFun := fun ⟨c, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b, c), ha.symm, hb.symm⟩
      left_inv := fun ⟨(_, _, _), _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hne (c : κ) : Fintype.card {a : κ // a ≠ c} = Fintype.card κ - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [hne, sq]

/-- The sequential non-collision events at indices `1` and `2` are not independent whenever
`3 ≤ n` and `2 ≤ Fintype.card κ`. -/
theorem not_indepSet_distinctFromPrevEvent_one_two {n : ℕ} {κ : Type*} [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (hn : 3 ≤ n) (hκ : 2 ≤ Fintype.card κ) :
    ¬ IndepSet (distinctFromPrevEvent n κ ⟨1, by omega⟩)
        (distinctFromPrevEvent n κ ⟨2, by omega⟩)
        (uniformOn (Set.univ : Set (Fin n → κ))) := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  intro hind
  have hEq := hind.measure_inter_eq_mul
  have hinter :
      distinctFromPrevEvent n κ ⟨1, by omega⟩ ∩ distinctFromPrevEvent n κ ⟨2, by omega⟩ =
        prefixDistinctEvent n κ 3 := by
    rw [prefixDistinctEvent_succ κ ⟨2, by omega⟩, prefixDistinctEvent_succ κ ⟨1, by omega⟩,
      prefixDistinctEvent_succ κ ⟨0, by omega⟩, prefixDistinctEvent_zero,
      distinctFromPrevEvent_zero, Set.univ_inter, Set.univ_inter]
  have h1_eq : distinctFromPrevEvent n κ ⟨1, by omega⟩ = prefixDistinctEvent n κ 2 := by
    rw [prefixDistinctEvent_succ κ ⟨1, by omega⟩, prefixDistinctEvent_succ κ ⟨0, by omega⟩,
      prefixDistinctEvent_zero, distinctFromPrevEvent_zero, Set.univ_inter, Set.univ_inter]
  have hμ1 :
      uniformOn (Set.univ : Set (Fin n → κ)) (distinctFromPrevEvent n κ ⟨1, by omega⟩) =
        (Fintype.card κ).descFactorial 2 / (Fintype.card κ : ℝ≥0∞) ^ 2 := by
    rw [h1_eq, uniformOn_prefixDistinctEvent_eq (by omega)]
  have hμ12 :
      uniformOn (Set.univ : Set (Fin n → κ))
          (distinctFromPrevEvent n κ ⟨1, by omega⟩ ∩ distinctFromPrevEvent n κ ⟨2, by omega⟩) =
        (Fintype.card κ).descFactorial 3 / (Fintype.card κ : ℝ≥0∞) ^ 3 := by
    rw [hinter, uniformOn_prefixDistinctEvent_eq hn]
  have hμ2 :
      uniformOn (Set.univ : Set (Fin n → κ)) (distinctFromPrevEvent n κ ⟨2, by omega⟩) =
        ((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) ^ 2 / (Fintype.card κ : ℝ≥0∞) ^ 2 := by
    have hcard :
        Fintype.card {f : Fin n → κ // f ∈ distinctFromPrevEvent n κ ⟨2, by omega⟩} =
          Fintype.card κ * (Fintype.card κ - 1) ^ 2 * Fintype.card κ ^ (n - 3) := by
      rw [Fintype.card_congr (distinctAtTwoEquiv hn κ), Fintype.card_prod,
        card_triple_third_ne, Fintype.card_fun, Fintype.card_fin]
    have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
    have hpow0 : (Fintype.card κ : ℝ≥0∞) ^ (n - 2) ≠ 0 := pow_ne_zero _ hκ0
    have hpowtop : (Fintype.card κ : ℝ≥0∞) ^ (n - 2) ≠ ∞ := by simp
    rw [uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Set.fintypeCard_eq_ncard,
      hcard, Fintype.card_fun, Fintype.card_fin]
    have hnum :
        Fintype.card κ * (Fintype.card κ - 1) ^ 2 * Fintype.card κ ^ (n - 3) =
          (Fintype.card κ - 1) ^ 2 * Fintype.card κ ^ (n - 2) := by
      have hsub : n - 2 = (n - 3) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have hden : (Fintype.card κ : ℝ≥0∞) ^ n =
        (Fintype.card κ : ℝ≥0∞) ^ 2 * (Fintype.card κ : ℝ≥0∞) ^ (n - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hnum, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hden]
    exact ENNReal.mul_div_mul_right _ _ hpow0 hpowtop
  rw [hμ12, hμ1, hμ2] at hEq
  have hreal := congrArg ENNReal.toReal hEq
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at hreal
  set N : ℕ := Fintype.card κ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc2 : (N.descFactorial 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hdesc3 : (N.descFactorial 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hκ, Nat.cast_sub (by omega)]
    push_cast; ring
  have hsub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hdesc3, hdesc2, hsub1] at hreal
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hκ
    linarith
  field_simp [hN0] at hreal
  have hzero : (N : ℝ) * ((N : ℝ) - 1) = 0 := by nlinarith
  exact mul_ne_zero hN0 hN1 hzero

end SequentialEvents

/-! ### Fixed-Target Match, Distinguished-Person Match, and Strict Domination -/

section MatchEvents

/-- The event that at least one coordinate of `f : ι → κ` hits the fixed target `b : κ`. -/
@[expose]
def fixedMatchEvent (ι : Type*) {κ : Type*} (b : κ) : Set (ι → κ) :=
  {f | ∃ i : ι, f i = b}

theorem fixedMatchEvent_def (ι : Type*) {κ : Type*} (b : κ) :
    fixedMatchEvent ι b = {f | ∃ i : ι, f i = b} :=
  rfl

@[grind =]
theorem mem_fixedMatchEvent_iff {ι κ : Type*} {b : κ} {f : ι → κ} :
    f ∈ fixedMatchEvent ι b ↔ ∃ i : ι, f i = b :=
  Iff.rfl

/-- The complement of `fixedMatchEvent ι b` is the intersection of coordinate avoidance events. -/
theorem compl_fixedMatchEvent_eq_iInter (ι : Type*) {κ : Type*} (b : κ) :
    (fixedMatchEvent ι b)ᶜ = ⋂ i : ι, {f : ι → κ | f i ≠ b} := by
  ext f; simp [mem_fixedMatchEvent_iff]

/-- The event that some coordinate `j ≠ i₀` matches the distinguished coordinate `f i₀`. -/
@[expose]
def personMatchEvent {ι : Type*} (κ : Type*) (i₀ : ι) : Set (ι → κ) :=
  {f | ∃ j : ι, j ≠ i₀ ∧ f j = f i₀}

theorem personMatchEvent_def {ι : Type*} (κ : Type*) (i₀ : ι) :
    personMatchEvent κ i₀ = {f | ∃ j : ι, j ≠ i₀ ∧ f j = f i₀} :=
  rfl

@[grind =]
theorem mem_personMatchEvent_iff {ι κ : Type*} {i₀ : ι} {f : ι → κ} :
    f ∈ personMatchEvent κ i₀ ↔ ∃ j : ι, j ≠ i₀ ∧ f j = f i₀ :=
  Iff.rfl

/-- Any match with a distinguished person `i₀` yields a collision (non-injectivity). -/
theorem personMatchEvent_subset_not_injective {ι κ : Type*} (i₀ : ι) :
    personMatchEvent κ i₀ ⊆ {f : ι → κ | ¬ Function.Injective f} := by
  rintro f ⟨j, hji, hEq⟩ hinj
  exact hji (hinj hEq)

section MatchIndependence

variable {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Under `uniformOn Set.univ`, the single-coordinate avoidance events `{f | f i ≠ b}` are
mutually independent across `i : ι`. -/
theorem iIndepSet_eval_ne_uniformOn_univ (b : κ) :
    iIndepSet (fun i : ι ↦ {f : ι → κ | f i ≠ b}) (uniformOn (Set.univ : Set (ι → κ))) := by
  have hmeas : ∀ i : ι, MeasurableSet {f : ι → κ | f i ≠ b} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  rw [iIndepSet_iff_meas_biInter hmeas]
  intro S
  have hfun := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_eval_uniformOn_univ (ι := ι) (κ := κ))) S
    (sets := fun _ : ι ↦ ({b} : Set κ)ᶜ)
    (fun _ _ ↦ (measurableSet_singleton b).compl)
  simpa [Set.preimage] using hfun

end MatchIndependence

section MatchProbabilities

private theorem uniformOn_eval_ne_eq {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (i : ι) (b : κ) :
    uniformOn (Set.univ : Set (ι → κ)) {f : ι → κ | f i ≠ b} =
      ((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) / Fintype.card κ := by
  have hpre : {f : ι → κ | f i ≠ b} = (fun f : ι → κ ↦ f i) ⁻¹' ({b} : Set κ)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b).compl,
    map_eval_uniformOn_univ, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Exact probability that no coordinate hits the fixed target `b : κ`. -/
theorem uniformOn_compl_fixedMatchEvent_eq (b : κ) :
    uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b)ᶜ =
      (((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) / Fintype.card κ) ^ Fintype.card ι := by
  rw [compl_fixedMatchEvent_eq_iInter]
  have hinter :
      (⋂ i : ι, {f : ι → κ | f i ≠ b}) =
        ⋂ i ∈ (Finset.univ : Finset ι), {f : ι → κ | f i ≠ b} := by
    ext f; simp
  rw [hinter, (iIndepSet_eval_ne_uniformOn_univ (ι := ι) b).meas_biInter Finset.univ]
  simp [uniformOn_eval_ne_eq]

/-- Exact probability that at least one coordinate hits the fixed target `b : κ`. -/
theorem uniformOn_fixedMatchEvent_eq (b : κ) :
    uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b) =
      1 - (((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) / Fintype.card κ) ^ Fintype.card ι := by
  have hcompl :
      uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b) =
        1 - uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b)ᶜ := by
    have h := prob_compl_eq_one_sub (μ := uniformOn (Set.univ : Set (ι → κ)))
      (s := (fixedMatchEvent ι b)ᶜ) (Set.toFinite _).measurableSet
    simpa only [compl_compl] using h
  rw [hcompl, uniformOn_compl_fixedMatchEvent_eq]

/-- Exact real-valued probability that no coordinate hits the fixed target `b : κ`. -/
theorem uniformOn_compl_fixedMatchEvent_toReal (b : κ) :
    (uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b)ᶜ).toReal =
      (((Fintype.card κ - 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  rw [uniformOn_compl_fixedMatchEvent_eq, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Exact real-valued probability that at least one coordinate hits the fixed target `b : κ`. -/
theorem uniformOn_fixedMatchEvent_toReal (b : κ) :
    (uniformOn (Set.univ : Set (ι → κ)) (fixedMatchEvent ι b)).toReal =
      1 - (((Fintype.card κ - 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)) ^ Fintype.card ι := by
  rw [uniformOn_fixedMatchEvent_eq, ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [← uniformOn_compl_fixedMatchEvent_eq (ι := ι) b]
  exact prob_le_one

private noncomputable def complPersonMatchEquiv (i₀ : ι) :
    {f : ι → κ // f ∈ (personMatchEvent κ i₀)ᶜ} ≃
      Σ b : κ, {j : ι // j ≠ i₀} → {x : κ // x ≠ b} := by
  classical
  exact
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨f i₀, fun j ↦ ⟨f j.val, fun hEq ↦ hf ⟨j.val, j.property, hEq⟩⟩⟩
      invFun := fun ⟨b, g⟩ ↦
        ⟨fun j ↦ if hj : j = i₀ then b else (g ⟨j, hj⟩).val, by
          rintro ⟨j, hji, hEq⟩
          simp only [dite_eq_right hji, dite_true] at hEq
          exact (g ⟨j, hji⟩).property hEq⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        apply Subtype.ext; funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [dite_eq_right hj]
      right_inv := fun ⟨b, g⟩ ↦ by
        dsimp only
        have h1 : (if hj : i₀ = i₀ then b else (g ⟨i₀, hj⟩).val) = b := dite_eq_left rfl
        refine Sigma.ext h1 (Function.hfunext rfl fun j₁ j₂ hj ↦ ?_)
        cases hj
        exact (Subtype.heq_iff_coe_eq (fun _ ↦
          by dsimp only; rw [h1])).mpr (dite_eq_right j₁.property) }

/-- Exact probability that no other coordinate matches the distinguished coordinate `i₀`. -/
theorem uniformOn_compl_personMatchEvent_eq (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)ᶜ =
      (((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) / Fintype.card κ) ^ (Fintype.card ι - 1) := by
  classical
  have hcard :
      Fintype.card {f : ι → κ // f ∈ (personMatchEvent κ i₀)ᶜ} =
        Fintype.card κ * (Fintype.card κ - 1) ^ (Fintype.card ι - 1) := by
    rw [Fintype.card_congr (complPersonMatchEquiv i₀), Fintype.card_sigma]
    have hterm : ∀ b : κ,
        Fintype.card ({j : ι // j ≠ i₀} → {x : κ // x ≠ b}) =
          (Fintype.card κ - 1) ^ (Fintype.card ι - 1) := by
      intro b
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp
    simp [hterm]
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hκ0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := by simp
  have hκtop : (Fintype.card κ : ℝ≥0∞) ≠ ∞ := by simp
  rw [uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Set.fintypeCard_eq_ncard,
    hcard, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hden : (Fintype.card κ : ℝ≥0∞) ^ Fintype.card ι =
      (Fintype.card κ : ℝ≥0∞) * (Fintype.card κ : ℝ≥0∞) ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hι]
  rw [hden, ENNReal.mul_div_mul_left _ _ hκ0 hκtop,
    ennreal_div_pow_of_ne_zero_ne_top _ _ _ hκ0 hκtop]

/-- Exact probability that some other coordinate matches the distinguished coordinate `i₀`. -/
theorem uniformOn_personMatchEvent_eq (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) =
      1 - (((Fintype.card κ - 1 : ℕ) : ℝ≥0∞) / Fintype.card κ) ^ (Fintype.card ι - 1) := by
  have hcompl :
      uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) =
        1 - uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)ᶜ := by
    have h := prob_compl_eq_one_sub (μ := uniformOn (Set.univ : Set (ι → κ)))
      (s := (personMatchEvent κ i₀)ᶜ) (Set.toFinite _).measurableSet
    simpa only [compl_compl] using h
  rw [hcompl, uniformOn_compl_personMatchEvent_eq]

/-- Exact real-valued probability that no other coordinate matches `i₀`. -/
theorem uniformOn_compl_personMatchEvent_toReal (i₀ : ι) :
    (uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)ᶜ).toReal =
      (((Fintype.card κ - 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)) ^ (Fintype.card ι - 1) := by
  rw [uniformOn_compl_personMatchEvent_eq, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Exact real-valued probability that some other coordinate matches `i₀`. -/
theorem uniformOn_personMatchEvent_toReal (i₀ : ι) :
    (uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)).toReal =
      1 - (((Fintype.card κ - 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)) ^ (Fintype.card ι - 1) := by
  rw [uniformOn_personMatchEvent_eq, ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [← uniformOn_compl_personMatchEvent_eq (κ := κ) i₀]
  exact prob_le_one

end MatchProbabilities

section MatchDomination

/-- Equivalence of the distinguished-person and fixed-target models: the probability that some
person `j ≠ i₀` matches `i₀` in `ι → κ` equals the probability that a uniform sample on
`{j : ι // j ≠ i₀} → κ` hits any fixed target `b : κ`. -/
theorem uniformOn_personMatchEvent_eq_fixedMatchEvent {ι κ : Type*} [Finite ι] [Finite κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (i₀ : ι) (b : κ) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) =
      uniformOn (Set.univ : Set ({j : ι // j ≠ i₀} → κ))
        (fixedMatchEvent {j : ι // j ≠ i₀} b) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [uniformOn_personMatchEvent_eq, uniformOn_fixedMatchEvent_eq]
  simp [Fintype.card_subtype_compl]

/-- Weak domination in `ℝ≥0∞`: matching a distinguished person is always at most as likely as
having some collision among all pairs. -/
theorem uniformOn_personMatchEvent_le_not_injective {ι κ : Type*}
    [MeasurableSpace κ] (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) ≤
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} :=
  measure_mono (personMatchEvent_subset_not_injective i₀)

/-- Weak domination in `ℝ`: matching a distinguished person is always at most as likely as having
some collision among all pairs. -/
theorem uniformOn_personMatchEvent_toReal_le_not_injective {ι κ : Type*}
    [MeasurableSpace κ] (i₀ : ι) :
    (uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)).toReal ≤
      (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (uniformOn_personMatchEvent_le_not_injective i₀)

/-- When `Fintype.card ι = 1`, both the distinguished-person match probability and the collision
probability vanish. -/
theorem uniformOn_personMatchEvent_eq_not_injective_of_card_eq_one {ι κ : Type*}
    [Fintype ι] [Finite κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hι : Fintype.card ι = 1) (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) =
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} ∧
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} = 0 := by
  cases nonempty_fintype κ
  have h1 : uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) = 0 := by
    rw [uniformOn_personMatchEvent_eq, hι]; simp
  have h2 : uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} = 0 := by
    rw [TauCeti.Probability.uniformOn_not_injective_apply_eq, hι, Nat.descFactorial_one, pow_one,
      ENNReal.div_self (by simp) (by simp), tsub_self]
  exact ⟨h1.trans h2.symm, h2⟩

/-- When `Fintype.card ι = 2`, the distinguished-person match probability and the all-pairs
collision probability both equal `1 / Fintype.card κ`. -/
theorem uniformOn_personMatchEvent_eq_not_injective_of_card_eq_two {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hι : Fintype.card ι = 2) (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) =
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} ∧
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} =
        1 / (Fintype.card κ : ℝ≥0∞) := by
  classical
  have hex : ∃ j : ι, j ≠ i₀ := by
    by_contra h
    push Not at h
    have : Subsingleton ι := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have hcard : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨j, hji⟩ := hex
  have hall : ∀ x : ι, x = i₀ ∨ x = j := by
    intro x
    by_contra hx
    push Not at hx
    have hsub : ({i₀, j, x} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
    have hcard3 : ({i₀, j, x} : Finset ι).card = 3 := by
      simp [hji.symm, hx.1.symm, hx.2.symm]
    omega
  have hset1 : personMatchEvent κ i₀ = {f : ι → κ | f j = f i₀} := by
    ext f
    simp only [mem_personMatchEvent_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hki, hEq⟩
      rcases hall k with rfl | rfl
      · exact (hki rfl).elim
      · exact hEq
    · exact fun hEq ↦ ⟨j, hji, hEq⟩
  have hset2 : {f : ι → κ | ¬ Function.Injective f} = {f : ι → κ | f j = f i₀} := by
    ext f
    simp only [Set.mem_ofPred_eq, Function.not_injective_iff]
    constructor
    · rintro ⟨a, b, hab, hne⟩
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact (hne rfl).elim
      · exact hab.symm
      · exact hab
      · exact (hne rfl).elim
    · exact fun hEq ↦ ⟨j, i₀, hEq, hji⟩
  have hval := TauCeti.Probability.uniformOn_apply_eq_apply (ι := ι) (κ := κ) j i₀ hji
  rw [hset1, hset2]
  exact ⟨rfl, hval⟩

/-- Strict domination in `ℝ≥0∞`: whenever `3 ≤ Fintype.card ι` and `2 ≤ Fintype.card κ`, the
distinguished-person match probability is strictly smaller than the all-pairs collision
probability. -/
theorem uniformOn_personMatchEvent_lt_not_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hι : 3 ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ) (i₀ : ι) :
    uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) <
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} := by
  classical
  have hex : ∃ j k : ι, j ≠ i₀ ∧ k ≠ i₀ ∧ j ≠ k := by
    have hcard : 2 ≤ Fintype.card {x : ι // x ≠ i₀} := by
      have hsub : Fintype.card {x : ι // x ≠ i₀} = Fintype.card ι - 1 := by
        rw [Fintype.card_subtype_compl]; simp
      omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {x : ι // x ≠ i₀})
    exact ⟨a.val, b.val, a.property, b.property, fun h ↦ hab (Subtype.ext h)⟩
  obtain ⟨j, k, hji, hki, hjk⟩ := hex
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card κ)
  let f₀ : ι → κ := fun x ↦ if x = i₀ then a else b
  have hf₀_not_inj : f₀ ∈ {f : ι → κ | ¬ Function.Injective f} := by
    intro hinj
    exact hjk (hinj (by simp [f₀, hji, hki] : f₀ j = f₀ k))
  have hf₀_not_match : f₀ ∉ personMatchEvent κ i₀ := by
    rintro ⟨x, hxi, hEq⟩
    simp only [f₀, ite_eq_right hxi, ite_eq_left rfl] at hEq
    exact hab hEq.symm
  have hsub : personMatchEvent κ i₀ ⊆ {f : ι → κ | ¬ Function.Injective f} :=
    personMatchEvent_subset_not_injective i₀
  have hdiff_ne :
      ({f : ι → κ | ¬ Function.Injective f} \ personMatchEvent κ i₀).Nonempty :=
    ⟨f₀, hf₀_not_inj, hf₀_not_match⟩
  have hdiff_pos :
      0 < uniformOn (Set.univ : Set (ι → κ))
        ({f : ι → κ | ¬ Function.Injective f} \ personMatchEvent κ i₀) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hemp := (uniformOn_eq_zero_iff Set.finite_univ).mp hzero
    rw [Set.univ_inter] at hemp
    exact hdiff_ne.ne_empty hemp
  have hadd :
      uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f} =
        uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀) +
          uniformOn (Set.univ : Set (ι → κ))
            ({f : ι → κ | ¬ Function.Injective f} \ personMatchEvent κ i₀) := by
    conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
    exact uniformOn_union Set.finite_univ disjoint_sdiff_self_right
  rw [hadd]
  exact ENNReal.lt_add_right (measure_ne_top _ _) hdiff_pos.ne'

/-- Strict domination in `ℝ`: whenever `3 ≤ Fintype.card ι` and `2 ≤ Fintype.card κ`, the
real-valued distinguished-person match probability is strictly smaller than the real-valued
all-pairs collision probability. -/
theorem uniformOn_personMatchEvent_toReal_lt_not_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hι : 3 ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ) (i₀ : ι) :
    (uniformOn (Set.univ : Set (ι → κ)) (personMatchEvent κ i₀)).toReal <
      (uniformOn (Set.univ : Set (ι → κ)) {f | ¬ Function.Injective f}).toReal :=
  ENNReal.toReal_strict_mono (measure_ne_top _ _)
    (uniformOn_personMatchEvent_lt_not_injective hι hκ i₀)

end MatchDomination

end MatchEvents

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness for `distinctFromPrevEvent` on the nontrivial carrier `Fin 2 → Fin 3`. -/
theorem exists_mem_distinctFromPrevEvent_fin2_fin3 :
    ∃ f : Fin 2 → Fin 3, f ∈ distinctFromPrevEvent 2 (Fin 3) ⟨1, by decide⟩ := by
  refine ⟨fun i ↦ ⟨i.val, by omega⟩, fun j hj ↦ ?_⟩
  have hjv : j.val < 1 := hj
  have hj0 : j = ⟨0, by decide⟩ := by apply Fin.ext; change j.val = 0; omega
  subst hj0; decide

/-- Negative witness for `distinctFromPrevEvent` on the nontrivial carrier `Fin 3 → Fin 2`. -/
theorem exists_not_mem_distinctFromPrevEvent_fin3_fin2 :
    ∃ f : Fin 3 → Fin 2, f ∉ distinctFromPrevEvent 3 (Fin 2) ⟨1, by decide⟩ :=
  ⟨fun _ ↦ 0, fun hf ↦ hf ⟨0, by decide⟩ (by decide) rfl⟩

/-- Positive witness for `prefixDistinctEvent` on the nontrivial carrier `Fin 2 → Fin 3`. -/
theorem exists_mem_prefixDistinctEvent_fin2_fin3 :
    ∃ f : Fin 2 → Fin 3, f ∈ prefixDistinctEvent 2 (Fin 3) 2 :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq)⟩

/-- Negative witness for `prefixDistinctEvent` on the nontrivial carrier `Fin 3 → Fin 2`. -/
theorem exists_not_mem_prefixDistinctEvent_fin3_fin2 :
    ∃ f : Fin 3 → Fin 2, f ∉ prefixDistinctEvent 3 (Fin 2) 3 := by
  refine ⟨fun _ ↦ 0, fun hf ↦ ?_⟩
  exact absurd (hf ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) rfl) (by decide)

/-- Positive witness for `fixedMatchEvent` on the nontrivial carrier `Fin 2 → Fin 3`. -/
theorem exists_mem_fixedMatchEvent_fin2_fin3 :
    ∃ f : Fin 2 → Fin 3, f ∈ fixedMatchEvent (Fin 2) (0 : Fin 3) :=
  ⟨fun _ ↦ 0, ⟨0, rfl⟩⟩

/-- Negative witness for `fixedMatchEvent` on the nontrivial carrier `Fin 3 → Fin 2`. -/
theorem exists_not_mem_fixedMatchEvent_fin3_fin2 :
    ∃ f : Fin 3 → Fin 2, f ∉ fixedMatchEvent (Fin 3) (0 : Fin 2) := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rintro ⟨_, hi⟩
  dsimp only at hi
  exact absurd hi (by decide)

/-- Positive witness for `personMatchEvent` on the nontrivial carrier `Fin 3 → Fin 2`. -/
theorem exists_mem_personMatchEvent_fin3_fin2 :
    ∃ f : Fin 3 → Fin 2, f ∈ personMatchEvent (Fin 2) (0 : Fin 3) :=
  ⟨fun _ ↦ 0, ⟨1, by decide, rfl⟩⟩

/-- Negative witness for `personMatchEvent` on the nontrivial carrier `Fin 2 → Fin 3`. -/
theorem exists_not_mem_personMatchEvent_fin2_fin3 :
    ∃ f : Fin 2 → Fin 3, f ∉ personMatchEvent (Fin 3) (0 : Fin 2) := by
  refine ⟨fun i ↦ ⟨i.val, by omega⟩, ?_⟩
  rintro ⟨j, hj0, hEq⟩
  exact hj0 (Fin.ext (Fin.mk.inj hEq))

end Witnesses

end PaperLib.ProbabilityTheory
