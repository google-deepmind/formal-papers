module

public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Defs

/-!
# Talagrand Positivity and the Ghirlanda–Guerra Pólya Urn Identity

Pure-proofs under standard Lean axioms of:
1. The Ghirlanda–Guerra Pólya urn recurrence (`polyaEvent_real_eq_mul_prod`) for events whose
   pivot replica `0` has all overlaps against `{1, ..., n - 1}` bounded above by a threshold `c`.
2. The elementary harmonic divergence bound (`exists_mul_polyaEvent_gt`), showing that if
   `μ.real {Q | Q_{0, 1} ≤ c} > 0` and the base event has positive measure, then
   `(m + 1) * μ.real (polyaEvent n S₀ c m)` is unbounded as `m → ∞`.
3. Talagrand positivity (`ae_nonneg_overlapCoord_zero_one`): every exchangeable replica overlap law
   satisfying the Ghirlanda–Guerra identities satisfies `0 ≤ Q_{0, 1}` almost surely.

## Main declarations

* `ProbabilityTheory.polyaEvent`
* `ProbabilityTheory.polyaEvent_real_eq_mul_prod`
* `ProbabilityTheory.exists_mul_polyaEvent_gt`
* `ProbabilityTheory.ae_nonneg_overlapCoord_zero_one`
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- The `m`-step Pólya urn event associated to a base `n × n` matrix event `S₀` and threshold `c`:
the upper-left `n × n` principal block lies in `S₀` and `Q_{0, n + j} ≤ c` for `0 ≤ j < m`. -/
def polyaEvent (n : ℕ) (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)) (c : ℝ) (m : ℕ) :
    Set OverlapArray :=
  {Q | overlapPrincipal n Q ∈ S₀ ∧ ∀ j : Fin m, overlapCoord 0 (n + j) Q ≤ c}

/-- Definitional unfolding of `polyaEvent`. -/
lemma polyaEvent_def (n : ℕ) (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)) (c : ℝ) (m : ℕ) :
    polyaEvent n S₀ c m =
      {Q | overlapPrincipal n Q ∈ S₀ ∧ ∀ j : Fin m, overlapCoord 0 (n + j) Q ≤ c} := by rfl

/-- Membership characterization for `polyaEvent`. -/
@[simp, grind =] lemma mem_polyaEvent_iff {n : ℕ}
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} {c : ℝ} {m : ℕ} {Q : OverlapArray} :
    Q ∈ polyaEvent n S₀ c m ↔
      overlapPrincipal n Q ∈ S₀ ∧ ∀ j : Fin m, overlapCoord 0 (n + j) Q ≤ c := by rfl

/-- At `m = 0`, `polyaEvent n S₀ c 0` is the preimage of `S₀` under `overlapPrincipal n`. -/
@[simp] lemma polyaEvent_zero (n : ℕ) (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)) (c : ℝ) :
    polyaEvent n S₀ c 0 = overlapPrincipal n ⁻¹' S₀ := by
  ext Q
  simp [mem_polyaEvent_iff]

/-- Step relation `polyaEvent n S₀ c (m + 1) = polyaEvent n S₀ c m ∩ {Q | Q_{0, n + m} ≤ c}`. -/
lemma polyaEvent_succ (n : ℕ) (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)) (c : ℝ) (m : ℕ) :
    polyaEvent n S₀ c (m + 1) = polyaEvent n S₀ c m ∩ {Q | overlapCoord 0 (n + m) Q ≤ c} := by
  ext Q
  simp only [mem_polyaEvent_iff, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, fun j ↦ h1 j.castSucc⟩, by simpa using h1 (Fin.last m)⟩
  · rintro ⟨⟨h0, h1⟩, hlast⟩
    refine ⟨h0, fun j ↦ ?_⟩
    exact Fin.lastCases (by simpa using hlast) (fun i ↦ h1 i) j

private def polyaBlock {n : ℕ} (hn : 1 ≤ n) (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1))
    (c : ℝ) (m : ℕ) : Set (Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1) :=
  {B | (fun p : Fin n × Fin n ↦ B (Fin.castAdd m p.1, Fin.castAdd m p.2)) ∈ S₀ ∧
    ∀ j : Fin m, (B (⟨0, by omega⟩, Fin.natAdd n j) : ℝ) ≤ c}

private lemma measurableSet_polyaBlock {n : ℕ} (hn : 1 ≤ n)
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} (hS₀ : MeasurableSet S₀) (c : ℝ) (m : ℕ) :
    MeasurableSet (polyaBlock hn S₀ c m) := by
  have hproj : Measurable (fun (B : Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1)
      (p : Fin n × Fin n) ↦ B (Fin.castAdd m p.1, Fin.castAdd m p.2)) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply (Fin.castAdd m p.1, Fin.castAdd m p.2)
  have h1 : MeasurableSet {B : Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1 |
      (fun p : Fin n × Fin n ↦ B (Fin.castAdd m p.1, Fin.castAdd m p.2)) ∈ S₀} :=
    hS₀.preimage hproj
  have h2 : MeasurableSet {B : Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1 |
      ∀ j : Fin m, (B (⟨0, by omega⟩, Fin.natAdd n j) : ℝ) ≤ c} := by
    have heq : {B : Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1 |
        ∀ j : Fin m, (B (⟨0, by omega⟩, Fin.natAdd n j) : ℝ) ≤ c} =
        ⋂ j : Fin m, {B | (B (⟨0, by omega⟩, Fin.natAdd n j) : ℝ) ≤ c} := by
      ext B; simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    let zeroFin : Fin (n + m) := ⟨0, by omega⟩
    exact measurableSet_le
      (continuous_subtypeVal.measurable.comp (measurable_pi_apply (zeroFin, Fin.natAdd n j)))
      measurable_const
  exact h1.inter h2

private lemma preimage_polyaBlock_eq {n : ℕ} (hn : 1 ≤ n)
    (S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)) (c : ℝ) (m : ℕ) :
    overlapPrincipal (n + m) ⁻¹' polyaBlock hn S₀ c m = polyaEvent n S₀ c m := by
  ext Q
  simp only [mem_preimage, polyaBlock, mem_ofPred_eq, mem_polyaEvent_iff, overlapCoord_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · convert h1 using 1
      ext p
      simp [overlapPrincipal_apply]
    · simpa [overlapPrincipal_apply] using h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · convert h1 using 1
      ext p
      simp [overlapPrincipal_apply]
    · simpa [overlapPrincipal_apply] using h2 j

/-- `polyaEvent n S₀ c m` is measurable whenever `S₀` is measurable and `1 ≤ n`. -/
lemma measurableSet_polyaEvent {n : ℕ} (hn : 1 ≤ n)
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} (hS₀ : MeasurableSet S₀) (c : ℝ) (m : ℕ) :
    MeasurableSet (polyaEvent n S₀ c m) := by
  rw [← preimage_polyaBlock_eq hn S₀ c m]
  exact (measurableSet_polyaBlock hn hS₀ c m).preimage (measurable_overlapPrincipal (n + m))

private lemma integral_indicator_one_eq_real {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real s := by
  rw [integral_indicator_const 1 hs, smul_eq_mul, mul_one]

private lemma polyaEvent_real_succ (μ : ProbabilityMeasure OverlapArray)
    (hgg : SatisfiesGhirlandaGuerra μ) {n : ℕ} (hn : 2 ≤ n)
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} (hS₀ : MeasurableSet S₀) {c : ℝ}
    (hSub : ∀ A ∈ S₀, ∀ ℓ : Fin n, 1 ≤ (ℓ : ℕ) → (A (⟨0, by omega⟩, ℓ) : ℝ) ≤ c) (m : ℕ) :
    (μ : Measure OverlapArray).real (polyaEvent n S₀ c (m + 1)) =
      (((n + m : ℝ) - 1 + (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c}) /
        (n + m : ℝ)) * (μ : Measure OverlapArray).real (polyaEvent n S₀ c m) := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  have hn1 : 1 ≤ n := by omega
  let T := polyaBlock hn1 S₀ c m
  have hT : MeasurableSet T := measurableSet_polyaBlock hn1 hS₀ c m
  let Ic : Set (Set.Icc (-1 : ℝ) 1) := {x | (x : ℝ) ≤ c}
  have hIc : MeasurableSet Ic :=
    measurableSet_le continuous_subtypeVal.measurable measurable_const
  let ψ : (Fin (n + m) × Fin (n + m) → Set.Icc (-1 : ℝ) 1) → ℝ := T.indicator (fun _ ↦ (1 : ℝ))
  let f : Set.Icc (-1 : ℝ) 1 → ℝ := Ic.indicator (fun _ ↦ (1 : ℝ))
  have hψm : Measurable ψ := measurable_const.indicator hT
  have hfm : Measurable f := measurable_const.indicator hIc
  have hψb : ∃ M, ∀ x, |ψ x| ≤ M := ⟨1, fun x ↦ by
    by_cases hx : x ∈ T <;> simp [ψ, hx]⟩
  have hfb : ∃ M, ∀ x, |f x| ≤ M := ⟨1, fun x ↦ by
    by_cases hx : x ∈ Ic <;> simp [f, hx]⟩
  have hzero := (satisfiesGhirlandaGuerra_iff.mp hgg) (n + m) (by omega) ψ f hψm hψb hfm hfb
  rw [ghirlandaGuerraDefect_def] at hzero
  have hA_meas : MeasurableSet (polyaEvent n S₀ c m) := measurableSet_polyaEvent hn1 hS₀ c m
  have hA_succ_meas : MeasurableSet (polyaEvent n S₀ c (m + 1)) :=
    measurableSet_polyaEvent hn1 hS₀ c (m + 1)
  have h01_meas : MeasurableSet {Q : OverlapArray | overlapCoord 0 1 Q ≤ c} :=
    measurableSet_le (measurable_overlapCoord 0 1) measurable_const
  have hψ_comp : (fun Q : OverlapArray ↦ ψ (overlapPrincipal (n + m) Q)) =
      (polyaEvent n S₀ c m).indicator (fun _ ↦ (1 : ℝ)) := by
    ext Q
    rw [← preimage_polyaBlock_eq hn1 S₀ c m]
    by_cases hQ : overlapPrincipal (n + m) Q ∈ T <;> simp [ψ, T, hQ]
  have h01_comp : (fun Q : OverlapArray ↦ f (Q (0, 1))) =
      ({Q : OverlapArray | overlapCoord 0 1 Q ≤ c}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext Q
    by_cases hQ : (Q (0, 1) : ℝ) ≤ c <;> simp [f, Ic, overlapCoord_apply, hQ]
  have hsucc_comp : (fun Q : OverlapArray ↦ ψ (overlapPrincipal (n + m) Q) * f (Q (0, n + m))) =
      (polyaEvent n S₀ c (m + 1)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext Q
    rw [polyaEvent_succ, ← preimage_polyaBlock_eq hn1 S₀ c m]
    by_cases hQ1 : overlapPrincipal (n + m) Q ∈ T <;> by_cases hQ2 : (Q (0, n + m) : ℝ) ≤ c <;>
      simp [ψ, f, T, Ic, overlapCoord_apply, hQ1, hQ2]
  have h_int_ψ : ∫ Q, ψ (overlapPrincipal (n + m) Q) ∂μ0 = μ0.real (polyaEvent n S₀ c m) := by
    rw [hψ_comp, integral_indicator_one_eq_real μ0 hA_meas]
  have h_int_f : ∫ Q, f (Q (0, 1)) ∂μ0 = μ0.real {Q | overlapCoord 0 1 Q ≤ c} := by
    rw [h01_comp, integral_indicator_one_eq_real μ0 h01_meas]
  have h_int_succ : ∫ Q, ψ (overlapPrincipal (n + m) Q) * f (Q (0, n + m)) ∂μ0 =
      μ0.real (polyaEvent n S₀ c (m + 1)) := by
    rw [hsucc_comp, integral_indicator_one_eq_real μ0 hA_succ_meas]
  have h_term : ∀ ℓ ∈ Finset.Ico 1 (n + m),
      ∫ Q, ψ (overlapPrincipal (n + m) Q) * f (Q (0, ℓ)) ∂μ0 =
        μ0.real (polyaEvent n S₀ c m) := by
    intro ℓ hℓ
    have hℓ_lo : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
    have hℓ_hi : ℓ < n + m := (Finset.mem_Ico.mp hℓ).2
    have heq : (fun Q : OverlapArray ↦ ψ (overlapPrincipal (n + m) Q) * f (Q (0, ℓ))) =
        fun Q ↦ ψ (overlapPrincipal (n + m) Q) := by
      ext Q
      by_cases hQ : Q ∈ polyaEvent n S₀ c m
      · have hQT : overlapPrincipal (n + m) Q ∈ T := by
          rw [← Set.mem_preimage, preimage_polyaBlock_eq hn1 S₀ c m]
          exact hQ
        have hle : (Q (0, ℓ) : ℝ) ≤ c := by
          by_cases hlt : ℓ < n
          · have hsub := hSub (overlapPrincipal n Q) hQ.1 ⟨ℓ, hlt⟩ hℓ_lo
            simpa [overlapPrincipal_apply] using hsub
          · have hge : n ≤ ℓ := Nat.le_of_not_lt hlt
            have h := hQ.2 ⟨ℓ - n, by omega⟩
            simpa [overlapCoord_apply, Nat.add_sub_cancel' hge] using h
        simp [ψ, f, Ic, hQT, hle]
      · have hQT : overlapPrincipal (n + m) Q ∉ T := by
          rw [← Set.mem_preimage, preimage_polyaBlock_eq hn1 S₀ c m]
          exact hQ
        simp [ψ, hQT]
    rw [heq, h_int_ψ]
  have h_sum : ∑ ℓ ∈ Finset.Ico 1 (n + m),
      ∫ Q, ψ (overlapPrincipal (n + m) Q) * f (Q (0, ℓ)) ∂μ0 =
      ((n + m : ℝ) - 1) * μ0.real (polyaEvent n S₀ c m) := by
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcast : ((n + m - 1 : ℕ) : ℝ) = (n + m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
  change (∫ Q, ψ (overlapPrincipal (n + m) Q) * f (Q (0, n + m)) ∂μ0) -
      (1 / ((n + m : ℕ) : ℝ)) * (∫ Q, ψ (overlapPrincipal (n + m) Q) ∂μ0) *
        (∫ Q, f (Q (0, 1)) ∂μ0) -
      (1 / ((n + m : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 (n + m),
        ∫ Q, ψ (overlapPrincipal (n + m) Q) * f (Q (0, ℓ)) ∂μ0 = 0 at hzero
  rw [h_int_succ, h_int_ψ, h_int_f, h_sum, Nat.cast_add] at hzero
  change μ0.real (polyaEvent n S₀ c (m + 1)) =
    (((n + m : ℝ) - 1 + μ0.real {Q | overlapCoord 0 1 Q ≤ c}) / (n + m : ℝ)) *
      μ0.real (polyaEvent n S₀ c m)
  have hnm : (n + m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsol : μ0.real (polyaEvent n S₀ c (m + 1)) =
      (1 / (n + m : ℝ)) * μ0.real (polyaEvent n S₀ c m) *
        μ0.real {Q | overlapCoord 0 1 Q ≤ c} +
      (1 / (n + m : ℝ)) * (((n + m : ℝ) - 1) * μ0.real (polyaEvent n S₀ c m)) := by
    linarith
  rw [hsol]
  field_simp [hnm]
  ring

/-- **Ghirlanda–Guerra Pólya Urn Product Identity**: if `2 ≤ n` and every array in `S₀` satisfies
`Q_{0, ℓ} ≤ c` for `1 ≤ ℓ < n`, then the `m`-step Pólya urn probability is given explicitly by the
rising product of `((n + j - 1 + θ) / (n + j))` where `θ = μ.real {Q | Q_{0, 1} ≤ c}`. -/
theorem polyaEvent_real_eq_mul_prod (μ : ProbabilityMeasure OverlapArray)
    (hgg : SatisfiesGhirlandaGuerra μ) {n : ℕ} (hn : 2 ≤ n)
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} (hS₀ : MeasurableSet S₀) {c : ℝ}
    (hSub : ∀ A ∈ S₀, ∀ ℓ : Fin n, 1 ≤ (ℓ : ℕ) → (A (⟨0, by omega⟩, ℓ) : ℝ) ≤ c) (m : ℕ) :
    (μ : Measure OverlapArray).real (polyaEvent n S₀ c m) =
      (μ : Measure OverlapArray).real (polyaEvent n S₀ c 0) *
        ∏ j ∈ Finset.range m,
          (((n + j : ℝ) - 1 + (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c}) /
            (n + j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [polyaEvent_real_succ μ hgg hn hS₀ hSub m, ih, Finset.prod_range_succ]
    ring

private lemma telescope_prod_pred_div (n m : ℕ) (hn : 2 ≤ n) :
    ∏ j ∈ Finset.range m, (((n + j : ℝ) - 1) / (n + j : ℝ)) =
      ((n : ℝ) - 1) / ((n + m : ℝ) - 1) := by
  induction m with
  | zero =>
    have hpos : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp [div_self hpos]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_one]
    have hne1 : (n + m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hne2 : (n + m : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hcancel : (n : ℝ) + ((m : ℝ) + 1) - 1 = (n : ℝ) + m := by ring
    rw [hcancel]
    field_simp [hne1, hne2]

private lemma one_add_sum_le_prod_one_add {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (m : ℕ) :
    1 + ∑ j ∈ Finset.range m, u j ≤ ∏ j ∈ Finset.range m, (1 + u j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range m, u j := Finset.sum_nonneg fun j _ ↦ hu j
    have hu_m : 0 ≤ u m := hu m
    have h1 : (1 + ∑ j ∈ Finset.range m, u j) * (1 + u m) ≤
        (∏ j ∈ Finset.range m, (1 + u j)) * (1 + u m) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + (∑ j ∈ Finset.range m, u j + u m) ≤
        (1 + ∑ j ∈ Finset.range m, u j) * (1 + u m) := by
      nlinarith
    exact h2.trans h1

private lemma dyadic_harmonic_lower_bound {b : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    (r : ℝ) / 2 ≤ ∑ j ∈ Finset.range (b * (2 ^ r - 1)), (1 : ℝ) / ((b : ℝ) + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hsplit : b * (2 ^ (r + 1) - 1) = b * (2 ^ r - 1) + b * 2 ^ r := by
      have h1 : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
        rw [pow_succ]; omega
      rw [h1, mul_add]
    rw [hsplit, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, add_div]
    refine add_le_add ih ?_
    have hterm : ∀ i ∈ Finset.range (b * 2 ^ r),
        (1 : ℝ) / ((b : ℝ) * (2 : ℝ) ^ (r + 1)) ≤
          (1 : ℝ) / ((b : ℝ) + ((b * (2 ^ r - 1) + i : ℕ) : ℝ)) := by
      intro i hi
      have hi_lt : i < b * 2 ^ r := Finset.mem_range.mp hi
      have hden_pos : (0 : ℝ) < (b : ℝ) + ((b * (2 ^ r - 1) + i : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
      have hden_le : b + (b * (2 ^ r - 1) + i) ≤ b * 2 ^ (r + 1) := by
        have h1 : b + b * (2 ^ r - 1) = b * 2 ^ r := by
          calc b + b * (2 ^ r - 1) = b * (1 + (2 ^ r - 1)) := by ring
            _ = b * 2 ^ r := by rw [Nat.add_sub_of_le hpow]
        calc b + (b * (2 ^ r - 1) + i) = (b + b * (2 ^ r - 1)) + i := by ring
          _ = b * 2 ^ r + i := by rw [h1]
          _ ≤ b * 2 ^ r + b * 2 ^ r := Nat.add_le_add_left hi_lt.le _
          _ = b * 2 ^ (r + 1) := by rw [pow_succ]; ring
      have hden_le_r : (b : ℝ) + ((b * (2 ^ r - 1) + i : ℕ) : ℝ) ≤
          (b : ℝ) * (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast hden_le
      exact one_div_le_one_div_of_le hden_pos hden_le_r
    have hsum_ge : ∑ _i ∈ Finset.range (b * 2 ^ r),
        (1 : ℝ) / ((b : ℝ) * (2 : ℝ) ^ (r + 1)) ≤
        ∑ i ∈ Finset.range (b * 2 ^ r),
          (1 : ℝ) / ((b : ℝ) + ((b * (2 ^ r - 1) + i : ℕ) : ℝ)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    have hval : ((b * 2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((b : ℝ) * (2 : ℝ) ^ (r + 1))) = 1 / 2 := by
      have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp [hb_ne, h2_ne]
    calc (1 : ℝ) / 2 = ((b * 2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((b : ℝ) * (2 : ℝ) ^ (r + 1))) :=
          hval.symm
      _ ≤ ∑ i ∈ Finset.range (b * 2 ^ r),
            (1 : ℝ) / ((b : ℝ) + ((b * (2 ^ r - 1) + i : ℕ) : ℝ)) := hsum_ge

private lemma polya_prod_factor {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.range m, (((n + j : ℝ) - 1 + θ) / (n + j : ℝ)) =
      (((n : ℝ) - 1) / ((n + m : ℝ) - 1)) *
        ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)) := by
  rw [← telescope_prod_pred_div n m hn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : (n + j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  field_simp [hne]

/-- **Harmonic Divergence of the Pólya Urn Mass**: whenever `2 ≤ n`,
`θ = μ.real {Q_{0, 1} ≤ c} > 0`, and the base event `polyaEvent n S₀ c 0` has strictly positive
measure, `(m + 1) * μ.real (polyaEvent n S₀ c m)` is unbounded above as `m → ∞`. -/
theorem exists_mul_polyaEvent_gt (μ : ProbabilityMeasure OverlapArray)
    (hgg : SatisfiesGhirlandaGuerra μ) {n : ℕ} (hn : 2 ≤ n)
    {S₀ : Set (Fin n × Fin n → Set.Icc (-1 : ℝ) 1)} (hS₀ : MeasurableSet S₀) {c : ℝ}
    (hSub : ∀ A ∈ S₀, ∀ ℓ : Fin n, 1 ≤ (ℓ : ℕ) → (A (⟨0, by omega⟩, ℓ) : ℝ) ≤ c)
    (hpos₀ : 0 < (μ : Measure OverlapArray).real (polyaEvent n S₀ c 0))
    (hθ : 0 < (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c})
    (M : ℝ) :
    ∃ m : ℕ, M < (m + 1 : ℝ) * (μ : Measure OverlapArray).real (polyaEvent n S₀ c m) := by
  set θ : ℝ := (μ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ≤ c}
  set a : ℝ := (μ : Measure OverlapArray).real (polyaEvent n S₀ c 0)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ n - 1 := by omega
  have hcoef_pos : 0 < a * (((n : ℝ) - 1) / (n : ℝ)) :=
    mul_pos hpos₀ (div_pos (by linarith) hn_pos)
  obtain ⟨r, hr⟩ := exists_nat_gt ((2 / θ) * (M / (a * (((n : ℝ) - 1) / (n : ℝ)))))
  refine ⟨(n - 1) * (2 ^ r - 1), ?_⟩
  set m : ℕ := (n - 1) * (2 ^ r - 1)
  rw [polyaEvent_real_eq_mul_prod μ hgg hn hS₀ hSub m, polya_prod_factor hn θ m]
  have hden_pos : (0 : ℝ) < (n + m : ℝ) - 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hratio : 1 / (n : ℝ) ≤ (m + 1 : ℝ) / ((n + m : ℝ) - 1) := by
    rw [div_le_div_iff₀ hn_pos hden_pos]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hu : ∀ j : ℕ, 0 ≤ θ / ((n + j : ℝ) - 1) := fun j ↦ by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact div_nonneg hθ.le (by linarith)
  have hprod_ge : 1 + θ * ((r : ℝ) / 2) ≤
      ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)) := by
    refine le_trans ?_ (one_add_sum_le_prod_one_add hu m)
    have hsum_eq : ∑ j ∈ Finset.range m, θ / ((n + j : ℝ) - 1) =
        θ * ∑ j ∈ Finset.range m, (1 : ℝ) / (((n - 1 : ℕ) : ℝ) + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hsum_eq]
    have hharm := dyadic_harmonic_lower_bound hb r
    exact add_le_add_right (mul_le_mul_of_nonneg_left hharm hθ.le) 1
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)) :=
    Finset.prod_nonneg fun j _ ↦ by linarith [hu j]
  have hstep1 : a * (((n : ℝ) - 1) / (n : ℝ)) * (1 + θ * ((r : ℝ) / 2)) ≤
      (m + 1 : ℝ) * (a * ((((n : ℝ) - 1) / ((n + m : ℝ) - 1)) *
        ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)))) := by
    have hmul : a * (((n : ℝ) - 1) / (n : ℝ)) ≤
        (m + 1 : ℝ) * (a * (((n : ℝ) - 1) / ((n + m : ℝ) - 1))) := by
      have h1 : (0 : ℝ) ≤ a * ((n : ℝ) - 1) := by nlinarith
      calc a * (((n : ℝ) - 1) / (n : ℝ))
          = (a * ((n : ℝ) - 1)) * (1 / (n : ℝ)) := by ring
        _ ≤ (a * ((n : ℝ) - 1)) * ((m + 1 : ℝ) / ((n + m : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hratio h1
        _ = (m + 1 : ℝ) * (a * (((n : ℝ) - 1) / ((n + m : ℝ) - 1))) := by ring
    calc a * (((n : ℝ) - 1) / (n : ℝ)) * (1 + θ * ((r : ℝ) / 2))
        ≤ a * (((n : ℝ) - 1) / (n : ℝ)) *
            ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hprod_ge hcoef_pos.le
      _ ≤ (m + 1 : ℝ) * (a * (((n : ℝ) - 1) / ((n + m : ℝ) - 1))) *
            ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hmul hprod_nonneg
      _ = (m + 1 : ℝ) * (a * ((((n : ℝ) - 1) / ((n + m : ℝ) - 1)) *
            ∏ j ∈ Finset.range m, (1 + θ / ((n + j : ℝ) - 1)))) := by ring
  have hlt : M < a * (((n : ℝ) - 1) / (n : ℝ)) * (1 + θ * ((r : ℝ) / 2)) := by
    set C : ℝ := a * (((n : ℝ) - 1) / (n : ℝ))
    have h2 : (θ / 2) * ((2 / θ) * (M / C)) < (θ / 2) * (r : ℝ) :=
      mul_lt_mul_of_pos_left hr (by positivity)
    have hcancel : (θ / 2) * ((2 / θ) * (M / C)) = M / C := by
      field_simp [hθ.ne']
    have hr' : M / C < θ * ((r : ℝ) / 2) := by
      rw [hcancel] at h2
      linarith
    have hr1 : M / C < 1 + θ * ((r : ℝ) / 2) := by linarith
    have hlt2 := mul_lt_mul_of_pos_left hr1 hcoef_pos
    rwa [mul_div_cancel₀ _ hcoef_pos.ne'] at hlt2
  exact lt_of_lt_of_le hlt hstep1

private lemma finite_support_swap (a b : ℕ) : {k | Equiv.swap a b k ≠ k}.Finite :=
  ({a, b} : Finset ℕ).finite_toSet.subset fun k hk ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hk (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

private lemma psd_card_low_overlap_le {Q : OverlapArray} (hQ : Q ∈ psdOverlapCone)
    {q : ℝ} (hq : q < 0) (k : ℕ) :
    ((Finset.univ.filter fun i : Fin k ↦
      ∀ j : Fin k, j ≠ i → overlapCoord i j Q ≤ q).card : ℝ) ≤ 1 + 1 / (-q) := by
  classical
  let S : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ ∀ j : Fin k, j ≠ i → overlapCoord i j Q ≤ q
  change (S.card : ℝ) ≤ 1 + 1 / (-q)
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero]
    have hneg : 0 < -q := neg_pos.mpr hq
    positivity
  · have hS_pos : 0 < S.card := Nat.pos_of_ne_zero hS
    have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
    let c : Fin k → ℝ := fun i ↦ if i ∈ S then 1 else 0
    have hpsd : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, c i * c j * overlapCoord i j Q :=
      (mem_psdOverlapCone_iff.mp hQ).2 k c
    have hsum_eq : ∑ i : Fin k, ∑ j : Fin k, c i * c j * overlapCoord i j Q =
        ∑ i ∈ S, ∑ j ∈ S, overlapCoord i j Q := by
      calc ∑ i : Fin k, ∑ j : Fin k, c i * c j * overlapCoord i j Q
          = ∑ i : Fin k, if i ∈ S then ∑ j ∈ S, overlapCoord i j Q else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceIte]
                calc ∑ j : Fin k, c i * c j * overlapCoord i j Q
                    = ∑ j : Fin k, if j ∈ S then overlapCoord i j Q else 0 := by
                        refine Finset.sum_congr rfl fun j _ ↦ ?_
                        by_cases hj : j ∈ S <;> simp [c, hi, hj]
                  _ = ∑ j ∈ S, overlapCoord i j Q := by simp [Finset.sum_ite_mem]
              · simp [c, hi]
        _ = ∑ i ∈ S, ∑ j ∈ S, overlapCoord i j Q := by simp [Finset.sum_ite_mem]
    have hbound : ∑ i ∈ S, ∑ j ∈ S, overlapCoord i j Q ≤
        (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * q) := by
      have hinner : ∀ i ∈ S, ∑ j ∈ S, overlapCoord i j Q ≤ 1 + ((S.card : ℝ) - 1) * q := by
        intro i hi
        rw [← Finset.add_sum_erase S (fun j ↦ overlapCoord i j Q) hi]
        have hdiag : overlapCoord i i Q ≤ 1 := by
          rw [overlapCoord_apply]
          exact (Q (i, i)).property.2
        have hoff : ∑ j ∈ S.erase i, overlapCoord i j Q ≤ ((S.card : ℝ) - 1) * q := by
          have hhi : ∀ j : Fin k, j ≠ i → overlapCoord i j Q ≤ q :=
            (Finset.mem_filter.mp hi).2
          calc ∑ j ∈ S.erase i, overlapCoord i j Q
              ≤ ∑ _j ∈ S.erase i, q :=
                Finset.sum_le_sum fun j hj ↦ hhi j (Finset.ne_of_mem_erase hj)
            _ = ((S.erase i).card : ℝ) * q := by simp [Finset.sum_const, nsmul_eq_mul]
            _ = ((S.card : ℝ) - 1) * q := by
                rw [Finset.card_erase_of_mem hi, Nat.cast_sub hS_pos, Nat.cast_one]
        linarith
      calc ∑ i ∈ S, ∑ j ∈ S, overlapCoord i j Q
          ≤ ∑ _i ∈ S, (1 + ((S.card : ℝ) - 1) * q) := Finset.sum_le_sum hinner
        _ = (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcomb : 0 ≤ (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * q) := by
      rw [hsum_eq] at hpsd
      exact hpsd.trans hbound
    have hdiv : 0 ≤ 1 + ((S.card : ℝ) - 1) * q := nonneg_of_mul_nonneg_right hcomb hpos
    have hneg_pos : 0 < -q := neg_pos.mpr hq
    have hmul : ((S.card : ℝ) - 1) * (-q) ≤ 1 := by linarith
    have hle : (S.card : ℝ) - 1 ≤ 1 / (-q) := (le_div_iff₀ hneg_pos).mpr hmul
    linarith

private lemma neg_overlap_measure_zero (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ)
    {q : ℝ} (hq : q < 0) :
    (μ : Measure OverlapArray) {Q | overlapCoord 0 1 Q ≤ q} = 0 := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  obtain ⟨hexch, hpsd⟩ := isReplicaOverlapLaw_iff.mp hrep
  by_contra hne
  have hreal_pos : 0 < μ0.real {Q | overlapCoord 0 1 Q ≤ q} := by
    have h0 : 0 < μ0 {Q | overlapCoord 0 1 Q ≤ q} := pos_iff_ne_zero.mpr hne
    exact ENNReal.toReal_pos h0.ne' (measure_ne_top μ0 _)
  let S₀ : Set (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) := {A | (A (0, 1) : ℝ) ≤ q}
  have hS₀ : MeasurableSet S₀ :=
    measurableSet_le (continuous_subtypeVal.measurable.comp (measurable_pi_apply (0, 1)))
      measurable_const
  have hSub : ∀ A ∈ S₀, ∀ ℓ : Fin 2, 1 ≤ (ℓ : ℕ) → (A (⟨0, by omega⟩, ℓ) : ℝ) ≤ q := by
    intro A hA ℓ hℓ
    have hℓ1 : ℓ = 1 := Fin.ext (by omega)
    have hA' : (A (0, 1) : ℝ) ≤ q := hA
    simpa [hℓ1] using hA'
  have hpolya0 : polyaEvent 2 S₀ q 0 = {Q | overlapCoord 0 1 Q ≤ q} := by
    ext Q; simp [polyaEvent_zero, S₀, overlapCoord_apply]
  have hpos0 : 0 < (μ : Measure OverlapArray).real (polyaEvent 2 S₀ q 0) := by
    rw [hpolya0]; exact hreal_pos
  obtain ⟨m, hm⟩ := exists_mul_polyaEvent_gt μ hgg (n := 2) (by omega) hS₀ hSub
    hpos0 hreal_pos (1 + 1 / (-q))
  let B : Fin (m + 2) → Set OverlapArray := fun i ↦
    {Q | ∀ j : Fin (m + 2), j ≠ i → overlapCoord i j Q ≤ q}
  have hB_meas : ∀ i : Fin (m + 2), MeasurableSet (B i) := fun i ↦ by
    have heq : B i = ⋂ j : Fin (m + 2), ⋂ (_ : j ≠ i), {Q | overlapCoord i j Q ≤ q} := by
      ext Q; simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_overlapCoord i j) measurable_const
  have hB0 : B 0 = polyaEvent 2 S₀ q m := by
    ext Q
    simp only [B, mem_ofPred_eq, Fin.val_zero, mem_polyaEvent_iff, overlapPrincipal_apply, S₀,
      Fin.val_one, overlapCoord_apply]
    constructor
    · intro h
      have h1_ne : (⟨1, by omega⟩ : Fin (m + 2)) ≠ 0 := by
        intro heq
        have hv : (1 : ℕ) = 0 := congrArg Fin.val heq
        omega
      refine ⟨h ⟨1, by omega⟩ h1_ne, fun j ↦ ?_⟩
      exact h ⟨2 + j.val, by omega⟩ (by
        intro heq
        have hv : (2 + j.val : ℕ) = 0 := congrArg Fin.val heq
        omega)
    · rintro ⟨h01, htail⟩ j hj
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 ↦ hj (Fin.ext h0))
      by_cases hj1 : j.val = 1
      · simpa [hj1] using h01
      · have hjge : 2 ≤ j.val := by omega
        have h := htail ⟨j.val - 2, by omega⟩
        simpa [Nat.add_sub_cancel' hjge] using h
  have hBi_eq : ∀ i : Fin (m + 2), μ0.real (B i) = μ0.real (B 0) := by
    intro i
    let τ : Equiv.Perm ℕ := Equiv.swap 0 i.val
    have hpre : permOverlap τ ⁻¹' B 0 = B i := by
      ext Q
      simp only [Set.mem_preimage, B, mem_ofPred_eq, overlapCoord_apply, permOverlap_apply,
        Fin.val_zero]
      constructor
      · intro h j hj
        have hne_val : j.val ≠ i.val := fun heq ↦ hj (Fin.ext heq)
        let j' : ℕ := τ j.val
        have hj'_lt : j' < m + 2 := by
          by_cases hj0 : j.val = 0
          · simp [j', τ, hj0]
          · simp [j', τ, Equiv.swap_apply_of_ne_of_ne hj0 hne_val]
        have hj'_ne : (⟨j', hj'_lt⟩ : Fin (m + 2)) ≠ 0 := by
          intro h0
          have hv : τ j.val = 0 := congrArg Fin.val h0
          have hτi : τ i.val = 0 := Equiv.swap_apply_right 0 i.val
          exact hne_val (τ.injective (hv.trans hτi.symm))
        have hstep := h ⟨j', hj'_lt⟩ hj'_ne
        have hτ0 : τ 0 = i.val := Equiv.swap_apply_left 0 i.val
        have hswap : τ j' = j.val := Equiv.swap_apply_self 0 i.val j.val
        simpa [hτ0, hswap] using hstep
      · intro h j hj
        have hj0 : j.val ≠ 0 := fun heq ↦ hj (Fin.ext heq)
        let k : ℕ := τ j.val
        have hk_lt : k < m + 2 := by
          by_cases hji : j.val = i.val
          · simp [k, τ, hji]
          · simp [k, τ, Equiv.swap_apply_of_ne_of_ne hj0 hji]
        have hk_ne : (⟨k, hk_lt⟩ : Fin (m + 2)) ≠ i := by
          intro hi_eq
          have hv : τ j.val = i.val := congrArg Fin.val hi_eq
          have hτ0 : τ 0 = i.val := Equiv.swap_apply_left 0 i.val
          exact hj0 (τ.injective (hv.trans hτ0.symm))
        have hτ0 : τ 0 = i.val := Equiv.swap_apply_left 0 i.val
        simpa [hτ0, k] using h ⟨k, hk_lt⟩ hk_ne
    have hmap : μ0.map (permOverlap τ) = μ0 := by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg ProbabilityMeasure.toMeasure
          ((isWeaklyExchangeable_iff.mp hexch) τ (finite_support_swap 0 i.val))
    have hmeas_eq : μ0 (B i) = μ0 (B 0) := by
      rw [← hpre, ← Measure.map_apply (measurable_permOverlap τ) (hB_meas 0), hmap]
    simp [Measure.real, hmeas_eq]
  have hint_sum : ∫ Q, (∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q) ∂μ0 =
      (m + 2 : ℝ) * μ0.real (B 0) := by
    have hint : ∀ i : Fin (m + 2),
        Integrable ((B i).indicator (fun _ ↦ (1 : ℝ))) μ0 := fun i ↦
      (integrable_const (1 : ℝ)).indicator (hB_meas i)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    calc ∑ i : Fin (m + 2), ∫ Q, (B i).indicator (fun _ ↦ (1 : ℝ)) Q ∂μ0
        = ∑ i : Fin (m + 2), μ0.real (B i) :=
          Finset.sum_congr rfl fun i _ ↦ integral_indicator_one_eq_real μ0 (hB_meas i)
      _ = ∑ _i : Fin (m + 2), μ0.real (B 0) := Finset.sum_congr rfl fun i _ ↦ hBi_eq i
      _ = (m + 2 : ℝ) * μ0.real (B 0) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  have hae_psd : ∀ᵐ Q ∂μ0, Q ∈ psdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_psdOverlapCone.measurableSet).mpr hpsd
  have hae_le : ∀ᵐ Q ∂μ0,
      (∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q) ≤ 1 + 1 / (-q) := by
    classical
    filter_upwards [hae_psd] with Q hQ
    have hcard_eq : (∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q) =
        ((Finset.univ.filter fun i : Fin (m + 2) ↦
          ∀ j : Fin (m + 2), j ≠ i → overlapCoord i j Q ≤ q).card : ℝ) := by
      calc ∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q
          = ∑ i : Fin (m + 2), if Q ∈ B i then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases h : Q ∈ B i <;> simp [h]
        _ = ((Finset.univ.filter fun i : Fin (m + 2) ↦ Q ∈ B i).card : ℝ) := by
              simp [Finset.sum_boole]
        _ = _ := rfl
    rw [hcard_eq]
    exact psd_card_low_overlap_le hQ hq (m + 2)
  have hint_lhs : Integrable (fun Q ↦ ∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q) μ0 :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hB_meas i)
  have hle_int : (m + 2 : ℝ) * μ0.real (B 0) ≤ 1 + 1 / (-q) := by
    rw [← hint_sum]
    calc ∫ Q, (∑ i : Fin (m + 2), (B i).indicator (fun _ ↦ (1 : ℝ)) Q) ∂μ0
        ≤ ∫ _Q, (1 + 1 / (-q) : ℝ) ∂μ0 :=
          integral_mono_ae hint_lhs (integrable_const _) hae_le
      _ = 1 + 1 / (-q) := by rw [integral_const, probReal_univ, one_smul]
  rw [hB0] at hle_int
  have hnonneg : 0 ≤ μ0.real (polyaEvent 2 S₀ q m) := ENNReal.toReal_nonneg
  have hle_step : (m + 1 : ℝ) * μ0.real (polyaEvent 2 S₀ q m) ≤
      (m + 2 : ℝ) * μ0.real (polyaEvent 2 S₀ q m) := by nlinarith
  linarith

/-- **Talagrand Positivity**: every exchangeable replica overlap law satisfying the
Ghirlanda–Guerra identities satisfies `0 ≤ Q_{0, 1}` almost surely. -/
theorem ae_nonneg_overlapCoord_zero_one (μ : ProbabilityMeasure OverlapArray)
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q := by
  rw [ae_iff]
  have hsub : {Q : OverlapArray | ¬ 0 ≤ overlapCoord 0 1 Q} ⊆
      ⋃ k : ℕ, {Q : OverlapArray | overlapCoord 0 1 Q ≤ -(1 / ((k : ℝ) + 1))} := by
    intro Q hQ
    simp only [mem_ofPred_eq, not_le] at hQ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hQ)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    simp only [mem_ofPred_eq]
    linarith
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  exact neg_overlap_measure_zero μ hrep hgg (neg_neg_of_pos (by positivity))

end ProbabilityTheory
