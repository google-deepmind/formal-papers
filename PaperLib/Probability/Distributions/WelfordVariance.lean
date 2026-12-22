module

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Welford's Online and Batch-Incremental Variance Algorithm

Single-pass online recurrence of Welford (1962) and parallel batch-merge recurrence of
Chan–Golub–LeVeque (1979) for exact computation of the sample size, arithmetic mean, and centered
sum of squares $M_2 = \sum_i (x_i - \bar{x})^2$, together with exact bridge theorems to
`ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleVariance`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Main declarations

* `ProbabilityTheory.WelfordState`: accumulator `(count, mean, m2)` with `@[ext]` extensionality.
* `ProbabilityTheory.WelfordState.empty`, `ProbabilityTheory.WelfordState.push`,
  `ProbabilityTheory.WelfordState.merge`: empty state, Welford single-observation update, and
  Chan–Golub–LeVeque batch merge.
* `ProbabilityTheory.welfordList`, `ProbabilityTheory.welfordList_count`,
  `ProbabilityTheory.welfordList_mean_mul_length`, `ProbabilityTheory.welfordList_mean`,
  `ProbabilityTheory.welfordList_m2`, `ProbabilityTheory.welfordList_append_eq_merge`: exact
  single-pass correctness and batch-merge homomorphism over lists.
* `ProbabilityTheory.welfordFin`, `ProbabilityTheory.welfordFin_count`,
  `ProbabilityTheory.welfordFin_mean_eq_sampleMean`, `ProbabilityTheory.welfordFin_m2_eq_sum_sq`,
  `ProbabilityTheory.welfordFin_m2_div_eq_sampleVariance`,
  `ProbabilityTheory.exists_welfordFin_pos_sampleVariance`: finite-vector exactness and
  non-degenerate witness.

## References

* Sebastian Schaffer, Lukas Exl, *Physics-informed low-rank neural operators with application to
  parametric elliptic PDEs*, arXiv:2509.07687 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Accumulator State and Update Operations -/

/-- Accumulator state `(count, mean, m2)` for Welford's single-pass and Chan–Golub–LeVeque
batch-incremental variance algorithms. -/
@[ext]
structure WelfordState where
  /-- Number of scalar observations accumulated so far. -/
  count : ℕ
  /-- Running arithmetic mean of the accumulated observations. -/
  mean : ℝ
  /-- Running sum of squared deviations from `mean` ($M_2$). -/
  m2 : ℝ

/-- Initial empty accumulator `(0, 0, 0)` for Welford's algorithm. -/
@[expose] def WelfordState.empty : WelfordState := { count := 0, mean := 0, m2 := 0 }

/-- Definitional formula for `WelfordState.empty`. -/
theorem WelfordState.empty_def : WelfordState.empty = { count := 0, mean := 0, m2 := 0 } := rfl

@[simp, grind =] theorem WelfordState.empty_count : WelfordState.empty.count = 0 := rfl

@[simp, grind =] theorem WelfordState.empty_mean : WelfordState.empty.mean = 0 := rfl

@[simp, grind =] theorem WelfordState.empty_m2 : WelfordState.empty.m2 = 0 := rfl

/-- Single-pass Welford online update incorporating one new observation `v : ℝ`. -/
noncomputable def WelfordState.push (st : WelfordState) (v : ℝ) : WelfordState :=
  let n' : ℕ := st.count + 1
  let δ : ℝ := v - st.mean
  let μ' : ℝ := st.mean + δ / (n' : ℝ)
  { count := n', mean := μ', m2 := st.m2 + δ * (v - μ') }

/-- Definitional formula for `WelfordState.push`. -/
theorem WelfordState.push_def (st : WelfordState) (v : ℝ) :
    st.push v =
      let n' : ℕ := st.count + 1
      let δ : ℝ := v - st.mean
      let μ' : ℝ := st.mean + δ / (n' : ℝ)
      { count := n', mean := μ', m2 := st.m2 + δ * (v - μ') } := by rfl

@[simp, grind =]
theorem WelfordState.push_count (st : WelfordState) (v : ℝ) :
    (st.push v).count = st.count + 1 := by rfl

/-- Chan–Golub–LeVeque exact batch merge combining two `WelfordState` accumulators. -/
noncomputable def WelfordState.merge (s₁ s₂ : WelfordState) : WelfordState :=
  if s₁.count = 0 then s₂ else if s₂.count = 0 then s₁ else
    let n : ℕ := s₁.count + s₂.count
    let δ : ℝ := s₂.mean - s₁.mean
    { count := n, mean := s₁.mean + δ * (s₂.count : ℝ) / (n : ℝ),
      m2 := s₁.m2 + s₂.m2 + δ ^ 2 * (s₁.count : ℝ) * (s₂.count : ℝ) / (n : ℝ) }

/-- Definitional formula for `WelfordState.merge`. -/
theorem WelfordState.merge_def (s₁ s₂ : WelfordState) :
    s₁.merge s₂ = if s₁.count = 0 then s₂ else if s₂.count = 0 then s₁ else
      let n : ℕ := s₁.count + s₂.count
      let δ : ℝ := s₂.mean - s₁.mean
      { count := n, mean := s₁.mean + δ * (s₂.count : ℝ) / (n : ℝ),
        m2 := s₁.m2 + s₂.m2 + δ ^ 2 * (s₁.count : ℝ) * (s₂.count : ℝ) / (n : ℝ) } := by rfl

@[simp, grind =]
theorem WelfordState.merge_count (s₁ s₂ : WelfordState) :
    (s₁.merge s₂).count = s₁.count + s₂.count := by
  rw [WelfordState.merge_def]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · rfl

/-- Single-pass Welford fold over a list `xs : List ℝ`. -/
noncomputable def welfordList (xs : List ℝ) : WelfordState :=
  xs.foldl WelfordState.push WelfordState.empty

/-- Definitional formula for `welfordList`. -/
theorem welfordList_def (xs : List ℝ) :
    welfordList xs = xs.foldl WelfordState.push WelfordState.empty := by rfl

@[simp, grind =]
theorem welfordList_nil : welfordList [] = WelfordState.empty := by rfl

@[simp, grind =]
theorem welfordList_append_singleton (xs : List ℝ) (v : ℝ) :
    welfordList (xs ++ [v]) = (welfordList xs).push v := by
  simp [welfordList_def]

/-- Single-pass Welford accumulator over a finite vector `x : Fin N → ℝ`. -/
noncomputable def welfordFin {N : ℕ} (x : Fin N → ℝ) : WelfordState :=
  welfordList (List.ofFn x)

/-- Definitional formula for `welfordFin`. -/
theorem welfordFin_def {N : ℕ} (x : Fin N → ℝ) :
    welfordFin x = welfordList (List.ofFn x) := by rfl

/-! ### Exact List Invariants and Batch-Merge Homomorphism -/

private lemma list_sum_map_sub_sq_shift (xs : List ℝ) {μ : ℝ}
    (hμ : μ * (xs.length : ℝ) = xs.sum) (c : ℝ) :
    (xs.map fun v ↦ (v - c) ^ 2).sum =
      (xs.map fun v ↦ (v - μ) ^ 2).sum + (xs.length : ℝ) * (μ - c) ^ 2 := by
  have hsub : ∀ tl : List ℝ, (tl.map fun v ↦ v - μ).sum = tl.sum - (tl.length : ℝ) * μ :=
    fun tl ↦ by induction tl with | nil => simp | cons a rest ih => simp [ih]; ring
  have hexpand : ∀ tl : List ℝ, (tl.map fun v ↦ (v - c) ^ 2).sum =
      (tl.map fun v ↦ (v - μ) ^ 2).sum + 2 * (μ - c) * (tl.map fun v ↦ v - μ).sum +
        (tl.length : ℝ) * (μ - c) ^ 2 :=
    fun tl ↦ by induction tl with | nil => simp | cons a rest ih => simp [ih]; ring
  rw [hexpand xs, hsub xs, show xs.sum - (xs.length : ℝ) * μ = 0 by linarith, mul_zero, add_zero]

private theorem welfordList_invariants (xs : List ℝ) :
    (welfordList xs).count = xs.length ∧ (welfordList xs).mean * (xs.length : ℝ) = xs.sum ∧
    (welfordList xs).m2 = (xs.map fun v ↦ (v - (welfordList xs).mean) ^ 2).sum := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs v ih =>
    rcases ih with ⟨hcnt, hmean, hm2⟩
    rw [welfordList_append_singleton]
    set st := welfordList xs
    have hn1_ne : ((xs.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((xs.length + 1 : ℕ) : ℝ) = (xs.length : ℝ) + 1 := by push_cast; ring
    refine ⟨by simp [hcnt], ?_, ?_⟩
    · simp only [WelfordState.push_def, hcnt, List.length_append, List.length_singleton,
        List.sum_append, List.sum_singleton]
      field_simp [hn1_ne]
      rw [hcast]
      linarith [hmean]
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        list_sum_map_sub_sq_shift xs hmean (st.push v).mean, ← hm2]
      simp only [WelfordState.push_def, hcnt]
      field_simp [hn1_ne]
      rw [hcast]
      ring

@[simp, grind =]
theorem welfordList_count (xs : List ℝ) : (welfordList xs).count = xs.length :=
  (welfordList_invariants xs).1

/-- Exact sum recovery `(welfordList xs).mean * xs.length = xs.sum`. -/
theorem welfordList_mean_mul_length (xs : List ℝ) :
    (welfordList xs).mean * (xs.length : ℝ) = xs.sum :=
  (welfordList_invariants xs).2.1

/-- On any nonempty list `xs ≠ []`, `welfordList` computes the exact arithmetic mean. -/
theorem welfordList_mean {xs : List ℝ} (hxs : xs ≠ []) :
    (welfordList xs).mean = xs.sum / (xs.length : ℝ) :=
  (eq_div_iff (Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hxs).ne')).mpr
    (welfordList_mean_mul_length xs)

/-- **Exact single-pass $M_2$ correctness**: `(welfordList xs).m2` equals the exact centered sum
of squares for every `xs : List ℝ`. -/
theorem welfordList_m2 (xs : List ℝ) :
    (welfordList xs).m2 = (xs.map fun v ↦ (v - (welfordList xs).mean) ^ 2).sum :=
  (welfordList_invariants xs).2.2

/-- **Batch-merge homomorphism theorem**: `welfordList (xs ++ ys)` equals the Chan–Golub–LeVeque
`WelfordState.merge` of `welfordList xs` and `welfordList ys` for all `xs ys : List ℝ`. -/
theorem welfordList_append_eq_merge (xs ys : List ℝ) :
    welfordList (xs ++ ys) = (welfordList xs).merge (welfordList ys) := by
  by_cases hxs : xs = []
  · subst hxs
    rw [List.nil_append, WelfordState.merge_def, welfordList_nil, WelfordState.empty_count]
    simp only [↓reduceIte]
  · have hx_cnt : (welfordList xs).count ≠ 0 := by
      rw [welfordList_count]
      exact (List.length_pos_iff.mpr hxs).ne'
    by_cases hys : ys = []
    · subst hys
      rw [List.append_nil, WelfordState.merge_def]
      split_ifs with h1 h2
      · exact absurd h1 hx_cnt
      · rfl
      · exfalso; exact h2 (by simp)
    · have hy_cnt : (welfordList ys).count ≠ 0 := by
        rw [welfordList_count]
        exact (List.length_pos_iff.mpr hys).ne'
      have hxy : xs ++ ys ≠ [] := List.append_ne_nil_of_left_ne_nil hxs ys
      have hn_ne : ((xs.length + ys.length : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.add_pos_left (List.length_pos_iff.mpr hxs) ys.length).ne'
      have hcast : ((xs.length + ys.length : ℕ) : ℝ) = (xs.length : ℝ) + (ys.length : ℝ) := by
        push_cast; ring
      have hmerge : (welfordList xs).merge (welfordList ys) =
          let n : ℕ := (welfordList xs).count + (welfordList ys).count
          let δ : ℝ := (welfordList ys).mean - (welfordList xs).mean
          { count := n
            mean := (welfordList xs).mean + δ * ((welfordList ys).count : ℝ) / (n : ℝ)
            m2 := (welfordList xs).m2 + (welfordList ys).m2 +
              δ ^ 2 * ((welfordList xs).count : ℝ) * ((welfordList ys).count : ℝ) / (n : ℝ) } := by
        simp only [WelfordState.merge_def, hx_cnt, hy_cnt, ↓reduceIte]
      have hmean_eq : (welfordList (xs ++ ys)).mean =
          ((welfordList xs).merge (welfordList ys)).mean := by
        rw [welfordList_mean hxy, List.sum_append, List.length_append, hmerge]
        simp only [welfordList_count]
        have hmx := welfordList_mean_mul_length xs
        have hmy := welfordList_mean_mul_length ys
        field_simp [hn_ne]
        rw [hcast]
        linarith
      ext
      · rw [welfordList_count, List.length_append, WelfordState.merge_count,
          welfordList_count, welfordList_count]
      · exact hmean_eq
      · rw [welfordList_m2 (xs ++ ys), hmean_eq, List.map_append, List.sum_append,
          list_sum_map_sub_sq_shift xs (welfordList_mean_mul_length xs),
          list_sum_map_sub_sq_shift ys (welfordList_mean_mul_length ys),
          ← welfordList_m2 xs, ← welfordList_m2 ys, hmerge]
        simp only [welfordList_count]
        field_simp [hn_ne]
        rw [hcast]
        ring

/-! ### Finite-Vector Bridge to `sampleMean` and `sampleVariance` -/

@[simp, grind =]
theorem welfordFin_count {N : ℕ} (x : Fin N → ℝ) : (welfordFin x).count = N := by
  rw [welfordFin_def, welfordList_count, List.length_ofFn]

/-- For `0 < N`, `(welfordFin x).mean` equals `ProbabilityTheory.sampleMean x`. -/
theorem welfordFin_mean_eq_sampleMean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).mean = sampleMean x := by
  have hne : List.ofFn x ≠ [] := fun hemp ↦ by
    simpa [hN.ne'] using congrArg List.length hemp
  rw [welfordFin_def, welfordList_mean hne, List.sum_ofFn, List.length_ofFn,
    sampleMean_apply, Fintype.card_fin]

/-- For `0 < N`, `(welfordFin x).m2` equals the centered sum of squares around `sampleMean x`. -/
theorem welfordFin_m2_eq_sum_sq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).m2 = ∑ i : Fin N, (x i - sampleMean x) ^ 2 := by
  rw [welfordFin_def, welfordList_m2, ← welfordFin_def, welfordFin_mean_eq_sampleMean hN x,
    List.map_ofFn, List.sum_ofFn]
  rfl

/-- For `0 < N`, `(welfordFin x).m2 / N` recovers `ProbabilityTheory.sampleVariance x`. -/
theorem welfordFin_m2_div_eq_sampleVariance {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (welfordFin x).m2 / (N : ℝ) = sampleVariance x := by
  rw [welfordFin_m2_eq_sum_sq hN x, sampleVariance_def, sampleCentralMoment_def, Fintype.card_fin]

/-- Non-degenerate witness: on a two-point sample with distinct coordinates, `welfordFin`
recovers the exact positive `sampleVariance` and `sampleMean`. -/
theorem exists_welfordFin_pos_sampleVariance :
    ∃ x : Fin 2 → ℝ, 0 < sampleVariance x ∧ (welfordFin x).count = 2 ∧
      (welfordFin x).mean = sampleMean x ∧
      (welfordFin x).m2 / (2 : ℝ) = sampleVariance x := by
  refine ⟨fun i : Fin 2 ↦ (i.val : ℝ), ?_, welfordFin_count _,
    welfordFin_mean_eq_sampleMean (by decide) _,
    welfordFin_m2_div_eq_sampleVariance (by decide) _⟩
  exact (sampleVariance_pos_iff _).mpr ⟨0, 1, by simp⟩

end ProbabilityTheory
