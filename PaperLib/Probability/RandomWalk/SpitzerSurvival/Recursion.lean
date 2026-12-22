module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Factorization

/-!
# Spitzer–Sparre Andersen Survival Recursions and Generating Function Identities

Weak and strict non-positivity survival probabilities for real-valued random walks and the
general Spitzer–Sparre Andersen recursions and exponential generating function identities for
arbitrary i.i.d. real-valued increments (with no moment or continuity hypotheses), proved via the
Feller–Spitzer measure-valued convolution factorization (`Factorization`).

## Main declarations

- `ProbabilityTheory.weakSurvivalProb`, `ProbabilityTheory.strictSurvivalProb`: weak and strict
  non-positivity survival probabilities up to horizon `n`, with basic API (`_def`, `_zero`,
  `_nonneg`, `_le_one`, `_antitone`, `strictSurvivalProb_le_weakSurvivalProb`,
  `weakSurvivalProb_eq_walkMax_le_zero`, `measurableSet_weakSurvivalEvent`,
  `measurableSet_strictSurvivalEvent`).
- `ProbabilityTheory.mul_weakSurvivalProb_eq_sum`,
  `ProbabilityTheory.mul_strictSurvivalProb_eq_sum`: Spitzer–Sparre Andersen recursions for
  arbitrary i.i.d. real-valued increments.
- `ProbabilityTheory.tsum_pow_mul_weakSurvivalProb_eq_exp`,
  `ProbabilityTheory.tsum_pow_mul_strictSurvivalProb_eq_exp`: Spitzer–Sparre Andersen exponential
  generating function identities on `(-1, 1)`.
-/

@[expose] public section

open Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Weak and strict survival probabilities -/

section Basic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak non-positivity survival probability `P(∀ k ∈ [1, n], walkSum X k ≤ 0)`. -/
noncomputable def weakSurvivalProb (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  P.real {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0}

/-- Strict negativity survival probability `P(∀ k ∈ [1, n], walkSum X k < 0)`. -/
noncomputable def strictSurvivalProb (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  P.real {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω < 0}

/-- Definitional expansion of `weakSurvivalProb`. -/
theorem weakSurvivalProb_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    weakSurvivalProb P X n = P.real {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0} := rfl

/-- Definitional expansion of `strictSurvivalProb`. -/
theorem strictSurvivalProb_def (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    strictSurvivalProb P X n = P.real {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω < 0} := rfl

@[simp, grind =]
theorem weakSurvivalProb_zero (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) :
    weakSurvivalProb P X 0 = 1 := by simp [weakSurvivalProb]

@[simp, grind =]
theorem strictSurvivalProb_zero (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) :
    strictSurvivalProb P X 0 = 1 := by simp [strictSurvivalProb]

theorem weakSurvivalProb_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ weakSurvivalProb P X n := measureReal_nonneg

theorem strictSurvivalProb_nonneg (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ strictSurvivalProb P X n := measureReal_nonneg

theorem weakSurvivalProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (n : ℕ) :
    weakSurvivalProb P X n ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem strictSurvivalProb_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) : strictSurvivalProb P X n ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem weakSurvivalProb_antitone (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → ℝ) :
    Antitone (weakSurvivalProb P X) := fun _ _ hmn ↦
  measureReal_mono fun _ hω k hk ↦ hω k (Finset.Icc_subset_Icc_right hmn hk)

theorem strictSurvivalProb_antitone (P : Measure Ω) [IsFiniteMeasure P] (X : ℕ → Ω → ℝ) :
    Antitone (strictSurvivalProb P X) := fun _ _ hmn ↦
  measureReal_mono fun _ hω k hk ↦ hω k (Finset.Icc_subset_Icc_right hmn hk)

theorem strictSurvivalProb_le_weakSurvivalProb (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) : strictSurvivalProb P X n ≤ weakSurvivalProb P X n :=
  measureReal_mono fun _ hω k hk ↦ (hω k hk).le

theorem weakSurvivalProb_eq_walkMax_le_zero (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    weakSurvivalProb P X n = P.real {ω | walkMax X n ω ≤ 0} := by
  rw [weakSurvivalProb]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  refine ⟨fun h ↦ Finset.sup'_le _ _ fun k hk ↦ ?_,
    fun h k hk ↦ (walkSum_le_walkMax X hk.2 ω).trans h⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · exact h k ⟨hk_pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩

theorem measurableSet_weakSurvivalEvent {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    MeasurableSet {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0} := by
  rw [show {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0} =
      ⋂ k ∈ Finset.Icc 1 n, {ω | walkSum X k ω ≤ 0} by ext; simp]
  exact Finset.measurableSet_biInter _ fun _ _ ↦
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ hX i) measurable_const

theorem measurableSet_strictSurvivalEvent {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    MeasurableSet {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω < 0} := by
  rw [show {ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω < 0} =
      ⋂ k ∈ Finset.Icc 1 n, {ω | walkSum X k ω < 0} by ext; simp]
  exact Finset.measurableSet_biInter _ fun _ _ ↦
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ hX i) measurable_const

end Basic

/-! ### 2. First-argmax and last-argmax Spitzer block decompositions -/

section SpitzerRecursion

/-- Strict-ladder prefix event `∀ j < k, finPrefSum x j < finPrefSum x k` characterizing the first
argmax block of a real-valued random walk. -/
def firstArgmaxPrefix (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j : Fin k, finPrefSum x j.val < finPrefSum x k}

/-- Weak non-positivity suffix event `∀ r ∈ [1, m], finPrefSum x r ≤ 0`. -/
def weakSurvivalBlock (m : ℕ) : Set (Fin m → ℝ) :=
  {x | ∀ r ∈ Finset.Icc 1 m, finPrefSum x r ≤ 0}

theorem measurableSet_firstArgmaxPrefix (k : ℕ) : MeasurableSet (firstArgmaxPrefix k) := by
  rw [show firstArgmaxPrefix k = ⋂ j : Fin k, {x : Fin k → ℝ | finPrefSum x j.val < finPrefSum x k}
    by ext; simp [firstArgmaxPrefix]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt (measurable_finPrefSum j.val) (measurable_finPrefSum k)

theorem measurableSet_weakSurvivalBlock (m : ℕ) : MeasurableSet (weakSurvivalBlock m) := by
  rw [show weakSurvivalBlock m = ⋂ r ∈ Finset.Icc 1 m, {x : Fin m → ℝ | finPrefSum x r ≤ 0} by
    ext; simp [weakSurvivalBlock]]
  exact Finset.measurableSet_biInter _ fun r _ ↦
    measurableSet_le (measurable_finPrefSum r) measurable_const

/-- Every finite trajectory of length `m` decomposes uniquely at the first index `k ∈ [0, m]`
attaining the running maximum `walkMax X m ω`. -/
theorem firstArgmax_unique {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ∃! k, k ∈ Finset.range (m + 1) ∧
      (fun i : Fin k ↦ X i.val ω) ∈ firstArgmaxPrefix k ∧
      (fun i : Fin (m - k) ↦ X (k + i.val) ω) ∈ weakSurvivalBlock (m - k) := by
  classical
  have hex : ∃ k, k ≤ m ∧ walkSum X k ω = walkMax X m ω := by
    obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ (fun j ↦ walkSum X j ω)
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), heq.symm⟩
  let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
  have h0 : ∀ q r, r ≤ q → finPrefSum (fun i : Fin q ↦ X i.val ω) r = walkSum X r ω :=
    fun q r hr ↦ by simpa using finPrefSum_eq_walkSum X 0 q r hr ω
  refine ⟨k₀, ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀.1), fun j ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
  · rw [h0 k₀ j.val j.isLt.le, h0 k₀ k₀ le_rfl, hk₀.2]
    exact lt_of_le_of_ne (walkSum_le_walkMax X (le_trans j.isLt.le hk₀.1) ω)
      (fun heq ↦ Nat.find_min hex j.isLt ⟨le_trans j.isLt.le hk₀.1, heq⟩)
  · rw [finPrefSum_eq_walkSum X k₀ (m - k₀) r (Finset.mem_Icc.mp hr).2 ω]
    have hle := walkSum_le_walkMax X
      (show k₀ + r ≤ m by have := (Finset.mem_Icc.mp hr).2; omega) ω
    rw [walkSum_add, ← hk₀.2] at hle; linarith
  · rintro k ⟨hk_mem, hk_p, hk_n⟩
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · exfalso
      have hr := hk_n (k₀ - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [finPrefSum_eq_walkSum X k (m - k) (k₀ - k) (by omega) ω] at hr
      have hadd := walkSum_add X k (k₀ - k) ω; rw [show k + (k₀ - k) = k₀ by omega] at hadd
      have hlt' : walkSum X k ω < walkSum X k₀ ω :=
        lt_of_le_of_ne (hk₀.2 ▸ walkSum_le_walkMax X hkm ω)
          (fun heq ↦ Nat.find_min hex hlt ⟨hkm, heq.trans hk₀.2⟩)
      linarith
    · rfl
    · exfalso
      have hp := hk_p ⟨k₀, hgt⟩; rw [h0 k k₀ hgt.le, h0 k k le_rfl, hk₀.2] at hp
      linarith [walkSum_le_walkMax X hkm ω]

/-- Both the first-argmax prefix law and the weak-survival law of `walkSum X n` coincide with
`spitzerMeasure (P.map (X 0)) (Set.Ioi 0) n` and `spitzerMeasure (P.map (X 0)) (Set.Iic 0) n`. -/
theorem firstArgmax_and_weakSurvival_measure_eq_spitzerMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (n : ℕ) :
    (P.restrict {ω | (fun i : Fin n ↦ X i.val ω) ∈ firstArgmaxPrefix n}).map (walkSum X n) =
      spitzerMeasure (P.map (X 0)) (Set.Ioi 0) n ∧
    (P.restrict {ω | ∀ r ∈ Finset.Icc 1 n, walkSum X r ω ≤ 0}).map (walkSum X n) =
      spitzerMeasure (P.map (X 0)) (Set.Iic 0) n := by
  have hmain := spitzer_block_measure_eq hind hident measurableSet_Ioi measurableSet_Iic
    (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx hy) (by ext x; simp)
    (fun _ hx _ hy ↦ add_pos hx hy) (fun _ hx _ hy ↦ add_nonpos hx hy)
    firstArgmaxPrefix weakSurvivalBlock
    measurableSet_firstArgmaxPrefix measurableSet_weakSurvivalBlock
    (by ext x; simp [firstArgmaxPrefix])
    (by ext x; simp only [weakSurvivalBlock, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_univ,
          iff_true]; intro r hr; omega)
    (fun k hk x hx ↦ by
      have h0 := hx ⟨0, hk⟩; have hL : finPrefSum x 0 = 0 := finPrefSum_zero x
      have hR : finPrefSum x k = ∑ i : Fin k, x i := finPrefSum_self x
      rw [hL, hR] at h0; exact h0)
    (fun m hm x hx ↦ by
      have hm' := hx m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
      have hR : finPrefSum x m = ∑ i : Fin m, x i := finPrefSum_self x
      rwa [hR] at hm')
    (firstArgmax_unique X) n
  have hE : {ω | (fun i : Fin n ↦ X i.val ω) ∈ weakSurvivalBlock n} =
      {ω | ∀ r ∈ Finset.Icc 1 n, walkSum X r ω ≤ 0} := by
    ext ω; simp only [weakSurvivalBlock, Set.mem_ofPred_eq]
    exact forall₂_congr fun r hr ↦ by
      simpa using congrArg (· ≤ 0) (finPrefSum_eq_walkSum X 0 n r (Finset.mem_Icc.mp hr).2 ω)
  rwa [hE] at hmain

private lemma strictSurvival_measure_eq_spitzerMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (n : ℕ) :
    (P.restrict {ω | ∀ r ∈ Finset.Icc 1 n, walkSum X r ω < 0}).map (walkSum X n) =
      spitzerMeasure (P.map (X 0)) (Set.Iio 0) n := by
  classical
  let Apos (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ j : Fin k, finPrefSum x j.val ≤ finPrefSum x k}
  let Aneg (m : ℕ) : Set (Fin m → ℝ) := {x | ∀ r ∈ Finset.Icc 1 m, finPrefSum x r < 0}
  have hmain := (spitzer_block_measure_eq hind hident measurableSet_Ici measurableSet_Iio
    (Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx hy) (by ext x; simp)
    (fun _ hx _ hy ↦ add_nonneg hx hy) (fun _ hx _ hy ↦ add_neg hx hy) Apos Aneg
    (fun k ↦ by
      rw [show Apos k = ⋂ j : Fin k, {x : Fin k → ℝ | finPrefSum x j.val ≤ finPrefSum x k} by
        ext; simp [Apos]]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_finPrefSum j.val) (measurable_finPrefSum k))
    (fun m ↦ by
      rw [show Aneg m = ⋂ r ∈ Finset.Icc 1 m, {x : Fin m → ℝ | finPrefSum x r < 0} by
        ext; simp [Aneg]]
      exact Finset.measurableSet_biInter _ fun r _ ↦
        measurableSet_lt (measurable_finPrefSum r) measurable_const)
    (by ext x; simp [Apos])
    (by ext x; simp only [Aneg, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_univ, iff_true]
        intro r hr; omega)
    (fun k hk x hx ↦ by
      have h0 := hx ⟨0, hk⟩; have hL : finPrefSum x 0 = 0 := finPrefSum_zero x
      have hR : finPrefSum x k = ∑ i : Fin k, x i := finPrefSum_self x
      rw [hL, hR] at h0; exact h0)
    (fun m hm x hx ↦ by
      have hm' := hx m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
      have hR : finPrefSum x m = ∑ i : Fin m, x i := finPrefSum_self x
      rwa [hR] at hm')
    (fun m ω ↦ by
      let S := (Finset.range (m + 1)).filter fun k ↦ walkSum X k ω = walkMax X m ω
      have hSne : S.Nonempty := by
        obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ (fun j ↦ walkSum X j ω)
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, heq.symm⟩⟩
      let k₀ := S.max' hSne; have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hSne
      have hk₀_le : k₀ ≤ m :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
      have hk₀_eq : walkSum X k₀ ω = walkMax X m ω := (Finset.mem_filter.mp hk₀_mem).2
      have h0 : ∀ q r, r ≤ q → finPrefSum (fun i : Fin q ↦ X i.val ω) r = walkSum X r ω :=
        fun q r hr ↦ by simpa using finPrefSum_eq_walkSum X 0 q r hr ω
      refine ⟨k₀, ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le), fun j ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
      · rw [h0 k₀ j.val j.isLt.le, h0 k₀ k₀ le_rfl, hk₀_eq]
        exact walkSum_le_walkMax X (le_trans j.isLt.le hk₀_le) ω
      · rw [finPrefSum_eq_walkSum X k₀ (m - k₀) r (Finset.mem_Icc.mp hr).2 ω]
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hkr : k₀ + r ≤ m := by have := (Finset.mem_Icc.mp hr).2; omega
        have hlt : walkSum X (k₀ + r) ω < walkMax X m ω :=
          lt_of_le_of_ne (walkSum_le_walkMax X hkr ω) fun heq ↦ by
            have hle := Finset.le_max' S (k₀ + r)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkr), heq⟩)
            omega
        rw [walkSum_add, ← hk₀_eq] at hlt; linarith
      · rintro k ⟨hk_mem, hk_p, hk_n⟩
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        rcases lt_trichotomy k k₀ with hlt | rfl | hgt
        · exfalso
          have hr := hk_n (k₀ - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [finPrefSum_eq_walkSum X k (m - k) (k₀ - k) (by omega) ω] at hr
          have hadd := walkSum_add X k (k₀ - k) ω; rw [show k + (k₀ - k) = k₀ by omega] at hadd
          linarith [hk₀_eq ▸ walkSum_le_walkMax X hkm ω]
        · rfl
        · exfalso
          have hp := hk_p ⟨k₀, hgt⟩; rw [h0 k k₀ hgt.le, h0 k k le_rfl, hk₀_eq] at hp
          have hlt' : walkSum X k ω < walkMax X m ω :=
            lt_of_le_of_ne (walkSum_le_walkMax X hkm ω) fun heq ↦ by
              have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk_mem, heq⟩)
              omega
          linarith) n).2
  have hE : {ω | (fun i : Fin n ↦ X i.val ω) ∈ Aneg n} =
      {ω | ∀ r ∈ Finset.Icc 1 n, walkSum X r ω < 0} := by
    ext ω; simp only [Aneg, Set.mem_ofPred_eq]
    exact forall₂_congr fun r hr ↦ by
      simpa using congrArg (· < 0) (finPrefSum_eq_walkSum X 0 n r (Finset.mem_Icc.mp hr).2 ω)
  rwa [hE] at hmain

private lemma spitzer_rec_of_measure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {Ineg : Set ℝ} (hneg_m : MeasurableSet Ineg)
    {E : ℕ → Set Ω}
    (hmeas_eq : ∀ n, (P.restrict (E n)).map (walkSum X n) = spitzerMeasure (P.map (X 0)) Ineg n)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * P.real (E n) =
      ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkSum X k ω ∈ Ineg} * P.real (E (n - k)) := by
  let μ : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).mpr inferInstance
  have haeS : ∀ k, AEMeasurable (walkSum X k) P := fun k ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hmass : ∀ m, (spitzerMeasure μ Ineg m Set.univ).toReal = P.real (E m) := fun m ↦ by
    rw [← hmeas_eq m, Measure.map_apply_of_aemeasurable (haeS m).restrict MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, measureReal_def]
  have hconv_mass : ∀ k, ((μ.convolutionPower k) Ineg).toReal =
      P.real {ω | walkSum X k ω ∈ Ineg} := fun k ↦ by
    rw [← (walkSum_hasLaw_convolutionPower hind hident k).map_eq,
      Measure.map_apply_of_aemeasurable (haeS k) hneg_m, measureReal_def]; rfl
  have hsmul := congrArg (fun ν : Measure ℝ ↦ (ν Set.univ).toReal)
    (nsmul_spitzerMeasure μ Ineg hn)
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hmass n] at hsmul
  rw [finset_sum_measure_apply, ENNReal.toReal_sum] at hsmul
  · refine hsmul.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    have : IsFiniteMeasure (spitzerMeasure μ Ineg (n - k)) :=
      isFiniteMeasure_spitzerMeasure μ Ineg (n - k)
    rw [conv_apply_univ, Measure.restrict_apply_univ, ENNReal.toReal_mul, hconv_mass k,
      hmass (n - k)]
  · intro k _
    have : IsFiniteMeasure (spitzerMeasure μ Ineg (n - k)) :=
      isFiniteMeasure_spitzerMeasure μ Ineg (n - k)
    exact measure_ne_top _ Set.univ

/-- **Spitzer–Sparre Andersen recursion for weak survival**: for any i.i.d. real-valued random
variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and every `n ≥ 1`,
`n * weakSurvivalProb P X n = ∑ k ∈ Icc 1 n, P(walkSum X k ≤ 0) * weakSurvivalProb P X (n - k)`. -/
theorem mul_weakSurvivalProb_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * weakSurvivalProb P X n =
      ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkSum X k ω ≤ 0} * weakSurvivalProb P X (n - k) :=
  spitzer_rec_of_measure_eq hind hident measurableSet_Iic
    (fun m ↦ (firstArgmax_and_weakSurvival_measure_eq_spitzerMeasure hind hident m).2) hn

/-- **Spitzer–Sparre Andersen recursion for strict survival**: for any i.i.d. real-valued random
variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and every `n ≥ 1`,
`n * strictSurvivalProb P X n =`
`∑ k ∈ Icc 1 n, P(walkSum X k < 0) * strictSurvivalProb P X (n - k)`. -/
theorem mul_strictSurvivalProb_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * strictSurvivalProb P X n =
      ∑ k ∈ Finset.Icc 1 n, P.real {ω | walkSum X k ω < 0} * strictSurvivalProb P X (n - k) :=
  spitzer_rec_of_measure_eq hind hident measurableSet_Iio
    (strictSurvival_measure_eq_spitzerMeasure hind hident) hn

/-- **Spitzer–Sparre Andersen exponential generating function identity (weak survival)**: for any
i.i.d. real-valued random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and any
`s ∈ (-1, 1)`,
`∑' n, s ^ n * weakSurvivalProb P X n = exp (∑' k, s^(k+1) / (k+1) * P(walkSum X (k+1) ≤ 0))`. -/
theorem tsum_pow_mul_weakSurvivalProb_eq_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, s ^ n * weakSurvivalProb P X n =
      Real.exp (∑' k : ℕ, s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum X (k + 1) ω ≤ 0}) :=
  tsum_pow_mul_eq_exp_of_rec
    (weakSurvivalProb_zero P X)
    (fun n ↦ abs_le.mpr ⟨by linarith [weakSurvivalProb_nonneg P X n],
      weakSurvivalProb_le_one P X n⟩)
    (fun k ↦ abs_le.mpr
      ⟨by linarith [measureReal_nonneg (μ := P) (s := {ω | walkSum X k ω ≤ 0})],
       (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ hn ↦ mul_weakSurvivalProb_eq_sum hind hident hn) hs

/-- **Spitzer–Sparre Andersen exponential generating function identity (strict survival)**: for any
i.i.d. real-valued random variables `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and any
`s ∈ (-1, 1)`,
`∑' n, s ^ n * strictSurvivalProb P X n = exp (∑' k, s^(k+1) / (k+1) * P(walkSum X (k+1) < 0))`.
-/
theorem tsum_pow_mul_strictSurvivalProb_eq_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, s ^ n * strictSurvivalProb P X n =
      Real.exp (∑' k : ℕ, s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum X (k + 1) ω < 0}) :=
  tsum_pow_mul_eq_exp_of_rec
    (strictSurvivalProb_zero P X)
    (fun n ↦ abs_le.mpr ⟨by linarith [strictSurvivalProb_nonneg P X n],
      strictSurvivalProb_le_one P X n⟩)
    (fun k ↦ abs_le.mpr
      ⟨by linarith [measureReal_nonneg (μ := P) (s := {ω | walkSum X k ω < 0})],
       (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ hn ↦ mul_strictSurvivalProb_eq_sum hind hident hn) hs

end SpitzerRecursion

end ProbabilityTheory
