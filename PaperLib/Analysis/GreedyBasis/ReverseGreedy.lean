module

public import PaperLib.Analysis.GreedyBasis.Biorthogonal

/-!
# Conservative, Partially Greedy, and Reverse Partially Greedy Biorthogonal Bases

Develops conservative, reverse conservative, partially greedy, and reverse partially greedy
predicates and constants for semi-normalized biorthogonal bases (`GreedyBasis.BiorthogonalBasis`)
in normed spaces over `𝕜 ∈ {ℝ, ℂ}` (`0`-indexed `ℕ`), together with the Dilworth–Khurana
characterizations:
1. `IsConservativeWith`, `IsConservative`, `conservativeConst`, and
   `IsReverseConservativeWith`, `IsReverseConservative`, `reverseConservativeConst`.
2. `IsPartiallyGreedyWith`, `IsPartiallyGreedy`, `partiallyGreedyConst`, and the characterization
   `isPartiallyGreedy_iff_isQuasiGreedyProj_and_isConservative`.
3. `IsReversePartiallyGreedyWith`, `IsReversePartiallyGreedy`, `reversePartiallyGreedyConst`, and
   the Dilworth–Khurana characterization
   `isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative`.
4. Concrete positive and negative witnesses on `C₀(ℕ, ℝ)`.

## Main declarations

- `GreedyBasis.BiorthogonalBasis.IsConservativeWith`,
  `GreedyBasis.BiorthogonalBasis.IsConservative`,
  `GreedyBasis.BiorthogonalBasis.conservativeConst`,
  `GreedyBasis.BiorthogonalBasis.IsReverseConservativeWith`,
  `GreedyBasis.BiorthogonalBasis.IsReverseConservative`,
  `GreedyBasis.BiorthogonalBasis.reverseConservativeConst`
- `GreedyBasis.BiorthogonalBasis.IsPartiallyGreedyWith`,
  `GreedyBasis.BiorthogonalBasis.IsPartiallyGreedy`,
  `GreedyBasis.BiorthogonalBasis.partiallyGreedyConst`,
  `GreedyBasis.BiorthogonalBasis.IsPartiallyGreedyWith.isSuppressionQuasiGreedyWith`,
  `GreedyBasis.BiorthogonalBasis.IsPartiallyGreedyWith.isConservativeWith`,
  `BiorthogonalBasis.isPartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isConservativeWith`,
  `GreedyBasis.BiorthogonalBasis.isPartiallyGreedy_iff_isQuasiGreedyProj_and_isConservative`
- `GreedyBasis.BiorthogonalBasis.IsReversePartiallyGreedyWith`,
  `GreedyBasis.BiorthogonalBasis.IsReversePartiallyGreedy`,
  `GreedyBasis.BiorthogonalBasis.reversePartiallyGreedyConst`,
  `GreedyBasis.BiorthogonalBasis.IsReversePartiallyGreedyWith.isSuppressionQuasiGreedyWith`,
  `GreedyBasis.BiorthogonalBasis.IsReversePartiallyGreedyWith.isReverseConservativeWith`,
  `isReversePartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isReverseConservativeWith`,
  `isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative`
- `ZeroAtInftyContinuousMap.biorthogonalBasis_isConservativeWith_one`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isReverseConservativeWith_one`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isPartiallyGreedyWith_one`,
  `ZeroAtInftyContinuousMap.biorthogonalBasis_isReversePartiallyGreedyWith_one`

## References

* Hung Viet Chu, *Larger Greedy Sums for Reverse Partially Greedy Bases*, arXiv:2208.13291
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

namespace BiorthogonalBasis

section Definitions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (b : BiorthogonalBasis 𝕜 X)

/-- `b` is `C`-conservative: `‖1_A‖ ≤ C * ‖1_B‖` whenever `A.card ≤ B.card` and `A < B`. -/
def IsConservativeWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt A B →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

theorem isConservativeWith_def (C : ℝ) :
    b.IsConservativeWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt A B →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

@[simp, grind =] theorem isConservativeWith_iff (C : ℝ) :
    b.IsConservativeWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt A B →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is conservative. -/
def IsConservative : Prop := ∃ C : ℝ, b.IsConservativeWith C

theorem isConservative_def : b.IsConservative ↔ ∃ C : ℝ, b.IsConservativeWith C := Iff.rfl

@[simp, grind =] theorem isConservative_iff :
    b.IsConservative ↔ ∃ C : ℝ, b.IsConservativeWith C := Iff.rfl

/-- The optimal conservative constant `inf {C | b.IsConservativeWith C}`. -/
noncomputable def conservativeConst : ℝ := sInf {C | b.IsConservativeWith C}

theorem conservativeConst_def : b.conservativeConst = sInf {C | b.IsConservativeWith C} := (rfl)

/-- `b` is `C`-reverse conservative: `‖1_A‖ ≤ C * ‖1_B‖` whenever `A.card ≤ B.card` and
`B < A`. -/
def IsReverseConservativeWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt B A →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

theorem isReverseConservativeWith_def (C : ℝ) :
    b.IsReverseConservativeWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt B A →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

@[simp, grind =] theorem isReverseConservativeWith_iff (C : ℝ) :
    b.IsReverseConservativeWith C ↔ 0 < C ∧ ∀ (A B : Finset ℕ), A.card ≤ B.card → FinsetLt B A →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is reverse conservative. -/
def IsReverseConservative : Prop := ∃ C : ℝ, b.IsReverseConservativeWith C

theorem isReverseConservative_def :
    b.IsReverseConservative ↔ ∃ C : ℝ, b.IsReverseConservativeWith C := Iff.rfl

@[simp, grind =] theorem isReverseConservative_iff :
    b.IsReverseConservative ↔ ∃ C : ℝ, b.IsReverseConservativeWith C := Iff.rfl

/-- The optimal reverse conservative constant `inf {C | b.IsReverseConservativeWith C}`. -/
noncomputable def reverseConservativeConst : ℝ := sInf {C | b.IsReverseConservativeWith C}

theorem reverseConservativeConst_def :
    b.reverseConservativeConst = sInf {C | b.IsReverseConservativeWith C} := (rfl)

/-- `b` is `C`-partially greedy: `‖x - P_Λ x‖ ≤ C * ‖x - S_k x‖` for every greedy set `Λ` of
`x` of cardinality `m` and every `k ≤ m`. -/
def IsPartiallyGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
    ∀ k : ℕ, k ≤ m → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.partialSum k x‖

theorem isPartiallyGreedyWith_def (C : ℝ) :
    b.IsPartiallyGreedyWith C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
        ∀ k : ℕ, k ≤ m → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.partialSum k x‖ := Iff.rfl

@[simp, grind =] theorem isPartiallyGreedyWith_iff (C : ℝ) :
    b.IsPartiallyGreedyWith C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
        ∀ k : ℕ, k ≤ m → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.partialSum k x‖ := Iff.rfl

/-- `b` is partially greedy. -/
def IsPartiallyGreedy : Prop := ∃ C : ℝ, b.IsPartiallyGreedyWith C

theorem isPartiallyGreedy_def :
    b.IsPartiallyGreedy ↔ ∃ C : ℝ, b.IsPartiallyGreedyWith C := Iff.rfl

@[simp, grind =] theorem isPartiallyGreedy_iff :
    b.IsPartiallyGreedy ↔ ∃ C : ℝ, b.IsPartiallyGreedyWith C := Iff.rfl

/-- The optimal partially greedy constant `inf {C | b.IsPartiallyGreedyWith C}`. -/
noncomputable def partiallyGreedyConst : ℝ := sInf {C | b.IsPartiallyGreedyWith C}

theorem partiallyGreedyConst_def :
    b.partiallyGreedyConst = sInf {C | b.IsPartiallyGreedyWith C} := (rfl)

/-- `b` is `C`-reverse partially greedy: `‖x - P_Λ x‖ ≤ C * ‖x - P_A x‖` for every greedy set
`Λ` of `x` of cardinality `m` and every finite set `A` with `A.card ≤ m` and `Λ < A`. -/
def IsReversePartiallyGreedyWith (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
    ∀ A : Finset ℕ, A.card ≤ m → FinsetLt Λ A → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.proj A x‖

theorem isReversePartiallyGreedyWith_def (C : ℝ) :
    b.IsReversePartiallyGreedyWith C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
        ∀ A : Finset ℕ, A.card ≤ m → FinsetLt Λ A → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.proj A x‖ :=
  Iff.rfl

@[simp, grind =] theorem isReversePartiallyGreedyWith_iff (C : ℝ) :
    b.IsReversePartiallyGreedyWith C ↔
      0 < C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ), Λ.card = m → b.IsGreedySet x Λ →
        ∀ A : Finset ℕ, A.card ≤ m → FinsetLt Λ A → ‖x - b.proj Λ x‖ ≤ C * ‖x - b.proj A x‖ :=
  Iff.rfl

/-- `b` is reverse partially greedy. -/
def IsReversePartiallyGreedy : Prop := ∃ C : ℝ, b.IsReversePartiallyGreedyWith C

theorem isReversePartiallyGreedy_def :
    b.IsReversePartiallyGreedy ↔ ∃ C : ℝ, b.IsReversePartiallyGreedyWith C := Iff.rfl

@[simp, grind =] theorem isReversePartiallyGreedy_iff :
    b.IsReversePartiallyGreedy ↔ ∃ C : ℝ, b.IsReversePartiallyGreedyWith C := Iff.rfl

/-- The optimal reverse partially greedy constant `inf {C | b.IsReversePartiallyGreedyWith C}`. -/
noncomputable def reversePartiallyGreedyConst : ℝ := sInf {C | b.IsReversePartiallyGreedyWith C}

theorem reversePartiallyGreedyConst_def :
    b.reversePartiallyGreedyConst = sInf {C | b.IsReversePartiallyGreedyWith C} := (rfl)

end Definitions

section Characterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isGreedySet_unsignedIndicatorSum_of_subset {b : BiorthogonalBasis 𝕜 X}
    {Λ S : Finset ℕ} (hΛS : Λ ⊆ S) :
    b.IsGreedySet (b.unsignedIndicatorSum S) Λ :=
  (b.isGreedySet_iff _ _).mpr fun n hn _ _ ↦ by
    classical
    rw [b.coord_unsignedIndicatorSum, b.coord_unsignedIndicatorSum, ite_eq_left (hΛS hn)]
    split_ifs <;> simp

private lemma proj_unsignedIndicatorSum_subset {b : BiorthogonalBasis 𝕜 X} {A S : Finset ℕ}
    (hAS : A ⊆ S) : b.proj A (b.unsignedIndicatorSum S) = b.unsignedIndicatorSum A := by
  rw [← b.indicatorSum_const_one, b.proj_indicatorSum, Finset.inter_eq_left.mpr hAS,
    b.indicatorSum_const_one]

private lemma proj_bound_of_disjoint_greedy {b : BiorthogonalBasis 𝕜 X} {C_q C_ℓ Δ : ℝ}
    (hq : b.IsQuasiGreedyProjWith C_q) (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ)
    (hΔ : 0 ≤ Δ) {x y : X} {Λ₀ Λ A : Finset ℕ} (hΛ : b.IsGreedySet x Λ₀) (hsub : Λ ⊆ Λ₀)
    (hdisj : Disjoint A Λ₀) (hcard : A.card ≤ Λ.card)
    (hdom : ‖b.unsignedIndicatorSum A‖ ≤ Δ * ‖b.unsignedIndicatorSum Λ‖)
    (hprojΛ_le : ‖b.proj Λ x‖ ≤ C_q * ‖y‖) :
    ‖b.proj A x‖ ≤ 16 * C_q ^ 3 * C_ℓ * Δ * ‖y‖ := by
  classical
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < C_ℓ := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).1
  by_cases hAne : A.Nonempty
  · have hΛne : Λ.Nonempty :=
      Finset.card_pos.mp ((Finset.card_pos.mpr hAne).trans_le hcard)
    obtain ⟨a₀, ha₀, hamax⟩ := Finset.exists_max_image A (fun n ↦ ‖b.coord n x‖) hAne
    obtain ⟨l₀, hl₀, hlmin⟩ := Finset.exists_min_image Λ (fun n ↦ ‖b.coord n x‖) hΛne
    have ha₀_not_Λ₀ : a₀ ∉ Λ₀ := Finset.disjoint_left.mp hdisj ha₀
    have ha₀_le_l₀ : ‖b.coord a₀ x‖ ≤ ‖b.coord l₀ x‖ :=
      (b.isGreedySet_iff x Λ₀).mp hΛ l₀ (hsub hl₀) a₀ ha₀_not_Λ₀
    have hupper : ‖b.proj A x‖ ≤ 4 * C_q * ‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum A‖ :=
      b.proj_def A x ▸ hq.norm_sum_le_four_mul hamax
    have hlower : ‖b.coord l₀ x‖ * ‖b.unsignedIndicatorSum Λ‖ ≤
        4 * C_q * C_ℓ * ‖b.proj Λ x‖ :=
      b.proj_def Λ x ▸ hq.mul_norm_unsigned_le_of_isSuppression hℓ hlmin
    have h1 : ‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum A‖ ≤
        ‖b.coord l₀ x‖ * (Δ * ‖b.unsignedIndicatorSum Λ‖) :=
      mul_le_mul ha₀_le_l₀ hdom (norm_nonneg _) (norm_nonneg _)
    calc ‖b.proj A x‖
        ≤ 4 * C_q * (‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum A‖) := by linarith
      _ ≤ 4 * C_q * (‖b.coord l₀ x‖ * (Δ * ‖b.unsignedIndicatorSum Λ‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * C_q * Δ * (‖b.coord l₀ x‖ * ‖b.unsignedIndicatorSum Λ‖) := by ring
      _ ≤ 4 * C_q * Δ * (4 * C_q * C_ℓ * ‖b.proj Λ x‖) :=
          mul_le_mul_of_nonneg_left hlower (by positivity)
      _ ≤ 4 * C_q * Δ * (4 * C_q * C_ℓ * (C_q * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprojΛ_le (by positivity))
            (by positivity)
      _ = 16 * C_q ^ 3 * C_ℓ * Δ * ‖y‖ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.proj_empty, norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)

/-- Every `C`-partially greedy constant satisfies `1 ≤ C`. -/
theorem IsPartiallyGreedyWith.one_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsPartiallyGreedyWith C) : 1 ≤ C := by
  have hle := h.2 (b 0) 0 ∅ Finset.card_empty (b.isGreedySet_empty (b 0)) 0 le_rfl
  rw [b.proj_empty, b.partialSum_zero, sub_zero] at hle
  have hpos := b.norm_basis_pos 0; nlinarith

/-- Every `C`-partially greedy biorthogonal basis is suppression `C`-quasi-greedy. -/
theorem IsPartiallyGreedyWith.isSuppressionQuasiGreedyWith {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsPartiallyGreedyWith C) : b.IsSuppressionQuasiGreedyWith C :=
  (b.isSuppressionQuasiGreedyWith_iff C).mpr ⟨h.1, fun x Λ hΛ ↦ by
    simpa only [b.partialSum_zero, sub_zero] using h.2 x Λ.card Λ rfl hΛ 0 (Nat.zero_le _)⟩

/-- Every `C`-partially greedy biorthogonal basis is `C`-conservative. -/
theorem IsPartiallyGreedyWith.isConservativeWith {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsPartiallyGreedyWith C) : b.IsConservativeWith C := by
  classical
  refine ⟨h.1, fun A B hcard hAB ↦ ?_⟩
  by_cases hAne : A.Nonempty
  · let k : ℕ := A.max' hAne + 1
    have hArange : A ⊆ Finset.range k := fun a ha ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A a ha))
    have hBrange : Disjoint B (Finset.range k) := Finset.disjoint_left.mpr fun n hnB hnk ↦ by
      have hlt : n < A.max' hAne + 1 := Finset.mem_range.mp hnk
      have hgt : A.max' hAne < n :=
        (finsetLt_iff A B).mp hAB (A.max' hAne) (Finset.max'_mem A hAne) n hnB
      omega
    let R : Finset ℕ := Finset.range k \ A
    let Λ : Finset ℕ := B ∪ R
    let S : Finset ℕ := B ∪ Finset.range k
    have hdisjBR : Disjoint B R := hBrange.mono_right Finset.sdiff_subset
    have hdisjAR : Disjoint A R := Finset.disjoint_sdiff
    have hdisjAB : Disjoint A B := (hBrange.symm.mono_left hArange)
    have hS_eq₁ : S = A ∪ Λ := by
      ext n; simp only [S, Λ, R, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hS_eq₂ : S = Finset.range k ∪ B := Finset.union_comm B _
    have hk_le : k ≤ Λ.card := by
      have hRcard : R.card = k - A.card := by
        rw [Finset.card_sdiff_of_subset hArange, Finset.card_range]
      rw [Finset.card_union_of_disjoint hdisjBR, hRcard]; omega
    let x : X := b.unsignedIndicatorSum S
    have hΛS : Λ ⊆ S := hS_eq₁ ▸ Finset.subset_union_right
    have hx_sub_Λ : x - b.proj Λ x = b.unsignedIndicatorSum A := by
      dsimp only [x]
      rw [proj_unsignedIndicatorSum_subset hΛS, hS_eq₁, b.unsignedIndicatorSum_def,
        b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisjAB, hdisjAR⟩),
        add_sub_cancel_right]
    have hx_sub_k : x - b.partialSum k x = b.unsignedIndicatorSum B := by
      have hrS : Finset.range k ⊆ S := Finset.subset_union_right
      dsimp only [x]
      rw [b.partialSum_eq_proj, proj_unsignedIndicatorSum_subset hrS, hS_eq₂,
        b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
        Finset.sum_union hBrange.symm, add_sub_cancel_left]
    have hbound := h.2 x Λ.card Λ rfl (isGreedySet_unsignedIndicatorSum_of_subset hΛS) k hk_le
    rwa [hx_sub_Λ, hx_sub_k] at hbound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.unsignedIndicatorSum_empty, norm_zero]
    exact mul_nonneg h.1.le (norm_nonneg _)

/-- A projection quasi-greedy and conservative biorthogonal basis is partially greedy. -/
theorem isPartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isConservativeWith
    {b : BiorthogonalBasis 𝕜 X} {C_q C_ℓ Δ_c : ℝ}
    (hq : b.IsQuasiGreedyProjWith C_q) (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ)
    (hc : b.IsConservativeWith Δ_c) :
    b.IsPartiallyGreedyWith (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ_c) := by
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < C_ℓ := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).1
  have hΔ : 0 < Δ_c := hc.1
  refine ⟨by positivity, fun x m Λ hΛcard hΛ k hkm ↦ ?_⟩
  let I : Finset ℕ := Finset.range k
  have hsplit : x - b.proj Λ x = (x - b.proj I x) + b.proj (I \ Λ) x - b.proj (Λ \ I) x := by
    have h1 : b.proj I x = b.proj (I \ Λ) x + b.proj (I ∩ Λ) x := by
      rw [b.proj_def, b.proj_def, b.proj_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter I Λ),
        Finset.sdiff_union_inter]
    have h2 : b.proj Λ x = b.proj (Λ \ I) x + b.proj (I ∩ Λ) x := by
      rw [b.proj_def, b.proj_def, b.proj_def, Finset.inter_comm I Λ,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter Λ I), Finset.sdiff_union_inter]
    rw [h1, h2]; abel
  have hΛI_greedy : b.IsGreedySet (x - b.proj I x) (Λ \ I) :=
    b.isGreedySet_sub_proj_sdiff hΛ I
  have hproj_ΛI : ‖b.proj (Λ \ I) x‖ ≤ C_q * ‖x - b.proj I x‖ := by
    have heq : (Λ \ I) \ I = Λ \ I := by ext n; simp
    have h1 := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).2 (x - b.proj I x) (Λ \ I) hΛI_greedy
    rwa [b.proj_sub_proj_apply, heq] at h1
  have hdisj : Disjoint (I \ Λ) Λ := Finset.disjoint_sdiff.symm
  have hlt : FinsetLt (I \ Λ) (Λ \ I) := (finsetLt_iff _ _).mpr fun a ha b' hb' ↦ by
    have haI : a < k := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    have hbI : ¬ b' < k := fun hlt' ↦ (Finset.mem_sdiff.mp hb').2 (Finset.mem_range.mpr hlt')
    omega
  have hcard : (I \ Λ).card ≤ (Λ \ I).card := by
    have h1 : (I \ Λ).card + (I ∩ Λ).card = I.card := Finset.card_sdiff_add_card_inter I Λ
    have h2 : (Λ \ I).card + (Λ ∩ I).card = Λ.card := Finset.card_sdiff_add_card_inter Λ I
    rw [Finset.inter_comm Λ I] at h2; rw [Finset.card_range] at h1; omega
  have hproj_IΛ : ‖b.proj (I \ Λ) x‖ ≤ 16 * C_q ^ 3 * C_ℓ * Δ_c * ‖x - b.proj I x‖ :=
    proj_bound_of_disjoint_greedy hq hℓ hΔ.le hΛ Finset.sdiff_subset hdisj hcard
      (hc.2 (I \ Λ) (Λ \ I) hcard hlt) hproj_ΛI
  rw [b.partialSum_eq_proj, hsplit]
  calc ‖(x - b.proj I x) + b.proj (I \ Λ) x - b.proj (Λ \ I) x‖
      ≤ ‖(x - b.proj I x) + b.proj (I \ Λ) x‖ + ‖b.proj (Λ \ I) x‖ := norm_sub_le _ _
    _ ≤ ‖x - b.proj I x‖ + ‖b.proj (I \ Λ) x‖ + ‖b.proj (Λ \ I) x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x - b.proj I x‖ + 16 * C_q ^ 3 * C_ℓ * Δ_c * ‖x - b.proj I x‖ +
          C_q * ‖x - b.proj I x‖ :=
        add_le_add (add_le_add le_rfl hproj_IΛ) hproj_ΛI
    _ = (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ_c) * ‖x - b.proj I x‖ := by ring

/-- **Partially greedy characterization**: a semi-normalized biorthogonal basis is partially
greedy if and only if it is projection quasi-greedy and conservative. -/
theorem isPartiallyGreedy_iff_isQuasiGreedyProj_and_isConservative
    (b : BiorthogonalBasis 𝕜 X) :
    b.IsPartiallyGreedy ↔ b.IsQuasiGreedyProj ∧ b.IsConservative := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨(b.isQuasiGreedyProj_iff).mpr
    ⟨1 + C, hC.isSuppressionQuasiGreedyWith.isQuasiGreedyProjWith⟩, ⟨C, hC.isConservativeWith⟩⟩, ?_⟩
  intro ⟨hqex, ⟨Δ_c, hc⟩⟩
  obtain ⟨C_q, hq⟩ := (b.isQuasiGreedyProj_iff).mp hqex
  exact ⟨_, isPartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isConservativeWith
    hq hq.isSuppressionQuasiGreedyWith hc⟩

/-- Every `C`-reverse partially greedy constant satisfies `1 ≤ C`. -/
theorem IsReversePartiallyGreedyWith.one_le {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : b.IsReversePartiallyGreedyWith C) : 1 ≤ C := by
  have hle := h.2 (b 0) 0 ∅ Finset.card_empty (b.isGreedySet_empty (b 0)) ∅ le_rfl
    ((finsetLt_iff ∅ ∅).mpr fun _ h' ↦ by simp at h')
  rw [b.proj_empty, sub_zero] at hle; have hpos := b.norm_basis_pos 0; nlinarith

/-- Every `C`-reverse partially greedy biorthogonal basis is suppression `C`-quasi-greedy. -/
theorem IsReversePartiallyGreedyWith.isSuppressionQuasiGreedyWith
    {b : BiorthogonalBasis 𝕜 X} {C : ℝ} (h : b.IsReversePartiallyGreedyWith C) :
    b.IsSuppressionQuasiGreedyWith C :=
  (b.isSuppressionQuasiGreedyWith_iff C).mpr ⟨h.1, fun x Λ hΛ ↦ by
    simpa only [b.proj_empty, sub_zero] using
      h.2 x Λ.card Λ rfl hΛ ∅ (Nat.zero_le _)
        ((finsetLt_iff Λ ∅).mpr fun _ _ _ hA ↦ by simp at hA)⟩

/-- Every `C`-reverse partially greedy biorthogonal basis is `C`-reverse conservative. -/
theorem IsReversePartiallyGreedyWith.isReverseConservativeWith
    {b : BiorthogonalBasis 𝕜 X} {C : ℝ} (h : b.IsReversePartiallyGreedyWith C) :
    b.IsReverseConservativeWith C := by
  classical
  refine ⟨h.1, fun A B hcard hBA ↦ ?_⟩
  have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun n hnB hnA ↦
    Nat.lt_irrefl n ((finsetLt_iff B A).mp hBA n hnB n hnA)
  let S : Finset ℕ := B ∪ A
  let x : X := b.unsignedIndicatorSum S
  have hx_sub_B : x - b.proj B x = b.unsignedIndicatorSum A := by
    dsimp only [x]
    rw [proj_unsignedIndicatorSum_subset Finset.subset_union_left,
      b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
      Finset.sum_union hdisj, add_sub_cancel_left]
  have hx_sub_A : x - b.proj A x = b.unsignedIndicatorSum B := by
    dsimp only [x]
    rw [proj_unsignedIndicatorSum_subset Finset.subset_union_right,
      b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
      Finset.sum_union hdisj, add_sub_cancel_right]
  have hbound := h.2 x B.card B rfl
    (isGreedySet_unsignedIndicatorSum_of_subset Finset.subset_union_left) A hcard hBA
  rwa [hx_sub_B, hx_sub_A] at hbound

/-- A projection quasi-greedy and reverse conservative biorthogonal basis is reverse partially
greedy. -/
theorem isReversePartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isReverseConservativeWith
    {b : BiorthogonalBasis 𝕜 X} {C_q C_ℓ Δ_rc : ℝ}
    (hq : b.IsQuasiGreedyProjWith C_q) (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ)
    (hrc : b.IsReverseConservativeWith Δ_rc) :
    b.IsReversePartiallyGreedyWith (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ_rc) := by
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < C_ℓ := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).1
  have hΔ : 0 < Δ_rc := hrc.1
  refine ⟨by positivity, fun x m Λ hΛcard hΛ A hAcard hΛA ↦ ?_⟩
  have hdisj : Disjoint A Λ := Finset.disjoint_left.mpr fun n hnA hnΛ ↦
    Nat.lt_irrefl n ((finsetLt_iff Λ A).mp hΛA n hnΛ n hnA)
  have hsplit : x - b.proj Λ x = (x - b.proj A x) + b.proj A x - b.proj Λ x := by abel
  have hΛ_greedy_y : b.IsGreedySet (x - b.proj A x) Λ := by
    have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj.symm
    exact heq ▸ b.isGreedySet_sub_proj_sdiff hΛ A
  have hprojΛ : ‖b.proj Λ x‖ ≤ C_q * ‖x - b.proj A x‖ := by
    have heq : Λ \ A = Λ := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj.symm
    have h1 := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).2 (x - b.proj A x) Λ hΛ_greedy_y
    rwa [b.proj_sub_proj_apply, heq] at h1
  have hcard : A.card ≤ Λ.card := hΛcard ▸ hAcard
  have hprojA : ‖b.proj A x‖ ≤ 16 * C_q ^ 3 * C_ℓ * Δ_rc * ‖x - b.proj A x‖ :=
    proj_bound_of_disjoint_greedy hq hℓ hΔ.le hΛ Finset.Subset.rfl hdisj hcard
      (hrc.2 A Λ hcard hΛA) hprojΛ
  rw [hsplit]
  calc ‖(x - b.proj A x) + b.proj A x - b.proj Λ x‖
      ≤ ‖(x - b.proj A x) + b.proj A x‖ + ‖b.proj Λ x‖ := norm_sub_le _ _
    _ ≤ ‖x - b.proj A x‖ + ‖b.proj A x‖ + ‖b.proj Λ x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x - b.proj A x‖ + 16 * C_q ^ 3 * C_ℓ * Δ_rc * ‖x - b.proj A x‖ +
          C_q * ‖x - b.proj A x‖ :=
        add_le_add (add_le_add le_rfl hprojA) hprojΛ
    _ = (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ_rc) * ‖x - b.proj A x‖ := by ring

/-- **Dilworth–Khurana reverse partially greedy characterization**: a semi-normalized
biorthogonal basis is reverse partially greedy if and only if it is projection quasi-greedy
and reverse conservative. -/
theorem isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative
    (b : BiorthogonalBasis 𝕜 X) :
    b.IsReversePartiallyGreedy ↔ b.IsQuasiGreedyProj ∧ b.IsReverseConservative := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨(b.isQuasiGreedyProj_iff).mpr
    ⟨1 + C, hC.isSuppressionQuasiGreedyWith.isQuasiGreedyProjWith⟩,
    ⟨C, hC.isReverseConservativeWith⟩⟩, ?_⟩
  intro ⟨hqex, ⟨Δ_rc, hrc⟩⟩
  obtain ⟨C_q, hq⟩ := (b.isQuasiGreedyProj_iff).mp hqex
  exact ⟨_, isReversePartiallyGreedyWith_of_isQuasiGreedyProjWith_and_isReverseConservativeWith
    hq hq.isSuppressionQuasiGreedyWith hrc⟩

end Characterizations

end BiorthogonalBasis

end GreedyBasis

/-! ### Concrete witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

private lemma norm_biorthogonalBasis_unsignedIndicatorSum_le_one (A : Finset ℕ) :
    ‖biorthogonalBasis.unsignedIndicatorSum A‖ ≤ 1 := by
  refine (norm_le zero_le_one).2 fun i ↦ ?_
  rw [GreedyBasis.BiorthogonalBasis.unsignedIndicatorSum_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, biorthogonalBasis_apply, single_apply]
  classical
  simp only [Finset.sum_ite_eq]
  split_ifs <;> simp

private lemma norm_biorthogonalBasis_unsignedIndicatorSum_eq_one {B : Finset ℕ}
    (hB : B.Nonempty) : ‖biorthogonalBasis.unsignedIndicatorSum B‖ = 1 := by
  refine le_antisymm (norm_biorthogonalBasis_unsignedIndicatorSum_le_one B) ?_
  obtain ⟨i₀, hi₀⟩ := hB
  have hle := norm_coe_le_norm (biorthogonalBasis.unsignedIndicatorSum B) i₀
  rw [GreedyBasis.BiorthogonalBasis.unsignedIndicatorSum_def] at hle ⊢
  simp only [FunLike.coe_sum, Finset.sum_apply, biorthogonalBasis_apply, single_apply] at hle ⊢
  classical
  simp only [Finset.sum_ite_eq, ite_eq_left hi₀, Real.norm_eq_abs, abs_one] at hle
  exact hle

private lemma norm_sub_proj_le_of_isGreedySet_card_ge (x : C₀(ℕ, ℝ)) {Λ A : Finset ℕ}
    (hΛ : biorthogonalBasis.IsGreedySet x Λ) (hcard : A.card ≤ Λ.card) :
    ‖x - biorthogonalBasis.proj Λ x‖ ≤ ‖x - biorthogonalBasis.proj A x‖ := by
  classical
  refine (norm_le (norm_nonneg _)).2 fun i ↦ ?_
  change ‖x i - biorthogonalBasis.proj Λ x i‖ ≤ ‖x - biorthogonalBasis.proj A x‖
  rw [biorthogonalBasis_proj_apply]
  split_ifs with hiΛ
  · simp
  · rw [sub_zero]
    by_cases hiA : i ∈ A
    · have hi_sdiff : i ∈ A \ Λ := Finset.mem_sdiff.mpr ⟨hiA, hiΛ⟩
      have h1 : (A \ Λ).card + (A ∩ Λ).card = A.card := Finset.card_sdiff_add_card_inter A Λ
      have h2 : (Λ \ A).card + (Λ ∩ A).card = Λ.card := Finset.card_sdiff_add_card_inter Λ A
      rw [Finset.inter_comm Λ A] at h2
      have hpos : 0 < (Λ \ A).card := by
        have : 0 < (A \ Λ).card := Finset.card_pos.mpr ⟨i, hi_sdiff⟩
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjΛ : j ∈ Λ := (Finset.mem_sdiff.mp hj).1
      have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
      have hle_coord : ‖x i‖ ≤ ‖x j‖ := by
        simpa only [biorthogonalBasis_coord, evalCLM_apply] using
          ((biorthogonalBasis.isGreedySet_iff x Λ).mp hΛ j hjΛ i hiΛ)
      have hle_norm : ‖x j‖ ≤ ‖x - biorthogonalBasis.proj A x‖ := by
        have h := norm_coe_le_norm (x - biorthogonalBasis.proj A x) j
        change ‖x j - biorthogonalBasis.proj A x j‖ ≤ ‖x - biorthogonalBasis.proj A x‖ at h
        rwa [biorthogonalBasis_proj_apply, ite_eq_right hjA, sub_zero] at h
      exact hle_coord.trans hle_norm
    · have h := norm_coe_le_norm (x - biorthogonalBasis.proj A x) i
      change ‖x i - biorthogonalBasis.proj A x i‖ ≤ ‖x - biorthogonalBasis.proj A x‖ at h
      rwa [biorthogonalBasis_proj_apply, ite_eq_right hiA, sub_zero] at h

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is `1`-conservative. -/
theorem biorthogonalBasis_isConservativeWith_one : biorthogonalBasis.IsConservativeWith 1 := by
  refine ⟨one_pos, fun A B hcard _ ↦ ?_⟩; rw [one_mul]
  by_cases hAne : A.Nonempty
  · have hBne : B.Nonempty :=
      Finset.card_pos.mp ((Finset.card_pos.mpr hAne).trans_le hcard)
    rw [norm_biorthogonalBasis_unsignedIndicatorSum_eq_one hBne]
    exact norm_biorthogonalBasis_unsignedIndicatorSum_le_one A
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne,
      GreedyBasis.BiorthogonalBasis.unsignedIndicatorSum_empty, norm_zero]
    exact norm_nonneg _

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is `1`-reverse conservative. -/
theorem biorthogonalBasis_isReverseConservativeWith_one :
    biorthogonalBasis.IsReverseConservativeWith 1 := by
  refine ⟨one_pos, fun A B hcard _ ↦ ?_⟩; rw [one_mul]
  by_cases hAne : A.Nonempty
  · have hBne : B.Nonempty :=
      Finset.card_pos.mp ((Finset.card_pos.mpr hAne).trans_le hcard)
    rw [norm_biorthogonalBasis_unsignedIndicatorSum_eq_one hBne]
    exact norm_biorthogonalBasis_unsignedIndicatorSum_le_one A
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne,
      GreedyBasis.BiorthogonalBasis.unsignedIndicatorSum_empty, norm_zero]
    exact norm_nonneg _

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is `1`-partially greedy. -/
theorem biorthogonalBasis_isPartiallyGreedyWith_one :
    biorthogonalBasis.IsPartiallyGreedyWith 1 :=
  ⟨one_pos, fun x m Λ hΛcard hΛ k hkm ↦ by
    rw [one_mul, biorthogonalBasis.partialSum_eq_proj]
    exact norm_sub_proj_le_of_isGreedySet_card_ge x hΛ (by simpa [hΛcard] using hkm)⟩

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is `1`-reverse partially greedy. -/
theorem biorthogonalBasis_isReversePartiallyGreedyWith_one :
    biorthogonalBasis.IsReversePartiallyGreedyWith 1 :=
  ⟨one_pos, fun x m Λ hΛcard hΛ A hAcard _ ↦ by
    rw [one_mul]
    exact norm_sub_proj_le_of_isGreedySet_card_ge x hΛ (hΛcard ▸ hAcard)⟩

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is not `(1 / 2)`-partially
greedy. -/
theorem not_biorthogonalBasis_isPartiallyGreedyWith_half :
    ¬ biorthogonalBasis.IsPartiallyGreedyWith (1 / 2) := fun h ↦ by linarith [h.one_le]

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical biorthogonal basis is not `(1 / 2)`-reverse
partially greedy. -/
theorem not_biorthogonalBasis_isReversePartiallyGreedyWith_half :
    ¬ biorthogonalBasis.IsReversePartiallyGreedyWith (1 / 2) := fun h ↦ by linarith [h.one_le]

end ZeroAtInftyContinuousMap
