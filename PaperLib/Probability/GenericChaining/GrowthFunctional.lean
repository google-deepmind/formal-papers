/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs

/-!
# Talagrand's Growth Functional Theorem and Truncated Chaining Corollaries

Reusable Layer 3 theory of Talagrand's growth-functional method for bounding $\gamma_2(T, d)$ on
any pseudo-$K$-quasimetric space (`IsPseudoQuasiMetric d K`, arbitrary `T : Set X`):
1. **Separated set families & packing-covering duality**: `IsSeparatedSetFamily` (one-sided),
   `IsTwoSidedSeparatedSetFamily` (two-sided), pairwise disjointness for $r > 2 K$, ratio
   monotonicity, and `IsPseudoQuasiMetric.exists_quasiCover_of_forall_not_separated`.
2. **Multiscale growth conditions & horizon**: `SatisfiesTwoSidedGrowthCondition`,
   `SatisfiesGrowthCondition`, `SatisfiesTruncatedTwoSidedGrowthCondition`,
   `SatisfiesTruncatedGrowthCondition`, `exists_add_le_iff_inf'_add_le`, and `growthHorizon k`.
3. **Talagrand's Growth Functional Theorem**:
   greedy tree with 3-scale telescoping (`R (j + 3) ≤ a_j / r` under sharp `4 * K ^ 2 ≤ r`):
   two-sided `200 * (r / c_star) * F 0 T + 50 * K * quasiDiam d T`; one-sided (all `r ≥ 4` via
   `r' = K ^ 2 * r`) `200 * (K ^ 2 * r / c_star) * F 0 T + 50 * K * quasiDiam d T`.
4. **Truncated Growth Functional Corollaries**: tail-sum extension beyond
   `growthHorizon k` (`+ 1200 * r * L` two-sided, `+ 1200 * K ^ 2 * r * L` one-sided).
5. **Non-vacuity & sharpness witnesses**: `Fin 4` discrete metric witness exercising `h = 0`,
   sharpness of `2 * K < r` (`K = 2, r = 4` on `ℝ`), concrete `growthHorizon` values, and negative
   non-tautology witnesses on `Fin 2` and `Fin 4`.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Separated Set Families and Packing-Covering Duality -/

section SeparatedFamilies
variable {X : Type*} {d : X → X → ℝ} {K : ℝ}

/-- One-sided `(a, r)`-separated set family in `T`: centers `x : Fin m → X` in `T` with
`a ≤ d (x i) (x j)` (`i ≠ j`) and `H i ⊆ quasiClosedBallOn d T (x i) (a / r)`. -/
def IsSeparatedSetFamily (d : X → X → ℝ) (T : Set X) (a r : ℝ) {m : ℕ}
    (H : Fin m → Set X) : Prop :=
  ∃ x : Fin m → X, (∀ i, x i ∈ T) ∧ (∀ i j, i ≠ j → a ≤ d (x i) (x j)) ∧
    ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r)

lemma isSeparatedSetFamily_def (d : X → X → ℝ) (T : Set X) (a r : ℝ) {m : ℕ}
    (H : Fin m → Set X) : IsSeparatedSetFamily d T a r H = (∃ x : Fin m → X, (∀ i, x i ∈ T) ∧
      (∀ i j, i ≠ j → a ≤ d (x i) (x j)) ∧ ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r)) := rfl

@[simp, grind =] theorem isSeparatedSetFamily_iff {T : Set X} {a r : ℝ} {m : ℕ}
    {H : Fin m → Set X} : IsSeparatedSetFamily d T a r H ↔ ∃ x : Fin m → X, (∀ i, x i ∈ T) ∧
      (∀ i j, i ≠ j → a ≤ d (x i) (x j)) ∧ ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r) := Iff.rfl

/-- Two-sided `(a, r)`-separated set family in `T`: centers `x : Fin m → X` in `T` with
`a ≤ d (x i) (x j) ≤ a * r` (`i ≠ j`) and `H i ⊆ quasiClosedBallOn d T (x i) (a / r)`. -/
def IsTwoSidedSeparatedSetFamily (d : X → X → ℝ) (T : Set X) (a r : ℝ) {m : ℕ}
    (H : Fin m → Set X) : Prop :=
  ∃ x : Fin m → X, (∀ i, x i ∈ T) ∧ (∀ i j, i ≠ j → a ≤ d (x i) (x j) ∧ d (x i) (x j) ≤ a * r) ∧
    ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r)

lemma isTwoSidedSeparatedSetFamily_def (d : X → X → ℝ) (T : Set X) (a r : ℝ) {m : ℕ}
    (H : Fin m → Set X) : IsTwoSidedSeparatedSetFamily d T a r H = (∃ x : Fin m → X,
      (∀ i, x i ∈ T) ∧ (∀ i j, i ≠ j → a ≤ d (x i) (x j) ∧ d (x i) (x j) ≤ a * r) ∧
      ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r)) := rfl

@[simp, grind =] theorem isTwoSidedSeparatedSetFamily_iff {T : Set X} {a r : ℝ} {m : ℕ}
    {H : Fin m → Set X} : IsTwoSidedSeparatedSetFamily d T a r H ↔ ∃ x : Fin m → X, (∀ i, x i ∈ T) ∧
      (∀ i j, i ≠ j → a ≤ d (x i) (x j) ∧ d (x i) (x j) ≤ a * r) ∧
      ∀ i, H i ⊆ quasiClosedBallOn d T (x i) (a / r) := Iff.rfl

/-- Every two-sided `(a, r)`-separated family is one-sided `(a, r)`-separated. -/
theorem IsTwoSidedSeparatedSetFamily.toOneSided {T : Set X} {a r : ℝ} {m : ℕ}
    {H : Fin m → Set X} (h : IsTwoSidedSeparatedSetFamily d T a r H) :
    IsSeparatedSetFamily d T a r H :=
  let ⟨x, hxT, hsep, hsub⟩ := h; ⟨x, hxT, fun i j hij ↦ (hsep i j hij).1, hsub⟩

/-- Shrinking each set `H i` preserves one-sided `(a, r)`-separation. -/
theorem IsSeparatedSetFamily.mono_sets {T : Set X} {a r : ℝ} {m : ℕ} {H H' : Fin m → Set X}
    (h : IsSeparatedSetFamily d T a r H) (hsub : ∀ i, H' i ⊆ H i) :
    IsSeparatedSetFamily d T a r H' :=
  let ⟨x, hxT, hsep, hball⟩ := h; ⟨x, hxT, hsep, fun i ↦ (hsub i).trans (hball i)⟩

/-- Shrinking each set `H i` preserves two-sided `(a, r)`-separation. -/
theorem IsTwoSidedSeparatedSetFamily.mono_sets {T : Set X} {a r : ℝ} {m : ℕ} {H H' : Fin m → Set X}
    (h : IsTwoSidedSeparatedSetFamily d T a r H) (hsub : ∀ i, H' i ⊆ H i) :
    IsTwoSidedSeparatedSetFamily d T a r H' :=
  let ⟨x, hxT, hsep, hball⟩ := h; ⟨x, hxT, hsep, fun i ↦ (hsub i).trans (hball i)⟩

/-- Decreasing `r₁ ≤ r₂` preserves one-sided `(a, r)`-separation (`0 < r₁`, `0 ≤ a`). -/
theorem IsSeparatedSetFamily.anti_radius_param {T : Set X} {a r₁ r₂ : ℝ} {m : ℕ}
    {H : Fin m → Set X} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) (ha : 0 ≤ a)
    (h : IsSeparatedSetFamily d T a r₂ H) : IsSeparatedSetFamily d T a r₁ H :=
  let ⟨x, hxT, hsep, hball⟩ := h
  ⟨x, hxT, hsep, fun i _ hy ↦
    ⟨(hball i hy).1, (hball i hy).2.trans (div_le_div_of_nonneg_left ha hr₁ hrr)⟩⟩

/-- A two-sided `(a, r₂)`-separated family is one-sided `(a, r₁)`-separated (`0 < r₁ ≤ r₂`). -/
theorem IsTwoSidedSeparatedSetFamily.toOneSided_of_le {T : Set X} {a r₁ r₂ : ℝ} {m : ℕ}
    {H : Fin m → Set X} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂) (ha : 0 ≤ a)
    (h : IsTwoSidedSeparatedSetFamily d T a r₂ H) : IsSeparatedSetFamily d T a r₁ H :=
  h.toOneSided.anti_radius_param hr₁ hrr ha

/-- Sets of an `(a, r)`-separated family are pairwise disjoint whenever `0 < a` and `2 * K < r`. -/
theorem IsPseudoQuasiMetric.pairwiseDisjoint_of_isSeparatedSetFamily
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {a r : ℝ} {m : ℕ} {H : Fin m → Set X}
    (ha : 0 < a) (hr : 2 * K < r) (h : IsSeparatedSetFamily d T a r H) :
    Pairwise fun i j ↦ Disjoint (H i) (H j) := by
  obtain ⟨x, _, hsep, hball⟩ := h
  intro i j hij; refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
  have hrpos : 0 < r := by linarith [hd.pos_const]
  have htri := hd.triangle (x i) y (x j); rw [hd.symm y (x j)] at htri
  have hle : d (x i) (x j) ≤ K * (2 * (a / r)) := by
    nlinarith [hd.nonneg_const, (hball i hyi).2, (hball j hyj).2]
  have hlt : K * (2 * (a / r)) < a := by
    rw [show K * (2 * (a / r)) = 2 * K * a / r by ring, div_lt_iff₀ hrpos]; nlinarith
  linarith [hsep i j hij]

/-- Greedy packing-covering duality: if `S` contains no `m` points pairwise separated by `> ρ`,
then `S` is covered by `< m` closed `d`-balls of radius `ρ` centered in `S`. -/
theorem IsPseudoQuasiMetric.exists_quasiCover_of_forall_not_separated
    (hd : IsPseudoQuasiMetric d K) {S : Set X} {m : ℕ} {ρ : ℝ}
    (hno : ¬ ∃ x : Fin m → X, (∀ i, x i ∈ S) ∧ ∀ i j, i ≠ j → ρ < d (x i) (x j)) :
    ∃ F : Finset X, (F : Set X) ⊆ S ∧ F.card < m ∧ ∀ y ∈ S, ∃ c ∈ F, d y c ≤ ρ := by
  classical
  have hstep : ∀ k : ℕ, ∃ F : Finset X, (F : Set X) ⊆ S ∧ F.card ≤ k ∧
      (∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → ρ < d c₁ c₂) ∧
      (F.card < k → ∀ y ∈ S, ∃ c ∈ F, d y c ≤ ρ) := fun k ↦ by
    induction k with
    | zero => exact ⟨∅, by simp, le_rfl, by simp, fun h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨F, hFS, hcard, hsep, hcov⟩ := ih
      by_cases hdone : ∀ y ∈ S, ∃ c ∈ F, d y c ≤ ρ
      · exact ⟨F, hFS, hcard.trans (Nat.le_succ _), hsep, fun _ ↦ hdone⟩
      · push Not at hdone; obtain ⟨y, hyS, hygt⟩ := hdone
        have hyF : y ∉ F := fun hyin ↦ by
          have hlt := hygt y hyin; rw [hd.self] at hlt
          by_cases hρ : 0 ≤ ρ
          · linarith
          · exact hno ⟨fun _ ↦ y, fun _ ↦ hyS, fun _ _ _ ↦ by rw [hd.self]; linarith⟩
        refine ⟨insert y F, by rw [Finset.coe_insert]; exact Set.insert_subset hyS hFS,
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1),
          fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, fun hlt ↦ ?_⟩
        · rcases Finset.mem_insert.mp hc₁ with rfl | h₁ <;>
            rcases Finset.mem_insert.mp hc₂ with rfl | h₂ <;> first
            | exact (hne rfl).elim | exact hygt c₂ h₂
            | (rw [hd.symm]; exact hygt c₁ h₁) | exact hsep c₁ h₁ c₂ h₂ hne
        · rw [Finset.card_insert_of_notMem hyF] at hlt
          obtain ⟨c, hcF, hle⟩ := hcov (Nat.lt_of_succ_lt_succ hlt) y hyS
          exact (not_lt_of_ge hle (hygt c hcF)).elim
  obtain ⟨F, hFS, _, hsep, hcov⟩ := hstep m
  by_cases hlt : F.card < m
  · exact ⟨F, hFS, hlt, hcov hlt⟩
  · let emb : Fin m ↪ F := (Fin.castLEEmb (le_of_not_gt hlt)).trans F.equivFin.symm.toEmbedding
    exact (hno ⟨fun i ↦ (emb i).val, fun i ↦ hFS (emb i).property, fun i j hij ↦
      hsep _ (emb i).property _ (emb j).property fun heq ↦ hij (emb.injective
          (Subtype.ext heq))⟩).elim

end SeparatedFamilies

/-! ### 2. Multiscale Growth Conditions and Horizon -/

section GrowthConditions
variable {X : Type*} {d : X → X → ℝ}

/-- Two-sided multiscale growth condition on `T` with separation parameter `r ≥ 4` and constant
`c_star > 0` for two-sided `(a, r)`-separated families of size `admissibleCard (h + 1)`. -/
structure SatisfiesTwoSidedGrowthCondition (d : X → X → ℝ) (T : Set X) (r c_star : ℝ)
    (F : ℕ → Set X → ℝ) : Prop where
  /-- Separation ratio satisfies `4 ≤ r`. -/
  four_le : 4 ≤ r
  /-- Growth constant satisfies `0 < c_star`. -/
  pos_const : 0 < c_star
  /-- Nonnegativity on nonempty subsets of `T`. -/
  nonneg : ∀ h S, S.Nonempty → S ⊆ T → 0 ≤ F h S
  /-- Monotonicity on nonempty subsets of `T`. -/
  mono : ∀ h S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂
  /-- Antitonicity in the scale index `h`. -/
  anti_level : ∀ h S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S
  /-- Growth drop on two-sided `(a, r)`-separated families of size `admissibleCard (h + 1)`. -/
  growth : ∀ h a, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
    IsTwoSidedSeparatedSetFamily d T a r H →
    ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j)

@[simp, grind =] theorem satisfiesTwoSidedGrowthCondition_iff {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} : SatisfiesTwoSidedGrowthCondition d T r c_star F ↔
      4 ≤ r ∧ 0 < c_star ∧ (∀ h S, S.Nonempty → S ⊆ T → 0 ≤ F h S) ∧
      (∀ h S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂) ∧
      (∀ h S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S) ∧ ∀ h a, 0 < a →
        ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
          IsTwoSidedSeparatedSetFamily d T a r H →
          ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j) :=
  ⟨fun h ↦ ⟨h.four_le, h.pos_const, h.nonneg, h.mono, h.anti_level, h.growth⟩, fun ⟨a, b, c, e, f,
      g⟩ ↦ ⟨a, b, c, e, f, g⟩⟩

/-- One-sided multiscale growth condition on `T` with `r ≥ 4` and `c_star > 0`. -/
structure SatisfiesGrowthCondition (d : X → X → ℝ) (T : Set X) (r c_star : ℝ)
    (F : ℕ → Set X → ℝ) : Prop where
  /-- Separation ratio satisfies `4 ≤ r`. -/
  four_le : 4 ≤ r
  /-- Growth constant satisfies `0 < c_star`. -/
  pos_const : 0 < c_star
  /-- Nonnegativity on nonempty subsets of `T`. -/
  nonneg : ∀ h S, S.Nonempty → S ⊆ T → 0 ≤ F h S
  /-- Monotonicity on nonempty subsets of `T`. -/
  mono : ∀ h S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂
  /-- Antitonicity in the scale index `h`. -/
  anti_level : ∀ h S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S
  /-- Growth drop on one-sided `(a, r)`-separated families of size `admissibleCard (h + 1)`. -/
  growth : ∀ h a, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
    IsSeparatedSetFamily d T a r H →
    ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j)

@[simp, grind =] theorem satisfiesGrowthCondition_iff {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} : SatisfiesGrowthCondition d T r c_star F ↔
      4 ≤ r ∧ 0 < c_star ∧ (∀ h S, S.Nonempty → S ⊆ T → 0 ≤ F h S) ∧
      (∀ h S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂) ∧
      (∀ h S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S) ∧ ∀ h a, 0 < a →
        ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
          IsSeparatedSetFamily d T a r H →
          ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j) :=
  ⟨fun h ↦ ⟨h.four_le, h.pos_const, h.nonneg, h.mono, h.anti_level, h.growth⟩, fun ⟨a, b, c, e, f,
      g⟩ ↦ ⟨a, b, c, e, f, g⟩⟩

/-- Finite-horizon two-sided multiscale growth condition up to level `h₀`. -/
structure SatisfiesTruncatedTwoSidedGrowthCondition (d : X → X → ℝ) (T : Set X) (r c_star : ℝ)
    (h₀ : ℕ) (F : ℕ → Set X → ℝ) : Prop where
  /-- Separation ratio satisfies `4 ≤ r`. -/
  four_le : 4 ≤ r
  /-- Growth constant satisfies `0 < c_star`. -/
  pos_const : 0 < c_star
  /-- Nonnegativity for `h ≤ h₀` on nonempty subsets of `T`. -/
  nonneg : ∀ h ≤ h₀, ∀ S, S.Nonempty → S ⊆ T → 0 ≤ F h S
  /-- Monotonicity for `h ≤ h₀` on nonempty subsets of `T`. -/
  mono : ∀ h ≤ h₀, ∀ S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂
  /-- Antitonicity for `h < h₀` on nonempty subsets of `T`. -/
  anti_level : ∀ h < h₀, ∀ S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S
  /-- Growth drop for `h < h₀` on two-sided `(a, r)`-separated families. -/
  growth : ∀ h < h₀, ∀ a, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
    (∀ i, (H i).Nonempty) → IsTwoSidedSeparatedSetFamily d T a r H →
    ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j)

@[simp, grind =] theorem satisfiesTruncatedTwoSidedGrowthCondition_iff {T : Set X} {r c_star : ℝ}
    {h₀ : ℕ} {F : ℕ → Set X → ℝ} : SatisfiesTruncatedTwoSidedGrowthCondition d T r c_star h₀ F ↔
      4 ≤ r ∧ 0 < c_star ∧ (∀ h ≤ h₀, ∀ S, S.Nonempty → S ⊆ T → 0 ≤ F h S) ∧
      (∀ h ≤ h₀, ∀ S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂) ∧
      (∀ h < h₀, ∀ S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S) ∧ ∀ h < h₀, ∀ a, 0 < a →
        ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
          IsTwoSidedSeparatedSetFamily d T a r H →
          ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j) :=
  ⟨fun h ↦ ⟨h.four_le, h.pos_const, h.nonneg, h.mono, h.anti_level, h.growth⟩, fun ⟨a, b, c, e, f,
      g⟩ ↦ ⟨a, b, c, e, f, g⟩⟩

/-- Finite-horizon one-sided growth condition up to level `h₀`. -/
structure SatisfiesTruncatedGrowthCondition (d : X → X → ℝ) (T : Set X) (r c_star : ℝ)
    (h₀ : ℕ) (F : ℕ → Set X → ℝ) : Prop where
  /-- Separation ratio satisfies `4 ≤ r`. -/
  four_le : 4 ≤ r
  /-- Growth constant satisfies `0 < c_star`. -/
  pos_const : 0 < c_star
  /-- Nonnegativity for `h ≤ h₀` on nonempty subsets of `T`. -/
  nonneg : ∀ h ≤ h₀, ∀ S, S.Nonempty → S ⊆ T → 0 ≤ F h S
  /-- Monotonicity for `h ≤ h₀` on nonempty subsets of `T`. -/
  mono : ∀ h ≤ h₀, ∀ S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂
  /-- Antitonicity for `h < h₀` on nonempty subsets of `T`. -/
  anti_level : ∀ h < h₀, ∀ S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S
  /-- Growth drop for `h < h₀` on one-sided `(a, r)`-separated families. -/
  growth : ∀ h < h₀, ∀ a, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
    (∀ i, (H i).Nonempty) → IsSeparatedSetFamily d T a r H →
    ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j)

@[simp, grind =] theorem satisfiesTruncatedGrowthCondition_iff {T : Set X} {r c_star : ℝ}
    {h₀ : ℕ} {F : ℕ → Set X → ℝ} : SatisfiesTruncatedGrowthCondition d T r c_star h₀ F ↔
      4 ≤ r ∧ 0 < c_star ∧ (∀ h ≤ h₀, ∀ S, S.Nonempty → S ⊆ T → 0 ≤ F h S) ∧
      (∀ h ≤ h₀, ∀ S₁ S₂, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ T → F h S₁ ≤ F h S₂) ∧
      (∀ h < h₀, ∀ S, S.Nonempty → S ⊆ T → F (h + 1) S ≤ F h S) ∧ ∀ h < h₀, ∀ a, 0 < a →
        ∀ H : Fin (admissibleCard (h + 1)) → Set X, (∀ i, (H i).Nonempty) →
          IsSeparatedSetFamily d T a r H →
          ∃ i, F (h + 1) (H i) + c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ F h (⋃ j, H j) :=
  ⟨fun h ↦ ⟨h.four_le, h.pos_const, h.nonneg, h.mono, h.anti_level, h.growth⟩, fun ⟨a, b, c, e, f,
      g⟩ ↦ ⟨a, b, c, e, f, g⟩⟩

/-- Antitonicity across arbitrary levels `h₁ ≤ h₂` for a two-sided growth functional. -/
theorem SatisfiesTwoSidedGrowthCondition.anti_level_of_le {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F)
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {S : Set X} (hSne : S.Nonempty) (hST : S ⊆ T) :
    F h₂ S ≤ F h₁ S := by
  induction hle with
  | refl => exact le_rfl | step _ ih => exact (hF.anti_level _ S hSne hST).trans ih

/-- Equivalence between `∃ i, f i + c ≤ b` and `Finset.univ.inf' _ f + c ≤ b` on nonempty `Fin`. -/
theorem exists_add_le_iff_inf'_add_le {m : ℕ} [NeZero m] {f : Fin m → ℝ} {c b : ℝ} :
    (∃ i : Fin m, f i + c ≤ b) ↔ Finset.univ.inf' Finset.univ_nonempty f + c ≤ b :=
  ⟨fun ⟨i, hi⟩ ↦ le_trans (add_le_add_left (Finset.inf'_le f (Finset.mem_univ i)) c) hi,
   fun h ↦ let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; ⟨i, by linarith⟩⟩

/-- One-sided growth at ratio `r` implies two-sided growth at any larger ratio `r' ≥ r`. -/
theorem SatisfiesGrowthCondition.toTwoSided_of_le {T : Set X} {r r' c_star : ℝ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesGrowthCondition d T r c_star F) (hrr : r ≤ r') :
    SatisfiesTwoSidedGrowthCondition d T r' c_star F :=
  ⟨hF.four_le.trans hrr, hF.pos_const, hF.nonneg, hF.mono, hF.anti_level, fun h a ha H hHne hsep ↦
    hF.growth h a ha H hHne (hsep.toOneSided_of_le (by linarith [hF.four_le]) hrr ha.le)⟩

/-- Every one-sided growth condition implies the two-sided condition at the same ratio `r`. -/
theorem SatisfiesGrowthCondition.toTwoSided {T : Set X} {r c_star : ℝ} {F : ℕ → Set X → ℝ}
    (hF : SatisfiesGrowthCondition d T r c_star F) :
    SatisfiesTwoSidedGrowthCondition d T r c_star F := hF.toTwoSided_of_le le_rfl

/-- Truncating a full two-sided growth condition to horizon `h₀`. -/
theorem SatisfiesTwoSidedGrowthCondition.toTruncated {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F) (h₀ : ℕ) :
    SatisfiesTruncatedTwoSidedGrowthCondition d T r c_star h₀ F :=
  ⟨hF.four_le, hF.pos_const, fun h _ ↦ hF.nonneg h, fun h _ ↦ hF.mono h,
    fun h _ ↦ hF.anti_level h, fun h _ ↦ hF.growth h⟩

/-- Truncating a full one-sided growth condition to horizon `h₀`. -/
theorem SatisfiesGrowthCondition.toTruncated {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesGrowthCondition d T r c_star F) (h₀ : ℕ) :
    SatisfiesTruncatedGrowthCondition d T r c_star h₀ F :=
  ⟨hF.four_le, hF.pos_const, fun h _ ↦ hF.nonneg h, fun h _ ↦ hF.mono h,
    fun h _ ↦ hF.anti_level h, fun h _ ↦ hF.growth h⟩

/-- Truncated one-sided growth at ratio `r` implies truncated two-sided growth at `r' ≥ r`. -/
theorem SatisfiesTruncatedGrowthCondition.toTwoSided_of_le {T : Set X} {r r' c_star : ℝ} {h₀ : ℕ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTruncatedGrowthCondition d T r c_star h₀ F) (hrr : r ≤ r') :
    SatisfiesTruncatedTwoSidedGrowthCondition d T r' c_star h₀ F :=
  ⟨hF.four_le.trans hrr, hF.pos_const, hF.nonneg, hF.mono, hF.anti_level, fun h hh a ha H hHne hs ↦
    hF.growth h hh a ha H hHne (hs.toOneSided_of_le (by linarith [hF.four_le]) hrr ha.le)⟩

/-- Truncation growth horizon: largest `h : ℕ` satisfying `2 * 2 ^ h ≤ k * (h - 1)`
(`2 ^ (2 ^ h) ≤ 2 ^ (k * (h - 1) / 2)`), or `0` if empty. -/
noncomputable def growthHorizon (k : ℝ) : ℕ :=
  sSup {h : ℕ | (2 : ℝ) * (2 : ℝ) ^ h ≤ k * ((h : ℝ) - 1)}

lemma growthHorizon_def (k : ℝ) :
    growthHorizon k = sSup {h : ℕ | (2 : ℝ) * (2 : ℝ) ^ h ≤ k * ((h : ℝ) - 1)} := rfl

private lemma sq_le_two_pow_of_four_le {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have h1 : 2 * m + 1 ≤ m * m := by nlinarith
    exact (by ring : (m + 1) * (m + 1) = m * m + (2 * m + 1)).trans_le <|
      (Nat.add_le_add ih (h1.trans ih)).trans_eq (by rw [pow_succ, mul_two])

/-- The set `{h : ℕ | 2 * 2 ^ h ≤ k * (h - 1)}` is bounded above for every `k : ℝ`. -/
theorem bddAbove_growthHorizon_set (k : ℝ) :
    BddAbove {h : ℕ | (2 : ℝ) * (2 : ℝ) ^ h ≤ k * ((h : ℝ) - 1)} := by
  refine ⟨max 4 (Nat.ceil k + 1), fun h hh ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have h4 : 4 ≤ h := (le_max_left _ _).trans hgt.le
  have hk : k ≤ (h : ℝ) := (Nat.le_ceil k).trans (by
    exact_mod_cast (show Nat.ceil k ≤ h by have := lt_of_le_of_lt (le_max_right _ _) hgt; omega))
  have hsq : ((h * h : ℕ) : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast sq_le_two_pow_of_four_le h4
  push_cast at hsq; have h4r : (4 : ℝ) ≤ h := by exact_mod_cast h4
  have hm : k * ((h : ℝ) - 1) ≤ (h : ℝ) * (h : ℝ) := by nlinarith
  have hh' : (2 : ℝ) * (2 : ℝ) ^ h ≤ k * ((h : ℝ) - 1) := hh
  linarith [show (0 : ℝ) < (2 : ℝ) ^ h by positivity]

/-- Exponential-form characterization of `growthHorizon`. -/
theorem growthHorizon_eq_sSup_rpow (k : ℝ) : growthHorizon k =
    sSup {h : ℕ | (2 : ℝ) ^ ((2 : ℝ) ^ h) ≤ (2 : ℝ) ^ (k * ((h : ℝ) - 1) / 2)} := by
  rw [growthHorizon_def]; congr 1; ext h
  simp only [mem_ofPred_eq, Real.rpow_le_rpow_left_iff one_lt_two]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Any `h : ℕ` with `2 * 2 ^ h ≤ k * (h - 1)` lies at or below `growthHorizon k`. -/
theorem le_growthHorizon_of_two_mul_two_pow_le {k : ℝ} {h : ℕ}
    (hh : (2 : ℝ) * (2 : ℝ) ^ h ≤ k * ((h : ℝ) - 1)) : h ≤ growthHorizon k :=
  le_csSup (bddAbove_growthHorizon_set k) hh

/-- Above `growthHorizon k`, the strict inequality `k * (h - 1) < 2 * 2 ^ h` holds. -/
theorem lt_two_mul_two_pow_of_growthHorizon_lt {k : ℝ} {h : ℕ} (hh : growthHorizon k < h) :
    k * ((h : ℝ) - 1) < (2 : ℝ) * (2 : ℝ) ^ h :=
  lt_of_not_ge fun hle ↦ not_le_of_gt hh (le_growthHorizon_of_two_mul_two_pow_le hle)

/-- Exponential form: `2 ^ (2 ^ h) ≤ 2 ^ (k * (h - 1) / 2) → h ≤ growthHorizon k`. -/
theorem le_growthHorizon_of_rpow_two_pow_le {k : ℝ} {h : ℕ}
    (hh : (2 : ℝ) ^ ((2 : ℝ) ^ h) ≤ (2 : ℝ) ^ (k * ((h : ℝ) - 1) / 2)) : h ≤ growthHorizon k := by
  rw [Real.rpow_le_rpow_left_iff one_lt_two] at hh
  exact le_growthHorizon_of_two_mul_two_pow_le (by linarith)

/-- Exponential form: `growthHorizon k < h → 2 ^ (k * (h - 1) / 2) < 2 ^ (2 ^ h)`. -/
theorem rpow_lt_rpow_two_pow_of_growthHorizon_lt {k : ℝ} {h : ℕ} (hh : growthHorizon k < h) :
    (2 : ℝ) ^ (k * ((h : ℝ) - 1) / 2) < (2 : ℝ) ^ ((2 : ℝ) ^ h) := by
  rw [Real.rpow_lt_rpow_left_iff one_lt_two]; linarith [lt_two_mul_two_pow_of_growthHorizon_lt hh]

end GrowthConditions

/-! ### 3. Talagrand's Growth Functional Theorem -/

section GrowthTheorem
variable {X : Type*} {d : X → X → ℝ} {K : ℝ}

private lemma two_rpow_half_pos' (h : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ((h : ℝ) / 2) :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma two_rpow_half_succ' (h : ℕ) :
    (2 : ℝ) ^ (((h + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 * (2 : ℝ) ^ ((h : ℝ) / 2) := by
  rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow, mul_comm]

private lemma real_sqrt_two_le_142 : Real.sqrt 2 ≤ 1.42 := by
  have := Real.sqrt_nonneg 2; nlinarith [Real.sq_sqrt zero_le_two]

private lemma gamma2_le_of_ennreal_bound {T : Set X} (hfin : quasiEDiam d T ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ennrealGamma2 T d ≤ ENNReal.ofReal a + ENNReal.ofReal b * quasiEDiam d T) :
    gamma2 T d ≤ a + b * quasiDiam d T := by
  rw [← ENNReal.ofReal_toReal hfin, ← quasiDiam_def, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add ha (mul_nonneg hb (quasiDiam_nonneg d T))] at h
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ha (mul_nonneg hb (quasiDiam_nonneg d T))) h

private lemma sum_Icc_two_rpow_half_le (u v : ℕ) (huv : u ≤ v) :
    (∑ h ∈ Finset.Icc u v, (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
      (2 + Real.sqrt 2) * (2 : ℝ) ^ ((v : ℝ) / 2) := by
  have htel : (Real.sqrt 2 - 1) * (∑ h ∈ Finset.Icc u v, (2 : ℝ) ^ ((h : ℝ) / 2)) =
      (2 : ℝ) ^ (((v + 1 : ℕ) : ℝ) / 2) - (2 : ℝ) ^ ((u : ℝ) / 2) := by
    induction v, huv using Nat.le_induction with
    | base => simp only [Finset.Icc_self, Finset.sum_singleton]; rw [two_rpow_half_succ']; ring
    | succ k _ ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, two_rpow_half_succ' (k + 1)]; ring
  have hle : (Real.sqrt 2 - 1) * (∑ h ∈ Finset.Icc u v, (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
      Real.sqrt 2 * (2 : ℝ) ^ ((v : ℝ) / 2) := by
    rw [htel, two_rpow_half_succ']; linarith [two_rpow_half_pos' u]
  have hs := Real.sq_sqrt zero_le_two
  have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.sqrt 2 + 1)
  rw [← mul_assoc, show (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 by nlinarith, one_mul,
    ← mul_assoc, show (Real.sqrt 2 + 1) * Real.sqrt 2 = 2 + Real.sqrt 2 by nlinarith] at this
  exact this

private lemma sum_range_sub_shift_three (g : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (g j - g (j + 3))) =
      (g 0 + g 1 + g 2) - (g (N + 1) + g (N + 2) + g (N + 3)) := by
  induction N with | zero => simp; ring | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private def treeBudget : ℕ → ℕ | 0 => 1 | h + 1 => treeBudget h * (admissibleCard (h + 1) + 1)

private def treeExp : ℕ → ℕ | 0 => 0 | h + 1 => treeExp h + (2 ^ (h + 1) + 1)

private lemma treeBudget_le_admissibleCard (h : ℕ) : treeBudget h ≤ admissibleCard (h + 2) := by
  have hle : ∀ n, treeBudget n ≤ 2 ^ treeExp n := fun n ↦ by
    induction n with
    | zero => simp [treeBudget, treeExp]
    | succ k ih =>
      have hs : admissibleCard (k + 1) + 1 ≤ 2 ^ (2 ^ (k + 1) + 1) := by
        simp only [admissibleCard_succ, pow_succ, mul_two]
        exact Nat.add_le_add_left Nat.one_le_two_pow _
      exact (Nat.mul_le_mul ih hs).trans_eq (by rw [← pow_add, treeExp])
  have hsum : ∀ n, treeExp n + 2 = 2 ^ (n + 1) + n := fun n ↦ by
    induction n with | zero => decide | succ k ih => simp only [treeExp, pow_succ]; omega
  have hlt : h < 2 ^ (h + 1) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have := hsum h; have : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ']
  rw [admissibleCard_succ]; exact (hle h).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

private noncomputable def greedyRem {X : Type*} (d : X → X → ℝ) (T : Set X) (a : ℝ)
    (pick : Set X → X) (S : Set X) : ℕ → Set X
  | 0 => S
  | k + 1 => by
      classical
      exact if (greedyRem d T a pick S k).Nonempty then
        greedyRem d T a pick S k \ quasiClosedBallOn d T (pick (greedyRem d T a pick S k)) a else ∅

private lemma greedyRem_anti {T : Set X} {a : ℝ} {pick : Set X → X} {S : Set X} :
    Antitone (greedyRem d T a pick S) := antitone_nat_of_succ_le fun k ↦ by
  classical
  change (if (greedyRem d T a pick S k).Nonempty then _ else ∅) ⊆ greedyRem d T a pick S k
  split_ifs <;> [exact sdiff_subset; exact empty_subset _]

private lemma pairwise_flatMap_disjoint {α : Type*} {s : α → Set X} {L : List α} {f : α → List α}
    (hL : L.Pairwise fun p q ↦ Disjoint (s p) (s q))
    (hf : ∀ p ∈ L, (f p).Pairwise fun a b ↦ Disjoint (s a) (s b))
    (hsub : ∀ p ∈ L, ∀ a ∈ f p, s a ⊆ s p) :
    (L.flatMap f).Pairwise fun a b ↦ Disjoint (s a) (s b) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.pairwise_append]; rw [List.pairwise_cons] at hL
    refine ⟨hf p List.mem_cons_self, ih hL.2 (fun q hq ↦ hf q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hsub q (List.mem_cons_of_mem p hq)), fun a ha b hb ↦ ?_⟩
    obtain ⟨q, hq, hbq⟩ := List.mem_flatMap.mp hb
    exact (hL.1 q hq).mono (hsub p List.mem_cons_self a ha)
      (hsub q (List.mem_cons_of_mem p hq) b hbq)

private lemma pairwise_disjoint_of_ne {α : Type*} {s : α → Set X} {l : List α}
    (hl : l.Pairwise fun a b ↦ Disjoint (s a) (s b)) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Disjoint (s a) (s b) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb' <;>
      first | exact (hne rfl).elim | exact hl.1 b hb'
            | exact (hl.1 a ha').symm | exact ih hl.2 ha' hb'

private lemma nat_exists_eq_of_step_le_one {sc : ℕ → ℕ} (h0 : sc 0 = 0)
    (hstep : ∀ h, sc (h + 1) ≤ sc h + 1) {k H : ℕ} (hH : k < sc H) : ∃ h ≤ H, sc h = k + 1 := by
  classical
  have hex : ∃ h, k < sc h := ⟨H, hH⟩; let h := Nat.find hex
  have hh_lt : k < sc h := Nat.find_spec hex
  have hh_pos : 0 < h := by by_contra h0'; rw [show h = 0 by omega, h0] at hh_lt; omega
  have hprev : sc (h - 1) ≤ k := Nat.le_of_not_lt (Nat.find_min hex (by omega))
  have hs := hstep (h - 1); rw [Nat.sub_add_cancel hh_pos] at hs
  exact ⟨h, Nat.find_min' hex hH, by omega⟩

private lemma list_sum_map_le {α : Type*} {l : List α} {f : α → ℕ} {c : ℕ}
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    rw [Nat.add_comm (xs.length * c) c]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Single greedy splitting step on a nonempty cell `(S, j, t)` with `S ⊆ quasiClosedBall d t R`. -/
private lemma exists_greedy_split (hd : IsPseudoQuasiMetric d K) {T : Set X} {r c_star : ℝ}
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F)
    (h : ℕ) {S : Set X} (hSne : S.Nonempty) (hST : S ⊆ T) {R : ℝ} (hR : 0 < R)
    {t : X} (hSball : S ⊆ quasiClosedBall d t R) :
    let a := 2 * K * R / r
    ∃ L : List (Set X × Bool × X),
      L.length ≤ admissibleCard (h + 1) + 1 ∧ L.Pairwise (fun p q ↦ Disjoint p.1 q.1) ∧
      (⋃ p ∈ L, p.1) = S ∧ ∀ p ∈ L, p.1.Nonempty ∧ p.1 ⊆ S ∧
        (p.2.1 = true → p.2.2 ∈ p.1 ∧ p.1 ⊆ quasiClosedBall d p.2.2 a) ∧
        (p.2.1 = false → p.2.2 = t ∧ p.1 ⊆ quasiClosedBall d t R ∧
          ∀ z ∈ p.1, F (h + 1) (p.1 ∩ quasiClosedBallOn d T z (a / r)) ≤
            F h S - (1 / 2) * c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2)) := by
  classical
  have hrpos : 0 < r := by linarith [hF.four_le]
  let a : ℝ := 2 * K * R / r
  have ha : 0 < a := div_pos (mul_pos (mul_pos zero_lt_two hd.pos_const) hR) hrpos
  let ε : ℝ := (1 / 2) * c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2)
  have hε : 0 < ε := by have := two_rpow_half_pos' h; have := hF.pos_const; positivity
  have ⟨x₀, _⟩ := hSne
  have hpick_ex : ∀ U : Set X, ∃ x : X, U.Nonempty → U ⊆ T → x ∈ U ∧
      ∀ z ∈ U, F (h + 1) (U ∩ quasiClosedBallOn d T z (a / r)) ≤
        F (h + 1) (U ∩ quasiClosedBallOn d T x (a / r)) + ε := fun U ↦ by
    by_cases hU : U.Nonempty ∧ U ⊆ T
    · obtain ⟨⟨u₀, hu₀⟩, hUT⟩ := hU
      let vals : Set ℝ := (fun z ↦ F (h + 1) (U ∩ quasiClosedBallOn d T z (a / r))) '' U
      have hbdd : BddAbove vals := ⟨F (h + 1) U, by
        rintro _ ⟨z, hz, rfl⟩
        exact hF.mono (h + 1) _ U ⟨z, hz, hUT hz, by rw [hd.self]; positivity⟩
          inter_subset_left hUT⟩
      obtain ⟨_, ⟨x, hxU, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (⟨_, u₀, hu₀, rfl⟩ : vals.Nonempty) (sub_lt_self (sSup vals) hε)
      exact ⟨x, fun _ _ ↦ ⟨hxU, fun z hz ↦ by linarith [le_csSup hbdd ⟨z, hz, rfl⟩]⟩⟩
    · exact ⟨x₀, fun hne hsub ↦ (hU ⟨hne, hsub⟩).elim⟩
  choose pick hpick using hpick_ex
  let m : ℕ := admissibleCard (h + 1); let U : ℕ → Set X := greedyRem d T a pick S
  have hUsub : ∀ k, U k ⊆ S := fun k ↦ greedyRem_anti (Nat.zero_le k)
  let C : ℕ → Set X := fun k ↦
    if (U k).Nonempty then U k ∩ quasiClosedBallOn d T (pick (U k)) a else ∅
  have hUstep : ∀ k, U (k + 1) = U k \ C k := fun k ↦ by
    change (if (U k).Nonempty then U k \ quasiClosedBallOn d T (pick (U k)) a else ∅) = _
    by_cases hne : (U k).Nonempty
    · ext y; simp only [C, hne, ↓reduceIte, mem_sdiff, mem_inter_iff]; tauto
    · simp only [C, hne, ↓reduceIte, sdiff_empty]; exact (Set.not_nonempty_iff_eq_empty.mp hne).symm
  have hCUsub : ∀ k, C k ⊆ U k := fun k ↦ by by_cases hne : (U k).Nonempty <;> simp [C, hne]
  have hdisj_CU : ∀ {i k}, i < k → Disjoint (C i) (U k) := fun {i k} hik ↦
    Set.disjoint_left.mpr fun y hyC hyU ↦ by
      have h' : y ∈ U (i + 1) := greedyRem_anti (Nat.succ_le_of_lt hik) hyU
      rw [hUstep i] at h'; exact h'.2 hyC
  have hunion : ∀ n, (⋃ k < n, C k) ∪ U n = S := fun n ↦ by
    induction n with
    | zero => simp [U, greedyRem]
    | succ k ih =>
      have h1 : (⋃ i < k + 1, C i) = (⋃ i < k, C i) ∪ C k := by
        ext y; simp only [mem_iUnion, mem_union, exists_prop, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ hi.elim (fun h' ↦ Or.inl ⟨i, h', hy⟩) (fun h' ↦ Or.inr (h' ▸ hy)),
          fun h' ↦ h'.elim (fun ⟨i, hi, hy⟩ ↦ ⟨i, Or.inl hi, hy⟩) (fun hy ↦ ⟨k, Or.inr rfl, hy⟩)⟩
      rw [h1, union_assoc, hUstep k, union_sdiff_cancel (hCUsub k), ih]
  let carved : List (Set X × Bool × X) :=
    ((List.finRange m).map fun i ↦ (C i.val, true, pick (U i.val))).filter fun p ↦ p.1.Nonempty
  let L : List (Set X × Bool × X) := if (U m).Nonempty then carved ++ [(U m, false, t)] else carved
  have hcarved_mem : ∀ p ∈ carved, ∃ i : Fin m, p = (C i.val, true, pick (U i.val)) ∧
      (C i.val).Nonempty := fun p hp ↦ by
    simp only [carved, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp
    obtain ⟨⟨i, rfl⟩, hne⟩ := hp; exact ⟨i, rfl, hne⟩
  have hcarved_pw : carved.Pairwise fun p q ↦ Disjoint p.1 q.1 := by
    refine List.Pairwise.filter _ ?_; rw [List.pairwise_map]
    refine (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (hdisj_CU hlt).mono_right (hCUsub _)
    · exact ((hdisj_CU hgt).mono_right (hCUsub _)).symm
  have hUm_growth : (U m).Nonempty →
      ∀ z ∈ U m, F (h + 1) (U m ∩ quasiClosedBallOn d T z (a / r)) ≤ F h S - ε := fun hUm z hz ↦ by
    have hUi_ne : ∀ i : Fin m, (U i.val).Nonempty := fun i ↦
      hUm.mono (greedyRem_anti (le_of_lt i.isLt))
    have hxi : ∀ i : Fin m, pick (U i.val) ∈ U i.val := fun i ↦
      (hpick (U i.val) (hUi_ne i) ((hUsub i.val).trans hST)).1
    let H : Fin m → Set X := fun i ↦ U i.val ∩ quasiClosedBallOn d T (pick (U i.val)) (a / r)
    have hHne : ∀ i : Fin m, (H i).Nonempty := fun i ↦
      ⟨pick (U i.val), hxi i, (hUsub i.val).trans hST (hxi i), by rw [hd.self]; positivity⟩
    have hHsep : IsTwoSidedSeparatedSetFamily d T a r H := by
      refine ⟨fun i ↦ pick (U i.val), fun i ↦ (hUsub i.val).trans hST (hxi i),
        fun i j hij ↦ ⟨?_, ?_⟩, fun _ ↦ inter_subset_right⟩
      · have hlt_sep : ∀ {p q : Fin m}, p.val < q.val → a ≤ d (pick (U p.val)) (pick (U q.val)) :=
          fun {p q} hpq ↦ by
            have hqU : pick (U q.val) ∈ U (p.val + 1) :=
              greedyRem_anti (Nat.succ_le_of_lt hpq) (hxi q)
            rw [hUstep p.val] at hqU; by_contra hnot; push Not at hnot
            exact hqU.2 (by simp only [C, hUi_ne p, ↓reduceIte]
                            exact ⟨hqU.1, (hUsub q.val).trans hST (hxi q), hnot.le⟩)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt <;>
          [exact hlt_sep hlt; (rw [hd.symm]; exact hlt_sep hgt)]
      · have htri := hd.triangle (pick (U i.val)) t (pick (U j.val))
        rw [hd.symm (pick (U i.val)) t] at htri
        have h1 : d t (pick (U i.val)) ≤ R := hSball (hUsub i.val (hxi i))
        have h2 : d t (pick (U j.val)) ≤ R := hSball (hUsub j.val (hxi j))
        have har : a * r = 2 * K * R := div_mul_cancel₀ _ hrpos.ne'
        dsimp only; nlinarith [hd.nonneg_const]
    obtain ⟨i₀, hi₀⟩ := hF.growth h a ha H hHne hHsep
    have hFuni := hF.mono h _ S ((hHne ⟨0, admissibleCard_pos (h + 1)⟩).mono (subset_iUnion H _))
      (iUnion_subset fun i ↦ inter_subset_left.trans (hUsub i.val)) hST
    have hUmsub : U m ⊆ U i₀.val := greedyRem_anti (le_of_lt i₀.isLt)
    have hne_z : (U m ∩ quasiClosedBallOn d T z (a / r)).Nonempty :=
      ⟨z, hz, (hUsub m).trans hST hz, by rw [hd.self]; positivity⟩
    have hmono_z := hF.mono (h + 1) _ _ hne_z (inter_subset_inter_left _ hUmsub)
      (inter_subset_left.trans ((hUsub i₀.val).trans hST))
    have hgreed := (hpick (U i₀.val) (hUi_ne i₀) ((hUsub i₀.val).trans hST)).2 z (hUmsub hz)
    have hε2 : c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) = 2 * ε := by ring
    linarith
  have hmem_L : ∀ p ∈ L, p ∈ carved ∨ (U m).Nonempty ∧ p = (U m, false, t) := fun p hp ↦ by
    by_cases hUm : (U m).Nonempty <;> simp only [L, hUm, ↓reduceIte] at hp
    · exact (List.mem_append.mp hp).imp_right fun hp ↦ ⟨hUm, List.mem_singleton.mp hp⟩
    · exact Or.inl hp
  have hcarved_prop : ∀ p ∈ carved, p.1.Nonempty ∧ p.1 ⊆ S ∧
      (p.2.1 = true → p.2.2 ∈ p.1 ∧ p.1 ⊆ quasiClosedBall d p.2.2 a) ∧
      (p.2.1 = false → p.2.2 = t ∧ p.1 ⊆ quasiClosedBall d t R ∧
        ∀ z ∈ p.1, F (h + 1) (p.1 ∩ quasiClosedBallOn d T z (a / r)) ≤ F h S - ε) := fun p hp ↦ by
    obtain ⟨i, rfl, hCne⟩ := hcarved_mem p hp
    have hUi_ne : (U i.val).Nonempty := hCne.mono (hCUsub i.val)
    refine ⟨hCne, (hCUsub i.val).trans (hUsub i.val), fun _ ↦ ⟨?_, ?_⟩, fun hf ↦ nomatch hf⟩
    · simp only [C, hUi_ne, ↓reduceIte]
      have hx := (hpick (U i.val) hUi_ne ((hUsub i.val).trans hST)).1
      exact ⟨hx, (hUsub i.val).trans hST hx, by rw [hd.self]; exact ha.le⟩
    · simp only [C, hUi_ne, ↓reduceIte]
      exact inter_subset_right.trans (quasiClosedBallOn_subset_quasiClosedBall _ _ _ _)
  have hcarved_len : carved.length ≤ m := (List.length_filter_le _ _).trans (by simp)
  refine ⟨L, ?_, ?_, ?_, fun p hp ↦ (hmem_L p hp).elim (hcarved_prop p) fun ⟨hUm, heq⟩ ↦ by
    subst heq
    exact ⟨hUm, hUsub m, fun ht ↦ (Bool.false_ne_true ht).elim,
      fun _ ↦ ⟨rfl, (hUsub m).trans hSball, hUm_growth hUm⟩⟩⟩
  · by_cases hUm : (U m).Nonempty <;>
      simp only [L, hUm, ↓reduceIte, List.length_append, List.length_singleton] <;>
      [exact Nat.add_le_add_right hcarved_len 1; exact hcarved_len.trans (Nat.le_succ _)]
  · by_cases hUm : (U m).Nonempty <;> simp only [L, hUm, ↓reduceIte]
    · rw [List.pairwise_append]
      refine ⟨hcarved_pw, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
      obtain ⟨i, rfl, _⟩ := hcarved_mem p hp; rw [List.mem_singleton.mp hq]; exact hdisj_CU i.isLt
    · exact hcarved_pw
  · ext y; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨p, hp, hyp⟩ ↦ (hmem_L p hp).elim (fun hc ↦ (hcarved_prop p hc).2.1 hyp)
      (fun ⟨_, heq⟩ ↦ by subst heq; exact hUsub m hyp), fun hyS ↦ ?_⟩
    rw [← hunion m] at hyS
    rcases hyS with hyC | hyU
    · obtain ⟨k, hkm, hyCk⟩ := by simpa only [mem_iUnion, exists_prop] using hyC
      have hmem : (C k, true, pick (U k)) ∈ carved := by
        simp only [carved, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨⟨⟨k, hkm⟩, rfl⟩, ⟨y, hyCk⟩⟩
      exact ⟨(C k, true, pick (U k)), by by_cases hUm : (U m).Nonempty <;> simp [L, hUm, hmem],
        hyCk⟩
    · exact ⟨(U m, false, t), by simp [L, show (U m).Nonempty from ⟨y, hyU⟩], hyU⟩

private noncomputable def buildLevels {X : Type*} (T : Set X) (t₀ : X)
    (step : ℕ → (Set X × ℕ × X) → List (Set X × ℕ × X)) : ℕ → List (Set X × ℕ × X)
  | 0 => [(T, 0, t₀)] | h + 1 => (buildLevels T t₀ step h).flatMap (step h)

private lemma sum_range_block_partition {u : ℕ → ℕ} {f : ℕ → ℝ} (hu0 : u 0 = 0)
    (hu_lt : ∀ j, u j < u (j + 1)) (k : ℕ) :
    (∑ h ∈ Finset.range (u (k + 1)), f h) =
      ∑ j ∈ Finset.range (k + 1), ∑ h ∈ Finset.Icc (u j) (u (j + 1) - 1), f h := by
  induction k with
  | zero =>
    have h1 : 0 < u 1 := hu0 ▸ hu_lt 0
    rw [Finset.sum_range_one]
    congr 1; ext h; simp only [Finset.mem_range, Finset.mem_Icc, hu0, Nat.zero_add]; omega
  | succ k ih =>
    have hlt : u (k + 1) < u (k + 2) := hu_lt (k + 1)
    have hsplit : Finset.range (u (k + 2)) =
        Finset.range (u (k + 1)) ∪ Finset.Icc (u (k + 1)) (u (k + 2) - 1) := by
      ext h; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (u (k + 1))) (Finset.Icc (u (k + 1)) (u (k + 2) - 1)) :=
      Finset.disjoint_left.mpr fun h h1 h2 ↦ by
        simp only [Finset.mem_range] at h1; simp only [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj, ih]
    exact (Finset.sum_range_succ
      (fun j ↦ ∑ h ∈ Finset.Icc (u j) (u (j + 1) - 1), f h) (k + 1)).symm

/-- Core finite-positive-diameter case of Talagrand's two-sided growth functional theorem. -/
private theorem ennrealGamma2_le_of_twoSidedGrowth_pos (hd : IsPseudoQuasiMetric d K)
    {T : Set X} (hTne : T.Nonempty) {r c_star : ℝ} (hrK : 4 * K ^ 2 ≤ r)
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F)
    (hfin : quasiEDiam d T ≠ ⊤) (hDpos : 0 < quasiDiam d T) :
    ennrealGamma2 T d ≤ ENNReal.ofReal (200 * (r / c_star) * F 0 T + 50 * K * quasiDiam d T) := by
  classical
  have hK1 : 1 ≤ K := hd.one_le; have hKpos : 0 < K := hd.pos_const
  have hrpos : 0 < r := by nlinarith
  have hcpos : 0 < c_star := hF.pos_const
  let D : ℝ := quasiDiam d T; let q : ℝ := r / (2 * K)
  have hq2 : 2 ≤ q := by rw [le_div_iff₀ (mul_pos zero_lt_two hKpos)]; nlinarith
  have hqpos : 0 < q := by linarith
  let R : ℕ → ℝ := fun j ↦ D * q⁻¹ ^ j
  have hRpos : ∀ j, 0 < R j := fun j ↦ mul_pos hDpos (pow_pos (inv_pos.mpr hqpos) j)
  have hRsucc : ∀ j, 2 * K * R j / r = R (j + 1) := fun j ↦ by
    simp only [R, pow_succ, q]; field_simp [hKpos.ne', hrpos.ne']
  have hR3 : ∀ j, R (j + 3) ≤ R (j + 1) / r := fun j ↦ by
    have hq2K : 2 * K ≤ q := by rw [le_div_iff₀ (mul_pos zero_lt_two hKpos)]; nlinarith
    have hq_sq : r ≤ q ^ 2 := by
      have : q * (2 * K) = r := div_mul_cancel₀ _ (mul_pos zero_lt_two hKpos).ne'
      nlinarith [mul_le_mul_of_nonneg_left hq2K hqpos.le]
    simp only [R, show q⁻¹ ^ (j + 3) = q⁻¹ ^ (j + 1) * (q ^ 2)⁻¹ by
      rw [pow_add, pow_two, mul_inv]; ring, div_eq_mul_inv]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ hrpos hq_sq) (by positivity)) hDpos.le
  have ⟨t₀, ht₀⟩ := hTne
  have hTball : T ⊆ quasiClosedBall d t₀ (R 0) := fun y hy ↦ by
    simp only [mem_quasiClosedBall, R, pow_zero, mul_one, D, quasiDiam_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_le_quasiEDiam ht₀ hy)
  have hex_step : ∀ (h : ℕ) (p : Set X × ℕ × X), ∃ L : List (Set X × ℕ × X),
      (p.1.Nonempty ∧ p.1 ⊆ T ∧ p.1 ⊆ quasiClosedBall d p.2.2 (R p.2.1)) →
      L.length ≤ admissibleCard (h + 1) + 1 ∧ L.Pairwise (fun u v ↦ Disjoint u.1 v.1) ∧
      (⋃ u ∈ L, u.1) = p.1 ∧
      ∀ u ∈ L, u.1.Nonempty ∧ u.1 ⊆ p.1 ∧ u.1 ⊆ quasiClosedBall d u.2.2 (R u.2.1) ∧
        ((u.2.1 = p.2.1 + 1 ∧ u.2.2 ∈ u.1) ∨ (u.2.1 = p.2.1 ∧ ∀ z ∈ u.1,
          F (h + 1) (u.1 ∩ quasiClosedBallOn d T z (R (p.2.1 + 1) / r)) ≤
            F h p.1 - (1 / 2) * c_star * R (p.2.1 + 1) * (2 : ℝ) ^ ((h : ℝ) / 2))) := fun h p ↦ by
    by_cases hp : p.1.Nonempty ∧ p.1 ⊆ T ∧ p.1 ⊆ quasiClosedBall d p.2.2 (R p.2.1)
    · obtain ⟨L0, hlen, hpw, hu, hprop⟩ :=
        exists_greedy_split hd hF h hp.1 hp.2.1 (hRpos p.2.1) hp.2.2
      refine ⟨L0.map fun q0 ↦ (q0.1, if q0.2.1 then p.2.1 + 1 else p.2.1, q0.2.2), fun _ ↦
        ⟨by simpa using hlen, by rw [List.pairwise_map]; exact hpw, ?_, ?_⟩⟩
      · ext y; simp only [mem_iUnion, exists_prop, List.mem_map, ← hu]
        exact ⟨fun ⟨_, ⟨q0, hq0, rfl⟩, hy⟩ ↦ ⟨q0, hq0, hy⟩,
          fun ⟨q0, hq0, hy⟩ ↦ ⟨_, ⟨q0, hq0, rfl⟩, hy⟩⟩
      · rintro u huL; obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp huL
        obtain ⟨hne, hsub, ht_case, hf_case⟩ := hprop q0 hq0
        cases hb : q0.2.1
        · obtain ⟨hce, hball, hdrop⟩ := hf_case hb
          rw [hRsucc p.2.1] at hdrop; exact ⟨hne, hsub, hce ▸ hball, Or.inr ⟨rfl, hdrop⟩⟩
        · obtain ⟨hmem, hball⟩ := ht_case hb
          rw [hRsucc p.2.1] at hball; exact ⟨hne, hsub, hball, Or.inl ⟨rfl, hmem⟩⟩
    · exact ⟨[], fun h' ↦ (hp h').elim⟩
  choose step hstep using hex_step
  let levels : ℕ → List (Set X × ℕ × X) := buildLevels T t₀ step
  have hinv : ∀ h : ℕ, (levels h).length ≤ treeBudget h ∧
      (levels h).Pairwise (fun u v ↦ Disjoint u.1 v.1) ∧ (⋃ u ∈ levels h, u.1) = T ∧
      ∀ u ∈ levels h, u.1.Nonempty ∧ u.1 ⊆ T ∧ u.1 ⊆ quasiClosedBall d u.2.2 (R u.2.1) := by
    intro h; induction h with
    | zero =>
      refine ⟨le_rfl, List.pairwise_singleton _ _, by simp [levels, buildLevels], fun u hu ↦ ?_⟩
      rw [show levels 0 = [(T, 0, t₀)] from rfl, List.mem_singleton] at hu; subst hu
      exact ⟨hTne, subset_rfl, hTball⟩
    | succ k ih =>
      obtain ⟨hlen, hpw, hunion, hmem⟩ := ih
      have hspec : ∀ p ∈ levels k, _ := fun p hp ↦ hstep k p (hmem p hp)
      refine ⟨?_, pairwise_flatMap_disjoint hpw (fun p hp ↦ (hspec p hp).2.1)
        (fun p hp u hu ↦ ((hspec p hp).2.2.2 u hu).2.1), ?_, fun u hu ↦ ?_⟩
      · change ((levels k).flatMap (step k)).length ≤ _; rw [List.length_flatMap]
        exact (list_sum_map_le fun p hp ↦ (hspec p hp).1).trans (Nat.mul_le_mul_right _ hlen)
      · ext y; change (y ∈ ⋃ u ∈ (levels k).flatMap (step k), u.1) ↔ y ∈ T
        simp only [mem_iUnion, exists_prop, List.mem_flatMap]
        refine ⟨fun ⟨u, ⟨p, hp, hup⟩, hyu⟩ ↦ (hmem p hp).2.1 (((hspec p hp).2.2.2 u hup).2.1 hyu),
          fun hyT ↦ ?_⟩
        have hy1 : y ∈ ⋃ p ∈ levels k, p.1 := hunion.symm ▸ hyT
        simp only [mem_iUnion, exists_prop] at hy1; obtain ⟨p, hp, hyp⟩ := hy1
        have hy2 : y ∈ ⋃ u ∈ step k p, u.1 := (hspec p hp).2.2.1.symm ▸ hyp
        simp only [mem_iUnion, exists_prop] at hy2; obtain ⟨u, hup, hyu⟩ := hy2
        exact ⟨u, ⟨p, hp, hup⟩, hyu⟩
      · obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
        obtain ⟨hne, hsub, hball, _⟩ := (hspec p hp).2.2.2 u hup
        exact ⟨hne, hsub.trans (hmem p hp).2.1, hball⟩
  let B : ℕ → Finset (Set X) := fun h ↦ ((levels h).map Prod.fst).toFinset
  let A : ℕ → Finset (Set X) := fun | 0 => {T} | 1 => {T} | h + 2 => B h
  have hBsub : ∀ h, ∀ S ∈ B h, S ⊆ T := fun h S hS ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    exact ((hinv h).2.2.2 p hp).2.1
  have hA : IsAdmissiblePartitionSeq T A := by
    refine ⟨fun n ↦ ?_, fun n S hS ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n S hS ↦ ?_⟩
    · rcases n with _ | _ | h <;> [simp [A]; simp [A]; exact (List.toFinset_card_le _).trans <|
        (List.length_map _).le.trans <| (hinv h).1.trans (treeBudget_le_admissibleCard h)]
    · rcases n with _ | _ | h <;>
        [exact (Finset.mem_singleton.mp hS).le; exact (Finset.mem_singleton.mp hS).le;
         exact hBsub h S hS]
    · rcases n with _ | _ | h
      · simp [A]
      · simp [A]
      · ext y; simp only [A, B, mem_iUnion, exists_prop, List.mem_toFinset, List.mem_map]
        rw [← (hinv h).2.2.1]; simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hy⟩ ↦ ⟨p, hp, hy⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p.1, ⟨p, hp, rfl⟩, hy⟩⟩
    · rcases n with _ | _ | h
      · simp [A]
      · simp [A]
      · intro S₁ hS₁ S₂ hS₂ hne
        simp only [A, B, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hS₁ hS₂
        obtain ⟨p₁, hp₁, rfl⟩ := hS₁; obtain ⟨p₂, hp₂, rfl⟩ := hS₂
        exact pairwise_disjoint_of_ne (hinv h).2.1 hp₁ hp₂ fun heq ↦ hne (congrArg Prod.fst heq)
    · rcases n with _ | _ | h
      · exact ⟨T, Finset.mem_singleton_self T, (Finset.mem_singleton.mp hS).le⟩
      · exact ⟨T, Finset.mem_singleton_self T, hBsub 0 S hS⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
        obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
        exact ⟨p.1, by simp only [A, B, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩,
          ((hstep h p ((hinv h).2.2.2 p hp)).2.2.2 u hup).2.1⟩
  refine ennrealGamma2_le_of_forall hA fun x hx ↦ ?_
  have hnode_ex : ∀ h : ℕ, ∃ p ∈ levels h, x ∈ p.1 := fun h ↦ by
    have hx' : x ∈ ⋃ p ∈ levels h, p.1 := (hinv h).2.2.1.symm ▸ hx
    simpa only [mem_iUnion, exists_prop] using hx'
  choose node hnode_mem hnode_x using hnode_ex
  have hnode_sub : ∀ h, (node h).1 ⊆ T := fun h ↦ ((hinv h).2.2.2 _ (hnode_mem h)).2.1
  have hnode_ball : ∀ h, (node h).1 ⊆ quasiClosedBall d (node h).2.2 (R (node h).2.1) :=
    fun h ↦ ((hinv h).2.2.2 _ (hnode_mem h)).2.2
  have hnode_step : ∀ h, node (h + 1) ∈ step h (node h) := fun h ↦ by
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp (hnode_mem (h + 1))
    have hpx : x ∈ p.1 := ((hstep h p ((hinv h).2.2.2 p hp)).2.2.2 _ hup).2.1 (hnode_x (h + 1))
    have heq : p = node h := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_of_ne (hinv h).2.1 hp (hnode_mem h) hne)
        hpx (hnode_x h)
    rwa [heq] at hup
  have hcellB : ∀ h, cellOf A (h + 2) x = (node h).1 := fun h ↦ hA.cellOf_eq_of_mem
    (by simp only [A, B, List.mem_toFinset, List.mem_map]; exact ⟨_, hnode_mem h, rfl⟩) (hnode_x h)
  have hSanti : ∀ {h₁ h₂}, h₁ ≤ h₂ → (node h₂).1 ⊆ (node h₁).1 := fun hle ↦ by
    induction hle with
    | refl => exact subset_rfl
    | step _ ih =>
      exact (((hstep _ _ ((hinv _).2.2.2 _ (hnode_mem _))).2.2.2 _ (hnode_step _)).2.1).trans ih
  have hF_anti : ∀ {h₁ h₂}, h₁ ≤ h₂ → F h₂ (node h₂).1 ≤ F h₁ (node h₁).1 := fun hle ↦
    (hF.anti_level_of_le hle ⟨x, hnode_x _⟩ (hnode_sub _)).trans
      (hF.mono _ _ _ ⟨x, hnode_x _⟩ (hSanti hle) (hnode_sub _))
  let sc : ℕ → ℕ := fun h ↦ (node h).2.1
  have hsc0 : sc 0 = 0 := by
    have h0 := hnode_mem 0
    rw [show levels 0 = [(T, 0, t₀)] from rfl, List.mem_singleton] at h0; simp [sc, h0]
  have hsc_step : ∀ h, (sc (h + 1) = sc h + 1 ∧ (node (h + 1)).2.2 ∈ (node (h + 1)).1) ∨
      (sc (h + 1) = sc h ∧ ∀ z ∈ (node (h + 1)).1,
        F (h + 1) ((node (h + 1)).1 ∩ quasiClosedBallOn d T z (R (sc h + 1) / r)) ≤
          F h (node h).1 - (1 / 2) * c_star * R (sc h + 1) * (2 : ℝ) ^ ((h : ℝ) / 2)) := fun h ↦
    ((hstep h (node h) ((hinv h).2.2.2 _ (hnode_mem h))).2.2.2 _ (hnode_step h)).2.2.2
  have hsc_le_succ : ∀ h, sc (h + 1) ≤ sc h + 1 := fun h ↦ by
    rcases hsc_step h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hsc_mono : Monotone sc := monotone_nat_of_le_succ fun h ↦ by
    rcases hsc_step h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hsc_unbdd : ∀ j : ℕ, ∃ h : ℕ, j < sc h := fun j ↦ by
    by_contra hbdd; push Not at hbdd
    have hbdd_r : BddAbove (Set.range sc) := ⟨j, by rintro _ ⟨h, rfl⟩; exact hbdd h⟩
    obtain ⟨h₀, hm0⟩ : sSup (Set.range sc) ∈ Set.range sc := Nat.sSup_mem ⟨sc 0, 0, rfl⟩ hbdd_r
    have hconst : ∀ h ≥ h₀, sc h = sc h₀ := fun h hh ↦
      le_antisymm (hm0.symm ▸ le_csSup hbdd_r ⟨h, rfl⟩) (hsc_mono hh)
    let M : ℕ := max h₀ (Nat.ceil (2 * F 0 T / (c_star * R (sc h₀ + 1))) + 1); let h := 2 * M
    have hh_ge : h₀ ≤ h := by omega
    have hstay : sc (h + 1) = sc h := by rw [hconst (h + 1) (by omega), hconst h hh_ge]
    have hdrop_x := ((hsc_step h).resolve_left (fun h' ↦ by omega)).2 x (hnode_x (h + 1))
    have hFnn : 0 ≤ F (h + 1) ((node (h + 1)).1 ∩ quasiClosedBallOn d T x (R (sc h + 1) / r)) :=
      hF.nonneg (h + 1) _ ⟨x, hnode_x (h + 1), hx, by rw [hd.self]; positivity⟩
        (inter_subset_left.trans (hnode_sub (h + 1)))
    rw [hconst h hh_ge] at hFnn hdrop_x
    have hFtop : F h (node h).1 ≤ F 0 T := hF_anti (Nat.zero_le h) |>.trans
      (hF.mono 0 _ T ⟨x, hnode_x 0⟩ (hnode_sub 0) subset_rfl)
    have hpow : (M : ℝ) < (2 : ℝ) ^ ((h : ℝ) / 2) := by
      rw [show ((h : ℝ) / 2) = (M : ℝ) by simp [h], Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self (n := M)
    have hMgt : 2 * F 0 T / (c_star * R (sc h₀ + 1)) < (M : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil _ < M by omega))
    have := (div_lt_iff₀ (mul_pos hcpos (hRpos _))).mp (hMgt.trans hpow)
    linarith
  have hsc_surj : ∀ j : ℕ, ∃ h : ℕ, sc h = j := fun j ↦ by
    cases j with
    | zero => exact ⟨0, hsc0⟩
    | succ k =>
      obtain ⟨H, hH⟩ := hsc_unbdd k
      obtain ⟨h, _, hh⟩ := nat_exists_eq_of_step_le_one hsc0 hsc_le_succ hH; exact ⟨h, hh⟩
  let u : ℕ → ℕ := fun j ↦ Nat.find (hsc_surj j)
  have hu_eq : ∀ j, sc (u j) = j := fun j ↦ Nat.find_spec (hsc_surj j)
  have hu0 : u 0 = 0 := Nat.le_zero.mp (Nat.find_min' (hsc_surj 0) hsc0)
  have hu_lt : ∀ j, u j < u (j + 1) := fun j ↦ by
    by_contra hge; push Not at hge; have := hsc_mono hge; rw [hu_eq j, hu_eq (j + 1)] at this; omega
  have hu_mono : Monotone u := (strictMono_nat_of_lt_succ hu_lt).monotone
  have hu_range : ∀ j h, u j ≤ h → h < u (j + 1) → sc h = j := fun j h h1 h2 ↦ by
    have hge : j ≤ sc h := hu_eq j ▸ hsc_mono h1
    by_contra hne
    obtain ⟨h', hh'le, hh'eq⟩ :=
      nat_exists_eq_of_step_le_one hsc0 hsc_le_succ (lt_of_le_of_ne hge (Ne.symm hne))
    exact not_le_of_gt (lt_of_le_of_lt hh'le h2) (Nat.find_min' (hsc_surj (j + 1)) hh'eq)
  let v : ℕ → ℕ := fun j ↦ u (j + 1) - 1
  have huv : ∀ j, u j ≤ v j := fun j ↦ Nat.le_sub_one_of_lt (hu_lt j)
  have hsc_v : ∀ j, sc (v j) = j := fun j ↦
    hu_range j (v j) (huv j) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) (hu_lt j)) zero_lt_one)
  have hu_succ_center : ∀ j, (node (u (j + 1))).2.2 ∈ (node (u (j + 1))).1 := fun j ↦ by
    have hst := hsc_step (v j)
    have hpos : 0 < u (j + 1) := lt_of_le_of_lt (Nat.zero_le _) (hu_lt j)
    rw [Nat.sub_add_cancel hpos, hsc_v j, hu_eq (j + 1)] at hst
    exact (hst.resolve_right (fun h' ↦ by omega)).2
  let g : ℕ → ℝ := fun j ↦ F (u j) (node (u j)).1
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ hF.nonneg _ _ ⟨x, hnode_x _⟩ (hnode_sub _)
  have hg_le_top : ∀ j, g j ≤ F 0 T := fun j ↦
    (hF_anti (Nat.zero_le _)).trans (hF.mono 0 _ T ⟨x, hnode_x _⟩ (hnode_sub _) subset_rfl)
  have hg_anti : ∀ {j₁ j₂}, j₁ ≤ j₂ → g j₂ ≤ g j₁ := fun hle ↦ hF_anti (hu_mono hle)
  let w : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((v j : ℝ) / 2) * R j
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg (two_rpow_half_pos' _).le (hRpos j).le
  let Cstep : ℝ := Real.sqrt 2 * r / (K * c_star); have hCstep_nn : 0 ≤ Cstep := by positivity
  have hw_stay : ∀ j, u j < v j → w j ≤ Cstep * (g j - g (j + 3)) := fun j hlt ↦ by
    have hvpos : 0 < v j := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hv_sub_ge : u j ≤ v j - 1 := Nat.le_sub_one_of_lt hlt
    have hst := hsc_step (v j - 1)
    rw [Nat.sub_add_cancel hvpos, hsc_v j, hu_range j (v j - 1) hv_sub_ge
      (lt_of_lt_of_le (Nat.sub_lt hvpos zero_lt_one) (Nat.sub_le _ 1))] at hst
    have hdrop := (hst.resolve_left (fun h' ↦ by omega)).2
    have hvle3 : v j ≤ u (j + 3) := (Nat.sub_le _ 1).trans (hu_mono (by omega))
    let z := (node (u (j + 3))).2.2
    have hball3 : (node (u (j + 3))).1 ⊆
        (node (v j)).1 ∩ quasiClosedBallOn d T z (R (j + 1) / r) := fun y hy ↦ by
      refine ⟨hSanti hvle3 hy, hnode_sub _ hy, ?_⟩
      have hb := hnode_ball (u (j + 3)) hy; change d z y ≤ R (sc (u (j + 3))) at hb
      rw [hu_eq (j + 3)] at hb; exact hb.trans (hR3 j)
    have hFg3 := (hF.anti_level_of_le hvle3 ⟨x, hnode_x _⟩ (hnode_sub _)).trans
      (hF.mono _ _ _ ⟨x, hnode_x _⟩ hball3 (inter_subset_left.trans (hnode_sub _)))
    have hdiff : (1 / 2) * c_star * R (j + 1) * (2 : ℝ) ^ (((v j - 1 : ℕ) : ℝ) / 2) ≤
        g j - g (j + 3) := by
      linarith [hdrop z (hSanti hvle3 (hu_succ_center (j + 2))), hF_anti hv_sub_ge]
    have hpowv : (2 : ℝ) ^ ((v j : ℝ) / 2) =
        Real.sqrt 2 * (2 : ℝ) ^ (((v j - 1 : ℕ) : ℝ) / 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hvpos]
      exact two_rpow_half_succ' (v j - 1)
    have hRj : R j = (r / (2 * K)) * R (j + 1) := by
      rw [← hRsucc j]; field_simp [hrpos.ne', hKpos.ne']
    rw [show w j = Cstep * ((1 / 2) * c_star * R (j + 1) * (2 : ℝ) ^ (((v j - 1 : ℕ) : ℝ) / 2))
      by simp only [w, Cstep]; rw [hpowv, hRj]; field_simp [hrpos.ne', hKpos.ne', hcpos.ne']]
    exact mul_le_mul_of_nonneg_left hdiff hCstep_nn
  have hw0 : w 0 ≤ D + Cstep * (g 0 - g 3) := by
    rcases eq_or_lt_of_le (huv 0) with heq | hlt
    · have : w 0 = D := by simp [w, show v 0 = 0 by rw [← heq, hu0], R]
      linarith [mul_nonneg hCstep_nn (sub_nonneg.mpr (hg_anti (by omega : 0 ≤ 3)))]
    · linarith [hw_stay 0 hlt, hDpos.le]
  have hw_succ : ∀ j, w (j + 1) ≤ (1 / Real.sqrt 2) * w j + Cstep * (g (j + 1) - g (j + 4)) := by
    intro j; rcases eq_or_lt_of_le (huv (j + 1)) with heq | hlt
    · have hv_eq : v (j + 1) = v j + 1 := by
        rw [← heq]; exact (Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) (hu_lt j))).symm
      have hRstep : R (j + 1) ≤ R j / 2 := by
        simp only [R, pow_succ, div_eq_mul_inv]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two hq2) (by positivity)) hDpos.le
      have hsq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith [Real.sq_sqrt zero_le_two]
      have h1 : w (j + 1) ≤ (1 / Real.sqrt 2) * w j := by
        simp only [w, hv_eq, two_rpow_half_succ']
        exact (mul_le_mul_of_nonneg_left hRstep (by positivity)).trans_eq (by rw [← hsq]; ring)
      linarith [mul_nonneg hCstep_nn (sub_nonneg.mpr (hg_anti (by omega : j + 1 ≤ j + 4)))]
    · have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (hw_nn j)
      linarith [hw_stay (j + 1) hlt]
  have hS_bound : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), w j) ≤
      (2 + Real.sqrt 2) * D + (3 * (2 + 2 * Real.sqrt 2) * r / (K * c_star)) * F 0 T := fun N ↦ by
    let SN := ∑ j ∈ Finset.range (N + 1), w j
    have hsplit : SN = w 0 + ∑ j ∈ Finset.range N, w (j + 1) := by
      simp only [SN, Finset.sum_range_succ', add_comm]
    have hsum_step : (∑ j ∈ Finset.range N, w (j + 1)) ≤
        (1 / Real.sqrt 2) * (∑ j ∈ Finset.range N, w j) +
        Cstep * ∑ j ∈ Finset.range N, (g (j + 1) - g (j + 4)) :=
      (Finset.sum_le_sum fun j _ ↦ hw_succ j).trans_eq <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hSN_sub : (∑ j ∈ Finset.range N, w j) ≤ SN := by
      simp only [SN, Finset.sum_range_succ]; linarith [hw_nn N]
    have htel : (g 0 - g 3) + ∑ j ∈ Finset.range N, (g (j + 1) - g (j + 4)) ≤ 3 * F 0 T := by
      rw [add_comm, ← Finset.sum_range_succ' (fun j ↦ g j - g (j + 3)) N, sum_range_sub_shift_three]
      linarith [hg_le_top 0, hg_le_top 1, hg_le_top 2,
        hg_nonneg (N + 1), hg_nonneg (N + 2), hg_nonneg (N + 3)]
    have hineq : (1 - 1 / Real.sqrt 2) * SN ≤ D + 3 * Cstep * F 0 T := by
      linarith [mul_le_mul_of_nonneg_left hSN_sub (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
        mul_le_mul_of_nonneg_left htel hCstep_nn]
    have hs := Real.sq_sqrt zero_le_two
    have hid : (2 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) = 1 := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith
    have hc2 : (2 + Real.sqrt 2) * (3 * Cstep) =
        3 * (2 + 2 * Real.sqrt 2) * r / (K * c_star) := by
      simp only [Cstep]; field_simp [hKpos.ne', hcpos.ne']; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 + Real.sqrt 2)
    rw [← mul_assoc, hid, one_mul, mul_add, show (2 + Real.sqrt 2) * (3 * Cstep * F 0 T) =
      ((2 + Real.sqrt 2) * (3 * Cstep)) * F 0 T by ring, hc2] at hmul; exact hmul
  rw [ennrealCellCost_def]
  have htail_bound : (∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((h + 2 : ℕ) : ℝ) / 2)) *
      quasiEDiam d (cellOf A (h + 2) x)) ≤
      ENNReal.ofReal ((4 * K * (2 + Real.sqrt 2) ^ 2) * D +
        (12 * (2 + Real.sqrt 2) * (2 + 2 * Real.sqrt 2)) * (r / c_star) * F 0 T) := by
    refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
    let N := sc M
    have hMN : M ≤ u (N + 1) := by
      by_contra hgt; push Not at hgt; have := hsc_mono hgt.le; rw [hu_eq (N + 1)] at this; omega
    have hterm : ∀ h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((h + 2 : ℕ) : ℝ) / 2)) *
        quasiEDiam d (cellOf A (h + 2) x) ≤
        ENNReal.ofReal (4 * K * (2 : ℝ) ^ ((h : ℝ) / 2) * R (sc h)) := fun h ↦ by
      rw [hcellB h]
      refine (mul_le_mul_right ((quasiEDiam_mono (hnode_ball h)).trans
        (hd.quasiEDiam_closedBall_le _ _)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (two_rpow_half_pos' _).le, two_rpow_half_succ' (h + 1),
        two_rpow_half_succ' h]
      congr 1; have hsq := Real.mul_self_sqrt zero_le_two
      rw [show Real.sqrt 2 * (Real.sqrt 2 * (2 : ℝ) ^ ((h : ℝ) / 2)) =
        2 * (2 : ℝ) ^ ((h : ℝ) / 2) by rw [← mul_assoc, hsq]]; ring
    have hsum_nn : ∀ h : ℕ, 0 ≤ 4 * K * (2 : ℝ) ^ ((h : ℝ) / 2) * R (sc h) := fun h ↦ by
      have := two_rpow_half_pos' h; have := hRpos (sc h); positivity
    refine (Finset.sum_le_sum fun h _ ↦ hterm h).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ hsum_nn h]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hMN) fun h _ _ ↦ hsum_nn h).trans ?_)
    rw [sum_range_block_partition hu0 hu_lt N]
    have hblk : (∑ j ∈ Finset.range (N + 1), ∑ h ∈ Finset.Icc (u j) (v j),
        4 * K * (2 : ℝ) ^ ((h : ℝ) / 2) * R (sc h)) ≤
        4 * K * ((2 + Real.sqrt 2) * ∑ j ∈ Finset.range (N + 1), w j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsc_blk : ∀ h ∈ Finset.Icc (u j) (v j),
          4 * K * (2 : ℝ) ^ ((h : ℝ) / 2) * R (sc h) = (4 * K * R j) * (2 : ℝ) ^ ((h : ℝ) / 2) :=
        fun h hh ↦ by
          simp only [Finset.mem_Icc, v] at hh
          rw [hu_range j h hh.1 (by have := hu_lt j; omega)]; ring
      rw [Finset.sum_congr rfl hsc_blk, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_Icc_two_rpow_half_le (u j) (v j) (huv j))
        (by have := hRpos j; positivity)).trans_eq (by simp only [w]; ring)
    refine (hblk.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS_bound N)
      (by positivity)) (by positivity : 0 ≤ 4 * K))).trans_eq ?_
    field_simp [hKpos.ne', hcpos.ne']; ring
  rw [tsum_eq_zero_add' CompleteLattice.summable, tsum_eq_zero_add' CompleteLattice.summable]
  have h01 : ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2)) * quasiEDiam d (cellOf A 0 x) +
      ENNReal.ofReal ((2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) * quasiEDiam d (cellOf A 1 x) =
      ENNReal.ofReal ((1 + Real.sqrt 2) * D) := by
    rw [hA.cellOf_zero hx, hA.cellOf_eq_of_mem (Finset.mem_singleton_self T) hx,
      (ENNReal.ofReal_toReal hfin).symm, ← quasiDiam_def,
      show (2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) = 1 by simp,
      show (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt 2 by rw [Nat.cast_one, ← Real.sqrt_eq_rpow],
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
      ← ENNReal.ofReal_add hDpos.le (mul_nonneg (Real.sqrt_nonneg 2) hDpos.le)]
    congr 1; ring
  rw [← add_assoc, h01]; refine (add_le_add_right htail_bound _).trans ?_
  have hF0 : 0 ≤ F 0 T := hF.nonneg 0 T hTne subset_rfl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
  have hs2 := Real.sq_sqrt zero_le_two; have hs_le := real_sqrt_two_le_142
  have hrcF : 0 ≤ (r / c_star) * F 0 T := mul_nonneg (div_nonneg hrpos.le hcpos.le) hF0
  have hcoefF : 12 * (2 + Real.sqrt 2) * (2 + 2 * Real.sqrt 2) ≤ 200 := by nlinarith
  have h1 : (1 + Real.sqrt 2) * D ≤ (1 + Real.sqrt 2) * K * D :=
    mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) hDpos.le
  have h2 : (1 + Real.sqrt 2) + 4 * (2 + Real.sqrt 2) ^ 2 ≤ 50 := by nlinarith
  nlinarith [mul_nonneg hKpos.le hDpos.le, mul_le_mul_of_nonneg_right hcoefF hrcF]

/-- **Talagrand's Growth Functional Theorem (two-sided, extended-real, unconditional)**: for any
pseudo-`K`-quasimetric `d`, any set `T`, `4 * K ^ 2 ≤ r`, and `F` satisfying
`SatisfiesTwoSidedGrowthCondition d T r c_star F`. Works without finiteness or `quasiEDiam ≠ ⊤`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_of_twoSidedGrowth (hd : IsPseudoQuasiMetric d K)
    {T : Set X} {r c_star : ℝ} (hrK : 4 * K ^ 2 ≤ r) {F : ℕ → Set X → ℝ}
    (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F) :
    ennrealGamma2 T d ≤
      ENNReal.ofReal (200 * (r / c_star) * F 0 T) + ENNReal.ofReal (50 * K) * quasiEDiam d T := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · by_cases htop : quasiEDiam d T = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith [hd.pos_const])).ne', add_top]
      exact le_top
    · rcases eq_or_lt_of_le (quasiDiam_nonneg d T) with hD0 | hDpos
      · have hed0 : quasiEDiam d T = 0 := by
          rw [← ENNReal.ofReal_toReal htop, ← quasiDiam_def, ← hD0, ENNReal.ofReal_zero]
        refine le_of_eq_of_le (le_antisymm (ennrealGamma2_le_of_forall
          (isAdmissiblePartitionSeq_const T) fun x hx ↦ ?_) bot_le) bot_le
        rw [ennrealCellCost_def]
        have hc : ∀ h, cellOf (fun _ ↦ {T}) h x = T := fun _ ↦
          (isAdmissiblePartitionSeq_const T).cellOf_eq_of_mem (Finset.mem_singleton_self T) hx
        simp [hc, hed0]
      · have hF0 : 0 ≤ F 0 T := hF.nonneg 0 T hTne subset_rfl
        have hrpos : 0 ≤ r / c_star := div_nonneg (by linarith [hF.four_le]) hF.pos_const.le
        refine (ennrealGamma2_le_of_twoSidedGrowth_pos hd hTne hrK hF htop hDpos).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) (by nlinarith [hd.nonneg_const, hDpos.le])]
        congr 1; rw [ENNReal.ofReal_mul (by linarith [hd.nonneg_const]), quasiDiam_def,
          ENNReal.ofReal_toReal htop]

/-- **Talagrand's Growth Functional Theorem (two-sided, real-valued)**, guarded by
`quasiEDiam d T ≠ ⊤` and `0 ≤ F 0 T`. -/
theorem IsPseudoQuasiMetric.gamma2_le_of_twoSidedGrowth (hd : IsPseudoQuasiMetric d K)
    {T : Set X} (hfin : quasiEDiam d T ≠ ⊤) {r c_star : ℝ} (hrK : 4 * K ^ 2 ≤ r)
    {F : ℕ → Set X → ℝ} (hF : SatisfiesTwoSidedGrowthCondition d T r c_star F)
    (hF0 : 0 ≤ F 0 T) :
    gamma2 T d ≤ 200 * (r / c_star) * F 0 T + 50 * K * quasiDiam d T :=
  gamma2_le_of_ennreal_bound hfin
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by linarith [hF.four_le]) hF.pos_const.le))
      hF0) (by linarith [hd.nonneg_const]) (hd.ennrealGamma2_le_of_twoSidedGrowth hrK hF)

/-- **Talagrand's Growth Functional Theorem (one-sided, extended-real, unconditional)**: holds for
**all** `r ≥ 4` on any pseudo-`K`-quasimetric space via `r' = K ^ 2 * r ≥ 4 * K ^ 2`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_of_growth (hd : IsPseudoQuasiMetric d K)
    {T : Set X} {r c_star : ℝ} {F : ℕ → Set X → ℝ}
    (hF : SatisfiesGrowthCondition d T r c_star F) :
    ennrealGamma2 T d ≤ ENNReal.ofReal (200 * (K ^ 2 * r / c_star) * F 0 T) +
      ENNReal.ofReal (50 * K) * quasiEDiam d T :=
  hd.ennrealGamma2_le_of_twoSidedGrowth (by nlinarith [hd.one_le, hF.four_le])
    (hF.toTwoSided_of_le (le_mul_of_one_le_left (by linarith [hF.four_le]) (one_le_pow₀ hd.one_le)))

/-- **Talagrand's Growth Functional Theorem (one-sided, real-valued)**: holds for **all** `r ≥ 4`,
guarded by `quasiEDiam d T ≠ ⊤` and `0 ≤ F 0 T`. -/
theorem IsPseudoQuasiMetric.gamma2_le_of_growth (hd : IsPseudoQuasiMetric d K)
    {T : Set X} (hfin : quasiEDiam d T ≠ ⊤) {r c_star : ℝ} {F : ℕ → Set X → ℝ}
    (hF : SatisfiesGrowthCondition d T r c_star F) (hF0 : 0 ≤ F 0 T) :
    gamma2 T d ≤ 200 * (K ^ 2 * r / c_star) * F 0 T + 50 * K * quasiDiam d T :=
  hd.gamma2_le_of_twoSidedGrowth hfin (by nlinarith [hd.one_le, hF.four_le])
    (hF.toTwoSided_of_le (le_mul_of_one_le_left (by linarith [hF.four_le]) (one_le_pow₀ hd.one_le)))
    hF0

end GrowthTheorem

/-! ### 4. Truncated Growth Functional Corollaries -/

section TruncatedGrowth
variable {X : Type*} {d : X → X → ℝ} {K : ℝ}

private noncomputable def truncatedWeight (k L c_star : ℝ) (j : ℕ) : ℝ :=
  c_star * L * (2 : ℝ) ^ (((j : ℝ) - 1) / 2 - (2 : ℝ) ^ j / k)

private lemma truncatedWeight_nonneg {k L c_star : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c_star) (j : ℕ) :
    0 ≤ truncatedWeight k L c_star j :=
  mul_nonneg (mul_nonneg hc hL) (Real.rpow_pos_of_pos zero_lt_two _).le

private lemma exp_bound_of_horizon_lt {k : ℝ} (hk : 1 ≤ k) {j : ℕ} (hj : growthHorizon k < j) :
    ((j : ℝ) - 1) / 2 - (2 : ℝ) ^ j / k < 0 := by
  have hgt := lt_two_mul_two_pow_of_growthHorizon_lt hj
  rw [sub_lt_zero, div_lt_div_iff₀ zero_lt_two (by linarith)]; linarith

private lemma exp_tail_le {k : ℝ} (hk : 1 ≤ k) {m : ℕ} (hm3 : 3 ≤ m) (hmh : growthHorizon k < m) :
    ∀ n : ℕ, ((m + n : ℕ) - 1 : ℝ) / 2 - (2 : ℝ) ^ (m + n) / k ≤ -(n : ℝ) / 2 := fun n ↦ by
  induction n with
  | zero => simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_div]
            exact (exp_bound_of_horizon_lt hk hmh).le
  | succ t ih =>
    have hgt := lt_two_mul_two_pow_of_growthHorizon_lt (k := k) (h := m + t) (by omega)
    have hge3 : (3 : ℝ) ≤ (m + t : ℕ) := by exact_mod_cast (by omega : 3 ≤ m + t)
    have hdiv : 1 < (2 : ℝ) ^ (m + t) / k := by
      rw [one_lt_div (by linarith : 0 < k)]; push_cast at hge3 hgt; nlinarith
    rw [show (2 : ℝ) ^ (m + (t + 1)) = 2 * (2 : ℝ) ^ (m + t) by rw [← add_assoc, pow_succ'],
      mul_div_assoc]; push_cast at ih ⊢; linarith

private lemma truncatedWeight_tail_le {k L c_star : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L) (hc : 0 ≤ c_star)
    {s : ℕ} (hs3 : 3 ≤ s) (hsh : growthHorizon k < s) (n : ℕ) :
    truncatedWeight k L c_star (s + n) ≤ (c_star * L) * ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ n := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hL)
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    show -(1 : ℝ) / 2 * (n : ℝ) = -(n : ℝ) / 2 by ring]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (exp_tail_le hk hs3 hsh n)

private lemma summable_truncatedWeight {k L c_star : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L)
    (hc : 0 < c_star) (h : ℕ) (hh : growthHorizon k ≤ h) :
    Summable fun n : ℕ ↦ truncatedWeight k L c_star (h + 1 + n) := by
  let shift : ℕ := max (h + 1) 3 - (h + 1); rw [← summable_nat_add_iff shift]
  have hr_lt : (2 : ℝ) ^ (-(1 : ℝ) / 2) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ truncatedWeight_nonneg hL hc.le _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos zero_lt_two _).le hr_lt).mul_left
      (c_star * L))
  rw [show h + 1 + (n + shift) = max (h + 1) 3 + n by omega]
  exact truncatedWeight_tail_le hk hL hc.le (le_max_right _ _) (by omega) n

private lemma tsum_truncatedWeight_le {k L c_star : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L) (hc : 0 < c_star) :
    (∑' n : ℕ, truncatedWeight k L c_star (growthHorizon k + 1 + n)) ≤ 6 * c_star * L := by
  let h₀ := growthHorizon k; let shift : ℕ := max (h₀ + 1) 3 - (h₀ + 1)
  have hsum := summable_truncatedWeight hk hL hc h₀ le_rfl
  rw [← hsum.sum_add_tsum_nat_add shift]
  have hhead : (∑ n ∈ Finset.range shift, truncatedWeight k L c_star (h₀ + 1 + n)) ≤
      2 * (c_star * L) :=
    ((Finset.sum_le_sum fun n _ ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
      one_le_two (exp_bound_of_horizon_lt hk (j := h₀ + 1 + n) (by omega)).le)
      (mul_nonneg hc.le hL)).trans_eq (mul_one _)).trans_eq
      (by simp : (∑ _ ∈ Finset.range shift, (c_star * L)) = (shift : ℝ) * (c_star * L))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : shift ≤ 2)) (mul_nonneg hc.le hL))
  let qg : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hq_nn : 0 ≤ qg := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hq_lt : qg < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have hgeom : (∑' n : ℕ, qg ^ n) = 2 + Real.sqrt 2 := by
    rw [tsum_geometric_of_lt_one hq_nn hq_lt, show qg = 1 / Real.sqrt 2 by
      simp only [qg, neg_div, Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow, one_div]]
    have hsp := Real.sqrt_pos.mpr zero_lt_two; have hs := Real.sq_sqrt zero_le_two
    have hne : 1 - 1 / Real.sqrt 2 ≠ 0 := fun h ↦ by
      have := (div_eq_one_iff_eq hsp.ne').mp (by linarith : 1 / Real.sqrt 2 = 1); nlinarith
    rw [inv_eq_iff_eq_inv]; field_simp [hsp.ne', hne]; nlinarith
  have htail : (∑' n : ℕ, truncatedWeight k L c_star (h₀ + 1 + (n + shift))) ≤
      (2 + Real.sqrt 2) * (c_star * L) :=
    (((summable_nat_add_iff shift).mpr hsum).tsum_le_tsum (fun n ↦ by
      rw [show h₀ + 1 + (n + shift) = max (h₀ + 1) 3 + n by omega]
      exact truncatedWeight_tail_le hk hL hc.le (le_max_right _ _) (by omega) n)
      ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left (c_star * L))).trans_eq
      (by rw [tsum_mul_left, hgeom, mul_comm])
  nlinarith [real_sqrt_two_le_142, mul_nonneg hc.le hL]

/-- **Truncated Growth Functional Theorem (two-sided, extended-real)**: if
`{F 0, ..., F (growthHorizon k)}` satisfies the truncated two-sided growth condition with
`4 * K ^ 2 ≤ r` and polynomial net growth `admissibleCard (h + 1) ≤ (L / a) ^ k`, then
`ennrealGamma2 T d` is bounded by `200 * (r / c_star) * F 0 T + 1200 * r * L + 50 * K * diam`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_of_truncatedTwoSidedGrowth
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {k L r c_star : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hrK : 4 * K ^ 2 ≤ r)
    (hnet : ∀ h : ℕ, ∀ a : ℝ, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
      IsTwoSidedSeparatedSetFamily d T a r H → (admissibleCard (h + 1) : ℝ) ≤ (L / a) ^ k)
    {F : ℕ → Set X → ℝ}
    (hF : SatisfiesTruncatedTwoSidedGrowthCondition d T r c_star (growthHorizon k) F) :
    ennrealGamma2 T d ≤ ENNReal.ofReal (200 * (r / c_star) * F 0 T + 1200 * r * L) +
      ENNReal.ofReal (50 * K) * quasiEDiam d T := by
  let h₀ := growthHorizon k
  let tail : ℕ → ℝ := fun h ↦ ∑' n : ℕ, truncatedWeight k L c_star (h + 1 + n)
  have htail_nn : ∀ h, 0 ≤ tail h := fun _ ↦
    tsum_nonneg fun _ ↦ truncatedWeight_nonneg hL hF.pos_const.le _
  have htail_step : ∀ h, h₀ ≤ h →
      tail h = truncatedWeight k L c_star (h + 1) + tail (h + 1) := fun h hh ↦ by
    have heq := (summable_truncatedWeight hk hL hF.pos_const h hh).tsum_eq_zero_add
    change (∑' n : ℕ, truncatedWeight k L c_star (h + 1 + n)) = _
    rw [heq, add_zero]; congr 1; exact tsum_congr fun n ↦ by congr 1; omega
  let Fext : ℕ → Set X → ℝ := fun h S ↦ if h ≤ h₀ then F h S + tail h₀ else F h₀ S + tail h
  have hFext_eq : ∀ h, h₀ ≤ h → ∀ S, Fext h S = F h₀ S + tail h := fun h hh S ↦ by
    by_cases hle : h ≤ h₀ <;> [simp [Fext, le_antisymm hle hh]; simp [Fext, hle]]
  have hFext : SatisfiesTwoSidedGrowthCondition d T r c_star Fext :=
    ⟨hF.four_le, hF.pos_const,
     fun h S hSne hST ↦ by
      by_cases hle : h ≤ h₀ <;> simp only [Fext, hle, ↓reduceIte]
      · exact add_nonneg (hF.nonneg h hle S hSne hST) (htail_nn h₀)
      · exact add_nonneg (hF.nonneg h₀ le_rfl S hSne hST) (htail_nn h),
     fun h S₁ S₂ hSne hsub hST ↦ by
      by_cases hle : h ≤ h₀ <;> simp only [Fext, hle, ↓reduceIte]
      · exact add_le_add_left (hF.mono h hle S₁ S₂ hSne hsub hST) _
      · exact add_le_add_left (hF.mono h₀ le_rfl S₁ S₂ hSne hsub hST) _,
     fun h S hSne hST ↦ by
      by_cases hlt : h < h₀
      · simp only [Fext, hlt.le, show h + 1 ≤ h₀ from hlt, ↓reduceIte]
        exact add_le_add_left (hF.anti_level h hlt S hSne hST) _
      · have hge : h₀ ≤ h := not_lt.mp hlt
        rw [hFext_eq h hge, hFext_eq (h + 1) (by omega), htail_step h hge]
        linarith [truncatedWeight_nonneg (k := k) hL hF.pos_const.le (h + 1)],
     fun h a ha H hHne hsep ↦ by
      by_cases hlt : h < h₀
      · obtain ⟨i, hi⟩ := hF.growth h hlt a ha H hHne hsep
        exact ⟨i, by simp only [Fext, hlt.le, show h + 1 ≤ h₀ from hlt, ↓reduceIte]; linarith⟩
      · have hge : h₀ ≤ h := not_lt.mp hlt
        let i0 : Fin (admissibleCard (h + 1)) := ⟨0, admissibleCard_pos (h + 1)⟩
        refine ⟨i0, ?_⟩; rw [hFext_eq (h + 1) (by omega), hFext_eq h hge, htail_step h hge]
        have huni_sub : (⋃ j, H j) ⊆ T :=
          let ⟨_, _, _, hball⟩ := hsep
          iUnion_subset fun j ↦ (hball j).trans (quasiClosedBallOn_subset _ _ _ _)
        have hmono := hF.mono h₀ le_rfl (H i0) (⋃ j, H j) (hHne i0) (subset_iUnion H i0) huni_sub
        have hkpos : 0 < k := by linarith
        have hnet_h := hnet h a ha H hsep
        rw [show (admissibleCard (h + 1) : ℝ) = (2 : ℝ) ^ (2 ^ (h + 1)) by
          simp only [admissibleCard_succ, Nat.cast_pow, Nat.cast_ofNat]] at hnet_h
        have hpow := Real.rpow_le_rpow (by positivity) hnet_h (inv_nonneg.mpr hkpos.le)
        rw [← Real.rpow_mul (div_nonneg hL ha.le), mul_inv_cancel₀ hkpos.ne', Real.rpow_one,
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, le_div_iff₀ ha] at hpow
        have hinv : (2 : ℝ) ^ (((2 ^ (h + 1) : ℕ) : ℝ) * k⁻¹) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (h + 1)) / k) = 1 := by
          rw [← Real.rpow_add zero_lt_two, show ((2 ^ (h + 1) : ℕ) : ℝ) * k⁻¹ +
            -((2 : ℝ) ^ (h + 1)) / k = 0 by push_cast; field_simp [hkpos.ne']; ring, Real.rpow_zero]
        have ha_le : a ≤ L * (2 : ℝ) ^ (-((2 : ℝ) ^ (h + 1)) / k) :=
          (show a = ((2 : ℝ) ^ (((2 ^ (h + 1) : ℕ) : ℝ) * k⁻¹) * a) *
              (2 : ℝ) ^ (-((2 : ℝ) ^ (h + 1)) / k) by
            rw [mul_comm _ a, mul_assoc, hinv, mul_one]).trans_le <|
            mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos zero_lt_two _).le
        have hw_ge : c_star * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤ truncatedWeight k L c_star (h + 1) := by
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hF.pos_const.le)
            (two_rpow_half_pos' h).le).trans_eq ?_
          simp only [truncatedWeight, mul_assoc]; congr 2
          rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
        linarith⟩
  refine (hd.ennrealGamma2_le_of_twoSidedGrowth hrK hFext).trans
    (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [show Fext 0 T = F 0 T + tail h₀ by simp [Fext]]
  have hrpos : 0 ≤ r / c_star := div_nonneg (by linarith [hF.four_le]) hF.pos_const.le
  have hcalc : 200 * (r / c_star) * (6 * c_star * L) = 1200 * r * L := by
    field_simp [hF.pos_const.ne']; ring
  linarith [mul_le_mul_of_nonneg_left (tsum_truncatedWeight_le hk hL hF.pos_const)
    (by positivity : 0 ≤ 200 * (r / c_star))]

/-- **Truncated Growth Functional Corollary (two-sided, real-valued)**, guarded by
`quasiEDiam d T ≠ ⊤` and `0 ≤ F 0 T`. -/
theorem IsPseudoQuasiMetric.gamma2_le_of_truncatedTwoSidedGrowth
    (hd : IsPseudoQuasiMetric d K) {T : Set X} (hfin : quasiEDiam d T ≠ ⊤) {k L r c_star : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hrK : 4 * K ^ 2 ≤ r)
    (hnet : ∀ h : ℕ, ∀ a : ℝ, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
      IsTwoSidedSeparatedSetFamily d T a r H → (admissibleCard (h + 1) : ℝ) ≤ (L / a) ^ k)
    {F : ℕ → Set X → ℝ}
    (hF : SatisfiesTruncatedTwoSidedGrowthCondition d T r c_star (growthHorizon k) F)
    (hF0 : 0 ≤ F 0 T) :
    gamma2 T d ≤ 200 * (r / c_star) * F 0 T + 1200 * r * L + 50 * K * quasiDiam d T :=
  gamma2_le_of_ennreal_bound hfin
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (by linarith [hF.four_le]) hF.pos_const.le)) hF0)
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hF.four_le])) hL))
    (by linarith [hd.nonneg_const])
    (hd.ennrealGamma2_le_of_truncatedTwoSidedGrowth hk hL hrK hnet hF)

/-- **Truncated Growth Functional Corollary (one-sided, extended-real)**: holds for **all** `r ≥ 4`
via the reduction `r' = K ^ 2 * r ≥ 4 * K ^ 2`. -/
theorem IsPseudoQuasiMetric.ennrealGamma2_le_of_truncatedGrowth
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {k L r c_star : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L)
    (hnet : ∀ h : ℕ, ∀ a : ℝ, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
      IsSeparatedSetFamily d T a r H → (admissibleCard (h + 1) : ℝ) ≤ (L / a) ^ k)
    {F : ℕ → Set X → ℝ}
    (hF : SatisfiesTruncatedGrowthCondition d T r c_star (growthHorizon k) F) :
    ennrealGamma2 T d ≤ ENNReal.ofReal (200 * (K ^ 2 * r / c_star) * F 0 T + 1200 * (K ^ 2 * r) * L)
      + ENNReal.ofReal (50 * K) * quasiEDiam d T := by
  have hrr : r ≤ K ^ 2 * r :=
    le_mul_of_one_le_left (by linarith [hF.four_le]) (one_le_pow₀ hd.one_le)
  exact hd.ennrealGamma2_le_of_truncatedTwoSidedGrowth hk hL (by nlinarith [hd.one_le, hF.four_le])
    (fun h a ha H hs ↦ hnet h a ha H (hs.toOneSided_of_le (by linarith [hF.four_le]) hrr ha.le))
    (hF.toTwoSided_of_le hrr)

/-- **Truncated Growth Functional Corollary (one-sided, real-valued)**: holds for **all** `r ≥ 4`,
guarded by `quasiEDiam d T ≠ ⊤` and `0 ≤ F 0 T`. -/
theorem IsPseudoQuasiMetric.gamma2_le_of_truncatedGrowth
    (hd : IsPseudoQuasiMetric d K) {T : Set X} (hfin : quasiEDiam d T ≠ ⊤) {k L r c_star : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L)
    (hnet : ∀ h : ℕ, ∀ a : ℝ, 0 < a → ∀ H : Fin (admissibleCard (h + 1)) → Set X,
      IsSeparatedSetFamily d T a r H → (admissibleCard (h + 1) : ℝ) ≤ (L / a) ^ k)
    {F : ℕ → Set X → ℝ}
    (hF : SatisfiesTruncatedGrowthCondition d T r c_star (growthHorizon k) F) (hF0 : 0 ≤ F 0 T) :
    gamma2 T d ≤ 200 * (K ^ 2 * r / c_star) * F 0 T + 1200 * (K ^ 2 * r) * L +
      50 * K * quasiDiam d T := by
  have hrr : r ≤ K ^ 2 * r :=
    le_mul_of_one_le_left (by linarith [hF.four_le]) (one_le_pow₀ hd.one_le)
  exact hd.gamma2_le_of_truncatedTwoSidedGrowth hfin hk hL (by nlinarith [hd.one_le, hF.four_le])
    (fun h a ha H hs ↦ hnet h a ha H (hs.toOneSided_of_le (by linarith [hF.four_le]) hrr ha.le))
    (hF.toTwoSided_of_le hrr) hF0

end TruncatedGrowth

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuous witness of a genuine two-sided `(1, 4)`-separated family of size
`admissibleCard 1 = 4` on `Fin 4` with the discrete `0`/`1` metric. -/
theorem isTwoSidedSeparatedSetFamily_fin4_singletons :
    IsTwoSidedSeparatedSetFamily (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 4)) 1 4 (fun i : Fin (admissibleCard 1) ↦ {(⟨i.val, i.isLt⟩ : Fin 4)}) :=
  ⟨fun i ↦ ⟨i.val, i.isLt⟩, fun _ ↦ mem_univ _,
    fun i j hij ↦ by
      simp [show (⟨i.val, i.isLt⟩ : Fin 4) ≠ ⟨j.val, j.isLt⟩ from fun h ↦
        hij (Fin.ext (congrArg Fin.val h))],
    fun i _ hy ↦ by rw [mem_singleton_iff.mp hy]; simp [mem_quasiClosedBallOn]⟩

/-- Non-vacuous witness that `F h S := (S.ncard : ℝ)` satisfies `SatisfiesGrowthCondition` on
`Fin 4` with the discrete `0`/`1` metric (`r = 4`, `c_star = 1`), where `h = 0` is exercised by
`isTwoSidedSeparatedSetFamily_fin4_singletons`. -/
theorem satisfiesGrowthCondition_fin4_ncard :
    SatisfiesGrowthCondition (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 4)) 4 1 (fun _ S ↦ (S.ncard : ℝ)) := by
  refine ⟨le_rfl, zero_lt_one, fun _ _ _ _ ↦ Nat.cast_nonneg _,
    fun _ S₁ S₂ _ hsub _ ↦ Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite S₂)),
    fun _ _ _ _ ↦ le_rfl, fun h a ha H hHne ⟨x, _, hsep, hball⟩ ↦ ?_⟩
  have hxinj : Function.Injective x := fun i j heq ↦ by
    by_contra hne; have := hsep i j hne; rw [heq] at this; simp at this; linarith
  have hcard_le : admissibleCard (h + 1) ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x hxinj
  have hh0 : h = 0 := by
    by_contra hnz
    have h16 : 16 ≤ admissibleCard (h + 1) :=
      (by decide : 16 ≤ admissibleCard 2).trans (admissibleCard_mono (by omega))
    omega
  subst hh0
  have ha1 : a ≤ 1 := by
    have h01 := hsep ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    dsimp only at h01; rwa [ite_eq_right_iff.mpr fun hc ↦ (hxinj.ne (by decide) hc).elim] at h01
  have hH_sub_single : ∀ i, H i = {x i} := fun i ↦ by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hle : (if x i = y then (0 : ℝ) else 1) ≤ a / 4 := (hball i hy).2
      by_contra hne; simp [show x i ≠ y from fun h ↦ hne (mem_singleton_iff.mpr h.symm)] at hle
      linarith
    · rw [mem_singleton_iff.mp hy]; obtain ⟨z, hz⟩ := hHne i
      have hle : (if x i = z then (0 : ℝ) else 1) ≤ a / 4 := (hball i hz).2
      by_cases heq : x i = z <;> [rwa [heq]; (simp [heq] at hle; linarith)]
  have huni_eq : (⋃ j, H j) = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
    obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hxinj y
    exact mem_iUnion.mpr ⟨i, by rw [hH_sub_single i]; exact mem_singleton _⟩
  refine ⟨⟨0, by decide⟩, ?_⟩
  rw [hH_sub_single _, huni_eq, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]; norm_num; linarith

/-- Sharpness witness for `2 * K < r` in `pairwiseDisjoint_of_isSeparatedSetFamily`: on `ℝ` with
`d x y = (x - y) ^ 2` (`K = 2`), at `r = 4 = 2 * K` and `a = 1`, closed balls of radius `1 / 4`
around `0` and `1` intersect at `1 / 2`. -/
theorem not_disjoint_closedBall_sq_sub_at_two_mul_K :
    ¬ Disjoint (quasiClosedBallOn (fun x y : ℝ ↦ (x - y) ^ 2) Set.univ 0 (1 / 4))
      (quasiClosedBallOn (fun x y : ℝ ↦ (x - y) ^ 2) Set.univ 1 (1 / 4)) := fun hdisj ↦
  Set.disjoint_left.mp hdisj ⟨mem_univ (1 / 2 : ℝ), by norm_num⟩ ⟨mem_univ (1 / 2 : ℝ), by norm_num⟩

/-- Concrete evaluation: `growthHorizon 1 = 0`. -/
theorem growthHorizon_one : growthHorizon 1 = 0 := by
  refine Nat.le_zero.mp (le_of_not_gt fun hpos ↦ ?_)
  have hmem : growthHorizon 1 ∈ {h : ℕ | (2 : ℝ) * (2 : ℝ) ^ h ≤ (1 : ℝ) * ((h : ℝ) - 1)} := by
    by_cases hempty : ({h : ℕ | (2 : ℝ) * (2 : ℝ) ^ h ≤ (1 : ℝ) * ((h : ℝ) - 1)}).Nonempty
    · exact Nat.sSup_mem hempty (bddAbove_growthHorizon_set 1)
    · rw [growthHorizon_def, Set.not_nonempty_iff_eq_empty.mp hempty, sSup_empty] at hpos
      exact (lt_irrefl 0 hpos).elim
  simp only [mem_ofPred_eq, one_mul] at hmem
  linarith [show (growthHorizon 1 : ℝ) < (2 : ℝ) ^ growthHorizon 1 by
    exact_mod_cast Nat.lt_two_pow_self (n := growthHorizon 1)]

/-- Concrete lower bound: `2 ≤ growthHorizon 8` (`2 * 2^2 = 8 = 8 * (2 - 1)`). -/
theorem two_le_growthHorizon_eight : 2 ≤ growthHorizon 8 :=
  le_growthHorizon_of_two_mul_two_pow_le (by norm_num)

/-- Negative non-tautology witness: two singleton sets at distance `0` on `Fin 2` fail both
`IsSeparatedSetFamily` and `IsTwoSidedSeparatedSetFamily` at scale `a = 1`. -/
theorem not_isSeparatedSetFamily_fin2_const :
    ¬ IsSeparatedSetFamily (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 2)) 1 4 (fun _ : Fin 2 ↦ {(0 : Fin 2)}) ∧
    ¬ IsTwoSidedSeparatedSetFamily (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 2)) 1 4 (fun _ : Fin 2 ↦ {(0 : Fin 2)}) := by
  have h1 : ¬ IsSeparatedSetFamily (fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 2)) 1 4 (fun _ : Fin 2 ↦ {(0 : Fin 2)}) := by
    rintro ⟨x, _, hsep, hball⟩
    have hx0 : x 0 = 0 := by
      have hle : (if x 0 = (0 : Fin 2) then (0 : ℝ) else 1) ≤ 1 / 4 := (hball 0 rfl).2
      by_contra hne; simp [hne] at hle; linarith
    have hx1 : x 1 = 0 := by
      have hle : (if x 1 = (0 : Fin 2) then (0 : ℝ) else 1) ≤ 1 / 4 := (hball 1 rfl).2
      by_contra hne; simp [hne] at hle; linarith
    have h01 := hsep 0 1 (by decide)
    rw [hx0, hx1] at h01; norm_num at h01
  exact ⟨h1, fun h2 ↦ h1 h2.toOneSided⟩

/-- Negative non-tautology witness: the identically zero functional `F _ _ = 0` on discrete `Fin 4`
fails both `SatisfiesGrowthCondition` and `SatisfiesTwoSidedGrowthCondition` at `r = 4, c_star = 1`
because `isTwoSidedSeparatedSetFamily_fin4_singletons` forces `0 ≥ 1 * 2 ^ 0 = 1`. -/
theorem not_satisfiesGrowthCondition_fin4_zero :
    ¬ SatisfiesGrowthCondition (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 4)) 4 1 (fun _ _ ↦ 0) ∧
    ¬ SatisfiesTwoSidedGrowthCondition (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 4)) 4 1 (fun _ _ ↦ 0) := by
  have h2 : ¬ SatisfiesTwoSidedGrowthCondition (fun i j : Fin 4 ↦ if i = j then (0 : ℝ) else 1)
      (Set.univ : Set (Fin 4)) 4 1 (fun _ _ ↦ 0) := by
    intro hF
    obtain ⟨i, hi⟩ := hF.growth 0 1 zero_lt_one
      (fun i : Fin (admissibleCard 1) ↦ {(⟨i.val, i.isLt⟩ : Fin 4)})
      (fun _ ↦ Set.singleton_nonempty _) isTwoSidedSeparatedSetFamily_fin4_singletons
    norm_num at hi
  exact ⟨fun h1 ↦ h2 h1.toTwoSided, h2⟩

end Witnesses
end ProbabilityTheory
