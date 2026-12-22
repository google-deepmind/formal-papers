module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.OperatorNormTail
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Commuting Row Conditional Expectations and Fluctuation Projections

This module provides polynomial growth closure (`BggPolyGrowth`) and commuting row conditional
expectations `condExpRows ν T` and fluctuation projections
`fluctProjSet ν A = ∑_{B ⊆ A} (-1)^|B| condExpRows ν B` on the upper-triangular product measure
`Measure.pi ν`, including Fubini composition, partition-of-unity expansion, independence
annihilation, and `L^q` contraction.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex

namespace ProbabilityTheory

@[expose] public section

/-! ### 3. Polynomial growth, commuting row expectations `𝔼_T`, and projections `ℙ_A` -/

section RowProjections

/-- Continuity plus polynomial growth in the upper-triangular matrix entries. -/
def BggPolyGrowth {N : ℕ} (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ) : Prop :=
  Continuous f ∧
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ x, ‖f x‖ ≤ C * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d)

/-- Definitional expansion of `ProbabilityTheory.BggPolyGrowth`. -/
theorem bggPolyGrowth_def {N : ℕ} (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ) :
    BggPolyGrowth f ↔ Continuous f ∧
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
        ∀ x, ‖f x‖ ≤ C * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := Iff.rfl

private lemma abs_pow_le_one_add_pow {a : ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    |a| ^ d₁ ≤ 1 + |a| ^ d₂ := by
  rcases le_total |a| 1 with h | h
  · linarith [pow_le_one₀ (abs_nonneg a) h (n := d₁), pow_nonneg (abs_nonneg a) d₂]
  · linarith [pow_le_pow_right₀ h hd]

/-- Every bounded continuous function satisfies `BggPolyGrowth`. -/
theorem hasPolyGrowth_of_continuous_bdd {N : ℕ}
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hcont : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, ‖f x‖ ≤ C) :
    BggPolyGrowth f := by
  refine ⟨hcont, C, 0, hC, fun x ↦ ?_⟩
  have hsum : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ 0 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith [hbdd x]

/-- Constant functions satisfy `BggPolyGrowth`. -/
theorem bggPolyGrowth_const {N : ℕ} (c : ℂ) :
    BggPolyGrowth (fun _ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ c) :=
  hasPolyGrowth_of_continuous_bdd continuous_const (norm_nonneg c) fun _ ↦ le_rfl

/-- `BggPolyGrowth` is closed under addition. -/
theorem BggPolyGrowth.add {N : ℕ}
    {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g) :
    BggPolyGrowth (fun x ↦ f x + g x) := by
  obtain ⟨hf_c, C₁, d₁, hC₁, hf_b⟩ := hf
  obtain ⟨hg_c, C₂, d₂, hC₂, hg_b⟩ := hg
  set d := max d₁ d₂
  set M : ℝ := (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + 1
  refine ⟨hf_c.add hg_c, (C₁ + C₂) * M, d, by positivity, fun x ↦ ?_⟩
  have h1 : 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₁ ≤
      M * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := by
    have hsum : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₁ ≤
        (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) +
          ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d := by
      calc ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₁
          ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (1 + |x e| ^ d) :=
            Finset.sum_le_sum fun e _ ↦ abs_pow_le_one_add_pow (le_max_left _ _)
        _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) +
              ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_nn : (0 : ℝ) ≤ Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
      Nat.cast_nonneg _
    have hM1 : 1 ≤ M := by dsimp only [M]; linarith
    have hs_nn : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
    dsimp only [M] at hM1 ⊢
    nlinarith
  have h2 : 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₂ ≤
      M * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := by
    have hsum : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₂ ≤
        (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) +
          ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d := by
      calc ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₂
          ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (1 + |x e| ^ d) :=
            Finset.sum_le_sum fun e _ ↦ abs_pow_le_one_add_pow (le_max_right _ _)
        _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) +
              ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs_nn : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
    dsimp only [M]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2})]
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ∑ e, |x e| ^ d₁) + C₂ * (1 + ∑ e, |x e| ^ d₂) :=
        add_le_add (hf_b x) (hg_b x)
    _ ≤ C₁ * (M * (1 + ∑ e, |x e| ^ d)) + C₂ * (M * (1 + ∑ e, |x e| ^ d)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = (C₁ + C₂) * M * (1 + ∑ e, |x e| ^ d) := by ring

/-- `BggPolyGrowth` is closed under negation. -/
theorem BggPolyGrowth.neg {N : ℕ}
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f) :
    BggPolyGrowth (fun x ↦ -f x) := by
  obtain ⟨hc, C, d, hC, hb⟩ := hf
  exact ⟨hc.neg, C, d, hC, fun x ↦ by rw [norm_neg]; exact hb x⟩

/-- `BggPolyGrowth` is closed under subtraction. -/
theorem BggPolyGrowth.sub {N : ℕ}
    {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g) :
    BggPolyGrowth (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `BggPolyGrowth` is closed under complex conjugation. -/
theorem BggPolyGrowth.star {N : ℕ}
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f) :
    BggPolyGrowth (fun x ↦ star (f x)) := by
  obtain ⟨hc, C, d, hC, hb⟩ := hf
  exact ⟨Complex.continuous_conj.comp hc, C, d, hC, fun x ↦ by rw [norm_star]; exact hb x⟩

/-- `BggPolyGrowth` is closed under scalar multiplication. -/
theorem BggPolyGrowth.const_mul {N : ℕ} (c : ℂ)
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f) :
    BggPolyGrowth (fun x ↦ c * f x) := by
  obtain ⟨hc, C, d, hC, hb⟩ := hf
  exact ⟨continuous_const.mul hc, ‖c‖ * C, d, by positivity, fun x ↦ by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg c)⟩

/-- `BggPolyGrowth` is closed under pointwise multiplication. -/
theorem BggPolyGrowth.mul {N : ℕ}
    {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g) :
    BggPolyGrowth (fun x ↦ f x * g x) := by
  obtain ⟨hf_c, C₁, d₁, hC₁, hf_b⟩ := hf
  obtain ⟨hg_c, C₂, d₂, hC₂, hg_b⟩ := hg
  set d := d₁ + d₂
  set Kcard : ℝ := (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + 1
  refine ⟨hf_c.mul hg_c, 4 * C₁ * C₂ * Kcard ^ 2, d, by positivity, fun x ↦ ?_⟩
  have hprod_le : (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₁) *
      (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₂) ≤
      4 * Kcard ^ 2 * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := by
    let M : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d
    have hM_ge : 1 ≤ M := by
      dsimp only [M]; linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦
        pow_nonneg (abs_nonneg (x e)) d]
    have hterm (a b : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        |x a| ^ d₁ * |x b| ^ d₂ ≤ 1 + |x a| ^ d + |x b| ^ d := by
      rcases le_total |x a| |x b| with hab | hba
      · calc |x a| ^ d₁ * |x b| ^ d₂
            ≤ |x b| ^ d₁ * |x b| ^ d₂ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab d₁) (by positivity)
          _ = |x b| ^ d := (pow_add _ _ _).symm
          _ ≤ 1 + |x a| ^ d + |x b| ^ d := by linarith [pow_nonneg (abs_nonneg (x a)) d]
      · calc |x a| ^ d₁ * |x b| ^ d₂
            ≤ |x a| ^ d₁ * |x a| ^ d₂ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hba d₂) (by positivity)
          _ = |x a| ^ d := (pow_add _ _ _).symm
          _ ≤ 1 + |x a| ^ d + |x b| ^ d := by linarith [pow_nonneg (abs_nonneg (x b)) d]
    have hsum1 : ∑ e, |x e| ^ d₁ ≤ Kcard * M := by
      have h1 : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₁ ≤
          (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + ∑ e, |x e| ^ d := by
        calc ∑ e, |x e| ^ d₁ ≤ ∑ e, (1 + |x e| ^ d) :=
              Finset.sum_le_sum fun e _ ↦ abs_pow_le_one_add_pow (Nat.le_add_right d₁ d₂)
          _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + ∑ e, |x e| ^ d := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      dsimp only [Kcard, M] at hM_ge ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2}),
        Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ pow_nonneg (abs_nonneg (x e)) d]
    have hsum2 : ∑ e, |x e| ^ d₂ ≤ Kcard * M := by
      have h1 : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d₂ ≤
          (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + ∑ e, |x e| ^ d := by
        calc ∑ e, |x e| ^ d₂ ≤ ∑ e, (1 + |x e| ^ d) :=
              Finset.sum_le_sum fun e _ ↦ abs_pow_le_one_add_pow (Nat.le_add_left d₂ d₁)
          _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) + ∑ e, |x e| ^ d := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      dsimp only [Kcard, M] at hM_ge ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2}),
        Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ pow_nonneg (abs_nonneg (x e)) d]
    have hKge1 : 1 ≤ Kcard := by
      dsimp only [Kcard]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2})]
    have hdbl : (∑ a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x a| ^ d₁) *
        (∑ b : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x b| ^ d₂) ≤
        (Kcard - 1) ^ 2 * M + 2 * (Kcard - 1) * M := by
      rw [Finset.sum_mul_sum]
      calc ∑ a, ∑ b, |x a| ^ d₁ * |x b| ^ d₂
          ≤ ∑ a, ∑ b, (1 + |x a| ^ d + |x b| ^ d) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
        _ = (Kcard - 1) ^ 2 + 2 * (Kcard - 1) * ∑ e, |x e| ^ d := by
            have hcard_eq :
                (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) = Kcard - 1 := by
              dsimp only [Kcard]; ring
            have hinner (a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
                ∑ b : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (1 + |x a| ^ d + |x b| ^ d) =
                  (Kcard - 1) * (1 + |x a| ^ d) + ∑ b, |x b| ^ d := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                hcard_eq]
            simp_rw [hinner]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq, mul_one,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq]
            ring
        _ ≤ (Kcard - 1) ^ 2 * M + 2 * (Kcard - 1) * M := by
            have hK1 : 0 ≤ Kcard - 1 := by linarith
            have h1 : (Kcard - 1) ^ 2 ≤ (Kcard - 1) ^ 2 * M :=
              le_mul_of_one_le_right (sq_nonneg _) hM_ge
            have h2 : ∑ e, |x e| ^ d ≤ M := by dsimp only [M]; linarith
            nlinarith
    have hcoeff : 1 + Kcard + Kcard + (Kcard - 1) ^ 2 + 2 * (Kcard - 1) ≤ 4 * Kcard ^ 2 := by
      nlinarith
    have h1_le : 1 + ∑ e, |x e| ^ d₁ + ∑ e, |x e| ^ d₂ +
        (∑ a, |x a| ^ d₁) * (∑ b, |x b| ^ d₂) ≤ 4 * Kcard ^ 2 * M := by
      have hM_nn : 0 ≤ M := by linarith
      nlinarith
    have hexp : (1 + ∑ e, |x e| ^ d₁) * (1 + ∑ e, |x e| ^ d₂) =
        1 + ∑ e, |x e| ^ d₁ + ∑ e, |x e| ^ d₂ + (∑ a, |x a| ^ d₁) * (∑ b, |x b| ^ d₂) := by ring
    simpa only [hexp, M] using h1_le
  calc ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ (C₁ * (1 + ∑ e, |x e| ^ d₁)) * (C₂ * (1 + ∑ e, |x e| ^ d₂)) :=
        mul_le_mul (hf_b x) (hg_b x) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + ∑ e, |x e| ^ d₁) * (1 + ∑ e, |x e| ^ d₂)) := by ring
    _ ≤ C₁ * C₂ * (4 * Kcard ^ 2 * (1 + ∑ e, |x e| ^ d)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 4 * C₁ * C₂ * Kcard ^ 2 * (1 + ∑ e, |x e| ^ d) := by ring

/-- `BggPolyGrowth` is closed under finite sums. -/
theorem hasPolyGrowth_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hf : ∀ i ∈ s, BggPolyGrowth (f i)) :
    BggPolyGrowth (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bggPolyGrowth_const (N := N) 0
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `BggPolyGrowth` is closed under finite products. -/
theorem hasPolyGrowth_prod {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hf : ∀ i ∈ s, BggPolyGrowth (f i)) :
    BggPolyGrowth (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bggPolyGrowth_const (N := N) 1
  | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `BggPolyGrowth` implies integrability under any sub-Gaussian product measure `Measure.pi ν`. -/
theorem BggPolyGrowth.integrable_pi {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f) :
    Integrable f (Measure.pi ν) := by
  obtain ⟨hcont, C, d, hC, hbdd⟩ := hf
  have hint_e (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      Integrable (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ |x e| ^ d) (Measure.pi ν) :=
    integrable_abs_pow_of_hasSubgaussianMGF (hasSubgaussianMGF_eval_pi ν e (hν e)) d
  have hint_dom : Integrable
      (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        C * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d)) (Measure.pi ν) :=
    ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun e _ ↦ hint_e e)).const_mul C
  exact hint_dom.mono' hcont.aestronglyMeasurable (.of_forall hbdd)

/-- `BggPolyGrowth` implies integrability of `‖f‖ ^ q` for every `q : ℕ`. -/
theorem BggPolyGrowth.integrable_norm_pow_pi {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f) (q : ℕ) :
    Integrable (fun x ↦ ‖f x‖ ^ q) (Measure.pi ν) := by
  have hfq : BggPolyGrowth (fun x ↦ f x ^ q) := by
    have hprod := hasPolyGrowth_prod (Finset.range q) (fun _ ↦ f) (fun _ _ ↦ hf)
    simpa [Finset.prod_const] using hprod
  simpa only [norm_pow] using (hfq.integrable_pi ν hν).norm

/-- Upper-triangular coordinate pairs touching a set of rows/columns `T : Finset (Fin N)`. -/
def rowTouchSet {N : ℕ} (T : Finset (Fin N)) :
    Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2} :=
  Finset.univ.filter fun e ↦ e.val.1 ∈ T ∨ e.val.2 ∈ T

/-- Definitional expansion of `ProbabilityTheory.rowTouchSet`. -/
theorem rowTouchSet_def {N : ℕ} (T : Finset (Fin N)) :
    rowTouchSet T = Finset.univ.filter fun e ↦ e.val.1 ∈ T ∨ e.val.2 ∈ T := rfl

/-- Membership criterion for `rowTouchSet`. -/
@[simp] theorem mem_rowTouchSet {N : ℕ} (T : Finset (Fin N))
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
    e ∈ rowTouchSet T ↔ e.val.1 ∈ T ∨ e.val.2 ∈ T := by
  simp [rowTouchSet_def]

/-- `rowTouchSet ∅ = ∅`. -/
@[simp] theorem rowTouchSet_empty (N : ℕ) :
    rowTouchSet (∅ : Finset (Fin N)) = ∅ := by
  ext e; simp

/-- `rowTouchSet (S ∪ T) = rowTouchSet S ∪ rowTouchSet T`. -/
theorem rowTouchSet_union {N : ℕ} (S T : Finset (Fin N)) :
    rowTouchSet (S ∪ T) = rowTouchSet S ∪ rowTouchSet T := by
  ext e; simp [or_left_comm, or_assoc]

/-- Row conditional expectation `𝔼_T f`: integrates out all upper-triangular entries touching `T`
against the product marginal of `ν`. -/
noncomputable def condExpRows {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N))
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) : ℂ :=
  ∫ y : {e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // e ∈ rowTouchSet T} → ℝ,
    f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)
    ∂(Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val)

/-- Definitional expansion of `ProbabilityTheory.condExpRows`. -/
theorem condExpRows_def {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N))
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T f x =
      ∫ y : {e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} // e ∈ rowTouchSet T} → ℝ,
        f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)
        ∂(Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val) := rfl

/-- Slice integrability of a `BggPolyGrowth` function over `rowTouchSet T`. -/
theorem BggPolyGrowth.integrable_slice {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N))
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    Integrable
      (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
        f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e))
      (Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val) := by
  obtain ⟨hcont, C, d, hC, hbdd⟩ := hf
  have hcont_y : Continuous
      (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
        f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)) := by
    refine hcont.comp (continuous_pi fun e ↦ ?_)
    by_cases h : e ∈ rowTouchSet T
    · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨e, h⟩ : {u // u ∈ rowTouchSet T})
    · simp only [h, ↓reduceDIte]; exact continuous_const
  let μT := Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val
  have hint_e (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      Integrable (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
        |(if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)| ^ d) μT := by
    by_cases h : e ∈ rowTouchSet T
    · simp only [h, ↓reduceDIte]
      exact integrable_abs_pow_of_hasSubgaussianMGF
        (hasSubgaussianMGF_eval_pi (fun u : {e // e ∈ rowTouchSet T} ↦ ν u.val) ⟨e, h⟩ (hν e)) d
    · simp only [h, ↓reduceDIte]; exact integrable_const _
  have hint_dom : Integrable
      (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
        C * (1 + ∑ e, |(if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)| ^ d)) μT :=
    ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum Finset.univ fun e _ ↦ hint_e e)).const_mul C
  exact hint_dom.mono' hcont_y.aestronglyMeasurable (.of_forall fun y ↦ hbdd _)

/-- `condExpRows ν ∅ f = f`. -/
@[simp] theorem condExpRows_empty {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν ∅ f x = f x := by
  rw [condExpRows_def]
  have hconst : (fun y : {e // e ∈ rowTouchSet (∅ : Finset (Fin N))} → ℝ ↦
      f (fun e ↦ if h : e ∈ rowTouchSet (∅ : Finset (Fin N)) then y ⟨e, h⟩ else x e)) =
      fun _ ↦ f x := by
    ext y; congr 1; ext e; simp
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- `condExpRows ν T` leaves functions independent of `rowTouchSet T` unchanged. -/
theorem condExpRows_eq_self_of_indep {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (T : Finset (Fin N)) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hind : ∀ x₁ x₂, (∀ e, e ∉ rowTouchSet T → x₁ e = x₂ e) → f x₁ = f x₂)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T f x = f x := by
  rw [condExpRows_def]
  have hconst : (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
      f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)) = fun _ ↦ f x := by
    ext y; exact hind _ x fun e he ↦ by simp [he]
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- `condExpRows ν T f` depends only on coordinates outside `rowTouchSet T`. -/
theorem condExpRows_indep {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N)) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    {x₁ x₂ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ}
    (h : ∀ e, e ∉ rowTouchSet T → x₁ e = x₂ e) :
    condExpRows ν T f x₁ = condExpRows ν T f x₂ := by
  rw [condExpRows_def, condExpRows_def]
  congr 1; ext y; congr 1; ext e
  by_cases he : e ∈ rowTouchSet T
  · simp [he]
  · simp [he, h e he]

/-- Pull-out property: a factor independent of `rowTouchSet T` pulls outside `condExpRows ν T`. -/
theorem condExpRows_mul_of_indep {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N)) (g f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hg : ∀ x₁ x₂, (∀ e, e ∉ rowTouchSet T → x₁ e = x₂ e) → g x₁ = g x₂)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ g w * f w) x = g x * condExpRows ν T f x := by
  rw [condExpRows_def, condExpRows_def, ← integral_const_mul]
  congr 1; ext y
  have hgx : g (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e) = g x :=
    hg _ x fun e he ↦ by simp [he]
  rw [hgx]

/-- `condExpRows ν T` commutes with complex conjugation. -/
theorem condExpRows_conj {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N)) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ star (f w)) x = star (condExpRows ν T f x) := by
  rw [condExpRows_def, condExpRows_def, Complex.star_def, ← integral_conj]

/-- `condExpRows ν T` preserves addition on `BggPolyGrowth` functions. -/
theorem condExpRows_add {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ f w + g w) x = condExpRows ν T f x + condExpRows ν T g x :=
  integral_add (hf.integrable_slice ν hν T x) (hg.integrable_slice ν hν T x)

/-- `condExpRows ν T` preserves subtraction on `BggPolyGrowth` functions. -/
theorem condExpRows_sub {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ f w - g w) x = condExpRows ν T f x - condExpRows ν T g x :=
  integral_sub (hf.integrable_slice ν hν T x) (hg.integrable_slice ν hν T x)

/-- `condExpRows ν T` preserves scalar multiplication. -/
theorem condExpRows_const_mul {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (T : Finset (Fin N)) (c : ℂ) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ c * f w) x = c * condExpRows ν T f x :=
  integral_const_mul c _

/-- `condExpRows ν T` preserves finite sums of `BggPolyGrowth` functions. -/
theorem condExpRows_sum {N : ℕ} {ι : Type*}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) (s : Finset ι)
    (f : ι → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hf : ∀ i ∈ s, BggPolyGrowth (f i))
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν T (fun w ↦ ∑ i ∈ s, f i w) x = ∑ i ∈ s, condExpRows ν T (f i) x :=
  integral_finsetSum s fun i hi ↦ (hf i hi).integrable_slice ν hν T x

/-- `condExpRows ν T` preserves `BggPolyGrowth`. -/
theorem BggPolyGrowth.condExpRows {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) :
    BggPolyGrowth (ProbabilityTheory.condExpRows ν T f) := by
  obtain ⟨hcont, C, d, hC, hbdd⟩ := hf
  let μT := Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val
  have hint_y (e : {e // e ∈ rowTouchSet T}) :
      Integrable (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦ |y e| ^ d) μT :=
    integrable_abs_pow_of_hasSubgaussianMGF
      (hasSubgaussianMGF_eval_pi (fun u : {e // e ∈ rowTouchSet T} ↦ ν u.val) e (hν e.val)) d
  have hcont_ce : Continuous (ProbabilityTheory.condExpRows ν T f) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R : ℝ := 1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (|x₀ e| + 1) ^ d
    let bound : ({e // e ∈ rowTouchSet T} → ℝ) → ℝ := fun y ↦
      C * (R + ∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d)
    have hbound_int : Integrable bound μT :=
      ((integrable_const R).add (integrable_finsetSum Finset.univ fun e _ ↦ hint_y e)).const_mul C
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      refine (hcont.comp (continuous_pi fun e ↦ ?_)).aestronglyMeasurable
      by_cases h : e ∈ rowTouchSet T
      · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨e, h⟩ : {u // u ∈ rowTouchSet T})
      · simp only [h, ↓reduceDIte]; exact continuous_const
    · have hnhds : ∀ᶠ x in nhds x₀, ∀ e, |x e - x₀ e| ≤ 1 := by
        rw [Filter.eventually_all]
        intro e
        have h1 : ContinuousAt (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ |x e - x₀ e|)
            x₀ := (((continuous_apply e).sub continuous_const).abs).continuousAt
        have h2 : |x₀ e - x₀ e| < 1 := by simp
        exact (h1.eventually (gt_mem_nhds h2)).mono fun x hx ↦ hx.le
      refine hnhds.mono fun x hx ↦ .of_forall fun y ↦ ?_
      refine (hbdd _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hsum_le : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
          |(if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)| ^ d ≤
          (∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (|x₀ e| + 1) ^ d) +
            ∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d := by
        have hsplit : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            |(if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)| ^ d =
            (∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d) +
            (∑ e ∈ (rowTouchSet T)ᶜ, |x e| ^ d) := by
          rw [← Finset.sum_add_sum_compl (rowTouchSet T)]
          congr 1
          · rw [← Finset.sum_coe_sort (rowTouchSet T)]
            refine Finset.sum_congr rfl fun e _ ↦ by simp [e.property]
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            have hnot : e ∉ rowTouchSet T := Finset.mem_compl.mp he
            simp [hnot]
        rw [hsplit, add_comm]
        refine add_le_add ?_ le_rfl
        have hsub_le : ∑ e ∈ (rowTouchSet T)ᶜ, |x e| ^ d ≤
            ∑ e ∈ (rowTouchSet T)ᶜ, (|x₀ e| + 1) ^ d := by
          refine Finset.sum_le_sum fun e _ ↦ pow_le_pow_left₀ (abs_nonneg _) ?_ d
          have := abs_sub_abs_le_abs_sub (x e) (x₀ e)
          linarith [hx e]
        have hall : ∑ e ∈ (rowTouchSet T)ᶜ, (|x₀ e| + 1) ^ d ≤
            ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (|x₀ e| + 1) ^ d :=
          Finset.sum_le_univ_sum_of_nonneg fun e ↦ pow_nonneg (by linarith [abs_nonneg (x₀ e)]) d
        exact hsub_le.trans hall
      dsimp only [R]; linarith
    · refine .of_forall fun y ↦ ?_
      refine (hcont.comp (continuous_pi fun e ↦ ?_)).continuousAt
      by_cases h : e ∈ rowTouchSet T
      · simp only [h, ↓reduceDIte]; exact continuous_const
      · simp only [h, ↓reduceDIte]; exact continuous_apply e
  let M : ℝ := 1 + ∑ e : {e // e ∈ rowTouchSet T}, ∫ y, |y e| ^ d ∂μT
  have hM_ge : 1 ≤ M := by
    dsimp only [M]
    have hnn : 0 ≤ ∑ e : {e // e ∈ rowTouchSet T}, ∫ y, |y e| ^ d ∂μT :=
      Finset.sum_nonneg fun e _ ↦
        integral_nonneg fun (y : {e // e ∈ rowTouchSet T} → ℝ) ↦ pow_nonneg (abs_nonneg (y e)) d
    linarith
  refine ⟨hcont_ce, C * M, d, by positivity, fun x ↦ ?_⟩
  rw [condExpRows_def]
  have hint_y1 : Integrable (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
      1 + ∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d) μT :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun e _ ↦ hint_y e)
  have hint_dom : Integrable
      (fun y : {e // e ∈ rowTouchSet T} → ℝ ↦
        C * ((1 + ∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d) +
          ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d)) μT :=
    (hint_y1.add (integrable_const _)).const_mul C
  calc ‖∫ y, f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e) ∂μT‖
      ≤ ∫ y, ‖f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)‖ ∂μT :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ((1 + ∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d) +
          ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) ∂μT := by
        refine integral_mono
          ((BggPolyGrowth.integrable_slice ν hν T ⟨hcont, C, d, hC, hbdd⟩ x).norm)
          hint_dom fun y ↦ ?_
        refine (hbdd _).trans (mul_le_mul_of_nonneg_left ?_ hC)
        have hsplit : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            |(if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)| ^ d =
            (∑ e : {e // e ∈ rowTouchSet T}, |y e| ^ d) +
            (∑ e ∈ (rowTouchSet T)ᶜ, |x e| ^ d) := by
          rw [← Finset.sum_add_sum_compl (rowTouchSet T)]
          congr 1
          · rw [← Finset.sum_coe_sort (rowTouchSet T)]
            refine Finset.sum_congr rfl fun e _ ↦ by simp [e.property]
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            have hnot : e ∉ rowTouchSet T := Finset.mem_compl.mp he
            simp [hnot]
        have hsub : ∑ e ∈ (rowTouchSet T)ᶜ, |x e| ^ d ≤
            ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d :=
          Finset.sum_le_univ_sum_of_nonneg fun e ↦ pow_nonneg (abs_nonneg (x e)) d
        linarith
    _ = C * (M + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := by
        rw [integral_const_mul, integral_add hint_y1 (integrable_const _),
          integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun e _ ↦ hint_y e),
          integral_finsetSum Finset.univ fun e _ ↦ hint_y e,
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
    _ ≤ C * M * (1 + ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d) := by
        have hs_nn : 0 ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
        have hprod_nn : 0 ≤ (M - 1) * ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, |x e| ^ d :=
          mul_nonneg (by linarith) hs_nn
        nlinarith

/-- Tower property with total expectation: `∫ x, condExpRows ν T f x = ∫ x, f x`. -/
theorem integral_condExpRows {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) :
    ∫ x, condExpRows ν T f x ∂(Measure.pi ν) = ∫ x, f x ∂(Measure.pi ν) := by
  let p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Prop := fun e ↦ e ∈ rowTouchSet T
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd ν p
  let μ₁ := @Measure.pi (Subtype p) (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun e ↦ ν e.val)
  let μ₂ := Measure.pi fun e : {e // ¬p e} ↦ ν e.val
  have hrecomb (y : Subtype p → ℝ) (z : {e // ¬p e} → ℝ) :
      eSplit.symm (y, z) = fun e ↦ if h : p e then y ⟨e, h⟩ else z ⟨e, h⟩ := rfl
  have hf_int : Integrable (fun q : (Subtype p → ℝ) × ({e // ¬p e} → ℝ) ↦ f (eSplit.symm q))
      (μ₁.prod μ₂) :=
    (hmp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr (hf.integrable_pi ν hν)
  have hce_int : Integrable (fun q : (Subtype p → ℝ) × ({e // ¬p e} → ℝ) ↦
      condExpRows ν T f (eSplit.symm q)) (μ₁.prod μ₂) :=
    (hmp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr
      ((hf.condExpRows ν hν T).integrable_pi ν hν)
  rw [← hmp.symm.integral_comp' (g := condExpRows ν T f),
    ← hmp.symm.integral_comp' (g := f)]
  change ∫ q, condExpRows ν T f (eSplit.symm q) ∂(μ₁.prod μ₂) =
      ∫ q, f (eSplit.symm q) ∂(μ₁.prod μ₂)
  rw [integral_prod _ hce_int, integral_prod _ hf_int]
  have hμ₁_eq : (Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val) = μ₁ := by
    dsimp only [μ₁]
    congr 1
    exact Subsingleton.elim _ _
  have hinner (y : Subtype p → ℝ) (z : {e // ¬p e} → ℝ) :
      condExpRows ν T f (eSplit.symm (y, z)) = ∫ y', f (eSplit.symm (y', z)) ∂μ₁ := by
    rw [condExpRows_def, hμ₁_eq]
    congr 1; ext y'; congr 1; ext e
    by_cases h : e ∈ rowTouchSet T
    · simp only [hrecomb, p, h, ↓reduceDIte]
    · simp only [hrecomb, p, h, ↓reduceDIte]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]
  exact (integral_integral_swap hf_int).symm

/-- Composition of row conditional expectations: `𝔼_S (𝔼_T f) = 𝔼_{S ∪ T} f`. -/
theorem condExpRows_union {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (S T : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν S (condExpRows ν T f) x = condExpRows ν (S ∪ T) f x := by
  let U := rowTouchSet (S ∪ T)
  let qS : {e // e ∈ U} → Prop := fun e ↦ e.val ∈ rowTouchSet S
  let qT : {e // e ∈ U} → Prop := fun e ↦ e.val ∈ rowTouchSet T
  let νU : {e // e ∈ U} → Measure ℝ := fun e ↦ ν e.val
  let μU := Measure.pi νU
  let eSplitT := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {e // e ∈ U} ↦ ℝ) qT
  let eSplitS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {e // e ∈ U} ↦ ℝ) qS
  have hmpT := measurePreserving_piEquivPiSubtypeProd νU qT
  have hmpS := measurePreserving_piEquivPiSubtypeProd νU qS
  let fU : ({e // e ∈ U} → ℝ) → ℂ := fun u ↦
    f (fun e ↦ if h : e ∈ U then u ⟨e, h⟩ else x e)
  have hfU_int : Integrable fU μU := hf.integrable_slice ν hν (S ∪ T) x
  have hT_sub : rowTouchSet T ⊆ U := by
    intro e he; simp only [U, rowTouchSet_union, Finset.mem_union]; exact Or.inr he
  have hS_sub : rowTouchSet S ⊆ U := by
    intro e he; simp only [U, rowTouchSet_union, Finset.mem_union]; exact Or.inl he
  let eqT : {u : {e // e ∈ U} // qT u} ≃ {e // e ∈ rowTouchSet T} :=
    ⟨fun u ↦ ⟨u.val.val, u.property⟩, fun e ↦ ⟨⟨e.val, hT_sub e.property⟩, e.property⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eqS : {u : {e // e ∈ U} // qS u} ≃ {e // e ∈ rowTouchSet S} :=
    ⟨fun u ↦ ⟨u.val.val, u.property⟩, fun e ↦ ⟨⟨e.val, hS_sub e.property⟩, e.property⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hmpEqT : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqT)
      (Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)
      (Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val) :=
    measurePreserving_piCongrLeft (fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val) eqT
  have hmpEqS : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqS)
      (Measure.pi fun u : {u : {e // e ∈ U} // qS u} ↦ νU u.val)
      (Measure.pi fun e : {e // e ∈ rowTouchSet S} ↦ ν e.val) :=
    measurePreserving_piCongrLeft (fun e : {e // e ∈ rowTouchSet S} ↦ ν e.val) eqS
  have hceT_eq (u : {e // e ∈ U} → ℝ) :
      condExpRows ν T f (fun e ↦ if h : e ∈ U then u ⟨e, h⟩ else x e) =
      ∫ y : {u : {e // e ∈ U} // qT u} → ℝ,
        fU (eSplitT.symm (y, fun w : {u : {e // e ∈ U} // ¬qT u} ↦ u w.val))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val) := by
    rw [condExpRows_def, ← hmpEqT.integral_comp']
    congr 1; ext y; dsimp only [fU]
    congr 1; ext e
    by_cases heT : e ∈ rowTouchSet T
    · have heU : e ∈ U := hT_sub heT
      have hq : qT ⟨e, heU⟩ := heT
      simp only [heT, heU, hq, ↓reduceDIte, eSplitT,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      have hsym : eqT.symm ⟨e, heT⟩ = ⟨⟨e, heU⟩, hq⟩ := rfl
      simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using congr_arg y hsym
    · by_cases heU : e ∈ U
      · have hnq : ¬qT ⟨e, heU⟩ := heT
        simp only [heT, heU, hnq, ↓reduceDIte, eSplitT,
          MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      · simp [heT, heU]
  have hrhs_eq : condExpRows ν (S ∪ T) f x = ∫ u, fU u ∂μU := rfl
  rw [hrhs_eq, condExpRows_def, ← hmpEqS.integral_comp']
  have hlhs_rew : ∀ y : {u : {e // e ∈ U} // qS u} → ℝ,
      condExpRows ν T f (fun e ↦ if h : e ∈ rowTouchSet S then
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqS y) ⟨e, h⟩ else x e) =
      condExpRows ν T f (fun e ↦ if h : e ∈ U then
          (eSplitS.symm (y, fun w : {u : {e // e ∈ U} // ¬qS u} ↦ x w.val.val)) ⟨e, h⟩
        else x e) := by
    intro y; congr 1; ext e
    by_cases heS : e ∈ rowTouchSet S
    · have heU : e ∈ U := hS_sub heS
      have hq : qS ⟨e, heU⟩ := heS
      simp only [heS, heU, hq, ↓reduceDIte, eSplitS,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      have hsym : eqS.symm ⟨e, heS⟩ = ⟨⟨e, heU⟩, hq⟩ := rfl
      simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using congr_arg y hsym
    · by_cases heU : e ∈ U
      · have hnq : ¬qS ⟨e, heU⟩ := heS
        simp [heS, heU, eSplitS, hnq]
      · simp [heS, heU]
  simp_rw [hlhs_rew, hceT_eq]
  have hcov : ∀ w : {u : {e // e ∈ U} // ¬qT u}, qS w.val := fun w ↦ by
    have hmem := w.val.property
    simp only [U, rowTouchSet_union, Finset.mem_union] at hmem
    exact hmem.resolve_right w.property
  have hindep_x (y : {u : {e // e ∈ U} // qS u} → ℝ) (z : {u : {e // e ∈ U} // ¬qS u} → ℝ) :
      (fun w : {u : {e // e ∈ U} // ¬qT u} ↦ (eSplitS.symm (y, z)) w.val) =
      (fun w : {u : {e // e ∈ U} // ¬qT u} ↦ y ⟨w.val, hcov w⟩) := by
    ext w
    simp [eSplitS, hcov w]
  have hconst_z (y : {u : {e // e ∈ U} // qS u} → ℝ) (z : {u : {e // e ∈ U} // ¬qS u} → ℝ) :
      (∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
        fU (eSplitT.symm (y', fun w ↦ (eSplitS.symm (y, fun w' ↦ x w'.val.val)) w.val))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) =
      (∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
        fU (eSplitT.symm (y', fun w ↦ (eSplitS.symm (y, z)) w.val))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) := by
    rw [hindep_x y (fun w' ↦ x w'.val.val), hindep_x y z]
  have hlift : (∫ y : {u : {e // e ∈ U} // qS u} → ℝ,
        ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
          fU (eSplitT.symm (y', fun w ↦ (eSplitS.symm (y, fun w' ↦ x w'.val.val)) w.val))
          ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qS u} ↦ νU u.val)) =
      ∫ u : {e // e ∈ U} → ℝ,
        (∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
          fU (eSplitT.symm (y', fun w ↦ u w.val))
          ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) ∂μU := by
    have hceT_intU : Integrable (fun u : {e // e ∈ U} → ℝ ↦
        ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
          fU (eSplitT.symm (y', fun w ↦ u w.val))
          ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) μU := by
      have h1 := (hf.condExpRows ν hν T).integrable_slice ν hν (S ∪ T) x
      exact h1.congr (.of_forall hceT_eq)
    have hprod_int : Integrable
        (fun q : ({u : {e // e ∈ U} // qS u} → ℝ) × ({u : {e // e ∈ U} // ¬qS u} → ℝ) ↦
          ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
            fU (eSplitT.symm (y', fun w ↦ (eSplitS.symm q) w.val))
            ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val))
        ((Measure.pi fun u : {u : {e // e ∈ U} // qS u} ↦ νU u.val).prod
         (Measure.pi fun u : {u : {e // e ∈ U} // ¬qS u} ↦ νU u.val)) := by
      simpa [Function.comp_def, eSplitS] using
        (hmpS.symm.integrable_comp_emb eSplitS.symm.measurableEmbedding).mpr hceT_intU
    rw [← hmpS.symm.integral_comp' (g := fun u ↦ ∫ y', fU (eSplitT.symm (y', fun w ↦ u w.val)) ∂_)]
    change _ = ∫ q, (∫ y', fU (eSplitT.symm (y', fun w ↦ (eSplitS.symm q) w.val)) ∂_) ∂_
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp_rw [← hconst_z y]
    rw [integral_const, probReal_univ, one_smul]
  rw [hlift]
  have hfT_int : Integrable (fun q ↦ fU (eSplitT.symm q))
      ((Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val).prod
       (Measure.pi fun u : {u : {e // e ∈ U} // ¬qT u} ↦ νU u.val)) := by
    simpa [Function.comp_def, eSplitT] using
      (hmpT.symm.integrable_comp_emb eSplitT.symm.measurableEmbedding).mpr hfU_int
  have houter_int : Integrable
      (fun q : ({u : {e // e ∈ U} // qT u} → ℝ) × ({u : {e // e ∈ U} // ¬qT u} → ℝ) ↦
        ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ, fU (eSplitT.symm (y', q.2))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val))
      ((Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val).prod
       (Measure.pi fun u : {u : {e // e ∈ U} // ¬qT u} ↦ νU u.val)) := by
    have h1 := (hf.condExpRows ν hν T).integrable_slice ν hν (S ∪ T) x
    have h2 : Integrable (fun u : {e // e ∈ U} → ℝ ↦
        ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ, fU (eSplitT.symm (y', fun w ↦ u w.val))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) μU :=
      h1.congr (.of_forall hceT_eq)
    have h3 := (hmpT.symm.integrable_comp_emb eSplitT.symm.measurableEmbedding).mpr h2
    refine h3.congr (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; ext y'; congr 1
    exact congrArg eSplitT.symm
      (Prod.ext rfl (funext fun w ↦ by simp [w.property]))
  rw [← hmpT.symm.integral_comp' (g := fun u ↦ ∫ y', fU (eSplitT.symm (y', fun w ↦ u w.val)) ∂_),
    ← hmpT.symm.integral_comp' (g := fU)]
  have hclean : (fun q : ({u : {e // e ∈ U} // qT u} → ℝ) × ({u : {e // e ∈ U} // ¬qT u} → ℝ) ↦
      ∫ y' : {u : {e // e ∈ U} // qT u} → ℝ,
        fU (eSplitT.symm (y', fun w ↦ (eSplitT.symm q) w.val))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val)) =
      fun q ↦ ∫ y', fU (eSplitT.symm (y', q.2))
        ∂(Measure.pi fun u : {u : {e // e ∈ U} // qT u} ↦ νU u.val) := by
    ext q; congr 1; ext y'; congr 1
    exact congrArg eSplitT.symm
      (Prod.ext rfl (funext fun w ↦ by simp [eSplitT, w.property]))
  change ∫ q, (∫ y', fU (eSplitT.symm (y', fun w ↦ (eSplitT.symm q) w.val)) ∂_) ∂_ =
      ∫ q, fU (eSplitT.symm q) ∂_
  rw [hclean, integral_prod _ houter_int, integral_prod _ hfT_int]
  dsimp only
  rw [integral_const, probReal_univ, one_smul]
  exact (integral_integral_swap hfT_int).symm

/-- `L^q` contraction for `condExpRows ν T` (`1 ≤ q`). -/
theorem integral_norm_condExpRows_pow_le {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, ‖condExpRows ν T f x‖ ^ q ∂(Measure.pi ν) ≤ ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by
  have hf_norm : BggPolyGrowth (fun x ↦ ((‖f x‖ ^ q : ℝ) : ℂ)) := by
    have hfq : BggPolyGrowth (fun x ↦ f x ^ q) := by
      simpa [Finset.prod_const] using hasPolyGrowth_prod (Finset.range q) (fun _ ↦ f) (fun _ _ ↦ hf)
    obtain ⟨_, C, d, hC, hb⟩ := hfq
    refine ⟨Complex.continuous_ofReal.comp (hf.1.norm.pow q), C, d, hC, fun x ↦ ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      norm_pow] using hb x
  have hpoint (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      ‖condExpRows ν T f x‖ ^ q ≤
        (condExpRows ν T (fun w ↦ ((‖f w‖ ^ q : ℝ) : ℂ)) x).re := by
    let μT := Measure.pi fun e : {e // e ∈ rowTouchSet T} ↦ ν e.val
    let g : ({e // e ∈ rowTouchSet T} → ℝ) → ℝ := fun y ↦
      ‖f (fun e ↦ if h : e ∈ rowTouchSet T then y ⟨e, h⟩ else x e)‖
    have hg_int : Integrable g μT := (hf.integrable_slice ν hν T x).norm
    have hgq_int : Integrable (fun y ↦ g y ^ q) μT := by
      have h1 := Complex.reCLM.integrable_comp (hf_norm.integrable_slice ν hν T x)
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, g] using h1
    have hre_eq : (condExpRows ν T (fun w ↦ ((‖f w‖ ^ q : ℝ) : ℂ)) x).re = ∫ y, g y ^ q ∂μT := by
      rw [condExpRows_def, integral_complex_ofReal, Complex.ofReal_re]
    rw [hre_eq]
    have hnorm_le : ‖condExpRows ν T f x‖ ≤ ∫ y, g y ∂μT := norm_integral_le_integral_norm _
    have hpow_le : ‖condExpRows ν T f x‖ ^ q ≤ (∫ y, g y ∂μT) ^ q :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le q
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simpa using hpow_le
    · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ q) :=
        (strictConvexOn_pow hq2).convexOn
      have hjens : (∫ y, g y ∂μT) ^ q ≤ ∫ y, g y ^ q ∂μT :=
        hconv.map_integral_le (continuousOn_pow q) isClosed_Ici
          (.of_forall fun y ↦ norm_nonneg _) hg_int hgq_int
      exact hpow_le.trans hjens
  have hint_lhs : Integrable (fun x ↦ ‖condExpRows ν T f x‖ ^ q) (Measure.pi ν) :=
    (hf.condExpRows ν hν T).integrable_norm_pow_pi ν hν q
  have hint_rhs : Integrable
      (fun x ↦ (condExpRows ν T (fun w ↦ ((‖f w‖ ^ q : ℝ) : ℂ)) x).re) (Measure.pi ν) :=
    ((hf_norm.condExpRows ν hν T).integrable_pi ν hν).re
  calc ∫ x, ‖condExpRows ν T f x‖ ^ q ∂(Measure.pi ν)
      ≤ ∫ x, (condExpRows ν T (fun w ↦ ((‖f w‖ ^ q : ℝ) : ℂ)) x).re ∂(Measure.pi ν) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (∫ x, condExpRows ν T (fun w ↦ ((‖f w‖ ^ q : ℝ) : ℂ)) x ∂(Measure.pi ν)).re :=
        Complex.reCLM.integral_comp_comm ((hf_norm.condExpRows ν hν T).integrable_pi ν hν)
    _ = (∫ x, ((‖f x‖ ^ q : ℝ) : ℂ) ∂(Measure.pi ν)).re := by
        rw [integral_condExpRows ν hν T hf_norm]
    _ = ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by rw [integral_complex_ofReal, Complex.ofReal_re]

/-- Commuting product of row fluctuation projections
`ℙ_A f = (∏_{t ∈ A} (I - 𝔼_t)) f = ∑_{B ⊆ A} (-1)^|B| 𝔼_B f`. -/
noncomputable def fluctProjSet {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (A : Finset (Fin N))
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) : ℂ :=
  ∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν B f x

/-- Definitional expansion of `ProbabilityTheory.fluctProjSet`. -/
theorem fluctProjSet_def {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (A : Finset (Fin N))
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A f x =
      ∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν B f x := rfl

/-- `fluctProjSet ν ∅ f = f`. -/
@[simp] theorem fluctProjSet_empty {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν ∅ f x = f x := by
  simp [fluctProjSet_def]

/-- `fluctProjSet ν {t} f x = f x - condExpRows ν {t} f x`. -/
theorem fluctProjSet_singleton {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    (t : Fin N) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν {t} f x = f x - condExpRows ν {t} f x := by
  have hpow : ({t} : Finset (Fin N)).powerset = {∅, {t}} := by
    ext B; simp [Finset.subset_singleton_iff]
  rw [fluctProjSet_def, hpow]
  have hne : (∅ : Finset (Fin N)) ≠ {t} := (Finset.singleton_nonempty t).ne_empty.symm
  rw [Finset.sum_pair hne]
  simp [sub_eq_add_neg]

/-- `fluctProjSet ν A` preserves `BggPolyGrowth`. -/
theorem BggPolyGrowth.fluctProjSet {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (A : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) :
    BggPolyGrowth (fluctProjSet ν A f) :=
  hasPolyGrowth_sum A.powerset _ fun B _ ↦ (hf.condExpRows ν hν B).const_mul _

/-- `fluctProjSet ν A` commutes with complex conjugation. -/
theorem fluctProjSet_conj {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (A : Finset (Fin N)) (f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A (fun w ↦ star (f w)) x = star (fluctProjSet ν A f x) := by
  rw [fluctProjSet_def, fluctProjSet_def, star_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [condExpRows_conj, star_mul', star_pow, star_neg, star_one, mul_comm]

/-- `fluctProjSet ν A` preserves addition on `BggPolyGrowth` functions. -/
theorem fluctProjSet_add {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (A : Finset (Fin N)) {f g : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (hg : BggPolyGrowth g)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A (fun w ↦ f w + g w) x = fluctProjSet ν A f x + fluctProjSet ν A g x := by
  simp only [fluctProjSet_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [condExpRows_add ν hν B hf hg, mul_add]

/-- `fluctProjSet ν A` preserves finite sums of `BggPolyGrowth` functions. -/
theorem fluctProjSet_sum {N : ℕ} {ι : Type*}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (A : Finset (Fin N)) (s : Finset ι)
    (f : ι → ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ)
    (hf : ∀ i ∈ s, BggPolyGrowth (f i))
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A (fun w ↦ ∑ i ∈ s, f i w) x = ∑ i ∈ s, fluctProjSet ν A (f i) x := by
  simp only [fluctProjSet_def]
  simp_rw [condExpRows_sum ν hν _ s f hf, Finset.mul_sum]
  exact Finset.sum_comm

/-- Insertion recursion `ℙ_{insert t A} f = ℙ_t (ℙ_A f) = ℙ_A (ℙ_t f)` (`t ∉ A`). -/
theorem fluctProjSet_insert {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {t : Fin N} {A : Finset (Fin N)} (ht : t ∉ A)
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν (insert t A) f x = fluctProjSet ν {t} (fluctProjSet ν A f) x ∧
      fluctProjSet ν (insert t A) f x = fluctProjSet ν A (fluctProjSet ν {t} f) x := by
  have hpow : (insert t A).powerset = A.powerset ∪ A.powerset.image (insert t) :=
    Finset.powerset_insert A t
  have hdisj : Disjoint A.powerset (A.powerset.image (insert t)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rcases Finset.mem_image.mp hB2 with ⟨C, _, rfl⟩
    exact ht (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self t C))
  have hinj : Set.InjOn (insert t) (A.powerset : Set (Finset (Fin N))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have ht1 : t ∉ B₁ := fun h ↦ ht (Finset.mem_powerset.mp hB₁ h)
    have ht2 : t ∉ B₂ := fun h ↦ ht (Finset.mem_powerset.mp hB₂ h)
    have h1 := congr_arg (fun S ↦ S.erase t) heq
    simpa [Finset.erase_insert ht1, Finset.erase_insert ht2] using h1
  have hexp : fluctProjSet ν (insert t A) f x =
      (∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν B f x) -
      (∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν (insert t B) f x) := by
    rw [fluctProjSet_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have htB : t ∉ B := fun h ↦ ht (Finset.mem_powerset.mp hB h)
    rw [Finset.card_insert_of_notMem htB, pow_succ]
    ring
  constructor
  · have hfun : fluctProjSet ν A f =
        fun w ↦ ∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν B f w :=
      funext fun w ↦ fluctProjSet_def ν A f w
    rw [hexp, fluctProjSet_singleton, hfun,
      condExpRows_sum ν hν {t} A.powerset _ fun B _ ↦ (hf.condExpRows ν hν B).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [condExpRows_const_mul, condExpRows_union ν hν {t} B hf, Finset.singleton_union]
  · rw [hexp, fluctProjSet_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hsing : fluctProjSet ν {t} f = fun w ↦ f w - condExpRows ν {t} f w :=
      funext fun w ↦ fluctProjSet_singleton ν t f w
    rw [hsing, condExpRows_sub ν hν B hf (hf.condExpRows ν hν {t}),
      condExpRows_union ν hν B {t} hf, Finset.union_comm, Finset.singleton_union, mul_sub]

/-- Disjoint composition `ℙ_{A ∪ B} f = ℙ_A (ℙ_B f)` when `Disjoint A B`. -/
theorem fluctProjSet_union {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {A B : Finset (Fin N)} (hdisj : Disjoint A B)
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν (A ∪ B) f x = fluctProjSet ν A (fluctProjSet ν B f) x := by
  classical
  induction A using Finset.induction_on generalizing x with
  | empty => simp
  | @insert t A ht ih =>
      have htB : t ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self t A)
      have hdisj' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert t A) hdisj
      have htAB : t ∉ A ∪ B := by simp [ht, htB]
      rw [Finset.insert_union, (fluctProjSet_insert ν hν htAB hf x).1,
        (fluctProjSet_insert ν hν ht (hf.fluctProjSet ν hν B) x).1]
      have hfun : fluctProjSet ν (A ∪ B) f = fluctProjSet ν A (fluctProjSet ν B f) :=
        funext fun w ↦ ih hdisj' w
      rw [hfun]

/-- `condExpRows ν S` commutes with `fluctProjSet ν A`. -/
theorem condExpRows_fluctProjSet_comm {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (S A : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν S (fluctProjSet ν A f) x = fluctProjSet ν A (condExpRows ν S f) x := by
  have hfun : fluctProjSet ν A f =
      fun w ↦ ∑ B ∈ A.powerset, ((-1 : ℂ) ^ B.card) * condExpRows ν B f w :=
    funext fun w ↦ fluctProjSet_def ν A f w
  rw [hfun, condExpRows_sum ν hν S A.powerset _
    fun B _ ↦ (hf.condExpRows ν hν B).const_mul _, fluctProjSet_def]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [condExpRows_const_mul, condExpRows_union ν hν S B hf,
    condExpRows_union ν hν B S hf, Finset.union_comm]

/-- `𝔼_t (ℙ_A f) = 0` whenever `t ∈ A`. -/
theorem condExpRows_fluctProjSet_eq_zero {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {t : Fin N} {A : Finset (Fin N)} (ht : t ∈ A)
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    condExpRows ν {t} (fluctProjSet ν A f) x = 0 := by
  have hA : insert t (A.erase t) = A := Finset.insert_erase ht
  have ht_not : t ∉ A.erase t := Finset.notMem_erase t A
  have h1 : fluctProjSet ν A f = fluctProjSet ν {t} (fluctProjSet ν (A.erase t) f) := by
    ext w
    conv_lhs => rw [← hA]
    exact (fluctProjSet_insert ν hν ht_not hf w).1
  rw [h1]
  let g := fluctProjSet ν (A.erase t) f
  have hg : BggPolyGrowth g := hf.fluctProjSet ν hν (A.erase t)
  have h2 : fluctProjSet ν {t} g = fun w ↦ g w - condExpRows ν {t} g w :=
    funext fun w ↦ fluctProjSet_singleton ν t g w
  rw [h2, condExpRows_sub ν hν {t} hg (hg.condExpRows ν hν {t}),
    condExpRows_union ν hν {t} {t} hg, Finset.union_self, sub_self]

/-- `ℙ_A f = 0` whenever `f` is independent of row `t` for some `t ∈ A`. -/
theorem fluctProjSet_eq_zero_of_indep {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    {t : Fin N} {A : Finset (Fin N)} (ht : t ∈ A)
    {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ} (hf : BggPolyGrowth f)
    (hind : ∀ x₁ x₂, (∀ e, e ∉ rowTouchSet {t} → x₁ e = x₂ e) → f x₁ = f x₂)
    (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    fluctProjSet ν A f x = 0 := by
  have hA : insert t (A.erase t) = A := Finset.insert_erase ht
  have ht_not : t ∉ A.erase t := Finset.notMem_erase t A
  rw [← hA, (fluctProjSet_insert ν hν ht_not hf x).2]
  have hzero : fluctProjSet ν {t} f = fun _ ↦ 0 := by
    ext w; rw [fluctProjSet_singleton, condExpRows_eq_self_of_indep ν {t} f hind w, sub_self]
  rw [hzero, fluctProjSet_def]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  have : condExpRows ν B (fun _ ↦ (0 : ℂ)) x = 0 := by simp [condExpRows_def]
  rw [this, mul_zero]

/-- Partition of unity: `f x = ∑_{A ⊆ T} 𝔼_{T \ A} (ℙ_A f) x`. -/
theorem sum_condExpRows_fluctProjSet {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (T : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    ∑ A ∈ T.powerset, condExpRows ν (T \ A) (fluctProjSet ν A f) x = f x := by
  classical
  induction T using Finset.induction_on generalizing f x with
  | empty => simp
  | @insert t T ht ih =>
      have hpow : (insert t T).powerset = T.powerset ∪ T.powerset.image (insert t) :=
        Finset.powerset_insert T t
      have hdisj : Disjoint T.powerset (T.powerset.image (insert t)) := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        exact ht (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self t B))
      have hinj : Set.InjOn (insert t) (T.powerset : Set (Finset (Fin N))) := by
        intro B₁ hB₁ B₂ hB₂ heq
        have ht1 : t ∉ B₁ := fun h ↦ ht (Finset.mem_powerset.mp hB₁ h)
        have ht2 : t ∉ B₂ := fun h ↦ ht (Finset.mem_powerset.mp hB₂ h)
        have h1 := congr_arg (fun S ↦ S.erase t) heq
        simpa [Finset.erase_insert ht1, Finset.erase_insert ht2] using h1
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hpart1 : ∑ A ∈ T.powerset, condExpRows ν (insert t T \ A) (fluctProjSet ν A f) x =
          condExpRows ν {t} f x := by
        have hrew : ∀ A ∈ T.powerset,
            condExpRows ν (insert t T \ A) (fluctProjSet ν A f) x =
              condExpRows ν (T \ A) (fluctProjSet ν A (condExpRows ν {t} f)) x := by
          intro A hA
          have htA : t ∉ A := fun h ↦ ht (Finset.mem_powerset.mp hA h)
          have hsdiff : insert t T \ A = (T \ A) ∪ {t} := by
            ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | huT, huA⟩
              · exact Or.inr rfl
              · exact Or.inl ⟨huT, huA⟩
            · rintro (⟨huT, huA⟩ | rfl)
              · exact ⟨Or.inr huT, huA⟩
              · exact ⟨Or.inl rfl, htA⟩
          rw [hsdiff, ← condExpRows_union ν hν (T \ A) {t} (hf.fluctProjSet ν hν A) x]
          have hfun : condExpRows ν {t} (fluctProjSet ν A f) =
              fluctProjSet ν A (condExpRows ν {t} f) :=
            funext fun w ↦ condExpRows_fluctProjSet_comm ν hν {t} A hf w
          rw [hfun]
        rw [Finset.sum_congr rfl hrew, ih (hf.condExpRows ν hν {t}) x]
      have hpart2 : ∑ A ∈ T.powerset,
          condExpRows ν (insert t T \ insert t A) (fluctProjSet ν (insert t A) f) x =
          fluctProjSet ν {t} f x := by
        have hrew : ∀ A ∈ T.powerset,
            condExpRows ν (insert t T \ insert t A) (fluctProjSet ν (insert t A) f) x =
              condExpRows ν (T \ A) (fluctProjSet ν A (fluctProjSet ν {t} f)) x := by
          intro A hA
          have htA : t ∉ A := fun h ↦ ht (Finset.mem_powerset.mp hA h)
          have hsdiff : insert t T \ insert t A = T \ A := by
            ext u; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | huT, hu⟩
              · exact absurd (Or.inl rfl) hu
              · exact ⟨huT, fun h ↦ hu (Or.inr h)⟩
            · rintro ⟨huT, huA⟩
              refine ⟨Or.inr huT, fun h ↦ ?_⟩
              rcases h with rfl | h
              · exact ht huT
              · exact huA h
          have hfun : fluctProjSet ν (insert t A) f = fluctProjSet ν A (fluctProjSet ν {t} f) :=
            funext fun w ↦ (fluctProjSet_insert ν hν htA hf w).2
          rw [hsdiff, hfun]
        rw [Finset.sum_congr rfl hrew, ih (hf.fluctProjSet ν hν {t}) x]
      rw [hpart1, hpart2, fluctProjSet_singleton]
      ring

/-- `L^q` operator norm bound for `fluctProjSet ν A`:
`∫ ‖ℙ_A f‖^q ≤ (2 ^ |A|)^q * ∫ ‖f‖^q`. -/
theorem integral_norm_fluctProjSet_pow_le {N : ℕ}
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {K : ℝ≥0} (hν : ∀ e, HasSubgaussianMGF id K (ν e))
    (A : Finset (Fin N)) {f : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℂ}
    (hf : BggPolyGrowth f) {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, ‖fluctProjSet ν A f x‖ ^ q ∂(Measure.pi ν) ≤
      ((2 : ℝ) ^ A.card) ^ q * ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by
  have hcard_pos : (0 : ℝ) < (A.powerset.card : ℝ) := by
    rw [Finset.card_powerset]; positivity
  have hpoint (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      ‖fluctProjSet ν A f x‖ ^ q ≤
        ((A.powerset.card : ℝ) ^ (q - 1)) *
          ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ ^ q := by
    have hsum_le : ‖fluctProjSet ν A f x‖ ≤ ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ := by
      rw [fluctProjSet_def]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hsum_le q
    refine hpow.trans ?_
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp
    · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ q) :=
        (strictConvexOn_pow hq2).convexOn
      have hwt : ∑ _B ∈ A.powerset, (A.powerset.card : ℝ)⁻¹ = 1 := by
        simp
      have hjens := hconv.map_sum_le (t := A.powerset)
        (w := fun _ ↦ (A.powerset.card : ℝ)⁻¹)
        (p := fun B ↦ ‖condExpRows ν B f x‖)
        (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) hwt (fun _ _ ↦ norm_nonneg _)
      simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow, inv_pow] at hjens
      have hmul := mul_le_mul_of_nonneg_left hjens (pow_nonneg hcard_pos.le q)
      have hlhs : (A.powerset.card : ℝ) ^ q *
          (((A.powerset.card : ℝ) ^ q)⁻¹ * (∑ B ∈ A.powerset, ‖condExpRows ν B f x‖) ^ q) =
          (∑ B ∈ A.powerset, ‖condExpRows ν B f x‖) ^ q := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero q hcard_pos.ne'), one_mul]
      have hrhs : (A.powerset.card : ℝ) ^ q *
          ((A.powerset.card : ℝ)⁻¹ * ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ ^ q) =
          (A.powerset.card : ℝ) ^ (q - 1) * ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ ^ q := by
        have hqpow : (A.powerset.card : ℝ) ^ q =
            (A.powerset.card : ℝ) ^ (q - 1) * (A.powerset.card : ℝ) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        rw [hqpow, mul_assoc, ← mul_assoc (A.powerset.card : ℝ),
          mul_inv_cancel₀ hcard_pos.ne', one_mul]
      linarith
  have hint_lhs : Integrable (fun x ↦ ‖fluctProjSet ν A f x‖ ^ q) (Measure.pi ν) :=
    (hf.fluctProjSet ν hν A).integrable_norm_pow_pi ν hν q
  have hint_rhs : Integrable (fun x ↦ ((A.powerset.card : ℝ) ^ (q - 1)) *
      ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ ^ q) (Measure.pi ν) :=
    (integrable_finsetSum A.powerset fun B _ ↦
      (hf.condExpRows ν hν B).integrable_norm_pow_pi ν hν q).const_mul _
  calc ∫ x, ‖fluctProjSet ν A f x‖ ^ q ∂(Measure.pi ν)
      ≤ ∫ x, ((A.powerset.card : ℝ) ^ (q - 1)) *
          ∑ B ∈ A.powerset, ‖condExpRows ν B f x‖ ^ q ∂(Measure.pi ν) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = ((A.powerset.card : ℝ) ^ (q - 1)) *
          ∑ B ∈ A.powerset, ∫ x, ‖condExpRows ν B f x‖ ^ q ∂(Measure.pi ν) := by
        rw [integral_const_mul, integral_finsetSum A.powerset fun B _ ↦
          (hf.condExpRows ν hν B).integrable_norm_pow_pi ν hν q]
    _ ≤ ((A.powerset.card : ℝ) ^ (q - 1)) *
          ∑ _B ∈ A.powerset, ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ ↦
          integral_norm_condExpRows_pow_le ν hν B hf hq) (by positivity)
    _ = ((A.powerset.card : ℝ) ^ (q - 1) * (A.powerset.card : ℝ)) *
          ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = ((2 : ℝ) ^ A.card) ^ q * ∫ x, ‖f x‖ ^ q ∂(Measure.pi ν) := by
        rw [← pow_succ, show q - 1 + 1 = q by omega, Finset.card_powerset]
        push_cast; rfl

end RowProjections

end

end ProbabilityTheory
