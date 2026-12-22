/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.HarmonicStructure
public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Foundations of Beurling–Deny and Kigami Dirichlet Forms

Core definitions, algebraic inequalities, weak Laplacian characterization, discrete-Laplacian
bridges, and finite-dimensional realizations for Beurling–Deny Dirichlet forms on `Lp ℝ 2 μ` and
Kigami finite Dirichlet forms on finite vertex sets.

## Main declarations

* `Analysis.unitCutoff`, `Analysis.abs_unitCutoff_sub_le`, `Analysis.sq_unitCutoff_sub_le`,
  `Analysis.lipschitzWith_unitCutoff`, `Analysis.isNormalContraction_unitCutoff`: unit-interval
  normal contraction API.
* `Analysis.IsBeurlingDenyDirichletForm`, `Analysis.IsBeurlingDenyDirichletForm.polarization`,
  `Analysis.IsBeurlingDenyDirichletForm.sq_le_mul`,
  `Analysis.IsBeurlingDenyDirichletForm.abs_le_sqrt_mul_sqrt`,
  `Analysis.IsBeurlingDenyDirichletForm.energyOne_nonneg`, `Analysis.IsWeakDirichletLaplacian`,
  `Analysis.IsWeakDirichletLaplacian.unique_of_dense`: Beurling–Deny Dirichlet forms and weak
  Laplacians on `MeasureTheory.Lp ℝ 2 μ`.
* `Analysis.IsKigamiFiniteDirichletForm`, `Analysis.IsKigamiFiniteDirichletForm.smul`,
  `Analysis.IsKigamiFiniteDirichletForm.add`, `Analysis.levelZeroEnergyBilin`,
  `Analysis.isKigamiFiniteDirichletForm_levelZeroEnergyBilin`, `Analysis.toCountL2DirichletForm`,
  `Analysis.isBeurlingDenyDirichletForm_toCountL2`: Kigami finite Dirichlet forms and bridges to
  `Analysis.IsDiscreteLaplacian` and `Lp ℝ 2 Measure.count`.
* `Analysis.twoPointEnergyBilin`, `Analysis.isKigamiFiniteDirichletForm_twoPointEnergyBilin`,
  `Analysis.not_isKigamiFiniteDirichletForm_zero`,
  `Analysis.not_isKigamiFiniteDirichletForm_neg_twoPoint`,
  `Analysis.isBeurlingDenyDirichletForm_twoPointCount`,
  `Analysis.not_isBeurlingDenyDirichletForm_neg_twoPointCount`,
  `Analysis.isWeakDirichletLaplacian_twoPointCount_zero`,
  `Analysis.not_isWeakDirichletLaplacian_twoPointCount_one`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PaperLib.Analysis
open scoped ENNReal InnerProductSpace

namespace Analysis

section UnitCutoff

/-- The unit-interval clamping contraction $T(x) = \min(\max(x, 0), 1)$ on $\mathbb{R}$. -/
def unitCutoff (x : ℝ) : ℝ := min (max x 0) 1

lemma unitCutoff_def (x : ℝ) : unitCutoff x = min (max x 0) 1 := rfl

@[simp, grind =] lemma unitCutoff_zero : unitCutoff 0 = 0 := by simp [unitCutoff_def]

@[simp, grind =] lemma unitCutoff_one : unitCutoff 1 = 1 := by simp [unitCutoff_def]

lemma unitCutoff_nonneg (x : ℝ) : 0 ≤ unitCutoff x := by simp [unitCutoff_def]

lemma unitCutoff_le_one (x : ℝ) : unitCutoff x ≤ 1 := min_le_right _ _

lemma unitCutoff_mem_Icc (x : ℝ) : unitCutoff x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨unitCutoff_nonneg x, unitCutoff_le_one x⟩

lemma unitCutoff_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : unitCutoff x = x := by
  rw [unitCutoff_def, max_eq_left hx.1, min_eq_left hx.2]

lemma unitCutoff_of_nonpos {x : ℝ} (hx : x ≤ 0) : unitCutoff x = 0 := by
  rw [unitCutoff_def, max_eq_right hx, min_eq_left zero_le_one]

lemma unitCutoff_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitCutoff x = 1 := by
  rw [unitCutoff_def, max_eq_left (zero_le_one.trans hx), min_eq_right hx]

@[simp, grind =] lemma unitCutoff_idem (x : ℝ) : unitCutoff (unitCutoff x) = unitCutoff x :=
  unitCutoff_of_mem_Icc (unitCutoff_mem_Icc x)

/-- The unit cutoff is a normal contraction in the sense of `ProbabilityTheory`. -/
theorem isNormalContraction_unitCutoff : ProbabilityTheory.IsNormalContraction unitCutoff :=
  ProbabilityTheory.isNormalContraction_unitClamp

/-- The unit cutoff is `1`-Lipschitz. -/
theorem lipschitzWith_unitCutoff : LipschitzWith 1 unitCutoff :=
  ((ProbabilityTheory.isNormalContraction_iff _).mp isNormalContraction_unitCutoff).2

/-- The unit cutoff contracts pairwise distances: `|unitCutoff x - unitCutoff y| ≤ |x - y|`. -/
theorem abs_unitCutoff_sub_le (x y : ℝ) : |unitCutoff x - unitCutoff y| ≤ |x - y| :=
  ((ProbabilityTheory.isNormalContraction_iff_abs_sub_le _).mp
    isNormalContraction_unitCutoff).2 x y

/-- The unit cutoff contracts squared increments. -/
theorem sq_unitCutoff_sub_le (x y : ℝ) : (unitCutoff x - unitCutoff y) ^ 2 ≤ (x - y) ^ 2 := by
  have h := abs_unitCutoff_sub_le x y
  nlinarith [sq_abs (unitCutoff x - unitCutoff y), sq_abs (x - y),
    abs_nonneg (unitCutoff x - unitCutoff y), abs_nonneg (x - y)]

/-- The unit cutoff is continuous. -/
theorem continuous_unitCutoff : Continuous unitCutoff := lipschitzWith_unitCutoff.continuous

/-- The unit cutoff is Borel measurable. -/
theorem measurable_unitCutoff : Measurable unitCutoff := continuous_unitCutoff.measurable

end UnitCutoff

private lemma bilin_polarization {M : Type*} [AddCommGroup M] [Module ℝ M]
    {E : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hsymm : ∀ u v : M, E u v = E v u) (u v : M) :
    E u v = (E (u + v) (u + v) - E (u - v) (u - v)) / 4 := by
  have hadd : E (u + v) (u + v) = E u u + 2 * E u v + E v v := by
    simp only [map_add, LinearMap.add_apply, hsymm v u]; ring
  have hsub : E (u - v) (u - v) = E u u - 2 * E u v + E v v := by
    simp only [map_sub, LinearMap.sub_apply, hsymm v u]; ring
  linarith

private lemma bilin_sq_le_mul {M : Type*} [AddCommGroup M] [Module ℝ M]
    {E : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} (hsymm : ∀ u v : M, E u v = E v u)
    (hnonneg : ∀ u : M, 0 ≤ E u u) (u v : M) : (E u v) ^ 2 ≤ E u u * E v v := by
  have hquad (t : ℝ) : 0 ≤ E u u + 2 * t * E u v + t ^ 2 * E v v := by
    have h0 := hnonneg (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm v u] at h0
    linarith
  by_cases hvv : E v v = 0
  · have hlin (t : ℝ) : 0 ≤ E u u + 2 * t * E u v := by simpa [hvv] using hquad t
    have huv : E u v = 0 := by
      by_contra hne
      have ht := hlin (-(E u u + 1) / (2 * E u v))
      have hcalc : 2 * (-(E u u + 1) / (2 * E u v)) * E u v = -(E u u + 1) := by
        field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    rw [huv, hvv]; norm_num
  · have hvv_pos : 0 < E v v := lt_of_le_of_ne (hnonneg v) (Ne.symm hvv)
    have hmin := hquad (-E u v / E v v)
    have hcalc : E u u + 2 * (-E u v / E v v) * E u v + (-E u v / E v v) ^ 2 * E v v =
        (E u u * E v v - (E u v) ^ 2) / E v v := by field_simp [hvv_pos.ne']; ring
    rw [hcalc] at hmin
    have hnum := mul_nonneg hmin hvv_pos.le
    rw [div_mul_cancel₀ _ hvv_pos.ne'] at hnum; linarith

section BeurlingDenyDirichletForm

variable {X : Type*} [MeasurableSpace X]

/-- A symmetric nonnegative closed Markov bilinear form `E` on a dense subspace `D` of
`MeasureTheory.Lp ℝ 2 μ`, i.e., a **Beurling–Deny Dirichlet form** on $L^2(X, \mu)$. -/
def IsBeurlingDenyDirichletForm (μ : Measure X)
    (D : Submodule ℝ (Lp ℝ 2 μ)) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) : Prop :=
  Dense (D : Set (Lp ℝ 2 μ)) ∧ (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
    (∀ s : ℕ → D,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
      ∃ u : D, Tendsto
        (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
        atTop (nhds 0)) ∧
    (∀ u : D, ∃ u_star : D,
      (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
      E u_star u_star ≤ E u u)

lemma isBeurlingDenyDirichletForm_def (μ : Measure X)
    (D : Submodule ℝ (Lp ℝ 2 μ)) (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    IsBeurlingDenyDirichletForm μ D E =
      (Dense (D : Set (Lp ℝ 2 μ)) ∧ (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
        (∀ s : ℕ → D,
          (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
          ∃ u : D, Tendsto
            (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
            atTop (nhds 0)) ∧
        (∀ u : D, ∃ u_star : D,
          (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
          E u_star u_star ≤ E u u)) := rfl

@[simp, grind =]
lemma isBeurlingDenyDirichletForm_iff {μ : Measure X}
    {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} :
    IsBeurlingDenyDirichletForm μ D E ↔
      Dense (D : Set (Lp ℝ 2 μ)) ∧ (∀ u v : D, E u v = E v u) ∧ (∀ u : D, 0 ≤ E u u) ∧
        (∀ s : ℕ → D,
          (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) →
          ∃ u : D, Tendsto
            (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
            atTop (nhds 0)) ∧
        (∀ u : D, ∃ u_star : D,
          (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
          E u_star u_star ≤ E u u) := Iff.rfl

lemma IsBeurlingDenyDirichletForm.dense {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) :
    Dense (D : Set (Lp ℝ 2 μ)) := hE.1

lemma IsBeurlingDenyDirichletForm.symm {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    E u v = E v u := hE.2.1 u v

lemma IsBeurlingDenyDirichletForm.nonneg {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    0 ≤ E u u := hE.2.2.1 u

lemma IsBeurlingDenyDirichletForm.complete {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (s : ℕ → D)
    (hs : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 + E (s m - s n) (s m - s n) < ε) :
    ∃ u : D, Tendsto
      (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 + E (s n - u) (s n - u))
      atTop (nhds 0) := hE.2.2.2.1 s hs

lemma IsBeurlingDenyDirichletForm.markov {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    ∃ u_star : D, (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
      E u_star u_star ≤ E u u := hE.2.2.2.2 u

/-- Polarization identity for a Beurling–Deny Dirichlet form. -/
theorem IsBeurlingDenyDirichletForm.polarization {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    E u v = (E (u + v) (u + v) - E (u - v) (u - v)) / 4 :=
  bilin_polarization hE.symm u v

/-- Cauchy–Schwarz inequality `(E u v) ^ 2 ≤ E u u * E v v` for a Beurling–Deny Dirichlet form. -/
theorem IsBeurlingDenyDirichletForm.sq_le_mul {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    (E u v) ^ 2 ≤ E u u * E v v :=
  bilin_sq_le_mul hE.symm hE.nonneg u v

/-- Square-root Cauchy–Schwarz bound `|E u v| ≤ √(E u u) * √(E v v)`. -/
theorem IsBeurlingDenyDirichletForm.abs_le_sqrt_mul_sqrt {μ : Measure X}
    {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    |E u v| ≤ Real.sqrt (E u u) * Real.sqrt (E v v) := by
  have hsq : |E u v| ^ 2 ≤ (Real.sqrt (E u u) * Real.sqrt (E v v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hE.nonneg u), Real.sq_sqrt (hE.nonneg v)]
    exact hE.sq_le_mul u v
  nlinarith [abs_nonneg (E u v), mul_nonneg (Real.sqrt_nonneg (E u u)) (Real.sqrt_nonneg (E v v))]

/-- The $\mathcal{E}_1$-energy squared `‖u‖² + E u u` is nonnegative. -/
theorem IsBeurlingDenyDirichletForm.energyOne_nonneg {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    0 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 + E u u :=
  add_nonneg (sq_nonneg _) (hE.nonneg u)

/-- Weak Dirichlet Laplacian relation: `f = Δ u` weakly on test submodule `D₀ ≤ D` if
`E u v = -⟪f, v⟫_{L²}` for all `v ∈ D₀`. -/
def IsWeakDirichletLaplacian (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (D₀ : Submodule ℝ D) (u : D) (f : Lp ℝ 2 μ) : Prop :=
  ∀ v : D₀, E u (v : D) = -inner ℝ f ((v : D) : Lp ℝ 2 μ)

lemma isWeakDirichletLaplacian_def (μ : Measure X) {D : Submodule ℝ (Lp ℝ 2 μ)}
    (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (D₀ : Submodule ℝ D) (u : D) (f : Lp ℝ 2 μ) :
    IsWeakDirichletLaplacian μ E D₀ u f =
      (∀ v : D₀, E u (v : D) = -inner ℝ f ((v : D) : Lp ℝ 2 μ)) := rfl

@[simp, grind =]
lemma isWeakDirichletLaplacian_iff {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {D₀ : Submodule ℝ D} {u : D} {f : Lp ℝ 2 μ} :
    IsWeakDirichletLaplacian μ E D₀ u f ↔
      ∀ v : D₀, E u (v : D) = -inner ℝ f ((v : D) : Lp ℝ 2 μ) := Iff.rfl

/-- Uniqueness of the weak Dirichlet Laplacian when the test domain `D₀` is dense in `Lp ℝ 2 μ`. -/
theorem IsWeakDirichletLaplacian.unique_of_dense {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} {D₀ : Submodule ℝ D} {u : D} {f₁ f₂ : Lp ℝ 2 μ}
    (hdense : Dense (((↑) : D → Lp ℝ 2 μ) '' (D₀ : Set D)))
    (hf₁ : IsWeakDirichletLaplacian μ E D₀ u f₁)
    (hf₂ : IsWeakDirichletLaplacian μ E D₀ u f₂) : f₁ = f₂ := by
  have hsub : (((↑) : D → Lp ℝ 2 μ) '' (D₀ : Set D)) ⊆
      {w : Lp ℝ 2 μ | inner ℝ (f₁ - f₂) w = 0} := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_ofPred_eq, inner_sub_left]; linarith [hf₁ ⟨v, hv⟩, hf₂ ⟨v, hv⟩]
  have hclosed : IsClosed {w : Lp ℝ 2 μ | inner ℝ (f₁ - f₂) w = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (closure_minimal hsub hclosed (hdense (f₁ - f₂))))

end BeurlingDenyDirichletForm

section KigamiFiniteDirichletForm

variable {V : Type*}

/-- A symmetric nonnegative Markov bilinear form `E` on `V → ℝ` whose null space consists
precisely of constant functions, i.e., a **Kigami finite Dirichlet form** on `V`. -/
def IsKigamiFiniteDirichletForm (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ u v : V → ℝ, E u v = E v u) ∧ (∀ u : V → ℝ, 0 ≤ E u u) ∧
    (∀ u : V → ℝ, E u u = 0 ↔ ∃ c : ℝ, u = Function.const V c) ∧
    (∀ u : V → ℝ, E (unitCutoff ∘ u) (unitCutoff ∘ u) ≤ E u u)

lemma isKigamiFiniteDirichletForm_def (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) :
    IsKigamiFiniteDirichletForm E =
      ((∀ u v : V → ℝ, E u v = E v u) ∧ (∀ u : V → ℝ, 0 ≤ E u u) ∧
        (∀ u : V → ℝ, E u u = 0 ↔ ∃ c : ℝ, u = Function.const V c) ∧
        (∀ u : V → ℝ, E (unitCutoff ∘ u) (unitCutoff ∘ u) ≤ E u u)) := rfl

@[simp, grind =]
lemma isKigamiFiniteDirichletForm_iff {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ} :
    IsKigamiFiniteDirichletForm E ↔
      (∀ u v : V → ℝ, E u v = E v u) ∧ (∀ u : V → ℝ, 0 ≤ E u u) ∧
        (∀ u : V → ℝ, E u u = 0 ↔ ∃ c : ℝ, u = Function.const V c) ∧
        (∀ u : V → ℝ, E (unitCutoff ∘ u) (unitCutoff ∘ u) ≤ E u u) := Iff.rfl

lemma IsKigamiFiniteDirichletForm.symm {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u v : V → ℝ) : E u v = E v u := hE.1 u v

lemma IsKigamiFiniteDirichletForm.nonneg {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u : V → ℝ) : 0 ≤ E u u := hE.2.1 u

lemma IsKigamiFiniteDirichletForm.eq_zero_iff {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u : V → ℝ) :
    E u u = 0 ↔ ∃ c : ℝ, u = Function.const V c := hE.2.2.1 u

lemma IsKigamiFiniteDirichletForm.markov {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u : V → ℝ) :
    E (unitCutoff ∘ u) (unitCutoff ∘ u) ≤ E u u := hE.2.2.2 u

/-- Polarization identity for a Kigami finite Dirichlet form. -/
theorem IsKigamiFiniteDirichletForm.polarization {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u v : V → ℝ) :
    E u v = (E (u + v) (u + v) - E (u - v) (u - v)) / 4 :=
  bilin_polarization hE.symm u v

/-- Cauchy–Schwarz inequality `(E u v) ^ 2 ≤ E u u * E v v` for a Kigami finite Dirichlet form. -/
theorem IsKigamiFiniteDirichletForm.sq_le_mul {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u v : V → ℝ) :
    (E u v) ^ 2 ≤ E u u * E v v :=
  bilin_sq_le_mul hE.symm hE.nonneg u v

/-- Constants lie in the left radical of a Kigami finite Dirichlet form. -/
theorem IsKigamiFiniteDirichletForm.E_const_left {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (c : ℝ) (v : V → ℝ) :
    E (Function.const V c) v = 0 := by
  have hsq := hE.sq_le_mul (Function.const V c) v
  rw [(hE.eq_zero_iff _).mpr ⟨c, rfl⟩, zero_mul] at hsq
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Constants lie in the right radical of a Kigami finite Dirichlet form. -/
theorem IsKigamiFiniteDirichletForm.E_const_right {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) (u : V → ℝ) (c : ℝ) :
    E u (Function.const V c) = 0 := by
  rw [hE.symm]; exact hE.E_const_left c u

/-- Positive scalar multiples of a Kigami finite Dirichlet form remain Kigami finite Dirichlet
forms. -/
theorem IsKigamiFiniteDirichletForm.smul {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) {c : ℝ} (hc : 0 < c) :
    IsKigamiFiniteDirichletForm (c • E) :=
  ⟨fun u v ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hE.symm u v],
   fun u ↦ mul_nonneg hc.le (hE.nonneg u),
   fun u ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or,
     hE.eq_zero_iff u],
   fun u ↦ mul_le_mul_of_nonneg_left (hE.markov u) hc.le⟩

/-- The sum of two Kigami finite Dirichlet forms is a Kigami finite Dirichlet form. -/
theorem IsKigamiFiniteDirichletForm.add {E₁ E₂ : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE₁ : IsKigamiFiniteDirichletForm E₁) (hE₂ : IsKigamiFiniteDirichletForm E₂) :
    IsKigamiFiniteDirichletForm (E₁ + E₂) :=
  ⟨fun u v ↦ by simp only [LinearMap.add_apply, hE₁.symm u v, hE₂.symm u v],
   fun u ↦ add_nonneg (hE₁.nonneg u) (hE₂.nonneg u),
   fun u ↦ by
     simp only [LinearMap.add_apply]
     rw [add_eq_zero_iff_of_nonneg (hE₁.nonneg u) (hE₂.nonneg u),
       hE₁.eq_zero_iff u, hE₂.eq_zero_iff u, and_self],
   fun u ↦ add_le_add (hE₁.markov u) (hE₂.markov u)⟩

/-- The bilinear level-0 energy form `(u, v) ↦ -∑_{p, q} D_{pq} u(p) v(q)` induced by a matrix
`D : Matrix V V ℝ`. -/
def levelZeroEnergyBilin [Fintype V] (D : Matrix V V ℝ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ -∑ p : V, ∑ q : V, D p q * u p * v q)
    (fun u₁ u₂ v ↦ by
      have h (p q : V) : D p q * (u₁ + u₂) p * v q = D p q * u₁ p * v q + D p q * u₂ p * v q := by
        simp only [Pi.add_apply]; ring
      simp_rw [h, Finset.sum_add_distrib, neg_add])
    (fun c u v ↦ by
      have h (p q : V) : D p q * (c • u) p * v q = c * (D p q * u p * v q) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [h, ← Finset.mul_sum, smul_eq_mul, mul_neg])
    (fun u v₁ v₂ ↦ by
      have h (p q : V) : D p q * u p * (v₁ + v₂) q = D p q * u p * v₁ q + D p q * u p * v₂ q := by
        simp only [Pi.add_apply]; ring
      simp_rw [h, Finset.sum_add_distrib, neg_add])
    (fun c u v ↦ by
      have h (p q : V) : D p q * u p * (c • v) q = c * (D p q * u p * v q) := by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [h, ← Finset.mul_sum, smul_eq_mul, mul_neg])

lemma levelZeroEnergyBilin_def [Fintype V] (D : Matrix V V ℝ) (u v : V → ℝ) :
    levelZeroEnergyBilin D u v = -∑ p : V, ∑ q : V, D p q * u p * v q := rfl

@[simp, grind =] lemma levelZeroEnergyBilin_apply [Fintype V] (D : Matrix V V ℝ) (u v : V → ℝ) :
    levelZeroEnergyBilin D u v = -∑ p : V, ∑ q : V, D p q * u p * v q := rfl

lemma levelZeroEnergyBilin_self [Fintype V] (D : Matrix V V ℝ) (u : V → ℝ) :
    levelZeroEnergyBilin D u u = levelZeroEnergy D u := by
  rw [levelZeroEnergyBilin_def, levelZeroEnergy_def]

/-- Every discrete Laplacian `D` induces a Kigami finite Dirichlet form `levelZeroEnergyBilin D`. -/
theorem isKigamiFiniteDirichletForm_levelZeroEnergyBilin [Fintype V] {D : Matrix V V ℝ}
    (hD : IsDiscreteLaplacian D) : IsKigamiFiniteDirichletForm (levelZeroEnergyBilin D) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · simp only [levelZeroEnergyBilin_apply]; rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hsymm : D q p = D p q := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hD.isSymm p) q
    rw [hsymm]; ring
  · rw [levelZeroEnergyBilin_self]; exact levelZeroEnergy_nonneg hD u
  · rw [levelZeroEnergyBilin_self]; exact levelZeroEnergy_eq_zero_iff hD u
  · rw [levelZeroEnergyBilin_self, levelZeroEnergyBilin_self,
      levelZeroEnergy_eq_half_sum_sq hD, levelZeroEnergy_eq_half_sum_sq hD]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_)
      (by norm_num)
    by_cases hpq : p = q
    · subst hpq; simp
    · exact mul_le_mul_of_nonneg_left (sq_unitCutoff_sub_le (u p) (u q)) (hD.offDiag_nonneg hpq)

section FiniteCountBridge

/-- Transfer a bilinear form `E` on `V → ℝ` to the full domain
`⊤ : Submodule ℝ (Lp ℝ 2 Measure.count)`. -/
noncomputable def toCountL2DirichletForm [MeasurableSpace V] (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) :
    (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure V))) →ₗ[ℝ]
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure V))) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ E (fun x ↦ (u : Lp ℝ 2 Measure.count) x) (fun x ↦ (v : Lp ℝ 2 Measure.count) x))
    (fun u₁ u₂ _ ↦ by
      have h : (fun x ↦ (u₁.val + u₂.val : Lp ℝ 2 (Measure.count : Measure V)) x) =
          (fun x ↦ u₁.val x) + (fun x ↦ u₂.val x) :=
        funext fun x ↦ (Measure.ae_count_iff.mp (Lp.coeFn_add u₁.val u₂.val)) x
      change E (fun x ↦ (u₁.val + u₂.val) x) _ = _; rw [h, map_add, LinearMap.add_apply])
    (fun c u _ ↦ by
      have h : (fun x ↦ (c • u.val : Lp ℝ 2 (Measure.count : Measure V)) x) =
          c • (fun x ↦ u.val x) :=
        funext fun x ↦ (Measure.ae_count_iff.mp (Lp.coeFn_smul c u.val)) x
      change E (fun x ↦ (c • u.val) x) _ = _; rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ v₁ v₂ ↦ by
      have h : (fun x ↦ (v₁.val + v₂.val : Lp ℝ 2 (Measure.count : Measure V)) x) =
          (fun x ↦ v₁.val x) + (fun x ↦ v₂.val x) :=
        funext fun x ↦ (Measure.ae_count_iff.mp (Lp.coeFn_add v₁.val v₂.val)) x
      change E _ (fun x ↦ (v₁.val + v₂.val) x) = _; rw [h, map_add])
    (fun c _ v ↦ by
      have h : (fun x ↦ (c • v.val : Lp ℝ 2 (Measure.count : Measure V)) x) =
          c • (fun x ↦ v.val x) :=
        funext fun x ↦ (Measure.ae_count_iff.mp (Lp.coeFn_smul c v.val)) x
      change E _ (fun x ↦ (c • v.val) x) = _; rw [h, map_smul, smul_eq_mul])

lemma toCountL2DirichletForm_def [MeasurableSpace V] (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (u v : (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure V)))) :
    toCountL2DirichletForm E u v = E (fun x ↦ (u : Lp ℝ 2 Measure.count) x)
      (fun x ↦ (v : Lp ℝ 2 Measure.count) x) := rfl

@[simp, grind =]
lemma toCountL2DirichletForm_apply [MeasurableSpace V] (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (u v : (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure V)))) :
    toCountL2DirichletForm E u v = E (fun x ↦ (u : Lp ℝ 2 Measure.count) x)
      (fun x ↦ (v : Lp ℝ 2 Measure.count) x) := rfl

private lemma memLp_count_of_finite [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (f : V → ℝ) : MemLp f 2 (Measure.count : Measure V) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private lemma eval_toLp_count [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (f : V → ℝ) :
    (fun x ↦ ((memLp_count_of_finite f).toLp f : Lp ℝ 2 (Measure.count : Measure V)) x) = f :=
  funext fun x ↦ (Measure.ae_count_iff.mp ((memLp_count_of_finite f).coeFn_toLp)) x

private lemma norm_le_of_countLp [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (u : Lp ℝ 2 (Measure.count : Measure V)) (x : V) : |u x| ≤ ‖u‖ := by
  let _ : Fintype V := Fintype.ofFinite V
  have hnorm : ‖u‖ ^ 2 = ∑ y : V, (u y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_count]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hsq : (u x) ^ 2 ≤ ‖u‖ ^ 2 := hnorm ▸ Finset.single_le_sum
    (f := fun y : V ↦ (u y) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
  nlinarith [sq_abs (u x), abs_nonneg (u x), norm_nonneg u]

private lemma exists_bound_bilin_of_finite [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ C ≥ 0, ∀ u : Lp ℝ 2 (Measure.count : Measure V),
      |E (fun x ↦ u x) (fun x ↦ u x)| ≤ C * ‖u‖ ^ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V → (V → ℝ) := fun i j ↦ if j = i then (1 : ℝ) else 0
  let C : ℝ := ∑ i : V, ∑ j : V, |E (e i) (e j)|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun u ↦ ?_⟩
  have hdecomp : (fun x : V ↦ u x) = ∑ i : V, (u i) • e i := by ext j; simp [e]
  have hexpand : E (fun x ↦ u x) (fun x ↦ u x) = ∑ i : V, ∑ j : V, u i * u j * E (e i) (e j) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand]
  calc |∑ i : V, ∑ j : V, u i * u j * E (e i) (e j)|
      ≤ ∑ i : V, ∑ j : V, |u i * u j * E (e i) (e j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : V, ∑ j : V, ‖u‖ ^ 2 * |E (e i) (e j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [sq]; exact mul_le_mul (norm_le_of_countLp u i) (norm_le_of_countLp u j)
            (abs_nonneg _) (norm_nonneg _)
    _ = C * ‖u‖ ^ 2 := by simp_rw [← Finset.mul_sum]; ring

/-- Any symmetric nonnegative Markov bilinear form on a finite discrete space induces a
Beurling–Deny Dirichlet form on `Lp ℝ 2 Measure.count` with full domain `⊤`. -/
theorem isBeurlingDenyDirichletForm_toCountL2 [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hsymm : ∀ u v : V → ℝ, E u v = E v u) (hnonneg : ∀ u : V → ℝ, 0 ≤ E u u)
    (hmarkov : ∀ u : V → ℝ, E (unitCutoff ∘ u) (unitCutoff ∘ u) ≤ E u u) :
    IsBeurlingDenyDirichletForm (Measure.count : Measure V)
      (⊤ : Submodule ℝ (Lp ℝ 2 Measure.count)) (toCountL2DirichletForm E) := by
  refine ⟨by simp, fun u v ↦ hsymm _ _, fun u ↦ hnonneg _, fun s hs ↦ ?_, fun u ↦ ?_⟩
  · have hcauchy : CauchySeq (fun n ↦ (s n).val) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hEnn : 0 ≤ toCountL2DirichletForm E (s m - s n) (s m - s n) := hnonneg _
      rw [dist_eq_norm]; nlinarith [hN m hm n hn, norm_nonneg ((s m).val - (s n).val)]
    obtain ⟨uLp, huLp⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨⟨uLp, Submodule.mem_top⟩, ?_⟩
    obtain ⟨C, _, hbound⟩ := exists_bound_bilin_of_finite E
    have hnorm0 : Tendsto (fun n ↦ ‖(s n).val - uLp‖) atTop (nhds 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp huLp
    have hupper : Tendsto (fun n ↦ (1 + C) * ‖(s n).val - uLp‖ ^ 2) atTop (nhds 0) := by
      simpa using (hnorm0.pow 2).const_mul (1 + C)
    refine squeeze_zero (fun _ ↦ add_nonneg (sq_nonneg _) (hnonneg _)) (fun n ↦ ?_) hupper
    have hEn := (le_abs_self _).trans (hbound ((s n).val - uLp))
    change toCountL2DirichletForm E (s n - ⟨uLp, Submodule.mem_top⟩)
      (s n - ⟨uLp, Submodule.mem_top⟩) ≤ _ at hEn
    linarith
  · let f : V → ℝ := unitCutoff ∘ (fun x ↦ u.val x)
    let uStarLp : Lp ℝ 2 (Measure.count : Measure V) := (memLp_count_of_finite f).toLp f
    refine ⟨⟨uStarLp, Submodule.mem_top⟩, (memLp_count_of_finite f).coeFn_toLp, ?_⟩
    change E (fun x ↦ uStarLp x) (fun x ↦ uStarLp x) ≤ E (fun x ↦ u.val x) (fun x ↦ u.val x)
    rw [eval_toLp_count f]; exact hmarkov (fun x ↦ u.val x)

/-- Every Kigami finite Dirichlet form on a finite discrete space induces a Beurling–Deny Dirichlet
form on `Lp ℝ 2 Measure.count` with full domain `⊤`. -/
theorem IsKigamiFiniteDirichletForm.toBeurlingDeny [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {E : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ}
    (hE : IsKigamiFiniteDirichletForm E) :
    IsBeurlingDenyDirichletForm (Measure.count : Measure V)
      (⊤ : Submodule ℝ (Lp ℝ 2 Measure.count)) (toCountL2DirichletForm E) :=
  isBeurlingDenyDirichletForm_toCountL2 hE.symm hE.nonneg hE.markov

end FiniteCountBridge
end KigamiFiniteDirichletForm

section Witnesses

/-- Standard two-point Dirichlet energy form `(u 1 - u 0) * (v 1 - v 0)` on `Fin 2`. -/
def twoPointEnergyBilin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (u 1 - u 0) * (v 1 - v 0))
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma twoPointEnergyBilin_def (u v : Fin 2 → ℝ) :
    twoPointEnergyBilin u v = (u 1 - u 0) * (v 1 - v 0) := rfl

@[simp, grind =] lemma twoPointEnergyBilin_apply (u v : Fin 2 → ℝ) :
    twoPointEnergyBilin u v = (u 1 - u 0) * (v 1 - v 0) := rfl

lemma twoPointEnergyBilin_eq_levelZeroEnergyBilin :
    twoPointEnergyBilin = levelZeroEnergyBilin twoPointLaplacian := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  simp only [twoPointEnergyBilin_apply, levelZeroEnergyBilin_apply, Fin.sum_univ_two,
    twoPointLaplacian_apply]; norm_num; ring

/-- Positive witness for `IsKigamiFiniteDirichletForm` on `[Nontrivial]` `Fin 2`. -/
theorem isKigamiFiniteDirichletForm_twoPointEnergyBilin :
    IsKigamiFiniteDirichletForm twoPointEnergyBilin :=
  twoPointEnergyBilin_eq_levelZeroEnergyBilin ▸
    isKigamiFiniteDirichletForm_levelZeroEnergyBilin isDiscreteLaplacian_twoPoint

/-- Negative witness for `IsKigamiFiniteDirichletForm` on `Fin 2`: `0` fails nullspace axiom. -/
theorem not_isKigamiFiniteDirichletForm_zero :
    ¬ IsKigamiFiniteDirichletForm (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ) := by
  intro h
  obtain ⟨c, hc⟩ := (h.eq_zero_iff (fun i : Fin 2 ↦ (i : ℝ))).mp rfl
  linarith [show (0 : ℝ) = c by simpa using congr_fun hc 0,
    show (1 : ℝ) = c by simpa using congr_fun hc 1]

/-- Negative witness for `IsKigamiFiniteDirichletForm` on `Fin 2`: `-twoPointEnergyBilin`. -/
theorem not_isKigamiFiniteDirichletForm_neg_twoPoint :
    ¬ IsKigamiFiniteDirichletForm (-twoPointEnergyBilin) := by
  intro h
  have hnn := h.nonneg (fun i : Fin 2 ↦ (i : ℝ))
  simp only [LinearMap.neg_apply, twoPointEnergyBilin_apply, Fin.val_one, Nat.cast_one,
    Fin.val_zero, Nat.cast_zero] at hnn; norm_num at hnn

/-- Positive witness for `IsBeurlingDenyDirichletForm` on `Fin 2` with counting measure. -/
theorem isBeurlingDenyDirichletForm_twoPointCount :
    IsBeurlingDenyDirichletForm (Measure.count : Measure (Fin 2))
      (⊤ : Submodule ℝ (Lp ℝ 2 Measure.count)) (toCountL2DirichletForm twoPointEnergyBilin) :=
  isKigamiFiniteDirichletForm_twoPointEnergyBilin.toBeurlingDeny

/-- Negative witness for `IsBeurlingDenyDirichletForm` on `Fin 2` with counting measure. -/
theorem not_isBeurlingDenyDirichletForm_neg_twoPointCount :
    ¬ IsBeurlingDenyDirichletForm (Measure.count : Measure (Fin 2))
      (⊤ : Submodule ℝ (Lp ℝ 2 Measure.count)) (-toCountL2DirichletForm twoPointEnergyBilin) := by
  intro h
  let g : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let u : (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) :=
    ⟨(memLp_count_of_finite g).toLp g, Submodule.mem_top⟩
  have hnn := h.nonneg u
  have hu : (fun x ↦ u.val x) = g := eval_toLp_count g
  simp only [LinearMap.neg_apply, toCountL2DirichletForm_apply, hu, twoPointEnergyBilin_apply,
    g, Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at hnn; norm_num at hnn

/-- Positive witness for `IsWeakDirichletLaplacian` on `Fin 2` with counting measure: `Δ 0 = 0`. -/
theorem isWeakDirichletLaplacian_twoPointCount_zero :
    IsWeakDirichletLaplacian (Measure.count : Measure (Fin 2))
      (toCountL2DirichletForm twoPointEnergyBilin) ⊤ 0 0 := fun _ ↦ by simp

/-- Negative witness for `IsWeakDirichletLaplacian` on `Fin 2` with counting measure:
the nonzero constant `1` is not the weak Dirichlet Laplacian of `0`. -/
theorem not_isWeakDirichletLaplacian_twoPointCount_one :
    ¬ IsWeakDirichletLaplacian (Measure.count : Measure (Fin 2))
      (toCountL2DirichletForm twoPointEnergyBilin) ⊤ 0
      ((memLp_const (1 : ℝ)).toLp (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  intro h
  let f : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
    (memLp_const (1 : ℝ)).toLp (fun _ : Fin 2 ↦ (1 : ℝ))
  have hv := h ⟨⟨f, Submodule.mem_top⟩, Submodule.mem_top⟩
  have hinner : inner ℝ f f = (2 : ℝ) := by
    rw [L2.inner_def, integral_count]
    have hf : ∀ x : Fin 2, f x = 1 := fun x ↦
      (Measure.ae_count_iff.mp ((memLp_const (1 : ℝ)).coeFn_toLp)) x
    simp [hf]
  simp only [map_zero, LinearMap.zero_apply] at hv
  change (0 : ℝ) = -inner ℝ f f at hv; linarith

end Witnesses
end Analysis
