module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weighted Chebyshev Norms, Existence, and General Uniqueness

This submodule defines the real and complex weighted supremum norms (`Polynomial.weightedSupNorm`,
`Polynomial.complexWeightedSupNorm`), the corresponding weighted Chebyshev constants
(`Polynomial.weightedChebyshevNorm`, `Polynomial.complexWeightedChebyshevNorm`), and proves compact
existence, `n`-node uniqueness, and conjugate-symmetrization estimates.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

section Helpers

/-- Monic degree-`n` polynomial constructed from its lower `n` coefficients `a`. -/
protected noncomputable def polyOfCoeffs {𝕜 : Type*} [Semiring 𝕜] (n : ℕ)
    (a : Fin n → 𝕜) : 𝕜[X] :=
  X ^ n + ∑ k : Fin n, C (a k) * X ^ (k : ℕ)

protected lemma bddAbove_weightedSupNorm {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (p : ℝ[X]) :
    BddAbove ((fun x ↦ |w x * p.eval x|) '' K) :=
  (hK.image_of_continuousOn (hw.mul p.continuous.continuousOn).abs).bddAbove

protected lemma bddAbove_complexWeightedSupNorm {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw : ContinuousOn w E) (P : ℂ[X]) :
    BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' E) :=
  (hE.image_of_continuousOn (hw.abs.mul P.continuous.norm.continuousOn)).bddAbove

protected lemma exists_margin_on_diff {𝕜 : Type*} [TopologicalSpace 𝕜] [T2Space 𝕜]
    {K : Set 𝕜} (hK : IsCompact K) {f φ : 𝕜 → ℝ} (hf : ContinuousOn f K)
    (hφ : ContinuousOn φ K) {M : ℝ} (c : ℝ) (hf_le : ∀ z ∈ K, f z ≤ M)
    (hcrit : ∀ z ∈ K, f z = M → φ z < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, c ≤ φ z → f z ≤ M - η := by
  let S : Set 𝕜 := K ∩ φ ⁻¹' Ici c
  have hS : IsCompact S := hK.of_isClosed_subset
    (hφ.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  rcases S.eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, one_pos, fun z hz hφz ↦ False.elim ((hemp ▸ notMem_empty z) ⟨hz, hφz⟩)⟩
  · obtain ⟨z₁, hz₁, hmax⟩ := hS.exists_isMaxOn hne (hf.mono inter_subset_left)
    have hlt : f z₁ < M :=
      lt_of_le_of_ne (hf_le z₁ hz₁.1) fun heq ↦ (hcrit z₁ hz₁.1 heq).not_ge hz₁.2
    exact ⟨M - f z₁, sub_pos.mpr hlt, fun z hz hφz ↦ by
      have hle : f z ≤ f z₁ := hmax ⟨hz, hφz⟩; linarith⟩

/-- Unified weighted supremum norm of a polynomial over `ℝ` or `ℂ`. -/
protected noncomputable def genSup {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜)
    (P : 𝕜[X]) : ℝ := sSup ((fun z ↦ |w z| * ‖P.eval z‖) '' K)

protected theorem genSup_def {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜) (P : 𝕜[X]) :
    Polynomial.genSup w K P = sSup ((fun z ↦ |w z| * ‖P.eval z‖) '' K) := rfl

/-- Unified weighted Chebyshev constant over `ℝ` or `ℂ`. -/
protected noncomputable def genCheb {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜)
    (n : ℕ) : ℝ :=
  sInf ((fun P : 𝕜[X] ↦ Polynomial.genSup w K P) ''
    { P : 𝕜[X] | P.Monic ∧ P.natDegree = n })

protected theorem genCheb_def {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜) (n : ℕ) :
    Polynomial.genCheb w K n =
      sInf ((fun P : 𝕜[X] ↦ Polynomial.genSup w K P) ''
        { P : 𝕜[X] | P.Monic ∧ P.natDegree = n }) := rfl

private lemma monic_natDegree_image_nonempty {R : Type*} [Ring R] [Nontrivial R]
    (f : R[X] → ℝ) (n : ℕ) : (f '' { P : R[X] | P.Monic ∧ P.natDegree = n }).Nonempty :=
  ⟨f (X ^ n), ⟨X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩⟩

private lemma bddAbove_genSup {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) (P : 𝕜[X]) :
    BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' K) :=
  (hK.image_of_continuousOn (hw.abs.mul P.continuous.norm.continuousOn)).bddAbove

private lemma bddAbove_genSup_neg {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    {P : 𝕜[X]} (h : BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' K)) :
    BddAbove ((fun z ↦ |w z| * ‖(-P).eval z‖) '' K) := by
  simpa only [eval_neg, norm_neg] using h

private lemma genSup_nonneg {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜)
    (P : 𝕜[X]) : 0 ≤ Polynomial.genSup w K P :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

private lemma genSup_neg {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜)
    (P : 𝕜[X]) : Polynomial.genSup w K (-P) = Polynomial.genSup w K P := by
  simp only [Polynomial.genSup, eval_neg, norm_neg]

private lemma le_genSup {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {P : 𝕜[X]}
    (hbdd : BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' K)) {z : 𝕜} (hz : z ∈ K) :
    |w z| * ‖P.eval z‖ ≤ Polynomial.genSup w K P := le_csSup hbdd ⟨z, hz, rfl⟩

private lemma le_genSup_of_cont {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) (P : 𝕜[X]) {z : 𝕜} (hz : z ∈ K) :
    |w z| * ‖P.eval z‖ ≤ Polynomial.genSup w K P := le_genSup (bddAbove_genSup hK hw P) hz

private lemma genSup_le {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {P : 𝕜[X]}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ K, |w z| * ‖P.eval z‖ ≤ M) :
    Polynomial.genSup w K P ≤ M :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hM

private lemma exists_mem_genSup_eq {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hne : K.Nonempty) (hw : ContinuousOn w K) (P : 𝕜[X]) :
    ∃ z ∈ K, Polynomial.genSup w K P = |w z| * ‖P.eval z‖ := by
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne (hw.abs.mul P.continuous.norm.continuousOn)
  exact ⟨z, hz, le_antisymm
    (genSup_le (le_trans (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hmax hne.some_mem))
      fun u hu ↦ hmax hu)
    (le_genSup_of_cont hK hw P hz)⟩

private lemma sSup_image_abs_mul (c : ℝ) {α : Type*} (f : α → ℝ) (K : Set α) :
    sSup ((fun x ↦ |c| * |f x|) '' K) = |c| * sSup ((fun x ↦ |f x|) '' K) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases K.eq_empty_or_nonempty with rfl | hne <;> simp [*]
  · rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]; congr 1; ext y
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨|f x|, ⟨x, hx, rfl⟩, heq⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ ⟨x, hx, heq⟩⟩

private lemma genSup_const_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (w : 𝕜 → ℝ)
    (K : Set 𝕜) (P : 𝕜[X]) :
    Polynomial.genSup (fun z ↦ c * w z) K P = |c| * Polynomial.genSup w K P := by
  simp only [Polynomial.genSup, abs_mul, mul_assoc]
  rw [show (fun z ↦ |c| * (|w z| * ‖P.eval z‖)) = fun z ↦ |c| * |w z * ‖P.eval z‖| by
    ext z; rw [abs_mul, abs_norm]]
  rw [sSup_image_abs_mul]; simp only [abs_mul, abs_norm]

private lemma genSup_add_le_bdd {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (P Q : 𝕜[X]) (hP : BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' K))
    (hQ : BddAbove ((fun z ↦ |w z| * ‖Q.eval z‖) '' K)) :
    Polynomial.genSup w K (P + Q) ≤ Polynomial.genSup w K P + Polynomial.genSup w K Q := by
  refine genSup_le (add_nonneg (genSup_nonneg w K P) (genSup_nonneg w K Q)) fun z hz ↦ ?_
  calc |w z| * ‖(P + Q).eval z‖ ≤ |w z| * (‖P.eval z‖ + ‖Q.eval z‖) := by
          rw [eval_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ = |w z| * ‖P.eval z‖ + |w z| * ‖Q.eval z‖ := mul_add _ _ _
    _ ≤ Polynomial.genSup w K P + Polynomial.genSup w K Q :=
        add_le_add (le_genSup hP hz) (le_genSup hQ hz)

private lemma abs_genSup_sub_le_bdd {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (P Q : 𝕜[X]) (hP : BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' K))
    (hQ : BddAbove ((fun z ↦ |w z| * ‖Q.eval z‖) '' K)) :
    |Polynomial.genSup w K P - Polynomial.genSup w K Q| ≤ Polynomial.genSup w K (P - Q) := by
  have hsub : BddAbove ((fun z ↦ |w z| * ‖(P - Q).eval z‖) '' K) := by
    obtain ⟨Mp, hMp⟩ := hP; obtain ⟨Mq, hMq⟩ := hQ
    refine ⟨max Mp 0 + max Mq 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [eval_sub]
    have hp1 : |w z| * ‖P.eval z‖ ≤ max Mp 0 := (hMp ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    have hq1 : |w z| * ‖Q.eval z‖ ≤ max Mq 0 := (hMq ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans
      ((mul_add _ _ _).trans_le (add_le_add hp1 hq1))
  have h1 : Polynomial.genSup w K P ≤
      Polynomial.genSup w K Q + Polynomial.genSup w K (P - Q) := by
    simpa only [add_sub_cancel] using genSup_add_le_bdd Q (P - Q) hQ hsub
  have h2 : Polynomial.genSup w K Q ≤
      Polynomial.genSup w K P + Polynomial.genSup w K (P - Q) := by
    have hPQ : Q = P + -(P - Q) := by ring
    have h2' := genSup_add_le_bdd P (-(P - Q)) hP (bddAbove_genSup_neg hsub)
    rwa [← hPQ, genSup_neg] at h2'
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma genCheb_nonneg {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜) (n : ℕ) :
    0 ≤ Polynomial.genCheb w K n :=
  le_csInf (monic_natDegree_image_nonempty _ n)
    (by rintro _ ⟨_, _, rfl⟩; exact genSup_nonneg w K _)

private lemma genCheb_le {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {n : ℕ}
    {P : 𝕜[X]} (hP : P.Monic) (hdeg : P.natDegree = n) :
    Polynomial.genCheb w K n ≤ Polynomial.genSup w K P :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact genSup_nonneg w K _⟩ ⟨P, ⟨hP, hdeg⟩, rfl⟩

private lemma le_genCheb {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {n : ℕ}
    {m : ℝ} (h : ∀ P : 𝕜[X], P.Monic → P.natDegree = n → m ≤ Polynomial.genSup w K P) :
    m ≤ Polynomial.genCheb w K n :=
  le_csInf (monic_natDegree_image_nonempty _ n)
    (by rintro _ ⟨P, ⟨hP, hdeg⟩, rfl⟩; exact h P hP hdeg)

private lemma genCheb_const_mul {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (w : 𝕜 → ℝ)
    (K : Set 𝕜) (n : ℕ) :
    Polynomial.genCheb (fun z ↦ c * w z) K n = |c| * Polynomial.genCheb w K n := by
  have hle_mul : ∀ (a : ℝ) (u : 𝕜 → ℝ),
      Polynomial.genCheb (fun z ↦ a * u z) K n ≤ |a| * Polynomial.genCheb u K n := by
    intro a u
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_mul, abs_zero]
      exact (genCheb_le (monic_X_pow n) (natDegree_X_pow n)).trans
        (genSup_le le_rfl fun _ _ ↦ by simp)
    · have hapos : 0 < |a| := abs_pos.mpr ha
      have hdiv : Polynomial.genCheb (fun z ↦ a * u z) K n / |a| ≤ Polynomial.genCheb u K n :=
        le_genCheb fun P hP hd ↦ (div_le_iff₀ hapos).mpr
          (by rw [mul_comm, ← genSup_const_mul]; exact genCheb_le hP hd)
      have hmul : Polynomial.genCheb (fun z ↦ a * u z) K n ≤ Polynomial.genCheb u K n * |a| :=
        (div_le_iff₀ hapos).mp hdiv
      rwa [mul_comm]
  refine le_antisymm (hle_mul c w) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [genCheb_nonneg]
  · have h2 := hle_mul c⁻¹ (fun z ↦ c * w z)
    have heq : (fun z ↦ c⁻¹ * (c * w z)) = w := by
      ext z; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [heq, abs_inv] at h2
    have hmul : |c| * Polynomial.genCheb w K n ≤
        |c| * (|c|⁻¹ * Polynomial.genCheb (fun z ↦ c * w z) K n) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul] at hmul

end Helpers

/-! ### 1. Real Weighted Uniform Norm and Weighted Chebyshev Constant -/

section RealWeightedNorm

/-- The weighted uniform supremum norm `sup_{x ∈ K} |w(x) * p(x)|` of a real polynomial `p` on
`K : Set ℝ` with weight `w : ℝ → ℝ`. -/
noncomputable def weightedSupNorm (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x ↦ |w x * p.eval x|) '' K)

theorem weightedSupNorm_def (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm w K p = sSup ((fun x ↦ |w x * p.eval x|) '' K) := rfl

private lemma weightedSupNorm_eq_genSup (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm w K p = Polynomial.genSup w K p := by
  simp only [weightedSupNorm_def, Polynomial.genSup, Real.norm_eq_abs, abs_mul]

@[simp, grind =]
theorem weightedSupNorm_empty (w : ℝ → ℝ) (p : ℝ[X]) : weightedSupNorm w ∅ p = 0 := by
  simp [weightedSupNorm_def]

@[simp, grind =]
theorem weightedSupNorm_zero_weight (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm (fun _ ↦ 0) K p = 0 := by
  rw [weightedSupNorm_def]; rcases K.eq_empty_or_nonempty with rfl | hne <;> simp [*]

@[simp, grind =]
theorem weightedSupNorm_zero_poly (w : ℝ → ℝ) (K : Set ℝ) : weightedSupNorm w K 0 = 0 := by
  rw [weightedSupNorm_def]; rcases K.eq_empty_or_nonempty with rfl | hne <;> simp [*]

@[simp, grind =]
theorem weightedSupNorm_neg (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm w K (-p) = weightedSupNorm w K p := by
  simp only [weightedSupNorm_def, eval_neg, mul_neg, abs_neg]

theorem weightedSupNorm_nonneg (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    0 ≤ weightedSupNorm w K p :=
  weightedSupNorm_eq_genSup w K p ▸ genSup_nonneg w K p

theorem le_weightedSupNorm {w : ℝ → ℝ} {K : Set ℝ} {p : ℝ[X]}
    (hbdd : BddAbove ((fun x ↦ |w x * p.eval x|) '' K)) {x : ℝ} (hx : x ∈ K) :
    |w x * p.eval x| ≤ weightedSupNorm w K p := le_csSup hbdd ⟨x, hx, rfl⟩

theorem le_weightedSupNorm_of_continuousOn {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (p : ℝ[X]) {x : ℝ} (hx : x ∈ K) :
    |w x * p.eval x| ≤ weightedSupNorm w K p :=
  le_weightedSupNorm (Polynomial.bddAbove_weightedSupNorm hK hw p) hx

theorem weightedSupNorm_le {w : ℝ → ℝ} {K : Set ℝ} {p : ℝ[X]} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ K, |w x * p.eval x| ≤ M) : weightedSupNorm w K p ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hM

theorem weightedSupNorm_le_of_nonempty {w : ℝ → ℝ} {K : Set ℝ} (hK : K.Nonempty)
    {p : ℝ[X]} {M : ℝ} (h : ∀ x ∈ K, |w x * p.eval x| ≤ M) : weightedSupNorm w K p ≤ M :=
  weightedSupNorm_le ((abs_nonneg _).trans (h hK.some hK.some_mem)) h

theorem exists_mem_weightedSupNorm_eq {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hw : ContinuousOn w K) (p : ℝ[X]) :
    ∃ x ∈ K, weightedSupNorm w K p = |w x * p.eval x| := by
  simpa [weightedSupNorm_eq_genSup, Real.norm_eq_abs, abs_mul] using
    exists_mem_genSup_eq hK hne hw p

theorem weightedSupNorm_smul (w : ℝ → ℝ) (K : Set ℝ) (c : ℝ) (p : ℝ[X]) :
    weightedSupNorm w K (c • p) = |c| * weightedSupNorm w K p := by
  simp only [weightedSupNorm_def, eval_smul, smul_eq_mul]
  rw [show (fun x ↦ |w x * (c * p.eval x)|) = fun x ↦ |c| * |w x * p.eval x| by
    ext x; rw [← abs_mul]; ring_nf]
  exact sSup_image_abs_mul c (fun x ↦ w x * p.eval x) K

theorem weightedSupNorm_const_mul (c : ℝ) (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm (fun x ↦ c * w x) K p = |c| * weightedSupNorm w K p := by
  simpa only [weightedSupNorm_eq_genSup] using genSup_const_mul c w K p

theorem weightedSupNorm_add_le {w : ℝ → ℝ} {K : Set ℝ} (p q : ℝ[X])
    (hp : BddAbove ((fun x ↦ |w x * p.eval x|) '' K))
    (hq : BddAbove ((fun x ↦ |w x * q.eval x|) '' K)) :
    weightedSupNorm w K (p + q) ≤ weightedSupNorm w K p + weightedSupNorm w K q := by
  simpa only [weightedSupNorm_eq_genSup] using genSup_add_le_bdd p q
    (by simpa [Real.norm_eq_abs, abs_mul] using hp)
    (by simpa [Real.norm_eq_abs, abs_mul] using hq)

theorem abs_weightedSupNorm_sub_le {w : ℝ → ℝ} {K : Set ℝ} (p q : ℝ[X])
    (hp : BddAbove ((fun x ↦ |w x * p.eval x|) '' K))
    (hq : BddAbove ((fun x ↦ |w x * q.eval x|) '' K)) :
    |weightedSupNorm w K p - weightedSupNorm w K q| ≤ weightedSupNorm w K (p - q) := by
  simpa only [weightedSupNorm_eq_genSup] using abs_genSup_sub_le_bdd p q
    (by simpa [Real.norm_eq_abs, abs_mul] using hp)
    (by simpa [Real.norm_eq_abs, abs_mul] using hq)

theorem weightedSupNorm_mono_weight {w₁ w₂ : ℝ → ℝ} {K : Set ℝ}
    (hw : ∀ x ∈ K, |w₁ x| ≤ |w₂ x|) (p : ℝ[X])
    (hbdd : BddAbove ((fun x ↦ |w₂ x * p.eval x|) '' K)) :
    weightedSupNorm w₁ K p ≤ weightedSupNorm w₂ K p :=
  weightedSupNorm_le (weightedSupNorm_nonneg w₂ K p) fun x hx ↦ by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)).trans
      ((abs_mul _ _).symm.trans_le (le_weightedSupNorm hbdd hx))

theorem weightedSupNorm_mono_set {w : ℝ → ℝ} {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (p : ℝ[X])
    (hbdd : BddAbove ((fun x ↦ |w x * p.eval x|) '' K₂)) :
    weightedSupNorm w K₁ p ≤ weightedSupNorm w K₂ p :=
  weightedSupNorm_le (weightedSupNorm_nonneg w K₂ p) fun _ hx ↦ le_weightedSupNorm hbdd (hK hx)

theorem weightedSupNorm_comp_neg (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm (fun x ↦ w (-x)) K p = weightedSupNorm w (Neg.neg '' K) (p.comp (-X)) := by
  rw [weightedSupNorm_def, weightedSupNorm_def]; congr 1; ext y
  simp only [Set.mem_image, eval_comp, eval_neg, eval_X]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨-x, ⟨x, hx, rfl⟩, by simpa using heq⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ ⟨x, hx, by simpa using heq⟩⟩

/-- The weighted Chebyshev constant `inf_{p monic, deg p = n} weightedSupNorm w K p`. -/
noncomputable def weightedChebyshevNorm (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) : ℝ :=
  sInf ((fun p : ℝ[X] ↦ weightedSupNorm w K p) '' { p : ℝ[X] | p.Monic ∧ p.natDegree = n })

theorem weightedChebyshevNorm_def (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm w K n = sInf ((fun p : ℝ[X] ↦ weightedSupNorm w K p) ''
      { p : ℝ[X] | p.Monic ∧ p.natDegree = n }) := rfl

private lemma weightedChebyshevNorm_eq_genCheb (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm w K n = Polynomial.genCheb w K n := by
  simp only [weightedChebyshevNorm_def, Polynomial.genCheb, weightedSupNorm_eq_genSup]

theorem weightedChebyshevNorm_nonneg (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    0 ≤ weightedChebyshevNorm w K n :=
  weightedChebyshevNorm_eq_genCheb w K n ▸ genCheb_nonneg w K n

theorem weightedChebyshevNorm_le {w : ℝ → ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    weightedChebyshevNorm w K n ≤ weightedSupNorm w K p := by
  simpa only [weightedChebyshevNorm_eq_genCheb, weightedSupNorm_eq_genSup] using genCheb_le hp hdeg

theorem le_weightedChebyshevNorm {w : ℝ → ℝ} {K : Set ℝ} {n : ℕ} {m : ℝ}
    (h : ∀ p : ℝ[X], p.Monic → p.natDegree = n → m ≤ weightedSupNorm w K p) :
    m ≤ weightedChebyshevNorm w K n := by
  rw [weightedChebyshevNorm_eq_genCheb]
  exact le_genCheb fun P hP hd ↦ (weightedSupNorm_eq_genSup w K P) ▸ h P hP hd

@[simp, grind =]
theorem weightedChebyshevNorm_empty (w : ℝ → ℝ) (n : ℕ) : weightedChebyshevNorm w ∅ n = 0 := by
  refine le_antisymm ?_ (weightedChebyshevNorm_nonneg w ∅ n)
  have h1 := weightedChebyshevNorm_le (w := w) (K := ∅)
    (monic_X_pow n : (X ^ n : ℝ[X]).Monic) (natDegree_X_pow n)
  rwa [weightedSupNorm_empty] at h1

@[simp, grind =]
theorem weightedChebyshevNorm_zero_weight (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm (fun _ ↦ 0) K n = 0 := by
  refine le_antisymm ?_ (weightedChebyshevNorm_nonneg _ K n)
  have h1 := weightedChebyshevNorm_le (w := fun _ : ℝ ↦ (0 : ℝ)) (K := K)
    (monic_X_pow n : (X ^ n : ℝ[X]).Monic) (natDegree_X_pow n)
  rwa [weightedSupNorm_zero_weight] at h1

@[simp, grind =]
theorem weightedChebyshevNorm_zero_degree (w : ℝ → ℝ) (K : Set ℝ) :
    weightedChebyshevNorm w K 0 = weightedSupNorm w K 1 :=
  le_antisymm (weightedChebyshevNorm_le monic_one natDegree_one)
    (le_weightedChebyshevNorm fun p hp hdeg ↦ by rw [eq_one_of_monic_natDegree_zero hp hdeg])

theorem weightedChebyshevNorm_const_mul (c : ℝ) (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm (fun x ↦ c * w x) K n = |c| * weightedChebyshevNorm w K n := by
  simpa only [weightedChebyshevNorm_eq_genCheb] using genCheb_const_mul c w K n

theorem weightedChebyshevNorm_mono_weight {w₁ w₂ : ℝ → ℝ} {K : Set ℝ}
    (hw : ∀ x ∈ K, |w₁ x| ≤ |w₂ x|) (n : ℕ)
    (hbdd : ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      BddAbove ((fun x ↦ |w₂ x * p.eval x|) '' K)) :
    weightedChebyshevNorm w₁ K n ≤ weightedChebyshevNorm w₂ K n :=
  le_weightedChebyshevNorm fun p hp hdeg ↦
    (weightedChebyshevNorm_le hp hdeg).trans (weightedSupNorm_mono_weight hw p (hbdd p hp hdeg))

theorem weightedChebyshevNorm_mono_set {w : ℝ → ℝ} {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (n : ℕ)
    (hbdd : ∀ p : ℝ[X], p.Monic → p.natDegree = n →
      BddAbove ((fun x ↦ |w x * p.eval x|) '' K₂)) :
    weightedChebyshevNorm w K₁ n ≤ weightedChebyshevNorm w K₂ n :=
  le_weightedChebyshevNorm fun p hp hdeg ↦
    (weightedChebyshevNorm_le hp hdeg).trans (weightedSupNorm_mono_set hK p (hbdd p hp hdeg))

theorem weightedChebyshevNorm_comp_neg (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm (fun x ↦ w (-x)) K n = weightedChebyshevNorm w (Neg.neg '' K) n := by
  have h_le (u : ℝ → ℝ) (S : Set ℝ) :
      weightedChebyshevNorm u (Neg.neg '' S) n ≤ weightedChebyshevNorm (fun x ↦ u (-x)) S n := by
    refine le_weightedChebyshevNorm fun p hp hdeg ↦ ?_
    have hcomp_lc : (p.comp (-X)).leadingCoeff = (-1 : ℝ) ^ n := by
      rw [leadingCoeff_comp (by simp), hp.leadingCoeff, one_mul,
        leadingCoeff_neg, leadingCoeff_X, hdeg]
    have q_mon : (C ((-1 : ℝ) ^ n) * p.comp (-X)).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have q_deg : (C ((-1 : ℝ) ^ n) * p.comp (-X)).natDegree = n := by
      rw [natDegree_mul' (by simp [hcomp_lc]), natDegree_C, zero_add,
        natDegree_comp, natDegree_neg, natDegree_X, mul_one, hdeg]
    have hnorm : weightedSupNorm u (Neg.neg '' S) (C ((-1 : ℝ) ^ n) * p.comp (-X)) =
        weightedSupNorm (fun x ↦ u (-x)) S p := by
      rw [← smul_eq_C_mul, weightedSupNorm_smul, abs_pow, abs_neg, abs_one, one_pow]
      rw [one_mul, ← weightedSupNorm_comp_neg]
    exact hnorm ▸ weightedChebyshevNorm_le q_mon q_deg
  refine le_antisymm ?_ (h_le w K)
  have h := h_le (fun x ↦ w (-x)) (Neg.neg '' K)
  rwa [show Neg.neg '' (Neg.neg '' K) = K by ext x; simp,
    show (fun x ↦ w (- -x)) = w by ext x; simp] at h

@[simp]
theorem weightedChebyshevNorm_comp_neg_Icc (w : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    weightedChebyshevNorm (fun x ↦ w (-x)) (Set.Icc (-R) R) n =
      weightedChebyshevNorm w (Set.Icc (-R) R) n := by
  rw [weightedChebyshevNorm_comp_neg, show Neg.neg '' Set.Icc (-R) R = Set.Icc (-R) R by
    ext x; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨_, ⟨_, _⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩]

/-- Predicate asserting that `p : ℝ[X]` is a weighted Chebyshev polynomial of degree `n` for
weight `w` on `K`. -/
def IsWeightedChebyshev (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = n ∧ weightedSupNorm w K p = weightedChebyshevNorm w K n

@[simp, grind =]
theorem isWeightedChebyshev_iff {w : ℝ → ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]} :
    IsWeightedChebyshev w K n p ↔
      p.Monic ∧ p.natDegree = n ∧ weightedSupNorm w K p = weightedChebyshevNorm w K n := Iff.rfl

theorem isWeightedChebyshev_iff_forall_le {w : ℝ → ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]} :
    IsWeightedChebyshev w K n p ↔ p.Monic ∧ p.natDegree = n ∧
      ∀ q : ℝ[X], q.Monic → q.natDegree = n → weightedSupNorm w K p ≤ weightedSupNorm w K q :=
  ⟨fun ⟨hp, hd, heq⟩ ↦ ⟨hp, hd, fun _ hq hqd ↦ heq ▸ weightedChebyshevNorm_le hq hqd⟩,
    fun ⟨hp, hd, hle⟩ ↦ ⟨hp, hd, le_antisymm (le_weightedChebyshevNorm hle)
      (weightedChebyshevNorm_le hp hd)⟩⟩

end RealWeightedNorm

/-! ### 2. Complex Weighted Norms, Compact Existence, and General Uniqueness -/

section ComplexAndExistence

/-- The weighted uniform supremum norm `sup_{z ∈ E} |w(z)| * ‖P(z)‖` of a complex polynomial `P`
on `E : Set ℂ` with weight `w : ℂ → ℝ`. -/
noncomputable def complexWeightedSupNorm (w : ℂ → ℝ) (E : Set ℂ) (P : ℂ[X]) : ℝ :=
  sSup ((fun z ↦ |w z| * ‖P.eval z‖) '' E)

theorem complexWeightedSupNorm_def (w : ℂ → ℝ) (E : Set ℂ) (P : ℂ[X]) :
    complexWeightedSupNorm w E P = sSup ((fun z ↦ |w z| * ‖P.eval z‖) '' E) := rfl

@[simp, grind =]
theorem complexWeightedSupNorm_empty (w : ℂ → ℝ) (P : ℂ[X]) :
    complexWeightedSupNorm w ∅ P = 0 := by simp [complexWeightedSupNorm_def]

@[simp, grind =]
theorem complexWeightedSupNorm_zero_weight (E : Set ℂ) (P : ℂ[X]) :
    complexWeightedSupNorm (fun _ ↦ 0) E P = 0 := by
  rw [complexWeightedSupNorm_def]; rcases E.eq_empty_or_nonempty with rfl | hne <;> simp [*]

@[simp, grind =]
theorem complexWeightedSupNorm_zero_poly (w : ℂ → ℝ) (E : Set ℂ) :
    complexWeightedSupNorm w E 0 = 0 := by
  rw [complexWeightedSupNorm_def]; rcases E.eq_empty_or_nonempty with rfl | hne <;> simp [*]

theorem complexWeightedSupNorm_nonneg (w : ℂ → ℝ) (E : Set ℂ) (P : ℂ[X]) :
    0 ≤ complexWeightedSupNorm w E P := genSup_nonneg w E P

theorem le_complexWeightedSupNorm {w : ℂ → ℝ} {E : Set ℂ} {P : ℂ[X]}
    (hbdd : BddAbove ((fun z ↦ |w z| * ‖P.eval z‖) '' E)) {z : ℂ} (hz : z ∈ E) :
    |w z| * ‖P.eval z‖ ≤ complexWeightedSupNorm w E P := le_genSup hbdd hz

theorem le_complexWeightedSupNorm_of_continuousOn {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw : ContinuousOn w E) (P : ℂ[X]) {z : ℂ} (hz : z ∈ E) :
    |w z| * ‖P.eval z‖ ≤ complexWeightedSupNorm w E P := le_genSup_of_cont hE hw P hz

theorem complexWeightedSupNorm_le {w : ℂ → ℝ} {E : Set ℂ} {P : ℂ[X]} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ E, |w z| * ‖P.eval z‖ ≤ M) : complexWeightedSupNorm w E P ≤ M := genSup_le hM h

theorem exists_mem_complexWeightedSupNorm_eq {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hne : E.Nonempty) (hw : ContinuousOn w E) (P : ℂ[X]) :
    ∃ z ∈ E, complexWeightedSupNorm w E P = |w z| * ‖P.eval z‖ :=
  exists_mem_genSup_eq hE hne hw P

theorem complexWeightedSupNorm_const_mul (c : ℝ) (w : ℂ → ℝ) (E : Set ℂ) (P : ℂ[X]) :
    complexWeightedSupNorm (fun z ↦ c * w z) E P = |c| * complexWeightedSupNorm w E P :=
  genSup_const_mul c w E P

theorem complexWeightedSupNorm_mono_weight {w₁ w₂ : ℂ → ℝ} {E : Set ℂ}
    (hw : ∀ z ∈ E, |w₁ z| ≤ |w₂ z|) (P : ℂ[X])
    (hbdd : BddAbove ((fun z ↦ |w₂ z| * ‖P.eval z‖) '' E)) :
    complexWeightedSupNorm w₁ E P ≤ complexWeightedSupNorm w₂ E P :=
  complexWeightedSupNorm_le (complexWeightedSupNorm_nonneg w₂ E P) fun z hz ↦
    (mul_le_mul_of_nonneg_right (hw z hz) (norm_nonneg _)).trans (le_complexWeightedSupNorm hbdd hz)

/-- The complex weighted Chebyshev constant
`inf_{P monic, deg P = n} complexWeightedSupNorm w E P`. -/
noncomputable def complexWeightedChebyshevNorm (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) : ℝ :=
  sInf ((fun P : ℂ[X] ↦ complexWeightedSupNorm w E P) ''
    { P : ℂ[X] | P.Monic ∧ P.natDegree = n })

theorem complexWeightedChebyshevNorm_def (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    complexWeightedChebyshevNorm w E n = sInf ((fun P : ℂ[X] ↦ complexWeightedSupNorm w E P) ''
      { P : ℂ[X] | P.Monic ∧ P.natDegree = n }) := rfl

theorem complexWeightedChebyshevNorm_nonneg (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    0 ≤ complexWeightedChebyshevNorm w E n := genCheb_nonneg w E n

theorem complexWeightedChebyshevNorm_le {w : ℂ → ℝ} {E : Set ℂ} {n : ℕ} {P : ℂ[X]}
    (hP : P.Monic) (hdeg : P.natDegree = n) :
    complexWeightedChebyshevNorm w E n ≤ complexWeightedSupNorm w E P := genCheb_le hP hdeg

theorem le_complexWeightedChebyshevNorm {w : ℂ → ℝ} {E : Set ℂ} {n : ℕ} {m : ℝ}
    (h : ∀ P : ℂ[X], P.Monic → P.natDegree = n → m ≤ complexWeightedSupNorm w E P) :
    m ≤ complexWeightedChebyshevNorm w E n := le_genCheb h

theorem complexWeightedChebyshevNorm_mono_weight {w₁ w₂ : ℂ → ℝ} {E : Set ℂ}
    (hw : ∀ z ∈ E, |w₁ z| ≤ |w₂ z|) (n : ℕ)
    (hbdd : ∀ P : ℂ[X], P.Monic → P.natDegree = n →
      BddAbove ((fun z ↦ |w₂ z| * ‖P.eval z‖) '' E)) :
    complexWeightedChebyshevNorm w₁ E n ≤ complexWeightedChebyshevNorm w₂ E n :=
  le_complexWeightedChebyshevNorm fun P hP hdeg ↦
    (complexWeightedChebyshevNorm_le hP hdeg).trans
      (complexWeightedSupNorm_mono_weight hw P (hbdd P hP hdeg))

/-- Predicate asserting that `P : ℂ[X]` is a complex weighted Chebyshev polynomial of degree `n`
for weight `w` on `E`. -/
def IsComplexWeightedChebyshev (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) (P : ℂ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ complexWeightedSupNorm w E P = complexWeightedChebyshevNorm w E n

@[simp, grind =]
theorem isComplexWeightedChebyshev_iff {w : ℂ → ℝ} {E : Set ℂ} {n : ℕ} {P : ℂ[X]} :
    IsComplexWeightedChebyshev w E n P ↔
      P.Monic ∧ P.natDegree = n ∧
        complexWeightedSupNorm w E P = complexWeightedChebyshevNorm w E n := Iff.rfl

theorem isComplexWeightedChebyshev_iff_forall_le {w : ℂ → ℝ} {E : Set ℂ} {n : ℕ} {P : ℂ[X]} :
    IsComplexWeightedChebyshev w E n P ↔ P.Monic ∧ P.natDegree = n ∧
      ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
        complexWeightedSupNorm w E P ≤ complexWeightedSupNorm w E Q :=
  ⟨fun ⟨hP, hd, heq⟩ ↦ ⟨hP, hd, fun _ hQ hQd ↦ heq ▸ complexWeightedChebyshevNorm_le hQ hQd⟩,
    fun ⟨hP, hd, hle⟩ ↦ ⟨hP, hd, le_antisymm (le_complexWeightedChebyshevNorm hle)
      (complexWeightedChebyshevNorm_le hP hd)⟩⟩

protected lemma coeff_sum_coeffs {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (a : Fin n → 𝕜) (m : ℕ) :
    (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).coeff m = if h : m < n then a ⟨m, h⟩ else 0 := by
  classical
  have hsum : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).coeff m =
      ∑ k : Fin n, (C (a k) * X ^ (k : ℕ)).coeff m := by
    rw [← Polynomial.lcoeff_apply, map_sum]; rfl
  rw [hsum]
  have hterm : ∀ k : Fin n, (C (a k) * X ^ (k : ℕ)).coeff m =
      if (k : ℕ) = m then a k else 0 := fun k ↦ by
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exfalso; exact h2 h1.symm
    · exfalso; exact h1 h2.symm
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs with hm
  · refine (Finset.sum_eq_single (⟨m, hm⟩ : Fin n) (fun k _ hk ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · split_ifs with hkm
      · exfalso; exact hk (Fin.ext hkm)
      · rfl
    · split_ifs with h
      · rfl
      · exfalso; exact h rfl
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hkm
    · exfalso; exact hm (hkm ▸ k.isLt)
    · rfl

protected lemma degree_sum_coeffs_lt {𝕜 : Type*} [Semiring 𝕜] (n : ℕ)
    (a : Fin n → 𝕜) : (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sum_coeffs]
  split_ifs with hlt
  · exfalso; exact (not_lt.mpr hm) hlt
  · rfl

protected lemma monic_polyOfCoeffs {𝕜 : Type*} [Semiring 𝕜] [Nontrivial 𝕜] (n : ℕ)
    (a : Fin n → 𝕜) : (Polynomial.polyOfCoeffs n a).Monic := by
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact Polynomial.degree_sum_coeffs_lt n a

protected lemma natDegree_polyOfCoeffs {𝕜 : Type*} [Semiring 𝕜] [Nontrivial 𝕜] (n : ℕ)
    (a : Fin n → 𝕜) : (Polynomial.polyOfCoeffs n a).natDegree = n := by
  rw [Polynomial.polyOfCoeffs, natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow n
  · rw [degree_X_pow]
    exact Polynomial.degree_sum_coeffs_lt n a

protected lemma coeff_polyOfCoeffs {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (a : Fin n → 𝕜) (m : ℕ) :
    (Polynomial.polyOfCoeffs n a).coeff m =
      if h : m < n then a ⟨m, h⟩ else if m = n then 1 else 0 := by
  rw [Polynomial.polyOfCoeffs, coeff_add, coeff_X_pow, Polynomial.coeff_sum_coeffs]
  split_ifs <;> first | (exfalso; omega) | simp

protected lemma eq_polyOfCoeffs {𝕜 : Type*} [Semiring 𝕜] {n : ℕ} {P : 𝕜[X]}
    (hP : P.Monic) (hdeg : P.natDegree = n) :
    P = Polynomial.polyOfCoeffs n (fun k ↦ P.coeff k) := by
  ext m; rw [Polynomial.coeff_polyOfCoeffs]
  split_ifs with hlt heq
  · rfl
  · subst heq; exact hdeg ▸ hP.coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

protected lemma eval_sum_coeffs {𝕜 : Type*} [CommSemiring 𝕜] (n : ℕ) (a : Fin n → 𝕜) (z : 𝕜) :
    (∑ k : Fin n, C (a k) * X ^ (k : ℕ)).eval z = ∑ k : Fin n, a k * z ^ (k : ℕ) := by
  rw [← coe_evalRingHom z, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

protected lemma polyOfCoeffs_sub {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (a b : Fin n → 𝕜) :
    Polynomial.polyOfCoeffs n a - Polynomial.polyOfCoeffs n b =
      ∑ k : Fin n, C (a k - b k) * X ^ (k : ℕ) := by
  simp only [Polynomial.polyOfCoeffs, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, ← map_sub]

protected lemma eq_zero_of_natDegree_lt_of_roots {𝕜 : Type*} [Field 𝕜] {P : 𝕜[X]} {m : ℕ}
    (hdeg : P.natDegree < m) {z : Fin m → 𝕜} (hz_inj : Function.Injective z)
    (hz_root : ∀ j, P.eval (z j) = 0) : P = 0 := by
  classical
  by_contra hP
  have hsub : (Finset.univ.image z).val ⊆ P.roots := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    exact (mem_roots hP).mpr (hz_root j)
  have h1 := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
  rw [Finset.card_val, Finset.card_image_of_injective _ hz_inj, Finset.card_fin] at h1
  have hle := card_roots' P; omega

protected lemma eq_of_monic_natDegree_eq_of_roots {𝕜 : Type*} [Field 𝕜] {P Q : 𝕜[X]} {n : ℕ}
    (hP : P.Monic) (hPdeg : P.natDegree = n) (hQ : Q.Monic) (hQdeg : Q.natDegree = n)
    {z : Fin n → 𝕜} (hz_inj : Function.Injective z)
    (hagree : ∀ j, P.eval (z j) = Q.eval (z j)) : P = Q := by
  rw [← sub_eq_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [eq_one_of_monic_natDegree_zero hP hPdeg, eq_one_of_monic_natDegree_zero hQ hQdeg, sub_self]
  · refine Polynomial.eq_zero_of_natDegree_lt_of_roots ?_ hz_inj fun j ↦ by simp [hagree j]
    rw [Polynomial.eq_polyOfCoeffs hP hPdeg, Polynomial.eq_polyOfCoeffs hQ hQdeg,
      Polynomial.polyOfCoeffs_sub]
    rcases eq_or_ne (∑ k : Fin n, C (P.coeff k - Q.coeff k) * X ^ (k : ℕ)) 0 with h0 | hne
    · rw [h0, natDegree_zero]; exact hn.bot_lt
    · exact (natDegree_lt_iff_degree_lt hne).mpr
        (Polynomial.degree_sum_coeffs_lt n (fun k ↦ P.coeff k - Q.coeff k))

theorem weightedSupNorm_pos_of_inj {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {p : ℝ[X]} (hp_ne : p ≠ 0) {n : ℕ} (hp_deg : p.natDegree ≤ n)
    {z : Fin (n + 1) → ℝ} (hz_inj : Function.Injective z)
    (hz_mem : ∀ j, z j ∈ K) (hz_ne : ∀ j, w (z j) ≠ 0) :
    0 < weightedSupNorm w K p := by
  by_contra hle
  have h0 : weightedSupNorm w K p = 0 :=
    le_antisymm (not_lt.mp hle) (weightedSupNorm_nonneg w K p)
  have hroot : ∀ j : Fin (n + 1), p.eval (z j) = 0 := fun j ↦ by
    have hj := (le_weightedSupNorm_of_continuousOn hK hw p (hz_mem j)).trans_eq h0
    exact (mul_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))).resolve_left (hz_ne j)
  exact hp_ne (Polynomial.eq_zero_of_natDegree_lt_of_roots (Nat.lt_succ_of_le hp_deg) hz_inj hroot)

theorem exists_inj_Icc_ne_zero_of_pos_on_Ioo {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ∀ x ∈ Set.Ioo a b, 0 < w x) (m : ℕ) :
    ∃ z : Fin m → ℝ, Function.Injective z ∧ ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0 := by
  obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.Ioo_infinite hab).exists_subset_card_eq m
  exact ⟨fun j ↦ (Z.equivFin.symm ⟨j.val, hZ_card ▸ j.isLt⟩ : ℝ),
    fun _ _ eq ↦ Fin.ext (by simpa using congrArg Fin.val (Z.equivFin.symm.injective
      (Subtype.ext eq))), fun j ↦ by
    have hz : (Z.equivFin.symm ⟨j.val, hZ_card ▸ j.isLt⟩ : ℝ) ∈ Set.Ioo a b :=
      hZ_sub (Z.equivFin.symm _).property
    exact ⟨Set.Ioo_subset_Icc_self hz, (hw _ hz).ne'⟩⟩

private lemma exists_inj_of_not_finite_lt {α : Type*} {S : Set α} (m : ℕ)
    (h : ¬ ∃ hfin : S.Finite, hfin.toFinset.card < m) :
    ∃ z : Fin m → α, Function.Injective z ∧ ∀ j, z j ∈ S := by
  by_cases hfin : S.Finite
  · have hm : m ≤ hfin.toFinset.card := by by_contra hlt; exact h ⟨hfin, Nat.lt_of_not_le hlt⟩
    exact ⟨fun j ↦ (hfin.toFinset.equivFin.symm ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : α),
      fun _ _ eq ↦ Fin.ext (by simpa using congrArg Fin.val (hfin.toFinset.equivFin.symm.injective
        (Subtype.ext eq))), fun j ↦ hfin.mem_toFinset.mp (hfin.toFinset.equivFin.symm _).property⟩
  · obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq m
    exact ⟨fun j ↦ (Z.equivFin.symm ⟨j.val, hZ_card ▸ j.isLt⟩ : α),
      fun _ _ eq ↦ Fin.ext (by simpa using congrArg Fin.val (Z.equivFin.symm.injective
        (Subtype.ext eq))), fun j ↦ hZ_sub (Z.equivFin.symm _).property⟩

protected lemma exists_pos_coercive_of_injective_nodes {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ}
    {K : Set 𝕜} (hK : IsCompact K) (hw : ContinuousOn w K) {n : ℕ} {z : Fin n → 𝕜}
    (hz_inj : Function.Injective z) (hz_mem : ∀ j, z j ∈ K) (hz_ne : ∀ j, w (z j) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin n → 𝕜,
      c * ‖a‖ ≤ Polynomial.genSup w K (∑ k : Fin n, C (a k) * X ^ (k : ℕ)) := by
  classical
  let L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun a j ↦ (w (z j) : 𝕜) * ∑ k : Fin n, a k * (z j) ^ (k : ℕ)
      map_add' := fun a b ↦ by
        ext j; simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      map_smul' := fun c a ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }
  have hL_inj : Function.Injective L := by
    intro a b hab; rw [← sub_eq_zero, ← map_sub] at hab
    have hvan : ∀ k : Fin n, (a - b) k = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · exact fun k ↦ k.elim0
      · let r : 𝕜[X] := ∑ k : Fin n, C ((a - b) k) * X ^ (k : ℕ)
        have hdeg : r.natDegree < n := by
          rcases eq_or_ne r 0 with h0 | hne
          · rw [h0, natDegree_zero]; exact hn.bot_lt
          · exact (natDegree_lt_iff_degree_lt hne).mpr
              (Polynomial.degree_sum_coeffs_lt n (fun k ↦ (a - b) k))
        have hr0 : r = 0 := Polynomial.eq_zero_of_natDegree_lt_of_roots hdeg hz_inj fun j ↦ by
          have hj := congrFun hab j; dsimp [L] at hj
          rw [show r.eval (z j) = ∑ k : Fin n, (a - b) k * (z j) ^ (k : ℕ) from
            Polynomial.eval_sum_coeffs _ _ _]
          exact (mul_eq_zero.mp hj).resolve_left (RCLike.ofReal_ne_zero.mpr (hz_ne j))
        intro k; have hc := congrArg (fun p : 𝕜[X] ↦ p.coeff k) hr0
        rw [Polynomial.coeff_sum_coeffs, coeff_zero] at hc; simpa [k.isLt] using hc
    ext k; exact sub_eq_zero.mp (hvan k)
  let e : (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜) := LinearEquiv.ofBijective L
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hL_inj⟩
  let T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) := e.symm.toContinuousLinearMap
  refine ⟨(‖T‖ + 1)⁻¹, by positivity, fun a ↦ ?_⟩
  have hnorm_a : ‖a‖ ≤ ‖T‖ * ‖L a‖ := by
    have heq : T (L a) = a := e.symm_apply_apply a; have hle := T.le_opNorm (L a); rwa [heq] at hle
  have hLa_le : ‖L a‖ ≤ Polynomial.genSup w K (∑ k : Fin n, C (a k) * X ^ (k : ℕ)) := by
    rw [pi_norm_le_iff_of_nonneg (genSup_nonneg w K _)]; intro j
    have hle := le_genSup_of_cont hK hw (∑ k : Fin n, C (a k) * X ^ (k : ℕ)) (hz_mem j)
    rw [Polynomial.eval_sum_coeffs] at hle; simpa [L, norm_mul, RCLike.norm_ofReal] using hle
  have hpos : 0 < ‖T‖ + 1 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  exact hnorm_a.trans ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hLa_le hpos.le))

protected lemma exists_pos_coercive_weightedSupNorm {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ} {z : Fin n → ℝ} (hz_inj : Function.Injective z)
    (hz_mem : ∀ j, z j ∈ K) (hz_ne : ∀ j, w (z j) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin n → ℝ,
      c * ‖a‖ ≤ weightedSupNorm w K (∑ k : Fin n, C (a k) * X ^ (k : ℕ)) := by
  simpa only [weightedSupNorm_eq_genSup] using
    Polynomial.exists_pos_coercive_of_injective_nodes hK hw hz_inj hz_mem hz_ne

protected lemma genSup_polyOfCoeffs_sub_le {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) (n : ℕ) (a b : Fin n → 𝕜) :
    Polynomial.genSup w K (Polynomial.polyOfCoeffs n a - Polynomial.polyOfCoeffs n b) ≤
      (∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ))) * dist a b := by
  rw [Polynomial.polyOfCoeffs_sub]
  refine genSup_le (mul_nonneg (Finset.sum_nonneg fun k _ ↦ genSup_nonneg w K _) dist_nonneg)
    fun z hz ↦ ?_
  rw [Polynomial.eval_sum_coeffs]
  calc |w z| * ‖∑ k : Fin n, (a k - b k) * z ^ (k : ℕ)‖
      ≤ |w z| * ∑ k : Fin n, ‖(a k - b k) * z ^ (k : ℕ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ k : Fin n, ‖a k - b k‖ * (|w z| * ‖(X ^ (k : ℕ) : 𝕜[X]).eval z‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [eval_pow, eval_X, norm_mul]; ring
    _ ≤ ∑ k : Fin n, dist a b * Polynomial.genSup w K (X ^ (k : ℕ)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul ?_
            (le_genSup_of_cont hK hw (X ^ (k : ℕ)) hz) (by positivity) dist_nonneg
          simpa [dist_eq_norm] using norm_le_pi_norm (a - b) k
    _ = (∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ))) * dist a b := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_genWeightedChebyshev {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) (n : ℕ) :
    ∃ P : 𝕜[X], P.Monic ∧ P.natDegree = n ∧
      ∀ Q : 𝕜[X], Q.Monic → Q.natDegree = n →
        Polynomial.genSup w K P ≤ Polynomial.genSup w K Q := by
  classical
  let S : Set 𝕜 := { z ∈ K | w z ≠ 0 }
  by_cases hnodes : ∃ z : Fin n → 𝕜, Function.Injective z ∧ ∀ j, z j ∈ K ∧ w (z j) ≠ 0
  · obtain ⟨z, hz_inj, hz_mem⟩ := hnodes
    obtain ⟨c, hc_pos, hcoerc⟩ := Polynomial.exists_pos_coercive_of_injective_nodes hK hw hz_inj
      (fun j ↦ (hz_mem j).1) (fun j ↦ (hz_mem j).2)
    let φ : (Fin n → 𝕜) → ℝ := fun a ↦ Polynomial.genSup w K (Polynomial.polyOfCoeffs n a)
    have hφ_cont : Continuous φ := by
      refine continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      have hS_nn : 0 ≤ ∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ)) :=
        Finset.sum_nonneg fun k _ ↦ genSup_nonneg w K _
      let L : ℝ := (∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ))) + 1
      have hL_pos : 0 < L := by linarith
      refine ⟨ε / L, div_pos hε hL_pos, fun {b} hb ↦ ?_⟩; rw [Real.dist_eq]
      calc |φ b - φ a| ≤ Polynomial.genSup w K
              (Polynomial.polyOfCoeffs n b - Polynomial.polyOfCoeffs n a) :=
            abs_genSup_sub_le_bdd _ _ (bddAbove_genSup hK hw _) (bddAbove_genSup hK hw _)
        _ ≤ (∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ))) * dist b a :=
            Polynomial.genSup_polyOfCoeffs_sub_le hK hw n b a
        _ ≤ (∑ k : Fin n, Polynomial.genSup w K (X ^ (k : ℕ))) * (ε / L) :=
            mul_le_mul_of_nonneg_left hb.le hS_nn
        _ < L * (ε / L) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL_pos)
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    let M₀ : ℝ := φ 0
    have hM₀_nn : 0 ≤ M₀ := genSup_nonneg w K _
    let R : ℝ := (2 * M₀ + 1) / c
    have hR_pos : 0 < R := by positivity
    obtain ⟨a_star, _, ha_min⟩ := (isCompact_closedBall (0 : Fin n → 𝕜) R).exists_isMinOn
      ⟨0, mem_closedBall_self hR_pos.le⟩ hφ_cont.continuousOn
    refine ⟨Polynomial.polyOfCoeffs n a_star, Polynomial.monic_polyOfCoeffs n a_star,
      Polynomial.natDegree_polyOfCoeffs n a_star, fun Q hQ hQdeg ↦ ?_⟩
    rw [Polynomial.eq_polyOfCoeffs hQ hQdeg]; set a : Fin n → 𝕜 := fun k ↦ Q.coeff k
    by_cases ha_mem : a ∈ closedBall (0 : Fin n → 𝕜) R
    · exact ha_min ha_mem
    · rw [mem_closedBall_zero_iff, not_le] at ha_mem
      have h0_le : φ a_star ≤ M₀ := ha_min (mem_closedBall_self hR_pos.le)
      have hdecomp : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = Polynomial.polyOfCoeffs n a - X ^ n := by
        simp [Polynomial.polyOfCoeffs]
      have hsub_le : Polynomial.genSup w K (Polynomial.polyOfCoeffs n a - X ^ n) ≤
          Polynomial.genSup w K (Polynomial.polyOfCoeffs n a) +
            Polynomial.genSup w K (-X ^ n) := by
        rw [sub_eq_add_neg]
        exact genSup_add_le_bdd (Polynomial.polyOfCoeffs n a) (-X ^ n)
          (bddAbove_genSup hK hw _) (bddAbove_genSup hK hw _)
      have hX_eq : Polynomial.genSup w K (X ^ n) = M₀ := by simp [M₀, φ, Polynomial.polyOfCoeffs]
      rw [genSup_neg, hX_eq] at hsub_le
      have hcoerc_a := hcoerc a; rw [hdecomp] at hcoerc_a
      have hcR : c * R = 2 * M₀ + 1 := mul_div_cancel₀ _ hc_pos.ne'
      have hcr_lt : c * R < c * ‖a‖ := mul_lt_mul_of_pos_left ha_mem hc_pos
      have hM_le : M₀ ≤ Polynomial.genSup w K (Polynomial.polyOfCoeffs n a) := by linarith
      exact h0_le.trans hM_le
  · obtain ⟨hfin, hF_lt⟩ : ∃ hfin : S.Finite, hfin.toFinset.card < n := by
      by_contra h; exact hnodes (exists_inj_of_not_finite_lt n h)
    let F : Finset 𝕜 := hfin.toFinset; have hF : F.card < n := hF_lt
    let P : 𝕜[X] := X ^ (n - F.card) * ∏ b ∈ F, (X - C b)
    have hQF_mon : (∏ b ∈ F, (X - C b)).Monic := monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b
    have hP_mon : P.Monic := (monic_X_pow (n - F.card)).mul hQF_mon
    have hP_deg : P.natDegree = n := by
      rw [natDegree_mul' (by simp [hQF_mon.leadingCoeff]), natDegree_X_pow,
        natDegree_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]; omega
    have hP_zero : Polynomial.genSup w K P = 0 := by
      refine le_antisymm (genSup_le le_rfl fun z hz ↦ ?_) (genSup_nonneg w K P)
      by_cases hzF : z ∈ F
      · have hev : (∏ b ∈ F, (X - C b)).eval z = 0 := by
          rw [eval_prod]; exact Finset.prod_eq_zero hzF (by simp)
        simp [P, eval_mul, hev]
      · have hw0 : w z = 0 := by by_contra hw_ne; exact hzF (hfin.mem_toFinset.mpr ⟨hz, hw_ne⟩)
        simp [hw0]
    exact ⟨P, hP_mon, hP_deg, fun Q _ _ ↦ hP_zero ▸ genSup_nonneg w K Q⟩

/-- **Existence of real weighted Chebyshev polynomials** on compact `K : Set ℝ`. -/
theorem exists_isWeightedChebyshev {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (n : ℕ) : ∃ p : ℝ[X], IsWeightedChebyshev w K n p := by
  obtain ⟨p, hp, hdeg, hle⟩ := exists_genWeightedChebyshev hK hw n
  exact ⟨p, isWeightedChebyshev_iff_forall_le.mpr
    ⟨hp, hdeg, fun q hq hqdeg ↦ by simpa only [weightedSupNorm_eq_genSup] using hle q hq hqdeg⟩⟩

/-- Choice witness for a real weighted Chebyshev polynomial of degree `n` for `w` on `K`. -/
noncomputable def weightedChebyshev (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) : ℝ[X] := by
  classical exact if h : ∃ p : ℝ[X], IsWeightedChebyshev w K n p then h.choose else X ^ n

/-- Definitional unfolding of `weightedChebyshev`. -/
theorem weightedChebyshev_def (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshev w K n =
      by classical exact if h : ∃ p : ℝ[X], IsWeightedChebyshev w K n p then h.choose else X ^ n :=
  rfl

/-- `weightedChebyshev w K n` is always monic. -/
theorem weightedChebyshev_monic (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    (weightedChebyshev w K n).Monic := by
  classical dsimp [weightedChebyshev]; split_ifs with h; exacts [h.choose_spec.1, monic_X_pow n]

/-- `weightedChebyshev w K n` always has natural degree `n`. -/
theorem weightedChebyshev_natDegree (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    (weightedChebyshev w K n).natDegree = n := by
  classical dsimp [weightedChebyshev]; split_ifs with h
  exacts [h.choose_spec.2.1, natDegree_X_pow n]

/-- On compact `K` with continuous weight `w`, `weightedChebyshev w K n` satisfies
`IsWeightedChebyshev w K n`. -/
theorem isWeightedChebyshev_weightedChebyshev {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (n : ℕ) : IsWeightedChebyshev w K n (weightedChebyshev w K n) := by
  classical
  have hex := exists_isWeightedChebyshev hK hw n
  rw [weightedChebyshev]
  split_ifs
  exact hex.choose_spec

/-- On compact `K` with continuous weight `w`, `weightedChebyshev w K n` attains
`weightedChebyshevNorm w K n`. -/
theorem weightedSupNorm_weightedChebyshev {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) (n : ℕ) :
    weightedSupNorm w K (weightedChebyshev w K n) = weightedChebyshevNorm w K n :=
  (isWeightedChebyshev_weightedChebyshev hK hw n).2.2

/-- **Existence of complex weighted Chebyshev polynomials** on compact `E : Set ℂ`. -/
theorem exists_isComplexWeightedChebyshev {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw : ContinuousOn w E) (n : ℕ) : ∃ P : ℂ[X], IsComplexWeightedChebyshev w E n P := by
  obtain ⟨P, hP, hdeg, hle⟩ := exists_genWeightedChebyshev hE hw n
  exact ⟨P, isComplexWeightedChebyshev_iff_forall_le.mpr ⟨hP, hdeg, hle⟩⟩

/-- Choice witness for a complex weighted Chebyshev polynomial of degree `n` for `w` on `E`. -/
noncomputable def complexWeightedChebyshev (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) : ℂ[X] := by
  classical exact if h : ∃ P : ℂ[X], IsComplexWeightedChebyshev w E n P then h.choose else X ^ n

/-- Definitional unfolding of `complexWeightedChebyshev`. -/
theorem complexWeightedChebyshev_def (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    complexWeightedChebyshev w E n =
      by
        classical exact
          if h : ∃ P : ℂ[X], IsComplexWeightedChebyshev w E n P then h.choose else X ^ n :=
  rfl

/-- `complexWeightedChebyshev w E n` is always monic. -/
theorem complexWeightedChebyshev_monic (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    (complexWeightedChebyshev w E n).Monic := by
  classical dsimp [complexWeightedChebyshev]; split_ifs with h
  exacts [h.choose_spec.1, monic_X_pow n]

/-- `complexWeightedChebyshev w E n` always has natural degree `n`. -/
theorem complexWeightedChebyshev_natDegree (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    (complexWeightedChebyshev w E n).natDegree = n := by
  classical dsimp [complexWeightedChebyshev]; split_ifs with h
  exacts [h.choose_spec.2.1, natDegree_X_pow n]

/-- On compact `E` with continuous weight `w`, `complexWeightedChebyshev w E n` satisfies
`IsComplexWeightedChebyshev w E n`. -/
theorem isComplexWeightedChebyshev_complexWeightedChebyshev {w : ℂ → ℝ} {E : Set ℂ}
    (hE : IsCompact E) (hw : ContinuousOn w E) (n : ℕ) :
    IsComplexWeightedChebyshev w E n (complexWeightedChebyshev w E n) := by
  classical
  have hex := exists_isComplexWeightedChebyshev hE hw n
  rw [complexWeightedChebyshev]
  split_ifs
  exact hex.choose_spec

/-- On compact `E` with continuous weight `w`, `complexWeightedChebyshev w E n` attains
`complexWeightedChebyshevNorm w E n`. -/
theorem complexWeightedSupNorm_complexWeightedChebyshev {w : ℂ → ℝ} {E : Set ℂ}
    (hE : IsCompact E) (hw : ContinuousOn w E) (n : ℕ) :
    complexWeightedSupNorm w E (complexWeightedChebyshev w E n) =
      complexWeightedChebyshevNorm w E n :=
  (isComplexWeightedChebyshev_complexWeightedChebyshev hE hw n).2.2

private lemma eq_of_isGenWeightedChebyshev {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) {n : ℕ}
    (hsupp : ∃ z : Fin n → 𝕜, Function.Injective z ∧ ∀ j, z j ∈ K ∧ w (z j) ≠ 0)
    {P Q : 𝕜[X]} (hP : P.Monic) (hPdeg : P.natDegree = n)
    (hP_eq : Polynomial.genSup w K P = Polynomial.genCheb w K n)
    (hQ : Q.Monic) (hQdeg : Q.natDegree = n)
    (hQ_eq : Polynomial.genSup w K Q = Polynomial.genCheb w K n) :
    P = Q := by
  classical
  set M : ℝ := Polynomial.genCheb w K n; have hM_nonneg : 0 ≤ M := genCheb_nonneg w K n
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · obtain ⟨z, hz_inj, hz_mem_ne⟩ := hsupp
    have hvan : ∀ R : 𝕜[X],
        Polynomial.genSup w K R = Polynomial.genCheb w K n → ∀ j : Fin n, R.eval (z j) = 0 := by
      intro R hR j
      have hle : |w (z j)| * ‖R.eval (z j)‖ ≤ M := by
        simpa [M, ← hR] using le_genSup_of_cont hK hw R (hz_mem_ne j).1
      rw [← hM0] at hle
      exact norm_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_left
        (abs_ne_zero.mpr (hz_mem_ne j).2))
    exact Polynomial.eq_of_monic_natDegree_eq_of_roots hP hPdeg hQ hQdeg hz_inj fun j ↦ by
      rw [hvan P hP_eq j, hvan Q hQ_eq j]
  · let a_H : Fin n → 𝕜 := fun k ↦ (1 / 2 : 𝕜) * (P.coeff k + Q.coeff k)
    let H : 𝕜[X] := Polynomial.polyOfCoeffs n a_H
    have hPc : P.coeff n = 1 := hPdeg ▸ hP.coeff_natDegree
    have hQc : Q.coeff n = 1 := hQdeg ▸ hQ.coeff_natDegree
    have hH_eq : H = C (1 / 2 : 𝕜) * (P + Q) := by
      ext m; rw [Polynomial.coeff_polyOfCoeffs, coeff_C_mul, coeff_add]
      split_ifs with hlt heq
      · rfl
      · subst heq; rw [hPc, hQc]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
          add_zero, mul_zero]
    have hH_mon : H.Monic := Polynomial.monic_polyOfCoeffs n a_H
    have hH_deg : H.natDegree = n := Polynomial.natDegree_polyOfCoeffs n a_H
    have hhalf_norm : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by norm_num
    have hH_norm : Polynomial.genSup w K H = M := by
      refine le_antisymm (genSup_le hM_nonneg fun z hz ↦ ?_) (genCheb_le hH_mon hH_deg)
      have hP_le := (le_genSup_of_cont hK hw P hz).trans_eq hP_eq
      have hQ_le := (le_genSup_of_cont hK hw Q hz).trans_eq hQ_eq
      have hev : H.eval z = (1 / 2 : 𝕜) * (P.eval z + Q.eval z) := by simp [hH_eq]
      rw [hev, norm_mul, hhalf_norm]
      nlinarith [norm_add_le (P.eval z) (Q.eval z), abs_nonneg (w z)]
    let E₀ : Set 𝕜 := { z ∈ K | |w z| * ‖H.eval z‖ = M }
    have hE₀_nodes : ∃ z : Fin (n + 1) → 𝕜, Function.Injective z ∧ ∀ j, z j ∈ E₀ := by
      by_contra hno
      obtain ⟨hfin, hF_le_lt⟩ : ∃ hfin : E₀.Finite, hfin.toFinset.card < n + 1 := by
        by_contra h; exact hno (exists_inj_of_not_finite_lt (n + 1) h)
      let F : Finset 𝕜 := hfin.toFinset; have hF_le : F.card ≤ n := Nat.lt_succ_iff.mp hF_le_lt
      let Q_F : 𝕜[X] := ∏ b ∈ F, (X - C b); let G : 𝕜[X] := X ^ (n - F.card) * Q_F
      have hQF_mon : Q_F.Monic := monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b
      have hG_mon : G.Monic := (monic_X_pow (n - F.card)).mul hQF_mon
      have hG_deg : G.natDegree = n := by
        rw [natDegree_mul' (by simp [hQF_mon.leadingCoeff]), natDegree_X_pow,
          natDegree_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b]
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]; omega
      have hG_eval : ∀ b ∈ F, G.eval b = 0 := fun b hb ↦ by
        have hQF : Q_F.eval b = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hb (by simp)
        simp [G, hQF]
      let φ : 𝕜 → ℝ := fun z ↦ |w z| * ‖G.eval z‖
      obtain ⟨η, hη_pos, hKV_bound⟩ := Polynomial.exists_margin_on_diff hK
        (hw.abs.mul H.continuous.norm.continuousOn) (hw.abs.mul G.continuous.norm.continuousOn)
        (M / 2) (fun z hz ↦ (le_genSup_of_cont hK hw H hz).trans_eq hH_norm)
        (fun z hz heq ↦ by
          change |w z| * ‖H.eval z‖ = M at heq
          have hφ0 : φ z = 0 := by simp [φ, hG_eval z (hfin.mem_toFinset.mpr ⟨hz, heq⟩)]
          have : φ z < M / 2 := by linarith
          exact this)
      let M_φ : ℝ := Polynomial.genSup w K G + 1
      have hM_φ_pos : 0 < M_φ := by have := genSup_nonneg w K G; linarith
      let ε : ℝ := min (1 / 2) (η / (2 * M_φ))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      let H_ε : 𝕜[X] := C ((1 - ε : ℝ) : 𝕜) * H + C (ε : 𝕜) * G
      have hHc : H.coeff n = 1 := hH_deg ▸ hH_mon.coeff_natDegree
      have hGc : G.coeff n = 1 := hG_deg ▸ hG_mon.coeff_natDegree
      have hH_ε_poly : H_ε = Polynomial.polyOfCoeffs n
          (fun k ↦ ((1 - ε : ℝ) : 𝕜) * H.coeff k + (ε : 𝕜) * G.coeff k) := by
        ext m; rw [Polynomial.coeff_polyOfCoeffs, coeff_add, coeff_C_mul, coeff_C_mul]
        split_ifs with hlt heq
        · rfl
        · subst heq; simp [hHc, hGc]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
      have hK_ne : K.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty.mp hempty] at hH_norm
        simp [Polynomial.genSup] at hH_norm; linarith
      have hH_ε_lt : Polynomial.genSup w K H_ε < M := by
        obtain ⟨z_star, hz_star, hmax_eq⟩ := exists_mem_genSup_eq hK hK_ne hw H_ε; rw [hmax_eq]
        have h1ε : 0 ≤ 1 - ε := by have := min_le_left (1 / 2) (η / (2 * M_φ)); linarith
        have hcommon : |w z_star| * ‖H_ε.eval z_star‖ ≤
            (1 - ε) * (|w z_star| * ‖H.eval z_star‖) + ε * φ z_star := by
          calc |w z_star| * ‖H_ε.eval z_star‖
              = |w z_star| *
                  ‖((1 - ε : ℝ) : 𝕜) * H.eval z_star + (ε : 𝕜) * G.eval z_star‖ := by simp [H_ε]
            _ ≤ |w z_star| *
                  (‖((1 - ε : ℝ) : 𝕜) * H.eval z_star‖ + ‖(ε : 𝕜) * G.eval z_star‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
            _ = (1 - ε) * (|w z_star| * ‖H.eval z_star‖) + ε * φ z_star := by
                simp only [φ, norm_mul, RCLike.norm_ofReal, abs_of_nonneg h1ε,
                  abs_of_nonneg hε_pos.le]; ring
        by_cases hzV : φ z_star < M / 2
        · have h1 := (le_genSup_of_cont hK hw H hz_star).trans_eq hH_norm
          calc |w z_star| * ‖H_ε.eval z_star‖
              ≤ (1 - ε) * (|w z_star| * ‖H.eval z_star‖) + ε * φ z_star := hcommon
            _ ≤ (1 - ε) * M + ε * (M / 2) := by gcongr
            _ < M := by nlinarith
        · have h1 : |w z_star| * ‖H.eval z_star‖ ≤ M - η := hKV_bound z_star hz_star (not_lt.mp hzV)
          have h2 : φ z_star ≤ M_φ := by have := le_genSup_of_cont hK hw G hz_star; linarith
          have hεM : ε * φ z_star ≤ η / 2 :=
            (mul_le_mul (min_le_right _ _) h2 (by positivity [φ]) (by positivity)).trans_eq
              (by field_simp [hM_φ_pos.ne'])
          nlinarith [mul_nonneg (abs_nonneg (w z_star)) (norm_nonneg (H.eval z_star))]
      exact hH_ε_lt.not_ge (genCheb_le (hH_ε_poly ▸ Polynomial.monic_polyOfCoeffs n _)
        (hH_ε_poly ▸ Polynomial.natDegree_polyOfCoeffs n _))
    obtain ⟨z, hz_inj, hz_E₀⟩ := hE₀_nodes
    refine Polynomial.eq_of_monic_natDegree_eq_of_roots hP hPdeg hQ hQdeg
      (hz_inj.comp (Fin.castSucc_injective n)) fun j ↦ ?_
    have hzE : z j.castSucc ∈ K := (hz_E₀ j.castSucc).1
    have hzM : |w (z j.castSucc)| * ‖H.eval (z j.castSucc)‖ = M := (hz_E₀ j.castSucc).2
    have hw_ne : w (z j.castSucc) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hzM; linarith
    let u : 𝕜 := (w (z j.castSucc) : 𝕜) * P.eval (z j.castSucc)
    let v : 𝕜 := (w (z j.castSucc) : 𝕜) * Q.eval (z j.castSucc)
    have hu_norm : ‖u‖ ≤ M := by
      simpa [u, norm_mul, RCLike.norm_ofReal] using (le_genSup_of_cont hK hw P hzE).trans_eq hP_eq
    have hv_norm : ‖v‖ ≤ M := by
      simpa [v, norm_mul, RCLike.norm_ofReal] using (le_genSup_of_cont hK hw Q hzE).trans_eq hQ_eq
    have huv_norm : ‖u + v‖ = 2 * M := by
      have huv_eq : u + v = ((2 : ℝ) : 𝕜) * ((w (z j.castSucc) : 𝕜) * H.eval (z j.castSucc)) := by
        simp only [u, v, hH_eq, eval_mul, eval_C, eval_add]
        have h2c : ((2 : ℝ) : 𝕜) = 2 := by push_cast; rfl
        rw [h2c]; ring
      rw [huv_eq, norm_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num), norm_mul,
        RCLike.norm_ofReal, hzM]
    have hpar := parallelogram_law_with_norm ℝ u v
    have hu_sq : ‖u‖ ^ 2 ≤ M ^ 2 := by simpa [sq] using mul_self_le_mul_self (norm_nonneg u) hu_norm
    have hv_sq : ‖v‖ ^ 2 ≤ M ^ 2 := by simpa [sq] using mul_self_le_mul_self (norm_nonneg v) hv_norm
    have hsub0 : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u - v‖]
    have huv_eq : u = v := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hsub0 (sq_nonneg _))))
    exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr hw_ne) huv_eq

theorem eq_of_isWeightedChebyshev {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℝ, Function.Injective z ∧ ∀ j, z j ∈ K ∧ w (z j) ≠ 0)
    {p q : ℝ[X]} (hp : IsWeightedChebyshev w K n p) (hq : IsWeightedChebyshev w K n q) :
    p = q :=
  eq_of_isGenWeightedChebyshev hK hw hsupp hp.1 hp.2.1
    (by simpa only [weightedSupNorm_eq_genSup, weightedChebyshevNorm_eq_genCheb] using hp.2.2)
    hq.1 hq.2.1
    (by simpa only [weightedSupNorm_eq_genSup, weightedChebyshevNorm_eq_genCheb] using hq.2.2)

theorem eq_of_isComplexWeightedChebyshev {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw : ContinuousOn w E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E ∧ w (z j) ≠ 0)
    {P Q : ℂ[X]} (hP : IsComplexWeightedChebyshev w E n P)
    (hQ : IsComplexWeightedChebyshev w E n Q) : P = Q :=
  eq_of_isGenWeightedChebyshev hE hw hsupp hP.1 hP.2.1 hP.2.2 hQ.1 hQ.2.1 hQ.2.2

/-- **Uniqueness of complex weighted Chebyshev polynomials** on compact `E : Set ℂ`. -/
theorem existsUnique_isComplexWeightedChebyshev {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw : ContinuousOn w E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E ∧ w (z j) ≠ 0) :
    ∃! P : ℂ[X], IsComplexWeightedChebyshev w E n P := by
  classical obtain ⟨P₀, hP₀⟩ := exists_isComplexWeightedChebyshev hE hw n
  exact ⟨P₀, hP₀, fun _ hP₁ ↦ eq_of_isComplexWeightedChebyshev hE hw hsupp hP₁ hP₀⟩

/-- **Uniqueness of real weighted Chebyshev polynomials** on compact `K : Set ℝ`. -/
theorem existsUnique_isWeightedChebyshev {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw : ContinuousOn w K) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℝ, Function.Injective z ∧ ∀ j, z j ∈ K ∧ w (z j) ≠ 0) :
    ∃! p : ℝ[X], IsWeightedChebyshev w K n p := by
  classical obtain ⟨p₀, hp₀⟩ := exists_isWeightedChebyshev hK hw n
  exact ⟨p₀, hp₀, fun _ hp₁ ↦ eq_of_isWeightedChebyshev hK hw hsupp hp₁ hp₀⟩

/-- Conjugate polynomial obtained by complex conjugation of all coefficients of `P : ℂ[X]`. -/
noncomputable def conjPoly (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)

/-- Definitional unfolding of `conjPoly`. -/
theorem conjPoly_def (P : ℂ[X]) : conjPoly P = P.map (starRingEnd ℂ) := rfl

@[simp]
theorem conjPoly_eval (P : ℂ[X]) (z : ℂ) : (conjPoly P).eval z = star (P.eval (star z)) := by
  induction P using Polynomial.induction_on' with
  | add f g ihf ihg =>
      rw [conjPoly, Polynomial.map_add, eval_add]
      change (conjPoly f).eval z + (conjPoly g).eval z = star ((f + g).eval (star z))
      rw [ihf, ihg, eval_add, star_add]
  | monomial m c => simp [conjPoly]

/-- Conjugate symmetrization `(P + conjPoly P) / 2` of a complex polynomial `P`. -/
noncomputable def symmetrizeConjPoly (P : ℂ[X]) : ℂ[X] := C (1 / 2 : ℂ) * (P + conjPoly P)

/-- Definitional unfolding of `symmetrizeConjPoly`. -/
theorem symmetrizeConjPoly_def (P : ℂ[X]) :
    symmetrizeConjPoly P = C (1 / 2 : ℂ) * (P + conjPoly P) := rfl

@[simp]
theorem symmetrizeConjPoly_eval (P : ℂ[X]) (z : ℂ) :
    (symmetrizeConjPoly P).eval z = (1 / 2 : ℂ) * (P.eval z + star (P.eval (star z))) := by
  simp [symmetrizeConjPoly]

/-- For a monic degree-`n` complex polynomial `P`, `symmetrizeConjPoly P` is the embedding of a
monic degree-`n` real polynomial `q : ℝ[X]`. -/
theorem exists_real_poly_symmetrizeConjPoly {P : ℂ[X]} {n : ℕ} (hP : P.Monic)
    (hdeg : P.natDegree = n) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ q.map (algebraMap ℝ ℂ) = symmetrizeConjPoly P := by
  let q : ℝ[X] := Polynomial.polyOfCoeffs n (fun k ↦ (P.coeff k).re)
  refine ⟨q, Polynomial.monic_polyOfCoeffs n _, Polynomial.natDegree_polyOfCoeffs n _, ?_⟩; ext m
  simp only [q, symmetrizeConjPoly, conjPoly, coeff_C_mul, coeff_add, coeff_map,
    Polynomial.coeff_polyOfCoeffs]
  split_ifs with hlt heq
  · apply Complex.ext
    · simp; ring
    · simp
  · subst heq; rw [← hdeg, hP.coeff_natDegree]
    apply Complex.ext
    · simp; norm_num
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- Conjugate symmetrization preserves monicity. -/
theorem symmetrizeConjPoly_monic {P : ℂ[X]} (hP : P.Monic) : (symmetrizeConjPoly P).Monic := by
  obtain ⟨q, hq, _, hmap⟩ := exists_real_poly_symmetrizeConjPoly hP rfl
  exact hmap ▸ hq.map (algebraMap ℝ ℂ)

/-- Conjugate symmetrization of a monic complex polynomial preserves `natDegree`. -/
theorem symmetrizeConjPoly_natDegree {P : ℂ[X]} (hP : P.Monic) :
    (symmetrizeConjPoly P).natDegree = P.natDegree := by
  obtain ⟨q, _, hqdeg, hmap⟩ := exists_real_poly_symmetrizeConjPoly hP rfl
  rw [← hmap, natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hqdeg]

/-- For any conjugate-symmetric continuous weight `w` on a conjugate-symmetric compact set
`E : Set ℂ`, conjugate symmetrization does not increase the complex weighted sup norm. -/
theorem complexWeightedSupNorm_symmetrizeConjPoly_le {w : ℂ → ℝ} {E : Set ℂ}
    (hE_sym : ∀ z ∈ E, star z ∈ E) (hw_sym : ∀ z ∈ E, |w (star z)| = |w z|)
    (hE : IsCompact E) (hw : ContinuousOn w E) (P : ℂ[X]) :
    complexWeightedSupNorm w E (symmetrizeConjPoly P) ≤ complexWeightedSupNorm w E P := by
  refine complexWeightedSupNorm_le (complexWeightedSupNorm_nonneg w E P) fun z hz ↦ ?_
  rw [symmetrizeConjPoly_eval, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have h1 := le_complexWeightedSupNorm_of_continuousOn hE hw P hz
  have h2 := le_complexWeightedSupNorm_of_continuousOn hE hw P (hE_sym z hz)
  rw [hw_sym z hz] at h2
  have htri := norm_add_le (P.eval z) (star (P.eval (star z))); rw [norm_star] at htri
  nlinarith [abs_nonneg (w z)]

end ComplexAndExistence

end Polynomial
