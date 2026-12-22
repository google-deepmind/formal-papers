/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# Weighted Robin–Steklov Discrete Spectrum, Parity Eigenfunctions, and Variational Duality

Spectral theory and variational duality for weighted Robin and Steklov eigenvalue problems on
bounded Lipschitz domains `\Omega \subset \mathbb{R}^m` with continuous strictly positive weight
`w : \mathbb{R}^m \to \mathbb{R}` on `\overline{\Omega}`:

1. **Discrete weighted Robin spectrum and variational eigenvalues**:
   complete orthonormal eigenbasis of `L^2(\Omega; w\,dx)` with `\lambda_0 \le \lambda_1 \le
   \cdots \to +\infty`, variational eigenvalues `weightedRobinFirstEig` (`\lambda_{1,\alpha}`) and
   `weightedRobinSecondEig` (`\lambda_{2,\alpha}`), Rayleigh and Courant–Fischer min-max
   characterizations, orthogonal Rayleigh principle, monotonicity, and continuity in `\alpha`.
2. **Rayleigh minimizers, nonnegative first eigenfunctions, and even-odd parity**:
   proves that every Rayleigh minimizer is a weak first Robin eigenfunction, deduces existence of
   nonzero a.e.-nonnegative first eigenfunctions via `W1p.abs`, constructs an even nonnegative
   first Robin eigenfunction on origin-symmetric domains with even weights, and derives the odd
   trial-function lower bound `\lambda_{2,\alpha} M(v, v) \le B_\alpha(v, v)`.
3. **Connected zero-gradient constancy and first nonzero weighted Steklov eigenvalue**:
   characterizes zero-gradient `W^{1,2}(\Omega)` functions on preconnected domains as scalar
   multiples of `constOneW1p`, defines `weightedSteklovFirstEig` (`\sigma_1(\Omega; w)`), proves
   admissible test-function existence, the universal multiplicative Steklov inequality, the
   extended-real quotient identity over all `u \ne 0`, and strict positivity on connected domains.
4. **Universal Robin–Steklov variational duality**:
   establishes `0 \le \lambda_{2,\alpha}` for `\alpha \ge -\sigma_1`, exact vanishing
   `\lambda_{2,-\sigma_1} = 0`, the connected equivalence `\lambda_{2,-\beta} \le 0 \iff
   \sigma_1 \le \beta`, and the domain-comparison transfer from `\lambda_{2,-\sigma_1}` to
   `\sigma_1`, together with a concrete witness on the unit disk with weight `e^{\|x\|^2}`.

## Main declarations

* `TauCeti.PDE.exists_hilbertBasis_nat_weightedRobin`, `TauCeti.PDE.weightedRobinFirstEig`,
  `TauCeti.PDE.weightedRobinSecondEig`, `TauCeti.PDE.isLeast_weightedRobinFirstEig_rayleigh`,
  `TauCeti.PDE.weightedRobinSecondEig_le_of_finrank`,
  `TauCeti.PDE.exists_weightedRobinSecondEig_eigenfunction`,
  `TauCeti.PDE.isLeast_weightedRobinSecondEig_orth_rayleigh`,
  `TauCeti.PDE.monotone_weightedRobinFirstEig`, `TauCeti.PDE.monotone_weightedRobinSecondEig`,
  `TauCeti.PDE.continuous_weightedRobinFirstEig`, `TauCeti.PDE.continuous_weightedRobinSecondEig`.
* `TauCeti.PDE.weightedRobinFormL_eq_of_rayleigh_eq`,
  `TauCeti.PDE.exists_nonneg_weightedRobinFirstEig_eigenfunction`,
  `TauCeti.PDE.exists_even_weightedRobinFirstEig_eigenfunction`,
  `TauCeti.PDE.weightedMassFormL_eq_zero_of_odd_even`,
  `TauCeti.PDE.weightedRobinSecondEig_mul_le_of_odd`.
* `TauCeti.PDE.exists_eq_smul_constOneW1p_of_gradient_eq_zero`,
  `TauCeti.PDE.eq_zero_of_gradient_eq_zero_of_weightedBoundaryFormL_eq_zero`,
  `TauCeti.PDE.weightedSteklovFirstEig`, `TauCeti.PDE.exists_steklov_admissible`,
  `TauCeti.PDE.weightedSteklovFirstEig_mul_le`, `TauCeti.PDE.sInf_ennreal_steklovQuotient_eq`,
  `TauCeti.PDE.weightedSteklovFirstEig_pos`.
* `TauCeti.PDE.weightedRobinSecondEig_nonneg_of_neg_weightedSteklovFirstEig_le`,
  `TauCeti.PDE.weightedRobinSecondEig_neg_weightedSteklovFirstEig`,
  `TauCeti.PDE.weightedRobinSecondEig_neg_le_zero_iff`,
  `TauCeti.PDE.weightedSteklovFirstEig_le_of_weightedRobinSecondEig_le`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open PaperLib.Analysis.Sobolev
open scoped ENNReal InnerProductSpace NNReal

private lemma bilin_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : B 0 v = 0 := by rw [map_zero, zero_apply]

private lemma bilin_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u₁ u₂ v : E) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [map_add, add_apply]

private lemma bilin_sub_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u₁ u₂ v : E) :
    B (u₁ - c • u₂) v = B u₁ v - c * B u₂ v := by
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]

private lemma bilin_neg_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : B (-u) v = -B u v := by rw [map_neg, neg_apply]

private lemma bilin_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v : E) : B (c • u) v = c * B u v := by
  rw [map_smul, smul_apply, smul_eq_mul]

private lemma bilin_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u v : E) : B u (c • v) = c * B u v := by
  rw [map_smul, smul_eq_mul]

private lemma bilin_sum_left {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (s : Finset ι) (f : ι → E) (x : E) :
    B (∑ k ∈ s, f k) x = ∑ k ∈ s, B (f k) x := by rw [map_sum, FunLike.coe_sum, Finset.sum_apply]

private lemma bilin_sum_right {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) (s : Finset ι) (f : ι → E) :
    B u (∑ k ∈ s, f k) = ∑ k ∈ s, B u (f k) := map_sum (B u) f s

private lemma bilin_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) (huv : B u v = B v u) :
    B (u - v) (u - v) = B u u - 2 * B v u + B v v := by simp only [map_sub, sub_apply, huv]; ring

private lemma bilin_add_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) (u v : E) (huv : B u v = B v u) :
    B (a • u + b • v) (a • u + b • v) = a ^ 2 * B u u + 2 * a * b * B u v + b ^ 2 * B v v := by
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, huv]; ring

private lemma finrank_span_pair_of_linIndep {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u₀ u₁ : V} (hli : LinearIndependent ℝ ![u₀, u₁]) :
    Module.finrank ℝ (Submodule.span ℝ ({u₀, u₁} : Set V)) = 2 := by
  have hrange : Set.range (![u₀, u₁] : Fin 2 → V) = {u₀, u₁} := by
    ext x; simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert_iff, mem_singleton_iff]; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_ne_zero_in_submodule_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} (hS : 2 ≤ Module.finrank ℝ S) (f : V →ₗ[ℝ] ℝ) :
    ∃ v : V, v ∈ S ∧ v ≠ 0 ∧ f v = 0 := by
  have _ : Module.Finite ℝ S := Module.finite_of_finrank_pos (by omega)
  have hker_ne : LinearMap.ker (f.comp S.subtype) ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_self] at hle; omega
  obtain ⟨⟨v, hvS⟩, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hvS, fun h0 ↦ hv_ne (Subtype.ext h0), hv_ker⟩

private lemma linIndep_of_symm_bilin_orth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {u₀ u₁ : V} (h0 : 0 < B u₀ u₀) (h1 : 0 < B u₁ u₁)
    (h01 : B u₀ u₁ = 0) (h10 : B u₁ u₀ = 0) : LinearIndependent ℝ ![u₀, u₁] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg' : g 0 • u₀ + g 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hg
  have he0 : B (g 0 • u₀ + g 1 • u₁) u₀ = 0 := by rw [hg', map_zero, zero_apply]
  have he1 : B (g 0 • u₀ + g 1 • u₁) u₁ = 0 := by rw [hg', map_zero, zero_apply]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    h01, h10, mul_zero, add_zero, zero_add] at he0 he1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp he0).resolve_right h0.ne'
  · exact (mul_eq_zero.mp he1).resolve_right h1.ne'

section AbstractBilinear

private lemma abstract_constrained_rayleigh_le {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R M : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H) (c₀ : ℝ)
    (hBM : IsCoercive (bilinAddSmul R M c₀))
    (hR_symm : ∀ x y : E, R x y = R y x) (hM_symm : ∀ x y : E, M x y = M y x)
    (hJ_inner : ∀ x y : E, ⟪J x, J y⟫_ℝ = M x y)
    (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} (hlam_mono : Monotone lam)
    {u : ℕ → E} (hu_J : ∀ k, J (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : E), R (u k) v = lam k * M (u k) v)
    (n : ℕ) {v : E} (hv : ∀ i < n, M v (u i) = 0) :
    lam n * M v v ≤ R v v := by
  let B := bilinAddSmul R M c₀
  let c : ℕ → ℝ := fun k ↦ ⟪basis k, J v⟫_ℝ
  have hB_apply (x y : E) : B x y = R x y + c₀ * M x y := bilinAddSmul_apply R M c₀ x y
  have hB_symm (x y : E) : B x y = B y x := by rw [hB_apply, hB_apply, hR_symm x y, hM_symm x y]
  have hB_eq (k : ℕ) (x : E) : B (u k) x = (lam k + c₀) * ⟪basis k, J x⟫_ℝ := by
    rw [hB_apply, hu_eq, ← hJ_inner, hu_J k]; ring
  have hB_orth (j k : ℕ) : B (u j) (u k) = if j = k then lam j + c₀ else 0 := by
    rw [hB_eq, hu_J k]
    by_cases hjk : j = k
    · subst hjk; simp [basis.orthonormal.1 j]
    · simp [hjk, basis.orthonormal.inner_eq_zero hjk]
  have hB_sum_left (N : ℕ) (x : E) :
      B (∑ k ∈ Finset.range N, c k • u k) x = ∑ k ∈ Finset.range N, c k * B (u k) x := by
    rw [bilin_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ bilin_smul_left B _ _ x
  have hpartial (N : ℕ) : (lam n + c₀) * (∑ k ∈ Finset.range N, (c k) ^ 2) ≤ B v v := by
    let S : E := ∑ k ∈ Finset.range N, c k • u k
    have hBSv : B S v = ∑ k ∈ Finset.range N, (lam k + c₀) * (c k) ^ 2 := by
      rw [hB_sum_left]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_eq k v]; dsimp only [c]; ring
    have hBSS : B S S = ∑ k ∈ Finset.range N, (lam k + c₀) * (c k) ^ 2 := by
      rw [hB_sum_left]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [S]; rw [bilin_sum_right, Finset.sum_eq_single j]
      · rw [bilin_smul_right, hB_orth j j]; simp only [↓reduceIte]; ring
      · intro k _ hkj
        rw [bilin_smul_right, hB_orth j k]; simp only [hkj.symm, ↓reduceIte, mul_zero]
      · exact fun hj' ↦ absurd hj hj'
    have hnonneg : 0 ≤ B (v - S) (v - S) := hBM.apply_self_nonneg (v - S)
    rw [bilin_sub_self B v S (hB_symm v S), hBSv, hBSS] at hnonneg
    refine le_trans ?_ (show ∑ k ∈ Finset.range N, (lam k + c₀) * (c k) ^ 2 ≤ B v v by linarith)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases lt_or_ge k n with hkn | hnk
    · have hck : c k = 0 := by dsimp only [c]; rw [← hu_J k, hJ_inner, hM_symm, hv k hkn]
      rw [hck, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (add_le_add (hlam_mono hnk) le_rfl) (sq_nonneg _)
  have hparseval : HasSum (fun k ↦ (c k) ^ 2) (‖J v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (basis.hasSum_inner_mul_inner (J v) (J v)).congr_fun fun k ↦ by
      dsimp only [c]; rw [real_inner_comm (J v) (basis k), sq]
  have hlim : (lam n + c₀) * ‖J v‖ ^ 2 ≤ B v v :=
    le_of_tendsto' ((hparseval.tendsto_sum_nat).const_mul (lam n + c₀)) hpartial
  rw [← real_inner_self_eq_norm_sq, hJ_inner, hB_apply] at hlim; linarith

private lemma abstract_span_pair_le_of_orth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R M : E →L[ℝ] E →L[ℝ] ℝ) {u₀ v : E} {lam : ℝ}
    (hR_symm : R u₀ v = R v u₀) (hM_symm : M u₀ v = M v u₀)
    (hM0 : 0 ≤ M u₀ u₀) (hMv : 0 < M v v)
    (hRu₀ : R u₀ u₀ = lam * M u₀ u₀) (horth : M u₀ v = 0)
    (hRc : R u₀ v = 0) (hlam0 : lam ≤ R v v / M v v)
    {z : E} (hz : z ∈ Submodule.span ℝ ({u₀, v} : Set E)) :
    R z z ≤ (R v v / M v v) * M z z := by
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨c, d, rfl⟩
  rw [bilin_add_smul_self R c d u₀ v hR_symm, bilin_add_smul_self M c d u₀ v hM_symm]
  simp only [hRu₀, hRc, horth, mul_zero, add_zero]
  have h1 : c ^ 2 * (lam * M u₀ u₀) ≤ c ^ 2 * ((R v v / M v v) * M u₀ u₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam0 hM0) (sq_nonneg c)
  have h2 : d ^ 2 * R v v = (R v v / M v v) * (d ^ 2 * M v v) := by field_simp [hMv.ne']
  linarith only [h1, h2]

private lemma abstract_bilin_eq_of_rayleigh_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R M : E →L[ℝ] E →L[ℝ] ℝ) {lam : ℝ} {u₀ v : E}
    (hR_symm : R u₀ v = R v u₀) (hM_symm : M u₀ v = M v u₀)
    (hmul : ∀ z : E, lam * M z z ≤ R z z) (hu₀ : R u₀ u₀ = lam * M u₀ u₀)
    (hquad : ∀ {a b : ℝ}, (∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) → a = 0) :
    R u₀ v = lam * M u₀ v := by
  suffices h0 : R u₀ v - lam * M u₀ v = 0 by linarith
  refine hquad (b := R v v - lam * M v v) fun t ↦ ?_
  have hineq := hmul (u₀ + t • v)
  have h1 : (1 : ℝ) • u₀ + t • v = u₀ + t • v := by simp
  have hR := h1 ▸ bilin_add_smul_self R 1 t u₀ v hR_symm
  have hM := h1 ▸ bilin_add_smul_self M 1 t u₀ v hM_symm
  rw [hR, hM, hu₀] at hineq; linarith

private lemma abstract_bilin_add_invol_eigenfunction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R M : E →L[ℝ] E →L[ℝ] ℝ) (T : E → E) (lam : ℝ) (a₀ : E)
    (hTT : ∀ v : E, T (T v) = v)
    (hR_T : ∀ u v : E, R (T u) (T v) = R u v) (hM_T : ∀ u v : E, M (T u) (T v) = M u v)
    (ha₀ : ∀ v : E, R a₀ v = lam * M a₀ v) (v : E) :
    R (a₀ + T a₀) v = lam * M (a₀ + T a₀) v := by
  have hneg : R (T a₀) v = lam * M (T a₀) v := by
    have h := ha₀ (T v); rwa [← hR_T a₀ (T v), ← hM_T a₀ (T v), hTT v] at h
  rw [bilin_add_left, bilin_add_left, ha₀ v, hneg, mul_add]

private lemma abstract_grad_sub_alpha_bdry_le_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G B : E →L[ℝ] E →L[ℝ] ℝ) (c₁ u : E) (s : ℝ)
    (hG_symm : G c₁ u = G u c₁) (hB_symm : B c₁ u = B u c₁)
    (hGc₁ : G c₁ c₁ = 0) (hGu : G c₁ u = 0)
    (hBc₁ : 0 ≤ B c₁ c₁) (hBcu : B c₁ u = 0)
    (hgrad_le : G u u ≤ s * B u u) (hs_nn : 0 ≤ s) (a b : ℝ) :
    G (a • c₁ + b • u) (a • c₁ + b • u) + (-s) * B (a • c₁ + b • u) (a • c₁ + b • u) ≤ 0 := by
  rw [bilin_add_smul_self G a b c₁ u hG_symm, bilin_add_smul_self B a b c₁ u hB_symm]
  simp only [hGc₁, hGu, hBcu, mul_zero, zero_add, add_zero]
  nlinarith only [mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg b),
    show 0 ≤ a ^ 2 * s * B c₁ c₁ by positivity]

end AbstractBilinear

/-! ### 1. Discrete Weighted Robin Spectrum and Variational Eigenvalues -/

section WeightedRobinSpectrum

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

private lemma linIndep_of_mass_orth {u₀ u₁ : W1p volume Ω 2} (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (horth : weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ u₁ = 0) :
    LinearIndependent ℝ ![u₀, u₁] :=
  linIndep_of_symm_bilin_orth
    (weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
    (weightedMassFormL_self_pos Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw hu₀)
    (weightedMassFormL_self_pos Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw hu₁)
    horth (by rw [weightedMassFormL_symm]; exact horth)

/-- **Discrete weighted Robin spectral resolution**: on any nonempty bounded Lipschitz domain
`Ω ⊆ ℝᵐ` with continuous positive weight `w` and Robin parameter `α : ℝ`, there exist an
`ℕ`-indexed orthonormal basis `basis` of `L²(Ω; w dx)`, a nondecreasing divergent eigenvalue
sequence `lam : ℕ → ℝ`, and eigenfunctions `u : ℕ → W^{1,2}(Ω)` such that
`weightedValueL (u k) = basis k` and
`weightedRobinFormL α (u k) v = lam k * weightedMassFormL (u k) v` for all `v ∈ W^{1,2}(Ω)`. -/
theorem exists_hilbertBasis_nat_weightedRobin
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
      (lam : ℕ → ℝ) (u : ℕ → W1p volume Ω 2),
      Monotone lam ∧ Tendsto lam atTop atTop ∧ (∀ k, u k ≠ 0) ∧
      (∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k) ∧
      ∀ (k : ℕ) (v : W1p volume Ω 2),
        weightedRobinFormL hΩ w hw α (u k) v =
          lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨M, _, hBM⟩ := exists_pos_isCoercive_weightedRobinFormL_add_smul_mass hΩ w hw α
  have hsymm : ∀ u v : W1p volume Ω 2,
      bilinAddSmul (weightedRobinFormL hΩ w hw α) (weightedMassFormL Ω hb w hw) M u v =
        bilinAddSmul (weightedRobinFormL hΩ w hw α) (weightedMassFormL Ω hb w hw) M v u :=
    fun u v ↦ (bilinAddSmul_apply _ _ M u v).trans <| (congrArg₂ (fun x y ↦ x + M * y)
      (weightedRobinFormL_symm hΩ w hw α u v) (weightedMassFormL_symm Ω hb w hw u v)).trans
      (bilinAddSmul_apply _ _ M v u).symm
  obtain ⟨basis, mu, u, hmu_mono, hmu_tend, _, hJu, hBeq, -, -⟩ :=
    hBM.exists_hilbertBasis_nat_monotone
      (isCompactOperator_weightedValueL hΩ w hw) (denseRange_weightedValueL Ω hb w hw) hsymm
      (not_finiteDimensional_weightedL2 Ω hb w hw (dim_pos_of_isBoundedLipschitzDomain hΩ) hne)
  refine ⟨basis, fun k ↦ mu k - M, u,
    fun _ _ hij ↦ sub_le_sub_right (hmu_mono hij) M, hmu_tend.atTop_add tendsto_const_nhds,
    fun k h0 ↦ ?_, hJu, fun k v ↦ ?_⟩
  · have h1 : ‖weightedValueL Ω hb w hw (u k)‖ = 1 :=
      (congrArg norm (hJu k)).trans (basis.orthonormal.1 k)
    rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
  · have ha := (bilinAddSmul_apply (weightedRobinFormL hΩ w hw α)
      (weightedMassFormL Ω hb w hw) M (u k) v).symm.trans (hBeq k v)
    have h' := ha.trans (congrArg (mu k * ·) (inner_weightedValueL Ω hb w hw (u k) v))
    exact (eq_sub_of_add_eq h').trans (sub_mul (mu k) M _).symm

private lemma constrained_robin_rayleigh_le (α : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v)
    (n : ℕ) {v : W1p volume Ω 2}
    (hv : ∀ i < n, weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v (u i) =
      0) :
    lam n * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v ≤
      weightedRobinFormL hΩ w hw α v v := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨M, _, hBM⟩ := exists_pos_isCoercive_weightedRobinFormL_add_smul_mass hΩ w hw α
  exact abstract_constrained_rayleigh_le (weightedRobinFormL hΩ w hw α)
    (weightedMassFormL Ω hb w hw) (weightedValueL Ω hb w hw) M hBM
    (weightedRobinFormL_symm hΩ w hw α) (weightedMassFormL_symm Ω hb w hw)
    (inner_weightedValueL Ω hb w hw) basis hlam_mono hu_J hu_eq n hv

private lemma span_first_two_robin_bound (α : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v) :
    2 ≤ Module.finrank ℝ (Submodule.span ℝ ({u 0, u 1} : Set (W1p volume Ω 2))) ∧
      ∀ v ∈ Submodule.span ℝ ({u 0, u 1} : Set (W1p volume Ω 2)),
        weightedRobinFormL hΩ w hw α v v ≤
          lam 1 * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  let Mform := weightedMassFormL Ω hb w hw
  have hm00 : Mform (u 0) (u 0) = 1 := (inner_weightedValueL Ω hb w hw (u 0) (u 0)).symm.trans <|
    by rw [hu_J 0, real_inner_self_eq_norm_sq, basis.orthonormal.1 0, one_pow]
  have hm11 : Mform (u 1) (u 1) = 1 := (inner_weightedValueL Ω hb w hw (u 1) (u 1)).symm.trans <|
    by rw [hu_J 1, real_inner_self_eq_norm_sq, basis.orthonormal.1 1, one_pow]
  have hm01 : Mform (u 0) (u 1) = 0 := (inner_weightedValueL Ω hb w hw (u 0) (u 1)).symm.trans <|
    by rw [hu_J 0, hu_J 1]; exact basis.orthonormal.inner_eq_zero (by omega)
  have hm10 : Mform (u 1) (u 0) = 0 := (weightedMassFormL_symm Ω hb w hw (u 1) (u 0)).trans hm01
  have hu0 : u 0 ≠ 0 := fun h0 ↦ by
    have h00 := (congrArg (fun z ↦ Mform z (u 0)) h0).symm.trans hm00
    rw [bilin_zero_left] at h00; exact zero_ne_one h00
  have hu1 : u 1 ≠ 0 := fun h0 ↦ by
    have h11 := (congrArg (fun z ↦ Mform z (u 1)) h0).symm.trans hm11
    rw [bilin_zero_left] at h11; exact zero_ne_one h11
  refine ⟨(finrank_span_pair_of_linIndep (linIndep_of_mass_orth hΩ w hw hu0 hu1 hm01)).ge,
    fun v hv ↦ ?_⟩
  rw [Submodule.mem_span_pair] at hv; rcases hv with ⟨a, b, rfl⟩
  have hr00 : weightedRobinFormL hΩ w hw α (u 0) (u 0) = lam 0 :=
    (hu_eq 0 (u 0)).trans (by rw [hm00, mul_one])
  have hr11 : weightedRobinFormL hΩ w hw α (u 1) (u 1) = lam 1 :=
    (hu_eq 1 (u 1)).trans (by rw [hm11, mul_one])
  have hr01 : weightedRobinFormL hΩ w hw α (u 0) (u 1) = 0 :=
    (hu_eq 0 (u 1)).trans (by rw [hm01, mul_zero])
  have hR_exp := bilin_add_smul_self (weightedRobinFormL hΩ w hw α) a b (u 0) (u 1)
    (weightedRobinFormL_symm hΩ w hw α (u 0) (u 1))
  have hM_exp := bilin_add_smul_self Mform a b (u 0) (u 1)
    (weightedMassFormL_symm Ω hb w hw (u 0) (u 1))
  have hR : weightedRobinFormL hΩ w hw α (a • u 0 + b • u 1) (a • u 0 + b • u 1) =
      a ^ 2 * lam 0 + b ^ 2 * lam 1 := by
    have h00 := congrArg (a ^ 2 * ·) hr00; have h01 := congrArg (2 * a * b * ·) hr01
    have h11 := congrArg (b ^ 2 * ·) hr11; linarith only [hR_exp, h00, h01, h11]
  have hM : Mform (a • u 0 + b • u 1) (a • u 0 + b • u 1) = a ^ 2 + b ^ 2 := by
    have h00 := congrArg (a ^ 2 * ·) hm00; have h01 := congrArg (2 * a * b * ·) hm01
    have h11 := congrArg (b ^ 2 * ·) hm11; linarith only [hM_exp, h00, h01, h11]
  have hineq : a ^ 2 * lam 0 + b ^ 2 * lam 1 ≤ lam 1 * (a ^ 2 + b ^ 2) := by
    nlinarith only [hlam_mono (show 0 ≤ 1 by omega), sq_nonneg a, sq_nonneg b]
  exact hR.trans_le (hineq.trans_eq (congrArg (lam 1 * ·) hM).symm)

/-- **First weighted Robin eigenvalue** `λ_{1,α}(Ω; w)`, defined canonically as the infimum of the
weighted Robin Rayleigh quotient over nonzero `u ∈ W^{1,2}(Ω)`. -/
def weightedRobinFirstEig (α : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
    weightedRobinFormL hΩ w hw α u u /
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u = r }

/-- Definitional formula for `weightedRobinFirstEig`. -/
theorem weightedRobinFirstEig_def (α : ℝ) :
    weightedRobinFirstEig hΩ w hw α =
      sInf { r : ℝ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
        weightedRobinFormL hΩ w hw α u u /
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u = r } := by
  rfl

/-- **Second weighted Robin eigenvalue** `λ_{2,α}(Ω; w)`, defined canonically via the
Courant–Fischer 2-dimensional min-max variational principle. -/
def weightedRobinSecondEig (α : ℝ) : ℝ :=
  sInf { μ : ℝ | ∃ S : Submodule ℝ (W1p volume Ω 2), 2 ≤ Module.finrank ℝ S ∧
    ∀ u ∈ S, weightedRobinFormL hΩ w hw α u u ≤
      μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u }

/-- Definitional formula for `weightedRobinSecondEig`. -/
theorem weightedRobinSecondEig_def (α : ℝ) :
    weightedRobinSecondEig hΩ w hw α =
      sInf { μ : ℝ | ∃ S : Submodule ℝ (W1p volume Ω 2), 2 ≤ Module.finrank ℝ S ∧
        ∀ u ∈ S, weightedRobinFormL hΩ w hw α u u ≤
          μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u } := by rfl

private lemma isLeast_robin_rayleigh_of_hilbertBasis (α : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2} (hu_ne : ∀ k, u k ≠ 0)
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v) :
    IsLeast { r : ℝ | ∃ v : W1p volume Ω 2, v ≠ 0 ∧
      weightedRobinFormL hΩ w hw α v v /
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v = r }
      (lam 0) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  split_ands
  · refine ⟨u 0, hu_ne 0, ?_⟩
    exact (congrArg (· / weightedMassFormL Ω hb w hw (u 0) (u 0)) (hu_eq 0 (u 0))).trans
      (mul_div_cancel_right₀ _ (weightedMassFormL_self_pos Ω hb w hw (hu_ne 0)).ne')
  · rintro _ ⟨v, hv, rfl⟩
    exact (le_div_iff₀ (weightedMassFormL_self_pos Ω hb w hw hv)).mpr
      (constrained_robin_rayleigh_le hΩ w hw α basis hlam_mono hu_J hu_eq 0
        (fun i hi ↦ absurd hi (Nat.not_lt_zero i)))

/-- In any weighted Robin eigenbasis `(basis, lam, u)`, `weightedRobinFirstEig = lam 0`. -/
theorem weightedRobinFirstEig_eq_of_hilbertBasis (α : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2} (hu_ne : ∀ k, u k ≠ 0)
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v) :
    weightedRobinFirstEig hΩ w hw α = lam 0 :=
  (isLeast_robin_rayleigh_of_hilbertBasis hΩ w hw α basis hlam_mono hu_ne hu_J hu_eq).csInf_eq

/-- **Rayleigh principle for `λ_{1,α}`**. -/
theorem isLeast_weightedRobinFirstEig_rayleigh
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    IsLeast { r : ℝ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
      weightedRobinFormL hΩ w hw α u u /
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u = r }
      (weightedRobinFirstEig hΩ w hw α) := by
  obtain ⟨basis, lam, u, hmono, _, hu_ne, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  rw [weightedRobinFirstEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_ne hu_J hu_eq]
  exact isLeast_robin_rayleigh_of_hilbertBasis hΩ w hw α basis hmono hu_ne hu_J hu_eq

/-- Variational lower bound `λ_{1,α} ∫_Ω w u² ≤ B_α(u, u)` for every `u ∈ W^{1,2}(Ω)`. -/
theorem weightedRobinFirstEig_mul_le
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) (u : W1p volume Ω 2) :
    weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u ≤
      weightedRobinFormL hΩ w hw α u u := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (le_div_iff₀
      (weightedMassFormL_self_pos Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw hu)).mp <|
      (isLeast_weightedRobinFirstEig_rayleigh hΩ w hw hne α).2 ⟨u, hu, rfl⟩

/-- Attainment of `λ_{1,α}` by a nonzero Robin eigenfunction. -/
theorem exists_weightedRobinFirstEig_eigenfunction
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    ∃ u : W1p volume Ω 2, u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ w hw α u v =
        weightedRobinFirstEig hΩ w hw α *
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u v := by
  obtain ⟨basis, lam, u, hmono, _, hu_ne, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  rw [weightedRobinFirstEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_ne hu_J hu_eq]
  exact ⟨u 0, hu_ne 0, hu_eq 0⟩

private lemma lam1_le_of_finrank (α μ : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v)
    {S : Submodule ℝ (W1p volume Ω 2)} (hS : 2 ≤ Module.finrank ℝ S)
    (hμ : ∀ v ∈ S, weightedRobinFormL hΩ w hw α v v ≤
      μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v) : lam 1 ≤ μ := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨v, hvS, hv_ne, hv_orth⟩ := exists_ne_zero_in_submodule_ker hS
    ((weightedMassFormL Ω hb w hw).flip (u 0)).toLinearMap
  have hv0 : weightedMassFormL Ω hb w hw v (u 0) = 0 := by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply] using hv_orth
  have hlow := constrained_robin_rayleigh_le hΩ w hw α basis hlam_mono hu_J hu_eq 1 (v := v)
    (fun i hi ↦ (show i = 0 by omega) ▸ hv0)
  exact le_of_mul_le_mul_right (hlow.trans (hμ v hvS))
    (weightedMassFormL_self_pos Ω hb w hw hv_ne)

/-- In any weighted Robin eigenbasis `(basis, lam, u)`, `weightedRobinSecondEig = lam 1`. -/
theorem weightedRobinSecondEig_eq_of_hilbertBasis (α : ℝ)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hlam_mono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v) :
    weightedRobinSecondEig hΩ w hw α = lam 1 :=
  IsLeast.csInf_eq ⟨⟨Submodule.span ℝ ({u 0, u 1} : Set (W1p volume Ω 2)),
    span_first_two_robin_bound hΩ w hw α basis hlam_mono hu_J hu_eq⟩,
    fun _ ⟨_, hS, hμ⟩ ↦ lam1_le_of_finrank hΩ w hw α _ basis hlam_mono hu_J hu_eq hS hμ⟩

/-- **Courant–Fischer 2-dimensional upper bound** for `λ_{2,α}`: if `S ≤ W^{1,2}(Ω)` satisfies
`2 ≤ finrank ℝ S` and `B_α(u, u) ≤ μ ∫_Ω w u²` for all `u ∈ S`, then `λ_{2,α} ≤ μ`. -/
theorem weightedRobinSecondEig_le_of_finrank
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (α μ : ℝ) {S : Submodule ℝ (W1p volume Ω 2)} (hS : 2 ≤ Module.finrank ℝ S)
    (hμ : ∀ u ∈ S, weightedRobinFormL hΩ w hw α u u ≤
      μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u) :
    weightedRobinSecondEig hΩ w hw α ≤ μ := by
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  rw [weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_J hu_eq]
  exact lam1_le_of_finrank hΩ w hw α μ basis hmono hu_J hu_eq hS hμ

/-- Ordering `λ_{1,α} ≤ λ_{2,α}` between the first two weighted Robin eigenvalues. -/
theorem weightedRobinFirstEig_le_weightedRobinSecondEig
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    weightedRobinFirstEig hΩ w hw α ≤ weightedRobinSecondEig hΩ w hw α := by
  obtain ⟨basis, lam, u, hmono, _, hu_ne, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  rw [weightedRobinFirstEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_ne hu_J hu_eq,
    weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_J hu_eq]
  exact hmono (by omega)

/-- Attainment of `λ_{2,α}` by a nonzero eigenfunction orthogonal to a first eigenfunction. -/
theorem exists_weightedRobinSecondEig_eigenfunction
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    ∃ u₀ u₁ : W1p volume Ω 2, u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ u₁ = 0 ∧
      (∀ v : W1p volume Ω 2,
        weightedRobinFormL hΩ w hw α u₀ v =
          weightedRobinFirstEig hΩ w hw α *
            weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v) ∧
      ∀ v : W1p volume Ω 2,
        weightedRobinFormL hΩ w hw α u₁ v =
          weightedRobinSecondEig hΩ w hw α *
            weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₁ v := by
  obtain ⟨basis, lam, u, hmono, _, hu_ne, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  have h1 := weightedRobinFirstEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_ne hu_J hu_eq
  have h2 := weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_J hu_eq
  refine ⟨u 0, u 1, hu_ne 0, hu_ne 1, ?_,
    fun v ↦ (hu_eq 0 v).trans (congrArg (· * _) h1.symm),
    fun v ↦ (hu_eq 1 v).trans (congrArg (· * _) h2.symm)⟩
  exact (inner_weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u 0)
    (u 1)).symm.trans <| by
    rw [hu_J 0, hu_J 1]; exact basis.orthonormal.inner_eq_zero (by omega)

private lemma weightedRobinSecondEig_le_rayleigh_of_orth
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ)
    {u₀ v : W1p volume Ω 2} (hu₀_ne : u₀ ≠ 0) (hv_ne : v ≠ 0)
    (hu₀_eq : ∀ z : W1p volume Ω 2,
      weightedRobinFormL hΩ w hw α u₀ z =
        weightedRobinFirstEig hΩ w hw α *
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ z)
    (hv_orth : weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v u₀ = 0) :
    weightedRobinSecondEig hΩ w hw α ≤
      weightedRobinFormL hΩ w hw α v v /
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  have hmv := weightedMassFormL_self_pos Ω hb w hw hv_ne
  have horth_sym : weightedMassFormL Ω hb w hw u₀ v = 0 :=
    (weightedMassFormL_symm Ω hb w hw u₀ v).trans hv_orth
  refine weightedRobinSecondEig_le_of_finrank hΩ w hw hne α
    (weightedRobinFormL hΩ w hw α v v / weightedMassFormL Ω hb w hw v v)
    (S := Submodule.span ℝ ({u₀, v} : Set (W1p volume Ω 2)))
    (finrank_span_pair_of_linIndep
      (linIndep_of_mass_orth hΩ w hw hu₀_ne hv_ne horth_sym)).ge fun z hz ↦ ?_
  exact abstract_span_pair_le_of_orth (weightedRobinFormL hΩ w hw α)
    (weightedMassFormL Ω hb w hw) (weightedRobinFormL_symm hΩ w hw α u₀ v)
    (weightedMassFormL_symm Ω hb w hw u₀ v) (weightedMassFormL_self_nonneg Ω hb w hw u₀)
    hmv (hu₀_eq u₀) horth_sym ((hu₀_eq v).trans (by rw [horth_sym, mul_zero]))
    ((isLeast_weightedRobinFirstEig_rayleigh hΩ w hw hne α).2 ⟨v, hv_ne, rfl⟩) hz

private lemma exists_weightedRobinSecondEig_orth_rayleigh_of_basis
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ)
    {u₀ : W1p volume Ω 2} (hu₀_ne : u₀ ≠ 0)
    (hu₀_eq : ∀ v : W1p volume Ω 2, weightedRobinFormL hΩ w hw α u₀ v =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedVolumeMeasure Ω w)))
    {lam : ℕ → ℝ} (hmono : Monotone lam) {u : ℕ → W1p volume Ω 2}
    (hu_J : ∀ k, weightedValueL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) = basis k)
    (hu_eq : ∀ (k : ℕ) (v : W1p volume Ω 2),
      weightedRobinFormL hΩ w hw α (u k) v =
        lam k * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw (u k) v) :
    ∃ v : W1p volume Ω 2, v ≠ 0 ∧
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v u₀ = 0 ∧
      weightedRobinFormL hΩ w hw α v v /
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v =
        weightedRobinSecondEig hΩ w hw α := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  have hspan := span_first_two_robin_bound hΩ w hw α basis hmono hu_J hu_eq
  obtain ⟨v, hvS, hv_ne, hv_orth⟩ := exists_ne_zero_in_submodule_ker hspan.1
    ((weightedMassFormL Ω hb w hw).flip u₀).toLinearMap
  have hv_orth' : weightedMassFormL Ω hb w hw v u₀ = 0 := hv_orth
  have h2 := weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_J hu_eq
  have hle_ray := weightedRobinSecondEig_le_rayleigh_of_orth
    hΩ w hw hne α hu₀_ne hv_ne hu₀_eq hv_orth'
  rw [h2] at hle_ray
  have hray : weightedRobinFormL hΩ w hw α v v / weightedMassFormL Ω hb w hw v v = lam 1 :=
    le_antisymm ((div_le_iff₀ (weightedMassFormL_self_pos Ω hb w hw hv_ne)).mpr
      (hspan.2 v hvS)) hle_ray
  exact ⟨v, hv_ne, hv_orth', hray.trans h2.symm⟩

private lemma exists_weightedRobinSecondEig_orth_rayleigh_witness
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ)
    {u₀ : W1p volume Ω 2} (hu₀_ne : u₀ ≠ 0)
    (hu₀_eq : ∀ v : W1p volume Ω 2, weightedRobinFormL hΩ w hw α u₀ v =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v) :
    ∃ v : W1p volume Ω 2, v ≠ 0 ∧
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v u₀ = 0 ∧
      weightedRobinFormL hΩ w hw α v v /
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v =
        weightedRobinSecondEig hΩ w hw α := by
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  exact exists_weightedRobinSecondEig_orth_rayleigh_of_basis
    hΩ w hw hne α hu₀_ne hu₀_eq basis hmono hu_J hu_eq

/-- **Orthogonal Rayleigh characterization of `λ_{2,α}`**: for any nonzero first eigenfunction
`u₀` at `λ_{1,α}`, `λ_{2,α}` is the minimum of `B_α(v, v) / ∫_Ω w v²` over nonzero `v` orthogonal
to `u₀` in `L²(Ω; w dx)`. -/
theorem isLeast_weightedRobinSecondEig_orth_rayleigh
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ)
    {u₀ : W1p volume Ω 2} (hu₀_ne : u₀ ≠ 0)
    (hu₀_eq : ∀ v : W1p volume Ω 2, weightedRobinFormL hΩ w hw α u₀ v =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v) :
    IsLeast { r : ℝ | ∃ v : W1p volume Ω 2, v ≠ 0 ∧
      weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v u₀ = 0 ∧
      weightedRobinFormL hΩ w hw α v v /
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v = r }
      (weightedRobinSecondEig hΩ w hw α) :=
  ⟨exists_weightedRobinSecondEig_orth_rayleigh_witness hΩ w hw hne α hu₀_ne hu₀_eq,
    by rintro _ ⟨v, hv_ne, hv_orth, rfl⟩
       exact weightedRobinSecondEig_le_rayleigh_of_orth hΩ w hw hne α hu₀_ne hv_ne hu₀_eq hv_orth⟩

/-- Multiplicative orthogonal Rayleigh bound `λ_{2,α} ∫_Ω w v² ≤ B_α(v, v)` for every `v`
`w`-orthogonal to a nonzero first eigenfunction `u₀`. -/
theorem weightedRobinSecondEig_mul_le_of_orth
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ)
    {u₀ v : W1p volume Ω 2} (hu₀_ne : u₀ ≠ 0)
    (hu₀_eq : ∀ z : W1p volume Ω 2, weightedRobinFormL hΩ w hw α u₀ z =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ z)
    (hv_orth : weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v u₀ = 0) :
    weightedRobinSecondEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v ≤
      weightedRobinFormL hΩ w hw α v v := by
  by_cases hv : v = 0
  · subst hv; simp
  exact (le_div_iff₀
    (weightedMassFormL_self_pos Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw hv)).mp <|
    weightedRobinSecondEig_le_rayleigh_of_orth hΩ w hw hne α hu₀_ne hv hu₀_eq hv_orth

/-- **Monotonicity of `λ_{1,α}` in `α`**. -/
theorem monotone_weightedRobinFirstEig (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    Monotone (fun α ↦ weightedRobinFirstEig hΩ w hw α) := by
  intro α₁ α₂ hα
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_weightedRobinFirstEig_eigenfunction hΩ w hw hne α₂
  have h1 := weightedRobinFirstEig_mul_le hΩ w hw hne α₁ u
  have h2 : weightedRobinFormL hΩ w hw α₁ u u ≤ weightedRobinFormL hΩ w hw α₂ u u := by
    linarith only [weightedRobinFormL_apply hΩ w hw α₁ u u, weightedRobinFormL_apply hΩ w hw α₂ u u,
      mul_le_mul_of_nonneg_right hα (weightedBoundaryFormL_self_nonneg hΩ w hw u)]
  exact le_of_mul_le_mul_right (h1.trans (h2.trans_eq (hu_eq u)))
    (weightedMassFormL_self_pos Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw hu_ne)

/-- **Monotonicity of `λ_{2,α}` in `α`**. -/
theorem monotone_weightedRobinSecondEig (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    Monotone (fun α ↦ weightedRobinSecondEig hΩ w hw α) := by
  intro α₁ α₂ hα
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α₂
  dsimp only; rw [weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α₂ basis hmono hu_J hu_eq]
  obtain ⟨hfr, hbd⟩ := span_first_two_robin_bound hΩ w hw α₂ basis hmono hu_J hu_eq
  refine weightedRobinSecondEig_le_of_finrank hΩ w hw hne α₁ (lam 1) hfr fun v hv ↦ ?_
  have hle : weightedRobinFormL hΩ w hw α₁ v v ≤ weightedRobinFormL hΩ w hw α₂ v v := by
    linarith only [weightedRobinFormL_apply hΩ w hw α₁ v v, weightedRobinFormL_apply hΩ w hw α₂ v v,
      mul_le_mul_of_nonneg_right hα (weightedBoundaryFormL_self_nonneg hΩ w hw v)]
  exact hle.trans (hbd v hv)

private lemma weightedBoundaryFormL_le_of_weightedRobinFormL_le (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α μ : ℝ), -R ≤ α → ∀ u : W1p volume Ω 2,
      weightedRobinFormL hΩ w hw α u u ≤
        μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u →
      weightedBoundaryFormL hΩ w hw u u ≤ K * (max μ 0 + 1) *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨M, _, γ, hγ, hcoerc⟩ :=
    exists_pos_isCoercive_weightedRobinFormL_add_smul_mass hΩ w hw (-R)
  let B0 := weightedBoundaryFormL hΩ w hw
  let C : ℝ := ‖B0‖; have hC_nn : 0 ≤ C := norm_nonneg B0
  refine ⟨(C / γ) * max 1 M, by positivity, fun α μ hα u hu ↦ ?_⟩
  have hu' : weightedRobinFormL hΩ w hw α u u ≤ μ * weightedMassFormL Ω hb w hw u u := hu
  have htr_norm : B0 u u ≤ C * ‖u‖ ^ 2 :=
    (le_abs_self _).trans <| by simpa only [Real.norm_eq_abs, sq, mul_assoc] using B0.le_opNorm₂ u u
  have hcoerc_u : γ * ‖u‖ ^ 2 ≤
      weightedRobinFormL hΩ w hw (-R) u u + M * weightedMassFormL Ω hb w hw u u := by
    have h := (hcoerc u).trans_eq (bilinAddSmul_apply (weightedRobinFormL hΩ w hw (-R))
      (weightedMassFormL Ω hb w hw) M u u)
    linarith only [h, show γ * ‖u‖ * ‖u‖ = γ * ‖u‖ ^ 2 by ring]
  have hR_le : weightedRobinFormL hΩ w hw (-R) u u ≤ weightedRobinFormL hΩ w hw α u u := by
    have h1 := weightedRobinFormL_apply hΩ w hw (-R) u u
    have h2 := weightedRobinFormL_apply hΩ w hw α u u
    have hmul := mul_le_mul_of_nonneg_right hα (weightedBoundaryFormL_self_nonneg hΩ w hw u)
    linarith only [h1, h2, hmul]
  have hnorm_sq : ‖u‖ ^ 2 ≤ ((μ + M) / γ) * weightedMassFormL Ω hb w hw u u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]; linarith only [hcoerc_u, hR_le, hu']
  have hmuM : μ + M ≤ max 1 M * (max μ 0 + 1) := by
    nlinarith only [le_max_left 1 M, le_max_right 1 M, le_max_left μ 0, le_max_right μ 0]
  have h1 := htr_norm.trans (mul_le_mul_of_nonneg_left hnorm_sq hC_nn)
  let Mval := weightedMassFormL Ω hb w hw u u
  have h2' : (C / γ) * (μ + M) * Mval ≤ (C / γ) * (max 1 M * (max μ 0 + 1)) * Mval :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmuM (div_nonneg hC_nn hγ.le))
      (weightedMassFormL_self_nonneg Ω hb w hw u)
  have ha1 : C * (((μ + M) / γ) * Mval) = (C / γ) * (μ + M) * Mval := by ring
  have ha2 : (C / γ) * (max 1 M * (max μ 0 + 1)) * Mval =
      (C / γ) * max 1 M * (max μ 0 + 1) * Mval := by ring
  linarith only [h1, h2', ha1, ha2]

private lemma continuous_of_monotone_local_lip {f : ℝ → ℝ} (hmono : Monotone f)
    (hlip : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ α₁ α₂ : ℝ, -R ≤ α₁ → α₁ ≤ α₂ → α₂ ≤ R →
      f α₂ - f α₁ ≤ L * (α₂ - α₁)) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro α₀
  obtain ⟨L, hL, hstep⟩ := hlip (|α₀| + 1)
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / (L + 1)), lt_min one_pos (div_pos hε (by linarith only [hL])), fun α hα ↦ ?_⟩
  rw [Real.dist_eq] at hα ⊢
  have h1 : |α - α₀| < 1 := hα.trans_le (min_le_left _ _)
  have h2 : |α - α₀| < ε / (L + 1) := hα.trans_le (min_le_right _ _)
  have h0in : -(|α₀| + 1) ≤ α₀ ∧ α₀ ≤ |α₀| + 1 :=
    ⟨by linarith only [neg_abs_le α₀], by linarith only [le_abs_self α₀]⟩
  have hin : -(|α₀| + 1) ≤ α ∧ α ≤ |α₀| + 1 := by
    rw [abs_lt] at h1; exact ⟨by linarith only [h1.1, neg_abs_le α₀],
      by linarith only [h1.2, le_abs_self α₀]⟩
  have habs : |f α - f α₀| ≤ L * |α - α₀| := by
    rcases le_total α₀ α with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep α₀ α h0in.1 hle hin.2
    · rw [abs_sub_comm, abs_sub_comm α α₀,
        abs_of_nonneg (sub_nonneg.mpr (hmono hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep α α₀ hin.1 hle h0in.2
  have hmul : L * |α - α₀| < (L + 1) * (ε / (L + 1)) := by
    nlinarith only [hL, abs_nonneg (α - α₀), h2]
  rw [mul_div_cancel₀ _ (by linarith only [hL] : L + 1 ≠ 0)] at hmul; exact habs.trans_lt hmul

/-- **Continuity of `λ_{1,α}` in `α`**. -/
theorem continuous_weightedRobinFirstEig (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    Continuous (fun α ↦ weightedRobinFirstEig hΩ w hw α) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  refine continuous_of_monotone_local_lip (monotone_weightedRobinFirstEig hΩ w hw hne) fun R ↦ ?_
  obtain ⟨K, hK, hbdry⟩ := weightedBoundaryFormL_le_of_weightedRobinFormL_le hΩ w hw R
  refine ⟨K * (max (weightedRobinFirstEig hΩ w hw R) 0 + 1), by positivity,
    fun α₁ α₂ h1 h12 h2 ↦ ?_⟩
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_weightedRobinFirstEig_eigenfunction hΩ w hw hne α₁
  have huu : weightedRobinFormL hΩ w hw α₁ u u =
      weightedRobinFirstEig hΩ w hw α₁ * weightedMassFormL Ω hb w hw u u := hu_eq u
  have hmv := weightedMassFormL_self_pos Ω hb w hw hu_ne
  have hlow : weightedRobinFirstEig hΩ w hw α₂ * weightedMassFormL Ω hb w hw u u ≤
      weightedRobinFormL hΩ w hw α₂ u u := weightedRobinFirstEig_mul_le hΩ w hw hne α₂ u
  have hRu : weightedRobinFormL hΩ w hw α₁ u u ≤
      weightedRobinFirstEig hΩ w hw R * weightedMassFormL Ω hb w hw u u :=
    huu.trans_le <| mul_le_mul_of_nonneg_right
      (monotone_weightedRobinFirstEig hΩ w hw hne (h12.trans h2)) hmv.le
  have hbu : weightedBoundaryFormL hΩ w hw u u ≤
      K * (max (weightedRobinFirstEig hΩ w hw R) 0 + 1) * weightedMassFormL Ω hb w hw u u :=
    hbdry α₁ (weightedRobinFirstEig hΩ w hw R) h1 u hRu
  have hdiff : weightedRobinFormL hΩ w hw α₂ u u = weightedRobinFormL hΩ w hw α₁ u u +
      (α₂ - α₁) * weightedBoundaryFormL hΩ w hw u u := by
    have hα₁ := weightedRobinFormL_apply hΩ w hw α₁ u u
    have hα₂ := weightedRobinFormL_apply hΩ w hw α₂ u u
    linarith only [hα₁, hα₂]
  have hmul := mul_le_mul_of_nonneg_left hbu (sub_nonneg.mpr h12)
  have hbound : weightedRobinFirstEig hΩ w hw α₂ * weightedMassFormL Ω hb w hw u u ≤
      (weightedRobinFirstEig hΩ w hw α₁ +
        K * (max (weightedRobinFirstEig hΩ w hw R) 0 + 1) * (α₂ - α₁)) *
        weightedMassFormL Ω hb w hw u u := by linarith only [hlow, hdiff, huu, hmul]
  linarith only [le_of_mul_le_mul_right hbound hmv]

/-- **Continuity of `λ_{2,α}` in `α`**. -/
theorem continuous_weightedRobinSecondEig (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    Continuous (fun α ↦ weightedRobinSecondEig hΩ w hw α) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  refine continuous_of_monotone_local_lip (monotone_weightedRobinSecondEig hΩ w hw hne) fun R ↦ ?_
  obtain ⟨K, hK, hbdry⟩ := weightedBoundaryFormL_le_of_weightedRobinFormL_le hΩ w hw R
  refine ⟨K * (max (weightedRobinSecondEig hΩ w hw R) 0 + 1), by positivity,
    fun α₁ α₂ h1 h12 h2 ↦ ?_⟩
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α₁
  have hlam1 := weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α₁ basis hmono hu_J hu_eq
  obtain ⟨hfr, hbd⟩ := span_first_two_robin_bound hΩ w hw α₁ basis hmono hu_J hu_eq
  have hup := weightedRobinSecondEig_le_of_finrank hΩ w hw hne α₂
    (weightedRobinSecondEig hΩ w hw α₁ +
      K * (max (weightedRobinSecondEig hΩ w hw R) 0 + 1) * (α₂ - α₁)) hfr fun v hv ↦ ?_
  · linarith only [hup]
  · have hR1 : weightedRobinFormL hΩ w hw α₁ v v ≤
        weightedRobinSecondEig hΩ w hw α₁ * weightedMassFormL Ω hb w hw v v :=
      hlam1.symm ▸ hbd v hv
    have hbv : weightedBoundaryFormL hΩ w hw v v ≤
        K * (max (weightedRobinSecondEig hΩ w hw R) 0 + 1) * weightedMassFormL Ω hb w hw v v :=
      hbdry α₁ (weightedRobinSecondEig hΩ w hw R) h1 v (hR1.trans (mul_le_mul_of_nonneg_right
        (monotone_weightedRobinSecondEig hΩ w hw hne (h12.trans h2))
        (weightedMassFormL_self_nonneg Ω hb w hw v)))
    have hdiff : weightedRobinFormL hΩ w hw α₂ v v = weightedRobinFormL hΩ w hw α₁ v v +
        (α₂ - α₁) * weightedBoundaryFormL hΩ w hw v v := by
      have hα₁ := weightedRobinFormL_apply hΩ w hw α₁ v v
      have hα₂ := weightedRobinFormL_apply hΩ w hw α₂ v v
      linarith only [hα₁, hα₂]
    have hmul := mul_le_mul_of_nonneg_left hbv (sub_nonneg.mpr h12)
    linarith only [hR1, hmul, hdiff]

end WeightedRobinSpectrum

/-! ### 2. Rayleigh Minimizers, Nonnegative First Eigenfunctions, and Parity Bounds -/

section SymmetryAndMinimizers

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

private lemma eq_zero_of_forall_two_mul_add_sq_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  have hden : 0 < |b| + 1 := by positivity
  have ht := h (-a / (|b| + 1))
  have hexp : 2 * (-a / (|b| + 1)) * a + (-a / (|b| + 1)) ^ 2 * b =
      -(a ^ 2 / (|b| + 1) ^ 2) * (2 * (|b| + 1) - b) := by
    field_simp [hden.ne']; ring
  rw [hexp] at ht
  have hpos1 : 0 < a ^ 2 / (|b| + 1) ^ 2 := div_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hden)
  have hpos2 : 0 < 2 * (|b| + 1) - b := by linarith [le_abs_self b, abs_nonneg b]
  nlinarith

/-- **Rayleigh minimizer characterization**: any `u₀ ∈ W^{1,2}(Ω)` achieving equality
`B_α(u₀, u₀) = λ_{1,α} M(u₀, u₀)` is a weak first Robin eigenfunction satisfying
`B_α(u₀, v) = λ_{1,α} M(u₀, v)` for all `v ∈ W^{1,2}(Ω)`. -/
theorem weightedRobinFormL_eq_of_rayleigh_eq
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) {u₀ : W1p volume Ω 2}
    (hu₀ : weightedRobinFormL hΩ w hw α u₀ u₀ =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ u₀)
    (v : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α u₀ v =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v :=
  abstract_bilin_eq_of_rayleigh_eq (weightedRobinFormL hΩ w hw α)
    (weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw)
    (weightedRobinFormL_symm hΩ w hw α u₀ v)
      (weightedMassFormL_symm Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v)
    (weightedRobinFirstEig_mul_le hΩ w hw hne α) hu₀
    (fun h ↦ eq_zero_of_forall_two_mul_add_sq_mul_nonneg h)

/-- If `u₀` satisfies the first weighted Robin eigenfunction equation, then its Stampacchia modulus
`W1p.abs ENNReal.ofNat_ne_top u₀` also satisfies the first eigenfunction equation. -/
theorem weightedRobinFormL_abs_eq_of_eigenfunction
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) {u₀ : W1p volume Ω 2}
    (hu₀ : ∀ v : W1p volume Ω 2,
      weightedRobinFormL hΩ w hw α u₀ v =
        weightedRobinFirstEig hΩ w hw α *
          weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v)
    (v : W1p volume Ω 2) :
    weightedRobinFormL hΩ w hw α (W1p.abs ENNReal.ofNat_ne_top u₀) v =
      weightedRobinFirstEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw
          (W1p.abs ENNReal.ofNat_ne_top u₀) v :=
  weightedRobinFormL_eq_of_rayleigh_eq hΩ w hw hne α
    ((weightedRobinFormL_abs_self hΩ w hw α u₀).trans <|
      (hu₀ u₀).trans (congrArg (weightedRobinFirstEig hΩ w hw α * ·)
        (weightedMassFormL_abs_self Ω
          (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀).symm)) v

/-- **Existence of an a.e.-nonnegative first weighted Robin eigenfunction**. -/
theorem exists_nonneg_weightedRobinFirstEig_eigenfunction
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) (α : ℝ) :
    ∃ u₀ : W1p volume Ω 2, u₀ ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u₀) ∧
      ∀ v : W1p volume Ω 2,
        weightedRobinFormL hΩ w hw α u₀ v =
          weightedRobinFirstEig hΩ w hw α *
            weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_weightedRobinFirstEig_eigenfunction hΩ w hw hne α
  let a₀ := W1p.abs ENNReal.ofNat_ne_top u
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hu_ne (norm_eq_zero.mp <|
    (W1p.norm_abs ENNReal.ofNat_ne_top u).symm.trans ((congrArg norm h0).trans norm_zero))
  have ha₀_nn : 0 ≤ᵐ[volume.restrict (Ω : Set _)] W1p.value a₀ :=
    (W1p.value_abs_ae ENNReal.ofNat_ne_top u).mono fun x hx ↦ by
      dsimp only [Pi.zero_apply]; rw [hx]; exact abs_nonneg _
  exact ⟨a₀, ha₀_ne, ha₀_nn, weightedRobinFormL_abs_eq_of_eigenfunction hΩ w hw hne α hu_eq⟩

/-- **Existence of an even nonnegative first weighted Robin eigenfunction** on any nonempty
origin-symmetric bounded Lipschitz domain `Ω` with even continuous positive weight `w`. -/
theorem exists_even_weightedRobinFirstEig_eigenfunction
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x) (α : ℝ) :
    ∃ u₀ : W1p volume Ω 2, u₀ ≠ 0 ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u₀) ∧
      negW1pL hsym u₀ = u₀ ∧
      ∀ v : W1p volume Ω 2,
        weightedRobinFormL hΩ w hw α u₀ v =
          weightedRobinFirstEig hΩ w hw α *
            weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨a₀, ha₀_ne, ha₀_nn, ha₀_eq⟩ :=
    exists_nonneg_weightedRobinFirstEig_eigenfunction hΩ w hw hne α
  let u_even := a₀ + negW1pL hsym a₀
  have heven : negW1pL hsym u_even = u_even := by
    dsimp only [u_even]; rw [map_add, negW1pL_apply_negW1pL, add_comm]
  have hmp : MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))
      (volume.restrict (Ω : Set _)) (volume.restrict (Ω : Set _)) := by
    have h1 := (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin m))).measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    have hpre : (Ω : Set (EuclideanSpace ℝ (Fin m))) =
        (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) ⁻¹' (Ω : Set _) := by
      ext x; exact ⟨fun hx ↦ hsym x hx, fun hx ↦ by have h := hsym (-x) hx; rwa [neg_neg] at h⟩
    rwa [← hpre] at h1
  have hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set _)] W1p.value u_even := by
    filter_upwards [W1p.value_add_ae a₀ (negW1pL hsym a₀), ha₀_nn, value_negW1pL_ae hsym a₀,
      hmp.quasiMeasurePreserving.ae ha₀_nn] with x hadd h1 hneg h2
    dsimp only [Pi.zero_apply, Pi.add_apply] at hadd h1 h2 ⊢
    rw [hadd, hneg]; exact add_nonneg h1 h2
  have hu_ne : u_even ≠ 0 := by
    intro h0
    let c₁ := constOneW1p Ω hb; let Mform := weightedMassFormL Ω hb w hw
    have hpos : 0 < Mform a₀ c₁ := weightedMassFormL_constOneW1p_pos_of_nonneg Ω hb w hw ha₀_ne
      ha₀_nn
    have hm_neg : Mform (negW1pL hsym a₀) c₁ = Mform a₀ c₁ :=
      (congrArg (Mform (negW1pL hsym a₀)) (negW1pL_constOneW1p hb hsym).symm).trans
        (weightedMassFormL_negW1pL hb hsym w hw hw_even a₀ c₁)
    have hsum : Mform u_even c₁ = 2 * Mform a₀ c₁ := by
      have hadd := bilin_add_left Mform a₀ (negW1pL hsym a₀) c₁
      dsimp only [u_even]; linarith only [hadd, hm_neg]
    have hzero : Mform u_even c₁ = 0 := (congrArg (fun z ↦ Mform z c₁) h0).trans
      (bilin_zero_left _ _)
    linarith only [hpos, hsum, hzero]
  exact ⟨u_even, hu_ne, hu_nn, heven, abstract_bilin_add_invol_eigenfunction
    (weightedRobinFormL hΩ w hw α) (weightedMassFormL Ω hb w hw)
    (negW1pL hsym) (weightedRobinFirstEig hΩ w hw α) a₀ (negW1pL_apply_negW1pL hsym)
    (weightedRobinFormL_negW1pL hΩ hsym w hw hw_even α)
    (weightedMassFormL_negW1pL hb hsym w hw hw_even) ha₀_eq⟩

/-- Any odd `v` (`negW1pL hsym v = -v`) and even `u` (`negW1pL hsym u = u`) are `w`-orthogonal in
`L²(Ω; w dx)` whenever `w` is even on `closure Ω`. -/
theorem weightedMassFormL_eq_zero_of_odd_even {hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    {v u : W1p volume Ω 2} (hv : negW1pL hsym v = -v) (hu : negW1pL hsym u = u) :
    weightedMassFormL Ω hb w hw v u = 0 := by
  have h := weightedMassFormL_negW1pL hb hsym w hw hw_even v u
  rw [hv, hu, bilin_neg_left] at h; linarith

/-- **Odd trial-function lower bound for `λ_{2,α}`**: on any nonempty origin-symmetric bounded
Lipschitz domain `Ω` with even continuous positive weight `w`, every odd function `v ∈ W^{1,2}(Ω)`
satisfies `λ_{2,α} ∫_Ω w v² ≤ B_α(v, v)`. -/
theorem weightedRobinSecondEig_mul_le_of_odd
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hw_even : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin m))), w (-x) = w x)
    (α : ℝ) {v : W1p volume Ω 2} (hv_odd : negW1pL hsym v = -v) :
    weightedRobinSecondEig hΩ w hw α *
        weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v v ≤
      weightedRobinFormL hΩ w hw α v v := by
  obtain ⟨u_even, hu_ne, _, hu_even, hu_eq⟩ :=
    exists_even_weightedRobinFirstEig_eigenfunction hΩ w hw hne hsym hw_even α
  exact weightedRobinSecondEig_mul_le_of_orth hΩ w hw hne α hu_ne hu_eq
    (weightedMassFormL_eq_zero_of_odd_even w hw hsym hw_even hv_odd hu_even)

end SymmetryAndMinimizers

/-! ### 3. Connected Zero-Gradient Constancy -/

section ConnectedConstancy

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- On a preconnected bounded Lipschitz domain `Ω ⊆ ℝᵐ`, any `u ∈ W^{1,2}(Ω)` with
`W1p.gradient u = 0` equals `c • constOneW1p Ω hΩ.isBounded` for some `c : ℝ`, with both value and
boundary trace equal a.e. to `c`. -/
theorem exists_eq_smul_constOneW1p_of_gradient_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {u : W1p volume Ω 2} (hu : W1p.gradient u = 0) :
    ∃ c : ℝ, u = c • constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] (fun _ ↦ c) ∧
      euclideanFrontierTraceL hΩ u =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
        (fun _ ↦ c) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu
  have hval : W1p.value u =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ c := hc
  have hu_eq : u = c • constOneW1p Ω hb := by
    refine W1p.ext_value (Lp.ext ?_); rw [map_smul]
    filter_upwards [hval, Lp.coeFn_smul c (W1p.value (constOneW1p Ω hb)),
      value_constOneW1p_ae Ω hb] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
  exact ⟨c, hu_eq, hval, euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ continuousOn_const hval⟩

/-- On a connected bounded Lipschitz domain `Ω`, if `W1p.gradient u = 0` and
`weightedBoundaryFormL hΩ w hw u u = 0`, then `u = 0`. -/
theorem eq_zero_of_gradient_eq_zero_of_weightedBoundaryFormL_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    {u : W1p volume Ω 2} (hg : W1p.gradient u = 0)
    (hb : weightedBoundaryFormL hΩ w hw u u = 0) : u = 0 := by
  obtain ⟨c, rfl, -, -⟩ := exists_eq_smul_constOneW1p_of_gradient_eq_zero hΩ hconn.isPreconnected hg
  have hpos := weightedBoundaryFormL_constOneW1p_self_pos hΩ w hw hconn.nonempty
  simp only [map_smul, smul_apply, smul_eq_mul] at hb
  have hc0 : c = 0 := (mul_eq_zero.mp hb).elim id fun hcb ↦ (mul_eq_zero.mp hcb).resolve_right
    hpos.ne'
  rw [hc0, zero_smul]

/-- On a connected bounded Lipschitz domain `Ω`, if `W1p.gradient u = 0` and `u` has zero weighted
boundary average `weightedBoundaryFormL hΩ w hw u (constOneW1p Ω hΩ.isBounded) = 0`, then `u = 0`.
-/
theorem eq_zero_of_gradient_eq_zero_of_orth_constOneW1p
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)
    {u : W1p volume Ω 2} (hg : W1p.gradient u = 0)
    (horth : weightedBoundaryFormL hΩ w hw u
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0) : u = 0 := by
  obtain ⟨c, rfl, -, -⟩ := exists_eq_smul_constOneW1p_of_gradient_eq_zero hΩ hconn.isPreconnected hg
  have hpos := weightedBoundaryFormL_constOneW1p_self_pos hΩ w hw hconn.nonempty
  rw [map_smul, smul_apply, smul_eq_mul] at horth
  rw [(mul_eq_zero.mp horth).resolve_right hpos.ne', zero_smul]

end ConnectedConstancy

/-! ### 4. First Nonzero Weighted Steklov Eigenvalue and Robin–Steklov Variational Duality -/

section SteklovAndDuality

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
  (w : EuclideanSpace ℝ (Fin m) → ℝ)
  (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin m))) w)

/-- **First nonzero weighted Steklov eigenvalue** `σ_1(Ω; w)`, defined as the infimum of the
weighted Steklov quotient `∫_Ω w ‖∇u‖² / ∫_{∂Ω} w (γ_Ω u)²` over `u ∈ W^{1,2}(Ω)` with nonzero
boundary trace and vanishing weighted boundary average against `constOneW1p`. -/
def weightedSteklovFirstEig : ℝ :=
  sInf { r : ℝ | ∃ u : W1p volume Ω 2,
    euclideanFrontierTraceL hΩ u ≠ 0 ∧
    weightedBoundaryFormL hΩ w hw u (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0 ∧
    weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u /
      weightedBoundaryFormL hΩ w hw u u = r }

/-- Definitional formula for `weightedSteklovFirstEig`. -/
theorem weightedSteklovFirstEig_def :
    weightedSteklovFirstEig hΩ w hw =
      sInf { r : ℝ | ∃ u : W1p volume Ω 2,
        euclideanFrontierTraceL hΩ u ≠ 0 ∧
        weightedBoundaryFormL hΩ w hw u (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) =
          0 ∧
        weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u /
          weightedBoundaryFormL hΩ w hw u u = r } := by
  rfl

/-- Nonnegativity `0 ≤ weightedSteklovFirstEig hΩ w hw`. -/
theorem weightedSteklovFirstEig_nonneg : 0 ≤ weightedSteklovFirstEig hΩ w hw := by
  rw [weightedSteklovFirstEig_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, _, rfl⟩
  exact div_nonneg
    (weightedGradFormL_self_nonneg Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u)
    (weightedBoundaryFormL_self_nonneg hΩ w hw u)

/-- Every nonempty bounded Lipschitz domain `Ω ⊆ ℝᵐ` admits an admissible weighted Steklov trial
function `u ∈ W^{1,2}(Ω)` with nonzero boundary trace and zero weighted boundary average. -/
theorem exists_steklov_admissible (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    ∃ u : W1p volume Ω 2, euclideanFrontierTraceL hΩ u ≠ 0 ∧
      weightedBoundaryFormL hΩ w hw u (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) =
        0 := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  let e₀ : EuclideanSpace ℝ (Fin m) :=
    EuclideanSpace.single ⟨0, dim_pos_of_isBoundedLipschitzDomain hΩ⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) := innerSL ℝ e₀
  have hℓ_smul : ∀ t : ℝ, ℓ (t • e₀) = t := fun t ↦ by simp [ℓ, he₀_norm]
  obtain ⟨u_lin, hval_lin, -⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2) hb ℓ
  let c₁ := constOneW1p Ω hb
  have hc₁_pos := weightedBoundaryFormL_constOneW1p_self_pos hΩ w hw hne
  let α₀ : ℝ := weightedBoundaryFormL hΩ w hw u_lin c₁ / weightedBoundaryFormL hΩ w hw c₁ c₁
  let u : W1p volume Ω 2 := u_lin - α₀ • c₁
  have horth : weightedBoundaryFormL hΩ w hw u c₁ = 0 := by
    dsimp only [u, α₀]; rw [bilin_sub_smul_left, div_mul_cancel₀ _ hc₁_pos.ne', sub_self]
  refine ⟨u, fun htr0 ↦ ?_, horth⟩
  have hsm_val : W1p.value (α₀ • c₁) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ α₀ • W1p.value c₁ x := by
    rw [map_smul]; exact Lp.coeFn_smul α₀ (W1p.value c₁)
  have hval_u : W1p.value u =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ℓ x - α₀ := by
    dsimp only [u]
    filter_upwards [W1p.value_sub_ae u_lin (α₀ • c₁), hval_lin, hsm_val,
      value_constOneW1p_ae Ω hb] with x hsub h1 hsm h2
    rw [hsub, Pi.sub_apply, h1, hsm, h2, smul_eq_mul, mul_one]
  have htr_u := euclideanFrontierTraceL_ae_eq_of_continuousOn hΩ
    (ℓ.continuous.sub continuous_const).continuousOn hval_u
  have hae0 : (fun x ↦ ℓ x - α₀) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] fun _ ↦ (0 : ℝ) :=
    htr_u.symm.trans (htr0 ▸ Lp.coeFn_zero ℝ 2 _)
  have heq_fr := eqOn_frontier_of_continuousOn_of_ae_eq hΩ
    (ℓ.continuous.sub continuous_const).continuousOn continuousOn_const hae0
  obtain ⟨x₀, hx₀⟩ := hne
  have hcl_ne : (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))).Nonempty := ⟨x₀, subset_closure hx₀⟩
  obtain ⟨z₁, hz₁_cl, hz₁_min⟩ :=
    hb.isCompact_closure.exists_isMinOn hcl_ne ℓ.continuous.continuousOn
  obtain ⟨z₂, hz₂_cl, hz₂_max⟩ :=
    hb.isCompact_closure.exists_isMaxOn hcl_ne ℓ.continuous.continuousOn
  have hstep_mem : ∀ {x : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
      (hball : ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m)))) (s : ℝ),
      |s| < r → x + s • e₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin m))) := fun hr hball s hs ↦ hball <|
    by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he₀_norm,
      mul_one]
  have hz₁_fr : z₁ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [frontier, Ω.isOpen.interior_eq]; refine ⟨hz₁_cl, fun hz₁Ω ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₁ hz₁Ω
    have hmin : ℓ z₁ ≤ ℓ (z₁ + (-(r / 2)) • e₀) := hz₁_min (subset_closure (hstep_mem hr hball _ <|
      by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith))
    rw [map_add, hℓ_smul] at hmin; linarith
  have hz₂_fr : z₂ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [frontier, Ω.isOpen.interior_eq]; refine ⟨hz₂_cl, fun hz₂Ω ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₂ hz₂Ω
    have hmax : ℓ (z₂ + (r / 2) • e₀) ≤ ℓ z₂ :=
      hz₂_max (subset_closure (hstep_mem hr hball _ (by rw [abs_of_pos (half_pos hr)]; linarith)))
    rw [map_add, hℓ_smul] at hmax; linarith
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hm1 : ℓ z₁ ≤ ℓ (x₀ + (-(r₀ / 2)) • e₀) := hz₁_min (subset_closure (hstep_mem hr₀ hball₀ _ <|
    by rw [abs_neg, abs_of_pos (half_pos hr₀)]; linarith))
  have hm2 : ℓ (x₀ + (r₀ / 2) • e₀) ≤ ℓ z₂ := hz₂_max (subset_closure
    (hstep_mem hr₀ hball₀ _ (by rw [abs_of_pos (half_pos hr₀)]; linarith)))
  rw [map_add, hℓ_smul] at hm1 hm2
  have hf1 : ℓ z₁ - α₀ = 0 := heq_fr hz₁_fr; have hf2 : ℓ z₂ - α₀ = 0 := heq_fr hz₂_fr; linarith

/-- Quotient bound `weightedSteklovFirstEig ≤ Grad(u, u) / Bdry(u, u)` for any admissible `u` with
nonzero boundary trace. -/
theorem weightedSteklovFirstEig_le_div {u : W1p volume Ω 2}
    (htr : euclideanFrontierTraceL hΩ u ≠ 0)
    (horth : weightedBoundaryFormL hΩ w hw u
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0) :
    weightedSteklovFirstEig hΩ w hw ≤
      weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u /
        weightedBoundaryFormL hΩ w hw u u := by
  rw [weightedSteklovFirstEig_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, htr, horth, rfl⟩
  rintro _ ⟨v, _, _, rfl⟩
  exact div_nonneg
    (weightedGradFormL_self_nonneg Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw v)
    (weightedBoundaryFormL_self_nonneg hΩ w hw v)

/-- **Universal multiplicative weighted Steklov inequality**: for every `u ∈ W^{1,2}(Ω)` with zero
weighted boundary average `weightedBoundaryFormL hΩ w hw u (constOneW1p Ω hΩ.isBounded) = 0`,
`weightedSteklovFirstEig hΩ w hw * weightedBoundaryFormL hΩ w hw u u ≤
weightedGradFormL Ω hΩ.isBounded w hw u u`. -/
theorem weightedSteklovFirstEig_mul_le {u : W1p volume Ω 2}
    (horth : weightedBoundaryFormL hΩ w hw u
      (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) = 0) :
    weightedSteklovFirstEig hΩ w hw * weightedBoundaryFormL hΩ w hw u u ≤
      weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u := by
  by_cases htr : euclideanFrontierTraceL hΩ u = 0
  · rw [(weightedBoundaryFormL_self_eq_zero_iff hΩ w hw u).mpr htr, mul_zero]
    exact weightedGradFormL_self_nonneg Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u
  · exact (le_div_iff₀ (weightedBoundaryFormL_self_pos hΩ w hw htr)).mp
      (weightedSteklovFirstEig_le_div hΩ w hw htr horth)

private lemma sInf_ennreal_steklovQuotient_le
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    sInf { q : ℝ≥0∞ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
      weightedBoundaryFormL hΩ w hw u (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) =
        0 ∧
      ENNReal.ofReal (weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u) /
        ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) = q } ≤
      ENNReal.ofReal (weightedSteklovFirstEig hΩ w hw) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨u₀, htr₀, horth₀⟩ := exists_steklov_admissible hΩ w hw hconn.nonempty
  let S_real := { r : ℝ | ∃ u : W1p volume Ω 2, euclideanFrontierTraceL hΩ u ≠ 0 ∧
    weightedBoundaryFormL hΩ w hw u (constOneW1p Ω hb) = 0 ∧
    weightedGradFormL Ω hb w hw u u / weightedBoundaryFormL hΩ w hw u u = r }
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨r, ⟨u, htr, horth, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt
    (⟨_, u₀, htr₀, horth₀, rfl⟩ : S_real.Nonempty)
    (lt_add_of_pos_right (sInf S_real) (by exact_mod_cast hε))
  have hu_ne : u ≠ 0 := fun h0 ↦ htr (by rw [h0, map_zero])
  have hq_eq : ENNReal.ofReal (weightedGradFormL Ω hb w hw u u) /
      ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) =
      ENNReal.ofReal (weightedGradFormL Ω hb w hw u u / weightedBoundaryFormL hΩ w hw u u) :=
    (ENNReal.ofReal_div_of_pos (weightedBoundaryFormL_self_pos hΩ w hw htr)).symm
  have hmem : ENNReal.ofReal (weightedGradFormL Ω hb w hw u u) /
      ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) ∈
      { q : ℝ≥0∞ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
        weightedBoundaryFormL hΩ w hw u (constOneW1p Ω hb) = 0 ∧
        ENNReal.ofReal (weightedGradFormL Ω hb w hw u u) /
          ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) = q } := ⟨u, hu_ne, horth, rfl⟩
  have hr_lt' : weightedGradFormL Ω hb w hw u u / weightedBoundaryFormL hΩ w hw u u <
      weightedSteklovFirstEig hΩ w hw + (ε : ℝ) := hr_lt
  have hstep : ENNReal.ofReal
      (weightedGradFormL Ω hb w hw u u / weightedBoundaryFormL hΩ w hw u u) ≤
      ENNReal.ofReal (weightedSteklovFirstEig hΩ w hw) + ε := by
    refine (ENNReal.ofReal_le_ofReal hr_lt'.le).trans_eq ?_
    rw [ENNReal.ofReal_add (weightedSteklovFirstEig_nonneg hΩ w hw) (NNReal.coe_nonneg ε),
      ENNReal.ofReal_coe_nnreal]
  exact (sInf_le hmem).trans (hq_eq.trans_le hstep)

/-- **Extended-real weighted Steklov quotient characterization**: on any connected bounded Lipschitz
domain `Ω`, taking the infimum in `ℝ≥0∞` over **all** `u ≠ 0` with vanishing weighted boundary
average (including interior `W^{1,2}_0(Ω)` functions, whose quotient is `⊤`) equals
`ENNReal.ofReal (weightedSteklovFirstEig hΩ w hw)`. -/
theorem sInf_ennreal_steklovQuotient_eq
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    sInf { q : ℝ≥0∞ | ∃ u : W1p volume Ω 2, u ≠ 0 ∧
      weightedBoundaryFormL hΩ w hw u (constOneW1p Ω (isBounded_of_isBoundedLipschitzDomain hΩ)) =
        0 ∧
      ENNReal.ofReal (weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u) /
        ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) = q } =
      ENNReal.ofReal (weightedSteklovFirstEig hΩ w hw) := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  refine le_antisymm (sInf_ennreal_steklovQuotient_le hΩ w hw hconn) (le_sInf ?_)
  rintro _ ⟨u, hu_ne, horth, rfl⟩
  by_cases htr : euclideanFrontierTraceL hΩ u = 0
  · have hbdry0 : weightedBoundaryFormL hΩ w hw u u = 0 :=
      (weightedBoundaryFormL_self_eq_zero_iff hΩ w hw u).mpr htr
    have hgrad_pos : 0 < weightedGradFormL Ω hb w hw u u := by
      refine lt_of_le_of_ne (weightedGradFormL_self_nonneg Ω hb w hw u) fun h0 ↦ hu_ne ?_
      exact eq_zero_of_gradient_eq_zero_of_weightedBoundaryFormL_eq_zero hΩ hconn w hw
        ((weightedGradFormL_self_eq_zero_iff Ω hb w hw u).mp h0.symm) hbdry0
    have h0 : ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) = 0 :=
      (congrArg ENNReal.ofReal hbdry0).trans ENNReal.ofReal_zero
    have hq_eq : ENNReal.ofReal (weightedGradFormL Ω hb w hw u u) /
        ENNReal.ofReal (weightedBoundaryFormL hΩ w hw u u) = ⊤ :=
      (congrArg (ENNReal.ofReal (weightedGradFormL Ω hb w hw u u) / ·) h0).trans
        (ENNReal.div_zero (ENNReal.ofReal_pos.mpr hgrad_pos).ne')
    exact hq_eq ▸ le_top
  · exact (ENNReal.ofReal_div_of_pos (weightedBoundaryFormL_self_pos hΩ w hw htr)).symm ▸
      ENNReal.ofReal_le_ofReal (weightedSteklovFirstEig_le_div hΩ w hw htr horth)

/-- **Robin–Steklov nonnegativity**: on any nonempty bounded Lipschitz domain `Ω`, if
`-weightedSteklovFirstEig hΩ w hw ≤ α`, then `0 ≤ weightedRobinSecondEig hΩ w hw α`. -/
theorem weightedRobinSecondEig_nonneg_of_neg_weightedSteklovFirstEig_le
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) {α : ℝ}
    (hα : -weightedSteklovFirstEig hΩ w hw ≤ α) :
    0 ≤ weightedRobinSecondEig hΩ w hw α := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hne α
  rw [weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw α basis hmono hu_J hu_eq]
  obtain ⟨hfr, hbd⟩ := span_first_two_robin_bound hΩ w hw α basis hmono hu_J hu_eq
  obtain ⟨v, hvS, hv_ne, hv_orth⟩ := exists_ne_zero_in_submodule_ker hfr
    ((weightedBoundaryFormL hΩ w hw).flip (constOneW1p Ω hb)).toLinearMap
  have hstek := weightedSteklovFirstEig_mul_le hΩ w hw hv_orth
  have hR_nn : 0 ≤ weightedRobinFormL hΩ w hw α v v := by
    linarith only [weightedRobinFormL_apply hΩ w hw α v v, hstek,
      mul_le_mul_of_nonneg_right hα (weightedBoundaryFormL_self_nonneg hΩ w hw v)]
  exact nonneg_of_mul_nonneg_left (hR_nn.trans (hbd v hvS))
    (weightedMassFormL_self_pos Ω hb w hw hv_ne)

private lemma weightedRobinSecondEig_neg_add_pos_le_zero
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    weightedRobinSecondEig hΩ w hw (-(weightedSteklovFirstEig hΩ w hw + δ)) ≤ 0 := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  let c₁ := constOneW1p Ω hb
  obtain ⟨u₀, htr₀, horth₀⟩ := exists_steklov_admissible hΩ w hw hne
  have hne_S : { r : ℝ | ∃ u : W1p volume Ω 2, euclideanFrontierTraceL hΩ u ≠ 0 ∧
      weightedBoundaryFormL hΩ w hw u c₁ = 0 ∧
      weightedGradFormL Ω hb w hw u u / weightedBoundaryFormL hΩ w hw u u = r }.Nonempty :=
    ⟨_, u₀, htr₀, horth₀, rfl⟩
  obtain ⟨r, ⟨u, htr, horth, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne_S
    (lt_add_of_pos_right (weightedSteklovFirstEig hΩ w hw) hδ)
  have hbdry_u := weightedBoundaryFormL_self_pos hΩ w hw htr
  have hbdry_c₁ := weightedBoundaryFormL_constOneW1p_self_pos hΩ w hw hne
  have hgrad_le : weightedGradFormL Ω hb w hw u u ≤
      (weightedSteklovFirstEig hΩ w hw + δ) * weightedBoundaryFormL hΩ w hw u u :=
    ((div_lt_iff₀ hbdry_u).mp hr_lt).le
  have hli : LinearIndependent ℝ ![c₁, u] :=
    linIndep_of_symm_bilin_orth (weightedBoundaryFormL hΩ w hw) hbdry_c₁ hbdry_u
      ((weightedBoundaryFormL_symm hΩ w hw _ u).trans horth) horth
  refine weightedRobinSecondEig_le_of_finrank hΩ w hw hne
    (-(weightedSteklovFirstEig hΩ w hw + δ)) 0
    (S := Submodule.span ℝ ({c₁, u} : Set (W1p volume Ω 2)))
    (finrank_span_pair_of_linIndep hli).ge fun z hz ↦ ?_
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨a, b, rfl⟩; rw [weightedRobinFormL_apply]
  have hR_le := abstract_grad_sub_alpha_bdry_le_zero
    (weightedGradFormL Ω hb w hw) (weightedBoundaryFormL hΩ w hw) c₁ u
    (weightedSteklovFirstEig hΩ w hw + δ)
    (weightedGradFormL_symm Ω hb w hw _ u) (weightedBoundaryFormL_symm hΩ w hw _ u)
    (weightedGradFormL_constOneW1p_left Ω hb w hw _)
    (weightedGradFormL_constOneW1p_left Ω hb w hw u)
    hbdry_c₁.le ((weightedBoundaryFormL_symm hΩ w hw _ u).trans horth)
    hgrad_le (add_nonneg (weightedSteklovFirstEig_nonneg hΩ w hw) hδ.le) a b
  exact hR_le.trans (zero_mul _).symm.le

/-- **Exact vanishing at `-σ_1`**: on any bounded Lipschitz domain `Ω`,
`weightedRobinSecondEig hΩ w hw (-weightedSteklovFirstEig hΩ w hw) = 0`. -/
@[simp, grind =]
theorem weightedRobinSecondEig_neg_weightedSteklovFirstEig :
    weightedRobinSecondEig hΩ w hw (-weightedSteklovFirstEig hΩ w hw) = 0 := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty
  · refine le_antisymm ?_
      (weightedRobinSecondEig_nonneg_of_neg_weightedSteklovFirstEig_le hΩ w hw hne le_rfl)
    let σ₁ := weightedSteklovFirstEig hΩ w hw
    have htend : Tendsto (fun n : ℕ ↦ -(σ₁ + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (-σ₁)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds.add hinv).neg
    exact le_of_tendsto
      ((continuous_weightedRobinSecondEig hΩ w hw hne).continuousAt.tendsto.comp htend)
      (Eventually.of_forall fun n ↦
        weightedRobinSecondEig_neg_add_pos_le_zero hΩ w hw hne (by positivity))
  · have hemp : (Ω : Set (EuclideanSpace ℝ (Fin m))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsub : Subsingleton (W1p volume Ω 2) := ⟨fun u v ↦ W1p.ext_value <| Lp.ext <| by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [hemp] at hx; exact hx.elim⟩
    rw [weightedRobinSecondEig_def]
    have hset : { μ : ℝ | ∃ S : Submodule ℝ (W1p volume Ω 2), 2 ≤ Module.finrank ℝ S ∧
        ∀ u ∈ S, weightedRobinFormL hΩ w hw (-weightedSteklovFirstEig hΩ w hw) u u ≤
          μ * weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u u } = ∅ := by
      ext μ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S _; have hfin : Module.finrank ℝ S = 0 := Module.finrank_zero_of_subsingleton; omega
    rw [hset, Real.sInf_empty]

/-- **Universal Robin–Steklov variational duality**: on any connected bounded Lipschitz domain `Ω`,
for every `β : ℝ`, `weightedRobinSecondEig hΩ w hw (-β) ≤ 0 ↔ weightedSteklovFirstEig hΩ w hw ≤ β`.
-/
theorem weightedRobinSecondEig_neg_le_zero_iff
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) (β : ℝ) :
    weightedRobinSecondEig hΩ w hw (-β) ≤ 0 ↔ weightedSteklovFirstEig hΩ w hw ≤ β := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
      exists_hilbertBasis_nat_weightedRobin hΩ w hw hconn.nonempty (-β)
    rw [weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw (-β) basis hmono hu_J hu_eq] at hle
    obtain ⟨hfr, hbd⟩ := span_first_two_robin_bound hΩ w hw (-β) basis hmono hu_J hu_eq
    have hbd' : ∀ v ∈ Submodule.span ℝ ({u 0, u 1} : Set (W1p volume Ω 2)),
        weightedRobinFormL hΩ w hw (-β) v v ≤
          lam 1 * weightedMassFormL Ω hb w hw v v := hbd
    obtain ⟨z, hzS, hz_ne, hz_orth⟩ := exists_ne_zero_in_submodule_ker hfr
      ((weightedBoundaryFormL hΩ w hw).flip (constOneW1p Ω hb)).toLinearMap
    have hz_orth' : weightedBoundaryFormL hΩ w hw z (constOneW1p Ω hb) = 0 := hz_orth
    have hRz_le : weightedRobinFormL hΩ w hw (-β) z z ≤ 0 := (hbd' z hzS).trans
      (mul_nonpos_of_nonpos_of_nonneg hle (weightedMassFormL_self_nonneg Ω hb w hw z))
    rw [weightedRobinFormL_apply] at hRz_le
    have hgrad_le : weightedGradFormL Ω hb w hw z z ≤ β * weightedBoundaryFormL hΩ w hw z z := by
      have hRz' : weightedGradFormL Ω hb w hw z z + (-β) * weightedBoundaryFormL hΩ w hw z z ≤ 0 :=
        hRz_le
      linarith
    have hbdry_pos : 0 < weightedBoundaryFormL hΩ w hw z z := by
      refine lt_of_le_of_ne (weightedBoundaryFormL_self_nonneg hΩ w hw z) fun h0 ↦ hz_ne ?_
      have hg0 : weightedGradFormL Ω hb w hw z z = 0 := by
        rw [← h0, mul_zero] at hgrad_le
        exact le_antisymm hgrad_le (weightedGradFormL_self_nonneg Ω hb w hw z)
      exact eq_zero_of_gradient_eq_zero_of_weightedBoundaryFormL_eq_zero hΩ hconn w hw
        ((weightedGradFormL_self_eq_zero_iff Ω hb w hw z).mp hg0) h0.symm
    have hgrad_le' : weightedGradFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw z z ≤
        β * weightedBoundaryFormL hΩ w hw z z := hgrad_le
    exact le_of_mul_le_mul_right ((weightedSteklovFirstEig_mul_le hΩ w hw hz_orth').trans hgrad_le')
      hbdry_pos
  · calc weightedRobinSecondEig hΩ w hw (-β)
        ≤ weightedRobinSecondEig hΩ w hw (-weightedSteklovFirstEig hΩ w hw) :=
          monotone_weightedRobinSecondEig hΩ w hw hconn.nonempty (neg_le_neg hle)
      _ = 0 := weightedRobinSecondEig_neg_weightedSteklovFirstEig hΩ w hw

/-- Strict positivity `0 < weightedRobinSecondEig hΩ w hw 0` (first nonzero weighted Neumann
eigenvalue) on any connected bounded Lipschitz domain `Ω`. -/
theorem weightedRobinSecondEig_zero_pos
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    0 < weightedRobinSecondEig hΩ w hw 0 := by
  let hb := isBounded_of_isBoundedLipschitzDomain hΩ
  obtain ⟨basis, lam, u, hmono, _, _, hu_J, hu_eq⟩ :=
    exists_hilbertBasis_nat_weightedRobin hΩ w hw hconn.nonempty 0
  rw [weightedRobinSecondEig_eq_of_hilbertBasis hΩ w hw 0 basis hmono hu_J hu_eq]
  by_contra! hle
  obtain ⟨hfr, hbd⟩ := span_first_two_robin_bound hΩ w hw 0 basis hmono hu_J hu_eq
  have hbd' : ∀ v ∈ Submodule.span ℝ ({u 0, u 1} : Set (W1p volume Ω 2)),
      weightedRobinFormL hΩ w hw 0 v v ≤ lam 1 * weightedMassFormL Ω hb w hw v v := hbd
  obtain ⟨z, hzS, hz_ne, hz_orth⟩ := exists_ne_zero_in_submodule_ker hfr
    ((weightedBoundaryFormL hΩ w hw).flip (constOneW1p Ω hb)).toLinearMap
  have hz_orth' : weightedBoundaryFormL hΩ w hw z (constOneW1p Ω hb) = 0 := hz_orth
  have hRz : weightedRobinFormL hΩ w hw 0 z z ≤ 0 := (hbd' z hzS).trans
    (mul_nonpos_of_nonpos_of_nonneg hle (weightedMassFormL_self_nonneg Ω hb w hw z))
  have hRz' : weightedGradFormL Ω hb w hw z z + 0 * weightedBoundaryFormL hΩ w hw z z ≤ 0 := by
    rwa [weightedRobinFormL_apply] at hRz
  rw [zero_mul, add_zero] at hRz'
  have hg0 : weightedGradFormL Ω hb w hw z z = 0 :=
    le_antisymm hRz' (weightedGradFormL_self_nonneg Ω hb w hw z)
  exact hz_ne (eq_zero_of_gradient_eq_zero_of_orth_constOneW1p hΩ hconn w hw
    ((weightedGradFormL_self_eq_zero_iff Ω hb w hw z).mp hg0) hz_orth')

/-- Strict positivity `0 < weightedSteklovFirstEig hΩ w hw` on any connected bounded Lipschitz
domain `Ω`. -/
theorem weightedSteklovFirstEig_pos
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    0 < weightedSteklovFirstEig hΩ w hw := by
  by_contra! hle
  have h := (weightedRobinSecondEig_neg_le_zero_iff hΩ w hw hconn 0).mpr hle
  rw [neg_zero] at h; exact (weightedRobinSecondEig_zero_pos hΩ w hw hconn).not_ge h

/-- **Robin-to-Steklov comparison transfer**: if `Ω₁` is a connected bounded Lipschitz domain and
`Ω₂` is a bounded Lipschitz domain such that
`λ_{2,-σ_1(Ω₂; w₂)}(Ω₁; w₁) ≤ λ_{2,-σ_1(Ω₂; w₂)}(Ω₂; w₂)`, then `σ_1(Ω₁; w₁) ≤ σ_1(Ω₂; w₂)`. -/
theorem weightedSteklovFirstEig_le_of_weightedRobinSecondEig_le
    {m₁ m₂ : ℕ} {Ω₁ : Opens (EuclideanSpace ℝ (Fin m₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin m₂))}
    (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin m₁))))
    (hconn₁ : IsConnected (Ω₁ : Set (EuclideanSpace ℝ (Fin m₁))))
    (w₁ : EuclideanSpace ℝ (Fin m₁) → ℝ)
    (hw₁ : IsContinuousPositiveWeight (Ω₁ : Set (EuclideanSpace ℝ (Fin m₁))) w₁)
    (hΩ₂ : IsBoundedLipschitzDomain (Ω₂ : Set (EuclideanSpace ℝ (Fin m₂))))
    (w₂ : EuclideanSpace ℝ (Fin m₂) → ℝ)
    (hw₂ : IsContinuousPositiveWeight (Ω₂ : Set (EuclideanSpace ℝ (Fin m₂))) w₂)
    (hle : weightedRobinSecondEig hΩ₁ w₁ hw₁ (-weightedSteklovFirstEig hΩ₂ w₂ hw₂) ≤
      weightedRobinSecondEig hΩ₂ w₂ hw₂ (-weightedSteklovFirstEig hΩ₂ w₂ hw₂)) :
    weightedSteklovFirstEig hΩ₁ w₁ hw₁ ≤ weightedSteklovFirstEig hΩ₂ w₂ hw₂ := by
  rw [weightedRobinSecondEig_neg_weightedSteklovFirstEig hΩ₂ w₂ hw₂] at hle
  exact (weightedRobinSecondEig_neg_le_zero_iff hΩ₁ w₁ hw₁ hconn₁ _).mp hle

/-- **Concrete non-vacuity witness**: on the open unit disk `B(0, 1) ⊂ ℝ²` with radially symmetric
weight `w(x) = exp(‖x‖²)`, all hypotheses of the weighted Robin–Steklov theory hold simultaneously,
yielding `0 < σ_1`, `λ_{2,-σ_1} = 0`, and an even nonnegative first Robin eigenfunction. -/
theorem unitDisk_weightedRobinSteklov_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (‖x‖ ^ 2)
    ∃ (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (hw : IsContinuousPositiveWeight (Ω : Set (EuclideanSpace ℝ (Fin 2))) w)
      (hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
      0 < weightedSteklovFirstEig hΩ w hw ∧
      weightedRobinSecondEig hΩ w hw (-weightedSteklovFirstEig hΩ w hw) = 0 ∧
      ∃ u₀ : W1p volume Ω 2, u₀ ≠ 0 ∧ negW1pL hsym u₀ = u₀ ∧
        ∀ v : W1p volume Ω 2,
          weightedRobinFormL hΩ w hw (-weightedSteklovFirstEig hΩ w hw) u₀ v =
            weightedRobinFirstEig hΩ w hw (-weightedSteklovFirstEig hΩ w hw) *
              weightedMassFormL Ω (isBounded_of_isBoundedLipschitzDomain hΩ) w hw u₀ v := by
  intro Ω w
  have hΩ := (isBoundedCkHolderDomain_ball (by omega : 2 ≤ 2) le_rfl le_rfl zero_le_one
    one_pos 0).isBoundedLipschitzDomain
  have hw := isContinuousPositiveWeight_exp_norm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (continuous_pow 2)
  have hsym : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      -x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by simpa [Ω] using hx
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩
  obtain ⟨u₀, hu₀_ne, _, hu₀_even, hu₀_eq⟩ := exists_even_weightedRobinFirstEig_eigenfunction
    hΩ w hw hconn.nonempty hsym (fun x _ ↦ by simp [w]) (-weightedSteklovFirstEig hΩ w hw)
  exact ⟨hΩ, hw, hsym, weightedSteklovFirstEig_pos hΩ w hw hconn,
    weightedRobinSecondEig_neg_weightedSteklovFirstEig hΩ w hw, u₀, hu₀_ne, hu₀_even, hu₀_eq⟩
end SteklovAndDuality
end TauCeti.PDE
end
