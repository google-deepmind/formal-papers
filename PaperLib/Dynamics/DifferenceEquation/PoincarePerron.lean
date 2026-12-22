module

public import PaperLib.Dynamics.DifferenceEquation.PerronRootTest

import PaperLib.Analysis.Matrix.OrderedSchur
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Poincaré's Ratio Theorem for Nonautonomous Linear Difference Equations

This module proves Poincaré's ratio theorem for asymptotically autonomous $k$th-order homogeneous
linear difference equations
$$x_{n+k} + \sum_{i=0}^{k-1} p_i(n) x_{n+k-1-i} = 0, \qquad n \in \mathbb{N},$$
with $\lim_{n \to \infty} p_i(n) = q_i$:

1. **Ordered Schur reduction for a simple dominant characteristic root**: placing the dominant
   root $\lambda$ at the top-left diagonal entry of a unitary Schur upper-triangularization of
   `companionOfCoeff q`, and proving that non-dominant coordinates decay relative to the dominant
   coordinate (`Dynamics.poincare_ratio_of_isLinearLagSolution_of_root_ne_zero`).
2. **Non-zero constant-term and real-valued specializations**:
   `Dynamics.poincare_ratio_of_isLinearLagSolution` (when $1 \le k$ and $q_{k-1} \ne 0$) and
   `Dynamics.poincare_ratio_of_isLinearLagSolution_real` (forcing $\lambda \in \mathbb{R}$ when
   coefficients and solution are real-valued).
3. **Convergence witness and equal-modulus sharpness counterexample**:
   `Dynamics.poincareFibSeq` for $x_{n+2} - (1 + \frac{1}{n+1})x_{n+1} - x_n = 0$ with ratio
   limit $\frac{1 + \sqrt{5}}{2}$ (`Dynamics.tendsto_poincareFibSeq_ratio`), and
   `Dynamics.oscillatingPeriodFourSeq` solving $x_{n+2} + x_n = 0$ with characteristic roots
   $\pm i$ of equal modulus $1$, whose ratio $|x_{n+1}/x_n|$ alternates between $2$ and $1/2$
   (`Dynamics.not_tendsto_abs_ratio_oscillatingPeriodFourSeq`) while
   $\limsup_{n \to \infty} |x_n|^{1/n} = 1$ (`Dynamics.limsup_abs_rpow_oscillatingPeriodFourSeq`).

## Main declarations

- `Dynamics.poincare_ratio_of_isLinearLagSolution_of_root_ne_zero`
- `Dynamics.poincare_ratio_of_isLinearLagSolution`
- `Dynamics.poincare_ratio_of_isLinearLagSolution_real`
- `Dynamics.poincareFibCoeff`, `Dynamics.poincareFibSeq`, `Dynamics.tendsto_poincareFibSeq_ratio`
- `Dynamics.oscillatingPeriodFourSeq`
- `Dynamics.isLinearLagSolution_oscillatingPeriodFourSeq`
- `Dynamics.not_tendsto_abs_ratio_oscillatingPeriodFourSeq`
- `Dynamics.limsup_abs_rpow_oscillatingPeriodFourSeq`

## References

* Erkan Taşdemir, Melih Göcen, Yüksel Soykan, *Global Dynamical Behaviours and Periodicity of a
  Certain Quadratic-Rational Difference Equation with Delay*, arXiv:2112.09983 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix Polynomial

namespace Dynamics

section PoincareHelpers

private lemma small_of_contraction {w : ℕ → ℝ} {α β δ : ℝ}
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hβ_nn : 0 ≤ β) (hδ_pos : 0 < δ)
    (hw_nn : ∀ᶠ n in atTop, 0 ≤ w n)
    (hw_bd : ∀ᶠ n in atTop, w n ≤ 1)
    (hstep : ∀ᶠ n in atTop, w (n + 1) ≤ α * w n + β) :
    ∀ᶠ n in atTop, w n ≤ β / (1 - α) + δ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  rcases eventually_atTop.mp (hw_nn.and (hw_bd.and hstep)) with ⟨N₀, hN₀⟩
  have hgeom : ∀ k : ℕ, w (N₀ + k) ≤ β / (1 - α) + α ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero]
      have : 0 ≤ β / (1 - α) := div_nonneg hβ_nn h1α.le
      linarith [(hN₀ N₀ le_rfl).2.1]
    | succ k ih =>
      have hst := (hN₀ (N₀ + k) (by omega)).2.2
      rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]
      calc w ((N₀ + k) + 1) ≤ α * w (N₀ + k) + β := hst
        _ ≤ α * (β / (1 - α) + α ^ k) + β := by
            have := mul_le_mul_of_nonneg_left ih hα_nn
            linarith
        _ = β / (1 - α) + α ^ (k + 1) := by
            rw [pow_succ']; field_simp [h1α.ne']; ring
  rcases Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hα_nn hα_lt)
    δ hδ_pos with ⟨K, hK⟩
  refine eventually_atTop.mpr ⟨N₀ + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ n by omega)
  have hkK : K ≤ k := by omega
  have hαk : α ^ k < δ := by
    have hd := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα_nn k)] at hd
    exact hd
  linarith [hgeom k]

private lemma small_of_expansion {w : ℕ → ℝ} {α β δ : ℝ}
    (hα_gt : 1 < α) (_hβ_nn : 0 ≤ β) (hδ_pos : 0 < δ)
    (hw_bd : ∀ᶠ n in atTop, w n ≤ 1)
    (hstep : ∀ᶠ n in atTop, α * w n - β ≤ w (n + 1)) :
    ∀ᶠ n in atTop, w n ≤ β / (α - 1) + δ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα_gt
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  rcases eventually_atTop.mp (hw_bd.and hstep) with ⟨N₀, hN₀⟩
  refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let c : ℝ := β / (α - 1)
  have hdiff : δ < w n - c := by dsimp only [c]; linarith
  have hgrow : ∀ k : ℕ, α ^ k * (w n - c) ≤ w (n + k) - c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hst := (hN₀ (n + k) (by omega)).2
      rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ', mul_assoc]
      have h1 : α * (w (n + k) - c) ≤ w ((n + k) + 1) - c := by
        have hc_id : α * c - β = c := by dsimp only [c]; field_simp [hα1.ne']; ring
        linarith
      exact (mul_le_mul_of_nonneg_left ih hα_pos.le).trans h1
  rcases Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hα_pos.le) (inv_lt_one_of_one_lt₀ hα_gt))
    (δ / (2 + |c|)) (div_pos hδ_pos (by positivity)) with ⟨K, hK⟩
  have hKK := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hα_pos.le) K),
    inv_pow] at hKK
  have h1 : (2 + |c|) < α ^ K * δ := by
    have hlt := (inv_lt_comm₀ (pow_pos hα_pos K) (div_pos hδ_pos (by positivity))).mp hKK
    rw [inv_div, div_lt_iff₀ hδ_pos] at hlt
    linarith
  have h2 : α ^ K * δ ≤ α ^ K * (w n - c) :=
    mul_le_mul_of_nonneg_left hdiff.le (pow_nonneg hα_pos.le K)
  have h3 : w (n + K) ≤ 1 := (hN₀ (n + K) (by omega)).1
  have h4 : w (n + K) - c ≤ 1 + |c| := by linarith [neg_abs_le c]
  linarith [hgrow K]

private lemma tendsto_finset_sum_seq {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) (f : α → ℕ → E) (L : α → E)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end PoincareHelpers

section PoincareTheorem

/-- **Poincaré's ratio theorem (nonzero dominant root form)**: suppose `p : Fin k → ℕ → ℂ`
converges componentwise to `q : Fin k → ℂ`, `x : ℕ → ℂ` solves `IsLinearLagSolution p x` and is
not eventually zero, `limitCharpoly q` is separable with complex roots of pairwise distinct moduli,
and every root of `limitCharpoly q` whose modulus equals $\lim_{n \to \infty} \|X_n\|^{1/n}$ is
nonzero. Then there exists a root $\lambda \in \mathbb{C}$ of `limitCharpoly q` such that
eventually $x_n \ne 0$, $\lim_{n \to \infty} x_{n+1} / x_n = \lambda$, and
$\lim_{n \to \infty} \|X_{n+1}\| / \|X_n\| = |\lambda|$. -/
theorem poincare_ratio_of_isLinearLagSolution_of_root_ne_zero {k : ℕ}
    {p : Fin k → ℕ → ℂ} {q : Fin k → ℂ} {x : ℕ → ℂ}
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0)
    (hsep : (limitCharpoly q).Separable)
    (hdist : ∀ z₁ z₂ : ℂ, Polynomial.aeval z₁ (limitCharpoly q) = 0 →
      Polynomial.aeval z₂ (limitCharpoly q) = 0 → z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖)
    (hne0 : ∀ z : ℂ, Polynomial.aeval z (limitCharpoly q) = 0 →
      Tendsto (fun n : ℕ ↦ ‖lagState k x n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖z‖) → z ≠ 0) :
    ∃ lam : ℂ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      (∀ᶠ n in atTop, x n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ x (n + 1) / x n) atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x (n + 1)‖ / ‖lagState k x n‖) atTop (𝓝 ‖lam‖) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp (one_le_of_isLinearLagSolution_of_not_eventually_zero hx hnot))
  obtain ⟨lam, hlam_root, htend⟩ := tendsto_norm_lagState_rpow_of_isLinearLagSolution hx hp hnot
  have hlam_ne : lam ≠ 0 := hne0 lam hlam_root htend
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  obtain ⟨U, hU, hT_tri, hord⟩ :=
    Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_pred
      (A := companionOfCoeff q) (IsAlgClosed.splits _) (fun z : ℂ ↦ z = lam)
  let T := star U * companionOfCoeff q * U
  let d : Fin (m + 1) → ℂ := fun i ↦ T i i
  have hroots : (limitCharpoly q).roots = Multiset.ofList (List.ofFn d) := by
    rw [← charpoly_companionOfCoeff q]
    rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT_tri]
    have hval : (Finset.univ : Finset (Fin (m + 1))).val = ↑(List.finRange (m + 1)) := rfl
    change Multiset.map d Finset.univ.val = ↑(List.ofFn d)
    rw [hval, Multiset.map_coe, List.ofFn_eq_map]
  have hd_inj : Function.Injective d := by
    have hnodup : (List.ofFn d).Nodup := by
      have hr : (limitCharpoly q).roots.Nodup := Polynomial.nodup_roots hsep
      rwa [hroots, Multiset.coe_nodup] at hr
    exact List.nodup_ofFn.mp hnodup
  have hd_root : ∀ i : Fin (m + 1), Polynomial.aeval (d i) (limitCharpoly q) = 0 := by
    intro i
    have hmem : d i ∈ (limitCharpoly q).roots := by
      rw [hroots]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hr := (Polynomial.mem_roots (limitCharpoly_ne_zero q)).mp hmem
    rw [Polynomial.IsRoot] at hr; simpa [Polynomial.aeval_def] using hr
  have hd0 : d 0 = lam := by
    have hmem : lam ∈ (limitCharpoly q).roots := by
      refine (Polynomial.mem_roots (limitCharpoly_ne_zero q)).mpr ?_
      rw [Polynomial.IsRoot]; simpa [Polynomial.aeval_def] using hlam_root
    rw [hroots, Multiset.mem_coe, List.mem_ofFn] at hmem
    obtain ⟨i₀, hi₀⟩ := hmem
    have hi0_eq : i₀ = 0 := by
      by_contra hne
      have hlt : i₀ < 0 := hord 0 i₀ hi₀ (fun h ↦ hne (hd_inj (hi₀.trans h.symm)))
      exact Nat.not_lt_zero i₀.val hlt
    rwa [hi0_eq] at hi₀
  have hnorm_d0 : ‖d 0‖ = ‖lam‖ := congrArg norm hd0
  have hd_mod_ne : ∀ j : Fin (m + 1), j ≠ 0 → ‖d j‖ ≠ ‖lam‖ := fun j hj ↦
    hdist (d j) lam (hd_root j) hlam_root (fun h ↦ hj (hd_inj (h.trans hd0.symm)))
  obtain ⟨iStar, htend', hlayer⟩ := exists_dominant_layer_of_schur hp hx hnot hU hT_tri
  have hiStar_eq : iStar = 0 := by
    have hmod_eq : ‖d iStar‖ = ‖lam‖ := tendsto_nhds_unique htend' htend
    by_contra hne
    exact hd_mod_ne iStar hne hmod_eq
  subst hiStar_eq
  have hlayer' : ∀ ε > 0, ∃ δ, 0 < δ ∧ δ < 1 ∧
      (∀ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
        ‖(diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) i j‖ < ε) ∧
      ∀ᶠ n in atTop,
        ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ ≠ 0 ∧
        layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩ ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) =
          ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ ∧
        (‖lam‖ - 2 * ε) * ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ ≤
          ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x (n + 1)‖ ∧
        ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x (n + 1)‖ ≤
          (‖lam‖ + 2 * ε) * ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_lt, hrow, hev⟩ := hlayer ε hε
    refine ⟨δ, hδ_pos, hδ_lt, hrow, hev.mono fun n ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
    change layerNorm (fun i ↦ T i i) ‖T 0 0‖ ⟨0, rfl⟩
        ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) =
        ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ at h2
    change (‖T 0 0‖ - 2 * ε) * ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ ≤
        ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x (n + 1)‖ at h3
    change ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x (n + 1)‖ ≤
        (‖T 0 0‖ + 2 * ε) * ‖(diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n‖ at h4
    have hnormT0 : ‖T 0 0‖ = ‖lam‖ := by simpa [d] using hnorm_d0
    have hln_eq : layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩
        ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) =
        layerNorm (fun i ↦ T i i) ‖T 0 0‖ ⟨0, rfl⟩
          ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) := by
      simp only [layerNorm_def, d, hnormT0]
    rw [hnormT0] at h3 h4
    exact ⟨h1, hln_eq.trans h2, h3, h4⟩
  have hlayerNorm_zero : ∀ y : Fin (m + 1) → ℂ,
      layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩ y = ‖y 0‖ := by
    intro y
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ ‖d i‖ = ‖lam‖) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi; by_contra hne; exact hd_mod_ne i hne hi
      · rintro rfl; exact hnorm_d0
    simp only [layerNorm_def, hfilt, Finset.sup'_singleton]
  have hU_left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hsetup : ∀ (δ : ℝ) (_hδ : 0 < δ),
      let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ
      let Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ⁻¹ * star U
      let y : ℕ → Fin (m + 1) → ℂ := fun n ↦ Pinv *ᵥ lagState (m + 1) x n
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ⁻¹ * T * diagPowMatrix δ
      P * Pinv = 1 ∧
      S.IsUpperTriangular ∧
      (∀ a : Fin (m + 1), S a a = d a) ∧
      (∀ n : ℕ, y (n + 1) = (S + Pinv * pertMatrixOfCoeff p q n * P) *ᵥ y n) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ a : Fin (m + 1),
        ∑ l : Fin (m + 1), ‖(Pinv * pertMatrixOfCoeff p q n * P) a l‖ ≤ ε) := by
    intro δ hδ P Pinv y S
    have hPPinv : P * Pinv = 1 := by
      calc P * Pinv = U * (diagPowMatrix δ * diagPowMatrix δ⁻¹) * star U := by
            simp only [P, Pinv, Matrix.mul_assoc]
        _ = 1 := by rw [diagPowMatrix_mul_inv hδ.ne', Matrix.mul_one, hU_right]
    have hS_tri : S.IsUpperTriangular := fun a b hab ↦ by
      change (diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) a b = 0
      have hTab : T a b = 0 := hT_tri hab
      rw [rescaleUpperTriangular_apply, hTab, mul_zero, zero_mul]
    have hS_diag : ∀ a : Fin (m + 1), S a a = d a := fun a ↦ by
      change (diagPowMatrix (m := m) δ⁻¹ * T * diagPowMatrix (m := m) δ) a a = d a
      rw [rescaleUpperTriangular_apply, mul_comm ((δ⁻¹ : ℂ) ^ a.val), mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'), one_pow, mul_one]
    have hy_rec : ∀ n : ℕ, y (n + 1) = (S + Pinv * pertMatrixOfCoeff p q n * P) *ᵥ y n := by
      intro n
      dsimp only [y]
      rw [lagState_succ_eq_add_mulVec hx q n, Matrix.mulVec_mulVec, Matrix.mul_add,
        Matrix.add_mulVec, Matrix.add_mulVec]
      congr 1
      · calc (Pinv * companionOfCoeff q) *ᵥ lagState (m + 1) x n
            = (Pinv * companionOfCoeff q * (P * Pinv)) *ᵥ lagState (m + 1) x n := by
              rw [hPPinv, Matrix.mul_one]
          _ = S *ᵥ (Pinv *ᵥ lagState (m + 1) x n) := by
              rw [Matrix.mulVec_mulVec]
              simp only [S, T, Pinv, P, Matrix.mul_assoc]
      · calc (Pinv * pertMatrixOfCoeff p q n) *ᵥ lagState (m + 1) x n
            = (Pinv * pertMatrixOfCoeff p q n * (P * Pinv)) *ᵥ lagState (m + 1) x n := by
              rw [hPPinv, Matrix.mul_one]
          _ = (Pinv * pertMatrixOfCoeff p q n * P) *ᵥ (Pinv *ᵥ lagState (m + 1) x n) := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    have hE_ev : ∀ ε > 0, ∀ᶠ n in atTop, ∀ a : Fin (m + 1),
        ∑ l : Fin (m + 1), ‖(Pinv * pertMatrixOfCoeff p q n * P) a l‖ ≤ ε := by
      intro ε hε
      have hE_tend : Tendsto (fun n : ℕ ↦ Pinv * pertMatrixOfCoeff p q n * P) atTop (𝓝 0) := by
        simpa using
          ((tendsto_const_nhds.mul (tendsto_pertMatrixOfCoeff hp)).mul tendsto_const_nhds)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hball : ∀ ab : Fin (m + 1) × Fin (m + 1),
          ∃ N : ℕ, ∀ n ≥ N, ‖(Pinv * pertMatrixOfCoeff p q n * P) ab.1 ab.2‖ <
            ε / ((m : ℝ) + 1) := by
        intro ab
        have hab := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hE_tend) ab.1)) ab.2
        rcases Metric.tendsto_atTop.mp hab (ε / ((m : ℝ) + 1)) (div_pos hε hm_pos) with ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ by simpa [dist_zero_right] using hN n hn⟩
      choose N hN using hball
      refine eventually_atTop.mpr ⟨Finset.univ.sup N, fun n hn a ↦ ?_⟩
      calc ∑ l : Fin (m + 1), ‖(Pinv * pertMatrixOfCoeff p q n * P) a l‖
          ≤ ∑ _l : Fin (m + 1), ε / ((m : ℝ) + 1) := Finset.sum_le_sum fun l _ ↦
            (hN (a, l) n ((Finset.le_sup (Finset.mem_univ (a, l))).trans hn)).le
        _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
    exact ⟨hPPinv, hS_tri, hS_diag, hy_rec, hE_ev⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, _, h0_ev⟩ := hlayer' 1 zero_lt_one
  let P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ₀
  let P₀inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ₀⁻¹ * star U
  let y₀ : ℕ → Fin (m + 1) → ℂ := fun n ↦ P₀inv *ᵥ lagState (m + 1) x n
  let S₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ₀⁻¹ * T * diagPowMatrix δ₀
  obtain ⟨hP₀P₀inv, hS₀_tri, hS₀_diag, hy₀_rec, hE₀_ev⟩ := hsetup δ₀ hδ₀_pos
  have hy₀_ne : ∀ᶠ n in atTop, y₀ n 0 ≠ 0 := by
    refine h0_ev.mono fun n ⟨hne, hln, _, _⟩ ↦ ?_
    change layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩ (y₀ n) = ‖y₀ n‖ at hln
    rw [hlayerNorm_zero] at hln
    intro hy00; apply hne; rw [← hln, hy00, norm_zero]
  have hscale_coord : ∀ (δ : ℝ) (_hδ : 0 < δ) (a : Fin (m + 1)) (n : ℕ),
      ((diagPowMatrix δ⁻¹ * star U) *ᵥ lagState (m + 1) x n) a =
        ((δ⁻¹ * δ₀ : ℝ) : ℂ) ^ a.val * y₀ n a := by
    intro δ hδ a n
    have hX : lagState (m + 1) x n = P₀ *ᵥ y₀ n := by
      dsimp only [y₀]; rw [Matrix.mulVec_mulVec, hP₀P₀inv, Matrix.one_mulVec]
    have hprod : (diagPowMatrix (m := m) δ⁻¹ * star U) * P₀ =
        diagPowMatrix (m := m) (δ⁻¹ * δ₀) := by
      calc (diagPowMatrix (m := m) δ⁻¹ * star U) * (U * diagPowMatrix δ₀)
          = diagPowMatrix δ⁻¹ * (star U * U) * diagPowMatrix δ₀ := by simp only [Matrix.mul_assoc]
        _ = diagPowMatrix δ⁻¹ * diagPowMatrix δ₀ := by rw [hU_left, Matrix.mul_one]
        _ = diagPowMatrix (δ⁻¹ * δ₀) := diagPowMatrix_mul_diagPowMatrix δ⁻¹ δ₀
    rw [hX, Matrix.mulVec_mulVec, hprod, mulVec_diagPowMatrix_apply]
  have hcoord_step : ∀ (j : Fin (m + 1)), j ≠ 0 →
      (∀ l : Fin (m + 1), j < l → Tendsto (fun n : ℕ ↦ y₀ n l / y₀ n 0) atTop (𝓝 0)) →
      Tendsto (fun n : ℕ ↦ y₀ n j / y₀ n 0) atTop (𝓝 0) := by
    intro j hj ih
    rw [Metric.tendsto_atTop]
    intro τ hτ
    have hgap_pos : 0 < |‖lam‖ - ‖d j‖| :=
      abs_pos.mpr (sub_ne_zero.mpr (hd_mod_ne j hj).symm)
    let ε₁ : ℝ := min (|‖lam‖ - ‖d j‖| / 4) (‖lam‖ / 4)
    have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by linarith)
    obtain ⟨δ₁, hδ₁_pos, _, _, hev₁⟩ := hlayer' ε₁ hε₁_pos
    let P₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * diagPowMatrix δ₁
    let P₁inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ₁⁻¹ * star U
    let y₁ : ℕ → Fin (m + 1) → ℂ := fun n ↦ P₁inv *ᵥ lagState (m + 1) x n
    let S₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagPowMatrix δ₁⁻¹ * T * diagPowMatrix δ₁
    obtain ⟨_, hS₁_tri, hS₁_diag, hy₁_rec, hE₁_ev⟩ := hsetup δ₁ hδ₁_pos
    let w : ℕ → ℝ := fun n ↦ ‖y₁ n j‖ / ‖y₁ n 0‖
    have hw_bounds : ∀ᶠ n in atTop, (∀ l : Fin (m + 1), ‖y₁ n l‖ ≤ ‖y₁ n 0‖) ∧
        0 ≤ w n ∧ w n ≤ 1 ∧ 0 < ‖y₁ n 0‖ ∧
        (‖lam‖ - 2 * ε₁) * ‖y₁ n 0‖ ≤ ‖y₁ (n + 1) 0‖ ∧
        ‖y₁ (n + 1) 0‖ ≤ (‖lam‖ + 2 * ε₁) * ‖y₁ n 0‖ := by
      rcases eventually_atTop.mp hev₁ with ⟨N₁, hN₁⟩
      refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
      obtain ⟨hne, hln, hlow, hhigh⟩ := hN₁ n hn
      obtain ⟨_, hln1, _, _⟩ := hN₁ (n + 1) (by omega)
      change layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩ (y₁ n) = ‖y₁ n‖ at hln
      change layerNorm d ‖lam‖ ⟨0, hnorm_d0⟩ (y₁ (n + 1)) = ‖y₁ (n + 1)‖ at hln1
      rw [hlayerNorm_zero] at hln hln1
      have hy0_pos : 0 < ‖y₁ n 0‖ := by
        rw [hln]; exact norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
      have hl_le : ∀ l : Fin (m + 1), ‖y₁ n l‖ ≤ ‖y₁ n 0‖ := fun l ↦ by
        rw [hln]; exact norm_le_pi_norm (y₁ n) l
      change (‖lam‖ - 2 * ε₁) * ‖y₁ n‖ ≤ ‖y₁ (n + 1)‖ at hlow
      change ‖y₁ (n + 1)‖ ≤ (‖lam‖ + 2 * ε₁) * ‖y₁ n‖ at hhigh
      rw [← hln, ← hln1] at hlow hhigh
      exact ⟨hl_le, div_nonneg (norm_nonneg _) hy0_pos.le,
        (div_le_one hy0_pos).mpr (hl_le j), hy0_pos, hlow, hhigh⟩
    have hj_rec : ∀ n : ℕ,
        y₁ (n + 1) j = d j * y₁ n j +
          ((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l), S₁ j l * y₁ n l) +
            ((P₁inv * pertMatrixOfCoeff p q n * P₁) *ᵥ y₁ n) j) := by
      intro n
      have hrec := congr_fun (hy₁_rec n) j
      change y₁ (n + 1) j = ((S₁ + P₁inv * pertMatrixOfCoeff p q n * P₁) *ᵥ y₁ n) j at hrec
      rw [hrec, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), show S₁ j j = d j from hS₁_diag j,
        add_assoc]
      congr 2
      refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l))
        (s₂ := Finset.univ.erase j) (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)).symm
      · rw [Finset.mem_filter] at hl
        exact Finset.mem_erase.mpr ⟨hl.2.ne', Finset.mem_univ l⟩
      · rw [Finset.mem_erase] at hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hS₁_zero : S₁ j l = 0 := hS₁_tri (lt_of_le_of_ne hnot hl.1)
        rw [hS₁_zero, zero_mul]
    let Cscale : ℝ := (δ₀⁻¹ * δ₁) ^ j.val
    have hCscale_pos : 0 < Cscale :=
      pow_pos (mul_pos (inv_pos.mpr hδ₀_pos) hδ₁_pos) j.val
    have hw_rel : ∀ n : ℕ, ‖y₀ n j / y₀ n 0‖ = Cscale * w n := by
      intro n
      have h0eq : y₁ n 0 = y₀ n 0 := by
        simpa [y₁] using hscale_coord δ₁ hδ₁_pos 0 n
      have hjeq : y₁ n j = ((δ₁⁻¹ * δ₀ : ℝ) : ℂ) ^ j.val * y₀ n j := by
        simpa [y₁] using hscale_coord δ₁ hδ₁_pos j n
      dsimp only [w, Cscale]
      rw [hjeq, h0eq, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ₁_pos.le) hδ₀_pos.le), mul_div_assoc]
      have hinv_prod : (δ₀⁻¹ * δ₁) ^ j.val * (δ₁⁻¹ * δ₀) ^ j.val = 1 := by
        rw [← mul_pow, show (δ₀⁻¹ * δ₁) * (δ₁⁻¹ * δ₀) =
          (δ₀⁻¹ * δ₀) * (δ₁ * δ₁⁻¹) by ring, inv_mul_cancel₀ hδ₀_pos.ne',
          mul_inv_cancel₀ hδ₁_pos.ne', one_mul, one_pow]
      calc ‖y₀ n j‖ / ‖y₀ n 0‖
          = 1 * (‖y₀ n j‖ / ‖y₀ n 0‖) := (one_mul _).symm
        _ = ((δ₀⁻¹ * δ₁) ^ j.val * (δ₁⁻¹ * δ₀) ^ j.val) * (‖y₀ n j‖ / ‖y₀ n 0‖) := by
            rw [hinv_prod]
        _ = (δ₀⁻¹ * δ₁) ^ j.val * ((δ₁⁻¹ * δ₀) ^ j.val * (‖y₀ n j‖ / ‖y₀ n 0‖)) := by ring
    have htail_bound : ∀ (η : ℝ), 0 < η → ∀ᶠ n in atTop,
        ‖(∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l), S₁ j l * y₁ n l) +
          ((P₁inv * pertMatrixOfCoeff p q n * P₁) *ᵥ y₁ n) j‖ ≤ η * ‖y₁ n 0‖ := by
      intro η hη
      have hsum_tend : Tendsto
          (fun n : ℕ ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l),
            ‖S₁ j l‖ * (‖y₁ n l‖ / ‖y₁ n 0‖)) atTop (𝓝 0) := by
        have hzero_sum : (∑ _l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l),
            (0 : ℝ)) = 0 := Finset.sum_const_zero
        rw [← hzero_sum]
        refine tendsto_finset_sum_seq _ _ _ fun l hl ↦ ?_
        have hj_lt_l : j < l := (Finset.mem_filter.mp hl).2
        have hratio_l : Tendsto (fun n : ℕ ↦ ‖y₁ n l‖ / ‖y₁ n 0‖) atTop (𝓝 0) := by
          have hlim0 := (ih l hj_lt_l).norm
          rw [norm_zero] at hlim0
          have hscale_l : ∀ n : ℕ, ‖y₁ n l‖ / ‖y₁ n 0‖ =
              (δ₁⁻¹ * δ₀) ^ l.val * ‖y₀ n l / y₀ n 0‖ := fun n ↦ by
            have h0eq : y₁ n 0 = y₀ n 0 := by simpa [y₁] using hscale_coord δ₁ hδ₁_pos 0 n
            have hleq : y₁ n l = ((δ₁⁻¹ * δ₀ : ℝ) : ℂ) ^ l.val * y₀ n l := by
              simpa [y₁] using hscale_coord δ₁ hδ₁_pos l n
            rw [hleq, h0eq, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ₁_pos.le) hδ₀_pos.le),
              mul_div_assoc]
          simp_rw [hscale_l]
          simpa using hlim0.const_mul ((δ₁⁻¹ * δ₀) ^ l.val)
        simpa using hratio_l.const_mul ‖S₁ j l‖
      have hS_ev : ∀ᶠ n in atTop,
          (∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l),
            ‖S₁ j l‖ * (‖y₁ n l‖ / ‖y₁ n 0‖)) < η / 2 := by
        rcases Metric.tendsto_atTop.mp hsum_tend (η / 2) (half_pos hη) with ⟨N, hN⟩
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hd := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (norm_nonneg _)))] at hd
        exact hd
      refine (hw_bounds.and (hS_ev.and (hE₁_ev (η / 2) (half_pos hη)))).mono
        fun n ⟨⟨hl_le, _, _, hy0_pos, _, _⟩, hS_lt, hEn⟩ ↦ ?_
      have h1 : ‖∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l), S₁ j l * y₁ n l‖ ≤
          (η / 2) * ‖y₁ n 0‖ := by
        calc ‖∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l), S₁ j l * y₁ n l‖
            ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l),
                ‖S₁ j l * y₁ n l‖ := norm_sum_le _ _
          _ = (∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l),
                ‖S₁ j l‖ * (‖y₁ n l‖ / ‖y₁ n 0‖)) * ‖y₁ n 0‖ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [norm_mul, mul_assoc, div_mul_cancel₀ _ hy0_pos.ne']
          _ ≤ (η / 2) * ‖y₁ n 0‖ := mul_le_mul_of_nonneg_right hS_lt.le hy0_pos.le
      have h2 : ‖((P₁inv * pertMatrixOfCoeff p q n * P₁) *ᵥ y₁ n) j‖ ≤ (η / 2) * ‖y₁ n 0‖ := by
        rw [Matrix.mulVec, dotProduct]
        calc ‖∑ l : Fin (m + 1), (P₁inv * pertMatrixOfCoeff p q n * P₁) j l * y₁ n l‖
            ≤ ∑ l : Fin (m + 1), ‖(P₁inv * pertMatrixOfCoeff p q n * P₁) j l * y₁ n l‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin (m + 1), ‖(P₁inv * pertMatrixOfCoeff p q n * P₁) j l‖ * ‖y₁ n 0‖ :=
              Finset.sum_le_sum fun l _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hl_le l) (norm_nonneg _)
          _ = (∑ l : Fin (m + 1), ‖(P₁inv * pertMatrixOfCoeff p q n * P₁) j l‖) * ‖y₁ n 0‖ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (η / 2) * ‖y₁ n 0‖ := mul_le_mul_of_nonneg_right (hEn j) hy0_pos.le
      exact (norm_add_le _ _).trans (by linarith)
    let mid : ℝ := (‖lam‖ + ‖d j‖) / 2
    have hmid_pos : 0 < mid := by have := norm_nonneg (d j); dsimp [mid]; linarith
    have hpos_tc : 0 < τ / Cscale := div_pos hτ hCscale_pos
    have hw_small : ∀ᶠ n in atTop, w n < τ / Cscale := by
      rcases lt_or_gt_of_ne (hd_mod_ne j hj) with hlt_j | hgt_j
      · have hgap_eq : |‖lam‖ - ‖d j‖| = ‖lam‖ - ‖d j‖ := abs_of_pos (sub_pos.mpr hlt_j)
        have hε₁_le : ε₁ ≤ (‖lam‖ - ‖d j‖) / 4 := by
          have hmin : ε₁ ≤ |‖lam‖ - ‖d j‖| / 4 := min_le_left _ _
          rwa [hgap_eq] at hmin
        have hmid_le : mid ≤ ‖lam‖ - 2 * ε₁ := by dsimp [mid]; linarith
        let α : ℝ := ‖d j‖ / mid
        have hα_nn : 0 ≤ α := div_nonneg (norm_nonneg _) hmid_pos.le
        have hα_lt : α < 1 := (div_lt_one hmid_pos).mpr (by dsimp [mid]; linarith)
        have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
        let β : ℝ := (1 - α) * (τ / (4 * Cscale))
        have hβ_pos : 0 < β := mul_pos h1α (by positivity)
        have hstep : ∀ᶠ n in atTop, w (n + 1) ≤ α * w n + β := by
          refine (hw_bounds.and (htail_bound (β * mid) (mul_pos hβ_pos hmid_pos))).mono
            fun n ⟨⟨_, _, _, hy0_pos, hlow0, _⟩, htail⟩ ↦ ?_
          have hnum : ‖y₁ (n + 1) j‖ ≤ ‖d j‖ * ‖y₁ n j‖ + (β * mid) * ‖y₁ n 0‖ := by
            rw [hj_rec n]
            exact (norm_add_le _ _).trans (by rw [norm_mul]; linarith)
          dsimp only [w, α]
          calc ‖y₁ (n + 1) j‖ / ‖y₁ (n + 1) 0‖
              ≤ (‖d j‖ * ‖y₁ n j‖ + (β * mid) * ‖y₁ n 0‖) / (mid * ‖y₁ n 0‖) :=
                div_le_div₀ (by positivity) hnum (mul_pos hmid_pos hy0_pos)
                  ((mul_le_mul_of_nonneg_right hmid_le hy0_pos.le).trans hlow0)
            _ = (‖d j‖ / mid) * (‖y₁ n j‖ / ‖y₁ n 0‖) + β := by
                field_simp [hmid_pos.ne', hy0_pos.ne']
        refine (small_of_contraction hα_nn hα_lt hβ_pos.le
          (div_pos hτ (by positivity : 0 < 2 * Cscale))
          (hw_bounds.mono fun _ h ↦ h.2.1) (hw_bounds.mono fun _ h ↦ h.2.2.1) hstep).mono
          fun n hn ↦ ?_
        have hb : β / (1 - α) = τ / (4 * Cscale) := by
          dsimp [β]; rw [mul_div_cancel_left₀ _ h1α.ne']
        rw [hb] at hn
        linarith [show τ / (4 * Cscale) + τ / (2 * Cscale) < τ / Cscale by
          calc τ / (4 * Cscale) + τ / (2 * Cscale)
              = (3 / 4) * (τ / Cscale) := by ring
            _ < 1 * (τ / Cscale) := mul_lt_mul_of_pos_right (by norm_num) hpos_tc
            _ = τ / Cscale := one_mul _]
      · have hgap_eq : |‖lam‖ - ‖d j‖| = ‖d j‖ - ‖lam‖ := by
          rw [abs_of_neg (sub_neg.mpr hgt_j)]; ring
        have hε₁_le : ε₁ ≤ (‖d j‖ - ‖lam‖) / 4 := by
          have hmin : ε₁ ≤ |‖lam‖ - ‖d j‖| / 4 := min_le_left _ _
          rwa [hgap_eq] at hmin
        have hmid_ge : ‖lam‖ + 2 * ε₁ ≤ mid := by dsimp [mid]; linarith
        let α : ℝ := ‖d j‖ / mid
        have hα_gt : 1 < α := (one_lt_div hmid_pos).mpr (by dsimp [mid]; linarith)
        have hα1 : 0 < α - 1 := sub_pos.mpr hα_gt
        let β : ℝ := (α - 1) * (τ / (4 * Cscale))
        have hβ_pos : 0 < β := mul_pos hα1 (by positivity)
        have hstep : ∀ᶠ n in atTop, α * w n - β ≤ w (n + 1) := by
          refine (hw_bounds.and (htail_bound (β * mid) (mul_pos hβ_pos hmid_pos))).mono
            fun n ⟨⟨_, _, _, hy0_pos, hlow0, hhigh0⟩, htail⟩ ↦ ?_
          have hy1_pos : 0 < ‖y₁ (n + 1) 0‖ := by
            have hpos_f : 0 < ‖lam‖ - 2 * ε₁ := by
              have := min_le_right (|‖lam‖ - ‖d j‖| / 4) (‖lam‖ / 4)
              dsimp [ε₁] at *; linarith
            exact lt_of_lt_of_le (mul_pos hpos_f hy0_pos) hlow0
          have hnum : ‖d j‖ * ‖y₁ n j‖ - (β * mid) * ‖y₁ n 0‖ ≤ ‖y₁ (n + 1) j‖ := by
            rw [hj_rec n]
            have htri := norm_sub_norm_le (d j * y₁ n j)
              (-((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ j < l), S₁ j l * y₁ n l) +
                ((P₁inv * pertMatrixOfCoeff p q n * P₁) *ᵥ y₁ n) j))
            rw [sub_neg_eq_add, norm_neg, norm_mul] at htri
            linarith
          dsimp only [w, α]
          calc (‖d j‖ / mid) * (‖y₁ n j‖ / ‖y₁ n 0‖) - β
              = (‖d j‖ * ‖y₁ n j‖ - (β * mid) * ‖y₁ n 0‖) / (mid * ‖y₁ n 0‖) := by
                  field_simp [hmid_pos.ne', hy0_pos.ne']
            _ ≤ ‖y₁ (n + 1) j‖ / ‖y₁ (n + 1) 0‖ := by
                rcases le_or_gt (‖d j‖ * ‖y₁ n j‖ - (β * mid) * ‖y₁ n 0‖) 0 with
                  hneg | hpos_num
                · exact (div_nonpos_of_nonpos_of_nonneg hneg
                    (mul_nonneg hmid_pos.le hy0_pos.le)).trans
                    (div_nonneg (norm_nonneg _) hy1_pos.le)
                · exact div_le_div₀ (norm_nonneg _) hnum hy1_pos
                    (hhigh0.trans (mul_le_mul_of_nonneg_right hmid_ge hy0_pos.le))
        refine (small_of_expansion hα_gt hβ_pos.le (div_pos hτ (by positivity : 0 < 2 * Cscale))
          (hw_bounds.mono fun _ h ↦ h.2.2.1) hstep).mono fun n hn ↦ ?_
        have hb : β / (α - 1) = τ / (4 * Cscale) := by
          dsimp [β]; rw [mul_div_cancel_left₀ _ hα1.ne']
        rw [hb] at hn
        linarith [show τ / (4 * Cscale) + τ / (2 * Cscale) < τ / Cscale by
          calc τ / (4 * Cscale) + τ / (2 * Cscale)
              = (3 / 4) * (τ / Cscale) := by ring
            _ < 1 * (τ / Cscale) := mul_lt_mul_of_pos_right (by norm_num) hpos_tc
            _ = τ / Cscale := one_mul _]
    rw [eventually_atTop] at hw_small
    rcases hw_small with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, hw_rel n]
    exact (lt_div_iff₀' hCscale_pos).mp (hN n hn)
  have hcoord_zero : ∀ j : Fin (m + 1), j ≠ 0 →
      Tendsto (fun n : ℕ ↦ y₀ n j / y₀ n 0) atTop (𝓝 0) := by
    have hstrong : ∀ (r : ℕ) (j : Fin (m + 1)), j ≠ 0 → m - j.val ≤ r →
        Tendsto (fun n : ℕ ↦ y₀ n j / y₀ n 0) atTop (𝓝 0) := by
      intro r
      induction r with
      | zero =>
        intro j hj hr
        exact hcoord_step j hj fun l hl ↦ by have := Nat.le_of_lt_succ l.isLt; omega
      | succ r ih =>
        intro j hj hr
        by_cases hle_r : m - j.val ≤ r
        · exact ih j hj hle_r
        · exact hcoord_step j hj fun l hl ↦ ih l
            (fun h ↦ by rw [h] at hl; exact Nat.not_lt_zero j.val hl) (by omega)
    exact fun j hj ↦ hstrong m j hj (Nat.sub_le m j.val)
  -- Dominant coordinate ratio convergence `y₀ (n + 1) 0 / y₀ n 0 → lam`
  have hy0_ratio : Tendsto (fun n : ℕ ↦ y₀ (n + 1) 0 / y₀ n 0) atTop (𝓝 lam) := by
    have hrow0 : ∀ n : ℕ, y₀ (n + 1) 0 = lam * y₀ n 0 +
        ((∑ l ∈ Finset.univ.erase (0 : Fin (m + 1)), S₀ 0 l * y₀ n l) +
          ((P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0) := by
      intro n
      have hrec := hy₀_rec n
      have hrec0 := congr_fun hrec 0
      change y₀ (n + 1) 0 = ((S₀ + P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0 at hrec0
      rw [hrec0, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have hS00 : S₀ 0 0 = lam := by dsimp only [S₀]; rw [hS₀_diag 0, hd0]
      rw [hS00, add_assoc]
    have hsum_tend : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.univ.erase (0 : Fin (m + 1)), S₀ 0 l * (y₀ n l / y₀ n 0))
        atTop (𝓝 0) := by
      have hzero : (∑ _l ∈ Finset.univ.erase (0 : Fin (m + 1)), (0 : ℂ)) = 0 :=
        Finset.sum_const_zero
      rw [← hzero]
      refine tendsto_finset_sum_seq _ _ _ fun l hl ↦ ?_
      simpa using (hcoord_zero l (Finset.mem_erase.mp hl).1).const_mul (S₀ 0 l)
    have hE_tend : Tendsto
        (fun n : ℕ ↦ ((P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0 / y₀ n 0)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [← eventually_atTop]
      refine (h0_ev.and (hE₀_ev (ε / 2) (half_pos hε))).mono fun n ⟨⟨hne, hln, _, _⟩, hEn⟩ ↦ ?_
      rw [hlayerNorm_zero] at hln
      have hy0_pos : 0 < ‖y₀ n 0‖ := by rw [hln]; exact norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
      have hl_le : ∀ l : Fin (m + 1), ‖y₀ n l‖ ≤ ‖y₀ n 0‖ := fun l ↦ by
        rw [hln]; exact norm_le_pi_norm (y₀ n) l
      rw [dist_zero_right, norm_div, div_lt_iff₀ hy0_pos]
      have hnum : ‖((P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0‖ ≤ (ε / 2) * ‖y₀ n 0‖ := by
        rw [Matrix.mulVec, dotProduct]
        calc ‖∑ l : Fin (m + 1), (P₀inv * pertMatrixOfCoeff p q n * P₀) 0 l * y₀ n l‖
            ≤ ∑ l : Fin (m + 1), ‖(P₀inv * pertMatrixOfCoeff p q n * P₀) 0 l * y₀ n l‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin (m + 1), ‖(P₀inv * pertMatrixOfCoeff p q n * P₀) 0 l‖ * ‖y₀ n 0‖ :=
              Finset.sum_le_sum fun l _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hl_le l) (norm_nonneg _)
          _ = (∑ l : Fin (m + 1), ‖(P₀inv * pertMatrixOfCoeff p q n * P₀) 0 l‖) * ‖y₀ n 0‖ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (ε / 2) * ‖y₀ n 0‖ := mul_le_mul_of_nonneg_right (hEn 0) hy0_pos.le
      linarith [half_lt_self hε, mul_lt_mul_of_pos_right (half_lt_self hε) hy0_pos]
    have hrem_tend : Tendsto
        (fun n : ℕ ↦ (∑ l ∈ Finset.univ.erase (0 : Fin (m + 1)), S₀ 0 l * (y₀ n l / y₀ n 0)) +
          ((P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0 / y₀ n 0) atTop (𝓝 0) := by
      simpa using hsum_tend.add hE_tend
    have hlam_tend : Tendsto
        (fun n : ℕ ↦
          lam + ((∑ l ∈ Finset.univ.erase (0 : Fin (m + 1)), S₀ 0 l * (y₀ n l / y₀ n 0)) +
            ((P₀inv * pertMatrixOfCoeff p q n * P₀) *ᵥ y₀ n) 0 / y₀ n 0))
        atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).add hrem_tend
    refine hlam_tend.congr' ?_
    refine hy₀_ne.mono fun n hy0 ↦ ?_
    dsimp only
    rw [hrow0 n, add_div, mul_div_cancel_right₀ _ hy0, add_div, Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  -- Transfer from `y₀` back to `lagState (m + 1) x` and `x`
  let z : ℕ → Fin (m + 1) → ℂ := fun n ↦ (y₀ n 0)⁻¹ • y₀ n
  let e₀ : Fin (m + 1) → ℂ := Pi.single 0 1
  have hz_tend : Tendsto z atTop (𝓝 e₀) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i = 0
    · subst hi
      refine tendsto_const_nhds.congr' (hy₀_ne.mono fun n hy0 ↦ ?_)
      simp [z, e₀, inv_mul_cancel₀ hy0]
    · have he0 : e₀ i = 0 := Pi.single_eq_of_ne hi _
      rw [he0]
      refine (hcoord_zero i hi).congr' (hy₀_ne.mono fun n _ ↦ ?_)
      simp [z, div_eq_inv_mul]
  let w : Fin (m + 1) → ℂ := P₀ *ᵥ e₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hP₀invP₀ : P₀inv * P₀ = 1 := by
      calc P₀inv * P₀ = diagPowMatrix δ₀⁻¹ * (star U * U) * diagPowMatrix δ₀ := by
            simp only [P₀inv, P₀, Matrix.mul_assoc]
        _ = 1 := by rw [hU_left, Matrix.mul_one, inv_mul_diagPowMatrix hδ₀_pos.ne']
    have he0 : P₀inv *ᵥ (P₀ *ᵥ e₀) = 0 := by
      change P₀inv *ᵥ w = 0
      rw [hw0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hP₀invP₀, Matrix.one_mulVec] at he0
    have h1 := congr_fun he0 0
    simp [e₀] at h1
  have hw_cont : Continuous (fun v : Fin (m + 1) → ℂ ↦ P₀ *ᵥ v) :=
    (Matrix.mulVecLin P₀).continuous_of_finiteDimensional
  have hPz_tend : Tendsto (fun n : ℕ ↦ P₀ *ᵥ z n) atTop (𝓝 w) :=
    hw_cont.continuousAt.tendsto.comp hz_tend
  have hX_decomp : ∀ᶠ n in atTop, lagState (m + 1) x n = y₀ n 0 • (P₀ *ᵥ z n) := by
    refine hy₀_ne.mono fun n hy0 ↦ ?_
    have hX : lagState (m + 1) x n = P₀ *ᵥ y₀ n := by
      dsimp only [y₀]; rw [Matrix.mulVec_mulVec, hP₀P₀inv, Matrix.one_mulVec]
    rw [hX]
    dsimp only [z]
    rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), w j₀ ≠ 0 := Function.ne_iff.mp hw_ne
  have hPz_j₀_tend : Tendsto (fun n : ℕ ↦ (P₀ *ᵥ z n) j₀) atTop (𝓝 (w j₀)) :=
    (tendsto_pi_nhds.mp hPz_tend) j₀
  have hPz_j₀_ne : ∀ᶠ n in atTop, (P₀ *ᵥ z n) j₀ ≠ 0 :=
    hPz_j₀_tend.eventually_ne hj₀
  have hXj₀_ne : ∀ᶠ n in atTop, lagState (m + 1) x n j₀ ≠ 0 := by
    refine (hy₀_ne.and (hX_decomp.and hPz_j₀_ne)).mono fun n ⟨hy0, hdec, hnz⟩ ↦ ?_
    rw [hdec, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hy0 hnz
  have hy₀_ne1 : ∀ᶠ n in atTop, y₀ (n + 1) 0 ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hy₀_ne
  have hX_decomp1 : ∀ᶠ n in atTop, lagState (m + 1) x (n + 1) = y₀ (n + 1) 0 • (P₀ *ᵥ z (n + 1)) :=
    (tendsto_add_atTop_nat 1).eventually hX_decomp
  have hXj₀_ratio : Tendsto
      (fun n : ℕ ↦ lagState (m + 1) x (n + 1) j₀ / lagState (m + 1) x n j₀) atTop (𝓝 lam) := by
    have hdiv_Pz : Tendsto (fun n : ℕ ↦ (P₀ *ᵥ z (n + 1)) j₀ / (P₀ *ᵥ z n) j₀) atTop (𝓝 1) := by
      have hd := (hPz_j₀_tend.comp (tendsto_add_atTop_nat 1)).div hPz_j₀_tend hj₀
      rw [div_self hj₀] at hd
      exact hd
    have hprod := hy0_ratio.mul hdiv_Pz
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    have hev : ∀ᶠ n in atTop,
        y₀ n 0 ≠ 0 ∧ y₀ (n + 1) 0 ≠ 0 ∧
          lagState (m + 1) x n = y₀ n 0 • (P₀ *ᵥ z n) ∧
          lagState (m + 1) x (n + 1) = y₀ (n + 1) 0 • (P₀ *ᵥ z (n + 1)) ∧
          (P₀ *ᵥ z n) j₀ ≠ 0 :=
      hy₀_ne.and (hy₀_ne1.and (hX_decomp.and (hX_decomp1.and hPz_j₀_ne)))
    refine hev.mono fun n ⟨hy0, hy01, hdec, hdec1, hnz⟩ ↦ ?_
    dsimp only
    rw [hdec, hdec1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_comm]
  let shift : ℕ := m - j₀.val
  have hshift_eq : ∀ n : ℕ, lagState (m + 1) x n j₀ = x (n + shift) := fun n ↦ by
    have hj_le : j₀.val ≤ m := Nat.le_of_lt_succ j₀.isLt
    simp only [lagState_apply, shift]
    congr 1; omega
  have hx_ne : ∀ᶠ n in atTop, x n ≠ 0 := by
    rcases eventually_atTop.mp hXj₀_ne with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N + shift, fun n hn ↦ ?_⟩
    have h := hN (n - shift) (by omega)
    rw [hshift_eq, show n - shift + shift = n by omega] at h
    exact h
  have hx_ratio : Tendsto (fun n : ℕ ↦ x (n + 1) / x n) atTop (𝓝 lam) := by
    rcases Metric.tendsto_atTop.mp hXj₀_ratio with hmet
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hmet ε hε with ⟨N, hN⟩
    refine ⟨N + shift, fun n hn ↦ ?_⟩
    have h := hN (n - shift) (by omega)
    rw [hshift_eq, hshift_eq, show n - shift + 1 + shift = n + 1 by omega,
      show n - shift + shift = n by omega] at h
    exact h
  have hnorm_ratio : Tendsto
      (fun n : ℕ ↦ ‖lagState (m + 1) x (n + 1)‖ / ‖lagState (m + 1) x n‖) atTop (𝓝 ‖lam‖) := by
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hPz_norm : Tendsto (fun n : ℕ ↦ ‖P₀ *ᵥ z n‖) atTop (𝓝 ‖w‖) := hPz_tend.norm
    have hPz_norm_ne : ∀ᶠ n in atTop, ‖P₀ *ᵥ z n‖ ≠ 0 := hPz_norm.eventually_ne hw_norm_pos.ne'
    have hdiv_norm : Tendsto (fun n : ℕ ↦ ‖P₀ *ᵥ z (n + 1)‖ / ‖P₀ *ᵥ z n‖) atTop (𝓝 1) := by
      have hd := (hPz_norm.comp (tendsto_add_atTop_nat 1)).div hPz_norm hw_norm_pos.ne'
      rw [div_self hw_norm_pos.ne'] at hd
      exact hd
    have hprod := hy0_ratio.norm.mul hdiv_norm
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    have hev : ∀ᶠ n in atTop,
        y₀ n 0 ≠ 0 ∧ y₀ (n + 1) 0 ≠ 0 ∧
          lagState (m + 1) x n = y₀ n 0 • (P₀ *ᵥ z n) ∧
          lagState (m + 1) x (n + 1) = y₀ (n + 1) 0 • (P₀ *ᵥ z (n + 1)) ∧
          ‖P₀ *ᵥ z n‖ ≠ 0 :=
      hy₀_ne.and (hy₀_ne1.and (hX_decomp.and (hX_decomp1.and hPz_norm_ne)))
    refine hev.mono fun n ⟨_, _, hdec, hdec1, _⟩ ↦ ?_
    dsimp only
    rw [hdec, hdec1, norm_smul, norm_smul, norm_div, mul_div_mul_comm]
  exact ⟨lam, hlam_root, hx_ne, hx_ratio, hnorm_ratio⟩

/-- **Poincaré's ratio theorem (nonzero constant-term form)**: when $1 \le k$ and
$q_{k-1} \ne 0$, every root of `limitCharpoly q` is automatically nonzero, so distinctness of
root moduli yields $\lim_{n \to \infty} x_{n+1}/x_n = \lambda$ for any solution not eventually
zero. -/
theorem poincare_ratio_of_isLinearLagSolution {k : ℕ}
    {p : Fin k → ℕ → ℂ} {q : Fin k → ℂ} {x : ℕ → ℂ}
    (hk : 1 ≤ k) (hq : q ⟨k - 1, by omega⟩ ≠ 0)
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0)
    (hsep : (limitCharpoly q).Separable)
    (hdist : ∀ z₁ z₂ : ℂ, Polynomial.aeval z₁ (limitCharpoly q) = 0 →
      Polynomial.aeval z₂ (limitCharpoly q) = 0 → z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖) :
    ∃ lam : ℂ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      (∀ᶠ n in atTop, x n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ x (n + 1) / x n) atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x (n + 1)‖ / ‖lagState k x n‖) atTop (𝓝 ‖lam‖) :=
  poincare_ratio_of_isLinearLagSolution_of_root_ne_zero hx hp hnot hsep hdist
    fun _ hz _ ↦ ne_zero_of_aeval_limitCharpoly_eq_zero hk hq hz

/-- **Poincaré's ratio theorem (real case)**: for real coefficients `p : Fin k → ℕ → ℝ`
converging to `q : Fin k → ℝ` ($1 \le k$, $q_{k-1} \ne 0$) and a real solution `x : ℕ → ℝ` not
eventually zero, if the complex roots of `limitCharpoly q` are simple with pairwise distinct
moduli, then the dominant root $\lambda$ is real ($\lambda \in \mathbb{R}$) and
$\lim_{n \to \infty} x_{n+1}/x_n = \lambda$. -/
theorem poincare_ratio_of_isLinearLagSolution_real {k : ℕ}
    {p : Fin k → ℕ → ℝ} {q : Fin k → ℝ} {x : ℕ → ℝ}
    (hk : 1 ≤ k) (hq : q ⟨k - 1, by omega⟩ ≠ 0)
    (hx : IsLinearLagSolution p x) (hp : ∀ i : Fin k, Tendsto (p i) atTop (𝓝 (q i)))
    (hnot : ¬ ∀ᶠ n in atTop, x n = 0)
    (hsep : (limitCharpoly q).Separable)
    (hdist : ∀ z₁ z₂ : ℂ, Polynomial.aeval z₁ (limitCharpoly q) = 0 →
      Polynomial.aeval z₂ (limitCharpoly q) = 0 → z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖) :
    ∃ lam : ℝ, Polynomial.aeval lam (limitCharpoly q) = 0 ∧
      (∀ᶠ n in atTop, x n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ x (n + 1) / x n) atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ ‖lagState k x (n + 1)‖ / ‖lagState k x n‖) atTop (𝓝 |lam|) := by
  have hxC : IsLinearLagSolution (fun i n ↦ (p i n : ℂ)) (fun n ↦ (x n : ℂ)) :=
    isLinearLagSolution_ofReal_iff.mpr hx
  have hpC : ∀ i : Fin k, Tendsto (fun n ↦ (p i n : ℂ)) atTop (𝓝 (q i : ℂ)) :=
    fun i ↦ Complex.continuous_ofReal.continuousAt.tendsto.comp (hp i)
  have hnotC : ¬ ∀ᶠ n in atTop, (x n : ℂ) = 0 := fun hev ↦
    hnot (hev.mono fun n hn ↦ Complex.ofReal_eq_zero.mp hn)
  have hqC : ((q ⟨k - 1, by omega⟩ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hsepC : (limitCharpoly (fun i ↦ (q i : ℂ))).Separable := by
    rw [← limitCharpoly_map_ofReal]
    exact hsep.map
  have hdistC : ∀ z₁ z₂ : ℂ, Polynomial.aeval z₁ (limitCharpoly (fun i ↦ (q i : ℂ))) = 0 →
      Polynomial.aeval z₂ (limitCharpoly (fun i ↦ (q i : ℂ))) = 0 → z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖ :=
    fun z₁ z₂ h1 h2 hne ↦ hdist z₁ z₂ ((aeval_limitCharpoly_ofReal_iff q z₁).mpr h1)
      ((aeval_limitCharpoly_ofReal_iff q z₂).mpr h2) hne
  obtain ⟨lamC, hrootC, hx_neC, hratioC, hnormC⟩ :=
    poincare_ratio_of_isLinearLagSolution hk hqC hxC hpC hnotC hsepC hdistC
  have him_zero : lamC.im = 0 := by
    have him_tend : Tendsto (fun n : ℕ ↦ ((x (n + 1) : ℂ) / (x n : ℂ)).im) atTop (𝓝 lamC.im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hratioC
    have him_const : (fun n : ℕ ↦ ((x (n + 1) : ℂ) / (x n : ℂ)).im) = fun _ ↦ 0 := by
      ext n; rw [← Complex.ofReal_div, Complex.ofReal_im]
    rw [him_const] at him_tend
    exact tendsto_nhds_unique him_tend tendsto_const_nhds
  have hlamC_eq : ((lamC.re : ℝ) : ℂ) = lamC := Complex.ext rfl him_zero.symm
  refine ⟨lamC.re, ?_, ?_, ?_, ?_⟩
  · have hrootR : Polynomial.aeval ((lamC.re : ℝ) : ℂ) (limitCharpoly q) = 0 := by
      rw [hlamC_eq]; exact (aeval_limitCharpoly_ofReal_iff q lamC).mpr hrootC
    have hpol : Polynomial.eval lamC.re (limitCharpoly q) = 0 := by
      rw [← Complex.ofReal_eq_zero]
      change (algebraMap ℝ ℂ) (Polynomial.eval lamC.re (limitCharpoly q)) = 0
      rw [Polynomial.eval_eq_sum_range, map_sum]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hrootR
    simpa [Polynomial.aeval_def] using hpol
  · exact hx_neC.mono fun n hn ↦ fun hx0 ↦ hn (by simp [hx0])
  · have hre_tend : Tendsto (fun n : ℕ ↦ ((x (n + 1) : ℂ) / (x n : ℂ)).re) atTop (𝓝 lamC.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hratioC
    refine hre_tend.congr fun n ↦ ?_
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  · rw [← hlamC_eq, Complex.norm_real, Real.norm_eq_abs] at hnormC
    simpa only [norm_lagState_ofReal] using hnormC

end PoincareTheorem

section PoincareWitnesses

/-- Coefficient sequences $p_0(n) = -(1 + \frac{1}{n+1})$ and $p_1(n) = -1$ for the
asymptotically autonomous Fibonacci recurrence
$x_{n+2} - (1 + \frac{1}{n+1}) x_{n+1} - x_n = 0$. -/
@[expose] noncomputable def poincareFibCoeff (i : Fin 2) (n : ℕ) : ℝ :=
  if i = 0 then -(1 + 1 / ((n : ℝ) + 1)) else -1

@[simp, grind =]
theorem poincareFibCoeff_zero (n : ℕ) :
    poincareFibCoeff 0 n = -(1 + 1 / ((n : ℝ) + 1)) := rfl

@[simp, grind =]
theorem poincareFibCoeff_one (n : ℕ) : poincareFibCoeff 1 n = -1 := rfl

/-- Solution of $x_{n+2} = (1 + \frac{1}{n+1}) x_{n+1} + x_n$ with initial values
$x_0 = x_1 = 1$. -/
@[expose] noncomputable def poincareFibSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => (1 + 1 / ((n : ℝ) + 1)) * poincareFibSeq (n + 1) + poincareFibSeq n

@[simp] theorem poincareFibSeq_zero : poincareFibSeq 0 = 1 := rfl

@[simp] theorem poincareFibSeq_one : poincareFibSeq 1 = 1 := rfl

@[simp]
theorem poincareFibSeq_succ_succ (n : ℕ) :
    poincareFibSeq (n + 2) =
      (1 + 1 / ((n : ℝ) + 1)) * poincareFibSeq (n + 1) + poincareFibSeq n := rfl

/-- `poincareFibSeq` solves `IsLinearLagSolution poincareFibCoeff`. -/
theorem isLinearLagSolution_poincareFibSeq :
    IsLinearLagSolution poincareFibCoeff poincareFibSeq := by
  intro n
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, poincareFibCoeff_zero, poincareFibCoeff_one,
    show n + 2 - 1 - 0 = n + 1 by omega, show n + 2 - 1 - 1 = n by omega,
    poincareFibSeq_succ_succ]
  ring

/-- Every term of `poincareFibSeq` satisfies $1 \le x_n$. -/
theorem poincareFibSeq_ge_one (n : ℕ) : 1 ≤ poincareFibSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      simp only [poincareFibSeq_succ_succ]
      nlinarith

/-- By Poincaré's ratio theorem, consecutive ratios of `poincareFibSeq` converge to the golden
ratio $\phi = \frac{1 + \sqrt{5}}{2}$. -/
theorem tendsto_poincareFibSeq_ratio :
    Tendsto (fun n : ℕ ↦ poincareFibSeq (n + 1) / poincareFibSeq n) atTop
      (𝓝 ((1 + √5) / 2)) := by
  let q : Fin 2 → ℝ := fun _ ↦ -1
  let φ : ℝ := (1 + √5) / 2
  let ψ : ℝ := (1 - √5) / 2
  have hsqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : 1 < √5 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
  have hψ_neg : ψ < 0 := by dsimp only [ψ]; linarith
  have hφ_ne_ψ : φ ≠ ψ := by linarith
  have hchar_eq : limitCharpoly q = Polynomial.X ^ 2 - Polynomial.X - 1 := by
    rw [limitCharpoly_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, q, map_neg, map_one]
    ring
  have hfac : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ) := by
    have hsum : φ + ψ = 1 := by dsimp only [φ, ψ]; ring
    have hprod : φ * ψ = -1 := by dsimp only [φ, ψ]; nlinarith [hsqrt5_sq]
    calc (Polynomial.X ^ 2 - Polynomial.X - 1 : ℝ[X])
        = Polynomial.X ^ 2 - Polynomial.C (φ + ψ) * Polynomial.X + Polynomial.C (φ * ψ) := by
            rw [hsum, hprod]; simp; ring
      _ = (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ) := by
            simp only [map_add, map_mul]; ring
  have hsep : (limitCharpoly q).Separable := by
    rw [hchar_eq, hfac]
    refine Polynomial.Separable.mul Polynomial.separable_X_sub_C Polynomial.separable_X_sub_C ?_
    refine ⟨Polynomial.C ((ψ - φ)⁻¹), -Polynomial.C ((ψ - φ)⁻¹), ?_⟩
    have h1 : Polynomial.C ((ψ - φ)⁻¹) * (Polynomial.X - Polynomial.C φ) +
        -Polynomial.C ((ψ - φ)⁻¹) * (Polynomial.X - Polynomial.C ψ) =
        Polynomial.C ((ψ - φ)⁻¹ * (ψ - φ)) := by
      simp only [map_mul, map_sub]; ring
    rw [h1, inv_mul_cancel₀ (sub_ne_zero.mpr hφ_ne_ψ.symm), map_one]
  have hroot_cases : ∀ z : ℂ, Polynomial.aeval z (limitCharpoly q) = 0 →
      z = (φ : ℂ) ∨ z = (ψ : ℂ) := by
    intro z hz
    rw [hchar_eq, hfac, map_mul, mul_eq_zero] at hz
    simpa [sub_eq_zero] using hz
  have hdist : ∀ z₁ z₂ : ℂ, Polynomial.aeval z₁ (limitCharpoly q) = 0 →
      Polynomial.aeval z₂ (limitCharpoly q) = 0 → z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖ := by
    intro z₁ z₂ h1 h2 hne
    have hnorm_ne : ‖(φ : ℂ)‖ ≠ ‖(ψ : ℂ)‖ := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hφ_pos, abs_of_neg hψ_neg]
      dsimp only [φ, ψ]; linarith
    rcases hroot_cases z₁ h1 with rfl | rfl <;> rcases hroot_cases z₂ h2 with rfl | rfl
    · exact absurd rfl hne
    · exact hnorm_ne
    · exact hnorm_ne.symm
    · exact absurd rfl hne
  have hp : ∀ i : Fin 2, Tendsto (poincareFibCoeff i) atTop (𝓝 (q i)) := by
    intro i
    fin_cases i
    · have h1 : Tendsto (fun n : ℕ ↦ -(1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (-(1 + 0))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).neg
      rw [add_zero] at h1
      refine h1.congr fun n ↦ ?_
      exact (poincareFibCoeff_zero n).symm
    · exact (tendsto_const_nhds (x := (-1 : ℝ))).congr fun n ↦ (poincareFibCoeff_one n).symm
  have hnot : ¬ ∀ᶠ n in atTop, poincareFibSeq n = 0 := by
    rw [Filter.not_eventually]
    exact Frequently.of_forall fun n ↦ by linarith [poincareFibSeq_ge_one n]
  obtain ⟨lam, hroot, _, hratio, _⟩ := poincare_ratio_of_isLinearLagSolution_real
    (hk := by decide) (hq := by simp [q]) isLinearLagSolution_poincareFibSeq hp hnot hsep hdist
  have hlam_nonneg : 0 ≤ lam :=
    ge_of_tendsto' hratio fun n ↦ div_nonneg (by linarith [poincareFibSeq_ge_one (n + 1)])
      (by linarith [poincareFibSeq_ge_one n])
  have hlam_eq : lam = φ := by
    rw [hchar_eq, hfac, map_mul, mul_eq_zero] at hroot
    rcases hroot with h1 | h2
    · simpa [sub_eq_zero] using h1
    · exfalso
      have hpsi : lam = ψ := by simpa [sub_eq_zero] using h2
      linarith
  rwa [hlam_eq] at hratio

/-- Period-4 sequence `(1, 2, -1, -2, 1, 2, ...)` solving $x_{n+2} + x_n = 0$. -/
@[expose] def oscillatingPeriodFourSeq (n : ℕ) : ℝ :=
  match n % 4 with
  | 0 => 1
  | 1 => 2
  | 2 => -1
  | _ => -2

@[simp]
theorem oscillatingPeriodFourSeq_add_four (n : ℕ) :
    oscillatingPeriodFourSeq (n + 4) = oscillatingPeriodFourSeq n := by
  simp [oscillatingPeriodFourSeq]

/-- `oscillatingPeriodFourSeq` solves the constant-coefficient recurrence $x_{n+2} + x_n = 0$. -/
theorem isLinearLagSolution_oscillatingPeriodFourSeq :
    IsLinearLagSolution (fun (i : Fin 2) (_ : ℕ) ↦ if i = 0 then (0 : ℝ) else 1)
      oscillatingPeriodFourSeq := by
  intro n
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
    zero_mul, one_mul, zero_add, show n + 2 - 1 - 0 = n + 1 by omega,
    show n + 2 - 1 - 1 = n by omega]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    simp [oscillatingPeriodFourSeq, Nat.add_mod, h]

/-- Ratio $|x_{n+1}/x_n|$ of `oscillatingPeriodFourSeq` alternates between `2` and `1/2`, so it
does not converge (sharpness of the distinct-modulus hypothesis in Poincaré's ratio theorem). -/
theorem not_tendsto_abs_ratio_oscillatingPeriodFourSeq :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ |oscillatingPeriodFourSeq (n + 1) / oscillatingPeriodFourSeq n|)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have heven : Tendsto
      (fun k : ℕ ↦ |oscillatingPeriodFourSeq (4 * k + 1) / oscillatingPeriodFourSeq (4 * k)|)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hodd : Tendsto
      (fun k : ℕ ↦ |oscillatingPeriodFourSeq (4 * k + 2) / oscillatingPeriodFourSeq (4 * k + 1)|)
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have heven_val :
      (fun k : ℕ ↦ |oscillatingPeriodFourSeq (4 * k + 1) / oscillatingPeriodFourSeq (4 * k)|) =
        fun _ ↦ 2 := by
    ext k
    simp [oscillatingPeriodFourSeq, Nat.add_mod]
  have hodd_val :
      (fun k : ℕ ↦ |oscillatingPeriodFourSeq (4 * k + 2) / oscillatingPeriodFourSeq (4 * k + 1)|) =
        fun _ ↦ 1 / 2 := by
    ext k
    simp [oscillatingPeriodFourSeq, Nat.add_mod]
    norm_num
  rw [heven_val] at heven
  rw [hodd_val] at hodd
  have h2 := tendsto_nhds_unique heven tendsto_const_nhds
  have h12 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

/-- Root-test limit $\limsup_{n \to \infty} |x_n|^{1/n} = 1$ for `oscillatingPeriodFourSeq`,
matching Pituk's theorem at the characteristic roots $\pm i$ of $\lambda^2 + 1 = 0$. -/
theorem limsup_abs_rpow_oscillatingPeriodFourSeq :
    Filter.limsup (fun n : ℕ ↦ |oscillatingPeriodFourSeq n| ^ ((1 : ℝ) / (n : ℝ))) atTop = 1 := by
  have hnot : ¬ ∀ᶠ n in atTop, oscillatingPeriodFourSeq n = 0 := by
    rw [Filter.not_eventually]
    refine Filter.frequently_atTop.mpr fun N ↦ ⟨4 * N, by omega, ?_⟩
    simp [oscillatingPeriodFourSeq]
  obtain ⟨lam, hroot, _, hlim⟩ := pituk_limsup_abs_rpow_of_isLinearLagSolution_real
    isLinearLagSolution_oscillatingPeriodFourSeq (fun _ ↦ tendsto_const_nhds) hnot
  rw [hlim]
  rw [limitCharpoly_def, Fin.sum_univ_two] at hroot
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
    map_add, map_pow, Polynomial.aeval_X, map_zero, zero_mul, map_one,
    zero_add] at hroot
  have hroot' : lam ^ 2 + 1 = 0 := by
    simpa [show 2 - 1 - 1 = 0 by rfl, pow_zero] using hroot
  have hnorm_sq : ‖lam‖ ^ 2 = 1 := by
    have h1 : ‖lam ^ 2‖ = ‖(-1 : ℂ)‖ := by rw [add_eq_zero_iff_eq_neg.mp hroot']
    simpa [norm_pow] using h1
  nlinarith [norm_nonneg lam]

end PoincareWitnesses

end Dynamics
