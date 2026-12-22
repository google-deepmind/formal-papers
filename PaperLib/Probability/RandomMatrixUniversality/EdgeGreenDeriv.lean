module

public import PaperLib.Probability.RandomMatrixUniversality.EdgePoissonSandwich
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Edge Smoothed Observable Derivatives and Rank-2 Resolvent Stability

Provides the deterministic calculus and entrywise resolvent perturbation estimates needed for
edge Green function comparison:

* Real-symmetric resolvent symmetry and elementary 3-step rank-2 perturbation stability
  (`ProbabilityTheory.rank2_resolvent_stability`).
* Exact FTC endpoint derivative of `edgeCountSmooth` along arbitrary smooth Hermitian matrix
  curves (`ProbabilityTheory.hasDerivAt_edgeCountSmooth_curve`) and along `symmElementary`
  perturbations, yielding `C^∞` regularity and closed-form higher derivatives.
* Explicit derivatives `m ≤ 4` of perturbed resolvent entries and sharp bounds on
  `edgeSmoothObs` and `edgeObsPartial` both deterministically (`O(η^{-m})`) and on the strong
  local-law event (`O(Ψ)` / `O(Ψ²)`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator

/-- Real normed algebra structure on complex square matrices via Euclidean `L^2` operator norm. -/
local instance instEdgeGreenNormedAlgebra (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Real-Symmetric Resolvent Symmetry and Rank-2 Perturbation Stability -/

section Rank2Stability

/-- Every `Matrix.symmElementary i j` equals its transpose. -/
theorem transpose_symmElementary {N : ℕ} (i j : Fin N) :
    (Matrix.symmElementary i j)ᵀ = Matrix.symmElementary i j := by
  by_cases hij : i = j
  · subst hij; simp [Matrix.symmElementary_self]
  · simp [Matrix.symmElementary_of_ne hij, add_comm]

/-- Every `symmMatrixOfUpper N x` equals its transpose. -/
theorem transpose_symmMatrixOfUpper (N : ℕ) (x : UpperTri N → ℝ) :
    (symmMatrixOfUpper N x)ᵀ = symmMatrixOfUpper N x := by
  ext i j
  rw [Matrix.transpose_apply]
  exact symmMatrixOfUpper_transpose N x i j

/-- Updating one upper-triangular coordinate `p` of `symmMatrixOfUpper` adds `s • symmElementary`.
-/
theorem symmMatrixOfUpper_update_eq (N : ℕ) (x : UpperTri N → ℝ) (p : UpperTri N) (s : ℝ) :
    symmMatrixOfUpper N (Function.update x p s) =
      symmMatrixOfUpper N (Function.update x p 0) + s • Matrix.symmElementary p.val.1 p.val.2 := by
  ext u v
  simp only [symmMatrixOfUpper_def, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  by_cases hp : upperTriIdx u v = p
  · rw [hp, Function.update_self, Function.update_self, Complex.ofReal_zero, zero_add]
    have hE : Matrix.symmElementary p.val.1 p.val.2 u v = 1 := by
      by_cases hij : p.val.1 = p.val.2
      · rw [Matrix.symmElementary_def, ite_eq_left hij]
        have hu : u = p.val.1 ∧ v = p.val.1 := by
          rw [upperTriIdx_def] at hp
          split_ifs at hp with huv
          · have h1 := congrArg (fun q : UpperTri N ↦ q.val.1) hp
            have h2 := congrArg (fun q : UpperTri N ↦ q.val.2) hp
            exact ⟨h1, h2.trans hij.symm⟩
          · have h1 := congrArg (fun q : UpperTri N ↦ q.val.1) hp
            have h2 := congrArg (fun q : UpperTri N ↦ q.val.2) hp
            exact ⟨h2.trans hij.symm, h1⟩
        simp [hu.1, hu.2]
      · rw [Matrix.symmElementary_of_ne hij, Matrix.add_apply]
        rw [upperTriIdx_def] at hp
        split_ifs at hp with huv
        · have h1 : u = p.val.1 := congrArg (fun q : UpperTri N ↦ q.val.1) hp
          have h2 : v = p.val.2 := congrArg (fun q : UpperTri N ↦ q.val.2) hp
          subst h1 h2
          simp [hij]
        · have h1 : v = p.val.1 := congrArg (fun q : UpperTri N ↦ q.val.1) hp
          have h2 : u = p.val.2 := congrArg (fun q : UpperTri N ↦ q.val.2) hp
          subst h1 h2
          simp [Ne.symm hij]
    rw [hE, mul_one]
  · rw [Function.update_of_ne hp, Function.update_of_ne hp]
    have hE0 : Matrix.symmElementary p.val.1 p.val.2 u v = 0 := by
      by_cases hij : p.val.1 = p.val.2
      · rw [Matrix.symmElementary_def, ite_eq_left hij, Matrix.single_apply, ite_eq_right]
        intro hpair
        apply hp
        rcases hpair with ⟨rfl, rfl⟩
        rw [upperTriIdx_def, dite_eq_left (le_refl _)]
        exact Subtype.ext (Prod.ext rfl hij)
      · rw [Matrix.symmElementary_of_ne hij, Matrix.add_apply, Matrix.single_apply,
          Matrix.single_apply]
        have h1 : ¬(p.val.1 = u ∧ p.val.2 = v) := by
          rintro ⟨rfl, rfl⟩; exact hp (upperTriIdx_self p)
        have h2 : ¬(p.val.2 = u ∧ p.val.1 = v) := by
          rintro ⟨rfl, rfl⟩
          exact hp (by rw [upperTriIdx_comm, upperTriIdx_self])
        simp [h1, h2]
    rw [hE0, mul_zero, add_zero]

/-- Shifting coordinate `p` by `t` adds `t • Matrix.symmElementary p.1.1 p.1.2`. -/
theorem symmMatrixOfUpper_update_add (N : ℕ) (x : UpperTri N → ℝ) (p : UpperTri N) (t : ℝ) :
    symmMatrixOfUpper N (Function.update x p (x p + t)) =
      symmMatrixOfUpper N x + t • Matrix.symmElementary p.val.1 p.val.2 := by
  have h0 := symmMatrixOfUpper_update_eq N x p (x p + t)
  have h1 := symmMatrixOfUpper_update_eq N x p (x p)
  rw [Function.update_eq_self] at h1
  rw [h0, h1, add_smul, add_assoc]

/-- Linear expansion of `symmMatrixOfUpper N x` in the `Matrix.symmElementary` basis. -/
theorem symmMatrixOfUpper_eq_sum (N : ℕ) (x : UpperTri N → ℝ) :
    symmMatrixOfUpper N x = ∑ p : UpperTri N, x p • Matrix.symmElementary p.val.1 p.val.2 := by
  ext u v
  rw [symmMatrixOfUpper_def, Matrix.sum_apply]
  rw [Finset.sum_eq_single (upperTriIdx u v)]
  · simp only [Matrix.smul_apply, Complex.real_smul]
    have hE : Matrix.symmElementary (upperTriIdx u v).val.1 (upperTriIdx u v).val.2 u v = 1 := by
      have hupd := symmMatrixOfUpper_update_eq N (fun _ ↦ 0) (upperTriIdx u v) 1
      have hEntry := congrFun (congrFun hupd u) v
      simp only [symmMatrixOfUpper_def, Function.update_self, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, Complex.ofReal_one, Complex.ofReal_zero, zero_add, one_mul] at hEntry
      exact hEntry.symm
    rw [hE, mul_one]
  · intro p _ hp
    simp only [Matrix.smul_apply, Complex.real_smul]
    have hupd := symmMatrixOfUpper_update_eq N (fun _ ↦ 0) p 1
    have hEntry := congrFun (congrFun hupd u) v
    simp only [symmMatrixOfUpper_def, Function.update_of_ne (Ne.symm hp), Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, Complex.ofReal_one, Complex.ofReal_zero, zero_add,
      one_mul] at hEntry
    rw [← hEntry, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The resolvent of a complex-symmetric matrix (`Aᵀ = A`) is symmetric. -/
theorem transpose_inv_sub_smul_one_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hAT : Aᵀ = A) (z : ℂ) : ((A - z • 1)⁻¹)ᵀ = (A - z • 1)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, hAT, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Entrywise symmetry of the resolvent of a complex-symmetric matrix. -/
theorem inv_sub_smul_one_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hAT : Aᵀ = A) (z : ℂ) (a b : Fin N) :
    (A - z • 1)⁻¹ b a = (A - z • 1)⁻¹ a b := by
  have h := congrFun (congrFun (transpose_inv_sub_smul_one_eq hAT z) a) b
  simpa [Matrix.transpose_apply] using h

/-- Exact resolvent identity along a Hermitian perturbation `A + s • B`. -/
theorem resolvent_sub_eq_mul_perturbation {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (s : ℝ) :
    (A + s • B - z • 1)⁻¹ - (A - z • 1)⁻¹ =
      -(s • ((A - z • 1)⁻¹ * B * (A + s • B - z • 1)⁻¹)) := by
  have hAs : (A + s • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  have huA : IsUnit (A - z • 1) := hA.isUnit_sub_smul_one_of_im_ne_zero hz
  have huAs : IsUnit (A + s • B - z • 1) := hAs.isUnit_sub_smul_one_of_im_ne_zero hz
  have hG1 : (A - z • 1)⁻¹ * (A - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp huA)
  have hGs1 : (A + s • B - z • 1) * (A + s • B - z • 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp huAs)
  set G : Matrix (Fin N) (Fin N) ℂ := (A - z • 1)⁻¹
  set Gs : Matrix (Fin N) (Fin N) ℂ := (A + s • B - z • 1)⁻¹
  calc Gs - G
      = 1 * Gs - G * 1 := by simp
    _ = (G * (A - z • 1)) * Gs - G * ((A + s • B - z • 1) * Gs) := by rw [hG1, hGs1]
    _ = G * ((A - z • 1) - (A + s • B - z • 1)) * Gs := by
        simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    _ = G * (-(s • B)) * Gs := by congr 2; abel
    _ = -(s • (G * B * Gs)) := by simp

/-- Entrywise expansion of `U * Matrix.symmElementary i i * V`. -/
theorem mul_symmElementary_self_mul_apply {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ)
    (i a b : Fin N) :
    (U * Matrix.symmElementary i i * V) a b = U a i * V i b := by
  rw [Matrix.symmElementary_self, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hki
    rw [Matrix.mul_single_apply_of_ne _ i i a k hki, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise expansion of `U * Matrix.symmElementary i j * V` for `i ≠ j`. -/
theorem mul_symmElementary_ne_mul_apply {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ)
    {i j : Fin N} (hij : i ≠ j) (a b : Fin N) :
    (U * Matrix.symmElementary i j * V) a b = U a i * V j b + U a j * V i b := by
  have hsingle : ∀ (u v : Fin N), (U * Matrix.single u v (1 : ℂ) * V) a b = U a u * V v b := by
    intro u v
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · rw [Matrix.mul_apply, Finset.sum_eq_single u]
      · simp
      · intro k _ hku; simp [hku.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hkv
      rw [Matrix.mul_single_apply_of_ne _ u v a k hkv, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.symmElementary_of_ne hij, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
    hsingle i j, hsingle j i]

/-- Uniform entrywise norm bound on `(U * Matrix.symmElementary i j * V) a b` for all `i, j`. -/
theorem norm_mul_symmElementary_mul_apply_le {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ)
    (i j a b : Fin N) :
    ‖(U * Matrix.symmElementary i j * V) a b‖ ≤ ‖U a i‖ * ‖V j b‖ + ‖U a j‖ * ‖V i b‖ := by
  by_cases hij : i = j
  · subst hij
    rw [mul_symmElementary_self_mul_apply, norm_mul]
    linarith [mul_nonneg (norm_nonneg (U a i)) (norm_nonneg (V i b))]
  · rw [mul_symmElementary_ne_mul_apply U V hij]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])

/-- **Elementary 3-step rank-2 perturbation stability**: if the resolvent `G = (A - z • 1)⁻¹` of a
real-symmetric matrix `A` satisfies `‖G_{aa} + 1‖ ≤ 2 Ψ` and `‖G_{ab}‖ ≤ Ψ` (`a ≠ b`) with
`0 < Ψ ≤ 1/16`, then for any `|s| ≤ Ψ / 16`, every entry of
`Gs = (A + s • Matrix.symmElementary i j - z • 1)⁻¹` satisfies `‖Gs_{aa} + 1‖ ≤ 3 Ψ`,
`‖Gs_{aa}‖ ≤ 2`, `‖Gs_{ab}‖ ≤ 2 Ψ` (`a ≠ b`), and `‖Gs_{ab}‖ ≤ 2`. -/
theorem rank2_resolvent_stability {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hAT : Aᵀ = A) {z : ℂ} (hz : z.im ≠ 0)
    (i j : Fin N) {Ψ s : ℝ} (hΨ_pos : 0 < Ψ) (hΨ_hi : Ψ ≤ 1 / 16) (hs : |s| ≤ Ψ / 16)
    (hdiag : ∀ a : Fin N, ‖(A - z • 1)⁻¹ a a + 1‖ ≤ 2 * Ψ)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Ψ) :
    let Gs := (A + s • Matrix.symmElementary i j - z • 1)⁻¹
    (∀ a : Fin N, ‖Gs a a + 1‖ ≤ 3 * Ψ) ∧
    (∀ a b : Fin N, a ≠ b → ‖Gs a b‖ ≤ 2 * Ψ) ∧
    (∀ a b : Fin N, ‖Gs a b‖ ≤ 2) := by
  set G : Matrix (Fin N) (Fin N) ℂ := (A - z • 1)⁻¹
  set Gs : Matrix (Fin N) (Fin N) ℂ := (A + s • Matrix.symmElementary i j - z • 1)⁻¹
  have hAsT : (A + s • Matrix.symmElementary i j)ᵀ = A + s • Matrix.symmElementary i j := by
    rw [Matrix.transpose_add, hAT, Matrix.transpose_smul, transpose_symmElementary]
  have hGs_symm : ∀ a b : Fin N, Gs b a = Gs a b := inv_sub_smul_one_symm hAsT z
  have hG_le : ∀ a b : Fin N, ‖G a b‖ ≤ 9 / 8 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have htri : ‖G a a‖ ≤ ‖G a a + 1‖ + ‖(1 : ℂ)‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (G a a + 1) (1 : ℂ)
      simp only [norm_one] at htri
      linarith [hdiag a]
    · linarith [hoff a b hab]
  have hdiff : ∀ a b : Fin N,
      ‖Gs a b - G a b‖ ≤ |s| * (‖G a i‖ * ‖Gs j b‖ + ‖G a j‖ * ‖Gs i b‖) := fun a b ↦ by
    have hres := congrFun (congrFun
      (resolvent_sub_eq_mul_perturbation hA (Matrix.isHermitian_symmElementary i j) hz s) a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul] at hres
    rw [hres, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_mul_symmElementary_mul_apply_le G Gs i j a b) (abs_nonneg s)
  have hs_small : |s| * (9 / 4 : ℝ) ≤ 1 / 4 := by linarith
  -- Step 1: 2×2 block `{i, j} × {i, j}`
  set M : ℝ := max (max ‖Gs i i‖ ‖Gs i j‖) (max ‖Gs j i‖ ‖Gs j j‖)
  have hM_ge : ∀ a b : Fin N, (a = i ∨ a = j) → (b = i ∨ b = j) → ‖Gs a b‖ ≤ M := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := (norm_nonneg (Gs i i)).trans (hM_ge i i (Or.inl rfl) (Or.inl rfl))
  have hstep1_entry : ∀ a b : Fin N, (a = i ∨ a = j) → (b = i ∨ b = j) →
      ‖Gs a b‖ ≤ 9 / 8 + (1 / 4) * M := fun a b ha hb ↦ by
    have htri : ‖Gs a b‖ ≤ ‖G a b‖ + ‖Gs a b - G a b‖ := by
      simpa only [add_sub_cancel] using norm_add_le (G a b) (Gs a b - G a b)
    have hprod1 : ‖G a i‖ * ‖Gs j b‖ ≤ (9 / 8) * M :=
      mul_le_mul (hG_le a i) (hM_ge j b (Or.inr rfl) hb) (norm_nonneg _) (by norm_num)
    have hprod2 : ‖G a j‖ * ‖Gs i b‖ ≤ (9 / 8) * M :=
      mul_le_mul (hG_le a j) (hM_ge i b (Or.inl rfl) hb) (norm_nonneg _) (by norm_num)
    have hd : ‖Gs a b - G a b‖ ≤ |s| * ((9 / 4 : ℝ) * M) :=
      (hdiff a b).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s))
    have hd2 : |s| * ((9 / 4 : ℝ) * M) ≤ (1 / 4) * M := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs_small hM_nn
    linarith [hG_le a b]
  have hM_le2 : M ≤ 2 := by
    have hM_le : M ≤ 9 / 8 + (1 / 4) * M :=
      max_le (max_le (hstep1_entry i i (Or.inl rfl) (Or.inl rfl))
        (hstep1_entry i j (Or.inl rfl) (Or.inr rfl)))
        (max_le (hstep1_entry j i (Or.inr rfl) (Or.inl rfl))
        (hstep1_entry j j (Or.inr rfl) (Or.inr rfl)))
    linarith
  have hblock_diff : ∀ a b : Fin N, (a = i ∨ a = j) → (b = i ∨ b = j) →
      ‖Gs a b - G a b‖ ≤ Ψ := fun a b ha hb ↦ by
    have h1 : ‖G a i‖ * ‖Gs j b‖ ≤ (9 / 8) * 2 :=
      mul_le_mul (hG_le a i) ((hM_ge j b (Or.inr rfl) hb).trans hM_le2)
        (norm_nonneg _) (by norm_num)
    have h2 : ‖G a j‖ * ‖Gs i b‖ ≤ (9 / 8) * 2 :=
      mul_le_mul (hG_le a j) ((hM_ge i b (Or.inl rfl) hb).trans hM_le2)
        (norm_nonneg _) (by norm_num)
    have hd : ‖Gs a b - G a b‖ ≤ |s| * (9 / 2 : ℝ) :=
      (hdiff a b).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s))
    linarith
  -- Step 2: rows/columns `{i, j} × {i, j}ᶜ`
  have hstep2 : ∀ a b : Fin N, (a = i ∨ a = j) → b ≠ i → b ≠ j → ‖Gs a b‖ ≤ 2 * Ψ := by
    intro a b ha hbi hbj
    set Mb : ℝ := max ‖Gs i b‖ ‖Gs j b‖
    have hMb_nn : 0 ≤ Mb := (norm_nonneg (Gs i b)).trans (le_max_left _ _)
    have hrow : ∀ u : Fin N, (u = i ∨ u = j) → ‖Gs u b‖ ≤ Ψ + (1 / 4) * Mb := fun u hu ↦ by
      have hub : u ≠ b := by rcases hu with rfl | rfl <;> [exact hbi.symm; exact hbj.symm]
      have htri : ‖Gs u b‖ ≤ ‖G u b‖ + ‖Gs u b - G u b‖ := by
        simpa only [add_sub_cancel] using norm_add_le (G u b) (Gs u b - G u b)
      have h1 : ‖G u i‖ * ‖Gs j b‖ ≤ (9 / 8) * Mb :=
        mul_le_mul (hG_le u i) (le_max_right _ _) (norm_nonneg _) (by norm_num)
      have h2 : ‖G u j‖ * ‖Gs i b‖ ≤ (9 / 8) * Mb :=
        mul_le_mul (hG_le u j) (le_max_left _ _) (norm_nonneg _) (by norm_num)
      have hd : ‖Gs u b - G u b‖ ≤ |s| * ((9 / 4 : ℝ) * Mb) :=
        (hdiff u b).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s))
      have hd2 : |s| * ((9 / 4 : ℝ) * Mb) ≤ (1 / 4) * Mb := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs_small hMb_nn
      linarith [hoff u b hub]
    have hMb_le : Mb ≤ Ψ + (1 / 4) * Mb := max_le (hrow i (Or.inl rfl)) (hrow j (Or.inr rfl))
    have hMb_2 : Mb ≤ 2 * Ψ := by linarith
    rcases ha with rfl | rfl
    · exact (le_max_left _ _).trans hMb_2
    · exact (le_max_right _ _).trans hMb_2
  -- Step 3: exterior `{i, j}ᶜ × {i, j}ᶜ`
  have hstep3 : ∀ a b : Fin N, a ≠ i → a ≠ j → b ≠ i → b ≠ j → ‖Gs a b - G a b‖ ≤ Ψ := by
    intro a b hai haj hbi hbj
    have h1 : ‖G a i‖ * ‖Gs j b‖ ≤ Ψ * (2 * Ψ) :=
      mul_le_mul (hoff a i hai) (hstep2 j b (Or.inr rfl) hbi hbj) (norm_nonneg _) hΨ_pos.le
    have h2 : ‖G a j‖ * ‖Gs i b‖ ≤ Ψ * (2 * Ψ) :=
      mul_le_mul (hoff a j haj) (hstep2 i b (Or.inl rfl) hbi hbj) (norm_nonneg _) hΨ_pos.le
    have hd : ‖Gs a b - G a b‖ ≤ |s| * (4 * Ψ * Ψ) :=
      (hdiff a b).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s))
    have h4Ψ : 4 * Ψ * Ψ ≤ 1 := by nlinarith
    have hd2 : |s| * (4 * Ψ * Ψ) ≤ |s| * 1 := mul_le_mul_of_nonneg_left h4Ψ (abs_nonneg s)
    linarith
  -- Assemble all three conclusions
  have hdiag_out : ∀ a : Fin N, ‖Gs a a + 1‖ ≤ 3 * Ψ := fun a ↦ by
    have htri : ‖Gs a a + 1‖ ≤ ‖G a a + 1‖ + ‖Gs a a - G a a‖ := by
      have h1 := norm_add_le (G a a + 1) (Gs a a - G a a)
      rwa [show G a a + 1 + (Gs a a - G a a) = Gs a a + 1 by ring] at h1
    have hda : ‖Gs a a - G a a‖ ≤ Ψ := by
      by_cases ha : a = i ∨ a = j
      · exact hblock_diff a a ha ha
      · push Not at ha
        exact hstep3 a a ha.1 ha.2 ha.1 ha.2
    linarith [hdiag a]
  have hoff_out : ∀ a b : Fin N, a ≠ b → ‖Gs a b‖ ≤ 2 * Ψ := fun a b hab ↦ by
    by_cases ha : a = i ∨ a = j
    · by_cases hb : b = i ∨ b = j
      · have htri : ‖Gs a b‖ ≤ ‖G a b‖ + ‖Gs a b - G a b‖ := by
          simpa only [add_sub_cancel] using norm_add_le (G a b) (Gs a b - G a b)
        linarith [hoff a b hab, hblock_diff a b ha hb]
      · push Not at hb
        exact hstep2 a b ha hb.1 hb.2
    · push Not at ha
      by_cases hb : b = i ∨ b = j
      · rw [hGs_symm b a]
        exact hstep2 b a hb ha.1 ha.2
      · push Not at hb
        have htri : ‖Gs a b‖ ≤ ‖G a b‖ + ‖Gs a b - G a b‖ := by
          simpa only [add_sub_cancel] using norm_add_le (G a b) (Gs a b - G a b)
        linarith [hoff a b hab, hstep3 a b ha.1 ha.2 hb.1 hb.2]
  refine ⟨hdiag_out, hoff_out, fun a b ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    have htri : ‖Gs a a‖ ≤ ‖Gs a a + 1‖ + ‖(1 : ℂ)‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (Gs a a + 1) (1 : ℂ)
    simp only [norm_one] at htri
    linarith [hdiag_out a]
  · linarith [hoff_out a b hab]

end Rank2Stability

/-! ### Section 2: Exact FTC Endpoint Derivative of `edgeCountSmooth` -/

section EndpointDerivative

private lemma hasDerivAt_inv_sub_real_add_mul_I {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η : ℝ} (hη : η ≠ 0) (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (A - ((u : ℂ) + (η : ℂ) * I) • 1)⁻¹)
      ((A - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹ * (A - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹) y := by
  have hB : (-(1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]
  have hz_im : (((η : ℂ) * I)).im ≠ 0 := by simp [hη]
  have hd := hA.hasDerivAt_inv_add_smul_sub_smul_one hB y hz_im
  have hfun : (fun u : ℝ ↦ (A + u • (-(1 : Matrix (Fin N) (Fin N) ℂ)) - ((η : ℂ) * I) • 1)⁻¹) =
      fun u : ℝ ↦ (A - ((u : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by
    funext u
    congr 1
    ext a b
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have harg : A + y • (-(1 : Matrix (Fin N) (Fin N) ℂ)) - ((η : ℂ) * I) • 1 =
      A - ((y : ℂ) + (η : ℂ) * I) • 1 := by
    ext a b
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  rw [harg]
  simp

private lemma hasDerivAt_resolvent_along_curve {N : ℕ}
    {M M' : ℝ → Matrix (Fin N) (Fin N) ℂ} {t : ℝ} {z : ℂ}
    (hMt : (M t).IsHermitian) (hM_diff : HasDerivAt M (M' t) t) (hz : z.im ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (M s - z • 1)⁻¹)
      (-((M t - z • 1)⁻¹ * M' t * (M t - z • 1)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hMt.isUnit_sub_smul_one_of_im_ne_zero hz
  have hd : HasDerivAt (fun s : ℝ ↦ M s - z • (1 : Matrix (Fin N) (Fin N) ℂ)) (M' t) t :=
    hM_diff.sub_const _
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hd hu
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using! hi

/-- **Exact FTC endpoint derivative of `edgeCountSmooth`** along any smooth Hermitian curve
`s ↦ M s` with locally bounded derivative `M'`: the `y`-integral collapses to its endpoints
`a + i η` and `b + i η`. -/
theorem hasDerivAt_edgeCountSmooth_curve {N : ℕ} {M M' : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {a b η t C_M : ℝ} (hη : 0 < η) (hMh : ∀ s, (M s).IsHermitian)
    (hM_diff : ∀ s, HasDerivAt M (M' s) s)
    (hM'_bound : ∀ s ∈ Set.Ioo (t - 1) (t + 1), ‖M' s‖ ≤ C_M) :
    HasDerivAt (fun s : ℝ ↦ edgeCountSmooth (M s) a b η)
      (Real.pi⁻¹ * ((M' t * (M t - ((a : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace -
        (M' t * (M t - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) t := by
  let R : ℝ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun s y ↦ (M s - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹
  let F : ℝ → ℝ → ℝ := fun s y ↦ ((R s y).trace).im
  let F' : ℝ → ℝ → ℝ := fun s y ↦ ((-(R s y * M' s * R s y)).trace).im
  let trCLM := (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
  have hz_im : ∀ y : ℝ, (((y : ℂ) + (η : ℂ) * I)).im ≠ 0 := fun y ↦ by
    simp [hη.ne']
  have hR_cont_y : ∀ s : ℝ, Continuous (fun y : ℝ ↦ R s y) := fun s ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_inv_sub_real_add_mul_I (hMh s) hη.ne' y).continuousAt
  have hF_cont_y : ∀ s : ℝ, Continuous (F s) := fun s ↦
    Complex.continuous_im.comp (trCLM.continuous.comp (hR_cont_y s))
  have hF'_cont_y : Continuous (F' t) := by
    have hmul : Continuous (fun y : ℝ ↦ -(R t y * M' t * R t y)) :=
      (((hR_cont_y t).mul continuous_const).mul (hR_cont_y t)).neg
    exact Complex.continuous_im.comp (trCLM.continuous.comp hmul)
  have hdiff_s : ∀ y : ℝ, ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ F u y) (F' s y) s := fun y s ↦ by
    have hR := hasDerivAt_resolvent_along_curve (hMh s) (hM_diff s) (hz_im y)
    have htr := trCLM.hasFDerivAt.comp_hasDerivAt s hR
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  set B_dom : ℝ := (N : ℝ) * (η⁻¹ * max C_M 0 * η⁻¹)
  have hdom : ∀ y : ℝ, ∀ s ∈ Set.Ioo (t - 1) (t + 1), ‖F' s y‖ ≤ B_dom := fun y s hs ↦ by
    have hR_norm : ‖R s y‖ ≤ η⁻¹ := by
      have h1 := (hMh s).l2_opNorm_inv_sub_smul_one_le (z := (y : ℂ) + (η : ℂ) * I)
        (by simpa using hz_im y)
      simpa [R, abs_of_pos hη] using h1
    have hM'_le : ‖M' s‖ ≤ max C_M 0 := (hM'_bound s hs).trans (le_max_left _ _)
    have hprod_norm : ‖-(R s y * M' s * R s y)‖ ≤ η⁻¹ * max C_M 0 * η⁻¹ := by
      rw [norm_neg]
      calc ‖R s y * M' s * R s y‖
          ≤ ‖R s y * M' s‖ * ‖R s y‖ := norm_mul_le _ _
        _ ≤ (‖R s y‖ * ‖M' s‖) * ‖R s y‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (η⁻¹ * max C_M 0) * η⁻¹ := by gcongr
    have htr_norm : ‖(-(R s y * M' s * R s y)).trace‖ ≤ (N : ℝ) * ‖-(R s y * M' s * R s y)‖ := by
      simp only [Matrix.trace, Matrix.diag]
      calc ‖∑ u : Fin N, (-(R s y * M' s * R s y)) u u‖
          ≤ ∑ u : Fin N, ‖(-(R s y * M' s * R s y)) u u‖ := norm_sum_le _ _
        _ ≤ ∑ _u : Fin N, ‖-(R s y * M' s * R s y)‖ :=
            Finset.sum_le_sum fun u _ ↦ Matrix.norm_apply_le_l2_opNorm _ u u
        _ = (N : ℝ) * ‖-(R s y * M' s * R s y)‖ := by simp
    calc ‖F' s y‖ = |((-(R s y * M' s * R s y)).trace).im| := Real.norm_eq_abs _
      _ ≤ ‖(-(R s y * M' s * R s y)).trace‖ := Complex.abs_im_le_norm _
      _ ≤ (N : ℝ) * ‖-(R s y * M' s * R s y)‖ := htr_norm
      _ ≤ B_dom := mul_le_mul_of_nonneg_left hprod_norm (Nat.cast_nonneg N)
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := a) (b := b) (μ := volume) (s := Set.Ioo (t - 1) (t + 1)) (F := F) (F' := F')
    (bound := fun _ ↦ B_dom)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s ↦ (hF_cont_y s).aestronglyMeasurable)
    ((hF_cont_y t).intervalIntegrable (μ := volume) a b)
    hF'_cont_y.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y _ s hs ↦ hdom y s hs)
    (continuous_const.intervalIntegrable (μ := volume) a b)
    (Filter.Eventually.of_forall fun y _ s _ ↦ hdiff_s y s)).2
  -- Evaluate `∫_a^b F' t y dy` by FTC in `y`
  let G_ant : ℝ → ℝ := fun y ↦ -((M' t * R t y).trace).im
  have hG_deriv : ∀ y : ℝ, HasDerivAt G_ant (F' t y) y := fun y ↦ by
    have hRy := hasDerivAt_inv_sub_real_add_mul_I (hMh t) hη.ne' y
    have hmul : HasDerivAt (fun u : ℝ ↦ M' t * R t u) (M' t * (R t y * R t y)) y :=
      hRy.const_mul (M' t)
    have htr := trCLM.hasFDerivAt.comp_hasDerivAt y hmul
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y htr).neg
    refine him.congr_deriv ?_
    dsimp only [F', trCLM]
    rw [Matrix.trace_neg, Complex.neg_im, Matrix.mul_assoc (R t y),
      Matrix.trace_mul_comm (R t y), Matrix.mul_assoc]
    rfl
  have hftc : ∫ y in a..b, F' t y = G_ant b - G_ant a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG_deriv y)
      (hF'_cont_y.intervalIntegrable (μ := volume) a b)
  have hval : G_ant b - G_ant a =
      ((M' t * R t a).trace - (M' t * R t b).trace).im := by
    dsimp only [G_ant]
    rw [Complex.sub_im]
    ring
  have hscaled := hparam.const_mul Real.pi⁻¹
  rw [hftc, hval] at hscaled
  have hfun : (fun s : ℝ ↦ edgeCountSmooth (M s) a b η) = fun s ↦ Real.pi⁻¹ * ∫ y in a..b, F s y :=
    funext fun s ↦ edgeCountSmooth_def (M s) a b η
  rw [hfun]
  exact hscaled

/-- First derivative of `t ↦ edgeCountSmooth (A + t • B) a b η` along a Hermitian line. -/
theorem hasDerivAt_edgeCountSmooth_perturbed {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ edgeCountSmooth (A + s • B) a b η)
      (Real.pi⁻¹ * ((B * Matrix.perturbedResolvent A B ((a : ℂ) + (η : ℂ) * I) t).trace -
        (B * Matrix.perturbedResolvent A B ((b : ℂ) + (η : ℂ) * I) t).trace).im) t := by
  have hMh : ∀ s : ℝ, (A + s • B).IsHermitian := fun s ↦
    hA.add (hB.smul (by simp [IsSelfAdjoint]))
  have hdiff : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ A + u • B) B s := fun s ↦ by
    simpa only [one_smul] using! ((hasDerivAt_id s).smul_const B).const_add A
  simpa [Matrix.perturbedResolvent_def] using!
    hasDerivAt_edgeCountSmooth_curve (M := fun s ↦ A + s • B) (M' := fun _ ↦ B)
      (C_M := ‖B‖) hη hMh hdiff (fun _ _ ↦ le_rfl)

/-- Trace of `Matrix.symmElementary i i * R` equals `R i i`. -/
theorem trace_symmElementary_self_mul {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    (Matrix.symmElementary i i * R).trace = R i i := by
  rw [Matrix.symmElementary_self, Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  · intro u _ hui
    rw [Matrix.diag_apply, Matrix.single_mul_apply_of_ne _ i i u u hui]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of `Matrix.symmElementary i j * R` equals `2 * R i j` when `i ≠ j` and `Rᵀ = R`. -/
theorem trace_symmElementary_ne_mul {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hRT : Rᵀ = R) {i j : Fin N} (hij : i ≠ j) :
    (Matrix.symmElementary i j * R).trace = 2 * R i j := by
  have hsingle : ∀ u v : Fin N, (Matrix.single u v (1 : ℂ) * R).trace = R v u := fun u v ↦ by
    rw [Matrix.trace, Finset.sum_eq_single u]
    · simp [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    · intro k _ hku
      rw [Matrix.diag_apply, Matrix.single_mul_apply_of_ne _ u v k k hku]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.symmElementary_of_ne hij, Matrix.add_mul, Matrix.trace_add,
    hsingle i j, hsingle j i]
  have hji : R j i = R i j := by
    have := congrFun (congrFun hRT i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji]; ring

/-- Diagonal `symmElementary i i` derivative of `edgeCountSmooth`. -/
theorem hasDerivAt_edgeCountSmooth_symmElementary_diag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {a b η : ℝ} (hη : 0 < η) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i i) a b η)
      (Real.pi⁻¹ * ((Matrix.perturbedResolvent A (Matrix.symmElementary i i)
          ((a : ℂ) + (η : ℂ) * I) t i i).im -
        (Matrix.perturbedResolvent A (Matrix.symmElementary i i)
          ((b : ℂ) + (η : ℂ) * I) t i i).im)) t := by
  have hd := hasDerivAt_edgeCountSmooth_perturbed (a := a) (b := b) hA
    (Matrix.isHermitian_symmElementary i i) hη t
  simpa only [trace_symmElementary_self_mul, Complex.sub_im] using hd

/-- Off-diagonal `symmElementary i j` (`i ≠ j`) derivative of `edgeCountSmooth` for `Aᵀ = A`. -/
theorem hasDerivAt_edgeCountSmooth_symmElementary_offDiag {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hAT : Aᵀ = A) {a b η : ℝ} (hη : 0 < η)
    {i j : Fin N} (hij : i ≠ j) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i j) a b η)
      ((2 / Real.pi) * ((Matrix.perturbedResolvent A (Matrix.symmElementary i j)
          ((a : ℂ) + (η : ℂ) * I) t i j).im -
        (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
          ((b : ℂ) + (η : ℂ) * I) t i j).im)) t := by
  have hd := hasDerivAt_edgeCountSmooth_perturbed (a := a) (b := b) hA
    (Matrix.isHermitian_symmElementary i j) hη t
  have hAt : (A + t • Matrix.symmElementary i j)ᵀ = A + t • Matrix.symmElementary i j := by
    rw [Matrix.transpose_add, hAT, Matrix.transpose_smul, transpose_symmElementary]
  have hRa : (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
      ((a : ℂ) + (η : ℂ) * I) t)ᵀ =
      Matrix.perturbedResolvent A (Matrix.symmElementary i j) ((a : ℂ) + (η : ℂ) * I) t := by
    rw [Matrix.perturbedResolvent_def]
    exact transpose_inv_sub_smul_one_eq hAt _
  have hRb : (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
      ((b : ℂ) + (η : ℂ) * I) t)ᵀ =
      Matrix.perturbedResolvent A (Matrix.symmElementary i j) ((b : ℂ) + (η : ℂ) * I) t := by
    rw [Matrix.perturbedResolvent_def]
    exact transpose_inv_sub_smul_one_eq hAt _
  rw [trace_symmElementary_ne_mul hRa hij, trace_symmElementary_ne_mul hRb hij] at hd
  refine hd.congr_deriv ?_
  rw [Complex.sub_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- `t ↦ edgeCountSmooth (A + t • B) a b η` is `C^∞` on `ℝ` for Hermitian `A, B` and `η > 0`. -/
theorem contDiff_edgeCountSmooth_perturbed {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a b η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeCountSmooth (A + t • B) a b η) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_edgeCountSmooth_perturbed hA hB hη t).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ edgeCountSmooth (A + t • B) a b η) = fun t ↦
      Real.pi⁻¹ * ((B * Matrix.perturbedResolvent A B ((a : ℂ) + (η : ℂ) * I) t).trace -
        (B * Matrix.perturbedResolvent A B ((b : ℂ) + (η : ℂ) * I) t).trace).im :=
    funext fun t ↦ (hasDerivAt_edgeCountSmooth_perturbed hA hB hη t).deriv
  rw [hderiv]
  have htr_cd : ∀ z : ℂ, z.im ≠ 0 →
      ContDiff ℝ ∞ (fun t : ℝ ↦ (B * Matrix.perturbedResolvent A B z t).trace) := fun z hz ↦ by
    have hfun : (fun t : ℝ ↦ (B * Matrix.perturbedResolvent A B z t).trace) =
        fun t ↦ ∑ i : Fin N, ∑ j : Fin N, B i j * Matrix.perturbedResolvent A B z t j i := by
      funext t
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hfun]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      contDiff_const.mul (Matrix.contDiff_perturbedResolvent_apply hA hB hz j i)
  have hza : (((a : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  exact contDiff_const.mul (Complex.imCLM.contDiff.comp ((htr_cd _ hza).sub (htr_cd _ hzb)))

/-- Higher derivatives `m + 1` of `edgeCountSmooth` along a diagonal perturbation
`symmElementary i i`. -/
theorem iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {a b η : ℝ} (hη : 0 < η)
    (i : Fin N) (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i i) a b η)
        t =
      Real.pi⁻¹ *
        (iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i i)
            ((a : ℂ) + (η : ℂ) * I) s i i).im) t -
         iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i i)
            ((b : ℂ) + (η : ℂ) * I) s i i).im) t) := by
  have hza : (((a : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hca := Matrix.contDiff_perturbedResolvent_apply_im hA
    (Matrix.isHermitian_symmElementary i i) hza i i
  have hcb := Matrix.contDiff_perturbedResolvent_apply_im hA
    (Matrix.isHermitian_symmElementary i i) hzb i i
  have hderiv : deriv (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i i) a b η) =
      fun s ↦ Real.pi⁻¹ * ((Matrix.perturbedResolvent A (Matrix.symmElementary i i)
          ((a : ℂ) + (η : ℂ) * I) s i i).im -
        (Matrix.perturbedResolvent A (Matrix.symmElementary i i)
          ((b : ℂ) + (η : ℂ) * I) s i i).im) :=
    funext fun s ↦ (hasDerivAt_edgeCountSmooth_symmElementary_diag hA hη i s).deriv
  rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (hca.contDiffAt.of_le (by exact_mod_cast le_top))
      (hcb.contDiffAt.of_le (by exact_mod_cast le_top))]

/-- Higher derivatives `m + 1` of `edgeCountSmooth` along an off-diagonal perturbation
`symmElementary i j` (`i ≠ j`) for `Aᵀ = A`. -/
theorem iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hAT : Aᵀ = A) {a b η : ℝ} (hη : 0 < η)
    {i j : Fin N} (hij : i ≠ j) (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i j) a b η)
        t =
      (2 / Real.pi) *
        (iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
            ((a : ℂ) + (η : ℂ) * I) s i j).im) t -
         iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
            ((b : ℂ) + (η : ℂ) * I) s i j).im) t) := by
  have hza : (((a : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hca := Matrix.contDiff_perturbedResolvent_apply_im hA
    (Matrix.isHermitian_symmElementary i j) hza i j
  have hcb := Matrix.contDiff_perturbedResolvent_apply_im hA
    (Matrix.isHermitian_symmElementary i j) hzb i j
  have hderiv : deriv (fun s : ℝ ↦ edgeCountSmooth (A + s • Matrix.symmElementary i j) a b η) =
      fun s ↦ (2 / Real.pi) * ((Matrix.perturbedResolvent A (Matrix.symmElementary i j)
          ((a : ℂ) + (η : ℂ) * I) s i j).im -
        (Matrix.perturbedResolvent A (Matrix.symmElementary i j)
          ((b : ℂ) + (η : ℂ) * I) s i j).im) :=
    funext fun s ↦ (hasDerivAt_edgeCountSmooth_symmElementary_offDiag hA hAT hη hij s).deriv
  rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (hca.contDiffAt.of_le (by exact_mod_cast le_top))
      (hcb.contDiffAt.of_le (by exact_mod_cast le_top))]

/-- Derivative of `edgeCountSmooth` along the trigonometric interpolation path
`Z(θ) = cos θ • x + sin θ • y`, decomposed into coordinate derivatives. -/
theorem hasDerivAt_edgeCountSmooth_trig {N : ℕ} (x y : UpperTri N → ℝ)
    {a b η : ℝ} (hη : 0 < η) (θ : ℝ) :
    let Z : ℝ → UpperTri N → ℝ := fun u p ↦ Real.cos u * x p + Real.sin u * y p
    let W : UpperTri N → ℝ := fun p ↦ -Real.sin θ * x p + Real.cos θ * y p
    HasDerivAt (fun u : ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N (Z u)) a b η)
      (∑ p : UpperTri N, W p *
        deriv (fun s : ℝ ↦ edgeCountSmooth
          (symmMatrixOfUpper N (Function.update (Z θ) p s)) a b η) (Z θ p)) θ := by
  intro Z W
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ symmMatrixOfUpper N (Z u)
  let M' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦
    symmMatrixOfUpper N (fun p ↦ -Real.sin u * x p + Real.cos u * y p)
  have hM_eq : ∀ u : ℝ, M u =
      Real.cos u • symmMatrixOfUpper N x + Real.sin u • symmMatrixOfUpper N y := fun u ↦ by
    dsimp only [M, Z]
    rw [← symmMatrixOfUpper_smul_add]
    rfl
  have hM'_eq : ∀ u : ℝ, M' u =
      (-Real.sin u) • symmMatrixOfUpper N x + Real.cos u • symmMatrixOfUpper N y := fun u ↦ by
    dsimp only [M']
    rw [← symmMatrixOfUpper_smul_add]
    rfl
  have hM_diff : ∀ u : ℝ, HasDerivAt M (M' u) u := fun u ↦ by
    have h1 := ((Real.hasDerivAt_cos u).smul_const (symmMatrixOfUpper N x)).fun_add
      ((Real.hasDerivAt_sin u).smul_const (symmMatrixOfUpper N y))
    have hfun : (fun s : ℝ ↦ Real.cos s • symmMatrixOfUpper N x +
        Real.sin s • symmMatrixOfUpper N y) = M := funext fun s ↦ (hM_eq s).symm
    rw [hfun] at h1
    exact h1.congr_deriv (hM'_eq u).symm
  have hM'_bd : ∀ u ∈ Set.Ioo (θ - 1) (θ + 1),
      ‖M' u‖ ≤ ‖symmMatrixOfUpper N x‖ + ‖symmMatrixOfUpper N y‖ := fun u _ ↦ by
    rw [hM'_eq u]
    calc ‖(-Real.sin u) • symmMatrixOfUpper N x + Real.cos u • symmMatrixOfUpper N y‖
        ≤ ‖(-Real.sin u) • symmMatrixOfUpper N x‖ +
          ‖Real.cos u • symmMatrixOfUpper N y‖ := norm_add_le _ _
      _ = |-Real.sin u| * ‖symmMatrixOfUpper N x‖ +
          |Real.cos u| * ‖symmMatrixOfUpper N y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖symmMatrixOfUpper N x‖ + 1 * ‖symmMatrixOfUpper N y‖ := by
          rw [abs_neg]
          gcongr
          · exact Real.abs_sin_le_one u
          · exact Real.abs_cos_le_one u
      _ = ‖symmMatrixOfUpper N x‖ + ‖symmMatrixOfUpper N y‖ := by ring
  have hcurve := hasDerivAt_edgeCountSmooth_curve (a := a) (b := b) hη
    (fun u ↦ isHermitian_symmMatrixOfUpper N (Z u)) hM_diff hM'_bd
  refine hcurve.congr_deriv ?_
  set Ra : Matrix (Fin N) (Fin N) ℂ := (M θ - ((a : ℂ) + (η : ℂ) * I) • 1)⁻¹
  set Rb : Matrix (Fin N) (Fin N) ℂ := (M θ - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹
  have hM'sum : M' θ = ∑ p : UpperTri N, W p • Matrix.symmElementary p.val.1 p.val.2 :=
    symmMatrixOfUpper_eq_sum N W
  have hcoord : ∀ p : UpperTri N,
      deriv (fun s : ℝ ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update (Z θ) p s)) a b η) (Z θ p) =
      Real.pi⁻¹ * ((Matrix.symmElementary p.val.1 p.val.2 * Ra).trace -
        (Matrix.symmElementary p.val.1 p.val.2 * Rb).trace).im := fun p ↦ by
    have hfun : (fun s : ℝ ↦ edgeCountSmooth
        (symmMatrixOfUpper N (Function.update (Z θ) p s)) a b η) =
      fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update (Z θ) p 0) +
        s • Matrix.symmElementary p.val.1 p.val.2) a b η :=
      funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
    rw [hfun]
    have hd := (hasDerivAt_edgeCountSmooth_perturbed (a := a) (b := b)
      (isHermitian_symmMatrixOfUpper N (Function.update (Z θ) p 0))
      (Matrix.isHermitian_symmElementary p.val.1 p.val.2) hη (Z θ p)).deriv
    rw [hd]
    have hback : symmMatrixOfUpper N (Function.update (Z θ) p 0) +
        (Z θ p) • Matrix.symmElementary p.val.1 p.val.2 = M θ := by
      rw [← symmMatrixOfUpper_update_eq, Function.update_eq_self]
    simp [Matrix.perturbedResolvent_def, hback, Ra, Rb]
  simp_rw [hcoord]
  rw [hM'sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum,
    ← Finset.sum_sub_distrib, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, ← smul_sub,
    Complex.smul_im, smul_eq_mul]
  ring

end EndpointDerivative

/-! ### Section 3: Explicit Resolvent Entry Derivatives and Bounds (`m ≤ 4`) -/

section ResolventEntryDerivatives

/-- Predicate asserting that every diagonal entry of a resolvent `R` lies within `3 Ψ` of `-1`,
every off-diagonal entry has norm `≤ 2 Ψ`, and every entry has norm `≤ 2`. -/
def IsGoodEdgeResolvent {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (Ψ : ℝ) : Prop :=
  (∀ a : Fin N, ‖R a a + 1‖ ≤ 3 * Ψ) ∧
  (∀ a b : Fin N, a ≠ b → ‖R a b‖ ≤ 2 * Ψ) ∧
  (∀ a b : Fin N, ‖R a b‖ ≤ 2)

/-- Definitional expansion of `IsGoodEdgeResolvent`. -/
theorem isGoodEdgeResolvent_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (Ψ : ℝ) :
    IsGoodEdgeResolvent R Ψ ↔
      (∀ a : Fin N, ‖R a a + 1‖ ≤ 3 * Ψ) ∧
      (∀ a b : Fin N, a ≠ b → ‖R a b‖ ≤ 2 * Ψ) ∧
      (∀ a b : Fin N, ‖R a b‖ ≤ 2) := Iff.rfl

/-- `IsGoodEdgeResolvent` holds trivially on empty `Fin 0` matrices. -/
@[simp] theorem isGoodEdgeResolvent_fin_zero (R : Matrix (Fin 0) (Fin 0) ℂ) (Ψ : ℝ) :
    IsGoodEdgeResolvent R Ψ :=
  ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩

/-- Uniform entrywise bound on `(R * (Matrix.symmElementary i j * R) ^ m) a b` when every entry of
`R` has norm at most `M`. -/
theorem norm_mul_pow_symmElementary_apply_le {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hR : ∀ a b : Fin N, ‖R a b‖ ≤ M) (i j : Fin N) :
    ∀ (m : ℕ) (a b : Fin N),
      ‖(R * (Matrix.symmElementary i j * R) ^ m) a b‖ ≤ 2 ^ m * M ^ (m + 1)
  | 0, a, b => by
    simpa [pow_zero, pow_one] using hR a b
  | m + 1, a, b => by
    have heq : R * (Matrix.symmElementary i j * R) ^ (m + 1) =
        (R * (Matrix.symmElementary i j * R) ^ m) * Matrix.symmElementary i j * R := by
      rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [heq]
    have ih := norm_mul_pow_symmElementary_apply_le hM hR i j m
    calc ‖((R * (Matrix.symmElementary i j * R) ^ m) * Matrix.symmElementary i j * R) a b‖
        ≤ ‖(R * (Matrix.symmElementary i j * R) ^ m) a i‖ * ‖R j b‖ +
          ‖(R * (Matrix.symmElementary i j * R) ^ m) a j‖ * ‖R i b‖ :=
          norm_mul_symmElementary_mul_apply_le _ R i j a b
      _ ≤ (2 ^ m * M ^ (m + 1)) * M + (2 ^ m * M ^ (m + 1)) * M :=
          add_le_add (mul_le_mul (ih a i) (hR j b) (norm_nonneg _) (by positivity))
            (mul_le_mul (ih a j) (hR i b) (norm_nonneg _) (by positivity))
      _ = 2 ^ (m + 1) * M ^ (m + 2) := by rw [pow_succ, pow_succ]; ring

/-- Diagonal `m`-th power entry identity for `Matrix.symmElementary i i`. -/
theorem mul_pow_symmElementary_self_apply {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    ∀ m : ℕ, (R * (Matrix.symmElementary i i * R) ^ m) i i = (R i i) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have heq : R * (Matrix.symmElementary i i * R) ^ (m + 1) =
        (R * (Matrix.symmElementary i i * R) ^ m) * Matrix.symmElementary i i * R := by
      rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [heq, mul_symmElementary_self_mul_apply, mul_pow_symmElementary_self_apply R i m, ← pow_succ]

/-- Explicit `m = 1, 2, 3` formulas for `(R * (symmElementary i j * R) ^ m) i j` when `i ≠ j` and
`Rᵀ = R`. -/
theorem mul_pow_symmElementary_ne_apply_123 {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hRT : Rᵀ = R) {i j : Fin N} (hij : i ≠ j) :
    (R * (Matrix.symmElementary i j * R) ^ 1) i j = R i i * R j j + R i j ^ 2 ∧
    (R * (Matrix.symmElementary i j * R) ^ 2) i j =
      3 * R i i * R j j * R i j + R i j ^ 3 ∧
    (R * (Matrix.symmElementary i j * R) ^ 3) i j =
      R i i ^ 2 * R j j ^ 2 + 6 * R i i * R j j * R i j ^ 2 + R i j ^ 4 := by
  have hji : R j i = R i j := by
    have := congrFun (congrFun hRT i) j
    simpa [Matrix.transpose_apply] using this
  have h1 : ∀ a b : Fin N,
      (R * (Matrix.symmElementary i j * R) ^ 1) a b = R a i * R j b + R a j * R i b := by
    intro a b
    rw [pow_one, ← Matrix.mul_assoc]
    exact mul_symmElementary_ne_mul_apply R R hij a b
  have h1_ii : (R * (Matrix.symmElementary i j * R) ^ 1) i i = 2 * R i i * R i j := by
    rw [h1, hji]; ring
  have h1_ij : (R * (Matrix.symmElementary i j * R) ^ 1) i j = R i i * R j j + R i j ^ 2 := by
    rw [h1]; ring
  have h2_step : ∀ a b : Fin N,
      (R * (Matrix.symmElementary i j * R) ^ 2) a b =
        (R * (Matrix.symmElementary i j * R) ^ 1) a i * R j b +
          (R * (Matrix.symmElementary i j * R) ^ 1) a j * R i b := by
    intro a b
    have heq : R * (Matrix.symmElementary i j * R) ^ 2 =
        (R * (Matrix.symmElementary i j * R) ^ 1) * Matrix.symmElementary i j * R := by
      rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [heq]
    exact mul_symmElementary_ne_mul_apply _ R hij a b
  have h2_ii : (R * (Matrix.symmElementary i j * R) ^ 2) i i =
      R i i ^ 2 * R j j + 3 * R i i * R i j ^ 2 := by
    rw [h2_step, h1_ii, h1_ij, hji]; ring
  have h2_ij : (R * (Matrix.symmElementary i j * R) ^ 2) i j =
      3 * R i i * R j j * R i j + R i j ^ 3 := by
    rw [h2_step, h1_ii, h1_ij]; ring
  have h3_ij : (R * (Matrix.symmElementary i j * R) ^ 3) i j =
      R i i ^ 2 * R j j ^ 2 + 6 * R i i * R j j * R i j ^ 2 + R i j ^ 4 := by
    have heq : R * (Matrix.symmElementary i j * R) ^ 3 =
        (R * (Matrix.symmElementary i j * R) ^ 2) * Matrix.symmElementary i j * R := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [heq, mul_symmElementary_ne_mul_apply _ R hij, h2_ii, h2_ij]; ring
  exact ⟨h1_ij, h2_ij, h3_ij⟩

/-- Sharp bounds on `iteratedDeriv m (fun s ↦ (R s i i).im) t` for `m = 0, 1, 2` along a diagonal
perturbation `symmElementary i i` when `R t` satisfies `IsGoodEdgeResolvent`. -/
theorem abs_iteratedDeriv_perturbedResolvent_diag_good {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin N) {t Ψ : ℝ} (hΨ_pos : 0 < Ψ)
    (hgood : IsGoodEdgeResolvent
      (Matrix.perturbedResolvent A (Matrix.symmElementary i i) z t) Ψ) :
    let f : ℝ → ℝ := fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i i) z s i i).im
    |iteratedDeriv 0 f t| ≤ 3 * Ψ ∧
    |iteratedDeriv 1 f t| ≤ 9 * Ψ ∧
    |iteratedDeriv 2 f t| ≤ 16 := by
  rcases (isGoodEdgeResolvent_def _ Ψ).mp hgood with ⟨hdiag, _, hall⟩
  set R := Matrix.perturbedResolvent A (Matrix.symmElementary i i) z t
  have hB := Matrix.isHermitian_symmElementary i i
  have hcf := Matrix.contDiff_perturbedResolvent_apply hA hB hz i i
  have him_eq : ∀ m : ℕ,
      iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i i) z s i i).im)
        t = (iteratedDeriv m (fun s ↦
          Matrix.perturbedResolvent A (Matrix.symmElementary i i) z s i i) t).im := fun m ↦ by
    have hc := Complex.imCLM.iteratedDeriv_comp_left (hcf.contDiffAt (x := t)) (i := m)
      (by exact_mod_cast le_top)
    simpa [Function.comp_def] using hc
  have hd0 : |(R i i).im| ≤ 3 * Ψ := by
    have h1 : (R i i).im = (R i i + 1).im := by simp
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans (hdiag i)
  have hd1 : |iteratedDeriv 1 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i i) z s i i).im) t| ≤ 9 * Ψ := by
    rw [him_eq 1, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 1 t i i,
      mul_pow_symmElementary_self_apply]
    have hval : (((-1 : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) * R i i ^ (1 + 1)).im =
        -((R i i + 1) * (R i i - 1)).im := by
      have heq : ((-1 : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) * R i i ^ (1 + 1) =
          -((R i i + 1) * (R i i - 1)) - 1 := by
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]; ring
      rw [heq, Complex.sub_im, Complex.neg_im, Complex.one_im, sub_zero]
    rw [hval, abs_neg]
    have hRsub : ‖R i i - 1‖ ≤ 3 := by
      have htri : ‖R i i - 1‖ ≤ ‖R i i‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith [hall i i]
    calc |((R i i + 1) * (R i i - 1)).im|
        ≤ ‖(R i i + 1) * (R i i - 1)‖ := Complex.abs_im_le_norm _
      _ = ‖R i i + 1‖ * ‖R i i - 1‖ := norm_mul _ _
      _ ≤ (3 * Ψ) * 3 := mul_le_mul (hdiag i) hRsub (norm_nonneg _) (by positivity)
      _ = 9 * Ψ := by ring
  have hd2 : |iteratedDeriv 2 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i i) z s i i).im) t| ≤ 16 := by
    rw [him_eq 2, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 2 t i i,
      mul_pow_symmElementary_self_apply]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    have hcoeff : ‖(-1 : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)‖ = 2 := by norm_num
    rw [hcoeff]
    have hpow : ‖R i i‖ ^ (2 + 1) ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hall i i) 3
    dsimp only [R] at hpow
    norm_num at hpow ⊢
    linarith
  exact ⟨by rw [iteratedDeriv_zero]; exact hd0, hd1, hd2⟩

/-- Sharp bounds and `m = 2` leading-term approximation for
`iteratedDeriv m (fun s ↦ (R s i j).im) t` (`m = 0, 1, 2, 3, 4`) along an off-diagonal
perturbation `symmElementary i j` (`i ≠ j`) when `Aᵀ = A` and `R t` satisfies
`IsGoodEdgeResolvent`. -/
theorem abs_iteratedDeriv_perturbedResolvent_offDiag_good {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hAT : Aᵀ = A)
    {z : ℂ} (hz : z.im ≠ 0) {i j : Fin N} (hij : i ≠ j) {t Ψ : ℝ}
    (hΨ_pos : 0 < Ψ) (hΨ_hi : Ψ ≤ 1 / 16)
    (hgood : IsGoodEdgeResolvent
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z t) Ψ) :
    let f : ℝ → ℝ := fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im
    |iteratedDeriv 0 f t| ≤ 2 * Ψ ∧
    |iteratedDeriv 1 f t| ≤ 8 * Ψ ∧
    |iteratedDeriv 2 f t -
        6 * (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z t i j).im| ≤
      100 * Ψ ^ 2 ∧
    |iteratedDeriv 2 f t| ≤ 20 * Ψ ∧
    |iteratedDeriv 3 f t| ≤ 300 * Ψ ∧
    |iteratedDeriv 4 f t| ≤ 12288 := by
  rcases (isGoodEdgeResolvent_def _ Ψ).mp hgood with ⟨hdiag, hoff, hall⟩
  set R := Matrix.perturbedResolvent A (Matrix.symmElementary i j) z t
  have hB := Matrix.isHermitian_symmElementary i j
  have hAtT : (A + t • Matrix.symmElementary i j)ᵀ = A + t • Matrix.symmElementary i j := by
    rw [Matrix.transpose_add, hAT, Matrix.transpose_smul, transpose_symmElementary]
  have hRT : Rᵀ = R := by
    dsimp only [R]
    rw [Matrix.perturbedResolvent_def]
    exact transpose_inv_sub_smul_one_eq hAtT z
  have hcf := Matrix.contDiff_perturbedResolvent_apply hA hB hz i j
  have him_eq : ∀ m : ℕ,
      iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im)
        t = (iteratedDeriv m (fun s ↦
          Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j) t).im := fun m ↦ by
    have hc := Complex.imCLM.iteratedDeriv_comp_left (hcf.contDiffAt (x := t)) (i := m)
      (by exact_mod_cast le_top)
    simpa [Function.comp_def] using hc
  obtain ⟨hM1, hM2, hM3⟩ := mul_pow_symmElementary_ne_apply_123 hRT hij
  have hRij : ‖R i j‖ ≤ 2 * Ψ := hoff i j hij
  have hRiiRjj : ‖R i i * R j j - 1‖ ≤ 7 * Ψ := by
    have heq : R i i * R j j - 1 =
        (R i i + 1) * (R j j + 1) - (R i i + 1) - (R j j + 1) := by ring
    rw [heq]
    have htri1 : ‖(R i i + 1) * (R j j + 1) - (R i i + 1) - (R j j + 1)‖ ≤
        ‖(R i i + 1) * (R j j + 1) - (R i i + 1)‖ + ‖R j j + 1‖ := norm_sub_le _ _
    have htri2 : ‖(R i i + 1) * (R j j + 1) - (R i i + 1)‖ ≤
        ‖(R i i + 1) * (R j j + 1)‖ + ‖R i i + 1‖ := norm_sub_le _ _
    have hmul : ‖(R i i + 1) * (R j j + 1)‖ ≤ 9 * Ψ ^ 2 := by
      rw [norm_mul]
      calc ‖R i i + 1‖ * ‖R j j + 1‖ ≤ (3 * Ψ) * (3 * Ψ) :=
            mul_le_mul (hdiag i) (hdiag j) (norm_nonneg _) (by positivity)
        _ = 9 * Ψ ^ 2 := by ring
    have h9Ψ : 9 * Ψ ^ 2 ≤ Ψ := by nlinarith
    linarith [hdiag i, hdiag j]
  have hd0 : |(R i j).im| ≤ 2 * Ψ := (Complex.abs_im_le_norm _).trans hRij
  have hd1 : |iteratedDeriv 1 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t| ≤ 8 * Ψ := by
    rw [him_eq 1, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 1 t i j, hM1]
    have hval : (((-1 : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) * (R i i * R j j + R i j ^ 2)).im =
        -((R i i * R j j - 1) + R i j ^ 2).im := by
      have heq : ((-1 : ℂ) ^ 1 * ((1 : ℕ).factorial : ℂ)) * (R i i * R j j + R i j ^ 2) =
          -((R i i * R j j - 1) + R i j ^ 2) - 1 := by
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]; ring
      rw [heq, Complex.sub_im, Complex.neg_im, Complex.one_im, sub_zero]
    rw [hval, abs_neg]
    have hsq : ‖R i j ^ 2‖ ≤ 4 * Ψ ^ 2 := by
      rw [norm_pow]
      calc ‖R i j‖ ^ 2 ≤ (2 * Ψ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRij 2
        _ = 4 * Ψ ^ 2 := by ring
    have h4Ψ : 4 * Ψ ^ 2 ≤ Ψ := by nlinarith
    calc |((R i i * R j j - 1) + R i j ^ 2).im|
        ≤ ‖(R i i * R j j - 1) + R i j ^ 2‖ := Complex.abs_im_le_norm _
      _ ≤ ‖R i i * R j j - 1‖ + ‖R i j ^ 2‖ := norm_add_le _ _
      _ ≤ 8 * Ψ := by linarith
  have hd2_diff : |iteratedDeriv 2 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t -
      6 * (R i j).im| ≤ 100 * Ψ ^ 2 := by
    rw [him_eq 2, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 2 t i j, hM2]
    have hval : (((-1 : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)) *
        (3 * R i i * R j j * R i j + R i j ^ 3)).im - 6 * (R i j).im =
        (6 * (R i i * R j j - 1) * R i j + 2 * R i j ^ 3).im := by
      have heq : ((-1 : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)) *
          (3 * R i i * R j j * R i j + R i j ^ 3) - (6 : ℂ) * R i j =
          6 * (R i i * R j j - 1) * R i j + 2 * R i j ^ 3 := by
        norm_num; ring
      rw [← heq, Complex.sub_im, show (6 : ℂ) * R i j = (6 : ℝ) • R i j by simp [Complex.real_smul],
        Complex.smul_im, smul_eq_mul]
    rw [hval]
    have ht1 : ‖6 * (R i i * R j j - 1) * R i j‖ ≤ 84 * Ψ ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
      calc 6 * ‖R i i * R j j - 1‖ * ‖R i j‖
          ≤ 6 * (7 * Ψ) * (2 * Ψ) := by gcongr
        _ = 84 * Ψ ^ 2 := by ring
    have ht2 : ‖2 * R i j ^ 3‖ ≤ 16 * Ψ ^ 3 := by
      rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * ‖R i j‖ ^ 3 ≤ 2 * (2 * Ψ) ^ 3 := by gcongr
        _ = 16 * Ψ ^ 3 := by ring
    have h16 : 16 * Ψ ^ 3 ≤ 16 * Ψ ^ 2 := by nlinarith
    calc |(6 * (R i i * R j j - 1) * R i j + 2 * R i j ^ 3).im|
        ≤ ‖6 * (R i i * R j j - 1) * R i j + 2 * R i j ^ 3‖ := Complex.abs_im_le_norm _
      _ ≤ ‖6 * (R i i * R j j - 1) * R i j‖ + ‖2 * R i j ^ 3‖ := norm_add_le _ _
      _ ≤ 100 * Ψ ^ 2 := by linarith
  have hd2 : |iteratedDeriv 2 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t| ≤ 20 * Ψ := by
    have htri : |iteratedDeriv 2 (fun s ↦
        (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t| ≤
        |iteratedDeriv 2 (fun s ↦
          (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t -
          6 * (R i j).im| + |6 * (R i j).im| := by
      simpa only [sub_add_cancel] using abs_add_le
        (iteratedDeriv 2 (fun s ↦
          (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t - 6 * (R i j).im)
        (6 * (R i j).im)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
    nlinarith
  have hd3 : |iteratedDeriv 3 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t| ≤ 300 * Ψ := by
    rw [him_eq 3, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 3 t i j, hM3]
    have hval : (((-1 : ℂ) ^ 3 * ((3 : ℕ).factorial : ℂ)) *
        (R i i ^ 2 * R j j ^ 2 + 6 * R i i * R j j * R i j ^ 2 + R i j ^ 4)).im =
        -6 * ((R i i * R j j - 1) * (R i i * R j j + 1) +
          6 * R i i * R j j * R i j ^ 2 + R i j ^ 4).im := by
      set W : ℂ := (R i i * R j j - 1) * (R i i * R j j + 1) +
        6 * R i i * R j j * R i j ^ 2 + R i j ^ 4
      have heq : ((-1 : ℂ) ^ 3 * ((3 : ℕ).factorial : ℂ)) *
          (R i i ^ 2 * R j j ^ 2 + 6 * R i i * R j j * R i j ^ 2 + R i j ^ 4) =
          -(6 : ℂ) * W - 6 := by
        dsimp only [W]; norm_num; ring
      rw [heq, Complex.sub_im, show -(6 : ℂ) * W = (-6 : ℝ) • W by simp [Complex.real_smul],
        Complex.smul_im, smul_eq_mul, show ((6 : ℂ)).im = 0 by simp, sub_zero]
    rw [hval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hRprod : ‖R i i * R j j‖ ≤ 4 := by
      rw [norm_mul]
      calc ‖R i i‖ * ‖R j j‖ ≤ 2 * 2 :=
            mul_le_mul (hall i i) (hall j j) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hRadd1 : ‖R i i * R j j + 1‖ ≤ 5 := by
      calc ‖R i i * R j j + 1‖ ≤ ‖R i i * R j j‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 := by simp only [norm_one]; linarith
    have ht1 : ‖(R i i * R j j - 1) * (R i i * R j j + 1)‖ ≤ 35 * Ψ := by
      rw [norm_mul]
      calc ‖R i i * R j j - 1‖ * ‖R i i * R j j + 1‖ ≤ (7 * Ψ) * 5 :=
            mul_le_mul hRiiRjj hRadd1 (norm_nonneg _) (by positivity)
        _ = 35 * Ψ := by ring
    have ht2 : ‖6 * R i i * R j j * R i j ^ 2‖ ≤ 96 * Ψ ^ 2 := by
      have heq : 6 * R i i * R j j * R i j ^ 2 = (6 : ℂ) * (R i i * R j j) * R i j ^ 2 := by ring
      rw [heq, norm_mul, norm_mul, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
      calc 6 * ‖R i i * R j j‖ * ‖R i j‖ ^ 2 ≤ 6 * 4 * (2 * Ψ) ^ 2 := by gcongr
        _ = 96 * Ψ ^ 2 := by ring
    have ht3 : ‖R i j ^ 4‖ ≤ 16 * Ψ ^ 4 := by
      rw [norm_pow]
      calc ‖R i j‖ ^ 4 ≤ (2 * Ψ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hRij 4
        _ = 16 * Ψ ^ 4 := by ring
    have hsum : ‖(R i i * R j j - 1) * (R i i * R j j + 1) +
        6 * R i i * R j j * R i j ^ 2 + R i j ^ 4‖ ≤ 50 * Ψ := by
      have htri1 : ‖(R i i * R j j - 1) * (R i i * R j j + 1) +
          6 * R i i * R j j * R i j ^ 2 + R i j ^ 4‖ ≤
          ‖(R i i * R j j - 1) * (R i i * R j j + 1) +
            6 * R i i * R j j * R i j ^ 2‖ + ‖R i j ^ 4‖ := norm_add_le _ _
      have htri2 : ‖(R i i * R j j - 1) * (R i i * R j j + 1) +
          6 * R i i * R j j * R i j ^ 2‖ ≤
          ‖(R i i * R j j - 1) * (R i i * R j j + 1)‖ + ‖6 * R i i * R j j * R i j ^ 2‖ :=
        norm_add_le _ _
      have hΨ2 : Ψ ^ 2 ≤ Ψ / 16 := by nlinarith
      have hΨ4 : Ψ ^ 4 ≤ Ψ / 16 := by
        have h1 : Ψ ^ 2 ≤ 1 / 256 := by nlinarith
        nlinarith [sq_nonneg Ψ]
      linarith
    have habs := (Complex.abs_im_le_norm _).trans hsum
    linarith
  have hd4 : |iteratedDeriv 4 (fun s ↦
      (Matrix.perturbedResolvent A (Matrix.symmElementary i j) z s i j).im) t| ≤ 12288 := by
    rw [him_eq 4, Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 4 t i j]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, show ‖(-1 : ℂ) ^ 4 * ((4 : ℕ).factorial : ℂ)‖ = 24 by norm_num]
    have hpow := norm_mul_pow_symmElementary_apply_le (by norm_num : (0 : ℝ) ≤ 2) hall i j 4 i j
    norm_num at hpow ⊢
    linarith
  exact ⟨by rw [iteratedDeriv_zero]; exact hd0, hd1, hd2_diff, hd2, hd3, hd4⟩

/-- First and second derivative of `s ↦ R s k j` along `symmElementary i k` for distinct
`i, k, j` (`i ≠ k`, `k ≠ j`, `i ≠ j`): exact first derivative
`-(R k i * R k j + R k k * R i j)` and `O(Ψ)` second derivative on `IsGoodEdgeResolvent`. -/
theorem iteratedDeriv_perturbedResolvent_skew_step {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {i k j : Fin N} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    {t Ψ : ℝ} (hΨ_pos : 0 < Ψ) (hΨ_hi : Ψ ≤ 1 / 16)
    (hgood : IsGoodEdgeResolvent
      (Matrix.perturbedResolvent A (Matrix.symmElementary i k) z t) Ψ) :
    let R := Matrix.perturbedResolvent A (Matrix.symmElementary i k) z t
    iteratedDeriv 1 (fun s ↦ Matrix.perturbedResolvent A (Matrix.symmElementary i k) z s k j) t =
      -(R k i * R k j + R k k * R i j) ∧
    ‖iteratedDeriv 2 (fun s ↦ Matrix.perturbedResolvent A (Matrix.symmElementary i k) z s k j) t‖ ≤
      40 * Ψ := by
  rcases (isGoodEdgeResolvent_def _ Ψ).mp hgood with ⟨_, hoff, hall⟩
  set R := Matrix.perturbedResolvent A (Matrix.symmElementary i k) z t
  have hB := Matrix.isHermitian_symmElementary i k
  have h1_all : ∀ a b : Fin N,
      (R * (Matrix.symmElementary i k * R) ^ 1) a b = R a i * R k b + R a k * R i b := by
    intro a b
    rw [pow_one, ← Matrix.mul_assoc]
    exact mul_symmElementary_ne_mul_apply R R hik a b
  have hd1 : iteratedDeriv 1
      (fun s ↦ Matrix.perturbedResolvent A (Matrix.symmElementary i k) z s k j) t =
      -(R k i * R k j + R k k * R i j) := by
    rw [Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 1 t k j, h1_all k j]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul]
  have hd2 : ‖iteratedDeriv 2
      (fun s ↦ Matrix.perturbedResolvent A (Matrix.symmElementary i k) z s k j) t‖ ≤ 40 * Ψ := by
    rw [Matrix.iteratedDeriv_perturbedResolvent_apply hA hB hz 2 t k j]
    have heq : R * (Matrix.symmElementary i k * R) ^ 2 =
        (R * (Matrix.symmElementary i k * R) ^ 1) * Matrix.symmElementary i k * R := by
      rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [heq, mul_symmElementary_ne_mul_apply _ R hik k j, h1_all k i, h1_all k k]
    rw [norm_mul, show ‖(-1 : ℂ) ^ 2 * ((2 : ℕ).factorial : ℂ)‖ = 2 by norm_num]
    have hki : ‖R k i‖ ≤ 2 * Ψ := hoff k i hik.symm
    have hik_n : ‖R i k‖ ≤ 2 * Ψ := hoff i k hik
    have hkj_n : ‖R k j‖ ≤ 2 * Ψ := hoff k j hkj
    have hij_n : ‖R i j‖ ≤ 2 * Ψ := hoff i j hij
    have hm1 : ‖R k i * R k i + R k k * R i i‖ ≤ 8 := by
      calc ‖R k i * R k i + R k k * R i i‖
          ≤ ‖R k i * R k i‖ + ‖R k k * R i i‖ := norm_add_le _ _
        _ = ‖R k i‖ * ‖R k i‖ + ‖R k k‖ * ‖R i i‖ := by rw [norm_mul, norm_mul]
        _ ≤ 2 * 2 + 2 * 2 := by gcongr <;> exact hall _ _
        _ = 8 := by norm_num
    have hm2 : ‖R k i * R k k + R k k * R i k‖ ≤ 8 * Ψ := by
      calc ‖R k i * R k k + R k k * R i k‖
          ≤ ‖R k i * R k k‖ + ‖R k k * R i k‖ := norm_add_le _ _
        _ = ‖R k i‖ * ‖R k k‖ + ‖R k k‖ * ‖R i k‖ := by rw [norm_mul, norm_mul]
        _ ≤ (2 * Ψ) * 2 + 2 * (2 * Ψ) :=
            add_le_add (mul_le_mul hki (hall k k) (norm_nonneg _) (by positivity))
              (mul_le_mul (hall k k) hik_n (norm_nonneg _) (by norm_num))
        _ = 8 * Ψ := by ring
    have htot : ‖(R k i * R k i + R k k * R i i) * R k j +
        (R k i * R k k + R k k * R i k) * R i j‖ ≤ 20 * Ψ := by
      calc ‖(R k i * R k i + R k k * R i i) * R k j +
            (R k i * R k k + R k k * R i k) * R i j‖
          ≤ ‖(R k i * R k i + R k k * R i i) * R k j‖ +
            ‖(R k i * R k k + R k k * R i k) * R i j‖ := norm_add_le _ _
        _ = ‖R k i * R k i + R k k * R i i‖ * ‖R k j‖ +
            ‖R k i * R k k + R k k * R i k‖ * ‖R i j‖ := by rw [norm_mul, norm_mul]
        _ ≤ 8 * (2 * Ψ) + (8 * Ψ) * (2 * Ψ) :=
            add_le_add (mul_le_mul hm1 hkj_n (norm_nonneg _) (by norm_num))
              (mul_le_mul hm2 hij_n (norm_nonneg _) (by positivity))
        _ ≤ 20 * Ψ := by nlinarith
    linarith
  exact ⟨hd1, hd2⟩

end ResolventEntryDerivatives

end ProbabilityTheory
