module

public import PaperLib.Probability.RandomMatrixUniversality.GueHeatSemigroup

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Radial Laplacian and Vandermonde Heat Equation for `diag(a) + √t GUE(N)`

This module establishes the radial-coordinate PDE governing unitarily invariant heat semigroup
solutions evaluated on diagonal matrices:

* `heatD2_offdiag_eq`: second off-diagonal derivative of `heatSemigroup (φ ∘ eigMap N) t` on
  diagonal matrices via `2 × 2` characteristic-polynomial diagonalization;
* `sum_vandD2_eq_zero`: harmonicity of the Vandermonde determinant `Δ(x)`;
* `heat_eq_w`: exact `N`-dimensional heat equation
  `∂_t (Δ(a) v(t, diag(a))) = (1 / (2 N)) Δ_a (Δ(a) v(t, diag(a)))`;
* polynomial growth bounds `one_add_sum_le_prod` and `abs_vandermonde_bounds`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Radial Laplacian on diagonal matrices via `2 × 2` perturbations -/

section RadialLaplacian

/-- Ordered eigenvalue vector of the `N × N` Hermitian GUE matrix `gaussianEnsemble 2 N x`. -/
def eigMap (N : ℕ) (x : Fin N × Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ (isHermitian_gaussianEnsemble 2 N x).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)

/-- Pointwise evaluation formula for `eigMap`. -/
theorem eigMap_apply (N : ℕ) (x : Fin N × Fin N → ℝ) (j : Fin N) :
    eigMap N x j =
      (isHermitian_gaussianEnsemble 2 N x).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) := by
  rfl

/-- Continuity of `eigMap N`. -/
theorem continuous_eigMap (N : ℕ) : Continuous (eigMap N) := by
  have hG : Continuous (fun x : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N x) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h2 : (2 : ℕ) ≠ 1 := by decide
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt]; fun_prop
    · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]; fun_prop
    · simp_rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt]; fun_prop
  exact continuous_pi fun j ↦ (continuous_apply _).comp
    (Matrix.continuous_eigenvalues₀.comp (hG.subtype_mk (isHermitian_gaussianEnsemble 2 N)))

/-- GUE coordinate representation of the real diagonal matrix `Matrix.diagonal (a · : ℂ)`. -/
def diagCoord (N : ℕ) (a : Fin N → ℝ) : Fin N × Fin N → ℝ :=
  fun p ↦ if p.1 = p.2 then Real.sqrt N * a p.1 else 0

/-- Pointwise evaluation formula for `diagCoord`. -/
theorem diagCoord_apply (N : ℕ) (a : Fin N → ℝ) (p : Fin N × Fin N) :
    diagCoord N a p = if p.1 = p.2 then Real.sqrt N * a p.1 else 0 := by rfl

/-- Zero diagonal vector maps to the zero coordinate vector. -/
@[simp] theorem diagCoord_zero (N : ℕ) : diagCoord N 0 = 0 := by
  ext ⟨i, j⟩; simp [diagCoord]

/-- Continuity of `diagCoord N`. -/
theorem continuous_diagCoord (N : ℕ) : Continuous (diagCoord N) := by
  refine continuous_pi fun p ↦ ?_; unfold diagCoord; split_ifs <;> fun_prop

/-- `gaussianEnsemble 2 N (diagCoord N a)` recovers `Matrix.diagonal (a · : ℂ)`. -/
theorem gaussianEnsemble_diagCoord {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) :
    gaussianEnsemble 2 N (diagCoord N a) = Matrix.diagonal fun j : Fin N ↦ (a j : ℂ) := by
  have h : gueCoordOfMatrix N (Matrix.diagonal fun j : Fin N ↦ (a j : ℂ)) = diagCoord N a := by
    ext ⟨i, j⟩; rw [gueCoordOfMatrix_apply]; simp only [diagCoord, Matrix.diagonal_apply]
    split_ifs with h1 <;> simp [h1]
  rw [← h, gaussianEnsemble_gueCoordOfMatrix hN (isHermitian_diag_ofReal a)]

/-- Eigenvalues of `diagCoord N b` form a permutation of `b`. -/
theorem eigMap_diagCoord_eq_perm {N : ℕ} (hN : 0 < N) (b : Fin N → ℝ) :
    ∃ σ : Equiv.Perm (Fin N), eigMap N (diagCoord N b) = b ∘ σ := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues₀_diagonal b
  refine ⟨σ, ?_⟩; ext j; rw [eigMap, ← hσ]
  exact congr_fun (eigenvalues₀_eq_of_charpoly_eq (isHermitian_gaussianEnsemble 2 N _)
    (isHermitian_diag_ofReal b) (by rw [gaussianEnsemble_diagCoord hN])) _

private lemma heatSemigroup_eigMap_eq_of_charpoly_eq {N : ℕ} (hN : 0 < N)
    (φ : (Fin N → ℝ) → ℝ) (t : ℝ) {x y : Fin N × Fin N → ℝ}
    (hchar : (gaussianEnsemble 2 N x).charpoly = (gaussianEnsemble 2 N y).charpoly) :
    heatSemigroup (fun z ↦ φ (eigMap N z)) t x = heatSemigroup (fun z ↦ φ (eigMap N z)) t y := by
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_charpoly_eq (isHermitian_gaussianEnsemble 2 N x)
    (isHermitian_gaussianEnsemble 2 N y) hchar
  let T := (gueConjLinearEquiv hN U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let M_U : Matrix (Fin N) (Fin N) ℂ := U
  have hT_G (z) : gaussianEnsemble 2 N (T z) = M_U * gaussianEnsemble 2 N z * M_Uᴴ :=
    gaussianEnsemble_gueConjLinearEquiv hN U z
  have heig (g) : eigMap N (y + Real.sqrt t • T g) = eigMap N (x + Real.sqrt t • g) := by
    have hch : (gaussianEnsemble 2 N (y + Real.sqrt t • T g)).charpoly =
        (gaussianEnsemble 2 N (x + Real.sqrt t • g)).charpoly := by
      rw [gaussianEnsemble_two_add, gaussianEnsemble_two_smul, hT_G, ← hU,
        gaussianEnsemble_two_add, gaussianEnsemble_two_smul,
        show M_U * gaussianEnsemble 2 N x * M_Uᴴ +
            Real.sqrt t • (M_U * gaussianEnsemble 2 N g * M_Uᴴ) =
          M_U * (gaussianEnsemble 2 N x + Real.sqrt t • gaussianEnsemble 2 N g) * M_Uᴴ by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul],
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        show M_Uᴴ * M_U = 1 from by simpa [M_U, Matrix.star_eq_conjTranspose] using U.property.1,
        Matrix.one_mul]
    ext j; exact congr_fun (eigenvalues₀_eq_of_charpoly_eq (isHermitian_gaussianEnsemble 2 N _)
      (isHermitian_gaussianEnsemble 2 N _) hch) _
  rw [heatSemigroup_apply, heatSemigroup_apply, stdGaussPi_eq_pi, ← gaussianMatrixMeasure_def,
    ← (measurePreserving_gueConj hN U).integral_comp'
      (g := fun g ↦ φ (eigMap N (y + Real.sqrt t • g)))]
  exact integral_congr_ae (ae_of_all _ fun g ↦ congrArg φ (heig g).symm)

private def pairDelta (N : ℕ) (a : Fin N → ℝ) (i j : Fin N) (ε : ℝ) : ℝ :=
  ((a i - a j) / 2) * Real.sqrt (1 + 2 * ε ^ 2 / ((N : ℝ) * (a i - a j) ^ 2))

private def pairEig (N : ℕ) (a : Fin N → ℝ) (i j : Fin N) (ε : ℝ) : Fin N → ℝ :=
  Function.update (Function.update a i ((a i + a j) / 2 + pairDelta N a i j ε))
    j ((a i + a j) / 2 - pairDelta N a i j ε)

private lemma charpoly_update_offdiag {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {i j : Fin N} (hij : i < j) (p : Fin N × Fin N) (hp : p = (i, j) ∨ p = (j, i)) (ε : ℝ)
    (hne : a i ≠ a j) :
    (gaussianEnsemble 2 N (Function.update (diagCoord N a) p ε)).charpoly =
      (gaussianEnsemble 2 N (diagCoord N (pairEig N a i j ε))).charpoly := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  let M := gaussianEnsemble 2 N (Function.update (diagCoord N a) p ε)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsqN : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by positivity)
  have hM_diag (k : Fin N) : M k k = (a k : ℂ) := by
    have hp_ne : (k, k) ≠ p := by
      rcases hp with rfl | rfl <;> intro h <;> cases h
      · exact hij.ne rfl
      · exact hij.ne' rfl
    simp only [M, gaussianEnsemble_apply_self_of_ne_one _ h2 k, Function.update_of_ne hp_ne,
      diagCoord, ↓reduceIte]; push_cast; field_simp [hNne]
  have hM_off (r c : Fin N) (hrc : r ≠ c) (hnot : ¬((r = i ∧ c = j) ∨ (r = j ∧ c = i))) :
      M r c = 0 := by
    have hne1 : (r, c) ≠ p := fun h ↦ by rcases hp with rfl | rfl <;> exact hnot (by simp_all)
    have hne2 : (c, r) ≠ p := fun h ↦ by rcases hp with rfl | rfl <;> exact hnot (by simp_all)
    rcases lt_or_gt_of_ne hrc with hlt | hgt
    · simp [M, gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hlt, Function.update_of_ne hne1,
        Function.update_of_ne hne2, diagCoord, hrc, hrc.symm]
    · simp [M, gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hgt, Function.update_of_ne hne1,
        Function.update_of_ne hne2, diagCoord, hrc, hrc.symm]
  have hM_prod : M j i * M i j = ((ε ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) := by
    have hij_ne : (i, j) ≠ (j, i) := by simp [hij.ne]
    rcases hp with rfl | rfl
    · simp only [M, gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hij,
        gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hij, Function.update_self,
        Function.update_of_ne hij_ne.symm, diagCoord, hij.ne', ↓reduceIte]
      push_cast; field_simp [hNne, h2ne, hNc]; rw [hsqN, hsq2]; ring
    · simp only [M, gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hij,
        gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hij, Function.update_self,
        Function.update_of_ne hij_ne, diagCoord, hij.ne, ↓reduceIte]
      push_cast; field_simp [hNne, h2ne, hNc]; rw [hsqN, hsq2]
      linear_combination -((ε : ℂ) ^ 2 * 2 * (N : ℂ)) * Complex.I_sq
  rw [gaussianEnsemble_diagCoord hN, Matrix.charpoly_diagonal, Matrix.charpoly, Matrix.det_apply]
  have hsupp : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 → σ ≠ Equiv.swap i j →
      (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin N, M.charmatrix (σ k) k = 0 := fun σ h1 hsw ↦ by
    suffices ∃ k : Fin N, M.charmatrix (σ k) k = 0 by
      obtain ⟨k, hk⟩ := this
      rw [Finset.prod_eq_zero (f := fun k ↦ M.charmatrix (σ k) k) (Finset.mem_univ k) hk,
        smul_zero]
    by_contra hall; push Not at hall
    have hfix (k : Fin N) (hki : k ≠ i) (hkj : k ≠ j) : σ k = k := by
      by_contra hne_k
      exact hall k (by rw [Matrix.charmatrix_apply_ne _ _ _ hne_k, hM_off (σ k) k hne_k
        (by rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction), map_zero, neg_zero])
    have hi_mem : σ i = i ∨ σ i = j := by
      by_contra h; push Not at h
      exact hall i (by rw [Matrix.charmatrix_apply_ne _ _ _ h.1, hM_off (σ i) i h.1
        (by rintro (⟨_, h'⟩ | ⟨h', _⟩); · exact hij.ne h'
            · exact h.2 h'), map_zero, neg_zero])
    have hj_mem : σ j = j ∨ σ j = i := by
      by_contra h; push Not at h
      exact hall j (by rw [Matrix.charmatrix_apply_ne _ _ _ h.1, hM_off (σ j) j h.1
        (by rintro (⟨h', _⟩ | ⟨_, h'⟩); · exact h.2 h'
            · exact hij.ne h'.symm), map_zero, neg_zero])
    rcases hi_mem with hsi | hsi
    · rcases hj_mem with hsj | hsj
      · exact h1 (Equiv.ext fun k ↦ by
          by_cases hki : k = i; · exact hki ▸ hsi
          by_cases hkj : k = j; · exact hkj ▸ hsj
          exact hfix k hki hkj)
      · exact hij.ne (σ.injective (hsi.trans hsj.symm))
    · rcases hj_mem with hsj | hsj
      · exact hij.ne (σ.injective (hsi.trans hsj.symm))
      · exact hsw (Equiv.ext fun k ↦ by
          by_cases hki : k = i; · rw [hki, hsi, Equiv.swap_apply_left]
          by_cases hkj : k = j; · rw [hkj, hsj, Equiv.swap_apply_right]
          rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hfix k hki hkj])
  change (∑ σ : Equiv.Perm (Fin N),
    (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin N, M.charmatrix (σ k) k) = _
  rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin N)) (Equiv.swap i j)
    (fun h ↦ hij.ne (by simpa using Equiv.congr_fun h i))
    (fun σ _ h ↦ hsupp σ h.1 h.2) (fun h ↦ (h (Finset.mem_univ _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim),
    map_one, Equiv.Perm.sign_swap hij.ne, Units.val_one, Units.val_neg, Units.val_one,
    one_zsmul, neg_one_zsmul]
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hsplit (f : Fin N → ℂ[X]) : ∏ k : Fin N, f k = f i * f j * ∏ k ∈ S, f k := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩), mul_assoc]
  have hprod_S_sw : (∏ k ∈ S, M.charmatrix (Equiv.swap i j k) k) = ∏ k ∈ S, (X - C (a k : ℂ)) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk), Matrix.charmatrix_apply_eq, hM_diag]
  have hprod_S_rhs : (∏ k ∈ S, (X - C (pairEig N a i j ε k : ℂ))) =
      ∏ k ∈ S, (X - C (a k : ℂ)) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp [pairEig, Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
  rw [hsplit (fun k ↦ M.charmatrix ((1 : Equiv.Perm (Fin N)) k) k),
    hsplit (fun k ↦ M.charmatrix (Equiv.swap i j k) k),
    hsplit (fun k ↦ X - C (pairEig N a i j ε k : ℂ))]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hprod_S_sw, hprod_S_rhs, Matrix.charmatrix_apply_eq, hM_diag,
    Matrix.charmatrix_apply_ne _ _ _ hij.ne', Matrix.charmatrix_apply_ne _ _ _ hij.ne]
  rw [show ((X - C (a i : ℂ)) * (X - C (a j : ℂ)) * ∏ k ∈ S, (X - C (a k : ℂ))) +
      -(((-C (M j i)) * (-C (M i j))) * ∏ k ∈ S, (X - C (a k : ℂ))) =
    ((X - C (a i : ℂ)) * (X - C (a j : ℂ)) - C (M j i * M i j)) *
      ∏ k ∈ S, (X - C (a k : ℂ)) by rw [map_mul]; ring]
  congr 1
  have hdelta_sq : pairDelta N a i j ε ^ 2 = ((a i - a j) / 2) ^ 2 + ε ^ 2 / (2 * (N : ℝ)) := by
    have hdiff : a i - a j ≠ 0 := sub_ne_zero.mpr hne
    unfold pairDelta; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hNpos.ne', hdiff]
  rw [hM_prod, show pairEig N a i j ε i = (a i + a j) / 2 + pairDelta N a i j ε by
      simp [pairEig, Function.update_of_ne hij.ne],
    show pairEig N a i j ε j = (a i + a j) / 2 - pairDelta N a i j ε by simp [pairEig]]
  have hsum_c : (((a i + a j) / 2 + pairDelta N a i j ε : ℝ) : ℂ) +
      (((a i + a j) / 2 - pairDelta N a i j ε : ℝ) : ℂ) = (a i : ℂ) + (a j : ℂ) := by
    exact_mod_cast (by ring : ((a i + a j) / 2 + pairDelta N a i j ε) +
      ((a i + a j) / 2 - pairDelta N a i j ε) = a i + a j)
  have hmul_c : (((a i + a j) / 2 + pairDelta N a i j ε : ℝ) : ℂ) *
      (((a i + a j) / 2 - pairDelta N a i j ε : ℝ) : ℂ) =
      (a i : ℂ) * (a j : ℂ) - ((ε ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast (by nlinarith [hdelta_sq] : ((a i + a j) / 2 + pairDelta N a i j ε) *
      ((a i + a j) / 2 - pairDelta N a i j ε) = a i * a j - ε ^ 2 / (2 * (N : ℝ)))
  calc (X - C (a i : ℂ)) * (X - C (a j : ℂ)) - C ((ε ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ)
      = X ^ 2 - C ((a i : ℂ) + (a j : ℂ)) * X +
          C ((a i : ℂ) * (a j : ℂ) - ((ε ^ 2 / (2 * (N : ℝ)) : ℝ) : ℂ)) := by
        simp only [map_add, map_sub, map_mul]; ring
    _ = _ := by rw [← hsum_c, ← hmul_c]; simp only [map_add, map_mul]; ring

private lemma hasDerivAt_mul_zero {f g : ℝ → ℝ} {g' : ℝ}
    (hf : ContinuousAt f 0) (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun ε ↦ f ε * g ε) (f 0 * g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).mul
    (by simpa [hg0, smul_eq_mul] using hg)).congr fun t ↦ ?_
  simp [hg0, smul_eq_mul]; ring

/-- Off-diagonal second derivative of `heatSemigroup (φ ∘ eigMap N) t` at a diagonal matrix with
distinct entries `a i ≠ a j`. -/
theorem heatD2_offdiag_eq {N : ℕ} (hN : 0 < N) {φ : (Fin N → ℝ) → ℝ}
    (hφ_cont : Continuous φ) {M : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (a : Fin N → ℝ) {i j : Fin N} (hij : i < j) (hne : a i ≠ a j)
    (p : Fin N × Fin N) (hp : p = (i, j) ∨ p = (j, i)) :
    heatD2 (fun z ↦ φ (eigMap N z)) p t (diagCoord N a) =
      (1 / (Real.sqrt N * (a i - a j))) *
        (heatD1 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a) -
          heatD1 (fun z ↦ φ (eigMap N z)) (j, j) t (diagCoord N a)) := by
  let ψ : (Fin N × Fin N → ℝ) → ℝ := fun z ↦ φ (eigMap N z)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_eigMap N)
  have hψ_bdd : ∀ z, |ψ z| ≤ M := fun _ ↦ hφ_bdd _
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : a i - a j ≠ 0 := sub_ne_zero.mpr hne
  let c : ℝ := 2 / ((N : ℝ) * (a i - a j) ^ 2)
  have hc_nn : 0 ≤ c := by positivity
  let δ' : ℝ → ℝ := fun ε ↦ (ε / ((N : ℝ) * (a i - a j))) * (Real.sqrt (1 + c * ε ^ 2))⁻¹
  have hδ (ε : ℝ) : HasDerivAt (pairDelta N a i j) (δ' ε) ε := by
    have hpos : 0 < 1 + c * ε ^ 2 := by positivity
    have h1 : HasDerivAt (fun s ↦ 1 + c * s ^ 2) (2 * c * ε) ε := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id ε).pow 2).const_mul c).const_add 1
    refine (((Real.hasDerivAt_sqrt hpos.ne').comp ε h1).const_mul ((a i - a j) / 2)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def, pairDelta, c]; ring_nf)).congr_deriv ?_
    dsimp only [δ', c]; field_simp [hNpos.ne', hdiff, (Real.sqrt_pos.mpr hpos).ne']
  have hL (ε : ℝ) : HasDerivAt (fun s ↦ heatSemigroup ψ t (Function.update (diagCoord N a) p s))
      (heatD1 ψ p t (Function.update (diagCoord N a) p ε)) ε := by
    have h := hasDerivAt_heatSemigroup_comp hψ_cont hψ_bdd (τ := fun _ ↦ t)
      (ξ := fun s ↦ Function.update (diagCoord N a) p s) (τ' := fun _ ↦ 0)
      (ξ' := fun _ q ↦ if q = p then 1 else 0) (r₀ := ε) (s := univ) Filter.univ_mem
      (fun r _ ↦ hasDerivAt_const r t)
      (fun r _ q ↦ by
        by_cases hqp : q = p
        · subst hqp
          exact (hasDerivAt_id r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
            simp) |>.congr_deriv (by simp)
        · exact (hasDerivAt_const r (diagCoord N a q)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by simp [Function.update_of_ne hqp])
            |>.congr_deriv (by simp [hqp]))
      ht ⟨1, zero_le_one, fun _ _ ↦ ⟨by norm_num, fun q ↦ by split_ifs <;> norm_num⟩⟩
    simpa using h
  have hR (ε : ℝ) : HasDerivAt (fun s ↦ heatSemigroup ψ t (diagCoord N (pairEig N a i j s)))
      (Real.sqrt N * δ' ε * (heatD1 ψ (i, i) t (diagCoord N (pairEig N a i j ε)) -
        heatD1 ψ (j, j) t (diagCoord N (pairEig N a i j ε)))) ε := by
    let ξ' : ℝ → Fin N × Fin N → ℝ := fun r q ↦
      if q = (i, i) then Real.sqrt N * δ' r else if q = (j, j) then -(Real.sqrt N * δ' r) else 0
    have hδ'_le (r : ℝ) (hr : r ∈ Metric.ball ε 1) :
        |Real.sqrt N * δ' r| ≤ Real.sqrt N * (|ε| + 1) / ((N : ℝ) * |a i - a j|) := by
      have hr1 : |r| ≤ |ε| + 1 := by
        have : |r - ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr
        linarith [abs_sub_abs_le_abs_sub r ε]
      have hpos_r : 0 < 1 + c * r ^ 2 := by positivity
      have hinv : (Real.sqrt (1 + c * r ^ 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ <| calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + c * r ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hc_nn (sq_nonneg r)))
      dsimp only [δ']
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hNpos),
        abs_of_pos hNpos, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos_r))]
      calc Real.sqrt N * (|r| / ((N : ℝ) * |a i - a j|) * (Real.sqrt (1 + c * r ^ 2))⁻¹)
          ≤ Real.sqrt N * ((|ε| + 1) / ((N : ℝ) * |a i - a j|) * 1) := by gcongr
        _ = _ := by ring
    have h := hasDerivAt_heatSemigroup_comp hψ_cont hψ_bdd (τ := fun _ ↦ t)
      (ξ := fun s ↦ diagCoord N (pairEig N a i j s)) (τ' := fun _ ↦ 0) (ξ' := ξ')
      (r₀ := ε) (s := Metric.ball ε 1) (Metric.ball_mem_nhds ε zero_lt_one)
      (fun r _ ↦ hasDerivAt_const r t)
      (fun r _ ⟨r₁, r₂⟩ ↦ by
        simp only [diagCoord, ξ']
        by_cases h12 : r₁ = r₂
        · subst h12
          by_cases hri : r₁ = i
          · subst hri
            have heq : (fun u ↦ Real.sqrt N * pairEig N a r₁ j u r₁) =
                fun u ↦ Real.sqrt N * ((a r₁ + a j) / 2 + pairDelta N a r₁ j u) := by
              ext u; simp [pairEig, Function.update_of_ne hij.ne]
            simpa [heq] using ((hδ r).const_add _).const_mul (Real.sqrt N)
          · by_cases hrj : r₁ = j
            · subst hrj
              have hji : (r₁, r₁) ≠ (i, i) := by simp [hij.ne']
              have heq : (fun u ↦ Real.sqrt N * pairEig N a i r₁ u r₁) =
                  fun u ↦ Real.sqrt N * ((a i + a r₁) / 2 - pairDelta N a i r₁ u) := by
                ext u; simp [pairEig]
              simpa [hji, heq, mul_neg] using ((hδ r).const_sub _).const_mul (Real.sqrt N)
            · have heq : (fun u ↦ Real.sqrt N * pairEig N a i j u r₁) =
                  fun _ ↦ Real.sqrt N * a r₁ := by
                ext u; simp [pairEig, Function.update_of_ne hrj, Function.update_of_ne hri]
              simpa [hri, hrj, heq] using hasDerivAt_const r (Real.sqrt N * a r₁)
        · exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by simp [h12])
            |>.congr_deriv (by
              rw [ite_eq_right (show (r₁, r₂) ≠ (i, i) from fun h ↦ h12 (by cases h; rfl)),
                ite_eq_right (show (r₁, r₂) ≠ (j, j) from fun h ↦ h12 (by cases h; rfl))]))
      ht ⟨Real.sqrt N * (|ε| + 1) / ((N : ℝ) * |a i - a j|), by positivity, fun r hr ↦
        ⟨by simp only [abs_zero]; positivity, fun q ↦ by
          dsimp only [ξ']; split_ifs
          · exact hδ'_le r hr
          · rw [abs_neg]; exact hδ'_le r hr
          · simp only [abs_zero]; positivity⟩⟩
    refine h.congr_deriv ?_
    have hii : (i, i) ≠ (j, j) := by simp [hij.ne]
    simp only [zero_mul, zero_add, ξ']
    rw [Finset.sum_eq_add (i, i) (j, j) hii (fun q _ h ↦ by simp [h.1, h.2])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hii.symm]; ring
  have h1st (ε : ℝ) : heatD1 ψ p t (Function.update (diagCoord N a) p ε) =
      Real.sqrt N * δ' ε * (heatD1 ψ (i, i) t (diagCoord N (pairEig N a i j ε)) -
        heatD1 ψ (j, j) t (diagCoord N (pairEig N a i j ε))) :=
    ((hL ε).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      heatSemigroup_eigMap_eq_of_charpoly_eq hN φ t
        (charpoly_update_offdiag hN a hij p hp s hne).symm)).unique (hR ε)
  have hL2 : HasDerivAt (fun ε ↦ heatD1 ψ p t (Function.update (diagCoord N a) p ε))
      (heatD2 ψ p t (diagCoord N a)) 0 := by
    have h0 : diagCoord N a p = 0 := by
      rcases hp with rfl | rfl <;> simp [diagCoord, hij.ne, hij.ne']
    simpa [h0] using hasDerivAt_heatD1_update hψ_cont hψ_bdd p ht (diagCoord N a)
  have hpe0 : pairEig N a i j 0 = a := by
    ext k; simp only [pairEig, pairDelta, sq, mul_zero, zero_div, add_zero, Real.sqrt_one, mul_one]
    by_cases hkj : k = j
    · subst k; simp; ring
    · by_cases hki : k = i
      · subst k; simp [Function.update_of_ne hkj]; ring
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hpe_cont : Continuous (pairEig N a i j) := continuous_pi fun k ↦ by
    by_cases hkj : k = j
    · subst k; simp only [pairEig, Function.update_self]; unfold pairDelta; fun_prop
    · by_cases hki : k = i
      · subst k; simp only [pairEig, Function.update_of_ne hkj, Function.update_self]
        unfold pairDelta; fun_prop
      · simp only [pairEig, Function.update_of_ne hkj, Function.update_of_ne hki]; fun_prop
  have hcont_diff : ContinuousAt (fun ε ↦
      heatD1 ψ (i, i) t (diagCoord N (pairEig N a i j ε)) -
        heatD1 ψ (j, j) t (diagCoord N (pairEig N a i j ε))) 0 := by
    have hγ : Continuous (fun ε : ℝ ↦ (t, diagCoord N (pairEig N a i j ε))) :=
      continuous_const.prodMk ((continuous_diagCoord N).comp hpe_cont)
    exact (((continuousOn_heatD1 hψ_cont hψ_bdd (i, i)).comp_continuous hγ
        (fun _ ↦ ⟨ht, trivial⟩)).sub
      ((continuousOn_heatD1 hψ_cont hψ_bdd (j, j)).comp_continuous hγ
        (fun _ ↦ ⟨ht, trivial⟩))).continuousAt
  have hδ'2 : HasDerivAt (fun ε ↦ Real.sqrt N * δ' ε) (1 / (Real.sqrt N * (a i - a j))) 0 := by
    have hg : ContinuousAt (fun ε : ℝ ↦ Real.sqrt N / ((N : ℝ) * (a i - a j)) *
        (Real.sqrt (1 + c * ε ^ 2))⁻¹) 0 :=
      continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by norm_num))
    refine ((hasDerivAt_mul_zero hg (hasDerivAt_id 0) rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only [δ', id_eq]; ring)).congr_deriv ?_
    have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    simp only [sq, mul_zero, add_zero, Real.sqrt_one, inv_one, mul_one]
    field_simp [hNpos.ne', hdiff, (Real.sqrt_pos.mpr hNpos).ne']; rw [hsqN]
  have hR2 : HasDerivAt (fun ε ↦ Real.sqrt N * δ' ε *
      (heatD1 ψ (i, i) t (diagCoord N (pairEig N a i j ε)) -
        heatD1 ψ (j, j) t (diagCoord N (pairEig N a i j ε))))
      ((heatD1 ψ (i, i) t (diagCoord N a) - heatD1 ψ (j, j) t (diagCoord N a)) *
        (1 / (Real.sqrt N * (a i - a j)))) 0 := by
    simpa [hpe0] using (hasDerivAt_mul_zero hcont_diff hδ'2 (by simp [δ'])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [(hL2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ (h1st ε).symm)).unique hR2]
  ring

end RadialLaplacian

/-! ### Vandermonde derivatives, harmonicity, and the `N`-dimensional heat equation -/

section VandermondeHeat

private def vandRest {N : ℕ} (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  ((-1 : ℝ) ^ (Finset.univ.filter (· < i)).card) *
    ∏ p ∈ Finset.univ.erase i, ∏ q ∈ (Finset.univ.erase i).filter (p < ·), (x p - x q)

private lemma vandRest_update {N : ℕ} (i : Fin N) (x : Fin N → ℝ) (s : ℝ) :
    vandRest i (Function.update x i s) = vandRest i x := by
  unfold vandRest; congr 1
  refine Finset.prod_congr rfl fun p hp ↦ Finset.prod_congr rfl fun q hq ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hp),
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1)]

private lemma vandermondeProd_eq_vandRest_mul {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    vandermondeProd x = vandRest i x * ∏ k ∈ Finset.univ.erase i, (x i - x k) := by
  rw [vandermondeProd_eq_prod]; unfold vandRest
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 (p : Fin N) (_ : p ∈ Finset.univ.erase i) :
      ∏ q ∈ Finset.univ.filter (p < ·), (x p - x q) =
        (if p < i then x p - x i else 1) *
          ∏ q ∈ (Finset.univ.erase i).filter (p < ·), (x p - x q) := by
    by_cases hpi : p < i
    · rw [ite_eq_left hpi, ← Finset.mul_prod_erase (Finset.univ.filter (p < ·))
        (fun q ↦ x p - x q) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩)]
      congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext q; simp [and_comm]
    · rw [ite_eq_right hpi, one_mul]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      intro hqi; exact hpi (hqi ▸ h)
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  have h2 : (∏ p ∈ Finset.univ.erase i, if p < i then x p - x i else 1) =
      ((-1 : ℝ) ^ (Finset.univ.filter (· < i)).card) *
        ∏ p ∈ Finset.univ.filter (· < i), (x i - x p) := by
    rw [← Finset.prod_filter, show (Finset.univ.erase i).filter (· < i) =
        Finset.univ.filter (· < i) by
        ext p; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have h3 : (∏ j ∈ Finset.univ.filter (i < ·), (x i - x j)) *
      (∏ j ∈ Finset.univ.filter (· < i), (x i - x j)) =
      ∏ k ∈ Finset.univ.erase i, (x i - x k) := by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (h1.trans h2).false)]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    refine ⟨fun h ↦ ?_, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rcases h with h | h
    · exact h.ne'
    · exact h.ne
  rw [h2, ← h3]; ring

/-- First partial derivative `∂_{x_i} vandermondeProd x`. -/
def vandD1 {N : ℕ} (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  vandRest i x * ∑ k ∈ Finset.univ.erase i, ∏ l ∈ (Finset.univ.erase i).erase k, (x i - x l)

/-- Second partial derivative `∂²_{x_i} vandermondeProd x`. -/
def vandD2 {N : ℕ} (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  vandRest i x * ∑ k ∈ Finset.univ.erase i,
    ∑ l ∈ (Finset.univ.erase i).erase k, ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (x i - x m)

/-- Continuity of `vandermondeProd`. -/
theorem continuous_vandermondeProd (N : ℕ) : Continuous (vandermondeProd (N := N)) := by
  have heq : (vandermondeProd (N := N)) =
      fun x ↦ ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j) :=
    funext vandermondeProd_eq_prod
  rw [heq]; fun_prop

/-- Continuity of `vandD1 i`. -/
theorem continuous_vandD1 {N : ℕ} (i : Fin N) : Continuous (vandD1 i) := by
  unfold vandD1 vandRest; fun_prop

/-- Continuity of `vandD2 i`. -/
theorem continuous_vandD2 {N : ℕ} (i : Fin N) : Continuous (vandD2 i) := by
  unfold vandD2 vandRest; fun_prop

/-- Coordinate derivative `∂_{x_i} vandermondeProd x = vandD1 i x`. -/
theorem hasDerivAt_vandermondeProd_update {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    HasDerivAt (fun s ↦ vandermondeProd (Function.update x i s)) (vandD1 i x) (x i) := by
  have heq : (fun s ↦ vandermondeProd (Function.update x i s)) =
      fun s ↦ vandRest i x * ∏ k ∈ Finset.univ.erase i, (s - x k) := by
    ext s; rw [vandermondeProd_eq_vandRest_mul i, vandRest_update, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [heq]
  have hprod := HasDerivAt.finsetProd (u := Finset.univ.erase i) (f := fun k s ↦ s - x k)
    (x := x i) fun k _ ↦ (hasDerivAt_id (x i)).sub_const (x k)
  simpa [vandD1, Finset.prod_apply] using
    (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Finset.prod_apply])).const_mul (vandRest i x)

/-- Second coordinate derivative `∂_{x_i} (vandD1 i x) = vandD2 i x`. -/
theorem hasDerivAt_vandD1_update {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    HasDerivAt (fun s ↦ vandD1 i (Function.update x i s)) (vandD2 i x) (x i) := by
  have heq : (fun s ↦ vandD1 i (Function.update x i s)) =
      fun s ↦ vandRest i x * ∑ k ∈ Finset.univ.erase i,
        ∏ l ∈ (Finset.univ.erase i).erase k, (s - x l) := by
    ext s; unfold vandD1; rw [vandRest_update, Function.update_self]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l hl ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))]
  rw [heq]
  have hterm (k : Fin N) : HasDerivAt
      (fun s ↦ ∏ l ∈ (Finset.univ.erase i).erase k, (s - x l))
      (∑ l ∈ (Finset.univ.erase i).erase k,
        ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (x i - x m)) (x i) := by
    have h := HasDerivAt.finsetProd (u := (Finset.univ.erase i).erase k)
      (f := fun l s ↦ s - x l) (x := x i) fun l _ ↦ (hasDerivAt_id (x i)).sub_const (x l)
    simpa using h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp only [Finset.prod_apply])
  have hsum := HasDerivAt.sum (u := Finset.univ.erase i) (x := x i) fun k _ ↦ hterm k
  simpa [vandD2] using hsum.const_mul (vandRest i x)

private lemma vandD1_of_injective {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) (i : Fin N) :
    vandD1 i x = vandermondeProd x * ∑ k ∈ Finset.univ.erase i, (x i - x k)⁻¹ := by
  rw [vandD1, vandermondeProd_eq_vandRest_mul i, mul_assoc]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : x i - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hk (hx h.symm)
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun l ↦ x i - x l) hk]; field_simp [hne]

private lemma vandD2_of_injective {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x) (i : Fin N) :
    vandD2 i x = vandermondeProd x * ∑ k ∈ Finset.univ.erase i,
      ∑ l ∈ (Finset.univ.erase i).erase k, ((x i - x k) * (x i - x l))⁻¹ := by
  rw [vandD2, vandermondeProd_eq_vandRest_mul i, mul_assoc]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hki : x i - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hk (hx h.symm)
  have hli : x i - x l ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl) (hx h.symm)
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ x i - x m) hk,
    ← Finset.mul_prod_erase ((Finset.univ.erase i).erase k) (fun m ↦ x i - x m) hl]
  field_simp [hki, hli]

private lemma dense_injective (N : ℕ) : Dense {x : Fin N → ℝ | Function.Injective x} := by
  rw [Metric.dense_iff]; intro x ε hε
  let bad : Set ℝ := ⋃ p ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2),
    {(x p.2 - x p.1) / ((p.1 : ℝ) - (p.2 : ℝ))}
  have hbad_fin : bad.Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_singleton _
  obtain ⟨r, hr_ioo, hr_nbad⟩ :=
    (Set.Infinite.sdiff (Set.Ioo_infinite (by positivity : (0 : ℝ) < ε / ((N : ℝ) + 1)))
      hbad_fin).nonempty
  refine ⟨fun i ↦ x i + r * (i : ℝ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; simp only [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos hr_ioo.1, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ))]
    have hi : (i : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt i.isLt
    have h1 : r * (i : ℝ) ≤ (ε / ((N : ℝ) + 1)) * (i : ℝ) :=
      mul_le_mul_of_nonneg_right hr_ioo.2.le (Nat.cast_nonneg _)
    have h2 : (ε / ((N : ℝ) + 1)) * (i : ℝ) < (ε / ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hi (by positivity)
    have h3 : (ε / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  · intro i j hij; by_contra hne
    apply hr_nbad
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩) ?_
    simp only [Set.mem_singleton_iff]
    have hdiff : ((i : ℝ) - (j : ℝ)) ≠ 0 := fun h ↦
      hne (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
    rw [eq_div_iff hdiff]; linarith

private lemma sum_pairs_symm {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2), (f p.1 p.2 + f p.2 p.1)) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j := by
  let P : Finset (Fin N × Fin N) := Finset.univ.filter fun q ↦ q.1 < q.2
  rw [Finset.sum_add_distrib]
  have hswap : (∑ p ∈ P, f p.2 p.1) =
      ∑ p ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1), f p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [P] using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨a, b⟩ h ↦ ⟨(b, a), by simpa [P] using h, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (h1.trans h2).false)]
  have hunion : P ∪ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1) =
      Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2) := by
    ext ⟨a, b⟩; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  rw [hunion, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp [ne_comm]

/-- Harmonicity of the Vandermonde determinant: `∑ i, ∂²_{x_i} vandermondeProd x = 0`. -/
theorem sum_vandD2_eq_zero {N : ℕ} (x : Fin N → ℝ) : ∑ i : Fin N, vandD2 i x = 0 := by
  have hcont : Continuous (fun y : Fin N → ℝ ↦ ∑ i : Fin N, vandD2 i y) :=
    continuous_finsetSum _ fun i _ ↦ continuous_vandD2 i
  exact congr_fun (Continuous.ext_on (dense_injective N) hcont continuous_const fun y hy ↦ by
    simp_rw [vandD2_of_injective hy, ← Finset.mul_sum]
    suffices h0 : (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k, ((y i - y k) * (y i - y l))⁻¹) = 0 by
      rw [h0, mul_zero]
    let T : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    let f : Fin N × Fin N × Fin N → ℝ := fun t ↦ ((y t.1 - y t.2.1) * (y t.1 - y t.2.2))⁻¹
    have hT : (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k, ((y i - y k) * (y i - y l))⁻¹) = ∑ t ∈ T, f t := by
      symm; rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      have hki_sum : (∑ k : Fin N, ∑ l : Fin N,
          if i ≠ k ∧ i ≠ l ∧ k ≠ l then f (i, k, l) else 0) =
          ∑ k ∈ Finset.univ.erase i, ∑ l : Fin N,
            if i ≠ k ∧ i ≠ l ∧ k ≠ l then f (i, k, l) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
      rw [hki_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨hlk, hli⟩ ↦ ⟨hki.symm, hli.symm, hlk.symm⟩⟩
    rw [hT]
    let cyc : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
      ⟨fun t ↦ (t.2.1, t.2.2, t.1), fun t ↦ (t.2.2, t.1, t.2.1), fun ⟨_, _, _⟩ ↦ rfl,
        fun ⟨_, _, _⟩ ↦ rfl⟩
    have hcyc (g : Fin N × Fin N × Fin N → ℝ) : ∑ t ∈ T, g (cyc t) = ∑ t ∈ T, g t :=
      Finset.sum_bij (fun t _ ↦ cyc t)
        (fun t ht ↦ by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cyc] at ht ⊢
                       tauto)
        (fun _ _ _ _ h ↦ cyc.injective h)
        (fun t ht ↦ ⟨cyc.symm t, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cyc] at ht ⊢; tauto,
          cyc.apply_symm_apply t⟩) (fun _ _ ↦ rfl)
    have h3 : 3 * ∑ t ∈ T, f t = ∑ t ∈ T, (f t + f (cyc t) + f (cyc (cyc t))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcyc (fun t ↦ f (cyc t)), hcyc f]; ring
    have hzero : ∀ t ∈ T, f t + f (cyc t) + f (cyc (cyc t)) = 0 := fun ⟨i, k, l⟩ ht ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hik : y i - y k ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.1 (hy h)
      have hil : y i - y l ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.1 (hy h)
      have hkl : y k - y l ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.2 (hy h)
      have hki : y k - y i ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.1 (hy h.symm)
      have hli : y l - y i ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.1 (hy h.symm)
      have hlk : y l - y k ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.2 (hy h.symm)
      simp only [f, cyc, Equiv.coe_fn_mk]; field_simp [hik, hil, hkl, hki, hli, hlk]; ring
    linarith [Finset.sum_eq_zero hzero]) x

/-- Chain rule for `u ↦ vandermondeProd (ξ u)`. -/
theorem hasDerivAt_vandermondeProd_comp {N : ℕ} {ξ : ℝ → Fin N → ℝ} {d : Fin N → ℝ} {r : ℝ}
    (hξ : ∀ i : Fin N, HasDerivAt (fun u ↦ ξ u i) (d i) r) :
    HasDerivAt (fun u ↦ vandermondeProd (ξ u)) (∑ i : Fin N, d i * vandD1 i (ξ r)) r := by
  let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hvand (x : Fin N → ℝ) : vandermondeProd x = ∏ p ∈ P, (x p.1 - x p.2) := by
    symm; rw [Finset.prod_filter, Fintype.prod_prod_type, vandermondeProd_eq_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_filter _ _).symm
  have hprod : HasDerivAt (fun u ↦ vandermondeProd (ξ u))
      (∑ p ∈ P, (∏ q ∈ P.erase p, (ξ r q.1 - ξ r q.2)) • (d p.1 - d p.2)) r := by
    have h := HasDerivAt.finsetProd (u := P) (f := fun p u ↦ ξ u p.1 - ξ u p.2) (x := r)
      fun p _ ↦ (hξ p.1).sub (hξ p.2)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      dsimp only; rw [hvand, Finset.prod_apply])
  refine hprod.congr_deriv ?_; simp only [smul_eq_mul]
  have hc1 : Continuous (fun y : Fin N → ℝ ↦
      ∑ p ∈ P, (∏ q ∈ P.erase p, (y q.1 - y q.2)) * (d p.1 - d p.2)) := by fun_prop
  have hc2 : Continuous (fun y : Fin N → ℝ ↦ ∑ i : Fin N, d i * vandD1 i y) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_vandD1 i)
  exact congr_fun (Continuous.ext_on (dense_injective N) hc1 hc2 fun y hy ↦ by
    have hL : (∑ p ∈ P, (∏ q ∈ P.erase p, (y q.1 - y q.2)) * (d p.1 - d p.2)) =
        vandermondeProd y * ∑ p ∈ P, (d p.1 / (y p.1 - y p.2) + d p.2 / (y p.2 - y p.1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : y p.1 - y p.2 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hp).2.ne (hy h)
      have hne' : y p.2 - y p.1 ≠ 0 := fun h ↦ hne (by linarith)
      rw [hvand y, ← Finset.mul_prod_erase P (fun q ↦ y q.1 - y q.2) hp]
      field_simp [hne, hne']; ring
    have hR : (∑ i : Fin N, d i * vandD1 i y) =
        vandermondeProd y * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, d i / (y i - y j) := by
      simp_rw [vandD1_of_injective hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR, sum_pairs_symm (fun i j ↦ d i / (y i - y j))]) (ξ r)

/-- Vandermonde-weighted heat semigroup `w(t, a) = Δ(a) · E[φ(λ(diag(a) + √t G))]`. -/
def wFun {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (t : ℝ) (a : Fin N → ℝ) : ℝ :=
  vandermondeProd a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a)

/-- Expansion of `wFun`. -/
theorem wFun_eq {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (t : ℝ) (a : Fin N → ℝ) :
    wFun φ t a = vandermondeProd a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) := by
  rfl

/-- First spatial partial derivative `∂_{a_i} wFun φ t a`. -/
def wD1 {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (t : ℝ) (a : Fin N → ℝ) : ℝ :=
  vandD1 i a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) +
    vandermondeProd a * (Real.sqrt N *
      heatD1 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a))

/-- Expansion of `wD1`. -/
theorem wD1_eq {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (t : ℝ) (a : Fin N → ℝ) :
    wD1 φ i t a = vandD1 i a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) +
      vandermondeProd a * (Real.sqrt N *
        heatD1 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a)) := by rfl

/-- Second spatial partial derivative `∂²_{a_i} wFun φ t a`. -/
def wD2 {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (t : ℝ) (a : Fin N → ℝ) : ℝ :=
  vandD2 i a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) +
    2 * vandD1 i a * (Real.sqrt N *
      heatD1 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a)) +
    vandermondeProd a * ((N : ℝ) *
      heatD2 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a))

/-- Expansion of `wD2`. -/
theorem wD2_eq {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (i : Fin N) (t : ℝ) (a : Fin N → ℝ) :
    wD2 φ i t a = vandD2 i a * heatSemigroup (fun z ↦ φ (eigMap N z)) t (diagCoord N a) +
      2 * vandD1 i a * (Real.sqrt N *
        heatD1 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a)) +
      vandermondeProd a * ((N : ℝ) *
        heatD2 (fun z ↦ φ (eigMap N z)) (i, i) t (diagCoord N a)) := by rfl

/-- Time derivative `∂_t wFun φ t a`. -/
def wDt {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (t : ℝ) (a : Fin N → ℝ) : ℝ :=
  vandermondeProd a * heatDt (fun z ↦ φ (eigMap N z)) t (diagCoord N a)

/-- Expansion of `wDt`. -/
theorem wDt_eq {N : ℕ} (φ : (Fin N → ℝ) → ℝ) (t : ℝ) (a : Fin N → ℝ) :
    wDt φ t a = vandermondeProd a * heatDt (fun z ↦ φ (eigMap N z)) t (diagCoord N a) := by rfl

/-- Exact `N`-dimensional heat equation for `wFun φ t a`:
`∂_t w(t, a) = (1 / (2 N)) ∑ i, ∂²_{a_i} w(t, a)`. -/
theorem heat_eq_w {N : ℕ} (hN : 0 < N) {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ M) {t : ℝ} (ht : 0 < t) (a : Fin N → ℝ) :
    wDt φ t a = (1 / (2 * (N : ℝ))) * ∑ i : Fin N, wD2 φ i t a := by
  let ψ : (Fin N × Fin N → ℝ) → ℝ := fun z ↦ φ (eigMap N z)
  have hψ_cont : Continuous ψ := hφ_cont.comp (continuous_eigMap N)
  have hψ_bdd : ∀ z, |ψ z| ≤ M := fun _ ↦ hφ_bdd _
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsrN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hc_d2 (p) : Continuous (fun b : Fin N → ℝ ↦ heatD2 ψ p t (diagCoord N b)) :=
    (continuousOn_heatD2 hψ_cont hψ_bdd p).comp_continuous
      (continuous_const.prodMk (continuous_diagCoord N)) (fun _ ↦ ⟨ht, trivial⟩)
  have hc_d1 (p) : Continuous (fun b : Fin N → ℝ ↦ heatD1 ψ p t (diagCoord N b)) :=
    (continuousOn_heatD1 hψ_cont hψ_bdd p).comp_continuous
      (continuous_const.prodMk (continuous_diagCoord N)) (fun _ ↦ ⟨ht, trivial⟩)
  have hc_v : Continuous (fun b : Fin N → ℝ ↦ heatSemigroup ψ t (diagCoord N b)) :=
    (continuous_heatSemigroup hψ_cont hψ_bdd).comp
      (continuous_const.prodMk (continuous_diagCoord N))
  have hcL : Continuous (fun b : Fin N → ℝ ↦ wDt φ t b) := by
    have heq : (fun b : Fin N → ℝ ↦ wDt φ t b) = fun b ↦ vandermondeProd b *
        ((1 / 2 : ℝ) * ∑ p : Fin N × Fin N, heatD2 ψ p t (diagCoord N b)) :=
      funext fun b ↦ by rw [wDt, heatDt_apply]
    rw [heq]
    exact (continuous_vandermondeProd N).mul
      (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ hc_d2 p))
  have hcR : Continuous (fun b : Fin N → ℝ ↦ (1 / (2 * (N : ℝ))) * ∑ i : Fin N, wD2 φ i t b) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (((continuous_vandD2 i).mul hc_v).add ((continuous_const.mul (continuous_vandD1 i)).mul
        (continuous_const.mul (hc_d1 (i, i))))).add
        ((continuous_vandermondeProd N).mul (continuous_const.mul (hc_d2 (i, i)))))
  exact congr_fun (Continuous.ext_on (dense_injective N) hcL hcR fun b hb ↦ by
    let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hpart : (∑ p : Fin N × Fin N, heatD2 ψ p t (diagCoord N b)) =
        (∑ i : Fin N, heatD2 ψ (i, i) t (diagCoord N b)) +
          ∑ p ∈ P, (heatD2 ψ (p.1, p.2) t (diagCoord N b) +
            heatD2 ψ (p.2, p.1) t (diagCoord N b)) := by
      rw [Fintype.sum_prod_type]
      have h1 (i : Fin N) : (∑ j : Fin N, heatD2 ψ (i, j) t (diagCoord N b)) =
          heatD2 ψ (i, i) t (diagCoord N b) +
            ∑ j ∈ Finset.univ.erase i, heatD2 ψ (i, j) t (diagCoord N b) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib]
      congr 1; exact (sum_pairs_symm (fun i j ↦ heatD2 ψ (i, j) t (diagCoord N b))).symm
    have hoff : ∀ p ∈ P, heatD2 ψ (p.1, p.2) t (diagCoord N b) +
        heatD2 ψ (p.2, p.1) t (diagCoord N b) =
        (2 / (Real.sqrt N * (b p.1 - b p.2))) * heatD1 ψ (p.1, p.1) t (diagCoord N b) +
          (2 / (Real.sqrt N * (b p.2 - b p.1))) * heatD1 ψ (p.2, p.2) t (diagCoord N b) :=
      fun ⟨i, j⟩ hp ↦ by
        have hij : i < j := (Finset.mem_filter.mp hp).2
        have hne : b i ≠ b j := fun h ↦ hij.ne (hb h)
        have h1 := heatD2_offdiag_eq hN hφ_cont hφ_bdd ht b hij hne (i, j) (Or.inl rfl)
        have h2 := heatD2_offdiag_eq hN hφ_cont hφ_bdd ht b hij hne (j, i) (Or.inr rfl)
        change heatD2 ψ (i, j) t (diagCoord N b) + heatD2 ψ (j, i) t (diagCoord N b) = _
        rw [h1, h2]; field_simp [hsrN, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
    have hsum_split : (∑ p : Fin N × Fin N, heatD2 ψ p t (diagCoord N b)) =
        (∑ i : Fin N, heatD2 ψ (i, i) t (diagCoord N b)) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (2 / (Real.sqrt N * (b i - b j))) * heatD1 ψ (i, i) t (diagCoord N b) := by
      rw [hpart, Finset.sum_congr rfl hoff,
        sum_pairs_symm (fun i j ↦ (2 / (Real.sqrt N * (b i - b j))) *
          heatD1 ψ (i, i) t (diagCoord N b))]
    have hRHS : (∑ i : Fin N, wD2 φ i t b) =
        vandermondeProd b * (2 * Real.sqrt N * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (b i - b j)⁻¹ * heatD1 ψ (i, i) t (diagCoord N b) +
          (N : ℝ) * ∑ i : Fin N, heatD2 ψ (i, i) t (diagCoord N b)) := by
      simp only [wD2, Finset.sum_add_distrib]
      have h0 : (∑ i : Fin N, vandD2 i b * heatSemigroup ψ t (diagCoord N b)) = 0 := by
        rw [← Finset.sum_mul, sum_vandD2_eq_zero b, zero_mul]
      have h1 : (∑ i : Fin N, 2 * vandD1 i b * (Real.sqrt N * heatD1 ψ (i, i) t (diagCoord N b))) =
          vandermondeProd b * (2 * Real.sqrt N * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (b i - b j)⁻¹ * heatD1 ψ (i, i) t (diagCoord N b)) := by
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vandD1_of_injective hb, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ i : Fin N, vandermondeProd b * ((N : ℝ) * heatD2 ψ (i, i) t (diagCoord N b))) =
          vandermondeProd b * ((N : ℝ) * ∑ i : Fin N, heatD2 ψ (i, i) t (diagCoord N b)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [h0, zero_add, h1, h2, ← mul_add]
    rw [wDt, heatDt_apply, hsum_split, hRHS]
    have hmatch : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (2 / (Real.sqrt N * (b i - b j))) * heatD1 ψ (i, i) t (diagCoord N b)) =
        (2 * Real.sqrt N / (N : ℝ)) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (b i - b j)⁻¹ * heatD1 ψ (i, i) t (diagCoord N b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : b i - b j ≠ 0 := sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hb h.symm)
      field_simp [hsrN, hN0, hne]; rw [Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    rw [hmatch]; field_simp [hN0]; ring) a

/-- Elementary product upper bound `1 + c ‖x‖ ≤ ∏ j, (1 + c |x j|)`. -/
theorem one_add_sum_le_prod {N : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : Fin N → ℝ) :
    1 + c * ‖x‖ ≤ ∏ j : Fin N, (1 + c * |x j|) := by
  have hsum : 1 + c * ‖x‖ ≤ 1 + ∑ j : Fin N, c * |x j| := by
    rw [← Finset.mul_sum]; gcongr
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun j ↦
      Finset.single_le_sum (f := fun k ↦ |x k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  refine hsum.trans ?_
  have hind : ∀ s : Finset (Fin N), 1 + ∑ j ∈ s, c * |x j| ≤ ∏ j ∈ s, (1 + c * |x j|) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk]
      have hnn : 0 ≤ ∑ j ∈ s, c * |x j| := Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith [mul_nonneg hc (abs_nonneg (x k))]
  exact hind Finset.univ

/-- Polynomial growth bounds for `vandermondeProd`, `vandD1`, and `vandD2`. -/
theorem abs_vandermonde_bounds {N : ℕ} (x : Fin N → ℝ) :
    |vandermondeProd x| ≤ (1 + 2 * ‖x‖) ^ (N * N) ∧
      (∀ i : Fin N, |vandD1 i x| ≤ (N : ℝ) * (1 + 2 * ‖x‖) ^ (N * N)) ∧
      (∀ i : Fin N, |vandD2 i x| ≤ (N : ℝ) ^ 2 * (1 + 2 * ‖x‖) ^ (N * N)) := by
  have h1 : (1 : ℝ) ≤ 1 + 2 * ‖x‖ := by linarith [norm_nonneg x]
  have hpair (p q : Fin N) : |x p - x q| ≤ 1 + 2 * ‖x‖ := by
    have hp : |x p| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x p
    have hq : |x q| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x q
    exact (abs_sub _ _).trans (by linarith)
  have hsub (i : Fin N) (s : Finset (Fin N)) : |∏ l ∈ s, (x i - x l)| ≤ (1 + 2 * ‖x‖) ^ N := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ hpair i l).trans <|
      (Finset.prod_const _).le.trans (pow_le_pow_right₀ h1
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
  have hcard (s : Finset (Fin N)) : (s.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
  have hmul_pow : (1 + 2 * ‖x‖) ^ ((N - 1) * N) * (1 + 2 * ‖x‖) ^ N ≤ (1 + 2 * ‖x‖) ^ (N * N) := by
    rw [← pow_add]; refine pow_le_pow_right₀ h1 ?_
    cases N with | zero => simp | succ n => simp [Nat.succ_mul]
  have hrest (i : Fin N) : |vandRest i x| ≤ (1 + 2 * ‖x‖) ^ ((N - 1) * N) := by
    unfold vandRest; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ hsub p _).trans_eq (by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, ← pow_mul, Nat.mul_comm N (N - 1)])
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [vandermondeProd_eq_prod, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hsub i _).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul])
  · unfold vandD1; rw [abs_mul]
    have hsum1 : |∑ k ∈ Finset.univ.erase i, ∏ l ∈ (Finset.univ.erase i).erase k, (x i - x l)| ≤
        (N : ℝ) * (1 + 2 * ‖x‖) ^ N :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ hsub i _).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard (Finset.univ.erase i)) (by positivity))
    calc _ ≤ (1 + 2 * ‖x‖) ^ ((N - 1) * N) * ((N : ℝ) * (1 + 2 * ‖x‖) ^ N) :=
          mul_le_mul (hrest i) hsum1 (abs_nonneg _) (by positivity)
      _ = (N : ℝ) * ((1 + 2 * ‖x‖) ^ ((N - 1) * N) * (1 + 2 * ‖x‖) ^ N) := by ring
      _ ≤ _ := by gcongr
  · unfold vandD2; rw [abs_mul]
    have hsum2 : |∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
        ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (x i - x m)| ≤
        (N : ℝ) ^ 2 * (1 + 2 * ‖x‖) ^ N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ) * (1 + 2 * ‖x‖) ^ N) fun k _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ hsub i _).trans (by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard _) (by positivity))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hcard (Finset.univ.erase i)) (by positivity)).trans_eq
        (by ring)
    calc _ ≤ (1 + 2 * ‖x‖) ^ ((N - 1) * N) * ((N : ℝ) ^ 2 * (1 + 2 * ‖x‖) ^ N) :=
          mul_le_mul (hrest i) hsum2 (abs_nonneg _) (by positivity)
      _ = (N : ℝ) ^ 2 * ((1 + 2 * ‖x‖) ^ ((N - 1) * N) * (1 + 2 * ‖x‖) ^ N) := by ring
      _ ≤ _ := by gcongr

end VandermondeHeat

end ProbabilityTheory
