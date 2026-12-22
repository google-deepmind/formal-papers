module

public import PaperLib.Analysis.Fourier.Uncertainty.OpenBakerMap
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Open Quantum Baker Kernel Decay and Phase-Space Localization

Operator-norm contraction bounds, exact Fourier kernel formulas, super-polynomial kernel decay
via iterated discrete summation by parts, and phase-space localization onto $\Delta$-neighborhoods
of top-$k$ discrete Cantor sets for the quantized open baker's map under standard Lean axioms.
-/

public section
namespace Fourier
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Operator Norm Contraction Bounds -/
section Contraction

private lemma norm_unitaryDFT1D_le_one (N : ℕ) [NeZero N] : ‖Matrix.unitaryDFT1D N‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.ofLp_toEuclideanCLM] using (Matrix.sum_norm_sq_unitaryDFT1D_mulVec N x.ofLp).le

/-- The diagonal cutoff matrix `cutoffDiag L χ` has Euclidean operator norm at most `1`. -/
theorem norm_cutoffDiag_le_one (L : ℕ) {χ : ℝ → ℝ} (hχ : ∀ t, |χ t| ≤ 1) :
    ‖cutoffDiag L χ‖ ≤ 1 := by
  rw [cutoffDiag_def, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by simpa using hχ _

private lemma norm_block_inner_le_one (L : ℕ) {χ : ℝ → ℝ} (hχ : ∀ t, |χ t| ≤ 1) :
    ‖cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [show x = 0 by ext i; exact Fin.elim0 i]
  · have : NeZero L := ⟨hL.ne'⟩
    have h12 : ‖cutoffDiag L χ * Matrix.unitaryDFT1D L‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul (norm_cutoffDiag_le_one L hχ) (norm_unitaryDFT1D_le_one L) (norm_nonneg _)
        zero_le_one).trans_eq (mul_one 1)
    exact (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul h12 (norm_cutoffDiag_le_one L hχ)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- The block-diagonal matrix `openQuantumBlock M Ac χ L` has operator norm at most `1`. -/
theorem norm_openQuantumBlock_le_one (M : ℕ) (Ac : Finset (Fin M)) {χ : ℝ → ℝ}
    (hχ : ∀ t, |χ t| ≤ 1) (L : ℕ) : ‖openQuantumBlock M Ac χ L‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg x)
  let K := cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ
  let v : Fin M → EuclideanSpace ℂ (Fin L) :=
    fun a ↦ WithLp.toLp 2 fun s ↦ x.ofLp (finProdFinEquiv (a, s))
  have hmul : ∀ a r, ((openQuantumBlock M Ac χ L) *ᵥ x.ofLp) (finProdFinEquiv (a, r)) =
      if a ∈ Ac then (K *ᵥ (v a).ofLp) r else 0 := fun a r ↦ by
    simp only [Matrix.mulVec, dotProduct]; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have ht : ∀ b : Fin M, (∑ s : Fin L, openQuantumBlock M Ac χ L (finProdFinEquiv (a, r))
        (finProdFinEquiv (b, s)) * x.ofLp (finProdFinEquiv (b, s))) = if b = a then
        if a ∈ Ac then ∑ s, K r s * (v a).ofLp s else 0 else 0 := fun b ↦ by
      by_cases hba : b = a
      · subst hba; by_cases ha : b ∈ Ac <;> simp [ha, K, v]
      · simp [Ne.symm hba, hba]
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ ↦ ?_; by_cases ha : a ∈ Ac
  · have hK : ‖Matrix.toEuclideanCLM (n := Fin L) (𝕜 := ℂ) K (v a)‖ ^ 2 ≤ ‖v a‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _)
        (((Matrix.toEuclideanCLM (n := Fin L) (𝕜 := ℂ) K).le_opNorm (v a)).trans ?_) 2
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using
        mul_le_mul_of_nonneg_right (norm_block_inner_le_one L hχ) (norm_nonneg (v a))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hK
    exact (Finset.sum_congr rfl fun r _ ↦ by
      simp [hmul a r, ha, Matrix.ofLp_toEuclideanCLM]).trans_le hK
  · exact (Finset.sum_eq_zero fun r _ ↦ by simp [hmul a r, ha]).trans_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `1 ≤ M` and `1 ≤ L`, `openQuantumBaker M Ac χ L` has operator norm at most `1`. -/
theorem norm_openQuantumBaker_le_one {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) {χ : ℝ → ℝ}
    (hχ : ∀ t, |χ t| ≤ 1) {L : ℕ} (hL : 1 ≤ L) : ‖openQuantumBaker M Ac χ L‖ ≤ 1 := by
  have : NeZero (M * L) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [openQuantumBaker_def]; refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul (norm_unitaryDFT1D_le_one (M * L)) (norm_openQuantumBlock_le_one M Ac hχ L)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
end Contraction

/-! ### Exact Kernel Formulas -/
section KernelFormulas

/-- The oscillatory kernel `K_{L,M,\chi}(x, s)` appearing in `openQuantumBaker`. -/
noncomputable def openQuantumKernel (L M : ℕ) (χ : ℝ → ℝ) (x : Fin (M * L)) (s : Fin L) : ℂ :=
  (L : ℂ)⁻¹ * ∑ r : Fin L, (χ ((r.val : ℝ) / (L : ℝ)) : ℂ) * Complex.exp (2 * ↑Real.pi *
    Complex.I * (r.val : ℂ) * ((x.val : ℂ) - (M : ℂ) * (s.val : ℂ)) / ((M * L : ℕ) : ℂ))

/-- Definitional expansion of `Fourier.openQuantumKernel`. -/
theorem openQuantumKernel_def (L M : ℕ) (χ : ℝ → ℝ) (x : Fin (M * L)) (s : Fin L) :
    openQuantumKernel L M χ x s = (L : ℂ)⁻¹ * ∑ r : Fin L, (χ ((r.val : ℝ) / (L : ℝ)) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (r.val : ℂ) * ((x.val : ℂ) - (M : ℂ) * (s.val : ℂ)) /
        ((M * L : ℕ) : ℂ)) := by rfl

private lemma conjTranspose_unitaryDFT1D_apply (n : ℕ) (i j : Fin n) :
    (Matrix.unitaryDFT1D n)ᴴ i j = (Real.sqrt (n : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (i.val : ℂ) / (n : ℂ)) := by
  rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, Complex.star_def, ← Complex.exp_conj]
  congr 2; simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast]; ring

/-- Entrywise formula for `openQuantumBaker M Ac χ L` at column `finProdFinEquiv (a, s)`. -/
theorem openQuantumBaker_apply_prod {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (χ : ℝ → ℝ)
    {L : ℕ} (hL : 1 ≤ L) (x : Fin (M * L)) (a : Fin M) (s : Fin L) :
    openQuantumBaker M Ac χ L x (finProdFinEquiv (a, s)) = if a ∈ Ac then (Real.sqrt (M : ℝ) : ℂ)⁻¹
      * Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (x.val : ℂ) / (M : ℂ)) *
        (χ ((s.val : ℝ) / (L : ℝ)) : ℂ) * openQuantumKernel L M χ x s else 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [openQuantumBaker_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hb : ∀ b : Fin M, (∑ r : Fin L, (Matrix.unitaryDFT1D (M * L))ᴴ x (finProdFinEquiv (b, r)) *
      openQuantumBlock M Ac χ L (finProdFinEquiv (b, r)) (finProdFinEquiv (a, s))) =
      if b = a then if a ∈ Ac then ∑ r : Fin L, (Matrix.unitaryDFT1D (M * L))ᴴ x
        (finProdFinEquiv (a, r)) * (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ) r s
      else 0 else 0 := fun b ↦ by
    by_cases hba : b = a
    · subst hba; by_cases ha : b ∈ Ac <;> simp [ha]
    · simp [hba]
  simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs with ha
  · have hsqrt : (Real.sqrt ((M * L : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt (L : ℝ) : ℂ)⁻¹ =
        (Real.sqrt (M : ℝ) : ℂ)⁻¹ * (L : ℂ)⁻¹ := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul, mul_inv, mul_assoc,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L),
        Complex.ofReal_natCast]
    have hterm : ∀ r : Fin L, (Matrix.unitaryDFT1D (M * L))ᴴ x (finProdFinEquiv (a, r)) *
        (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ) r s =
        ((Real.sqrt (M : ℝ) : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) *
          (x.val : ℂ) / (M : ℂ)) * (χ ((s.val : ℝ) / (L : ℝ)) : ℂ) * (L : ℂ)⁻¹) *
        ((χ ((r.val : ℝ) / (L : ℝ)) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (r.val : ℂ) *
          ((x.val : ℂ) - (M : ℂ) * (s.val : ℂ)) / ((M * L : ℕ) : ℂ))) := fun r ↦ by
      rw [conjTranspose_unitaryDFT1D_apply, cutoffDiag_def, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.unitaryDFT1D_apply]
      set e1 := Complex.exp (2 * ↑Real.pi * Complex.I * ((finProdFinEquiv (a, r)).val : ℂ) *
        (x.val : ℂ) / ((M * L : ℕ) : ℂ))
      set e2 := Complex.exp (-(2 * ↑Real.pi * Complex.I * (r.val : ℂ) * (s.val : ℂ) / (L : ℂ)))
      have hexp : e1 * e2 = Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (x.val : ℂ) /
          (M : ℂ)) * Complex.exp (2 * ↑Real.pi * Complex.I * (r.val : ℂ) * ((x.val : ℂ) -
            (M : ℂ) * (s.val : ℂ)) / ((M * L : ℕ) : ℂ)) := by
        dsimp [e1, e2]; rw [← Complex.exp_add, ← Complex.exp_add, show ((finProdFinEquiv (a, r)
          ).val : ℂ) = (r.val : ℂ) + (L : ℂ) * (a.val : ℂ) by simp [finProdFinEquiv]]
        congr 1; push_cast; field_simp [hMne, hLne]; ring
      calc (Real.sqrt ((M * L : ℕ) : ℝ) : ℂ)⁻¹ * e1 * ((χ ((r.val : ℝ) / L) : ℂ) *
            ((Real.sqrt (L : ℝ) : ℂ)⁻¹ * e2) * (χ ((s.val : ℝ) / L) : ℂ))
          = ((Real.sqrt ((M * L : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt (L : ℝ) : ℂ)⁻¹) * (e1 * e2) *
              ((χ ((r.val : ℝ) / L) : ℂ) * (χ ((s.val : ℝ) / L) : ℂ)) := by ring
        _ = _ := by rw [hsqrt, hexp]; ring
    simp_rw [hterm, ← Finset.mul_sum, openQuantumKernel_def]; ring
  · rfl

/-- `F_{M L} B_{M L,\chi} F_{M L}^{\mathrm{H}} = D_{M,\mathcal{A},\chi,L} F_{M L}^{\mathrm{H}}`. -/
theorem dft_mul_openQuantumBaker_mul_dftH {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    (χ : ℝ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Matrix.unitaryDFT1D (M * L) * openQuantumBaker M Ac χ L * (Matrix.unitaryDFT1D (M * L))ᴴ =
      openQuantumBlock M Ac χ L * (Matrix.unitaryDFT1D (M * L))ᴴ := by
  have : NeZero (M * L) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [openQuantumBaker_def, ← Matrix.mul_assoc (Matrix.unitaryDFT1D (M * L)),
    Matrix.unitaryDFT1D_mul_conjTranspose, Matrix.one_mul]

/-- Transpose symmetry: `B_{M L,\chi}^\top = D_{M,\mathcal{A},\chi,L} F_{M L}^{\mathrm{H}}`. -/
theorem openQuantumBaker_transpose (M : ℕ) (Ac : Finset (Fin M)) (χ : ℝ → ℝ) (L : ℕ) :
    (openQuantumBaker M Ac χ L)ᵀ = openQuantumBlock M Ac χ L * (Matrix.unitaryDFT1D (M * L))ᴴ := by
  have hD : (openQuantumBlock M Ac χ L)ᵀ = openQuantumBlock M Ac χ L := by
    ext i j; rw [Matrix.transpose_apply, openQuantumBlock_apply, openQuantumBlock_apply]
    have hK : (cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ)ᵀ =
        cutoffDiag L χ * Matrix.unitaryDFT1D L * cutoffDiag L χ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, cutoffDiag_def, Matrix.diagonal_transpose,
        Matrix.unitaryDFT1D_transpose, Matrix.mul_assoc]
    split_ifs with h1 h2 h2
    · simpa [Matrix.transpose_apply] using
        (congrFun (congrFun hK (finProdFinEquiv.symm j).2) (finProdFinEquiv.symm i).2).symm
    · exact absurd ⟨h1.1.symm, h1.1 ▸ h1.2⟩ h2
    · exact absurd ⟨h2.1.symm, h2.1 ▸ h2.2⟩ h1
    · rfl
  have hFH : ((Matrix.unitaryDFT1D (M * L))ᴴ)ᵀ = (Matrix.unitaryDFT1D (M * L))ᴴ := by
    ext i j; simp only [Matrix.transpose_apply, conjTranspose_unitaryDFT1D_apply]; ring_nf
  rw [openQuantumBaker_def, Matrix.transpose_mul, hD, hFH]

/-- Entrywise formula for `F_{M L} B_{M L,\chi} F_{M L}^{\mathrm{H}}` at row `(a, s)`. -/
theorem conj_openQuantumBaker_apply_prod {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    (χ : ℝ → ℝ) {L : ℕ} (hL : 1 ≤ L) (a : Fin M) (s : Fin L) (y : Fin (M * L)) :
    (Matrix.unitaryDFT1D (M * L) * openQuantumBaker M Ac χ L * (Matrix.unitaryDFT1D (M * L))ᴴ)
        (finProdFinEquiv (a, s)) y = if a ∈ Ac then (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (y.val : ℂ) / (M : ℂ)) *
        (χ ((s.val : ℝ) / (L : ℝ)) : ℂ) * openQuantumKernel L M χ y s else 0 := by
  rw [dft_mul_openQuantumBaker_mul_dftH hM Ac χ hL, ← openQuantumBaker_transpose,
    Matrix.transpose_apply]; exact openQuantumBaker_apply_prod hM Ac χ hL y a s
end KernelFormulas

/-! ### Cutoff Margin, Iterated Difference MVT, and Kernel Decay -/
section KernelDecay

/-- Every smooth open quantum cutoff `χ` vanishes outside `[η, 1 - η]` for some `0 < η < 1/2`. -/
theorem exists_cutoff_margin {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ t : ℝ, t ∉ Set.Icc η (1 - η) → χ t = 0 := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨a, ha_mem, ha_min⟩ := hχ.hasCompactSupport.isCompact.exists_isLeast hne
    obtain ⟨b, hb_mem, hb_max⟩ := hχ.hasCompactSupport.isCompact.exists_isGreatest hne
    have ha_pos := (hχ.support_subset ha_mem).1; have hb_lt := (hχ.support_subset hb_mem).2
    refine ⟨min (min a (1 - b)) (1 / 4), by positivity, (min_le_right _ _).trans_lt
      (by norm_num), fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ ht ⟨((min_le_left _ _
      ).trans (min_le_left _ _)).trans (ha_min hts), (hb_max hts).trans (by
        linarith [show min (min a (1 - b)) (1 / 4) ≤ 1 - b from
          (min_le_left _ _).trans (min_le_right _ _)])⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 4, by norm_num, by norm_num,
      fun _ _ ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])⟩

/-- Lower bound `4 |θ| ≤ ‖1 - exp(2π i θ)‖` for `|θ| ≤ 1 / 2`. -/
theorem norm_one_sub_exp_ge {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖(1 : ℂ) - Complex.exp (2 * ↑Real.pi * (θ : ℂ) * Complex.I)‖ := by
  have hexp : ‖(1 : ℂ) - Complex.exp (2 * ↑Real.pi * (θ : ℂ) * Complex.I)‖ =
      2 * |Real.sin (Real.pi * θ)| := by
    have hre : (1 : ℂ) - Complex.exp (2 * ↑Real.pi * (θ : ℂ) * Complex.I) = ((1 - Real.cos (2 *
        (Real.pi * θ)) : ℝ) : ℂ) + ((-Real.sin (2 * (Real.pi * θ)) : ℝ) : ℂ) * Complex.I := by
      rw [show 2 * ↑Real.pi * (θ : ℂ) * Complex.I = ((2 * (Real.pi * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]; push_cast; ring
    have hsq : (1 - Real.cos (2 * (Real.pi * θ))) ^ 2 + (-Real.sin (2 * (Real.pi * θ))) ^ 2 =
        (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
      rw [mul_pow, sq_abs]; linear_combination Real.sin_sq_add_cos_sq (2 * (Real.pi * θ)) -
        2 * Real.cos_two_mul (Real.pi * θ) - 4 * Real.sin_sq_add_cos_sq (Real.pi * θ)
    rw [hre, Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, sub_zero, mul_one, add_zero,
      zero_add]; rw [hsq, Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg _))]
  have hsin := Real.mul_abs_le_abs_sin (by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos] : |Real.pi * θ| ≤ Real.pi / 2)
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  linarith

private lemma iteratedDeriv_fwdDiff_eq (k : ℕ) {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (h t : ℝ) :
    iteratedDeriv k (fwdDiff h f) t = iteratedDeriv k f (t + h) - iteratedDeriv k f t := by
  have hshift : ContDiff ℝ k (fun u ↦ f (u + h)) := (hf k).comp (contDiff_id.add contDiff_const)
  rw [show fwdDiff h f = (fun u ↦ f (u + h)) - f from rfl,
    iteratedDeriv_sub hshift.contDiffAt (hf k).contDiffAt, iteratedDeriv_comp_add_const]

/-- Iterated mean-value bound on forward differences: `|(fwdDiff h)^[p] f t| ≤ h ^ p * K`. -/
theorem abs_fwdDiff_iter_le_of_iteratedDeriv_le :
    ∀ (p : ℕ) {f : ℝ → ℝ}, (∀ n : ℕ, ContDiff ℝ n f) → ∀ {K : ℝ}, 0 ≤ K →
      (∀ u : ℝ, |iteratedDeriv p f u| ≤ K) → ∀ {h : ℝ}, 0 ≤ h → ∀ t : ℝ,
      |(fwdDiff h)^[p] f t| ≤ h ^ p * K
  | 0, _, _, _, _, hbdd, _, _, t => by simpa using hbdd t
  | p + 1, f, hf, K, hK, hbdd, h, hh, t => by
    rw [Function.iterate_succ_apply]
    have hg_bdd : ∀ u : ℝ, |iteratedDeriv p (fwdDiff h f) u| ≤ h * K := fun u ↦ by
      rw [iteratedDeriv_fwdDiff_eq p hf h u]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦
        (hf (p + 1)).differentiable_iteratedDeriv p (by norm_cast; omega) x) (fun x _ ↦ by
          simpa [← iteratedDeriv_succ] using hbdd x) convex_univ (Set.mem_univ u)
        (Set.mem_univ (u + h))
      simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh, mul_comm K h] using hmvt
    exact (abs_fwdDiff_iter_le_of_iteratedDeriv_le p (fun n ↦
      ((hf n).comp (contDiff_id.add contDiff_const)).sub (hf n)) (mul_nonneg hh hK) hg_bdd hh t)
      |>.trans_eq (by rw [pow_succ, mul_assoc])

/-- Cyclic distance between `a` and `b` modulo `N`. -/
def cyclicModDist (N a b : ℕ) : ℕ := min ((a % N + N - b % N) % N) ((b % N + N - a % N) % N)

/-- Definitional expansion of `Fourier.cyclicModDist`. -/
theorem cyclicModDist_def (N a b : ℕ) :
    cyclicModDist N a b = min ((a % N + N - b % N) % N) ((b % N + N - a % N) % N) := by rfl

/-- Symmetry of `Fourier.cyclicModDist`: `cyclicModDist N a b = cyclicModDist N b a`. -/
theorem cyclicModDist_comm (N a b : ℕ) : cyclicModDist N a b = cyclicModDist N b a := min_comm _ _

private lemma mod_add_sub_eq {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + N - b) % N = if b ≤ a then a - b else a + N - b := by
  split_ifs with h
  · rw [show a + N - b = N + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicModDist_le_half {N : ℕ} (hN : 0 < N) (a b : ℕ) :
    2 * cyclicModDist N a b ≤ N := by
  have ha := Nat.mod_lt a hN; have hb := Nat.mod_lt b hN
  rw [cyclicModDist_def, mod_add_sub_eq ha hb, mod_add_sub_eq hb ha]; split_ifs <;> omega

private lemma cyclicModDist_pos_of_ne {N : ℕ} {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    0 < cyclicModDist N a b := by
  rw [cyclicModDist_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, mod_add_sub_eq ha hb,
    mod_add_sub_eq hb ha]; split_ifs <;> omega

private lemma norm_one_sub_inv_exp_ge {N : ℕ} {x y : ℕ} (hx : x < N) (hy : y < N) :
    4 * (cyclicModDist N x y : ℝ) / (N : ℝ) ≤ ‖(1 : ℂ) -
      (Complex.exp (2 * ↑Real.pi * Complex.I * ((x : ℂ) - (y : ℂ)) / (N : ℂ)))⁻¹‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := (x + N - y) % N; set b := (y + N - x) % N
  have hstep : ∀ (d : ℕ) (s : ℤ), Int.natAbs s = d → 2 * d ≤ N → s ≡ (x : ℤ) - y [ZMOD N] →
      4 * (d : ℝ) / N ≤ ‖(1 : ℂ) - (Complex.exp (2 * ↑Real.pi * Complex.I * ((x : ℂ) - y) /
        N))⁻¹‖ := fun d s hsd hd2 hs ↦ by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hs.symm
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have harg : -(2 * ↑Real.pi * Complex.I * ((s : ℂ) - N * q) / N) = 2 * ↑Real.pi *
        ((-(s : ℝ) / N : ℝ) : ℂ) * Complex.I + (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; field_simp [hNne]; ring
    rw [← Complex.exp_neg, show (x : ℂ) - y = s - (N : ℂ) * q by
        exact_mod_cast (by linarith : (x : ℤ) - y = s - N * q), harg, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hs_abs : |(s : ℝ)| = d := by rw [← Int.cast_abs, Int.abs_eq_natAbs, hsd, Int.cast_natCast]
    have hge := norm_one_sub_exp_ge (by
      rw [abs_div, abs_neg, hs_abs, abs_of_pos hNpos, div_le_iff₀ hNpos]
      linarith [show (2 * d : ℝ) ≤ N by exact_mod_cast hd2] : |-(s : ℝ) / N| ≤ 1 / 2)
    rw [abs_div, abs_neg, hs_abs, abs_of_pos hNpos, ← mul_div_assoc] at hge; convert hge using 2
  have hd_eq : cyclicModDist N x y = min a b := by
    simp [cyclicModDist_def, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, a, b]
  have hd2 := cyclicModDist_le_half (by omega : 0 < N) x y
  rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩
  · rw [hd_eq, h]; refine hstep a (a : ℤ) (Int.natAbs_natCast a) (by omega) ?_
    rw [Int.modEq_iff_dvd, show a = if y ≤ x then x - y else x + N - y from mod_add_sub_eq hx hy]
    split_ifs <;> [exact ⟨0, by omega⟩; exact ⟨-1, by omega⟩]
  · rw [hd_eq, h]; refine hstep b (-(b : ℤ)) (by simp) (by omega) ?_
    rw [Int.modEq_iff_dvd, show b = if x ≤ y then y - x else y + N - x from mod_add_sub_eq hy hx]
    split_ifs <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]

private lemma sum_Icc_sbp (g : ℤ → ℂ) {a b : ℤ} (ha : g a = 0) (hb : g (b + 1) = 0)
    {z : ℂ} (hz : z ≠ 0) : (1 - z⁻¹) * ∑ r ∈ Finset.Icc a b, g r * z ^ r =
      -(∑ r ∈ Finset.Icc a b, (fwdDiff 1 g r) * z ^ r) := by
  have hs1 : ∑ r ∈ Finset.Icc a b, g (r + 1) * z ^ r =
      ∑ r ∈ Finset.Icc (a + 1) (b + 1), g r * z ^ (r - 1) := Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun r hr ↦ ⟨r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega, by omega⟩) fun _ _ ↦ by simp
  have hs2 : ∑ r ∈ Finset.Icc (a + 1) (b + 1), g r * z ^ (r - 1) =
      ∑ r ∈ Finset.Icc (a + 1) b, g r * z ^ (r - 1) := (Finset.sum_subset
    (Finset.Icc_subset_Icc_right (by omega)) fun r hr hr' ↦ by
      simp only [Finset.mem_Icc] at hr hr'; rw [show r = b + 1 by omega, hb, zero_mul]).symm
  have hs3 : ∑ r ∈ Finset.Icc a b, g r * z ^ (r - 1) =
      ∑ r ∈ Finset.Icc (a + 1) b, g r * z ^ (r - 1) := (Finset.sum_subset
    (Finset.Icc_subset_Icc_left (by omega)) fun r hr hr' ↦ by
      simp only [Finset.mem_Icc] at hr hr'; rw [show r = a by omega, ha, zero_mul]).symm
  have h3 : z⁻¹ * ∑ r ∈ Finset.Icc a b, g r * z ^ r = ∑ r ∈ Finset.Icc a b, g r * z ^ (r - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [mul_left_comm, mul_comm z⁻¹ (z ^ r), ← zpow_sub_one₀ hz r]
  rw [sub_mul, one_mul, h3, show ∑ r ∈ Finset.Icc a b, (fwdDiff 1 g r) * z ^ r =
    ∑ r ∈ Finset.Icc a b, g (r + 1) * z ^ r - ∑ r ∈ Finset.Icc a b, g r * z ^ r by
    simp only [fwdDiff, sub_mul, Finset.sum_sub_distrib], hs1, hs2, ← hs3]; ring

private lemma fwdDiff_iter_vanish {g : ℤ → ℂ} {L : ℤ}
    (h_neg : ∀ r : ℤ, r ≤ 0 → g r = 0) (h_pos : ∀ r : ℤ, L ≤ r → g r = 0) : ∀ (k : ℕ) (r : ℤ),
      (r ≤ -(k : ℤ) → (fwdDiff 1)^[k] g r = 0) ∧ (L ≤ r → (fwdDiff 1)^[k] g r = 0)
  | 0, r => ⟨fun hr ↦ h_neg r (by simpa using hr), fun hr ↦ h_pos r hr⟩
  | k + 1, r => have ih := fwdDiff_iter_vanish h_neg h_pos k
    ⟨fun hr ↦ by simp [Function.iterate_succ_apply', fwdDiff, (ih (r + 1)).1 (by omega),
        (ih r).1 (by omega)], fun hr ↦ by simp [Function.iterate_succ_apply', fwdDiff,
        (ih (r + 1)).2 (by omega), (ih r).2 (by omega)]⟩

private lemma sum_by_parts_iter {g : ℤ → ℂ} {L : ℤ} {p : ℕ} (hL : 0 ≤ L)
    (h_neg : ∀ r : ℤ, r ≤ 0 → g r = 0) (h_pos : ∀ r : ℤ, L ≤ r → g r = 0)
    {z : ℂ} (hz : z ≠ 0) : ∀ k : ℕ, k ≤ p → (1 - z⁻¹) ^ k * ∑ r ∈ Finset.Icc (-(p : ℤ)) L,
      g r * z ^ r = (-1 : ℂ) ^ k * ∑ r ∈ Finset.Icc (-(p : ℤ)) L, (fwdDiff 1)^[k] g r * z ^ r
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := sum_by_parts_iter hL h_neg h_pos hz k (Nat.le_of_succ_le hk)
    have hvan := fwdDiff_iter_vanish h_neg h_pos k
    have htel := sum_Icc_sbp ((fwdDiff 1)^[k] g) (a := -(p : ℤ)) (b := L)
      ((hvan (-(p : ℤ))).1 (by omega)) ((hvan (L + 1)).2 (by omega)) hz
    rw [pow_succ', mul_assoc, ih, mul_left_comm, htel, pow_succ']
    simp only [Function.iterate_succ_apply']; ring

/-- Super-polynomial Fourier decay of `openQuantumKernel L M χ x s` for smooth cutoffs `χ`. -/
theorem norm_openQuantumKernel_le {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hη : ∀ t : ℝ, t ∉ Set.Icc η (1 - η) → χ t = 0)
    {p : ℕ} (hp : 2 ≤ p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M L : ℕ), 1 ≤ M → (1 : ℝ) / η < (L : ℝ) →
      ∀ (x : Fin (M * L)) (s : Fin L), x.val ≠ M * s.val → ‖openQuantumKernel L M χ x s‖ ≤
        C * (M : ℝ) ^ p / ((cyclicModDist (M * L) x.val (M * s.val) : ℕ) : ℝ) ^ p := by
  obtain ⟨u₀, _, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr
    zero_le_one⟩ (continuous_abs.comp ((hχ.smooth p).continuous_iteratedDeriv' p)).continuousOn
  set K : ℝ := |iteratedDeriv p χ u₀|; have hK : 0 ≤ K := abs_nonneg _
  have hbdd : ∀ u : ℝ, |iteratedDeriv p χ u| ≤ K := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1; · exact hu₀_max hu
    · have h0 : iteratedDeriv p χ u = 0 := by simpa using ((notMem_tsupport_iff_eventuallyEq.mp
        fun h ↦ hu (Set.Ioo_subset_Icc_self (hχ.support_subset h))).iteratedDeriv p).eq_of_nhds
      simp [h0, hK]
  refine ⟨((p + 1 : ℕ) : ℝ) * K / (4 : ℝ) ^ p, by positivity, fun M L hM hL x s hxs ↦ ?_⟩
  have hL_pos : (0 : ℝ) < L := lt_trans (by positivity) hL
  have hL_nat : 0 < L := by exact_mod_cast hL_pos
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set g : ℤ → ℂ := fun r ↦ (χ ((r : ℝ) / L) : ℂ)
  have h_neg : ∀ r : ℤ, r ≤ 0 → g r = 0 := fun r hr ↦ by
    have : (r : ℝ) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) hL_pos.le
    simp [g, hη _ fun h ↦ by linarith [h.1]]
  have h_pos : ∀ r : ℤ, (L : ℤ) ≤ r → g r = 0 := fun r hr ↦ by
    have : (1 : ℝ) ≤ (r : ℝ) / L := (one_le_div hL_pos).mpr (by exact_mod_cast hr)
    simp [g, hη _ fun h ↦ by linarith [h.2]]
  set z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * ((x.val : ℂ) - ((M * s.val : ℕ) : ℂ)) /
    ((M * L : ℕ) : ℂ)); set R : Finset ℤ := Finset.Icc (-(p : ℤ)) (L : ℤ)
  have hz_norm : ‖z‖ = 1 := by
    rw [show z = Complex.exp (((2 * Real.pi * ((x.val : ℝ) - ((M * s.val : ℕ) : ℝ)) /
        ((M * L : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) by dsimp [z]; congr 1; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsum_eq : (∑ r : Fin L, (χ ((r.val : ℝ) / L) : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I *
      (r.val : ℂ) * ((x.val : ℂ) - (M : ℂ) * (s.val : ℂ)) / ((M * L : ℕ) : ℂ))) =
      ∑ r ∈ R, g r * z ^ r := by
    rw [show ∑ r ∈ R, g r * z ^ r = ∑ r ∈ Finset.Ico (0 : ℤ) (L : ℤ), g r * z ^ r from
      (Finset.sum_subset (fun r hr ↦ by
        simp only [Finset.mem_Ico] at hr; simp only [R, Finset.mem_Icc]; omega) fun r hr hr' ↦ by
        simp only [R, Finset.mem_Icc, Finset.mem_Ico, not_and, not_lt] at hr hr'
        rcases lt_or_ge r 0 with h | h
        · simp [h_neg r (by omega)]
        · simp [h_pos r (hr' h)]).symm]
    refine Finset.sum_bij (fun r _ ↦ (r.val : ℤ)) (fun r _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun r hr ↦ ⟨⟨r.toNat, by
        simp only [Finset.mem_Ico] at hr; omega⟩, Finset.mem_univ _, by
        simp only [Finset.mem_Ico] at hr; exact Int.toNat_of_nonneg hr.1⟩) fun r _ ↦ ?_
    have hzpow : z ^ (r.val : ℤ) = Complex.exp (2 * ↑Real.pi * Complex.I * (r.val : ℂ) *
        ((x.val : ℂ) - (M : ℂ) * (s.val : ℂ)) / ((M * L : ℕ) : ℂ)) := by
      rw [zpow_natCast, show z = _ from rfl, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    simp [g, hzpow]
  have hdiff_bound : ∀ r : ℤ, ‖(fwdDiff 1)^[p] g r‖ ≤ (1 / (L : ℝ)) ^ p * K := fun r ↦ by
    have hcomm : ∀ (k : ℕ) (u : ℤ), (fwdDiff 1)^[k] g u =
        ((((fwdDiff (1 / (L : ℝ)))^[k] χ) ((u : ℝ) / L)) : ℂ) := fun k ↦ by
      induction k with | zero => intro u; simp [g] | succ k ih =>
        intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
          ih (u + 1), ih u, show ((u + 1 : ℤ) : ℝ) / L = (u : ℝ) / L + 1 / L by
            push_cast; rw [add_div], Complex.ofReal_sub]
    rw [hcomm p r, Complex.norm_real, Real.norm_eq_abs]
    exact abs_fwdDiff_iter_le_of_iteratedDeriv_le p hχ.smooth hK hbdd (by positivity) _
  have hsum_bound : ‖∑ r ∈ R, (fwdDiff 1)^[p] g r * z ^ r‖ ≤
      ((p + 1 : ℕ) : ℝ) * L * ((1 / (L : ℝ)) ^ p * K) := calc
    _ ≤ ∑ r ∈ R, ‖(fwdDiff 1)^[p] g r * z ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ R, (1 / (L : ℝ)) ^ p * K := Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul, norm_zpow, hz_norm, one_zpow, mul_one]; exact hdiff_bound r
    _ = (R.card : ℝ) * ((1 / (L : ℝ)) ^ p * K) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((p + 1 : ℕ) : ℝ) * L * ((1 / (L : ℝ)) ^ p * K) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show R.card = ((L : ℤ) + 1 - -(p : ℤ)).toNat from Int.card_Icc _ _]
        have hL2 : 2 < L := by exact_mod_cast (lt_trans (by rw [lt_div_iff₀ hη0]; linarith) hL :
          (2 : ℝ) < L)
        have : (L : ℤ) + 1 - -(p : ℤ) ≤ ((p + 1) * L : ℕ) := by push_cast; nlinarith
        exact_mod_cast show ((L : ℤ) + 1 - -(p : ℤ)).toNat ≤ (p + 1) * L by omega
  have hML := x.isLt; have hMs : M * s.val < M * L := Nat.mul_lt_mul_of_pos_left s.isLt (by omega)
  have h1z_ge := norm_one_sub_inv_exp_ge hML hMs
  have hcyc_pos := cyclicModDist_pos_of_ne hML hMs hxs
  have hmul_eq : ‖1 - z⁻¹‖ ^ p * ‖∑ r ∈ R, g r * z ^ r‖ =
    ‖∑ r ∈ R, (fwdDiff 1)^[p] g r * z ^ r‖ := by
    rw [← norm_pow, ← norm_mul, sum_by_parts_iter (L := (L : ℤ)) (p := p) (by omega) h_neg h_pos
      (z := z) (Complex.exp_ne_zero _) p le_rfl, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  have hdiv_le : ‖∑ r ∈ R, g r * z ^ r‖ ≤ ((p + 1 : ℕ) : ℝ) * L * ((1 / (L : ℝ)) ^ p * K) /
        (4 * (cyclicModDist (M * L) x.val (M * s.val) : ℝ) / ((M * L : ℕ) : ℝ)) ^ p :=
    ((le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) h1z_ge) p)).mpr
      (by rw [mul_comm, hmul_eq]; exact hsum_bound)).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) h1z_ge p))
  rw [openQuantumKernel_def, norm_mul, norm_inv, Complex.norm_natCast, hsum_eq]
  refine (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq ?_
  have hcyc_ne : (cyclicModDist (M * L) x.val (M * s.val) : ℝ) ≠ 0 := by exact_mod_cast hcyc_pos.ne'
  simp_rw [Nat.cast_mul, div_pow, mul_pow, one_pow]; field_simp [hL_pos.ne', hM_pos.ne', hcyc_ne]
end KernelDecay

/-! ### Top-`t` Cantor Sets, Neighborhoods, and Baker Localization -/
section CantorLocalization

/-- The top-`t` discrete Cantor set in `Fin (M ^ m)`. -/
def topCantorSet (M : ℕ) (Ac : Finset (Fin M)) (m t : ℕ) : Finset (Fin (M ^ m)) :=
  if h : t ≤ m then Finset.univ.filter fun z : Fin (M ^ m) ↦ (⟨z.val / M ^ (m - t),
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.isLt (by rw [mul_comm, ← pow_add,
      Nat.add_sub_cancel' h]))⟩ : Fin (M ^ t)) ∈ discreteCantorSet M Ac t else ∅

/-- Definitional expansion of `Fourier.topCantorSet`. -/
theorem topCantorSet_def (M : ℕ) (Ac : Finset (Fin M)) (m t : ℕ) :
    topCantorSet M Ac m t = if h : t ≤ m then Finset.univ.filter fun z : Fin (M ^ m) ↦
      (⟨z.val / M ^ (m - t), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.isLt (by
        rw [mul_comm, ← pow_add, Nat.add_sub_cancel' h]))⟩ : Fin (M ^ t)) ∈
        discreteCantorSet M Ac t else ∅ := by rfl

/-- Membership characterization of `Fourier.topCantorSet` when `t ≤ m`. -/
@[simp]
theorem mem_topCantorSet_iff (M : ℕ) (Ac : Finset (Fin M)) {m t : ℕ} (h : t ≤ m)
    (z : Fin (M ^ m)) : z ∈ topCantorSet M Ac m t ↔ (⟨z.val / M ^ (m - t),
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.isLt (by rw [mul_comm, ← pow_add,
        Nat.add_sub_cancel' h]))⟩ : Fin (M ^ t)) ∈ discreteCantorSet M Ac t := by
  simp [topCantorSet_def, h]

/-- The `Δ`-neighborhood of `topCantorSet M Ac m t` inside `Fin (M ^ m)`. -/
def topCantorNbhd (M : ℕ) (Ac : Finset (Fin M)) (m t Δ : ℕ) : Finset (Fin (M ^ m)) :=
  Finset.univ.filter fun z : Fin (M ^ m) ↦
    ∃ u ∈ topCantorSet M Ac m t, Int.natAbs ((z.val : ℤ) - (u.val : ℤ)) ≤ Δ

/-- Definitional expansion of `Fourier.topCantorNbhd`. -/
theorem topCantorNbhd_def (M : ℕ) (Ac : Finset (Fin M)) (m t Δ : ℕ) :
    topCantorNbhd M Ac m t Δ = Finset.univ.filter fun z : Fin (M ^ m) ↦
      ∃ u ∈ topCantorSet M Ac m t, Int.natAbs ((z.val : ℤ) - (u.val : ℤ)) ≤ Δ := by rfl

/-- Membership characterization of `Fourier.topCantorNbhd`. -/
@[simp]
theorem mem_topCantorNbhd_iff (M : ℕ) (Ac : Finset (Fin M)) (m t Δ : ℕ) (z : Fin (M ^ m)) :
    z ∈ topCantorNbhd M Ac m t Δ ↔ ∃ u ∈ topCantorSet M Ac m t,
      Int.natAbs ((z.val : ℤ) - (u.val : ℤ)) ≤ Δ := by simp [topCantorNbhd_def]

/-- Inclusion of `topCantorSet M Ac m t` into `topCantorNbhd M Ac m t Δ`. -/
theorem topCantorSet_subset_topCantorNbhd (M : ℕ) (Ac : Finset (Fin M)) (m t Δ : ℕ) :
    topCantorSet M Ac m t ⊆ topCantorNbhd M Ac m t Δ := fun z hz ↦
  (mem_topCantorNbhd_iff M Ac m t Δ z).mpr ⟨z, hz, by simp⟩

private lemma pow_eq_mul_pow_pred {M m : ℕ} (hm : 1 ≤ m) : M ^ m = M * M ^ (m - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hm]

private lemma mem_topCantorSet_iff_digits {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    {m t : ℕ} (h : t ≤ m) (z : Fin (M ^ m)) : z ∈ topCantorSet M Ac m t ↔
      ∀ j : Fin t, ⟨(z.val / M ^ (m - t + j.val)) % M, Nat.mod_lt _ (by omega)⟩ ∈ Ac := by
  rw [mem_topCantorSet_iff M Ac h, mem_discreteCantorSet_iff hM]
  exact forall_congr' fun j ↦ by simp only [Nat.div_div_eq_div_mul, ← pow_add]

private lemma prod_mem_topCantorNbhd_one {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    {m : ℕ} (hm : 1 ≤ m) (Δ : ℕ) (a : Fin M) (ha : a ∈ Ac) (s : Fin (M ^ (m - 1))) :
    finCongr (pow_eq_mul_pow_pred hm).symm (finProdFinEquiv (a, s)) ∈
      topCantorNbhd M Ac m 1 Δ := by
  apply topCantorSet_subset_topCantorNbhd; rw [mem_topCantorSet_iff_digits hM Ac hm]
  intro j; rw [Subsingleton.elim j 0]
  have hdiv : (s.val + M ^ (m - 1) * a.val) / M ^ (m - 1) = a.val := by
    rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) (m - 1)), Nat.div_eq_of_lt s.isLt, zero_add]
  convert ha using 1; ext; simp [finProdFinEquiv, hdiv, Nat.mod_eq_of_lt a.isLt]

private lemma topCantorSet_shift_mem {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M))
    {m t : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m) (a : Fin M) (ha : a ∈ Ac) (u : Fin (M ^ m))
    (hu : u ∈ topCantorSet M Ac m (t - 1)) : let v := u.val / M
    have hv : v < M ^ (m - 1) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (pow_eq_mul_pow_pred (by omega)))
    finCongr (pow_eq_mul_pow_pred (by omega : 1 ≤ m)).symm (finProdFinEquiv (a, ⟨v, hv⟩)) ∈
      topCantorSet M Ac m t := by
  intro v hv; rw [mem_topCantorSet_iff_digits hM Ac (by omega : t - 1 ≤ m)] at hu
  rw [mem_topCantorSet_iff_digits hM Ac htm]; intro j; by_cases hj : j.val = t - 1
  · have hdiv : (v + M ^ (m - 1) * a.val) / M ^ (m - t + j.val) = a.val := by
      rw [hj, show m - t + (t - 1) = m - 1 by omega,
        Nat.add_mul_div_left _ _ (pow_pos (by omega) (m - 1)), Nat.div_eq_of_lt hv, zero_add]
    convert ha using 1; ext; simp [finProdFinEquiv, hdiv, Nat.mod_eq_of_lt a.isLt]
  · have hj_lt : j.val < t - 1 := by omega
    have hpow : M ^ (m - 1) = M ^ (m - t + j.val) * M ^ (t - 1 - j.val) := by
      rw [← pow_add]; congr 1; omega
    have hdiv : ((v + M ^ (m - 1) * a.val) / M ^ (m - t + j.val)) % M =
        (u.val / M ^ (m - (t - 1) + j.val)) % M := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by omega) _),
        show M ^ (t - 1 - j.val) * a.val = M * (M ^ (t - 2 - j.val) * a.val) by
          rw [← mul_assoc, ← pow_succ']; congr 2; omega, Nat.add_mul_mod_self_left,
        show v = u.val / M from rfl, Nat.div_div_eq_div_mul, ← pow_succ',
        show m - t + j.val + 1 = m - (t - 1) + j.val by omega]
    convert hu ⟨j.val, hj_lt⟩ using 1; ext; simpa [finProdFinEquiv] using hdiv

private lemma separation_step {M : ℕ} (hM : 3 ≤ M) (Ac : Finset (Fin M)) {χ : ℝ → ℝ} {η : ℝ}
    (hη : ∀ t : ℝ, t ∉ Set.Icc η (1 - η) → χ t = 0) {m t Δ : ℕ} (hm : 1 ≤ m) (ht2 : 2 ≤ t)
    (htm : t ≤ m) (hΔη : 2 * (Δ : ℝ) < η * ((M ^ (m - 1) : ℕ) : ℝ))
    {x : Fin (M * M ^ (m - 1))} {a : Fin M} {s : Fin (M ^ (m - 1))}
    (hx : finCongr (pow_eq_mul_pow_pred hm).symm x ∈ topCantorNbhd M Ac m (t - 1) Δ)
    (hy : finCongr (pow_eq_mul_pow_pred hm).symm (finProdFinEquiv (a, s)) ∉
      topCantorNbhd M Ac m t Δ) (ha : a ∈ Ac)
    (hχs : χ ((s.val : ℝ) / ((M ^ (m - 1) : ℕ) : ℝ)) ≠ 0) :
    x.val ≠ M * s.val ∧ 2 * (Δ - 1) + 1 ≤ cyclicModDist (M * M ^ (m - 1)) x.val (M * s.val) := by
  have hL_real : (0 : ℝ) < ((M ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < M) (m - 1)
  have hs_mem : (s.val : ℝ) / ((M ^ (m - 1) : ℕ) : ℝ) ∈ Set.Icc η (1 - η) := by
    by_contra h; exact hχs (hη _ h)
  have hs_lo : η * ((M ^ (m - 1) : ℕ) : ℝ) ≤ s.val := (le_div_iff₀ hL_real).mp hs_mem.1
  have hs_hi : (s.val : ℝ) ≤ (1 - η) * ((M ^ (m - 1) : ℕ) : ℝ) :=
    (div_le_iff₀ hL_real).mp hs_mem.2
  rw [mem_topCantorNbhd_iff] at hx hy; obtain ⟨u, hu_mem, hxu⟩ := hx
  let v := u.val / M
  have hv : v < M ^ (m - 1) := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (pow_eq_mul_pow_pred hm))
  let w := finCongr (pow_eq_mul_pow_pred hm).symm (finProdFinEquiv (a, ⟨v, hv⟩))
  have hyw : Δ < Int.natAbs (((finCongr (pow_eq_mul_pow_pred hm).symm (finProdFinEquiv (a, s))
      ).val : ℤ) - w.val) := by_contra fun hle ↦
    hy ⟨w, topCantorSet_shift_mem (by omega) Ac ht2 htm a ha u hu_mem, not_lt.mp hle⟩
  have hsv : Δ + 1 ≤ Int.natAbs ((s.val : ℤ) - v) := by
    rw [show ((finCongr (pow_eq_mul_pow_pred hm).symm (finProdFinEquiv (a, s))).val : ℤ) - w.val =
      (s.val : ℤ) - v by simp [w, finProdFinEquiv]] at hyw; omega
  have hu_eq : (u.val : ℤ) = (M : ℤ) * v + ((u.val % M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod u.val M).symm
  have hb_lt : u.val % M < M := Nat.mod_lt u.val (by omega)
  have hxu' : Int.natAbs ((x.val : ℤ) - u.val) ≤ Δ := by simpa [Fin.val_cast] using hxu
  have h1 : M * (Δ + 1) ≤ Int.natAbs ((M : ℤ) * ((s.val : ℤ) - v)) := by
    rw [Int.natAbs_mul, show Int.natAbs (M : ℤ) = M by omega]; exact Nat.mul_le_mul_left M hsv
  have h2 : Int.natAbs ((M : ℤ) * ((s.val : ℤ) - v)) ≤
      Int.natAbs ((x.val : ℤ) - ((M * s.val : ℕ) : ℤ)) + Δ + (M - 1) := by
    rw [show (M : ℤ) * ((s.val : ℤ) - v) = (((M * s.val : ℕ) : ℤ) - x.val) +
        ((x.val : ℤ) - u.val) + ((u.val % M : ℕ) : ℤ) by rw [hu_eq]; push_cast; ring]
    have := Int.natAbs_add_le (((M * s.val : ℕ) : ℤ) - x.val) ((x.val : ℤ) - u.val)
    have := Int.natAbs_add_le ((((M * s.val : ℕ) : ℤ) - x.val) + ((x.val : ℤ) - u.val))
      ((u.val % M : ℕ) : ℤ)
    have : Int.natAbs (((M * s.val : ℕ) : ℤ) - x.val) =
        Int.natAbs ((x.val : ℤ) - ((M * s.val : ℕ) : ℤ)) := by
      rw [← Int.natAbs_neg]; congr 1; ring
    omega
  have hxMs_abs : 2 * Δ + 1 ≤ Int.natAbs ((x.val : ℤ) - ((M * s.val : ℕ) : ℤ)) := by
    have : M * (Δ + 1) = M * Δ + M := Nat.mul_succ M Δ
    have : 3 * Δ ≤ M * Δ := Nat.mul_le_mul_right Δ hM; omega
  refine ⟨fun heq ↦ by rw [heq, sub_self, Int.natAbs_zero] at hxMs_abs; omega, ?_⟩
  have hx_lt := x.isLt; have hMs_lt : M * s.val < M * M ^ (m - 1) :=
    Nat.mul_lt_mul_of_pos_left s.isLt (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hη_mul : (2 * Δ : ℝ) < η * M * ((M ^ (m - 1) : ℕ) : ℝ) := by nlinarith
  have hx_r : (x.val : ℝ) < (M : ℝ) * ((M ^ (m - 1) : ℕ) : ℝ) := by
    simpa [Nat.cast_mul] using (show (x.val : ℝ) < ((M * M ^ (m - 1) : ℕ) : ℝ) by
      exact_mod_cast hx_lt)
  rw [cyclicModDist_def, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hMs_lt,
    mod_add_sub_eq hx_lt hMs_lt, mod_add_sub_eq hMs_lt hx_lt]
  split_ifs with h1 h2
  · omega
  · have hbig : (2 * Δ : ℝ) < ((M * s.val + M * M ^ (m - 1) - x.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; nlinarith
    have : 2 * Δ < M * s.val + M * M ^ (m - 1) - x.val := by exact_mod_cast hbig
    omega
  · have hbig : (2 * Δ : ℝ) < ((x.val + M * M ^ (m - 1) - M * s.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      have hx0 : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _; nlinarith
    have : 2 * Δ < x.val + M * M ^ (m - 1) - M * s.val := by exact_mod_cast hbig
    omega
  · omega

private lemma sum_inv_pow_Icc_le {p : ℕ} (hp : 2 ≤ p) (D U : ℕ) (hD : 2 ≤ D) :
    ∑ d ∈ Finset.Icc D U, (((d : ℝ) ^ p)⁻¹) ≤ (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := by
  rcases lt_or_ge U D with hUD | hDU
  · simp [Finset.Icc_eq_empty (by omega : ¬ D ≤ U)]
  · have hstep : ∀ d : ℕ, 2 ≤ d → ((d : ℝ) ^ p)⁻¹ ≤
        (((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ - ((d : ℝ) ^ (p - 1))⁻¹ := fun d hd ↦ by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hdm0 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have h1 : (((d - 1 : ℕ) : ℝ) / d) ^ (p - 1) ≤ ((d - 1 : ℕ) : ℝ) / d := by
        simpa using pow_le_pow_of_le_one (div_nonneg hdm0.le hd0.le)
          (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le d 1) hd0.le) (by omega : 1 ≤ p - 1)
      have h2 : ((d : ℝ) ^ (p - 1))⁻¹ ≤ (((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ * (1 - (d : ℝ)⁻¹) := by
        calc _ = (((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ * (((d - 1 : ℕ) : ℝ) / d) ^ (p - 1) := by
                rw [div_pow]; field_simp [hdm0.ne', hd0.ne']
          _ ≤ (((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ * (((d - 1 : ℕ) : ℝ) / d) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_div, div_self hd0.ne', one_div]
      have h3 : ((d : ℝ) ^ p)⁻¹ ≤ (((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ * (d : ℝ)⁻¹ := by
        rw [show p = (p - 1) + 1 by omega, pow_succ, mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hdm0 _) (pow_le_pow_left₀ hdm0.le
          (by exact_mod_cast Nat.sub_le d 1) (p - 1))) (by positivity)
      linarith
    have htel : ∀ n : ℕ, ∑ d ∈ Finset.Ico D (D + n), ((((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ -
        ((d : ℝ) ^ (p - 1))⁻¹) = (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ -
        (((D + n - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := Nat.rec (by simp) fun n ih ↦ by
      rw [show D + (n + 1) = D + n + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      cases n <;> simp
    calc ∑ d ∈ Finset.Icc D U, (((d : ℝ) ^ p)⁻¹)
        ≤ ∑ d ∈ Finset.Ico D (D + (U + 1 - D)), ((((d - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ -
            ((d : ℝ) ^ (p - 1))⁻¹) := by
          rw [show Finset.Ico D (D + (U + 1 - D)) = Finset.Icc D U by
            ext d; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
          exact Finset.sum_le_sum fun d hd ↦ hstep d (hD.trans (Finset.mem_Icc.mp hd).1)
      _ = (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ - (((D + (U + 1 - D) - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := htel _
      _ ≤ (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := sub_le_self _ (by positivity)

private lemma card_filter_cyclicModDist_eq_le (N c d : ℕ) (hc : c < N) :
    (Finset.univ.filter fun x : Fin N ↦ cyclicModDist N x.val c = d).card ≤ 2 := by
  have hN : 0 < N := by omega
  let x1 : Fin N := ⟨(c + d) % N, Nat.mod_lt _ hN⟩
  let x2 : Fin N := ⟨(c + N - d % N) % N, Nat.mod_lt _ hN⟩
  refine (Finset.card_le_card (t := {x1, x2}) fun x hx ↦ ?_).trans Finset.card_le_two
  have hx' := (Finset.mem_filter.mp hx).2
  rw [cyclicModDist_def, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt hc,
    mod_add_sub_eq x.isLt hc, mod_add_sub_eq hc x.isLt] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton]; rcases lt_trichotomy x.val c with h | h | h
  · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega)] at hx'
    rcases min_cases (x.val + N - c) (c - x.val) with ⟨hm, _⟩ | ⟨hm, _⟩
    · left; ext; simp [x1, show c + d = N + x.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt x.isLt]
    · right; ext; simp [x2, Nat.mod_eq_of_lt (by omega : d < N),
        show c + N - d = N + x.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  · left; ext; simp only [h, le_refl, ↓reduceIte, tsub_self, min_self] at hx'
    simp [x1, h, ← hx', Nat.mod_eq_of_lt hc]
  · rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega)] at hx'
    rcases min_cases (x.val - c) (c + N - x.val) with ⟨hm, _⟩ | ⟨hm, _⟩
    · left; ext; simp [x1, show c + d = x.val by omega, Nat.mod_eq_of_lt x.isLt]
    · right; ext; have := x.isLt; simp [x2, Nat.mod_eq_of_lt (by omega : d < N),
        show c + N - d = x.val by omega, Nat.mod_eq_of_lt x.isLt]

private lemma sum_inv_pow_cyclicModDist_inj_le {α : Type*} [Fintype α] {N : ℕ}
    (f : α → Fin N) (hf : Function.Injective f) (c D p : ℕ) (hc : c < N) (hD : 2 ≤ D) (hp : 2 ≤ p) :
    ∑ u : α, (if D ≤ cyclicModDist N (f u).val c then ((cyclicModDist N (f u).val c : ℝ) ^ p)⁻¹
      else 0) ≤ 2 * (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := by
  have hN : 0 < N := by omega
  let S : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ D ≤ cyclicModDist N x.val c
  have hmaps : ∀ x ∈ S, cyclicModDist N x.val c ∈ Finset.Icc D (N / 2) := fun x hx ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2, (Nat.le_div_iff_mul_le zero_lt_two).mpr
      (by rw [mul_comm]; exact cyclicModDist_le_half hN _ _)⟩
  calc ∑ u : α, (if D ≤ cyclicModDist N (f u).val c then ((cyclicModDist N (f u).val c : ℝ) ^ p)⁻¹
        else 0) = ∑ x ∈ Finset.univ.image f, (if D ≤ cyclicModDist N x.val c then
        ((cyclicModDist N x.val c : ℝ) ^ p)⁻¹ else 0) := (Finset.sum_image (f := fun x : Fin N ↦
        if D ≤ cyclicModDist N x.val c then ((cyclicModDist N x.val c : ℝ) ^ p)⁻¹ else 0)
        fun _ _ _ _ h ↦ hf h).symm
    _ ≤ ∑ x : Fin N, (if D ≤ cyclicModDist N x.val c then ((cyclicModDist N x.val c : ℝ) ^ p)⁻¹
        else 0) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
    _ = ∑ x ∈ S, ((cyclicModDist N x.val c : ℝ) ^ p)⁻¹ := by simp [S, Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc D (N / 2), (((S.filter fun x ↦ cyclicModDist N x.val c = d).card : ℝ) *
          ((d : ℝ) ^ p)⁻¹) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]; exact Finset.sum_congr rfl fun d _ ↦ by
          rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.Icc D (N / 2), 2 * ((d : ℝ) ^ p)⁻¹ := Finset.sum_le_sum fun d _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans
            (card_filter_cyclicModDist_eq_le N c d hc))) (by positivity)
    _ ≤ 2 * (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hp D (N / 2) hD)
          zero_le_two

private lemma l2_opNorm_transpose_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ); rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let cx : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ star (x.ofLp i)
  have hcx : ‖cx‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, cx])
  have hnorm : ‖T Aᵀ x‖ = ‖T Aᴴ cx‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (T Aᵀ x).ofLp i = star ((T Aᴴ cx).ofLp i) by
      simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star, cx], norm_star]
  rw [hnorm, ← hcx]; simpa [T, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_conjTranspose]
    using (T Aᴴ).le_opNorm cx

private lemma finsetIndicatorMatrix_compl {N : ℕ} (S : Finset (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℂ) - finsetIndicatorMatrix S = finsetIndicatorMatrix Sᶜ := by
  ext i j; by_cases hij : i = j; · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

private lemma norm_schur_localized_step {M : ℕ} (hM : 3 ≤ M) (Ac : Finset (Fin M))
    {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) {η C₀ : ℝ} (hη0 : 0 < η)
    (hη : ∀ t : ℝ, t ∉ Set.Icc η (1 - η) → χ t = 0) (hC₀ : 0 ≤ C₀) {p : ℕ} (hp : 2 ≤ p)
    (hker : ∀ (M L : ℕ), 1 ≤ M → (1 : ℝ) / η < L → ∀ (x : Fin (M * L)) (s : Fin L),
      x.val ≠ M * s.val → ‖openQuantumKernel L M χ x s‖ ≤
        C₀ * (M : ℝ) ^ p / ((cyclicModDist (M * L) x.val (M * s.val) : ℕ) : ℝ) ^ p)
    {m t Δ : ℕ} (hm : 1 ≤ m) (ht2 : 2 ≤ t) (htm : t ≤ m) (hΔ : 2 ≤ Δ)
    (hΔη : 2 * (Δ : ℝ) < η * ((M ^ (m - 1) : ℕ) : ℝ)) :
    let L := M ^ (m - 1); let e : Fin (M ^ m) ≃ Fin (M * L) := finCongr (pow_eq_mul_pow_pred hm)
    let Q := fun j ↦ finsetIndicatorMatrix ((topCantorNbhd M Ac m j Δ).map e.toEmbedding)
    ‖Q (t - 1) * openQuantumBaker M Ac χ L * (1 - Q t)‖ ≤
      2 * C₀ * (M : ℝ) ^ p / ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1) := by
  dsimp only; set L := M ^ (m - 1); have hL : 1 ≤ L := Nat.one_le_pow (m - 1) M (by omega)
  set e : Fin (M ^ m) ≃ Fin (M * L) := finCongr (pow_eq_mul_pow_pred hm)
  set S1 := (topCantorNbhd M Ac m (t - 1) Δ).map e.toEmbedding
  set S2 := (topCantorNbhd M Ac m t Δ).map e.toEmbedding
  set E := finsetIndicatorMatrix S1 * openQuantumBaker M Ac χ L * (1 - finsetIndicatorMatrix S2)
  set D := 2 * (Δ - 1) + 1; have hD2 : 2 ≤ D := by omega
  have h1_inv_η : (1 : ℝ) / η < L := by
    rw [div_lt_iff₀ hη0]; linarith [show (1 : ℝ) < 2 * Δ by exact_mod_cast (by omega : 1 < 2 * Δ)]
  let w : Fin (M * L) → Fin L → ℝ := fun x s ↦ if D ≤ cyclicModDist (M * L) x.val (M * s.val)
    then ((cyclicModDist (M * L) x.val (M * s.val) : ℝ) ^ p)⁻¹ else 0
  have hE_bound : ∀ (x : Fin (M * L)) (a : Fin M) (s : Fin L),
      ‖E x (finProdFinEquiv (a, s))‖ ≤ (Real.sqrt M)⁻¹ * (C₀ * (M : ℝ) ^ p) * w x s := by
    intro x a s
    rw [show E = finsetIndicatorMatrix S1 * (openQuantumBaker M Ac χ L * finsetIndicatorMatrix S2ᶜ)
      by simp only [E, Matrix.mul_assoc, finsetIndicatorMatrix_compl]]
    simp only [finsetIndicatorMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hcond : x ∈ S1 ∧ finProdFinEquiv (a, s) ∉ S2 ∧ a ∈ Ac ∧ χ ((s.val : ℝ) / L) ≠ 0
    · rcases hcond with ⟨hx, hy, ha, hχs⟩
      have hx_nb : e.symm x ∈ topCantorNbhd M Ac m (t - 1) Δ := by
        obtain ⟨x', hx', hxx'⟩ := Finset.mem_map.mp hx; simpa [← hxx'] using hx'
      have hy_nb : e.symm (finProdFinEquiv (a, s)) ∉ topCantorNbhd M Ac m t Δ := fun h ↦
        hy (Finset.mem_map.mpr ⟨_, h, by simp⟩)
      have hsep := separation_step hM Ac hη hm ht2 htm hΔη hx_nb hy_nb ha hχs
      have hexp : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (x.val : ℂ) / M)‖ =
          1 := by
        rw [show 2 * ↑Real.pi * Complex.I * (a.val : ℂ) * (x.val : ℂ) / M =
          ((2 * Real.pi * (a.val : ℝ) * x.val / M : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [hx, hy, Finset.mem_compl, not_false_eq_true, ↓reduceIte, mul_one, one_mul,
        openQuantumBaker_apply_prod (by omega) Ac χ hL]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, norm_mul, norm_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp, mul_one,
        Complex.norm_real, Real.norm_eq_abs]; dsimp only [w, D, L]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsep.2 h]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hχ.abs_le_one _) (by positivity))
        (hker M L (by omega) h1_inv_η x s hsep.1) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_one, div_eq_mul_inv]; ring)
    · rw [show (if x ∈ S1 then (1 : ℂ) else 0) * (openQuantumBaker M Ac χ L x
          (finProdFinEquiv (a, s)) * if finProdFinEquiv (a, s) ∈ S2ᶜ then 1 else 0) = 0 by
        by_cases hx : x ∈ S1
        · by_cases hy : finProdFinEquiv (a, s) ∈ S2; · simp [hx, hy]
          · simp only [hx, hy, Finset.mem_compl, not_false_eq_true, ↓reduceIte, mul_one, one_mul]
            rcases not_and_or.mp hcond with h | h; · exact absurd hx h
            rcases not_and_or.mp h with h | h; · exact (h hy).elim
            rcases not_and_or.mp h with ha | hχs
            · simp [openQuantumBaker_apply_prod (by omega) Ac χ hL, ha]
            · simp [openQuantumBaker_apply_prod (by omega) Ac χ hL, not_not.mp hχs]
        · simp [hx], norm_zero]; positivity
  set B0 := C₀ * (M : ℝ) ^ p * (2 * (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹)
  let f : Fin L → Fin (M * L) := fun s ↦ ⟨M * s.val, Nat.mul_lt_mul_of_pos_left s.isLt (by omega)⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Fin.ext (Nat.mul_left_cancel (by omega) (congrArg Fin.val h))
  have hrow : ∀ x, Matrix.rowL1Norm E x ≤ (M : ℝ) * (Real.sqrt M)⁻¹ * B0 := fun x ↦ by
    rw [Matrix.rowL1Norm_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (g := fun _ ↦ (Real.sqrt M)⁻¹ * B0) fun a _ ↦ ?_).trans_eq
      (by simp [mul_assoc])
    have hs2 : ∑ s : Fin L, w x s ≤ 2 * (((D - 1 : ℕ) : ℝ) ^ (p - 1))⁻¹ := by
      rw [show (∑ s : Fin L, w x s) = ∑ s : Fin L, if D ≤ cyclicModDist (M * L) (f s).val x.val
          then ((cyclicModDist (M * L) (f s).val x.val : ℝ) ^ p)⁻¹ else 0 from
        Finset.sum_congr rfl fun s _ ↦ by
          simp only [w, f, cyclicModDist_comm (M * L) x.val (M * s.val)]]
      exact sum_inv_pow_cyclicModDist_inj_le f hf_inj x.val D p x.isLt hD2 hp
    exact (((Finset.sum_le_sum fun s _ ↦ hE_bound x a s).trans_eq (Finset.mul_sum _ _ _).symm
      ).trans (mul_le_mul_of_nonneg_left hs2 (by positivity))).trans_eq (by dsimp only [B0]; ring)
  have hcol : ∀ y, Matrix.colL1Norm E y ≤ (Real.sqrt M)⁻¹ * B0 := fun y ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := finProdFinEquiv.surjective y; rw [Matrix.colL1Norm_def]
    exact (((Finset.sum_le_sum fun x _ ↦ hE_bound x a s).trans_eq (Finset.mul_sum _ _ _).symm
      ).trans <| mul_le_mul_of_nonneg_left (sum_inv_pow_cyclicModDist_inj_le id
        Function.injective_id (M * s.val) D p (Nat.mul_lt_mul_of_pos_left s.isLt (by omega)) hD2
        hp) (by positivity)).trans_eq (by dsimp only [B0]; ring)
  refine (Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 E (by positivity) (by positivity) hrow
    hcol).trans_eq ?_
  have hsq : ((M : ℝ) * (Real.sqrt M)⁻¹ * B0) * ((Real.sqrt M)⁻¹ * B0) = B0 ^ 2 := by
    have h1 : (M : ℝ) * (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹ = 1 := by
      rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg M),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    linear_combination B0 ^ 2 * h1
  rw [hsq, Real.sqrt_sq (by positivity)]; dsimp only [B0]; rw [show D - 1 = 2 * (Δ - 1) by omega]
  ring_nf

/-- Localization of `openQuantumBaker^k` onto `topCantorNbhd M Ac m k Δ` in position and
frequency coordinates for `3 ≤ M`, `1 ≤ k ≤ m`, and `2 ≤ Δ`. -/
theorem norm_openQuantumBaker_pow_sub_localized {M : ℕ} (hM : 3 ≤ M) (Ac : Finset (Fin M))
    {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (hm : 1 ≤ m), ∀ (k : ℕ), 1 ≤ k → k ≤ m → ∀ (Δ : ℕ), 2 ≤ Δ →
        (2 * (Δ : ℝ) < η * ((M ^ (m - 1) : ℕ) : ℝ)) →
        let e : Fin (M ^ m) ≃ Fin (M * M ^ (m - 1)) :=
          finCongr (by rw [← pow_succ', Nat.sub_add_cancel hm])
        let S := (topCantorNbhd M Ac m k Δ).map e.toEmbedding
        let B := openQuantumBaker M Ac χ (M ^ (m - 1))
        let P_x := finsetIndicatorMatrix S
        let P_ξ := (Matrix.unitaryDFT1D (M * M ^ (m - 1)))ᴴ * finsetIndicatorMatrix S *
          Matrix.unitaryDFT1D (M * M ^ (m - 1))
        ‖B ^ k - P_ξ * B ^ k * P_x‖ ≤
          2 * (k : ℝ) * C * (M : ℝ) ^ (p + 1 : ℕ) / ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1) := by
  obtain ⟨η, hη0, hη1, hη⟩ := exists_cutoff_margin hχ
  obtain ⟨C₀, hC₀, hker⟩ := norm_openQuantumKernel_le hχ hη0 hη1 hη hp
  refine ⟨η, hη0, hη1, 2 * C₀, by linarith, fun m hm k hk1 hkm Δ hΔ hΔη ↦ ?_⟩
  dsimp only; set L := M ^ (m - 1); have hL : 1 ≤ L := Nat.one_le_pow (m - 1) M (by omega)
  have : NeZero (M * L) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  set e : Fin (M ^ m) ≃ Fin (M * L) := finCongr (pow_eq_mul_pow_pred hm)
  set B := openQuantumBaker M Ac χ L; set F := Matrix.unitaryDFT1D (M * L)
  set Px : ℕ → Matrix (Fin (M * L)) (Fin (M * L)) ℂ := fun t ↦
    finsetIndicatorMatrix ((topCantorNbhd M Ac m t Δ).map e.toEmbedding)
  set Pξ : ℕ → Matrix (Fin (M * L)) (Fin (M * L)) ℂ := fun t ↦ Fᴴ * Px t * F
  have hB1 := norm_openQuantumBaker_le_one (by omega) Ac hχ.abs_le_one hL
  have hBpow : ∀ j : ℕ, ‖B ^ j‖ ≤ 1 := Nat.rec (by
    rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) fun j ih ↦ by
    rw [pow_succ]; exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul ih hB1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hconj : ∀ A : Matrix (Fin (M * L)) (Fin (M * L)) ℂ, ‖Fᴴ * A * F‖ ≤ ‖A‖ := fun A ↦ by
    have hFH : ‖Fᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitaryDFT1D_le_one _
    have h1 : ‖Fᴴ * A‖ ≤ ‖A‖ :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right hFH (norm_nonneg A)).trans_eq
        (one_mul _))
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul h1 (norm_unitaryDFT1D_le_one _)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  have hB_Q1 : B * Px 1 = B := by
    ext x y; obtain ⟨⟨a, s⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [Px, finsetIndicatorMatrix_def, Matrix.mul_diagonal]; by_cases ha : a ∈ Ac
    · have hm1 : finProdFinEquiv (a, s) ∈ (topCantorNbhd M Ac m 1 Δ).map e.toEmbedding :=
        Finset.mem_map.mpr ⟨_, prod_mem_topCantorNbhd_one (by omega) Ac hm Δ a ha s, Fin.ext rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, mul_one]
    · rw [show B = openQuantumBaker M Ac χ L from rfl, openQuantumBaker_apply_prod (by omega) Ac χ
        hL x a s, ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
  set ε : ℝ := 2 * C₀ * (M : ℝ) ^ p / ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1)
  have hε0 : 0 ≤ ε := by positivity
  have hR_pow : ∀ j, 1 ≤ j → j ≤ m → ‖B ^ j - B ^ j * Px j‖ ≤ ((j - 1 : ℕ) : ℝ) * ε := by
    intro j hj1 hjm; induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le hj1 with h1 | _
      · have hj0 : j = 0 := by omega
        subst hj0; simp [hB_Q1]
      · rw [show B ^ (j + 1) - B ^ (j + 1) * Px (j + 1) = (B ^ j - B ^ j * Px j) * B *
            (1 - Px (j + 1)) + B ^ j * (Px j * B * (1 - Px (j + 1))) by
          simp only [pow_succ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          abel_nf; simp [Matrix.mul_assoc]]
        have h1 : ‖(B ^ j - B ^ j * Px j) * B * (1 - Px (j + 1))‖ ≤ ((j - 1 : ℕ) : ℝ) * ε :=
          (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul (Matrix.l2_opNorm_mul _ _)
            (by rw [finsetIndicatorMatrix_compl]; exact norm_finsetIndicatorMatrix_le_one _)
            (norm_nonneg _) (by positivity)).trans <| (mul_le_mul_of_nonneg_right
            (mul_le_mul (ih (by omega) (by omega)) hB1 (norm_nonneg _) (by positivity))
            zero_le_one).trans_eq (by ring)
        have h2 : ‖B ^ j * (Px j * B * (1 - Px (j + 1)))‖ ≤ ε := (Matrix.l2_opNorm_mul _ _).trans <|
          (mul_le_mul (hBpow j) (norm_schur_localized_step hM Ac hχ hη0 hη hC₀ hp hker hm
            (by omega) hjm hΔ hΔη) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
          rw [show (j + 1 - 1 : ℕ) = (j - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring))
  have hconj_pow : ∀ j : ℕ, F * B ^ j * Fᴴ = (B ^ j)ᵀ := Nat.rec
    (by rw [pow_zero, Matrix.mul_one, Matrix.unitaryDFT1D_mul_conjTranspose, Matrix.transpose_one])
    fun j ih ↦ by
      calc F * B ^ (j + 1) * Fᴴ = F * (B ^ j * (Fᴴ * F * B)) * Fᴴ := by
            rw [pow_succ, Matrix.conjTranspose_mul_unitaryDFT1D, Matrix.one_mul]
        _ = (F * B ^ j * Fᴴ) * (F * B * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = (B ^ (j + 1))ᵀ := by
            rw [ih, dft_mul_openQuantumBaker_mul_dftH (by omega) Ac χ hL,
              ← openQuantumBaker_transpose, pow_succ', Matrix.transpose_mul]
  have hL_from_R : B ^ k - Pξ k * B ^ k = Fᴴ * (B ^ k - B ^ k * Px k)ᵀ * F := by
    have hPT : (Px k)ᵀ = Px k := by
      dsimp only [Px]; rw [finsetIndicatorMatrix_def, Matrix.diagonal_transpose]
    have hFPB : F * (Pξ k * B ^ k) * Fᴴ = Px k * (F * B ^ k * Fᴴ) := by
      rw [show F * (Pξ k * B ^ k) * Fᴴ = (F * Fᴴ) * Px k * (F * B ^ k * Fᴴ) by
          simp only [Pξ, Matrix.mul_assoc], Matrix.unitaryDFT1D_mul_conjTranspose, Matrix.one_mul]
    calc B ^ k - Pξ k * B ^ k = (Fᴴ * F) * (B ^ k - Pξ k * B ^ k) * (Fᴴ * F) := by
          rw [Matrix.conjTranspose_mul_unitaryDFT1D, Matrix.one_mul, Matrix.mul_one]
      _ = Fᴴ * (F * (B ^ k - Pξ k * B ^ k) * Fᴴ) * F := by simp only [Matrix.mul_assoc]
      _ = Fᴴ * (B ^ k - B ^ k * Px k)ᵀ * F := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hFPB, hconj_pow k, Matrix.transpose_sub,
            Matrix.transpose_mul, hPT]
  have hcomb : ‖B ^ k - Pξ k * B ^ k * Px k‖ ≤ 2 * (k : ℝ) * ε := by
    rw [show B ^ k - Pξ k * B ^ k * Px k = (B ^ k - Pξ k * B ^ k) + Pξ k * (B ^ k - B ^ k * Px k)
      by rw [Matrix.mul_sub, Matrix.mul_assoc]; abel]
    have h1 : ‖B ^ k - Pξ k * B ^ k‖ ≤ ((k - 1 : ℕ) : ℝ) * ε := by
      rw [hL_from_R]; exact (hconj _).trans ((l2_opNorm_transpose_le _).trans (hR_pow k hk1 hkm))
    have h2 : ‖Pξ k * (B ^ k - B ^ k * Px k)‖ ≤ ((k - 1 : ℕ) : ℝ) * ε :=
      (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul ((hconj (Px k)).trans
        (norm_finsetIndicatorMatrix_le_one _)) (hR_pow k hk1 hkm) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans ((add_le_add
      (mul_le_mul_of_nonneg_right hk_sub hε0)
      (mul_le_mul_of_nonneg_right hk_sub hε0)).trans_eq (by ring)))
  refine hcomb.trans ?_
  have hMp : (M : ℝ) ^ p ≤ (M : ℝ) ^ (p + 1 : ℕ) :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M)) (Nat.le_succ p)
  rw [show ε = 2 * C₀ * (M : ℝ) ^ p / ((2 * (Δ - 1) : ℕ) : ℝ) ^ (p - 1) from rfl, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc 2 * (k : ℝ) * (2 * C₀ * (M : ℝ) ^ p) = (2 * (k : ℝ) * (2 * C₀)) * (M : ℝ) ^ p := by ring
    _ ≤ (2 * (k : ℝ) * (2 * C₀)) * (M : ℝ) ^ (p + 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hMp (by positivity)
    _ = 2 * (k : ℝ) * (2 * C₀) * (M : ℝ) ^ (p + 1 : ℕ) := by ring
end CantorLocalization
end Fourier
