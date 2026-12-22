module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResolvent
public import TauCeti.Analysis.Matrix.Resolvent.Stability
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Uniform Bulk Entrywise Local Semicircle Law

This module proves the uniform bulk entrywise local semicircle law for asymptotic Wigner matrices
with subexponential entry tails, using the Schur-complement algebra, bulk stability operator, and
single-point fluctuation tail bounds from `BulkResolvent`:

* `abs_eigenvalue_le_card_mul_entry_bound`: deterministic `ℓ^∞` eigenvector bound
  `|λ_k(A)| ≤ N * M` when every entry satisfies `‖A i j‖ ≤ M`.
* `bulk_entrywise_local_semicircle_law_uniform`: for any fixed bulk energy `E ∈ (-2, 2)`,
  scale exponent `δ₀ ∈ (0, 1)`, error exponent `δ ∈ (0, δ₀ / 2)`, and polynomial tail exponent
  `D > 0`, there is a **uniform** threshold `N₀` depending ONLY on `(c₁, c₂, c₃, ϑ, B, E, δ₀, δ, D)`
  such that every asymptotic Wigner matrix `H` of size `N ≥ N₀` satisfies the entrywise local
  semicircle law simultaneously across the entire bulk spectral domain `bulkDomain E N δ₀`
  (and `‖H i j‖ ≤ 1`, hence `|λ_k(H)| ≤ N`) outside a measurable exceptional event `E_bad` of
  probability at most `N ^ (-D)`.
* `measureReal_exists_eigenvalue_ge_le`: immediate uniform high-probability spectral-radius tail
  bound `P(∃ k, N < |λ_k(H)|) ≤ N ^ (-D)`.
-/

open scoped Matrix ComplexOrder BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability

namespace ProbabilityTheory

/-! ### Section 1: Elementary scaling and Lipschitz helpers -/

private lemma div_mul_sqrt_eq {t N : ℝ} (hN : 0 < N) :
    (t / N) * Real.sqrt N = t / Real.sqrt N := by
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  rw [div_mul_eq_mul_div, div_eq_div_iff hN.ne' hsqN.ne', mul_assoc, Real.mul_self_sqrt hN.le]

private lemma mul_sqrt_four_mul_div_eq {t N η : ℝ} (hN : 0 < N) (hη : 0 < η) :
    (t / N) * Real.sqrt (4 * N / η) = 2 * (t / Real.sqrt (N * η)) := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_mul hN.le]
  have hsqN := (Real.sqrt_pos.mpr hN).ne'
  have hsqη := (Real.sqrt_pos.mpr hη).ne'
  field_simp [hN.ne', hsqN, hsqη]
  rw [Real.sq_sqrt hN.le]

private lemma variance_symm_of_hermitian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian) (i j : Fin N) :
    ∫ ω', ‖H ω' i j‖ ^ 2 ∂P = ∫ ω', ‖H ω' j i‖ ^ 2 ∂P := by
  refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
  dsimp only
  rw [show H ω' i j = star (H ω' j i) from by
    simpa [Complex.star_def] using ((hH ω').apply i j).symm]
  simp

private lemma norm_resolvent_sub_semicircle_lipschitz {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (i j : Fin N) :
    ‖((A - z • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) z else 0)) -
      ((A - w • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) w else 0))‖ ≤
      2 * ‖z - w‖ / (z.im * w.im) := by
  have hG : ‖(A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j‖ ≤ ‖z - w‖ / (z.im * w.im) := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm ((A - z • 1)⁻¹ - (A - w • 1)⁻¹) i j).trans
      (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter
        (by simpa using hz.ne') (by simpa using hw.ne'))
    simp only [Matrix.sub_apply, RCLike.im_eq_complex_im, abs_of_pos hz, abs_of_pos hw] at h1
    refine h1.trans_eq ?_
    field_simp [hz.ne', hw.ne']
  have hm : ‖(if i = j then resolventTransform (semicircleReal 0 1) z else 0) -
      (if i = j then resolventTransform (semicircleReal 0 1) w else 0)‖ ≤
      ‖z - w‖ / (z.im * w.im) := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 := norm_resolventTransform_sub_le (μ := semicircleReal 0 1) hz.ne' hw.ne'
      simpa [abs_of_pos hz, abs_of_pos hw, probReal_univ] using h1
    · simp only [hij, ↓reduceIte, sub_self, norm_zero]
      positivity
  have hrearr :
      ((A - z • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) z else 0)) -
      ((A - w • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) w else 0)) =
      ((A - z • 1)⁻¹ i j - (A - w • 1)⁻¹ i j) -
      ((if i = j then resolventTransform (semicircleReal 0 1) z else 0) -
       (if i = j then resolventTransform (semicircleReal 0 1) w else 0)) := by ring
  rw [hrearr]
  exact (norm_sub_le _ _).trans (by linarith [show ‖z - w‖ / (z.im * w.im) +
    ‖z - w‖ / (z.im * w.im) = 2 * ‖z - w‖ / (z.im * w.im) by ring])

private lemma rpow_ge_of_ge_rpow_inv {M α x : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hx : M ^ α⁻¹ ≤ x) : M ≤ x ^ α := by
  have h1 : (M ^ α⁻¹) ^ α ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hx hα.le
  rwa [← Real.rpow_mul hM.le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h1

/-! ### Section 2: Top-line entrywise bound at `Im z = 2` -/

/-- Direct contraction bound on the top line `Im z = 2`, requiring no bootstrap assumption. -/
private lemma top_line_entrywise_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {c₁ c₂ c₃ : ℝ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    {z : ℂ} (hre : |z.re| ≤ 2) (him : z.im = 2)
    (hN_c₃ : c₃ ≤ N) {t : ℝ} (ht : 1 ≤ t) {ω : Ω}
    (hgood : IsGoodFluctAt H P z t ω) (hsmall : t / Real.sqrt N ≤ 1 / 4) :
    ∀ i j : Fin N,
      ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      (4 + 6 * c₂ + c₃) * (t / Real.sqrt N) := by
  obtain ⟨hc₁, hc₁₂, hc₃_nn, hH_all, _, _, _, _, hS_row_sum, _, hS_hi⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  obtain ⟨hg1, hg2, hg3, hg4⟩ := (isGoodFluctAt_def H P z t ω).mp hgood
  have hH := hH_all ω
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hz_pos : 0 < z.im := by linarith
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ ω', ‖H ω' i j‖ ^ 2 ∂P
  have hS_symm (i j : Fin N) : S i j = S j i := variance_symm_of_hermitian hH_all i j
  have hS_nn (i j : Fin N) : 0 ≤ S i j := integral_nonneg fun _ ↦ sq_nonneg _
  set G := (H ω - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  have hG_le (i j : Fin N) : ‖G i j‖ ≤ 1 / 2 := by
    simpa [him] using hH.norm_inv_sub_smul_one_apply_le_inv_im hz_pos i j
  have hm_le : ‖m‖ ≤ 1 / 2 := by
    have h1 := norm_resolventTransform_le (μ := semicircleReal 0 1) (z := z) hz_pos.ne'
    simpa [him, probReal_univ] using h1
  have hR'_le (i : Fin N) (k l : {a : Fin N // a ≠ i}) :
      ‖(((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k l‖ ≤ 1 / 2 := by
    simpa [him] using (hH.submatrix Subtype.val).norm_inv_sub_smul_one_apply_le_inv_im hz_pos k l
  have hR''_le (i j : Fin N) (k l : {a : Fin N // a ≠ i ∧ a ≠ j}) :
      ‖(((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹ k l‖ ≤
        1 / 2 := by
    simpa [him] using (hH.submatrix Subtype.val).norm_inv_sub_smul_one_apply_le_inv_im hz_pos k l
  -- Helper bounds on the diagonal and off-diagonal quadratic fluctuations at Im z = 2
  have hdiag_quad (i : Fin N) :
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)‖ ≤
        t / Real.sqrt N := by
    intro R'
    refine (hg2 i).trans ?_
    have hsum_le : ∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2 ≤ N := by
      calc ∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2
          ≤ ∑ _k : {a : Fin N // a ≠ i}, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by nlinarith [hR'_le i k k, norm_nonneg (R' k k)]
        _ ≤ N := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity)).trans_eq
      (div_mul_sqrt_eq hN_pos)
  have hoff_quad (i : Fin N) :
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (H ω k.val i) * R' k l * H ω l.val i‖ ≤ t / Real.sqrt N := by
    intro R'
    refine (hg3 i).trans ?_
    have hsum_le : ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2 ≤ N := by
      calc ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2
          ≤ ∑ k : {a : Fin N // a ≠ i}, ∑ l : {a : Fin N // a ≠ i}, ‖R' k l‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ sq_nonneg _)
        _ = (R'.trace).im / 2 := by
            simpa [him] using (hH.submatrix Subtype.val).sum_sum_norm_inv_sub_smul_one_sq_eq
              hz_pos.ne'
        _ ≤ N := by
            have h1 : (R'.trace).im ≤ N := by
              calc (R'.trace).im ≤ ‖R'.trace‖ :=
                    (le_abs_self _).trans (Complex.abs_im_le_norm _)
                _ ≤ ∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ := norm_sum_le _ _
                _ ≤ ∑ _k : {a : Fin N // a ≠ i}, (1 : ℝ) :=
                    Finset.sum_le_sum fun k _ ↦ (hR'_le i k k).trans (by norm_num)
                _ ≤ N := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
            linarith
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity)).trans_eq
      (div_mul_sqrt_eq hN_pos)
  -- Lower bound 1/6 ≤ ‖G i i‖
  have hGii_ge (i : Fin N) : (1 / 6 : ℝ) ≤ ‖G i i‖ := by
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    have hinv := hH.inv_inv_sub_smul_one_apply_self (by simpa using hz_pos.ne') i
    have hS_term : ‖∑ k : {a : Fin N // a ≠ i}, (S k.val i : ℂ) * R' k k‖ ≤ 1 := by
      have hc₃_div : c₃ / N ≤ 1 := (div_le_one hN_pos).mpr hN_c₃
      calc ‖∑ k : {a : Fin N // a ≠ i}, (S k.val i : ℂ) * R' k k‖
          ≤ ∑ k : {a : Fin N // a ≠ i}, ‖(S k.val i : ℂ) * R' k k‖ := norm_sum_le _ _
        _ ≤ ∑ k : {a : Fin N // a ≠ i}, S i k.val * (1 / 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _), hS_symm]
              exact mul_le_mul_of_nonneg_left (hR'_le i k k) (hS_nn _ _)
        _ ≤ (∑ k : Fin N, S i k) * (1 / 2) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            rw [← Matrix.IsHermitian.sum_compl_add i (fun k ↦ S i k)]
            linarith [hS_nn i i]
        _ ≤ (1 + c₃ / N) * (1 / 2) := by linarith [(abs_le.mp (hS_row_sum i)).2]
        _ ≤ 1 := by linarith
    have hz_le : ‖z‖ ≤ 4 := by
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ |z.re| + |z.im| := (norm_add_le _ _).trans_eq
            (by simp [Complex.norm_real, Real.norm_eq_abs])
        _ ≤ 4 := by rw [abs_of_pos hz_pos, him]; linarith
    have hinv_le : ‖(G i i)⁻¹‖ ≤ 6 := by
      change ‖((H ω - z • 1)⁻¹ i i)⁻¹‖ ≤ 6
      rw [hinv, Matrix.minorResolvent_def, Matrix.IsHermitian.schur_quadForm_split (H ω) i R' S]
      linarith [norm_sub_le (H ω i i - z)
          ((∑ k : {a : Fin N // a ≠ i}, (S k.val i : ℂ) * R' k k) +
           (∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)) +
           (∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
             star (H ω k.val i) * R' k l * H ω l.val i)),
        norm_sub_le (H ω i i) z,
        norm_add_le
          ((∑ k : {a : Fin N // a ≠ i}, (S k.val i : ℂ) * R' k k) +
           (∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)))
          (∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
            star (H ω k.val i) * R' k l * H ω l.val i),
        norm_add_le
          (∑ k : {a : Fin N // a ≠ i}, (S k.val i : ℂ) * R' k k)
          (∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)),
        hg1 i i, hdiag_quad i, hoff_quad i]
    have hGii_pos : 0 < ‖G i i‖ := by
      have him_pos := hH.im_inv_sub_smul_one_apply_self_pos (by simpa using hz_pos) i
      exact norm_pos_iff.mpr fun h0 ↦ by simp [G, h0] at him_pos
    rw [norm_inv, inv_le_comm₀ hGii_pos (by norm_num)] at hinv_le
    linarith
  -- Off-diagonal bound at Im z = 2
  have hoff_diag (i j : Fin N) (hij : i ≠ j) : ‖G i j‖ ≤ 2 * (t / Real.sqrt N) := by
    let R'' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
    have h2 := hH.inv_sub_smul_one_apply_offDiag_two hz_pos.ne' hij
    have hbil : ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
        H ω i k.val * R'' k l * H ω l.val j‖ ≤ t / Real.sqrt N := by
      have hst : ∀ k : {a : Fin N // a ≠ i ∧ a ≠ j}, H ω i k.val = star (H ω k.val i) := fun k ↦ by
        simpa [Complex.star_def] using (hH.apply i k.val).symm
      simp_rw [hst]
      refine (hg4 i j hij).trans ?_
      have hsum_le : ∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
          ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2 ≤ N := by
        rw [(hH.submatrix Subtype.val).sum_sum_norm_inv_sub_smul_one_sq_eq hz_pos.ne', him]
        have h1 : (R''.trace).im ≤ N := by
          calc (R''.trace).im ≤ ‖R''.trace‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
            _ ≤ ∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k k‖ := norm_sum_le _ _
            _ ≤ ∑ _k : {a : Fin N // a ≠ i ∧ a ≠ j}, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ ↦ (hR''_le i j k k).trans (by norm_num)
            _ ≤ N := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
        linarith
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity)).trans_eq
        (div_mul_sqrt_eq hN_pos)
    change ‖(H ω - z • 1)⁻¹ i j‖ ≤ _
    rw [h2, norm_mul, norm_mul, norm_neg]
    have hdiff : ‖H ω i j - ∑ k, ∑ l, H ω i k.val * R'' k l * H ω l.val j‖ ≤
        2 * (t / Real.sqrt N) :=
      (norm_sub_le _ _).trans (add_le_add (hg1 i j) hbil |>.trans_eq (by ring))
    calc ‖G i i‖ * ‖(((H ω).submatrix Subtype.val Subtype.val :
            Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
            ⟨j, hij.symm⟩ ⟨j, hij.symm⟩‖ *
            ‖H ω i j - ∑ k, ∑ l, H ω i k.val * R'' k l * H ω l.val j‖
        ≤ (1 / 2) * (1 / 2) * (2 * (t / Real.sqrt N)) := by
          gcongr
          · exact hG_le i i
          · exact hR'_le i ⟨j, hij.symm⟩ ⟨j, hij.symm⟩
      _ ≤ 2 * (t / Real.sqrt N) := by linarith [div_nonneg (zero_le_one.trans ht) hsqN_pos.le]
  -- Diagonal bound at Im z = 2 via direct contraction
  set U : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖G i i - m‖
  have hU_ge (i : Fin N) : ‖G i i - m‖ ≤ U :=
    Finset.le_sup' (f := fun i : Fin N ↦ ‖G i i - m‖) (Finset.mem_univ i)
  have hU_nn : 0 ≤ U := (norm_nonneg _).trans (hU_ge 0)
  have hU_le : U ≤ (4 + 6 * c₂ + c₃) * (t / Real.sqrt N) := by
    have hall (i : Fin N) :
        ‖G i i - m‖ ≤ (1 / 2) * U + (1 / 4) * ((4 + 6 * c₂ + c₃) * (t / Real.sqrt N)) := by
      let R' := (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
      have hGii_ne : G i i ≠ 0 := norm_pos_iff.mp (by linarith [hGii_ge i])
      have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz_pos
      have hdiff_inv : G i i - m = G i i * m * (m⁻¹ - (G i i)⁻¹) := by field_simp [hGii_ne, hm_ne]
      have herr_eq := hH.diag_schur_inv_diff_eq hz_pos S hS_symm i
      have hSu : ‖∑ k : Fin N, (S i k : ℂ) * (G k k - m)‖ ≤ 2 * U := by
        have hc₃_div : c₃ / N ≤ 1 := (div_le_one hN_pos).mpr hN_c₃
        calc ‖∑ k : Fin N, (S i k : ℂ) * (G k k - m)‖
            ≤ ∑ k : Fin N, ‖(S i k : ℂ) * (G k k - m)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin N, S i k * U := Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _)]
              exact mul_le_mul_of_nonneg_left (hU_ge k) (hS_nn _ _)
          _ = (∑ k : Fin N, S i k) * U := (Finset.sum_mul _ _ _).symm
          _ ≤ (1 + c₃ / N) * U :=
              mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hS_row_sum i)).2]) hU_nn
          _ ≤ 2 * U := by nlinarith
      have h1_le_t : (1 : ℝ) / N ≤ t / Real.sqrt N := by
        have hsq : Real.sqrt N ≤ N := by
          have h1 : (1 : ℝ) ≤ Real.sqrt N :=
            Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos N)
          nlinarith [Real.sq_sqrt hN_pos.le]
        calc (1 : ℝ) / N ≤ 1 / Real.sqrt N := one_div_le_one_div_of_le hsqN_pos hsq
          _ ≤ t / Real.sqrt N := div_le_div_of_nonneg_right ht hsqN_pos.le
      have hmd : ‖m * ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ)‖ ≤ c₃ * (t / Real.sqrt N) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖m‖ * |∑ k : Fin N, S i k - 1| ≤ 1 * (c₃ / N) :=
              mul_le_mul (hm_le.trans (by norm_num)) (hS_row_sum i) (abs_nonneg _) zero_le_one
          _ = c₃ * (1 / N) := by ring
          _ ≤ c₃ * (t / Real.sqrt N) := mul_le_mul_of_nonneg_left h1_le_t hc₃_nn
      have hSii : ‖(S i i : ℂ) * G i i‖ ≤ c₂ * (t / Real.sqrt N) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _)]
        calc S i i * ‖G i i‖ ≤ (c₂ / N) * 1 :=
              mul_le_mul (hS_hi i i) ((hG_le i i).trans (by norm_num)) (norm_nonneg _)
                (by positivity)
          _ = c₂ * (1 / N) := by ring
          _ ≤ c₂ * (t / Real.sqrt N) := mul_le_mul_of_nonneg_left h1_le_t hc₂_pos.le
      have hward_err : ‖∑ k : {a : Fin N // a ≠ i},
          (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖ ≤ 3 * c₂ * (t / Real.sqrt N) := by
        calc ‖∑ k : {a : Fin N // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖
            ≤ ∑ k : {a : Fin N // a ≠ i}, ‖(S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : {a : Fin N // a ≠ i}, (c₂ / N) * (6 * ‖G k.val i * G i k.val‖) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _)]
                refine mul_le_mul (hS_hi i k.val) ?_ (by positivity) (by positivity)
                rw [div_le_iff₀ (by linarith [hGii_ge i])]
                nlinarith [hGii_ge i, norm_nonneg (G k.val i * G i k.val)]
          _ = (6 * c₂ / N) * ∑ k : {a : Fin N // a ≠ i}, ‖G k.val i * G i k.val‖ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ (6 * c₂ / N) * ((G i i).im / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [him] using hH.sum_norm_inv_sub_smul_one_apply_mul_le hz_pos i
          _ ≤ (6 * c₂ / N) * (1 / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have him_le : (G i i).im ≤ 1 :=
                ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
                  ((hG_le i i).trans (by norm_num))
              linarith
          _ = 3 * c₂ * (1 / N) := by ring
          _ ≤ 3 * c₂ * (t / Real.sqrt N) := mul_le_mul_of_nonneg_left h1_le_t (by positivity)
      have htot : ‖m⁻¹ - (G i i)⁻¹‖ ≤ 2 * U + (4 + 6 * c₂ + c₃) * (t / Real.sqrt N) := by
        rw [herr_eq]
        set a1 := ∑ k : Fin N, (S i k : ℂ) * (G k k - m)
        set a2 := m * ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ)
        set a3 := (S i i : ℂ) * G i i
        set a4 := H ω i i
        set a5 := ∑ k : {a : Fin N // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)
        set a6 := ∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)
        set a7 := ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
          star (H ω k.val i) * R' k l * H ω l.val i
        have htri : ‖a1 + a2 - a3 - a4 - a5 + a6 + a7‖ ≤
            ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
          linarith [norm_add_le (a1 + a2 - a3 - a4 - a5 + a6) a7,
            norm_add_le (a1 + a2 - a3 - a4 - a5) a6,
            norm_sub_le (a1 + a2 - a3 - a4) a5,
            norm_sub_le (a1 + a2 - a3) a4,
            norm_sub_le (a1 + a2) a3,
            norm_add_le a1 a2]
        have htr := hg1 i i
        have hdq := hdiag_quad i
        have hoq := hoff_quad i
        nlinarith [div_nonneg (zero_le_one.trans ht) hsqN_pos.le]
      rw [hdiff_inv, norm_mul, norm_mul]
      calc ‖G i i‖ * ‖m‖ * ‖m⁻¹ - (G i i)⁻¹‖
          ≤ (1 / 2) * (1 / 2) * (2 * U + (4 + 6 * c₂ + c₃) * (t / Real.sqrt N)) :=
            mul_le_mul (mul_le_mul (hG_le i i) hm_le (norm_nonneg _) (by norm_num)) htot
              (norm_nonneg _) (by norm_num)
        _ = (1 / 2) * U + (1 / 4) * ((4 + 6 * c₂ + c₃) * (t / Real.sqrt N)) := by ring
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖G i i - m‖)
    linarith [hall i₀, hi₀]
  intro i j
  by_cases hij : i = j
  · subst hij; simpa using (hU_ge i).trans hU_le
  · simp only [hij, ↓reduceIte, sub_zero]
    exact (hoff_diag i j hij).trans (by
      have : 0 ≤ t / Real.sqrt N := div_nonneg (zero_le_one.trans ht) hsqN_pos.le
      nlinarith)

/-! ### Section 3: Deterministic self-improving bootstrap step -/

/-- Self-improving deterministic bootstrap step at any `z` with `|Re z| ≤ 2 - κ` and
`N⁻¹ ≤ Im z ≤ 2`: if `Λ(z) ≤ c_boot` and `IsGoodFluctAt H P z t ω`, then
`Λ(z) ≤ C_boot * t / √(N * Im z)`. -/
private lemma bulk_bootstrap_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {c₁ c₂ c₃ κ : ℝ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {z : ℂ} (hre : |z.re| ≤ 2 - κ) (him_pos : 0 < z.im) (him_le : z.im ≤ 2)
    (hNη : 1 ≤ (N : ℝ) * z.im)
    (hN1 : 2 * (c₃ + 2 * min c₁ (1 / 2)) / min c₁ (1 / 2) ≤ N)
    (hN2 : 2 * ((2 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * κ))) * c₃ ≤ N)
    {t : ℝ} (ht : 1 ≤ t) {ω : Ω} (hgood : IsGoodFluctAt H P z t ω) :
    let c₀ := min c₁ (1 / 2)
    let K_S := (4 / c₀) * (1 + 10 / Real.sqrt (3 * κ))
    let c_boot := min (1 / 10 : ℝ) (1 / (20 * K_S))
    let C_boot := max 25 (2 * K_S * (2 * c₃ + 44 * c₂ + 10))
    (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ c_boot) →
    ∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      C_boot * (t / Real.sqrt ((N : ℝ) * z.im)) := by
  intro c₀ K_S c_boot C_boot hboot
  obtain ⟨hc₁, hc₁₂, hc₃_nn, hH_all, _, _, _, _, hS_row, hS_lo, hS_hi⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  obtain ⟨hg1, hg2, hg3, hg4⟩ := (isGoodFluctAt_def H P z t ω).mp hgood
  have hH := hH_all ω
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hKS_pos : 0 < K_S := by
    have : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hcb_le_10 : c_boot ≤ 1 / 10 := min_le_left _ _
  have hcb_le_KS : c_boot ≤ 1 / (20 * K_S) := min_le_right _ _
  have hcb_pos : 0 < c_boot := lt_min (by norm_num) (by positivity)
  set G := (H ω - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt : ‖m‖ < 1 := norm_resolventTransform_semicircleReal_zero_one_lt_one him_pos
  have hm_ge : (1 / 5 : ℝ) ≤ ‖m‖ :=
    bulk_norm_resolventTransform_ge (hre.trans (by linarith)) him_pos him_le
  have hm_ne : m ≠ 0 := norm_pos_iff.mp (by linarith)
  have hGii_le (i : Fin N) : ‖G i i‖ ≤ 2 := by
    have h1 := hboot i i; simp only [↓reduceIte] at h1
    have htri := norm_sub_norm_le (G i i) m
    linarith
  have hGii_ge (i : Fin N) : (1 / 10 : ℝ) ≤ ‖G i i‖ := by
    have h1 := hboot i i; simp only [↓reduceIte] at h1
    have htri := norm_sub_norm_le m (G i i)
    rw [norm_sub_rev] at htri
    linarith
  have hGii_ne (i : Fin N) : G i i ≠ 0 := norm_pos_iff.mp (by linarith [hGii_ge i])
  have hR'kk_le (i : Fin N) (k : {a : Fin N // a ≠ i}) :
      ‖(((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k k‖ ≤ 3 := by
    have hsub := hH.inv_sub_smul_one_apply_sub_minor_eq him_pos.ne' i k k
    have h1 : (((H ω).submatrix Subtype.val Subtype.val :
        Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹ k k =
        G k.val k.val - G k.val i * G i k.val / G i i := by
      linear_combination -hsub
    rw [h1]
    have hki : ‖G k.val i‖ ≤ 1 / 10 := by
      have := hboot k.val i; simp only [k.property, ↓reduceIte, sub_zero] at this; linarith
    have hik : ‖G i k.val‖ ≤ 1 / 10 := by
      have := hboot i k.val; simp only [k.property.symm, ↓reduceIte, sub_zero] at this; linarith
    have hdiv : ‖G k.val i * G i k.val / G i i‖ ≤ 1 := by
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith [hGii_ge i])]
      nlinarith [hGii_ge i, norm_nonneg (G k.val i), norm_nonneg (G i k.val)]
    exact (norm_sub_le _ _).trans (by linarith [hGii_le k.val])
  have hTr_G_le : ‖G.trace‖ ≤ 2 * N := by
    calc ‖G.trace‖ ≤ ∑ i : Fin N, ‖G i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hGii_le i
      _ = 2 * N := by simp [mul_comm]
  have hinv_η_le : (z.im)⁻¹ ≤ N := by
    rw [inv_le_comm₀ him_pos hN_pos]
    exact (inv_le_iff_one_le_mul₀' hN_pos).mpr hNη
  have hsq_N_le : (1 : ℝ) / Real.sqrt N ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
    rw [Real.sqrt_mul hN_pos.le, div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos)
      (mul_pos (Real.sqrt_pos.mpr hN_pos) (Real.sqrt_pos.mpr him_pos))]
    have hsq2 : Real.sqrt z.im ≤ 2 :=
      (Real.sqrt_le_sqrt him_le).trans (by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num))
    nlinarith [Real.sqrt_pos.mpr hN_pos]
  have ht_sq_le : t / Real.sqrt N ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    have hmul := mul_le_mul_of_nonneg_left hsq_N_le (zero_le_one.trans ht)
    linarith [show t * (1 / Real.sqrt N) = t / Real.sqrt N by ring,
      show t * (2 / Real.sqrt ((N : ℝ) * z.im)) = 2 * (t / Real.sqrt ((N : ℝ) * z.im)) by ring]
  have h1_Nη_le : (1 : ℝ) / ((N : ℝ) * z.im) ≤ t / Real.sqrt ((N : ℝ) * z.im) := by
    have hsq_le : Real.sqrt ((N : ℝ) * z.im) ≤ (N : ℝ) * z.im := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) * z.im) := Real.one_le_sqrt.mpr hNη
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) * z.im)]
    calc (1 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / Real.sqrt ((N : ℝ) * z.im) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq_le
      _ ≤ t / Real.sqrt ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_right ht (Real.sqrt_pos.mpr (by positivity)).le
  have h1_N_le : (1 : ℝ) / N ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    have h1 : (1 : ℝ) / N ≤ 2 * (1 / ((N : ℝ) * z.im)) := by
      rw [mul_one_div, div_le_div_iff₀ hN_pos (by positivity)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h1_Nη_le (by norm_num))
  -- Off-diagonal bound via two-index Schur + Ward identity on R''
  have hoff_diag (i j : Fin N) (hij : i ≠ j) :
      ‖G i j‖ ≤ 25 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    let R'' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i ∧ a ≠ j} {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1)⁻¹
    have h2 := hH.inv_sub_smul_one_apply_offDiag_two him_pos.ne' hij
    have hTr_R'' : (R''.trace).im ≤ 4 * N := by
      let j' : {a : Fin N // a ≠ i} := ⟨j, hij.symm⟩
      let A' : Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ :=
        (H ω).submatrix Subtype.val Subtype.val
      have hA' : A'.IsHermitian := hH.submatrix Subtype.val
      have htr1 := hH.norm_trace_inv_sub_smul_one_sub_minor_le him_pos i
      have htr2 := hA'.norm_trace_inv_sub_smul_one_sub_minor_le him_pos j'
      let e : {a : {a : Fin N // a ≠ i} // a ≠ j'} ≃ {a : Fin N // a ≠ i ∧ a ≠ j} :=
        { toFun := fun k ↦ ⟨k.val.val, k.val.property, fun h ↦ k.property (Subtype.ext h)⟩
          invFun := fun k ↦ ⟨⟨k.val, k.property.1⟩, fun h ↦ k.property.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have htr_eq : (((A'.submatrix Subtype.val Subtype.val :
          Matrix {a : {a : Fin N // a ≠ i} // a ≠ j'}
            {a : {a : Fin N // a ≠ i} // a ≠ j'} ℂ) - z • 1)⁻¹).trace = R''.trace := by
        have hmat : (A'.submatrix Subtype.val Subtype.val :
            Matrix {a : {a : Fin N // a ≠ i} // a ≠ j'}
              {a : {a : Fin N // a ≠ i} // a ≠ j'} ℂ) - z • 1 =
            (((H ω).submatrix Subtype.val Subtype.val :
              Matrix {a : Fin N // a ≠ i ∧ a ≠ j}
                {a : Fin N // a ≠ i ∧ a ≠ j} ℂ) - z • 1).submatrix e e := by
          ext a b; simp [A', e, Matrix.one_apply, Subtype.ext_iff]
        rw [hmat, Matrix.inv_submatrix_equiv]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [htr_eq] at htr2
      have hdiff : ‖G.trace - R''.trace‖ ≤ 2 * (z.im)⁻¹ := by
        have htri := norm_add_le (G.trace - (A' - z • 1)⁻¹.trace)
          ((A' - z • 1)⁻¹.trace - R''.trace)
        rw [sub_add_sub_cancel] at htri
        linarith
      have hnorm_R'' : ‖R''.trace‖ ≤ 4 * N := by
        have htri := norm_sub_norm_le R''.trace G.trace
        rw [norm_sub_rev] at htri
        linarith
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hnorm_R''
    have hbil : ‖∑ k : {a : Fin N // a ≠ i ∧ a ≠ j}, ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j},
        H ω i k.val * R'' k l * H ω l.val j‖ ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      have hst : ∀ k : {a : Fin N // a ≠ i ∧ a ≠ j}, H ω i k.val = star (H ω k.val i) := fun k ↦ by
        simpa [Complex.star_def] using (hH.apply i k.val).symm
      simp_rw [hst]
      refine (hg4 i j hij).trans ?_
      have hward : ∑ k : {a : Fin N // a ≠ i ∧ a ≠ j},
          ∑ l : {a : Fin N // a ≠ i ∧ a ≠ j}, ‖R'' k l‖ ^ 2 ≤ 4 * N / z.im := by
        rw [(hH.submatrix Subtype.val).sum_sum_norm_inv_sub_smul_one_sq_eq him_pos.ne']
        exact div_le_div_of_nonneg_right hTr_R'' him_pos.le
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hward) (by positivity)).trans_eq
        (mul_sqrt_four_mul_div_eq hN_pos him_pos)
    have hHij : ‖H ω i j‖ ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := (hg1 i j).trans ht_sq_le
    change ‖(H ω - z • 1)⁻¹ i j‖ ≤ _
    rw [h2, norm_mul, norm_mul, norm_neg]
    calc ‖G i i‖ * ‖(((H ω).submatrix Subtype.val Subtype.val :
            Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
            ⟨j, hij.symm⟩ ⟨j, hij.symm⟩‖ *
            ‖H ω i j - ∑ k, ∑ l, H ω i k.val * R'' k l * H ω l.val j‖
        ≤ 2 * 3 * (2 * (t / Real.sqrt ((N : ℝ) * z.im)) +
            2 * (t / Real.sqrt ((N : ℝ) * z.im))) := by
          gcongr
          · exact hGii_le i
          · exact hR'kk_le i ⟨j, hij.symm⟩
          · exact (norm_sub_le _ _).trans (add_le_add hHij hbil)
      _ ≤ 25 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
          linarith [div_nonneg (zero_le_one.trans ht) (Real.sqrt_nonneg ((N : ℝ) * z.im))]
  -- Diagonal bound via bulk_selfConsistent_stability_bound
  let S : Fin N → Fin N → ℝ := fun i j ↦ ∫ ω', ‖H ω' i j‖ ^ 2 ∂P
  have hS_nn (i j : Fin N) : 0 ≤ S i j := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_symm (i j : Fin N) : S i j = S j i := variance_symm_of_hermitian hH_all i j
  let u : Fin N → ℂ := fun i ↦ G i i - m
  set U : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖u i‖
  have hU_ge (i : Fin N) : ‖u i‖ ≤ U :=
    Finset.le_sup' (f := fun i : Fin N ↦ ‖u i‖) (Finset.mem_univ i)
  have hU_le_cb : U ≤ c_boot := Finset.sup'_le _ _ fun i _ ↦ by simpa [u] using hboot i i
  have hstab := bulk_selfConsistent_stability_bound hc₁ hκ_pos hκ_le hS_nn hS_lo hS_row
    hre him_pos him_le hN1 hN2 u
  have hrow_res (i : Fin N) :
      ‖u i - m ^ 2 * ∑ k : Fin N, (S i k : ℂ) * u k‖ ≤
        10 * c_boot * U + (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    let R' := (((H ω).submatrix Subtype.val Subtype.val :
      Matrix {a : Fin N // a ≠ i} {a : Fin N // a ≠ i} ℂ) - z • 1)⁻¹
    have hlin_id : u i - m ^ 2 * ∑ k : Fin N, (S i k : ℂ) * u k =
        u i ^ 2 / G i i + m ^ 2 * (m * ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ) -
          (S i i : ℂ) * G i i - H ω i i -
          (∑ k : {a : Fin N // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)) +
          (∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)) +
          (∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
            star (H ω k.val i) * R' k l * H ω l.val i)) := by
      have halg : u i = u i ^ 2 / G i i + m ^ 2 * (m⁻¹ - (G i i)⁻¹) := by
        dsimp only [u]; field_simp [hGii_ne i, hm_ne]; ring
      have hmin_eq := hH.diag_schur_inv_diff_eq him_pos S hS_symm i
      rw [hmin_eq] at halg
      linear_combination halg
    have hquad_u : ‖u i ^ 2 / G i i‖ ≤ 10 * c_boot * U := by
      rw [norm_div, norm_pow, div_le_iff₀ (by linarith [hGii_ge i])]
      have h1 : ‖u i‖ ^ 2 ≤ c_boot * U := by
        rw [sq]
        exact mul_le_mul ((hU_ge i).trans hU_le_cb) (hU_ge i) (norm_nonneg _) hcb_pos.le
      nlinarith [hGii_ge i, mul_nonneg hcb_pos.le (norm_nonneg (u i))]
    have hmd : ‖m * ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ)‖ ≤
        2 * c₃ * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖m‖ * |∑ k : Fin N, S i k - 1| ≤ 1 * (c₃ / N) :=
            mul_le_mul hm_lt.le (hS_row i) (abs_nonneg _) zero_le_one
        _ = c₃ * (1 / N) := by ring
        _ ≤ c₃ * (2 * (t / Real.sqrt ((N : ℝ) * z.im))) := mul_le_mul_of_nonneg_left h1_N_le hc₃_nn
        _ = 2 * c₃ * (t / Real.sqrt ((N : ℝ) * z.im)) := by ring
    have hSii : ‖(S i i : ℂ) * G i i‖ ≤ 4 * c₂ * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _)]
      calc S i i * ‖G i i‖ ≤ (c₂ / N) * 2 :=
            mul_le_mul (hS_hi i i) (hGii_le i) (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * (1 / N) := by ring
        _ ≤ 2 * c₂ * (2 * (t / Real.sqrt ((N : ℝ) * z.im))) :=
            mul_le_mul_of_nonneg_left h1_N_le (by positivity)
        _ = 4 * c₂ * (t / Real.sqrt ((N : ℝ) * z.im)) := by ring
    have hHii : ‖H ω i i‖ ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := (hg1 i i).trans ht_sq_le
    have hward_err : ‖∑ k : {a : Fin N // a ≠ i},
        (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖ ≤
        40 * c₂ * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      calc ‖∑ k : {a : Fin N // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖
          ≤ ∑ k : {a : Fin N // a ≠ i}, ‖(S i k.val : ℂ) * (G k.val i * G i k.val / G i i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : {a : Fin N // a ≠ i}, (c₂ / N) * (10 * ‖G k.val i * G i k.val‖) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hS_nn _ _)]
              refine mul_le_mul (hS_hi i k.val) ?_ (by positivity) (by positivity)
              rw [div_le_iff₀ (by linarith [hGii_ge i])]
              nlinarith [hGii_ge i, norm_nonneg (G k.val i * G i k.val)]
        _ = (10 * c₂ / N) * ∑ k : {a : Fin N // a ≠ i}, ‖G k.val i * G i k.val‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (10 * c₂ / N) * ((G i i).im / z.im) :=
            mul_le_mul_of_nonneg_left
              (hH.sum_norm_inv_sub_smul_one_apply_mul_le him_pos i) (by positivity)
        _ ≤ (10 * c₂ / N) * (2 / z.im) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ?_ him_pos.le) (by positivity)
            exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hGii_le i)
        _ = 20 * c₂ * (1 / ((N : ℝ) * z.im)) := by ring
        _ ≤ 40 * c₂ * (t / Real.sqrt ((N : ℝ) * z.im)) := by
            have h1 := mul_le_mul_of_nonneg_left h1_Nη_le (by positivity : (0 : ℝ) ≤ 20 * c₂)
            have hnn : 0 ≤ c₂ * (t / Real.sqrt ((N : ℝ) * z.im)) :=
              mul_nonneg hc₂_pos.le (div_nonneg (zero_le_one.trans ht) (Real.sqrt_nonneg _))
            linarith
    have hdiag_quad : ‖∑ k : {a : Fin N // a ≠ i}, R' k k *
        ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)‖ ≤ 6 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      refine (hg2 i).trans ?_
      have hsum_le : ∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2 ≤ 9 * N := by
        calc ∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2
            ≤ ∑ _k : {a : Fin N // a ≠ i}, (9 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
                exact pow_le_pow_left₀ (norm_nonneg _) (hR'kk_le i k) 2
          _ ≤ 9 * N := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin N)
      calc (t / N) * Real.sqrt (∑ k : {a : Fin N // a ≠ i}, ‖R' k k‖ ^ 2)
          ≤ (t / N) * Real.sqrt (9 * N) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity)
        _ = 3 * (t / Real.sqrt N) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
              show Real.sqrt (9 : ℝ) = 3 by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              mul_left_comm, div_mul_sqrt_eq hN_pos]
        _ ≤ 6 * (t / Real.sqrt ((N : ℝ) * z.im)) := by linarith
    have hoff_quad : ‖∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (H ω k.val i) * R' k l * H ω l.val i‖ ≤ 2 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      refine (hg3 i).trans ?_
      have hTr_R' : (R'.trace).im ≤ 4 * N := by
        have htr1 := hH.norm_trace_inv_sub_smul_one_sub_minor_le him_pos i
        have hnorm_R' : ‖R'.trace‖ ≤ 3 * N := by
          have htri := norm_sub_norm_le R'.trace G.trace
          rw [norm_sub_rev] at htri
          linarith
        exact (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hnorm_R').trans
          (by linarith)
      have hward : ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2 ≤
          4 * N / z.im := by
        calc ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k, ‖R' k l‖ ^ 2
            ≤ ∑ k : {a : Fin N // a ≠ i}, ∑ l : {a : Fin N // a ≠ i}, ‖R' k l‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ ↦ sq_nonneg _)
          _ = (R'.trace).im / z.im :=
              (hH.submatrix Subtype.val).sum_sum_norm_inv_sub_smul_one_sq_eq him_pos.ne'
          _ ≤ 4 * N / z.im := div_le_div_of_nonneg_right hTr_R' him_pos.le
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hward) (by positivity)).trans_eq
        (mul_sqrt_four_mul_div_eq hN_pos him_pos)
    rw [hlin_id]
    have hm2_le : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg m) hm_lt.le
    set b1 := m * ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ)
    set b2 := (S i i : ℂ) * G i i
    set b3 := H ω i i
    set b4 := ∑ k : {a : Fin N // a ≠ i}, (S i k.val : ℂ) * (G k.val i * G i k.val / G i i)
    set b5 := ∑ k : {a : Fin N // a ≠ i}, R' k k * ((‖H ω k.val i‖ ^ 2 - S k.val i : ℝ) : ℂ)
    set b6 := ∑ k : {a : Fin N // a ≠ i}, ∑ l ∈ Finset.univ.erase k,
      star (H ω k.val i) * R' k l * H ω l.val i
    have htri_b : ‖b1 - b2 - b3 - b4 + b5 + b6‖ ≤
        (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      linarith [norm_add_le (b1 - b2 - b3 - b4 + b5) b6,
        norm_add_le (b1 - b2 - b3 - b4) b5,
        norm_sub_le (b1 - b2 - b3) b4,
        norm_sub_le (b1 - b2) b3,
        norm_sub_le b1 b2]
    have hm2_mul : ‖m ^ 2 * (b1 - b2 - b3 - b4 + b5 + b6)‖ ≤
        (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      rw [norm_mul]
      calc ‖m ^ 2‖ * ‖b1 - b2 - b3 - b4 + b5 + b6‖
          ≤ 1 * ((2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im))) :=
            mul_le_mul hm2_le htri_b (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact (norm_add_le _ _).trans (add_le_add hquad_u hm2_mul)
  have hsup_res : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦
        ‖u j - m ^ 2 * ∑ k : Fin N, (S j k : ℂ) * u k‖) ≤
      10 * c_boot * U + (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im)) :=
    Finset.sup'_le _ _ fun j _ ↦ hrow_res j
  have hU_self : U ≤ K_S * (10 * c_boot * U +
      (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im))) := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact (hstab i).trans (mul_le_mul_of_nonneg_left hsup_res hKS_pos.le)
  have hhalf : K_S * (10 * c_boot) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcb_le_KS (by positivity : (0 : ℝ) ≤ 10 * K_S)
    have h2 : 10 * K_S * (1 / (20 * K_S)) = 1 / 2 := by field_simp [hKS_pos.ne']; ring
    linarith
  have hU_nn : 0 ≤ U := (norm_nonneg _).trans (hU_ge 0)
  have hU_le : U ≤ 2 * K_S * (2 * c₃ + 44 * c₂ + 10) * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    have h1 : K_S * (10 * c_boot * U) ≤ (1 / 2) * U := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hhalf hU_nn
    linarith
  intro i j
  have hpos_scale : 0 ≤ t / Real.sqrt ((N : ℝ) * z.im) :=
    div_nonneg (zero_le_one.trans ht) (Real.sqrt_nonneg _)
  by_cases hij : i = j
  · subst hij
    simpa [u] using ((hU_ge i).trans hU_le).trans
      (mul_le_mul_of_nonneg_right (le_max_right 25 _) hpos_scale)
  · simp only [hij, ↓reduceIte, sub_zero]
    exact (hoff_diag i j hij).trans (mul_le_mul_of_nonneg_right (le_max_left 25 _) hpos_scale)

/-! ### Section 4: Public uniform bulk local semicircle law and spectral-radius tail bound -/

public section

/-- Deterministic `ℓ^∞` eigenvector bound: if every entry of a Hermitian matrix `A` has norm at
most `M`, then every eigenvalue of `A` satisfies `|λ_k| ≤ N * M`. -/
theorem abs_eigenvalue_le_card_mul_entry_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : ∀ i j : Fin N, ‖A i j‖ ≤ M) (k : Fin N) :
    |hA.eigenvalues k| ≤ (N : ℝ) * M := by
  rw [Matrix.IsHermitian.eigenvalues]
  simpa only [Fintype.card_fin] using
    hA.abs_eigenvalues₀_le_of_entry_le hM ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k)

end

/-- Deterministic vertical bootstrap + Lipschitz grid interpolation across `bulkDomain E N δ₀`. -/
private lemma bulk_grid_bootstrap_and_interp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {c₁ c₂ c₃ E δ₀ δ : ℝ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1) (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ / 2)
    (hN_c₃ : c₃ ≤ N)
    (hN1 : 2 * (c₃ + 2 * min c₁ (1 / 2)) / min c₁ (1 / 2) ≤ N)
    (hN2 : 2 * ((2 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))) * c₃ ≤ N)
    (hN_cb : 4 / min (1 / 10 : ℝ)
      (1 / (20 * ((4 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))))) ≤ N)
    (ht_small : (N : ℝ) ^ (δ / 2) / Real.sqrt N ≤ 1 / 4)
    (htop_le_cb : (4 + 6 * c₂ + c₃) * ((N : ℝ) ^ (δ / 2) / Real.sqrt N) ≤
      min (1 / 10 : ℝ)
        (1 / (20 * ((4 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))))))
    (hN_step : 2 * max 25 (2 * ((4 / min c₁ (1 / 2)) *
        (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))) * (2 * c₃ + 44 * c₂ + 10)) /
      min (1 / 10 : ℝ)
        (1 / (20 * ((4 / min c₁ (1 / 2)) * (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))))) ≤
      (N : ℝ) ^ ((δ₀ - δ) / 2))
    (hN_final : max 25 (2 * ((4 / min c₁ (1 / 2)) *
        (1 + 10 / Real.sqrt (3 * ((2 - |E|) / 2)))) * (2 * c₃ + 44 * c₂ + 10)) + 8 ≤
      (N : ℝ) ^ (δ / 2))
    {ω : Ω}
    (hgood_all : ∀ r : Fin (4 * N ^ 4 + 1), ∀ m : Fin (2 * N ^ 3 + 1),
      IsGoodFluctAt H P
        ⟨(E - (2 - |E|) / 2) + (r : ℝ) * (2 * ((2 - |E|) / 2) / (4 * N ^ 4 : ℕ)),
         2 - (m : ℝ) * ((2 - (N : ℝ) ^ (-1 + δ₀)) / (2 * N ^ 3 : ℕ))⟩
        ((N : ℝ) ^ (δ / 2)) ω) :
    (∀ i j : Fin N, ‖H ω i j‖ ≤ 1) ∧
    ∀ z ∈ bulkDomain E N δ₀, ∀ i j : Fin N,
      ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      (N : ℝ) ^ δ / Real.sqrt ((N : ℝ) * z.im) := by
  obtain ⟨hc₁, _, _, hH_all, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  set κ : ℝ := (2 - |E|) / 2
  have hκ_pos : 0 < κ := by
    have : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
    dsimp only [κ]; linarith
  have hκ_le : κ ≤ 1 := by dsimp only [κ]; linarith [abs_nonneg E]
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  set K_S : ℝ := (4 / c₀) * (1 + 10 / Real.sqrt (3 * κ))
  have hKS_pos : 0 < K_S := by
    have : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set c_boot : ℝ := min (1 / 10 : ℝ) (1 / (20 * K_S))
  have hcb_pos : 0 < c_boot := lt_min (by norm_num) (by positivity)
  set C_boot : ℝ := max 25 (2 * K_S * (2 * c₃ + 44 * c₂ + 10))
  have hCB_pos : 0 < C_boot := lt_of_lt_of_le (by norm_num) (le_max_left 25 _)
  set t : ℝ := (N : ℝ) ^ (δ / 2)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hN_ge1 (by linarith)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  set η_low : ℝ := (N : ℝ) ^ (-1 + δ₀)
  have hη_low_pos : 0 < η_low := Real.rpow_pos_of_pos hN_pos _
  have hη_low_lt1 : η_low ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
  have hN_η_low : (N : ℝ) ^ δ₀ = (N : ℝ) * η_low := by
    rw [show (N : ℝ) * η_low = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + δ₀) by rw [Real.rpow_one],
      ← Real.rpow_add hN_pos]
    congr 1; ring
  have h1_le_Nηlow : 1 ≤ (N : ℝ) * η_low := by
    rw [← hN_η_low]; exact Real.one_le_rpow hN_ge1 hδ₀_pos.le
  let M_x : ℕ := 4 * N ^ 4
  let M_y : ℕ := 2 * N ^ 3
  have hMx_pos : (0 : ℝ) < M_x := by dsimp only [M_x]; push_cast; positivity
  have hMy_pos : (0 : ℝ) < M_y := by dsimp only [M_y]; push_cast; positivity
  let Δ_x : ℝ := 2 * κ / M_x
  let Δ_y : ℝ := (2 - η_low) / M_y
  have hΔx_pos : 0 < Δ_x := by positivity
  have hΔy_pos : 0 < Δ_y := div_pos (by linarith) hMy_pos
  have hΔx_le : Δ_x ≤ 1 / (2 * (N : ℝ) ^ 4) := by
    dsimp only [Δ_x, M_x]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : 0 < (N : ℝ) ^ 4 := pow_pos hN_pos 4
    have h1 : 2 * κ * (2 * (N : ℝ) ^ 4) ≤ 2 * 1 * (2 * (N : ℝ) ^ 4) := by gcongr
    linarith
  have hΔy_le : Δ_y ≤ 1 / (N : ℝ) ^ 3 := by
    dsimp only [Δ_y, M_y]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : 0 < (N : ℝ) ^ 3 := pow_pos hN_pos 3
    have h1 : (2 - η_low) * (N : ℝ) ^ 3 ≤ 2 * (N : ℝ) ^ 3 := by gcongr; linarith
    linarith
  let x_grid : Fin (M_x + 1) → ℝ := fun r ↦ (E - κ) + (r : ℝ) * Δ_x
  let y_grid : Fin (M_y + 1) → ℝ := fun m ↦ 2 - (m : ℝ) * Δ_y
  let z_grid : Fin (M_x + 1) → Fin (M_y + 1) → ℂ := fun r m ↦ ⟨x_grid r, y_grid m⟩
  have hx_re (r : Fin (M_x + 1)) : |x_grid r| ≤ 2 - κ := by
    have hr_le : (r : ℝ) ≤ M_x := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    have hdiff_le : |x_grid r - E| ≤ κ := by
      rw [abs_le]; constructor
      · have hr_nn : 0 ≤ (r : ℝ) * Δ_x := mul_nonneg (Nat.cast_nonneg _) hΔx_pos.le
        dsimp only [x_grid]; linarith
      · have hprod : (r : ℝ) * Δ_x ≤ 2 * κ := by
          calc (r : ℝ) * Δ_x ≤ (M_x : ℝ) * (2 * κ / M_x) :=
                mul_le_mul_of_nonneg_right hr_le hΔx_pos.le
            _ = 2 * κ := mul_div_cancel₀ _ hMx_pos.ne'
        dsimp only [x_grid]; linarith
    have h1 := abs_sub_abs_le_abs_sub (x_grid r) E
    have h2 : |E| + κ = 2 - κ := by dsimp only [κ]; ring
    linarith
  have hy_bounds (m : Fin (M_y + 1)) : η_low ≤ y_grid m ∧ y_grid m ≤ 2 := by
    have hm_le : (m : ℝ) ≤ M_y := by exact_mod_cast Nat.le_of_lt_succ m.isLt
    constructor
    · have hprod : (m : ℝ) * Δ_y ≤ 2 - η_low := by
        calc (m : ℝ) * Δ_y ≤ (M_y : ℝ) * ((2 - η_low) / M_y) :=
              mul_le_mul_of_nonneg_right hm_le hΔy_pos.le
          _ = 2 - η_low := mul_div_cancel₀ _ hMy_pos.ne'
      dsimp only [y_grid]; linarith
    · have hm_nn : 0 ≤ (m : ℝ) * Δ_y := mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le
      dsimp only [y_grid]; linarith
  -- Entrywise bound ‖H ω i j‖ ≤ 1
  have hH_le1 (i j : Fin N) : ‖H ω i j‖ ≤ 1 := by
    have h1 := ((isGoodFluctAt_def H P (z_grid 0 0) t ω).mp (hgood_all 0 0)).1 i j
    linarith
  refine ⟨hH_le1, ?_⟩
  -- Vertical bootstrap induction along every column r
  have hgrid_bound (r : Fin (M_x + 1)) (m : Fin (M_y + 1)) :
      ∀ i j : Fin N,
        ‖(H ω - z_grid r m • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) (z_grid r m) else 0)‖ ≤
        C_boot * (t / Real.sqrt ((N : ℝ) * (z_grid r m).im)) := by
    obtain ⟨m_val, hm_lt⟩ := m
    induction m_val with
    | zero =>
      have him0 : (z_grid r ⟨0, hm_lt⟩).im = 2 := by simp [z_grid, y_grid]
      have hre0 : |(z_grid r ⟨0, hm_lt⟩).re| ≤ 2 - κ := hx_re r
      have htop := top_line_entrywise_bound hW (hre0.trans (by linarith)) him0 hN_c₃ ht_ge1
        (hgood_all r ⟨0, hm_lt⟩) ht_small
      exact bulk_bootstrap_step hW hκ_pos hκ_le hre0 (by linarith) him0.le
        (by rw [him0]; linarith) hN1 hN2 ht_ge1 (hgood_all r ⟨0, hm_lt⟩)
        (fun i j ↦ (htop i j).trans htop_le_cb)
    | succ k ih =>
      have hk_lt : k < M_y + 1 := Nat.lt_of_succ_lt hm_lt
      have hprev := ih hk_lt
      set z_prev := z_grid r ⟨k, hk_lt⟩
      set z_curr := z_grid r ⟨k + 1, hm_lt⟩
      have hprev_im : η_low ≤ z_prev.im ∧ z_prev.im ≤ 2 := hy_bounds ⟨k, hk_lt⟩
      have hcurr_im : η_low ≤ z_curr.im ∧ z_curr.im ≤ 2 := hy_bounds ⟨k + 1, hm_lt⟩
      have hprev_pos : 0 < z_prev.im := lt_of_lt_of_le hη_low_pos hprev_im.1
      have hcurr_pos : 0 < z_curr.im := lt_of_lt_of_le hη_low_pos hcurr_im.1
      have hNη_curr : 1 ≤ (N : ℝ) * z_curr.im :=
        h1_le_Nηlow.trans (mul_le_mul_of_nonneg_left hcurr_im.1 hN_pos.le)
      have hNη_prev : (N : ℝ) ^ δ₀ ≤ (N : ℝ) * z_prev.im := by
        rw [hN_η_low]; exact mul_le_mul_of_nonneg_left hprev_im.1 hN_pos.le
      have hprev_le_half : C_boot * (t / Real.sqrt ((N : ℝ) * z_prev.im)) ≤ c_boot / 2 := by
        have hsq_ge : (N : ℝ) ^ (δ₀ / 2) ≤ Real.sqrt ((N : ℝ) * z_prev.im) := by
          rw [Real.sqrt_eq_rpow]
          calc (N : ℝ) ^ (δ₀ / 2) = ((N : ℝ) ^ δ₀) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
            _ ≤ ((N : ℝ) * z_prev.im) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hNη_prev (by norm_num)
        have hrat : t / Real.sqrt ((N : ℝ) * z_prev.im) ≤ ((N : ℝ) ^ ((δ₀ - δ) / 2))⁻¹ := by
          calc t / Real.sqrt ((N : ℝ) * z_prev.im)
              ≤ (N : ℝ) ^ (δ / 2) / (N : ℝ) ^ (δ₀ / 2) :=
                div_le_div_of_nonneg_left ht_pos.le (Real.rpow_pos_of_pos hN_pos _) hsq_ge
            _ = ((N : ℝ) ^ ((δ₀ - δ) / 2))⁻¹ := by
                rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]; congr 1; ring
        calc C_boot * (t / Real.sqrt ((N : ℝ) * z_prev.im))
            ≤ C_boot * ((N : ℝ) ^ ((δ₀ - δ) / 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hrat hCB_pos.le
          _ ≤ c_boot / 2 := by
              rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
              have h1 := (div_le_iff₀ hcb_pos).mp hN_step
              linarith
      have hdist : ‖z_curr - z_prev‖ ≤ 1 / (N : ℝ) ^ 3 := by
        have hsub : z_curr - z_prev = (-(Δ_y : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [z_curr, z_prev, z_grid]
          · simp [z_curr, z_prev, z_grid, y_grid]; ring
        rw [hsub, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hΔy_pos.le]
        exact hΔy_le
      have hlip_le_half : 2 * ‖z_curr - z_prev‖ / (z_curr.im * z_prev.im) ≤ c_boot / 2 := by
        have hinv1 : (N : ℝ)⁻¹ ≤ z_curr.im := (inv_le_iff_one_le_mul₀' hN_pos).mpr hNη_curr
        have hinv2 : (N : ℝ)⁻¹ ≤ z_prev.im :=
          (inv_le_iff_one_le_mul₀' hN_pos).mpr
            (h1_le_Nηlow.trans (mul_le_mul_of_nonneg_left hprev_im.1 hN_pos.le))
        have hden : ((N : ℝ) ^ 2)⁻¹ ≤ z_curr.im * z_prev.im := by
          calc ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by rw [sq, mul_inv]
            _ ≤ z_curr.im * z_prev.im := mul_le_mul hinv1 hinv2 (by positivity) hcurr_pos.le
        have h2N : 2 * ‖z_curr - z_prev‖ / (z_curr.im * z_prev.im) ≤ 2 / (N : ℝ) := by
          calc 2 * ‖z_curr - z_prev‖ / (z_curr.im * z_prev.im)
              ≤ 2 * (1 / (N : ℝ) ^ 3) / ((N : ℝ) ^ 2)⁻¹ :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by positivity) hden
            _ = 2 / (N : ℝ) := by field_simp [hN_pos.ne']
        have h2N_cb : 2 / (N : ℝ) ≤ c_boot / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]
          have h1 := (div_le_iff₀ hcb_pos).mp hN_cb
          linarith
        exact h2N.trans h2N_cb
      have hboot_curr (i j : Fin N) :
          ‖(H ω - z_curr • 1)⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z_curr else 0)‖ ≤ c_boot := by
        have hlip := norm_resolvent_sub_semicircle_lipschitz (hH_all ω) hcurr_pos hprev_pos i j
        have htri := norm_sub_norm_le
          ((H ω - z_curr • 1)⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z_curr else 0))
          ((H ω - z_prev • 1)⁻¹ i j -
            (if i = j then resolventTransform (semicircleReal 0 1) z_prev else 0))
        linarith [hprev i j]
      exact bulk_bootstrap_step hW hκ_pos hκ_le (hx_re r) hcurr_pos hcurr_im.2 hNη_curr
        hN1 hN2 ht_ge1 (hgood_all r ⟨k + 1, hm_lt⟩) hboot_curr
  -- Interpolate from the grid to any z ∈ bulkDomain E N δ₀
  intro z hz i j
  rw [mem_bulkDomain] at hz
  obtain ⟨hz_re, hz_im_lo, hz_im_hi⟩ := hz
  have hz_pos : 0 < z.im := lt_of_lt_of_le hη_low_pos hz_im_lo
  have hz_re_κ : |z.re - E| ≤ κ := hz_re
  let ux : ℝ := (z.re - (E - κ)) / Δ_x
  have hux_nn : 0 ≤ ux := div_nonneg (by linarith [(abs_le.mp hz_re_κ).1]) hΔx_pos.le
  have hux_le : ux ≤ M_x := by
    dsimp only [ux, Δ_x]
    rw [div_le_iff₀ (by positivity)]
    have h1 : z.re - (E - κ) ≤ 2 * κ := by linarith [(abs_le.mp hz_re_κ).2]
    calc z.re - (E - κ) ≤ 2 * κ := h1
      _ = (M_x : ℝ) * (2 * κ / M_x) := (mul_div_cancel₀ _ hMx_pos.ne').symm
  let r_nat : ℕ := Nat.floor ux
  have hr_lt : r_nat < M_x + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le hux_le)
  let r : Fin (M_x + 1) := ⟨r_nat, hr_lt⟩
  have hre_dist : |z.re - x_grid r| ≤ 1 / (2 * (N : ℝ) ^ 4) := by
    have hfl1 : (r_nat : ℝ) ≤ ux := Nat.floor_le hux_nn
    have hfl2 : ux < (r_nat : ℝ) + 1 := Nat.lt_floor_add_one ux
    have h1 : 0 ≤ z.re - x_grid r := by
      dsimp only [x_grid, r]
      have := (le_div_iff₀ hΔx_pos).mp hfl1
      linarith
    have h2 : z.re - x_grid r ≤ Δ_x := by
      dsimp only [x_grid, r]
      have := (div_lt_iff₀ hΔx_pos).mp hfl2
      linarith
    rw [abs_of_nonneg h1]
    exact h2.trans hΔx_le
  let uy : ℝ := (2 - z.im) / Δ_y
  have huy_nn : 0 ≤ uy := div_nonneg (by linarith) hΔy_pos.le
  have huy_le : uy ≤ M_y := by
    dsimp only [uy, Δ_y]
    rw [div_le_iff₀ (by positivity)]
    calc 2 - z.im ≤ 2 - η_low := by linarith
      _ = (M_y : ℝ) * ((2 - η_low) / M_y) := (mul_div_cancel₀ _ hMy_pos.ne').symm
  let m_nat : ℕ := Nat.floor uy
  have hm_lt : m_nat < M_y + 1 := Nat.lt_succ_of_le (Nat.floor_le_of_le huy_le)
  let m : Fin (M_y + 1) := ⟨m_nat, hm_lt⟩
  have hy_ge : z.im ≤ y_grid m := by
    have hfl1 : (m_nat : ℝ) ≤ uy := Nat.floor_le huy_nn
    have := (le_div_iff₀ hΔy_pos).mp hfl1
    dsimp only [y_grid, m]; linarith
  have him_dist : |z.im - y_grid m| ≤ 1 / (N : ℝ) ^ 3 := by
    have hfl2 : uy < (m_nat : ℝ) + 1 := Nat.lt_floor_add_one uy
    have := (div_lt_iff₀ hΔy_pos).mp hfl2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact (show y_grid m - z.im ≤ Δ_y by dsimp only [y_grid, m]; linarith).trans hΔy_le
  set zg := z_grid r m
  have hzg_pos : 0 < zg.im := lt_of_lt_of_le hz_pos hy_ge
  have hdist_z : ‖z - zg‖ ≤ 2 / (N : ℝ) ^ 3 := by
    calc ‖z - zg‖ = ‖((z - zg).re : ℂ) + ((z - zg).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
      _ ≤ |(z - zg).re| + |(z - zg).im| := (norm_add_le _ _).trans_eq (by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs])
      _ = |z.re - x_grid r| + |z.im - y_grid m| := by simp [zg, z_grid]
      _ ≤ 1 / (2 * (N : ℝ) ^ 4) + 1 / (N : ℝ) ^ 3 := add_le_add hre_dist him_dist
      _ ≤ 1 / (N : ℝ) ^ 3 + 1 / (N : ℝ) ^ 3 := by
          refine add_le_add ?_ le_rfl
          refine div_le_div_of_nonneg_left zero_le_one (pow_pos hN_pos 3) ?_
          have hpow3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
            rw [pow_succ]; nlinarith [pow_pos hN_pos 3]
          linarith [pow_pos hN_pos 3]
      _ = 2 / (N : ℝ) ^ 3 := by ring
  have hlip_z : 2 * ‖z - zg‖ / (z.im * zg.im) ≤ 4 / (N : ℝ) := by
    have hinv1 : (N : ℝ)⁻¹ ≤ z.im :=
      (inv_le_iff_one_le_mul₀' hN_pos).mpr
        (h1_le_Nηlow.trans (mul_le_mul_of_nonneg_left hz_im_lo hN_pos.le))
    have hinv2 : (N : ℝ)⁻¹ ≤ zg.im := hinv1.trans hy_ge
    have hden : ((N : ℝ) ^ 2)⁻¹ ≤ z.im * zg.im := by
      calc ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by rw [sq, mul_inv]
        _ ≤ z.im * zg.im := mul_le_mul hinv1 hinv2 (by positivity) hz_pos.le
    calc 2 * ‖z - zg‖ / (z.im * zg.im)
        ≤ 2 * (2 / (N : ℝ) ^ 3) / ((N : ℝ) ^ 2)⁻¹ :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdist_z (by norm_num)) (by positivity) hden
      _ = 4 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
  have h4N_le : 4 / (N : ℝ) ≤ 8 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    have hsq_le : Real.sqrt ((N : ℝ) * z.im) ≤ 2 * N := by
      have h1 : (N : ℝ) * z.im ≤ (2 * N) ^ 2 := by
        have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN_ge1 two_ne_zero
        calc (N : ℝ) * z.im ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hz_im_hi hN_pos.le
          _ ≤ 4 * (N : ℝ) ^ 2 := by linarith
          _ = (2 * N) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 4 / (N : ℝ) ≤ 8 / Real.sqrt ((N : ℝ) * z.im) := by
      rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr (by positivity))]
      linarith
    have h2 : 8 / Real.sqrt ((N : ℝ) * z.im) ≤ 8 * (t / Real.sqrt ((N : ℝ) * z.im)) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans h2
  have hgrid_le : C_boot * (t / Real.sqrt ((N : ℝ) * zg.im)) ≤
      C_boot * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCB_pos.le
    exact div_le_div_of_nonneg_left ht_pos.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy_ge hN_pos.le))
  have hlip := norm_resolvent_sub_semicircle_lipschitz (hH_all ω) hz_pos hzg_pos i j
  have htri := norm_sub_norm_le
    ((H ω - z • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) z else 0))
    ((H ω - zg • 1)⁻¹ i j - (if i = j then resolventTransform (semicircleReal 0 1) zg else 0))
  have hcomb : ‖(H ω - z • 1)⁻¹ i j -
      (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
      (C_boot + 8) * (t / Real.sqrt ((N : ℝ) * z.im)) := by
    linarith [hgrid_bound r m i j]
  refine hcomb.trans ?_
  have hmul_t : (C_boot + 8) * t ≤ (N : ℝ) ^ δ := by
    calc (C_boot + 8) * t ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right hN_final ht_pos.le
      _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  calc (C_boot + 8) * (t / Real.sqrt ((N : ℝ) * z.im))
      = ((C_boot + 8) * t) / Real.sqrt ((N : ℝ) * z.im) := by ring
    _ ≤ (N : ℝ) ^ δ / Real.sqrt ((N : ℝ) * z.im) :=
        div_le_div_of_nonneg_right hmul_t (Real.sqrt_nonneg _)

public section

/-- **Uniform bulk entrywise local semicircle law** for asymptotic Wigner matrices with
subexponential entry tails. The size threshold `N₀` depends ONLY on
`(c₁, c₂, c₃, ϑ, B, E, δ₀, δ, D)`, not on the underlying probability space, measure, or ensemble
`H`. -/
theorem bulk_entrywise_local_semicircle_law_uniform
    {c₁ c₂ c₃ ϑ B E δ₀ δ D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (_hc₃ : 0 ≤ c₃) (hϑ : 0 < ϑ) (hB : 0 < B)
    (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ / 2)
    (_hD : 0 < D) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {H : Ω → Matrix (Fin N) (Fin N) ℂ},
      IsAsymptoticWignerMatrix H P c₁ c₂ c₃ →
      (∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B) →
      ∃ E_bad : Set Ω, MeasurableSet E_bad ∧ P.real E_bad ≤ (N : ℝ) ^ (-D) ∧
        ∀ ω, ω ∉ E_bad →
          (∀ i j : Fin N, ‖H ω i j‖ ≤ 1) ∧
          ∀ z ∈ bulkDomain E N δ₀, ∀ i j : Fin N,
            ‖(H ω - z • 1)⁻¹ i j -
              (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
            (N : ℝ) ^ δ / Real.sqrt ((N : ℝ) * z.im) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set κ : ℝ := (2 - |E|) / 2
  have hκ_pos : 0 < κ := by
    have : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
    dsimp only [κ]; linarith
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  set K_S : ℝ := (4 / c₀) * (1 + 10 / Real.sqrt (3 * κ))
  have hKS_pos : 0 < K_S := by
    have : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set c_boot : ℝ := min (1 / 10 : ℝ) (1 / (20 * K_S))
  have hcb_pos : 0 < c_boot := lt_min (by norm_num) (by positivity)
  set C_boot : ℝ := max 25 (2 * K_S * (2 * c₃ + 44 * c₂ + 10))
  have hCB_pos : 0 < C_boot := lt_of_lt_of_le (by norm_num) (le_max_left 25 _)
  set p : ℕ := Nat.ceil ((D + 10) / δ) + 1
  have hp_ge1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hpδ : D + 10 ≤ (p : ℝ) * δ := by
    have h1 : (D + 10) / δ ≤ (Nat.ceil ((D + 10) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((D + 10) / δ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_succ _
    exact (div_le_iff₀ hδ_pos).mp (h1.trans h2)
  have hα1 : 0 < (1 - δ) / 2 := by linarith
  have hα2 : 0 < (δ₀ - δ) / 2 := by linarith
  have hα3 : 0 < δ / 2 := by linarith
  let B1 : ℝ := max (4 : ℝ) ((4 + 6 * c₂ + c₃) / c_boot)
  have hB1_pos : 0 < B1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let R_thresh : ℝ :=
    max (max (max 2 c₃)
      (max (2 * (c₃ + 2 * c₀) / c₀)
        (2 * ((2 / c₀) * (1 + 10 / Real.sqrt (3 * κ))) * c₃)))
      (max (max (4 / c_boot) (15 * goodFluctConst p ϑ B))
        (max (B1 ^ ((1 - δ) / 2)⁻¹)
          (max ((2 * C_boot / c_boot) ^ ((δ₀ - δ) / 2)⁻¹)
            ((C_boot + 8) ^ (δ / 2)⁻¹))))
  refine ⟨max 2 (Nat.ceil R_thresh), by positivity, ?_⟩
  intro N hN Ω _ P _ H hW hT
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_ge_R : R_thresh ≤ (N : ℝ) :=
    (Nat.le_ceil R_thresh).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN_c₃ : c₃ ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)).trans hN_ge_R
  have hN1 : 2 * (c₃ + 2 * c₀) / c₀ ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)).trans hN_ge_R
  have hN2 : 2 * ((2 / c₀) * (1 + 10 / Real.sqrt (3 * κ))) * c₃ ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)).trans hN_ge_R
  have hN_cb : 4 / c_boot ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)).trans hN_ge_R
  have hN_prob : 15 * goodFluctConst p ϑ B ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)).trans hN_ge_R
  have hN_B1 : B1 ≤ (N : ℝ) ^ ((1 - δ) / 2) :=
    rpow_ge_of_ge_rpow_inv hB1_pos hα1
      ((le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hN_ge_R)
  have hN_step : 2 * C_boot / c_boot ≤ (N : ℝ) ^ ((δ₀ - δ) / 2) :=
    rpow_ge_of_ge_rpow_inv (by positivity) hα2
      ((le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _)).trans hN_ge_R)
  have hN_final : C_boot + 8 ≤ (N : ℝ) ^ (δ / 2) :=
    rpow_ge_of_ge_rpow_inv (by positivity) hα3
      ((le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _)).trans hN_ge_R)
  set t : ℝ := (N : ℝ) ^ (δ / 2)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_pos _
  have ht_div_sqN_eq : t / Real.sqrt N = ((N : ℝ) ^ ((1 - δ) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  have ht_small : t / Real.sqrt N ≤ 1 / 4 := by
    rw [ht_div_sqN_eq, inv_le_comm₀ (Real.rpow_pos_of_pos hN_pos _) (by norm_num)]
    exact ((le_max_left _ _).trans hN_B1).trans_eq' (by norm_num)
  have htop_le_cb : (4 + 6 * c₂ + c₃) * (t / Real.sqrt N) ≤ c_boot := by
    rw [ht_div_sqN_eq, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    have h1 : (4 + 6 * c₂ + c₃) / c_boot ≤ (N : ℝ) ^ ((1 - δ) / 2) :=
      (le_max_right _ _).trans hN_B1
    exact ((div_le_iff₀ hcb_pos).mp h1).trans_eq (mul_comm _ _)
  let z_grid : Fin (4 * N ^ 4 + 1) → Fin (2 * N ^ 3 + 1) → ℂ := fun r m ↦
    ⟨(E - κ) + (r : ℝ) * (2 * κ / (4 * N ^ 4 : ℕ)),
     2 - (m : ℝ) * ((2 - (N : ℝ) ^ (-1 + δ₀)) / (2 * N ^ 3 : ℕ))⟩
  let E_bad : Set Ω :=
    ⋃ r : Fin (4 * N ^ 4 + 1), ⋃ m : Fin (2 * N ^ 3 + 1),
      {ω | ¬ IsGoodFluctAt H P (z_grid r m) t ω}
  obtain ⟨_, _, _, _, hmeas, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hE_meas : MeasurableSet E_bad :=
    MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun m ↦
      (measurableSet_isGoodFluctAt hmeas (z_grid r m) t).compl
  have hE_prob : P.real E_bad ≤ (N : ℝ) ^ (-D) := by
    have hcard : ((4 * N ^ 4 + 1 : ℕ) : ℝ) * ((2 * N ^ 3 + 1 : ℕ) : ℝ) ≤ 15 * (N : ℝ) ^ 7 := by
      have h1 : ((4 * N ^ 4 + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) ^ 4 := by
        push_cast; linarith [one_le_pow₀ hN_ge1 (n := 4)]
      have h2 : ((2 * N ^ 3 + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by
        push_cast; linarith [one_le_pow₀ hN_ge1 (n := 3)]
      calc ((4 * N ^ 4 + 1 : ℕ) : ℝ) * ((2 * N ^ 3 + 1 : ℕ) : ℝ)
          ≤ (5 * (N : ℝ) ^ 4) * (3 * (N : ℝ) ^ 3) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 15 * (N : ℝ) ^ 7 := by ring
    have ht_pow : t ^ (2 * p) = (N : ℝ) ^ ((p : ℝ) * δ) := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    have hC_nn : 0 ≤ goodFluctConst p ϑ B := goodFluctConst_nonneg p hϑ hB
    calc P.real E_bad
        ≤ ∑ r : Fin (4 * N ^ 4 + 1), P.real (⋃ m : Fin (2 * N ^ 3 + 1),
            {ω | ¬ IsGoodFluctAt H P (z_grid r m) t ω}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ r : Fin (4 * N ^ 4 + 1), ∑ m : Fin (2 * N ^ 3 + 1),
            P.real {ω | ¬ IsGoodFluctAt H P (z_grid r m) t ω} :=
          Finset.sum_le_sum fun r _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _r : Fin (4 * N ^ 4 + 1), ∑ _m : Fin (2 * N ^ 3 + 1),
            (goodFluctConst p ϑ B * (N : ℝ) ^ 2 / t ^ (2 * p)) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun m _ ↦
            measureReal_not_isGoodFluctAt_le (NeZero.pos N) hW hT (z_grid r m) hp_ge1 ht_pos
      _ = ((4 * N ^ 4 + 1 : ℕ) : ℝ) * ((2 * N ^ 3 + 1 : ℕ) : ℝ) *
            (goodFluctConst p ϑ B * (N : ℝ) ^ 2 / t ^ (2 * p)) := by
          simp [mul_assoc]
      _ ≤ (15 * (N : ℝ) ^ 7) * (goodFluctConst p ϑ B * (N : ℝ) ^ 2 / t ^ (2 * p)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (15 * goodFluctConst p ϑ B) * (N : ℝ) ^ (9 - (p : ℝ) * δ) := by
          rw [ht_pow, Real.rpow_sub hN_pos, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ (9 - (p : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hN_prob (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (10 - (p : ℝ) * δ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]
          congr 1; ring
      _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  refine ⟨E_bad, hE_meas, hE_prob, fun ω hω ↦ ?_⟩
  have hgood_all : ∀ r : Fin (4 * N ^ 4 + 1), ∀ m : Fin (2 * N ^ 3 + 1),
      IsGoodFluctAt H P (z_grid r m) t ω := by
    intro r m
    by_contra hnot
    exact hω (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨m, hnot⟩⟩)
  exact bulk_grid_bootstrap_and_interp hW hE hδ₀_pos hδ₀_lt hδ_pos hδ_lt
    hN_c₃ hN1 hN2 hN_cb ht_small htop_le_cb hN_step hN_final hgood_all

/-- Uniform high-probability spectral-radius bound for asymptotic Wigner matrices with
subexponential tails: all eigenvalues lie in `[-N, N]` outside probability `N ^ (-D)`. -/
theorem measureReal_exists_eigenvalue_ge_le
    {c₁ c₂ c₃ ϑ B D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hϑ : 0 < ϑ) (hB : 0 < B) (hD : 0 < D) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {H : Ω → Matrix (Fin N) (Fin N) ℂ}
      (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
      (∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B) →
      P.real {ω | ∃ k : Fin N, (N : ℝ) < |((hW.isHermitian ω).eigenvalues k)|} ≤
        (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀_pos, hlaw⟩ := bulk_entrywise_local_semicircle_law_uniform
    hc₁ hc₁₂ hc₃ hϑ hB (E := 0) (by norm_num) (δ₀ := 1 / 2) (by norm_num) (by norm_num)
    (δ := 1 / 8) (by norm_num) (by norm_num) hD
  refine ⟨N₀, hN₀_pos, fun hN Ω _ P _ H hW hT ↦ ?_⟩
  obtain ⟨E_bad, _, hprob, hgood⟩ := hlaw hN hW hT
  refine (measureReal_mono fun ω hω ↦ ?_).trans hprob
  by_contra hnot
  obtain ⟨k, hk⟩ := hω
  have hle := abs_eigenvalue_le_card_mul_entry_bound (hW.isHermitian ω) (hgood ω hnot).1 k
  linarith

end

end ProbabilityTheory
