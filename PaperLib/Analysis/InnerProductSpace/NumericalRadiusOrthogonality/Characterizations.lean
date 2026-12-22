module

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Sequential, Spectral, and Rank-One Characterizations of Numerical Radius Orthogonality

This module establishes sequential, normaloid, spectral, and rank-one characterizations of
numerical radius orthogonality (`⊥_w`) and strong numerical radius orthogonality (`⊥_w^s`) on
complex inner product and Hilbert spaces.

## Main declarations

- `ContinuousLinearMap.isNumericalRadiusOrthogonal_iff_exists_seq`: angle-sequence characterization
  of `IsNumericalRadiusOrthogonal ℂ T A` on any nontrivial complex inner product space.
- `ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint`,
  `ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_iff_of_normaloid`: sequential
  sufficient condition for `IsStrongNumericalRadiusOrthogonal A B` and full equivalence for
  nonzero normaloid operators (`A.numericalRadius = ‖A‖`).
- `IsSelfAdjoint.exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue`: approximate
  eigenvectors of self-adjoint operators in the orthogonal complement of any finite-dimensional
  subspace for spectral values that are not eigenvalues.
- `ContinuousLinearMap.forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_exists_rightInverse`
  and `IsSelfAdjoint.forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_isUnit`:
  right-invertibility and self-adjoint invertibility characterizations via triviality of left
  strong numerical radius orthogonal complements.
- `ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_rankOne_iff`,
  `ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_rankOne_iff_norm_le`:
  scalar-proportionality and linear-dependence/norm-domination characterizations of
  `IsStrongNumericalRadiusOrthogonal` against `InnerProductSpace.rankOne ℂ x y` for orthonormal
  `x, y`.

## References

* Shaoxing Sun, Jinchuan Hou, Xiaofei Qi, *Orthograph related to mutual (strong) numerical
  radius orthogonality on operator algebra*, arXiv:2610.33422 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate Topology

namespace ContinuousLinearMap

/-! ### Angle-Sequence Characterization of Numerical Radius Orthogonality -/

section AngleSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma complex_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * star w).re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star w).re + ‖w‖ ^ 2 := by
  have h := complex_norm_add_sq z (-w)
  rw [sub_eq_add_neg, h, star_neg, mul_neg, Complex.neg_re, norm_neg]
  ring

private lemma hilbert_norm_sub_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := by
  have h1 : (‖u - v‖ : ℂ) ^ 2 = ⟪u - v, u - v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have h2 : ⟪u - v, u - v⟫_ℂ =
      ((‖u‖ : ℂ) ^ 2) - ⟪u, v⟫_ℂ - star ⟪u, v⟫_ℂ + ((‖v‖ : ℂ) ^ 2) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm u v, ← Complex.star_def, star_star]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    ring
  have hre := congrArg Complex.re (h1.trans h2)
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.add_re, Complex.sub_re,
    Complex.star_def, Complex.conj_re] at hre
  linarith

private lemma hilbert_norm_add_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := by
  have h := hilbert_norm_sub_sq u (-v)
  simpa [sub_eq_add_neg] using h

private lemma exists_unit_vector_of_nontrivial [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma exists_unit_numericalRadius_gt [Nontrivial E] (S : E →L[ℂ] E) {b : ℝ}
    (hb : b < S.numericalRadius) :
    ∃ x : E, ‖x‖ = 1 ∧ b < ‖⟪x, S x⟫_ℂ‖ := by
  have hne : (norm '' S.numericalRange).Nonempty := S.numericalRange_nonempty.image norm
  obtain ⟨r, ⟨z, hz, rfl⟩, hbr⟩ := exists_lt_of_lt_csSup hne hb
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact ⟨x, hx, hbr⟩

private lemma star_exp_real_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

private lemma re_inner_add_polar_mul (T A : E →L[ℂ] E) (x : E) (r θ : ℝ) :
    (⟪x, T x⟫_ℂ * star (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * ⟪x, A x⟫_ℂ)).re =
      r * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, T x⟫_ℂ * star ⟪x, A x⟫_ℂ).re := by
  rw [star_mul, star_mul, star_exp_real_mul_I, Complex.star_def, Complex.conj_ofReal]
  have hmul :
      ⟪x, T x⟫_ℂ *
        ((starRingEnd ℂ) ⟪x, A x⟫_ℂ * (Complex.exp (-(θ : ℂ) * Complex.I) * (r : ℂ))) =
        (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x, T x⟫_ℂ * star ⟪x, A x⟫_ℂ) := by
    rw [Complex.star_def]
    ring
  rw [hmul, Complex.re_ofReal_mul, Complex.star_def]

/-- **Angle-sequence characterization of numerical radius orthogonality**: on a nontrivial complex
inner product space `E`, `IsNumericalRadiusOrthogonal ℂ T A` holds if and only if for every
angle `θ : ℝ` there exists a sequence of unit vectors `x : ℕ → E` with
`‖⟪x n, T (x n)⟫_ℂ‖ → T.numericalRadius` and
`Re(exp (-θ i) ⟪x n, T (x n)⟫_ℂ \overline{⟪x n, A (x n)⟫_ℂ}) → L` for some `L ≥ 0`. -/
theorem isNumericalRadiusOrthogonal_iff_exists_seq [Nontrivial E] (T A : E →L[ℂ] E) :
    IsNumericalRadiusOrthogonal ℂ T A ↔
      ∀ θ : ℝ, ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧
        Filter.Tendsto (fun n ↦ ‖⟪x n, T (x n)⟫_ℂ‖) Filter.atTop (nhds T.numericalRadius) ∧
        ∃ L : ℝ, 0 ≤ L ∧
          Filter.Tendsto
            (fun n ↦ (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ *
              star ⟪x n, A (x n)⟫_ℂ).re)
            Filter.atTop (nhds L) := by
  rw [isNumericalRadiusOrthogonal_def]
  refine ⟨fun h θ ↦ ?_, fun h c ↦ ?_⟩
  · by_cases hT : T = 0
    · obtain ⟨u, hu⟩ := exists_unit_vector_of_nontrivial (E := E)
      refine ⟨fun _ ↦ u, fun _ ↦ hu, ?_, 0, le_rfl, ?_⟩
      · simp [hT]
      · simp [hT]
    · have hwT_pos : 0 < T.numericalRadius :=
        lt_of_le_of_ne T.numericalRadius_nonneg (Ne.symm (mt (numericalRadius_eq_zero_iff T).mp hT))
      let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
      have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
        simpa [r, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
      let c : ℕ → ℂ := fun n ↦ (r n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hc_norm : ∀ n, ‖c n‖ = r n := fun n ↦ by
        simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos n),
          Complex.norm_exp_ofReal_mul_I]
      have happrox : ∀ n, ∃ u : E, ‖u‖ = 1 ∧
          T.numericalRadius - r n ^ 2 < ‖⟪u, (T + c n • A) u⟫_ℂ‖ := by
        intro n
        refine exists_unit_numericalRadius_gt (T + c n • A) ?_
        have hsq : 0 < r n ^ 2 := sq_pos_of_pos (hr_pos n)
        linarith [h (c n)]
      choose x hx_norm hx_gt using happrox
      have hT_tendsto :
          Filter.Tendsto (fun n ↦ ‖⟪x n, T (x n)⟫_ℂ‖) Filter.atTop (nhds T.numericalRadius) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n ↦ T.numericalRadius - r n ^ 2 - r n * A.numericalRadius)
          (h := fun _ ↦ T.numericalRadius) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
        · have hsub : Filter.Tendsto (fun n ↦ T.numericalRadius - r n ^ 2 - r n * A.numericalRadius)
              Filter.atTop (nhds (T.numericalRadius - 0 ^ 2 - 0 * A.numericalRadius)) :=
            (tendsto_const_nhds.sub (hr_tendsto.pow 2)).sub (hr_tendsto.mul tendsto_const_nhds)
          simpa using hsub
        · have htri : ‖⟪x n, (T + c n • A) (x n)⟫_ℂ‖ ≤
              ‖⟪x n, T (x n)⟫_ℂ‖ + r n * A.numericalRadius := by
            rw [add_apply, smul_apply, inner_add_right, inner_smul_right]
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, hc_norm n]
            have hA := A.norm_inner_apply_self_le_numericalRadius (x n)
            rw [hx_norm n, one_pow, mul_one] at hA
            gcongr
          linarith [hx_gt n]
        · simpa [hx_norm n] using T.norm_inner_apply_self_le_numericalRadius (x n)
      let a : ℕ → ℝ := fun n ↦
        (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ * star ⟪x n, A (x n)⟫_ℂ).re
      let M : ℝ := T.numericalRadius * A.numericalRadius
      have ha_mem : ∀ n, a n ∈ Set.Icc (-M) M := fun n ↦ by
        rw [Set.mem_Icc, ← abs_le]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_star]
        have h1 := T.norm_inner_apply_self_le_numericalRadius (x n)
        have h2 := A.norm_inner_apply_self_le_numericalRadius (x n)
        rw [hx_norm n, one_pow, mul_one] at h1 h2
        exact mul_le_mul h1 h2 (norm_nonneg _) T.numericalRadius_nonneg
      obtain ⟨L, -, φ, hφ_mono, hL_tendsto⟩ := isCompact_Icc.tendsto_subseq ha_mem
      refine ⟨x ∘ φ, fun n ↦ hx_norm (φ n), hT_tendsto.comp hφ_mono.tendsto_atTop, L, ?_,
        hL_tendsto⟩
      have h0 :
          Filter.Tendsto
            (fun n ↦ -T.numericalRadius * r (φ n) + r (φ n) ^ 3 / 2 -
              r (φ n) * A.numericalRadius ^ 2 / 2)
            Filter.atTop (nhds 0) := by
        have hlim :
            Filter.Tendsto
              (fun n ↦ -T.numericalRadius * r (φ n) + r (φ n) ^ 3 / 2 -
                r (φ n) * A.numericalRadius ^ 2 / 2)
              Filter.atTop (nhds (-T.numericalRadius * 0 + 0 ^ 3 / 2 -
                0 * A.numericalRadius ^ 2 / 2)) :=
          ((tendsto_const_nhds.mul (hr_tendsto.comp hφ_mono.tendsto_atTop)).add
            (((hr_tendsto.comp hφ_mono.tendsto_atTop).pow 3).div_const 2)).sub
            (((hr_tendsto.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds).div_const 2)
        simpa using hlim
      refine le_of_tendsto_of_tendsto h0 hL_tendsto ?_
      have hr_sq_tendsto : Filter.Tendsto (fun n ↦ r (φ n) ^ 2) Filter.atTop (nhds 0) := by
        simpa using (hr_tendsto.comp hφ_mono.tendsto_atTop).pow 2
      have hev : ∀ᶠ n in Filter.atTop, r (φ n) ^ 2 ≤ T.numericalRadius := by
        have hd := Metric.tendsto_atTop.mp hr_sq_tendsto T.numericalRadius hwT_pos
        rw [Filter.eventually_atTop]
        obtain ⟨N, hN⟩ := hd
        refine ⟨N, fun n hn ↦ ?_⟩
        have hdist := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
        exact hdist.le
      filter_upwards [hev] with n hr_le
      set k := φ n
      have hsq_lhs : (T.numericalRadius - r k ^ 2) ^ 2 ≤ ‖⟪x k, (T + c k • A) (x k)⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) (hx_gt k).le 2
      have hinner_split : ⟪x k, (T + c k • A) (x k)⟫_ℂ =
          ⟪x k, T (x k)⟫_ℂ + c k * ⟪x k, A (x k)⟫_ℂ := by
        simp [add_apply, smul_apply, inner_add_right, inner_smul_right]
      have hexp := complex_norm_add_sq ⟪x k, T (x k)⟫_ℂ (c k * ⟪x k, A (x k)⟫_ℂ)
      rw [re_inner_add_polar_mul, norm_mul, hc_norm k] at hexp
      have hTk_norm : ‖⟪x k, T (x k)⟫_ℂ‖ ≤ T.numericalRadius := by
        simpa [hx_norm k] using T.norm_inner_apply_self_le_numericalRadius (x k)
      have hAk_norm : ‖⟪x k, A (x k)⟫_ℂ‖ ≤ A.numericalRadius := by
        simpa [hx_norm k] using A.norm_inner_apply_self_le_numericalRadius (x k)
      have hTk_sq : ‖⟪x k, T (x k)⟫_ℂ‖ ^ 2 ≤ T.numericalRadius ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hTk_norm 2
      have hAk_sq : ‖⟪x k, A (x k)⟫_ℂ‖ ^ 2 ≤ A.numericalRadius ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAk_norm 2
      have hsq_rhs : ‖⟪x k, (T + c k • A) (x k)⟫_ℂ‖ ^ 2 ≤
          T.numericalRadius ^ 2 + 2 * r k * a k + r k ^ 2 * A.numericalRadius ^ 2 := by
        rw [hinner_split, hexp]
        dsimp [a]
        nlinarith [sq_nonneg (r k)]
      have hcomb : -2 * T.numericalRadius * r k ^ 2 + r k ^ 4 ≤
          2 * r k * a k + r k ^ 2 * A.numericalRadius ^ 2 := by
        linarith [show (T.numericalRadius - r k ^ 2) ^ 2 =
          T.numericalRadius ^ 2 - 2 * T.numericalRadius * r k ^ 2 + r k ^ 4 by ring]
      have hrk : 0 < 2 * r k := by linarith [hr_pos k]
      by_contra hle
      push Not at hle
      have hmul_contra : 2 * r k * a k <
          2 * r k * (-T.numericalRadius * r k + r k ^ 3 / 2 -
            r k * A.numericalRadius ^ 2 / 2) :=
        mul_lt_mul_of_pos_left hle hrk
      linarith
  · by_cases hc : c = 0
    · simp [hc]
    · set θ : ℝ := Complex.arg c
      obtain ⟨x, hx_norm, hT_tendsto, L, hL_nonneg, hL_tendsto⟩ := h θ
      have hc_polar : (‖c‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = c :=
        Complex.norm_mul_exp_arg_mul_I c
      have hsq_le : T.numericalRadius ^ 2 ≤ (T + c • A).numericalRadius ^ 2 := by
        have hlim :
            Filter.Tendsto
              (fun n ↦ ‖⟪x n, T (x n)⟫_ℂ‖ ^ 2 +
                2 * ‖c‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ *
                  star ⟪x n, A (x n)⟫_ℂ).re)
              Filter.atTop (nhds (T.numericalRadius ^ 2 + 2 * ‖c‖ * L)) :=
          (hT_tendsto.pow 2).add (tendsto_const_nhds.mul hL_tendsto)
        have hshift : T.numericalRadius ^ 2 ≤ T.numericalRadius ^ 2 + 2 * ‖c‖ * L := by
          nlinarith [norm_nonneg c]
        refine hshift.trans (le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n ↦ ?_)
        have hval := complex_norm_add_sq ⟪x n, T (x n)⟫_ℂ (c * ⟪x n, A (x n)⟫_ℂ)
        have hre : (⟪x n, T (x n)⟫_ℂ * star (c * ⟪x n, A (x n)⟫_ℂ)).re =
            ‖c‖ * (Complex.exp (-(θ : ℂ) * Complex.I) * ⟪x n, T (x n)⟫_ℂ *
              star ⟪x n, A (x n)⟫_ℂ).re := by
          conv_lhs => rw [← hc_polar]
          exact re_inner_add_polar_mul T A (x n) ‖c‖ θ
        have hupper := (T + c • A).norm_inner_apply_self_le_numericalRadius (x n)
        rw [hx_norm n, one_pow, mul_one, add_apply, smul_apply, inner_add_right,
          inner_smul_right] at hupper
        have hupper_sq : ‖⟪x n, T (x n)⟫_ℂ + c * ⟪x n, A (x n)⟫_ℂ‖ ^ 2 ≤
            (T + c • A).numericalRadius ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hupper 2
        nlinarith [sq_nonneg ‖c * ⟪x n, A (x n)⟫_ℂ‖]
      exact le_of_pow_le_pow_left₀ (by decide) (T + c • A).numericalRadius_nonneg hsq_le

end AngleSequence

/-! ### Sequential and Normaloid Characterizations of Strong Orthogonality -/

section NormaloidStrong

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If a sequence of unit vectors `x : ℕ → H` satisfies `‖⟪x n, A (x n)⟫_ℂ‖ → A.numericalRadius`
and `‖B.adjoint (x n)‖ → 0`, then `IsStrongNumericalRadiusOrthogonal A B`. -/
theorem IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint
    {A B : H →L[ℂ] H} {x : ℕ → H} (hx : ∀ n, ‖x n‖ = 1)
    (hA : Filter.Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖) Filter.atTop (nhds A.numericalRadius))
    (hB : Filter.Tendsto (fun n ↦ ‖B.adjoint (x n)‖) Filter.atTop (nhds 0)) :
    IsStrongNumericalRadiusOrthogonal A B := by
  rw [isStrongNumericalRadiusOrthogonal_def]
  intro C
  have hlim :
      Filter.Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖ - ‖B.adjoint (x n)‖ * ‖C‖)
        Filter.atTop (nhds A.numericalRadius) := by
    simpa using hA.sub (hB.mul tendsto_const_nhds (b := ‖C‖))
  refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun n ↦ ?_
  have h1 : ‖⟪x n, A (x n)⟫_ℂ‖ - ‖⟪B.adjoint (x n), C (x n)⟫_ℂ‖ ≤
      ‖⟪x n, (A + B * C) (x n)⟫_ℂ‖ := by
    rw [add_apply, mul_def, comp_apply, inner_add_right, ← adjoint_inner_left B]
    have htri := norm_add_le (⟪x n, A (x n)⟫_ℂ + ⟪B.adjoint (x n), C (x n)⟫_ℂ)
      (-⟪B.adjoint (x n), C (x n)⟫_ℂ)
    rw [add_neg_cancel_right, norm_neg] at htri
    linarith
  have h2 : ‖⟪B.adjoint (x n), C (x n)⟫_ℂ‖ ≤ ‖B.adjoint (x n)‖ * ‖C‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have hCx : ‖C (x n)‖ ≤ ‖C‖ := by simpa [hx n] using C.le_opNorm (x n)
    gcongr
  have h3 : ‖⟪x n, (A + B * C) (x n)⟫_ℂ‖ ≤ (A + B * C).numericalRadius := by
    have hle := (A + B * C).norm_inner_apply_self_le_numericalRadius (x n)
    rw [hx n, one_pow, mul_one] at hle
    exact hle
  linarith

omit [CompleteSpace H] in
private lemma norm_apply_sub_inner_apply_self_smul_sq (A : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    ‖A x - ⟪x, A x⟫_ℂ • x‖ ^ 2 = ‖A x‖ ^ 2 - ‖⟪x, A x⟫_ℂ‖ ^ 2 := by
  rw [hilbert_norm_sub_sq, norm_smul, hx, mul_one]
  have hinner : ⟪A x, ⟪x, A x⟫_ℂ • x⟫_ℂ = ((‖⟪x, A x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj]
  rw [hinner, Complex.ofReal_re]
  ring

/-- For a nonzero normaloid operator `A : H →L[ℂ] H` (`A.numericalRadius = ‖A‖`), strong numerical
radius orthogonality `IsStrongNumericalRadiusOrthogonal A B` is equivalent to the existence of a
sequence of unit vectors `x : ℕ → H` satisfying `‖⟪x n, A (x n)⟫_ℂ‖ → A.numericalRadius` and
`‖B.adjoint (x n)‖ → 0`. -/
theorem isStrongNumericalRadiusOrthogonal_iff_of_normaloid {A : H →L[ℂ] H} (hA : A ≠ 0)
    (hnorm : A.numericalRadius = ‖A‖) (B : H →L[ℂ] H) :
    IsStrongNumericalRadiusOrthogonal A B ↔
      ∃ x : ℕ → H, (∀ n, ‖x n‖ = 1) ∧
        Filter.Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖) Filter.atTop (nhds A.numericalRadius) ∧
        Filter.Tendsto (fun n ↦ ‖B.adjoint (x n)‖) Filter.atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hAx, hBx⟩ ↦
    IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint hx hAx hBx⟩
  rw [isStrongNumericalRadiusOrthogonal_def] at h
  have hnt : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hA (Subsingleton.elim A 0)
  have hwA_pos : 0 < A.numericalRadius :=
    lt_of_le_of_ne A.numericalRadius_nonneg (Ne.symm (mt (numericalRadius_eq_zero_iff A).mp hA))
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
  have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds 0) := by
    simpa [t, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
  let C : ℕ → H →L[ℂ] H := fun n ↦ (-(t n : ℂ)) • (B.adjoint * A)
  have happrox : ∀ n, ∃ u : H, ‖u‖ = 1 ∧
      A.numericalRadius - t n ^ 2 < ‖⟪u, (A + B * C n) u⟫_ℂ‖ := by
    intro n
    refine exists_unit_numericalRadius_gt (A + B * C n) ?_
    have hsq : 0 < t n ^ 2 := sq_pos_of_pos (ht_pos n)
    linarith [h (C n)]
  choose x hx_norm hx_gt using happrox
  let M : ℝ := (‖B‖ ^ 2 * ‖A‖) ^ 2
  have hBA_bound : ∀ᶠ n in Filter.atTop,
      ‖B.adjoint (A (x n))‖ ^ 2 ≤ A.numericalRadius * t n + M * t n / 2 := by
    have ht_sq_tendsto : Filter.Tendsto (fun n ↦ t n ^ 2) Filter.atTop (nhds 0) := by
      simpa using ht_tendsto.pow 2
    have hev : ∀ᶠ n in Filter.atTop, t n ^ 2 ≤ A.numericalRadius := by
      have hd := Metric.tendsto_atTop.mp ht_sq_tendsto A.numericalRadius hwA_pos
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := hd
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
      exact hdist.le
    filter_upwards [hev] with n ht_le
    have h1 : A.numericalRadius - t n ^ 2 ≤ ‖(A + B * C n) (x n)‖ := by
      refine (hx_gt n).le.trans ((norm_inner_le_norm _ _).trans ?_)
      simp [hx_norm n]
    have happly : (A + B * C n) (x n) = A (x n) - (t n : ℂ) • B (B.adjoint (A (x n))) := by
      simp [C, sub_eq_add_neg, neg_smul, mul_def]
    have h2 : ‖(A + B * C n) (x n)‖ ^ 2 ≤
        A.numericalRadius ^ 2 - 2 * t n * ‖B.adjoint (A (x n))‖ ^ 2 + t n ^ 2 * M := by
      rw [happly, hilbert_norm_sub_sq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ht_pos n), mul_pow]
      have hinner : ⟪A (x n), B (B.adjoint (A (x n)))⟫_ℂ =
          ((‖B.adjoint (A (x n))‖ ^ 2 : ℝ) : ℂ) := by
        rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      simp only [inner_smul_right, hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hAx_le : ‖A (x n)‖ ≤ A.numericalRadius := by
        rw [hnorm]
        simpa [hx_norm n] using A.le_opNorm (x n)
      have hv_le : ‖B (B.adjoint (A (x n)))‖ ≤ ‖B‖ ^ 2 * ‖A‖ := by
        calc ‖B (B.adjoint (A (x n)))‖ ≤ ‖B‖ * ‖B.adjoint (A (x n))‖ := B.le_opNorm _
          _ ≤ ‖B‖ * (‖B.adjoint‖ * ‖A (x n)‖) := by gcongr; exact B.adjoint.le_opNorm _
          _ ≤ ‖B‖ * (‖B‖ * (‖A‖ * ‖x n‖)) := by
            rw [ContinuousLinearMap.adjoint.norm_map]
            gcongr
            exact A.le_opNorm _
          _ = ‖B‖ ^ 2 * ‖A‖ := by rw [hx_norm n]; ring
      have hAx_sq : ‖A (x n)‖ ^ 2 ≤ A.numericalRadius ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAx_le 2
      have hv_sq : ‖B (B.adjoint (A (x n)))‖ ^ 2 ≤ M :=
        pow_le_pow_left₀ (norm_nonneg _) hv_le 2
      nlinarith [sq_nonneg (t n)]
    have h3 : (A.numericalRadius - t n ^ 2) ^ 2 ≤ ‖(A + B * C n) (x n)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h4 : (A.numericalRadius - t n ^ 2) ^ 2 =
        A.numericalRadius ^ 2 - 2 * A.numericalRadius * t n ^ 2 + t n ^ 4 := by ring
    have htn : 0 < 2 * t n := by linarith [ht_pos n]
    have hpos_rhs : 0 ≤ A.numericalRadius * t n + M * t n / 2 := by
      have : 0 ≤ M := sq_nonneg _
      positivity
    nlinarith [sq_nonneg (t n), sq_nonneg ‖B.adjoint (A (x n))‖]
  have hBA_sq_tendsto :
      Filter.Tendsto (fun n ↦ ‖B.adjoint (A (x n))‖ ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n ↦ A.numericalRadius * t n + M * t n / 2) ?_
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hBA_bound
    have hlim : Filter.Tendsto (fun n ↦ A.numericalRadius * t n + M * t n / 2)
        Filter.atTop (nhds (A.numericalRadius * 0 + M * 0 / 2)) :=
      (tendsto_const_nhds.mul ht_tendsto).add ((tendsto_const_nhds.mul ht_tendsto).div_const 2)
    simpa using hlim
  have hBA_tendsto : Filter.Tendsto (fun n ↦ ‖B.adjoint (A (x n))‖) Filter.atTop (nhds 0) := by
    have hsqrt := hBA_sq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hAx_tendsto :
      Filter.Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖) Filter.atTop (nhds A.numericalRadius) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n ↦ A.numericalRadius - t n ^ 2 - t n * ‖B‖ * ‖B.adjoint (A (x n))‖)
      (h := fun _ ↦ A.numericalRadius) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · have hlim :
          Filter.Tendsto
            (fun n ↦ A.numericalRadius - t n ^ 2 - t n * ‖B‖ * ‖B.adjoint (A (x n))‖)
            Filter.atTop (nhds (A.numericalRadius - 0 ^ 2 - 0 * ‖B‖ * 0)) :=
        (tendsto_const_nhds.sub (ht_tendsto.pow 2)).sub
          ((ht_tendsto.mul tendsto_const_nhds).mul hBA_tendsto)
      simpa using hlim
    · have happly : (A + B * C n) (x n) = A (x n) - (t n : ℂ) • B (B.adjoint (A (x n))) := by
        simp [C, sub_eq_add_neg, neg_smul, mul_def]
      have htri : ‖⟪x n, (A + B * C n) (x n)⟫_ℂ‖ ≤
          ‖⟪x n, A (x n)⟫_ℂ‖ + t n * ‖B‖ * ‖B.adjoint (A (x n))‖ := by
        rw [happly, inner_sub_right, inner_smul_right]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht_pos n)]
        have h1 : ‖⟪x n, B (B.adjoint (A (x n)))⟫_ℂ‖ ≤ ‖B‖ * ‖B.adjoint (A (x n))‖ := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hx_norm n, one_mul]
          exact B.le_opNorm _
        have htn_nonneg : 0 ≤ t n := (ht_pos n).le
        nlinarith
      linarith [hx_gt n]
    · simpa [hx_norm n] using A.norm_inner_apply_self_le_numericalRadius (x n)
  have hres_sq_tendsto :
      Filter.Tendsto (fun n ↦ ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖ ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ A.numericalRadius ^ 2 - ‖⟪x n, A (x n)⟫_ℂ‖ ^ 2) ?_
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    · have hlim :
          Filter.Tendsto (fun n ↦ A.numericalRadius ^ 2 - ‖⟪x n, A (x n)⟫_ℂ‖ ^ 2)
            Filter.atTop (nhds (A.numericalRadius ^ 2 - A.numericalRadius ^ 2)) :=
        tendsto_const_nhds.sub (hAx_tendsto.pow 2)
      simpa using hlim
    · rw [norm_apply_sub_inner_apply_self_smul_sq A (hx_norm n)]
      have hAx_le : ‖A (x n)‖ ≤ A.numericalRadius := by
        rw [hnorm]
        simpa [hx_norm n] using A.le_opNorm (x n)
      have hAx_sq : ‖A (x n)‖ ^ 2 ≤ A.numericalRadius ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAx_le 2
      linarith
  have hres_tendsto :
      Filter.Tendsto (fun n ↦ ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖) Filter.atTop (nhds 0) := by
    have hsqrt := hres_sq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hprod_tendsto :
      Filter.Tendsto (fun n ↦ ‖⟪x n, A (x n)⟫_ℂ‖ * ‖B.adjoint (x n)‖) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ‖B.adjoint (A (x n))‖ + ‖B‖ * ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖)
      ?_ (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
    · have hlim :
          Filter.Tendsto
            (fun n ↦ ‖B.adjoint (A (x n))‖ + ‖B‖ * ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖)
            Filter.atTop (nhds (0 + ‖B‖ * 0)) :=
        hBA_tendsto.add (tendsto_const_nhds.mul hres_tendsto)
      simpa using hlim
    · have hid : ⟪x n, A (x n)⟫_ℂ • B.adjoint (x n) =
          B.adjoint (A (x n)) - B.adjoint (A (x n) - ⟪x n, A (x n)⟫_ℂ • x n) := by
        rw [map_sub, map_smul, sub_sub_cancel]
      calc ‖⟪x n, A (x n)⟫_ℂ‖ * ‖B.adjoint (x n)‖
          = ‖⟪x n, A (x n)⟫_ℂ • B.adjoint (x n)‖ := (norm_smul _ _).symm
        _ = ‖B.adjoint (A (x n)) - B.adjoint (A (x n) - ⟪x n, A (x n)⟫_ℂ • x n)‖ := by rw [hid]
        _ ≤ ‖B.adjoint (A (x n))‖ + ‖B.adjoint (A (x n) - ⟪x n, A (x n)⟫_ℂ • x n)‖ :=
            norm_sub_le _ _
        _ ≤ ‖B.adjoint (A (x n))‖ + ‖B.adjoint‖ * ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖ := by
            gcongr; exact B.adjoint.le_opNorm _
        _ = ‖B.adjoint (A (x n))‖ + ‖B‖ * ‖A (x n) - ⟪x n, A (x n)⟫_ℂ • x n‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
  refine ⟨x, hx_norm, hAx_tendsto, ?_⟩
  have hdiv :
      Filter.Tendsto
        (fun n ↦ (‖⟪x n, A (x n)⟫_ℂ‖ * ‖B.adjoint (x n)‖) / ‖⟪x n, A (x n)⟫_ℂ‖)
        Filter.atTop (nhds (0 / A.numericalRadius)) :=
    hprod_tendsto.div hAx_tendsto hwA_pos.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hAx_tendsto.eventually (lt_mem_nhds hwA_pos)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

end NormaloidStrong

end ContinuousLinearMap

/-! ### Spectral Approximate Eigenvectors and Invertibility Characterizations -/

namespace IsSelfAdjoint

open ContinuousLinearMap

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma not_bounded_below_sub_smul_of_mem_spectrum_not_eigenvalue
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = μ • x → x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : H, ‖u‖ = 1 ∧ ‖(T - μ • 1) u‖ < δ := by
  let S : H →L[ℂ] H := T - μ • 1
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hTx : T x = μ • x := sub_eq_zero.mp (by simpa [S] using hx)
    exact heig x hTx
  have hS_normal : IsStarNormal S := by
    rw [isStarNormal_iff, Commute, SemiconjBy]
    have hstar : star S = T - star μ • 1 := by
      simp [S, star_sub, star_smul, hT.star_eq]
    rw [hstar]
    ext x
    change T (T x - μ • x) - star μ • (T x - μ • x) =
      T (T x - star μ • x) - μ • (T x - star μ • x)
    simp only [map_sub, map_smul, smul_sub, smul_smul]
    rw [mul_comm (star μ) μ]
    abel
  have hS_dense : S.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
      hS_normal.ker_adjoint_eq_ker]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun hx ↦ hS_inj (hx.trans (map_zero S).symm), fun hx ↦ hx ▸ map_zero S⟩
  by_contra hnot
  push Not at hnot
  have hbb : ∀ x : H, δ * ‖x‖ ≤ ‖S x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · set u : H := ((‖x‖ : ℂ)⁻¹) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hSu := hnot u hu
      have hxu : x = (‖x‖ : ℂ) • u := by
        have hne : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      conv_rhs => rw [hxu]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm δ]
      change ‖x‖ * δ ≤ ‖x‖ * ‖(T - μ • 1) u‖
      exact mul_le_mul_of_nonneg_left hSu (norm_nonneg x)
  have hclosed : IsClosed (S.range : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hy_mem hy_tendsto
    choose xseq hxseq using hy_mem
    have hcauchy_y : CauchySeq yseq := hy_tendsto.cauchySeq
    have hcauchy_x : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_y (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hdist := hN m hm n hn
      rw [dist_eq_norm, ← hxseq m, ← hxseq n, ← map_sub] at hdist
      have hle := (hbb (xseq m - xseq n)).trans_lt hdist
      exact lt_of_mul_lt_mul_left hle hδ.le
    obtain ⟨x, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hSx : S x = y :=
      tendsto_nhds_unique ((S.continuous.tendsto x).comp hx_tendsto)
        (hy_tendsto.congr fun n ↦ (hxseq n).symm)
    exact ⟨x, hSx⟩
  have hsurj : Function.Surjective S := by
    intro y
    have hy : y ∈ S.range.topologicalClosure := by rw [hS_dense]; trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hclosed.closure_eq] at hy
    exact hy
  have hunitS : IsUnit S := by
    let ce := ContinuousLinearEquiv.ofBijective S
      (LinearMap.ker_eq_bot.mpr hS_inj) (LinearMap.range_eq_top.mpr hsurj)
    refine ⟨⟨S, (ce.symm : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · ext x; exact ce.apply_symm_apply x
    · ext x; exact ce.symm_apply_apply x
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  apply hμ
  have heq : μ • (1 : H →L[ℂ] H) - T = -S := by simp [S]
  rw [heq, IsUnit.neg_iff]
  exact hunitS

/-- If `T : H →L[ℂ] H` is self-adjoint and `μ ∈ spectrum ℂ T` is not an eigenvalue of `T`, then
for every finite-dimensional subspace `F ≤ H` and `ε > 0`, there exists a unit vector `x ∈ Fᗮ`
such that `‖(T - μ • 1) x‖ < ε`. -/
theorem exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {μ : ℂ} (hμ : μ ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = μ • x → x = 0)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ x ∈ Fᗮ ∧ ‖(T - μ • 1) x‖ < ε := by
  by_contra hnot
  push Not at hnot
  let S : H →L[ℂ] H := T - μ • 1
  have hbb_orth : ∀ w ∈ Fᗮ, ε * ‖w‖ ≤ ‖S w‖ := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · set u : H := ((‖w‖ : ℂ)⁻¹) • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hu_orth : u ∈ Fᗮ := Fᗮ.smul_mem _ hw
      have hSu := hnot u hu_norm hu_orth
      have hwu : w = (‖w‖ : ℂ) • u := by
        have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw0
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      conv_rhs => rw [hwu]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm ε]
      change ‖w‖ * ε ≤ ‖w‖ * ‖(T - μ • 1) u‖
      exact mul_le_mul_of_nonneg_left hSu (norm_nonneg w)
  have happrox : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧ ‖S u‖ < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ hT.not_bounded_below_sub_smul_of_mem_spectrum_not_eigenvalue hμ heig (by positivity)
  choose u hu_norm hu_lt using happrox
  have hSu_tendsto : Filter.Tendsto (fun n ↦ S (u n)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    simpa [one_div] using (hu_lt n).le
  let pseq : ℕ → F := fun n ↦ F.orthogonalProjectionOnto (u n)
  have hp_mem : ∀ n, pseq n ∈ Metric.closedBall (0 : F) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := F.norm_orthogonalProjectionOnto_apply_le (u n)
    rw [hu_norm n] at hle
    exact hle
  obtain ⟨v0, -, φ, hφ_mono, hv0_tendsto⟩ :=
    (isCompact_closedBall (0 : F) 1).tendsto_subseq hp_mem
  let vseq : ℕ → H := fun n ↦ (pseq (φ n) : H)
  let wseq : ℕ → H := fun n ↦ u (φ n) - vseq n
  have hv_tendsto : Filter.Tendsto vseq Filter.atTop (nhds (v0 : H)) :=
    (F.subtypeL.continuous.tendsto v0).comp hv0_tendsto
  have hSw_tendsto : Filter.Tendsto (fun n ↦ S (wseq n)) Filter.atTop (nhds (-S (v0 : H))) := by
    have h1 : ∀ n, S (wseq n) = S (u (φ n)) - S (vseq n) := fun n ↦ map_sub S _ _
    simp_rw [h1]
    have h0 : (0 : H) - S (v0 : H) = -S (v0 : H) := zero_sub _
    rw [← h0]
    exact (hSu_tendsto.comp hφ_mono.tendsto_atTop).sub
      ((S.continuous.tendsto (v0 : H)).comp hv_tendsto)
  have hcauchy_w : CauchySeq wseq := by
    have hcauchy_Sw := hSw_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy_Sw ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hcauchy_Sw (ε * δ) (mul_pos hε hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at hdist
    have hw_sub : wseq m - wseq n ∈ Fᗮ :=
      Fᗮ.sub_mem (F.sub_starProjection_mem_orthogonal (u (φ m)))
        (F.sub_starProjection_mem_orthogonal (u (φ n)))
    exact lt_of_mul_lt_mul_left ((hbb_orth _ hw_sub).trans_lt hdist) hε.le
  obtain ⟨w, hw_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy_w
  let z : H := (v0 : H) + w
  have huφ_tendsto : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop (nhds z) := by
    have h1 : ∀ n, u (φ n) = vseq n + wseq n := fun n ↦ (add_sub_cancel _ _).symm
    simp_rw [h1]
    exact hv_tendsto.add hw_tendsto
  have hz_norm : ‖z‖ = 1 :=
    tendsto_nhds_unique (huφ_tendsto.norm) (tendsto_const_nhds.congr fun n ↦ (hu_norm (φ n)).symm)
  have hSz : S z = 0 :=
    tendsto_nhds_unique ((S.continuous.tendsto z).comp huφ_tendsto)
      (hSu_tendsto.comp hφ_mono.tendsto_atTop)
  have hz0 : z = 0 := heig z (sub_eq_zero.mp hSz)
  rw [hz0, norm_zero] at hz_norm
  exact zero_ne_one hz_norm

private noncomputable def approxEigvecAvoid
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = 0 → x = 0)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] {ε : ℝ} (hε : 0 < ε) : H :=
  Classical.choose
    (hT.exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue h0 (by simpa using heig) F hε)

private lemma approxEigvecAvoid_spec
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = 0 → x = 0)
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] {ε : ℝ} (hε : 0 < ε) :
    ‖approxEigvecAvoid hT h0 heig F hε‖ = 1 ∧
      ‖T (approxEigvecAvoid hT h0 heig F hε)‖ < ε := by
  have hspec := Classical.choose_spec
    (hT.exists_norm_sub_smul_lt_of_mem_spectrum_not_eigenvalue h0 (by simpa using heig) F hε)
  refine ⟨hspec.1, ?_⟩
  simpa [approxEigvecAvoid] using hspec.2.2

private noncomputable def orthSeqOfZeroMemSpectrumNotEigenvalue
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = 0 → x = 0) : ℕ → H
  | 0 =>
      approxEigvecAvoid hT h0 heig ⊥ (by norm_num : (0 : ℝ) < 1)
  | n + 1 =>
      let prev := fun i : Fin (n + 1) ↦ orthSeqOfZeroMemSpectrumNotEigenvalue hT h0 heig i
      let F : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
      have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
      approxEigvecAvoid hT h0 heig F
        (by positivity : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2)

private lemma orthSeqOfZeroMemSpectrumNotEigenvalue_spec
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (h0 : (0 : ℂ) ∈ spectrum ℂ T)
    (heig : ∀ x : H, T x = 0 → x = 0) (n : ℕ) :
    ‖orthSeqOfZeroMemSpectrumNotEigenvalue hT h0 heig n‖ = 1 ∧
      ‖T (orthSeqOfZeroMemSpectrumNotEigenvalue hT h0 heig n)‖ < ((n : ℝ) + 1)⁻¹ ^ 2 := by
  cases n with
  | zero =>
      simpa [orthSeqOfZeroMemSpectrumNotEigenvalue] using
        approxEigvecAvoid_spec hT h0 heig ⊥ (by norm_num : (0 : ℝ) < 1)
  | succ n =>
      let prev := fun i : Fin (n + 1) ↦ orthSeqOfZeroMemSpectrumNotEigenvalue hT h0 heig i
      let F : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
      have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
      simpa [orthSeqOfZeroMemSpectrumNotEigenvalue, prev, F] using
        approxEigvecAvoid_spec hT h0 heig F
          (by positivity : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2)

private lemma exists_selfAdjoint_ne_zero_orth_of_not_isUnit_mul_adjoint
    {B : H →L[ℂ] H} (hnot : ¬ IsUnit (B * B.adjoint)) :
    ∃ A : H →L[ℂ] H, IsSelfAdjoint A ∧ A ≠ 0 ∧ IsStrongNumericalRadiusOrthogonal A B := by
  let T : H →L[ℂ] H := B * B.adjoint
  have hT : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    dsimp [T]
    rw [mul_def, adjoint_comp, adjoint_adjoint]
  by_cases heig : ∀ x : H, T x = 0 → x = 0
  · have h0 : (0 : ℂ) ∈ spectrum ℂ T := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
      exact hnot
    let v : ℕ → H := orthSeqOfZeroMemSpectrumNotEigenvalue hT h0 heig
    have hv_norm : ∀ n, ‖v n‖ = 1 :=
      fun n ↦ (orthSeqOfZeroMemSpectrumNotEigenvalue_spec hT h0 heig n).1
    have hv_T : ∀ n, ‖T (v n)‖ < ((n : ℝ) + 1)⁻¹ ^ 2 :=
      fun n ↦ (orthSeqOfZeroMemSpectrumNotEigenvalue_spec hT h0 heig n).2
    let K : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
    have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace K := hK_closed.completeSpace_coe
    let A : H →L[ℂ] H := K.starProjection
    have hv_mem : ∀ n, v n ∈ K := fun n ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    have hAv : ∀ n, A (v n) = v n := fun n ↦ Submodule.starProjection_eq_self_iff.mpr (hv_mem n)
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hv0 : v 0 = 0 := by simpa [hA0] using (hAv 0).symm
      have h1 := hv_norm 0
      rw [hv0, norm_zero] at h1
      exact zero_ne_one h1
    have hwA : A.numericalRadius = 1 := by
      refine le_antisymm (A.numericalRadius_le_opNorm.trans K.starProjection_norm_le) ?_
      have hle := A.norm_inner_apply_self_le_numericalRadius (v 0)
      rw [hv_norm 0, one_pow, mul_one, hAv 0, inner_self_eq_norm_sq_to_K, hv_norm 0,
        RCLike.ofReal_one, one_pow, norm_one] at hle
      exact hle
    have hBadj_tendsto : Filter.Tendsto (fun n ↦ ‖B.adjoint (v n)‖) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      have hsq : ‖B.adjoint (v n)‖ ^ 2 < ((n : ℝ) + 1)⁻¹ ^ 2 := by
        have h1 : ‖B.adjoint (v n)‖ ^ 2 = (⟪v n, T (v n)⟫_ℂ).re := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right,
            ContinuousLinearMap.adjoint_adjoint]
          rfl
        rw [h1]
        refine (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt ?_)
        refine (norm_inner_le_norm _ _).trans_lt ?_
        rw [hv_norm n, one_mul]
        exact hv_T n
      have hlt : ‖B.adjoint (v n)‖ < ((n : ℝ) + 1)⁻¹ := by
        nlinarith [norm_nonneg (B.adjoint (v n)), show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
      simpa [one_div] using hlt.le
    refine ⟨A, isSelfAdjoint_starProjection K, hA_ne,
      IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint hv_norm ?_ hBadj_tendsto⟩
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [hAv n, inner_self_eq_norm_sq_to_K, hv_norm n, RCLike.ofReal_one, one_pow, norm_one, hwA]
  · push Not at heig
    obtain ⟨x, hTx, hx0⟩ := heig
    have hBadj_x : B.adjoint x = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right,
        ContinuousLinearMap.adjoint_adjoint]
      change ⟪x, T x⟫_ℂ = 0
      simp [hTx]
    set u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hBadj_u : B.adjoint u = 0 := by simp [u, hBadj_x]
    let A : H →L[ℂ] H := InnerProductSpace.rankOne ℂ u u
    have hA_sa : IsSelfAdjoint A := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      exact InnerProductSpace.adjoint_rankOne u u
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hu0 : u = 0 := by
        have := congrArg (fun S : H →L[ℂ] H ↦ S u) hA0
        simpa [A, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu] using this
      rw [hu0, norm_zero] at hu
      exact zero_ne_one hu
    have hwA : A.numericalRadius = 1 := by
      rw [numericalRadius_rankOne, hu, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow,
        norm_one]
      norm_num
    refine ⟨A, hA_sa, hA_ne,
      IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint
        (x := fun _ ↦ u) (fun _ ↦ hu) ?_ ?_⟩
    · refine tendsto_const_nhds.congr fun _ ↦ ?_
      simp [A, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu, hwA]
    · simp [hBadj_u]

/-- **Self-adjoint invertibility via trivial strong orthogonal complement**: for a self-adjoint
operator `B : H →L[ℂ] H` on a complex Hilbert space, `B` is invertible (`IsUnit B`) if and only
if the only self-adjoint operator `A` satisfying `IsStrongNumericalRadiusOrthogonal A B` is `0`. -/
theorem forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_isUnit {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) :
    (∀ A : H →L[ℂ] H, IsSelfAdjoint A → IsStrongNumericalRadiusOrthogonal A B → A = 0) ↔
      IsUnit B := by
  refine ⟨fun hforall ↦ ?_, fun hunit A _ horth ↦ ?_⟩
  · by_contra hnot
    have hnot_sq : ¬ IsUnit (B * B.adjoint) := by
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      have hBB : B * B = (u : H →L[ℂ] H) := by simpa [hB.adjoint_eq] using hu_eq.symm
      have hcomm : (↑u⁻¹ : H →L[ℂ] H) * B = B * (↑u⁻¹ : H →L[ℂ] H) := by
        calc (↑u⁻¹ : H →L[ℂ] H) * B
            = ((↑u⁻¹ : H →L[ℂ] H) * B) * ((B * B) * (↑u⁻¹ : H →L[ℂ] H)) := by
                rw [hBB, Units.mul_inv, mul_one]
          _ = ((↑u⁻¹ : H →L[ℂ] H) * (B * B)) * (B * (↑u⁻¹ : H →L[ℂ] H)) := by
                simp only [mul_assoc]
          _ = B * (↑u⁻¹ : H →L[ℂ] H) := by rw [hBB, Units.inv_mul, one_mul]
      refine hnot ⟨⟨B, B * (↑u⁻¹ : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, hBB, Units.mul_inv]
      · rw [← hcomm, mul_assoc, hBB, Units.inv_mul]
    obtain ⟨A, hA_sa, hA_ne, hA_orth⟩ :=
      exists_selfAdjoint_ne_zero_orth_of_not_isUnit_mul_adjoint hnot_sq
    exact hA_ne (hforall A hA_sa hA_orth)
  · obtain ⟨u, rfl⟩ := hunit
    rw [isStrongNumericalRadiusOrthogonal_def] at horth
    have h0 := horth (-(↑u⁻¹ : H →L[ℂ] H) * A)
    have hcancel : A + (u : H →L[ℂ] H) * (-(↑u⁻¹ : H →L[ℂ] H) * A) = 0 := by
      rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
    rw [hcancel, numericalRadius_zero] at h0
    exact (numericalRadius_eq_zero_iff A).mp (le_antisymm h0 A.numericalRadius_nonneg)

end Spectral

end IsSelfAdjoint

namespace ContinuousLinearMap

section RightInverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Right-invertibility via trivial strong orthogonal complement**: for `B : H →L[ℂ] H` on a
complex Hilbert space, `B` admits a bounded right inverse (`∃ R, B * R = 1`) if and only if
the only operator `A` satisfying `IsStrongNumericalRadiusOrthogonal A B` is `0`. -/
theorem forall_isStrongNumericalRadiusOrthogonal_imp_eq_zero_iff_exists_rightInverse
    (B : H →L[ℂ] H) :
    (∀ A : H →L[ℂ] H, IsStrongNumericalRadiusOrthogonal A B → A = 0) ↔
      ∃ R : H →L[ℂ] H, B * R = 1 := by
  refine ⟨fun hforall ↦ ?_, fun ⟨R, hBR⟩ A horth ↦ ?_⟩
  · by_contra hnot
    have hnot_prod : ¬ IsUnit (B * B.adjoint) := by
      rintro ⟨u, hu⟩
      refine hnot ⟨B.adjoint * (↑u⁻¹ : H →L[ℂ] H), ?_⟩
      rw [← mul_assoc, ← hu, Units.mul_inv]
    obtain ⟨A, _, hA_ne, hA_orth⟩ :=
      IsSelfAdjoint.exists_selfAdjoint_ne_zero_orth_of_not_isUnit_mul_adjoint hnot_prod
    exact hA_ne (hforall A hA_orth)
  · rw [isStrongNumericalRadiusOrthogonal_def] at horth
    have h0 := horth (-(R * A))
    have hcancel : A + B * (-(R * A)) = 0 := by
      rw [mul_neg, ← mul_assoc, hBR, one_mul, add_neg_cancel]
    rw [hcancel, numericalRadius_zero] at h0
    exact (numericalRadius_eq_zero_iff A).mp (le_antisymm h0 A.numericalRadius_nonneg)

end RightInverse

/-! ### Rank-One Characterizations of Strong Numerical Radius Orthogonality -/

section RankOneChar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def phaseWindVec (x y : H) (δ : ℝ) : H :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (x + Complex.exp ((δ : ℂ) * Complex.I) • y)

omit [CompleteSpace H] in
private lemma norm_phaseWindVec {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    (δ : ℝ) : ‖phaseWindVec x y δ‖ = 1 := by
  have horth : ⟪x, Complex.exp ((δ : ℂ) * Complex.I) • y⟫_ℂ = 0 := by
    rw [inner_smul_right, hxy, mul_zero]
  have hsum_sq : ‖x + Complex.exp ((δ : ℂ) * Complex.I) • y‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, hx,
      norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hy]
    norm_num
  have hsq : ‖phaseWindVec x y δ‖ ^ 2 = 1 := by
    rw [phaseWindVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two, hsum_sq]
    norm_num
  nlinarith [norm_nonneg (phaseWindVec x y δ)]

omit [CompleteSpace H] in
private lemma orthonormal_inner_props {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 0) :
    ⟪y, x⟫_ℂ = 0 ∧ ⟪x, x⟫_ℂ = 1 ∧ ⟪y, y⟫_ℂ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_conj_symm, hxy, map_zero]
  · rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
  · rw [inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow]

omit [CompleteSpace H] in
private lemma inner_phaseWindVec_rankOne {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 0) (δ : ℝ) :
    ⟪phaseWindVec x y δ, (InnerProductSpace.rankOne ℂ x y) (phaseWindVec x y δ)⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
  obtain ⟨hyx, hxx, hyy⟩ := orthonormal_inner_props hx hy hxy
  have hz_x : ⟪phaseWindVec x y δ, x⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [phaseWindVec, inner_smul_left, inner_add_left, inner_smul_left, hxx, hyx,
      map_inv₀, Complex.conj_ofReal]
    ring
  have hy_z : ⟪y, phaseWindVec x y δ⟫_ℂ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) := by
    rw [phaseWindVec, inner_smul_right, inner_add_right, inner_smul_right, hyx, hyy]
    ring
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm, hz_x, hy_z, ← mul_assoc,
    ← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  push_cast
  ring

private lemma rankOne_perturbed_eq_rankOne_of_two_values {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    (D : H →L[ℂ] H) (α β : ℂ)
    (hDx : D x = α • y) (hDy : D y = β • y) (hDrange : ∀ z : H, ∃ φ : ℂ, D z = φ • y) :
    ∃ u₀ : H, ⟪u₀, x⟫_ℂ = 0 ∧ ⟪u₀, y⟫_ℂ = 0 ∧
      InnerProductSpace.rankOne ℂ y x + D =
        InnerProductSpace.rankOne ℂ y ((1 + star α) • x + star β • y + u₀) := by
  obtain ⟨hyx, hxx, hyy⟩ := orthonormal_inner_props hx hy hxy
  let f : H →L[ℂ] ℂ := (innerSL ℂ y).comp D
  have hDf : ∀ z : H, D z = f z • y := by
    intro z
    obtain ⟨φ, hφ⟩ := hDrange z
    have hf : f z = φ := by
      simp only [f, comp_apply, innerSL_apply_apply, hφ, inner_smul_right]
      rw [hyy, mul_one]
    rw [hf, hφ]
  let w : H := (ContinuousLinearMap.adjoint f) (1 : ℂ)
  have hw_inner : ∀ z : H, ⟪w, z⟫_ℂ = f z := by
    intro z
    simp [w, adjoint_inner_left]
  let u₀ : H := w - ⟪x, w⟫_ℂ • x - ⟪y, w⟫_ℂ • y
  have hu₀x : ⟪u₀, x⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp only [u₀, inner_sub_right, inner_smul_right, hxy, mul_zero, sub_zero]
    rw [hxx, mul_one, sub_self, map_zero]
  have hu₀y : ⟪u₀, y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    simp only [u₀, inner_sub_right, inner_smul_right, hyx, mul_zero, sub_zero]
    rw [hyy, mul_one, sub_self, map_zero]
  have hfx : f x = α := by
    simp only [f, comp_apply, innerSL_apply_apply, hDx, inner_smul_right]
    rw [hyy, mul_one]
  have hfy : f y = β := by
    simp only [f, comp_apply, innerSL_apply_apply, hDy, inner_smul_right]
    rw [hyy, mul_one]
  have hxw : ⟪x, w⟫_ℂ = star α := by
    rw [← inner_conj_symm, hw_inner x, hfx, Complex.star_def]
  have hyw : ⟪y, w⟫_ℂ = star β := by
    rw [← inner_conj_symm, hw_inner y, hfy, Complex.star_def]
  have hw_decomp : (1 + star α) • x + star β • y + u₀ = x + w := by
    simp only [u₀, hxw, hyw]
    module
  refine ⟨u₀, hu₀x, hu₀y, ?_⟩
  rw [hw_decomp]
  ext z
  simp only [add_apply, InnerProductSpace.rankOne_apply, hDf z, ← hw_inner z, inner_add_left,
    add_smul]

/-- **Rank-one characterization of strong numerical radius orthogonality**: for orthonormal vectors
`x, y : H` (`‖x‖ = 1`, `‖y‖ = 1`, `⟪x, y⟫_ℂ = 0`) and `A : H →L[ℂ] H`,
`IsStrongNumericalRadiusOrthogonal (InnerProductSpace.rankOne ℂ x y) A` holds if and only if
`A.adjoint x = c • A.adjoint y` for some `c : ℂ` with `‖c‖ ≤ 1`. -/
theorem isStrongNumericalRadiusOrthogonal_rankOne_iff {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 0) (A : H →L[ℂ] H) :
    IsStrongNumericalRadiusOrthogonal (InnerProductSpace.rankOne ℂ x y) A ↔
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ A.adjoint x = c • A.adjoint y := by
  obtain ⟨hyx, hxx, hyy⟩ := orthonormal_inner_props hx hy hxy
  have hwR : (InnerProductSpace.rankOne ℂ x y).numericalRadius = 1 / 2 := by
    rw [numericalRadius_rankOne, hx, hy, hyx, norm_zero]
    norm_num
  rw [isStrongNumericalRadiusOrthogonal_def]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc_norm, hAc⟩ ↦ ?_⟩
  · by_cases hAx0 : A.adjoint x = 0
    · exact ⟨0, by norm_num, by simp [hAx0]⟩
    · by_cases hspan : A.adjoint x ∈ Submodule.span ℂ ({A.adjoint y} : Set H)
      · rw [Submodule.mem_span_singleton] at hspan
        obtain ⟨c, hc⟩ := hspan
        refine ⟨c, ?_, hc.symm⟩
        by_contra hgt
        push Not at hgt
        have hc_ne : c ≠ 0 := by intro h0; subst h0; norm_num at hgt
        have hAy_ne : A.adjoint y ≠ 0 := by
          intro h0; apply hAx0; rw [← hc, h0, smul_zero]
        let D0 : H →L[ℂ] H := TauCeti.rankOneDivNormSq ℂ ((-c⁻¹) • y) (A.adjoint y)
        have hD0_Ay : D0 (A.adjoint y) = (-c⁻¹) • y :=
          TauCeti.rankOneDivNormSq_apply_self _ hAy_ne
        have hD0_Ax : D0 (A.adjoint x) = (-1 : ℂ) • y := by
          rw [← hc, map_smul, hD0_Ay, smul_smul, mul_neg, mul_inv_cancel₀ hc_ne]
        obtain ⟨u₀, hu₀x, hu₀y, hdecomp⟩ :=
          rankOne_perturbed_eq_rankOne_of_two_values hx hy hxy (D0.comp A.adjoint)
            (-1) (-c⁻¹) (by simpa using hD0_Ax) (by simpa using hD0_Ay)
            (fun z ↦ ⟨(((‖A.adjoint y‖ : ℂ) ^ 2)⁻¹ * ⟪A.adjoint y, A.adjoint z⟫_ℂ) * (-c⁻¹), by
              simp [D0, TauCeti.rankOneDivNormSq_apply, mul_smul]⟩)
        have h1_lt : 1 < ‖c‖ := hgt
        have hinv_lt : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1_lt
        let t : ℝ := min (1 / 2) ((1 - ‖c‖⁻¹) / (1 + ‖u₀‖ ^ 2))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        have ht_le : t ≤ (1 - ‖c‖⁻¹) / (1 + ‖u₀‖ ^ 2) := min_le_right _ _
        let Ct : H →L[ℂ] H := ((t : ℂ) • D0).adjoint
        have hCt_adj : Ct.adjoint = (t : ℂ) • D0 := ContinuousLinearMap.adjoint_adjoint _
        have hrad_eq : (InnerProductSpace.rankOne ℂ x y + A * Ct).numericalRadius =
            (InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint)).numericalRadius := by
          rw [← numericalRadius_adjoint]
          congr 1
          rw [map_add, InnerProductSpace.adjoint_rankOne, mul_def, adjoint_comp, hCt_adj]
          ext z; simp
        have hscale_eq : InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint) =
            InnerProductSpace.rankOne ℂ y
              (((1 - t : ℝ) : ℂ) • x + ((-(t : ℂ) * star c⁻¹) • y + (t : ℂ) • u₀)) := by
          have hlin : InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint) =
              ((1 - t : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ y x +
                (t : ℂ) • (InnerProductSpace.rankOne ℂ y x + D0.comp A.adjoint) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one]
            module
          rw [hlin, hdecomp]
          ext z
          simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_add_left,
            inner_smul_left, star_neg, star_one, add_neg_cancel, zero_smul, zero_add,
            map_neg, map_mul, Complex.conj_ofReal, add_smul, smul_smul]
          simp only [Complex.ofReal_sub, Complex.ofReal_one]
          module
        have hle := h Ct
        rw [hwR, hrad_eq, hscale_eq, numericalRadius_rankOne, hy] at hle
        have hxu₀ : ⟪x, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₀x, map_zero]
        have hyu₀ : ⟪y, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₀y, map_zero]
        set wvec : H := ((1 - t : ℝ) : ℂ) • x + ((-(t : ℂ) * star c⁻¹) • y + (t : ℂ) • u₀)
        have hinner_wy : ⟪wvec, y⟫_ℂ = -(t : ℂ) * c⁻¹ := by
          have hstar_coeff : (starRingEnd ℂ) (-(t : ℂ) * star c⁻¹) = -(t : ℂ) * c⁻¹ := by
            simp
          simp only [wvec, inner_add_left, inner_smul_left, hxy, hyy, hu₀y, Complex.conj_ofReal,
            hstar_coeff]
          ring
        have hwvec_sq : ‖wvec‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 * ‖c‖⁻¹ ^ 2 + t ^ 2 * ‖u₀‖ ^ 2 := by
          have ho1 : ⟪((1 - t : ℝ) : ℂ) • x,
              (-(t : ℂ) * star c⁻¹) • y + (t : ℂ) • u₀⟫_ℂ = 0 := by
            simp only [inner_add_right, inner_smul_left, inner_smul_right, hxy, hxu₀, mul_zero,
              add_zero]
          have ho2 : ⟪(-(t : ℂ) * star c⁻¹) • y, (t : ℂ) • u₀⟫_ℂ = 0 := by
            simp only [inner_smul_left, inner_smul_right, hyu₀, mul_zero]
          have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho1,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho2,
            norm_smul, norm_smul, norm_smul, hx, hy, mul_one, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith),
            norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
            norm_star, norm_inv]
          ring
        have hnorm_wy : ‖⟪wvec, y⟫_ℂ‖ = t * ‖c‖⁻¹ := by
          rw [hinner_wy, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
            norm_inv]
        rw [one_mul, hnorm_wy] at hle
        have hsqrt_ge : 1 - t * ‖c‖⁻¹ ≤ ‖wvec‖ := by linarith
        have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
        have hnonneg : 0 ≤ 1 - t * ‖c‖⁻¹ := by
          have : t * ‖c‖⁻¹ ≤ 1 * 1 :=
            mul_le_mul (by linarith) hinv_lt.le (inv_nonneg.mpr (norm_nonneg c)) zero_le_one
          linarith
        have hsq_ge : (1 - t * ‖c‖⁻¹) ^ 2 ≤ ‖wvec‖ ^ 2 := pow_le_pow_left₀ hnonneg hsqrt_ge 2
        rw [hwvec_sq] at hsq_ge
        have hbound : t * (1 + ‖u₀‖ ^ 2) ≤ 1 - ‖c‖⁻¹ :=
          (le_div_iff₀ (by positivity)).mp ht_le
        have hbound_t : t * (t * (1 + ‖u₀‖ ^ 2)) ≤ t * (1 - ‖c‖⁻¹) :=
          mul_le_mul_of_nonneg_left hbound ht_pos.le
        have hpos_t : 0 < t * (1 - ‖c‖⁻¹) := mul_pos ht_pos (by linarith)
        nlinarith
      · exfalso
        let F : Submodule ℂ H := Submodule.span ℂ ({A.adjoint y} : Set H)
        have : FiniteDimensional ℂ F :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
        let v : H := A.adjoint x - F.starProjection (A.adjoint x)
        have hv_ne : v ≠ 0 := by
          intro hv0
          exact hspan (F.starProjection_eq_self_iff.mp (sub_eq_zero.mp hv0).symm)
        have hv_Ay : ⟪v, A.adjoint y⟫_ℂ = 0 :=
          F.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self _)
        have hv_Ax : ⟪v, A.adjoint x⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          have hdecomp_v : A.adjoint x = F.starProjection (A.adjoint x) + v :=
            (add_sub_cancel _ _).symm
          have hv_proj : ⟪v, F.starProjection (A.adjoint x)⟫_ℂ = 0 :=
            F.starProjection_inner_eq_zero _ _ (F.starProjection_apply_mem _)
          conv_lhs => rw [hdecomp_v]
          rw [inner_add_right, hv_proj, zero_add, inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
        let D0 : H →L[ℂ] H := TauCeti.rankOneDivNormSq ℂ (-y) v
        have hD0_Ax : D0 (A.adjoint x) = (-1 : ℂ) • y := by
          rw [TauCeti.rankOneDivNormSq_apply, hv_Ax, Complex.ofReal_pow]
          have hne : ((‖v‖ : ℂ) ^ 2) ≠ 0 :=
            pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv_ne)
          exact (congrArg (· • (-y)) (inv_mul_cancel₀ hne)).trans
            ((one_smul ℂ (-y)).trans (neg_one_smul ℂ y).symm)
        have hD0_Ay : D0 (A.adjoint y) = 0 := by
          simp [D0, TauCeti.rankOneDivNormSq_apply, hv_Ay]
        obtain ⟨u₀, hu₀x, hu₀y, hdecomp⟩ :=
          rankOne_perturbed_eq_rankOne_of_two_values hx hy hxy (D0.comp A.adjoint)
            (-1) 0 (by simpa using hD0_Ax) (by simpa using hD0_Ay)
            (fun z ↦ ⟨-(((‖v‖ : ℂ) ^ 2)⁻¹ * ⟪v, A.adjoint z⟫_ℂ), by
              simp [D0, TauCeti.rankOneDivNormSq_apply, neg_smul]⟩)
        let t : ℝ := min (1 / 2) (1 / (1 + ‖u₀‖ ^ 2))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_le : t ≤ 1 / (1 + ‖u₀‖ ^ 2) := min_le_right _ _
        let Ct : H →L[ℂ] H := ((t : ℂ) • D0).adjoint
        have hCt_adj : Ct.adjoint = (t : ℂ) • D0 := ContinuousLinearMap.adjoint_adjoint _
        have hrad_eq : (InnerProductSpace.rankOne ℂ x y + A * Ct).numericalRadius =
            (InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint)).numericalRadius := by
          rw [← numericalRadius_adjoint]
          congr 1
          rw [map_add, InnerProductSpace.adjoint_rankOne, mul_def, adjoint_comp, hCt_adj]
          ext z; simp
        have hscale_eq : InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint) =
            InnerProductSpace.rankOne ℂ y (((1 - t : ℝ) : ℂ) • x + (t : ℂ) • u₀) := by
          have hlin : InnerProductSpace.rankOne ℂ y x + (t : ℂ) • (D0.comp A.adjoint) =
              ((1 - t : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ y x +
                (t : ℂ) • (InnerProductSpace.rankOne ℂ y x + D0.comp A.adjoint) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one]
            module
          rw [hlin, hdecomp]
          ext z
          simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_add_left,
            inner_smul_left, star_neg, star_one, add_neg_cancel, zero_smul, star_zero, zero_add,
            Complex.conj_ofReal, add_smul, smul_smul]
        have hle := h Ct
        rw [hwR, hrad_eq, hscale_eq, numericalRadius_rankOne, hy] at hle
        have hxu₀ : ⟪x, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₀x, map_zero]
        set wvec : H := ((1 - t : ℝ) : ℂ) • x + (t : ℂ) • u₀
        have hinner_wy : ⟪wvec, y⟫_ℂ = 0 := by
          simp only [wvec, inner_add_left, inner_smul_left, hxy, hu₀y, mul_zero, zero_add]
        have hwvec_sq : ‖wvec‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 * ‖u₀‖ ^ 2 := by
          have ho1 : ⟪((1 - t : ℝ) : ℂ) • x, (t : ℂ) • u₀⟫_ℂ = 0 := by
            simp only [inner_smul_left, inner_smul_right, hxu₀, mul_zero]
          have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho1,
            norm_smul, norm_smul, hx, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          ring
        rw [one_mul, hinner_wy, norm_zero, add_zero] at hle
        have h1_le_wvec : 1 ≤ ‖wvec‖ := by linarith
        have hsq_ge : 1 ≤ ‖wvec‖ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one h1_le_wvec 2
        rw [hwvec_sq] at hsq_ge
        have hbound : t * (1 + ‖u₀‖ ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht_le
        have hbound_t : t * (t * (1 + ‖u₀‖ ^ 2)) ≤ t * 1 :=
          mul_le_mul_of_nonneg_left hbound ht_pos.le
        nlinarith
  · intro C
    rw [hwR]
    let p : ℂ := ⟪A.adjoint y, C x⟫_ℂ
    let q : ℂ := ⟪A.adjoint y, C y⟫_ℂ
    let P : ℂ → ℂ := fun ζ ↦ 1 + (ζ + star c) * (q + p * ζ)
    have hP_diff : Differentiable ℂ P := by fun_prop
    obtain ⟨ζ, hζ_front, hζ_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ hP_diff.diffContOnCl
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ_front
    rw [closure_ball (0 : ℂ) one_ne_zero] at hζ_max
    have hcenter_mem : -star c ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_star]
      exact hc_norm
    have h1_le_Pζ : 1 ≤ ‖P ζ‖ := by
      have hmax : ‖P (-star c)‖ ≤ ‖P ζ‖ := hζ_max hcenter_mem
      simpa [P] using hmax
    set δ : ℝ := -Complex.arg ζ
    have hζ_exp : Complex.exp (-(δ : ℂ) * Complex.I) = ζ := by
      have harg := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_front, Complex.ofReal_one, one_mul] at harg
      simpa [δ] using harg
    have hζ_conj_exp : Complex.exp ((δ : ℂ) * Complex.I) = star ζ := by
      have hneg : Complex.exp (-(δ : ℂ) * Complex.I) =
          Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
        push_cast
        rfl
      have hstar := star_exp_real_mul_I (-δ)
      rw [← hneg, hζ_exp, Complex.ofReal_neg, neg_neg] at hstar
      exact hstar.symm
    have hζ_mul_star : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_front]
      norm_num
    have hinner_val :
        2 * Complex.exp (-(δ : ℂ) * Complex.I) *
          ⟪phaseWindVec x y δ, (InnerProductSpace.rankOne ℂ x y + A * C) (phaseWindVec x y δ)⟫_ℂ =
        P ζ := by
      rw [add_apply, mul_def, comp_apply, inner_add_right, inner_phaseWindVec_rankOne hx hy hxy δ,
        ← adjoint_inner_left]
      have hAdj_z : A.adjoint (phaseWindVec x y δ) =
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (c + star ζ)) • A.adjoint y := by
        rw [phaseWindVec, map_smul, map_add, map_smul, hAc, hζ_conj_exp, ← add_smul, smul_smul]
      have hCz : C (phaseWindVec x y δ) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (C x + star ζ • C y) := by
        rw [phaseWindVec, map_smul, map_add, map_smul, hζ_conj_exp]
      rw [hAdj_z, hCz, inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right]
      have hsqrt_inv :
          star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv_rev, ← Complex.ofReal_mul,
          Real.mul_self_sqrt zero_le_two]
        push_cast
        ring
      have hprod1 :
          2 * Complex.exp (-(δ : ℂ) * Complex.I) *
            (((1 / 2 : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) = 1 := by
        rw [hζ_exp, hζ_conj_exp]
        calc 2 * ζ * (((1 / 2 : ℝ) : ℂ) * star ζ) = ζ * star ζ := by push_cast; ring
          _ = 1 := hζ_mul_star
      rw [mul_add, hprod1, hζ_exp]
      have hprod2 :
          2 * ζ *
            (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (c + star ζ)) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (⟪A.adjoint y, C x⟫_ℂ + star ζ * ⟪A.adjoint y, C y⟫_ℂ))) =
          (ζ + star c) * (q + p * ζ) := by
        have hreassoc :
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (c + star ζ)) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (⟪A.adjoint y, C x⟫_ℂ + star ζ * ⟪A.adjoint y, C y⟫_ℂ)) =
            (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (c + star ζ) * (p + star ζ * q)) := by
          rw [star_mul]
          ring
        rw [hreassoc, hsqrt_inv, star_add, star_star]
        calc 2 * ζ * (((1 / 2 : ℝ) : ℂ) * ((star c + ζ) * (p + star ζ * q)))
            = (ζ + star c) * (p * ζ + (ζ * star ζ) * q) := by push_cast; ring
          _ = (ζ + star c) * (q + p * ζ) := by rw [hζ_mul_star]; ring
      exact congrArg (1 + ·) hprod2
    have hnorm_exp : ‖Complex.exp (-(δ : ℂ) * Complex.I)‖ = 1 := by
      rw [hζ_exp, hζ_front]
    have hnorm_inner :
        2 * ‖⟪phaseWindVec x y δ,
          (InnerProductSpace.rankOne ℂ x y + A * C) (phaseWindVec x y δ)⟫_ℂ‖ = ‖P ζ‖ := by
      rw [← hinner_val, norm_mul, norm_mul, Complex.norm_ofNat, hnorm_exp, mul_one]
    have hle_rad :=
      (InnerProductSpace.rankOne ℂ x y + A * C).norm_inner_apply_self_le_numericalRadius
        (phaseWindVec x y δ)
    rw [norm_phaseWindVec hx hy hxy δ, one_pow, mul_one] at hle_rad
    linarith

/-- **Linear-dependence and norm-domination characterization**: for orthonormal vectors `x, y : H`
and `A : H →L[ℂ] H`, `IsStrongNumericalRadiusOrthogonal (InnerProductSpace.rankOne ℂ x y) A`
holds if and only if `A.adjoint x` and `A.adjoint y` are linearly dependent over `ℂ` and
`‖A.adjoint x‖ ≤ ‖A.adjoint y‖`. -/
theorem isStrongNumericalRadiusOrthogonal_rankOne_iff_norm_le {x y : H} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) (A : H →L[ℂ] H) :
    IsStrongNumericalRadiusOrthogonal (InnerProductSpace.rankOne ℂ x y) A ↔
      ¬ LinearIndependent ℂ ![A.adjoint x, A.adjoint y] ∧ ‖A.adjoint x‖ ≤ ‖A.adjoint y‖ := by
  rw [isStrongNumericalRadiusOrthogonal_rankOne_iff hx hy hxy A]
  set u : H := A.adjoint x
  set v : H := A.adjoint y
  refine ⟨fun ⟨c, hc, huc⟩ ↦ ⟨fun hli ↦ ?_, ?_⟩, fun ⟨hnotli, hnorm⟩ ↦ ?_⟩
  · have hsum : ∑ i : Fin 2, (![1, -c] i) • (![u, v] i) = 0 := by
      simp [Fin.sum_univ_two, huc, neg_smul]
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -c] hsum 0
    simp at h0
  · rw [huc, norm_smul]
    calc ‖c‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  · by_cases hv : v = 0
    · have hu : u = 0 := norm_le_zero_iff.mp (by simpa [hv] using hnorm)
      exact ⟨0, by norm_num, by simp [hu]⟩
    · rw [Fintype.not_linearIndependent_iff] at hnotli
      obtain ⟨g, hsum, i, hgi⟩ := hnotli
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hg0 : g 0 ≠ 0 := by
        intro hg0
        rw [hg0, zero_smul, zero_add] at hsum
        have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
        fin_cases i <;> contradiction
      let c : ℂ := -(g 0)⁻¹ * g 1
      have huc : u = c • v := by
        have h1 : g 0 • u = (-g 1) • v := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hsum
        calc u = ((g 0)⁻¹ * g 0) • u := by rw [inv_mul_cancel₀ hg0, one_smul]
          _ = (g 0)⁻¹ • (g 0 • u) := (smul_smul _ _ _).symm
          _ = (g 0)⁻¹ • ((-g 1) • v) := by rw [h1]
          _ = c • v := by simp [c, smul_smul, neg_mul]
      refine ⟨c, ?_, huc⟩
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [huc, norm_smul] at hnorm
      exact (mul_le_iff_le_one_left hv_pos).mp hnorm

end RankOneChar

end ContinuousLinearMap
