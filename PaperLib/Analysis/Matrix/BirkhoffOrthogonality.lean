module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.NumericalRange
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Birkhoff--James Orthogonality for Matrices

This module establishes the local neighborhood characterization of Birkhoff--James orthogonality in
general seminormed spaces over `ℝ` or `ℂ`, together with the Li--Schneider characterization of
Birkhoff--James orthogonality for rectangular matrices under the Euclidean spectral operator norm
`Matrix.Norms.L2Operator`, dimension-free and coordinate specializations, the `1 × 1` zero-left
sharpness counterexample, and concrete `2 × 2` positive and negative witnesses.

## Main declarations

* `NormedSpace.isBirkhoffOrthogonal_iff_eventually_norm_le`: local equivalence reducing
  `IsBirkhoffOrthogonal 𝕜 x y` to `‖x‖ ≤ ‖x + γ • y‖` on an open ball `‖γ‖ < ε`.
* `Matrix.isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm`: Li--Schneider theorem for
  nonzero matrices `A B : Matrix (Fin m) (Fin n) 𝕜` over `[RCLike 𝕜]`, characterizing
  `IsBirkhoffOrthogonal 𝕜 A B` by unit vectors `x, y` satisfying `⟪x, A.toEuclideanLin y⟫_𝕜 = ‖A‖`
  and `⟪x, B.toEuclideanLin y⟫_𝕜 = 0`.
* `Matrix.isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm_of_dims`: extension allowing
  `A = 0` whenever `[NeZero m] [NeZero n]` and `1 < m ∨ 1 < n ∨ B = 0`.
* `Matrix.isBirkhoffOrthogonal_real_iff_exists_unit_dotProduct_eq_l2_opNorm`: coordinate dot-product
  specialization over `ℝ`.
* `Matrix.exists_isBirkhoffOrthogonal_not_exists_unit_inner_fin_one`: `1 × 1` sharpness
  counterexample with `A = 0` and `B = 1`.
* `Matrix.isBirkhoffOrthogonal_one_diagonal_fin_two`,
  `Matrix.not_isBirkhoffOrthogonal_one_one_fin_two`: concrete `Fin 2 × Fin 2` positive and
  negative witnesses.

## References

* Pierre Clare, Chi-Kwong Li, Edward Poon, Eric Swartz, *Noncommutative distances on graphs: An
  explicit approach via Birkhoff-James orthogonality*, arXiv:2409.04146 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace NormedSpace

/-- **Local equivalence of Birkhoff--James orthogonality**: in a seminormed space over `RCLike 𝕜`,
`x` is Birkhoff--James orthogonal to `y` if and only if `‖x‖ ≤ ‖x + γ • y‖` holds for all scalars
`γ` in some ball `‖γ‖ < ε`. -/
theorem isBirkhoffOrthogonal_iff_eventually_norm_le
    {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {x y : E} :
    IsBirkhoffOrthogonal 𝕜 x y ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ γ : 𝕜, ‖γ‖ < ε → ‖x‖ ≤ ‖x + γ • y‖ := by
  rw [isBirkhoffOrthogonal_def]
  refine ⟨fun h ↦ ⟨1, zero_lt_one, fun γ _ ↦ h γ⟩, ?_⟩
  rintro ⟨ε, hε, hloc⟩ c
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (‖c‖ / ε))
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hN_ge : 1 ≤ N := by exact_mod_cast hN1.le
  have hN_cast_ne : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  let γ : 𝕜 := (N : 𝕜)⁻¹ * c
  have hγ : ‖γ‖ < ε := by
    have hc_lt : ‖c‖ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hN)
    rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_lt_iff₀ hNpos]
    simpa [mul_comm] using hc_lt
  have hlocγ := hloc γ hγ
  have hNγ : (N : 𝕜) * γ = c := mul_inv_cancel_left₀ hN_cast_ne c
  have hpred : (N : 𝕜) - 1 = ((N - 1 : ℕ) : 𝕜) := by
    rw [Nat.cast_sub hN_ge, Nat.cast_one]
  have hsum : (N : 𝕜) • (x + γ • y) = ((N - 1 : ℕ) : 𝕜) • x + (x + c • y) := by
    rw [smul_add, smul_smul, hNγ, ← hpred, sub_smul, one_smul]
    abel
  have hmul : (N : ℝ) * ‖x‖ ≤ (N : ℝ) * ‖x + γ • y‖ :=
    mul_le_mul_of_nonneg_left hlocγ hNpos.le
  have hnorm_lhs : (N : ℝ) * ‖x + γ • y‖ = ‖(N : 𝕜) • (x + γ • y)‖ := by
    rw [norm_smul, RCLike.norm_natCast]
  have hnorm_rhs : ‖((N - 1 : ℕ) : 𝕜) • x + (x + c • y)‖ ≤
      ((N : ℝ) - 1) * ‖x‖ + ‖x + c • y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, RCLike.norm_natCast, Nat.cast_sub hN_ge, Nat.cast_one]
  linarith [hsum ▸ hnorm_lhs ▸ hmul, hnorm_rhs]

end NormedSpace

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

section Helpers

private lemma neZero_dims_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) : m ≠ 0 ∧ n ≠ 0 := by
  refine ⟨fun hm ↦ hA ?_, fun hn ↦ hA ?_⟩
  · subst hm; exact Subsingleton.elim _ _
  · subst hn; exact Subsingleton.elim _ _

private lemma norm_toEuclideanLin_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ :=
  A.l2_opNorm_mulVec y

private lemma mem_eigenspace_conjTranspose_mul_self_of_norm_eq
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} {w : EuclideanSpace 𝕜 (Fin n)}
    (hw : ‖A.toEuclideanLin w‖ = ‖A‖ * ‖w‖) :
    w ∈ Module.End.eigenspace (Aᴴ * A).toEuclideanLin ((‖A‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Module.End.mem_eigenspace_iff]
  let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    ((‖A‖ ^ 2 : ℝ) : 𝕜) • LinearMap.id - (Aᴴ * A).toEuclideanLin
  suffices hTw : T w = 0 by
    have hsub : ((‖A‖ ^ 2 : ℝ) : 𝕜) • w - (Aᴴ * A).toEuclideanLin w = 0 := hTw
    exact (sub_eq_zero.mp hsub).symm
  have hre (z : EuclideanSpace 𝕜 (Fin n)) :
      RCLike.re ⟪z, T z⟫_𝕜 = ‖A‖ ^ 2 * ‖z‖ ^ 2 - ‖A.toEuclideanLin z‖ ^ 2 := by
    have hgram : ⟪z, (Aᴴ * A).toEuclideanLin z⟫_𝕜 = ⟪A.toEuclideanLin z, A.toEuclideanLin z⟫_𝕜 := by
      simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
        (A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) 𝕜) z).symm
    change RCLike.re ⟪z, ((‖A‖ ^ 2 : ℝ) : 𝕜) • z - (Aᴴ * A).toEuclideanLin z⟫_𝕜 = _
    rw [inner_sub_right, inner_smul_right, hgram, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_sub, RCLike.ofReal_re]
  have hnonneg (z : EuclideanSpace 𝕜 (Fin n)) : 0 ≤ RCLike.re ⟪z, T z⟫_𝕜 := by
    rw [hre z]
    have hle : ‖A.toEuclideanLin z‖ ≤ ‖A‖ * ‖z‖ := norm_toEuclideanLin_le A z
    have hsq : ‖A.toEuclideanLin z‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [show (‖A‖ * ‖z‖) ^ 2 = ‖A‖ ^ 2 * ‖z‖ ^ 2 by ring]
  have hsymm : T.IsSymmetric := by
    have hH : (Aᴴ * A).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A)
    intro x y
    change ⟪((‖A‖ ^ 2 : ℝ) : 𝕜) • x - (Aᴴ * A).toEuclideanLin x, y⟫_𝕜 =
      ⟪x, ((‖A‖ ^ 2 : ℝ) : 𝕜) • y - (Aᴴ * A).toEuclideanLin y⟫_𝕜
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal, hH x y]
  let u : EuclideanSpace 𝕜 (Fin n) := T w
  by_contra hu
  have hb_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hw0 : RCLike.re ⟪w, T w⟫_𝕜 = 0 := by
    rw [hre w, hw]
    ring
  let a : ℝ := RCLike.re ⟪u, T u⟫_𝕜
  let b : ℝ := ‖u‖ ^ 2
  let t : ℝ := -b / (a + 1)
  have hpert := hnonneg (w + (t : 𝕜) • u)
  have huTw : ⟪u, T w⟫_𝕜 = (b : 𝕜) := by
    change ⟪u, u⟫_𝕜 = (b : 𝕜)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  have hwTu : ⟪w, T u⟫_𝕜 = (b : 𝕜) := by
    rw [← hsymm w u]
    change ⟪u, u⟫_𝕜 = (b : 𝕜)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  have hexp : RCLike.re ⟪w + (t : 𝕜) • u, T (w + (t : 𝕜) • u)⟫_𝕜 = 2 * t * b + t ^ 2 * a := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_ofReal, hwTu, huTw,
      map_add, map_add, map_add, hw0]
    simp only [RCLike.re_ofReal_mul, RCLike.ofReal_re]
    ring
  rw [hexp] at hpert
  have ha1 : 0 < a + 1 := by linarith [hnonneg u]
  have hneg : 2 * t * b + t ^ 2 * a < 0 := by
    have hle : 2 * t * b + t ^ 2 * a ≤ 2 * t * b + t ^ 2 * (a + 1) := by
      nlinarith [sq_nonneg t]
    have hcalc : 2 * t * b + t ^ 2 * (a + 1) = -(b ^ 2 / (a + 1)) := by
      dsimp only [t]
      field_simp [ha1.ne']
      ring
    have hquot_pos : 0 < b ^ 2 / (a + 1) := div_pos (sq_pos_of_pos hb_pos) ha1
    linarith
  linarith

private lemma inner_compression_eq
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜)
    (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
    (w : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))) :
    ⟪w, (Matrix.of fun i j ↦
        ⟪(b i : EuclideanSpace 𝕜 (Fin n)),
          (Aᴴ * B).toEuclideanLin (b j : EuclideanSpace 𝕜 (Fin n))⟫_𝕜).toEuclideanLin w⟫_𝕜 =
      ⟪A.toEuclideanLin (b.repr.symm w : EuclideanSpace 𝕜 (Fin n)),
        B.toEuclideanLin (b.repr.symm w : EuclideanSpace 𝕜 (Fin n))⟫_𝕜 := by
  have hsum : (b.repr.symm w : EuclideanSpace 𝕜 (Fin n)) =
      ∑ j, w j • (b j : EuclideanSpace 𝕜 (Fin n)) := by
    rw [← b.sum_repr_symm w, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  have hadj : ⟪A.toEuclideanLin (b.repr.symm w : EuclideanSpace 𝕜 (Fin n)),
      B.toEuclideanLin (b.repr.symm w : EuclideanSpace 𝕜 (Fin n))⟫_𝕜 =
      ⟪(b.repr.symm w : EuclideanSpace 𝕜 (Fin n)),
        (Aᴴ * B).toEuclideanLin (b.repr.symm w : EuclideanSpace 𝕜 (Fin n))⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hadj, hsum, map_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right, sum_inner, inner_smul_left]
  rw [PiLp.inner_apply]
  simp only [toLpLin_apply, mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply,
    ← RCLike.star_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_unit_mul_re_pos_of_zero_notMem_numericalRange
    {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} [NeZero k]
    (C : Matrix (Fin k) (Fin k) 𝕜) (h0 : (0 : 𝕜) ∉ C.numericalRange) :
    ∃ η : 𝕜, ‖η‖ = 1 ∧ ∀ z ∈ C.numericalRange, 0 < RCLike.re (η * z) := by
  classical
  rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
  · have hreal (z : 𝕜) : ((RCLike.re z : ℝ) : 𝕜) = z := by
      simpa [hI] using RCLike.re_add_im z
    have hre_ne (z : 𝕜) (hz : z ∈ C.numericalRange) : RCLike.re z ≠ 0 := by
      intro hzr
      apply h0
      have hz0 : z = 0 := by rw [← hreal z, hzr, RCLike.ofReal_zero]
      rwa [← hz0]
    let q : EuclideanSpace 𝕜 (Fin k) → ℝ := fun w ↦ RCLike.re ⟪w, C.toEuclideanLin w⟫_𝕜
    have hq_cont : Continuous q := by
      change Continuous fun w ↦ RCLike.re ⟪w, C.toEuclideanLin w⟫_𝕜
      exact RCLike.continuous_re.comp
        (continuous_id.inner (toEuclideanLin C).continuous_of_finiteDimensional)
    have hsame_sign :
        (∀ z ∈ C.numericalRange, 0 < RCLike.re z) ∨
          (∀ z ∈ C.numericalRange, RCLike.re z < 0) := by
      by_contra hsplit
      rw [not_or] at hsplit
      push Not at hsplit
      obtain ⟨⟨z₂, hz₂, hle₂⟩, ⟨z₁, hz₁, hle₁⟩⟩ := hsplit
      have hz₂_neg : RCLike.re z₂ < 0 := lt_of_le_of_ne hle₂ (hre_ne z₂ hz₂)
      have hz₁_pos : 0 < RCLike.re z₁ := lt_of_le_of_ne hle₁ (hre_ne z₁ hz₁).symm
      rw [mem_numericalRange_iff] at hz₁ hz₂
      obtain ⟨w₁, hw₁, rfl⟩ := hz₁
      obtain ⟨w₂, hw₂, rfl⟩ := hz₂
      let p : ℝ → EuclideanSpace 𝕜 (Fin k) :=
        fun t ↦ ((1 - t : ℝ) : 𝕜) • w₂ + (t : 𝕜) • w₁
      have hp_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ≠ 0 := by
        intro t ht hpt
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp only [p, sub_zero, RCLike.ofReal_one, one_smul, RCLike.ofReal_zero, zero_smul,
            add_zero] at hpt
          simp [hpt] at hw₂
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp only [p, sub_self, RCLike.ofReal_zero, zero_smul, RCLike.ofReal_one, one_smul,
              zero_add] at hpt
            simp [hpt] at hw₁
          · have htc : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht0.ne'
            have hw1_eq : w₁ = (-((1 - t) / t : ℝ) : 𝕜) • w₂ := by
              have h1 : (t : 𝕜) • w₁ = -(((1 - t : ℝ) : 𝕜) • w₂) := eq_neg_of_add_eq_zero_right hpt
              calc w₁ = (t : 𝕜)⁻¹ • ((t : 𝕜) • w₁) := (inv_smul_smul₀ htc w₁).symm
                _ = (t : 𝕜)⁻¹ • (-(((1 - t : ℝ) : 𝕜) • w₂)) := by rw [h1]
                _ = (-((1 - t) / t : ℝ) : 𝕜) • w₂ := by
                    rw [smul_neg, smul_smul, ← neg_smul]
                    congr 1
                    push_cast
                    ring
            have hnorm1 : (1 : ℝ) = (1 - t) / t := by
              have hn := congrArg norm hw1_eq
              rw [hw₁, norm_smul, hw₂, mul_one, norm_neg, RCLike.norm_ofReal,
                abs_of_pos (div_pos (sub_pos.mpr ht1) ht0)] at hn
              exact hn
            have ht_half : t = 1 / 2 := by
              have hmul : 1 * t = 1 - t := (eq_div_iff ht0.ne').mp hnorm1
              linarith
            have hw1_neg : w₁ = -w₂ := by
              rw [hw1_eq, ht_half]
              norm_num
            have hq_eq : q w₁ = q w₂ := by
              simp [q, hw1_neg]
            linarith
      let g : ℝ → ℝ := fun t ↦ q ((‖p t‖ : 𝕜)⁻¹ • p t)
      have hp_cont : Continuous p := by
        dsimp only [p]
        fun_prop
      have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
        refine hq_cont.comp_continuousOn ?_
        have hinv : ContinuousOn (fun t ↦ (‖p t‖ : 𝕜)⁻¹) (Set.Icc (0 : ℝ) 1) :=
          (RCLike.continuous_ofReal.comp hp_cont.norm).continuousOn.inv₀ fun t ht ↦
            RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hp_ne t ht))
        exact hinv.smul hp_cont.continuousOn
      have hg0 : g 0 = q w₂ := by simp [g, p, hw₂]
      have hg1 : g 1 = q w₁ := by simp [g, p, hw₁]
      have hmem0 : (0 : ℝ) ∈ g '' Set.Icc 0 1 :=
        intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
          ⟨by rw [hg0]; exact hz₂_neg.le, by rw [hg1]; exact hz₁_pos.le⟩
      obtain ⟨t, ht, hgt⟩ := hmem0
      have hunit : ‖(‖p t‖ : 𝕜)⁻¹ • p t‖ = 1 := by
        have hpos : 0 < ‖p t‖ := norm_pos_iff.mpr (hp_ne t ht)
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      apply h0
      rw [mem_numericalRange_iff]
      refine ⟨(‖p t‖ : 𝕜)⁻¹ • p t, hunit, ?_⟩
      rw [← hreal ⟪(‖p t‖ : 𝕜)⁻¹ • p t, C.toEuclideanLin ((‖p t‖ : 𝕜)⁻¹ • p t)⟫_𝕜]
      change ((g t : ℝ) : 𝕜) = 0
      rw [hgt, RCLike.ofReal_zero]
    rcases hsame_sign with hpos | hneg
    · exact ⟨1, by simp, fun z hz ↦ by simpa using hpos z hz⟩
    · exact ⟨-1, by simp, fun z hz ↦ by simpa using neg_pos.mpr (hneg z hz)⟩
  · have hI_ne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by
      have hmul0 : (RCLike.I : 𝕜) * RCLike.I = 0 := by rw [h, mul_zero]
      have h01 : (0 : 𝕜) = -1 := hmul0.symm.trans hI
      exact one_ne_zero (neg_eq_zero.mp h01.symm)
    have him_I : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI_ne
    let toC : 𝕜 →+* ℂ :=
      { toFun := fun z ↦ ⟨RCLike.re z, RCLike.im z⟩
        map_one' := Complex.ext (by simp) (by simp)
        map_mul' := fun x y ↦ Complex.ext (by simp [RCLike.mul_re]) (by simp [RCLike.mul_im])
        map_zero' := Complex.ext (by simp) (by simp)
        map_add' := fun x y ↦ Complex.ext (by simp) (by simp) }
    let ofC : ℂ → 𝕜 := fun w ↦ (w.re : 𝕜) + (w.im : 𝕜) * (RCLike.I : 𝕜)
    have htoC_ofC (w : ℂ) : toC (ofC w) = w := by
      apply Complex.ext <;> simp [toC, ofC, him_I]
    have hofC_toC (z : 𝕜) : ofC (toC z) = z := by
      simp [toC, ofC]
    have htoC_inj : Function.Injective toC := fun x y hxy ↦ by
      have h := congrArg ofC hxy
      rwa [hofC_toC, hofC_toC] at h
    have htoC_star (z : 𝕜) : toC (star z) = star (toC z) :=
      Complex.ext (by simp [toC]) (by simp [toC])
    have htoC_norm (z : 𝕜) : ‖toC z‖ = ‖z‖ := by
      have hsq : ‖toC z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.norm_sq_eq_def]
        simp [toC]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hofC_norm (w : ℂ) : ‖ofC w‖ = ‖w‖ := by
      rw [← htoC_norm (ofC w), htoC_ofC]
    let C_C : Matrix (Fin k) (Fin k) ℂ := C.map toC
    have hinner_map (u : EuclideanSpace 𝕜 (Fin k)) :
        toC ⟪u, C.toEuclideanLin u⟫_𝕜 =
          ⟪WithLp.toLp 2 (fun i ↦ toC (u i)),
            C_C.toEuclideanLin (WithLp.toLp 2 (fun i ↦ toC (u i)))⟫_ℂ := by
      simp only [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, map_sum, map_mul,
        RCLike.inner_apply, ← RCLike.star_def, htoC_star, C_C, Matrix.map_apply]
    have hnorm_map (u : EuclideanSpace 𝕜 (Fin k)) :
        ‖WithLp.toLp 2 (fun i ↦ toC (u i))‖ = ‖u‖ := by
      have hsq : ‖WithLp.toLp 2 (fun i ↦ toC (u i))‖ ^ 2 = ‖u‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, htoC_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have h0_C : (0 : ℂ) ∉ C_C.numericalRange := by
      rintro hmem
      rw [mem_numericalRange_iff] at hmem
      obtain ⟨w, hw, hw0⟩ := hmem
      let u : EuclideanSpace 𝕜 (Fin k) := WithLp.toLp 2 (fun i ↦ ofC (w i))
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by
          simp [u, EuclideanSpace.norm_sq_eq, hofC_norm]
        rw [hw, one_pow] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      have hu_map : WithLp.toLp 2 (fun i ↦ toC (u i)) = w := by
        ext i
        exact htoC_ofC (w i)
      have hinner0 : toC ⟪u, C.toEuclideanLin u⟫_𝕜 = toC 0 := by
        rw [hinner_map, hu_map, hw0, map_zero]
      exact h0 (mem_numericalRange_iff.mpr ⟨u, hu_norm, htoC_inj hinner0⟩)
    obtain ⟨f, sep, h0_lt, hf_gt⟩ := geometric_hahn_banach_point_closed
      (Matrix.convex_numericalRange C_C) (Matrix.isCompact_numericalRange C_C).isClosed h0_C
    have hsep_pos : 0 < sep := by simpa using h0_lt
    let α : ℂ := ⟨f 1, -f Complex.I⟩
    have hf_eq (w : ℂ) : f w = (α * w).re := by
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [α, Complex.mul_re]
      ring
    obtain ⟨w₀, hw₀⟩ := (Matrix.numericalRange_nonempty_iff (A := C_C)).mpr inferInstance
    have hα_ne : α ≠ 0 := by
      intro hα0
      have hpos0 : 0 < f w₀ := hsep_pos.trans (hf_gt w₀ hw₀)
      rw [hf_eq, hα0, zero_mul, Complex.zero_re] at hpos0
      exact lt_irrefl 0 hpos0
    let ηC : ℂ := ((‖α‖ : ℝ)⁻¹ : ℂ) * α
    have hηC_norm : ‖ηC‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα_ne)]
    refine ⟨ofC ηC, by rwa [hofC_norm], fun z hz ↦ ?_⟩
    rw [mem_numericalRange_iff] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hmemC : toC ⟪u, C.toEuclideanLin u⟫_𝕜 ∈ C_C.numericalRange := by
      rw [mem_numericalRange_iff]
      exact ⟨WithLp.toLp 2 (fun i ↦ toC (u i)), by rwa [hnorm_map], (hinner_map u).symm⟩
    have hre_eq : RCLike.re (ofC ηC * ⟪u, C.toEuclideanLin u⟫_𝕜) =
        (ηC * toC ⟪u, C.toEuclideanLin u⟫_𝕜).re := by
      have hmul :
          toC (ofC ηC * ⟪u, C.toEuclideanLin u⟫_𝕜) = ηC * toC ⟪u, C.toEuclideanLin u⟫_𝕜 := by
        rw [map_mul, htoC_ofC]
      exact congrArg Complex.re hmul
    have hpos_f : 0 < f (toC ⟪u, C.toEuclideanLin u⟫_𝕜) :=
      hsep_pos.trans (hf_gt _ hmemC)
    rw [hre_eq]
    have hη_mul : (ηC * toC ⟪u, C.toEuclideanLin u⟫_𝕜).re =
        ‖α‖⁻¹ * f (toC ⟪u, C.toEuclideanLin u⟫_𝕜) := by
      rw [hf_eq, show ηC * toC ⟪u, C.toEuclideanLin u⟫_𝕜 =
          ((‖α‖⁻¹ : ℝ) : ℂ) * (α * toC ⟪u, C.toEuclideanLin u⟫_𝕜) by
          dsimp only [ηC]; push_cast; ring, Complex.re_ofReal_mul]
    rw [hη_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hα_ne)) hpos_f

private lemma exists_unit_inner_eq_zero_of_one_lt {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (hd : 1 < d) (u : EuclideanSpace 𝕜 (Fin d)) :
    ∃ x : EuclideanSpace 𝕜 (Fin d), ‖x‖ = 1 ∧ ⟪x, u⟫_𝕜 = 0 := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  let e₀ : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ 1
  let e₁ : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨1, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hne : (⟨0, hd0⟩ : Fin d) ≠ ⟨1, hd⟩ := by simp [Fin.ext_iff]
  have he₀₁ : ⟪e₀, e₁⟫_𝕜 = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, hne.symm]
  let a : 𝕜 := ⟪e₀, u⟫_𝕜
  let b : 𝕜 := ⟪e₁, u⟫_𝕜
  by_cases ha : a = 0
  · exact ⟨e₀, he₀, ha⟩
  · by_cases hb : b = 0
    · exact ⟨e₁, he₁, hb⟩
    · let w : EuclideanSpace 𝕜 (Fin d) := star b • e₀ - star a • e₁
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hstar : star b = 0 := by
          simpa [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀, he₀₁]
            using congrArg (fun v ↦ ⟪e₀, v⟫_𝕜) hw0
        exact hb (star_eq_zero.mp hstar)
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      refine ⟨(‖w‖ : 𝕜)⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      · rw [inner_smul_left]
        have hwu : ⟪w, u⟫_𝕜 = 0 := by
          dsimp only [w]
          rw [inner_sub_left, inner_smul_left, inner_smul_left, starRingEnd_apply,
            starRingEnd_apply, star_star, star_star, show ⟪e₀, u⟫_𝕜 = a from rfl,
            show ⟪e₁, u⟫_𝕜 = b from rfl, mul_comm b a, sub_self]
        rw [hwu, mul_zero]

private lemma inner_toEuclideanLin_real_eq_dotProduct {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Helpers

/-! ### Li--Schneider Characterization and Specializations -/

section LiSchneider

/-- **Li--Schneider theorem**: for nonzero matrices `A, B : Matrix (Fin m) (Fin n) 𝕜` over
`[RCLike 𝕜]` equipped with the Euclidean spectral operator norm, `IsBirkhoffOrthogonal 𝕜 A B`
holds if and only if there exist unit vectors `x` and `y` attaining `‖A‖` (`⟪x, A y⟫_𝕜 = ‖A‖`)
with `⟪x, B y⟫_𝕜 = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) 𝕜} (hA : A ≠ 0) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ (x : EuclideanSpace 𝕜 (Fin m)) (y : EuclideanSpace 𝕜 (Fin n)),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_𝕜 = (‖A‖ : 𝕜) ∧
          ⟪x, B.toEuclideanLin y⟫_𝕜 = 0 := by
  constructor
  · intro hBJ
    rw [NormedSpace.isBirkhoffOrthogonal_def] at hBJ
    obtain ⟨hm0, hn0⟩ := neZero_dims_of_ne_zero hA
    have hm_inst : NeZero m := ⟨hm0⟩
    have hn_inst : NeZero n := ⟨hn0⟩
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let V₁ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      Module.End.eigenspace (Aᴴ * A).toEuclideanLin ((‖A‖ ^ 2 : ℝ) : 𝕜)
    obtain ⟨v₀, hv₀_norm, hv₀_eig, _⟩ := A.exists_unit_eigenvector_conjTranspose_mul_self
    have hv₀_mem : v₀ ∈ V₁ := Module.End.mem_eigenspace_iff.mpr hv₀_eig
    have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by simp [hv₀_norm])
    have hk_pos : 0 < Module.finrank 𝕜 V₁ :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v₀, hv₀_mem⟩, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩
    have hk_inst : NeZero (Module.finrank 𝕜 V₁) := ⟨hk_pos.ne'⟩
    let k : ℕ := Module.finrank 𝕜 V₁
    let b : OrthonormalBasis (Fin k) 𝕜 V₁ := stdOrthonormalBasis 𝕜 V₁
    let C : Matrix (Fin k) (Fin k) 𝕜 :=
      Matrix.of fun i j ↦
        ⟪(b i : EuclideanSpace 𝕜 (Fin n)),
          (Aᴴ * B).toEuclideanLin (b j : EuclideanSpace 𝕜 (Fin n))⟫_𝕜
    by_cases h0 : (0 : 𝕜) ∈ C.numericalRange
    · rw [mem_numericalRange_iff] at h0
      obtain ⟨w, hw_norm, hw0⟩ := h0
      let y : EuclideanSpace 𝕜 (Fin n) := (b.repr.symm w : EuclideanSpace 𝕜 (Fin n))
      have hy_mem : y ∈ V₁ := (b.repr.symm w).property
      have hy_norm : ‖y‖ = 1 := by
        have hcoe : ‖y‖ = ‖b.repr.symm w‖ := rfl
        rw [hcoe, LinearIsometryEquiv.norm_map, hw_norm]
      have hy_eig : (Aᴴ * A).toEuclideanLin y = ((‖A‖ ^ 2 : ℝ) : 𝕜) • y :=
        Module.End.mem_eigenspace_iff.mp hy_mem
      have hAy_sq : ‖A.toEuclideanLin y‖ ^ 2 = ‖A‖ ^ 2 := by
        have hinner : ⟪A.toEuclideanLin y, A.toEuclideanLin y⟫_𝕜 =
            ⟪y, (Aᴴ * A).toEuclideanLin y⟫_𝕜 := by
          simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
            A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) 𝕜) y
        rw [hy_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          hy_norm, RCLike.ofReal_one, one_pow, mul_one, ← RCLike.ofReal_pow] at hinner
        exact RCLike.ofReal_injective hinner
      have hAy_norm : ‖A.toEuclideanLin y‖ = ‖A‖ :=
        (sq_eq_sq₀ (norm_nonneg _) hA_pos.le).mp hAy_sq
      let x : EuclideanSpace 𝕜 (Fin m) := (‖A‖ : 𝕜)⁻¹ • A.toEuclideanLin y
      have hA_cast_ne : (‖A‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hA_pos.ne'
      refine ⟨x, y, ?_, hy_norm, ?_, ?_⟩
      · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hA_pos, hAy_norm,
          inv_mul_cancel₀ hA_pos.ne']
      · dsimp only [x]
        rw [inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
          hAy_norm, ← RCLike.ofReal_pow, sq, RCLike.ofReal_mul, ← mul_assoc,
          inv_mul_cancel₀ hA_cast_ne, one_mul]
      · dsimp only [x]
        rw [inner_smul_left, RCLike.conj_inv, RCLike.conj_ofReal,
          ← inner_compression_eq A B V₁ b w]
        change (‖A‖ : 𝕜)⁻¹ * ⟪w, C.toEuclideanLin w⟫_𝕜 = 0
        rw [hw0, mul_zero]
    · obtain ⟨η, hη_norm, hη_pos⟩ := exists_unit_mul_re_pos_of_zero_notMem_numericalRange C h0
      have hV₁_pos : ∀ v : EuclideanSpace 𝕜 (Fin n), v ∈ V₁ → ‖v‖ = 1 →
          0 < RCLike.re (η * ⟪A.toEuclideanLin v, B.toEuclideanLin v⟫_𝕜) := by
        intro v hv hv_norm
        let w : EuclideanSpace 𝕜 (Fin k) := b.repr ⟨v, hv⟩
        have hw_norm : ‖w‖ = 1 := by
          simpa [w, LinearIsometryEquiv.norm_map] using hv_norm
        have hvw : (b.repr.symm w : EuclideanSpace 𝕜 (Fin n)) = v := by
          simp [w]
        have hmem : ⟪A.toEuclideanLin v, B.toEuclideanLin v⟫_𝕜 ∈ C.numericalRange := by
          rw [mem_numericalRange_iff]
          refine ⟨w, hw_norm, ?_⟩
          have hcomp := inner_compression_eq A B V₁ b w
          rw [hvw] at hcomp
          exact hcomp
        exact hη_pos _ hmem
      let t : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
      let γ : ℕ → 𝕜 := fun j ↦ -((t j : ℝ) : 𝕜) * η
      have ht_pos (j : ℕ) : 0 < t j := by positivity
      have hy_seq : ∀ j : ℕ, ∃ y : EuclideanSpace 𝕜 (Fin n),
          ‖y‖ = 1 ∧ ‖(A + γ j • B).toEuclideanLin y‖ = ‖A + γ j • B‖ := by
        intro j
        obtain ⟨y, hy_norm, -, hy_att⟩ :=
          (A + γ j • B).exists_unit_eigenvector_conjTranspose_mul_self
        exact ⟨y, hy_norm, hy_att⟩
      choose y hy_norm hy_att using hy_seq
      have hre_bound (j : ℕ) :
          2 * RCLike.re (η * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) ≤
            t j * ‖B‖ ^ 2 := by
        have hnorm_le : ‖A‖ ≤ ‖(A + γ j • B).toEuclideanLin (y j)‖ := by
          rw [hy_att j]
          exact hBJ (γ j)
        have hsq_le : ‖A‖ ^ 2 ≤ ‖(A + γ j • B).toEuclideanLin (y j)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg A) hnorm_le 2
        have hexp : ‖(A + γ j • B).toEuclideanLin (y j)‖ ^ 2 =
            ‖A.toEuclideanLin (y j)‖ ^ 2 -
              2 * t j * RCLike.re (η * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) +
              t j ^ 2 * ‖B.toEuclideanLin (y j)‖ ^ 2 := by
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            norm_add_sq (𝕜 := 𝕜), inner_smul_right, norm_smul]
          have hγ_norm : ‖γ j‖ = t j := by
            dsimp only [γ]
            rw [norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos (ht_pos j), hη_norm, mul_one]
          have hγ_re : RCLike.re (γ j * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) =
              -t j * RCLike.re (η * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) := by
            have hmul : γ j * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜 =
                ((-t j : ℝ) : 𝕜) * (η * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) := by
              dsimp only [γ]
              push_cast
              ring
            rw [hmul, RCLike.re_ofReal_mul]
          rw [hγ_norm, hγ_re, mul_pow]
          ring
        have hA_vec : ‖A.toEuclideanLin (y j)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
          have hle := norm_toEuclideanLin_le A (y j)
          rw [hy_norm j, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hB_vec : ‖B.toEuclideanLin (y j)‖ ^ 2 ≤ ‖B‖ ^ 2 := by
          have hle := norm_toEuclideanLin_le B (y j)
          rw [hy_norm j, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hcomb : 2 * t j * RCLike.re (η * ⟪A.toEuclideanLin (y j), B.toEuclideanLin (y j)⟫_𝕜) ≤
            t j ^ 2 * ‖B‖ ^ 2 := by
          nlinarith [sq_nonneg (t j)]
        have hmul_le : t j * (2 * RCLike.re (η * ⟪A.toEuclideanLin (y j),
            B.toEuclideanLin (y j)⟫_𝕜)) ≤ t j * (t j * ‖B‖ ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left hmul_le (ht_pos j)
      have hA_lower (j : ℕ) : ‖A‖ - t j * ‖B‖ ≤ ‖A.toEuclideanLin (y j)‖ := by
        have htri : ‖(A + γ j • B).toEuclideanLin (y j)‖ ≤
            ‖A.toEuclideanLin (y j)‖ + ‖γ j • B.toEuclideanLin (y j)‖ := by
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
          exact norm_add_le _ _
        have hγB : ‖γ j • B.toEuclideanLin (y j)‖ ≤ t j * ‖B‖ := by
          rw [norm_smul]
          have hγ_norm : ‖γ j‖ = t j := by
            dsimp only [γ]
            rw [norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos (ht_pos j), hη_norm, mul_one]
          have hB_le := norm_toEuclideanLin_le B (y j)
          rw [hy_norm j, mul_one] at hB_le
          rw [hγ_norm]
          exact mul_le_mul_of_nonneg_left hB_le (ht_pos j).le
        have hle_sum := (hBJ (γ j)).trans_eq (hy_att j).symm |>.trans htri
        linarith
      have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
        isCompact_sphere 0 1
      obtain ⟨y_lim, hy_lim_sph, φ, hφ_mono, hφ_lim⟩ :=
        hcomp.tendsto_subseq (x := y) fun j ↦ by simp [hy_norm j]
      have hy_lim_norm : ‖y_lim‖ = 1 := by simpa using hy_lim_sph
      have ht_tend : Filter.Tendsto (fun j ↦ t (φ j)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      have hA_lim : ‖A.toEuclideanLin y_lim‖ = ‖A‖ := by
        have hcont : Filter.Tendsto (fun j ↦ ‖A.toEuclideanLin (y (φ j))‖) Filter.atTop
            (nhds ‖A.toEuclideanLin y_lim‖) :=
          ((A.toEuclideanLin.continuous_of_finiteDimensional.norm).tendsto y_lim).comp hφ_lim
        have hlo : Filter.Tendsto (fun j ↦ ‖A‖ - t (φ j) * ‖B‖) Filter.atTop (nhds ‖A‖) := by
          simpa using tendsto_const_nhds.sub (ht_tend.mul tendsto_const_nhds)
        exact tendsto_nhds_unique hcont
          (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
            (fun j ↦ hA_lower (φ j))
            (fun j ↦ by simpa [hy_norm (φ j)] using norm_toEuclideanLin_le A (y (φ j))))
      have hy_lim_mem : y_lim ∈ V₁ :=
        mem_eigenspace_conjTranspose_mul_self_of_norm_eq (by simpa [hy_lim_norm] using hA_lim)
      have hpos_lim := hV₁_pos y_lim hy_lim_mem hy_lim_norm
      have hre_cont : Filter.Tendsto
          (fun j ↦ 2 * RCLike.re (η * ⟪A.toEuclideanLin (y (φ j)), B.toEuclideanLin (y (φ j))⟫_𝕜))
          Filter.atTop
          (nhds (2 * RCLike.re (η * ⟪A.toEuclideanLin y_lim, B.toEuclideanLin y_lim⟫_𝕜))) := by
        have hinner_cont : Continuous fun v : EuclideanSpace 𝕜 (Fin n) ↦
            2 * RCLike.re (η * ⟪A.toEuclideanLin v, B.toEuclideanLin v⟫_𝕜) :=
          continuous_const.mul (RCLike.continuous_re.comp (continuous_const.mul
            ((A.toEuclideanLin.continuous_of_finiteDimensional).inner
              B.toEuclideanLin.continuous_of_finiteDimensional)))
        exact (hinner_cont.tendsto y_lim).comp hφ_lim
      have hrhs_tend : Filter.Tendsto (fun j ↦ t (φ j) * ‖B‖ ^ 2) Filter.atTop (nhds 0) := by
        simpa using ht_tend.mul tendsto_const_nhds
      have hlim_le :
          2 * RCLike.re (η * ⟪A.toEuclideanLin y_lim, B.toEuclideanLin y_lim⟫_𝕜) ≤ 0 :=
        le_of_tendsto_of_tendsto hre_cont hrhs_tend
          (Filter.Eventually.of_forall fun j ↦ hre_bound (φ j))
      linarith
  · rintro ⟨x, y, hx, hy, hAx, hBy⟩
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro γ
    have hnormA : ‖(‖A‖ : 𝕜)‖ = ‖A‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg A)]
    calc ‖A‖ = ‖(‖A‖ : 𝕜)‖ := hnormA.symm
      _ = ‖⟪x, A.toEuclideanLin y⟫_𝕜‖ := by rw [hAx]
      _ = ‖⟪x, (A + γ • B).toEuclideanLin y⟫_𝕜‖ := by
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            inner_add_right, inner_smul_right, hBy, mul_zero, add_zero]
      _ ≤ ‖x‖ * ‖(A + γ • B).toEuclideanLin y‖ := norm_inner_le_norm _ _
      _ = ‖(A + γ • B).toEuclideanLin y‖ := by rw [hx, one_mul]
      _ ≤ ‖A + γ • B‖ * ‖y‖ := norm_toEuclideanLin_le (A + γ • B) y
      _ = ‖A + γ • B‖ := by rw [hy, mul_one]

/-- **Dimension-aware Li--Schneider characterization**: when both matrix dimensions are nonzero
(`[NeZero m] [NeZero n]`) and at least one of `A ≠ 0`, `1 < m`, `1 < n`, or `B = 0` holds,
`IsBirkhoffOrthogonal 𝕜 A B` is equivalent to the existence of unit vectors `x, y` satisfying
`⟪x, A.toEuclideanLin y⟫_𝕜 = ‖A‖` and `⟪x, B.toEuclideanLin y⟫_𝕜 = 0`. -/
theorem isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm_of_dims
    {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} [NeZero m] [NeZero n]
    {A B : Matrix (Fin m) (Fin n) 𝕜} (h : A ≠ 0 ∨ 1 < m ∨ 1 < n ∨ B = 0) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ (x : EuclideanSpace 𝕜 (Fin m)) (y : EuclideanSpace 𝕜 (Fin n)),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_𝕜 = (‖A‖ : 𝕜) ∧
          ⟪x, B.toEuclideanLin y⟫_𝕜 = 0 := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨fun _ ↦ ?_, fun _ ↦ NormedSpace.isBirkhoffOrthogonal_zero_left B⟩
    rcases h with hne | hm | hn | rfl
    · exact absurd rfl hne
    · let y : EuclideanSpace 𝕜 (Fin n) := EuclideanSpace.single 0 1
      obtain ⟨x, hx, hxy⟩ := exists_unit_inner_eq_zero_of_one_lt hm (B.toEuclideanLin y)
      exact ⟨x, y, hx, by simp [y], by simp, hxy⟩
    · let x : EuclideanSpace 𝕜 (Fin m) := EuclideanSpace.single 0 1
      obtain ⟨y, hy, hyx⟩ := exists_unit_inner_eq_zero_of_one_lt hn (Bᴴ.toEuclideanLin x)
      have hxy : ⟪x, B.toEuclideanLin y⟫_𝕜 = 0 := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← inner_conj_symm, hyx, map_zero]
      exact ⟨x, y, by simp [x], hy, by simp, hxy⟩
    · exact ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        by simp, by simp, by simp, by simp⟩
  · exact isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm hA

/-- **Real coordinate Li--Schneider characterization**: for nonzero real matrices
`A, B : Matrix (Fin m) (Fin n) ℝ`, `IsBirkhoffOrthogonal ℝ A B` holds if and only if there exist
`x : Fin m → ℝ` and `y : Fin n → ℝ` with `x ⬝ᵥ x = 1`, `y ⬝ᵥ y = 1`, `x ⬝ᵥ (A *ᵥ y) = ‖A‖`,
and `x ⬝ᵥ (B *ᵥ y) = 0`. -/
theorem isBirkhoffOrthogonal_real_iff_exists_unit_dotProduct_eq_l2_opNorm
    {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
        x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ (A *ᵥ y) = ‖A‖ ∧ x ⬝ᵥ (B *ᵥ y) = 0 := by
  have hdot {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using (EuclideanSpace.norm_sq_eq v).symm
  rw [isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm hA]
  constructor
  · rintro ⟨x, y, hx, hy, hAx, hBy⟩
    refine ⟨x.ofLp, y.ofLp, ?_, ?_, ?_, ?_⟩
    · rw [hdot x, hx, one_pow]
    · rw [hdot y, hy, one_pow]
    · rwa [← inner_toEuclideanLin_real_eq_dotProduct A x y]
    · rwa [← inner_toEuclideanLin_real_eq_dotProduct B x y]
  · rintro ⟨x, y, hx, hy, hAx, hBy⟩
    refine ⟨WithLp.toLp 2 x, WithLp.toLp 2 y, ?_, ?_, ?_, ?_⟩
    · have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by
        rw [← hdot (WithLp.toLp 2 x)]
        exact hx
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    · have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = 1 := by
        rw [← hdot (WithLp.toLp 2 y)]
        exact hy
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    · rw [inner_toEuclideanLin_real_eq_dotProduct A]
      exact hAx
    · rw [inner_toEuclideanLin_real_eq_dotProduct B]
      exact hBy

end LiSchneider

/-! ### Sharpness Counterexample and Concrete `Fin 2 × Fin 2` Witnesses -/

section Witnesses

/-- **Sharpness at `Fin 1 × Fin 1` when `A = 0`**: on `Matrix (Fin 1) (Fin 1) ℝ`, `A = 0` and
`B = 1` satisfy `IsBirkhoffOrthogonal ℝ A B`, whereas no unit vectors `x, y` satisfy
`⟪x, B.toEuclideanLin y⟫_ℝ = 0` (nor the joint Li--Schneider conditions). -/
theorem exists_isBirkhoffOrthogonal_not_exists_unit_inner_fin_one :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      NormedSpace.IsBirkhoffOrthogonal ℝ A B ∧
        (¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
          ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, B.toEuclideanLin y⟫_ℝ = 0) ∧
        (¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
          ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, A.toEuclideanLin y⟫_ℝ = (‖A‖ : ℝ) ∧
            ⟪x, B.toEuclideanLin y⟫_ℝ = 0) := by
  have hfail : ¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y⟫_ℝ = 0 := by
    rintro ⟨x, y, hx, hy, hxy⟩
    have hx_sq : x 0 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      simpa [hx, Real.norm_eq_abs] using h.symm
    have hy_sq : y 0 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq y
      simpa [hy, Real.norm_eq_abs] using h.symm
    have hinner : ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y⟫_ℝ = x 0 * y 0 := by
      simp [toEuclideanLin, toLpLin_one, PiLp.inner_apply, mul_comm]
    rw [hinner] at hxy
    have hmul_sq : (x 0 * y 0) ^ 2 = 1 := by nlinarith [hx_sq, hy_sq]
    rw [hxy, zero_pow two_ne_zero] at hmul_sq
    exact zero_ne_one hmul_sq
  exact ⟨0, 1, NormedSpace.isBirkhoffOrthogonal_zero_left 1, hfail,
    fun ⟨x, y, hx, hy, _, hxy⟩ ↦ hfail ⟨x, y, hx, hy, hxy⟩⟩

/-- **Positive `2 × 2` witness**: on `Matrix (Fin 2) (Fin 2) 𝕜`, `1` is Birkhoff--James orthogonal
to `Matrix.diagonal ![1, -1]`. -/
theorem isBirkhoffOrthogonal_one_diagonal_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.IsBirkhoffOrthogonal 𝕜
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) (Matrix.diagonal ![(1 : 𝕜), -1]) := by
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) 𝕜) ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
    simp at h00
  rw [isBirkhoffOrthogonal_iff_exists_unit_inner_eq_l2_opNorm h1_ne]
  let c : 𝕜 := ((Real.sqrt 2)⁻¹ : ℝ)
  let x : EuclideanSpace 𝕜 (Fin 2) := c • !₂[1, 1]
  have hv_norm : ‖(!₂[1, 1] : EuclideanSpace 𝕜 (Fin 2))‖ = Real.sqrt 2 := by
    have hsq : ‖(!₂[1, 1] : EuclideanSpace 𝕜 (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)),
      hv_norm, inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne']
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) 𝕜)‖ = 1 := by
    rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
      (by simp)
  refine ⟨x, x, hx_norm, hx_norm, ?_, ?_⟩
  · simp [toEuclideanLin, toLpLin_one, inner_self_eq_norm_sq_to_K, hx_norm, hnorm_one]
  · simp only [x, map_smul, inner_smul_left, inner_smul_right, PiLp.inner_apply, toLpLin_apply,
      mulVec_diagonal, Fin.sum_univ_two, cons_val_zero, cons_val_one, RCLike.inner_apply,
      map_one, mul_one]
    norm_num

/-- **Negative `2 × 2` witness**: on `Matrix (Fin 2) (Fin 2) 𝕜`, `1` is not Birkhoff--James
orthogonal to itself. -/
theorem not_isBirkhoffOrthogonal_one_one_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.IsBirkhoffOrthogonal 𝕜
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  rw [NormedSpace.isBirkhoffOrthogonal_self_iff_eq_zero]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
  simp at h00

end Witnesses

end Matrix
