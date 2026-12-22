module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Detectable Semidefinite Stein Criteria and Two-Dimensional Witnesses

This module proves detectable and observable semidefinite Stein Lyapunov criteria and provides
explicit two-dimensional witnesses separating Schur stability, stabilizability, and detectability:

1. **Detectable semidefinite Stein criteria**:
   - `Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable`: if `P ≥ 0`,
     `steinLinearMap A P ≥ Cᵀ * C` in the Loewner order, and `(A, C)` is detectable, then `A` is
     Schur stable.
   - `Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub`: if `A` is Schur stable,
     `P ≥ 0`, `steinLinearMap A P ≥ Cᵀ * C`, and `(A, C)` has trivial unobservable kernel, then
     `P` is positive definite.
2. **Two-dimensional witnesses**: explicit `Fin 2` witnesses separating Schur stability,
   stabilizability, and detectability (`isSchurStable_half_smul_one_fin_two`,
   `steinLinearMap_four_thirds_smul_one_fin_two`, `not_isSchurStable_one_fin_two`,
   `exists_isSchurStable_and_not_fin_two`, `exists_isStabilizable_not_isSchurStable_fin_two`,
   `exists_isStabilizable_and_not_fin_two`, `exists_isDetectable_and_not_fin_two`).

## Main declarations

- `Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable`,
  `Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub`.
- `Matrix.isSchurStable_half_smul_one_fin_two`,
  `Matrix.steinLinearMap_four_thirds_smul_one_fin_two`, `Matrix.not_isSchurStable_one_fin_two`,
  `Matrix.exists_isSchurStable_and_not_fin_two`,
  `Matrix.exists_isStabilizable_not_isSchurStable_fin_two`,
  `Matrix.exists_isStabilizable_and_not_fin_two`, `Matrix.exists_isDetectable_and_not_fin_two`.

## References

* Behrooz Amini, Robert R. Bitmead, *LQG Control Performance with Low Bitrate Periodic Coding*,
  arXiv:2004.03648 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-! ### Detectable semidefinite Stein criteria -/

section DetectableSemidefiniteSteinHelpers

variable {n : Type*} [Fintype n]

private lemma re_star_dotProduct_map_ofReal_mulVec (S : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((S.map Complex.ofRealHom) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_re_map_ofReal_nonneg {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (z : n → ℂ) :
    0 ≤ (star z ⬝ᵥ ((S.map Complex.ofRealHom) *ᵥ z)).re := by
  rw [re_star_dotProduct_map_ofReal_mulVec]
  have h1 : 0 ≤ (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) := by
    simpa using hS.dotProduct_mulVec_nonneg (fun i ↦ (z i).re)
  have h2 : 0 ≤ (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
    simpa using hS.dotProduct_mulVec_nonneg (fun i ↦ (z i).im)
  exact add_nonneg h1 h2

end DetectableSemidefiniteSteinHelpers

section DetectableSemidefiniteStein

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- **Detectable semidefinite Stein criterion (stability part)**: if `P ≥ 0`,
`steinLinearMap A P ≥ Cᵀ * C` in the Loewner order, and `(A, C)` is detectable, then `A` is
Schur stable. -/
theorem isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (hstein : (steinLinearMap A P - Cᵀ * C).PosSemidef)
    (hdet : IsDetectable A C) :
    A.IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨z, hz_ne, hAz⟩ := hμ
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  let Cℂ : Matrix p n ℂ := C.map Complex.ofRealHom
  let Pℂ : Matrix n n ℂ := P.map Complex.ofRealHom
  let W : Matrix n n ℝ := steinLinearMap A P - Cᵀ * C
  let Wℂ : Matrix n n ℂ := W.map Complex.ofRealHom
  have hpz_nonneg : 0 ≤ (star z ⬝ᵥ (Pℂ *ᵥ z)).re := posSemidef_re_map_ofReal_nonneg hP z
  have hwz_nonneg : 0 ≤ (star z ⬝ᵥ (Wℂ *ᵥ z)).re :=
    posSemidef_re_map_ofReal_nonneg hstein z
  have hcz_eq : (star z ⬝ᵥ (((Cᵀ * C).map Complex.ofRealHom) *ᵥ z)).re =
      ∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a) := by
    have hmap_ct : (Cᵀ * C).map Complex.ofRealHom = Cℂᴴ * Cℂ := by
      ext i j; simp [Cℂ, Matrix.mul_apply]
    rw [hmap_ct, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hAtPA : (star z ⬝ᵥ (((Aᵀ * P * A).map Complex.ofRealHom) *ᵥ z)).re =
      ‖μ‖ ^ 2 * (star z ⬝ᵥ (Pℂ *ᵥ z)).re := by
    have hmap_apa : (Aᵀ * P * A).map Complex.ofRealHom = Aℂᴴ * Pℂ * Aℂ := by
      ext i j; simp [Aℂ, Pℂ, Matrix.mul_apply]
    rw [hmap_apa, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
    have hAz' : Aℂ *ᵥ z = μ • z := hAz
    rw [hAz', mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [RCLike.star_def, smul_eq_mul]
    have hmul : starRingEnd ℂ μ * (μ * (star z ⬝ᵥ (Pℂ *ᵥ z))) =
        (Complex.normSq μ : ℂ) * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
      rw [← mul_assoc, mul_comm (starRingEnd ℂ μ) μ, Complex.mul_conj]
    rw [hmul, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  have hbalance : (1 - ‖μ‖ ^ 2) * (star z ⬝ᵥ (Pℂ *ᵥ z)).re =
      (∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a)) + (star z ⬝ᵥ (Wℂ *ᵥ z)).re := by
    have hdecomp : P = Aᵀ * P * A + Cᵀ * C + W := by
      dsimp only [W]; rw [steinLinearMap_apply]; abel
    have hmap_P : Pℂ = (Aᵀ * P * A).map Complex.ofRealHom +
        (Cᵀ * C).map Complex.ofRealHom + Wℂ := by
      ext i j
      have hij := congrFun (congrFun hdecomp i) j
      simp only [Pℂ, Wℂ, map_apply, Complex.ofRealHom_eq_coe, Matrix.add_apply, hij]
      push_cast
      rfl
    have hre : (star z ⬝ᵥ (Pℂ *ᵥ z)).re =
        (star z ⬝ᵥ (((Aᵀ * P * A).map Complex.ofRealHom) *ᵥ z)).re +
          (star z ⬝ᵥ (((Cᵀ * C).map Complex.ofRealHom) *ᵥ z)).re +
          (star z ⬝ᵥ (Wℂ *ᵥ z)).re := by
      conv_lhs => rw [hmap_P]
      simp only [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hAtPA, hcz_eq] at hre
    linarith
  by_contra! hμ_ge
  have hcz_nonneg : 0 ≤ ∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hlhs_nonpos : (1 - ‖μ‖ ^ 2) * (star z ⬝ᵥ (Pℂ *ᵥ z)).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg μ]) hpz_nonneg
  have hsum_zero : ∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a) = 0 := by linarith
  have hCz_zero : Cℂ *ᵥ z = 0 := by
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Complex.normSq_nonneg ((Cℂ *ᵥ z) b)).mp hsum_zero a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  have hALC_z : ((A - L * C).map Complex.ofRealHom) *ᵥ z = μ • z := by
    have hsub_map : (A - L * C).map Complex.ofRealHom =
        Aℂ - (L.map Complex.ofRealHom) * Cℂ := by
      ext i j; simp [Aℂ, Cℂ, Matrix.mul_apply]
    rw [hsub_map, sub_mulVec, ← mulVec_mulVec, hCz_zero, mulVec_zero, sub_zero]
    exact hAz
  have hμ_mem : μ ∈ spectrum ℂ ((A - L * C).map Complex.ofRealHom) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hALC_z⟩
  have hμ_lt : ‖μ‖ < 1 :=
    isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hL μ hμ_mem
  linarith

/-- **Detectable semidefinite Stein criterion (observability positivity part)**: if `A` is Schur
stable, `P ≥ 0`, `steinLinearMap A P ≥ Cᵀ * C` in the Loewner order, and `(A, C)` has trivial
unobservable kernel (`(∀ k, (C * A ^ k) *ᵥ x = 0) → x = 0`), then `P` is positive definite. -/
theorem posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hP : P.PosSemidef)
    (hstein : (steinLinearMap A P - Cᵀ * C).PosSemidef)
    (hobs : ∀ x : n → ℝ, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) → x = 0) :
    P.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hP.isHermitian fun x hx_ne ↦ ?_
  have hPx_nonneg : 0 ≤ star x ⬝ᵥ (P *ᵥ x) := hP.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hPx_nonneg fun hzero ↦ hx_ne (hobs x fun k ↦ ?_)
  have hQ_sub : ∀ N : ℕ,
      (P - (Aᵀ ^ N) * P * (A ^ N) -
        ∑ j ∈ Finset.range N, (Aᵀ ^ j) * (Cᵀ * C) * (A ^ j)).PosSemidef := by
    intro N
    rw [← sum_conj_steinLinearMap A P N, ← Finset.sum_sub_distrib]
    refine posSemidef_sum (Finset.range N) fun j _ ↦ ?_
    have hdiff : (Aᵀ ^ j) * steinLinearMap A P * (A ^ j) - (Aᵀ ^ j) * (Cᵀ * C) * (A ^ j) =
        (A ^ j)ᴴ * (steinLinearMap A P - Cᵀ * C) * (A ^ j) := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_pow, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact hstein.conjTranspose_mul_mul_same (A ^ j)
  have hgram_le : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, ((C * A ^ j) *ᵥ x) ⬝ᵥ ((C * A ^ j) *ᵥ x)) ≤
        x ⬝ᵥ ((P - (Aᵀ ^ N) * P * (A ^ N)) *ᵥ x) := by
    intro N
    have hnonneg := (hQ_sub N).dotProduct_mulVec_nonneg x
    rw [star_trivial, sub_mulVec (P - (Aᵀ ^ N) * P * (A ^ N)), dotProduct_sub, sub_nonneg]
      at hnonneg
    refine le_trans ?_ hnonneg
    rw [sum_mulVec, dotProduct_sum]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hterm : x ⬝ᵥ (((Aᵀ ^ j) * (Cᵀ * C) * (A ^ j)) *ᵥ x) =
        ((C * A ^ j) *ᵥ x) ⬝ᵥ ((C * A ^ j) *ᵥ x) := by
      have hmid : (Aᵀ ^ j) * (Cᵀ * C) * (A ^ j) = (C * A ^ j)ᵀ * (C * A ^ j) := by
        rw [transpose_mul, ← transpose_pow]; simp only [Matrix.mul_assoc]
      rw [hmid, ← mulVec_mulVec, dotProduct_mulVec x (C * A ^ j)ᵀ ((C * A ^ j) *ᵥ x),
        vecMul_transpose]
    exact hterm.symm
  have hdot_nonneg : ∀ y : p → ℝ, 0 ≤ y ⬝ᵥ y := fun y ↦
    star_trivial y ▸ dotProduct_self_star_nonneg y
  have hsingle_le : ((C * A ^ k) *ᵥ x) ⬝ᵥ ((C * A ^ k) *ᵥ x) ≤ 0 := by
    have hlim : Tendsto (fun N : ℕ ↦ x ⬝ᵥ ((P - (Aᵀ ^ N) * P * (A ^ N)) *ᵥ x))
        atTop (𝓝 (x ⬝ᵥ (P *ᵥ x))) := by
      have hconj : Tendsto (fun N : ℕ ↦ (Aᵀ ^ N) * P * (A ^ N)) atTop (𝓝 0) := by
        simpa using ((isSchurStable_iff.mp hA.transpose).mul_const P).mul (isSchurStable_iff.mp hA)
      have hM : Tendsto (fun N : ℕ ↦ P - (Aᵀ ^ N) * P * (A ^ N)) atTop (𝓝 P) := by
        simpa using tendsto_const_nhds.sub hconj
      have hcont : Continuous (fun M : Matrix n n ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by fun_prop
      exact (hcont.tendsto P).comp hM
    have hpx0 : x ⬝ᵥ (P *ᵥ x) = 0 := by simpa using hzero.symm
    rw [hpx0] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop k] with N hNk
    let gj : ℕ → ℝ := fun j ↦ ((C * A ^ j) *ᵥ x) ⬝ᵥ ((C * A ^ j) *ᵥ x)
    have hle_sum := Finset.single_le_sum (f := gj)
      (fun _ _ ↦ hdot_nonneg _) (Finset.mem_range.mpr hNk)
    exact hle_sum.trans (hgram_le N)
  exact dotProduct_self_eq_zero.mp (le_antisymm hsingle_le (hdot_nonneg _))

end DetectableSemidefiniteStein

/-! ### Two-dimensional witnesses separating stability, stabilizability, and detectability -/

section FinTwoWitnesses

/-- On `Fin 2`, the scalar contraction `(1 / 2 : ℝ) • 1` is Schur stable. -/
theorem isSchurStable_half_smul_one_fin_two :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSchurStable :=
  isSchurStable_smul_one (by norm_num)

/-- On `Fin 2`, `P = (4 / 3 : ℝ) • 1` is positive definite and solves Stein's equation
`steinLinearMap ((1 / 2 : ℝ) • 1) P = 1`. -/
theorem steinLinearMap_four_thirds_smul_one_fin_two :
    ((4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      steinLinearMap ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((4 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  refine ⟨PosDef.one.smul (by norm_num), ?_⟩
  ext i j
  simp only [steinLinearMap_apply, Matrix.sub_apply, transpose_smul, transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- On `Fin 2`, the identity matrix `1` is not Schur stable. -/
theorem not_isSchurStable_one_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := by
  rw [isSchurStable_iff]
  intro h
  have h00 : Tendsto (fun k : ℕ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k) 0 0) atTop (𝓝 0) :=
    tendsto_matrix_iff.mp h 0 0
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h00.congr fun _ ↦ by simp
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at heq

/-- Nontrivial `Fin 2` positive and negative witnesses for `Matrix.IsSchurStable`. -/
theorem exists_isSchurStable_and_not_fin_two :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSchurStable) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsSchurStable) :=
  ⟨⟨(1 / 2 : ℝ) • 1, isSchurStable_half_smul_one_fin_two⟩,
    ⟨1, not_isSchurStable_one_fin_two⟩⟩

/-- On `Fin 2` with single-input `Fin 1`, `diagonal ![2, 1 / 2]` with `B₁ = (1, 0)ᵀ` is not
Schur stable, yet `(diagonal ![2, 1 / 2], B₁)` is stabilizable via feedback `K₁ = (2, 0)`. -/
theorem exists_isStabilizable_not_isSchurStable_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ A.IsSchurStable ∧ IsStabilizable A B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 2]
  let B : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else 0
  let K : Matrix (Fin 1) (Fin 2) ℝ := of fun _ j ↦ if j = 0 then 2 else 0
  refine ⟨A, B, ?_, isStabilizable_iff.mpr ⟨K, ?_⟩⟩
  · rw [isSchurStable_iff]
    intro hA
    have h00 : Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) atTop (𝓝 0) := by
      simpa using tendsto_matrix_iff.mp hA 0 0
    have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) :=
      h00.congr fun k ↦ by simp [A, diagonal_pow]
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' h2 fun _ ↦ one_le_pow₀ (by norm_num)
    norm_num at hle
  · have hcl : A - B * K = diagonal ![0, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K, Matrix.mul_apply]
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1 / 2]
    rw [hcl, isSchurStable_iff, tendsto_matrix_iff]
    intro i j
    change Tendsto (fun k : ℕ ↦ (D ^ k) i j) atTop (𝓝 0)
    fin_cases i <;> fin_cases j
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      simp [D, diagonal_pow, zero_pow hk]
    · exact tendsto_const_nhds.congr fun _ ↦ by simp [D, diagonal_pow]
    · exact tendsto_const_nhds.congr fun _ ↦ by simp [D, diagonal_pow]
    · have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact hhalf.congr fun _ ↦ by simp [D, diagonal_pow]

/-- Nontrivial `Fin 2` positive and negative witnesses for `Matrix.IsStabilizable`:
`(diagonal ![2, 1/2], B₁)` is stabilizable whereas `((2 : ℝ) • 1, 0)` is not stabilizable. -/
theorem exists_isStabilizable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ), IsStabilizable A B) ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
        ¬ IsStabilizable A B := by
  obtain ⟨A₁, B₁, _, hstab⟩ := exists_isStabilizable_not_isSchurStable_fin_two
  refine ⟨⟨A₁, B₁, hstab⟩, ⟨(2 : ℝ) • 1, 0, ?_⟩⟩
  rw [isStabilizable_iff]
  rintro ⟨K, hK⟩
  rw [Matrix.zero_mul, sub_zero, isSchurStable_iff] at hK
  have h00 : Tendsto (fun k : ℕ ↦ (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ k) 0 0)
      atTop (𝓝 0) := by
    simpa using tendsto_matrix_iff.mp hK 0 0
  have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) :=
    h00.congr fun _ ↦ by simp [smul_pow]
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' h2 fun _ ↦ one_le_pow₀ (by norm_num)
  norm_num at hle

/-- Nontrivial `Fin 2` positive and negative witnesses for `Matrix.IsDetectable`, obtained via
transpose duality. -/
theorem exists_isDetectable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ), IsDetectable A C) ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ),
        ¬ IsDetectable A C := by
  obtain ⟨⟨A₁, B₁, h₁⟩, ⟨A₂, B₂, h₂⟩⟩ :=
    exists_isStabilizable_and_not_fin_two
  exact ⟨⟨A₁ᵀ, B₁ᵀ, isStabilizable_iff_isDetectable_transpose.mp h₁⟩,
    ⟨A₂ᵀ, B₂ᵀ, fun h ↦ h₂ (isStabilizable_iff_isDetectable_transpose.mpr h)⟩⟩

end FinTwoWitnesses

end Matrix
