module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive-Operator Norm Inequalities and Kittaneh's Block-Sum Bounds

This module establishes norm inequalities for positive elements in unital $C^*$-algebras and
bounded positive operators on Hilbert spaces:
1. Kittaneh's difference-vs-sum norm inequality `‖S - T‖ ≤ ‖S + T‖` for positive operators
   (both in an arbitrary unital `CStarAlgebra` and on Hilbert spaces over any `RCLike 𝕜`).
2. Kittaneh's $2 \times 2$ block-sum norm bound
   `‖A + B‖ ≤ (1 / 2) * (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + 4 * ‖CFC.sqrt A ∘L CFC.sqrt B‖ ^ 2))`
   for positive bounded operators `A, B : H →L[ℂ] H`, together with its specialization
   `‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ ‖A ^ 2‖ + ‖A‖ ^ 2`.
3. Normal adjoint-modulus symmetry `(A†).modulus = A.modulus`, the product norm identity
   `‖A.modulus ∘L (A†).modulus‖ = ‖A ^ 2‖`, and the monotone functional-calculus norm identity
   `‖cfc f A.modulus‖ = f ‖A‖`.
4. Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `CStarAlgebra.norm_sub_le_norm_add_of_nonneg`
* `ContinuousLinearMap.norm_sub_le_norm_add_of_nonneg`
* `ContinuousLinearMap.norm_add_le_half_add_sqrt_of_nonneg`
* `ContinuousLinearMap.norm_modulus_comp_adjoint_modulus`
* `ContinuousLinearMap.norm_modulus_sq_add_adjoint_modulus_sq_le`
* `IsStarNormal.modulus_adjoint_eq`
* `ContinuousLinearMap.norm_cfc_modulus_of_monotoneOn`
* `ContinuousLinearMap.exists_norm_add_lt_add_norm_finTwo`
* `ContinuousLinearMap.exists_norm_sub_eq_norm_add_finTwo`

## References

* Farzaneh Pouladi Najafabadi, Hamid Reza Moradi, *Advanced Refinements of Numerical Radius
  Inequalities*, arXiv:2011.08443 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace NNReal

namespace CStarAlgebra

/-- **Kittaneh's difference--sum norm inequality** in a unital `CStarAlgebra`:
if `0 ≤ S` and `0 ≤ T`, then `‖S - T‖ ≤ ‖S + T‖`. -/
theorem norm_sub_le_norm_add_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {S T : A} (hS : 0 ≤ S) (hT : 0 ≤ T) : ‖S - T‖ ≤ ‖S + T‖ :=
  (CStarAlgebra.norm_sub_le_max_of_nonneg hS hT).trans <|
    max_le (CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hT) hS)
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_left hS) hT)

end CStarAlgebra

namespace ContinuousLinearMap

section DiffLeAdd

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Kittaneh's difference--sum norm inequality** on a Hilbert space over `RCLike 𝕜`:
if `0 ≤ S` and `0 ≤ T` in `H →L[𝕜] H`, then `‖S - T‖ ≤ ‖S + T‖`. -/
theorem norm_sub_le_norm_add_of_nonneg {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ‖S - T‖ ≤ ‖S + T‖ := by
  have hS_pos := nonneg_iff_isPositive.mp hS
  have hT_pos := nonneg_iff_isPositive.mp hT
  have hsa : IsSelfAdjoint (S - T) := hS_pos.isSelfAdjoint.sub hT_pos.isSelfAdjoint
  rw [← hsa.numericalRadius_eq_opNorm, numericalRadius_le_iff (norm_nonneg (S + T))]
  intro x hx
  have hSx : 0 ≤ RCLike.re ⟪x, S x⟫_𝕜 := hS_pos.re_inner_nonneg_right x
  have hTx : 0 ≤ RCLike.re ⟪x, T x⟫_𝕜 := hT_pos.re_inner_nonneg_right x
  have hre : ⟪x, (S - T) x⟫_𝕜 = ((RCLike.re ⟪x, S x⟫_𝕜 - RCLike.re ⟪x, T x⟫_𝕜 : ℝ) : 𝕜) := by
    have hSre : ((RCLike.re ⟪x, S x⟫_𝕜 : ℝ) : 𝕜) = ⟪x, S x⟫_𝕜 :=
      RCLike.conj_eq_iff_re.mp <| by
        rw [inner_conj_symm (S x) x, hS_pos.isSymmetric.apply_clm x x]
    have hTre : ((RCLike.re ⟪x, T x⟫_𝕜 : ℝ) : 𝕜) = ⟪x, T x⟫_𝕜 :=
      RCLike.conj_eq_iff_re.mp <| by
        rw [inner_conj_symm (T x) x, hT_pos.isSymmetric.apply_clm x x]
    rw [sub_apply, inner_sub_right]
    conv_lhs => rw [← hSre, ← hTre]
    rw [← RCLike.ofReal_sub]
  rw [hre, RCLike.norm_ofReal, abs_le]
  have hadd_le : RCLike.re ⟪x, S x⟫_𝕜 + RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖S + T‖ := by
    have hre_add : RCLike.re ⟪x, (S + T) x⟫_𝕜 =
        RCLike.re ⟪x, S x⟫_𝕜 + RCLike.re ⟪x, T x⟫_𝕜 := by
      rw [add_apply, inner_add_right, map_add]
    rw [← hre_add]
    exact (RCLike.re_le_norm _).trans <| (norm_inner_le_norm x _).trans <| by
      simpa [hx] using mul_le_mul_of_nonneg_left ((S + T).le_opNorm x) (norm_nonneg x)
  exact ⟨by linarith, by linarith⟩

end DiffLeAdd

section BlockSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma real_quad_pair_le_of_kittaneh {a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * u + c * v) ^ 2 + (c * u + b * v) ^ 2 ≤
      ((1 / 2 : ℝ) * (a + b + √((a - b) ^ 2 + 4 * c ^ 2))) ^ 2 * (u ^ 2 + v ^ 2) := by
  set Λ : ℝ := (1 / 2 : ℝ) * (a + b + √((a - b) ^ 2 + 4 * c ^ 2))
  have hdisc : 0 ≤ (a - b) ^ 2 + 4 * c ^ 2 := by positivity
  have hsqrt_ge : |a - b| ≤ √((a - b) ^ 2 + 4 * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hΛ_ge_a : a ≤ Λ := by
    have hab : a - b ≤ √((a - b) ^ 2 + 4 * c ^ 2) := (le_abs_self _).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hΛ_ge_b : b ≤ Λ := by
    have hba : b - a ≤ √((a - b) ^ 2 + 4 * c ^ 2) :=
      (neg_sub a b ▸ neg_le_abs (a - b)).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hprod : (Λ - a) * (Λ - b) = c ^ 2 := by
    have hsq : (2 * Λ - a - b) ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := by
      have h2 : 2 * Λ - a - b = √((a - b) ^ 2 + 4 * c ^ 2) := by dsimp only [Λ]; ring
      rw [h2, Real.sq_sqrt hdisc]
    linarith
  have hΛ1 : Λ ^ 2 - (a ^ 2 + c ^ 2) = (a + b) * (Λ - a) := by
    have : (Λ - a) * (Λ - b) = c ^ 2 := hprod
    nlinarith
  have hΛ2 : Λ ^ 2 - (b ^ 2 + c ^ 2) = (a + b) * (Λ - b) := by
    have : (Λ - a) * (Λ - b) = c ^ 2 := hprod
    nlinarith
  have hdiff_id : Λ ^ 2 * (u ^ 2 + v ^ 2) - ((a * u + c * v) ^ 2 + (c * u + b * v) ^ 2) =
      (a + b) * ((Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2) := by
    calc Λ ^ 2 * (u ^ 2 + v ^ 2) - ((a * u + c * v) ^ 2 + (c * u + b * v) ^ 2)
        = (Λ ^ 2 - (a ^ 2 + c ^ 2)) * u ^ 2 - 2 * c * (a + b) * u * v +
            (Λ ^ 2 - (b ^ 2 + c ^ 2)) * v ^ 2 := by ring
      _ = (a + b) * ((Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2) := by
            rw [hΛ1, hΛ2]; ring
  have hquad_nn : 0 ≤ (Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hΛ_ge_a) with hzero | hpos
    · have hc0 : c = 0 := by
        have hsq0 : c ^ 2 = 0 := by rw [← hprod, ← hzero, zero_mul]
        exact sq_eq_zero_iff.mp hsq0
      rw [← hzero, hc0]
      nlinarith [sub_nonneg.mpr hΛ_ge_b, sq_nonneg v]
    · refine nonneg_of_mul_nonneg_left ?_ hpos
      have hid : (Λ - a) * ((Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2) =
          ((Λ - a) * u - c * v) ^ 2 := by
        calc (Λ - a) * ((Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2)
            = ((Λ - a) * u) ^ 2 - 2 * ((Λ - a) * u) * (c * v) +
                ((Λ - a) * (Λ - b)) * v ^ 2 := by ring
          _ = ((Λ - a) * u - c * v) ^ 2 := by rw [hprod]; ring
      rw [mul_comm, hid]
      exact sq_nonneg _
  have hmul_nn : 0 ≤ (a + b) * ((Λ - a) * u ^ 2 - 2 * c * u * v + (Λ - b) * v ^ 2) :=
    mul_nonneg (add_nonneg ha hb) hquad_nn
  linarith

/-- **Kittaneh's block-sum norm inequality**: for positive operators `A, B : H →L[ℂ] H`,
`‖A + B‖ ≤ (1 / 2) * (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + 4 * ‖CFC.sqrt A ∘L CFC.sqrt B‖ ^ 2))`. -/
theorem norm_add_le_half_add_sqrt_of_nonneg {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖A + B‖ ≤ (1 / 2 : ℝ) *
      (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + 4 * ‖CFC.sqrt A ∘L CFC.sqrt B‖ ^ 2)) := by
  set C : H →L[ℂ] H := CFC.sqrt A
  set D : H →L[ℂ] H := CFC.sqrt B
  have hCsa : IsSelfAdjoint C := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hDsa : IsSelfAdjoint D := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hCC : C ∘L C = A := CFC.sqrt_mul_sqrt_self A hA
  have hDD : D ∘L D = B := CFC.sqrt_mul_sqrt_self B hB
  let Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp C D 0 0
  have hY_adj : Y† = blockOp C 0 D 0 := by
    simp [Y, adjoint_blockOp, hCsa.adjoint_eq, hDsa.adjoint_eq]
  have hYYadj : Y ∘L Y† = blockOp (A + B) 0 0 0 := by
    rw [hY_adj, show Y = blockOp C D 0 0 from rfl, blockOp_comp_blockOp]
    simp [hCC, hDD]
  have hYadjY : Y† ∘L Y = blockOp A (C ∘L D) (D ∘L C) B := by
    rw [hY_adj, show Y = blockOp C D 0 0 from rfl, blockOp_comp_blockOp]
    simp [hCC, hDD]
  have hnorm_sum : ‖A + B‖ = ‖Y ∘L Y†‖ := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h1 := (Y ∘L Y†).le_opNorm (WithLp.toLp 2 (x, (0 : H)))
      have hnorm_vec : ‖WithLp.toLp 2 (x, (0 : H))‖ = ‖x‖ := by simp
      have hnorm_img : ‖(Y ∘L Y†) (WithLp.toLp 2 (x, (0 : H)))‖ = ‖(A + B) x‖ := by
        rw [hYYadj, blockOp_apply]; simp
      rwa [hnorm_vec, hnorm_img] at h1
    · refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      rw [hYYadj, blockOp_apply]
      have hfst : ‖z.fst‖ ≤ ‖z‖ := by
        have hsq : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.snd‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hnorm_z :
          ‖WithLp.toLp 2
            ((A + B) z.fst + (0 : H →L[ℂ] H) z.snd,
              (0 : H →L[ℂ] H) z.fst + (0 : H →L[ℂ] H) z.snd)‖ = ‖(A + B) z.fst‖ := by simp
      rw [hnorm_z]
      exact ((A + B).le_opNorm z.fst).trans (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))
  have hnorm_eq : ‖Y ∘L Y†‖ = ‖Y† ∘L Y‖ := by
    rw [← mul_def, ← star_eq_adjoint, CStarRing.norm_self_mul_star,
      ← CStarRing.norm_star_mul_self, star_eq_adjoint, mul_def]
  set Λ : ℝ :=
    (1 / 2 : ℝ) * (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + 4 * ‖C ∘L D‖ ^ 2))
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hDC_norm : ‖D ∘L C‖ = ‖C ∘L D‖ := by
    have hadj : (C ∘L D)† = D ∘L C := by
      rw [adjoint_comp, hCsa.adjoint_eq, hDsa.adjoint_eq]
    rw [← hadj, adjoint.norm_map]
  have hbound : ‖Y† ∘L Y‖ ≤ Λ := by
    refine opNorm_le_bound _ hΛ_nn fun z ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΛ_nn (norm_nonneg _))).mp ?_
    rw [hYadjY, blockOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    have hb1 : ‖A z.fst + (C ∘L D) z.snd‖ ≤ ‖A‖ * ‖z.fst‖ + ‖C ∘L D‖ * ‖z.snd‖ :=
      (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ((C ∘L D).le_opNorm _))
    have hb2 : ‖(D ∘L C) z.fst + B z.snd‖ ≤ ‖C ∘L D‖ * ‖z.fst‖ + ‖B‖ * ‖z.snd‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (B.le_opNorm _))
      rw [← hDC_norm]
      exact (D ∘L C).le_opNorm _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hb2 2
    have hquad : (‖A‖ * ‖z.fst‖ + ‖C ∘L D‖ * ‖z.snd‖) ^ 2 +
        (‖C ∘L D‖ * ‖z.fst‖ + ‖B‖ * ‖z.snd‖) ^ 2 ≤ (Λ * ‖z‖) ^ 2 := by
      have hq := real_quad_pair_le_of_kittaneh (norm_nonneg A) (norm_nonneg B)
        (c := ‖C ∘L D‖) (u := ‖z.fst‖) (v := ‖z.snd‖)
      rw [← WithLp.prod_norm_sq_eq_of_L2 z, ← mul_pow] at hq
      exact hq
    exact (add_le_add hsq1 hsq2).trans hquad
  linarith

/-- For any `A : H →L[ℂ] H`, `‖|A| |A^*|‖ = ‖A ^ 2‖`. -/
theorem norm_modulus_comp_adjoint_modulus (A : H →L[ℂ] H) :
    ‖A.modulus ∘L (A†).modulus‖ = ‖A ^ 2‖ := by
  rw [norm_modulus_comp, norm_comp_modulus, adjoint_adjoint, sq, mul_def]

/-- **Kittaneh's modulus-square sum inequality**:
for any `A : H →L[ℂ] H`, `‖|A|^2 + |A^*|^2‖ ≤ ‖A^2‖ + ‖A‖^2`. -/
theorem norm_modulus_sq_add_adjoint_modulus_sq_le (A : H →L[ℂ] H) :
    ‖A.modulus ^ 2 + (A†).modulus ^ 2‖ ≤ ‖A ^ 2‖ + ‖A‖ ^ 2 := by
  have h1 : 0 ≤ A.modulus ^ 2 :=
    nonneg_iff_isPositive.mpr <| by
      rw [sq, mul_def, modulus_comp_modulus]; exact isPositive_adjoint_comp_self A
  have h2 : 0 ≤ (A†).modulus ^ 2 :=
    nonneg_iff_isPositive.mpr <| by
      rw [sq, mul_def, modulus_comp_modulus]; exact isPositive_adjoint_comp_self (A†)
  have hs1 : CFC.sqrt (A.modulus ^ 2) = A.modulus :=
    CFC.sqrt_sq A.modulus A.modulus_nonneg
  have hs2 : CFC.sqrt ((A†).modulus ^ 2) = (A†).modulus :=
    CFC.sqrt_sq (A†).modulus (A†).modulus_nonneg
  have hn1 : ‖A.modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  have hn2 : ‖(A†).modulus ^ 2‖ = ‖A‖ ^ 2 := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, ← mul_def, ← star_eq_adjoint,
      CStarRing.norm_self_mul_star, sq]
  have hsum := norm_add_le_half_add_sqrt_of_nonneg h1 h2
  rw [hs1, hs2, hn1, hn2, norm_modulus_comp_adjoint_modulus, sub_self, zero_pow two_ne_zero,
    zero_add, show 4 * ‖A ^ 2‖ ^ 2 = (2 * ‖A ^ 2‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)] at hsum
  linarith

/-- For a continuous nonnegative nondecreasing function `f` on `[0, ∞)` and a nontrivial complex
Hilbert space `H`, `‖cfc f A.modulus‖ = f ‖A‖`. -/
theorem norm_cfc_modulus_of_monotoneOn [Nontrivial H] (A : H →L[ℂ] H) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_nn : ∀ t ∈ Set.Ici 0, 0 ≤ f t) :
    ‖cfc f A.modulus‖ = f ‖A‖ := by
  have hA_nn : 0 ≤ A.modulus := A.modulus_nonneg
  have hspec_sub : spectrum ℝ A.modulus ⊆ Set.Ici 0 := fun r hr ↦
    spectrum_nonneg_of_nonneg hA_nn hr
  have hnorm_mem : ‖A‖ ∈ spectrum ℝ A.modulus := by
    simpa [norm_modulus] using CStarAlgebra.norm_mem_spectrum_of_nonneg A.modulus hA_nn
  have hle : ‖cfc f A.modulus‖ ≤ f ‖A‖ := by
    refine norm_cfc_le (hf_nn ‖A‖ (norm_nonneg A)) fun r hr ↦ ?_
    have hr_le : r ≤ ‖A‖ := by
      rw [← norm_modulus A]
      exact (Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn r (hspec_sub hr))]
    exact hf_mono (hspec_sub hr) (norm_nonneg A) hr_le
  have hge : f ‖A‖ ≤ ‖cfc f A.modulus‖ := by
    have hval := norm_apply_le_norm_cfc f A.modulus hnorm_mem (hf_cont.mono hspec_sub)
    rwa [Real.norm_eq_abs, abs_of_nonneg (hf_nn ‖A‖ (norm_nonneg A))] at hval
  exact le_antisymm hle hge

end BlockSum

end ContinuousLinearMap

namespace IsStarNormal

/-- A normal bounded operator has the same modulus as its adjoint: `|A†| = |A|`. -/
theorem modulus_adjoint_eq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : H →L[𝕜] H) [IsStarNormal A] :
    (A†).modulus = A.modulus := by
  refine (ContinuousLinearMap.eq_modulus_iff (T := A) (S := (A†).modulus)).mpr
    ⟨(A†).isPositive_modulus, ?_⟩
  rw [ContinuousLinearMap.modulus_comp_modulus, ContinuousLinearMap.adjoint_adjoint]
  have hcomm : A† ∘L A = A ∘L A† := by
    simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      star_comm_self' A
  exact hcomm.symm

end IsStarNormal

namespace ContinuousLinearMap

section Witnesses

private noncomputable def finTwoBasisVec (i : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single i 1

private noncomputable def finTwoDiagProj (i : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (finTwoBasisVec i) (finTwoBasisVec i)

private lemma finTwoDiagProj_props :
    let P₀ := finTwoDiagProj 0
    let P₁ := finTwoDiagProj 1
    0 ≤ P₀ ∧ 0 ≤ P₁ ∧ P₀ ≠ 0 ∧ P₁ ≠ 0 ∧ ‖P₀‖ = 1 ∧ ‖P₁‖ = 1 ∧
      CFC.sqrt P₀ = P₀ ∧ CFC.sqrt P₁ = P₁ ∧ P₀ ∘L P₁ = 0 ∧ P₀ + P₁ = 1 ∧
      ‖P₀ - P₁‖ = 1 := by
  dsimp only
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖finTwoBasisVec 0‖ = 1 := horth.1 0
  have he1_norm : ‖finTwoBasisVec 1‖ = 1 := horth.1 1
  have he01 : ⟪finTwoBasisVec 0, finTwoBasisVec 1⟫_ℂ = 0 := horth.2 (by decide)
  have he10 : ⟪finTwoBasisVec 1, finTwoBasisVec 0⟫_ℂ = 0 := horth.2 (by decide)
  have he00 : ⟪finTwoBasisVec 0, finTwoBasisVec 0⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, he0_norm]
  have he11 : ⟪finTwoBasisVec 1, finTwoBasisVec 1⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, he1_norm]
  have hP0_nn : 0 ≤ finTwoDiagProj 0 :=
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  have hP1_nn : 0 ≤ finTwoDiagProj 1 :=
    nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  have hP0_norm : ‖finTwoDiagProj 0‖ = 1 := by
    rw [finTwoDiagProj, InnerProductSpace.norm_rankOne, he0_norm, mul_one]
  have hP1_norm : ‖finTwoDiagProj 1‖ = 1 := by
    rw [finTwoDiagProj, InnerProductSpace.norm_rankOne, he1_norm, mul_one]
  have hP0_ne : finTwoDiagProj 0 ≠ 0 := fun h ↦ by simp [h] at hP0_norm
  have hP1_ne : finTwoDiagProj 1 ≠ 0 := fun h ↦ by simp [h] at hP1_norm
  have hP0_sq : finTwoDiagProj 0 ∘L finTwoDiagProj 0 = finTwoDiagProj 0 := by
    ext x
    rw [comp_apply, finTwoDiagProj, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, he00, mul_one]
  have hP1_sq : finTwoDiagProj 1 ∘L finTwoDiagProj 1 = finTwoDiagProj 1 := by
    ext x
    rw [comp_apply, finTwoDiagProj, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, he11, mul_one]
  have hs0 : CFC.sqrt (finTwoDiagProj 0) = finTwoDiagProj 0 :=
    CFC.sqrt_unique (by rw [mul_def, hP0_sq]) hP0_nn
  have hs1 : CFC.sqrt (finTwoDiagProj 1) = finTwoDiagProj 1 :=
    CFC.sqrt_unique (by rw [mul_def, hP1_sq]) hP1_nn
  have hP01 : finTwoDiagProj 0 ∘L finTwoDiagProj 1 = 0 := by
    ext x
    rw [comp_apply, finTwoDiagProj, finTwoDiagProj, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, he01, mul_zero, zero_smul, zero_apply]
  have h0 : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪finTwoBasisVec 0, x⟫_ℂ = x.ofLp 0 := fun x ↦ by
    rw [finTwoBasisVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
  have h1 : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪finTwoBasisVec 1, x⟫_ℂ = x.ofLp 1 := fun x ↦ by
    rw [finTwoBasisVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
  have hsum_one : finTwoDiagProj 0 + finTwoDiagProj 1 = 1 := by
    ext x i; fin_cases i
    · rw [add_apply, finTwoDiagProj, finTwoDiagProj, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, h0, h1, one_apply_eq_self, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, finTwoBasisVec,
        finTwoBasisVec]
      simp
    · rw [add_apply, finTwoDiagProj, finTwoDiagProj, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, h0, h1, one_apply_eq_self, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, finTwoBasisVec,
        finTwoBasisVec]
      simp
  have hdiff_e0 : (finTwoDiagProj 0 - finTwoDiagProj 1) (finTwoBasisVec 0) = finTwoBasisVec 0 := by
    rw [sub_apply, finTwoDiagProj, finTwoDiagProj, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, he00, he10, one_smul, zero_smul, sub_zero]
  have hdiff_ge : 1 ≤ ‖finTwoDiagProj 0 - finTwoDiagProj 1‖ := by
    simpa [hdiff_e0, he0_norm] using
      (finTwoDiagProj 0 - finTwoDiagProj 1).le_opNorm (finTwoBasisVec 0)
  have hdiff_le : ‖finTwoDiagProj 0 - finTwoDiagProj 1‖ ≤ 1 := by
    simpa [hsum_one, norm_one] using norm_sub_le_norm_add_of_nonneg hP0_nn hP1_nn
  exact ⟨hP0_nn, hP1_nn, hP0_ne, hP1_ne, hP0_norm, hP1_norm, hs0, hs1, hP01, hsum_one,
    le_antisymm hdiff_le hdiff_ge⟩

/-- Positive and strict-improvement witness on `EuclideanSpace ℂ (Fin 2)` for
`norm_add_le_half_add_sqrt_of_nonneg`: the orthogonal rank-one projections `P₀` and `P₁` satisfy
`‖P₀ + P₁‖ = 1 < 2 = ‖P₀‖ + ‖P₁‖` and achieve exact equality in Kittaneh's block bound. -/
theorem exists_norm_add_lt_add_norm_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ A ≠ 0 ∧ B ≠ 0 ∧
        ‖A + B‖ = (1 / 2 : ℝ) *
          (‖A‖ + ‖B‖ + √((‖A‖ - ‖B‖) ^ 2 + 4 * ‖CFC.sqrt A ∘L CFC.sqrt B‖ ^ 2)) ∧
        ‖A + B‖ < ‖A‖ + ‖B‖ := by
  rcases finTwoDiagProj_props with
    ⟨hA0, hB0, hAne, hBne, hAnorm, hBnorm, hsA, hsB, hAB0, hsum_one, -⟩
  refine ⟨finTwoDiagProj 0, finTwoDiagProj 1, hA0, hB0, hAne, hBne, ?_, ?_⟩
  · rw [hsum_one, norm_one, hsA, hsB, hAB0, norm_zero, hAnorm, hBnorm]
    norm_num
  · rw [hsum_one, norm_one, hAnorm, hBnorm]
    norm_num

/-- Equality witness on `EuclideanSpace ℂ (Fin 2)` for `norm_sub_le_norm_add_of_nonneg`:
orthogonal rank-one projections `P₀` and `P₁` satisfy `‖P₀ - P₁‖ = 1 = ‖P₀ + P₁‖`. -/
theorem exists_norm_sub_eq_norm_add_finTwo :
    ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ S ∧ 0 ≤ T ∧ S ≠ 0 ∧ T ≠ 0 ∧ ‖S - T‖ = ‖S + T‖ := by
  rcases finTwoDiagProj_props with ⟨hS0, hT0, hSne, hTne, -, -, -, -, -, hsum_one, hdiff_norm⟩
  exact ⟨finTwoDiagProj 0, finTwoDiagProj 1, hS0, hT0, hSne, hTne,
    by rw [hdiff_norm, hsum_one, norm_one]⟩

end Witnesses

end ContinuousLinearMap
