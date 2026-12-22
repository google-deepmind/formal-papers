/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.Spectrum
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Complex Matrix Pseudospectra, Kreiss Constant, and Laplace Resolvent Bounds

For square complex matrices $A \in M_{n \times n}(\mathbb{C})$ equipped with the Euclidean
$\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$, this module develops:

- The open $\varepsilon$-pseudospectrum `Matrix.pseudospectrum`: equivalence of the resolvent-norm
  level set $\{z \in \mathbb{C} : z \in \sigma(A) \text{ or } \|(z I - A)^{-1}\| >
  \varepsilon^{-1}\}$,
  the minimal singular-vector condition $\exists \|x\|_2 = 1,\, \|(z I - A) x\|_2 < \varepsilon$,
  and the eigenvalue perturbation set $\{z \in \mathbb{C} : \exists \|E\|_{2 \to 2} < \varepsilon,\,
  z \in \sigma(A + E)\}$, together with unitary-conjugation invariance.
- The $\varepsilon$-pseudospectral abscissa `Matrix.pseudospectralAbscissa`
  ($\alpha_\varepsilon(A) = \sup_{z \in \Lambda_\varepsilon(A)} \Re z$) and its lower bound
  $\alpha(A) + \varepsilon \le \alpha_\varepsilon(A)$.
- The continuous-time **Kreiss constant** `Matrix.kreissConst`
  ($\mathcal{K}(A) = \sup_{\varepsilon > 0} \alpha_\varepsilon(A) / \varepsilon$), its exact
  equivalence with the right-half-plane resolvent supremum
  $\sup_{\Re z > 0} \Re z \, \|(z I - A)^{-1}\|_{2 \to 2}$, the lower bound $1 \le \mathcal{K}(A)$,
  and the Laplace-transform Kreiss matrix lower bound
  $\mathcal{K}(A) \le \sup_{t \ge 0} \|e^{t A}\|$.

## Main declarations

- `Matrix.pseudospectrum`, `Matrix.mem_pseudospectrum_iff`,
  `Matrix.mem_pseudospectrum_iff_exists_norm_one`,
  `Matrix.mem_pseudospectrum_iff_exists_add_spectrum`,
  `Matrix.pseudospectrum_conj_unitary`.
- `Matrix.pseudospectralAbscissa`, `Matrix.norm_le_of_mem_pseudospectrum`,
  `Matrix.bddAbove_re_image_pseudospectrum`,
  `Matrix.spectralAbscissa_add_le_pseudospectralAbscissa`,
  `Matrix.pseudospectralAbscissa_conj_unitary`.
- `Matrix.kreissConst`, `Matrix.kreissConst_nonneg`,
  `Matrix.one_le_kreissConst_of_bddAbove`,
  `Matrix.forall_pseudospectralAbscissa_div_le_iff`,
  `Matrix.kreissConst_eq_sSup_re_mul_l2_opNorm_inv`,
  `Matrix.kreissConst_conj_unitary`,
  `Matrix.l2_opNorm_inv_sub_le_of_forall_norm_exp_le`,
  `Matrix.kreissConst_le_of_forall_norm_exp_le`,
  `Matrix.kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz`.

## References

* Fasma Diele, Andrew L. Krause, Deborah Lacitignola, Carmela Marangi, Angela Monti, et al.,
  *Transient Instability and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon
  Dynamics*, arXiv:2501.08757 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Open $\varepsilon$-Pseudospectrum and Unitary Invariance -/

section Pseudospectrum

/-- The open $\varepsilon$-pseudospectrum of a complex square matrix `A : Matrix ι ι ℂ` with respect
to the Euclidean $\ell^2$ operator norm, returning `∅` for `ε ≤ 0`. -/
def pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖)}

/-- Definitional expansion of `Matrix.pseudospectrum`. -/
theorem pseudospectrum_def (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectrum ε = {z : ℂ | 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖)} := by rfl

@[simp, grind =]
theorem mem_pseudospectrum_iff {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ A.pseudospectrum ε ↔ 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖) := by rfl

@[simp]
theorem pseudospectrum_of_nonpos (A : Matrix ι ι ℂ) {ε : ℝ} (hε : ε ≤ 0) :
    A.pseudospectrum ε = ∅ := by
  ext z; simp only [mem_pseudospectrum_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ absurd h hε.not_gt

@[simp]
theorem pseudospectrum_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectrum ε = ∅ := by
  ext z
  simp only [mem_pseudospectrum_iff, mem_empty_iff_false, iff_false, not_and, not_or, not_lt]
  intro hε
  refine ⟨by simp [spectrum.of_subsingleton], ?_⟩
  rw [Subsingleton.elim (z • 1 - A)⁻¹ 0, norm_zero]
  exact (inv_pos.mpr hε).le

theorem spectrum_subset_pseudospectrum (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ A ⊆ A.pseudospectrum ε :=
  fun _ hz ↦ ⟨hε, Or.inl hz⟩

theorem pseudospectrum_mono (A : Matrix ι ι ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    A.pseudospectrum ε₁ ⊆ A.pseudospectrum ε₂ := by
  intro z ⟨h1pos, hz⟩
  have h2pos : 0 < ε₂ := h1pos.trans_le hε
  refine ⟨h2pos, hz.imp_right fun hlt ↦ ?_⟩
  exact (inv_anti₀ h1pos hε).trans_lt hlt

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_mul_apply (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- Unitary conjugation preserves the pseudospectrum. -/
@[simp]
theorem pseudospectrum_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).pseudospectrum ε = A.pseudospectrum ε := by
  have hU_mul : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := U.prop.2
  have hU_mul' : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := U.prop.1
  ext z
  have hconj : z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ =
      (U : Matrix ι ι ℂ) * (z • 1 - A) * (U : Matrix ι ι ℂ)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) ↔
      IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hconj,
      Matrix.det_mul, Matrix.det_mul]
    have hdetU : IsUnit ((U : Matrix ι ι ℂ).det) :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ⟨⟨U, (U : Matrix ι ι ℂ)ᴴ, hU_mul, hU_mul'⟩, rfl⟩
    have hdetUh : IsUnit ((U : Matrix ι ι ℂ)ᴴ.det) := by
      rw [Matrix.det_conjTranspose]; exact hdetU.star
    constructor
    · intro h
      have h1 := hdetUh.mul (h.mul hdetU)
      rw [show (U : Matrix ι ι ℂ)ᴴ.det * ((U : Matrix ι ι ℂ).det * (z • 1 - A).det *
          (U : Matrix ι ι ℂ)ᴴ.det * (U : Matrix ι ι ℂ).det) =
          ((U : Matrix ι ι ℂ)ᴴ.det * (U : Matrix ι ι ℂ).det) * (z • 1 - A).det *
            ((U : Matrix ι ι ℂ)ᴴ.det * (U : Matrix ι ι ℂ).det) by ring] at h1
      have hprod : (U : Matrix ι ι ℂ)ᴴ.det * (U : Matrix ι ι ℂ).det = 1 := by
        rw [← Matrix.det_mul, hU_mul', Matrix.det_one]
      rw [hprod, one_mul, mul_one] at h1
      exact h1
    · intro h; exact (hdetU.mul h).mul hdetUh
  have hspec : z ∈ spectrum ℂ ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) ↔
      z ∈ spectrum ℂ A := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using not_congr hunit
  have hinv : ‖(z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)⁻¹‖ =
      ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
    by_cases hu : IsUnit (z • (1 : Matrix ι ι ℂ) - A)
    · have hu' : IsUnit ((U : Matrix ι ι ℂ) * (z • 1 - A) * (U : Matrix ι ι ℂ)ᴴ) := by
        rwa [← hconj, hunit]
      have hinv_eq : ((U : Matrix ι ι ℂ) * (z • 1 - A) * (U : Matrix ι ι ℂ)ᴴ)⁻¹ =
          (U : Matrix ι ι ℂ) * (z • 1 - A)⁻¹ * (U : Matrix ι ι ℂ)ᴴ := by
        refine Matrix.inv_eq_right_inv ?_
        calc ((U : Matrix ι ι ℂ) * (z • 1 - A) * (U : Matrix ι ι ℂ)ᴴ) *
              ((U : Matrix ι ι ℂ) * (z • 1 - A)⁻¹ * (U : Matrix ι ι ℂ)ᴴ)
          _ = (U : Matrix ι ι ℂ) * (z • 1 - A) *
                ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * (z • 1 - A)⁻¹ *
                (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix ι ι ℂ) * ((z • 1 - A) * (z • 1 - A)⁻¹) *
                (U : Matrix ι ι ℂ)ᴴ := by simp [hU_mul', Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
              Matrix.mul_one, hU_mul]
      rw [hconj, hinv_eq, show (U : Matrix ι ι ℂ)ᴴ = ↑(star U) from rfl,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    · have hu' : ¬ IsUnit (z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) :=
        fun h ↦ hu (hunit.mp h)
      have hdet1 : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
        simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using hu
      have hdet2 :
          (z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).det = 0 := by
        simpa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using hu'
      rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simpa [isUnit_iff_ne_zero] using hdet2),
        Matrix.nonsing_inv_apply_not_isUnit _ (by simpa [isUnit_iff_ne_zero] using hdet1)]
  simp only [mem_pseudospectrum_iff, hspec, hinv]

/-- **Minimal singular-value characterization of the pseudospectrum**:
`z ∈ A.pseudospectrum ε ↔ 0 < ε ∧ ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖(z • 1 - A) x‖ < ε`. -/
theorem mem_pseudospectrum_iff_exists_norm_one {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ A.pseudospectrum ε ↔
      0 < ε ∧ ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin x‖ < ε := by
  constructor
  · rintro ⟨hε, hz | hres⟩
    · refine ⟨hε, ?_⟩
      have hdet : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
          isUnit_iff_ne_zero] using hz
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
      have hx₀ : x₀ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
      have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      let x : EuclideanSpace ℂ ι := (‖x₀‖ : ℂ)⁻¹ • x₀
      refine ⟨x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
          inv_mul_cancel₀ hnorm.ne']
      · have hker0 : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x₀ = 0 := by
          apply WithLp.ofLp_injective 2
          change ((z • (1 : Matrix ι ι ℂ) - A) *ᵥ v) = 0
          exact hv
        have hker : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = 0 := by
          rw [map_smul, hker0, smul_zero]
        rw [hker, norm_zero]
        exact hε
    · have hinv_pos : 0 < ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
        (inv_pos.mpr hε).trans hres
      have hne_idx : Nonempty ι := by
        by_contra! hempty
        have : IsEmpty ι := hempty
        rw [Subsingleton.elim (z • (1 : Matrix ι ι ℂ) - A)⁻¹ 0, norm_zero] at hinv_pos
        exact lt_irrefl 0 hinv_pos
      let R := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
      obtain ⟨v, hv1, _, hvR⟩ := exists_unit_eigenvector_conjTranspose_mul_self R
      have hz_notin : z ∉ spectrum ℂ A := by
        intro hmem
        have hdet : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
          simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
            isUnit_iff_ne_zero] using hmem
        have hR0 : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 0 :=
          Matrix.nonsing_inv_apply_not_isUnit _ (by simpa [isUnit_iff_ne_zero] using hdet)
        rw [hR0, norm_zero] at hinv_pos
        exact lt_irrefl 0 hinv_pos
      have hmul : (z • (1 : Matrix ι ι ℂ) - A) * R = 1 := by
        refine Matrix.mul_nonsing_inv _ ?_
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] using
          hz_notin
      let x : EuclideanSpace ℂ ι := (‖R‖ : ℂ)⁻¹ • R.toEuclideanLin v
      refine ⟨hε, x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le, hvR,
          inv_mul_cancel₀ hinv_pos.ne']
      · have hact : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = (‖R‖ : ℂ)⁻¹ • v := by
          rw [map_smul, ← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
        rw [hact, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le, hv1,
          mul_one]
        exact (inv_lt_iff_one_lt_mul₀ hinv_pos).mpr <| by
          have hm := mul_lt_mul_of_pos_right hres hε
          rwa [inv_mul_cancel₀ hε.ne', mul_comm] at hm
  · rintro ⟨hε, x, hx1, hxlt⟩
    refine ⟨hε, ?_⟩
    by_cases hz : z ∈ spectrum ℂ A
    · exact Or.inl hz
    · right
      let R := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
      have hmul : R * (z • (1 : Matrix ι ι ℂ) - A) = 1 := by
        refine Matrix.nonsing_inv_mul _ ?_
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] using
          hz
      have hx_eq : x = R.toEuclideanLin ((z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x) := by
        rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
      have hnorm_le : 1 ≤ ‖R‖ * ‖(z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x‖ := by
        conv_lhs => rw [← hx1, hx_eq]
        simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
          (toEuclideanCLM (𝕜 := ℂ) R).le_opNorm ((z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x)
      have hR_pos : 0 < ‖R‖ := by
        by_contra! hnonpos
        have hR0 : ‖R‖ = 0 := le_antisymm hnonpos (norm_nonneg R)
        rw [hR0, zero_mul] at hnorm_le
        linarith
      have hmul_lt : 1 < ‖R‖ * ε := hnorm_le.trans_lt (mul_lt_mul_of_pos_left hxlt hR_pos)
      exact (inv_lt_iff_one_lt_mul₀ hε).mpr (mul_comm ε ‖R‖ ▸ hmul_lt)

/-- **Perturbation characterization of the pseudospectrum**: `z ∈ A.pseudospectrum ε` if and only
if `z ∈ spectrum ℂ (A + E)` for some matrix perturbation `E` with `‖E‖ < ε`. -/
theorem mem_pseudospectrum_iff_exists_add_spectrum {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ A.pseudospectrum ε ↔
      ∃ E : Matrix ι ι ℂ, ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E) := by
  constructor
  · intro hz
    rw [mem_pseudospectrum_iff_exists_norm_one] at hz
    rcases hz with ⟨hε, x, hx1, hxlt⟩
    let w : EuclideanSpace ℂ ι := (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x
    let E : Matrix ι ι ℂ := Matrix.of fun i j ↦ w.ofLp i * star (x.ofLp j)
    refine ⟨E, ?_, ?_⟩
    · have hE_op : ‖E‖ ≤ ‖w‖ := by
        rw [← l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun y ↦ ?_
        have hact : (toEuclideanCLM (𝕜 := ℂ) E y) = ⟪x, y⟫_ℂ • w := by
          apply WithLp.ofLp_injective 2
          ext i
          rw [toEuclideanCLM_apply, toEuclideanLin, toLpLin_apply]
          simp only [mulVec, dotProduct, E, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hact, norm_smul]
        calc ‖⟪x, y⟫_ℂ‖ * ‖w‖
          _ ≤ (‖x‖ * ‖y‖) * ‖w‖ := by gcongr; exact norm_inner_le_norm x y
          _ = ‖w‖ * ‖y‖ := by rw [hx1, one_mul, mul_comm]
      exact hE_op.trans_lt hxlt
    · have hEx : E.toEuclideanLin x = w := by
        apply WithLp.ofLp_injective 2
        ext i
        rw [toEuclideanLin, toLpLin_apply]
        simp only [mulVec, dotProduct, E, Matrix.of_apply]
        have hsum : (∑ j, (w.ofLp i * star (x.ofLp j)) * x.ofLp j) =
            w.ofLp i * ∑ j, star (x.ofLp j) * x.ofLp j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have h1 : (∑ j, star (x.ofLp j) * x.ofLp j) = 1 := by
          have hin : ⟪x, x⟫_ℂ = (1 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp [hx1]
          rw [← hin]
          simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hsum, h1, mul_one]
      have hzero : (z • (1 : Matrix ι ι ℂ) - (A + E)).toEuclideanLin x = 0 := by
        rw [show z • (1 : Matrix ι ι ℂ) - (A + E) = (z • 1 - A) - E by abel, map_sub,
          LinearMap.sub_apply, hEx, sub_self]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨x.ofLp, fun h ↦ by
        have h0 : x = 0 := WithLp.ofLp_injective 2 h
        rw [h0, norm_zero] at hx1
        exact zero_ne_one hx1, ?_⟩
      exact congrArg WithLp.ofLp hzero
  · rintro ⟨E, hElt, hz⟩
    have hε : 0 < ε := (norm_nonneg E).trans_lt hElt
    rw [mem_pseudospectrum_iff_exists_norm_one]
    refine ⟨hε, ?_⟩
    have hdet : (z • (1 : Matrix ι ι ℂ) - (A + E)).det = 0 := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero] using hz
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hx₀ : x₀ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
    have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let x : EuclideanSpace ℂ ι := (‖x₀‖ : ℂ)⁻¹ • x₀
    have hx1 : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
        inv_mul_cancel₀ hnorm.ne']
    have hact : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = E.toEuclideanLin x := by
      have h0 : (z • (1 : Matrix ι ι ℂ) - (A + E)).toEuclideanLin x₀ = 0 := by
        apply WithLp.ofLp_injective 2
        change ((z • (1 : Matrix ι ι ℂ) - (A + E)) *ᵥ v) = 0
        exact hv
      have h0' : (z • (1 : Matrix ι ι ℂ) - (A + E)).toEuclideanLin x = 0 := by
        rw [map_smul, h0, smul_zero]
      rw [show z • (1 : Matrix ι ι ℂ) - (A + E) = (z • 1 - A) - E by abel, map_sub,
        LinearMap.sub_apply, sub_eq_zero] at h0'
      exact h0'
    refine ⟨x, hx1, ?_⟩
    rw [hact]
    have hle : ‖E.toEuclideanLin x‖ ≤ ‖E‖ * ‖x‖ := by
      simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
        (toEuclideanCLM (𝕜 := ℂ) E).le_opNorm x
    rw [hx1, mul_one] at hle
    exact hle.trans_lt hElt

/-- Points in `A.pseudospectrum ε` satisfy `‖z‖ ≤ ‖A‖ + ε`. -/
theorem norm_le_of_mem_pseudospectrum {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ A.pseudospectrum ε) : ‖z‖ ≤ ‖A‖ + ε := by
  rw [mem_pseudospectrum_iff_exists_norm_one] at hz
  rcases hz with ⟨_, x, hx1, hxlt⟩
  have h1 : ‖(z • (1 : Matrix ι ι ℂ)).toEuclideanLin x‖ = ‖z‖ := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, norm_smul, hx1, mul_one]
  have h2 : ‖A.toEuclideanLin x‖ ≤ ‖A‖ := by
    simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM, hx1] using
      (toEuclideanCLM (𝕜 := ℂ) A).le_opNorm x
  have htri : ‖z‖ ≤ ‖(z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x‖ + ‖A.toEuclideanLin x‖ := by
    rw [← h1, show (z • (1 : Matrix ι ι ℂ)).toEuclideanLin x =
      (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x + A.toEuclideanLin x by
        simp [map_sub, sub_add_cancel]]
    exact norm_add_le _ _
  linarith

end Pseudospectrum

/-! ### Pseudospectral Abscissa and Kreiss Constant -/

section Kreiss

/-- The $\varepsilon$-pseudospectral abscissa
$\alpha_\varepsilon(A) = \sup_{z \in \Lambda_\varepsilon(A)} \Re z$. -/
def pseudospectralAbscissa (A : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  sSup (Complex.re '' A.pseudospectrum ε)

theorem pseudospectralAbscissa_def (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectralAbscissa ε = sSup (Complex.re '' A.pseudospectrum ε) := by rfl

@[simp]
theorem pseudospectralAbscissa_of_nonpos (A : Matrix ι ι ℂ) {ε : ℝ} (hε : ε ≤ 0) :
    A.pseudospectralAbscissa ε = 0 := by
  simp [pseudospectralAbscissa_def, pseudospectrum_of_nonpos A hε]

@[simp]
theorem pseudospectralAbscissa_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectralAbscissa ε = 0 := by
  simp [pseudospectralAbscissa_def]

theorem bddAbove_re_image_pseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    BddAbove (Complex.re '' A.pseudospectrum ε) :=
  ⟨‖A‖ + ε, by
    rintro _ ⟨z, hz, rfl⟩
    exact (RCLike.re_le_norm (K := ℂ) z).trans (norm_le_of_mem_pseudospectrum hz)⟩

theorem re_le_pseudospectralAbscissa {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ A.pseudospectrum ε) : z.re ≤ A.pseudospectralAbscissa ε :=
  le_csSup (bddAbove_re_image_pseudospectrum A ε) (mem_image_of_mem Complex.re hz)

/-- For `[Nonempty ι]` and `0 < ε`, the open $\varepsilon$-pseudospectrum gives
`A.spectralAbscissa + ε ≤ A.pseudospectralAbscissa ε`. -/
theorem spectralAbscissa_add_le_pseudospectralAbscissa [Nonempty ι] (A : Matrix ι ι ℂ) {ε : ℝ}
    (hε : 0 < ε) : A.spectralAbscissa + ε ≤ A.pseudospectralAbscissa ε := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  rw [← hre]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let r : ℝ := max (ε - δ / 2) 0
  have hr_nonneg : 0 ≤ r := le_max_right _ _
  have hr_lt : r < ε := max_lt (by linarith) hε
  have hmem : μ + (r : ℂ) ∈ A.pseudospectrum ε := by
    rw [mem_pseudospectrum_iff_exists_add_spectrum]
    refine ⟨(r : ℂ) • (1 : Matrix ι ι ℂ), ?_, ?_⟩
    · rw [← l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
      change r * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)‖ < ε
      exact (mul_le_of_le_one_right hr_nonneg ContinuousLinearMap.norm_id_le).trans_lt hr_lt
    · simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        add_smul, add_sub_add_right_eq_sub] using hμ
  have hle : (μ + (r : ℂ)).re ≤ A.pseudospectralAbscissa ε := re_le_pseudospectralAbscissa hmem
  have hre_add : (μ + (r : ℂ)).re = μ.re + r := by simp
  have hr_ge : ε - δ / 2 ≤ r := le_max_left _ _
  linarith

@[simp]
theorem pseudospectralAbscissa_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).pseudospectralAbscissa ε =
      A.pseudospectralAbscissa ε := by
  simp only [pseudospectralAbscissa_def, pseudospectrum_conj_unitary]

/-- The continuous-time **Kreiss constant**
$\mathcal{K}(A) = \sup_{\varepsilon > 0} \alpha_\varepsilon(A) / \varepsilon$ of a complex square
matrix `A : Matrix ι ι ℂ` (returning `0` on an empty index type or when the ratio set is unbounded
above). -/
def kreissConst (A : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)

theorem kreissConst_def (A : Matrix ι ι ℂ) :
    A.kreissConst = sSup ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0) := by rfl

@[simp]
theorem kreissConst_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) : A.kreissConst = 0 := by
  simp [kreissConst_def]

theorem kreissConst_nonneg (A : Matrix ι ι ℂ) : 0 ≤ A.kreissConst := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp
  · by_cases hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)
    · let ε₀ : ℝ := max (-A.spectralAbscissa) 0 + 1
      have hε₀ : 0 < ε₀ := by positivity
      have hge0 : 0 ≤ A.pseudospectralAbscissa ε₀ / ε₀ := by
        refine div_nonneg ?_ hε₀.le
        have hsa := spectralAbscissa_add_le_pseudospectralAbscissa A hε₀
        linarith [le_max_left (-A.spectralAbscissa) 0]
      exact hge0.trans (le_csSup hbdd ⟨ε₀, hε₀, rfl⟩)
    · rw [kreissConst_def, Real.sSup_of_not_bddAbove hbdd]

@[simp]
theorem kreissConst_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).kreissConst = A.kreissConst := by
  simp only [kreissConst_def, pseudospectralAbscissa_conj_unitary]

/-- **Dual resolvent equivalence for the Kreiss constant**: for `0 ≤ M`,
`∀ ε > 0, A.pseudospectralAbscissa ε / ε ≤ M` holds iff every eigenvalue of `A` has `μ.re ≤ 0` and
`∀ z : ℂ, 0 < z.re → z.re * ‖(z • 1 - A)⁻¹‖ ≤ M`. -/
theorem forall_pseudospectralAbscissa_div_le_iff (A : Matrix ι ι ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∀ ε > 0, A.pseudospectralAbscissa ε / ε ≤ M) ↔
      (∀ μ ∈ spectrum ℂ A, μ.re ≤ 0) ∧ ∀ z : ℂ, 0 < z.re → z.re * ‖(z • 1 - A)⁻¹‖ ≤ M := by
  constructor
  · intro h
    have hspec : ∀ μ ∈ spectrum ℂ A, μ.re ≤ 0 := fun μ hμ ↦ by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have h1 : μ.re ≤ A.pseudospectralAbscissa ((δ / 2) / max M 1) :=
        re_le_pseudospectralAbscissa (spectrum_subset_pseudospectrum A (by positivity) hμ)
      have h2 := (div_le_iff₀ (by positivity : 0 < (δ / 2) / max M 1)).mp (h _ (by positivity))
      have h3 : M * ((δ / 2) / max M 1) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [le_max_left M 1, le_max_right M 1]
      linarith
    refine ⟨hspec, fun z hzre ↦ ?_⟩
    set Rnorm := ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
    rcases eq_or_lt_of_le (norm_nonneg (z • (1 : Matrix ι ι ℂ) - A)⁻¹) with hR0 | hRpos
    · rw [show Rnorm = 0 from hR0.symm, mul_zero]; exact hM
    · have hle : ∀ δ > 0, z.re ≤ M * (Rnorm⁻¹ + δ) := fun δ hδ ↦ by
        let ε : ℝ := Rnorm⁻¹ + δ
        have hε : 0 < ε := by positivity
        have hmem : z ∈ A.pseudospectrum ε := by
          refine ⟨hε, Or.inr ?_⟩
          exact (inv_lt_iff_one_lt_mul₀ hε).mpr <| by
            rw [mul_comm]
            change 1 < (Rnorm⁻¹ + δ) * Rnorm
            rw [add_mul, inv_mul_cancel₀ hRpos.ne']
            linarith [mul_pos hδ hRpos]
        exact (re_le_pseudospectralAbscissa hmem).trans
          ((div_le_iff₀ hε).mp (h ε hε))
      have hzR : z.re ≤ M * Rnorm⁻¹ := by
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        have h := hle ((η / 2) / max M 1) (by positivity)
        have hm : M * ((η / 2) / max M 1) ≤ η / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [le_max_left M 1, le_max_right M 1]
        linarith
      exact (le_mul_inv_iff₀ hRpos).mp hzR
  · rintro ⟨hspec, hres⟩ ε hε
    refine (div_le_iff₀ hε).mpr ?_
    rcases (A.pseudospectrum ε).eq_empty_or_nonempty with h_empty | h_ne
    · simp only [pseudospectralAbscissa_def, h_empty, image_empty, Real.sSup_empty]
      positivity
    · refine csSup_le (h_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨_, hμ | hlt⟩
      · exact (hspec z hμ).trans (by positivity)
      · rcases le_or_gt z.re 0 with hzre | hzre
        · exact hzre.trans (by positivity)
        · have hzM := hres z hzre
          have hmul : z.re * ε⁻¹ ≤ M :=
            (mul_le_mul_of_nonneg_left hlt.le hzre.le).trans hzM
          have hmul2 := mul_le_mul_of_nonneg_right hmul hε.le
          rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hmul2

theorem bddAbove_pseudospectralAbscissa_div_iff (A : Matrix ι ι ℂ) :
    BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0) ↔
      ∃ M : ℝ, 0 ≤ M ∧ (∀ μ ∈ spectrum ℂ A, μ.re ≤ 0) ∧
        ∀ z : ℂ, 0 < z.re → z.re * ‖(z • 1 - A)⁻¹‖ ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    exact (forall_pseudospectralAbscissa_div_le_iff A (le_max_right M 0)).mp fun ε hε ↦
      (hM ⟨ε, hε, rfl⟩).trans (le_max_left M 0)
  · rintro ⟨M, hM, hspec, hres⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact (forall_pseudospectralAbscissa_div_le_iff A hM).mpr ⟨hspec, hres⟩ ε hε

/-- Under bounded Kreiss ratio (`BddAbove`), `A.kreissConst` equals the right-half-plane
resolvent supremum `sSup ((fun z : ℂ ↦ z.re * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 0 < z.re})`. -/
theorem kreissConst_eq_sSup_re_mul_l2_opNorm_inv (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)) :
    A.kreissConst = sSup ((fun z : ℂ ↦ z.re * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 0 < z.re}) := by
  obtain ⟨M, hM, hspec, hres⟩ := (bddAbove_pseudospectralAbscissa_div_iff A).mp hbdd
  have hbdd_R : BddAbove ((fun z : ℂ ↦ z.re * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 0 < z.re}) :=
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hres z hz⟩
  have hne_R : ((fun z : ℂ ↦ z.re * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 0 < z.re}).Nonempty :=
    ⟨1 * ‖((1 : ℂ) • 1 - A)⁻¹‖, 1, by simp, rfl⟩
  have hne_eps : ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0).Nonempty :=
    ⟨A.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_eps ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hK_pos : 0 ≤ sSup ((fun z : ℂ ↦ z.re * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 0 < z.re}) :=
      Real.sSup_nonneg fun _ ⟨z, hz, hw⟩ ↦ hw ▸ mul_nonneg (le_of_lt hz) (norm_nonneg _)
    exact (forall_pseudospectralAbscissa_div_le_iff A hK_pos).mpr
      ⟨hspec, fun z hz ↦ le_csSup hbdd_R ⟨z, hz, rfl⟩⟩ ε hε
  · refine csSup_le hne_R ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ((forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
      fun ε hε ↦ le_csSup hbdd ⟨ε, hε, rfl⟩).2 z hz

theorem one_le_kreissConst_of_bddAbove [Nonempty ι] (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)) :
    1 ≤ A.kreissConst := by
  obtain ⟨μ, hμ, _⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  rw [toComplex_complex] at hμ
  have hspec_res := ((forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
    fun ε hε ↦ le_csSup hbdd ⟨ε, hε, rfl⟩)
  have hmu_le : μ.re ≤ 0 := hspec_res.1 μ hμ
  have hdet : (μ • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = μ • v := by
    have hsub : (μ • (1 : Matrix ι ι ℂ)) *ᵥ v - A *ᵥ v = 0 := by
      simpa [sub_mulVec] using hv
    rw [smul_mulVec, one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hAx : A.toEuclideanLin x = μ • x := by
    apply WithLp.ofLp_injective 2; simpa [toLpLin_apply, x] using hAv
  have hbound : ∀ r : ℝ, 0 < r → r / (r - μ.re) ≤ A.kreissConst := fun r hr ↦ by
    let z : ℂ := ⟨r, μ.im⟩
    have hzre : 0 < z.re := hr
    have hz_not : z ∉ spectrum ℂ A := fun hmem ↦ by
      have := hspec_res.1 z hmem
      simp only [z] at this
      linarith
    have hinv : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ * (z • (1 : Matrix ι ι ℂ) - A) = 1 := by
      refine Matrix.nonsing_inv_mul _ ?_
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] using
        hz_not
    have hact : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = (z - μ) • x := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        hAx, sub_smul]
    have hx_back : x = (z - μ) • ((z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin x := by
      have h1 := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin x) hinv
      rw [toEuclideanLin_mul_apply, hact, map_smul, toEuclideanLin_one_apply] at h1
      exact h1.symm
    have hnorm_le : ‖x‖ ≤ ‖z - μ‖ * (‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖x‖) := by
      conv_lhs => rw [hx_back]
      rw [norm_smul]
      gcongr
      simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹).le_opNorm x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hnorm_eq : ‖z - μ‖ = r - μ.re := by
      rw [show z - μ = ((r - μ.re : ℝ) : ℂ) from Complex.ext (by simp [z]) (by simp [z]),
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm_eq] at hnorm_le
    have h1_le : 1 ≤ (r - μ.re) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      have := mul_le_mul_of_nonneg_right hnorm_le (inv_nonneg.mpr hx_pos.le)
      rwa [mul_inv_cancel₀ hx_pos.ne', mul_assoc, mul_assoc, mul_inv_cancel₀ hx_pos.ne',
        mul_one] at this
    have hK_res := hspec_res.2 z hzre
    rw [show z.re = r from rfl] at hK_res
    have hdiv : (r - μ.re)⁻¹ ≤ ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    calc r / (r - μ.re)
      _ = r * (r - μ.re)⁻¹ := div_eq_mul_inv _ _
      _ ≤ r * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := mul_le_mul_of_nonneg_left hdiv hr.le
      _ ≤ A.kreissConst := hK_res
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let r' : ℝ := max 1 ((-μ.re) / (δ / 2) + 1)
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrem : (-μ.re) / (δ / 2) + 1 ≤ r' := le_max_right _ _
  have hrmu : 0 < r' - μ.re := by linarith
  have h1 : 1 - δ / 2 ≤ r' / (r' - μ.re) := by
    rw [le_div_iff₀ hrmu]
    have hnonneg : (-μ.re) ≤ (δ / 2) * r' := by
      have hm := mul_le_mul_of_nonneg_left hrem (by positivity : 0 ≤ δ / 2)
      field_simp [hδ.ne'] at hm
      linarith
    nlinarith [neg_nonneg.mpr hmu_le]
  linarith [hbound r' hr'_pos]

/-- **Laplace-transform resolvent bound**: if `∀ t ≥ 0, ‖exp ((t : ℂ) • A)‖ ≤ M`, then every
eigenvalue of `A` lies in `{μ | μ.re ≤ 0}` and `z.re * ‖(z • 1 - A)⁻¹‖ ≤ M` for all `0 < z.re`. -/
theorem l2_opNorm_inv_sub_le_of_forall_norm_exp_le (A : Matrix ι ι ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • A)‖ ≤ M) :
    (∀ μ ∈ spectrum ℂ A, μ.re ≤ 0) ∧
      ∀ z : ℂ, 0 < z.re → z.re * ‖(z • 1 - A)⁻¹‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hspec : ∀ μ ∈ spectrum ℂ A, μ.re ≤ 0 := fun μ hμ ↦ by
    by_contra! hpos
    have hne_idx : Nonempty ι := by
      by_contra! hempty
      have : IsEmpty ι := hempty
      simp [spectrum.of_subsingleton] at hμ
    let t : ℝ := max 0 ((Real.log (M + 1) + 1) / μ.re)
    have ht0 : 0 ≤ t := le_max_left _ _
    have h1 : Real.exp (t * μ.re) ≤ Real.exp (t * A.spectralAbscissa) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by
          simpa only [spectralAbscissa_complex_eq] using
            re_le_spectralAbscissa (A := A) (by simpa [toComplex_complex] using hμ))
        ht0)
    have h2 := h1.trans (exp_smul_spectralAbscissa_le_l2_opNorm_exp A ht0) |>.trans (hM t ht0)
    have htmu : Real.log (M + 1) < t * μ.re := by
      have hm := mul_le_mul_of_nonneg_right (le_max_right 0 ((Real.log (M + 1) + 1) / μ.re))
        hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hm
      linarith
    have hlt := Real.exp_lt_exp.mpr htmu
    rw [Real.exp_log (by linarith)] at hlt
    linarith
  refine ⟨hspec, fun z hzre ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with _ | hne
  · rw [Subsingleton.elim (z • (1 : Matrix ι ι ℂ) - A)⁻¹ 0, norm_zero, mul_zero]
    exact hM0
  have hz_not : z ∉ spectrum ℂ A := fun hmem ↦ by linarith [hspec z hmem]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) A
  let Z : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)
  have hexp_eq : ∀ s : ℝ, toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)) = exp (s • T) := fun s ↦ by
    rw [Matrix.toEuclideanCLM_exp, map_smul, Complex.coe_smul]
  have hZB : Z * B = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), map_one]
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ ↦ (-Complex.exp (-((t : ℂ) * z))) • exp (t • T))
      (Complex.exp (-((s : ℂ) * z)) • (B * exp (s • T))) s := by
    intro s
    have hc : HasDerivAt (fun t : ℝ ↦ -Complex.exp (-((t : ℂ) * z)))
        (z * Complex.exp (-((s : ℂ) * z))) s := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * z)) (-((1 : ℂ) * z)) s := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
          Complex.ofRealCLM.hasDerivAt
        exact (hlin.mul_const z).neg
      have hd2 := (Complex.hasDerivAt_exp _).comp s hd1
      refine hd2.neg.congr_deriv ?_
      ring
    have hE : HasDerivAt (fun t : ℝ ↦ exp (t • T)) (exp (s • T) * T) s :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) T s
    refine (hc.smul hE).congr_deriv ?_
    have hcommT : T * exp (s • T) = exp (s • T) * T :=
      ((Commute.refl T).smul_right s).exp_right.eq
    have hBdef : B = z • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) - T := by
      simp [B, T, map_sub, map_smul, map_one]
    rw [hBdef, sub_mul, smul_mul_assoc, one_mul, hcommT, smul_sub, smul_smul, neg_smul,
      add_comm, mul_comm z _]
    abel
  have hint_eq : ∀ Tlim : ℝ, 0 ≤ Tlim →
      ∫ t in (0 : ℝ)..Tlim, Complex.exp (-((t : ℂ) * z)) • exp (t • T) =
        Z * (1 - Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T)) := fun Tlim _ ↦ by
    have hcont : Continuous (fun t : ℝ ↦
        Complex.exp (-((t : ℂ) * z)) • (B * exp (t • T))) := by
      have hc1 : Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) * z)) :=
        Complex.continuous_exp.comp (continuous_neg.comp
          (Complex.continuous_ofReal.mul continuous_const))
      have hc2 : Continuous fun t : ℝ ↦ B * exp (t • T) :=
        continuous_const.mul (differentiable_exp_smul_const ℝ T).continuous
      exact hc1.smul hc2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hcont.intervalIntegrable 0 Tlim)
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, zero_smul, exp_zero,
      neg_smul, one_smul, sub_neg_eq_add] at hftc
    let L : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ]
        (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      ContinuousLinearMap.mul ℝ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) B
    have hint_lap : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * z)) • exp (t • T)) MeasureTheory.volume 0 Tlim := by
      have hc1 : Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) * z)) :=
        Complex.continuous_exp.comp (continuous_neg.comp
          (Complex.continuous_ofReal.mul continuous_const))
      exact (hc1.smul (differentiable_exp_smul_const ℝ T).continuous).intervalIntegrable 0 Tlim
    have hcomp : ∫ t in (0 : ℝ)..Tlim, L (Complex.exp (-((t : ℂ) * z)) • exp (t • T)) =
        L (∫ t in (0 : ℝ)..Tlim, Complex.exp (-((t : ℂ) * z)) • exp (t • T)) :=
      L.intervalIntegral_comp_comm hint_lap
    have hL_eq : (fun t : ℝ ↦ L (Complex.exp (-((t : ℂ) * z)) • exp (t • T))) =
        fun t : ℝ ↦ Complex.exp (-((t : ℂ) * z)) • (B * exp (t • T)) := by
      ext t
      simp [L, ContinuousLinearMap.mul_apply']
    rw [hL_eq] at hcomp
    have hmain : B * ∫ t in (0 : ℝ)..Tlim, Complex.exp (-((t : ℂ) * z)) • exp (t • T) =
        1 - Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T) := by
      change L (∫ t in (0 : ℝ)..Tlim, Complex.exp (-((t : ℂ) * z)) • exp (t • T)) = _
      rw [← hcomp, hftc]
      abel
    have hmul_inv := congrArg (fun X ↦ Z * X) hmain
    rwa [← mul_assoc, hZB, one_mul] at hmul_inv
  have hnorm_bound : ∀ Tlim : ℝ, 0 ≤ Tlim →
      ‖Z * (1 - Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T))‖ ≤ M / z.re :=
    fun Tlim hTlim ↦ by
    rw [← hint_eq Tlim hTlim]
    have hscalar :
        IntervalIntegrable (fun t : ℝ ↦ M * Real.exp (-t * z.re)) MeasureTheory.volume 0 Tlim :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_neg).mul continuous_const))).intervalIntegrable 0 Tlim
    have hnorm_int : ‖∫ t in (0 : ℝ)..Tlim, Complex.exp (-((t : ℂ) * z)) • exp (t • T)‖ ≤
        ∫ t in (0 : ℝ)..Tlim, M * Real.exp (-t * z.re) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hTlim (.of_forall fun t ht ↦ ?_) hscalar
      rw [norm_smul, Complex.norm_exp]
      have hre : (-((t : ℂ) * z)).re = -t * z.re := by simp
      rw [hre, ← hexp_eq t, l2_opNorm_toEuclideanCLM, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM t ht.1.le) (Real.exp_pos _).le
    have hval : ∫ t in (0 : ℝ)..Tlim, M * Real.exp (-t * z.re) =
        M * ((1 - Real.exp (-Tlim * z.re)) / z.re) := by
      have hderiv_s : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(M / z.re) * Real.exp (-s * z.re))
          (M * Real.exp (-t * z.re)) t := fun t ↦ by
        have hd := ((hasDerivAt_id t).neg.mul_const z.re).exp.const_mul (-(M / z.re))
        refine hd.congr_deriv ?_
        simp only [Pi.neg_apply, id_eq]
        field_simp [hzre.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_s t) hscalar]
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      ring
    have hle_rhs : M * ((1 - Real.exp (-Tlim * z.re)) / z.re) ≤ M / z.re := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hzre.le
      nlinarith [(Real.exp_pos (-Tlim * z.re)).le]
    exact hnorm_int.trans (hval.symm ▸ hle_rhs)
  have htend : Tendsto (fun Tlim : ℝ ↦
      ‖Z * (1 - Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T))‖)
      atTop (𝓝 ‖Z‖) := by
    have htail : Tendsto (fun Tlim : ℝ ↦ Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T))
        atTop (𝓝 (0 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim_exp : Tendsto (fun Tlim : ℝ ↦ Real.exp (-Tlim * z.re) * M) atTop (𝓝 0) := by
        have h1 : Tendsto (fun Tlim : ℝ ↦ Real.exp (-(z.re * Tlim))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hzre)
        simpa only [neg_mul, mul_comm z.re, zero_mul] using h1.mul_const M
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with Tlim hTlim
      rw [norm_smul, Complex.norm_exp, show (-((Tlim : ℂ) * z)).re = -Tlim * z.re by simp,
        ← hexp_eq Tlim, l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_left (hM Tlim hTlim) (Real.exp_pos _).le
    have hprod : Tendsto (fun Tlim : ℝ ↦
        Z * (1 - Complex.exp (-((Tlim : ℂ) * z)) • exp (Tlim • T))) atTop (𝓝 (Z * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub htail)
    simpa only [sub_zero, mul_one] using hprod.norm
  have hnorm_le : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M / z.re := by
    rw [← l2_opNorm_toEuclideanCLM]
    exact le_of_tendsto htend
      ((eventually_ge_atTop (0 : ℝ)).mono fun Tlim hT ↦ hnorm_bound Tlim hT)
  calc z.re * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
    _ ≤ z.re * (M / z.re) := mul_le_mul_of_nonneg_left hnorm_le hzre.le
    _ = M := mul_div_cancel₀ M hzre.ne'

/-- **Kreiss matrix lower bound**: if `∀ t ≥ 0, ‖exp ((t : ℂ) • A)‖ ≤ M`, then
`A.kreissConst ≤ M`. -/
theorem kreissConst_le_of_forall_norm_exp_le (A : Matrix ι ι ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • A)‖ ≤ M) :
    A.kreissConst ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  rcases isEmpty_or_nonempty ι with _ | hne
  · simpa using hM0
  have hres := l2_opNorm_inv_sub_le_of_forall_norm_exp_le A hM
  have heps := (forall_pseudospectralAbscissa_div_le_iff A hM0).mpr hres
  refine csSup_le ⟨A.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  exact heps ε hε

/-- For a complex Hurwitz-stable matrix (`∀ μ ∈ spectrum ℂ A, μ.re < 0`), the semigroup norms on
`[0, ∞)` are bounded above and satisfy
`A.kreissConst ≤ sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0)`. -/
theorem kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    BddAbove ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ∧
      A.kreissConst ≤ sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · rintro _ ⟨t, _, rfl⟩
      dsimp only
      rw [Subsingleton.elim (exp ((t : ℂ) • A)) 0, norm_zero]
    · rw [kreissConst_of_isEmpty]
      exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _)
  have hbounded : BddAbove ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) := by
    let T := toEuclideanCLM (𝕜 := ℂ) A
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      .restrictScalars ℚ ℂ _
    have hexp_spec : ∀ w ∈ spectrum ℂ (exp T), ‖w‖₊ < 1 := by
      intro w hw
      have h1 : w ∈ exp '' spectrum ℂ T := by rwa [← spectrum.map_exp]
      obtain ⟨μ, hμ, rfl⟩ := h1
      have hμA : μ ∈ spectrum ℂ A := by
        change μ ∈ spectrum ℂ ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv A) at hμ
        rwa [AlgEquiv.spectrum_eq] at hμ
      rw [← NNReal.coe_lt_coe, coe_nnNorm, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp,
        NNReal.coe_one, Real.exp_lt_one_iff]
      exact hspec μ hμA
    have hρ := spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun z hz ↦ by
      simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.2 (hexp_spec z hz)
    rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_one, ENNReal.ofReal_lt_one] at hρ
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hρ
    simp only [one_pow, mul_one] at hC
    refine ⟨C * Real.exp ‖T‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [← l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_exp, map_smul]
    exact TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le
      ContinuousLinearMap.norm_id_le hC ht
  refine ⟨hbounded, kreissConst_le_of_forall_norm_exp_le A fun t ht ↦ ?_⟩
  exact le_csSup hbounded ⟨t, ht, rfl⟩

/-- When the Kreiss ratios are bounded above, every point `z` in the open right half-plane
satisfies `z.re * ‖(z • 1 - A)⁻¹‖ ≤ A.kreissConst`. -/
theorem re_mul_l2_opNorm_inv_le_kreissConst (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {z : ℂ} (hz : 0 < z.re) : z.re * ‖(z • 1 - A)⁻¹‖ ≤ A.kreissConst :=
  ((forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
    fun ε hε ↦ le_csSup hbdd ⟨ε, hε, rfl⟩).2 z hz

theorem bddAbove_pseudospectralAbscissa_div_of_hurwitz (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0) := by
  obtain ⟨hbdd, _⟩ := kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz A hspec
  set M := sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0)
  have hM0 : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hres := l2_opNorm_inv_sub_le_of_forall_norm_exp_le A fun t ht ↦
    le_csSup hbdd ⟨t, ht, rfl⟩
  exact (bddAbove_pseudospectralAbscissa_div_iff A).mpr ⟨M, hM0, hres.1, hres.2⟩

theorem one_le_kreissConst_of_hurwitz [Nonempty ι] (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) : 1 ≤ A.kreissConst :=
  one_le_kreissConst_of_bddAbove A (bddAbove_pseudospectralAbscissa_div_of_hurwitz A hspec)

theorem re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) {z : ℂ} (hz : 0 < z.re) :
    z.re * ‖(z • 1 - A)⁻¹‖ ≤ A.kreissConst :=
  re_mul_l2_opNorm_inv_le_kreissConst A (bddAbove_pseudospectralAbscissa_div_of_hurwitz A hspec) hz

end Kreiss

end Matrix
