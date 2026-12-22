module

public import PaperLib.InformationTheory.Quantum.PositiveMaps
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Topology.Instances.Matrix

/-!
# Sandwiched Rényi and Umegaki Data Processing Inequalities

For finite-dimensional complex matrix algebras `Matrix m m ℂ`, this module establishes the
Müller–Hermes–Reeb Hadamard three-lines proof of sandwiched Rényi monotonicity (`p > 1`), the
Umegaki relative entropy data processing inequality for positive trace-preserving linear maps on
positive definite matrices, arbitrary positive semidefinite matrices, and density matrices, partial
trace and multipartite marginal monotonicity, the Gibbs-preserving free-energy and Landauer
entropy-production inequalities, and concrete `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.PosDef.re_trace_sandwichedRenyi_map_le`: Müller–Hermes–Reeb sandwiched Rényi
  monotonicity for `p > 1` under positive trace-preserving maps.
- `Matrix.PosDef.relativeEntropy_map_le`, `Matrix.PosSemidef.relativeEntropy_map_le`, and
  `Matrix.IsDensityMatrix.relativeEntropy_map_le`: Umegaki relative entropy data processing
  inequality `relativeEntropy (Φ A) (Φ B) ≤ relativeEntropy A B` for positive trace-preserving
  maps `Φ`.
- `Matrix.PosSemidef.relativeEntropy_partialTraceRight_le`,
  `Matrix.IsDensityMatrix.relativeEntropy_partialTraceRight_le`,
  `Matrix.PosSemidef.relativeEntropy_partialTraceLeft_le`,
  `Matrix.IsDensityMatrix.relativeEntropy_partialTraceLeft_le`,
  `Matrix.PosSemidef.relativeEntropy_marginal_le`, and
  `Matrix.IsDensityMatrix.relativeEntropy_marginal_le`: partial-trace and multipartite marginal
  monotonicity of Umegaki relative entropy.
- `Matrix.IsHermitian.relativeEntropy_gibbsDensity_inv`,
  `Matrix.IsHermitian.re_trace_mul_sub_vonNeumannEntropy_map_le`,
  `Matrix.IsHermitian.mul_re_trace_sub_le_vonNeumannEntropy_sub`,
  `Matrix.IsHermitian.re_trace_mul_sub_mul_vonNeumannEntropy_map_le`, and
  `Matrix.IsUnitalMap.vonNeumannEntropy_le_map`: Gibbs-preserving free-energy monotonicity,
  Landauer's entropy-production inequality, and entropy increase under unital channels.
- `Matrix.exists_qubit_dephasing_strict_dataProcessing`,
  `Matrix.exists_bipartite_partialTraceRight_strict_dataProcessing`,
  `Matrix.exists_gibbs_thermalizing_strict_landauer`,
  `Matrix.exists_tracePreservingMap_not_isPositiveMap_strict_relativeEntropy`, and
  `Matrix.exists_isPositiveMap_not_tracePreservingMap_strict_relativeEntropy`: concrete `Fin 2`
  non-vacuity and hypothesis-sharpness witnesses.

## References

* Alain Joye, Marco Merkli, *The contact temperature of arbitrary quantum states*,
  arXiv:2606.31969 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Section 1: Sandwiched Rényi Monotonicity (`p > 1`) -/

section SandwichedRenyi
section
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_unitary_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitaryGroup m ℂ) : ‖(U : Matrix m m ℂ)‖ ≤ 1 := by
  rw [← Matrix.mul_one (U : Matrix m m ℂ), CStarRing.norm_mem_unitary_mul _ U.property]
  exact Matrix.l2_opNorm_one_le

private lemma norm_trace_mul_posSemidef_le {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m m ℂ) {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    ‖(Z * P).trace‖ ≤ ‖Z‖ * RCLike.re P.trace := by
  simpa using norm_trace_mul_map_posSemidef_le
    (Φ := (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ))
    IsPositiveMap.id IsTracePreservingMap.id Z hP

private lemma norm_mul₃_le_one {k : Type*} [Fintype k] [DecidableEq k] {A B C : Matrix k k ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) : ‖A * B * C‖ ≤ 1 :=
  (norm_mul_le _ _).trans <| (mul_le_mul ((norm_mul_le _ _).trans <|
    (mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) hC (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

private lemma norm_mul₄_le_one {k : Type*} [Fintype k] [DecidableEq k] {A B C D : Matrix k k ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1) : ‖A * B * C * D‖ ≤ 1 :=
  (norm_mul_le _ _).trans <| (mul_le_mul (norm_mul₃_le_one hA hB hC) hD (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
end

private lemma IsHermitian.coe_re_trace {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : ((RCLike.re M.trace : ℝ) : ℂ) = M.trace := by
  classical
  rw [hM.trace_eq_sum_eigenvalues, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma PosDef.re_trace_cpow_ofReal_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (r : ℝ) : 0 ≤ RCLike.re (hM.cpow (r : ℂ)).trace := by
  have hP := hM.posDef_cpow_ofReal r
  rw [hP.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using (hP.eigenvalues_pos i).le

/-- **Müller–Hermes–Reeb sandwiched Rényi monotonicity** (for `p > 1`): if
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is positive and trace-preserving and `A, B, Φ A, Φ B` are
positive definite, then with `θ = 1 - p⁻¹`,
`Re Tr (((Φ B)^{-θ/2} (Φ A) (Φ B)^{-θ/2})^p) ≤ Re Tr ((B^{-θ/2} A B^{-θ/2})^p)`. -/
theorem PosDef.re_trace_sandwichedRenyi_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hΦA : (Φ A).PosDef) (hΦB : (Φ B).PosDef) {p : ℝ} (hp : 1 < p) :
    let θ : ℝ := 1 - p⁻¹
    RCLike.re (((hΦA.conj_cpow_ofReal hΦB (-θ / 2)).cpow p).trace) ≤
      RCLike.re (((hA.conj_cpow_ofReal hB (-θ / 2)).cpow p).trace) := by
  open scoped Matrix.Norms.L2Operator in
  intro θ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hθ_pos : 0 < θ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hθ_lt : θ < 1 := sub_lt_self 1 (inv_pos.mpr hp0)
  have hp_one_sub_θ : p * (1 - θ) = 1 := by
    simp only [θ, sub_sub_cancel]; exact mul_inv_cancel₀ hp0.ne'
  let D : Matrix m m ℂ := hB.cpow ((-θ / 2 : ℝ) : ℂ) * A * hB.cpow ((-θ / 2 : ℝ) : ℂ)
  have hD : D.PosDef := hA.conj_cpow_ofReal hB (-θ / 2)
  let E : Matrix n n ℂ := hΦB.cpow ((-θ / 2 : ℝ) : ℂ) * Φ A * hΦB.cpow ((-θ / 2 : ℝ) : ℂ)
  have hE : E.PosDef := hΦA.conj_cpow_ofReal hΦB (-θ / 2)
  let h : ℂ → ℂ := fun z ↦
    (hE.cpow (p * z) * hΦB.cpow (-z / 2) *
      Φ (hB.cpow (z / 2) * hD.cpow (p * (1 - z)) * hB.cpow (z / 2)) *
      hΦB.cpow (-z / 2)).trace
  let M₀ : ℝ := RCLike.re (hD.cpow (p : ℂ)).trace
  let M₁ : ℝ := RCLike.re (hE.cpow (p : ℂ)).trace
  have hM₀_nn : 0 ≤ M₀ := hD.re_trace_cpow_ofReal_nonneg p
  have hM₁_nn : 0 ≤ M₁ := hE.re_trace_cpow_ofReal_nonneg p
  have h_diff : Differentiable ℂ h := by
    refine (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.differentiable.comp ?_
    refine (((hE.differentiable_cpow.comp (differentiable_id.const_mul (p : ℂ))).mul
      (hΦB.differentiable_cpow.comp (differentiable_id.neg.div_const 2))).mul
      (Φ.toContinuousLinearMap.differentiable.comp
        (((hB.differentiable_cpow.comp (differentiable_id.div_const 2)).mul
          (hD.differentiable_cpow.comp ((differentiable_const 1 |>.sub differentiable_id).const_mul
            (p : ℂ)))).mul
          (hB.differentiable_cpow.comp (differentiable_id.div_const 2))))).mul
      (hΦB.differentiable_cpow.comp (differentiable_id.neg.div_const 2))
  have h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let CΦ : ℝ := ‖Φ.toContinuousLinearMap‖
    let CE : ℝ := max ‖hE.cpow (0 : ℂ)‖ ‖hE.cpow (p : ℂ)‖
    let CΦB : ℝ := max ‖hΦB.cpow ((-2⁻¹ : ℝ) : ℂ)‖ ‖hΦB.cpow (0 : ℂ)‖
    let CB : ℝ := max ‖hB.cpow (0 : ℂ)‖ ‖hB.cpow ((2⁻¹ : ℝ) : ℂ)‖
    let CD : ℝ := max ‖hD.cpow (0 : ℂ)‖ ‖hD.cpow (p : ℂ)‖
    refine ⟨(Fintype.card n : ℝ) * (CE * CΦB * (CΦ * (CB * CD * CB)) * CΦB), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hE_b : ‖hE.cpow (p * z)‖ ≤ CE := hE.norm_cpow_le_on_strip
      ⟨by simpa using mul_nonneg hp0.le hz.1, by simpa using mul_le_of_le_one_right hp0.le hz.2⟩
    have hΦB_b : ‖hΦB.cpow (-z / 2)‖ ≤ CΦB :=
      hΦB.norm_cpow_le_on_strip ⟨by simp; linarith [hz.2], by simp; linarith [hz.1]⟩
    have hB_b : ‖hB.cpow (z / 2)‖ ≤ CB :=
      hB.norm_cpow_le_on_strip ⟨by simp; linarith [hz.1], by simp; linarith [hz.2]⟩
    have hD_b : ‖hD.cpow (p * (1 - z))‖ ≤ CD := hD.norm_cpow_le_on_strip
      ⟨by simpa using mul_nonneg hp0.le (sub_nonneg.mpr hz.2),
       by simpa using mul_le_of_le_one_right hp0.le (by linarith [hz.1])⟩
    dsimp only [Function.comp_def, h]
    have hm4 (X₁ X₂ X₃ X₄ : Matrix n n ℂ) : ‖X₁ * X₂ * X₃ * X₄‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
    have hm3 (X₁ X₂ X₃ : Matrix m m ℂ) : ‖X₁ * X₂ * X₃‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    let Xb := hB.cpow (z / 2) * hD.cpow (p * (1 - z)) * hB.cpow (z / 2)
    obtain ⟨hCE, hCΦB, hCB, hCD, hCΦ⟩ : 0 ≤ CE ∧ 0 ≤ CΦB ∧ 0 ≤ CB ∧ 0 ≤ CD ∧ 0 ≤ CΦ :=
      ⟨le_max_of_le_left (norm_nonneg _), le_max_of_le_left (norm_nonneg _),
        le_max_of_le_left (norm_nonneg _), le_max_of_le_left (norm_nonneg _), norm_nonneg _⟩
    have hXb : ‖Xb‖ ≤ CB * CD * CB :=
      (hm3 _ _ _).trans (mul_le_mul (mul_le_mul hB_b hD_b (norm_nonneg _) hCB) hB_b
        (norm_nonneg _) (mul_nonneg hCB hCD))
    have hΦXb : ‖Φ Xb‖ ≤ CΦ * (CB * CD * CB) :=
      (Φ.toContinuousLinearMap.le_opNorm Xb).trans (mul_le_mul_of_nonneg_left hXb hCΦ)
    refine (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hm4 _ _ _ _).trans (mul_le_mul (mul_le_mul (mul_le_mul hE_b hΦB_b (norm_nonneg _) hCE)
        hΦXb (norm_nonneg _) (mul_nonneg hCE hCΦB)) hΦB_b (norm_nonneg _) (mul_nonneg
          (mul_nonneg hCE hCΦB) (mul_nonneg hCΦ (mul_nonneg (mul_nonneg hCB hCD) hCB)))))
      (Nat.cast_nonneg _))
  have ha : ∀ z ∈ re ⁻¹' {0}, ‖h z‖ ≤ M₀ := by
    intro z hz; set t : ℝ := z.im
    have hz_eq : z = Complex.I * (t : ℂ) :=
      Complex.ext (by simp [show z.re = 0 from hz]) (by simp [t])
    set U₁ := hB.cpow (Complex.I * ((t / 2 : ℝ) : ℂ))
    set U₂ := hD.cpow (Complex.I * ((-p * t : ℝ) : ℂ))
    set V₁ := hE.cpow (Complex.I * ((p * t : ℝ) : ℂ))
    set V₂ := hΦB.cpow (Complex.I * ((-t / 2 : ℝ) : ℂ))
    have hU₁ : ‖U₁‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨U₁, hB.mem_unitaryGroup_cpow_pure_imag _⟩
    have hU₂ : ‖U₂‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨U₂, hD.mem_unitaryGroup_cpow_pure_imag _⟩
    have hV₁ : ‖V₁‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨V₁, hE.mem_unitaryGroup_cpow_pure_imag _⟩
    have hV₂ : ‖V₂‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨V₂, hΦB.mem_unitaryGroup_cpow_pure_imag _⟩
    have h1 : hE.cpow ((p : ℂ) * z) = V₁ := by congr 1; rw [hz_eq]; push_cast; ring
    have h2 : hΦB.cpow (-z / 2) = V₂ := by congr 1; rw [hz_eq]; push_cast; ring
    have h3 : hB.cpow (z / 2) = U₁ := by congr 1; rw [hz_eq]; push_cast; ring
    have h4 : hD.cpow ((p : ℂ) * (1 - z)) = hD.cpow (p : ℂ) * U₂ := by
      rw [show (p : ℂ) * (1 - z) = (p : ℂ) + Complex.I * ((-p * t : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hD.cpow_add]
    have hhz : h z = ((U₂ * U₁ * adjointMap Φ (V₂ * (V₁ * V₂)) * U₁) *
        hD.cpow (p : ℂ)).trace := by
      dsimp only [h]
      rw [h1, h2, h3, h4, trace_mul_comm (V₁ * V₂ * Φ _) V₂,
        ← Matrix.mul_assoc V₂ (V₁ * V₂), ← trace_mul_adjointMap_eq Φ,
        show U₁ * (hD.cpow (p : ℂ) * U₂) * U₁ = (U₁ * hD.cpow (p : ℂ)) * (U₂ * U₁) by
          simp only [Matrix.mul_assoc],
        ← Matrix.mul_assoc (adjointMap Φ _), trace_mul_cycle _ (U₁ * hD.cpow (p : ℂ)) (U₂ * U₁)]
      simp only [Matrix.mul_assoc]
    have hΦ_adj : ‖adjointMap Φ (V₂ * (V₁ * V₂))‖ ≤ 1 :=
      (l2_opNorm_map_le_of_isPositiveMap_isUnitalMap hΦp.adjointMap
        (isUnitalMap_adjointMap_iff.mpr hΦt) _).trans
        (by rw [← Matrix.mul_assoc]; exact norm_mul₃_le_one hV₂ hV₁ hV₂)
    rw [hhz]
    exact (norm_trace_mul_posSemidef_le _ (hD.posDef_cpow_ofReal p).posSemidef).trans
      (mul_le_of_le_one_left hM₀_nn (norm_mul₄_le_one hU₂ hU₁ hΦ_adj hU₁))
  have hb : ∀ z ∈ re ⁻¹' {1}, ‖h z‖ ≤ M₁ := by
    intro z hz; set t : ℝ := z.im
    have hz_eq : z = 1 + Complex.I * (t : ℂ) :=
      Complex.ext (by simp [show z.re = 1 from hz]) (by simp [t])
    set B_half := hB.cpow ((2⁻¹ : ℝ) : ℂ)
    set ΦB_neg := hΦB.cpow ((-2⁻¹ : ℝ) : ℂ)
    have hB_star : B_halfᴴ = B_half := by
      simp only [B_half, hB.conjTranspose_cpow, Complex.star_def, Complex.conj_ofReal]
    have hΦB_star : ΦB_negᴴ = ΦB_neg := by
      simp only [ΦB_neg, hΦB.conjTranspose_cpow, Complex.star_def, Complex.conj_ofReal]
    let Ψ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
      (unitaryChannel ΦB_neg).comp (Φ.comp (unitaryChannel B_half))
    have hΨp : IsPositiveMap Ψ :=
      (isPositiveMap_unitaryChannel ΦB_neg).comp (hΦp.comp (isPositiveMap_unitaryChannel B_half))
    have hΨu : IsUnitalMap Ψ := by
      rw [isUnitalMap_iff]
      simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, hB_star, hΦB_star, Matrix.mul_one]
      rw [← hB.cpow_add, show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num,
        hB.cpow_one, ← hΦB.cpow_one, ← hΦB.cpow_add, ← hΦB.cpow_add,
        show ((-2⁻¹ : ℝ) : ℂ) + 1 + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, hΦB.cpow_zero]
    set U₁ := hB.cpow (Complex.I * ((t / 2 : ℝ) : ℂ))
    set U₂ := hD.cpow (Complex.I * ((-p * t : ℝ) : ℂ))
    set V₁ := hE.cpow (Complex.I * ((p * t : ℝ) : ℂ))
    set V₂ := hΦB.cpow (Complex.I * ((-t / 2 : ℝ) : ℂ))
    have hU₁ : ‖U₁‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨U₁, hB.mem_unitaryGroup_cpow_pure_imag _⟩
    have hU₂ : ‖U₂‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨U₂, hD.mem_unitaryGroup_cpow_pure_imag _⟩
    have hV₁ : ‖V₁‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨V₁, hE.mem_unitaryGroup_cpow_pure_imag _⟩
    have hV₂ : ‖V₂‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨V₂, hΦB.mem_unitaryGroup_cpow_pure_imag _⟩
    have h1 : hE.cpow ((p : ℂ) * z) = hE.cpow (p : ℂ) * V₁ := by
      rw [show (p : ℂ) * z = (p : ℂ) + Complex.I * ((p * t : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hE.cpow_add]
    have h2L : hΦB.cpow (-z / 2) = V₂ * ΦB_neg := by
      rw [show -z / 2 = Complex.I * ((-t / 2 : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hΦB.cpow_add]
    have h2R : hΦB.cpow (-z / 2) = ΦB_neg * V₂ := by
      rw [show -z / 2 = ((-2⁻¹ : ℝ) : ℂ) + Complex.I * ((-t / 2 : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hΦB.cpow_add]
    have h3L : hB.cpow (z / 2) = B_half * U₁ := by
      rw [show z / 2 = ((2⁻¹ : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hB.cpow_add]
    have h3R : hB.cpow (z / 2) = U₁ * B_half := by
      rw [show z / 2 = Complex.I * ((t / 2 : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) by
        rw [hz_eq]; push_cast; ring, hB.cpow_add]
    have h4 : hD.cpow ((p : ℂ) * (1 - z)) = U₂ := by congr 1; rw [hz_eq]; push_cast; ring
    have harg : hB.cpow (z / 2) * U₂ * hB.cpow (z / 2) = (B_half * U₁) * U₂ * (U₁ * B_half) :=
      congrArg₂ (fun X Y ↦ X * U₂ * Y) h3L h3R
    have hΨ_eq : Ψ (U₁ * U₂ * U₁) =
        ΦB_neg * Φ ((B_half * U₁) * U₂ * (U₁ * B_half)) * ΦB_neg := by
      simp only [Ψ, LinearMap.comp_apply, unitaryChannel_apply, hB_star, hΦB_star]
      congr 2; simp only [Matrix.mul_assoc]
    have hhz : h z = ((V₁ * V₂ * Ψ (U₁ * U₂ * U₁) * V₂) * hE.cpow (p : ℂ)).trace := by
      dsimp only [h]
      rw [h1, h4, harg]; nth_rw 1 [h2L]; rw [h2R]
      have hmid :
          (hE.cpow (p : ℂ) * V₁) * (V₂ * ΦB_neg) * Φ ((B_half * U₁) * U₂ * (U₁ * B_half)) *
              (ΦB_neg * V₂) =
            hE.cpow (p : ℂ) * (V₁ * V₂ * Ψ (U₁ * U₂ * U₁) * V₂) := by
        rw [hΨ_eq]; simp only [Matrix.mul_assoc]
      rw [hmid, trace_mul_comm]
    have hΨ_norm : ‖Ψ (U₁ * U₂ * U₁)‖ ≤ 1 :=
      (l2_opNorm_map_le_of_isPositiveMap_isUnitalMap hΨp hΨu (U₁ * U₂ * U₁)).trans
        (norm_mul₃_le_one hU₁ hU₂ hU₁)
    rw [hhz]
    exact (norm_trace_mul_posSemidef_le _ (hE.posDef_cpow_ofReal p).posSemidef).trans
      (mul_le_of_le_one_left hM₁_nn (norm_mul₄_le_one hV₁ hV₂ hΨ_norm hV₂))
  have hθ_val : h (θ : ℂ) = (hE.cpow (p : ℂ)).trace := by
    have hp1θ : (p : ℂ) * (1 - (θ : ℂ)) = 1 := by exact_mod_cast hp_one_sub_θ
    have hB_mid : hB.cpow ((θ : ℂ) / 2) * D * hB.cpow ((θ : ℂ) / 2) = A := by
      simp only [D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hB.cpow _), ← hB.cpow_add,
        show (θ : ℂ) / 2 + ((-θ / 2 : ℝ) : ℂ) = 0 by push_cast; ring, hB.cpow_zero,
        Matrix.one_mul, ← hB.cpow_add,
        show ((-θ / 2 : ℝ) : ℂ) + (θ : ℂ) / 2 = 0 by push_cast; ring, hB.cpow_zero,
        Matrix.mul_one]
    have hΦB_mid : hΦB.cpow (-(θ : ℂ) / 2) * Φ A * hΦB.cpow (-(θ : ℂ) / 2) = E := by
      rw [show -(θ : ℂ) / 2 = ((-θ / 2 : ℝ) : ℂ) by push_cast; ring]
    have hpθ_add : (p : ℂ) * (θ : ℂ) + 1 = (p : ℂ) := by
      exact_mod_cast (by nlinarith [hp_one_sub_θ] : p * θ + 1 = p)
    have htrace_arg : hE.cpow ((p : ℂ) * (θ : ℂ)) * hΦB.cpow (-(θ : ℂ) / 2) * Φ A *
        hΦB.cpow (-(θ : ℂ) / 2) = hE.cpow (p : ℂ) := by
      have harg_E : hE.cpow ((p : ℂ) * (θ : ℂ)) * hΦB.cpow (-(θ : ℂ) / 2) * Φ A *
          hΦB.cpow (-(θ : ℂ) / 2) = hE.cpow ((p : ℂ) * (θ : ℂ)) * E := by
        conv_rhs => arg 2; rw [← hΦB_mid]
        simp only [Matrix.mul_assoc]
      rw [harg_E]; conv_lhs => arg 2; rw [← hE.cpow_one]
      rw [← hE.cpow_add, hpθ_add]
    simp only [h, hp1θ, hD.cpow_one, hB_mid, htrace_arg]
  have hθ_norm : ‖h (θ : ℂ)‖ = M₁ := by
    rw [hθ_val, ← (hE.posDef_cpow_ofReal p).isHermitian.coe_re_trace]
    change ‖((M₁ : ℝ) : ℂ)‖ = M₁
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM₁_nn]
  have hz_strip : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    ⟨by simp [hθ_pos.le], by simp [hθ_lt.le]⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    zero_lt_one hz_strip h_diff.diffContOnCl h_bdd ha hb
  simp only [Complex.ofReal_re, sub_zero, div_one, hθ_norm, θ, sub_sub_cancel] at h3
  change M₁ ≤ M₀
  rcases eq_or_lt_of_le hM₁_nn with hM₁_zero | hM₁_pos
  · exact hM₁_zero ▸ hM₀_nn
  · have hM₁_split : M₁ = M₁ ^ p⁻¹ * M₁ ^ (1 - p⁻¹) := by
      rw [← Real.rpow_add hM₁_pos, add_sub_cancel, Real.rpow_one]
    have hpow : M₁ ^ p⁻¹ ≤ M₀ ^ p⁻¹ :=
      le_of_mul_le_mul_right (hM₁_split.symm.trans_le h3) (Real.rpow_pos_of_pos hM₁_pos (1 - p⁻¹))
    calc M₁ = (M₁ ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul hM₁_pos.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
      _ ≤ (M₀ ^ p⁻¹) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hM₁_pos.le _) hpow hp0.le
      _ = M₀ := by rw [← Real.rpow_mul hM₀_nn, inv_mul_cancel₀ hp0.ne', Real.rpow_one]

end SandwichedRenyi

/-! ### Section 2: Umegaki Relative Entropy Data Processing Inequality -/

section RelativeEntropyDPI

private lemma exp_smul_cfc_log_eq_cpow {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) (q : ℝ) :
    NormedSpace.exp (q • cfc Real.log M) = hM.cpow (q : ℂ) := by
  have hsmul : q • cfc Real.log M = cfc (fun x : ℝ ↦ q * Real.log x) M :=
    (cfc_const_mul q Real.log M (M.finite_real_spectrum.continuousOn Real.log)).symm
  have hHerm : (cfc (fun x : ℝ ↦ q * Real.log x) M).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ M)
  rw [hsmul, ← hHerm.cfc_exp, ← cfc_comp' Real.exp (fun x : ℝ ↦ q * Real.log x) M
    Real.continuous_exp.continuousOn (M.finite_real_spectrum.continuousOn _),
    hM.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, PosDef.cpow_def]
  congr 3; ext i; dsimp only [Function.comp_def]
  rw [← Complex.ofReal_cpow (hM.eigenvalues_pos i).le q,
    Real.rpow_def_of_pos (hM.eigenvalues_pos i) q, mul_comm q]; rfl

private lemma trace_mul_daleckiiKreinCLM_log {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) (H : selfAdjoint (Matrix m m ℂ)) :
    (A * daleckiiKreinCLM Real.log ⟨A, isHermitian_iff_isSelfAdjoint.mpr hA.isHermitian⟩ H).trace =
      (H : Matrix m m ℂ).trace := by
  let U : Matrix m m ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hA_spec : A = U * diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  rw [daleckiiKreinCLM_apply Real.log ⟨A, isHermitian_iff_isSelfAdjoint.mpr hA.isHermitian⟩ H]
  calc (A * (U * ((dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
          (Uᴴ * (H : Matrix m m ℂ) * U)) * Uᴴ)).trace
      = (U * (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          ((dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
            (Uᴴ * (H : Matrix m m ℂ) * U))) * Uᴴ).trace := by
          nth_rw 1 [hA_spec]; simp only [Matrix.mul_assoc]; congr 2
          rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    _ = (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          ((dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
            (Uᴴ * (H : Matrix m m ℂ) * U))).trace := by rw [trace_mul_cycle, hUU, Matrix.one_mul]
    _ = (Uᴴ * (H : Matrix m m ℂ) * U).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.hadamard_apply,
            Matrix.map_apply, dividedDiffMatrix_apply_diag, Function.comp_apply,
            RCLike.algebraMap_eq_ofReal, Real.deriv_log]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_assoc]; simp [(hA.eigenvalues_pos i).ne']
    _ = (H : Matrix m m ℂ).trace := by rw [trace_mul_cycle, hUU', Matrix.one_mul]

private lemma hasDerivAt_conj_cpow_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) {B : Matrix m m ℂ} (hB : B.PosDef) :
    HasDerivAt (fun s : ℝ ↦ hB.cpow ((-s / 2 : ℝ) : ℂ) * A * hB.cpow ((-s / 2 : ℝ) : ℂ))
      (-(2⁻¹ : ℝ) • (cfc Real.log B * A + A * cfc Real.log B)) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let U : Matrix m m ℂ := hB.isHermitian.eigenvectorUnitary
  let P : m → Matrix m m ℂ := fun i ↦ U * Matrix.single i i 1 * star U
  have hsum_fn (f : m → ℝ) :
      U * diagonal (fun i ↦ (f i : ℂ)) * star U = ∑ i : m, f i • P i := by
    have hdiag : diagonal (fun i ↦ (f i : ℂ)) =
        ∑ i : m, (f i : ℂ) • Matrix.single i i (1 : ℂ) := by
      ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, fun i : m ↦ show ¬(i = a ∧ i = b) from fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)]
    rw [hdiag, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul]
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hP_sum : ∑ i : m, P i = 1 := by
    have h1 := hsum_fn fun _ ↦ (1 : ℝ)
    simp only [Complex.ofReal_one, one_smul, diagonal_one, Matrix.mul_one, hUU'] at h1
    exact h1.symm
  have hlogB_eq : cfc Real.log B = ∑ i : m, Real.log (hB.isHermitian.eigenvalues i) • P i := by
    rw [hB.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; exact hsum_fn _
  have hcpow_eq (s : ℝ) : hB.cpow ((-s / 2 : ℝ) : ℂ) =
      ∑ i : m, Real.exp ((-s / 2) * Real.log (hB.isHermitian.eigenvalues i)) • P i := by
    rw [PosDef.cpow_def]
    have h1 : (fun i : m ↦ ((hB.isHermitian.eigenvalues i : ℂ) ^ ((-s / 2 : ℝ) : ℂ))) =
        fun i : m ↦ ((Real.exp ((-s / 2) * Real.log (hB.isHermitian.eigenvalues i)) : ℝ) : ℂ) := by
      ext i; rw [← Complex.ofReal_cpow (hB.eigenvalues_pos i).le (-s / 2),
        Real.rpow_def_of_pos (hB.eigenvalues_pos i) (-s / 2), mul_comm (-s / 2)]
    change U * diagonal _ * star U = _; rw [h1]; exact hsum_fn _
  let μ := hB.isHermitian.eigenvalues
  let c : ℝ → m × m → ℝ := fun s p ↦ Real.exp ((-s / 2) * (Real.log (μ p.1) + Real.log (μ p.2)))
  let c' : m × m → ℝ := fun p ↦ -(2⁻¹ : ℝ) * (Real.log (μ p.1) + Real.log (μ p.2))
  have hc_deriv (p : m × m) : HasDerivAt (fun s : ℝ ↦ c s p) (c' p) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).neg.div_const 2).mul_const
      (Real.log (μ p.1) + Real.log (μ p.2))).exp using 1
    · funext s; rfl
    · dsimp [c']; norm_num
  have hderiv_sum := HasDerivAt.sum fun (p : m × m) (_ : p ∈ Finset.univ) ↦
    (hc_deriv p).smul_const (P p.1 * A * P p.2)
  have h_eq (s : ℝ) : hB.cpow ((-s / 2 : ℝ) : ℂ) * A * hB.cpow ((-s / 2 : ℝ) : ℂ) =
      ∑ p : m × m, c s p • (P p.1 * A * P p.2) := by
    rw [hcpow_eq s, Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [c, μ]; rw [mul_add, Real.exp_add]
  have h_deriv_eq : ∑ p : m × m, c' p • (P p.1 * A * P p.2) =
      -(2⁻¹ : ℝ) • (cfc Real.log B * A + A * cfc Real.log B) := by
    rw [Fintype.sum_prod_type]; dsimp only [c']
    have h1 : (∑ i : m, ∑ j : m, (-(2⁻¹ : ℝ) * (Real.log (μ i) + Real.log (μ j))) •
          (P i * A * P j)) = -(2⁻¹ : ℝ) • (∑ i : m, ∑ j : m, Real.log (μ i) • (P i * A * P j) +
          ∑ i : m, ∑ j : m, Real.log (μ j) • (P i * A * P j)) := by
      simp_rw [mul_add, add_smul, ← smul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← smul_add]
    rw [h1, hlogB_eq]; congr 2
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [← Matrix.mul_one (Real.log (μ i) • P i * A), ← hP_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    · rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_rhs => rw [← Matrix.one_mul (A * (Real.log (μ j) • P j)), ← hP_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_assoc]
  exact (hderiv_sum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (h_eq s).trans
    (Finset.sum_apply s Finset.univ (fun p s ↦ c s p • (P p.1 * A * P p.2))).symm)).congr_deriv
    h_deriv_eq

private def spectralFunSA {k : Type*} [Fintype k] [DecidableEq k] (f : ℝ → ℝ)
    (X : selfAdjoint (Matrix k k ℂ)) : selfAdjoint (Matrix k k ℂ) :=
  ⟨spectralFun f X, isHermitian_iff_isSelfAdjoint.mp (isHermitian_spectralFun f X)⟩

private lemma hasDerivAt_sandwichedRenyi_re_trace {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    HasDerivAt
      (fun s : ℝ ↦ reTraceExpFun ((1 - s)⁻¹ • spectralFunSA Real.log
        ⟨hB.cpow ((-s / 2 : ℝ) : ℂ) * A * hB.cpow ((-s / 2 : ℝ) : ℂ),
          isHermitian_iff_isSelfAdjoint.mp (hA.conj_cpow_ofReal hB (-s / 2)).isHermitian⟩))
      (RCLike.re (A * cfc Real.log A).trace - RCLike.re (A * cfc Real.log B).trace) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let F : ℝ → Matrix m m ℂ := fun s ↦
    hB.cpow ((-s / 2 : ℝ) : ℂ) * A * hB.cpow ((-s / 2 : ℝ) : ℂ)
  let F_sa : ℝ → selfAdjoint (Matrix m m ℂ) := fun s ↦
    ⟨F s, isHermitian_iff_isSelfAdjoint.mp (hA.conj_cpow_ofReal hB (-s / 2)).isHermitian⟩
  let F' : Matrix m m ℂ := -(2⁻¹ : ℝ) • (cfc Real.log B * A + A * cfc Real.log B)
  have hF'_sa : IsSelfAdjoint F' := by
    have hlogB : (cfc Real.log B).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ B)
    have hsum_herm : (cfc Real.log B * A + A * cfc Real.log B).IsHermitian := by
      rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hlogB.eq,
        hA.isHermitian.eq, add_comm]
    exact (hsum_herm.smul (IsSelfAdjoint.all (-(2⁻¹ : ℝ)))).isSelfAdjoint
  have hF_sa_deriv : HasDerivAt F_sa ⟨F', hF'_sa⟩ 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_conj_cpow_ofReal A hB)
  have hF_sa_0 : F_sa 0 = ⟨A, isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩ := by
    ext; simp [F_sa, F]
  let A_sa : selfAdjoint (Matrix m m ℂ) := ⟨A, isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩
  have hdk_sa : IsSelfAdjoint (daleckiiKreinCLM Real.log A_sa ⟨F', hF'_sa⟩) := by
    rw [← isHermitian_iff_isSelfAdjoint, daleckiiKreinCLM_apply]
    let hA' : A.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A_sa.property
    let U : Matrix m m ℂ := (hA'.eigenvectorUnitary : Matrix m m ℂ)
    let Γ := dividedDiffMatrix Real.log A hA'
    have hF'_herm : F'.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr hF'_sa
    have hM : (Uᴴ * F' * U).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hF'_herm.eq, Matrix.mul_assoc]
    have hhad : (Γ.map (algebraMap ℝ ℂ) ⊙ (Uᴴ * F' * U)).IsHermitian := by
      ext i j
      have hMij : starRingEnd ℂ ((Uᴴ * F' * U) j i) = (Uᴴ * F' * U) i j := by
        simpa [conjTranspose_apply, RCLike.star_def] using
          congrArg (fun X : Matrix m m ℂ ↦ X i j) hM.eq
      have hΓij : Γ j i = Γ i j := by
        simpa [Γ] using congrArg (fun X : Matrix m m ℝ ↦ X i j)
          (dividedDiffMatrix_transpose Real.log A hA')
      rw [conjTranspose_apply, hadamard_apply, hadamard_apply, map_apply, map_apply,
        RCLike.algebraMap_eq_ofReal, star_mul', RCLike.star_def, RCLike.conj_ofReal, hΓij, hMij,
        mul_comm]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hhad.eq,
      ← Matrix.mul_assoc U]
  have hlog_deriv : HasDerivAt (fun s : ℝ ↦ spectralFunSA Real.log (F_sa s))
      ⟨daleckiiKreinCLM Real.log A_sa ⟨F', hF'_sa⟩, hdk_sa⟩ 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have hlog_cd : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
      (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx).of_le le_top
    have hd := ((hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_cd
      (fun μ hμ ↦ (isStrictlyPositive_iff_posDef.2 hA).spectrum_pos (by
        simpa [hF_sa_0] using hμ))).comp 0 hF_sa_deriv.hasFDerivAt).hasDerivAt
    rw [hF_sa_0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hd
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) 1 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).inv (by simp) using 1
    · funext s; simp
    · norm_num
  let X₀ : selfAdjoint (Matrix m m ℂ) := (1 - (0 : ℝ))⁻¹ • spectralFunSA Real.log (F_sa 0)
  refine (((hasFDerivAt_reTraceExpFun X₀).comp 0
    (hinv.smul hlog_deriv).hasFDerivAt).hasDerivAt).congr_deriv ?_
  have hexp_X₀ : NormedSpace.exp (X₀ : Matrix m m ℂ) = A := by
    rw [show (X₀ : Matrix m m ℂ) = cfc Real.log A by simp [X₀, spectralFunSA, hF_sa_0]]
    simpa using (exp_smul_cfc_log_eq_cpow hA 1).trans hA.cpow_one
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [reTraceExpGradCLM_apply, hexp_X₀]
  dsimp only [A_sa]
  simp only [AddSubgroup.coe_add, sub_zero, inv_one, one_smul, spectralFunSA, hF_sa_0,
    spectralFun_def, Matrix.mul_add, trace_add, map_add,
    trace_mul_daleckiiKreinCLM_log hA ⟨F', hF'_sa⟩]
  have hF'_tr : RCLike.re F'.trace = -RCLike.re (A * cfc Real.log B).trace := by
    simp only [F', trace_smul, trace_add, trace_mul_comm (cfc Real.log B) A, RCLike.smul_re,
      map_add]
    ring
  rw [hF'_tr, sub_eq_add_neg, add_comm]

private def sandwichedRenyiReTrace {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (s : ℝ) : ℝ :=
  reTraceExpFun ((1 - s)⁻¹ • spectralFunSA Real.log
    ⟨hQ.cpow ((-s / 2 : ℝ) : ℂ) * P * hQ.cpow ((-s / 2 : ℝ) : ℂ),
      isHermitian_iff_isSelfAdjoint.mp (hP.conj_cpow_ofReal hQ (-s / 2)).isHermitian⟩)

private lemma sandwichedRenyiReTrace_zero {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    sandwichedRenyiReTrace hP hQ 0 = RCLike.re P.trace := by
  simp only [sandwichedRenyiReTrace, reTraceExpFun_apply, sub_zero, inv_one, one_smul, neg_zero,
    zero_div, Complex.ofReal_zero, hQ.cpow_zero, Matrix.one_mul, Matrix.mul_one,
    spectralFunSA, spectralFun_def]
  rw [show NormedSpace.exp (cfc Real.log P) = P by
    simpa using (exp_smul_cfc_log_eq_cpow hP 1).trans hP.cpow_one]

private lemma sandwichedRenyiReTrace_eq_cpow {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (s : ℝ) :
    sandwichedRenyiReTrace hP hQ s =
      RCLike.re (((hP.conj_cpow_ofReal hQ (-s / 2)).cpow (((1 - s)⁻¹ : ℝ) : ℂ)).trace) := by
  simp only [sandwichedRenyiReTrace, reTraceExpFun_apply, spectralFunSA, spectralFun_def]
  change RCLike.re (NormedSpace.exp ((1 - s)⁻¹ •
    cfc Real.log (hQ.cpow ((-s / 2 : ℝ) : ℂ) * P * hQ.cpow ((-s / 2 : ℝ) : ℂ)))).trace = _
  rw [exp_smul_cfc_log_eq_cpow (hP.conj_cpow_ofReal hQ (-s / 2)) (1 - s)⁻¹]

/-- **Umegaki relative entropy monotonicity for positive definite matrices**: if
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` is positive and trace-preserving and `A, B, Φ A, Φ B` are
positive definite, then `relativeEntropy (Φ A) (Φ B) ≤ relativeEntropy A B`. -/
theorem PosDef.relativeEntropy_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hΦA : (Φ A).PosDef) (hΦB : (Φ B).PosDef) :
    relativeEntropy (Φ A) (Φ B) ≤ relativeEntropy A B := by
  rw [relativeEntropy_of_posDef hB, relativeEntropy_of_posDef hΦB, EReal.coe_le_coe_iff]
  let f₀ : ℝ → ℝ := sandwichedRenyiReTrace hA hB
  let f₁ : ℝ → ℝ := sandwichedRenyiReTrace hΦA hΦB
  let d₀ : ℝ := RCLike.re (A * cfc Real.log A).trace - RCLike.re (A * cfc Real.log B).trace
  let d₁ : ℝ :=
    RCLike.re (Φ A * cfc Real.log (Φ A)).trace - RCLike.re (Φ A * cfc Real.log (Φ B)).trace
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • ((f₀ s - f₁ s) - (f₀ 0 - f₁ 0)))
      (𝓝[>] 0) (𝓝 (d₀ - d₁)) := by
    simpa only [f₀, f₁, sandwichedRenyiReTrace, Pi.sub_apply, d₀, d₁, zero_add] using
      ((hasDerivAt_sandwichedRenyi_re_trace hA hB).sub
        (hasDerivAt_sandwichedRenyi_re_trace hΦA hΦB)).tendsto_slope_zero_right
  have h0 : f₀ 0 - f₁ 0 = 0 := by
    simp only [f₀, f₁, sandwichedRenyiReTrace_zero]; rw [hΦt A, sub_self]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ s⁻¹ • ((f₀ s - f₁ s) - (f₀ 0 - f₁ 0)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hp : 1 < (1 - s)⁻¹ := one_lt_inv_iff₀.mpr ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
    have hrenyi := PosDef.re_trace_sandwichedRenyi_map_le hΦp hΦt hA hB hΦA hΦB hp
    dsimp only at hrenyi
    rw [show 1 - ((1 - s)⁻¹)⁻¹ = s by rw [inv_inv, sub_sub_cancel],
      ← sandwichedRenyiReTrace_eq_cpow hΦA hΦB s,
      ← sandwichedRenyiReTrace_eq_cpow hA hB s] at hrenyi
    rw [h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr hrenyi)
  have hnonneg : 0 ≤ d₀ - d₁ := ge_of_tendsto hslope hev
  simp only [d₀, d₁, mul_sub, trace_sub, map_sub] at hnonneg ⊢
  linarith

private lemma exists_pos_smul_sub_posSemidef_of_ker_le {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    ∃ C : ℝ, 0 < C ∧ (C • B - A).PosSemidef := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let v := hB.isHermitian.eigenvectorBasis
  let b := hB.isHermitian.eigenvalues
  let s_pos : Finset m := Finset.univ.filter (fun j ↦ 0 < b j)
  rcases s_pos.eq_empty_or_nonempty with hs_empty | hs_ne
  · have hb0 : ∀ j : m, b j = 0 := fun j ↦ le_antisymm (not_lt.mp fun hlt ↦
      Finset.notMem_empty j (hs_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
      (hB.eigenvalues_nonneg j)
    have hB0 : B = 0 := hB.isHermitian.eigenvalues_eq_zero_iff.mp (funext hb0)
    have hA0 : A = 0 := by
      ext i j
      have hv : (fun k : m ↦ if k = j then (1 : ℂ) else 0) ∈ LinearMap.ker B.mulVecLin := by
        simp [hB0]
      simpa [Matrix.mulVec, dotProduct] using congrFun (hker hv) i
    exact ⟨1, zero_lt_one, by simpa [hB0, hA0] using PosSemidef.zero⟩
  · let bmin : ℝ := s_pos.inf' hs_ne b
    have hbmin_pos : 0 < bmin :=
      (Finset.lt_inf'_iff hs_ne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
    let C : ℝ := max 1 (‖toEuclideanCLM (n := m) (𝕜 := ℂ) A‖ * bmin⁻¹)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    have hHerm : (C • B - A).IsHermitian :=
      (hB.isHermitian.smul (IsSelfAdjoint.all C)).sub hA.isHermitian
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    let u : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm x
    have hinner_eq (M : Matrix m m ℂ) (y : EuclideanSpace ℂ m) :
        ⟪y, M.toEuclideanLin y⟫_ℂ = star y.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [RCLike.nonneg_iff]
    refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
    change 0 ≤ RCLike.re (star u.ofLp ⬝ᵥ (C • B - A) *ᵥ u.ofLp)
    rw [← hinner_eq]
    let c : m → ℂ := fun j ↦ ⟪v j, u⟫_ℂ
    let u_pos : EuclideanSpace ℂ m := ∑ j ∈ s_pos, c j • v j
    let u_zero : EuclideanSpace ℂ m := ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < b j), c j • v j
    have hu_split : u = u_pos + u_zero := by
      conv_lhs => rw [← v.sum_repr' u]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < b j)
        (fun j ↦ c j • v j)).symm
    have hAu_zero : A.toEuclideanLin u_zero = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hbj0 : hB.isHermitian.eigenvalues j = 0 := le_antisymm
        (not_lt.mp (Finset.mem_filter.mp hj).2) (hB.eigenvalues_nonneg j)
      have hBv : B *ᵥ ⇑(v j) = 0 := by
        rw [hB.isHermitian.mulVec_eigenvectorBasis j, hbj0, zero_smul]
      have hAv : A.toEuclideanLin (v j) = 0 := by ext i; exact congrFun (hker hBv) i
      rw [map_smul, hAv, smul_zero]
    have huAu : ⟪u, A.toEuclideanLin u⟫_ℂ = ⟪u_pos, A.toEuclideanLin u_pos⟫_ℂ := by
      rw [show A.toEuclideanLin u = A.toEuclideanLin u_pos by
        rw [hu_split, map_add, hAu_zero, add_zero]]
      conv_lhs => rw [hu_split]
      rw [inner_add_left, ← (isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian) u_zero u_pos,
        hAu_zero, inner_zero_left, add_zero]
    have hu_pos_norm : ‖u_pos‖ ^ 2 = ∑ j ∈ s_pos, ‖c j‖ ^ 2 := by
      let c_pos : m → ℂ := fun j ↦ if j ∈ s_pos then c j else 0
      have hu_pos_eq : u_pos = ∑ j : m, c_pos j • v j := by
        simp only [u_pos, c_pos, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      have h1 := congrArg RCLike.re (v.orthonormal.inner_sum c_pos c_pos Finset.univ)
      rw [← hu_pos_eq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        map_sum] at h1
      refine h1.trans ((Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm, RCLike.re_eq_complex_re, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]).trans ?_)
      have hzero : ∑ j ∈ Finset.univ.filter (· ∉ s_pos), ‖c_pos j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [c_pos, (Finset.mem_filter.mp hj).2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s_pos) (fun j ↦ ‖c_pos j‖ ^ 2),
        Finset.filter_mem_eq_inter, Finset.univ_inter, hzero, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [c_pos, hj]
    have hBu : RCLike.re ⟪u, B.toEuclideanLin u⟫_ℂ = ∑ j : m, b j * ‖c j‖ ^ 2 := by
      conv_lhs => rw [← v.sum_repr' u]
      rw [hB.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [b]; rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hu_pos_le : ‖u_pos‖ ^ 2 ≤ bmin⁻¹ * RCLike.re ⟪u, B.toEuclideanLin u⟫_ℂ := by
      rw [hu_pos_norm, hBu, Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦
        mul_nonneg (inv_nonneg.mpr hbmin_pos.le) (mul_nonneg (hB.eigenvalues_nonneg j)
          (sq_nonneg _)))
      have hmul1 : 1 ≤ bmin⁻¹ * b j := by
        rw [inv_mul_eq_div, one_le_div hbmin_pos]; exact Finset.inf'_le b hj
      nlinarith [sq_nonneg ‖c j‖]
    have hB_nn : 0 ≤ RCLike.re ⟪u, B.toEuclideanLin u⟫_ℂ := by
      rw [hinner_eq]; exact hB.re_dotProduct_nonneg u.ofLp
    have hA_le : RCLike.re ⟪u, A.toEuclideanLin u⟫_ℂ ≤ C * RCLike.re ⟪u, B.toEuclideanLin u⟫_ℂ := by
      have h1 : RCLike.re ⟪u, A.toEuclideanLin u⟫_ℂ ≤
          ‖toEuclideanCLM (n := m) (𝕜 := ℂ) A‖ * ‖u_pos‖ ^ 2 := by
        rw [huAu]
        exact ((RCLike.re_le_norm ⟪u_pos, A.toEuclideanLin u_pos⟫_ℂ).trans
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((toEuclideanCLM (n := m) (𝕜 := ℂ) A).le_opNorm u_pos) (norm_nonneg _)))).trans_eq
          (by ring)
      nlinarith [norm_nonneg (toEuclideanCLM (n := m) (𝕜 := ℂ) A),
        le_max_right (1 : ℝ) (‖toEuclideanCLM (n := m) (𝕜 := ℂ) A‖ * bmin⁻¹), hu_pos_le, hB_nn]
    have hlin_sub :
        (C • B - A).toEuclideanLin u = (C : ℂ) • B.toEuclideanLin u - A.toEuclideanLin u := by
      ext i; simp [toLpLin_apply, smul_mulVec]
    rw [hlin_sub, inner_sub_right, inner_smul_right, map_sub, RCLike.re_eq_complex_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [RCLike.re_eq_complex_re] at hA_le; linarith

private lemma trace_mul_cfc_inv_le_of_posSemidef_sub {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hQ : Q.PosDef) {C : ℝ} (hCQ : (C • Q - P).PosSemidef) :
    RCLike.re (P * cfc (fun x : ℝ ↦ x⁻¹) Q).trace ≤ C * (Fintype.card m : ℝ) := by
  let S : Matrix m m ℂ := hQ.cpow ((-2⁻¹ : ℝ) : ℂ)
  have hS_star : Sᴴ = S := by
    simp only [S, hQ.conjTranspose_cpow, Complex.star_def, Complex.conj_ofReal]
  have hSQS : S * Q * S = 1 := by
    rw [show S * Q * S = hQ.cpow ((-2⁻¹ : ℝ) : ℂ) * hQ.cpow 1 * hQ.cpow ((-2⁻¹ : ℝ) : ℂ) by
        rw [hQ.cpow_one], ← hQ.cpow_add, ← hQ.cpow_add,
      show ((-2⁻¹ : ℝ) : ℂ) + 1 + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, hQ.cpow_zero]
  have hSS : S * S = cfc (fun x : ℝ ↦ x⁻¹) Q := by
    rw [← hQ.cpow_add, show ((-2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = (-1 : ℝ) by push_cast; norm_num,
      PosDef.cpow_def, hQ.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.cpow_neg_one]
  have hconj : (C • (1 : Matrix m m ℂ) - S * P * S).PosSemidef := by
    have h1 : (S * (C • Q - P) * Sᴴ).PosSemidef := hCQ.mul_mul_conjTranspose_same S
    rwa [show S * (C • Q - P) * Sᴴ = C • (1 : Matrix m m ℂ) - S * P * S by
      rw [hS_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSQS]] at h1
  have htr_nn : 0 ≤ RCLike.re (C • (1 : Matrix m m ℂ) - S * P * S).trace := by
    rw [hconj.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hconj.eigenvalues_nonneg i
  have htr_eq : RCLike.re (C • (1 : Matrix m m ℂ) - S * P * S).trace =
      C * (Fintype.card m : ℝ) - RCLike.re (P * cfc (fun x : ℝ ↦ x⁻¹) Q).trace := by
    rw [trace_sub, trace_smul, trace_one, map_sub, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, RCLike.natCast_re, trace_mul_comm (S * P) S, ← Matrix.mul_assoc, hSS,
      trace_mul_comm]
  linarith

private lemma re_trace_mul_cfc_eq {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (P * cfc f Q).trace = ∑ i, ∑ j, hP.eigenvalues i * f (hQ.eigenvalues j) *
      ‖⟪hP.eigenvectorBasis i, hQ.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
  conv_lhs => rw [← cfc_id' ℝ P hP.isSelfAdjoint]
  exact hP.re_trace_cfc_mul_cfc hQ _ _

private lemma re_trace_mul_cfc_cutoff_sub_log_le {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : P.PosSemidef) (hQ : Q.PosDef) {C : ℝ}
    (hCQ : (C • Q - P).PosSemidef) {η : ℝ} (hη : 0 < η) :
    RCLike.re (P * cfc (fun t : ℝ ↦ Real.log (max t η)) Q).trace -
        RCLike.re (P * cfc Real.log Q).trace ≤
      η * C * (Fintype.card m : ℝ) := by
  have hbound : RCLike.re (P * cfc (fun t : ℝ ↦ Real.log (max t η)) Q).trace -
      RCLike.re (P * cfc Real.log Q).trace ≤ η * RCLike.re (P * cfc (fun x : ℝ ↦ x⁻¹) Q).trace := by
    rw [re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian,
      re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian,
      re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set a := hP.isHermitian.eigenvalues i
    set b := hQ.isHermitian.eigenvalues j
    set w := ‖⟪hP.isHermitian.eigenvectorBasis i, hQ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2
    have hb_pos : 0 < b := hQ.eigenvalues_pos j
    have hlog : Real.log (max b η) - Real.log b ≤ η * b⁻¹ := by
      rcases le_or_gt η b with hle | hlt
      · rw [max_eq_left hle, sub_self]; positivity
      · rw [max_eq_right hlt.le, ← Real.log_div hη.ne' hb_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (div_pos hη hb_pos),
          show η / b = η * b⁻¹ from div_eq_mul_inv η b]
    have haw : 0 ≤ a * w := mul_nonneg (hP.eigenvalues_nonneg i) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hlog haw
    linarith [show (a * w) * (Real.log (max b η) - Real.log b) =
        a * Real.log (max b η) * w - a * Real.log b * w by ring,
      show (a * w) * (η * b⁻¹) = η * (a * b⁻¹ * w) by ring]
  exact (hbound.trans (mul_le_mul_of_nonneg_left
    (trace_mul_cfc_inv_le_of_posSemidef_sub hQ hCQ) hη.le)).trans_eq (by ring)

private lemma re_trace_mul_cfc_log_le_cutoff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosDef) (η : ℝ) :
    RCLike.re (P * cfc Real.log Q).trace ≤
      RCLike.re (P * cfc (fun t : ℝ ↦ Real.log (max t η)) Q).trace := by
  rw [re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian,
    re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log (hQ.eigenvalues_pos j) (le_max_left _ _))
      (hP.eigenvalues_nonneg i)) (sq_nonneg _)

private lemma tendsto_sum_nhds {ι : Type*} (s : Finset ι) {α : Type*} {l : Filter α}
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_re_trace_mul_cfc_cutoff_nhdsWithin_zero {k : Type*} [Fintype k]
    [DecidableEq k] {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin) :
    Tendsto (fun η : ℝ ↦ RCLike.re (P * cfc (fun t : ℝ ↦ Real.log (max t η)) Q).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (P * cfc Real.log Q).trace)) := by
  simp_rw [re_trace_mul_cfc_eq hP.isHermitian hQ.isHermitian]
  refine tendsto_sum_nhds Finset.univ fun i _ ↦ tendsto_sum_nhds Finset.univ fun j _ ↦ ?_
  set a := hP.isHermitian.eigenvalues i
  set u := hP.isHermitian.eigenvectorBasis i
  set v := hQ.isHermitian.eigenvectorBasis j
  rcases (hQ.eigenvalues_nonneg j).eq_or_lt with hb0 | hb_pos
  · by_cases huv : ⟪u, v⟫_ℂ = 0
    · simp [huv]
    · have ha0 : a = 0 :=
        hP.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hQ.isHermitian hker huv hb0.symm
      simp [a, ha0]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb_pos] with η hη
    rw [max_eq_left hη.2.le]

private lemma tendsto_re_trace_mul_cfc_of_continuous {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : ℝ → Matrix k k ℂ} {P₀ Q₀ : Matrix k k ℂ}
    (hQh : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (Q δ).IsHermitian) (hQ₀ : Q₀.IsHermitian)
    (hP_lim : Tendsto P (𝓝[>] 0) (𝓝 P₀)) (hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 Q₀))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun δ : ℝ ↦ RCLike.re (P δ * cfc f (Q δ)).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (P₀ * cfc f Q₀).trace)) := by
  have hQ_within : Tendsto Q (𝓝[>] 0) (𝓝[{M : Matrix k k ℂ | M.IsHermitian}] Q₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Q hQ_lim
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hQh)
  have hcfc_lim : Tendsto (fun δ ↦ cfc f (Q δ)) (𝓝[>] 0) (𝓝 (cfc f Q₀)) :=
    (TauCeti.continuousOn_matrix_cfc hf Q₀ hQ₀).tendsto.comp hQ_within
  exact (RCLike.reCLM.continuous.tendsto _).comp
    ((continuous_id.matrix_trace.tendsto _).comp (hP_lim.mul hcfc_lim))

private def regState {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (δ : ℝ) : Matrix m m ℂ :=
  (1 - δ) • M + (δ / (Fintype.card m : ℝ) * RCLike.re M.trace) • 1

private lemma continuous_regState {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    Continuous (regState M) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (((continuous_id.div_const _).mul continuous_const).smul continuous_const)

private lemma posDef_regState {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) (hM0 : M ≠ 0) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (regState M δ).PosDef := by
  have h1 := (PosDef.one (R := ℂ) (n := m)).smul
    (mul_pos (div_pos hδ.1 (Nat.cast_pos.mpr (Fintype.card_pos (α := m))))
      (hM.re_trace_pos_of_ne_zero hM0))
  have hsum : regState M δ = (δ / (Fintype.card m : ℝ) * RCLike.re M.trace) •
      (1 : Matrix m m ℂ) + (1 - δ) • M := add_comm _ _
  rw [hsum]; exact h1.add_posSemidef (hM.smul (sub_pos.mpr hδ.2).le)

private lemma trace_regState {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) (δ : ℝ) :
    (regState M δ).trace = M.trace := by
  rw [regState, trace_add, trace_smul, trace_smul, trace_one, ← hM.coe_re_trace,
    RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.re_eq_complex_re]
  refine Complex.ext ?_ (by simp); simp
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := m))]; ring

private def regChannel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (δ : ℝ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ((1 - δ : ℝ) : ℂ) • Φ X + ((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • 1)
  map_add' X Y := by simp only [map_add, trace_add, add_smul, smul_add]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply, map_smul, trace_smul, smul_eq_mul, smul_add]
    congr 1; · rw [smul_comm]
    · rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

private lemma isPositiveMap_regChannel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦp : IsPositiveMap Φ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsPositiveMap (regChannel Φ δ) := fun X hX ↦ by
  classical
  change (((1 - δ : ℝ) : ℂ) • Φ X +
    ((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix n n ℂ))).PosSemidef
  have htr_nn : 0 ≤ RCLike.re X.trace := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hX.eigenvalues_nonneg i
  have h1 : (((1 - δ : ℝ) : ℂ) • Φ X).PosSemidef := by
    rw [Complex.coe_smul]; exact (hΦp hX).smul (sub_pos.mpr hδ.2).le
  have h2 : (((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix n n ℂ))).PosSemidef := by
    rw [← hX.isHermitian.coe_re_trace, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
    exact (PosDef.one (R := ℂ) (n := n)).posSemidef.smul
      (mul_nonneg (div_nonneg hδ.1.le (Nat.cast_nonneg _)) htr_nn)
  exact h1.add h2

private lemma isTracePreservingMap_regChannel {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦt : IsTracePreservingMap Φ) (δ : ℝ) :
    IsTracePreservingMap (regChannel Φ δ) := fun X ↦ by
  change (((1 - δ : ℝ) : ℂ) • Φ X +
    ((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix n n ℂ))).trace = X.trace
  have hdn : ((Fintype.card n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [trace_add, trace_smul, trace_smul, trace_smul, trace_one, hΦt X]
  simp only [smul_eq_mul]; push_cast; field_simp; ring

private lemma posDef_regChannel_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦp : IsPositiveMap Φ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {X : Matrix m m ℂ} (hX : X.PosSemidef)
    {trX : ℝ} (htr_pos : 0 < trX) (hX_tr : X.trace = ((trX : ℝ) : ℂ)) :
    (regChannel Φ δ X).PosDef := by
  change (((1 - δ : ℝ) : ℂ) • Φ X +
    ((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix n n ℂ))).PosDef
  have h1 : (((1 - δ : ℝ) : ℂ) • Φ X).PosSemidef := by
    rw [Complex.coe_smul]; exact (hΦp hX).smul (sub_pos.mpr hδ.2).le
  have h2 : (((δ / (Fintype.card n : ℝ) : ℝ) : ℂ) • (X.trace • (1 : Matrix n n ℂ))).PosDef := by
    rw [hX_tr, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul]
    exact (PosDef.one (R := ℂ) (n := n)).smul
      (mul_pos (div_pos hδ.1 (Nat.cast_pos.mpr Fintype.card_pos)) htr_pos)
  simpa [add_comm] using h2.add_posSemidef h1

private lemma tendsto_regState {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    Tendsto (regState M) (𝓝[>] 0) (𝓝 M) := by
  simpa [regState] using ((continuous_regState M).tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_regChannel_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (M : Matrix m m ℂ) :
    Tendsto (fun δ ↦ regChannel Φ δ (regState M δ)) (𝓝[>] 0) (𝓝 (Φ M)) := by
  have hcont_Φ : Continuous (Φ : Matrix m m ℂ → Matrix n n ℂ) :=
    LinearMap.continuous_of_finiteDimensional Φ
  have hcont_reg := continuous_regState M
  have hc : Continuous (fun δ : ℝ ↦ regChannel Φ δ (regState M δ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      (hcont_Φ.comp hcont_reg)).add
      ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).smul
        ((continuous_id.matrix_trace.comp hcont_reg).smul continuous_const))
  simpa [regChannel, regState] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma eventually_re_trace_cutoff_close {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker Q.mulVecLin ≤ LinearMap.ker P.mulVecLin) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, |RCLike.re (P * cfc (fun t : ℝ ↦ Real.log (max t η)) Q).trace -
      RCLike.re (P * cfc Real.log Q).trace| ≤ r := by
  filter_upwards [Metric.tendsto_nhds.mp
    (tendsto_re_trace_mul_cfc_cutoff_nhdsWithin_zero hP hQ hker) r hr] with η hη
  exact (Real.dist_eq _ _ ▸ hη).le

/-- **Umegaki relative entropy data processing inequality**: for any positive, trace-preserving
linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` and any positive semidefinite matrices
`A, B : Matrix m m ℂ`, `relativeEntropy (Φ A) (Φ B) ≤ relativeEntropy A B`. -/
theorem PosSemidef.relativeEntropy_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    relativeEntropy (Φ A) (Φ B) ≤ relativeEntropy A B := by
  by_cases hA0 : A = 0
  · subst hA0; simp only [map_zero, relativeEntropy_zero_left, le_refl]
  have hm : Nonempty m :=
    not_isEmpty_iff.mp fun _ ↦ hA0 (Matrix.ext fun i ↦ isEmptyElim i)
  have hn : Nonempty n := not_isEmpty_iff.mp fun _ ↦
    (hA.re_trace_pos_of_ne_zero hA0).ne' (by simp [← hΦt A])
  by_cases hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le hker]; exact le_top
  have hB0 : B ≠ 0 := fun hB_eq ↦ hA0 <| Matrix.ext fun i j ↦ by
    have hv : (fun k : m ↦ if k = j then (1 : ℂ) else 0) ∈ LinearMap.ker A.mulVecLin :=
      hker (by simp [hB_eq])
    simpa [Matrix.mulVec, dotProduct] using congrFun hv i
  obtain ⟨C₀, hC₀_pos, hC₀BA⟩ := exists_pos_smul_sub_posSemidef_of_ker_le hA hB hker
  have hΦBA₀ : (C₀ • Φ B - Φ A).PosSemidef := by
    rw [show C₀ • Φ B - Φ A = Φ (C₀ • B - A) by
      rw [map_sub, ← Complex.coe_smul C₀ B, Φ.map_smul, Complex.coe_smul]]
    exact hΦp hC₀BA
  have hkerΦ : LinearMap.ker (Φ B).mulVecLin ≤ LinearMap.ker (Φ A).mulVecLin := fun y hy ↦
    PosSemidef.mulVec_eq_zero_of_posSemidef_sub (hΦp hA) hΦBA₀
      (by rw [smul_mulVec, show (Φ B) *ᵥ y = 0 from hy, smul_zero])
  rw [relativeEntropy_of_ker_le hker, relativeEntropy_of_ker_le hkerΦ, EReal.coe_le_coe_iff]
  have htrA_pos : 0 < RCLike.re A.trace := hA.re_trace_pos_of_ne_zero hA0
  have htrB_pos : 0 < RCLike.re B.trace := hB.re_trace_pos_of_ne_zero hB0
  let C : ℝ := max C₀ (RCLike.re A.trace / RCLike.re B.trace)
  have hCBA : (C • B - A).PosSemidef := by
    rw [show C • B - A = (C₀ • B - A) + (C - C₀) • B by rw [sub_smul]; abel]
    exact hC₀BA.add (hB.smul (sub_nonneg.mpr (le_max_left _ _)))
  have hCtr : RCLike.re A.trace ≤ C * RCLike.re B.trace :=
    (div_le_iff₀ htrB_pos).mp (le_max_right _ _)
  let A_ : ℝ → Matrix m m ℂ := regState A
  let B_ : ℝ → Matrix m m ℂ := regState B
  let Φ_ : ℝ → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ := regChannel Φ
  have hA_posDef : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (A_ δ).PosDef := fun _ hδ ↦ posDef_regState hA hA0 hδ
  have hB_posDef : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (B_ δ).PosDef := fun _ hδ ↦ posDef_regState hB hB0 hδ
  have hΦA_posDef : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (Φ_ δ (A_ δ)).PosDef := fun δ hδ ↦
    posDef_regChannel_apply hΦp hδ (hA_posDef δ hδ).posSemidef htrA_pos
      ((trace_regState hA.isHermitian δ).trans hA.isHermitian.coe_re_trace.symm)
  have hΦB_posDef : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (Φ_ δ (B_ δ)).PosDef := fun δ hδ ↦
    posDef_regChannel_apply hΦp hδ (hB_posDef δ hδ).posSemidef htrB_pos
      ((trace_regState hB.isHermitian δ).trans hB.isHermitian.coe_re_trace.symm)
  have hCB_δ : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (C • B_ δ - A_ δ).PosSemidef := fun δ hδ ↦ by
    have heq : C • B_ δ - A_ δ = (1 - δ) • (C • B - A) +
        (δ / (Fintype.card m : ℝ) * (C * RCLike.re B.trace - RCLike.re A.trace)) •
          (1 : Matrix m m ℂ) := by
      ext i j; simp only [A_, B_, regState, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul]; push_cast; ring
    rw [heq]
    exact (hCBA.smul (sub_pos.mpr hδ.2).le).add ((PosDef.one (R := ℂ) (n := m)).posSemidef.smul
      (mul_nonneg (div_pos hδ.1 (Nat.cast_pos.mpr Fintype.card_pos)).le (sub_nonneg.mpr hCtr)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  have h_eta_bound : ∀ᶠ η : ℝ in 𝓝[>] 0, η * C * (Fintype.card m : ℝ) ≤ ε / 3 := by
    have hden : 0 < C * (Fintype.card m : ℝ) + 1 := by
      have : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _); positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε3 hden)] with η hη
    have hprod := (mul_le_mul_of_nonneg_right hη.2.le hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
    linarith [hη.1, show η * C * (Fintype.card m : ℝ) + η = η * (C * (Fintype.card m : ℝ) + 1) by
      ring]
  obtain ⟨η, hη_pos, _, hη_AB, hη_ΦAB⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Set.Ioi 0)
      (h_eta_bound.and ((eventually_re_trace_cutoff_close hA hB hker hε3).and
        (eventually_re_trace_cutoff_close (hΦp hA) (hΦp hB) hkerΦ hε3)))).exists
  let g : ℝ → ℝ := fun t ↦ Real.log (max t η)
  have hg_cont : Continuous g :=
    Continuous.log (continuous_id.max continuous_const) fun t ↦ (lt_max_of_lt_right hη_pos).ne'
  have hS_A : Tendsto (fun δ ↦ (A_ δ).vonNeumannEntropy) (𝓝[>] 0) (𝓝 A.vonNeumannEntropy) := by
    simpa [vonNeumannEntropy_def] using tendsto_re_trace_mul_cfc_of_continuous
      (fun δ hδ ↦ (hA_posDef δ hδ).isHermitian) hA.isHermitian
      (tendsto_const_nhds (x := (1 : Matrix m m ℂ))) (tendsto_regState A) Real.continuous_negMulLog
  have hS_ΦA : Tendsto (fun δ ↦ (Φ_ δ (A_ δ)).vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 (Φ A).vonNeumannEntropy) := by
    simpa [vonNeumannEntropy_def] using tendsto_re_trace_mul_cfc_of_continuous
      (fun δ hδ ↦ (hΦA_posDef δ hδ).isHermitian) (hΦp hA).isHermitian
      (tendsto_const_nhds (x := (1 : Matrix n n ℂ))) (tendsto_regChannel_apply Φ A)
      Real.continuous_negMulLog
  have hC_AB := tendsto_re_trace_mul_cfc_of_continuous (fun δ hδ ↦ (hB_posDef δ hδ).isHermitian)
    hB.isHermitian (tendsto_regState A) (tendsto_regState B) hg_cont
  have hC_ΦAB := tendsto_re_trace_mul_cfc_of_continuous
    (fun δ hδ ↦ (hΦB_posDef δ hδ).isHermitian) (hΦp hB).isHermitian
    (tendsto_regChannel_apply Φ A) (tendsto_regChannel_apply Φ B) hg_cont
  have hev_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      -(Φ_ δ (A_ δ)).vonNeumannEntropy - RCLike.re (Φ_ δ (A_ δ) * cfc g (Φ_ δ (B_ δ))).trace ≤
        -(A_ δ).vonNeumannEntropy - RCLike.re (A_ δ * cfc g (B_ δ)).trace + ε / 3 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hdpi := PosDef.relativeEntropy_map_le (isPositiveMap_regChannel hΦp hδ)
      (isTracePreservingMap_regChannel hΦt δ)
      (hA_posDef δ hδ) (hB_posDef δ hδ) (hΦA_posDef δ hδ) (hΦB_posDef δ hδ)
    rw [(hΦA_posDef δ hδ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
          (by rw [LinearMap.ker_eq_bot.mpr (hΦB_posDef δ hδ).mulVec_injective]; exact bot_le),
        (hA_posDef δ hδ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
          (by rw [LinearMap.ker_eq_bot.mpr (hB_posDef δ hδ).mulVec_injective]; exact bot_le),
        EReal.coe_le_coe_iff] at hdpi
    linarith [re_trace_mul_cfc_log_le_cutoff (hΦA_posDef δ hδ).posSemidef (hΦB_posDef δ hδ) η,
      re_trace_mul_cfc_cutoff_sub_log_le (hA_posDef δ hδ).posSemidef
        (hB_posDef δ hδ) (hCB_δ δ hδ) hη_pos]
  have hlim_le := le_of_tendsto_of_tendsto (hS_ΦA.neg.sub hC_ΦAB)
    ((hS_A.neg.sub hC_AB).add_const (ε / 3)) hev_δ
  rw [(hΦp hA).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hA.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log] at hlim_le
  simp only [mul_sub, trace_sub, map_sub]
  linarith [(abs_le.mp hη_AB).1, (abs_le.mp hη_ΦAB).2]

end RelativeEntropyDPI

/-! ### Section 3: Density-Matrix, Partial-Trace, and Marginal Data Processing -/

section Specializations

/-- **Umegaki relative entropy data processing inequality for density matrices**: for any positive,
trace-preserving linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` and density matrices `ρ, σ`,
`relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.relativeEntropy_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    relativeEntropy (Φ ρ) (Φ σ) ≤ relativeEntropy ρ σ :=
  hρ.posSemidef.relativeEntropy_map_le hΦp hΦt hσ.posSemidef

/-- **Right partial-trace monotonicity** for positive semidefinite bipartite matrices:
`relativeEntropy A.partialTraceRight B.partialTraceRight ≤ relativeEntropy A B`. -/
theorem PosSemidef.relativeEntropy_partialTraceRight_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A B : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    relativeEntropy A.partialTraceRight B.partialTraceRight ≤ relativeEntropy A B := by
  simpa only [ContinuousLinearMap.coe_coe, partialTraceRightCLM_apply] using
    hA.relativeEntropy_map_le isPositiveMap_partialTraceRightCLM
      isTracePreservingMap_partialTraceRightCLM hB

/-- **Right partial-trace monotonicity for bipartite density matrices**:
`relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.relativeEntropy_partialTraceRight_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ :=
  hρ.posSemidef.relativeEntropy_partialTraceRight_le hσ.posSemidef

/-- **Left partial-trace monotonicity** for positive semidefinite bipartite matrices:
`relativeEntropy A.partialTraceLeft B.partialTraceLeft ≤ relativeEntropy A B`. -/
theorem PosSemidef.relativeEntropy_partialTraceLeft_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A B : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    relativeEntropy A.partialTraceLeft B.partialTraceLeft ≤ relativeEntropy A B := by
  simpa only [ContinuousLinearMap.coe_coe, partialTraceLeftCLM_apply] using
    hA.relativeEntropy_map_le isPositiveMap_partialTraceLeftCLM
      isTracePreservingMap_partialTraceLeftCLM hB

/-- **Left partial-trace monotonicity for bipartite density matrices**:
`relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.relativeEntropy_partialTraceLeft_le {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ relativeEntropy ρ σ :=
  hρ.posSemidef.relativeEntropy_partialTraceLeft_le hσ.posSemidef

/-- **Multipartite single-site marginal monotonicity** for positive semidefinite matrices:
`relativeEntropy (Matrix.marginal i A) (Matrix.marginal i B) ≤ relativeEntropy A B`. -/
theorem PosSemidef.relativeEntropy_marginal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] (i : ι)
    {A B : Matrix (∀ j, α j) (∀ j, α j) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    relativeEntropy (Matrix.marginal (α := α) i A) (Matrix.marginal (α := α) i B) ≤
      relativeEntropy A B := by
  simpa only [marginalChannel_apply, marginalCLM_apply] using
    hA.relativeEntropy_map_le (isQuantumChannel_marginalCLM i).isPositiveMap
      (isQuantumChannel_marginalCLM i).isTracePreservingMap hB

/-- **Multipartite single-site marginal monotonicity for density matrices**:
`relativeEntropy (Matrix.marginal i ρ) (Matrix.marginal i σ) ≤ relativeEntropy ρ σ`. -/
theorem IsDensityMatrix.relativeEntropy_marginal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] (i : ι)
    {ρ σ : Matrix (∀ j, α j) (∀ j, α j) ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    relativeEntropy (Matrix.marginal (α := α) i ρ) (Matrix.marginal (α := α) i σ) ≤
      relativeEntropy ρ σ :=
  PosSemidef.relativeEntropy_marginal_le i hρ.posSemidef hσ.posSemidef
end Specializations

/-! ### Section 4: Gibbs-Preserving Free-Energy and Landauer Inequalities -/

section GibbsAndLandauer

/-- Expressing the inverse-temperature Gibbs density matrix `gibbsDensity H β⁻¹` as
`gibbsDensity (β • H) 1`. -/
theorem gibbsDensity_smul_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (H : Matrix m m 𝕜) (β : ℝ) : gibbsDensity (β • H) 1 = gibbsDensity H β⁻¹ := by
  simp [gibbsDensity_def]

/-- Exact relative entropy of a density matrix `ρ` with respect to the inverse-temperature Gibbs
state `gibbsDensity H β⁻¹` for any real inverse temperature `β : ℝ`. -/
theorem IsHermitian.relativeEntropy_gibbsDensity_inv {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {H ρ : Matrix m m 𝕜} (hH : H.IsHermitian) (β : ℝ)
    (hρ : ρ.IsDensityMatrix) :
    relativeEntropy ρ (gibbsDensity H β⁻¹) =
      ((β * RCLike.re (ρ * H).trace - ρ.vonNeumannEntropy +
        Real.log (RCLike.re (NormedSpace.exp (-(β • H))).trace) : ℝ) : EReal) := by
  have : Nonempty m := hρ.nonempty
  have hker : LinearMap.ker (gibbsDensity H β⁻¹).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (hH.posDef_gibbsDensity β⁻¹).mulVec_injective]; exact bot_le
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    hH.cfc_log_gibbsDensity β⁻¹, inv_inv, EReal.coe_eq_coe_iff]
  set Z : ℝ := RCLike.re (NormedSpace.exp (-(β • H))).trace
  rw [show RCLike.re (ρ * (-(β • H) - Real.log Z • (1 : Matrix m m 𝕜))).trace =
      -(β * RCLike.re (ρ * H).trace) - Real.log Z by
    simp only [mul_sub, mul_neg, mul_smul_comm, mul_one, trace_sub, trace_neg, trace_smul,
      map_sub, map_neg, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hρ.re_trace]]
  ring

/-- **Gibbs-preserving free-energy monotonicity**: if a positive, trace-preserving linear map
`Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ` preserves the Gibbs density matrix `gibbsDensity H β⁻¹`, then
for every density matrix `ρ`,
`β * Re Tr (Φ ρ * H) - S(Φ ρ) ≤ β * Re Tr (ρ * H) - S(ρ)`. -/
theorem IsHermitian.re_trace_mul_sub_vonNeumannEntropy_map_le
    {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    (hGibbs : Φ (gibbsDensity H β⁻¹) = gibbsDensity H β⁻¹) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    β * RCLike.re (Φ ρ * H).trace - (Φ ρ).vonNeumannEntropy ≤
      β * RCLike.re (ρ * H).trace - ρ.vonNeumannEntropy := by
  have : Nonempty m := hρ.nonempty
  have hdpi := hρ.relativeEntropy_map_le hΦp hΦt (hH.isDensityMatrix_gibbsDensity β⁻¹)
  rw [hGibbs, hH.relativeEntropy_gibbsDensity_inv β (hρ.map_of_isPositiveMap hΦp hΦt),
    hH.relativeEntropy_gibbsDensity_inv β hρ, EReal.coe_le_coe_iff] at hdpi
  linarith

/-- **Landauer / Gibbs-preserving entropy-production inequality**: if a positive, trace-preserving
linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ` preserves `gibbsDensity H β⁻¹`, then for every
density matrix `ρ`, `β * Re Tr ((Φ ρ - ρ) * H) ≤ S(Φ ρ) - S(ρ)`. -/
theorem IsHermitian.mul_re_trace_sub_le_vonNeumannEntropy_sub
    {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    (hGibbs : Φ (gibbsDensity H β⁻¹) = gibbsDensity H β⁻¹) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    β * RCLike.re ((Φ ρ - ρ) * H).trace ≤ (Φ ρ).vonNeumannEntropy - ρ.vonNeumannEntropy := by
  have hfe := hH.re_trace_mul_sub_vonNeumannEntropy_map_le β hΦp hΦt hGibbs hρ
  rw [sub_mul, trace_sub, map_sub, mul_sub]; linarith

/-- **Temperature-form Helmholtz free-energy monotonicity**: if a positive, trace-preserving
linear map `Φ` preserves `gibbsDensity H ε` at temperature `ε > 0`, then
`Re Tr (Φ ρ * H) - ε * S(Φ ρ) ≤ Re Tr (ρ * H) - ε * S(ρ)`. -/
theorem IsHermitian.re_trace_mul_sub_mul_vonNeumannEntropy_map_le
    {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦp : IsPositiveMap Φ) (hΦt : IsTracePreservingMap Φ)
    (hGibbs : Φ (gibbsDensity H ε) = gibbsDensity H ε) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    RCLike.re (Φ ρ * H).trace - ε * (Φ ρ).vonNeumannEntropy ≤
      RCLike.re (ρ * H).trace - ε * ρ.vonNeumannEntropy := by
  have hfe := hH.re_trace_mul_sub_vonNeumannEntropy_map_le ε⁻¹ hΦp hΦt
    (by simpa only [inv_inv] using hGibbs) hρ
  have hmul := mul_le_mul_of_nonneg_left hfe hε.le
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, one_mul] at hmul
  exact hmul

/-- **Entropy monotonicity under unital channels**: any positive, trace-preserving, unital linear
map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ` does not decrease the von Neumann entropy of any
density matrix `ρ`, i.e., `S(ρ) ≤ S(Φ ρ)`. -/
theorem IsUnitalMap.vonNeumannEntropy_le_map {m : Type*} [Fintype m] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦp : IsPositiveMap Φ)
    (hΦt : IsTracePreservingMap Φ) (hΦu : IsUnitalMap Φ) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (Φ ρ).vonNeumannEntropy := by
  have hGibbs : Φ (gibbsDensity (0 : Matrix m m ℂ) (0 : ℝ)⁻¹) =
      gibbsDensity (0 : Matrix m m ℂ) (0 : ℝ)⁻¹ := by
    rw [show (0 : ℝ)⁻¹ = 0 by norm_num, gibbsDensity_zero_right, ← Complex.coe_smul,
      map_smul, hΦu.map_one, Complex.coe_smul]
  have hfe := (isHermitian_zero (n := m) (α := ℂ)).re_trace_mul_sub_vonNeumannEntropy_map_le
    0 hΦp hΦt hGibbs hρ
  simp only [zero_mul, zero_sub, neg_le_neg_iff] at hfe
  exact hfe

end GibbsAndLandauer

/-! ### Section 5: Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma IsHermitian.vonNeumannEntropy_eq_of_mul_self_eq_smul
    {k : Type*} [Fintype k] [DecidableEq k] {ρ : Matrix k k ℂ}
    (hρ : ρ.IsHermitian) (c : ℝ) (hsq : ρ * ρ = c • ρ) :
    ρ.vonNeumannEntropy = -Real.log c * RCLike.re ρ.trace := by
  let U : Matrix k k ℂ := hρ.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hspec : ρ = U * diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hρ.spectral_theorem
  have heig (i : k) : hρ.eigenvalues i = 0 ∨ hρ.eigenvalues i = c := by
    have hlhs : Uᴴ * (ρ * ρ) * U = diagonal fun j ↦ ((hρ.eigenvalues j ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      simp only [← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U,
        hUU, Matrix.mul_one, Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one, diagonal_mul_diagonal]
      congr 1; ext j; simp [sq]
    have hrhs : Uᴴ * (c • ρ) * U = diagonal fun j ↦ ((c * hρ.eigenvalues j : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
      rw [hUU, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one]
      ext a b; by_cases hab : a = b <;> simp [hab, Complex.real_smul]
    have hii := congrArg (fun M : Matrix k k ℂ ↦ M i i) (hlhs.symm.trans (by rw [hsq, hrhs]))
    simp only [diagonal_apply_eq, Complex.ofReal_inj] at hii
    simpa [sub_eq_zero] using mul_eq_zero.mp (by linear_combination hii :
      hρ.eigenvalues i * (hρ.eigenvalues i - c) = 0)
  rw [hρ.vonNeumannEntropy_eq_sum_negMulLog, hρ.trace_eq_sum_eigenvalues, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases heig i with h0 | hc
  · simp [h0]
  · simp [hc, Real.negMulLog]; ring

private lemma cfc_diagonal_apply_same {k : Type*} [Fintype k] [DecidableEq k]
    (f : ℝ → ℝ) (d : k → ℝ) (i₀ : k) :
    cfc f (diagonal fun i ↦ (d i : ℂ)) i₀ i₀ = f (d i₀) := by
  let A : Matrix k k ℂ := diagonal fun i ↦ (d i : ℂ)
  let B : Matrix Unit Unit ℂ := diagonal fun _ ↦ (d i₀ : ℂ)
  let V : Matrix k Unit ℂ := Matrix.single i₀ () 1
  have hA : A.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [A, hij, Ne.symm]
  have hB : B.IsHermitian := by ext i j; simp [B]
  have hAV : A * V = V * B := by
    ext i u; simp only [A, B, V, Matrix.mul_apply, diagonal_apply, Matrix.single_apply]
    by_cases hi : i = i₀ <;> simp [hi, Ne.symm]
  have hcfc := hA.cfc_mul_eq_mul_cfc hB hAV f
  have hB_alg : B = algebraMap ℝ (Matrix Unit Unit ℂ) (d i₀) := by
    ext u v; simp [B, Algebra.algebraMap_eq_smul_one]
  rw [hB_alg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one] at hcfc
  simpa [V] using congrArg (fun M : Matrix k Unit ℂ ↦ M i₀ ()) hcfc

private def basisProj (j₀ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (star fun i : Fin 2 ↦ if i = j₀ then (1 : ℂ) else 0)
    (fun i : Fin 2 ↦ if i = j₀ then (1 : ℂ) else 0)

private lemma isDensityMatrix_basisProj (j₀ : Fin 2) : (basisProj j₀).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_star_self _,
    by fin_cases j₀ <;> simp [basisProj, trace, vecMulVec_apply]⟩

private lemma basisProj_mul_self (j₀ : Fin 2) : basisProj j₀ * basisProj j₀ = basisProj j₀ := by
  ext i j; fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    simp [basisProj, Matrix.mul_apply, vecMulVec_apply]

private lemma isDensityMatrix_half_one :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
  simpa using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))

/-- **Qubit dephasing non-vacuity witness**: on `Fin 2` over `ℂ`, the completely dephasing map
`Φ(X) = diag(X 0 0, X 1 1)` is positive, trace-preserving, and unital, and strictly contracts
Umegaki relative entropy `relativeEntropy (Φ ρ) (Φ σ) < relativeEntropy ρ σ` for the pure state
`ρ = |+⟩⟨+|` and the maximally mixed state `σ = 2⁻¹ • 1`. -/
theorem exists_qubit_dephasing_strict_dataProcessing :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveMap Φ ∧ IsTracePreservingMap Φ ∧ IsUnitalMap Φ ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      relativeEntropy (Φ ρ) (Φ σ) < relativeEntropy ρ σ := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ diagonal fun i ↦ X i i
      map_add' := fun X Y ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun c X ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
  have hΦp : IsPositiveMap Φ := fun _ hX ↦ PosSemidef.diagonal fun i ↦ hX.diag_nonneg
  have hΦt : IsTracePreservingMap Φ := fun X ↦ by simp [Φ, trace]
  have hΦu : IsUnitalMap Φ := by
    rw [isUnitalMap_iff]; ext i j; by_cases hij : i = j <;> simp [Φ, hij, Matrix.one_apply]
  let v : Fin 2 → ℂ := fun _ ↦ ((Real.sqrt 2)⁻¹ : ℝ)
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (star v) v
  have hρ_entry (i j : Fin 2) : ρ i j = (2⁻¹ : ℂ) := by
    simp only [ρ, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, v,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_star_self v,
    by simp only [trace, diag_apply, Fin.sum_univ_two, hρ_entry]; norm_num⟩
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hΦρ : Φ ρ = σ := by
    ext i j; by_cases hij : i = j <;> simp [Φ, σ, hij, Complex.real_smul, hρ_entry]
  have hΦσ : Φ σ = σ := by ext i j; by_cases hij : i = j <;> simp [Φ, σ, hij, Complex.real_smul]
  have hρ_sq : ρ * ρ = (1 : ℝ) • ρ := by
    rw [one_smul]; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, hρ_entry]; norm_num
  have hρ_ent : ρ.vonNeumannEntropy = 0 := by
    rw [hρ.isHermitian.vonNeumannEntropy_eq_of_mul_self_eq_smul 1 hρ_sq, Real.log_one]; simp
  refine ⟨Φ, ρ, σ, hΦp, hΦt, hΦu, hρ, isDensityMatrix_half_one, ?_⟩
  rw [hΦρ, hΦσ, relativeEntropy_self, hρ.isHermitian.relativeEntropy_smul_one (by norm_num),
    hρ_ent, hρ.re_trace, neg_zero, zero_sub, mul_one, Real.log_inv, neg_neg, ← EReal.coe_zero,
    EReal.coe_lt_coe_iff]; exact Real.log_pos one_lt_two

/-- **Bipartite partial-trace non-vacuity witness**: on `Fin 2 × Fin 2` over `ℂ`, tracing out the
second qubit (`partialTraceRight`) strictly contracts relative entropy between the product state
`(2⁻¹ • 1) ⊗ₖ |0⟩⟨0|` and the maximally mixed bipartite state `4⁻¹ • 1`. -/
theorem exists_bipartite_partialTraceRight_strict_dataProcessing :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      relativeEntropy ρ.partialTraceRight σ.partialTraceRight < relativeEntropy ρ σ := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hρ₁ := isDensityMatrix_half_one; have hρ₂ := isDensityMatrix_basisProj 0
  let ρ := ρ₁ ⊗ₖ basisProj 0
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ₁.posSemidef.kronecker hρ₂.posSemidef,
    by rw [trace_kronecker, hρ₁.trace, hρ₂.trace, mul_one]⟩
  let σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (4⁻¹ : ℝ) • 1
  have hσ : σ.IsDensityMatrix := by
    simpa [σ] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2 × Fin 2))
  have hpt_σ : σ.partialTraceRight = ρ₁ := by
    rw [partialTraceRight_smul, partialTraceRight_one, Fintype.card_fin]
    ext i j; by_cases hij : i = j <;> simp [ρ₁, hij, Complex.real_smul]; norm_num
  have hρ_sq : ρ * ρ = (2⁻¹ : ℝ) • ρ := by
    rw [← mul_kronecker_mul, basisProj_mul_self 0, show ρ₁ * ρ₁ = (2⁻¹ : ℝ) • ρ₁ by
      simp only [ρ₁, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul], smul_kronecker]
  have hρ_ent : ρ.vonNeumannEntropy = Real.log 2 := by
    rw [hρ.isHermitian.vonNeumannEntropy_eq_of_mul_self_eq_smul (2⁻¹ : ℝ) hρ_sq, Real.log_inv,
      neg_neg, hρ.re_trace, mul_one]
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  rw [partialTraceRight_kronecker, hρ₂.trace, one_smul, hpt_σ, relativeEntropy_self,
    hρ.isHermitian.relativeEntropy_smul_one (by norm_num), hρ_ent, hρ.re_trace, mul_one,
    Real.log_inv, ← EReal.coe_zero, EReal.coe_lt_coe_iff, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.log_pow]; push_cast; linarith [Real.log_pos one_lt_two]

/-- **Gibbs-preserving Landauer non-vacuity witness**: on `Fin 2` over `ℂ` with Hamiltonian
`H = diag(0, 1)` at inverse temperature `β = 1`, the thermalizing channel
`Φ(X) = Tr(X) • gibbsDensity H 1` preserves `gibbsDensity H 1` and yields strict Landauer
entropy-production inequality for the pure excited state `ρ = |1⟩⟨1|`. -/
theorem exists_gibbs_thermalizing_strict_landauer :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (_ : H.IsHermitian)
      (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      IsPositiveMap Φ ∧ IsTracePreservingMap Φ ∧
      Φ (gibbsDensity H (1 : ℝ)⁻¹) = gibbsDensity H (1 : ℝ)⁻¹ ∧ ρ.IsDensityMatrix ∧
      (1 : ℝ) * RCLike.re ((Φ ρ - ρ) * H).trace <
        (Φ ρ).vonNeumannEntropy - ρ.vonNeumannEntropy := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ if i = 0 then 0 else 1
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  let γ : Matrix (Fin 2) (Fin 2) ℂ := gibbsDensity H (1 : ℝ)⁻¹
  have hγ_dm : γ.IsDensityMatrix := hH.isDensityMatrix_gibbsDensity (1 : ℝ)⁻¹
  have hγ_pd : γ.PosDef := hH.posDef_gibbsDensity (1 : ℝ)⁻¹
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ X.trace • γ
      map_add' := fun X Y ↦ by rw [trace_add, add_smul]
      map_smul' := fun c X ↦ by rw [RingHom.id_apply, trace_smul, smul_eq_mul, mul_smul] }
  have hΦp : IsPositiveMap Φ := fun X hX ↦ by
    have htr_nn : 0 ≤ RCLike.re X.trace := by
      rw [hX.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      exact Finset.sum_nonneg fun i _ ↦ by simpa using hX.eigenvalues_nonneg i
    change (X.trace • γ).PosSemidef
    rw [← hX.isHermitian.coe_re_trace, Complex.coe_smul]
    exact hγ_dm.posSemidef.smul htr_nn
  have hΦt : IsTracePreservingMap Φ := fun X ↦ by
    change (X.trace • γ).trace = X.trace; rw [trace_smul, hγ_dm.trace, smul_eq_mul, mul_one]
  have hGibbs : Φ γ = γ := by change γ.trace • γ = γ; rw [hγ_dm.trace, one_smul]
  have hρ := isDensityMatrix_basisProj 1
  have hΦρ : Φ (basisProj 1) = γ := by change (basisProj 1).trace • γ = γ; rw [hρ.trace, one_smul]
  have hne : basisProj 1 ≠ γ := fun heq ↦ by
    have hmul0 : basisProj 1 *ᵥ (fun k : Fin 2 ↦ if k = 0 then (1 : ℂ) else 0) = 0 := by
      ext i; fin_cases i <;> simp [basisProj, Matrix.mulVec, vecMulVec_apply, dotProduct]
    rw [heq] at hmul0
    simpa using congrFun (hγ_pd.mulVec_injective (hmul0.trans (Matrix.mulVec_zero γ).symm)) 0
  have hrel_pos : (0 : EReal) < relativeEntropy (basisProj 1) γ := lt_of_le_of_ne
    (hρ.relativeEntropy_nonneg hγ_dm)
    (fun heq ↦ hne ((hρ.relativeEntropy_eq_zero_iff hγ_dm).mp heq.symm))
  rw [hH.relativeEntropy_gibbsDensity_inv 1 hρ, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hrel_pos
  have hrel_γ : (0 : EReal) = relativeEntropy γ γ := (relativeEntropy_self γ).symm
  rw [hH.relativeEntropy_gibbsDensity_inv 1 hγ_dm, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at hrel_γ
  refine ⟨H, hH, Φ, basisProj 1, hΦp, hΦt, hGibbs, hρ, ?_⟩
  rw [hΦρ, sub_mul, trace_sub, map_sub, mul_sub]; linarith

/-- **Sharpness of `IsPositiveMap` in data processing**: on `Fin 2` over `ℂ`, there exists a
`ℂ`-linear, trace-preserving, unital map `Φ` that fails positivity (`¬IsPositiveMap Φ`) and
strictly increases Umegaki relative entropy `relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ)`
on a pair of density matrices `ρ, σ` (with `Φ ρ, Φ σ` also density matrices). -/
theorem exists_tracePreservingMap_not_isPositiveMap_strict_relativeEntropy :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
      IsTracePreservingMap Φ ∧ IsUnitalMap Φ ∧ ¬IsPositiveMap Φ ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ (Φ ρ).IsDensityMatrix ∧
      (Φ σ).IsDensityMatrix ∧ relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ) := by
  let dΦ : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ := fun X i ↦
    if i = 0 then (3 / 2 : ℂ) * X 0 0 - (1 / 2 : ℂ) * X 1 1
    else -(1 / 2 : ℂ) * X 0 0 + (3 / 2 : ℂ) * X 1 1
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ diagonal (dΦ X)
      map_add' := fun X Y ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [dΦ] <;> ring
      map_smul' := fun c X ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [dΦ] <;> ring }
  have hΦt : IsTracePreservingMap Φ := fun X ↦ by
    simp only [Φ, dΦ, trace, diag_apply, Fin.sum_univ_two, Fin.isValue]; norm_num; ring
  have hΦu : IsUnitalMap Φ := by
    rw [isUnitalMap_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, dΦ] <;> norm_num
  have hnot_pos : ¬IsPositiveMap Φ := fun hpos ↦ by
    have hdiag := (hpos (isDensityMatrix_basisProj 0).posSemidef).diag_nonneg (i := 1)
    have h11 : Φ (basisProj 0) 1 1 = ((-1 / 2 : ℝ) : ℂ) := by
      simp [Φ, dΦ, basisProj, vecMulVec_apply]; norm_num
    rw [h11, RCLike.nonneg_iff] at hdiag; norm_num at hdiag
  let dρ : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (dρ i : ℂ)
  have hρ : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr
    ⟨PosSemidef.diagonal fun i ↦ by
      dsimp [dρ]; rw [RCLike.nonneg_iff]; fin_cases i <;> norm_num,
     by simp only [ρ, dρ, trace, diag_apply, diagonal_apply_eq, Fin.sum_univ_two]; norm_num⟩
  let σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hΦσ : Φ σ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, dΦ, σ, Complex.real_smul] <;> norm_num
  have hΦρ_eq : Φ ρ = basisProj 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, dΦ, ρ, dρ, basisProj, vecMulVec_apply] <;> norm_num
  have hΦρ : (Φ ρ).IsDensityMatrix := hΦρ_eq ▸ isDensityMatrix_basisProj 0
  have hΦρ_ent : (Φ ρ).vonNeumannEntropy = 0 := by
    rw [hΦρ.isHermitian.vonNeumannEntropy_eq_of_mul_self_eq_smul 1
      (by simpa [one_smul, hΦρ_eq] using basisProj_mul_self 0), Real.log_one]; simp
  have hρ_ent_pos : 0 < ρ.vonNeumannEntropy := by
    rw [vonNeumannEntropy_def, show (cfc Real.negMulLog ρ).trace =
        ((Real.negMulLog (3 / 4) + Real.negMulLog (1 / 4) : ℝ) : ℂ) by
      simp only [trace, diag_apply, Fin.sum_univ_two, Fin.isValue]
      rw [cfc_diagonal_apply_same Real.negMulLog dρ 0, cfc_diagonal_apply_same Real.negMulLog dρ 1]
      simp [dρ], RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact add_pos (mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num)))
      (mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num)))
  refine ⟨Φ, ρ, σ, hΦt, hΦu, hnot_pos, hρ, isDensityMatrix_half_one, hΦρ,
    by rw [hΦσ]; exact isDensityMatrix_half_one, ?_⟩
  rw [hΦσ, hρ.isHermitian.relativeEntropy_smul_one (by norm_num),
    hΦρ.isHermitian.relativeEntropy_smul_one (by norm_num), hΦρ_ent, hρ.re_trace, hΦρ.re_trace,
    EReal.coe_lt_coe_iff]; linarith

/-- **Sharpness of `IsTracePreservingMap` in data processing**: on `Fin 2` over `ℂ`, the scaling
map `Φ(X) = 2 • X` is `ℂ`-linear and positive (`IsPositiveMap Φ`) yet fails trace-preservation
(`¬IsTracePreservingMap Φ`) and strictly increases Umegaki relative entropy
`relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ)` on density matrices `ρ, σ`. -/
theorem exists_isPositiveMap_not_tracePreservingMap_strict_relativeEntropy :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ σ : Matrix (Fin 2) (Fin 2) ℂ), IsPositiveMap Φ ∧ ¬IsTracePreservingMap Φ ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      relativeEntropy ρ σ < relativeEntropy (Φ ρ) (Φ σ) := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • LinearMap.id
  have hΦp : IsPositiveMap Φ := fun X hX ↦ by
    change (((2 : ℝ) : ℂ) • X).PosSemidef; rw [Complex.coe_smul]; exact hX.smul (by norm_num)
  have hnot_tp : ¬IsTracePreservingMap Φ := fun htp ↦ by
    have h1 := htp 1; simp [Φ] at h1
  have hρ := isDensityMatrix_basisProj 0; let σ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • 1
  have hΦσ : Φ σ = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, σ, Complex.real_smul]
  have hΦρ : Φ (basisProj 0) = (2 : ℝ) • basisProj 0 := by ext i j; simp [Φ, Complex.real_smul]
  have hρ_ent : (basisProj 0).vonNeumannEntropy = 0 := by
    rw [hρ.isHermitian.vonNeumannEntropy_eq_of_mul_self_eq_smul 1
      (by simpa [one_smul] using basisProj_mul_self 0), Real.log_one]; simp
  have hΦρ_ent : ((2 : ℝ) • basisProj 0).vonNeumannEntropy = -2 * Real.log 2 := by
    rw [hρ.isHermitian.vonNeumannEntropy_smul 2, hρ_ent, hρ.re_trace]; simp [Real.negMulLog]
  refine ⟨Φ, basisProj 0, σ, hΦp, hnot_tp, hρ, isDensityMatrix_half_one, ?_⟩
  rw [hΦσ, hΦρ, hρ.isHermitian.relativeEntropy_smul_one (by norm_num),
    (hρ.isHermitian.smul (IsSelfAdjoint.all (2 : ℝ))).relativeEntropy_smul_one one_ne_zero,
    hρ_ent, hΦρ_ent, hρ.re_trace, Real.log_one, Real.log_inv, EReal.coe_lt_coe_iff]
  linarith [Real.log_pos one_lt_two]

end Witnesses
end Matrix
