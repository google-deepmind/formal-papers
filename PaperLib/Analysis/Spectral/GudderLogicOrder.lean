module

public import PaperLib.Analysis.Spectral.RealSpectralMeasure
public import Mathlib.Algebra.Star.SelfAdjoint

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Gudder's Logic Order on Bounded Self-Adjoint Operators

This module develops the algebraic, lattice, and spectral theory of Gudder's logic order
$\preceq$ on bounded self-adjoint operators on a Hilbert space: for bounded self-adjoint operators
$A, B \in \mathcal{B}(\mathcal{H})_{\mathrm{sa}}$, we write $A \preceq B$ when there exists a
bounded self-adjoint operator $C$ satisfying $AC = 0$ and $A + C = B$.

Equivalently, $A \preceq B$ holds if and only if $AB = A^2$ (and $BA = A^2$). On self-adjoint
operators this defines a partial order that restricts on orthogonal projections to the Loewner
order (and preserves arbitrary nonempty projection infima). On complex Hilbert spaces, Gudder's
spectral theorem characterizes $A \preceq B$ by pointwise Loewner domination of the real Borel
spectral projection-valued measures away from $0$: for every Borel set $\Delta \subseteq \mathbb{R}$
with $0 \notin \Delta$, $P^A(\Delta) \le P^B(\Delta)$.

## Main declarations

- `ContinuousLinearMap.LogicLe`, `ContinuousLinearMap.logicLe_def`,
  `ContinuousLinearMap.logicLe_iff`, `ContinuousLinearMap.logicLe_iff_mul_sub_eq_zero`,
  `ContinuousLinearMap.logicLe_iff_mul_eq_sq`, `ContinuousLinearMap.logicLe_iff_mul_eq_sq_right`,
  `ContinuousLinearMap.LogicLe.commute`, `ContinuousLinearMap.logicLe_refl`,
  `ContinuousLinearMap.logicLe_zero_left`, `ContinuousLinearMap.LogicLe.trans`,
  `ContinuousLinearMap.LogicLe.antisymm`: algebraic definition and partial-order properties of
  Gudder's logic order.
- `ContinuousLinearMap.gudderPartialOrder`, `ContinuousLinearMap.gudderPartialOrder_le_iff`:
  non-instance partial order on `selfAdjoint (H →L[𝕜] H)`.
- `StarProjection.logicLe_iff_le`, `StarProjection.isGLB_projInf_logicLe`: equivalence with
  Loewner order on orthogonal projections and infimum coincidence in `S(H)`.
- `ContinuousLinearMap.logicLe_iff_realSpectralPVM_le`: Gudder's spectral characterization
  comparing `realSpectralPVM` on Borel sets not containing `0`.
- `ContinuousLinearMap.exists_strict_logicLe_fin2`,
  `ContinuousLinearMap.exists_loewner_le_and_not_logicLe_fin2`: non-vacuity and separation
  witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Shen Jun, Wu Junde, *Spectral representation of infimum of bounded quantum observables*,
  arXiv:0906.1028 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Polynomial ComplexOrder

namespace ContinuousLinearMap

/-! ### Algebraic Theory and Partial Order for Gudder's Logic Order -/

section AlgebraicOrder

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Gudder's logic order on bounded self-adjoint operators: `LogicLe A B` holds when `A` and `B`
are self-adjoint and there exists a self-adjoint operator `C` with `A * C = 0` and `A + C = B`. -/
def LogicLe (A B : H →L[𝕜] H) : Prop :=
  IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
    ∃ C : H →L[𝕜] H, IsSelfAdjoint C ∧ A * C = 0 ∧ A + C = B

/-- Definitional unfolding of `ContinuousLinearMap.LogicLe`. -/
theorem logicLe_def (A B : H →L[𝕜] H) :
    LogicLe A B =
      (IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
        ∃ C : H →L[𝕜] H, IsSelfAdjoint C ∧ A * C = 0 ∧ A + C = B) := by
  rfl

/-- Characterizing equivalence for `ContinuousLinearMap.LogicLe`. -/
@[grind =]
theorem logicLe_iff {A B : H →L[𝕜] H} :
    LogicLe A B ↔
      IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
        ∃ C : H →L[𝕜] H, IsSelfAdjoint C ∧ A * C = 0 ∧ A + C = B := by
  rfl

/-- Left factor in `LogicLe A B` is self-adjoint. -/
theorem LogicLe.isSelfAdjoint_left {A B : H →L[𝕜] H} (h : LogicLe A B) : IsSelfAdjoint A := h.1

/-- Right factor in `LogicLe A B` is self-adjoint. -/
theorem LogicLe.isSelfAdjoint_right {A B : H →L[𝕜] H} (h : LogicLe A B) : IsSelfAdjoint B := h.2.1

/-- For self-adjoint `A, B`, `LogicLe A B` holds iff `A * (B - A) = 0`. -/
theorem logicLe_iff_mul_sub_eq_zero {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LogicLe A B ↔ A * (B - A) = 0 := by
  refine ⟨fun ⟨_, _, C, _, hAC, hsum⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · have hC : C = B - A := eq_sub_of_add_eq' hsum
    rwa [← hC]
  · exact ⟨hA, hB, B - A, hB.sub hA, hsub, add_sub_cancel A B⟩

/-- For self-adjoint `A, B`, `LogicLe A B` holds iff `A * B = A * A`. -/
theorem logicLe_iff_mul_eq_sq {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LogicLe A B ↔ A * B = A * A := by
  rw [logicLe_iff_mul_sub_eq_zero hA hB, mul_sub, sub_eq_zero]

/-- For self-adjoint `A, B`, `LogicLe A B` holds iff `B * A = A * A`. -/
theorem logicLe_iff_mul_eq_sq_right {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LogicLe A B ↔ B * A = A * A := by
  rw [logicLe_iff_mul_eq_sq hA hB]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [star_mul, hA.star_eq, hB.star_eq] using congrArg star h
  · simpa [star_mul, hA.star_eq, hB.star_eq] using congrArg star h

/-- If `LogicLe A B`, then `A * B = A * A`. -/
theorem LogicLe.mul_eq_sq {A B : H →L[𝕜] H} (h : LogicLe A B) : A * B = A * A :=
  (logicLe_iff_mul_eq_sq h.isSelfAdjoint_left h.isSelfAdjoint_right).mp h

/-- If `LogicLe A B`, then `B * A = A * A`. -/
theorem LogicLe.mul_eq_sq_right {A B : H →L[𝕜] H} (h : LogicLe A B) : B * A = A * A :=
  (logicLe_iff_mul_eq_sq_right h.isSelfAdjoint_left h.isSelfAdjoint_right).mp h

/-- Operators comparable under `LogicLe` commute. -/
theorem LogicLe.commute {A B : H →L[𝕜] H} (h : LogicLe A B) : Commute A B := by
  change A * B = B * A
  rw [h.mul_eq_sq, h.mul_eq_sq_right]

/-- Reflexivity of `LogicLe` on self-adjoint operators. -/
theorem logicLe_refl {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) : LogicLe A A :=
  (logicLe_iff_mul_eq_sq hA hA).mpr rfl

/-- Zero lies below every self-adjoint operator in `LogicLe`. -/
theorem logicLe_zero_left {B : H →L[𝕜] H} (hB : IsSelfAdjoint B) : LogicLe 0 B :=
  (logicLe_iff_mul_eq_sq (IsSelfAdjoint.zero (R := H →L[𝕜] H)) hB).mpr (by simp)

/-- Transitivity of `LogicLe`. -/
theorem LogicLe.trans {A B C : H →L[𝕜] H} (hAB : LogicLe A B) (hBC : LogicLe B C) :
    LogicLe A C := by
  have hA := hAB.isSelfAdjoint_left
  have hB := hAB.isSelfAdjoint_right
  have hC := hBC.isSelfAdjoint_right
  have hA2CB : A * A * (C - B) = 0 := by
    calc A * A * (C - B)
        = (A * B) * (C - B) := by rw [hAB.mul_eq_sq]
      _ = A * (B * (C - B)) := by rw [mul_assoc]
      _ = 0 := by
        rw [(logicLe_iff_mul_sub_eq_zero hB hC).mp hBC, mul_zero]
  have hstar_sq : star (A * (C - B)) * (A * (C - B)) = 0 := by
    calc star (A * (C - B)) * (A * (C - B))
        = (C - B) * (A * A * (C - B)) := by
          rw [star_mul, star_sub, hA.star_eq, hB.star_eq, hC.star_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [hA2CB, mul_zero]
  have hACB : A * (C - B) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self, hstar_sq, norm_zero]))
  have hAC : A * C = A * A := by
    calc A * C = A * B + A * (C - B) := by rw [← mul_add, add_sub_cancel]
      _ = A * A := by rw [hACB, add_zero, hAB.mul_eq_sq]
  exact (logicLe_iff_mul_eq_sq hA hC).mpr hAC

/-- Antisymmetry of `LogicLe`. -/
theorem LogicLe.antisymm {A B : H →L[𝕜] H} (hAB : LogicLe A B) (hBA : LogicLe B A) :
    A = B := by
  have hA := hAB.isSelfAdjoint_left
  have hB := hAB.isSelfAdjoint_right
  have hAA_eq_BB : A * A = B * B := by
    calc A * A = B * A := hAB.mul_eq_sq_right.symm
      _ = B * B := hBA.mul_eq_sq
  have hdiff_sq : (B - A) * (B - A) = 0 := by
    calc (B - A) * (B - A)
        = B * B - B * A - A * B + A * A := by noncomm_ring
      _ = B * B - A * A - A * A + A * A := by
        rw [hAB.mul_eq_sq, hAB.mul_eq_sq_right]
      _ = 0 := by rw [hAA_eq_BB]; abel
  have hstar_sq : star (B - A) * (B - A) = 0 := by
    rwa [(hB.sub hA).star_eq]
  have hzero : B - A = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self, hstar_sq, norm_zero]))
  exact (sub_eq_zero.mp hzero).symm

end AlgebraicOrder

/-- Non-instance partial order on `selfAdjoint (H →L[𝕜] H)` induced by Gudder's logic order. -/
@[instance_reducible]
def gudderPartialOrder (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    PartialOrder (selfAdjoint (H →L[𝕜] H)) where
  le A B := LogicLe (A : H →L[𝕜] H) (B : H →L[𝕜] H)
  lt A B := LogicLe (A : H →L[𝕜] H) (B : H →L[𝕜] H) ∧ ¬ LogicLe (B : H →L[𝕜] H) (A : H →L[𝕜] H)
  le_refl A := logicLe_refl (selfAdjoint.mem_iff.mp A.property)
  le_trans _ _ _ hAB hBC := hAB.trans hBC
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hAB hBA := Subtype.ext (hAB.antisymm hBA)

/-- Characterizing equivalence for the inequality of `ContinuousLinearMap.gudderPartialOrder`. -/
theorem gudderPartialOrder_le_iff {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A B : selfAdjoint (H →L[𝕜] H)) :
    @LE.le _ (gudderPartialOrder 𝕜 H).toLE A B ↔ LogicLe (A : H →L[𝕜] H) (B : H →L[𝕜] H) := by
  rfl

end ContinuousLinearMap

/-! ### Restriction to Orthogonal Projections and Infimum Coincidence -/

namespace StarProjection

section ProjectionOrder

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- On orthogonal projections, Gudder's logic order coincides with the Loewner order. -/
theorem logicLe_iff_le {p q : H →L[𝕜] H} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ContinuousLinearMap.LogicLe p q ↔ p ≤ q := by
  rw [ContinuousLinearMap.logicLe_iff_mul_eq_sq hp.isSelfAdjoint hq.isSelfAdjoint,
    hp.isIdempotentElem.eq, StarProjection.le_iff_mul_eq_left hp hq]

/-- For a nonempty indexed family of orthogonal projections, `projInf p hp` is the greatest lower
bound of `{p i}` among all bounded self-adjoint operators with respect to Gudder's logic order. -/
theorem isGLB_projInf_logicLe {ι : Sort*} [Nonempty ι] (p : ι → (H →L[𝕜] H))
    (hp : ∀ i, IsStarProjection (p i)) :
    (∀ i, ContinuousLinearMap.LogicLe (projInf p hp) (p i)) ∧
      (∀ D : H →L[𝕜] H, IsSelfAdjoint D →
        (∀ i, ContinuousLinearMap.LogicLe D (p i)) →
          ContinuousLinearMap.LogicLe D (projInf p hp)) := by
  refine ⟨fun i ↦ (logicLe_iff_le (isStarProjection_projInf p hp) (hp i)).mpr
    (projInf_le p hp i), fun D hD hDp ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hDi₀ := hDp i₀
  have hpi₀ := hp i₀
  have hpi₀_D2 : (1 - p i₀) * (D * D) = 0 := by
    calc (1 - p i₀) * (D * D)
        = D * D - p i₀ * (D * D) := by rw [sub_mul, one_mul]
      _ = D * D - p i₀ * (p i₀ * D) := by rw [hDi₀.mul_eq_sq_right]
      _ = D * D - (p i₀ * p i₀) * D := by rw [mul_assoc]
      _ = D * D - p i₀ * D := by rw [hpi₀.isIdempotentElem.eq]
      _ = 0 := by rw [hDi₀.mul_eq_sq_right, sub_self]
  have hstar_sq : star (D * (1 - p i₀)) * (D * (1 - p i₀)) = 0 := by
    calc star (D * (1 - p i₀)) * (D * (1 - p i₀))
        = (1 - p i₀) * (D * D) * (1 - p i₀) := by
          rw [star_mul, star_sub, star_one, hD.star_eq, hpi₀.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [hpi₀_D2, zero_mul]
  have hD_sub : D * (1 - p i₀) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (by
    rw [← CStarRing.norm_star_mul_self, hstar_sq, norm_zero]))
  have hD_idem : IsIdempotentElem D := by
    change D * D = D
    calc D * D = D * p i₀ := hDi₀.mul_eq_sq.symm
      _ = D - D * (1 - p i₀) := by rw [mul_sub, mul_one, sub_sub_cancel]
      _ = D := by rw [hD_sub, sub_zero]
  have hD_proj : IsStarProjection D := ⟨hD_idem, hD⟩
  exact (logicLe_iff_le hD_proj (isStarProjection_projInf p hp)).mpr
    (le_projInf p hp hD_proj fun i ↦ (logicLe_iff_le hD_proj (hp i)).mp (hDp i))

end ProjectionOrder

end StarProjection

/-! ### Gudder's Spectral Characterization on Complex Hilbert Spaces -/

namespace ContinuousLinearMap

private lemma integrable_of_continuousOn_Icc (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-R) R)) : Integrable g μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (Integrable.of_bound ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hg.aestronglyMeasurable measurableSet_Icc)) (max M 0) ?_).congr ?_
  · filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]; exact (hM x hx).trans (le_max_left M 0)
    · simp [hx]
  · filter_upwards [ae_iff.mpr hcompl] with x hx; exact Set.indicator_of_mem hx g

private lemma abs_integral_sub_le_of_compl_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R δ : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0) {g h : ℝ → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hbound : ∀ x ∈ Set.Icc (-R) R, |h x - g x| ≤ δ) :
    |∫ x, (g x - h x) ∂μ| ≤ δ * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hg.sub hh).norm (integrable_const δ) ?_).trans_eq (by simp [mul_comm])
  filter_upwards [ae_iff.mpr hcompl] with x hx
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
  exact hbound x hx

private lemma measure_eq_of_integral_pow_eq_of_compl_Icc_eq_zero
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {R : ℝ}
    (h₁ : μ₁ (Set.Icc (-R) R)ᶜ = 0) (h₂ : μ₂ (Set.Icc (-R) R)ᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μ₁ = ∫ x, x ^ n ∂μ₂) : μ₁ = μ₂ := by
  have hpoly : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [Polynomial.eval_add] using
        (integral_add (integrable_of_continuousOn_Icc μ₁ h₁ p.continuous.continuousOn)
          (integrable_of_continuousOn_Icc μ₁ h₁ q.continuous.continuousOn)).trans
          ((congrArg₂ (· + ·) hp hq).trans
            (integral_add (integrable_of_continuousOn_Icc μ₂ h₂ p.continuous.continuousOn)
              (integrable_of_continuousOn_Icc μ₂ h₂ q.continuous.continuousOn)).symm)
    | monomial n a =>
      simp only [Polynomial.eval_monomial, ← smul_eq_mul, integral_smul, hmom n]
  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := μ₁.real Set.univ + μ₂.real Set.univ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f f.continuous.continuousOn δ hδ
  have hf₁ := integrable_of_continuousOn_Icc μ₁ h₁ f.continuous.continuousOn
  have hf₂ := integrable_of_continuousOn_Icc μ₂ h₂ f.continuous.continuousOn
  have hp₁ := integrable_of_continuousOn_Icc μ₁ h₁ p.continuous.continuousOn
  have hp₂ := integrable_of_continuousOn_Icc μ₂ h₂ p.continuous.continuousOn
  have hi₁ : ∫ x, (f x - p.eval x) ∂μ₁ = ∫ x, f x ∂μ₁ - ∫ x, p.eval x ∂μ₁ := integral_sub hf₁ hp₁
  have hi₂ : ∫ x, (f x - p.eval x) ∂μ₂ = ∫ x, f x ∂μ₂ - ∫ x, p.eval x ∂μ₂ := integral_sub hf₂ hp₂
  have hbd₁ := abs_integral_sub_le_of_compl_eq_zero μ₁ h₁ hf₁ hp₁ fun x hx ↦ (hp x hx).le
  have hbd₂ := abs_integral_sub_le_of_compl_eq_zero μ₂ h₂ hf₂ hp₂ fun x hx ↦ (hp x hx).le
  calc |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|
      = |∫ x, (f x - p.eval x) ∂μ₁ - ∫ x, (f x - p.eval x) ∂μ₂| := by
        rw [hi₁, hi₂, hpoly p]; ring_nf
    _ ≤ |∫ x, (f x - p.eval x) ∂μ₁| + |∫ x, (f x - p.eval x) ∂μ₂| := abs_sub _ _
    _ ≤ δ * μ₁.real Set.univ + δ * μ₂.real Set.univ := add_le_add hbd₁ hbd₂
    _ ≤ δ * M := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ ≤ ε := by linarith

section SpectralOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma ae_realIdCutoff_pow_eq (μ : Measure ℝ) {R : ℝ} (hcompl : μ (Set.Icc (-R) R)ᶜ = 0)
    (n : ℕ) : (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) =ᵐ[μ] fun x ↦ (realIdCutoff R ^ n) x := by
  filter_upwards [ae_iff.mpr hcompl] with x hx
  rw [pow_apply, realIdCutoff_apply, Set.indicator_of_mem hx, Complex.ofReal_pow]

private lemma realSpectralPVM_proj_sdiff (P : TauCeti.ProjValMeasure ℝ H) {B₁ B₂ : Set ℝ}
    (hsub : B₁ ⊆ B₂) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    P.proj (B₂ \ B₁) (hB₂.diff hB₁) = P.proj B₂ hB₂ - P.proj B₁ hB₁ := by
  have hsum := P.proj_union hB₁ (hB₂.diff hB₁) disjoint_sdiff_self_right
  rw [P.proj_congr (Set.union_sdiff_cancel hsub) (hB₁.union (hB₂.diff hB₁)) hB₂] at hsum
  exact eq_sub_of_add_eq' hsum.symm

private lemma realSpectralPVM_proj_inter_Icc_norm_eq (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    (A.realSpectralPVM hA).proj (Δ ∩ Set.Icc (-‖A‖) ‖A‖) (hΔ.inter measurableSet_Icc) =
      (A.realSpectralPVM hA).proj Δ hΔ := by
  let P := A.realSpectralPVM hA
  have hIcc : MeasurableSet (Set.Icc (-‖A‖) ‖A‖) := measurableSet_Icc
  have hsplit : Δ = (Δ ∩ Set.Icc (-‖A‖) ‖A‖) ∪ (Δ ∩ (Set.Icc (-‖A‖) ‖A‖)ᶜ) :=
    (Set.inter_union_compl Δ (Set.Icc (-‖A‖) ‖A‖)).symm
  have hdisj : Disjoint (Δ ∩ Set.Icc (-‖A‖) ‖A‖) (Δ ∩ (Set.Icc (-‖A‖) ‖A‖)ᶜ) :=
    (disjoint_compl_right.mono_left Set.inter_subset_right).mono_right Set.inter_subset_right
  have hzero : P.proj (Δ ∩ (Set.Icc (-‖A‖) ‖A‖)ᶜ) (hΔ.inter hIcc.compl) = 0 := by
    have hmul := P.proj_mul_eq_left_of_subset (Set.inter_subset_right)
      (hΔ.inter hIcc.compl) hIcc.compl
    rw [realSpectralPVM_proj_compl_Icc_norm_eq_zero A hA le_rfl, mul_zero] at hmul
    exact hmul.symm
  rw [P.proj_congr hsplit hΔ ((hΔ.inter hIcc).union (hΔ.inter hIcc.compl)),
    P.proj_union (hΔ.inter hIcc) (hΔ.inter hIcc.compl) hdisj, hzero, add_zero]

private lemma inv_sub_mul_realSpectralPVM_proj (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hAB_sub : (B - A) * A = 0) {Δ : Set ℝ} (hΔ : MeasurableSet Δ) (h0 : 0 ∉ Δ) :
    (B - A) * (A.realSpectralPVM hA).proj Δ hΔ = 0 := by
  classical
  let P := A.realSpectralPVM hA
  let R : ℝ := ‖A‖
  let Δ' : Set ℝ := Δ ∩ Set.Icc (-R) R
  have hΔ' : MeasurableSet Δ' := hΔ.inter measurableSet_Icc
  let Δn : ℕ → Set ℝ := fun n ↦ Δ' ∩ {t : ℝ | ((n + 1 : ℝ)⁻¹) ≤ |t|}
  have hΔn : ∀ n, MeasurableSet (Δn n) := fun n ↦
    hΔ'.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hg_meas : ∀ n, Measurable (fun t : ℝ ↦ if t ∈ Δn n then (t : ℂ)⁻¹ else 0) := fun n ↦
    Measurable.ite (hΔn n) Complex.continuous_ofReal.measurable.inv measurable_const
  have hg_bd : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖if t ∈ Δn n then (t : ℂ)⁻¹ else 0‖ ≤ M := by
    intro n
    refine ⟨(n + 1 : ℝ), by positivity, fun t ↦ ?_⟩
    by_cases ht : t ∈ Δn n
    · have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hle : (n + 1 : ℝ)⁻¹ ≤ |t| := ht.2
      simp only [ht, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      simpa [inv_inv] using (inv_anti₀ hpos hle)
    · simp only [ht, ↓reduceIte, norm_zero]
      positivity
  let g : ℕ → TauCeti.BoundedBorelFunction ℝ := fun n ↦
    TauCeti.BoundedBorelFunction.ofFunction
      (fun t : ℝ ↦ if t ∈ Δn n then (t : ℂ)⁻¹ else 0) (hg_meas n) (hg_bd n)
  have hprod : ∀ n, realIdCutoff R * g n =
      TauCeti.BoundedBorelFunction.indicator (Δn n) (hΔn n) 1 := by
    intro n
    ext t
    rw [mul_apply, realIdCutoff_apply,
      TauCeti.BoundedBorelFunction.indicator_apply, FunLike.coe_one]
    dsimp only [g]
    rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
    by_cases ht : t ∈ Δn n
    · have htIcc : t ∈ Set.Icc (-R) R := ht.1.2
      have hpos : (0 : ℝ) < |t| := lt_of_lt_of_le (by positivity) ht.2
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hpos)
      simp only [ht, ↓reduceIte, Set.indicator_of_mem htIcc, Set.indicator_of_mem ht, Pi.one_apply]
      exact mul_inv_cancel₀ ht0
    · simp [ht]
  have hstep : ∀ n, (B - A) * P.proj (Δn n) (hΔn n) = 0 := fun n ↦ by
    have hPeq : A * P.integral (g n) = P.proj (Δn n) (hΔn n) := by
      calc A * P.integral (g n)
          = P.integral (realIdCutoff R) * P.integral (g n) := by
            rw [integral_realSpectralPVM_realIdCutoff A hA le_rfl]
        _ = P.integral (realIdCutoff R * g n) := (map_mul P.integral _ _).symm
        _ = P.integral (TauCeti.BoundedBorelFunction.indicator (Δn n) (hΔn n) 1) := by
            rw [hprod n]
        _ = P.proj (Δn n) (hΔn n) := P.integral_indicator (hΔn n)
    calc (B - A) * P.proj (Δn n) (hΔn n)
        = (B - A) * (A * P.integral (g n)) := by rw [hPeq]
      _ = ((B - A) * A) * P.integral (g n) := by rw [mul_assoc]
      _ = 0 := by rw [hAB_sub, zero_mul]
  ext x
  rw [_root_.zero_apply, _root_.mul_apply_eq_comp,
    ← realSpectralPVM_proj_inter_Icc_norm_eq A hA Δ hΔ]
  have hlim : Filter.Tendsto (fun n ↦ P.proj (Δn n) (hΔn n) x) Filter.atTop
      (𝓝 (P.proj Δ' hΔ' x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖P.proj (Δn n) (hΔn n) x - P.proj Δ' hΔ' x‖ ^ 2 =
        ((P.diag x) (Δ' \ Δn n)).toReal := fun n ↦ by
      rw [norm_sub_rev, ← _root_.sub_apply,
        ← realSpectralPVM_proj_sdiff P Set.inter_subset_left (hΔn n) hΔ',
        P.norm_sq_proj_apply]
    have hanti : Antitone (fun n ↦ Δ' \ Δn n) := fun m n hmn ↦ by
      refine Set.sdiff_subset_sdiff_right fun t ht ↦ ⟨ht.1, ?_⟩
      have htm : ((m + 1 : ℝ)⁻¹) ≤ |t| := ht.2
      have hnm : ((n + 1 : ℝ)⁻¹) ≤ ((m + 1 : ℝ)⁻¹) :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact hnm.trans htm
    have hinter : (⋂ n, Δ' \ Δn n) = ∅ := by
      ext t
      simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨ht, _⟩ := h 0
      have hne0 : t ≠ 0 := fun htz ↦ h0 (htz ▸ ht.1)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne0)
      have hmem : t ∈ Δn n := ⟨ht, by simpa only [one_div, Set.mem_ofPred_eq] using hn.le⟩
      exact (h n).2 hmem
    have hmeas_tend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hΔ'.diff (hΔn n)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (P.diag x) _⟩
    rw [hinter, measure_empty] at hmeas_tend
    have hsq_tend : Filter.Tendsto
        (fun n ↦ ‖P.proj (Δn n) (hΔn n) x - P.proj Δ' hΔ' x‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      have hfun : (fun n ↦ ‖P.proj (Δn n) (hΔn n) x - P.proj Δ' hΔ' x‖ ^ 2) =
          fun n ↦ ((P.diag x) (Δ' \ Δn n)).toReal := funext hnorm_eq
      rw [hfun]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_tend
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hconst0 : (fun n ↦ (B - A) (P.proj (Δn n) (hΔn n) x)) = fun _ ↦ (0 : H) :=
    funext fun n ↦ by
      have hn := ContinuousLinearMap.ext_iff.mp (hstep n) x
      simpa only [_root_.mul_apply_eq_comp, _root_.zero_apply] using hn
  have hlim_BA := ((B - A).continuous.tendsto (P.proj Δ' hΔ' x)).comp hlim
  rw [Function.comp_def] at hlim_BA
  simp only [hconst0] at hlim_BA
  exact tendsto_nhds_unique hlim_BA tendsto_const_nhds

private lemma realSpectralPVM_mul_singleton_zero (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    A * (A.realSpectralPVM hA).proj {0} (measurableSet_singleton 0) = 0 := by
  let P := A.realSpectralPVM hA
  let R : ℝ := ‖A‖
  have hprod : realIdCutoff R *
      TauCeti.BoundedBorelFunction.indicator ({0} : Set ℝ) (measurableSet_singleton 0) 1 = 0 := by
    ext t
    rw [mul_apply, realIdCutoff_apply,
      TauCeti.BoundedBorelFunction.indicator_apply, FunLike.coe_one, zero_apply]
    by_cases ht : t = 0
    · subst ht; simp
    · simp [ht]
  calc A * P.proj {0} (measurableSet_singleton 0)
      = P.integral (realIdCutoff R) *
          P.integral
            (TauCeti.BoundedBorelFunction.indicator {0} (measurableSet_singleton 0) 1) := by
        rw [integral_realSpectralPVM_realIdCutoff A hA le_rfl,
          P.integral_indicator (measurableSet_singleton 0)]
    _ = P.integral (realIdCutoff R *
          TauCeti.BoundedBorelFunction.indicator {0} (measurableSet_singleton 0) 1) :=
        (map_mul P.integral _ _).symm
    _ = 0 := by rw [hprod, map_zero]

private lemma realSpectralPVM_commute_proj (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (Δ : Set ℝ) (hΔ : MeasurableSet Δ) :
    Commute A ((A.realSpectralPVM hA).proj Δ hΔ) := by
  let P := A.realSpectralPVM hA
  change A * P.proj Δ hΔ = P.proj Δ hΔ * A
  rw [← integral_realSpectralPVM_realIdCutoff A hA le_rfl, ← P.integral_indicator hΔ,
    ← map_mul, ← map_mul, mul_comm]

/-- **Gudder's Spectral Theorem** (Gudder 2006): for bounded self-adjoint operators `A, B` on a
complex Hilbert space, `LogicLe A B` holds if and only if `(A.realSpectralPVM hA).proj Δ ≤
(B.realSpectralPVM hB).proj Δ` for every Borel set `Δ ⊆ ℝ` with `0 ∉ Δ`. -/
theorem logicLe_iff_realSpectralPVM_le (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LogicLe A B ↔
      ∀ (Δ : Set ℝ) (hΔ : MeasurableSet Δ), 0 ∉ Δ →
        (A.realSpectralPVM hA).proj Δ hΔ ≤ (B.realSpectralPVM hB).proj Δ hΔ := by
  let Pₐ := A.realSpectralPVM hA
  let Pᵦ := B.realSpectralPVM hB
  refine ⟨fun hAB Δ hΔ h0 ↦ ?_, fun hP ↦ ?_⟩
  · have hAB_sub : (B - A) * A = 0 := by
      rw [sub_mul, hAB.mul_eq_sq_right, sub_self]
    have hBA_proj : (B - A) * Pₐ.proj Δ hΔ = 0 :=
      inv_sub_mul_realSpectralPVM_proj A B hA hAB_sub hΔ h0
    rw [StarProjection.le_iff_range_le (Pₐ.isStarProjection_proj Δ hΔ)
      (Pᵦ.isStarProjection_proj Δ hΔ)]
    intro x hx
    rw [Pₐ.mem_range_proj_iff hΔ] at hx
    rw [Pᵦ.mem_range_proj_iff hΔ, Pᵦ.proj_apply_eq_self_iff_diag_compl_eq_zero hΔ]
    have hcomm : Commute A (Pₐ.proj Δ hΔ) := realSpectralPVM_commute_proj A hA Δ hΔ
    have hfix_pow : ∀ k : ℕ, Pₐ.proj Δ hΔ ((A ^ k) x) = (A ^ k) x := fun k ↦ by
      calc Pₐ.proj Δ hΔ ((A ^ k) x)
          = (Pₐ.proj Δ hΔ * A ^ k) x := rfl
        _ = (A ^ k * Pₐ.proj Δ hΔ) x := by rw [(hcomm.symm.pow_right k).eq]
        _ = (A ^ k) (Pₐ.proj Δ hΔ x) := rfl
        _ = (A ^ k) x := by rw [hx]
    have hBA_eq : ∀ y : H, Pₐ.proj Δ hΔ y = y → B y = A y := fun y hy ↦ by
      have h0y := ContinuousLinearMap.ext_iff.mp hBA_proj y
      rw [_root_.mul_apply_eq_comp, _root_.zero_apply, hy, _root_.sub_apply] at h0y
      exact sub_eq_zero.mp h0y
    have hpow_eq : ∀ k : ℕ, (B ^ k) x = (A ^ k) x := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, ih, hBA_eq _ (hfix_pow k),
          ← _root_.mul_apply_eq_comp, ← pow_succ']
    let R : ℝ := max ‖A‖ ‖B‖
    have hRA : ‖A‖ ≤ R := le_max_left _ _
    have hRB : ‖B‖ ≤ R := le_max_right _ _
    have hmom : ∀ k : ℕ, ∫ t, t ^ k ∂(Pᵦ.diag x) = ∫ t, t ^ k ∂(Pₐ.diag x) := fun k ↦ by
      have hCeq : ∫ t, ((t ^ k : ℝ) : ℂ) ∂(Pᵦ.diag x) =
          ∫ t, ((t ^ k : ℝ) : ℂ) ∂(Pₐ.diag x) := by
        rw [MeasureTheory.integral_congr_ae
            (ae_realIdCutoff_pow_eq (Pᵦ.diag x) (realSpectralPVM_proj_compl_Icc_norm_eq_zero B hB
              hRB |> fun h ↦ by
              have hi := Pᵦ.inner_proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl x
              rw [h, zero_apply, inner_zero_right] at hi
              exact (ENNReal.toReal_eq_zero_iff _).mp (by exact_mod_cast hi.symm)
                |>.resolve_right (measure_ne_top _ _)) k),
          MeasureTheory.integral_congr_ae
            (ae_realIdCutoff_pow_eq (Pₐ.diag x) (by
              have h := realSpectralPVM_proj_compl_Icc_norm_eq_zero A hA hRA
              have hi := Pₐ.inner_proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl x
              rw [h, zero_apply, inner_zero_right] at hi
              exact (ENNReal.toReal_eq_zero_iff _).mp (by exact_mod_cast hi.symm)
                |>.resolve_right (measure_ne_top _ _)) k),
          Pᵦ.integral_diag_eq_inner_integral, Pₐ.integral_diag_eq_inner_integral,
          map_pow, map_pow, integral_realSpectralPVM_realIdCutoff B hB hRB,
          integral_realSpectralPVM_realIdCutoff A hA hRA, hpow_eq k]
      simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hCeq
    have hdiag_eq : Pᵦ.diag x = Pₐ.diag x :=
      measure_eq_of_integral_pow_eq_of_compl_Icc_eq_zero (Pᵦ.diag x) (Pₐ.diag x)
        (by
          have h := realSpectralPVM_proj_compl_Icc_norm_eq_zero B hB hRB
          have hi := Pᵦ.inner_proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl x
          rw [h, zero_apply, inner_zero_right] at hi
          exact (ENNReal.toReal_eq_zero_iff _).mp (by exact_mod_cast hi.symm)
            |>.resolve_right (measure_ne_top _ _))
        (by
          have h := realSpectralPVM_proj_compl_Icc_norm_eq_zero A hA hRA
          have hi := Pₐ.inner_proj (Set.Icc (-R) R)ᶜ measurableSet_Icc.compl x
          rw [h, zero_apply, inner_zero_right] at hi
          exact (ENNReal.toReal_eq_zero_iff _).mp (by exact_mod_cast hi.symm)
            |>.resolve_right (measure_ne_top _ _))
        hmom
    rw [hdiag_eq]
    exact (Pₐ.proj_apply_eq_self_iff_diag_compl_eq_zero hΔ x).mp hx
  · let E : Set ℝ := ({0} : Set ℝ)ᶜ
    have hE : MeasurableSet E := (measurableSet_singleton 0).compl
    have hproj_eq : ∀ (F : Set ℝ) (hF : MeasurableSet F),
        Pᵦ.proj F hF * Pₐ.proj E hE = Pₐ.proj F hF * Pₐ.proj E hE := fun F hF ↦ by
      have h0EF : 0 ∉ E ∩ F := fun h ↦ h.1 rfl
      have h0EdF : 0 ∉ E \ F := fun h ↦ h.1 rfl
      have h1 : Pᵦ.proj (E ∩ F) (hE.inter hF) * Pₐ.proj (E ∩ F) (hE.inter hF) =
          Pₐ.proj (E ∩ F) (hE.inter hF) :=
        (StarProjection.le_iff_mul_eq_right (Pₐ.isStarProjection_proj _ _)
          (Pᵦ.isStarProjection_proj _ _)).mp (hP (E ∩ F) (hE.inter hF) h0EF)
      have h2 : Pᵦ.proj (E \ F) (hE.diff hF) * Pₐ.proj (E \ F) (hE.diff hF) =
          Pₐ.proj (E \ F) (hE.diff hF) :=
        (StarProjection.le_iff_mul_eq_right (Pₐ.isStarProjection_proj _ _)
          (Pᵦ.isStarProjection_proj _ _)).mp (hP (E \ F) (hE.diff hF) h0EdF)
      have hFE : Pₐ.proj E hE =
          Pₐ.proj (E ∩ F) (hE.inter hF) + Pₐ.proj (E \ F) (hE.diff hF) := by
        rw [← Pₐ.proj_union (hE.inter hF) (hE.diff hF)
          (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)]
        exact Pₐ.proj_congr (Set.inter_union_sdiff E F).symm hE ((hE.inter hF).union (hE.diff hF))
      have hleft1 : Pᵦ.proj F hF * Pₐ.proj (E ∩ F) (hE.inter hF) =
          Pₐ.proj (E ∩ F) (hE.inter hF) := by
        calc Pᵦ.proj F hF * Pₐ.proj (E ∩ F) (hE.inter hF)
            = Pᵦ.proj F hF * (Pᵦ.proj (E ∩ F) (hE.inter hF) *
                Pₐ.proj (E ∩ F) (hE.inter hF)) := by rw [h1]
          _ = (Pᵦ.proj F hF * Pᵦ.proj (E ∩ F) (hE.inter hF)) *
                Pₐ.proj (E ∩ F) (hE.inter hF) := by rw [← mul_assoc]
          _ = Pᵦ.proj (E ∩ F) (hE.inter hF) * Pₐ.proj (E ∩ F) (hE.inter hF) := by
              rw [Pᵦ.proj_mul_eq_right_of_subset Set.inter_subset_right (hE.inter hF) hF]
          _ = Pₐ.proj (E ∩ F) (hE.inter hF) := h1
      have hleft2 : Pᵦ.proj F hF * Pₐ.proj (E \ F) (hE.diff hF) = 0 := by
        have hdisj : Disjoint F (E \ F) := disjoint_sdiff_self_right
        calc Pᵦ.proj F hF * Pₐ.proj (E \ F) (hE.diff hF)
            = Pᵦ.proj F hF * (Pᵦ.proj (E \ F) (hE.diff hF) *
                Pₐ.proj (E \ F) (hE.diff hF)) := by rw [h2]
          _ = (Pᵦ.proj F hF * Pᵦ.proj (E \ F) (hE.diff hF)) *
                Pₐ.proj (E \ F) (hE.diff hF) := by rw [← mul_assoc]
          _ = 0 := by
              rw [Pᵦ.proj_mul_eq_zero_of_disjoint hF (hE.diff hF) hdisj, zero_mul]
      calc Pᵦ.proj F hF * Pₐ.proj E hE
          = Pᵦ.proj F hF * Pₐ.proj (E ∩ F) (hE.inter hF) +
              Pᵦ.proj F hF * Pₐ.proj (E \ F) (hE.diff hF) := by rw [hFE, mul_add]
        _ = Pₐ.proj (E ∩ F) (hE.inter hF) := by rw [hleft1, hleft2, add_zero]
        _ = Pₐ.proj (F ∩ E) (hF.inter hE) := Pₐ.proj_congr (Set.inter_comm E F) _ _
        _ = Pₐ.proj F hF * Pₐ.proj E hE := (Pₐ.proj_inter F E hF hE).symm
    have hint_eq : ∀ (x : H) (f : TauCeti.BoundedBorelFunction ℝ),
        Pᵦ.integral f (Pₐ.proj E hE x) = Pₐ.integral f (Pₐ.proj E hE x) := by
      intro x f
      let y := Pₐ.proj E hE x
      have hcontB : Continuous (fun g : TauCeti.BoundedBorelFunction ℝ ↦ Pᵦ.integral g y) :=
        (ContinuousLinearMap.apply ℂ H y).continuous.comp Pᵦ.continuous_integral
      have hcontA : Continuous (fun g : TauCeti.BoundedBorelFunction ℝ ↦ Pₐ.integral g y) :=
        (ContinuousLinearMap.apply ℂ H y).continuous.comp Pₐ.continuous_integral
      have hsimp : ∀ s : MeasureTheory.SimpleFunc ℝ ℂ,
          Pᵦ.integral (TauCeti.BoundedBorelFunction.ofSimpleFunc s) y =
            Pₐ.integral (TauCeti.BoundedBorelFunction.ofSimpleFunc s) y := by
        intro s
        rw [Pᵦ.integral_ofSimpleFunc, Pₐ.integral_ofSimpleFunc, sum_apply, sum_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_apply, smul_apply]
        congr 1
        have hp := ContinuousLinearMap.ext_iff.mp
          (hproj_eq (s ⁻¹' {c}) (s.measurableSet_fiber c)) x
        simpa only [y, _root_.mul_apply_eq_comp] using hp
      exact congrFun
        (TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.equalizer hcontB hcontA
          (funext hsimp)) f
    let R : ℝ := max ‖A‖ ‖B‖
    have hRA : ‖A‖ ≤ R := le_max_left _ _
    have hRB : ‖B‖ ≤ R := le_max_right _ _
    have hBE_eq : B * Pₐ.proj E hE = A * Pₐ.proj E hE := by
      ext x
      have h := hint_eq x (realIdCutoff R)
      rwa [integral_realSpectralPVM_realIdCutoff B hB hRB,
        integral_realSpectralPVM_realIdCutoff A hA hRA] at h
    have hEA : Pₐ.proj E hE * A = A := by
      have hsum : Pₐ.proj E hE + Pₐ.proj {0} (measurableSet_singleton 0) =
          ContinuousLinearMap.id ℂ H := by
        rw [Pₐ.proj_compl {0} (measurableSet_singleton 0), sub_add_cancel]
      have hA0 : Pₐ.proj {0} (measurableSet_singleton 0) * A = 0 := by
        have hA0_star := congrArg star (realSpectralPVM_mul_singleton_zero A hA)
        rw [star_mul, star_zero, hA.star_eq,
          (Pₐ.isSelfAdjoint_proj {0} (measurableSet_singleton 0)).star_eq] at hA0_star
        exact hA0_star
      calc Pₐ.proj E hE * A
          = (Pₐ.proj E hE + Pₐ.proj {0} (measurableSet_singleton 0)) * A := by
            rw [add_mul, hA0, add_zero]
        _ = ContinuousLinearMap.id ℂ H * A := by rw [hsum]
        _ = A := one_mul A
    have hAE : A * Pₐ.proj E hE = A := by
      calc A * Pₐ.proj E hE
          = Pₐ.proj E hE * A := (realSpectralPVM_commute_proj A hA E hE).eq
        _ = A := hEA
    have hBA : B * A = A * A := by
      calc B * A = B * (Pₐ.proj E hE * A) := by rw [hEA]
        _ = (B * Pₐ.proj E hE) * A := by rw [mul_assoc]
        _ = (A * Pₐ.proj E hE) * A := by rw [hBE_eq]
        _ = A * A := by rw [hAE]
    exact (logicLe_iff_mul_eq_sq_right hA hB).mpr hBA

end SpectralOrder

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private noncomputable def diagFin2 (a b : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (a : ℂ) • InnerProductSpace.rankOne ℂ
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)) +
    (b : ℂ) • InnerProductSpace.rankOne ℂ
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))

private lemma diagFin2_apply (a b : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagFin2 a b x = WithLp.toLp 2 ![(a : ℂ) * x 0, (b : ℂ) * x 1] := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx₀ : ⟪e₀, x⟫_ℂ = x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hx₁ : ⟪e₁, x⟫_ℂ = x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  ext i
  fin_cases i
  · simp [diagFin2, e₀, e₁, InnerProductSpace.rankOne_apply, hx₀, hx₁]
  · simp [diagFin2, e₀, e₁, InnerProductSpace.rankOne_apply, hx₀, hx₁]

private lemma isSelfAdjoint_diagFin2 (a b : ℝ) : IsSelfAdjoint (diagFin2 a b) := by
  have ha : IsSelfAdjoint ((a : ℂ) • InnerProductSpace.rankOne ℂ
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2))) := by
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint.star_eq]
  have hb : IsSelfAdjoint ((b : ℂ) • InnerProductSpace.rankOne ℂ
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℂ (Fin 2))) := by
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint.star_eq]
  exact ha.add hb

private lemma diagFin2_isPositive_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagFin2 a b).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_diagFin2 a b, fun x ↦ ?_⟩
  rw [diagFin2_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hterm : ∀ (c : ℝ) (z : ℂ), ⟪(c : ℂ) * z, z⟫_ℂ = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := fun c z ↦ by
    rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [hterm a (x.ofLp 0), hterm b (x.ofLp 1), ← Complex.ofReal_add,
    Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity, rfl⟩

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: there exist distinct nonzero bounded
self-adjoint operators `A, B` with `LogicLe A B` and `A ≠ B`. -/
theorem exists_strict_logicLe_fin2 :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ A ≠ B ∧ LogicLe A B := by
  let A := diagFin2 1 0
  let B := diagFin2 1 2
  have hA := isSelfAdjoint_diagFin2 1 0
  have hB := isSelfAdjoint_diagFin2 1 2
  have hA0 : A ≠ 0 := fun h ↦ by
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (WithLp.toLp 2 ![1, 0])) 0) h
    simp [A, diagFin2_apply] at hv
  have hAB : A ≠ B := fun h ↦ by
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (WithLp.toLp 2 ![0, 1])) 1) h
    simp [A, B, diagFin2_apply] at hv
  have hle : LogicLe A B := by
    rw [logicLe_iff_mul_eq_sq hA hB]
    ext x i
    change (A (B x)) i = (A (A x)) i
    simp only [A, B, diagFin2_apply]
    fin_cases i <;> simp
  exact ⟨A, B, hA0, hAB, hle⟩

/-- Separation witness on `EuclideanSpace ℂ (Fin 2)`: the Loewner numerical order `A ≤ B` does
not imply Gudder's logic order `LogicLe A B`. -/
theorem exists_loewner_le_and_not_logicLe_fin2 :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ≤ B ∧ ¬ LogicLe A B := by
  let A := diagFin2 1 1
  let B := diagFin2 1 2
  have hA := isSelfAdjoint_diagFin2 1 1
  have hB := isSelfAdjoint_diagFin2 1 2
  have hle : A ≤ B := by
    rw [ContinuousLinearMap.le_def]
    have hdiff : B - A = diagFin2 0 1 := by
      ext x i
      simp only [sub_apply, A, B, diagFin2_apply, PiLp.sub_apply]
      fin_cases i
      · simp
      · simp; ring
    rw [hdiff]
    exact diagFin2_isPositive_of_nonneg le_rfl zero_le_one
  have hnle : ¬ LogicLe A B := by
    intro h
    have hsq := h.mul_eq_sq
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (WithLp.toLp 2 ![0, 1])) 1) hsq
    change (A (B (WithLp.toLp 2 ![0, 1]))) 1 = (A (A (WithLp.toLp 2 ![0, 1]))) 1 at hv
    simp only [A, B, diagFin2_apply] at hv
    norm_num at hv
  exact ⟨A, B, hA, hB, hle, hnle⟩

end Witnesses

end ContinuousLinearMap

end
