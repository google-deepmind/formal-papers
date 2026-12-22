module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.Concentration.Cantelli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Block-Martingale Small-Ball Condition, Paley–Zygmund Bound, and Gram Matrix Lower Bound

This module formalizes the block-martingale small-ball (BMSB) excitation condition of Simchowitz,
Mania, Tu, Jordan, and Recht (2018) for adapted Euclidean-valued discrete-time stochastic
processes, together with the fourth-moment Paley–Zygmund small-ball inequality (Petrov, 2007),
volumetric covering numbers of spectrally dominated ellipsoids, block multiplicative Chernoff
concentration, and high-probability Loewner lower bounds for empirical Gram matrices.

## Main declarations

- `ProbabilityTheory.IsBlockMartingaleSmallBall`: the $(k, \Gamma_{\mathrm{sb}}, p)$-BMSB
  condition for a `StronglyAdapted` sequence $y : \mathbb{N} \to \Omega \to \mathbb{R}^d$, with
  `isBlockMartingaleSmallBall_def`, `isBlockMartingaleSmallBall_iff`, `.k_pos`, `.posDef`,
  `.p_pos`, `.p_lt_one`, `.stronglyAdapted`, and `.smallBall_ae`.
- `ProbabilityTheory.paleyZygmund_abs_gt_sqrt_le` and
  `ProbabilityTheory.paleyZygmund_abs_ge_sqrt_le`: fourth-moment Paley–Zygmund small-ball bounds.
- `ProbabilityTheory.exists_finset_isCover_ellipsoid_card_le` and
  `ProbabilityTheory.exists_finset_ellipsoid_net`: volumetric ellipsoid covering numbers and
  whitened sphere nets of size at most
  $\sqrt{\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1})}(1 + 2/\varepsilon)^d$.
- `ProbabilityTheory.IsBlockMartingaleSmallBall.measureReal_blockSum_le_quarter_le_exp`,
  `ProbabilityTheory.IsBlockMartingaleSmallBall.measureReal_gram_not_le_le`, and
  `ProbabilityTheory.IsBlockMartingaleSmallBall.gram_ge_smul_le`: block multiplicative Chernoff
  tail bound and empirical Gram matrix Loewner lower bounds over `Finset.Ico t₀ (t₀ + T)`.
- `ProbabilityTheory.exists_nontrivial_isBlockMartingaleSmallBall`: nontrivial Rademacher witness.

## References

* Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li, *Finite Sample Identification of
  Analytic Nonlinear Systems*, arXiv:2608.29908 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Block-Martingale Small-Ball Condition -/

section BMSBDefinition

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}

/-- A discrete-time process $y : \mathbb{N} \to \Omega \to \mathbb{R}^d$ satisfies the
$(k, \Gamma_{\mathrm{sb}}, p)$-**block-martingale small-ball** (BMSB) condition with respect to a
filtration $\mathcal{F}$ and measure $\mu$ if $k > 0$, $\Gamma_{\mathrm{sb}} \succ 0$,
$p \in (0, 1)$, $y$ is strongly adapted to $\mathcal{F}$, and for every $t \in \mathbb{N}$ and
unit vector $v \in \mathbb{R}^d$ ($\|v\|_2 = 1$), the average conditional small-ball probability
across the next $k$ steps is at least $p$ $\mu$-almost everywhere. -/
def IsBlockMartingaleSmallBall
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (k : ℕ) (Γsb : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) : Prop :=
  0 < k ∧ Γsb.PosDef ∧ 0 < p ∧ p < 1 ∧ StronglyAdapted ℱ y ∧
    ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
      ∀ᵐ ω ∂μ, p ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        (μ[Set.indicator
            {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t + i) ω'⟫_ℝ|}
            (fun _ ↦ (1 : ℝ)) | ℱ t]) ω

/-- Definitional unfolding of `ProbabilityTheory.IsBlockMartingaleSmallBall`. -/
theorem isBlockMartingaleSmallBall_def
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (k : ℕ) (Γsb : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    IsBlockMartingaleSmallBall y ℱ μ k Γsb p =
      (0 < k ∧ Γsb.PosDef ∧ 0 < p ∧ p < 1 ∧ StronglyAdapted ℱ y ∧
        ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
          ∀ᵐ ω ∂μ, p ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
            (μ[Set.indicator
                {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t + i) ω'⟫_ℝ|}
                (fun _ ↦ (1 : ℝ)) | ℱ t]) ω) := by rfl

section Projections

variable {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
  {k : ℕ} {Γsb : Matrix (Fin d) (Fin d) ℝ} {p : ℝ}

/-- Logical equivalence unfolding `ProbabilityTheory.IsBlockMartingaleSmallBall`. -/
@[simp, grind =]
theorem isBlockMartingaleSmallBall_iff :
    IsBlockMartingaleSmallBall y ℱ μ k Γsb p ↔
      0 < k ∧ Γsb.PosDef ∧ 0 < p ∧ p < 1 ∧ StronglyAdapted ℱ y ∧
        ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
          ∀ᵐ ω ∂μ, p ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
            (μ[Set.indicator
                {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t + i) ω'⟫_ℝ|}
                (fun _ ↦ (1 : ℝ)) | ℱ t]) ω := by rfl

/-- The block length $k$ of a BMSB process is strictly positive. -/
theorem IsBlockMartingaleSmallBall.k_pos (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) :
    0 < k := h.1

/-- The excitation matrix $\Gamma_{\mathrm{sb}}$ of a BMSB process is positive definite. -/
theorem IsBlockMartingaleSmallBall.posDef (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) :
    Γsb.PosDef := h.2.1

/-- The small-ball probability parameter $p$ of a BMSB process is strictly positive. -/
theorem IsBlockMartingaleSmallBall.p_pos (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) :
    0 < p := h.2.2.1

/-- The small-ball probability parameter $p$ of a BMSB process is strictly less than $1$. -/
theorem IsBlockMartingaleSmallBall.p_lt_one (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) :
    p < 1 := h.2.2.2.1

/-- A BMSB process is strongly adapted to its filtration. -/
theorem IsBlockMartingaleSmallBall.stronglyAdapted
    (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) : StronglyAdapted ℱ y := h.2.2.2.2.1

/-- Directional block conditional small-ball lower bound for any unit vector $v$. -/
theorem IsBlockMartingaleSmallBall.smallBall_ae (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p)
    (t : ℕ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∀ᵐ ω ∂μ, p ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
      (μ[Set.indicator
          {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t + i) ω'⟫_ℝ|}
          (fun _ ↦ (1 : ℝ)) | ℱ t]) ω := h.2.2.2.2.2 t v hv

end Projections

end BMSBDefinition

/-! ### 2. Paley–Zygmund Fourth-Moment Small-Ball Inequality -/

section PaleyZygmund

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Fourth-moment Paley–Zygmund small-ball inequality (strict threshold)**: for $X \in L^4(\mu)$
on a probability space with $\mathbb{E}[X^2] > 0$ and $r \in [0, 1)$,
`((1 - r^2)^2 * (E[X^2])^2) / E[X^4] ≤ μ.real {ω | r * √(E[X^2]) < |X ω|}`. -/
theorem paleyZygmund_abs_gt_sqrt_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hX2 : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (1 - r ^ 2) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / (∫ ω, X ω ^ 4 ∂μ) ≤
      μ.real {ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < |X ω|} := by
  have hY : MemLp (fun ω ↦ X ω ^ 2) 2 μ := by
    have hnorm := hX.norm_rpow_div (q := (2 : ℝ≥0∞)) (by simp) (by simp)
    rw [show (4 : ℝ≥0∞) / (2 : ℝ≥0∞) = 2 from by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      exact ENNReal.mul_div_cancel_right (by simp) (by simp)] at hnorm
    exact hnorm.congr_norm (hX.aestronglyMeasurable.pow 2)
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hpz := (paley_zygmund_ratio_le_cantelli_ratio hY hX2 (sq_nonneg r) hr2_lt).trans
    (cantelli_paley_zygmund_gt hY hX2 hr2_lt)
  have hpow : (∫ ω, (X ω ^ 2) ^ 2 ∂μ) = ∫ ω, X ω ^ 4 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  have hset : {ω | r ^ 2 * (∫ ω', X ω' ^ 2 ∂μ) < X ω ^ 2} =
      {ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < |X ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hsq : (r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ)) ^ 2 = r ^ 2 * (∫ ω', X ω' ^ 2 ∂μ) := by
      rw [mul_pow, Real.sq_sqrt hX2.le]
    rw [← hsq, ← sq_abs (X ω)]
    exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h,
      fun h ↦ pow_lt_pow_left₀ h (mul_nonneg hr0 (Real.sqrt_nonneg _)) (by decide)⟩
  simpa only [hpow, hset] using hpz

/-- **Fourth-moment Paley–Zygmund small-ball inequality (weak threshold)**: for $X \in L^4(\mu)$
on a probability space with $\mathbb{E}[X^2] > 0$ and $r \in [0, 1)$,
`((1 - r^2)^2 * (E[X^2])^2) / E[X^4] ≤ μ.real {ω | r * √(E[X^2]) ≤ |X ω|}`. -/
theorem paleyZygmund_abs_ge_sqrt_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hX2 : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (1 - r ^ 2) ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ^ 2 / (∫ ω, X ω ^ 4 ∂μ) ≤
      μ.real {ω | r * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) ≤ |X ω|} :=
  (paleyZygmund_abs_gt_sqrt_le hX hr0 hr1 hX2).trans
    (measureReal_mono fun _ (hω : r * Real.sqrt _ < |X _|) ↦ le_of_lt hω)

end PaleyZygmund

/-! ### 3. Volumetric Covering Bound for Spectrally Dominated Ellipsoids -/

section EllipsoidCovering

open scoped Matrix.Norms.L2Operator

private lemma posDef_cfc_sqrt_real {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ((CFC.sqrt_nonneg A).posSemidef).posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos : (0 : ℝ) < A.det := hA.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl (0 : ℝ) hpos

private lemma inv_sqrt_mul_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_real hA).det_pos.ne')

private lemma sqrt_mul_inv_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_real hA).det_pos.ne')

private lemma conjTranspose_sqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt A)ᴴ = CFC.sqrt A := ((CFC.sqrt_nonneg A).posSemidef).isHermitian.eq

private lemma conjTranspose_inv_sqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt A)⁻¹ᴴ = (CFC.sqrt A)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_sqrt]

private lemma toEuclideanLin_mul_apply_real {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.toEuclideanLin (Q.toEuclideanLin x) = (P * Q).toEuclideanLin x := by
  simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_le_inner_of_le {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hab : A ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have h : 0 ≤ ⟪x, (B - A).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa using (Matrix.le_iff.mp hab).re_dotProduct_nonneg x.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith

private lemma norm_whitened_inv_le {d : ℕ} {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ}
    (hΓsb : Γsb.PosDef) (hLe : (Γbar - Γsb).PosSemidef) (y : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt Γsb * (CFC.sqrt Γbar)⁻¹).toEuclideanLin y‖ ≤ ‖y‖ := by
  have hΓbar : Γbar.PosDef := by simpa only [add_sub_cancel] using hΓsb.add_posSemidef hLe
  set R := CFC.sqrt Γsb; set Rb := CFC.sqrt Γbar
  have hRb_sa : IsSelfAdjoint Rb⁻¹ := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]; exact conjTranspose_inv_sqrt Γbar
  have hconj : Rb⁻¹ * Γsb * Rb⁻¹ ≤ 1 := by
    have h2 := hRb_sa.conjugate_le_conjugate (Matrix.le_iff.mpr hLe)
    have hsq : Rb * Rb = Γbar := CFC.sqrt_mul_sqrt_self Γbar hΓbar.posSemidef.nonneg
    have h3 : Rb⁻¹ * Γbar * Rb⁻¹ = 1 := by
      calc Rb⁻¹ * Γbar * Rb⁻¹ = (Rb⁻¹ * Rb) * (Rb * Rb⁻¹) := by
            rw [← hsq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_sqrt_mul_sqrt hΓbar, sqrt_mul_inv_sqrt hΓbar, Matrix.mul_one]
    rwa [h3] at h2
  have hprod : (R * Rb⁻¹)ᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * (R * Rb⁻¹) =
      Rb⁻¹ * Γsb * Rb⁻¹ := by
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, conjTranspose_inv_sqrt, conjTranspose_sqrt,
      Matrix.mul_assoc Rb⁻¹ R (R * Rb⁻¹), ← Matrix.mul_assoc R R Rb⁻¹,
      CFC.sqrt_mul_sqrt_self Γsb hΓsb.posSemidef.nonneg, ← Matrix.mul_assoc]
  have hsq_le : ‖(R * Rb⁻¹).toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq y]
    have hid := Matrix.inner_toEuclideanLin_toEuclideanLin (R * Rb⁻¹) 1 y
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] at hid
    rw [hid, hprod]
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply] using
      inner_le_inner_of_le hconj y
  exact le_of_sq_le_sq hsq_le (norm_nonneg y)

private lemma exists_finset_isCover_subset_whitened_ball {d : ℕ}
    {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef) (hLe : (Γbar - Γsb).PosSemidef)
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ (CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹).toEuclideanLin '' closedBall 0 1)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ A ∧ IsCover ε A C ∧
      (C.card : ℝ) ≤ Real.sqrt (Γbar * Γsb⁻¹).det * (1 + 2 / (ε : ℝ)) ^ d := by
  have hΓbar : Γbar.PosDef := by simpa only [add_sub_cancel] using hΓsb.add_posSemidef hLe
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.addHaar
  set M := CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹; set Minv := CFC.sqrt Γsb * (CFC.sqrt Γbar)⁻¹
  have hMMinv : M * Minv = 1 := by
    rw [show M * Minv = CFC.sqrt Γbar * ((CFC.sqrt Γsb)⁻¹ * CFC.sqrt Γsb) * (CFC.sqrt Γbar)⁻¹ by
      simp only [M, Minv, Matrix.mul_assoc], inv_sqrt_mul_sqrt hΓsb, Matrix.mul_one,
      sqrt_mul_inv_sqrt hΓbar]
  have hMinvM : Minv * M = 1 := by
    rw [show Minv * M = CFC.sqrt Γsb * ((CFC.sqrt Γbar)⁻¹ * CFC.sqrt Γbar) * (CFC.sqrt Γsb)⁻¹ by
      simp only [M, Minv, Matrix.mul_assoc], inv_sqrt_mul_sqrt hΓbar, Matrix.mul_one,
      sqrt_mul_inv_sqrt hΓsb]
  set δ : ℝ := (ε : ℝ) / 2 with hδ_def
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hδ : 0 < δ := by positivity
  have hsub : cthickening δ A ⊆ M.toEuclideanLin '' closedBall 0 (1 + δ) := by
    intro z hz
    have hz' := cthickening_subset_of_subset δ hA hz
    rw [cthickening_eq_iInter_thickening hδ.le] at hz'
    refine ⟨Minv.toEuclideanLin z, ?_, by
      rw [toEuclideanLin_mul_apply_real, hMMinv]; simp [toEuclideanLin]⟩
    rw [mem_closedBall_zero_iff]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    simp only [mem_iInter] at hz'
    obtain ⟨_, ⟨x, hx, rfl⟩, hzw⟩ := mem_thickening_iff.mp (hz' (δ + η) (by linarith))
    rw [mem_closedBall_zero_iff] at hx
    have hdist : ‖z - M.toEuclideanLin x‖ < δ + η := by rwa [← dist_eq_norm]
    have hsubz : Minv.toEuclideanLin z = x + Minv.toEuclideanLin (z - M.toEuclideanLin x) := by
      rw [map_sub, toEuclideanLin_mul_apply_real, hMinvM]; simp [toEuclideanLin]
    rw [hsubz]
    calc ‖x + Minv.toEuclideanLin (z - M.toEuclideanLin x)‖
        ≤ ‖x‖ + ‖Minv.toEuclideanLin (z - M.toEuclideanLin x)‖ := norm_add_le _ _
      _ ≤ 1 + ‖z - M.toEuclideanLin x‖ := add_le_add hx (norm_whitened_inv_le hΓsb hLe _)
      _ ≤ 1 + δ + η := by linarith
  set m : ℝ≥0∞ := ENNReal.ofReal (δ ^ d) * μ (ball 0 1)
  have hball_pos : 0 < μ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measure_ball_pos μ 0 zero_lt_one
  have hball_top : μ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hm₀ : m ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hδ d)).ne' hball_pos.ne'
  have hm_le : ∀ x ∈ A, m ≤ μ (closedBall x ((ε : ℝ) / 2)) := fun x _ ↦ by
    rw [← hδ_def, μ.addHaar_closedBall x hδ.le, finrank_euclideanSpace_fin]
  have hdetM_eq : M.det = Real.sqrt (Γbar * Γsb⁻¹).det := by
    have hd1 : (CFC.sqrt Γbar).det = Real.sqrt Γbar.det := by simpa using hΓbar.posSemidef.det_sqrt
    have hd2 : (CFC.sqrt Γsb).det = Real.sqrt Γsb.det := by simpa using hΓsb.posSemidef.det_sqrt
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hd1, hd2, ← div_eq_mul_inv,
      ← Real.sqrt_div hΓbar.posSemidef.det_nonneg, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', div_eq_mul_inv]
  have himg_meas : μ (M.toEuclideanLin '' closedBall 0 (1 + δ)) =
      ENNReal.ofReal (Real.sqrt (Γbar * Γsb⁻¹).det * (1 + δ) ^ d) * μ (ball 0 1) := by
    rw [μ.addHaar_image_linearMap, μ.addHaar_closedBall 0 (by positivity),
      finrank_euclideanSpace_fin, toEuclideanLin, LinearMap.det_toLpLin,
      abs_of_nonneg (hdetM_eq ▸ Real.sqrt_nonneg _), hdetM_eq, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hμ_top : μ (cthickening ((ε : ℝ) / 2) A) ≠ ⊤ :=
    ne_top_of_le_ne_top (himg_meas ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_top)
      (measure_mono (hδ_def ▸ hsub))
  obtain ⟨C, hCA, hCcov, -, hCcard⟩ :=
    TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall (μ := μ) hm_le hm₀ hμ_top
  refine ⟨C, hCA, hCcov, ?_⟩
  have hbound : (C.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ d) * μ (ball 0 1) ≤
      ENNReal.ofReal (Real.sqrt (Γbar * Γsb⁻¹).det * (1 + δ) ^ d) * μ (ball 0 1) :=
    (mul_assoc _ _ _).trans_le (hCcard.trans ((measure_mono (hδ_def ▸ hsub)).trans_eq himg_meas))
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((ENNReal.mul_le_mul_iff_left hball_pos.ne' hball_top).mp hbound)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hratio : (1 + 2 / (ε : ℝ)) = (1 + δ) / δ := by rw [hδ_def]; field_simp [hε_pos.ne']; ring
  rwa [hratio, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hδ d)]

/-- **Volumetric ellipsoid covering bound**: for $\Gamma_{\mathrm{sb}} \succ 0$,
$\bar{\Gamma} - \Gamma_{\mathrm{sb}} \succeq 0$, and $\varepsilon > 0$, the ellipsoid
$M(B_2^d)$ with $M := \bar{\Gamma}^{1/2} \Gamma_{\mathrm{sb}}^{-1/2}$ admits a finite
$\varepsilon$-cover $\mathcal{C} \subseteq M(B_2^d)$ of cardinality at most
$\sqrt{\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1})}\,(1 + 2 / \varepsilon)^d$. -/
theorem exists_finset_isCover_ellipsoid_card_le {d : ℕ}
    {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef) (hLe : (Γbar - Γsb).PosSemidef)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      (C : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹).toEuclideanLin '' closedBall 0 1 ∧
      IsCover ε ((CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹).toEuclideanLin '' closedBall 0 1) C ∧
      (C.card : ℝ) ≤ Real.sqrt (Γbar * Γsb⁻¹).det * (1 + 2 / (ε : ℝ)) ^ d :=
  exists_finset_isCover_subset_whitened_ball hΓsb hLe Subset.rfl hε

/-- **Whitened sphere ellipsoid net**: for $\Gamma_{\mathrm{sb}} \succ 0$,
$\bar{\Gamma} - \Gamma_{\mathrm{sb}} \succeq 0$, and $\varepsilon > 0$, there exists a finite
subset $\mathcal{N}$ of the unit sphere $\mathbb{S}^{d - 1} \subset \mathbb{R}^d$ of cardinality
at most $\sqrt{\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1})}\,(1 + 2 / \varepsilon)^d$ such that
for every $w \in \mathbb{S}^{d - 1}$ there is $u \in \mathcal{N}$ satisfying
$\|(\bar{\Gamma}^{1/2} \Gamma_{\mathrm{sb}}^{-1/2})(w - u)\|_2 \le \varepsilon$. -/
theorem exists_finset_ellipsoid_net {d : ℕ}
    {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef) (hLe : (Γbar - Γsb).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 1 ∧
      (N.card : ℝ) ≤ Real.sqrt (Γbar * Γsb⁻¹).det * (1 + 2 / ε) ^ d ∧
      ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∃ u ∈ N, ‖(CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹).toEuclideanLin (w - u)‖ ≤ ε := by
  classical
  have hΓbar : Γbar.PosDef := by simpa only [add_sub_cancel] using hΓsb.add_posSemidef hLe
  set M := CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹; set Minv := CFC.sqrt Γsb * (CFC.sqrt Γbar)⁻¹
  have hMMinv : M * Minv = 1 := by
    rw [show M * Minv = CFC.sqrt Γbar * ((CFC.sqrt Γsb)⁻¹ * CFC.sqrt Γsb) * (CFC.sqrt Γbar)⁻¹ by
      simp only [M, Minv, Matrix.mul_assoc], inv_sqrt_mul_sqrt hΓsb, Matrix.mul_one,
      sqrt_mul_inv_sqrt hΓbar]
  have hMinvM : Minv * M = 1 := by
    rw [show Minv * M = CFC.sqrt Γsb * ((CFC.sqrt Γbar)⁻¹ * CFC.sqrt Γbar) * (CFC.sqrt Γsb)⁻¹ by
      simp only [M, Minv, Matrix.mul_assoc], inv_sqrt_mul_sqrt hΓbar, Matrix.mul_one,
      sqrt_mul_inv_sqrt hΓsb]
  obtain ⟨C, hCS, hCcov, hCcard⟩ := exists_finset_isCover_subset_whitened_ball hΓsb hLe
    (image_mono (f := M.toEuclideanLin) sphere_subset_closedBall) (ε := ⟨ε, hε.le⟩)
    (fun h0 ↦ hε.ne' (congrArg NNReal.toReal h0))
  refine ⟨C.image Minv.toEuclideanLin, ?_,
    (Nat.cast_le.mpr Finset.card_image_le).trans hCcard, ?_⟩
  · intro u hu
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨w, hw, rfl⟩ := hCS hcC
    rwa [toEuclideanLin_mul_apply_real, hMinvM, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  · intro w hw
    have hmem := (isCover_iff_subset_iUnion_closedBall.mp hCcov) (mem_image_of_mem _ hw)
    simp only [mem_iUnion, Finset.mem_coe, mem_closedBall] at hmem
    obtain ⟨c, hcC, hdist⟩ := hmem
    refine ⟨Minv.toEuclideanLin c, Finset.mem_image_of_mem _ hcC, ?_⟩
    have hu_eq : M.toEuclideanLin (Minv.toEuclideanLin c) = c := by
      rw [toEuclideanLin_mul_apply_real, hMMinv]; simp [toEuclideanLin]
    rwa [map_sub, hu_eq, ← dist_eq_norm]

end EllipsoidCovering

/-! ### 4. Block Multiplicative Chernoff and Empirical Gram Matrix Lower Bound -/

section BlockChernoffAndGram

open scoped Matrix.Norms.L2Operator

private lemma measurableSet_smallBall_event {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} (hadp : StronglyAdapted ℱ y)
    {t m : ℕ} (htm : t ≤ m) (v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    MeasurableSet[ℱ m] {ω | τ ≤ |⟪v, y t ω⟫_ℝ|} := by
  let _ : MeasurableSpace Ω := ℱ m
  exact measurableSet_le measurable_const
    ((continuous_abs.comp (continuous_const.inner continuous_id)).comp_stronglyMeasurable
      (hadp.stronglyMeasurable_le htm)).measurable

private lemma blockAvg_mem_Icc {Ω : Type*} {d : ℕ} (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 0 < k) (t₀ : ℕ) (v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (j : ℕ) (ω : Ω) :
    (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
      Set.indicator {ω' | τ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω ∈
      Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω), ?_⟩
  rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hk), mul_one]
  exact (Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω).trans_eq
    (by simp [Nat.card_Icc])

private lemma stronglyMeasurable_blockAvg {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} (hadp : StronglyAdapted ℱ y)
    (k t₀ : ℕ) (v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (j : ℕ) :
    StronglyMeasurable[ℱ (t₀ + (j + 1) * k)] fun ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
      Set.indicator {ω' | τ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω := by
  refine StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_) _
  have hle : t₀ + j * k + i ≤ t₀ + (j + 1) * k :=
    (Nat.add_le_add_left (Finset.mem_Icc.mp hi).2 _).trans_eq (by ring)
  exact stronglyMeasurable_const.indicator (measurableSet_smallBall_event hadp hle v τ)

private lemma integral_exp_neg_log_four_blockSum_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {Γsb : Matrix (Fin d) (Fin d) ℝ} {p : ℝ}
    (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) (t₀ : ℕ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (S : ℕ) :
    ∫ ω, Real.exp (-Real.log 4 * ∑ j ∈ Finset.range S, (1 / (k : ℝ)) *
      ∑ i ∈ Finset.Icc 1 k, Set.indicator
        {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|}
        (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤ Real.exp (-(3 / 4 : ℝ) * (S : ℝ) * p) := by
  set τ := Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ
  let Z : ℕ → Ω → ℝ := fun j ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
    Set.indicator {ω' | τ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω
  have hZ_meas : ∀ j, StronglyMeasurable[ℱ (t₀ + (j + 1) * k)] (Z j) :=
    stronglyMeasurable_blockAvg h.stronglyAdapted k t₀ v τ
  have hZ_Icc : ∀ j ω, Z j ω ∈ Set.Icc (0 : ℝ) 1 := blockAvg_mem_Icc y h.k_pos t₀ v τ
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hint_unit : ∀ f : Ω → ℝ, StronglyMeasurable[m₀] f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ 1) →
      Integrable f μ := fun f hm h0 h1 ↦ Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact h1 ω)
  induction S with
  | zero => simp
  | succ n ih =>
    let F : Ω → ℝ := fun ω ↦ Real.exp (-Real.log 4 * ∑ j ∈ Finset.range n, Z j ω)
    let G : Ω → ℝ := fun ω ↦ Real.exp (-Real.log 4 * Z n ω)
    have hF_meas : StronglyMeasurable[ℱ (t₀ + n * k)] F :=
      Real.continuous_exp.comp_stronglyMeasurable (StronglyMeasurable.const_mul
        (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hZ_meas j).mono (ℱ.mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right k
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) _))) _)
    have hG_m0 : StronglyMeasurable[m₀] G :=
      (Real.continuous_exp.comp_stronglyMeasurable
        ((hZ_meas n).const_mul (-Real.log 4))).mono (ℱ.le _)
    have hF_le1 : ∀ ω, F ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog4)
        (Finset.sum_nonneg fun j _ ↦ (hZ_Icc j ω).1))
    have hG_le1 : ∀ ω, G ω ≤ 1 := fun ω ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog4) (hZ_Icc n ω).1)
    have hF_int : Integrable F μ :=
      hint_unit F (hF_meas.mono (ℱ.le _)) (fun _ ↦ (Real.exp_pos _).le) hF_le1
    have hG_int : Integrable G μ := hint_unit G hG_m0 (fun _ ↦ (Real.exp_pos _).le) hG_le1
    have hFG_int : Integrable (F * G) μ := hint_unit (F * G) ((hF_meas.mono (ℱ.le _)).mul hG_m0)
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (fun ω ↦ by
        dsimp [Pi.mul_apply]
        nlinarith [hF_le1 ω, hG_le1 ω, Real.exp_pos (-Real.log 4 * Z n ω)])
    have hZ_int : Integrable (Z n) μ :=
      Integrable.of_mem_Icc 0 1 ((hZ_meas n).mono (ℱ.le _)).aemeasurable (ae_of_all _ (hZ_Icc n))
    let m_n := ℱ (t₀ + n * k)
    have hcondZ : ∀ᵐ ω ∂μ, p ≤ (μ[Z n | m_n]) ω := by
      let ind : ℕ → Ω → ℝ := fun i ↦
        Set.indicator {ω' | τ ≤ |⟪v, y (t₀ + n * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ))
      have hind_int : ∀ i ∈ Finset.Icc 1 k, Integrable (ind i) μ := fun _ _ ↦
        (integrable_const (1 : ℝ)).indicator
          (ℱ.le _ _ (measurableSet_smallBall_event h.stronglyAdapted le_rfl v τ))
      have hZn_eq : Z n = (1 / (k : ℝ)) • ∑ i ∈ Finset.Icc 1 k, ind i := by
        ext ω; simp [Z, ind, Finset.sum_apply, smul_eq_mul]
      rw [hZn_eq]
      filter_upwards [condExp_smul (1 / (k : ℝ)) (∑ i ∈ Finset.Icc 1 k, ind i) m_n,
        condExp_finsetSum hind_int m_n, h.smallBall_ae (t₀ + n * k) hv] with ω h1 h2 hsb
      simpa only [h1, Pi.smul_apply, h2, Finset.sum_apply, smul_eq_mul] using hsb
    have hexp_val : Real.exp (-Real.log 4) - 1 = -(3 / 4 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    have hcondG : μ[G | m_n] ≤ᵐ[μ] fun _ ↦ Real.exp (-(3 / 4 : ℝ) * p) := by
      have hpt : G ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) + (-(3 / 4 : ℝ)) • Z n := ae_of_all _ fun ω ↦ by
        have hc := exp_mul_le_one_add_mul_exp_sub_one (hZ_Icc n ω) (-Real.log 4)
        rw [hexp_val] at hc; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have hadd := condExp_add (integrable_const (1 : ℝ)) (hZ_int.smul (-(3 / 4 : ℝ))) m_n
      rw [condExp_const (ℱ.le _)] at hadd
      filter_upwards [condExp_mono (m := m_n) hG_int
        ((integrable_const (1 : ℝ)).add (hZ_int.smul _)) hpt,
        hadd, condExp_smul (-(3 / 4 : ℝ)) (Z n) m_n, hcondZ] with ω h1 h2 h3 h4
      rw [h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul] at h1
      linarith [Real.add_one_le_exp (-(3 / 4 : ℝ) * p)]
    have hFG_eq :
        (fun ω ↦ Real.exp (-Real.log 4 * ∑ j ∈ Finset.range (n + 1), Z j ω)) = F * G := by
      ext ω; simp only [F, G, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [hFG_eq, ← integral_condExp (ℱ.le (t₀ + n * k))]
    have hstep_ae : μ[F * G | m_n] ≤ᵐ[μ] fun ω ↦ Real.exp (-(3 / 4 : ℝ) * p) * F ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hF_meas hFG_int hG_int, hcondG] with
        ω h1 h2
      rw [h1, Pi.mul_apply, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    calc ∫ ω, (μ[F * G | m_n]) ω ∂μ
        ≤ ∫ ω, Real.exp (-(3 / 4 : ℝ) * p) * F ω ∂μ :=
          integral_mono_ae integrable_condExp (hF_int.const_mul _) hstep_ae
      _ = Real.exp (-(3 / 4 : ℝ) * p) * ∫ ω, F ω ∂μ := integral_const_mul _ _
      _ ≤ Real.exp (-(3 / 4 : ℝ) * p) * Real.exp (-(3 / 4 : ℝ) * (n : ℝ) * p) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-(3 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) * p) := by
          rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring

/-- **Single-direction block multiplicative Chernoff bound**: for a
$(k, \Gamma_{\mathrm{sb}}, p)$-BMSB process $y$ on a probability space, starting index
$t_0 \in \mathbb{N}$, block count $S \in \mathbb{N}$, and unit vector $v$ ($\|v\|_2 = 1$), the
probability that the sum of the $S$ block small-ball averages falls at or below $\frac{1}{4} S p$
is at most $\exp(-\frac{3 - \log 4}{4}\,S p)$. -/
theorem IsBlockMartingaleSmallBall.measureReal_blockSum_le_quarter_le_exp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {Γsb : Matrix (Fin d) (Fin d) ℝ} {p : ℝ}
    (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p) (t₀ : ℕ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (S : ℕ) :
    μ.real {ω |
      ∑ j ∈ Finset.range S, (1 / (k : ℝ)) *
        (∑ i ∈ Finset.Icc 1 k, Set.indicator
          {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|}
          (fun _ ↦ (1 : ℝ)) ω) ≤ (1 / 4 : ℝ) * (S : ℝ) * p} ≤
      Real.exp (-((3 - Real.log 4) / 4) * (S : ℝ) * p) := by
  set τ := Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ
  let Z : ℕ → Ω → ℝ := fun j ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
    Set.indicator {ω' | τ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω
  have hS_meas : StronglyMeasurable[m₀] (fun ω ↦ ∑ j ∈ Finset.range S, Z j ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (stronglyMeasurable_blockAvg h.stronglyAdapted k t₀ v τ j).mono (ℱ.le _)
  set E : Set Ω := {ω | ∑ j ∈ Finset.range S, Z j ω ≤ (1 / 4 : ℝ) * (S : ℝ) * p}
  have hE_meas : MeasurableSet[m₀] E := measurableSet_le hS_meas.measurable measurable_const
  have hexp_int : Integrable (fun ω ↦ Real.exp (-Real.log 4 * ∑ j ∈ Finset.range S, Z j ω)) μ :=
    Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable
        (hS_meas.const_mul (-Real.log 4))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
          (Finset.sum_nonneg fun j _ ↦ (blockAvg_mem_Icc y h.k_pos t₀ v τ j ω).1))
  have hpt : ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      Real.exp (Real.log 4 * ((1 / 4 : ℝ) * (S : ℝ) * p)) *
        Real.exp (-Real.log 4 * ∑ j ∈ Finset.range S, Z j ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, ← Real.exp_add, Real.one_le_exp_iff]
      have hle : ∑ j ∈ Finset.range S, Z j ω ≤ (1 / 4 : ℝ) * (S : ℝ) * p := hω
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    · simp only [Set.indicator_of_notMem hω]; positivity
  calc μ.real E
      = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := (integral_indicator_one hE_meas).symm
    _ ≤ ∫ ω, Real.exp (Real.log 4 * ((1 / 4 : ℝ) * (S : ℝ) * p)) *
          Real.exp (-Real.log 4 * ∑ j ∈ Finset.range S, Z j ω) ∂μ :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas) (hexp_int.const_mul _) hpt
    _ = Real.exp (Real.log 4 * ((1 / 4 : ℝ) * (S : ℝ) * p)) *
          ∫ ω, Real.exp (-Real.log 4 * ∑ j ∈ Finset.range S, Z j ω) ∂μ := integral_const_mul _ _
    _ ≤ Real.exp (Real.log 4 * ((1 / 4 : ℝ) * (S : ℝ) * p)) *
          Real.exp (-(3 / 4 : ℝ) * (S : ℝ) * p) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_log_four_blockSum_le h t₀ hv S)
          (Real.exp_pos _).le
    _ = Real.exp (-((3 - Real.log 4) / 4) * (S : ℝ) * p) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma inner_sum_vecMulVec_self {d : ℕ} {α : Type*}
    (s : Finset α) (z : α → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (∑ a ∈ s, Matrix.vecMulVec (z a).ofLp (z a).ofLp).toEuclideanLin v⟫_ℝ =
      ∑ a ∈ s, ⟪v, z a⟫_ℝ ^ 2 := by
  rw [inner_toEuclideanLin_eq_dotProduct, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul : Matrix.vecMulVec (z a).ofLp (z a).ofLp *ᵥ v.ofLp =
      ((z a).ofLp ⬝ᵥ v.ofLp) • (z a).ofLp := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hin : ⟪v, z a⟫_ℝ = (z a).ofLp ⬝ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rw [hin, dotProduct_comm v.ofLp (z a).ofLp]; ring

private noncomputable def whitenedUnit {d : ℕ} (Γsb : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖(CFC.sqrt Γsb)⁻¹.toEuclideanLin u‖⁻¹ • (CFC.sqrt Γsb)⁻¹.toEuclideanLin u

private lemma norm_whitenedUnit {d : ℕ} {Γsb : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) : ‖whitenedUnit Γsb u‖ = 1 := by
  have hx_ne : (CFC.sqrt Γsb)⁻¹.toEuclideanLin u ≠ 0 := fun hx0 ↦ by
    have hu_eq : (CFC.sqrt Γsb).toEuclideanLin ((CFC.sqrt Γsb)⁻¹.toEuclideanLin u) = u := by
      rw [toEuclideanLin_mul_apply_real, sqrt_mul_inv_sqrt hΓsb]; simp [toEuclideanLin]
    rw [hx0, map_zero] at hu_eq; rw [← hu_eq, norm_zero] at hu; exact zero_ne_one hu
  rw [whitenedUnit, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (norm_pos_iff.mpr hx_ne)).le,
    inv_mul_cancel₀ (norm_pos_iff.mpr hx_ne).ne']

private lemma block_sum_sq_ge_of_gt_quarter {Ω : Type*} {d : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {k t₀ S : ℕ} (hk : 0 < k)
    {sWin : Finset ℕ} (hsWin : ∀ j < S, ∀ i ∈ Finset.Icc 1 k, t₀ + j * k + i ∈ sWin)
    {Γsb : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {p : ℝ} {ω : Ω}
    (hgt : (1 / 4 : ℝ) * (S : ℝ) * p <
      ∑ j ∈ Finset.range S, (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        Set.indicator {ω' | Real.sqrt ⟪whitenedUnit Γsb u, Γsb.toEuclideanLin
            (whitenedUnit Γsb u)⟫_ℝ ≤ |⟪whitenedUnit Γsb u, y (t₀ + j * k + i) ω'⟫_ℝ|}
          (fun _ ↦ (1 : ℝ)) ω) :
    (1 / 4 : ℝ) * ((S * k : ℕ) : ℝ) * p <
      ∑ t ∈ sWin, ⟪(CFC.sqrt Γsb)⁻¹.toEuclideanLin u, y t ω⟫_ℝ ^ 2 := by
  set R := CFC.sqrt Γsb; set x := R⁻¹.toEuclideanLin u; set v := whitenedUnit Γsb u
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hu_eq : R.toEuclideanLin x = u := by
      dsimp only [x]; rw [toEuclideanLin_mul_apply_real, sqrt_mul_inv_sqrt hΓsb]
      simp [toEuclideanLin]
    rw [hx0, map_zero] at hu_eq; rw [← hu_eq, norm_zero] at hu; exact zero_ne_one hu
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hquad_v : Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ = ‖x‖⁻¹ := by
    have hRv : R.toEuclideanLin v = ‖x‖⁻¹ • u := by
      rw [show v = ‖x‖⁻¹ • x from rfl, map_smul, toEuclideanLin_mul_apply_real,
        sqrt_mul_inv_sqrt hΓsb]; simp [toEuclideanLin]
    have hsq : Rᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * R = Γsb := by
      rw [Matrix.mul_one, conjTranspose_sqrt, CFC.sqrt_mul_sqrt_self Γsb hΓsb.posSemidef.nonneg]
    have hid := Matrix.inner_toEuclideanLin_toEuclideanLin R 1 v
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hsq] at hid
    rw [← hid, hRv, real_inner_self_eq_norm_sq, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (inv_pos.mpr hx_pos).le, Real.sqrt_sq (inv_pos.mpr hx_pos).le]
  have hind_le_sq : ∀ t : ℕ,
      Set.indicator {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y t ω'⟫_ℝ|}
        (fun _ ↦ (1 : ℝ)) ω ≤ ⟪x, y t ω⟫_ℝ ^ 2 := fun t ↦ by
    by_cases hmem : ω ∈ {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y t ω'⟫_ℝ|}
    · simp only [Set.indicator_of_mem hmem]
      have hle : ‖x‖⁻¹ ≤ |⟪v, y t ω⟫_ℝ| := by simpa only [Set.mem_ofPred_eq, hquad_v] using hmem
      rw [show v = ‖x‖⁻¹ • x from rfl, real_inner_smul_left, abs_mul,
        abs_of_pos (inv_pos.mpr hx_pos)] at hle
      have h1 : 1 ≤ |⟪x, y t ω⟫_ℝ| := by
        have hm := mul_le_mul_of_nonneg_left hle hx_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hm
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one h1 2
    · simp only [Set.indicator_of_notMem hmem]; exact sq_nonneg _
  let f : ℕ × ℕ → ℕ := fun q ↦ t₀ + q.1 * k + q.2
  have hf_inj : Set.InjOn f ↑((Finset.range S) ×ˢ (Finset.Icc 1 k)) := by
    intro ⟨j₁, i₁⟩ hp₁ ⟨j₂, i₂⟩ hp₂ heq
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).2 with ⟨h1₁, hk₁⟩
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).2 with ⟨h1₂, hk₂⟩
    have heq' : j₁ * k + i₁ = j₂ * k + i₂ := by dsimp [f] at heq; omega
    have hj_eq : j₁ = j₂ := by nlinarith
    subst hj_eq; ext <;> [rfl; omega]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmul := mul_lt_mul_of_pos_left hgt hk_pos
  have hL : (k : ℝ) * ((1 / 4 : ℝ) * (S : ℝ) * p) = (1 / 4 : ℝ) * ((S * k : ℕ) : ℝ) * p := by
    push_cast; ring
  have hR : (k : ℝ) * ∑ j ∈ Finset.range S, (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k,
        Set.indicator {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤
          |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω =
      ∑ j ∈ Finset.range S, ∑ i ∈ Finset.Icc 1 k, Set.indicator
        {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|}
        (fun _ ↦ (1 : ℝ)) ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← mul_assoc, one_div, mul_inv_cancel₀ hk_pos.ne', one_mul]
  rw [hL, hR] at hmul
  let g : ℕ → ℝ := fun t ↦ ⟪x, y t ω⟫_ℝ ^ 2
  calc (1 / 4 : ℝ) * ((S * k : ℕ) : ℝ) * p
      < ∑ j ∈ Finset.range S, ∑ i ∈ Finset.Icc 1 k, Set.indicator
          {ω' | Real.sqrt ⟪v, Γsb.toEuclideanLin v⟫_ℝ ≤ |⟪v, y (t₀ + j * k + i) ω'⟫_ℝ|}
          (fun _ ↦ (1 : ℝ)) ω := hmul
    _ ≤ ∑ j ∈ Finset.range S, ∑ i ∈ Finset.Icc 1 k, g (t₀ + j * k + i) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hind_le_sq _
    _ = ∑ q ∈ (Finset.range S) ×ˢ (Finset.Icc 1 k), g (f q) :=
        (Finset.sum_product (Finset.range S) (Finset.Icc 1 k) (fun q ↦ g (f q))).symm
    _ = ∑ t ∈ ((Finset.range S) ×ˢ (Finset.Icc 1 k)).image f, g t :=
        (Finset.sum_image (f := g) hf_inj).symm
    _ ≤ ∑ t ∈ sWin, g t := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun ⟨j, i⟩ hq ↦ hsWin j
          (Finset.mem_range.mp (Finset.mem_product.mp hq).1) i (Finset.mem_product.mp hq).2)
        (fun _ _ _ ↦ sq_nonneg _)

private lemma gram_loewner_of_net_good {d : ℕ}
    {Γsb Γbar G : Matrix (Fin d) (Fin d) ℝ} (hΓsb : Γsb.PosDef) (hLe : (Γbar - Γsb).PosSemidef)
    (hG_herm : G.IsHermitian) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {T : ℕ}
    (hGram_ub : G ≤ (T : ℝ) • Γbar) {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hNcov : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ u ∈ N, ‖(CFC.sqrt Γbar * (CFC.sqrt Γsb)⁻¹).toEuclideanLin (w - u)‖ ≤ p / 8)
    (hNet_lb : ∀ u ∈ N, (9 / 40 : ℝ) * (p * (T : ℝ)) <
      ⟪u, ((CFC.sqrt Γsb)⁻¹ * G * (CFC.sqrt Γsb)⁻¹).toEuclideanLin u⟫_ℝ)
    (hQuad_cs : ∀ w u : EuclideanSpace ℝ (Fin d),
      ⟪u, ((CFC.sqrt Γsb)⁻¹ * G * (CFC.sqrt Γsb)⁻¹).toEuclideanLin u⟫_ℝ ≤
        2 * ⟪w, ((CFC.sqrt Γsb)⁻¹ * G * (CFC.sqrt Γsb)⁻¹).toEuclideanLin w⟫_ℝ +
          2 * ⟪w - u, ((CFC.sqrt Γsb)⁻¹ * G * (CFC.sqrt Γsb)⁻¹).toEuclideanLin (w - u)⟫_ℝ) :
    ((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb ≤ G := by
  have hΓbar : Γbar.PosDef := by simpa only [add_sub_cancel] using hΓsb.add_posSemidef hLe
  set R := CFC.sqrt Γsb; set M := CFC.sqrt Γbar * R⁻¹; set H := R⁻¹ * G * R⁻¹
  have hwhitened : ((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hRinv : R⁻¹ᴴ = R⁻¹ := conjTranspose_inv_sqrt Γsb
    refine ⟨Matrix.IsHermitian.sub
        (by simpa only [H, hRinv] using Matrix.isHermitian_conjTranspose_mul_mul R⁻¹ hG_herm)
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
              Matrix.conjTranspose_one]), fun x ↦ ?_⟩
    set z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    suffices hnn : 0 ≤ ⟪z, (H - ((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • 1).toEuclideanLin z⟫_ℝ by
      rw [star_trivial, ← WithLp.ofLp_toLp 2 x,
        ← inner_toEuclideanLin_eq_dotProduct _ (WithLp.toLp 2 x) (WithLp.toLp 2 x)]
      exact hnn
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg]
    by_cases hz : z = 0
    · simp [hz]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set w := ‖z‖⁻¹ • z
    have hw_sph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hz_pos).le, inv_mul_cancel₀ hz_pos.ne']
    obtain ⟨u, huN, hMwu⟩ := hNcov w hw_sph
    have hu_lb := hNet_lb u huN
    have hcs := hQuad_cs w u
    have hwu_ub : ⟪w - u, H.toEuclideanLin (w - u)⟫_ℝ ≤ (T : ℝ) * (p / 8) ^ 2 := by
      have hid := Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ G (w - u)
      have hid2 := Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ ((T : ℝ) • Γbar) (w - u)
      rw [conjTranspose_inv_sqrt] at hid hid2; rw [show H = R⁻¹ * G * R⁻¹ from rfl, ← hid]
      have hle1 := inner_le_inner_of_le hGram_ub (R⁻¹.toEuclideanLin (w - u))
      rw [hid2] at hle1
      have hM_eq : R⁻¹ * ((T : ℝ) • Γbar) * R⁻¹ = (T : ℝ) • (Mᴴ * 1 * M) := by
        rw [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
          conjTranspose_inv_sqrt, conjTranspose_sqrt, Matrix.mul_assoc R⁻¹ (CFC.sqrt Γbar) M,
          ← Matrix.mul_assoc (CFC.sqrt Γbar) (CFC.sqrt Γbar) R⁻¹,
          CFC.sqrt_mul_sqrt_self Γbar hΓbar.posSemidef.nonneg, ← Matrix.mul_assoc]
      rw [hM_eq, map_smul, LinearMap.smul_apply, real_inner_smul_right,
        ← Matrix.inner_toEuclideanLin_toEuclideanLin M 1 (w - u)] at hle1
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hMwu 2) (Nat.cast_nonneg T))
    have hw_lb : (1 / 80 : ℝ) * p ^ 2 * (T : ℝ) ≤ ⟪w, H.toEuclideanLin w⟫_ℝ := by
      have hε_eq : 2 * ((T : ℝ) * (p / 8) ^ 2) = (1 / 32 : ℝ) * (p ^ 2 * (T : ℝ)) := by ring
      have hpT : p ^ 2 * (T : ℝ) ≤ p * (T : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg T)
      have hp2T_nn : 0 ≤ p ^ 2 * (T : ℝ) := by positivity
      linarith
    have hz_eq : z = ‖z‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    have hLHS : ⟪z, (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z⟫_ℝ =
        ‖z‖ ^ 2 * ((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) := by
      rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      ring
    have hRHS : ⟪z, H.toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 * ⟪w, H.toEuclideanLin w⟫_ℝ := by
      conv_lhs => rw [hz_eq]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hLHS, hRHS]; exact mul_le_mul_of_nonneg_left hw_lb (sq_nonneg ‖z‖)
  have hR_sa : IsSelfAdjoint R := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]; exact conjTranspose_sqrt Γsb
  have hconj := hR_sa.conjugate_le_conjugate hwhitened
  have hL : R * (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) * R =
      ((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self Γsb hΓsb.posSemidef.nonneg]
  have hR_eq : R * H * R = G := by
    rw [show R * H * R = (R * R⁻¹) * G * (R⁻¹ * R) by simp [H, Matrix.mul_assoc],
      sqrt_mul_inv_sqrt hΓsb, inv_sqrt_mul_sqrt hΓsb, Matrix.one_mul, Matrix.mul_one]
  rwa [hL, hR_eq] at hconj

private lemma gram_tail_arithmetic {d k T S' : ℕ} {p δ detRatio cardN : ℝ}
    (hd : 0 < d) (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdet : 1 ≤ detRatio) (hcard : cardN ≤ Real.sqrt detRatio * (1 + 2 / (p / 8)) ^ d)
    (hSk : (56 / 57 : ℝ) * (T : ℝ) ≤ (((T / k) * k : ℕ) : ℝ))
    (hT : (10 * (k : ℝ) / p ^ 2) *
      (Real.log (1 / δ) + Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    (hS'_eq : S' = (T - 1) / k) :
    (9 / 10 : ℝ) * (T : ℝ) ≤ ((S' * k : ℕ) : ℝ) ∧
      (∀ j < S', ∀ i ∈ Finset.Icc 1 k, ∀ t₀ : ℕ, t₀ + j * k + i ∈ Finset.Ico t₀ (t₀ + T)) ∧
      cardN * Real.exp (-((3 - Real.log 4) / 4) * (S' : ℝ) * p) ≤ δ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog10 : 2 ≤ Real.log (10 / p) := by
    have h8 : (8 : ℝ) ≤ 10 / p := by rw [le_div_iff₀ hp0]; linarith
    have hlog8 : (2 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9]
    exact hlog8.trans (Real.log_le_log (by norm_num) h8)
  have hT_ge_40k : 40 * k ≤ T := by
    have hsum_ge4 : 4 ≤ Real.log (1 / δ) + Real.log detRatio +
        2 * (d : ℝ) * Real.log (10 / p) := by
      have h1 := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      have h2 := Real.log_nonneg hdet
      have h3 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      nlinarith
    have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
    have hfac : 10 * (k : ℝ) ≤ 10 * (k : ℝ) / p ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hp0)]; nlinarith [mul_le_mul_of_nonneg_left hp2_le1 hk_pos.le]
    have h40 : 40 * (k : ℝ) ≤ (T : ℝ) :=
      calc 40 * (k : ℝ) = (10 * (k : ℝ)) * 4 := by ring
        _ ≤ _ := mul_le_mul hfac hsum_ge4 (by norm_num) (by positivity)
        _ ≤ (T : ℝ) := hT
    exact_mod_cast h40
  have hS_ge_40 : 40 ≤ T / k := (Nat.le_div_iff_mul_le hk).mpr hT_ge_40k
  have hS'_ge : T / k - 1 ≤ S' := by
    rw [hS'_eq]; refine (Nat.le_div_iff_mul_le hk).mpr ?_
    have hm : (T / k) * k ≤ T := Nat.div_mul_le_self T k
    have hsub : (T / k - 1) * k = (T / k) * k - k := by rw [Nat.sub_mul, one_mul]
    omega
  have hS'_real : (39 / 40 : ℝ) * ((T / k : ℕ) : ℝ) ≤ (S' : ℝ) := by
    have h2 : (39 : ℝ) * ((T / k : ℕ) : ℝ) ≤ 40 * (S' : ℝ) := by
      exact_mod_cast (by omega : 39 * (T / k) ≤ 40 * S')
    linarith
  have hS'k_real : (9 / 10 : ℝ) * (T : ℝ) ≤ ((S' * k : ℕ) : ℝ) := by
    have h2 : (39 / 40 : ℝ) * (((T / k) * k : ℕ) : ℝ) ≤ ((S' * k : ℕ) : ℝ) := by
      push_cast; nlinarith [hS'_real, hk_pos]
    linarith
  refine ⟨hS'k_real, fun j hj i hi t₀ ↦ ?_, ?_⟩
  · rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    have h1 : (j + 1) * k ≤ S' * k := Nat.mul_le_mul_right k hj
    have h2 : S' * k ≤ T - 1 := hS'_eq ▸ Nat.div_mul_le_self (T - 1) k
    have hT_pos : 1 ≤ T := by omega
    rw [Finset.mem_Ico]; refine ⟨by omega, ?_⟩
    have hle : t₀ + j * k + i ≤ t₀ + (T - 1) :=
      calc t₀ + j * k + i ≤ t₀ + j * k + k := Nat.add_le_add_left hik _
        _ = t₀ + (j + 1) * k := by ring
        _ ≤ t₀ + S' * k := Nat.add_le_add_left h1 _
        _ ≤ t₀ + (T - 1) := Nat.add_le_add_left h2 _
    omega
  · have hsqrt_le : Real.sqrt detRatio ≤ detRatio := by
      have hdet_nn : 0 ≤ detRatio := by linarith
      have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdet hdet_nn)
      rwa [one_mul, ← sq, Real.sqrt_sq hdet_nn] at h1
    have hbase_le : 1 + 2 / (p / 8) ≤ (10 / p) ^ 2 := by
      have h1 : 1 + 2 / (p / 8) = 1 + 16 * (1 / p) := by field_simp [hp0.ne']; ring
      have h2 : 1 < 1 / p := (one_lt_div hp0).mpr hp1
      have h3 : (10 / p) ^ 2 = 100 * (1 / p) ^ 2 := by ring
      rw [h1, h3]; nlinarith
    have hexp_pow : (((10 / p) ^ 2) ^ d : ℝ) = Real.exp (2 * (d : ℝ) * Real.log (10 / p)) := by
      have h10p : (10 / p : ℝ) = Real.exp (Real.log (10 / p)) :=
        (Real.exp_log (by positivity)).symm
      conv_lhs => rw [← pow_mul, h10p, ← exp_natCast_mul]
      congr 1; push_cast; ring
    have hcard_exp : cardN ≤ Real.exp (Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p)) :=
      calc cardN ≤ Real.sqrt detRatio * (1 + 2 / (p / 8)) ^ d := hcard
        _ ≤ detRatio * ((10 / p) ^ 2) ^ d :=
            mul_le_mul hsqrt_le (pow_le_pow_left₀ (by positivity) hbase_le d)
              (by positivity) (by linarith)
        _ = Real.exp (Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p)) := by
            rw [Real.exp_add, Real.exp_log (by linarith : 0 < detRatio), hexp_pow]
    have hlog4_lt : Real.log 4 < 1.3863 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
    have hS'_tk : (9 / 10 : ℝ) * ((T : ℝ) / (k : ℝ)) ≤ (S' : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hk_pos]; simpa only [Nat.cast_mul] using hS'k_real
    have hrate_ge : (1 / 10 : ℝ) * (p ^ 2 * (T : ℝ) / (k : ℝ)) ≤
        ((3 - Real.log 4) / 4) * (S' : ℝ) * p := by
      have hc : (2 / 5 : ℝ) ≤ (3 - Real.log 4) / 4 := by linarith
      have hpT_nn : 0 ≤ p * ((T : ℝ) / (k : ℝ)) := by positivity
      have hp2_le : p ^ 2 * ((T : ℝ) / (k : ℝ)) ≤ p * ((T : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (div_nonneg (Nat.cast_nonneg T) hk_pos.le)
      have hSp : (9 / 10 : ℝ) * (p * ((T : ℝ) / (k : ℝ))) ≤ (S' : ℝ) * p := by
        nlinarith [hS'_tk, hp0]
      have h1 : (1 / 10 : ℝ) * (p ^ 2 * (T : ℝ) / (k : ℝ)) ≤
          (2 / 5 : ℝ) * ((9 / 10 : ℝ) * (p * ((T : ℝ) / (k : ℝ)))) := by
        rw [mul_div_assoc]; linarith
      have h2 := mul_le_mul hc hSp (by positivity) (by linarith)
      linarith
    have hT_log : Real.log (1 / δ) + Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p) ≤
        (1 / 10 : ℝ) * (p ^ 2 * (T : ℝ) / (k : ℝ)) := by
      refine ((le_div_iff₀' (by positivity : 0 < 10 * (k : ℝ) / p ^ 2)).mpr hT).trans_eq ?_
      field_simp [hk_pos.ne', hp0.ne']
    calc cardN * Real.exp (-((3 - Real.log 4) / 4) * (S' : ℝ) * p)
        ≤ Real.exp (Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p)) *
            Real.exp (-((3 - Real.log 4) / 4) * (S' : ℝ) * p) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = Real.exp (Real.log detRatio + 2 * (d : ℝ) * Real.log (10 / p) +
            (-((3 - Real.log 4) / 4) * (S' : ℝ) * p)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith [hT_log, hrate_ge])
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]

/-- **High-probability empirical Gram matrix Loewner lower bound on $[t_0, t_0 + T)$**:
for a $(k, \Gamma_{\mathrm{sb}}, p)$-BMSB process in dimension $d > 0$ with
$\bar{\Gamma} - \Gamma_{\mathrm{sb}} \succeq 0$, $\delta > 0$, block coverage
$(T / k) k \ge \frac{56}{57} T$, and
$T \ge \frac{10 k}{p^2}(\log(1 / \delta) + \log \det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1})
  + 2 d \log(10 / p))$, the event on which $\sum_{t \in [t_0, t_0 + T)} y_t y_t^\top \preceq T
\bar{\Gamma}$ while $\frac{p^2 T}{80} \Gamma_{\mathrm{sb}} \not\preceq \sum_{t \in [t_0, t_0 + T)}
y_t y_t^\top$ has probability at most $\delta$. -/
theorem IsBlockMartingaleSmallBall.measureReal_gram_not_le_le
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ} (hd : 0 < d)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ} {p δ : ℝ}
    (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hδ : 0 < δ) (t₀ T : ℕ)
    (hSk : (56 / 57 : ℝ) * (T : ℝ) ≤ (((T / k) * k : ℕ) : ℝ))
    (hT : (10 * (k : ℝ) / p ^ 2) *
        (Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
          2 * (d : ℝ) * Real.log (10 / p)) ≤ (T : ℝ)) :
    μ.real {ω |
      ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp ≤
        (T : ℝ) • Γbar ∧
      ¬ (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb ≤
          ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp)} ≤ δ := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hδ1
  push Not at hδ1
  have hdet_ge : 1 ≤ (Γbar * Γsb⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv,
      one_le_div h.posDef.det_pos]
    exact h.posDef.posSemidef.det_le_det (Matrix.le_iff.mpr hLe)
  obtain ⟨N, hNsph, hNcard, hNcov⟩ :=
    exists_finset_ellipsoid_net h.posDef hLe (div_pos h.p_pos (by norm_num : (0 : ℝ) < 8))
  set S' : ℕ := (T - 1) / k
  obtain ⟨hS'k_real, hsWin, htail⟩ := gram_tail_arithmetic hd h.k_pos h.p_pos h.p_lt_one
    hδ hδ1 hdet_ge hNcard hSk hT rfl
  let bad : EuclideanSpace ℝ (Fin d) → Set Ω := fun u ↦
    {ω | ∑ j ∈ Finset.range S', (1 / (k : ℝ)) * (∑ i ∈ Finset.Icc 1 k, Set.indicator
      {ω' | Real.sqrt ⟪whitenedUnit Γsb u, Γsb.toEuclideanLin (whitenedUnit Γsb u)⟫_ℝ ≤
        |⟪whitenedUnit Γsb u, y (t₀ + j * k + i) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) ω) ≤
      (1 / 4 : ℝ) * (S' : ℝ) * p}
  set sWin := Finset.Ico t₀ (t₀ + T)
  have hsub_bad :
      {ω | ∑ t ∈ sWin, Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp ≤ (T : ℝ) • Γbar ∧
        ¬ (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb ≤
            ∑ t ∈ sWin, Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp)} ⊆ ⋃ u ∈ N, bad u := by
    intro ω ⟨hGram_ub, hGram_not_lb⟩
    by_contra hnot_union
    rw [mem_iUnion₂] at hnot_union; push Not at hnot_union
    set G := ∑ t ∈ sWin, Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp
    have hG_herm : G.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have hquad_H : ∀ q : EuclideanSpace ℝ (Fin d),
        ⟪q, ((CFC.sqrt Γsb)⁻¹ * G * (CFC.sqrt Γsb)⁻¹).toEuclideanLin q⟫_ℝ =
          ∑ t ∈ sWin, ⟪(CFC.sqrt Γsb)⁻¹.toEuclideanLin q, y t ω⟫_ℝ ^ 2 := fun q ↦ by
      have hid := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Γsb)⁻¹ G q
      rw [conjTranspose_inv_sqrt] at hid; rw [← hid, inner_sum_vecMulVec_self]
    refine hGram_not_lb (gram_loewner_of_net_good h.posDef hLe hG_herm h.p_pos h.p_lt_one
      hGram_ub hNcov (fun u huN ↦ ?_) (fun w u ↦ ?_))
    · rw [hquad_H u]
      have hblk := block_sum_sq_ge_of_gt_quarter y h.k_pos (fun j hj i hi ↦ hsWin j hj i hi t₀)
        h.posDef (mem_sphere_zero_iff_norm.mp (hNsph huN)) (lt_of_not_ge (hnot_union u huN))
      have hp0 := h.p_pos; nlinarith [hS'k_real, hp0]
    · rw [hquad_H u, hquad_H w, hquad_H (w - u), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [map_sub, inner_sub_left]
      nlinarith [sq_nonneg (2 * ⟪(CFC.sqrt Γsb)⁻¹.toEuclideanLin w, y t ω⟫_ℝ -
        ⟪(CFC.sqrt Γsb)⁻¹.toEuclideanLin u, y t ω⟫_ℝ)]
  have hbi_gen : ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      μ.real (⋃ u ∈ S, bad u) ≤ ∑ u ∈ S, μ.real (bad u) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  have hbi : μ.real (⋃ u ∈ N, bad u) ≤ ∑ u ∈ N, μ.real (bad u) := hbi_gen N
  have h3 : ∑ u ∈ N, μ.real (bad u) ≤
      (N.card : ℝ) * Real.exp (-((3 - Real.log 4) / 4) * (S' : ℝ) * p) :=
    (Finset.sum_le_sum fun u hu ↦ h.measureReal_blockSum_le_quarter_le_exp t₀
      (norm_whitenedUnit h.posDef (mem_sphere_zero_iff_norm.mp (hNsph hu))) S').trans_eq (by simp)
  exact ((measureReal_mono hsub_bad (measure_ne_top μ _)).trans hbi).trans (h3.trans htail)

/-- **High-probability empirical Gram matrix Loewner lower bound on $[t_0, t_0 + T)$
(union-bound corollary)**: if the upper-envelope failure event on $[t_0, t_0 + T)$ has measure at
most $\delta'$, then $\frac{p^2 T}{80} \Gamma_{\mathrm{sb}} \preceq \sum_{t \in [t_0, t_0 + T)}
y_t y_t^\top$ fails with probability at most $\delta + \delta'$. -/
theorem IsBlockMartingaleSmallBall.gram_ge_smul_le
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {d : ℕ} (hd : 0 < d)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {Γsb Γbar : Matrix (Fin d) (Fin d) ℝ} {p δ δ' : ℝ}
    (h : IsBlockMartingaleSmallBall y ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hδ : 0 < δ) (t₀ T : ℕ)
    (hSk : (56 / 57 : ℝ) * (T : ℝ) ≤ (((T / k) * k : ℕ) : ℝ))
    (hT : (10 * (k : ℝ) / p ^ 2) *
        (Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
          2 * (d : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    (hub : μ.real {ω |
      ¬ (∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp ≤
          (T : ℝ) • Γbar)} ≤ δ') :
    μ.real {ω |
      ¬ (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb ≤
          ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp)} ≤
      δ + δ' := by
  classical
  set U : Set Ω := {ω |
    ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp ≤ (T : ℝ) • Γbar}
  set L : Set Ω := {ω |
    ¬ (((1 / 80 : ℝ) * p ^ 2 * (T : ℝ)) • Γsb ≤
        ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (y t ω).ofLp (y t ω).ofLp)}
  have hcov : L ⊆ (U ∩ L) ∪ Uᶜ := fun ω hω ↦
    if hU : ω ∈ U then Or.inl ⟨hU, hω⟩ else Or.inr hU
  calc μ.real L ≤ μ.real ((U ∩ L) ∪ Uᶜ) := measureReal_mono hcov (measure_ne_top μ _)
    _ ≤ μ.real (U ∩ L) + μ.real Uᶜ := measureReal_union_le _ _
    _ ≤ δ + δ' := add_le_add (h.measureReal_gram_not_le_le hd hLe hδ t₀ T hSk hT) hub

end BlockChernoffAndGram

/-! ### 5. Concrete Non-Degenerate Rademacher Witness -/

section Witness

/-- **Nontrivial Rademacher BMSB witness**: on the nontrivial probability space $\Omega =
\mathbb{N} \to \mathrm{Bool}$ equipped with the infinite fair-coin Bernoulli product measure and
full filtration, the $\pm 1$-valued coordinate process in $\mathbb{R}^1$ satisfies
`IsBlockMartingaleSmallBall` with $k = 1$, $\Gamma_{\mathrm{sb}} = I_1$, and $p = \frac{1}{2}$. -/
theorem exists_nontrivial_isBlockMartingaleSmallBall :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (y : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω m₀ μ ∧
        IsBlockMartingaleSmallBall y ℱ μ 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) := by
  let coin : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have _ : IsProbabilityMeasure coin := inferInstance
  let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ coin)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := ⊤
  let y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ if ω t then (1 : ℝ) else -1)
  refine ⟨ℕ → Bool, inferInstance, μ, ℱ, y, inferInstance, inferInstance, ?_⟩
  refine ⟨by decide, Matrix.PosDef.one, by norm_num, by norm_num, fun t ↦ ?_, fun t v hv ↦ ?_⟩
  · exact ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply t))).stronglyMeasurable
  · have hind_one : Set.indicator
        {ω' : ℕ → Bool | Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤
          |⟪v, y (t + 1) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext ω
      have hquad : Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ = 1 := by
        simp [toEuclideanLin, hv]
      have hv0 : |v.ofLp 0| = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow, Fin.sum_univ_one, Real.norm_eq_abs] at hsq
        rcases sq_eq_one_iff.mp hsq.symm with h1 | h1
        · exact h1
        · linarith [abs_nonneg (v.ofLp 0)]
      have hin : |⟪v, y (t + 1) ω⟫_ℝ| = 1 := by
        simp only [y, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        change |(if ω (t + 1) then (1 : ℝ) else -1) * v.ofLp 0| = 1
        rw [abs_mul, hv0, mul_one]; cases ω (t + 1) <;> norm_num
      have hmem : ω ∈ {ω' : ℕ → Bool |
          Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤
            |⟪v, y (t + 1) ω'⟫_ℝ|} := by
        simp only [Set.mem_ofPred_eq, hquad, hin, le_refl]
      exact Set.indicator_of_mem hmem _
    have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
    simp only [hIcc, Finset.sum_singleton, hind_one, Nat.cast_one, div_one, one_mul]
    rw [condExp_const (ℱ.le t)]
    exact ae_of_all _ fun _ ↦ by norm_num

end Witness

end ProbabilityTheory
