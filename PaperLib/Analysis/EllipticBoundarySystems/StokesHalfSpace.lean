/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesShear
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variable-Coefficient Half-Space Stokes Tangential Regularity

Under small oscillation `∀ y, ‖a y - a₀‖ ≤ 1 / 4` of the graph-gradient field `a : E → E` with
`IsBoundedContDiffVec b 1 a`, proves:
1. Step A: uniform pressure difference-quotient estimate via the causal half-space Bogovskii right
   inverse `exists_halfSpace_bogovskii_differenceQuotient`.
2. Step B: uniform velocity gradient difference-quotient estimate in both Dirichlet and Neumann
   boundary regimes, using `abs_integral_halfSpaceTrace_mul_differenceQuotient_le` on the Neumann
   boundary.
3. Weak tangential regularity `stokes_halfSpace_tangential_regularity`: tangential derivatives of
   the velocity lift to `H¹(H)` and tangential derivatives of the pressure lift to `L²(H)` with a
   uniform constant depending only on `(b, a, ν)`.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap

namespace TauCeti.PDE

section TangentialRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_diffQuot_le_of_lipschitz {a : E → E} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖) {τ : E} (hτ : ‖τ‖ ≤ 1)
    {h : ℝ} (hh : h ≠ 0) (y : E) :
    ‖h⁻¹ • (a (y + h • τ) - a y)‖ ≤ L := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hsub : ‖a (y + h • τ) - a y‖ ≤ L * (|h| * ‖τ‖) := by
    calc ‖a (y + h • τ) - a y‖ ≤ L * ‖(y + h • τ) - y‖ := hL _ _
      _ = L * (|h| * ‖τ‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have habs : |h| ≠ 0 := abs_ne_zero.2 hh
  calc |h|⁻¹ * ‖a (y + h • τ) - a y‖ ≤ |h|⁻¹ * (L * (|h| * ‖τ‖)) := by gcongr
    _ = L * ‖τ‖ := by field_simp
    _ ≤ L * 1 := mul_le_mul_of_nonneg_left hτ hL0
    _ = L := mul_one L

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma stokes_halfSpace_grad_sq_aux {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (a₀ : E)
    {x₀ z Dp : ℝ} {y : ι → ℝ} (_hx₀ : 0 ≤ x₀) (hy : ∀ i, 0 ≤ y i) (hz : 0 ≤ z)
    (htri : z ≤ x₀ + ∑ i : ι, |⟪a₀, b i⟫_ℝ| * y i)
    (hbg : x₀ ^ 2 + ∑ i : ι, y i ^ 2 ≤ 2 * Dp ^ 2) :
    z ^ 2 + ∑ i : ι, y i ^ 2 ≤ 4 * (1 + ‖a₀‖ ^ 2) * Dp ^ 2 := by
  have hcs : ∑ i : ι, |⟪a₀, b i⟫_ℝ| * y i ≤ ‖a₀‖ * Real.sqrt (∑ i : ι, y i ^ 2) := by
    have h2 := sum_mul_le_sqrt_sum_sq (fun i => |⟪a₀, b i⟫_ℝ|) y (fun _ => abs_nonneg _) hy
    have ha0 : Real.sqrt (∑ i : ι, |⟪a₀, b i⟫_ℝ| ^ 2) = ‖a₀‖ := by
      have hsq : ∑ i : ι, |⟪a₀, b i⟫_ℝ| ^ 2 = ‖a₀‖ ^ 2 := by
        rw [← b.sum_sq_inner_right a₀]
        exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, real_inner_comm]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    rwa [ha0] at h2
  have hz' : z ≤ x₀ + ‖a₀‖ * Real.sqrt (∑ i : ι, y i ^ 2) :=
    htri.trans (add_le_add_right hcs x₀)
  have hz2 : z ^ 2 ≤ 2 * x₀ ^ 2 + 2 * ‖a₀‖ ^ 2 * ∑ i : ι, y i ^ 2 := by
    have hsq := pow_le_pow_left₀ hz hz' 2
    have hab : (x₀ + ‖a₀‖ * Real.sqrt (∑ i : ι, y i ^ 2)) ^ 2 ≤
        2 * x₀ ^ 2 + 2 * (‖a₀‖ * Real.sqrt (∑ i : ι, y i ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg (x₀ - ‖a₀‖ * Real.sqrt (∑ i : ι, y i ^ 2))]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hab
    nlinarith
  have hsy : 0 ≤ ∑ i : ι, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg x₀, sq_nonneg ‖a₀‖]

private lemma lp_coeFn_add_sum_smul {α V ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (f : Lp V 2 μ) (c : ι → ℝ) (g : ι → Lp V 2 μ) :
    ((f + ∑ i : ι, c i • g i : Lp V 2 μ) : α → V) =ᵐ[μ]
      fun x => f x + ∑ i : ι, c i • g i x := by
  have hsm_all : ∀ᵐ x ∂μ, ∀ i ∈ (Finset.univ : Finset ι),
      ((c i • g i : Lp V 2 μ) : α → V) x = c i • g i x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun i _ => Lp.coeFn_smul (c i) (g i)
  filter_upwards [Lp.coeFn_add f (∑ i : ι, c i • g i),
    Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun i => c i • g i), hsm_all]
    with x hadd hsum hall
  rw [hadd, Pi.add_apply, hsum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i hi => hall i hi

private lemma quad_bound_aux {c₀ C₁ C₂ X R : ℝ}
    (hc₀ : 0 < c₀) (hC₂ : 0 ≤ C₂) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hquad : c₀ * X ^ 2 ≤ C₁ * R * X + C₂ * R ^ 2) :
    X ≤ (Real.sqrt (C₁ ^ 2 / c₀ ^ 2 + 2 * C₂ / c₀) + 1) * R := by
  have hmul : c₀ ^ 2 * X ^ 2 ≤ (C₁ ^ 2 + 2 * c₀ * C₂) * R ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 2 * c₀ by positivity)
    nlinarith [sq_nonneg (c₀ * X - C₁ * R)]
  have hXsq : X ^ 2 ≤ (C₁ ^ 2 / c₀ ^ 2 + 2 * C₂ / c₀) * R ^ 2 := by
    have hden : 0 < c₀ ^ 2 := by positivity
    rw [show (C₁ ^ 2 / c₀ ^ 2 + 2 * C₂ / c₀) * R ^ 2 =
        ((C₁ ^ 2 + 2 * c₀ * C₂) * R ^ 2) / c₀ ^ 2 by field_simp]
    exact (le_div_iff₀' hden).2 hmul
  have hsqrt := Real.sqrt_le_sqrt hXsq
  rw [Real.sqrt_sq hX, Real.sqrt_mul (by positivity), Real.sqrt_sq hR] at hsqrt
  nlinarith

private lemma lpTangentialDiffQuot_value_eq (τ : E) (h : ℝ)
    (g : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    lpTangentialDiffQuot τ h (W1p.value g) = W1p.value (tangDQ τ h g) := by
  apply Lp.ext
  filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h (W1p.value g),
    W1p.value_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
      (mapsTo_tangential_normalHalfSpace τ h) g] with x h1 h2
  have hpos : h • WithLp.toLp 2 ((0 : ℝ), τ) = WithLp.toLp 2 ((0 : ℝ), h • τ) := by
    apply WithLp.ofLp_injective 2; ext <;> simp
  rw [h1, h2, hpos]

private lemma stepA_visc_bound {ι : Type*} [Fintype ι]
    {a : E → E} (ha_cont : Continuous a)
    {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    {τ : E} (hτ : ‖τ‖ ≤ 1) {h : ℝ} (hh : h ≠ 0)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |(∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w₀) x)⟫_ℝ) +
      ∑ i : ι, ∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (w' i)) x)⟫_ℝ| ≤
      ((1 + M) ^ 2 *
          Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
            ∑ i, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2) +
        2 * L * (1 + M) * (‖W1p.gradient u₀‖ + ∑ i, ‖W1p.gradient (u' i)‖)) *
        Real.sqrt (‖W1p.gradient w₀‖ ^ 2 + ∑ i, ‖W1p.gradient (w' i)‖ ^ 2) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let X := Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
    ∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2)
  let Φ := Real.sqrt (‖W1p.gradient w₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2)
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ L := fun y => norm_diffQuot_le_of_lipschitz hL0 hL hτ hh y
  have hcomp : ∀ (z w : W1p volume H 2),
      |∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient z x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w) x)⟫_ℝ| ≤
      ((1 + M) ^ 2 * ‖W1p.gradient (tangDQ τ h z)‖ + 2 * L * (1 + M) * ‖W1p.gradient z‖) *
        ‖W1p.gradient w‖ := fun z w => by
    rw [setIntegral_shearGrad_diffQuot ha_cont hM hL τ hh z w]
    have h1 := abs_integral_shearGrad_inner_le ha_cont hM0 hM (h • τ) (tangDQ τ h z) w
    have h2 := abs_integral_shearGrad_err_left_le ha_cont hM0 hM hδ_cont hL0 hδ_bd (h • τ) z w
    have h3 : |∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient z x),
        WithLp.toLp 2 ((0 : ℝ), (W1p.gradient w x).fst • δ x.snd)⟫_ℝ| ≤
        L * (1 + M) * ‖W1p.gradient w‖ * ‖W1p.gradient z‖ := by
      have h3' := abs_integral_shearGrad_err_left_le ha_cont hM0 hM hδ_cont hL0 hδ_bd 0 w z
      refine le_trans (le_of_eq (congrArg abs ?_)) h3'
      exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_comm, add_zero])
    have htri : ∀ a₁ a₂ a₃ : ℝ, |a₁ - a₂ - a₃| ≤ |a₁| + |a₂| + |a₃| := fun a₁ a₂ a₃ => by
      calc |a₁ - a₂ - a₃| ≤ |a₁ - a₂| + |a₃| := abs_sub _ _
        _ ≤ |a₁| + |a₂| + |a₃| := add_le_add (abs_sub _ _) le_rfl
    have hbd := (htri _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
    dsimp only [δ] at h2 h3
    linarith only [hbd]
  have hsum_tri := (abs_add_le
    (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
      shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w₀) x)⟫_ℝ)
    (∑ i : ι, ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
      shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (w' i)) x)⟫_ℝ)).trans
    (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have hstep1 : |∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) w₀) x)⟫_ℝ| +
      ∑ i : ι, |∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (w' i)) x)⟫_ℝ| ≤
      (1 + M) ^ 2 * (‖W1p.gradient (tangDQ τ h u₀)‖ * ‖W1p.gradient w₀‖ +
        ∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ * ‖W1p.gradient (w' i)‖) +
      2 * L * (1 + M) * (‖W1p.gradient u₀‖ * ‖W1p.gradient w₀‖ +
        ∑ i : ι, ‖W1p.gradient (u' i)‖ * ‖W1p.gradient (w' i)‖) := by
    have h0 := hcomp u₀ w₀
    have hsum_hi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp (u' i) (w' i)
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h0 hsum_hi ⊢
    linarith only [h0, hsum_hi]
  have hcs1 : ‖W1p.gradient (tangDQ τ h u₀)‖ * ‖W1p.gradient w₀‖ +
      ∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ * ‖W1p.gradient (w' i)‖ ≤ X * Φ := by
    have hsum_cs := sum_mul_le_sqrt_sum_sq
      (fun i => ‖W1p.gradient (tangDQ τ h (u' i))‖)
      (fun i => ‖W1p.gradient (w' i)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h2d : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ b₁ → 0 ≤ b₂ →
        a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
      have hsq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      have hr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hr
      exact hr
    have hstep := add_le_add (le_refl (‖W1p.gradient (tangDQ τ h u₀)‖ * ‖W1p.gradient w₀‖)) hsum_cs
    have htwo := h2d ‖W1p.gradient (tangDQ τ h u₀)‖
      (Real.sqrt (∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2))
      ‖W1p.gradient w₀‖ (Real.sqrt (∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2))
      (norm_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at htwo
    exact hstep.trans htwo
  have hcs2 : ‖W1p.gradient u₀‖ * ‖W1p.gradient w₀‖ +
      ∑ i : ι, ‖W1p.gradient (u' i)‖ * ‖W1p.gradient (w' i)‖ ≤
      (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) * Φ := by
    have h0le : ‖W1p.gradient w₀‖ ≤ Φ := by
      have hsq : ‖W1p.gradient w₀‖ ^ 2 ≤
          ‖W1p.gradient w₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (w' i)‖ ^ 2 :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hile : ∀ i : ι, ‖W1p.gradient (w' i)‖ ≤ Φ := fun i => by
      have hsq : ‖W1p.gradient (w' i)‖ ^ 2 ≤
          ‖W1p.gradient w₀‖ ^ 2 + ∑ j : ι, ‖W1p.gradient (w' j)‖ ^ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖W1p.gradient (w' j)‖)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    calc ‖W1p.gradient u₀‖ * ‖W1p.gradient w₀‖ +
          ∑ i : ι, ‖W1p.gradient (u' i)‖ * ‖W1p.gradient (w' i)‖
        ≤ ‖W1p.gradient u₀‖ * Φ + ∑ i : ι, ‖W1p.gradient (u' i)‖ * Φ :=
          add_le_add (mul_le_mul_of_nonneg_left h0le (norm_nonneg _))
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hile i) (norm_nonneg _))
      _ = (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) * Φ := by
          rw [← Finset.sum_mul, add_mul]
  have hcomb := (hsum_tri.trans hstep1).trans (add_le_add
    (mul_le_mul_of_nonneg_left hcs1 (by positivity))
    (mul_le_mul_of_nonneg_left hcs2 (by positivity)))
  dsimp only [H, X, Φ] at hcomb ⊢
  linarith only [hcomb]

private lemma w1p_gradient_add_sum_smul {ι : Type*} [Fintype ι]
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (c : ι → ℝ)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.gradient (u₀ + ∑ i : ι, c i • u' i) =
      W1p.gradient u₀ + ∑ i : ι, c i • W1p.gradient (u' i) := by
  rw [map_add, map_sum]
  exact congrArg (W1p.gradient u₀ + ·) (Finset.sum_congr rfl fun i _ => map_smul _ _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shearDiv_add_sum_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (a₀ v : E) (g₀ g₀t : WithLp 2 (ℝ × E)) (g' : ι → WithLp 2 (ℝ × E)) (d : ℝ)
    (hg₀ : g₀ = g₀t + ∑ i : ι, ⟪a₀, b i⟫_ℝ • g' i)
    (hdiv : g₀t.fst + ∑ i : ι, ⟪(g' i).snd, b i⟫_ℝ = d) :
    shearDiv b v g₀ g' = d + ∑ i : ι, ⟪a₀ - v, b i⟫_ℝ * (g' i).fst := by
  have hfst_sum : ∀ s : Finset ι,
      (∑ i ∈ s, ⟪a₀, b i⟫_ℝ • g' i).fst = ∑ i ∈ s, ⟪a₀, b i⟫_ℝ * (g' i).fst := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      change (⟪a₀, b j⟫_ℝ • g' j).fst + (∑ i ∈ s, ⟪a₀, b i⟫_ℝ • g' i).fst = _
      rw [ih]; rfl
  have hfst0 : g₀.fst = g₀t.fst + ∑ i : ι, ⟪a₀, b i⟫_ℝ * (g' i).fst := by
    rw [hg₀]; exact congrArg (g₀t.fst + ·) (hfst_sum Finset.univ)
  rw [shearDiv_def, hfst0]
  have hdiff : ∑ i : ι, ⟪a₀, b i⟫_ℝ * (g' i).fst +
      ∑ i : ι, (⟪(g' i).snd, b i⟫_ℝ - (g' i).fst * ⟪v, b i⟫_ℝ) =
      (∑ i : ι, ⟪(g' i).snd, b i⟫_ℝ) + ∑ i : ι, ⟪a₀ - v, b i⟫_ℝ * (g' i).fst := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_left]; ring
  linarith only [hdiv, hdiff]

private lemma stepA_bogovskii_core {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha_cont : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4)
    (τ : E) (h : ℝ)
    (Dp : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (u₀ v₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (v' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hlin_grad : W1p.gradient u₀ = W1p.gradient v₀ + ∑ i : ι, ⟪a₀, b i⟫_ℝ • W1p.gradient (v' i))
    (hbog_div : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ⟪WithLp.toLp 2 ((1 : ℝ), (0 : E)), W1p.gradient v₀ x⟫_ℝ +
        ∑ i : ι, ⟪WithLp.toLp 2 ((0 : ℝ), b i), W1p.gradient (v' i) x⟫_ℝ = Dp x)
    (hbog_grad : ‖W1p.gradient v₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2 ≤ 2 * ‖Dp‖ ^ 2) :
    Real.sqrt (‖W1p.gradient u₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2) ≤
      2 * Real.sqrt (1 + ‖a₀‖ ^ 2) * ‖Dp‖ ∧
    (1 / 2) * ‖Dp‖ ^ 2 ≤ ∫ x in normalHalfSpace (E := E) 0, Dp x *
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x)
        (fun i => W1p.gradient (v' i) x) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  have hφ₀_grad_ae : (W1p.gradient u₀ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => W1p.gradient v₀ x + ∑ i : ι, ⟪a₀, b i⟫_ℝ • W1p.gradient (v' i) x := by
    rw [hlin_grad]
    exact lp_coeFn_add_sum_smul (W1p.gradient v₀)
      (fun i => ⟪a₀, b i⟫_ℝ) (fun i => W1p.gradient (v' i))
  have hφ_grad_tri : ‖W1p.gradient u₀‖ ≤
      ‖W1p.gradient v₀‖ + ∑ i : ι, |⟪a₀, b i⟫_ℝ| * ‖W1p.gradient (v' i)‖ := by
    have h1 : ‖W1p.gradient u₀‖ ≤ ‖W1p.gradient v₀‖ +
        ∑ i : ι, ‖⟪a₀, b i⟫_ℝ • W1p.gradient (v' i)‖ := by
      rw [hlin_grad]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have h2 : ∑ i : ι, ‖⟪a₀, b i⟫_ℝ • W1p.gradient (v' i)‖ =
        ∑ i : ι, |⟪a₀, b i⟫_ℝ| * ‖W1p.gradient (v' i)‖ :=
      Finset.sum_congr rfl fun i _ => by
        rw [norm_smul (⟪a₀, b i⟫_ℝ) (W1p.gradient (v' i)), Real.norm_eq_abs]
    exact h1.trans_eq (congrArg (‖W1p.gradient v₀‖ + ·) h2)
  have hφ_grad_sq : ‖W1p.gradient u₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2 ≤
      4 * (1 + ‖a₀‖ ^ 2) * ‖Dp‖ ^ 2 :=
    stokes_halfSpace_grad_sq_aux b a₀
      (norm_nonneg _) (fun _ => norm_nonneg _) (norm_nonneg _) hφ_grad_tri hbog_grad
  have hΦ_le : Real.sqrt (‖W1p.gradient u₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2) ≤
      2 * Real.sqrt (1 + ‖a₀‖ ^ 2) * ‖Dp‖ := by
    have hsq := Real.sqrt_le_sqrt hφ_grad_sq
    rw [show 4 * (1 + ‖a₀‖ ^ 2) * ‖Dp‖ ^ 2 = (2 * Real.sqrt (1 + ‖a₀‖ ^ 2) * ‖Dp‖) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_sq (by positivity)] at hsq
    exact hsq
  let osc : E → E := fun y => a₀ - a (y + h • τ)
  have hosc_cont : Continuous osc :=
    continuous_const.sub (ha_cont.comp (continuous_id.add continuous_const))
  have hosc_bd : ∀ y, ‖osc y‖ ≤ 1 / 4 := fun y => by
    simpa [osc, norm_sub_rev] using hosc (y + h • τ)
  have hφ_div_ae : ∀ᵐ x ∂μH,
      shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x) (fun i => W1p.gradient (v' i) x) =
      Dp x + ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ * (W1p.gradient (v' i) x).fst := by
    filter_upwards [hbog_div, hφ₀_grad_ae] with x hbx h0x
    refine shearDiv_add_sum_eq b a₀ (a (x.snd + h • τ)) _ _ _ (Dp x) h0x ?_
    simpa [WithLp.prod_inner_apply, real_inner_comm] using hbx
  have hDp_sq_eq : ‖Dp‖ ^ 2 =
      (∫ x in H, Dp x * shearDiv b (a (x.snd + h • τ))
        (W1p.gradient u₀ x) (fun i => W1p.gradient (v' i) x)) -
      (∫ x in H, Dp x * ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ * (W1p.gradient (v' i) x).fst) := by
    have hint1 : Integrable (fun x => Dp x *
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient u₀ x)
          (fun i => W1p.gradient (v' i) x)) μH :=
      (Lp.memLp Dp).integrable_mul
        (memLp_shearDiv_shift b ha_cont hM (h • τ) (W1p.gradient u₀) (fun i => W1p.gradient (v' i)))
    have hint2 : Integrable (fun x => Dp x * ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ *
        (W1p.gradient (v' i) x).fst) μH :=
      (Lp.memLp Dp).integrable_mul (memLp_sum_inner_fst b hosc_cont hosc_bd _)
    rw [← integral_sub hint1 hint2, ← Lp.integral_norm_sq_eq_norm_sq Dp]
    refine integral_congr_ae ?_
    filter_upwards [hφ_div_ae] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]; ring
  have hpert : |∫ x in H, Dp x * ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ *
      (W1p.gradient (v' i) x).fst| ≤ (1 / 2) * ‖Dp‖ ^ 2 := by
    have h1 := abs_integral_mul_sum_inner_fst_le b hosc_cont (by positivity) hosc_bd Dp v'
    have h2 : Real.sqrt (∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2) ≤ 2 * ‖Dp‖ := by
      have h3 : ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2 ≤ 2 * ‖Dp‖ ^ 2 := by
        linarith only [hbog_grad, sq_nonneg ‖W1p.gradient v₀‖]
      have hle : ∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2 ≤ (2 * ‖Dp‖) ^ 2 := by
        nlinarith only [h3, sq_nonneg ‖Dp‖]
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    calc |∫ x in H, Dp x * ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ * (W1p.gradient (v' i) x).fst|
        ≤ (1 / 4) * ‖Dp‖ * Real.sqrt (∑ i : ι, ‖W1p.gradient (v' i)‖ ^ 2) := h1
      _ ≤ (1 / 4) * ‖Dp‖ * (2 * ‖Dp‖) := by gcongr
      _ = (1 / 2) * ‖Dp‖ ^ 2 := by ring
  refine ⟨hΦ_le, ?_⟩
  have hneg := neg_le_abs (∫ x in H, Dp x * ∑ i : ι, ⟪osc x.snd, b i⟫_ℝ *
    (W1p.gradient (v' i) x).fst)
  linarith only [hDp_sq_eq, hpert, hneg]

private lemma stepA_bogovskii_data [Nontrivial E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha_cont : Continuous a)
    {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M) (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4)
    (τ : E) (h : ℝ)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let Dp := lpTangentialDiffQuot τ h p
    ∃ (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) H 2)
      (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) H 2),
      Real.sqrt (‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
        ∑ i, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2) ≤
        2 * Real.sqrt (1 + ‖a₀‖ ^ 2) * ‖Dp‖ ∧
      (1 / 2) * ‖Dp‖ ^ 2 ≤ ∫ x in H, Dp x *
        shearDiv b (a (x.snd + h • τ)) (W1p.gradient (φ₀ : W1p volume H 2) x)
          (fun i => W1p.gradient (φ' i : W1p volume H 2) x) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  obtain ⟨φt₀, φt', hbog_div, _, hbog_grad⟩ := exists_halfSpace_bogovskii_differenceQuotient b τ h p
  let u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2 :=
    (φt₀ : W1p volume H 2) + ∑ i : ι, ⟪a₀, b i⟫_ℝ • (φt' i : W1p volume H 2)
  have hu₀ : u₀ ∈ w1p0Submodule (volume : Measure (WithLp 2 (ℝ × E))) H 2 :=
    (w1p0Submodule volume H 2).toSubmodule.add_mem φt₀.property
      ((w1p0Submodule volume H 2).toSubmodule.sum_mem fun i _ =>
        (w1p0Submodule volume H 2).toSubmodule.smul_mem _ (φt' i).property)
  have hlin_grad := w1p_gradient_add_sum_smul (φt₀ : W1p volume H 2) (fun i => ⟪a₀, b i⟫_ℝ)
    (fun i => (φt' i : W1p volume H 2))
  exact ⟨⟨u₀, hu₀⟩, φt', stepA_bogovskii_core b ha_cont hM hosc τ h (lpTangentialDiffQuot τ h p)
    u₀ (φt₀ : W1p volume H 2) (fun i => (φt' i : W1p volume H 2)) hlin_grad hbog_div hbog_grad⟩

private lemma stepA_rhs_bound {ι : Type*} [Fintype ι] {τ : E} (hτ : ‖τ‖ ≤ 1) (h : ℝ)
    (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (φ₀ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (φ' : ι → W1p0 (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let Φ := Real.sqrt (‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
      ∑ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2)
    |(∫ x in H, f₀ x * W1p.value (-tangDQ τ (-h) (φ₀ : W1p volume H 2)) x) +
      ∑ i : ι, ∫ x in H, f' i x * W1p.value (-tangDQ τ (-h) (φ' i : W1p volume H 2)) x| ≤
      (‖f₀‖ + ∑ i : ι, ‖f' i‖) * Φ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Φ := Real.sqrt (‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
    ∑ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2)
  have hv_val : ∀ z : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) H 2,
      ‖W1p.value (-tangDQ τ (-h) (z : W1p volume H 2))‖ ≤
        ‖W1p.gradient (z : W1p volume H 2)‖ := fun z => by
    have hneg : W1p.value (-tangDQ τ (-h) (z : W1p volume H 2)) =
        -W1p.value (tangDQ τ (-h) (z : W1p volume H 2)) :=
      map_neg W1p.value _
    rw [hneg, norm_neg]
    have hle := W1p0.norm_value_differenceQuotient_le (mu := volume) (Omega := H) (p := 2)
      ENNReal.ofNat_ne_top (w := WithLp.toLp 2 ((0 : ℝ), τ)) (t := -h)
      (mapsTo_tangential_normalHalfSpace τ (-h)) (preimage_tangential_normalHalfSpace τ (-h)) z
    have hw_norm : ‖WithLp.toLp 2 ((0 : ℝ), τ)‖ ≤ 1 := by
      have hsq : ‖WithLp.toLp 2 ((0 : ℝ), τ)‖ = ‖τ‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
      rw [hsq]; exact hτ
    exact hle.trans ((mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _)).trans_eq (one_mul _))
  have h0le : ‖W1p.gradient (φ₀ : W1p volume H 2)‖ ≤ Φ := by
    have hsq : ‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 ≤
        ‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
          ∑ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hile : ∀ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ≤ Φ := fun i => by
    have hsq : ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2 ≤
        ‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
          ∑ j : ι, ‖W1p.gradient (φ' j : W1p volume H 2)‖ ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖W1p.gradient (φ' j : W1p volume H 2)‖)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  calc |(∫ x in H, f₀ x * W1p.value (-tangDQ τ (-h) (φ₀ : W1p volume H 2)) x) +
        ∑ i : ι, ∫ x in H, f' i x * W1p.value (-tangDQ τ (-h) (φ' i : W1p volume H 2)) x|
      ≤ |∫ x in H, f₀ x * W1p.value (-tangDQ τ (-h) (φ₀ : W1p volume H 2)) x| +
        ∑ i : ι, |∫ x in H, f' i x * W1p.value (-tangDQ τ (-h) (φ' i : W1p volume H 2)) x| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ‖f₀‖ * ‖W1p.value (-tangDQ τ (-h) (φ₀ : W1p volume H 2))‖ +
        ∑ i : ι, ‖f' i‖ * ‖W1p.value (-tangDQ τ (-h) (φ' i : W1p volume H 2))‖ :=
        add_le_add (abs_integral_mul_lp_le f₀ _)
          (Finset.sum_le_sum fun i _ => abs_integral_mul_lp_le (f' i) _)
    _ ≤ ‖f₀‖ * Φ + ∑ i : ι, ‖f' i‖ * Φ :=
        add_le_add (mul_le_mul_of_nonneg_left ((hv_val φ₀).trans h0le) (norm_nonneg _))
          (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hv_val (φ' i)).trans (hile i)) (norm_nonneg _))
    _ = (‖f₀‖ + ∑ i : ι, ‖f' i‖) * Φ := by rw [← Finset.sum_mul, add_mul]

/-- Step A: uniform Bogovskii pressure tangential difference-quotient bound under
`‖a - a₀‖ ≤ 1/4`. -/
private lemma stokes_halfSpace_pressure_diffQuot_bound [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha_cont : Continuous a)
    {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool)
    (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet f₀ f' g G₀ G' u₀ u' p)
    {τ : E} (hτ : ‖τ‖ ≤ 1) {h : ℝ} (hh : h ≠ 0) :
    ‖lpTangentialDiffQuot τ h p‖ ≤
      4 * Real.sqrt (1 + ‖a₀‖ ^ 2) *
        (ν * (1 + M) ^ 2 *
            Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
              ∑ i, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2) +
          (2 * ν * L * (1 + M) + L + 1) *
            ((‖W1p.gradient u₀‖ + ∑ i, ‖W1p.gradient (u' i)‖) +
              ‖p‖ + (‖f₀‖ + ∑ i, ‖f' i‖))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Dp := lpTangentialDiffQuot τ h p
  let X := Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
    ∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2)
  let R := (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) +
    ‖p‖ + (‖f₀‖ + ∑ i : ι, ‖f' i‖)
  by_cases hDp0 : ‖Dp‖ = 0
  · rw [hDp0]; positivity
  have hDp_pos : 0 < ‖Dp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDp0)
  obtain ⟨φ₀, φ', hΦ_le, hDp_half⟩ := stepA_bogovskii_data b ha_cont hM hosc τ h p
  let Φ := Real.sqrt (‖W1p.gradient (φ₀ : W1p volume H 2)‖ ^ 2 +
    ∑ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2)
  let v₀ := -tangDQ τ (-h) (φ₀ : W1p volume H 2)
  let v' : ι → W1p volume H 2 := fun i => -tangDQ τ (-h) (φ' i : W1p volume H 2)
  have hv₀_mem : v₀ ∈ w1p0Submodule volume H 2 := neg_tangDQ_mem_w1p0 τ (-h) φ₀.property
  have hv'_mem : ∀ i, v' i ∈ w1p0Submodule volume H 2 := fun i =>
    neg_tangDQ_mem_w1p0 τ (-h) (φ' i).property
  have htr_zero : ∀ G z : W1p volume H 2, z ∈ w1p0Submodule volume H 2 →
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 z y = 0 := fun G z hz => by
    rw [(W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofNat_ne_top 0 z).1 hz]
    have hae : (fun y : E => W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
        (0 : Lp ℝ 2 (volume : Measure E)) y) =ᵐ[volume] fun _ => 0 :=
      (Lp.coeFn_zero ℝ 2 (volume : Measure E)).mono fun y hy => by dsimp only; rw [hy]; simp
    rw [integral_congr_ae hae, integral_zero]
  have hsol' := (isWeakFlattenedStokes_iff b a ν isDirichlet f₀ f' g G₀ G' u₀ u' p).1 hsol
  have hweq := hsol'.2.1 v₀ v' (fun _ => ⟨hv₀_mem, hv'_mem⟩)
  have hbdry0 : (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v₀ y) +
      ∑ i : ι, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (v' i) y = 0 := by
    simp [htr_zero G₀ v₀ hv₀_mem, fun i => htr_zero (G' i) (v' i) (hv'_mem i)]
  rw [hbdry0, add_zero] at hweq
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ L := fun y => norm_diffQuot_le_of_lipschitz hL0 hL hτ hh y
  have hdiv_ibp := setIntegral_shearDiv_diffQuot b ha_cont hM hL τ hh p
    (φ₀ : W1p volume H 2) (fun i => (φ' i : W1p volume H 2))
  have hvisc_bd := stepA_visc_bound ha_cont hM0 hM hL0 hL hτ hh u₀ u'
    (φ₀ : W1p volume H 2) (fun i => (φ' i : W1p volume H 2))
  have hf_bd := stepA_rhs_bound hτ h f₀ f' φ₀ φ'
  have hp_err : |∫ x in H, p x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ *
      (W1p.gradient (φ' i : W1p volume H 2) x).fst| ≤ L * ‖p‖ * Φ := by
    have h1 := abs_integral_mul_sum_inner_fst_le b hδ_cont hL0 hδ_bd p
      (fun i => (φ' i : W1p volume H 2))
    have hsq_le : Real.sqrt (∑ i : ι, ‖W1p.gradient (φ' i : W1p volume H 2)‖ ^ 2) ≤ Φ :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have hmain : (1 / 2) * ‖Dp‖ ^ 2 ≤
      (ν * (1 + M) ^ 2 * X + (2 * ν * L * (1 + M) + L + 1) * R) * Φ := by
    have ha1 := mul_le_mul_of_nonneg_left
      (le_abs_self ((∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
          shearGrad (a x.snd) (W1p.gradient v₀ x)⟫_ℝ) +
        ∑ i : ι, ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
          shearGrad (a x.snd) (W1p.gradient (v' i) x)⟫_ℝ)) hν.le
    have ha2 := neg_le_abs ((∫ x in H, f₀ x * W1p.value v₀ x) +
      ∑ i : ι, ∫ x in H, f' i x * W1p.value (v' i) x)
    have ha3 := le_abs_self (∫ x in H, p x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ *
      (W1p.gradient (φ' i : W1p volume H 2) x).fst)
    have hvisc' := mul_le_mul_of_nonneg_left hvisc_bd hν.le
    have hΦ_nn : 0 ≤ Φ := Real.sqrt_nonneg _
    have h1' : (1 / 2) * ‖Dp‖ ^ 2 ≤
        ν * (((1 + M) ^ 2 * X + 2 * L * (1 + M) *
          (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖)) * Φ) +
        (‖f₀‖ + ∑ i : ι, ‖f' i‖) * Φ + L * ‖p‖ * Φ := by
      dsimp only [v₀, v', X, Φ, Dp, δ] at hDp_half hdiv_ibp hweq ha1 ha2 ha3 hvisc' hf_bd hp_err ⊢
      linarith only [hDp_half, hdiv_ibp, hweq, ha1, ha2, ha3, hvisc', hf_bd, hp_err]
    have hsum_u := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      norm_nonneg (W1p.gradient (u' i))
    have hsum_f := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have hR1 : ‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖ ≤ R := by
      dsimp only [R]; linarith only [norm_nonneg p, norm_nonneg f₀, hsum_f]
    have hR2 : ‖p‖ ≤ R := by
      dsimp only [R]; linarith only [norm_nonneg (W1p.gradient u₀), hsum_u, norm_nonneg f₀, hsum_f]
    have hR3 : ‖f₀‖ + ∑ i : ι, ‖f' i‖ ≤ R := by
      dsimp only [R]; linarith only [norm_nonneg (W1p.gradient u₀), hsum_u, norm_nonneg p]
    have hr1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by positivity :
      0 ≤ 2 * ν * L * (1 + M))) hΦ_nn
    have hr2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 hL0) hΦ_nn
    have hr3 := mul_le_mul_of_nonneg_right hR3 hΦ_nn
    linarith only [h1', hr1, hr2, hr3]
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (u' i))
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    linarith only [norm_nonneg (W1p.gradient u₀), norm_nonneg p, norm_nonneg f₀, h1, h2]
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hfinal := hmain.trans (mul_le_mul_of_nonneg_left hΦ_le (by positivity))
  have hdiv : ‖Dp‖ * ((1 / 2) * ‖Dp‖) ≤
      ‖Dp‖ * (2 * Real.sqrt (1 + ‖a₀‖ ^ 2) *
        (ν * (1 + M) ^ 2 * X + (2 * ν * L * (1 + M) + L + 1) * R)) := by
    linarith only [hfinal]
  have hle := le_of_mul_le_mul_left hdiv hDp_pos
  linarith only [hle]

private lemma stepB_pressure_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} (ha_cont : Continuous a)
    {M L : ℝ} (hM : ∀ y, ‖a y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    {τ : E} (hτ : ‖τ‖ ≤ 1) {h : ℝ} (hh : h ≠ 0)
    (g : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hdiv : (fun x => shearDiv b (a x.snd) (W1p.gradient u₀ x)
      (fun i => W1p.gradient (u' i) x))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (W1p.value g : WithLp 2 (ℝ × E) → ℝ))
    {R X : ℝ} (hR_nn : 0 ≤ R) (hRu : ∑ i : ι, ‖W1p.gradient (u' i)‖ ≤ R)
    (hRp : ‖p‖ ≤ R) (hRg : ‖W1p.gradient g‖ ≤ R)
    (hX : Real.sqrt (∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2) ≤ X) :
    |∫ x in normalHalfSpace (E := E) 0, p x * shearDiv b (a x.snd)
        (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h u₀)) x)
        (fun i => W1p.gradient (-tangDQ τ (-h) (tangDQ τ h (u' i))) x)| ≤
      (2 + L) * R * ‖lpTangentialDiffQuot τ h p‖ + L * R * X := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let Dp := lpTangentialDiffQuot τ h p
  let Du₀ := tangDQ τ h u₀
  let Du' : ι → W1p volume H 2 := fun i => tangDQ τ h (u' i)
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ L := fun y => norm_diffQuot_le_of_lipschitz hL0 hL hτ hh y
  rw [setIntegral_shearDiv_diffQuot b ha_cont hM hL τ hh p Du₀ Du']
  have hterm1 : |∫ x in H, Dp x * shearDiv b (a (x.snd + h • τ))
      (W1p.gradient Du₀ x) (fun i => W1p.gradient (Du' i) x)| ≤ (2 + L) * R * ‖Dp‖ := by
    have hae := shearDiv_tangDQ_ae b τ hh (W1p.value g) u₀ u' hdiv
    have heq : ∫ x in H, Dp x * shearDiv b (a (x.snd + h • τ))
          (W1p.gradient Du₀ x) (fun i => W1p.gradient (Du' i) x) =
        (∫ x in H, Dp x * lpTangentialDiffQuot τ h (W1p.value g) x) +
        (∫ x in H, Dp x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (u' i) x).fst) := by
      have hi1 : Integrable (fun x => Dp x * lpTangentialDiffQuot τ h (W1p.value g) x) μH :=
        (Lp.memLp Dp).integrable_mul (Lp.memLp _)
      have hi2 : Integrable (fun x => Dp x *
          ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (u' i) x).fst) μH :=
        (Lp.memLp Dp).integrable_mul (memLp_sum_inner_fst b hδ_cont hδ_bd _)
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      dsimp only [Du₀, Du', δ]
      rw [hx, mul_add]
    rw [heq]
    have hb1 : |∫ x in H, Dp x * lpTangentialDiffQuot τ h (W1p.value g) x| ≤
        2 * ‖W1p.gradient g‖ * ‖Dp‖ := by
      have hdg_le : ‖lpTangentialDiffQuot τ h (W1p.value g)‖ ≤ 2 * ‖W1p.gradient g‖ := by
        rw [lpTangentialDiffQuot_value_eq τ h g]
        have h1 := norm_value_tangential_differenceQuotient_le τ h g
        have h2 : 2 * ‖τ‖ * ‖W1p.gradient g‖ ≤ 2 * 1 * ‖W1p.gradient g‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ zero_le_two) (norm_nonneg _)
        linarith only [h1, h2]
      have habs_dp := abs_integral_mul_lp_le Dp (lpTangentialDiffQuot τ h (W1p.value g))
      have hmul := mul_le_mul_of_nonneg_left hdg_le (norm_nonneg Dp)
      linarith only [habs_dp, hmul]
    have hb2 : |∫ x in H, Dp x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (u' i) x).fst| ≤
        L * R * ‖Dp‖ := by
      have h1 := abs_integral_mul_sum_inner_fst_le b hδ_cont hL0 hδ_bd Dp u'
      have h2 : Real.sqrt (∑ i : ι, ‖W1p.gradient (u' i)‖ ^ 2) ≤ R :=
        (sqrt_sum_sq_le_sum (fun i => ‖W1p.gradient (u' i)‖) fun _ => norm_nonneg _).trans hRu
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL0 (norm_nonneg Dp))
      linarith only [h1, h3]
    have h1' : 2 * ‖W1p.gradient g‖ * ‖Dp‖ ≤ 2 * R * ‖Dp‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRg zero_le_two) (norm_nonneg Dp)
    have habs := abs_add_le
      (∫ x in H, Dp x * lpTangentialDiffQuot τ h (W1p.value g) x)
      (∫ x in H, Dp x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ * (W1p.gradient (u' i) x).fst)
    linarith only [habs, hb1, hb2, h1']
  have hterm2 : |∫ x in H, p x * ∑ i : ι, ⟪δ x.snd, b i⟫_ℝ *
      (W1p.gradient (Du' i) x).fst| ≤ L * R * X := by
    have h1 := abs_integral_mul_sum_inner_fst_le b hδ_cont hL0 hδ_bd p Du'
    have h3 : L * ‖p‖ * Real.sqrt (∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2) ≤ L * R * X :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRp hL0) hX (Real.sqrt_nonneg _)
        (mul_nonneg hL0 hR_nn)
    exact h1.trans h3
  exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)

private lemma stepB_rhs_bound {ι : Type*} [Fintype ι]
    {τ : E} (hτ : ‖τ‖ ≤ 1) (h : ℝ)
    (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    {R X : ℝ} (hX_nn : 0 ≤ X) (hRf : ‖f₀‖ + ∑ i : ι, ‖f' i‖ ≤ R)
    (hw0 : ‖W1p.gradient w₀‖ ≤ X) (hw' : ∀ i : ι, ‖W1p.gradient (w' i)‖ ≤ X) :
    |(∫ x in normalHalfSpace (E := E) 0, f₀ x * W1p.value (-tangDQ τ (-h) w₀) x) +
      ∑ i : ι, ∫ x in normalHalfSpace (E := E) 0,
        f' i x * W1p.value (-tangDQ τ (-h) (w' i)) x| ≤ 2 * R * X := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  have hv_val : ∀ z : W1p volume H 2,
      ‖W1p.value (-tangDQ τ (-h) z)‖ ≤ 2 * ‖W1p.gradient z‖ := fun z => by
    have hneg : W1p.value (-tangDQ τ (-h) z) = -W1p.value (tangDQ τ (-h) z) :=
      map_neg W1p.value _
    rw [hneg, norm_neg]
    calc ‖W1p.value (tangDQ τ (-h) z)‖ ≤ 2 * ‖τ‖ * ‖W1p.gradient z‖ :=
          norm_value_tangential_differenceQuotient_le τ (-h) z
      _ ≤ 2 * 1 * ‖W1p.gradient z‖ := by gcongr
      _ = 2 * ‖W1p.gradient z‖ := by ring
  calc |(∫ x in H, f₀ x * W1p.value (-tangDQ τ (-h) w₀) x) +
        ∑ i : ι, ∫ x in H, f' i x * W1p.value (-tangDQ τ (-h) (w' i)) x|
      ≤ |∫ x in H, f₀ x * W1p.value (-tangDQ τ (-h) w₀) x| +
        ∑ i : ι, |∫ x in H, f' i x * W1p.value (-tangDQ τ (-h) (w' i)) x| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ‖f₀‖ * ‖W1p.value (-tangDQ τ (-h) w₀)‖ +
        ∑ i : ι, ‖f' i‖ * ‖W1p.value (-tangDQ τ (-h) (w' i))‖ :=
        add_le_add (abs_integral_mul_lp_le f₀ (W1p.value (-tangDQ τ (-h) w₀)))
          (Finset.sum_le_sum fun i _ =>
            abs_integral_mul_lp_le (f' i) (W1p.value (-tangDQ τ (-h) (w' i))))
    _ ≤ ‖f₀‖ * (2 * X) + ∑ i : ι, ‖f' i‖ * (2 * X) :=
        add_le_add (mul_le_mul_of_nonneg_left ((hv_val w₀).trans (by gcongr)) (norm_nonneg _))
          (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((hv_val (w' i)).trans (by gcongr; exact hw' i))
              (norm_nonneg _))
    _ = 2 * (‖f₀‖ + ∑ i : ι, ‖f' i‖) * X := by rw [← Finset.sum_mul]; ring
    _ ≤ 2 * R * X := by gcongr

private lemma abs_integral_halfSpaceTrace_neg_tangDQ_le
    {τ : E} (hτ : ‖τ‖ ≤ 1) (h : ℝ)
    (G z : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-tangDQ τ (-h) z) y| ≤
    4 * ‖W1p.gradient G‖ * ‖W1p.gradient z‖ := by
  let T := W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
  have hneg : T (-tangDQ τ (-h) z) = -T (tangDQ τ (-h) z) := T.map_neg (tangDQ τ (-h) z)
  change |∫ y : E, T G y * T (-tangDQ τ (-h) z) y| ≤ _
  rw [hneg]
  have hae : (fun y : E => T G y * (-T (tangDQ τ (-h) z)) y) =ᵐ[volume]
      fun y => -(T G y * T (tangDQ τ (-h) z) y) :=
    (Lp.coeFn_neg (T (tangDQ τ (-h) z))).mono fun y hy => by
      dsimp only; rw [hy, Pi.neg_apply, mul_neg]
  rw [integral_congr_ae hae, integral_neg, abs_neg]
  have h1 : |∫ y : E, T G y * T (tangDQ τ (-h) z) y| ≤
      4 * ‖τ‖ * ‖W1p.gradient G‖ * ‖W1p.gradient z‖ :=
    abs_integral_halfSpaceTrace_mul_differenceQuotient_le τ h G z
  have h2 : 4 * ‖τ‖ * ‖W1p.gradient G‖ * ‖W1p.gradient z‖ ≤
      4 * ‖W1p.gradient G‖ * ‖W1p.gradient z‖ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ (show (0 : ℝ) ≤ 4 by norm_num))
      (norm_nonneg (W1p.gradient G))) (norm_nonneg (W1p.gradient z))
    linarith only [this]
  exact h1.trans h2

private lemma stepB_trace_bound {ι : Type*} [Fintype ι]
    {τ : E} (hτ : ‖τ‖ ≤ 1) (h : ℝ)
    (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (w' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    {R X : ℝ} (hX_nn : 0 ≤ X) (hRG : ‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖ ≤ R)
    (hw0 : ‖W1p.gradient w₀‖ ≤ X) (hw' : ∀ i : ι, ‖W1p.gradient (w' i)‖ ≤ X) :
    |(∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-tangDQ τ (-h) w₀) y) +
      ∑ i : ι, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-tangDQ τ (-h) (w' i)) y| ≤ 4 * R * X := by
  let a0 : ℝ := ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-tangDQ τ (-h) w₀) y
  let ai : ι → ℝ := fun i => ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-tangDQ τ (-h) (w' i)) y
  change |a0 + ∑ i : ι, ai i| ≤ 4 * R * X
  have hb0 : |a0| ≤ 4 * ‖W1p.gradient G₀‖ * X :=
    (abs_integral_halfSpaceTrace_neg_tangDQ_le hτ h G₀ w₀).trans
      (mul_le_mul_of_nonneg_left hw0 (by positivity))
  have hbi : ∑ i : ι, |ai i| ≤ ∑ i : ι, 4 * ‖W1p.gradient (G' i)‖ * X :=
    Finset.sum_le_sum fun i _ =>
      (abs_integral_halfSpaceTrace_neg_tangDQ_le hτ h (G' i) (w' i)).trans
        (mul_le_mul_of_nonneg_left (hw' i) (by positivity))
  have hsum_tri : |a0 + ∑ i : ι, ai i| ≤ |a0| + ∑ i : ι, |ai i| :=
    (abs_add_le a0 (∑ i : ι, ai i)).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have hsum_eq : 4 * ‖W1p.gradient G₀‖ * X + ∑ i : ι, 4 * ‖W1p.gradient (G' i)‖ * X =
      4 * (‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖) * X := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hR_bd : 4 * (‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖) * X ≤ 4 * R * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRG (by norm_num)) hX_nn
  exact hsum_tri.trans ((add_le_add hb0 hbi).trans (hsum_eq.le.trans hR_bd))

private lemma stepB_visc_lower_bound {ι : Type*} [Fintype ι]
    {a : E → E} (ha_cont : Continuous a)
    {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    {ν : ℝ} (hν : 0 < ν) {τ : E} (hτ : ‖τ‖ ≤ 1) {h : ℝ} (hh : h ≠ 0)
    (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    {R : ℝ} (hRu : ‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖ ≤ R) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let X := Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
      ∑ i : ι, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2)
    (ν / (2 * (1 + M ^ 2))) * X ^ 2 - 2 * ν * L * (1 + M) * R * X ≤
      ν * ((∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h u₀)) x)⟫_ℝ) +
        ∑ i : ι, ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h (u' i))) x)⟫_ℝ) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let Du₀ := tangDQ τ h u₀
  let Du' : ι → W1p volume H 2 := fun i => tangDQ τ h (u' i)
  let X := Real.sqrt (‖W1p.gradient Du₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2)
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  let δ : E → E := fun y => h⁻¹ • (a (y + h • τ) - a y)
  have hδ_cont : Continuous δ :=
    continuous_const.smul ((ha_cont.comp (continuous_id.add continuous_const)).sub ha_cont)
  have hδ_bd : ∀ y, ‖δ y‖ ≤ L := fun y => norm_diffQuot_le_of_lipschitz hL0 hL hτ hh y
  have hX0_le : ‖W1p.gradient Du₀‖ ≤ X := by
    have hsq : ‖W1p.gradient Du₀‖ ^ 2 ≤
        ‖W1p.gradient Du₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hXi_le : ∀ i : ι, ‖W1p.gradient (Du' i)‖ ≤ X := fun i => by
    have hsq : ‖W1p.gradient (Du' i)‖ ^ 2 ≤
        ‖W1p.gradient Du₀‖ ^ 2 + ∑ j : ι, ‖W1p.gradient (Du' j)‖ ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖W1p.gradient (Du' j)‖)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hcoerc : (ν / (2 * (1 + M ^ 2))) * X ^ 2 ≤
      ν * ((∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient Du₀ x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient Du₀ x)⟫_ℝ) +
      ∑ i : ι, ∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (Du' i) x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient (Du' i) x)⟫_ℝ) := by
    have hcomp : ∀ z : W1p volume H 2,
        ‖W1p.gradient z‖ ^ 2 ≤ 2 * (1 + M ^ 2) *
          ∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient z x),
            shearGrad (a (x.snd + h • τ)) (W1p.gradient z x)⟫_ℝ := fun z => by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient z), ← integral_const_mul]
      have hm := memLp_shearGrad_shift ha_cont hM (h • τ) (W1p.gradient z)
      refine integral_mono (Lp.memLp (W1p.gradient z)).norm.integrable_sq
        ((integrable_real_inner_of_memLp hm hm).const_mul _) fun x => ?_
      rw [real_inner_self_eq_norm_sq]
      calc ‖W1p.gradient z x‖ ^ 2
          ≤ 2 * (1 + ‖a (x.snd + h • τ)‖ ^ 2) *
              ‖shearGrad (a (x.snd + h • τ)) (W1p.gradient z x)‖ ^ 2 := norm_sq_le_shearGrad _ _
        _ ≤ 2 * (1 + M ^ 2) * ‖shearGrad (a (x.snd + h • τ)) (W1p.gradient z x)‖ ^ 2 := by
            gcongr; exact hM _
    have hsum := add_le_add (hcomp Du₀)
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp (Du' i))
    rw [← Finset.mul_sum, ← mul_add] at hsum
    have hXsq : X ^ 2 = ‖W1p.gradient Du₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [hXsq]
    have hden : 0 < 2 * (1 + M ^ 2) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hsum hν.le
    linarith only [hmul]
  have herr : ∀ z : W1p volume H 2,
      (∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h z) x),
        shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h z) x)⟫_ℝ) -
      2 * L * (1 + M) * ‖W1p.gradient z‖ * ‖W1p.gradient (tangDQ τ h z)‖ ≤
      ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient z x),
        shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h z)) x)⟫_ℝ := fun z => by
    rw [setIntegral_shearGrad_diffQuot ha_cont hM hL τ hh z (tangDQ τ h z)]
    have he1 := (abs_le.1 (abs_integral_shearGrad_err_left_le ha_cont hM0 hM hδ_cont hL0 hδ_bd
      (h • τ) z (tangDQ τ h z))).2
    have he2 : ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient z x),
        WithLp.toLp 2 ((0 : ℝ), (W1p.gradient (tangDQ τ h z) x).fst • δ x.snd)⟫_ℝ ≤
        L * (1 + M) * ‖W1p.gradient (tangDQ τ h z)‖ * ‖W1p.gradient z‖ := by
      have he2' := (abs_le.1 (abs_integral_shearGrad_err_left_le ha_cont hM0 hM hδ_cont hL0 hδ_bd 0
        (tangDQ τ h z) z)).2
      refine le_trans (le_of_eq ?_) he2'
      exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_comm, add_zero])
    dsimp only [δ] at he1 he2
    linarith only [he1, he2]
  have htot := add_le_add (herr u₀) (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => herr (u' i))
  have herr_sum : 2 * L * (1 + M) * ‖W1p.gradient u₀‖ * ‖W1p.gradient Du₀‖ +
      ∑ i : ι, 2 * L * (1 + M) * ‖W1p.gradient (u' i)‖ * ‖W1p.gradient (Du' i)‖ ≤
      2 * L * (1 + M) * R * X := by
    have h1 : 2 * L * (1 + M) * ‖W1p.gradient u₀‖ * ‖W1p.gradient Du₀‖ ≤
        2 * L * (1 + M) * ‖W1p.gradient u₀‖ * X := by gcongr
    have h2 : ∑ i : ι, 2 * L * (1 + M) * ‖W1p.gradient (u' i)‖ * ‖W1p.gradient (Du' i)‖ ≤
        ∑ i : ι, 2 * L * (1 + M) * ‖W1p.gradient (u' i)‖ * X :=
      Finset.sum_le_sum fun i _ => by gcongr; exact hXi_le i
    have h3 : 2 * L * (1 + M) * ‖W1p.gradient u₀‖ * X +
        ∑ i : ι, 2 * L * (1 + M) * ‖W1p.gradient (u' i)‖ * X =
        2 * L * (1 + M) * (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) * X := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have h4 : 2 * L * (1 + M) * (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) * X ≤
        2 * L * (1 + M) * R * X := by gcongr
    linarith only [h1, h2, h3, h4]
  rw [Finset.sum_sub_distrib] at htot
  dsimp only [Du₀, Du'] at htot hcoerc herr_sum ⊢
  have hstep1 :
      ((∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u₀) x),
          shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h u₀) x)⟫_ℝ) +
        ∑ i : ι, ∫ x in H, ⟪shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h (u' i)) x),
          shearGrad (a (x.snd + h • τ)) (W1p.gradient (tangDQ τ h (u' i)) x)⟫_ℝ) -
      2 * L * (1 + M) * R * X ≤
      (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₀ x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h u₀)) x)⟫_ℝ) +
        ∑ i : ι, ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (u' i) x),
          shearGrad (a x.snd) (W1p.gradient (-tangDQ τ (-h) (tangDQ τ h (u' i))) x)⟫_ℝ := by
    linarith only [htot, herr_sum]
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hν.le
  linarith only [hcoerc, hstep2]

/-- Step B: uniform-in-`h` tangential difference-quotient bound for `(∇u, p)`. -/
private lemma stokes_halfSpace_diffQuot_uniform_bound [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha_cont : Continuous a)
    {M L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, ‖a y‖ ≤ M)
    (hL0 : 0 ≤ L) (hL : ∀ y₁ y₂, ‖a y₁ - a y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
        (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
        (g : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))),
        IsWeakFlattenedStokes b a ν isDirichlet f₀ f' (W1p.value g) G₀ G' u₀ u' p →
        ∀ (τ : E), ‖τ‖ ≤ 1 → ∀ (h : ℝ), h ≠ 0 →
          let R := (‖W1p.gradient u₀‖ + ∑ i, ‖W1p.gradient (u' i)‖) + ‖p‖ +
            (‖f₀‖ + ∑ i, ‖f' i‖) + ‖W1p.gradient g‖ +
            (‖W1p.gradient G₀‖ + ∑ i, ‖W1p.gradient (G' i)‖)
          Real.sqrt (‖W1p.gradient (tangDQ τ h u₀)‖ ^ 2 +
            ∑ i, ‖W1p.gradient (tangDQ τ h (u' i))‖ ^ 2) ≤ K * R ∧
          ‖lpTangentialDiffQuot τ h p‖ ≤ K * R := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let c₀ : ℝ := ν / (2 * (1 + M ^ 2))
  have hc₀ : 0 < c₀ := by positivity
  let C_A1 : ℝ := 4 * Real.sqrt (1 + ‖a₀‖ ^ 2) * (ν * (1 + M) ^ 2)
  let C_A2 : ℝ := 4 * Real.sqrt (1 + ‖a₀‖ ^ 2) * (2 * ν * L * (1 + M) + L + 1)
  have hCA1 : 0 ≤ C_A1 := by positivity
  have hCA2 : 0 ≤ C_A2 := by positivity
  let C₁ : ℝ := 2 * ν * L * (1 + M) + L + 6 + (2 + L) * C_A1
  let C₂ : ℝ := (2 + L) * C_A2
  have hC2 : 0 ≤ C₂ := by positivity
  let K_X : ℝ := Real.sqrt (C₁ ^ 2 / c₀ ^ 2 + 2 * C₂ / c₀) + 1
  let K : ℝ := max K_X (C_A1 * K_X + C_A2 + 1)
  refine ⟨K, lt_of_lt_of_le (by positivity : (0 : ℝ) < K_X) (le_max_left _ _), ?_⟩
  intro f₀ f' g G₀ G' u₀ u' p hsol τ hτ h hh
  dsimp only
  let Du₀ := tangDQ τ h u₀
  let Du' : ι → W1p volume H 2 := fun i => tangDQ τ h (u' i)
  let Dp := lpTangentialDiffQuot τ h p
  let X := Real.sqrt (‖W1p.gradient Du₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2)
  let R := (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) + ‖p‖ +
    (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖W1p.gradient g‖ +
    (‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖)
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hs1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (u' i))
  have hs2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
  have hs3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (G' i))
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (W1p.gradient u₀), hs1, norm_nonneg p, norm_nonneg f₀, hs2,
      norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀), hs3]
  have hRu : ‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖ ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg p, norm_nonneg f₀, hs2, norm_nonneg (W1p.gradient g),
      norm_nonneg (W1p.gradient G₀), hs3]
  have hRp : ‖p‖ ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (W1p.gradient u₀), hs1, norm_nonneg f₀, hs2,
      norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀), hs3]
  have hRf : ‖f₀‖ + ∑ i : ι, ‖f' i‖ ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (W1p.gradient u₀), hs1, norm_nonneg p,
      norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀), hs3]
  have hRg : ‖W1p.gradient g‖ ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (W1p.gradient u₀), hs1, norm_nonneg p, norm_nonneg f₀, hs2,
      norm_nonneg (W1p.gradient G₀), hs3]
  have hRG : ‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖ ≤ R := by
    dsimp only [R]
    linarith only [norm_nonneg (W1p.gradient u₀), hs1, norm_nonneg p, norm_nonneg f₀, hs2,
      norm_nonneg (W1p.gradient g)]
  have hstepA : ‖Dp‖ ≤ C_A1 * X + C_A2 * R := by
    have hA := stokes_halfSpace_pressure_diffQuot_bound b ha_cont hM0 hM hL0 hL hosc hν
      isDirichlet f₀ f' (W1p.value g) G₀ G' u₀ u' p hsol hτ hh
    have hRsub : (‖W1p.gradient u₀‖ + ∑ i, ‖W1p.gradient (u' i)‖) + ‖p‖ +
        (‖f₀‖ + ∑ i, ‖f' i‖) ≤ R := by
      dsimp only [R]
      linarith only [norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀), hs3]
    have hA' : ‖Dp‖ ≤ C_A1 * X + C_A2 *
        ((‖W1p.gradient u₀‖ + ∑ i, ‖W1p.gradient (u' i)‖) + ‖p‖ + (‖f₀‖ + ∑ i, ‖f' i‖)) := by
      dsimp only [C_A1, C_A2, X, Du₀, Du', Dp]
      linarith only [hA]
    exact hA'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRsub hCA2))
  have hsol' := (isWeakFlattenedStokes_iff b a ν isDirichlet f₀ f' (W1p.value g) G₀ G' u₀ u' p).1
    hsol
  let v₀ := -tangDQ τ (-h) Du₀
  let v' : ι → W1p volume H 2 := fun i => -tangDQ τ (-h) (Du' i)
  have hweq := hsol'.2.1 v₀ v' (fun hD =>
    ⟨neg_tangDQ_mem_w1p0 τ (-h) (tangDQ_mem_w1p0 τ h (hsol'.1 hD).1),
     fun i => neg_tangDQ_mem_w1p0 τ (-h) (tangDQ_mem_w1p0 τ h ((hsol'.1 hD).2 i))⟩)
  have hX0_le : ‖W1p.gradient Du₀‖ ≤ X := by
    have hsq : ‖W1p.gradient Du₀‖ ^ 2 ≤
        ‖W1p.gradient Du₀‖ ^ 2 + ∑ i : ι, ‖W1p.gradient (Du' i)‖ ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hXi_le : ∀ i : ι, ‖W1p.gradient (Du' i)‖ ≤ X := fun i => by
    have hsq : ‖W1p.gradient (Du' i)‖ ^ 2 ≤
        ‖W1p.gradient Du₀‖ ^ 2 + ∑ j : ι, ‖W1p.gradient (Du' j)‖ ^ 2 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖W1p.gradient (Du' j)‖)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hvisc_low := stepB_visc_lower_bound ha_cont hM0 hM hL0 hL hν hτ hh u₀ u' hRu
  have hp_up := stepB_pressure_bound b ha_cont hM hL0 hL hτ hh g u₀ u' p hsol'.2.2
    (R := R) (X := X) hR_nn
    (by linarith only [hRu, norm_nonneg (W1p.gradient u₀)]) hRp hRg
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hf_up := stepB_rhs_bound hτ h f₀ f' Du₀ Du' hX_nn hRf hX0_le hXi_le
  have hG_up := stepB_trace_bound hτ h G₀ G' Du₀ Du' hX_nn hRG hX0_le hXi_le
  have hquad : c₀ * X ^ 2 ≤ C₁ * R * X + C₂ * R ^ 2 := by
    have h1 := le_abs_self (∫ x in H, p x * shearDiv b (a x.snd)
      (W1p.gradient v₀ x) (fun i => W1p.gradient (v' i) x))
    have h2 := le_abs_self ((∫ x in H, f₀ x * W1p.value v₀ x) +
      ∑ i : ι, ∫ x in H, f' i x * W1p.value (v' i) x)
    have h3 := (le_abs_self ((∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G₀ y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v₀ y) +
      ∑ i : ι, ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (G' i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (v' i) y)).trans hG_up
    have h4 : (2 + L) * R * ‖Dp‖ ≤ (2 + L) * R * (C_A1 * X + C_A2 * R) :=
      mul_le_mul_of_nonneg_left hstepA (by positivity)
    dsimp only [c₀, C₁, C₂, v₀, v', Du₀, Du', Dp, X] at hvisc_low hweq h1 hp_up h2 hf_up h3 h4 ⊢
    linarith only [hvisc_low, hweq, h1, hp_up, h2, hf_up, h3, h4]
  have hX_le : X ≤ K_X * R := quad_bound_aux hc₀ hC2 hX_nn hR_nn hquad
  have hDp_le : ‖Dp‖ ≤ (C_A1 * K_X + C_A2 + 1) * R := by
    have h1 := hstepA.trans (add_le_add (mul_le_mul_of_nonneg_left hX_le hCA1) le_rfl)
    linarith only [h1, hR_nn]
  exact ⟨hX_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_nn),
    hDp_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn)⟩

private lemma exists_weakLineDeriv_lp_of_tangDQ_bound (τ : E) {C : ℝ} (hC : 0 ≤ C)
    (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hb : ∀ h : ℝ, h ≠ 0 → ‖lpTangentialDiffQuot τ h p‖ ≤ C) :
    ∃ dp : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))),
      ‖dp‖ ≤ C ∧ HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
        (p : WithLp 2 (ℝ × E) → ℝ) (dp : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), τ)) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  have hloc : LocallyIntegrableOn (p : WithLp 2 (ℝ × E) → ℝ)
      (H : Set (WithLp 2 (ℝ × E))) volume := by
    rw [locallyIntegrableOn_iff H.isOpen.isLocallyClosed]
    intro K hKH hK
    let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact ((Lp.memLp p).mono_measure (Measure.restrict_mono hKH le_rfl)).integrable one_le_two
  refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    hloc (WithLp.toLp 2 ((0 : ℝ), τ)) hC fun K hKH _ => ?_
  refine Filter.Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hae : (fun x : WithLp 2 (ℝ × E) =>
      t⁻¹ * (p (x + t • WithLp.toLp 2 ((0 : ℝ), τ)) - p x)) =ᵐ[volume.restrict K]
      (lpTangentialDiffQuot τ t p : WithLp 2 (ℝ × E) → ℝ) := by
    have hpos : t • WithLp.toLp 2 ((0 : ℝ), τ) = WithLp.toLp 2 ((0 : ℝ), t • τ) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    have h1 := (coeFn_lpTangentialDiffQuot_ae τ t p).filter_mono
      (ae_mono (Measure.restrict_mono hKH le_rfl))
    exact h1.mono fun x hx => by rw [hx, hpos]
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (lpTangentialDiffQuot τ t p) 2 (volume.restrict K)
      ≤ eLpNorm (lpTangentialDiffQuot τ t p) 2 μH :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hKH le_rfl)
    _ = ENNReal.ofReal ‖lpTangentialDiffQuot τ t p‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hb t ht)

private lemma exists_weakLineDeriv_w1p_of_tangDQ_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (τ : E) {C : ℝ} (hC : 0 ≤ C)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hb : ∀ h : ℝ, h ≠ 0 → ‖W1p.gradient (tangDQ τ h u)‖ ≤ C) :
    ∃ (du : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
        (W1p.value u : WithLp 2 (ℝ × E) → ℝ)
        (W1p.value du : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), τ)) ∧
      ‖W1p.value du‖ ≤ ‖τ‖ * ‖W1p.gradient u‖ ∧
      ‖W1p.gradient du‖ ≤ (Fintype.card (Option ι) : ℝ) * C := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let vτ := WithLp.toLp 2 ((0 : ℝ), τ)
  let bF := halfSpaceBasis b
  let uτ : Lp ℝ 2 μH := (innerSL ℝ vτ).compLpL 2 μH (W1p.gradient u)
  have huτ_ae : (uτ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] fun x => ⟪W1p.gradient u x, vτ⟫_ℝ :=
    ((innerSL ℝ vτ).coeFn_compLpL (μ := μH) (W1p.gradient u)).mono fun x hx => by
      change ((innerSL ℝ vτ).compLpL 2 μH (W1p.gradient u)) x = ⟪W1p.gradient u x, vτ⟫_ℝ
      rw [hx]; dsimp only; rw [innerSL_apply_apply, real_inner_comm]
  have huτ_norm : ‖uτ‖ ≤ ‖τ‖ * ‖W1p.gradient u‖ := by
    have hv_norm : ‖vτ‖ = ‖τ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp [vτ]
    calc ‖uτ‖ ≤ ‖(innerSL ℝ vτ).compLpL 2 μH‖ * ‖W1p.gradient u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖innerSL ℝ vτ‖ * ‖W1p.gradient u‖ := by
          gcongr; exact ContinuousLinearMap.norm_compLpL_le _
      _ ≤ ‖vτ‖ * ‖W1p.gradient u‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm vτ y
      _ = ‖τ‖ * ‖W1p.gradient u‖ := by rw [hv_norm]
  have hcomp : ∀ o : Option ι, ∃ d : Lp ℝ 2 μH,
      ‖d‖ ≤ C ∧ HasWeakLineDerivOn volume H (uτ : WithLp 2 (ℝ × E) → ℝ) d (bF o) := fun o => by
    let go : Lp ℝ 2 μH := (innerSL ℝ (bF o)).compLpL 2 μH (W1p.gradient u)
    have hgo_ae : (go : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH] fun x => ⟪W1p.gradient u x, bF o⟫_ℝ :=
      ((innerSL ℝ (bF o)).coeFn_compLpL (μ := μH) (W1p.gradient u)).mono fun x hx => by
        change ((innerSL ℝ (bF o)).compLpL 2 μH (W1p.gradient u)) x = ⟪W1p.gradient u x, bF o⟫_ℝ
        rw [hx]; dsimp only; rw [innerSL_apply_apply, real_inner_comm]
    have hdq_go : ∀ h : ℝ, h ≠ 0 → ‖lpTangentialDiffQuot τ h go‖ ≤ C := fun h hh => by
      have hpos : h • vτ = WithLp.toLp 2 ((0 : ℝ), h • τ) := by
        apply WithLp.ofLp_injective 2; ext <;> simp [vτ]
      have hmp := measurePreserving_tangential_normalHalfSpace τ h
      have hae : (lpTangentialDiffQuot τ h go : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH]
          fun x => ⟪W1p.gradient (tangDQ τ h u) x, bF o⟫_ℝ := by
        filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h go, hgo_ae,
          hmp.quasiMeasurePreserving.ae_eq_comp hgo_ae,
          W1p.gradient_differenceQuotient_ae le_rfl vτ h
            (mapsTo_tangential_normalHalfSpace τ h) u] with x h1 h2 h3 h4
        have h3' : go (x + WithLp.toLp 2 ((0 : ℝ), h • τ)) =
            ⟪W1p.gradient u (x + WithLp.toLp 2 ((0 : ℝ), h • τ)), bF o⟫_ℝ := h3
        rw [h1, h2, h3', h4, hpos, inner_smul_left, RCLike.conj_to_real, inner_sub_left]
      have hle : ‖lpTangentialDiffQuot τ h go‖ ≤ ‖W1p.gradient (tangDQ τ h u)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq,
          ← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
          (Lp.memLp _).norm.integrable_sq ?_
        filter_upwards [hae] with x hx
        rw [hx, Real.norm_eq_abs]
        have hin : |⟪W1p.gradient (tangDQ τ h u) x, bF o⟫_ℝ| ≤ ‖W1p.gradient (tangDQ τ h u) x‖ := by
          calc |⟪W1p.gradient (tangDQ τ h u) x, bF o⟫_ℝ|
              ≤ ‖W1p.gradient (tangDQ τ h u) x‖ * ‖bF o‖ := abs_real_inner_le_norm _ _
            _ = ‖W1p.gradient (tangDQ τ h u) x‖ := by rw [bF.orthonormal.1 o, mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) hin 2
      exact hle.trans (hb h hh)
    obtain ⟨d, hd_norm, hd_weak⟩ := exists_weakLineDeriv_lp_of_tangDQ_bound τ hC go hdq_go
    have hd_comm : HasWeakLineDerivOn volume H (fun x => ⟪W1p.gradient u x, vτ⟫_ℝ) d (bF o) :=
      W1p.hasWeakLineDerivOn_inner_gradient_comm (hd_weak.congr_ae hgo_ae)
    exact ⟨d, hd_norm, hd_comm.congr_ae huτ_ae.symm⟩
  choose d hd_norm hd_weak using hcomp
  let G : Lp (WithLp 2 (ℝ × E)) 2 μH :=
    ∑ o : Option ι, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH (d o)
  have hG_ae : (G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => ∑ o : Option ι, d o x • bF o := by
    have hall : ∀ᵐ x ∂μH, ∀ o ∈ (Finset.univ : Finset (Option ι)),
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH (d o) :
          WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x = d o x • bF o :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun o _ =>
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).coeFn_compLpL (μ := μH) (d o)).mono
          fun x hx => by simpa using hx
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset (Option ι))
        (fun o => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH (d o)),
      hall] with x hs h1
    rw [hs, Finset.sum_apply]
    exact Finset.sum_congr rfl fun o ho => h1 o ho
  have hfd : HasWeakFDerivOn volume H (uτ : WithLp 2 (ℝ × E) → ℝ)
      (fun x => innerSL ℝ (G x)) := by
    classical
    refine bF.toBasis.hasWeakFDerivOn_of_forall (hd_weak none).locallyIntegrableOn fun o => ?_
    refine (hd_weak o).congr_ae_deriv (hG_ae.mono fun x hx => ?_)
    have hproj : ⟪G x, bF o⟫_ℝ = d o x := by
      rw [hx, sum_inner]
      have hterm : ∀ j : Option ι,
          ⟪d j x • bF j, bF o⟫_ℝ = if j = o then d o x else 0 := fun j => by
        rw [inner_smul_left, RCLike.conj_to_real]
        by_cases hjo : j = o
        · subst hjo; simp [bF.orthonormal.1 j]
        · simp [hjo, bF.orthonormal.2 hjo]
      simp [hterm]
    simpa [innerSL_apply_apply] using hproj.symm
  have hD_mem : MemLp (fun x => innerSL ℝ (G x)) 2 μH :=
    (Lp.memLp G).of_le
      ((innerSL ℝ (E := WithLp 2 (ℝ × E))).continuous.comp_aestronglyMeasurable
        (Lp.memLp G).aestronglyMeasurable)
      (.of_forall fun x => by rw [innerSL_apply_norm])
  obtain ⟨du, hdu_val, hdu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (Lp.memLp uτ) hD_mem hfd
  have hdu_grad_eq : (W1p.gradient du : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH] G :=
    hdu_grad.mono fun x hx => hx.trans (by
      apply (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).injective
      ext y; simp [InnerProductSpace.toDual_apply_apply])
  have hdu_norm_grad : ‖W1p.gradient du‖ ≤ (Fintype.card (Option ι) : ℝ) * C := by
    rw [Lp.ext hdu_grad_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ o : Option ι,
          ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH (d o)‖
        ≤ ∑ o : Option ι, ‖d o‖ := Finset.sum_le_sum fun o _ => by
          have hop : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
            simp [norm_smul, bF.orthonormal.1 o]
          calc ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH (d o)‖
              ≤ ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)).compLpL 2 μH‖ * ‖d o‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bF o)‖ * ‖d o‖ := by
                gcongr; exact ContinuousLinearMap.norm_compLpL_le _
            _ ≤ 1 * ‖d o‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
            _ = ‖d o‖ := one_mul _
      _ ≤ ∑ _o : Option ι, C := Finset.sum_le_sum fun o _ => hd_norm o
      _ = (Fintype.card (Option ι) : ℝ) * C := by simp
  refine ⟨du, ?_, ?_, hdu_norm_grad⟩
  · have hw : HasWeakLineDerivOn volume H (W1p.value u) (fun x => ⟪W1p.gradient u x, vτ⟫_ℝ) vτ := by
      simpa [innerSL_apply_apply] using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn vτ
    exact hw.congr_ae_deriv (huτ_ae.symm.trans hdu_val.symm)
  · rw [Lp.ext hdu_val]; exact huτ_norm

/-- **Half-space Stokes tangential regularity**: under `IsBoundedContDiffVec b 1 a` and small
oscillation `∀ y, ‖a y - a₀‖ ≤ 1 / 4`, every weak flattened Stokes solution `(u₀, u', p)` on
`H = normalHalfSpace 0` (Dirichlet or Neumann) has tangential weak derivatives
`∂_{b γ} u₀, ∂_{b γ} (u' i) ∈ H¹(H)` and `∂_{b γ} p ∈ L²(H)` with a uniform estimate. -/
theorem stokes_halfSpace_tangential_regularity [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha : IsBoundedContDiffVec b 1 a)
    (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4) {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
        (f' : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
        (g : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
        (p : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))),
        IsWeakFlattenedStokes b a ν isDirichlet f₀ f' (W1p.value g) G₀ G' u₀ u' p →
        ∃ (du₀ : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
          (du' : ι → ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
          (dp : ι → Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))),
          (∀ γ, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
            (W1p.value u₀ : WithLp 2 (ℝ × E) → ℝ)
            (W1p.value (du₀ γ) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) ∧
          (∀ γ i, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
            (W1p.value (u' i) : WithLp 2 (ℝ × E) → ℝ)
            (W1p.value (du' γ i) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) ∧
          (∀ γ, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
            (p : WithLp 2 (ℝ × E) → ℝ)
            (dp γ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) ∧
          (∑ γ, ‖du₀ γ‖) + (∑ γ, ∑ i, ‖du' γ i‖) + (∑ γ, ‖dp γ‖) ≤
            C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
              (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖) := by
  obtain ⟨M, hM0, hM⟩ := ha.bounded
  obtain ⟨L, hL0, hL⟩ := ha.lipschitz
  obtain ⟨K, hK0, hK⟩ := stokes_halfSpace_diffQuot_uniform_bound b ha.continuous
    hM0 hM hL0 hL hosc hν isDirichlet
  let d : ℝ := (Fintype.card (Option ι) : ℝ)
  let n : ℝ := (Fintype.card ι : ℝ)
  let C : ℝ := (n + 1) * ((n + 1) * (1 + d * K) + K) + 1
  refine ⟨C, by positivity, fun f₀ f' g G₀ G' u₀ u' p hsol => ?_⟩
  let R := (‖W1p.gradient u₀‖ + ∑ i : ι, ‖W1p.gradient (u' i)‖) + ‖p‖ +
    (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖W1p.gradient g‖ +
    (‖W1p.gradient G₀‖ + ∑ i : ι, ‖W1p.gradient (G' i)‖)
  let Rfull := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i : ι, ‖G' i‖) +
    (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (u' i))
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (G' i))
    linarith [norm_nonneg (W1p.gradient u₀), norm_nonneg p, norm_nonneg f₀,
      norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀)]
  have hR_le : R ≤ Rfull := by
    have hgu0 : ‖W1p.gradient u₀‖ ≤ ‖u₀‖ := W1p.norm_gradient_le u₀
    have hgui : ∑ i : ι, ‖W1p.gradient (u' i)‖ ≤ ∑ i : ι, ‖u' i‖ :=
      Finset.sum_le_sum fun i _ => W1p.norm_gradient_le (u' i)
    have hgg : ‖W1p.gradient g‖ ≤ ‖g‖ := W1p.norm_gradient_le g
    have hgG0 : ‖W1p.gradient G₀‖ ≤ ‖G₀‖ := W1p.norm_gradient_le G₀
    have hgGi : ∑ i : ι, ‖W1p.gradient (G' i)‖ ≤ ∑ i : ι, ‖G' i‖ :=
      Finset.sum_le_sum fun i _ => W1p.norm_gradient_le (G' i)
    dsimp only [R, Rfull]
    linarith
  have hKR : 0 ≤ K * R := mul_nonneg hK0.le hR_nn
  have hb_norm : ∀ γ : ι, ‖b γ‖ ≤ 1 := fun γ => le_of_eq (b.orthonormal.1 γ)
  have hdu0_ex : ∀ γ : ι, ∃ du : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2,
      HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
        (W1p.value u₀ : WithLp 2 (ℝ × E) → ℝ)
        (W1p.value du : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) ∧
      ‖W1p.value du‖ ≤ ‖b γ‖ * ‖W1p.gradient u₀‖ ∧
      ‖W1p.gradient du‖ ≤ d * (K * R) := fun γ =>
    exists_weakLineDeriv_w1p_of_tangDQ_bound b (b γ) hKR u₀ fun h hh => by
      have hbnd := (hK f₀ f' g G₀ G' u₀ u' p hsol (b γ) (hb_norm γ) h hh).1
      have hsq : ‖W1p.gradient (tangDQ (b γ) h u₀)‖ ^ 2 ≤
          ‖W1p.gradient (tangDQ (b γ) h u₀)‖ ^ 2 +
            ∑ i : ι, ‖W1p.gradient (tangDQ (b γ) h (u' i))‖ ^ 2 :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans hbnd
  have hdu'_ex : ∀ γ i : ι, ∃ du : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2,
      HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
        (W1p.value (u' i) : WithLp 2 (ℝ × E) → ℝ)
        (W1p.value du : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) ∧
      ‖W1p.value du‖ ≤ ‖b γ‖ * ‖W1p.gradient (u' i)‖ ∧
      ‖W1p.gradient du‖ ≤ d * (K * R) := fun γ i =>
    exists_weakLineDeriv_w1p_of_tangDQ_bound b (b γ) hKR (u' i) fun h hh => by
      have hbnd := (hK f₀ f' g G₀ G' u₀ u' p hsol (b γ) (hb_norm γ) h hh).1
      have hsq : ‖W1p.gradient (tangDQ (b γ) h (u' i))‖ ^ 2 ≤
          ‖W1p.gradient (tangDQ (b γ) h u₀)‖ ^ 2 +
            ∑ j : ι, ‖W1p.gradient (tangDQ (b γ) h (u' j))‖ ^ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖W1p.gradient (tangDQ (b γ) h (u' j))‖)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
      exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans hbnd
  have hdp_ex : ∀ γ : ι, ∃ dp : Lp ℝ 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))),
      ‖dp‖ ≤ K * R ∧
      HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
        (p : WithLp 2 (ℝ × E) → ℝ) (dp : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) :=
    fun γ => exists_weakLineDeriv_lp_of_tangDQ_bound (b γ) hKR p fun h hh =>
      (hK f₀ f' g G₀ G' u₀ u' p hsol (b γ) (hb_norm γ) h hh).2
  let du₀ := fun γ => (hdu0_ex γ).choose
  let du' := fun γ i => (hdu'_ex γ i).choose
  let dp := fun γ => (hdp_ex γ).choose
  have hw1p_norm : ∀ z : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2, ‖z‖ ≤ ‖W1p.value z‖ + ‖W1p.gradient z‖ := fun z => by
    have hsq : ‖z‖ ^ 2 ≤ (‖W1p.value z‖ + ‖W1p.gradient z‖) ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      nlinarith [norm_nonneg (W1p.value z), norm_nonneg (W1p.gradient z)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hdu0_bd : ∀ γ : ι, ‖du₀ γ‖ ≤ (1 + d * K) * R := fun γ => by
    have hv : ‖W1p.value (du₀ γ)‖ ≤ ‖W1p.gradient u₀‖ := by
      have hv0 := (hdu0_ex γ).choose_spec.2.1
      have hbg : ‖b γ‖ = 1 := b.orthonormal.1 γ
      exact hv0.trans (by rw [hbg, one_mul])
    have hg := (hdu0_ex γ).choose_spec.2.2
    have hu0R : ‖W1p.gradient u₀‖ ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (u' i))
      have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (W1p.gradient (G' i))
      linarith [norm_nonneg p, norm_nonneg f₀, norm_nonneg (W1p.gradient g),
        norm_nonneg (W1p.gradient G₀)]
    calc ‖du₀ γ‖ ≤ ‖W1p.value (du₀ γ)‖ + ‖W1p.gradient (du₀ γ)‖ := hw1p_norm _
      _ ≤ R + d * (K * R) := add_le_add (hv.trans hu0R) hg
      _ = (1 + d * K) * R := by ring
  have hdu'_bd : ∀ γ i : ι, ‖du' γ i‖ ≤ (1 + d * K) * R := fun γ i => by
    have hv : ‖W1p.value (du' γ i)‖ ≤ ‖W1p.gradient (u' i)‖ := by
      have hv0 := (hdu'_ex γ i).choose_spec.2.1
      have hbg : ‖b γ‖ = 1 := b.orthonormal.1 γ
      exact hv0.trans (by rw [hbg, one_mul])
    have hg := (hdu'_ex γ i).choose_spec.2.2
    have huiR : ‖W1p.gradient (u' i)‖ ≤ R := by
      have h1 : ‖W1p.gradient (u' i)‖ ≤ ∑ j : ι, ‖W1p.gradient (u' j)‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (W1p.gradient (u' j))) (Finset.mem_univ i)
      dsimp only [R]
      have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (f' j)
      have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (W1p.gradient (G' j))
      linarith [norm_nonneg (W1p.gradient u₀), norm_nonneg p, norm_nonneg f₀,
        norm_nonneg (W1p.gradient g), norm_nonneg (W1p.gradient G₀)]
    calc ‖du' γ i‖ ≤ ‖W1p.value (du' γ i)‖ + ‖W1p.gradient (du' γ i)‖ := hw1p_norm _
      _ ≤ R + d * (K * R) := add_le_add (hv.trans huiR) hg
      _ = (1 + d * K) * R := by ring
  refine ⟨du₀, du', dp, fun γ => (hdu0_ex γ).choose_spec.1,
    fun γ i => (hdu'_ex γ i).choose_spec.1, fun γ => (hdp_ex γ).choose_spec.2, ?_⟩
  have hs1 : ∑ γ : ι, ‖du₀ γ‖ ≤ n * ((1 + d * K) * R) := by
    calc ∑ γ : ι, ‖du₀ γ‖ ≤ ∑ _γ : ι, ((1 + d * K) * R) := Finset.sum_le_sum fun γ _ => hdu0_bd γ
      _ = n * ((1 + d * K) * R) := by simp [n]
  have hs2 : ∑ γ : ι, ∑ i : ι, ‖du' γ i‖ ≤ n * (n * ((1 + d * K) * R)) := by
    calc ∑ γ : ι, ∑ i : ι, ‖du' γ i‖
        ≤ ∑ _γ : ι, ∑ _i : ι, ((1 + d * K) * R) :=
          Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun i _ => hdu'_bd γ i
      _ = n * (n * ((1 + d * K) * R)) := by simp [n]
  have hs3 : ∑ γ : ι, ‖dp γ‖ ≤ n * (K * R) := by
    calc ∑ γ : ι, ‖dp γ‖ ≤ ∑ _γ : ι, (K * R) :=
          Finset.sum_le_sum fun γ _ => (hdp_ex γ).choose_spec.1
      _ = n * (K * R) := by simp [n]
  have hsum_R : (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (∑ γ : ι, ‖dp γ‖) ≤ C * R := by
    have hcoeff : n * ((1 + d * K) * R) + n * (n * ((1 + d * K) * R)) + n * (K * R) =
        (n * ((n + 1) * (1 + d * K) + K)) * R := by ring
    have hleC : n * ((n + 1) * (1 + d * K) + K) ≤ C := by
      dsimp only [C]
      have hpos : 0 ≤ (n + 1) * (1 + d * K) + K := by positivity
      nlinarith
    calc (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (∑ γ : ι, ‖dp γ‖)
        ≤ n * ((1 + d * K) * R) + n * (n * ((1 + d * K) * R)) + n * (K * R) :=
          add_le_add (add_le_add hs1 hs2) hs3
      _ = (n * ((n + 1) * (1 + d * K) + K)) * R := hcoeff
      _ ≤ C * R := mul_le_mul_of_nonneg_right hleC hR_nn
  exact hsum_R.trans (mul_le_mul_of_nonneg_left hR_le (by positivity))

end TangentialRegularity

end TauCeti.PDE
