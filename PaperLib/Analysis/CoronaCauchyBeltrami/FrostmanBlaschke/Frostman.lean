/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic

/-!
# Frostman Shifts and Stolz Angles on Bounded Analytic Functions

Frostman shifts $B_w = (B - w)/(1 - \bar{w} B)$ with quantitative supremum-norm perturbation bounds,
Stolz angles $\Gamma_\alpha(\zeta)$, finite Stolz-union zero containment, non-covering of the open
unit disc by finite unions of Stolz angles, and real-zero containment in $\Gamma_2(-1) \cup
\Gamma_2(1)$ on $H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`), proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Complex.frostmanShift`: the Frostman shift $B_w = (B - w)/(1 - \bar{w} B)$ in
  $H^\infty_b(B(0, 1))$ for $\|B\| \le 1$ and $w \in B(0, 1)$.
- `PaperLib.Complex.stolzAngle`: the Stolz angle $\Gamma_\alpha(\zeta) = \{z \in B(0, 1) :
  \|z - \zeta\| < \alpha(1 - \|z\|)\}$.
- `PaperLib.Complex.HasZerosInFiniteStolzUnion`: predicate stating that all interior zeros of
  $B \in H^\infty_b(B(0, 1))$ lie in a finite union of Stolz angles with unimodular vertices.

## Main results

- `PaperLib.Complex.isBoundedHolomorphicOn_frostmanShiftMap`,
  `PaperLib.Complex.coe_frostmanShift_apply`, `PaperLib.Complex.norm_frostmanShift_le_one`,
  `PaperLib.Complex.norm_sub_frostmanShift_le`: bounded holomorphicity, evaluation, unit-ball
  invariance, and the perturbation bound $\|B - B_w\| \le 2\|w\|/(1 - \|w\|)$.
- `PaperLib.Complex.isCarlesonNewmanBlaschke_frostmanShift_hInftyCoord`,
  `PaperLib.Complex.not_isCarlesonNewmanBlaschke_frostmanShift_zero`: Carleson–Newman behavior of
  Frostman shifts of the coordinate function and failure for the zero element.
- `PaperLib.Complex.mem_stolzAngle_iff`, `PaperLib.Complex.hasZerosInFiniteStolzUnion_iff`,
  `PaperLib.Complex.ofReal_mem_stolzAngle_neg_one_union_one`,
  `PaperLib.Complex.zero_mem_stolzAngle_one_two`,
  `PaperLib.Complex.hasZerosInFiniteStolzUnion_hInftyCoord`,
  `PaperLib.Complex.exists_mem_ball_notMem_iUnion_stolzAngle`,
  `PaperLib.Complex.not_hasZerosInFiniteStolzUnion_zero`,
  `PaperLib.Complex.hasZerosInFiniteStolzUnion_of_im_eq_zero`: Stolz-angle membership, real-line
  inclusion in $\Gamma_2(-1) \cup \Gamma_2(1)$, non-covering of $B(0, 1)$, and real-zero
  containment.

## References

- J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007 (doi:10.1007/0-387-49763-3).
- R. Mortini and A. Nicolau, *Frostman shifts of inner functions*, J. Anal. Math. **92** (2004),
  285–326 (doi:10.1007/bf02787765).
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Finite Blaschke Products and Their Connections*,
  Springer, 2018 (doi:10.1007/978-3-319-78247-8).
-/

public section

open Set Metric Complex
open scoped ComplexConjugate

namespace PaperLib.Complex

section FrostmanShifts

/-- Pointwise Frostman shift map $z \mapsto (B(z) - w)/(1 - \bar{w} B(z))$ extended by zero outside
$B(0, 1)$, shown to be bounded holomorphic on $B(0, 1)$ when $\|B\| \le 1$. -/
theorem isBoundedHolomorphicOn_frostmanShiftMap (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ (bcfZeroExtend B.val z - w.val) / (1 -
          starRingEnd ℂ w.val * bcfZeroExtend B.val z)) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have hB_le : ∀ z : ℂ, ‖bcfZeroExtend B.val z‖ ≤ 1 := fun z ↦
    (norm_bcfZeroExtend_le_norm B z).trans hB
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ w.val * bcfZeroExtend B.val z ≠ 0 :=
    fun z _ ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hB_le z) hw_lt
  refine ⟨(B.property.sub (differentiableOn_const w.val)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul B.property)) hden_ne,
    1, zero_le_one, fun z _ ↦ ?_⟩
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one (hB_le z) hw_lt
  rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
  nlinarith [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (bcfZeroExtend B.val z) w.val,
    mul_nonneg (sub_nonneg.mpr
      (show ‖bcfZeroExtend B.val z‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) (hB_le z)))
      (sub_nonneg.mpr (show ‖w.val‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hw_lt.le))]

/-- The *Frostman shift* $B_w(z) := \frac{B(z) - w}{1 - \bar{w} B(z)}$ of $B \in
H^\infty_b(B(0, 1))$ ($\|B\| \le 1$) at $w \in B(0, 1)$. -/
@[expose] noncomputable def frostmanShift (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_frostmanShiftMap w B hB)

/-- Explicit construction of `PaperLib.Complex.frostmanShift`. -/
theorem frostmanShift_def (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) :
    frostmanShift w B hB = toHInftyBanachAlg (isBoundedHolomorphicOn_frostmanShiftMap w B hB) := rfl

/-- Pointwise evaluation of `PaperLib.Complex.frostmanShift` on $B(0, 1)$. -/
@[simp, grind =]
theorem coe_frostmanShift_apply (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) (z : ball (0 : ℂ) 1) :
    (frostmanShift w B hB).val z = (B.val z - w.val) / (1 - starRingEnd ℂ w.val * B.val z) := by
  rw [frostmanShift_def, coe_toHInftyBanachAlg_apply, bcfZeroExtend_of_mem _ z.property]

/-- Every Frostman shift satisfies $\|B_w\| \le 1$. -/
theorem norm_frostmanShift_le_one (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) : ‖frostmanShift w B hB‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
  change ‖(frostmanShift w B hB).val z‖ ≤ 1; rw [coe_frostmanShift_apply]
  have hw_lt := mem_ball_zero_iff.mp w.property
  have hBz := (BoundedContinuousFunction.norm_coe_le_norm B.val z).trans hB
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hBz hw_lt
  rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
  nlinarith [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (B.val z) w.val,
    mul_nonneg (sub_nonneg.mpr (show ‖B.val z‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hBz))
      (sub_nonneg.mpr (show ‖w.val‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hw_lt.le))]

/-- Quantitative Frostman perturbation bound: for every $w \in B(0, 1)$ and every $B \in
H^\infty_b(B(0, 1))$ with $\|B\| \le 1$, $\|B - B_w\| \le \frac{2\|w\|}{1 - \|w\|}$. -/
theorem norm_sub_frostmanShift_le (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) :
    ‖B - frostmanShift w B hB‖ ≤ 2 * ‖w.val‖ / (1 - ‖w.val‖) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have h1w_pos : 0 < 1 - ‖w.val‖ := sub_pos.mpr hw_lt
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z ↦ ?_
  change ‖B.val z - (frostmanShift w B hB).val z‖ ≤ 2 * ‖w.val‖ / (1 - ‖w.val‖)
  rw [coe_frostmanShift_apply]
  have hBz : ‖B.val z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm B.val z).trans hB
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hBz hw_lt
  have hden_ge : 1 - ‖w.val‖ ≤ ‖1 - starRingEnd ℂ w.val * B.val z‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ w.val * B.val z) (-(starRingEnd ℂ w.val * B.val z))
    rw [show (1 - starRingEnd ℂ w.val * B.val z) - (-(starRingEnd ℂ w.val * B.val z)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul_of_nonneg_left hBz (norm_nonneg w.val)]
  have halg : B.val z - (B.val z - w.val) / (1 - starRingEnd ℂ w.val * B.val z) =
      (w.val - starRingEnd ℂ w.val * (B.val z) ^ 2) / (1 - starRingEnd ℂ w.val * B.val z) := by
    rw [sub_div' (norm_ne_zero_iff.mp hden_pos.ne')]; congr 1; ring
  have hnum_le : ‖w.val - starRingEnd ℂ w.val * (B.val z) ^ 2‖ ≤ 2 * ‖w.val‖ := by
    have hsq : ‖B.val z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hBz
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_conj, norm_pow]
      linarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg w.val)])
  rw [halg, norm_div, div_le_div_iff₀ hden_pos h1w_pos]
  exact (mul_le_mul_of_nonneg_right hnum_le h1w_pos.le).trans
    (mul_le_mul_of_nonneg_left hden_ge (by positivity))

/-- The coordinate element `hInftyCoord` has Carleson–Newman (in fact interpolating) Frostman shifts
at every $w \in B(0, 1)$. -/
theorem isCarlesonNewmanBlaschke_frostmanShift_hInftyCoord (w : ball (0 : ℂ) 1) :
    IsCarlesonNewmanBlaschke (frostmanShift w hInftyCoord norm_hInftyCoord.le) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have heq : frostmanShift w hInftyCoord norm_hInftyCoord.le =
      finiteBlaschkeHInfty 1 (A := ({w.val} : Finset ℂ).val)
        (by intro a ha; rw [Finset.mem_singleton.mp (Finset.mem_val.mp ha)]; exact hw_lt) := by
    apply Subtype.ext; ext z
    rw [coe_frostmanShift_apply, coe_hInftyCoord_apply, coe_finiteBlaschkeHInfty_apply,
      Finset.singleton_val, blaschkeProduct_singleton, blaschkeFactor_def, Circle.coe_one,
      one_mul]
  rw [heq]; exact (isInterpolatingBlaschkeElement_singleton 1 hw_lt).isCarlesonNewmanBlaschke

/-- Every Frostman shift of the zero element `0` fails to be Carleson–Newman Blaschke. -/
theorem not_isCarlesonNewmanBlaschke_frostmanShift_zero (w : ball (0 : ℂ) 1) :
    ¬ IsCarlesonNewmanBlaschke (frostmanShift w 0 (by rw [norm_zero]; exact zero_le_one)) := by
  intro hcnbp; by_cases hw0 : w.val = 0
  · exact not_isCarlesonNewmanBlaschke_zero ((show frostmanShift w 0 _ = 0 by
      apply Subtype.ext; ext z; simp [coe_frostmanShift_apply, hw0]) ▸ hcnbp)
  · obtain ⟨u, hu⟩ := hcnbp.exists_algebraMap_of_forall_ne_zero fun z ↦ by
      rw [coe_frostmanShift_apply]
      change ((0 : ℂ) - w.val) / (1 - starRingEnd ℂ w.val * 0) ≠ 0; simpa using hw0
    have hval := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      f.val ⟨0, mem_ball_self zero_lt_one⟩) hu
    rw [coe_frostmanShift_apply] at hval
    have hval' : -w.val = (u : ℂ) := by simpa [Algebra.algebraMap_eq_smul_one] using hval
    exact (mem_ball_zero_iff.mp w.property).ne (by rw [← norm_neg, hval', Circle.norm_coe])

end FrostmanShifts

section StolzAngles

/-- The *Stolz angle* $\Gamma_\alpha(\zeta) := \{z \in B(0, 1) : \|z - \zeta\| <
\alpha(1 - \|z\|)\}$ at a boundary vertex $\zeta \in \mathbb{C}$ with aperture $\alpha \in
\mathbb{R}$. -/
@[expose] def stolzAngle (ζ : ℂ) (α : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖z - ζ‖ < α * (1 - ‖z‖)}

/-- Membership characterization for `PaperLib.Complex.stolzAngle`. -/
@[grind =]
theorem mem_stolzAngle_iff {ζ : ℂ} {α : ℝ} {z : ℂ} :
    z ∈ stolzAngle ζ α ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖z - ζ‖ < α * (1 - ‖z‖) := Iff.rfl

/-- An element $B \in H^\infty_b(B(0, 1))$ *has zeros in a finite union of Stolz angles* if there
exist $m \in \mathbb{N}$, unimodular vertices $\zeta_1, \dots, \zeta_m \in \partial B(0, 1)$, and
apertures $\alpha_1, \dots, \alpha_m \in \mathbb{R}$ covering every interior zero of $B$ in
$B(0, 1)$. -/
@[expose] def HasZerosInFiniteStolzUnion (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∃ (m : ℕ) (ζ : Fin m → ℂ) (α : Fin m → ℝ),
    (∀ i : Fin m, ‖ζ i‖ = 1) ∧
      ∀ z : ball (0 : ℂ) 1, B.val z = 0 → z.val ∈ ⋃ i : Fin m, stolzAngle (ζ i) (α i)

/-- Characterization of `PaperLib.Complex.HasZerosInFiniteStolzUnion`. -/
@[grind =]
theorem hasZerosInFiniteStolzUnion_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    HasZerosInFiniteStolzUnion B ↔
      ∃ (m : ℕ) (ζ : Fin m → ℂ) (α : Fin m → ℝ),
        (∀ i : Fin m, ‖ζ i‖ = 1) ∧
          ∀ z : ball (0 : ℂ) 1, B.val z = 0 → z.val ∈ ⋃ i : Fin m, stolzAngle (ζ i) (α i) := Iff.rfl

/-- Every real point $x \in (-1, 1)$ belongs to the two-vertex Stolz union
$\Gamma_2(-1) \cup \Gamma_2(1)$. -/
theorem ofReal_mem_stolzAngle_neg_one_union_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ stolzAngle (-1) 2 ∪ stolzAngle 1 2 := by
  have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx
  rcases le_or_gt 0 x with hx0 | hx0
  · refine Or.inr ⟨hx_ball, ?_⟩
    rw [Complex.norm_of_nonneg hx0, norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (by linarith [hx.2])]; linarith [hx.2]
  · refine Or.inl ⟨hx_ball, ?_⟩
    rw [show ‖(x : ℂ)‖ = -x by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0],
      show (x : ℂ) - (-1) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by linarith [hx.1])]; linarith [hx.1]

/-- The origin $0 \in B(0, 1)$ belongs to $\Gamma_2(1)$. -/
theorem zero_mem_stolzAngle_one_two : (0 : ℂ) ∈ stolzAngle 1 2 := by
  rw [mem_stolzAngle_iff]; exact ⟨mem_ball_self zero_lt_one, by norm_num⟩

/-- The coordinate element `hInftyCoord` has its unique interior zero $0$ inside $\Gamma_2(1)$,
and hence satisfies `HasZerosInFiniteStolzUnion`. -/
theorem hasZerosInFiniteStolzUnion_hInftyCoord : HasZerosInFiniteStolzUnion hInftyCoord := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ norm_one, fun z hz ↦ ?_⟩
  rw [coe_hInftyCoord_apply] at hz; rw [Set.mem_iUnion, hz]
  exact ⟨0, zero_mem_stolzAngle_one_two⟩

/-- No finite union of Stolz angles covers the open unit disc $B(0, 1)$. -/
theorem exists_mem_ball_notMem_iUnion_stolzAngle (m : ℕ) (ζ : Fin m → ℂ) (α : Fin m → ℝ) :
    ∃ z ∈ ball (0 : ℂ) 1, z ∉ ⋃ i : Fin m, stolzAngle (ζ i) (α i) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨0, mem_ball_self zero_lt_one, by simp⟩
  · have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
    let e : ℝ → ℂ := fun t ↦ (AddCircle.toCircle (t : UnitAddCircle) : ℂ)
    have he_inj : Set.InjOn e (Ico (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
        (by simpa using ht₁) (by simpa using ht₂)).mp
        (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h))
    obtain ⟨w₀, ⟨t, _, ht⟩, hw₀_not⟩ :=
      ((Set.Ico_infinite zero_lt_one).image he_inj).exists_notMem_finset (Finset.univ.image ζ)
    have hw₀_ne : ∀ i : Fin m, w₀ ≠ ζ i := fun i h ↦
      hw₀_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
    have hw₀_norm : ‖w₀‖ = 1 := ht ▸ Circle.norm_coe _
    obtain ⟨i₀, _, hmin_d⟩ := Finset.univ.exists_min_image (fun i : Fin m ↦ ‖w₀ - ζ i‖) hne_univ
    obtain ⟨i₁, _, hmax_a⟩ := Finset.univ.exists_max_image (fun i : Fin m ↦ |α i|) hne_univ
    set d : ℝ := ‖w₀ - ζ i₀‖
    have hd_pos : 0 < d := norm_sub_pos_iff.mpr (hw₀_ne i₀)
    set A : ℝ := |α i₁| + 1
    have hA_one : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (α i₁)]
    have hA_pos : 0 < A := by linarith
    set δ : ℝ := min (1 / 2) (d / (4 * A))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hr_pos : 0 < 1 - δ := by linarith [min_le_left (1 / 2) (d / (4 * A))]
    let z : ℂ := ((1 - δ : ℝ) : ℂ) * w₀
    have hz_norm : ‖z‖ = 1 - δ := by
      dsimp [z]; rw [norm_mul, hw₀_norm, mul_one, Complex.norm_of_nonneg hr_pos.le]
    refine ⟨z, by rw [mem_ball_zero_iff, hz_norm]; linarith, ?_⟩
    rw [Set.mem_iUnion]; rintro ⟨i, hi_stolz⟩
    rw [mem_stolzAngle_iff, hz_norm, sub_sub_cancel] at hi_stolz
    have hdist_zw : ‖z - w₀‖ = δ := by
      rw [show z - w₀ = -((δ : ℂ) * w₀) by dsimp [z]; push_cast; ring,
        norm_neg, norm_mul, hw₀_norm, mul_one, Complex.norm_of_nonneg hδ_pos.le]
    have htri := norm_sub_le_norm_sub_add_norm_sub w₀ z (ζ i)
    rw [norm_sub_rev w₀ z, hdist_zw] at htri
    have ha_le_A : α i ≤ A := (le_abs_self (α i)).trans
      ((hmax_a i (Finset.mem_univ i)).trans (by dsimp [A]; linarith))
    have hAδ_le : A * δ ≤ d / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hA_pos.le).trans_eq
      (by field_simp [hA_pos.ne'])
    linarith [hmin_d i (Finset.mem_univ i), hi_stolz.2,
      (mul_le_mul_of_nonneg_right ha_le_A hδ_pos.le).trans hAδ_le,
      (one_mul δ).symm.trans_le ((mul_le_mul_of_nonneg_right hA_one hδ_pos.le).trans hAδ_le)]

/-- The zero element `0` fails to have its zero set $B(0, 1)$ covered by any finite union of
Stolz angles. -/
theorem not_hasZerosInFiniteStolzUnion_zero :
    ¬ HasZerosInFiniteStolzUnion (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  rintro ⟨m, ζ, α, _, hcov⟩
  obtain ⟨z, hz_ball, hz_not⟩ := exists_mem_ball_notMem_iUnion_stolzAngle m ζ α
  exact hz_not (hcov ⟨z, hz_ball⟩ rfl)

/-- Every element $B \in H^\infty_b(B(0, 1))$ whose interior zeros in $B(0, 1)$ have zero imaginary
part has its zeros contained in the two-vertex Stolz union $\Gamma_2(-1) \cup \Gamma_2(1)$. -/
theorem hasZerosInFiniteStolzUnion_of_im_eq_zero {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hreal : ∀ z : ball (0 : ℂ) 1, B.val z = 0 → z.val.im = 0) :
    HasZerosInFiniteStolzUnion B := by
  let ζ : Fin 2 → ℂ := ![(-1 : ℂ), (1 : ℂ)]
  refine ⟨2, ζ, fun _ ↦ 2, fun i ↦ by fin_cases i <;> simp [ζ], fun z hz ↦ ?_⟩
  have hre_eq : ((z.val.re : ℝ) : ℂ) = z.val := by apply Complex.ext <;> simp [hreal z hz]
  have hre_abs : |z.val.re| < 1 := by
    have hn : ‖((z.val.re : ℝ) : ℂ)‖ < 1 := by rw [hre_eq]; exact mem_ball_zero_iff.mp z.property
    rwa [Complex.norm_real, Real.norm_eq_abs] at hn
  rw [← hre_eq, Set.mem_iUnion]
  exact (ofReal_mem_stolzAngle_neg_one_union_one (abs_lt.mp hre_abs)).elim
    (fun hneg ↦ ⟨0, hneg⟩) (fun hpos ↦ ⟨1, hpos⟩)

end StolzAngles

end PaperLib.Complex

end
