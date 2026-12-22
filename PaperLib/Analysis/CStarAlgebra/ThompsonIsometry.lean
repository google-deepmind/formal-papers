module

public import PaperLib.Analysis.CStarAlgebra.JordanIsometry
public import PaperLib.Analysis.CStarAlgebra.ThompsonMetric

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Exponential Tangent Asymptotics and the Hatori–Molnár Theorem

This module establishes (under standard Lean axioms) the Hatori–Molnár classification of surjective
Thompson isometries between the strictly positive cones $A_+^{-1}$ and $B_+^{-1}$ of unital
$C^*$-algebras $A$ and $B$.

Starting from the Thompson metric geometry and Väisälä's reflection theorem in
`PaperLib.Analysis.CStarAlgebra.ThompsonMetric`, together with Kadison's self-adjoint
Banach–Stone theorem in `PaperLib.Analysis.CStarAlgebra.JordanIsometry`, we prove:

1. **Exponential calculus and tangent norm recovery**: for all self-adjoint $h, k \in A$,
   $$\lim_{t \to 0^+} t^{-1} d_T(\exp(t h), \exp(t k)) = \|h - k\|.$$
2. **Exponential ray intertwining and Mazur–Ulam linearization**: for every unital surjective
   Thompson isometry $\Phi \colon A_+^{-1} \to B_+^{-1}$, the conjugated map
   $L(h) = \log \Phi(\exp(h))$ satisfies $\Phi(\exp(t h)) = \exp(t L(h))$ for all $t \in \mathbb{R}$
   and defines a surjective $\mathbb{R}$-linear norm isometry $A_{\mathrm{sa}} \simeq_{\ell i}
   B_{\mathrm{sa}}$.
3. **Hatori–Molnár classification (general, uniqueness, and converse)**: $\Phi \colon A_+^{-1} \to
   B_+^{-1}$ is a surjective Thompson isometry if and only if there exist a (unique) central
   projection $p \in Z(B)$ and a (unique) Jordan isomorphism $J \colon A_{\mathrm{sa}} \to
   B_{\mathrm{sa}}$ such that
   $$\Phi(x) = \Phi(1)^{1/2}\bigl(p\,J_{\mathbb{C}}(x) + (1 - p)\,J_{\mathbb{C}}(x^{-1})\bigr)
     \Phi(1)^{1/2}$$
   for all $x \in A_+^{-1}$.
4. **Unital positively homogeneous rigidity**: if $\Phi(1) = 1$ and $\Phi(2 \cdot 1) = 2 \cdot 1$
   (in particular, if $\Phi$ is positively homogeneous), then $p = 1$ and $\Phi = J_{\mathbb{C}}$
   on $A_+^{-1}$.
5. **Sharpness witnesses**: operator inversion on $\mathrm{M}_2(\mathbb{C})_+^{-1}$ and the
   mixed inversion map $(X, Y) \mapsto (X, Y^{-1})$ on
   $\mathrm{M}_2(\mathbb{C})_+^{-1} \times \mathrm{M}_2(\mathbb{C})_+^{-1}$ show sharpness of
   positive homogeneity and central projection splitting.

## Main declarations

* Exponential identities and tangent limit:
  `CStarAlgebra.thompsonReflect_exp`, `CStarAlgebra.sqrt_exp`,
  `CStarAlgebra.geomMean_one_exp`, `CStarAlgebra.tendsto_inv_mul_thompsonDist_exp_smul`.
* Ray intertwining and linear isometry:
  `CStarAlgebra.map_exp_smul_of_surjOn_thompsonIsometry`,
  `CStarAlgebra.logMapExpLinearIsometryEquiv`,
  `CStarAlgebra.val_logMapExpLinearIsometryEquiv_apply`.
* Exponential splitting and Jordan map exponential preservation:
  `CStarAlgebra.complexify_exp`, `CStarAlgebra.exp_centralSymmetry_mul`.
* Hatori–Molnár classification, converse, and positively homogeneous rigidity:
  `CStarAlgebra.hatoriMolnar_surjOn_thompsonIsometry`,
  `CStarAlgebra.existsUnique_hatoriMolnar_of_surjOn_thompsonIsometry`,
  `CStarAlgebra.existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_map_two_smul_one`,
  `CStarAlgebra.existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_posHom`.
* Concrete sharpness witnesses:
  `CStarAlgebra.cstarMatrixTwo_ringInverse_witness`,
  `CStarAlgebra.cstarMatrixTwoProd_mixedInversion_witness`.

## References

* Michiya Mori, Shiho Oi, *Multiplicatively spectrum-preserving maps on $C^{*}$-algebras*,
  arXiv:2404.04563 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Ring NormedSpace
open scoped ComplexStarModule ComplexOrder

namespace CStarAlgebra

private lemma ringInverse_eq_of_mul_eq_one {R : Type*} [Ring R] {a b : R}
    (hab : a * b = 1) (hba : b * a = 1) : a⁻¹ʳ = b :=
  Ring.inverse_unit ⟨a, b, hab, hba⟩

/-! ### Section 1: Operator Exponential and Tangent Norm Recovery -/

section ExpRing

variable {A : Type*} [CStarAlgebra A]

private lemma ringInverse_exp (h : A) : (exp h)⁻¹ʳ = exp (-h) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact Ring.inverse_exp h

/-- Along an exponential ray `t ↦ exp (t • h)`, the Thompson point reflection satisfies
$S_{\exp(a h)}(\exp(b h)) = \exp((2 a - b) h)$. -/
theorem thompsonReflect_exp (h : A) (a b : ℝ) :
    thompsonReflect (exp (a • h)) (exp (b • h)) = exp ((2 * a - b) • h) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hc1 : Commute (a • h) (-(b • h)) := by
    rw [← neg_smul]
    exact ((Commute.refl h).smul_left a).smul_right (-b)
  have hc2 : Commute (a • h + -(b • h)) (a • h) := by
    have heq : a • h + -(b • h) = (a - b) • h := by rw [← neg_smul, ← add_smul, sub_eq_add_neg]
    rw [heq]
    exact ((Commute.refl h).smul_left (a - b)).smul_right a
  rw [thompsonReflect_def, ringInverse_exp, ← exp_add_of_commute hc1, ← exp_add_of_commute hc2]
  congr 1
  rw [← neg_smul, ← add_smul, ← add_smul]
  congr 1
  ring

private lemma abs_log_one_add_sub_le_two_mul_sq {s : ℝ} (hs : |s| ≤ (2⁻¹ : ℝ)) :
    |Real.log (1 + s) - s| ≤ 2 * s ^ 2 := by
  have hs_le : s ≤ 2⁻¹ := (abs_le.mp hs).2
  have hs_ge : -(2⁻¹ : ℝ) ≤ s := (abs_le.mp hs).1
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ge : (2⁻¹ : ℝ) ≤ 1 + s := by linarith
  have hupper : Real.log (1 + s) - s ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos h1s_pos
    linarith
  have hlower : -(2 * s ^ 2) ≤ Real.log (1 + s) - s := by
    have hinv_pos : 0 < (1 + s)⁻¹ := inv_pos.mpr h1s_pos
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h
    have hmul : (1 + s) * (-Real.log (1 + s)) ≤ (1 + s) * ((1 + s)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left h h1s_pos.le
    have hcancel : (1 + s) * ((1 + s)⁻¹ - 1) = -s := by
      rw [mul_sub, mul_inv_cancel₀ h1s_pos.ne', mul_one]
      ring
    rw [hcancel] at hmul
    have hdiff : (1 + s) * (s - Real.log (1 + s)) ≤ s ^ 2 := by nlinarith
    have hbound : (2⁻¹ : ℝ) * (s - Real.log (1 + s)) ≤ (1 + s) * (s - Real.log (1 + s)) :=
      mul_le_mul_of_nonneg_right h1s_ge (by linarith)
    nlinarith
  rw [abs_le]
  exact ⟨hlower, hupper.trans (by positivity)⟩

private lemma norm_log_one_add_sub_le {u : A} (hu : IsSelfAdjoint u) (hnorm : ‖u‖ ≤ (2⁻¹ : ℝ)) :
    ‖CFC.log (1 + u) - u‖ ≤ 2 * ‖u‖ ^ 2 := by
  nontriviality A
  have hspec_abs : ∀ s ∈ spectrum ℝ u, |s| ≤ ‖u‖ := fun s hs ↦ by
    have hle := spectrum.norm_le_norm_of_mem hs
    simpa [Real.norm_eq_abs] using hle
  have hcont_log : ContinuousOn (fun s : ℝ ↦ Real.log (1 + s)) (spectrum ℝ u) := by
    refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun s hs ↦ ?_
    have h1 : |s| ≤ 2⁻¹ := (hspec_abs s hs).trans hnorm
    linarith [(abs_le.mp h1).1]
  have hcont_log_img : ContinuousOn Real.log ((fun s : ℝ ↦ 1 + s) '' spectrum ℝ u) := by
    refine ContinuousOn.log continuousOn_id fun y hy ↦ ?_
    rcases hy with ⟨s, hs, rfl⟩
    have h1 : |s| ≤ 2⁻¹ := (hspec_abs s hs).trans hnorm
    linarith [(abs_le.mp h1).1]
  have hlog_eq : CFC.log (1 + u) = cfc (fun s : ℝ ↦ Real.log (1 + s)) u := by
    have h1u : (1 : A) + u = cfc (fun s : ℝ ↦ 1 + s) u := by
      calc (1 : A) + u = cfc (fun _ : ℝ ↦ (1 : ℝ)) u + cfc (fun s : ℝ ↦ s) u := by
            rw [cfc_const (1 : ℝ) u, cfc_id' ℝ u, map_one]
        _ = cfc (fun s : ℝ ↦ 1 + s) u :=
            (cfc_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s) u).symm
    rw [h1u, CFC.log, ← cfc_comp (g := Real.log) (f := fun s : ℝ ↦ 1 + s) u (hg := hcont_log_img)]
    rfl
  have hsub_eq : CFC.log (1 + u) - u = cfc (fun s : ℝ ↦ Real.log (1 + s) - s) u := by
    calc CFC.log (1 + u) - u
        = cfc (fun s : ℝ ↦ Real.log (1 + s)) u - cfc (fun s : ℝ ↦ s) u := by
          rw [hlog_eq, cfc_id' ℝ u]
      _ = cfc (fun s : ℝ ↦ Real.log (1 + s) - s) u :=
          (cfc_sub (f := fun s : ℝ ↦ Real.log (1 + s)) (g := fun s : ℝ ↦ s) u
            (hf := hcont_log) (hg := continuousOn_id)).symm
  rw [hsub_eq]
  refine (norm_cfc_le_iff (fun s : ℝ ↦ Real.log (1 + s) - s) u
    (c := 2 * ‖u‖ ^ 2) (by positivity) (hcont_log.sub continuousOn_id)).mpr fun s hs ↦ ?_
  have h1 : |s| ≤ ‖u‖ := hspec_abs s hs
  have h2 : |Real.log (1 + s) - s| ≤ 2 * s ^ 2 :=
    abs_log_one_add_sub_le_two_mul_sq (h1.trans hnorm)
  have hsq : s ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) h1 2
  rw [Real.norm_eq_abs]
  linarith

private lemma tendsto_slope_exp_smul (x : A) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (exp (t • x) - 1)) (𝓝[>] 0) (𝓝 x) := by
  have hd : HasDerivAt (fun t : ℝ ↦ exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
  simpa using h

end ExpRing

section ExpCalculus

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma isStrictlyPositive_exp {h : A} (hh : IsSelfAdjoint h) :
    IsStrictlyPositive (exp h) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hh.exp_nonneg, isUnit_exp h⟩

/-- The positive square root of `NormedSpace.exp h` for self-adjoint `h` is
`NormedSpace.exp ((2⁻¹ : ℝ) • h)`. -/
theorem sqrt_exp {h : A} (hh : IsSelfAdjoint h) :
    CFC.sqrt (exp h) = exp ((2⁻¹ : ℝ) • h) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hh2 : IsSelfAdjoint ((2⁻¹ : ℝ) • h) := (IsSelfAdjoint.all (2⁻¹ : ℝ)).smul hh
  have hmul : exp ((2⁻¹ : ℝ) • h) * exp ((2⁻¹ : ℝ) • h) = exp h := by
    rw [← exp_add_of_commute (Commute.refl _), ← add_smul]
    norm_num
  exact (CFC.sqrt_eq_iff (exp h) (exp ((2⁻¹ : ℝ) • h)) hh.exp_nonneg hh2.exp_nonneg).mpr hmul

/-- The operator geometric mean of `1` and `NormedSpace.exp h` for self-adjoint `h` equals
`NormedSpace.exp ((2⁻¹ : ℝ) • h)`. -/
theorem geomMean_one_exp {h : A} (hh : IsSelfAdjoint h) :
    geomMean 1 (exp h) = exp ((2⁻¹ : ℝ) • h) := by
  rw [geomMean_one_left, sqrt_exp hh]

private lemma conjSqrt_exp_inv_exp {h k : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    CFC.conjSqrt (exp (t • h))⁻¹ʳ (exp (t • k)) =
      exp (t • (-(2⁻¹ : ℝ) • h)) * exp (t • k) * exp (t • (-(2⁻¹ : ℝ) • h)) := by
  have hneg : IsSelfAdjoint (-(t • h)) := ((IsSelfAdjoint.all t).smul hh).neg
  have hhalf_eq : (2⁻¹ : ℝ) • (-(t • h)) = t • (-(2⁻¹ : ℝ) • h) := by
    rw [smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [ringInverse_exp, CFC.conjSqrt_apply, sqrt_exp hneg, hhalf_eq]

/-- **Small-parameter tangent norm recovery for the Thompson metric:** for any self-adjoint elements
$h, k$ of a unital $C^*$-algebra $A$,
$$\lim_{t \to 0^+} t^{-1} d_T\bigl(\exp(t h), \exp(t k)\bigr) = \|h - k\|.$$ -/
theorem tendsto_inv_mul_thompsonDist_exp_smul {h k : A}
    (hh : IsSelfAdjoint h) (hk : IsSelfAdjoint k) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * thompsonDist (exp (t • h)) (exp (t • k)))
      (𝓝[>] 0) (𝓝 ‖h - k‖) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let a : A := -(2⁻¹ : ℝ) • h
  let f₁ : ℝ → A := fun t ↦ exp (t • a)
  let f₂ : ℝ → A := fun t ↦ exp (t • k)
  let w : ℝ → A := fun t ↦ f₁ t * f₂ t * f₁ t
  have hf₁_lim : Tendsto f₁ (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous f₁ :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    simpa [f₁] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hf₂_lim : Tendsto f₂ (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous f₂ :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    simpa [f₂] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs₁ : Tendsto (fun t : ℝ ↦ t⁻¹ • (f₁ t - 1)) (𝓝[>] 0) (𝓝 a) :=
    tendsto_slope_exp_smul a
  have hs₂ : Tendsto (fun t : ℝ ↦ t⁻¹ • (f₂ t - 1)) (𝓝[>] 0) (𝓝 k) :=
    tendsto_slope_exp_smul k
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (w t - 1)) (𝓝[>] 0) (𝓝 (k - h)) := by
    have hdecomp : ∀ t : ℝ, t⁻¹ • (w t - 1) =
        (t⁻¹ • (f₁ t - 1)) * f₂ t * f₁ t + (t⁻¹ • (f₂ t - 1)) * f₁ t + t⁻¹ • (f₁ t - 1) := by
      intro t
      have hring : w t - 1 = (f₁ t - 1) * f₂ t * f₁ t + (f₂ t - 1) * f₁ t + (f₁ t - 1) := by
        simp only [w]
        noncomm_ring
      rw [hring, smul_add, smul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    have hlim : Tendsto
        (fun t : ℝ ↦
          (t⁻¹ • (f₁ t - 1)) * f₂ t * f₁ t + (t⁻¹ • (f₂ t - 1)) * f₁ t + t⁻¹ • (f₁ t - 1))
        (𝓝[>] 0) (𝓝 (a * 1 * 1 + k * 1 + a)) :=
      (((hs₁.mul hf₂_lim).mul hf₁_lim).add (hs₂.mul hf₁_lim)).add hs₁
    have hval : a * 1 * 1 + k * 1 + a = k - h := by
      have hsum : a + a = -h := by
        simp only [a, ← add_smul]
        have hhalf : -(2⁻¹ : ℝ) + -(2⁻¹ : ℝ) = -1 := by norm_num
        rw [hhalf, neg_one_smul]
      calc a * 1 * 1 + k * 1 + a = k + (a + a) := by simp only [mul_one]; abel
        _ = k - h := by rw [hsum, sub_eq_add_neg]
    rw [hval] at hlim
    simpa [hdecomp] using hlim
  have hw_tendsto : Tendsto (fun t : ℝ ↦ w t - 1) (𝓝[>] 0) (𝓝 0) := by
    have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 1) := by
      simpa using (hf₁_lim.mul hf₂_lim).mul hf₁_lim
    simpa using hw_lim.sub (tendsto_const_nhds (x := (1 : A)))
  have hw_norm_tendsto : Tendsto (fun t : ℝ ↦ ‖w t - 1‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hw_tendsto.norm
  have herr_tendsto : Tendsto (fun t : ℝ ↦ 2 * (‖t⁻¹ • (w t - 1)‖ * ‖w t - 1‖))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (w t - 1)‖) (𝓝[>] 0) (𝓝 ‖k - h‖) := hslope.norm
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h1.mul hw_norm_tendsto)
  have hlog_slope : Tendsto (fun t : ℝ ↦ t⁻¹ • CFC.log (w t)) (𝓝[>] 0) (𝓝 (k - h)) := by
    have hdiff_zero : Tendsto (fun t : ℝ ↦ t⁻¹ • CFC.log (w t) - t⁻¹ • (w t - 1))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ herr_tendsto
      have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w t - 1‖ ≤ (2⁻¹ : ℝ) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w t - 1‖ < (2⁻¹ : ℝ) :=
          hw_norm_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹))
        exact hlt.mono fun _ ht ↦ ht.le
      filter_upwards [self_mem_nhdsWithin, hev_ball] with t ht hnorm
      have ht_pos : 0 < t := ht
      have ha_sa : IsSelfAdjoint (t • a) :=
        (IsSelfAdjoint.all t).smul ((IsSelfAdjoint.all (-(2⁻¹ : ℝ))).smul hh)
      have hk_sa : IsSelfAdjoint (t • k) := (IsSelfAdjoint.all t).smul hk
      have hw_sa : IsSelfAdjoint (w t) := by
        rw [IsSelfAdjoint, star_mul, star_mul, ha_sa.exp_nonneg.isSelfAdjoint.star_eq,
          hk_sa.exp_nonneg.isSelfAdjoint.star_eq]
        exact (mul_assoc _ _ _).symm
      have hu_sa : IsSelfAdjoint (w t - 1) := hw_sa.sub (IsSelfAdjoint.one A)
      have hsub : t⁻¹ • CFC.log (w t) - t⁻¹ • (w t - 1) =
          t⁻¹ • (CFC.log (1 + (w t - 1)) - (w t - 1)) := by
        rw [add_sub_cancel, ← smul_sub]
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * ‖CFC.log (1 + (w t - 1)) - (w t - 1)‖
          ≤ t⁻¹ * (2 * ‖w t - 1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_log_one_add_sub_le hu_sa hnorm)
              (inv_nonneg.mpr ht_pos.le)
        _ = 2 * ((t⁻¹ * ‖w t - 1‖) * ‖w t - 1‖) := by ring
        _ = 2 * (‖t⁻¹ • (w t - 1)‖ * ‖w t - 1‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    have hsum := hdiff_zero.add hslope
    simpa [sub_add_cancel] using hsum
  have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • CFC.log (w t)‖) (𝓝[>] 0) (𝓝 ‖h - k‖) := by
    simpa [norm_sub_rev] using hlog_slope.norm
  refine hnorm_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), thompsonDist_def,
    conjSqrt_exp_inv_exp hh t]

end ExpCalculus

/-! ### Section 2: Exponential Ray Intertwining and Mazur–Ulam Linearization -/

section RayIntertwining

variable {A B : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For a unital surjective Thompson isometry $\Phi \colon A_+^{-1} \to B_+^{-1}$, the exponential
ray $t \mapsto \exp(t h)$ is intertwined with $t \mapsto \exp(t \log \Phi(\exp h))$ for every
$h \in A_{\mathrm{sa}}$ and every $t \in \mathbb{R}$. -/
theorem map_exp_smul_of_surjOn_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1) {h : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    Φ (exp (t • h)) = exp (t • CFC.log (Φ (exp h))) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  set b : B := CFC.log (Φ (exp h))
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.log
  have hΦexp : Φ (exp h) = exp b := (CFC.exp_log _ (hmaps (isStrictlyPositive_exp hh))).symm
  have hnat : ∀ (u : A) (hu : IsSelfAdjoint u) (n : ℕ),
      Φ (exp ((n : ℝ) • u)) = exp ((n : ℝ) • CFC.log (Φ (exp u))) := by
    intro u hu n
    set c : B := CFC.log (Φ (exp u))
    have hΦu : Φ (exp u) = exp c := (CFC.exp_log _ (hmaps (isStrictlyPositive_exp hu))).symm
    have hstep : ∀ m : ℕ,
        Φ (exp ((m : ℝ) • u)) = exp ((m : ℝ) • c) ∧
        Φ (exp (((m + 1 : ℕ) : ℝ) • u)) = exp (((m + 1 : ℕ) : ℝ) • c) := by
      intro m
      induction m with
      | zero =>
        simp [h1, hΦu]
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have ha_sp : IsStrictlyPositive (exp (((m + 1 : ℕ) : ℝ) • u)) :=
          isStrictlyPositive_exp ((IsSelfAdjoint.all _).smul hu)
        have hx_sp : IsStrictlyPositive (exp ((m : ℝ) • u)) :=
          isStrictlyPositive_exp ((IsSelfAdjoint.all _).smul hu)
        have href : exp (((m + 2 : ℕ) : ℝ) • u) =
            thompsonReflect (exp (((m + 1 : ℕ) : ℝ) • u)) (exp ((m : ℝ) • u)) := by
          rw [thompsonReflect_exp]
          congr 1
          push_cast
          congr 1
          ring
        rw [href, map_thompsonReflect_of_surjOn_thompsonIsometry hmaps hsurj hiso ha_sp hx_sp,
          ih.2, ih.1, thompsonReflect_exp]
        congr 1
        push_cast
        congr 1
        ring
    exact (hstep n).1
  have hint : ∀ (u : A) (hu : IsSelfAdjoint u) (m : ℤ),
      Φ (exp ((m : ℝ) • u)) = exp ((m : ℝ) • CFC.log (Φ (exp u))) := by
    intro u hu m
    cases m with
    | ofNat n =>
      simpa using hnat u hu n
    | negSucc n =>
      have hk_sp : IsStrictlyPositive (exp (((n + 1 : ℕ) : ℝ) • u)) :=
        isStrictlyPositive_exp ((IsSelfAdjoint.all _).smul hu)
      have hneg_eq : (Int.negSucc n : ℝ) • u = -(((n + 1 : ℕ) : ℝ) • u) := by
        rw [← neg_smul]
        congr 1
        push_cast
        ring
      have hneg_c : (Int.negSucc n : ℝ) • CFC.log (Φ (exp u)) =
          -(((n + 1 : ℕ) : ℝ) • CFC.log (Φ (exp u))) := by
        rw [← neg_smul]
        congr 1
        push_cast
        ring
      rw [hneg_eq, ← ringInverse_exp,
        map_ringInverse_of_surjOn_thompsonIsometry_of_map_one hmaps hsurj hiso h1 hk_sp,
        hnat u hu (n + 1), ringInverse_exp, hneg_c]
  have hpow2 : ∀ j : ℕ, Φ (exp (((2⁻¹ : ℝ) ^ j) • h)) = exp (((2⁻¹ : ℝ) ^ j) • b) := by
    intro j
    induction j with
    | zero =>
      simpa using hΦexp
    | succ j ih =>
      have h1A : IsStrictlyPositive (1 : A) :=
        IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
      have hhj_sa : IsSelfAdjoint (((2⁻¹ : ℝ) ^ j) • h) := (IsSelfAdjoint.all _).smul hh
      have hbj_sa : IsSelfAdjoint (((2⁻¹ : ℝ) ^ j) • b) := (IsSelfAdjoint.all _).smul hb_sa
      have hhj_sp : IsStrictlyPositive (exp (((2⁻¹ : ℝ) ^ j) • h)) :=
        isStrictlyPositive_exp hhj_sa
      have hpow_eq : (2⁻¹ : ℝ) ^ (j + 1) • h = (2⁻¹ : ℝ) • (((2⁻¹ : ℝ) ^ j) • h) := by
        rw [smul_smul, pow_succ']
      have hpow_b : (2⁻¹ : ℝ) ^ (j + 1) • b = (2⁻¹ : ℝ) • (((2⁻¹ : ℝ) ^ j) • b) := by
        rw [smul_smul, pow_succ']
      rw [hpow_eq, ← geomMean_one_exp hhj_sa,
        map_geomMean_of_surjOn_thompsonIsometry hmaps hsurj hiso h1A hhj_sp, h1, ih,
        geomMean_one_exp hbj_sa, hpow_b]
  have hdyadic : ∀ (j : ℕ) (m : ℤ),
      Φ (exp (((m : ℝ) * (2⁻¹ : ℝ) ^ j) • h)) = exp (((m : ℝ) * (2⁻¹ : ℝ) ^ j) • b) := by
    intro j m
    have hhj_sa : IsSelfAdjoint (((2⁻¹ : ℝ) ^ j) • h) := (IsSelfAdjoint.all _).smul hh
    have hbj_sa : IsSelfAdjoint (((2⁻¹ : ℝ) ^ j) • b) := (IsSelfAdjoint.all _).smul hb_sa
    have hlog_j : CFC.log (Φ (exp (((2⁻¹ : ℝ) ^ j) • h))) = ((2⁻¹ : ℝ) ^ j) • b := by
      rw [hpow2 j, CFC.log_exp _ hbj_sa]
    have hmul_eq : ((m : ℝ) * (2⁻¹ : ℝ) ^ j) • h = (m : ℝ) • (((2⁻¹ : ℝ) ^ j) • h) := by
      rw [smul_smul]
    have hmul_b : ((m : ℝ) * (2⁻¹ : ℝ) ^ j) • b = (m : ℝ) • (((2⁻¹ : ℝ) ^ j) • b) := by
      rw [smul_smul]
    rw [hmul_eq, hint _ hhj_sa m, hlog_j, hmul_b]
  let seq : ℕ → ℝ := fun j ↦ (⌊t * (2 : ℝ) ^ j⌋ : ℝ) * (2⁻¹ : ℝ) ^ j
  have hseq_tendsto : Tendsto seq atTop (𝓝 t) := by
    have hdiff : Tendsto (fun j : ℕ ↦ seq j - t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
      have hfloor_le : (⌊t * (2 : ℝ) ^ j⌋ : ℝ) ≤ t * (2 : ℝ) ^ j := Int.floor_le _
      have hfloor_gt : t * (2 : ℝ) ^ j - 1 < (⌊t * (2 : ℝ) ^ j⌋ : ℝ) := Int.sub_one_lt_floor _
      have hmul_eq : t * (2 : ℝ) ^ j * (2⁻¹ : ℝ) ^ j = t := by
        rw [mul_assoc, ← mul_pow]
        norm_num
      have h1 : seq j - t ≤ 0 := by
        have h := mul_le_mul_of_nonneg_right hfloor_le (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j)
        simpa [seq, hmul_eq] using sub_nonpos.mpr h
      have h2 : -((2⁻¹ : ℝ) ^ j) < seq j - t := by
        have h := mul_lt_mul_of_pos_right hfloor_gt (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ j)
        rw [sub_mul, one_mul, hmul_eq] at h
        change -((2⁻¹ : ℝ) ^ j) < (⌊t * (2 : ℝ) ^ j⌋ : ℝ) * (2⁻¹ : ℝ) ^ j - t
        linarith
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨h2.le, h1.trans (by positivity)⟩
    have hsum := hdiff.add (tendsto_const_nhds (x := t))
    simpa [sub_add_cancel] using hsum
  have hcont_lhs : Continuous (fun s : ℝ ↦ Φ (exp (s • h))) := by
    have hcont_exp : Continuous (fun s : ℝ ↦ exp (s • h)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hcont_Φ : ContinuousOn Φ {x : A | IsStrictlyPositive x} :=
      continuousOn_of_thompsonIsometry hmaps hiso
    exact hcont_Φ.comp_continuous hcont_exp fun s ↦
      isStrictlyPositive_exp ((IsSelfAdjoint.all s).smul hh)
  have hcont_rhs : Continuous (fun s : ℝ ↦ exp (s • b)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hlhs_lim : Tendsto (fun j ↦ Φ (exp (seq j • h))) atTop (𝓝 (Φ (exp (t • h)))) :=
    (hcont_lhs.tendsto t).comp hseq_tendsto
  have hrhs_lim : Tendsto (fun j ↦ exp (seq j • b)) atTop (𝓝 (exp (t • b))) :=
    (hcont_rhs.tendsto t).comp hseq_tendsto
  have heq_seq : (fun j ↦ Φ (exp (seq j • h))) = (fun j ↦ exp (seq j • b)) := by
    funext j
    exact hdyadic j ⌊t * (2 : ℝ) ^ j⌋
  rw [heq_seq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- **Mazur–Ulam linearization of a unital surjective Thompson isometry:** for a surjective
Thompson isometry $\Phi \colon A_+^{-1} \to B_+^{-1}$ with $\Phi(1) = 1$, the map
$h \mapsto \log \Phi(\exp(h))$ defines a surjective $\mathbb{R}$-linear norm isometry
$A_{\mathrm{sa}} \simeq_{\ell i} B_{\mathrm{sa}}$. -/
noncomputable def logMapExpLinearIsometryEquiv {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1) :
    selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B := by
  let Lfun : selfAdjoint A → selfAdjoint B :=
    fun h ↦ ⟨CFC.log (Φ (exp (h : A))), IsSelfAdjoint.log⟩
  have hL_smul : ∀ (h : selfAdjoint A) (t : ℝ),
      Φ (exp (t • (h : A))) = exp (t • (Lfun h : B)) := fun h t ↦
    map_exp_smul_of_surjOn_thompsonIsometry hmaps hsurj hiso h1 h.property t
  have hL_isom : Isometry Lfun := by
    rw [isometry_iff_dist_eq]
    intro h k
    rw [dist_eq_norm, dist_eq_norm]
    have ht1 : Tendsto (fun t : ℝ ↦ t⁻¹ * thompsonDist (exp (t • (h : A))) (exp (t • (k : A))))
        (𝓝[>] 0) (𝓝 ‖(h : A) - (k : A)‖) :=
      tendsto_inv_mul_thompsonDist_exp_smul h.property k.property
    have ht2 : Tendsto
        (fun t : ℝ ↦ t⁻¹ * thompsonDist (exp (t • (Lfun h : B))) (exp (t • (Lfun k : B))))
        (𝓝[>] 0) (𝓝 ‖(Lfun h : B) - (Lfun k : B)‖) :=
      tendsto_inv_mul_thompsonDist_exp_smul (Lfun h).property (Lfun k).property
    have hcongr : (fun t : ℝ ↦ t⁻¹ * thompsonDist (exp (t • (Lfun h : B)))
        (exp (t • (Lfun k : B)))) =
        (fun t : ℝ ↦ t⁻¹ * thompsonDist (exp (t • (h : A))) (exp (t • (k : A)))) := by
      funext t
      rw [← hL_smul h t, ← hL_smul k t,
        hiso _ _ (isStrictlyPositive_exp ((IsSelfAdjoint.all t).smul h.property))
          (isStrictlyPositive_exp ((IsSelfAdjoint.all t).smul k.property))]
    rw [hcongr] at ht2
    exact tendsto_nhds_unique ht2 ht1
  have hL_surj : Function.Surjective Lfun := by
    intro b
    obtain ⟨x, hx_sp, hx_eq⟩ := hsurj (isStrictlyPositive_exp b.property)
    refine ⟨⟨CFC.log x, IsSelfAdjoint.log⟩, Subtype.ext ?_⟩
    change CFC.log (Φ (exp (CFC.log x))) = (b : B)
    rw [CFC.exp_log x hx_sp, hx_eq, CFC.log_exp _ b.property]
  have hL_zero : Lfun 0 = 0 := Subtype.ext <| by
    change CFC.log (Φ (exp (0 : A))) = 0
    rw [exp_zero, h1, CFC.log_one]
  let e : selfAdjoint A ≃ᵢ selfAdjoint B :=
    { toEquiv := Equiv.ofBijective Lfun ⟨hL_isom.injective, hL_surj⟩
      isometry_toFun := hL_isom }
  exact e.toRealLinearIsometryEquivOfMapZero hL_zero

/-- Explicit formula for `CStarAlgebra.logMapExpLinearIsometryEquiv` in the ambient algebra. -/
theorem val_logMapExpLinearIsometryEquiv_apply {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1) (h : selfAdjoint A) :
    (logMapExpLinearIsometryEquiv hmaps hsurj hiso h1 h : B) = CFC.log (Φ (exp (h : A))) := by
  simp only [logMapExpLinearIsometryEquiv]
  rfl

end RayIntertwining

/-! ### Section 3: Hatori–Molnár Classification of Surjective Thompson Isometries -/

section HatoriMolnarRing

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma jordanIso_map_pow {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) (h : selfAdjoint A) (n : ℕ) :
    J (h ^ n) = (J h) ^ n := by
  induction n with
  | zero =>
    have h0A : h ^ 0 = 1 := Subtype.ext (by simp)
    have h0B : (J h) ^ 0 = 1 := Subtype.ext (by simp)
    rw [h0A, h0B]
    exact hJ.map_one
  | succ n ih =>
    have hmul : h ^ (n + 1) = selfAdjoint.jordanMul h (h ^ n) := Subtype.ext <| by
      rw [selfAdjoint.val_jordanMul, selfAdjoint.val_pow, selfAdjoint.val_pow, pow_succ',
        ← pow_succ, ← pow_succ', ← two_smul ℝ ((h : A) ^ (n + 1)), smul_smul]
      norm_num
    have hmulB : (J h) ^ (n + 1) = selfAdjoint.jordanMul (J h) ((J h) ^ n) := Subtype.ext <| by
      rw [selfAdjoint.val_jordanMul, selfAdjoint.val_pow, selfAdjoint.val_pow, pow_succ',
        ← pow_succ, ← pow_succ', ← two_smul ℝ ((J h : B) ^ (n + 1)), smul_smul]
      norm_num
    rw [hmul, hJ.1 h (h ^ n), ih, hmulB]

private lemma jordanIso_isUnit_iff {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) (a : selfAdjoint A) :
    IsUnit (J a : B) ↔ IsUnit (a : A) := by
  have hspec : spectrum ℂ (J a : B) = spectrum ℂ (a : A) := by
    have h := hJ.spectrum_mul_eq a 1
    simpa [hJ.map_one] using h
  have h0 : (0 : ℂ) ∈ spectrum ℂ (J a : B) ↔ (0 : ℂ) ∈ spectrum ℂ (a : A) := by rw [hspec]
  simpa [spectrum.mem_iff] using not_congr h0

private lemma jordanIso_complexify_ringInverse {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) {x : A} (hx_sa : IsSelfAdjoint x) (hx_unit : IsUnit x) :
    selfAdjoint.complexify J x⁻¹ʳ = (selfAdjoint.complexify J x)⁻¹ʳ := by
  have hΦ : VonNeumannAlgebra.IsJordanStarHom (selfAdjoint.complexify J) :=
    (selfAdjoint.isJordanStarHom_complexify_iff J).mpr hJ.1
  have hΦu : IsUnit (selfAdjoint.complexify J x) := by
    have hcoe : selfAdjoint.complexify J x = (J ⟨x, hx_sa⟩ : B) :=
      selfAdjoint.complexify_coe J ⟨x, hx_sa⟩
    rw [hcoe]
    exact (jordanIso_isUnit_iff hJ ⟨x, hx_sa⟩).mpr hx_unit
  have haba : selfAdjoint.complexify J x * selfAdjoint.complexify J x⁻¹ʳ *
      selfAdjoint.complexify J x = selfAdjoint.complexify J x := by
    rw [← hΦ.map_aba, Ring.mul_inverse_cancel x hx_unit, one_mul]
  have hl := congrArg ((selfAdjoint.complexify J x)⁻¹ʳ * ·) haba
  have hlr := congrArg (· * (selfAdjoint.complexify J x)⁻¹ʳ) hl
  simp only [← mul_assoc] at hlr
  rw [Ring.inverse_mul_cancel _ hΦu, one_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hΦu, mul_one] at hlr
  simpa only [one_mul] using hlr

/-- The complexification of a Jordan isomorphism preserves operator exponentials of self-adjoint
elements: $J_{\mathbb{C}}(\exp(h)) = \exp(J(h))$. -/
theorem complexify_exp {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) (h : selfAdjoint A) :
    selfAdjoint.complexify J (exp (h : A)) = exp (J h : B) := by
  have hre_le : ∀ x : A, ‖(ℜ x : A)‖ ≤ ‖x‖ := fun x ↦ by
    rw [realPart_apply_coe, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    calc 2⁻¹ * ‖x + star x‖ ≤ 2⁻¹ * (‖x‖ + ‖star x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖x‖ := by rw [norm_star]; ring
  have him_le : ∀ x : A, ‖(ℑ x : A)‖ ≤ ‖x‖ := fun x ↦ by
    rw [imaginaryPart_apply_coe, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    calc 2⁻¹ * ‖x - star x‖ ≤ 2⁻¹ * (‖x‖ + ‖star x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = ‖x‖ := by rw [norm_star]; ring
  let Jclm : A →L[ℂ] B :=
    (selfAdjoint.complexify J).mkContinuous 2 fun x ↦ by
      rw [selfAdjoint.complexify_def]
      calc ‖(J (ℜ x) : B) + Complex.I • (J (ℑ x) : B)‖
          ≤ ‖(J (ℜ x) : B)‖ + ‖Complex.I • (J (ℑ x) : B)‖ := norm_add_le _ _
        _ = ‖J (ℜ x)‖ + ‖J (ℑ x)‖ := by rw [norm_smul, Complex.norm_I, one_mul]; rfl
        _ = ‖(ℜ x : A)‖ + ‖(ℑ x : A)‖ := by rw [hJ.norm_map_eq, hJ.norm_map_eq]; rfl
        _ ≤ ‖x‖ + ‖x‖ := add_le_add (hre_le x) (him_le x)
        _ = 2 * ‖x‖ := by ring
  have hclm_apply : ∀ x : A, Jclm x = selfAdjoint.complexify J x := fun _ ↦ rfl
  rw [← hclm_apply, NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • (h : A) ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (h : A)
  have hmap_sum : Jclm (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (h : A) ^ n) =
      ∑' n : ℕ, Jclm (((n.factorial : ℝ)⁻¹ : ℝ) • (h : A) ^ n) :=
    (Jclm.restrictScalars ℝ).map_tsum hsum
  rw [hmap_sum]
  congr 1
  funext n
  have hpow : selfAdjoint.complexify J ((h : A) ^ n) = (J h : B) ^ n := by
    rw [← selfAdjoint.val_pow, selfAdjoint.complexify_coe, jordanIso_map_pow hJ h n,
      selfAdjoint.val_pow]
  rw [hclm_apply, show ((n.factorial : ℝ)⁻¹ : ℝ) • (h : A) ^ n =
      (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (h : A) ^ n from (Complex.coe_smul _ _).symm,
    map_smul, Complex.coe_smul, hpow]

/-- For a central projection $p \in Z(B)$ ($p^* = p = p^2$) and its associated central symmetry
$s = 2 p - 1$, the operator exponential splits orthogonally as
$\exp(s b) = p \exp(b) + (1 - p) \exp(-b)$. -/
theorem exp_centralSymmetry_mul {p b : B}
    (hp_idem : p * p = p) (hp_center : p ∈ Subring.center B) :
    exp ((2 • p - 1) * b) = p * exp b + (1 - p) * exp (-b) := by
  set s : B := 2 • p - 1
  set q : B := 1 - p
  have hp_comm : ∀ x : B, x * p = p * x := Subring.mem_center_iff.mp hp_center
  have hq_comm : ∀ x : B, x * q = q * x := fun x ↦ by
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, hp_comm x]
  have hpq : p * q = 0 := by simp [q, mul_sub, hp_idem]
  have hqp : q * p = 0 := by simp [q, sub_mul, hp_idem]
  have hq_idem : q * q = q := by
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, hp_idem, sub_self, sub_zero]
  have hsb : s * b = p * b - q * b := by
    simp only [s, q, two_smul, add_sub_assoc, sub_mul, add_mul, one_mul]
    abel
  have hpow : ∀ n : ℕ, (s * b) ^ n = p * b ^ n + q * (-b) ^ n := by
    intro n
    induction n with
    | zero =>
      simp [q]
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hsb]
      calc (p * b ^ n + q * (-b) ^ n) * (p * b - q * b)
          = (p * (b ^ n * p)) * b - (p * (b ^ n * q)) * b +
              (q * ((-b) ^ n * p)) * b - (q * ((-b) ^ n * q)) * b := by noncomm_ring
        _ = (p * (p * b ^ n)) * b - (p * (q * b ^ n)) * b +
              (q * (p * (-b) ^ n)) * b - (q * (q * (-b) ^ n)) * b := by
            rw [hp_comm (b ^ n), hq_comm (b ^ n), hp_comm ((-b) ^ n), hq_comm ((-b) ^ n)]
        _ = ((p * p) * b ^ n) * b - ((p * q) * b ^ n) * b +
              ((q * p) * (-b) ^ n) * b - ((q * q) * (-b) ^ n) * b := by
            simp only [mul_assoc]
        _ = p * (b ^ n * b) + q * ((-b) ^ n * -b) := by
            rw [hp_idem, hpq, hqp, hq_idem]
            simp only [zero_mul, sub_zero, add_zero, mul_neg, mul_assoc]
            abel
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum1 : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • b ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) b
  have hsum2 : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • (-b) ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) (-b)
  have hmul_p : p * ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • b ^ n =
      ∑' n : ℕ, p * (((n.factorial : ℝ)⁻¹ : ℝ) • b ^ n) :=
    (ContinuousLinearMap.mul ℝ B p).map_tsum hsum1
  have hmul_q : q * ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (-b) ^ n =
      ∑' n : ℕ, q * (((n.factorial : ℝ)⁻¹ : ℝ) • (-b) ^ n) :=
    (ContinuousLinearMap.mul ℝ B q).map_tsum hsum2
  have hsum1' : Summable fun n : ℕ ↦ p * (((n.factorial : ℝ)⁻¹ : ℝ) • b ^ n) :=
    (ContinuousLinearMap.mul ℝ B p).summable hsum1
  have hsum2' : Summable fun n : ℕ ↦ q * (((n.factorial : ℝ)⁻¹ : ℝ) • (-b) ^ n) :=
    (ContinuousLinearMap.mul ℝ B q).summable hsum2
  rw [hmul_p, hmul_q, ← hsum1'.tsum_add hsum2']
  congr 1
  funext n
  rw [hpow n, smul_add, mul_smul_comm, mul_smul_comm]

end HatoriMolnarRing

section HatoriMolnar

variable {A B : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma jordanIso_isStrictlyPositive_iff {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) (a : selfAdjoint A) :
    IsStrictlyPositive (J a : B) ↔ IsStrictlyPositive (a : A) := by
  let e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B := LinearEquiv.ofBijective J hJ.2
  let hL : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B :=
    { toLinearEquiv := e
      norm_map' := fun x ↦ hJ.norm_map_eq x }
  have hL_apply : ∀ x : selfAdjoint A, hL x = J x := fun _ ↦ rfl
  have hL1 : hL 1 = 1 := hJ.map_one
  rw [IsStrictlyPositive.iff_of_unital, IsStrictlyPositive.iff_of_unital]
  have hpos : 0 ≤ (J a : B) ↔ 0 ≤ (a : A) := by
    simpa [hL_apply] using nonneg_map_iff_of_linearIsometryEquiv_of_map_one hL hL1 a
  exact and_congr hpos (jordanIso_isUnit_iff hJ a)

private lemma jordanIso_le_iff {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : selfAdjoint.IsJordanIso J) (a₁ a₂ : selfAdjoint A) :
    (J a₁ : B) ≤ (J a₂ : B) ↔ (a₁ : A) ≤ (a₂ : A) := by
  let e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B := LinearEquiv.ofBijective J hJ.2
  let hL : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B :=
    { toLinearEquiv := e
      norm_map' := fun x ↦ hJ.norm_map_eq x }
  have hL_apply : ∀ x : selfAdjoint A, hL x = J x := fun _ ↦ rfl
  simpa [hL_apply] using le_map_iff_of_linearIsometryEquiv_of_map_one hL hJ.map_one a₁ a₂

/-- **Converse of the Hatori–Molnár theorem:** given $c \in B_+^{-1}$, a central projection
$p \in Z(B)$, and a Jordan isomorphism $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$, the map
$x \mapsto c^{1/2}(p\,J_{\mathbb{C}}(x) + (1 - p)\,J_{\mathbb{C}}(x^{-1}))c^{1/2}$ is a surjective
Thompson isometry $A_+^{-1} \to B_+^{-1}$ sending $1_A$ to $c$. -/
theorem hatoriMolnar_surjOn_thompsonIsometry
    {c p : B} (hc : IsStrictlyPositive c)
    (hp_sa : IsSelfAdjoint p) (hp_idem : p * p = p) (hp_center : p ∈ Subring.center B)
    {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (hJ : selfAdjoint.IsJordanIso J) :
    let Φ : A → B := fun x ↦
      CFC.sqrt c * (p * selfAdjoint.complexify J x +
        (1 - p) * selfAdjoint.complexify J x⁻¹ʳ) * CFC.sqrt c
    Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} ∧
      Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} ∧
      (∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
        thompsonDist (Φ x) (Φ y) = thompsonDist x y) ∧
      Φ 1 = c := by
  intro Φ
  set q : B := 1 - p
  have hp_comm : ∀ u : B, u * p = p * u := Subring.mem_center_iff.mp hp_center
  have hq_comm : ∀ u : B, u * q = q * u := fun u ↦ by
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, hp_comm u]
  have hq_sa : IsSelfAdjoint q := (IsSelfAdjoint.one B).sub hp_sa
  have hq_idem : q * q = q := by
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, hp_idem, sub_self, sub_zero]
  have hpq : p * q = 0 := by simp [q, mul_sub, hp_idem]
  have hqp : q * p = 0 := by simp [q, sub_mul, hp_idem]
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt c) := (CFC.sqrt_nonneg c).isSelfAdjoint
  have hsqrt_unit : IsUnit (CFC.sqrt c) := hc.sqrt.isUnit
  let Ψ : B → B := fun u ↦ p * u + q * u⁻¹ʳ
  have hΨ_inv_eq : ∀ u : B, IsStrictlyPositive u →
      Ψ u * (p * u⁻¹ʳ + q * u) = 1 ∧ (p * u⁻¹ʳ + q * u) * Ψ u = 1 := by
    intro u hu
    have huu : u * u⁻¹ʳ = 1 := Ring.mul_inverse_cancel u hu.isUnit
    have huu' : u⁻¹ʳ * u = 1 := Ring.inverse_mul_cancel u hu.isUnit
    constructor
    · calc (p * u + q * u⁻¹ʳ) * (p * u⁻¹ʳ + q * u)
          = p * (u * p) * u⁻¹ʳ + p * (u * q) * u +
              q * (u⁻¹ʳ * p) * u⁻¹ʳ + q * (u⁻¹ʳ * q) * u := by noncomm_ring
        _ = p * (p * u) * u⁻¹ʳ + p * (q * u) * u +
              q * (p * u⁻¹ʳ) * u⁻¹ʳ + q * (q * u⁻¹ʳ) * u := by
            rw [hp_comm u, hq_comm u, hp_comm u⁻¹ʳ, hq_comm u⁻¹ʳ]
        _ = (p * p) * (u * u⁻¹ʳ) + (p * q) * (u * u) +
              (q * p) * (u⁻¹ʳ * u⁻¹ʳ) + (q * q) * (u⁻¹ʳ * u) := by simp only [mul_assoc]
        _ = p + q := by rw [hp_idem, huu, hpq, hqp, hq_idem, huu']; simp
        _ = 1 := by simp [q]
    · calc (p * u⁻¹ʳ + q * u) * (p * u + q * u⁻¹ʳ)
          = p * (u⁻¹ʳ * p) * u + p * (u⁻¹ʳ * q) * u⁻¹ʳ +
              q * (u * p) * u + q * (u * q) * u⁻¹ʳ := by noncomm_ring
        _ = p * (p * u⁻¹ʳ) * u + p * (q * u⁻¹ʳ) * u⁻¹ʳ +
              q * (p * u) * u + q * (q * u) * u⁻¹ʳ := by
            rw [hp_comm u⁻¹ʳ, hq_comm u⁻¹ʳ, hp_comm u, hq_comm u]
        _ = (p * p) * (u⁻¹ʳ * u) + (p * q) * (u⁻¹ʳ * u⁻¹ʳ) +
              (q * p) * (u * u) + (q * q) * (u * u⁻¹ʳ) := by simp only [mul_assoc]
        _ = p + q := by rw [hp_idem, huu', hpq, hqp, hq_idem, huu]; simp
        _ = 1 := by simp [q]
  have hΨ_sp : ∀ u : B, IsStrictlyPositive u → IsStrictlyPositive (Ψ u) := by
    intro u hu
    have hpu_nonneg : 0 ≤ p * u := by
      have heq : p * u = p * u * star p := by
        rw [hp_sa.star_eq, mul_assoc, hp_comm u, ← mul_assoc, hp_idem]
      rw [heq]
      exact star_right_conjugate_nonneg hu.nonneg p
    have hqu_nonneg : 0 ≤ q * u⁻¹ʳ := by
      have heq : q * u⁻¹ʳ = q * u⁻¹ʳ * star q := by
        rw [hq_sa.star_eq, mul_assoc, hq_comm u⁻¹ʳ, ← mul_assoc, hq_idem]
      rw [heq]
      exact star_right_conjugate_nonneg hu.ringInverse.nonneg q
    refine IsStrictlyPositive.iff_of_unital.mpr ⟨add_nonneg hpu_nonneg hqu_nonneg, ?_⟩
    exact ⟨⟨Ψ u, p * u⁻¹ʳ + q * u, (hΨ_inv_eq u hu).1, (hΨ_inv_eq u hu).2⟩, rfl⟩
  have hΨ_invol : ∀ u : B, IsStrictlyPositive u → Ψ (Ψ u) = u := by
    intro u hu
    have hΨu_inv : (Ψ u)⁻¹ʳ = p * u⁻¹ʳ + q * u :=
      ringInverse_eq_of_mul_eq_one (hΨ_inv_eq u hu).1 (hΨ_inv_eq u hu).2
    simp only [Ψ, hΨu_inv, mul_add, ← mul_assoc, hp_idem, hpq, hqp, hq_idem, zero_mul, add_zero,
      zero_add]
    rw [← add_mul, show p + q = 1 by simp [q], one_mul]
  have hΨ_dist_le : ∀ {u v : B}, IsStrictlyPositive u → IsStrictlyPositive v →
      thompsonDist (Ψ u) (Ψ v) ≤ thompsonDist u v := by
    intro u v hu hv
    set r : ℝ := thompsonDist u v
    have hr : 0 ≤ r := thompsonDist_nonneg u v
    have hbd := thompsonDist_bounds hu hv
    have hinv_bd : Real.exp (-r) • u⁻¹ʳ ≤ v⁻¹ʳ ∧ v⁻¹ʳ ≤ Real.exp r • u⁻¹ʳ :=
      (thompsonDist_le_iff hu.ringInverse hv.ringInverse hr).mp
        (by rw [thompsonDist_ringInverse hu hv])
    have hmul_p_le : ∀ {x y : B}, x ≤ y → p * x ≤ p * y := by
      intro x y hxy
      have heq1 : p * x = p * x * star p := by
        rw [hp_sa.star_eq, mul_assoc, hp_comm x, ← mul_assoc, hp_idem]
      have heq2 : p * y = p * y * star p := by
        rw [hp_sa.star_eq, mul_assoc, hp_comm y, ← mul_assoc, hp_idem]
      rw [heq1, heq2]
      exact star_right_conjugate_le_conjugate hxy p
    have hmul_q_le : ∀ {x y : B}, x ≤ y → q * x ≤ q * y := by
      intro x y hxy
      have heq1 : q * x = q * x * star q := by
        rw [hq_sa.star_eq, mul_assoc, hq_comm x, ← mul_assoc, hq_idem]
      have heq2 : q * y = q * y * star q := by
        rw [hq_sa.star_eq, mul_assoc, hq_comm y, ← mul_assoc, hq_idem]
      rw [heq1, heq2]
      exact star_right_conjugate_le_conjugate hxy q
    refine (thompsonDist_le_iff (hΨ_sp u hu) (hΨ_sp v hv) hr).mpr ⟨?_, ?_⟩
    · simpa [Ψ, smul_add, mul_smul_comm] using add_le_add (hmul_p_le hbd.1) (hmul_q_le hinv_bd.1)
    · simpa [Ψ, smul_add, mul_smul_comm] using add_le_add (hmul_p_le hbd.2) (hmul_q_le hinv_bd.2)
  have hΨ_iso : ∀ u v : B, IsStrictlyPositive u → IsStrictlyPositive v →
      thompsonDist (Ψ u) (Ψ v) = thompsonDist u v := fun u v hu hv ↦
    le_antisymm (hΨ_dist_le hu hv) <| by
      simpa [hΨ_invol u hu, hΨ_invol v hv] using hΨ_dist_le (hΨ_sp u hu) (hΨ_sp v hv)
  have hΦ_eq : ∀ x : A, IsStrictlyPositive x →
      Φ x = CFC.sqrt c * Ψ (selfAdjoint.complexify J x) * star (CFC.sqrt c) := fun x hx ↦ by
    have hinv := jordanIso_complexify_ringInverse hJ hx.isSelfAdjoint hx.isUnit
    simp only [Φ, Ψ, q, hsqrt_sa.star_eq, hinv]
  have hJ_sp : ∀ x : A, IsStrictlyPositive x →
      IsStrictlyPositive (selfAdjoint.complexify J x) := fun x hx ↦ by
    have hcoe : selfAdjoint.complexify J x = (J ⟨x, hx.isSelfAdjoint⟩ : B) :=
      selfAdjoint.complexify_coe J ⟨x, hx.isSelfAdjoint⟩
    rw [hcoe]
    exact (jordanIso_isStrictlyPositive_iff hJ ⟨x, hx.isSelfAdjoint⟩).mpr hx
  have hJ_iso : ∀ x y : A, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (selfAdjoint.complexify J x) (selfAdjoint.complexify J y) =
        thompsonDist x y := by
    intro x y hx hy
    have hx' : selfAdjoint.complexify J x = (J ⟨x, hx.isSelfAdjoint⟩ : B) :=
      selfAdjoint.complexify_coe J ⟨x, hx.isSelfAdjoint⟩
    have hy' : selfAdjoint.complexify J y = (J ⟨y, hy.isSelfAdjoint⟩ : B) :=
      selfAdjoint.complexify_coe J ⟨y, hy.isSelfAdjoint⟩
    apply le_antisymm
    · refine (thompsonDist_le_iff (hJ_sp x hx) (hJ_sp y hy) (thompsonDist_nonneg x y)).mpr ?_
      have hbd := thompsonDist_bounds hx hy
      rw [hx', hy']
      constructor
      · have h := (jordanIso_le_iff hJ (Real.exp (-thompsonDist x y) • ⟨x, hx.isSelfAdjoint⟩)
            ⟨y, hy.isSelfAdjoint⟩).mpr hbd.1
        simpa [map_smul] using h
      · have h := (jordanIso_le_iff hJ ⟨y, hy.isSelfAdjoint⟩
            (Real.exp (thompsonDist x y) • ⟨x, hx.isSelfAdjoint⟩)).mpr hbd.2
        simpa [map_smul] using h
    · set d : ℝ := thompsonDist (selfAdjoint.complexify J x) (selfAdjoint.complexify J y)
      refine (thompsonDist_le_iff hx hy (thompsonDist_nonneg _ _)).mpr ?_
      have hbd := thompsonDist_bounds (hJ_sp x hx) (hJ_sp y hy)
      change Real.exp (-d) • selfAdjoint.complexify J x ≤ selfAdjoint.complexify J y ∧
        selfAdjoint.complexify J y ≤ Real.exp d • selfAdjoint.complexify J x at hbd
      rw [hx', hy'] at hbd
      constructor
      · exact (jordanIso_le_iff hJ (Real.exp (-d) • ⟨x, hx.isSelfAdjoint⟩)
          ⟨y, hy.isSelfAdjoint⟩).mp (by simpa [map_smul] using hbd.1)
      · exact (jordanIso_le_iff hJ ⟨y, hy.isSelfAdjoint⟩
          (Real.exp d • ⟨x, hx.isSelfAdjoint⟩)).mp (by simpa [map_smul] using hbd.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_ofPred_eq, hΦ_eq x hx]
    exact hsqrt_unit.isStrictlyPositive_star_right_conjugate_iff.mpr (hΨ_sp _ (hJ_sp x hx))
  · intro y hy
    have hc_inv_unit : IsUnit (CFC.sqrt c)⁻¹ʳ := hsqrt_unit.ringInverse
    set w : B := (CFC.sqrt c)⁻¹ʳ * y * star (CFC.sqrt c)⁻¹ʳ
    have hw_sp : IsStrictlyPositive w :=
      hc_inv_unit.isStrictlyPositive_star_right_conjugate_iff.mpr hy
    set u : B := Ψ w
    have hu_sp : IsStrictlyPositive u := hΨ_sp w hw_sp
    obtain ⟨a, ha⟩ := hJ.2.2 ⟨u, hu_sp.isSelfAdjoint⟩
    have ha_sp : IsStrictlyPositive (a : A) :=
      (jordanIso_isStrictlyPositive_iff hJ a).mp (by simpa [ha] using hu_sp)
    refine ⟨(a : A), ha_sp, ?_⟩
    rw [hΦ_eq (a : A) ha_sp, selfAdjoint.complexify_coe, ha]
    change CFC.sqrt c * Ψ u * star (CFC.sqrt c) = y
    rw [hΨ_invol w hw_sp]
    have hmul1 : CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ hsqrt_unit
    have hmul2 : star (CFC.sqrt c)⁻¹ʳ * star (CFC.sqrt c) = 1 := by
      rw [← star_mul, hmul1, star_one]
    calc CFC.sqrt c * ((CFC.sqrt c)⁻¹ʳ * y * star (CFC.sqrt c)⁻¹ʳ) * star (CFC.sqrt c)
        = (CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ) * y * (star (CFC.sqrt c)⁻¹ʳ * star (CFC.sqrt c)) := by
          simp only [mul_assoc]
      _ = y := by rw [hmul1, hmul2, one_mul, mul_one]
  · intro x y hx hy
    rw [hΦ_eq x hx, hΦ_eq y hy,
      thompsonDist_conj hsqrt_unit (hΨ_sp _ (hJ_sp x hx)) (hΨ_sp _ (hJ_sp y hy)),
      hΨ_iso _ _ (hJ_sp x hx) (hJ_sp y hy), hJ_iso x y hx hy]
  · have h1_eq : selfAdjoint.complexify J (1 : A) = 1 := by
      simpa using (selfAdjoint.complexify_coe J 1).trans (congrArg Subtype.val hJ.map_one)
    simp only [Φ, Ring.inverse_one, h1_eq, mul_one, add_sub_cancel,
      CFC.sqrt_mul_sqrt_self c hc.nonneg]

/-- **Hatori–Molnár classification of surjective Thompson isometries:** every surjective Thompson
isometry $\Phi \colon A_+^{-1} \to B_+^{-1}$ between the strictly positive cones of unital
$C^*$-algebras admits a unique central projection $p \in Z(B)$ and a unique Jordan isomorphism
$J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that
$$\Phi(x) = \Phi(1)^{1/2}\bigl(p\,J_{\mathbb{C}}(x) + (1 - p)\,J_{\mathbb{C}}(x^{-1})\bigr)
  \Phi(1)^{1/2}$$
for all $x \in A_+^{-1}$. -/
theorem existsUnique_hatoriMolnar_of_surjOn_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y) :
    ∃ (p : B) (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B),
      (IsSelfAdjoint p ∧ p * p = p ∧ p ∈ Subring.center B ∧ selfAdjoint.IsJordanIso J ∧
        ∀ x : A, IsStrictlyPositive x →
          Φ x = CFC.sqrt (Φ 1) *
            (p * selfAdjoint.complexify J x + (1 - p) * selfAdjoint.complexify J x⁻¹ʳ) *
            CFC.sqrt (Φ 1)) ∧
      ∀ (p' : B) (J' : selfAdjoint A →ₗ[ℝ] selfAdjoint B),
        IsSelfAdjoint p' → p' * p' = p' → p' ∈ Subring.center B → selfAdjoint.IsJordanIso J' →
        (∀ x : A, IsStrictlyPositive x →
          Φ x = CFC.sqrt (Φ 1) *
            (p' * selfAdjoint.complexify J' x + (1 - p') * selfAdjoint.complexify J' x⁻¹ʳ) *
            CFC.sqrt (Φ 1)) →
        p' = p ∧ J' = J := by
  have h1A : IsStrictlyPositive (1 : A) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  set c : B := Φ 1
  have hc : IsStrictlyPositive c := hmaps h1A
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt c) := (CFC.sqrt_nonneg c).isSelfAdjoint
  have hsqrt_unit : IsUnit (CFC.sqrt c) := hc.sqrt.isUnit
  have hinv_sa : IsSelfAdjoint (CFC.sqrt c)⁻¹ʳ := hsqrt_sa.ringInverse
  have hinv_unit : IsUnit (CFC.sqrt c)⁻¹ʳ := hsqrt_unit.ringInverse
  let Φ₀ : A → B := fun x ↦ (CFC.sqrt c)⁻¹ʳ * Φ x * (CFC.sqrt c)⁻¹ʳ
  have hΦ₀_eq : ∀ x, Φ₀ x = (CFC.sqrt c)⁻¹ʳ * Φ x * star (CFC.sqrt c)⁻¹ʳ := fun x ↦ by
    simp [Φ₀, hinv_sa.star_eq]
  have hΦ₀_maps : Set.MapsTo Φ₀ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} :=
    fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hΦ₀_eq]
      exact hinv_unit.isStrictlyPositive_star_right_conjugate_iff.mpr (hmaps hx)
  have hΦ₀_surj : Set.SurjOn Φ₀ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} := by
    intro y hy
    have hcy : IsStrictlyPositive (CFC.sqrt c * y * star (CFC.sqrt c)) :=
      hsqrt_unit.isStrictlyPositive_star_right_conjugate_iff.mpr hy
    obtain ⟨x, hx_sp, hx_eq⟩ := hsurj hcy
    refine ⟨x, hx_sp, ?_⟩
    rw [hΦ₀_eq, hx_eq]
    have hm1 : (CFC.sqrt c)⁻¹ʳ * CFC.sqrt c = 1 := Ring.inverse_mul_cancel _ hsqrt_unit
    have hm2 : star (CFC.sqrt c) * star (CFC.sqrt c)⁻¹ʳ = 1 := by
      rw [← star_mul, hm1, star_one]
    calc (CFC.sqrt c)⁻¹ʳ * (CFC.sqrt c * y * star (CFC.sqrt c)) * star (CFC.sqrt c)⁻¹ʳ
        = ((CFC.sqrt c)⁻¹ʳ * CFC.sqrt c) * y * (star (CFC.sqrt c) * star (CFC.sqrt c)⁻¹ʳ) := by
          simp only [mul_assoc]
      _ = y := by rw [hm1, hm2, one_mul, mul_one]
  have hΦ₀_iso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ₀ x) (Φ₀ y) = thompsonDist x y := fun x y hx hy ↦ by
    rw [hΦ₀_eq, hΦ₀_eq, thompsonDist_conj hinv_unit (hmaps hx) (hmaps hy), hiso x y hx hy]
  have hΦ₀_one : Φ₀ 1 = 1 := by
    change (CFC.sqrt c)⁻¹ʳ * c * (CFC.sqrt c)⁻¹ʳ = 1
    have hsq : CFC.sqrt c * CFC.sqrt c = c := CFC.sqrt_mul_sqrt_self c hc.nonneg
    calc (CFC.sqrt c)⁻¹ʳ * c * (CFC.sqrt c)⁻¹ʳ
        = (CFC.sqrt c)⁻¹ʳ * (CFC.sqrt c * CFC.sqrt c) * (CFC.sqrt c)⁻¹ʳ := by rw [hsq]
      _ = ((CFC.sqrt c)⁻¹ʳ * CFC.sqrt c) * (CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ) := by
          simp only [mul_assoc]
      _ = 1 := by rw [Ring.inverse_mul_cancel _ hsqrt_unit, Ring.mul_inverse_cancel _ hsqrt_unit,
          one_mul]
  let L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B :=
    logMapExpLinearIsometryEquiv hΦ₀_maps hΦ₀_surj hΦ₀_iso hΦ₀_one
  obtain ⟨s, Jeq, hs_eq, hs_sq, _, hs_center, _, hJ_iso, hL_fac⟩ :=
    exists_centralSymmetry_jordanIso_of_linearIsometryEquiv L
  set p : B := (2⁻¹ : ℝ) • ((1 : B) + (s : B))
  have hp_sa : IsSelfAdjoint p := (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.one B).add s.property)
  have hp_center : p ∈ Subring.center B := by
    rw [Subring.mem_center_iff]
    intro x
    have hs_comm : x * (s : B) = (s : B) * x := Subring.mem_center_iff.mp hs_center x
    simp only [p, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hs_comm]
  have hp_idem : p * p = p := by
    have hs_mul : (s : B) * (s : B) = 1 := by simpa [sq] using hs_sq
    calc p * p = ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • (((1 : B) + (s : B)) * ((1 : B) + (s : B))) := by
          simp only [p, smul_mul_smul_comm]
      _ = ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • ((2 : ℝ) • ((1 : B) + (s : B))) := by
          congr 1
          rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hs_mul, two_smul]
          abel
      _ = p := by
          rw [smul_smul]
          norm_num [p]
  have h2p_sub : 2 • p - 1 = (s : B) := by
    simp only [p, two_smul, ← add_smul]
    norm_num
  have hΦ_from_Φ₀ : ∀ x : A, Φ x = CFC.sqrt c * Φ₀ x * CFC.sqrt c := fun x ↦ by
    have hm1 : CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ hsqrt_unit
    have hm2 : (CFC.sqrt c)⁻¹ʳ * CFC.sqrt c = 1 := Ring.inverse_mul_cancel _ hsqrt_unit
    calc Φ x = (CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ) * Φ x * ((CFC.sqrt c)⁻¹ʳ * CFC.sqrt c) := by
          rw [hm1, hm2, one_mul, mul_one]
      _ = CFC.sqrt c * ((CFC.sqrt c)⁻¹ʳ * Φ x * (CFC.sqrt c)⁻¹ʳ) * CFC.sqrt c := by
          simp only [mul_assoc]
  have hrep : ∀ x : A, IsStrictlyPositive x →
      Φ x = CFC.sqrt c *
        (p * selfAdjoint.complexify Jeq.toLinearMap x +
          (1 - p) * selfAdjoint.complexify Jeq.toLinearMap x⁻¹ʳ) *
        CFC.sqrt c := by
    intro x hx
    let h : selfAdjoint A := ⟨CFC.log x, IsSelfAdjoint.log⟩
    have hx_exp : x = exp (h : A) := (CFC.exp_log x hx).symm
    have hx_inv : x⁻¹ʳ = exp (-(h : A)) := by rw [hx_exp, ringInverse_exp]
    have hΦ₀_x : Φ₀ x = exp ((s : B) * (Jeq h : B)) := by
      have hL_val : (L h : B) = CFC.log (Φ₀ (exp (h : A))) :=
        val_logMapExpLinearIsometryEquiv_apply hΦ₀_maps hΦ₀_surj hΦ₀_iso hΦ₀_one h
      rw [← hL_fac h, hL_val, ← hx_exp, CFC.exp_log _ (hΦ₀_maps hx)]
    have hexp_J : selfAdjoint.complexify Jeq.toLinearMap x = exp (Jeq h : B) := by
      rw [hx_exp, complexify_exp hJ_iso h]
      rfl
    have hexp_Jinv : selfAdjoint.complexify Jeq.toLinearMap x⁻¹ʳ = exp (-(Jeq h : B)) := by
      rw [hx_inv, show -(h : A) = ((-h : selfAdjoint A) : A) from rfl, complexify_exp hJ_iso (-h),
        map_neg]
      rfl
    rw [hΦ_from_Φ₀ x, hΦ₀_x, ← h2p_sub, exp_centralSymmetry_mul hp_idem hp_center,
      ← hexp_J, ← hexp_Jinv]
  refine ⟨p, Jeq.toLinearMap, ⟨hp_sa, hp_idem, hp_center, hJ_iso, hrep⟩, ?_⟩
  intro p' J' hp'_sa hp'_idem hp'_center hJ'_iso hrep'
  set s' : B := 2 • p' - 1
  have hΦ₀_eq' : ∀ h : selfAdjoint A, Φ₀ (exp (h : A)) = exp (s' * (J' h : B)) := by
    intro h
    have hx_sp : IsStrictlyPositive (exp (h : A)) := isStrictlyPositive_exp h.property
    have hΦ_eq_h := hrep' (exp (h : A)) hx_sp
    have hm1 : (CFC.sqrt c)⁻¹ʳ * CFC.sqrt c = 1 := Ring.inverse_mul_cancel _ hsqrt_unit
    have hm2 : CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ = 1 := Ring.mul_inverse_cancel _ hsqrt_unit
    have hΦ₀_simp : Φ₀ (exp (h : A)) =
        p' * selfAdjoint.complexify J' (exp (h : A)) +
          (1 - p') * selfAdjoint.complexify J' (exp (h : A))⁻¹ʳ := by
      calc Φ₀ (exp (h : A))
          = (CFC.sqrt c)⁻¹ʳ * (CFC.sqrt c * (p' * selfAdjoint.complexify J' (exp (h : A)) +
              (1 - p') * selfAdjoint.complexify J' (exp (h : A))⁻¹ʳ) * CFC.sqrt c) *
              (CFC.sqrt c)⁻¹ʳ := by rw [← hΦ_eq_h]
        _ = ((CFC.sqrt c)⁻¹ʳ * CFC.sqrt c) * (p' * selfAdjoint.complexify J' (exp (h : A)) +
              (1 - p') * selfAdjoint.complexify J' (exp (h : A))⁻¹ʳ) *
              (CFC.sqrt c * (CFC.sqrt c)⁻¹ʳ) := by simp only [mul_assoc]
        _ = _ := by rw [hm1, hm2, one_mul, mul_one]
    rw [hΦ₀_simp, complexify_exp hJ'_iso h, ringInverse_exp,
      show -(h : A) = ((-h : selfAdjoint A) : A) from rfl, complexify_exp hJ'_iso (-h), map_neg]
    exact (exp_centralSymmetry_mul hp'_idem hp'_center).symm
  have hs'_comm : ∀ u : B, u * s' = s' * u := fun u ↦ by
    have hpc := Subring.mem_center_iff.mp hp'_center u
    simp only [s', two_smul, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, hpc]
  have hs'_sa : IsSelfAdjoint s' :=
    ((IsSelfAdjoint.all (2 : ℕ)).smul hp'_sa).sub (IsSelfAdjoint.one B)
  have hL_eq' : ∀ h : selfAdjoint A, (L h : B) = s' * (J' h : B) := by
    intro h
    have hsa : IsSelfAdjoint (s' * (J' h : B)) := by
      rw [IsSelfAdjoint, star_mul, (J' h).property.star_eq, hs'_sa.star_eq, hs'_comm]
    rw [val_logMapExpLinearIsometryEquiv_apply, hΦ₀_eq' h, CFC.log_exp _ hsa]
  have hs'_eq_s : s' = (s : B) := by
    have h1 := hL_eq' 1
    rw [hJ'_iso.map_one, selfAdjoint.val_one, mul_one] at h1
    rw [← h1, hs_eq]
  have hp'_eq_p : p' = p := by
    have h2 : (2 : ℝ) • p' = (2 : ℝ) • p := by
      have hsub : 2 • p' - 1 = 2 • p - 1 := hs'_eq_s.trans h2p_sub.symm
      have heq : 2 • p' = 2 • p := sub_left_inj.mp hsub
      simpa [two_smul] using heq
    have h := congrArg ((2⁻¹ : ℝ) • ·) h2
    simpa [smul_smul] using h
  have hJ'_eq_J : J' = Jeq.toLinearMap := by
    ext h
    have heq : s' * (J' h : B) = (s : B) * (Jeq h : B) := (hL_eq' h).symm.trans (hL_fac h)
    rw [hs'_eq_s] at heq
    have hmul := congrArg ((s : B) * ·) heq
    have hs_mul : (s : B) * (s : B) = 1 := by simpa [sq] using hs_sq
    simpa [← mul_assoc, hs_mul] using hmul
  exact ⟨hp'_eq_p, hJ'_eq_J⟩

/-- **Unital rigidity of surjective Thompson isometries (two-point calibration):** if a surjective
Thompson isometry $\Phi \colon A_+^{-1} \to B_+^{-1}$ satisfies $\Phi(1_A) = 1_B$ and
$\Phi(2 \cdot 1_A) = 2 \cdot 1_B$, then there exists a unique Jordan isomorphism
$J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that $\Phi(x) = J_{\mathbb{C}}(x)$ for all
$x \in A_+^{-1}$. -/
theorem existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_map_two_smul_one {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1) (h2 : Φ ((2 : ℝ) • (1 : A)) = (2 : ℝ) • (1 : B)) :
    ∃! J : selfAdjoint A →ₗ[ℝ] selfAdjoint B,
      selfAdjoint.IsJordanIso J ∧
        ∀ x : A, IsStrictlyPositive x → Φ x = selfAdjoint.complexify J x := by
  obtain ⟨p, J, ⟨_, _, _, hJ_iso, hrep⟩, huniq⟩ :=
    existsUnique_hatoriMolnar_of_surjOn_thompsonIsometry hmaps hsurj hiso
  have h2A : IsStrictlyPositive ((2 : ℝ) • (1 : A)) :=
    (isStrictlyPositive_iff_exists_pos_smul_one_le _).mpr
      ⟨(IsSelfAdjoint.all _).smul (IsSelfAdjoint.one A), 2, by norm_num, le_rfl⟩
  have h2_inv : ((2 : ℝ) • (1 : A))⁻¹ʳ = (2⁻¹ : ℝ) • (1 : A) :=
    ringInverse_eq_of_mul_eq_one
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)
  have hJ1 : selfAdjoint.complexify J (1 : A) = 1 := by
    simpa using (selfAdjoint.complexify_coe J 1).trans (congrArg Subtype.val hJ_iso.map_one)
  have hJ2 : selfAdjoint.complexify J ((2 : ℝ) • (1 : A)) = (2 : ℝ) • (1 : B) := by
    rw [show (2 : ℝ) • (1 : A) = ((2 : ℝ) : ℂ) • (1 : A) from (Complex.coe_smul _ _).symm,
      map_smul, Complex.coe_smul, hJ1]
  have hJhalf : selfAdjoint.complexify J ((2⁻¹ : ℝ) • (1 : A)) = (2⁻¹ : ℝ) • (1 : B) := by
    rw [show (2⁻¹ : ℝ) • (1 : A) = ((2⁻¹ : ℝ) : ℂ) • (1 : A) from (Complex.coe_smul _ _).symm,
      map_smul, Complex.coe_smul, hJ1]
  have hp_eq_one : p = 1 := by
    have heval := hrep ((2 : ℝ) • (1 : A)) h2A
    rw [h1, h2, CFC.sqrt_one, one_mul, mul_one, h2_inv, hJ2, hJhalf, mul_smul_comm, mul_smul_comm,
      mul_one, mul_one] at heval
    have hdiff : ((3 / 2 : ℝ) : ℝ) • (1 - p) = 0 := by
      have hlin : (2 : ℝ) • (1 : B) - ((2 : ℝ) • p + (2⁻¹ : ℝ) • (1 - p)) =
          (3 / 2 : ℝ) • (1 - p) := by
        rw [smul_sub, smul_sub]
        have h1' : (2 : ℝ) • (1 : B) - (2⁻¹ : ℝ) • (1 : B) = (3 / 2 : ℝ) • (1 : B) := by
          rw [← sub_smul]; norm_num
        have h2' : (2 : ℝ) • p - (2⁻¹ : ℝ) • p = (3 / 2 : ℝ) • p := by
          rw [← sub_smul]; norm_num
        calc (2 : ℝ) • (1 : B) - ((2 : ℝ) • p + ((2⁻¹ : ℝ) • (1 : B) - (2⁻¹ : ℝ) • p))
            = ((2 : ℝ) • (1 : B) - (2⁻¹ : ℝ) • (1 : B)) - ((2 : ℝ) • p - (2⁻¹ : ℝ) • p) := by
              abel
          _ = (3 / 2 : ℝ) • (1 : B) - (3 / 2 : ℝ) • p := by rw [h1', h2']
      rw [← hlin, ← heval, sub_self]
    have h1mp : (1 : B) - p = 0 := (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
    exact (sub_eq_zero.mp h1mp).symm
  have hrep_J : ∀ x : A, IsStrictlyPositive x → Φ x = selfAdjoint.complexify J x := by
    intro x hx
    have h := hrep x hx
    simpa [h1, hp_eq_one] using h
  refine ⟨J, ⟨hJ_iso, hrep_J⟩, ?_⟩
  intro J' ⟨hJ'_iso, hrep_J'⟩
  have hrep_full : ∀ x : A, IsStrictlyPositive x →
      Φ x = CFC.sqrt (Φ 1) *
        ((1 : B) * selfAdjoint.complexify J' x + (1 - (1 : B)) * selfAdjoint.complexify J' x⁻¹ʳ) *
        CFC.sqrt (Φ 1) := by
    intro x hx
    simpa [h1] using hrep_J' x hx
  exact (huniq 1 J' (IsSelfAdjoint.one B) (one_mul 1) (Subring.one_mem _) hJ'_iso hrep_full).2

/-- **Unital positively homogeneous rigidity (Hatori–Molnár):** if $\Phi \colon A_+^{-1} \to
B_+^{-1}$ is a surjective Thompson isometry with $\Phi(1_A) = 1_B$ and $\Phi(t x) = t \Phi(x)$ for
all $t > 0$ and $x \in A_+^{-1}$, then there exists a unique Jordan isomorphism
$J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that $\Phi(x) = J_{\mathbb{C}}(x)$ for all
$x \in A_+^{-1}$. -/
theorem existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_posHom {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1)
    (hhom : ∀ (t : ℝ), 0 < t → ∀ x : A, IsStrictlyPositive x → Φ (t • x) = t • Φ x) :
    ∃! J : selfAdjoint A →ₗ[ℝ] selfAdjoint B,
      selfAdjoint.IsJordanIso J ∧
        ∀ x : A, IsStrictlyPositive x → Φ x = selfAdjoint.complexify J x := by
  have h1A : IsStrictlyPositive (1 : A) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  have h2 : Φ ((2 : ℝ) • (1 : A)) = (2 : ℝ) • (1 : B) := by
    rw [hhom 2 (by norm_num) 1 h1A, h1]
  exact existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_map_two_smul_one
    hmaps hsurj hiso h1 h2

end HatoriMolnar

/-! ### Section 4: Concrete Sharpness Witnesses -/

section SharpnessWitnesses

private lemma isStrictlyPositive_ringInverse_of_cstar {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x : C} (hx : IsStrictlyPositive x) : IsStrictlyPositive x⁻¹ʳ :=
  hx.ringInverse

/-- Sharpness of positive homogeneity on $\mathrm{M}_2(\mathbb{C})$: operator inversion
$X \mapsto X^{-1}$ is a unital surjective Thompson isometry of `CStarMatrix (Fin 2) (Fin 2) ℂ`
whose value at $2 I_2$ is $\frac{1}{2} I_2 \neq 2 I_2$. -/
theorem cstarMatrixTwo_ringInverse_witness :
    let Φ : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ := fun x ↦ x⁻¹ʳ
    Set.MapsTo Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      Set.SurjOn Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      (∀ x y : CStarMatrix (Fin 2) (Fin 2) ℂ, IsStrictlyPositive x → IsStrictlyPositive y →
        thompsonDist (Φ x) (Φ y) = thompsonDist x y) ∧
      Φ 1 = 1 ∧ Φ ((2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠
        (2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  have hmaps : Set.MapsTo (Ring.inverse : CStarMatrix (Fin 2) (Fin 2) ℂ → _)
      {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} :=
    fun _ hx ↦ isStrictlyPositive_ringInverse_of_cstar hx
  have hsurj : Set.SurjOn (Ring.inverse : CStarMatrix (Fin 2) (Fin 2) ℂ → _)
      {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} := fun y hy ↦
    ⟨y⁻¹ʳ, isStrictlyPositive_ringInverse_of_cstar hy, Ring.inverse_inverse hy.isUnit⟩
  have hiso : ∀ x y : CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist x⁻¹ʳ y⁻¹ʳ = thompsonDist x y := fun _ _ hx hy ↦
    thompsonDist_ringInverse hx hy
  have h2_inv : ((2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))⁻¹ʳ =
      (2⁻¹ : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    ringInverse_eq_of_mul_eq_one
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)
      (by rw [smul_mul_smul_comm, mul_one]; norm_num)
  refine ⟨hmaps, hsurj, hiso, Ring.inverse_one _, fun hEq ↦ ?_⟩
  change ((2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))⁻¹ʳ = _ at hEq
  rw [h2_inv] at hEq
  have h00 := congrArg (fun A : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) hEq
  simp at h00
  norm_num at h00

private lemma hatoriMolnar_id_unital_apply {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {p : C} (hp_sa : IsSelfAdjoint p) (hp_idem : p * p = p)
    (hp_center : p ∈ Subring.center C) :
    let Φ : C → C := fun x ↦
      p * selfAdjoint.complexify (LinearMap.id : selfAdjoint C →ₗ[ℝ] selfAdjoint C) x +
        (1 - p) * selfAdjoint.complexify (LinearMap.id : selfAdjoint C →ₗ[ℝ] selfAdjoint C) x⁻¹ʳ
    Set.MapsTo Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      Set.SurjOn Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      (∀ x y : C, IsStrictlyPositive x → IsStrictlyPositive y →
        thompsonDist (Φ x) (Φ y) = thompsonDist x y) ∧
      Φ 1 = 1 := by
  have h1C : IsStrictlyPositive (1 : C) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  have hhm := hatoriMolnar_surjOn_thompsonIsometry h1C hp_sa hp_idem hp_center
    selfAdjoint.isJordanIso_id
  simpa only [CFC.sqrt_one, one_mul, mul_one] using hhm

private lemma complexify_id_apply {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
    (x : C) :
    selfAdjoint.complexify (LinearMap.id : selfAdjoint C →ₗ[ℝ] selfAdjoint C) x = x := by
  have h := (selfAdjoint.eq_complexify_of_coe_eq
    (J := (LinearMap.id : selfAdjoint C →ₗ[ℝ] selfAdjoint C))
    (Φ := (LinearMap.id : C →ₗ[ℂ] C)) fun _ ↦ rfl).symm
  exact LinearMap.congr_fun h x

/-- Sharpness of central projection splitting on $\mathrm{M}_2(\mathbb{C}) \oplus
\mathrm{M}_2(\mathbb{C})$: the map $(X, Y) \mapsto (X, Y^{-1})$ is a unital surjective Thompson
isometry whose unique Hatori–Molnár central projection $p = (I_2, 0)$ is neither $0$ nor $1$. -/
theorem cstarMatrixTwoProd_mixedInversion_witness :
    let Φ : (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ) →
        (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      fun xy ↦ (xy.1, xy.2⁻¹ʳ)
    let p : CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ := (1, 0)
    IsSelfAdjoint p ∧ p * p = p ∧ p ∈ Subring.center _ ∧ p ≠ 0 ∧ p ≠ 1 ∧
      (∀ x, IsStrictlyPositive x →
        Φ x = p * selfAdjoint.complexify LinearMap.id x +
          (1 - p) * selfAdjoint.complexify LinearMap.id x⁻¹ʳ) ∧
      Set.MapsTo Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      Set.SurjOn Φ {x | IsStrictlyPositive x} {y | IsStrictlyPositive y} ∧
      (∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
        thompsonDist (Φ x) (Φ y) = thompsonDist x y) ∧
      Φ 1 = 1 := by
  let p : CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ := (1, 0)
  have hp_sa : IsSelfAdjoint p := by
    rw [IsSelfAdjoint]
    exact Prod.ext (star_one _) (star_zero _)
  have hp_idem : p * p = p := Prod.ext (mul_one 1) (mul_zero 0)
  have hp_center : p ∈ Subring.center _ := Subring.mem_center_iff.mpr fun xy ↦
    Prod.ext (by simp [p]) (by simp [p])
  have h1_ne_0 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun A : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ A 0 0) h
    simp at h00
  have hp_ne_0 : p ≠ 0 := fun h ↦ h1_ne_0 (congrArg Prod.fst h)
  have hp_ne_1 : p ≠ 1 := fun h ↦ h1_ne_0 (congrArg Prod.snd h).symm
  have hΦ_eq_hm : ∀ x : CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsStrictlyPositive x →
      (x.1, x.2⁻¹ʳ) =
        p * selfAdjoint.complexify LinearMap.id x +
          (1 - p) * selfAdjoint.complexify LinearMap.id x⁻¹ʳ := by
    intro x hx
    have hinv_prod : x⁻¹ʳ = (x.1⁻¹ʳ, x.2⁻¹ʳ) := by
      have hm1 : x * x⁻¹ʳ = 1 := Ring.mul_inverse_cancel x hx.isUnit
      have hm2 : x⁻¹ʳ * x = 1 := Ring.inverse_mul_cancel x hx.isUnit
      have h1 : x.1⁻¹ʳ = (x⁻¹ʳ).1 :=
        ringInverse_eq_of_mul_eq_one (congrArg Prod.fst hm1) (congrArg Prod.fst hm2)
      have h2 : x.2⁻¹ʳ = (x⁻¹ʳ).2 :=
        ringInverse_eq_of_mul_eq_one (congrArg Prod.snd hm1) (congrArg Prod.snd hm2)
      exact Prod.ext h1.symm h2.symm
    rw [complexify_id_apply, complexify_id_apply]
    simp only [hinv_prod, p]
    exact Prod.ext (by simp) (by simp)
  have hhm := hatoriMolnar_id_unital_apply hp_sa hp_idem hp_center
  have h1_phi : ((1 : CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ).1,
      (1 : CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ).2⁻¹ʳ) = 1 :=
    Prod.ext rfl (Ring.inverse_one _)
  refine ⟨hp_sa, hp_idem, hp_center, hp_ne_0, hp_ne_1, hΦ_eq_hm, ?_, ?_, ?_, h1_phi⟩
  · intro x hx
    change IsStrictlyPositive (x.1, x.2⁻¹ʳ)
    rw [hΦ_eq_hm x hx]
    exact hhm.1 hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hhm.2.1 hy
    refine ⟨x, hx, ?_⟩
    change (x.1, x.2⁻¹ʳ) = y
    rw [hΦ_eq_hm x hx]
    exact hxy
  · intro x y hx hy
    change thompsonDist (x.1, x.2⁻¹ʳ) (y.1, y.2⁻¹ʳ) = thompsonDist x y
    rw [hΦ_eq_hm x hx, hΦ_eq_hm y hy]
    exact hhm.2.2.1 x y hx hy

end SharpnessWitnesses

end CStarAlgebra
