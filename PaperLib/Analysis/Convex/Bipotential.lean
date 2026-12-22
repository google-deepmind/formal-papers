/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import PaperLib.Analysis.Convex.BipotentialDuality
public import TauCeti.Analysis.Convex.FenchelMoreau

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Convex Bipotentials, Conjugate Reciprocity, and Quadratic Conjugate Bounds

In Lean with standard axioms, this module develops de Saxcé–Feng convex bipotentials, Fenchel
conjugate properness and subgradient reciprocity, quantitative quadratic-growth Lipschitz bounds,
and Matei's quadratic Fenchel conjugate sandwich on real inner product spaces.

## Main declarations
* `ConvexAnalysis.exists_fenchelConjugate_ne_top`,
  `ConvexAnalysis.fenchelConjugate_proper_convex_lsc`,
  `ConvexAnalysis.le_add_fenchelConjugate_of_proper`,
  `ConvexAnalysis.le_add_fenchelConjugate_topDualPairing_of_proper`,
  `ConvexAnalysis.le_add_fenchelConjugate_innerₗ_of_proper`,
  `ConvexAnalysis.subdifferential_fenchelConjugate_reciprocity`,
  `ConvexAnalysis.mem_subdifferential_flip_flip_topDualPairing_iff`,
  `ConvexAnalysis.subdifferential_fenchelConjugate_topDualPairing_reciprocity`,
  `ConvexAnalysis.subdifferential_fenchelConjugate_innerₗ_reciprocity`.
* `ConvexAnalysis.IsBipotential`, `ConvexAnalysis.isBipotential_def`,
  `ConvexAnalysis.isBipotential_iff`, `ConvexAnalysis.IsBipotential.flip`,
  `ConvexAnalysis.IsDualBipotential`, `ConvexAnalysis.isDualBipotential_iff`,
  `ConvexAnalysis.IsInnerBipotential`, `ConvexAnalysis.isInnerBipotential_iff`,
  `ConvexAnalysis.isBipotential_add_fenchelConjugate`,
  `ConvexAnalysis.isDualBipotential_add_fenchelConjugate`,
  `ConvexAnalysis.isInnerBipotential_add_fenchelConjugate`.
* `ConvexOn.abs_sub_le_of_abs_le_mul_norm_sq_add_one`, `ConvexOn.abs_sub_le_of_abs_le_mul_norm_sq`,
  `ConvexOn.locallyLipschitz_of_abs_le_mul_norm_sq_add_one`,
  `ConvexOn.continuous_of_abs_le_mul_norm_sq_add_one`,
  `ConvexAnalysis.coe_legendreTransformToReal_eq`,
  `ConvexAnalysis.one_sub_mul_norm_sq_le_legendreTransformToReal`,
  `ConvexAnalysis.convexOn_legendreTransformToReal`,
  `ConvexAnalysis.abs_legendreTransformToReal_sub_le`,
  `ConvexAnalysis.continuous_legendreTransformToReal`,
  `ConvexAnalysis.lowerSemicontinuous_legendreTransformToReal`,
  `ConvexAnalysis.isInnerBipotential_coe_add_legendreTransformToReal`,
  `ConvexAnalysis.legendreTransformToReal_half_norm_sq`,
  `ConvexAnalysis.isInnerBipotential_half_norm_sq_real`,
  `ConvexAnalysis.not_isInnerBipotential_zero_real`,
  `ConvexAnalysis.not_isInnerBipotential_norm_sq_add_real`.

## References

* Yunru Bai, Nicușor Costea, Shengda Zeng, *Existence results for variational-hemivariational
  inequality systems with nonlinear couplings*, arXiv:2207.07076 (2022) (source licensed under
  CC BY 4.0).
-/
public section
noncomputable section
open Metric Set Topology
open scoped NNReal InnerProductSpace

namespace ConvexOn
section NormedQuadraticLipschitz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {M : ℝ}
private lemma abs_sub_le_of_symm_radius (hf : ConvexOn ℝ Set.univ f) {C : ℝ} {R : E → E → ℝ}
    (hR_symm : ∀ u v, R u v = R v u) (hR_pos : ∀ {u v}, u ≠ v → 0 < R u v)
    (hbound : ∀ {u v}, u ≠ v → ‖u + (R u v / ‖u - v‖) • (u - v)‖ ≤ ‖u‖ + R u v →
      f (u + (R u v / ‖u - v‖) • (u - v)) - f u ≤ C * R u v ^ 2) (x y : E) :
    |f x - f y| ≤ C * R x y * ‖x - y‖ := by
  have oneside (u v : E) : f u - f v ≤ C * R u v * ‖u - v‖ := by
    rcases eq_or_ne u v with rfl | huv; · simp
    set r := R u v; set d := ‖u - v‖; set z := u + (r / d) • (u - v)
    have hr : 0 < r := hR_pos huv; have hd : 0 < d := norm_sub_pos_iff.2 huv
    have hrd : 0 < r + d := add_pos hr hd
    have hab : r / (r + d) + d / (r + d) = 1 := by field_simp [hrd.ne']
    have hmul : (d / (r + d)) * (r / d) = r / (r + d) := by field_simp [hd.ne', hrd.ne']
    have hcomb : (r / (r + d)) • v + (d / (r + d)) • z = u := by
      simp only [z, smul_add, smul_smul, hmul, smul_sub]
      conv_rhs => rw [← one_smul ℝ u, ← hab, add_smul]
      abel
    have hconv := hf.2 (mem_univ v) (mem_univ z) (div_nonneg hr.le hrd.le)
      (div_nonneg hd.le hrd.le) hab
    rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
    have h2 : (r + d) * (r / (r + d) * f v + d / (r + d) * f z) = r * f v + d * f z := by
      field_simp [hrd.ne']
    have hsec : r * (f u - f v) ≤ d * (f z - f u) := by
      nlinarith [mul_le_mul_of_nonneg_left hconv hrd.le]
    have hzn : ‖z‖ ≤ ‖u‖ + r := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hd.le), div_mul_cancel₀ _ hd.ne']
    exact le_of_mul_le_mul_left
      (hsec.trans ((mul_le_mul_of_nonneg_left (hbound huv hzn) hd.le).trans_eq (by ring))) hr
  exact abs_sub_le_iff.2 ⟨oneside x y, by simpa only [hR_symm y x, norm_sub_rev] using oneside y x⟩

/-- **Quantitative two-point Lipschitz bound under inhomogeneous quadratic growth.** -/
theorem abs_sub_le_of_abs_le_mul_norm_sq_add_one (hf : ConvexOn ℝ Set.univ f)
    (hM : ∀ x : E, |f x| ≤ M * (‖x‖ ^ 2 + 1)) (x y : E) :
    |f x - f y| ≤ 7 * M * (‖x‖ + ‖y‖ + 1) * ‖x - y‖ := by
  have hM₀ : 0 ≤ M := by simpa using (abs_nonneg (f 0)).trans (hM 0)
  refine hf.abs_sub_le_of_symm_radius (R := fun u v ↦ ‖u‖ + ‖v‖ + 1)
    (fun _ _ ↦ by ring) (fun _ ↦ by positivity) (fun {u v} _ hz ↦ ?_) x y
  set R := ‖u‖ + ‖v‖ + 1; set z := u + (R / ‖u - v‖) • (u - v)
  have hu2 : ‖u‖ ^ 2 + 1 ≤ 2 * R ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have hz2 : ‖z‖ ^ 2 + 1 ≤ 5 * R ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg v]
  nlinarith [le_abs_self (f z), neg_abs_le (f u),
    (hM u).trans (mul_le_mul_of_nonneg_left hu2 hM₀),
    (hM z).trans (mul_le_mul_of_nonneg_left hz2 hM₀)]

/-- **Quantitative two-point Lipschitz bound under homogeneous quadratic growth.** -/
theorem abs_sub_le_of_abs_le_mul_norm_sq (hf : ConvexOn ℝ Set.univ f) (hM₀ : 0 ≤ M)
    (hM : ∀ x : E, |f x| ≤ M * ‖x‖ ^ 2) (x y : E) :
    |f x - f y| ≤ 5 * M * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  refine hf.abs_sub_le_of_symm_radius (R := fun u v ↦ ‖u‖ + ‖v‖) (fun _ _ ↦ add_comm _ _)
    (fun {u v} huv ↦ lt_of_lt_of_le (norm_sub_pos_iff.2 huv) (norm_sub_le u v))
    (fun {u v} _ hz ↦ ?_) x y
  set R := ‖u‖ + ‖v‖; set z := u + (R / ‖u - v‖) • (u - v)
  have hu2 : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have hz2 : ‖z‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg v]
  nlinarith [le_abs_self (f z), neg_abs_le (f u),
    (hM u).trans (mul_le_mul_of_nonneg_left hu2 hM₀),
    (hM z).trans (mul_le_mul_of_nonneg_left hz2 hM₀)]

/-- Globally convex `f : E → ℝ` bounded by `M * (‖x‖ ^ 2 + 1)` is locally Lipschitz. -/
theorem locallyLipschitz_of_abs_le_mul_norm_sq_add_one (hf : ConvexOn ℝ Set.univ f)
    (hM : ∀ x : E, |f x| ≤ M * (‖x‖ ^ 2 + 1)) : LocallyLipschitz f := by
  have hM₀ : 0 ≤ M := by simpa using (abs_nonneg (f 0)).trans (hM 0)
  intro x₀; set K : ℝ := 7 * M * (2 * ‖x₀‖ + 3)
  refine ⟨K.toNNReal, ball x₀ 1, ball_mem_nhds x₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx' : ‖x‖ ≤ ‖x₀‖ + 1 := by linarith [norm_le_insert' x x₀, mem_ball_iff_norm.1 hx]
  have hy' : ‖y‖ ≤ ‖x₀‖ + 1 := by linarith [norm_le_insert' y x₀, mem_ball_iff_norm.1 hy]
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K (by positivity)]
  exact (hf.abs_sub_le_of_abs_le_mul_norm_sq_add_one hM x y).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; nlinarith) (norm_nonneg _))

/-- Globally convex `f : E → ℝ` bounded by `M * (‖x‖ ^ 2 + 1)` is continuous. -/
theorem continuous_of_abs_le_mul_norm_sq_add_one (hf : ConvexOn ℝ Set.univ f)
    (hM : ∀ x : E, |f x| ≤ M * (‖x‖ ^ 2 + 1)) : Continuous f :=
  (hf.locallyLipschitz_of_abs_le_mul_norm_sq_add_one hM).continuous
end NormedQuadraticLipschitz
end ConvexOn
namespace ConvexAnalysis
open TauCeti
/-! ### Fenchel conjugate properness and three-way subgradient reciprocity -/
section PairingReciprocity
/-- **Fenchel–Young inequality under properness** of `φ`. -/
theorem le_add_fenchelConjugate_of_proper {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥) (x : E) (y : F) :
    (B x y : EReal) ≤ φ x + fenchelConjugate B φ y :=
  let ⟨⟨_, hx₀⟩, hbot⟩ := hφ; le_add_fenchelConjugate B (hbot x) (fenchelConjugate_ne_bot B hx₀ y)
section LocallyConvexPairing
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module ℝ F]
/-- On locally convex `E` with pairing `B` representing `E →L[ℝ] ℝ`, `fenchelConjugate B φ` is
`< ⊤` somewhere whenever `φ` is proper, lower semicontinuous, and has convex real epigraph. -/
theorem exists_fenchelConjugate_ne_top {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y : F, ∀ x, B x y = ℓ x) {φ : E → EReal}
    (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    ∃ y : F, fenchelConjugate B φ y ≠ ⊤ := by
  obtain ⟨⟨x₀, hx₀⟩, hbot⟩ := hφ_proper; set r₀ := (φ x₀).toReal
  have ht : ((r₀ - 1 : ℝ) : EReal) < φ x₀ := by
    rw [← EReal.coe_toReal hx₀ (hbot x₀), EReal.coe_lt_coe_iff]; exact sub_one_lt r₀
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hφ_conv hφ_lsc hbot ht; obtain ⟨y, hy⟩ := hB ℓ
  refine ⟨y, ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) (fenchelConjugate_le B fun x ↦ ?_)⟩
  rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add, hy x]; exact hle x

/-- **Three-way subdifferential and Fenchel–Young equality equivalence** on locally convex `E`. -/
theorem subdifferential_fenchelConjugate_reciprocity {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y : F, ∀ x, B x y = ℓ x) {φ : E → EReal}
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ x, φ x ≠ ⊥) (x : E) (y : F) :
    (y ∈ subdifferential B φ x ↔ x ∈ subdifferential B.flip (fenchelConjugate B φ) y) ∧
      (x ∈ subdifferential B.flip (fenchelConjugate B φ) y ↔
        φ x + fenchelConjugate B φ y = (B x y : EReal)) := by
  have hb := congrFun (fenchelConjugate_flip_fenchelConjugate_eq hB hφ_conv hφ_lsc hφ_bot) x
  have hrec := (mem_subdifferential_fenchelConjugate_iff B hb (y := y)).symm
  exact ⟨hrec, hrec.symm.trans (mem_subdifferential_iff_add_fenchelConjugate_eq B)⟩

/-- **Properness, convexity, and lower semicontinuity of `fenchelConjugate B φ`**. -/
theorem fenchelConjugate_proper_convex_lsc [TopologicalSpace F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y : F, ∀ x, B x y = ℓ x) (hBc : ∀ x, Continuous (B x))
    {φ : E → EReal} (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    ((∃ y, fenchelConjugate B φ y ≠ ⊤) ∧ ∀ y, fenchelConjugate B φ y ≠ ⊥) ∧
      Convex ℝ {p : F × ℝ | fenchelConjugate B φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fenchelConjugate B φ) :=
  let ⟨_, hx₀⟩ := hφ_proper.1
  ⟨⟨exists_fenchelConjugate_ne_top hB hφ_proper hφ_conv hφ_lsc,
    fun y ↦ fenchelConjugate_ne_bot B hx₀ y⟩,
    convex_epigraph_fenchelConjugate B φ, lowerSemicontinuous_fenchelConjugate B hBc φ⟩
end LocallyConvexPairing
section NormedDualReciprocity
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Canonical bidual subdifferential bridge** via `NormedSpace.inclusionInDoubleDual ℝ E`. -/
theorem mem_subdifferential_flip_flip_topDualPairing_iff (ψ : StrongDual ℝ E → EReal) (x : E)
    (ξ : StrongDual ℝ E) : x ∈ subdifferential ((topDualPairing ℝ E).flip).flip ψ ξ ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip ψ ξ := by
  simp only [mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    NormedSpace.dual_def]

/-- Properness, convex epigraph, and norm-lower semicontinuity of the dual Fenchel conjugate. -/
theorem fenchelConjugate_topDualPairing_proper_convex_lsc {φ : E → EReal}
    (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    ((∃ ξ, fenchelConjugate (topDualPairing ℝ E).flip φ ξ ≠ ⊤) ∧
        ∀ ξ, fenchelConjugate (topDualPairing ℝ E).flip φ ξ ≠ ⊥) ∧
      Convex ℝ {p : StrongDual ℝ E × ℝ |
        fenchelConjugate (topDualPairing ℝ E).flip φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fenchelConjugate (topDualPairing ℝ E).flip φ) :=
  fenchelConjugate_proper_convex_lsc (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩)
    (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ x).continuous) hφ_proper hφ_conv hφ_lsc

/-- **Fenchel–Young inequality on a real seminormed space** for a proper functional `φ`. -/
theorem le_add_fenchelConjugate_topDualPairing_of_proper {φ : E → EReal}
    (hφ : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥) (x : E) (ξ : StrongDual ℝ E) :
    (ξ x : EReal) ≤ φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ :=
  le_add_fenchelConjugate_of_proper (topDualPairing ℝ E).flip hφ x ξ

/-- **Three-way subgradient reciprocity on a real seminormed space** via `inclusionInDoubleDual`. -/
theorem subdifferential_fenchelConjugate_topDualPairing_reciprocity {φ : E → EReal}
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ x, φ x ≠ ⊥) (x : E) (ξ : StrongDual ℝ E) :
    (ξ ∈ subdifferential (topDualPairing ℝ E).flip φ x ↔ NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip
          (fenchelConjugate (topDualPairing ℝ E).flip φ) ξ) ∧
      (NormedSpace.inclusionInDoubleDual ℝ E x ∈
          subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip
            (fenchelConjugate (topDualPairing ℝ E).flip φ) ξ ↔
        φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ = (ξ x : EReal)) := by
  obtain ⟨h₁, h₂⟩ := subdifferential_fenchelConjugate_reciprocity (B := (topDualPairing ℝ E).flip)
    (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hφ_conv hφ_lsc hφ_bot x ξ
  have hb := mem_subdifferential_flip_flip_topDualPairing_iff
    (fenchelConjugate (topDualPairing ℝ E).flip φ) x ξ
  exact ⟨h₁.trans hb, hb.symm.trans h₂⟩
end NormedDualReciprocity
/-- **Fenchel–Young inequality on a real seminormed inner product space** for a proper `φ`. -/
theorem le_add_fenchelConjugate_innerₗ_of_proper {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥) (x y : H) :
    (⟪x, y⟫_ℝ : EReal) ≤ φ x + fenchelConjugate (innerₗ H) φ y := by
  simpa only [innerₗ_apply_apply] using le_add_fenchelConjugate_of_proper (innerₗ H) hφ x y
section HilbertReciprocity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Properness, convex epigraph, and lower semicontinuity of `fenchelConjugate (innerₗ H) φ`. -/
theorem fenchelConjugate_innerₗ_proper_convex_lsc {φ : H → EReal}
    (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    ((∃ y, fenchelConjugate (innerₗ H) φ y ≠ ⊤) ∧ ∀ y, fenchelConjugate (innerₗ H) φ y ≠ ⊥) ∧
      Convex ℝ {p : H × ℝ | fenchelConjugate (innerₗ H) φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fenchelConjugate (innerₗ H) φ) :=
  fenchelConjugate_proper_convex_lsc exists_innerₗ_eq continuous_innerₗ_apply hφ_proper hφ_conv
    hφ_lsc

/-- **Three-way subgradient reciprocity on a real Hilbert space.** -/
theorem subdifferential_fenchelConjugate_innerₗ_reciprocity {φ : H → EReal}
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ x, φ x ≠ ⊥) (x y : H) :
    (y ∈ subdifferential (innerₗ H) φ x ↔
        x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) y) ∧
      (x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) φ) y ↔
        φ x + fenchelConjugate (innerₗ H) φ y = (⟪x, y⟫_ℝ : EReal)) := by
  simpa only [flip_innerₗ, innerₗ_apply_apply] using
    subdifferential_fenchelConjugate_reciprocity exists_innerₗ_eq hφ_conv hφ_lsc hφ_bot x y
end HilbertReciprocity
end PairingReciprocity
/-! ### De Saxcé–Feng convex bipotentials -/
section Bipotential
section GeneralBipotential
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
/-- **De Saxcé–Feng convex bipotential** on a topological dual pair `(E, F, B)`. -/
abbrev IsBipotential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  PaperLib.Bipotential.IsBipotential B b

/-- Equivalence characterization of `IsBipotential`. -/
theorem isBipotential_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal} :
    IsBipotential B b ↔ ((∀ x y, b x y ≠ ⊥) ∧ (∀ x, (∃ y, b x y ≠ ⊤) →
        Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x)) ∧
      (∀ y, (∃ x, b x y ≠ ⊤) →
        Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (fun x ↦ b x y))) ∧
      (∀ x y, (B x y : EReal) ≤ b x y) ∧ (∀ x y, (y ∈ subdifferential B (fun x' ↦ b x' y) x ↔
        x ∈ subdifferential B.flip (fun y' ↦ b x y') y) ∧
        (x ∈ subdifferential B.flip (fun y' ↦ b x y') y ↔ b x y = (B x y : EReal))) := by
  rw [IsBipotential, PaperLib.Bipotential.isBipotential_def,
    PaperLib.Bipotential.isWeakBipotential_def]
  constructor
  · rintro ⟨hcL, hsL, hcR, hsR, hle, hL, hR⟩
    refine ⟨⟨fun x y ↦ ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (B x y)) (hle x y)),
        fun x _ ↦ ⟨hcR x, hsR x⟩, fun y _ ↦ ⟨hcL y, hsL y⟩⟩,
      hle, fun x y ↦ ⟨(hL x y).symm.trans (hR x y), (hR x y).symm⟩⟩
  · rintro ⟨⟨-, hRslice, hLslice⟩, hle, hrec⟩
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hle,
      fun x y ↦ ((hrec x y).1.trans (hrec x y).2).symm, fun x y ↦ (hrec x y).2.symm⟩
    · by_cases hy : ∃ x, b x y ≠ ⊤
      · exact (hLslice y hy).1
      · have htop : ∀ x, b x y = ⊤ := fun x ↦ not_ne_iff.1 (not_exists.1 hy x)
        have hempty : {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)} = ∅ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, htop,
            EReal.coe_lt_top]
        rw [hempty]
        exact convex_empty
    · by_cases hy : ∃ x, b x y ≠ ⊤
      · exact (hLslice y hy).2
      · have htop : (fun x ↦ b x y) = fun _ ↦ (⊤ : EReal) :=
          funext fun x ↦ not_ne_iff.1 (not_exists.1 hy x)
        rw [htop]
        exact lowerSemicontinuous_const
    · by_cases hx : ∃ y, b x y ≠ ⊤
      · exact (hRslice x hx).1
      · have htop : ∀ y, b x y = ⊤ := fun y ↦ not_ne_iff.1 (not_exists.1 hx y)
        have hempty : {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)} = ∅ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, htop,
            EReal.coe_lt_top]
        rw [hempty]
        exact convex_empty
    · by_cases hx : ∃ y, b x y ≠ ⊤
      · exact (hRslice x hx).2
      · have htop : b x = fun _ ↦ (⊤ : EReal) :=
          funext fun y ↦ not_ne_iff.1 (not_exists.1 hx y)
        rw [htop]
        exact lowerSemicontinuous_const

theorem isBipotential_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential B b = (((∀ x y, b x y ≠ ⊥) ∧ (∀ x, (∃ y, b x y ≠ ⊤) →
        Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x)) ∧
      (∀ y, (∃ x, b x y ≠ ⊤) →
        Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (fun x ↦ b x y))) ∧
      (∀ x y, (B x y : EReal) ≤ b x y) ∧ (∀ x y, (y ∈ subdifferential B (fun x' ↦ b x' y) x ↔
        x ∈ subdifferential B.flip (fun y' ↦ b x y') y) ∧
        (x ∈ subdifferential B.flip (fun y' ↦ b x y') y ↔ b x y = (B x y : EReal)))) :=
  propext isBipotential_iff
namespace IsBipotential
variable {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {b : E → F → EReal}
/-- A bipotential never takes the value `⊥`. -/
theorem ne_bot (hb : IsBipotential B b) (x : E) (y : F) : b x y ≠ ⊥ :=
  hb.toIsWeakBipotential.ne_bot x y

/-- Convex real epigraph and lower semicontinuity of a nonempty right slice `y ↦ b x y`. -/
theorem convex_and_lowerSemicontinuous_right (hb : IsBipotential B b) {x : E}
    (hx : ∃ y, b x y ≠ ⊤) :
    Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x) :=
  let _ := hx
  ⟨hb.convex_right x, hb.lsc_right x⟩

/-- Convex real epigraph and lower semicontinuity of a nonempty left slice `x ↦ b x y`. -/
theorem convex_and_lowerSemicontinuous_left (hb : IsBipotential B b) {y : F}
    (hy : ∃ x, b x y ≠ ⊤) : Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ b x y) :=
  let _ := hy
  ⟨hb.convex_left y, hb.lsc_left y⟩

/-- Pointwise bilinear lower bound `(B x y : EReal) ≤ b x y`. -/
theorem pairing_le (hb : IsBipotential B b) (x : E) (y : F) : (B x y : EReal) ≤ b x y :=
  hb.toIsWeakBipotential.duality_le x y

/-- Reciprocity between left and right partial subdifferentials of a bipotential. -/
theorem mem_subdifferential_left_iff_right (hb : IsBipotential B b) (x : E) (y : F) :
    y ∈ subdifferential B (fun x' ↦ b x' y) x ↔ x ∈ subdifferential B.flip (fun y' ↦ b x y') y :=
  (hb.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_left x y).symm.trans
    (hb.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_right x y)

/-- Equivalence between right partial subgradient membership and `b x y = (B x y : EReal)`. -/
theorem mem_subdifferential_right_iff_eq (hb : IsBipotential B b) (x : E) (y : F) :
    x ∈ subdifferential B.flip (fun y' ↦ b x y') y ↔ b x y = (B x y : EReal) :=
  (hb.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_right x y).symm

/-- Equivalence between left partial subgradient membership and `b x y = (B x y : EReal)`. -/
theorem mem_subdifferential_left_iff_eq (hb : IsBipotential B b) (x : E) (y : F) :
    y ∈ subdifferential B (fun x' ↦ b x' y) x ↔ b x y = (B x y : EReal) :=
  (hb.toIsWeakBipotential.eq_duality_iff_mem_subdifferential_left x y).symm

/-- **Transpose symmetry of bipotentials**: swapping arguments yields a bipotential for `B.flip`. -/
theorem flip (hb : IsBipotential B b) : IsBipotential B.flip (Function.swap b) :=
  PaperLib.Bipotential.IsBipotential.flip hb
end IsBipotential
end GeneralBipotential
/-- **Normed-dual bipotential** on `E` paired with `StrongDual ℝ E`. -/
abbrev IsDualBipotential (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E → StrongDual ℝ E → EReal) : Prop := IsBipotential (topDualPairing ℝ E).flip b

/-- Characterization of `IsDualBipotential` via `NormedSpace.inclusionInDoubleDual ℝ E`. -/
theorem isDualBipotential_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → StrongDual ℝ E → EReal} :
    IsDualBipotential E b ↔ ((∀ x ξ, b x ξ ≠ ⊥) ∧ (∀ x, (∃ ξ, b x ξ ≠ ⊤) →
        Convex ℝ {p : StrongDual ℝ E × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x)) ∧
      (∀ ξ, (∃ x, b x ξ ≠ ⊤) →
        Convex ℝ {p : E × ℝ | b p.1 ξ ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (fun x ↦ b x ξ))) ∧
      (∀ x ξ, (ξ x : EReal) ≤ b x ξ) ∧ (∀ x ξ,
        (ξ ∈ subdifferential (topDualPairing ℝ E).flip (fun x' ↦ b x' ξ) x ↔
          NormedSpace.inclusionInDoubleDual ℝ E x ∈
            subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip (fun ξ' ↦ b x ξ') ξ) ∧
        (NormedSpace.inclusionInDoubleDual ℝ E x ∈
          subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip (fun ξ' ↦ b x ξ') ξ ↔
          b x ξ = (ξ x : EReal))) := by
  dsimp only [IsDualBipotential]; rw [isBipotential_iff]
  refine and_congr_right fun _ ↦ and_congr (by simp) (forall₂_congr fun x ξ ↦ ?_)
  have hb := mem_subdifferential_flip_flip_topDualPairing_iff (fun ξ' ↦ b x ξ') x ξ
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans hb, hb.symm.trans h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.trans hb.symm, hb.trans h₂⟩⟩

/-- **Inner-product bipotential** on a real seminormed inner product space `H` via `innerₗ H`. -/
abbrev IsInnerBipotential (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : H → H → EReal) : Prop := IsBipotential (innerₗ H) b

/-- Characterization of `IsInnerBipotential` using `⟪x, y⟫_ℝ` and `innerₗ H`. -/
theorem isInnerBipotential_iff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : H → H → EReal} :
    IsInnerBipotential H b ↔ ((∀ x y, b x y ≠ ⊥) ∧ (∀ x, (∃ y, b x y ≠ ⊤) →
        Convex ℝ {p : H × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x)) ∧
      (∀ y, (∃ x, b x y ≠ ⊤) →
        Convex ℝ {p : H × ℝ | b p.1 y ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (fun x ↦ b x y))) ∧
      (∀ x y, (⟪x, y⟫_ℝ : EReal) ≤ b x y) ∧ (∀ x y,
        (y ∈ subdifferential (innerₗ H) (fun x' ↦ b x' y) x ↔
          x ∈ subdifferential (innerₗ H) (fun y' ↦ b x y') y) ∧
        (x ∈ subdifferential (innerₗ H) (fun y' ↦ b x y') y ↔ b x y = (⟪x, y⟫_ℝ : EReal))) := by
  simp only [isBipotential_iff, flip_innerₗ, innerₗ_apply_apply]

/-- **Separable Fenchel bipotential theorem** for `(x, y) ↦ φ x + fenchelConjugate B φ y`. -/
theorem isBipotential_add_fenchelConjugate {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y : F, ∀ x, B x y = ℓ x) (hBc : ∀ x, Continuous (B x))
    {φ : E → EReal} (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    IsBipotential B (fun x y ↦ φ x + fenchelConjugate B φ y) := by
  have hfun : PaperLib.Bipotential.fenchelBipotential B φ =
      fun x y ↦ φ x + fenchelConjugate B φ y :=
    funext fun x ↦ funext fun y ↦ PaperLib.Bipotential.fenchelBipotential_def B φ x y
  exact hfun ▸ PaperLib.Bipotential.isBipotential_fenchelBipotential hBc hB hφ_conv hφ_lsc
    hφ_proper.2 hφ_proper.1

/-- Separable dual bipotential `(x, ξ) ↦ φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ`. -/
theorem isDualBipotential_add_fenchelConjugate {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    IsDualBipotential E (fun x ξ ↦ φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ) := by
  have hfun : PaperLib.Bipotential.fenchelBipotential (topDualPairing ℝ E).flip φ =
      fun x ξ ↦ φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ :=
    funext fun x ↦ funext fun ξ ↦
      PaperLib.Bipotential.fenchelBipotential_def (topDualPairing ℝ E).flip φ x ξ
  exact hfun ▸ PaperLib.Bipotential.isBipotential_fenchelBipotential_topDualPairing
    hφ_conv hφ_lsc hφ_proper.2 hφ_proper.1

/-- Separable inner-product bipotential `(x, y) ↦ φ x + fenchelConjugate (innerₗ H) φ y`. -/
theorem isInnerBipotential_add_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ_proper : (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥)
    (hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hφ_lsc : LowerSemicontinuous φ) :
    IsInnerBipotential H (fun x y ↦ φ x + fenchelConjugate (innerₗ H) φ y) := by
  have hfun : PaperLib.Bipotential.fenchelBipotential (innerₗ H) φ =
      fun x y ↦ φ x + fenchelConjugate (innerₗ H) φ y :=
    funext fun x ↦ funext fun y ↦ PaperLib.Bipotential.fenchelBipotential_def (innerₗ H) φ x y
  exact hfun ▸ PaperLib.Bipotential.isBipotential_fenchelBipotential_innerₗ
    hφ_conv hφ_lsc hφ_proper.2 hφ_proper.1
end Bipotential
/-! ### Matei's quadratic Fenchel conjugate sandwich on real inner product spaces -/
section QuadraticConjugateSandwich
/-- Any `χ : E → ℝ` sandwiched between `α * ‖x‖ ^ 2` and `β * ‖x‖ ^ 2` vanishes at `0`. -/
theorem apply_zero_eq_zero_of_norm_sq_sandwich {E : Type*} [SeminormedAddCommGroup E] {χ : E → ℝ}
    {α β : ℝ} (hχ : ∀ x : E, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) : χ 0 = 0 :=
  le_antisymm (by simpa using (hχ 0).2) (by simpa using (hχ 0).1)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma fenchelConjugate_innerₗ_coe_le_and_ne_top {χ : H → ℝ} {α : ℝ} (hα : 0 < α)
    (hχ_low : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x) (y : H) :
    fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y ≤
        (((1 / (4 * α)) * ‖y‖ ^ 2 : ℝ) : EReal) ∧
      fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y ≠ ⊤ := by
  have hle : fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y ≤
      (((1 / (4 * α)) * ‖y‖ ^ 2 : ℝ) : EReal) := fenchelConjugate_le (innerₗ H) fun x ↦ by
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hid : (1 / (4 * α)) * ‖y‖ ^ 2 - (‖x‖ * ‖y‖ - α * ‖x‖ ^ 2) =
        α * (‖x‖ - ‖y‖ / (2 * α)) ^ 2 := by field_simp [hα.ne']; ring
    linarith [hχ_low x, real_inner_le_norm x y,
      show 0 ≤ α * (‖x‖ - ‖y‖ / (2 * α)) ^ 2 by positivity]
  exact ⟨hle, ne_top_of_le_ne_top (EReal.coe_ne_top _) hle⟩

/-- Under `0 < α` and `∀ x, α * ‖x‖ ^ 2 ≤ χ x`, `(legendreTransformToReal χ y : EReal)` equals
`fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y`. -/
theorem coe_legendreTransformToReal_eq {χ : H → ℝ} {α : ℝ} (hα : 0 < α)
    (hχ_low : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x) (y : H) :
    (legendreTransformToReal χ y : EReal) =
      fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y :=
  coe_legendreTransformToReal (fenchelConjugate_innerₗ_coe_le_and_ne_top hα hχ_low y).2

/-- **Quadratic upper bound**: `legendreTransformToReal χ y ≤ (1 / (4 * α)) * ‖y‖ ^ 2`. -/
theorem legendreTransformToReal_le_one_div_four_mul {χ : H → ℝ} {α : ℝ} (hα : 0 < α)
    (hχ_low : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x) (y : H) :
    legendreTransformToReal χ y ≤ (1 / (4 * α)) * ‖y‖ ^ 2 := by
  rw [← EReal.coe_le_coe_iff, coe_legendreTransformToReal_eq hα hχ_low y]
  exact (fenchelConjugate_innerₗ_coe_le_and_ne_top hα hχ_low y).1

/-- **Quadratic lower bound**: `(1 / (4 * β)) * ‖y‖ ^ 2 ≤ legendreTransformToReal χ y`. -/
theorem one_div_four_mul_le_legendreTransformToReal {χ : H → ℝ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) (y : H) :
    (1 / (4 * β)) * ‖y‖ ^ 2 ≤ legendreTransformToReal χ y := by
  rw [← EReal.coe_le_coe_iff, coe_legendreTransformToReal_eq hα (fun x ↦ (hχ x).1) y]
  refine le_trans ?_
    (sub_le_fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) ((1 / (2 * β)) • y) y)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hup := (hχ ((1 / (2 * β)) • y)).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * β))] at hup
  have hcalc : (1 / (2 * β)) * ‖y‖ ^ 2 - β * ((1 / (2 * β)) * ‖y‖) ^ 2 =
      (1 / (4 * β)) * ‖y‖ ^ 2 := by field_simp [hβ.ne']; ring
  linarith

/-- **Matei's `(1 - β)` quadratic lower bound**: `(1 - β) * ‖y‖ ^ 2 ≤ χ⋆ y`. -/
theorem one_sub_mul_norm_sq_le_legendreTransformToReal {χ : H → ℝ} {α β : ℝ} (hα : 0 < α)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) (y : H) :
    (1 - β) * ‖y‖ ^ 2 ≤ legendreTransformToReal χ y := by
  rw [← EReal.coe_le_coe_iff, coe_legendreTransformToReal_eq hα (fun x ↦ (hχ x).1) y]
  refine le_trans ?_ (sub_le_fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)) y y)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq]
  linarith [(hχ y).2]

/-- Under `0 < α`, `0 < β`, and the sandwich on `χ`, `legendreTransformToReal χ 0 = 0`. -/
theorem legendreTransformToReal_zero {χ : H → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) : legendreTransformToReal χ 0 = 0 :=
  le_antisymm (by simpa using legendreTransformToReal_le_one_div_four_mul hα (fun x ↦ (hχ x).1) 0)
    (by simpa using one_div_four_mul_le_legendreTransformToReal hα hβ hχ 0)

/-- Under `0 < α` and `∀ x, α * ‖x‖ ^ 2 ≤ χ x`, `legendreTransformToReal χ` is convex on `H`. -/
theorem convexOn_legendreTransformToReal {χ : H → ℝ} {α : ℝ} (hα : 0 < α)
    (hχ_low : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x) : ConvexOn ℝ Set.univ (legendreTransformToReal χ) := by
  simpa only [← legendreTransformToReal_apply] using
    convexOn_univ_toReal (convex_epigraph_fenchelConjugate (innerₗ H) (fun x ↦ (χ x : EReal)))
      (fun y ↦ fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (χ 0)) y)
      (fun y ↦ (fenchelConjugate_innerₗ_coe_le_and_ne_top hα hχ_low y).2)

private lemma abs_legendreTransformToReal_le_sq {χ : H → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) (y : H) :
    |legendreTransformToReal χ y| ≤ (1 / (4 * α)) * ‖y‖ ^ 2 := by
  rw [abs_of_nonneg ((by positivity : 0 ≤ (1 / (4 * β)) * ‖y‖ ^ 2).trans
    (one_div_four_mul_le_legendreTransformToReal hα hβ hχ y))]
  exact legendreTransformToReal_le_one_div_four_mul hα (fun x ↦ (hχ x).1) y

/-- Explicit two-point quadratic Lipschitz bounds on `legendreTransformToReal χ`. -/
theorem abs_legendreTransformToReal_sub_le {χ : H → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) (y₁ y₂ : H) :
    |legendreTransformToReal χ y₁ - legendreTransformToReal χ y₂| ≤
        (5 / (4 * α)) * (‖y₁‖ + ‖y₂‖) * ‖y₁ - y₂‖ ∧
      |legendreTransformToReal χ y₁ - legendreTransformToReal χ y₂| ≤
        (7 / (4 * α)) * (‖y₁‖ + ‖y₂‖ + 1) * ‖y₁ - y₂‖ := by
  have hconv := convexOn_legendreTransformToReal hα (fun x ↦ (hχ x).1)
  have habs := abs_legendreTransformToReal_le_sq hα hβ hχ
  have habs1 (y : H) : |legendreTransformToReal χ y| ≤ (1 / (4 * α)) * (‖y‖ ^ 2 + 1) :=
    (habs y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact ⟨(hconv.abs_sub_le_of_abs_le_mul_norm_sq (by positivity) habs y₁ y₂).trans_eq (by ring),
    (hconv.abs_sub_le_of_abs_le_mul_norm_sq_add_one habs1 y₁ y₂).trans_eq (by ring)⟩

/-- `legendreTransformToReal χ` is locally Lipschitz on `H` (without finite-dimensionality). -/
theorem locallyLipschitz_legendreTransformToReal {χ : H → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) :
    LocallyLipschitz (legendreTransformToReal χ) :=
  let hc := convexOn_legendreTransformToReal hα (fun x ↦ (hχ x).1)
  hc.locallyLipschitz_of_abs_le_mul_norm_sq_add_one (M := 1 / (4 * α)) fun y ↦
    (abs_legendreTransformToReal_le_sq hα hβ hχ y).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

/-- `legendreTransformToReal χ` is continuous on `H` (in any dimension). -/
theorem continuous_legendreTransformToReal {χ : H → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) :
    Continuous (legendreTransformToReal χ) :=
  (locallyLipschitz_legendreTransformToReal hα hβ hχ).continuous

/-- `legendreTransformToReal χ` is lower semicontinuous on `H`. -/
theorem lowerSemicontinuous_legendreTransformToReal {χ : H → ℝ} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) :
    LowerSemicontinuous (legendreTransformToReal χ) :=
  (continuous_legendreTransformToReal hα hβ hχ).lowerSemicontinuous

/-- **Separable Hilbert bipotential and joint coercivity under Matei's sandwich.** -/
theorem isInnerBipotential_coe_add_legendreTransformToReal [CompleteSpace H] {χ : H → ℝ}
    {α β : ℝ} (hχ_conv : ConvexOn ℝ Set.univ χ) (hα : 0 < α)
    (hχ : ∀ x : H, α * ‖x‖ ^ 2 ≤ χ x ∧ χ x ≤ β * ‖x‖ ^ 2) :
    Continuous χ ∧
      IsInnerBipotential H (fun x y ↦ ((χ x + legendreTransformToReal χ y : ℝ) : EReal)) ∧
      ∀ x y : H, min α (1 - β) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ χ x + legendreTransformToReal χ y := by
  have hχ_cont : Continuous χ :=
    hχ_conv.continuous_of_abs_le_mul_norm_sq_add_one (M := max β 0) fun x ↦ by
      rw [abs_of_nonneg ((by positivity : 0 ≤ α * ‖x‖ ^ 2).trans (hχ x).1)]
      exact (hχ x).2.trans ((mul_le_mul_of_nonneg_right (le_max_left β 0) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (le_max_right β 0)))
  have hbip := isInnerBipotential_add_fenchelConjugate (φ := fun x ↦ (χ x : EReal))
    ⟨⟨0, EReal.coe_ne_top _⟩, fun x ↦ EReal.coe_ne_bot _⟩ hχ_conv.convex_epigraph_coe
    (continuous_coe_real_ereal.comp hχ_cont).lowerSemicontinuous
  have hfun : (fun x y ↦ ((χ x + legendreTransformToReal χ y : ℝ) : EReal)) =
      fun x y ↦ (χ x : EReal) + fenchelConjugate (innerₗ H) (fun z ↦ (χ z : EReal)) y :=
    funext₂ fun x y ↦ by rw [EReal.coe_add, coe_legendreTransformToReal_eq hα (fun z ↦ (hχ z).1)]
  refine ⟨hχ_cont, hfun ▸ hbip, fun x y ↦ ?_⟩
  linarith [(hχ x).1, one_sub_mul_norm_sq_le_legendreTransformToReal hα hχ y,
    mul_le_mul_of_nonneg_right (min_le_left α (1 - β)) (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right (min_le_right α (1 - β)) (sq_nonneg ‖y‖)]
end QuadraticConjugateSandwich
/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/
section Witnesses
/-- **Self-dual quadratic energy** on any real inner product space `H`. -/
theorem legendreTransformToReal_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y : H) :
    legendreTransformToReal (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2) y = (1 / 2) * ‖y‖ ^ 2 := by
  linarith [one_div_four_mul_le_legendreTransformToReal (χ := fun x : H ↦ (1 / 2) * ‖x‖ ^ 2)
      (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) y,
    legendreTransformToReal_le_one_div_four_mul (χ := fun x : H ↦ (1 / 2) * ‖x‖ ^ 2)
      (α := 1 / 2) (by norm_num) (fun _ ↦ le_rfl) y]

/-- **Concrete positive witness on `ℝ`**: `χ x = (1 / 2) * ‖x‖ ^ 2`. -/
theorem isInnerBipotential_half_norm_sq_real :
    IsInnerBipotential ℝ (fun x y : ℝ ↦ (((1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) ∧
      legendreTransformToReal (fun x : ℝ ↦ (1 / 2) * ‖x‖ ^ 2) 1 = 1 / 2 ∧
      (((1 / 2) * ‖(1 : ℝ)‖ ^ 2 + (1 / 2) * ‖(1 : ℝ)‖ ^ 2 : ℝ) : EReal) =
        (⟪(1 : ℝ), (1 : ℝ)⟫_ℝ : EReal) ∧
      (⟪(1 : ℝ), (-1 : ℝ)⟫_ℝ : EReal) <
        (((1 / 2) * ‖(1 : ℝ)‖ ^ 2 + (1 / 2) * ‖(-1 : ℝ)‖ ^ 2 : ℝ) : EReal) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2) * ‖x‖ ^ 2) := by
    simpa only [funext legendreTransformToReal_half_norm_sq] using
      convexOn_legendreTransformToReal (χ := fun x : ℝ ↦ (1 / 2) * ‖x‖ ^ 2) (α := 1 / 2)
        (by norm_num) (fun _ ↦ le_rfl)
  obtain ⟨-, hbip, -⟩ := isInnerBipotential_coe_add_legendreTransformToReal hconv
    (α := 1 / 2) (β := 1 / 2) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  simp only [legendreTransformToReal_half_norm_sq] at hbip
  refine ⟨hbip, by rw [legendreTransformToReal_half_norm_sq]; norm_num, ?_, ?_⟩ <;>
    · simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, EReal.coe_eq_coe_iff,
        EReal.coe_lt_coe_iff]; norm_num

/-- **Concrete negative witness (`b = 0` on `ℝ × ℝ`)** failing `(B x y : EReal) ≤ b x y`. -/
theorem not_isInnerBipotential_zero_real :
    ¬ ((⟪(1 : ℝ), (1 : ℝ)⟫_ℝ : EReal) ≤ (0 : EReal)) ∧
      ¬ IsInnerBipotential ℝ (fun _ _ : ℝ ↦ (0 : EReal)) ∧
      ¬ IsDualBipotential ℝ (fun _ _ ↦ (0 : EReal)) := by
  have hnotle : ¬ ((⟪(1 : ℝ), (1 : ℝ)⟫_ℝ : EReal) ≤ (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; simp
  refine ⟨hnotle, fun h ↦ hnotle (by simpa only [innerₗ_apply_apply] using h.pairing_le 1 1),
    fun h ↦ ?_⟩
  have h1 := h.pairing_le 1 (ContinuousLinearMap.id ℝ ℝ)
  simp only [LinearMap.flip_apply, topDualPairing_apply, ContinuousLinearMap.id_apply,
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1; linarith

/-- **Concrete sharpness witness (`b x y = x ^ 2 + y ^ 2`)** failing reciprocity at `(1, 2)`. -/
theorem not_isInnerBipotential_norm_sq_add_real :
    (∀ x y : ℝ, (⟪x, y⟫_ℝ : EReal) ≤ ((x ^ 2 + y ^ 2 : ℝ) : EReal)) ∧
      (2 : ℝ) ∈ subdifferential (innerₗ ℝ) (fun x' : ℝ ↦ ((x' ^ 2 + 2 ^ 2 : ℝ) : EReal)) 1 ∧
      ¬ IsInnerBipotential ℝ (fun x y : ℝ ↦ ((x ^ 2 + y ^ 2 : ℝ) : EReal)) := by
  have hle : ∀ x y : ℝ, (⟪x, y⟫_ℝ : EReal) ≤ ((x ^ 2 + y ^ 2 : ℝ) : EReal) := fun x y ↦ by
    rw [EReal.coe_le_coe_iff]; change y * x ≤ x ^ 2 + y ^ 2
    nlinarith [sq_nonneg (x - y / 2), sq_nonneg y]
  have hsub : (2 : ℝ) ∈ subdifferential (innerₗ ℝ)
      (fun x' : ℝ ↦ ((x' ^ 2 + 2 ^ 2 : ℝ) : EReal)) 1 := by
    rw [mem_subdifferential_coe_iff]; intro x'; rw [innerₗ_apply_apply]
    change (1 ^ 2 + 2 ^ 2 : ℝ) + 2 * (x' - 1) ≤ x' ^ 2 + 2 ^ 2; nlinarith [sq_nonneg (x' - 1)]
  refine ⟨hle, hsub, fun h ↦ ?_⟩
  have heq := (h.mem_subdifferential_left_iff_eq 1 2).1 hsub
  rw [innerₗ_apply_apply, EReal.coe_eq_coe_iff] at heq
  change (1 ^ 2 + 2 ^ 2 : ℝ) = 2 * 1 at heq; linarith
end Witnesses
end ConvexAnalysis
