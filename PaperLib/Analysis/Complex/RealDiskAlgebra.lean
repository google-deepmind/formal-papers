/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.RealSubalgebra
public import Mathlib.Analysis.Analytic.Order

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Real Disc Algebra $A_{\mathbb{R}}(\mathbb{D})$

This module constructs the real-symmetric disc algebra
$A_{\mathbb{R}}(\mathbb{D}) = \{f \in A(\mathbb{D}) : f(\bar{z}) = \overline{f(z)}\}$ as a
norm-closed real Banach subalgebra of `Complex.DiskAlgebra`, establishes its isometric embedding
into $H^\infty_{\mathbb{R}}(B(0, 1))$ (`Complex.HInftyRealSubalg`) and uniformly convergent
radial dilations, proves pointwise invertibility criteria for units, pairs, and triples via
Schwarz symmetrization, establishes the stable-rank lower bounds
$\mathrm{bsr}(A_{\mathbb{R}}(\mathbb{D})) \ge 2$ and
$\mathrm{tsr}(A_{\mathbb{R}}(\mathbb{D})) \ge 2$, develops real linear and quadratic polynomial
factors, proves reducibility of invertible pairs with zero-free first entry on $B(0, 1)$, and
proves the uniform Riesz--Blaschke tail factorization theorem in $A_{\mathbb{R}}(\mathbb{D})$.

## Main declarations

* `Complex.diskSchwarzSymm`, `Complex.IsDiskSchwarzSymmetric`,
  `Complex.isDiskSchwarzSymmetric_iff_forall_Ioo_im_eq_zero`,
  `Complex.isDiskSchwarzSymmetric_iff_forall_Icc_im_eq_zero`, `Complex.RealDiskAlgebra`,
  `Complex.isClosed_realDiskAlgebra`, `Complex.instCompleteSpaceRealDiskAlgebra`,
  `Complex.realDiskCoord`, `Complex.norm_realDiskCoord`.
* `Complex.realDiskAlgebraToHInftyReal`, `Complex.norm_realDiskAlgebraToHInftyReal`,
  `Complex.isometry_realDiskAlgebraToHInftyReal`, `Complex.realDiskDilate`,
  `Complex.norm_realDiskDilate_le`, `Complex.tendsto_realDiskDilate`,
  `Complex.hInftyRealToRealDiskAlgebraDilate`,
  `Complex.norm_hInftyRealToRealDiskAlgebraDilate_le`,
  `Complex.hInftyRealToRealDiskAlgebraDilate_realDiskAlgebraToHInftyReal`.
* `Complex.isUnit_realDiskAlgebra_iff`, `Complex.isUnit_realDiskAlgebra_iff_forall_ne_zero`,
  `Complex.isInvertiblePair_realDiskAlgebra_iff`,
  `Complex.isInvertiblePair_realDiskAlgebra_iff_forall_ne_zero`,
  `Complex.isInvertibleTriple_realDiskAlgebra_iff`,
  `Complex.not_hasBassStableRankOne_realDiskAlgebra`,
  `Complex.not_hasTopStableRankOne_realDiskAlgebra`.
* `Complex.realLinFactor`, `Complex.realQuadFactor`, `Complex.realQuadFactor_ofReal`,
  `Complex.continuous_realLinFactor`, `Complex.continuous_realQuadFactor`,
  `Complex.realQuadFactor_pos_on_Icc`,
  `Complex.isReduciblePair_realDiskAlgebra_of_forall_ball_ne_zero`,
  `Complex.exists_realDiskAlgebra_riesz_factorization_approx`.
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section SchwarzReflectionAndRealDiskAlgebra

private lemma conj_mem_closedBall_zero_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    conj z ∈ closedBall (0 : ℂ) 1 := by
  simpa only [mem_closedBall_zero_iff, norm_conj] using hz

private lemma ofReal_mem_closedBall_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hx

private lemma diskZeroExtend_conjMap (f : C(closedBall (0 : ℂ) 1, ℂ)) (z : ℂ) :
    diskZeroExtend
      ⟨fun w : closedBall (0 : ℂ) 1 ↦ conj
          (f ⟨conj w.val, conj_mem_closedBall_zero_one w.property⟩),
        Complex.continuous_conj.comp
          (f.continuous.comp ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _))⟩
      z = conj (diskZeroExtend f (conj z)) := by
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · rw [diskZeroExtend_of_mem _ hz, diskZeroExtend_of_mem _ (conj_mem_closedBall_zero_one hz)]; rfl
  · have hcz : conj z ∉ closedBall (0 : ℂ) 1 :=
      fun hc ↦ hz (by simpa using conj_mem_closedBall_zero_one hc)
    rw [diskZeroExtend_of_notMem _ hz, diskZeroExtend_of_notMem _ hcz, map_zero]

/-- The Schwarz conjugate-reflection involution $f^*(z) = \overline{f(\bar{z})}$ on
$A(\mathbb{D})$. -/
noncomputable def diskSchwarzSymm (f : DiskAlgebra) : DiskAlgebra :=
  ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦
      conj (f.val ⟨conj z.val,
        mem_closedBall_zero_iff.mpr
          (le_of_eq_of_le (norm_conj z.val) (mem_closedBall_zero_iff.mp z.property))⟩),
    Complex.continuous_conj.comp
      (f.val.continuous.comp ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _))⟩,
    by
      rw [mem_diskAlgebra_iff]
      intro z hz
      have hcc : DifferentiableAt ℂ (conj ∘ diskZeroExtend f.val ∘ conj) z :=
        differentiableAt_conj_conj_iff.mpr
          (f.property.differentiableAt (isOpen_ball.mem_nhds (conj_mem_ball_zero_one hz)))
      have heq : diskZeroExtend
          ⟨fun w : closedBall (0 : ℂ) 1 ↦
              conj (f.val ⟨conj w.val,
                mem_closedBall_zero_iff.mpr
                  (le_of_eq_of_le (norm_conj w.val) (mem_closedBall_zero_iff.mp w.property))⟩),
            Complex.continuous_conj.comp
              (f.val.continuous.comp
                ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _))⟩ =
          conj ∘ diskZeroExtend f.val ∘ conj := funext (diskZeroExtend_conjMap f.val)
      rw [heq]; exact hcc.differentiableWithinAt⟩

/-- Underlying continuous map of `Complex.diskSchwarzSymm`. -/
lemma diskSchwarzSymm_def (f : DiskAlgebra) :
    (diskSchwarzSymm f).val =
      ⟨fun z : closedBall (0 : ℂ) 1 ↦
          conj (f.val ⟨conj z.val,
            mem_closedBall_zero_iff.mpr
              (le_of_eq_of_le (norm_conj z.val) (mem_closedBall_zero_iff.mp z.property))⟩),
        Complex.continuous_conj.comp
          (f.val.continuous.comp
            ((Complex.continuous_conj.comp continuous_subtypeVal).subtype_mk _))⟩ := rfl

@[simp, grind =]
lemma coe_diskSchwarzSymm_apply (f : DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    (diskSchwarzSymm f).val z =
      conj (f.val ⟨conj z.val,
        mem_closedBall_zero_iff.mpr
          (le_of_eq_of_le (norm_conj z.val) (mem_closedBall_zero_iff.mp z.property))⟩) := rfl

@[simp]
lemma diskSchwarzSymm_diskSchwarzSymm (f : DiskAlgebra) :
    diskSchwarzSymm (diskSchwarzSymm f) = f := by apply Subtype.ext; ext z; simp

/-- `Complex.diskSchwarzSymm` is an involution on $A(\mathbb{D})$. -/
theorem diskSchwarzSymm_involutive : Function.Involutive diskSchwarzSymm :=
  diskSchwarzSymm_diskSchwarzSymm

@[simp]
lemma diskSchwarzSymm_add (f g : DiskAlgebra) :
    diskSchwarzSymm (f + g) = diskSchwarzSymm f + diskSchwarzSymm g := by
  apply Subtype.ext; ext z; simp

@[simp]
lemma diskSchwarzSymm_mul (f g : DiskAlgebra) :
    diskSchwarzSymm (f * g) = diskSchwarzSymm f * diskSchwarzSymm g := by
  apply Subtype.ext; ext z; simp

@[simp]
lemma diskSchwarzSymm_one : diskSchwarzSymm (1 : DiskAlgebra) = 1 := by
  apply Subtype.ext; ext z; simp

@[simp]
lemma diskSchwarzSymm_zero : diskSchwarzSymm (0 : DiskAlgebra) = 0 := by
  apply Subtype.ext; ext z; simp

@[simp]
lemma diskSchwarzSymm_real_smul (r : ℝ) (f : DiskAlgebra) :
    diskSchwarzSymm (r • f) = r • diskSchwarzSymm f := by
  apply Subtype.ext; ext z
  change conj ((r : ℂ) * f.val ⟨conj z.val, _⟩) = (r : ℂ) * conj (f.val ⟨conj z.val, _⟩)
  rw [map_mul, Complex.conj_ofReal]

/-- `Complex.diskSchwarzSymm` preserves the supremum norm on $A(\mathbb{D})$. -/
theorem norm_diskSchwarzSymm (f : DiskAlgebra) : ‖diskSchwarzSymm f‖ = ‖f‖ := by
  have hle : ∀ g : DiskAlgebra, ‖diskSchwarzSymm g‖ ≤ ‖g‖ := fun g ↦
    (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun z ↦ by
      change ‖(diskSchwarzSymm g).val z‖ ≤ ‖g‖
      rw [coe_diskSchwarzSymm_apply, norm_conj]
      exact norm_diskAlgebra_apply_le g _
  exact le_antisymm (hle f) (by simpa using hle (diskSchwarzSymm f))

/-- `Complex.diskSchwarzSymm` is continuous on $A(\mathbb{D})$. -/
theorem continuous_diskSchwarzSymm : Continuous diskSchwarzSymm := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun {g} hg ↦ ?_⟩
  rw [dist_eq_norm] at hg ⊢
  have hsub : diskSchwarzSymm g - diskSchwarzSymm f = diskSchwarzSymm (g - f) := by
    apply Subtype.ext; ext z; simp
  rwa [hsub, norm_diskSchwarzSymm]

/-- Compatibility of `Complex.diskSchwarzSymm` with `Complex.schwarzSymmHInfty`. -/
lemma diskAlgebraToHInfty_diskSchwarzSymm (f : DiskAlgebra) :
    diskAlgebraToHInfty (diskSchwarzSymm f) = schwarzSymmHInfty (diskAlgebraToHInfty f) := by
  apply Subtype.ext; ext z; simp

/-- An element $f \in A(\mathbb{D})$ is *Schwarz-symmetric* if $f^* = f$. -/
def IsDiskSchwarzSymmetric (f : DiskAlgebra) : Prop := diskSchwarzSymm f = f

/-- Explicit formula for `Complex.IsDiskSchwarzSymmetric`. -/
lemma isDiskSchwarzSymmetric_def (f : DiskAlgebra) :
    IsDiskSchwarzSymmetric f = (diskSchwarzSymm f = f) := rfl

@[simp, grind =]
lemma isDiskSchwarzSymmetric_iff {f : DiskAlgebra} :
    IsDiskSchwarzSymmetric f ↔ diskSchwarzSymm f = f := Iff.rfl

/-- An element $f \in A(\mathbb{D})$ is Schwarz-symmetric iff it is real-valued on $(-1, 1)$. -/
theorem isDiskSchwarzSymmetric_iff_forall_Ioo_im_eq_zero {f : DiskAlgebra} :
    IsDiskSchwarzSymmetric f ↔
      ∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        (f.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩).im = 0 := by
  refine ⟨fun hf x hx ↦ ?_, fun hreal ↦ ?_⟩
  · have h := congrArg (fun g : DiskAlgebra ↦
        g.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩) hf
    rw [coe_diskSchwarzSymm_apply] at h
    have hpt : (⟨conj (x : ℂ), conj_mem_closedBall_zero_one
        (ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx))⟩ : closedBall (0 : ℂ) 1) =
        ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ :=
      Subtype.ext (Complex.conj_ofReal x)
    rw [hpt] at h
    exact Complex.conj_eq_iff_im.mp h
  · rw [isDiskSchwarzSymmetric_iff]
    refine eq_of_eqOn_ball_diskAlgebra fun z ↦ ?_
    have hf_an := DifferentiableOn.analyticOnNhd f.property isOpen_ball
    have hfs_an := DifferentiableOn.analyticOnNhd (diskSchwarzSymm f).property isOpen_ball
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
        diskZeroExtend (diskSchwarzSymm f).val w = diskZeroExtend f.val w := by
      rw [Filter.frequently_iff]
      intro U hU
      rcases mem_nhdsWithin_iff.mp hU with ⟨δ, hδ_pos, hδ_sub⟩
      let x : ℝ := min (1 / 2) (δ / 2)
      have hx_pos : 0 < x := lt_min (by norm_num) (half_pos hδ_pos)
      have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, (min_le_left _ _).trans_lt (by norm_num)⟩
      have hx_mem : (x : ℂ) ∈ ball (0 : ℂ) δ ∩ ({0} : Set ℂ)ᶜ :=
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos),
          Complex.ofReal_ne_zero.mpr hx_pos.ne'⟩
      refine ⟨(x : ℂ), hδ_sub hx_mem, ?_⟩
      have hxc := ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx_ioo)
      rw [diskZeroExtend_of_mem _ hxc, diskZeroExtend_of_mem _ hxc, coe_diskSchwarzSymm_apply]
      have hpt : (⟨conj (x : ℂ), conj_mem_closedBall_zero_one hxc⟩ : closedBall (0 : ℂ) 1) =
          ⟨(x : ℂ), hxc⟩ := Subtype.ext (Complex.conj_ofReal x)
      rw [hpt]; exact Complex.conj_eq_iff_im.mpr (hreal x hx_ioo)
    have heq := hfs_an.eqOn_of_preconnected_of_frequently_eq hf_an
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hfreq z.property
    rwa [diskZeroExtend_of_mem _ (ball_subset_closedBall z.property),
      diskZeroExtend_of_mem _ (ball_subset_closedBall z.property)] at heq

/-- An element $f \in A(\mathbb{D})$ is Schwarz-symmetric iff it is real-valued on $[-1, 1]$. -/
theorem isDiskSchwarzSymmetric_iff_forall_Icc_im_eq_zero {f : DiskAlgebra} :
    IsDiskSchwarzSymmetric f ↔
      ∀ x : ℝ, (hx : x ∈ Icc (-1 : ℝ) 1) →
        (f.val ⟨(x : ℂ), by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact hx⟩).im = 0 := by
  refine ⟨fun hf x hx ↦ ?_, fun hreal ↦
    isDiskSchwarzSymmetric_iff_forall_Ioo_im_eq_zero.mpr fun x hx ↦ hreal x ⟨hx.1.le, hx.2.le⟩⟩
  have h := congrArg (fun g : DiskAlgebra ↦ g.val ⟨(x : ℂ), ofReal_mem_closedBall_of_mem_Icc hx⟩) hf
  rw [coe_diskSchwarzSymm_apply] at h
  have hpt : (⟨conj (x : ℂ), conj_mem_closedBall_zero_one
      (ofReal_mem_closedBall_of_mem_Icc hx)⟩ : closedBall (0 : ℂ) 1) =
      ⟨(x : ℂ), ofReal_mem_closedBall_of_mem_Icc hx⟩ := Subtype.ext (Complex.conj_ofReal x)
  rw [hpt] at h
  exact Complex.conj_eq_iff_im.mp h

/-- The real disc algebra $A_{\mathbb{R}}(\mathbb{D}) = \{f \in A(\mathbb{D}) : f^* = f\}$,
realized as a unital $\mathbb{R}$-subalgebra of `Complex.DiskAlgebra`. -/
noncomputable def RealDiskAlgebra : Subalgebra ℝ DiskAlgebra where
  carrier := {f : DiskAlgebra | IsDiskSchwarzSymmetric f}
  mul_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isDiskSchwarzSymmetric_iff, diskSchwarzSymm_mul, hf, hg]
  one_mem' := by rw [Set.mem_ofPred_eq, isDiskSchwarzSymmetric_iff, diskSchwarzSymm_one]
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isDiskSchwarzSymmetric_iff, diskSchwarzSymm_add, hf, hg]
  zero_mem' := by rw [Set.mem_ofPred_eq, isDiskSchwarzSymmetric_iff, diskSchwarzSymm_zero]
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, isDiskSchwarzSymmetric_iff, Algebra.algebraMap_eq_smul_one,
      diskSchwarzSymm_real_smul, diskSchwarzSymm_one]

/-- Explicit carrier formula for `Complex.RealDiskAlgebra`. -/
lemma realDiskAlgebra_def :
    (RealDiskAlgebra : Set DiskAlgebra) = {f : DiskAlgebra | IsDiskSchwarzSymmetric f} := rfl

@[simp, grind =]
lemma mem_realDiskAlgebra_iff {f : DiskAlgebra} :
    f ∈ RealDiskAlgebra ↔ IsDiskSchwarzSymmetric f := Iff.rfl

/-- $A_{\mathbb{R}}(\mathbb{D})$ is norm-closed in $A(\mathbb{D})$. -/
theorem isClosed_realDiskAlgebra : IsClosed (RealDiskAlgebra : Set DiskAlgebra) :=
  isClosed_eq continuous_diskSchwarzSymm continuous_id

/-- Complete real Banach-algebra instance on $A_{\mathbb{R}}(\mathbb{D})$. -/
instance instCompleteSpaceRealDiskAlgebra : CompleteSpace RealDiskAlgebra :=
  isClosed_realDiskAlgebra.completeSpace_coe

/-- The coordinate generator $z \mapsto z$ in $A_{\mathbb{R}}(\mathbb{D})$. -/
noncomputable def realDiskCoord : RealDiskAlgebra :=
  ⟨diskCoord, by apply Subtype.ext; ext z; simp⟩

/-- Explicit formula for `Complex.realDiskCoord`. -/
lemma realDiskCoord_def : realDiskCoord.val = diskCoord := rfl

@[simp, grind =]
lemma coe_realDiskCoord_apply (z : closedBall (0 : ℂ) 1) : realDiskCoord.val.val z = z.val := rfl

/-- The coordinate generator `Complex.realDiskCoord` has supremum norm $1$. -/
theorem norm_realDiskCoord : ‖realDiskCoord‖ = 1 := norm_diskCoord

/-- Canonical isometric $\mathbb{R}$-algebra embedding
$A_{\mathbb{R}}(\mathbb{D}) \hookrightarrow H^\infty_{\mathbb{R}}(B(0, 1))$. -/
noncomputable def realDiskAlgebraToHInftyReal : RealDiskAlgebra →ₐ[ℝ] HInftyRealSubalg where
  toFun f :=
    ⟨diskAlgebraToHInfty f.val, by
      rw [mem_HInftyRealSubalg_iff, isSchwarzSymmetric_iff, ← diskAlgebraToHInfty_diskSchwarzSymm,
        f.property]⟩
  map_one' := Subtype.ext (map_one diskAlgebraToHInfty)
  map_mul' f g := Subtype.ext (map_mul diskAlgebraToHInfty f.val g.val)
  map_zero' := Subtype.ext (map_zero diskAlgebraToHInfty)
  map_add' f g := Subtype.ext (map_add diskAlgebraToHInfty f.val g.val)
  commutes' r := by
    apply Subtype.ext
    change diskAlgebraToHInfty (algebraMap ℝ DiskAlgebra r) =
      algebraMap ℝ (HInftyBanachAlg (ball (0 : ℂ) 1)) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hsmul : diskAlgebraToHInfty ((r : ℂ) • (1 : DiskAlgebra)) =
        (r : ℂ) • (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by rw [map_smul, map_one]
    simpa [Complex.real_smul] using hsmul

/-- Explicit underlying formula for `Complex.realDiskAlgebraToHInftyReal`. -/
lemma realDiskAlgebraToHInftyReal_def (f : RealDiskAlgebra) :
    (realDiskAlgebraToHInftyReal f).val = diskAlgebraToHInfty f.val := rfl

@[simp, grind =]
lemma coe_realDiskAlgebraToHInftyReal_apply (f : RealDiskAlgebra) (z : ball (0 : ℂ) 1) :
    (realDiskAlgebraToHInftyReal f).val.val z =
        f.val.val ⟨z.val, ball_subset_closedBall z.property⟩ :=
  coe_diskAlgebraToHInfty_apply f.val z

/-- `Complex.realDiskAlgebraToHInftyReal` preserves the supremum norm. -/
theorem norm_realDiskAlgebraToHInftyReal (f : RealDiskAlgebra) :
    ‖realDiskAlgebraToHInftyReal f‖ = ‖f‖ := norm_diskAlgebraToHInfty f.val

/-- `Complex.realDiskAlgebraToHInftyReal` is an isometry. -/
theorem isometry_realDiskAlgebraToHInftyReal : Isometry realDiskAlgebraToHInftyReal :=
  AddMonoidHomClass.isometry_of_norm realDiskAlgebraToHInftyReal.toAddMonoidHom
    norm_realDiskAlgebraToHInftyReal

/-- Radial dilation $F \mapsto (z \mapsto F(r z))$ mapping $H^\infty_{\mathbb{R}}(B(0, 1))$ into
$A_{\mathbb{R}}(\mathbb{D})$ for $r \in [0, 1)$. -/
noncomputable def hInftyRealToRealDiskAlgebraDilate (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    HInftyRealSubalg →ₐ[ℝ] RealDiskAlgebra where
  toFun F :=
    ⟨hInftyToDiskAlgebraDilate r hr F.val, by
      rw [mem_realDiskAlgebra_iff, isDiskSchwarzSymmetric_iff]
      apply Subtype.ext; ext z
      rw [coe_diskSchwarzSymm_apply, coe_hInftyToDiskAlgebraDilate_apply,
        coe_hInftyToDiskAlgebraDilate_apply]
      have hsym := congrArg (fun G : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
          G.val ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr z.property⟩) F.property
      rw [coe_schwarzSymmHInfty_apply] at hsym
      have hconj : (⟨conj ((r : ℂ) * z.val),
          conj_mem_ball_zero_one (ofReal_mul_mem_ball_of_mem_Ico hr z.property)⟩ : ball (0 : ℂ) 1) =
          ⟨(r : ℂ) * conj z.val,
            ofReal_mul_mem_ball_of_mem_Ico hr (conj_mem_closedBall_zero_one z.property)⟩ := by
        apply Subtype.ext; simp
      rwa [hconj] at hsym⟩
  map_one' := Subtype.ext (map_one (hInftyToDiskAlgebraDilate r hr))
  map_mul' F G := Subtype.ext (map_mul (hInftyToDiskAlgebraDilate r hr) F.val G.val)
  map_zero' := Subtype.ext (map_zero (hInftyToDiskAlgebraDilate r hr))
  map_add' F G := Subtype.ext (map_add (hInftyToDiskAlgebraDilate r hr) F.val G.val)
  commutes' c := by
    apply Subtype.ext; apply Subtype.ext; ext z
    simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

/-- Explicit underlying formula for `Complex.hInftyRealToRealDiskAlgebraDilate`. -/
lemma hInftyRealToRealDiskAlgebraDilate_def (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyRealSubalg) :
    (hInftyRealToRealDiskAlgebraDilate r hr F).val = hInftyToDiskAlgebraDilate r hr F.val := rfl

@[simp, grind =]
lemma coe_hInftyRealToRealDiskAlgebraDilate_apply (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyRealSubalg) (z : closedBall (0 : ℂ) 1) :
    (hInftyRealToRealDiskAlgebraDilate r hr F).val.val z =
      F.val.val ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr z.property⟩ := rfl

/-- Radial dilation $H^\infty_{\mathbb{R}}(B(0, 1)) \to A_{\mathbb{R}}(\mathbb{D})$ is
contractive. -/
theorem norm_hInftyRealToRealDiskAlgebraDilate_le (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (F : HInftyRealSubalg) :
    ‖hInftyRealToRealDiskAlgebraDilate r hr F‖ ≤ ‖F‖ :=
  norm_hInftyToDiskAlgebraDilate_le r hr F.val

/-- Radial dilation $f_r(z) = f(r z)$ on $A_{\mathbb{R}}(\mathbb{D})$ for $r \in [0, 1)$. -/
noncomputable def realDiskDilate (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    RealDiskAlgebra →ₐ[ℝ] RealDiskAlgebra :=
  (hInftyRealToRealDiskAlgebraDilate r hr).comp realDiskAlgebraToHInftyReal

/-- Explicit composition formula for `Complex.realDiskDilate`. -/
lemma realDiskDilate_def (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    realDiskDilate r hr =
      (hInftyRealToRealDiskAlgebraDilate r hr).comp realDiskAlgebraToHInftyReal := rfl

@[simp, grind =]
lemma coe_realDiskDilate_apply (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (f : RealDiskAlgebra)
    (z : closedBall (0 : ℂ) 1) :
    (realDiskDilate r hr f).val.val z =
      f.val.val ⟨(r : ℂ) * z.val, ball_subset_closedBall
          (ofReal_mul_mem_ball_of_mem_Ico hr z.property)⟩ := by
  simp [realDiskDilate_def]

/-- Compatibility between `Complex.hInftyRealToRealDiskAlgebraDilate` and
`Complex.realDiskDilate`. -/
@[simp, grind =]
lemma hInftyRealToRealDiskAlgebraDilate_realDiskAlgebraToHInftyReal (r : ℝ)
    (hr : r ∈ Ico (0 : ℝ) 1) (f : RealDiskAlgebra) :
    hInftyRealToRealDiskAlgebraDilate r hr (realDiskAlgebraToHInftyReal f) =
      realDiskDilate r hr f := rfl

/-- Radial dilation on $A_{\mathbb{R}}(\mathbb{D})$ is contractive. -/
theorem norm_realDiskDilate_le (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (f : RealDiskAlgebra) :
    ‖realDiskDilate r hr f‖ ≤ ‖f‖ := norm_diskDilate_le r hr f.val

/-- Uniform convergence of radial dilations in $A_{\mathbb{R}}(\mathbb{D})$ as $r \to 1^-$. -/
theorem tendsto_realDiskDilate (f : RealDiskAlgebra) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Ico (0 : ℝ) 1 then realDiskDilate r hr f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_diskDilate f.val) ε hε] with r hr
  by_cases hmem : r ∈ Ico (0 : ℝ) 1
  · simp only [hmem, ↓reduceDIte] at hr ⊢; exact hr
  · simp only [hmem, ↓reduceDIte, dist_self]; exact hε

end SchwarzReflectionAndRealDiskAlgebra

section InvertibilityAndStableRankLowerBounds

private noncomputable def diskSymmetrize (h : DiskAlgebra) : RealDiskAlgebra :=
  ⟨(2⁻¹ : ℝ) • (h + diskSchwarzSymm h), by
    rw [mem_realDiskAlgebra_iff, isDiskSchwarzSymmetric_iff, diskSchwarzSymm_real_smul,
      diskSchwarzSymm_add, diskSchwarzSymm_diskSchwarzSymm, add_comm]⟩

/-- Equivalence of invertibility in $A_{\mathbb{R}}(\mathbb{D})$ and $A(\mathbb{D})$. -/
theorem isUnit_realDiskAlgebra_iff (f : RealDiskAlgebra) : IsUnit f ↔ IsUnit f.val := by
  refine ⟨fun hu ↦ hu.map RealDiskAlgebra.val.toMonoidHom, fun ⟨u, hu⟩ ↦ ?_⟩
  have hu_symm : diskSchwarzSymm (u : DiskAlgebra) = (u : DiskAlgebra) := hu ▸ f.property
  have hinv_symm : diskSchwarzSymm ((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra) =
      ((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra) := by
    have hmul : (u : DiskAlgebra) * diskSchwarzSymm ((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra) = 1 := by
      have hm := congrArg diskSchwarzSymm u.mul_inv
      rwa [diskSchwarzSymm_mul, diskSchwarzSymm_one, hu_symm] at hm
    exact (left_inv_eq_right_inv u.inv_mul hmul).symm
  let v : RealDiskAlgebra := ⟨((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra), hinv_symm⟩
  refine ⟨⟨f, v, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change f.val * ((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra) = 1; rw [← hu]; exact u.mul_inv
  · change ((u⁻¹ : DiskAlgebraˣ) : DiskAlgebra) * f.val = 1; rw [← hu]; exact u.inv_mul

/-- Pointwise characterization of units in $A_{\mathbb{R}}(\mathbb{D})$. -/
theorem isUnit_realDiskAlgebra_iff_forall_ne_zero (f : RealDiskAlgebra) :
    IsUnit f ↔ ∀ z : closedBall (0 : ℂ) 1, f.val.val z ≠ 0 := by
  rw [isUnit_realDiskAlgebra_iff, isUnit_diskAlgebra_iff]

/-- Equivalence of invertible pairs in $A_{\mathbb{R}}(\mathbb{D})$ and $A(\mathbb{D})$ via
Schwarz symmetrization. -/
theorem isInvertiblePair_realDiskAlgebra_iff (f g : RealDiskAlgebra) :
    Ring.IsInvertiblePair f g ↔ Ring.IsInvertiblePair f.val g.val := by
  refine ⟨fun h ↦ h.map RealDiskAlgebra.val.toRingHom, fun ⟨x, y, hxy⟩ ↦ ?_⟩
  refine ⟨diskSymmetrize x, diskSymmetrize y, Subtype.ext ?_⟩
  have hrefl : f.val * diskSchwarzSymm x + g.val * diskSchwarzSymm y = 1 := by
    have h := congrArg diskSchwarzSymm hxy
    rwa [diskSchwarzSymm_add, diskSchwarzSymm_mul, diskSchwarzSymm_mul, diskSchwarzSymm_one,
      f.property, g.property] at h
  change f.val * ((2⁻¹ : ℝ) • (x + diskSchwarzSymm x)) +
      g.val * ((2⁻¹ : ℝ) • (y + diskSchwarzSymm y)) = 1
  rw [mul_smul_comm, mul_smul_comm, ← smul_add, mul_add, mul_add,
    show f.val * x + f.val * diskSchwarzSymm x + (g.val * y + g.val * diskSchwarzSymm y) =
      (f.val * x + g.val * y) + (f.val * diskSchwarzSymm x + g.val * diskSchwarzSymm y) by ring,
    hxy, hrefl, ← two_smul ℝ (1 : DiskAlgebra), smul_smul]; norm_num

/-- Pointwise common-zero characterization of invertible pairs in $A_{\mathbb{R}}(\mathbb{D})$. -/
theorem isInvertiblePair_realDiskAlgebra_iff_forall_ne_zero (f g : RealDiskAlgebra) :
    Ring.IsInvertiblePair f g ↔ ∀ z : closedBall (0 : ℂ) 1, f.val.val z ≠ 0 ∨ g.val.val z ≠ 0 := by
  rw [isInvertiblePair_realDiskAlgebra_iff, isInvertiblePair_diskAlgebra_iff]

/-- Pointwise common-zero characterization of invertible triples in
$A_{\mathbb{R}}(\mathbb{D})$. -/
theorem isInvertibleTriple_realDiskAlgebra_iff (f g h : RealDiskAlgebra) :
    Ring.IsInvertibleTriple f g h ↔
      ∀ z : closedBall (0 : ℂ) 1, f.val.val z ≠ 0 ∨ g.val.val z ≠ 0 ∨ h.val.val z ≠ 0 := by
  refine ⟨fun htr ↦ isInvertibleTriple_diskAlgebra_iff.mp
    (htr.map RealDiskAlgebra.val.toRingHom), fun hne ↦ ?_⟩
  obtain ⟨x, y, w, hxyw⟩ := isInvertibleTriple_diskAlgebra_iff.mpr hne
  refine ⟨diskSymmetrize x, diskSymmetrize y, diskSymmetrize w, Subtype.ext ?_⟩
  have hrefl : diskSchwarzSymm x * f.val + diskSchwarzSymm y * g.val +
      diskSchwarzSymm w * h.val = 1 := by
    have hs := congrArg diskSchwarzSymm hxyw
    rwa [diskSchwarzSymm_add, diskSchwarzSymm_add, diskSchwarzSymm_mul, diskSchwarzSymm_mul,
      diskSchwarzSymm_mul, diskSchwarzSymm_one, f.property, g.property, h.property] at hs
  change (2⁻¹ : ℝ) • (x + diskSchwarzSymm x) * f.val + (2⁻¹ : ℝ) • (y + diskSchwarzSymm y) * g.val +
      (2⁻¹ : ℝ) • (w + diskSchwarzSymm w) * h.val = 1
  rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← smul_add, ← smul_add, add_mul, add_mul,
    add_mul, show x * f.val + diskSchwarzSymm x * f.val + (y * g.val + diskSchwarzSymm y * g.val) +
      (w * h.val + diskSchwarzSymm w * h.val) = (x * f.val + y * g.val + w * h.val) +
      (diskSchwarzSymm x * f.val + diskSchwarzSymm y * g.val + diskSchwarzSymm w * h.val) by ring,
    hxyw, hrefl, ← two_smul ℝ (1 : DiskAlgebra), smul_smul]; norm_num

/-- The Bass stable rank of $A_{\mathbb{R}}(\mathbb{D})$ is strictly greater than $1$, witnessed by
the irreducible invertible pair $(z, 1 - z^2)$. -/
theorem not_hasBassStableRankOne_realDiskAlgebra :
    ¬ Ring.HasBassStableRankOne RealDiskAlgebra := by
  intro hbsr
  obtain ⟨h, hu⟩ := hbsr realDiskCoord (1 - realDiskCoord ^ 2) ⟨realDiskCoord, 1, by ring⟩
  let u : RealDiskAlgebra := realDiskCoord + h * (1 - realDiskCoord ^ 2)
  have hu_ne := (isUnit_realDiskAlgebra_iff_forall_ne_zero u).mp hu
  let φ : ℝ → ℝ := fun x ↦ (diskZeroExtend u.val.val (x : ℂ)).re
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((continuousOn_diskZeroExtend u.val.val).comp Complex.continuous_ofReal.continuousOn
        fun _ hx ↦ ofReal_mem_closedBall_of_mem_Icc hx)
  have hφ_neg1 : φ (-1) = -1 := by
    dsimp only [φ]
    rw [diskZeroExtend_of_mem _ (ofReal_mem_closedBall_of_mem_Icc (by norm_num))]
    have hv : u.val.val ⟨((-1 : ℝ) : ℂ), ofReal_mem_closedBall_of_mem_Icc (by norm_num)⟩ = -1 := by
      simp [u]
    rw [hv]; norm_num
  have hφ_pos1 : φ 1 = 1 := by
    dsimp only [φ]
    rw [diskZeroExtend_of_mem _ (ofReal_mem_closedBall_of_mem_Icc (by norm_num))]
    have hv : u.val.val ⟨((1 : ℝ) : ℂ), ofReal_mem_closedBall_of_mem_Icc (by norm_num)⟩ = 1 := by
      simp [u]
    rw [hv]; norm_num
  obtain ⟨x, hx, hφx⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hφ_cont
    (show (0 : ℝ) ∈ Icc (φ (-1)) (φ 1) by rw [hφ_neg1, hφ_pos1]; norm_num)
  have him : (u.val.val ⟨(x : ℂ), ofReal_mem_closedBall_of_mem_Icc hx⟩).im = 0 :=
    isDiskSchwarzSymmetric_iff_forall_Icc_im_eq_zero.mp u.property x hx
  have hre : (u.val.val ⟨(x : ℂ), ofReal_mem_closedBall_of_mem_Icc hx⟩).re = 0 := by
    simpa only [φ, diskZeroExtend_of_mem _ (ofReal_mem_closedBall_of_mem_Icc hx)] using hφx
  exact hu_ne ⟨(x : ℂ), ofReal_mem_closedBall_of_mem_Icc hx⟩ (Complex.ext hre him)

/-- The topological stable rank of $A_{\mathbb{R}}(\mathbb{D})$ is strictly greater than $1$. -/
theorem not_hasTopStableRankOne_realDiskAlgebra :
    ¬ Ring.HasTopStableRankOne RealDiskAlgebra :=
  fun htsr ↦ not_hasBassStableRankOne_realDiskAlgebra htsr.hasBassStableRankOne

end InvertibilityAndStableRankLowerBounds

section RealFactorsAndRieszApproximation

private lemma continuous_algebraMap_realDiskAlgebra :
    Continuous (algebraMap ℝ RealDiskAlgebra) := by
  have h : (algebraMap ℝ RealDiskAlgebra : ℝ → RealDiskAlgebra) =
      fun r ↦ r • (1 : RealDiskAlgebra) :=
    funext fun r ↦ Algebra.algebraMap_eq_smul_one r
  rw [h]; exact continuous_id.smul continuous_const

/-- Real linear factor $z \mapsto z - r$ in $A_{\mathbb{R}}(\mathbb{D})$ for $r \in \mathbb{R}$. -/
noncomputable def realLinFactor (r : ℝ) : RealDiskAlgebra :=
  realDiskCoord - algebraMap ℝ RealDiskAlgebra r

/-- Explicit formula for `Complex.realLinFactor`. -/
lemma realLinFactor_def (r : ℝ) :
    realLinFactor r = realDiskCoord - algebraMap ℝ RealDiskAlgebra r := rfl

@[simp, grind =]
lemma coe_realLinFactor_apply (r : ℝ) (z : closedBall (0 : ℂ) 1) :
    (realLinFactor r).val.val z = z.val - (r : ℂ) := by
  simp [realLinFactor_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul]

/-- The map $r \mapsto (z - r)$ from $\mathbb{R}$ to $A_{\mathbb{R}}(\mathbb{D})$ is continuous. -/
theorem continuous_realLinFactor : Continuous realLinFactor :=
  continuous_const.sub continuous_algebraMap_realDiskAlgebra

/-- Real quadratic factor $z \mapsto (z - a)(z - \bar{a}) = z^2 - 2(\mathrm{Re}\,a)\,z + \|a\|^2$
in $A_{\mathbb{R}}(\mathbb{D})$ for $a \in \mathbb{C}$. -/
noncomputable def realQuadFactor (a : ℂ) : RealDiskAlgebra :=
  realDiskCoord ^ 2 - algebraMap ℝ RealDiskAlgebra (2 * a.re) * realDiskCoord +
    algebraMap ℝ RealDiskAlgebra (‖a‖ ^ 2)

/-- Explicit formula for `Complex.realQuadFactor`. -/
lemma realQuadFactor_def (a : ℂ) :
    realQuadFactor a =
      realDiskCoord ^ 2 - algebraMap ℝ RealDiskAlgebra (2 * a.re) * realDiskCoord +
        algebraMap ℝ RealDiskAlgebra (‖a‖ ^ 2) := rfl

@[simp, grind =]
lemma coe_realQuadFactor_apply (a : ℂ) (z : closedBall (0 : ℂ) 1) :
    (realQuadFactor a).val.val z = (z.val - a) * (z.val - conj a) := by
  have hval : (realQuadFactor a).val.val z =
      z.val ^ 2 - ((2 * a.re : ℝ) : ℂ) * z.val + ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    simp [realQuadFactor_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
  rw [hval]
  have hsum : a + conj a = ((2 * a.re : ℝ) : ℂ) := by rw [Complex.add_conj]
  have hprod : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc z.val ^ 2 - ((2 * a.re : ℝ) : ℂ) * z.val + ((‖a‖ ^ 2 : ℝ) : ℂ)
      = z.val ^ 2 - (a + conj a) * z.val + a * conj a := by rw [hsum, hprod]
    _ = (z.val - a) * (z.val - conj a) := by ring

/-- At a real parameter $x \in \mathbb{R}$, `Complex.realQuadFactor (x : ℂ)` equals
$(z - x)^2$. -/
theorem realQuadFactor_ofReal (x : ℝ) :
    realQuadFactor (x : ℂ) = realLinFactor x ^ 2 := by
  apply Subtype.ext; apply Subtype.ext; ext z
  change (realQuadFactor (x : ℂ)).val.val z = ((realLinFactor x).val.val z) ^ 2
  rw [coe_realQuadFactor_apply, coe_realLinFactor_apply, Complex.conj_ofReal, sq]

/-- The map $a \mapsto (z - a)(z - \bar{a})$ from $\mathbb{C}$ to $A_{\mathbb{R}}(\mathbb{D})$
is continuous. -/
theorem continuous_realQuadFactor : Continuous realQuadFactor :=
  (continuous_const.sub
    ((continuous_algebraMap_realDiskAlgebra.comp (continuous_const.mul Complex.continuous_re)).mul
      continuous_const)).add
    (continuous_algebraMap_realDiskAlgebra.comp (continuous_norm.pow 2))

/-- At any $x \in [-1, 1]$ with $\mathrm{Im}\,a \ne 0$ or $\mathrm{Re}\,a \ne x$, the real
quadratic factor $(x - a)(x - \bar{a}) = (x - \mathrm{Re}\,a)^2 + (\mathrm{Im}\,a)^2$ is strictly
positive. -/
theorem realQuadFactor_pos_on_Icc (a : ℂ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hne : a.im ≠ 0 ∨ a.re ≠ x) :
    0 < ((realQuadFactor a).val.val ⟨(x : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact hx⟩).re := by
  rw [coe_realQuadFactor_apply]
  have hre : (((x : ℂ) - a) * ((x : ℂ) - conj a)).re = (x - a.re) ^ 2 + a.im ^ 2 := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  rcases hne with him | hre'
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero him)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hre'.symm)) (sq_nonneg _)

/-- If $(F, g)$ is an invertible pair in $A_{\mathbb{R}}(\mathbb{D})$ and $F$ has no zeros in the
open unit disc $B(0, 1)$, then $(F, g)$ is reducible in $A_{\mathbb{R}}(\mathbb{D})$. -/
theorem isReduciblePair_realDiskAlgebra_of_forall_ball_ne_zero {F g : RealDiskAlgebra}
    (hinv : Ring.IsInvertiblePair F g)
    (hne : ∀ z : ball (0 : ℂ) 1, F.val.val ⟨z.val, ball_subset_closedBall z.property⟩ ≠ 0) :
    Ring.IsReduciblePair F g := by
  refine Ring.isReduciblePair_of_mem_closure_isUnit hinv ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htend := Metric.tendsto_nhds.mp (tendsto_realDiskDilate F) ε hε
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r, hr, hr_dist⟩ := (hIoo.and htend).exists
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  simp only [hr_ico, ↓reduceDIte] at hr_dist
  refine ⟨realDiskDilate r hr_ico F, ?_, by rwa [dist_comm]⟩
  rw [Set.mem_ofPred_eq, isUnit_realDiskAlgebra_iff_forall_ne_zero]
  intro z; rw [coe_realDiskDilate_apply]
  exact hne ⟨(r : ℂ) * z.val, ofReal_mul_mem_ball_of_mem_Ico hr_ico z.property⟩

private lemma exists_unit_mul_realLinFactor_eq_normalizedBlaschkeFactor {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∃ u : RealDiskAlgebraˣ, ∀ z : closedBall (0 : ℂ) 1,
      ((u : RealDiskAlgebra) * realLinFactor x).val.val z =
          normalizedBlaschkeFactor (x : ℂ) z.val := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨1, fun z ↦ by simp [normalizedBlaschkeFactor_zero]⟩
  · let c : ℝ := -x / |x|
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) (abs_ne_zero.mpr hx0)
    let den : RealDiskAlgebra :=
      algebraMap ℝ RealDiskAlgebra c * (1 - algebraMap ℝ RealDiskAlgebra x * realDiskCoord)
    obtain ⟨d, hd⟩ : IsUnit den := by
      rw [isUnit_realDiskAlgebra_iff_forall_ne_zero]
      intro z
      have hd : den.val.val z = (c : ℂ) * (1 - (x : ℂ) * z.val) := by
        simp [den, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
      rw [hd]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne) fun h0 ↦ ?_
      have hn : (1 : ℝ) = |x| * ‖z.val‖ := by
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          congrArg norm (sub_eq_zero.mp h0)
      nlinarith [abs_lt.mpr hx, mem_closedBall_zero_iff.mp z.property, abs_nonneg x, norm_nonneg
          z.val]
    refine ⟨d⁻¹, fun z ↦ ?_⟩
    have hd_val : (d : RealDiskAlgebra).val.val z = (c : ℂ) * (1 - (x : ℂ) * z.val) := by
      rw [hd]; simp [den, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    have hd_ne : (d : RealDiskAlgebra).val.val z ≠ 0 :=
      (isUnit_realDiskAlgebra_iff_forall_ne_zero _).mp d.isUnit z
    have hinv_mul : ((d⁻¹ : RealDiskAlgebraˣ) : RealDiskAlgebra).val.val z *
        (d : RealDiskAlgebra).val.val z = 1 :=
      congrArg (fun g : RealDiskAlgebra ↦ g.val.val z) d.inv_mul
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    have h1x : 1 - (x : ℂ) * z.val ≠ 0 := by rw [hd_val] at hd_ne; exact right_ne_zero_of_mul hd_ne
    have hmul_eq : (d : RealDiskAlgebra).val.val z * normalizedBlaschkeFactor (x : ℂ) z.val =
        (realLinFactor x).val.val z := by
      rw [hd_val, normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx_c,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, coe_realLinFactor_apply]
      have habs_ne : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx0)
      have hc_eq : (c : ℂ) = -(x : ℂ) / ((|x| : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
      rw [hc_eq]
      have hsq : (x : ℂ) ^ 2 = ((|x| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs x).symm
      field_simp [habs_ne, h1x]
      linear_combination (z.val - (x : ℂ)) * hsq
    change ((d⁻¹ : RealDiskAlgebraˣ) : RealDiskAlgebra).val.val z * (realLinFactor x).val.val z = _
    rw [← hmul_eq, ← mul_assoc, hinv_mul, one_mul]

private lemma exists_unit_mul_realQuadFactor_eq_normalizedBlaschkePair {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    ∃ u : RealDiskAlgebraˣ, ∀ z : closedBall (0 : ℂ) 1,
      ((u : RealDiskAlgebra) * realQuadFactor a).val.val z =
        normalizedBlaschkeFactor a z.val * normalizedBlaschkeFactor (conj a) z.val := by
  let den : RealDiskAlgebra :=
    1 - algebraMap ℝ RealDiskAlgebra (2 * a.re) * realDiskCoord +
      algebraMap ℝ RealDiskAlgebra (‖a‖ ^ 2) * realDiskCoord ^ 2
  have hden_val : ∀ z : closedBall (0 : ℂ) 1,
      den.val.val z = (1 - conj a * z.val) * (1 - a * z.val) := fun z ↦ by
    have hval : den.val.val z =
        1 - ((2 * a.re : ℝ) : ℂ) * z.val + ((‖a‖ ^ 2 : ℝ) : ℂ) * z.val ^ 2 := by
      simp [den, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    rw [hval]
    have hsum : a + conj a = ((2 * a.re : ℝ) : ℂ) := by rw [Complex.add_conj]
    have hprod : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (1 : ℂ) - ((2 * a.re : ℝ) : ℂ) * z.val + ((‖a‖ ^ 2 : ℝ) : ℂ) * z.val ^ 2
        = 1 - (a + conj a) * z.val + a * conj a * z.val ^ 2 := by rw [hsum, hprod]
      _ = (1 - conj a * z.val) * (1 - a * z.val) := by ring
  obtain ⟨d, hd⟩ : IsUnit den := by
    rw [isUnit_realDiskAlgebra_iff_forall_ne_zero]
    intro z; rw [hden_val z]
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hca1 : ‖conj a‖ < 1 := by rwa [norm_conj]
    have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have h2 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 hca1
    rw [conj_conj] at h2
    exact mul_ne_zero
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 ha1) h2
  refine ⟨d⁻¹, fun z ↦ ?_⟩
  have hca0 : conj a ≠ 0 := star_ne_zero.mpr ha0
  have hd_val : (d : RealDiskAlgebra).val.val z = (1 - conj a * z.val) * (1 - a * z.val) :=
    hd ▸ hden_val z
  have hd_ne : (d : RealDiskAlgebra).val.val z ≠ 0 :=
    (isUnit_realDiskAlgebra_iff_forall_ne_zero _).mp d.isUnit z
  have h1_ne : 1 - conj a * z.val ≠ 0 := left_ne_zero_of_mul (hd_val ▸ hd_ne)
  have h2_ne : 1 - a * z.val ≠ 0 := right_ne_zero_of_mul (hd_val ▸ hd_ne)
  have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
  have hinv_mul : ((d⁻¹ : RealDiskAlgebraˣ) : RealDiskAlgebra).val.val z *
      (d : RealDiskAlgebra).val.val z = 1 :=
          congrArg (fun g : RealDiskAlgebra ↦ g.val.val z) d.inv_mul
  have hmul_eq : (d : RealDiskAlgebra).val.val z *
      (normalizedBlaschkeFactor a z.val * normalizedBlaschkeFactor (conj a) z.val) =
      (realQuadFactor a).val.val z := by
    rw [hd_val, normalizedBlaschkeFactor_def, normalizedBlaschkeFactor_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha0, ite_eq_right_iff.mpr fun h ↦ absurd h hca0,
      norm_conj, conj_conj, coe_realQuadFactor_apply]
    have hphase : (conj a / (‖a‖ : ℂ)) * (a / (‖a‖ : ℂ)) = 1 := by
      rw [div_mul_div_comm, ← sq, Complex.conj_mul', div_self (pow_ne_zero 2 hnorm_ne)]
    calc (1 - conj a * z.val) * (1 - a * z.val) *
          (conj a / ↑‖a‖ * ((a - z.val) / (1 - conj a * z.val)) *
            (a / ↑‖a‖ * ((conj a - z.val) / (1 - a * z.val))))
        = (conj a / ↑‖a‖ * (a / ↑‖a‖)) *
          ((1 - conj a * z.val) * ((a - z.val) / (1 - conj a * z.val))) *
          ((1 - a * z.val) * ((conj a - z.val) / (1 - a * z.val))) := by ring
      _ = 1 * (a - z.val) * (conj a - z.val) := by
          rw [hphase, mul_div_cancel₀ _ h1_ne, mul_div_cancel₀ _ h2_ne]
      _ = (z.val - a) * (z.val - conj a) := by ring
  change ((d⁻¹ : RealDiskAlgebraˣ) : RealDiskAlgebra).val.val z * (realQuadFactor a).val.val z = _
  rw [← hmul_eq, ← mul_assoc, hinv_mul, one_mul]

private lemma analyticOrderAt_conj_eq {f : RealDiskAlgebra} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (diskZeroExtend f.val.val) (conj w) =
        analyticOrderAt (diskZeroExtend f.val.val) w := by
  have hsym : ∀ ζ ∈ ball (0 : ℂ) 1,
      diskZeroExtend f.val.val ζ = conj (diskZeroExtend f.val.val (conj ζ)) := fun ζ hζ ↦ by
    have hζc := ball_subset_closedBall hζ
    have h := congrArg (fun g : DiskAlgebra ↦ g.val ⟨ζ, hζc⟩) f.property
    rw [coe_diskSchwarzSymm_apply] at h
    rw [diskZeroExtend_of_mem _ hζc, diskZeroExtend_of_mem _ (conj_mem_closedBall_zero_one hζc)]
    exact h.symm
  have hf_an := DifferentiableOn.analyticOnNhd f.val.property isOpen_ball
  have hle : ∀ u ∈ ball (0 : ℂ) 1,
      analyticOrderAt (diskZeroExtend f.val.val) u ≤
        analyticOrderAt (diskZeroExtend f.val.val) (conj u) := fun u hu ↦ by
    have hcu : conj u ∈ ball (0 : ℂ) 1 := conj_mem_ball_zero_one hu
    by_cases htop : analyticOrderAt (diskZeroExtend f.val.val) (conj u) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨q, hq_an, hq_ne, hq_ev⟩ := (hf_an (conj u) hcu).analyticOrderAt_eq_natCast.mp hn.symm
      let q' : ℂ → ℂ := conj ∘ q ∘ conj
      have hU_open : IsOpen (ball (0 : ℂ) 1 ∩ conj ⁻¹' {ζ | AnalyticAt ℂ q ζ}) :=
        isOpen_ball.inter ((isOpen_analyticAt ℂ q).preimage Complex.continuous_conj)
      have hq'_diff : DifferentiableOn ℂ q' (ball (0 : ℂ) 1 ∩ conj ⁻¹' {ζ | AnalyticAt ℂ q ζ}) :=
        fun ζ ⟨_, hζ⟩ ↦
          (differentiableAt_conj_conj_iff.mpr hζ.differentiableAt).differentiableWithinAt
      have hq'_an : AnalyticAt ℂ q' u := hq'_diff.analyticOnNhd hU_open u ⟨hu, hq_an⟩
      have hq'_ev : ∀ᶠ ζ in 𝓝 u, diskZeroExtend f.val.val ζ = (ζ - u) ^ n • q' ζ := by
        filter_upwards [isOpen_ball.mem_nhds hu,
          Complex.continuous_conj.continuousAt.tendsto.eventually hq_ev] with ζ hζ h2
        rw [hsym ζ hζ, h2, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj,
          conj_conj]; rfl
      rw [(hf_an u hu).analyticOrderAt_eq_natCast.mpr
        ⟨q', hq'_an, by simp [q', hq_ne], hq'_ev⟩, hn]
  exact le_antisymm (by simpa using hle (conj w) (conj_mem_ball_zero_one hw)) (hle w hw)

private lemma analyticOrderAt_eq_fiber_card {ι : Type} {f : RealDiskAlgebra}
    {u : Circle} {z : ι → ℂ} (hz : IsBlaschkeSeq z) {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hfg : diskAlgebraToHInfty f.val = blaschkeSeqHInfty u hz * g)
    (hg_ne : ∀ w : ball (0 : ℂ) 1, g.val w ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (S : Finset ι) (hS : ∀ k : ι, k ∈ S ↔ z k = w) :
    analyticOrderAt (diskZeroExtend f.val.val) w = (S.card : ℕ∞) := by
  have hfac_loc : ∃ h₀ : ℂ → ℂ, AnalyticAt ℂ h₀ w ∧ h₀ w ≠ 0 ∧
      ∀ᶠ ζ in 𝓝 w, normalizedBlaschkeFactor w ζ = (ζ - w) * h₀ ζ := by
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
        Eventually.of_forall fun ζ ↦ by simp [normalizedBlaschkeFactor_zero]⟩
    · refine ⟨fun ζ ↦ -(conj w / (‖w‖ : ℂ)) / (1 - conj w * ζ),
        analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hw),
        div_ne_zero (neg_ne_zero.mpr (div_ne_zero (star_ne_zero.mpr hw0)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))))
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hw),
        Eventually.of_forall fun ζ ↦ by
          rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]; ring⟩
  obtain ⟨h₀, hh₀_an, hh₀_ne, hh₀_ev⟩ := hfac_loc
  let R : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd u hz (S : Set ι)ᶜ * g
  have hR_ne : bcfZeroExtend R.val w ≠ 0 := by
    rw [bcfZeroExtend_of_mem R.val hw]
    refine mul_ne_zero (fun h0 ↦ ?_) (hg_ne ⟨w, hw⟩)
    rcases (coe_blaschkeSeqHInfty_eq_zero_iff u (hz.subtype _) ⟨w, hw⟩).mp h0 with ⟨k, hk⟩
    exact k.property ((hS k.val).mpr hk.symm)
  refine ((DifferentiableOn.analyticOnNhd f.val.property isOpen_ball) w
      hw).analyticOrderAt_eq_natCast.mpr
    ⟨fun ζ ↦ h₀ ζ ^ S.card * bcfZeroExtend R.val ζ,
      (hh₀_an.pow S.card).mul ((DifferentiableOn.analyticOnNhd R.property isOpen_ball) w hw),
      mul_ne_zero (pow_ne_zero S.card hh₀_ne) hR_ne, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hw, hh₀_ev] with ζ hζ hfac
  have hcomp := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨ζ, hζ⟩)
    (blaschkeSubProd_compl 1 hz (S : Set ι))
  change (blaschkeSeqHInfty 1 hz).val ⟨ζ, hζ⟩ =
    (blaschkeSubProd 1 hz (S : Set ι)).val ⟨ζ, hζ⟩ *
      (blaschkeSubProd 1 hz ((S : Set ι)ᶜ)).val ⟨ζ, hζ⟩ at hcomp
  have hBs : (blaschkeSubProd 1 hz (S : Set ι)).val ⟨ζ, hζ⟩ =
      ∏ k ∈ S, normalizedBlaschkeFactor (z k) ζ := by
    simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
      Circle.coe_one, one_mul, tprod_fintype]
    exact Finset.prod_coe_sort S (fun k ↦ normalizedBlaschkeFactor (z k) ζ)
  have hB_split : (blaschkeSeqHInfty u hz).val ⟨ζ, hζ⟩ =
      (∏ k ∈ S, normalizedBlaschkeFactor (z k) ζ) *
        (blaschkeSubProd u hz (S : Set ι)ᶜ).val ⟨ζ, hζ⟩ := by
    simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, blaschkeSubProd_def,
      Circle.coe_one, one_mul] at hcomp ⊢
    rw [← hBs, blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
      Circle.coe_one, one_mul, hcomp]; ring
  have hf_val : diskZeroExtend f.val.val ζ =
      (blaschkeSeqHInfty u hz).val ⟨ζ, hζ⟩ * g.val ⟨ζ, hζ⟩ := by
    have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨ζ, hζ⟩) hfg
    rw [coe_diskAlgebraToHInfty_apply] at h1
    rw [diskZeroExtend_of_mem f.val.val (ball_subset_closedBall hζ)]
    exact h1
  have hprod_S : ∏ k ∈ S, normalizedBlaschkeFactor (z k) ζ = (ζ - w) ^ S.card * h₀ ζ ^ S.card := by
    calc ∏ k ∈ S, normalizedBlaschkeFactor (z k) ζ
        = ∏ _k ∈ S, normalizedBlaschkeFactor w ζ :=
          Finset.prod_congr rfl fun k hk ↦ by rw [(hS k).mp hk]
      _ = ((ζ - w) * h₀ ζ) ^ S.card := by rw [Finset.prod_const, hfac]
      _ = (ζ - w) ^ S.card * h₀ ζ ^ S.card := mul_pow _ _ _
  have hR_val : bcfZeroExtend R.val ζ =
      (blaschkeSubProd u hz (S : Set ι)ᶜ).val ⟨ζ, hζ⟩ * g.val ⟨ζ, hζ⟩ := by
    rw [bcfZeroExtend_of_mem R.val hζ]; rfl
  rw [hf_val, hB_split, hprod_S, hR_val, smul_eq_mul]; ring

private lemma exists_symm_blaschke_finset_factor {ι : Type} {f : RealDiskAlgebra}
    {u₀ : Circle} {z : ι → ℂ} (hz : IsBlaschkeSeq z) {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hfg : diskAlgebraToHInfty f.val = blaschkeSeqHInfty u₀ hz * g)
    (hg_ne : ∀ w : ball (0 : ℂ) 1, g.val w ≠ 0) {ρ : ℝ} (hρ : ρ < 1)
    (s : Finset ι) (hs_mem : ∀ k : ι, k ∈ s ↔ ‖z k‖ ≤ ρ) :
    ∃ (r_n : Finset ℝ) (a_n : Finset ℂ) (u_n : RealDiskAlgebraˣ),
      (∀ x ∈ r_n, ∃ hx : x ∈ Ioo (-1 : ℝ) 1,
        f.val.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ = 0) ∧
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) → |x| ≤ ρ →
        f.val.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ = 0 → x ∈ r_n) ∧
      (∀ w ∈ a_n, ∃ hw : w ∈ ball (0 : ℂ) 1, 0 < w.im ∧
        f.val.val ⟨w, ball_subset_closedBall hw⟩ = 0) ∧
      (∀ ζ : closedBall (0 : ℂ) 1,
        ((u_n : RealDiskAlgebra) *
          (∏ x ∈ r_n, realLinFactor x ^ (analyticOrderAt (diskZeroExtend f.val.val)
              (x : ℂ)).toNat) *
          (∏ w ∈ a_n, realQuadFactor w ^ (analyticOrderAt
              (diskZeroExtend f.val.val) w).toNat)).val.val ζ =
          ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val) := by
  classical
  let ord : ℂ → ℕ := fun w ↦ (analyticOrderAt (diskZeroExtend f.val.val) w).toNat
  have hfiber : ∀ w : ℂ, ‖w‖ ≤ ρ → (s.filter (fun k ↦ z k = w)).card = ord w := fun w hw ↦ by
    have hS : ∀ k : ι, k ∈ s.filter (fun k ↦ z k = w) ↔ z k = w := fun k ↦ by
      simp only [Finset.mem_filter, hs_mem]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩
    have hord := analyticOrderAt_eq_fiber_card hz hfg hg_ne
      (mem_ball_zero_iff.mpr (hw.trans_lt hρ)) _ hS
    simp [ord, hord]
  let W : Finset ℂ := s.image z
  let W_re := W.filter (fun w ↦ w.im = 0)
  let W_up := W.filter (fun w ↦ 0 < w.im)
  let W_lo := W.filter (fun w ↦ w.im < 0)
  let r_n : Finset ℝ := W_re.image Complex.re
  have hW_mem : ∀ w ∈ W, ‖w‖ ≤ ρ ∧
      ∃ hw : w ∈ ball (0 : ℂ) 1, f.val.val ⟨w, ball_subset_closedBall hw⟩ = 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    refine ⟨(hs_mem k).mp hk, hz.1 k, ?_⟩
    have h1 := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨z k, hz.1 k⟩) hfg
    rw [coe_diskAlgebraToHInfty_apply] at h1
    change f.val.val ⟨z k, _⟩ =
        (blaschkeSeqHInfty u₀ hz).val ⟨z k, hz.1 k⟩ * g.val ⟨z k, hz.1 k⟩ at h1
    rw [(coe_blaschkeSeqHInfty_eq_zero_iff u₀ hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩, zero_mul] at h1
    exact h1
  have hW_conj : ∀ w ∈ W, conj w ∈ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    have hpos : 0 < ord (conj (z k)) := by
      dsimp only [ord]; rw [analyticOrderAt_conj_eq (hz.1 k)]
      change 0 < ord (z k); rw [← hfiber (z k) ((hs_mem k).mp hk)]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    rw [← hfiber (conj (z k)) (by simpa [norm_conj] using (hs_mem k).mp hk)] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  have hr_spec : ∀ x ∈ r_n, ∃ hx : x ∈ Ioo (-1 : ℝ) 1,
      f.val.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwW, hwim⟩
    have hx_ioo : w.re ∈ Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo, ← abs_lt]
      exact (Complex.abs_re_le_norm w).trans_lt ((hW_mem w hwW).1.trans_lt hρ)
    refine ⟨hx_ioo, ?_⟩
    obtain ⟨_, hfz⟩ := (hW_mem w hwW).2
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl hwim.symm
    convert hfz
  choose u_re hu_re using fun x hx ↦
    exists_unit_mul_realLinFactor_eq_normalizedBlaschkeFactor (hr_spec x hx).1
  have ha_spec : ∀ w ∈ W_up, ∃ hw : w ∈ ball (0 : ℂ) 1, 0 < w.im ∧
      f.val.val ⟨w, ball_subset_closedBall hw⟩ = 0 := fun w hw ↦
    let ⟨hwW, hwim⟩ := Finset.mem_filter.mp hw
    let ⟨hwb, hfz⟩ := (hW_mem w hwW).2
    ⟨hwb, hwim, hfz⟩
  choose u_up hu_up using fun w hw ↦
    exists_unit_mul_realQuadFactor_eq_normalizedBlaschkePair (ha_spec w hw).1
      (fun h0 ↦ by have := (ha_spec w hw).2.1; rw [h0, Complex.zero_im] at this; linarith)
  let u_n : RealDiskAlgebraˣ :=
    (∏ x ∈ r_n.attach, u_re x.val x.property ^ ord (x.val : ℂ)) *
      (∏ w ∈ W_up.attach, u_up w.val w.property ^ ord w.val)
  refine ⟨r_n, W_up, u_n, hr_spec, ?_, ha_spec, ?_⟩
  · intro x hx hxr hfx
    have hxb := ofReal_mem_ball_of_mem_Ioo hx
    have h1 := congrArg (fun q : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ q.val ⟨(x : ℂ), hxb⟩) hfg
    rw [coe_diskAlgebraToHInfty_apply, hfx] at h1
    change (0 : ℂ) = (blaschkeSeqHInfty u₀ hz).val ⟨(x : ℂ), hxb⟩ * g.val ⟨(x : ℂ), hxb⟩ at h1
    have hB0 : (blaschkeSeqHInfty u₀ hz).val ⟨(x : ℂ), hxb⟩ = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_right (hg_ne ⟨(x : ℂ), hxb⟩)
    obtain ⟨k, hk⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff u₀ hz ⟨(x : ℂ), hxb⟩).mp hB0
    have hks : k ∈ s := (hs_mem k).mpr
      (by rw [← hk, Complex.norm_real, Real.norm_eq_abs]; exact hxr)
    exact Finset.mem_image.mpr ⟨(x : ℂ), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, hks, hk.symm⟩, Complex.ofReal_im x⟩, Complex.ofReal_re x⟩
  · intro ζ
    let ev : RealDiskAlgebra →+* ℂ :=
      (WeakDual.CharacterSpace.toAlgHom (diskAlgebraEvalCharacter ζ)).toRingHom.comp
        RealDiskAlgebra.val.toRingHom
    have hev : ∀ q : RealDiskAlgebra, ev q = q.val.val ζ := fun _ ↦ rfl
    change ev ((u_n : RealDiskAlgebra) *
      (∏ x ∈ r_n, realLinFactor x ^ ord (x : ℂ)) * (∏ w ∈ W_up, realQuadFactor w ^ ord w)) = _
    have hu_coe : (u_n : RealDiskAlgebra) =
        (∏ x ∈ r_n.attach, (u_re x.val x.property : RealDiskAlgebra) ^ ord (x.val : ℂ)) *
          (∏ w ∈ W_up.attach, (u_up w.val w.property : RealDiskAlgebra) ^ ord w.val) := by
      change (Units.coeHom RealDiskAlgebra) u_n = _
      dsimp only [u_n]
      rw [map_mul, map_prod, map_prod]
      simp only [Units.coeHom_apply, Units.val_pow_eq_pow_val]
    have hre_prod : ev ((∏ x ∈ r_n.attach, (u_re x.val x.property : RealDiskAlgebra) ^ ord
        (x.val : ℂ)) *
        ∏ x ∈ r_n, realLinFactor x ^ ord (x : ℂ)) =
        ∏ w ∈ W_re, normalizedBlaschkeFactor w ζ.val ^ ord w := by
      have h1 : (∏ x ∈ r_n.attach, (u_re x.val x.property : RealDiskAlgebra) ^ ord (x.val : ℂ)) *
          ∏ x ∈ r_n, realLinFactor x ^ ord (x : ℂ) =
          ∏ x ∈ r_n.attach,
            ((u_re x.val x.property : RealDiskAlgebra) * realLinFactor x.val) ^ ord
                (x.val : ℂ) := by
        conv_lhs => rw [← Finset.prod_attach r_n (fun x ↦ realLinFactor x ^ ord (x : ℂ))]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
      rw [h1, map_prod]
      have h2 : ∏ x ∈ r_n.attach,
          ev (((u_re x.val x.property : RealDiskAlgebra) * realLinFactor x.val) ^ ord (x.val : ℂ)) =
          ∏ x ∈ r_n, normalizedBlaschkeFactor (x : ℂ) ζ.val ^ ord (x : ℂ) := by
        trans ∏ x ∈ r_n.attach, normalizedBlaschkeFactor (x.val : ℂ) ζ.val ^ ord (x.val : ℂ)
        · exact Finset.prod_congr rfl fun x _ ↦ by rw [map_pow, hev, hu_re x.val x.property ζ]
        · exact Finset.prod_attach r_n
            (fun x ↦ normalizedBlaschkeFactor (x : ℂ) ζ.val ^ ord (x : ℂ))
      rw [h2, show r_n = W_re.image Complex.re from rfl, Finset.prod_image]
      · refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hre_eq : ((w.re : ℝ) : ℂ) = w :=
          Complex.ext rfl (by simp [(Finset.mem_filter.mp hw).2])
        rw [hre_eq]
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_coe, W_re, Finset.mem_filter] at hw₁ hw₂
        exact Complex.ext heq (hw₁.2.trans hw₂.2.symm)
    have hup_prod : ev ((∏ w ∈ W_up.attach, (u_up w.val w.property : RealDiskAlgebra) ^ ord w.val) *
        ∏ w ∈ W_up, realQuadFactor w ^ ord w) =
        ∏ w ∈ W_up, (normalizedBlaschkeFactor w ζ.val * normalizedBlaschkeFactor (conj w) ζ.val) ^
          ord w := by
      have h1 : (∏ w ∈ W_up.attach, (u_up w.val w.property : RealDiskAlgebra) ^ ord w.val) *
          ∏ w ∈ W_up, realQuadFactor w ^ ord w =
          ∏ w ∈ W_up.attach,
            ((u_up w.val w.property : RealDiskAlgebra) * realQuadFactor w.val) ^ ord w.val := by
        conv_lhs => rw [← Finset.prod_attach W_up (fun w ↦ realQuadFactor w ^ ord w)]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
      rw [h1, map_prod]
      trans ∏ w ∈ W_up.attach,
          (normalizedBlaschkeFactor w.val ζ.val * normalizedBlaschkeFactor
              (conj w.val) ζ.val) ^ ord w.val
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [map_pow, hev, hu_up w.val w.property ζ]
      · exact Finset.prod_attach W_up
          (fun w ↦ (normalizedBlaschkeFactor w ζ.val * normalizedBlaschkeFactor
              (conj w) ζ.val) ^ ord w)
    rw [show (u_n : RealDiskAlgebra) * (∏ x ∈ r_n, realLinFactor x ^ ord (x : ℂ)) *
        (∏ w ∈ W_up, realQuadFactor w ^ ord w) =
        ((∏ x ∈ r_n.attach, (u_re x.val x.property : RealDiskAlgebra) ^ ord (x.val : ℂ)) *
          ∏ x ∈ r_n, realLinFactor x ^ ord (x : ℂ)) *
        ((∏ w ∈ W_up.attach, (u_up w.val w.property : RealDiskAlgebra) ^ ord w.val) *
          ∏ w ∈ W_up, realQuadFactor w ^ ord w) by rw [hu_coe]; ring,
      map_mul, hre_prod, hup_prod]
    have hfib : ∏ k ∈ s, normalizedBlaschkeFactor (z k) ζ.val =
        ∏ w ∈ W, normalizedBlaschkeFactor w ζ.val ^ ord w := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := W)
        (fun k hk ↦ Finset.mem_image_of_mem z hk)]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hconst : ∏ k ∈ s.filter (fun k ↦ z k = w), normalizedBlaschkeFactor (z k) ζ.val =
          ∏ _k ∈ s.filter (fun k ↦ z k = w), normalizedBlaschkeFactor w ζ.val :=
        Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, Finset.prod_const, hfiber w (hW_mem w hw).1]
    rw [hfib]
    have hpart1 : W = W_re ∪ (W_up ∪ W_lo) := by
      ext w; simp only [W_re, W_up, W_lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        rcases lt_trichotomy w.im 0 with h | h | h
        · exact Or.inr (Or.inr ⟨hw, h⟩)
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr (Or.inl ⟨hw, h⟩)
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj1 : Disjoint W_re (W_up ∪ W_lo) := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      have h0 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h).2]
    have hdisj2 : Disjoint W_up W_lo := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hlo_eq : ∏ w ∈ W_lo, normalizedBlaschkeFactor w ζ.val ^ ord w =
        ∏ w ∈ W_up, normalizedBlaschkeFactor (conj w) ζ.val ^ ord w := by
      refine Finset.prod_bij (fun w _ ↦ conj w)
        (fun w hw ↦ Finset.mem_filter.mpr
          ⟨hW_conj w (Finset.mem_filter.mp hw).1,
            by rw [Complex.conj_im]; linarith [(Finset.mem_filter.mp hw).2]⟩)
        (fun _ _ _ _ h ↦ star_involutive.injective h)
        (fun w hw ↦ ⟨conj w, Finset.mem_filter.mpr
          ⟨hW_conj w (Finset.mem_filter.mp hw).1,
            by rw [Complex.conj_im]; linarith [(Finset.mem_filter.mp hw).2]⟩,
          conj_conj w⟩)
        (fun w hw ↦ by
          dsimp only [ord]
          rw [conj_conj, analyticOrderAt_conj_eq (hW_mem w (Finset.mem_filter.mp hw).1).2.1])
    rw [hpart1, Finset.prod_union hdisj1, Finset.prod_union hdisj2, hlo_eq,
      ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _

/-- **Uniform Riesz--Blaschke tail approximation in $A_{\mathbb{R}}(\mathbb{D})$**: for any
nonzero $f \in A_{\mathbb{R}}(\mathbb{D})$, any radius $R < 1$, and any $\varepsilon > 0$, there
exist a zero-free element $F \in A_{\mathbb{R}}(\mathbb{D})$ with $\|f(z)\| \le \|F(z)\|$ on
$\overline{B(0, 1)}$, finite sets $r \subset (-1, 1)$ of real zeros and
$a \subset B(0, 1) \cap \{\mathrm{Im}\,w > 0\}$ of upper-half-plane zeros (with $r$ capturing all
real zeros of $f$ in $[-R, R] \cap (-1, 1)$), a unit $u \in (A_{\mathbb{R}}(\mathbb{D}))^\times$,
and a tail factor $H \in A_{\mathbb{R}}(\mathbb{D})$ with $\|H - F\| < \varepsilon$ such that
$$f = u \cdot \left(\prod_{x \in r} (z - x)^{\mathrm{ord}_x(f)}\right) \cdot
  \left(\prod_{w \in a} \bigl((z - w)(z - \bar{w})\bigr)^{\mathrm{ord}_w(f)}\right) \cdot H.$$ -/
theorem exists_realDiskAlgebra_riesz_factorization_approx
    {f : RealDiskAlgebra} (hf : f ≠ 0) {R ε : ℝ} (hR : R < 1) (hε : 0 < ε) :
    ∃ (F : RealDiskAlgebra) (r : Finset ℝ) (a : Finset ℂ) (u : RealDiskAlgebraˣ)
      (H : RealDiskAlgebra),
      (∀ z : ball (0 : ℂ) 1, F.val.val ⟨z.val, ball_subset_closedBall z.property⟩ ≠ 0) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖f.val.val z‖ ≤ ‖F.val.val z‖) ∧
      (∀ x ∈ r, ∃ hx : x ∈ Ioo (-1 : ℝ) 1,
        f.val.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ = 0) ∧
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) → |x| ≤ R →
        f.val.val ⟨(x : ℂ), ball_subset_closedBall (ofReal_mem_ball_of_mem_Ioo hx)⟩ = 0 → x ∈ r) ∧
      (∀ w ∈ a, ∃ hw : w ∈ ball (0 : ℂ) 1, 0 < w.im ∧
        f.val.val ⟨w, ball_subset_closedBall hw⟩ = 0) ∧
      ‖H - F‖ < ε ∧
      f = (u : RealDiskAlgebra) *
        (∏ x ∈ r, realLinFactor x ^ (analyticOrderAt (diskZeroExtend f.val.val) (x : ℂ)).toNat) *
        (∏ w ∈ a, realQuadFactor w ^ (analyticOrderAt (diskZeroExtend f.val.val) w).toNat) * H := by
  have hf1 : f.val ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  obtain ⟨ι, u₀, z, hz, F_c, s, B_c, T_c, hs_mem, hF_ne, hF_norm, hB_eq, hBT_eq, hfg, hT_lim⟩ :=
    exists_diskAlgebra_blaschke_factorization hf1
  have hrad_lt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hF_H_ne : ∀ w : ball (0 : ℂ) 1, (diskAlgebraToHInfty F_c).val w ≠ 0 := fun w ↦ by
    rw [coe_diskAlgebraToHInfty_apply]; exact hF_ne w
  choose r_seq a_seq u_seq hr_seq hr_cov ha_seq hB_real_eq using fun n ↦
    exists_symm_blaschke_finset_factor hz hfg hF_H_ne (hrad_lt n) (s n) (hs_mem n)
  let B_n : ℕ → RealDiskAlgebra := fun n ↦
    (u_seq n : RealDiskAlgebra) *
      (∏ x ∈ r_seq n, realLinFactor x ^ (analyticOrderAt (diskZeroExtend f.val.val)
          (x : ℂ)).toNat) *
      (∏ w ∈ a_seq n, realQuadFactor w ^ (analyticOrderAt (diskZeroExtend f.val.val) w).toNat)
  have hB_eq_c : ∀ n, (B_n n).val = B_c n := fun n ↦ by
    apply Subtype.ext; ext ζ
    exact (hB_real_eq n ζ).trans (hB_eq n ζ).symm
  have hT_mem : ∀ n, T_c n ∈ RealDiskAlgebra := fun n ↦ by
    rw [mem_realDiskAlgebra_iff, isDiskSchwarzSymmetric_iff]
    have hdiff0 : ‖diskSchwarzSymm (T_c n) - T_c n‖ ≤ 0 :=
      norm_le_of_forall_sphere_norm_le_diskAlgebra le_rfl fun ζ hζ ↦ by
        have hB_one : ‖(B_c n).val ζ‖ = 1 := by
          rw [hB_eq n ζ, norm_prod]
          exact Finset.prod_eq_one fun k _ ↦
            norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (hz.1 k)) hζ
        have hB_ne : (B_c n).val ζ ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hB_one]; exact one_ne_zero)
        have h1 : B_c n * (diskSchwarzSymm (T_c n) - T_c n) = 0 := by
          have hrefl := congrArg diskSchwarzSymm (hBT_eq n)
          rw [diskSchwarzSymm_mul, ← hB_eq_c n, (B_n n).property, f.property, hB_eq_c n] at hrefl
          rw [mul_sub, hrefl, hBT_eq n, sub_self]
        have h2 := congrArg (fun q : DiskAlgebra ↦ q.val ζ) h1
        change (B_c n).val ζ * (diskSchwarzSymm (T_c n) - T_c n).val ζ = 0 at h2
        rw [(mul_eq_zero.mp h2).resolve_left hB_ne, norm_zero]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff0)
  have hF_mem : F_c ∈ RealDiskAlgebra :=
    isClosed_realDiskAlgebra.mem_of_tendsto hT_lim (Eventually.of_forall hT_mem)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hT_lim ε hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (1 - R))
  let N : ℕ := max N₁ N₂
  have hR_le : R ≤ 1 - 1 / ((N : ℝ) + 2) := by
    have h1 : 1 / ((N : ℝ) + 2) < 1 - R := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < (N₂ : ℝ) * (1 - R) := (div_lt_iff₀ (sub_pos.mpr hR)).mp hN₂
      have hle : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
      nlinarith [sub_pos.mpr hR]
    linarith
  refine ⟨⟨F_c, hF_mem⟩, r_seq N, a_seq N, u_seq N, ⟨T_c N, hT_mem N⟩,
    hF_ne, hF_norm, hr_seq N, fun x hx hxR hfx ↦ hr_cov N x hx (hxR.trans hR_le) hfx, ha_seq N,
    ?_, ?_⟩
  · change ‖T_c N - F_c‖ < ε
    simpa only [dist_eq_norm] using hN₁ N (le_max_left N₁ N₂)
  · apply Subtype.ext
    change f.val = (B_n N).val * T_c N
    rw [hB_eq_c N, hBT_eq N]

end RealFactorsAndRieszApproximation

end Complex
