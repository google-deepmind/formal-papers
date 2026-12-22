/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.AnosovDiffeo
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.FlatTorus
import PaperLib.Geometry.Riemannian.WarpedSurface
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Partially Hyperbolic Diffeomorphisms on Riemannian Manifolds

Foundational theory of (weakly) partially hyperbolic diffeomorphisms on `C¹` Riemannian manifolds
`(M, I)`: splitting predicates and homogeneous scaling bounds, Anosov realization (`C ^ 2`
constant), product permanence (`prodCongr`), and `[Nontrivial]` separation witnesses (`refl` vs.
`arnoldCatMap × id`).

## Main declarations

* `Dynamics.IsPartiallyHyperbolicWith`, `Dynamics.isPartiallyHyperbolicWith_def`,
  `Dynamics.isPartiallyHyperbolicWith_iff`, `Dynamics.IsPartiallyHyperbolic`,
  `Dynamics.isPartiallyHyperbolic_def`, `Dynamics.isPartiallyHyperbolic_iff`.
* `Dynamics.IsPartiallyHyperbolicWith.const_pos`, `Dynamics.IsPartiallyHyperbolicWith.one_le_const`,
  `Dynamics.IsPartiallyHyperbolicWith.rate_pos`,
  `Dynamics.IsPartiallyHyperbolicWith.rate_lt_one`, `Dynamics.IsPartiallyHyperbolicWith.contMDiff`,
  `Dynamics.IsPartiallyHyperbolicWith.contMDiff_symm`,
  `Dynamics.IsPartiallyHyperbolicWith.isPartiallyHyperbolic`.
* `Dynamics.norm_mfderiv_iterate_pos_of_norm_eq_one`,
  `Dynamics.norm_mfderiv_iterate_le_of_isPartiallyHyperbolicWith`,
  `Dynamics.norm_mfderiv_symm_iterate_le_of_isPartiallyHyperbolicWith`,
  `Dynamics.norm_le_norm_mfderiv_iterate_of_isPartiallyHyperbolicWith`,
  `Dynamics.isCompl_range_ker_of_proj`, `Dynamics.map_range_mfderiv_eq`,
  `Dynamics.map_ker_mfderiv_eq`.
* `Dynamics.IsAnosovDiffeoWith.isPartiallyHyperbolicWith`,
  `Dynamics.IsAnosovDiffeoWith.prodCongr_isPartiallyHyperbolicWith`,
  `Dynamics.IsPartiallyHyperbolicWith.prodCongr`.
* `Dynamics.not_isPartiallyHyperbolicWith_refl`, `Dynamics.not_isPartiallyHyperbolic_refl`,
  `Dynamics.exists_nontrivial_isPartiallyHyperbolic_not_isAnosovDiffeo`.

## References

* Hangyue Zhang, *Notes on any given number of non-hyperbolic physical measures of some
  partially hyperbolic diffeomorphism*, arXiv:2310.19363 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

private lemma exists_unit_mem_of_ne_bot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Submodule ℝ V} (hS : S ≠ ⊥) : ∃ u : V, u ∈ S ∧ ‖u‖ = 1 := by
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  exact ⟨(‖w‖⁻¹) • w, Submodule.smul_mem _ _ hw_mem,
    by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']⟩

private lemma norm_sq_add_le_of_mul_le {a b c d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ M * c) (h2 : b ≤ M * d) (hcd : c ^ 2 + d ^ 2 = 1) :
    a ^ 2 + b ^ 2 ≤ M ^ 2 := by
  calc a ^ 2 + b ^ 2 ≤ (M * c) ^ 2 + (M * d) ^ 2 :=
        add_le_add (pow_le_pow_left₀ ha h1 2) (pow_le_pow_left₀ hb h2 2)
    _ = M ^ 2 * (c ^ 2 + d ^ 2) := by ring
    _ = M ^ 2 := by rw [hcd, mul_one]

private lemma norm_le_zero_of_mul_add_pow_bound {V : Type*} [NormedAddCommGroup V]
    {x : V} {C lam C' lam' u v : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hlam'0 : 0 ≤ lam') (hlam'1 : lam' < 1)
    (hb : ∀ n : ℕ, ‖x‖ ≤ C' * lam' ^ n * (C * lam ^ n * u + C' * lam' ^ n * v)) :
    ‖x‖ ≤ 0 := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam'0 hlam'1).const_mul C'
  have ha1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).const_mul C).mul_const u
  have ha2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam'0 hlam'1).const_mul C').mul_const v
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using h1.mul (by simpa using ha1.add ha2)) hb

section PartiallyHyperbolicDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Explicit-constant partially hyperbolic diffeomorphism predicate on a `C¹` Riemannian manifold
`(M, I)`: `f` is a `C¹` diffeomorphism admitting a continuous, `Df`-invariant tangent-bundle
projection `P` with nontrivial unstable fiber `range (P x)` and center-stable fiber `ker (P x)`
at every point `x : M`, exponential domination `‖Df^n_x v‖ / ‖Df^n_x vu‖ ≤ C * lam ^ n`, and
backward contraction `‖Df^{-n}_x vu‖ ≤ C * lam ^ n` for unit vectors `vu ∈ range (P x)` and
`v ∈ ker (P x)` (`0 < C`, `0 < lam < 1`). -/
def IsPartiallyHyperbolicWith (f : M ≃ₜ M) (C lam : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
    ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ x : M, (P x).comp (P x) = P x) ∧
      (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
      Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
      (∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧ LinearMap.ker (P x).toLinearMap ≠ ⊥) ∧
      (∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
        vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
        v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
        ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
        ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n)

/-- Defining formula for `Dynamics.IsPartiallyHyperbolicWith`. -/
lemma isPartiallyHyperbolicWith_def (f : M ≃ₜ M) (C lam : ℝ) :
    IsPartiallyHyperbolicWith I f C lam =
      (0 < C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x : M, (P x).comp (P x) = P x) ∧
          (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
          (∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧
            LinearMap.ker (P x).toLinearMap ≠ ⊥) ∧
          (∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
            vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
            v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
            ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
            ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n)) := rfl

@[simp, grind =] lemma isPartiallyHyperbolicWith_iff {f : M ≃ₜ M} {C lam : ℝ} :
    IsPartiallyHyperbolicWith I f C lam ↔
      0 < C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x : M, (P x).comp (P x) = P x) ∧
          (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
          (∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧
            LinearMap.ker (P x).toLinearMap ≠ ⊥) ∧
          (∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
            vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
            v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
            ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
            ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n) := Iff.rfl

/-- Existential partially hyperbolic diffeomorphism predicate on `(M, I)`. -/
def IsPartiallyHyperbolic (f : M ≃ₜ M) : Prop := ∃ C lam, IsPartiallyHyperbolicWith I f C lam

/-- Defining formula for `Dynamics.IsPartiallyHyperbolic`. -/
lemma isPartiallyHyperbolic_def (f : M ≃ₜ M) :
    IsPartiallyHyperbolic I f = ∃ C lam, IsPartiallyHyperbolicWith I f C lam := rfl

@[simp, grind =] lemma isPartiallyHyperbolic_iff {f : M ≃ₜ M} :
    IsPartiallyHyperbolic I f ↔ ∃ C lam, IsPartiallyHyperbolicWith I f C lam := Iff.rfl

variable {I}

/-- The domination constant `C` of a partially hyperbolic diffeomorphism is positive. -/
lemma IsPartiallyHyperbolicWith.const_pos {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : 0 < C := h.1

/-- On a nonempty manifold, the domination constant `C` of a partially hyperbolic diffeomorphism
satisfies `1 ≤ C`. -/
theorem IsPartiallyHyperbolicWith.one_le_const [Nonempty M] {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : 1 ≤ C := by
  rcases h with ⟨-, -, -, -, -, P, -, -, -, hPne, hest⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨vu, hvu_mem, hvu_norm⟩ := exists_unit_mem_of_ne_bot (hPne x).1
  obtain ⟨v, hv_mem, hv_norm⟩ := exists_unit_mem_of_ne_bot (hPne x).2
  have h0 := (hest x 0 vu v hvu_mem hvu_norm hv_mem hv_norm).2
  have hid : ((f.symm^[0] : M → M)) = id := rfl
  rwa [hid, mfderiv_id, ContinuousLinearMap.id_apply, hvu_norm, pow_zero, mul_one] at h0

/-- The rate `lam` of a partially hyperbolic diffeomorphism is positive. -/
lemma IsPartiallyHyperbolicWith.rate_pos {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : 0 < lam := h.2.1

/-- The rate `lam` of a partially hyperbolic diffeomorphism satisfies `lam < 1`. -/
lemma IsPartiallyHyperbolicWith.rate_lt_one {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : lam < 1 := h.2.2.1

/-- A partially hyperbolic diffeomorphism is `C¹`. -/
lemma IsPartiallyHyperbolicWith.contMDiff {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : ContMDiff I I 1 f := h.2.2.2.1

/-- The inverse of a partially hyperbolic diffeomorphism is `C¹`. -/
lemma IsPartiallyHyperbolicWith.contMDiff_symm {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : ContMDiff I I 1 f.symm := h.2.2.2.2.1

/-- Any `IsPartiallyHyperbolicWith` witness yields `Dynamics.IsPartiallyHyperbolic`. -/
lemma IsPartiallyHyperbolicWith.isPartiallyHyperbolic {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsPartiallyHyperbolicWith I f C lam) : IsPartiallyHyperbolic I f := ⟨C, lam, h⟩

end PartiallyHyperbolicDefs

section IterateAndSplittingHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiff_iterate {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) :
    ContMDiff I I 1 (f^[n]) := by
  induction n with
  | zero => simpa using contMDiff_id
  | succ n ih => rw [Function.iterate_succ']; exact hf.comp ih

private lemma homeomorph_symm_iterate_apply_iterate (f : M ≃ₜ M) (n : ℕ) (x : M) :
    f.symm^[n] (f^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', f.symm_apply_apply, ih]

private lemma homeomorph_iterate_apply_symm_iterate (f : M ≃ₜ M) (n : ℕ) (x : M) :
    f^[n] (f.symm^[n] x) = x :=
  homeomorph_symm_iterate_apply_iterate f.symm n x

private lemma mfderiv_symm_iterate_comp_mfderiv_iterate {f : M ≃ₜ M}
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm) (n : ℕ) (x : M) :
    (mfderiv I I (f.symm^[n]) (f^[n] x)).comp (mfderiv I I (f^[n]) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x (((contMDiff_iterate hfs n) (f^[n] x)).mdifferentiableAt one_ne_zero)
    (((contMDiff_iterate hf n) x).mdifferentiableAt one_ne_zero),
    show (f.symm^[n] : M → M) ∘ (f^[n]) = id from
      funext (homeomorph_symm_iterate_apply_iterate f n), mfderiv_id]

private lemma mfderiv_iterate_comp_mfderiv_symm_iterate {f : M ≃ₜ M}
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm) (n : ℕ) (x : M) :
    (mfderiv I I (f^[n]) (f.symm^[n] x)).comp (mfderiv I I (f.symm^[n]) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_symm_iterate_comp_mfderiv_iterate (f := f.symm) hfs hf n x

private lemma exists_preimage_mfderiv {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) (y : TangentSpace I (f x)) :
    ∃ z : TangentSpace I x, mfderiv I I f x z = y := by
  have hcomp := mfderiv_iterate_comp_mfderiv_symm_iterate hf hfs 1 (f x)
  rw [Function.iterate_one, Function.iterate_one] at hcomp
  exact (fun {x₀} (hx : x₀ = x) (z₀ : TangentSpace I x₀) (hz : mfderiv I I f x₀ z₀ = y) ↦
    hx ▸ ⟨z₀, hz⟩) (f.symm_apply_apply x) (mfderiv I I f.symm (f x) y)
    (DFunLike.congr_fun hcomp y)

private lemma mfderiv_iterate_comp_proj {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (n : ℕ) (x : M) :
    (mfderiv I I (f^[n]) x).comp (P x) = (P (f^[n] x)).comp (mfderiv I I (f^[n]) x) := by
  induction n with
  | zero =>
    ext v; change (mfderiv I I id x) (P x v) = P x ((mfderiv I I id x) v); rw [mfderiv_id]; rfl
  | succ n ih =>
    rw [Function.iterate_succ' f n, mfderiv_comp x ((hf (f^[n] x)).mdifferentiableAt one_ne_zero)
      (((contMDiff_iterate hf n) x).mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, hinv (f^[n] x),
      ContinuousLinearMap.comp_assoc]; rfl

private lemma mfderiv_symm_proj {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (x : M) :
    (mfderiv I I f.symm x).comp (P x) = (P (f.symm x)).comp (mfderiv I I f.symm x) := by
  ext v
  have h1 : mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v)) =
      P (f (f.symm x)) (mfderiv I I f (f.symm x) (mfderiv I I f.symm x v)) :=
    DFunLike.congr_fun (hinv (f.symm x)) (mfderiv I I f.symm x v)
  have h2 : mfderiv I I f (f.symm x) (mfderiv I I f.symm x v) = v :=
    DFunLike.congr_fun (mfderiv_iterate_comp_mfderiv_symm_iterate hf hfs 1 x) v
  rw [h2, f.apply_symm_apply x] at h1
  have h4 := DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs 1 (f.symm x))
    (P (f.symm x) (mfderiv I I f.symm x v))
  rw [Function.iterate_one, Function.iterate_one, f.apply_symm_apply x] at h4
  exact (congrArg (mfderiv I I f.symm x) h1).symm.trans h4

private lemma mfderiv_symm_iterate_comp_proj {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (n : ℕ) (x : M) :
    (mfderiv I I (f.symm^[n]) x).comp (P x) =
      (P (f.symm^[n] x)).comp (mfderiv I I (f.symm^[n]) x) :=
  mfderiv_iterate_comp_proj hfs (mfderiv_symm_proj hf hfs hinv) n x

private lemma norm_tangentSpace_congr
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : x = y) (u : TangentSpace I x) (v : TangentSpace I y)
    (huv : (u : E) = (v : E)) : ‖u‖ = ‖v‖ := by
  subst hxy; have : u = v := huv; subst this; rfl

private lemma eq_of_isAnosovSplitting
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M ≃ₜ M} {C lam C' lam' : ℝ}
    (hC' : 0 ≤ C') (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlam'0 : 0 < lam') (hlam'1 : lam' < 1)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    (P Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hQidem : ∀ x : M, (Q x).comp (Q x) = Q x)
    (hQinv : ∀ x : M, (mfderiv I I f x).comp (Q x) = (Q (f x)).comp (mfderiv I I f x))
    (hfwdP : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwdP : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (hfwdQ : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (Q x v)‖ ≤ C' * lam' ^ n * ‖Q x v‖)
    (hbwdQ : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - Q x v)‖ ≤ C' * lam' ^ n * ‖v - Q x v‖) :
    P = Q := by
  ext x u
  have hQP : Q x (P x u) = P x u := by
    let a : TangentSpace I x := P x u - Q x (P x u)
    have hQa : Q x a = 0 := by
      dsimp [a]; rw [map_sub]; change Q x (P x u) - (Q x).comp (Q x) (P x u) = 0
      rw [hQidem x, sub_self]
    have hle : ‖a‖ ≤ 0 := norm_le_zero_of_mul_add_pow_bound hlam0.le hlam1 hlam'0.le hlam'1
      fun n ↦ by
        let w := mfderiv I I (f^[n]) x a
        have hQw : Q (f^[n] x) w = 0 := by
          have hcomm := DFunLike.congr_fun (mfderiv_iterate_comp_proj hf hQinv n x) a
          simp only [ContinuousLinearMap.comp_apply, hQa, map_zero] at hcomm; exact hcomm.symm
        have ha_eq : ‖mfderiv I I (f.symm^[n]) (f^[n] x) (w - Q (f^[n] x) w)‖ = ‖a‖ := by
          rw [hQw, sub_zero]
          exact norm_tangentSpace_congr (homeomorph_symm_iterate_apply_iterate f n x) _ _
            (DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs n x) a)
        have h1 : ‖a‖ ≤ C' * lam' ^ n * ‖w‖ := by
          have hb := hbwdQ (f^[n] x) n w; rwa [ha_eq, hQw, sub_zero] at hb
        have h2 : ‖w‖ ≤ C * lam ^ n * ‖P x u‖ + C' * lam' ^ n * ‖Q x (P x u)‖ := by
          rw [show w = mfderiv I I (f^[n]) x (P x u) - mfderiv I I (f^[n]) x (Q x (P x u)) by
            simp [w, a, map_sub]]
          exact (norm_sub_le _ _).trans (add_le_add (hfwdP x n u) (hfwdQ x n (P x u)))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC' (pow_nonneg hlam'0.le n)))
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm
  have hQuP : Q x (u - P x u) = 0 := by
    let b : TangentSpace I x := Q x (u - P x u)
    have hQb : Q x b = b := DFunLike.congr_fun (hQidem x) (u - P x u)
    have hle : ‖b‖ ≤ 0 := norm_le_zero_of_mul_add_pow_bound hlam0.le hlam1 hlam'0.le hlam'1
      fun n ↦ by
        let w := mfderiv I I (f.symm^[n]) x b
        have hQw : Q (f.symm^[n] x) w = w := by
          have hcomm := DFunLike.congr_fun (mfderiv_symm_iterate_comp_proj hf hfs hQinv n x) b
          simp only [ContinuousLinearMap.comp_apply, hQb] at hcomm; exact hcomm.symm
        have hb_eq : ‖mfderiv I I (f^[n]) (f.symm^[n] x) (Q (f.symm^[n] x) w)‖ = ‖b‖ := by
          rw [hQw]
          exact norm_tangentSpace_congr (homeomorph_iterate_apply_symm_iterate f n x) _ _
            (DFunLike.congr_fun (mfderiv_iterate_comp_mfderiv_symm_iterate hf hfs n x) b)
        have h1 : ‖b‖ ≤ C' * lam' ^ n * ‖w‖ := by
          have hf1 := hfwdQ (f.symm^[n] x) n w; rwa [hb_eq, hQw] at hf1
        have h2 : ‖w‖ ≤
            C * lam ^ n * ‖u - P x u‖ + C' * lam' ^ n * ‖(u - P x u) - Q x (u - P x u)‖ := by
          rw [show w = mfderiv I I (f.symm^[n]) x (u - P x u) -
              mfderiv I I (f.symm^[n]) x ((u - P x u) - Q x (u - P x u)) by
            simp [w, b, map_sub]]
          exact (norm_sub_le _ _).trans (add_le_add (hbwdP x n u) (hbwdQ x n (u - P x u)))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC' (pow_nonneg hlam'0.le n)))
    exact norm_le_zero_iff.mp hle
  calc P x u = Q x (P x u) + Q x (u - P x u) := by rw [hQP, hQuP, add_zero]
    _ = Q x (P x u + (u - P x u)) := (map_add _ _ _).symm
    _ = Q x u := by rw [add_sub_cancel]

end IterateAndSplittingHelpers

section PartiallyHyperbolicStructure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [IsManifold I 1 M] in
/-- Along a `C¹` diffeomorphism `f`, the `n`-th iterate differential `Df^n_x v` of any unit
tangent vector `v` has strictly positive norm. -/
theorem norm_mfderiv_iterate_pos_of_norm_eq_one
    {f : M ≃ₜ M} (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {x : M} {n : ℕ} {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    0 < ‖mfderiv I I (f^[n]) x v‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hcomp := DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs n x) v
  simp only [ContinuousLinearMap.comp_apply, h0, map_zero] at hcomp
  change (0 : TangentSpace I x) = v at hcomp
  rw [← hcomp, norm_zero] at hv; exact zero_ne_one hv

omit [IsManifold I 1 M] in
/-- Homogeneous domination bound: for any `vu ∈ range (P x)` and `v ∈ ker (P x)` without
unit-norm assumptions, `‖Df^n_x v‖ * ‖vu‖ ≤ C * lam ^ n * ‖Df^n_x vu‖ * ‖v‖`. -/
theorem norm_mfderiv_iterate_le_of_isPartiallyHyperbolicWith
    {f : M ≃ₜ M} {C lam : ℝ}
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hest : ∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
      vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
      v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
      ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
      ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n)
    {x : M} {n : ℕ} {vu v : TangentSpace I x}
    (hvu : vu ∈ LinearMap.range (P x).toLinearMap)
    (hv : v ∈ LinearMap.ker (P x).toLinearMap) :
    ‖mfderiv I I (f^[n]) x v‖ * ‖vu‖ ≤
      C * lam ^ n * ‖mfderiv I I (f^[n]) x vu‖ * ‖v‖ := by
  by_cases hvu0 : vu = 0
  · subst hvu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hvu_pos : 0 < ‖vu‖ := norm_pos_iff.mpr hvu0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : TangentSpace I x := (‖vu‖⁻¹) • vu
  let w : TangentSpace I x := (‖v‖⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvu_pos.ne']
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hdiv := (hest x n u w (Submodule.smul_mem _ _ hvu) hu_norm
    (Submodule.smul_mem _ _ hv) hw_norm).1
  rw [div_le_iff₀ (norm_mfderiv_iterate_pos_of_norm_eq_one hf hfs hu_norm (n := n))] at hdiv
  have hmw : ‖mfderiv I I (f^[n]) x w‖ = ‖v‖⁻¹ * ‖mfderiv I I (f^[n]) x v‖ := by
    simp [w, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
  have hmu : ‖mfderiv I I (f^[n]) x u‖ = ‖vu‖⁻¹ * ‖mfderiv I I (f^[n]) x vu‖ := by
    simp [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvu_pos.le)]
  rw [hmw, hmu] at hdiv
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hv_pos.le) hvu_pos.le
  rwa [show ‖vu‖ * (‖v‖⁻¹ * ‖mfderiv I I (f^[n]) x v‖ * ‖v‖) =
      ‖mfderiv I I (f^[n]) x v‖ * ‖vu‖ by field_simp [hv_pos.ne'],
    show ‖vu‖ * (C * lam ^ n * (‖vu‖⁻¹ * ‖mfderiv I I (f^[n]) x vu‖) * ‖v‖) =
      C * lam ^ n * ‖mfderiv I I (f^[n]) x vu‖ * ‖v‖ by field_simp [hvu_pos.ne']] at hmul

omit [IsManifold I 1 M] in
/-- Homogeneous backward contraction bound on the unstable subbundle: for any `vu ∈ range (P x)`,
`‖Df^{-n}_x vu‖ ≤ C * lam ^ n * ‖vu‖`. -/
theorem norm_mfderiv_symm_iterate_le_of_isPartiallyHyperbolicWith
    {f : M ≃ₜ M} {C lam : ℝ}
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPne : ∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (P x).toLinearMap ≠ ⊥)
    (hest : ∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
      vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
      v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
      ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
      ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n)
    {x : M} {n : ℕ} {vu : TangentSpace I x}
    (hvu : vu ∈ LinearMap.range (P x).toLinearMap) :
    ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n * ‖vu‖ := by
  by_cases hvu0 : vu = 0
  · subst hvu0; simp
  have hvu_pos : 0 < ‖vu‖ := norm_pos_iff.mpr hvu0
  obtain ⟨v, hv_mem, hv_norm⟩ := exists_unit_mem_of_ne_bot (hPne x).2
  let u : TangentSpace I x := (‖vu‖⁻¹) • vu
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvu_pos.ne']
  have hbwd := (hest x n u v (Submodule.smul_mem _ _ hvu) hu_norm hv_mem hv_norm).2
  have hmu : ‖mfderiv I I (f.symm^[n]) x u‖ = ‖vu‖⁻¹ * ‖mfderiv I I (f.symm^[n]) x vu‖ := by
    simp [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvu_pos.le)]
  rw [hmu, inv_mul_le_iff₀ hvu_pos] at hbwd; rwa [mul_comm] at hbwd

omit [IsManifold I 1 M] in
/-- Homogeneous forward expansion bound on the unstable subbundle: for any `vu ∈ range (P x)`,
`‖vu‖ ≤ C * lam ^ n * ‖Df^n_x vu‖`. -/
theorem norm_le_norm_mfderiv_iterate_of_isPartiallyHyperbolicWith
    {f : M ≃ₜ M} {C lam : ℝ}
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (hPne : ∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (P x).toLinearMap ≠ ⊥)
    (hest : ∀ (x : M) (n : ℕ) (vu v : TangentSpace I x),
      vu ∈ LinearMap.range (P x).toLinearMap → ‖vu‖ = 1 →
      v ∈ LinearMap.ker (P x).toLinearMap → ‖v‖ = 1 →
      ‖mfderiv I I (f^[n]) x v‖ / ‖mfderiv I I (f^[n]) x vu‖ ≤ C * lam ^ n ∧
      ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C * lam ^ n)
    {x : M} {n : ℕ} {vu : TangentSpace I x}
    (hvu : vu ∈ LinearMap.range (P x).toLinearMap) :
    ‖vu‖ ≤ C * lam ^ n * ‖mfderiv I I (f^[n]) x vu‖ := by
  obtain ⟨z, rfl⟩ := hvu
  have hrange : mfderiv I I (f^[n]) x (P x z) ∈
      LinearMap.range (P (f^[n] x)).toLinearMap := by
    rw [← ContinuousLinearMap.comp_apply, mfderiv_iterate_comp_proj hf hPinv n x,
      ContinuousLinearMap.comp_apply]
    exact ⟨mfderiv I I (f^[n]) x z, rfl⟩
  have hbwd := norm_mfderiv_symm_iterate_le_of_isPartiallyHyperbolicWith hPne hest hrange (n := n)
  have hnorm_eq : ‖mfderiv I I (f.symm^[n]) (f^[n] x) (mfderiv I I (f^[n]) x (P x z))‖ =
      ‖P x z‖ :=
    norm_tangentSpace_congr (homeomorph_symm_iterate_apply_iterate f n x) _ _
      (DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs n x) (P x z))
  rwa [hnorm_eq] at hbwd

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- An idempotent continuous linear projection `P x` decomposes `TangentSpace I x` into
complementary submodules `range (P x)` and `ker (P x)`. -/
theorem isCompl_range_ker_of_proj
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hP : ∀ x : M, (P x).comp (P x) = P x) (x : M) :
    IsCompl (LinearMap.range (P x).toLinearMap) (LinearMap.ker (P x).toLinearMap) :=
  ({ map_mem := fun v ↦ LinearMap.mem_range_self _ v
     map_id := fun v ⟨z, hz⟩ ↦ by rw [← hz]; exact DFunLike.congr_fun (hP x) z } :
    LinearMap.IsProj (LinearMap.range (P x).toLinearMap) (P x).toLinearMap).isCompl

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- `Df_x` maps the unstable subspace `range (P x)` onto `range (P (f x))`. -/
theorem map_range_mfderiv_eq
    {f : M ≃ₜ M} (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (x : M) :
    Submodule.map (mfderiv I I f x).toLinearMap (LinearMap.range (P x).toLinearMap) =
      LinearMap.range (P (f x)).toLinearMap := by
  ext w; simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, ⟨z, rfl⟩, rfl⟩
    exact ⟨mfderiv I I f x z, (DFunLike.congr_fun (hPinv x) z).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := exists_preimage_mfderiv hf hfs x y
    refine ⟨P x z, ⟨z, rfl⟩, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, hPinv x, ContinuousLinearMap.comp_apply, hz]

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- `Df_x` maps the center-stable subspace `ker (P x)` onto `ker (P (f x))`. -/
theorem map_ker_mfderiv_eq
    {f : M ≃ₜ M} (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (x : M) :
    Submodule.map (mfderiv I I f x).toLinearMap (LinearMap.ker (P x).toLinearMap) =
      LinearMap.ker (P (f x)).toLinearMap := by
  ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← ContinuousLinearMap.comp_apply, ← hPinv x, ContinuousLinearMap.comp_apply, hv, map_zero]
  · intro hw
    obtain ⟨v, rfl⟩ := exists_preimage_mfderiv hf hfs x w
    refine ⟨v, ?_, rfl⟩
    have hfpv : mfderiv I I f x (P x v) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, hPinv x, ContinuousLinearMap.comp_apply, hw]
    have hcomp : mfderiv I I f.symm (f x) (mfderiv I I f x (P x v)) = P x v :=
      DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs 1 x) (P x v)
    rw [hfpv, map_zero] at hcomp; exact hcomp.symm

end PartiallyHyperbolicStructure

section AnosovAndProducts

section AnosovToPartiallyHyperbolic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_sub_proj
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPcont : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x))) :
    Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x
      (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x)) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [continuousAt_hom_bundle]
  have hP₀ := (continuous_iff_continuousAt.mp hPcont x₀)
  rw [continuousAt_hom_bundle] at hP₀
  refine ⟨continuousAt_id,
    (continuousAt_const (y := ContinuousLinearMap.id ℝ E).sub hP₀.2).congr ?_⟩
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
  ext v; have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
  simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
    Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- Any Anosov diffeomorphism whose stable and unstable fibers are everywhere nontrivial is
partially hyperbolic with constant `C ^ 2` and rate `lam` (via the unstable projection `id - P`). -/
theorem IsAnosovDiffeoWith.isPartiallyHyperbolicWith
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPidem : ∀ x : M, (P x).comp (P x) = P x)
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (hPne : ∀ x : M, LinearMap.range (P x).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (P x).toLinearMap ≠ ⊥) :
    IsPartiallyHyperbolicWith I f (C ^ 2) lam := by
  rcases h with ⟨hC, hlam0, hlam1, hf, hfs, Q, hQidem, hQinv, hQcont, hfwdQ, hbwdQ⟩
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hPcont : Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) :=
    (eq_of_isAnosovSplitting hCpos.le hlam0 hlam1 hlam0 hlam1 hf hfs P Q hQidem hQinv
      hfwd hbwd hfwdQ hbwdQ) ▸ hQcont
  refine ⟨sq_pos_of_pos hCpos, hlam0, hlam1, hf, hfs,
    fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) - P x,
    fun x ↦ ?_, fun x ↦ ?_, continuous_sub_proj hPcont, fun x ↦ ?_,
    fun x n vu v hvu hvu1 hv hv1 ↦ ?_⟩
  · ext v; simp [DFunLike.congr_fun (hPidem x) v]
  · ext v
    change mfderiv I I f x (v - P x v) = mfderiv I I f x v - P (f x) (mfderiv I I f x v)
    rw [map_sub]; exact congrArg (mfderiv I I f x v - ·) (DFunLike.congr_fun (hPinv x) v)
  · constructor
    · rw [Submodule.ne_bot_iff]
      obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hPne x).2
      exact ⟨w, ⟨w, by simp [LinearMap.mem_ker.mp hw_ker]⟩, hw_ne⟩
    · rw [Submodule.ne_bot_iff]
      obtain ⟨w, hw_range, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hPne x).1
      obtain ⟨z, rfl⟩ := hw_range
      refine ⟨P x z, ?_, hw_ne⟩
      rw [LinearMap.mem_ker]; change P x z - (P x).comp (P x) z = 0
      rw [hPidem x, sub_self]
  · obtain ⟨z, rfl⟩ := hvu
    let vu := (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x) z
    change ‖vu‖ = 1 at hvu1
    have hPvu : P x vu = 0 := by
      change P x (z - P x z) = 0; rw [map_sub]
      change P x z - (P x).comp (P x) z = 0; rw [hPidem x, sub_self]
    have hPv : P x v = v := (sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hv)).symm
    have h2 : ‖mfderiv I I (f.symm^[n]) x vu‖ ≤ C ^ 2 * lam ^ n := by
      have hb := hbwd x n vu; rw [hPvu, sub_zero, hvu1, mul_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    refine ⟨?_, h2⟩
    have hnum : ‖mfderiv I I (f^[n]) x v‖ ≤ C * lam ^ n := by
      have hf1 := hfwd x n v; rwa [hPv, hv1, mul_one] at hf1
    let w := mfderiv I I (f^[n]) x vu
    have hPw : P (f^[n] x) w = 0 := by
      have hcomm := DFunLike.congr_fun (mfderiv_iterate_comp_proj hf hPinv n x) vu
      simp only [ContinuousLinearMap.comp_apply, hPvu, map_zero] at hcomm; exact hcomm.symm
    have hden : 1 ≤ C * ‖w‖ := by
      have hb := hbwd (f^[n] x) n w
      have hinv : ‖mfderiv I I (f.symm^[n]) (f^[n] x) w‖ = ‖vu‖ :=
        norm_tangentSpace_congr (homeomorph_symm_iterate_apply_iterate f n x) _ _
          (DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf hfs n x) vu)
      rw [hPw, sub_zero, hinv, hvu1] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0.le hlam1.le (n := n)) hCpos.le).trans_eq
          (mul_one C)) (norm_nonneg w))
    change ‖mfderiv I I (f^[n]) x v‖ / ‖w‖ ≤ C ^ 2 * lam ^ n
    rw [div_le_iff₀ (norm_mfderiv_iterate_pos_of_norm_eq_one hf hfs hvu1 (n := n))]
    calc ‖mfderiv I I (f^[n]) x v‖ = ‖mfderiv I I (f^[n]) x v‖ * 1 := (mul_one _).symm
      _ ≤ (C * lam ^ n) * (C * ‖w‖) := mul_le_mul hnum hden zero_le_one (by positivity)
      _ = C ^ 2 * lam ^ n * ‖w‖ := by ring

end AnosovToPartiallyHyperbolic

section ProdCongr

open scoped TauCeti

section ProdCongrMaps

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private lemma prodCongr_iterate (f₁ : M₁ ≃ₜ M₁) (f₂ : M₂ ≃ₜ M₂) (n : ℕ) :
    ((f₁.prodCongr f₂ : M₁ × M₂ → M₁ × M₂)^[n]) = Prod.map (f₁^[n]) (f₂^[n]) := by
  induction n with
  | zero => ext p <;> rfl
  | succ n ih =>
    ext p
    · simp only [Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' f₁ n p.1).symm
    · simp only [Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' f₂ n p.2).symm

private noncomputable def prodProj
    (P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x) (p : M₁ × M₂) :
    TangentSpace (I₁.prod I₂) p →L[ℝ] TangentSpace (I₁.prod I₂) p :=
  (TauCeti.Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
    (((P₁ p.1).prodMap (0 : TangentSpace I₂ p.2 →L[ℝ] TangentSpace I₂ p.2)).comp
      (TauCeti.Manifold.tangentSpaceProdEquiv p).toContinuousLinearMap)

private lemma prodProj_apply
    (P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x)
    (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    prodProj I₁ I₂ P₁ p w = (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
      (P₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, 0) := rfl

private lemma mem_ker_prodProj_iff
    (Q : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x)
    (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    w ∈ LinearMap.ker (prodProj I₁ I₂ Q p).toLinearMap ↔
      Q p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 = 0 := by
  rw [LinearMap.mem_ker, ← (TauCeti.Manifold.tangentSpaceProdEquiv p).injective.eq_iff,
    show (prodProj I₁ I₂ Q p).toLinearMap w = prodProj I₁ I₂ Q p w from rfl,
    prodProj_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero]
  simp

private lemma prodProj_idem
    {P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x}
    (hP₁idem : ∀ x : M₁, (P₁ x).comp (P₁ x) = P₁ x) (p : M₁ × M₂) :
    (prodProj I₁ I₂ P₁ p).comp (prodProj I₁ I₂ P₁ p) = prodProj I₁ I₂ P₁ p := by
  ext w
  change prodProj I₁ I₂ P₁ p (prodProj I₁ I₂ P₁ p w) = prodProj I₁ I₂ P₁ p w
  rw [prodProj_apply, prodProj_apply, ContinuousLinearEquiv.apply_symm_apply]
  congr 2; exact DFunLike.congr_fun (hP₁idem p.1) _

private lemma prodProj_inv
    {f₁ : M₁ ≃ₜ M₁} (hf₁ : ContMDiff I₁ I₁ 1 f₁)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂)
    {P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x}
    (hP₁inv : ∀ x : M₁, (mfderiv I₁ I₁ f₁ x).comp (P₁ x) = (P₁ (f₁ x)).comp (mfderiv I₁ I₁ f₁ x))
    (p : M₁ × M₂) :
    (mfderiv (I₁.prod I₂) (I₁.prod I₂) (f₁.prodCongr f₂) p).comp (prodProj I₁ I₂ P₁ p) =
      (prodProj I₁ I₂ P₁ ((f₁.prodCongr f₂) p)).comp
        (mfderiv (I₁.prod I₂) (I₁.prod I₂) (f₁.prodCongr f₂) p) := by
  have hmd1 : MDifferentiableAt I₁ I₁ f₁ p.1 := (hf₁ p.1).mdifferentiableAt one_ne_zero
  have hmd2 : MDifferentiableAt I₂ I₂ f₂ p.2 := (hf₂ p.2).mdifferentiableAt one_ne_zero
  apply ContinuousLinearMap.ext fun w ↦ ?_
  have h1 := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₁) (J := I₂) (I' := I₁) (J' := I₂)
    hmd1 hmd2 (P₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, (0 : TangentSpace I₂ p.2))
  have h2 := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₁) (J := I₂) (I' := I₁) (J' := I₂)
    hmd1 hmd2 (TauCeti.Manifold.tangentSpaceProdEquiv p w)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h2
  change mfderiv (I₁.prod I₂) (I₁.prod I₂) (Prod.map f₁ f₂) p
      ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        (P₁ p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1, 0)) =
    (TauCeti.Manifold.tangentSpaceProdEquiv (f₁ p.1, f₂ p.2)).symm
      (P₁ (f₁ p.1) (TauCeti.Manifold.tangentSpaceProdEquiv (f₁ p.1, f₂ p.2)
        (mfderiv (I₁.prod I₂) (I₁.prod I₂) (Prod.map f₁ f₂) p w)).1, 0)
  rw [h1, h2, ContinuousLinearEquiv.apply_symm_apply]
  congr 1; ext <;> [exact DFunLike.congr_fun (hP₁inv p.1) _; simp]

private lemma continuous_prodProj [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x}
    (hP₁cont : Continuous (fun x : M₁ ↦ TotalSpace.mk' (E₁ →L[ℝ] E₁) x (P₁ x))) :
    Continuous (fun p : M₁ × M₂ ↦
      TotalSpace.mk' ((E₁ × E₂) →L[ℝ] (E₁ × E₂)) p (prodProj I₁ I₂ P₁ p)) := by
  rw [continuous_iff_continuousAt]; intro p₀; rw [continuousAt_hom_bundle]
  have hP₁₀ := continuous_iff_continuousAt.mp hP₁cont p₀.1
  rw [continuousAt_hom_bundle] at hP₁₀
  refine ⟨continuousAt_id,
    ((ContinuousLinearMap.prodMapL ℝ E₁ E₁ E₂ E₂).continuous.continuousAt.comp
      ((hP₁₀.2.comp continuousAt_fst).prodMk
        (continuousAt_const (y := (0 : E₂ →L[ℝ] E₂))))).congr ?_⟩
  filter_upwards
    [((chartAt H₁ p₀.1).open_source.prod (chartAt H₂ p₀.2).open_source).mem_nhds
      ⟨mem_chart_source H₁ p₀.1, mem_chart_source H₂ p₀.2⟩] with p ⟨hp₁, hp₂⟩
  have hb₁ : p.1 ∈ (trivializationAt E₁ (TangentSpace I₁) p₀.1).baseSet := hp₁
  have hb₂ : p.2 ∈ (trivializationAt E₂ (TangentSpace I₂) p₀.2).baseSet := hp₂
  have hb : p ∈ (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) p₀).baseSet :=
    ⟨hp₁, hp₂⟩
  let e₁ := (trivializationAt E₁ (TangentSpace I₁) p₀.1).continuousLinearEquivAt ℝ p.1 hb₁
  let e₂ := (trivializationAt E₂ (TangentSpace I₂) p₀.2).continuousLinearEquivAt ℝ p.2 hb₂
  let eP := (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) p₀).continuousLinearEquivAt
    ℝ p hb
  have hsymm : ∀ v : E₁ × E₂, TauCeti.Manifold.tangentSpaceProdEquiv p (eP.symm v) =
      (e₁.symm v.1, e₂.symm v.2) := fun v ↦ by
    have h1 := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := I₁) (J := I₂) (p := p₀) (q := p) ⟨hp₁, hp₂⟩ v
    rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb₁,
      Trivialization.symmL_apply _ hb₂] at h1
    exact h1
  have hP_val : ∀ v : E₁ × E₂, prodProj I₁ I₂ P₁ p (eP.symm v) =
      eP.symm (e₁ (P₁ p.1 (e₁.symm v.1)), 0) := fun v ↦ by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [prodProj_apply, ContinuousLinearEquiv.apply_symm_apply, hsymm v, hsymm]
    dsimp; rw [e₁.symm_apply_apply, map_zero]
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hb hb, ContinuousLinearMap.inCoordinates_eq hb₁ hb₁]
  apply ContinuousLinearMap.ext; intro v; apply Prod.ext <;>
    [change ((ContinuousLinearMap.prodMapL ℝ E₁ E₁ E₂ E₂
        (e₁.toContinuousLinearMap.comp ((P₁ p.1).comp e₁.symm.toContinuousLinearMap),
          (0 : E₂ →L[ℝ] E₂))) v).1 = (eP (prodProj I₁ I₂ P₁ p (eP.symm v))).1;
     change ((ContinuousLinearMap.prodMapL ℝ E₁ E₁ E₂ E₂
        (e₁.toContinuousLinearMap.comp ((P₁ p.1).comp e₁.symm.toContinuousLinearMap),
          (0 : E₂ →L[ℝ] E₂))) v).2 = (eP (prodProj I₁ I₂ P₁ p (eP.symm v))).2] <;>
    (rw [hP_val]; simp)

private lemma mfderiv_prodCongr_iterate_apply
    {f₁ : M₁ ≃ₜ M₁} (hf₁ : ContMDiff I₁ I₁ 1 f₁)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂)
    (n : ℕ) (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.prodCongr f₂)^[n]) p w =
      (TauCeti.Manifold.tangentSpaceProdEquiv (f₁^[n] p.1, f₂^[n] p.2)).symm
        (mfderiv I₁ I₁ (f₁^[n]) p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1,
         mfderiv I₂ I₂ (f₂^[n]) p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p w).2) := by
  rw [prodCongr_iterate]
  have h := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₁) (J := I₂) (I' := I₁) (J' := I₂)
    (((contMDiff_iterate hf₁ n) p.1).mdifferentiableAt one_ne_zero)
    (((contMDiff_iterate hf₂ n) p.2).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.tangentSpaceProdEquiv p w)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

end ProdCongrMaps

section ProdCongrNorms

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

private lemma norm_prod_eq_sq_add_sq
    (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    ‖w‖ ^ 2 = ‖(TauCeti.Manifold.tangentSpaceProdEquiv p w).1‖ ^ 2 +
      ‖(TauCeti.Manifold.tangentSpaceProdEquiv p w).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma norm_prod_mk_zero (p : M₁ × M₂) (v₁ : TangentSpace I₁ p.1) :
    ‖(TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (v₁, 0)‖ = ‖v₁‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_prod_eq_sq_add_sq,
    ContinuousLinearEquiv.apply_symm_apply]
  simp

private lemma norm_sq_mfderiv_prodCongr_iterate
    {f₁ : M₁ ≃ₜ M₁} (hf₁ : ContMDiff I₁ I₁ 1 f₁)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂)
    (n : ℕ) (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    ‖mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.prodCongr f₂)^[n]) p w‖ ^ 2 =
      ‖mfderiv I₁ I₁ (f₁^[n]) p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p w).1‖ ^ 2 +
      ‖mfderiv I₂ I₂ (f₂^[n]) p.2 (TauCeti.Manifold.tangentSpaceProdEquiv p w).2‖ ^ 2 := by
  rw [norm_tangentSpace_congr (congrFun (prodCongr_iterate f₁ f₂ n) p) _ _
    (mfderiv_prodCongr_iterate_apply I₁ I₂ hf₁ hf₂ n p w), norm_prod_eq_sq_add_sq]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

private lemma norm_mfderiv_prodCongr_iterate_mk_zero
    {f₁ : M₁ ≃ₜ M₁} (hf₁ : ContMDiff I₁ I₁ 1 f₁)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂)
    (n : ℕ) (p : M₁ × M₂) (u₁ : TangentSpace I₁ p.1) :
    ‖mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.prodCongr f₂)^[n]) p
      ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (u₁, 0))‖ =
      ‖mfderiv I₁ I₁ (f₁^[n]) p.1 u₁‖ := by
  rw [norm_tangentSpace_congr (congrFun (prodCongr_iterate f₁ f₂ n) p) _ _
    (mfderiv_prodCongr_iterate_apply I₁ I₂ hf₁ hf₂ n p
      ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (u₁, 0))),
    ContinuousLinearEquiv.apply_symm_apply, map_zero, norm_prod_mk_zero]

omit [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)] in
private lemma prodProj_range_ne_bot
    (Q : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x) (p : M₁ × M₂)
    (h : ∃ u₁ : TangentSpace I₁ p.1, Q p.1 u₁ = u₁ ∧ u₁ ≠ 0) :
    LinearMap.range (prodProj I₁ I₂ Q p).toLinearMap ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]; obtain ⟨u₁, hu₁_fix, hu₁_ne⟩ := h
  let w := (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (u₁, 0)
  have hw_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p) w = (u₁, 0) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  refine ⟨w, ⟨w, ?_⟩, fun h0 ↦ hu₁_ne ?_⟩
  · apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    change TauCeti.Manifold.tangentSpaceProdEquiv p (prodProj I₁ I₂ Q p w) =
      TauCeti.Manifold.tangentSpaceProdEquiv p w
    rw [prodProj_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hu₁_fix]
  · have h1 := congrArg (fun z ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p z).1) h0
    rw [hw_eq, map_zero] at h1; exact h1

private lemma prodCongr_isPartiallyHyperbolicWith_aux
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {f₁ : M₁ ≃ₜ M₁} (hf₁ : ContMDiff I₁ I₁ 1 f₁) (hfs₁ : ContMDiff I₁ I₁ 1 f₁.symm)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂) (hfs₂ : ContMDiff I₂ I₂ 1 f₂.symm)
    (Q : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x)
    (hQidem : ∀ x : M₁, (Q x).comp (Q x) = Q x)
    (hQinv : ∀ x : M₁, (mfderiv I₁ I₁ f₁ x).comp (Q x) = (Q (f₁ x)).comp (mfderiv I₁ I₁ f₁ x))
    (hQcont : Continuous (fun x : M₁ ↦ TotalSpace.mk' (E₁ →L[ℝ] E₁) x (Q x)))
    {C rate : ℝ} (hCpos : 0 < C) (hrate0 : 0 < rate) (hrate1 : rate < 1)
    (hrange_ne : ∀ p : M₁ × M₂, LinearMap.range (prodProj I₁ I₂ Q p).toLinearMap ≠ ⊥)
    (hker_ne : ∀ p : M₁ × M₂, LinearMap.ker (prodProj I₁ I₂ Q p).toLinearMap ≠ ⊥)
    (hbwd : ∀ (x : M₁) (n : ℕ) (u₁ : TangentSpace I₁ x),
      u₁ ∈ LinearMap.range (Q x).toLinearMap → ‖u₁‖ = 1 →
      ‖mfderiv I₁ I₁ (f₁.symm^[n]) x u₁‖ ≤ C * rate ^ n)
    (hdom : ∀ (x : M₁) (y : M₂) (n : ℕ) (u₁ v₁ : TangentSpace I₁ x) (v₂ : TangentSpace I₂ y),
      u₁ ∈ LinearMap.range (Q x).toLinearMap → ‖u₁‖ = 1 →
      v₁ ∈ LinearMap.ker (Q x).toLinearMap → ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = 1 →
      ‖mfderiv I₁ I₁ (f₁^[n]) x v₁‖ ^ 2 + ‖mfderiv I₂ I₂ (f₂^[n]) y v₂‖ ^ 2 ≤
        (C * rate ^ n * ‖mfderiv I₁ I₁ (f₁^[n]) x u₁‖) ^ 2) :
    IsPartiallyHyperbolicWith (I₁.prod I₂) (f₁.prodCongr f₂) C rate := by
  refine ⟨hCpos, hrate0, hrate1, (hf₁.comp contMDiff_fst).prodMk (hf₂.comp contMDiff_snd),
    (hfs₁.comp contMDiff_fst).prodMk (hfs₂.comp contMDiff_snd), prodProj I₁ I₂ Q,
    prodProj_idem I₁ I₂ hQidem, prodProj_inv I₁ I₂ hf₁ hf₂ hQinv,
    continuous_prodProj I₁ I₂ hQcont, fun p ↦ ⟨hrange_ne p, hker_ne p⟩,
    fun p n vu v hvu hvu1 hv hv1 ↦ ?_⟩
  obtain ⟨zu, rfl⟩ := hvu
  set vu₁ := Q p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p zu).1
  have hvu₁_norm : ‖vu₁‖ = 1 := by
    change ‖(TauCeti.Manifold.tangentSpaceProdEquiv p).symm (vu₁, 0)‖ = 1 at hvu1
    rwa [norm_prod_mk_zero] at hvu1
  have hv_sq : ‖(TauCeti.Manifold.tangentSpaceProdEquiv p v).1‖ ^ 2 +
      ‖(TauCeti.Manifold.tangentSpaceProdEquiv p v).2‖ ^ 2 = 1 := by
    have h := norm_prod_eq_sq_add_sq I₁ I₂ p v; rw [hv1, one_pow] at h; exact h.symm
  refine ⟨?_, ?_⟩
  · change ‖mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.prodCongr f₂)^[n]) p v‖ /
      ‖mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.prodCongr f₂)^[n]) p
        ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (vu₁, 0))‖ ≤ C * rate ^ n
    rw [norm_mfderiv_prodCongr_iterate_mk_zero I₁ I₂ hf₁ hf₂ n p vu₁,
      div_le_iff₀ (norm_mfderiv_iterate_pos_of_norm_eq_one hf₁ hfs₁ hvu₁_norm (n := n)),
      ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      norm_sq_mfderiv_prodCongr_iterate I₁ I₂ hf₁ hf₂ n p v]
    exact hdom p.1 p.2 n vu₁ _ _ ⟨_, rfl⟩ hvu₁_norm
      ((mem_ker_prodProj_iff I₁ I₂ Q p v).mp hv) hv_sq
  · change ‖mfderiv (I₁.prod I₂) (I₁.prod I₂) ((f₁.symm.prodCongr f₂.symm)^[n]) p
      ((TauCeti.Manifold.tangentSpaceProdEquiv p).symm (vu₁, 0))‖ ≤ C * rate ^ n
    rw [norm_mfderiv_prodCongr_iterate_mk_zero I₁ I₂ hfs₁ hfs₂ n p vu₁]
    exact hbwd p.1 n vu₁ ⟨_, rfl⟩ hvu₁_norm

end ProdCongrNorms

section ProdCongrTheorems

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Product of an Anosov diffeomorphism `f₁` (with everywhere nontrivial unstable fiber `ker P₁`)
and a `C¹` diffeomorphism `f₂` dominated by `f₁`'s unstable expansion (`lam₁ ≤ mu`, `1 ≤ mu`,
`lam₁ * mu < 1`, and `‖Df₂^n v₂‖ ≤ C₂ * mu ^ n * ‖v₂‖` with `1 ≤ C₂`), equipped with the product
Riemannian metric, is partially hyperbolic with constant `C₁ * max C₁ C₂` and rate `lam₁ * mu`. -/
theorem IsAnosovDiffeoWith.prodCongr_isPartiallyHyperbolicWith
    {f₁ : M₁ ≃ₜ M₁} {C₁ lam₁ : ℝ} (h₁ : IsAnosovDiffeoWith I₁ f₁ C₁ lam₁)
    {P₁ : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x}
    (hP₁idem : ∀ x : M₁, (P₁ x).comp (P₁ x) = P₁ x)
    (hP₁inv : ∀ x : M₁, (mfderiv I₁ I₁ f₁ x).comp (P₁ x) = (P₁ (f₁ x)).comp (mfderiv I₁ I₁ f₁ x))
    (hfwd₁ : ∀ (x : M₁) (n : ℕ) (v : TangentSpace I₁ x),
      ‖mfderiv I₁ I₁ (f₁^[n]) x (P₁ x v)‖ ≤ C₁ * lam₁ ^ n * ‖P₁ x v‖)
    (hbwd₁ : ∀ (x : M₁) (n : ℕ) (v : TangentSpace I₁ x),
      ‖mfderiv I₁ I₁ (f₁.symm^[n]) x (v - P₁ x v)‖ ≤ C₁ * lam₁ ^ n * ‖v - P₁ x v‖)
    (hker₁ : ∀ x : M₁, LinearMap.ker (P₁ x).toLinearMap ≠ ⊥)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂) (hfs₂ : ContMDiff I₂ I₂ 1 f₂.symm)
    {C₂ mu : ℝ} (hC₂ : 1 ≤ C₂) (hlam_le : lam₁ ≤ mu) (hmu : 1 ≤ mu) (hprod : lam₁ * mu < 1)
    (hf₂_bound : ∀ (y : M₂) (n : ℕ) (v₂ : TangentSpace I₂ y),
      ‖mfderiv I₂ I₂ (f₂^[n]) y v₂‖ ≤ C₂ * mu ^ n * ‖v₂‖)
    (hrange₁ : Nontrivial E₂ ∨ ∀ x : M₁, LinearMap.range (P₁ x).toLinearMap ≠ ⊥) :
    IsPartiallyHyperbolicWith (I₁.prod I₂) (f₁.prodCongr f₂)
      (C₁ * max C₁ C₂) (lam₁ * mu) := by
  rcases h₁ with ⟨hC₁, hlam₁0, hlam₁1, hf₁, hfs₁, Q₁, hQ₁idem, hQ₁inv, hQ₁cont, hfwdQ₁, hbwdQ₁⟩
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hP₁cont : Continuous (fun x : M₁ ↦ TotalSpace.mk' (E₁ →L[ℝ] E₁) x (P₁ x)) :=
    (eq_of_isAnosovSplitting hC₁pos.le hlam₁0 hlam₁1 hlam₁0 hlam₁1 hf₁ hfs₁ P₁ Q₁ hQ₁idem hQ₁inv
      hfwd₁ hbwd₁ hfwdQ₁ hbwdQ₁) ▸ hQ₁cont
  let Q : ∀ x : M₁, TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x :=
    fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I₁ x) - P₁ x
  have hPsub : ∀ (x : M₁) (z : TangentSpace I₁ x), P₁ x (Q x z) = 0 := fun x z ↦ by
    change P₁ x (z - P₁ x z) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hP₁idem x, sub_self]
  have hmax1 : 1 ≤ max C₁ C₂ := le_trans hC₂ (le_max_right C₁ C₂)
  have hCpos : 0 < C₁ * max C₁ C₂ := mul_pos hC₁pos (lt_of_lt_of_le zero_lt_one hmax1)
  have hmupos : 0 < mu := lt_of_lt_of_le zero_lt_one hmu
  have hlampos : 0 < lam₁ * mu := mul_pos hlam₁0 hmupos
  refine prodCongr_isPartiallyHyperbolicWith_aux I₁ I₂ hf₁ hfs₁ hf₂ hfs₂ Q
    (fun x ↦ by ext v; simp [Q, DFunLike.congr_fun (hP₁idem x) v])
    (fun x ↦ by ext v; simp [Q, DFunLike.congr_fun (hP₁inv x) v])
    (continuous_sub_proj hP₁cont) hCpos hlampos hprod (fun p ↦ ?_) (fun p ↦ ?_)
    (fun x n u₁ hu₁ hu₁1 ↦ ?_) (fun x y n u₁ v₁ v₂ hu₁ hu₁1 hv₁ hv_sq ↦ ?_)
  · refine prodProj_range_ne_bot I₁ I₂ Q p ?_
    obtain ⟨u₁, hu₁_ker, hu₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hker₁ p.1)
    have hu₁0 : P₁ p.1 u₁ = 0 := LinearMap.mem_ker.mp hu₁_ker
    exact ⟨u₁, by simp [Q, hu₁0], hu₁_ne⟩
  · rw [Submodule.ne_bot_iff]
    rcases hrange₁ with hE₂ | hrangeP₁
    · obtain ⟨v₂, hv₂_ne⟩ := exists_ne (0 : E₂)
      let w := (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm
        (0, (v₂ : TangentSpace I₂ p.2))
      have hw_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p) w =
          (0, (v₂ : TangentSpace I₂ p.2)) := ContinuousLinearEquiv.apply_symm_apply _ _
      refine ⟨w, (mem_ker_prodProj_iff I₁ I₂ Q p w).mpr (by rw [hw_eq]; simp), fun h0 ↦ hv₂_ne ?_⟩
      have h2 := congrArg (fun z ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p z).2) h0
      rw [hw_eq, map_zero] at h2; exact h2
    · obtain ⟨v₁, hv₁_range, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hrangeP₁ p.1)
      obtain ⟨z, rfl⟩ := hv₁_range
      let w := (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (P₁ p.1 z, 0)
      have hw_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p) w =
          (P₁ p.1 z, 0) := ContinuousLinearEquiv.apply_symm_apply _ _
      refine ⟨w, (mem_ker_prodProj_iff I₁ I₂ Q p w).mpr (by
        rw [hw_eq]; change P₁ p.1 z - (P₁ p.1).comp (P₁ p.1) z = 0
        rw [hP₁idem p.1, sub_self]), fun h0 ↦ hv₁_ne ?_⟩
      have h1 := congrArg (fun z' ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p z').1) h0
      rw [hw_eq, map_zero] at h1; exact h1
  · obtain ⟨z, rfl⟩ := hu₁
    change ‖(Q x) z‖ = 1 at hu₁1
    have hb := hbwd₁ x n (Q x z); rw [hPsub x z, sub_zero, hu₁1, mul_one] at hb
    have hlam_pow : lam₁ ^ n ≤ (lam₁ * mu) ^ n := by
      rw [mul_pow]; exact le_mul_of_one_le_right (pow_nonneg hlam₁0.le n) (one_le_pow₀ hmu)
    exact hb.trans (mul_le_mul (le_mul_of_one_le_right hC₁pos.le hmax1) hlam_pow
      (pow_nonneg hlam₁0.le n) hCpos.le)
  · obtain ⟨z, rfl⟩ := hu₁; change ‖(Q x) z‖ = 1 at hu₁1
    have hPv₁ : P₁ x v₁ = v₁ := (sub_eq_zero.mp (LinearMap.mem_ker.mp hv₁)).symm
    let w₁ := mfderiv I₁ I₁ (f₁^[n]) x (Q x z)
    have hPw₁ : P₁ (f₁^[n] x) w₁ = 0 := by
      have hcomm := DFunLike.congr_fun (mfderiv_iterate_comp_proj hf₁ hP₁inv n x) (Q x z)
      simp only [ContinuousLinearMap.comp_apply, hPsub x z, map_zero] at hcomm; exact hcomm.symm
    have hden_ge : 1 ≤ C₁ * lam₁ ^ n * ‖w₁‖ := by
      have hb := hbwd₁ (f₁^[n] x) n w₁
      have hinv : ‖mfderiv I₁ I₁ (f₁.symm^[n]) (f₁^[n] x) w₁‖ = ‖Q x z‖ :=
        norm_tangentSpace_congr (homeomorph_symm_iterate_apply_iterate f₁ n x) _ _
          (DFunLike.congr_fun (mfderiv_symm_iterate_comp_mfderiv_iterate hf₁ hfs₁ n x) (Q x z))
      rwa [hPw₁, sub_zero, hinv, hu₁1] at hb
    let M := max C₁ C₂ * mu ^ n
    have hb1 : ‖mfderiv I₁ I₁ (f₁^[n]) x v₁‖ ≤ M * ‖v₁‖ := by
      have hf1 := hfwd₁ x n v₁; rw [hPv₁] at hf1
      exact hf1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C₁ C₂)
        (pow_le_pow_left₀ hlam₁0.le hlam_le n) (pow_nonneg hlam₁0.le n)
        (le_trans zero_le_one hmax1)) (norm_nonneg v₁))
    have hb2 : ‖mfderiv I₂ I₂ (f₂^[n]) y v₂‖ ≤ M * ‖v₂‖ :=
      (hf₂_bound y n v₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hmupos.le n))
        (norm_nonneg v₂))
    have hM_le : M ≤ C₁ * max C₁ C₂ * (lam₁ * mu) ^ n * ‖w₁‖ :=
      (le_mul_of_one_le_right (by positivity) hden_ge).trans_eq (by dsimp [M]; rw [mul_pow]; ring)
    exact (norm_sq_add_le_of_mul_le (norm_nonneg _) (norm_nonneg _) hb1 hb2 hv_sq).trans
      (pow_le_pow_left₀ (by positivity) hM_le 2)

/-- Product of a partially hyperbolic diffeomorphism `f₁` and a `C¹` diffeomorphism `f₂`
dominated by `f₁`'s unstable expansion (`1 ≤ C₂`, `1 ≤ mu`, `lam₁ * mu < 1`, and
`‖Df₂^n v₂‖ ≤ C₂ * mu ^ n * ‖v₂‖`), equipped with the product Riemannian metric, is partially
hyperbolic with constant `max C₁ (C₁ * C₂)` and rate `lam₁ * mu`. -/
theorem IsPartiallyHyperbolicWith.prodCongr
    {f₁ : M₁ ≃ₜ M₁} {C₁ lam₁ : ℝ} (h₁ : IsPartiallyHyperbolicWith I₁ f₁ C₁ lam₁)
    {f₂ : M₂ ≃ₜ M₂} (hf₂ : ContMDiff I₂ I₂ 1 f₂) (hfs₂ : ContMDiff I₂ I₂ 1 f₂.symm)
    {C₂ mu : ℝ} (hC₂ : 1 ≤ C₂) (hmu : 1 ≤ mu) (hprod : lam₁ * mu < 1)
    (hf₂_bound : ∀ (y : M₂) (n : ℕ) (v₂ : TangentSpace I₂ y),
      ‖mfderiv I₂ I₂ (f₂^[n]) y v₂‖ ≤ C₂ * mu ^ n * ‖v₂‖) :
    IsPartiallyHyperbolicWith (I₁.prod I₂) (f₁.prodCongr f₂)
      (max C₁ (C₁ * C₂)) (lam₁ * mu) := by
  rcases h₁ with ⟨hC₁, hlam₁0, _, hf₁, hfs₁, P₁, hP₁idem, hP₁inv, hP₁cont, hP₁ne, hest₁⟩
  have hCpos : 0 < max C₁ (C₁ * C₂) := lt_of_lt_of_le hC₁ (le_max_left C₁ (C₁ * C₂))
  have hmupos : 0 < mu := lt_of_lt_of_le zero_lt_one hmu
  have hlampos : 0 < lam₁ * mu := mul_pos hlam₁0 hmupos
  have hmu_pow : ∀ n : ℕ, lam₁ ^ n ≤ (lam₁ * mu) ^ n := fun n ↦ by
    rw [mul_pow]; exact le_mul_of_one_le_right (pow_nonneg hlam₁0.le n) (one_le_pow₀ hmu)
  refine prodCongr_isPartiallyHyperbolicWith_aux I₁ I₂ hf₁ hfs₁ hf₂ hfs₂ P₁ hP₁idem hP₁inv hP₁cont
    hCpos hlampos hprod (fun p ↦ ?_) (fun p ↦ ?_) (fun x n u₁ hu₁ hu₁1 ↦ ?_)
    (fun x y n u₁ v₁ v₂ hu₁ hu₁1 hv₁ hv_sq ↦ ?_)
  · refine prodProj_range_ne_bot I₁ I₂ P₁ p ?_
    obtain ⟨u₁, hu₁_range, hu₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP₁ne p.1).1
    obtain ⟨z, rfl⟩ := hu₁_range
    exact ⟨P₁ p.1 z, DFunLike.congr_fun (hP₁idem p.1) z, hu₁_ne⟩
  · rw [Submodule.ne_bot_iff]
    obtain ⟨v₁, hv₁_ker, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hP₁ne p.1).2
    let w := (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (v₁, 0)
    have hw_eq : (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) p) w = (v₁, 0) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    refine ⟨w, (mem_ker_prodProj_iff I₁ I₂ P₁ p w).mpr
      (by rw [hw_eq]; dsimp; exact LinearMap.mem_ker.mp hv₁_ker), fun h0 ↦ hv₁_ne ?_⟩
    have h1 := congrArg (fun z ↦ (TauCeti.Manifold.tangentSpaceProdEquiv p z).1) h0
    rw [hw_eq, map_zero] at h1; exact h1
  · have hb := norm_mfderiv_symm_iterate_le_of_isPartiallyHyperbolicWith hP₁ne hest₁ hu₁ (n := n)
    rw [hu₁1, mul_one] at hb
    exact hb.trans (mul_le_mul (le_max_left C₁ (C₁ * C₂)) (hmu_pow n)
      (pow_nonneg hlam₁0.le n) hCpos.le)
  · let w₁ := mfderiv I₁ I₁ (f₁^[n]) x u₁
    let M := max C₁ (C₁ * C₂) * (lam₁ * mu) ^ n * ‖w₁‖
    have hb1 : ‖mfderiv I₁ I₁ (f₁^[n]) x v₁‖ ≤ M * ‖v₁‖ := by
      have hsc := norm_mfderiv_iterate_le_of_isPartiallyHyperbolicWith hf₁ hfs₁ hest₁ hu₁ hv₁
        (n := n)
      rw [hu₁1, mul_one] at hsc
      exact hsc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left C₁ (C₁ * C₂)) (hmu_pow n) (pow_nonneg hlam₁0.le n) hCpos.le)
        (norm_nonneg w₁)) (norm_nonneg v₁))
    have hb2 : ‖mfderiv I₂ I₂ (f₂^[n]) y v₂‖ ≤ M * ‖v₂‖ := by
      have hexp := norm_le_norm_mfderiv_iterate_of_isPartiallyHyperbolicWith
        hf₁ hfs₁ hP₁inv hP₁ne hest₁ hu₁ (n := n)
      rw [hu₁1] at hexp
      have hmul : C₂ * mu ^ n ≤ M :=
        ((le_mul_of_one_le_right (by positivity) hexp).trans_eq
          (by rw [mul_pow]; ring)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C₁ (C₁ * C₂)) (pow_nonneg hlampos.le n))
          (norm_nonneg w₁))
      exact (hf₂_bound y n v₂).trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg v₂))
    exact norm_sq_add_le_of_mul_le (norm_nonneg _) (norm_nonneg _) hb1 hb2 hv_sq

end ProdCongrTheorems

end ProdCongr

end AnosovAndProducts

section Witnesses

section ReflCounterexample

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty `C¹` Riemannian manifold, `Homeomorph.refl M` cannot satisfy
`Dynamics.IsPartiallyHyperbolicWith` for any constants `(C, lam)`. -/
theorem not_isPartiallyHyperbolicWith_refl (C lam : ℝ) :
    ¬ IsPartiallyHyperbolicWith I (Homeomorph.refl M) C lam := by
  rintro ⟨_, hlam0, hlam1, -, -, P, -, -, -, hPne, hest⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨vu, hvu_mem, hvu_norm⟩ := exists_unit_mem_of_ne_bot (hPne x).1
  obtain ⟨v, hv_mem, hv_norm⟩ := exists_unit_mem_of_ne_bot (hPne x).2
  have hbound : ∀ n : ℕ, 1 ≤ C * lam ^ n := fun n ↦ by
    have hmf := (hest x n vu v hvu_mem hvu_norm hv_mem hv_norm).2
    rwa [show ((Homeomorph.refl M).symm^[n] : M → M) = id from funext fun y ↦ by simp,
      mfderiv_id, ContinuousLinearMap.id_apply, hvu_norm] at hmf
  have htend : Tendsto (fun n : ℕ ↦ C * lam ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
  linarith [hbound n]

/-- On any nonempty `C¹` Riemannian manifold, `Homeomorph.refl M` is not partially hyperbolic. -/
theorem not_isPartiallyHyperbolic_refl : ¬ IsPartiallyHyperbolic I (Homeomorph.refl M) := by
  rintro ⟨C, lam, h⟩; exact not_isPartiallyHyperbolicWith_refl I C lam h

end ReflCounterexample

section ArnoldCatProduct

open Matrix TauCeti.Manifold UnitAddTorus
open scoped FlatTorus TauCeti

private lemma not_isAnosovDiffeo_of_norm_symm_iterate_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M ≃ₜ M} (p : M) (w : TangentSpace I p) (hw : ‖w‖ = 1)
    (hiso : ∀ n : ℕ, ‖mfderiv I I (f.symm^[n]) p w‖ = 1) :
    ¬ IsAnosovDiffeo I f := by
  rintro ⟨C, lam, hC, hlam0, hlam1, hf, hfs, P, -, hPinv, -, hfwd, hbwd⟩
  have htend2 : Tendsto (fun n : ℕ ↦ C * lam ^ n * (1 + C * lam ^ n * ‖w - P p w‖))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C).mul
      (tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul
        C).mul_const ‖w - P p w‖))
  have hle : ‖P p w‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend2 fun n ↦ by
    let z := mfderiv I I (f.symm^[n]) p w
    have hcomm : mfderiv I I (f.symm^[n]) p (P p w) = P (f.symm^[n] p) z :=
      DFunLike.congr_fun (mfderiv_symm_iterate_comp_proj hf hfs hPinv n p) w
    have hinv : ‖mfderiv I I (f^[n]) (f.symm^[n] p) (P (f.symm^[n] p) z)‖ = ‖P p w‖ := by
      rw [← hcomm]
      exact norm_tangentSpace_congr (homeomorph_iterate_apply_symm_iterate f n p) _ _
        (DFunLike.congr_fun (mfderiv_iterate_comp_mfderiv_symm_iterate hf hfs n p) (P p w))
    have h1 : ‖P p w‖ ≤ C * lam ^ n * ‖P (f.symm^[n] p) z‖ := by
      have hf1 := hfwd (f.symm^[n] p) n z; rwa [hinv] at hf1
    have h2 : ‖P (f.symm^[n] p) z‖ ≤ 1 + C * lam ^ n * ‖w - P p w‖ := by
      rw [← hcomm, show mfderiv I I (f.symm^[n]) p (P p w) =
        z - mfderiv I I (f.symm^[n]) p (w - P p w) by simp [z, map_sub]]
      exact (norm_sub_le _ _).trans (add_le_add (hiso n).le (hbwd p n w))
    exact h1.trans (mul_le_mul_of_nonneg_left h2
      (mul_nonneg (by positivity) (pow_nonneg hlam0.le n)))
  have hPw0 : P p w = 0 := norm_le_zero_iff.mp hle
  have htend : Tendsto (fun n : ℕ ↦ C * lam ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
  have hb := hbwd p n w; rw [hPw0, sub_zero, hw, mul_one, hiso n] at hb; linarith

private def catMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else 1

private def catInvMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then -1 else 2)

private def catGL : GL (Fin 2) ℤ :=
  ⟨catMat, catInvMat,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

private noncomputable def arnoldCatMap : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) where
  toFun z := catGL • z
  invFun z := catGL⁻¹ • z
  left_inv z := by dsimp; rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv z := by dsimp; rw [← mul_smul, mul_inv_cancel, one_smul]
  continuous_toFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL |>.continuous
  continuous_invFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL⁻¹ |>.continuous

private lemma arnoldCatMap_iterate_eq (g : GL (Fin 2) ℤ) (n : ℕ) (z : UnitAddTorus (Fin 2)) :
    ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) z = (g ^ n) • z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']

private lemma trivializationAt_torus_apply (x₀ x : UnitAddTorus (Fin 2))
    (hx : x ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).source)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    (trivializationAt (Fin 2 → ℝ)
      (fun z : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z) x₀).continuousLinearMapAt
      ℝ x v = (v : Fin 2 → ℝ) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I₂) (x₀ := x₀) (x := x) hx]
  have hmf_eq : mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    ext v'; funext i
    have hmd : MDifferentiableAt I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x :=
      ((contMDiffOn_extChartAt (I := I₂) (x := x₀)).mdifferentiableOn one_ne_zero x
        hx).mdifferentiableAt ((chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds hx)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasMFDerivAt.comp x hmd.hasMFDerivAt
    have hcomp_i : ((mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x) v') i =
        mfderiv I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i)) x v' :=
      (congrArg (· v') hproj.mfderiv).symm
    rw [hcomp_i]
    have hxi : x i ∈ (chartAt ℝ (x₀ i)).source := hx i (Set.mem_univ i)
    have hchart : mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) = ContinuousLinearMap.id ℝ ℝ :=
      AddCircle.mfderiv_of_coe_apply
        (fun _ hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x₀ i)) hy) hxi
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i)
        (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← hchart]
      exact (((contMDiffOn_extChartAt (I := 𝓘(ℝ)) (x := x₀ i)).mdifferentiableOn one_ne_zero
        (x i) hxi).mdifferentiableAt
        ((chartAt ℝ (x₀ i)).open_source.mem_nhds hxi)).hasMFDerivAt
    have h2 : HasMFDerivAt I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ z i) x
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      TauCeti.hasMFDerivAt_apply (M := fun _ : Fin 2 ↦ AddCircle (1 : ℝ))
        (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) i x
    change mfderiv I₂ 𝓘(ℝ) (chartAt ℝ (x₀ i) ∘ fun z : UnitAddTorus (Fin 2) ↦ z i) x v' =
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v' i
    rw [((h1.comp x h2).congr_mfderiv (ContinuousLinearMap.id_comp _)).mfderiv]; rfl
  rw [hmf_eq]; rfl

private noncomputable def catPhi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def catLam : ℝ := (3 - Real.sqrt 5) / 2

private noncomputable def catDenom : ℝ := 1 + catPhi ^ 2

private noncomputable def catVecS : Fin 2 → ℝ := ![1, -catPhi]

private noncomputable def catVecU : Fin 2 → ℝ := ![catPhi, 1]

private lemma catLam_mem_Ioo : 0 < catLam ∧ catLam < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  dsimp [catLam]; constructor <;> nlinarith

private lemma catPhi_sq : catPhi ^ 2 = catPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [catPhi]; nlinarith [hsq]

private lemma catLam_eq : catLam = 2 - catPhi := by dsimp [catLam, catPhi]; ring

private lemma catDenom_pos : 0 < catDenom := by dsimp [catDenom]; positivity

private noncomputable def catProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ((v 0 - catPhi * v 1) / catDenom) • catVecS
      map_add' := fun v w ↦ by ext i; dsimp [catVecS]; ring
      map_smul' := fun c v ↦ by ext i; dsimp [catVecS]; ring }

private lemma catProj_apply (v : Fin 2 → ℝ) :
    catProj v = ((v 0 - catPhi * v 1) / catDenom) • catVecS := rfl

private lemma catProj_comp_self : catProj.comp catProj = catProj := by
  ext v i; change catProj (catProj v) i = catProj v i
  rw [catProj_apply, catProj_apply]; dsimp [catVecS]
  fin_cases i <;> (dsimp; field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring)

private noncomputable def catMatR : Matrix (Fin 2) (Fin 2) ℝ := catMat.map ((↑) : ℤ → ℝ)

private noncomputable def catInvMatR : Matrix (Fin 2) (Fin 2) ℝ := catInvMat.map ((↑) : ℤ → ℝ)

private lemma catMatR_mulVec_catVecS : catMatR *ᵥ catVecS = catLam • catVecS := by
  ext i; dsimp [catMatR, catMat, catVecS, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_two, catLam_eq]
  fin_cases i <;> dsimp <;> [ring; (ring_nf; rw [catPhi_sq]; ring)]

private lemma catInvMatR_mulVec_catVecU : catInvMatR *ᵥ catVecU = catLam • catVecU := by
  ext i; dsimp [catInvMatR, catInvMat, catVecU, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_two, catLam_eq]
  fin_cases i <;> dsimp <;> [(ring_nf; rw [catPhi_sq]; ring); ring]

private lemma sub_catProj_eq (v : Fin 2 → ℝ) :
    v - catProj v = ((catPhi * v 0 + v 1) / catDenom) • catVecU := by
  ext i; change v i - catProj v i = _
  rw [catProj_apply]; dsimp [catVecS, catVecU]
  fin_cases i <;> (dsimp; field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring)

private lemma catProj_mulVec_catMatR (v : Fin 2 → ℝ) :
    catProj (catMatR *ᵥ v) = catLam • catProj v := by
  ext i
  have hnum : (catMatR *ᵥ v) 0 - catPhi * (catMatR *ᵥ v) 1 = catLam * (v 0 - catPhi * v 1) := by
    dsimp [catMatR, catMat, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, catLam_eq]; dsimp; ring_nf; rw [catPhi_sq]; ring
  rw [catProj_apply, catProj_apply, hnum]; dsimp [catVecS]; fin_cases i <;> (dsimp; ring)

private lemma matR_pow_mulVec_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ} {u : Fin 2 → ℝ}
    (hu : A *ᵥ u = μ • u) (n : ℕ) : (A ^ n) *ᵥ u = (μ ^ n) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu, smul_smul, ← pow_succ]

private lemma gl_pow_map (g : GL (Fin 2) ℤ) (n : ℕ) :
    ((g ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) =
      (((g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) ^ n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, show ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (A * B).map ((↑) : ℤ → ℝ) = A.map ((↑) : ℤ → ℝ) * B.map ((↑) : ℤ → ℝ) from
      fun A B ↦ by ext i j; simp [Matrix.mul_apply, Int.cast_mul], ih, ← pow_succ]

private noncomputable def catProjBundle (x : UnitAddTorus (Fin 2)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x →L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x := catProj

private abbrev catTsVec (y : UnitAddTorus (Fin 2)) (w : Fin 2 → ℝ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) y := w

private lemma continuous_catProjBundle :
    Continuous (fun x : UnitAddTorus (Fin 2) ↦
      TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x (catProjBundle x)) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [continuous_iff_continuousAt]; intro x₀; rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, (continuousAt_const (y := catProj)).congr ?_⟩
  filter_upwards [(chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds
    (mem_chart_source (ModelPi fun _ : Fin 2 ↦ ℝ) x₀)] with x hx
  have hbase : x ∈ (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).baseSet := hx
  ext v i; rw [ContinuousLinearMap.inCoordinates_eq hbase hbase]
  let J := (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).continuousLinearEquivAt ℝ x hbase
  have hJ_apply : ∀ w : TangentSpace I₂ x, J w = (w : Fin 2 → ℝ) := fun w ↦
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
      (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀) hbase) w).trans
      (trivializationAt_torus_apply x₀ x hx w)
  have hJ_symm : ∀ w : Fin 2 → ℝ, J.symm w = catTsVec x w := fun w ↦ by
    apply J.injective; rw [J.apply_symm_apply, hJ_apply]
  change catProj v i = (J (catProjBundle x (J.symm v))) i
  rw [hJ_symm, show catProjBundle x (catTsVec x v) = catTsVec x (catProj v) from rfl, hJ_apply]

private lemma norm_flatTorus_smul {x y : UnitAddTorus (Fin 2)} {a : ℝ} (ha : 0 ≤ a)
    (w : Fin 2 → ℝ) : ‖catTsVec y (a • w)‖ = a * ‖catTsVec x w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _)),
    UnitAddTorus.norm_sq_flatTorus, mul_pow, UnitAddTorus.norm_sq_flatTorus, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [catTsVec]; ring

private lemma arnoldCatMap_gl_pow_norm_le (g : GL (Fin 2) ℤ) (x : UnitAddTorus (Fin 2))
    (n : ℕ) (u : Fin 2 → ℝ)
    (hu : ((g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) *ᵥ u = catLam • u) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x u‖ ≤
      1 * catLam ^ n * ‖catTsVec x u‖ := by
  have hmf : mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x u =
      catTsVec (((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x) (catLam ^ n • u) := by
    rw [funext (arnoldCatMap_iterate_eq g n),
      AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (g ^ n) x u,
      gl_pow_map g n, matR_pow_mulVec_of_mulVec hu n]
  rw [hmf, norm_flatTorus_smul (x := x) (pow_nonneg catLam_mem_Ioo.1.le n) u, one_mul]

private lemma arnoldCatMap_inv (x : UnitAddTorus (Fin 2)) :
    (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) arnoldCatMap x).comp (catProjBundle x) =
      (catProjBundle (arnoldCatMap x)).comp
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) arnoldCatMap x) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  ext v; let v' : Fin 2 → ℝ := v
  change mfderiv I₂ I₂ (fun y ↦ catGL • y) x (catProj v') =
    catProj (mfderiv I₂ I₂ (fun y ↦ catGL • y) x v')
  rw [AddCircle.mfderiv_generalLinearGroup_smul_apply 1 catGL x (catProj v'),
    AddCircle.mfderiv_generalLinearGroup_smul_apply 1 catGL x v']
  change catMatR *ᵥ catProj v' = catProj (catMatR *ᵥ v')
  rw [catProj_apply v', Matrix.mulVec_smul, catMatR_mulVec_catVecS, smul_comm]
  exact (catProj_mulVec_catMatR v').symm

private lemma arnoldCatMap_fwd (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap^[n]) x (catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖catProjBundle x v‖ := by
  let v₀ : Fin 2 → ℝ := v
  exact arnoldCatMap_gl_pow_norm_le catGL x n (catProj v₀) (by
    change catMatR *ᵥ catProj v₀ = catLam • catProj v₀
    rw [catProj_apply v₀, Matrix.mulVec_smul, catMatR_mulVec_catVecS, smul_comm])

private lemma arnoldCatMap_bwd (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap.symm^[n]) x
        (v - catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖v - catProjBundle x v‖ := by
  let v₀ : Fin 2 → ℝ := v
  exact arnoldCatMap_gl_pow_norm_le catGL⁻¹ x n (v₀ - catProj v₀) (by
    change catInvMatR *ᵥ (v₀ - catProj v₀) = catLam • (v₀ - catProj v₀)
    rw [sub_catProj_eq v₀, Matrix.mulVec_smul, catInvMatR_mulVec_catVecU, smul_comm])

private lemma isAnosovDiffeoWith_arnoldCatMap :
    IsAnosovDiffeoWith (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) arnoldCatMap 1 catLam :=
  ⟨le_rfl, catLam_mem_Ioo.1, catLam_mem_Ioo.2,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL⁻¹,
    catProjBundle, fun _ ↦ catProj_comp_self, arnoldCatMap_inv, continuous_catProjBundle,
    arnoldCatMap_fwd, arnoldCatMap_bwd⟩

/-- `[Nontrivial]` separation witness: there exists a compact connected smooth Riemannian manifold
with nontrivial tangent space carrying a diffeomorphism that is partially hyperbolic and not
Anosov (`arnoldCatMap.prodCongr (Homeomorph.refl _)` on
`UnitAddTorus (Fin 2) × TauCeti.WithMetric (flatAddCircleMetric 1)`). -/
theorem exists_nontrivial_isPartiallyHyperbolic_not_isAnosovDiffeo :
    ∃ (E : Type) (instNormE : NormedAddCommGroup E) (instSpaceE : NormedSpace ℝ E)
      (H : Type) (instTopH : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
      (M : Type) (instTopM : TopologicalSpace M) (instChartM : ChartedSpace H M)
      (instManM : IsManifold I 1 M)
      (instR : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (f : M ≃ₜ M),
      CompactSpace M ∧ ConnectedSpace M ∧ IsManifold I ∞ M ∧
        Nonempty M ∧ Nontrivial M ∧ Nontrivial E ∧
        @IsPartiallyHyperbolic E instNormE instSpaceE H instTopH I M instTopM instChartM instManM
          instR f ∧
        ¬ @IsAnosovDiffeo E instNormE instSpaceE H instTopH I M instTopM instChartM instManM
          instR f := by
  let I₁ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let M := UnitAddTorus (Fin 2) × TauCeti.WithMetric (flatAddCircleMetric (1 : ℝ))
  let f : M ≃ₜ M := arnoldCatMap.prodCongr (Homeomorph.refl _)
  have hnt : Nontrivial M := ⟨⟨(0, TauCeti.WithMetric.toWithMetric (flatAddCircleMetric 1) 0),
    (0, TauCeti.WithMetric.toWithMetric (flatAddCircleMetric 1)
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ))), fun h ↦ by
      have h2 : ((0 : AddCircle (1 : ℝ))) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
        congrArg (fun z : M ↦ z.2.ofWithMetric) h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
        ((QuotientAddGroup.eq_zero_iff _).mp h2.symm)
      rw [zsmul_eq_mul, mul_one] at hk
      have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
      omega⟩⟩
  have hker₁ : ∀ x : UnitAddTorus (Fin 2), LinearMap.ker (catProjBundle x).toLinearMap ≠ ⊥ :=
    fun x ↦ (Submodule.ne_bot_iff _).mpr ⟨catTsVec x catVecU, by
      rw [LinearMap.mem_ker]; change catProj catVecU = 0
      ext i; rw [catProj_apply]; dsimp [catVecU]; fin_cases i <;> (dsimp; ring),
      fun h0 ↦ one_ne_zero (congrFun h0 1)⟩
  have hf₂_bound : ∀ (y : TauCeti.WithMetric (flatAddCircleMetric (1 : ℝ))) (n : ℕ)
      (v₂ : TangentSpace 𝓘(ℝ) y),
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) ((Homeomorph.refl _)^[n]) y v₂‖ ≤ 1 * (1 : ℝ) ^ n * ‖v₂‖ :=
    fun y n v₂ ↦ by rw [show ((Homeomorph.refl _)^[n] : _ → _) = id from
      funext fun z ↦ by simp, mfderiv_id]; simp
  have hph : IsPartiallyHyperbolic (I₁.prod 𝓘(ℝ)) f :=
    ⟨1 * max 1 1, catLam * 1,
      isAnosovDiffeoWith_arnoldCatMap.prodCongr_isPartiallyHyperbolicWith
        (fun _ ↦ catProj_comp_self) arnoldCatMap_inv arnoldCatMap_fwd arnoldCatMap_bwd
        hker₁ contMDiff_id contMDiff_id le_rfl catLam_mem_Ioo.2.le le_rfl
        (by simpa using catLam_mem_Ioo.2) hf₂_bound (Or.inl inferInstance)⟩
  have hnot_anosov : ¬ IsAnosovDiffeo (I₁.prod 𝓘(ℝ)) f := by
    let p : M := (0, TauCeti.WithMetric.toWithMetric (flatAddCircleMetric (1 : ℝ)) 0)
    let v₂ : TangentSpace 𝓘(ℝ) p.2 := (1 : ℝ)
    let w : TangentSpace (I₁.prod 𝓘(ℝ)) p :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := 𝓘(ℝ)) p).symm (0, v₂)
    have hv₂_norm : ‖v₂‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        TauCeti.WithMetric.inner_def, flatAddCircleMetric_inner,
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; exact mul_one 1
    have hw_norm : ‖w‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_prod_eq_sq_add_sq]
      dsimp [w]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [hv₂_norm]
    refine not_isAnosovDiffeo_of_norm_symm_iterate_eq_one p w hw_norm fun n ↦ ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      show (f.symm^[n]) = ((arnoldCatMap.symm.prodCongr (Homeomorph.refl _))^[n]) from rfl,
      norm_sq_mfderiv_prodCongr_iterate I₁ 𝓘(ℝ)
        ((AddCircle.instContMDiffConstSMulGeneralLinearGroup
          (p := 1) (n := 1)).contMDiff_const_smul catGL⁻¹) contMDiff_id n p w]
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, map_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [show ((Homeomorph.refl _)^[n] : _ → _) = id from funext fun z ↦ by simp,
      mfderiv_id, ContinuousLinearMap.id_apply, hv₂_norm, one_pow]
  exact ⟨(Fin 2 → ℝ) × ℝ, inferInstance, inferInstance, ModelProd (ModelPi fun _ : Fin 2 ↦ ℝ) ℝ,
    inferInstance, I₁.prod 𝓘(ℝ), M, inferInstance, inferInstance, inferInstance, inferInstance, f,
    inferInstance, inferInstance, inferInstance, inferInstance, hnt, inferInstance, hph,
    hnot_anosov⟩

end ArnoldCatProduct

end Witnesses

end Dynamics
