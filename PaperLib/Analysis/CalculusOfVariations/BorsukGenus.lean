/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Borsuk Odd-Map Theorem and Krasnoselskii Genus

This module proves the Borsuk odd-map theorem on bounded symmetric open neighborhoods of the origin
in finite-dimensional real normed spaces (standard Lean axioms, without external axioms) and
develops the
Krasnoselskii genus on arbitrary real normed spaces.

## Main declarations

- `PaperLib.Analysis.CalculusOfVariations.IsSymmetric`,
  `PaperLib.Analysis.CalculusOfVariations.HasOddNonzeroMap`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus`: symmetric sets, continuous odd
  nonvanishing maps into `Fin k → ℝ`, and the Krasnoselskii genus in `ℕ∞`.
- `PaperLib.Analysis.CalculusOfVariations.borsuk_no_odd_map_frontier_of_finrank_lt`: every
  continuous odd map from the frontier of a bounded symmetric open neighborhood of `0` in a
  finite-dimensional real normed space `V` into `Fin n → ℝ` with `n < Module.finrank ℝ V` vanishes
  on `frontier U`.
- `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_empty`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_eq_top_of_zero_mem`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_le_natCast_iff`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_mono`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_le_image`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_union_le`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_le_add_diff`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_lt_top_of_isCompact`,
  `PaperLib.Analysis.CalculusOfVariations.exists_isOpen_superset_krasnoselskiiGenus_eq`,
  `PaperLib.Analysis.CalculusOfVariations.exists_infDist_lt_krasnoselskiiGenus_eq`,
  `PaperLib.Analysis.CalculusOfVariations.finrank_le_krasnoselskiiGenus_frontier`,
  `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus_sphere`: genus properties,
  neighborhood stability, dimension lower bound, and exact sphere genus.
- `PaperLib.Analysis.CalculusOfVariations.exists_isSymmetric_and_not_isSymmetric`,
  `PaperLib.Analysis.CalculusOfVariations.exists_hasOddNonzeroMap_and_not_hasOddNonzeroMap`:
  non-vacuity and non-tautology witnesses.

## References

* M. Struwe, *Variational Methods*, Springer, 1996.
* N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory*, Cambridge University
  Press, 1993.
* T. Bartsch, *Topological Methods for Variational Problems with Symmetries*, Springer, 1993.
* Piero Deidda, Martin Burger, Mario Putti, Francesco Tudisco, *The graph $\infty$-Laplacian
  eigenvalue problem*, arXiv:2410.19666 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Filter Metric Module Set Topology

namespace PaperLib.Analysis.CalculusOfVariations

open TauCeti

/-! ### Symmetric sets and odd nonvanishing maps -/

section SymmetricAndOddMaps

/-- A subset `A` of a type with negation is *symmetric* if `x ∈ A` implies `-x ∈ A`. -/
@[expose]
def IsSymmetric {E : Type*} [Neg E] (A : Set E) : Prop := ∀ x ∈ A, -x ∈ A

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.IsSymmetric`. -/
theorem isSymmetric_def {E : Type*} [Neg E] (A : Set E) :
    IsSymmetric A = (∀ x ∈ A, -x ∈ A) := rfl

/-- Characterization of `PaperLib.Analysis.CalculusOfVariations.IsSymmetric`. -/
@[grind =] theorem isSymmetric_iff {E : Type*} [Neg E] {A : Set E} :
    IsSymmetric A ↔ ∀ x ∈ A, -x ∈ A := Iff.rfl

/-- The empty set is symmetric. -/
theorem isSymmetric_empty {E : Type*} [Neg E] : IsSymmetric (∅ : Set E) := fun _ h ↦ h.elim

/-- The whole space is symmetric. -/
theorem isSymmetric_univ {E : Type*} [Neg E] : IsSymmetric (univ : Set E) :=
  fun _ _ ↦ trivial

/-- The union of two symmetric sets is symmetric. -/
theorem IsSymmetric.union {E : Type*} [Neg E] {A B : Set E} (hA : IsSymmetric A)
    (hB : IsSymmetric B) : IsSymmetric (A ∪ B) :=
  fun _ hx ↦ hx.elim (fun h ↦ Or.inl (hA _ h)) (fun h ↦ Or.inr (hB _ h))

/-- The intersection of two symmetric sets is symmetric. -/
theorem IsSymmetric.inter {E : Type*} [Neg E] {A B : Set E} (hA : IsSymmetric A)
    (hB : IsSymmetric B) : IsSymmetric (A ∩ B) := fun _ hx ↦ ⟨hA _ hx.1, hB _ hx.2⟩

/-- The set difference of two symmetric sets is symmetric under involutive negation. -/
theorem IsSymmetric.sdiff {E : Type*} [InvolutiveNeg E] {A B : Set E} (hA : IsSymmetric A)
    (hB : IsSymmetric B) : IsSymmetric (A \ B) :=
  fun x hx ↦ ⟨hA x hx.1, fun h ↦ hx.2 (by simpa using hB (-x) h)⟩

private lemma IsSymmetric.preimage_neg {E : Type*} [InvolutiveNeg E] {A : Set E}
    (hA : IsSymmetric A) : Neg.neg ⁻¹' A = A :=
  Set.ext fun y ↦ ⟨fun hy ↦ by simpa using hA (-y) hy, fun hy ↦ hA y hy⟩

/-- The closure of a symmetric set is symmetric under continuous involutive negation. -/
theorem IsSymmetric.closure {E : Type*} [TopologicalSpace E] [InvolutiveNeg E]
    [ContinuousNeg E] {A : Set E} (hA : IsSymmetric A) : IsSymmetric (closure A) := fun x hx ↦ by
  have h := (Homeomorph.neg E).preimage_closure A
  rw [show (Homeomorph.neg E) ⁻¹' A = A from hA.preimage_neg] at h
  exact (h.symm ▸ hx : x ∈ (Homeomorph.neg E) ⁻¹' _root_.closure A)

/-- The interior of a symmetric set is symmetric under continuous involutive negation. -/
theorem IsSymmetric.interior {E : Type*} [TopologicalSpace E] [InvolutiveNeg E]
    [ContinuousNeg E] {A : Set E} (hA : IsSymmetric A) : IsSymmetric (interior A) := fun x hx ↦ by
  have h := (Homeomorph.neg E).preimage_interior A
  rw [show (Homeomorph.neg E) ⁻¹' A = A from hA.preimage_neg] at h
  exact (h.symm ▸ hx : x ∈ (Homeomorph.neg E) ⁻¹' _root_.interior A)

/-- The frontier of a symmetric set is symmetric under continuous involutive negation. -/
theorem IsSymmetric.frontier {E : Type*} [TopologicalSpace E] [InvolutiveNeg E]
    [ContinuousNeg E] {A : Set E} (hA : IsSymmetric A) : IsSymmetric (frontier A) :=
  hA.closure.sdiff hA.interior

/-- Every open ball centered at `0` in a seminormed additive group is symmetric. -/
theorem isSymmetric_ball_zero {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    IsSymmetric (ball (0 : E) r) := fun _ hx ↦ by simpa [mem_ball_zero_iff, norm_neg] using hx

/-- Every sphere centered at `0` in a seminormed additive group is symmetric. -/
theorem isSymmetric_sphere_zero {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    IsSymmetric (sphere (0 : E) r) :=
  fun _ hx ↦ by simpa [mem_sphere_zero_iff_norm, norm_neg] using hx

/-- Every metric thickening of a symmetric set in a seminormed additive group is symmetric. -/
theorem IsSymmetric.thickening {E : Type*} [SeminormedAddCommGroup E] {A : Set E}
    (hA : IsSymmetric A) (δ : ℝ) : IsSymmetric (thickening δ A) := fun _ hx ↦
  let ⟨z, hz, hd⟩ := mem_thickening_iff.mp hx
  mem_thickening_iff.mpr ⟨-z, hA z hz, by simpa [dist_neg_neg] using hd⟩

/-- Existence of a continuous odd nonvanishing map `f : E → (Fin k → ℝ)` on a subset `A ⊆ E`. -/
def HasOddNonzeroMap {E : Type*} [TopologicalSpace E] [Neg E] (A : Set E) (k : ℕ) : Prop :=
  ∃ f : E → (Fin k → ℝ), ContinuousOn f A ∧ (∀ x ∈ A, f (-x) = -f x) ∧ ∀ x ∈ A, f x ≠ 0

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.HasOddNonzeroMap`. -/
theorem hasOddNonzeroMap_def {E : Type*} [TopologicalSpace E] [Neg E] (A : Set E) (k : ℕ) :
    HasOddNonzeroMap A k =
      (∃ f : E → (Fin k → ℝ), ContinuousOn f A ∧ (∀ x ∈ A, f (-x) = -f x) ∧ ∀ x ∈ A, f x ≠ 0) := by
  rfl

/-- Characterization of `PaperLib.Analysis.CalculusOfVariations.HasOddNonzeroMap`. -/
@[grind =] theorem hasOddNonzeroMap_iff {E : Type*} [TopologicalSpace E] [Neg E]
    {A : Set E} {k : ℕ} :
    HasOddNonzeroMap A k ↔
      ∃ f : E → (Fin k → ℝ), ContinuousOn f A ∧ (∀ x ∈ A, f (-x) = -f x) ∧ ∀ x ∈ A, f x ≠ 0 := by
  exact Iff.rfl

/-- The empty set admits a continuous odd nonvanishing map into `Fin 0 → ℝ`. -/
theorem hasOddNonzeroMap_empty {E : Type*} [TopologicalSpace E] [Neg E] :
    HasOddNonzeroMap (∅ : Set E) 0 :=
  ⟨fun _ ↦ Fin.elim0, continuousOn_empty _, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- No set containing `0` admits a continuous odd nonvanishing map into `Fin k → ℝ`. -/
theorem not_hasOddNonzeroMap_of_zero_mem {E : Type*} [TopologicalSpace E] [SubNegZeroMonoid E]
    {A : Set E} (h0 : (0 : E) ∈ A) (k : ℕ) : ¬ HasOddNonzeroMap A k := by
  rintro ⟨f, _, hodd, hne⟩
  have hfeq : f 0 = -f 0 := by simpa only [neg_zero] using hodd 0 h0
  refine hne 0 h0 (funext fun i ↦ ?_)
  have hi : f 0 i = -(f 0 i) := congrFun hfeq i
  simp only [Pi.zero_apply]; linarith

/-- Restricting a continuous odd nonvanishing map to a subset preserves `HasOddNonzeroMap`. -/
theorem HasOddNonzeroMap.mono_set {E : Type*} [TopologicalSpace E] [Neg E] {A B : Set E} {k : ℕ}
    (h : HasOddNonzeroMap B k) (hAB : A ⊆ B) : HasOddNonzeroMap A k :=
  let ⟨f, hcont, hodd, hne⟩ := h
  ⟨f, hcont.mono hAB, fun x hx ↦ hodd x (hAB hx), fun x hx ↦ hne x (hAB hx)⟩

/-- Padding with zero coordinates increases the codomain dimension in `HasOddNonzeroMap`. -/
theorem HasOddNonzeroMap.mono_dim {E : Type*} [TopologicalSpace E] [Neg E] {A : Set E} {m n : ℕ}
    (h : HasOddNonzeroMap A m) (hmn : m ≤ n) : HasOddNonzeroMap A n := by
  obtain ⟨f, hcont, hodd, hne⟩ := h
  refine ⟨fun x i ↦ if hi : i.val < m then f x ⟨i.val, hi⟩ else 0,
    continuousOn_pi.mpr fun i ↦ by
      split_ifs with hi
      · exact (continuous_apply ⟨i.val, hi⟩).comp_continuousOn hcont
      · exact continuousOn_const,
    fun x hx ↦ funext fun i ↦ by
      simp only [Pi.neg_apply]; split_ifs with hi
      · exact congrFun (hodd x hx) ⟨i.val, hi⟩
      · simp,
    fun x hx h0 ↦ hne x hx <| funext fun j ↦ by
      simpa [j.isLt] using congrFun h0 ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩⟩

/-- Pulling back a continuous odd nonvanishing map along an odd continuous map. -/
theorem HasOddNonzeroMap.comp_odd {E F : Type*} [TopologicalSpace E] [Neg E] [TopologicalSpace F]
    [Neg F] {A : Set E} {h : E → F} (hh_cont : ContinuousOn h A)
    (hh_odd : ∀ x ∈ A, h (-x) = -h x) {k : ℕ} (hf : HasOddNonzeroMap (h '' A) k) :
    HasOddNonzeroMap A k := by
  obtain ⟨f, hf_cont, hf_odd, hf_ne⟩ := hf
  exact ⟨f ∘ h, hf_cont.comp hh_cont (mapsTo_image h A),
    fun x hx ↦ by
      simp only [Function.comp_apply, hh_odd x hx]; exact hf_odd _ (mem_image_of_mem h hx),
    fun x hx ↦ hf_ne (h x) (mem_image_of_mem h hx)⟩

end SymmetricAndOddMaps

/-! ### Part 1: Borsuk odd-map theorem via smooth odd Sard perturbation and local homology degree -/

section BorsukProofHelpers

private lemma eq_zero_of_neg_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E] {x : E}
    (h : -x = x) : x = 0 :=
  (smul_eq_zero.mp <| calc (2 : ℝ) • x = x + x := two_smul ℝ x
    _ = -x + x := by rw [h]
    _ = 0 := neg_add_cancel x).resolve_left two_ne_zero

/-- Tietze extension of a continuous odd map on a closed symmetric set in a real normed space to a
globally continuous odd map into `Fin n → ℝ`. -/
private theorem exists_continuous_odd_extension {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs_closed : IsClosed s) (hs_symm : IsSymmetric s) {n : ℕ}
    {f : E → (Fin n → ℝ)} (hf_cont : ContinuousOn f s) (hf_odd : ∀ x ∈ s, f (-x) = -f x) :
    ∃ g : E → (Fin n → ℝ), Continuous g ∧ (∀ x, g (-x) = -g x) ∧ Set.EqOn g f s := by
  have hex (i : Fin n) : ∃ g_i : C(E, ℝ), g_i.restrict s =
      ⟨fun x : s ↦ f x.val i, ((continuous_apply i).comp_continuousOn hf_cont).domRestrict⟩ :=
    ContinuousMap.exists_restrict_eq hs_closed _
  choose g_coord hg_coord using hex
  let g₀ : E → (Fin n → ℝ) := fun x i ↦ g_coord i x
  have hg₀_cont : Continuous g₀ := continuous_pi fun i ↦ (g_coord i).continuous
  refine ⟨fun x ↦ (2⁻¹ : ℝ) • (g₀ x - g₀ (-x)), by fun_prop,
    fun x ↦ by simp only [neg_neg, ← smul_neg, neg_sub], fun x hx ↦ funext fun i ↦ ?_⟩
  have h1 : g₀ x i = f x i := DFunLike.congr_fun (hg_coord i) ⟨x, hx⟩
  have h2 : g₀ (-x) i = f (-x) i := DFunLike.congr_fun (hg_coord i) ⟨-x, hs_symm x hx⟩
  have hodd_i : f (-x) i = -f x i := congrFun (hf_odd x hx) i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h1, h2, hodd_i]; ring

/-- Adding `ε • id` makes a linear endomorphism invertible for arbitrarily small `ε > 0`. -/
private theorem exists_pos_lt_det_add_smul_id_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo (0 : ℝ) ε₀, (A + ε • ContinuousLinearMap.id ℝ E).det ≠ 0 := by
  let p : Polynomial ℝ := (-A.toLinearMap).charpoly
  obtain ⟨ε, hε_Ioo, hε_not⟩ := (Set.Ioo_infinite hε₀).exists_notMem_finite <|
    Polynomial.finite_setOfPred_isRoot (LinearMap.charpoly_monic (-A.toLinearMap)).ne_zero
  refine ⟨ε, hε_Ioo, ?_⟩
  have hdet : (A + ε • ContinuousLinearMap.id ℝ E).det = p.eval ε := by
    change LinearMap.det (A.toLinearMap + ε • LinearMap.id) = (-A.toLinearMap).charpoly.eval ε
    rw [LinearMap.eval_charpoly]; congr 1; ext x; simp [Module.algebraMap_end_apply, add_comm]
  rwa [hdet]

/-- Step A: smooth (`C¹`) odd approximation of a continuous odd map `G : E → E` within `δ / 2` on
`closure U`, with invertible derivative at `0` and an isolating closed ball `closedBall 0 ρ ⊆ U`. -/
private theorem exists_contDiff_odd_approx_invertible_zero {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_symm : IsSymmetric U) (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ U)
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hG_cont : Continuous G)
    (hG_odd : ∀ x, G (-x) = -G x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ),
      ContDiff ℝ 1 G₂ ∧ (∀ x, G₂ (-x) = -G₂ x) ∧ (∀ x ∈ closure U, ‖G₂ x - G x‖ < δ / 2) ∧
      (fderiv ℝ G₂ 0).det ≠ 0 ∧ 0 < ρ ∧ closedBall 0 ρ ⊆ U ∧
      ∀ x ∈ closedBall 0 ρ, G₂ x = 0 → x = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous hG_cont.continuousOn) (δ / 8) (by positivity)
  obtain ⟨h, hh_smooth, hh_dist⟩ :=
    hG_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hr_pos)
  let G₁ : E → E := fun x ↦ (2⁻¹ : ℝ) • (h x - h (-x))
  have hG₁_smooth : ContDiff ℝ (⊤ : ℕ∞) G₁ :=
    (hh_smooth.sub (hh_smooth.comp contDiff_neg)).const_smul (2⁻¹ : ℝ)
  have hG₁_odd : ∀ x, G₁ (-x) = -G₁ x := fun _ ↦ by simp only [G₁, neg_neg, ← smul_neg, neg_sub]
  have hG₁_close : ∀ x ∈ closure U, ‖G₁ x - G x‖ ≤ δ / 8 := fun x hx ↦ by
    have hpt (z : E) (hz : z ∈ closure U) : ‖h z - G z‖ ≤ δ / 8 := by
      rw [← dist_eq_norm]; refine hh_dist z (δ / 8) fun y hy ↦ ?_
      rw [mem_ball, lt_min_iff] at hy
      exact (hr_uc y (mem_cthickening_of_dist_le _ z _ _ hz hy.1.le) z
        (self_subset_cthickening _ hz) hy.2).le
    have hrew : G₁ x - G x = (2⁻¹ : ℝ) • ((h x - G x) - (h (-x) - G (-x))) := by
      dsimp only [G₁]; rw [hG_odd x]; module
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_sub_le (h x - G x) (h (-x) - G (-x)), hpt x hx, hpt (-x) (hU_symm.closure x hx)]
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hdet⟩ :=
    exists_pos_lt_det_add_smul_id_ne_zero (fderiv ℝ G₁ 0) (ε₀ := δ / (4 * R)) (by positivity)
  let G₂ : E → E := fun x ↦ G₁ x + ε • x
  have hG₂_smooth : ContDiff ℝ 1 G₂ :=
    (hG₁_smooth.of_le (by simp)).add (contDiff_id.const_smul ε)
  have hG₂_odd : ∀ x, G₂ (-x) = -G₂ x := fun x ↦ by simp only [G₂, hG₁_odd x, smul_neg, neg_add]
  have hG₂_det0 : (fderiv ℝ G₂ 0).det ≠ 0 := by
    have hfd : HasFDerivAt G₂ (fderiv ℝ G₁ 0 + ε • ContinuousLinearMap.id ℝ E) 0 :=
      (hG₁_smooth.differentiable (by simp) 0).hasFDerivAt.add
        ((hasFDerivAt_id (0 : E)).const_smul ε)
    rw [hfd.fderiv]; exact hdet
  have hG₂_close : ∀ x ∈ closure U, ‖G₂ x - G x‖ < δ / 2 := fun x hx ↦ by
    have hsub : G₂ x - G x = (G₁ x - G x) + ε • x := by dsimp [G₂]; abel
    have hR_x : ‖x‖ ≤ R :=
      (by simpa [mem_closedBall_zero_iff] using hR₀ hx : ‖x‖ ≤ R₀).trans (le_max_left R₀ 1)
    have hεx : ‖ε • x‖ < δ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
      calc ε * ‖x‖ ≤ ε * R := mul_le_mul_of_nonneg_left hR_x hε_pos.le
        _ < (δ / (4 * R)) * R := mul_lt_mul_of_pos_right hε_lt hR_pos
        _ = δ / 4 := by field_simp
    rw [hsub]; linarith [norm_add_le (G₁ x - G x) (ε • x), hG₁_close x hx]
  have hev : ∀ᶠ x in 𝓝[≠] (0 : E), G₂ x ≠ 0 := by
    have hG₂_zero : G₂ 0 = 0 :=
      eq_zero_of_neg_eq_self (by simpa only [neg_zero] using (hG₂_odd 0).symm)
    simpa only [hG₂_zero] using (hG₂_smooth.differentiable one_ne_zero 0).hasFDerivAt.eventually_ne
      ⟨_, ((fderiv ℝ G₂ 0).toContinuousLinearEquivOfDetNeZero hG₂_det0).antilipschitzWith⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  obtain ⟨W, hW_ne, hW_open, h0W⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  let ρ : ℝ := min r₁ r₂ / 2
  have hρ_lt : ρ < min r₁ r₂ := half_lt_self (lt_min hr₁_pos hr₂_pos)
  refine ⟨G₂, ρ, hG₂_smooth, hG₂_odd, hG₂_close, hG₂_det0, half_pos (lt_min hr₁_pos hr₂_pos),
    (closedBall_subset_ball (hρ_lt.trans_le (min_le_left _ _))).trans hr₁_sub,
    fun x hx hGx ↦ by_contra fun hx0 ↦
      hW_ne x (hr₂_sub (closedBall_subset_ball (hρ_lt.trans_le (min_le_right _ _)) hx)) hx0 hGx⟩

/-- Step B: inductive `m`-step odd Sard perturbation turning `G₂` into a `C¹` odd map `H` within
`δ` of `G` on `closure U` whose zeros in `U` are all regular (`det DH(x) ≠ 0`). -/
private theorem exists_contDiff_odd_regular_zeros {m : ℕ} (hm : 0 < m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_bdd : Bornology.IsBounded U)
    {G G₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG_cont : Continuous G) {δ ρ : ℝ} (hρ_pos : 0 < ρ)
    (hG₂_smooth : ContDiff ℝ 1 G₂) (hG₂_odd : ∀ x, G₂ (-x) = -G₂ x)
    (hG₂_close : ∀ x ∈ closure U, ‖G₂ x - G x‖ < δ) (hG₂_det0 : (fderiv ℝ G₂ 0).det ≠ 0)
    (hG₂_iso : ∀ x ∈ closedBall 0 ρ, G₂ x = 0 → x = 0) :
    ∃ H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ 1 H ∧ (∀ x, H (-x) = -H x) ∧ (∀ x ∈ closure U, ‖H x - G x‖ < δ) ∧
      ∀ x ∈ U, H x = 0 → (fderiv ℝ H x).det ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let K : Set E := closure U \ ball 0 ρ
  have hK_comp : IsCompact K := hU_bdd.isCompact_closure.diff isOpen_ball
  let c : ℝ := ρ / Real.sqrt m
  have hc_pos : 0 < c := div_pos hρ_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  let S : ℕ → Set E := fun j ↦ {x ∈ K | ∃ k : Fin m, k.val < j ∧ c ≤ |x k|}
  have hS_comp (j : ℕ) : IsCompact (S j) := by
    rw [show S j = ⋃ k ∈ (Finset.univ.filter fun k : Fin m ↦ k.val < j),
        (K ∩ {x : E | c ≤ |x k|}) by ext x; simp [S]]
    exact Finset.isCompact_biUnion _ fun k _ ↦
      hK_comp.inter_right (isClosed_le continuous_const ((EuclideanSpace.proj k).continuous.abs))
  have hind : ∀ j ≤ m, ∃ H : E → E,
      ContDiff ℝ 1 H ∧ (∀ x, H (-x) = -H x) ∧ (∀ x ∈ closure U, ‖H x - G x‖ < δ) ∧
      (fderiv ℝ H 0).det ≠ 0 ∧ (∀ x ∈ closedBall 0 ρ, H x = 0 → x = 0) ∧
      (∀ x ∈ S j, H x = 0 → (fderiv ℝ H x).det ≠ 0) := by
    intro j
    induction j with
    | zero =>
      exact fun _ ↦ ⟨G₂, hG₂_smooth, hG₂_odd, hG₂_close, hG₂_det0, hG₂_iso,
        fun _ ⟨_, k, hk, _⟩ ↦ (Nat.not_lt_zero k.val hk).elim⟩
    | succ j ih =>
      intro hjm
      obtain ⟨H, hH_smooth, hH_odd, hH_close, hH_det0, hH_iso, hH_reg⟩ := ih (Nat.le_of_succ_le hjm)
      let k : Fin m := ⟨j, hjm⟩
      let b : ContDiffBump (0 : ℝ) := ⟨c / 3, 2 * c / 3, by linarith, by linarith⟩
      let η : ℝ → ℝ := fun t ↦ 1 - b t
      let ψ : ℝ → ℝ := fun t ↦ η t * t
      have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.sub b.contDiff
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hη_smooth.mul contDiff_id
      have hψ_zero : ∀ t : ℝ, |t| ≤ c / 3 → ψ t = 0 := fun t ht ↦ by
        simp [ψ, η, b.one_of_mem_closedBall (by simpa [b, mem_closedBall_zero_iff] using ht)]
      have hη_one : ∀ t : ℝ, 2 * c / 3 ≤ |t| → η t = 1 := fun t ht ↦ by
        simp [η, b.zero_of_le_dist (by simpa [b, Real.dist_eq] using ht)]
      let proj_k : E →L[ℝ] ℝ := EuclideanSpace.proj k
      have hproj_le (x : E) : |proj_k x| ≤ ‖x‖ := by
        change |x.ofLp k| ≤ ‖x‖; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
      let Φ : E → E := fun x ↦ (η (proj_k x) * (proj_k x)⁻¹) • H x
      have hΦ_diff : Differentiable ℝ Φ := by
        have hq : Differentiable ℝ (fun t : ℝ ↦ η t * t⁻¹) := fun t ↦ by
          by_cases ht : |t| < c / 3
          · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
            simp [η, b.one_of_mem_closedBall (by simpa [b, mem_closedBall_zero_iff] using hu.le)]
          · exact (hη_smooth.differentiable (by simp) t).mul
              (differentiableAt_inv fun h0 ↦ ht (by simp [h0]; linarith))
        exact (hq.comp proj_k.differentiable).smul (hH_smooth.differentiable one_ne_zero)
      let Hy : E → E → E := fun y x ↦ H x - ψ (proj_k x) • y
      obtain ⟨R₀, hR₀⟩ := hU_bdd.isCompact_closure.isBounded.subset_closedBall 0
      let R : ℝ := max (max R₀ ρ) 1
      have hψ_le_norm (x : E) : |ψ (proj_k x)| ≤ ‖x‖ := by
        have hη_le : |η (proj_k x)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr b.le_one)]; exact sub_le_self 1 b.nonneg
        calc |ψ (proj_k x)| = |η (proj_k x)| * |proj_k x| := abs_mul _ _
          _ ≤ 1 * ‖x‖ := mul_le_mul hη_le (hproj_le x) (abs_nonneg _) zero_le_one
          _ = ‖x‖ := one_mul ‖x‖
      obtain ⟨m₁, hm₁_pos, hm₁⟩ : ∃ m₁ > 0, ∀ x ∈ closure U, ‖H x - G x‖ + m₁ ≤ δ := by
        by_cases hne : (closure U).Nonempty
        · obtain ⟨x₀, hx₀, hmax⟩ := hU_bdd.isCompact_closure.exists_isMaxOn hne
            ((hH_smooth.continuous.sub hG_cont).norm.continuousOn)
          refine ⟨(δ - ‖H x₀ - G x₀‖) / 2, half_pos (sub_pos.mpr (hH_close x₀ hx₀)), fun x hx ↦ ?_⟩
          have hle : ‖H x - G x‖ ≤ ‖H x₀ - G x₀‖ := isMaxOn_iff.mp hmax x hx
          linarith [hH_close x₀ hx₀]
        · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
      let A : Set E := closedBall 0 ρ \ ball 0 (c / 3)
      obtain ⟨m₂, hm₂_pos, hm₂⟩ : ∃ m₂ > 0, ∀ x ∈ A, m₂ ≤ ‖H x‖ := by
        by_cases hne : A.Nonempty
        · obtain ⟨x₀, hx₀, hmin⟩ := ((isCompact_closedBall 0 ρ).diff isOpen_ball).exists_isMinOn
            hne hH_smooth.continuous.norm.continuousOn
          have hne0 : H x₀ ≠ 0 := fun h0 ↦
            hx₀.2 (by rw [hH_iso x₀ hx₀.1 h0]; exact mem_ball_self (by linarith))
          exact ⟨‖H x₀‖, norm_pos_iff.mpr hne0, fun x hx ↦ isMinOn_iff.mp hmin x hx⟩
        · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
      let DHy : E → E → (E →L[ℝ] E) := fun y x ↦
        fderiv ℝ H x - ((deriv ψ (proj_k x) • proj_k).smulRight y)
      have hDHy_eq (y x : E) : HasFDerivAt (Hy y) (DHy y x) x :=
        (hH_smooth.differentiable one_ne_zero x).hasFDerivAt.sub <|
          (((hψ_smooth.differentiable (by simp) (proj_k x)).hasDerivAt).comp_hasFDerivAt x
            proj_k.hasFDerivAt).smul_const y
      let F : E × E → ℝ := fun p ↦ ‖Hy p.1 p.2‖ + |(DHy p.1 p.2).det|
      have hF_cont : Continuous F := by
        have hD : Continuous (fun p : E × E ↦ DHy p.1 p.2) :=
          ((hH_smooth.continuous_fderiv one_ne_zero).comp continuous_snd).sub <|
            (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂.comp <|
              (((hψ_smooth.continuous_deriv (by simp)).comp
                (proj_k.continuous.comp continuous_snd)).smul continuous_const).prodMk
                continuous_fst
        exact (((hH_smooth.continuous.comp continuous_snd).sub
          ((hψ_smooth.continuous.comp (proj_k.continuous.comp continuous_snd)).smul
            continuous_fst)).norm).add ((ContinuousLinearMap.continuous_det.comp hD).abs)
      have hF_pos : ({(0 : E)} ×ˢ S j) ⊆ {p : E × E | 0 < F p} := by
        rintro ⟨y, x⟩ ⟨hy0, hxS⟩; rw [mem_singleton_iff] at hy0; subst hy0
        simp only [mem_ofPred_eq, F, Hy, DHy, smul_zero, sub_zero,
          ContinuousLinearMap.smulRight_zero]
        by_cases hHx : H x = 0
        · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (abs_pos.mpr (hH_reg x hxS hHx))
        · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hHx) (abs_nonneg _)
      obtain ⟨V, _, hV_open, _, h0V, hSsub, hV_sub⟩ := generalized_tube_lemma isCompact_singleton
        (hS_comp j) (isOpen_lt continuous_const hF_cont) hF_pos
      obtain ⟨ε₃, hε₃_pos, hε₃_ball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (mem_singleton 0))
      let ε_all : ℝ := min (min (m₁ / (2 * R)) (m₂ / (2 * R))) ε₃
      obtain ⟨y, hy_ball, hy_reg⟩ :=
        (hΦ_diff.dense_compl_image_criticalPoints rfl).inter_open_nonempty (ball (0 : E) ε_all)
          isOpen_ball (nonempty_ball.mpr <|
            lt_min (lt_min (div_pos hm₁_pos (by positivity)) (div_pos hm₂_pos (by positivity)))
              hε₃_pos)
      have hy_norm : ‖y‖ < ε_all := by simpa [mem_ball_zero_iff] using hy_ball
      have hy_m₁ : R * ‖y‖ < m₁ := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp
          (hy_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        nlinarith [norm_nonneg y]
      have hy_m₂ : R * ‖y‖ < m₂ := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp
          (hy_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        nlinarith [norm_nonneg y]
      refine ⟨Hy y,
        hH_smooth.sub (((hψ_smooth.of_le (by simp)).comp proj_k.contDiff).smul contDiff_const),
        fun x ↦ by
          have hψ_odd : ψ (-proj_k x) = -ψ (proj_k x) := by simp only [ψ, η, b.neg]; ring
          simp only [Hy, hH_odd x, map_neg, hψ_odd, neg_smul, sub_neg_eq_add]; abel,
        fun x hx ↦ ?_, ?_, fun x hx hHy0 ↦ ?_, ?_⟩
      · have hψR : |ψ (proj_k x)| ≤ R := (hψ_le_norm x).trans <|
          (by simpa [mem_closedBall_zero_iff] using hR₀ hx : ‖x‖ ≤ R₀).trans <|
            (le_max_left R₀ ρ).trans (le_max_left _ 1)
        have hsub : Hy y x - G x = (H x - G x) - ψ (proj_k x) • y := by dsimp [Hy]; abel
        have hpert : ‖ψ (proj_k x) • y‖ < m₁ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right hψR (norm_nonneg y)).trans_lt hy_m₁
        rw [hsub]; linarith [norm_sub_le (H x - G x) (ψ (proj_k x) • y), hm₁ x hx]
      · have hev0 : Hy y =ᶠ[𝓝 (0 : E)] H := by
          filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < c / 3)] with x hx
          have hxk : |proj_k x| ≤ c / 3 :=
            (hproj_le x).trans (by simpa [mem_ball_zero_iff] using hx : ‖x‖ < c / 3).le
          simp [Hy, hψ_zero _ hxk]
        rw [hev0.fderiv_eq]; exact hH_det0
      · by_cases hxball : x ∈ ball (0 : E) (c / 3)
        · have hxk : |proj_k x| ≤ c / 3 :=
            (hproj_le x).trans (by simpa [mem_ball_zero_iff] using hxball : ‖x‖ < c / 3).le
          exact hH_iso x hx (by simpa [Hy, hψ_zero _ hxk] using hHy0)
        · exfalso
          have hψR : |ψ (proj_k x)| ≤ R := (hψ_le_norm x).trans <|
            (by simpa [mem_closedBall_zero_iff] using hx : ‖x‖ ≤ ρ).trans <|
              (le_max_right R₀ ρ).trans (le_max_left _ 1)
          have hnorm_lt : ‖H x‖ < m₂ := by
            rw [sub_eq_zero.mp hHy0, norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right hψR (norm_nonneg y)).trans_lt hy_m₂
          exact hnorm_lt.not_ge (hm₂ x ⟨hx, hxball⟩)
      · rintro x ⟨hxK, l, hlj, hcl⟩ hHy0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlj with hlt | heq
        · have hy_V : y ∈ V := hε₃_ball <| by
            simpa [mem_ball_zero_iff] using hy_norm.trans_le (min_le_right _ _)
          have hpos : 0 < F (y, x) := hV_sub ⟨hy_V, hSsub ⟨hxK, l, hlt, hcl⟩⟩
          simp only [F, hHy0, norm_zero, zero_add] at hpos
          rw [(hDHy_eq y x).fderiv]; exact abs_pos.mp hpos
        · have hlk : l = k := Fin.ext heq; subst hlk
          have hxk_gt : 2 * c / 3 < |proj_k x| := by have : c ≤ |proj_k x| := hcl; linarith
          have hxk_ne : proj_k x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hxk_gt; linarith
          have hev : Hy y =ᶠ[𝓝 x] (fun z : E ↦ proj_k z • (Φ z - y)) := by
            filter_upwards [(isOpen_lt continuous_const proj_k.continuous.abs).mem_nhds hxk_gt]
              with z hz
            have hz_ne : proj_k z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hz; linarith
            simp only [Hy, Φ, ψ, hη_one (proj_k z) hz.le, one_mul, smul_sub, smul_smul,
              mul_inv_cancel₀ hz_ne, one_smul]
          have hΦx : Φ x = y := by
            have h1 : Hy y x = proj_k x • (Φ x - y) := hev.eq_of_nhds
            rw [hHy0] at h1
            exact sub_eq_zero.mp ((smul_eq_zero.mp h1.symm).resolve_left hxk_ne)
          have hderiv_prod := proj_k.hasFDerivAt.smul ((hΦ_diff x).hasFDerivAt.sub_const y)
          rw [hΦx, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at hderiv_prod
          have hsurj_Hy : Function.Surjective (fderiv ℝ (Hy y) x) := by
            rw [(hderiv_prod.congr_of_eventuallyEq hev).fderiv]
            have hsurj_Φ : Function.Surjective (fderiv ℝ Φ x) :=
              by_contra fun hns ↦ hy_reg ⟨x, hns, hΦx⟩
            exact fun v ↦ let ⟨u, hu⟩ := hsurj_Φ ((proj_k x)⁻¹ • v)
              ⟨u, by simp [hu, smul_smul, mul_inv_cancel₀ hxk_ne]⟩
          rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
          exact LinearMap.injective_iff_surjective.mpr hsurj_Hy
  obtain ⟨H, hH_smooth, hH_odd, hH_close, hH_det0, hH_iso, hH_Sm⟩ := hind m le_rfl
  refine ⟨H, hH_smooth, hH_odd, hH_close, fun x hxU hHx0 ↦ ?_⟩
  by_cases hxball : x ∈ ball (0 : E) ρ
  · rw [hH_iso x (ball_subset_closedBall hxball) hHx0]; exact hH_det0
  · refine hH_Sm x ⟨⟨subset_closure hxU, hxball⟩, by_contra fun hlt ↦ ?_⟩ hHx0
    push Not at hlt
    have hρ_le : ρ ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hxball
    have hsum_lt : ∑ k : Fin m, |x k| ^ 2 < ρ ^ 2 :=
      calc ∑ k : Fin m, |x k| ^ 2
        _ < ∑ _k : Fin m, (ρ ^ 2 / m) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun k _ ↦ by
            have hck : |x k| < c := hlt k k.isLt
            calc |x k| ^ 2 < (ρ / Real.sqrt m) ^ 2 := by nlinarith [abs_nonneg (x k)]
              _ = ρ ^ 2 / m := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        _ = ρ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ (ρ ^ 2) (Nat.cast_ne_zero.mpr hm.ne')
    have hnorm_sq : ‖x‖ ^ 2 = ∑ k : Fin m, |x k| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

private def restrictOpen {m : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (f : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m))) :
    C(U, EuclideanSpace ℝ (Fin m)) :=
  ⟨fun x : U ↦ f x.val, f.continuous.comp continuous_subtypeVal⟩

/-- Step C.1: Homotopy invariance of the local degree at `0` on a bounded open subset `U ⊆ E` when
the homotopy never hits `0` on `frontier U`. -/
private theorem localDegree_restrict_eq_of_homotopy_frontier {m : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin m))))
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) m)
    (hE : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m)
    {f₀ f₁ : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m))} (H : f₀.Homotopy f₁)
    (hH_fr : ∀ (t : unitInterval), ∀ x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin m))),
      H (t, x) ≠ 0) :
    (o.comap (j := (Subtype.val : U → EuclideanSpace ℝ (Fin m)))
      U.isOpen.isOpenEmbedding_subtypeVal).localDegree o hE (restrictOpen U f₀) 0 =
      (o.comap (j := (Subtype.val : U → EuclideanSpace ℝ (Fin m)))
        U.isOpen.isOpenEmbedding_subtypeVal).localDegree o hE (restrictOpen U f₁) 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let hj : IsOpenEmbedding (Subtype.val : U → E) := U.isOpen.isOpenEmbedding_subtypeVal
  let o_U : HomologicalOrientation U E m := o.comap hj
  let H_U : (restrictOpen U f₀).Homotopy (restrictOpen U f₁) :=
    ⟨⟨fun p ↦ H (p.1, p.2.val),
      H.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩,
      fun x ↦ H.map_zero_left x.val, fun x ↦ H.map_one_left x.val⟩
  set A : Set U := Prod.snd '' (H_U ⁻¹' {0})
  have hA : IsCompact A := by
    let Z_cl : Set (unitInterval × E) := (univ ×ˢ closure (U : Set E)) ∩ H ⁻¹' {0}
    have hZ_cl : IsCompact Z_cl := (isCompact_univ.prod hU_bdd.isCompact_closure).inter_right
      (isClosed_singleton.preimage H.continuous)
    have himg : (Subtype.val : U → E) '' A = Prod.snd '' Z_cl := by
      ext x; constructor
      · rintro ⟨_, ⟨⟨t, w⟩, htw, rfl⟩, rfl⟩
        exact ⟨(t, w.val), ⟨⟨trivial, subset_closure w.property⟩, htw⟩, rfl⟩
      · rintro ⟨⟨t, y⟩, ⟨⟨_, hycl⟩, hHy⟩, rfl⟩
        have hyU : y ∈ (U : Set E) := by_contra fun hn ↦
          hH_fr t y ⟨hycl, by rwa [U.isOpen.interior_eq]⟩ hHy
        exact ⟨⟨y, hyU⟩, ⟨(t, ⟨y, hyU⟩), hHy, rfl⟩, rfl⟩
    exact hj.isEmbedding.isCompact_iff.mpr (himg ▸ hZ_cl.image continuous_snd)
  have h₀ : restrictOpen U f₀ ⁻¹' {0} ⊆ A := fun x hx ↦ ⟨(0, x), by simpa [H_U] using hx, rfl⟩
  have h₁ : restrictOpen U f₁ ⁻¹' {0} ⊆ A := fun x hx ↦ ⟨(1, x), by simpa [H_U] using hx, rfl⟩
  have hdeg (g : C(U, E)) (hg : g ⁻¹' {0} ⊆ A) :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg m (o_U.fundamentalClassOn hE hA) =
        o_U.localDegree o hE g 0 • (o 0).val := by
    have hc : IsCompact (g ⁻¹' {0}) :=
      hA.of_isClosed_subset (isClosed_singleton.preimage g.continuous) hg
    rw [← o_U.localHomologyMap_fundamentalClassOn_preimage_singleton o hE g hc,
      ← o_U.localHomologyRestriction_fundamentalClassOn_of_subset hE hA hc hg,
      ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap]
  have hmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (restrictOpen U f₀) h₀ m =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (restrictOpen U f₁) h₁ m := by
    rw [localHomologyMap_def, localHomologyMap_def]
    exact (TopPair.ofSubsetHomotopy (X := TopCat.of U) (Y := TopCat.of E) (B := Aᶜ) (B' := {0}ᶜ)
      (g₀ := TopCat.ofHom (restrictOpen U f₀)) (g₁ := TopCat.ofHom (restrictOpen U f₁)) H_U
      fun t x hx hHx ↦ hx ⟨(t, x), hHx, rfl⟩).congr_singularHomologyMap _ m
  have h := hdeg (restrictOpen U f₀) h₀
  rw [hmap, hdeg (restrictOpen U f₁) h₁] at h
  exact o.zsmul_left_injective hE 0 h.symm

/-- Step C.2: At an isolated point `x ∈ U` of its fibre, the local index of `restrictOpen U f` for
the pulled-back orientation `o.comap` agrees with the ambient local index of `f`. -/
private theorem localIndex_comap_restrict_eq {m : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    (o : HomologicalOrientation (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) m)
    (hE : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m)
    (f : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)))
    {x : U} (hiso : ∀ᶠ z in 𝓝[≠] x.val, f z ≠ f x.val) :
    (o.comap (j := (Subtype.val : U → EuclideanSpace ℝ (Fin m)))
      U.isOpen.isOpenEmbedding_subtypeVal).localIndex o (restrictOpen U f) x =
      o.localIndex o f x.val := by
  let E := EuclideanSpace ℝ (Fin m)
  let hj : IsOpenEmbedding (Subtype.val : U → E) := U.isOpen.isOpenEmbedding_subtypeVal
  let o_U : HomologicalOrientation U E m := o.comap hj
  obtain ⟨W₀, hW₀_ne, hW₀_open, hxW₀⟩ :=
    _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  let W : Set E := W₀ ∩ U
  have hW_open : IsOpen W := hW₀_open.inter U.isOpen
  have hxW : x.val ∈ W := ⟨hxW₀, x.property⟩
  have hW_iso : ∀ z ∈ W, f z = f x.val → z = x.val :=
    fun z hz hfz ↦ by_contra fun hne ↦ hW₀_ne z hz.1 hne hfz
  let V : Set U := Subtype.val ⁻¹' W
  have hV_open : IsOpen V := hW_open.preimage continuous_subtypeVal
  have hxV : x ∈ V := hxW
  have hV_iso : ∀ z ∈ V, restrictOpen U f z = f x.val → z = x :=
    fun z hz hfz ↦ Subtype.ext (hW_iso z.val hz hfz)
  rw [o_U.localIndex_eq_iff o hE (restrictOpen U f) (y := f x.val) rfl hV_open hxV hV_iso]
  let e : V ≃ₜ W :=
    ⟨⟨fun v ↦ ⟨v.val.val, v.property⟩, fun w ↦ ⟨⟨w.val, w.property.2⟩, w.property⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  have hcomp_fun : (f.restrict W).comp ⟨e, e.continuous⟩ = (restrictOpen U f).restrict V :=
    ContinuousMap.ext fun _ ↦ rfl
  have hori_eq : (e.isOpenEmbedding.localOrientationEquiv ⟨x, hxV⟩ m)
      ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV⟩ m).symm (o_U x)) =
      (hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val, hxW⟩ m).symm (o x.val) := by
    apply (hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val, hxW⟩ m).injective
    rw [Equiv.apply_symm_apply]
    change ((e.isOpenEmbedding.localOrientationEquiv ⟨x, hxV⟩ m).trans
        (hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv (e ⟨x, hxV⟩) m))
      ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV⟩ m).symm (o_U x)) = o x.val
    rw [IsOpenEmbedding.localOrientationEquiv_trans]
    have htrans := IsOpenEmbedding.localOrientationEquiv_trans
      hV_open.isOpenEmbedding_subtypeVal hj ⟨x, hxV⟩ m
    have heq' : (hW_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).localOrientationEquiv
        ⟨x, hxV⟩ m =
        (hj.comp hV_open.isOpenEmbedding_subtypeVal).localOrientationEquiv ⟨x, hxV⟩ m := rfl
    rw [heq', ← htrans, Equiv.trans_apply, Equiv.apply_symm_apply,
      HomologicalOrientation.localOrientationEquiv_comap_apply]
  have hmap_e :
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (⟨e, e.continuous⟩ : C(V, W))
        (S := {⟨x, hxV⟩}) (T := {⟨x.val, hxW⟩}) (fun z hz ↦ Subtype.ext (Subtype.ext (by
          have := congrArg Subtype.val hz; simpa [e] using this))) m
        ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV⟩ m).symm (o_U x)).val =
      ((hW_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x.val, hxW⟩ m).symm
        (o x.val)).val := by
    have h1 := e.isOpenEmbedding.coe_localOrientationEquiv ⟨x, hxV⟩
      ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV⟩ m).symm (o_U x))
    rw [hori_eq] at h1; simpa only [localHomologyIsoOfIsOpenEmbedding_hom] using h1.symm
  have hcomp_hom := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
    (⟨e, e.continuous⟩ : C(V, W)) (f.restrict W)
    (S := {⟨x, hxV⟩}) (T := {⟨x.val, hxW⟩}) (W := {f x.val})
    (h := fun z hz ↦ Subtype.ext (Subtype.ext (by
      have := congrArg Subtype.val hz; simpa [e] using this)))
    (h' := fun z hz ↦ Subtype.ext (hW_iso z.val z.property (by simpa using hz))) m
  have hcomp_apply := congrArg (fun φ ↦ φ
    ((hV_open.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV⟩ m).symm (o_U x)).val)
    hcomp_hom
  rw [ConcreteCategory.comp_apply, hmap_e] at hcomp_apply
  simp only [hcomp_fun] at hcomp_apply
  rw [← hcomp_apply]
  exact o.localHomologyMap_restrict_localOrientationEquiv_symm o f rfl hW_open hxW hW_iso

/-- Step C.3: Borsuk odd-map theorem on `EuclideanSpace ℝ (Fin m)`. -/
private theorem borsuk_euclidean {m n : ℕ} (hn : n < m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_symm : IsSymmetric U) (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ U)
    {f : EuclideanSpace ℝ (Fin m) → (Fin n → ℝ)}
    (hf_cont : ContinuousOn f (frontier U)) (hf_odd : ∀ x ∈ frontier U, f (-x) = -f x) :
    ∃ x ∈ frontier U, f x = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  by_contra hno; push Not at hno
  have hm : 0 < m := Nat.zero_lt_of_lt hn
  obtain ⟨g, hg_cont, hg_odd, hg_eq⟩ :=
    exists_continuous_odd_extension isClosed_frontier hU_symm.frontier hf_cont hf_odd
  let G : E → E :=
    fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ if hi : i.val < n then g x ⟨i.val, hi⟩ else 0
  have hG_cont : Continuous G := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    split_ifs with hi
    · exact (continuous_apply ⟨i.val, hi⟩).comp hg_cont
    · exact continuous_const
  have hG_odd : ∀ x, G (-x) = -G x := fun x ↦ by
    ext i; change (if hi : i.val < n then g (-x) ⟨i.val, hi⟩ else 0) =
      -(if hi : i.val < n then g x ⟨i.val, hi⟩ else 0)
    split_ifs with hi
    · exact congrFun (hg_odd x) ⟨i.val, hi⟩
    · simp
  have hG_fr_ne : ∀ x ∈ frontier U, G x ≠ 0 := fun x hx hGx ↦ hno x hx <| funext fun j ↦ by
    have hj : (⟨j.val, lt_trans j.isLt hn⟩ : Fin m).val < n := j.isLt
    have hval := congrArg (fun v : E ↦ v ⟨j.val, lt_trans j.isLt hn⟩) hGx
    simp only [G, hj, ↓reduceDIte, PiLp.zero_apply] at hval; rwa [← hg_eq hx]
  obtain ⟨δ, hδ_pos, hδ_fr⟩ : ∃ δ > 0, ∀ x ∈ frontier U, δ < ‖G x‖ := by
    by_cases hne : (frontier U).Nonempty
    · have hfr : IsCompact (frontier U) :=
        hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      obtain ⟨x₀, hx₀, hmin⟩ := hfr.exists_isMinOn hne hG_cont.norm.continuousOn
      have hpos : 0 < ‖G x₀‖ := norm_pos_iff.mpr (hG_fr_ne x₀ hx₀)
      exact ⟨‖G x₀‖ / 2, half_pos hpos,
        fun x hx ↦ (half_lt_self hpos).trans_le (isMinOn_iff.mp hmin x hx)⟩
    · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨G₂, ρ, hG₂_smooth, hG₂_odd, hG₂_close, hG₂_det0, hρ_pos, _, hG₂_iso⟩ :=
    exists_contDiff_odd_approx_invertible_zero hU_open hU_bdd hU_symm h0 hG_cont hG_odd hδ_pos
  obtain ⟨H, hH_smooth, hH_odd, hH_close, hH_reg⟩ :=
    exists_contDiff_odd_regular_zeros hm hU_bdd hG_cont hρ_pos hG₂_smooth hG₂_odd
      (fun x hx ↦ (hG₂_close x hx).trans (half_lt_self hδ_pos)) hG₂_det0 hG₂_iso
  have hE : finrank ℝ E = m := finrank_euclideanSpace_fin
  have : ContractibleSpace E := RealTopologicalVectorSpace.contractibleSpace
  have : SimplyConnectedSpace E := SimplyConnectedSpace.ofContractible E
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) (E := E) hE
  let U_open : TopologicalSpace.Opens E := ⟨U, hU_open⟩
  let o_U : HomologicalOrientation U_open E m := o.comap U_open.isOpen.isOpenEmbedding_subtypeVal
  let G_c : C(E, E) := ⟨G, hG_cont⟩
  let H_c : C(E, E) := ⟨H, hH_smooth.continuous⟩
  have hdeg_GH : o_U.localDegree o hE (restrictOpen U_open G_c) 0 =
      o_U.localDegree o hE (restrictOpen U_open H_c) 0 := by
    refine localDegree_restrict_eq_of_homotopy_frontier hU_bdd o hE
      (ContinuousMap.Homotopy.affine G_c H_c) fun t x hx h0_eq ↦ ?_
    have hrew : (ContinuousMap.Homotopy.affine G_c H_c) (t, x) = G x + (t : ℝ) • (H x - G x) := by
      simp only [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module, G_c, H_c,
        ContinuousMap.coe_mk]; module
    rw [hrew] at h0_eq
    have hle : ‖G x‖ ≤ ‖H x - G x‖ :=
      calc ‖G x‖ = ‖-((t : ℝ) • (H x - G x))‖ := congrArg norm (eq_neg_of_add_eq_zero_left h0_eq)
        _ = (t : ℝ) * ‖H x - G x‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg t.property.1]
        _ ≤ ‖H x - G x‖ := mul_le_of_le_one_left (norm_nonneg _) t.property.2
    exact (hδ_fr x hx).not_ge (hle.trans (hH_close x (frontier_subset_closure hx)).le)
  have hdeg_G_zero : o_U.localDegree o hE (restrictOpen U_open G_c) 0 = 0 := by
    let i_last : Fin m := ⟨m - 1, by omega⟩
    let v : E := WithLp.toLp 2 (Pi.single (M := fun _ : Fin m ↦ ℝ) i_last (δ / 2))
    have hv_norm : ‖v‖ = δ / 2 := by
      have hsq : ‖v‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i_last]
        · simp [v, Real.norm_eq_abs, abs_of_pos hδ_pos]
        · intro j _ hji; simp [v, Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg v, half_pos hδ_pos]
    let G_shift : C(E, E) := ⟨fun x ↦ G x - v, hG_cont.sub continuous_const⟩
    have hdeg_shift : o_U.localDegree o hE (restrictOpen U_open G_c) 0 =
        o_U.localDegree o hE (restrictOpen U_open G_shift) 0 := by
      refine localDegree_restrict_eq_of_homotopy_frontier hU_bdd o hE
        (ContinuousMap.Homotopy.affine G_c G_shift) fun t x hx h0_eq ↦ ?_
      have hrew : (ContinuousMap.Homotopy.affine G_c G_shift) (t, x) = G x - (t : ℝ) • v := by
        simp only [ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply_module, G_c,
          G_shift, ContinuousMap.coe_mk]; module
      rw [hrew] at h0_eq
      have hle : ‖G x‖ ≤ δ / 2 :=
        calc ‖G x‖ = ‖(t : ℝ) • v‖ := congrArg norm (sub_eq_zero.mp h0_eq)
          _ = (t : ℝ) * (δ / 2) := by rw [norm_smul, Real.norm_of_nonneg t.property.1, hv_norm]
          _ ≤ δ / 2 := mul_le_of_le_one_left (half_pos hδ_pos).le t.property.2
      linarith [hδ_fr x hx]
    rw [hdeg_shift]
    refine o_U.localDegree_eq_zero_of_notMem_range o hE hE (restrictOpen U_open G_shift) ?_
    rintro ⟨x, hx⟩
    have hcoord := congrArg (fun w : E ↦ w.ofLp i_last) (hx : G x.val - v = 0)
    have hnot_lt : ¬ i_last.val < n := by dsimp [i_last]; omega
    have hG_last : (G x.val).ofLp i_last = 0 := by
      change (if hi : i_last.val < n then g x.val ⟨i_last.val, hi⟩ else 0) = 0; simp [hnot_lt]
    have hv_last : v.ofLp i_last = δ / 2 :=
      Pi.single_eq_same (M := fun _ : Fin m ↦ ℝ) i_last (δ / 2)
    change (G x.val).ofLp i_last - v.ofLp i_last = 0 at hcoord
    rw [hG_last, hv_last] at hcoord; linarith [half_pos hδ_pos]
  let Z : Set U_open := (restrictOpen U_open H_c) ⁻¹' {0}
  have hZ_comp_E : IsCompact ((Subtype.val : U_open → E) '' Z) := by
    have hEq : (Subtype.val : U_open → E) '' Z = closure U ∩ H ⁻¹' {0} := by
      ext x; constructor
      · rintro ⟨⟨y, hyU⟩, hyZ, rfl⟩; exact ⟨subset_closure hyU, hyZ⟩
      · rintro ⟨hxcl, hxH⟩
        have hxU : x ∈ U := by_contra fun hn ↦ by
          have h1 := hH_close x hxcl
          rw [show H x = 0 from hxH, zero_sub, norm_neg] at h1
          linarith [hδ_fr x ⟨hxcl, by rwa [hU_open.interior_eq]⟩]
        exact ⟨⟨x, hxU⟩, hxH, rfl⟩
    rw [hEq]
    exact hU_bdd.isCompact_closure.inter_right (isClosed_singleton.preimage hH_smooth.continuous)
  have hZ_fin : Z.Finite := by
    refine (hZ_comp_E.finite (isDiscrete_iff_nhdsNE.2 ?_)).of_finite_image
      Subtype.val_injective.injOn
    rintro x ⟨⟨y, hyU⟩, hyZ, rfl⟩
    have hyZ' : H y = 0 := hyZ
    have hdet_y : (fderiv ℝ H y).det ≠ 0 := hH_reg y hyU hyZ'
    have hev : ∀ᶠ z in 𝓝[≠] y, H z ≠ H y :=
      (hH_smooth.differentiable one_ne_zero y).hasFDerivAt.eventually_ne
        ⟨_, ((fderiv ℝ H y).toContinuousLinearEquivOfDetNeZero hdet_y).antilipschitzWith⟩
    rw [inf_principal_eq_bot]
    filter_upwards [hev] with z hz hz_mem
    rcases hz_mem with ⟨⟨w, _⟩, hwZ, rfl⟩
    exact hz (hwZ.trans hyZ'.symm)
  have hdeg_H_sum : o_U.localDegree o hE (restrictOpen U_open H_c) 0 =
      ∑ x ∈ hZ_fin.toFinset, (SignType.sign (fderiv ℝ H x.val).det : ℤ) := by
    rw [o_U.localDegree_eq_sum_localIndex o hE hE (restrictOpen U_open H_c) hZ_fin]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdet : (fderiv ℝ H x.val).det ≠ 0 := hH_reg x.val x.property (hZ_fin.mem_toFinset.mp hx)
    have hderiv : HasFDerivAt H_c (fderiv ℝ H x.val) x.val :=
      (hH_smooth.differentiable one_ne_zero x.val).hasFDerivAt
    have hiso : ∀ᶠ z in 𝓝[≠] x.val, H_c z ≠ H_c x.val := hderiv.eventually_ne
      ⟨_, ((fderiv ℝ H x.val).toContinuousLinearEquivOfDetNeZero hdet).antilipschitzWith⟩
    rw [localIndex_comap_restrict_eq o hE H_c hiso, o.localIndex_eq_sign_det hE hderiv hdet]
  have hmod2 : ((∑ x ∈ hZ_fin.toFinset, (SignType.sign (fderiv ℝ H x.val).det : ℤ) : ℤ) : ZMod 2) =
      1 := by
    rw [Int.cast_sum]
    have hterm : ∀ x ∈ hZ_fin.toFinset,
        ((SignType.sign (fderiv ℝ H x.val).det : ℤ) : ZMod 2) = 1 := fun x hx ↦ by
      rcases lt_or_gt_of_ne (hH_reg x.val x.property (hZ_fin.mem_toFinset.mp hx)) with hneg | hpos
      · simp [sign_neg hneg]
      · simp [sign_pos hpos]
    rw [Finset.sum_congr rfl hterm]
    let x₀ : U_open := ⟨0, h0⟩
    have hx₀_mem : x₀ ∈ hZ_fin.toFinset := by
      rw [Finite.mem_toFinset]; change H 0 = 0
      exact eq_zero_of_neg_eq_self (by simpa only [neg_zero] using (hH_odd 0).symm)
    rw [← Finset.add_sum_erase _ _ hx₀_mem]
    have hpair : ∑ _ ∈ hZ_fin.toFinset.erase x₀, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun (x : U_open) _ ↦ (⟨-x.val,
        hU_symm x.val x.property⟩ : U_open))
        (fun _ _ ↦ by decide)
        (fun x hx _ heq ↦ (Finset.mem_erase.mp hx).1
          (Subtype.ext (eq_zero_of_neg_eq_self (congrArg Subtype.val heq))))
        (fun x hx ↦ ?_) (fun x _ ↦ Subtype.ext (neg_neg x.val))
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨fun heq ↦ hx.1 (Subtype.ext (neg_eq_zero.mp (congrArg Subtype.val heq))), ?_⟩
      rw [Finite.mem_toFinset] at hx ⊢
      change H (-x.val) = 0; rw [hH_odd x.val, show H x.val = 0 from hx.2, neg_zero]
    rw [hpair, add_zero]
  rw [← hdeg_H_sum, hdeg_GH.symm.trans hdeg_G_zero] at hmod2
  exact absurd hmod2 (by decide)

end BorsukProofHelpers

section BorsukMain

/-- **Borsuk Odd-Map Theorem on bounded symmetric open neighborhoods of `0`.**
Let `V` be a finite-dimensional real normed space, `U ⊆ V` be open, bounded, symmetric, with
`0 ∈ U`, and let `n < Module.finrank ℝ V`. Every continuous odd map `f : V → (Fin n → ℝ)` on
`frontier U` vanishes at some point of `frontier U`. -/
theorem borsuk_no_odd_map_frontier_of_finrank_lt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_symm : ∀ x ∈ U, -x ∈ U) (h0 : (0 : V) ∈ U)
    {n : ℕ} (hn : n < Module.finrank ℝ V)
    {f : V → (Fin n → ℝ)} (hf_cont : ContinuousOn f (frontier U))
    (hf_odd : ∀ x ∈ frontier U, f (-x) = -f x) :
    ∃ x ∈ frontier U, f x = 0 := by
  let m := Module.finrank ℝ V
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  have hU'_bdd : Bornology.IsBounded (e ⁻¹' U) := by
    rw [← e.image_symm_eq_preimage]
    exact (e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin m)).lipschitzWith.isBounded_image hU_bdd
  have hfr_eq : frontier (e ⁻¹' U) = e ⁻¹' frontier U := (e.toHomeomorph.preimage_frontier U).symm
  obtain ⟨x, hx, hfx⟩ := borsuk_euclidean (m := m) hn (hU_open.preimage e.continuous) hU'_bdd
    (fun x hx ↦ by change e (-x) ∈ U; rw [map_neg]; exact hU_symm (e x) hx)
    (by change e 0 ∈ U; rwa [map_zero])
    (hf_cont.comp e.continuous.continuousOn (by rw [hfr_eq]; exact mapsTo_preimage e (frontier U)))
    (fun x hx ↦ by
      rw [hfr_eq] at hx; simp only [Function.comp_apply, map_neg]; exact hf_odd (e x) hx)
  rw [hfr_eq] at hx; exact ⟨e x, hx, hfx⟩

end BorsukMain

/-! ### Part 2: Krasnoselskii genus -/

section KrasnoselskiiGenus

/-- The **Krasnoselskii genus** of a subset `A` of a topological space with negation: the smallest
`n : ℕ` (in `ℕ∞`) such that there exists a continuous odd nonvanishing map `A → (Fin n → ℝ)`, or
`⊤` if no such finite `n` exists. -/
noncomputable def krasnoselskiiGenus {E : Type*} [TopologicalSpace E] [Neg E] (A : Set E) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasOddNonzeroMap A n}

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.krasnoselskiiGenus`. -/
theorem krasnoselskiiGenus_def {E : Type*} [TopologicalSpace E] [Neg E] (A : Set E) :
    krasnoselskiiGenus A = sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasOddNonzeroMap A n} := by rfl

/-- The Krasnoselskii genus of the empty set is `0`. -/
@[simp] theorem krasnoselskiiGenus_empty {E : Type*} [TopologicalSpace E] [Neg E] :
    krasnoselskiiGenus (∅ : Set E) = 0 :=
  le_antisymm (sInf_le ⟨0, rfl, hasOddNonzeroMap_empty⟩) bot_le

/-- Every set containing `0` has Krasnoselskii genus `⊤`. -/
theorem krasnoselskiiGenus_eq_top_of_zero_mem {E : Type*} [TopologicalSpace E]
    [SubNegZeroMonoid E] {A : Set E} (h0 : (0 : E) ∈ A) : krasnoselskiiGenus A = ⊤ := by
  rw [krasnoselskiiGenus_def, sInf_eq_top]
  rintro _ ⟨n, rfl, hodd⟩; exact (not_hasOddNonzeroMap_of_zero_mem h0 n hodd).elim

/-- The Krasnoselskii genus is at most `n : ℕ` if and only if `A` admits a continuous odd
nonvanishing map into `Fin n → ℝ`. -/
theorem krasnoselskiiGenus_le_natCast_iff {E : Type*} [TopologicalSpace E] [Neg E]
    {A : Set E} {n : ℕ} : krasnoselskiiGenus A ≤ (n : ℕ∞) ↔ HasOddNonzeroMap A n :=
  ⟨fun hle ↦ by
    have hlt : krasnoselskiiGenus A < ((n + 1 : ℕ) : ℕ∞) :=
      hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    rw [krasnoselskiiGenus_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨m, rfl, hm⟩, hmn⟩ := hlt
    exact hm.mono_dim (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hmn)),
   fun h ↦ sInf_le ⟨n, rfl, h⟩⟩

/-- Monotonicity of the Krasnoselskii genus under set inclusion. -/
theorem krasnoselskiiGenus_mono {E : Type*} [TopologicalSpace E] [Neg E] {A B : Set E}
    (hAB : A ⊆ B) : krasnoselskiiGenus A ≤ krasnoselskiiGenus B :=
  sInf_le_sInf fun _ ⟨n, hkn, hn⟩ ↦ ⟨n, hkn, hn.mono_set hAB⟩

/-- Odd continuous maps do not decrease the Krasnoselskii genus. -/
theorem krasnoselskiiGenus_le_image {E F : Type*} [TopologicalSpace E] [Neg E]
    [TopologicalSpace F] [Neg F] {A : Set E} {h : E → F} (hh_cont : ContinuousOn h A)
    (hh_odd : ∀ x ∈ A, h (-x) = -h x) :
    krasnoselskiiGenus A ≤ krasnoselskiiGenus (h '' A) :=
  sInf_le_sInf fun _ ⟨n, hkn, hn⟩ ↦ ⟨n, hkn, hn.comp_odd hh_cont hh_odd⟩

/-- Subadditivity of the Krasnoselskii genus on closed symmetric sets in a normed additive group. -/
theorem krasnoselskiiGenus_union_le {E : Type*} [NormedAddCommGroup E]
    {A B : Set E} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hA_symm : IsSymmetric A) (hB_symm : IsSymmetric B) :
    krasnoselskiiGenus (A ∪ B) ≤ krasnoselskiiGenus A + krasnoselskiiGenus B := by
  rcases eq_or_ne (krasnoselskiiGenus A) ⊤ with hA | hA_ne; · simp [hA]
  rcases eq_or_ne (krasnoselskiiGenus B) ⊤ with hB | hB_ne; · simp [hB]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hA_ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hB_ne
  rw [← hm, ← hn, ← Nat.cast_add, krasnoselskiiGenus_le_natCast_iff]
  obtain ⟨f, hf_cont, hf_odd, hf_ne⟩ := krasnoselskiiGenus_le_natCast_iff.mp hm.ge
  obtain ⟨g, hg_cont, hg_odd, hg_ne⟩ := krasnoselskiiGenus_le_natCast_iff.mp hn.ge
  obtain ⟨F, hF_cont, hF_odd, hF_eq⟩ :=
    exists_continuous_odd_extension hA_closed hA_symm hf_cont hf_odd
  obtain ⟨G, hG_cont, hG_odd, hG_eq⟩ :=
    exists_continuous_odd_extension hB_closed hB_symm hg_cont hg_odd
  let H : E → (Fin (m + n) → ℝ) := fun x ↦ Fin.append (F x) (G x)
  refine ⟨H, ?_, ?_, ?_⟩
  · refine (continuous_pi fun i ↦ ?_).continuousOn
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [H, Fin.append_left]; exact (continuous_apply j).comp hF_cont
    · simp only [H, Fin.append_right]; exact (continuous_apply j).comp hG_cont
  · intro x _; ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa [H] using congrFun (hF_odd x) j
    · simpa [H] using congrFun (hG_odd x) j
  · rintro x (hxA | hxB) hHx
    · exact hf_ne x hxA <| funext fun j ↦ by
        rw [← hF_eq hxA]; simpa [H] using congrFun hHx (Fin.castAdd n j)
    · exact hg_ne x hxB <| funext fun j ↦ by
        rw [← hG_eq hxB]; simpa [H] using congrFun hHx (Fin.natAdd m j)

/-- Difference subadditivity for closed symmetric sets:
`γ(A) ≤ γ(closure (A \ B)) + γ(B)`. -/
theorem krasnoselskiiGenus_le_add_diff {E : Type*} [NormedAddCommGroup E]
    {A B : Set E} (hB_closed : IsClosed B)
    (hA_symm : IsSymmetric A) (hB_symm : IsSymmetric B) :
    krasnoselskiiGenus A ≤ krasnoselskiiGenus (closure (A \ B)) + krasnoselskiiGenus B := by
  have hsub : A ⊆ closure (A \ B) ∪ B := fun x hx ↦
    (em (x ∈ B)).elim Or.inr fun hxB ↦ Or.inl (subset_closure ⟨hx, hxB⟩)
  exact (krasnoselskiiGenus_mono hsub).trans
    (krasnoselskiiGenus_union_le isClosed_closure hB_closed (hA_symm.sdiff hB_symm).closure hB_symm)

/-- Every compact subset of a real normed space not containing `0` has finite Krasnoselskii
genus. -/
theorem krasnoselskiiGenus_lt_top_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) (h0 : (0 : E) ∉ K) :
    krasnoselskiiGenus K < ⊤ := by
  have hex : ∀ x ∈ K, ∃ L : E →L[ℝ] ℝ, L x ≠ 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    obtain ⟨L, -, hLx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx0)
    exact ⟨L, by rw [hLx]; exact norm_ne_zero_iff.mpr hx0⟩
  choose L hL using fun x : K ↦ hex x.val x.property
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ {y : E | L x y ≠ 0})
    (fun x ↦ isOpen_ne.preimage (L x).continuous) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hL ⟨y, hy⟩⟩
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hmap : HasOddNonzeroMap K t.card :=
    ⟨fun y i ↦ L (e i).val y, (continuous_pi fun i ↦ (L (e i).val).continuous).continuousOn,
      fun _ _ ↦ funext fun _ ↦ by simp, fun y hy h0y ↦ by
        obtain ⟨x, hxt, hyUx⟩ := mem_iUnion₂.mp (ht hy)
        have hval := congrFun h0y (e.symm ⟨x, hxt⟩)
        simp only [Equiv.apply_symm_apply, Pi.zero_apply] at hval; exact hyUx hval⟩
  exact (krasnoselskiiGenus_le_natCast_iff.mpr hmap).trans_lt (ENat.natCast_lt_top t.card)

/-- **Neighborhood stability of the Krasnoselskii genus.** For every compact symmetric set `K` not
containing `0` in a real normed space, there exists `δ > 0` such that `Metric.thickening δ K` is
open and symmetric, its closure avoids `0`, and
`krasnoselskiiGenus (closure (Metric.thickening δ K)) = krasnoselskiiGenus K`. -/
theorem exists_isOpen_superset_krasnoselskiiGenus_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) (hK_symm : IsSymmetric K)
    (h0 : (0 : E) ∉ K) :
    ∃ δ > 0, IsOpen (thickening δ K) ∧ IsSymmetric (thickening δ K) ∧
      (0 : E) ∉ closure (thickening δ K) ∧
      krasnoselskiiGenus (closure (thickening δ K)) = krasnoselskiiGenus K := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · refine ⟨1, one_pos, ?_, ?_, ?_, ?_⟩ <;> simp [thickening_empty, isSymmetric_empty]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (krasnoselskiiGenus_lt_top_of_isCompact hK_comp h0).ne
  obtain ⟨f, hf_cont, hf_odd, hf_ne⟩ := krasnoselskiiGenus_le_natCast_iff.mp hn.ge
  obtain ⟨F, hF_cont, hF_odd, hF_eq⟩ :=
    exists_continuous_odd_extension hK_comp.isClosed hK_symm hf_cont hf_odd
  let W : Set E := {x : E | F x ≠ 0}
  have hW_open : IsOpen W := isOpen_ne.preimage hF_cont
  obtain ⟨ε, hε_pos, hε_sub⟩ := hK_comp.exists_thickening_subset_open hW_open
    fun x hx ↦ by rw [mem_ofPred_eq, hF_eq hx]; exact hf_ne x hx
  have hcl_sub : closure (thickening (ε / 2) K) ⊆ W :=
    (closure_thickening_subset_cthickening (ε / 2) K).trans <|
      (cthickening_subset_thickening' hε_pos (half_lt_self hε_pos) K).trans hε_sub
  have h0_not_W : (0 : E) ∉ W := fun h ↦
    h (eq_zero_of_neg_eq_self (by simpa only [neg_zero] using (hF_odd 0).symm))
  refine ⟨ε / 2, half_pos hε_pos, isOpen_thickening, hK_symm.thickening (ε / 2),
    fun h ↦ h0_not_W (hcl_sub h), le_antisymm ?_
      (krasnoselskiiGenus_mono ((self_subset_thickening (half_pos hε_pos) K).trans subset_closure))⟩
  rw [← hn, krasnoselskiiGenus_le_natCast_iff]
  exact ⟨F, hF_cont.continuousOn, fun x _ ↦ hF_odd x, fun x hx ↦ hcl_sub hx⟩

/-- Specialization of
`PaperLib.Analysis.CalculusOfVariations.exists_isOpen_superset_krasnoselskiiGenus_eq` to nonempty
compact symmetric sets expressed via `Metric.infDist`. -/
theorem exists_infDist_lt_krasnoselskiiGenus_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_symm : IsSymmetric K) (h0 : (0 : E) ∉ K) :
    ∃ δ > 0, IsOpen {x : E | infDist x K < δ} ∧ IsSymmetric {x : E | infDist x K < δ} ∧
      (0 : E) ∉ closure {x : E | infDist x K < δ} ∧
      krasnoselskiiGenus (closure {x : E | infDist x K < δ}) = krasnoselskiiGenus K := by
  obtain ⟨δ, hδ, hopen, hsymm, h0', hgen⟩ :=
    exists_isOpen_superset_krasnoselskiiGenus_eq hK_comp hK_symm h0
  have heq : {x : E | infDist x K < δ} = thickening δ K :=
    Set.ext fun _ ↦ (mem_thickening_iff_infDist_lt hK_ne).symm
  refine ⟨δ, hδ, ?_⟩; rw [heq]; exact ⟨hopen, hsymm, h0', hgen⟩

/-- **Dimension lower bound for the Krasnoselskii genus of a symmetric frontier.**
For any bounded symmetric open neighborhood `U` of `0` in a finite-dimensional real normed space
`V`, the Krasnoselskii genus of `frontier U` is at least `Module.finrank ℝ V`. -/
theorem finrank_le_krasnoselskiiGenus_frontier
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_symm : IsSymmetric U) (h0 : (0 : V) ∈ U) :
    (Module.finrank ℝ V : ℕ∞) ≤ krasnoselskiiGenus (frontier U) := by
  rw [krasnoselskiiGenus_def]; refine le_sInf ?_
  rintro _ ⟨n, rfl, f, hf_cont, hf_odd, hf_ne⟩
  rw [Nat.cast_le]; by_contra hlt
  obtain ⟨x, hx, hfx⟩ := borsuk_no_odd_map_frontier_of_finrank_lt hU_open hU_bdd hU_symm h0
    (not_le.mp hlt) hf_cont hf_odd
  exact hf_ne x hx hfx

/-- The Krasnoselskii genus of the sphere of positive radius `r` in `EuclideanSpace ℝ (Fin m)` is
exactly `m`. -/
theorem krasnoselskiiGenus_sphere (m : ℕ) {r : ℝ} (hr : 0 < r) :
    krasnoselskiiGenus (sphere (0 : EuclideanSpace ℝ (Fin m)) r) = (m : ℕ∞) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : sphere (0 : EuclideanSpace ℝ (Fin 0)) r = ∅ :=
      Set.ext fun x ↦ by simp [Subsingleton.elim x 0, hr.ne]
    rw [hemp, krasnoselskiiGenus_empty]; rfl
  · refine le_antisymm ?_ ?_
    · rw [krasnoselskiiGenus_le_natCast_iff]
      refine ⟨fun x i ↦ x i,
        (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous).continuousOn,
        fun _ _ ↦ rfl, fun x hx h0 ↦ ?_⟩
      have hx0 : x = 0 := by ext i; exact congrFun h0 i
      rw [mem_sphere_zero_iff_norm, hx0, norm_zero] at hx; exact hr.ne hx
    · have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨0, EuclideanSpace.single ⟨0, hm⟩ 1,
        fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h⟩⟩
      have hlb := finrank_le_krasnoselskiiGenus_frontier
        (U := ball (0 : EuclideanSpace ℝ (Fin m)) r) isOpen_ball isBounded_ball
        (isSymmetric_ball_zero r) (mem_ball_self hr)
      rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin m)) hr.ne', finrank_euclideanSpace_fin] at hlb

end KrasnoselskiiGenus

/-! ### Domain-authentic non-vacuity and non-tautology witnesses -/

section Witnesses

/-- On any nontrivial real normed space `E`, there exist both a nonempty symmetric set and a
nonempty non-symmetric set. -/
theorem exists_isSymmetric_and_not_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ A B : Set E, A.Nonempty ∧ IsSymmetric A ∧ B.Nonempty ∧ ¬ IsSymmetric B := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨ball (0 : E) 1, {v}, ⟨0, mem_ball_self zero_lt_one⟩, isSymmetric_ball_zero 1,
    ⟨v, mem_singleton v⟩, fun hsymm ↦ hv (eq_zero_of_neg_eq_self (hsymm v (mem_singleton v)))⟩

/-- On `EuclideanSpace ℝ (Fin 2)`, the unit sphere admits a continuous odd nonvanishing map into
`Fin 2 → ℝ`, while it admits no continuous odd nonvanishing map into `Fin 1 → ℝ`. -/
theorem exists_hasOddNonzeroMap_and_not_hasOddNonzeroMap :
    HasOddNonzeroMap (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 ∧
      ¬ HasOddNonzeroMap (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 := by
  have hgen := krasnoselskiiGenus_sphere 2 zero_lt_one
  refine ⟨krasnoselskiiGenus_le_natCast_iff.mp hgen.le, fun h1 ↦ ?_⟩
  have hle : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by
    rw [← hgen]; exact krasnoselskiiGenus_le_natCast_iff.mpr h1
  exact absurd (Nat.cast_le.mp hle) (by decide)

end Witnesses

end PaperLib.Analysis.CalculusOfVariations
