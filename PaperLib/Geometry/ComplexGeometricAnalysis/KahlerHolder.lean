/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAtlas
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.Holder.Localization
public import TauCeti.Analysis.Holder.MeanValue

/-!
# Manifold Hölder Banach Spaces and Chart-Transition Bounds

Given a finite holomorphic coordinate atlas `𝒜 : FiniteHolomorphicAtlas b M` on a compact complex
manifold `M` of complex dimension `m + 1`, this file constructs the global Hölder Banach spaces
`ManifoldHolder 𝒜 α` (`C^{0,α}(M)`) and `ManifoldC2Holder 𝒜 α` (`C^{2,α}(M)`) as closed
submodules of `PiLp 1` of partition-of-unity localizations `ρ_k • u`, and proves quantitative
`C⁰`, `C¹`, `C²`, and `C^{2,α}` chart-transition estimates.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.ManifoldHolder`
- `TauCeti.SmoothTwoForm.IsKahler.ManifoldC2Holder`
- `TauCeti.SmoothTwoForm.IsKahler.ManifoldHolder.exists_norm_ofChartHolder_le`
- `TauCeti.SmoothTwoForm.IsKahler.exists_chart_transition_bounds`
- `TauCeti.SmoothTwoForm.IsKahler.ManifoldC2Holder.contMDiff`
-/

public section
noncomputable section

open ContinuousLinearMap Filter Manifold Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Manifold NNReal Topology

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Compatible tuple helpers and `ManifoldHolder` -/

section HolderSpaces

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Closedness of the compatibility locus in any `PiLp 1` product of function spaces with
continuous point evaluation. -/
private lemma isClosed_compatible_tuples (𝒜 : FiniteHolomorphicAtlas b M)
    {F : Type*} [NormedAddCommGroup F] (eval : F → RealModel m → ℝ)
    (heval : ∀ η : RealModel m, Continuous (fun f : F ↦ eval f η)) :
    IsClosed {v : PiLp 1 (fun _ : Fin 𝒜.N ↦ F) |
      ∀ k ξ, eval (v k) ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ eval (v j))) ξ} := by
  have heq : {v : PiLp 1 (fun _ : Fin 𝒜.N ↦ F) |
      ∀ k ξ, eval (v k) ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ eval (v j))) ξ} =
      ⋂ k : Fin 𝒜.N, ⋂ ξ : RealModel m,
        {v | eval (v k) ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ eval (v j))) ξ} := by
    ext v; simp
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun ξ ↦ ?_
  have hproj (j : Fin 𝒜.N) (η : RealModel m) :
      Continuous (fun v : PiLp 1 (fun _ : Fin 𝒜.N ↦ F) ↦ eval (v j) η) :=
    (heval η).comp (PiLp.continuous_apply 1 (fun _ : Fin 𝒜.N ↦ F) j)
  refine isClosed_eq (hproj k ξ) ?_
  have hloc_fun :
      (fun v : PiLp 1 (fun _ : Fin 𝒜.N ↦ F) ↦
          𝒜.loc k (𝒜.reconstruct (fun j ↦ eval (v j))) ξ) =
        fun v ↦ 𝒜.partWeight k ξ *
          ∑ j : Fin 𝒜.N, (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source.indicator
            (fun y ↦ eval (v j) (𝒜.chartMap j y)) (𝒜.chartInv k ξ) := by
    funext v; rw [𝒜.loc_eq_partWeight_mul, 𝒜.reconstruct_apply]
  rw [hloc_fun]
  have hsum : Continuous (fun v : PiLp 1 (fun _ : Fin 𝒜.N ↦ F) ↦
      ∑ j : Fin 𝒜.N, (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source.indicator
        (fun y ↦ eval (v j) (𝒜.chartMap j y)) (𝒜.chartInv k ξ)) := by
    refine Finset.induction_on (Finset.univ : Finset (Fin 𝒜.N)) (by simpa using continuous_const)
      fun j s hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]
    refine Continuous.add ?_ ih
    by_cases hsrc : 𝒜.chartInv k ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source
    · simp_rw [indicator_of_mem hsrc]; exact hproj j _
    · simp_rw [indicator_of_notMem hsrc]; exact continuous_const
  exact continuous_const.mul hsum

/-- Compatible tuples of `HolderSpace α (RealModel m) ℝ` chart localizations forming a closed
submodule of `PiLp 1`. -/
@[expose] def manifoldHolderSubmodule (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) :
    Submodule ℝ (PiLp 1 fun _ : Fin 𝒜.N ↦ HolderSpace α (RealModel m) ℝ) where
  carrier := {v | ∀ (k : Fin 𝒜.N) (ξ : RealModel m),
    v k ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ v j)) ξ}
  zero_mem' := fun k ξ ↦ by
    have hrec : 𝒜.reconstruct (fun _ ↦ (0 : RealModel m → ℝ)) = 0 := funext 𝒜.reconstruct_zero
    change (0 : ℝ) = 𝒜.loc k (𝒜.reconstruct (fun _ ↦ (0 : RealModel m → ℝ))) ξ
    rw [hrec, 𝒜.loc_zero]
  add_mem' := fun {v w} hv hw k ξ ↦ by
    have hrec : 𝒜.reconstruct (fun j η ↦ (v j : RealModel m → ℝ) η + (w j : RealModel m → ℝ) η) =
        fun x ↦ 𝒜.reconstruct (fun j ↦ v j) x + 𝒜.reconstruct (fun j ↦ w j) x :=
      funext (𝒜.reconstruct_add (fun j ↦ v j) (fun j ↦ w j))
    change (v k : RealModel m → ℝ) ξ + (w k : RealModel m → ℝ) ξ =
      𝒜.loc k (𝒜.reconstruct (fun j η ↦ (v j : RealModel m → ℝ) η + (w j : RealModel m → ℝ) η)) ξ
    rw [hrec, 𝒜.loc_add, ← hv k ξ, ← hw k ξ]
  smul_mem' := fun c {v} hv k ξ ↦ by
    have hrec : 𝒜.reconstruct (fun j η ↦ c * (v j : RealModel m → ℝ) η) =
        fun x ↦ c * 𝒜.reconstruct (fun j ↦ v j) x :=
      funext (𝒜.reconstruct_smul c (fun j ↦ v j))
    change c * (v k : RealModel m → ℝ) ξ =
      𝒜.loc k (𝒜.reconstruct (fun j η ↦ c * (v j : RealModel m → ℝ) η)) ξ
    rw [hrec, 𝒜.loc_smul, ← hv k ξ]

theorem isClosed_manifoldHolderSubmodule (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) :
    IsClosed (manifoldHolderSubmodule 𝒜 α :
      Set (PiLp 1 fun _ : Fin 𝒜.N ↦ HolderSpace α (RealModel m) ℝ)) :=
  isClosed_compatible_tuples 𝒜 (fun f : HolderSpace α (RealModel m) ℝ ↦ (f : RealModel m → ℝ))
    fun η ↦ (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa [Real.norm_eq_abs] using (f - g).norm_apply_le η).continuous

/-- The Banach space `C^{0,α}(M)` of globally `α`-Hölder functions on `M`, normed by the `ℓ¹` sum
of `HolderSpace` norms of their partition-of-unity localizations. -/
@[expose] def ManifoldHolder (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) : Type _ :=
  manifoldHolderSubmodule 𝒜 α

namespace ManifoldHolder

variable {𝒜 : FiniteHolomorphicAtlas b M} {α : ℝ≥0}

instance : NormedAddCommGroup (ManifoldHolder 𝒜 α) :=
  inferInstanceAs (NormedAddCommGroup (manifoldHolderSubmodule 𝒜 α))

instance : NormedSpace ℝ (ManifoldHolder 𝒜 α) :=
  inferInstanceAs (NormedSpace ℝ (manifoldHolderSubmodule 𝒜 α))

instance : CompleteSpace (ManifoldHolder 𝒜 α) :=
  (isClosed_manifoldHolderSubmodule 𝒜 α).completeSpace_coe

instance : CoeFun (ManifoldHolder 𝒜 α) (fun _ ↦ M → ℝ) :=
  ⟨fun f x ↦ 𝒜.reconstruct (fun j ↦ f.val j) x⟩

/-- The `k`-th localized component `ρ_k • f` in `HolderSpace α (RealModel m) ℝ`. -/
@[expose] def comp (f : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) : HolderSpace α (RealModel m) ℝ :=
  f.val.ofLp k

theorem comp_apply (f : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) (ξ : RealModel m) :
    f.comp k ξ = 𝒜.loc k f ξ :=
  f.property k ξ

theorem tsupport_comp_subset (f : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) :
    tsupport (f.comp k : RealModel m → ℝ) ⊆ closedBall (𝒜.center k) (𝒜.rad k / 2) := by
  have h : (f.comp k : RealModel m → ℝ) = 𝒜.loc k f := funext (f.comp_apply k)
  rw [h]
  exact 𝒜.tsupport_loc_subset k f

theorem norm_eq (f : ManifoldHolder 𝒜 α) : ‖f‖ = ∑ k : Fin 𝒜.N, ‖f.comp k‖ := by
  change ‖f.val‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

@[ext]
theorem ext {f g : ManifoldHolder 𝒜 α} (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  apply PiLp.ext
  intro k
  ext ξ
  change f.comp k ξ = g.comp k ξ
  rw [f.comp_apply, g.comp_apply, funext h]

@[simp] theorem zero_apply (x : M) : (0 : ManifoldHolder 𝒜 α) x = 0 :=
  𝒜.reconstruct_zero x

@[simp] theorem add_apply (f g : ManifoldHolder 𝒜 α) (x : M) : (f + g) x = f x + g x :=
  𝒜.reconstruct_add (fun j ↦ f.val j) (fun j ↦ g.val j) x

@[simp] theorem sub_apply (f g : ManifoldHolder 𝒜 α) (x : M) : (f - g) x = f x - g x :=
  𝒜.reconstruct_sub (fun j ↦ f.val j) (fun j ↦ g.val j) x

@[simp] theorem neg_apply (f : ManifoldHolder 𝒜 α) (x : M) : (-f) x = -(f x) :=
  𝒜.reconstruct_neg (fun j ↦ f.val j) x

@[simp] theorem smul_apply (c : ℝ) (f : ManifoldHolder 𝒜 α) (x : M) : (c • f) x = c * f x :=
  𝒜.reconstruct_smul c (fun j ↦ f.val j) x

@[simp] theorem comp_add (f g : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) :
    (f + g).comp k = f.comp k + g.comp k := rfl

@[simp] theorem comp_sub (f g : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) :
    (f - g).comp k = f.comp k - g.comp k := rfl

@[simp] theorem comp_smul (c : ℝ) (f : ManifoldHolder 𝒜 α) (k : Fin 𝒜.N) :
    (c • f).comp k = c • f.comp k := rfl

theorem abs_apply_le (f : ManifoldHolder 𝒜 α) (x : M) : |f x| ≤ ‖f‖ := by
  rw [norm_eq]
  change |𝒜.reconstruct (fun j ↦ f.comp j) x| ≤ _
  rw [𝒜.reconstruct_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h]
    simpa [Real.norm_eq_abs] using (f.comp k).norm_apply_le (𝒜.chartMap k x)
  · rw [indicator_of_notMem h, abs_zero]
    exact norm_nonneg _

/-- Construct an element of `ManifoldHolder 𝒜 α` from a function `f : M → ℝ` whose localizations
`𝒜.loc k f` are bounded and `α`-Hölder on `RealModel m`. -/
def ofLoc (f : M → ℝ) (hloc : ∀ k : Fin 𝒜.N,
    Continuous (𝒜.loc k f) ∧ (∃ C, ∀ ξ, |𝒜.loc k f ξ| ≤ C) ∧ MemHolder α (𝒜.loc k f)) :
    ManifoldHolder 𝒜 α :=
  let v : Fin 𝒜.N → HolderSpace α (RealModel m) ℝ := fun k ↦
    HolderSpace.ofBoundedContinuousFunction
      (.ofNormedAddCommGroup (𝒜.loc k f) (hloc k).1 (hloc k).2.1.choose
        (fun ξ ↦ by simpa [Real.norm_eq_abs] using (hloc k).2.1.choose_spec ξ))
      (hloc k).2.2
  ⟨WithLp.toLp 1 v, fun k ξ ↦ by
    have hcoe (j : Fin 𝒜.N) (η : RealModel m) : v j η = 𝒜.loc j f η :=
      HolderSpace.ofBoundedContinuousFunction_apply _ _ η
    have hrec : 𝒜.reconstruct (fun j ↦ (v j : RealModel m → ℝ)) = f :=
      funext fun x ↦ (𝒜.reconstruct_congr hcoe x).trans (𝒜.reconstruct_loc f x)
    change v k ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ (v j : RealModel m → ℝ))) ξ
    rw [hcoe k ξ, hrec]⟩

@[simp]
theorem ofLoc_apply (f : M → ℝ) (hloc) (x : M) : ofLoc (𝒜 := 𝒜) (α := α) f hloc x = f x := by
  change 𝒜.reconstruct _ x = f x
  refine (𝒜.reconstruct_congr (fun j η ↦ ?_) x).trans (𝒜.reconstruct_loc f x)
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ η

/-- Construct an element of `ManifoldHolder 𝒜 α` (for `0 < α ≤ 1`) from local boundedness and
`α`-Hölder continuity on each `3/4`-radius coordinate ball. -/
def ofChartHolder (f : M → ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_bdd : ∀ k : Fin 𝒜.N, ∃ C : ℝ≥0,
      ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4), |f (𝒜.chartInv k ξ)| ≤ C)
    (hf_hol : ∀ k : Fin 𝒜.N, ∃ H : ℝ≥0,
      HolderOnWith H α (fun ξ ↦ f (𝒜.chartInv k ξ)) (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) :
    ManifoldHolder 𝒜 α :=
  ofLoc f fun k ↦ by
    have hρ_cd : ContDiff ℝ 1 (𝒜.partWeight k) := (𝒜.contDiff_partWeight k).of_le (by simp)
    have hρ_cpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    obtain ⟨Z, hZ_hol, hZ_bdd⟩ :=
      hρ_cd.exists_holderWith_and_norm_le_of_hasCompactSupport hρ_cpt hα1
    obtain ⟨C, hC⟩ := hf_bdd k
    obtain ⟨H, hH⟩ := hf_hol k
    have hsub : tsupport (𝒜.partWeight k) ⊆ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
      (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith [𝒜.rad_pos k]))
    have h0 : ∀ ξ ∉ ball (𝒜.center k) (3 * 𝒜.rad k / 4), 𝒜.partWeight k ξ = 0 :=
      fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hsub h)
    have hloc_eq : 𝒜.loc k f = fun ξ ↦ 𝒜.partWeight k ξ * f (𝒜.chartInv k ξ) :=
      funext (𝒜.loc_eq_partWeight_mul k f)
    have hhol : HolderWith (Z * H + C * Z) α (𝒜.loc k f) := by
      rw [hloc_eq]
      simpa only [smul_eq_mul] using hZ_hol.smul_of_eq_zero hH hZ_bdd
        (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hC ξ hξ) h0
    refine ⟨hhol.continuous hα0, ⟨Z * C, fun ξ ↦ ?_⟩, ⟨_, hhol⟩⟩
    rw [hloc_eq, abs_mul]
    by_cases hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    · exact mul_le_mul (by simpa [Real.norm_eq_abs] using hZ_bdd ξ) (hC ξ hξ)
        (abs_nonneg _) Z.coe_nonneg
    · rw [h0 ξ hξ, abs_zero, zero_mul]; positivity

@[simp]
theorem ofChartHolder_apply (f : M → ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hf_bdd hf_hol) (x : M) :
    ofChartHolder (𝒜 := 𝒜) f hα0 hα1 hf_bdd hf_hol x = f x :=
  ofLoc_apply f _ x

/-- Quantitative norm bound for `ofChartHolder`: there exists a constant `C` depending only on
`𝒜` such that `‖ofChartHolder f‖ ≤ C * ∑ k, (M_k + H_k)`. -/
theorem exists_norm_ofChartHolder_le (𝒜 : FiniteHolomorphicAtlas b M) (hα1 : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (f : M → ℝ) (hα0 : 0 < α)
      (B H : Fin 𝒜.N → ℝ≥0)
      (hf_bdd : ∀ k, ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4), |f (𝒜.chartInv k ξ)| ≤ B k)
      (hf_hol : ∀ k, HolderOnWith (H k) α (fun ξ ↦ f (𝒜.chartInv k ξ))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4))),
      ‖ofChartHolder (𝒜 := 𝒜) f hα0 hα1 (fun k ↦ ⟨B k, hf_bdd k⟩) (fun k ↦ ⟨H k, hf_hol k⟩)‖ ≤
        C * ∑ k : Fin 𝒜.N, ((B k : ℝ) + H k) := by
  have hZ : ∀ k : Fin 𝒜.N, ∃ Z : ℝ≥0, HolderWith Z α (𝒜.partWeight k) ∧
      ∀ ξ, ‖𝒜.partWeight k ξ‖ ≤ Z := fun k ↦ by
    have hρ_cd : ContDiff ℝ 1 (𝒜.partWeight k) := (𝒜.contDiff_partWeight k).of_le (by simp)
    have hρ_cpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    exact hρ_cd.exists_holderWith_and_norm_le_of_hasCompactSupport hρ_cpt hα1
  choose Z hZ_hol hZ_bdd using hZ
  let Zmax : ℝ≥0 := ∑ k : Fin 𝒜.N, Z k
  have hZk (k : Fin 𝒜.N) : Z k ≤ Zmax :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)
  refine ⟨2 * Zmax, fun f hα0 B H hf_bdd hf_hol ↦ ?_⟩
  let g := ofChartHolder (𝒜 := 𝒜) f hα0 hα1 (fun k ↦ ⟨B k, hf_bdd k⟩) (fun k ↦ ⟨H k, hf_hol k⟩)
  have hg_eq : (g : M → ℝ) = f := funext (ofChartHolder_apply f hα0 hα1 _ _)
  rw [norm_eq]
  have hterm (k : Fin 𝒜.N) : ‖g.comp k‖ ≤ 2 * (Zmax : ℝ) * ((B k : ℝ) + H k) := by
    have hsub : tsupport (𝒜.partWeight k) ⊆ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
      (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith [𝒜.rad_pos k]))
    have h0 : ∀ ξ ∉ ball (𝒜.center k) (3 * 𝒜.rad k / 4), 𝒜.partWeight k ξ = 0 :=
      fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hsub h)
    have hcoe : (g.comp k : RealModel m → ℝ) = fun ξ ↦ 𝒜.partWeight k ξ * f (𝒜.chartInv k ξ) := by
      ext ξ
      rw [g.comp_apply, hg_eq, 𝒜.loc_eq_partWeight_mul]
    have hhol : HolderWith (Z k * H k + B k * Z k) α (g.comp k : RealModel m → ℝ) := by
      rw [hcoe]
      simpa only [smul_eq_mul] using (hZ_hol k).smul_of_eq_zero (hf_hol k) (hZ_bdd k)
        (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hf_bdd k ξ hξ) h0
    have hsup : ‖(g.comp k).toBoundedContinuousFunction‖ ≤ (Z k : ℝ) * B k := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun ξ ↦ ?_
      rw [show (g.comp k).toBoundedContinuousFunction ξ = (g.comp k : RealModel m → ℝ) ξ from
        congrFun (HolderSpace.coe_toBoundedContinuousFunction _) ξ, hcoe, Real.norm_eq_abs, abs_mul]
      by_cases hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      · exact mul_le_mul (by simpa [Real.norm_eq_abs] using hZ_bdd k ξ) (hf_bdd k ξ hξ)
          (abs_nonneg _) (Z k).coe_nonneg
      · rw [h0 ξ hξ, abs_zero, zero_mul]; positivity
    have hnn : (nnHolderNorm α ((g.comp k).toBoundedContinuousFunction : RealModel m → ℝ) : ℝ) ≤
        (Z k : ℝ) * H k + (B k : ℝ) * Z k := by
      rw [HolderSpace.coe_toBoundedContinuousFunction]
      exact_mod_cast hhol.nnholderNorm_le
    rw [HolderSpace.norm_def]
    have hZkR : (Z k : ℝ) ≤ Zmax := by exact_mod_cast hZk k
    nlinarith [(B k).coe_nonneg, (H k).coe_nonneg, (Z k).coe_nonneg]
  calc ∑ k : Fin 𝒜.N, ‖g.comp k‖
      ≤ ∑ k : Fin 𝒜.N, 2 * (Zmax : ℝ) * ((B k : ℝ) + H k) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((2 * Zmax : ℝ≥0) : ℝ) * ∑ k : Fin 𝒜.N, ((B k : ℝ) + H k) := by
        rw [← Finset.mul_sum]; push_cast; rfl

/-- Embed a smooth function on `M` into `ManifoldHolder 𝒜 α` (for `α ≤ 1`). -/
def ofSmooth (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hα : α ≤ 1) : ManifoldHolder 𝒜 α :=
  ofLoc f fun k ↦ by
    have hcd_ball : ContDiffOn ℝ ∞ (fun ξ ↦ f (𝒜.chartInv k ξ))
        (ball (𝒜.center k) (𝒜.rad k)) :=
      contMDiffOn_iff_contDiffOn.1
        (f.contMDiff.comp_contMDiffOn ((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall))
    have hloc_eq : 𝒜.loc k f = fun ξ ↦ 𝒜.partWeight k ξ * f (𝒜.chartInv k ξ) :=
      funext (𝒜.loc_eq_partWeight_mul k f)
    have hts : tsupport (𝒜.partWeight k) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
      (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith [𝒜.rad_pos k]))
    have hcd : ContDiff ℝ 1 (𝒜.loc k f) := by
      rw [hloc_eq]
      exact (hcd_ball.of_le (by simp)).contDiff_smul_of_tsupport_subset isOpen_ball
        ((𝒜.contDiff_partWeight k).of_le (by simp)).contDiffOn hts
    have hcpt : HasCompactSupport (𝒜.loc k f) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_loc_subset k f))
    obtain ⟨C, hhol, hbdd⟩ := hcd.exists_holderWith_and_norm_le_of_hasCompactSupport hcpt hα
    exact ⟨hcd.continuous, ⟨C, fun ξ ↦ by simpa [Real.norm_eq_abs] using hbdd ξ⟩, ⟨C, hhol⟩⟩

@[simp]
theorem ofSmooth_apply (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hα : α ≤ 1) (x : M) :
    ofSmooth (𝒜 := 𝒜) f hα x = f x :=
  ofLoc_apply f _ x

end ManifoldHolder

/-! ### Part 2: The `C^{2,α}` Banach space `ManifoldC2Holder` -/

/-- Compatible tuples of `CkHolderSpace 2 α (RealModel m) ℝ` chart localizations forming a closed
submodule of `PiLp 1`. -/
@[expose] def manifoldC2HolderSubmodule (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) :
    Submodule ℝ (PiLp 1 fun _ : Fin 𝒜.N ↦ CkHolderSpace 2 α (RealModel m) ℝ) where
  carrier := {v | ∀ (k : Fin 𝒜.N) (ξ : RealModel m),
    v k ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ v j)) ξ}
  zero_mem' := fun k ξ ↦ by
    have h0 (j : Fin 𝒜.N) (η : RealModel m) :
        ((0 : PiLp 1 fun _ : Fin 𝒜.N ↦ CkHolderSpace 2 α (RealModel m) ℝ).ofLp j) η = 0 := by
      change (0 : CkHolderSpace 2 α (RealModel m) ℝ) η = 0
      rw [CkHolderSpace.coe_zero]; rfl
    have hrec : 𝒜.reconstruct (fun j ↦
        ⇑((0 : PiLp 1 fun _ : Fin 𝒜.N ↦ CkHolderSpace 2 α (RealModel m) ℝ).ofLp j)) = 0 :=
      funext fun x ↦ (𝒜.reconstruct_congr h0 x).trans (𝒜.reconstruct_zero x)
    rw [h0 k ξ, hrec, 𝒜.loc_zero]
  add_mem' := fun {v w} hv hw k ξ ↦ by
    have hadd (j : Fin 𝒜.N) (η : RealModel m) :
        ((v + w).ofLp j) η = v.ofLp j η + w.ofLp j η := by
      change (v.ofLp j + w.ofLp j) η = _
      rw [CkHolderSpace.coe_add]; rfl
    have hrec : 𝒜.reconstruct (fun j ↦ ⇑((v + w).ofLp j)) =
        fun x ↦ 𝒜.reconstruct (fun j ↦ ⇑(v.ofLp j)) x +
          𝒜.reconstruct (fun j ↦ ⇑(w.ofLp j)) x :=
      funext fun x ↦ (𝒜.reconstruct_congr hadd x).trans (𝒜.reconstruct_add _ _ x)
    rw [hadd k ξ, hrec, 𝒜.loc_add, ← hv k ξ, ← hw k ξ]
  smul_mem' := fun c {v} hv k ξ ↦ by
    have hsmul (j : Fin 𝒜.N) (η : RealModel m) : ((c • v).ofLp j) η = c * v.ofLp j η := by
      change (c • v.ofLp j) η = _
      rw [CkHolderSpace.coe_smul]; rfl
    have hrec : 𝒜.reconstruct (fun j ↦ ⇑((c • v).ofLp j)) =
        fun x ↦ c * 𝒜.reconstruct (fun j ↦ ⇑(v.ofLp j)) x :=
      funext fun x ↦ (𝒜.reconstruct_congr hsmul x).trans (𝒜.reconstruct_smul c _ x)
    rw [hsmul k ξ, hrec, 𝒜.loc_smul, ← hv k ξ]

theorem isClosed_manifoldC2HolderSubmodule (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) :
    IsClosed (manifoldC2HolderSubmodule 𝒜 α :
      Set (PiLp 1 fun _ : Fin 𝒜.N ↦ CkHolderSpace 2 α (RealModel m) ℝ)) :=
  isClosed_compatible_tuples 𝒜 (fun f : CkHolderSpace 2 α (RealModel m) ℝ ↦ (f : RealModel m → ℝ))
    fun η ↦ (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : (u - v) η = u η - v η := by
        rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp, CkHolderSpace.coe_add, Pi.add_apply,
          CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      simpa [Real.norm_eq_abs, hsub] using (u - v).norm_apply_le η).continuous

/-- The Banach space `C^{2,α}(M)` of twice continuously differentiable functions on `M` with
`α`-Hölder second derivatives, normed by the `ℓ¹` sum of `CkHolderSpace 2` norms of their
partition-of-unity localizations. -/
@[expose] def ManifoldC2Holder (𝒜 : FiniteHolomorphicAtlas b M) (α : ℝ≥0) : Type _ :=
  manifoldC2HolderSubmodule 𝒜 α

namespace ManifoldC2Holder

variable {𝒜 : FiniteHolomorphicAtlas b M} {α : ℝ≥0}

instance : NormedAddCommGroup (ManifoldC2Holder 𝒜 α) :=
  inferInstanceAs (NormedAddCommGroup (manifoldC2HolderSubmodule 𝒜 α))

instance : NormedSpace ℝ (ManifoldC2Holder 𝒜 α) :=
  inferInstanceAs (NormedSpace ℝ (manifoldC2HolderSubmodule 𝒜 α))

instance : CompleteSpace (ManifoldC2Holder 𝒜 α) :=
  (isClosed_manifoldC2HolderSubmodule 𝒜 α).completeSpace_coe

instance : CoeFun (ManifoldC2Holder 𝒜 α) (fun _ ↦ M → ℝ) :=
  ⟨fun u x ↦ 𝒜.reconstruct (fun j ↦ u.val j) x⟩

/-- The `k`-th localized component `ρ_k • u` in `CkHolderSpace 2 α (RealModel m) ℝ`. -/
@[expose] def comp (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) : CkHolderSpace 2 α (RealModel m) ℝ :=
  u.val.ofLp k

theorem comp_apply (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) (ξ : RealModel m) :
    u.comp k ξ = 𝒜.loc k u ξ :=
  u.property k ξ

theorem tsupport_comp_subset (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) :
    tsupport (u.comp k : RealModel m → ℝ) ⊆ closedBall (𝒜.center k) (𝒜.rad k / 2) := by
  have h : (u.comp k : RealModel m → ℝ) = 𝒜.loc k u := funext (u.comp_apply k)
  rw [h]
  exact 𝒜.tsupport_loc_subset k u

theorem norm_eq (u : ManifoldC2Holder 𝒜 α) : ‖u‖ = ∑ k : Fin 𝒜.N, ‖u.comp k‖ := by
  change ‖u.val‖ = _
  rw [PiLp.norm_eq_of_L1]
  rfl

@[ext]
theorem ext {u v : ManifoldC2Holder 𝒜 α} (h : ∀ x, u x = v x) : u = v := by
  apply Subtype.ext
  apply PiLp.ext
  intro k
  ext ξ
  change u.comp k ξ = v.comp k ξ
  rw [u.comp_apply, v.comp_apply, funext h]

@[simp] theorem zero_apply (x : M) : (0 : ManifoldC2Holder 𝒜 α) x = 0 := by
  change 𝒜.reconstruct _ x = 0
  refine (𝒜.reconstruct_congr (fun j η ↦ ?_) x).trans (𝒜.reconstruct_zero x)
  change (0 : CkHolderSpace 2 α (RealModel m) ℝ) η = 0
  rw [CkHolderSpace.coe_zero]; rfl

@[simp] theorem add_apply (u v : ManifoldC2Holder 𝒜 α) (x : M) : (u + v) x = u x + v x := by
  change 𝒜.reconstruct _ x = _
  refine (𝒜.reconstruct_congr (fun j η ↦ ?_) x).trans (𝒜.reconstruct_add _ _ x)
  change (u.comp j + v.comp j) η = u.comp j η + v.comp j η
  rw [CkHolderSpace.coe_add]; rfl

@[simp] theorem smul_apply (c : ℝ) (u : ManifoldC2Holder 𝒜 α) (x : M) :
    (c • u) x = c * u x := by
  change 𝒜.reconstruct _ x = _
  refine (𝒜.reconstruct_congr (fun j η ↦ ?_) x).trans (𝒜.reconstruct_smul c _ x)
  change (c • u.comp j) η = c * u.comp j η
  rw [CkHolderSpace.coe_smul]; rfl

@[simp] theorem neg_apply (u : ManifoldC2Holder 𝒜 α) (x : M) : (-u) x = -(u x) := by
  have h : -u = (-1 : ℝ) • u := by simp
  rw [h, smul_apply]; ring

@[simp] theorem sub_apply (u v : ManifoldC2Holder 𝒜 α) (x : M) : (u - v) x = u x - v x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

@[simp] theorem comp_add (u v : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) :
    (u + v).comp k = u.comp k + v.comp k := rfl

@[simp] theorem comp_sub (u v : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) :
    (u - v).comp k = u.comp k - v.comp k := rfl

@[simp] theorem comp_smul (c : ℝ) (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N) :
    (c • u).comp k = c • u.comp k := rfl

theorem abs_apply_le (u : ManifoldC2Holder 𝒜 α) (x : M) : |u x| ≤ ‖u‖ := by
  rw [norm_eq]
  change |𝒜.reconstruct (fun j ↦ u.comp j) x| ≤ _
  rw [𝒜.reconstruct_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h]
    simpa [Real.norm_eq_abs] using (u.comp k).norm_apply_le (𝒜.chartMap k x)
  · rw [indicator_of_notMem h, abs_zero]
    exact norm_nonneg _

/-- Construct an element of `ManifoldC2Holder 𝒜 α` from a function `u : M → ℝ` whose localizations
`𝒜.loc k u` belong to `CkHolderSpace 2 α`. -/
def ofLoc (u : M → ℝ) (hloc : ∀ k : Fin 𝒜.N,
    ContDiff ℝ 2 (𝒜.loc k u) ∧
      (∀ i ≤ 2, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ i (𝒜.loc k u) ξ‖ ≤ C) ∧
      MemHolder α (iteratedFDeriv ℝ 2 (𝒜.loc k u))) :
    ManifoldC2Holder 𝒜 α :=
  let v : Fin 𝒜.N → CkHolderSpace 2 α (RealModel m) ℝ := fun k ↦
    CkHolderSpace.ofContDiff (𝒜.loc k u) (hloc k).1 (hloc k).2.1 (hloc k).2.2
  ⟨WithLp.toLp 1 v, fun k ξ ↦ by
    have hcoe (j : Fin 𝒜.N) (η : RealModel m) : v j η = 𝒜.loc j u η :=
      congrFun (CkHolderSpace.coe_ofContDiff _ _ _ _) η
    have hrec : 𝒜.reconstruct (fun j ↦ (v j : RealModel m → ℝ)) = u :=
      funext fun x ↦ (𝒜.reconstruct_congr hcoe x).trans (𝒜.reconstruct_loc u x)
    change v k ξ = 𝒜.loc k (𝒜.reconstruct (fun j ↦ (v j : RealModel m → ℝ))) ξ
    rw [hcoe k ξ, hrec]⟩

@[simp]
theorem ofLoc_apply (u : M → ℝ) (hloc) (x : M) : ofLoc (𝒜 := 𝒜) (α := α) u hloc x = u x := by
  change 𝒜.reconstruct _ x = u x
  refine (𝒜.reconstruct_congr (fun j η ↦ ?_) x).trans (𝒜.reconstruct_loc u x)
  exact congrFun (CkHolderSpace.coe_ofContDiff _ _ _ _) η

/-- Embed a smooth function on `M` into `ManifoldC2Holder 𝒜 α` (for `α ≤ 1`). -/
def ofSmooth (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hα : α ≤ 1) : ManifoldC2Holder 𝒜 α :=
  ofLoc u fun k ↦ by
    have hcd_ball : ContDiffOn ℝ ∞ (fun ξ ↦ u (𝒜.chartInv k ξ))
        (ball (𝒜.center k) (𝒜.rad k)) :=
      contMDiffOn_iff_contDiffOn.1
        (u.contMDiff.comp_contMDiffOn ((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall))
    have hloc_eq : 𝒜.loc k u = fun ξ ↦ 𝒜.partWeight k ξ * u (𝒜.chartInv k ξ) :=
      funext (𝒜.loc_eq_partWeight_mul k u)
    have hts : tsupport (𝒜.partWeight k) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
      (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith [𝒜.rad_pos k]))
    have hcd : ContDiff ℝ ∞ (𝒜.loc k u) := by
      rw [hloc_eq]
      exact hcd_ball.contDiff_smul_of_tsupport_subset isOpen_ball
        (𝒜.contDiff_partWeight k).contDiffOn hts
    have hcpt : HasCompactSupport (𝒜.loc k u) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_loc_subset k u))
    have hbdd (i : ℕ) (_ : i ≤ 2) :
        ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ i (𝒜.loc k u) ξ‖ ≤ C := by
      have hci : Continuous (fun ξ ↦ ‖iteratedFDeriv ℝ i (𝒜.loc k u) ξ‖) :=
        (hcd.continuous_iteratedFDeriv (by simp)).norm
      have hcpti : HasCompactSupport (iteratedFDeriv ℝ i (𝒜.loc k u)) := hcpt.iteratedFDeriv i
      obtain ⟨C, hC⟩ := hcpti.bddAbove_image hci.continuousOn
      refine ⟨max C 0, fun ξ ↦ ?_⟩
      by_cases hξ : ξ ∈ tsupport (iteratedFDeriv ℝ i (𝒜.loc k u))
      · exact (hC ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero]
        exact le_max_right _ _
    have hcd2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 (𝒜.loc k u)) :=
      hcd.iteratedFDeriv_right (by simp)
    obtain ⟨H, hH, -⟩ :=
      hcd2.exists_holderWith_and_norm_le_of_hasCompactSupport (hcpt.iteratedFDeriv 2) hα
    exact ⟨hcd.of_le (by simp), hbdd, ⟨H, hH⟩⟩

@[simp]
theorem ofSmooth_apply (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hα : α ≤ 1) (x : M) :
    ofSmooth (𝒜 := 𝒜) u hα x = u x :=
  ofLoc_apply u _ x

/-- Forgetful inclusion `ManifoldC2Holder 𝒜 α → ManifoldHolder 𝒜 α` (for `α ≤ 1`). -/
def toManifoldHolder (hα : α ≤ 1) (u : ManifoldC2Holder 𝒜 α) : ManifoldHolder 𝒜 α :=
  ManifoldHolder.ofLoc u fun k ↦ by
    have hcoe : 𝒜.loc k u = (u.comp k : RealModel m → ℝ) := funext fun ξ ↦ (u.comp_apply k ξ).symm
    rw [hcoe]
    have hhol : HolderWith (3 * ‖u.comp k‖₊) α (u.comp k : RealModel m → ℝ) := by
      refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      have h := ((u.comp k).holderWith_iteratedFDeriv_of_le hα (Nat.zero_le 2)).dist_le x y
      have heq := (continuousMultilinearCurryFin0 ℝ (RealModel m) ℝ).isometry.dist_eq
        (iteratedFDeriv ℝ 0 (u.comp k : RealModel m → ℝ) x)
        (iteratedFDeriv ℝ 0 (u.comp k : RealModel m → ℝ) y)
      simpa [continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using heq.trans_le h
    exact ⟨(u.comp k).contDiff.continuous,
      ⟨‖u.comp k‖, fun ξ ↦ by simpa [Real.norm_eq_abs] using (u.comp k).norm_apply_le ξ⟩,
      ⟨_, hhol⟩⟩

@[simp]
theorem toManifoldHolder_apply (hα : α ≤ 1) (u : ManifoldC2Holder 𝒜 α) (x : M) :
    u.toManifoldHolder hα x = u x :=
  ManifoldHolder.ofLoc_apply u _ x

/-- Construct an element of `ManifoldC2Holder 𝒜 α` from local `C²` chart data on each
`3/4`-radius ball with bounded jets and `α`-Hölder second derivatives. -/
def ofChartC2Holder (u : M → ℝ) (hα : α ≤ 1)
    (hcd : ∀ k : Fin 𝒜.N, ContDiffOn ℝ 2 (fun ξ ↦ u (𝒜.chartInv k ξ))
      (ball (𝒜.center k) (3 * 𝒜.rad k / 4)))
    (hbdd : ∀ k : Fin 𝒜.N, ∃ M : ℝ≥0, ∀ i ≤ 2,
      ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
        ‖iteratedFDeriv ℝ i (fun η ↦ u (𝒜.chartInv k η)) ξ‖ ≤ M)
    (hhol : ∀ k : Fin 𝒜.N, ∃ H : ℝ≥0,
      HolderOnWith H α (iteratedFDeriv ℝ 2 (fun η ↦ u (𝒜.chartInv k η)))
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) :
    ManifoldC2Holder 𝒜 α :=
  ofLoc u fun k ↦ by
    let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
    have hts : tsupport (𝒜.partWeight k) ⊆ S :=
      (𝒜.tsupport_partWeight_subset k).trans (closedBall_subset_ball (by linarith [𝒜.rad_pos k]))
    have hρ_cd : ContDiff ℝ (↑(2 : ℕ) + 1) (𝒜.partWeight k) :=
      (𝒜.contDiff_partWeight k).of_le (by simp)
    have hρ_cpt : HasCompactSupport (𝒜.partWeight k) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans (𝒜.tsupport_partWeight_subset k))
    have hρ_bdd_i (i : Fin 4) : ∃ N : ℝ≥0, ∀ ξ, ‖iteratedFDeriv ℝ i (𝒜.partWeight k) ξ‖ ≤ N := by
      have hci : Continuous (fun ξ ↦ ‖iteratedFDeriv ℝ i (𝒜.partWeight k) ξ‖) :=
        ((𝒜.contDiff_partWeight k).continuous_iteratedFDeriv (by simp)).norm
      obtain ⟨C, hC⟩ := (hρ_cpt.iteratedFDeriv (𝕜 := ℝ) (i : ℕ)).bddAbove_image hci.continuousOn
      refine ⟨C.toNNReal, fun ξ ↦ ?_⟩
      by_cases hξ : ξ ∈ tsupport (iteratedFDeriv ℝ i (𝒜.partWeight k))
      · exact (hC ⟨ξ, hξ, rfl⟩).trans (Real.le_coe_toNNReal C)
      · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero]
        exact NNReal.coe_nonneg _
    choose Nρ hNρ using hρ_bdd_i
    let N : ℝ≥0 := ∑ i : Fin 4, Nρ i
    have hN (i : ℕ) (hi : i ≤ 3) (ξ : RealModel m) :
        ‖iteratedFDeriv ℝ i (𝒜.partWeight k) ξ‖ ≤ N :=
      (hNρ ⟨i, by omega⟩ ξ).trans (by
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ zero_le)
          (Finset.mem_univ (⟨i, by omega⟩ : Fin 4)))
    obtain ⟨M₀, hM₀⟩ := hbdd k
    obtain ⟨H₀, hH₀⟩ := hhol k
    let c := CkHolderSpace.cutoff (k := 2) (α := α) (hcd k) hρ_cd isOpen_ball (convex_ball _ _)
      hts hα hM₀ hN hH₀
    have heq : 𝒜.loc k u = (c : RealModel m → ℝ) := by
      ext ξ
      dsimp only [c]
      rw [𝒜.loc_eq_partWeight_mul, CkHolderSpace.cutoff_apply, smul_eq_mul]
    rw [heq]
    exact ⟨c.contDiff, fun i hi ↦ ⟨‖c‖, fun ξ ↦ c.norm_iteratedFDeriv_apply_le hi ξ⟩,
      c.memHolder_iteratedFDeriv⟩

@[simp]
theorem ofChartC2Holder_apply (u : M → ℝ) (hα : α ≤ 1) (hcd hbdd hhol) (x : M) :
    ofChartC2Holder (𝒜 := 𝒜) u hα hcd hbdd hhol x = u x :=
  ofLoc_apply u _ x

end ManifoldC2Holder

end HolderSpaces

/-! ### Part 3: Quantitative chart-transition bounds and `C²` manifold regularity -/

section Transitions

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Smoothness of pulling a `C²` chart function supported in `closedBall (𝒜.center j) (𝒜.rad j / 2)`
from chart `j` into chart `k` on `ball (𝒜.center k) (3 * 𝒜.rad k / 4)`. -/
private lemma contDiffOn_pullLoc (𝒜 : FiniteHolomorphicAtlas b M) (j k : Fin 𝒜.N)
    {g : RealModel m → ℝ} (hg : ContDiff ℝ 2 g)
    (hg_ts : tsupport g ⊆ closedBall (𝒜.center j) (𝒜.rad j / 2)) :
    ContDiffOn ℝ 2 (𝒜.pullLoc j k g) (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
  let S : Set (RealModel m) := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  let Scl : Set (RealModel m) := closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)
  let W : Set (RealModel m) :=
    ball (𝒜.center k) (𝒜.rad k) ∩
      (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source
  have hScl_sub : Scl ⊆ ball (𝒜.center k) (𝒜.rad k) :=
    closedBall_subset_ball (by linarith [𝒜.rad_pos k])
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (𝒜.chartInv k) (ball (𝒜.center k) (𝒜.rad k)) :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono ball_subset_closedBall
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source (𝒜.pt j))
  let Bj : Set M := 𝒜.chartInv j '' closedBall (𝒜.center j) (𝒜.rad j / 2)
  have hBj_cpt : IsCompact Bj :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((𝒜.contMDiffOn_chartInv j).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j])))
  have hBj_src : Bj ⊆ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := by
    rintro _ ⟨η, hη, rfl⟩
    exact 𝒜.chartInv_mem_source j (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j]) hη)
  let K : Set (RealModel m) := Scl ∩ (𝒜.chartInv k) ⁻¹' Bj
  have hK_closed : IsClosed K := by
    have hcont_cl : ContinuousOn (𝒜.chartInv k) Scl :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]))
    exact hcont_cl.preimage_isClosed_of_isClosed isClosed_closedBall hBj_cpt.isClosed
  have hK_sub_W : K ⊆ W := fun ξ hξ ↦ ⟨hScl_sub hξ.1, hBj_src hξ.2⟩
  let T : RealModel m → RealModel m := fun ξ ↦ 𝒜.chartMap j (𝒜.chartInv k ξ)
  have hT_cd : ContDiffOn ℝ ∞ T W := by
    have h1 : ContMDiffOn 𝓘(ℝ, RealModel m) 𝓘(ℝ, E) ∞ (𝒜.chartInv k) W :=
      (𝒜.contMDiffOn_chartInv k).mono (fun ξ hξ ↦ ball_subset_closedBall hξ.1)
    exact contMDiffOn_iff_contDiffOn.1 ((𝒜.contMDiffOn_chartMap j).comp h1 fun ξ hξ ↦ hξ.2)
  have heq_W : EqOn (𝒜.pullLoc j k g) (g ∘ T) W := fun ξ hξ ↦ 𝒜.pullLoc_of_mem j k g hξ
  intro ξ hξ
  by_cases hξK : ξ ∈ K
  · have hW_nhds : W ∈ 𝓝 ξ := hW_open.mem_nhds (hK_sub_W hξK)
    have hev : 𝒜.pullLoc j k g =ᶠ[𝓝 ξ] (g ∘ T) := Filter.eventuallyEq_of_mem hW_nhds heq_W
    exact ((hg.contDiffAt.comp ξ
      ((hT_cd.of_le (by simp)).contDiffAt hW_nhds)).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hvan : 𝒜.pullLoc j k g =ᶠ[𝓝 ξ] 0 := by
      have hopen : IsOpen (S ∩ Kᶜ) := isOpen_ball.inter hK_closed.isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨hξ, hξK⟩] with η hη
      by_cases hW : η ∈ W
      · rw [𝒜.pullLoc_of_mem j k g hW]
        refine image_eq_zero_of_notMem_tsupport fun hts ↦ hη.2 ⟨ball_subset_closedBall hη.1, ?_⟩
        exact ⟨T η, hg_ts hts, 𝒜.chartInv_chartMap j hW.2⟩
      · exact 𝒜.pullLoc_of_notMem j k g hW
    exact (contDiffAt_const.congr_of_eventuallyEq hvan).contDiffWithinAt

/-- Pure bilinear operator-norm bound for the difference of two chain-rule second derivatives
`A_i(B_i u, B_i v) + C_i(D_i u v)`. -/
private lemma secondFDeriv_comp_sub_norm_le
    (W₁ W₂ A₁ A₂ : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ)
    (B₁ B₂ : RealModel m →L[ℝ] RealModel m)
    (C₁ C₂ : RealModel m →L[ℝ] ℝ)
    (D₁ D₂ : RealModel m →L[ℝ] RealModel m →L[ℝ] RealModel m)
    (hW₁ : ∀ u v, W₁ u v = A₁ (B₁ u) (B₁ v) + C₁ (D₁ u v))
    (hW₂ : ∀ u v, W₂ u v = A₂ (B₂ u) (B₂ v) + C₂ (D₂ u v))
    {G M KT Ma dα : ℝ}
    (hG0 : 0 ≤ G) (hM1 : 1 ≤ M) (hKT0 : 0 ≤ KT) (hMa0 : 0 ≤ Ma) (hdα0 : 0 ≤ dα)
    (hA₂ : ‖A₂‖ ≤ G) (hC₂ : ‖C₂‖ ≤ G)
    (hB₁ : ‖B₁‖ ≤ M) (hB₂ : ‖B₂‖ ≤ M) (hD₁ : ‖D₁‖ ≤ M)
    (hA : ‖A₁ - A₂‖ ≤ G * (Ma * dα)) (hC : ‖C₁ - C₂‖ ≤ (3 * G) * (Ma * dα))
    (hB : ‖B₁ - B₂‖ ≤ KT * dα) (hD : ‖D₁ - D₂‖ ≤ KT * dα) :
    ‖W₁ - W₂‖ ≤ (M ^ 2 * Ma + 2 * M ^ 2 * KT + M * Ma * 3 + M * KT) * G * dα := by
  have hM0 : 0 ≤ M := by linarith
  refine opNorm_le_bound _ (by positivity) fun u ↦
    opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [sub_apply]
  rw [hW₁ u v, hW₂ u v]
  have hsplit : (A₁ (B₁ u) (B₁ v) + C₁ (D₁ u v)) - (A₂ (B₂ u) (B₂ v) + C₂ (D₂ u v)) =
      (A₁ - A₂) (B₁ u) (B₁ v) + A₂ ((B₁ - B₂) u) (B₁ v) + A₂ (B₂ u) ((B₁ - B₂) v) +
        (C₁ - C₂) (D₁ u v) + C₂ ((D₁ - D₂) u v) := by
    simp only [sub_apply, map_sub]
    ring
  rw [hsplit]
  have hB₁u : ‖B₁ u‖ ≤ M * ‖u‖ :=
    (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg u))
  have hB₁v : ‖B₁ v‖ ≤ M * ‖v‖ :=
    (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg v))
  have hB₂u : ‖B₂ u‖ ≤ M * ‖u‖ :=
    (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg u))
  have hB12u : ‖(B₁ - B₂) u‖ ≤ KT * dα * ‖u‖ :=
    (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg u))
  have hB12v : ‖(B₁ - B₂) v‖ ≤ KT * dα * ‖v‖ :=
    (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  have hD₁uv : ‖D₁ u v‖ ≤ M * ‖u‖ * ‖v‖ :=
    (le_opNorm₂ _ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg u)) (norm_nonneg v))
  have hD12uv : ‖(D₁ - D₂) u v‖ ≤ KT * dα * ‖u‖ * ‖v‖ :=
    (le_opNorm₂ _ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg u)) (norm_nonneg v))
  have t1 : ‖(A₁ - A₂) (B₁ u) (B₁ v)‖ ≤ G * Ma * M ^ 2 * dα * ‖u‖ * ‖v‖ := by
    calc ‖(A₁ - A₂) (B₁ u) (B₁ v)‖
        ≤ ‖A₁ - A₂‖ * ‖B₁ u‖ * ‖B₁ v‖ := le_opNorm₂ _ _ _
      _ ≤ (G * (Ma * dα)) * (M * ‖u‖) * (M * ‖v‖) :=
          mul_le_mul (mul_le_mul hA hB₁u (norm_nonneg _) (by positivity))
            hB₁v (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : ‖A₂ ((B₁ - B₂) u) (B₁ v)‖ ≤ G * M * KT * dα * ‖u‖ * ‖v‖ := by
    calc ‖A₂ ((B₁ - B₂) u) (B₁ v)‖
        ≤ ‖A₂‖ * ‖(B₁ - B₂) u‖ * ‖B₁ v‖ := le_opNorm₂ _ _ _
      _ ≤ G * (KT * dα * ‖u‖) * (M * ‖v‖) :=
          mul_le_mul (mul_le_mul hA₂ hB12u (norm_nonneg _) hG0)
            hB₁v (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t3 : ‖A₂ (B₂ u) ((B₁ - B₂) v)‖ ≤ G * M * KT * dα * ‖u‖ * ‖v‖ := by
    calc ‖A₂ (B₂ u) ((B₁ - B₂) v)‖
        ≤ ‖A₂‖ * ‖B₂ u‖ * ‖(B₁ - B₂) v‖ := le_opNorm₂ _ _ _
      _ ≤ G * (M * ‖u‖) * (KT * dα * ‖v‖) :=
          mul_le_mul (mul_le_mul hA₂ hB₂u (norm_nonneg _) hG0)
            hB12v (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t4 : ‖(C₁ - C₂) (D₁ u v)‖ ≤ 3 * G * Ma * M * dα * ‖u‖ * ‖v‖ := by
    calc ‖(C₁ - C₂) (D₁ u v)‖
        ≤ ‖C₁ - C₂‖ * ‖D₁ u v‖ := le_opNorm _ _
      _ ≤ ((3 * G) * (Ma * dα)) * (M * ‖u‖ * ‖v‖) :=
          mul_le_mul hC hD₁uv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t5 : ‖C₂ ((D₁ - D₂) u v)‖ ≤ G * KT * dα * ‖u‖ * ‖v‖ := by
    calc ‖C₂ ((D₁ - D₂) u v)‖
        ≤ ‖C₂‖ * ‖(D₁ - D₂) u v‖ := le_opNorm _ _
      _ ≤ G * (KT * dα * ‖u‖ * ‖v‖) := mul_le_mul hC₂ hD12uv (norm_nonneg _) hG0
      _ = _ := by ring
  have hsum := norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le t1 t2) t3) t4) t5
  refine hsum.trans ?_
  have hfac : 0 ≤ G * KT * dα * ‖u‖ * ‖v‖ := by positivity
  have hM_le_M2 : M ≤ M ^ 2 := by nlinarith
  have hMM : G * M * KT * dα * ‖u‖ * ‖v‖ ≤ G * M ^ 2 * KT * dα * ‖u‖ * ‖v‖ := by
    have h := mul_le_mul_of_nonneg_right hM_le_M2 hfac
    have h1 : M * (G * KT * dα * ‖u‖ * ‖v‖) = G * M * KT * dα * ‖u‖ * ‖v‖ := by ring
    have h2 : M ^ 2 * (G * KT * dα * ‖u‖ * ‖v‖) = G * M ^ 2 * KT * dα * ‖u‖ * ‖v‖ := by ring
    rwa [h1, h2] at h
  have h1M : G * KT * dα * ‖u‖ * ‖v‖ ≤ G * M * KT * dα * ‖u‖ * ‖v‖ := by
    have h := mul_le_mul_of_nonneg_right hM1 hfac
    have h1 : 1 * (G * KT * dα * ‖u‖ * ‖v‖) = G * KT * dα * ‖u‖ * ‖v‖ := by ring
    have h2 : M * (G * KT * dα * ‖u‖ * ‖v‖) = G * M * KT * dα * ‖u‖ * ‖v‖ := by ring
    rwa [h1, h2] at h
  have htot : (M ^ 2 * Ma + 2 * M ^ 2 * KT + M * Ma * 3 + M * KT) * G * dα * ‖u‖ * ‖v‖ =
      G * Ma * M ^ 2 * dα * ‖u‖ * ‖v‖ + 2 * (G * M ^ 2 * KT * dα * ‖u‖ * ‖v‖) +
        3 * G * Ma * M * dα * ‖u‖ * ‖v‖ + G * M * KT * dα * ‖u‖ * ‖v‖ := by ring
  rw [htot]
  linarith

/-- Quantitative `C²` / `C^{2,α}` bounds for pulling a localized function `g` supported in
`closedBall (𝒜.center j) (𝒜.rad j / 2)` from chart `j` into chart `k` on
`ball (𝒜.center k) (3 * 𝒜.rad k / 4)`. -/
private lemma exists_pullLoc_bounds (𝒜 : FiniteHolomorphicAtlas b M) (j k : Fin 𝒜.N)
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ g : CkHolderSpace 2 α (RealModel m) ℝ,
      tsupport (g : RealModel m → ℝ) ⊆ closedBall (𝒜.center j) (𝒜.rad j / 2) →
      let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      let w := 𝒜.pullLoc j k g
      ContDiffOn ℝ 2 w S ∧
        (∀ ξ ∈ S, |w ξ| ≤ ‖g.iteratedFDeriv 0‖) ∧
        (∀ ξ ∈ S, ‖fderiv ℝ w ξ‖ ≤ C * ‖g.iteratedFDeriv 1‖) ∧
        (∀ ξ ∈ S, ‖iteratedFDeriv ℝ 2 w ξ‖ ≤
          C * (‖g.iteratedFDeriv 1‖ + ‖g.iteratedFDeriv 2‖)) ∧
        HolderOnWith (C * ‖g‖₊) α (iteratedFDeriv ℝ 2 w) S := by
  let S : Set (RealModel m) := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  let Scl : Set (RealModel m) := closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)
  let W : Set (RealModel m) :=
    ball (𝒜.center k) (𝒜.rad k) ∩
      (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source
  have hScl_sub : Scl ⊆ ball (𝒜.center k) (𝒜.rad k) :=
    closedBall_subset_ball (by linarith [𝒜.rad_pos k])
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (𝒜.chartInv k) (ball (𝒜.center k) (𝒜.rad k)) :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono ball_subset_closedBall
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source (𝒜.pt j))
  let Bj : Set M := 𝒜.chartInv j '' closedBall (𝒜.center j) (𝒜.rad j / 2)
  have hBj_cpt : IsCompact Bj :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((𝒜.contMDiffOn_chartInv j).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j])))
  have hBj_src : Bj ⊆ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := by
    rintro _ ⟨η, hη, rfl⟩
    exact 𝒜.chartInv_mem_source j (closedBall_subset_closedBall (by linarith [𝒜.rad_pos j]) hη)
  let K : Set (RealModel m) := Scl ∩ (𝒜.chartInv k) ⁻¹' Bj
  have hK_closed : IsClosed K := by
    have hcont_cl : ContinuousOn (𝒜.chartInv k) Scl :=
      (𝒜.contMDiffOn_chartInv k).continuousOn.mono
        (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]))
    exact hcont_cl.preimage_isClosed_of_isClosed isClosed_closedBall hBj_cpt.isClosed
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall _ _).of_isClosed_subset hK_closed inter_subset_left
  have hK_sub_W : K ⊆ W := fun ξ hξ ↦ ⟨hScl_sub hξ.1, hBj_src hξ.2⟩
  obtain ⟨δ0, hδ0, hthick0⟩ := hK_cpt.exists_thickening_subset_open hW_open hK_sub_W
  let δ : ℝ≥0 := ⟨min (δ0 / 4) 1, by positivity⟩
  have hδ_pos : (0 : ℝ) < δ := lt_min (by positivity) one_pos
  have hcl_thick : closure (thickening (2 * (δ : ℝ)) K) ⊆ W := by
    refine (closure_thickening_subset_cthickening _ _).trans ?_
    refine (cthickening_subset_thickening' hδ0 (by
      have : (δ : ℝ) ≤ δ0 / 4 := min_le_left _ _
      linarith) K).trans hthick0
  have hL_cpt : IsCompact (closure (thickening (2 * (δ : ℝ)) K)) :=
    (hK_cpt.isBounded.thickening).isCompact_closure
  let T : RealModel m → RealModel m := fun ξ ↦ 𝒜.chartMap j (𝒜.chartInv k ξ)
  have hT_cd : ContDiffOn ℝ ∞ T W := by
    have h1 : ContMDiffOn 𝓘(ℝ, RealModel m) 𝓘(ℝ, E) ∞ (𝒜.chartInv k) W :=
      (𝒜.contMDiffOn_chartInv k).mono (fun ξ hξ ↦ ball_subset_closedBall hξ.1)
    exact contMDiffOn_iff_contDiffOn.1 ((𝒜.contMDiffOn_chartMap j).comp h1 fun ξ hξ ↦ hξ.2)
  let Lset := closure (thickening (2 * (δ : ℝ)) K)
  have hT_bdd (i : Fin 4) : ∃ B : ℝ≥0, ∀ ξ ∈ Lset, ‖iteratedFDeriv ℝ i T ξ‖ ≤ B := by
    have hcont : ContinuousOn (fun ξ ↦ ‖iteratedFDeriv ℝ i T ξ‖) Lset := by
      have hcdi : ContDiffOn ℝ i T W := hT_cd.of_le (by simp)
      have hcont_W : ContinuousOn (iteratedFDerivWithin ℝ i T W) W :=
        hcdi.continuousOn_iteratedFDerivWithin le_rfl hW_open.uniqueDiffOn
      refine (hcont_W.mono hcl_thick).norm.congr fun ξ hξ ↦ ?_
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen _ hW_open (hcl_thick hξ)]
    obtain ⟨C, hC⟩ := hL_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max C.toNNReal 1, fun ξ hξ ↦ by
      have := hC ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans ((Real.le_coe_toNNReal C).trans (by exact_mod_cast le_max_left _ _))⟩
  choose BT hBT using hT_bdd
  let M : ℝ≥0 := max 1 (BT 1 + BT 2 + BT 3)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hBT1 : ∀ ξ ∈ Lset, ‖fderiv ℝ T ξ‖ ≤ M := fun ξ hξ ↦ by
    have h1 : ‖iteratedFDeriv ℝ 1 T ξ‖ ≤ BT 1 := hBT 1 ξ hξ
    rw [norm_iteratedFDeriv_one] at h1
    have hle : BT 1 ≤ M := le_trans (le_self_add.trans le_self_add) (le_max_right 1 _)
    exact h1.trans (by exact_mod_cast hle)
  have hBT2 : ∀ ξ ∈ Lset, ‖fderiv ℝ (fderiv ℝ T) ξ‖ ≤ M := fun ξ hξ ↦ by
    have h2 : ‖iteratedFDeriv ℝ 2 T ξ‖ ≤ BT 2 := hBT 2 ξ hξ
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
    have hle : BT 2 ≤ M :=
      le_trans ((le_add_of_nonneg_left zero_le).trans le_self_add) (le_max_right 1 _)
    exact h2.trans (by exact_mod_cast hle)
  have hBT3 : ∀ ξ ∈ Lset, ‖iteratedFDeriv ℝ 3 T ξ‖ ≤ M := fun ξ hξ ↦ by
    have hle : BT 3 ≤ M := le_trans le_add_self (le_max_right 1 _)
    exact (hBT 3 ξ hξ).trans (by exact_mod_cast hle)
  let KT : ℝ≥0 := M * δ ^ (1 - (α : ℝ)) + 2 * M * δ ^ (-(α : ℝ))
  let C_loc : ℝ≥0 :=
    (M ^ 2 * M ^ (α : ℝ) + 2 * M ^ 2 * KT + M * M ^ (α : ℝ) * 3 + M * KT) +
      2 * (M ^ 2 + M) * δ ^ (-(α : ℝ)) + (M ^ 2 + M)
  refine ⟨C_loc, fun g hg_ts ↦ ?_⟩
  intro S' w
  have hw_cd : ContDiffOn ℝ 2 w S := contDiffOn_pullLoc 𝒜 j k g.contDiff hg_ts
  have hvanish : ∀ ξ ∈ S, ξ ∉ K → w =ᶠ[𝓝 ξ] 0 := by
    intro ξ hξS hξK
    have hopen_compl : IsOpen (S ∩ Kᶜ) := isOpen_ball.inter hK_closed.isOpen_compl
    filter_upwards [hopen_compl.mem_nhds ⟨hξS, hξK⟩] with η hη
    by_cases hW : η ∈ W
    · rw [show w η = 𝒜.pullLoc j k g η from rfl, 𝒜.pullLoc_of_mem j k g hW]
      refine image_eq_zero_of_notMem_tsupport fun hts ↦ hη.2 ⟨ball_subset_closedBall hη.1, ?_⟩
      exact ⟨T η, hg_ts hts, 𝒜.chartInv_chartMap j hW.2⟩
    · exact 𝒜.pullLoc_of_notMem j k g hW
  have heq_W : EqOn w (g ∘ T) W := fun ξ hξ ↦ 𝒜.pullLoc_of_mem j k g hξ
  have hD1_eq (ξ : RealModel m) (hξ : ξ ∈ W) :
      fderiv ℝ w ξ = (fderiv ℝ g (T ξ)).comp (fderiv ℝ T ξ) := by
    have hev : w =ᶠ[𝓝 ξ] (g ∘ T) := Filter.eventuallyEq_of_mem (hW_open.mem_nhds hξ) heq_W
    rw [hev.fderiv_eq]
    have hT1 : ContDiffOn ℝ 1 T W := hT_cd.of_le (by simp)
    have hTg := (hT1.contDiffAt (hW_open.mem_nhds hξ)).differentiableAt (by norm_num)
    exact ((g.contDiff.differentiable (by norm_num) (T ξ)).hasFDerivAt.comp ξ
      hTg.hasFDerivAt).fderiv
  have hD2_eq (ξ : RealModel m) (hξ : ξ ∈ W) (u v : RealModel m) :
      fderiv ℝ (fderiv ℝ w) ξ u v =
        fderiv ℝ (fderiv ℝ g) (T ξ) (fderiv ℝ T ξ u) (fderiv ℝ T ξ v) +
          fderiv ℝ g (T ξ) (fderiv ℝ (fderiv ℝ T) ξ u v) := by
    have hev : w =ᶠ[𝓝 ξ] (g ∘ T) := Filter.eventuallyEq_of_mem (hW_open.mem_nhds hξ) heq_W
    have hev1 : fderiv ℝ w =ᶠ[𝓝 ξ] fderiv ℝ (g ∘ T) := hev.fderiv
    rw [hev1.fderiv_eq]
    have hT2 : ContDiffOn ℝ 2 T W := hT_cd.of_le (by simp)
    exact fderiv_fderiv_comp_apply g.contDiff.contDiffAt (hT2.contDiffAt (hW_open.mem_nhds hξ)) u v
  have hnorm_D1 (ξ : RealModel m) (hξS : ξ ∈ S) :
      ‖fderiv ℝ w ξ‖ ≤ (M : ℝ) * ‖g.iteratedFDeriv 1‖ := by
    by_cases hξK : ξ ∈ K
    · rw [hD1_eq ξ (hK_sub_W hξK)]
      have hξL : ξ ∈ Lset := subset_closure (self_subset_thickening (by positivity) K hξK)
      calc ‖(fderiv ℝ g (T ξ)).comp (fderiv ℝ T ξ)‖
          ≤ ‖fderiv ℝ g (T ξ)‖ * ‖fderiv ℝ T ξ‖ := opNorm_comp_le _ _
        _ ≤ ‖g.iteratedFDeriv 1‖ * M :=
            mul_le_mul (g.norm_fderiv_le_iteratedFDeriv_one (T ξ)) (hBT1 ξ hξL) (norm_nonneg _)
              (norm_nonneg _)
        _ = M * ‖g.iteratedFDeriv 1‖ := mul_comm _ _
    · rw [(hvanish ξ hξS hξK).fderiv_eq]
      change ‖fderiv ℝ (fun _ ↦ (0 : ℝ)) ξ‖ ≤ _
      rw [fderiv_const_apply, norm_zero]
      positivity
  have hnorm_D2 (ξ : RealModel m) (hξS : ξ ∈ S) :
      ‖iteratedFDeriv ℝ 2 w ξ‖ ≤
        (M ^ 2 + M : ℝ) * (‖g.iteratedFDeriv 1‖ + ‖g.iteratedFDeriv 2‖) := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    by_cases hξK : ξ ∈ K
    · have hξL : ξ ∈ Lset := subset_closure (self_subset_thickening (by positivity) K hξK)
      refine opNorm_le_bound _ (by positivity) fun u ↦
        opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [hD2_eq ξ (hK_sub_W hξK) u v]
      have h1 : ‖fderiv ℝ (fderiv ℝ g) (T ξ) (fderiv ℝ T ξ u) (fderiv ℝ T ξ v)‖ ≤
          ‖g.iteratedFDeriv 2‖ * (M * ‖u‖) * (M * ‖v‖) := by
        calc ‖fderiv ℝ (fderiv ℝ g) (T ξ) (fderiv ℝ T ξ u) (fderiv ℝ T ξ v)‖
            ≤ ‖fderiv ℝ (fderiv ℝ g) (T ξ)‖ * ‖fderiv ℝ T ξ u‖ * ‖fderiv ℝ T ξ v‖ :=
              le_opNorm₂ _ _ _
          _ ≤ ‖g.iteratedFDeriv 2‖ * (M * ‖u‖) * (M * ‖v‖) := by
              gcongr
              · exact g.norm_fderiv_fderiv_le_iteratedFDeriv_two (T ξ)
              · exact (le_opNorm _ u).trans
                  (mul_le_mul_of_nonneg_right (hBT1 ξ hξL) (norm_nonneg u))
              · exact (le_opNorm _ v).trans
                  (mul_le_mul_of_nonneg_right (hBT1 ξ hξL) (norm_nonneg v))
      have h2 : ‖fderiv ℝ g (T ξ) (fderiv ℝ (fderiv ℝ T) ξ u v)‖ ≤
          ‖g.iteratedFDeriv 1‖ * (M * ‖u‖ * ‖v‖) := by
        calc ‖fderiv ℝ g (T ξ) (fderiv ℝ (fderiv ℝ T) ξ u v)‖
            ≤ ‖fderiv ℝ g (T ξ)‖ * ‖fderiv ℝ (fderiv ℝ T) ξ u v‖ := le_opNorm _ _
          _ ≤ ‖g.iteratedFDeriv 1‖ * (‖fderiv ℝ (fderiv ℝ T) ξ‖ * ‖u‖ * ‖v‖) :=
              mul_le_mul (g.norm_fderiv_le_iteratedFDeriv_one (T ξ)) (le_opNorm₂ _ u v)
                (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖g.iteratedFDeriv 1‖ * (M * ‖u‖ * ‖v‖) := by
              gcongr; exact hBT2 ξ hξL
      calc ‖fderiv ℝ (fderiv ℝ g) (T ξ) (fderiv ℝ T ξ u) (fderiv ℝ T ξ v) +
              fderiv ℝ g (T ξ) (fderiv ℝ (fderiv ℝ T) ξ u v)‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) (T ξ) (fderiv ℝ T ξ u) (fderiv ℝ T ξ v)‖ +
              ‖fderiv ℝ g (T ξ) (fderiv ℝ (fderiv ℝ T) ξ u v)‖ := norm_add_le _ _
        _ ≤ ‖g.iteratedFDeriv 2‖ * (M * ‖u‖) * (M * ‖v‖) +
              ‖g.iteratedFDeriv 1‖ * (M * ‖u‖ * ‖v‖) := add_le_add h1 h2
        _ ≤ ((M ^ 2 + M : ℝ) * (‖g.iteratedFDeriv 1‖ + ‖g.iteratedFDeriv 2‖)) * ‖u‖ * ‖v‖ := by
              have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
              have h10 : 0 ≤ ‖g.iteratedFDeriv 1‖ := norm_nonneg _
              have h20 : 0 ≤ ‖g.iteratedFDeriv 2‖ := norm_nonneg _
              have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
              have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
              nlinarith [sq_nonneg (M : ℝ), mul_nonneg hu0 hv0,
                mul_nonneg (mul_nonneg hM0 h10) (mul_nonneg hu0 hv0),
                mul_nonneg (mul_nonneg hM0 h20) (mul_nonneg hu0 hv0)]
    · have hev1 : fderiv ℝ w =ᶠ[𝓝 ξ] 0 := (hvanish ξ hξS hξK).fderiv.trans
        (Filter.EventuallyEq.of_eq (funext fun _ ↦ fderiv_const_apply 0))
      rw [hev1.fderiv_eq]
      change ‖fderiv ℝ (fun _ ↦ (0 : RealModel m →L[ℝ] ℝ)) ξ‖ ≤ _
      rw [fderiv_const_apply, norm_zero]
      positivity
  have hC_ge_M : M ≤ C_loc := (le_add_self : M ≤ M ^ 2 + M).trans le_add_self
  have hC_ge_M2M : M ^ 2 + M ≤ C_loc := le_add_self
  have hhol_D2 : HolderOnWith (C_loc * ‖g‖₊) α (iteratedFDeriv ℝ 2 w) S := by
    have hdist_eq (ξ₁ ξ₂ : RealModel m) :
        dist (iteratedFDeriv ℝ 2 w ξ₁) (iteratedFDeriv ℝ 2 w ξ₂) =
          dist (fderiv ℝ (fderiv ℝ w) ξ₁) (fderiv ℝ (fderiv ℝ w) ξ₂) := by
      have heq1 := continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) w ξ₁
      have heq2 := continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) w ξ₂
      rw [← heq1, ← heq2]
      exact ((continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _).symm
    let Uδ := thickening (δ : ℝ) K
    have hUδ_sub : Uδ ⊆ W := (thickening_mono (by linarith [δ.coe_nonneg]) K).trans
      (subset_closure.trans hcl_thick)
    have h2Uδ_sub : thickening (2 * (δ : ℝ)) K ⊆ W := subset_closure.trans hcl_thick
    have hT2 : ContDiffOn ℝ 2 T (thickening (2 * (δ : ℝ)) K) :=
      (hT_cd.mono h2Uδ_sub).of_le (by simp)
    have hT3 : ContDiffOn ℝ 3 T (thickening (2 * (δ : ℝ)) K) :=
      (hT_cd.mono h2Uδ_sub).of_le (by simp)
    have hDT_hol : HolderOnWith KT α (fderiv ℝ T) Uδ :=
      holderOnWith_thickening_of_norm_fderiv_le (by exact_mod_cast hδ_pos) hα isOpen_thickening
        Subset.rfl
        ((hT2.fderiv_of_isOpen isOpen_thickening (m := 1) (by norm_num)).differentiableOn
          (by norm_num))
        (fun ξ hξ ↦ hBT1 ξ (subset_closure hξ))
        (fun ξ hξ ↦ hBT2 ξ (subset_closure hξ))
    have hD2T_hol : HolderOnWith KT α (fderiv ℝ (fderiv ℝ T)) Uδ :=
      holderOnWith_thickening_of_norm_fderiv_le (by exact_mod_cast hδ_pos) hα isOpen_thickening
        Subset.rfl
        (((hT3.fderiv_of_isOpen isOpen_thickening (m := 2) (by norm_num)).fderiv_of_isOpen
          isOpen_thickening (m := 1) (by norm_num)).differentiableOn (by norm_num))
        (fun ξ hξ ↦ hBT2 ξ (subset_closure hξ))
        (fun ξ hξ ↦ by
          have h3 : ‖iteratedFDeriv ℝ 3 T ξ‖ ≤ M := hBT3 ξ (subset_closure hξ)
          rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
            norm_iteratedFDeriv_one] at h3)
    let Kloc : ℝ≥0 :=
      (M ^ 2 * M ^ (α : ℝ) + 2 * M ^ 2 * KT + M * M ^ (α : ℝ) * 3 + M * KT) * ‖g‖₊
    have hnear (a b : RealModel m) (haK : a ∈ K) (hdist : dist a b < (δ : ℝ)) :
        ‖fderiv ℝ (fderiv ℝ w) a - fderiv ℝ (fderiv ℝ w) b‖ ≤
          (Kloc : ℝ) * dist a b ^ (α : ℝ) := by
      have hball_sub : ball a (δ : ℝ) ⊆ thickening (2 * (δ : ℝ)) K :=
        (ball_subset_thickening haK (δ : ℝ)).trans (thickening_mono (by linarith [δ.coe_nonneg]) K)
      have haU : a ∈ Uδ := self_subset_thickening hδ_pos K haK
      have hbU : b ∈ Uδ := ball_subset_thickening haK (δ : ℝ) (by rwa [mem_ball, dist_comm])
      have haL : a ∈ Lset := subset_closure (thickening_mono (by linarith [δ.coe_nonneg]) K haU)
      have hbL : b ∈ Lset := subset_closure (thickening_mono (by linarith [δ.coe_nonneg]) K hbU)
      have hT_dist : dist (T a) (T b) ≤ M * dist a b := by
        rw [dist_comm (T a), dist_comm a b, dist_eq_norm, dist_eq_norm]
        exact (convex_ball a (δ : ℝ)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦
            ((hT_cd.of_le (by simp) : ContDiffOn ℝ 1 T W).differentiableOn
              (by norm_num)).differentiableAt (hW_open.mem_nhds (h2Uδ_sub (hball_sub hz))))
          (fun z hz ↦ hBT1 z (subset_closure (hball_sub hz)))
          (mem_ball_self hδ_pos) (by rwa [mem_ball, dist_comm])
      have hD2g_diff : ‖fderiv ℝ (fderiv ℝ g) (T a) - fderiv ℝ (fderiv ℝ g) (T b)‖ ≤
          ‖g‖ * ((M : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ)) := by
        rw [← dist_eq_norm]
        calc dist (fderiv ℝ (fderiv ℝ g) (T a)) (fderiv ℝ (fderiv ℝ g) (T b))
            ≤ (nnHolderNorm α (iteratedFDeriv ℝ 2 g) : ℝ) * dist (T a) (T b) ^ (α : ℝ) :=
              g.holderWith_fderiv_fderiv.dist_le (T a) (T b)
          _ ≤ ‖g‖ * (M * dist a b) ^ (α : ℝ) :=
              mul_le_mul g.nnHolderNorm_iteratedFDeriv_le
                (Real.rpow_le_rpow dist_nonneg hT_dist α.coe_nonneg)
                (Real.rpow_nonneg dist_nonneg _) (norm_nonneg g)
          _ = ‖g‖ * ((M : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ)) := by
              rw [Real.mul_rpow M.coe_nonneg dist_nonneg]
      have hDg_diff : ‖fderiv ℝ g (T a) - fderiv ℝ g (T b)‖ ≤
          (3 * ‖g‖) * ((M : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ)) := by
        have hH1 : HolderWith (3 * ‖g‖₊) α (fderiv ℝ g) := by
          have h := g.holderWith_iteratedFDeriv_of_le hα (by decide : 1 ≤ 2)
          refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
          have h1 := h.dist_le x y
          have heq : ‖fderiv ℝ (g : RealModel m → ℝ) x - fderiv ℝ (g : RealModel m → ℝ) y‖ =
              ‖iteratedFDeriv ℝ 1 (g : RealModel m → ℝ) x -
                iteratedFDeriv ℝ 1 (g : RealModel m → ℝ) y‖ := by
            rw [← (continuousMultilinearCurryFin1 ℝ (RealModel m) ℝ).norm_map, map_sub]
            congr 1; ext v; simp
          rw [dist_eq_norm, heq, ← dist_eq_norm]
          exact h1
        rw [← dist_eq_norm]
        calc dist (fderiv ℝ g (T a)) (fderiv ℝ g (T b))
            ≤ ((3 * ‖g‖₊ : ℝ≥0) : ℝ) * dist (T a) (T b) ^ (α : ℝ) := hH1.dist_le (T a) (T b)
          _ ≤ (3 * ‖g‖) * (M * dist a b) ^ (α : ℝ) := by
              push_cast
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow dist_nonneg hT_dist α.coe_nonneg) (by positivity)
          _ = (3 * ‖g‖) * ((M : ℝ) ^ (α : ℝ) * dist a b ^ (α : ℝ)) := by
              rw [Real.mul_rpow M.coe_nonneg dist_nonneg]
      have hDT_diff : ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ (KT : ℝ) * dist a b ^ (α : ℝ) := by
        simpa [dist_eq_norm] using hDT_hol.dist_le haU hbU
      have hD2T_diff : ‖fderiv ℝ (fderiv ℝ T) a - fderiv ℝ (fderiv ℝ T) b‖ ≤
          (KT : ℝ) * dist a b ^ (α : ℝ) := by
        simpa [dist_eq_norm] using hD2T_hol.dist_le haU hbU
      have hbound := secondFDeriv_comp_sub_norm_le
        (fderiv ℝ (fderiv ℝ w) a) (fderiv ℝ (fderiv ℝ w) b)
        (fderiv ℝ (fderiv ℝ g) (T a)) (fderiv ℝ (fderiv ℝ g) (T b))
        (fderiv ℝ T a) (fderiv ℝ T b) (fderiv ℝ g (T a)) (fderiv ℝ g (T b))
        (fderiv ℝ (fderiv ℝ T) a) (fderiv ℝ (fderiv ℝ T) b)
        (fun u v ↦ hD2_eq a (hUδ_sub haU) u v) (fun u v ↦ hD2_eq b (hUδ_sub hbU) u v)
        (G := ‖g‖) (M := M) (KT := KT) (Ma := (M : ℝ) ^ (α : ℝ)) (dα := dist a b ^ (α : ℝ))
        (norm_nonneg _) (by exact_mod_cast hM1) KT.coe_nonneg (by positivity) (by positivity)
        ((g.norm_fderiv_fderiv_le_iteratedFDeriv_two _).trans (g.norm_iteratedFDeriv_le 2))
        ((g.norm_fderiv_le_iteratedFDeriv_one _).trans (g.norm_iteratedFDeriv_le 1))
        (hBT1 a haL) (hBT1 b hbL) (hBT2 a haL) hD2g_diff hDg_diff hDT_diff hD2T_diff
      refine hbound.trans (le_of_eq ?_)
      simp only [Kloc]; push_cast; ring
    have hloc : ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, dist ξ₁ ξ₂ < (δ : ℝ) →
        dist (iteratedFDeriv ℝ 2 w ξ₁) (iteratedFDeriv ℝ 2 w ξ₂) ≤
          (Kloc : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
      intro ξ₁ hξ₁S ξ₂ hξ₂S hdist
      rw [hdist_eq, dist_eq_norm]
      by_cases h1 : ξ₁ ∈ K
      · exact hnear ξ₁ ξ₂ h1 hdist
      · by_cases h2 : ξ₂ ∈ K
        · rw [← dist_eq_norm, dist_comm, dist_eq_norm, dist_comm ξ₁ ξ₂]
          exact hnear ξ₂ ξ₁ h2 (by rwa [dist_comm])
        · have h0 (ξ : RealModel m) (hS : ξ ∈ S) (hK : ξ ∉ K) : fderiv ℝ (fderiv ℝ w) ξ = 0 := by
            have hev1 : fderiv ℝ w =ᶠ[𝓝 ξ] 0 := (hvanish ξ hS hK).fderiv.trans
              (Filter.EventuallyEq.of_eq (funext fun _ ↦ fderiv_const_apply 0))
            rw [hev1.fderiv_eq]
            change fderiv ℝ (fun _ ↦ (0 : RealModel m →L[ℝ] ℝ)) ξ = 0
            exact fderiv_const_apply 0
          rw [h0 ξ₁ hξ₁S h1, h0 ξ₂ hξ₂S h2, sub_self, norm_zero]
          positivity
    have hosc : ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S,
        dist (iteratedFDeriv ℝ 2 w ξ₁) (iteratedFDeriv ℝ 2 w ξ₂) ≤
          ((2 * (M ^ 2 + M) * ‖g‖₊ : ℝ≥0) : ℝ) := by
      intro ξ₁ hξ₁ ξ₂ hξ₂
      refine (dist_le_norm_add_norm _ _).trans ?_
      have hb (ξ : RealModel m) (hξ : ξ ∈ S) :
          ‖iteratedFDeriv ℝ 2 w ξ‖ ≤ (M ^ 2 + M : ℝ) * ‖g‖ := by
        refine (hnorm_D2 ξ hξ).trans ?_
        have h12 : ‖g.iteratedFDeriv 1‖ + ‖g.iteratedFDeriv 2‖ ≤ ‖g‖ := by
          rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
          linarith [norm_nonneg (g.iteratedFDeriv 0),
            NNReal.coe_nonneg (nnHolderNorm α (iteratedFDeriv ℝ 2 g))]
        exact mul_le_mul_of_nonneg_left h12 (by positivity)
      push_cast
      linarith [hb ξ₁ hξ₁, hb ξ₂ hξ₂]
    have hraw := HolderOnWith.of_dist_lt_of_dist_le (by exact_mod_cast hδ_pos) hloc hosc
    have hcle : Kloc + 2 * (M ^ 2 + M) * ‖g‖₊ * δ ^ (-(α : ℝ)) ≤ C_loc * ‖g‖₊ := by
      calc Kloc + 2 * (M ^ 2 + M) * ‖g‖₊ * δ ^ (-(α : ℝ))
          = ((M ^ 2 * M ^ (α : ℝ) + 2 * M ^ 2 * KT + M * M ^ (α : ℝ) * 3 + M * KT) +
              2 * (M ^ 2 + M) * δ ^ (-(α : ℝ))) * ‖g‖₊ := by
            simp only [Kloc]; ring
        _ ≤ C_loc * ‖g‖₊ := by gcongr; exact le_self_add
    exact HolderOnWith.of_dist_le fun x hx y hy ↦
      (hraw.dist_le hx hy).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) (by positivity))
  refine ⟨hw_cd, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, hhol_D2⟩
  · by_cases hW : ξ ∈ W
    · rw [show w ξ = 𝒜.pullLoc j k g ξ from rfl, 𝒜.pullLoc_of_mem j k g hW]
      simpa [Real.norm_eq_abs] using g.norm_apply_le_iteratedFDeriv_zero _
    · rw [show w ξ = 𝒜.pullLoc j k g ξ from rfl, 𝒜.pullLoc_of_notMem j k g hW, abs_zero]
      exact norm_nonneg _
  · exact (hnorm_D1 ξ hξ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hC_ge_M) (norm_nonneg _))
  · exact (hnorm_D2 ξ hξ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hC_ge_M2M) (by positivity))

/-- **Quantitative chart-transition bounds**: for every chart `k` of a finite holomorphic atlas `𝒜`
and every `α ≤ 1`, there exists a constant `C` depending only on `𝒜, k, α` such that every
`u : ManifoldC2Holder 𝒜 α` has `C²` chart expression `u_k(ξ) = u(𝒜.chartInv k ξ)` on the
`3/4`-radius ball `S`, with explicit `C⁰`, `C¹`, `C²`, and `C^{0,α}`, `C^{1,α}`, `C^{2,α}` bounds
in terms of the localized components `u.comp j`. -/
theorem exists_chart_transition_bounds (𝒜 : FiniteHolomorphicAtlas b M) (k : Fin 𝒜.N)
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ u : ManifoldC2Holder 𝒜 α,
      let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      let uk : RealModel m → ℝ := fun ξ ↦ u (𝒜.chartInv k ξ)
      ContDiffOn ℝ 2 uk S ∧
        (∀ ξ ∈ S, |uk ξ| ≤ ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 0‖) ∧
        (∀ ξ ∈ S, ‖fderiv ℝ uk ξ‖ ≤ C * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖) ∧
        (∀ ξ ∈ S, ‖iteratedFDeriv ℝ 2 uk ξ‖ ≤
          C * ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)) ∧
        HolderOnWith (C * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊) α uk S ∧
        HolderOnWith (C * ∑ j : Fin 𝒜.N,
          (‖(u.comp j).iteratedFDeriv 1‖₊ + ‖(u.comp j).iteratedFDeriv 2‖₊)) α
          (fderiv ℝ uk) S ∧
        HolderOnWith (C * ‖u‖₊) α (iteratedFDeriv ℝ 2 uk) S := by
  have hex (j : Fin 𝒜.N) := exists_pullLoc_bounds 𝒜 j k hα
  choose Cj hCj using hex
  let Cmax : ℝ≥0 := ∑ j : Fin 𝒜.N, Cj j
  have hCj_le (j : Fin 𝒜.N) : Cj j ≤ Cmax :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  let R : ℝ≥0 := ⟨2 * 𝒜.rad k, by linarith [𝒜.rad_pos k]⟩
  let Ctot : ℝ≥0 := max 1 (R ^ (1 - (α : ℝ))) * Cmax
  have hCmax_le : Cmax ≤ Ctot := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (R ^ (1 - (α : ℝ))))
      zero_le
  refine ⟨Ctot, fun u ↦ ?_⟩
  intro S uk
  have hS_sub : S ⊆ ball (𝒜.center k) (𝒜.rad k) := ball_subset_ball (by linarith [𝒜.rad_pos k])
  have huk_eq : EqOn uk (fun ξ ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (u.comp j) ξ) S := by
    intro ξ hξ
    exact 𝒜.reconstruct_chartInv_eq_sum_pullLoc (fun j ↦ u.comp j) k (hS_sub hξ)
  have hterm (j : Fin 𝒜.N) := hCj j (u.comp j) (u.tsupport_comp_subset j)
  have hsum_cd : ContDiffOn ℝ 2 (fun ξ ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (u.comp j) ξ) S :=
    ContDiffOn.sum fun j _ ↦ (hterm j).1
  have huk_cd : ContDiffOn ℝ 2 uk S := hsum_cd.congr huk_eq
  have hfd_eq (ξ : RealModel m) (hξ : ξ ∈ S) :
      fderiv ℝ uk ξ = ∑ j : Fin 𝒜.N, fderiv ℝ (𝒜.pullLoc j k (u.comp j)) ξ := by
    have hev : uk =ᶠ[𝓝 ξ] fun η ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (u.comp j) η :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) huk_eq
    rw [hev.fderiv_eq]
    exact fderiv_fun_sum fun j _ ↦
      ((hterm j).1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hξ)
  have hD2_eq (ξ : RealModel m) (hξ : ξ ∈ S) :
      iteratedFDeriv ℝ 2 uk ξ =
        ∑ j : Fin 𝒜.N, iteratedFDeriv ℝ 2 (𝒜.pullLoc j k (u.comp j)) ξ := by
    have hev : uk =ᶠ[𝓝 ξ] fun η ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (u.comp j) η :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) huk_eq
    have hD1_ev : fderiv ℝ uk =ᶠ[𝓝 ξ]
        fun η ↦ ∑ j : Fin 𝒜.N, fderiv ℝ (𝒜.pullLoc j k (u.comp j)) η := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
      exact hfd_eq η hη
    have hD2_fderiv : fderiv ℝ (fderiv ℝ uk) ξ =
        ∑ j : Fin 𝒜.N, fderiv ℝ (fderiv ℝ (𝒜.pullLoc j k (u.comp j))) ξ := by
      rw [hD1_ev.fderiv_eq]
      exact fderiv_fun_sum fun j _ ↦
        (((hterm j).1.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hξ)
    apply (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).injective
    rw [map_sum, continuousMultilinearCurryFin2_iteratedFDeriv_two]
    simp_rw [continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact hD2_fderiv
  have hC0 (ξ : RealModel m) (hξ : ξ ∈ S) :
      |uk ξ| ≤ ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 0‖ := by
    rw [huk_eq hξ]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (hterm j).2.1 ξ hξ)
  have hC1_raw (ξ : RealModel m) (hξ : ξ ∈ S) :
      ‖fderiv ℝ uk ξ‖ ≤ (Cmax : ℝ) * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖ := by
    rw [hfd_eq ξ hξ, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact ((hterm j).2.2.1 ξ hξ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCj_le j) (norm_nonneg _))
  have hC2_raw (ξ : RealModel m) (hξ : ξ ∈ S) :
      ‖iteratedFDeriv ℝ 2 uk ξ‖ ≤
        (Cmax : ℝ) * ∑ j : Fin 𝒜.N,
          (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖) := by
    rw [hD2_eq ξ hξ, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact ((hterm j).2.2.2.1 ξ hξ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCj_le j) (by positivity))
  have hdist_le_R {ξ₁ ξ₂ : RealModel m} (h₁ : ξ₁ ∈ S) (h₂ : ξ₂ ∈ S) : dist ξ₁ ξ₂ ≤ R := by
    have d1 : dist ξ₁ (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 h₁
    have d2 : dist ξ₂ (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 h₂
    have htri := dist_triangle_right ξ₁ ξ₂ (𝒜.center k)
    change dist ξ₁ ξ₂ ≤ 2 * 𝒜.rad k
    linarith [𝒜.rad_pos k]
  have hrpow_diam {ξ₁ ξ₂ : RealModel m} (h₁ : ξ₁ ∈ S) (h₂ : ξ₂ ∈ S) :
      dist ξ₁ ξ₂ ≤ (R : ℝ) ^ (1 - (α : ℝ)) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
    by_cases h0 : dist ξ₁ ξ₂ = 0
    · rw [h0]; positivity
    · have hpos : 0 < dist ξ₁ ξ₂ := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα)
      calc dist ξ₁ ξ₂ = dist ξ₁ ξ₂ ^ (1 - (α : ℝ)) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (R : ℝ) ^ (1 - (α : ℝ)) * dist ξ₁ ξ₂ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow dist_nonneg (hdist_le_R h₁ h₂) h1a)
              (Real.rpow_nonneg dist_nonneg _)
  have hhol0 : HolderOnWith (Ctot * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊) α uk S := by
    refine HolderOnWith.of_dist_le fun ξ₁ h₁ ξ₂ h₂ ↦ ?_
    have hlip : dist (uk ξ₁) (uk ξ₂) ≤
        ((Cmax : ℝ) * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖) * dist ξ₁ ξ₂ := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (huk_cd.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds hz))
        hC1_raw h₂ h₁
    calc dist (uk ξ₁) (uk ξ₂)
        ≤ ((Cmax : ℝ) * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖) *
            ((R : ℝ) ^ (1 - (α : ℝ)) * dist ξ₁ ξ₂ ^ (α : ℝ)) :=
          hlip.trans (mul_le_mul_of_nonneg_left (hrpow_diam h₁ h₂) (by positivity))
      _ = ((R : ℝ) ^ (1 - (α : ℝ)) * Cmax) *
            (∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖) * dist ξ₁ ξ₂ ^ (α : ℝ) := by ring
      _ ≤ (Ctot : ℝ) * (∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖) *
            dist ξ₁ ξ₂ ^ (α : ℝ) := by
          gcongr
          have hle : R ^ (1 - (α : ℝ)) * Cmax ≤ Ctot :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) zero_le
          exact_mod_cast hle
      _ = ((Ctot * ∑ j : Fin 𝒜.N, ‖(u.comp j).iteratedFDeriv 1‖₊ : ℝ≥0) : ℝ) *
            dist ξ₁ ξ₂ ^ (α : ℝ) := by push_cast; rfl
  have hhol1 : HolderOnWith
      (Ctot * ∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖₊ + ‖(u.comp j).iteratedFDeriv 2‖₊))
      α (fderiv ℝ uk) S := by
    refine HolderOnWith.of_dist_le fun ξ₁ h₁ ξ₂ h₂ ↦ ?_
    have hlip : dist (fderiv ℝ uk ξ₁) (fderiv ℝ uk ξ₂) ≤
        ((Cmax : ℝ) * ∑ j : Fin 𝒜.N,
          (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)) * dist ξ₁ ξ₂ := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((huk_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz))
        (fun z hz ↦ by
          have := hC2_raw z hz
          rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this)
        h₂ h₁
    calc dist (fderiv ℝ uk ξ₁) (fderiv ℝ uk ξ₂)
        ≤ ((Cmax : ℝ) * ∑ j : Fin 𝒜.N,
            (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)) *
            ((R : ℝ) ^ (1 - (α : ℝ)) * dist ξ₁ ξ₂ ^ (α : ℝ)) :=
          hlip.trans (mul_le_mul_of_nonneg_left (hrpow_diam h₁ h₂) (by positivity))
      _ = ((R : ℝ) ^ (1 - (α : ℝ)) * Cmax) *
            (∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)) *
            dist ξ₁ ξ₂ ^ (α : ℝ) := by ring
      _ ≤ (Ctot : ℝ) *
            (∑ j : Fin 𝒜.N, (‖(u.comp j).iteratedFDeriv 1‖ + ‖(u.comp j).iteratedFDeriv 2‖)) *
            dist ξ₁ ξ₂ ^ (α : ℝ) := by
          gcongr
          have hle : R ^ (1 - (α : ℝ)) * Cmax ≤ Ctot :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) zero_le
          exact_mod_cast hle
      _ = ((Ctot * ∑ j : Fin 𝒜.N,
            (‖(u.comp j).iteratedFDeriv 1‖₊ + ‖(u.comp j).iteratedFDeriv 2‖₊) : ℝ≥0) : ℝ) *
            dist ξ₁ ξ₂ ^ (α : ℝ) := by push_cast; rfl
  have hhol2 : HolderOnWith (Ctot * ‖u‖₊) α (iteratedFDeriv ℝ 2 uk) S := by
    refine HolderOnWith.of_dist_le fun ξ₁ h₁ ξ₂ h₂ ↦ ?_
    rw [dist_eq_norm, hD2_eq ξ₁ h₁, hD2_eq ξ₂ h₂, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin 𝒜.N, (iteratedFDeriv ℝ 2 (𝒜.pullLoc j k (u.comp j)) ξ₁ -
            iteratedFDeriv ℝ 2 (𝒜.pullLoc j k (u.comp j)) ξ₂)‖
        ≤ ∑ j : Fin 𝒜.N, ‖iteratedFDeriv ℝ 2 (𝒜.pullLoc j k (u.comp j)) ξ₁ -
            iteratedFDeriv ℝ 2 (𝒜.pullLoc j k (u.comp j)) ξ₂‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 𝒜.N, ((Cj j * ‖u.comp j‖₊ : ℝ≥0) : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            simpa [dist_eq_norm] using (hterm j).2.2.2.2.dist_le h₁ h₂
      _ ≤ ∑ j : Fin 𝒜.N, (Ctot : ℝ) * ‖u.comp j‖ * dist ξ₁ ξ₂ ^ (α : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            push_cast
            gcongr
            exact_mod_cast (hCj_le j).trans hCmax_le
      _ = (Ctot : ℝ) * (∑ j : Fin 𝒜.N, ‖u.comp j‖) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((Ctot * ‖u‖₊ : ℝ≥0) : ℝ) * dist ξ₁ ξ₂ ^ (α : ℝ) := by
          push_cast; rw [u.norm_eq]
  refine ⟨huk_cd, hC0, fun ξ hξ ↦ (hC1_raw ξ hξ).trans ?_,
    fun ξ hξ ↦ (hC2_raw ξ hξ).trans ?_, hhol0, hhol1, hhol2⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCmax_le)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCmax_le)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Every element of `ManifoldC2Holder 𝒜 α` is a `C²` function on `M`. -/
theorem ManifoldC2Holder.contMDiff {𝒜 : FiniteHolomorphicAtlas b M} {α : ℝ≥0}
    (u : ManifoldC2Holder 𝒜 α) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u := by
  intro x
  obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
  have hxsrc : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := 𝒜.mem_source_of_mem_chartPreimage k hk
  let S : Set (RealModel m) := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
  have huk_eq : EqOn (fun ξ ↦ u (𝒜.chartInv k ξ))
      (fun ξ ↦ ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (u.comp j) ξ) S := fun ξ hξ ↦
    𝒜.reconstruct_chartInv_eq_sum_pullLoc (fun j ↦ u.comp j) k
      (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ)
  have huk_cd : ContDiffOn ℝ 2 (fun ξ ↦ u (𝒜.chartInv k ξ)) S :=
    (ContDiffOn.sum fun j _ ↦
      contDiffOn_pullLoc 𝒜 j k (u.comp j).contDiff (u.tsupport_comp_subset j)).congr huk_eq
  have hxS : 𝒜.chartMap k x ∈ S :=
    ball_subset_ball (by linarith [𝒜.rad_pos k]) (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
  have h1 : ContMDiffAt 𝓘(ℝ, RealModel m) 𝓘(ℝ) 2 (fun ξ ↦ u (𝒜.chartInv k ξ))
      (𝒜.chartMap k x) :=
    (huk_cd.contDiffAt (isOpen_ball.mem_nhds hxS)).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, RealModel m) 2 (𝒜.chartMap k) x :=
    ((𝒜.contMDiffOn_chartMap k).of_le (by simp)).contMDiffAt
      ((isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hxsrc)
  have hev : u =ᶠ[𝓝 x] fun y ↦ u (𝒜.chartInv k (𝒜.chartMap k y)) := by
    filter_upwards [(isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hxsrc] with y hy
    rw [𝒜.chartInv_chartMap k hy]
  exact (h1.comp x h2).congr_of_eventuallyEq hev

end Transitions

end SmoothTwoForm.IsKahler
end TauCeti
