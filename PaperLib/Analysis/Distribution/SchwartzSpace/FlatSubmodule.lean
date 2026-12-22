module

public import Mathlib.Analysis.Distribution.Support

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Flat Schwartz Submodules, Orthant Splitting, and Flat Annihilators

This module develops flat Schwartz submodules `SchwartzMap.flatSubmodule`, the topological
direct-product splitting across coordinate hyperplanes into closed-orthant Schwartz subspaces on
`EuclideanSpace ℝ (Fin d)`, and the dual annihilator `TemperedDistribution.flatAnnihilator`:

1. **Flat Schwartz submodules**: `SchwartzMap.flatSubmodule 𝕜 A` consists of all `f ∈ 𝓢(E, F)` with
   `iteratedFDeriv ℝ n f x = 0` for all `n : ℕ` and `x ∈ A`. It is a closed `𝕜`-submodule, antitone
   in `A`, invariant under `closure`, converts unions to infima, and is stable under `∂_{m}` and
   `smulLeftCLM`.
2. **Coordinate hyperplanes, orthants, and orthant splitting**: on `EuclideanSpace ℝ (Fin d)`, the
   closed submodule `SchwartzMap.orthantSchwartzSubmodule d σ` of functions vanishing outside
   `closedOrthant d σ` lies in `flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)`, and orthant
   truncation gives a continuous linear equivalence `SchwartzMap.flatAllHyperplanesCLE d`.
3. **Density and tempered flat annihilators**: on a finite-dimensional real normed space `E`,
   compactly supported Schwartz functions with support disjoint from `closure A` are dense in
   `flatSubmodule ℂ A`. Hence every tempered distribution with `dsupport T ⊆ A` lies in
   `TemperedDistribution.flatAnnihilator A`. Bump, Gaussian, and Dirac witnesses prove nontriviality
   and strictness.

## Main declarations

* `SchwartzMap.flatSubmodule`, `SchwartzMap.mem_flatSubmodule_iff`,
  `SchwartzMap.flatSubmodule_empty`, `SchwartzMap.flatSubmodule_mono`,
  `SchwartzMap.flatSubmodule_union`, `SchwartzMap.flatSubmodule_iUnion`,
  `SchwartzMap.flatSubmodule_biUnion`, `SchwartzMap.flatSubmodule_closure`,
  `SchwartzMap.isClosed_flatSubmodule`, `SchwartzMap.lineDerivOp_mem_flatSubmodule`,
  `SchwartzMap.smulLeftCLM_mem_flatSubmodule`,
  `SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open`,
  `SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset`,
  `SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport`.
* `SchwartzMap.coordHyperplane`, `SchwartzMap.coordHyperplaneUnion`,
  `SchwartzMap.closedOrthant`, `SchwartzMap.openOrthant`,
  `SchwartzMap.isClosed_closedOrthant`, `SchwartzMap.closure_openOrthant_eq_closedOrthant`,
  `SchwartzMap.closedOrthant_true_eq_nonneg`, `SchwartzMap.orthantSchwartzSubmodule`,
  `SchwartzMap.isClosed_orthantSchwartzSubmodule`,
  `SchwartzMap.orthantSchwartzSubmodule_le_flatSubmodule_allHyperplanes`,
  `SchwartzMap.orthantRestrictCLM`, `SchwartzMap.flatAllHyperplanesCLE`,
  `SchwartzMap.flatAllHyperplanesCLE_apply_coe`,
  `SchwartzMap.flatAllHyperplanesCLE_symm_apply_coe`.
* `SchwartzMap.dense_hasCompactSupport_disjoint_tsupport_flatSubmodule`,
  `TemperedDistribution.flatAnnihilator`, `TemperedDistribution.mem_flatAnnihilator_iff`,
  `TemperedDistribution.flatAnnihilator_empty`, `TemperedDistribution.flatAnnihilator_mono`,
  `TemperedDistribution.lineDerivOp_mem_flatAnnihilator`,
  `TemperedDistribution.smulLeftCLM_mem_flatAnnihilator`,
  `TemperedDistribution.mem_flatAnnihilator_of_support_subset`,
  `TemperedDistribution.eval_zero_mem_flatAnnihilator_coordHyperplane`.
-/

@[expose] public section

open scoped ContDiff LineDeriv Manifold SchwartzMap Topology
open Filter Metric Set

/-! ### Flat Schwartz submodules -/

namespace SchwartzMap

section FlatSubmodule

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (𝕜) in
/-- The `𝕜`-submodule of Schwartz functions `f ∈ 𝓢(E, F)` flat on `A : Set E`, meaning all
iterated Fréchet derivatives `iteratedFDeriv ℝ n f` vanish at every point of `A`. -/
noncomputable def flatSubmodule (A : Set E) : Submodule 𝕜 𝓢(E, F) where
  carrier := {f : 𝓢(E, F) | ∀ (n : ℕ) (x : E), x ∈ A → iteratedFDeriv ℝ n f x = 0}
  zero_mem' n x _ := by change iteratedFDeriv ℝ n (0 : E → F) x = 0; simp
  add_mem' {f g} hf hg n x hx := by
    change iteratedFDeriv ℝ n (⇑f + ⇑g) x = 0
    rw [iteratedFDeriv_add_apply ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      ((g.smooth ⊤).contDiffAt.of_le (mod_cast le_top)), hf n x hx, hg n x hx, add_zero]
  smul_mem' c {f} hf n x hx := by
    change iteratedFDeriv ℝ n (fun y ↦ c • f y) x = 0
    rw [iteratedFDeriv_const_smul_apply' ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)),
      hf n x hx, smul_zero]

@[simp, grind =]
theorem mem_flatSubmodule_iff {A : Set E} {f : 𝓢(E, F)} :
    f ∈ flatSubmodule 𝕜 A ↔ ∀ (n : ℕ) (x : E), x ∈ A → iteratedFDeriv ℝ n f x = 0 := Iff.rfl

/-- A Schwartz function flat on `A` vanishes pointwise on `A`. -/
theorem apply_eq_zero_of_mem_flatSubmodule {A : Set E} {f : 𝓢(E, F)}
    (hf : f ∈ flatSubmodule 𝕜 A) {x : E} (hx : x ∈ A) : f x = 0 := by
  simpa [iteratedFDeriv_zero_apply] using congrArg (fun L ↦ L Fin.elim0) (hf 0 x hx)

@[simp]
theorem flatSubmodule_empty : (flatSubmodule 𝕜 (∅ : Set E) : Submodule 𝕜 𝓢(E, F)) = ⊤ := by
  ext f; simp

/-- The flat submodule is antitone in the vanishing set `A`. -/
theorem flatSubmodule_mono {A B : Set E} (h : A ⊆ B) :
    (flatSubmodule 𝕜 B : Submodule 𝕜 𝓢(E, F)) ≤ flatSubmodule 𝕜 A :=
  fun _ hf n x hx ↦ hf n x (h hx)

/-- Flatness on a binary union is the infimum of the flat submodules. -/
theorem flatSubmodule_union (A B : Set E) :
    (flatSubmodule 𝕜 (A ∪ B) : Submodule 𝕜 𝓢(E, F)) = flatSubmodule 𝕜 A ⊓ flatSubmodule 𝕜 B := by
  ext f; simp only [mem_flatSubmodule_iff, Submodule.mem_inf, mem_union]
  exact ⟨fun hf ↦ ⟨fun n x hx ↦ hf n x (Or.inl hx), fun n x hx ↦ hf n x (Or.inr hx)⟩,
    fun ⟨hA, hB⟩ n x hx ↦ hx.elim (hA n x) (hB n x)⟩

/-- Flatness on an indexed union is the infimum of the flat submodules. -/
theorem flatSubmodule_iUnion {ι : Type*} (A : ι → Set E) :
    (flatSubmodule 𝕜 (⋃ i, A i) : Submodule 𝕜 𝓢(E, F)) = ⨅ i, flatSubmodule 𝕜 (A i) := by
  ext f; simp only [mem_flatSubmodule_iff, Submodule.mem_iInf, mem_iUnion]
  exact ⟨fun hf i n x hx ↦ hf n x ⟨i, hx⟩, fun hf n x ⟨i, hx⟩ ↦ hf i n x hx⟩

/-- Flatness on a bounded indexed union is the corresponding infimum of flat submodules. -/
theorem flatSubmodule_biUnion {ι : Type*} (s : Set ι) (A : ι → Set E) :
    (flatSubmodule 𝕜 (⋃ i ∈ s, A i) : Submodule 𝕜 𝓢(E, F)) = ⨅ i ∈ s, flatSubmodule 𝕜 (A i) := by
  ext f; simp only [mem_flatSubmodule_iff, Submodule.mem_iInf, mem_iUnion]
  exact ⟨fun hf i hi n x hx ↦ hf n x ⟨i, hi, hx⟩, fun hf n x ⟨i, hi, hx⟩ ↦ hf i hi n x hx⟩

/-- By continuity of iterated Fréchet derivatives, flatness on `A` agrees with flatness on
`closure A`. -/
@[simp]
theorem flatSubmodule_closure (A : Set E) :
    (flatSubmodule 𝕜 (closure A) : Submodule 𝕜 𝓢(E, F)) = flatSubmodule 𝕜 A :=
  le_antisymm (flatSubmodule_mono subset_closure) fun f hf n _ hx ↦
    closure_minimal (fun y hy ↦ hf n y hy)
      (isClosed_eq ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)) continuous_const) hx

private theorem continuous_eval_iteratedFDeriv (n : ℕ) (x : E) :
    Continuous (fun f : 𝓢(E, F) ↦ iteratedFDeriv ℝ n f x) := by
  let L : 𝓢(E, F) →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F :=
    { toFun := fun f ↦ iteratedFDeriv ℝ n f x
      map_add' := fun f g ↦ iteratedFDeriv_add_apply
        ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
        ((g.smooth ⊤).contDiffAt.of_le (mod_cast le_top))
      map_smul' := fun c f ↦ iteratedFDeriv_const_smul_apply'
        ((f.smooth ⊤).contDiffAt.of_le (mod_cast le_top)) }
  exact WithSeminorms.continuous_normedSpace_rng
    (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F) (schwartz_withSeminorms ℝ E F) L
    ⟨{(0, n)}, 1, fun f ↦ by
      simpa [L, Seminorm.comp_apply, schwartzSeminormFamily_apply] using
        norm_iteratedFDeriv_le_seminorm ℝ f n x⟩

/-- Every flat Schwartz submodule is closed in the Schwartz topology. -/
theorem isClosed_flatSubmodule (A : Set E) :
    IsClosed ((flatSubmodule 𝕜 A : Submodule 𝕜 𝓢(E, F)) : Set 𝓢(E, F)) := by
  rw [show ((flatSubmodule 𝕜 A : Submodule 𝕜 𝓢(E, F)) : Set 𝓢(E, F)) =
      ⋂ (n : ℕ), ⋂ x ∈ A, {f : 𝓢(E, F) | iteratedFDeriv ℝ n f x = 0} by ext f; simp]
  exact isClosed_iInter fun n ↦ isClosed_biInter fun x _ ↦
    isClosed_eq (continuous_eval_iteratedFDeriv n x) continuous_const

/-- Directional differentiation preserves flatness on any subset `A`. -/
theorem lineDerivOp_mem_flatSubmodule {A : Set E} {f : 𝓢(E, F)}
    (hf : f ∈ flatSubmodule 𝕜 A) (m : E) : ∂_{m} f ∈ flatSubmodule 𝕜 A := by
  intro n x hx
  have hle : ‖iteratedFDeriv ℝ n (∂_{m} f : 𝓢(E, F)) x‖ ≤
      ‖m‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
    rw [show ⇑(∂_{m} f : 𝓢(E, F)) = fun y ↦ fderiv ℝ f y m from
      funext (lineDerivOp_apply_eq_fderiv m f), ← norm_iteratedFDeriv_fderiv]
    exact norm_iteratedFDeriv_clm_apply_const
      (((f.smooth ⊤).fderiv_right (m := ∞) (by simp)).contDiffAt.of_le (mod_cast le_top)) le_rfl
  rw [hf (n + 1) x hx, norm_zero, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Iterated directional differentiation preserves flatness on any subset `A`. -/
theorem iteratedLineDerivOp_mem_flatSubmodule {A : Set E} {f : 𝓢(E, F)}
    (hf : f ∈ flatSubmodule 𝕜 A) {n : ℕ} (m : Fin n → E) : ∂^{m} f ∈ flatSubmodule 𝕜 A := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    exact lineDerivOp_mem_flatSubmodule (ih (Fin.tail m)) (m 0)

/-- If a Schwartz function vanishes on an open set `U`, all of its iterated Fréchet derivatives
vanish on `closure U`. -/
theorem iteratedFDeriv_eq_zero_of_eq_zero_on_open {U : Set E} (hU : IsOpen U) {f : 𝓢(E, F)}
    (hf : ∀ y ∈ U, f y = 0) (n : ℕ) {x : E} (hx : x ∈ closure U) :
    iteratedFDeriv ℝ n f x = 0 := by
  refine closure_minimal (fun y hy ↦ ?_)
    (isClosed_eq ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)) continuous_const) hx
  have hev : (f : E → F) =ᶠ[𝓝 y] (0 : E → F) := Filter.eventually_of_mem (hU.mem_nhds hy) hf
  simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds

/-- A Schwartz function vanishing on an open set `U` is flat on any subset of `closure U`. -/
theorem mem_flatSubmodule_of_eq_zero_on_open {A U : Set E} (hU : IsOpen U) (hAU : A ⊆ closure U)
    {f : 𝓢(E, F)} (hf : ∀ y ∈ U, f y = 0) : f ∈ flatSubmodule 𝕜 A :=
  fun n _ hx ↦ iteratedFDeriv_eq_zero_of_eq_zero_on_open hU hf n (hAU hx)

/-- A Schwartz function vanishing on an open superset of `A` is flat on `A`. -/
theorem mem_flatSubmodule_of_eq_zero_on_open_superset {A U : Set E} (hU : IsOpen U)
    (hAU : A ⊆ U) {f : 𝓢(E, F)} (hf : ∀ y ∈ U, f y = 0) : f ∈ flatSubmodule 𝕜 A :=
  mem_flatSubmodule_of_eq_zero_on_open hU (hAU.trans subset_closure) hf

/-- A Schwartz function whose topological support is disjoint from `A` is flat on `A`. -/
theorem mem_flatSubmodule_of_disjoint_tsupport {A : Set E} {f : 𝓢(E, F)}
    (h : Disjoint (tsupport (f : E → F)) A) : f ∈ flatSubmodule 𝕜 A :=
  mem_flatSubmodule_of_eq_zero_on_open_superset (isClosed_tsupport _).isOpen_compl
    (Set.disjoint_left.mp h.symm) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy

end FlatSubmodule

section FlatSubmoduleSmul

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- Left multiplication by any function `g : E → 𝕜` (via `SchwartzMap.smulLeftCLM`, which equals
`0` if `g` does not have temperate growth) preserves flatness on `A`. -/
theorem smulLeftCLM_mem_flatSubmodule {A : Set E} (g : E → 𝕜) {f : 𝓢(E, F)}
    (hf : f ∈ flatSubmodule 𝕜 A) : smulLeftCLM F g f ∈ flatSubmodule 𝕜 A := by
  by_cases hg : g.HasTemperateGrowth
  · intro n x hx
    rw [show ⇑(smulLeftCLM F g f) = fun y ↦ g y • f y from funext (smulLeftCLM_apply_apply hg f)]
    have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := 𝕜) (n := n) hg.1 (f.smooth ⊤) x
      (mod_cast le_top)
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [hf (n - i) x hx]] at hle
    exact norm_le_zero_iff.mp hle
  · rw [show smulLeftCLM F g f = 0 by ext x; simp [smulLeftCLM, hg]]
    exact Submodule.zero_mem _

end FlatSubmoduleSmul

/-! ### Coordinate hyperplanes, orthants, and orthant direct-product splitting -/

section Orthants

/-- The `j`-th coordinate hyperplane `{x | x j = 0}` in `EuclideanSpace ℝ (Fin d)`. -/
def coordHyperplane (d : ℕ) (j : Fin d) : Set (EuclideanSpace ℝ (Fin d)) := {x | x j = 0}

@[simp, grind =]
theorem mem_coordHyperplane_iff {d : ℕ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordHyperplane d j ↔ x j = 0 := Iff.rfl

/-- Every coordinate hyperplane is closed. -/
theorem isClosed_coordHyperplane (d : ℕ) (j : Fin d) : IsClosed (coordHyperplane d j) :=
  isClosed_eq (EuclideanSpace.proj j).continuous continuous_const

/-- The union `⋃ j ∈ I, {x | x j = 0}` of coordinate hyperplanes indexed by `I : Set (Fin d)`. -/
def coordHyperplaneUnion (d : ℕ) (I : Set (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ j ∈ I, coordHyperplane d j

@[simp, grind =]
theorem mem_coordHyperplaneUnion_iff {d : ℕ} {I : Set (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordHyperplaneUnion d I ↔ ∃ j ∈ I, x j = 0 := by simp [coordHyperplaneUnion]

theorem mem_coordHyperplaneUnion_univ_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordHyperplaneUnion d Set.univ ↔ ∃ j : Fin d, x j = 0 := by simp

/-- Every union of coordinate hyperplanes in `EuclideanSpace ℝ (Fin d)` is closed. -/
theorem isClosed_coordHyperplaneUnion (d : ℕ) (I : Set (Fin d)) :
    IsClosed (coordHyperplaneUnion d I) :=
  I.toFinite.isClosed_biUnion fun j _ ↦ isClosed_coordHyperplane d j

@[simp]
theorem coordHyperplaneUnion_empty (d : ℕ) : coordHyperplaneUnion d ∅ = ∅ := by
  simp [coordHyperplaneUnion]

@[simp]
theorem coordHyperplaneUnion_singleton (d : ℕ) (j : Fin d) :
    coordHyperplaneUnion d {j} = coordHyperplane d j := by simp [coordHyperplaneUnion]

/-- The closed orthant of `EuclideanSpace ℝ (Fin d)` indexed by `σ : Fin d → Bool`, with `true`
selecting `0 ≤ x j` and `false` selecting `x j ≤ 0`. -/
def closedOrthant (d : ℕ) (σ : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, if σ j then 0 ≤ x j else x j ≤ 0}

/-- The open orthant of `EuclideanSpace ℝ (Fin d)` indexed by `σ : Fin d → Bool`, with `true`
selecting `0 < x j` and `false` selecting `x j < 0`. -/
def openOrthant (d : ℕ) (σ : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, if σ j then 0 < x j else x j < 0}

@[simp, grind =]
theorem mem_closedOrthant_iff {d : ℕ} {σ : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedOrthant d σ ↔ ∀ j, if σ j then 0 ≤ x j else x j ≤ 0 := Iff.rfl

@[simp, grind =]
theorem mem_openOrthant_iff {d : ℕ} {σ : Fin d → Bool} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openOrthant d σ ↔ ∀ j, if σ j then 0 < x j else x j < 0 := Iff.rfl

/-- Every open orthant is contained in the corresponding closed orthant. -/
theorem openOrthant_subset_closedOrthant (d : ℕ) (σ : Fin d → Bool) :
    openOrthant d σ ⊆ closedOrthant d σ := fun x hx j ↦ by
  have hxj := hx j
  cases h : σ j <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hxj ⊢ <;> exact hxj.le

/-- Every closed orthant is closed. -/
theorem isClosed_closedOrthant (d : ℕ) (σ : Fin d → Bool) : IsClosed (closedOrthant d σ) := by
  rw [show closedOrthant d σ =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | if σ j then 0 ≤ x j else x j ≤ 0} by
    ext x; simp]
  refine isClosed_iInter fun j ↦ ?_
  cases h : σ j
  · simpa [h] using isClosed_le (EuclideanSpace.proj j).continuous continuous_const
  · simpa [h] using isClosed_le continuous_const (EuclideanSpace.proj j).continuous

/-- Every open orthant is open. -/
theorem isOpen_openOrthant (d : ℕ) (σ : Fin d → Bool) : IsOpen (openOrthant d σ) := by
  rw [show openOrthant d σ =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | if σ j then 0 < x j else x j < 0} by
    ext x; simp]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  cases h : σ j
  · simpa [h] using isOpen_lt (EuclideanSpace.proj j).continuous continuous_const
  · simpa [h] using isOpen_lt continuous_const (EuclideanSpace.proj j).continuous

private theorem tendsto_add_inv_smul {d : ℕ} (x dir : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • dir) atTop (𝓝 x) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.add (hinv.smul (tendsto_const_nhds (x := dir)))

/-- The closure of an open orthant is the corresponding closed orthant. -/
theorem closure_openOrthant_eq_closedOrthant (d : ℕ) (σ : Fin d → Bool) :
    closure (openOrthant d σ) = closedOrthant d σ := by
  refine subset_antisymm
    ((isClosed_closedOrthant d σ).closure_subset_iff.mpr (openOrthant_subset_closedOrthant d σ))
    fun x hx ↦ ?_
  let dir : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ if σ j then (1 : ℝ) else -1)
  refine mem_closure_of_tendsto (tendsto_add_inv_smul x dir) (.of_forall fun n j ↦ ?_)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hxj := hx j
  cases h : σ j <;> simp only [h, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, dir] at hxj ⊢ <;> linarith

/-- The closed all-`true` orthant is `{x | ∀ j, 0 ≤ x j}`. -/
theorem closedOrthant_true_eq_nonneg (d : ℕ) :
    closedOrthant d (fun _ ↦ true) = {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 ≤ x j} := by ext x; simp

/-- The open all-`true` orthant is `{x | ∀ j, 0 < x j}`. -/
theorem openOrthant_true_eq_pos (d : ℕ) :
    openOrthant d (fun _ ↦ true) = {x : EuclideanSpace ℝ (Fin d) | ∀ j, 0 < x j} := by ext x; simp

/-- Distinct orthants have disjoint open and closed parts. -/
theorem disjoint_openOrthant_closedOrthant {d : ℕ} {σ τ : Fin d → Bool} (h : σ ≠ τ) :
    Disjoint (openOrthant d σ) (closedOrthant d τ) :=
  Set.disjoint_left.mpr fun x hxσ hxτ ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have h1 := hxσ j; have h2 := hxτ j
    cases hs : σ j <;> cases ht : τ j <;> simp_all <;> linarith

/-- Any point in a closed orthant outside its open orthant lies on a coordinate hyperplane. -/
theorem closedOrthant_diff_openOrthant_subset (d : ℕ) (σ : Fin d → Bool) :
    closedOrthant d σ \ openOrthant d σ ⊆ coordHyperplaneUnion d Set.univ := fun x ⟨hxcl, hxop⟩ ↦ by
  rw [mem_coordHyperplaneUnion_univ_iff]
  simp only [mem_openOrthant_iff, not_forall] at hxop
  obtain ⟨j, hj⟩ := hxop; have hcl := hxcl j
  refine ⟨j, ?_⟩
  cases hs : σ j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcl hj <;> linarith

/-- Every coordinate hyperplane lies in the closure of the complement of any closed orthant. -/
theorem coordHyperplane_subset_closure_compl_closedOrthant (d : ℕ) (σ : Fin d → Bool) (j : Fin d) :
    coordHyperplane d j ⊆ closure (closedOrthant d σ)ᶜ := fun x hx ↦ by
  let dir : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i = j then (if σ j then (-1 : ℝ) else 1) else 0)
  refine mem_closure_of_tendsto (tendsto_add_inv_smul x dir) (.of_forall fun n hmem ↦ ?_)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hmemj := hmem j; have hxj : x j = 0 := hx
  cases hs : σ j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, dir, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hxj] at hmemj <;> linarith

/-- The union of all coordinate hyperplanes lies in the closure of the complement of each closed
orthant. -/
theorem coordHyperplaneUnion_subset_closure_compl_closedOrthant (d : ℕ) (σ : Fin d → Bool) :
    coordHyperplaneUnion d Set.univ ⊆ closure (closedOrthant d σ)ᶜ :=
  iUnion₂_subset fun j _ ↦ coordHyperplane_subset_closure_compl_closedOrthant d σ j

/-- The complex submodule of Schwartz functions on `EuclideanSpace ℝ (Fin d)` vanishing outside
`closedOrthant d σ`. -/
noncomputable def orthantSchwartzSubmodule (d : ℕ) (σ : Fin d → Bool) :
    Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) where
  carrier := {f | ∀ x ∉ closedOrthant d σ, f x = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg x hx := by change f x + g x = 0; rw [hf x hx, hg x hx, add_zero]
  smul_mem' c {f} hf x hx := by change c • f x = 0; rw [hf x hx, smul_zero]

@[simp, grind =]
theorem mem_orthantSchwartzSubmodule_iff {d : ℕ} {σ : Fin d → Bool}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    f ∈ orthantSchwartzSubmodule d σ ↔ ∀ x ∉ closedOrthant d σ, f x = 0 := Iff.rfl

/-- Membership in `orthantSchwartzSubmodule d σ` is equivalent to
`tsupport f ⊆ closedOrthant d σ`. -/
theorem mem_orthantSchwartzSubmodule_iff_tsupport_subset {d : ℕ} {σ : Fin d → Bool}
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} :
    f ∈ orthantSchwartzSubmodule d σ ↔
      tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ closedOrthant d σ :=
  ⟨fun hf ↦ closure_minimal (fun x hx ↦ by by_contra hn; exact hx (hf x hn))
      (isClosed_closedOrthant d σ),
    fun hsupp _ hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hsupp hm))⟩

/-- Every orthant Schwartz submodule is closed in the Schwartz topology. -/
theorem isClosed_orthantSchwartzSubmodule (d : ℕ) (σ : Fin d → Bool) :
    IsClosed (orthantSchwartzSubmodule d σ : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
  rw [show (orthantSchwartzSubmodule d σ : Set 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
      ⋂ x ∈ (closedOrthant d σ)ᶜ, {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) | f x = 0} by ext f; simp]
  exact isClosed_biInter fun x _ ↦
    isClosed_eq ((BoundedContinuousFunction.evalCLM ℂ x).comp
      (toBoundedContinuousFunctionCLM ℂ _ ℂ)).continuous continuous_const

/-- Every Schwartz function supported in a closed orthant is flat on all coordinate hyperplanes. -/
theorem orthantSchwartzSubmodule_le_flatSubmodule_allHyperplanes (d : ℕ) (σ : Fin d → Bool) :
    orthantSchwartzSubmodule d σ ≤ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :=
  fun _ hf ↦ mem_flatSubmodule_of_eq_zero_on_open (isClosed_closedOrthant d σ).isOpen_compl
    (coordHyperplaneUnion_subset_closure_compl_closedOrthant d σ) (fun _ hy ↦ hf _ hy)

private theorem hasFDerivAt_indicator_closedOrthant {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (σ : Fin d → Bool) {h : EuclideanSpace ℝ (Fin d) → G} (hdiff : Differentiable ℝ h)
    (h0 : ∀ x ∈ coordHyperplaneUnion d Set.univ, h x = 0)
    (h1 : ∀ x ∈ coordHyperplaneUnion d Set.univ, fderiv ℝ h x = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Set.indicator (closedOrthant d σ) h)
      (Set.indicator (closedOrthant d σ) (fderiv ℝ h) x) x := by
  by_cases hxop : x ∈ openOrthant d σ
  · rw [Set.indicator_of_mem (openOrthant_subset_closedOrthant d σ hxop)]
    exact (hdiff x).hasFDerivAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((isOpen_openOrthant d σ).mem_nhds hxop) fun _ hy ↦
        Set.indicator_of_mem (openOrthant_subset_closedOrthant d σ hy) h
  · by_cases hxcl : x ∈ closedOrthant d σ
    · have hxhyp := closedOrthant_diff_openOrthant_subset d σ ⟨hxcl, hxop⟩
      rw [Set.indicator_of_mem hxcl, h1 x hxhyp, hasFDerivAt_iff_isLittleO]
      have hlittle : (fun y ↦ h y) =o[𝓝 x] (fun y ↦ y - x) := by
        simpa [h0 x hxhyp, h1 x hxhyp] using (hdiff x).hasFDerivAt.isLittleO
      have hbig : Set.indicator (closedOrthant d σ) h =O[𝓝 x] h :=
        Asymptotics.IsBigO.of_bound 1 (.of_forall fun y ↦ by
          rw [one_mul]; by_cases hy : y ∈ closedOrthant d σ <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy])
      simpa [Set.indicator_of_mem hxcl, h0 x hxhyp] using hbig.trans_isLittleO hlittle
    · rw [Set.indicator_of_notMem hxcl]
      exact (hasFDerivAt_const (0 : G) x).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isClosed_closedOrthant d σ).isOpen_compl.mem_nhds hxcl)
          fun _ hy ↦ Set.indicator_of_notMem hy h

private theorem iteratedFDeriv_indicator_closedOrthant_aux {d : ℕ} (σ : Fin d → Bool)
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : f ∈ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)) (n : ℕ) :
    iteratedFDeriv ℝ n (Set.indicator (closedOrthant d σ) (f : EuclideanSpace ℝ (Fin d) → ℂ)) =
      Set.indicator (closedOrthant d σ) (iteratedFDeriv ℝ n f) ∧
    Differentiable ℝ (iteratedFDeriv ℝ n (Set.indicator (closedOrthant d σ) (f : _ → ℂ))) := by
  have hstep : ∀ m : ℕ, Differentiable ℝ
      (Set.indicator (closedOrthant d σ) (iteratedFDeriv ℝ m f)) := fun m x ↦
    (hasFDerivAt_indicator_closedOrthant σ
      ((f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m))
      (fun y hy ↦ hf m y hy) (fun y hy ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, hf (m + 1) y hy, map_zero])
      x).differentiableAt
  induction n with
  | zero =>
    have hEq : iteratedFDeriv ℝ 0 (Set.indicator (closedOrthant d σ) (f : _ → ℂ)) =
        Set.indicator (closedOrthant d σ) (iteratedFDeriv ℝ 0 f) := by
      ext x m; by_cases hx : x ∈ closedOrthant d σ <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, iteratedFDeriv_zero_apply]
    exact ⟨hEq, hEq ▸ hstep 0⟩
  | succ n ih =>
    have hEq : iteratedFDeriv ℝ (n + 1) (Set.indicator (closedOrthant d σ) (f : _ → ℂ)) =
        Set.indicator (closedOrthant d σ) (iteratedFDeriv ℝ (n + 1) f) := by
      ext x m
      have hfd := (hasFDerivAt_indicator_closedOrthant σ
        ((f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n))
        (fun y hy ↦ hf n y hy) (fun y hy ↦ by
          rw [fderiv_iteratedFDeriv, Function.comp_apply, hf (n + 1) y hy, map_zero]) x).fderiv
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih.1, hfd]
      by_cases hx : x ∈ closedOrthant d σ
      · simp [Set.indicator_of_mem hx, iteratedFDeriv_succ_eq_comp_left]
      · simp [Set.indicator_of_notMem hx]
    exact ⟨hEq, hEq ▸ hstep (n + 1)⟩

/-- Smoothness of the orthant truncation of a Schwartz function flat on all coordinate
hyperplanes. -/
theorem contDiff_indicator_closedOrthant {d : ℕ} (σ : Fin d → Bool)
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : f ∈ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)) :
    ContDiff ℝ ∞ (Set.indicator (closedOrthant d σ) (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  rw [contDiff_iff_continuous_differentiable]
  exact ⟨fun m _ ↦ (iteratedFDeriv_indicator_closedOrthant_aux σ hf m).2.continuous,
    fun m _ ↦ (iteratedFDeriv_indicator_closedOrthant_aux σ hf m).2⟩

/-- Pointwise Schwartz seminorm bound for the orthant truncation of a flat Schwartz function. -/
theorem decay_indicator_closedOrthant {d : ℕ} (σ : Fin d → Bool)
    {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : f ∈ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)) (k n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Set.indicator (closedOrthant d σ) (f : _ → ℂ)) x‖ ≤
      SchwartzMap.seminorm ℂ k n f := by
  rw [(iteratedFDeriv_indicator_closedOrthant_aux σ hf n).1]
  by_cases hx : x ∈ closedOrthant d σ
  · simpa [Set.indicator_of_mem hx] using f.le_seminorm ℂ k n x
  · simp only [Set.indicator_of_notMem hx, norm_zero, mul_zero]; exact apply_nonneg _ _

/-- Continuous linear truncation of a flat Schwartz function to `orthantSchwartzSubmodule d σ`. -/
noncomputable def orthantRestrictCLM (d : ℕ) (σ : Fin d → Bool) :
    (flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :
      Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) →L[ℂ] orthantSchwartzSubmodule d σ where
  toFun f :=
    ⟨{ toFun := Set.indicator (closedOrthant d σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
       smooth' := contDiff_indicator_closedOrthant σ f.property
       decay' := fun k n ↦ ⟨SchwartzMap.seminorm ℂ k n (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
         decay_indicator_closedOrthant σ f.property k n⟩ },
      fun _ hx ↦ Set.indicator_of_notMem hx _⟩
  map_add' _ _ := by ext x; exact congrFun (Set.indicator_add (closedOrthant d σ) _ _) x
  map_smul' c _ := by ext x; exact congrFun (Set.indicator_const_smul (closedOrthant d σ) c _) x
  cont := by
    refine Continuous.subtype_mk ?_ _
    let S : Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)
    let L : S →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      { toFun := fun f ↦
          { toFun := Set.indicator (closedOrthant d σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
            smooth' := contDiff_indicator_closedOrthant σ f.property
            decay' := fun k n ↦ ⟨SchwartzMap.seminorm ℂ k n (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
              decay_indicator_closedOrthant σ f.property k n⟩ }
        map_add' := fun _ _ ↦ by ext x; exact congrFun (Set.indicator_add (closedOrthant d σ) _ _) x
        map_smul' := fun c _ ↦ by
          ext x; exact congrFun (Set.indicator_const_smul (closedOrthant d σ) c _) x }
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ _ ℂ)
        (f := S.subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ _ ℂ) L fun p ↦ ⟨{p}, 1, fun f ↦ by
        rw [Finset.sup_singleton, one_smul, SeminormFamily.comp_apply, Seminorm.comp_apply,
          Seminorm.comp_apply, schwartzSeminormFamily_apply, Submodule.coe_subtype]
        exact seminorm_le_bound ℂ p.1 p.2 (L f) (apply_nonneg _ _)
          (decay_indicator_closedOrthant σ f.property p.1 p.2)⟩

@[simp]
theorem orthantRestrictCLM_apply_coe (d : ℕ) (σ : Fin d → Bool)
    (f : (flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :
      Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) (x : EuclideanSpace ℝ (Fin d)) :
    ((orthantRestrictCLM d σ f : orthantSchwartzSubmodule d σ) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x =
      Set.indicator (closedOrthant d σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x := rfl

/-- **Orthant direct-product splitting of flat Schwartz functions**: the space of Schwartz
functions on `EuclideanSpace ℝ (Fin d)` flat on all coordinate hyperplanes is topologically linearly
isomorphic to the finite product of the `2^d` orthant Schwartz submodules. -/
noncomputable def flatAllHyperplanesCLE (d : ℕ) :
    (flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :
      Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ≃L[ℂ]
      ((σ : Fin d → Bool) → orthantSchwartzSubmodule d σ) where
  toFun f σ := orthantRestrictCLM d σ f
  map_add' f g := funext fun σ ↦ (orthantRestrictCLM d σ).map_add f g
  map_smul' c f := funext fun σ ↦ (orthantRestrictCLM d σ).map_smul c f
  invFun g :=
    ⟨∑ σ : Fin d → Bool, (g σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      Submodule.sum_mem _ fun σ _ ↦
        orthantSchwartzSubmodule_le_flatSubmodule_allHyperplanes d σ (g σ).property⟩
  left_inv f := by
    ext x; simp only [sum_apply]
    by_cases hxhyp : x ∈ coordHyperplaneUnion d Set.univ
    · have hfx : (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x = 0 :=
        apply_eq_zero_of_mem_flatSubmodule f.property hxhyp
      rw [hfx]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      change Set.indicator (closedOrthant d σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x = 0
      by_cases hx : x ∈ closedOrthant d σ
      · rw [Set.indicator_of_mem hx, hfx]
      · exact Set.indicator_of_notMem hx _
    · let σ₀ : Fin d → Bool := fun j ↦ decide (0 ≤ x j)
      have hxop : x ∈ openOrthant d σ₀ := fun j ↦ by
        have hne : x j ≠ 0 := fun hj ↦ hxhyp (mem_coordHyperplaneUnion_univ_iff.mpr ⟨j, hj⟩)
        by_cases hpos : 0 ≤ x j
        · simp [σ₀, hpos, lt_of_le_of_ne hpos hne.symm]
        · simp [σ₀, hpos, lt_of_not_ge hpos]
      rw [Finset.sum_eq_single σ₀]
      · exact Set.indicator_of_mem (openOrthant_subset_closedOrthant d σ₀ hxop) _
      · exact fun σ _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_openOrthant_closedOrthant hne.symm) hxop) _
      · exact fun h ↦ absurd (Finset.mem_univ σ₀) h
  right_inv g := by
    ext σ x
    change Set.indicator (closedOrthant d σ)
      (∑ τ : Fin d → Bool, (g τ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x = (g σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x
    by_cases hxcl : x ∈ closedOrthant d σ
    · rw [Set.indicator_of_mem hxcl, sum_apply]
      by_cases hxop : x ∈ openOrthant d σ
      · rw [Finset.sum_eq_single σ]
        · exact fun τ _ hne ↦ (g τ).property x
            (Set.disjoint_left.mp (disjoint_openOrthant_closedOrthant hne.symm) hxop)
        · exact fun h ↦ absurd (Finset.mem_univ σ) h
      · have hzero : ∀ τ, (g τ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x = 0 := fun τ ↦
          apply_eq_zero_of_mem_flatSubmodule
            (orthantSchwartzSubmodule_le_flatSubmodule_allHyperplanes d τ (g τ).property)
            (closedOrthant_diff_openOrthant_subset d σ ⟨hxcl, hxop⟩)
        simp [hzero]
    · rw [Set.indicator_of_notMem hxcl, (g σ).property x hxcl]
  continuous_toFun := continuous_pi fun σ ↦ (orthantRestrictCLM d σ).continuous
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

@[simp]
theorem flatAllHyperplanesCLE_apply_coe (d : ℕ)
    (f : (flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :
      Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)))
    (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    ((flatAllHyperplanesCLE d f σ : orthantSchwartzSubmodule d σ) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x =
      Set.indicator (closedOrthant d σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x := rfl

@[simp]
theorem flatAllHyperplanesCLE_symm_apply_coe (d : ℕ)
    (g : (σ : Fin d → Bool) → orthantSchwartzSubmodule d σ) :
    ((flatAllHyperplanesCLE d).symm g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
      ∑ σ : Fin d → Bool, (g σ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := rfl

/-- The iterated Fréchet derivatives of the `σ`-th orthant component of `flatAllHyperplanesCLE d f`
are the truncations of the iterated Fréchet derivatives of `f` to `closedOrthant d σ`. -/
theorem iteratedFDeriv_flatAllHyperplanesCLE_apply (d : ℕ)
    (f : (flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) :
      Submodule ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) (σ : Fin d → Bool) (n : ℕ) :
    iteratedFDeriv ℝ n (((flatAllHyperplanesCLE d f σ : orthantSchwartzSubmodule d σ) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
      Set.indicator (closedOrthant d σ)
        (iteratedFDeriv ℝ n ((f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : _ → ℂ)) :=
  (iteratedFDeriv_indicator_closedOrthant_aux σ f.property n).1

end Orthants

/-! ### Density of compactly supported flat functions away from `A` -/

section Density

open MeasureTheory
open scoped Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iteratedFDeriv_le_seminorm_mul_pow {f : 𝓢(E, F)} {y : E}
    (hf : ∀ m : ℕ, iteratedFDeriv ℝ m f y = 0) (j r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℝ 0 (j + r) f * ‖x - y‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using norm_iteratedFDeriv_le_seminorm ℝ f j x
  | succ r ih =>
    have hmvt := (convex_closedBall y ‖x - y‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℝ 0 (j + (r + 1)) f * ‖x - y‖ ^ r)
      (fun z _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : ‖z - y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (mem_closedBall_self (norm_nonneg (x - y))) (mem_closedBall.mpr (by rw [dist_eq_norm]))
    rw [hf j, sub_zero, mul_assoc, ← pow_succ] at hmvt
    exact hmvt

private theorem norm_convolution_le_integral_norm
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → ℝ} (hu1 : ∀ t, ‖u t‖ ≤ 1) {g : E → G} (hcg : HasCompactSupport g)
    (hg : Continuous g) (x : E) :
    ‖(u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ≤ ∫ y, ‖g y‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((hg.norm.integrable_of_hasCompactSupport hcg.norm).comp_sub_left x)
      (.of_forall fun t ↦ by
        simp only [ContinuousLinearMap.lsmul_apply, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hu1 t))).trans_eq
      (integral_sub_left_eq_self (fun y ↦ ‖g y‖) μ x)

private theorem norm_iteratedFDeriv_convolution_sameUniv_le.{u}
    {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E']
    {μ : Measure E'} [μ.IsAddHaarMeasure] {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E' → ℝ} (hu : LocallyIntegrable u μ) (hu1 : ∀ t, ‖u t‖ ≤ 1)
    {g : E' → G} (hcg : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ n (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ≤
      ∫ y, ‖iteratedFDeriv ℝ n g y‖ ∂μ := by
  induction n generalizing G g x with
  | zero =>
    simp_rw [norm_iteratedFDeriv_zero]
    exact norm_convolution_le_integral_norm hu1 hcg hg.continuous x
  | succ n ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) =
        u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ g by
      ext z v
      rw [(hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu
        (hg.of_le (mod_cast le_top)) z).fderiv]; rfl]
    exact ih (hcg.fderiv ℝ) (hg.fderiv_right (m := ∞) (by simp)) x

private theorem exists_smooth_distance_cutoff [FiniteDimensional ℝ E] (K : Set E) :
    ∃ (C : ℕ → ℝ) (η : ℝ → E → ℝ),
      (∀ n, 0 ≤ C n) ∧ ∀ {ε : ℝ}, 0 < ε → ContDiff ℝ ∞ (η ε) ∧
        (∀ x, infDist x K < ε → η ε x = 1) ∧ (∀ x, 3 * ε < infDist x K → η ε x = 0) ∧
        (∀ n x, ‖iteratedFDeriv ℝ n (η ε) x‖ ≤ C n * ε⁻¹ ^ n) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ : E → ℝ := b.normed μ
  let C : ℕ → ℝ := fun n ↦ ∫ y, ‖iteratedFDeriv ℝ n ρ y‖ ∂μ
  let U : ℝ → Set E := fun ε ↦ {z : E | infDist z K ≤ 2 * ε}
  let ρs : ℝ → E → ℝ := fun ε y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)
  let η : ℝ → E → ℝ := fun ε ↦
    (Set.indicator (U ε) (fun _ ↦ (1 : ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (ρs ε)
  refine ⟨C, η, fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _, fun {ε} hε ↦ ?_⟩
  have hu_loc : LocallyIntegrable (Set.indicator (U ε) (fun _ ↦ (1 : ℝ))) μ :=
    (locallyIntegrable_const (1 : ℝ)).indicator
      (isClosed_le (continuous_infDist_pt (s := K)) continuous_const).measurableSet
  have hu1 : ∀ t, ‖Set.indicator (U ε) (fun _ ↦ (1 : ℝ)) t‖ ≤ 1 := fun t ↦ by
    by_cases ht : t ∈ U ε <;> simp [ht]
  have hρs_smooth : ContDiff ℝ ∞ (ρs ε) :=
    (b.contDiff_normed.comp (contDiff_const.smul contDiff_id)).const_smul _
  have hρs_cpt : HasCompactSupport (ρs ε) :=
    (b.hasCompactSupport_normed.comp_smul (inv_ne_zero hε.ne')).smul_left
      (f := fun _ ↦ (ε ^ Module.finrank ℝ E)⁻¹)
  have hρs_supp : ∀ y, ε ≤ ‖y‖ → ρs ε y = 0 := fun y hy ↦ by
    have h1 : 1 ≤ ‖ε⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      exact (one_le_inv_mul₀ hε).mpr hy
    have h0 : ρ (ε⁻¹ • y) = 0 := by
      by_contra hne
      have hmem : ε⁻¹ • y ∈ Function.support ρ := hne
      rw [b.support_normed_eq, mem_ball_zero_iff] at hmem; exact not_lt_of_ge h1 hmem
    simp [ρs, h0]
  have hρs_int : ∫ y, ρs ε y ∂μ = 1 := by
    simp only [ρs, smul_eq_mul, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg μ ρ hε.le, smul_eq_mul, b.integral_normed,
      mul_one, inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]
  refine ⟨hρs_cpt.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu_loc hρs_smooth,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun n x ↦ ?_⟩
  · have hEq : ∀ t, Set.indicator (U ε) (fun _ ↦ (1 : ℝ)) t • ρs ε (x - t) = ρs ε (x - t) :=
      fun t ↦ if hlt : ‖x - t‖ < ε then by
        have ht : t ∈ U ε := calc
          infDist t K ≤ infDist x K + dist t x := infDist_le_infDist_add_dist
          _ = infDist x K + ‖x - t‖ := by rw [dist_comm, dist_eq_norm]
          _ ≤ 2 * ε := by linarith
        simp [ht]
      else by rw [hρs_supp (x - t) (not_lt.mp hlt), smul_zero]
    change ∫ t, Set.indicator (U ε) (fun _ ↦ (1 : ℝ)) t • ρs ε (x - t) ∂μ = 1
    simp_rw [hEq]; rw [integral_sub_left_eq_self (ρs ε) μ x, hρs_int]
  · have hEq : ∀ t, Set.indicator (U ε) (fun _ ↦ (1 : ℝ)) t • ρs ε (x - t) = 0 := fun t ↦
      if hlt : ‖x - t‖ < ε then by
        have htri : infDist x K ≤ infDist t K + ‖x - t‖ := by
          simpa [dist_eq_norm] using infDist_le_infDist_add_dist (x := x) (y := t) (s := K)
        have hnot : t ∉ U ε := not_le_of_gt (by linarith : 2 * ε < infDist t K)
        simp [hnot]
      else by rw [hρs_supp (x - t) (not_lt.mp hlt), smul_zero]
    change ∫ t, Set.indicator (U ε) (fun _ ↦ (1 : ℝ)) t • ρs ε (x - t) ∂μ = 0
    simp_rw [hEq, integral_zero]
  · have hconv : ‖iteratedFDeriv ℝ n (η ε) x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ n (ρs ε) y‖ ∂μ := by
      cases n with
      | zero =>
        simp_rw [norm_iteratedFDeriv_zero]
        exact norm_convolution_le_integral_norm hu1 hρs_cpt hρs_smooth.continuous x
      | succ n =>
        simp_rw [← norm_iteratedFDeriv_fderiv]
        rw [show fderiv ℝ (η ε) =
            (Set.indicator (U ε) (fun _ ↦ (1 : ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
              fderiv ℝ (ρs ε) by
          ext z v
          rw [(hρs_cpt.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu_loc
            (hρs_smooth.of_le (mod_cast le_top)) z).fderiv]; rfl]
        exact norm_iteratedFDeriv_convolution_sameUniv_le hu_loc hu1 (hρs_cpt.fderiv ℝ)
          (hρs_smooth.fderiv_right (m := ∞) (by simp)) n x
    refine hconv.trans_eq ?_
    have hderiv : ∀ y, ‖iteratedFDeriv ℝ n (ρs ε) y‖ =
        (ε ^ Module.finrank ℝ E)⁻¹ * ε⁻¹ ^ n * ‖iteratedFDeriv ℝ n ρ (ε⁻¹ • y)‖ := fun y ↦ by
      have h1 : iteratedFDeriv ℝ n (ρs ε) y =
          (ε ^ Module.finrank ℝ E)⁻¹ • iteratedFDeriv ℝ n (fun z ↦ ρ (ε⁻¹ • z)) y :=
        iteratedFDeriv_const_smul_apply'
          ((b.contDiff_normed.comp (contDiff_const.smul contDiff_id)).contDiffAt.of_le
            (mod_cast le_top))
      rw [h1, iteratedFDeriv_comp_const_smul ε⁻¹ (b.contDiff_normed.of_le (mod_cast le_top)),
        norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_assoc]
    simp_rw [hderiv, integral_const_mul]
    rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun z ↦ ‖iteratedFDeriv ℝ n ρ z‖) hε.le,
      smul_eq_mul]
    have hne : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hε.ne'
    field_simp [C]; rfl

private theorem mem_closure_disjoint_of_hasCompactSupport [FiniteDimensional ℝ E]
    (A : Set E) {ψ : 𝓢(E, ℂ)} (hψ : ψ ∈ flatSubmodule ℂ A) (hψc : HasCompactSupport (ψ : E → ℂ)) :
    ψ ∈ closure {χ : 𝓢(E, ℂ) | HasCompactSupport (χ : E → ℂ) ∧
      Disjoint (tsupport (χ : E → ℂ)) (closure A)} := by
  by_cases hA : (closure A).Nonempty
  · have hψcl : ψ ∈ flatSubmodule ℂ (closure A) := by simpa [flatSubmodule_closure] using hψ
    obtain ⟨C, η, hC, hη⟩ := exists_smooth_distance_cutoff (closure A)
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
    set R₀ : ℝ := max R 0
    have hR₀ : 0 ≤ R₀ := le_max_right R 0
    let appr : ℝ → 𝓢(E, ℂ) := fun ε ↦
      if hε : 0 < ε then
        (hψc.mul_left (f := fun x ↦ ((1 - η ε x : ℝ) : ℂ))).toSchwartzMap
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hη hε).1)).mul (ψ.smooth ⊤))
      else 0
    have htend : Tendsto appr (𝓝[>] 0) (𝓝 ψ) := by
      rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
      rintro ⟨k, n⟩ δ hδ
      set M : ℝ := R₀ ^ k * SchwartzMap.seminorm ℝ 0 (n + 1) ψ *
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * 4 ^ (i + 1)
      have hM : 0 ≤ M := mul_nonneg (mul_nonneg (pow_nonneg hR₀ k) (apply_nonneg _ _))
        (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (by positivity))
      filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by linarith : 0 < M + 1))] with ε ⟨hε0, hεlt⟩
      have hdiff_fun : ⇑(appr ε - ψ) = -(fun y ↦ η ε y • ψ y) := by
        ext x; simp [appr, hε0, sub_mul, Complex.real_smul]
      have hbound : SchwartzMap.seminorm ℝ k n (appr ε - ψ) ≤ ε * M := by
        refine seminorm_le_bound ℝ k n _ (mul_nonneg hε0.le hM) fun x ↦ ?_
        rw [hdiff_fun, iteratedFDeriv_neg_apply, norm_neg]
        by_cases hx : x ∈ tsupport (ψ : E → ℂ) ∧ ¬ 3 * ε < infDist x (closure A)
        · have hxnorm : ‖x‖ ≤ R₀ := le_trans (by simpa using hR hx.1) (le_max_left R 0)
          obtain ⟨y, hyK, hxy⟩ :=
            (infDist_lt_iff hA).mp (by linarith [hx.2] : infDist x (closure A) < 4 * ε)
          have hxy_norm : ‖x - y‖ ≤ 4 * ε := by rw [← dist_eq_norm]; exact hxy.le
          have hle := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (n := n)
            (hη hε0).1 (ψ.smooth ⊤) x (mod_cast le_top)
          calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun z ↦ η ε z • ψ z) x‖
              ≤ R₀ ^ k * ∑ i ∈ Finset.range (n + 1),
                  (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (η ε) x‖ *
                    ‖iteratedFDeriv ℝ (n - i) ψ x‖ := by gcongr
            _ ≤ R₀ ^ k * ∑ i ∈ Finset.range (n + 1),
                  (n.choose i : ℝ) * (C i * ε⁻¹ ^ i) *
                    (SchwartzMap.seminorm ℝ 0 (n + 1) ψ * (4 * ε) ^ (i + 1)) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
                    (pow_nonneg hR₀ k)
                  have hjet := norm_iteratedFDeriv_le_seminorm_mul_pow
                    (fun m ↦ hψcl m y hyK) (n - i) (i + 1) x
                  rw [show n - i + (i + 1) = n + 1 by
                    have := Finset.mem_range_succ_iff.mp hi; omega] at hjet
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left ((hη hε0).2.2.2 i x) (Nat.cast_nonneg _))
                    (hjet.trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) hxy_norm _) (apply_nonneg _ _)))
                    (norm_nonneg _)
                    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC i) (by positivity)))
            _ = ε * M := by
                  have hterm : ∀ i ∈ Finset.range (n + 1),
                      (n.choose i : ℝ) * (C i * ε⁻¹ ^ i) *
                        (SchwartzMap.seminorm ℝ 0 (n + 1) ψ * (4 * ε) ^ (i + 1)) =
                      (ε * SchwartzMap.seminorm ℝ 0 (n + 1) ψ) *
                        ((n.choose i : ℝ) * C i * 4 ^ (i + 1)) := fun i _ ↦ by
                    have hεne : ε ≠ 0 := hε0.ne'
                    rw [mul_pow, inv_pow, pow_succ ε i]; field_simp [hεne]
                  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; simp only [M]; ring
        · have hev : (fun y ↦ η ε y • ψ y) =ᶠ[𝓝 x] 0 := by
            by_cases hxs : x ∈ tsupport (ψ : E → ℂ)
            · have hdist : 3 * ε < infDist x (closure A) := by tauto
              exact Filter.eventually_of_mem ((isOpen_lt continuous_const
                (continuous_infDist_pt (s := closure A))).mem_nhds hdist)
                fun y hy ↦ by simp [(hη hε0).2.2.1 y hy]
            · exact Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hxs)
                fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
          rw [show iteratedFDeriv ℝ n (fun y ↦ η ε y • ψ y) x = 0 by
            simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds, norm_zero, mul_zero]
          exact mul_nonneg hε0.le hM
      exact (hbound.trans (by gcongr; linarith)).trans_lt
        ((lt_div_iff₀ (by linarith : 0 < M + 1)).mp hεlt)
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ⟨by simp only [appr, hε, ↓reduceDIte]; exact hψc.mul_left,
      Set.disjoint_left.mpr fun x hxsupp hxcl ↦ ?_⟩
    have hopen : IsOpen {y : E | infDist y (closure A) < ε} :=
      isOpen_lt (continuous_infDist_pt (s := closure A)) continuous_const
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hopen.mem_nhds (by simpa [infDist_zero_of_mem hxcl] using hε))
        fun y hy ↦ by simp [appr, hε, (hη hε).2.1 y hy])) hxsupp
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    exact subset_closure ⟨hψc, by simp [hA]⟩

/-- **Whitney-type approximation in flat Schwartz submodules**: on a finite-dimensional real normed
space `E`, every `φ ∈ flatSubmodule ℂ A` lies in the closure of the set of compactly supported
Schwartz functions whose topological support is disjoint from `closure A`. -/
theorem dense_hasCompactSupport_disjoint_tsupport_flatSubmodule [FiniteDimensional ℝ E]
    (A : Set E) {φ : 𝓢(E, ℂ)} (hφ : φ ∈ flatSubmodule ℂ A) :
    φ ∈ closure {ψ : 𝓢(E, ℂ) | HasCompactSupport (ψ : E → ℂ) ∧
      Disjoint (tsupport (ψ : E → ℂ)) (closure A)} := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hmem : φ ∈ closure {ψ : 𝓢(E, ℂ) |
      ψ ∈ flatSubmodule ℂ A ∧ HasCompactSupport (ψ : E → ℂ)} := by
    let g : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
    refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul φ (g := g)
      b.eventuallyEq_one.self_of_nhds).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hcs : HasCompactSupport (fun x ↦ g (ε • x)) := b.hasCompactSupport.comp_smul hε
    have htg : (fun x ↦ g (ε • x)).HasTemperateGrowth :=
      hcs.hasTemperateGrowth ((g.smooth ⊤).comp (contDiff_const_smul _))
    exact ⟨by rw [(smulLeftCLM_ofReal ℂ htg φ).symm]; exact smulLeftCLM_mem_flatSubmodule _ hφ,
      by rw [smulLeftCLM_apply htg]; exact hcs.smul_right⟩
  refine closure_minimal ?_ isClosed_closure hmem
  rintro ψ ⟨hψf, hψc⟩
  exact mem_closure_disjoint_of_hasCompactSupport A hψf hψc

end Density

end SchwartzMap

/-! ### Flat annihilators of tempered distributions -/

namespace TemperedDistribution

section SupportVanishing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

private theorem apply_eq_zero_of_hasCompactSupport_disjoint_dsupport [FiniteDimensional ℝ E]
    (T : 𝓢'(E, F)) {ψ : 𝓢(E, ℂ)} (hψc : HasCompactSupport (ψ : E → ℂ))
    (hdisj : Disjoint (tsupport (ψ : E → ℂ)) (Distribution.dsupport T)) : T ψ = 0 := by
  classical
  choose U hU_van hU_open hxU using
    fun x : {x : E // x ∉ Distribution.dsupport T} ↦
      (Distribution.notMem_dsupport_iff x.val).mp x.property
  obtain ⟨s, hs⟩ := hψc.elim_finite_subcover U hU_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, Set.disjoint_left.mp hdisj hx⟩, hxU _⟩
  have hs' : tsupport (ψ : E → ℂ) ⊆ ⋃ i : s, U i := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx); exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport (ψ : E → ℂ)) (fun i : s ↦ U i) (fun i ↦ hU_open i) hs'
  let piece : s → 𝓢(E, ℂ) := fun i ↦
    (hψc.smul_left (f := fun x ↦ ρ i x)).toSchwartzMap ((ρ i).contMDiff.contDiff.smul (ψ.smooth ⊤))
  have hsum : ∑ i : s, piece i = ψ := by
    ext x; rw [sum_apply]
    by_cases hx : x ∈ tsupport (ψ : E → ℂ)
    · have h1 : ∑ i : s, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      have hpt : ∀ i : s, (piece i) x = ρ i x • ψ x := fun _ ↦ rfl
      simp_rw [hpt, ← Finset.sum_smul, h1, one_smul]
    · simp [piece, image_eq_zero_of_notMem_tsupport hx]
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦
    hU_van i (piece i) ((tsupport_smul_subset_left _ _).trans (hρ i))

end SupportVanishing

section FlatAnnihilator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

/-- The `ℂ`-submodule of tempered distributions `T ∈ 𝓢'(E, F)` annihilating every Schwartz
function flat on `A : Set E`. -/
def flatAnnihilator (A : Set E) : Submodule ℂ 𝓢'(E, F) where
  carrier := {T : 𝓢'(E, F) | ∀ φ ∈ SchwartzMap.flatSubmodule ℂ A, T φ = 0}
  zero_mem' _ _ := rfl
  add_mem' {T S} hT hS φ hφ := by change T φ + S φ = 0; rw [hT φ hφ, hS φ hφ, add_zero]
  smul_mem' c {T} hT φ hφ := by change c • T φ = 0; rw [hT φ hφ, smul_zero]

@[simp, grind =]
theorem mem_flatAnnihilator_iff {A : Set E} {T : 𝓢'(E, F)} :
    T ∈ flatAnnihilator A ↔ ∀ φ ∈ SchwartzMap.flatSubmodule ℂ A, T φ = 0 := Iff.rfl

@[simp]
theorem flatAnnihilator_empty :
    (flatAnnihilator (∅ : Set E) : Submodule ℂ 𝓢'(E, F)) = ⊥ := by
  ext T
  simp only [mem_flatAnnihilator_iff, SchwartzMap.flatSubmodule_empty, Submodule.mem_top,
    forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ by ext φ; exact h φ, fun h φ ↦ by simp [h]⟩

/-- The flat annihilator is monotone in the vanishing set `A`. -/
theorem flatAnnihilator_mono {A B : Set E} (h : A ⊆ B) :
    (flatAnnihilator A : Submodule ℂ 𝓢'(E, F)) ≤ flatAnnihilator B :=
  fun _ hT φ hφ ↦ hT φ (SchwartzMap.flatSubmodule_mono h hφ)

/-- Flat annihilators depend only on the closure of `A`. -/
@[simp]
theorem flatAnnihilator_closure (A : Set E) :
    (flatAnnihilator (closure A) : Submodule ℂ 𝓢'(E, F)) = flatAnnihilator A := by
  ext T; simp [mem_flatAnnihilator_iff, SchwartzMap.flatSubmodule_closure]

/-- Directional differentiation preserves `flatAnnihilator A`. -/
theorem lineDerivOp_mem_flatAnnihilator {A : Set E} {T : 𝓢'(E, F)}
    (hT : T ∈ flatAnnihilator A) (m : E) : ∂_{m} T ∈ flatAnnihilator A := by
  intro φ hφ
  simp only [lineDerivOp_apply_apply, map_neg, neg_eq_zero]
  exact hT (∂_{m} φ) (SchwartzMap.lineDerivOp_mem_flatSubmodule hφ m)

/-- Multiplication by any function `g : E → ℂ` preserves `flatAnnihilator A`. -/
theorem smulLeftCLM_mem_flatAnnihilator {A : Set E} (g : E → ℂ) {T : 𝓢'(E, F)}
    (hT : T ∈ flatAnnihilator A) : smulLeftCLM F g T ∈ flatAnnihilator A :=
  fun φ hφ ↦ hT (SchwartzMap.smulLeftCLM ℂ g φ)
    (SchwartzMap.smulLeftCLM_mem_flatSubmodule g hφ)

/-- A Dirac delta at a point of `A` belongs to `flatAnnihilator A`. -/
theorem delta_mem_flatAnnihilator {A : Set E} {x : E} (hx : x ∈ A) :
    delta x ∈ flatAnnihilator A :=
  fun _ hφ ↦ SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hφ hx

/-- Every tempered distribution on a finite-dimensional real normed space whose distributional
support is contained in `A` annihilates every Schwartz function flat on `A`. -/
theorem mem_flatAnnihilator_of_support_subset [FiniteDimensional ℝ E] [T2Space F]
    {A : Set E} {T : 𝓢'(E, F)} (hsupp : Distribution.dsupport T ⊆ A) :
    T ∈ flatAnnihilator A := by
  intro φ hφ
  refine closure_minimal ?_ (isClosed_eq T.continuous continuous_const)
    (SchwartzMap.dense_hasCompactSupport_disjoint_tsupport_flatSubmodule A hφ)
  rintro ψ ⟨hψc, hdisj⟩
  exact apply_eq_zero_of_hasCompactSupport_disjoint_dsupport T hψc
    (hdisj.mono_right (hsupp.trans subset_closure))

/-- The Dirac delta at `0` lies in the flat annihilator of every coordinate hyperplane. -/
theorem eval_zero_mem_flatAnnihilator_coordHyperplane (d : ℕ) (j : Fin d) :
    delta (0 : EuclideanSpace ℝ (Fin d)) ∈
      flatAnnihilator (SchwartzMap.coordHyperplane d j) :=
  delta_mem_flatAnnihilator rfl

end FlatAnnihilator

end TemperedDistribution

/-! ### Non-vacuity and strictness witnesses -/

namespace SchwartzMap

/-- A smooth compactly supported bump supported inside the open positive orthant `(0, ∞)^d`,
witnessing that `flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)` is nontrivial. -/
theorem exists_mem_flatSubmodule_allHyperplanes_ne_zero (d : ℕ) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      f ∈ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) ∧ f ≠ 0 := by
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let b : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hsupp : tsupport (f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ openOrthant d (fun _ ↦ true) := by
    intro x hx j
    have hmem : x ∈ closedBall c (1 / 2) := by
      have h : x ∈ tsupport (b : _ → ℝ) := closure_minimal
        ((Function.support_comp_subset Complex.ofReal_zero b).trans subset_closure)
        (isClosed_tsupport _) hx
      rwa [b.tsupport_eq] at h
    have hcoord : |x j - 1| ≤ 1 / 2 := by
      simpa [c, dist_eq_norm, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - c) j).trans (mem_closedBall.mp hmem)
    simp only [↓reduceIte]; linarith [(abs_le.mp hcoord).1]
  refine ⟨f, mem_flatSubmodule_of_disjoint_tsupport (Set.disjoint_left.mpr fun x hx hxhyp ↦ ?_),
    fun hf0 ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_coordHyperplaneUnion_univ_iff.mp hxhyp
    have hpos : 0 < x j := by simpa using hsupp hx j
    linarith
  · have h1 : f c = 1 := by
      change ((b c : ℝ) : ℂ) = 1
      simp [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
    rw [hf0] at h1; exact zero_ne_one h1

/-- For `d ≥ 1`, the standard Gaussian `exp(-‖x‖²)` does not belong to
`flatSubmodule ℂ (coordHyperplaneUnion d Set.univ)`. -/
theorem exists_notMem_flatSubmodule_allHyperplanes {d : ℕ} (hd : 0 < d) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      f ∉ flatSubmodule ℂ (coordHyperplaneUnion d Set.univ) := by
  refine ⟨gaussian (V := EuclideanSpace ℝ (Fin d)) (b := 1) (by norm_num), fun hmem ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ coordHyperplaneUnion d Set.univ :=
    mem_coordHyperplaneUnion_univ_iff.mpr ⟨⟨0, hd⟩, rfl⟩
  have hval := apply_eq_zero_of_mem_flatSubmodule hmem h0
  simp [gaussian_apply] at hval

end SchwartzMap

namespace TemperedDistribution

/-- The Dirac delta at `0` on `EuclideanSpace ℝ (Fin d)` is nonzero and lies in the flat
annihilator of every coordinate hyperplane. -/
theorem exists_mem_flatAnnihilator_coordHyperplane_ne_zero (d : ℕ) (j : Fin d) :
    ∃ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      T ∈ flatAnnihilator (SchwartzMap.coordHyperplane d j) ∧ T ≠ 0 := by
  refine ⟨delta 0, eval_zero_mem_flatAnnihilator_coordHyperplane d j, fun h0 ↦ ?_⟩
  have h1 : delta (0 : EuclideanSpace ℝ (Fin d))
      (SchwartzMap.gaussian (b := 1) (by norm_num)) = 1 := by simp [SchwartzMap.gaussian_apply]
  rw [h0] at h1; exact zero_ne_one h1

/-- The flat annihilator of the union of all coordinate hyperplanes is strictly smaller than `⊤`. -/
theorem exists_notMem_flatAnnihilator_allHyperplanes (d : ℕ) :
    ∃ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      T ∉ flatAnnihilator (SchwartzMap.coordHyperplaneUnion d Set.univ) := by
  obtain ⟨f, hf, hf0⟩ := SchwartzMap.exists_mem_flatSubmodule_allHyperplanes_ne_zero d
  have ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (SchwartzMap.ext hall)
  exact ⟨delta x, fun hmem ↦ hx (hmem f hf)⟩

end TemperedDistribution
