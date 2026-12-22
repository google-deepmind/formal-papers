module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Finset.Sort

/-!
# Max-Min Lattice Representations and Convex Covering Lower Bounds

Reusable convex-analytic and piecewise-linear optimization infrastructure providing affine/linear
component reduction on closures, Ovchinnikov's max-min and min-max lattice representation theorems
on convex domains, pairwise-superadditive convex covering lower bounds, and concrete witnesses on
`Fin 2 → ℝ`.

## Main declarations

- `Optimization.IsAffineComponentOn`, `Optimization.IsLinearComponentOn`,
  `Optimization.exists_mem_affineComponent_of_mem_closure`,
  `Optimization.exists_mem_linearComponent_of_mem_closure`.
- `Optimization.exists_affine_separator_of_continuousOn_convex`,
  `Optimization.exists_max_min_affine_of_continuousOn_convex`,
  `Optimization.exists_min_max_affine_of_continuousOn_convex`,
  `Optimization.exists_min_max_linear_of_open_closure`.
- `Optimization.card_le_of_pairwise_superadditive_min_convex`,
  `Optimization.card_le_of_pairwise_superadditive_inf_convex`,
  `Optimization.normalized_mem_sublevel`,
  `Optimization.normalized_combo_mem_segment_not_sublevel`,
  `Optimization.card_le_of_pairwise_superadditive_sublevel_convex_cover`.
- `Optimization.piecewiseLinear_components_witness`,
  `Optimization.superadditive_min_convex_sharp_witness`.

## References

* Hyunglip Bae, Jang Ho Kim, Woo Chang Kim, *Universal Approximation of Parametric Optimization
  via Neural Networks with Piecewise Linear Policy Approximation*, arXiv:2308.10534 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Affine and linear components on open sets -/

section Components

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- An affine map `φ : E →ᵃ[ℝ] ℝ` is an affine component of `f : E → ℝ` on `U : Set E` if `f` and
`φ` agree on some nonempty open subset `V ⊆ U`. -/
def IsAffineComponentOn (f : E → ℝ) (U : Set E) (φ : E →ᵃ[ℝ] ℝ) : Prop :=
  ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Set.EqOn f φ V

/-- Definitional unfolding lemma for `IsAffineComponentOn`. -/
theorem isAffineComponentOn_def (f : E → ℝ) (U : Set E) (φ : E →ᵃ[ℝ] ℝ) :
    IsAffineComponentOn f U φ = (∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Set.EqOn f φ V) := rfl

/-- Logical equivalence unfolding `IsAffineComponentOn`. -/
@[simp, grind =]
theorem isAffineComponentOn_iff (f : E → ℝ) (U : Set E) (φ : E →ᵃ[ℝ] ℝ) :
    IsAffineComponentOn f U φ ↔ ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Set.EqOn f φ V :=
  Iff.rfl

/-- Monotonicity of `IsAffineComponentOn` with respect to enlarging the domain `U`. -/
theorem IsAffineComponentOn.mono {f : E → ℝ} {U₁ U₂ : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (h : IsAffineComponentOn f U₁ φ) (hU : U₁ ⊆ U₂) : IsAffineComponentOn f U₂ φ :=
  let ⟨V, hVo, hVne, hVU, hVeq⟩ := h; ⟨V, hVo, hVne, hVU.trans hU, hVeq⟩

/-- Congruence of `IsAffineComponentOn` under functions agreeing on `U`. -/
theorem IsAffineComponentOn.congr {f g : E → ℝ} {U : Set E} {φ : E →ᵃ[ℝ] ℝ}
    (hfg : Set.EqOn f g U) : IsAffineComponentOn f U φ ↔ IsAffineComponentOn g U φ :=
  ⟨fun ⟨V, hVo, hVne, hVU, hVeq⟩ ↦ ⟨V, hVo, hVne, hVU, (hfg.mono hVU).symm.trans hVeq⟩,
   fun ⟨V, hVo, hVne, hVU, hVeq⟩ ↦ ⟨V, hVo, hVne, hVU, (hfg.mono hVU).trans hVeq⟩⟩

/-- A linear map `φ : E →ₗ[ℝ] ℝ` is a linear component of `f : E → ℝ` on `U : Set E` if its
associated affine map is an affine component of `f` on `U`. -/
def IsLinearComponentOn (f : E → ℝ) (U : Set E) (φ : E →ₗ[ℝ] ℝ) : Prop :=
  IsAffineComponentOn f U φ.toAffineMap

/-- Definitional unfolding lemma for `IsLinearComponentOn`. -/
theorem isLinearComponentOn_def (f : E → ℝ) (U : Set E) (φ : E →ₗ[ℝ] ℝ) :
    IsLinearComponentOn f U φ = IsAffineComponentOn f U φ.toAffineMap := rfl

/-- Logical equivalence unfolding `IsLinearComponentOn`. -/
@[simp, grind =]
theorem isLinearComponentOn_iff (f : E → ℝ) (U : Set E) (φ : E →ₗ[ℝ] ℝ) :
    IsLinearComponentOn f U φ ↔ ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ Set.EqOn f φ V :=
  Iff.rfl

/-- Monotonicity of `IsLinearComponentOn` with respect to enlarging the domain `U`. -/
theorem IsLinearComponentOn.mono {f : E → ℝ} {U₁ U₂ : Set E} {φ : E →ₗ[ℝ] ℝ}
    (h : IsLinearComponentOn f U₁ φ) (hU : U₁ ⊆ U₂) : IsLinearComponentOn f U₂ φ :=
  IsAffineComponentOn.mono h hU

/-- Congruence of `IsLinearComponentOn` under functions agreeing on `U`. -/
theorem IsLinearComponentOn.congr {f g : E → ℝ} {U : Set E} {φ : E →ₗ[ℝ] ℝ}
    (hfg : Set.EqOn f g U) : IsLinearComponentOn f U φ ↔ IsLinearComponentOn g U φ :=
  IsAffineComponentOn.congr hfg

private lemma exists_open_subset_eq_of_finset_cover
    {U : Set E} {f : E → ℝ} (hf : ContinuousOn f U)
    {S : Finset (E →ᵃ[ℝ] ℝ)} (hS_cont : ∀ φ ∈ S, ContinuousOn φ U) :
    ∀ {W : Set E}, IsOpen W → W.Nonempty → W ⊆ U →
      (∀ x ∈ W, ∃ φ ∈ S, f x = φ x) →
      ∃ φ ∈ S, ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ Set.EqOn f φ V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro W _ ⟨x, hx⟩ _ hcov
    exact absurd (hcov x hx).choose_spec.1 (Finset.notMem_empty _)
  | insert φ₀ S' hφ₀ ih =>
    intro W hWopen hWne hWU hcov
    have hcont₀ : ContinuousOn φ₀ U := hS_cont φ₀ (Finset.mem_insert_self _ _)
    have hS'_cont : ∀ φ ∈ S', ContinuousOn φ U := fun φ hφ ↦ hS_cont φ (Finset.mem_insert_of_mem hφ)
    set W' : Set E := W ∩ {x : E | f x ≠ φ₀ x}
    by_cases hW'ne : W'.Nonempty
    · have hW'open : IsOpen W' := by
        have hpre : W' = W ∩ (fun x ↦ f x - φ₀ x) ⁻¹' ({0}ᶜ : Set ℝ) := by
          ext x; simp [W', sub_eq_zero]
        rw [hpre]
        exact ((hf.mono hWU).sub (hcont₀.mono hWU)).isOpen_inter_preimage
          hWopen isClosed_singleton.isOpen_compl
      have hW'cov : ∀ x ∈ W', ∃ φ ∈ S', f x = φ x := fun x hx ↦ by
        rcases hcov x hx.1 with ⟨φ, hφ, hfx⟩
        rcases Finset.mem_insert.mp hφ with rfl | hφ'
        · exact absurd hfx hx.2
        · exact ⟨φ, hφ', hfx⟩
      rcases ih hS'_cont hW'open hW'ne (Set.inter_subset_left.trans hWU) hW'cov with
        ⟨φ, hφ, V, hVopen, hVne, hVW', hVeq⟩
      exact ⟨φ, Finset.mem_insert_of_mem hφ, V, hVopen, hVne,
        hVW'.trans Set.inter_subset_left, hVeq⟩
    · refine ⟨φ₀, Finset.mem_insert_self _ _, W, hWopen, hWne, Set.Subset.rfl, fun x hx ↦ ?_⟩
      by_contra hne; exact hW'ne ⟨x, hx, hne⟩

/-- Finite-cover component reduction: if `f` is continuous on `D` with `U ⊆ D ⊆ closure U` for an
open set `U`, and on `U` the values of `f` are covered by a finite family `ℱ` of affine maps
continuous on `D`, then at every point `x ∈ D` the value `f x` is already attained by some
affine component `φ ∈ ℱ` of `f` on `U`. -/
theorem exists_mem_affineComponent_of_mem_closure
    {U D : Set E} (hU : IsOpen U) (hUD : U ⊆ D) (hDU : D ⊆ closure U)
    {f : E → ℝ} (hf : ContinuousOn f D)
    {ℱ : Finset (E →ᵃ[ℝ] ℝ)} (hℱ_cont : ∀ φ ∈ ℱ, ContinuousOn φ D)
    (hU_cov : ∀ x ∈ U, ∃ φ ∈ ℱ, f x = φ x) :
    ∀ x ∈ D, ∃ φ ∈ ℱ, IsAffineComponentOn f U φ ∧ f x = φ x := by
  classical
  set 𝒜 : Finset (E →ᵃ[ℝ] ℝ) := ℱ.filter (fun φ ↦ IsAffineComponentOn f U φ)
  set A : Set E := ⋃ φ ∈ 𝒜, {y ∈ U | f y = φ y}
  have hU_sub_closA : U ⊆ closure A := by
    intro y hyU
    rw [mem_closure_iff]
    intro O hOopen hyO
    rcases exists_open_subset_eq_of_finset_cover (hf.mono hUD)
        (fun φ hφ ↦ (hℱ_cont φ hφ).mono hUD) (hOopen.inter hU) ⟨y, hyO, hyU⟩
        Set.inter_subset_right (fun z hz ↦ hU_cov z hz.2) with
      ⟨φ, hφℱ, V, hVopen, ⟨z, hzV⟩, hVsub, hVeq⟩
    have hφ𝒜 : φ ∈ 𝒜 := Finset.mem_filter.mpr
      ⟨hφℱ, V, hVopen, ⟨z, hzV⟩, hVsub.trans Set.inter_subset_right, hVeq⟩
    exact ⟨z, (hVsub hzV).1, Set.mem_biUnion hφ𝒜 ⟨(hVsub hzV).2, hVeq hzV⟩⟩
  have hD_sub_closA : D ⊆ closure A := hDU.trans (closure_minimal hU_sub_closA isClosed_closure)
  intro x hxD
  by_contra hnone
  push Not at hnone
  have hopen_neg : ∀ φ : E →ᵃ[ℝ] ℝ, ∃ O : Set E, IsOpen O ∧ x ∈ O ∧
      (φ ∈ 𝒜 → ∀ y ∈ D ∩ O, f y ≠ φ y) := fun φ ↦ by
    by_cases hφ𝒜 : φ ∈ 𝒜
    · obtain ⟨hφℱ, hcomp⟩ := Finset.mem_filter.mp hφ𝒜
      have hmem : (fun y ↦ f y - φ y) ⁻¹' ({0}ᶜ : Set ℝ) ∈ nhdsWithin x D :=
        ((hf.sub (hℱ_cont φ hφℱ)) x hxD).preimage_mem_nhdsWithin
          (isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr (hnone φ hφℱ hcomp)))
      rcases mem_nhdsWithin.mp hmem with ⟨O, hOopen, hxO, hOsub⟩
      exact ⟨O, hOopen, hxO, fun _ y hy hfy ↦ hOsub ⟨hy.2, hy.1⟩ (sub_eq_zero.mpr hfy)⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun h ↦ absurd h hφ𝒜⟩
  choose O hOopen hxO hOdisj using hopen_neg
  rcases mem_closure_iff.mp (hD_sub_closA hxD) (⋂ φ ∈ 𝒜, O φ)
      (isOpen_biInter_finset fun φ _ ↦ hOopen φ) (Set.mem_iInter₂.mpr fun φ _ ↦ hxO φ) with
    ⟨y, hyO, hyA⟩
  rcases Set.mem_iUnion₂.mp hyA with ⟨φ, hφ𝒜, hyU, hfy⟩
  exact hOdisj φ hφ𝒜 y ⟨hUD hyU, Set.mem_iInter₂.mp hyO φ hφ𝒜⟩ hfy

/-- Linear component reduction: if `f` is continuous on `D` with `U ⊆ D ⊆ closure U` for an open
set `U`, and on `U` the values of `f` are covered by a finite family `ℱ` of linear forms continuous
on `D`, then at every `x ∈ D` the value `f x` is attained by some linear component `φ ∈ ℱ` of `f`
on `U`. -/
theorem exists_mem_linearComponent_of_mem_closure
    {U D : Set E} (hU : IsOpen U) (hUD : U ⊆ D) (hDU : D ⊆ closure U)
    {f : E → ℝ} (hf : ContinuousOn f D)
    {ℱ : Finset (E →ₗ[ℝ] ℝ)} (hℱ_cont : ∀ φ ∈ ℱ, ContinuousOn φ D)
    (hU_cov : ∀ x ∈ U, ∃ φ ∈ ℱ, f x = φ x) :
    ∀ x ∈ D, ∃ φ ∈ ℱ, IsLinearComponentOn f U φ ∧ f x = φ x := by
  classical
  set ℱaff : Finset (E →ᵃ[ℝ] ℝ) := ℱ.image LinearMap.toAffineMap
  have hℱaff_cont : ∀ ψ ∈ ℱaff, ContinuousOn ψ D := fun ψ hψ ↦ by
    rcases Finset.mem_image.mp hψ with ⟨φ, hφ, rfl⟩; exact hℱ_cont φ hφ
  have hU_cov_aff : ∀ x ∈ U, ∃ ψ ∈ ℱaff, f x = ψ x := fun x hx ↦
    let ⟨φ, hφ, hfx⟩ := hU_cov x hx; ⟨φ.toAffineMap, Finset.mem_image_of_mem _ hφ, hfx⟩
  intro x hxD
  rcases exists_mem_affineComponent_of_mem_closure hU hUD hDU hf hℱaff_cont hU_cov_aff x hxD with
    ⟨ψ, hψ, hcomp, hfx⟩
  rcases Finset.mem_image.mp hψ with ⟨φ, hφ, rfl⟩
  exact ⟨φ, hφ, hcomp, hfx⟩

end Components

/-! ### Ovchinnikov max-min and min-max lattice representations on convex sets -/

section Ovchinnikov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

private lemma continuous_lineMap_real (x y : E) :
    Continuous (fun t : ℝ ↦ AffineMap.lineMap x y t) := by
  rw [show (fun t : ℝ ↦ AffineMap.lineMap x y t) = fun t : ℝ ↦ t • (y - x) + x from
    funext (AffineMap.lineMap_apply_module' x y)]
  exact (continuous_id.smul continuous_const).add continuous_const

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private lemma affine_apply_lineMap (φ : E →ᵃ[ℝ] ℝ) (x y : E) (t : ℝ) :
    φ (AffineMap.lineMap x y t) = (1 - t) * φ x + t * φ y := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul]; ring

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
private lemma eq_on_Ioo_of_no_crossings
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Set.Icc a b))
    {𝒜 : Finset (E →ᵃ[ℝ] ℝ)} {x y : E}
    (hcov : ∀ t ∈ Set.Icc a b, ∃ φ ∈ 𝒜, g t = φ (AffineMap.lineMap x y t))
    (hnocross : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ∀ t ∈ Set.Ioo a b,
      φ (AffineMap.lineMap x y t) = ψ (AffineMap.lineMap x y t) →
      φ x = ψ x ∧ φ y = ψ y) :
    ∃ φ ∈ 𝒜, ∀ t ∈ Set.Icc a b, g t = φ (AffineMap.lineMap x y t) := by
  let mid : ℝ := (a + b) / 2
  have hmid_Ioo : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  rcases hcov mid (Set.Ioo_subset_Icc_self hmid_Ioo) with ⟨φ, hφ𝒜, hmid_eq⟩
  let hφ : ℝ → ℝ := fun t ↦ φ (AffineMap.lineMap x y t)
  have hφ_cont : Continuous hφ := by
    rw [show hφ = fun t : ℝ ↦ (1 - t) * φ x + t * φ y from funext (affine_apply_lineMap φ x y)]
    fun_prop
  set S : Set ℝ := {t ∈ Set.Ioo a b | g t = hφ t}
  set T : Set ℝ := {t ∈ Set.Ioo a b | g t ≠ hφ t}
  have hT_open : IsOpen T := by
    rw [show T = Set.Ioo a b ∩ (fun t ↦ g t - hφ t) ⁻¹' ({0}ᶜ : Set ℝ) by
      ext t; simp [T, sub_eq_zero]]
    exact ((hg.mono Set.Ioo_subset_Icc_self).sub hφ_cont.continuousOn).isOpen_inter_preimage
      isOpen_Ioo isClosed_singleton.isOpen_compl
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ⟨ht_Ioo, hgt⟩ ↦ by
    classical
    let ℬ : Finset (E →ᵃ[ℝ] ℝ) := 𝒜.filter (fun ψ ↦ ¬ (φ x = ψ x ∧ φ y = ψ y))
    have hopen_each : ∀ ψ : E →ᵃ[ℝ] ℝ, ∃ O : Set ℝ, IsOpen O ∧ t ∈ O ∧
        (ψ ∈ ℬ → ∀ s ∈ O, g s ≠ ψ (AffineMap.lineMap x y s)) := fun ψ ↦ by
      by_cases hψℬ : ψ ∈ ℬ
      · obtain ⟨hψ𝒜, hneq_xy⟩ := Finset.mem_filter.mp hψℬ
        have hψ_ne : g t ≠ ψ (AffineMap.lineMap x y t) := fun heq ↦
          hneq_xy (hnocross φ hφ𝒜 ψ hψ𝒜 t ht_Ioo (hgt.symm.trans heq))
        have hψ_cont : Continuous (fun s : ℝ ↦ ψ (AffineMap.lineMap x y s)) := by
          rw [show (fun s : ℝ ↦ ψ (AffineMap.lineMap x y s)) =
            fun s : ℝ ↦ (1 - s) * ψ x + s * ψ y from funext (affine_apply_lineMap ψ x y)]
          fun_prop
        exact ⟨_, ((hg.mono Set.Ioo_subset_Icc_self).sub hψ_cont.continuousOn).isOpen_inter_preimage
          isOpen_Ioo isClosed_singleton.isOpen_compl, ⟨ht_Ioo, sub_ne_zero.mpr hψ_ne⟩,
          fun _ _ hs heq ↦ hs.2 (sub_eq_zero.mpr heq)⟩
      · exact ⟨Set.univ, isOpen_univ, Set.mem_univ t, fun h ↦ absurd h hψℬ⟩
    choose O hOopen htO hOdisj using hopen_each
    have hOℬ : IsOpen (⋂ ψ ∈ ℬ, O ψ) := isOpen_biInter_finset (s := ℬ) fun ψ _ ↦ hOopen ψ
    refine Filter.mem_of_superset ((isOpen_Ioo.inter hOℬ).mem_nhds
      ⟨ht_Ioo, Set.mem_iInter₂.mpr fun ψ (_ : ψ ∈ ℬ) ↦ htO ψ⟩) fun s ⟨hs_Ioo, hsO⟩ ↦ ⟨hs_Ioo, ?_⟩
    rcases hcov s (Set.Ioo_subset_Icc_self hs_Ioo) with ⟨ψ, hψ𝒜, hgs⟩
    by_cases heq_xy : φ x = ψ x ∧ φ y = ψ y
    · rw [hgs]; simp only [hφ, affine_apply_lineMap, heq_xy.1, heq_xy.2]
    · exact absurd hgs (hOdisj ψ (Finset.mem_filter.mpr ⟨hψ𝒜, heq_xy⟩) s
        (Set.mem_iInter₂.mp hsO ψ (Finset.mem_filter.mpr ⟨hψ𝒜, heq_xy⟩)))
  have hIoo_eq : Set.EqOn g hφ (Set.Ioo a b) :=
    (isPreconnected_Ioo.subset_or_subset hS_open hT_open
      (Set.disjoint_left.mpr fun _ hS hT ↦ hT.2 hS.2)
      (fun t ht ↦ if h : g t = hφ t then Or.inl ⟨ht, h⟩ else Or.inr ⟨ht, h⟩)).elim
      (fun h t ht ↦ (h ht).2) (fun h ↦ absurd hmid_eq (h hmid_Ioo).2)
  refine ⟨φ, hφ𝒜, fun t ht ↦ ?_⟩
  by_contra hne
  rcases mem_nhdsWithin.mp (((hg.sub hφ_cont.continuousOn) t ht).preimage_mem_nhdsWithin
      (isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr hne))) with ⟨O, hOopen, htO, hOsub⟩
  rcases mem_closure_iff.mp ((closure_Ioo hab.ne).symm ▸ ht : t ∈ closure (Set.Ioo a b))
      O hOopen htO with ⟨s, hsO, hs_Ioo⟩
  exact hOsub ⟨hsO, Set.Ioo_subset_Icc_self hs_Ioo⟩ (sub_eq_zero.mpr (hIoo_eq hs_Ioo))

private lemma exists_sign_crossing {m : ℕ} {u : Fin (m + 2) → ℝ}
    (hu0 : u 0 = 0) (hu1 : u (Fin.last (m + 1)) = 0) :
    ∃ k : Fin (m + 1), u k.castSucc ≤ 0 ∧ 0 ≤ u k.succ := by
  by_contra hno; push Not at hno
  have hneg : ∀ j : Fin (m + 2), 0 < j.val → u j < 0 := by
    intro ⟨n, hn⟩ hj
    induction n with
    | zero => exact absurd hj (lt_irrefl 0)
    | succ r ih =>
      let k : Fin (m + 1) := ⟨r, Nat.lt_of_succ_lt_succ hn⟩
      change u k.succ < 0
      exact (Nat.eq_zero_or_pos r).elim
        (fun hr0 ↦ hno k (by rw [show k.castSucc = 0 from Fin.ext hr0, hu0]))
        (fun hrpos ↦ hno k (ih (Nat.lt_trans k.isLt (Nat.lt_succ_self _)) hrpos).le)
  linarith [hneg (Fin.last (m + 1)) (Nat.succ_pos m)]

/-- Ovchinnikov separation lemma on a convex domain: if `f` is continuous on a convex set `D` and
covered on `D` by a finite family `𝒜` of affine maps, then for every `x, y ∈ D` there exists
`φ ∈ 𝒜` satisfying `φ x ≤ f x` and `f y ≤ φ y`. -/
theorem exists_affine_separator_of_continuousOn_convex
    {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} (hf : ContinuousOn f D)
    {𝒜 : Finset (E →ᵃ[ℝ] ℝ)} (hcov : ∀ x ∈ D, ∃ φ ∈ 𝒜, f x = φ x)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ φ ∈ 𝒜, φ x ≤ f x ∧ f y ≤ φ y := by
  classical
  let γ : ℝ → E := fun t ↦ AffineMap.lineMap x y t
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) D := fun _ ht ↦
    hD.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hg_cont : ContinuousOn (fun t ↦ f (γ t)) (Set.Icc (0 : ℝ) 1) :=
    hf.comp (continuous_lineMap_real x y).continuousOn hγ_maps
  let crossings : Finset ℝ :=
    (𝒜.biUnion fun φ ↦
      (𝒜.filter fun ψ ↦ (φ x - ψ x) - (φ y - ψ y) ≠ 0).image
        fun ψ ↦ (φ x - ψ x) / ((φ x - ψ x) - (φ y - ψ y))).filter
      fun t ↦ 0 < t ∧ t < 1
  let P : Finset ℝ := insert 0 (insert 1 crossings)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_insert_self 0 _
  have h1P : (1 : ℝ) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hP_sub : ∀ r ∈ P, 0 ≤ r ∧ r ≤ 1 := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hr1 with rfl | hrc
      · exact ⟨zero_le_one, le_rfl⟩
      · exact let h := (Finset.mem_filter.mp hrc).2; ⟨h.1.le, h.2.le⟩
  have hcard : 2 ≤ P.card :=
    (Finset.card_pair zero_ne_one).symm.trans_le <| Finset.card_le_card fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact h0P
      · rw [Finset.mem_singleton.mp hr']; exact h1P
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.card = m + 2 := ⟨P.card - 2, by omega⟩
  let t : Fin (m + 2) ↪o ℝ := P.orderEmbOfFin hm
  have ht0 : t 0 = 0 := by
    have hmin : P.min' ⟨0, h0P⟩ = 0 :=
      le_antisymm (Finset.min'_le P 0 h0P) (Finset.le_min' P _ _ fun r hr ↦ (hP_sub r hr).1)
    simpa [t, hmin] using Finset.orderEmbOfFin_zero hm (Nat.succ_pos _)
  have htlast : t (Fin.last (m + 1)) = 1 := by
    have hmax : P.max' ⟨1, h1P⟩ = 1 :=
      le_antisymm (Finset.max'_le P _ _ fun r hr ↦ (hP_sub r hr).2) (Finset.le_max' P 1 h1P)
    have hfin : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos 0)⟩ : Fin (m + 2)) =
        Fin.last (m + 1) := Fin.ext (by simp)
    rw [← hfin]; simpa [t, hmax] using Finset.orderEmbOfFin_last hm (Nat.succ_pos _)
  let u : Fin (m + 2) → ℝ := fun j ↦ f (γ (t j)) - ((1 - t j) * f x + t j * f y)
  rcases exists_sign_crossing (by simp [u, ht0, γ] : u 0 = 0)
      (by simp [u, htlast, γ] : u (Fin.last (m + 1)) = 0) with ⟨k, huk_le, huk_ge⟩
  set a : ℝ := t k.castSucc
  set b : ℝ := t k.succ
  have hab : a < b := t.strictMono Fin.castSucc_lt_succ
  have ha0 : 0 ≤ a := (hP_sub a (P.orderEmbOfFin_mem hm k.castSucc)).1
  have hb1 : b ≤ 1 := (hP_sub b (P.orderEmbOfFin_mem hm k.succ)).2
  have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩
  have hnoP : ∀ s ∈ Set.Ioo a b, s ∉ P := fun s hs hsP ↦ by
    rcases (Finset.range_orderEmbOfFin P hm ▸ hsP : s ∈ Set.range t) with ⟨j, rfl⟩
    have h1 : k.val < j.val := t.strictMono.lt_iff_lt.mp hs.1
    have h2 : j.val < k.val + 1 := t.strictMono.lt_iff_lt.mp hs.2
    omega
  have hnocross : ∀ φ ∈ 𝒜, ∀ ψ ∈ 𝒜, ∀ s ∈ Set.Ioo a b,
      φ (γ s) = ψ (γ s) → φ x = ψ x ∧ φ y = ψ y := fun φ hφ ψ hψ s hs hEq ↦ by
    have hlin : (φ x - ψ x) - s * ((φ x - ψ x) - (φ y - ψ y)) = 0 := by
      have h1 := affine_apply_lineMap φ x y s; have h2 := affine_apply_lineMap ψ x y s; linarith
    by_cases hdenom : (φ x - ψ x) - (φ y - ψ y) = 0
    · have hdx : φ x - ψ x = 0 := by rw [hdenom, mul_zero, sub_zero] at hlin; exact hlin
      exact ⟨sub_eq_zero.mp hdx, sub_eq_zero.mp (by linarith)⟩
    · have hs_cross : s ∈ crossings := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨φ, hφ, Finset.mem_image.mpr
          ⟨ψ, Finset.mem_filter.mpr ⟨hψ, hdenom⟩, (eq_div_iff hdenom).mpr (by linarith) |>.symm⟩⟩,
         lt_of_le_of_lt ha0 hs.1, lt_of_lt_of_le hs.2 hb1⟩
      exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs_cross)) (hnoP s hs)
  rcases eq_on_Ioo_of_no_crossings hab (hg_cont.mono hIcc_sub)
      (fun s hs ↦ hcov (γ s) (hγ_maps (hIcc_sub hs))) hnocross with ⟨φ, hφ𝒜, hφ_eq⟩
  have hda : φ (γ a) - ((1 - a) * f x + a * f y) ≤ 0 :=
    (hφ_eq a (Set.left_mem_Icc.mpr hab.le)).symm ▸ huk_le
  have hdb : 0 ≤ φ (γ b) - ((1 - b) * f x + b * f y) :=
    (hφ_eq b (Set.right_mem_Icc.mpr hab.le)).symm ▸ huk_ge
  have hdiff_a : φ (γ a) - ((1 - a) * f x + a * f y) =
      (φ x - f x) + a * ((φ y - f y) - (φ x - f x)) := by rw [affine_apply_lineMap]; ring
  have hdiff_b : φ (γ b) - ((1 - b) * f x + b * f y) =
      (φ x - f x) + b * ((φ y - f y) - (φ x - f x)) := by rw [affine_apply_lineMap]; ring
  have hslope : 0 ≤ (φ y - f y) - (φ x - f x) :=
    nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hab)
  have hmul_a : 0 ≤ a * ((φ y - f y) - (φ x - f x)) := mul_nonneg ha0 hslope
  have hmul_b : 0 ≤ (1 - b) * ((φ y - f y) - (φ x - f x)) :=
    mul_nonneg (sub_nonneg.mpr hb1) hslope
  exact ⟨φ, hφ𝒜, by linarith, by linarith⟩

/-- Ovchinnikov's max-min lattice representation theorem on a convex set: if `f` is continuous on a
nonempty convex set `D` and covered on `D` by a finite family `𝒜` of affine maps, then there exists
a nonempty finite family `𝒮` of nonempty subsets of `𝒜` such that
`f x = max_{S ∈ 𝒮} min_{φ ∈ S} φ x` for all `x ∈ D`. -/
theorem exists_max_min_affine_of_continuousOn_convex
    {D : Set E} (hD : Convex ℝ D) (hDne : D.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f D)
    {𝒜 : Finset (E →ᵃ[ℝ] ℝ)} (hcov : ∀ x ∈ D, ∃ φ ∈ 𝒜, f x = φ x) :
    ∃ (𝒮 : Finset (Finset (E →ᵃ[ℝ] ℝ))) (h𝒮 : 𝒮.Nonempty),
      (∀ S ∈ 𝒮, S ⊆ 𝒜 ∧ S.Nonempty) ∧
      ∀ x ∈ D, f x = 𝒮.sup' h𝒮 (fun S ↦
        if hS : S.Nonempty then S.inf' hS (fun φ ↦ φ x) else 0) := by
  classical
  let K : E → Finset (E →ᵃ[ℝ] ℝ) := fun x ↦ 𝒜.filter (fun φ ↦ f x ≤ φ x)
  have hKne : ∀ x ∈ D, (K x).Nonempty := fun x hx ↦
    let ⟨φ, hφ, hfx⟩ := hcov x hx; ⟨φ, Finset.mem_filter.mpr ⟨hφ, hfx.le⟩⟩
  let 𝒮 : Finset (Finset (E →ᵃ[ℝ] ℝ)) := 𝒜.powerset.filter (fun S ↦ ∃ x ∈ D, K x = S)
  have h𝒮 : 𝒮.Nonempty := let ⟨x₀, hx₀⟩ := hDne; ⟨K x₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x₀, hx₀, rfl⟩⟩
  refine ⟨𝒮, h𝒮, fun S hS ↦ ?_, fun x hx ↦ le_antisymm ?_ ?_⟩
  · rcases Finset.mem_filter.mp hS with ⟨hSpow, x, hx, rfl⟩
    exact ⟨Finset.mem_powerset.mp hSpow, hKne x hx⟩
  · have hKx : K x ∈ 𝒮 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, hx, rfl⟩
    have hinf : f x ≤ (K x).inf' (hKne x hx) (fun φ ↦ φ x) :=
      Finset.le_inf' (hKne x hx) _ fun φ hφ ↦ (Finset.mem_filter.mp hφ).2
    calc f x ≤ (K x).inf' (hKne x hx) (fun φ ↦ φ x) := hinf
      _ = (if hS : (K x).Nonempty then (K x).inf' hS (fun φ ↦ φ x) else 0) := by
            have h := hKne x hx; split_ifs; rfl
      _ ≤ 𝒮.sup' h𝒮 (fun S ↦ if hS : S.Nonempty then S.inf' hS (fun φ ↦ φ x) else 0) :=
            Finset.le_sup' (fun S ↦ if hS : S.Nonempty then S.inf' hS (fun φ ↦ φ x) else 0) hKx
  · refine Finset.sup'_le h𝒮 _ fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨_, y, hy, rfl⟩
    have hKyne := hKne y hy; split_ifs
    rcases exists_affine_separator_of_continuousOn_convex hD hf hcov hx hy with ⟨φ, hφ𝒜, hφx, hφy⟩
    exact le_trans (Finset.inf'_le (fun ψ ↦ ψ x) (Finset.mem_filter.mpr ⟨hφ𝒜, hφy⟩)) hφx

/-- Ovchinnikov's min-max lattice representation theorem on a convex set: if `f` is continuous on a
nonempty convex set `D` and covered on `D` by a finite family `𝒜` of affine maps, then there exists
a nonempty finite family `𝒯` of nonempty subsets of `𝒜` such that
`f x = min_{S ∈ 𝒯} max_{φ ∈ S} φ x` for all `x ∈ D`. -/
theorem exists_min_max_affine_of_continuousOn_convex
    {D : Set E} (hD : Convex ℝ D) (hDne : D.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f D)
    {𝒜 : Finset (E →ᵃ[ℝ] ℝ)} (hcov : ∀ x ∈ D, ∃ φ ∈ 𝒜, f x = φ x) :
    ∃ (𝒯 : Finset (Finset (E →ᵃ[ℝ] ℝ))) (h𝒯 : 𝒯.Nonempty),
      (∀ S ∈ 𝒯, S ⊆ 𝒜 ∧ S.Nonempty) ∧
      ∀ x ∈ D, f x = 𝒯.inf' h𝒯 (fun S ↦
        if hS : S.Nonempty then S.sup' hS (fun φ ↦ φ x) else 0) := by
  classical
  let L : E → Finset (E →ᵃ[ℝ] ℝ) := fun x ↦ 𝒜.filter (fun φ ↦ φ x ≤ f x)
  have hLne : ∀ x ∈ D, (L x).Nonempty := fun x hx ↦
    let ⟨φ, hφ, hfx⟩ := hcov x hx; ⟨φ, Finset.mem_filter.mpr ⟨hφ, hfx.symm.le⟩⟩
  let 𝒯 : Finset (Finset (E →ᵃ[ℝ] ℝ)) := 𝒜.powerset.filter (fun S ↦ ∃ x ∈ D, L x = S)
  have h𝒯 : 𝒯.Nonempty := let ⟨x₀, hx₀⟩ := hDne; ⟨L x₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x₀, hx₀, rfl⟩⟩
  refine ⟨𝒯, h𝒯, fun S hS ↦ ?_, fun x hx ↦ le_antisymm ?_ ?_⟩
  · rcases Finset.mem_filter.mp hS with ⟨hSpow, y, hy, rfl⟩
    exact ⟨Finset.mem_powerset.mp hSpow, hLne y hy⟩
  · refine Finset.le_inf' h𝒯 _ fun S hS ↦ ?_
    rcases Finset.mem_filter.mp hS with ⟨_, y, hy, rfl⟩
    have hLyne := hLne y hy; split_ifs
    rcases exists_affine_separator_of_continuousOn_convex hD hf hcov hy hx with ⟨φ, hφ𝒜, hφy, hφx⟩
    exact le_trans hφx (Finset.le_sup' (fun ψ ↦ ψ x) (Finset.mem_filter.mpr ⟨hφ𝒜, hφy⟩))
  · have hLx : L x ∈ 𝒯 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, hx, rfl⟩
    have hsup : (L x).sup' (hLne x hx) (fun φ ↦ φ x) ≤ f x :=
      Finset.sup'_le (hLne x hx) _ fun φ hφ ↦ (Finset.mem_filter.mp hφ).2
    calc 𝒯.inf' h𝒯 (fun S ↦ if hS : S.Nonempty then S.sup' hS (fun φ ↦ φ x) else 0)
        ≤ (if hS : (L x).Nonempty then (L x).sup' hS (fun φ ↦ φ x) else 0) :=
          Finset.inf'_le (fun S ↦ if hS : S.Nonempty then S.sup' hS (fun φ ↦ φ x) else 0) hLx
      _ = (L x).sup' (hLne x hx) (fun φ ↦ φ x) := by have h := hLne x hx; split_ifs; rfl
      _ ≤ f x := hsup

/-- Complete min-max linear component representation pipeline: if `U ⊆ D ⊆ closure U` with `U`
open and nonempty, `D` convex, `f` continuous on `D`, and `f` covered on `U` by a finite family
`ℱ` of linear forms continuous on `D`, then `f` equals on all of `D` a finite minimum of maxima
whose constituent linear forms are exclusively linear components of `f` on `U` drawn from `ℱ`. -/
theorem exists_min_max_linear_of_open_closure
    {U D : Set E} (hU : IsOpen U) (hUne : U.Nonempty) (hUD : U ⊆ D) (hDU : D ⊆ closure U)
    (hD : Convex ℝ D) {f : E → ℝ} (hf : ContinuousOn f D)
    {ℱ : Finset (E →ₗ[ℝ] ℝ)} (hℱ_cont : ∀ φ ∈ ℱ, ContinuousOn φ D)
    (hU_cov : ∀ x ∈ U, ∃ φ ∈ ℱ, f x = φ x) :
    ∃ (𝒯 : Finset (Finset (E →ₗ[ℝ] ℝ))) (h𝒯 : 𝒯.Nonempty),
      (∀ S ∈ 𝒯, S ⊆ ℱ ∧ S.Nonempty ∧ ∀ φ ∈ S, IsLinearComponentOn f U φ) ∧
      ∀ x ∈ D, f x = 𝒯.inf' h𝒯 (fun S ↦
        if hS : S.Nonempty then S.sup' hS (fun φ ↦ φ x) else 0) := by
  classical
  let ℒ : Finset (E →ₗ[ℝ] ℝ) := ℱ.filter (fun φ ↦ IsLinearComponentOn f U φ)
  have hD_cov_aff : ∀ x ∈ D, ∃ ψ ∈ ℒ.image LinearMap.toAffineMap, f x = ψ x := fun x hx ↦
    let ⟨φ, hφℱ, hcomp, hfx⟩ :=
      exists_mem_linearComponent_of_mem_closure hU hUD hDU hf hℱ_cont hU_cov x hx
    ⟨φ.toAffineMap, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hφℱ, hcomp⟩), hfx⟩
  rcases exists_min_max_affine_of_continuousOn_convex hD (hUne.mono hUD) hf hD_cov_aff with
    ⟨𝒯aff, h𝒯aff, hsubaff, hrep⟩
  let pull : Finset (E →ᵃ[ℝ] ℝ) → Finset (E →ₗ[ℝ] ℝ) := fun S ↦ ℒ.filter (fun φ ↦ φ.toAffineMap ∈ S)
  have hpull_mem : ∀ S ∈ 𝒯aff, (pull S).Nonempty ∧
      (∀ x, (if hS : (pull S).Nonempty then (pull S).sup' hS (fun φ ↦ φ x) else 0) =
        (if hS : S.Nonempty then S.sup' hS (fun ψ ↦ ψ x) else 0)) := fun S hS ↦ by
    rcases hsubaff S hS with ⟨hSsub, ψ₀, hψ₀S⟩
    rcases Finset.mem_image.mp (hSsub hψ₀S) with ⟨φ₀, hφ₀ℒ, rfl⟩
    have hne : (pull S).Nonempty := ⟨φ₀, Finset.mem_filter.mpr ⟨hφ₀ℒ, hψ₀S⟩⟩
    refine ⟨hne, fun x ↦ ?_⟩
    have hSne : S.Nonempty := ⟨φ₀.toAffineMap, hψ₀S⟩
    have hpne := hne; split_ifs
    refine le_antisymm
      (Finset.sup'_le hne _ fun φ hφ ↦ Finset.le_sup' (fun ψ ↦ ψ x) (Finset.mem_filter.mp hφ).2)
      (Finset.sup'_le hSne _ fun ψ hψ ↦ by
        rcases Finset.mem_image.mp (hSsub hψ) with ⟨φ, hφℒ, rfl⟩
        have hφpull : φ ∈ pull S := Finset.mem_filter.mpr ⟨hφℒ, hψ⟩
        exact Finset.le_sup' (fun χ ↦ χ x) hφpull)
  refine ⟨𝒯aff.image pull, h𝒯aff.image pull, fun T hT ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    exact ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), (hpull_mem S hS).1,
      fun φ hφ ↦ (Finset.mem_filter.mp (Finset.filter_subset _ _ hφ)).2⟩
  · rw [hrep x hx]
    refine le_antisymm
      (Finset.le_inf' (h𝒯aff.image pull) _ fun T hT ↦ by
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        rw [(hpull_mem S hS).2 x]
        exact Finset.inf'_le (fun U ↦ if hU : U.Nonempty then U.sup' hU (fun ψ ↦ ψ x) else 0) hS)
      (Finset.le_inf' h𝒯aff _ fun S hS ↦ by
        rw [← (hpull_mem S hS).2 x]
        exact Finset.inf'_le (fun T ↦ if hT : T.Nonempty then T.sup' hT (fun φ ↦ φ x) else 0)
          (Finset.mem_image_of_mem pull hS))

end Ovchinnikov

/-! ### Pairwise-superadditive convex covering lower bounds -/

section ConvexCoverCount

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convex-representation counting lower bound: if `D` is convex, `F` is positively homogeneous on
`D` (for strictly positive scalars), and `p : Fin N → E` is a family of points in `D` satisfying
pairwise strict superadditivity `F (p i) + F (p j) < F (p i + p j)` for all `i < j`, then any
pointwise-minimum representation of `F` on `D` by `m` convex functions `h : Fin m → E → ℝ`
requires `N ≤ m`. -/
theorem card_le_of_pairwise_superadditive_min_convex
    {D : Set E} (hD : Convex ℝ D)
    {F : E → ℝ} (hF_hom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x)
    {N : ℕ} {p : Fin N → E} (hpD : ∀ i, p i ∈ D)
    (hp_add : ∀ i j : Fin N, i < j → p i + p j ∈ D)
    (hp_super : ∀ i j : Fin N, i < j → F (p i) + F (p j) < F (p i + p j))
    {m : ℕ} {h : Fin m → E → ℝ} (hh_conv : ∀ k, ConvexOn ℝ D (h k))
    (hF_le : ∀ x ∈ D, ∀ k, F x ≤ h k x) (hF_eq : ∀ x ∈ D, ∃ k, h k x = F x) : N ≤ m := by
  choose g hg using fun i : Fin N ↦ hF_eq (p i) (hpD i)
  have hstep : ∀ {a b : Fin N}, a < b → g a = g b → False := fun {a b} hab hgab ↦ by
    have hmidD : (2⁻¹ : ℝ) • (p a + p b) ∈ D := by
      rw [smul_add]; exact hD (hpD a) (hpD b) (by norm_num) (by norm_num) (by norm_num)
    have h1 := hF_le _ hmidD (g a)
    have h2 : h (g a) ((2⁻¹ : ℝ) • (p a + p b)) ≤
        (2⁻¹ : ℝ) * h (g a) (p a) + (2⁻¹ : ℝ) * h (g a) (p b) := by
      simpa only [smul_add, smul_eq_mul] using
        (hh_conv (g a)).2 (hpD a) (hpD b) (by norm_num) (by norm_num) (by norm_num)
    have h3 : h (g a) (p a) = F (p a) := hg a
    have h4 : h (g a) (p b) = F (p b) := hgab ▸ hg b
    have hhom := hF_hom (p a + p b) (hp_add a b hab) (2⁻¹ : ℝ) (by norm_num)
    linarith [hp_super a b hab]
  have hginj : Function.Injective g := fun i j hij ↦ by
    by_contra hne; exact (lt_or_gt_of_ne hne).elim (fun h ↦ hstep h hij) (fun h ↦ hstep h hij.symm)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hginj

/-- `Finset.inf'` convenience corollary of `card_le_of_pairwise_superadditive_min_convex`: if `F`
agrees on `D` with `Finset.univ.inf'` of `m` convex functions (`0 < m`), then `N ≤ m`. -/
theorem card_le_of_pairwise_superadditive_inf_convex
    {D : Set E} (hD : Convex ℝ D)
    {F : E → ℝ} (hF_hom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x)
    {N : ℕ} {p : Fin N → E} (hpD : ∀ i, p i ∈ D)
    (hp_add : ∀ i j : Fin N, i < j → p i + p j ∈ D)
    (hp_super : ∀ i j : Fin N, i < j → F (p i) + F (p j) < F (p i + p j))
    {m : ℕ} (hm : 0 < m) {h : Fin m → E → ℝ} (hh_conv : ∀ k, ConvexOn ℝ D (h k))
    (hF_inf : ∀ x ∈ D,
      F x = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k ↦ h k x)) : N ≤ m := by
  refine card_le_of_pairwise_superadditive_min_convex hD hF_hom hpD hp_add hp_super hh_conv
    (fun x hx k ↦ (hF_inf x hx).symm ▸ Finset.inf'_le (fun j ↦ h j x) (Finset.mem_univ k))
    fun x hx ↦ ?_
  rcases Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k ↦ h k x) with ⟨k, _, hk⟩
  exact ⟨k, by rw [hF_inf x hx, hk]⟩

/-- Normalization into the unit sublevel set: if `p ∈ D`, `0 < F p`, `D` is closed under positive
scaling, and `F` is positively homogeneous on `D`, then `(F p)⁻¹ • p ∈ {x ∈ D | F x ≤ 1}`. -/
theorem normalized_mem_sublevel
    {D : Set E} (hD_pos : ∀ x ∈ D, ∀ c : ℝ, 0 < c → c • x ∈ D)
    {F : E → ℝ} (hF_hom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x)
    {p : E} (hpD : p ∈ D) (hp_pos : 0 < F p) : (F p)⁻¹ • p ∈ {x ∈ D | F x ≤ 1} :=
  ⟨hD_pos p hpD _ (inv_pos.mpr hp_pos),
   by rw [hF_hom p hpD _ (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']⟩

/-- Segment obstruction for unit sublevel sets: if `p, q ∈ D` have strictly positive values under a
positively homogeneous function `F` on a positively invariant set `D` with `p + q ∈ D` and
`F p + F q < F (p + q)`, then the convex combination `(F p + F q)⁻¹ • (p + q)` lies in
`segment ℝ ((F p)⁻¹ • p) ((F q)⁻¹ • q)` and strictly outside `{x ∈ D | F x ≤ 1}`. -/
theorem normalized_combo_mem_segment_not_sublevel
    {D : Set E} {F : E → ℝ} (hF_hom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x)
    {p q : E} (hp_pos : 0 < F p) (hq_pos : 0 < F q)
    (hpqD : p + q ∈ D) (hsuper : F p + F q < F (p + q)) :
    (F p + F q)⁻¹ • (p + q) ∈ segment ℝ ((F p)⁻¹ • p) ((F q)⁻¹ • q) ∧
      (F p + F q)⁻¹ • (p + q) ∉ {x ∈ D | F x ≤ 1} := by
  have hsum_pos : 0 < F p + F q := add_pos hp_pos hq_pos
  refine ⟨⟨F p / (F p + F q), F q / (F p + F q),
      div_nonneg hp_pos.le hsum_pos.le, div_nonneg hq_pos.le hsum_pos.le,
      by rw [← add_div, div_self hsum_pos.ne'], ?_⟩, fun hmem ↦ ?_⟩
  · rw [smul_smul, smul_smul,
      show F p / (F p + F q) * (F p)⁻¹ = (F p + F q)⁻¹ by field_simp [hp_pos.ne', hsum_pos.ne'],
      show F q / (F p + F q) * (F q)⁻¹ = (F p + F q)⁻¹ by field_simp [hq_pos.ne', hsum_pos.ne'],
      ← smul_add]
  · have hgt1 : 1 < F ((F p + F q)⁻¹ • (p + q)) := by
      rw [hF_hom (p + q) hpqD _ (inv_pos.mpr hsum_pos), ← div_eq_inv_mul, one_lt_div hsum_pos]
      exact hsuper
    exact not_lt_of_ge hmem.2 hgt1

/-- Sublevel-set convex-covering lower bound: if `D` is closed under positive scaling, `F` is
positively homogeneous on `D`, and `p : Fin N → E` satisfies `p i ∈ D`, `0 < F (p i)`,
`p i + p j ∈ D`, and `F (p i) + F (p j) < F (p i + p j)` for all `i < j`, then any covering of
`{x ∈ D | F x ≤ 1}` by `m` convex subsets `C k ⊆ {x ∈ D | F x ≤ 1}` requires `N ≤ m`. -/
theorem card_le_of_pairwise_superadditive_sublevel_convex_cover
    {D : Set E} (hD_pos : ∀ x ∈ D, ∀ c : ℝ, 0 < c → c • x ∈ D)
    {F : E → ℝ} (hF_hom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x)
    {N : ℕ} {p : Fin N → E} (hpD : ∀ i, p i ∈ D) (hp_pos : ∀ i, 0 < F (p i))
    (hp_add : ∀ i j : Fin N, i < j → p i + p j ∈ D)
    (hp_super : ∀ i j : Fin N, i < j → F (p i) + F (p j) < F (p i + p j))
    {m : ℕ} {C : Fin m → Set E} (hC_sub : ∀ k, C k ⊆ {x ∈ D | F x ≤ 1})
    (hC_conv : ∀ k, Convex ℝ (C k)) (hC_cov : {x ∈ D | F x ≤ 1} ⊆ ⋃ k, C k) : N ≤ m := by
  choose g hg using fun i : Fin N ↦
    Set.mem_iUnion.mp (hC_cov (normalized_mem_sublevel hD_pos hF_hom (hpD i) (hp_pos i)))
  have hstep : ∀ {a b : Fin N}, a < b → g a = g b → False := fun {a b} hab hgab ↦ by
    rcases normalized_combo_mem_segment_not_sublevel hF_hom (hp_pos a) (hp_pos b)
        (hp_add a b hab) (hp_super a b hab) with ⟨hseg, hnotX⟩
    exact hnotX (hC_sub (g a) ((hC_conv (g a)).segment_subset (hg a) (hgab ▸ hg b) hseg))
  have hginj : Function.Injective g := fun i j hij ↦ by
    by_contra hne; exact (lt_or_gt_of_ne hne).elim (fun h ↦ hstep h hij) (fun h ↦ hstep h hij.symm)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hginj

end ConvexCoverCount

/-! ### Concrete two-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for linear components and min-max representation on the nonnegative
orthant of `Fin 2 → ℝ`: for `f x = min (max (x 0) (x 1)) (2 * x 0)` on the open positive orthant
`U = {x | ∀ i, 0 < x i}` with closure `D = {x | ∀ i, 0 ≤ x i}`, the linear forms `x ↦ x 0`,
`x ↦ x 1`, and `x ↦ 2 * x 0` are linear components of `f` on `U`, whereas `x ↦ 3 * x 1` is not a
linear component of `f` on `U`, and `f` admits a min-max linear representation on `D`. -/
theorem piecewiseLinear_components_witness :
    let U : Set (Fin 2 → ℝ) := {x | ∀ i, 0 < x i}
    let D : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ min (max (x 0) (x 1)) (2 * x 0)
    let φ₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let φ₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let φ₂ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.proj 0
    let ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (3 : ℝ) • LinearMap.proj 1
    IsLinearComponentOn f U φ₀ ∧ IsLinearComponentOn f U φ₁ ∧ IsLinearComponentOn f U φ₂ ∧
    ¬ IsLinearComponentOn f U ψ ∧
    (∃ (𝒯 : Finset (Finset ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))) (h𝒯 : 𝒯.Nonempty),
      (∀ S ∈ 𝒯, S.Nonempty ∧ ∀ φ ∈ S, IsLinearComponentOn f U φ) ∧
      ∀ x ∈ D, f x = 𝒯.inf' h𝒯 (fun S ↦
        if hS : S.Nonempty then S.sup' hS (fun φ ↦ φ x) else 0)) := by
  intro U D f φ₀ φ₁ φ₂ ψ
  have hc0 : IsLinearComponentOn f U φ₀ := ⟨{x : Fin 2 → ℝ | 0 < x 1 ∧ x 1 < x 0},
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (continuous_apply 0)),
    ⟨![2, 1], by simp⟩, fun _ hx i ↦ by fin_cases i <;> [exact lt_trans hx.1 hx.2; exact hx.1],
    fun x hx ↦ by
      change min (max (x 0) (x 1)) (2 * x 0) = x 0
      rw [max_eq_left hx.2.le, min_eq_left (by linarith [hx.1, hx.2])]⟩
  have hc1 : IsLinearComponentOn f U φ₁ := ⟨{x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < 2 * x 0},
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) (continuous_const.mul (continuous_apply 0)))),
    ⟨![2, 3], by simp; norm_num⟩,
    fun _ hx i ↦ by fin_cases i <;> [exact hx.1; exact lt_trans hx.1 hx.2.1],
    fun x hx ↦ by
      change min (max (x 0) (x 1)) (2 * x 0) = x 1
      rw [max_eq_right hx.2.1.le, min_eq_left hx.2.2.le]⟩
  have hc2 : IsLinearComponentOn f U φ₂ := ⟨{x : Fin 2 → ℝ | 0 < x 0 ∧ 2 * x 0 < x 1},
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_const.mul (continuous_apply 0)) (continuous_apply 1)),
    ⟨![1, 3], by simp; norm_num⟩,
    fun x hx i ↦ by
      fin_cases i
      · exact hx.1
      · change 0 < x 1; linarith [hx.1, hx.2],
    fun x hx ↦ by
      change min (max (x 0) (x 1)) (2 * x 0) = 2 * x 0
      rw [max_eq_right (by linarith [hx.1, hx.2]), min_eq_right hx.2.le]⟩
  have hnot3 : ¬ IsLinearComponentOn f U ψ := by
    rintro ⟨V, hVopen, ⟨x, hxV⟩, _, hVeq⟩
    rcases Metric.mem_nhds_iff.mp (hVopen.mem_nhds hxV) with ⟨ε, hε, hball⟩
    let y : Fin 2 → ℝ := ![x 0, x 1 + ε / 2]
    have hyV : y ∈ V := hball <| (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun i ↦ by
      fin_cases i
      · simp [y, hε]
      · dsimp
        rw [Real.dist_eq, show y 1 - x 1 = ε / 2 by simp [y], abs_of_pos (half_pos hε)]
        linarith
    have hfx : min (max (x 0) (x 1)) (2 * x 0) = 3 * x 1 := by simpa [f, ψ] using hVeq hxV
    have hfy : min (max (x 0) (x 1 + ε / 2)) (2 * x 0) = 3 * (x 1 + ε / 2) := by
      simpa [f, ψ, y] using hVeq hyV
    have hmax_le := max_le (le_add_of_le_of_nonneg (le_max_left (x 0) (x 1)) (half_pos hε).le)
      (add_le_add_left (le_max_right (x 0) (x 1)) (ε / 2))
    have hmin_le : min (max (x 0) (x 1 + ε / 2)) (2 * x 0) ≤
        min (max (x 0) (x 1)) (2 * x 0) + ε / 2 :=
      (le_total (max (x 0) (x 1)) (2 * x 0)).elim
        (fun h ↦ (min_eq_left h).symm ▸ (min_le_left _ _).trans hmax_le)
        (fun h ↦ (min_eq_right h).symm ▸
          (min_le_right _ _).trans (le_add_of_nonneg_right (by linarith)))
    linarith
  refine ⟨hc0, hc1, hc2, hnot3, ?_⟩
  classical
  let ℱ : Finset ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) := {φ₀, φ₁, φ₂}
  have hUopen : IsOpen U := by
    rw [show U = {x : Fin 2 → ℝ | 0 < x 0} ∩ {x : Fin 2 → ℝ | 0 < x 1} by
      ext x; simp [U, Fin.forall_fin_two]]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))
  have hDU : D ⊆ closure U := fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨fun i ↦ x i + ε / 2, fun i ↦ by linarith [hx i], (dist_pi_lt_iff hε).mpr fun i ↦ by
      rw [Real.dist_eq, show x i - (x i + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith⟩
  have hℱcont : ∀ φ ∈ ℱ, ContinuousOn φ D := fun φ hφ ↦ by
    rcases by simpa [ℱ] using hφ with rfl | rfl | rfl <;>
      first | exact (continuous_apply _).continuousOn |
        exact (continuous_const.mul (continuous_apply 0)).continuousOn
  have hUcov : ∀ x ∈ U, ∃ φ ∈ ℱ, f x = φ x := fun x _ ↦
    (le_total (max (x 0) (x 1)) (2 * x 0)).elim
      (fun hmin ↦ (le_total (x 0) (x 1)).elim
        (fun hmax ↦ ⟨φ₁, by simp [ℱ], by simp [f, φ₁, min_eq_left hmin, max_eq_right hmax]⟩)
        (fun hmax ↦ ⟨φ₀, by simp [ℱ], by simp [f, φ₀, min_eq_left hmin, max_eq_left hmax]⟩))
      (fun hmin ↦ ⟨φ₂, by simp [ℱ], by simp [f, φ₂, min_eq_right hmin]⟩)
  rcases exists_min_max_linear_of_open_closure (D := D) hUopen
      ⟨![1, 1], fun i ↦ by fin_cases i <;> simp⟩ (fun _ hx i ↦ (hx i).le) hDU
      (fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)))
      ((((continuous_apply 0).max (continuous_apply 1)).min
        (continuous_const.mul (continuous_apply 0))).continuousOn)
      hℱcont hUcov with ⟨𝒯, h𝒯, hsub, hrep⟩
  exact ⟨𝒯, h𝒯, fun S hS ↦ ⟨(hsub S hS).2.1, (hsub S hS).2.2⟩, hrep⟩

/-- Sharp two-dimensional witness for `card_le_of_pairwise_superadditive_min_convex` and
`card_le_of_pairwise_superadditive_sublevel_convex_cover`: on the nonnegative orthant
`D = {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}`, the positively homogeneous function
`F x = min (2 * x 0 + x 1) (x 0 + 2 * x 1)` is represented as the pointwise minimum of `2` convex
(linear) functions, its unit sublevel set `X = {x ∈ D | F x ≤ 1}` is covered by `2` convex subsets,
and the two points `p 0 = ![1, 0]` and `p 1 = ![0, 1]` certify the matching lower bound `2 ≤ m`
for every convex minimum representation and every convex covering of `X`. -/
theorem superadditive_min_convex_sharp_witness :
    let D : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    let F : (Fin 2 → ℝ) → ℝ := fun x ↦ min (2 * x 0 + x 1) (x 0 + 2 * x 1)
    (∀ (m : ℕ) (h : Fin m → (Fin 2 → ℝ) → ℝ), (∀ k, ConvexOn ℝ D (h k)) →
      (∀ x ∈ D, ∀ k, F x ≤ h k x) → (∀ x ∈ D, ∃ k, h k x = F x) → 2 ≤ m) ∧
    (∀ (m : ℕ) (C : Fin m → Set (Fin 2 → ℝ)), (∀ k, C k ⊆ {x ∈ D | F x ≤ 1}) →
      (∀ k, Convex ℝ (C k)) → ({x ∈ D | F x ≤ 1} ⊆ ⋃ k, C k) → 2 ≤ m) ∧
    (∃ h : Fin 2 → (Fin 2 → ℝ) → ℝ, (∀ k, ConvexOn ℝ D (h k)) ∧
      (∀ x ∈ D, F x = Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun k ↦ h k x))) := by
  intro D F
  have hDconv : Convex ℝ D := fun _ hx _ hy _ _ ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hFhom : ∀ x ∈ D, ∀ c : ℝ, 0 < c → F (c • x) = c * F x := fun x _ c hc ↦ by
    simp only [F, Pi.smul_apply, smul_eq_mul]; rw [mul_min_of_nonneg _ _ hc.le]; congr 1 <;> ring
  let p : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have hpD : ∀ i, p i ∈ D := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [p]
  have hppos : ∀ i, 0 < F (p i) := fun i ↦ by fin_cases i <;> simp [F, p]
  have hpadd : ∀ i j : Fin 2, i < j → p i + p j ∈ D := fun i j _ k ↦ add_nonneg (hpD i k) (hpD j k)
  have hpsuper : ∀ i j : Fin 2, i < j → F (p i) + F (p j) < F (p i + p j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (lt_irrefl _) | exact absurd hij (Nat.not_lt_zero _) |
        (simp only [F, p, Pi.add_apply]; norm_num)
  have hDpos : ∀ x ∈ D, ∀ c : ℝ, 0 < c → c • x ∈ D := fun x hx c hc i ↦ mul_nonneg hc.le (hx i)
  refine ⟨fun _ _ hh hle heq ↦
      card_le_of_pairwise_superadditive_min_convex hDconv hFhom hpD hpadd hpsuper hh hle heq,
    fun _ _ hsub hconv hcov ↦
      card_le_of_pairwise_superadditive_sublevel_convex_cover
        hDpos hFhom hpD hppos hpadd hpsuper hsub hconv hcov, ?_⟩
  let h : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun x ↦ 2 * x 0 + x 1, fun x ↦ x 0 + 2 * x 1]
  refine ⟨h, fun k ↦ ?_, fun x _ ↦ le_antisymm ?_ ?_⟩
  · fin_cases k <;> exact ⟨hDconv, fun x _ y _ a b _ _ _ ↦ by simp only [h]; dsimp; linarith⟩
  · exact Finset.le_inf' ⟨0, Finset.mem_univ 0⟩ _ fun k _ ↦ by
      fin_cases k <;> [exact min_le_left _ _; exact min_le_right _ _]
  · exact le_min (Finset.inf'_le (fun k ↦ h k x) (Finset.mem_univ (0 : Fin 2)))
      (Finset.inf'_le (fun k ↦ h k x) (Finset.mem_univ (1 : Fin 2)))

end Witnesses

end Optimization
