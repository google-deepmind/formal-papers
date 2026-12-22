module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UrysohnsLemma

/-!
# Choquet's Theorem for Adapted Subspaces

This module develops Choquet's integral representation theorem for positive linear functionals on
adapted subspaces of continuous real-valued functions over locally compact Hausdorff spaces
(Choquet 1969; Schmüdgen 2017, Theorem 1.8), without assuming second countability or
`σ`-compactness.

1. **Positive cone and adapted subspaces**:
   `MeasureTheory.adaptedPosCone E` is the pointed cone `{f : E | ∀ x, 0 ≤ f.1 x}` in a real
   subspace `E : Submodule ℝ C(X, ℝ)`. `MeasureTheory.IsAdaptedSubspace E` holds when `E` is
   positively generated (`E = E_+ - E_+`), separates points from zero (`∀ x, ∃ f ∈ E_+, 0 < f x`),
   and every `f ∈ E_+` is dominated at infinity by some `g ∈ E_+`.
2. **Adapted moment functionals**:
   `MeasureTheory.IsAdaptedMomentFunctional E L μ` asserts that `μ` is a regular Borel measure
   integrating every `f : E` with `L f = ∫ x, f.1 x ∂μ`.
3. **Choquet representation (`MeasureTheory.isAdaptedMomentFunctional_tfae`)**:
   On any locally compact Hausdorff Borel space `X`, for an adapted subspace `E` and linear
   functional `L : E →ₗ[ℝ] ℝ`, the following are equivalent:
   - `L` is nonnegative on `adaptedPosCone E`;
   - weak positivity: for every `f ∈ adaptedPosCone E`, there exists `h ∈ adaptedPosCone E` with
     `0 ≤ L (f + ε • h)` for all `ε > 0`;
   - there exists a regular Borel measure `μ` satisfying `IsAdaptedMomentFunctional E L μ`.
4. **Examples**:
   Polynomial functions form an adapted subspace `MeasureTheory.polyContinuousSubspace` on `ℝ`,
   whereas the constant subspace `MeasureTheory.constRealSubspace` in `C(ℝ, ℝ)` fails adaptedness
   at infinity.

## Main declarations

* `MeasureTheory.adaptedPosCone`, `MeasureTheory.adaptedPosCone_def`,
  `MeasureTheory.mem_adaptedPosCone_iff`.
* `MeasureTheory.IsAdaptedSubspace`, `MeasureTheory.isAdaptedSubspace_def`,
  `MeasureTheory.isAdaptedSubspace_iff`, `MeasureTheory.IsAdaptedSubspace.mono`.
* `MeasureTheory.IsAdaptedMomentFunctional`, `MeasureTheory.isAdaptedMomentFunctional_def`,
  `MeasureTheory.isAdaptedMomentFunctional_iff`.
* `MeasureTheory.isAdaptedMomentFunctional_tfae`,
  `MeasureTheory.exists_isAdaptedMomentFunctional_iff`,
  `MeasureTheory.exists_isAdaptedMomentFunctional_iff_weak`.
* `MeasureTheory.polyContinuousSubspace`, `MeasureTheory.polyContinuousSubspace_def`,
  `MeasureTheory.mem_polyContinuousSubspace_iff`,
  `MeasureTheory.isAdaptedSubspace_polyContinuousSubspace`,
  `MeasureTheory.constRealSubspace`, `MeasureTheory.constRealSubspace_def`,
  `MeasureTheory.mem_constRealSubspace_iff`,
  `MeasureTheory.not_isAdaptedSubspace_constRealSubspace`.

## References

* R. Ben Taher, K. Schmüdgen, E. H. Zerouali, *The Quaternionic Moment Problem*,
  arXiv:2608.00188 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set TopologicalSpace
open scoped CompactlySupported ENNReal Polynomial Topology

/-! ### 1. Positive Cone and Adapted Subspaces -/

section AdaptedDefinitions

variable {X : Type*} [TopologicalSpace X]

/-- The pointed cone of pointwise nonnegative functions in a real linear subspace
`E : Submodule ℝ C(X, ℝ)`. -/
def adaptedPosCone (E : Submodule ℝ C(X, ℝ)) : PointedCone ℝ E where
  carrier := {f : E | ∀ x : X, 0 ≤ f.val x}
  add_mem' hf hg x := add_nonneg (hf x) (hg x)
  zero_mem' _ := le_rfl
  smul_mem' c _ hf x := mul_nonneg c.val_nonneg (hf x)

/-- Extensional characterization of `MeasureTheory.adaptedPosCone` via its carrier set. -/
theorem adaptedPosCone_def (E : Submodule ℝ C(X, ℝ)) :
    (adaptedPosCone E : Set E) = {f : E | ∀ x : X, 0 ≤ f.val x} := by
  ext f
  rfl

/-- Membership in `MeasureTheory.adaptedPosCone E` is pointwise nonnegativity. -/
@[simp, grind =]
theorem mem_adaptedPosCone_iff {E : Submodule ℝ C(X, ℝ)} {f : E} :
    f ∈ adaptedPosCone E ↔ ∀ x : X, 0 ≤ f.val x := Iff.rfl

/-- A real linear subspace `E ≤ C(X, ℝ)` is *adapted* if it is spanned by its positive cone
`E_+`, strictly positive at each point, and closed under dominance at infinity. -/
structure IsAdaptedSubspace (E : Submodule ℝ C(X, ℝ)) : Prop where
  /-- Every `f ∈ E` is a difference of two elements in `adaptedPosCone E`. -/
  diff_posCone : ∀ f ∈ E, ∃ f₁ ∈ adaptedPosCone E, ∃ f₂ ∈ adaptedPosCone E, f = f₁.val - f₂.val
  /-- Every point `x : X` admits an `f ∈ adaptedPosCone E` strictly positive at `x`. -/
  exists_pos_at : ∀ x : X, ∃ f ∈ adaptedPosCone E, 0 < f.val x
  /-- Every `f ∈ adaptedPosCone E` is dominated outside compact sets by some `g ∈ adaptedPosCone E`.
-/
  exists_dominating : ∀ f ∈ adaptedPosCone E, ∃ g ∈ adaptedPosCone E,
    ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f.val x ≤ ε * g.val x

/-- Definitional characterization of `MeasureTheory.IsAdaptedSubspace`. -/
theorem isAdaptedSubspace_def (E : Submodule ℝ C(X, ℝ)) :
    IsAdaptedSubspace E ↔
      (∀ f ∈ E, ∃ f₁ ∈ adaptedPosCone E, ∃ f₂ ∈ adaptedPosCone E, f = f₁.val - f₂.val) ∧
      (∀ x : X, ∃ f ∈ adaptedPosCone E, 0 < f.val x) ∧
      (∀ f ∈ adaptedPosCone E, ∃ g ∈ adaptedPosCone E,
        ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f.val x ≤ ε * g.val x) :=
  ⟨fun h ↦ ⟨h.diff_posCone, h.exists_pos_at, h.exists_dominating⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Equivalence characterizing `MeasureTheory.IsAdaptedSubspace`. -/
theorem isAdaptedSubspace_iff {E : Submodule ℝ C(X, ℝ)} :
    IsAdaptedSubspace E ↔
      (∀ f ∈ E, ∃ f₁ ∈ adaptedPosCone E, ∃ f₂ ∈ adaptedPosCone E, f = f₁.val - f₂.val) ∧
      (∀ x : X, ∃ f ∈ adaptedPosCone E, 0 < f.val x) ∧
      (∀ f ∈ adaptedPosCone E, ∃ g ∈ adaptedPosCone E,
        ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f.val x ≤ ε * g.val x) :=
  isAdaptedSubspace_def E

/-- Adaptedness lifts to any larger subspace `E₂ ≥ E₁` that is also spanned by its positive cone
and closed under domination at infinity. -/
theorem IsAdaptedSubspace.mono {E₁ E₂ : Submodule ℝ C(X, ℝ)} (hE₁ : IsAdaptedSubspace E₁)
    (hle : E₁ ≤ E₂)
    (hdiff : ∀ f ∈ E₂, ∃ f₁ ∈ adaptedPosCone E₂, ∃ f₂ ∈ adaptedPosCone E₂, f = f₁.val - f₂.val)
    (hdom : ∀ f ∈ adaptedPosCone E₂, ∃ g ∈ adaptedPosCone E₂,
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f.val x ≤ ε * g.val x) :
    IsAdaptedSubspace E₂ where
  diff_posCone := hdiff
  exists_pos_at x := by
    obtain ⟨f, hf, hfx⟩ := hE₁.exists_pos_at x
    exact ⟨⟨f.val, hle f.property⟩, hf, hfx⟩
  exists_dominating := hdom

end AdaptedDefinitions

/-! ### 2. Adapted Moment Functionals -/

section MomentFunctional

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A regular Borel measure `μ` represents `L : E →ₗ[ℝ] ℝ` as an *adapted moment functional* if
every `f : E` is `μ`-integrable and `L f = ∫ x, f.1 x ∂μ`. -/
def IsAdaptedMomentFunctional (E : Submodule ℝ C(X, ℝ)) (L : E →ₗ[ℝ] ℝ)
    (μ : Measure X) : Prop :=
  μ.Regular ∧ ∀ f : E, Integrable (fun x ↦ f.val x) μ ∧ L f = ∫ x, f.val x ∂μ

/-- Definitional equality for `MeasureTheory.IsAdaptedMomentFunctional`. -/
theorem isAdaptedMomentFunctional_def (E : Submodule ℝ C(X, ℝ)) (L : E →ₗ[ℝ] ℝ)
    (μ : Measure X) :
    IsAdaptedMomentFunctional E L μ ↔
      μ.Regular ∧ ∀ f : E, Integrable (fun x ↦ f.val x) μ ∧ L f = ∫ x, f.val x ∂μ := Iff.rfl

/-- Equivalence characterizing `MeasureTheory.IsAdaptedMomentFunctional`. -/
theorem isAdaptedMomentFunctional_iff {E : Submodule ℝ C(X, ℝ)} {L : E →ₗ[ℝ] ℝ}
    {μ : Measure X} :
    IsAdaptedMomentFunctional E L μ ↔
      μ.Regular ∧ ∀ f : E, Integrable (fun x ↦ f.val x) μ ∧ L f = ∫ x, f.val x ∂μ := Iff.rfl

end MomentFunctional

/-! ### 3. Extension Hull, Positive Extension, and Riesz Representation -/

section ChoquetProof

variable {X : Type*} [TopologicalSpace X]

private def adaptedHull (E : Submodule ℝ C(X, ℝ)) : Submodule ℝ C(X, ℝ) where
  carrier := {φ : C(X, ℝ) | ∃ h ∈ adaptedPosCone E, ∀ x : X, |φ x| ≤ h.val x}
  zero_mem' := ⟨0, fun _ ↦ le_rfl, fun _ ↦ by simp⟩
  add_mem' := by
    rintro φ ψ ⟨h₁, hh₁, hφ⟩ ⟨h₂, hh₂, hψ⟩
    refine ⟨h₁ + h₂, fun x ↦ add_nonneg (hh₁ x) (hh₂ x), fun x ↦ ?_⟩
    exact (abs_add_le (φ x) (ψ x)).trans (add_le_add (hφ x) (hψ x))
  smul_mem' := by
    rintro c φ ⟨h, hh, hφ⟩
    refine ⟨|c| • h, fun x ↦ mul_nonneg (abs_nonneg c) (hh x), fun x ↦ ?_⟩
    change |c * φ x| ≤ |c| * h.val x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg c)

private lemma mem_adaptedHull_of_mem {E : Submodule ℝ C(X, ℝ)} (hE : IsAdaptedSubspace E)
    {f : C(X, ℝ)} (hf : f ∈ E) : f ∈ adaptedHull E := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hsub⟩ := hE.diff_posCone f hf
  refine ⟨f₁ + f₂, fun x ↦ add_nonneg (hf₁ x) (hf₂ x), fun x ↦ ?_⟩
  have hx : f x = f₁.val x - f₂.val x := congrArg (fun g : C(X, ℝ) ↦ g x) hsub
  rw [hx]
  exact (abs_sub (f₁.val x) (f₂.val x)).trans (by
    rw [abs_of_nonneg (hf₁ x), abs_of_nonneg (hf₂ x)]; rfl)

private lemma mem_adaptedHull_of_compactSupport {E : Submodule ℝ C(X, ℝ)}
    (hE : IsAdaptedSubspace E) (φ : C_c(X, ℝ)) :
    φ.toContinuousMap ∈ adaptedHull E := by
  let K : Set X := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  by_cases hne : K.Nonempty
  · choose f_pt hf_cone hf_pos using hE.exists_pos_at
    let U : X → Set X := fun x ↦ {y : X | 0 < (f_pt x).val y}
    have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
      isOpen_lt continuous_const (f_pt x).val.continuous
    have hK_cov : K ⊆ ⋃ x : X, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, hf_pos x⟩
    obtain ⟨t, hKt⟩ := hK.elim_finite_subcover U hU_open hK_cov
    let H : E := ∑ x ∈ t, f_pt x
    have hH_val : ∀ y : X, H.val y = ∑ x ∈ t, (f_pt x).val y := by
      intro y
      change (↑(∑ x ∈ t, f_pt x) : C(X, ℝ)) y = _
      rw [Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply]
    have hH_cone : H ∈ adaptedPosCone E := fun y ↦ by
      change 0 ≤ H.val y
      rw [hH_val y]
      exact Finset.sum_nonneg fun x _ ↦ hf_cone x y
    have hH_pos : ∀ y ∈ K, 0 < H.val y := by
      intro y hy
      obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (hKt hy)
      rw [hH_val y]
      exact Finset.sum_pos' (fun z _ ↦ hf_cone z y) ⟨x, hxt, hyU⟩
    obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK.exists_isMinOn hne H.val.continuous.continuousOn
    have hδ_pos : 0 < H.val y₀ := hH_pos y₀ hy₀K
    have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let φK : C(K, ℝ) := φ.toContinuousMap.restrict K
    let C : ℝ := ‖φK‖ / H.val y₀
    refine ⟨C • H, (adaptedPosCone E).smul_mem (div_nonneg (norm_nonneg _) hδ_pos.le) hH_cone,
      fun y ↦ ?_⟩
    change |φ y| ≤ C * H.val y
    by_cases hyK : y ∈ K
    · have hφy : |φ y| ≤ ‖φK‖ := by
        simpa [φK, Real.norm_eq_abs] using φK.norm_coe_le_norm ⟨y, hyK⟩
      have hHy : H.val y₀ ≤ H.val y := hy₀_min hyK
      calc |φ y| ≤ ‖φK‖ := hφy
        _ = (‖φK‖ / H.val y₀) * H.val y₀ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ C * H.val y := mul_le_mul_of_nonneg_left hHy (div_nonneg (norm_nonneg _) hδ_pos.le)
    · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
      rw [hφ0, abs_zero]
      exact mul_nonneg (div_nonneg (norm_nonneg _) hδ_pos.le) (hH_cone y)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun _ ↦ le_rfl, fun y ↦ ?_⟩
    have hyK : y ∉ tsupport φ := by simp [K, hne]
    simp [image_eq_zero_of_notMem_tsupport hyK]

private def adaptedHullCone (E : Submodule ℝ C(X, ℝ)) : PointedCone ℝ (adaptedHull E) where
  carrier := {v : adaptedHull E | ∀ x : X, 0 ≤ v.val x}
  add_mem' hv hw x := add_nonneg (hv x) (hw x)
  zero_mem' _ := le_rfl
  smul_mem' c _ hv x := mul_nonneg c.val_nonneg (hv x)

private def inclE (E : Submodule ℝ C(X, ℝ)) (hE : IsAdaptedSubspace E) :
    E →ₗ[ℝ] adaptedHull E where
  toFun f := ⟨f.val, mem_adaptedHull_of_mem hE f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def inclCc (E : Submodule ℝ C(X, ℝ)) (hE : IsAdaptedSubspace E) :
    C_c(X, ℝ) →ₗ[ℝ] adaptedHull E where
  toFun φ := ⟨φ.toContinuousMap, mem_adaptedHull_of_compactSupport hE φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inclE_injective {E : Submodule ℝ C(X, ℝ)} (hE : IsAdaptedSubspace E) :
    Function.Injective (inclE E hE) := fun _ _ h ↦
  Subtype.ext (congrArg (fun v : adaptedHull E ↦ v.val) h)

private lemma exists_positive_extension_adaptedHull {E : Submodule ℝ C(X, ℝ)}
    (hE : IsAdaptedSubspace E) (L : E →ₗ[ℝ] ℝ)
    (hL : ∀ f ∈ adaptedPosCone E, 0 ≤ L f) :
    ∃ Λ : adaptedHull E →ₗ[ℝ] ℝ,
      (∀ f : E, Λ (inclE E hE f) = L f) ∧
      (∀ v ∈ adaptedHullCone E, 0 ≤ Λ v) := by
  let ι := inclE E hE
  let e := LinearEquiv.ofInjective ι (inclE_injective hE)
  let Ldom : adaptedHull E →ₗ.[ℝ] ℝ :=
    { domain := LinearMap.range ι
      toFun := L.comp e.symm.toLinearMap }
  have hLdom_nonneg : ∀ x : Ldom.domain, (x : adaptedHull E) ∈ adaptedHullCone E →
      0 ≤ Ldom x := by
    rintro ⟨v, ⟨f, hf_eq⟩⟩ hv
    have hf_cone : f ∈ adaptedPosCone E := fun z ↦ by
      have hfz : f.val z = v.val z := congrArg (fun w : adaptedHull E ↦ w.val z) hf_eq
      rw [hfz]
      exact hv z
    have he_eq : e.symm ⟨v, ⟨f, hf_eq⟩⟩ = f := by
      refine e.symm_apply_eq.mpr ?_
      apply Subtype.ext
      have h_app : (e f : adaptedHull E) = ι f :=
        LinearEquiv.ofInjective_apply ι f
      exact hf_eq.symm.trans h_app.symm
    change 0 ≤ L (e.symm ⟨v, ⟨f, hf_eq⟩⟩)
    rw [he_eq]
    exact hL f hf_cone
  have hLdom_dense : ∀ y : adaptedHull E,
      ∃ x : Ldom.domain, (x : adaptedHull E) + y ∈ adaptedHullCone E := by
    rintro ⟨φ, h, _, hφ⟩
    refine ⟨⟨ι h, LinearMap.mem_range_self ι h⟩, fun z ↦ ?_⟩
    have hle : -h.val z ≤ φ z := (abs_le.mp (hφ z)).1
    change 0 ≤ h.val z + φ z
    linarith
  obtain ⟨Λ, hΛ_eq, hΛ_pos⟩ := riesz_extension (adaptedHullCone E) Ldom hLdom_nonneg hLdom_dense
  refine ⟨Λ, fun f ↦ ?_, hΛ_pos⟩
  have h1 := hΛ_eq ⟨ι f, LinearMap.mem_range_self ι f⟩
  have he_eq : e.symm ⟨ι f, LinearMap.mem_range_self ι f⟩ = f := by
    refine e.symm_apply_eq.mpr ?_
    apply Subtype.ext
    exact (LinearEquiv.ofInjective_apply ι f).symm
  simpa [Ldom, he_eq] using h1

private def restrictToCc {E : Submodule ℝ C(X, ℝ)} (hE : IsAdaptedSubspace E)
    (Λ : adaptedHull E →ₗ[ℝ] ℝ) (hΛ : ∀ v ∈ adaptedHullCone E, 0 ≤ Λ v) :
    C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (Λ.comp (inclCc E hE)) fun φ hφ ↦
    hΛ (inclCc E hE φ) fun z ↦ hφ z

private lemma lintegral_ofReal_le_of_adaptedPosCone [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Submodule ℝ C(X, ℝ)}
    (hE : IsAdaptedSubspace E) (Λ : adaptedHull E →ₗ[ℝ] ℝ)
    (hΛ : ∀ v ∈ adaptedHullCone E, 0 ≤ Λ v) (h : E) (hh : h ∈ adaptedPosCone E) :
    ∫⁻ x, ENNReal.ofReal (h.val x) ∂(RealRMK.rieszMeasure (restrictToCc hE Λ hΛ)) ≤
      ENNReal.ofReal (Λ (inclE E hE h)) := by
  let Λcc := restrictToCc hE Λ hΛ
  let μ := RealRMK.rieszMeasure Λcc
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λcc
  let U : ℕ → ℕ → Set X := fun n k ↦ {x : X | ((k : ℝ) / n) < h.val x}
  have hU_open : ∀ n k : ℕ, IsOpen (U n k) := fun n k ↦
    isOpen_lt continuous_const h.val.continuous
  let s : ℕ → X → ℝ := fun n x ↦
    ((1 : ℝ) / n) * ∑ k ∈ Finset.Icc 1 (n ^ 2), (U n k).indicator (fun _ ↦ (1 : ℝ)) x
  have hsn_lintegral : ∀ n : ℕ, 0 < n →
      ∫⁻ x, ENNReal.ofReal (s n x) ∂μ ≤ ENNReal.ofReal (Λ (inclE E hE h)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_meas_sum :
        ∫⁻ x, ENNReal.ofReal (s n x) ∂μ =
          ENNReal.ofReal (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n ^ 2), μ (U n k) := by
      have hs_eq : ∀ x : X, ENNReal.ofReal (s n x) =
          ENNReal.ofReal (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 (n ^ 2), (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        intro x
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hx : x ∈ U n k <;> simp [hx]
      simp_rw [hs_eq]
      have h_ind_meas : ∀ k ∈ Finset.Icc 1 (n ^ 2),
          Measurable (fun x : X ↦ (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := fun k _ ↦
        measurable_const.indicator (hU_open n k).measurableSet
      rw [lintegral_const_mul _ (Finset.measurable_sum _ h_ind_meas)]
      congr 1
      have h_fin_sum : ∀ (T : Finset ℕ),
          ∫⁻ x, ∑ k ∈ T, (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ =
            ∑ k ∈ T, ∫⁻ x, (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | insert a T ha ih =>
          have h_sum_insert : (fun x : X ↦ ∑ k ∈ insert a T,
              (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = fun x : X ↦
              (U n a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
                ∑ k ∈ T, (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
            ext x
            exact Finset.sum_insert ha
          rw [h_sum_insert, Finset.sum_insert ha,
            lintegral_add_left (measurable_const.indicator (hU_open n a).measurableSet), ih]
      change ∫⁻ x, ∑ k ∈ Finset.Icc 1 (n ^ 2), (U n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ =
        ∑ k ∈ Finset.Icc 1 (n ^ 2), μ (U n k)
      rw [h_fin_sum (Finset.Icc 1 (n ^ 2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_indicator (hU_open n k).measurableSet, lintegral_const, one_mul,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [h_meas_sum]
    let S : Finset ℕ := Finset.Icc 1 (n ^ 2)
    have hU_iSup : ∀ k : ℕ, μ (U n k) = ⨆ (K : {K : Set X // K ⊆ U n k ∧
      IsCompact K}), μ K.val := by
      intro k
      rw [(hU_open n k).measure_eq_iSup_isCompact μ]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
        exact le_iSup (fun K' : {K : Set X // K ⊆ U n k ∧ IsCompact K} ↦ μ K'.val) ⟨K, hKU, hK⟩
      · exact iSup_le fun K' ↦
          le_iSup_of_le K'.val (le_iSup_of_le K'.property.1 (le_iSup_of_le K'.property.2 le_rfl))
    have h_ne_pt : ∀ k : ℕ, Nonempty {K : Set X // K ⊆ U n k ∧ IsCompact K} := fun _ ↦
      ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
    have h_ne_fun : Nonempty (∀ k : S, {K : Set X // K ⊆ U n k.val ∧ IsCompact K}) :=
      ⟨fun _ ↦ ⟨∅, empty_subset _, isCompact_empty⟩⟩
    have h_sum_iSup :
        ∑ k ∈ S, μ (U n k) ≤
          ⨆ (K : ∀ k : S, {K : Set X // K ⊆ U n k.val ∧ IsCompact K}),
            ∑ k : S, μ (K k).val := by
      have h_sub : ∀ T : Finset S,
          ∑ k ∈ T, μ (U n k.val) ≤
            ⨆ (K : ∀ k : S, {K : Set X // K ⊆ U n k.val ∧ IsCompact K}),
              ∑ k ∈ T, μ (K k).val := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.sum_insert ha]
          have h_add_le : μ (U n a.val) + ∑ k ∈ T, μ (U n k.val) ≤
              (⨆ (Ka : {K : Set X // K ⊆ U n a.val ∧ IsCompact K}), μ Ka.val) +
                ⨆ (K : ∀ k : S, {K : Set X // K ⊆ U n k.val ∧ IsCompact K}),
                  ∑ k ∈ T, μ (K k).val :=
            add_le_add (le_of_eq (hU_iSup a.val)) ih
          have := h_ne_pt a.val
          have := h_ne_fun
          refine h_add_le.trans (ENNReal.iSup_add_iSup_le fun Ka K ↦ ?_)
          classical
          let K' : ∀ k : S, {K : Set X // K ⊆ U n k.val ∧ IsCompact K} :=
            fun k ↦ if hka : k = a then hka ▸ Ka else K k
          refine le_iSup_of_le K' (le_of_eq ?_)
          rw [Finset.sum_insert ha]
          have hKa' : (K' a).val = Ka.val := by simp [K']
          have hKT' : ∑ k ∈ T, μ (K' k).val = ∑ k ∈ T, μ (K k).val := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : k ≠ a := fun hka ↦ ha (hka ▸ hk)
            simp [K', hne]
          rw [hKa', hKT']
      have h_eq_attach :
          ∑ k ∈ S, μ (U n k) = ∑ k ∈ (Finset.univ : Finset S), μ (U n k.val) := by
        symm
        exact Finset.sum_coe_sort S (fun k ↦ μ (U n k))
      rw [h_eq_attach]
      exact h_sub Finset.univ
    refine (mul_le_mul_right h_sum_iSup _).trans ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun K ↦ ?_
    have hφ_exists : ∀ k : S,
        ∃ φ : C_c(X, ℝ), Set.EqOn φ 1 (K k).val ∧ tsupport φ ⊆ U n k.val ∧
          ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
      intro k
      obtain ⟨φ, hφ_one, hφ_c, hφ_U, hφ_01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen
          (K k).property.2 (hU_open n k.val) (K k).property.1
      exact ⟨⟨φ, hasCompactSupport_def.mpr hφ_c⟩, hφ_one, hφ_U, hφ_01⟩
    choose φ hφ_one hφ_U hφ_01 using hφ_exists
    let Φ : C_c(X, ℝ) := ((1 : ℝ) / n) • ∑ k : S, φ k
    have hΦ_le_h : ∀ x : X, Φ x ≤ h.val x := by
      intro x
      let T : Finset S := Finset.univ.filter fun k : S ↦ x ∈ U n k.val
      have h_sum_le : ∑ k : S, φ k x ≤ (T.card : ℝ) := by
        calc ∑ k : S, φ k x
            = ∑ k ∈ T, φ k x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : S ↦ x ∈ U n k.val)]
              have hzero : ∑ k ∈ Finset.univ.filter (fun k : S ↦ x ∉ U n k.val), φ k x = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hx_not : x ∉ U n k.val := (Finset.mem_filter.mp hk).2
                exact image_eq_zero_of_notMem_tsupport fun hsupp ↦ hx_not (hφ_U k hsupp)
              rw [hzero, add_zero]
          _ ≤ ∑ _k ∈ T, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ (hφ_01 k x).2
          _ = (T.card : ℝ) := by simp
      have hcard_le : (T.card : ℝ) / n ≤ h.val x := by
        by_cases hT : T.Nonempty
        · obtain ⟨kmax, hkmaxT, hkmax_le⟩ := T.exists_max_image (fun k : S ↦ k.val) hT
          have hkmax_U : (kmax.val : ℝ) / n < h.val x := (Finset.mem_filter.mp hkmaxT).2
          have hT_sub : T.image Subtype.val ⊆ Finset.Icc 1 kmax.val := by
            intro j hj
            obtain ⟨k, hkT, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.property).1, hkmax_le k hkT⟩
          have hcard_nat : T.card ≤ kmax.val := by
            calc T.card = (T.image Subtype.val).card :=
                  (Finset.card_image_of_injective T Subtype.val_injective).symm
              _ ≤ (Finset.Icc 1 kmax.val).card := Finset.card_le_card hT_sub
              _ = kmax.val := by simp
          have hcard_real : (T.card : ℝ) ≤ (kmax.val : ℝ) := Nat.cast_le.mpr hcard_nat
          calc (T.card : ℝ) / n ≤ (kmax.val : ℝ) / n :=
                div_le_div_of_nonneg_right hcard_real hn_pos.le
            _ ≤ h.val x := hkmax_U.le
        · rw [Finset.not_nonempty_iff_eq_empty] at hT
          simp [hT, hh x]
      calc Φ x = (1 / (n : ℝ)) * ∑ k : S, φ k x := by
              simp [Φ, CompactlySupportedContinuousMap.coe_smul,
                CompactlySupportedContinuousMap.coe_sum]
        _ ≤ (1 / (n : ℝ)) * (T.card : ℝ) :=
            mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = (T.card : ℝ) / n := by ring
        _ ≤ h.val x := hcard_le
    have hΦ_le_Λ : Λ (inclCc E hE Φ) ≤ Λ (inclE E hE h) := by
      have hdiff : inclE E hE h - inclCc E hE Φ ∈ adaptedHullCone E := fun x ↦ by
        change 0 ≤ h.val x - Φ x
        exact sub_nonneg.mpr (hΦ_le_h x)
      have hnn := hΛ _ hdiff
      rwa [map_sub, sub_nonneg] at hnn
    have hK_le_φ : ∀ k : S, μ (K k).val ≤ ENNReal.ofReal (Λcc (φ k)) := fun k ↦
      RealRMK.rieszMeasure_le_of_eq_one Λcc (fun x ↦ (hφ_01 k x).1) (K k).property.2 (hφ_one k)
    have hsum_le_Φ :
        ENNReal.ofReal (1 / (n : ℝ)) * ∑ k : S, μ (K k).val ≤ ENNReal.ofReal (Λcc Φ) := by
      have h_sum_ofReal : ∑ k : S, ENNReal.ofReal (Λcc (φ k)) =
          ENNReal.ofReal (∑ k : S, Λcc (φ k)) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Λcc.map_nonneg fun x ↦ (hφ_01 k x).1
      calc ENNReal.ofReal (1 / (n : ℝ)) * ∑ k : S, μ (K k).val
          ≤ ENNReal.ofReal (1 / (n : ℝ)) * ∑ k : S, ENNReal.ofReal (Λcc (φ k)) := by
            gcongr
            exact hK_le_φ _
        _ = ENNReal.ofReal ((1 / (n : ℝ)) * ∑ k : S, Λcc (φ k)) := by
            rw [h_sum_ofReal, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Λcc Φ) := by
            congr 1
            simp [Φ, map_smul, map_sum]
    exact hsum_le_Φ.trans (ENNReal.ofReal_le_ofReal hΦ_le_Λ)
  have h_pt_liminf : ∀ x : X,
      ENNReal.ofReal (h.val x) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (s n x)) atTop := by
    intro x
    have hs_tendsto : Tendsto (fun n : ℕ ↦ s n x) atTop (𝓝 (h.val x)) := by
      have h_ev : ∀ᶠ n : ℕ in atTop, h.val x - 1 / (n : ℝ) ≤ s n x ∧ s n x ≤ h.val x := by
        obtain ⟨N, hN⟩ := exists_nat_gt (h.val x)
        refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
        have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hN_le : h.val x < n := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
        let m : ℕ := Nat.floor ((n : ℝ) * h.val x)
        have hm_le : (m : ℝ) ≤ (n : ℝ) * h.val x := Nat.floor_le (mul_nonneg hn_pos.le (hh x))
        have h_lt_m1 : (n : ℝ) * h.val x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm_le_sq : m ≤ n ^ 2 := by
          have hm_real : (m : ℝ) ≤ (n ^ 2 : ℝ) := by
            calc (m : ℝ) ≤ (n : ℝ) * h.val x := hm_le
              _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hN_le.le hn_pos.le
              _ = (n ^ 2 : ℝ) := by ring
          exact_mod_cast hm_real
        have h_filter_eq :
            (Finset.Icc (1 : ℕ) (n ^ 2)).filter (fun k : ℕ ↦ (k : ℝ) / n < h.val x) =
              if ((m : ℝ) / n < h.val x) then Finset.Icc 1 m else Finset.Icc 1 (m - 1) := by
          split_ifs with hm_lt
          · ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨fun ⟨hk, hkx⟩ ↦ ⟨hk.1, ?_⟩, fun ⟨hk1, hkm⟩ ↦ ⟨⟨hk1, hkm.trans hm_le_sq⟩, ?_⟩⟩
            · by_contra! hgt
              have hk_ge : m + 1 ≤ k := hgt
              have h_real : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk_ge
              have h_mul : (n : ℝ) * h.val x < k := h_lt_m1.trans_le h_real
              have h_div : h.val x < (k : ℝ) / n := (lt_div_iff₀' hn_pos).mpr h_mul
              exact not_lt.mpr h_div.le hkx
            · have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
              exact (div_le_div_of_nonneg_right this hn_pos.le).trans_lt hm_lt
          · ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨fun ⟨hk, hkx⟩ ↦ ⟨hk.1, ?_⟩, fun ⟨hk1, hkm⟩ ↦ ⟨⟨hk1, ?_⟩, ?_⟩⟩
            · have hk_lt_m : k < m := by
                by_contra! hmk
                have hmk' : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk
                have : (m : ℝ) / n ≤ (k : ℝ) / n := div_le_div_of_nonneg_right hmk' hn_pos.le
                have hle_m : h.val x ≤ (m : ℝ) / n := not_lt.mp hm_lt
                exact not_le_of_gt hkx (hle_m.trans this)
              exact Nat.le_sub_one_of_lt hk_lt_m
            · exact hkm.trans ((Nat.sub_le m 1).trans hm_le_sq)
            · have hm_pos : 1 ≤ m := by
                by_contra! hm0
                have hm_eq0 : m = 0 := Nat.lt_one_iff.mp hm0
                rw [hm_eq0, Nat.zero_sub] at hkm
                omega
              have hk_lt_m : k < m := Nat.lt_of_le_pred hm_pos hkm
              have hk_real : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk_lt_m
              have hm_div_le : (m : ℝ) / n ≤ h.val x := (div_le_iff₀' hn_pos).mpr hm_le
              calc (k : ℝ) / n < ((k : ℝ) + 1) / n := div_lt_div_of_pos_right (by linarith) hn_pos
                _ ≤ (m : ℝ) / n := div_le_div_of_nonneg_right hk_real hn_pos.le
                _ ≤ h.val x := hm_div_le
        have hs_val : s n x =
            ((Finset.Icc (1 : ℕ) (n ^ 2)).filter (fun k : ℕ ↦ (k : ℝ) / n < h.val x)).card /
              (n : ℝ) := by
          simp only [s, U]
          rw [one_div, inv_mul_eq_div, Finset.card_filter]
          congr 1
          push_cast
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : (k : ℝ) / n < h.val x <;> simp [hk]
        rw [hs_val, h_filter_eq]
        split_ifs with hm_lt
        · simp only [Nat.card_Icc, Nat.add_one_sub_one]
          have h1 : h.val x - 1 / (n : ℝ) ≤ (m : ℝ) / n := by
            rw [sub_le_iff_le_add, ← add_div]
            exact (le_div_iff₀' hn_pos).mpr (by linarith)
          have h2 : (m : ℝ) / n ≤ h.val x := (div_le_iff₀' hn_pos).mpr hm_le
          exact ⟨h1, h2⟩
        · simp only [Nat.card_Icc, Nat.add_one_sub_one]
          have hmeq : (m : ℝ) / n = h.val x :=
            le_antisymm ((div_le_iff₀' hn_pos).mpr hm_le) (not_lt.mp hm_lt)
          have h1 : h.val x - 1 / (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / n := by
            by_cases hm0 : m = 0
            · have hh0 : h.val x = 0 := by simpa [hm0] using hmeq.symm
              rw [hm0, Nat.zero_sub, Nat.cast_zero, zero_div, hh0, zero_sub]
              exact neg_nonpos.mpr (div_nonneg zero_le_one hn_pos.le)
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              rw [Nat.cast_sub hm1, Nat.cast_one, ← hmeq]
              linarith [show ((m : ℝ) - 1) / n = (m : ℝ) / n - 1 / n by ring]
          have h2 : ((m - 1 : ℕ) : ℝ) / n ≤ h.val x := by
            have : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m 1)
            exact (div_le_div_of_nonneg_right this hn_pos.le).trans hmeq.le
          exact ⟨h1, h2⟩
      have h_low : Tendsto (fun n : ℕ ↦ h.val x - 1 / (n : ℝ)) atTop (𝓝 (h.val x)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := h.val x)).sub tendsto_one_div_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds
        (h_ev.mono fun _ hn ↦ hn.1) (h_ev.mono fun _ hn ↦ hn.2)
    have h_en_tendsto :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s n x)) atTop (𝓝 (ENNReal.ofReal (h.val x))) :=
      ENNReal.tendsto_ofReal hs_tendsto
    exact h_en_tendsto.liminf_eq.ge
  have h_fatou :
      ∫⁻ x, ENNReal.ofReal (h.val x) ∂μ ≤
        liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (s n x) ∂μ) atTop :=
    (lintegral_mono h_pt_liminf).trans (lintegral_liminf_le fun n ↦ by
      have hs_meas : Measurable (s n) := by
        refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
        exact measurable_const.indicator (hU_open n k).measurableSet
      exact ENNReal.continuous_ofReal.measurable.comp hs_meas)
  refine h_fatou.trans ?_
  refine Filter.liminf_le_of_frequently_le ?_
  exact (eventually_atTop.mpr ⟨1, fun n hn ↦ hsn_lintegral n hn⟩).frequently

private lemma integrable_and_integral_eq_of_adaptedPosCone [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Submodule ℝ C(X, ℝ)}
    (hE : IsAdaptedSubspace E) (Λ : adaptedHull E →ₗ[ℝ] ℝ)
    (hΛ : ∀ v ∈ adaptedHullCone E, 0 ≤ Λ v) (f : E) (hf : f ∈ adaptedPosCone E) :
    Integrable (fun x ↦ f.val x) (RealRMK.rieszMeasure (restrictToCc hE Λ hΛ)) ∧
      Λ (inclE E hE f) = ∫ x, f.val x ∂(RealRMK.rieszMeasure (restrictToCc hE Λ hΛ)) := by
  let Λcc := restrictToCc hE Λ hΛ
  let μ := RealRMK.rieszMeasure Λcc
  have h_le_of_pos : ∀ h ∈ adaptedPosCone E,
      Integrable (fun x ↦ h.val x) μ ∧ ∫ x, h.val x ∂μ ≤ Λ (inclE E hE h) := by
    intro h hh
    have hlin := lintegral_ofReal_le_of_adaptedPosCone hE Λ hΛ h hh
    have hlt_top : ∫⁻ x, ENNReal.ofReal (h.val x) ∂μ < ⊤ := hlin.trans_lt ENNReal.ofReal_lt_top
    have haesm : AEStronglyMeasurable (fun x ↦ h.val x) μ :=
      (ContinuousMap.continuous h.val).measurable.aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun x ↦ h.val x) μ := by
      rw [hasFiniteIntegral_iff_eNorm]
      have h_eq : ∫⁻ x, ‖h.val x‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (h.val x) ∂μ :=
        lintegral_eNorm_of_nonneg (fun x ↦ hh x)
      rwa [h_eq]
    have hint : Integrable (fun x ↦ h.val x) μ := ⟨haesm, hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hh x) haesm]
    have hΛnn : 0 ≤ Λ (inclE E hE h) := hΛ (inclE E hE h) (fun x ↦ hh x)
    calc (∫⁻ x, ENNReal.ofReal (h.val x) ∂μ).toReal
        ≤ (ENNReal.ofReal (Λ (inclE E hE h))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = Λ (inclE E hE h) := ENNReal.toReal_ofReal hΛnn
  obtain ⟨hint_f, hint_f_le⟩ := h_le_of_pos f hf
  obtain ⟨g, hg, hdom⟩ := hE.exists_dominating f hf
  obtain ⟨hint_g, _⟩ := h_le_of_pos g hg
  have hΛg_nn : 0 ≤ Λ (inclE E hE g) := hΛ (inclE E hE g) (fun x ↦ hg x)
  have h_ge : Λ (inclE E hE f) ≤ ∫ x, f.val x ∂μ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (Λ (inclE E hE g) + 1) :=
      div_pos hε (by linarith)
    obtain ⟨K, hK, hK_dom⟩ := hdom (ε / (Λ (inclE E hE g) + 1)) hε'
    obtain ⟨χ, hχK, hχc, -, hχ01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let χf : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ χ x * f.val x, χ.continuous.mul f.val.continuous⟩,
        (hasCompactSupport_def.mpr hχc).mul_right⟩
    have hχf_le_f : ∀ x : X, χf x ≤ f.val x := fun x ↦ by
      change χ x * f.val x ≤ f.val x
      exact mul_le_of_le_one_left (hf x) (hχ01 x).2
    have hf_sub_le : ∀ x : X, f.val x - χf x ≤ (ε / (Λ (inclE E hE g) + 1)) * g.val x := by
      intro x
      by_cases hx : x ∈ K
      · have h1 : χ x = 1 := hχK hx
        change f.val x - χ x * f.val x ≤ _
        rw [h1, one_mul, sub_self]
        exact mul_nonneg hε'.le (hg x)
      · have h1 : f.val x - χ x * f.val x = (1 - χ x) * f.val x := by ring
        change f.val x - χ x * f.val x ≤ _
        rw [h1]
        have hle1 : 1 - χ x ≤ 1 := sub_le_self 1 (hχ01 x).1
        calc (1 - χ x) * f.val x ≤ 1 * f.val x := mul_le_mul_of_nonneg_right hle1 (hf x)
          _ = f.val x := one_mul _
          _ ≤ (ε / (Λ (inclE E hE g) + 1)) * g.val x := hK_dom x hx
    have hΛ_sub_le : Λ (inclE E hE f) - Λcc χf ≤
        (ε / (Λ (inclE E hE g) + 1)) * Λ (inclE E hE g) := by
      let δ := ε / (Λ (inclE E hE g) + 1)
      have hcone : δ • inclE E hE g - (inclE E hE f - inclCc E hE χf) ∈ adaptedHullCone E := by
        intro x
        change 0 ≤ δ * g.val x - (f.val x - χf x)
        exact sub_nonneg.mpr (hf_sub_le x)
      have hnn := hΛ _ hcone
      rw [map_sub, map_smul, map_sub, smul_eq_mul, sub_nonneg] at hnn
      exact hnn
    have hΛcc_eq : Λcc χf = ∫ x, χf x ∂μ := (RealRMK.integral_rieszMeasure Λcc χf).symm
    have hint_χf_le : ∫ x, χf x ∂μ ≤ ∫ x, f.val x ∂μ :=
      integral_mono χf.integrable hint_f hχf_le_f
    have hmul_le : (ε / (Λ (inclE E hE g) + 1)) * Λ (inclE E hE g) ≤ ε := by
      calc (ε / (Λ (inclE E hE g) + 1)) * Λ (inclE E hE g)
          = ε * (Λ (inclE E hE g) / (Λ (inclE E hE g) + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    linarith
  exact ⟨hint_f, le_antisymm h_ge hint_f_le⟩

end ChoquetProof

/-! ### 4. Choquet's Theorem for Adapted Subspaces -/

section MainTheorem

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Choquet's theorem for adapted subspaces** (Choquet 1969; Schmüdgen 2017, Theorem 1.8):
For an adapted subspace `E : Submodule ℝ C(X, ℝ)` over a locally compact Hausdorff Borel space `X`
and a real-linear functional `L : E →ₗ[ℝ] ℝ`, the following are equivalent:
1. `L` is nonnegative on `adaptedPosCone E`;
2. weak positivity: for every `f ∈ adaptedPosCone E`, there exists `h ∈ adaptedPosCone E` such that
   `0 ≤ L (f + ε • h)` for all `ε > 0`;
3. there exists a regular Borel measure `μ` on `X` representing `L` as an adapted moment
   functional. -/
theorem isAdaptedMomentFunctional_tfae (E : Submodule ℝ C(X, ℝ)) (hE : IsAdaptedSubspace E)
    (L : E →ₗ[ℝ] ℝ) :
    List.TFAE [
      (∀ f ∈ adaptedPosCone E, 0 ≤ L f),
      (∀ f ∈ adaptedPosCone E, ∃ h ∈ adaptedPosCone E, ∀ ε : ℝ, 0 < ε → 0 ≤ L (f + ε • h)),
      (∃ μ : Measure X, IsAdaptedMomentFunctional E L μ)
    ] := by
  tfae_have 1 → 2 := fun hL f hf ↦
    ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ by simpa using hL f hf⟩
  tfae_have 2 → 1 := by
    intro hw f hf
    obtain ⟨h, _, hh⟩ := hw f hf
    by_contra! hneg
    have hε : 0 < -L f / (|L h| + 1) := div_pos (neg_pos.mpr hneg) (by positivity)
    have hpos := hh (-L f / (|L h| + 1)) hε
    rw [map_add, map_smul, smul_eq_mul] at hpos
    have hmul : (-L f / (|L h| + 1)) * L h ≤ (-L f / (|L h| + 1)) * |L h| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have hlt : (-L f / (|L h| + 1)) * |L h| < -L f := by
      have hdiv_lt : |L h| / (|L h| + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc (-L f / (|L h| + 1)) * |L h|
          = (-L f) * (|L h| / (|L h| + 1)) := by ring
        _ < (-L f) * 1 := mul_lt_mul_of_pos_left hdiv_lt (neg_pos.mpr hneg)
        _ = -L f := mul_one _
    linarith
  tfae_have 3 → 1 := by
    rintro ⟨μ, _, hμ⟩ f hf
    rw [(hμ f).2]
    exact integral_nonneg fun x ↦ hf x
  tfae_have 1 → 3 := by
    intro hL
    obtain ⟨Λ, hΛ_eq, hΛ_pos⟩ := exists_positive_extension_adaptedHull hE L hL
    let μ := RealRMK.rieszMeasure (restrictToCc hE Λ hΛ_pos)
    refine ⟨μ, RealRMK.regular_rieszMeasure _, fun f ↦ ?_⟩
    obtain ⟨f₁, hf₁, f₂, hf₂, hsub⟩ := hE.diff_posCone f.val f.property
    obtain ⟨hint₁, heq₁⟩ := integrable_and_integral_eq_of_adaptedPosCone hE Λ hΛ_pos f₁ hf₁
    obtain ⟨hint₂, heq₂⟩ := integrable_and_integral_eq_of_adaptedPosCone hE Λ hΛ_pos f₂ hf₂
    have hf_eq_sub : f = f₁ - f₂ := Subtype.ext hsub
    have hf_fun : ∀ x : X, f.val x = f₁.val x - f₂.val x := fun x ↦
      congrArg (fun g : C(X, ℝ) ↦ g x) hsub
    have hint_f : Integrable (fun x ↦ f.val x) μ :=
      (hint₁.sub hint₂).congr (Eventually.of_forall fun x ↦ (hf_fun x).symm)
    refine ⟨hint_f, ?_⟩
    rw [hf_eq_sub, map_sub, ← hΛ_eq f₁, ← hΛ_eq f₂, heq₁, heq₂, ← integral_sub hint₁ hint₂]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply])
  tfae_finish

/-- Equivalence between representability as an adapted moment functional and nonnegativity on
`adaptedPosCone E`. -/
theorem exists_isAdaptedMomentFunctional_iff (E : Submodule ℝ C(X, ℝ)) (hE : IsAdaptedSubspace E)
    (L : E →ₗ[ℝ] ℝ) :
    (∃ μ : Measure X, IsAdaptedMomentFunctional E L μ) ↔ ∀ f ∈ adaptedPosCone E, 0 ≤ L f :=
  (isAdaptedMomentFunctional_tfae E hE L).out 3 1

/-- Equivalence between representability as an adapted moment functional and weak positivity on
`adaptedPosCone E`. -/
theorem exists_isAdaptedMomentFunctional_iff_weak (E : Submodule ℝ C(X, ℝ))
    (hE : IsAdaptedSubspace E) (L : E →ₗ[ℝ] ℝ) :
    (∃ μ : Measure X, IsAdaptedMomentFunctional E L μ) ↔
      ∀ f ∈ adaptedPosCone E, ∃ h ∈ adaptedPosCone E, ∀ ε : ℝ, 0 < ε → 0 ≤ L (f + ε • h) :=
  (isAdaptedMomentFunctional_tfae E hE L).out 3 2

end MainTheorem

/-! ### 5. Examples: Polynomial and Constant Subspaces -/

section Examples

/-- Subspace of `C(ℝ, ℝ)` consisting of polynomial functions `x ↦ p.eval x`. -/
def polyContinuousSubspace : Submodule ℝ C(ℝ, ℝ) where
  carrier := {f : C(ℝ, ℝ) | ∃ p : ℝ[X], ∀ x : ℝ, f x = p.eval x}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun x ↦ by simp [hp x, hq x]⟩
  smul_mem' := by
    rintro c f ⟨p, hp⟩
    exact ⟨Polynomial.C c * p, fun x ↦ by simp [hp x]⟩

/-- Extensional characterization of `MeasureTheory.polyContinuousSubspace`. -/
theorem polyContinuousSubspace_def :
    (polyContinuousSubspace : Set C(ℝ, ℝ)) =
      {f : C(ℝ, ℝ) | ∃ p : ℝ[X], ∀ x : ℝ, f x = p.eval x} := by
  ext f
  rfl

/-- Membership in `MeasureTheory.polyContinuousSubspace` means evaluation of a real polynomial. -/
@[simp, grind =]
theorem mem_polyContinuousSubspace_iff {f : C(ℝ, ℝ)} :
    f ∈ polyContinuousSubspace ↔ ∃ p : ℝ[X], ∀ x : ℝ, f x = p.eval x := Iff.rfl

private def mkPolyContinuous (p : ℝ[X]) : polyContinuousSubspace :=
  ⟨⟨fun x : ℝ ↦ p.eval x, p.continuous⟩, p, fun _ ↦ rfl⟩

/-- The polynomial functions form an adapted subspace of `C(ℝ, ℝ)`. -/
theorem isAdaptedSubspace_polyContinuousSubspace :
    IsAdaptedSubspace polyContinuousSubspace := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, hp⟩ := mem_polyContinuousSubspace_iff.mp hf
    let d : ℕ := p.natDegree
    let g_poly : ℝ[X] :=
      ∑ k ∈ Finset.range (d + 1), Polynomial.C |p.coeff k| * (1 + Polynomial.X ^ 2) ^ k
    have h_abs_le : ∀ x : ℝ, |p.eval x| ≤ g_poly.eval x := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d)]
      calc |∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k|
          ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (d + 1), |p.coeff k| * |x| ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k| * (1 + x ^ 2) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1x : |x| ≤ 1 + x ^ 2 := by
              nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
            exact pow_le_pow_left₀ (abs_nonneg x) h1x k
        _ = g_poly.eval x := by
            change _ = Polynomial.evalRingHom x g_poly
            simp [g_poly, map_sum]
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g_poly.eval x := fun x ↦
      (abs_nonneg (p.eval x)).trans (h_abs_le x)
    let f₁ := mkPolyContinuous (g_poly + p)
    let f₂ := mkPolyContinuous g_poly
    have hf₁ : f₁ ∈ adaptedPosCone polyContinuousSubspace := fun x ↦ by
      change 0 ≤ (g_poly + p).eval x
      rw [Polynomial.eval_add]
      linarith [neg_le_of_abs_le (h_abs_le x)]
    have hf₂ : f₂ ∈ adaptedPosCone polyContinuousSubspace := fun x ↦ by
      change 0 ≤ g_poly.eval x
      exact hg_nonneg x
    refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
    ext x
    change f x = (g_poly + p).eval x - g_poly.eval x
    rw [hp x, Polynomial.eval_add]
    ring
  · intro x
    refine ⟨mkPolyContinuous 1, fun y ↦ by change 0 ≤ (1 : ℝ[X]).eval y; simp, ?_⟩
    change 0 < (1 : ℝ[X]).eval x
    simp
  · intro f hf
    obtain ⟨p, hp⟩ := mem_polyContinuousSubspace_iff.mp f.property
    let d : ℕ := p.natDegree
    let A : ℝ := ∑ k ∈ Finset.range (d + 1), |p.coeff k|
    let n : ℕ := d + 1
    let g := mkPolyContinuous (1 + Polynomial.X ^ (2 * n))
    have hg : g ∈ adaptedPosCone polyContinuousSubspace := fun x ↦ by
      change 0 ≤ (1 + Polynomial.X ^ (2 * n) : ℝ[X]).eval x
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      rw [show 2 * n = n * 2 by ring, pow_mul']
      positivity
    refine ⟨g, hg, fun ε hε ↦ ?_⟩
    let R : ℝ := max 1 (A / ε)
    refine ⟨Set.Icc (-R) R, isCompact_Icc, fun x hx ↦ ?_⟩
    have hx_gt : R < |x| := by
      by_contra! hle
      exact hx (abs_le.mp hle)
    have hx_ge1 : 1 ≤ |x| := (le_max_left 1 (A / ε)).trans hx_gt.le
    have hA_le : A ≤ ε * |x| := by
      have hdiv : A / ε ≤ |x| := (le_max_right 1 (A / ε)).trans hx_gt.le
      exact (div_le_iff₀' hε).mp hdiv
    have hf_le : f.val x ≤ A * |x| ^ d := by
      rw [hp x, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d)]
      calc ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k
          ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k * x ^ k| :=
            Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ = ∑ k ∈ Finset.range (d + 1), |p.coeff k| * |x| ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k| * |x| ^ d := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx_ge1 hkd) (abs_nonneg _)
        _ = A * |x| ^ d := by rw [← Finset.sum_mul]
    have hx_pow_le : |x| ^ (d + 1) ≤ x ^ (2 * n) := by
      have h1 : d + 1 ≤ 2 * n := by omega
      have h2 : |x| ^ (d + 1) ≤ |x| ^ (2 * n) := pow_le_pow_right₀ hx_ge1 h1
      have h3 : |x| ^ (2 * n) = x ^ (2 * n) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      exact h2.trans_eq h3
    calc f.val x ≤ A * |x| ^ d := hf_le
      _ ≤ (ε * |x|) * |x| ^ d := mul_le_mul_of_nonneg_right hA_le (pow_nonneg (abs_nonneg x) d)
      _ = ε * |x| ^ (d + 1) := by rw [mul_assoc, ← pow_succ']
      _ ≤ ε * x ^ (2 * n) := mul_le_mul_of_nonneg_left hx_pow_le hε.le
      _ ≤ ε * (1 + x ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.le
      _ = ε * g.val x := by
          change _ = ε * (1 + Polynomial.X ^ (2 * n) : ℝ[X]).eval x
          simp

/-- Subspace of `C(ℝ, ℝ)` consisting of constant real-valued functions. -/
def constRealSubspace : Submodule ℝ C(ℝ, ℝ) where
  carrier := {f : C(ℝ, ℝ) | ∃ c : ℝ, ∀ x : ℝ, f x = c}
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun x ↦ by simp [ha x, hb x]⟩
  smul_mem' := by
    rintro r f ⟨a, ha⟩
    exact ⟨r * a, fun x ↦ by simp [ha x]⟩

/-- Extensional characterization of `MeasureTheory.constRealSubspace`. -/
theorem constRealSubspace_def :
    (constRealSubspace : Set C(ℝ, ℝ)) = {f : C(ℝ, ℝ) | ∃ c : ℝ, ∀ x : ℝ, f x = c} := by
  ext f
  rfl

/-- Membership in `MeasureTheory.constRealSubspace` means being a constant function. -/
@[simp, grind =]
theorem mem_constRealSubspace_iff {f : C(ℝ, ℝ)} :
    f ∈ constRealSubspace ↔ ∃ c : ℝ, ∀ x : ℝ, f x = c := Iff.rfl

/-- The constant functions on `ℝ` do not form an adapted subspace, because the constant function
`1` cannot be dominated at infinity by a small multiple of any constant function. -/
theorem not_isAdaptedSubspace_constRealSubspace : ¬ IsAdaptedSubspace constRealSubspace := by
  intro hadap
  let oneF : constRealSubspace := ⟨ContinuousMap.const ℝ 1, 1, fun _ ↦ rfl⟩
  have honeF : oneF ∈ adaptedPosCone constRealSubspace := fun x ↦ by
    change 0 ≤ (1 : ℝ)
    exact zero_le_one
  obtain ⟨g, _, hdom⟩ := hadap.exists_dominating oneF honeF
  obtain ⟨c, hc⟩ := mem_constRealSubspace_iff.mp g.property
  let ε : ℝ := 1 / (2 * (|c| + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK, hK_dom⟩ := hdom ε hε
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x ∉ K := by
    by_contra! hall
    have hK_univ : K = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [hK_univ] at hK
    obtain ⟨B, hB⟩ := hK.bddAbove
    linarith [hB (Set.mem_univ (B + 1))]
  have h1 := hK_dom x hx
  change (1 : ℝ) ≤ ε * g.val x at h1
  rw [hc x] at h1
  have hbound : ε * c ≤ 1 / 2 := by
    have hcle : c ≤ |c| + 1 := by linarith [le_abs_self c]
    calc ε * c ≤ ε * (|c| + 1) := mul_le_mul_of_nonneg_left hcle hε.le
      _ = 1 / 2 := by dsimp [ε]; field_simp
  linarith

end Examples

end MeasureTheory

end
