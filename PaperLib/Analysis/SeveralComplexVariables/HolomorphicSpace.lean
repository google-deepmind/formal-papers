module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.ContinuousMap.CompactConvergence.Group

/-!
# Fréchet Spaces of Holomorphic Functions on Complex Normed Domains

For a complex normed space `V` and a subset `Ω : Set V`, this module defines the `ℂ`-subalgebra
`Complex.holomorphicFunctionsOn V Ω : Subalgebra ℂ C(Ω, ℂ)` of continuous complex-valued maps on
`Ω` admitting an ambient representative `g : V → ℂ` that is `ℂ`-differentiable on `Ω`, equipped
with the subspace compact-open topology and compact-convergence uniformity inherited from
`C(Ω, ℂ)`.

We develop four layers of the theory:

1. **Ambient representative independence, canonical zero extension, and functorial restriction**:
   characterizations of membership via arbitrary agreeing ambient maps and via zero extension
   `HolomorphicFunctionsOn.extend`, algebraic preservation laws of `extend` on `V`, and continuous
   restriction homomorphisms `HolomorphicFunctionsOn.restrict` along subset inclusions.
2. **Compact supremum seminorms and `WithSeminorms` generation**: the pulled-back seminorm family
   `HolomorphicFunctionsOn.compactSeminorm`, its order and lattice calculus, point separation, and
   `HolomorphicFunctionsOn.withSeminorms_compactSeminorm` on arbitrary domains `(V, Ω)`.
3. **Weierstrass closedness, Fréchet structure, and univariate `TauCeti` compatibility**: over a
   finite-dimensional complex normed space `V` and an open set `Ω ⊆ V`, properness of `V` and
   Cauchy's uniform-limit theorem (`TendstoUniformlyOn.differentiableOn`) imply that
   `Complex.holomorphicFunctionsOn V Ω` is closed in `C(Ω, ℂ)` and forms a complete,
   second-countable, separable Fréchet `ℂ`-space (`IsFrechetSpace ℂ`), canonically isomorphic when
   `V = ℂ` to `TauCeti.holomorphicFunctions` via `HolomorphicFunctionsOn.equivTauCeti` and
   `HolomorphicFunctionsOn.continuousLinearEquivTauCeti`.
4. **Explicit two-dimensional Euclidean witnesses**: nontriviality and the Fréchet space property on
   `EuclideanSpace ℂ (Fin 2)`, paired with an explicit continuous anti-holomorphic coordinate map
   not belonging to `Complex.holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ`.

## Main declarations

* `Complex.holomorphicFunctionsOn`: `ℂ`-subalgebra of `C(Ω, ℂ)` consisting of maps admitting a
  `ℂ`-differentiable ambient representative on `Ω`.
* `Complex.HolomorphicFunctionsOn.of`, `Complex.HolomorphicFunctionsOn.extend`,
  `Complex.HolomorphicFunctionsOn.restrict`: ambient constructor, zero extension to `V → ℂ`, and
  functorial continuous `ℂ`-algebra restriction along `Ω₁ ⊆ Ω₂`.
* `Complex.HolomorphicFunctionsOn.compactSeminorm`,
  `Complex.HolomorphicFunctionsOn.withSeminorms_compactSeminorm`: compact supremum seminorms and
  seminorm generation of the subspace compact-open topology.
* `Complex.HolomorphicFunctionsOn.isClosed_holomorphicFunctionsOn`,
  `Complex.HolomorphicFunctionsOn.isFrechetSpace_continuousMap`,
  `Complex.HolomorphicFunctionsOn.isFrechetSpace_holomorphicFunctionsOn`: Weierstrass closedness
  and Fréchet space structure over finite-dimensional open domains.
* `Complex.HolomorphicFunctionsOn.equivTauCeti`,
  `Complex.HolomorphicFunctionsOn.continuousLinearEquivTauCeti`: canonical `ℂ`-algebra and
  continuous `ℂ`-linear equivalences with `TauCeti.holomorphicFunctions`.
* `Complex.HolomorphicFunctionsOn.isFrechetSpace_euclideanSpace_fin_two_univ`,
  `Complex.HolomorphicFunctionsOn.exists_notMem_euclideanSpace_fin_two_univ`:
  explicit positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Xinxing Wu, Guting Wang, *Shadowing and metric expansivity on Fréchet spaces*,
  arXiv:2607.28705 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped Uniformity

namespace Complex

/-! ### Subalgebra of holomorphic functions on subsets of a complex normed space -/

section Subalgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (V) in
/-- For a subset `Ω` of a complex normed space `V`, `Complex.holomorphicFunctionsOn V Ω` is the
`ℂ`-subalgebra of `C(Ω, ℂ)` consisting of continuous functions admitting an ambient representative
`g : V → ℂ` that is `ℂ`-differentiable on `Ω`. -/
def holomorphicFunctionsOn (Ω : Set V) : Subalgebra ℂ C(Ω, ℂ) where
  carrier := {f : C(Ω, ℂ) | ∃ g : V → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z : Ω, g z = f z}
  zero_mem' := ⟨0, differentiableOn_const _, fun _ ↦ rfl⟩
  one_mem' := ⟨1, differentiableOn_const _, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hgf₁⟩ ⟨g₂, hg₂, hgf₂⟩
    exact ⟨g₁ + g₂, hg₁.add hg₂, fun z ↦ by simp [hgf₁, hgf₂]⟩
  mul_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hgf₁⟩ ⟨g₂, hg₂, hgf₂⟩
    exact ⟨g₁ * g₂, hg₁.mul hg₂, fun z ↦ by simp [hgf₁, hgf₂]⟩
  algebraMap_mem' c := ⟨fun _ ↦ c, differentiableOn_const _, fun _ ↦ rfl⟩

variable (V) in
theorem holomorphicFunctionsOn_def (Ω : Set V) :
    (holomorphicFunctionsOn V Ω : Set C(Ω, ℂ)) =
      {f : C(Ω, ℂ) | ∃ g : V → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z : Ω, g z = f z} := rfl

@[simp, grind =]
theorem mem_holomorphicFunctionsOn_iff {Ω : Set V} {f : C(Ω, ℂ)} :
    f ∈ holomorphicFunctionsOn V Ω ↔
      ∃ g : V → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z : Ω, g z = f z := Iff.rfl

/-- Membership of `f : C(Ω, ℂ)` in `Complex.holomorphicFunctionsOn V Ω` is equivalent to
`ℂ`-differentiability on `Ω` of any ambient map `g : V → ℂ` agreeing with `f` on `Ω`. -/
theorem mem_holomorphicFunctionsOn_iff_of_eqOn {Ω : Set V} {f : C(Ω, ℂ)} {g : V → ℂ}
    (hgf : ∀ z : Ω, g z = f z) :
    f ∈ holomorphicFunctionsOn V Ω ↔ DifferentiableOn ℂ g Ω := by
  constructor
  · rintro ⟨k, hk, hkf⟩
    exact hk.congr fun z hz ↦ (hgf ⟨z, hz⟩).trans (hkf ⟨z, hz⟩).symm
  · exact fun hg ↦ ⟨g, hg, hgf⟩

/-- A continuous map `f : C(Ω, ℂ)` belongs to `Complex.holomorphicFunctionsOn V Ω` if and only if
its extension by zero outside `Ω` is `ℂ`-differentiable on `Ω`. -/
theorem mem_holomorphicFunctionsOn_iff_extend {Ω : Set V} {f : C(Ω, ℂ)} :
    f ∈ holomorphicFunctionsOn V Ω ↔
      DifferentiableOn ℂ (Function.extend Subtype.val f (fun _ ↦ 0)) Ω :=
  mem_holomorphicFunctionsOn_iff_of_eqOn fun z ↦
    Subtype.val_injective.extend_apply f (fun _ ↦ 0) z

end Subalgebra

namespace HolomorphicFunctionsOn

/-! ### Ambient constructor, zero extension, and functorial restriction -/

section ExtendAndRestrict

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Restrict an ambient map `g : V → ℂ` that is `ℂ`-differentiable on `Ω` to an element of
`Complex.holomorphicFunctionsOn V Ω`. -/
def of (Ω : Set V) (g : V → ℂ) (hg : DifferentiableOn ℂ g Ω) : holomorphicFunctionsOn V Ω :=
  ⟨⟨fun z ↦ g z, hg.continuousOn.domRestrict⟩, g, hg, fun _ ↦ rfl⟩

theorem of_def (Ω : Set V) (g : V → ℂ) (hg : DifferentiableOn ℂ g Ω) :
    of Ω g hg = ⟨⟨fun z ↦ g z, hg.continuousOn.domRestrict⟩, g, hg, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem of_apply {Ω : Set V} (g : V → ℂ) (hg : DifferentiableOn ℂ g Ω) (z : Ω) :
    (of Ω g hg).val z = g z := rfl

/-- Canonical ambient representative of `f : holomorphicFunctionsOn V Ω` obtained by extending `f`
by `0` outside `Ω`. -/
noncomputable def extend {Ω : Set V} (f : holomorphicFunctionsOn V Ω) : V → ℂ :=
  Function.extend Subtype.val f.val (fun _ ↦ 0)

theorem extend_def {Ω : Set V} (f : holomorphicFunctionsOn V Ω) :
    extend f = Function.extend Subtype.val f.val (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem extend_apply {Ω : Set V} (f : holomorphicFunctionsOn V Ω) (z : Ω) :
    extend f z = f.val z :=
  Subtype.val_injective.extend_apply _ _ _

/-- Pointwise evaluation of `extend f` at an ambient point `z ∈ Ω`. -/
theorem extend_apply_of_mem {Ω : Set V} (f : holomorphicFunctionsOn V Ω) {z : V} (hz : z ∈ Ω) :
    extend f z = f.val ⟨z, hz⟩ :=
  extend_apply f ⟨z, hz⟩

@[simp, grind =]
theorem extend_apply_of_notMem {Ω : Set V} (f : holomorphicFunctionsOn V Ω) {z : V}
    (hz : z ∉ Ω) : extend f z = 0 := by
  rw [extend_def, Function.extend_apply']
  rintro ⟨w, rfl⟩
  exact hz w.property

/-- The zero extension `extend f` of `f : holomorphicFunctionsOn V Ω` is `ℂ`-differentiable on
`Ω`. -/
theorem differentiableOn_extend {Ω : Set V} (f : holomorphicFunctionsOn V Ω) :
    DifferentiableOn ℂ (extend f) Ω :=
  mem_holomorphicFunctionsOn_iff_extend.mp f.property

@[ext]
theorem ext {Ω : Set V} {f₁ f₂ : holomorphicFunctionsOn V Ω} (h : ∀ z : Ω, f₁.val z = f₂.val z) :
    f₁ = f₂ :=
  Subtype.ext (ContinuousMap.ext h)

@[simp]
theorem of_extend {Ω : Set V} (f : holomorphicFunctionsOn V Ω) :
    of Ω (extend f) (differentiableOn_extend f) = f := by
  ext z
  simp

@[simp, grind =]
theorem extend_zero {Ω : Set V} : extend (0 : holomorphicFunctionsOn V Ω) = 0 := by
  ext z
  by_cases hz : z ∈ Ω
  · exact extend_apply 0 ⟨z, hz⟩
  · exact extend_apply_of_notMem 0 hz

@[simp, grind =]
theorem extend_one {Ω : Set V} :
    extend (1 : holomorphicFunctionsOn V Ω) = Ω.indicator 1 := by
  ext z
  by_cases hz : z ∈ Ω
  · rw [extend_apply_of_mem 1 hz, indicator_of_mem hz]
    rfl
  · rw [extend_apply_of_notMem 1 hz, indicator_of_notMem hz]

@[simp, grind =]
theorem extend_add {Ω : Set V} (f₁ f₂ : holomorphicFunctionsOn V Ω) :
    extend (f₁ + f₂) = extend f₁ + extend f₂ := by
  ext z
  by_cases hz : z ∈ Ω
  · simp only [Pi.add_apply, extend_apply_of_mem _ hz]
    rfl
  · simp [hz]

@[simp, grind =]
theorem extend_neg {Ω : Set V} (f : holomorphicFunctionsOn V Ω) :
    extend (-f) = -extend f := by
  ext z
  by_cases hz : z ∈ Ω
  · simp only [Pi.neg_apply, extend_apply_of_mem _ hz]
    rfl
  · simp [hz]

@[simp, grind =]
theorem extend_sub {Ω : Set V} (f₁ f₂ : holomorphicFunctionsOn V Ω) :
    extend (f₁ - f₂) = extend f₁ - extend f₂ := by
  ext z
  by_cases hz : z ∈ Ω
  · simp only [Pi.sub_apply, extend_apply_of_mem _ hz]
    rfl
  · simp [hz]

@[simp, grind =]
theorem extend_smul {Ω : Set V} (c : ℂ) (f : holomorphicFunctionsOn V Ω) :
    extend (c • f) = c • extend f := by
  ext z
  by_cases hz : z ∈ Ω
  · simp only [Pi.smul_apply, extend_apply_of_mem _ hz]
    rfl
  · simp [hz]

@[simp, grind =]
theorem extend_mul {Ω : Set V} (f₁ f₂ : holomorphicFunctionsOn V Ω) :
    extend (f₁ * f₂) = extend f₁ * extend f₂ := by
  ext z
  by_cases hz : z ∈ Ω
  · simp only [Pi.mul_apply, extend_apply_of_mem _ hz]
    rfl
  · simp [hz]

@[simp, grind =]
theorem extend_algebraMap {Ω : Set V} (c : ℂ) :
    extend (algebraMap ℂ (holomorphicFunctionsOn V Ω) c) = Ω.indicator (fun _ ↦ c) := by
  ext z
  by_cases hz : z ∈ Ω
  · rw [extend_apply_of_mem _ hz, indicator_of_mem hz]
    rfl
  · rw [extend_apply_of_notMem _ hz, indicator_of_notMem hz]

/-- Restriction of holomorphic functions along a subset inclusion `Ω₁ ⊆ Ω₂` bundled as a
`ℂ`-algebra homomorphism. -/
noncomputable def restrict {Ω₁ Ω₂ : Set V} (h : Ω₁ ⊆ Ω₂) :
    holomorphicFunctionsOn V Ω₂ →ₐ[ℂ] holomorphicFunctionsOn V Ω₁ :=
  ((ContinuousMap.compRightAlgHom ℂ ℂ
    ⟨Set.inclusion h, continuous_inclusion h⟩).comp
      (holomorphicFunctionsOn V Ω₂).val).codRestrict
        (holomorphicFunctionsOn V Ω₁) fun f ↦
          ⟨extend f, (differentiableOn_extend f).mono h,
            fun z ↦ extend_apply f (Set.inclusion h z)⟩

theorem restrict_def {Ω₁ Ω₂ : Set V} (h : Ω₁ ⊆ Ω₂) :
    restrict h =
      ((ContinuousMap.compRightAlgHom ℂ ℂ
        ⟨Set.inclusion h, continuous_inclusion h⟩).comp
          (holomorphicFunctionsOn V Ω₂).val).codRestrict
            (holomorphicFunctionsOn V Ω₁) (fun f ↦
              ⟨extend f, (differentiableOn_extend f).mono h,
                fun z ↦ extend_apply f (Set.inclusion h z)⟩) := rfl

@[simp, grind =]
theorem restrict_apply {Ω₁ Ω₂ : Set V} (h : Ω₁ ⊆ Ω₂) (f : holomorphicFunctionsOn V Ω₂) (z : Ω₁) :
    (restrict h f).val z = f.val (Set.inclusion h z) := rfl

@[simp, grind =]
theorem restrict_of {Ω₁ Ω₂ : Set V} (h : Ω₁ ⊆ Ω₂) (g : V → ℂ) (hg : DifferentiableOn ℂ g Ω₂) :
    restrict h (of Ω₂ g hg) = of Ω₁ g (hg.mono h) := by
  ext z
  rfl

@[simp, grind =]
theorem restrict_refl {Ω : Set V} :
    restrict (Subset.refl Ω) = AlgHom.id ℂ (holomorphicFunctionsOn V Ω) := by
  ext f z
  rfl

@[simp, grind =]
theorem restrict_comp {Ω₁ Ω₂ Ω₃ : Set V} (h₁₂ : Ω₁ ⊆ Ω₂) (h₂₃ : Ω₂ ⊆ Ω₃) :
    (restrict h₁₂).comp (restrict h₂₃) = restrict (h₁₂.trans h₂₃) := by
  ext f z
  rfl

/-- Restriction along `Ω₁ ⊆ Ω₂` is continuous for the subspace compact-open topologies. -/
@[fun_prop]
theorem continuous_restrict {Ω₁ Ω₂ : Set V} (h : Ω₁ ⊆ Ω₂) : Continuous (restrict h) :=
  ((ContinuousMap.compRightAlgHom_continuous ℂ ℂ
    ⟨Set.inclusion h, continuous_inclusion h⟩).comp continuous_subtypeVal).subtype_mk _

end ExtendAndRestrict

/-! ### Compact supremum seminorms and `WithSeminorms` generation -/

section CompactSeminorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For a compact subset `K : Compacts Ω`, the compact supremum seminorm on
`Complex.holomorphicFunctionsOn V Ω` sending `f` to `‖f.1.restrict K‖`. -/
noncomputable def compactSeminorm {Ω : Set V} (K : Compacts Ω) :
    Seminorm ℂ (holomorphicFunctionsOn V Ω) :=
  (PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K).comp (holomorphicFunctionsOn V Ω).val.toLinearMap

theorem compactSeminorm_def {Ω : Set V} (K : Compacts Ω) :
    compactSeminorm K =
      (PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K).comp
        (holomorphicFunctionsOn V Ω).val.toLinearMap := rfl

@[simp, grind =]
theorem compactSeminorm_apply {Ω : Set V} (K : Compacts Ω) (f : holomorphicFunctionsOn V Ω) :
    compactSeminorm K f = ‖f.val.restrict (K : Set Ω)‖ := by
  rw [compactSeminorm_def, Seminorm.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
    PaperLib.ContinuousMap.compactSeminorm_apply]

@[simp, grind =]
theorem compactSeminorm_bot {Ω : Set V} :
    compactSeminorm (⊥ : Compacts Ω) = (0 : Seminorm ℂ (holomorphicFunctionsOn V Ω)) := by
  ext f
  rw [compactSeminorm_def, Seminorm.comp_apply, PaperLib.ContinuousMap.compactSeminorm_bot]
  rfl

@[grind =]
theorem compactSeminorm_singleton {Ω : Set V} (z : Ω) (f : holomorphicFunctionsOn V Ω) :
    compactSeminorm ({z} : Compacts Ω) f = ‖f.val z‖ := by
  rw [compactSeminorm_def, Seminorm.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
    PaperLib.ContinuousMap.compactSeminorm_singleton]

/-- Closed-ball characterization of `compactSeminorm` on `holomorphicFunctionsOn V Ω` for
`0 ≤ C`. -/
theorem compactSeminorm_le_iff {Ω : Set V} {K : Compacts Ω} {f : holomorphicFunctionsOn V Ω}
    {C : ℝ} (hC : 0 ≤ C) :
    compactSeminorm K f ≤ C ↔ ∀ z ∈ K, ‖f.val z‖ ≤ C := by
  rw [compactSeminorm_def, Seminorm.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
    PaperLib.ContinuousMap.compactSeminorm_le_iff hC]

/-- Open-ball characterization of `compactSeminorm` on `holomorphicFunctionsOn V Ω` for `0 < r`. -/
theorem compactSeminorm_lt_iff {Ω : Set V} {K : Compacts Ω} {f : holomorphicFunctionsOn V Ω}
    {r : ℝ} (hr : 0 < r) :
    compactSeminorm K f < r ↔ ∀ z ∈ K, ‖f.val z‖ < r := by
  rw [compactSeminorm_def, Seminorm.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply,
    PaperLib.ContinuousMap.compactSeminorm_lt_iff hr]

/-- Pointwise norm bound on a compact subset `K : Compacts Ω`:
`‖f.1 z‖ ≤ compactSeminorm K f` for every `z ∈ K`. -/
theorem norm_apply_le_compactSeminorm {Ω : Set V} {K : Compacts Ω}
    (f : holomorphicFunctionsOn V Ω) {z : Ω} (hz : z ∈ K) :
    ‖f.val z‖ ≤ compactSeminorm K f := by
  rw [compactSeminorm_def, Seminorm.comp_apply, AlgHom.toLinearMap_apply, Subalgebra.val_apply]
  exact PaperLib.ContinuousMap.norm_apply_le_compactSeminorm f.val hz

/-- Monotonicity of `compactSeminorm` with respect to compact subsets of `Ω`. -/
theorem compactSeminorm_mono {Ω : Set V} {K₁ K₂ : Compacts Ω} (h : K₁ ≤ K₂) :
    compactSeminorm K₁ ≤ compactSeminorm K₂ :=
  fun f ↦ PaperLib.ContinuousMap.compactSeminorm_mono (𝕜 := ℂ) h f.val

@[simp, grind =]
theorem compactSeminorm_sup {Ω : Set V} (K₁ K₂ : Compacts Ω) :
    compactSeminorm (K₁ ⊔ K₂) = compactSeminorm K₁ ⊔ compactSeminorm K₂ := by
  ext f
  rw [Seminorm.sup_apply, compactSeminorm_def, compactSeminorm_def, compactSeminorm_def,
    Seminorm.comp_apply, Seminorm.comp_apply, Seminorm.comp_apply, AlgHom.toLinearMap_apply,
    Subalgebra.val_apply, PaperLib.ContinuousMap.compactSeminorm_sup, Seminorm.sup_apply]

/-- The family `compactSeminorm` separates points of `holomorphicFunctionsOn V Ω`. -/
theorem eq_zero_iff_forall_compactSeminorm_eq_zero {Ω : Set V}
    {f : holomorphicFunctionsOn V Ω} :
    f = 0 ↔ ∀ K : Compacts Ω, compactSeminorm K f = 0 := by
  refine ⟨by rintro rfl K; exact map_zero _, fun h ↦ ?_⟩
  ext z
  have hz := h ({z} : Compacts Ω)
  rw [compactSeminorm_singleton, norm_eq_zero] at hz
  exact hz

/-- For any complex normed space `V` and subset `Ω : Set V`, the compact supremum seminorm family
`compactSeminorm` generates the subspace compact-open topology on
`Complex.holomorphicFunctionsOn V Ω`. -/
theorem withSeminorms_compactSeminorm {Ω : Set V} :
    WithSeminorms (compactSeminorm : SeminormFamily ℂ (holomorphicFunctionsOn V Ω) (Compacts Ω)) :=
  Topology.IsInducing.subtypeVal.withSeminorms
    (PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ)

/-- Every `compactSeminorm K` is continuous on `Complex.holomorphicFunctionsOn V Ω`. -/
@[fun_prop]
theorem continuous_compactSeminorm {Ω : Set V} (K : Compacts Ω) :
    Continuous (compactSeminorm K) :=
  withSeminorms_compactSeminorm.continuous_seminorm K

end CompactSeminorm

/-! ### Weierstrass closedness and Fréchet space structure -/

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Every open subset `Ω` of a finite-dimensional complex normed space `V` is hemicompact. -/
theorem hemicompactSpace_of_isOpen {Ω : Set V} (hΩ : IsOpen Ω) : HemicompactSpace Ω := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact HemicompactSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace

/-- **Weierstrass closedness theorem on finite-dimensional complex normed domains**: for any open
subset `Ω` of a finite-dimensional complex normed space `V`, `Complex.holomorphicFunctionsOn V Ω`
is closed in `C(Ω, ℂ)` with respect to the compact-open topology. -/
theorem isClosed_holomorphicFunctionsOn {Ω : Set V} (hΩ : IsOpen Ω) :
    IsClosed (holomorphicFunctionsOn V Ω : Set C(Ω, ℂ)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine isClosed_iff_forall_filter.mpr fun f l hl hlSet hlNhds ↦ ?_
  let : l.NeBot := hl
  apply mem_holomorphicFunctionsOn_iff_extend.mpr
  let g : V → ℂ := Function.extend Subtype.val f (fun _ ↦ 0)
  let G : C(Ω, ℂ) → V → ℂ := fun k ↦ Function.extend Subtype.val k (fun _ ↦ 0)
  have hmem : ∀ᶠ k in l, DifferentiableOn ℂ (G k) Ω :=
    Filter.mem_of_superset (le_principal_iff.mp hlSet) fun k hk ↦
      mem_holomorphicFunctionsOn_iff_extend.mp hk
  intro z₀ hz₀
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcbΩ : closedBall z₀ r ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hRΩ
  have hballΩ : ball z₀ r ⊆ Ω := ball_subset_closedBall.trans hcbΩ
  have hK₀_img : ((↑) : Ω → V) '' (((↑) : Ω → V) ⁻¹' closedBall z₀ r) = closedBall z₀ r :=
    image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hcbΩ)
  have hK₀ : IsCompact (((↑) : Ω → V) ⁻¹' closedBall z₀ r) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hK₀_img]
    exact isCompact_closedBall z₀ r
  let K : Compacts Ω := ⟨((↑) : Ω → V) ⁻¹' closedBall z₀ r, hK₀⟩
  have hunif : TendstoUniformlyOn G g l (ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcont :
        Continuous (fun k : C(Ω, ℂ) ↦ PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (k - f)) :=
      (PaperLib.ContinuousMap.continuous_compactSeminorm ℂ ℂ K).comp
        (continuous_id.sub continuous_const)
    have h0 : PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (f - f) = 0 := by
      rw [sub_self, map_zero]
    have hlim :
        Tendsto (fun k : C(Ω, ℂ) ↦ PaperLib.ContinuousMap.compactSeminorm ℂ ℂ K (k - f)) l
          (𝓝 0) :=
      h0 ▸ (hcont.tendsto f).mono_left hlNhds
    filter_upwards [hlim (Iio_mem_nhds hε)] with k hk y hy
    have hyΩ : y ∈ Ω := hballΩ hy
    have hyK : (⟨y, hyΩ⟩ : Ω) ∈ K := ball_subset_closedBall hy
    have hlt : ‖(k - f) ⟨y, hyΩ⟩‖ < ε :=
      (PaperLib.ContinuousMap.compactSeminorm_lt_iff hε).mp hk ⟨y, hyΩ⟩ hyK
    have hGy : G k y = k ⟨y, hyΩ⟩ := Subtype.val_injective.extend_apply k (fun _ ↦ 0) ⟨y, hyΩ⟩
    have hgy : g y = f ⟨y, hyΩ⟩ := Subtype.val_injective.extend_apply f (fun _ ↦ 0) ⟨y, hyΩ⟩
    rw [hGy, hgy, dist_eq_norm, norm_sub_rev]
    exact hlt
  have hdiff : DifferentiableOn ℂ g (ball z₀ r) :=
    hunif.differentiableOn (hmem.mono fun k hk ↦ hk.mono hballΩ) isOpen_ball
  exact (hdiff.differentiableAt (ball_mem_nhds z₀ hr)).differentiableWithinAt

/-- For any open subset `Ω` of a finite-dimensional complex normed space `V`, `C(Ω, ℂ)` with the
compact-open topology is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_continuousMap {Ω : Set V} (hΩ : IsOpen Ω) :
    IsFrechetSpace ℂ C(Ω, ℂ) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let : HemicompactSpace Ω := HemicompactSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace
  exact IsFrechetSpace.of_withSeminorms
    (PaperLib.ContinuousMap.withSeminorms_exhaustionSeminorm ℂ ℂ)

/-- **Fréchet space theorem for holomorphic functions**: for any open subset `Ω` of a
finite-dimensional complex normed space `V`, `Complex.holomorphicFunctionsOn V Ω` with the
subspace compact-open topology is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_holomorphicFunctionsOn {Ω : Set V} (hΩ : IsOpen Ω) :
    IsFrechetSpace ℂ (holomorphicFunctionsOn V Ω) := by
  have hC : IsFrechetSpace ℂ C(Ω, ℂ) := isFrechetSpace_continuousMap hΩ
  have hsub : IsFrechetSpace ℂ (holomorphicFunctionsOn V Ω).toSubmodule :=
    @IsFrechetSpace.submodule_of_isClosed ℂ C(Ω, ℂ) _ _ _ _ hC
      (holomorphicFunctionsOn V Ω).toSubmodule (isClosed_holomorphicFunctionsOn hΩ)
  exact
    { polynormableSpace := inferInstance
      isUniformAddGroup := hsub.isUniformAddGroup
      firstCountableTopology := hsub.firstCountableTopology
      t2Space := hsub.t2Space
      completeSpace := hsub.completeSpace }

/-- Over an open subset `Ω` of a finite-dimensional complex normed space `V`,
`Complex.holomorphicFunctionsOn V Ω` is complete in the compact-convergence uniformity. -/
theorem completeSpace_of_isOpen {Ω : Set V} (hΩ : IsOpen Ω) :
    CompleteSpace (holomorphicFunctionsOn V Ω) :=
  (isFrechetSpace_holomorphicFunctionsOn hΩ).completeSpace

/-- Over an open subset `Ω` of a finite-dimensional complex normed space `V`,
`Complex.holomorphicFunctionsOn V Ω` has a second-countable topology. -/
theorem secondCountableTopology_of_isOpen {Ω : Set V} (hΩ : IsOpen Ω) :
    SecondCountableTopology (holomorphicFunctionsOn V Ω) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Over an open subset `Ω` of a finite-dimensional complex normed space `V`,
`Complex.holomorphicFunctionsOn V Ω` is separable in the compact-open topology. -/
theorem separableSpace_of_isOpen {Ω : Set V} (hΩ : IsOpen Ω) :
    SeparableSpace (holomorphicFunctionsOn V Ω) := by
  have := secondCountableTopology_of_isOpen hΩ
  infer_instance

/-- Over an open subset `Ω` of a finite-dimensional complex normed space `V`,
`Complex.holomorphicFunctionsOn V Ω` is a topological ring in the compact-open topology. -/
theorem isTopologicalRing_of_isOpen {Ω : Set V} (hΩ : IsOpen Ω) :
    IsTopologicalRing (holomorphicFunctionsOn V Ω) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact (holomorphicFunctionsOn V Ω).toSubring.instIsTopologicalRing

end FiniteDimensional

/-! ### Bridge to `TauCeti.holomorphicFunctions` in dimension one -/

section TauCetiBridge

/-- Canonical `ℂ`-algebra equivalence between `Complex.holomorphicFunctionsOn ℂ (U : Set ℂ)` and
`TauCeti.holomorphicFunctions U` for an open subset `U : Opens ℂ`. -/
def equivTauCeti (U : Opens ℂ) :
    holomorphicFunctionsOn ℂ (U : Set ℂ) ≃ₐ[ℂ] TauCeti.holomorphicFunctions U where
  toFun f :=
    ⟨f.val, TauCeti.mem_holomorphicFunctions_iff.mpr (mem_holomorphicFunctionsOn_iff.mp f.property)⟩
  invFun f :=
    ⟨f.val, mem_holomorphicFunctionsOn_iff.mpr (TauCeti.mem_holomorphicFunctions_iff.mp f.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem equivTauCeti_def (U : Opens ℂ) (f : holomorphicFunctionsOn ℂ (U : Set ℂ)) :
    equivTauCeti U f =
      ⟨f.val, TauCeti.mem_holomorphicFunctions_iff.mpr
          (mem_holomorphicFunctionsOn_iff.mp f.property)⟩ :=
  rfl

/-- Coercion of `equivTauCeti U f` to `C(U, ℂ)` agrees with `f.1`. -/
@[grind =]
theorem equivTauCeti_apply (U : Opens ℂ) (f : holomorphicFunctionsOn ℂ (U : Set ℂ)) :
    (equivTauCeti U f).val = f.val := rfl

/-- Coercion of `(equivTauCeti U).symm f` to `C((U : Set ℂ), ℂ)` agrees with `f.1`. -/
@[grind =]
theorem equivTauCeti_symm_apply (U : Opens ℂ) (f : TauCeti.holomorphicFunctions U) :
    ((equivTauCeti U).symm f).val = f.val := rfl

/-- Canonical continuous `ℂ`-linear equivalence between
`Complex.holomorphicFunctionsOn ℂ (U : Set ℂ)` and `TauCeti.holomorphicFunctions U` for an open
subset `U : Opens ℂ`. -/
noncomputable def continuousLinearEquivTauCeti (U : Opens ℂ) :
    holomorphicFunctionsOn ℂ (U : Set ℂ) ≃L[ℂ] TauCeti.holomorphicFunctions U where
  toLinearEquiv := (equivTauCeti U).toLinearEquiv
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

theorem continuousLinearEquivTauCeti_def (U : Opens ℂ) :
    (continuousLinearEquivTauCeti U).toLinearEquiv = (equivTauCeti U).toLinearEquiv := rfl

/-- Coercion of `continuousLinearEquivTauCeti U f` to `C(U, ℂ)` agrees with `f.1`. -/
@[grind =]
theorem continuousLinearEquivTauCeti_apply (U : Opens ℂ)
    (f : holomorphicFunctionsOn ℂ (U : Set ℂ)) :
    (continuousLinearEquivTauCeti U f).val = f.val := rfl

/-- Coercion of `(continuousLinearEquivTauCeti U).symm f` to `C((U : Set ℂ), ℂ)` agrees with
`f.1`. -/
@[grind =]
theorem continuousLinearEquivTauCeti_symm_apply (U : Opens ℂ)
    (f : TauCeti.holomorphicFunctions U) :
    ((continuousLinearEquivTauCeti U).symm f).val = f.val := rfl

end TauCetiBridge

/-! ### Explicit positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Over any nonempty subset `Ω` of a complex normed space `V`,
`Complex.holomorphicFunctionsOn V Ω` is nontrivial. -/
instance instNontrivialOfNonempty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} [Nonempty Ω] : Nontrivial (holomorphicFunctionsOn V Ω) := by
  obtain ⟨z₀⟩ := ‹Nonempty Ω›
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hz₀ : (0 : holomorphicFunctionsOn V Ω).val z₀ = (1 : holomorphicFunctionsOn V Ω).val z₀ :=
    congrArg (fun f : holomorphicFunctionsOn V Ω ↦ f.val z₀) h
  exact zero_ne_one hz₀

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the entire algebra
`Complex.holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ` is nontrivial and forms a
Fréchet space over `ℂ`. -/
theorem isFrechetSpace_euclideanSpace_fin_two_univ :
    Nontrivial (holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ) ∧
      IsFrechetSpace ℂ (holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ) :=
  ⟨inferInstance, isFrechetSpace_holomorphicFunctionsOn isOpen_univ⟩

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the continuous anti-holomorphic first-coordinate
map `z ↦ starRingEnd ℂ (z 0)` does not belong to
`Complex.holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ`. -/
theorem exists_notMem_euclideanSpace_fin_two_univ :
    ∃ g : C((Set.univ : Set (EuclideanSpace ℂ (Fin 2))), ℂ),
      g ∉ holomorphicFunctionsOn (EuclideanSpace ℂ (Fin 2)) Set.univ := by
  let proj₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let g₀ : EuclideanSpace ℂ (Fin 2) → ℂ := fun w ↦ starRingEnd ℂ (proj₀ w)
  let g : C((Set.univ : Set (EuclideanSpace ℂ (Fin 2))), ℂ) :=
    ⟨fun z ↦ g₀ z.val, (Complex.continuous_conj.comp proj₀.continuous).comp continuous_subtypeVal⟩
  refine ⟨g, fun hg ↦ ?_⟩
  have hg₀ : Differentiable ℂ g₀ :=
    differentiableOn_univ.mp ((mem_holomorphicFunctionsOn_iff_of_eqOn fun _ ↦ rfl).mp hg)
  let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  have hcomp : g₀ ∘ ι = starRingEnd ℂ := by
    ext ζ
    simp [g₀, proj₀, ι]
  have hconj : DifferentiableAt ℂ (starRingEnd ℂ) 0 := by
    rw [← hcomp]
    exact hg₀.differentiableAt.comp 0 ι.differentiableAt
  rcases hconj with ⟨L, hL⟩
  have hLR : HasFDerivAt (starRingEnd ℂ) (L.restrictScalars ℝ) 0 := hL.restrictScalars ℝ
  have hconjR : HasFDerivAt (starRingEnd ℂ) Complex.conjCLE.toContinuousLinearMap 0 :=
    Complex.conjCLE.hasFDerivAt
  have heq : L.restrictScalars ℝ = Complex.conjCLE.toContinuousLinearMap := hLR.unique hconjR
  have h1 : L 1 = 1 := by
    have := DFunLike.congr_fun heq 1
    simpa using this
  have hI₁ : L Complex.I = Complex.I := by
    calc
      L Complex.I = L (Complex.I • (1 : ℂ)) := by simp
      _ = Complex.I • L 1 := L.map_smul Complex.I 1
      _ = Complex.I := by simp [h1]
  have hI₂ : L Complex.I = -Complex.I := by
    have := DFunLike.congr_fun heq Complex.I
    simpa using this
  have hII : Complex.I = -Complex.I := hI₁.symm.trans hI₂
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hII
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I

end Witnesses

end HolomorphicFunctionsOn

end Complex
