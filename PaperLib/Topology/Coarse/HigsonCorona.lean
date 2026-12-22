module

public import PaperLib.Topology.Coarse.HigsonFunction
public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.Compactification.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# The Higson Compactification, Higson Corona, and Coarse Functoriality

This module constructs the Gelfand character-space compactification and corona of a topological
coarse space and establishes coarse functoriality, closeness invariance, Hausdorff compactification
structure on locally compact Hausdorff proper coarse spaces, and directional nontriviality on `ℝ`:

1. **Higson character space, evaluation map, and Higson corona**:
   `CoarseSpace.HigsonCompactification` realizes $\mathfrak{M}_h(X) =
   \mathrm{Spec}(C_h(X, \mathbb{C}))$ as `WeakDual.characterSpace ℂ (higsonStarSubalgebra X)`,
   `CoarseSpace.higsonEvalMap` and `CoarseSpace.higsonUnit` define point evaluation
   $\eta_X : X \to \mathfrak{M}_h(X)$, and `CoarseSpace.higsonCorona` defines the remainder
   $\nu X = \mathfrak{M}_h(X) \setminus \eta_X(X)$.
2. **Coarse functoriality and closeness invariance modulo $C_0^{\mathcal{E}}$**:
   Continuous coarse maps $\varphi : X \to Y$ induce contractive unital homomorphisms
   `CoarseSpace.higsonPullbackAlgHom` and `CoarseSpace.higsonPullbackStarAlgHom` preserving
   $C_0^{\mathcal{E}}$, the dual map `CoarseSpace.higsonCompactificationMap`, and the corona
   quotient homomorphism `CoarseSpace.higsonCoronaPullbackAlgHom`; coarsely close continuous coarse
   maps agree modulo $C_0^{\mathcal{E}}$ and induce identical quotient homomorphisms.
3. **Gelfand extension and Hausdorff compactification of proper coarse spaces**:
   `CoarseSpace.higsonExtension` identifies $C_h(X, \mathbb{C})$ with $C(\mathfrak{M}_h(X),
   \mathbb{C})$ and characterizes Higson functions via continuous extensions across $\eta_X$. When
   $X$ is locally compact, Hausdorff, and proper, $(\mathfrak{M}_h(X), \eta_X)$ is a Hausdorff
   compactification (`CoarseSpace.isHausdorffCompactification_higsonUnit`,
   `CoarseSpace.higsonHausdorffCompactification`) with closed compact corona, $C_0^{\mathcal{E}}$
   consists of Higson functions vanishing on $\nu X$, and `CoarseSpace.higsonCoronaMap` restricts
   dual maps to continuous corona morphisms invariant under coarse closeness.
4. **Compact emptiness witness and nontriviality of the Higson corona of `ℝ`**:
   Compact Hausdorff proper coarse spaces have empty Higson corona
   (`CoarseSpace.higsonCorona_eq_empty_of_compactSpace`), whereas cluster points at $\pm\infty$
   separated by `CoarseSpace.realSignedRatioComplex` exhibit at least two distinct points in the
   Higson corona of `ℝ` (`CoarseSpace.nontrivial_higsonCorona_real`).

## Main declarations

- `CoarseSpace.HigsonCompactification`, `CoarseSpace.higsonEvalMap`, `CoarseSpace.higsonUnit`,
  `CoarseSpace.higsonCorona`.
- `CoarseSpace.higsonPullbackAlgHom`, `CoarseSpace.higsonPullbackStarAlgHom`,
  `CoarseSpace.higsonCompactificationMap`, `CoarseSpace.higsonCoronaPullbackAlgHom`.
- `CoarseSpace.vanishesAtCoarseInfinity_sub_comp_of_isCoarselyClose`,
  `CoarseSpace.higsonPullbackAlgHom_sub_mem_higsonVanishingIdeal`,
  `CoarseSpace.higsonCoronaPullbackAlgHom_eq_of_isCoarselyClose`.
- `CoarseSpace.higsonExtension`, `CoarseSpace.denseRange_higsonUnit`,
  `CoarseSpace.isHigsonFunction_iff_exists_continuous_extension`,
  `CoarseSpace.mem_higsonStarSubalgebra_iff_exists_unique_extension`.
- `CoarseSpace.isHausdorffCompactification_higsonUnit`,
  `CoarseSpace.higsonHausdorffCompactification`, `CoarseSpace.isCompact_higsonCorona`,
  `CoarseSpace.mem_higsonStarVanishingIdeal_iff_eqOn_higsonCorona_zero`,
  `CoarseSpace.higsonCoronaMap`, `CoarseSpace.higsonCoronaMap_eq_of_isCoarselyClose`.
- `CoarseSpace.higsonCorona_eq_empty_of_compactSpace`,
  `CoarseSpace.higsonCorona_unitInterval_eq_empty`,
  `CoarseSpace.nontrivial_higsonCorona_real`, `CoarseSpace.two_le_encard_higsonCorona_real`.
-/

@[expose] public noncomputable section

open Set Filter Function Topology BoundedContinuousFunction WeakDual
open scoped Topology BoundedContinuousFunction

universe u

namespace CoarseSpace

/-! ### Higson character space, evaluation map, and Higson corona -/

section CharacterSpaceAndCorona

/-- The **Higson character space** (or **Higson compactification**) $\mathfrak{M}_h(X) =
\mathrm{Spec}(C_h(X, \mathbb{C}))$ of a topological coarse space `X`, realized as the Gelfand
character space of `CoarseSpace.higsonStarSubalgebra X` with the weak-$*$ topology. -/
abbrev HigsonCompactification (X : Type u) [TopologicalSpace X] [CoarseSpace X] : Type u :=
  WeakDual.characterSpace ℂ (higsonStarSubalgebra X)

theorem higsonCompactification_def (X : Type u) [TopologicalSpace X] [CoarseSpace X] :
    HigsonCompactification X = WeakDual.characterSpace ℂ (higsonStarSubalgebra X) := rfl

/-- Continuous point-evaluation map $\eta_X : C(X, \mathfrak{M}_h(X))$ sending `x : X` to the
evaluation character $f \mapsto f(x)$ on `CoarseSpace.higsonStarSubalgebra X`. -/
def higsonEvalMap (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    C(X, HigsonCompactification X) :=
  let g : X → WeakDual ℂ (higsonStarSubalgebra X) := fun x ↦ StrongDual.toWeakDual
    { toFun := fun f ↦ (f : X →ᵇ ℂ) x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (BoundedContinuousFunction.evalCLM ℂ x).continuous.comp continuous_subtypeVal }
  { toFun := fun x ↦ ⟨g x, by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]; exact ⟨rfl, fun _ _ ↦ rfl⟩⟩
    continuous_toFun := Continuous.subtype_mk
      (WeakDual.continuous_of_continuous_eval (g := g) fun f ↦ (f : X →ᵇ ℂ).continuous) _ }

section EvalAndCorona

variable {X : Type*} [TopologicalSpace X] [CoarseSpace X]

/-- Point evaluation $\eta_X(x) \in \mathfrak{M}_h(X)$ at `x : X` on
`CoarseSpace.higsonStarSubalgebra X`. -/
def higsonUnit (x : X) : HigsonCompactification X := higsonEvalMap X x

theorem higsonUnit_def (x : X) : higsonUnit x = higsonEvalMap X x := rfl

@[simp] theorem coe_higsonEvalMap : ⇑(higsonEvalMap X) = higsonUnit (X := X) := rfl

theorem higsonEvalMap_apply (x : X) : higsonEvalMap X x = higsonUnit x := rfl

@[simp, grind =] theorem higsonUnit_apply (x : X) (f : higsonStarSubalgebra X) :
    higsonUnit x f = (f : X →ᵇ ℂ) x := rfl

/-- `CoarseSpace.higsonUnit` is continuous into the weak-$*$ topology on
`CoarseSpace.HigsonCompactification X`. -/
@[continuity, fun_prop] theorem continuous_higsonUnit : Continuous (higsonUnit (X := X)) :=
  (higsonEvalMap X).continuous

end EvalAndCorona

/-- The **Higson corona** $\nu X = \mathfrak{M}_h(X) \setminus \eta_X(X)$ of a topological coarse
space `X`, defined as `TopologicalSpace.compactificationRemainder (higsonUnit (X := X))`. -/
def higsonCorona (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    Set (HigsonCompactification X) :=
  TopologicalSpace.compactificationRemainder (higsonUnit (X := X))

theorem higsonCorona_def (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    higsonCorona X = TopologicalSpace.compactificationRemainder (higsonUnit (X := X)) := rfl

/-- The Higson corona `higsonCorona X` is the complement of the range of `higsonUnit`. -/
theorem higsonCorona_eq_compl_range (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    higsonCorona X = (Set.range (higsonUnit (X := X)))ᶜ := rfl

section CoronaLemmas
variable {X : Type*} [TopologicalSpace X] [CoarseSpace X]
@[simp, grind =] theorem mem_higsonCorona_iff {χ : HigsonCompactification X} :
    χ ∈ higsonCorona X ↔ χ ∉ Set.range (higsonUnit (X := X)) := Iff.rfl

/-- No point-evaluation character `higsonUnit x` lies in the Higson corona `higsonCorona X`. -/
theorem higsonUnit_notMem_higsonCorona (x : X) : higsonUnit x ∉ higsonCorona X :=
  TopologicalSpace.apply_notMem_compactificationRemainder _ x

@[simp] theorem range_higsonUnit_union_higsonCorona :
    Set.range (higsonUnit (X := X)) ∪ higsonCorona X = Set.univ :=
  TopologicalSpace.range_union_compactificationRemainder _

/-- The range of `higsonUnit` and the Higson corona `higsonCorona X` are disjoint. -/
theorem disjoint_range_higsonUnit_higsonCorona :
    Disjoint (Set.range (higsonUnit (X := X))) (higsonCorona X) :=
  TopologicalSpace.disjoint_range_compactificationRemainder _

@[simp] theorem compl_higsonCorona : (higsonCorona X)ᶜ = Set.range (higsonUnit (X := X)) :=
  TopologicalSpace.compl_compactificationRemainder _
end CoronaLemmas
end CharacterSpaceAndCorona

/-! ### Coarse functoriality and closeness invariance modulo $C_0^{\mathcal{E}}$ -/

section PullbackVariation

/-- Precomposition with a coarse map preserves vanishing coarse variation at infinity. -/
theorem HasVanishingVariation.comp_isCoarseMap {X Y M : Type*} [CoarseSpace X] [CoarseSpace Y]
    [PseudoMetricSpace M] {f : Y → M} (hf : HasVanishingVariation f) {φ : X → Y}
    (hφ : IsCoarseMap φ) : HasVanishingVariation (f ∘ φ) := by
  rw [hasVanishingVariation_def] at hf ⊢
  intro E hE ε hε
  obtain ⟨K, hK, hfK⟩ := hf (hφ.isBornologous hE) ε hε
  exact ⟨φ ⁻¹' K, hφ.isCoarselyProper hK, fun x y hxy hnot ↦
    hfK ⟨(x, y), hxy, rfl⟩ fun hprod ↦ hnot ⟨hprod.1, hprod.2⟩⟩

/-- Pulling back a Higson function along a continuous coarse map yields a Higson function. -/
theorem IsHigsonFunction.comp_continuous_isCoarseMap {X Y M : Type*} [TopologicalSpace X]
    [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y] [PseudoMetricSpace M] {f : Y →ᵇ M}
    (hf : IsHigsonFunction f) {φ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    IsHigsonFunction (f.compContinuous ⟨φ, hφ_cont⟩) :=
  HasVanishingVariation.comp_isCoarseMap hf hφ_coarse

/-- Pulling back a function vanishing at coarse infinity along a continuous coarsely proper map
yields a function vanishing at coarse infinity. -/
theorem VanishesAtCoarseInfinity.comp_continuous_isCoarselyProper {X Y E : Type*}
    [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]
    [SeminormedAddCommGroup E] {f : Y →ᵇ E} (hf : VanishesAtCoarseInfinity f) {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_prop : IsCoarselyProper φ) :
    VanishesAtCoarseInfinity (f.compContinuous ⟨φ, hφ_cont⟩) := by
  rw [vanishesAtCoarseInfinity_def] at hf ⊢
  exact hf.comp hφ_prop.tendsto_cobounded

/-- Pulling back a function vanishing at coarse infinity along a continuous coarse map yields a
function vanishing at coarse infinity. -/
theorem VanishesAtCoarseInfinity.comp_continuous_isCoarseMap {X Y E : Type*} [TopologicalSpace X]
    [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y] [SeminormedAddCommGroup E] {f : Y →ᵇ E}
    (hf : VanishesAtCoarseInfinity f) {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) : VanishesAtCoarseInfinity (f.compContinuous ⟨φ, hφ_cont⟩) :=
  hf.comp_continuous_isCoarselyProper hφ_cont hφ_coarse.isCoarselyProper
end PullbackVariation

section PullbackHomomorphisms

variable {X Y Z : Type*} [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]
  [TopologicalSpace Z] [CoarseSpace Z]

/-- Contractive unital algebra homomorphism $\varphi^* : C_h(Y, \mathbb{K}) \to C_h(X, \mathbb{K})$
induced by precomposition with a continuous coarse map `φ : X → Y`. -/
def higsonPullbackAlgHom (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) : higsonSubalgebra Y 𝕜 →ₐ[𝕜] higsonSubalgebra X 𝕜 where
  toFun f := ⟨(f : Y →ᵇ 𝕜).compContinuous ⟨φ, hφ_cont⟩,
    (mem_higsonSubalgebra_iff.mp f.property).comp_continuous_isCoarseMap hφ_cont hφ_coarse⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl

theorem higsonPullbackAlgHom_def (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (f : higsonSubalgebra Y 𝕜) :
    (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f : X →ᵇ 𝕜) =
      (f : Y →ᵇ 𝕜).compContinuous ⟨φ, hφ_cont⟩ := rfl

@[simp, grind =] theorem coe_higsonPullbackAlgHom_apply (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (f : higsonSubalgebra Y 𝕜) (x : X) :
    (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f : X →ᵇ 𝕜) x = (f : Y →ᵇ 𝕜) (φ x) := rfl

/-- `CoarseSpace.higsonPullbackAlgHom` is norm-contractive ($\|\varphi^*(f)\|_\infty \le
\|f\|_\infty$). -/
theorem norm_higsonPullbackAlgHom_le (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (f : higsonSubalgebra Y 𝕜) :
    ‖higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f‖ ≤ ‖f‖ :=
  norm_compContinuous_le (f : Y →ᵇ 𝕜) ⟨φ, hφ_cont⟩

/-- `CoarseSpace.higsonPullbackAlgHom` maps `higsonVanishingIdeal Y 𝕜` into
`higsonVanishingIdeal X 𝕜` ($\varphi^*(C_0^{\mathcal{E}}(Y, \mathbb{K})) \subseteq
C_0^{\mathcal{E}}(X, \mathbb{K})$). -/
theorem higsonPullbackAlgHom_mem_higsonVanishingIdeal (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) {f : higsonSubalgebra Y 𝕜}
    (hf : f ∈ higsonVanishingIdeal Y 𝕜) :
    higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f ∈ higsonVanishingIdeal X 𝕜 :=
  (mem_higsonVanishingIdeal_iff.mp hf).comp_continuous_isCoarseMap hφ_cont hφ_coarse

@[simp] theorem higsonPullbackAlgHom_id (𝕜 : Type*) [NormedField 𝕜] :
    higsonPullbackAlgHom (X := X) (Y := X) 𝕜 continuous_id IsCoarseMap.id =
      AlgHom.id 𝕜 (higsonSubalgebra X 𝕜) := by ext f x; rfl

/-- Contravariant functoriality of `higsonPullbackAlgHom` under composition of continuous
coarse maps. -/
theorem higsonPullbackAlgHom_comp (𝕜 : Type*) [NormedField 𝕜] {ψ : Y → Z} {φ : X → Y}
    (hψ_cont : Continuous ψ) (hψ_coarse : IsCoarseMap ψ) (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    higsonPullbackAlgHom 𝕜 (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) =
      (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse).comp
        (higsonPullbackAlgHom 𝕜 hψ_cont hψ_coarse) := by ext f x; rfl

/-- Contractive unital $*$-algebra homomorphism $\varphi^* : C_h(Y, \mathbb{C}) \to
C_h(X, \mathbb{C})$ induced by precomposition with a continuous coarse map `φ : X → Y`. -/
def higsonPullbackStarAlgHom {φ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    higsonStarSubalgebra Y →⋆ₐ[ℂ] higsonStarSubalgebra X where
  toFun f := ⟨(f : Y →ᵇ ℂ).compContinuous ⟨φ, hφ_cont⟩,
    (mem_higsonStarSubalgebra_iff.mp f.property).comp_continuous_isCoarseMap hφ_cont hφ_coarse⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl
  map_star' _ := by ext x; rfl

theorem higsonPullbackStarAlgHom_def {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (f : higsonStarSubalgebra Y) :
    (higsonPullbackStarAlgHom hφ_cont hφ_coarse f : X →ᵇ ℂ) =
      (f : Y →ᵇ ℂ).compContinuous ⟨φ, hφ_cont⟩ := rfl

@[simp, grind =] theorem coe_higsonPullbackStarAlgHom_apply {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (f : higsonStarSubalgebra Y) (x : X) :
    (higsonPullbackStarAlgHom hφ_cont hφ_coarse f : X →ᵇ ℂ) x = (f : Y →ᵇ ℂ) (φ x) := rfl

/-- `CoarseSpace.higsonPullbackStarAlgHom` is norm-contractive. -/
theorem norm_higsonPullbackStarAlgHom_le {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (f : higsonStarSubalgebra Y) :
    ‖higsonPullbackStarAlgHom hφ_cont hφ_coarse f‖ ≤ ‖f‖ :=
  norm_compContinuous_le (f : Y →ᵇ ℂ) ⟨φ, hφ_cont⟩

/-- `CoarseSpace.higsonPullbackStarAlgHom` maps `higsonStarVanishingIdeal Y` into
`higsonStarVanishingIdeal X`. -/
theorem higsonPullbackStarAlgHom_mem_higsonStarVanishingIdeal {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) {f : higsonStarSubalgebra Y}
    (hf : f ∈ higsonStarVanishingIdeal Y) :
    higsonPullbackStarAlgHom hφ_cont hφ_coarse f ∈ higsonStarVanishingIdeal X :=
  (mem_higsonStarVanishingIdeal_iff.mp hf).comp_continuous_isCoarseMap hφ_cont hφ_coarse

@[simp] theorem higsonPullbackStarAlgHom_id :
    higsonPullbackStarAlgHom (X := X) (Y := X) continuous_id IsCoarseMap.id =
      StarAlgHom.id ℂ (higsonStarSubalgebra X) := by ext f x; rfl

/-- Contravariant functoriality of `higsonPullbackStarAlgHom` under composition of continuous
coarse maps. -/
theorem higsonPullbackStarAlgHom_comp {ψ : Y → Z} {φ : X → Y} (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    higsonPullbackStarAlgHom (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) =
      (higsonPullbackStarAlgHom hφ_cont hφ_coarse).comp
        (higsonPullbackStarAlgHom hψ_cont hψ_coarse) := by ext f x; rfl

/-- Continuous dual map $\widehat{\varphi} : C(\mathfrak{M}_h(X), \mathfrak{M}_h(Y))$ induced on
Higson character spaces by precomposing characters with `higsonPullbackStarAlgHom`. -/
def higsonCompactificationMap {φ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    C(HigsonCompactification X, HigsonCompactification Y) :=
  WeakDual.CharacterSpace.compContinuousMap (higsonPullbackStarAlgHom hφ_cont hφ_coarse)

theorem higsonCompactificationMap_def {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) : higsonCompactificationMap hφ_cont hφ_coarse =
      WeakDual.CharacterSpace.compContinuousMap (higsonPullbackStarAlgHom hφ_cont hφ_coarse) := rfl

@[simp, grind =] theorem higsonCompactificationMap_apply_apply {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (χ : HigsonCompactification X)
    (f : higsonStarSubalgebra Y) :
    higsonCompactificationMap hφ_cont hφ_coarse χ f =
      χ (higsonPullbackStarAlgHom hφ_cont hφ_coarse f) := rfl

/-- Naturality of `higsonUnit` under `higsonCompactificationMap`:
$\widehat{\varphi}(\eta_X(x)) = \eta_Y(\varphi(x))$. -/
@[simp, grind =] theorem higsonCompactificationMap_higsonUnit {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (x : X) :
    higsonCompactificationMap hφ_cont hφ_coarse (higsonUnit x) = higsonUnit (φ x) := by ext f; rfl

/-- Bundled naturality of `higsonEvalMap` with respect to `higsonCompactificationMap`. -/
theorem higsonCompactificationMap_comp_higsonEvalMap {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    (higsonCompactificationMap hφ_cont hφ_coarse).comp (higsonEvalMap X) =
      (higsonEvalMap Y).comp ⟨φ, hφ_cont⟩ := by ext x f; rfl

@[simp] theorem higsonCompactificationMap_id :
    higsonCompactificationMap (X := X) (Y := X) continuous_id IsCoarseMap.id =
      ContinuousMap.id (HigsonCompactification X) := by
  rw [higsonCompactificationMap_def, higsonPullbackStarAlgHom_id,
    WeakDual.CharacterSpace.compContinuousMap_id]

/-- Covariant functoriality of `higsonCompactificationMap` under composition of continuous
coarse maps. -/
theorem higsonCompactificationMap_comp {ψ : Y → Z} {φ : X → Y} (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    higsonCompactificationMap (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) =
      (higsonCompactificationMap hψ_cont hψ_coarse).comp
        (higsonCompactificationMap hφ_cont hφ_coarse) := by
  rw [higsonCompactificationMap_def, higsonPullbackStarAlgHom_comp,
    WeakDual.CharacterSpace.compContinuousMap_comp, ← higsonCompactificationMap_def,
    ← higsonCompactificationMap_def]

/-- Quotient algebra homomorphism $C_h(Y, \mathbb{K}) / C_0^{\mathcal{E}}(Y, \mathbb{K}) \to
C_h(X, \mathbb{K}) / C_0^{\mathcal{E}}(X, \mathbb{K})$ induced by a continuous coarse map
`φ : X → Y`. -/
def higsonCoronaPullbackAlgHom (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    (higsonSubalgebra Y 𝕜 ⧸ higsonVanishingIdeal Y 𝕜) →ₐ[𝕜]
      (higsonSubalgebra X 𝕜 ⧸ higsonVanishingIdeal X 𝕜) :=
  Ideal.Quotient.liftₐ (higsonVanishingIdeal Y 𝕜)
    ((Ideal.Quotient.mkₐ 𝕜 (higsonVanishingIdeal X 𝕜)).comp
      (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse))
    fun _ hf ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
      (higsonPullbackAlgHom_mem_higsonVanishingIdeal 𝕜 hφ_cont hφ_coarse hf)

theorem higsonCoronaPullbackAlgHom_def (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    higsonCoronaPullbackAlgHom 𝕜 hφ_cont hφ_coarse = Ideal.Quotient.liftₐ (higsonVanishingIdeal Y 𝕜)
      ((Ideal.Quotient.mkₐ 𝕜 (higsonVanishingIdeal X 𝕜)).comp
        (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse))
      (fun _ hf ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
        (higsonPullbackAlgHom_mem_higsonVanishingIdeal 𝕜 hφ_cont hφ_coarse hf)) := rfl

@[simp, grind =] theorem higsonCoronaPullbackAlgHom_mk (𝕜 : Type*) [NormedField 𝕜] {φ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (f : higsonSubalgebra Y 𝕜) :
    higsonCoronaPullbackAlgHom 𝕜 hφ_cont hφ_coarse
        (Ideal.Quotient.mk (higsonVanishingIdeal Y 𝕜) f) =
      Ideal.Quotient.mk (higsonVanishingIdeal X 𝕜)
        (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f) := rfl

@[simp] theorem higsonCoronaPullbackAlgHom_id (𝕜 : Type*) [NormedField 𝕜] :
    higsonCoronaPullbackAlgHom (X := X) (Y := X) 𝕜 continuous_id IsCoarseMap.id =
      AlgHom.id 𝕜 (higsonSubalgebra X 𝕜 ⧸ higsonVanishingIdeal X 𝕜) := by ext ⟨f⟩; rfl

/-- Contravariant functoriality of `higsonCoronaPullbackAlgHom` under composition of continuous
coarse maps. -/
theorem higsonCoronaPullbackAlgHom_comp (𝕜 : Type*) [NormedField 𝕜] {ψ : Y → Z} {φ : X → Y}
    (hψ_cont : Continuous ψ) (hψ_coarse : IsCoarseMap ψ) (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    higsonCoronaPullbackAlgHom 𝕜 (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) =
      (higsonCoronaPullbackAlgHom 𝕜 hφ_cont hφ_coarse).comp
        (higsonCoronaPullbackAlgHom 𝕜 hψ_cont hψ_coarse) := by ext ⟨f⟩; rfl
end PullbackHomomorphisms

section ClosenessInvariance

/-- **Closeness invariance modulo $C_0^{\mathcal{E}}$** (coarsely proper generality): if
`φ, ψ : X → Y` are coarsely close continuous maps with `IsCoarselyProper φ` and `f : Y →ᵇ E` is a
Higson function, then `f ∘ φ - f ∘ ψ` vanishes at coarse infinity on `X`. -/
theorem vanishesAtCoarseInfinity_sub_comp_of_isCoarselyClose {X Y E : Type*} [TopologicalSpace X]
    [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y] [SeminormedAddCommGroup E] {φ ψ : X → Y}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ) (hφ_prop : IsCoarselyProper φ)
    (hclose : IsCoarselyClose φ ψ) {f : Y →ᵇ E} (hf : IsHigsonFunction f) :
    VanishesAtCoarseInfinity (f.compContinuous ⟨φ, hφ_cont⟩ - f.compContinuous ⟨ψ, hψ_cont⟩) := by
  have hψ_prop : IsCoarselyProper ψ := hφ_prop.of_isCoarselyClose hclose
  refine vanishesAtCoarseInfinity_iff_forall_pos.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK, hfK⟩ := (isHigsonFunction_iff.mp hf) hclose.isControlled_range ε hε
  refine ⟨φ ⁻¹' K ∪ ψ ⁻¹' K, (hφ_prop hK).union (hψ_prop hK), fun x hx ↦ ?_⟩
  have hnot : (φ x, ψ x) ∉ K ×ˢ K := fun ⟨hxφ, _⟩ ↦ hx (Or.inl hxφ)
  simpa only [sub_apply, compContinuous_apply, ContinuousMap.coe_mk, dist_eq_norm] using
    hfK ⟨x, rfl⟩ hnot

/-- Specialization of `vanishesAtCoarseInfinity_sub_comp_of_isCoarselyClose` to coarsely close
continuous coarse maps `φ, ψ : X → Y`. -/
theorem vanishesAtCoarseInfinity_sub_comp_of_isCoarseMap_of_isCoarselyClose {X Y E : Type*}
    [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]
    [SeminormedAddCommGroup E] {φ ψ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ)
    (hψ_cont : Continuous ψ) (hψ_coarse : IsCoarseMap ψ) (hclose : IsCoarselyClose φ ψ)
    {f : Y →ᵇ E} (hf : IsHigsonFunction f) :
    VanishesAtCoarseInfinity (f.compContinuous ⟨φ, hφ_cont⟩ - f.compContinuous ⟨ψ, hψ_cont⟩) := by
  refine vanishesAtCoarseInfinity_iff_forall_pos.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK, hfK⟩ := (isHigsonFunction_iff.mp hf) hclose.isControlled_range ε hε
  refine ⟨φ ⁻¹' K ∪ ψ ⁻¹' K,
    (hφ_coarse.isCoarselyProper hK).union (hψ_coarse.isCoarselyProper hK), fun x hx ↦ ?_⟩
  have hnot : (φ x, ψ x) ∉ K ×ˢ K := fun ⟨hxφ, _⟩ ↦ hx (Or.inl hxφ)
  simpa only [sub_apply, compContinuous_apply, ContinuousMap.coe_mk, dist_eq_norm] using
    hfK ⟨x, rfl⟩ hnot

/-- Coarsely close continuous coarse maps induce Higson pullbacks agreeing modulo
`higsonVanishingIdeal X 𝕜` ($\varphi^*(f) - \psi^*(f) \in C_0^{\mathcal{E}}(X, \mathbb{K})$). -/
theorem higsonPullbackAlgHom_sub_mem_higsonVanishingIdeal (𝕜 : Type*) [NormedField 𝕜]
    {X Y : Type*} [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]
    {φ ψ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hclose : IsCoarselyClose φ ψ) (f : higsonSubalgebra Y 𝕜) :
    higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f -
      higsonPullbackAlgHom 𝕜 hψ_cont hψ_coarse f ∈ higsonVanishingIdeal X 𝕜 :=
  vanishesAtCoarseInfinity_sub_comp_of_isCoarseMap_of_isCoarselyClose
    hφ_cont hφ_coarse hψ_cont hψ_coarse hclose (mem_higsonSubalgebra_iff.mp f.property)

/-- Complex $*$-algebra counterpart of `higsonPullbackAlgHom_sub_mem_higsonVanishingIdeal`. -/
theorem higsonPullbackStarAlgHom_sub_mem_higsonStarVanishingIdeal {X Y : Type*}
    [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y] {φ ψ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hclose : IsCoarselyClose φ ψ) (f : higsonStarSubalgebra Y) :
    higsonPullbackStarAlgHom hφ_cont hφ_coarse f -
      higsonPullbackStarAlgHom hψ_cont hψ_coarse f ∈ higsonStarVanishingIdeal X :=
  vanishesAtCoarseInfinity_sub_comp_of_isCoarseMap_of_isCoarselyClose
    hφ_cont hφ_coarse hψ_cont hψ_coarse hclose (mem_higsonStarSubalgebra_iff.mp f.property)

/-- Coarsely close continuous coarse maps induce identical quotient algebra homomorphisms
$C_h(Y, \mathbb{K}) / C_0^{\mathcal{E}}(Y, \mathbb{K}) \to
C_h(X, \mathbb{K}) / C_0^{\mathcal{E}}(X, \mathbb{K})$. -/
theorem higsonCoronaPullbackAlgHom_eq_of_isCoarselyClose (𝕜 : Type*) [NormedField 𝕜]
    {X Y : Type*} [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]
    {φ ψ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hclose : IsCoarselyClose φ ψ) :
    higsonCoronaPullbackAlgHom 𝕜 hφ_cont hφ_coarse =
      higsonCoronaPullbackAlgHom 𝕜 hψ_cont hψ_coarse := by
  ext ⟨f⟩
  change Ideal.Quotient.mk (higsonVanishingIdeal X 𝕜) (higsonPullbackAlgHom 𝕜 hφ_cont hφ_coarse f) =
    Ideal.Quotient.mk (higsonVanishingIdeal X 𝕜) (higsonPullbackAlgHom 𝕜 hψ_cont hψ_coarse f)
  exact Ideal.Quotient.eq.mpr
    (higsonPullbackAlgHom_sub_mem_higsonVanishingIdeal 𝕜 hφ_cont hφ_coarse hψ_cont hψ_coarse
      hclose f)
end ClosenessInvariance

/-! ### Gelfand extension and Hausdorff compactification of proper coarse spaces -/

section UnconditionalExtensionAndDensity

variable {X Y : Type*} [TopologicalSpace X] [CoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y]

/-- Continuous extension $\widetilde{f} \in C(\mathfrak{M}_h(X), \mathbb{C})$ of a complex Higson
function `f : higsonStarSubalgebra X`, defined via `gelfandStarTransform`. -/
def higsonExtension (f : higsonStarSubalgebra X) : C(HigsonCompactification X, ℂ) :=
  gelfandStarTransform (higsonStarSubalgebra X) f

theorem higsonExtension_def (f : higsonStarSubalgebra X) :
    higsonExtension f = gelfandStarTransform (higsonStarSubalgebra X) f := rfl

@[simp, grind =] theorem higsonExtension_apply (f : higsonStarSubalgebra X)
    (χ : HigsonCompactification X) : higsonExtension f χ = χ f := rfl

@[simp, grind =] theorem higsonExtension_higsonUnit (f : higsonStarSubalgebra X) (x : X) :
    higsonExtension f (higsonUnit x) = (f : X →ᵇ ℂ) x := rfl

/-- Precomposing `higsonExtension f` with `higsonEvalMap X` recovers `f` as a continuous
complex-valued function on `X`. -/
theorem higsonExtension_comp_higsonEvalMap (f : higsonStarSubalgebra X) :
    (higsonExtension f).comp (higsonEvalMap X) = (f : X →ᵇ ℂ).toContinuousMap := rfl

/-- `CoarseSpace.higsonExtension` preserves supremum norms (`‖higsonExtension f‖ = ‖f‖`). -/
theorem norm_higsonExtension (f : higsonStarSubalgebra X) : ‖higsonExtension f‖ = ‖f‖ :=
  StarAlgEquiv.norm_map (gelfandStarTransform (higsonStarSubalgebra X)) f

/-- Naturality of `higsonExtension` with respect to `higsonPullbackStarAlgHom` and
`higsonCompactificationMap`. -/
theorem higsonExtension_higsonPullbackStarAlgHom {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (f : higsonStarSubalgebra Y) :
    higsonExtension (higsonPullbackStarAlgHom hφ_cont hφ_coarse f) =
      (higsonExtension f).comp (higsonCompactificationMap hφ_cont hφ_coarse) := rfl

/-- On any topological coarse space `X`, `higsonUnit : X → HigsonCompactification X` has dense
range in `HigsonCompactification X`. -/
theorem denseRange_higsonUnit : DenseRange (higsonUnit (X := X)) := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun χ ↦ ?_
  by_contra hχ
  obtain ⟨g₀, hg₀_cl, hg₀_χ, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_singleton (Set.disjoint_singleton_right.mpr hχ)
  let g : C(HigsonCompactification X, ℂ) :=
    ⟨Complex.ofReal ∘ g₀, Complex.continuous_ofReal.comp g₀.continuous⟩
  let f : higsonStarSubalgebra X := (gelfandStarTransform (higsonStarSubalgebra X)).symm g
  have hf_ext : higsonExtension f = g :=
    (gelfandStarTransform (higsonStarSubalgebra X)).apply_symm_apply g
  have hf_zero : f = 0 := by
    ext x
    have hgx : g (higsonUnit x) = 0 := by
      change (g₀ (higsonUnit x) : ℂ) = 0
      rw [hg₀_cl (subset_closure (mem_range_self x)), Pi.zero_apply, Complex.ofReal_zero]
    rw [← higsonExtension_higsonUnit, hf_ext, hgx]; rfl
  have hgχ_one : g χ = 1 := by
    change (g₀ χ : ℂ) = 1; rw [hg₀_χ (mem_singleton χ), Pi.one_apply, Complex.ofReal_one]
  have hgχ_zero : g χ = 0 := by
    rw [← hf_ext, hf_zero, higsonExtension_def, map_zero, zero_apply]
  exact one_ne_zero (hgχ_one.symm.trans hgχ_zero)

/-- Uniqueness of continuous extensions across `higsonUnit`: any `g ∈ C(HigsonCompactification X,
ℂ)` satisfying `g (higsonUnit x) = f x` for all `x : X` equals `higsonExtension f`. -/
theorem eq_higsonExtension_of_comp_higsonUnit {f : higsonStarSubalgebra X}
    {g : C(HigsonCompactification X, ℂ)} (hg : ∀ x : X, g (higsonUnit x) = (f : X →ᵇ ℂ) x) :
    g = higsonExtension f :=
  DFunLike.coe_injective <| g.continuous.ext_on denseRange_higsonUnit
    (higsonExtension f).continuous fun _ ⟨x, hx⟩ ↦
      hx ▸ (hg x).trans (higsonExtension_higsonUnit f x).symm

/-- **Extension characterization of Higson functions**: a bounded continuous function `f : X →ᵇ ℂ`
is a Higson function if and only if it admits a continuous extension across
`higsonUnit : X → HigsonCompactification X`. -/
theorem isHigsonFunction_iff_exists_continuous_extension {f : X →ᵇ ℂ} :
    IsHigsonFunction f ↔ ∃ g : C(HigsonCompactification X, ℂ), ∀ x : X, g (higsonUnit x) = f x := by
  refine ⟨fun hf ↦ ⟨higsonExtension ⟨f, hf⟩, fun _ ↦ rfl⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  let h : higsonStarSubalgebra X := (gelfandStarTransform (higsonStarSubalgebra X)).symm g
  have hh_ext : higsonExtension h = g :=
    (gelfandStarTransform (higsonStarSubalgebra X)).apply_symm_apply g
  have hfh : f = (h : X →ᵇ ℂ) := by ext x; rw [← hg x, ← hh_ext, higsonExtension_higsonUnit]
  exact hfh ▸ mem_higsonStarSubalgebra_iff.mp h.property

/-- A bounded continuous function `f : X →ᵇ ℂ` belongs to `higsonStarSubalgebra X` if and only if
there exists a unique `g : C(HigsonCompactification X, ℂ)` extending `f` along `higsonUnit`. -/
theorem mem_higsonStarSubalgebra_iff_exists_unique_extension {f : X →ᵇ ℂ} :
    f ∈ higsonStarSubalgebra X ↔
      ∃! g : C(HigsonCompactification X, ℂ), ∀ x : X, g (higsonUnit x) = f x := by
  rw [mem_higsonStarSubalgebra_iff]
  refine ⟨fun hf ↦ ⟨higsonExtension ⟨f, hf⟩, fun _ ↦ rfl,
      fun _ hg ↦ eq_higsonExtension_of_comp_higsonUnit (f := ⟨f, hf⟩) hg⟩,
    fun ⟨g, hg, _⟩ ↦ isHigsonFunction_iff_exists_continuous_extension.mpr ⟨g, hg⟩⟩
end UnconditionalExtensionAndDensity

section ProperVanishingAndClosenessOnCorona

/-- On a proper topological coarse space `X`, the continuous extension `higsonExtension f` of any
`f ∈ higsonStarVanishingIdeal X` vanishes identically on `higsonCorona X`. -/
theorem higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] {f : higsonStarSubalgebra X}
    (hf : f ∈ higsonStarVanishingIdeal X) {χ : HigsonCompactification X}
    (hχ : χ ∈ higsonCorona X) : higsonExtension f χ = 0 := by
  by_contra hne
  have hpos : 0 < ‖higsonExtension f χ‖ := norm_pos_iff.mpr hne
  obtain ⟨B, hB, hBε⟩ :=
    vanishesAtCoarseInfinity_iff_forall_pos.mp (mem_higsonStarVanishingIdeal_iff.mp hf)
      (‖higsonExtension f χ‖ / 2) (half_pos hpos)
  obtain ⟨K, hK, hBK⟩ := IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hB
  have hclK : IsClosed (higsonUnit (X := X) '' K) := (hK.image continuous_higsonUnit).isClosed
  have huniv : higsonUnit (X := X) '' K ∪ closure (higsonUnit (X := X) '' Kᶜ) = Set.univ := by
    rw [← hclK.closure_eq, ← closure_union, ← image_union, union_compl_self, image_univ,
      denseRange_higsonUnit.closure_range]
  have hχ_cl : χ ∈ closure (higsonUnit (X := X) '' Kᶜ) :=
    (huniv.symm ▸ mem_univ χ).resolve_left fun hmem ↦
      (mem_higsonCorona_iff.mp hχ) (image_subset_range _ _ hmem)
  have hS_closed : IsClosed
      {ξ : HigsonCompactification X | ‖higsonExtension f ξ‖ ≤ ‖higsonExtension f χ‖ / 2} :=
    isClosed_le (higsonExtension f).continuous.norm continuous_const
  have hsub : higsonUnit (X := X) '' Kᶜ ⊆
      {ξ : HigsonCompactification X | ‖higsonExtension f ξ‖ ≤ ‖higsonExtension f χ‖ / 2} := by
    rintro _ ⟨x, hxK, rfl⟩
    change ‖higsonExtension f (higsonUnit x)‖ ≤ ‖higsonExtension f χ‖ / 2
    rw [higsonExtension_higsonUnit]; exact (hBε x fun hxB ↦ hxK (hBK hxB)).le
  have hle : ‖higsonExtension f χ‖ ≤ ‖higsonExtension f χ‖ / 2 :=
    hS_closed.closure_subset_iff.mpr hsub hχ_cl
  linarith

/-- On a proper topological coarse space `X`, coarsely close continuous coarse maps `φ, ψ : X → Y`
induce dual maps agreeing at every point of `higsonCorona X`. -/
theorem eqOn_higsonCorona_of_isCoarselyClose {X Y : Type*} [TopologicalSpace X] [CoarseSpace X]
    [IsProperCoarseSpace X] [TopologicalSpace Y] [CoarseSpace Y] {φ ψ : X → Y}
    (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) (hψ_cont : Continuous ψ)
    (hψ_coarse : IsCoarseMap ψ) (hclose : IsCoarselyClose φ ψ) :
    Set.EqOn (higsonCompactificationMap hφ_cont hφ_coarse)
      (higsonCompactificationMap hψ_cont hψ_coarse) (higsonCorona X) := by
  intro χ hχ; ext f
  have hmem := higsonPullbackStarAlgHom_sub_mem_higsonStarVanishingIdeal
    hφ_cont hφ_coarse hψ_cont hψ_coarse hclose f
  have hzero := higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal hmem hχ
  rwa [higsonExtension_apply, map_sub, sub_eq_zero] at hzero
end ProperVanishingAndClosenessOnCorona

section LocallyCompactHausdorffProper

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [CoarseSpace X]
  [IsProperCoarseSpace X]

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonUnit` is injective. -/
theorem injective_higsonUnit : Function.Injective (higsonUnit (X := X)) := by
  intro x y hxy; by_contra hne
  obtain ⟨θ, hθV, -, hθx, hθy, -, -⟩ := exists_vanishesAtCoarseInfinity_one_zero_complex
    (K := {x}) (U := {y}ᶜ) isCompact_singleton isOpen_compl_singleton (singleton_subset_iff.mpr hne)
  let θ' : higsonStarSubalgebra X := ⟨θ, hθV.isHigsonFunction⟩
  have hx1 : higsonUnit x θ' = 1 := hθx x (mem_singleton x)
  have hy0 : higsonUnit y θ' = 0 := hθy y (not_not.mpr (mem_singleton y))
  exact one_ne_zero (hx1.symm.trans ((congrArg (fun χ ↦ χ θ') hxy).trans hy0))

@[simp, grind =] theorem higsonUnit_inj {x y : X} :
    higsonUnit x = higsonUnit y ↔ x = y := injective_higsonUnit.eq_iff

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonUnit` is topologically
inducing. -/
theorem isInducing_higsonUnit : IsInducing (higsonUnit (X := X)) := by
  rw [isInducing_iff_nhds]; intro x
  refine le_antisymm (continuous_higsonUnit.tendsto x).le_comap fun s hs ↦ ?_
  obtain ⟨U, hUs, hU_open, hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨θ, hθV, -, hθx, hθU, -, -⟩ := exists_vanishesAtCoarseInfinity_one_zero_complex
    (K := {x}) (U := U) isCompact_singleton hU_open (singleton_subset_iff.mpr hxU)
  let θ' : higsonStarSubalgebra X := ⟨θ, hθV.isHigsonFunction⟩
  let W : Set (HigsonCompactification X) := {χ | (1 : ℝ) / 2 < ‖higsonExtension θ' χ‖}
  have hW_open : IsOpen W := isOpen_lt continuous_const (higsonExtension θ').continuous.norm
  have hxW : higsonUnit x ∈ W := by
    change (1 : ℝ) / 2 < ‖higsonExtension θ' (higsonUnit x)‖
    rw [higsonExtension_higsonUnit]
    have hx1 : θ x = 1 := hθx x (mem_singleton x); rw [hx1, norm_one]; norm_num
  refine Filter.mem_comap.mpr ⟨W, hW_open.mem_nhds hxW, fun z hzW ↦ hUs ?_⟩
  by_contra hzU
  have hz_lt : (1 : ℝ) / 2 < ‖higsonExtension θ' (higsonUnit z)‖ := hzW
  rw [higsonExtension_higsonUnit] at hz_lt; change (1 : ℝ) / 2 < ‖θ z‖ at hz_lt
  rw [hθU z hzU, norm_zero] at hz_lt; linarith

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonUnit` is a topological
embedding. -/
theorem isEmbedding_higsonUnit : IsEmbedding (higsonUnit (X := X)) :=
  ⟨isInducing_higsonUnit, injective_higsonUnit⟩

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonUnit` is a dense topological
embedding into `HigsonCompactification X`. -/
theorem isDenseEmbedding_higsonUnit : IsDenseEmbedding (higsonUnit (X := X)) :=
  { isEmbedding_higsonUnit with dense := denseRange_higsonUnit }

/-- **Higson Hausdorff compactification theorem**: on a locally compact Hausdorff proper coarse
space `X`, `higsonUnit : X → HigsonCompactification X` is a Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_higsonUnit :
    TopologicalSpace.IsHausdorffCompactification (higsonUnit (X := X)) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_higsonUnit⟩

end LocallyCompactHausdorffProper

/-- Bundled `TopologicalSpace.HausdorffCompactification X` given by
`(HigsonCompactification X, higsonUnit)` on a locally compact Hausdorff proper coarse space `X`. -/
def higsonHausdorffCompactification (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X] :
    TopologicalSpace.HausdorffCompactification X :=
  .ofIsHausdorffCompactification (isHausdorffCompactification_higsonUnit (X := X))

theorem higsonHausdorffCompactification_def (X : Type u) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X] :
    higsonHausdorffCompactification X = .ofIsHausdorffCompactification
      (isHausdorffCompactification_higsonUnit (X := X)) := rfl

section LocallyCompactHausdorffProperCorona
variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [CoarseSpace X]
  [IsProperCoarseSpace X]
@[simp] theorem emb_higsonHausdorffCompactification :
    (higsonHausdorffCompactification X).emb = higsonUnit (X := X) := rfl

@[simp] theorem remainder_higsonHausdorffCompactification :
    (higsonHausdorffCompactification X).remainder = higsonCorona X := rfl

/-- On a locally compact Hausdorff proper coarse space `X`, `Set.range higsonUnit` is open in
`HigsonCompactification X`. -/
theorem isOpen_range_higsonUnit : IsOpen (Set.range (higsonUnit (X := X))) :=
  (isHausdorffCompactification_higsonUnit (X := X)).isOpen_range_iff_locallyCompactSpace.mpr
    inferInstance

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonUnit` is an open topological
embedding. -/
theorem isOpenEmbedding_higsonUnit : IsOpenEmbedding (higsonUnit (X := X)) :=
  ⟨isEmbedding_higsonUnit, isOpen_range_higsonUnit⟩

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonCorona X` is closed in
`HigsonCompactification X`. -/
theorem isClosed_higsonCorona : IsClosed (higsonCorona X) :=
  (isHausdorffCompactification_higsonUnit (X := X)).locallyCompactSpace_iff_isClosed_remainder.mp
    inferInstance

/-- On a locally compact Hausdorff proper coarse space `X`, `higsonCorona X` is compact. -/
theorem isCompact_higsonCorona : IsCompact (higsonCorona X) := isClosed_higsonCorona.isCompact

/-- On a locally compact Hausdorff proper coarse space `X`, any `f : higsonStarSubalgebra X` whose
extension vanishes on `higsonCorona X` belongs to `higsonStarVanishingIdeal X`. -/
theorem mem_higsonStarVanishingIdeal_of_eqOn_higsonCorona_zero {f : higsonStarSubalgebra X}
    (hf : Set.EqOn (higsonExtension f) 0 (higsonCorona X)) :
    f ∈ higsonStarVanishingIdeal X := by
  rw [mem_higsonStarVanishingIdeal_iff, vanishesAtCoarseInfinity_iff_forall_pos]; intro ε hε
  let Z : Set (HigsonCompactification X) := {ξ | ε ≤ ‖higsonExtension f ξ‖}
  have hZ_compact : IsCompact Z :=
    (isClosed_le continuous_const (higsonExtension f).continuous.norm).isCompact
  have hZ_sub : Z ⊆ Set.range (higsonUnit (X := X)) := fun ξ hξ ↦ by
    by_contra hnot
    have h0 : higsonExtension f ξ = 0 := hf (mem_higsonCorona_iff.mpr hnot)
    have hle : ε ≤ ‖higsonExtension f ξ‖ := hξ; rw [h0, norm_zero] at hle; linarith
  have hK_compact : IsCompact (higsonUnit (X := X) ⁻¹' Z) := by
    rw [isInducing_higsonUnit.isCompact_iff, Set.image_preimage_eq_of_subset hZ_sub]
    exact hZ_compact
  refine ⟨higsonUnit (X := X) ⁻¹' Z, hK_compact.isCoarseBounded, fun x hx ↦ ?_⟩
  have hlt : ¬ ε ≤ ‖higsonExtension f (higsonUnit x)‖ := hx
  rwa [higsonExtension_higsonUnit, not_le] at hlt

/-- **Corona zero-locus characterization of $C_0^{\mathcal{E}}(X, \mathbb{C})$**: on a locally
compact Hausdorff proper coarse space `X`, `f ∈ higsonStarVanishingIdeal X` holds if and only if
`higsonExtension f` vanishes identically on `higsonCorona X`. -/
theorem mem_higsonStarVanishingIdeal_iff_eqOn_higsonCorona_zero {f : higsonStarSubalgebra X} :
    f ∈ higsonStarVanishingIdeal X ↔ Set.EqOn (higsonExtension f) 0 (higsonCorona X) :=
  ⟨fun hf _ hχ ↦ higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal hf hχ,
    mem_higsonStarVanishingIdeal_of_eqOn_higsonCorona_zero⟩

/-- Pointwise quantifier form of `mem_higsonStarVanishingIdeal_iff_eqOn_higsonCorona_zero`. -/
theorem vanishesAtCoarseInfinity_iff_forall_higsonCorona {f : higsonStarSubalgebra X} :
    VanishesAtCoarseInfinity (f : X →ᵇ ℂ) ↔ ∀ χ ∈ higsonCorona X, higsonExtension f χ = 0 := by
  rw [← mem_higsonStarVanishingIdeal_iff, mem_higsonStarVanishingIdeal_iff_eqOn_higsonCorona_zero]
  rfl
end LocallyCompactHausdorffProperCorona

section CoronaFunctoriality

/-- Every continuous coarse map `φ : X → Y` from a proper coarse space `X` into a locally compact
Hausdorff proper coarse space `Y` sends `higsonCorona X` into `higsonCorona Y`. -/
theorem higsonCompactificationMap_mapsTo_higsonCorona {X Y : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [CoarseSpace Y] [IsProperCoarseSpace Y] {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    Set.MapsTo (higsonCompactificationMap hφ_cont hφ_coarse) (higsonCorona X) (higsonCorona Y) := by
  intro χ hχ; rw [mem_higsonCorona_iff]; rintro ⟨y, hy⟩
  obtain ⟨θ, hθV, -, hθy, -, -, -⟩ := exists_vanishesAtCoarseInfinity_one_zero_complex
    (K := {y}) (U := Set.univ) isCompact_singleton isOpen_univ (subset_univ _)
  let θ' : higsonStarSubalgebra Y := ⟨θ, hθV.isHigsonFunction⟩
  have h0 : higsonExtension (higsonPullbackStarAlgHom hφ_cont hφ_coarse θ') χ = 0 :=
    higsonExtension_eq_zero_of_mem_higsonStarVanishingIdeal
      (higsonPullbackStarAlgHom_mem_higsonStarVanishingIdeal hφ_cont hφ_coarse hθV) hχ
  have h1 : higsonExtension (higsonPullbackStarAlgHom hφ_cont hφ_coarse θ') χ = 1 := by
    change higsonCompactificationMap hφ_cont hφ_coarse χ θ' = 1
    rw [← hy, higsonUnit_apply]; exact hθy y (mem_singleton y)
  exact one_ne_zero (h1.symm.trans h0)

/-- Induced continuous map $\nu \varphi : C(\nu X, \nu Y)$ between Higson coronas of locally
compact Hausdorff proper coarse spaces. -/
def higsonCoronaMap {X Y : Type*} [TopologicalSpace X] [CoarseSpace X] [IsProperCoarseSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [CoarseSpace Y]
    [IsProperCoarseSpace Y] {φ : X → Y} (hφ_cont : Continuous φ) (hφ_coarse : IsCoarseMap φ) :
    C(higsonCorona X, higsonCorona Y) where
  toFun χ := ⟨higsonCompactificationMap hφ_cont hφ_coarse χ.val,
    higsonCompactificationMap_mapsTo_higsonCorona hφ_cont hφ_coarse χ.property⟩
  continuous_toFun :=
    ((higsonCompactificationMap hφ_cont hφ_coarse).continuous.comp
      continuous_subtypeVal).subtype_mk _

section CoronaMapAPI
variable {X Y : Type*} [TopologicalSpace X] [CoarseSpace X] [IsProperCoarseSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [CoarseSpace Y] [IsProperCoarseSpace Y]

@[simp, grind =] theorem coe_higsonCoronaMap_apply {φ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (χ : higsonCorona X) :
    (higsonCoronaMap hφ_cont hφ_coarse χ : HigsonCompactification Y) =
      higsonCompactificationMap hφ_cont hφ_coarse χ.val := rfl
end CoronaMapAPI

@[simp] theorem higsonCoronaMap_id {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X] :
    higsonCoronaMap (X := X) (Y := X) continuous_id IsCoarseMap.id =
      ContinuousMap.id (higsonCorona X) := by
  ext χ f
  change higsonCompactificationMap continuous_id IsCoarseMap.id χ.val f = χ.val f
  rw [higsonCompactificationMap_id, ContinuousMap.id_apply]

/-- Covariant functoriality of `higsonCoronaMap` under composition of continuous coarse maps
between proper coarse spaces (with locally compact Hausdorff codomains). -/
theorem higsonCoronaMap_comp {X Y Z : Type*} [TopologicalSpace X] [CoarseSpace X]
    [IsProperCoarseSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [CoarseSpace Y] [IsProperCoarseSpace Y] [TopologicalSpace Z] [LocallyCompactSpace Z]
    [T2Space Z] [CoarseSpace Z] [IsProperCoarseSpace Z] {ψ : Y → Z} {φ : X → Y}
    (hψ_cont : Continuous ψ) (hψ_coarse : IsCoarseMap ψ) (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) :
    higsonCoronaMap (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) =
      (higsonCoronaMap hψ_cont hψ_coarse).comp (higsonCoronaMap hφ_cont hφ_coarse) := by
  ext χ f
  change higsonCompactificationMap (hψ_cont.comp hφ_cont) (hψ_coarse.comp hφ_coarse) χ.val f =
    higsonCompactificationMap hψ_cont hψ_coarse
      (higsonCompactificationMap hφ_cont hφ_coarse χ.val) f
  rw [higsonCompactificationMap_comp, ContinuousMap.comp_apply]

/-- Coarsely close continuous coarse maps induce identical continuous maps on Higson coronas. -/
theorem higsonCoronaMap_eq_of_isCoarselyClose {X Y : Type*} [TopologicalSpace X] [CoarseSpace X]
    [IsProperCoarseSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    [CoarseSpace Y] [IsProperCoarseSpace Y] {φ ψ : X → Y} (hφ_cont : Continuous φ)
    (hφ_coarse : IsCoarseMap φ) (hψ_cont : Continuous ψ) (hψ_coarse : IsCoarseMap ψ)
    (hclose : IsCoarselyClose φ ψ) :
    higsonCoronaMap hφ_cont hφ_coarse = higsonCoronaMap hψ_cont hψ_coarse := by
  ext χ f
  change (higsonCompactificationMap hφ_cont hφ_coarse χ.val) f =
    (higsonCompactificationMap hψ_cont hψ_coarse χ.val) f
  rw [eqOn_higsonCorona_of_isCoarselyClose hφ_cont hφ_coarse hψ_cont hψ_coarse hclose χ.property]
end CoronaFunctoriality

/-! ### Compact emptiness witness and nontriviality of the Higson corona of `ℝ` -/

section CompactEmptyCorona

section CompactSpaceCorona
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CoarseSpace X]
  [IsProperCoarseSpace X]

/-- On an already-compact Hausdorff proper coarse space `X`, `higsonUnit` is surjective. -/
theorem range_higsonUnit_eq_univ_of_compactSpace : Set.range (higsonUnit (X := X)) = Set.univ :=
  (isHausdorffCompactification_higsonUnit (X := X)).range_eq_univ_of_compactSpace

/-- **Negative witness (empty corona on compact proper spaces)**: every compact Hausdorff proper
coarse space has empty Higson corona. -/
theorem higsonCorona_eq_empty_of_compactSpace : higsonCorona X = ∅ :=
  (isHausdorffCompactification_higsonUnit (X := X)).remainder_eq_empty_of_compactSpace
end CompactSpaceCorona

/-- Concrete `[Nontrivial]` negative witness: `Set.Icc (0 : ℝ) 1` with its metric coarse structure
has empty Higson corona. -/
theorem higsonCorona_unitInterval_eq_empty :
    @higsonCorona (Set.Icc (0 : ℝ) 1) _ (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) = ∅ :=
  @higsonCorona_eq_empty_of_compactSpace (Set.Icc (0 : ℝ) 1) _ _ _ (ofPseudoMetricSpace _)
    (isProperCoarseSpace_ofPseudoMetricSpace _)
end CompactEmptyCorona

section ClusterPointsAndRealCorona

/-- If `χ` is a cluster point of `Filter.map higsonUnit F` and `f : higsonStarSubalgebra X` tends to
`c : ℂ` along `F`, then `higsonExtension f χ = c`. -/
theorem higsonExtension_eq_of_clusterPt_map_higsonUnit {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] {F : Filter X} {χ : HigsonCompactification X}
    (hχ : ClusterPt χ (Filter.map (higsonUnit (X := X)) F)) {f : higsonStarSubalgebra X} {c : ℂ}
    (hf : Tendsto ((f : X →ᵇ ℂ) : X → ℂ) F (𝓝 c)) : higsonExtension f χ = c := by
  have hf_comp : Tendsto (higsonExtension f ∘ higsonUnit (X := X)) F (𝓝 c) := by
    simpa only [Function.comp_def, higsonExtension_higsonUnit] using hf
  have h₁ : Tendsto (higsonExtension f) (𝓝 χ ⊓ Filter.map (higsonUnit (X := X)) F)
      (𝓝 (higsonExtension f χ)) :=
    ((higsonExtension f).continuous.tendsto χ).mono_left inf_le_left
  have h₂ : Tendsto (higsonExtension f) (𝓝 χ ⊓ Filter.map (higsonUnit (X := X)) F) (𝓝 c) :=
    (Filter.tendsto_map'_iff.mpr hf_comp).mono_left inf_le_right
  exact @tendsto_nhds_unique ℂ _ _ _ _ (𝓝 χ ⊓ Filter.map (higsonUnit (X := X)) F) _ _ hχ.neBot h₁ h₂

/-- On a locally compact Hausdorff proper coarse space `X`, any cluster point of
`Filter.map higsonUnit F` for a filter `F ≤ cobounded X` belongs to `higsonCorona X`. -/
theorem clusterPt_mem_higsonCorona_of_le_cobounded {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X] {F : Filter X}
    (hF : F ≤ cobounded X) {χ : HigsonCompactification X}
    (hχ : ClusterPt χ (Filter.map (higsonUnit (X := X)) F)) : χ ∈ higsonCorona X := by
  rw [mem_higsonCorona_iff]; rintro ⟨x₀, rfl⟩
  obtain ⟨θ, hθV, -, hθx₀, -, -, -⟩ := exists_vanishesAtCoarseInfinity_one_zero_complex
    (K := {x₀}) (U := Set.univ) isCompact_singleton isOpen_univ (subset_univ _)
  let θ' : higsonStarSubalgebra X := ⟨θ, hθV.isHigsonFunction⟩
  have hzero : higsonExtension θ' (higsonUnit x₀) = 0 :=
    higsonExtension_eq_of_clusterPt_map_higsonUnit hχ
      (((vanishesAtCoarseInfinity_def θ).mp hθV).mono_left hF)
  have hone : higsonExtension θ' (higsonUnit x₀) = 1 := by
    rw [higsonExtension_higsonUnit]; exact hθx₀ x₀ (mem_singleton x₀)
  exact one_ne_zero (hone.symm.trans hzero)

/-- For any nontrivial filter `F ≤ cobounded X` on a locally compact Hausdorff proper coarse space
`X`, if `f : higsonStarSubalgebra X` tends to `c : ℂ` along `F`, there exists `χ ∈ higsonCorona X`
with `higsonExtension f χ = c`. -/
theorem exists_mem_higsonCorona_higsonExtension_eq_of_tendsto {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X] {F : Filter X}
    [F.NeBot] (hF : F ≤ cobounded X) {f : higsonStarSubalgebra X} {c : ℂ}
    (hf : Tendsto ((f : X →ᵇ ℂ) : X → ℂ) F (𝓝 c)) :
    ∃ χ ∈ higsonCorona X, higsonExtension f χ = c := by
  obtain ⟨χ, hχ⟩ := exists_clusterPt_of_compactSpace (Filter.map (higsonUnit (X := X)) F)
  exact ⟨χ, clusterPt_mem_higsonCorona_of_le_cobounded hF hχ,
    higsonExtension_eq_of_clusterPt_map_higsonUnit hχ hf⟩

/-- `Filter.atTop` on `ℝ` is finer than `@cobounded ℝ (ofPseudoMetricSpace ℝ)`. -/
theorem atTop_le_cobounded_real :
    (Filter.atTop : Filter ℝ) ≤ @cobounded ℝ (ofPseudoMetricSpace ℝ) := by
  intro s hs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (isBounded_ofPseudoMetricSpace_iff.mp ((@mem_cobounded_iff ℝ (ofPseudoMetricSpace ℝ) s).mp hs))
  filter_upwards [eventually_gt_atTop (max 0 R)] with x hx; by_contra hxs
  have hball : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hxs)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (lt_of_le_of_lt (le_max_left 0 R) hx))]
    at hball
  linarith [lt_of_le_of_lt (le_max_right 0 R) hx]

/-- `Filter.atBot` on `ℝ` is finer than `@cobounded ℝ (ofPseudoMetricSpace ℝ)`. -/
theorem atBot_le_cobounded_real :
    (Filter.atBot : Filter ℝ) ≤ @cobounded ℝ (ofPseudoMetricSpace ℝ) := by
  intro s hs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (isBounded_ofPseudoMetricSpace_iff.mp ((@mem_cobounded_iff ℝ (ofPseudoMetricSpace ℝ) s).mp hs))
  filter_upwards [eventually_lt_atBot (-max 0 R)] with x hx; by_contra hxs
  have hball : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hxs)
  have hx0 : x ≤ 0 := le_of_lt (lt_of_lt_of_le hx (by linarith [le_max_left 0 R]))
  rw [Real.dist_eq, sub_zero, abs_of_nonpos hx0] at hball
  linarith [lt_of_lt_of_le hx (neg_le_neg (le_max_right 0 R))]

/-- **Existence of two distinct points in the Higson corona of `ℝ`**: cluster points at `+∞` and
`-∞` are separated by `realSignedRatioComplex` ($\widetilde{\sigma}(\chi_1) = 1 \ne -1 =
\widetilde{\sigma}(\chi_2)$). -/
theorem exists_pair_mem_higsonCorona_real :
    ∃ χ₁ χ₂ : @HigsonCompactification ℝ _ (ofPseudoMetricSpace ℝ),
      χ₁ ∈ @higsonCorona ℝ _ (ofPseudoMetricSpace ℝ) ∧
        χ₂ ∈ @higsonCorona ℝ _ (ofPseudoMetricSpace ℝ) ∧ χ₁ ≠ χ₂ := by
  let σ : @higsonStarSubalgebra ℝ _ (ofPseudoMetricSpace ℝ) :=
    ⟨realSignedRatioComplex, realSignedRatioComplex_mem_higsonStarSubalgebra⟩
  obtain ⟨χ₁, hχ₁, hσ₁⟩ := @exists_mem_higsonCorona_higsonExtension_eq_of_tendsto ℝ _ _ _
    (ofPseudoMetricSpace ℝ) isProperCoarseSpace_real Filter.atTop _ atTop_le_cobounded_real σ 1
    tendsto_realSignedRatioComplex_atTop
  obtain ⟨χ₂, hχ₂, hσ₂⟩ := @exists_mem_higsonCorona_higsonExtension_eq_of_tendsto ℝ _ _ _
    (ofPseudoMetricSpace ℝ) isProperCoarseSpace_real Filter.atBot _ atBot_le_cobounded_real σ (-1)
    tendsto_realSignedRatioComplex_atBot
  refine ⟨χ₁, χ₂, hχ₁, hχ₂, fun heq ↦ ?_⟩
  have h1 : (1 : ℂ) = -1 := hσ₁.symm.trans
    ((congrArg (@higsonExtension ℝ _ (ofPseudoMetricSpace ℝ) σ) heq).trans hσ₂)
  have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re h1
  linarith

/-- **Nontriviality of the Higson corona of `ℝ`** under `CoarseSpace.ofPseudoMetricSpace ℝ`. -/
theorem nontrivial_higsonCorona_real :
    Nontrivial (@higsonCorona ℝ _ (ofPseudoMetricSpace ℝ)) := by
  obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hne⟩ := exists_pair_mem_higsonCorona_real
  exact ⟨⟨χ₁, hχ₁⟩, ⟨χ₂, hχ₂⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- The Higson corona of `ℝ` under `ofPseudoMetricSpace ℝ` has extended cardinality `≥ 2`. -/
theorem two_le_encard_higsonCorona_real :
    2 ≤ (@higsonCorona ℝ _ (ofPseudoMetricSpace ℝ)).encard := by
  obtain ⟨χ₁, χ₂, hχ₁, hχ₂, hne⟩ := exists_pair_mem_higsonCorona_real
  exact Order.add_one_le_of_lt (Set.one_lt_encard_iff.mpr ⟨χ₁, χ₂, hχ₁, hχ₂, hne⟩)
end ClusterPointsAndRealCorona
end CoarseSpace
