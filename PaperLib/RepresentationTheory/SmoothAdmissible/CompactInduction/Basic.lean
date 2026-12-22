module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic

/-!
# Smooth Induction, Compact Smooth Induction, and Right Frobenius Reciprocity

This module develops the foundational theory of smooth induction and compact smooth induction for
representations of topological groups, establishing their functoriality, smoothness, cocompact
equality, and Right Frobenius Reciprocity.

Given a topological group `G`, a subgroup `H`, and a `k`-linear representation `σ` of `H` on `W`,
`Representation.smoothInd H σ` acts by right translation on right-smooth `H`-equivariant functions
`G → W`, while `Representation.compactSmoothInd H σ` restricts to functions whose support is
compact modulo `H`. Both are smooth representations of `G` and coincide whenever `G = H * C` for
compact `C ⊆ G` (in particular, when `G` is compact or `H` has finite index). Evaluation at
`1 : G` gives Right Frobenius Reciprocity from smooth `G`-representations into `smoothInd H σ`.

## Main declarations

* `Representation.smoothIndSubmodule`, `Representation.smoothInd`,
  `Representation.IntertwiningMap.smoothIndMap`: underlying `k`-submodule, smooth representation,
  and functoriality of smooth induction `Ind_H^G(σ)`.
* `Representation.compactSmoothIndSubmodule`, `Representation.compactSmoothInd`,
  `Representation.compactSmoothIndInclusion`,
  `Representation.IntertwiningMap.compactSmoothIndMap`: underlying `k`-submodule, representation,
  canonical `G`-equivariant inclusion into `smoothInd H σ`, and functoriality of `c-Ind_H^G(σ)`.
* `Representation.isSmooth_smoothInd`, `Representation.isSmooth_compactSmoothInd`,
  `Representation.compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact`,
  `Representation.compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_compactSpace`,
  `Representation.compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_finiteIndex`,
  `Representation.compactSmoothIndEquivSmoothIndOfMulCompact`,
  `Representation.smoothIndFrobeniusEquiv`: smoothness, cocompact equality, and Right Frobenius
  Reciprocity.
-/

public section

open scoped Pointwise

namespace Representation

/-! ### Smoothly induced and compactly smoothly induced representations -/

section SmoothIndSubmodule

variable {k G W W' : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W']

/-- The `k`-submodule of `G → W` underlying the smoothly induced representation `Ind_H^G(σ)`,
consisting of functions `f : G → W` transforming on the left by `f (h * g) = σ h (f g)` for all
`h : H` and fixed under right translation by some open subgroup of `G`. -/
@[expose] def smoothIndSubmodule (H : Subgroup G) (σ : Representation k H W) :
    Submodule k (G → W) where
  carrier := {f : G → W | (∀ (h : H) (g : G), f ((h : G) * g) = σ h (f g)) ∧
    ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ g : G, f (g * u) = f g}
  zero_mem' := ⟨fun _ _ ↦ by simp, ⊤, fun _ _ _ ↦ rfl⟩
  add_mem' := fun ⟨hL₁, U₁, hR₁⟩ ⟨hL₂, U₂, hR₂⟩ ↦
    ⟨fun h g ↦ by simp only [Pi.add_apply, hL₁ h g, hL₂ h g, map_add],
      U₁ ⊓ U₂, fun u hu g ↦ by simp only [Pi.add_apply, hR₁ u hu.1 g, hR₂ u hu.2 g]⟩
  smul_mem' c _ := fun ⟨hL, U, hR⟩ ↦
    ⟨fun h g ↦ by simp only [Pi.smul_apply, hL h g, map_smul],
      U, fun u hu g ↦ by simp only [Pi.smul_apply, hR u hu g]⟩

/-- Carrier characterization of `smoothIndSubmodule H σ`. -/
theorem smoothIndSubmodule_def (H : Subgroup G) (σ : Representation k H W) :
    (smoothIndSubmodule H σ : Set (G → W)) =
      {f : G → W | (∀ (h : H) (g : G), f ((h : G) * g) = σ h (f g)) ∧
        ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ g : G, f (g * u) = f g} := rfl

/-- Membership characterization for `smoothIndSubmodule H σ`. -/
@[simp, grind =]
theorem mem_smoothIndSubmodule_iff {H : Subgroup G} {σ : Representation k H W} {f : G → W} :
    f ∈ smoothIndSubmodule H σ ↔ (∀ (h : H) (g : G), f ((h : G) * g) = σ h (f g)) ∧
      ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ g : G, f (g * u) = f g := Iff.rfl

/-- Left `H`-equivariance of an element of `smoothIndSubmodule H σ`. -/
theorem smoothIndSubmodule_apply_mul_left {H : Subgroup G} {σ : Representation k H W}
    (f : smoothIndSubmodule H σ) (h : H) (g : G) :
    (f : G → W) ((h : G) * g) = σ h ((f : G → W) g) :=
        (mem_smoothIndSubmodule_iff.mp f.property).1 h g

/-- The `k`-submodule of `G → W` underlying the compactly smoothly induced representation
`c-Ind_H^G(σ)`, consisting of all `f ∈ smoothIndSubmodule H σ` whose support is contained in
`(H : Set G) * C` for some compact subset `C ⊆ G`. -/
@[expose] def compactSmoothIndSubmodule (H : Subgroup G) (σ : Representation k H W) :
    Submodule k (G → W) where
  carrier := {f : G → W | f ∈ smoothIndSubmodule H σ ∧
    ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (H : Set G) * C}
  zero_mem' := ⟨(smoothIndSubmodule H σ).zero_mem, ∅, isCompact_empty, by simp⟩
  add_mem' {f₁ f₂} := fun ⟨hf₁, C₁, hC₁, hs₁⟩ ⟨hf₂, C₂, hC₂, hs₂⟩ ↦
    ⟨(smoothIndSubmodule H σ).add_mem hf₁ hf₂, C₁ ∪ C₂, hC₁.union hC₂,
      (Function.support_add f₁ f₂).trans
        (by rw [Set.mul_union]; exact Set.union_subset_union hs₁ hs₂)⟩
  smul_mem' c _ := fun ⟨hf, C, hC, hs⟩ ↦
    ⟨(smoothIndSubmodule H σ).smul_mem c hf, C, hC, fun _ hg ↦ hs fun hfg ↦ hg (by simp [hfg])⟩

/-- Carrier characterization of `compactSmoothIndSubmodule H σ`. -/
theorem compactSmoothIndSubmodule_def (H : Subgroup G) (σ : Representation k H W) :
    (compactSmoothIndSubmodule H σ : Set (G → W)) = {f : G → W | f ∈ smoothIndSubmodule H σ ∧
      ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (H : Set G) * C} := rfl

/-- Membership characterization for `compactSmoothIndSubmodule H σ`. -/
@[simp, grind =]
theorem mem_compactSmoothIndSubmodule_iff {H : Subgroup G} {σ : Representation k H W} {f : G → W} :
    f ∈ compactSmoothIndSubmodule H σ ↔ f ∈ smoothIndSubmodule H σ ∧
      ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (H : Set G) * C := Iff.rfl

/-- Every function in `compactSmoothIndSubmodule H σ` lies in `smoothIndSubmodule H σ`. -/
theorem compactSmoothIndSubmodule_le_smoothIndSubmodule (H : Subgroup G)
    (σ : Representation k H W) : compactSmoothIndSubmodule H σ ≤ smoothIndSubmodule H σ :=
  fun _ hf ↦ (mem_compactSmoothIndSubmodule_iff.mp hf).1

/-- Left `H`-equivariance of an element of `compactSmoothIndSubmodule H σ`. -/
theorem compactSmoothIndSubmodule_apply_mul_left {H : Subgroup G} {σ : Representation k H W}
    (f : compactSmoothIndSubmodule H σ) (h : H) (g : G) :
    (f : G → W) ((h : G) * g) = σ h ((f : G → W) g) :=
  (mem_smoothIndSubmodule_iff.mp
      (compactSmoothIndSubmodule_le_smoothIndSubmodule H σ f.property)).1 h g

/-- Postcomposition with an `H`-equivariant linear map `φ : W → W'` preserves
`smoothIndSubmodule`. -/
theorem comp_mem_smoothIndSubmodule {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') {f : G → W}
    (hf : f ∈ smoothIndSubmodule H σ) : (fun g ↦ φ (f g)) ∈ smoothIndSubmodule H σ' := by
  obtain ⟨hL, U, hR⟩ := mem_smoothIndSubmodule_iff.mp hf
  refine ⟨fun h g ↦ ?_, U, fun u hu g ↦ congrArg φ (hR u hu g)⟩
  change φ (f ((h : G) * g)) = σ' h (φ (f g)); rw [hL h g, IntertwiningMap.isIntertwining _ _ φ]

/-- Postcomposition with an `H`-equivariant linear map `φ : W → W'` preserves
`compactSmoothIndSubmodule`. -/
theorem comp_mem_compactSmoothIndSubmodule {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') {f : G → W}
    (hf : f ∈ compactSmoothIndSubmodule H σ) :
    (fun g ↦ φ (f g)) ∈ compactSmoothIndSubmodule H σ' := by
  obtain ⟨hf_sm, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp hf
  exact ⟨comp_mem_smoothIndSubmodule φ hf_sm, C, hC,
    (Function.support_comp_subset (map_zero φ) f).trans hsupp⟩

end SmoothIndSubmodule

section SmoothIndRep

variable {k G W W' W'' : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W']
  [AddCommMonoid W''] [Module k W'']

/-- Right translation by any `x : G` preserves `smoothIndSubmodule H σ`. -/
theorem rightTranslate_mem_smoothIndSubmodule (H : Subgroup G) (σ : Representation k H W)
    (x : G) {f : G → W} (hf : f ∈ smoothIndSubmodule H σ) :
    (fun g ↦ f (g * x)) ∈ smoothIndSubmodule H σ := by
  obtain ⟨hL, U, hR⟩ := mem_smoothIndSubmodule_iff.mp hf
  refine ⟨fun h g ↦ by change f ((h : G) * g * x) = _; rw [mul_assoc, hL h (g * x)],
    U.comap (MulAut.conj x⁻¹) (IsTopologicalGroup.continuous_conj x⁻¹), fun u hu g ↦ ?_⟩
  have hconj : x⁻¹ * u * x ∈ U := by
    change (MulAut.conj x⁻¹) u ∈ U at hu; rwa [MulAut.conj_apply, inv_inv] at hu
  change f (g * u * x) = f (g * x)
  rw [show g * u * x = g * x * (x⁻¹ * u * x) by group, hR _ hconj (g * x)]

/-- The smoothly induced representation `Ind_H^G(σ)` of `G` on `smoothIndSubmodule H σ`, acting
by right translation `(x • f) g = f (g * x)`. -/
@[expose] def smoothInd (H : Subgroup G) (σ : Representation k H W) :
    Representation k G (smoothIndSubmodule H σ) where
  toFun x :=
    { toFun f := ⟨fun g ↦ (f : G →
        W) (g * x), rightTranslate_mem_smoothIndSubmodule H σ x f.property⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by ext f g; exact congrArg (f : G → W) (mul_one g)
  map_mul' x y := by ext f g; exact congrArg (f : G → W) (mul_assoc g x y).symm

/-- Function-level unfolding of `smoothInd H σ x f` as right translation by `x`. -/
theorem smoothInd_def (H : Subgroup G) (σ : Representation k H W) (x : G)
    (f : smoothIndSubmodule H σ) :
    (smoothInd H σ x f : G → W) = fun g ↦ (f : G → W) (g * x) := rfl

/-- Pointwise evaluation of `smoothInd H σ x f` at `g : G`. -/
@[simp, grind =]
theorem coe_smoothInd_apply (H : Subgroup G) (σ : Representation k H W) (x : G)
    (f : smoothIndSubmodule H σ) (g : G) :
    (smoothInd H σ x f : G → W) g = (f : G → W) (g * x) := rfl

/-- Right translation by any `x : G` preserves `compactSmoothIndSubmodule H σ`. -/
theorem rightTranslate_mem_compactSmoothIndSubmodule (H : Subgroup G) (σ : Representation k H W)
    (x : G) {f : G → W} (hf : f ∈ compactSmoothIndSubmodule H σ) :
    (fun g ↦ f (g * x)) ∈ compactSmoothIndSubmodule H σ := by
  obtain ⟨hf_sm, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp hf
  refine ⟨rightTranslate_mem_smoothIndSubmodule H σ x hf_sm,
    (fun c ↦ c * x⁻¹) '' C, hC.image (continuous_mul_const x⁻¹), fun g hg ↦ ?_⟩
  rcases Set.mem_mul.mp (hsupp hg) with ⟨h, hh, c, hc, hhcgx⟩
  exact Set.mem_mul.mpr ⟨h, hh, c * x⁻¹, ⟨c, hc, rfl⟩,
    by rw [← mul_assoc, hhcgx, mul_inv_cancel_right]⟩

/-- The compactly smoothly induced representation `c-Ind_H^G(σ)` of `G` on
`compactSmoothIndSubmodule H σ`, acting by right translation `(x • f) g = f (g * x)`. -/
@[expose] def compactSmoothInd (H : Subgroup G) (σ : Representation k H W) :
    Representation k G (compactSmoothIndSubmodule H σ) where
  toFun x :=
    { toFun f := ⟨fun g ↦ (f : G → W) (g * x),
        rightTranslate_mem_compactSmoothIndSubmodule H σ x f.property⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by ext f g; exact congrArg (f : G → W) (mul_one g)
  map_mul' x y := by ext f g; exact congrArg (f : G → W) (mul_assoc g x y).symm

/-- Function-level unfolding of `compactSmoothInd H σ x f` as right translation by `x`. -/
theorem compactSmoothInd_def (H : Subgroup G) (σ : Representation k H W) (x : G)
    (f : compactSmoothIndSubmodule H σ) :
    (compactSmoothInd H σ x f : G → W) = fun g ↦ (f : G → W) (g * x) := rfl

/-- Pointwise evaluation of `compactSmoothInd H σ x f` at `g : G`. -/
@[simp, grind =]
theorem coe_compactSmoothInd_apply (H : Subgroup G) (σ : Representation k H W) (x : G)
    (f : compactSmoothIndSubmodule H σ) (g : G) :
    (compactSmoothInd H σ x f : G → W) g = (f : G → W) (g * x) := rfl

/-- The canonical `G`-equivariant inclusion from `compactSmoothInd H σ` into `smoothInd H σ`. -/
@[expose] def compactSmoothIndInclusion (H : Subgroup G) (σ : Representation k H W) :
    IntertwiningMap (compactSmoothInd H σ) (smoothInd H σ) where
  toLinearMap := Submodule.inclusion (compactSmoothIndSubmodule_le_smoothIndSubmodule H σ)
  isIntertwining' _ := by ext _ _; rfl

/-- Underlying linear map of `compactSmoothIndInclusion H σ`. -/
theorem compactSmoothIndInclusion_def (H : Subgroup G) (σ : Representation k H W) :
    (compactSmoothIndInclusion H σ).toLinearMap =
      Submodule.inclusion (compactSmoothIndSubmodule_le_smoothIndSubmodule H σ) := rfl

/-- `compactSmoothIndInclusion H σ` preserves the underlying function `G → W`. -/
@[simp, grind =]
theorem coe_compactSmoothIndInclusion_apply (H : Subgroup G) (σ : Representation k H W)
    (f : compactSmoothIndSubmodule H σ) :
    (compactSmoothIndInclusion H σ f : G → W) = (f : G → W) := rfl

/-- The canonical inclusion `compactSmoothIndInclusion H σ` is injective. -/
theorem compactSmoothIndInclusion_injective (H : Subgroup G) (σ : Representation k H W) :
    Function.Injective (compactSmoothIndInclusion H σ) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun φ : smoothIndSubmodule H σ ↦ (φ : G → W)) h)

/-- For every subgroup `H` and `H`-representation `σ`, `smoothInd H σ` is smooth. -/
theorem isSmooth_smoothInd (H : Subgroup G) (σ : Representation k H W) :
    (smoothInd H σ).IsSmooth :=
  isSmooth_iff_exists_openSubgroup.mpr fun f ↦
    let ⟨_, U, hR⟩ := mem_smoothIndSubmodule_iff.mp f.property
    ⟨U, fun u hu ↦ mem_stabilizer.mpr (Subtype.ext (funext (hR u hu)))⟩

/-- For every subgroup `H` and `H`-representation `σ`, `compactSmoothInd H σ` is smooth. -/
theorem isSmooth_compactSmoothInd (H : Subgroup G) (σ : Representation k H W) :
    (compactSmoothInd H σ).IsSmooth :=
  (isSmooth_smoothInd H σ).of_injective (compactSmoothIndInclusion H σ)
    (compactSmoothIndInclusion_injective H σ)

/-- Functoriality of smooth induction `Ind_H^G` along an `H`-equivariant linear map `φ`. -/
@[expose] def IntertwiningMap.smoothIndMap {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') :
    IntertwiningMap (smoothInd H σ) (smoothInd H σ') where
  toLinearMap :=
    { toFun f := ⟨fun g ↦ φ ((f : G → W) g), comp_mem_smoothIndSubmodule φ f.property⟩
      map_add' f₁ f₂ := Subtype.ext (funext fun g ↦ map_add φ ((f₁ : G → W) g) ((f₂ : G → W) g))
      map_smul' c f := Subtype.ext (funext fun g ↦ map_smul φ c ((f : G → W) g)) }
  isIntertwining' _ := by ext _ _; rfl

/-- Function-level unfolding of `φ.smoothIndMap f` as postcomposition with `φ`. -/
theorem IntertwiningMap.smoothIndMap_def {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') (f : smoothIndSubmodule H σ) :
    (φ.smoothIndMap f : G → W') = fun g ↦ φ ((f : G → W) g) := rfl

/-- Pointwise evaluation of `φ.smoothIndMap f` at `g : G`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_smoothIndMap_apply {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') (f : smoothIndSubmodule H σ) (g : G) :
    (φ.smoothIndMap f : G → W') g = φ ((f : G → W) g) := rfl

/-- Smooth induction sends the identity intertwining map to the identity intertwining map. -/
@[simp]
theorem IntertwiningMap.smoothIndMap_id (H : Subgroup G) (σ : Representation k H W) :
    (IntertwiningMap.id σ).smoothIndMap = IntertwiningMap.id (smoothInd H σ) := by ext _ _; rfl

/-- Smooth induction respects composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.smoothIndMap_comp {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} {σ'' : Representation k H W''}
    (ψ : IntertwiningMap σ' σ'') (φ : IntertwiningMap σ σ') :
    (ψ.comp φ).smoothIndMap = ψ.smoothIndMap.comp φ.smoothIndMap := by ext _ _; rfl

/-- Functoriality of compact smooth induction `c-Ind_H^G` along an `H`-equivariant linear map
`φ`. -/
@[expose] def IntertwiningMap.compactSmoothIndMap {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') :
    IntertwiningMap (compactSmoothInd H σ) (compactSmoothInd H σ') where
  toLinearMap :=
    { toFun f := ⟨fun g ↦ φ ((f : G → W) g), comp_mem_compactSmoothIndSubmodule φ f.property⟩
      map_add' f₁ f₂ := Subtype.ext (funext fun g ↦ map_add φ ((f₁ : G → W) g) ((f₂ : G → W) g))
      map_smul' c f := Subtype.ext (funext fun g ↦ map_smul φ c ((f : G → W) g)) }
  isIntertwining' _ := by ext _ _; rfl

/-- Function-level unfolding of `φ.compactSmoothIndMap f` as postcomposition with `φ`. -/
theorem IntertwiningMap.compactSmoothIndMap_def {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') (f : compactSmoothIndSubmodule H σ) :
    (φ.compactSmoothIndMap f : G → W') = fun g ↦ φ ((f : G → W) g) := rfl

/-- Pointwise evaluation of `φ.compactSmoothIndMap f` at `g : G`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_compactSmoothIndMap_apply {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} (φ : IntertwiningMap σ σ') (f : compactSmoothIndSubmodule H σ)
    (g : G) : (φ.compactSmoothIndMap f : G → W') g = φ ((f : G → W) g) := rfl

/-- Compact smooth induction sends the identity intertwining map to the identity intertwining
map. -/
@[simp]
theorem IntertwiningMap.compactSmoothIndMap_id (H : Subgroup G) (σ : Representation k H W) :
    (IntertwiningMap.id σ).compactSmoothIndMap = IntertwiningMap.id (compactSmoothInd H σ) := by
  ext _ _; rfl

/-- Compact smooth induction respects composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.compactSmoothIndMap_comp {H : Subgroup G} {σ : Representation k H W}
    {σ' : Representation k H W'} {σ'' : Representation k H W''}
    (ψ : IntertwiningMap σ' σ'') (φ : IntertwiningMap σ σ') :
    (ψ.comp φ).compactSmoothIndMap = ψ.compactSmoothIndMap.comp φ.compactSmoothIndMap := by
  ext _ _; rfl

end SmoothIndRep

/-! ### Cocompact equality `c-Ind_H^G(σ) = Ind_H^G(σ)` and Right Frobenius Reciprocity -/

section CocompactEquality

variable {k G W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [AddCommMonoid W] [Module k W]

/-- Whenever `G = H * C` for a compact subset `C ⊆ G`, compact smooth induction and full smooth
induction have identical underlying submodules. -/
theorem compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact {H : Subgroup G}
    (σ : Representation k H W) (hHC : ∃ C : Set G, IsCompact C ∧ (H : Set G) * C = Set.univ) :
    compactSmoothIndSubmodule H σ = smoothIndSubmodule H σ :=
  le_antisymm (compactSmoothIndSubmodule_le_smoothIndSubmodule H σ) fun _ hf ↦
    let ⟨C, hC, hHC_eq⟩ := hHC
    mem_compactSmoothIndSubmodule_iff.mpr ⟨hf, C, hC, hHC_eq.symm ▸ Set.subset_univ _⟩

/-- On a compact group `G`, `compactSmoothIndSubmodule H σ` equals `smoothIndSubmodule H σ` for
every subgroup `H`. -/
theorem compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_compactSpace [CompactSpace G]
    (H : Subgroup G) (σ : Representation k H W) :
    compactSmoothIndSubmodule H σ = smoothIndSubmodule H σ :=
  compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact σ
    ⟨Set.univ, isCompact_univ,
      Set.eq_univ_of_forall fun g ↦ ⟨1, H.one_mem, g, Set.mem_univ g, one_mul g⟩⟩

/-- For any finite-index subgroup `H ≤ G`, `compactSmoothIndSubmodule H σ` equals
`smoothIndSubmodule H σ`. -/
theorem compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_finiteIndex (H : Subgroup G)
    [H.FiniteIndex] (σ : Representation k H W) :
    compactSmoothIndSubmodule H σ = smoothIndSubmodule H σ := by
  have : Finite (Quotient (QuotientGroup.rightRel H)) :=
    Finite.of_equiv (G ⧸ H) (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  refine compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact σ
    ⟨Set.range (Quotient.out (s := QuotientGroup.rightRel H)),
      (Set.finite_range _).isCompact, Set.eq_univ_of_forall fun g ↦ ?_⟩
  let q : Quotient (QuotientGroup.rightRel H) := Quotient.mk (QuotientGroup.rightRel H) g
  exact ⟨g * q.out⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q)),
    q.out, ⟨q, rfl⟩, inv_mul_cancel_right g q.out⟩

end CocompactEquality

section RightFrobeniusReciprocity

variable {k G V W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Whenever `G = H * C` for a compact subset `C ⊆ G`, the canonical inclusion defines a
`G`-equivariant linear isomorphism `(compactSmoothInd H σ).Equiv (smoothInd H σ)`. -/
@[expose] def compactSmoothIndEquivSmoothIndOfMulCompact {H : Subgroup G}
    (σ : Representation k H W) (hHC : ∃ C : Set G, IsCompact C ∧ (H : Set G) * C = Set.univ) :
    (compactSmoothInd H σ).Equiv (smoothInd H σ) where
  toLinearEquiv := LinearEquiv.ofEq _ _
    (compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact σ hHC)
  isIntertwining' _ := by ext _ _; rfl

/-- Underlying linear equivalence of `compactSmoothIndEquivSmoothIndOfMulCompact σ hHC`. -/
theorem compactSmoothIndEquivSmoothIndOfMulCompact_def {H : Subgroup G}
    (σ : Representation k H W) (hHC : ∃ C : Set G, IsCompact C ∧ (H : Set G) * C = Set.univ) :
    (compactSmoothIndEquivSmoothIndOfMulCompact σ hHC).toLinearEquiv =
      LinearEquiv.ofEq _ _
        (compactSmoothIndSubmodule_eq_smoothIndSubmodule_of_mul_compact σ hHC) := rfl

/-- `compactSmoothIndEquivSmoothIndOfMulCompact σ hHC` preserves the underlying function
`G → W`. -/
@[simp, grind =]
theorem coe_compactSmoothIndEquivSmoothIndOfMulCompact_apply {H : Subgroup G}
    (σ : Representation k H W) (hHC : ∃ C : Set G, IsCompact C ∧ (H : Set G) * C = Set.univ)
    (f : compactSmoothIndSubmodule H σ) :
    (compactSmoothIndEquivSmoothIndOfMulCompact σ hHC f : G → W) = (f : G → W) := rfl

/-- The inverse `(compactSmoothIndEquivSmoothIndOfMulCompact σ hHC).symm` preserves the underlying
function `G → W`. -/
@[simp, grind =]
theorem coe_compactSmoothIndEquivSmoothIndOfMulCompact_symm_apply {H : Subgroup G}
    (σ : Representation k H W) (hHC : ∃ C : Set G, IsCompact C ∧ (H : Set G) * C = Set.univ)
    (f : smoothIndSubmodule H σ) :
    ((compactSmoothIndEquivSmoothIndOfMulCompact σ hHC).symm f : G → W) = (f : G → W) := rfl

/-- Right Frobenius Reciprocity for smooth induction: for any smooth `G`-representation `ρ`,
evaluation at `1 : G` defines a `k`-linear isomorphism between `G`-equivariant maps
`ρ → smoothInd H σ` and `H`-equivariant maps `ρ|_H → σ`, with inverse `ψ ↦ (v ↦ (g ↦ ψ (ρ g v)))`.
-/
@[expose] def smoothIndFrobeniusEquiv {H : Subgroup G} {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (σ : Representation k H W) :
    IntertwiningMap ρ (smoothInd H σ) ≃ₗ[k] IntertwiningMap (ρ.comp H.subtype) σ :=
  let fwd : IntertwiningMap ρ (smoothInd H σ) → IntertwiningMap (ρ.comp H.subtype) σ := fun Φ ↦
    { toLinearMap :=
        { toFun v := (Φ v : G → W) 1
          map_add' _ _ := by simp only [map_add]; rfl
          map_smul' _ _ := by simp only [map_smul]; rfl }
      isIntertwining' h := LinearMap.ext fun v ↦ by
        change (Φ (ρ (h : G) v) : G → W) 1 = σ h ((Φ v : G → W) 1)
        rw [IntertwiningMap.isIntertwining _ _ Φ, coe_smoothInd_apply, one_mul]
        simpa only [mul_one] using smoothIndSubmodule_apply_mul_left (Φ v) h 1 }
  let bwd : IntertwiningMap (ρ.comp H.subtype) σ → IntertwiningMap ρ (smoothInd H σ) := fun ψ ↦
    { toLinearMap :=
        { toFun v := ⟨fun g ↦ ψ (ρ g v), by
            refine ⟨fun h g ↦ ?_, ⟨ρ.stabilizer v, hρ.isOpen_stabilizer v⟩, fun u hu g ↦ ?_⟩
            · change ψ (ρ ((h : G) * g) v) = σ h (ψ (ρ g v))
              rw [map_mul, mul_apply_eq_comp]
              exact IntertwiningMap.isIntertwining (ρ.comp H.subtype) σ ψ h (ρ g v)
            · change ψ (ρ (g * u) v) = ψ (ρ g v)
              rw [map_mul, mul_apply_eq_comp, mem_stabilizer.mp hu]⟩
          map_add' v₁ v₂ := Subtype.ext (funext fun g ↦ by
            change ψ (ρ g (v₁ + v₂)) = ψ (ρ g v₁) + ψ (ρ g v₂); rw [map_add, map_add])
          map_smul' c v := Subtype.ext (funext fun g ↦ by
            change ψ (ρ g (c • v)) = c • ψ (ρ g v); rw [map_smul, map_smul]) }
      isIntertwining' x := LinearMap.ext fun v ↦ Subtype.ext (funext fun g ↦ by
        change ψ (ρ g (ρ x v)) = ψ (ρ (g * x) v); rw [map_mul, mul_apply_eq_comp]) }
  { toFun := fwd
    map_add' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    map_smul' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
    invFun := bwd
    left_inv Φ := IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext (funext fun g ↦ by
      change (Φ (ρ g v) : G → W) 1 = (Φ v : G → W) g
      rw [IntertwiningMap.isIntertwining _ _ Φ, coe_smoothInd_apply, one_mul]))
    right_inv ψ := IntertwiningMap.ext (LinearMap.ext fun v ↦ by
      change ψ (ρ 1 v) = ψ v; rw [map_one, one_apply_eq_self]) }

/-- Pointwise evaluation of `smoothIndFrobeniusEquiv hρ σ Φ` at `v : V`. -/
@[simp, grind =]
theorem smoothIndFrobeniusEquiv_apply {H : Subgroup G} {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (σ : Representation k H W)
    (Φ : IntertwiningMap ρ (smoothInd H σ)) (v : V) :
    smoothIndFrobeniusEquiv hρ σ Φ v = (Φ v : G → W) 1 := rfl

/-- Pointwise evaluation of the inverse Right Frobenius map
`(smoothIndFrobeniusEquiv hρ σ).symm ψ` at `v : V` and `g : G`. -/
@[simp, grind =]
theorem coe_smoothIndFrobeniusEquiv_symm_apply {H : Subgroup G} {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (σ : Representation k H W)
    (ψ : IntertwiningMap (ρ.comp H.subtype) σ) (v : V) (g : G) :
    ((smoothIndFrobeniusEquiv hρ σ).symm ψ v : G → W) g = ψ (ρ g v) := rfl

end RightFrobeniusReciprocity

end Representation
