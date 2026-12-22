module

public import PaperLib.Analysis.Normed.BanachLattice.ConeSpan
public import PaperLib.Analysis.Normed.BanachLattice.Duality
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Ordered Dual Spaces, Krein–Šmulian Duality, Positive Extensions, and Dual Banach Lattices

This module equips the strong dual of an ordered real normed space `X` with its canonical dual
order via the pure type synonym `OrderedDual X := StrongDual ℝ X` (with isometric equivalences
`toOrderedDual` and `ofOrderedDual`), and develops the core duality theory of ordered Banach
spaces:

- Pointedness of the dual wedge (`PartialOrder (OrderedDual X)`) iff `HasDenseConeSpan X`, and
  positivity of the dual adjoint operator `OrderedDual.dualMap`.
- Normality–generating duality (Krein–Grosberg–Šmulian–Andô): a closed generating cone on a Banach
  space `X` implies `IsNormalCone (OrderedDual X)`, while `IsNormalCone X` on any ordered normed
  space `X` implies `IsGeneratingCone (OrderedDual X)` with explicit quantitative norm bounds.
- Positive majorized Hahn–Banach extension theorems (algebraic, Banach-space, normed-lattice, and
  continuous-sublinear variants).
- Full dual Banach-lattice structure (`Lattice (OrderedDual Z)` and `HasSolidNorm (OrderedDual Z)`)
  for any normed Riesz space `Z`, linked directly to `StrongDual.rieszKantorovichSup`.

## Main declarations

- `OrderedDual`, `toOrderedDual`, `ofOrderedDual`, `OrderedDual.ext`,
  `OrderedDual.instPreorder`, `OrderedDual.le_def`, `OrderedDual.le_iff`, `OrderedDual.nonneg_iff`,
  `OrderedDual.isClosed_nonneg`, `OrderedDual.instOrderClosedTopology`,
  `OrderedDual.le_antisymm_of_denseRange`, `OrderedDual.le_antisymm_of_isGeneratingCone`,
  `OrderedDual.le_antisymm_iff_hasDenseConeSpan`, `OrderedDual.instPartialOrder`,
  `OrderedDual.partialOrderOfDenseRange`, `OrderedDual.partialOrderOfIsGeneratingCone`,
  `OrderedDual.dualMap`, `OrderedDual.isPositiveLinearMap_dualMap_iff`.
- `isNormalCone_orderedDual_of_isGeneratingCone`,
  `exists_positive_decomp_orderedDual_of_isNormalCone`,
  `isGeneratingCone_orderedDual_of_isNormalCone`.
- `exists_positive_linear_extension_of_le`, `exists_positive_dual_extension_of_le`,
  `exists_positive_dual_extension_of_le_of_hasSolidNorm`,
  `exists_positive_dual_extension_of_le_sublinear`.
- `StrongDual.posPartCone`, `StrongDual.posPart`, `OrderedDual.instLattice`,
  `OrderedDual.sup_eq_rieszKantorovichSup`, `OrderedDual.instHasSolidNorm`.
- `isNormalCone_orderedDual_real`, `isGeneratingCone_orderedDual_real`,
  `hasSolidNorm_orderedDual_real`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

/-! ### The Ordered Dual Type Synonym and Core Order API -/

/-- The strong dual of a real seminormed space `X`, as a pure type synonym carrying the dual cone
order `φ ≤ ψ ↔ ∀ x, 0 ≤ x → φ x ≤ ψ x`. -/
def OrderedDual (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Type _ :=
  StrongDual ℝ X

namespace OrderedDual

section NormedStructure

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OrderedDual X) :=
  @NormedAddCommGroup.ofSeparation (StrongDual ℝ X) inferInstance fun f hf ↦
    ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.mp <|
      (ContinuousLinearMap.le_opNorm f x).trans (by rw [hf, zero_mul])

noncomputable instance instNormedSpace : NormedSpace ℝ (OrderedDual X) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ X))

instance instCompleteSpace : CompleteSpace (OrderedDual X) :=
  inferInstanceAs (CompleteSpace (StrongDual ℝ X))

/-- Canonical linear isometry equivalence from `StrongDual ℝ X` to `OrderedDual X`. -/
noncomputable def toOrderedDual : StrongDual ℝ X ≃ₗᵢ[ℝ] OrderedDual X :=
  LinearIsometryEquiv.refl ℝ (StrongDual ℝ X)

/-- Canonical linear isometry equivalence from `OrderedDual X` to `StrongDual ℝ X`. -/
noncomputable def ofOrderedDual : OrderedDual X ≃ₗᵢ[ℝ] StrongDual ℝ X :=
  LinearIsometryEquiv.refl ℝ (StrongDual ℝ X)

@[simp, grind =]
theorem ofOrderedDual_toOrderedDual (f : StrongDual ℝ X) :
    ofOrderedDual (toOrderedDual f) = f := rfl

@[simp, grind =]
theorem toOrderedDual_ofOrderedDual (φ : OrderedDual X) :
    toOrderedDual (ofOrderedDual φ) = φ := rfl

@[simp, grind =]
theorem toOrderedDual_symm : (toOrderedDual (X := X)).symm = ofOrderedDual := rfl

@[simp, grind =]
theorem ofOrderedDual_symm : (ofOrderedDual (X := X)).symm = toOrderedDual := rfl

@[ext]
theorem ext {φ ψ : OrderedDual X} (h : ∀ x : X, ofOrderedDual φ x = ofOrderedDual ψ x) :
    φ = ψ :=
  ofOrderedDual.injective (ContinuousLinearMap.ext h)

@[simp, grind =]
theorem norm_toOrderedDual (f : StrongDual ℝ X) : ‖toOrderedDual f‖ = ‖f‖ := rfl

@[simp, grind =]
theorem norm_ofOrderedDual (φ : OrderedDual X) : ‖ofOrderedDual φ‖ = ‖φ‖ := rfl

end NormedStructure

section OrderStructure

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]

/-- The dual cone preorder on `OrderedDual X`: `φ ≤ ψ ↔ ∀ x, 0 ≤ x → φ x ≤ ψ x`. -/
instance instPreorder : Preorder (OrderedDual X) where
  le φ ψ := ∀ x : X, 0 ≤ x → ofOrderedDual φ x ≤ ofOrderedDual ψ x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x hx := (h₁ x hx).trans (h₂ x hx)

theorem le_def (φ ψ : OrderedDual X) :
    (φ ≤ ψ) = ∀ x : X, 0 ≤ x → ofOrderedDual φ x ≤ ofOrderedDual ψ x := rfl

@[simp, grind =]
theorem le_iff {φ ψ : OrderedDual X} :
    φ ≤ ψ ↔ ∀ x : X, 0 ≤ x → ofOrderedDual φ x ≤ ofOrderedDual ψ x := Iff.rfl

@[grind =]
theorem nonneg_iff {φ : OrderedDual X} :
    0 ≤ φ ↔ ∀ x : X, 0 ≤ x → 0 ≤ ofOrderedDual φ x := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `OrderedDual X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderedDual X) where
  add_le_add_left _ _ h c x hx := by
    simp only [map_add, add_apply]
    exact add_le_add_left (h x hx) (ofOrderedDual c x)

/-- Ordered real module structure on `OrderedDual X` (supplying `PosSMulMono` and
`SMulPosMono`). -/
instance instIsOrderedModule : IsOrderedModule ℝ (OrderedDual X) where
  smul_le_smul_of_nonneg_left c hc φ ψ h x hx := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h x hx) hc
  smul_le_smul_of_nonneg_right φ hφ a b hab x hx := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hab (nonneg_iff.mp hφ x hx)

/-- The dual positive wedge `{φ : OrderedDual X | 0 ≤ φ}` is always norm-closed. -/
theorem isClosed_nonneg : IsClosed {φ : OrderedDual X | 0 ≤ φ} := by
  have heq : {φ : OrderedDual X | 0 ≤ φ} =
      ⋂ x : {x : X // 0 ≤ x}, (fun φ : OrderedDual X ↦ ofOrderedDual φ x.val) ⁻¹' Ici 0 := by
    ext φ; simp
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage <|
    (ContinuousLinearMap.apply ℝ ℝ x.val).continuous.comp ofOrderedDual.continuous

/-- `OrderClosedTopology (OrderedDual X)` always holds since the dual wedge is norm-closed. -/
instance instOrderClosedTopology : OrderClosedTopology (OrderedDual X) :=
  orderClosedTopology_iff_isClosed_nonneg.mpr isClosed_nonneg

end OrderStructure

section Pointedness

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]

/-- Antisymmetry of the dual cone order when `ConeSpan X` is dense in `X`. -/
theorem le_antisymm_of_hasDenseConeSpan (hd : HasDenseConeSpan X) {φ ψ : OrderedDual X}
    (h₁ : φ ≤ ψ) (h₂ : ψ ≤ φ) : φ = ψ := by
  have heq_sub : Set.EqOn (ofOrderedDual φ) (ofOrderedDual ψ)
      {x : X | ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z} := by
    rintro x ⟨y, z, hy, hz, rfl⟩
    simp only [map_sub, le_antisymm (h₁ y hy) (h₂ y hy), le_antisymm (h₁ z hz) (h₂ z hz)]
  exact ofOrderedDual.injective <| ContinuousLinearMap.ext <|
    fun x ↦ congrFun (Continuous.ext_on hd.dense_coneSpan
      (ofOrderedDual φ).continuous (ofOrderedDual ψ).continuous heq_sub) x

/-- Antisymmetry of the dual cone order when `ConeSpan.valCLM` has dense range. -/
theorem le_antisymm_of_denseRange {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hd : DenseRange (ConeSpan.valCLM (X := Y))) {φ ψ : OrderedDual Y}
    (h₁ : φ ≤ ψ) (h₂ : ψ ≤ φ) : φ = ψ :=
  le_antisymm_of_hasDenseConeSpan (ConeSpan.hasDenseConeSpan_iff_denseRange_valCLM.mpr hd) h₁ h₂

/-- Antisymmetry of the dual cone order when `X` has a generating cone. -/
theorem le_antisymm_of_isGeneratingCone (hgen : IsGeneratingCone X) {φ ψ : OrderedDual X}
    (h₁ : φ ≤ ψ) (h₂ : ψ ≤ φ) : φ = ψ :=
  le_antisymm_of_hasDenseConeSpan (HasDenseConeSpan.of_isGeneratingCone hgen) h₁ h₂

/-- Partial order instance on `OrderedDual X` whenever `HasDenseConeSpan X` holds. -/
instance instPartialOrder [hd : HasDenseConeSpan X] : PartialOrder (OrderedDual X) where
  __ := instPreorder
  le_antisymm _ _ h₁ h₂ := le_antisymm_of_hasDenseConeSpan hd h₁ h₂

/-- Construct `PartialOrder (OrderedDual X)` from `DenseRange ConeSpan.valCLM`. -/
@[instance_reducible]
def partialOrderOfDenseRange {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Preorder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hd : DenseRange (ConeSpan.valCLM (X := Y))) : PartialOrder (OrderedDual Y) where
  __ := instPreorder
  le_antisymm _ _ h₁ h₂ := le_antisymm_of_denseRange hd h₁ h₂

/-- Construct `PartialOrder (OrderedDual X)` from `IsGeneratingCone X`. -/
@[instance_reducible]
def partialOrderOfIsGeneratingCone (hgen : IsGeneratingCone X) : PartialOrder (OrderedDual X) where
  __ := instPreorder
  le_antisymm _ _ h₁ h₂ := le_antisymm_of_isGeneratingCone hgen h₁ h₂

/-- The dual cone order on `OrderedDual X` is antisymmetric if and only if the cone span is dense
in `X`. -/
theorem le_antisymm_iff_hasDenseConeSpan [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    (∀ φ ψ : OrderedDual X, φ ≤ ψ → ψ ≤ φ → φ = ψ) ↔ HasDenseConeSpan X := by
  refine ⟨fun hanti ↦ ?_, fun hd _ _ h₁ h₂ ↦ le_antisymm_of_hasDenseConeSpan hd h₁ h₂⟩
  rw [hasDenseConeSpan_iff]
  by_contra hnd
  simp only [Dense] at hnd
  push Not at hnd
  obtain ⟨x₀, hx₀⟩ := hnd
  let S : Submodule ℝ X := (coneSpanSubmodule X).topologicalClosure
  have hx₀S : x₀ ∉ (S : Set X) := by
    simpa [S, Submodule.topologicalClosure_coe, coneSpanSubmodule_def] using hx₀
  obtain ⟨f, u, hfu, hux⟩ :=
    geometric_hahn_banach_closed_point S.convex (Submodule.isClosed_topologicalClosure _) hx₀S
  have hf_zero : ∀ y ∈ S, f y = 0 := fun y hy ↦ by
    by_contra hne
    have hbig : f (((u + 1) / f y) • y) > u := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]; linarith
    linarith [hfu (((u + 1) / f y) • y) (S.smul_mem _ hy)]
  have hf_nonneg : ∀ x : X, 0 ≤ x → f x = 0 := fun x hx ↦
    hf_zero x (Submodule.le_topologicalClosure _ ⟨x, 0, hx, le_rfl, (sub_zero x).symm⟩)
  have hf0 : toOrderedDual f = 0 :=
    hanti _ _ (fun x hx ↦ by simp [hf_nonneg x hx])
      (nonneg_iff.mpr fun x hx ↦ by simp [hf_nonneg x hx])
  have hfx0 : f x₀ = 0 := by
    simpa using congrArg (fun φ : OrderedDual X ↦ ofOrderedDual φ x₀) hf0
  have h0u : (0 : ℝ) < u := by simpa using hfu 0 S.zero_mem
  linarith

end Pointedness

section DualMap

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_comp_le_dualMap (T : X →L[ℝ] Y) (ψ : OrderedDual Y) :
    ‖toOrderedDual ((ofOrderedDual ψ).comp T)‖ ≤ ‖T‖ * ‖ψ‖ := by
  change ‖(ofOrderedDual ψ).comp T‖ ≤ ‖T‖ * ‖ofOrderedDual ψ‖
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg T) (norm_nonneg (ofOrderedDual ψ))) fun x ↦ ?_
  calc ‖ofOrderedDual ψ (T x)‖ ≤ ‖ofOrderedDual ψ‖ * ‖T x‖ := (ofOrderedDual ψ).le_opNorm (T x)
    _ ≤ ‖ofOrderedDual ψ‖ * (‖T‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
    _ = ‖T‖ * ‖ofOrderedDual ψ‖ * ‖x‖ := by ring

/-- The continuous dual adjoint `OrderedDual Y →L[ℝ] OrderedDual X` of a continuous linear map
`T : X →L[ℝ] Y`. -/
noncomputable def dualMap (T : X →L[ℝ] Y) : OrderedDual Y →L[ℝ] OrderedDual X :=
  LinearMap.mkContinuous
    ({ toFun := fun ψ ↦ toOrderedDual ((ofOrderedDual ψ).comp T)
       map_add' := fun _ _ ↦ by ext x; simp
       map_smul' := fun _ _ ↦ by ext x; simp } : OrderedDual Y →ₗ[ℝ] OrderedDual X)
    ‖T‖ (norm_comp_le_dualMap T)

@[simp, grind =]
theorem dualMap_apply (T : X →L[ℝ] Y) (ψ : OrderedDual Y) (x : X) :
    ofOrderedDual (dualMap T ψ) x = ofOrderedDual ψ (T x) := rfl

theorem norm_dualMap_le (T : X →L[ℝ] Y) : ‖dualMap T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) (norm_comp_le_dualMap T)

variable [Preorder X] [Preorder Y]

/-- If `T : X →L[ℝ] Y` is positive, then its dual adjoint `OrderedDual.dualMap T` is positive. -/
theorem isPositiveLinearMap_dualMap_of_isPositive {T : X →L[ℝ] Y} (hT : IsPositiveLinearMap T) :
    IsPositiveLinearMap (dualMap T) :=
  fun _ hψ ↦ nonneg_iff.mpr fun x hx ↦ nonneg_iff.mp hψ (T x) (hT hx)

/-- When `Y` has a closed positive cone, `T : X →L[ℝ] Y` is positive if and only if its dual
adjoint `OrderedDual.dualMap T` is positive (by Hahn–Banach separation). -/
theorem isPositiveLinearMap_dualMap_iff [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hclosed : IsClosed {y : Y | 0 ≤ y}) (T : X →L[ℝ] Y) :
    IsPositiveLinearMap (dualMap T) ↔ IsPositiveLinearMap T := by
  refine ⟨fun hdual x hx ↦ ?_, isPositiveLinearMap_dualMap_of_isPositive⟩
  by_contra hnot
  have hconv : Convex ℝ {y : Y | 0 ≤ y} := fun a ha b hb s t hs ht _ ↦
    add_nonneg (smul_nonneg hs ha) (smul_nonneg ht hb)
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hf_nonpos : ∀ y : Y, 0 ≤ y → f y ≤ 0 := fun y hy ↦ by
    by_contra hpos
    push Not at hpos
    have ht : 0 ≤ (max u 0 + 1) / f y := by positivity
    have hlt := hfu (((max u 0 + 1) / f y) • y) (smul_nonneg ht hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith [le_max_left u 0]
  have hnegf : (0 : OrderedDual Y) ≤ toOrderedDual (-f) :=
    nonneg_iff.mpr fun y hy ↦ by simpa using neg_nonneg.mpr (hf_nonpos y hy)
  have h0u : (0 : ℝ) < u := by simpa using hfu 0 le_rfl
  have hTx : 0 ≤ -(f (T x)) := by
    simpa [dualMap_apply] using nonneg_iff.mp (hdual hnegf) x hx
  linarith

end DualMap

end OrderedDual

/-! ### Krein–Šmulian / Andô Duality of Normal and Generating Cones -/

section ConeDuality

/-- **Duality of generating and normal cones (primal generating → dual normal)**: if `X` is a
real Banach space with a closed generating positive cone, then `OrderedDual X` has a normal
positive cone. -/
theorem isNormalCone_orderedDual_of_isGeneratingCone {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    IsNormalCone (OrderedDual X) := by
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  refine ⟨c, hc, fun φ ψ hφ hφψ ↦ ?_⟩
  change ‖OrderedDual.ofOrderedDual φ‖ ≤ c * ‖OrderedDual.ofOrderedDual ψ‖
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg _)) fun x ↦ ?_
  obtain ⟨y, z, hy0, hz0, rfl, hnorm⟩ := hdecomp x
  have hφy0 : 0 ≤ OrderedDual.ofOrderedDual φ y := hφ y hy0
  have hφz0 : 0 ≤ OrderedDual.ofOrderedDual φ z := hφ z hz0
  have hφy : OrderedDual.ofOrderedDual φ y ≤ ‖OrderedDual.ofOrderedDual ψ‖ * ‖y‖ :=
    (hφψ y hy0).trans ((Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual ψ).le_opNorm y))
  have hφz : OrderedDual.ofOrderedDual φ z ≤ ‖OrderedDual.ofOrderedDual ψ‖ * ‖z‖ :=
    (hφψ z hz0).trans ((Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual ψ).le_opNorm z))
  rw [map_sub, Real.norm_eq_abs]
  have habs : |OrderedDual.ofOrderedDual φ y - OrderedDual.ofOrderedDual φ z| ≤
      OrderedDual.ofOrderedDual φ y + OrderedDual.ofOrderedDual φ z := by
    rw [abs_le]
    constructor <;> linarith
  calc |OrderedDual.ofOrderedDual φ y - OrderedDual.ofOrderedDual φ z|
      ≤ ‖OrderedDual.ofOrderedDual ψ‖ * ‖y‖ + ‖OrderedDual.ofOrderedDual ψ‖ * ‖z‖ := by linarith
    _ = ‖OrderedDual.ofOrderedDual ψ‖ * (‖y‖ + ‖z‖) := (mul_add _ _ _).symm
    _ ≤ ‖OrderedDual.ofOrderedDual ψ‖ * (c * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = c * ‖OrderedDual.ofOrderedDual ψ‖ * ‖y - z‖ := by ring

/-- **Krein–Grosberg–Andô quantitative dual decomposition**: if a real seminormed ordered space
`X` has a normal cone with constant `C > 0`, then every `φ : OrderedDual X` decomposes as
`φ = ψ₁ - ψ₂` with `0 ≤ ψ₁`, `0 ≤ ψ₂`, `‖ψ₁‖ ≤ (C + 1) * ‖φ‖`, and `‖ψ₂‖ ≤ (C + 1) * ‖φ‖`. -/
theorem exists_positive_decomp_orderedDual_of_isNormalCone {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {C : ℝ} (hC : 0 < C) (hnorm : ∀ x y : X, 0 ≤ x → x ≤ y → ‖x‖ ≤ C * ‖y‖)
    (φ : OrderedDual X) :
    ∃ ψ₁ ψ₂ : OrderedDual X, 0 ≤ ψ₁ ∧ 0 ≤ ψ₂ ∧ φ = ψ₁ - ψ₂ ∧
      ‖ψ₁‖ ≤ (C + 1) * ‖φ‖ ∧ ‖ψ₂‖ ≤ (C + 1) * ‖φ‖ := by
  let L : ℝ := (C + 1) * ‖φ‖
  have hL : 0 ≤ L := mul_nonneg (by linarith) (norm_nonneg φ)
  let S : X × X → Set ℝ := fun p ↦
    {r : ℝ | ∃ u v : X, 0 ≤ u ∧ 0 ≤ v ∧ r = ‖p.1 + u‖ + ‖p.2 - v‖}
  have hS_ne : ∀ p, (S p).Nonempty := fun p ↦ ⟨‖p.1‖ + ‖p.2‖, 0, 0, le_rfl, le_rfl, by simp⟩
  have hS_bdd : ∀ p, BddBelow (S p) := fun p ↦
    ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  let N : X × X → ℝ := fun p ↦ L * sInf (S p)
  have hN_le : ∀ p, N p ≤ L * (‖p.1‖ + ‖p.2‖) := fun p ↦
    mul_le_mul_of_nonneg_left (csInf_le (hS_bdd p) ⟨0, 0, le_rfl, le_rfl, by simp⟩) hL
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ p : X × X, N (c • p) = c * N p := fun c hc p ↦ by
    dsimp only [N]
    have hset : S (c • p) = (fun r : ℝ ↦ c * r) '' S p := by
      ext r; constructor
      · rintro ⟨u, v, hu, hv, rfl⟩
        refine ⟨‖p.1 + c⁻¹ • u‖ + ‖p.2 - c⁻¹ • v‖,
          ⟨c⁻¹ • u, c⁻¹ • v, smul_nonneg (inv_nonneg.mpr hc.le) hu,
            smul_nonneg (inv_nonneg.mpr hc.le) hv, rfl⟩, ?_⟩
        have h1 : (c • p).1 + u = c • (p.1 + c⁻¹ • u) := by simp [smul_add, smul_inv_smul₀ hc.ne']
        have h2 : (c • p).2 - v = c • (p.2 - c⁻¹ • v) := by simp [smul_sub, smul_inv_smul₀ hc.ne']
        dsimp only
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_add]
      · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩
        refine ⟨c • u, c • v, smul_nonneg hc.le hu, smul_nonneg hc.le hv, ?_⟩
        have h1 : (c • p).1 + c • u = c • (p.1 + u) := by simp [smul_add]
        have h2 : (c • p).2 - c • v = c • (p.2 - v) := by simp [smul_sub]
        dsimp only
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_add]
    have hinf : sInf (S (c • p)) = c * sInf (S p) := by
      rw [hset]; exact Real.sInf_smul_of_nonneg hc.le (S p)
    rw [hinf]; ring
  have hN_add : ∀ p q : X × X, N (p + q) ≤ N p + N q := fun p q ↦ by
    dsimp only [N]; rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_of_forall_pos_le_add fun ε hε ↦ ?_) hL
    obtain ⟨r₁, ⟨u₁, v₁, hu₁, hv₁, rfl⟩, hr₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne p) (lt_add_of_pos_right (sInf (S p)) (half_pos hε))
    obtain ⟨r₂, ⟨u₂, v₂, hu₂, hv₂, rfl⟩, hr₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne q) (lt_add_of_pos_right (sInf (S q)) (half_pos hε))
    have hle := csInf_le (hS_bdd (p + q))
      ⟨u₁ + u₂, v₁ + v₂, add_nonneg hu₁ hu₂, add_nonneg hv₁ hv₂, rfl⟩
    have h1 : ‖(p + q).1 + (u₁ + u₂)‖ ≤ ‖p.1 + u₁‖ + ‖q.1 + u₂‖ := by
      rw [show (p + q).1 + (u₁ + u₂) = (p.1 + u₁) + (q.1 + u₂) by simp only [Prod.fst_add]; abel]
      exact norm_add_le _ _
    have h2 : ‖(p + q).2 - (v₁ + v₂)‖ ≤ ‖p.2 - v₁‖ + ‖q.2 - v₂‖ := by
      rw [show (p + q).2 - (v₁ + v₂) = (p.2 - v₁) + (q.2 - v₂) by simp only [Prod.snd_add]; abel]
      exact norm_add_le _ _
    linarith
  let diag : Submodule ℝ (X × X) := LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id)
  let f₀ : diag →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ OrderedDual.ofOrderedDual φ p.val.1
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  have hf₀_le : ∀ p : diag, f₀ p ≤ N p.val := fun ⟨⟨x, y⟩, w, hw⟩ ↦ by
    obtain rfl : w = x := congrArg Prod.fst hw
    obtain rfl : w = y := congrArg Prod.snd hw
    change OrderedDual.ofOrderedDual φ w ≤ L * sInf (S (w, w))
    have hbound : ∀ r ∈ S (w, w), OrderedDual.ofOrderedDual φ w ≤ L * r := by
      rintro _ ⟨u, v, hu, hv, rfl⟩
      have hv_le : v ≤ u + v := le_add_of_nonneg_left hu
      have huv_eq : u + v = (w + u) - (w - v) := by abel
      have hvnorm : ‖v‖ ≤ C * (‖w + u‖ + ‖w - v‖) :=
        (hnorm v (u + v) hv hv_le).trans <|
          mul_le_mul_of_nonneg_left (huv_eq ▸ norm_sub_le (w + u) (w - v)) hC.le
      have hwnorm : ‖w‖ ≤ (C + 1) * (‖w + u‖ + ‖w - v‖) := by
        have h1 : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
          simpa only [sub_add_cancel] using norm_add_le (w - v) v
        nlinarith [norm_nonneg (w + u)]
      calc OrderedDual.ofOrderedDual φ w ≤ ‖OrderedDual.ofOrderedDual φ w‖ := Real.le_norm_self _
        _ ≤ ‖φ‖ * ‖w‖ := (OrderedDual.ofOrderedDual φ).le_opNorm w
        _ ≤ ‖φ‖ * ((C + 1) * (‖w + u‖ + ‖w - v‖)) :=
            mul_le_mul_of_nonneg_left hwnorm (norm_nonneg φ)
        _ = L * (‖w + u‖ + ‖w - v‖) := by dsimp only [L]; ring
    by_cases hL0 : L = 0
    · have hφ0 : ‖φ‖ = 0 := by
        have hC1 : (0 : ℝ) < C + 1 := by linarith
        exact (mul_eq_zero.mp hL0).resolve_left hC1.ne'
      have hval : OrderedDual.ofOrderedDual φ w = 0 := by
        have h1 : ‖OrderedDual.ofOrderedDual φ w‖ ≤ 0 := by
          simpa [hφ0] using (OrderedDual.ofOrderedDual φ).le_opNorm w
        exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
      rw [hval, hL0, zero_mul]
    · have hLpos : 0 < L := hL.lt_of_ne' hL0
      rw [← div_le_iff₀' hLpos]
      exact le_csInf (hS_ne (w, w)) fun r hr ↦ (div_le_iff₀' hLpos).mpr (hbound r hr)
  obtain ⟨Ψ, hΨ_ext, hΨ_le⟩ := exists_extension_of_le_sublinear ⟨diag, f₀⟩ N hN_hom hN_add hf₀_le
  have hΨ_bound : ∀ p : X × X, ‖Ψ p‖ ≤ L * (‖p.1‖ + ‖p.2‖) := fun p ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hΨ_le p).trans (hN_le p)⟩
    have hneg := (hΨ_le (-p)).trans (hN_le (-p))
    rw [map_neg] at hneg
    have hnp : ‖(-p).1‖ + ‖(-p).2‖ = ‖p.1‖ + ‖p.2‖ := by simp
    rw [hnp] at hneg
    linarith
  have hbound₁ : ∀ x : X, ‖(Ψ.comp (LinearMap.inl ℝ X X)) x‖ ≤ L * ‖x‖ := fun x ↦ by
    simpa [LinearMap.inl_apply] using hΨ_bound (x, 0)
  have hbound₂ : ∀ x : X, ‖(-(Ψ.comp (LinearMap.inr ℝ X X))) x‖ ≤ L * ‖x‖ := fun x ↦ by
    simpa [LinearMap.inr_apply, norm_neg] using hΨ_bound (0, x)
  let ψ₁_clm : StrongDual ℝ X := (Ψ.comp (LinearMap.inl ℝ X X)).mkContinuous L hbound₁
  let ψ₂_clm : StrongDual ℝ X := (-(Ψ.comp (LinearMap.inr ℝ X X))).mkContinuous L hbound₂
  refine ⟨OrderedDual.toOrderedDual ψ₁_clm, OrderedDual.toOrderedDual ψ₂_clm,
    ?_, ?_, ?_, LinearMap.mkContinuous_norm_le _ hL hbound₁,
    LinearMap.mkContinuous_norm_le _ hL hbound₂⟩
  · intro u hu
    change 0 ≤ Ψ (u, 0)
    have h0 : sInf (S (-u, 0)) ≤ 0 := csInf_le (hS_bdd (-u, 0)) ⟨u, 0, hu, le_rfl, by simp⟩
    have hle : Ψ (-u, 0) ≤ 0 := (hΨ_le (-u, 0)).trans (mul_nonpos_of_nonneg_of_nonpos hL h0)
    have hneg : Ψ (-u, 0) = -Ψ (u, 0) := by
      rw [show ((-u : X), (0 : X)) = -(u, 0) by simp, map_neg]
    linarith
  · intro v hv
    change 0 ≤ -Ψ (0, v)
    have h0 : sInf (S (0, v)) ≤ 0 := csInf_le (hS_bdd (0, v)) ⟨0, v, le_rfl, hv, by simp⟩
    have hle : Ψ (0, v) ≤ 0 := (hΨ_le (0, v)).trans (mul_nonpos_of_nonneg_of_nonpos hL h0)
    linarith
  · ext x
    have hext := hΨ_ext ⟨(x, x), ⟨x, rfl⟩⟩
    change OrderedDual.ofOrderedDual φ x = Ψ (x, 0) - (-Ψ (0, x))
    have hsum : (x, 0) + (0, x) = (x, x) := by simp
    rw [sub_neg_eq_add, ← map_add, hsum, hext]
    rfl

/-- **Krein–Šmulian / Andô duality (primal normal → dual generating)**: if a real seminormed
ordered space `X` has a normal positive cone, then `OrderedDual X` has a generating positive cone.
-/
theorem isGeneratingCone_orderedDual_of_isNormalCone {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsNormalCone X) : IsGeneratingCone (OrderedDual X) := by
  obtain ⟨C, hC, h⟩ := hnorm
  intro φ
  obtain ⟨ψ₁, ψ₂, h1, h2, hEq, _, _⟩ :=
    exists_positive_decomp_orderedDual_of_isNormalCone hC h φ
  exact ⟨ψ₁, ψ₂, h1, h2, hEq⟩

end ConeDuality

/-! ### Positive Majorized Hahn–Banach Extension Theorems -/

section PositiveExtension

/-- **Algebraic positive majorized Hahn–Banach extension**: in an ordered real vector space `X`
with a generating cone, let `Y` be a submodule, `φ : Y →ₗ[ℝ] ℝ`, and `ψ : X →ₗ[ℝ] ℝ` be positive
on `X_+`. If `φ y ≤ ψ w` whenever `0 ≤ w` and `(y : X) ≤ w`, then `φ` extends to a positive
linear functional `Φ : X →ₗ[ℝ] ℝ` with `0 ≤ Φ ≤ ψ` on `X_+`. -/
theorem exists_positive_linear_extension_of_le {X : Type*}
    [AddCommGroup X] [Preorder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    (hgen : IsGeneratingCone X) (Y : Submodule ℝ X) (φ : Y →ₗ[ℝ] ℝ) (ψ : X →ₗ[ℝ] ℝ)
    (hψ : IsPositiveLinearMap ψ)
    (hdom : ∀ (y : Y) (w : X), 0 ≤ w → (y : X) ≤ w → φ y ≤ ψ w) :
    ∃ Φ : X →ₗ[ℝ] ℝ, (∀ y : Y, Φ y = φ y) ∧ IsPositiveLinearMap Φ ∧
      ∀ ⦃x : X⦄, 0 ≤ x → Φ x ≤ ψ x := by
  let S : X → Set ℝ := fun x ↦ {r : ℝ | ∃ w : X, 0 ≤ w ∧ x ≤ w ∧ r = ψ w}
  have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ by
    obtain ⟨a, b, ha, hb, rfl⟩ := hgen x
    exact ⟨ψ a, a, ha, sub_le_self a hb, rfl⟩
  have hS_bdd : ∀ x : X, BddBelow (S x) := fun x ↦
    ⟨0, fun _ ⟨w, hw0, _, hr⟩ ↦ hr ▸ hψ hw0⟩
  let N : X → ℝ := fun x ↦ sInf (S x)
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ x : X, N (c • x) = c * N x := fun c hc x ↦ by
    dsimp only [N]
    have hset : S (c • x) = (fun r : ℝ ↦ c * r) '' S x := by
      ext r
      constructor
      · rintro ⟨w, hw0, hcxw, rfl⟩
        refine ⟨ψ (c⁻¹ • w), ⟨c⁻¹ • w, smul_nonneg (inv_nonneg.mpr hc.le) hw0, ?_, rfl⟩, ?_⟩
        · simpa [inv_smul_smul₀ hc.ne'] using
            smul_le_smul_of_nonneg_left hcxw (inv_nonneg.mpr hc.le)
        · dsimp only
          rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']
      · rintro ⟨_, ⟨w, hw0, hxw, rfl⟩, rfl⟩
        exact ⟨c • w, smul_nonneg hc.le hw0, smul_le_smul_of_nonneg_left hxw hc.le,
          by dsimp only; rw [map_smul, smul_eq_mul]⟩
    rw [hset]
    change sInf (c • S x) = c • sInf (S x)
    exact Real.sInf_smul_of_nonneg hc.le (S x)
  have hN_add : ∀ x₁ x₂ : X, N (x₁ + x₂) ≤ N x₁ + N x₂ := fun x₁ x₂ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₁, ⟨w₁, hw₁0, hx₁w₁, rfl⟩, hr₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₁) (lt_add_of_pos_right (N x₁) (half_pos hε))
    obtain ⟨r₂, ⟨w₂, hw₂0, hx₂w₂, rfl⟩, hr₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₂) (lt_add_of_pos_right (N x₂) (half_pos hε))
    have hle : N (x₁ + x₂) ≤ ψ (w₁ + w₂) :=
      csInf_le (hS_bdd (x₁ + x₂)) ⟨w₁ + w₂, add_nonneg hw₁0 hw₂0, add_le_add hx₁w₁ hx₂w₂, rfl⟩
    rw [map_add] at hle
    linarith
  have hφ_le : ∀ y : Y, φ y ≤ N y := fun y ↦
    le_csInf (hS_ne y) fun _ ⟨w, hw0, hyw, hr⟩ ↦ hr ▸ hdom y w hw0 hyw
  obtain ⟨Φ, hΦ_ext, hΦ_le⟩ := exists_extension_of_le_sublinear ⟨Y, φ⟩ N hN_hom hN_add hφ_le
  refine ⟨Φ, hΦ_ext, ?_, ?_⟩
  · intro x hx
    have hneg : N (-x) ≤ 0 :=
      csInf_le (hS_bdd (-x)) ⟨0, le_rfl, neg_nonpos.mpr hx, (map_zero ψ).symm⟩
    have hle := (hΦ_le (-x)).trans hneg
    rw [map_neg] at hle
    linarith
  · intro x hx
    exact (hΦ_le x).trans (csInf_le (hS_bdd x) ⟨x, hx, le_rfl, rfl⟩)

/-- **Banach-space positive majorized Hahn–Banach extension**: in a real Banach space `X` with a
closed generating cone, any `φ : Y →ₗ[ℝ] ℝ` dominated by a positive `ψ : OrderedDual X` in the
sense `∀ (y : Y) (w : X), 0 ≤ w → (y : X) ≤ w → φ y ≤ ψ w` extends to `Φ : OrderedDual X` with
`0 ≤ Φ ≤ ψ`. -/
theorem exists_positive_dual_extension_of_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (Y : Submodule ℝ X) (φ : Y →ₗ[ℝ] ℝ) (ψ : OrderedDual X) (hψ : 0 ≤ ψ)
    (hdom : ∀ (y : Y) (w : X), 0 ≤ w → (y : X) ≤ w → φ y ≤ OrderedDual.ofOrderedDual ψ w) :
    ∃ Φ : OrderedDual X, (∀ y : Y, OrderedDual.ofOrderedDual Φ y = φ y) ∧ 0 ≤ Φ ∧ Φ ≤ ψ := by
  obtain ⟨Φ₀, hΦ_ext, hΦ_pos, hΦ_le⟩ := exists_positive_linear_extension_of_le hgen Y φ
    (OrderedDual.ofOrderedDual ψ).toLinearMap (fun _ hx ↦ OrderedDual.nonneg_iff.mp hψ _ hx) hdom
  let Φ_clm : StrongDual ℝ X :=
    Φ₀.toContinuousLinearMapOfIsPositive hclosed hgen isNormalCone_real hΦ_pos
  exact ⟨OrderedDual.toOrderedDual Φ_clm, hΦ_ext,
    OrderedDual.nonneg_iff.mpr fun _ hx ↦ hΦ_pos hx, fun _ hx ↦ hΦ_le hx⟩

/-- **Normed-lattice positive majorized Hahn–Banach extension** (no completeness hypothesis): in
any normed Riesz space `X`, `φ : Y →ₗ[ℝ] ℝ` dominated by a positive `ψ : OrderedDual X` extends to
`Φ : OrderedDual X` with `0 ≤ Φ ≤ ψ` and `‖Φ‖ ≤ ‖ψ‖`. -/
theorem exists_positive_dual_extension_of_le_of_hasSolidNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X]
    (Y : Submodule ℝ X) (φ : Y →ₗ[ℝ] ℝ) (ψ : OrderedDual X) (hψ : 0 ≤ ψ)
    (hdom : ∀ (y : Y) (w : X), 0 ≤ w → (y : X) ≤ w → φ y ≤ OrderedDual.ofOrderedDual ψ w) :
    ∃ Φ : OrderedDual X, (∀ y : Y, OrderedDual.ofOrderedDual Φ y = φ y) ∧
      0 ≤ Φ ∧ Φ ≤ ψ ∧ ‖Φ‖ ≤ ‖ψ‖ := by
  obtain ⟨Φ₀, hΦ_ext, hΦ_pos, hΦ_le⟩ := exists_positive_linear_extension_of_le
    (IsGeneratingCone.of_lattice X) Y φ (OrderedDual.ofOrderedDual ψ).toLinearMap
    (fun _ hx ↦ OrderedDual.nonneg_iff.mp hψ _ hx) hdom
  have hbound : ∀ x : X, ‖Φ₀ x‖ ≤ ‖ψ‖ * ‖x‖ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hmono : Monotone Φ₀ := hΦ_pos.monotone
    have h1 : Φ₀ x ≤ Φ₀ |x| := hmono (le_abs_self x)
    have h2 : -Φ₀ x ≤ Φ₀ |x| := by
      rw [← map_neg]
      exact hmono (neg_le_abs x)
    have h3 : Φ₀ |x| ≤ ‖ψ‖ * ‖x‖ :=
      (hΦ_le (abs_nonneg x)).trans <|
        (Real.le_norm_self _).trans <|
          ((OrderedDual.ofOrderedDual ψ).le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]; rfl)
    exact ⟨by linarith, h1.trans h3⟩
  let Φ_clm : StrongDual ℝ X := Φ₀.mkContinuous ‖ψ‖ hbound
  refine ⟨OrderedDual.toOrderedDual Φ_clm, hΦ_ext,
    OrderedDual.nonneg_iff.mpr fun _ hx ↦ hΦ_pos hx, fun _ hx ↦ hΦ_le hx,
    LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) hbound⟩

/-- **Sublinear positive Hahn–Banach extension**: if `p : X → ℝ` is a bounded sublinear functional
with `p (-x) ≤ 0` for `0 ≤ x` and `φ : Y →ₗ[ℝ] ℝ` satisfies `φ y ≤ p y` on `Y`, then `φ` extends
to a positive `Φ : OrderedDual X` with `Φ x ≤ p x` for all `x : X` and `‖Φ‖ ≤ C`. -/
theorem exists_positive_dual_extension_of_le_sublinear {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    (Y : Submodule ℝ X) (φ : Y →ₗ[ℝ] ℝ) (p : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ x : X, p (c • x) = c * p x)
    (hp_add : ∀ x y : X, p (x + y) ≤ p x + p y)
    (hp_bdd : ∀ x : X, p x ≤ C * ‖x‖)
    (hp_neg : ∀ x : X, 0 ≤ x → p (-x) ≤ 0)
    (hφ : ∀ y : Y, φ y ≤ p y) :
    ∃ Φ : OrderedDual X, (∀ y : Y, OrderedDual.ofOrderedDual Φ y = φ y) ∧
      0 ≤ Φ ∧ (∀ x : X, OrderedDual.ofOrderedDual Φ x ≤ p x) ∧ ‖Φ‖ ≤ C := by
  obtain ⟨Φ₀, hΦ_ext, hΦ_le⟩ := exists_extension_of_le_sublinear ⟨Y, φ⟩ p hp_hom hp_add hφ
  have hbound : ∀ x : X, ‖Φ₀ x‖ ≤ C * ‖x‖ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hΦ_le x).trans (hp_bdd x)⟩
    have hneg := (hΦ_le (-x)).trans (hp_bdd (-x))
    rw [map_neg, norm_neg] at hneg
    linarith
  let Φ_clm : StrongDual ℝ X := Φ₀.mkContinuous C hbound
  refine ⟨OrderedDual.toOrderedDual Φ_clm, hΦ_ext, OrderedDual.nonneg_iff.mpr fun x hx ↦ ?_,
    hΦ_le, LinearMap.mkContinuous_norm_le _ hC hbound⟩
  have hle := (hΦ_le (-x)).trans (hp_neg x hx)
  rw [map_neg] at hle
  change 0 ≤ Φ₀ x
  linarith

end PositiveExtension

/-! ### Dual Banach Lattice Structure on `OrderedDual Z` -/

namespace StrongDual

section PosPart

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]

/-- Cone-level positive part `f⁺(u) = sup {f y : 0 ≤ y ≤ u}` of a continuous linear functional `f`
on a normed Riesz space `Z`. -/
noncomputable def posPartCone (f : StrongDual ℝ Z) (u : Z) : ℝ :=
  sSup {r : ℝ | ∃ y : Z, 0 ≤ y ∧ y ≤ u ∧ r = f y}

private lemma posPartSet_nonempty (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) :
    {r : ℝ | ∃ y : Z, 0 ≤ y ∧ y ≤ u ∧ r = f y}.Nonempty :=
  ⟨0, 0, le_rfl, hu, (map_zero f).symm⟩

variable [IsOrderedAddMonoid Z] [HasSolidNorm Z]

private lemma posPartSet_bddAbove (f : StrongDual ℝ Z) (u : Z) :
    BddAbove {r : ℝ | ∃ y : Z, 0 ≤ y ∧ y ≤ u ∧ r = f y} := by
  refine ⟨‖f‖ * ‖u‖, ?_⟩
  rintro _ ⟨y, hy0, hyu, rfl⟩
  exact (Real.le_norm_self (f y)).trans <| (f.le_opNorm y).trans <|
    mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le hy0 hyu) (norm_nonneg f)

private lemma posPartCone_zero (f : StrongDual ℝ Z) : posPartCone f 0 = 0 := by
  refine le_antisymm (csSup_le (posPartSet_nonempty f le_rfl) ?_)
    (le_csSup (posPartSet_bddAbove f 0) ⟨0, le_rfl, le_rfl, (map_zero f).symm⟩)
  rintro _ ⟨y, hy0, hyu, rfl⟩
  obtain rfl : y = 0 := le_antisymm hyu hy0
  simp

private lemma posPartCone_nonneg (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) :
    0 ≤ posPartCone f u :=
  le_csSup (posPartSet_bddAbove f u) ⟨0, le_rfl, hu, (map_zero f).symm⟩

private lemma posPartCone_le_norm_mul (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) :
    posPartCone f u ≤ ‖f‖ * ‖u‖ :=
  csSup_le (posPartSet_nonempty f hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ by
    subst hr
    exact (Real.le_norm_self (f y)).trans <| (f.le_opNorm y).trans <|
      mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le hy0 hyu) (norm_nonneg f)

private lemma posPartCone_add (f : StrongDual ℝ Z) {u₁ u₂ : Z} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    posPartCone f (u₁ + u₂) = posPartCone f u₁ + posPartCone f u₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (posPartSet_nonempty f (add_nonneg hu₁ hu₂)) ?_
    rintro _ ⟨z, hz0, hzu, rfl⟩
    let y₁ := z ⊓ u₁
    let y₂ := z - y₁
    have hy₂u : y₂ ≤ u₂ := by
      dsimp only [y₂, y₁]
      rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
      exact sup_le hu₂ (sub_le_iff_le_add'.mpr hzu)
    have h1 : f y₁ ≤ posPartCone f u₁ :=
      le_csSup (posPartSet_bddAbove f u₁) ⟨y₁, le_inf hz0 hu₁, inf_le_right, rfl⟩
    have h2 : f y₂ ≤ posPartCone f u₂ :=
      le_csSup (posPartSet_bddAbove f u₂) ⟨y₂, sub_nonneg.mpr inf_le_left, hy₂u, rfl⟩
    have hsum : f z = f y₁ + f y₂ := by
      rw [← map_add]; exact congrArg f (add_sub_cancel y₁ z).symm
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₁, ⟨y₁, hy₁0, hy₁u, rfl⟩, hr₁⟩ :=
      exists_lt_of_lt_csSup (posPartSet_nonempty f hu₁)
        (sub_lt_self (posPartCone f u₁) (half_pos hε))
    obtain ⟨r₂, ⟨y₂, hy₂0, hy₂u, rfl⟩, hr₂⟩ :=
      exists_lt_of_lt_csSup (posPartSet_nonempty f hu₂)
        (sub_lt_self (posPartCone f u₂) (half_pos hε))
    have hle : f (y₁ + y₂) ≤ posPartCone f (u₁ + u₂) :=
      le_csSup (posPartSet_bddAbove f (u₁ + u₂))
        ⟨y₁ + y₂, add_nonneg hy₁0 hy₂0, add_le_add hy₁u hy₂u, rfl⟩
    rw [map_add] at hle
    linarith

variable [PosSMulMono ℝ Z]

private lemma posPartCone_smul (f : StrongDual ℝ Z) {c : ℝ} (hc : 0 ≤ c) {u : Z} (hu : 0 ≤ u) :
    posPartCone f (c • u) = c * posPartCone f u := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [posPartCone_zero]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (posPartSet_nonempty f (smul_nonneg hcpos.le hu)) ?_
      rintro _ ⟨y, hy0, hycu, rfl⟩
      have hzu : c⁻¹ • y ≤ u := by
        simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left hycu (inv_nonneg.mpr hcpos.le)
      have hle : f (c⁻¹ • y) ≤ posPartCone f u :=
        le_csSup (posPartSet_bddAbove f u)
          ⟨c⁻¹ • y, smul_nonneg (inv_nonneg.mpr hcpos.le) hy0, hzu, rfl⟩
      have hval : f y = c * f (c⁻¹ • y) := by
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hcpos.ne']
      rw [hval]
      exact mul_le_mul_of_nonneg_left hle hcpos.le
    · change c • sSup {r : ℝ | ∃ y : Z, 0 ≤ y ∧ y ≤ u ∧ r = f y} ≤
        sSup {r : ℝ | ∃ y : Z, 0 ≤ y ∧ y ≤ c • u ∧ r = f y}
      rw [← Real.sSup_smul_of_nonneg hcpos.le]
      refine csSup_le (posPartSet_nonempty f hu).smul_set ?_
      rintro _ ⟨_, ⟨y, hy0, hyu, rfl⟩, rfl⟩
      refine le_csSup (posPartSet_bddAbove f (c • u))
        ⟨c • y, smul_nonneg hcpos.le hy0, smul_le_smul_of_nonneg_left hyu hcpos.le, ?_⟩
      change c * f y = f (c • y)
      rw [map_smul, smul_eq_mul]

/-- Linear extension `x ↦ posPartCone f x⁺ - posPartCone f x⁻` of `posPartCone f`. -/
noncomputable def posPartLinear (f : StrongDual ℝ Z) : Z →ₗ[ℝ] ℝ where
  toFun x := posPartCone f x⁺ - posPartCone f x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg (posPartCone f) h
    rw [posPartCone_add f (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      posPartCone_add f (negPart_nonneg x) (negPart_nonneg y),
      posPartCone_add f (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      posPartCone_add f (posPart_nonneg x) (posPart_nonneg y)] at hσ
    linarith
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : Z) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := Z) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : Z) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, posPartCone_smul f hc (posPart_nonneg x),
        posPartCone_smul f hc (negPart_nonneg x), mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        posPartCone_smul f hnc (negPart_nonneg x), posPartCone_smul f hnc (posPart_nonneg x)]
      ring

/-- Norm bound `‖posPartLinear f x‖ ≤ ‖f‖ * ‖x‖` for the linear positive part. -/
theorem norm_posPartLinear_le (f : StrongDual ℝ Z) (x : Z) :
    ‖posPartLinear f x‖ ≤ ‖f‖ * ‖x‖ := by
  change ‖posPartCone f x⁺ - posPartCone f x⁻‖ ≤ ‖f‖ * ‖x‖
  rw [Real.norm_eq_abs]
  have hp := posPartCone_nonneg f (posPart_nonneg x)
  have hn := posPartCone_nonneg f (negPart_nonneg x)
  have habs : |posPartCone f x⁺ - posPartCone f x⁻| ≤ posPartCone f |x| := by
    rw [← posPart_add_negPart x, posPartCone_add f (posPart_nonneg x) (negPart_nonneg x), abs_le]
    exact ⟨by linarith, by linarith⟩
  exact habs.trans <| (posPartCone_le_norm_mul f (abs_nonneg x)).trans_eq
    (by rw [norm_abs_eq_norm])

/-- The positive part `f⁺ : StrongDual ℝ Z` of a continuous linear functional `f` on a normed
Riesz space `Z`. -/
noncomputable def posPart (f : StrongDual ℝ Z) : StrongDual ℝ Z :=
  (posPartLinear f).mkContinuous ‖f‖ (norm_posPartLinear_le f)

@[simp, grind =]
theorem posPart_apply (f : StrongDual ℝ Z) (x : Z) :
    posPart f x = posPartCone f x⁺ - posPartCone f x⁻ := rfl

theorem posPart_apply_of_nonneg (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) :
    posPart f u = posPartCone f u := by
  rw [posPart_apply, posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu, posPartCone_zero, sub_zero]

theorem posPart_nonneg (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) : 0 ≤ posPart f u := by
  rw [posPart_apply_of_nonneg f hu]; exact posPartCone_nonneg f hu

theorem le_posPart_of_nonneg (f : StrongDual ℝ Z) {u : Z} (hu : 0 ≤ u) : f u ≤ posPart f u := by
  rw [posPart_apply_of_nonneg f hu]
  exact le_csSup (posPartSet_bddAbove f u) ⟨u, hu, le_rfl, rfl⟩

theorem posPart_le_of_nonneg_of_le (f g : StrongDual ℝ Z)
    (hg0 : ∀ u : Z, 0 ≤ u → 0 ≤ g u) (hfg : ∀ u : Z, 0 ≤ u → f u ≤ g u)
    {u : Z} (hu : 0 ≤ u) : posPart f u ≤ g u := by
  rw [posPart_apply_of_nonneg f hu]
  refine csSup_le (posPartSet_nonempty f hu) ?_
  rintro _ ⟨y, hy0, hyu, rfl⟩
  have h2 : g y ≤ g u := by
    have := hg0 (u - y) (sub_nonneg.mpr hyu); rw [map_sub] at this; linarith
  exact (hfg y hy0).trans h2

theorem norm_posPart_le (f : StrongDual ℝ Z) : ‖posPart f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) (norm_posPartLinear_le f)

end PosPart

end StrongDual

namespace OrderedDual

section DualLattice

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
  [PosSMulMono ℝ Z] [HasSolidNorm Z]

/-- Binary supremum on `OrderedDual Z` defined via `StrongDual.posPart`. -/
noncomputable def dualSup (φ ψ : OrderedDual Z) : OrderedDual Z :=
  toOrderedDual (StrongDual.posPart (ofOrderedDual (φ - ψ))) + ψ

/-- `φ ≤ dualSup φ ψ` in `OrderedDual Z`. -/
theorem le_dualSup_left (φ ψ : OrderedDual Z) : φ ≤ dualSup φ ψ := fun u hu ↦ by
  have h := StrongDual.le_posPart_of_nonneg (ofOrderedDual (φ - ψ)) hu
  dsimp only [dualSup]
  simp only [map_add, map_sub, ofOrderedDual_toOrderedDual, add_apply, sub_apply] at h ⊢
  linarith

/-- `ψ ≤ dualSup φ ψ` in `OrderedDual Z`. -/
theorem le_dualSup_right (φ ψ : OrderedDual Z) : ψ ≤ dualSup φ ψ := fun u hu ↦ by
  have h := StrongDual.posPart_nonneg (ofOrderedDual (φ - ψ)) hu
  dsimp only [dualSup]
  simp only [map_add, ofOrderedDual_toOrderedDual, add_apply]
  linarith

/-- `dualSup φ ψ` is the least upper bound of `φ` and `ψ` in `OrderedDual Z`. -/
theorem dualSup_le (φ ψ χ : OrderedDual Z) (hφ : φ ≤ χ) (hψ : ψ ≤ χ) :
    dualSup φ ψ ≤ χ := fun u hu ↦ by
  have h := StrongDual.posPart_le_of_nonneg_of_le (ofOrderedDual (φ - ψ)) (ofOrderedDual (χ - ψ))
    (fun v hv ↦ by simp only [map_sub, sub_apply]; linarith [hψ v hv])
    (fun v hv ↦ by simp only [map_sub, sub_apply]; linarith [hφ v hv]) hu
  dsimp only [dualSup]
  simp only [map_add, map_sub, ofOrderedDual_toOrderedDual, add_apply, sub_apply] at h ⊢
  linarith

/-- Vector lattice (`Lattice`) structure on `OrderedDual Z` for any normed Riesz space `Z`. -/
noncomputable instance instLattice : Lattice (OrderedDual Z) where
  __ := instPartialOrder
  sup := dualSup
  le_sup_left := le_dualSup_left
  le_sup_right := le_dualSup_right
  sup_le := dualSup_le
  inf φ ψ := -dualSup (-φ) (-ψ)
  inf_le_left φ ψ u hu := by
    have h := le_dualSup_left (-φ) (-ψ) u hu
    simp only [map_neg, neg_apply] at h ⊢; linarith
  inf_le_right φ ψ u hu := by
    have h := le_dualSup_right (-φ) (-ψ) u hu
    simp only [map_neg, neg_apply] at h ⊢; linarith
  le_inf φ ψ χ hφ hψ u hu := by
    have h := dualSup_le (-ψ) (-χ) (-φ)
      (fun v hv ↦ by simp only [map_neg, neg_apply]; linarith [hφ v hv])
      (fun v hv ↦ by simp only [map_neg, neg_apply]; linarith [hψ v hv]) u hu
    simp only [map_neg, neg_apply] at h ⊢; linarith

/-- On nonnegative functionals `0 ≤ φ, ψ` in `OrderedDual Z`, the lattice supremum `φ ⊔ ψ`
coincides with `StrongDual.rieszKantorovichSup`. -/
theorem sup_eq_rieszKantorovichSup {φ ψ : OrderedDual Z} (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) :
    φ ⊔ ψ = toOrderedDual (StrongDual.rieszKantorovichSup (ofOrderedDual φ) (ofOrderedDual ψ)
      (fun _ hx ↦ nonneg_iff.mp hφ _ hx) (fun _ hx ↦ nonneg_iff.mp hψ _ hx)) := by
  let fₚ : Z →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (ofOrderedDual φ).toLinearMap
    fun _ hx ↦ nonneg_iff.mp hφ _ hx
  let gₚ : Z →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (ofOrderedDual ψ).toLinearMap
    fun _ hx ↦ nonneg_iff.mp hψ _ hx
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro u hu
    rw [ofOrderedDual_toOrderedDual, StrongDual.rieszKantorovichSup_apply]
    exact PositiveLinearMap.le_rieszKantorovichSup_left fₚ gₚ hu
  · intro u hu
    rw [ofOrderedDual_toOrderedDual, StrongDual.rieszKantorovichSup_apply]
    exact PositiveLinearMap.le_rieszKantorovichSup_right fₚ gₚ hu
  · intro u hu
    rw [ofOrderedDual_toOrderedDual, StrongDual.rieszKantorovichSup_apply]
    let hₚ : Z →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (ofOrderedDual (φ ⊔ ψ)).toLinearMap
      fun _ hx ↦ nonneg_iff.mp (hφ.trans le_sup_left) _ hx
    have hle : PositiveLinearMap.rieszKantorovichSup fₚ gₚ ≤ hₚ :=
      PositiveLinearMap.rieszKantorovichSup_le_iff.mpr
        ⟨fun _ hx ↦ (le_sup_left (a := φ) (b := ψ)) _ hx,
          fun _ hx ↦ (le_sup_right (a := φ) (b := ψ)) _ hx⟩
    exact hle hu

/-- Pointwise bound `ofOrderedDual |ψ| u ≤ ‖ψ‖ * ‖u‖` for `0 ≤ u` in a normed Riesz space `Z`. -/
theorem abs_apply_le_norm_mul (ψ : OrderedDual Z) {u : Z} (hu : 0 ≤ u) :
    ofOrderedDual |ψ| u ≤ ‖ψ‖ * ‖u‖ := by
  have habs_eq : |ψ| = toOrderedDual (StrongDual.posPart (ofOrderedDual (ψ + ψ))) - ψ := by
    change dualSup ψ (-ψ) = _
    simp only [dualSup, sub_eq_add_neg, neg_neg]
  rw [habs_eq, map_sub, ofOrderedDual_toOrderedDual, sub_apply,
    StrongDual.posPart_apply_of_nonneg _ hu]
  have hle : StrongDual.posPartCone (ofOrderedDual (ψ + ψ)) u ≤ ‖ψ‖ * ‖u‖ + ofOrderedDual ψ u := by
    refine csSup_le ⟨0, 0, le_rfl, hu, (map_zero _).symm⟩ ?_
    rintro _ ⟨y, hy0, hyu, rfl⟩
    have h2y : ofOrderedDual (ψ + ψ) y - ofOrderedDual ψ u = ofOrderedDual ψ (y + y - u) := by
      simp only [map_add, map_sub, add_apply]
    have hle_abs : |y + y - u| ≤ u :=
      sup_le (sub_le_iff_le_add.mpr (add_le_add hyu hyu)) <| by
        rw [neg_sub]; exact sub_le_self u (add_nonneg hy0 hy0)
    have hnorm_2y : ‖y + y - u‖ ≤ ‖u‖ :=
      HasSolidNorm.solid (y := u) (hle_abs.trans_eq (abs_of_nonneg hu).symm)
    have hbound : ofOrderedDual ψ (y + y - u) ≤ ‖ψ‖ * ‖u‖ :=
      (Real.le_norm_self _).trans <|
        ((ofOrderedDual ψ).le_opNorm (y + y - u)).trans <|
          mul_le_mul_of_nonneg_left hnorm_2y (norm_nonneg (ofOrderedDual ψ))
    linarith
  linarith

/-- Solid norm instance on `OrderedDual Z` for any normed Riesz space `Z`, making `OrderedDual Z`
a Banach lattice. -/
instance instHasSolidNorm : HasSolidNorm (OrderedDual Z) where
  solid φ ψ hφψ := by
    change ‖ofOrderedDual φ‖ ≤ ‖ψ‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have hpos_bound : ∀ z : Z, ofOrderedDual φ z ≤ ofOrderedDual |φ| |z| := fun z ↦ by
      have h1 : ofOrderedDual φ z⁺ ≤ ofOrderedDual |φ| z⁺ := le_abs_self φ z⁺ (posPart_nonneg z)
      have h2 : -(ofOrderedDual φ z⁻) ≤ ofOrderedDual |φ| z⁻ := by
        simpa using neg_le_abs φ z⁻ (negPart_nonneg z)
      have h3 : ofOrderedDual φ z = ofOrderedDual φ z⁺ - ofOrderedDual φ z⁻ := by
        rw [← map_sub, posPart_sub_negPart]
      have h4 : ofOrderedDual |φ| |z| = ofOrderedDual |φ| z⁺ + ofOrderedDual |φ| z⁻ := by
        rw [← map_add, posPart_add_negPart]
      linarith
    have hupper : ofOrderedDual |φ| |x| ≤ ‖ψ‖ * ‖x‖ :=
      (hφψ |x| (abs_nonneg x)).trans <|
        (abs_apply_le_norm_mul ψ (abs_nonneg x)).trans_eq (by rw [norm_abs_eq_norm])
    refine ⟨?_, (hpos_bound x).trans hupper⟩
    have hneg := hpos_bound (-x)
    rw [map_neg, abs_neg] at hneg
    linarith

end DualLattice

end OrderedDual

/-! ### Concrete Non-Vacuity Witnesses on `ℝ` -/

section RealWitnesses

/-- The ordered dual of `ℝ` has a normal positive cone. -/
theorem isNormalCone_orderedDual_real : IsNormalCone (OrderedDual ℝ) :=
  isNormalCone_orderedDual_of_isGeneratingCone isClosed_Ici isGeneratingCone_real

/-- The ordered dual of `ℝ` has a generating positive cone. -/
theorem isGeneratingCone_orderedDual_real : IsGeneratingCone (OrderedDual ℝ) :=
  isGeneratingCone_orderedDual_of_isNormalCone isNormalCone_real

/-- The ordered dual of `ℝ` carries a solid Banach-lattice norm. -/
theorem hasSolidNorm_orderedDual_real : HasSolidNorm (OrderedDual ℝ) := inferInstance

end RealWitnesses

end
