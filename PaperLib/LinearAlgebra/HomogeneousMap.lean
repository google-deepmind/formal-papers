/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Degree-1 Homogeneous Maps Between Modules and Vector Spaces

A map `f : X → Y` between types carrying scalar actions of `R` is *homogeneous of degree `1`*
(`IsHomogeneousMap R f`) if `f (r • x) = r • f x` for all `r : R` and `x : X`. This module
develops `IsHomogeneousMap`, the bundled type `HomogeneousMap R X Y` with its module structure and
canonical linear embedding `HomogeneousMap.linearHom`, and the field-theoretic structure over a
field `F`: two-point linear interpolation (without finite-dimensionality), automatic linearity in
dimension `≤ 1`, explicit rational nonlinear homogeneous maps from linearly independent dual
functionals, and the exact linearity dichotomy `linearSubmodule F X Y = ⊤ ↔ finrank F X ≤ 1 ∨
Subsingleton Y`.

## Main declarations

- `IsHomogeneousMap`: predicate `∀ r x, f (r • x) = r • f x` with `isHomogeneousMap_def`,
  `isHomogeneousMap_iff`, `IsHomogeneousMap.map_zero`, algebraic closure lemmas, and bridges
  from `IsLinearMap` and `LinearMap`.
- `HomogeneousMap`: bundled degree-`1` homogeneous maps with `FunLike`, `AddCommMonoid`,
  `AddCommGroup`, `Module R`, composition `HomogeneousMap.comp`, linear embedding
  `HomogeneousMap.ofLinearMap` / `HomogeneousMap.linearHom`, and the submodule of linear maps
  `HomogeneousMap.linearSubmodule`.
- `HomogeneousMap.exists_linearMap_eq_pair`: two-point linear interpolation over a field `F`.
- `HomogeneousMap.mem_linearSubmodule_of_finrank_le_one`: automatic linearity when
  `Module.finrank F X ≤ 1`.
- `HomogeneousMap.rational` and `HomogeneousMap.rational_notMem_linearSubmodule`: explicit
  nonlinear homogeneous maps from linearly independent pairs of dual functionals.
- `HomogeneousMap.linearSubmodule_eq_top_iff`: exact linearity dichotomy
  `linearSubmodule F X Y = ⊤ ↔ Module.finrank F X ≤ 1 ∨ Subsingleton Y`.
- `HomogeneousMap.linearSubmodule_fin_one_rat_eq_top`,
  `HomogeneousMap.rational_fin_two_rat_notMem_linearSubmodule`, and
  `HomogeneousMap.not_isHomogeneousMap_const_one_rat`: non-vacuity and non-tautology witnesses on
  `Fin 1 → ℚ`, `Fin 2 → ℚ`, and `ℚ`.

## References

* Yang Chen, Yongqi Luo, Junzi Xu, *Module-Valued 2-Local Derivations on Reductive Lie
  Algebras*, arXiv:2608.20681 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Predicate `IsHomogeneousMap` -/

section Predicate

variable {R : Type*} {X Y Z : Type*}

/-- A map `f : X → Y` between types with scalar actions of `R` is homogeneous of degree `1` if it
commutes with scalar multiplication: `f (r • x) = r • f x` for all `r : R` and `x : X`. -/
def IsHomogeneousMap (R : Type*) {X Y : Type*} [SMul R X] [SMul R Y] (f : X → Y) : Prop :=
  ∀ (r : R) (x : X), f (r • x) = r • f x

theorem isHomogeneousMap_def [SMul R X] [SMul R Y] {f : X → Y} :
    IsHomogeneousMap R f ↔ ∀ (r : R) (x : X), f (r • x) = r • f x :=
  Iff.rfl

@[simp, grind =]
theorem isHomogeneousMap_iff [SMul R X] [SMul R Y] {f : X → Y} :
    IsHomogeneousMap R f ↔ ∀ (r : R) (x : X), f (r • x) = r • f x :=
  Iff.rfl

namespace IsHomogeneousMap

theorem map_smul [SMul R X] [SMul R Y] {f : X → Y} (hf : IsHomogeneousMap R f) (r : R) (x : X) :
    f (r • x) = r • f x :=
  hf r x

theorem id [SMul R X] : IsHomogeneousMap R (id : X → X) :=
  fun _ _ ↦ rfl

theorem comp [SMul R X] [SMul R Y] [SMul R Z] {g : Y → Z} {f : X → Y}
    (hg : IsHomogeneousMap R g) (hf : IsHomogeneousMap R f) :
    IsHomogeneousMap R (g ∘ f) :=
  fun r x ↦ by simp only [Function.comp_apply, hf r x, hg r (f x)]

/-- A degree-`1` homogeneous map between `R`-modules maps `0` to `0`. -/
theorem map_zero [Semiring R] [AddCommMonoid X] [AddCommMonoid Y] [Module R X] [Module R Y]
    {f : X → Y} (hf : IsHomogeneousMap R f) : f 0 = 0 := by
  have h := hf 0 0
  rwa [zero_smul, zero_smul] at h

theorem zero [SMul R X] [Zero Y] [SMulZeroClass R Y] :
    IsHomogeneousMap R (0 : X → Y) :=
  fun r _ ↦ (smul_zero r).symm

theorem add [SMul R X] [AddZeroClass Y] [DistribSMul R Y] {f g : X → Y}
    (hf : IsHomogeneousMap R f) (hg : IsHomogeneousMap R g) :
    IsHomogeneousMap R (f + g) :=
  fun r x ↦ by simp only [Pi.add_apply, hf r x, hg r x, smul_add]

theorem neg [SMul R X] [AddGroup Y] [DistribSMul R Y] {f : X → Y}
    (hf : IsHomogeneousMap R f) :
    IsHomogeneousMap R (-f) :=
  fun r x ↦ by simp only [Pi.neg_apply, hf r x, smul_neg]

theorem sub [SMul R X] [AddGroup Y] [DistribSMul R Y] {f g : X → Y}
    (hf : IsHomogeneousMap R f) (hg : IsHomogeneousMap R g) :
    IsHomogeneousMap R (f - g) :=
  fun r x ↦ by simp only [Pi.sub_apply, hf r x, hg r x, smul_sub]

theorem smul {S : Type*} [SMul R X] [SMul R Y] [SMul S Y] [SMulCommClass R S Y]
    (s : S) {f : X → Y} (hf : IsHomogeneousMap R f) :
    IsHomogeneousMap R (s • f) :=
  fun r x ↦ by simp only [Pi.smul_apply, hf r x, smul_comm]

end IsHomogeneousMap

theorem IsLinearMap.isHomogeneousMap [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
    [Module R X] [Module R Y] {f : X → Y} (hf : IsLinearMap R f) :
    IsHomogeneousMap R f :=
  hf.map_smul

theorem LinearMap.isHomogeneousMap [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
    [Module R X] [Module R Y] (L : X →ₗ[R] Y) :
    IsHomogeneousMap R L :=
  fun r x ↦ L.map_smul r x

end Predicate

/-! ### Bundled `HomogeneousMap` -/

/-- A bundled degree-`1` homogeneous map `f : X → Y` between types with scalar actions of `R`,
satisfying `f (r • x) = r • f x` for all `r : R` and `x : X`. -/
@[ext]
structure HomogeneousMap (R X Y : Type*) [SMul R X] [SMul R Y] where
  /-- The underlying function of a homogeneous map. -/
  toFun : X → Y
  /-- Homogeneity of degree `1`: `toFun (r • x) = r • toFun x`. -/
  map_smul' : ∀ (r : R) (x : X), toFun (r • x) = r • toFun x

namespace HomogeneousMap

/-- The identity map as a degree-`1` homogeneous map. -/
def id (R X : Type*) [SMul R X] : HomogeneousMap R X X where
  toFun := _root_.id
  map_smul' _ _ := rfl

section Basic

variable {R X Y Z : Type*} [SMul R X] [SMul R Y] [SMul R Z]

instance instFunLike : FunLike (HomogeneousMap R X Y) X Y where
  coe H := H.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : ∀ (r : R) (x : X), f (r • x) = r • f x) :
    ((⟨f, hf⟩ : HomogeneousMap R X Y) : X → Y) = f :=
  rfl

@[simp, grind =]
theorem map_smul (H : HomogeneousMap R X Y) (r : R) (x : X) :
    H (r • x) = r • H x :=
  H.map_smul' r x

theorem isHomogeneousMap (H : HomogeneousMap R X Y) : IsHomogeneousMap R H :=
  H.map_smul'

@[simp, grind =]
theorem id_apply (x : X) : id R X x = x :=
  rfl

/-- Composition of degree-`1` homogeneous maps. -/
def comp (G : HomogeneousMap R Y Z) (H : HomogeneousMap R X Y) : HomogeneousMap R X Z where
  toFun x := G (H x)
  map_smul' r x := by rw [H.map_smul, G.map_smul]

@[simp, grind =]
theorem comp_apply (G : HomogeneousMap R Y Z) (H : HomogeneousMap R X Y) (x : X) :
    (G.comp H) x = G (H x) :=
  rfl

@[simp]
theorem comp_id (H : HomogeneousMap R X Y) : H.comp (id R X) = H :=
  rfl

@[simp]
theorem id_comp (H : HomogeneousMap R X Y) : (id R Y).comp H = H :=
  rfl

theorem comp_assoc {W : Type*} [SMul R W]
    (F : HomogeneousMap R Z W) (G : HomogeneousMap R Y Z) (H : HomogeneousMap R X Y) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  rfl

end Basic

section AlgebraicStructure

variable {R X Y : Type*} [SMul R X]

/-- Pointwise zero homogeneous map. -/
instance instZero [Zero Y] [SMulZeroClass R Y] : Zero (HomogeneousMap R X Y) where
  zero := ⟨0, IsHomogeneousMap.zero⟩

@[simp, grind =]
theorem zero_apply [Zero Y] [SMulZeroClass R Y] (x : X) :
    (0 : HomogeneousMap R X Y) x = 0 :=
  rfl

/-- Pointwise addition of homogeneous maps. -/
instance instAdd [AddZeroClass Y] [DistribSMul R Y] : Add (HomogeneousMap R X Y) where
  add f g := ⟨f + g, f.isHomogeneousMap.add g.isHomogeneousMap⟩

@[simp, grind =]
theorem add_apply [AddZeroClass Y] [DistribSMul R Y]
    (f g : HomogeneousMap R X Y) (x : X) :
    (f + g) x = f x + g x :=
  rfl

/-- Pointwise negation of a homogeneous map. -/
instance instNeg [AddGroup Y] [DistribSMul R Y] : Neg (HomogeneousMap R X Y) where
  neg f := ⟨-f, f.isHomogeneousMap.neg⟩

@[simp, grind =]
theorem neg_apply [AddGroup Y] [DistribSMul R Y] (f : HomogeneousMap R X Y) (x : X) :
    (-f) x = -(f x) :=
  rfl

/-- Pointwise subtraction of homogeneous maps. -/
instance instSub [AddGroup Y] [DistribSMul R Y] : Sub (HomogeneousMap R X Y) where
  sub f g := ⟨f - g, f.isHomogeneousMap.sub g.isHomogeneousMap⟩

@[simp, grind =]
theorem sub_apply [AddGroup Y] [DistribSMul R Y]
    (f g : HomogeneousMap R X Y) (x : X) :
    (f - g) x = f x - g x :=
  rfl

/-- Pointwise scalar multiplication of homogeneous maps by a commuting scalar action. -/
instance instSMul {S : Type*} [SMul R Y] [SMul S Y] [SMulCommClass R S Y] :
    SMul S (HomogeneousMap R X Y) where
  smul s f := ⟨s • (f : X → Y), f.isHomogeneousMap.smul s⟩

@[simp, grind =]
theorem smul_apply {S : Type*} [SMul R Y] [SMul S Y] [SMulCommClass R S Y]
    (s : S) (f : HomogeneousMap R X Y) (x : X) :
    (s • f) x = s • f x :=
  rfl

/-- `AddCommMonoid` structure on `HomogeneousMap R X Y` inherited pointwise from `Y`. -/
instance instAddCommMonoid [AddCommMonoid Y] [DistribSMul R Y] :
    AddCommMonoid (HomogeneousMap R X Y) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `AddCommGroup` structure on `HomogeneousMap R X Y` inherited pointwise from `Y`. -/
instance instAddCommGroup [AddCommGroup Y] [DistribSMul R Y] :
    AddCommGroup (HomogeneousMap R X Y) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module R` structure on `HomogeneousMap R X Y` over a commutative semiring `R`. -/
instance instModule [CommSemiring R] [AddCommMonoid Y] [Module R Y] :
    Module R (HomogeneousMap R X Y) :=
  DFunLike.coe_injective.module R
    { toFun := fun f ↦ (f : X → Y)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

end AlgebraicStructure

/-! ### Module Properties and Linear Submodule -/

section ModuleMaps

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [AddCommMonoid Y]
  [Module R X] [Module R Y]

@[simp, grind =]
theorem map_zero (H : HomogeneousMap R X Y) : H 0 = 0 :=
  H.isHomogeneousMap.map_zero

/-- View a linear map as a degree-`1` homogeneous map. -/
def ofLinearMap (L : X →ₗ[R] Y) : HomogeneousMap R X Y where
  toFun := L
  map_smul' := L.map_smul

@[simp, grind =]
theorem ofLinearMap_apply (L : X →ₗ[R] Y) (x : X) :
    ofLinearMap L x = L x :=
  rfl

theorem ofLinearMap_injective :
    Function.Injective (ofLinearMap (R := R) (X := X) (Y := Y)) := by
  intro L₁ L₂ h
  ext x
  exact DFunLike.congr_fun h x

end ModuleMaps

section LinearSubmodule

variable (R X Y : Type*) [CommSemiring R] [AddCommMonoid X] [AddCommMonoid Y]
  [Module R X] [Module R Y]

/-- The canonical `R`-linear embedding of `X →ₗ[R] Y` into `HomogeneousMap R X Y`. -/
def linearHom : (X →ₗ[R] Y) →ₗ[R] HomogeneousMap R X Y where
  toFun := ofLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearHom_apply (L : X →ₗ[R] Y) :
    linearHom R X Y L = ofLinearMap L :=
  rfl

theorem linearHom_injective : Function.Injective (linearHom R X Y) :=
  ofLinearMap_injective

/-- The `R`-submodule of linear maps inside `HomogeneousMap R X Y`. -/
def linearSubmodule : Submodule R (HomogeneousMap R X Y) :=
  LinearMap.range (linearHom R X Y)

theorem linearSubmodule_def :
    linearSubmodule R X Y = LinearMap.range (linearHom R X Y) :=
  rfl

@[simp, grind =]
theorem mem_linearSubmodule {H : HomogeneousMap R X Y} :
    H ∈ linearSubmodule R X Y ↔ ∃ L : X →ₗ[R] Y, ofLinearMap L = H :=
  Iff.rfl

/-- A homogeneous map lies in `linearSubmodule R X Y` if and only if it is `R`-linear. -/
theorem mem_linearSubmodule_iff {H : HomogeneousMap R X Y} :
    H ∈ linearSubmodule R X Y ↔ IsLinearMap R H := by
  constructor
  · rintro ⟨L, rfl⟩
    exact L.isLinear
  · intro hL
    exact ⟨hL.mk' H, rfl⟩

/-- A homogeneous map lies in `linearSubmodule R X Y` if and only if it is additive. -/
theorem mem_linearSubmodule_iff_add {H : HomogeneousMap R X Y} :
    H ∈ linearSubmodule R X Y ↔ ∀ x y : X, H (x + y) = H x + H y := by
  rw [mem_linearSubmodule_iff]
  exact ⟨fun hL ↦ hL.map_add, fun hadd ↦ ⟨hadd, H.map_smul⟩⟩

end LinearSubmodule

/-! ### Field-Theoretic Structure: Interpolation, Rational Maps, and Dichotomy -/

section FieldResults

variable {F X Y : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- **Two-point linear interpolation**: for every degree-`1` homogeneous map
`H : HomogeneousMap F X Y` between vector spaces over a field `F` (with no finite-dimensionality
hypothesis) and every pair `a, b : X`, there exists a linear map `L : X →ₗ[F] Y` satisfying
`L a = H a` and `L b = H b`. -/
theorem exists_linearMap_eq_pair (H : HomogeneousMap F X Y) (a b : X) :
    ∃ L : X →ₗ[F] Y, L a = H a ∧ L b = H b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      exact ⟨0, by simp, by simp⟩
    · have hbn : b ∉ (⊥ : Submodule F X) := by simp [hb]
      obtain ⟨L, _, hLb⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F X) →ₗ[F] Y)
        hbn (H b)
      exact ⟨L, by simp, hLb⟩
  · have han : a ∉ (⊥ : Submodule F X) := by simp [ha]
    obtain ⟨L₁, _, hLa⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule F X) →ₗ[F] Y)
      han (H a)
    by_cases hb : b ∈ Submodule.span F ({a} : Set X)
    · rw [Submodule.mem_span_singleton] at hb
      obtain ⟨c, rfl⟩ := hb
      exact ⟨L₁, hLa, by rw [L₁.map_smul, hLa, H.map_smul]⟩
    · let p : Submodule F X := Submodule.span F ({a} : Set X)
      obtain ⟨L, hLp, hLb⟩ := LinearMap.exists_extend_of_notMem (L₁.comp p.subtype) hb (H b)
      refine ⟨L, ?_, hLb⟩
      have hap : a ∈ p := Submodule.subset_span (Set.mem_singleton a)
      have hcomp := LinearMap.congr_fun hLp ⟨a, hap⟩
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, hLa] using hcomp

/-- Over a field `F`, every degree-`1` homogeneous map from a vector space of dimension at most `1`
is automatically linear. -/
theorem mem_linearSubmodule_of_finrank_le_one [FiniteDimensional F X]
    (hdim : Module.finrank F X ≤ 1) (H : HomogeneousMap F X Y) :
    H ∈ linearSubmodule F X Y := by
  rw [mem_linearSubmodule_iff_add]
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hdim
  intro x y
  obtain ⟨cx, rfl⟩ := hv x
  obtain ⟨cy, rfl⟩ := hv y
  rw [← add_smul, H.map_smul, H.map_smul, H.map_smul, add_smul]

/-- Explicit rational homogeneous map of degree `1` associated to dual functionals
`α, β : Module.Dual F X` and a target vector `v₀ : Y`, defined by
`z ↦ (α z ^ 2 * (β z)⁻¹) • v₀` when `β z ≠ 0` and `0` when `β z = 0`. -/
noncomputable def rational (α β : Module.Dual F X) (v₀ : Y) : HomogeneousMap F X Y where
  toFun z := by
    classical
    exact if β z ≠ 0 then (α z ^ 2 * (β z)⁻¹) • v₀ else 0
  map_smul' r z := by
    classical
    by_cases hr : r = 0
    · subst hr
      simp
    · by_cases hβ : β z = 0
      · simp [hβ]
      · have hβr : β (r • z) ≠ 0 := by
          rw [LinearMap.map_smul, smul_eq_mul]
          exact mul_ne_zero hr hβ
        have h₁ : (if β (r • z) ≠ 0 then (α (r • z) ^ 2 * (β (r • z))⁻¹) • v₀ else 0) =
            (α (r • z) ^ 2 * (β (r • z))⁻¹) • v₀ := by
          simp only [ne_eq, hβr, not_false_eq_true, ↓reduceIte]
        have h₂ : (if β z ≠ 0 then (α z ^ 2 * (β z)⁻¹) • v₀ else 0) =
            (α z ^ 2 * (β z)⁻¹) • v₀ := by
          simp only [ne_eq, hβ, not_false_eq_true, ↓reduceIte]
        rw [h₁, h₂, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, smul_smul]
        congr 1
        field_simp [hr, hβ]

@[simp]
theorem rational_apply_of_ne_zero {α β : Module.Dual F X} {v₀ : Y} {z : X} (hβ : β z ≠ 0) :
    rational α β v₀ z = (α z ^ 2 * (β z)⁻¹) • v₀ := by
  classical
  change (if β z ≠ 0 then (α z ^ 2 * (β z)⁻¹) • v₀ else 0) = _
  simp only [ne_eq, hβ, not_false_eq_true, ↓reduceIte]

@[simp]
theorem rational_apply_of_eq_zero {α β : Module.Dual F X} {v₀ : Y} {z : X} (hβ : β z = 0) :
    rational α β v₀ z = 0 := by
  classical
  change (if β z ≠ 0 then (α z ^ 2 * (β z)⁻¹) • v₀ else 0) = _
  simp [hβ]

theorem rational_def (α β : Module.Dual F X) (v₀ : Y) (z : X) [Decidable (β z ≠ 0)] :
    rational α β v₀ z = if β z ≠ 0 then (α z ^ 2 * (β z)⁻¹) • v₀ else 0 := by
  by_cases hβ : β z = 0
  · simp [hβ]
  · simp [hβ]

private lemma exists_dual_pair_witness {α β : Module.Dual F X}
    (hli : LinearIndependent F ![α, β]) :
    ∃ x y : X, α x = 1 ∧ β x = 0 ∧ α y = 0 ∧ β y = 1 := by
  have hα_not : α ∉ Submodule.span F ({β} : Set (Module.Dual F X)) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hzero := hli.eq_zero_of_pair (s := (1 : F)) (t := -c) (by
      rw [one_smul, neg_smul, ← hc, add_neg_cancel])
    exact one_ne_zero hzero.1
  have hβ_not : β ∉ Submodule.span F ({α} : Set (Module.Dual F X)) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hzero := hli.eq_zero_of_pair (s := -c) (t := (1 : F)) (by
      rw [one_smul, neg_smul, ← hc, neg_add_cancel])
    exact one_ne_zero hzero.2
  have hker_not_le₁ : ¬ LinearMap.ker β ≤ LinearMap.ker α := by
    intro hle
    have hinf : (⨅ _ : Unit, LinearMap.ker β) ≤ LinearMap.ker α := by simpa using hle
    have hspan := mem_span_of_iInf_ker_le_ker hinf
    exact hα_not (by simpa [Set.range_const] using hspan)
  have hker_not_le₂ : ¬ LinearMap.ker α ≤ LinearMap.ker β := by
    intro hle
    have hinf : (⨅ _ : Unit, LinearMap.ker α) ≤ LinearMap.ker β := by simpa using hle
    have hspan := mem_span_of_iInf_ker_le_ker hinf
    exact hβ_not (by simpa [Set.range_const] using hspan)
  rw [not_le_iff_exists_mem_notMem] at hker_not_le₁ hker_not_le₂
  obtain ⟨x₀, hx₀β, hx₀α⟩ := hker_not_le₁
  obtain ⟨y₀, hy₀α, hy₀β⟩ := hker_not_le₂
  rw [LinearMap.mem_ker] at hx₀β hx₀α hy₀α hy₀β
  refine ⟨(α x₀)⁻¹ • x₀, (β y₀)⁻¹ • y₀, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀α]
  · rw [LinearMap.map_smul, hx₀β, smul_zero]
  · rw [LinearMap.map_smul, hy₀α, smul_zero]
  · rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀β]

/-- If `α, β : Module.Dual F X` are linearly independent and `v₀ ≠ 0`, then `rational α β v₀` is
not linear. -/
theorem rational_notMem_linearSubmodule {α β : Module.Dual F X} {v₀ : Y}
    (hli : LinearIndependent F ![α, β]) (hv₀ : v₀ ≠ 0) :
    rational α β v₀ ∉ linearSubmodule F X Y := by
  rw [mem_linearSubmodule_iff_add]
  intro hadd
  obtain ⟨x, y, hαx, hβx, hαy, hβy⟩ := exists_dual_pair_witness hli
  have hβxy : β (x + y) = 1 := by rw [map_add, hβx, hβy, zero_add]
  have hαxy : α (x + y) = 1 := by rw [map_add, hαx, hαy, add_zero]
  have hsum := hadd x y
  rw [rational_apply_of_ne_zero (by rw [hβxy]; exact one_ne_zero),
    rational_apply_of_eq_zero hβx,
    rational_apply_of_ne_zero (by rw [hβy]; exact one_ne_zero),
    hαxy, hβxy, hαy, hβy] at hsum
  simp only [one_pow, inv_one, mul_one, one_smul, zero_pow two_ne_zero, zero_smul,
    add_zero] at hsum
  exact hv₀ hsum

/-- **Exact linearity dichotomy**: for a finite-dimensional vector space `X` over a field `F`,
every degree-`1` homogeneous map `X → Y` is linear if and only if `Module.finrank F X ≤ 1` or
`Y` is subsingleton. -/
theorem linearSubmodule_eq_top_iff [FiniteDimensional F X] :
    linearSubmodule F X Y = ⊤ ↔ Module.finrank F X ≤ 1 ∨ Subsingleton Y := by
  constructor
  · intro htop
    by_contra h
    push Not at h
    rcases h with ⟨hdim, hNontriv⟩
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Y)
    have hdual : 2 ≤ Module.finrank F (Module.Dual F X) := by
      rw [Subspace.dual_finrank_eq]
      exact hdim
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hdual
    have hli : LinearIndependent F ![f 0, f 1] := by
      have hfeq : ![f 0, f 1] = f := by
        ext i
        fin_cases i <;> rfl
      rwa [hfeq]
    have hmem : rational (f 0) (f 1) v₀ ∈ linearSubmodule F X Y := by
      rw [htop]
      trivial
    exact rational_notMem_linearSubmodule hli hv₀ hmem
  · rintro (hdim | hsub)
    · rw [Submodule.eq_top_iff']
      exact fun H ↦ mem_linearSubmodule_of_finrank_le_one hdim H
    · rw [Submodule.eq_top_iff']
      intro H
      rw [mem_linearSubmodule_iff_add]
      intro _ _
      exact Subsingleton.elim _ _

end FieldResults

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness: on the `1`-dimensional rational vector space `Fin 1 → ℚ`, every
degree-`1` homogeneous functional is linear. -/
theorem linearSubmodule_fin_one_rat_eq_top :
    linearSubmodule ℚ (Fin 1 → ℚ) ℚ = ⊤ :=
  linearSubmodule_eq_top_iff.mpr <| Or.inl (by simp)

/-- Non-tautology witness: on `Fin 2 → ℚ`, the rational homogeneous map
`z ↦ (z 0)^2 / z 1` (vanishing when `z 1 = 0`) is homogeneous of degree `1` and not linear. -/
theorem rational_fin_two_rat_notMem_linearSubmodule :
    let H := rational (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1) (1 : ℚ)
    IsHomogeneousMap ℚ H ∧ H ∉ linearSubmodule ℚ (Fin 2 → ℚ) ℚ := by
  refine ⟨HomogeneousMap.isHomogeneousMap _, rational_notMem_linearSubmodule ?_ one_ne_zero⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a = 0 := by
    simpa using LinearMap.congr_fun hab ![1, 0]
  have h1 : b = 0 := by
    simpa using LinearMap.congr_fun hab ![0, 1]
  exact ⟨h0, h1⟩

/-- Non-tautology witness for `IsHomogeneousMap`: the constant map `fun _ : ℚ ↦ (1 : ℚ)` is not
homogeneous of degree `1` over `ℚ`. -/
theorem not_isHomogeneousMap_const_one_rat :
    ¬ IsHomogeneousMap ℚ (fun _ : ℚ ↦ (1 : ℚ)) := by
  intro hf
  exact one_ne_zero hf.map_zero

end Witnesses

end HomogeneousMap

end
