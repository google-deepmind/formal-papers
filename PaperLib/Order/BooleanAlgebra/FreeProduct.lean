module

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneCategory

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.ClopenBox

/-!
# Free Products and Finite Free Powers of Boolean Algebras

This module formalizes binary free products and finite iterated free powers of Boolean algebras
via Stone duality, providing the algebraic and topological foundation for cardinal invariants of
free products.

## Main declarations

- `BooleanAlgebra.FreeProduct`, `BooleanAlgebra.FreeProduct.clopensOrderIso`,
  `BooleanAlgebra.FreeProduct.inlHom`, `BooleanAlgebra.FreeProduct.inrHom`,
  `BooleanAlgebra.FreeProduct.rect`, `BooleanAlgebra.FreeProduct.lift`,
  `BooleanAlgebra.FreeProduct.hom_ext`, `BooleanAlgebra.FreeProduct.comm`,
  `BooleanAlgebra.FreeProduct.orderIso`
- `BooleanAlgebra.FreeProduct.exists_fin_rect_eq`,
  `BooleanAlgebra.FreeProduct.exists_fin_disjoint_left_rect_eq`,
  `BooleanAlgebra.FreeProduct.exists_fin_disjoint_right_rect_eq`,
  `BooleanAlgebra.FreeProduct.exists_rect_le_of_ne_bot`
- `BooleanAlgebra.FreeProduct.restrictRectOrderIso`,
  `BooleanAlgebra.FreeProduct.restrictLeftOrderIso`,
  `BooleanAlgebra.FreeProduct.restrictRightOrderIso`
- `BooleanAlgebra.IsFreeProduct`, `BooleanAlgebra.IsFreeProduct.orderIsoFreeProduct`,
  `BooleanAlgebra.FreeProduct.binaryCofan`, `BooleanAlgebra.FreeProduct.isColimitBinaryCofan`
- `BooleanAlgebra.FreeProduct.infinite_of_left`, `BooleanAlgebra.FreeProduct.infinite_of_right`,
  `BooleanAlgebra.FreeProduct.isAtomless_of_left`,
  `BooleanAlgebra.FreeProduct.isAtomless_of_right`, `BooleanAlgebra.FreeProduct.mk_le`,
  `BooleanAlgebra.FreeProduct.mk_le_same`
- `BooleanAlgebra.FreePower`, `BooleanAlgebra.FreePower.rectPi`,
  `BooleanAlgebra.FreePower.zeroOrderIso`, `BooleanAlgebra.FreePower.oneOrderIso`,
  `BooleanAlgebra.FreePower.succOrderIso`, `BooleanAlgebra.FreePower.orderIso`,
  `BooleanAlgebra.FreePower.exists_fin_rectPi_eq`, `BooleanAlgebra.FreePower.isAtomless`

## References

* Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
  arXiv:2202.13451 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace BooleanAlgebra

private lemma basicSet_nonempty_of_ne_bot {C : Type*} [BooleanAlgebra C] {c : C} (hc : c ≠ ⊥) :
    (StoneSpectrum.basicSet c).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcl : StoneSpectrum.basicClopen c = ⊥ :=
    TopologicalSpace.Clopens.ext (by rw [StoneSpectrum.coe_basicClopen, hemp]; rfl)
  exact hc (StoneSpectrum.basicClopen_injective
    (hcl.trans (map_bot (StoneSpectrum.clopensOrderIso C)).symm))

private def clopensOrderIsoOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : TopologicalSpace.Clopens X ≃o TopologicalSpace.Clopens Y where
  toFun := TopologicalSpace.Clopens.comap ⟨h.symm, h.symm.continuous⟩
  invFun := TopologicalSpace.Clopens.comap ⟨h, h.continuous⟩
  left_inv K := TopologicalSpace.Clopens.ext <| Set.ext fun x ↦ by simp
  right_inv K := TopologicalSpace.Clopens.ext <| Set.ext fun y ↦ by simp
  map_rel_iff' {K₁ K₂} :=
    ⟨fun hle x hx ↦ by
      have h1 : h x ∈ TopologicalSpace.Clopens.comap ⟨h.symm, h.symm.continuous⟩ K₁ := by
        simpa [TopologicalSpace.Clopens.mem_comap] using hx
      simpa [TopologicalSpace.Clopens.mem_comap] using hle h1,
    fun hle y hy ↦ TopologicalSpace.Clopens.mem_comap.mpr
      (hle (TopologicalSpace.Clopens.mem_comap.mp hy))⟩

private lemma mem_clopensOrderIsoOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (K : TopologicalSpace.Clopens X) (y : Y) :
    y ∈ clopensOrderIsoOfHomeomorph h K ↔ h.symm y ∈ K := TopologicalSpace.Clopens.mem_comap

/-! ### Concrete Stone-duality model of the free product -/

/-- The **free product** $A \oplus B$ of two Boolean algebras `A` and `B`, realized via Stone
duality as `TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B)`. -/
@[expose] def FreeProduct (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] : Type _ :=
  TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B)

namespace FreeProduct

section Basic

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- The Boolean algebra structure on `FreeProduct A B`. -/
instance instBooleanAlgebra : BooleanAlgebra (FreeProduct A B) :=
  inferInstanceAs (BooleanAlgebra (TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B)))

/-- `FreeProduct A B` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (FreeProduct A B) := ⟨⊥⟩

variable (A B) in
/-- Canonical order isomorphism identifying `FreeProduct A B` with
`TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B)`. -/
@[expose] def clopensOrderIso :
    FreeProduct A B ≃o TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B) where
  toFun K := K
  invFun K := K
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `FreeProduct.clopensOrderIso`. -/
lemma clopensOrderIso_apply (x : FreeProduct A B) : clopensOrderIso A B x = x := rfl

/-- Inverse evaluation of `FreeProduct.clopensOrderIso`. -/
lemma clopensOrderIso_symm_apply
    (K : TopologicalSpace.Clopens (StoneSpectrum A × StoneSpectrum B)) :
    (clopensOrderIso A B).symm K = K := rfl

/-- Extensionality for `FreeProduct A B` via membership in `clopensOrderIso A B`. -/
@[ext]
theorem ext {x y : FreeProduct A B}
    (h : ∀ p : StoneSpectrum A × StoneSpectrum B,
      p ∈ clopensOrderIso A B x ↔ p ∈ clopensOrderIso A B y) : x = y :=
  (clopensOrderIso A B).injective (TopologicalSpace.Clopens.ext (Set.ext h))

/-- Left canonical bounded lattice embedding `A → FreeProduct A B`. -/
@[expose] def inlHom : BoundedLatticeHom A (FreeProduct A B) where
  toFun a := (clopensOrderIso A B).symm (StoneSpectrum.basicClopen a ×ˢ ⊤)
  map_sup' a₁ a₂ := by
    apply ext; rintro ⟨U, V⟩
    change (U ∈ StoneSpectrum.basicClopen (a₁ ⊔ a₂) ∧ True) ↔
      (U ∈ StoneSpectrum.basicClopen a₁ ∧ True) ∨ (U ∈ StoneSpectrum.basicClopen a₂ ∧ True)
    simp [StoneSpectrum.mem_basicClopen]
  map_inf' a₁ a₂ := by
    apply ext; rintro ⟨U, V⟩
    change (U ∈ StoneSpectrum.basicClopen (a₁ ⊓ a₂) ∧ True) ↔
      (U ∈ StoneSpectrum.basicClopen a₁ ∧ True) ∧ (U ∈ StoneSpectrum.basicClopen a₂ ∧ True)
    simp [StoneSpectrum.mem_basicClopen]
  map_top' := by
    apply ext; rintro ⟨U, V⟩
    change (U ∈ StoneSpectrum.basicClopen ⊤ ∧ True) ↔ True
    simp [StoneSpectrum.mem_basicClopen, U.top_mem]
  map_bot' := by
    apply ext; rintro ⟨U, V⟩
    change (U ∈ StoneSpectrum.basicClopen ⊥ ∧ True) ↔ False
    simp [StoneSpectrum.mem_basicClopen, U.bot_notMem]

lemma inlHom_def (a : A) :
    inlHom (B := B) a = (clopensOrderIso A B).symm (StoneSpectrum.basicClopen a ×ˢ ⊤) := rfl

@[simp, grind =]
lemma clopensOrderIso_inlHom (a : A) :
    clopensOrderIso A B (inlHom (B := B) a) = StoneSpectrum.basicClopen a ×ˢ ⊤ := rfl

/-- Right canonical bounded lattice embedding `B → FreeProduct A B`. -/
@[expose] def inrHom : BoundedLatticeHom B (FreeProduct A B) where
  toFun b := (clopensOrderIso A B).symm (⊤ ×ˢ StoneSpectrum.basicClopen b)
  map_sup' b₁ b₂ := by
    apply ext; rintro ⟨U, V⟩
    change (True ∧ V ∈ StoneSpectrum.basicClopen (b₁ ⊔ b₂)) ↔
      (True ∧ V ∈ StoneSpectrum.basicClopen b₁) ∨ (True ∧ V ∈ StoneSpectrum.basicClopen b₂)
    simp [StoneSpectrum.mem_basicClopen]
  map_inf' b₁ b₂ := by
    apply ext; rintro ⟨U, V⟩
    change (True ∧ V ∈ StoneSpectrum.basicClopen (b₁ ⊓ b₂)) ↔
      (True ∧ V ∈ StoneSpectrum.basicClopen b₁) ∧ (True ∧ V ∈ StoneSpectrum.basicClopen b₂)
    simp [StoneSpectrum.mem_basicClopen]
  map_top' := by
    apply ext; rintro ⟨U, V⟩
    change (True ∧ V ∈ StoneSpectrum.basicClopen ⊤) ↔ True
    simp [StoneSpectrum.mem_basicClopen, V.top_mem]
  map_bot' := by
    apply ext; rintro ⟨U, V⟩
    change (True ∧ V ∈ StoneSpectrum.basicClopen ⊥) ↔ False
    simp [StoneSpectrum.mem_basicClopen, V.bot_notMem]

lemma inrHom_def (b : B) :
    inrHom (A := A) b = (clopensOrderIso A B).symm (⊤ ×ˢ StoneSpectrum.basicClopen b) := rfl

@[simp, grind =]
lemma clopensOrderIso_inrHom (b : B) :
    clopensOrderIso A B (inrHom (A := A) b) = ⊤ ×ˢ StoneSpectrum.basicClopen b := rfl

/-- When `B` is nontrivial, `FreeProduct.inlHom : A → FreeProduct A B` is injective. -/
theorem inlHom_injective [Nontrivial B] :
    Function.Injective (inlHom (A := A) (B := B)) := by
  intro a₁ a₂ h
  obtain ⟨V⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial B›
  apply StoneSpectrum.basicClopen_injective; ext U
  have hmem : (U, V) ∈ clopensOrderIso A B (inlHom (B := B) a₁) ↔
      (U, V) ∈ clopensOrderIso A B (inlHom (B := B) a₂) := by rw [h]
  change (a₁ ∈ U ∧ True) ↔ (a₂ ∈ U ∧ True) at hmem
  simpa [StoneSpectrum.mem_basicClopen] using hmem

/-- When `A` is nontrivial, `FreeProduct.inrHom : B → FreeProduct A B` is injective. -/
theorem inrHom_injective [Nontrivial A] :
    Function.Injective (inrHom (A := A) (B := B)) := by
  intro b₁ b₂ h
  obtain ⟨U⟩ := StoneSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial A›
  apply StoneSpectrum.basicClopen_injective; ext V
  have hmem : (U, V) ∈ clopensOrderIso A B (inrHom (A := A) b₁) ↔
      (U, V) ∈ clopensOrderIso A B (inrHom (A := A) b₂) := by rw [h]
  change (True ∧ b₁ ∈ V) ↔ (True ∧ b₂ ∈ V) at hmem
  simpa [StoneSpectrum.mem_basicClopen] using hmem

/-- When both `A` and `B` are nontrivial, `FreeProduct A B` is nontrivial. -/
instance instNontrivial [Nontrivial A] [Nontrivial B] : Nontrivial (FreeProduct A B) :=
  nontrivial_of_ne (inlHom (⊥ : A)) (inlHom (⊤ : A)) fun h ↦ bot_ne_top (inlHom_injective h)

/-- Basic clopen rectangle `inlHom a ⊓ inrHom b` in `FreeProduct A B`. -/
@[expose] def rect (a : A) (b : B) : FreeProduct A B := inlHom a ⊓ inrHom b

lemma rect_def (a : A) (b : B) : rect a b = inlHom a ⊓ inrHom b := rfl

@[simp, grind =]
lemma clopensOrderIso_rect (a : A) (b : B) :
    clopensOrderIso A B (rect a b) =
      StoneSpectrum.basicClopen a ×ˢ StoneSpectrum.basicClopen b := by
  apply TopologicalSpace.Clopens.ext; ext ⟨U, V⟩
  rw [rect_def, map_inf, clopensOrderIso_inlHom, clopensOrderIso_inrHom]
  change ((U ∈ StoneSpectrum.basicClopen a ∧ True) ∧ (True ∧ V ∈ StoneSpectrum.basicClopen b)) ↔
    (U ∈ StoneSpectrum.basicClopen a ∧ V ∈ StoneSpectrum.basicClopen b)
  tauto

@[simp, grind =] lemma rect_bot_left (b : B) : rect (⊥ : A) b = ⊥ := by simp [rect_def]

@[simp, grind =] lemma rect_bot_right (a : A) : rect a (⊥ : B) = ⊥ := by simp [rect_def]

@[simp, grind =] lemma rect_top_left (b : B) : rect (⊤ : A) b = inrHom b := by simp [rect_def]

@[simp, grind =] lemma rect_top_right (a : A) : rect a (⊤ : B) = inlHom a := by simp [rect_def]

@[grind =] lemma rect_top_top : rect (⊤ : A) (⊤ : B) = ⊤ := by simp [rect_def]

/-- Intersection of two rectangles in `FreeProduct A B` is a rectangle. -/
theorem rect_inf_rect (a₁ a₂ : A) (b₁ b₂ : B) :
    rect a₁ b₁ ⊓ rect a₂ b₂ = rect (a₁ ⊓ a₂) (b₁ ⊓ b₂) := by
  simp only [rect_def, map_inf]; ac_rfl

/-- A rectangle `rect a b` vanishes in `FreeProduct A B` if and only if `a = ⊥` or `b = ⊥`. -/
theorem rect_eq_bot_iff {a : A} {b : B} : rect a b = ⊥ ↔ a = ⊥ ∨ b = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hab; push Not at hab
    obtain ⟨U, hU⟩ := basicSet_nonempty_of_ne_bot hab.1
    obtain ⟨V, hV⟩ := basicSet_nonempty_of_ne_bot hab.2
    have hmem : (U, V) ∈ clopensOrderIso A B (rect a b) := by
      rw [clopensOrderIso_rect]
      exact ⟨StoneSpectrum.mem_basicSet.mp hU, StoneSpectrum.mem_basicSet.mp hV⟩
    rw [h, map_bot] at hmem; exact hmem
  · rcases h with rfl | rfl <;> simp

/-- A rectangle `rect a b` is nonzero in `FreeProduct A B` if and only if `a ≠ ⊥` and `b ≠ ⊥`. -/
theorem rect_ne_bot_iff {a : A} {b : B} : rect a b ≠ ⊥ ↔ a ≠ ⊥ ∧ b ≠ ⊥ :=
  rect_eq_bot_iff.not.trans not_or

/-- Ordering between two rectangles in `FreeProduct A B`. -/
theorem rect_le_rect_iff {a₁ a₂ : A} {b₁ b₂ : B} :
    rect a₁ b₁ ≤ rect a₂ b₂ ↔ a₁ = ⊥ ∨ b₁ = ⊥ ∨ (a₁ ≤ a₂ ∧ b₁ ≤ b₂) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases ha : a₁ = ⊥; · exact Or.inl ha
    by_cases hb : b₁ = ⊥; · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · obtain ⟨V₀, hV₀⟩ := basicSet_nonempty_of_ne_bot hb
      rw [← StoneSpectrum.basicSet_subset_iff]; intro U hU
      have hmem : (U, V₀) ∈ clopensOrderIso A B (rect a₁ b₁) := by
        rw [clopensOrderIso_rect]
        exact ⟨StoneSpectrum.mem_basicSet.mp hU, StoneSpectrum.mem_basicSet.mp hV₀⟩
      have hmem2 := (clopensOrderIso A B).monotone h hmem
      rw [clopensOrderIso_rect, TopologicalSpace.Clopens.mem_prod] at hmem2
      exact StoneSpectrum.mem_basicSet.mpr (StoneSpectrum.mem_basicClopen.mp hmem2.1)
    · obtain ⟨U₀, hU₀⟩ := basicSet_nonempty_of_ne_bot ha
      rw [← StoneSpectrum.basicSet_subset_iff]; intro V hV
      have hmem : (U₀, V) ∈ clopensOrderIso A B (rect a₁ b₁) := by
        rw [clopensOrderIso_rect]
        exact ⟨StoneSpectrum.mem_basicSet.mp hU₀, StoneSpectrum.mem_basicSet.mp hV⟩
      have hmem2 := (clopensOrderIso A B).monotone h hmem
      rw [clopensOrderIso_rect, TopologicalSpace.Clopens.mem_prod] at hmem2
      exact StoneSpectrum.mem_basicSet.mpr (StoneSpectrum.mem_basicClopen.mp hmem2.2)
  · rintro (rfl | rfl | ⟨ha, hb⟩)
    · simp
    · simp
    · exact inf_le_inf (OrderHomClass.mono inlHom ha) (OrderHomClass.mono inrHom hb)

/-- Two rectangles `rect a₁ b₁` and `rect a₂ b₂` are disjoint iff `Disjoint a₁ a₂` or
`Disjoint b₁ b₂`. -/
theorem disjoint_rect_iff {a₁ a₂ : A} {b₁ b₂ : B} :
    Disjoint (rect a₁ b₁) (rect a₂ b₂) ↔ Disjoint a₁ a₂ ∨ Disjoint b₁ b₂ := by
  rw [disjoint_iff, rect_inf_rect, rect_eq_bot_iff, ← disjoint_iff, ← disjoint_iff]

/-- Equality between two rectangles in `FreeProduct A B`. -/
theorem rect_eq_rect_iff {a₁ a₂ : A} {b₁ b₂ : B} :
    rect a₁ b₁ = rect a₂ b₂ ↔
      ((a₁ = ⊥ ∨ b₁ = ⊥) ∧ (a₂ = ⊥ ∨ b₂ = ⊥)) ∨ (a₁ = a₂ ∧ b₁ = b₂) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h1 : a₁ = ⊥ ∨ b₁ = ⊥
    · have hbot : rect a₁ b₁ = ⊥ := rect_eq_bot_iff.mpr h1
      rw [h, rect_eq_bot_iff] at hbot; exact Or.inl ⟨h1, hbot⟩
    · have h2 : ¬ (a₂ = ⊥ ∨ b₂ = ⊥) := fun hbot ↦
        (rect_eq_bot_iff.not.mpr h1) (h.trans (rect_eq_bot_iff.mpr hbot))
      rcases rect_le_rect_iff.mp h.le with ha1 | hb1 | ⟨ha12, hb12⟩
      · exact False.elim (h1 (Or.inl ha1))
      · exact False.elim (h1 (Or.inr hb1))
      · rcases rect_le_rect_iff.mp h.ge with ha2 | hb2 | ⟨ha21, hb21⟩
        · exact False.elim (h2 (Or.inl ha2))
        · exact False.elim (h2 (Or.inr hb2))
        · exact Or.inr ⟨le_antisymm ha12 ha21, le_antisymm hb12 hb21⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · rw [rect_eq_bot_iff.mpr h1, rect_eq_bot_iff.mpr h2]
    · rfl

end Basic

/-! ### Universal property, symmetry, functoriality, and box normal forms -/

section UniversalAndNormalForms

variable {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]

/-- Universal property of `FreeProduct A B`: any pair of bounded lattice homomorphisms `f` and
`g` induces a unique bounded lattice homomorphism `FreeProduct.lift f g`. -/
@[expose] noncomputable def lift (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B C) :
    BoundedLatticeHom (FreeProduct A B) C :=
  let φ : C(StoneSpectrum C, StoneSpectrum A × StoneSpectrum B) :=
    (StoneSpectrum.comap f).prodMk (StoneSpectrum.comap g)
  (StoneSpectrum.clopensOrderIso C).symm.toBoundedLatticeHom.comp
    ((TopologicalSpace.Clopens.comapHom φ).comp
      (clopensOrderIso A B).toBoundedLatticeHom)

lemma lift_def (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B C) :
    lift f g =
      (StoneSpectrum.clopensOrderIso C).symm.toBoundedLatticeHom.comp
        ((TopologicalSpace.Clopens.comapHom
          ((StoneSpectrum.comap f).prodMk (StoneSpectrum.comap g))).comp
          (clopensOrderIso A B).toBoundedLatticeHom) := rfl

@[simp, grind =]
theorem lift_inl (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B C) (a : A) :
    lift f g (inlHom a) = f a := by
  change (StoneSpectrum.clopensOrderIso C).symm
    (TopologicalSpace.Clopens.comap ((StoneSpectrum.comap f).prodMk (StoneSpectrum.comap g))
      (clopensOrderIso A B (inlHom a))) = f a
  rw [OrderIso.symm_apply_eq, StoneSpectrum.clopensOrderIso_apply]; ext W
  rw [SetLike.mem_coe, TopologicalSpace.Clopens.mem_comap, clopensOrderIso_inlHom]
  change (a ∈ StoneSpectrum.comap f W ∧ True) ↔ f a ∈ W
  simp [StoneSpectrum.mem_comap]

@[simp, grind =]
theorem lift_inr (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B C) (b : B) :
    lift f g (inrHom b) = g b := by
  change (StoneSpectrum.clopensOrderIso C).symm
    (TopologicalSpace.Clopens.comap ((StoneSpectrum.comap f).prodMk (StoneSpectrum.comap g))
      (clopensOrderIso A B (inrHom b))) = g b
  rw [OrderIso.symm_apply_eq, StoneSpectrum.clopensOrderIso_apply]; ext W
  rw [SetLike.mem_coe, TopologicalSpace.Clopens.mem_comap, clopensOrderIso_inrHom]
  change (True ∧ b ∈ StoneSpectrum.comap g W) ↔ g b ∈ W
  simp [StoneSpectrum.mem_comap]

@[simp, grind =]
theorem lift_rect (f : BoundedLatticeHom A C) (g : BoundedLatticeHom B C) (a : A) (b : B) :
    lift f g (rect a b) = f a ⊓ g b := by rw [rect_def, map_inf, lift_inl, lift_inr]

/-- Every element of `FreeProduct A B` is a finite join of rectangles `rect (a i) (b i)`. -/
theorem exists_fin_rect_eq (c : FreeProduct A B) :
    ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B), c = Finset.univ.sup fun i ↦ rect (a i) (b i) := by
  classical
  obtain ⟨I, hI⟩ := TopologicalSpace.Clopens.exists_finset_eq_sup_prod (clopensOrderIso A B c)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i ↦ (StoneSpectrum.clopensOrderIso A).symm (e i).val.1,
    fun i ↦ (StoneSpectrum.clopensOrderIso B).symm (e i).val.2, ?_⟩
  apply (clopensOrderIso A B).injective
  rw [hI, map_finset_sup]; simp only [Function.comp_def, clopensOrderIso_rect]
  have hsup : (I.sup fun p ↦ p.1 ×ˢ p.2) = Finset.univ.sup fun i ↦ (e i).val.1 ×ˢ (e i).val.2 := by
    rw [← Finset.sup_attach I (fun p ↦ p.1 ×ˢ p.2), Finset.attach_eq_univ,
      ← Finset.map_univ_equiv e, Finset.sup_map]; rfl
  rw [hsup]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← StoneSpectrum.clopensOrderIso_apply, OrderIso.apply_symm_apply,
    ← StoneSpectrum.clopensOrderIso_apply, OrderIso.apply_symm_apply]

/-- Homomorphism extensionality on `FreeProduct A B`. -/
theorem hom_ext {h₁ h₂ : BoundedLatticeHom (FreeProduct A B) C}
    (hl : ∀ a : A, h₁ (inlHom a) = h₂ (inlHom a))
    (hr : ∀ b : B, h₁ (inrHom b) = h₂ (inrHom b)) : h₁ = h₂ := by
  ext c; obtain ⟨k, a, b, rfl⟩ := exists_fin_rect_eq c
  simp only [map_finset_sup, Function.comp_def, rect_def, map_inf, hl, hr]

/-- Uniqueness of the universal factorization `FreeProduct.lift f g`. -/
theorem lift_unique {f : BoundedLatticeHom A C} {g : BoundedLatticeHom B C}
    {h : BoundedLatticeHom (FreeProduct A B) C}
    (hl : h.comp inlHom = f) (hr : h.comp inrHom = g) : h = lift f g :=
  hom_ext (fun a ↦ (DFunLike.congr_fun hl a).trans (lift_inl f g a).symm)
    (fun b ↦ (DFunLike.congr_fun hr b).trans (lift_inr f g b).symm)

/-- Symmetry order isomorphism `FreeProduct A B ≃o FreeProduct B A` swapping the factors. -/
@[expose] noncomputable def comm : FreeProduct A B ≃o FreeProduct B A :=
  let f : BoundedLatticeHom (FreeProduct A B) (FreeProduct B A) := lift inrHom inlHom
  let g : BoundedLatticeHom (FreeProduct B A) (FreeProduct A B) := lift inrHom inlHom
  have hgf : g.comp f = BoundedLatticeHom.id (FreeProduct A B) :=
    hom_ext (fun a ↦ by simp [f, g]) (fun b ↦ by simp [f, g])
  have hfg : f.comp g = BoundedLatticeHom.id (FreeProduct B A) :=
    hom_ext (fun b ↦ by simp [f, g]) (fun a ↦ by simp [f, g])
  have hgf' : ∀ z, g (f z) = z := DFunLike.congr_fun hgf
  { toFun := f, invFun := g, left_inv := hgf', right_inv := DFunLike.congr_fun hfg
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ hgf' x ▸ hgf' y ▸ OrderHomClass.mono g h, fun h ↦ OrderHomClass.mono f h⟩ }

lemma comm_def : (comm : FreeProduct A B → FreeProduct B A) = lift inrHom inlHom := rfl

@[simp, grind =] lemma comm_inl (a : A) : comm (inlHom (B := B) a) = inrHom a := by
  rw [comm_def, lift_inl]

@[simp, grind =] lemma comm_inr (b : B) : comm (inrHom (A := A) b) = inlHom b := by
  rw [comm_def, lift_inr]

@[simp, grind =] lemma comm_rect (a : A) (b : B) : comm (rect a b) = rect b a := by
  rw [comm_def, lift_rect, rect_def, inf_comm]

@[simp, grind =] lemma comm_symm : (comm (A := A) (B := B)).symm = comm := by ext x; rfl

/-- Functoriality of `FreeProduct` on order isomorphisms. -/
@[expose] noncomputable def orderIso {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') : FreeProduct A B ≃o FreeProduct A' B' :=
  let f : BoundedLatticeHom (FreeProduct A B) (FreeProduct A' B') :=
    lift (inlHom.comp eA.toBoundedLatticeHom) (inrHom.comp eB.toBoundedLatticeHom)
  let g : BoundedLatticeHom (FreeProduct A' B') (FreeProduct A B) :=
    lift (inlHom.comp eA.symm.toBoundedLatticeHom)
      (inrHom.comp eB.symm.toBoundedLatticeHom)
  have hgf : g.comp f = BoundedLatticeHom.id (FreeProduct A B) :=
    hom_ext (fun a ↦ by simp [f, g]) (fun b ↦ by simp [f, g])
  have hfg : f.comp g = BoundedLatticeHom.id (FreeProduct A' B') :=
    hom_ext (fun a' ↦ by simp [f, g]) (fun b' ↦ by simp [f, g])
  have hgf' : ∀ z, g (f z) = z := DFunLike.congr_fun hgf
  { toFun := f, invFun := g, left_inv := hgf', right_inv := DFunLike.congr_fun hfg
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ hgf' x ▸ hgf' y ▸ OrderHomClass.mono g h, fun h ↦ OrderHomClass.mono f h⟩ }

lemma orderIso_def {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') :
    (orderIso eA eB : FreeProduct A B → FreeProduct A' B') =
      lift (inlHom.comp eA.toBoundedLatticeHom)
        (inrHom.comp eB.toBoundedLatticeHom) := rfl

@[simp, grind =] lemma orderIso_inl {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') (a : A) :
    orderIso eA eB (inlHom a) = inlHom (eA a) := by rw [orderIso_def, lift_inl]; rfl

@[simp, grind =] lemma orderIso_inr {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') (b : B) :
    orderIso eA eB (inrHom b) = inrHom (eB b) := by rw [orderIso_def, lift_inr]; rfl

@[simp, grind =] lemma orderIso_rect {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') (a : A) (b : B) :
    orderIso eA eB (rect a b) = rect (eA a) (eB b) := by
  rw [orderIso_def, lift_rect, rect_def]; rfl

@[simp, grind =] lemma orderIso_symm {A' B' : Type*} [BooleanAlgebra A'] [BooleanAlgebra B']
    (eA : A ≃o A') (eB : B ≃o B') :
    (orderIso eA eB).symm = orderIso eA.symm eB.symm := by ext x; rfl

/-- Disjoint left-factor box normal form for `FreeProduct A B`. -/
theorem exists_fin_disjoint_left_rect_eq (c : FreeProduct A B) :
    ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (a i) (a j)) ∧
      c = Finset.univ.sup fun i ↦ rect (a i) (b i) := by
  classical
  obtain ⟨m, a₀, b₀, rfl⟩ := exists_fin_rect_eq c
  let b' : (Fin m → Bool) → B := fun σ ↦
    (Finset.univ.filter fun i : Fin m ↦ σ i = true).sup b₀
  have hstep : ∀ i : Fin m, rect (a₀ i) (b₀ i) =
      (Finset.univ.filter fun σ : Fin m → Bool ↦ σ i = true).sup
        fun σ ↦ rect (minterm a₀ σ) (b₀ i) := fun i ↦ by
    conv_lhs =>
      rw [eq_sup_filter_minterm a₀ i, rect_def, map_finset_sup, Finset.sup_inf_distrib_right]
    rfl
  have hexp : (Finset.univ.sup fun i : Fin m ↦ rect (a₀ i) (b₀ i)) =
      Finset.univ.sup fun σ : Fin m → Bool ↦ rect (minterm a₀ σ) (b' σ) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun σ _ ↦ ?_)
    · rw [hstep i]
      refine Finset.sup_le fun σ hσ ↦ ?_
      have hi : i ∈ Finset.univ.filter fun j : Fin m ↦ σ j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hσ).2⟩
      exact le_trans (rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨le_rfl, Finset.le_sup hi⟩)))
        (Finset.le_sup (f := fun σ ↦ rect (minterm a₀ σ) (b' σ)) (Finset.mem_univ σ))
    · simp only [b', rect_def, map_finset_sup, Finset.sup_inf_distrib_left]
      refine Finset.sup_le fun i hi ↦ ?_
      have hσ : σ ∈ Finset.univ.filter fun τ : Fin m → Bool ↦ τ i = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ σ, (Finset.mem_filter.mp hi).2⟩
      have hle : inlHom (minterm a₀ σ) ⊓ inrHom (b₀ i) ≤ rect (a₀ i) (b₀ i) := by
        rw [← rect_def, hstep i]
        exact Finset.le_sup (f := fun σ ↦ rect (minterm a₀ σ) (b₀ i)) hσ
      exact hle.trans (Finset.le_sup (f := fun i ↦ rect (a₀ i) (b₀ i)) (Finset.mem_univ i))
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun σ ↦ minterm a₀ σ ≠ ⊥ ∧ b' σ ≠ ⊥
  have hS : (Finset.univ.sup fun σ : Fin m → Bool ↦ rect (minterm a₀ σ) (b' σ)) =
      S.sup fun σ ↦ rect (minterm a₀ σ) (b' σ) := by
    refine le_antisymm (Finset.sup_le fun σ _ ↦ ?_) (Finset.sup_mono (Finset.filter_subset _ _))
    by_cases hmem : minterm a₀ σ ≠ ⊥ ∧ b' σ ≠ ⊥
    · exact Finset.le_sup (f := fun σ ↦ rect (minterm a₀ σ) (b' σ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hmem⟩)
    · rw [not_and_or, not_ne_iff, not_ne_iff] at hmem
      rw [rect_eq_bot_iff.mpr hmem]; exact _root_.bot_le
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i ↦ minterm a₀ (e i).val, fun i ↦ b' (e i).val,
    fun i ↦ (Finset.mem_filter.mp (e i).property).2,
    fun i j hij ↦ disjoint_minterm_of_ne a₀ (fun heq ↦ hij (e.injective (Subtype.ext heq))), ?_⟩
  rw [hexp, hS, ← Finset.sup_attach S (fun σ ↦ rect (minterm a₀ σ) (b' σ)), Finset.attach_eq_univ,
    ← Finset.map_univ_equiv e, Finset.sup_map]
  rfl

/-- Disjoint right-factor box normal form for `FreeProduct A B`. -/
theorem exists_fin_disjoint_right_rect_eq (c : FreeProduct A B) :
    ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
      (∀ i, a i ≠ ⊥ ∧ b i ≠ ⊥) ∧ (Pairwise fun i j ↦ Disjoint (b i) (b j)) ∧
      c = Finset.univ.sup fun i ↦ rect (a i) (b i) := by
  obtain ⟨k, b, a, hne, hdisj, hcomm⟩ := exists_fin_disjoint_left_rect_eq (comm c)
  refine ⟨k, a, b, fun i ↦ (hne i).symm, hdisj, ?_⟩
  have hc : c = comm (comm c) := by simpa using (comm.symm_apply_apply c).symm
  rw [hc, hcomm, map_finset_sup]
  exact Finset.sup_congr rfl fun i _ ↦ comm_rect (b i) (a i)

/-- Every nonzero element of `FreeProduct A B` dominates a nonzero rectangle `rect a b`. -/
theorem exists_rect_le_of_ne_bot {c : FreeProduct A B} (hc : c ≠ ⊥) :
    ∃ a : A, ∃ b : B, a ≠ ⊥ ∧ b ≠ ⊥ ∧ rect a b ≤ c := by
  obtain ⟨k, a, b, hne, -, rfl⟩ := exists_fin_disjoint_left_rect_eq c
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact False.elim (hc (by simp))
  · let i : Fin k := ⟨0, hk⟩
    exact ⟨a i, b i, (hne i).1, (hne i).2,
      Finset.le_sup (f := fun j ↦ rect (a j) (b j)) (Finset.mem_univ i)⟩

end UniversalAndNormalForms

/-! ### Principal interval factorizations -/

section Intervals

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

/-- Principal lower-interval factorization `Set.Iic (rect a b) ≃o FreeProduct (Set.Iic a)
(Set.Iic b)`. -/
noncomputable def restrictRectOrderIso (a : A) (b : B) :
    Set.Iic (rect a b) ≃o FreeProduct (Set.Iic a) (Set.Iic b) :=
  let φ : BoundedLatticeHom (FreeProduct A B) (FreeProduct (Set.Iic a) (Set.Iic b)) :=
    lift (inlHom.comp (BooleanAlgebra.restrictIic a))
      (inrHom.comp (BooleanAlgebra.restrictIic b))
  let f₀ : BoundedLatticeHom (Set.Iic a) (Set.Iic (rect a b)) :=
    { toFun := fun u ↦ ⟨rect u.val b, rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨u.property, le_rfl⟩))⟩
      map_sup' := fun u₁ u₂ ↦ Subtype.ext (by
        change rect (u₁.val ⊔ u₂.val) b = rect u₁.val b ⊔ rect u₂.val b
        simp [rect_def, map_sup, inf_sup_right])
      map_inf' := fun u₁ u₂ ↦ Subtype.ext (by
        change rect (u₁.val ⊓ u₂.val) b = rect u₁.val b ⊓ rect u₂.val b; simp [rect_inf_rect])
      map_top' := Subtype.ext rfl, map_bot' := Subtype.ext (rect_bot_left b) }
  let g₀ : BoundedLatticeHom (Set.Iic b) (Set.Iic (rect a b)) :=
    { toFun := fun v ↦ ⟨rect a v.val, rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨le_rfl, v.property⟩))⟩
      map_sup' := fun v₁ v₂ ↦ Subtype.ext (by
        change rect a (v₁.val ⊔ v₂.val) = rect a v₁.val ⊔ rect a v₂.val
        simp [rect_def, map_sup, inf_sup_left])
      map_inf' := fun v₁ v₂ ↦ Subtype.ext (by
        change rect a (v₁.val ⊓ v₂.val) = rect a v₁.val ⊓ rect a v₂.val; simp [rect_inf_rect])
      map_top' := Subtype.ext rfl, map_bot' := Subtype.ext (rect_bot_right a) }
  let toHom : BoundedLatticeHom (Set.Iic (rect a b)) (FreeProduct (Set.Iic a) (Set.Iic b)) :=
    { toFun := fun x ↦ φ x.val, map_sup' := fun x y ↦ map_sup φ x.val y.val
      map_inf' := fun x y ↦ map_inf φ x.val y.val
      map_top' := by change φ (rect a b) = ⊤; simp [φ, BooleanAlgebra.restrictIic_self]
      map_bot' := map_bot φ }
  let invHom : BoundedLatticeHom (FreeProduct (Set.Iic a) (Set.Iic b)) (Set.Iic (rect a b)) :=
    lift f₀ g₀
  have hright : toHom.comp invHom = BoundedLatticeHom.id (FreeProduct (Set.Iic a) (Set.Iic b)) :=
    hom_ext
      (fun u ↦ by
        simp only [BoundedLatticeHom.comp_apply, BoundedLatticeHom.id_apply, invHom, lift_inl,
          toHom, f₀]
        have hu : BooleanAlgebra.restrictIic a u.val = u :=
          Subtype.ext ((BooleanAlgebra.coe_restrictIic_apply a u.val).trans
              (inf_eq_left.mpr u.property))
        simp [φ, hu, BooleanAlgebra.restrictIic_self])
      (fun v ↦ by
        simp only [BoundedLatticeHom.comp_apply, BoundedLatticeHom.id_apply, invHom, lift_inr,
          toHom, g₀]
        have hv : BooleanAlgebra.restrictIic b v.val = v :=
          Subtype.ext ((BooleanAlgebra.coe_restrictIic_apply b v.val).trans
              (inf_eq_left.mpr v.property))
        simp [φ, hv, BooleanAlgebra.restrictIic_self])
  have hcomp : invHom.comp φ = BooleanAlgebra.restrictIic (rect a b) :=
    hom_ext
      (fun x ↦ Subtype.ext (by
        change (invHom (φ (inlHom x))).val = (BooleanAlgebra.restrictIic (rect a b) (inlHom x)).val
        rw [show φ (inlHom x) = inlHom (BooleanAlgebra.restrictIic a x) from lift_inl _ _ x,
          show invHom (inlHom (BooleanAlgebra.restrictIic a x)) =
            f₀ (BooleanAlgebra.restrictIic a x) from lift_inl _ _ _]
        change rect (BooleanAlgebra.restrictIic a x).val b =
          (BooleanAlgebra.restrictIic (rect a b) (inlHom x)).val
        rw [BooleanAlgebra.coe_restrictIic_apply, BooleanAlgebra.coe_restrictIic_apply,
          rect_def, rect_def, map_inf, inf_assoc]))
      (fun y ↦ Subtype.ext (by
        change (invHom (φ (inrHom y))).val = (BooleanAlgebra.restrictIic (rect a b) (inrHom y)).val
        rw [show φ (inrHom y) = inrHom (BooleanAlgebra.restrictIic b y) from lift_inr _ _ y,
          show invHom (inrHom (BooleanAlgebra.restrictIic b y)) =
            g₀ (BooleanAlgebra.restrictIic b y) from lift_inr _ _ _]
        change rect a (BooleanAlgebra.restrictIic b y).val =
          (BooleanAlgebra.restrictIic (rect a b) (inrHom y)).val
        rw [BooleanAlgebra.coe_restrictIic_apply, BooleanAlgebra.coe_restrictIic_apply,
          rect_def, rect_def, map_inf inrHom y b, inf_left_comm]))
  have hleft : ∀ x : Set.Iic (rect a b), invHom (toHom x) = x := fun x ↦ by
    have hx := DFunLike.congr_fun hcomp x.val
    change invHom (toHom x) = BooleanAlgebra.restrictIic (rect a b) x.val at hx
    rw [hx]
    exact Subtype.ext ((BooleanAlgebra.coe_restrictIic_apply (rect a b) x.val).trans
      (inf_eq_left.mpr x.property))
  { toFun := toHom, invFun := invHom, left_inv := hleft, right_inv := DFunLike.congr_fun hright
    map_rel_iff' := fun {x y} ↦
      ⟨fun h ↦ hleft x ▸ hleft y ▸ OrderHomClass.mono invHom h,
        fun h ↦ OrderHomClass.mono toHom h⟩ }

@[simp, grind =]
lemma restrictRectOrderIso_apply_rect (a : A) (b : B) (x : A) (y : B) (h : rect x y ≤ rect a b) :
    restrictRectOrderIso a b ⟨rect x y, h⟩ =
      rect (BooleanAlgebra.restrictIic a x) (BooleanAlgebra.restrictIic b y) := by
  dsimp only [restrictRectOrderIso]
  change lift (inlHom.comp (BooleanAlgebra.restrictIic a))
    (inrHom.comp (BooleanAlgebra.restrictIic b)) (rect x y) = _
  rw [lift_rect, rect_def]; rfl

@[simp, grind =]
lemma restrictRectOrderIso_symm_rect (a : A) (b : B) (u : Set.Iic a) (v : Set.Iic b) :
    ((restrictRectOrderIso a b).symm (rect u v) : FreeProduct A B) = rect u.val v.val := by
  have hle : rect u.val v.val ≤ rect a b :=
      rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨u.property, v.property⟩))
  have hfw : restrictRectOrderIso a b ⟨rect u.val v.val, hle⟩ = rect u v := by
    rw [restrictRectOrderIso_apply_rect]; congr 1
    · exact Subtype.ext ((BooleanAlgebra.coe_restrictIic_apply a u.val).trans
        (inf_eq_left.mpr u.property))
    · exact Subtype.ext ((BooleanAlgebra.coe_restrictIic_apply b v.val).trans
        (inf_eq_left.mpr v.property))
  have hback := congrArg (fun z ↦ ((restrictRectOrderIso a b).symm z : FreeProduct A B)) hfw.symm
  rw [OrderIso.symm_apply_apply] at hback; exact hback

private def iicTopOrderIso (C : Type*) [BooleanAlgebra C] : Set.Iic (⊤ : C) ≃o C where
  toFun u := u.val
  invFun c := ⟨c, OrderTop.le_top c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Left principal interval factorization `Set.Iic (inlHom a) ≃o FreeProduct (Set.Iic a) B`. -/
noncomputable def restrictLeftOrderIso (a : A) :
    Set.Iic (inlHom (B := B) a) ≃o FreeProduct (Set.Iic a) B :=
  let eEq : Set.Iic (inlHom (B := B) a) ≃o Set.Iic (rect a (⊤ : B)) :=
    { toFun := fun u ↦ ⟨u.val, (rect_top_right (B := B) a).symm ▸ u.property⟩
      invFun := fun v ↦ ⟨v.val, rect_top_right (B := B) a ▸ v.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  (eEq.trans (restrictRectOrderIso a ⊤)).trans (orderIso (OrderIso.refl _) (iicTopOrderIso B))

/-- Right principal interval factorization `Set.Iic (inrHom b) ≃o FreeProduct A (Set.Iic b)`. -/
noncomputable def restrictRightOrderIso (b : B) :
    Set.Iic (inrHom (A := A) b) ≃o FreeProduct A (Set.Iic b) :=
  let eEq : Set.Iic (inrHom (A := A) b) ≃o Set.Iic (rect (⊤ : A) b) :=
    { toFun := fun u ↦ ⟨u.val, (rect_top_left (A := A) b).symm ▸ u.property⟩
      invFun := fun v ↦ ⟨v.val, rect_top_left (A := A) b ▸ v.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  (eEq.trans (restrictRectOrderIso ⊤ b)).trans (orderIso (iicTopOrderIso A) (OrderIso.refl _))

end Intervals

/-! ### Categorical binary coproduct in `BoolAlg`, infiniteness, and cardinal bounds -/

section CoproductAndStructure

/-- The binary cofan in `BoolAlg.{u}` with vertex `BoolAlg.of (FreeProduct A B)`. -/
def binaryCofan (A B : BoolAlg.{u}) : CategoryTheory.Limits.BinaryCofan A B :=
  CategoryTheory.Limits.BinaryCofan.mk (P := BoolAlg.of (FreeProduct A B))
    (BoolAlg.ofHom inlHom) (BoolAlg.ofHom inrHom)

/-- `FreeProduct.binaryCofan A B` is a colimit cocone in `BoolAlg.{u}`. -/
noncomputable def isColimitBinaryCofan (A B : BoolAlg.{u}) :
    CategoryTheory.Limits.IsColimit (binaryCofan A B) :=
  CategoryTheory.Limits.BinaryCofan.IsColimit.mk (binaryCofan A B)
    (fun f g ↦ BoolAlg.ofHom (lift f.hom g.hom))
    (fun f g ↦ BoolAlg.hom_ext (BoundedLatticeHom.ext (lift_inl f.hom g.hom)))
    (fun f g ↦ BoolAlg.hom_ext (BoundedLatticeHom.ext (lift_inr f.hom g.hom)))
    (fun _ _ _ hm₁ hm₂ ↦ BoolAlg.hom_ext <| lift_unique
      (BoundedLatticeHom.ext fun a ↦ DFunLike.congr_fun (congrArg BoolAlg.Hom.hom hm₁) a)
      (BoundedLatticeHom.ext fun b ↦ DFunLike.congr_fun (congrArg BoolAlg.Hom.hom hm₂) b))

/-- If `A` is infinite and `B` is nontrivial, then `FreeProduct A B` is infinite. -/
theorem infinite_of_left {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Infinite A] [Nontrivial B] : Infinite (FreeProduct A B) :=
  Infinite.of_injective (inlHom (A := A) (B := B)) inlHom_injective

/-- If `A` is nontrivial and `B` is infinite, then `FreeProduct A B` is infinite. -/
theorem infinite_of_right {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Infinite B] : Infinite (FreeProduct A B) :=
  Infinite.of_injective (inrHom (A := A) (B := B)) inrHom_injective

/-- Cardinal upper bound on `FreeProduct A B` across arbitrary universes. -/
theorem mk_le {A : Type u} {B : Type v} [BooleanAlgebra A] [BooleanAlgebra B] :
    Cardinal.mk.{max u v} (FreeProduct A B) ≤
      max (max (Cardinal.lift.{v} (Cardinal.mk.{u} A))
        (Cardinal.lift.{u} (Cardinal.mk.{v} B))) Cardinal.aleph0 := by
  classical
  have hsurj : Function.Surjective
      (fun s : Finset (A × B) ↦ s.sup fun p ↦ rect p.1 p.2) := fun c ↦ by
    obtain ⟨k, a, b, rfl⟩ := exists_fin_rect_eq c
    refine ⟨Finset.univ.image fun i ↦ (a i, b i), ?_⟩
    dsimp only; rw [Finset.sup_image]; rfl
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  refine (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans ?_
  refine (Cardinal.mk_list_le_max (A × B)).trans ?_
  let M : Cardinal.{max u v} :=
    max (max (Cardinal.lift.{v} (Cardinal.mk.{u} A))
      (Cardinal.lift.{u} (Cardinal.mk.{v} B))) Cardinal.aleph0
  refine max_le (le_max_right _ _) ?_
  rw [Cardinal.mk_prod]
  exact (mul_le_mul' ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))).trans_eq
    (Cardinal.mul_eq_self (le_max_right _ _))

/-- Same-universe specialization of `FreeProduct.mk_le`. -/
theorem mk_le_same {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B] :
    Cardinal.mk.{u} (FreeProduct A B) ≤
      max (max (Cardinal.mk.{u} A) (Cardinal.mk.{u} B)) Cardinal.aleph0 := by
  simpa only [Cardinal.lift_id] using mk_le (A := A) (B := B)

end CoproductAndStructure

end FreeProduct

/-! ### Abstract characterization of free products -/

/-- Abstract characterization of a **free product** of Boolean algebras `A` and `B`. -/
class IsFreeProduct {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    (ι₁ : BoundedLatticeHom A C) (ι₂ : BoundedLatticeHom B C) : Prop where
  /-- The left canonical homomorphism `ι₁` is injective. -/
  injective_left : Function.Injective ι₁
  /-- The right canonical homomorphism `ι₂` is injective. -/
  injective_right : Function.Injective ι₂
  /-- Nonzero elements from the two factors have nonzero meet in `C`. -/
  inf_ne_bot : ∀ {a : A} {b : B}, a ≠ ⊥ → b ≠ ⊥ → ι₁ a ⊓ ι₂ b ≠ ⊥
  /-- Every element of `C` is a finite join of rectangles `ι₁ (a i) ⊓ ι₂ (b i)`. -/
  exists_fin_sup : ∀ c : C, ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
    c = Finset.univ.sup fun i ↦ ι₁ (a i) ⊓ ι₂ (b i)

theorem isFreeProduct_def {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra C] (ι₁ : BoundedLatticeHom A C) (ι₂ : BoundedLatticeHom B C) :
    IsFreeProduct ι₁ ι₂ ↔
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
        (∀ a : A, ∀ b : B, a ≠ ⊥ → b ≠ ⊥ → ι₁ a ⊓ ι₂ b ≠ ⊥) ∧
        (∀ c : C, ∃ (k : ℕ) (a : Fin k → A) (b : Fin k → B),
          c = Finset.univ.sup fun i ↦ ι₁ (a i) ⊓ ι₂ (b i)) :=
  ⟨fun h ↦ ⟨h.injective_left, h.injective_right, @h.inf_ne_bot, h.exists_fin_sup⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, @h₃, h₄⟩⟩

/-- Equivalent characterization of `IsFreeProduct ι₁ ι₂` using Boolean subalgebra generation. -/
theorem isFreeProduct_iff {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [BooleanAlgebra C] (ι₁ : BoundedLatticeHom A C) (ι₂ : BoundedLatticeHom B C) :
    IsFreeProduct ι₁ ι₂ ↔
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
        (∀ a : A, ∀ b : B, a ≠ ⊥ → b ≠ ⊥ → ι₁ a ⊓ ι₂ b ≠ ⊥) ∧
        BooleanSubalgebra.closure (Set.range ι₁ ∪ Set.range ι₂) = ⊤ := by
  rw [isFreeProduct_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ?_, fun h c ↦ ?_⟩
  · rw [eq_top_iff]; intro c _; obtain ⟨k, a, b, rfl⟩ := h c
    exact Finset.sup_mem (BooleanSubalgebra.closure (Set.range ι₁ ∪ Set.range ι₂) : Set C)
      BooleanSubalgebra.bot_mem (fun _ hx _ hy ↦ BooleanSubalgebra.sup_mem hx hy) Finset.univ _
      fun i _ ↦ BooleanSubalgebra.inf_mem
        (BooleanSubalgebra.subset_closure (Or.inl ⟨a i, rfl⟩))
        (BooleanSubalgebra.subset_closure (Or.inr ⟨b i, rfl⟩))
  · let S : BooleanSubalgebra C :=
      (⊤ : BooleanSubalgebra (FreeProduct A B)).map (FreeProduct.lift ι₁ ι₂)
    have hcl : BooleanSubalgebra.closure (Set.range ι₁ ∪ Set.range ι₂) ≤ S := by
      refine BooleanSubalgebra.closure_le.mpr ?_
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨FreeProduct.inlHom a, trivial, FreeProduct.lift_inl ι₁ ι₂ a⟩
      · exact ⟨FreeProduct.inrHom b, trivial, FreeProduct.lift_inr ι₁ ι₂ b⟩
    have hmem : c ∈ S := hcl (by rw [h]; exact trivial)
    rcases hmem with ⟨x, -, rfl⟩
    obtain ⟨k, a, b, rfl⟩ := FreeProduct.exists_fin_rect_eq x
    exact ⟨k, a, b, by simp [map_finset_sup, Function.comp_def]⟩

/-- For nontrivial Boolean algebras `A` and `B`, `FreeProduct A B` satisfies `IsFreeProduct`. -/
theorem FreeProduct.isFreeProduct {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] :
    IsFreeProduct (FreeProduct.inlHom (A := A) (B := B))
      (FreeProduct.inrHom (A := A) (B := B)) where
  injective_left := FreeProduct.inlHom_injective
  injective_right := FreeProduct.inrHom_injective
  inf_ne_bot ha hb := FreeProduct.rect_ne_bot_iff.mpr ⟨ha, hb⟩
  exists_fin_sup := FreeProduct.exists_fin_rect_eq

/-- Any abstract free product `C` of `A` and `B` is order-isomorphic to `FreeProduct A B`. -/
noncomputable def IsFreeProduct.orderIsoFreeProduct {A B C : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {ι₁ : BoundedLatticeHom A C} {ι₂ : BoundedLatticeHom B C}
    (h : IsFreeProduct ι₁ ι₂) : C ≃o FreeProduct A B :=
  let φ : BoundedLatticeHom (FreeProduct A B) C := FreeProduct.lift ι₁ ι₂
  have hsurj : Function.Surjective φ := fun c ↦ by
    obtain ⟨k, a, b, rfl⟩ := h.exists_fin_sup c
    exact ⟨Finset.univ.sup fun i ↦ FreeProduct.rect (a i) (b i),
      by simp [φ, map_finset_sup, Function.comp_def]⟩
  have hinj : Function.Injective φ := by
    rw [BoundedLatticeHom.injective_iff_map_eq_bot_iff]
    refine fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_bot φ⟩
    by_contra hxne
    obtain ⟨a, b, ha, hb, hle⟩ := FreeProduct.exists_rect_le_of_ne_bot hxne
    exact h.inf_ne_bot ha hb <| le_bot_iff.mp ((FreeProduct.lift_rect ι₁ ι₂ a b).symm.trans_le
      ((OrderHomClass.mono φ hle).trans_eq hx))
  ({ toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
     map_rel_iff' := fun {x y} ↦
       ⟨fun hxy ↦ by
         have hle : φ x ≤ φ y := hxy
         have hbot : φ (x \ y) = ⊥ := by rw [map_sdiff', sdiff_eq_bot_iff.mpr hle]
         exact sdiff_eq_bot_iff.mp (hinj (hbot.trans (map_bot φ).symm)),
       fun hxy ↦ OrderHomClass.mono φ hxy⟩ } : FreeProduct A B ≃o C).symm

@[simp, grind =] lemma IsFreeProduct.orderIsoFreeProduct_symm_inl {A B C : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {ι₁ : BoundedLatticeHom A C} {ι₂ : BoundedLatticeHom B C}
    (h : IsFreeProduct ι₁ ι₂) (a : A) :
    h.orderIsoFreeProduct.symm (FreeProduct.inlHom a) = ι₁ a := FreeProduct.lift_inl ι₁ ι₂ a

@[simp, grind =] lemma IsFreeProduct.orderIsoFreeProduct_symm_inr {A B C : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {ι₁ : BoundedLatticeHom A C} {ι₂ : BoundedLatticeHom B C}
    (h : IsFreeProduct ι₁ ι₂) (b : B) :
    h.orderIsoFreeProduct.symm (FreeProduct.inrHom b) = ι₂ b := FreeProduct.lift_inr ι₁ ι₂ b

@[simp, grind =] lemma IsFreeProduct.orderIsoFreeProduct_inl {A B C : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {ι₁ : BoundedLatticeHom A C} {ι₂ : BoundedLatticeHom B C}
    (h : IsFreeProduct ι₁ ι₂) (a : A) :
    h.orderIsoFreeProduct (ι₁ a) = FreeProduct.inlHom a :=
  h.orderIsoFreeProduct.symm.injective (by simp)

@[simp, grind =] lemma IsFreeProduct.orderIsoFreeProduct_inr {A B C : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
    {ι₁ : BoundedLatticeHom A C} {ι₂ : BoundedLatticeHom B C}
    (h : IsFreeProduct ι₁ ι₂) (b : B) :
    h.orderIsoFreeProduct (ι₂ b) = FreeProduct.inrHom b :=
  h.orderIsoFreeProduct.symm.injective (by simp)

namespace FreeProduct

/-- If `A` is atomless and `B` is nontrivial, then `FreeProduct A B` is atomless. -/
theorem isAtomless_of_left {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsAtomless A] [Nontrivial B] : IsAtomless (FreeProduct A B) := by
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hle⟩ := exists_rect_le_of_ne_bot hc.ne'
  have _ : Nontrivial A := nontrivial_of_ne a ⊥ ha
  obtain ⟨a', ha'0, ha'lt⟩ := IsAtomless.exists_lt_lt a (bot_lt_iff_ne_bot.mpr ha)
  refine ⟨rect a' b, bot_lt_iff_ne_bot.mpr ((isFreeProduct (A := A) (B := B)).inf_ne_bot
    ha'0.ne' hb), lt_of_le_of_ne
    ((rect_le_rect_iff.mpr (Or.inr (Or.inr ⟨ha'lt.le, le_rfl⟩))).trans hle) fun heq ↦ ?_⟩
  rcases rect_le_rect_iff.mp (heq ▸ hle) with ha0 | hb0 | ⟨haa', -⟩
  · exact ha ha0
  · exact hb hb0
  · exact ha'lt.not_ge haa'

/-- If `A` is nontrivial and `B` is atomless, then `FreeProduct A B` is atomless. -/
theorem isAtomless_of_right {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [IsAtomless B] : IsAtomless (FreeProduct A B) :=
  (comm (A := A) (B := B)).isAtomless_iff.mpr isAtomless_of_left

end FreeProduct

/-! ### Finite iterated free powers -/

/-- The finite **$n$-fold free power** $\bigoplus_{i < n} B$ of a Boolean algebra `B`. -/
@[expose] def FreePower (B : Type*) [BooleanAlgebra B] (n : ℕ) : Type _ :=
  TopologicalSpace.Clopens (Fin n → StoneSpectrum B)

namespace FreePower

section Basic

variable {B : Type*} [BooleanAlgebra B]

/-- The Boolean algebra structure on `FreePower B n`. -/
instance instBooleanAlgebra (n : ℕ) : BooleanAlgebra (FreePower B n) :=
  inferInstanceAs (BooleanAlgebra (TopologicalSpace.Clopens (Fin n → StoneSpectrum B)))

/-- `FreePower B n` is inhabited by `⊥`. -/
instance instInhabited (n : ℕ) : Inhabited (FreePower B n) := ⟨⊥⟩

variable (B) in
/-- Canonical order isomorphism identifying `FreePower B n` with
`TopologicalSpace.Clopens (Fin n → StoneSpectrum B)`. -/
@[expose] def clopensOrderIso (n : ℕ) :
    FreePower B n ≃o TopologicalSpace.Clopens (Fin n → StoneSpectrum B) where
  toFun K := K
  invFun K := K
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `FreePower.clopensOrderIso`. -/
lemma clopensOrderIso_apply {n : ℕ} (x : FreePower B n) : clopensOrderIso B n x = x := rfl

/-- Inverse evaluation of `FreePower.clopensOrderIso`. -/
lemma clopensOrderIso_symm_apply {n : ℕ}
    (K : TopologicalSpace.Clopens (Fin n → StoneSpectrum B)) :
    (clopensOrderIso B n).symm K = K := rfl

/-- Extensionality for `FreePower B n` via membership in `clopensOrderIso B n`. -/
@[ext]
theorem ext {n : ℕ} {x y : FreePower B n}
    (h : ∀ U : Fin n → StoneSpectrum B,
      U ∈ clopensOrderIso B n x ↔ U ∈ clopensOrderIso B n y) : x = y :=
  (clopensOrderIso B n).injective (TopologicalSpace.Clopens.ext (Set.ext h))

private lemma isClopen_pi_basicClopen {n : ℕ} (b : Fin n → B) :
    IsClopen (Set.univ.pi fun i ↦ (StoneSpectrum.basicClopen (b i) : Set (StoneSpectrum B))) := by
  have hset :
      (Set.univ.pi fun i ↦ (StoneSpectrum.basicClopen (b i) : Set (StoneSpectrum B))) =
        ⋂ i : Fin n, (fun U : Fin n → StoneSpectrum B ↦ U i) ⁻¹'
          (StoneSpectrum.basicClopen (b i) : Set (StoneSpectrum B)) := by
    ext U; simp
  rw [hset]
  exact isClopen_iInter_of_finite fun i ↦
    (StoneSpectrum.basicClopen (b i)).isClopen.preimage (continuous_apply i)

/-- Basic box element in `FreePower B n` associated with a tuple `b : Fin n → B`. -/
def rectPi {n : ℕ} (b : Fin n → B) : FreePower B n :=
  (clopensOrderIso B n).symm
    ⟨Set.univ.pi fun i ↦ (StoneSpectrum.basicClopen (b i) : Set (StoneSpectrum B)),
      isClopen_pi_basicClopen b⟩

@[simp, grind =]
lemma mem_clopensOrderIso_rectPi {n : ℕ} (b : Fin n → B) (U : Fin n → StoneSpectrum B) :
    U ∈ clopensOrderIso B n (rectPi b) ↔ ∀ i : Fin n, b i ∈ U i := by
  rw [rectPi, clopensOrderIso_symm_apply]
  change U ∈ Set.univ.pi (fun i ↦ (StoneSpectrum.basicClopen (b i) : Set (StoneSpectrum B))) ↔ _
  simp

/-- Meet of two coordinate boxes in `FreePower B n`. -/
theorem rectPi_inf_rectPi {n : ℕ} (b₁ b₂ : Fin n → B) :
    rectPi b₁ ⊓ rectPi b₂ = rectPi (fun i ↦ b₁ i ⊓ b₂ i) := by
  ext U; rw [map_inf]
  change (U ∈ clopensOrderIso B n (rectPi b₁) ∧ U ∈ clopensOrderIso B n (rectPi b₂)) ↔
    U ∈ clopensOrderIso B n (rectPi fun i ↦ b₁ i ⊓ b₂ i)
  rw [mem_clopensOrderIso_rectPi, mem_clopensOrderIso_rectPi, mem_clopensOrderIso_rectPi,
    ← forall_and]
  exact forall_congr' fun i ↦ (Order.PFilter.inf_mem_iff (F := (U i).toPFilter)).symm

/-- A coordinate box `rectPi b` vanishes in `FreePower B n` iff some coordinate is `⊥`. -/
theorem rectPi_eq_bot_iff {n : ℕ} {b : Fin n → B} : rectPi b = ⊥ ↔ ∃ i : Fin n, b i = ⊥ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hall; push Not at hall
    have hmem : ∀ i : Fin n, ∃ U : StoneSpectrum B, b i ∈ U := fun i ↦ by
      obtain ⟨U, hU⟩ := basicSet_nonempty_of_ne_bot (hall i)
      exact ⟨U, StoneSpectrum.mem_basicSet.mp hU⟩
    choose U hU using hmem
    have hbox : U ∈ clopensOrderIso B n (rectPi b) := (mem_clopensOrderIso_rectPi b U).mpr hU
    rw [h, map_bot] at hbox; exact hbox
  · rintro ⟨i, hi⟩; apply ext; intro U; simp only [mem_clopensOrderIso_rectPi, map_bot]
    refine ⟨fun hU ↦ ?_, False.elim⟩
    have := hU i; rw [hi] at this; exact (U i).bot_notMem this

/-- A coordinate box `rectPi b` is nonzero in `FreePower B n` iff all coordinates are nonzero. -/
theorem rectPi_ne_bot_iff {n : ℕ} {b : Fin n → B} : rectPi b ≠ ⊥ ↔ ∀ i : Fin n, b i ≠ ⊥ := by
  simpa using rectPi_eq_bot_iff.not

/-- Two boxes `rectPi b₁` and `rectPi b₂` are disjoint iff they are disjoint at some coordinate. -/
theorem disjoint_rectPi_iff {n : ℕ} {b₁ b₂ : Fin n → B} :
    Disjoint (rectPi b₁) (rectPi b₂) ↔ ∃ i : Fin n, Disjoint (b₁ i) (b₂ i) := by
  simp only [disjoint_iff, rectPi_inf_rectPi, rectPi_eq_bot_iff]

/-- Ordering between two coordinate boxes in `FreePower B n`. -/
theorem rectPi_le_rectPi_iff {n : ℕ} {b₁ b₂ : Fin n → B} :
    rectPi b₁ ≤ rectPi b₂ ↔ (∃ i : Fin n, b₁ i = ⊥) ∨ (∀ i : Fin n, b₁ i ≤ b₂ i) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hbot : ∃ i : Fin n, b₁ i = ⊥; · exact Or.inl hbot
    refine Or.inr fun i ↦ ?_; push Not at hbot
    have hmem : ∀ j : Fin n, ∃ U : StoneSpectrum B, b₁ j ∈ U := fun j ↦ by
      obtain ⟨U, hU⟩ := basicSet_nonempty_of_ne_bot (hbot j)
      exact ⟨U, StoneSpectrum.mem_basicSet.mp hU⟩
    choose U₀ hU₀ using hmem
    rw [← StoneSpectrum.basicSet_subset_iff]; intro V hV
    let U : Fin n → StoneSpectrum B := Function.update U₀ i V
    have hU : U ∈ clopensOrderIso B n (rectPi b₁) := by
      rw [mem_clopensOrderIso_rectPi]; intro j
      by_cases hj : j = i
      · subst hj; simpa [U] using StoneSpectrum.mem_basicSet.mp hV
      · simpa [U, hj] using hU₀ j
    have hU2 := (clopensOrderIso B n).monotone h hU
    rw [mem_clopensOrderIso_rectPi] at hU2
    simpa [U, StoneSpectrum.mem_basicSet] using hU2 i
  · rintro (hbot | hle)
    · rw [rectPi_eq_bot_iff.mpr hbot]; exact _root_.bot_le
    · intro U hU
      change U ∈ clopensOrderIso B n (rectPi b₁) at hU
      change U ∈ clopensOrderIso B n (rectPi b₂)
      rw [mem_clopensOrderIso_rectPi] at hU ⊢
      exact fun i ↦ (U i).toPFilter.mem_of_le (hle i) (hU i)

end Basic

section IsosAndNormalForm

variable {B : Type*} [BooleanAlgebra B]

variable (B) in
/-- Zero-fold free power `FreePower B 0` is canonically order-isomorphic to `Bool`. -/
noncomputable def zeroOrderIso : FreePower B 0 ≃o Bool := by
  classical
  refine
    { toFun := fun K ↦ decide (Fin.elim0 ∈ clopensOrderIso B 0 K)
      invFun := fun b ↦ cond b ⊤ ⊥
      left_inv := fun K ↦ ?_
      right_inv := fun b ↦ by cases b <;> simp [← SetLike.mem_coe]
      map_rel_iff' := fun {K₁ K₂} ↦ ?_ }
  · by_cases hmem : Fin.elim0 ∈ clopensOrderIso B 0 K
    · simp only [hmem, decide_true, Bool.cond_true]
      apply ext; intro U; rw [Subsingleton.elim U Fin.elim0]; simp [hmem, ← SetLike.mem_coe]
    · simp only [hmem, decide_false, Bool.cond_false]
      apply ext; intro U; rw [Subsingleton.elim U Fin.elim0]; simp [hmem, ← SetLike.mem_coe]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · intro U hU; change U ∈ clopensOrderIso B 0 K₁ at hU; change U ∈ clopensOrderIso B 0 K₂
      rw [Subsingleton.elim U Fin.elim0] at hU ⊢
      by_cases h2 : Fin.elim0 ∈ clopensOrderIso B 0 K₂; · exact h2
      have h1t : decide (Fin.elim0 ∈ clopensOrderIso B 0 K₁) = true := decide_eq_true hU
      have h2f : decide (Fin.elim0 ∈ clopensOrderIso B 0 K₂) = false := decide_eq_false h2
      change decide (Fin.elim0 ∈ clopensOrderIso B 0 K₁) ≤
        decide (Fin.elim0 ∈ clopensOrderIso B 0 K₂) at h
      rw [h1t, h2f] at h; exact absurd h (by decide)
    · by_cases h1 : Fin.elim0 ∈ clopensOrderIso B 0 K₁
      · have h2 : Fin.elim0 ∈ clopensOrderIso B 0 K₂ := (clopensOrderIso B 0).monotone h h1
        simp [h1, h2]
      · simp [h1]

@[simp, grind =]
lemma zeroOrderIso_rectPi (b : Fin 0 → B) : zeroOrderIso B (rectPi b) = true := by
  classical
  change decide (Fin.elim0 ∈ clopensOrderIso B 0 (rectPi b)) = true
  simp

variable (B) in
/-- One-fold free power `FreePower B 1` is canonically order-isomorphic to `B`. -/
noncomputable def oneOrderIso : FreePower B 1 ≃o B :=
  ((clopensOrderIso B 1).trans
    (clopensOrderIsoOfHomeomorph (Homeomorph.funUnique (Fin 1) (StoneSpectrum B)))).trans
    (StoneSpectrum.clopensOrderIso B).symm

@[simp, grind =]
lemma oneOrderIso_rectPi (b : Fin 1 → B) : oneOrderIso B (rectPi b) = b 0 := by
  apply StoneSpectrum.basicClopen_injective; rw [← StoneSpectrum.clopensOrderIso_apply]; ext U
  rw [SetLike.mem_coe, SetLike.mem_coe, oneOrderIso, OrderIso.trans_apply, OrderIso.trans_apply,
    OrderIso.apply_symm_apply, mem_clopensOrderIsoOfHomeomorph, mem_clopensOrderIso_rectPi,
    StoneSpectrum.mem_basicClopen]
  exact ⟨fun h ↦ h 0, fun h i ↦ (Fin.eq_zero i).symm ▸ h⟩

private def piFinSuccHomeomorph (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (Fin (n + 1) → X) ≃ₜ X × (Fin n → X) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi <| Fin.cases continuous_fst
    fun i ↦ (continuous_apply i).comp continuous_snd

variable (B) in
private noncomputable def clopensSpectrumHomeomorph (n : ℕ) :
    StoneSpectrum (TopologicalSpace.Clopens (Fin n → StoneSpectrum B)) ≃ₜ
      StoneSpectrum (FreePower B n) where
  toFun := StoneSpectrum.comap (clopensOrderIso B n).toBoundedLatticeHom
  invFun := StoneSpectrum.comap (clopensOrderIso B n).symm.toBoundedLatticeHom
  left_inv W := StoneSpectrum.ext <| by ext K; simp [StoneSpectrum.mem_comap]
  right_inv W := StoneSpectrum.ext <| by ext K; simp [StoneSpectrum.mem_comap]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

variable (B) in
private lemma mem_clopensSpectrumHomeomorph (n : ℕ)
    (W : StoneSpectrum (TopologicalSpace.Clopens (Fin n → StoneSpectrum B))) (x : FreePower B n) :
    x ∈ clopensSpectrumHomeomorph B n W ↔ clopensOrderIso B n x ∈ W := by
  change x ∈ StoneSpectrum.comap (clopensOrderIso B n).toBoundedLatticeHom W ↔ _
  rw [StoneSpectrum.mem_comap]; rfl

variable (B) in
private noncomputable def spectrumFreePowerHomeomorph (n : ℕ) :
    (Fin n → StoneSpectrum B) ≃ₜ StoneSpectrum (FreePower B n) :=
  (StoneSpectrum.evalHomeomorph (Fin n → StoneSpectrum B)).trans (clopensSpectrumHomeomorph B n)

variable (B) in
private lemma mem_spectrumFreePowerHomeomorph (n : ℕ)
    (τ : Fin n → StoneSpectrum B) (x : FreePower B n) :
    x ∈ spectrumFreePowerHomeomorph B n τ ↔ τ ∈ clopensOrderIso B n x := by
  rw [spectrumFreePowerHomeomorph, Homeomorph.trans_apply, mem_clopensSpectrumHomeomorph]
  change clopensOrderIso B n x ∈ StoneSpectrum.evalPoint (Fin n → StoneSpectrum B) τ ↔ _
  rw [StoneSpectrum.mem_evalPoint]

variable (B) in
private noncomputable def succHomeomorph (n : ℕ) :
    (Fin (n + 1) → StoneSpectrum B) ≃ₜ StoneSpectrum B × StoneSpectrum (FreePower B n) :=
  (piFinSuccHomeomorph (StoneSpectrum B) n).trans
    ((Homeomorph.refl (StoneSpectrum B)).prodCongr (spectrumFreePowerHomeomorph B n))

variable (B) in
/-- Inductive decomposition `FreePower B (n + 1) ≃o FreeProduct B (FreePower B n)`. -/
noncomputable def succOrderIso (n : ℕ) :
    FreePower B (n + 1) ≃o FreeProduct B (FreePower B n) :=
  ((clopensOrderIso B (n + 1)).trans (clopensOrderIsoOfHomeomorph (succHomeomorph B n))).trans
    (FreeProduct.clopensOrderIso B (FreePower B n)).symm

@[simp, grind =]
lemma succOrderIso_rectPi (n : ℕ) (b : Fin (n + 1) → B) :
    succOrderIso B n (rectPi b) = FreeProduct.rect (b 0) (rectPi (Fin.tail b)) := by
  apply FreeProduct.ext; rintro ⟨U₀, W⟩
  let τ : Fin n → StoneSpectrum B := (spectrumFreePowerHomeomorph B n).symm W
  have hmemW : rectPi (Fin.tail b) ∈ W ↔ ∀ i : Fin n, b i.succ ∈ τ i := by
    rw [← (spectrumFreePowerHomeomorph B n).apply_symm_apply W, mem_spectrumFreePowerHomeomorph,
      mem_clopensOrderIso_rectPi]
    rfl
  rw [succOrderIso, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply,
    FreeProduct.clopensOrderIso_rect]
  change (U₀, W) ∈ clopensOrderIsoOfHomeomorph (succHomeomorph B n)
      (clopensOrderIso B (n + 1) (rectPi b)) ↔
    (U₀, W) ∈ StoneSpectrum.basicClopen (b 0) ×ˢ StoneSpectrum.basicClopen (rectPi (Fin.tail b))
  rw [mem_clopensOrderIsoOfHomeomorph, TopologicalSpace.Clopens.mem_prod,
    StoneSpectrum.mem_basicClopen, StoneSpectrum.mem_basicClopen, mem_clopensOrderIso_rectPi]
  have hsymm : (succHomeomorph B n).symm (U₀, W) = Fin.cons U₀ τ := by
    rw [succHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.prodCongr_symm,
      Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_symm]
    rfl
  rw [hsymm, Fin.forall_fin_succ, hmemW]; rfl

/-- Finite box decomposition of `FreePower B n`. -/
theorem exists_fin_rectPi_eq {n : ℕ} (c : FreePower B n) :
    ∃ (k : ℕ) (b : Fin k → Fin n → B),
      (∀ j i, b j i ≠ ⊥) ∧ c = Finset.univ.sup fun j ↦ rectPi (b j) := by
  classical
  induction n with
  | zero =>
    by_cases hc : zeroOrderIso B c = true
    · refine ⟨1, fun _ ↦ Fin.elim0, fun _ i ↦ Fin.elim0 i, ?_⟩
      apply (zeroOrderIso B).injective; rw [hc]
      have h0 : (Finset.univ.sup fun _ : Fin 1 ↦ rectPi (Fin.elim0 : Fin 0 → B)) =
          rectPi (Fin.elim0 : Fin 0 → B) := by simp
      rw [h0, zeroOrderIso_rectPi]
    · have hbot : c = ⊥ := (zeroOrderIso B).injective
        ((Bool.eq_false_iff.mpr hc).trans (map_bot (zeroOrderIso B)).symm)
      exact ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, by simp [hbot]⟩
  | succ m ih =>
    obtain ⟨p, a, d, hrect⟩ := FreeProduct.exists_fin_rect_eq (succOrderIso B m c)
    choose kr br hbr_ne hdr using fun r : Fin p ↦ ih (d r)
    let R := Finset.univ.filter fun r : Fin p ↦ a r ≠ ⊥
    let s : Finset (Fin (m + 1) → B) :=
      R.biUnion fun r ↦ Finset.univ.image fun j : Fin (kr r) ↦ Fin.cons (a r) (br r j)
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine ⟨s.card, fun u ↦ (e u).val, ?_, ?_⟩
    · intro u i
      rcases Finset.mem_biUnion.mp (e u).property with ⟨r, hrR, hjmem⟩
      rcases Finset.mem_image.mp hjmem with ⟨j, -, hcons⟩
      dsimp only; rw [← hcons]
      exact Fin.cases (Finset.mem_filter.mp hrR).2 (fun l ↦ hbr_ne r j l) i
    · apply (succOrderIso B m).injective
      rw [hrect, map_finset_sup]; simp only [Function.comp_def, succOrderIso_rectPi]
      have hsup1 :
          (Finset.univ.sup fun u : Fin s.card ↦
            FreeProduct.rect ((e u).val 0) (rectPi (Fin.tail (e u).val))) =
            s.sup fun v ↦ FreeProduct.rect (v 0) (rectPi (Fin.tail v)) := by
        rw [← Finset.sup_attach s (fun v ↦ FreeProduct.rect (v 0) (rectPi (Fin.tail v))),
          Finset.attach_eq_univ, ← Finset.map_univ_equiv e, Finset.sup_map]; rfl
      rw [hsup1, Finset.sup_biUnion]
      have hinner : ∀ r : Fin p,
          ((Finset.univ.image fun j : Fin (kr r) ↦
              (Fin.cons (a r) (br r j) : Fin (m + 1) → B)).sup
            fun v ↦ FreeProduct.rect (v 0) (rectPi (Fin.tail v))) =
          FreeProduct.rect (a r) (d r) := fun r ↦ by
        rw [Finset.sup_image]
        have hstep :
            (Finset.univ.sup ((fun v ↦ FreeProduct.rect (v 0) (rectPi (Fin.tail v))) ∘
              fun j : Fin (kr r) ↦ (Fin.cons (a r) (br r j) : Fin (m + 1) → B))) =
            Finset.univ.sup fun j : Fin (kr r) ↦ FreeProduct.rect (a r) (rectPi (br r j)) :=
          Finset.sup_congr rfl fun j _ ↦ rfl
        rw [hstep, hdr r, FreeProduct.rect_def, map_finset_sup, Finset.sup_inf_distrib_left]
        exact Finset.sup_congr rfl fun j _ ↦ rfl
      rw [Finset.sup_congr rfl fun r _ ↦ hinner r]
      refine le_antisymm (Finset.sup_le fun r _ ↦ ?_) (Finset.sup_mono (Finset.filter_subset _ _))
      by_cases har : a r = ⊥; · simp [har]
      exact Finset.le_sup (f := fun r ↦ FreeProduct.rect (a r) (d r))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩)

/-- Functoriality of `FreePower` on order isomorphisms. -/
noncomputable def orderIso {B' : Type*} [BooleanAlgebra B']
    (e : B ≃o B') (n : ℕ) : FreePower B n ≃o FreePower B' n :=
  let hStone : StoneSpectrum B ≃ₜ StoneSpectrum B' :=
    { toFun := StoneSpectrum.comap e.symm.toBoundedLatticeHom
      invFun := StoneSpectrum.comap e.toBoundedLatticeHom
      left_inv := fun U ↦ StoneSpectrum.ext <| by ext x; simp [StoneSpectrum.mem_comap]
      right_inv := fun W ↦ StoneSpectrum.ext <| by ext x; simp [StoneSpectrum.mem_comap]
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  ((clopensOrderIso B n).trans
    (clopensOrderIsoOfHomeomorph (Homeomorph.piCongrRight fun _ ↦ hStone))).trans
    (clopensOrderIso B' n).symm

@[simp, grind =]
lemma orderIso_rectPi {B' : Type*} [BooleanAlgebra B']
    (e : B ≃o B') (n : ℕ) (b : Fin n → B) : orderIso e n (rectPi b) = rectPi (e ∘ b) := by
  apply ext; intro V
  rw [orderIso, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply,
    mem_clopensOrderIsoOfHomeomorph, mem_clopensOrderIso_rectPi, mem_clopensOrderIso_rectPi]
  simp [StoneSpectrum.mem_comap]

end IsosAndNormalForm

section StructureProps

/-- Every finite free power `FreePower B n` of a nontrivial Boolean algebra `B` is nontrivial. -/
instance instNontrivial {B : Type*} [BooleanAlgebra B] [Nontrivial B] :
    ∀ n : ℕ, Nontrivial (FreePower B n)
  | 0 => Equiv.nontrivial (zeroOrderIso B).toEquiv
  | n + 1 =>
    have : Nontrivial (FreePower B n) := instNontrivial n
    Equiv.nontrivial (succOrderIso B n).toEquiv

/-- Every positive finite free power `FreePower B n` (`0 < n`) of an infinite Boolean algebra `B`
is infinite. -/
theorem instInfinite {B : Type*} [BooleanAlgebra B] [Infinite B] {n : ℕ} (hn : 0 < n) :
    Infinite (FreePower B n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Infinite (FreeProduct B (FreePower B m)) := FreeProduct.infinite_of_left
  exact (Equiv.infinite_iff (succOrderIso B m).symm.toEquiv).mp inferInstance

/-- Instance variant of `FreePower.instInfinite` for positive successor indices `n + 1`. -/
instance instInfiniteSucc {B : Type*} [BooleanAlgebra B] [Infinite B] (n : ℕ) :
    Infinite (FreePower B (n + 1)) := instInfinite (Nat.succ_pos n)

/-- Every positive finite free power `FreePower B n` (`0 < n`) of a nontrivial atomless Boolean
algebra `B` is atomless. -/
theorem isAtomless {B : Type*} [BooleanAlgebra B] [IsAtomless B] [Nontrivial B]
    {n : ℕ} (hn : 0 < n) : IsAtomless (FreePower B n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (succOrderIso B m).isAtomless_iff.mpr FreeProduct.isAtomless_of_left

end StructureProps

end FreePower

/-! ### Domain-authentic positive and negative witnesses -/

namespace FreeProduct

/-- `Bool` is a left identity for `FreeProduct`: `FreeProduct Bool B ≃o B`. -/
noncomputable def boolLeftOrderIso (B : Type*) [BooleanAlgebra B] : FreeProduct Bool B ≃o B :=
  let botHom : BoundedLatticeHom Bool B :=
    { toFun := fun b ↦ cond b ⊤ ⊥
      map_sup' := fun a b ↦ by cases a <;> cases b <;> simp
      map_inf' := fun a b ↦ by cases a <;> cases b <;> simp
      map_top' := rfl, map_bot' := rfl }
  let hfin : ∀ c : FreeProduct Bool B, ∃ b : B, c = inrHom b := fun c ↦ by
    obtain ⟨k, a, b, rfl⟩ := exists_fin_rect_eq c
    refine ⟨Finset.univ.sup fun i ↦ if a i then b i else ⊥, ?_⟩
    rw [map_finset_sup]; refine Finset.sup_congr rfl fun i _ ↦ ?_
    change rect (a i) (b i) = inrHom (if a i = true then b i else ⊥)
    cases ha : a i
    · simp [← bot_eq_false]
    · simp [← top_eq_true]
  let f := lift botHom (BoundedLatticeHom.id B)
  { toFun := f, invFun := inrHom
    left_inv := fun c ↦ by obtain ⟨b, rfl⟩ := hfin c; simp [f]
    right_inv := fun b ↦ by simp [f]
    map_rel_iff' := fun {c₁ c₂} ↦ by
      obtain ⟨b₁, rfl⟩ := hfin c₁; obtain ⟨b₂, rfl⟩ := hfin c₂
      exact ⟨fun h ↦ OrderHomClass.mono inrHom (by simpa [f] using h),
        fun h ↦ OrderHomClass.mono f h⟩ }

/-- `Bool` is a right identity for `FreeProduct`: `FreeProduct A Bool ≃o A`. -/
noncomputable def boolRightOrderIso (A : Type*) [BooleanAlgebra A] : FreeProduct A Bool ≃o A :=
  comm.trans (boolLeftOrderIso A)

/-- Concrete finite evaluation: `FreeProduct Bool Bool` is order-isomorphic to `Bool`. -/
noncomputable def boolBoolOrderIso : FreeProduct Bool Bool ≃o Bool := boolLeftOrderIso Bool

end FreeProduct

/-- Negative non-vacuity witness: `FreeProduct Bool Bool` is not atomless. -/
theorem not_isAtomless_freeProduct_bool_bool : ¬ IsAtomless (FreeProduct Bool Bool) := fun h ↦
  not_isAtomless_bool ((FreeProduct.boolBoolOrderIso).isAtomless_iff.mp h)

/-- Positive witness: `FreeProduct (FreeBooleanAlgebra ℕ) (FreeBooleanAlgebra ℕ)` is nontrivial
and atomless. -/
theorem exists_nontrivial_isAtomless_freeProduct :
    ∃ (A : Type) (_ : BooleanAlgebra A) (B : Type) (_ : BooleanAlgebra B),
      Nontrivial A ∧ Nontrivial B ∧
        Nontrivial (FreeProduct A B) ∧ IsAtomless (FreeProduct A B) :=
  ⟨FreeBooleanAlgebra ℕ, inferInstance, FreeBooleanAlgebra ℕ, inferInstance,
    inferInstance, inferInstance, inferInstance, FreeProduct.isAtomless_of_left⟩

/-- Positive witness: `FreePower (FreeBooleanAlgebra ℕ) 2` is infinite and atomless. -/
theorem exists_nontrivial_freePower_two :
    ∃ (B : Type) (_ : BooleanAlgebra B),
      Nontrivial B ∧ Infinite (FreePower B 2) ∧ IsAtomless (FreePower B 2) :=
  ⟨FreeBooleanAlgebra ℕ, inferInstance, inferInstance,
    FreePower.instInfinite (by omega), FreePower.isAtomless (by omega)⟩

end BooleanAlgebra
