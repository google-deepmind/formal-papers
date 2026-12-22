module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.RingTheory.Morita.Corner.Basic
public import TauCeti.RingTheory.Morita.Corner.Exact
public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.RingTheory.Morita.Corner.Simple

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Idempotent Corners, Birkhoff–Morita Invariance, and Directed Colimits of Simple Rings

This module develops the ideal-theoretic, Morita-theoretic, and directed-colimit theory of simple
rings and idempotent corner rings:

- **Corner ideal compression and expansion**: for an idempotent `e` in a unital ring `R`,
  `IsIdempotentElem.compressTwoSidedIdeal` and `IsIdempotentElem.expandTwoSidedIdeal` form an order
  isomorphism `IsIdempotentElem.twoSidedIdealCornerOrderIso` when `TwoSidedIdeal.span {e} = ⊤`,
  giving `IsIdempotentElem.isSimpleRing_corner_iff`.
- **Corners and minimal left ideals in simple rings**: every nonzero idempotent `e ≠ 0` in a simple
  unital ring `R` is full (`IsIdempotentElem.twoSidedIdeal_span_singleton_eq_top`), making
  `he.Corner` simple and Morita equivalent to `R`, with `Ideal.span {e}` simple as an `R`-module
  iff every nonzero element of `he.Corner` is a unit
  (`IsIdempotentElem.isSimpleModule_span_singleton_iff_forall_isUnit`).
- **Birkhoff–Morita invariance of two-sided ideals and simplicity**: two-sided ideals of `A`
  correspond anti-isomorphically to Birkhoff classes (`ModuleCat.IsBirkhoffClass`) in
  `ModuleCat.{max u w} A` (`ModuleCat.twoSidedIdealBirkhoffOrderIso`), yielding an explicit order
  isomorphism `MoritaEquivalence.twoSidedIdealOrderIso : TwoSidedIdeal A ≃o TwoSidedIdeal B` across
  any `MoritaEquivalence R₀ A B` and proving `IsMoritaEquivalent.isSimpleRing_iff`.
- **Directed colimits and directed unions of simple rings**: directed colimits of simple possibly
  non-unital, possibly non-associative rings along injective transition homomorphisms are simple
  (`DirectLimit.isSimpleRing_of_injective`); unital transition homomorphisms out of simple unital
  rings are automatically injective (`DirectLimit.transition_injective`), equipping unital directed
  colimits (`DirectLimit.instIsSimpleRing`) and directed unions of simple unital subrings
  (`Subring.isSimpleRing_of_directed_iUnion_eq_univ`) with simplicity; and the block-diagonal
  `2^n × 2^n` rational matrix colimit (`DyadicMatrixDirectLimit`) furnishes an explicit simple
  unital ring that is not left Artinian (`not_isArtinianRing_dyadicMatrixDirectLimit`), accompanied
  by positive and negative `[Nontrivial]` witnesses.

## Main declarations

* `IsIdempotentElem.compressTwoSidedIdeal`, `IsIdempotentElem.expandTwoSidedIdeal`,
  `IsIdempotentElem.twoSidedIdealCornerOrderIso`, `IsIdempotentElem.isSimpleRing_corner_iff`.
* `IsIdempotentElem.twoSidedIdeal_span_singleton_eq_top`, `IsIdempotentElem.isSimpleRing_corner`,
  `IsIdempotentElem.isMoritaEquivalent_corner_of_isSimpleRing`,
  `IsIdempotentElem.isSimpleModule_span_singleton_iff_forall_isUnit`,
  `IsIdempotentElem.isSimpleModule_span_singleton_iff_nontrivial_and_forall_isUnit`.
* `ModuleCat.IsBirkhoffClass`, `ModuleCat.birkhoffClassOfTwoSidedIdeal`,
  `ModuleCat.twoSidedIdealOfBirkhoffClass`, `ModuleCat.twoSidedIdealBirkhoffOrderIso`,
  `ModuleCat.birkhoffEquivalenceOrderIso`, `MoritaEquivalence.twoSidedIdealOrderIso`,
  `MoritaEquivalence.isSimpleRing_iff`, `IsMoritaEquivalent.isSimpleRing_iff`.
* `DirectLimit.isSimpleRing_of_injective`, `DirectLimit.transition_injective`,
  `DirectLimit.Ring.of_injective`, `DirectLimit.instIsSimpleRing`,
  `Subring.isSimpleRing_of_directed_iUnion_eq_univ`.
* `dyadicMatrixHom`, `DyadicMatrixDirectLimit`,
  `DirectLimit.instIsSimpleRingDyadicMatrixDirectLimit`,
  `not_isArtinianRing_dyadicMatrixDirectLimit`.

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits

universe u v w u₀ u₁ u₂

/-! ### 1. Corner ideal compression, expansion, and full-idempotent lattice isomorphism -/

namespace IsIdempotentElem

section CornerIdeals

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- For an idempotent `e` in an associative unital ring `R`, the *corner compression* of a
two-sided ideal `I : TwoSidedIdeal R` is `{x : he.Corner | x.1 ∈ I}`. -/
def compressTwoSidedIdeal (I : TwoSidedIdeal R) : TwoSidedIdeal he.Corner :=
  TwoSidedIdeal.mk' {x : he.Corner | x.val ∈ I} I.zero_mem (fun hx hy ↦ I.add_mem hx hy)
    (fun hx ↦ I.neg_mem hx) (fun {x y} hy ↦ I.mul_mem_left x.val y.val hy)
    (fun {x y} hx ↦ I.mul_mem_right x.val y.val hx)

/-- Definitional carrier formula for `IsIdempotentElem.compressTwoSidedIdeal`. -/
theorem compressTwoSidedIdeal_def (I : TwoSidedIdeal R) :
    (he.compressTwoSidedIdeal I : Set he.Corner) = {x : he.Corner | x.val ∈ I} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for corner ideal compression:
`x ∈ he.compressTwoSidedIdeal I ↔ x.1 ∈ I`. -/
@[simp, grind =]
theorem mem_compressTwoSidedIdeal_iff {I : TwoSidedIdeal R} {x : he.Corner} :
    x ∈ he.compressTwoSidedIdeal I ↔ x.val ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Membership in `he.compressTwoSidedIdeal I` via `he.compress a` (`e * a * e`) for `a ∈ I`. -/
theorem mem_compressTwoSidedIdeal_iff_exists_compress {I : TwoSidedIdeal R} {x : he.Corner} :
    x ∈ he.compressTwoSidedIdeal I ↔ ∃ a ∈ I, he.compress a = x := by
  rw [he.mem_compressTwoSidedIdeal_iff]
  refine ⟨fun hx ↦ ⟨x.val, hx, he.compress_val x⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  rw [he.val_compress]
  exact I.mul_mem_right _ e (I.mul_mem_left e a ha)

/-- Monotonicity of corner ideal compression `I ↦ he.compressTwoSidedIdeal I`. -/
theorem compressTwoSidedIdeal_mono {I₁ I₂ : TwoSidedIdeal R} (h : I₁ ≤ I₂) :
    he.compressTwoSidedIdeal I₁ ≤ he.compressTwoSidedIdeal I₂ :=
  fun _ hx ↦ he.mem_compressTwoSidedIdeal_iff.mpr (h (he.mem_compressTwoSidedIdeal_iff.mp hx))

/-- Compressing the zero two-sided ideal `⊥` yields `⊥` in the corner ring. -/
@[simp, grind =]
theorem compressTwoSidedIdeal_bot : he.compressTwoSidedIdeal ⊥ = ⊥ := by
  ext x
  simp only [mem_compressTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot]
  exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

/-- Compressing the unit two-sided ideal `⊤` yields `⊤` in the corner ring. -/
@[simp, grind =]
theorem compressTwoSidedIdeal_top : he.compressTwoSidedIdeal ⊤ = ⊤ := by ext x; simp

/-- For an idempotent `e` in an associative unital ring `R`, the *ideal expansion* of a two-sided
ideal `J : TwoSidedIdeal he.Corner` is the two-sided ideal of `R` spanned by `J`. -/
def expandTwoSidedIdeal (J : TwoSidedIdeal he.Corner) : TwoSidedIdeal R :=
  TwoSidedIdeal.span (Subtype.val '' (J : Set he.Corner))

/-- Definitional formula for `IsIdempotentElem.expandTwoSidedIdeal`. -/
theorem expandTwoSidedIdeal_def (J : TwoSidedIdeal he.Corner) :
    he.expandTwoSidedIdeal J = TwoSidedIdeal.span (Subtype.val '' (J : Set he.Corner)) := rfl

/-- Every `x ∈ J` has ambient value `x.1` in `he.expandTwoSidedIdeal J`. -/
theorem val_mem_expandTwoSidedIdeal {J : TwoSidedIdeal he.Corner} {x : he.Corner} (hx : x ∈ J) :
    x.val ∈ he.expandTwoSidedIdeal J :=
  TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩

/-- Monotonicity of corner ideal expansion `J ↦ he.expandTwoSidedIdeal J`. -/
theorem expandTwoSidedIdeal_mono {J₁ J₂ : TwoSidedIdeal he.Corner} (h : J₁ ≤ J₂) :
    he.expandTwoSidedIdeal J₁ ≤ he.expandTwoSidedIdeal J₂ :=
  TwoSidedIdeal.span_mono (Set.image_mono h)

/-- Expanding the zero two-sided ideal `⊥` of the corner ring yields `⊥` in `R`. -/
@[simp, grind =]
theorem expandTwoSidedIdeal_bot : he.expandTwoSidedIdeal ⊥ = ⊥ := by
  rw [eq_bot_iff, expandTwoSidedIdeal_def, TwoSidedIdeal.span_le]
  rintro _ ⟨x : he.Corner, hx : x ∈ (⊥ : TwoSidedIdeal he.Corner), rfl⟩
  have hx0 : x = 0 := (TwoSidedIdeal.mem_bot he.Corner).mp hx
  rw [hx0, Corner.val_zero]
  exact (⊥ : TwoSidedIdeal R).zero_mem

/-- For any idempotent `e` and any `J : TwoSidedIdeal he.Corner`, compressing the expanded ideal
`he.expandTwoSidedIdeal J` recovers `J`. -/
@[simp, grind =]
theorem compressTwoSidedIdeal_expandTwoSidedIdeal (J : TwoSidedIdeal he.Corner) :
    he.compressTwoSidedIdeal (he.expandTwoSidedIdeal J) = J := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    he.mem_compressTwoSidedIdeal_iff.mpr (he.val_mem_expandTwoSidedIdeal hx)
  let H : AddSubgroup R :=
    { carrier := {z : R | he.compress z ∈ J}
      zero_mem' := by simp [J.zero_mem]
      add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
        change he.compress (z₁ + z₂) ∈ J; rw [he.compress_add]; exact J.add_mem h₁ h₂
      neg_mem' := fun {z} hz ↦ by
        change he.compress (-z) ∈ J
        have hneg : he.compress (-z) = -he.compress z := Subtype.ext (by simp)
        rw [hneg]; exact J.neg_mem hz }
  have hsub : (he.expandTwoSidedIdeal J : Set R) ⊆ H := by
    rw [expandTwoSidedIdeal_def, TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff]
    rintro a _ ⟨y : he.Corner, hy : y ∈ J, rfl⟩ b
    change he.compress (a * y.val * b) ∈ J
    have hmul : he.compress (a * y.val * b) = he.compress a * y * he.compress b := by
      apply Subtype.ext; simp only [Corner.val_mul, val_compress]
      calc e * (a * y.val * b) * e
        _ = e * (a * (e * (y.val * e)) * b) * e := by rw [he.corner_val_mul, he.mul_corner_val]
        _ = (e * a * e) * y.val * (e * b * e) := by simp only [mul_assoc]
    rw [hmul]; exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hy)
  simpa [H] using hsub (he.mem_compressTwoSidedIdeal_iff.mp hx)

/-- If `e` is a full idempotent (`TwoSidedIdeal.span {e} = ⊤`), expanding the corner compression of
any `I : TwoSidedIdeal R` recovers `I`. -/
theorem expandTwoSidedIdeal_compressTwoSidedIdeal (hfull : TwoSidedIdeal.span {e} = ⊤)
    (I : TwoSidedIdeal R) :
    he.expandTwoSidedIdeal (he.compressTwoSidedIdeal I) = I := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [expandTwoSidedIdeal_def, TwoSidedIdeal.span_le]
    rintro _ ⟨y, hy, rfl⟩; exact he.mem_compressTwoSidedIdeal_iff.mp hy
  · let K := he.expandTwoSidedIdeal (he.compressTwoSidedIdeal I)
    let H₁ : AddSubgroup R :=
      { carrier := {v : R | ∀ a b : R, a * e * b * x * v ∈ K}
        zero_mem' := fun a b ↦ by simp [K.zero_mem]
        add_mem' := fun {v₁ v₂} h₁ h₂ a b ↦ by
          change a * e * b * x * (v₁ + v₂) ∈ K; rw [mul_add]; exact K.add_mem (h₁ a b) (h₂ a b)
        neg_mem' := fun {v} hv a b ↦ by
          change a * e * b * x * (-v) ∈ K; rw [mul_neg]; exact K.neg_mem (hv a b) }
    have h1_H₁ : (1 : R) ∈ H₁ := by
      refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H₁)).mpr ?_
        (hfull ▸ TwoSidedIdeal.mem_top R)
      intro c y hy d a b
      rw [Set.mem_singleton_iff.mp hy]
      have hmid : he.compress (b * x * c) ∈ he.compressTwoSidedIdeal I := by
        rw [he.mem_compressTwoSidedIdeal_iff, he.val_compress]
        exact I.mul_mem_right _ e (I.mul_mem_left e _
          (I.mul_mem_right _ c (I.mul_mem_left b x hx)))
      have heq : a * e * b * x * (c * e * d) = a * (he.compress (b * x * c)).val * d := by
        rw [he.val_compress]; simp only [mul_assoc]
      change a * e * b * x * (c * e * d) ∈ K
      rw [heq]; exact K.mul_mem_right _ d (K.mul_mem_left a _ (he.val_mem_expandTwoSidedIdeal hmid))
    let H₂ : AddSubgroup R :=
      { carrier := {u : R | u * x ∈ K}
        zero_mem' := by simp [K.zero_mem]
        add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
          change (u₁ + u₂) * x ∈ K; rw [add_mul]; exact K.add_mem h₁ h₂
        neg_mem' := fun {u} hu ↦ by
          change (-u) * x ∈ K; rw [neg_mul]; exact K.neg_mem hu }
    have h1_H₂ : (1 : R) ∈ H₂ := by
      refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H₂)).mpr ?_
        (hfull ▸ TwoSidedIdeal.mem_top R)
      intro a y hy b; rw [Set.mem_singleton_iff.mp hy]; simpa [H₂] using h1_H₁ a b
    simpa [H₂] using h1_H₂

/-- **Corner lattice isomorphism for full idempotents**: when `TwoSidedIdeal.span {e} = ⊤`,
`he.compressTwoSidedIdeal` and `he.expandTwoSidedIdeal` form
`TwoSidedIdeal R ≃o TwoSidedIdeal he.Corner`. -/
def twoSidedIdealCornerOrderIso (hfull : TwoSidedIdeal.span {e} = ⊤) :
    TwoSidedIdeal R ≃o TwoSidedIdeal he.Corner :=
  OrderIso.ofHomInv
    ⟨he.compressTwoSidedIdeal, fun _ _ h ↦ he.compressTwoSidedIdeal_mono h⟩
    ⟨he.expandTwoSidedIdeal, fun _ _ h ↦ he.expandTwoSidedIdeal_mono h⟩
    (OrderHom.ext _ _ (funext he.compressTwoSidedIdeal_expandTwoSidedIdeal))
    (OrderHom.ext _ _ (funext (he.expandTwoSidedIdeal_compressTwoSidedIdeal hfull)))

/-- Definitional specification of `IsIdempotentElem.twoSidedIdealCornerOrderIso`. -/
theorem twoSidedIdealCornerOrderIso_def (hfull : TwoSidedIdeal.span {e} = ⊤) :
    (he.twoSidedIdealCornerOrderIso hfull : TwoSidedIdeal R → TwoSidedIdeal he.Corner) =
      he.compressTwoSidedIdeal := rfl

/-- Forward evaluation of `IsIdempotentElem.twoSidedIdealCornerOrderIso`. -/
@[simp, grind =]
theorem twoSidedIdealCornerOrderIso_apply (hfull : TwoSidedIdeal.span {e} = ⊤)
    (I : TwoSidedIdeal R) :
    he.twoSidedIdealCornerOrderIso hfull I = he.compressTwoSidedIdeal I := rfl

/-- Inverse evaluation of `IsIdempotentElem.twoSidedIdealCornerOrderIso`. -/
@[simp, grind =]
theorem twoSidedIdealCornerOrderIso_symm_apply (hfull : TwoSidedIdeal.span {e} = ⊤)
    (J : TwoSidedIdeal he.Corner) :
    (he.twoSidedIdealCornerOrderIso hfull).symm J = he.expandTwoSidedIdeal J := rfl

/-- For a full idempotent `e` (`TwoSidedIdeal.span {e} = ⊤`), `he.Corner` is simple iff `R` is. -/
theorem isSimpleRing_corner_iff (hfull : TwoSidedIdeal.span {e} = ⊤) :
    IsSimpleRing he.Corner ↔ IsSimpleRing R := by
  rw [isSimpleRing_iff, isSimpleRing_iff]
  exact (he.twoSidedIdealCornerOrderIso hfull).symm.isSimpleOrder_iff

end CornerIdeals

/-! ### 2. Corners and minimal left ideals in simple unital rings -/

section SimpleRingCorners

variable {R : Type u} [Ring R] [IsSimpleRing R] {e : R} (he : IsIdempotentElem e)

omit he in
/-- In a simple unital ring `R`, every nonzero element `e ≠ 0` generates `⊤` as a two-sided ideal
(`TwoSidedIdeal.span {e} = ⊤`); in particular, every nonzero idempotent is full. -/
theorem twoSidedIdeal_span_singleton_eq_top (he0 : e ≠ 0) :
    TwoSidedIdeal.span {e} = ⊤ :=
  (IsSimpleRing.simple.eq_bot_or_eq_top (TwoSidedIdeal.span {e})).resolve_left fun hbot ↦
    he0 ((TwoSidedIdeal.mem_bot R).mp (hbot ▸ TwoSidedIdeal.subset_span rfl))

/-- In a simple unital ring `R`, the corner ring `he.Corner` of any nonzero idempotent `e ≠ 0` is a
simple unital ring. -/
theorem isSimpleRing_corner (he0 : e ≠ 0) : IsSimpleRing he.Corner :=
  (he.isSimpleRing_corner_iff (twoSidedIdeal_span_singleton_eq_top he0)).mpr inferInstance

/-- In a simple unital `R₀`-algebra `R`, `R` is Morita equivalent as an `R₀`-algebra to the corner
ring `he.Corner` of any nonzero idempotent `e ≠ 0`. -/
theorem isMoritaEquivalent_corner_of_isSimpleRing (R₀ : Type v) [CommSemiring R₀] [Algebra R₀ R]
    (he0 : e ≠ 0) : IsMoritaEquivalent R₀ R he.Corner :=
  he.isMoritaEquivalent_corner R₀ (twoSidedIdeal_span_singleton_eq_top he0)

/-- In a simple unital ring `R` (with no Artinian assumption), for any nonzero idempotent `e ≠ 0`,
the principal left ideal `Ideal.span {e}` is a simple left `R`-module if and only if every nonzero
element of `he.Corner` is a two-sided unit in `he.Corner`. -/
theorem isSimpleModule_span_singleton_iff_forall_isUnit (he0 : e ≠ 0) :
    IsSimpleModule R (Ideal.span {e} : Ideal R) ↔ ∀ x : he.Corner, x ≠ 0 → IsUnit x := by
  classical
  refine ⟨fun hsimple x hx0 ↦ ?_, fun hdiv ↦ ?_⟩
  · let f := he.endSpanSingletonRingEquiv.symm x
    have hf0 : f.unop ≠ 0 := fun h0 ↦
      hx0 (he.endSpanSingletonRingEquiv.symm.injective
        (by rw [map_zero]; exact MulOpposite.unop_injective h0))
    obtain ⟨u, hu⟩ := IsUnit.mk0 f.unop hf0
    have hfu : IsUnit f :=
      ⟨Units.opEquiv.symm (MulOpposite.op u), MulOpposite.unop_injective hu⟩
    simpa [f] using hfu.map he.endSpanSingletonRingEquiv.toRingHom.toMonoidHom
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨⟨⟨0, ⟨e, Ideal.mem_span_singleton_self e⟩,
      fun h ↦ he0 (congrArg Subtype.val h).symm⟩⟩, fun x hx0 y ↦ ?_⟩
    have hx_val0 : x.val ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    obtain ⟨rx, hrx⟩ := Ideal.mem_span_singleton'.mp x.property
    have hxe : x.val * e = x.val := by rw [← hrx, mul_assoc, he.eq]
    let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {z : R | ∀ r : R, e * r * z = 0}
      (fun _ ↦ mul_zero _) (fun {a b} ha hb r ↦ by rw [mul_add, ha r, hb r, add_zero])
      (fun {a} ha r ↦ by rw [mul_neg, ha r, neg_zero])
      (fun {s z} hz r ↦ by rw [← mul_assoc, mul_assoc e r s, hz (r * s)])
      (fun {z t} hz r ↦ by rw [← mul_assoc, hz r, zero_mul])
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have h1 : ∀ r : R, e * r * 1 = 0 :=
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp (htop.symm ▸ TwoSidedIdeal.mem_top R)
      exact he0 (by simpa only [mul_one] using h1 1)
    have hK_bot : K = ⊥ := (IsSimpleRing.simple.eq_bot_or_eq_top K).resolve_right hK_ne_top
    have hex : ∃ r : R, e * r * x.val ≠ 0 := by
      by_contra! hall
      exact hx_val0 ((TwoSidedIdeal.mem_bot R).mp
        (hK_bot ▸ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x.val).mpr hall))
    obtain ⟨r, hr⟩ := hex
    let c : he.Corner := he.compress (r * x.val)
    have hc_val : c.val = e * r * x.val := by
      rw [he.val_compress, ← mul_assoc e r x.val, mul_assoc (e * r) x.val e, hxe]
    obtain ⟨u, hu⟩ := hdiv c (fun hc ↦ hr (hc_val ▸ congrArg Subtype.val hc))
    let d : he.Corner := ↑u⁻¹
    have hdc : d.val * c.val = e := by simpa [d, hu] using congrArg Subtype.val u.inv_mul
    obtain ⟨ry, hry⟩ := Ideal.mem_span_singleton'.mp y.property
    refine ⟨ry * d.val * r, Subtype.ext ?_⟩
    change (ry * d.val * r) * x.val = y.val
    calc (ry * d.val * r) * x.val
      _ = ry * (d.val * e * r * x.val) := by rw [he.corner_val_mul d]; simp only [mul_assoc]
      _ = ry * (d.val * (e * r * x.val)) := by simp only [mul_assoc]
      _ = ry * e := by rw [← hc_val, hdc]
      _ = y.val := hry

/-- Division-ring formulation of minimal left ideal duality in a simple unital ring: for `e ≠ 0`,
`Ideal.span {e}` is a simple left `R`-module iff `he.Corner` is nontrivial and every nonzero
element of `he.Corner` is a unit. -/
theorem isSimpleModule_span_singleton_iff_nontrivial_and_forall_isUnit (he0 : e ≠ 0) :
    IsSimpleModule R (Ideal.span {e} : Ideal R) ↔
      Nontrivial he.Corner ∧ ∀ x : he.Corner, x ≠ 0 → IsUnit x := by
  have hnt : Nontrivial he.Corner := ⟨⟨0, 1, fun h ↦ he0 (congrArg Subtype.val h).symm⟩⟩
  rw [he.isSimpleModule_span_singleton_iff_forall_isUnit he0]
  exact ⟨fun h ↦ ⟨hnt, h⟩, And.right⟩

end SimpleRingCorners

end IsIdempotentElem

/-! ### 3. Birkhoff–Morita invariance of two-sided ideals and simplicity -/

namespace ModuleCat

section Birkhoff

variable {A : Type u} [Ring A]

/-- A subset `P : Set (ModuleCat.{max u w} A)` is a *Birkhoff class* (or module variety) if it
contains all zero objects and is closed under `Type (max u w)`-indexed categorical products
`∏ᶜ Z`, monomorphisms `Mono`, and epimorphisms `Epi`. -/
def IsBirkhoffClass (P : Set (ModuleCat.{max u w} A)) : Prop :=
  (∀ X : ModuleCat.{max u w} A, IsZero X → X ∈ P) ∧
  (∀ (ι : Type (max u w)) (Z : ι → ModuleCat.{max u w} A), (∀ i, Z i ∈ P) →
    (∏ᶜ Z : ModuleCat.{max u w} A) ∈ P) ∧
  (∀ {X Y : ModuleCat.{max u w} A} (f : X ⟶ Y), Mono f → Y ∈ P → X ∈ P) ∧
  (∀ {X Y : ModuleCat.{max u w} A} (f : X ⟶ Y), Epi f → X ∈ P → Y ∈ P)

/-- Characterization of `ModuleCat.IsBirkhoffClass` via closure under zero objects, products,
monomorphisms, and epimorphisms. -/
@[simp, grind =]
theorem isBirkhoffClass_iff (P : Set (ModuleCat.{max u w} A)) :
    IsBirkhoffClass.{u, w} P ↔
      (∀ X : ModuleCat.{max u w} A, IsZero X → X ∈ P) ∧
      (∀ (ι : Type (max u w)) (Z : ι → ModuleCat.{max u w} A), (∀ i, Z i ∈ P) →
        (∏ᶜ Z : ModuleCat.{max u w} A) ∈ P) ∧
      (∀ {X Y : ModuleCat.{max u w} A} (f : X ⟶ Y), Mono f → Y ∈ P → X ∈ P) ∧
      (∀ {X Y : ModuleCat.{max u w} A} (f : X ⟶ Y), Epi f → X ∈ P → Y ∈ P) := Iff.rfl

/-- Every Birkhoff class is closed under categorical isomorphisms. -/
theorem IsBirkhoffClass.of_iso {P : Set (ModuleCat.{max u w} A)} (hP : IsBirkhoffClass.{u, w} P)
    {X Y : ModuleCat.{max u w} A} (i : X ≅ Y) (hY : Y ∈ P) : X ∈ P :=
  hP.2.2.1 i.hom inferInstance hY

/-- The Birkhoff class `{M | ∀ a ∈ I, ∀ m : M, a • m = 0}` cut out by `I : TwoSidedIdeal A`. -/
def birkhoffClassOfTwoSidedIdeal (I : TwoSidedIdeal A) : Set (ModuleCat.{max u w} A) :=
  {M : ModuleCat.{max u w} A | ∀ a ∈ I, ∀ m : M, a • m = 0}

/-- Definitional formula for `ModuleCat.birkhoffClassOfTwoSidedIdeal`. -/
theorem birkhoffClassOfTwoSidedIdeal_def (I : TwoSidedIdeal A) :
    birkhoffClassOfTwoSidedIdeal.{u, w} I =
      {M : ModuleCat.{max u w} A | ∀ a ∈ I, ∀ m : M, a • m = 0} := rfl

/-- Membership criterion for `ModuleCat.birkhoffClassOfTwoSidedIdeal I`. -/
@[simp, grind =]
theorem mem_birkhoffClassOfTwoSidedIdeal_iff {I : TwoSidedIdeal A}
    {M : ModuleCat.{max u w} A} :
    M ∈ birkhoffClassOfTwoSidedIdeal.{u, w} I ↔ ∀ a ∈ I, ∀ m : M, a • m = 0 := Iff.rfl

/-- For every `I : TwoSidedIdeal A`, `birkhoffClassOfTwoSidedIdeal I` is a Birkhoff class. -/
theorem isBirkhoffClass_birkhoffClassOfTwoSidedIdeal (I : TwoSidedIdeal A) :
    IsBirkhoffClass.{u, w} (birkhoffClassOfTwoSidedIdeal.{u, w} I) := by
  refine ⟨fun X hX a _ m ↦ ?_, fun ι Z hZ a ha m ↦ ?_, fun {X Y} f hf hY a ha x ↦ ?_,
    fun {X Y} f hf hX a ha y ↦ ?_⟩
  · have : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp hX
    exact Subsingleton.elim _ _
  · apply ((ModuleCat.mono_iff_injective (piIsoPi Z).hom).mp inferInstance)
    rw [map_zero]; ext i
    have h1 := congrArg (fun g : ∏ᶜ Z ⟶ Z i ↦ g.hom (a • m)) (piIsoPi_hom_ker_subtype Z i)
    dsimp at h1; rw [h1, map_smul, hZ i a ha ((Pi.π Z i).hom m)]; rfl
  · apply ((ModuleCat.mono_iff_injective f).mp hf)
    rw [map_smul, hY a ha (f.hom x), map_zero]
  · obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp hf y
    rw [← map_smul, hX a ha x, map_zero]

/-- The two-sided ideal of `A` annihilating all universe-lifted cyclic quotients `ULift.{w} (A ⧸ L)`
belonging to `P : Set (ModuleCat.{max u w} A)`. -/
def twoSidedIdealOfBirkhoffClass (P : Set (ModuleCat.{max u w} A)) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk'
    {a : A | ∀ L : Ideal A, ModuleCat.of A (ULift.{w} (A ⧸ L)) ∈ P → ∀ x : A ⧸ L, a • x = 0}
    (fun _ _ _ ↦ zero_smul A _)
    (fun {a b} ha hb L hL x ↦ by rw [add_smul, ha L hL x, hb L hL x, add_zero])
    (fun {a} ha L hL x ↦ by rw [neg_smul, ha L hL x, neg_zero])
    (fun {r a} ha L hL x ↦ by rw [mul_smul, ha L hL x, smul_zero])
    (fun {a s} ha L hL x ↦ by rw [mul_smul, ha L hL (s • x)])

/-- Definitional carrier formula for `ModuleCat.twoSidedIdealOfBirkhoffClass`. -/
theorem twoSidedIdealOfBirkhoffClass_def (P : Set (ModuleCat.{max u w} A)) :
    (twoSidedIdealOfBirkhoffClass.{u, w} P : Set A) =
      {a : A | ∀ L : Ideal A, ModuleCat.of A (ULift.{w} (A ⧸ L)) ∈ P → ∀ x : A ⧸ L, a • x = 0} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for `ModuleCat.twoSidedIdealOfBirkhoffClass P`. -/
@[simp, grind =]
theorem mem_twoSidedIdealOfBirkhoffClass_iff {P : Set (ModuleCat.{max u w} A)} {a : A} :
    a ∈ twoSidedIdealOfBirkhoffClass.{u, w} P ↔
      ∀ L : Ideal A, ModuleCat.of A (ULift.{w} (A ⧸ L)) ∈ P → ∀ x : A ⧸ L, a • x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- Recovering `I : TwoSidedIdeal A` from `birkhoffClassOfTwoSidedIdeal I`. -/
@[simp, grind =]
theorem twoSidedIdealOfBirkhoffClass_birkhoffClassOfTwoSidedIdeal (I : TwoSidedIdeal A) :
    twoSidedIdealOfBirkhoffClass.{u, w} (birkhoffClassOfTwoSidedIdeal.{u, w} I) = I := by
  ext a
  simp only [mem_twoSidedIdealOfBirkhoffClass_iff, mem_birkhoffClassOfTwoSidedIdeal_iff]
  refine ⟨fun h ↦ ?_, fun ha L hL x ↦ congrArg ULift.down (hL a ha (ULift.up x))⟩
  have hmem : ∀ b ∈ I, ∀ m : ULift.{w} (A ⧸ I.asIdeal), b • m = 0 := by
    rintro b hb ⟨y⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I.asIdeal y
    apply ULift.ext; change I.asIdeal.mkQ (b * r) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal]
    exact I.mul_mem_right b r hb
  have h0 := h I.asIdeal hmem (I.asIdeal.mkQ 1)
  have hmk : I.asIdeal.mkQ a = 0 := by
    rw [show I.asIdeal.mkQ a = a • I.asIdeal.mkQ 1 by rw [← map_smul, smul_eq_mul, mul_one], h0]
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal] at hmk

private lemma cyclic_quot_mem_of_mem_birkhoffClass {P : Set (ModuleCat.{max u w} A)}
    (hP : IsBirkhoffClass.{u, w} P) {M : ModuleCat.{max u w} A} (hM : M ∈ P) (m : M) :
    ModuleCat.of A (ULift.{w} (A ⧸ LinearMap.ker (LinearMap.toSpanSingleton A M m))) ∈ P := by
  let g : (A ⧸ LinearMap.ker (LinearMap.toSpanSingleton A M m)) →ₗ[A] M :=
    (LinearMap.toSpanSingleton A M m).ker.liftQ (LinearMap.toSpanSingleton A M m) le_rfl
  have hg : Function.Injective g :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let f : ModuleCat.of A (ULift.{w} (A ⧸ LinearMap.ker (LinearMap.toSpanSingleton A M m))) ⟶ M :=
    ModuleCat.ofHom (g.comp ULift.moduleEquiv.toLinearMap)
  exact hP.2.2.1 f ((ModuleCat.mono_iff_injective f).mpr (hg.comp ULift.moduleEquiv.injective)) hM

/-- Every Birkhoff class `P` in `ModuleCat.{max u w} A` equals
`birkhoffClassOfTwoSidedIdeal (twoSidedIdealOfBirkhoffClass P)`. -/
theorem birkhoffClassOfTwoSidedIdeal_twoSidedIdealOfBirkhoffClass
    {P : Set (ModuleCat.{max u w} A)} (hP : IsBirkhoffClass.{u, w} P) :
    birkhoffClassOfTwoSidedIdeal.{u, w} (twoSidedIdealOfBirkhoffClass.{u, w} P) = P := by
  classical
  let I := twoSidedIdealOfBirkhoffClass.{u, w} P
  have hP_prod : ∀ (ι : Type (max u w)) (Z : ι → ModuleCat.{max u w} A),
      (∀ i, Z i ∈ P) → ModuleCat.of A (∀ i, Z i) ∈ P :=
    fun ι Z hZ ↦ hP.2.2.2 (piIsoPi Z).hom inferInstance (hP.2.1 ι Z hZ)
  have hAI : ModuleCat.of A (ULift.{w} (A ⧸ I.asIdeal)) ∈ P := by
    let Λ := {L : Ideal A // ModuleCat.of A (ULift.{w} (A ⧸ L)) ∈ P}
    let Z : ULift.{w} Λ → ModuleCat.{max u w} A :=
      fun l ↦ ModuleCat.of A (ULift.{w} (A ⧸ l.down.val))
    have hZ : ModuleCat.of A (∀ l : ULift.{w} Λ, Z l) ∈ P :=
      hP_prod (ULift.{w} Λ) Z (fun l ↦ l.down.property)
    let raw : A →ₗ[A] ∀ l : ULift.{w} Λ, Z l :=
      LinearMap.pi fun l ↦ ULift.moduleEquiv.symm.toLinearMap.comp l.down.val.mkQ
    have hle : I.asIdeal ≤ LinearMap.ker raw := by
      intro a ha; rw [LinearMap.mem_ker]; ext ⟨⟨L, hL⟩⟩
      have h0 := (mem_twoSidedIdealOfBirkhoffClass_iff.mp (TwoSidedIdeal.mem_asIdeal.mp ha))
        L hL (L.mkQ 1)
      change L.mkQ a = 0
      rw [show L.mkQ a = a • L.mkQ 1 by rw [← map_smul, smul_eq_mul, mul_one], h0]
    let diag : (A ⧸ I.asIdeal) →ₗ[A] ∀ l : ULift.{w} Λ, Z l := I.asIdeal.liftQ raw hle
    have hdiag_inj : Function.Injective diag := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, Submodule.eq_bot_iff]
      rintro _ ⟨a, ha : raw a = 0, rfl⟩
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal,
        mem_twoSidedIdealOfBirkhoffClass_iff]
      intro L₀ hL₀ x
      let K := LinearMap.ker (LinearMap.toSpanSingleton A (A ⧸ L₀) x)
      have hK : ModuleCat.of A (ULift.{w} (A ⧸ K)) ∈ P := by
        have heq : K = LinearMap.ker
            (LinearMap.toSpanSingleton A (ModuleCat.of A (ULift.{w} (A ⧸ L₀))) (ULift.up x)) := by
          ext r; simp only [K, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          exact ⟨fun hr ↦ ULift.ext hr, fun hr ↦ congrArg ULift.down hr⟩
        rw [heq]; exact cyclic_quot_mem_of_mem_birkhoffClass hP hL₀ (ULift.up x)
      have haK : a ∈ K :=
        (Submodule.Quotient.mk_eq_zero K).mp (congrArg ULift.down (congrFun ha ⟨⟨K, hK⟩⟩))
      simpa [K] using haK
    let f : ModuleCat.of A (ULift.{w} (A ⧸ I.asIdeal)) ⟶ ModuleCat.of A (∀ l : ULift.{w} Λ, Z l) :=
      ModuleCat.ofHom (diag.comp ULift.moduleEquiv.toLinearMap)
    exact hP.2.2.1 f
      ((ModuleCat.mono_iff_injective f).mpr (hdiag_inj.comp ULift.moduleEquiv.injective)) hZ
  ext M
  simp only [mem_birkhoffClassOfTwoSidedIdeal_iff]
  refine ⟨fun hM ↦ ?_, fun hM a ha m ↦ ?_⟩
  · let Q : Type (max u w) := ULift.{w} (A ⧸ I.asIdeal)
    let ι : Type (max u w) := M
    have hProd : ModuleCat.of A (ι → Q) ∈ P := hP_prod ι (fun _ ↦ ModuleCat.of A Q) (fun _ ↦ hAI)
    let incl : DirectSum ι (fun _ ↦ Q) →ₗ[A] (ι → Q) :=
      { toFun := fun x i ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hincl : Function.Injective incl := fun _ _ hxy ↦ DirectSum.ext fun i ↦ congrFun hxy i
    have hDS : ModuleCat.of A (DirectSum ι (fun _ ↦ Q)) ∈ P :=
      hP.2.2.1 (ModuleCat.ofHom incl) ((ModuleCat.mono_iff_injective _).mpr hincl) hProd
    have hker_le (m : ι) : I.asIdeal ≤ LinearMap.ker (LinearMap.toSpanSingleton A M m) :=
      fun a ha ↦ hM a (TwoSidedIdeal.mem_asIdeal.mp ha) m
    let evalComp : ∀ m : ι, Q →ₗ[A] M := fun m ↦
      (I.asIdeal.liftQ (LinearMap.toSpanSingleton A M m) (hker_le m)).comp
        ULift.moduleEquiv.toLinearMap
    let surjMap : DirectSum ι (fun _ ↦ Q) →ₗ[A] M := DirectSum.toModule A ι M evalComp
    have hsurj : Function.Surjective surjMap := fun m ↦
      ⟨DirectSum.lof A ι (fun _ ↦ Q) m (ULift.up (I.asIdeal.mkQ 1)), by
        change DirectSum.toModule A ι M evalComp
          (DirectSum.lof A ι (fun _ ↦ Q) m (ULift.up (I.asIdeal.mkQ 1))) = m
        rw [DirectSum.toModule_lof]
        change (I.asIdeal.liftQ (LinearMap.toSpanSingleton A M m) (hker_le m))
          (Submodule.Quotient.mk 1) = m
        rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]⟩
    exact hP.2.2.2 (ModuleCat.ofHom surjMap) ((ModuleCat.epi_iff_surjective _).mpr hsurj) hDS
  · have hK := cyclic_quot_mem_of_mem_birkhoffClass hP hM m
    let K := LinearMap.ker (LinearMap.toSpanSingleton A M m)
    have h0 := (mem_twoSidedIdealOfBirkhoffClass_iff.mp ha) K hK (K.mkQ 1)
    have hmk : K.mkQ a = 0 := by
      rw [show K.mkQ a = a • K.mkQ 1 by rw [← map_smul, smul_eq_mul, mul_one], h0]
    simpa [K] using (Submodule.Quotient.mk_eq_zero K).mp hmk

/-- **Birkhoff anti-isomorphism for two-sided ideals**: `I ↦ birkhoffClassOfTwoSidedIdeal I` is an
order isomorphism `TwoSidedIdeal A ≃o {P : Set (ModuleCat.{max u w} A) // IsBirkhoffClass P}ᵒᵈ`. -/
def twoSidedIdealBirkhoffOrderIso :
    TwoSidedIdeal A ≃o {P : Set (ModuleCat.{max u w} A) // IsBirkhoffClass.{u, w} P}ᵒᵈ :=
  OrderIso.ofHomInv
    { toFun := fun I ↦ OrderDual.toDual
        ⟨birkhoffClassOfTwoSidedIdeal.{u, w} I, isBirkhoffClass_birkhoffClassOfTwoSidedIdeal I⟩
      monotone' := fun _ _ hIJ _ hM a ha m ↦ hM a (hIJ ha) m }
    { toFun := fun P ↦ twoSidedIdealOfBirkhoffClass.{u, w} (OrderDual.ofDual P).val
      monotone' := fun _ _ hPQ _ ha L hL x ↦ ha L (hPQ hL) x }
    (OrderHom.ext _ _ (funext fun P ↦ OrderDual.toDual.injective <| Subtype.ext <|
      birkhoffClassOfTwoSidedIdeal_twoSidedIdealOfBirkhoffClass (OrderDual.ofDual P).property))
    (OrderHom.ext _ _ (funext twoSidedIdealOfBirkhoffClass_birkhoffClassOfTwoSidedIdeal))

/-- Underlying Birkhoff class of `ModuleCat.twoSidedIdealBirkhoffOrderIso I`. -/
@[simp, grind =]
theorem coe_ofDual_twoSidedIdealBirkhoffOrderIso_apply (I : TwoSidedIdeal A) :
    (OrderDual.ofDual (twoSidedIdealBirkhoffOrderIso.{u, w} I)).val =
      birkhoffClassOfTwoSidedIdeal.{u, w} I := rfl

/-- Inverse evaluation of `ModuleCat.twoSidedIdealBirkhoffOrderIso`. -/
@[simp, grind =]
theorem twoSidedIdealBirkhoffOrderIso_symm_apply
    (P : {P : Set (ModuleCat.{max u w} A) // IsBirkhoffClass.{u, w} P}ᵒᵈ) :
    (twoSidedIdealBirkhoffOrderIso.{u, w} (A := A)).symm P =
      twoSidedIdealOfBirkhoffClass.{u, w} (OrderDual.ofDual P).val := rfl

end Birkhoff

section Equivalence

/-- Pulling back a Birkhoff class along an equivalence of module categories yields a Birkhoff
class. -/
theorem IsBirkhoffClass.preimage_functor {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    (E : ModuleCat.{max u₁ u₂} B ≌ ModuleCat.{max u₁ u₂} A)
    {P : Set (ModuleCat.{max u₁ u₂} A)} (hP : IsBirkhoffClass.{u₁, u₂} P) :
    IsBirkhoffClass.{u₂, u₁} (E.functor.obj ⁻¹' P) := by
  refine ⟨fun X hX ↦ hP.1 _ (E.functor.map_isZero hX), fun ι Z hZ ↦ ?_,
    fun f hf hY ↦ hP.2.2.1 (E.functor.map f) (E.functor.map_mono f) hY,
    fun f hf hX ↦ hP.2.2.2 (E.functor.map f) (E.functor.map_epi f) hX⟩
  exact hP.of_iso (PreservesProduct.iso E.functor Z) (hP.2.1 ι _ hZ)

/-- Order isomorphism between Birkhoff classes of `ModuleCat.{max u₁ u₂} A` and
`ModuleCat.{max u₁ u₂} B` induced by `E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B`. -/
def birkhoffEquivalenceOrderIso {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B) :
    {P : Set (ModuleCat.{max u₁ u₂} A) // IsBirkhoffClass.{u₁, u₂} P} ≃o
      {Q : Set (ModuleCat.{max u₁ u₂} B) // IsBirkhoffClass.{u₂, u₁} Q} :=
  OrderIso.ofHomInv
    ⟨fun P ↦ ⟨E.inverse.obj ⁻¹' P.val, P.property.preimage_functor E.symm⟩, fun _ _ h _ hX ↦ h hX⟩
    ⟨fun Q ↦ ⟨E.functor.obj ⁻¹' Q.val, Q.property.preimage_functor E⟩, fun _ _ h _ hX ↦ h hX⟩
    (OrderHom.ext _ _ (funext fun Q ↦ Subtype.ext <| Set.ext fun Y ↦
      ⟨Q.property.of_iso (E.counitIso.app Y).symm, Q.property.of_iso (E.counitIso.app Y)⟩))
    (OrderHom.ext _ _ (funext fun P ↦ Subtype.ext <| Set.ext fun X ↦
      ⟨P.property.of_iso (E.unitIso.app X), P.property.of_iso (E.unitIso.app X).symm⟩))

/-- Underlying set of `ModuleCat.birkhoffEquivalenceOrderIso E P`. -/
@[simp, grind =]
theorem coe_birkhoffEquivalenceOrderIso_apply {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B)
    (P : {P : Set (ModuleCat.{max u₁ u₂} A) // IsBirkhoffClass.{u₁, u₂} P}) :
    (birkhoffEquivalenceOrderIso E P).val = E.inverse.obj ⁻¹' P.val := rfl

/-- Underlying set of `(ModuleCat.birkhoffEquivalenceOrderIso E).symm Q`. -/
@[simp, grind =]
theorem coe_birkhoffEquivalenceOrderIso_symm_apply {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B)
    (Q : {Q : Set (ModuleCat.{max u₁ u₂} B) // IsBirkhoffClass.{u₂, u₁} Q}) :
    ((birkhoffEquivalenceOrderIso E).symm Q).val = E.functor.obj ⁻¹' Q.val := rfl

end Equivalence

end ModuleCat

namespace MoritaEquivalence

/-- **Morita invariance of the two-sided ideal lattice**: any `e : MoritaEquivalence R₀ A B`
induces an order isomorphism `TwoSidedIdeal A ≃o TwoSidedIdeal B`. -/
def twoSidedIdealOrderIso {R₀ : Type u₀} [CommSemiring R₀]
    {A : Type u₁} [Ring A] [Algebra R₀ A] {B : Type u₂} [Ring B] [Algebra R₀ B]
    (e : MoritaEquivalence R₀ A B) : TwoSidedIdeal A ≃o TwoSidedIdeal B :=
  ModuleCat.twoSidedIdealBirkhoffOrderIso.{u₁, u₂}.trans <|
    (ModuleCat.birkhoffEquivalenceOrderIso e.eqv).dual.trans
      ModuleCat.twoSidedIdealBirkhoffOrderIso.{u₂, u₁}.symm

/-- Definitional formula for `MoritaEquivalence.twoSidedIdealOrderIso`. -/
theorem twoSidedIdealOrderIso_def {R₀ : Type u₀} [CommSemiring R₀]
    {A : Type u₁} [Ring A] [Algebra R₀ A] {B : Type u₂} [Ring B] [Algebra R₀ B]
    (e : MoritaEquivalence R₀ A B) (I : TwoSidedIdeal A) :
    e.twoSidedIdealOrderIso I =
      ModuleCat.twoSidedIdealOfBirkhoffClass.{u₂, u₁}
        (e.eqv.inverse.obj ⁻¹' ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₁, u₂} I) := rfl

/-- **Morita invariance of ring simplicity** along an explicit `MoritaEquivalence`. -/
theorem isSimpleRing_iff {R₀ : Type u₀} [CommSemiring R₀]
    {A : Type u₁} [Ring A] [Algebra R₀ A] {B : Type u₂} [Ring B] [Algebra R₀ B]
    (e : MoritaEquivalence R₀ A B) : IsSimpleRing A ↔ IsSimpleRing B := by
  rw [_root_.isSimpleRing_iff, _root_.isSimpleRing_iff]
  exact e.twoSidedIdealOrderIso.isSimpleOrder_iff

end MoritaEquivalence

/-- **Morita invariance of ring simplicity**: if two unital `R₀`-algebras `A` and `B` are Morita
equivalent (`IsMoritaEquivalent R₀ A B`), then `A` is simple iff `B` is simple. -/
theorem IsMoritaEquivalent.isSimpleRing_iff {R₀ : Type u₀} [CommSemiring R₀]
    {A : Type u₁} [Ring A] [Algebra R₀ A] {B : Type u₂} [Ring B] [Algebra R₀ B]
    (h : IsMoritaEquivalent R₀ A B) : IsSimpleRing A ↔ IsSimpleRing B := by
  obtain ⟨e⟩ := h.cond
  exact e.isSimpleRing_iff

/-! ### 4. Directed colimits and directed unions of simple rings -/

section DirectLimit

/-- **Directed colimit of non-unital simple rings**: if `(G_i, f_{ij})` is a directed system of
(possibly non-unital, possibly non-associative) simple rings over a nonempty directed preorder `ι`
with injective transition homomorphisms `f i j h`, then `DirectLimit G f` is a simple ring. -/
theorem DirectLimit.isSimpleRing_of_injective {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : ι → Type*} [∀ i, NonUnitalNonAssocRing (G i)] [∀ i, IsSimpleRing (G i)]
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} (f : ∀ i j (h : i ≤ j), T h)
    [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j (h : i ≤ j), NonUnitalRingHomClass (T h) (G i) (G j)]
    [DirectedSystem G (f · · ·)]
    (hf : ∀ i j (h : i ≤ j), Function.Injective (f i j h)) :
    IsSimpleRing (DirectLimit G f) := by
  have hof_inj : ∀ i, Function.Injective (DirectLimit.NonUnitalRing.of G f i) :=
    fun i ↦ DirectLimit.mk_injective f hf i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : G i₀)
  have hnt : Nontrivial (DirectLimit G f) :=
    ⟨⟨DirectLimit.NonUnitalRing.of G f i₀ a₀, 0, fun h ↦ ha₀ (hof_inj i₀ (by rwa [map_zero]))⟩⟩
  refine @IsSimpleRing.of_eq_bot_or_eq_top _ _ hnt fun J ↦ ?_
  rw [or_iff_not_imp_left]
  intro hJ
  obtain ⟨x, hxJ, hx0 : x ≠ 0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hJ : ⊥ < J)
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk f x
  have ha0 : a ≠ 0 := fun ha ↦ hx0 (by
    change DirectLimit.NonUnitalRing.of G f i a = 0; rw [ha, map_zero])
  rw [eq_top_iff]
  intro y _
  obtain ⟨j, b, rfl⟩ := DirectLimit.exists_eq_mk f y
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have hfik0 : f i k hik a ≠ 0 := fun h0 ↦ ha0 (hf i k hik (h0.trans (map_zero _).symm))
  have hmem_comap : f i k hik a ∈ J.comap (DirectLimit.NonUnitalRing.of G f k) := by
    rw [TwoSidedIdeal.mem_comap, DirectLimit.NonUnitalRing.of_f]; exact hxJ
  have hcomap_ne_bot : J.comap (DirectLimit.NonUnitalRing.of G f k) ≠ ⊥ := fun hbot ↦
    hfik0 ((TwoSidedIdeal.mem_bot (G k)).mp (hbot ▸ hmem_comap))
  have hcomap_top : J.comap (DirectLimit.NonUnitalRing.of G f k) = ⊤ :=
    (IsSimpleRing.simple.eq_bot_or_eq_top _).resolve_left hcomap_ne_bot
  have hb_mem : f j k hjk b ∈ J.comap (DirectLimit.NonUnitalRing.of G f k) :=
    hcomap_top.symm ▸ TwoSidedIdeal.mem_top (G k)
  rwa [TwoSidedIdeal.mem_comap, DirectLimit.NonUnitalRing.of_f] at hb_mem

/-- Every unital ring homomorphism between simple (possibly non-associative) unital rings in a
directed system is automatically injective. -/
theorem DirectLimit.transition_injective {ι : Type*} [Preorder ι] {G : ι → Type*}
    [∀ i, NonAssocRing (G i)] [∀ i, IsSimpleRing (G i)]
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} (f : ∀ i j (h : i ≤ j), T h)
    [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j (h : i ≤ j), RingHomClass (T h) (G i) (G j)] (i j : ι) (h : i ≤ j) :
    Function.Injective (f i j h) :=
  RingHom.injective (RingHomClass.toRingHom (f i j h))

/-- Every canonical stage map `DirectLimit.Ring.of G f i` from a unital (possibly non-associative)
simple ring into the directed colimit is injective. -/
theorem DirectLimit.Ring.of_injective {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, NonAssocRing (G i)] [∀ i, IsSimpleRing (G i)]
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} (f : ∀ i j (h : i ≤ j), T h)
    [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j (h : i ≤ j), RingHomClass (T h) (G i) (G j)]
    [DirectedSystem G (f · · ·)] (i : ι) :
    Function.Injective (DirectLimit.Ring.of G f i) :=
  RingHom.injective (DirectLimit.Ring.of G f i)

namespace DirectLimit

/-- **Directed colimit of unital simple rings**: `DirectLimit G f` of unital (possibly
non-associative) simple rings along unital ring homomorphisms over a nonempty directed preorder `ι`
is automatically simple. -/
instance instIsSimpleRing {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, NonAssocRing (G i)] [∀ i, IsSimpleRing (G i)]
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ i j (h : i ≤ j), T h}
    [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j (h : i ≤ j), RingHomClass (T h) (G i) (G j)] [DirectedSystem G (f · · ·)] :
    IsSimpleRing (DirectLimit G f) :=
  DirectLimit.isSimpleRing_of_injective f (DirectLimit.transition_injective f)

end DirectLimit

/-- **Directed union of simple unital subrings**: if `S : α → Subring R` is a nonempty directed
family of simple unital subrings covering `R` (`⋃ a, (S a : Set R) = Set.univ`), then `R` is
simple. -/
theorem Subring.isSimpleRing_of_directed_iUnion_eq_univ {R : Type*} [Ring R] {α : Type*}
    [Nonempty α] (S : α → Subring R) [∀ a, IsSimpleRing (S a)] (hdir : Directed (· ≤ ·) S)
    (huniv : ⋃ a, (S a : Set R) = Set.univ) : IsSimpleRing R := by
  let _ : Preorder α := Preorder.lift S
  have : IsDirectedOrder α := ⟨fun a b ↦ hdir a b⟩
  let f : ∀ (a b : α) (h : a ≤ b), S a →+* S b := fun _ _ h ↦ Subring.inclusion h
  have : DirectedSystem (fun a ↦ S a) (f · · ·) :=
    { map_self := fun _ _ ↦ rfl, map_map := fun _ _ _ _ _ _ ↦ rfl }
  let φ : DirectLimit (fun a ↦ S a) f →+* R :=
    DirectLimit.Ring.lift (fun a ↦ S a) f R (fun a ↦ (S a).subtype) (fun _ _ _ _ ↦ rfl)
  have hsurj : Function.Surjective φ := fun r ↦ by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ r)
    exact ⟨DirectLimit.Ring.of (fun b ↦ S b) f a ⟨r, ha⟩, rfl⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have : Nontrivial R := (S a₀).subtype_injective.nontrivial
  exact IsSimpleRing.of_surjective φ inferInstance hsurj

end DirectLimit

/-! ### 5. Non-Artinian block-diagonal `2^n × 2^n` rational matrix colimit & witnesses -/

section DyadicMatrixWitness

/-- Unital block-diagonal transition homomorphism
`Matrix (Fin m → Bool) (Fin m → Bool) ℚ →+* Matrix (Fin n → Bool) (Fin n → Bool) ℚ` (`m ≤ n`)
replicating `2^m × 2^m` rational matrices along the trailing `n - m` binary coordinates. -/
def dyadicMatrixHom (m n : ℕ) (h : m ≤ n) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℚ →+* Matrix (Fin n → Bool) (Fin n → Bool) ℚ where
  toFun X := Matrix.of fun i j ↦
    if ∀ k : Fin n, m ≤ k.val → i k = j k then
      X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
    else 0
  map_one' := by
    ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases htail : ∀ k : Fin n, m ≤ k.val → i k = j k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd htail hn]
      have heq : ((fun k ↦ i (Fin.castLE h k)) = fun k ↦ j (Fin.castLE h k)) ↔ i = j := by
        refine ⟨fun hinit ↦ funext fun k ↦ ?_, fun hij ↦ by rw [hij]⟩
        by_cases hkm : k.val < m
        · exact congrFun hinit ⟨k.val, hkm⟩
        · exact htail k (Nat.le_of_not_lt hkm)
      simp only [heq]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp htail,
        ite_eq_right_iff.mpr fun hij ↦ absurd (fun k _ ↦ congrFun hij k) htail]
  map_mul' X Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
    let e : (Fin n → Bool) ≃ (Fin m → Bool) × ({k : Fin n // m ≤ k.val} → Bool) :=
      { toFun := fun v ↦ (fun k ↦ v (Fin.castLE h k), fun k ↦ v k.val)
        invFun := fun p k ↦ if hkm : k.val < m then p.1 ⟨k.val, hkm⟩ else p.2 ⟨k,
          Nat.le_of_not_lt hkm⟩
        left_inv := fun v ↦ funext fun k ↦ by dsimp; split_ifs <;> rfl
        right_inv := fun ⟨u, w⟩ ↦ Prod.ext
          (funext fun k ↦ by simp [k.isLt])
          (funext fun ⟨k, hk⟩ ↦ by simp [Nat.not_lt.mpr hk]) }
    conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases htail : ∀ k : Fin n, m ≤ k.val → i k = j k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd htail hn]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (fun k : {k : Fin n // m ≤ k.val} ↦ i k.val)]
      · have h1 : ∀ k : Fin n, m ≤ k.val → i k = e.symm (u, fun k ↦ i k.val) k := fun k hk ↦ by
          simp [e, Nat.not_lt.mpr hk]
        have h2 : ∀ k : Fin n, m ≤ k.val → e.symm (u, fun k ↦ i k.val) k = j k :=
          fun k hk ↦ (h1 k hk).symm.trans (htail k hk)
        have hu : (fun k : Fin m ↦ e.symm (u, fun k ↦ i k.val) (Fin.castLE h k)) = u :=
          funext fun k ↦ by simp [e, k.isLt]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, hu]
      · intro w _ hw
        have hnot : ¬ ∀ k : Fin n, m ≤ k.val → i k = e.symm (u, w) k := fun hall ↦ hw <| by
          ext ⟨k, hk⟩; have hk' := hall k hk; simp [e, Nat.not_lt.mpr hk] at hk'; exact hk'.symm
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, zero_mul]
      · simp
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp htail]; symm
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h1 : ∀ k : Fin n, m ≤ k.val → i k = e.symm (u, w) k
      · have h2 : ¬ ∀ k : Fin n, m ≤ k.val → e.symm (u, w) k = j k :=
          fun h2 ↦ htail fun k hk ↦ (h1 k hk).trans (h2 k hk)
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, zero_mul]
  map_zero' := by ext; simp
  map_add' X Y := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Definitional matrix entry formula for `dyadicMatrixHom`. -/
theorem dyadicMatrixHom_def (m n : ℕ) (h : m ≤ n)
    (X : Matrix (Fin m → Bool) (Fin m → Bool) ℚ) :
    dyadicMatrixHom m n h X = Matrix.of fun i j ↦
      if ∀ k : Fin n, m ≤ k.val → i k = j k then
        X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
      else 0 := rfl

/-- Entrywise evaluation of `dyadicMatrixHom m n h X`. -/
@[simp, grind =]
theorem dyadicMatrixHom_apply (m n : ℕ) (h : m ≤ n)
    (X : Matrix (Fin m → Bool) (Fin m → Bool) ℚ) (i j : Fin n → Bool) :
    dyadicMatrixHom m n h X i j =
      if ∀ k : Fin n, m ≤ k.val → i k = j k then
        X (fun k ↦ i (Fin.castLE h k)) (fun k ↦ j (Fin.castLE h k))
      else 0 := rfl

namespace DirectLimit

/-- `DirectedSystem` instance for the block-diagonal `2^n × 2^n` rational matrix tower. -/
instance instDirectedSystemDyadicMatrixHom :
    DirectedSystem (fun n ↦ Matrix (Fin n → Bool) (Fin n → Bool) ℚ) (dyadicMatrixHom · · ·) where
  map_self n X := by
    ext i j
    have hvac : ∀ k : Fin n, n ≤ k.val → i k = j k := fun k hk ↦ absurd k.isLt (Nat.not_lt.mpr hk)
    rw [dyadicMatrixHom_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hvac hn]; rfl
  map_map {k j i} hij hjk X := by
    ext u v; simp only [dyadicMatrixHom_apply]
    have hiff : ((∀ r : Fin k, j ≤ r.val → u r = v r) ∧
        ∀ r : Fin j, i ≤ r.val → u (Fin.castLE hjk r) = v (Fin.castLE hjk r)) ↔
        (∀ r : Fin k, i ≤ r.val → u r = v r) := by
      refine ⟨fun ⟨h1, h2⟩ r hr ↦ ?_, fun h ↦ ?_⟩
      · by_cases hrj : r.val < j
        · exact h2 ⟨r.val, hrj⟩ hr
        · exact h1 r (Nat.le_of_not_lt hrj)
      · exact ⟨fun r hr ↦ h r (hij.trans hr), fun r hr ↦ h (Fin.castLE hjk r) hr⟩
    by_cases h1 : ∀ r : Fin k, j ≤ r.val → u r = v r
    · by_cases h2 : ∀ r : Fin j, i ≤ r.val → u (Fin.castLE hjk r) = v (Fin.castLE hjk r)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp ⟨h1, h2⟩) hn]; rfl
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp h2,
          ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp).2 h2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp).1 h1]

end DirectLimit

/-- The directed colimit $\varinjlim_{n \in \mathbb{N}} M_{2^n}(\mathbb{Q})$ of `2^n × 2^n`
rational matrix rings along block-diagonal doubling maps `X ↦ diag(X, X)`. -/
abbrev DyadicMatrixDirectLimit : Type :=
  DirectLimit (fun n : ℕ ↦ Matrix (Fin n → Bool) (Fin n → Bool) ℚ) dyadicMatrixHom

namespace DirectLimit

/-- `DyadicMatrixDirectLimit` is a simple unital ring. -/
instance instIsSimpleRingDyadicMatrixDirectLimit : IsSimpleRing DyadicMatrixDirectLimit :=
  inferInstance

end DirectLimit

private noncomputable def dyadicCornerProj (n : ℕ) : DyadicMatrixDirectLimit :=
  DirectLimit.Ring.of (fun k : ℕ ↦ Matrix (Fin k → Bool) (Fin k → Bool) ℚ) dyadicMatrixHom n
    (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1)

/-- The simple unital matrix direct limit `DyadicMatrixDirectLimit` is *not* left Artinian, as the
upper-left corner projections generate a strictly descending infinite chain of principal left
ideals. -/
theorem not_isArtinianRing_dyadicMatrixDirectLimit :
    ¬ IsArtinianRing DyadicMatrixDirectLimit := by
  intro hart
  have hanti : Antitone
      (fun n : ℕ ↦ (Ideal.span {dyadicCornerProj n} : Ideal DyadicMatrixDirectLimit)) := by
    intro m n hmn; rw [Ideal.span_singleton_le_iff_mem]
    have hmul : dyadicCornerProj n * dyadicCornerProj m = dyadicCornerProj n := by
      dsimp only [dyadicCornerProj]
      rw [← DirectLimit.Ring.of_f (f := dyadicMatrixHom) hmn, ← map_mul]
      congr 1; ext i j
      rw [Matrix.mul_apply, Fintype.sum_eq_single (fun _ : Fin n ↦ false)]
      · by_cases hi : (fun _ : Fin n ↦ false) = i
        · subst hi; rw [Matrix.single_apply_same, one_mul]
          by_cases hj : (fun _ : Fin n ↦ false) = j
          · subst hj; simp
          · rw [Matrix.single_apply_of_col_ne _ _ hj, dyadicMatrixHom_apply]
            split_ifs with htail
            · rw [Matrix.single_apply_of_col_ne]
              intro hinit; apply hj; ext k
              by_cases hkm : k.val < m
              · exact congrFun hinit ⟨k.val, hkm⟩
              · exact htail k (Nat.le_of_not_lt hkm)
            · rfl
        · rw [Matrix.single_apply_of_row_ne hi, zero_mul, Matrix.single_apply_of_row_ne hi]
      · intro v hv; rw [Matrix.single_apply_of_col_ne _ _ hv.symm, zero_mul]
    rw [← hmul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have : IsArtinian DyadicMatrixDirectLimit DyadicMatrixDirectLimit := hart
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes ⟨_, hanti⟩
  have hle : Ideal.span {dyadicCornerProj n} ≤ Ideal.span {dyadicCornerProj (n + 1)} :=
    (hn (n + 1) (Nat.le_succ n)).ge
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
  obtain ⟨k₀, X₀, rfl⟩ := DirectLimit.exists_eq_mk dyadicMatrixHom u
  let k := max (n + 1) k₀
  have hnk : n + 1 ≤ k := le_max_left _ _
  have hk₀k : k₀ ≤ k := le_max_right _ _
  have hn_le_k : n ≤ k := (Nat.le_succ n).trans hnk
  have heq_dl :
      DirectLimit.Ring.of (fun m ↦ Matrix (Fin m → Bool) (Fin m → Bool) ℚ) dyadicMatrixHom k
        (dyadicMatrixHom k₀ k hk₀k X₀ *
          dyadicMatrixHom (n + 1) k hnk (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1)) =
      DirectLimit.Ring.of (fun m ↦ Matrix (Fin m → Bool) (Fin m → Bool) ℚ) dyadicMatrixHom k
        (dyadicMatrixHom n k hn_le_k (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1)) := by
    rw [map_mul, DirectLimit.Ring.of_f hk₀k, DirectLimit.Ring.of_f hnk,
      DirectLimit.Ring.of_f hn_le_k]; exact hu
  have hmat := DirectLimit.mk_injective dyadicMatrixHom
    (DirectLimit.transition_injective dyadicMatrixHom) k heq_dl
  let idx : Fin k → Bool := fun r ↦ decide (r.val = n)
  have hmat_idx := congrFun (congrFun hmat idx) idx
  have hrhs :
      dyadicMatrixHom n k hn_le_k (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1) idx idx =
        1 := by
    have hinit : (fun r : Fin n ↦ idx (Fin.castLE hn_le_k r)) = fun _ ↦ false := by
      ext r; simp [idx, Nat.ne_of_lt r.isLt]
    simp [hinit]
  have hlhs : (dyadicMatrixHom k₀ k hk₀k X₀ *
      dyadicMatrixHom (n + 1) k hnk (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1)) idx idx =
        0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hcol : dyadicMatrixHom (n + 1) k hnk
        (Matrix.single (fun _ ↦ false) (fun _ ↦ false) 1) v idx = 0 := by
      rw [dyadicMatrixHom_apply]; split_ifs with htail
      · rw [Matrix.single_apply_of_col_ne]
        intro h2; have htrue := congrFun h2 ⟨n, Nat.lt_succ_self n⟩; simp [idx] at htrue
      · rfl
    rw [hcol, mul_zero]
  rw [hlhs, hrhs] at hmat_idx
  exact zero_ne_one hmat_idx

/-- Non-vacuity witness for `ModuleCat.IsBirkhoffClass`: on `ModuleCat ℤ`, `Set.univ` is a Birkhoff
class whereas `∅` is not a Birkhoff class. -/
theorem ModuleCat.isBirkhoffClass_univ_and_not_empty_int :
    ModuleCat.IsBirkhoffClass.{0, 0} (Set.univ : Set (ModuleCat.{0} ℤ)) ∧
      ¬ ModuleCat.IsBirkhoffClass.{0, 0} (∅ : Set (ModuleCat.{0} ℤ)) := by
  refine ⟨?_, fun h ↦ h.1 (ModuleCat.of ℤ PUnit) (ModuleCat.isZero_of_subsingleton _)⟩
  have huniv : (Set.univ : Set (ModuleCat.{0} ℤ)) =
      ModuleCat.birkhoffClassOfTwoSidedIdeal.{0, 0} (⊥ : TwoSidedIdeal ℤ) := by
    ext M
    simp only [Set.mem_univ, ModuleCat.mem_birkhoffClassOfTwoSidedIdeal_iff,
      TwoSidedIdeal.mem_bot, forall_eq, true_iff]
    exact fun m ↦ @Module.zero_smul ℤ M _ _ M.isModule m
  rw [huniv]
  exact ModuleCat.isBirkhoffClass_birkhoffClassOfTwoSidedIdeal ⊥

end DyadicMatrixWitness
