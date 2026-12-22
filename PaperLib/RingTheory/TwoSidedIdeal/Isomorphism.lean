module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import PaperLib.RingTheory.TwoSidedIdeal.Mul

/-!
# Modularity, Correspondence, Isomorphism Theorems, Noncommutative CRT, and Maximal Ideals

This module develops the lattice correspondence theory, the three ring isomorphism theorems, the
noncommutative Chinese Remainder Theorem, and the theory of maximal two-sided ideals for
`TwoSidedIdeal`, building on `Mathlib.RingTheory.TwoSidedIdeal` and
`TauCeti.RingTheory.TwoSidedIdeal.Quotient`.

## Main declarations

* `TwoSidedIdeal.sup_inf_assoc_of_le`, `TwoSidedIdeal.instIsModularLattice`: Dedekind modularity
  of the lattice of two-sided ideals of a possibly non-unital, possibly non-associative ring.
* `TwoSidedIdeal.map_comap_of_surjective`, `TwoSidedIdeal.comap_map_of_surjective`,
  `TwoSidedIdeal.correspondenceOrderIsoOfSurjective`: surjective pushforward–pullback identities
  and lattice correspondence theorems for two-sided ideals.
* `TwoSidedIdeal.quotientKerEquivRange`, `TwoSidedIdeal.quotientKerEquivOfSurjective`: the First
  Isomorphism Theorem for non-unital ring homomorphisms.
* `TwoSidedIdeal.toNonUnitalSubring`, `TwoSidedIdeal.supNonUnitalSubring`,
  `TwoSidedIdeal.quotientComapEquivSupQuotient`, `TwoSidedIdeal.quotientInfEquivSupQuotient`:
  the Second (Diamond) Isomorphism Theorem for non-unital subrings and two-sided ideals.
* `TwoSidedIdeal.quotientQuotientEquivQuotient`: the computable Third Isomorphism Theorem
  `(A ⧸ I) ⧸ (J.map (Quotient.mk I)) ≃+* A ⧸ J` for `I ≤ J`.
* `TwoSidedIdeal.sup_biInf_eq_top`, `TwoSidedIdeal.piQuotientMk`, `TwoSidedIdeal.quotientToPi`,
  `TwoSidedIdeal.quotientInfRingEquivPi`, `TwoSidedIdeal.quotientInfRingEquivProd`,
  `TwoSidedIdeal.matrixIntModSixEquivProd`: the Noncommutative Chinese Remainder Theorem over
  arbitrary unital rings and an explicit `2 × 2` integer matrix witness.
* `TwoSidedIdeal.IsMaximal`, `TwoSidedIdeal.isCompactElement_top`, `TwoSidedIdeal.instIsCoatomic`,
  `TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient`, `TwoSidedIdeal.exists_le_isMaximal`,
  `TwoSidedIdeal.exists_isMaximal`, `TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing`,
  `TwoSidedIdeal.matrix_isMaximal_iff`, `TwoSidedIdeal.isMaximal_iff_asIdeal_isMaximal`: maximal
  two-sided ideals, compactness of `⊤` and coatomicity, simple quotients, Krull existence, Morita
  matrix invariance, commutative bridge to `Ideal.IsMaximal`, and nontrivial witnesses.

## References

* Simion Breaz, Cristian Rafiliu, *Decompositions of matrices by using commutators*,
  arXiv:2209.03195 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TwoSidedIdeal

/-! ### 1. Dedekind modularity -/

section Modularity

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Dedekind's modular law for two-sided ideals: if `I ≤ K`, then `(I ⊔ J) ⊓ K = I ⊔ (J ⊓ K)`. -/
theorem sup_inf_assoc_of_le {I K : TwoSidedIdeal R} (J : TwoSidedIdeal R) (h : I ≤ K) :
    (I ⊔ J) ⊓ K = I ⊔ (J ⊓ K) := by
  refine le_antisymm (fun z hz ↦ ?_)
    (le_inf (sup_le_sup_left inf_le_left I) (sup_le h inf_le_right))
  rcases (mem_inf R).mp hz with ⟨hzIJ, hzK⟩
  rcases mem_sup.mp hzIJ with ⟨x, hxI, y, hyJ, rfl⟩
  have hyK : y ∈ K := by
    have hsub : (x + y) - x ∈ K := K.sub_mem hzK (h hxI)
    rwa [add_sub_cancel_left] at hsub
  exact mem_sup.mpr ⟨x, hxI, y, (mem_inf R).mpr ⟨hyJ, hyK⟩, rfl⟩

/-- The lattice of two-sided ideals of any possibly non-unital, possibly non-associative ring is
modular. -/
instance instIsModularLattice : IsModularLattice (TwoSidedIdeal R) where
  sup_inf_le_assoc_of_le := fun {_} J {_} h ↦ (sup_inf_assoc_of_le J h).le

end Modularity

/-! ### 2. Surjective pushforward–pullback and lattice correspondence -/

section MapComap

variable {A B F : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
variable [FunLike F A B] [NonUnitalRingHomClass F A B] (f : F)

/-- The pushforward of the bottom ideal `⊥` along a non-unital ring homomorphism `f` is `⊥`. -/
@[simp]
theorem map_bot : (⊥ : TwoSidedIdeal A).map f = ⊥ := by
  rw [eq_bot_iff, map, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [(mem_bot A).mp hx, map_zero]; exact zero_mem ⊥

/-- Pushforward of two-sided ideals along `f` preserves binary joins. -/
@[simp]
theorem map_sup (I J : TwoSidedIdeal A) : (I ⊔ J).map f = I.map f ⊔ J.map f := by
  refine le_antisymm ?_ (sup_le (map_mono f le_sup_left) (map_mono f le_sup_right))
  rw [map, span_le]
  rintro _ ⟨z, hz, rfl⟩
  rcases mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [map_add]
  exact add_mem _ (mem_sup_left (subset_span ⟨x, hx, rfl⟩))
    (mem_sup_right (subset_span ⟨y, hy, rfl⟩))

/-- Pulling back the bottom ideal `⊥` along `f` recovers `ker f`. -/
@[simp]
theorem comap_bot_eq_ker : (⊥ : TwoSidedIdeal B).comap f = ker f := by
  ext x; rw [mem_comap, mem_bot, mem_ker]

/-- Pulling back the improper ideal `⊤` along `f` yields `⊤`. -/
@[simp]
theorem comap_top : (⊤ : TwoSidedIdeal B).comap f = ⊤ := by
  ext x; simp [mem_comap]

/-- Pullback of two-sided ideals along `f` preserves binary intersections. -/
@[simp]
theorem comap_inf (I J : TwoSidedIdeal B) : (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  ext x; simp [mem_comap, mem_inf]

/-- Pushforward of `⊤` along a surjective non-unital ring homomorphism is `⊤`. -/
theorem map_top_of_surjective (hf : Function.Surjective f) :
    (⊤ : TwoSidedIdeal A).map f = ⊤ := by
  ext y; rw [mem_map_iff_of_surjective hf]
  simpa using hf y

/-- Pushing forward the pullback of a two-sided ideal along a surjective non-unital ring
homomorphism recovers the ideal. -/
theorem map_comap_of_surjective (hf : Function.Surjective f) (L : TwoSidedIdeal B) :
    (L.comap f).map f = L := by
  ext y; rw [mem_map_iff_of_surjective hf]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_comap f).mp hx
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, (mem_comap f).mpr hy, rfl⟩

/-- Pulling back the pushforward of `I` along a surjective non-unital ring homomorphism gives
`I ⊔ ker f`. -/
theorem comap_map_of_surjective (hf : Function.Surjective f) (I : TwoSidedIdeal A) :
    (I.map f).comap f = I ⊔ ker f := by
  ext x
  rw [mem_comap, mem_map_iff_of_surjective hf, mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨y, hy, x - y, (mem_ker f).mpr ?_, add_sub_cancel y x⟩
    rw [map_sub, hyx, sub_self]
  · rintro ⟨y, hy, k, hk, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [map_add, (mem_ker f).mp hk, add_zero]

/-- For a surjective non-unital ring homomorphism `f` and a two-sided ideal `I` containing
`ker f`, `(I.map f).comap f = I`. -/
theorem comap_map_eq_self_of_ker_le (hf : Function.Surjective f) {I : TwoSidedIdeal A}
    (hI : ker f ≤ I) : (I.map f).comap f = I := by
  rw [comap_map_of_surjective f hf, sup_eq_left.mpr hI]

/-- For a surjective non-unital ring homomorphism `f`, `(I.map f).comap f = I` holds if and only
if `ker f ≤ I`. -/
theorem comap_map_eq_self_iff (hf : Function.Surjective f) {I : TwoSidedIdeal A} :
    (I.map f).comap f = I ↔ ker f ≤ I := by
  rw [comap_map_of_surjective f hf, sup_eq_left]

/-- The lattice correspondence order isomorphism between two-sided ideals of `A` containing
`ker f` and two-sided ideals of `B`, for a surjective non-unital ring homomorphism `f : A → B`. -/
def correspondenceOrderIsoOfSurjective (hf : Function.Surjective f) :
    {I : TwoSidedIdeal A // ker f ≤ I} ≃o TwoSidedIdeal B where
  toFun I := I.val.map f
  invFun L := ⟨L.comap f, by
    rw [← comap_bot_eq_ker f]
    exact comap_le_comap f bot_le⟩
  left_inv I := Subtype.ext (comap_map_eq_self_of_ker_le f hf I.property)
  right_inv L := map_comap_of_surjective f hf L
  map_rel_iff' {I J} := by
    refine ⟨fun (h : I.val.map f ≤ J.val.map f) ↦ ?_, fun h ↦ map_mono f h⟩
    have h' := comap_le_comap f h
    rwa [comap_map_eq_self_of_ker_le f hf I.property, comap_map_eq_self_of_ker_le f hf J.property]
        at h'

/-- Evaluating `correspondenceOrderIsoOfSurjective f hf` at `I` pushes `I` forward along `f`. -/
@[simp, grind =]
theorem correspondenceOrderIsoOfSurjective_apply (hf : Function.Surjective f)
    (I : {I : TwoSidedIdeal A // ker f ≤ I}) :
    correspondenceOrderIsoOfSurjective f hf I = I.val.map f := by rfl

/-- Evaluating `(correspondenceOrderIsoOfSurjective f hf).symm` at `L` pulls `L` back along `f`. -/
@[simp, grind =]
theorem coe_correspondenceOrderIsoOfSurjective_symm_apply (hf : Function.Surjective f)
    (L : TwoSidedIdeal B) :
    ((correspondenceOrderIsoOfSurjective f hf).symm L : TwoSidedIdeal A) = L.comap f := by rfl

end MapComap

/-! ### 3. First, Second, and Third Isomorphism Theorems -/

section FirstIsomorphism

variable {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]

/-- Universal descent of a non-unital ring homomorphism `f : A →ₙ+* B` to `A ⧸ ker f →ₙ+* B`. -/
def kerLift (f : A →ₙ+* B) : A ⧸ ker f →ₙ+* B :=
  Quotient.lift (ker f) f fun _ hx ↦ (mem_ker f).mp hx

/-- Definitional expansion of `TwoSidedIdeal.kerLift`. -/
theorem kerLift_def (f : A →ₙ+* B) :
    kerLift f = Quotient.lift (ker f) f (fun _ hx ↦ (mem_ker f).mp hx) := by rfl

/-- Evaluating `kerLift f` on a quotient class `Quotient.mk (ker f) a` yields `f a`. -/
@[simp, grind =]
theorem kerLift_mk (f : A →ₙ+* B) (a : A) :
    kerLift f (Quotient.mk (ker f) a) = f a := by
  rw [kerLift_def, Quotient.lift_mk]

/-- The descended homomorphism `kerLift f : A ⧸ ker f →ₙ+* B` is injective. -/
theorem kerLift_injective (f : A →ₙ+* B) : Function.Injective (kerLift f) :=
  Quotient.lift_injective_of_ker_le _ le_rfl

/-- Computable First Isomorphism Theorem given an explicit right inverse to `f : A →ₙ+* B`. -/
def quotientKerEquivOfRightInverse {f : A →ₙ+* B} {g : B → A}
    (hf : Function.RightInverse g f) : A ⧸ ker f ≃+* B where
  toFun := kerLift f
  invFun b := Quotient.mk (ker f) (g b)
  left_inv := Quotient.forall.mpr fun a ↦
    kerLift_injective f (by simp [hf (f a)])
  right_inv b := by simp [hf b]
  map_mul' := map_mul _
  map_add' := map_add _

/-- Evaluating `quotientKerEquivOfRightInverse hf` on `Quotient.mk (ker f) a` yields `f a`. -/
@[simp, grind =]
theorem quotientKerEquivOfRightInverse_mk {f : A →ₙ+* B} {g : B → A}
    (hf : Function.RightInverse g f) (a : A) :
    quotientKerEquivOfRightInverse hf (Quotient.mk (ker f) a) = f a := by
  change kerLift f (Quotient.mk (ker f) a) = f a
  exact kerLift_mk f a

/-- Evaluating `(quotientKerEquivOfRightInverse hf).symm` at `b` yields
`Quotient.mk (ker f) (g b)`. -/
@[simp, grind =]
theorem quotientKerEquivOfRightInverse_symm_apply {f : A →ₙ+* B} {g : B → A}
    (hf : Function.RightInverse g f) (b : B) :
    (quotientKerEquivOfRightInverse hf).symm b = Quotient.mk (ker f) (g b) := by rfl

/-- **First Isomorphism Theorem** (surjective case): if `f : A →ₙ+* B` is surjective, then
`A ⧸ ker f ≃+* B`. -/
noncomputable def quotientKerEquivOfSurjective (f : A →ₙ+* B) (hf : Function.Surjective f) :
    A ⧸ ker f ≃+* B :=
  quotientKerEquivOfRightInverse (Classical.choose_spec hf.hasRightInverse)

/-- Evaluating `quotientKerEquivOfSurjective f hf` on `Quotient.mk (ker f) a` yields `f a`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_mk (f : A →ₙ+* B) (hf : Function.Surjective f) (a : A) :
    quotientKerEquivOfSurjective f hf (Quotient.mk (ker f) a) = f a := by
  rw [quotientKerEquivOfSurjective, quotientKerEquivOfRightInverse_mk]

/-- Evaluating `(quotientKerEquivOfSurjective f hf).symm` on `f a` yields
`Quotient.mk (ker f) a`. -/
@[simp, grind =]
theorem quotientKerEquivOfSurjective_symm_apply (f : A →ₙ+* B) (hf : Function.Surjective f)
    (a : A) :
    (quotientKerEquivOfSurjective f hf).symm (f a) = Quotient.mk (ker f) a := by
  apply (quotientKerEquivOfSurjective f hf).injective
  simp

/-- Restricting the codomain of `f` to `f.range` preserves its two-sided kernel. -/
@[simp]
theorem ker_rangeRestrict (f : A →ₙ+* B) : ker f.rangeRestrict = ker f := by
  ext a
  simp [mem_ker, Subtype.ext_iff]

/-- **First Isomorphism Theorem** for non-unital ring homomorphisms: `A ⧸ ker f` is canonically
ring-isomorphic to the non-unital image subring `f.range`. -/
noncomputable def quotientKerEquivRange (f : A →ₙ+* B) : A ⧸ ker f ≃+* f.range :=
  (quotEquivOfEq (ker_rangeRestrict f).symm).trans
    (quotientKerEquivOfSurjective f.rangeRestrict f.rangeRestrict_surjective)

/-- Evaluating `quotientKerEquivRange f` on `Quotient.mk (ker f) a` yields `f.rangeRestrict a`. -/
@[simp, grind =]
theorem quotientKerEquivRange_mk (f : A →ₙ+* B) (a : A) :
    quotientKerEquivRange f (Quotient.mk (ker f) a) = f.rangeRestrict a  := by
  simp [quotientKerEquivRange]

/-- Coercion to `B` of `quotientKerEquivRange f` evaluated on `Quotient.mk (ker f) a`. -/
@[grind =]
theorem coe_quotientKerEquivRange_mk (f : A →ₙ+* B) (a : A) :
    (quotientKerEquivRange f (Quotient.mk (ker f) a) : B) = f a := by simp

end FirstIsomorphism

section SecondIsomorphism

variable {A : Type*}

section NonUnitalNonAssocRing

variable [NonUnitalNonAssocRing A]

/-- View a two-sided ideal `I` of `A` as a `NonUnitalSubring A`. -/
def toNonUnitalSubring (I : TwoSidedIdeal A) : NonUnitalSubring A where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  neg_mem' := I.neg_mem
  mul_mem' hx _ := I.mul_mem_right _ _ hx

/-- Membership in `I.toNonUnitalSubring` coincides with membership in `I`. -/
@[simp, grind =]
theorem mem_toNonUnitalSubring {I : TwoSidedIdeal A} {x : A} :
    x ∈ I.toNonUnitalSubring ↔ x ∈ I := by rfl

/-- The underlying carrier set of `I.toNonUnitalSubring` is `(I : Set A)`. -/
@[simp]
theorem coe_toNonUnitalSubring (I : TwoSidedIdeal A) :
    (I.toNonUnitalSubring : Set A) = I := by rfl

/-- The sum `S + J = {s + j | s ∈ S, j ∈ J}` of a non-unital subring `S` and a two-sided ideal `J`
is a `NonUnitalSubring A`. -/
def supNonUnitalSubring (S : NonUnitalSubring A) (J : TwoSidedIdeal A) : NonUnitalSubring A where
  carrier := {x | ∃ s ∈ S, ∃ j ∈ J, s + j = x}
  zero_mem' := ⟨0, S.zero_mem, 0, J.zero_mem, add_zero 0⟩
  add_mem' := by
    rintro _ _ ⟨s₁, hs₁, j₁, hj₁, rfl⟩ ⟨s₂, hs₂, j₂, hj₂, rfl⟩
    exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, j₁ + j₂, J.add_mem hj₁ hj₂,
      (add_add_add_comm s₁ j₁ s₂ j₂).symm⟩
  neg_mem' := by
    rintro _ ⟨s, hs, j, hj, rfl⟩
    refine ⟨-s, S.neg_mem hs, -j, J.neg_mem hj, ?_⟩
    abel
  mul_mem' := by
    rintro _ _ ⟨s₁, hs₁, j₁, hj₁, rfl⟩ ⟨s₂, hs₂, j₂, hj₂, rfl⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₁ * j₂ + (j₁ * s₂ + j₁ * j₂),
      J.add_mem (J.mul_mem_left s₁ j₂ hj₂)
        (J.add_mem (J.mul_mem_right j₁ s₂ hj₁) (J.mul_mem_left j₁ j₂ hj₂)), ?_⟩
    rw [add_mul, mul_add, mul_add, add_assoc]

/-- Definitional underlying set of `TwoSidedIdeal.supNonUnitalSubring`. -/
theorem supNonUnitalSubring_def (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    (supNonUnitalSubring S J : Set A) = {x | ∃ s ∈ S, ∃ j ∈ J, s + j = x} := by rfl

/-- Membership characterization for `supNonUnitalSubring S J`. -/
@[simp, grind =]
theorem mem_supNonUnitalSubring {S : NonUnitalSubring A} {J : TwoSidedIdeal A} {x : A} :
    x ∈ supNonUnitalSubring S J ↔ ∃ s ∈ S, ∃ j ∈ J, s + j = x := by rfl

/-- The non-unital subring `S` is contained in `supNonUnitalSubring S J`. -/
theorem le_supNonUnitalSubring (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    S ≤ supNonUnitalSubring S J := fun s hs ↦
  ⟨s, hs, 0, J.zero_mem, add_zero s⟩

/-- The underlying set of the two-sided ideal `J` is contained in `supNonUnitalSubring S J`. -/
theorem ideal_subset_supNonUnitalSubring (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    (J : Set A) ⊆ supNonUnitalSubring S J := fun j hj ↦
  ⟨0, S.zero_mem, j, hj, zero_add j⟩

/-- The subring sum `I.toNonUnitalSubring + J` of two two-sided ideals equals
`(I ⊔ J).toNonUnitalSubring`. -/
@[simp]
theorem supNonUnitalSubring_toNonUnitalSubring (I J : TwoSidedIdeal A) :
    supNonUnitalSubring I.toNonUnitalSubring J = (I ⊔ J).toNonUnitalSubring := by
  ext x; simp [mem_supNonUnitalSubring, mem_sup]

end NonUnitalNonAssocRing

section NonUnitalRing

variable [NonUnitalRing A]

private def diamondHom (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    S →ₙ+* (supNonUnitalSubring S J) ⧸
      J.comap (NonUnitalSubringClass.subtype (supNonUnitalSubring S J)) :=
  (Quotient.mk _).comp (NonUnitalSubring.inclusion (le_supNonUnitalSubring S J))

private lemma diamondHom_surjective (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    Function.Surjective (diamondHom S J) := by
  refine Quotient.forall.mpr ?_
  rintro ⟨x, s, hs, j, hj, rfl⟩
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [diamondHom, NonUnitalRingHom.comp_apply, Quotient.eq, mem_comap]
  have hsub :
      (NonUnitalSubringClass.subtype (supNonUnitalSubring S J))
        (NonUnitalSubring.inclusion (le_supNonUnitalSubring S J) ⟨s, hs⟩ -
          ⟨s + j, s, hs, j, hj, rfl⟩) = -j := by
    change s - (s + j) = -j
    abel
  rw [hsub]
  exact J.neg_mem hj

private lemma ker_diamondHom (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    ker (diamondHom S J) = J.comap (NonUnitalSubringClass.subtype S) := by
  ext s
  rw [mem_ker, diamondHom, NonUnitalRingHom.comp_apply, Quotient.eq_zero_iff_mem,
    mem_comap, mem_comap]
  rfl

/-- **Second (Diamond) Isomorphism Theorem** for two-sided ideals: for a non-unital subring `S`
and a two-sided ideal `J` of an associative ring `A`, `S ⧸ (S ∩ J)` is canonically isomorphic to
`(S + J) ⧸ ((S + J) ∩ J)`. -/
noncomputable def quotientComapEquivSupQuotient (S : NonUnitalSubring A) (J : TwoSidedIdeal A) :
    S ⧸ J.comap (NonUnitalSubringClass.subtype S) ≃+*
      (supNonUnitalSubring S J) ⧸
        J.comap (NonUnitalSubringClass.subtype (supNonUnitalSubring S J)) :=
  (quotEquivOfEq (ker_diamondHom S J).symm).trans
    (quotientKerEquivOfSurjective (diamondHom S J) (diamondHom_surjective S J))

/-- Evaluating `quotientComapEquivSupQuotient S J` on the coset of `s : S` sends it to the coset
of `s` in `supNonUnitalSubring S J`. -/
@[simp, grind =]
theorem quotientComapEquivSupQuotient_mk (S : NonUnitalSubring A) (J : TwoSidedIdeal A) (s : S) :
    quotientComapEquivSupQuotient S J
      (Quotient.mk (J.comap (NonUnitalSubringClass.subtype S)) s) =
      Quotient.mk (J.comap (NonUnitalSubringClass.subtype (supNonUnitalSubring S J)))
        (NonUnitalSubring.inclusion (le_supNonUnitalSubring S J) s) := by
  rw [quotientComapEquivSupQuotient, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientKerEquivOfSurjective_mk, diamondHom, NonUnitalRingHom.comp_apply]

private def subringQuotientCongr {S T : NonUnitalSubring A} (h : S = T) (J : TwoSidedIdeal A) :
    S ⧸ J.comap (NonUnitalSubringClass.subtype S) ≃+*
      T ⧸ J.comap (NonUnitalSubringClass.subtype T) :=
  h ▸ RingEquiv.refl _

private lemma subringQuotientCongr_mk {S T : NonUnitalSubring A} (h : S = T)
    (J : TwoSidedIdeal A) (s : S) :
    subringQuotientCongr h J (Quotient.mk (J.comap (NonUnitalSubringClass.subtype S)) s) =
      Quotient.mk (J.comap (NonUnitalSubringClass.subtype T)) ⟨s.val, h ▸ s.property⟩ := by
  subst h
  rfl

/-- **Second Isomorphism Theorem** specialized to two two-sided ideals `I` and `J` of `A`:
`I ⧸ (I ∩ J) ≃+* (I ⊔ J) ⧸ ((I ⊔ J) ∩ J)`. -/
noncomputable def quotientInfEquivSupQuotient (I J : TwoSidedIdeal A) :
    I.toNonUnitalSubring ⧸ J.comap (NonUnitalSubringClass.subtype I.toNonUnitalSubring) ≃+*
      (I ⊔ J).toNonUnitalSubring ⧸
        J.comap (NonUnitalSubringClass.subtype (I ⊔ J).toNonUnitalSubring) :=
  (quotientComapEquivSupQuotient I.toNonUnitalSubring J).trans
    (subringQuotientCongr (supNonUnitalSubring_toNonUnitalSubring I J) J)

/-- Evaluating `quotientInfEquivSupQuotient I J` on the coset of `x : I.toNonUnitalSubring` sends
it to the coset of `x` in `(I ⊔ J).toNonUnitalSubring`. -/
@[simp, grind =]
theorem quotientInfEquivSupQuotient_mk (I J : TwoSidedIdeal A) (x : I.toNonUnitalSubring) :
    quotientInfEquivSupQuotient I J
      (Quotient.mk (J.comap (NonUnitalSubringClass.subtype I.toNonUnitalSubring)) x) =
      Quotient.mk (J.comap (NonUnitalSubringClass.subtype (I ⊔ J).toNonUnitalSubring))
        ⟨x.val, mem_toNonUnitalSubring.mpr (mem_sup_left
            (mem_toNonUnitalSubring.mp x.property))⟩ := by
  rw [quotientInfEquivSupQuotient, RingEquiv.trans_apply, quotientComapEquivSupQuotient_mk,
    subringQuotientCongr_mk]
  rfl

end NonUnitalRing

end SecondIsomorphism

section ThirdIsomorphism

variable {A : Type*} [NonUnitalRing A]

/-- **Third Isomorphism Theorem** for two-sided ideals (computable): for `I ≤ J`, the iterated
quotient `(A ⧸ I) ⧸ (J.map (Quotient.mk I))` is canonically ring-isomorphic to `A ⧸ J`. -/
def quotientQuotientEquivQuotient {I J : TwoSidedIdeal A} (h : I ≤ J) :
    (A ⧸ I) ⧸ (J.map (Quotient.mk I)) ≃+* A ⧸ J :=
  RingEquiv.ofNonUnitalRingHom
    (Quotient.lift (J.map (Quotient.mk I)) (Quotient.factor h) fun z hz ↦ by
      rw [mem_map_iff_of_surjective (Quotient.mk_surjective I)] at hz
      rcases hz with ⟨a, ha, rfl⟩
      rw [Quotient.factor_mk, Quotient.eq_zero_iff_mem]
      exact ha)
    (Quotient.lift J ((Quotient.mk (J.map (Quotient.mk I))).comp (Quotient.mk I)) fun a ha ↦ by
      rw [NonUnitalRingHom.comp_apply, Quotient.eq_zero_iff_mem]
      exact subset_span ⟨a, ha, rfl⟩)
    (by ext a; simp)
    (by ext a; simp)

/-- Evaluating `quotientQuotientEquivQuotient h` on an iterated coset of `a` yields
`Quotient.mk J a`. -/
@[simp, grind =]
theorem quotientQuotientEquivQuotient_mk_mk {I J : TwoSidedIdeal A} (h : I ≤ J) (a : A) :
    quotientQuotientEquivQuotient h
      (Quotient.mk (J.map (Quotient.mk I)) (Quotient.mk I a)) = Quotient.mk J a  := by
  simp [quotientQuotientEquivQuotient]

/-- Evaluating `(quotientQuotientEquivQuotient h).symm` on `Quotient.mk J a` yields the iterated
coset of `a`. -/
@[simp, grind =]
theorem quotientQuotientEquivQuotient_symm_mk {I J : TwoSidedIdeal A} (h : I ≤ J) (a : A) :
    (quotientQuotientEquivQuotient h).symm (Quotient.mk J a) =
      Quotient.mk (J.map (Quotient.mk I)) (Quotient.mk I a)  := by
  simp [quotientQuotientEquivQuotient]

end ThirdIsomorphism

/-! ### 4. Noncommutative Chinese Remainder Theorem -/

section NoncommutativeCRT

variable {R : Type*} [Ring R]

/-- If a two-sided ideal `I` of a unital (not necessarily commutative) ring `R` is comaximal with
every ideal `J j` in a finite family (`j ∈ s`), then `I` is comaximal with `⨅ j ∈ s, J j`. -/
theorem sup_biInf_eq_top {ι : Type*} {s : Finset ι} {I : TwoSidedIdeal R}
    {J : ι → TwoSidedIdeal R} (h : ∀ j ∈ s, I ⊔ J j = ⊤) :
    I ⊔ (⨅ j ∈ s, J j) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s _ ih =>
    rw [Finset.iInf_insert]
    exact sup_inf_eq_top (h j₀ (Finset.mem_insert_self j₀ s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The canonical unital ring homomorphism `R →+* ∀ i, R ⧸ I i` sending `x` to
`fun i ↦ Quotient.mk (I i) x`. -/
def piQuotientMk {ι : Type*} (I : ι → TwoSidedIdeal R) : R →+* ∀ i, R ⧸ I i :=
  RingHom.pi fun i ↦ Quotient.mkRingHom (I i)

/-- Coordinate evaluation of `piQuotientMk I x` at index `i`. -/
@[simp, grind =]
theorem piQuotientMk_apply {ι : Type*} (I : ι → TwoSidedIdeal R) (x : R) (i : ι) :
    piQuotientMk I x i = Quotient.mk (I i) x := by
  simp [piQuotientMk]

/-- Explicit expansion of `TwoSidedIdeal.piQuotientMk`. -/
theorem piQuotientMk_def {ι : Type*} (I : ι → TwoSidedIdeal R) (x : R) :
    piQuotientMk I x = fun i ↦ Quotient.mk (I i) x :=
  funext (piQuotientMk_apply I x)

/-- The two-sided kernel of `piQuotientMk I` is the intersection `⨅ i, I i`. -/
@[simp, grind =]
theorem ker_piQuotientMk {ι : Type*} (I : ι → TwoSidedIdeal R) :
    ker (piQuotientMk I) = ⨅ i, I i := by
  ext x
  simp [mem_ker, funext_iff, mem_iInf]

private def quotientToPiNonUnital {ι : Type*} (I : ι → TwoSidedIdeal R) :
    R ⧸ (⨅ i, I i) →ₙ+* ∀ i, R ⧸ I i :=
  Quotient.lift (⨅ i, I i) (NonUnitalRingHom.pi fun i ↦ Quotient.mk (I i)) fun a ha ↦ by
    ext i
    exact Quotient.eq_zero_iff_mem.mpr ((mem_iInf R).mp ha i)

/-- The canonical unital ring homomorphism `R ⧸ (⨅ i, I i) →+* ∀ i, R ⧸ I i` sending `x + ⨅ i, I i`
to `fun i ↦ x + I i`. -/
def quotientToPi {ι : Type*} (I : ι → TwoSidedIdeal R) :
    R ⧸ (⨅ i, I i) →+* ∀ i, R ⧸ I i where
  toFun := quotientToPiNonUnital I
  map_one' := by
    rw [← Quotient.mk_one (⨅ i, I i), quotientToPiNonUnital, Quotient.lift_mk]
    ext i
    exact Quotient.mk_one (I i)
  map_mul' := map_mul (quotientToPiNonUnital I)
  map_zero' := map_zero (quotientToPiNonUnital I)
  map_add' := map_add (quotientToPiNonUnital I)

/-- Evaluation of `TwoSidedIdeal.quotientToPi` on `Quotient.mk (⨅ i, I i) x`. -/
@[grind =]
theorem quotientToPi_mk {ι : Type*} (I : ι → TwoSidedIdeal R) (x : R) :
    quotientToPi I (Quotient.mk (⨅ i, I i) x) = fun i ↦ Quotient.mk (I i) x := by
  change quotientToPiNonUnital I (Quotient.mk (⨅ i, I i) x) = fun i ↦ Quotient.mk (I i) x
  rw [quotientToPiNonUnital, Quotient.lift_mk]
  rfl

/-- Coordinate evaluation of `TwoSidedIdeal.quotientToPi I (Quotient.mk (⨅ i, I i) x)` at `i`. -/
@[simp, grind =]
theorem quotientToPi_mk_apply {ι : Type*} (I : ι → TwoSidedIdeal R) (x : R) (i : ι) :
    quotientToPi I (Quotient.mk (⨅ i, I i) x) i = Quotient.mk (I i) x := by
  rw [quotientToPi_mk]

/-- The canonical product homomorphism `quotientToPi I` is injective. -/
theorem quotientToPi_injective {ι : Type*} (I : ι → TwoSidedIdeal R) :
    Function.Injective (quotientToPi I) := by
  rw [injective_iff_map_eq_zero]
  refine Quotient.forall.mpr fun a ha ↦ ?_
  rw [Quotient.eq_zero_iff_mem, mem_iInf R]
  intro i
  have hai := congr_fun ha i
  rw [quotientToPi_mk_apply, Pi.zero_apply] at hai
  exact Quotient.eq_zero_iff_mem.mp hai

/-- Over an arbitrary unital ring `R`, `quotientToPi I` is bijective whenever `ι` is finite and the
two-sided ideals `I i` are pairwise comaximal (`I i ⊔ I j = ⊤` for `i ≠ j`). -/
theorem quotientToPi_bijective {ι : Type*} [Finite ι] (I : ι → TwoSidedIdeal R)
    (hI : Pairwise fun i j ↦ I i ⊔ I j = ⊤) :
    Function.Bijective (quotientToPi I) := by
  refine ⟨quotientToPi_injective I, fun y ↦ ?_⟩
  classical
  cases nonempty_fintype ι
  choose r hr using fun i ↦ Quotient.mk_surjective (I i) (y i)
  have hex : ∀ i : ι, ∃ e : R, Quotient.mk (I i) e = 1 ∧
      ∀ j : ι, j ≠ i → Quotient.mk (I j) e = 0 := by
    intro i
    have hsup : I i ⊔ (⨅ j ∈ Finset.univ.erase i, I j) = ⊤ :=
      sup_biInf_eq_top fun j hj ↦ hI (Finset.ne_of_mem_erase hj).symm
    have h1 : (1 : R) ∈ I i ⊔ (⨅ j ∈ Finset.univ.erase i, I j) := hsup ▸ mem_top R
    rcases mem_sup.mp h1 with ⟨a, ha, e, he, hae⟩
    refine ⟨e, ?_, fun j hj ↦ ?_⟩
    · rw [← sub_eq_zero, ← Quotient.mk_one (I i), ← map_sub,
        Quotient.eq_zero_iff_mem]
      have he1 : e - 1 = -a := by
        have h' : e = 1 - a := eq_sub_iff_add_eq'.mpr hae
        rw [h']
        abel
      rw [he1]
      exact (I i).neg_mem ha
    · rw [Quotient.eq_zero_iff_mem]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hle : (⨅ k ∈ Finset.univ.erase i, I k) ≤ I j := biInf_le I hj_mem
      exact hle he
  choose e he using hex
  refine ⟨Quotient.mk (⨅ i, I i) (∑ j : ι, r j * e j), ?_⟩
  ext i
  rw [quotientToPi_mk_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_mul, (he i).1, mul_one, hr i]
  · intro j _ hj
    rw [map_mul, (he j).2 i hj.symm, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Over an arbitrary unital ring `R`, `piQuotientMk I : R →+* ∀ i, R ⧸ I i` is surjective whenever
`ι` is finite and the two-sided ideals `I i` are pairwise comaximal. -/
theorem piQuotientMk_surjective {ι : Type*} [Finite ι] (I : ι → TwoSidedIdeal R)
    (hI : Pairwise fun i j ↦ I i ⊔ I j = ⊤) :
    Function.Surjective (piQuotientMk I) := by
  intro y
  obtain ⟨z, rfl⟩ := (quotientToPi_bijective I hI).2 y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective (⨅ i, I i) z
  exact ⟨x, (piQuotientMk_def I x).trans (quotientToPi_mk I x).symm⟩

/-- **Noncommutative Chinese Remainder Theorem**: for any finite family of pairwise comaximal
two-sided ideals `I : ι → TwoSidedIdeal R` of a unital ring `R`, `R ⧸ (⨅ i, I i)` is canonically
ring-isomorphic to `∀ i, R ⧸ I i`. -/
noncomputable def quotientInfRingEquivPi {ι : Type*} [Finite ι] (I : ι → TwoSidedIdeal R)
    (hI : Pairwise fun i j ↦ I i ⊔ I j = ⊤) :
    R ⧸ (⨅ i, I i) ≃+* ∀ i, R ⧸ I i :=
  { Equiv.ofBijective (quotientToPi I) (quotientToPi_bijective I hI), quotientToPi I with }

/-- Evaluation of `quotientInfRingEquivPi I hI` on `Quotient.mk (⨅ i, I i) x`. -/
@[grind =]
theorem quotientInfRingEquivPi_mk {ι : Type*} [Finite ι] (I : ι → TwoSidedIdeal R)
    (hI : Pairwise fun i j ↦ I i ⊔ I j = ⊤) (x : R) :
    quotientInfRingEquivPi I hI (Quotient.mk (⨅ i, I i) x) = fun i ↦ Quotient.mk (I i) x :=
  quotientToPi_mk I x

/-- Coordinate evaluation of `quotientInfRingEquivPi I hI (Quotient.mk (⨅ i, I i) x)` at `i`. -/
@[simp, grind =]
theorem quotientInfRingEquivPi_mk_apply {ι : Type*} [Finite ι] (I : ι → TwoSidedIdeal R)
    (hI : Pairwise fun i j ↦ I i ⊔ I j = ⊤) (x : R) (i : ι) :
    quotientInfRingEquivPi I hI (Quotient.mk (⨅ i, I i) x) i = Quotient.mk (I i) x :=
  quotientToPi_mk_apply I x i

private def boolFam (I J : TwoSidedIdeal R) : Bool → TwoSidedIdeal R := fun b ↦ cond b J I

private lemma boolFam_inf (I J : TwoSidedIdeal R) : I ⊓ J = ⨅ b : Bool, boolFam I J b := by
  ext x; simp [boolFam, mem_inf, mem_iInf, Bool.forall_bool]

private lemma boolFam_pairwise {I J : TwoSidedIdeal R} (h : I ⊔ J = ⊤) :
    Pairwise fun b₁ b₂ : Bool ↦ boolFam I J b₁ ⊔ boolFam I J b₂ = ⊤ := by
  intro b₁ b₂ hne
  cases b₁ <;> cases b₂
  · exact False.elim (hne rfl)
  · exact h
  · simpa [boolFam, sup_comm] using h
  · exact False.elim (hne rfl)

/-- Binary **Noncommutative Chinese Remainder Theorem**: if `I ⊔ J = ⊤` in a unital ring `R`, then
`R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J)`. -/
noncomputable def quotientInfRingEquivProd {I J : TwoSidedIdeal R} (h : I ⊔ J = ⊤) :
    R ⧸ (I ⊓ J) ≃+* (R ⧸ I) × (R ⧸ J) :=
  (quotEquivOfEq (boolFam_inf I J)).trans <|
    (quotientInfRingEquivPi (boolFam I J) (boolFam_pairwise h)).trans
      { toFun := fun f ↦ (f false, f true)
        invFun := fun p b ↦ Bool.rec p.1 p.2 b
        left_inv := fun f ↦ by ext b; cases b <;> rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }

/-- Evaluation of `quotientInfRingEquivProd h` on `Quotient.mk (I ⊓ J) x`. -/
@[simp, grind =]
theorem quotientInfRingEquivProd_mk {I J : TwoSidedIdeal R} (h : I ⊔ J = ⊤) (x : R) :
    quotientInfRingEquivProd h (Quotient.mk (I ⊓ J) x) =
      (Quotient.mk I x, Quotient.mk J x) := by
  rw [quotientInfRingEquivProd, RingEquiv.trans_apply, quotEquivOfEq_mk, RingEquiv.trans_apply]
  exact Prod.ext
    (quotientInfRingEquivPi_mk_apply (boolFam I J) (boolFam_pairwise h) x false)
    (quotientInfRingEquivPi_mk_apply (boolFam I J) (boolFam_pairwise h) x true)

/-- Comaximality of `M₂(2ℤ)` and `M₂(3ℤ)` in the noncommutative ring `M₂(ℤ)`. -/
theorem matrixIntSpanTwo_sup_spanThree_eq_top :
    (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) ⊔
      (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2) = ⊤ := by
  rw [← one_mem_iff, mem_sup]
  refine ⟨Matrix.diagonal (fun _ ↦ (-2 : ℤ)), ?_, Matrix.diagonal (fun _ ↦ (3 : ℤ)), ?_, ?_⟩
  · rw [mem_matrix]; intro i j; by_cases hij : i = j; · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  · rw [mem_matrix]; intro i j; by_cases hij : i = j; · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  · ext i j; by_cases hij : i = j; · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Identification of the intersection `M₂(2ℤ) ⊓ M₂(3ℤ)` with `M₂(6ℤ)` in `M₂(ℤ)`. -/
theorem matrixIntSpanTwo_inf_spanThree_eq_spanSix :
    (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) ⊓
      (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2) =
      (Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2) := by
  ext M
  simp only [mem_inf, mem_matrix, Ideal.mem_toTwoSided, Ideal.mem_span_singleton]
  refine ⟨fun ⟨h2, h3⟩ i j ↦ ?_, fun h6 ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := h2 i j; obtain ⟨b, hb⟩ := h3 i j; exact ⟨a - b, by omega⟩
  · obtain ⟨c, hc⟩ := h6 i j; exact ⟨3 * c, by omega⟩
  · obtain ⟨c, hc⟩ := h6 i j; exact ⟨2 * c, by omega⟩

/-- Noncommutative Chinese Remainder Theorem witness on `M₂(ℤ)`:
`M₂(ℤ) ⧸ M₂(6ℤ) ≃+* (M₂(ℤ) ⧸ M₂(2ℤ)) × (M₂(ℤ) ⧸ M₂(3ℤ))`. -/
noncomputable def matrixIntModSixEquivProd :
    Matrix (Fin 2) (Fin 2) ℤ ⧸ (Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2) ≃+*
      (Matrix (Fin 2) (Fin 2) ℤ ⧸ (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)) ×
        (Matrix (Fin 2) (Fin 2) ℤ ⧸ (Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2)) :=
  (quotEquivOfEq matrixIntSpanTwo_inf_spanThree_eq_spanSix.symm).trans
    (quotientInfRingEquivProd matrixIntSpanTwo_sup_spanThree_eq_top)

/-- Evaluation of `matrixIntModSixEquivProd` on the coset of `M` modulo `M₂(6ℤ)`. -/
@[simp, grind =]
theorem matrixIntModSixEquivProd_mk (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixIntModSixEquivProd
      (Quotient.mk ((Ideal.span {(6 : ℤ)}).toTwoSided.matrix (Fin 2)) M) =
      (Quotient.mk ((Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)) M,
        Quotient.mk ((Ideal.span {(3 : ℤ)}).toTwoSided.matrix (Fin 2)) M)  := by
  simp [matrixIntModSixEquivProd]

end NoncommutativeCRT

/-! ### 5. Maximal two-sided ideals and simple quotients -/

section Maximal

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A two-sided ideal `M` of `R` is maximal if `M` is a coatom in `TwoSidedIdeal R`, i.e., `M ≠ ⊤`
and every two-sided ideal strictly containing `M` equals `⊤`. -/
class IsMaximal (M : TwoSidedIdeal R) : Prop where
  /-- A maximal two-sided ideal is a coatom in the lattice of two-sided ideals. -/
  out : IsCoatom M

/-- Definitional characterization of `TwoSidedIdeal.IsMaximal` via `IsCoatom`. -/
theorem isMaximal_def {M : TwoSidedIdeal R} : M.IsMaximal ↔ IsCoatom M :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Characterization of `TwoSidedIdeal.IsMaximal` via `IsCoatom`. -/
@[grind =]
theorem isMaximal_iff {M : TwoSidedIdeal R} : M.IsMaximal ↔ IsCoatom M :=
  isMaximal_def

/-- A maximal two-sided ideal is a coatom in `TwoSidedIdeal R`. -/
theorem IsMaximal.isCoatom {M : TwoSidedIdeal R} (h : M.IsMaximal) : IsCoatom M := h.out

/-- Every maximal two-sided ideal is proper (`M ≠ ⊤`). -/
theorem IsMaximal.ne_top {M : TwoSidedIdeal R} (h : M.IsMaximal) : M ≠ ⊤ := h.out.1

/-- A maximal two-sided ideal is strictly below `⊤`. -/
theorem IsMaximal.lt_top {M : TwoSidedIdeal R} (h : M.IsMaximal) : M < ⊤ :=
  h.ne_top.lt_top

/-- If `M` is maximal and `J ≠ ⊤` satisfies `M ≤ J`, then `M = J`. -/
theorem IsMaximal.eq_of_le {M J : TwoSidedIdeal R} (hM : M.IsMaximal) (hJ : J ≠ ⊤)
    (hMJ : M ≤ J) : M = J :=
  eq_iff_le_not_lt.mpr ⟨hMJ, fun hlt ↦ hJ (hM.out.2 J hlt)⟩

/-- For a maximal two-sided ideal `M` and a proper two-sided ideal `J ≠ ⊤`, `M = J ↔ M ≤ J`. -/
theorem IsMaximal.eq_iff_le {M J : TwoSidedIdeal R} (hM : M.IsMaximal) (hJ : J ≠ ⊤) :
    M = J ↔ M ≤ J :=
  ⟨le_of_eq, hM.eq_of_le hJ⟩

/-- Distinct maximal two-sided ideals are comaximal (`M ⊔ M' = ⊤`). -/
theorem IsMaximal.coprime_of_ne {M M' : TwoSidedIdeal R} (hM : M.IsMaximal)
    (hM' : M'.IsMaximal) (hne : M ≠ M') : M ⊔ M' = ⊤ := by
  contrapose! hne with h
  exact hM.eq_of_le hM'.ne_top (le_sup_left.trans_eq (hM'.eq_of_le h le_sup_right).symm)

/-- The improper two-sided ideal `⊤` is not maximal. -/
@[simp]
theorem not_isMaximal_top : ¬ (⊤ : TwoSidedIdeal R).IsMaximal :=
  fun h ↦ h.ne_top rfl

end NonUnitalNonAssocRing

section NonUnitalRing

variable {A : Type*} [NonUnitalRing A]

/-- Over an associative (possibly non-unital) ring `A`, a two-sided ideal `M` is maximal if and
only if the quotient ring `A ⧸ M` is a simple ring. -/
theorem isMaximal_iff_isSimpleRing_quotient {M : TwoSidedIdeal A} :
    M.IsMaximal ↔ IsSimpleRing (A ⧸ M) := by
  rw [isMaximal_def]
  refine ⟨fun hM ↦ ?_, fun hS ↦ ?_⟩
  · have : Nontrivial (A ⧸ M) := Quotient.nontrivial_iff.mpr hM.1
    refine IsSimpleRing.of_eq_bot_or_eq_top fun L ↦ ?_
    rcases eq_or_lt_of_le (show M ≤ L.comap (Quotient.mk M) from
        Quotient.comapMkRelIso_apply M L ▸ (Quotient.comapMkRelIso M L).property) with
      hEq | hLt
    · left
      rw [← map_comap_of_surjective (Quotient.mk M) (Quotient.mk_surjective M) L, ← hEq,
        eq_bot_iff, map, span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_bot (A ⧸ M)).mpr (Quotient.eq_zero_iff_mem.mpr ha)
    · right
      rw [← map_comap_of_surjective (Quotient.mk M) (Quotient.mk_surjective M) L, hM.2 _ hLt]
      exact map_top_of_surjective (Quotient.mk M) (Quotient.mk_surjective M)
  · refine ⟨Quotient.nontrivial_iff.mp inferInstance, fun J hMJ ↦ ?_⟩
    have hself := comap_map_eq_self_of_ker_le (Quotient.mk M) (Quotient.mk_surjective M)
      ((Quotient.ker_mk M).trans_le hMJ.le)
    rcases eq_bot_or_eq_top (J.map (Quotient.mk M)) with hbot | htop
    · exact False.elim (hMJ.ne' <| by rw [← hself, hbot, comap_bot_eq_ker, Quotient.ker_mk])
    · rw [← hself, htop, comap_top]

namespace Quotient

/-- The quotient of an associative ring by a maximal two-sided ideal is a simple ring. -/
instance instIsSimpleRing (M : TwoSidedIdeal A) [hM : M.IsMaximal] :
    IsSimpleRing (A ⧸ M) :=
  isMaximal_iff_isSimpleRing_quotient.mp hM

end Quotient

end NonUnitalRing

section Ring

variable {R : Type*} [Ring R]

/-- The top two-sided ideal `⊤ : TwoSidedIdeal R` is a compact element of the complete lattice
`TwoSidedIdeal R`. -/
theorem isCompactElement_top : IsCompactElement (⊤ : TwoSidedIdeal R) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro s ⟨J₀, hJ₀⟩ hdir htop
  let U : TwoSidedIdeal R := mk' (⋃ J ∈ s, (J : Set R))
    (Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, J₀.zero_mem⟩)
    (fun {x y} hx hy ↦ by
      obtain ⟨J₁, hJ₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨J₂, hJ₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨K, hKs, h1K, h2K⟩ := hdir J₁ hJ₁ J₂ hJ₂
      exact Set.mem_iUnion₂.mpr ⟨K, hKs, K.add_mem (h1K hx₁) (h2K hy₂)⟩)
    (fun hx ↦ let ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨J, hJ, J.neg_mem hxJ⟩)
    (fun {r x} hx ↦ let ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_mem_left r x hxJ⟩)
    (fun {x r} hx ↦ let ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_mem_right x r hxJ⟩)
  have hsU : sSup s ≤ U := sSup_le fun J hJ x hx ↦
    (mem_mk' _ _ _ _ _ _ x).mpr (Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩)
  obtain ⟨J, hJ, h1J⟩ := Set.mem_iUnion₂.mp ((mem_mk' _ _ _ _ _ _ 1).mp (hsU (htop (mem_top R))))
  exact ⟨J, hJ, top_le_iff.mpr (J.one_mem_iff.mp h1J)⟩

/-- The complete lattice `TwoSidedIdeal R` of a unital ring is coatomic. -/
instance instIsCoatomic : IsCoatomic (TwoSidedIdeal R) :=
  CompleteLattice.coatomic_of_top_compact isCompactElement_top

/-- **Krull's theorem for two-sided ideals**: every proper two-sided ideal `I ≠ ⊤` of a unital
ring `R` is contained in a maximal two-sided ideal `M`. -/
theorem exists_le_isMaximal {I : TwoSidedIdeal R} (hI : I ≠ ⊤) :
    ∃ M : TwoSidedIdeal R, M.IsMaximal ∧ I ≤ M :=
  let ⟨M, hM, hIM⟩ := (eq_top_or_exists_le_coatom I).resolve_left hI
  ⟨M, ⟨hM⟩, hIM⟩

variable (R) in
/-- **Krull's theorem**: every nontrivial unital ring possesses a maximal two-sided ideal. -/
theorem exists_isMaximal [Nontrivial R] : ∃ M : TwoSidedIdeal R, M.IsMaximal :=
  let ⟨M, hM, _⟩ := exists_le_isMaximal (I := (⊥ : TwoSidedIdeal R)) bot_ne_top
  ⟨M, hM⟩

/-- A unital ring `R` is simple if and only if `(⊥ : TwoSidedIdeal R)` is a maximal two-sided
ideal. -/
theorem isMaximal_bot_iff_isSimpleRing :
    (⊥ : TwoSidedIdeal R).IsMaximal ↔ IsSimpleRing R := by
  rw [isMaximal_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨bot_ne_top, fun J hJ ↦ (eq_bot_or_eq_top J).resolve_left hJ.ne'⟩⟩
  have : Nontrivial R := by
    by_contra htriv; rw [not_nontrivial_iff_subsingleton] at htriv
    exact h.1 (eq_top_iff.mpr fun x _ ↦ (mem_bot R).mpr (Subsingleton.elim x 0))
  exact IsSimpleRing.of_eq_bot_or_eq_top fun J ↦
    (eq_or_lt_of_le (bot_le : ⊥ ≤ J)).imp Eq.symm (h.2 J)

/-- For a nonempty finite index type `n`, `I.matrix n` is maximal in `Matrix n n R` if and only if
`I` is maximal in `R`. -/
theorem matrix_isMaximal_iff {n : Type*} [Fintype n] [Nonempty n] {I : TwoSidedIdeal R} :
    (I.matrix n).IsMaximal ↔ I.IsMaximal := by
  classical
  rw [isMaximal_def, isMaximal_def]
  exact (orderIsoMatrix (R := R) (n := n)).isCoatom_iff I

end Ring

section CommRing

/-- Over a commutative ring `R`, a two-sided ideal `M` is maximal if and only if its underlying
left ideal `M.asIdeal` is maximal in `Ideal R`. -/
theorem isMaximal_iff_asIdeal_isMaximal {R : Type*} [CommRing R] {M : TwoSidedIdeal R} :
    M.IsMaximal ↔ M.asIdeal.IsMaximal := by
  rw [isMaximal_def, Ideal.isMaximal_def]
  exact ((orderIsoIdeal (R := R)).isCoatom_iff M).symm

end CommRing

/-- Positive `[Nontrivial]` witness: `(⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))` is a maximal
two-sided ideal. -/
theorem isMaximal_bot_matrix_rat :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).IsMaximal := by
  rw [← matrix_bot (Fin 2), matrix_isMaximal_iff, isMaximal_bot_iff_isSimpleRing]
  exact DivisionRing.isSimpleRing ℚ

/-- Positive `[Nontrivial]` witness over `ℤ`: `M₂(2ℤ)` is a maximal two-sided ideal of `M₂(ℤ)`. -/
theorem isMaximal_matrix_span_two_int :
    ((Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2)).IsMaximal := by
  rw [matrix_isMaximal_iff, isMaximal_iff_asIdeal_isMaximal, Ideal.asIdeal_toTwoSided,
    Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ by obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1; omega,
    fun J x hJ hx2 hxJ ↦ ?_⟩
  have hndvd : ¬ (2 : ℤ) ∣ x := fun hd ↦ hx2 (Ideal.mem_span_singleton.mpr hd)
  have h2J : (2 : ℤ) ∈ J := hJ (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hsub : x - (x / 2) * 2 = 1 := by omega
  exact hsub ▸ J.sub_mem hxJ (J.mul_mem_left (x / 2) h2J)

/-- Negative `[Nontrivial]` witness: `M₂(4ℤ)` is not a maximal two-sided ideal of `M₂(ℤ)`. -/
theorem not_isMaximal_matrix_span_four_int :
    ¬ ((Ideal.span {(4 : ℤ)}).toTwoSided.matrix (Fin 2)).IsMaximal := by
  rw [matrix_isMaximal_iff, isMaximal_iff_asIdeal_isMaximal, Ideal.asIdeal_toTwoSided]
  intro hmax
  have h2 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} := by
    rcases hmax.isPrime.mem_or_mem (x := 2) (y := 2)
      (Ideal.subset_span (by norm_num : (2 : ℤ) * 2 ∈ ({(4 : ℤ)} : Set ℤ))) with h | h <;> exact h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2
  omega

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness on the noncommutative matrix
ring `M₂(ℤ)`: there exist both maximal and non-maximal two-sided ideals. -/
theorem exists_isMaximal_and_not_isMaximal_matrix_int :
    ∃ M N : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ), M.IsMaximal ∧ ¬ N.IsMaximal :=
  ⟨(Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2),
    (Ideal.span {(4 : ℤ)}).toTwoSided.matrix (Fin 2),
    isMaximal_matrix_span_two_int,
    not_isMaximal_matrix_span_four_int⟩

end Maximal

end TwoSidedIdeal
