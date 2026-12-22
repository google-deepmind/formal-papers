module

public import PaperLib.RingTheory.NonUnitalSubring.Basic
public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism

/-!
# Two-Sided Ideals and the Isomorphism Theorems for Non-Unital Rings

This module establishes the lattice embedding of two-sided ideals into non-unital subrings over
arbitrary non-associative non-unital rings (`[NonUnitalNonAssocRing R]`), the bridge to the
intrinsic ideal predicates `NonUnitalSubring.IsLeftIdeal`, `NonUnitalSubring.IsRightIdeal`, and
`NonUnitalSubring.IsTwoSidedIdeal` over associative non-unital rings (`[NonUnitalRing A]`), the
pointwise additive-sum formula for the join of a non-unital subring and a two-sided ideal, and the
First, Second (Diamond), Third, and Fourth (Lattice Correspondence) Isomorphism Theorems built on
`TauCeti.RingTheory.TwoSidedIdeal.Quotient`. Concrete non-vacuity and separation witnesses in `2ℤ`
(`NonUnitalSubring.evenInt`) and `Matrix (Fin 2) (Fin 2) ℤ`
(`Matrix.strictlyUpperTriangular2Int`) exhibit a nontrivial diamond quotient ring possessing no
multiplicative identity element and strict separation between generated non-unital subring closure
and generated two-sided ideal span.

## Main declarations

- `TwoSidedIdeal.toNonUnitalSubring`, `TwoSidedIdeal.toNonUnitalSubringOrderEmbedding`,
  `TwoSidedIdeal.toNonUnitalSubring_bot`, `TwoSidedIdeal.toNonUnitalSubring_top`,
  `TwoSidedIdeal.toNonUnitalSubring_inf`, `TwoSidedIdeal.toNonUnitalSubring_sInf`,
  `TwoSidedIdeal.toNonUnitalSubring_iInf`, `TwoSidedIdeal.toNonUnitalSubring_sup`,
  `TwoSidedIdeal.isLeftIdeal_toNonUnitalSubring`, `TwoSidedIdeal.isRightIdeal_toNonUnitalSubring`,
  `TwoSidedIdeal.isTwoSidedIdeal_toNonUnitalSubring`: canonical order embedding
  `TwoSidedIdeal R ↪o NonUnitalSubring R` preserving `⊥`, `⊤`, arbitrary meets, and binary joins,
  together with ideal-predicate bridges over `[NonUnitalRing A]`.
- `NonUnitalSubring.mem_sup_toNonUnitalSubring_iff`,
  `NonUnitalSubring.mem_toNonUnitalSubring_sup_iff`: pointwise additive-sum characterization
  `x ∈ S ⊔ I.toNonUnitalSubring ↔ ∃ s ∈ S, ∃ y ∈ I, s + y = x` over `[NonUnitalNonAssocRing R]`.
- `NonUnitalRingHom.quotientKerToRange`, `NonUnitalRingHom.quotientKerEquivRange`,
  `NonUnitalRingHom.quotientKerEquivOfRightInverse`,
  `NonUnitalRingHom.quotientKerEquivOfSurjective`: First Isomorphism Theorem for non-unital ring
  homomorphisms `f : A →ₙ+* B` between associative non-unital rings, including the computable
  explicit-inverse equivalence associated to a right inverse `g : B → A`.
- `NonUnitalSubring.toSupQuotient`, `NonUnitalSubring.ker_toSupQuotient`,
  `NonUnitalSubring.toSupQuotient_surjective`, `NonUnitalSubring.quotientInfEquivSupQuotient`,
  `NonUnitalSubring.quotientInfEquivMapMk`, `NonUnitalSubring.map_quotientMk_eq_top_of_sup_eq_top`,
  `NonUnitalSubring.quotientInfEquivOfSupEqTop`: Second (Diamond) Isomorphism Theorem
  `S ⧸ I|_S ≃+* (S ⊔ I) ⧸ I|_{S ⊔ I}` and image form
  `S ⧸ I|_S ≃+* S.map (TwoSidedIdeal.Quotient.mk I)`.
- `TwoSidedIdeal.Quotient.mem_ker_factor_iff`, `TwoSidedIdeal.Quotient.quotientKerFactorEquiv`:
  Third Isomorphism Theorem `(A ⧸ I) ⧸ ker (factor h) ≃+* A ⧸ J` for `I ≤ J`.
- `NonUnitalSubring.comap_map_quotientMk`, `NonUnitalSubring.map_comap_quotientMk`,
  `NonUnitalSubring.le_comap_quotientMk`, `NonUnitalSubring.quotientSubringOrderIso`,
  `NonUnitalSubring.isTwoSidedIdeal_iff_map_quotientMk`, `TwoSidedIdeal.quotientOrderIso`: Fourth
  (Lattice Correspondence) Theorem identifying non-unital subrings (and two-sided ideals) of `A`
  containing `I` order-isomorphically with those of `A ⧸ I`.
- `NonUnitalSubring.sixSubringInEvenInt`, `NonUnitalSubring.eightIdealInEvenInt`,
  `NonUnitalSubring.sixSubring_sup_eightIdeal_eq_top`,
  `NonUnitalSubring.instNontrivialQuotientEightIdealInEvenInt`,
  `NonUnitalSubring.no_mul_identity_quotient_eightIdealInEvenInt`,
  `NonUnitalSubring.sixSubringQuotientEightIdealEquiv`,
  `NonUnitalSubring.closure_single_zero_one_eq_strictlyUpperTriangular2Int`,
  `NonUnitalSubring.twoSidedIdeal_span_single_zero_one_eq_top`,
  `NonUnitalSubring.closure_single_zero_one_lt_span_toNonUnitalSubring`: concrete non-unital
  diamond quotient in `2ℤ` (`NonUnitalSubring.evenInt`) without multiplicative identity and strict
  closure-vs.-span separation in `Matrix (Fin 2) (Fin 2) ℤ`.
-/

@[expose] public section

/-! ### Embedding of `TwoSidedIdeal` into `NonUnitalSubring` and additive-sum joins -/

namespace TwoSidedIdeal

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Sending a two-sided ideal to its underlying non-unital subring is injective. -/
theorem toNonUnitalSubring_injective : Function.Injective (toNonUnitalSubring (A := R)) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x

/-- Two two-sided ideals have equal underlying non-unital subrings if and only if they are equal. -/
@[simp] theorem toNonUnitalSubring_inj {I J : TwoSidedIdeal R} :
    I.toNonUnitalSubring = J.toNonUnitalSubring ↔ I = J :=
  toNonUnitalSubring_injective.eq_iff

/-- Inclusion of underlying non-unital subrings coincides with inclusion of two-sided ideals. -/
@[simp] theorem toNonUnitalSubring_le_iff {I J : TwoSidedIdeal R} :
    I.toNonUnitalSubring ≤ J.toNonUnitalSubring ↔ I ≤ J :=
  ⟨fun h _ hx ↦ mem_toNonUnitalSubring.mp (h (mem_toNonUnitalSubring.mpr hx)),
    fun h _ hx ↦ mem_toNonUnitalSubring.mpr (h (mem_toNonUnitalSubring.mp hx))⟩

/-- The canonical order embedding from the lattice of two-sided ideals of `R` into the lattice of
non-unital subrings of `R`. -/
def toNonUnitalSubringOrderEmbedding : TwoSidedIdeal R ↪o NonUnitalSubring R where
  toFun := toNonUnitalSubring
  inj' := toNonUnitalSubring_injective
  map_rel_iff' := toNonUnitalSubring_le_iff

/-- Unfolding equation for `TwoSidedIdeal.toNonUnitalSubringOrderEmbedding`. -/
theorem toNonUnitalSubringOrderEmbedding_def :
    (toNonUnitalSubringOrderEmbedding : TwoSidedIdeal R ↪o NonUnitalSubring R) =
      { toFun := toNonUnitalSubring
        inj' := toNonUnitalSubring_injective
        map_rel_iff' := toNonUnitalSubring_le_iff } := rfl

/-- Evaluating `toNonUnitalSubringOrderEmbedding` at `I` returns `I.toNonUnitalSubring`. -/
@[simp] theorem toNonUnitalSubringOrderEmbedding_apply (I : TwoSidedIdeal R) :
    toNonUnitalSubringOrderEmbedding I = I.toNonUnitalSubring := rfl

/-- Embedding two-sided ideals into non-unital subrings preserves `⊥`. -/
@[simp] theorem toNonUnitalSubring_bot : (⊥ : TwoSidedIdeal R).toNonUnitalSubring = ⊥ := by
  ext x; simp [NonUnitalSubring.mem_bot]

/-- Embedding two-sided ideals into non-unital subrings preserves `⊤`. -/
@[simp] theorem toNonUnitalSubring_top : (⊤ : TwoSidedIdeal R).toNonUnitalSubring = ⊤ := by
  ext x; simp

/-- Embedding two-sided ideals into non-unital subrings preserves binary meets. -/
@[simp] theorem toNonUnitalSubring_inf (I J : TwoSidedIdeal R) :
    (I ⊓ J).toNonUnitalSubring = I.toNonUnitalSubring ⊓ J.toNonUnitalSubring := by
  ext x; simp [TwoSidedIdeal.mem_inf]

/-- Embedding two-sided ideals into non-unital subrings preserves arbitrary set-family infima. -/
@[simp] theorem toNonUnitalSubring_sInf (s : Set (TwoSidedIdeal R)) :
    (sInf s).toNonUnitalSubring = ⨅ I ∈ s, I.toNonUnitalSubring := by
  ext x; simp [TwoSidedIdeal.mem_sInf]

/-- Embedding two-sided ideals into non-unital subrings preserves indexed infima. -/
@[simp] theorem toNonUnitalSubring_iInf {ι : Type*} (I : ι → TwoSidedIdeal R) :
    (⨅ i, I i).toNonUnitalSubring = ⨅ i, (I i).toNonUnitalSubring := by
  ext x; simp [TwoSidedIdeal.mem_iInf]

end NonUnitalNonAssocRing

section NonUnitalRing
variable {A : Type*} [NonUnitalRing A]

/-- For every two-sided ideal `I` of an associative non-unital ring `A`, its underlying non-unital
subring `I.toNonUnitalSubring` is a left ideal subring of `A`. -/
theorem isLeftIdeal_toNonUnitalSubring (I : TwoSidedIdeal A) :
    I.toNonUnitalSubring.IsLeftIdeal :=
  fun r x hx ↦ mem_toNonUnitalSubring.mpr (I.mul_mem_left r x (mem_toNonUnitalSubring.mp hx))

/-- For every two-sided ideal `I` of an associative non-unital ring `A`, its underlying non-unital
subring `I.toNonUnitalSubring` is a right ideal subring of `A`. -/
theorem isRightIdeal_toNonUnitalSubring (I : TwoSidedIdeal A) :
    I.toNonUnitalSubring.IsRightIdeal :=
  fun r x hx ↦ mem_toNonUnitalSubring.mpr (I.mul_mem_right x r (mem_toNonUnitalSubring.mp hx))

/-- For every two-sided ideal `I` of an associative non-unital ring `A`, its underlying non-unital
subring `I.toNonUnitalSubring` satisfies `NonUnitalSubring.IsTwoSidedIdeal`. -/
theorem isTwoSidedIdeal_toNonUnitalSubring (I : TwoSidedIdeal A) :
    I.toNonUnitalSubring.IsTwoSidedIdeal :=
  ⟨I.isLeftIdeal_toNonUnitalSubring, I.isRightIdeal_toNonUnitalSubring⟩

end NonUnitalRing

end TwoSidedIdeal

namespace NonUnitalSubring

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Over any non-associative non-unital ring `R`, the join `S ⊔ I.toNonUnitalSubring` of a
non-unital subring `S` and a two-sided ideal `I` has underlying set equal to the pointwise additive
sum `{s + y | s ∈ S, y ∈ I}`. -/
theorem mem_sup_toNonUnitalSubring_iff {S : NonUnitalSubring R} {I : TwoSidedIdeal R} {x : R} :
    x ∈ S ⊔ I.toNonUnitalSubring ↔ ∃ s ∈ S, ∃ y ∈ I, s + y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs, y, hy, h⟩ ↦ h ▸ add_mem (le_sup_left (a := S) hs)
    (le_sup_right (b := I.toNonUnitalSubring) (TwoSidedIdeal.mem_toNonUnitalSubring.mpr hy))⟩
  let U : NonUnitalSubring R :=
    { carrier := {z : R | ∃ s ∈ S, ∃ y ∈ I, s + y = z}
      zero_mem' := ⟨0, S.zero_mem, 0, I.zero_mem, add_zero 0⟩
      add_mem' := by
        rintro _ _ ⟨s₁, hs₁, y₁, hy₁, rfl⟩ ⟨s₂, hs₂, y₂, hy₂, rfl⟩
        exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, y₁ + y₂, I.add_mem hy₁ hy₂,
          (add_add_add_comm s₁ y₁ s₂ y₂).symm⟩
      neg_mem' := by
        rintro _ ⟨s, hs, y, hy, rfl⟩
        exact ⟨-s, S.neg_mem hs, -y, I.neg_mem hy, (neg_add s y).symm⟩
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, y₁, hy₁, rfl⟩ ⟨s₂, hs₂, y₂, hy₂, rfl⟩
        refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₁ * y₂ + (y₁ * s₂ + y₁ * y₂),
          I.add_mem (I.mul_mem_left s₁ y₂ hy₂)
            (I.add_mem (I.mul_mem_right y₁ s₂ hy₁) (I.mul_mem_left y₁ y₂ hy₂)), ?_⟩
        rw [add_mul, mul_add, mul_add]; abel }
  have hSU : S ⊔ I.toNonUnitalSubring ≤ U :=
    sup_le (fun s hs ↦ ⟨s, hs, 0, I.zero_mem, add_zero s⟩)
      (fun y hy ↦ ⟨0, S.zero_mem, y, TwoSidedIdeal.mem_toNonUnitalSubring.mp hy, zero_add y⟩)
  exact hSU hx

/-- Symmetric pointwise additive-sum formula for `I.toNonUnitalSubring ⊔ S` over any
non-associative non-unital ring `R`. -/
theorem mem_toNonUnitalSubring_sup_iff {I : TwoSidedIdeal R} {S : NonUnitalSubring R} {x : R} :
    x ∈ I.toNonUnitalSubring ⊔ S ↔ ∃ y ∈ I, ∃ s ∈ S, y + s = x := by
  rw [sup_comm, mem_sup_toNonUnitalSubring_iff]
  exact ⟨fun ⟨s, hs, y, hy, h⟩ ↦ ⟨y, hy, s, hs, (add_comm y s).trans h⟩,
    fun ⟨y, hy, s, hs, h⟩ ↦ ⟨s, hs, y, hy, (add_comm s y).trans h⟩⟩

end NonUnitalNonAssocRing

end NonUnitalSubring

namespace TwoSidedIdeal

/-- Embedding two-sided ideals into non-unital subrings preserves binary joins over any
non-associative non-unital ring `R`. -/
@[simp] theorem toNonUnitalSubring_sup {R : Type*} [NonUnitalNonAssocRing R]
    (I J : TwoSidedIdeal R) :
    (I ⊔ J).toNonUnitalSubring = I.toNonUnitalSubring ⊔ J.toNonUnitalSubring := by
  ext x
  rw [mem_toNonUnitalSubring, TwoSidedIdeal.mem_sup,
    NonUnitalSubring.mem_sup_toNonUnitalSubring_iff]
  simp only [mem_toNonUnitalSubring]

end TwoSidedIdeal

/-! ### First Isomorphism Theorem for non-unital ring homomorphisms -/

namespace NonUnitalRingHom

section FirstIsomorphism
variable {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]

/-- Corestricting a non-unital ring homomorphism `f : A →ₙ+* B` onto `f.range` preserves its
two-sided ideal kernel. -/
theorem ker_rangeRestrict (f : A →ₙ+* B) :
    TwoSidedIdeal.ker f.rangeRestrict = TwoSidedIdeal.ker f :=
  TwoSidedIdeal.ker_rangeRestrict f

/-- The canonical non-unital ring homomorphism `A ⧸ TwoSidedIdeal.ker f →ₙ+* f.range` obtained by
descending `f.rangeRestrict` along `TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f)`. -/
def quotientKerToRange (f : A →ₙ+* B) : A ⧸ TwoSidedIdeal.ker f →ₙ+* f.range :=
  TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.rangeRestrict fun _ ha ↦
    Subtype.ext ((TwoSidedIdeal.mem_ker f).mp ha)

/-- Unfolded characterization of `NonUnitalRingHom.quotientKerToRange` via
`TwoSidedIdeal.Quotient.lift`. -/
theorem quotientKerToRange_def (f : A →ₙ+* B) :
    f.quotientKerToRange =
      TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f.rangeRestrict (fun _ ha ↦
        Subtype.ext ((TwoSidedIdeal.mem_ker f).mp ha)) := rfl

/-- Evaluating `f.quotientKerToRange` on the coset of `a : A` yields `f.rangeRestrict a`. -/
@[grind =] theorem quotientKerToRange_mk (f : A →ₙ+* B) (a : A) :
    f.quotientKerToRange (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) =
      f.rangeRestrict a :=
  TwoSidedIdeal.Quotient.lift_mk (TwoSidedIdeal.ker f) f.rangeRestrict _ a

/-- Coercing `f.quotientKerToRange (mk (ker f) a)` into `B` returns `f a`. -/
@[simp, grind =] theorem coe_quotientKerToRange_mk (f : A →ₙ+* B) (a : A) :
    (f.quotientKerToRange (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) : B) = f a :=
  congrArg Subtype.val (f.quotientKerToRange_mk a)

/-- The descended map `f.quotientKerToRange : A ⧸ TwoSidedIdeal.ker f →ₙ+* f.range` is bijective. -/
theorem quotientKerToRange_bijective (f : A →ₙ+* B) :
    Function.Bijective f.quotientKerToRange :=
  ⟨TwoSidedIdeal.Quotient.lift_injective_of_ker_le _ f.ker_rangeRestrict.le,
   TwoSidedIdeal.Quotient.lift_surjective_of_surjective _ f.rangeRestrict_surjective⟩

/-- First Isomorphism Theorem for non-unital ring homomorphisms: for any associative non-unital
rings `A` and `B` and `f : A →ₙ+* B`, `A ⧸ TwoSidedIdeal.ker f` is canonically ring-isomorphic to
the image non-unital subring `f.range`. -/
noncomputable def quotientKerEquivRange (f : A →ₙ+* B) :
    A ⧸ TwoSidedIdeal.ker f ≃+* f.range :=
  RingEquiv.ofBijective f.quotientKerToRange f.quotientKerToRange_bijective

/-- Unfolding equation for `NonUnitalRingHom.quotientKerEquivRange`. -/
theorem quotientKerEquivRange_def (f : A →ₙ+* B) :
    f.quotientKerEquivRange =
      RingEquiv.ofBijective f.quotientKerToRange f.quotientKerToRange_bijective := rfl

/-- Evaluating `f.quotientKerEquivRange` on the coset of `a : A` yields `f.rangeRestrict a`. -/
@[grind =] theorem quotientKerEquivRange_mk (f : A →ₙ+* B) (a : A) :
    f.quotientKerEquivRange (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) =
      f.rangeRestrict a :=
  f.quotientKerToRange_mk a

/-- Coercing `f.quotientKerEquivRange (mk (ker f) a)` into `B` returns `f a`. -/
@[simp, grind =] theorem coe_quotientKerEquivRange_mk (f : A →ₙ+* B) (a : A) :
    (f.quotientKerEquivRange (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) : B) = f a :=
  f.coe_quotientKerToRange_mk a

/-- Applying `f.quotientKerEquivRange.symm` to `f.rangeRestrict a` recovers the coset of `a`
modulo `TwoSidedIdeal.ker f`. -/
@[simp] theorem quotientKerEquivRange_symm_apply_mk (f : A →ₙ+* B) (a : A) :
    f.quotientKerEquivRange.symm (f.rangeRestrict a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a :=
  f.quotientKerEquivRange.symm_apply_eq.mpr (f.quotientKerEquivRange_mk a).symm

/-- Computable First Isomorphism Theorem for a non-unital ring homomorphism `f : A →ₙ+* B`
admitting an explicit right inverse `g : B → A`, with inverse `b ↦ mk (ker f) (g b)`. -/
def quotientKerEquivOfRightInverse {f : A →ₙ+* B} {g : B → A}
    (hfg : Function.RightInverse g f) : A ⧸ TwoSidedIdeal.ker f ≃+* B :=
  { TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f fun _ ha ↦
      (TwoSidedIdeal.mem_ker f).mp ha with
    toFun := TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f fun _ ha ↦
      (TwoSidedIdeal.mem_ker f).mp ha
    invFun := fun b ↦ TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) (g b)
    left_inv := TwoSidedIdeal.Quotient.forall.mpr fun a ↦
      TwoSidedIdeal.Quotient.eq.mpr <| (TwoSidedIdeal.mem_ker f).mpr <| by
        rw [map_sub, TwoSidedIdeal.Quotient.lift_mk, hfg (f a), sub_self]
    right_inv := fun b ↦
      (TwoSidedIdeal.Quotient.lift_mk (TwoSidedIdeal.ker f) f _ (g b)).trans (hfg b) }

/-- Unfolding equation for `NonUnitalRingHom.quotientKerEquivOfRightInverse`. -/
theorem quotientKerEquivOfRightInverse_def {f : A →ₙ+* B} {g : B → A}
    (hfg : Function.RightInverse g f) :
    quotientKerEquivOfRightInverse hfg =
      { TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f fun _ ha ↦
          (TwoSidedIdeal.mem_ker f).mp ha with
        toFun := TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.ker f) f fun _ ha ↦
          (TwoSidedIdeal.mem_ker f).mp ha
        invFun := fun b ↦ TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) (g b)
        left_inv := (quotientKerEquivOfRightInverse hfg).left_inv
        right_inv := (quotientKerEquivOfRightInverse hfg).right_inv } := rfl

/-- Evaluating `quotientKerEquivOfRightInverse hfg` on the coset of `a : A` returns `f a`. -/
@[simp, grind =] theorem quotientKerEquivOfRightInverse_mk {f : A →ₙ+* B} {g : B → A}
    (hfg : Function.RightInverse g f) (a : A) :
    quotientKerEquivOfRightInverse hfg (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) =
      f a :=
  TwoSidedIdeal.Quotient.lift_mk (TwoSidedIdeal.ker f) f _ a

/-- Evaluating `(quotientKerEquivOfRightInverse hfg).symm` at `b : B` yields the coset of `g b`
modulo `TwoSidedIdeal.ker f`. -/
@[simp, grind =] theorem quotientKerEquivOfRightInverse_symm_apply {f : A →ₙ+* B} {g : B → A}
    (hfg : Function.RightInverse g f) (b : B) :
    (quotientKerEquivOfRightInverse hfg).symm b =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) (g b) := rfl

/-- Surjective First Isomorphism Theorem for non-unital ring homomorphisms: a surjective
homomorphism `f : A →ₙ+* B` induces a canonical ring isomorphism `A ⧸ TwoSidedIdeal.ker f ≃+* B`. -/
noncomputable def quotientKerEquivOfSurjective {f : A →ₙ+* B}
    (hf : Function.Surjective f) : A ⧸ TwoSidedIdeal.ker f ≃+* B :=
  quotientKerEquivOfRightInverse (Classical.choose_spec hf.hasRightInverse)

/-- Unfolding equation for `NonUnitalRingHom.quotientKerEquivOfSurjective`. -/
theorem quotientKerEquivOfSurjective_def {f : A →ₙ+* B} (hf : Function.Surjective f) :
    quotientKerEquivOfSurjective hf =
      quotientKerEquivOfRightInverse (Classical.choose_spec hf.hasRightInverse) := rfl

/-- Evaluating `quotientKerEquivOfSurjective hf` on the coset of `a : A` returns `f a`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_mk {f : A →ₙ+* B}
    (hf : Function.Surjective f) (a : A) :
    quotientKerEquivOfSurjective hf (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a) = f a :=
  quotientKerEquivOfRightInverse_mk _ a

/-- Applying `(quotientKerEquivOfSurjective hf).symm` to `f a` recovers the coset of `a` modulo
`TwoSidedIdeal.ker f`. -/
@[simp] theorem quotientKerEquivOfSurjective_symm_apply {f : A →ₙ+* B}
    (hf : Function.Surjective f) (a : A) :
    (quotientKerEquivOfSurjective hf).symm (f a) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker f) a :=
  (quotientKerEquivOfSurjective hf).symm_apply_eq.mpr
    (quotientKerEquivOfSurjective_mk hf a).symm

end FirstIsomorphism

end NonUnitalRingHom

/-! ### Second (Diamond) Isomorphism Theorem for non-unital rings -/

namespace NonUnitalSubring

section SecondIsomorphism
variable {A : Type*} [NonUnitalRing A]

/-- For a non-unital subring `S` and a two-sided ideal `I` of an associative non-unital ring `A`,
`S.toSupQuotient I` is the composite non-unital ring homomorphism from `S` into `S ⊔ I` followed by
the quotient projection modulo the pullback ideal of `I` on `S ⊔ I`. -/
def toSupQuotient (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    S →ₙ+* (↥(S ⊔ I.toNonUnitalSubring) ⧸
      I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring))) :=
  (TwoSidedIdeal.Quotient.mk
    (I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring)))).comp
    (NonUnitalSubring.inclusion le_sup_left)

/-- Unfolded characterization of `NonUnitalSubring.toSupQuotient`. -/
theorem toSupQuotient_def (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    S.toSupQuotient I =
      (TwoSidedIdeal.Quotient.mk
        (I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring)))).comp
        (NonUnitalSubring.inclusion le_sup_left) := rfl

/-- Evaluating `S.toSupQuotient I` at `s : S` yields the coset of `s` inside
`(S ⊔ I.toNonUnitalSubring) ⧸ I|_{S ⊔ I}`. -/
@[simp, grind =] theorem toSupQuotient_apply (S : NonUnitalSubring A) (I : TwoSidedIdeal A)
    (s : S) :
    S.toSupQuotient I s =
      TwoSidedIdeal.Quotient.mk
        (I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring)))
        (NonUnitalSubring.inclusion le_sup_left s) := rfl

/-- The kernel of `S.toSupQuotient I` equals the pullback ideal `I|_S` of `I` along `S →ₙ+* A`. -/
@[simp] theorem ker_toSupQuotient (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    TwoSidedIdeal.ker (S.toSupQuotient I) = I.comap (NonUnitalSubringClass.subtype S) := by
  ext s
  rw [TwoSidedIdeal.mem_ker, toSupQuotient_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_comap]
  rfl

/-- The composite homomorphism `S.toSupQuotient I` onto `(S ⊔ I) ⧸ I|_{S ⊔ I}` is surjective. -/
theorem toSupQuotient_surjective (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    Function.Surjective (S.toSupQuotient I) := by
  refine TwoSidedIdeal.Quotient.forall.mpr fun ⟨z, hz⟩ ↦ ?_
  obtain ⟨s, hs, y, hy, rfl⟩ := mem_sup_toNonUnitalSubring_iff.mp hz
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [toSupQuotient_apply, TwoSidedIdeal.Quotient.eq, TwoSidedIdeal.mem_comap]
  change s - (s + y) ∈ I
  have hsub : s - (s + y) = -y := by abel
  exact hsub ▸ I.neg_mem hy

/-- Second (Diamond) Isomorphism Theorem for associative non-unital rings: for any non-unital
subring `S` and two-sided ideal `I` of `A`, `S ⧸ I|_S` is canonically ring-isomorphic to
`(S ⊔ I.toNonUnitalSubring) ⧸ I|_{S ⊔ I.toNonUnitalSubring}`. -/
noncomputable def quotientInfEquivSupQuotient (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    (S ⧸ I.comap (NonUnitalSubringClass.subtype S)) ≃+*
      (↥(S ⊔ I.toNonUnitalSubring) ⧸
        I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring))) :=
  (TwoSidedIdeal.quotEquivOfEq (S.ker_toSupQuotient I).symm).trans
    (NonUnitalRingHom.quotientKerEquivOfSurjective (S.toSupQuotient_surjective I))

/-- Unfolding equation for `NonUnitalSubring.quotientInfEquivSupQuotient`. -/
theorem quotientInfEquivSupQuotient_def (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    S.quotientInfEquivSupQuotient I =
      (TwoSidedIdeal.quotEquivOfEq (S.ker_toSupQuotient I).symm).trans
        (NonUnitalRingHom.quotientKerEquivOfSurjective (S.toSupQuotient_surjective I)) := rfl

/-- Evaluating `S.quotientInfEquivSupQuotient I` on the coset of `s : S` yields
`S.toSupQuotient I s`. -/
@[simp, grind =] theorem quotientInfEquivSupQuotient_mk (S : NonUnitalSubring A)
    (I : TwoSidedIdeal A) (s : S) :
    S.quotientInfEquivSupQuotient I
      (TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s) =
      S.toSupQuotient I s := by
  simp [quotientInfEquivSupQuotient]

/-- Evaluating `(S.quotientInfEquivSupQuotient I).symm` on the coset of `s : S` in
`(S ⊔ I.toNonUnitalSubring) ⧸ I|_{S ⊔ I}` recovers the coset of `s` in `S ⧸ I|_S`. -/
@[simp] theorem quotientInfEquivSupQuotient_symm_mk_inclusion (S : NonUnitalSubring A)
    (I : TwoSidedIdeal A) (s : S) :
    (S.quotientInfEquivSupQuotient I).symm
      (TwoSidedIdeal.Quotient.mk
        (I.comap (NonUnitalSubringClass.subtype (S ⊔ I.toNonUnitalSubring)))
        (NonUnitalSubring.inclusion le_sup_left s)) =
      TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s :=
  (S.quotientInfEquivSupQuotient I).symm_apply_eq.mpr
    (S.quotientInfEquivSupQuotient_mk I s).symm

/-- Image form of the Second Isomorphism Theorem for associative non-unital rings: restricting
`TwoSidedIdeal.Quotient.mk I : A →ₙ+* A ⧸ I` to `S` induces a canonical ring isomorphism
`S ⧸ I|_S ≃+* S.map (TwoSidedIdeal.Quotient.mk I)`. -/
noncomputable def quotientInfEquivMapMk (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    (S ⧸ I.comap (NonUnitalSubringClass.subtype S)) ≃+* S.map (TwoSidedIdeal.Quotient.mk I) :=
  ((TwoSidedIdeal.quotEquivOfEq
      (show I.comap (NonUnitalSubringClass.subtype S) =
          TwoSidedIdeal.ker ((TwoSidedIdeal.Quotient.mk I).comp
            (NonUnitalSubringClass.subtype S)) by
        ext s; simp [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_ker])).trans
    ((TwoSidedIdeal.Quotient.mk I).comp
      (NonUnitalSubringClass.subtype S)).quotientKerEquivRange).trans
    (RingEquiv.nonUnitalSubringCongr
      (show ((TwoSidedIdeal.Quotient.mk I).comp (NonUnitalSubringClass.subtype S)).range =
          S.map (TwoSidedIdeal.Quotient.mk I) by
        ext u; simp [NonUnitalSubring.mem_map]))

/-- Unfolding equation for `NonUnitalSubring.quotientInfEquivMapMk`. -/
theorem quotientInfEquivMapMk_def (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    S.quotientInfEquivMapMk I =
      ((TwoSidedIdeal.quotEquivOfEq
          (by ext s; simp [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_ker])).trans
        ((TwoSidedIdeal.Quotient.mk I).comp
          (NonUnitalSubringClass.subtype S)).quotientKerEquivRange).trans
        (RingEquiv.nonUnitalSubringCongr
          (by ext u; simp [NonUnitalSubring.mem_map])) := rfl

/-- Coercing `S.quotientInfEquivMapMk I (mk I|_S s)` into `A ⧸ I` yields
`TwoSidedIdeal.Quotient.mk I s`. -/
@[simp, grind =] theorem coe_quotientInfEquivMapMk_mk (S : NonUnitalSubring A) (I : TwoSidedIdeal A)
    (s : S) :
    (S.quotientInfEquivMapMk I
      (TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s) : A ⧸ I) =
      TwoSidedIdeal.Quotient.mk I s := by
  simp only [quotientInfEquivMapMk, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk]
  exact ((TwoSidedIdeal.Quotient.mk I).comp
    (NonUnitalSubringClass.subtype S)).coe_quotientKerEquivRange_mk s

/-- Evaluating `(S.quotientInfEquivMapMk I).symm` on `mk I s` recovers the coset of `s` in
`S ⧸ I|_S`. -/
@[simp] theorem quotientInfEquivMapMk_symm_mk (S : NonUnitalSubring A) (I : TwoSidedIdeal A)
    (s : S) (hs : TwoSidedIdeal.Quotient.mk I s ∈ S.map (TwoSidedIdeal.Quotient.mk I)) :
    (S.quotientInfEquivMapMk I).symm ⟨TwoSidedIdeal.Quotient.mk I s, hs⟩ =
      TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s :=
  (S.quotientInfEquivMapMk I).symm_apply_eq.mpr <| Subtype.ext <|
    (S.coe_quotientInfEquivMapMk_mk I s).symm

/-- When `S ⊔ I.toNonUnitalSubring = ⊤`, pushing `S` forward along `TwoSidedIdeal.Quotient.mk I`
covers the entire quotient ring `A ⧸ I`. -/
theorem map_quotientMk_eq_top_of_sup_eq_top {S : NonUnitalSubring A} {I : TwoSidedIdeal A}
    (hSI : S ⊔ I.toNonUnitalSubring = ⊤) :
    S.map (TwoSidedIdeal.Quotient.mk I) = ⊤ := by
  ext u
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I u
  simp only [mem_map, mem_top, iff_true]
  obtain ⟨s, hs, y, hy, rfl⟩ := mem_sup_toNonUnitalSubring_iff.mp (hSI ▸ mem_top a)
  refine ⟨s, hs, TwoSidedIdeal.Quotient.eq.mpr ?_⟩
  have hsub : s - (s + y) = -y := by abel
  exact hsub ▸ I.neg_mem hy

/-- Specialization of the Second Isomorphism Theorem when `S ⊔ I.toNonUnitalSubring = ⊤`:
`S ⧸ I|_S` is canonically ring-isomorphic to the ambient quotient `A ⧸ I`. -/
noncomputable def quotientInfEquivOfSupEqTop {S : NonUnitalSubring A} {I : TwoSidedIdeal A}
    (hSI : S ⊔ I.toNonUnitalSubring = ⊤) :
    (S ⧸ I.comap (NonUnitalSubringClass.subtype S)) ≃+* A ⧸ I :=
  (S.quotientInfEquivMapMk I).trans <|
    (RingEquiv.nonUnitalSubringCongr (map_quotientMk_eq_top_of_sup_eq_top hSI)).trans topEquiv

/-- Unfolding equation for `NonUnitalSubring.quotientInfEquivOfSupEqTop`. -/
theorem quotientInfEquivOfSupEqTop_def {S : NonUnitalSubring A} {I : TwoSidedIdeal A}
    (hSI : S ⊔ I.toNonUnitalSubring = ⊤) :
    quotientInfEquivOfSupEqTop hSI =
      (S.quotientInfEquivMapMk I).trans
        ((RingEquiv.nonUnitalSubringCongr
          (map_quotientMk_eq_top_of_sup_eq_top hSI)).trans topEquiv) := rfl

/-- Evaluating `quotientInfEquivOfSupEqTop hSI` on the coset of `s : S` yields
`TwoSidedIdeal.Quotient.mk I s`. -/
@[simp, grind =] theorem quotientInfEquivOfSupEqTop_mk {S : NonUnitalSubring A}
    {I : TwoSidedIdeal A} (hSI : S ⊔ I.toNonUnitalSubring = ⊤) (s : S) :
    quotientInfEquivOfSupEqTop hSI
      (TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s) =
      TwoSidedIdeal.Quotient.mk I s :=
  S.coe_quotientInfEquivMapMk_mk I s

/-- Evaluating `(quotientInfEquivOfSupEqTop hSI).symm` on `TwoSidedIdeal.Quotient.mk I s` recovers
the coset of `s` in `S ⧸ I|_S`. -/
@[simp] theorem quotientInfEquivOfSupEqTop_symm_mk {S : NonUnitalSubring A} {I : TwoSidedIdeal A}
    (hSI : S ⊔ I.toNonUnitalSubring = ⊤) (s : S) :
    (quotientInfEquivOfSupEqTop hSI).symm (TwoSidedIdeal.Quotient.mk I s) =
      TwoSidedIdeal.Quotient.mk (I.comap (NonUnitalSubringClass.subtype S)) s :=
  (quotientInfEquivOfSupEqTop hSI).symm_apply_eq.mpr
    (quotientInfEquivOfSupEqTop_mk hSI s).symm

end SecondIsomorphism

end NonUnitalSubring

/-! ### Third Isomorphism and Fourth (Lattice Correspondence) Theorems -/

namespace TwoSidedIdeal

namespace Quotient

section ThirdIsomorphism
variable {A : Type*} [NonUnitalRing A]

/-- For two-sided ideals `I ≤ J` of an associative non-unital ring `A`, a coset `mk I a` lies in the
kernel of `factor h : A ⧸ I →ₙ+* A ⧸ J` if and only if `a ∈ J`. -/
@[simp] theorem mem_ker_factor_iff {I J : TwoSidedIdeal A} (h : I ≤ J) {a : A} :
    mk I a ∈ TwoSidedIdeal.ker (factor h) ↔ a ∈ J := by
  rw [TwoSidedIdeal.mem_ker, factor_mk, eq_zero_iff_mem]

/-- Third Isomorphism Theorem for associative non-unital rings: for two-sided ideals `I ≤ J` of `A`,
`(A ⧸ I) ⧸ TwoSidedIdeal.ker (factor h)` is canonically ring-isomorphic to `A ⧸ J`. -/
noncomputable def quotientKerFactorEquiv {I J : TwoSidedIdeal A} (h : I ≤ J) :
    (A ⧸ I) ⧸ TwoSidedIdeal.ker (factor h) ≃+* A ⧸ J :=
  NonUnitalRingHom.quotientKerEquivOfSurjective (factor_surjective h)

/-- Unfolding equation for `TwoSidedIdeal.Quotient.quotientKerFactorEquiv`. -/
theorem quotientKerFactorEquiv_def {I J : TwoSidedIdeal A} (h : I ≤ J) :
    quotientKerFactorEquiv h =
      NonUnitalRingHom.quotientKerEquivOfSurjective (factor_surjective h) := rfl

/-- Evaluating `quotientKerFactorEquiv h` on the outer coset of `q : A ⧸ I` returns `factor h q`. -/
@[simp, grind =] theorem quotientKerFactorEquiv_mk {I J : TwoSidedIdeal A} (h : I ≤ J)
    (q : A ⧸ I) :
    quotientKerFactorEquiv h (mk (TwoSidedIdeal.ker (factor h)) q) = factor h q :=
  NonUnitalRingHom.quotientKerEquivOfSurjective_mk (factor_surjective h) q

/-- Evaluating `(quotientKerFactorEquiv h).symm` on `mk J a` returns the double coset
of `mk I a`. -/
@[simp] theorem quotientKerFactorEquiv_symm_mk {I J : TwoSidedIdeal A} (h : I ≤ J) (a : A) :
    (quotientKerFactorEquiv h).symm (mk J a) =
      mk (TwoSidedIdeal.ker (factor h)) (mk I a) :=
  (quotientKerFactorEquiv h).symm_apply_eq.mpr <| by rw [quotientKerFactorEquiv_mk, factor_mk]

end ThirdIsomorphism

end Quotient

end TwoSidedIdeal

namespace NonUnitalSubring

section FourthIsomorphism
variable {A : Type*} [NonUnitalRing A]

/-- Pulling back the pushforward of a non-unital subring `S` along `TwoSidedIdeal.Quotient.mk I`
yields the join `S ⊔ I.toNonUnitalSubring`. -/
theorem comap_map_quotientMk (S : NonUnitalSubring A) (I : TwoSidedIdeal A) :
    (S.map (TwoSidedIdeal.Quotient.mk I)).comap (TwoSidedIdeal.Quotient.mk I) =
      S ⊔ I.toNonUnitalSubring := by
  ext a
  rw [mem_comap, mem_map, mem_sup_toNonUnitalSubring_iff]
  refine ⟨fun ⟨s, hs, hmk⟩ ↦
    ⟨s, hs, a - s, TwoSidedIdeal.Quotient.eq.mp hmk.symm, add_sub_cancel s a⟩, ?_⟩
  rintro ⟨s, hs, y, hy, rfl⟩
  refine ⟨s, hs, TwoSidedIdeal.Quotient.eq.mpr ?_⟩
  have hsub : s - (s + y) = -y := by abel
  exact hsub ▸ I.neg_mem hy

/-- Pushing forward the pullback of any non-unital subring `T` of `A ⧸ I` along the surjective
projection `TwoSidedIdeal.Quotient.mk I` recovers `T`. -/
@[simp] theorem map_comap_quotientMk {I : TwoSidedIdeal A} (T : NonUnitalSubring (A ⧸ I)) :
    (T.comap (TwoSidedIdeal.Quotient.mk I)).map (TwoSidedIdeal.Quotient.mk I) = T := by
  ext u
  rw [mem_map]
  refine ⟨fun ⟨_, ha, hmk⟩ ↦ hmk ▸ ha, fun hu ↦ ?_⟩
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I u
  exact ⟨a, hu, rfl⟩

/-- Every pullback `T.comap (TwoSidedIdeal.Quotient.mk I)` of a non-unital subring of `A ⧸ I`
contains `I.toNonUnitalSubring`. -/
theorem le_comap_quotientMk {I : TwoSidedIdeal A} (T : NonUnitalSubring (A ⧸ I)) :
    I.toNonUnitalSubring ≤ T.comap (TwoSidedIdeal.Quotient.mk I) := fun _ hy ↦ by
  rw [mem_comap, TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
    (TwoSidedIdeal.mem_toNonUnitalSubring.mp hy)]
  exact T.zero_mem

/-- Fourth (Lattice Correspondence) Theorem for associative non-unital rings: pushforward and
pullback along `TwoSidedIdeal.Quotient.mk I` form a computable order isomorphism between non-unital
subrings of `A` containing `I` and non-unital subrings of `A ⧸ I`. -/
def quotientSubringOrderIso (I : TwoSidedIdeal A) :
    {S : NonUnitalSubring A // I.toNonUnitalSubring ≤ S} ≃o NonUnitalSubring (A ⧸ I) where
  toFun S := S.val.map (TwoSidedIdeal.Quotient.mk I)
  invFun T := ⟨T.comap (TwoSidedIdeal.Quotient.mk I), T.le_comap_quotientMk⟩
  left_inv S := Subtype.ext <| by dsimp; rw [comap_map_quotientMk, sup_eq_left.mpr S.property]
  right_inv T := T.map_comap_quotientMk
  map_rel_iff' {S₁ S₂} := by
    dsimp; rw [map_le_iff_le_comap, comap_map_quotientMk, sup_eq_left.mpr S₂.property,
        Subtype.mk_le_mk]

/-- Unfolding equation for `NonUnitalSubring.quotientSubringOrderIso`. -/
theorem quotientSubringOrderIso_def (I : TwoSidedIdeal A) :
    quotientSubringOrderIso I =
      { toFun := fun S ↦ S.val.map (TwoSidedIdeal.Quotient.mk I)
        invFun := fun T ↦ ⟨T.comap (TwoSidedIdeal.Quotient.mk I), T.le_comap_quotientMk⟩
        left_inv := (quotientSubringOrderIso I).left_inv
        right_inv := (quotientSubringOrderIso I).right_inv
        map_rel_iff' := (quotientSubringOrderIso I).map_rel_iff' } := rfl

/-- Evaluating `quotientSubringOrderIso I` at `S` yields `S.1.map (TwoSidedIdeal.Quotient.mk I)`. -/
@[simp] theorem quotientSubringOrderIso_apply (I : TwoSidedIdeal A)
    (S : {S : NonUnitalSubring A // I.toNonUnitalSubring ≤ S}) :
    quotientSubringOrderIso I S = S.val.map (TwoSidedIdeal.Quotient.mk I) := rfl

/-- Evaluating `(quotientSubringOrderIso I).symm` at `T` yields
`T.comap (TwoSidedIdeal.Quotient.mk I)`. -/
@[simp] theorem quotientSubringOrderIso_symm_apply (I : TwoSidedIdeal A)
    (T : NonUnitalSubring (A ⧸ I)) :
    ((quotientSubringOrderIso I).symm T : NonUnitalSubring A) =
      T.comap (TwoSidedIdeal.Quotient.mk I) := rfl

/-- Under the lattice correspondence above `I`, a non-unital subring `S` containing
`I.toNonUnitalSubring` is a two-sided ideal subring of `A` if and only if its image
`S.map (TwoSidedIdeal.Quotient.mk I)` is a two-sided ideal subring of `A ⧸ I`. -/
theorem isTwoSidedIdeal_iff_map_quotientMk {S : NonUnitalSubring A} {I : TwoSidedIdeal A}
    (hIS : I.toNonUnitalSubring ≤ S) :
    S.IsTwoSidedIdeal ↔ (S.map (TwoSidedIdeal.Quotient.mk I)).IsTwoSidedIdeal := by
  refine ⟨fun hS ↦ hS.map_of_surjective (TwoSidedIdeal.Quotient.mk_surjective I), fun hmap ↦ ?_⟩
  have hEq : (S.map (TwoSidedIdeal.Quotient.mk I)).comap (TwoSidedIdeal.Quotient.mk I) = S := by
    rw [comap_map_quotientMk, sup_eq_left.mpr hIS]
  exact hEq ▸ hmap.comap (TwoSidedIdeal.Quotient.mk I)

end FourthIsomorphism

end NonUnitalSubring

namespace TwoSidedIdeal

section QuotientOrderIso
variable {A : Type*} [NonUnitalRing A]

/-- Along the surjective projection `Quotient.mk I`, the two-sided ideal span
`J.map (Quotient.mk I)` has underlying non-unital subring equal to the direct image
`J.toNonUnitalSubring.map (Quotient.mk I)`. -/
theorem toNonUnitalSubring_map_quotientMk (I J : TwoSidedIdeal A) :
    (J.map (Quotient.mk I)).toNonUnitalSubring = J.toNonUnitalSubring.map (Quotient.mk I) := by
  refine le_antisymm (fun u hu ↦ ?_) fun _ hu ↦ ?_
  · have hmem : u ∈ J.map (Quotient.mk I) := mem_toNonUnitalSubring.mp hu
    have hJ : (J.toNonUnitalSubring.map (Quotient.mk I)).IsTwoSidedIdeal :=
      J.isTwoSidedIdeal_toNonUnitalSubring.map_of_surjective (Quotient.mk_surjective I)
    let M : TwoSidedIdeal (A ⧸ I) :=
      mk' (J.toNonUnitalSubring.map (Quotient.mk I))
        (NonUnitalSubring.zero_mem _) (NonUnitalSubring.add_mem _) (NonUnitalSubring.neg_mem _)
        (fun {_ _} hy ↦ hJ.1 hy) (fun {_ _} hx ↦ hJ.2 hx)
    have hle : J.map (Quotient.mk I) ≤ M :=
      span_le.mpr fun _ ⟨a, ha, hmk⟩ ↦
        (mem_mk' _ _ _ _ _ _ _).mpr
          (NonUnitalSubring.mem_map.mpr ⟨a, mem_toNonUnitalSubring.mpr ha, hmk⟩)
    exact (mem_mk' _ _ _ _ _ _ _).mp (hle hmem)
  · obtain ⟨a, ha, rfl⟩ := NonUnitalSubring.mem_map.mp hu
    exact mem_toNonUnitalSubring.mpr (subset_span ⟨a, mem_toNonUnitalSubring.mp ha, rfl⟩)

/-- Pulling back the two-sided ideal pushforward `J.map (Quotient.mk I)` along `Quotient.mk I`
yields `J ⊔ I`. -/
@[simp] theorem comap_map_quotientMk (J I : TwoSidedIdeal A) :
    (J.map (Quotient.mk I)).comap (Quotient.mk I) = J ⊔ I := by
  ext a
  rw [mem_comap, ← mem_toNonUnitalSubring, toNonUnitalSubring_map_quotientMk,
    ← NonUnitalSubring.mem_comap, NonUnitalSubring.comap_map_quotientMk,
    NonUnitalSubring.mem_sup_toNonUnitalSubring_iff, mem_sup]
  simp only [mem_toNonUnitalSubring]

/-- Pushing forward the pullback of a two-sided ideal `K` of `A ⧸ I` along `Quotient.mk I`
recovers `K`. -/
@[simp] theorem map_comap_quotientMk {I : TwoSidedIdeal A} (K : TwoSidedIdeal (A ⧸ I)) :
    (K.comap (Quotient.mk I)).map (Quotient.mk I) = K := by
  ext u
  rw [← mem_toNonUnitalSubring, toNonUnitalSubring_map_quotientMk]
  have hco : (K.comap (Quotient.mk I)).toNonUnitalSubring =
      K.toNonUnitalSubring.comap (Quotient.mk I) := by ext a; simp [mem_comap]
  rw [hco, NonUnitalSubring.map_comap_quotientMk, mem_toNonUnitalSubring]

/-- Every pullback `K.comap (Quotient.mk I)` of a two-sided ideal of `A ⧸ I` contains `I`. -/
theorem le_comap_quotientMk {I : TwoSidedIdeal A} (K : TwoSidedIdeal (A ⧸ I)) :
    I ≤ K.comap (Quotient.mk I) := fun _ hx ↦ by
  rw [mem_comap, Quotient.eq_zero_iff_mem.mpr hx]; exact K.zero_mem

/-- Bundled Fourth (Lattice Correspondence) Theorem for two-sided ideals of an associative
non-unital ring `A`: two-sided ideals of `A` containing `I` correspond order-isomorphically to
two-sided ideals of `A ⧸ I`. -/
def quotientOrderIso (I : TwoSidedIdeal A) :
    {J : TwoSidedIdeal A // I ≤ J} ≃o TwoSidedIdeal (A ⧸ I) where
  toFun J := J.val.map (Quotient.mk I)
  invFun K := ⟨K.comap (Quotient.mk I), le_comap_quotientMk K⟩
  left_inv J := Subtype.ext <| by dsimp; rw [comap_map_quotientMk, sup_eq_left.mpr J.property]
  right_inv K := map_comap_quotientMk K
  map_rel_iff' {J₁ J₂} := by
    dsimp; rw [Subtype.mk_le_mk]
    refine ⟨fun h ↦ ?_, map_mono (Quotient.mk I)⟩
    have h' : (J₁.val.map (Quotient.mk I)).comap (Quotient.mk I) ≤
        (J₂.val.map (Quotient.mk I)).comap (Quotient.mk I) := comap_le_comap (Quotient.mk I) h
    rwa [comap_map_quotientMk, sup_eq_left.mpr J₁.property,
      comap_map_quotientMk, sup_eq_left.mpr J₂.property] at h'

/-- Unfolding equation for `TwoSidedIdeal.quotientOrderIso`. -/
theorem quotientOrderIso_def (I : TwoSidedIdeal A) :
    quotientOrderIso I =
      { toFun := fun J ↦ J.val.map (Quotient.mk I)
        invFun := fun K ↦ ⟨K.comap (Quotient.mk I), le_comap_quotientMk K⟩
        left_inv := (quotientOrderIso I).left_inv
        right_inv := (quotientOrderIso I).right_inv
        map_rel_iff' := (quotientOrderIso I).map_rel_iff' } := rfl

/-- Evaluating `quotientOrderIso I` at `J` yields `J.1.map (Quotient.mk I)`. -/
@[simp] theorem quotientOrderIso_apply (I : TwoSidedIdeal A) (J : {J : TwoSidedIdeal A // I ≤ J}) :
    quotientOrderIso I J = J.val.map (Quotient.mk I) := rfl

/-- Evaluating `(quotientOrderIso I).symm` at `K` yields `K.comap (Quotient.mk I)`. -/
@[simp] theorem quotientOrderIso_symm_apply (I : TwoSidedIdeal A) (K : TwoSidedIdeal (A ⧸ I)) :
    ((quotientOrderIso I).symm K : TwoSidedIdeal A) = K.comap (Quotient.mk I) := rfl

end QuotientOrderIso

end TwoSidedIdeal

/-! ### Concrete non-unital diamond quotient in `2ℤ` and matrix span-vs.-closure separation -/

namespace NonUnitalSubring

section Witnesses

/-- The non-unital subring `S = {x ∈ 2ℤ | 6 ∣ x}` of multiples of `6` inside the associative
non-unital ring `NonUnitalSubring.evenInt` (`2ℤ`). -/
def sixSubringInEvenInt : NonUnitalSubring evenInt where
  carrier := {x : evenInt | 6 ∣ (x : ℤ)}
  zero_mem' := dvd_zero 6
  add_mem' ha hb := dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha
  mul_mem' ha _ := ha.mul_right _

/-- The carrier set of `sixSubringInEvenInt` is `{x : evenInt | 6 ∣ (x : ℤ)}`. -/
@[simp, norm_cast] theorem coe_sixSubringInEvenInt :
    (sixSubringInEvenInt : Set evenInt) = {x : evenInt | 6 ∣ (x : ℤ)} := rfl

/-- An element `x : evenInt` belongs to `sixSubringInEvenInt` if and only if `6 ∣ (x : ℤ)`. -/
@[simp, grind =] theorem mem_sixSubringInEvenInt_iff {x : evenInt} :
    x ∈ sixSubringInEvenInt ↔ 6 ∣ (x : ℤ) := Iff.rfl

/-- The two-sided ideal `I = {x ∈ 2ℤ | 8 ∣ x}` of multiples of `8` inside the associative
non-unital ring `NonUnitalSubring.evenInt` (`2ℤ`). -/
def eightIdealInEvenInt : TwoSidedIdeal evenInt :=
  TwoSidedIdeal.mk' {x : evenInt | 8 ∣ (x : ℤ)}
    (dvd_zero 8)
    (fun ha hb ↦ dvd_add ha hb)
    (fun ha ↦ dvd_neg.mpr ha)
    (fun {x _} hy ↦ hy.mul_left (x : ℤ))
    (fun {_ y} hx ↦ hx.mul_right (y : ℤ))

/-- The carrier set of `eightIdealInEvenInt` is `{x : evenInt | 8 ∣ (x : ℤ)}`. -/
@[simp, norm_cast] theorem coe_eightIdealInEvenInt :
    (eightIdealInEvenInt : Set evenInt) = {x : evenInt | 8 ∣ (x : ℤ)} := by
  simp [eightIdealInEvenInt]

/-- An element `x : evenInt` belongs to `eightIdealInEvenInt` if and only if `8 ∣ (x : ℤ)`. -/
@[simp, grind =] theorem mem_eightIdealInEvenInt_iff {x : evenInt} :
    x ∈ eightIdealInEvenInt ↔ 8 ∣ (x : ℤ) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Inside `2ℤ` (`NonUnitalSubring.evenInt`), the multiples of `6` and the multiples of `8` span
the entire non-unital ring `2ℤ` via `2k = 6(-k) + 8k`. -/
theorem sixSubring_sup_eightIdeal_eq_top :
    sixSubringInEvenInt ⊔ eightIdealInEvenInt.toNonUnitalSubring = ⊤ := by
  ext ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := mem_evenInt_iff.mp hx
  simp only [mem_top, iff_true, mem_sup_toNonUnitalSubring_iff]
  refine ⟨⟨6 * (-k), mem_evenInt_iff.mpr ⟨3 * (-k), by ring⟩⟩,
    mem_sixSubringInEvenInt_iff.mpr ⟨-k, rfl⟩,
    ⟨8 * k, mem_evenInt_iff.mpr ⟨4 * k, by ring⟩⟩,
    mem_eightIdealInEvenInt_iff.mpr ⟨k, rfl⟩, ?_⟩
  ext; change 6 * (-k) + 8 * k = k + k; ring

/-- The residue class of `2 ∈ 2ℤ` modulo `8ℤ` is nonzero because `8` does not divide `2`. -/
theorem mk_two_eightIdealInEvenInt_ne_zero :
    TwoSidedIdeal.Quotient.mk eightIdealInEvenInt ⟨2, two_mem_evenInt⟩ ≠ 0 := by
  rw [ne_eq, TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_eightIdealInEvenInt_iff]
  change ¬ (8 : ℤ) ∣ 2; omega

/-- The non-unital quotient ring `2ℤ ⧸ 8ℤ` is nontrivial. -/
instance instNontrivialQuotientEightIdealInEvenInt :
    Nontrivial (evenInt ⧸ eightIdealInEvenInt) :=
  ⟨⟨TwoSidedIdeal.Quotient.mk eightIdealInEvenInt ⟨2, two_mem_evenInt⟩, 0,
    mk_two_eightIdealInEvenInt_ne_zero⟩⟩

/-- The nontrivial quotient ring `2ℤ ⧸ 8ℤ` possesses no multiplicative identity element: for every
`u ∈ 2ℤ ⧸ 8ℤ`, there exists `v ∈ 2ℤ ⧸ 8ℤ` (namely the class of `2`) such that `u * v ≠ v`. -/
theorem no_mul_identity_quotient_eightIdealInEvenInt :
    ∀ u : evenInt ⧸ eightIdealInEvenInt,
      ∃ v : evenInt ⧸ eightIdealInEvenInt, u * v ≠ v := by
  refine TwoSidedIdeal.Quotient.forall.mpr fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨m, rfl⟩ := mem_evenInt_iff.mp hx
  refine ⟨TwoSidedIdeal.Quotient.mk eightIdealInEvenInt ⟨2, two_mem_evenInt⟩, ?_⟩
  rw [← map_mul, ne_eq, TwoSidedIdeal.Quotient.eq, mem_eightIdealInEvenInt_iff]
  rintro ⟨q, hq⟩
  have hval : (m + m) * 2 - 2 = 8 * q := hq
  omega

/-- Concrete non-unital diamond ring isomorphism `6ℤ ⧸ (8ℤ)|_{6ℤ} ≃+* 2ℤ ⧸ 8ℤ` between genuinely
non-unital rings lacking multiplicative identities. -/
noncomputable def sixSubringQuotientEightIdealEquiv :
    (sixSubringInEvenInt ⧸
      eightIdealInEvenInt.comap (NonUnitalSubringClass.subtype sixSubringInEvenInt)) ≃+*
      (evenInt ⧸ eightIdealInEvenInt) :=
  quotientInfEquivOfSupEqTop sixSubring_sup_eightIdeal_eq_top

/-- Unfolding equation for `NonUnitalSubring.sixSubringQuotientEightIdealEquiv`. -/
theorem sixSubringQuotientEightIdealEquiv_def :
    sixSubringQuotientEightIdealEquiv =
      quotientInfEquivOfSupEqTop sixSubring_sup_eightIdeal_eq_top := rfl

/-- Evaluating `sixSubringQuotientEightIdealEquiv` on the coset of `s : sixSubringInEvenInt` yields
`TwoSidedIdeal.Quotient.mk eightIdealInEvenInt s`. -/
@[simp, grind =] theorem sixSubringQuotientEightIdealEquiv_mk (s : sixSubringInEvenInt) :
    sixSubringQuotientEightIdealEquiv
      (TwoSidedIdeal.Quotient.mk
        (eightIdealInEvenInt.comap (NonUnitalSubringClass.subtype sixSubringInEvenInt)) s) =
      TwoSidedIdeal.Quotient.mk eightIdealInEvenInt s :=
  quotientInfEquivOfSupEqTop_mk sixSubring_sup_eightIdeal_eq_top s

/-- Evaluating `sixSubringQuotientEightIdealEquiv.symm` on the coset of `s : sixSubringInEvenInt`
in `2ℤ ⧸ 8ℤ` recovers its coset in `6ℤ ⧸ (8ℤ)|_{6ℤ}`. -/
@[simp] theorem sixSubringQuotientEightIdealEquiv_symm_mk (s : sixSubringInEvenInt) :
    sixSubringQuotientEightIdealEquiv.symm
      (TwoSidedIdeal.Quotient.mk eightIdealInEvenInt s) =
      TwoSidedIdeal.Quotient.mk
        (eightIdealInEvenInt.comap (NonUnitalSubringClass.subtype sixSubringInEvenInt)) s :=
  quotientInfEquivOfSupEqTop_symm_mk sixSubring_sup_eightIdeal_eq_top s

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, the non-unital subring generated by the strictly
upper-triangular matrix unit `E_{0, 1} = Matrix.single 0 1 1` equals
`Matrix.strictlyUpperTriangular2Int`. -/
theorem closure_single_zero_one_eq_strictlyUpperTriangular2Int :
    NonUnitalSubring.closure {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)} =
      Matrix.strictlyUpperTriangular2Int := by
  refine le_antisymm ?_ fun M hM ↦ ?_
  · rw [closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Matrix.mem_strictlyUpperTriangular2Int_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp
  · obtain ⟨h00, h10, h11⟩ := Matrix.mem_strictlyUpperTriangular2Int_iff.mp hM
    have hEq : M = M 0 1 • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) := by
      ext i j; fin_cases i <;> fin_cases j
      · simpa using h00
      · simp
      · simpa using h10
      · simpa using h11
    exact hEq ▸ zsmul_mem (subset_closure rfl) (M 0 1)

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, the non-unital subring generated by the strictly
upper-triangular matrix unit `E_{0, 1} = Matrix.single 0 1 1` consists precisely of strictly
upper-triangular matrices. -/
theorem mem_closure_single_zero_one_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ∈ NonUnitalSubring.closure {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)} ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
  rw [closure_single_zero_one_eq_strictlyUpperTriangular2Int,
    Matrix.mem_strictlyUpperTriangular2Int_iff]

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, the two-sided ideal spanned by the single strictly
upper-triangular matrix unit `Matrix.single 0 1 1` is the entire matrix ring `⊤`. -/
theorem twoSidedIdeal_span_single_zero_one_eq_top :
    TwoSidedIdeal.span {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)} = ⊤ := by
  apply TwoSidedIdeal.eq_top
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let I := TwoSidedIdeal.span {E01}
  have h01 : E01 ∈ I := TwoSidedIdeal.subset_span rfl
  have h00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) ∈ I := by
    have hmul : E01 * E10 = Matrix.single 0 0 1 := by simp [E01, E10]
    exact hmul ▸ I.mul_mem_right E01 E10 h01
  have h11 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℤ) ∈ I := by
    have hmul : E10 * E01 = Matrix.single 1 1 1 := by simp [E01, E10]
    exact hmul ▸ I.mul_mem_left E10 E01 h01
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  exact hone ▸ I.add_mem h00 h11

/-- Strict inclusion between the non-unital subring generated by `Matrix.single 0 1 1` and the
underlying non-unital subring of the two-sided ideal generated by `Matrix.single 0 1 1` inside
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem closure_single_zero_one_lt_span_toNonUnitalSubring :
    NonUnitalSubring.closure {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)} <
      (TwoSidedIdeal.span {Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)}).toNonUnitalSubring := by
  rw [closure_single_zero_one_eq_strictlyUpperTriangular2Int,
    twoSidedIdeal_span_single_zero_one_eq_top, TwoSidedIdeal.toNonUnitalSubring_top]
  exact Matrix.strictlyUpperTriangular2Int_lt_idealizer.trans_le le_top

end Witnesses

end NonUnitalSubring
