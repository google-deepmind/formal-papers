module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import TauCeti.Algebra.Ring.Semireal

import PaperLib.Algebra.Ring.FormallyRealSign
import PaperLib.FieldTheory.IsRealClosed.RealClosure

/-!
# Set-Theoretic Field Orderings, Euclidean Fields, and Quadratic Closure

This module develops set-theoretic field orderings, quadratically closed fields, formally real
algebraically maximal fields, and Euclidean fields together with their intrinsic linear order and
Lam's unique-ordering Pythagorean characterization:

1. **Set-theoretic field orderings (`PaperLib.Field.IsSetOrdering`)**: formalizes Lam's five-axiom
   definition (`S ⊊ F` containing squares, closed under `+` and `*`, `S ∪ -S = F`,
   `S ∩ -S = {0}`), proves `-1 ∉ S` and `ΣF² ⊆ S`, builds
   `PaperLib.Field.setOrderingEquivSubsemiring` and `PaperLib.RingEquiv.setOrderingEquiv`, and
   characterizes formal reality via `PaperLib.Field.IsSetOrdering`.
2. **Quadratically closed, Euclidean, and maximally formally real fields**: defines
   `PaperLib.Field.IsQuadraticallyClosed`, `PaperLib.Field.IsFormallyRealAlgebraicallyMaximal`,
   and `PaperLib.Field.IsEuclideanField`, constructs the canonical linear order
   `PaperLib.Field.IsEuclideanField.linearOrder`
   (`PaperLib.Field.IsEuclideanField.linearOrder_unique`), proves Lam's five-way characterization
   `PaperLib.Field.isEuclideanField_tfae`, and equates formal-real algebraic maximality with
   `IsRealClosed` (`PaperLib.Field.IsEuclideanField.of_isRealClosed`).

## Main declarations

- `PaperLib.Field.IsSetOrdering`, `PaperLib.Field.isSetOrdering_iff`,
  `PaperLib.Field.IsSetOrdering.neg_one_notMem`,
  `PaperLib.Field.IsSetOrdering.eq_sq_add_neg_one_mul_sq`,
  `PaperLib.Field.IsSetOrdering.toSubsemiring`, `PaperLib.Field.IsSetOrdering.image`,
  `PaperLib.Subsemiring.IsOrdering.isSetOrdering`, `PaperLib.Field.setOrderingEquivSubsemiring`,
  `PaperLib.RingEquiv.setOrderingEquiv`,
  `PaperLib.Field.isFormallyReal_iff_nonempty_isSetOrdering`,
  `PaperLib.Field.isFormallyReal_iff_nonempty_isOrdering`.
- `PaperLib.Field.IsQuadraticallyClosed`, `PaperLib.Field.isQuadraticallyClosed_iff`,
  `PaperLib.Field.isQuadraticallyClosed_iff_range_sq_eq_univ`,
  `PaperLib.RingEquiv.isQuadraticallyClosed`, `PaperLib.RingEquiv.isQuadraticallyClosed_iff`.
- `PaperLib.Field.IsFormallyRealAlgebraicallyMaximal`,
  `PaperLib.Field.isFormallyRealAlgebraicallyMaximal_iff`,
  `PaperLib.Field.isFormallyRealAlgebraicallyMaximal_iff_isRealClosed`,
  `PaperLib.RingEquiv.isFormallyRealAlgebraicallyMaximal`,
  `PaperLib.RingEquiv.isFormallyRealAlgebraicallyMaximal_iff`.
- `PaperLib.Field.IsEuclideanField`, `PaperLib.Field.isEuclideanField_iff`,
  `PaperLib.Field.isEuclideanField_iff_units`, `PaperLib.Field.isEuclideanField_tfae`,
  `PaperLib.Field.isEuclideanField_iff_isPythagorean_and_unique_isSetOrdering`,
  `PaperLib.Field.isEuclideanField_iff_isPythagorean_and_unique_isOrdering`,
  `PaperLib.Field.IsEuclideanField.linearOrder`,
  `PaperLib.Field.IsEuclideanField.isStrictOrderedRing`,
  `PaperLib.Field.IsEuclideanField.linearOrder_unique`,
  `PaperLib.Field.IsEuclideanField.isPythagorean`,
  `PaperLib.Field.IsEuclideanField.of_isRealClosed`,
  `PaperLib.RingEquiv.isEuclideanField`, `PaperLib.RingEquiv.isEuclideanField_iff`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  Amer. Math. Soc. (2005), `doi:10.1090/gsm/067`.
* T. Y. Lam, *An introduction to real algebra*, Rocky Mountain J. Math. 14 (1984), no. 4,
  767–814, `doi:10.1216/rmj-1984-14-4-767`.
* E. Artin & O. Schreier, *Algebraische Konstruktion reeller Körper*, Abh. Math. Sem. Univ.
  Hamburg 5 (1927), 85–99, `doi:10.1007/bf02952512`.
* Priyabrata Mandal, Sajad A. Sheikh, *An Algebraic Approach to the Fundamental Theorem of
  Algebra*, arXiv:2608.19256 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

universe u v

namespace PaperLib

/-! ### 1. Set-theoretic field orderings and bijection with subsemiring orderings -/

namespace Field

/-- A set-theoretic ordering on a field `F`: a proper subset `S ⊊ F` containing all squares, closed
under addition and multiplication, and satisfying `S ∪ (-S) = F` and `S ∩ (-S) = {0}`. -/
structure IsSetOrdering {F : Type*} [Field F] (S : Set F) : Prop where
  /-- `S` is a proper subset of `F`. -/
  ne_univ : S ≠ Set.univ
  /-- `S` contains every square `x ^ 2` for `x : F`. -/
  sq_mem : ∀ x : F, x ^ 2 ∈ S
  /-- `S` is closed under addition. -/
  add_mem : ∀ {x y : F}, x ∈ S → y ∈ S → x + y ∈ S
  /-- `S` is closed under multiplication. -/
  mul_mem : ∀ {x y : F}, x ∈ S → y ∈ S → x * y ∈ S
  /-- `S ∪ (-S)` covers `F`. -/
  union_neg : S ∪ (-S) = Set.univ
  /-- `S ∩ (-S)` equals `{0}`. -/
  inter_neg : S ∩ (-S) = {(0 : F)}

/-- Unpacking characterization of `PaperLib.Field.IsSetOrdering S`. -/
@[grind =]
theorem isSetOrdering_iff {F : Type*} [Field F] {S : Set F} :
    IsSetOrdering S ↔
      S ≠ Set.univ ∧ (∀ x : F, x ^ 2 ∈ S) ∧ (∀ {x y : F}, x ∈ S → y ∈ S → x + y ∈ S) ∧
        (∀ {x y : F}, x ∈ S → y ∈ S → x * y ∈ S) ∧
        S ∪ (-S) = Set.univ ∧ S ∩ (-S) = {(0 : F)} :=
  ⟨fun h ↦ ⟨h.ne_univ, h.sq_mem, @h.add_mem, @h.mul_mem, h.union_neg, h.inter_neg⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, @h3, @h4, h5, h6⟩⟩

namespace IsSetOrdering

variable {F : Type*} [Field F] {S : Set F}

/-- Zero belongs to every set-theoretic ordering `S`. -/
theorem zero_mem (hS : IsSetOrdering S) : (0 : F) ∈ S := by
  simpa only [zero_pow two_ne_zero] using hS.sq_mem 0

/-- One belongs to every set-theoretic ordering `S`. -/
theorem one_mem (hS : IsSetOrdering S) : (1 : F) ∈ S := by
  simpa only [one_pow] using hS.sq_mem 1

/-- Every square `IsSquare x` belongs to `S`. -/
theorem mem_of_isSquare (hS : IsSetOrdering S) {x : F} (hx : IsSquare x) : x ∈ S := by
  obtain ⟨r, rfl⟩ := hx
  simpa only [sq] using hS.sq_mem r

/-- For every `x : F`, either `x ∈ S` or `-x ∈ S`. -/
theorem mem_or_neg_mem (hS : IsSetOrdering S) (x : F) : x ∈ S ∨ -x ∈ S := by
  have hx : x ∈ S ∪ (-S) := hS.union_neg.symm ▸ Set.mem_univ x
  simpa only [Set.mem_union, Set.mem_neg] using hx

/-- If both `x` and `-x` lie in `S`, then `x = 0`. -/
theorem eq_zero_of_mem_of_neg_mem (hS : IsSetOrdering S) {x : F} (hx : x ∈ S) (hnx : -x ∈ S) :
    x = 0 := by
  have hmem : x ∈ S ∩ (-S) := ⟨hx, by simpa only [Set.mem_neg, neg_neg] using hnx⟩
  rw [hS.inter_neg, Set.mem_singleton_iff] at hmem
  exact hmem

/-- `-1` never belongs to a set-theoretic ordering `S`. -/
theorem neg_one_notMem (hS : IsSetOrdering S) : (-1 : F) ∉ S := fun hneg ↦
  one_ne_zero (hS.eq_zero_of_mem_of_neg_mem hS.one_mem (by simpa using hneg))

/-- Explicit characteristic-`≠ 2` identity `x = ((x + 1)/2)² + (-1) * ((x - 1)/2)²` witnessing
that `-1 ∈ S` would force `S = Set.univ`. -/
theorem eq_sq_add_neg_one_mul_sq [Invertible (2 : F)] (x : F) :
    x = ((x + 1) * ⅟(2 : F)) ^ 2 + (-1) * ((x - 1) * ⅟(2 : F)) ^ 2 := by
  have h2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
  calc x = x * ((2 : F) * ⅟(2 : F)) ^ 2 := by rw [h2, one_pow, mul_one]
    _ = ((x + 1) * ⅟(2 : F)) ^ 2 + (-1) * ((x - 1) * ⅟(2 : F)) ^ 2 := by ring

/-- Characteristic-`≠ 2` proof of `-1 ∉ S` directly from `eq_sq_add_neg_one_mul_sq`. -/
theorem neg_one_notMem_of_invertible_two (hS : IsSetOrdering S) [Invertible (2 : F)] :
    (-1 : F) ∉ S := by
  intro hneg
  apply hS.ne_univ
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [eq_sq_add_neg_one_mul_sq x]
  exact hS.add_mem (hS.sq_mem _) (hS.mul_mem hneg (hS.sq_mem _))

/-- Every sum of squares in `F` lies in `S`. -/
theorem mem_of_isSumSq (hS : IsSetOrdering S) {x : F} (hx : IsSumSq x) : x ∈ S := by
  induction hx using IsSumSq.rec' with
  | zero => exact hS.zero_mem
  | sq_add ha _ ih => exact hS.add_mem (hS.mem_of_isSquare ha) ih

/-- `(Subsemiring.sumSq F : Set F) ⊆ S` for every set-theoretic ordering `S`. -/
theorem sumSq_subset (hS : IsSetOrdering S) : (Subsemiring.sumSq F : Set F) ⊆ S := fun _ hx ↦
  hS.mem_of_isSumSq (Subsemiring.mem_sumSq.mp hx)

/-- The `Subsemiring F` underlying a set-theoretic ordering `S`. -/
@[expose]
def toSubsemiring (hS : IsSetOrdering S) : Subsemiring F where
  carrier := S
  zero_mem' := hS.zero_mem
  one_mem' := hS.one_mem
  add_mem' := hS.add_mem
  mul_mem' := hS.mul_mem

/-- Coercing `hS.toSubsemiring` back to `Set F` recovers `S`. -/
@[simp]
theorem coe_toSubsemiring (hS : IsSetOrdering S) : (hS.toSubsemiring : Set F) = S := rfl

/-- Membership in `hS.toSubsemiring` coincides with membership in `S`. -/
@[simp]
theorem mem_toSubsemiring (hS : IsSetOrdering S) {x : F} : x ∈ hS.toSubsemiring ↔ x ∈ S := Iff.rfl

/-- The subsemiring `hS.toSubsemiring` is a `Subsemiring.IsOrdering` on `F`. -/
theorem isOrdering_toSubsemiring (hS : IsSetOrdering S) : hS.toSubsemiring.IsOrdering := by
  have hpre : hS.toSubsemiring.IsPreordering :=
    { mem_of_isSquare := fun {_} hx ↦ hS.mem_of_isSquare hx
      neg_one_notMem := hS.neg_one_notMem }
  exact hpre.isOrdering_of_isSpanning (Subsemiring.isSpanning_def.mpr hS.mem_or_neg_mem)

/-- Set image of a set-theoretic ordering along a field ring equivalence is a set ordering. -/
theorem image {E : Type*} [Field E] (e : F ≃+* E) (hS : IsSetOrdering S) :
    IsSetOrdering (e '' S) where
  ne_univ h := hS.ne_univ <| by
    ext x
    simp only [Set.mem_univ, iff_true]
    rcases (h ▸ Set.mem_univ (e x) : e x ∈ e '' S) with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  sq_mem y := ⟨e.symm y ^ 2, hS.sq_mem _, by simp⟩
  add_mem := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, hS.add_mem ha hb, map_add e a b⟩
  mul_mem := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, hS.mul_mem ha hb, map_mul e a b⟩
  union_neg := by
    ext y
    simp only [Set.mem_union, Set.mem_image, Set.mem_neg, Set.mem_univ, iff_true]
    rcases hS.mem_or_neg_mem (e.symm y) with h | h
    · exact .inl ⟨e.symm y, h, by simp⟩
    · exact .inr ⟨-e.symm y, h, by simp⟩
  inter_neg := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_neg, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨0, hS.zero_mem, map_zero e⟩, ⟨0, hS.zero_mem, by simp⟩⟩⟩
    rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hb' : -a ∈ S := e.injective (hba.trans (map_neg e a).symm) ▸ hb
    rw [hS.eq_zero_of_mem_of_neg_mem ha hb', map_zero]

end IsSetOrdering

end Field

section OrderingBijection

variable {F : Type*} [Field F]

namespace Subsemiring.IsOrdering

/-- Every `_root_.Subsemiring.IsOrdering` on a field `F` induces a set-theoretic ordering
`PaperLib.Field.IsSetOrdering` on its underlying carrier set. -/
theorem isSetOrdering {P : _root_.Subsemiring F} (hP : _root_.Subsemiring.IsOrdering P) :
    Field.IsSetOrdering (P : Set F) where
  ne_univ h := hP.isPreordering.neg_one_notMem (SetLike.mem_coe.mp (h ▸ Set.mem_univ (-1)))
  sq_mem x := hP.isPreordering.pow_two_mem x
  add_mem ha hb := P.add_mem ha hb
  mul_mem ha hb := P.mul_mem ha hb
  union_neg := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_neg, Set.mem_univ, iff_true]
    exact _root_.Subsemiring.isSpanning_def.mp hP.isSpanning x
  inter_neg := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_neg, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hnx⟩ ↦ hP.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hx hnx,
      fun hx ↦ hx ▸ ⟨P.zero_mem, by simp⟩⟩

end Subsemiring.IsOrdering

namespace Field

/-- Canonical bijection
`{S : Set F // PaperLib.Field.IsSetOrdering S} ≃ {P : Subsemiring F // P.IsOrdering}`
between set-theoretic field orderings and ring orderings on `F`. -/
@[expose]
def setOrderingEquivSubsemiring :
    {S : Set F // IsSetOrdering S} ≃ {P : _root_.Subsemiring F // P.IsOrdering} where
  toFun S := ⟨S.property.toSubsemiring, S.property.isOrdering_toSubsemiring⟩
  invFun P := ⟨(P.val : Set F), Subsemiring.IsOrdering.isSetOrdering P.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (SetLike.coe_injective rfl)

/-- Applying `PaperLib.Field.setOrderingEquivSubsemiring` yields the underlying `Subsemiring`. -/
@[simp]
theorem setOrderingEquivSubsemiring_apply (S : {S : Set F // IsSetOrdering S}) :
    ((setOrderingEquivSubsemiring S).val : Set F) = S.val := rfl

/-- Applying the inverse of `PaperLib.Field.setOrderingEquivSubsemiring` recovers the underlying
`Set F`. -/
@[simp]
theorem setOrderingEquivSubsemiring_symm_apply (P : {P : _root_.Subsemiring F // P.IsOrdering}) :
    (setOrderingEquivSubsemiring.symm P).val = (P.val : Set F) := rfl

end Field

namespace RingEquiv

/-- Equivalence transporting `PaperLib.Field.IsSetOrdering` across a field ring equivalence. -/
@[expose]
def setOrderingEquiv {E : Type*} [Field E] (e : F ≃+* E) :
    {S : Set F // Field.IsSetOrdering S} ≃ {S' : Set E // Field.IsSetOrdering S'} where
  toFun S := ⟨e '' S.val, S.property.image e⟩
  invFun S' := ⟨e.symm '' S'.val, S'.property.image e.symm⟩
  left_inv S := Subtype.ext <| by ext x; simp
  right_inv S' := Subtype.ext <| by ext y; simp

/-- Applying `PaperLib.RingEquiv.setOrderingEquiv` computes the image under `e`. -/
@[simp]
theorem setOrderingEquiv_apply {E : Type*} [Field E] (e : F ≃+* E)
    (S : {S : Set F // Field.IsSetOrdering S}) :
    (setOrderingEquiv e S).val = e '' S.val := rfl

/-- Applying the inverse of `PaperLib.RingEquiv.setOrderingEquiv` computes the image under
`e.symm`. -/
@[simp]
theorem setOrderingEquiv_symm_apply {E : Type*} [Field E] (e : F ≃+* E)
    (S' : {S' : Set E // Field.IsSetOrdering S'}) :
    ((setOrderingEquiv e).symm S').val = e.symm '' S'.val := rfl

/-- The identity ring equivalence induces the identity equivalence on set-theoretic orderings. -/
@[simp]
theorem setOrderingEquiv_refl :
    setOrderingEquiv (_root_.RingEquiv.refl F) =
      Equiv.refl {S : Set F // Field.IsSetOrdering S} := by
  ext S x; simp

/-- Composition of ring equivalences induces composition on set-theoretic orderings. -/
@[simp]
theorem setOrderingEquiv_trans {E K : Type*} [Field E] [Field K]
    (e₁ : F ≃+* E) (e₂ : E ≃+* K) :
    setOrderingEquiv (e₁.trans e₂) =
      (setOrderingEquiv e₁).trans (setOrderingEquiv e₂) := by
  ext S z; simp [Set.image_image]

end RingEquiv

namespace Field

/-- `-1` does not belong to `Subsemiring.sumSq F` in any formally real field `F`. -/
theorem neg_one_notMem_sumSq [IsFormallyReal F] :
    (-1 : F) ∉ (_root_.Subsemiring.sumSq F : Set F) := by
  have hsr : IsSemireal F := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
  simpa only [SetLike.mem_coe, _root_.Subsemiring.mem_sumSq] using hsr.not_isSumSq_neg_one F

/-- A field `F` is formally real if and only if `-1 ∉ (Subsemiring.sumSq F : Set F)`. -/
theorem isFormallyReal_iff_neg_one_notMem_sumSq :
    IsFormallyReal F ↔ (-1 : F) ∉ (_root_.Subsemiring.sumSq F : Set F) := by
  rw [_root_.Field.isFormallyReal_iff_isSemireal, isSemireal_iff_not_isSumSq_neg_one,
    SetLike.mem_coe, _root_.Subsemiring.mem_sumSq]

/-- A field `F` is formally real if and only if it admits at least one ring ordering. -/
theorem isFormallyReal_iff_nonempty_isOrdering :
    IsFormallyReal F ↔ Nonempty {P : _root_.Subsemiring F // P.IsOrdering} := by
  refine ⟨fun _ ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
  · have hsr : IsSemireal F := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
    obtain ⟨P, -, hP⟩ := (_root_.Subsemiring.IsPreordering.sumSq (R := F)).exists_le_isOrdering
    exact ⟨⟨P, hP⟩⟩
  · refine isFormallyReal_iff_neg_one_notMem_sumSq.mpr fun hmem ↦ ?_
    exact hP.isPreordering.neg_one_notMem (hP.isPreordering.sumSq_le hmem)

/-- A field `F` is formally real if and only if it admits at least one set-theoretic ordering. -/
theorem isFormallyReal_iff_nonempty_isSetOrdering :
    IsFormallyReal F ↔ Nonempty {S : Set F // IsSetOrdering S} :=
  isFormallyReal_iff_nonempty_isOrdering.trans
    (Equiv.nonempty_congr setOrderingEquivSubsemiring.symm)

end Field

end OrderingBijection

/-! ### 2. Quadratically closed, Euclidean, and maximally formally real fields -/

namespace Field

/-- A field `F` is *quadratically closed* if every element of `F` is a square (`F² = F`). -/
class IsQuadraticallyClosed (F : Type*) [Field F] : Prop where
  /-- Every element of `F` is a square. -/
  isSquare : ∀ x : F, IsSquare x

/-- Unpacking characterization of `PaperLib.Field.IsQuadraticallyClosed F`. -/
@[grind =]
theorem isQuadraticallyClosed_iff {F : Type*} [Field F] :
    IsQuadraticallyClosed F ↔ ∀ x : F, IsSquare x :=
  ⟨fun h ↦ h.isSquare, fun h ↦ ⟨h⟩⟩

/-- A field `F` is quadratically closed if and only if `F² = Set.univ`. -/
theorem isQuadraticallyClosed_iff_range_sq_eq_univ {F : Type*} [Field F] :
    IsQuadraticallyClosed F ↔ Set.range (fun x : F ↦ x ^ 2) = Set.univ := by
  rw [isQuadraticallyClosed_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun y ↦ ?_
  simp only [Set.mem_range, IsSquare, pow_two]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

namespace IsQuadraticallyClosed

/-- Every algebraically closed field is quadratically closed. -/
instance of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F] : IsQuadraticallyClosed F where
  isSquare x := IsAlgClosed.isSquare x

/-- No quadratically closed field is formally real (since `-1` is a square). -/
theorem not_isFormallyReal {F : Type*} [Field F] [IsQuadraticallyClosed F] :
    ¬ IsFormallyReal F := fun _ ↦
  (_root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance).not_isSumSq_neg_one F
    (IsQuadraticallyClosed.isSquare (-1 : F)).isSumSq

end IsQuadraticallyClosed

end Field

namespace RingEquiv

/-- Transport `PaperLib.Field.IsQuadraticallyClosed` along a ring equivalence of fields. -/
theorem isQuadraticallyClosed {F E : Type*} [Field F] [Field E]
    [Field.IsQuadraticallyClosed F] (e : F ≃+* E) : Field.IsQuadraticallyClosed E where
  isSquare y := by
    simpa only [_root_.RingEquiv.apply_symm_apply] using
      (Field.IsQuadraticallyClosed.isSquare (e.symm y)).map e

/-- A ring equivalence between two fields preserves and reflects
`PaperLib.Field.IsQuadraticallyClosed`. -/
theorem isQuadraticallyClosed_iff {F E : Type*} [Field F] [Field E]
    (e : F ≃+* E) : Field.IsQuadraticallyClosed F ↔ Field.IsQuadraticallyClosed E :=
  ⟨fun _ ↦ isQuadraticallyClosed e, fun _ ↦ isQuadraticallyClosed e.symm⟩

end RingEquiv

namespace Field

/-- A field `F` is *formally real algebraically maximal* if it is formally real and admits no
proper algebraic field extension `K / F` that is formally real. -/
class IsFormallyRealAlgebraicallyMaximal (F : Type u) [Field F] : Prop extends
    IsFormallyReal F where
  /-- Any formally real algebraic extension `K / F` has surjective `algebraMap F K`. -/
  surjective_of_isAlgebraic_of_isFormallyReal :
    ∀ (K : Type u) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K],
      IsFormallyReal K → Function.Surjective (algebraMap F K)

/-- Unpacking characterization of `PaperLib.Field.IsFormallyRealAlgebraicallyMaximal F`. -/
@[grind =]
theorem isFormallyRealAlgebraicallyMaximal_iff (F : Type u) [Field F] :
    IsFormallyRealAlgebraicallyMaximal F ↔
      IsFormallyReal F ∧ ∀ (K : Type u) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K],
        IsFormallyReal K → Function.Surjective (algebraMap F K) :=
  ⟨fun h ↦ ⟨h.toIsFormallyReal, h.surjective_of_isAlgebraic_of_isFormallyReal⟩,
    fun ⟨_, hmax⟩ ↦ ⟨hmax⟩⟩

/-- Equivalence between universal `Type u` algebraic maximality and intermediate fields inside
`AlgebraicClosure F`. -/
theorem isFormallyRealAlgebraicallyMaximal_iff_forall_intermediateField (F : Type u) [Field F] :
    IsFormallyRealAlgebraicallyMaximal F ↔
      IsFormallyReal F ∧
        ∀ K : IntermediateField F (AlgebraicClosure F), IsFormallyReal K → K = ⊥ := by
  refine ⟨fun h ↦ ⟨h.toIsFormallyReal, fun K hK ↦ ?_⟩, fun ⟨_, hmax⟩ ↦ ?_⟩
  · have hsurj := h.surjective_of_isAlgebraic_of_isFormallyReal K hK
    ext x
    rw [IntermediateField.mem_bot]
    refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ K.algebraMap_mem r⟩
    obtain ⟨r, hr⟩ := hsurj ⟨x, hx⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  · have : IsSemireal F := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
    have hrc : IsRealClosed F := IsRealClosed.of_maximal_isSemireal fun K _ ↦
      hmax K (_root_.Field.isFormallyReal_iff_isSemireal.mpr inferInstance)
    refine ⟨fun K _ _ _ _ ↦ ?_⟩
    have : IsSemireal K := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
    exact IsRealClosed.surjective_algebraMap_of_isAlgebraic_of_isSemireal

/-- A field `F` is formally real algebraically maximal if and only if `F` is real closed. -/
theorem isFormallyRealAlgebraicallyMaximal_iff_isRealClosed (F : Type u) [Field F] :
    IsFormallyRealAlgebraicallyMaximal F ↔ IsRealClosed F := by
  rw [isFormallyRealAlgebraicallyMaximal_iff_forall_intermediateField]
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsSemireal F := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
    exact IsRealClosed.of_maximal_isSemireal fun K _ ↦
      hmax K (_root_.Field.isFormallyReal_iff_isSemireal.mpr inferInstance)
  · refine ⟨_root_.Field.isFormallyReal_iff_isSemireal.mpr inferInstance, fun K _ ↦ ?_⟩
    have : IsSemireal K := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
    exact IsRealClosed.eq_bot_of_isSemireal K

/-- In any formally real algebraically maximal field `F`, every formally real algebraic extension
`K / F` in any universe satisfies `Function.Surjective (algebraMap F K)`. -/
theorem IsFormallyRealAlgebraicallyMaximal.surjective_algebraMap {F : Type u} {K : Type v}
    [Field F] [IsFormallyRealAlgebraicallyMaximal F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsFormallyReal K] :
    Function.Surjective (algebraMap F K) := by
  have : IsRealClosed F := (isFormallyRealAlgebraicallyMaximal_iff_isRealClosed F).mp inferInstance
  have : IsSemireal K := _root_.Field.isFormallyReal_iff_isSemireal.mp inferInstance
  exact IsRealClosed.surjective_algebraMap_of_isAlgebraic_of_isSemireal

/-- Every real closed field is formally real algebraically maximal. -/
theorem IsFormallyRealAlgebraicallyMaximal.of_isRealClosed {F : Type*} [Field F] [IsRealClosed F] :
    IsFormallyRealAlgebraicallyMaximal F :=
  (isFormallyRealAlgebraicallyMaximal_iff_isRealClosed F).mpr inferInstance

end Field

namespace RingEquiv

/-- Transport `PaperLib.Field.IsFormallyRealAlgebraicallyMaximal` along a ring equivalence of
fields. -/
theorem isFormallyRealAlgebraicallyMaximal {F E : Type*} [Field F] [Field E]
    [Field.IsFormallyRealAlgebraicallyMaximal F] (e : F ≃+* E) :
    Field.IsFormallyRealAlgebraicallyMaximal E := by
  have : IsRealClosed F :=
    (Field.isFormallyRealAlgebraicallyMaximal_iff_isRealClosed F).mp inferInstance
  have : IsRealClosed E := e.isRealClosed
  exact Field.IsFormallyRealAlgebraicallyMaximal.of_isRealClosed

/-- A ring equivalence preserves and reflects
`PaperLib.Field.IsFormallyRealAlgebraicallyMaximal`. -/
theorem isFormallyRealAlgebraicallyMaximal_iff {F E : Type*} [Field F] [Field E]
    (e : F ≃+* E) :
    Field.IsFormallyRealAlgebraicallyMaximal F ↔ Field.IsFormallyRealAlgebraicallyMaximal E :=
  ⟨fun _ ↦ isFormallyRealAlgebraicallyMaximal e,
    fun _ ↦ isFormallyRealAlgebraicallyMaximal e.symm⟩

end RingEquiv

namespace Field

/-- A field `E` is *Euclidean* if it is formally real and every element or its negative is a square
(`Eˣ = Eˣ² ∪ (-Eˣ²)`). -/
class IsEuclideanField (E : Type*) [Field E] : Prop extends IsFormallyReal E where
  /-- For every `x : E`, either `x` or `-x` is a square. -/
  isSquare_or_isSquare_neg (x : E) : IsSquare x ∨ IsSquare (-x)

/-- Unpacking characterization of `PaperLib.Field.IsEuclideanField E`. -/
@[grind =]
theorem isEuclideanField_iff {E : Type*} [Field E] :
    IsEuclideanField E ↔ IsFormallyReal E ∧ ∀ x : E, IsSquare x ∨ IsSquare (-x) :=
  ⟨fun h ↦ ⟨h.toIsFormallyReal, h.isSquare_or_isSquare_neg⟩, fun ⟨_, hsq⟩ ↦ ⟨hsq⟩⟩

/-- Unit-coset characterization of Euclidean fields: `E` is Euclidean iff `E` is formally real and
`∀ u : Eˣ, IsSquare u ∨ IsSquare (-u)` (literally `Eˣ = Eˣ² ∪ (-Eˣ²)`). -/
theorem isEuclideanField_iff_units {E : Type*} [Field E] :
    IsEuclideanField E ↔ IsFormallyReal E ∧ ∀ u : Eˣ, IsSquare u ∨ IsSquare (-u) := by
  rw [isEuclideanField_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · rw [← Units.isSquare_coe_iff, ← Units.isSquare_coe_iff, Units.val_neg]
    exact h u
  · by_cases hx : x = 0
    · exact .inl (hx ▸ IsSquare.zero)
    · have hu := h (Units.mk0 x hx)
      rwa [← Units.isSquare_coe_iff, ← Units.isSquare_coe_iff, Units.val_neg, Units.val_mk0] at hu

namespace IsEuclideanField

section CoreProperties

variable {E : Type*} [Field E] [IsEuclideanField E]

/-- Every Euclidean field has characteristic zero. -/
theorem charZero : CharZero E := inferInstance

/-- In a Euclidean field, `-1` is not a square. -/
theorem not_isSquare_neg_one : ¬ IsSquare (-1 : E) :=
  fun h ↦ IsSemireal.not_isSumSq_neg_one E h.isSumSq

/-- If `-x` is not a square in a Euclidean field, then `x` is a square. -/
theorem isSquare_of_not_isSquare_neg {x : E} (hx : ¬ IsSquare (-x)) : IsSquare x :=
  (isSquare_or_isSquare_neg x).resolve_right hx

/-- If `x` is not a square in a Euclidean field, then `-x` is a square. -/
theorem isSquare_neg_of_not_isSquare {x : E} (hx : ¬ IsSquare x) : IsSquare (-x) :=
  (isSquare_or_isSquare_neg x).resolve_left hx

/-- Every Euclidean field is Pythagorean (`a^2 + b^2` is always a square). -/
theorem isPythagorean : IsPythagorean E where
  add_sq_isSquare a b := by
    by_cases ha : a = 0
    · rw [ha, zero_pow two_ne_zero, zero_add]
      exact ⟨b, by simp [pow_two]⟩
    · by_contra hnot
      obtain ⟨c, hc⟩ := isSquare_neg_of_not_isSquare hnot
      have hzero : 1 ^ 2 + (b * a⁻¹) ^ 2 + (c * a⁻¹) ^ 2 = 0 := by
        have hsum : a ^ 2 + b ^ 2 + c * c = 0 := by linear_combination -hc
        field_simp
        linear_combination hsum
      have hsumsq : IsSumSq ((b * a⁻¹) ^ 2 + (c * a⁻¹) ^ 2) := by
        simpa only [pow_two] using
          (IsSquare.mul_self (b * a⁻¹)).isSumSq.add (IsSquare.mul_self (c * a⁻¹)).isSumSq
      have h10 : 1 + ((b * a⁻¹) ^ 2 + (c * a⁻¹) ^ 2) = 0 := by linear_combination hzero
      exact IsSumSq.one_add_ne_zero hsumsq h10

/-- In a Euclidean field, every sum of squares is a square. -/
theorem isSquare_of_isSumSq {x : E} (hx : IsSumSq x) : IsSquare x :=
  have := isPythagorean (E := E)
  isPythagorean_iff_forall_isSumSq_isSquare.mp inferInstance x hx

/-- In a Euclidean field, sums of squares coincide with squares. -/
@[simp, grind =]
theorem isSumSq_iff_isSquare {x : E} : IsSumSq x ↔ IsSquare x :=
  ⟨isSquare_of_isSumSq, IsSquare.isSumSq⟩

/-- An element of a Euclidean field `E` belongs to `Subsemiring.sumSq E` iff it is a square. -/
theorem mem_sumSq_iff_isSquare {x : E} : x ∈ _root_.Subsemiring.sumSq E ↔ IsSquare x :=
  _root_.Subsemiring.mem_sumSq.trans isSumSq_iff_isSquare

/-- The subsemiring `Subsemiring.sumSq E` of squares on a Euclidean field is a ring ordering. -/
theorem isOrdering_sumSq : (_root_.Subsemiring.sumSq E).IsOrdering :=
  (_root_.Subsemiring.IsPreordering.sumSq (R := E)).isOrdering_of_isSpanning <|
    _root_.Subsemiring.isSpanning_def.mpr fun x ↦ by
      simpa only [mem_sumSq_iff_isSquare] using isSquare_or_isSquare_neg x

/-- The set of squares `{x : E | IsSquare x}` is a set-theoretic ordering on `E`. -/
theorem isSetOrdering_squares : IsSetOrdering {x : E | IsSquare x} := by
  have heq : ({x : E | IsSquare x} : Set E) = (_root_.Subsemiring.sumSq E : Set E) :=
    Set.ext fun _ ↦ mem_sumSq_iff_isSquare.symm
  exact heq ▸ Subsemiring.IsOrdering.isSetOrdering isOrdering_sumSq

/-- Every ring preordering on a Euclidean field `E` coincides with `Subsemiring.sumSq E`. -/
theorem eq_sumSq_of_isPreordering {P : _root_.Subsemiring E} (hP : P.IsPreordering) :
    P = _root_.Subsemiring.sumSq E := by
  refine le_antisymm (fun x hx ↦ ?_) hP.sumSq_le
  rw [mem_sumSq_iff_isSquare]
  by_contra hnx
  have hneg : -x ∈ P := hP.mem_of_isSquare (isSquare_neg_of_not_isSquare hnx)
  have hx0 : x = 0 := hP.isPointed.eq_zero_of_mem_of_neg_mem hx hneg
  exact hnx (hx0 ▸ IsSquare.zero)

/-- Every ring ordering on a Euclidean field `E` coincides with `Subsemiring.sumSq E`. -/
theorem eq_sumSq_of_isOrdering {P : _root_.Subsemiring E} (hP : P.IsOrdering) :
    P = _root_.Subsemiring.sumSq E :=
  eq_sumSq_of_isPreordering hP.isPreordering

/-- Every set-theoretic ordering on a Euclidean field `E` coincides with
`(Subsemiring.sumSq E : Set E)`. -/
theorem eq_sumSq_of_isSetOrdering {S : Set E} (hS : IsSetOrdering S) :
    S = (_root_.Subsemiring.sumSq E : Set E) := by
  simpa only [IsSetOrdering.coe_toSubsemiring] using
    congrArg (fun P : _root_.Subsemiring E ↦ (P : Set E))
      (eq_sumSq_of_isOrdering hS.isOrdering_toSubsemiring)

/-- A Euclidean field `E` admits a unique ring ordering, namely `Subsemiring.sumSq E`. -/
instance instUniqueSubtypeIsOrdering : Unique {P : _root_.Subsemiring E // P.IsOrdering} where
  default := ⟨_root_.Subsemiring.sumSq E, isOrdering_sumSq⟩
  uniq P := Subtype.ext (eq_sumSq_of_isOrdering P.property)

/-- The unique ring ordering on a Euclidean field `E` has carrier `Subsemiring.sumSq E`. -/
@[simp]
theorem val_default_isOrdering :
    (default : {P : _root_.Subsemiring E // P.IsOrdering}).val = _root_.Subsemiring.sumSq E := rfl

/-- A Euclidean field `E` admits a unique set-theoretic ordering, namely `{x : E | IsSquare x}`. -/
instance instUniqueSubtypeIsSetOrdering : Unique {S : Set E // IsSetOrdering S} where
  default := ⟨(_root_.Subsemiring.sumSq E : Set E),
    Subsemiring.IsOrdering.isSetOrdering isOrdering_sumSq⟩
  uniq S := Subtype.ext (eq_sumSq_of_isSetOrdering S.property)

/-- The unique set-theoretic ordering on `E` has carrier `(Subsemiring.sumSq E : Set E)`. -/
@[simp]
theorem val_default_isSetOrdering :
    (default : {S : Set E // IsSetOrdering S}).val =
      (_root_.Subsemiring.sumSq E : Set E) := rfl

end CoreProperties

/-- The canonical strict-ordered-ring linear order on a Euclidean field `E`, defined by
`x ≤ y ↔ IsSquare (y - x)`. Declared as a `def` rather than an `instance` to avoid diamonds on
fields like `ℝ` carrying a native `LinearOrder`. -/
@[expose, instance_reducible]
noncomputable def linearOrder (E : Type*) [Field E] [IsEuclideanField E] : LinearOrder E where
  le x y := IsSquare (y - x)
  le_refl x := by simp
  le_trans x y z hxy hyz := by
    have hadd : IsSumSq ((z - y) + (y - x)) := hyz.isSumSq.add hxy.isSumSq
    rw [sub_add_sub_cancel] at hadd
    exact isSquare_of_isSumSq hadd
  le_antisymm x y hxy hyx := by
    have hp := (_root_.Subsemiring.IsPreordering.sumSq (R := E)).isPointed
    have h0 : y - x = 0 := hp.eq_zero_of_mem_of_neg_mem
      (mem_sumSq_iff_isSquare.mpr hxy)
      (mem_sumSq_iff_isSquare.mpr (by simpa only [neg_sub] using hyx))
    exact (sub_eq_zero.mp h0).symm
  le_total x y := by
    rcases isSquare_or_isSquare_neg (y - x) with h | h
    · exact .inl h
    · exact .inr (by simpa only [neg_sub] using h)
  toDecidableLE := fun _ _ ↦ Classical.propDecidable _

section CanonicalOrderAPI

variable {E : Type*} [Field E] [IsEuclideanField E]

/-- Definitional expansion of `PaperLib.Field.IsEuclideanField.linearOrder`. -/
theorem linearOrder_def (x y : E) : (linearOrder E).le x y = IsSquare (y - x) := rfl

/-- In `PaperLib.Field.IsEuclideanField.linearOrder E`, `x ≤ y` iff `IsSquare (y - x)`. -/
@[simp, grind =]
theorem linearOrder_le_iff {x y : E} : (linearOrder E).le x y ↔ IsSquare (y - x) := Iff.rfl

/-- In `PaperLib.Field.IsEuclideanField.linearOrder E`, `x < y` iff
`IsSquare (y - x) ∧ x ≠ y`. -/
@[simp, grind =]
theorem linearOrder_lt_iff {x y : E} :
    (linearOrder E).lt x y ↔ IsSquare (y - x) ∧ x ≠ y := by
  let := linearOrder E; change x < y ↔ IsSquare (y - x) ∧ x ≠ y; rw [lt_iff_le_and_ne]; rfl

end CanonicalOrderAPI

/-- Equipped with `PaperLib.Field.IsEuclideanField.linearOrder E`, any Euclidean field `E` is a
strictly ordered ring. -/
theorem isStrictOrderedRing (E : Type*) [Field E] [IsEuclideanField E] :
    @IsStrictOrderedRing E _ (linearOrder E).toPartialOrder := by
  let := linearOrder E
  have hadd : IsOrderedAddMonoid E :=
    { add_le_add_left := fun x y hxy c ↦ by
        have hxy' : IsSquare (y - x) := hxy
        change IsSquare ((y + c) - (x + c))
        simpa only [add_sub_add_right_eq_sub] using hxy' }
  have h01 : ZeroLEOneClass E := { zero_le_one := by change IsSquare ((1 : E) - 0); simp }
  have hord : IsOrderedRing E :=
    IsOrderedRing.of_mul_nonneg fun x y hx hy ↦ by
      have hx' : IsSquare x := by simpa only [sub_zero] using (show IsSquare (x - 0) from hx)
      have hy' : IsSquare y := by simpa only [sub_zero] using (show IsSquare (y - 0) from hy)
      change IsSquare (x * y - 0)
      simpa only [sub_zero] using hx'.mul hy'
  infer_instance

section OrderCompat

variable {E : Type*} [Field E] [IsEuclideanField E]

/-- In any compatible `LinearOrder E`, nonnegativity coincides with being a square. -/
theorem nonneg_iff_isSquare [LinearOrder E] [IsOrderedRing E] {x : E} : 0 ≤ x ↔ IsSquare x := by
  have : IsStrictOrderedRing E := inferInstance
  refine ⟨fun hx ↦ ?_, IsSquare.nonneg⟩
  by_contra hnx
  obtain ⟨r, hr⟩ := isSquare_neg_of_not_isSquare hnx
  have hneg : 0 ≤ -x := IsSquare.nonneg ⟨r, hr⟩
  have hx0 : x = 0 := le_antisymm (neg_nonneg.mp hneg) hx
  exact hnx (hx0 ▸ IsSquare.zero)

/-- In any compatible `LinearOrder E`, `x ≤ y ↔ IsSquare (y - x)`. -/
theorem le_iff_isSquare_sub [LinearOrder E] [IsOrderedRing E] {x y : E} :
    x ≤ y ↔ IsSquare (y - x) := by
  have : IsStrictOrderedRing E := inferInstance
  rw [← sub_nonneg, nonneg_iff_isSquare]

/-- Every ring-compatible `LinearOrder` on `E` equals
`PaperLib.Field.IsEuclideanField.linearOrder E`. -/
theorem linearOrder_unique (o : LinearOrder E) (ho : @IsOrderedRing E _ o.toPartialOrder) :
    o = linearOrder E := by
  apply LinearOrder.toPartialOrder_injective
  ext x y
  let := o
  exact le_iff_isSquare_sub

end OrderCompat

/-- Any strictly ordered field in which every nonnegative element is a square is Euclidean. -/
theorem of_linearOrderedField {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (hsq : ∀ {x : E}, 0 ≤ x → IsSquare x) : IsEuclideanField E where
  isSquare_or_isSquare_neg x := by
    rcases le_total 0 x with hx | hx
    · exact .inl (hsq hx)
    · exact .inr (hsq (neg_nonneg.mpr hx))

/-- **Lam's theorem (unique ring ordering + Pythagorean ⇒ Euclidean)**: if `E` is Pythagorean and
admits a unique `Subsemiring.IsOrdering`, then `E` is Euclidean. -/
theorem of_isPythagorean_unique_isOrdering {E : Type*} [Field E] [IsPythagorean E]
    (huniq : ∃! P : _root_.Subsemiring E, P.IsOrdering) : IsEuclideanField E := by
  obtain ⟨P₀, hP₀, hP₀_uniq⟩ := huniq
  have hfr : IsFormallyReal E := isFormallyReal_iff_nonempty_isOrdering.mpr ⟨⟨P₀, hP₀⟩⟩
  have hsr : IsSemireal E := _root_.Field.isFormallyReal_iff_isSemireal.mp hfr
  refine ⟨fun x ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hn1 : x ∉ _root_.Subsemiring.sumSq E := fun hx ↦
    hnot.1 (isPythagorean_iff_forall_isSumSq_isSquare.mp inferInstance x
      (_root_.Subsemiring.mem_sumSq.mp hx))
  have hn2 : -x ∉ _root_.Subsemiring.sumSq E := fun hx ↦
    hnot.2 (isPythagorean_iff_forall_isSumSq_isSquare.mp inferInstance (-x)
      (_root_.Subsemiring.mem_sumSq.mp hx))
  obtain ⟨Q₁, -, hQ₁, hx1⟩ :=
    (_root_.Subsemiring.IsPreordering.sumSq (R := E)).exists_le_isOrdering_mem hn2
  obtain ⟨Q₂, -, hQ₂, hnx2⟩ :=
    (_root_.Subsemiring.IsPreordering.sumSq (R := E)).exists_le_isOrdering_mem
      (by rw [neg_neg]; exact hn1)
  have hQeq : Q₁ = Q₂ := (hP₀_uniq Q₁ hQ₁).trans (hP₀_uniq Q₂ hQ₂).symm
  have h0 : x = 0 :=
    hQ₁.isPreordering.isPointed.eq_zero_of_mem_of_neg_mem hx1 (hQeq ▸ hnx2)
  exact hnot.1 (h0 ▸ IsSquare.zero)

/-- **Lam's theorem (unique set-theoretic ordering + Pythagorean ⇒ Euclidean)**: if `E` is
Pythagorean and admits a unique `PaperLib.Field.IsSetOrdering`, then `E` is Euclidean. -/
theorem of_isPythagorean_unique_isSetOrdering {E : Type*} [Field E] [IsPythagorean E]
    (huniq : ∃! S : Set E, IsSetOrdering S) : IsEuclideanField E := by
  refine of_isPythagorean_unique_isOrdering ?_
  obtain ⟨S₀, hS₀, hS₀_uniq⟩ := huniq
  refine ⟨hS₀.toSubsemiring, hS₀.isOrdering_toSubsemiring, fun P hP ↦ ?_⟩
  have hcoe : (P : Set E) = S₀ := hS₀_uniq (P : Set E) (Subsemiring.IsOrdering.isSetOrdering hP)
  exact SetLike.coe_injective (by simpa only [IsSetOrdering.coe_toSubsemiring] using hcoe)

/-- Every real closed field is Euclidean. -/
theorem of_isRealClosed {R : Type*} [Field R] [IsRealClosed R] : IsEuclideanField R :=
  have : IsFormallyReal R := _root_.Field.isFormallyReal_iff_isSemireal.mpr inferInstance
  ⟨IsRealClosed.isSquare_or_isSquare_neg⟩

/-- Every formally real algebraically maximal field is Euclidean. -/
theorem of_isFormallyRealAlgebraicallyMaximal {F : Type u} [Field F]
    [IsFormallyRealAlgebraicallyMaximal F] : IsEuclideanField F :=
  have : IsRealClosed F := (isFormallyRealAlgebraicallyMaximal_iff_isRealClosed F).mp inferInstance
  of_isRealClosed

end IsEuclideanField

/-- **Equivalent characterizations (`List.TFAE`) of Euclidean fields**:
1. `PaperLib.Field.IsEuclideanField E`;
2. `IsFormallyReal E ∧ ∀ u : Eˣ, IsSquare u ∨ IsSquare (-u)`;
3. `∃ o : LinearOrder E, let := o; IsStrictOrderedRing E ∧ ∀ x : E, 0 ≤ x → IsSquare x`;
4. `IsPythagorean E ∧ ∃! S : Set E, PaperLib.Field.IsSetOrdering S`;
5. `IsPythagorean E ∧ ∃! P : Subsemiring E, P.IsOrdering`. -/
theorem isEuclideanField_tfae (E : Type*) [Field E] :
    [IsEuclideanField E,
      IsFormallyReal E ∧ ∀ u : Eˣ, IsSquare u ∨ IsSquare (-u),
      ∃ o : LinearOrder E, let := o; IsStrictOrderedRing E ∧ ∀ x : E, 0 ≤ x → IsSquare x,
      IsPythagorean E ∧ ∃! S : Set E, IsSetOrdering S,
      IsPythagorean E ∧ ∃! P : _root_.Subsemiring E, P.IsOrdering].TFAE := by
  tfae_have 1 ↔ 2 := isEuclideanField_iff_units
  tfae_have 1 → 3 := fun _ ↦ by
    let o := IsEuclideanField.linearOrder E
    have ho := IsEuclideanField.isStrictOrderedRing E
    exact ⟨o, ho, fun _ hx ↦ IsEuclideanField.nonneg_iff_isSquare.mp hx⟩
  tfae_have 3 → 1 := by
    rintro ⟨o, ho, hsq⟩
    let := o
    exact IsEuclideanField.of_linearOrderedField fun {x} hx ↦ hsq x hx
  tfae_have 1 → 5 := fun _ ↦
    ⟨IsEuclideanField.isPythagorean, _root_.Subsemiring.sumSq E, IsEuclideanField.isOrdering_sumSq,
      fun P hP ↦ IsEuclideanField.eq_sumSq_of_isOrdering hP⟩
  tfae_have 5 → 1 := fun ⟨_, huniq⟩ ↦
    IsEuclideanField.of_isPythagorean_unique_isOrdering huniq
  tfae_have 5 ↔ 4 := by
    refine and_congr_right fun _ ↦ ⟨fun ⟨P, hP, hPu⟩ ↦ ?_, fun ⟨S, hS, hSu⟩ ↦ ?_⟩
    · refine ⟨(P : Set E), Subsemiring.IsOrdering.isSetOrdering hP, fun S hS ↦ ?_⟩
      simpa only [IsSetOrdering.coe_toSubsemiring] using
        congrArg (fun Q : _root_.Subsemiring E ↦ (Q : Set E)) (hPu _ hS.isOrdering_toSubsemiring)
    · refine ⟨hS.toSubsemiring, hS.isOrdering_toSubsemiring, fun Q hQ ↦ ?_⟩
      have hQeq : (Q : Set E) = S := hSu (Q : Set E) (Subsemiring.IsOrdering.isSetOrdering hQ)
      exact SetLike.coe_injective (by simpa only [IsSetOrdering.coe_toSubsemiring] using hQeq)
  tfae_finish

/-- Lam's criterion: `E` is Euclidean iff `E` is Pythagorean with a unique set ordering. -/
theorem isEuclideanField_iff_isPythagorean_and_unique_isSetOrdering {E : Type*} [Field E] :
    IsEuclideanField E ↔ IsPythagorean E ∧ ∃! S : Set E, IsSetOrdering S :=
  (isEuclideanField_tfae E).out 1 4

/-- Lam's criterion (ring version): `E` is Euclidean iff `E` is Pythagorean with a unique
`Subsemiring.IsOrdering`. -/
theorem isEuclideanField_iff_isPythagorean_and_unique_isOrdering {E : Type*} [Field E] :
    IsEuclideanField E ↔ IsPythagorean E ∧ ∃! P : _root_.Subsemiring E, P.IsOrdering :=
  (isEuclideanField_tfae E).out 1 5

end Field

namespace RingEquiv

/-- Transport `PaperLib.Field.IsEuclideanField` along a ring equivalence of fields. -/
theorem isEuclideanField {F E : Type*} [Field F] [Field E] [Field.IsEuclideanField F]
    (e : F ≃+* E) : Field.IsEuclideanField E where
  not_isSumNonzeroSq_zero :=
    ((_root_.RingEquiv.isFormallyReal_iff e).mp inferInstance).not_isSumNonzeroSq_zero
  isSquare_or_isSquare_neg y := by
    rcases Field.IsEuclideanField.isSquare_or_isSquare_neg (e.symm y) with h | h
    · exact .inl (by simpa only [_root_.RingEquiv.apply_symm_apply] using h.map e)
    · exact .inr (by simpa only [map_neg, _root_.RingEquiv.apply_symm_apply] using h.map e)

/-- A ring equivalence between two fields preserves and reflects
`PaperLib.Field.IsEuclideanField`. -/
theorem isEuclideanField_iff {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    Field.IsEuclideanField F ↔ Field.IsEuclideanField E :=
  ⟨fun _ ↦ isEuclideanField e, fun _ ↦ isEuclideanField e.symm⟩

end RingEquiv

end PaperLib

end
