module

public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Algebra.GroupWithZero.Pi

/-!
# Marshall Multirings, Submultirings, Products, and Structural Properties

This module develops Marshall's multiring theory and its bridge to the Krasner hyperring and
hyperfield hierarchy in `PaperLib.Algebra.Hyperstructure.KrasnerHyperring`:

1. **Marshall's M1–M4 axioms (`Hyperop.IsCommMultimonoid`, `Hyperop.IsCommMultigroup`)**:
   one-sided associativity (M3), commutativity (M4), reversibility (M1), and scalar identity
   equivalence (M2), proving totality (`Hyperop.IsCommMultigroup.nonempty`), two-sided
   associativity (`Hyperop.IsCommMultimonoid.isAssoc`), and equivalence with
   `AddCanonicalHypergroup` (`AddCanonicalHypergroup.ofCommMultigroup`,
   `AddCanonicalHypergroup.isCommMultigroup_iff`).
2. **Marshall multirings (`Multiring`) and Krasner bridge**: `AddCanonicalHypergroup` +
   `CommMonoidWithZero` with `(x + y) * z ⊆ x * z + y * z`, embedding `CommKrasnerHyperring`
   without typeclass diamonds (`CommKrasnerHyperring.toMultiring`), sign rules, setwise/list
   sub-distributivity, `Multiring.toCommKrasnerHyperring`, and `Multiring.toKrasnerHyperfield`.
3. **Submultirings and induced hyperfields (`Submultiring`, `Multiring.IsSubmultiring`,
   `Multiring.IsInducedHyperfield`)**: submultiring predicate and `SetLike` structure with
   induced `Multiring` instance, `KrasnerHom` inclusion, and characterization of induced
   hyperfields.
4. **Products and equivalence transport (`Pi`, `Equiv.multiring`, `KrasnerEquiv`)**: pointwise
   `Pi` instances for `HyperAdd`, `AddCanonicalHypergroup`, `Multiring`, and
   `CommKrasnerHyperring`, plus bijection and `KrasnerEquiv` transport helpers.
5. **Structural predicates (`Multiring.IsHyperbolic`, `KrasnerHyperfield.IsRealReduced`,
   `Multiring.IsRealReduced`, `Multiring.IsFormallyReal`)**: hyperbolicity, real reducedness
   (equivalence of the hyperfield and multiring notions on any `KrasnerHyperfield`), formal
   reality, `KrasnerInclHom` transfer, and `KrasnerEquiv` invariance.
6. **Canonical witnesses (`KrasnerTwo`, `SignHyperfield`, `TriHyperMultiring`)**: the
   two-element Krasner hyperfield `K = {0, 1} ≃ ℚ / ℚˣ`, the three-element sign hyperfield
   `Q_2 = {-1, 0, 1}`, and the three-element non-distributive multiring separating `Multiring`
   from `KrasnerHyperring`.

## Main declarations
- `Hyperop.IsCommMultimonoid`, `Hyperop.IsCommMultigroup`,
  `Hyperop.IsCommMultimonoid.isAssoc`, `Hyperop.IsCommMultigroup.nonempty`,
  `AddCanonicalHypergroup.ofCommMultigroup`, `AddCanonicalHypergroup.isCommMultigroup_iff`.
- `Multiring`, `CommKrasnerHyperring.toMultiring`, `Multiring.toCommKrasnerHyperring`,
  `Multiring.hadd_mul_eq_of_forall_isUnit`, `Multiring.toKrasnerHyperfield`.
- `Multiring.IsSubmultiring`, `Submultiring`, `Submultiring.subtypeHom`,
  `Multiring.IsInducedHyperfield`, `Submultiring.toKrasnerHyperfield`,
  `Multiring.isInducedHyperfield_iff_exists_krasnerHyperfield`.
- `Pi.instHyperAdd`, `Pi.instAddCanonicalHypergroup`, `Pi.instMultiring`,
  `Pi.instCommKrasnerHyperring`, `Equiv.multiring`.
- `Multiring.IsHyperbolic`, `KrasnerHyperfield.IsRealReduced`, `Multiring.IsRealReduced`,
  `KrasnerHyperfield.isRealReduced_iff_multiring`, `Multiring.IsFormallyReal`,
  `Multiring.not_isFormallyReal_of_krasnerInclHom`.
- `KrasnerTwo`, `KrasnerTwo.equivKrasnerQuotientRatTop`, `SignHyperfield`, `TriHyperMultiring`,
  `exists_multiring_not_krasnerHyperring`, `exists_krasnerHyperfield_not_isHyperbolic`.

## References

* Lucas Colucci, Mathuzalem Ferreira de Lima, Kaique Matias de Andrade Roberto, *Marshall
  Quotients of the Rings $\mathbb Z/n\mathbb Z$*, arXiv:2608.22435 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Marshall's Multimonoid and Multigroup Axioms (M1–M4) -/

namespace Hyperop
section Multistructures
variable {H : Type*}

/-- Marshall's commutative multimonoid axioms: one-sided associativity (M3), commutativity (M4),
and left identity containment `∀ a, a ∈ hop e a`. -/
def IsCommMultimonoid (hop : H → H → Set H) (e : H) : Prop :=
  (∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
      ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
    IsComm hop ∧ ∀ a : H, a ∈ hop e a

/-- Definitional unfolding of `Hyperop.IsCommMultimonoid`. -/
lemma isCommMultimonoid_def (hop : H → H → Set H) (e : H) :
    IsCommMultimonoid hop e =
      ((∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
          ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
        IsComm hop ∧ ∀ a : H, a ∈ hop e a) := rfl

/-- Characterization of `Hyperop.IsCommMultimonoid` by M3, M4, and left identity containment. -/
@[grind =] lemma isCommMultimonoid_iff {hop : H → H → Set H} {e : H} :
    IsCommMultimonoid hop e ↔
      (∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
          ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
        IsComm hop ∧ ∀ a : H, a ∈ hop e a := Iff.rfl

/-- One-sided associativity (M3) together with commutativity (M4) implies full two-sided
associativity `Hyperop.IsAssoc hop`. -/
theorem IsCommMultimonoid.isAssoc {hop : H → H → Set H} {e : H}
    (h : IsCommMultimonoid hop e) : IsAssoc hop := by
  intro a b c; ext t; simp only [mem_hopRight_iff, mem_hopLeft_iff]
  refine ⟨h.1 a b c t, fun ⟨y, hy, ht⟩ ↦ ?_⟩
  obtain ⟨x, hx, htx⟩ := h.1 c b a t ⟨y, by rwa [h.2.1 c b], by rwa [h.2.1 y a]⟩
  exact ⟨x, by rwa [h.2.1 a b], by rwa [h.2.1 x c]⟩

/-- Every commutative hypermonoid satisfies Marshall's commutative multimonoid axioms. -/
theorem IsCommHypermonoid.isCommMultimonoid {hop : H → H → Set H} {e : H}
    (h : IsCommHypermonoid hop e) : IsCommMultimonoid hop e := by
  rcases isCommHypermonoid_iff.mp h with ⟨hm, hcomm⟩
  rcases isHypermonoid_iff.mp hm with ⟨_, hassoc, hid⟩
  refine ⟨fun a b c t ⟨x, hx, ht⟩ ↦ ?_, hcomm, fun a ↦ ?_⟩
  · have hmem : t ∈ hopRight hop (hop a b) c := mem_hopRight_iff.mpr ⟨x, hx, ht⟩
    rw [hassoc a b c, mem_hopLeft_iff] at hmem; exact hmem
  · rw [(isScalarId_iff.mp hid a).1]; exact Set.mem_singleton a

/-- Marshall's commutative multigroup axioms (M1–M4): reversibility (M1), right scalar identity
equivalence (M2), one-sided associativity (M3), and commutativity (M4). -/
def IsCommMultigroup (hop : H → H → Set H) (r : H → H) (e : H) : Prop :=
  (∀ a b c : H, c ∈ hop a b → a ∈ hop c (r b) ∧ b ∈ hop (r a) c) ∧
    (∀ a b : H, b ∈ hop a e ↔ a = b) ∧
    (∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
      ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
    IsComm hop

/-- Definitional unfolding of `Hyperop.IsCommMultigroup`. -/
lemma isCommMultigroup_def (hop : H → H → Set H) (r : H → H) (e : H) :
    IsCommMultigroup hop r e =
      ((∀ a b c : H, c ∈ hop a b → a ∈ hop c (r b) ∧ b ∈ hop (r a) c) ∧
        (∀ a b : H, b ∈ hop a e ↔ a = b) ∧
        (∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
          ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
        IsComm hop) := rfl

/-- Characterization of `Hyperop.IsCommMultigroup` by Marshall's axioms M1–M4. -/
@[grind =] lemma isCommMultigroup_iff {hop : H → H → Set H} {r : H → H} {e : H} :
    IsCommMultigroup hop r e ↔
      (∀ a b c : H, c ∈ hop a b → a ∈ hop c (r b) ∧ b ∈ hop (r a) c) ∧
        (∀ a b : H, b ∈ hop a e ↔ a = b) ∧
        (∀ a b c t : H, (∃ x : H, x ∈ hop a b ∧ t ∈ hop x c) →
          ∃ y : H, y ∈ hop b c ∧ t ∈ hop a y) ∧
        IsComm hop := Iff.rfl

/-- Every commutative multigroup satisfies Marshall's commutative multimonoid axioms. -/
theorem IsCommMultigroup.isCommMultimonoid {hop : H → H → Set H} {r : H → H} {e : H}
    (h : IsCommMultigroup hop r e) : IsCommMultimonoid hop e :=
  ⟨h.2.2.1, h.2.2.2, fun a ↦ by rw [h.2.2.2 e a]; exact (h.2.1 a a).mpr rfl⟩

/-- Every commutative multigroup is associative (`Hyperop.IsAssoc`). -/
theorem IsCommMultigroup.isAssoc {hop : H → H → Set H} {r : H → H} {e : H}
    (h : IsCommMultigroup hop r e) : IsAssoc hop :=
  h.isCommMultimonoid.isAssoc

/-- In a commutative multigroup, `e` is a two-sided scalar identity (`Hyperop.IsScalarId`). -/
theorem IsCommMultigroup.isScalarId {hop : H → H → Set H} {r : H → H} {e : H}
    (h : IsCommMultigroup hop r e) : IsScalarId hop e :=
  isScalarId_iff.mpr fun x ↦ by
    have hxe : hop x e = {x} := by ext b; simp [h.2.1 x b, eq_comm]
    exact ⟨by rw [h.2.2.2 e x, hxe], hxe⟩

/-- Totality `(hop x y).Nonempty` derived from Marshall's axioms M1–M4. -/
theorem IsCommMultigroup.nonempty {hop : H → H → Set H} {r : H → H} {e : H}
    (h : IsCommMultigroup hop r e) (x y : H) : (hop x y).Nonempty := by
  have hinv : ∀ w : H, e ∈ hop (r w) w := fun w ↦ (h.1 w e w ((h.2.1 w w).mpr rfl)).2
  have hrr : r (r x) = x := (h.2.1 (r (r x)) x).mp (h.1 (r x) x e (hinv x)).2
  have he : e ∈ hop (r x) (r (r x)) := by rw [h.2.2.2]; exact hinv (r x)
  have hy : y ∈ hop e y := by rw [h.2.2.2]; exact (h.2.1 y y).mpr rfl
  obtain ⟨z, hz, _⟩ := h.2.2.1 (r x) (r (r x)) y y ⟨e, he, hy⟩
  rw [hrr] at hz; exact ⟨z, hz⟩

end Multistructures
end Hyperop

namespace AddCanonicalHypergroup

/-- Every `AddCanonicalHypergroup` satisfies Marshall's commutative multigroup axioms M1–M4. -/
theorem isCommMultigroup {H : Type*} [AddCanonicalHypergroup H] :
    Hyperop.IsCommMultigroup (HyperAdd.hadd (H := H)) (-·) 0 := by
  refine ⟨fun a b c hc ↦ Polygroup.mem_hadd_rev hc, fun a b ↦ ?_, fun a b c t ⟨x, hx, ht⟩ ↦ ?_,
    AddCanonicalHypergroup.hadd_comm⟩
  · simp only [Polygroup.hadd_zero, Set.mem_singleton_iff, eq_comm]
  · have ht' : t ∈ haddRight (HyperAdd.hadd a b) c := mem_haddRight_iff.mpr ⟨x, hx, ht⟩
    rw [Polygroup.hadd_assoc a b c, mem_haddLeft_iff] at ht'; exact ht'

/-- Constructs an `AddCanonicalHypergroup` instance from `[HyperAdd H] [Zero H] [Neg H]` and a
proof of Marshall's commutative multigroup axioms M1–M4. -/
@[reducible] def ofCommMultigroup {H : Type*} [HyperAdd H] [Zero H] [Neg H]
    (h : Hyperop.IsCommMultigroup (HyperAdd.hadd (H := H)) (-·) 0) :
    AddCanonicalHypergroup H where
  hadd_nonempty := h.nonempty
  hadd_assoc := h.isAssoc
  zero_hadd x := (h.isScalarId x).1
  hadd_zero x := (h.isScalarId x).2
  mem_hadd_rev := h.1 _ _ _
  hadd_comm := h.2.2.2

/-- Exact equivalence between `AddCanonicalHypergroup` structures extending fixed `(hadd, 0, -)`
and Marshall's commutative multigroup axioms M1–M4. -/
theorem isCommMultigroup_iff {H : Type*} [HyperAdd H] [Zero H] [Neg H] :
    (∃ hC : AddCanonicalHypergroup H,
        hC.toHyperAdd = (inferInstance : HyperAdd H) ∧
          hC.toZero = (inferInstance : Zero H) ∧ hC.toNeg = (inferInstance : Neg H)) ↔
      Hyperop.IsCommMultigroup (HyperAdd.hadd (H := H)) (-·) 0 := by
  constructor
  · rintro ⟨hC, hadd_eq, hzero_eq, hneg_eq⟩
    have hM := @AddCanonicalHypergroup.isCommMultigroup H hC
    rwa [hadd_eq, hzero_eq, hneg_eq] at hM
  · intro h; exact ⟨ofCommMultigroup h, rfl, rfl, rfl⟩

end AddCanonicalHypergroup

/-! ### Section 2: `Multiring` Class and Bridge to `CommKrasnerHyperring` / `KrasnerHyperfield` -/

/-- A Marshall multiring: an additive canonical hypergroup `(R, hadd, 0, -)` equipped with a
commutative monoid-with-zero multiplication satisfying weak right distributivity
`(x + y) * z ⊆ x * z + y * z`. -/
class Multiring (R : Type*) extends AddCanonicalHypergroup R, CommMonoidWithZero R where
  /-- Weak right distributivity `(x + y) * z ⊆ x * z + y * z` over hyperaddition. -/
  hadd_mul_subset : ∀ x y z : R, (· * z) '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (x * z) (y * z)

/-- Every commutative Krasner hyperring is canonically a `Multiring`, reusing its underlying
`AddCanonicalHypergroup` and `CommMonoidWithZero` instances without typeclass diamonds. -/
instance (priority := 100) CommKrasnerHyperring.toMultiring (R : Type*) [CommKrasnerHyperring R] :
    Multiring R :=
  { (inferInstance : AddCanonicalHypergroup R), (inferInstance : CommMonoidWithZero R) with
    hadd_mul_subset := fun x y z ↦ (NonUnitalKrasnerHyperring.hadd_mul x y z).subset }

section DiamondChecks
example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toAddCanonicalHypergroup =
      (inferInstance : AddCanonicalHypergroup R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toCommMonoidWithZero =
      (inferInstance : CommMonoidWithZero R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toZero = (inferInstance : Zero R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toOne = (inferInstance : One R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toMul = (inferInstance : Mul R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toNeg = (inferInstance : Neg R) := rfl

example (R : Type*) [CommKrasnerHyperring R] :
    (CommKrasnerHyperring.toMultiring R).toHyperAdd = (inferInstance : HyperAdd R) := rfl
end DiamondChecks

namespace Multiring
section Calculus
variable {R : Type*} [Multiring R]

/-- Weak left distributivity `x * (y + z) ⊆ x * y + x * z` in a multiring. -/
theorem mul_hadd_subset (x y z : R) :
    (x * ·) '' HyperAdd.hadd y z ⊆ HyperAdd.hadd (x * y) (x * z) := by
  rintro _ ⟨w, hw, rfl⟩; dsimp only
  rw [mul_comm x w, mul_comm x y, mul_comm x z]
  exact hadd_mul_subset y z x ⟨w, hw, rfl⟩

/-- Elementwise weak right distributivity: `w ∈ x + y` implies `w * z ∈ x * z + y * z`. -/
theorem mem_hadd_mul_of_mem {x y z w : R} (hw : w ∈ HyperAdd.hadd x y) :
    w * z ∈ HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_subset x y z ⟨w, hw, rfl⟩

/-- Elementwise weak left distributivity: `w ∈ y + z` implies `x * w ∈ x * y + x * z`. -/
theorem mem_mul_hadd_of_mem {x y z w : R} (hw : w ∈ HyperAdd.hadd y z) :
    x * w ∈ HyperAdd.hadd (x * y) (x * z) :=
  mul_hadd_subset x y z ⟨w, hw, rfl⟩

/-- Left sign law `(-x) * y = -(x * y)` in a multiring. -/
theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h0 : (0 : R) ∈ HyperAdd.hadd (x * y) ((-x) * y) := by
    simpa only [zero_mul] using mem_hadd_mul_of_mem (Polygroup.zero_mem_hadd_neg x) (z := y)
  exact Polygroup.zero_mem_hadd_iff.mp h0

/-- Right sign law `x * (-y) = -(x * y)` in a multiring. -/
theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

/-- Scoped `HasDistribNeg` instance on a multiring (scoped to avoid clashing with
`NonUnitalKrasnerHyperring.instHasDistribNeg`). -/
scoped instance instHasDistribNeg : HasDistribNeg R where
  neg_mul := neg_mul
  mul_neg := mul_neg

/-- Double-negation product law `(-x) * (-y) = x * y` in a multiring. -/
theorem neg_mul_neg (x y : R) : (-x) * (-y) = x * y := by rw [neg_mul, mul_neg, neg_neg]

/-- Left multiplication by `-1` negates elements in a multiring. -/
theorem neg_one_mul (x : R) : (-1 : R) * x = -x := by rw [neg_mul, one_mul]

/-- Right multiplication by `-1` negates elements in a multiring. -/
theorem mul_neg_one (x : R) : x * (-1 : R) = -x := by rw [mul_neg, mul_one]

/-- Left multiplication sub-distributes over setwise hyperaddition `haddSet`. -/
theorem image_mul_left_haddSet_subset (x : R) (A B : Set R) :
    (x * ·) '' haddSet A B ⊆ haddSet ((x * ·) '' A) ((x * ·) '' B) := by
  rw [haddSet_def, haddSet_def]
  exact Hyperop.IsInclusionHom.image_hopSet_subset (fun a b ↦ mul_hadd_subset x a b) A B

/-- Right multiplication sub-distributes over setwise hyperaddition `haddSet`. -/
theorem image_mul_right_haddSet_subset (A B : Set R) (z : R) :
    (· * z) '' haddSet A B ⊆ haddSet ((· * z) '' A) ((· * z) '' B) := by
  rw [haddSet_def, haddSet_def]
  exact Hyperop.IsInclusionHom.image_hopSet_subset (fun a b ↦ hadd_mul_subset a b z) A B

/-- Left multiplication sub-distributes over finite-list hypersums `haddList`. -/
theorem image_mul_left_haddList_subset (x : R) (l : List R) :
    (x * ·) '' haddList l ⊆ haddList (l.map (x * ·)) :=
  match l with
  | [] | [_] => by simp
  | a :: b :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left]
    refine (image_mul_left_haddSet_subset x {a} (haddList (b :: xs))).trans ?_
    rw [Set.image_singleton]
    simpa only [List.map_cons, haddList_cons_cons, ← haddSet_singleton_left] using
      haddSet_mono Set.Subset.rfl (image_mul_left_haddList_subset x (b :: xs))

/-- Right multiplication sub-distributes over finite-list hypersums `haddList`. -/
theorem image_mul_right_haddList_subset (l : List R) (z : R) :
    (· * z) '' haddList l ⊆ haddList (l.map (· * z)) :=
  match l with
  | [] | [_] => by simp
  | a :: b :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left]
    refine (image_mul_right_haddSet_subset {a} (haddList (b :: xs)) z).trans ?_
    rw [Set.image_singleton]
    simpa only [List.map_cons, haddList_cons_cons, ← haddSet_singleton_left] using
      haddSet_mono Set.Subset.rfl (image_mul_right_haddList_subset (b :: xs) z)

/-- A `Multiring` satisfying exact right distributivity upgrades to a `CommKrasnerHyperring`. -/
@[instance_reducible] def toCommKrasnerHyperring
    (hd : ∀ x y z : R, (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z)) :
    CommKrasnerHyperring R :=
  { (inferInstance : AddCanonicalHypergroup R), (inferInstance : CommMonoidWithZero R) with
    mul_hadd := fun x y z ↦ by simpa only [mul_comm x] using hd y z x
    hadd_mul := hd }

/-- In any multiring where every nonzero element is a unit, weak distributivity is automatically
an equality (so every multifield is a Krasner hyperfield). -/
theorem hadd_mul_eq_of_forall_isUnit (hinv : ∀ x : R, x ≠ 0 → IsUnit x) (x y z : R) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := by
  refine Set.Subset.antisymm (hadd_mul_subset x y z) fun w hw ↦ ?_
  by_cases hz : z = 0
  · subst hz; obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty x y
    simp only [mul_zero, Polygroup.hadd_zero, Set.mem_singleton_iff] at hw
    exact ⟨u, hu, by simp [hw]⟩
  · obtain ⟨u, rfl⟩ := hinv z hz
    have hmem : w * ((u⁻¹ : Rˣ) : R) ∈
        HyperAdd.hadd (x * (u : R) * ((u⁻¹ : Rˣ) : R)) (y * (u : R) * ((u⁻¹ : Rˣ) : R)) :=
      mem_hadd_mul_of_mem hw
    simp only [mul_assoc, Units.mul_inv, mul_one] at hmem
    exact ⟨w * ((u⁻¹ : Rˣ) : R), hmem, by simp only [mul_assoc, Units.inv_mul, mul_one]⟩

/-- Every nontrivial multiring in which all nonzero elements are units upgrades to a
`KrasnerHyperfield`. -/
@[instance_reducible] noncomputable def toKrasnerHyperfield [Nontrivial R]
    (hinv : ∀ x : R, x ≠ 0 → IsUnit x) : KrasnerHyperfield R :=
  let _ : CommKrasnerHyperring R := toCommKrasnerHyperring (hadd_mul_eq_of_forall_isUnit hinv)
  let _ : CommGroupWithZero R :=
    commGroupWithZeroOfIsUnitOrEqZero fun a ↦ (eq_or_ne a 0).elim .inr fun ha ↦ .inl (hinv a ha)
  { ‹CommKrasnerHyperring R›, ‹CommGroupWithZero R› with }

end Calculus
end Multiring

/-! ### Section 3: `Submultiring`, `IsSubmultiring`, and `IsInducedHyperfield` -/

namespace Multiring

/-- Predicate characterizing subsets `S : Set R` closed under `0`, `1`, `-`, `*`, and `hadd`. -/
def IsSubmultiring {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R] (S : Set R) :
    Prop :=
  (0 : R) ∈ S ∧ (1 : R) ∈ S ∧ (∀ {x}, x ∈ S → -x ∈ S) ∧
    (∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S) ∧
    (∀ {x y}, x ∈ S → y ∈ S → HyperAdd.hadd x y ⊆ S)

/-- Definitional unfolding of `Multiring.IsSubmultiring`. -/
lemma isSubmultiring_def {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R] (S : Set R) :
    IsSubmultiring S =
      ((0 : R) ∈ S ∧ (1 : R) ∈ S ∧ (∀ {x}, x ∈ S → -x ∈ S) ∧
        (∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S) ∧
        (∀ {x y}, x ∈ S → y ∈ S → HyperAdd.hadd x y ⊆ S)) := rfl

/-- Characterization of `Multiring.IsSubmultiring` by closure under all multiring operations. -/
@[grind =] lemma isSubmultiring_iff {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R]
    {S : Set R} :
    IsSubmultiring S ↔
      (0 : R) ∈ S ∧ (1 : R) ∈ S ∧ (∀ {x}, x ∈ S → -x ∈ S) ∧
        (∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S) ∧
        (∀ {x y}, x ∈ S → y ∈ S → HyperAdd.hadd x y ⊆ S) := Iff.rfl

/-- The full carrier `Set.univ` is a submultiring. -/
theorem IsSubmultiring.univ {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R] :
    IsSubmultiring (Set.univ : Set R) :=
  ⟨Set.mem_univ _, Set.mem_univ _, fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _,
    fun _ _ ↦ Set.subset_univ _⟩

end Multiring

/-- Bundled submultiring of a hyperadditive multiplicative structure `R`: a subset closed under
`0`, `1`, `-`, `*`, and `HyperAdd.hadd`. -/
@[ext] structure Submultiring (R : Type*) [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R] where
  /-- Underlying carrier subset of `R`. -/
  carrier : Set R
  /-- Closure under `0`. -/
  zero_mem' : (0 : R) ∈ carrier
  /-- Closure under `1`. -/
  one_mem' : (1 : R) ∈ carrier
  /-- Closure under negation. -/
  neg_mem' : ∀ {x : R}, x ∈ carrier → -x ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {x y : R}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Closure under hyperaddition. -/
  hadd_subset' : ∀ {x y : R}, x ∈ carrier → y ∈ carrier → HyperAdd.hadd x y ⊆ carrier

namespace Submultiring
section Ops
variable {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R]

/-- `SetLike` instance on `Submultiring R`. -/
instance instSetLike : SetLike (Submultiring R) R where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Membership in `S.carrier` coincides with `SetLike` membership in `S`. -/
@[simp] theorem mem_carrier {S : Submultiring R} {x : R} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- `0` belongs to every submultiring. -/
theorem zero_mem (S : Submultiring R) : (0 : R) ∈ S := S.zero_mem'

/-- `1` belongs to every submultiring. -/
theorem one_mem (S : Submultiring R) : (1 : R) ∈ S := S.one_mem'

/-- Submultirings are closed under negation. -/
theorem neg_mem (S : Submultiring R) {x : R} (hx : x ∈ S) : -x ∈ S := S.neg_mem' hx

/-- Submultirings are closed under multiplication. -/
theorem mul_mem (S : Submultiring R) {x y : R} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

/-- Submultirings are closed under hyperaddition `HyperAdd.hadd`. -/
theorem hadd_subset (S : Submultiring R) {x y : R} (hx : x ∈ S) (hy : y ∈ S) :
    HyperAdd.hadd x y ⊆ S := S.hadd_subset' hx hy

/-- Elementwise hyperaddition closure in a submultiring. -/
theorem mem_hadd_mem (S : Submultiring R) {x y z : R} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ HyperAdd.hadd x y) : z ∈ S := S.hadd_subset hx hy hz

variable (S : Submultiring R)

/-- Zero element on a submultiring `↥S`. -/
instance instZero : Zero S := ⟨⟨0, S.zero_mem⟩⟩

/-- Multiplicative identity on a submultiring `↥S`. -/
instance instOne : One S := ⟨⟨1, S.one_mem⟩⟩

/-- Additive negation on a submultiring `↥S`. -/
instance instNeg : Neg S := ⟨fun x ↦ ⟨-x.val, S.neg_mem x.property⟩⟩

/-- Multiplication on a submultiring `↥S`. -/
instance instMul : Mul S := ⟨fun x y ↦ ⟨x.val * y.val, S.mul_mem x.property y.property⟩⟩

/-- Induced hyperaddition on a submultiring `↥S`. -/
instance instHyperAdd : HyperAdd S := ⟨fun x y ↦ {z : S | z.val ∈ HyperAdd.hadd x.val y.val}⟩

/-- Coercion of `0 : S` to `R`. -/
@[simp] theorem coe_zero {S : Submultiring R} : ((0 : S) : R) = 0 := rfl

/-- Coercion of `1 : S` to `R`. -/
@[simp] theorem coe_one {S : Submultiring R} : ((1 : S) : R) = 1 := rfl

/-- Coercion of `-x` in `S` to `R`. -/
@[simp, grind =] theorem coe_neg {S : Submultiring R} (x : S) : ((-x : S) : R) = -(x : R) := rfl

/-- Coercion of `x * y` in `S` to `R`. -/
@[simp, grind =] theorem coe_mul {S : Submultiring R} (x y : S) :
    ((x * y : S) : R) = (x : R) * (y : R) := rfl

/-- Membership characterization for induced hyperaddition on `↥S`. -/
@[simp, grind =] theorem mem_hadd_iff {S : Submultiring R} {x y z : S} :
    z ∈ HyperAdd.hadd x y ↔ (z : R) ∈ HyperAdd.hadd (x : R) (y : R) := Iff.rfl

/-- Canonical inclusion `KrasnerHom S R` of a submultiring into the ambient multiring. -/
def subtypeHom : KrasnerHom S R where
  toFun := Subtype.val
  map_zero' := rfl
  image_hadd' x y := by
    ext z; simp only [Set.mem_image, mem_hadd_iff, Subtype.exists]
    exact ⟨fun ⟨w, _, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦ ⟨z, S.hadd_subset x.property y.property hz,
        hz, rfl⟩⟩
  map_mul' _ _ := rfl

/-- Evaluation of `Submultiring.subtypeHom` returns the underlying element in `R`. -/
@[simp, grind =] theorem subtypeHom_apply (x : S) : S.subtypeHom x = x := rfl

/-- `Submultiring.subtypeHom` preserves the multiplicative identity `1`. -/
theorem subtypeHom_one : S.subtypeHom 1 = 1 := rfl

end Ops

section MultiringInst
variable {R : Type*} [Multiring R] (S : Submultiring R)

/-- Submultirings are closed under natural-number powers. -/
theorem pow_mem {x : R} (hx : x ∈ S) : ∀ n : ℕ, x ^ n ∈ S
  | 0 => by simpa only [pow_zero] using S.one_mem
  | n + 1 => by rw [pow_succ]; exact S.mul_mem (pow_mem hx n) hx

/-- Natural-number powers on a submultiring `↥S`. -/
instance instPow : Pow S ℕ := ⟨fun x n ↦ ⟨x.val ^ n, S.pow_mem x.property n⟩⟩

/-- Coercion of `x ^ n` in `S` to `R`. -/
@[simp, grind =] theorem coe_pow {S : Submultiring R} (x : S) (n : ℕ) :
    ((x ^ n : S) : R) = (x : R) ^ n := rfl

/-- Induced `AddCanonicalHypergroup` instance on a submultiring `↥S`. -/
instance instAddCanonicalHypergroup : AddCanonicalHypergroup S where
  hadd_nonempty x y := by
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x.val y.val
    exact ⟨⟨z, S.hadd_subset x.property y.property hz⟩, hz⟩
  hadd_assoc a b c := by
    ext t; simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_iff]; constructor
    · rintro ⟨u, hu, ht⟩
      have ht' : t.val ∈ haddRight (HyperAdd.hadd a.val b.val) c.val :=
          mem_haddRight_iff.mpr ⟨u.val, hu, ht⟩
      rw [Polygroup.hadd_assoc, mem_haddLeft_iff] at ht'
      rcases ht' with ⟨v, hv, htv⟩; exact ⟨⟨v, S.hadd_subset b.property c.property hv⟩, hv, htv⟩
    · rintro ⟨v, hv, ht⟩
      have ht' : t.val ∈ haddLeft a.val (HyperAdd.hadd b.val c.val) :=
          mem_haddLeft_iff.mpr ⟨v.val, hv, ht⟩
      rw [← Polygroup.hadd_assoc, mem_haddRight_iff] at ht'
      rcases ht' with ⟨u, hu, htu⟩; exact ⟨⟨u, S.hadd_subset a.property b.property hu⟩, hu, htu⟩
  zero_hadd x := by
    ext t; simp only [mem_hadd_iff, coe_zero, Polygroup.zero_hadd, Set.mem_singleton_iff,
      Subtype.ext_iff]
  hadd_zero x := by
    ext t; simp only [mem_hadd_iff, coe_zero, Polygroup.hadd_zero, Set.mem_singleton_iff,
      Subtype.ext_iff]
  mem_hadd_rev {x y z} hz := by
    simpa only [mem_hadd_iff, coe_neg] using Polygroup.mem_hadd_rev hz
  hadd_comm x y := by ext z; simp [AddCanonicalHypergroup.hadd_comm]

/-- Induced `CommMonoidWithZero` instance on a submultiring `↥S`. -/
instance instCommMonoidWithZero : CommMonoidWithZero S :=
  Subtype.coe_injective.commMonoidWithZero Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Induced `Multiring` instance on a submultiring `↥S`. -/
instance instMultiring : Multiring S :=
  { instAddCanonicalHypergroup S, instCommMonoidWithZero S with
    hadd_mul_subset := fun _ _ _ ↦ by
      rintro _ ⟨w, hw, rfl⟩
      exact Multiring.mem_hadd_mul_of_mem (mem_hadd_iff.mp hw) }

/-- When `1 ≠ 0` in `R` and every nonzero element of `S` admits an inverse in `S`, `↥S` inherits
a `KrasnerHyperfield` structure extending the induced submultiring operations. -/
@[instance_reducible] noncomputable def toKrasnerHyperfield (h01 : (1 : R) ≠ 0)
    (hinv : ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1) : KrasnerHyperfield S :=
  let hn : Nontrivial S := ⟨⟨1, 0, fun h ↦ h01 (congrArg Subtype.val h)⟩⟩
  @Multiring.toKrasnerHyperfield S _ hn fun x hx ↦ by
    have hx1 : x.val ≠ 0 := fun h ↦ hx (Subtype.ext (h.trans coe_zero.symm))
    obtain ⟨y, hyS, hxy⟩ := hinv x.val x.property hx1
    have hxy' : x * ⟨y, hyS⟩ = 1 := Subtype.ext (hxy.trans coe_one.symm)
    exact ⟨⟨x, ⟨y, hyS⟩, hxy', by rw [mul_comm, hxy']⟩, rfl⟩

end MultiringInst
end Submultiring

namespace Multiring

/-- Upgrades an `IsSubmultiring` proof into a bundled `Submultiring R`. -/
def IsSubmultiring.toSubmultiring {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R]
    {S : Set R} (hS : IsSubmultiring S) : Submultiring R where
  carrier := S
  zero_mem' := hS.1
  one_mem' := hS.2.1
  neg_mem' := hS.2.2.1
  mul_mem' := hS.2.2.2.1
  hadd_subset' := hS.2.2.2.2

/-- Predicate stating that `S : Set R` is a submultiring with `1 ≠ 0` in which every nonzero
element has a multiplicative inverse inside `S`. -/
def IsInducedHyperfield {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R] (S : Set R) :
    Prop :=
  IsSubmultiring S ∧ (1 : R) ≠ 0 ∧ ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1

/-- Definitional unfolding of `Multiring.IsInducedHyperfield`. -/
lemma isInducedHyperfield_def {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R]
    (S : Set R) :
    IsInducedHyperfield S =
      (IsSubmultiring S ∧ (1 : R) ≠ 0 ∧ ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1) := rfl

/-- Characterization of `Multiring.IsInducedHyperfield`. -/
@[grind =] lemma isInducedHyperfield_iff {R : Type*} [HyperAdd R] [Zero R] [One R] [Neg R] [Mul R]
    {S : Set R} :
    IsInducedHyperfield S ↔
      IsSubmultiring S ∧ (1 : R) ≠ 0 ∧ ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1 := Iff.rfl

/-- A subset `S : Set R` of a multiring is an induced hyperfield if and only if `S` is a
submultiring carrying a `KrasnerHyperfield` structure extending the induced submultiring
operations. -/
theorem isInducedHyperfield_iff_exists_krasnerHyperfield {R : Type*} [Multiring R] {S : Set R} :
    IsInducedHyperfield S ↔
      ∃ hS : IsSubmultiring S,
        ∃ hK : KrasnerHyperfield hS.toSubmultiring,
          hK.toHyperAdd = (inferInstance : HyperAdd hS.toSubmultiring) ∧
            hK.toZero = (inferInstance : Zero hS.toSubmultiring) ∧
            hK.toOne = (inferInstance : One hS.toSubmultiring) ∧
            hK.toNeg = (inferInstance : Neg hS.toSubmultiring) ∧
            hK.toMul = (inferInstance : Mul hS.toSubmultiring) := by
  constructor
  · rintro ⟨hS, h01, hinv⟩
    exact ⟨hS, hS.toSubmultiring.toKrasnerHyperfield h01 hinv, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hS, hK, _, hzero, hone, _, hmul⟩
    refine ⟨hS, ?_, fun x hx hx0 ↦ ?_⟩
    · intro h10
      obtain ⟨a, b, hab⟩ := hK.exists_pair_ne
      have h10' : @One.one _ hK.toOne = @Zero.zero _ hK.toZero := by
        rw [hone, hzero]; exact Subtype.ext h10
      exact hab (calc a = @Mul.mul _ hK.toMul a (@One.one _ hK.toOne) :=
            (@MulOneClass.mul_one _ hK.toMulOneClass a).symm
        _ = @Mul.mul _ hK.toMul a (@Zero.zero _ hK.toZero) := by rw [h10']
        _ = @Zero.zero _ hK.toZero := @MulZeroClass.mul_zero _ hK.toMulZeroClass a
        _ = @Mul.mul _ hK.toMul b (@Zero.zero _ hK.toZero) :=
            (@MulZeroClass.mul_zero _ hK.toMulZeroClass b).symm
        _ = @Mul.mul _ hK.toMul b (@One.one _ hK.toOne) := by rw [h10']
        _ = b := @MulOneClass.mul_one _ hK.toMulOneClass b)
    · have hx' : (⟨x, hx⟩ : hS.toSubmultiring) ≠ @Zero.zero _ hK.toZero := by
        rw [hzero]; intro h; exact hx0 (congrArg Subtype.val h)
      let y := @Inv.inv hS.toSubmultiring hK.toInv ⟨x, hx⟩
      have hmul' : @Mul.mul hS.toSubmultiring hK.toMul ⟨x, hx⟩ y = @One.one _ hK.toOne :=
        @GroupWithZero.mul_inv_cancel _ hK.toCommGroupWithZero.toGroupWithZero ⟨x, hx⟩ hx'
      rw [hmul, hone] at hmul'
      exact ⟨y.val, y.property, congrArg Subtype.val hmul'⟩

end Multiring

/-! ### Section 4: `Pi` Products and `Equiv` / `KrasnerEquiv` Transport -/

namespace Pi

/-- Pointwise hyperaddition on a dependent product `(∀ i, α i)`. -/
instance instHyperAdd {ι : Type*} {α : ι → Type*} [∀ i, HyperAdd (α i)] :
    HyperAdd (∀ i, α i) where
  hadd x y := {z | ∀ i, z i ∈ HyperAdd.hadd (x i) (y i)}

/-- Membership characterization for pointwise hyperaddition on dependent functions. -/
@[simp, grind =] theorem mem_hadd_iff {ι : Type*} {α : ι → Type*} [∀ i, HyperAdd (α i)]
    {x y z : ∀ i, α i} :
    z ∈ HyperAdd.hadd x y ↔ ∀ i, z i ∈ HyperAdd.hadd (x i) (y i) := Iff.rfl

/-- Pointwise `AddCanonicalHypergroup` instance on a dependent product `(∀ i, α i)`. -/
instance instAddCanonicalHypergroup {ι : Type*} {α : ι → Type*}
    [∀ i, AddCanonicalHypergroup (α i)] : AddCanonicalHypergroup (∀ i, α i) where
  hadd_nonempty x y :=
    ⟨fun i ↦ (Polygroup.hadd_nonempty (x i) (y i)).choose,
      fun i ↦ (Polygroup.hadd_nonempty (x i) (y i)).choose_spec⟩
  hadd_assoc a b c := by
    ext t; simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_iff]; constructor
    · rintro ⟨u, hu, ht⟩
      have hex : ∀ i, ∃ v : α i, v ∈ HyperAdd.hadd (b i) (c i) ∧ t i ∈ HyperAdd.hadd (a i) v :=
        fun i ↦ by
          have hmem : t i ∈ haddRight (HyperAdd.hadd (a i) (b i)) (c i) :=
            mem_haddRight_iff.mpr ⟨u i, hu i, ht i⟩
          rwa [Polygroup.hadd_assoc, mem_haddLeft_iff] at hmem
      exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
        fun i ↦ (hex i).choose_spec.2⟩
    · rintro ⟨v, hv, ht⟩
      have hex : ∀ i, ∃ u : α i, u ∈ HyperAdd.hadd (a i) (b i) ∧ t i ∈ HyperAdd.hadd u (c i) :=
        fun i ↦ by
          have hmem : t i ∈ haddLeft (a i) (HyperAdd.hadd (b i) (c i)) :=
            mem_haddLeft_iff.mpr ⟨v i, hv i, ht i⟩
          rwa [← Polygroup.hadd_assoc, mem_haddRight_iff] at hmem
      exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
        fun i ↦ (hex i).choose_spec.2⟩
  zero_hadd x := by ext t; simp [funext_iff]
  hadd_zero x := by ext t; simp [funext_iff]
  mem_hadd_rev {x y z} hz :=
    ⟨fun i ↦ (Polygroup.mem_hadd_rev (hz i)).1, fun i ↦ (Polygroup.mem_hadd_rev (hz i)).2⟩
  hadd_comm x y := by ext z; simp [AddCanonicalHypergroup.hadd_comm]

/-- Pointwise `Multiring` instance on a dependent product `(∀ i, α i)`. -/
instance instMultiring {ι : Type*} {α : ι → Type*} [∀ i, Multiring (α i)] :
    Multiring (∀ i, α i) :=
  { instAddCanonicalHypergroup, Pi.commMonoidWithZero with
    hadd_mul_subset := fun _ _ _ ↦ by
      rintro _ ⟨w, hw, rfl⟩ i
      exact Multiring.mem_hadd_mul_of_mem (hw i) }

/-- Pointwise `CommKrasnerHyperring` instance on a dependent product `(∀ i, α i)`. -/
instance instCommKrasnerHyperring {ι : Type*} {α : ι → Type*}
    [∀ i, CommKrasnerHyperring (α i)] : CommKrasnerHyperring (∀ i, α i) :=
  { instAddCanonicalHypergroup, Pi.commMonoidWithZero with
    mul_hadd := fun x y z ↦ by
      ext w; simp only [Set.mem_image, mem_hadd_iff]; constructor
      · rintro ⟨u, hu, rfl⟩ i
        exact (NonUnitalKrasnerHyperring.mul_hadd (x i) (y i) (z i)).subset ⟨u i, hu i, rfl⟩
      · intro hw
        have hex : ∀ i, ∃ u ∈ HyperAdd.hadd (y i) (z i), x i * u = w i := fun i ↦ by
          have hmi : w i ∈ HyperAdd.hadd (x i * y i) (x i * z i) := hw i
          rwa [← NonUnitalKrasnerHyperring.mul_hadd (x i) (y i) (z i), Set.mem_image] at hmi
        exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
          funext fun i ↦ (hex i).choose_spec.2⟩
    hadd_mul := fun x y z ↦ by
      ext w; simp only [Set.mem_image, mem_hadd_iff]; constructor
      · rintro ⟨u, hu, rfl⟩ i
        exact (NonUnitalKrasnerHyperring.hadd_mul (x i) (y i) (z i)).subset ⟨u i, hu i, rfl⟩
      · intro hw
        have hex : ∀ i, ∃ u ∈ HyperAdd.hadd (x i) (y i), u * z i = w i := fun i ↦ by
          have hmi : w i ∈ HyperAdd.hadd (x i * z i) (y i * z i) := hw i
          rwa [← NonUnitalKrasnerHyperring.hadd_mul (x i) (y i) (z i), Set.mem_image] at hmi
        exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
          funext fun i ↦ (hex i).choose_spec.2⟩ }

end Pi

section PiDiamondCheck
example {ι : Type*} {α : ι → Type*} [∀ i, CommKrasnerHyperring (α i)] :
    (Pi.instMultiring : Multiring (∀ i, α i)) =
      CommKrasnerHyperring.toMultiring (∀ i, α i) := rfl
end PiDiamondCheck

section Transport

/-- Pushforward of a `Multiring` structure along a bijection `e : R ≃ S`. -/
@[reducible] def Equiv.multiring {R S : Type*} [Multiring R] (e : R ≃ S) : Multiring S :=
  { e.canonicalHypergroup with
    mul := fun x' y' ↦ e (e.symm x' * e.symm y')
    one := e 1
    npow := fun n a' ↦ e (e.symm a' ^ n)
    mul_assoc := fun a' b' c' ↦ by
      change e (e.symm (e (e.symm a' * e.symm b')) * e.symm c') =
        e (e.symm a' * e.symm (e (e.symm b' * e.symm c')))
      simp [mul_assoc]
    one_mul := fun a' ↦ by change e (e.symm (e 1) * e.symm a') = a'; simp
    mul_one := fun a' ↦ by change e (e.symm a' * e.symm (e 1)) = a'; simp
    npow_zero := fun a' ↦ by change e (e.symm a' ^ 0) = e 1; simp
    npow_succ := fun n a' ↦ by
      change e (e.symm a' ^ (n + 1)) = e (e.symm (e (e.symm a' ^ n)) * e.symm a')
      simp [pow_succ]
    mul_comm := fun a' b' ↦ by
      change e (e.symm a' * e.symm b') = e (e.symm b' * e.symm a'); rw [mul_comm]
    zero_mul := fun a' ↦ by change e (e.symm (e 0) * e.symm a') = e 0; simp
    mul_zero := fun a' ↦ by change e (e.symm a' * e.symm (e 0)) = e 0; simp
    hadd_mul_subset := fun x' y' z' ↦ by
      rintro _ ⟨w', hw', rfl⟩
      change w' ∈ e '' HyperAdd.hadd (e.symm x') (e.symm y') at hw'
      rcases hw' with ⟨w, hw, rfl⟩
      refine ⟨w * e.symm z', ?_, ?_⟩
      · change w * e.symm z' ∈ HyperAdd.hadd (e.symm (e (e.symm x' * e.symm z')))
          (e.symm (e (e.symm y' * e.symm z')))
        simpa only [Equiv.symm_apply_apply] using Multiring.mem_hadd_mul_of_mem hw
      · change e (w * e.symm z') = e (e.symm (e w) * e.symm z')
        rw [e.symm_apply_apply] }

/-- A bijection `e : R ≃ S` forms a `KrasnerEquiv` against `e.multiring` on `S`. -/
def Equiv.multiringKrasnerEquiv {R S : Type*} [Multiring R] (e : R ≃ S) :
    @KrasnerEquiv R S _ _ _ e.multiring.toHyperAdd e.multiring.toZero e.multiring.toMul :=
  @KrasnerEquiv.mk R S _ _ _ e.multiring.toHyperAdd e.multiring.toZero e.multiring.toMul
    e.hypergroupEquiv fun x y ↦ by
      change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp only [Equiv.symm_apply_apply]

/-- Forward evaluation of `Equiv.multiringKrasnerEquiv`. -/
@[simp, grind =] theorem Equiv.multiringKrasnerEquiv_apply {R S : Type*} [Multiring R] (e : R ≃ S)
    (x : R) : e.multiringKrasnerEquiv x = e x := rfl

/-- Inverse evaluation of `Equiv.multiringKrasnerEquiv`. -/
@[simp, grind =] theorem Equiv.multiringKrasnerEquiv_symm_apply {R S : Type*} [Multiring R]
    (e : R ≃ S) (x' : S) :
    @KrasnerEquiv.symm R S _ _ _ e.multiring.toHyperAdd e.multiring.toZero e.multiring.toMul
      e.multiringKrasnerEquiv x' = e.symm x' := rfl

namespace KrasnerEquiv

/-- Every `KrasnerEquiv` between `MonoidWithZero` hyperstructures preserves natural powers. -/
@[simp, grind =] theorem map_pow {R S : Type*} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) (x : R) :
    ∀ n : ℕ, e (x ^ n) = e x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, e.map_mul, e.map_pow x n]

/-- A `KrasnerEquiv` commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet {R S : Type*} [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] (e : KrasnerEquiv R S) (A B : Set R) :
    e '' haddSet A B = haddSet (e '' A) (e '' B) :=
  e.toHypergroupEquiv.toHypergroupHom.image_haddSet A B

/-- A `KrasnerEquiv` commutes with finite-list hypersums `haddList`. -/
theorem image_haddList {R S : Type*} [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] (e : KrasnerEquiv R S) (l : List R) :
    e '' haddList l = haddList (l.map e) :=
  e.toHypergroupEquiv.toHypergroupHom.image_haddList l

/-- Transfers weak distributivity from `R` to `S` along a `KrasnerEquiv R S`, constructing a
`Multiring S` instance on an `AddCanonicalHypergroup` + `CommMonoid` carrier `S`. -/
@[instance_reducible] def multiring {R S : Type*} [Multiring R] [AddCanonicalHypergroup S]
    [CommMonoid S] (e : KrasnerEquiv R S) : Multiring S where
  zero_mul x' := by rw [← e.map_zero, ← e.apply_symm_apply x', ← e.map_mul, zero_mul]
  mul_zero x' := by rw [← e.map_zero, ← e.apply_symm_apply x', ← e.map_mul, mul_zero]
  hadd_mul_subset x' y' z' := by
    rintro _ ⟨w', hw', rfl⟩
    have hw_img : w' ∈ e '' HyperAdd.hadd (e.symm x') (e.symm y') := by
      rwa [e.image_hadd, e.apply_symm_apply, e.apply_symm_apply]
    rcases hw_img with ⟨w, hw, rfl⟩
    have hm : w * e.symm z' ∈ HyperAdd.hadd (e.symm x' * e.symm z') (e.symm y' * e.symm z') :=
      Multiring.mem_hadd_mul_of_mem hw
    have hem : e (w * e.symm z') ∈ e '' HyperAdd.hadd (e.symm x' * e.symm z')
        (e.symm y' * e.symm z') := ⟨w * e.symm z', hm, rfl⟩
    simpa only [e.image_hadd, e.map_mul, e.apply_symm_apply] using hem

end KrasnerEquiv
end Transport

/-! ### Section 5: Structural Predicates (Hyperbolic, Real Reduced, Formally Real) -/

namespace Multiring

/-- A multiring (or pointed hyperadditive structure with `1` and `-`) is hyperbolic if
`1 + (-1) = Set.univ`. -/
def IsHyperbolic (R : Type*) [HyperAdd R] [One R] [Neg R] : Prop :=
  HyperAdd.hadd (1 : R) (-1) = Set.univ

/-- Definitional unfolding of `Multiring.IsHyperbolic`. -/
lemma isHyperbolic_def (R : Type*) [HyperAdd R] [One R] [Neg R] :
    IsHyperbolic R = (HyperAdd.hadd (1 : R) (-1) = Set.univ) := rfl

/-- Elementwise characterization of `Multiring.IsHyperbolic`. -/
@[grind =] theorem isHyperbolic_iff {R : Type*} [HyperAdd R] [One R] [Neg R] :
    IsHyperbolic R ↔ ∀ x : R, x ∈ HyperAdd.hadd (1 : R) (-1) := Set.eq_univ_iff_forall

/-- A product `∀ i, α i` is hyperbolic if and only if each coordinate `α i` is hyperbolic. -/
theorem isHyperbolic_pi_iff {ι : Type*} {α : ι → Type*}
    [∀ i, HyperAdd (α i)] [∀ i, One (α i)] [∀ i, Neg (α i)] :
    IsHyperbolic (∀ i, α i) ↔ ∀ i, IsHyperbolic (α i) := by
  classical
  simp only [isHyperbolic_iff, Pi.mem_hadd_iff, Pi.one_apply, Pi.neg_apply]
  refine ⟨fun h i y ↦ ?_, fun h x i ↦ h i (x i)⟩
  simpa only [Function.update_self] using h (Function.update (1 : ∀ j, α j) i y) i

end Multiring

/-- Hyperbolicity is invariant under any `KrasnerEquiv` between polygroups preserving `1`. -/
theorem KrasnerEquiv.isHyperbolic_iff {R S : Type*} [Polygroup R] [Mul R] [One R]
    [Polygroup S] [Mul S] [One S] (e : KrasnerEquiv R S) (he1 : e 1 = 1) :
    Multiring.IsHyperbolic R ↔ Multiring.IsHyperbolic S := by
  simp only [Multiring.isHyperbolic_iff]
  constructor
  · intro h y
    have hm : e.symm y ∈ HyperAdd.hadd (1 : R) (-1) := h (e.symm y)
    have hem : e (e.symm y) ∈ e '' HyperAdd.hadd (1 : R) (-1) := ⟨e.symm y, hm, rfl⟩
    rwa [e.apply_symm_apply, e.image_hadd, he1, e.map_neg 1, he1] at hem
  · intro h x
    have hm : e x ∈ HyperAdd.hadd (1 : S) (-1) := h (e x)
    rw [← he1, ← e.map_neg 1, ← e.image_hadd] at hm
    rcases hm with ⟨z, hz, hzx⟩; exact e.injective hzx ▸ hz

namespace KrasnerHyperfield

/-- A Krasner hyperfield `F` is real reduced if `a ^ 3 = a` for all `a : F` and
`1 + 1 = {1}` (`∀ a ∈ 1 + 1, a = 1`). -/
def IsRealReduced (F : Type*) [KrasnerHyperfield F] : Prop :=
  (∀ a : F, a ^ 3 = a) ∧ ∀ a : F, a ∈ HyperAdd.hadd (1 : F) 1 → a = 1

/-- Definitional unfolding of `KrasnerHyperfield.IsRealReduced`. -/
lemma isRealReduced_def (F : Type*) [KrasnerHyperfield F] :
    IsRealReduced F = ((∀ a : F, a ^ 3 = a) ∧ ∀ a : F, a ∈ HyperAdd.hadd (1 : F) 1 → a = 1) :=
  rfl

/-- Characterization of `KrasnerHyperfield.IsRealReduced`. -/
@[grind =] lemma isRealReduced_iff {F : Type*} [KrasnerHyperfield F] :
    IsRealReduced F ↔ (∀ a : F, a ^ 3 = a) ∧ ∀ a : F, a ∈ HyperAdd.hadd (1 : F) 1 → a = 1 :=
  Iff.rfl

end KrasnerHyperfield

namespace Multiring

/-- Marshall's real reducedness predicate on a multiring `A`: `1 ≠ 0`, `a ^ 3 = a`,
`c ∈ a + a * b ^ 2 → c = a`, and `c, d ∈ a ^ 2 + b ^ 2 → c = d`. -/
def IsRealReduced (A : Type*) [HyperAdd A] [Zero A] [One A] [Mul A] [Pow A ℕ] : Prop :=
  (1 : A) ≠ 0 ∧ (∀ a : A, a ^ 3 = a) ∧
    (∀ a b c : A, c ∈ HyperAdd.hadd a (a * b ^ 2) → c = a) ∧
    ∀ a b c d : A, c ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → d ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → c = d

/-- Definitional unfolding of `Multiring.IsRealReduced`. -/
lemma isRealReduced_def (A : Type*) [HyperAdd A] [Zero A] [One A] [Mul A] [Pow A ℕ] :
    IsRealReduced A =
      ((1 : A) ≠ 0 ∧ (∀ a : A, a ^ 3 = a) ∧
        (∀ a b c : A, c ∈ HyperAdd.hadd a (a * b ^ 2) → c = a) ∧
        ∀ a b c d : A,
          c ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → d ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → c = d) := rfl

/-- Characterization of `Multiring.IsRealReduced`. -/
@[grind =] lemma isRealReduced_iff {A : Type*} [HyperAdd A] [Zero A] [One A] [Mul A] [Pow A ℕ] :
    IsRealReduced A ↔
      (1 : A) ≠ 0 ∧ (∀ a : A, a ^ 3 = a) ∧
        (∀ a b c : A, c ∈ HyperAdd.hadd a (a * b ^ 2) → c = a) ∧
        ∀ a b c d : A,
          c ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → d ∈ HyperAdd.hadd (a ^ 2) (b ^ 2) → c = d := Iff.rfl

end Multiring

/-- On any `KrasnerHyperfield F`, the hyperfield and multiring notions of real reducedness
coincide. -/
theorem KrasnerHyperfield.isRealReduced_iff_multiring (F : Type*) [KrasnerHyperfield F] :
    KrasnerHyperfield.IsRealReduced F ↔ Multiring.IsRealReduced F := by
  constructor
  · rintro ⟨h3, h11⟩
    have hsq : ∀ x : F, x ≠ 0 → x ^ 2 = 1 := fun x hx ↦
      mul_right_cancel₀ hx (by rw [← pow_succ, h3 x, one_mul])
    refine ⟨one_ne_zero, h3, fun a b c hc ↦ ?_, fun a b c d hc hd ↦ ?_⟩
    · by_cases ha : a = 0
      · subst ha; simpa only [zero_mul, Polygroup.zero_hadd, Set.mem_singleton_iff] using hc
      · by_cases hb : b = 0
        · subst hb; simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, Polygroup.hadd_zero, Set.mem_singleton_iff] using hc
        · rw [hsq b hb, mul_one, ← mul_one a, ← NonUnitalKrasnerHyperring.mul_hadd,
            Set.mem_image] at hc
          rcases hc with ⟨u, hu, rfl⟩; rw [h11 u hu, mul_one]
    · by_cases ha : a = 0
      · subst ha; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Polygroup.zero_hadd, Set.mem_singleton_iff] at hc hd; exact hc.trans hd.symm
      · by_cases hb : b = 0
        · subst hb; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Polygroup.hadd_zero, Set.mem_singleton_iff] at hc hd; exact hc.trans hd.symm
        · rw [hsq a ha, hsq b hb] at hc hd; exact (h11 c hc).trans (h11 d hd).symm
  · rintro ⟨_, h3, hadd, _⟩
    exact ⟨h3, fun a ha ↦ hadd 1 1 a (by simpa only [one_pow, mul_one] using ha)⟩

/-- Real reducedness is invariant under any `KrasnerEquiv` between `MonoidWithZero`
hyperstructures. -/
theorem KrasnerEquiv.isRealReduced_iff {R S : Type*} [HyperAdd R] [MonoidWithZero R]
    [HyperAdd S] [MonoidWithZero S] (e : KrasnerEquiv R S) :
    Multiring.IsRealReduced R ↔ Multiring.IsRealReduced S := by
  simp only [Multiring.isRealReduced_iff]
  constructor
  · rintro ⟨h10, h3, hadd, hsq⟩
    refine ⟨fun h ↦ h10 (EquivLike.injective e (by simpa only [e.map_one, e.map_zero] using h)),
      fun a' ↦ ?_, fun a' b' c' hc' ↦ ?_, fun a' b' c' d' hc' hd' ↦ ?_⟩
    · calc a' ^ 3 = (e (e.symm a')) ^ 3 := by rw [e.apply_symm_apply]
        _ = e (e.symm a' ^ 3) := (e.map_pow (e.symm a') 3).symm
        _ = e (e.symm a') := by rw [h3]
        _ = a' := e.apply_symm_apply a'
    · rw [← e.apply_symm_apply a', ← e.apply_symm_apply b', ← e.apply_symm_apply c',
        ← e.map_pow, ← e.map_mul, ← e.image_hadd] at hc'
      rcases hc' with ⟨z, hz, hzc⟩
      have hzc' : z = e.symm c' :=
        EquivLike.injective e (by simpa only [e.apply_symm_apply] using hzc)
      subst hzc'
      exact calc c' = e (e.symm c') := (e.apply_symm_apply c').symm
        _ = e (e.symm a') := congrArg e (hadd _ _ _ hz)
        _ = a' := e.apply_symm_apply a'
    · rw [← e.apply_symm_apply a', ← e.apply_symm_apply b', ← e.map_pow, ← e.map_pow,
        ← e.image_hadd] at hc' hd'
      rcases hc' with ⟨u, hu, rfl⟩; rcases hd' with ⟨v, hv, rfl⟩; rw [hsq _ _ _ _ hu hv]
  · rintro ⟨h10, h3, hadd, hsq⟩
    refine ⟨fun h ↦ h10 (by rw [← e.map_one, ← e.map_zero, h]), fun a ↦ ?_,
      fun a b c hc ↦ ?_, fun a b c d hc hd ↦ ?_⟩
    · exact EquivLike.injective e (by rw [e.map_pow, h3])
    · have hc' : e c ∈ HyperAdd.hadd (e a) (e a * (e b) ^ 2) := by
        rw [← e.map_pow, ← e.map_mul, ← e.image_hadd]; exact ⟨c, hc, rfl⟩
      exact EquivLike.injective e (hadd _ _ _ hc')
    · have hc' : e c ∈ HyperAdd.hadd ((e a) ^ 2) ((e b) ^ 2) := by
        rw [← e.map_pow, ← e.map_pow, ← e.image_hadd]; exact ⟨c, hc, rfl⟩
      have hd' : e d ∈ HyperAdd.hadd ((e a) ^ 2) ((e b) ^ 2) := by
        rw [← e.map_pow, ← e.map_pow, ← e.image_hadd]; exact ⟨d, hd, rfl⟩
      exact EquivLike.injective e (hsq _ _ _ _ hc' hd')

/-- A `HypergroupInclHom` satisfies `f '' haddList l ⊆ haddList (l.map f)` on finite lists. -/
theorem HypergroupInclHom.image_haddList_subset {H H' : Type*} [HyperAdd H] [Zero H]
    [HyperAdd H'] [Zero H'] (f : HypergroupInclHom H H') (l : List H) :
    f '' haddList l ⊆ haddList (l.map f) :=
  match l with
  | [] | [_] => by simp
  | x :: y :: xs => by
    rw [haddList_cons_cons, ← haddSet_singleton_left]
    refine (f.image_haddSet_subset {x} (haddList (y :: xs))).trans ?_
    rw [Set.image_singleton]
    simpa only [List.map_cons, haddList_cons_cons, ← haddSet_singleton_left] using
      haddSet_mono Set.Subset.rfl (f.image_haddList_subset (y :: xs))

namespace Multiring

/-- A multiring (or hyperadditive structure with `0, 1, -, *, ^`) is formally real if `-1` does
not belong to any finite multivalued sum of squares. -/
def IsFormallyReal (A : Type*) [HyperAdd A] [Zero A] [One A] [Neg A] [Pow A ℕ] : Prop :=
  ¬ ∃ l : List A, (∀ x ∈ l, ∃ y : A, x = y ^ 2) ∧ (-1 : A) ∈ haddList l

/-- Definitional unfolding of `Multiring.IsFormallyReal`. -/
lemma isFormallyReal_def (A : Type*) [HyperAdd A] [Zero A] [One A] [Neg A] [Pow A ℕ] :
    IsFormallyReal A =
      (¬ ∃ l : List A, (∀ x ∈ l, ∃ y : A, x = y ^ 2) ∧ (-1 : A) ∈ haddList l) := rfl

/-- Universal list characterization of `Multiring.IsFormallyReal`. -/
theorem isFormallyReal_iff {A : Type*} [HyperAdd A] [Zero A] [One A] [Neg A] [Pow A ℕ] :
    IsFormallyReal A ↔ ∀ l : List A, (∀ x ∈ l, ∃ y : A, x = y ^ 2) → (-1 : A) ∉ haddList l := by
  simp [isFormallyReal_def]

/-- `Fin`-indexed characterization of `Multiring.IsFormallyReal`. -/
theorem isFormallyReal_iff_fin {A : Type*} [HyperAdd A] [Zero A] [One A] [Neg A] [Pow A ℕ] :
    IsFormallyReal A ↔
      ∀ (k : ℕ) (f : Fin k → A), (-1 : A) ∉ haddList (List.ofFn fun i ↦ f i ^ 2) := by
  rw [isFormallyReal_iff]; constructor
  · intro h k f; refine h _ fun x hx ↦ ?_
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact ⟨f i, rfl⟩
  · intro h l hl hmem
    have hfin : ∀ i : Fin l.length, ∃ y : A, l[i] = y ^ 2 :=
        fun i ↦ hl l[i] (List.getElem_mem i.isLt)
    let f : Fin l.length → A := fun i ↦ (hfin i).choose
    have heq : (List.ofFn fun i ↦ f i ^ 2) = l := List.ext_getElem List.length_ofFn fun i hi _ ↦ by
      have hi' : i < l.length := by simpa using hi
      rw [List.getElem_ofFn]; exact (hfin ⟨i, hi'⟩).choose_spec.symm
    exact h l.length f (by rwa [heq])

/-- Failure of formal reality transfers forward along any `KrasnerInclHom` preserving `1`. -/
theorem not_isFormallyReal_of_krasnerInclHom {A B : Type*} [Polygroup A] [Monoid A]
    [Polygroup B] [Monoid B] (φ : KrasnerInclHom A B) (hφ1 : φ 1 = 1)
    (hA : ¬ IsFormallyReal A) : ¬ IsFormallyReal B := by
  rw [isFormallyReal_def] at hA ⊢; push Not at hA ⊢; rcases hA with ⟨l, hl, hneg⟩
  refine ⟨l.map φ, fun x' hx' ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hx' with ⟨x, hx, rfl⟩; rcases hl x hx with ⟨y, rfl⟩
    exact ⟨φ y, by rw [pow_two, pow_two, φ.map_mul]⟩
  · have hmem : φ (-1 : A) ∈ φ '' haddList l := ⟨-1, hneg, rfl⟩
    have hsub := φ.toHypergroupInclHom.image_haddList_subset l
    rw [KrasnerInclHom.coe_toHypergroupInclHom] at hsub
    rw [φ.map_neg (1 : A), hφ1] at hmem; exact hsub hmem

end Multiring

private lemma krasnerEquiv_map_one_of_monoid {R S : Type*} [HyperAdd R] [Zero R] [Monoid R]
    [HyperAdd S] [Zero S] [Monoid S] (e : KrasnerEquiv R S) : e 1 = 1 :=
  calc e 1 = e 1 * 1 := (mul_one (e 1)).symm
    _ = e 1 * e (e.symm 1) := by rw [e.apply_symm_apply]
    _ = e (1 * e.symm 1) := (e.map_mul 1 (e.symm 1)).symm
    _ = e (e.symm 1) := by rw [one_mul]
    _ = 1 := e.apply_symm_apply 1

/-- Formal reality is invariant under any `KrasnerEquiv` between unital polygroup multiring-like
structures. -/
theorem KrasnerEquiv.isFormallyReal_iff {R S : Type*} [Polygroup R] [Monoid R]
    [Polygroup S] [Monoid S] (e : KrasnerEquiv R S) :
    Multiring.IsFormallyReal R ↔ Multiring.IsFormallyReal S :=
  ⟨fun hR hS ↦ Multiring.not_isFormallyReal_of_krasnerInclHom e.symm.toInclHom
      (krasnerEquiv_map_one_of_monoid e.symm) (not_not.mpr hS) hR,
    fun hS hR ↦ Multiring.not_isFormallyReal_of_krasnerInclHom e.toInclHom
      (krasnerEquiv_map_one_of_monoid e) (not_not.mpr hR) hS⟩

/-! ### Section 6: Canonical Concrete Witnesses (`KrasnerTwo`, `SignHyperfield`,
`TriHyperMultiring`) -/

/-- Krasner's two-element hyperfield `K = {0, 1}` with `1 + 1 = {0, 1}`. -/
inductive KrasnerTwo : Type | zero | one deriving DecidableEq

namespace KrasnerTwo

/-- Scalar zero on `KrasnerTwo`. -/
instance instZero : Zero KrasnerTwo := ⟨.zero⟩

/-- Multiplicative identity on `KrasnerTwo`. -/
instance instOne : One KrasnerTwo := ⟨.one⟩

/-- Self-inverse negation `-x = x` on `KrasnerTwo`. -/
instance instNeg : Neg KrasnerTwo := ⟨fun x ↦ x⟩

/-- Multiplicative inversion `x⁻¹ = x` on `KrasnerTwo`. -/
instance instInv : Inv KrasnerTwo := ⟨fun x ↦ x⟩

/-- Multiplication on `KrasnerTwo`. -/
instance instMul : Mul KrasnerTwo :=
  ⟨fun x y ↦ match x, y with | .zero, _ | _, .zero => .zero | .one, .one => .one⟩

/-- Division on `KrasnerTwo`. -/
instance instDiv : Div KrasnerTwo := ⟨fun x y ↦ x * y⁻¹⟩

/-- Hyperaddition on `KrasnerTwo` (`1 + 1 = {0, 1}`). -/
instance instHyperAdd : HyperAdd KrasnerTwo where
  hadd x y := match x, y with | .zero, y => {y} | x, .zero => {x} | .one, .one => {.zero, .one}

/-- `KrasnerTwo` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial KrasnerTwo := ⟨⟨.zero, .one, by decide⟩⟩

/-- Negation on `KrasnerTwo` is the identity map. -/
@[simp, grind =] theorem neg_eq_self (x : KrasnerTwo) : -x = x := rfl

/-- Inversion on `KrasnerTwo` is the identity map. -/
@[simp, grind =] theorem inv_eq_self (x : KrasnerTwo) : x⁻¹ = x := rfl

/-- Hyperaddition `1 + 1 = {0, 1}` in `KrasnerTwo`. -/
@[simp, grind =] theorem hadd_one_one : HyperAdd.hadd (1 : KrasnerTwo) 1 = {0, 1} := rfl

/-- Full `KrasnerHyperfield` structure on `KrasnerTwo`. -/
instance instKrasnerHyperfield : KrasnerHyperfield KrasnerTwo where
  hadd_nonempty x y := by cases x <;> cases y <;> simp [HyperAdd.hadd]
  hadd_assoc a b c := by
    cases a <;> cases b <;> cases c <;> ext z <;> cases z <;>
      simp only [mem_haddRight_iff, mem_haddLeft_iff, HyperAdd.hadd,
        Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  zero_hadd x := by cases x <;> rfl
  hadd_zero x := by cases x <;> rfl
  mem_hadd_rev {x y z} hz := by
    cases x <;> cases y <;> cases z <;>
      simp only [HyperAdd.hadd, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢ <;>
      first | contradiction | decide
  hadd_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_hadd x y z := by
    cases x <;> cases y <;> cases z <;> ext w <;> cases w <;>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, HyperAdd.hadd,
        exists_eq_or_imp, exists_eq_left] <;> decide
  hadd_mul x y z := by
    cases x <;> cases y <;> cases z <;> ext w <;> cases w <;>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, HyperAdd.hadd,
        exists_eq_or_imp, exists_eq_left] <;> decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel x hx := by cases x with | zero => exact absurd rfl hx | one => rfl
  div_eq_mul_inv _ _ := rfl

/-- Canonical Krasner hyperfield isomorphism `KrasnerTwo ≃ KrasnerQuotient (⊤ : Subgroup ℚˣ)`. -/
def equivKrasnerQuotientRatTop : KrasnerEquiv KrasnerTwo (KrasnerQuotient (⊤ : Subgroup ℚˣ)) where
  toFun | .zero => 0 | .one => 1
  invFun := Quotient.lift (fun q : ℚ ↦ if q = 0 then KrasnerTwo.zero else KrasnerTwo.one)
    fun x y ⟨u, _, hy⟩ ↦ by simp only [hy, mul_eq_zero, u.ne_zero, or_false]
  left_inv x := by cases x <;> rfl
  right_inv q := by rcases KrasnerQuotient.eq_zero_or_eq_one_of_top q with rfl | rfl <;> rfl
  map_zero' := rfl
  image_hadd' x y := by
    cases x <;> cases y
    · change (fun x : KrasnerTwo ↦ match x with | .zero => 0 | .one => 1) '' {.zero} =
        HyperAdd.hadd (0 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 0
      rw [Set.image_singleton, Polygroup.zero_hadd]
    · change (fun x : KrasnerTwo ↦ match x with | .zero => 0 | .one => 1) '' {.one} =
        HyperAdd.hadd (0 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 1
      rw [Set.image_singleton, Polygroup.zero_hadd]
    · change (fun x : KrasnerTwo ↦ match x with | .zero => 0 | .one => 1) '' {.one} =
        HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 0
      rw [Set.image_singleton, Polygroup.hadd_zero]
    · change (fun x : KrasnerTwo ↦ match x with | .zero => 0 | .one => 1) '' {.zero, .one} =
        HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 1
      rw [krasnerQuotientRatTop_hadd_one_one, Set.image_pair]
  map_mul' x y := by cases x <;> cases y <;> simp

/-- Evaluation of `KrasnerTwo.equivKrasnerQuotientRatTop` at `0`. -/
@[simp, grind =] theorem equivKrasnerQuotientRatTop_zero : equivKrasnerQuotientRatTop 0 = 0 := rfl

/-- Evaluation of `KrasnerTwo.equivKrasnerQuotientRatTop` at `1`. -/
@[simp, grind =] theorem equivKrasnerQuotientRatTop_one : equivKrasnerQuotientRatTop 1 = 1 := rfl

/-- `KrasnerTwo` is hyperbolic (`1 - 1 = Set.univ`). -/
theorem isHyperbolic : Multiring.IsHyperbolic KrasnerTwo :=
  Multiring.isHyperbolic_iff.mpr fun x ↦ by
    cases x <;> simp only [neg_eq_self, hadd_one_one, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> decide

/-- `KrasnerTwo` is not real reduced (`0 ∈ 1 + 1` with `0 ≠ 1`). -/
theorem not_isRealReduced : ¬ KrasnerHyperfield.IsRealReduced KrasnerTwo := fun ⟨_, h11⟩ ↦
  zero_ne_one (h11 0 (by simp))

/-- `KrasnerTwo` is not formally real (`-1 = 1 ∈ haddList [1 ^ 2]`). -/
theorem not_isFormallyReal : ¬ Multiring.IsFormallyReal KrasnerTwo := fun h ↦
  Multiring.isFormallyReal_iff.mp h [1] (fun _ hx ↦ ⟨1, by simp_all⟩) (by simp)

end KrasnerTwo

/-- The three-element sign hyperfield `Q₂ = {-1, 0, 1}` with `1 + 1 = {1}`, `(-1) + (-1) = {-1}`,
and `1 + (-1) = {-1, 0, 1}`. -/
inductive SignHyperfield : Type | negOne | zero | one deriving DecidableEq

namespace SignHyperfield

/-- Scalar zero on `SignHyperfield`. -/
instance instZero : Zero SignHyperfield := ⟨.zero⟩

/-- Multiplicative identity on `SignHyperfield`. -/
instance instOne : One SignHyperfield := ⟨.one⟩

/-- Sign negation on `SignHyperfield`. -/
instance instNeg : Neg SignHyperfield :=
  ⟨fun x ↦ match x with | .negOne => .one | .zero => .zero | .one => .negOne⟩

/-- Multiplicative inversion `x⁻¹ = x` on `SignHyperfield`. -/
instance instInv : Inv SignHyperfield := ⟨fun x ↦ x⟩

/-- Sign multiplication on `SignHyperfield`. -/
instance instMul : Mul SignHyperfield :=
  ⟨fun x y ↦ match x, y with
    | .zero, _ | _, .zero => .zero
    | .one, y => y | x, .one => x | .negOne, .negOne => .one⟩

/-- Division on `SignHyperfield`. -/
instance instDiv : Div SignHyperfield := ⟨fun x y ↦ x * y⁻¹⟩

/-- Sign hyperaddition on `SignHyperfield`. -/
instance instHyperAdd : HyperAdd SignHyperfield where
  hadd x y := match x, y with
    | .zero, y => {y} | x, .zero => {x}
    | .one, .one => {.one} | .negOne, .negOne => {.negOne}
    | .one, .negOne | .negOne, .one => {.negOne, .zero, .one}

/-- `SignHyperfield` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial SignHyperfield := ⟨⟨.zero, .one, by decide⟩⟩

/-- Inversion on `SignHyperfield` is the identity map. -/
@[simp, grind =] theorem inv_eq_self (x : SignHyperfield) : x⁻¹ = x := rfl

/-- Hyperaddition `1 + 1 = {1}` in `SignHyperfield`. -/
@[simp, grind =] theorem hadd_one_one : HyperAdd.hadd (1 : SignHyperfield) 1 = {1} := rfl

/-- Hyperaddition `(-1) + (-1) = {-1}` in `SignHyperfield`. -/
@[simp, grind =] theorem hadd_negOne_negOne :
    HyperAdd.hadd (-1 : SignHyperfield) (-1) = {-1} := rfl

/-- Hyperaddition `1 + (-1) = {-1, 0, 1}` in `SignHyperfield`. -/
@[simp, grind =] theorem hadd_one_negOne :
    HyperAdd.hadd (1 : SignHyperfield) (-1) = {-1, 0, 1} := rfl

/-- Hyperaddition `(-1) + 1 = {-1, 0, 1}` in `SignHyperfield`. -/
@[simp, grind =] theorem hadd_negOne_one :
    HyperAdd.hadd (-1 : SignHyperfield) 1 = {-1, 0, 1} := rfl

/-- Full `KrasnerHyperfield` structure on `SignHyperfield`. -/
instance instKrasnerHyperfield : KrasnerHyperfield SignHyperfield where
  hadd_nonempty x y := by cases x <;> cases y <;> simp [HyperAdd.hadd]
  hadd_assoc a b c := by
    cases a <;> cases b <;> cases c <;> ext z <;> cases z <;>
      simp only [mem_haddRight_iff, mem_haddLeft_iff, HyperAdd.hadd,
        Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] <;> decide
  zero_hadd x := by cases x <;> rfl
  hadd_zero x := by cases x <;> rfl
  mem_hadd_rev {x y z} hz := by
    cases x <;> cases y <;> cases z <;>
      simp only [HyperAdd.hadd, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢ <;>
      first | contradiction | decide
  hadd_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_hadd x y z := by
    cases x <;> cases y <;> cases z <;> ext w <;> cases w <;>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, HyperAdd.hadd,
        exists_eq_or_imp, exists_eq_left] <;> decide
  hadd_mul x y z := by
    cases x <;> cases y <;> cases z <;> ext w <;> cases w <;>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, HyperAdd.hadd,
        exists_eq_or_imp, exists_eq_left] <;> decide
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel x hx := by
    cases x with | negOne => rfl | zero => exact absurd rfl hx | one => rfl
  div_eq_mul_inv _ _ := rfl

/-- `SignHyperfield` is real reduced (`a ^ 3 = a` and `1 + 1 = {1}`). -/
theorem isRealReduced : KrasnerHyperfield.IsRealReduced SignHyperfield :=
  ⟨fun a ↦ by cases a <;> rfl, fun a ha ↦ by simpa using ha⟩

private lemma haddList_nonneg_of_mem {l : List SignHyperfield}
    (hl : ∀ x ∈ l, x = 0 ∨ x = 1) : ∀ s ∈ haddList l, s = 0 ∨ s = 1 := by
  match l with
  | [] => intro s hs; simp only [haddList_nil, Set.mem_singleton_iff] at hs; exact .inl hs
  | [x] =>
    intro s hs; simp only [haddList_singleton, Set.mem_singleton_iff] at hs
    exact hs ▸ hl x List.mem_cons_self
  | x :: y :: xs =>
    intro s hs; rw [haddList_cons_cons, mem_haddLeft_iff] at hs
    rcases hs with ⟨t, ht, hst⟩
    have hx := hl x List.mem_cons_self
    have ht' := haddList_nonneg_of_mem (fun u hu ↦ hl u (List.mem_cons_of_mem x hu)) t ht
    rcases hx with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp at hst <;> tauto

/-- `SignHyperfield` is formally real (`-1` is not a finite hypersum of squares). -/
theorem isFormallyReal : Multiring.IsFormallyReal SignHyperfield := by
  rw [Multiring.isFormallyReal_iff]; intro l hl hneg
  have hl01 : ∀ x ∈ l, x = 0 ∨ x = 1 := fun x hx ↦ by
    rcases hl x hx with ⟨y, rfl⟩; cases y <;> decide
  rcases haddList_nonneg_of_mem hl01 (-1) hneg with h | h <;> exact absurd h (by decide)

/-- `SignHyperfield` is hyperbolic (`1 + (-1) = {-1, 0, 1} = Set.univ`). -/
theorem isHyperbolic : Multiring.IsHyperbolic SignHyperfield :=
  Multiring.isHyperbolic_iff.mpr fun x ↦ by
    cases x <;> simp only [hadd_one_negOne, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

end SignHyperfield

/-- Non-hyperbolic Krasner hyperfield witness: `DiscreteHyper ℚ` is a nontrivial
`KrasnerHyperfield` that is not hyperbolic (`1 ∉ 1 + (-1) = {0}`). -/
theorem exists_krasnerHyperfield_not_isHyperbolic :
    ∃ (K : Type) (hK : KrasnerHyperfield K),
      Nontrivial K ∧ ¬ @Multiring.IsHyperbolic K hK.toHyperAdd hK.toOne hK.toNeg := by
  refine ⟨DiscreteHyper ℚ, inferInstance, inferInstance, fun h ↦ ?_⟩
  have h1 := Multiring.isHyperbolic_iff.mp h (1 : DiscreteHyper ℚ)
  have h0 : (1 : DiscreteHyper ℚ) ∈ ({⟨(1 : ℚ) + (-1 : ℚ)⟩} : Set (DiscreteHyper ℚ)) := h1
  rw [add_neg_cancel, Set.mem_singleton_iff] at h0
  exact absurd (congrArg DiscreteHyper.val h0) one_ne_zero

/-- Three-element non-distributive multiring `{0, 1, a}` with `a * a = a`, `-x = x`,
`1 + 1 = {0, 1}`, `1 + a = {a}`, and `a + a = {0, 1, a}`. -/
inductive TriHyperMultiring : Type | zero | one | a deriving DecidableEq

namespace TriHyperMultiring

/-- Scalar zero on `TriHyperMultiring`. -/
instance instZero : Zero TriHyperMultiring := ⟨.zero⟩

/-- Multiplicative identity on `TriHyperMultiring`. -/
instance instOne : One TriHyperMultiring := ⟨.one⟩

/-- Self-inverse negation `-x = x` on `TriHyperMultiring`. -/
instance instNeg : Neg TriHyperMultiring := ⟨fun x ↦ x⟩

/-- Multiplication on `TriHyperMultiring` (`a * a = a`). -/
instance instMul : Mul TriHyperMultiring :=
  ⟨fun x y ↦ match x, y with
    | .zero, _ | _, .zero => .zero | .one, y => y | x, .one => x | .a, .a => .a⟩

/-- Hyperaddition on `TriHyperMultiring`. -/
instance instHyperAdd : HyperAdd TriHyperMultiring where
  hadd x y := match x, y with
    | .zero, y => {y} | x, .zero => {x}
    | .one, .one => {.zero, .one} | .one, .a | .a, .one => {.a}
    | .a, .a => {.zero, .one, .a}

/-- `TriHyperMultiring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial TriHyperMultiring := ⟨⟨.zero, .one, by decide⟩⟩

/-- Negation on `TriHyperMultiring` is the identity map. -/
@[simp, grind =] theorem neg_eq_self (x : TriHyperMultiring) : -x = x := rfl

/-- Idempotence `a * a = a` in `TriHyperMultiring`. -/
@[simp, grind =] theorem mul_a_a :
    TriHyperMultiring.a * TriHyperMultiring.a = TriHyperMultiring.a := rfl

/-- Hyperaddition `1 + 1 = {0, 1}` in `TriHyperMultiring`. -/
@[simp, grind =] theorem hadd_one_one :
    HyperAdd.hadd (1 : TriHyperMultiring) 1 = {0, 1} := rfl

/-- Hyperaddition `1 + a = {a}` in `TriHyperMultiring`. -/
@[simp, grind =] theorem hadd_one_a :
    HyperAdd.hadd (1 : TriHyperMultiring) TriHyperMultiring.a = {TriHyperMultiring.a} := rfl

/-- Hyperaddition `a + 1 = {a}` in `TriHyperMultiring`. -/
@[simp, grind =] theorem hadd_a_one :
    HyperAdd.hadd TriHyperMultiring.a (1 : TriHyperMultiring) = {TriHyperMultiring.a} := rfl

/-- Hyperaddition `a + a = {0, 1, a}` in `TriHyperMultiring`. -/
@[simp, grind =] theorem hadd_a_a :
    HyperAdd.hadd TriHyperMultiring.a TriHyperMultiring.a = {0, 1, TriHyperMultiring.a} := rfl

/-- Full `Multiring` structure on `TriHyperMultiring`. -/
instance instMultiring : Multiring TriHyperMultiring where
  hadd_nonempty x y := by cases x <;> cases y <;> simp [HyperAdd.hadd]
  hadd_assoc x y z := by
    cases x <;> cases y <;> cases z <;> ext w <;> cases w <;>
      simp only [mem_haddRight_iff, mem_haddLeft_iff, HyperAdd.hadd,
        Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] <;> decide
  zero_hadd x := by cases x <;> rfl
  hadd_zero x := by cases x <;> rfl
  mem_hadd_rev {x y z} hz := by
    cases x <;> cases y <;> cases z <;>
      simp only [HyperAdd.hadd, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢ <;>
      first | contradiction | decide
  hadd_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  hadd_mul_subset x y z := by
    rintro w ⟨u, hu, rfl⟩
    cases x <;> cases y <;> cases z <;> cases u <;>
      simp only [HyperAdd.hadd, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢ <;>
      first | contradiction | decide

/-- `TriHyperMultiring` is not hyperbolic (`a ∉ 1 + (-1) = {0, 1}`). -/
theorem not_isHyperbolic : ¬ Multiring.IsHyperbolic TriHyperMultiring := fun h ↦ by
  have ha := Multiring.isHyperbolic_iff.mp h TriHyperMultiring.a; simp at ha

/-- `TriHyperMultiring` fails distributivity: `(1 + 1) * a = {0, a} ≠ {0, 1, a} = a + a`. -/
theorem not_isDistributive :
    ¬ Hyperop.IsDistributive (HyperAdd.hadd (H := TriHyperMultiring)) (· * ·) := by
  intro hd
  have h1 : (1 : TriHyperMultiring) ∈ (· * TriHyperMultiring.a) ''
      HyperAdd.hadd (1 : TriHyperMultiring) 1 := by
    rw [hd.right_distrib 1 1 TriHyperMultiring.a, one_mul]; simp
  rcases h1 with ⟨u, _, hu⟩; cases u <;> exact absurd hu (by decide)

end TriHyperMultiring

/-- Separation witness between `Multiring` and `KrasnerHyperring`: `TriHyperMultiring` is a
nontrivial `Multiring` admitting no `KrasnerHyperring` structure sharing its hyperaddition and
multiplication. -/
theorem exists_multiring_not_krasnerHyperring :
    ∃ (R : Type) (hM : Multiring R), Nontrivial R ∧
      ¬ ∃ hK : KrasnerHyperring R, hK.toHyperAdd = hM.toHyperAdd ∧ hK.toMul = hM.toMul := by
  refine ⟨TriHyperMultiring, inferInstance, inferInstance, ?_⟩
  rintro ⟨hK, hadd_eq, hmul_eq⟩
  apply TriHyperMultiring.not_isDistributive
  have hd := @NonUnitalKrasnerHyperring.isDistributive TriHyperMultiring
    hK.toNonUnitalKrasnerHyperring
  convert hd <;> [exact hadd_eq.symm; exact hmul_eq.symm]

end
