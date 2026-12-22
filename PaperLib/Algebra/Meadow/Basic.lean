module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic

/-!
# Pre-Meadows, Common Meadows, Ring Fibers, and Transition Maps

Foundational algebraic theory of pre-meadows, pre-meadows with absorbent element `abf`, common
meadows, bounded meet-semilattices of zero-multiples, commutative ring fibers, functorial
transition ring homomorphisms, pre-meadow homomorphisms and equivalences, and sub-pre-meadows.

In a pre-meadow `P`, multiplication by `0` need not annihilate elements; instead `x + (-x) = 0 * x`
and `0 * (x + y) = 0 * x * y`. Consequently the image `ZeroMul P` of `0 * ·` forms a bounded-above
meet-semilattice (and an idempotent commutative monoid with zero under `PreMeadowWithA P`), each
fiber `Fiber P e = {x : P | 0 * x = e.val}` carries a canonical `CommRing` structure with additive
identity `e.val` and multiplicative identity `1 + e.val`, and `P` decomposes as the dependent sum
`Σ e : ZeroMul P, Fiber P e` linked by unital ring homomorphisms `transitionMap`.

## Main declarations
- `PreMeadow`, `PreMeadow.IsPreMeadowWithA`, `PreMeadow.ofCommRing`
- `PreMeadowWithA`, `PreMeadowWithA.abf`, `PreMeadowWithA.IsCommonMeadow`
- `CommonMeadow`, `PUnit.instCommonMeadow`
- `PreMeadow.ZeroMul`, `PreMeadow.zeroMulOf`, `PreMeadow.Fiber`, `PreMeadow.fiberOf`,
  `PreMeadow.fiberSigmaEquiv`, `PreMeadow.transitionMap`
- `PreMeadowHom`, `PreMeadow.ZeroMul.map`, `PreMeadow.Fiber.map`
- `PreMeadowEquiv`, `PreMeadow.ZeroMul.orderIso`, `PreMeadow.Fiber.ringEquiv`
- `SubPreMeadow`, `SubPreMeadow.subtypeHom`, `SubPreMeadow.preMeadowWithA`

## References

* João Dias, Bruno Dinis, *Flasque Meadows*, arXiv:2407.08375 (2024) (source licensed under CC0
  1.0).
-/

@[expose] public section

universe u v w

/-! ### Pre-meadows and equational calculus -/

/-- A pre-meadow is a commutative additive and multiplicative monoid equipped with an involutive
unary negation, binary subtraction `x - y = x + -y`, distributivity of multiplication over
addition, and the weakened additive-inverse laws `x + -x = 0 * x` and `0 * (x + y) = 0 * x * y`. -/
class PreMeadow (P : Type u) extends AddCommMonoid P, CommMonoid P, Sub P, InvolutiveNeg P,
    Distrib P where
  sub := fun x y ↦ x + -y
  right_distrib := fun x y z ↦ by simp only [mul_comm _ z, left_distrib]
  /-- Subtraction is addition of the additive inverse. -/
  sub_eq_add_neg : ∀ x y : P, x - y = x + -y := by intros; rfl
  /-- Weakened additive inverse law `(P₄)`: `x + -x = 0 * x`. -/
  add_neg_eq_zero_mul : ∀ x : P, x + -x = 0 * x
  /-- Zero-multiple of a sum `(P₁₀)`: `0 * (x + y) = 0 * x * y`. -/
  zero_mul_add : ∀ x y : P, 0 * (x + y) = 0 * x * y

attribute [simp, grind =] PreMeadow.add_neg_eq_zero_mul PreMeadow.zero_mul_add

namespace PreMeadow

section EquationalCalculus
variable {P : Type u} [PreMeadow P]

/-- Right multiplicative unitality specialized to `0`. -/
theorem zero_mul_one : (0 : P) * 1 = 0 := mul_one 0
/-- Left multiplicative unitality specialized to `0`. -/
theorem one_mul_zero : (1 : P) * 0 = 0 := one_mul 0

/-- In any pre-meadow, `0 * 0 = 0`. -/
@[simp, grind =] theorem zero_mul_zero : (0 : P) * 0 = 0 := by
  calc (0 : P) * 0 = 0 * 1 * 0 := by rw [mul_one]
    _ = 0 * (1 + 0) := (zero_mul_add 1 0).symm
    _ = 0 := by rw [add_zero, mul_one]

/-- In any pre-meadow, `-0 = 0`. -/
@[simp, grind =] theorem neg_zero_eq : -(0 : P) = 0 := by
  rw [← zero_add (-(0 : P)), add_neg_eq_zero_mul, zero_mul_zero]

@[simp, grind =] theorem neg_add_eq_zero_mul (x : P) : -x + x = 0 * x := by
  rw [add_comm, add_neg_eq_zero_mul]

/-- Every element absorbs its own zero-multiple additively on the right: `x + 0 * x = x`. -/
@[simp, grind =] theorem add_zero_mul (x : P) : x + 0 * x = x := by
  calc x + 0 * x = 1 * x + 0 * x := by rw [one_mul]
    _ = (1 + 0) * x := (right_distrib 1 0 x).symm
    _ = x := by rw [add_zero, one_mul]

/-- Every element absorbs its own zero-multiple additively on the left: `0 * x + x = x`. -/
@[simp, grind =] theorem zero_mul_add_self (x : P) : 0 * x + x = x := by
  rw [add_comm, add_zero_mul]
/-- Self-subtraction equals multiplication by zero: `x - x = 0 * x`. -/
@[simp, grind =] theorem sub_self_eq_zero_mul (x : P) : x - x = 0 * x := by
  rw [sub_eq_add_neg, add_neg_eq_zero_mul]
/-- Multiplication by zero is invariant under negation: `0 * (-x) = 0 * x`. -/
@[grind =] theorem zero_mul_neg (x : P) : 0 * (-x) = 0 * x := by
  rw [← add_neg_eq_zero_mul (-x), neg_neg, add_comm, add_neg_eq_zero_mul]
/-- In any pre-meadow, `0 * (-1) = 0`. -/
theorem zero_mul_neg_one : (0 : P) * (-1) = 0 := by rw [zero_mul_neg, mul_one]

/-- Multiplying on the left by `-1` negates elements: `(-1) * x = -x`. -/
@[grind =] theorem neg_one_mul (x : P) : (-1) * x = -x := by
  have hx : x + (-1) * x = 0 * x := by
    calc x + (-1) * x = (1 + -1) * x := by rw [right_distrib, one_mul]
      _ = 0 * x := by rw [add_neg_eq_zero_mul, mul_one]
  calc (-1) * x = (0 + -1) * x := by rw [zero_add]
    _ = (-x + x) + (-1) * x := by rw [right_distrib, neg_add_eq_zero_mul]
    _ = -x + (x + (-1) * x) := add_assoc (-x) x ((-1) * x)
    _ = -x := by rw [hx, ← zero_mul_neg, add_zero_mul]

/-- Multiplying on the right by `-1` negates elements: `x * (-1) = -x`. -/
@[grind =] theorem mul_neg_one (x : P) : x * (-1) = -x := by rw [mul_comm, neg_one_mul]
@[simp, grind =] theorem neg_mul_eq (x y : P) : (-x) * y = -(x * y) := by
  rw [← neg_one_mul x, mul_assoc, neg_one_mul]
/-- Negation pulls into the left factor of a product: `-(x * y) = (-x) * y`. -/
theorem neg_mul_eq_neg_mul (x y : P) : -(x * y) = (-x) * y := (neg_mul_eq x y).symm
/-- Negation pulls out of the right factor of a product: `x * (-y) = -(x * y)`. -/
@[simp, grind =] theorem mul_neg_eq_neg_mul (x y : P) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul_eq, mul_comm]
/-- Negation distributes over addition in any pre-meadow: `-(x + y) = -x + -y`. -/
@[simp, grind =] theorem neg_add_distrib (x y : P) : -(x + y) = -x + -y := by
  rw [← neg_one_mul (x + y), left_distrib, neg_one_mul, neg_one_mul]
/-- Every zero-multiple is fixed by negation: `-(0 * x) = 0 * x`. -/
@[simp, grind =] theorem neg_zero_mul (x : P) : -(0 * x) = 0 * x := by
  rw [← neg_mul_eq, neg_zero_eq]
/-- Multiplication by `0` is idempotent as an endomap: `0 * (0 * x) = 0 * x`. -/
@[simp, grind =] theorem zero_mul_zero_mul (x : P) : 0 * (0 * x) = 0 * x := by
  rw [← mul_assoc, zero_mul_zero]

/-- An element absorbs into its own zero-multiple on the right: `0 * x * x = 0 * x`. -/
@[simp, grind =] theorem zero_mul_mul_self (x : P) : 0 * x * x = 0 * x := by
  calc 0 * x * x = -(0 * (x * x)) := by rw [neg_zero_mul, mul_assoc]
    _ = 0 * x * (-x) := by rw [← mul_assoc, mul_neg_eq_neg_mul]
    _ = 0 * x := by rw [← zero_mul_add, add_neg_eq_zero_mul, zero_mul_zero_mul]

/-- An element absorbs into its own zero-multiple on the left: `x * (0 * x) = 0 * x`. -/
@[simp, grind =] theorem mul_zero_mul_self (x : P) : x * (0 * x) = 0 * x := by
  rw [mul_comm, zero_mul_mul_self]
/-- The product of two zero-multiples `(0 * x) * (0 * y)` equals `0 * x * y`. -/
theorem zero_mul_mul_zero_mul (x y : P) : (0 * x) * (0 * y) = 0 * x * y := by
  rw [mul_mul_mul_comm, zero_mul_zero, mul_assoc]
/-- Every zero-multiple is multiplicatively idempotent: `(0 * x) * (0 * x) = 0 * x`. -/
@[simp, grind =] theorem zero_mul_idem_mul (x : P) : (0 * x) * (0 * x) = 0 * x := by
  rw [zero_mul_mul_zero_mul, zero_mul_mul_self]
/-- The sum of two zero-multiples equals their product: `0 * x + 0 * y = 0 * x * y`. -/
@[simp, grind =] theorem zero_mul_add_zero_mul (x y : P) : 0 * x + 0 * y = 0 * x * y := by
  rw [← left_distrib, zero_mul_add]
/-- Every zero-multiple is additively idempotent: `0 * x + 0 * x = 0 * x`. -/
theorem zero_mul_idem_add (x : P) : 0 * x + 0 * x = 0 * x := by
  rw [zero_mul_add_zero_mul, zero_mul_mul_self]
/-- Zero-multiple of a product: `0 * (x * y) = 0 * x * y`. -/
theorem zero_mul_mul (x y : P) : 0 * (x * y) = 0 * x * y := (mul_assoc 0 x y).symm
/-- Zero-multiple of a difference: `0 * (x - y) = 0 * x * y`. -/
@[simp, grind =] theorem zero_mul_sub (x y : P) : 0 * (x - y) = 0 * x * y := by
  rw [sub_eq_add_neg, left_distrib, zero_mul_neg, zero_mul_add_zero_mul]
/-- If `e` is a zero-multiple below `0 * x` (`e * (0 * x) = e`), then `x * e = e`. -/
theorem mul_zero_mul_of_eq {x e : P} (he : 0 * e = e) (hle : e * (0 * x) = e) : x * e = e := by
  rw [← he, ← mul_assoc, mul_comm x 0, mul_comm _ e, he, hle]
/-- If `e` is a zero-multiple with `e * (0 * x) = e`, multiplying `x` by `1 + e` gives `x + e`. -/
theorem mul_one_add_zero_mul_of_eq {x e : P} (he : 0 * e = e) (hle : e * (0 * x) = e) :
    x * (1 + e) = x + e := by
  rw [left_distrib, mul_one, mul_zero_mul_of_eq he hle]

/-- In any pre-meadow, `1 + y = 0` forces `y = -1`. -/
theorem eq_neg_one_of_one_add_eq_zero {y : P} (h : 1 + y = 0) : y = -1 := by
  calc y = 0 * 1 + y := by rw [mul_one, zero_add]
    _ = -1 + (1 + y) := by rw [← neg_add_eq_zero_mul, add_assoc]
    _ = -1 := by rw [h, add_zero]

end EquationalCalculus

/-- Every commutative ring `R` carries a canonical `PreMeadow` structure in which `0 * x = 0`. -/
@[instance_reducible]
def ofCommRing (R : Type u) [CommRing R] : PreMeadow R where
  toAddCommMonoid := inferInstance
  toCommMonoid := inferInstance
  toSub := inferInstance
  toInvolutiveNeg := inferInstance
  left_distrib := left_distrib
  right_distrib := right_distrib
  sub_eq_add_neg := _root_.sub_eq_add_neg
  add_neg_eq_zero_mul x := by rw [add_neg_cancel, zero_mul]
  zero_mul_add x y := by simp

/-! ### Pre-meadows with absorbent element `abf` -/

/-- Predicate asserting that a pre-meadow `P` admits a unique zero-multiple `a` whose fiber
`{x : P | 0 * x = a}` is a singleton and which is additively absorbent (`∀ x, x + a = a`). -/
def IsPreMeadowWithA (P : Type u) [PreMeadow P] : Prop :=
  ∃ a : P, 0 * a = a ∧ (∀ x : P, 0 * x = a → x = a) ∧
    (∀ z : P, (∃ w : P, 0 * w = z) → (∀ x y : P, 0 * x = z → 0 * y = z → x = y) → z = a) ∧
    ∀ x : P, x + a = a

/-- Unfolding lemma for `IsPreMeadowWithA`. -/
theorem isPreMeadowWithA_def (P : Type u) [PreMeadow P] :
    IsPreMeadowWithA P ↔
      ∃ a : P, 0 * a = a ∧ (∀ x : P, 0 * x = a → x = a) ∧
        (∀ z : P, (∃ w : P, 0 * w = z) → (∀ x y : P, 0 * x = z → 0 * y = z → x = y) → z = a) ∧
        ∀ x : P, x + a = a := Iff.rfl

private theorem mem_range_zero_mul_iff {P : Type u} [PreMeadow P] {z : P} :
    z ∈ Set.range ((0 : P) * ·) ↔ 0 * z = z :=
  ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, zero_mul_zero_mul], fun hz ↦ ⟨z, hz⟩⟩

private theorem fiber_ncard_eq_one_iff {P : Type u} [PreMeadow P] {z : P} (hz : 0 * z = z) :
    ({x : P | 0 * x = z}).ncard = 1 ↔ ∀ x : P, 0 * x = z → x = z := by
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨c, hc⟩ x hx ↦ ?_, fun h ↦ ⟨z, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩⟩
  · have hxm : x ∈ {y : P | 0 * y = z} := hx
    have hzm : z ∈ {y : P | 0 * y = z} := hz
    rw [hc, Set.mem_singleton_iff] at hxm hzm
    exact hxm.trans hzm.symm
  · exact Set.mem_singleton_iff.mpr (h x hx)
  · rintro rfl; exact hz

/-- Characterization of `IsPreMeadowWithA P` via `Subsingleton {x : P // 0 * x = z}` on fibers over
`Set.range (0 * ·)`. -/
theorem isPreMeadowWithA_iff_subsingleton (P : Type u) [PreMeadow P] :
    IsPreMeadowWithA P ↔
      (∃! z, z ∈ Set.range ((0 : P) * ·) ∧ Subsingleton {x : P // 0 * x = z}) ∧
        ∀ z ∈ Set.range ((0 : P) * ·), Subsingleton {x : P // 0 * x = z} →
          ∀ x : P, x + z = z := by
  constructor
  · rintro ⟨a, ha₀, ha_eq, ha_uniq, ha_add⟩
    have ha_sub : Subsingleton {x : P // 0 * x = a} :=
      ⟨fun x y ↦ Subtype.ext ((ha_eq x.val x.property).trans (ha_eq y.val y.property).symm)⟩
    have h_eq_a : ∀ z ∈ Set.range ((0 : P) * ·), Subsingleton {x : P // 0 * x = z} → z = a :=
      fun z hz hsub ↦ ha_uniq z hz fun x y hx hy ↦
        congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ ⟨y, hy⟩)
    refine ⟨⟨a, ⟨⟨a, ha₀⟩, ha_sub⟩, fun z ⟨hz, hsub⟩ ↦ h_eq_a z hz hsub⟩, ?_⟩
    exact fun z hz hsub x ↦ h_eq_a z hz hsub ▸ ha_add x
  · rintro ⟨⟨a, ⟨ha_mem, ha_sub⟩, ha_uniq⟩, h_add⟩
    have ha₀ : 0 * a = a := mem_range_zero_mul_iff.mp ha_mem
    exact ⟨a, ha₀, fun x hx ↦ congrArg Subtype.val (@Subsingleton.elim _ ha_sub ⟨x, hx⟩ ⟨a, ha₀⟩),
      fun z hz hxy ↦ ha_uniq z ⟨hz,
        ⟨fun x y ↦ Subtype.ext (hxy x.val y.val x.property y.property)⟩⟩,
      h_add a ha_mem ha_sub⟩

/-- Characterization of `IsPreMeadowWithA P` matching `|P_z| = 1` via `Set.ncard`. -/
theorem isPreMeadowWithA_iff_ncard (P : Type u) [PreMeadow P] :
    IsPreMeadowWithA P ↔
      (∃! z, z ∈ Set.range ((0 : P) * ·) ∧ ({x : P | 0 * x = z}).ncard = 1) ∧
        ∀ z ∈ Set.range ((0 : P) * ·), ({x : P | 0 * x = z}).ncard = 1 → ∀ x : P, x + z = z := by
  have h_sub : ∀ z ∈ Set.range ((0 : P) * ·),
      ({x : P | 0 * x = z}).ncard = 1 ↔ Subsingleton {x : P // 0 * x = z} := fun z hz ↦ by
    have hz₀ : 0 * z = z := mem_range_zero_mul_iff.mp hz
    rw [fiber_ncard_eq_one_iff hz₀]
    exact ⟨fun h ↦ ⟨fun x y ↦ Subtype.ext ((h x.val x.property).trans (h y.val y.property).symm)⟩,
      fun h x hx ↦ congrArg Subtype.val (@Subsingleton.elim _ h ⟨x, hx⟩ ⟨z, hz₀⟩)⟩
  rw [isPreMeadowWithA_iff_subsingleton]
  exact and_congr (existsUnique_congr fun z ↦ and_congr_right fun hz ↦ (h_sub z hz).symm)
    (forall₂_congr fun z hz ↦ imp_congr_left (h_sub z hz).symm)

end PreMeadow

/-- A pre-meadow with `abf` (`𝐚`) is a pre-meadow equipped with the unique singleton-fiber
zero-multiple `abf`, which is additively (and hence multiplicatively) absorbent. -/
class PreMeadowWithA (P : Type u) extends PreMeadow P where
  /-- The absorbent element `𝐚` with unique singleton fiber `{x : P | 0 * x = abf}`. -/
  abf : P
  /-- `abf` is a zero-multiple: `0 * abf = abf`. -/
  zero_mul_abf : 0 * abf = abf
  /-- The fiber over `abf` consists solely of `abf`. -/
  eq_abf_of_zero_mul_eq_abf : ∀ {x : P}, 0 * x = abf → x = abf
  /-- Every zero-multiple whose fiber is a subsingleton equals `abf`. -/
  eq_abf_of_fiber_subsingleton :
    ∀ {z : P}, 0 * z = z → (∀ x y : P, 0 * x = z → 0 * y = z → x = y) → z = abf
  /-- `abf` is additively absorbent on the right: `x + abf = abf`. -/
  add_abf : ∀ x : P, x + abf = abf

export PreMeadowWithA (abf)

namespace PreMeadowWithA

section AbsorbentCalculus
variable {P : Type u} [PreMeadowWithA P]

attribute [simp, grind =] add_abf
attribute [grind =] zero_mul_abf

@[simp, grind =] theorem abf_add (x : P) : abf + x = abf := by rw [add_comm, add_abf]

/-- `abf` is multiplicatively absorbent on the right: `x * abf = abf`. -/
@[simp, grind =] theorem mul_abf (x : P) : x * abf = abf := by
  calc x * abf = x * (0 * abf) := by rw [zero_mul_abf]
    _ = 0 * x * abf := by rw [← mul_assoc, mul_comm x 0]
    _ = 0 * x + abf := by rw [← PreMeadow.zero_mul_add_zero_mul, zero_mul_abf]
    _ = abf := add_abf (0 * x)

/-- `abf` is multiplicatively absorbent on the left: `abf * x = abf`. -/
@[simp, grind =] theorem abf_mul (x : P) : abf * x = abf := by rw [mul_comm, mul_abf]

@[simp, grind =] theorem neg_abf : -(abf : P) = abf := by
  rw [← zero_mul_abf, PreMeadow.neg_zero_mul, zero_mul_abf]

@[simp, grind =] theorem sub_abf (x : P) : x - abf = abf := by
  rw [PreMeadow.sub_eq_add_neg, neg_abf, add_abf]

@[simp, grind =] theorem abf_sub (x : P) : abf - x = abf := by
  rw [PreMeadow.sub_eq_add_neg, abf_add]

/-- Every `PreMeadowWithA` satisfies the `Prop` predicate `PreMeadow.IsPreMeadowWithA`. -/
@[simp] theorem isPreMeadowWithA : PreMeadow.IsPreMeadowWithA P :=
  ⟨abf, zero_mul_abf, fun _ hx ↦ eq_abf_of_zero_mul_eq_abf hx,
    fun _ ⟨w, hw⟩ hxy ↦ eq_abf_of_fiber_subsingleton
      (by rw [← hw, PreMeadow.zero_mul_zero_mul]) hxy, add_abf⟩

end AbsorbentCalculus

/-- Uniqueness of `abf`: two `PreMeadowWithA` structures extending the same `PreMeadow` agree. -/
theorem abf_eq_of_toPreMeadow_eq {P : Type u} (p₁ p₂ : PreMeadowWithA P)
    (h : p₁.toPreMeadow = p₂.toPreMeadow) : @abf P p₁ = @abf P p₂ := by
  rcases p₁ with @⟨pm₁, a₁, hz₁, heq₁, _, _⟩
  rcases p₂ with @⟨pm₂, a₂, _, _, hsub₂, _⟩
  dsimp only at h; subst h
  exact hsub₂ hz₁ fun x y hx hy ↦ (heq₁ hx).trans (heq₁ hy).symm

/-- Extensionality of `PreMeadowWithA` over its underlying `PreMeadow`. -/
theorem ext_toPreMeadow {P : Type u} {p₁ p₂ : PreMeadowWithA P}
    (h : p₁.toPreMeadow = p₂.toPreMeadow) : p₁ = p₂ := by
  have habf : @abf P p₁ = @abf P p₂ := abf_eq_of_toPreMeadow_eq p₁ p₂ h
  rcases p₁ with @⟨pm₁, a₁, _, _, _, _⟩
  rcases p₂ with @⟨pm₂, a₂, _, _, _, _⟩
  dsimp only at h habf; subst h; subst habf; rfl

/-- Predicate asserting that a pre-meadow with `abf` admits a total inversion operation satisfying
the common meadow axioms `(M₁)`–`(M₄)`. -/
def IsCommonMeadow (P : Type u) [PreMeadowWithA P] : Prop :=
  ∃ inv : P → P, (∀ x : P, x * inv x = 1 + 0 * inv x) ∧ (∀ x y : P, inv (x * y) = inv x * inv y) ∧
    (∀ x : P, inv (1 + 0 * x) = 1 + 0 * x) ∧ inv 0 = abf

/-- Definitional unfolding of `IsCommonMeadow`. -/
theorem isCommonMeadow_def (P : Type u) [PreMeadowWithA P] :
    IsCommonMeadow P =
      ∃ inv : P → P, (∀ x : P, x * inv x = 1 + 0 * inv x) ∧
        (∀ x y : P, inv (x * y) = inv x * inv y) ∧
        (∀ x : P, inv (1 + 0 * x) = 1 + 0 * x) ∧ inv 0 = abf := rfl

/-- Logical equivalence unfolding `IsCommonMeadow`. -/
theorem isCommonMeadow_iff (P : Type u) [PreMeadowWithA P] :
    IsCommonMeadow P ↔
      ∃ inv : P → P, (∀ x : P, x * inv x = 1 + 0 * inv x) ∧
        (∀ x y : P, inv (x * y) = inv x * inv y) ∧
        (∀ x : P, inv (1 + 0 * x) = 1 + 0 * x) ∧ inv 0 = abf := Iff.rfl

end PreMeadowWithA

namespace PreMeadow

export PreMeadowWithA (abf zero_mul_abf eq_abf_of_zero_mul_eq_abf eq_abf_of_fiber_subsingleton
  add_abf abf_add mul_abf abf_mul neg_abf sub_abf abf_sub isPreMeadowWithA)

/-- Noncomputably upgrades a proof of `IsPreMeadowWithA P` to a `PreMeadowWithA P` structure. -/
@[instance_reducible]
noncomputable def IsPreMeadowWithA.toPreMeadowWithA {P : Type u} [PreMeadow P]
    (h : IsPreMeadowWithA P) : PreMeadowWithA P where
  abf := h.choose
  zero_mul_abf := h.choose_spec.1
  eq_abf_of_zero_mul_eq_abf hx := h.choose_spec.2.1 _ hx
  eq_abf_of_fiber_subsingleton hz hxy := h.choose_spec.2.2.1 _ ⟨_, hz⟩ hxy
  add_abf := h.choose_spec.2.2.2

end PreMeadow

/-! ### Common meadows -/

/-- A common meadow is a pre-meadow with `abf` equipped with a total unary inverse `(·)⁻¹`
satisfying `(M₁)` `x * x⁻¹ = 1 + 0 * x⁻¹`, `(M₂)` `(x * y)⁻¹ = x⁻¹ * y⁻¹`,
`(M₃)` `(1 + 0 * x)⁻¹ = 1 + 0 * x`, and `(M₄)` `0⁻¹ = abf`. -/
class CommonMeadow (P : Type u) extends PreMeadowWithA P, Inv P where
  /-- Weakened multiplicative inverse law `(M₁)`: `x * x⁻¹ = 1 + 0 * x⁻¹`. -/
  mul_inv_eq : ∀ x : P, x * x⁻¹ = 1 + 0 * x⁻¹
  /-- Multiplicativity of inversion `(M₂)`: `(x * y)⁻¹ = x⁻¹ * y⁻¹`. -/
  mul_inv : ∀ x y : P, (x * y)⁻¹ = x⁻¹ * y⁻¹
  /-- Local units are fixed by inversion `(M₃)`: `(1 + 0 * x)⁻¹ = 1 + 0 * x`. -/
  inv_one_add_zero_mul : ∀ x : P, (1 + 0 * x)⁻¹ = 1 + 0 * x
  /-- Inversion of `0` yields the absorbent element `(M₄)`: `0⁻¹ = abf`. -/
  inv_zero_eq_abf : (0 : P)⁻¹ = abf

attribute [simp, grind =] CommonMeadow.mul_inv_eq CommonMeadow.mul_inv
  CommonMeadow.inv_one_add_zero_mul CommonMeadow.inv_zero_eq_abf

namespace CommonMeadow

section Basic
variable {P : Type u} [CommonMeadow P]

@[simp, grind =] theorem inv_mul_eq (x : P) : x⁻¹ * x = 1 + 0 * x⁻¹ := by rw [mul_comm, mul_inv_eq]

@[simp, grind =] theorem inv_one : (1 : P)⁻¹ = 1 := by
  calc (1 : P)⁻¹ = (1 + 0 * (0 : P))⁻¹ := by rw [PreMeadow.zero_mul_zero, add_zero]
    _ = 1 := by rw [inv_one_add_zero_mul, PreMeadow.zero_mul_zero, add_zero]

@[simp, grind =] theorem inv_abf : (abf : P)⁻¹ = abf := by
  calc (abf : P)⁻¹ = (1 + 0 * (abf : P))⁻¹ := by rw [PreMeadow.mul_abf, PreMeadow.add_abf]
    _ = abf := by rw [inv_one_add_zero_mul, PreMeadow.mul_abf, PreMeadow.add_abf]

/-- In any common meadow, `(0 * x⁻¹) * (0 * x) = 0 * x⁻¹`. -/
@[simp, grind =] theorem zero_mul_inv_mul_zero_mul (x : P) : (0 * x⁻¹) * (0 * x) = 0 * x⁻¹ := by
  rw [mul_comm, PreMeadow.zero_mul_mul_zero_mul, ← PreMeadow.zero_mul_mul, mul_inv_eq,
    PreMeadow.zero_mul_add, mul_one, PreMeadow.zero_mul_zero_mul]

/-- Every `CommonMeadow` satisfies `PreMeadowWithA.IsCommonMeadow`. -/
@[simp] theorem isCommonMeadow : PreMeadowWithA.IsCommonMeadow P :=
  ⟨Inv.inv, mul_inv_eq, mul_inv, inv_one_add_zero_mul, inv_zero_eq_abf⟩

end Basic
end CommonMeadow

namespace PreMeadowWithA

/-- Noncomputably upgrades a proof of `IsCommonMeadow P` to a `CommonMeadow P` structure. -/
@[instance_reducible]
noncomputable def IsCommonMeadow.toCommonMeadow {P : Type u} [PreMeadowWithA P]
    (h : IsCommonMeadow P) : CommonMeadow P where
  inv := h.choose
  mul_inv_eq := h.choose_spec.1
  mul_inv := h.choose_spec.2.1
  inv_one_add_zero_mul := h.choose_spec.2.2.1
  inv_zero_eq_abf := h.choose_spec.2.2.2

end PreMeadowWithA

/-- The one-element type `PUnit` (including `Unit`) is a common meadow. -/
instance PUnit.instCommonMeadow : CommonMeadow PUnit.{u + 1} where
  __ := PreMeadow.ofCommRing PUnit
  abf := PUnit.unit
  zero_mul_abf := Subsingleton.elim _ _
  eq_abf_of_zero_mul_eq_abf _ := Subsingleton.elim _ _
  eq_abf_of_fiber_subsingleton _ _ := Subsingleton.elim _ _
  add_abf _ := Subsingleton.elim _ _
  inv := Inv.inv
  mul_inv_eq _ := Subsingleton.elim _ _
  mul_inv _ _ := Subsingleton.elim _ _
  inv_one_add_zero_mul _ := Subsingleton.elim _ _
  inv_zero_eq_abf := Subsingleton.elim _ _

/-! ### Zero-multiples, ring fibers, and transition maps -/

namespace PreMeadow

/-- The carrier `0 · P = {e : P | 0 * e = e}` of zero-multiples of a pre-meadow `P`. -/
@[ext]
structure ZeroMul (P : Type u) [PreMeadow P] where
  /-- Underlying element of `P`. -/
  val : P
  /-- Fixed-point equation `0 * val = val`. -/
  zero_mul_val : 0 * val = val

attribute [simp, grind =] ZeroMul.zero_mul_val

/-- Sends `x : P` to its zero-multiple `⟨0 * x, _⟩ : ZeroMul P`. -/
def zeroMulOf {P : Type u} [PreMeadow P] (x : P) : ZeroMul P := ⟨0 * x, zero_mul_zero_mul x⟩

@[simp, grind =]
theorem val_zeroMulOf {P : Type u} [PreMeadow P] (x : P) : (zeroMulOf x).val = 0 * x := rfl

namespace ZeroMul

section PreMeadow
variable {P : Type u} [PreMeadow P]

/-- `ZeroMul.val` is injective. -/
theorem val_injective : Function.Injective (ZeroMul.val (P := P)) := fun _ _ ↦ ZeroMul.ext

@[simp, grind =] theorem add_self_val (e : ZeroMul P) : e.val + e.val = e.val := by
  rw [← e.zero_mul_val, zero_mul_idem_add]

@[simp, grind =] theorem mul_self_val (e : ZeroMul P) : e.val * e.val = e.val := by
  rw [← e.zero_mul_val, zero_mul_idem_mul]

@[simp, grind =] theorem neg_val (e : ZeroMul P) : -e.val = e.val := by
  rw [← e.zero_mul_val, neg_zero_mul]

/-- On zero-multiples, addition and multiplication in `P` coincide. -/
theorem add_val_eq_mul_val (e₁ e₂ : ZeroMul P) : e₁.val + e₂.val = e₁.val * e₂.val := by
  rw [← e₁.zero_mul_val, ← e₂.zero_mul_val, zero_mul_add_zero_mul, e₁.zero_mul_val, e₂.zero_mul_val]

/-- Multiplication on `ZeroMul P` inherited from `P`. -/
instance instMul : Mul (ZeroMul P) :=
  ⟨fun e₁ e₂ ↦ ⟨e₁.val * e₂.val, by rw [← mul_assoc, e₁.zero_mul_val]⟩⟩

/-- Multiplicative identity `1 = ⟨0, _⟩` on `ZeroMul P`. -/
instance instOne : One (ZeroMul P) := ⟨⟨0, zero_mul_zero⟩⟩

@[simp, grind =] theorem val_mul (e₁ e₂ : ZeroMul P) : (e₁ * e₂).val = e₁.val * e₂.val := rfl
@[simp, grind =] theorem val_one : (1 : ZeroMul P).val = 0 := rfl

/-- `ZeroMul P` is an idempotent commutative monoid with identity `⟨0, _⟩`. -/
instance instCommMonoid : CommMonoid (ZeroMul P) where
  mul_assoc a b c := ZeroMul.ext (mul_assoc a.val b.val c.val)
  one_mul a := ZeroMul.ext a.zero_mul_val
  mul_one a := ZeroMul.ext (by rw [val_mul, val_one, mul_comm, a.zero_mul_val])
  mul_comm a b := ZeroMul.ext (mul_comm a.val b.val)

/-- Multiplicative idempotence in `ZeroMul P`. -/
theorem mul_self (e : ZeroMul P) : e * e = e := ZeroMul.ext (mul_self_val e)

/-- Meet-semilattice partial order on `ZeroMul P`: `e₁ ≤ e₂ ↔ e₁.val * e₂.val = e₁.val`. -/
instance instSemilatticeInf : SemilatticeInf (ZeroMul P) where
  le e₁ e₂ := e₁.val * e₂.val = e₁.val
  le_refl e := mul_self_val e
  le_trans e₁ e₂ e₃ h₁₂ h₂₃ := by rw [← h₁₂, mul_assoc, h₂₃]
  le_antisymm e₁ e₂ h₁₂ h₂₁ := ZeroMul.ext (h₁₂.symm.trans ((mul_comm e₁.val e₂.val).trans h₂₁))
  inf e₁ e₂ := e₁ * e₂
  inf_le_left e₁ e₂ := by
    change (e₁.val * e₂.val) * e₁.val = e₁.val * e₂.val
    rw [mul_comm (e₁.val * e₂.val) e₁.val, ← mul_assoc, mul_self_val]
  inf_le_right e₁ e₂ := by
    change (e₁.val * e₂.val) * e₂.val = e₁.val * e₂.val; rw [mul_assoc, mul_self_val]
  le_inf e₁ e₂ e₃ h₁₂ h₁₃ := by
    change e₁.val * (e₂.val * e₃.val) = e₁.val; rw [← mul_assoc, h₁₂, h₁₃]

/-- Top element `⊤ = ⟨0, _⟩` of `ZeroMul P`. -/
instance instOrderTop : OrderTop (ZeroMul P) where
  top := 1
  le_top e := by change e.val * 0 = e.val; rw [mul_comm, e.zero_mul_val]

@[simp, grind =] theorem val_inf (e₁ e₂ : ZeroMul P) : (e₁ ⊓ e₂).val = e₁.val * e₂.val := rfl
@[simp, grind =] theorem val_top : (⊤ : ZeroMul P).val = 0 := rfl

/-- Meet and multiplication coincide on `ZeroMul P`. -/
theorem inf_eq_mul (e₁ e₂ : ZeroMul P) : e₁ ⊓ e₂ = e₁ * e₂ := rfl

/-- `1` and `⊤` coincide on `ZeroMul P`. -/
theorem one_eq_top : (1 : ZeroMul P) = ⊤ := rfl

/-- Multiplicative characterization of the order on `ZeroMul P`. -/
theorem le_iff_mul_eq {e₁ e₂ : ZeroMul P} : e₁ ≤ e₂ ↔ e₁.val * e₂.val = e₁.val := Iff.rfl

/-- Additive characterization of the order on `ZeroMul P`. -/
theorem le_iff_add_eq {e₁ e₂ : ZeroMul P} : e₁ ≤ e₂ ↔ e₁.val + e₂.val = e₁.val := by
  rw [add_val_eq_mul_val, le_iff_mul_eq]

@[simp, grind =] theorem zeroMulOf_val (e : ZeroMul P) : zeroMulOf e.val = e :=
  ZeroMul.ext e.zero_mul_val
@[simp, grind =] theorem zeroMulOf_zero : zeroMulOf (0 : P) = ⊤ := ZeroMul.ext zero_mul_zero
@[simp, grind =] theorem zeroMulOf_one : zeroMulOf (1 : P) = ⊤ := ZeroMul.ext (mul_one 0)
@[simp, grind =] theorem zeroMulOf_neg (x : P) : zeroMulOf (-x) = zeroMulOf x :=
  ZeroMul.ext (zero_mul_neg x)
@[simp, grind =] theorem zeroMulOf_add (x y : P) : zeroMulOf (x + y) = zeroMulOf x ⊓ zeroMulOf y :=
  ZeroMul.ext ((zero_mul_add x y).trans (zero_mul_mul_zero_mul x y).symm)
@[simp, grind =] theorem zeroMulOf_sub (x y : P) : zeroMulOf (x - y) = zeroMulOf x ⊓ zeroMulOf y :=
  ZeroMul.ext ((zero_mul_sub x y).trans (zero_mul_mul_zero_mul x y).symm)
@[simp, grind =] theorem zeroMulOf_mul (x y : P) : zeroMulOf (x * y) = zeroMulOf x ⊓ zeroMulOf y :=
  ZeroMul.ext ((zero_mul_mul x y).trans (zero_mul_mul_zero_mul x y).symm)

end PreMeadow

section PreMeadowWithA
variable {P : Type u} [PreMeadowWithA P]

/-- Bottom element `⊥ = ⟨abf, _⟩` of `ZeroMul P` for a pre-meadow with `abf`. -/
instance instOrderBot : OrderBot (ZeroMul P) where
  bot := ⟨abf, zero_mul_abf⟩
  bot_le e := abf_mul e.val

/-- `ZeroMul P` is a bounded meet-semilattice when `P` has an absorbent element `abf`. -/
instance instBoundedOrder : BoundedOrder (ZeroMul P) where
  __ := instOrderTop
  __ := instOrderBot

/-- `ZeroMul P` is an idempotent `CommMonoidWithZero` with `1 = ⊤` (`0 : P`) and `0 = ⊥` (`abf`). -/
instance instCommMonoidWithZero : CommMonoidWithZero (ZeroMul P) where
  __ := instCommMonoid
  zero := ⊥
  zero_mul e := ZeroMul.ext (abf_mul e.val)
  mul_zero e := ZeroMul.ext (mul_abf e.val)

@[simp, grind =] theorem val_bot : (⊥ : ZeroMul P).val = abf := rfl
@[simp, grind =] theorem val_zero : (0 : ZeroMul P).val = abf := rfl

/-- `0` and `⊥` coincide on `ZeroMul P`. -/
theorem zero_eq_bot : (0 : ZeroMul P) = ⊥ := rfl

@[simp, grind =] theorem zeroMulOf_abf : zeroMulOf (abf : P) = ⊥ := ZeroMul.ext zero_mul_abf

end PreMeadowWithA
end ZeroMul

/-- Every element of `ZeroMul P` is multiplicatively idempotent. -/
@[simp, grind =] theorem mul_self_zeroMul {P : Type u} [PreMeadow P] (e : ZeroMul P) :
    e * e = e := ZeroMul.mul_self e

/-- The ring fiber `P_e = {x : P | 0 * x = e.val}` of a pre-meadow `P` over `e : ZeroMul P`. -/
@[ext]
structure Fiber (P : Type u) [PreMeadow P] (e : ZeroMul P) where
  /-- Underlying element of `P`. -/
  val : P
  /-- Fiber membership condition `0 * val = e.val`. -/
  zero_mul_val : 0 * val = e.val

attribute [simp, grind =] Fiber.zero_mul_val

/-- Places `x : P` into its canonical fiber `Fiber P (zeroMulOf x)`. -/
def fiberOf {P : Type u} [PreMeadow P] (x : P) : Fiber P (zeroMulOf x) := ⟨x, rfl⟩

@[simp, grind =]
theorem val_fiberOf {P : Type u} [PreMeadow P] (x : P) : (fiberOf x).val = x := rfl

namespace Fiber

section PreMeadow
variable {P : Type u} [PreMeadow P] {e : ZeroMul P}

/-- `Fiber.val` is injective. -/
theorem val_injective : Function.Injective (Fiber.val (P := P) (e := e)) := fun _ _ ↦ Fiber.ext

/-- Additive identity `⟨e.val, _⟩` of `Fiber P e`. -/
instance instZero : Zero (Fiber P e) := ⟨⟨e.val, e.zero_mul_val⟩⟩

/-- Multiplicative identity `⟨1 + e.val, _⟩` of `Fiber P e`. -/
instance instOne : One (Fiber P e) :=
  ⟨⟨1 + e.val, by rw [zero_mul_add, mul_one, e.zero_mul_val]⟩⟩

/-- Addition on `Fiber P e` inherited from `P`. -/
instance instAdd : Add (Fiber P e) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by
    rw [zero_mul_add, ← zero_mul_add_zero_mul, x.zero_mul_val, y.zero_mul_val, e.add_self_val]⟩⟩

/-- Unary negation on `Fiber P e` inherited from `P`. -/
instance instNeg : Neg (Fiber P e) := ⟨fun x ↦ ⟨-x.val, by rw [zero_mul_neg, x.zero_mul_val]⟩⟩

/-- Subtraction on `Fiber P e` inherited from `P`. -/
instance instSub : Sub (Fiber P e) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by
    rw [zero_mul_sub, ← zero_mul_add_zero_mul, x.zero_mul_val, y.zero_mul_val, e.add_self_val]⟩⟩

/-- Multiplication on `Fiber P e` inherited from `P`. -/
instance instMul : Mul (Fiber P e) :=
  ⟨fun x y ↦ ⟨x.val * y.val, by
    rw [zero_mul_mul, ← zero_mul_mul_zero_mul, x.zero_mul_val, y.zero_mul_val, e.mul_self_val]⟩⟩

@[simp, grind =] theorem val_zero : (0 : Fiber P e).val = e.val := rfl
@[simp, grind =] theorem val_one : (1 : Fiber P e).val = 1 + e.val := rfl
@[simp, grind =] theorem val_add (x y : Fiber P e) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : Fiber P e) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : Fiber P e) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_mul (x y : Fiber P e) : (x * y).val = x.val * y.val := rfl

/-- Each fiber `Fiber P e` of a pre-meadow is a commutative ring with zero `e.val` and one
`1 + e.val`. -/
instance instCommRing : CommRing (Fiber P e) where
  add_assoc x y z := Fiber.ext (add_assoc x.val y.val z.val)
  zero_add x := Fiber.ext (by
    change e.val + x.val = x.val; rw [← x.zero_mul_val, zero_mul_add_self])
  add_zero x := Fiber.ext (by change x.val + e.val = x.val; rw [← x.zero_mul_val, add_zero_mul])
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := Fiber.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := Fiber.ext (PreMeadow.sub_eq_add_neg x.val y.val)
  neg_add_cancel x := Fiber.ext (by
    change -x.val + x.val = e.val; rw [neg_add_eq_zero_mul, x.zero_mul_val])
  mul_assoc x y z := Fiber.ext (mul_assoc x.val y.val z.val)
  one_mul x := Fiber.ext (by
    change (1 + e.val) * x.val = x.val
    have hle : e.val * (0 * x.val) = e.val := by rw [x.zero_mul_val, e.mul_self_val]
    rw [mul_comm, mul_one_add_zero_mul_of_eq e.zero_mul_val hle, ← x.zero_mul_val, add_zero_mul])
  mul_one x := Fiber.ext (by
    change x.val * (1 + e.val) = x.val
    have hle : e.val * (0 * x.val) = e.val := by rw [x.zero_mul_val, e.mul_self_val]
    rw [mul_one_add_zero_mul_of_eq e.zero_mul_val hle, ← x.zero_mul_val, add_zero_mul])
  npow := npowRec
  mul_comm x y := Fiber.ext (mul_comm x.val y.val)
  left_distrib x y z := Fiber.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := Fiber.ext (right_distrib x.val y.val z.val)
  zero_mul x := Fiber.ext (by
    change e.val * x.val = e.val; rw [← x.zero_mul_val, zero_mul_mul_self, x.zero_mul_val])
  mul_zero x := Fiber.ext (by
    change x.val * e.val = e.val; rw [← x.zero_mul_val, mul_zero_mul_self, x.zero_mul_val])

end PreMeadow

section PreMeadowWithA
variable {P : Type u} [PreMeadowWithA P]

/-- The bottom fiber `Fiber P ⊥` over `abf` has a unique inhabitant `⟨abf, _⟩`. -/
instance instUniqueBot : Unique (Fiber P ⊥) where
  default := 0
  uniq x := Fiber.ext (eq_abf_of_zero_mul_eq_abf x.zero_mul_val)

end PreMeadowWithA
end Fiber

/-- Every pre-meadow `P` is canonically equivalent as a type to `Σ e : ZeroMul P, Fiber P e`. -/
def fiberSigmaEquiv (P : Type u) [PreMeadow P] : (Σ e : ZeroMul P, Fiber P e) ≃ P where
  toFun p := p.2.val
  invFun x := ⟨zeroMulOf x, fiberOf x⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ ↦ by dsimp only at hx; subst hx; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem fiberSigmaEquiv_apply {P : Type u} [PreMeadow P] (p : Σ e : ZeroMul P, Fiber P e) :
    fiberSigmaEquiv P p = p.2.val := rfl

@[simp, grind =]
theorem fiberSigmaEquiv_symm_apply {P : Type u} [PreMeadow P] (x : P) :
    (fiberSigmaEquiv P).symm x = ⟨zeroMulOf x, fiberOf x⟩ := rfl

/-- For a commutative ring `R` viewed as a pre-meadow via `ofCommRing R`, the top fiber over `0` is
canonically ring-isomorphic to `R`. -/
def fiberTopRingEquivOfCommRing (R : Type u) [CommRing R] :
    @Fiber R (ofCommRing R) (@Top.top _ (@ZeroMul.instOrderTop R (ofCommRing R)).toTop) ≃+* R :=
  let _ : PreMeadow R := ofCommRing R
  { toFun := fun x ↦ x.val
    invFun := fun r ↦ ⟨r, by change (0 : R) * r = 0; exact zero_mul r⟩
    left_inv := fun _ ↦ Fiber.ext rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- In a pre-meadow with `abf`, a fiber `Fiber P e` is a subsingleton if and only if `e = ⊥`. -/
@[simp, grind =]
theorem subsingleton_fiber_iff {P : Type u} [PreMeadowWithA P] {e : ZeroMul P} :
    Subsingleton (Fiber P e) ↔ e = ⊥ := by
  refine ⟨fun h ↦ ZeroMul.ext (eq_abf_of_fiber_subsingleton e.zero_mul_val fun x y hx hy ↦
    congrArg Fiber.val (@Subsingleton.elim _ h ⟨x, hx⟩ ⟨y, hy⟩)), ?_⟩
  rintro rfl; infer_instance

/-- Every fiber `Fiber P e` over `e ≠ ⊥` in a pre-meadow with `abf` is a nontrivial ring. -/
theorem nontrivial_fiber_of_ne_bot {P : Type u} [PreMeadowWithA P] {e : ZeroMul P} (he : e ≠ ⊥) :
    Nontrivial (Fiber P e) :=
  not_subsingleton_iff_nontrivial.mp (mt subsingleton_fiber_iff.mp he)

/-- In a pre-meadow with `abf`, `1 + e = e` for a zero-multiple `e` forces `e = abf`. -/
theorem eq_abf_of_one_add_eq {P : Type u} [PreMeadowWithA P] {e : P} (he : 0 * e = e)
    (h1 : 1 + e = e) : e = abf := by
  let ez : ZeroMul P := ⟨e, he⟩
  have h01 : (0 : Fiber P ez) = (1 : Fiber P ez) := Fiber.ext h1.symm
  exact congrArg ZeroMul.val (subsingleton_fiber_iff.mp (subsingleton_of_zero_eq_one h01))

/-- Transition ring homomorphism `Fiber P e₂ →+* Fiber P e₁` induced by `e₁ ≤ e₂` in `ZeroMul P`,
sending `x ↦ x + e₁`. -/
def transitionMap {P : Type u} [PreMeadow P] {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) :
    Fiber P e₂ →+* Fiber P e₁ where
  toFun x := ⟨x.val + e₁.val, by
    rw [zero_mul_add, ← zero_mul_add_zero_mul, x.zero_mul_val, e₁.zero_mul_val, add_comm,
      ZeroMul.add_val_eq_mul_val, h]⟩
  map_one' := Fiber.ext (by
    change (1 + e₂.val) + e₁.val = 1 + e₁.val
    rw [add_assoc, add_comm e₂.val e₁.val, ZeroMul.add_val_eq_mul_val, h])
  map_mul' x y := Fiber.ext (by
    have hx : e₁.val * (0 * x.val) = e₁.val := by rw [x.zero_mul_val]; exact h
    have hy : e₁.val * (0 * y.val) = e₁.val := by rw [y.zero_mul_val]; exact h
    have hxy : e₁.val * (0 * (x.val * y.val)) = e₁.val := by
      rw [zero_mul_mul, ← zero_mul_mul_zero_mul, x.zero_mul_val, y.zero_mul_val, e₂.mul_self_val]
      exact h
    have hidem : (1 + e₁.val) * (1 + e₁.val) = 1 + e₁.val :=
      congrArg Fiber.val (mul_one (1 : Fiber P e₁))
    change (x.val * y.val) + e₁.val = (x.val + e₁.val) * (y.val + e₁.val)
    rw [← mul_one_add_zero_mul_of_eq e₁.zero_mul_val hx,
      ← mul_one_add_zero_mul_of_eq e₁.zero_mul_val hy,
      ← mul_one_add_zero_mul_of_eq e₁.zero_mul_val hxy, mul_mul_mul_comm, hidem])
  map_zero' := Fiber.ext (by
    change e₂.val + e₁.val = e₁.val; rw [add_comm, ZeroMul.add_val_eq_mul_val, h])
  map_add' x y := Fiber.ext (by
    change (x.val + y.val) + e₁.val = (x.val + e₁.val) + (y.val + e₁.val)
    calc (x.val + y.val) + e₁.val = (x.val + y.val) + (e₁.val + e₁.val) := by rw [e₁.add_self_val]
      _ = (x.val + e₁.val) + (y.val + e₁.val) := add_add_add_comm x.val y.val e₁.val e₁.val)

@[simp, grind =]
theorem val_transitionMap {P : Type u} [PreMeadow P] {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂)
    (x : Fiber P e₂) : (transitionMap h x).val = x.val + e₁.val := rfl

/-- Multiplicative formula for `transitionMap`: `(transitionMap h x).val = x.val * (1 + e₁.val)`. -/
theorem val_transitionMap_eq_mul {P : Type u} [PreMeadow P] {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂)
    (x : Fiber P e₂) : (transitionMap h x).val = x.val * (1 + e₁.val) :=
  (mul_one_add_zero_mul_of_eq e₁.zero_mul_val (by rw [x.zero_mul_val]; exact h)).symm

@[simp, grind =]
theorem transitionMap_refl {P : Type u} [PreMeadow P] (e : ZeroMul P) :
    transitionMap (le_refl e) = RingHom.id (Fiber P e) := by
  ext x : 1; exact Fiber.ext (by change x.val + e.val = x.val; rw [← x.zero_mul_val, add_zero_mul])

@[simp, grind =]
theorem transitionMap_comp {P : Type u} [PreMeadow P] {e₁ e₂ e₃ : ZeroMul P}
    (h₁₂ : e₁ ≤ e₂) (h₂₃ : e₂ ≤ e₃) :
    (transitionMap h₁₂).comp (transitionMap h₂₃) = transitionMap (h₁₂.trans h₂₃) := by
  ext x : 1
  exact Fiber.ext (by
    change (x.val + e₂.val) + e₁.val = x.val + e₁.val
    rw [add_assoc, add_comm e₂.val e₁.val, ZeroMul.add_val_eq_mul_val, h₁₂])

@[simp, grind =]
theorem transitionMap_apply_apply {P : Type u} [PreMeadow P] {e₁ e₂ e₃ : ZeroMul P}
    (h₁₂ : e₁ ≤ e₂) (h₂₃ : e₂ ≤ e₃) (x : Fiber P e₃) :
    transitionMap h₁₂ (transitionMap h₂₃ x) = transitionMap (h₁₂.trans h₂₃) x :=
  RingHom.congr_fun (transitionMap_comp h₁₂ h₂₃) x

/-- Addition in `P` reduces to ring addition in the meet fiber via `transitionMap`. -/
theorem add_eq_val_transitionMap {P : Type u} [PreMeadow P] {e₁ e₂ : ZeroMul P}
    (x : Fiber P e₁) (y : Fiber P e₂) :
    x.val + y.val =
      (transitionMap inf_le_left x + transitionMap inf_le_right y : Fiber P (e₁ ⊓ e₂)).val := by
  change x.val + y.val = (x.val + (e₁ ⊓ e₂).val) + (y.val + (e₁ ⊓ e₂).val)
  calc x.val + y.val = (x.val + y.val) + 0 * (x.val + y.val) := (add_zero_mul _).symm
    _ = (x.val + y.val) + (e₁ ⊓ e₂).val := by
      rw [zero_mul_add, ← zero_mul_mul_zero_mul, x.zero_mul_val, y.zero_mul_val]; rfl
    _ = (x.val + y.val) + ((e₁ ⊓ e₂).val + (e₁ ⊓ e₂).val) := by rw [(e₁ ⊓ e₂).add_self_val]
    _ = (x.val + (e₁ ⊓ e₂).val) + (y.val + (e₁ ⊓ e₂).val) :=
      add_add_add_comm x.val y.val (e₁ ⊓ e₂).val (e₁ ⊓ e₂).val

/-- Multiplication in `P` reduces to ring multiplication in the meet fiber via `transitionMap`. -/
theorem mul_eq_val_transitionMap {P : Type u} [PreMeadow P] {e₁ e₂ : ZeroMul P}
    (x : Fiber P e₁) (y : Fiber P e₂) :
    x.val * y.val =
      (transitionMap inf_le_left x * transitionMap inf_le_right y : Fiber P (e₁ ⊓ e₂)).val := by
  have he : 0 * (x.val * y.val) = (e₁ ⊓ e₂).val := by
    rw [zero_mul_mul, ← zero_mul_mul_zero_mul, x.zero_mul_val, y.zero_mul_val]; rfl
  have hidem : (1 + (e₁ ⊓ e₂).val) * (1 + (e₁ ⊓ e₂).val) = 1 + (e₁ ⊓ e₂).val :=
    congrArg Fiber.val (mul_one (1 : Fiber P (e₁ ⊓ e₂)))
  change x.val * y.val = (transitionMap inf_le_left x).val * (transitionMap inf_le_right y).val
  rw [val_transitionMap_eq_mul, val_transitionMap_eq_mul, mul_mul_mul_comm, hidem,
    mul_one_add_zero_mul_of_eq (e₁ ⊓ e₂).zero_mul_val (by rw [he, (e₁ ⊓ e₂).mul_self_val]),
    ← he, add_zero_mul]

end PreMeadow

namespace CommonMeadow

section FiberInversion
variable {P : Type u} [CommonMeadow P]

/-- In any common meadow, `zeroMulOf x⁻¹ ≤ zeroMulOf x`. -/
@[simp] theorem zero_mul_inv_le_zero_mul (x : P) :
    PreMeadow.zeroMulOf x⁻¹ ≤ PreMeadow.zeroMulOf x := zero_mul_inv_mul_zero_mul x

/-- The projection of `x` to the fiber over `zeroMulOf x⁻¹` has inverse `fiberOf x⁻¹`. -/
theorem transitionMap_fiberOf_mul_fiberOf_inv (x : P) :
    PreMeadow.transitionMap (zero_mul_inv_le_zero_mul x) (PreMeadow.fiberOf x) *
      PreMeadow.fiberOf x⁻¹ = 1 := by
  apply PreMeadow.Fiber.ext
  change (x + 0 * x⁻¹) * x⁻¹ = 1 + 0 * x⁻¹
  rw [right_distrib, mul_inv_eq, PreMeadow.zero_mul_mul_self, add_assoc,
    PreMeadow.zero_mul_idem_add]

/-- The projection of `x` into `Fiber P (zeroMulOf x⁻¹)` is a ring unit. -/
theorem isUnit_transitionMap_fiberOf_inv (x : P) :
    IsUnit (PreMeadow.transitionMap (zero_mul_inv_le_zero_mul x) (PreMeadow.fiberOf x)) :=
  IsUnit.of_mul_eq_one (PreMeadow.fiberOf x⁻¹) (transitionMap_fiberOf_mul_fiberOf_inv x)

/-- `zeroMulOf x⁻¹` is the greatest zero-multiple `e ≤ zeroMulOf x` at which `x` becomes a unit. -/
theorem le_zeroMulOf_inv_of_isUnit {x : P} {e : PreMeadow.ZeroMul P}
    (hle : e ≤ PreMeadow.zeroMulOf x)
    (hu : IsUnit (PreMeadow.transitionMap hle (PreMeadow.fiberOf x))) :
    e ≤ PreMeadow.zeroMulOf x⁻¹ := by
  obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
  have hval : (x * (1 + 0 * e.val)) * u.val = 1 + 0 * e.val := by
    have hv := congrArg PreMeadow.Fiber.val hu_eq
    change (PreMeadow.transitionMap hle (PreMeadow.fiberOf x)).val * u.val = 1 + e.val at hv
    rw [PreMeadow.val_transitionMap_eq_mul] at hv
    simpa only [PreMeadow.val_fiberOf, e.zero_mul_val] using hv
  have hinv := congrArg PreMeadow.zeroMulOf (congrArg Inv.inv hval)
  rw [mul_inv, mul_inv, inv_one_add_zero_mul, PreMeadow.ZeroMul.zeroMulOf_mul,
    PreMeadow.ZeroMul.zeroMulOf_mul, PreMeadow.ZeroMul.zeroMulOf_add,
    PreMeadow.ZeroMul.zeroMulOf_one, e.zero_mul_val, PreMeadow.ZeroMul.zeroMulOf_val,
    top_inf_eq] at hinv
  exact hinv.symm ▸ (inf_le_left.trans inf_le_left)

/-- Any unary operation `inv' : P → P` satisfying `(M₁)`–`(M₃)` on a common meadow coincides with
`(·)⁻¹`. -/
theorem inv_unique {inv' : P → P}
    (hmul : ∀ x : P, x * inv' x = 1 + 0 * inv' x)
    (hm : ∀ x y : P, inv' (x * y) = inv' x * inv' y)
    (h1 : ∀ x : P, inv' (1 + 0 * x) = 1 + 0 * x) : inv' = Inv.inv := by
  funext x
  let e₁ : PreMeadow.ZeroMul P := PreMeadow.zeroMulOf x⁻¹
  let e₂ : PreMeadow.ZeroMul P := PreMeadow.zeroMulOf (inv' x)
  have hle₁₂ : e₁ ≤ e₂ := by
    have h_ap := congrArg PreMeadow.zeroMulOf (congrArg inv' (mul_inv_eq x))
    rw [hm, h1, PreMeadow.ZeroMul.zeroMulOf_mul, PreMeadow.ZeroMul.zeroMulOf_add,
      PreMeadow.ZeroMul.zeroMulOf_one, PreMeadow.ZeroMul.zeroMulOf_mul,
      PreMeadow.ZeroMul.zeroMulOf_zero, top_inf_eq, top_inf_eq] at h_ap
    have h_ap' : e₂ ⊓ PreMeadow.zeroMulOf (inv' x⁻¹) = e₁ := h_ap
    rw [← h_ap']; exact inf_le_left
  have hle₂_x : e₂ ≤ PreMeadow.zeroMulOf x := by
    change (0 * inv' x) * (0 * x) = 0 * inv' x
    rw [mul_comm, PreMeadow.zero_mul_mul_zero_mul, ← PreMeadow.zero_mul_mul, hmul,
      PreMeadow.zero_mul_add, mul_one, PreMeadow.zero_mul_zero_mul]
  have hmul₂ : PreMeadow.transitionMap hle₂_x (PreMeadow.fiberOf x) *
      PreMeadow.fiberOf (inv' x) = 1 := by
    apply PreMeadow.Fiber.ext
    change (x + 0 * inv' x) * inv' x = 1 + 0 * inv' x
    rw [right_distrib, hmul, PreMeadow.zero_mul_mul_self, add_assoc, PreMeadow.zero_mul_idem_add]
  have he : e₁ = e₂ :=
    le_antisymm hle₁₂ (le_zeroMulOf_inv_of_isUnit hle₂_x (IsUnit.of_mul_eq_one _ hmul₂))
  let a : PreMeadow.Fiber P e₁ :=
    PreMeadow.transitionMap (zero_mul_inv_le_zero_mul x) (PreMeadow.fiberOf x)
  let y₁ : PreMeadow.Fiber P e₁ := PreMeadow.fiberOf x⁻¹
  let y₂ : PreMeadow.Fiber P e₁ := ⟨inv' x, congrArg PreMeadow.ZeroMul.val he.symm⟩
  have hy₁ : y₁ * a = 1 := by rw [mul_comm]; exact transitionMap_fiberOf_mul_fiberOf_inv x
  have hy₂ : a * y₂ = 1 := by
    apply PreMeadow.Fiber.ext
    have hev : 0 * x⁻¹ = 0 * inv' x := congrArg PreMeadow.ZeroMul.val he
    change (x + 0 * x⁻¹) * inv' x = 1 + 0 * x⁻¹
    rw [hev, right_distrib, hmul, PreMeadow.zero_mul_mul_self, add_assoc,
      PreMeadow.zero_mul_idem_add]
  exact congrArg PreMeadow.Fiber.val (left_inv_eq_right_inv hy₁ hy₂).symm

end FiberInversion

/-- Uniqueness of common-meadow inversion over a fixed `PreMeadow`. -/
theorem inv_eq_of_toPreMeadow_eq {P : Type u} (c₁ c₂ : CommonMeadow P)
    (h : c₁.toPreMeadow = c₂.toPreMeadow) (x : P) :
    @Inv.inv P c₁.toInv x = @Inv.inv P c₂.toInv x := by
  have hp : c₁.toPreMeadowWithA = c₂.toPreMeadowWithA := PreMeadowWithA.ext_toPreMeadow h
  rcases c₁ with @⟨pm₁, i₁, hmul₁, hm₁, h1₁, _⟩
  rcases c₂ with @⟨pm₂, i₂, hmul₂, hm₂, h1₂, h0₂⟩
  dsimp only at hp; subst hp
  let inst₂ : CommonMeadow P := @CommonMeadow.mk P pm₁ i₂ hmul₂ hm₂ h1₂ h0₂
  exact congrFun (@inv_unique P inst₂ i₁.inv hmul₁ hm₁ h1₁) x

/-- Extensionality of `CommonMeadow` over its underlying `PreMeadow`. -/
theorem ext_toPreMeadow {P : Type u} {c₁ c₂ : CommonMeadow P}
    (h : c₁.toPreMeadow = c₂.toPreMeadow) : c₁ = c₂ := by
  have hp : c₁.toPreMeadowWithA = c₂.toPreMeadowWithA := PreMeadowWithA.ext_toPreMeadow h
  have hinv : ∀ x, @Inv.inv P c₁.toInv x = @Inv.inv P c₂.toInv x :=
    inv_eq_of_toPreMeadow_eq c₁ c₂ h
  rcases c₁ with @⟨pm₁, ⟨inv₁⟩, _, _, _, _⟩
  rcases c₂ with @⟨pm₂, ⟨inv₂⟩, _, _, _, _⟩
  dsimp only at hp hinv; subst hp
  have hf : inv₁ = inv₂ := funext hinv
  subst hf; rfl

end CommonMeadow

/-! ### Pre-meadow homomorphisms, equivalences, and sub-pre-meadows -/

/-- A homomorphism of pre-meadows `P → Q`, preserving `0`, `1`, `+`, and `*` (and hence
automatically preserving `-`, `-`, and zero-multiples). -/
structure PreMeadowHom (P : Type u) (Q : Type v) [PreMeadow P] [PreMeadow Q] where
  /-- Underlying function `P → Q`. -/
  toFun : P → Q
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of `+`. -/
  map_add' : ∀ x y : P, toFun (x + y) = toFun x + toFun y
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : P, toFun (x * y) = toFun x * toFun y

namespace PreMeadowHom

/-- Identity pre-meadow homomorphism on `P`. -/
def id (P : Type u) [PreMeadow P] : PreMeadowHom P P where
  toFun x := x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

section Basic
variable {P : Type u} {Q : Type v} {R : Type w} [PreMeadow P] [PreMeadow Q] [PreMeadow R]

/-- `FunLike` instance for `PreMeadowHom`. -/
instance instFunLike : FunLike (PreMeadowHom P Q) P Q where
  coe := PreMeadowHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : PreMeadowHom P Q} (h : ∀ x : P, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : P → Q) (h0 : f 0 = 0) (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) (x : P) : (mk f h0 h1 hadd hmul) x = f x := rfl

@[simp, grind =] theorem id_apply (x : P) : PreMeadowHom.id P x = x := rfl
@[simp, grind =] theorem map_zero (f : PreMeadowHom P Q) : f 0 = 0 := f.map_zero'
@[simp, grind =] theorem map_one (f : PreMeadowHom P Q) : f 1 = 1 := f.map_one'
@[simp, grind =] theorem map_add (f : PreMeadowHom P Q) (x y : P) : f (x + y) = f x + f y :=
  f.map_add' x y
@[simp, grind =] theorem map_mul (f : PreMeadowHom P Q) (x y : P) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- Every pre-meadow homomorphism preserves `-1`. -/
@[grind =] theorem map_neg_one (f : PreMeadowHom P Q) : f (-1) = -1 := by
  apply PreMeadow.eq_neg_one_of_one_add_eq_zero
  rw [← f.map_one, ← f.map_add, PreMeadow.add_neg_eq_zero_mul, mul_one, f.map_zero]

/-- Every pre-meadow homomorphism preserves unary negation. -/
@[simp, grind =] theorem map_neg (f : PreMeadowHom P Q) (x : P) : f (-x) = -f x := by
  rw [← PreMeadow.neg_one_mul x, f.map_mul, f.map_neg_one, PreMeadow.neg_one_mul]

/-- Every pre-meadow homomorphism preserves subtraction. -/
@[simp, grind =] theorem map_sub (f : PreMeadowHom P Q) (x y : P) : f (x - y) = f x - f y := by
  rw [PreMeadow.sub_eq_add_neg, f.map_add, f.map_neg, ← PreMeadow.sub_eq_add_neg]

/-- Every pre-meadow homomorphism commutes with `0 * ·`. -/
theorem map_zero_mul (f : PreMeadowHom P Q) (x : P) : f (0 * x) = 0 * f x := by
  rw [f.map_mul, f.map_zero]

/-- Composition of pre-meadow homomorphisms. -/
def comp (g : PreMeadowHom Q R) (f : PreMeadowHom P Q) : PreMeadowHom P R where
  toFun x := g (f x)
  map_zero' := by rw [f.map_zero, g.map_zero]
  map_one' := by rw [f.map_one, g.map_one]
  map_add' x y := by rw [f.map_add, g.map_add]
  map_mul' x y := by rw [f.map_mul, g.map_mul]

@[simp, grind =] theorem comp_apply (g : PreMeadowHom Q R) (f : PreMeadowHom P Q) (x : P) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =] theorem comp_id (f : PreMeadowHom P Q) : f.comp (PreMeadowHom.id P) = f :=
  ext fun _ ↦ rfl
@[simp, grind =] theorem id_comp (f : PreMeadowHom P Q) : (PreMeadowHom.id Q).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition for `PreMeadowHom`. -/
theorem comp_assoc {S : Type*} [PreMeadow S] (h : PreMeadowHom R S) (g : PreMeadowHom Q R)
    (f : PreMeadowHom P Q) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic
end PreMeadowHom

namespace PreMeadow

namespace ZeroMul
variable {P : Type u} {Q : Type v} {R : Type w} [PreMeadow P] [PreMeadow Q] [PreMeadow R]

/-- Induced map `ZeroMul P → ZeroMul Q` on zero-multiples along a `PreMeadowHom`. -/
def map (f : PreMeadowHom P Q) (e : ZeroMul P) : ZeroMul Q :=
  ⟨f e.val, by rw [← f.map_zero_mul, e.zero_mul_val]⟩

@[simp, grind =] theorem val_map (f : PreMeadowHom P Q) (e : ZeroMul P) : (map f e).val = f e.val :=
  rfl
@[simp, grind =] theorem map_zeroMulOf (f : PreMeadowHom P Q) (x : P) :
    map f (zeroMulOf x) = zeroMulOf (f x) := ZeroMul.ext (f.map_zero_mul x)
@[simp, grind =] theorem map_top (f : PreMeadowHom P Q) : map f ⊤ = ⊤ := ZeroMul.ext f.map_zero
@[simp, grind =] theorem map_one (f : PreMeadowHom P Q) : map f 1 = 1 := ZeroMul.ext f.map_zero
@[simp, grind =] theorem map_inf (f : PreMeadowHom P Q) (e₁ e₂ : ZeroMul P) :
    map f (e₁ ⊓ e₂) = map f e₁ ⊓ map f e₂ := ZeroMul.ext (f.map_mul e₁.val e₂.val)
@[simp, grind =] theorem map_mul (f : PreMeadowHom P Q) (e₁ e₂ : ZeroMul P) :
    map f (e₁ * e₂) = map f e₁ * map f e₂ := ZeroMul.ext (f.map_mul e₁.val e₂.val)

/-- `ZeroMul.map f` is monotone with respect to the semilattice order. -/
theorem monotone_map (f : PreMeadowHom P Q) : Monotone (map f) := fun e₁ e₂ h ↦ by
  change f e₁.val * f e₂.val = f e₁.val; rw [← f.map_mul, h]

@[simp, grind =] theorem map_id (e : ZeroMul P) : map (PreMeadowHom.id P) e = e := rfl
@[simp, grind =] theorem map_comp (g : PreMeadowHom Q R) (f : PreMeadowHom P Q) (e : ZeroMul P) :
    map (g.comp f) e = map g (map f e) := rfl

end ZeroMul

namespace Fiber
variable {P : Type u} {Q : Type v} {R : Type w} [PreMeadow P] [PreMeadow Q] [PreMeadow R]

/-- Induced unital ring homomorphism `Fiber P e →+* Fiber Q (ZeroMul.map f e)` on fibers. -/
def map (f : PreMeadowHom P Q) (e : ZeroMul P) : Fiber P e →+* Fiber Q (ZeroMul.map f e) where
  toFun x := ⟨f x.val, by rw [← f.map_zero_mul, x.zero_mul_val]; rfl⟩
  map_one' := Fiber.ext (by change f (1 + e.val) = 1 + f e.val; rw [f.map_add, f.map_one])
  map_mul' x y := Fiber.ext (f.map_mul x.val y.val)
  map_zero' := rfl
  map_add' x y := Fiber.ext (f.map_add x.val y.val)

@[simp, grind =] theorem val_map (f : PreMeadowHom P Q) (e : ZeroMul P) (x : Fiber P e) :
    (map f e x).val = f x.val := rfl
@[simp, grind =] theorem map_id (e : ZeroMul P) : map (PreMeadowHom.id P) e = RingHom.id _ := by
  ext x : 1; rfl

/-- Fiber maps induced by a `PreMeadowHom` commute with `transitionMap`. -/
theorem map_transitionMap (f : PreMeadowHom P Q) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂)
    (x : Fiber P e₂) :
    map f e₁ (transitionMap h x) = transitionMap (ZeroMul.monotone_map f h) (map f e₂ x) :=
  Fiber.ext (f.map_add x.val e₁.val)

/-- Bundled ring-homomorphism commutation of `Fiber.map` with `transitionMap`. -/
theorem map_comp_transitionMap (f : PreMeadowHom P Q) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) :
    (map f e₁).comp (transitionMap h) =
      (transitionMap (ZeroMul.monotone_map f h)).comp (map f e₂) :=
  RingHom.ext (map_transitionMap f h)

end Fiber
end PreMeadow

/-- An equivalence (isomorphism) of pre-meadows, combining `P ≃ Q` with `PreMeadowHom P Q`. -/
structure PreMeadowEquiv (P : Type u) (Q : Type v) [PreMeadow P] [PreMeadow Q]
    extends P ≃ Q, PreMeadowHom P Q

/-- Underlying `PreMeadowHom P Q` of a `PreMeadowEquiv P Q`. -/
add_decl_doc PreMeadowEquiv.toPreMeadowHom

namespace PreMeadowEquiv

/-- Reflexive pre-meadow equivalence on `P`. -/
def refl (P : Type u) [PreMeadow P] : PreMeadowEquiv P P where
  __ := Equiv.refl P
  __ := PreMeadowHom.id P

section Basic
variable {P : Type u} {Q : Type v} {R : Type w} [PreMeadow P] [PreMeadow Q] [PreMeadow R]

/-- `EquivLike` instance for `PreMeadowEquiv` (which also supplies `FunLike`). -/
instance instEquivLike : EquivLike (PreMeadowEquiv P Q) P Q where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext] theorem ext {e₁ e₂ : PreMeadowEquiv P Q} (h : ∀ x : P, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem refl_apply (x : P) : refl P x = x := rfl
@[simp, grind =]
theorem coe_toPreMeadowHom (e : PreMeadowEquiv P Q) : (e.toPreMeadowHom : P → Q) = e := rfl
@[simp, grind =] theorem toEquiv_apply (e : PreMeadowEquiv P Q) (x : P) : e.toEquiv x = e x := rfl
@[simp, grind =] theorem map_zero (e : PreMeadowEquiv P Q) : e 0 = 0 := e.map_zero'
@[simp, grind =] theorem map_one (e : PreMeadowEquiv P Q) : e 1 = 1 := e.map_one'
@[simp, grind =] theorem map_add (e : PreMeadowEquiv P Q) (x y : P) : e (x + y) = e x + e y :=
  e.map_add' x y
@[simp, grind =] theorem map_mul (e : PreMeadowEquiv P Q) (x y : P) : e (x * y) = e x * e y :=
  e.map_mul' x y
@[simp, grind =] theorem map_neg (e : PreMeadowEquiv P Q) (x : P) : e (-x) = -e x :=
  e.toPreMeadowHom.map_neg x
@[simp, grind =] theorem map_sub (e : PreMeadowEquiv P Q) (x y : P) : e (x - y) = e x - e y :=
  e.toPreMeadowHom.map_sub x y

/-- Every pre-meadow equivalence commutes with `0 * ·`. -/
theorem map_zero_mul (e : PreMeadowEquiv P Q) (x : P) : e (0 * x) = 0 * e x :=
  e.toPreMeadowHom.map_zero_mul x

/-- Inverse of a pre-meadow equivalence. -/
def symm (e : PreMeadowEquiv P Q) : PreMeadowEquiv Q P where
  __ := e.toEquiv.symm
  map_zero' := e.toEquiv.injective (by
    change e.toFun (e.invFun 0) = e.toFun 0; rw [e.right_inv, e.map_zero'])
  map_one' := e.toEquiv.injective (by
    change e.toFun (e.invFun 1) = e.toFun 1; rw [e.right_inv, e.map_one'])
  map_add' x y := e.toEquiv.injective (by
    change e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y)
    rw [e.map_add', e.right_inv, e.right_inv, e.right_inv])
  map_mul' x y := e.toEquiv.injective (by
    change e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y)
    rw [e.map_mul', e.right_inv, e.right_inv, e.right_inv])

@[simp, grind =] theorem symm_apply_apply (e : PreMeadowEquiv P Q) (x : P) : e.symm (e x) = x :=
  e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : PreMeadowEquiv P Q) (y : Q) : e (e.symm y) = y :=
  e.right_inv y
@[simp, grind =] theorem symm_symm (e : PreMeadowEquiv P Q) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Transitivity (composition) of pre-meadow equivalences. -/
def trans (e₁ : PreMeadowEquiv P Q) (e₂ : PreMeadowEquiv Q R) : PreMeadowEquiv P R where
  __ := e₁.toEquiv.trans e₂.toEquiv
  __ := e₂.toPreMeadowHom.comp e₁.toPreMeadowHom

@[simp, grind =] theorem trans_apply (e₁ : PreMeadowEquiv P Q) (e₂ : PreMeadowEquiv Q R) (x : P) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Constructs a `PreMeadowEquiv` from a bijective `PreMeadowHom`. -/
noncomputable def ofBijective (f : PreMeadowHom P Q) (hf : Function.Bijective f) :
    PreMeadowEquiv P Q where
  __ := Equiv.ofBijective f hf
  __ := f

@[simp, grind =]
theorem ofBijective_apply (f : PreMeadowHom P Q) (hf : Function.Bijective f) (x : P) :
    ofBijective f hf x = f x := rfl

end Basic

/-- Every pre-meadow equivalence between pre-meadows with `abf` preserves `abf`. -/
@[simp, grind =] theorem map_abf {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]
    (e : PreMeadowEquiv P Q) : e abf = abf := by
  apply PreMeadowWithA.eq_abf_of_fiber_subsingleton
  · rw [← e.map_zero_mul, PreMeadowWithA.zero_mul_abf]
  · intro x y hx hy
    have hx' : e.symm x = abf := PreMeadowWithA.eq_abf_of_zero_mul_eq_abf (by
      rw [← e.symm.map_zero_mul, hx, e.symm_apply_apply])
    have hy' : e.symm y = abf := PreMeadowWithA.eq_abf_of_zero_mul_eq_abf (by
      rw [← e.symm.map_zero_mul, hy, e.symm_apply_apply])
    exact EquivLike.injective e.symm (hx'.trans hy'.symm)

/-- Every pre-meadow equivalence between common meadows automatically preserves `(·)⁻¹`. -/
@[simp, grind =] theorem map_inv {P : Type u} {Q : Type v} [CommonMeadow P] [CommonMeadow Q]
    (e : PreMeadowEquiv P Q) (x : P) : e x⁻¹ = (e x)⁻¹ := by
  have h_eq : (fun p : P ↦ e.symm (e p)⁻¹) = Inv.inv :=
    CommonMeadow.inv_unique
      (fun p ↦ EquivLike.injective e (by
        rw [e.map_mul, e.apply_symm_apply, CommonMeadow.mul_inv_eq, e.map_add, e.map_one,
          e.map_zero_mul, e.apply_symm_apply]))
      (fun p₁ p₂ ↦ by rw [e.map_mul, CommonMeadow.mul_inv, e.symm.map_mul])
      (fun p ↦ by
        rw [e.map_add, e.map_one, e.map_zero_mul, CommonMeadow.inv_one_add_zero_mul,
          e.symm.map_add, e.symm.map_one, e.symm.map_zero_mul, e.symm_apply_apply])
  exact (congrArg e (congrFun h_eq x).symm).trans (e.apply_symm_apply _)

end PreMeadowEquiv

namespace PreMeadow

namespace ZeroMul

/-- Order isomorphism `ZeroMul P ≃o ZeroMul Q` induced by a `PreMeadowEquiv P Q`. -/
def orderIso {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q] (f : PreMeadowEquiv P Q) :
    ZeroMul P ≃o ZeroMul Q where
  toFun := map f.toPreMeadowHom
  invFun := map f.symm.toPreMeadowHom
  left_inv e := ZeroMul.ext (f.symm_apply_apply e.val)
  right_inv e := ZeroMul.ext (f.apply_symm_apply e.val)
  map_rel_iff' {e₁ e₂} := by
    change f e₁.val * f e₂.val = f e₁.val ↔ e₁.val * e₂.val = e₁.val
    rw [← f.map_mul]; exact (EquivLike.injective f).eq_iff

/-- Evaluation of `ZeroMul.orderIso` as `ZeroMul.map`. -/
theorem orderIso_apply {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul P) : orderIso f e = map f.toPreMeadowHom e := rfl

/-- Evaluation of `(ZeroMul.orderIso f).symm` as `ZeroMul.map f.symm`. -/
theorem orderIso_symm_apply {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul Q) :
    (orderIso f).symm e = map f.symm.toPreMeadowHom e := rfl

@[simp, grind =] theorem val_orderIso {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul P) : (orderIso f e).val = f e.val := rfl
@[simp, grind =] theorem val_orderIso_symm {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul Q) : ((orderIso f).symm e).val = f.symm e.val := rfl

end ZeroMul

namespace Fiber

/-- Ring isomorphism `Fiber P e ≃+* Fiber Q (ZeroMul.orderIso f e)` from a `PreMeadowEquiv`. -/
def ringEquiv {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q] (f : PreMeadowEquiv P Q)
    (e : ZeroMul P) : Fiber P e ≃+* Fiber Q (ZeroMul.orderIso f e) where
  toFun := map f.toPreMeadowHom e
  invFun y := ⟨f.symm y.val, by
    rw [← f.symm.map_zero_mul, y.zero_mul_val]; exact f.symm_apply_apply e.val⟩
  left_inv x := Fiber.ext (f.symm_apply_apply x.val)
  right_inv y := Fiber.ext (f.apply_symm_apply y.val)
  map_mul' x y := (map f.toPreMeadowHom e).map_mul x y
  map_add' x y := (map f.toPreMeadowHom e).map_add x y

@[simp, grind =] theorem val_ringEquiv {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul P) (x : Fiber P e) :
    (ringEquiv f e x).val = f x.val := rfl
@[simp, grind =] theorem val_ringEquiv_symm {P : Type u} {Q : Type v} [PreMeadow P] [PreMeadow Q]
    (f : PreMeadowEquiv P Q) (e : ZeroMul P) (y : Fiber Q (ZeroMul.orderIso f e)) :
    ((ringEquiv f e).symm y).val = f.symm y.val := rfl

end Fiber
end PreMeadow

/-! ### Sub-pre-meadows -/

/-- A sub-pre-meadow of a pre-meadow `P`: a subset containing `0` and `1` and closed under
addition, negation, and multiplication. -/
structure SubPreMeadow (P : Type u) [PreMeadow P] where
  /-- Underlying carrier set in `P`. -/
  carrier : Set P
  /-- Closure under `0`. -/
  zero_mem' : (0 : P) ∈ carrier
  /-- Closure under `1`. -/
  one_mem' : (1 : P) ∈ carrier
  /-- Closure under `+`. -/
  add_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under unary `-`. -/
  neg_mem' : ∀ {x : P}, x ∈ carrier → -x ∈ carrier
  /-- Closure under `*`. -/
  mul_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace SubPreMeadow

section PreMeadow
variable {P : Type u} [PreMeadow P]

/-- `SetLike` instance for `SubPreMeadow`. -/
instance instSetLike : SetLike (SubPreMeadow P) P where
  coe := SubPreMeadow.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

@[ext] theorem ext {S₁ S₂ : SubPreMeadow P} (h : ∀ x : P, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_carrier {S : SubPreMeadow P} {x : P} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
@[simp] theorem zero_mem (S : SubPreMeadow P) : (0 : P) ∈ S := S.zero_mem'
@[simp] theorem one_mem (S : SubPreMeadow P) : (1 : P) ∈ S := S.one_mem'

/-- Closure of `S` under addition. -/
theorem add_mem (S : SubPreMeadow P) {x y : P} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S :=
  S.add_mem' hx hy

/-- Closure of `S` under unary negation. -/
theorem neg_mem (S : SubPreMeadow P) {x : P} (hx : x ∈ S) : -x ∈ S := S.neg_mem' hx

/-- Closure of `S` under subtraction. -/
theorem sub_mem (S : SubPreMeadow P) {x y : P} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ S :=
  PreMeadow.sub_eq_add_neg x y ▸ S.add_mem hx (S.neg_mem hy)

/-- Closure of `S` under multiplication. -/
theorem mul_mem (S : SubPreMeadow P) {x y : P} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

/-- Closure of `S` under `0 * ·`. -/
theorem zero_mul_mem (S : SubPreMeadow P) {x : P} (hx : x ∈ S) : 0 * x ∈ S :=
  S.mul_mem S.zero_mem hx

/-- Zero on `S : SubPreMeadow P`. -/
instance instZeroSubtype (S : SubPreMeadow P) : Zero S := ⟨⟨0, S.zero_mem⟩⟩
/-- One on `S : SubPreMeadow P`. -/
instance instOneSubtype (S : SubPreMeadow P) : One S := ⟨⟨1, S.one_mem⟩⟩
/-- Addition on `S : SubPreMeadow P`. -/
instance instAddSubtype (S : SubPreMeadow P) : Add S :=
  ⟨fun x y ↦ ⟨x.val + y.val, S.add_mem x.property y.property⟩⟩
/-- Negation on `S : SubPreMeadow P`. -/
instance instNegSubtype (S : SubPreMeadow P) : Neg S := ⟨fun x ↦ ⟨-x.val, S.neg_mem x.property⟩⟩
/-- Subtraction on `S : SubPreMeadow P`. -/
instance instSubSubtype (S : SubPreMeadow P) : Sub S :=
  ⟨fun x y ↦ ⟨x.val - y.val, S.sub_mem x.property y.property⟩⟩
/-- Multiplication on `S : SubPreMeadow P`. -/
instance instMulSubtype (S : SubPreMeadow P) : Mul S :=
  ⟨fun x y ↦ ⟨x.val * y.val, S.mul_mem x.property y.property⟩⟩

@[simp, norm_cast] theorem coe_zero (S : SubPreMeadow P) : ((0 : S) : P) = 0 := rfl
@[simp, norm_cast] theorem coe_one (S : SubPreMeadow P) : ((1 : S) : P) = 1 := rfl
@[simp, norm_cast] theorem coe_add (S : SubPreMeadow P) (x y : S) : ((x + y : S) : P) = x + y := rfl
@[simp, norm_cast] theorem coe_neg (S : SubPreMeadow P) (x : S) : ((-x : S) : P) = -x := rfl
@[simp, norm_cast] theorem coe_sub (S : SubPreMeadow P) (x y : S) : ((x - y : S) : P) = x - y := rfl
@[simp, norm_cast] theorem coe_mul (S : SubPreMeadow P) (x y : S) : ((x * y : S) : P) = x * y := rfl

/-- Inherited `PreMeadow` structure on the subtype `S` of a `SubPreMeadow P`. -/
instance instPreMeadow (S : SubPreMeadow P) : PreMeadow S where
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (zero_add x.val)
  add_zero x := Subtype.ext (add_zero x.val)
  nsmul := nsmulRec
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  npow := npowRec
  mul_comm x y := Subtype.ext (mul_comm x.val y.val)
  neg_neg x := Subtype.ext (neg_neg x.val)
  left_distrib x y z := Subtype.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := Subtype.ext (right_distrib x.val y.val z.val)
  sub_eq_add_neg x y := Subtype.ext (PreMeadow.sub_eq_add_neg x.val y.val)
  add_neg_eq_zero_mul x := Subtype.ext (PreMeadow.add_neg_eq_zero_mul x.val)
  zero_mul_add x y := Subtype.ext (PreMeadow.zero_mul_add x.val y.val)

/-- Canonical inclusion `PreMeadowHom S P` of a sub-pre-meadow `S` into `P`. -/
def subtypeHom (S : SubPreMeadow P) : PreMeadowHom S P where
  toFun x := x.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem subtypeHom_apply (S : SubPreMeadow P) (x : S) : S.subtypeHom x = x.val :=
  rfl

/-- `subtypeHom S` is injective. -/
theorem subtypeHom_injective (S : SubPreMeadow P) : Function.Injective S.subtypeHom :=
  Subtype.val_injective

/-- Partial order on `SubPreMeadow P` given by carrier inclusion. -/
instance instPartialOrder : PartialOrder (SubPreMeadow P) := .ofSetLike (SubPreMeadow P)

/-- Top sub-pre-meadow `⊤` with carrier `Set.univ`. -/
instance instTop : Top (SubPreMeadow P) :=
  ⟨{ carrier := Set.univ
     zero_mem' := trivial
     one_mem' := trivial
     add_mem' := fun _ _ ↦ trivial
     neg_mem' := fun _ ↦ trivial
     mul_mem' := fun _ _ ↦ trivial }⟩

/-- Binary intersection `S₁ ⊓ S₂` of sub-pre-meadows. -/
instance instMin : Min (SubPreMeadow P) where
  min S₁ S₂ :=
    { carrier := S₁.carrier ∩ S₂.carrier
      zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
      one_mem' := ⟨S₁.one_mem, S₂.one_mem⟩
      add_mem' := fun hx hy ↦ ⟨S₁.add_mem hx.1 hy.1, S₂.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨S₁.neg_mem hx.1, S₂.neg_mem hx.2⟩
      mul_mem' := fun hx hy ↦ ⟨S₁.mul_mem hx.1 hy.1, S₂.mul_mem hx.2 hy.2⟩ }

/-- Arbitrary intersection `sInf 𝓢` of a set of sub-pre-meadows. -/
instance instInfSet : InfSet (SubPreMeadow P) where
  sInf 𝓢 :=
    { carrier := ⋂ S ∈ 𝓢, S.carrier
      zero_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.zero_mem
      one_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.one_mem
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.add_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.neg_mem (Set.mem_iInter₂.mp hx S hS)
      mul_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.mul_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS) }

/-- Complete lattice structure on `SubPreMeadow P` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (SubPreMeadow P) where
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  __ := completeLatticeOfInf (SubPreMeadow P) fun _ ↦
    ⟨fun S hS _ hx ↦ Set.mem_iInter₂.mp hx S hS,
     fun _ h _ hx ↦ Set.mem_iInter₂.mpr fun _ hT ↦ h hT hx⟩

@[simp] theorem mem_top (x : P) : x ∈ (⊤ : SubPreMeadow P) := trivial
@[simp, grind =] theorem coe_top : ((⊤ : SubPreMeadow P) : Set P) = Set.univ := rfl
@[simp, grind =]
theorem mem_inf {S₁ S₂ : SubPreMeadow P} {x : P} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl
@[simp, grind =] theorem coe_inf (S₁ S₂ : SubPreMeadow P) :
    ((S₁ ⊓ S₂ : SubPreMeadow P) : Set P) = (S₁ : Set P) ∩ S₂ := rfl

/-- Image sub-pre-meadow `f.range` of a `PreMeadowHom f : P → Q`. -/
def _root_.PreMeadowHom.range {Q : Type v} [PreMeadow Q] (f : PreMeadowHom P Q) :
    SubPreMeadow Q where
  carrier := Set.range f
  zero_mem' := ⟨0, f.map_zero⟩
  one_mem' := ⟨1, f.map_one⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, f.map_add x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, f.map_neg x⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, f.map_mul x y⟩

@[simp, grind =]
theorem _root_.PreMeadowHom.mem_range {Q : Type v} [PreMeadow Q] (f : PreMeadowHom P Q) {y : Q} :
    y ∈ f.range ↔ ∃ x : P, f x = y := Iff.rfl

/-- Preimage sub-pre-meadow `S.comap f` along a `PreMeadowHom f : P → Q`. -/
def comap {Q : Type v} [PreMeadow Q] (f : PreMeadowHom P Q) (S : SubPreMeadow Q) :
    SubPreMeadow P where
  carrier := f ⁻¹' S.carrier
  zero_mem' := by change f 0 ∈ S; rw [f.map_zero]; exact S.zero_mem
  one_mem' := by change f 1 ∈ S; rw [f.map_one]; exact S.one_mem
  add_mem' hx hy := by change f (_ + _) ∈ S; rw [f.map_add]; exact S.add_mem hx hy
  neg_mem' hx := by change f (-_) ∈ S; rw [f.map_neg]; exact S.neg_mem hx
  mul_mem' hx hy := by change f (_ * _) ∈ S; rw [f.map_mul]; exact S.mul_mem hx hy

@[simp, grind =]
theorem mem_comap {Q : Type v} [PreMeadow Q] (f : PreMeadowHom P Q) (S : SubPreMeadow Q)
    {x : P} : x ∈ S.comap f ↔ f x ∈ S := Iff.rfl

end PreMeadow

section PreMeadowWithA
variable {P : Type u} [PreMeadowWithA P]

/-- Every sub-pre-meadow `S` of a `PreMeadowWithA P` containing `abf` inherits a canonical
`PreMeadowWithA S` structure with absorbent element `⟨abf, habf⟩` (because for any zero-multiple
`z ∈ S` with singleton fiber in `S`, both `z` and `1 + z` lie in the `z`-fiber of `S`, forcing
`1 + z = z` and hence `z = abf`). -/
@[instance_reducible]
def preMeadowWithA (S : SubPreMeadow P) (habf : abf ∈ S) : PreMeadowWithA S where
  __ := S.instPreMeadow
  abf := ⟨abf, habf⟩
  zero_mul_abf := Subtype.ext PreMeadowWithA.zero_mul_abf
  eq_abf_of_zero_mul_eq_abf hx := Subtype.ext (PreMeadowWithA.eq_abf_of_zero_mul_eq_abf
    (congrArg Subtype.val hx))
  eq_abf_of_fiber_subsingleton {z} hz hxy := by
    have h1z : (0 : S) * (1 + z) = z := by rw [PreMeadow.zero_mul_add, mul_one, hz]
    have heq : (1 : S) + z = z := hxy (1 + z) z h1z hz
    exact Subtype.ext (PreMeadow.eq_abf_of_one_add_eq (congrArg Subtype.val hz)
      (congrArg Subtype.val heq))
  add_abf x := Subtype.ext (PreMeadowWithA.add_abf x.val)

@[simp, norm_cast]
theorem coe_abf_preMeadowWithA (S : SubPreMeadow P) (habf : abf ∈ S) :
    ((@PreMeadowWithA.abf S (S.preMeadowWithA habf)) : P) = abf := rfl

end PreMeadowWithA
end SubPreMeadow
