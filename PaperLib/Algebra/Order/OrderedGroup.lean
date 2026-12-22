module

public import Mathlib.Basic.Real.Embedding
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.Order.Sum.Order
public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic

import Mathlib.Tactic.Group

/-!
# Bi-Ordered Groups, Root Commutativity, Divisible Hulls, Convex Subgroups, and Hölder's Theorem

This file develops the structure theory of noncommutative left-ordered and bi-ordered groups,
ordered group homomorphisms and isomorphisms, rational divisible hulls of linearly ordered abelian
groups, the complete lattice and normal quotients of `TauCeti.ConvexSubgroup`, and Hölder's
commutativity and real-embedding theorems for Archimedean bi-ordered groups.

## Main declarations

- `zpow_right_strictMono_of_one_lt`, `zpow_left_strictMono_of_pos`,
  `zpow_left_strictAnti_of_neg`, `OrderMonoidIso.conj`, `OrderAddMonoidIso.conj`.
- `Commute.of_pow_left`.
- `OrderMonoidHom.strictMono_iff_injective`, `OrderMonoidHom.toOrderEmbedding`,
  `OrderMonoidIso.ofBijective`, `LowerSet.le_Iio_or_eq_Iic_of_le_Iic`,
  `DivisibleHull.instIsDivisibleByNat`, `DivisibleHull.liftOrderAddMonoidHom`,
  `DivisibleHull.existsUnique_orderAddMonoidHom`.
- `TauCeti.ConvexSubgroup.instCompleteLattice`, `TauCeti.ConvexSubgroup.mem_sSup_of_directedOn`,
  `TauCeti.ConvexSubgroup.normalQuotientLinearOrder`,
  `TauCeti.ConvexSubgroup.normalQuotientMulLeftMono`,
  `TauCeti.ConvexSubgroup.normalQuotientMulRightMono`.
- `IsArchimedeanGroup`, `IsArchimedeanAddGroup`, `IsArchimedeanGroup.of_mulArchimedean`,
  `IsArchimedeanAddGroup.of_archimedean`, `IsArchimedeanGroup.mul_comm`,
  `CommGroup.ofIsArchimedeanGroup`, `IsArchimedeanGroup.exists_orderMonoidHom_real_injective`,
  `IsArchimedeanAddGroup.exists_orderAddMonoidHom_real_injective`.
-/

@[expose] public section

/-! ### Noncommutative integer-power monotonicity and conjugation automorphisms -/

section LeftOrderedZPow

variable {G : Type*} [Group G] [Preorder G] [MulLeftMono G]

/-- In a group with a left-monotone preorder, for `1 < f`, the integer-power map `n ↦ f ^ n` is
strictly monotone. -/
@[to_additive zsmul_left_strictMono_of_pos
  /-- In an additive group with a left-monotone preorder, for `0 < f`, the integer-multiple map
  `n ↦ n • f` is strictly monotone. -/]
theorem zpow_right_strictMono_of_one_lt {f : G} (hf : 1 < f) : StrictMono (fun n : ℤ ↦ f ^ n) :=
  strictMono_int_of_lt_succ fun n ↦ by
    rw [zpow_add_one]
    exact lt_of_le_not_ge
      (by simpa only [mul_one] using (mul_le_mul_iff_left (f ^ n)).mpr hf.le)
      (fun hge ↦ hf.not_ge ((mul_le_mul_iff_left (f ^ n)).mp (by simpa only [mul_one] using hge)))

/-- In a group with a left-monotone preorder, for `1 < f`, `f ^ m ≤ f ^ n` holds iff `m ≤ n`. -/
@[to_additive zsmul_le_zsmul_iff_left_of_pos
  /-- In an additive group with a left-monotone preorder, for `0 < f`, `m • f ≤ n • f` holds iff
  `m ≤ n`. -/]
theorem zpow_le_zpow_iff_right_of_one_lt {f : G} (hf : 1 < f) {m n : ℤ} :
    f ^ m ≤ f ^ n ↔ m ≤ n := (zpow_right_strictMono_of_one_lt hf).le_iff_le

/-- In a group with a left-monotone preorder, for `1 < f`, `f ^ m < f ^ n` holds iff `m < n`. -/
@[to_additive zsmul_lt_zsmul_iff_left_of_pos
  /-- In an additive group with a left-monotone preorder, for `0 < f`, `m • f < n • f` holds iff
  `m < n`. -/]
theorem zpow_lt_zpow_iff_right_of_one_lt {f : G} (hf : 1 < f) {m n : ℤ} :
    f ^ m < f ^ n ↔ m < n := (zpow_right_strictMono_of_one_lt hf).lt_iff_lt

end LeftOrderedZPow

section BiOrderedZPow

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- In a bi-ordered group, raising to a positive integer exponent `0 < n` is strictly monotone. -/
@[to_additive zsmul_right_strictMono_of_pos
  /-- In a bi-ordered additive group, scaling by a positive integer `0 < n` is strictly
  monotone. -/]
theorem zpow_left_strictMono_of_pos {n : ℤ} (hn : 0 < n) : StrictMono (fun x : G ↦ x ^ n) := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  simpa only [zpow_natCast] using pow_left_strictMono (Int.ofNat_lt.mp hn).ne' hab

/-- In a bi-ordered group, raising to a negative integer exponent `n < 0` is strictly antitone. -/
@[to_additive zsmul_right_strictAnti_of_neg
  /-- In a bi-ordered additive group, scaling by a negative integer `n < 0` is strictly
  antitone. -/]
theorem zpow_left_strictAnti_of_neg {n : ℤ} (hn : n < 0) : StrictAnti (fun x : G ↦ x ^ n) := by
  intro a b hab
  have hlt : b⁻¹ ^ (-n) < a⁻¹ ^ (-n) :=
    zpow_left_strictMono_of_pos (neg_pos.mpr hn) (inv_lt_inv_iff.mpr hab)
  rwa [inv_zpow, ← zpow_neg, neg_neg, inv_zpow, ← zpow_neg, neg_neg] at hlt

/-- In a bi-ordered group, for `0 < n`, `a ^ n ≤ b ^ n` holds if and only if `a ≤ b`. -/
@[to_additive zsmul_le_zsmul_iff_right_of_pos
  /-- In a bi-ordered additive group, for `0 < n`, `n • a ≤ n • b` holds if and only if
  `a ≤ b`. -/]
theorem zpow_le_zpow_iff_left_of_pos {a b : G} {n : ℤ} (hn : 0 < n) :
    a ^ n ≤ b ^ n ↔ a ≤ b := (zpow_left_strictMono_of_pos hn).le_iff_le

/-- In a bi-ordered group, for `0 < n`, `a ^ n < b ^ n` holds if and only if `a < b`. -/
@[to_additive zsmul_lt_zsmul_iff_right_of_pos
  /-- In a bi-ordered additive group, for `0 < n`, `n • a < n • b` holds if and only if
  `a < b`. -/]
theorem zpow_lt_zpow_iff_left_of_pos {a b : G} {n : ℤ} (hn : 0 < n) :
    a ^ n < b ^ n ↔ a < b := (zpow_left_strictMono_of_pos hn).lt_iff_lt

end BiOrderedZPow

namespace OrderMonoidIso

variable {G : Type*} [Group G] [Preorder G] [MulLeftMono G] [MulRightMono G]

/-- Conjugation `g ↦ f * g * f⁻¹` by `f` in a bi-ordered preordered group as an ordered group
automorphism `G ≃*o G`. -/
@[to_additive OrderAddMonoidIso.conj
  /-- Additive conjugation `g ↦ f + g + -f` by `f` in a bi-ordered preordered additive group as an
  ordered additive group automorphism `G ≃+o G`. -/]
def conj (f : G) : G ≃*o G where
  toFun g := f * g * f⁻¹
  invFun g := f⁻¹ * g * f
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' a b := by simp [mul_assoc]
  map_le_map_iff' := (mul_le_mul_iff_right f⁻¹).trans (mul_le_mul_iff_left f)

/-- Definitional unfolding of `OrderMonoidIso.conj f`. -/
@[to_additive OrderAddMonoidIso.conj_def
  /-- Definitional unfolding of `OrderAddMonoidIso.conj f`. -/]
theorem conj_def (f : G) : OrderMonoidIso.conj f =
      { toFun := fun g ↦ f * g * f⁻¹
        invFun := fun g ↦ f⁻¹ * g * f
        left_inv := fun g ↦ by simp [mul_assoc]
        right_inv := fun g ↦ by simp [mul_assoc]
        map_mul' := fun a b ↦ by simp [mul_assoc]
        map_le_map_iff' := (mul_le_mul_iff_right f⁻¹).trans (mul_le_mul_iff_left f) } := rfl

/-- Evaluation of `OrderMonoidIso.conj f` on `g`. -/
@[to_additive (attr := simp, grind =) OrderAddMonoidIso.conj_apply
  /-- Evaluation of `OrderAddMonoidIso.conj f` on `g`. -/]
theorem conj_apply (f g : G) : OrderMonoidIso.conj f g = f * g * f⁻¹ := rfl

/-- Evaluation of the inverse `(OrderMonoidIso.conj f).symm` on `g`. -/
@[to_additive (attr := simp, grind =) OrderAddMonoidIso.conj_symm_apply
  /-- Evaluation of the inverse `(OrderAddMonoidIso.conj f).symm` on `g`. -/]
theorem conj_symm_apply (f g : G) : (OrderMonoidIso.conj f).symm g = f⁻¹ * g * f := rfl

/-- Conjugation by `1` is the identity ordered group automorphism. -/
@[to_additive (attr := simp, grind =) OrderAddMonoidIso.conj_zero
  /-- Conjugation by `0` is the identity ordered additive group automorphism. -/]
theorem conj_one : OrderMonoidIso.conj (1 : G) = OrderMonoidIso.refl G := by
  ext g
  simp

/-- Conjugation by `f * g` is the composite of conjugation by `g` followed by conjugation by `f`. -/
@[to_additive (attr := simp, grind =) OrderAddMonoidIso.conj_add
  /-- Conjugation by `f + g` is the composite of conjugation by `g` followed by conjugation by
  `f`. -/]
theorem conj_mul (f g : G) :
    OrderMonoidIso.conj (f * g) = (OrderMonoidIso.conj g).trans (OrderMonoidIso.conj f) := by
  ext x
  simp [mul_assoc]

/-- Conjugation by `f⁻¹` is the inverse ordered group automorphism of conjugation by `f`. -/
@[to_additive OrderAddMonoidIso.conj_neg
  /-- Conjugation by `-f` is the inverse ordered additive group automorphism of conjugation by
  `f`. -/]
theorem conj_inv (f : G) : OrderMonoidIso.conj f⁻¹ = (OrderMonoidIso.conj f).symm := by
  ext x
  simp

end OrderMonoidIso

/-! ### B. H. Neumann's root-commutativity in groups with unique roots -/

namespace Commute

section HasUniqueRoots

variable {G : Type*} [Group G] [HasUniqueRoots G] {a b : G}

/-- **B. H. Neumann's Root-Commutativity** (natural exponents): in a group with unique roots, if a
nonzero power `a ^ n` commutes with `b`, then `a` commutes with `b`. -/
@[to_additive
  /-- **B. H. Neumann's Root-Commutativity** (natural multiples): in an additive group with unique
  divisibility, if a nonzero multiple `n • a` commutes with `b`, then `a` commutes with `b`. -/]
theorem of_pow_left {n : ℕ} (hn : n ≠ 0) (h : Commute (a ^ n) b) : Commute a b :=
  of_zpow_left (by simpa only [zpow_natCast] using h) (Int.natCast_ne_zero.mpr hn)

end HasUniqueRoots

end Commute

/-! ### Ordered group embeddings, initial segments, and divisible hulls -/

namespace OrderMonoidHom

variable {α β : Type*} [MulOneClass α] [LinearOrder α] [MulOneClass β] [PartialOrder β]

/-- An ordered monoid homomorphism from a linearly ordered monoid to a partially ordered monoid is
strictly monotone if and only if it is injective. -/
@[to_additive
  /-- An ordered additive monoid homomorphism from a linearly ordered additive monoid to a
  partially ordered additive monoid is strictly monotone if and only if it is injective. -/]
theorem strictMono_iff_injective (f : α →*o β) :
    StrictMono f ↔ Function.Injective f := f.monotone'.strictMono_iff_injective

/-- An injective ordered monoid homomorphism from a linearly ordered monoid defines an order
embedding. -/
@[to_additive (attr := simps!)
  /-- An injective ordered additive monoid homomorphism from a linearly ordered additive monoid
  defines an order embedding. -/]
def toOrderEmbedding (f : α →*o β) (hf : Function.Injective f) : α ↪o β :=
  OrderEmbedding.ofStrictMono f (f.strictMono_iff_injective.mpr hf)

end OrderMonoidHom

namespace OrderMonoidIso

variable {α β : Type*} [MulOneClass α] [LinearOrder α] [MulOneClass β] [PartialOrder β]

/-- A bijective ordered monoid homomorphism from a linearly ordered monoid to a partially ordered
monoid is an ordered monoid isomorphism. -/
@[to_additive /-- A bijective ordered additive monoid homomorphism from a linearly ordered additive
monoid to a partially ordered additive monoid is an ordered additive monoid isomorphism. -/]
noncomputable def ofBijective (f : α →*o β) (hf : Function.Bijective f) : α ≃*o β where
  __ := MulEquiv.ofBijective f.toMonoidHom hf
  map_le_map_iff' := (f.monotone'.strictMono_of_injective hf.1).le_iff_le

/-- Evaluation of `OrderMonoidIso.ofBijective f hf` agrees with `f`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of `OrderAddMonoidIso.ofBijective f hf` agrees with `f`. -/]
theorem ofBijective_apply (f : α →*o β) (hf : Function.Bijective f) (x : α) :
    ofBijective f hf x = f x := rfl

/-- Underlying function coercion of `OrderMonoidIso.ofBijective f hf` is `f`. -/
@[to_additive (attr := simp)
  /-- Underlying function coercion of `OrderAddMonoidIso.ofBijective f hf` is `f`. -/]
theorem coe_ofBijective (f : α →*o β) (hf : Function.Bijective f) :
    (ofBijective f hf : α → β) = f := rfl

end OrderMonoidIso

namespace Sum.Lex

variable {I J : Type*} [Preorder I] [Preorder J]

/-- Canonical left order embedding `I ↪o I ⊕ₗ J` into the lexicographic disjoint sum. -/
@[simps]
def inlOrderEmbedding : I ↪o I ⊕ₗ J where
  toFun i := toLex (Sum.inl i)
  inj' := toLex.injective.comp Sum.inl_injective
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

/-- Canonical right order embedding `J ↪o I ⊕ₗ J` into the lexicographic disjoint sum. -/
@[simps]
def inrOrderEmbedding : J ↪o I ⊕ₗ J where
  toFun j := toLex (Sum.inr j)
  inj' := toLex.injective.comp Sum.inr_injective
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

/-- Every element in the left summand of `I ⊕ₗ J` lies strictly below every element in the right
summand. -/
theorem inlOrderEmbedding_lt_inrOrderEmbedding (i : I) (j : J) :
    inlOrderEmbedding (J := J) i < inrOrderEmbedding (I := I) j := Sum.Lex.inl_lt_inr i j

end Sum.Lex

namespace LowerSet

variable {I : Type*} [LinearOrder I]

/-- In a linear order `I`, every member of a lower set `S` is strictly less than every non-member
of `S`. -/
theorem lt_of_mem_of_notMem {S : LowerSet I} {i j : I} (hi : i ∈ S) (hj : j ∉ S) : i < j :=
  lt_of_not_ge fun hle ↦ hj (S.lower hle hi)

/-- In a linear order `I`, `i ∉ S` for `S : LowerSet I` if and only if every member of `S` lies
strictly below `i`. -/
theorem notMem_iff_forall_lt {S : LowerSet I} {i : I} : i ∉ S ↔ ∀ s ∈ S, s < i :=
  ⟨fun hi _ hs ↦ lt_of_mem_of_notMem hs hi, fun h hi ↦ lt_irrefl i (h i hi)⟩

/-- In a linear order `I`, strict inclusion `S < T` between lower sets holds if and only if `T`
contains an element not in `S`. -/
theorem lt_iff_exists_mem_notMem {S T : LowerSet I} : S < T ↔ ∃ i ∈ T, i ∉ S := by
  refine ⟨fun h ↦ Set.not_subset.mp h.not_ge, fun ⟨i, hiT, hiS⟩ ↦ ?_⟩
  exact lt_of_le_not_ge (fun s hs ↦ T.lower (lt_of_mem_of_notMem hs hiS).le hiT)
    (fun hTS ↦ hiS (hTS hiT))

/-- In a linear order `I`, `S ≤ LowerSet.Iio i` holds if and only if `i ∉ S`. -/
@[simp, grind =]
theorem le_Iio_iff_notMem {S : LowerSet I} {i : I} : S ≤ LowerSet.Iio i ↔ i ∉ S := by
  rw [← LowerSet.coe_subset_coe, LowerSet.coe_Iio, Set.subset_def]
  exact notMem_iff_forall_lt.symm

/-- Dichotomy for lower sets in a linear order: if `S ≤ LowerSet.Iic i`, then either `S ≤
LowerSet.Iio i` or `S = LowerSet.Iic i`. -/
theorem le_Iio_or_eq_Iic_of_le_Iic {S : LowerSet I} {i : I} (hS : S ≤ LowerSet.Iic i) :
    S ≤ LowerSet.Iio i ∨ S = LowerSet.Iic i := by
  by_cases hi : i ∈ S
  · exact Or.inr (le_antisymm hS (LowerSet.Iic_le.mpr hi))
  · exact Or.inl (le_Iio_iff_notMem.mpr hi)

end LowerSet

namespace DivisibleHull

section IsDivisibleByNat

/-- Every `ℚ`-module is `ℕ`-divisible via scalar multiplication by `(n : ℚ)⁻¹`. -/
theorem isDivisibleByNatOfModuleRat (M : Type*) [AddCommGroup M] [Module ℚ M] :
    IsDivisibleBy M ℕ where
  exists_div x {n} hn :=
    ⟨(n : ℚ)⁻¹ • x, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
        one_smul]⟩

/-- The divisible hull of an additive commutative group is `ℕ`-divisible. -/
instance instIsDivisibleByNat {Γ : Type*} [AddCommGroup Γ] :
    IsDivisibleBy (DivisibleHull Γ) ℕ := isDivisibleByNatOfModuleRat (DivisibleHull Γ)

private noncomputable def chooseDiv {Λ : Type*} [AddCommGroup Λ] [IsDivisibleBy Λ ℕ]
    (x : Λ) (s : ℕ+) : Λ :=
  (IsDivisibleBy.exists_div x s.ne_zero).choose

private lemma nsmul_chooseDiv {Λ : Type*} [AddCommGroup Λ] [IsDivisibleBy Λ ℕ]
    (x : Λ) (s : ℕ+) : s.val • chooseDiv x s = x :=
  (IsDivisibleBy.exists_div x s.ne_zero).choose_spec

private lemma mul_nsmul_chooseDiv_left {Γ Λ F : Type*} [AddCommMonoid Γ] [AddCommGroup Λ]
    [IsDivisibleBy Λ ℕ] [FunLike F Γ Λ] [AddMonoidHomClass F Γ Λ] (f : F) (m : Γ) (s₁ s₂ : ℕ+) :
    (s₁ * s₂).val • chooseDiv (f m) s₁ = f (s₂.val • m) := by
  rw [PNat.mul_coe, mul_comm, mul_smul, nsmul_chooseDiv, map_nsmul]

private lemma mul_nsmul_chooseDiv_right {Γ Λ F : Type*} [AddCommMonoid Γ] [AddCommGroup Λ]
    [IsDivisibleBy Λ ℕ] [FunLike F Γ Λ] [AddMonoidHomClass F Γ Λ] (f : F) (m : Γ) (s₁ s₂ : ℕ+) :
    (s₁ * s₂).val • chooseDiv (f m) s₂ = f (s₁.val • m) := by
  rw [mul_comm, mul_nsmul_chooseDiv_left]

end IsDivisibleByNat

section LiftAddMonoidHom

variable {Γ Λ : Type*} [AddCommGroup Γ] [HasUniqueDiv Γ]
variable [AddCommGroup Λ] [HasUniqueDiv Λ] [IsDivisibleBy Λ ℕ]

private lemma chooseDiv_eq_of_mk_eq_mk (f : Γ →+ Λ) {m m' : Γ} {s s' : ℕ+}
    (h : mk m s = mk m' s') :
    chooseDiv (f m) s = chooseDiv (f m') s' := by
  apply nsmul_right_injective (s * s').ne_zero
  dsimp only
  rw [mul_nsmul_chooseDiv_left, mul_nsmul_chooseDiv_right, mk_eq_mk_iff_smul_eq_smul.mp h]

/-- Canonical additive homomorphism `DivisibleHull Γ →+ Λ` extending `f : Γ →+ Λ` when both `Γ`
and `Λ` have unique divisibility and `Λ` is `ℕ`-divisible. -/
@[no_expose]
noncomputable def liftAddMonoidHom (f : Γ →+ Λ) : DivisibleHull Γ →+ Λ where
  toFun x := liftOn x (fun m s ↦ chooseDiv (f m) s)
    (fun _ _ _ _ h ↦ chooseDiv_eq_of_mk_eq_mk f h)
  map_zero' := by
    rw [← mk_zero 1, liftOn_mk]
    apply nsmul_right_injective (1 : ℕ+).ne_zero
    dsimp only
    rw [nsmul_chooseDiv, map_zero, smul_zero]
  map_add' x y := by
    induction x with | mk m₁ s₁ =>
    induction y with | mk m₂ s₂ =>
    rw [mk_add_mk]
    simp only [liftOn_mk]
    apply nsmul_right_injective (s₁ * s₂).ne_zero
    dsimp only
    rw [nsmul_chooseDiv, smul_add, mul_nsmul_chooseDiv_left, mul_nsmul_chooseDiv_right, map_add]

/-- Scaling `liftAddMonoidHom f (mk m s)` by `s` recovers `f m`. -/
theorem nsmul_liftAddMonoidHom_mk (f : Γ →+ Λ) (m : Γ) (s : ℕ+) :
    s.val • liftAddMonoidHom f (mk m s) = f m :=
  nsmul_chooseDiv (f m) s

/-- Characterization of `DivisibleHull.liftAddMonoidHom f` on a fraction `mk m s`: it is the
unique element of `Λ` whose `s`-multiple equals `f m`. -/
theorem liftAddMonoidHom_mk_eq_iff (f : Γ →+ Λ) (m : Γ) (s : ℕ+) {y : Λ} :
    liftAddMonoidHom f (mk m s) = y ↔ s.val • y = f m :=
  ⟨fun h ↦ h ▸ nsmul_liftAddMonoidHom_mk f m s, fun h ↦
    nsmul_right_injective s.ne_zero ((nsmul_liftAddMonoidHom_mk f m s).trans h.symm)⟩

/-- `DivisibleHull.liftAddMonoidHom f` agrees with `f` on the canonical image of `Γ`. -/
@[simp, grind =]
theorem liftAddMonoidHom_coe (f : Γ →+ Λ) (m : Γ) : liftAddMonoidHom f m = f m := by
  simpa using nsmul_liftAddMonoidHom_mk f m 1

private lemma mul_nsmul_liftAddMonoidHom_left (f : Γ →+ Λ) (m : Γ) (s₁ s₂ : ℕ+) :
    (s₁ * s₂).val • liftAddMonoidHom f (mk m s₁) = f (s₂.val • m) := by
  rw [PNat.mul_coe, mul_comm, mul_smul, nsmul_liftAddMonoidHom_mk, map_nsmul]

private lemma mul_nsmul_liftAddMonoidHom_right (f : Γ →+ Λ) (m : Γ) (s₁ s₂ : ℕ+) :
    (s₁ * s₂).val • liftAddMonoidHom f (mk m s₂) = f (s₁.val • m) := by
  rw [mul_comm, mul_nsmul_liftAddMonoidHom_left]

end LiftAddMonoidHom

section LiftOrderAddMonoidHom

variable {Γ Λ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ] [IsDivisibleBy Λ ℕ]

/-- Canonical ordered group homomorphism `DivisibleHull Γ →+o Λ` extending `ι : Γ →+o Λ` into an
`ℕ`-divisible linearly ordered abelian group `Λ`. -/
noncomputable def liftOrderAddMonoidHom (ι : Γ →+o Λ) : DivisibleHull Γ →+o Λ where
  __ := liftAddMonoidHom ι.toAddMonoidHom
  monotone' x y h := by
    induction x with | mk m₁ s₁ =>
    induction y with | mk m₂ s₂ =>
    rw [← nsmul_le_nsmul_iff_right (s₁ * s₂).ne_zero]
    change (s₁ * s₂).val • liftAddMonoidHom ι.toAddMonoidHom (mk m₁ s₁) ≤
      (s₁ * s₂).val • liftAddMonoidHom ι.toAddMonoidHom (mk m₂ s₂)
    rw [mul_nsmul_liftAddMonoidHom_left, mul_nsmul_liftAddMonoidHom_right]
    exact ι.monotone' (mk_le_mk.mp h)

/-- Underlying additive homomorphism of `DivisibleHull.liftOrderAddMonoidHom ι`. -/
theorem toAddMonoidHom_liftOrderAddMonoidHom (ι : Γ →+o Λ) :
    (liftOrderAddMonoidHom ι).toAddMonoidHom = liftAddMonoidHom ι.toAddMonoidHom := rfl

/-- Coercion of `DivisibleHull.liftOrderAddMonoidHom ι` to `DivisibleHull Γ →+ Λ`. -/
@[simp, grind =] theorem coe_addMonoidHom_liftOrderAddMonoidHom (ι : Γ →+o Λ) :
    (liftOrderAddMonoidHom ι : DivisibleHull Γ →+ Λ) = liftAddMonoidHom ι.toAddMonoidHom := rfl

/-- Scaling `liftOrderAddMonoidHom ι (mk m s)` by `s` recovers `ι m`. -/
theorem nsmul_liftOrderAddMonoidHom_mk (ι : Γ →+o Λ) (m : Γ) (s : ℕ+) :
    s.val • liftOrderAddMonoidHom ι (mk m s) = ι m :=
  nsmul_liftAddMonoidHom_mk ι.toAddMonoidHom m s

/-- Characterization of `DivisibleHull.liftOrderAddMonoidHom ι` on a fraction `mk m s`: it is the
unique element of `Λ` whose `s`-multiple equals `ι m`. -/
theorem liftOrderAddMonoidHom_mk_eq_iff (ι : Γ →+o Λ) (m : Γ) (s : ℕ+) {y : Λ} :
    liftOrderAddMonoidHom ι (mk m s) = y ↔ s.val • y = ι m :=
  liftAddMonoidHom_mk_eq_iff ι.toAddMonoidHom m s

/-- `DivisibleHull.liftOrderAddMonoidHom ι` agrees with `ι` on the canonical image of `Γ`. -/
@[simp, grind =] theorem liftOrderAddMonoidHom_coe (ι : Γ →+o Λ) (m : Γ) :
    liftOrderAddMonoidHom ι m = ι m := liftAddMonoidHom_coe ι.toAddMonoidHom m

/-- Composing `DivisibleHull.liftOrderAddMonoidHom ι` with `coeOrderAddMonoidHom Γ` recovers `ι`. -/
@[simp, grind =] theorem liftOrderAddMonoidHom_comp_coe (ι : Γ →+o Λ) :
    (liftOrderAddMonoidHom ι).comp (coeOrderAddMonoidHom Γ) = ι := by
  ext m
  exact liftOrderAddMonoidHom_coe ι m

/-- Extending an injective ordered group homomorphism `ι : Γ →+o Λ` to `DivisibleHull Γ` preserves
injectivity. -/
theorem liftOrderAddMonoidHom_injective {ι : Γ →+o Λ} (hι : Function.Injective ι) :
    Function.Injective (liftOrderAddMonoidHom ι) := by
  intro x y hxy
  induction x with | mk m₁ s₁ =>
  induction y with | mk m₂ s₂ =>
  have h := congrArg ((s₁ * s₂).val • ·) hxy
  change (s₁ * s₂).val • liftAddMonoidHom ι.toAddMonoidHom (mk m₁ s₁) =
    (s₁ * s₂).val • liftAddMonoidHom ι.toAddMonoidHom (mk m₂ s₂) at h
  rw [mul_nsmul_liftAddMonoidHom_left, mul_nsmul_liftAddMonoidHom_right] at h
  exact mk_eq_mk_iff_smul_eq_smul.mpr (hι h)

/-- Uniqueness of the ordered group extension to `DivisibleHull Γ`. -/
theorem eq_liftOrderAddMonoidHom {ι : Γ →+o Λ} {g : DivisibleHull Γ →+o Λ}
    (hg : g.comp (coeOrderAddMonoidHom Γ) = ι) :
    g = liftOrderAddMonoidHom ι := by
  ext x
  induction x with | mk m s =>
  apply nsmul_right_injective s.ne_zero
  dsimp only
  have hmk : mk (s.val • m) s = (m : DivisibleHull Γ) := by
    simp [coe, mk_eq_mk_iff_smul_eq_smul]
  rw [← map_nsmul, nsmul_mk, hmk, nsmul_liftOrderAddMonoidHom_mk]
  exact DFunLike.congr_fun hg m

/-- Universal property of `DivisibleHull Γ`: every injective ordered group homomorphism `ι : Γ →+o
Λ` into an `ℕ`-divisible linearly ordered abelian group extends uniquely to an injective ordered
group homomorphism `DivisibleHull Γ →+o Λ`. -/
theorem existsUnique_orderAddMonoidHom (ι : Γ →+o Λ) (hι : Function.Injective ι) :
    ∃! g : DivisibleHull Γ →+o Λ,
      Function.Injective g ∧ g.comp (coeOrderAddMonoidHom Γ) = ι :=
  ⟨liftOrderAddMonoidHom ι,
    ⟨liftOrderAddMonoidHom_injective hι, liftOrderAddMonoidHom_comp_coe ι⟩,
    fun _ ⟨_, hg⟩ ↦ eq_liftOrderAddMonoidHom hg⟩

end LiftOrderAddMonoidHom

end DivisibleHull

/-! ### Convex subgroups: complete lattice, solidness, and normal quotients -/

namespace TauCeti.ConvexSubgroup

section PartialOrderLattice

variable {Γ : Type*} [Group Γ] [PartialOrder Γ]

/-- The convex subgroups of a partially ordered group form a complete lattice under inclusion,
with intersection as infimum and `TauCeti.ConvexSubgroup.closure` of the union as supremum. -/
instance instCompleteLattice : CompleteLattice (ConvexSubgroup Γ) where
  __ := (inferInstance : PartialOrder (ConvexSubgroup Γ))
  top := ⊤
  bot := ⊥
  le_top := OrderTop.le_top
  bot_le := OrderBot.bot_le
  sup H₁ H₂ := closure ((H₁ : Set Γ) ∪ (H₂ : Set Γ))
  le_sup_left H₁ H₂ := Set.subset_union_left.trans (subset_closure _)
  le_sup_right H₁ H₂ := Set.subset_union_right.trans (subset_closure _)
  sup_le _ _ _ h₁ h₂ := closure_le.mpr (Set.union_subset h₁ h₂)
  inf H₁ H₂ :=
    { toSubgroup := H₁.toSubgroup ⊓ H₂.toSubgroup
      ordConnected' := H₁.ordConnected.inter H₂.ordConnected }
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup S := closure (⋃ H ∈ S, (H : Set Γ))
  isLUB_sSup _ :=
    ⟨fun _ hH ↦ (Set.subset_biUnion_of_mem hH).trans (subset_closure _),
      fun _ hK ↦ closure_le.mpr (Set.iUnion₂_subset hK)⟩
  sInf S :=
    { toSubgroup := sInf (toSubgroup '' S)
      ordConnected' := ⟨fun _ ha _ hb _ hz => by
        rw [Subgroup.mem_carrier, Subgroup.mem_sInf] at ha hb ⊢
        rintro _ ⟨H, hH, rfl⟩
        exact H.ordConnected.out (ha H.toSubgroup ⟨H, hH, rfl⟩)
          (hb H.toSubgroup ⟨H, hH, rfl⟩) hz⟩ }
  isGLB_sInf _ :=
    ⟨fun H hH _ hx ↦ Subgroup.mem_sInf.mp hx H.toSubgroup ⟨H, hH, rfl⟩,
      fun _ hK _ hx ↦ Subgroup.mem_sInf.mpr fun _ ⟨H, hH, hEq⟩ ↦ hEq ▸ hK hH hx⟩

/-- Membership in the binary infimum of two convex subgroups is membership in both. -/
@[simp, grind =]
theorem mem_inf {H₁ H₂ : ConvexSubgroup Γ} {x : Γ} : x ∈ H₁ ⊓ H₂ ↔ x ∈ H₁ ∧ x ∈ H₂ := Iff.rfl

/-- Membership in the infimum `sInf S` of convex subgroups is membership in every member of `S`. -/
@[simp, grind =]
theorem mem_sInf {S : Set (ConvexSubgroup Γ)} {x : Γ} : x ∈ sInf S ↔ ∀ H ∈ S, x ∈ H := by
  change x ∈ sInf (toSubgroup '' S) ↔ _
  simp [Subgroup.mem_sInf]

/-- Membership in `sSup S` for a nonempty directed family `S` of convex subgroups of a partially
ordered group is membership in some member of `S`. -/
theorem mem_sSup_of_directedOn {S : Set (ConvexSubgroup Γ)} (hSne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) {x : Γ} :
    x ∈ sSup S ↔ ∃ H ∈ S, x ∈ H := by
  refine ⟨fun hx ↦ ?_, fun ⟨H, hHS, hxH⟩ ↦ le_sSup hHS hxH⟩
  let U : ConvexSubgroup Γ :=
    { toSubgroup :=
        { carrier := {y : Γ | ∃ H ∈ S, y ∈ H}
          one_mem' := let ⟨H₀, hH₀⟩ := hSne; ⟨H₀, hH₀, one_mem H₀⟩
          mul_mem' := fun ⟨H₁, hH₁, ha⟩ ⟨H₂, hH₂, hb⟩ ↦
            let ⟨H₃, hH₃, h₁₃, h₂₃⟩ := hS H₁ hH₁ H₂ hH₂
            ⟨H₃, hH₃, mul_mem (h₁₃ ha) (h₂₃ hb)⟩
          inv_mem' := fun ⟨H, hH, ha⟩ ↦ ⟨H, hH, inv_mem ha⟩ }
      ordConnected' := ⟨fun _ ⟨H₁, hH₁, ha⟩ _ ⟨H₂, hH₂, hb⟩ _ hz ↦
        let ⟨H₃, hH₃, h₁₃, h₂₃⟩ := hS H₁ hH₁ H₂ hH₂
        ⟨H₃, hH₃, H₃.ordConnected.out (h₁₃ ha) (h₂₃ hb) hz⟩⟩ }
  have hle : sSup S ≤ U := sSup_le fun H hH _ hy ↦ ⟨H, hH, hy⟩
  exact hle hx

end PartialOrderLattice

section LeftOrderedCharacterizations

variable {Γ : Type*} [Group Γ]

/-- In a left-ordered partial order on `Γ`, a subgroup `H` is order-connected if and only if `1 ≤
x ≤ c` with `c ∈ H` implies `x ∈ H`. -/
theorem ordConnected_coe_iff_one_le [PartialOrder Γ] [MulLeftMono Γ] {H : Subgroup Γ} :
    (H : Set Γ).OrdConnected ↔ ∀ ⦃c : Γ⦄, c ∈ H → ∀ ⦃x : Γ⦄, 1 ≤ x → x ≤ c → x ∈ H := by
  rw [Set.ordConnected_def]
  refine ⟨fun h c hc x h1x hxc ↦ h H.one_mem hc ⟨h1x, hxc⟩, fun h a ha b hb x hx ↦ ?_⟩
  have hmem : a⁻¹ * x ∈ H := h (H.mul_mem (H.inv_mem ha) hb)
    (by simpa using (mul_le_mul_iff_left a⁻¹).mpr hx.1) ((mul_le_mul_iff_left a⁻¹).mpr hx.2)
  simpa using H.mul_mem ha hmem

/-- Symmetric interval characterization: in a left-ordered partial order on `Γ`, a subgroup `H` is
order-connected if and only if `c⁻¹ ≤ x ≤ c` with `c ∈ H` implies `x ∈ H`. -/
theorem ordConnected_coe_iff_inv_le [PartialOrder Γ] [MulLeftMono Γ] {H : Subgroup Γ} :
    (H : Set Γ).OrdConnected ↔ ∀ ⦃c : Γ⦄, c ∈ H → ∀ ⦃x : Γ⦄, c⁻¹ ≤ x → x ≤ c → x ∈ H := by
  rw [ordConnected_coe_iff_one_le]
  refine ⟨fun h c hc x hcx hxc ↦ ?_, fun h c hc x h1x hxc ↦ ?_⟩
  · have hmem : c * x ∈ H := h (H.mul_mem hc hc)
      (by simpa using (mul_le_mul_iff_left c).mpr hcx) ((mul_le_mul_iff_left c).mpr hxc)
    simpa using H.mul_mem (H.inv_mem hc) hmem
  · exact h hc ((Left.inv_le_one_iff.mpr (h1x.trans hxc)).trans h1x) hxc

/-- Solidness characterization: in a left-ordered group `Γ`, a subgroup `H` is order-connected if
and only if `|x|ₘ ≤ |c|ₘ` with `c ∈ H` implies `x ∈ H`. -/
theorem ordConnected_coe_iff_mabs_le [LinearOrder Γ] [MulLeftMono Γ] {H : Subgroup Γ} :
    (H : Set Γ).OrdConnected ↔ ∀ ⦃c : Γ⦄, c ∈ H → ∀ ⦃x : Γ⦄, |x|ₘ ≤ |c|ₘ → x ∈ H := by
  refine ⟨fun hconn c hc x hx ↦ ?_, fun h ↦ ordConnected_coe_iff_one_le.mpr fun c hc x h1x hxc ↦ ?_⟩
  · let C : ConvexSubgroup Γ := ⟨H, hconn⟩
    exact C.mem_of_mabs_le_mabs hc hx
  · exact h hc ((mabs_of_one_le h1x).trans_le (hxc.trans (le_mabs_self c)))

/-- In a left-ordered linear order on `Γ`, membership in `sSup S` for a nonempty family `S` of
convex subgroups is membership in some member of `S`. -/
theorem mem_sSup_of_nonempty [LinearOrder Γ] [MulLeftMono Γ] {S : Set (ConvexSubgroup Γ)}
    (hS : S.Nonempty) {x : Γ} :
    x ∈ sSup S ↔ ∃ H ∈ S, x ∈ H :=
  mem_sSup_of_directedOn hS (fun H₁ _ H₂ _ ↦
    (ConvexSubgroup.le_total H₁ H₂).elim (fun h ↦ ⟨H₂, ‹_›, h, le_rfl⟩)
      fun h ↦ ⟨H₁, ‹_›, le_rfl, h⟩)

/-- Unconditional membership characterization for `sSup S` in a left-ordered linear order on `Γ`.
-/
theorem mem_sSup_iff [LinearOrder Γ] [MulLeftMono Γ] {S : Set (ConvexSubgroup Γ)} {x : Γ} :
    x ∈ sSup S ↔ x = 1 ∨ ∃ H ∈ S, x ∈ H := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [mem_sSup_of_nonempty hne]
    refine ⟨Or.inr, ?_⟩
    rintro (rfl | h)
    · obtain ⟨H, hH⟩ := hne
      exact ⟨H, hH, one_mem H⟩
    · exact h

end LeftOrderedCharacterizations

section BiOrderedNormalQuotient

variable {Γ : Type*} [Group Γ] [LinearOrder Γ] [MulLeftMono Γ] [MulRightMono Γ]

private theorem ordConnected_leftRel_fiber_biOrdered (N : ConvexSubgroup Γ) :
    ∀ q : Γ ⧸ N.toSubgroup,
      Set.OrdConnected (Quotient.mk (QuotientGroup.leftRel N.toSubgroup) ⁻¹' {q}) := by
  intro q
  constructor
  induction q using Quotient.inductionOn with | _ b =>
  intro x hx y hy z hz
  have hx' : x⁻¹ * b ∈ N := mem_toSubgroup.mp (QuotientGroup.eq.mp hx)
  have hy' : y⁻¹ * b ∈ N := mem_toSubgroup.mp (QuotientGroup.eq.mp hy)
  have hz' : z⁻¹ * b ∈ N := N.convex hy' hx'
    ((mul_le_mul_iff_right b).mpr (inv_le_inv_iff.mpr hz.2))
    ((mul_le_mul_iff_right b).mpr (inv_le_inv_iff.mpr hz.1))
  exact QuotientGroup.eq.mpr (mem_toSubgroup.mpr hz')

/-- Induced linear order on `Γ ⧸ N.toSubgroup` for a convex subgroup `N` of a noncommutative bi-
ordered group `Γ`. Intentionally defined as `@[instance_reducible] def` rather than a global
`instance` so it never diamonds with `TauCeti.ConvexSubgroup.quotientLinearOrder` on `CommGroup`.
-/
@[no_expose, instance_reducible]
noncomputable def normalQuotientLinearOrder (N : ConvexSubgroup Γ) :
    LinearOrder (Γ ⧸ N.toSubgroup) :=
  @Quotient.instLinearOrder Γ (QuotientGroup.leftRel N.toSubgroup) _
    (ordConnected_leftRel_fiber_biOrdered N) (fun _ _ ↦ Classical.dec _)

section LocalNormalQuotient

attribute [local instance] normalQuotientLinearOrder

/-- Unfolding `≤` on `Γ ⧸ N.toSubgroup` under `normalQuotientLinearOrder`: `[a] ≤ [b]` holds iff
`a ≤ b` or `a⁻¹ * b ∈ N`. -/
theorem normalQuotient_le_iff (N : ConvexSubgroup Γ) (a b : Γ) :
    ((a : Γ ⧸ N.toSubgroup) ≤ (b : Γ ⧸ N.toSubgroup)) ↔ a ≤ b ∨ a⁻¹ * b ∈ N := by
  rw [Quotient.mk_le_mk (H := ordConnected_leftRel_fiber_biOrdered N)]
  exact or_congr_right ((QuotientGroup.leftRel_apply).trans mem_toSubgroup)

/-- Left multiplication on `Γ ⧸ N.toSubgroup` is monotone for any normal convex subgroup `N` of a
bi-ordered group `Γ`. -/
theorem normalQuotientMulLeftMono (N : ConvexSubgroup Γ) [N.toSubgroup.Normal] :
    MulLeftMono (Γ ⧸ N.toSubgroup) where
  elim c a b hab := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    change ((c * a : Γ) : Γ ⧸ N.toSubgroup) ≤ (c * b : Γ)
    rw [normalQuotient_le_iff] at hab ⊢
    refine hab.imp (fun h ↦ (mul_le_mul_iff_left c).mpr h) fun h ↦ ?_
    have heq : (c * a)⁻¹ * (c * b) = a⁻¹ * b := by group
    rwa [heq]

/-- Right multiplication on `Γ ⧸ N.toSubgroup` is monotone for any normal convex subgroup `N` of a
bi-ordered group `Γ`. -/
theorem normalQuotientMulRightMono (N : ConvexSubgroup Γ) [hN : N.toSubgroup.Normal] :
    MulRightMono (Γ ⧸ N.toSubgroup) where
  elim c a b hab := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    change ((a * c : Γ) : Γ ⧸ N.toSubgroup) ≤ (b * c : Γ)
    rw [normalQuotient_le_iff] at hab ⊢
    refine hab.imp (fun h ↦ (mul_le_mul_iff_right c).mpr h) fun h ↦ ?_
    have heq : (a * c)⁻¹ * (b * c) = c⁻¹ * (a⁻¹ * b) * (c⁻¹)⁻¹ := by group
    rw [heq, ← mem_toSubgroup]
    exact hN.conj_mem (a⁻¹ * b) (mem_toSubgroup.mpr h) c⁻¹

/-- The quotient projection `Γ →* Γ ⧸ N.toSubgroup` is monotone under `normalQuotientLinearOrder`.
-/
theorem normalQuotientMk_monotone (N : ConvexSubgroup Γ) [N.toSubgroup.Normal] :
    Monotone (QuotientGroup.mk' N.toSubgroup) :=
  fun a b hab ↦ (normalQuotient_le_iff N a b).mpr (Or.inl hab)

/-- Any element `a ≤ 1` outside a normal convex subgroup `N` projects strictly below `1` in `Γ ⧸
N.toSubgroup`. -/
theorem quotientMk_lt_one_of_notMem' (N : ConvexSubgroup Γ) [N.toSubgroup.Normal] {a : Γ}
    (ha : a ≤ 1) (haN : a ∉ N) :
    (QuotientGroup.mk' N.toSubgroup a : Γ ⧸ N.toSubgroup) < 1 := by
  have hle : (QuotientGroup.mk' N.toSubgroup a : Γ ⧸ N.toSubgroup) ≤ 1 := by
    simpa using N.normalQuotientMk_monotone ha
  refine hle.lt_of_ne fun heq ↦ haN ?_
  exact mem_toSubgroup.mp ((QuotientGroup.eq_one_iff a).mp (by simpa using heq))

end LocalNormalQuotient

end BiOrderedNormalQuotient

end TauCeti.ConvexSubgroup

/-! ### Archimedean ordered groups and Hölder's commutativity and embedding theorems -/

/-- A preordered additive group `G` is **Archimedean** if for every `x : G` and every positive
element `0 < y`, some natural multiple `n • y` bounds `x` from above. -/
class IsArchimedeanAddGroup (G : Type*) [AddGroup G] [Preorder G] : Prop where
  /-- Every element is bounded above by a natural multiple of any positive element. -/
  arch : ∀ x {y : G}, 0 < y → ∃ n : ℕ, x ≤ n • y

/-- A preordered group `G` is **Archimedean** if for every `x : G` and every element `1 < y`, some
natural power `y ^ n` bounds `x` from above. -/
@[to_additive]
class IsArchimedeanGroup (G : Type*) [Group G] [Preorder G] : Prop where
  /-- Every element is bounded above by a natural power of any element strictly greater than `1`. -/
  arch : ∀ x {y : G}, 1 < y → ∃ n : ℕ, x ≤ y ^ n

/-- Unfolding characterization of `IsArchimedeanGroup`. -/
@[to_additive (attr := simp, grind =)
  /-- Unfolding characterization of `IsArchimedeanAddGroup`. -/]
theorem isArchimedeanGroup_iff {G : Type*} [Group G] [Preorder G] :
    IsArchimedeanGroup G ↔ ∀ x {y : G}, 1 < y → ∃ n : ℕ, x ≤ y ^ n :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- On a partially ordered additive commutative group, `IsArchimedeanAddGroup` coincides with
Mathlib's `Archimedean`. -/
theorem isArchimedeanAddGroup_iff_archimedean {G : Type*} [AddCommGroup G] [PartialOrder G] :
    IsArchimedeanAddGroup G ↔ Archimedean G :=
  ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

/-- On a partially ordered commutative group, `IsArchimedeanGroup` coincides with Mathlib's
`MulArchimedean`. -/
@[to_additive existing isArchimedeanAddGroup_iff_archimedean]
theorem isArchimedeanGroup_iff_mulArchimedean {G : Type*} [CommGroup G] [PartialOrder G] :
    IsArchimedeanGroup G ↔ MulArchimedean G :=
  ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

namespace IsArchimedeanGroup

/-- Every `MulArchimedean` partially ordered commutative group is an `IsArchimedeanGroup`. -/
@[to_additive _root_.IsArchimedeanAddGroup.of_archimedean
  /-- Every `Archimedean` partially ordered additive commutative group is an
  `IsArchimedeanAddGroup`. -/]
instance of_mulArchimedean {G : Type*} [CommGroup G] [PartialOrder G]
    [MulArchimedean G] : IsArchimedeanGroup G :=
  isArchimedeanGroup_iff_mulArchimedean.mpr inferInstance

end IsArchimedeanGroup

/-- The additive group of real numbers `ℝ` is an Archimedean ordered additive group. -/
instance instIsArchimedeanAddGroupReal : IsArchimedeanAddGroup ℝ := inferInstance

/-- `Multiplicative ℝ` is an Archimedean ordered group. -/
instance instIsArchimedeanGroupMultiplicativeReal : IsArchimedeanGroup (Multiplicative ℝ) :=
  inferInstance

/-- Negative witness: the lexicographically ordered group `ℤ ×ₗ ℤ` is not Archimedean. -/
theorem not_isArchimedeanAddGroup_lex_int : ¬ IsArchimedeanAddGroup (ℤ ×ₗ ℤ) := by
  intro h
  have hsmul : ∀ m : ℕ, m • (toLex ((0 : ℤ), (1 : ℤ))) = toLex (0, (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [succ_nsmul, ih]
      change toLex ((0 : ℤ) + 0, (k : ℤ) + 1) = toLex (0, ((k + 1 : ℕ) : ℤ))
      simp
  have hy : (0 : ℤ ×ₗ ℤ) < toLex (0, 1) := Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
  obtain ⟨n, hn⟩ := IsArchimedeanAddGroup.arch (toLex ((1 : ℤ), (0 : ℤ))) hy
  rw [hsmul n] at hn
  obtain hlt | ⟨h1, _⟩ := Prod.Lex.le_iff.mp hn
  · exact (by decide : ¬ (1 : ℤ) < 0) hlt
  · exact one_ne_zero h1

/-- Negative witness: `Multiplicative (ℤ ×ₗ ℤ)` is a nontrivial bi-ordered group that is not
Archimedean. -/
theorem not_isArchimedeanGroup_multiplicative_lex_int :
    ¬ IsArchimedeanGroup (Multiplicative (ℤ ×ₗ ℤ)) := fun h ↦
  not_isArchimedeanAddGroup_lex_int ⟨fun x {y} hy ↦ by
    obtain ⟨n, hn⟩ := @IsArchimedeanGroup.arch (Multiplicative (ℤ ×ₗ ℤ)) _ _ h
      (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) hy
    exact ⟨n, Multiplicative.ofAdd_le.mp ((ofAdd_nsmul n y).symm ▸ hn)⟩⟩

section NoncommConvexSimplicity

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

private def archimedeanBallBiOrdered {y : G} (hy : 1 ≤ y) : TauCeti.ConvexSubgroup G where
  toSubgroup :=
    { carrier := {x : G | ∃ n : ℕ, (y ^ n)⁻¹ ≤ x ∧ x ≤ y ^ n}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun {a b} ⟨m, hm1, hm2⟩ ⟨n, hn1, hn2⟩ ↦ by
        refine ⟨m + n, ?_, ?_⟩
        · have hinv : (y ^ (m + n))⁻¹ = (y ^ m)⁻¹ * (y ^ n)⁻¹ := by
            rw [congrArg (y ^ ·) (Nat.add_comm m n), pow_add, mul_inv_rev]
          rw [hinv]
          exact ((mul_le_mul_iff_right (y ^ n)⁻¹).mpr hm1).trans
            ((mul_le_mul_iff_left a).mpr hn1)
        · rw [pow_add]
          exact ((mul_le_mul_iff_right b).mpr hm2).trans ((mul_le_mul_iff_left (y ^ m)).mpr hn2)
      inv_mem' := fun {a} ⟨n, h1, h2⟩ ↦
        ⟨n, inv_le_inv_iff.mpr h2, (inv_le_inv_iff.mpr h1).trans_eq (inv_inv (y ^ n))⟩ }
  ordConnected' := ⟨fun _ ⟨m, hma, _⟩ _ ⟨n, _, hbn⟩ _ hx ↦
    ⟨max m n,
      (inv_le_inv_iff.mpr (pow_le_pow_right hy (le_max_left m n))).trans (hma.trans hx.1),
      (hx.2.trans hbn).trans (pow_le_pow_right hy (le_max_right m n))⟩⟩

private lemma mem_archimedeanBallBiOrdered {y : G} (hy : 1 ≤ y) {x : G} :
    x ∈ archimedeanBallBiOrdered hy ↔ ∃ n : ℕ, (y ^ n)⁻¹ ≤ x ∧ x ≤ y ^ n := Iff.rfl

/-- **Convex-Subgroup Simplicity Characterization.** A bi-ordered group `G` (not assumed
commutative) is Archimedean if and only if its only convex subgroups are `⊥` and `⊤`. -/
theorem isArchimedeanGroup_iff_forall_convexSubgroup_eq_bot_or_eq_top :
    IsArchimedeanGroup G ↔ ∀ H : TauCeti.ConvexSubgroup G, H = ⊥ ∨ H = ⊤ := by
  refine ⟨fun hG H ↦ ?_, fun h ↦ ⟨fun x {y} hy ↦ ?_⟩⟩
  · by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
      obtain ⟨y, hyH, -, hy1⟩ := Subgroup.not_le_iff_exists_one_lt.mp
        (TauCeti.ConvexSubgroup.toSubgroup_le.not.mpr (le_bot_iff.not.mpr hbot))
      rw [TauCeti.ConvexSubgroup.mem_toSubgroup] at hyH
      rcases le_total 1 x with hx | hx
      · obtain ⟨n, hn⟩ := hG.arch x hy1
        exact H.convex (one_mem H) (pow_mem hyH n) hx hn
      · obtain ⟨n, hn⟩ := hG.arch x⁻¹ hy1
        simpa using inv_mem (H.convex (one_mem H) (pow_mem hyH n) (Left.one_le_inv_iff.mpr hx) hn)
  · let B := archimedeanBallBiOrdered hy.le
    have hyB : y ∈ B :=
      (mem_archimedeanBallBiOrdered hy.le).mpr
        ⟨1, by simpa using (Left.inv_le_one_iff.mpr hy.le).trans hy.le, by simp⟩
    rcases h B with hbot | htop
    · exact absurd (TauCeti.ConvexSubgroup.mem_bot.mp (hbot ▸ hyB)) hy.ne'
    · have hxB : x ∈ B := htop ▸ TauCeti.ConvexSubgroup.mem_top
      obtain ⟨n, -, hle⟩ := (mem_archimedeanBallBiOrdered hy.le).mp hxB
      exact ⟨n, hle⟩

end NoncommConvexSimplicity

section HolderTheorem

@[to_additive]
private lemma exists_pow_le_and_lt_pow_succ_aux {G : Type*} [Group G] [LinearOrder G] {e g : G}
    (hg : 1 ≤ g) : ∀ n : ℕ, g < e ^ n → ∃ k : ℕ, e ^ k ≤ g ∧ g < e ^ (k + 1)
  | 0, h0 => False.elim ((not_lt_of_ge hg) (by simpa using h0))
  | n + 1, hn =>
    if hle : e ^ n ≤ g then ⟨n, hle, hn⟩
    else exists_pow_le_and_lt_pow_succ_aux hg n (not_le.mp hle)

@[to_additive]
private lemma exists_pow_le_and_lt_pow_succ {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    [IsArchimedeanGroup G] {e g : G} (he : 1 < e) (hg : 1 ≤ g) :
    ∃ k : ℕ, e ^ k ≤ g ∧ g < e ^ (k + 1) := by
  obtain ⟨m, hm⟩ := IsArchimedeanGroup.arch g he
  have hlt : g < e ^ (m + 1) :=
    hm.trans_lt (by simpa only [pow_succ, mul_one] using (mul_lt_mul_iff_left (e ^ m)).mpr he)
  exact exists_pow_le_and_lt_pow_succ_aux hg (m + 1) hlt

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

@[to_additive] private lemma exists_one_lt_and_sq_le_of_dense
    (hdense : ∀ u : G, 1 < u → ∃ x : G, 1 < x ∧ x < u) {u : G} (hu : 1 < u) :
    ∃ v : G, 1 < v ∧ v ^ 2 ≤ u := by
  obtain ⟨x, hx1, hxu⟩ := hdense u hu
  refine ⟨min x (x⁻¹ * u), lt_min hx1 (lt_inv_mul_iff_lt.mpr hxu), ?_⟩
  rw [sq]
  exact (((mul_le_mul_iff_right (min x (x⁻¹ * u))).mpr (min_le_left _ _)).trans
    ((mul_le_mul_iff_left x).mpr (min_le_right _ _))).trans_eq (mul_inv_cancel_left x u)

@[to_additive]
private lemma mul_le_mul_comm_of_one_lt [IsArchimedeanGroup G] {a b : G} (ha : 1 < a)
    (hb : 1 < b) : a * b ≤ b * a := by
  by_cases hdisc : ∃ e : G, 1 < e ∧ ∀ x : G, 1 < x → e ≤ x
  · obtain ⟨e, he, hmin⟩ := hdisc
    have hpow : ∀ g : G, 1 ≤ g → ∃ k : ℕ, g = e ^ k := fun g hg ↦ by
      obtain ⟨k, hle, hlt⟩ := exists_pow_le_and_lt_pow_succ he hg
      refine ⟨k, by_contra fun hne ↦ ?_⟩
      have h1 : 1 < (e ^ k)⁻¹ * g := lt_inv_mul_iff_lt.mpr (lt_of_le_of_ne hle (Ne.symm hne))
      have h2 : (e ^ k)⁻¹ * g < e := by
        simpa only [pow_succ, inv_mul_cancel_left] using (mul_lt_mul_iff_left (e ^ k)⁻¹).mpr hlt
      exact (not_le_of_gt h2) (hmin _ h1)
    obtain ⟨m, rfl⟩ := hpow a ha.le
    obtain ⟨n, rfl⟩ := hpow b hb.le
    rw [← pow_add, ← pow_add, Nat.add_comm]
  · have hdense : ∀ u : G, 1 < u → ∃ x : G, 1 < x ∧ x < u := fun u hu ↦ by
      by_contra! hmin
      exact hdisc ⟨u, hu, hmin⟩
    by_contra! hlt
    obtain ⟨v, hv1, hvu⟩ := exists_one_lt_and_sq_le_of_dense hdense (lt_inv_mul_iff_lt.mpr hlt)
    obtain ⟨w, hw1, hwv⟩ := exists_one_lt_and_sq_le_of_dense hdense hv1
    have hwu : w ^ 2 < (b * a)⁻¹ * (a * b) :=
      (hwv.trans_lt (by simpa only [sq, mul_one] using (mul_lt_mul_iff_left v).mpr hv1)).trans_le
        hvu
    obtain ⟨m, hma, ham⟩ := exists_pow_le_and_lt_pow_succ hw1 ha.le
    obtain ⟨n, hnb, hbn⟩ := exists_pow_le_and_lt_pow_succ hw1 hb.le
    have hab1 : a * b < w ^ n * w ^ m * w ^ 2 := by
      have hpow_eq : w ^ (m + 1) * w ^ (n + 1) = w ^ n * w ^ m * w ^ 2 := by
        simp only [← pow_add]
        exact congrArg (w ^ ·) (by omega)
      exact hpow_eq ▸ ((mul_le_mul_iff_right b).mpr ham.le).trans_lt
        ((mul_lt_mul_iff_left (w ^ (m + 1))).mpr hbn)
    have hab2 : w ^ n * w ^ m * w ^ 2 ≤ b * a * w ^ 2 :=
      (mul_le_mul_iff_right (w ^ 2)).mpr
        (((mul_le_mul_iff_right (w ^ m)).mpr hnb).trans ((mul_le_mul_iff_left b).mpr hma))
    have hab3 : b * a * w ^ 2 < a * b :=
      ((mul_lt_mul_iff_left (b * a)).mpr hwu).trans_eq (mul_inv_cancel_left (b * a) (a * b))
    exact lt_irrefl (a * b) (hab1.trans_le (hab2.trans hab3.le))

/-- **Hölder's Commutativity Theorem.** Every Archimedean bi-ordered group is commutative. -/
@[to_additive /-- **Hölder's Commutativity Theorem.** Every Archimedean bi-ordered additive group is
commutative. -/]
theorem IsArchimedeanGroup.mul_comm [IsArchimedeanGroup G] (a b : G) : a * b = b * a := by
  have hpos_pos : ∀ {x y : G}, 1 < x → 1 < y → Commute x y := fun hx hy ↦
    le_antisymm (mul_le_mul_comm_of_one_lt hx hy) (mul_le_mul_comm_of_one_lt hy hx)
  have hpos_any : ∀ {x : G}, 1 < x → ∀ y : G, Commute x y := fun hx y ↦ by
    rcases lt_trichotomy 1 y with hy | rfl | hy
    · exact hpos_pos hx hy
    · exact Commute.one_right _
    · exact Commute.inv_right_iff.mp (hpos_pos hx (Left.one_lt_inv_iff.mpr hy))
  rcases lt_trichotomy 1 a with ha | rfl | ha
  · exact hpos_any ha b
  · exact Commute.one_left b
  · exact Commute.inv_left_iff.mp (hpos_any (Left.one_lt_inv_iff.mpr ha) b)

variable (G) in
/-- Canonical `CommGroup` structure on an Archimedean bi-ordered group via Hölder's theorem. -/
@[to_additive /-- Canonical `AddCommGroup` structure on an Archimedean bi-ordered additive group via
Hölder's theorem. -/, instance_reducible]
def CommGroup.ofIsArchimedeanGroup [IsArchimedeanGroup G] : CommGroup G where
  toGroup := ‹Group G›
  mul_comm := IsArchimedeanGroup.mul_comm

end HolderTheorem

section HolderRealEmbedding

/-- **Hölder's Real Embedding Theorem** (additive form). Every Archimedean bi-ordered additive group
admits an injective ordered additive group homomorphism into `ℝ`. -/
theorem IsArchimedeanAddGroup.exists_orderAddMonoidHom_real_injective (G : Type*)
    [AddGroup G] [LinearOrder G] [AddLeftMono G] [AddRightMono G] [IsArchimedeanAddGroup G] :
    ∃ f : G →+o ℝ, Function.Injective f := by
  have hleft : ∀ a b : G, a ≤ b → ∀ c : G, c + a ≤ c + b :=
    fun _ _ hab c ↦ (add_le_add_iff_left c).mpr hab
  have hright : ∀ a b : G, a ≤ b → ∀ c : G, a + c ≤ b + c :=
    fun _ _ hab c ↦ (add_le_add_iff_right c).mpr hab
  let instComm : AddCommGroup G := AddCommGroup.ofIsArchimedeanAddGroup G
  let instOrd : @IsOrderedAddMonoid G instComm.toAddCommMonoid _ :=
    @IsOrderedAddMonoid.mk G instComm.toAddCommMonoid _ hright hleft
  let instArch : @Archimedean G instComm.toAddCommMonoid _ :=
    (@isArchimedeanAddGroup_iff_archimedean G instComm _).mp ‹_›
  exact @Archimedean.exists_orderAddMonoidHom_real_injective G instComm _ instOrd instArch

/-- **Hölder's Real Embedding Theorem** (multiplicative form). Every Archimedean bi-ordered group
admits an injective ordered group homomorphism into `Multiplicative ℝ`. -/
theorem IsArchimedeanGroup.exists_orderMonoidHom_real_injective (G : Type*)
    [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] [IsArchimedeanGroup G] :
    ∃ f : G →*o Multiplicative ℝ, Function.Injective f := by
  have hleft : ∀ a b : Additive G, a ≤ b → ∀ c : Additive G, c + a ≤ c + b :=
    fun a b hab c ↦ (mul_le_mul_iff_left (Additive.toMul c)).mpr hab
  have hright : ∀ a b : Additive G, a ≤ b → ∀ c : Additive G, a + c ≤ b + c :=
    fun a b hab c ↦ (mul_le_mul_iff_right (Additive.toMul c)).mpr hab
  let _ : AddLeftMono (Additive G) := ⟨fun c _ _ hab ↦ hleft _ _ hab c⟩
  let _ : AddRightMono (Additive G) := ⟨fun c _ _ hab ↦ hright _ _ hab c⟩
  let _ : IsArchimedeanAddGroup (Additive G) :=
    ⟨fun x {y} hy ↦ by
      have hy' : (1 : G) < Additive.toMul y := hy
      obtain ⟨n, hn⟩ := IsArchimedeanGroup.arch (Additive.toMul x) hy'
      exact ⟨n, Additive.toMul_le.mp ((toMul_nsmul n y).symm ▸ hn)⟩⟩
  obtain ⟨f, hf⟩ := IsArchimedeanAddGroup.exists_orderAddMonoidHom_real_injective (Additive G)
  refine ⟨{
    toFun := fun g ↦ Multiplicative.ofAdd (f (Additive.ofMul g))
    map_one' := congrArg Multiplicative.ofAdd (map_zero f)
    map_mul' := fun x y ↦
      congrArg Multiplicative.ofAdd (map_add f (Additive.ofMul x) (Additive.ofMul y))
    monotone' := fun _ _ hxy ↦ Multiplicative.ofAdd_le.mpr (f.monotone' hxy) }, ?_⟩
  exact Multiplicative.ofAdd.injective.comp (hf.comp Additive.ofMul.injective)

/-- Characterization of Archimedean bi-ordered additive groups by embeddability into `ℝ`. -/
theorem isArchimedeanAddGroup_iff_exists_orderAddMonoidHom_real_injective {G : Type*}
    [AddGroup G] [LinearOrder G] [AddLeftMono G] [AddRightMono G] :
    IsArchimedeanAddGroup G ↔ ∃ f : G →+o ℝ, Function.Injective f := by
  refine ⟨fun _ ↦ IsArchimedeanAddGroup.exists_orderAddMonoidHom_real_injective G, ?_⟩
  rintro ⟨f, hf⟩
  have hsm := f.strictMono_iff_injective.mpr hf
  refine ⟨fun x {y} hy ↦ ?_⟩
  have hfy : 0 < f y := by simpa only [map_zero] using hsm hy
  obtain ⟨n, hn⟩ := Archimedean.arch (f x) hfy
  exact ⟨n, hsm.le_iff_le.mp (by simpa only [map_nsmul] using hn)⟩

/-- Characterization of Archimedean bi-ordered groups by embeddability into `Multiplicative ℝ`. -/
theorem isArchimedeanGroup_iff_exists_orderMonoidHom_real_injective {G : Type*}
    [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] :
    IsArchimedeanGroup G ↔ ∃ f : G →*o Multiplicative ℝ, Function.Injective f := by
  refine ⟨fun _ ↦ IsArchimedeanGroup.exists_orderMonoidHom_real_injective G, ?_⟩
  rintro ⟨f, hf⟩
  have hsm := f.strictMono_iff_injective.mpr hf
  refine ⟨fun x {y} hy ↦ ?_⟩
  have hfy : 1 < f y := by simpa only [map_one] using hsm hy
  obtain ⟨n, hn⟩ := MulArchimedean.arch (f x) hfy
  exact ⟨n, hsm.le_iff_le.mp (by simpa only [map_pow] using hn)⟩

end HolderRealEmbedding
