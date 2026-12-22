module

public import PaperLib.Algebra.SkewBrace.Subbrace

/-!
# Opposite Skew Left Braces and Bi-Skew Braces

This module formalizes **opposite skew left braces** (Koch--Truman) and **bi-skew braces**
(Childs):

- For any skew left brace $(A, +, \cdot)$, the **opposite skew left brace**
  `SkewLeftBrace.Opposite A` replaces the additive operation $+$ with the opposite addition
  $a +_{\mathrm{op}} b = b + a$ while keeping the multiplicative group $(A, \cdot)$ unchanged.
  Its $\lambda$-map is $\lambda^{\mathrm{op}}_a(b) = a \cdot b - a = a + \lambda_a(b) - a$.
- Taking the opposite twice returns the original skew left brace via a canonical
  `SkewLeftBraceEquiv`.
- A subbrace $S$ of $A$ is a strong left ideal (respectively two-sided ideal) of `Opposite A` if
  and only if it is a strong left ideal (respectively two-sided ideal) of $A$.
- A **bi-skew brace** (`BiSkewBrace A`) is a skew left brace $(A, +, \cdot)$ whose swapped
  structure $(A, \cdot, +)$ is also a skew left brace, i.e., $a + (b \cdot c) = (a + b) \cdot
  a^{-1} \cdot (a + c)$ for all $a, b, c \in A$. Equivalently, `BiSkewBrace.Swap A` carries a
  canonical `BiSkewBrace` instance with addition given by $\cdot$ and multiplication given by $+$.

## Main declarations

- `SkewLeftBrace.Opposite`, `SkewLeftBrace.Opposite.equiv`, `SkewLeftBrace.Opposite.instAddGroup`,
  `SkewLeftBrace.Opposite.instGroup`, `SkewLeftBrace.Opposite.instSkewLeftBrace`,
  `SkewLeftBrace.Opposite.lambdaFun_eq`, `SkewLeftBrace.Opposite.oppositeOppositeEquiv`,
  `SkewLeftBrace.Opposite.subbraceEquiv`,
  `SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff`,
  `SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff`: opposite skew left braces and invariance of
  strong left ideals and ideals.
- `BiSkewBrace`, `BiSkewBrace.Swap`, `BiSkewBrace.Swap.equiv`,
  `BiSkewBrace.Swap.instSkewLeftBrace`, `BiSkewBrace.Swap.instBiSkewBrace`,
  `BiSkewBrace.Swap.swapSwapEquiv`, `TrivialSkewLeftBrace.instBiSkewBrace`: bi-skew braces and
  the operation-swap functor.
- `SkewLeftBrace.Opposite.exists_nontrivial_opposite_ne_self`,
  `BiSkewBrace.exists_nontrivial_nonabelian_biSkewBrace`: concrete nontrivial witnesses.

## References

* Alan Koch, Paul J. Truman, *Constructing skew bracoids via abelian maps, and solutions to the
  {Y}ang-{B}axter equation*, arXiv:2501.17624 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SkewLeftBrace

/-! ### 1. Opposite Skew Left Braces -/

/-- Type wrapper equipping a skew left brace $(A, +, \cdot)$ with its **opposite skew left brace**
structure $(A, +^{\mathrm{op}}, \cdot)$, where $a +^{\mathrm{op}} b = b + a$ and multiplication
$\cdot$ is unchanged. -/
structure Opposite (A : Type*) where
  /-- Wrap an element of $A$ into `SkewLeftBrace.Opposite A`. -/
  op ::
  /-- Unwrap an element of `SkewLeftBrace.Opposite A` back to $A$. -/
  unop : A

namespace Opposite

open PaperLib (SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

variable {A : Type*}

@[ext]
theorem ext {x y : Opposite A} (h : x.unop = y.unop) : x = y := by
  cases x; cases y; cases h; rfl

variable (A) in
/-- Equivalence between `SkewLeftBrace.Opposite A` and the underlying type $A$. -/
def equiv : Opposite A ≃ A := ⟨unop, op, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (A) in
/-- Definitional equality for `SkewLeftBrace.Opposite.equiv`. -/
theorem equiv_def : equiv A = ⟨unop, op, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : Opposite A) : equiv A x = x.unop := rfl

@[simp]
theorem equiv_symm_apply (a : A) : (equiv A).symm a = op a := rfl

@[simp]
theorem unop_op (a : A) : (op a).unop = a := rfl

@[simp]
theorem op_unop (x : Opposite A) : op x.unop = x := rfl

/-- Opposite additive group structure on `Opposite A`: `op a + op b = op (b + a)`. -/
instance instAddGroup [AddGroup A] : AddGroup (Opposite A) where
  zero := op 0
  add x y := op (y.unop + x.unop)
  neg x := op (-x.unop)
  sub x y := op (-y.unop + x.unop)
  nsmul n x := op (n • x.unop)
  zsmul n x := op (n • x.unop)
  add_assoc x y z := ext (add_assoc z.unop y.unop x.unop).symm
  zero_add x := ext (add_zero x.unop)
  add_zero x := ext (zero_add x.unop)
  neg_add_cancel x := ext (add_neg_cancel x.unop)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (zero_nsmul x.unop)
  nsmul_succ n x := ext (by
    change (n + 1) • x.unop = x.unop + n • x.unop
    exact succ_nsmul' x.unop n)
  zsmul_zero' x := ext (zero_zsmul x.unop)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℕ) : ℤ) • x.unop = x.unop + (n : ℤ) • x.unop
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul'])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n) • x.unop = -(((n.succ : ℕ) : ℤ) • x.unop)
    exact SubNegMonoid.zsmul_neg' n x.unop)

/-- Multiplicative group structure on `Opposite A`, identical to that of $A$. -/
instance instGroup [Group A] : Group (Opposite A) where
  one := op 1
  mul x y := op (x.unop * y.unop)
  inv x := op x.unop⁻¹
  mul_assoc x y z := ext (mul_assoc x.unop y.unop z.unop)
  one_mul x := ext (one_mul x.unop)
  mul_one x := ext (mul_one x.unop)
  inv_mul_cancel x := ext (inv_mul_cancel x.unop)

@[simp, grind =]
theorem unop_zero [AddGroup A] : (0 : Opposite A).unop = 0 := rfl

@[simp, grind =]
theorem unop_add [AddGroup A] (x y : Opposite A) : (x + y).unop = y.unop + x.unop := rfl

@[simp, grind =]
theorem unop_neg [AddGroup A] (x : Opposite A) : (-x).unop = -x.unop := rfl

@[simp, grind =]
theorem unop_sub [AddGroup A] (x y : Opposite A) : (x - y).unop = -y.unop + x.unop := rfl

@[simp, grind =]
theorem unop_one [Group A] : (1 : Opposite A).unop = 1 := rfl

@[simp, grind =]
theorem unop_mul [Group A] (x y : Opposite A) : (x * y).unop = x.unop * y.unop := rfl

@[simp, grind =]
theorem unop_inv [Group A] (x : Opposite A) : x⁻¹.unop = x.unop⁻¹ := rfl

/-- Koch--Truman theorem: for any skew left brace $(A, +, \cdot)$, the opposite structure
$(A, +^{\mathrm{op}}, \cdot)$ is again a skew left brace. -/
instance instSkewLeftBrace [SkewLeftBrace A] : SkewLeftBrace (Opposite A) where
  mul_add x y z := ext <| by
    change x.unop * (z.unop + y.unop) = x.unop * z.unop + (-x.unop + x.unop * y.unop)
    rw [SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc]

/-- The $\lambda$-map of the opposite skew left brace is the additive conjugate of the original
$\lambda$-map: $\lambda^{\mathrm{op}}_x(y) = x \cdot y - x = x + \lambda_x(y) - x$. -/
theorem lambdaFun_eq [SkewLeftBrace A] (x y : Opposite A) :
    (SkewLeftBrace.lambdaFun x y).unop = x.unop * y.unop - x.unop := by
  simp only [SkewLeftBrace.lambdaFun_apply, unop_add, unop_mul, unop_neg, sub_eq_add_neg]

/-- Conjugation form of the opposite $\lambda$-map:
$(\lambda^{\mathrm{op}}_x(y))^{\mathrm{unop}} = x^{\mathrm{unop}} +
\lambda_{x^{\mathrm{unop}}}(y^{\mathrm{unop}}) - x^{\mathrm{unop}}$. -/
theorem lambdaFun_eq_conj [SkewLeftBrace A] (x y : Opposite A) :
    (SkewLeftBrace.lambdaFun x y).unop =
      x.unop + SkewLeftBrace.lambdaFun x.unop y.unop - x.unop := by
  rw [lambdaFun_eq, SkewLeftBrace.lambdaFun_apply, add_neg_cancel_left]

variable (A) in
/-- Taking the opposite skew left brace twice recovers $A$ up to canonical skew left brace
isomorphism. -/
def oppositeOppositeEquiv [SkewLeftBrace A] : SkewLeftBraceEquiv (Opposite (Opposite A)) A where
  toFun x := x.unop.unop
  invFun a := op (op a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem oppositeOppositeEquiv_apply [SkewLeftBrace A] (x : Opposite (Opposite A)) :
    oppositeOppositeEquiv A x = x.unop.unop := rfl

@[simp, grind =]
theorem oppositeOppositeEquiv_symm_apply [SkewLeftBrace A] (a : A) :
    (oppositeOppositeEquiv A).symm a = op (op a) := rfl

/-- Order-preserving bijection between subbraces of $A$ and subbraces of `Opposite A`. -/
def subbraceEquiv [SkewLeftBrace A] : Subbrace A ≃ Subbrace (Opposite A) where
  toFun S :=
    { carrier := op '' (S : Set A)
      zero_mem' := ⟨0, S.zero_mem', rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨b + a, S.add_mem' hb ha, rfl⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨-a, S.neg_mem' ha, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, S.mul_mem' ha hb, rfl⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, S.inv_mem' ha, rfl⟩ }
  invFun T :=
    { carrier := unop '' (T : Set (Opposite A))
      zero_mem' := ⟨0, T.zero_mem', rfl⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨y + x, T.add_mem' hy hx, rfl⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, T.neg_mem' hx, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, T.mul_mem' hx hy, rfl⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, T.inv_mem' hx, rfl⟩ }
  left_inv S := by
    ext a
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact hb
    · intro ha; exact ⟨op a, ⟨a, ha, rfl⟩, rfl⟩
  right_inv T := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩; cases h; exact hy
    · intro hx; exact ⟨x.unop, ⟨x, hx, rfl⟩, rfl⟩

@[simp, grind =]
theorem mem_subbraceEquiv [SkewLeftBrace A] (S : Subbrace A) (x : Opposite A) :
    x ∈ subbraceEquiv S ↔ x.unop ∈ S := by
  change x ∈ op '' (S : Set A) ↔ x.unop ∈ S
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨x.unop, hx, rfl⟩

/-- A subbrace $S$ of $A$ is a strong left ideal of `Opposite A` if and only if it is a strong left
ideal of $A$. -/
theorem isStrongLeftIdeal_subbraceEquiv_iff [SkewLeftBrace A] (S : Subbrace A) :
    (subbraceEquiv S).IsStrongLeftIdeal ↔ S.IsStrongLeftIdeal := by
  have hnorm : (subbraceEquiv S).toAddSubgroup.Normal ↔ S.toAddSubgroup.Normal := by
    constructor
    · intro hN
      refine ⟨fun n hn g ↦ ?_⟩
      have h1 := hN.conj_mem (op n) ((mem_subbraceEquiv S (op n)).mpr hn) (op (-g))
      rw [Subbrace.mem_toAddSubgroup, mem_subbraceEquiv] at h1
      rw [Subbrace.mem_toAddSubgroup]
      simpa only [unop_add, unop_neg, unop_op, neg_neg, add_assoc] using h1
    · intro hN
      refine ⟨fun n hn g ↦ ?_⟩
      have h1 : -g.unop + n.unop + -(-g.unop) ∈ S.toAddSubgroup :=
        hN.conj_mem n.unop ((mem_subbraceEquiv S n).mp hn) (-g.unop)
      rw [Subbrace.mem_toAddSubgroup] at h1 ⊢
      rw [mem_subbraceEquiv]
      simpa only [unop_add, unop_neg, neg_neg, add_assoc] using h1
  rw [Subbrace.isStrongLeftIdeal_iff, Subbrace.isStrongLeftIdeal_iff]
  refine ⟨fun ⟨hL, hN⟩ ↦ ⟨?_, hnorm.mp hN⟩, fun ⟨hL, hN⟩ ↦ ⟨?_, hnorm.mpr hN⟩⟩
  · have hN' := hnorm.mp hN
    intro a x hx
    have h1 := hL (op a) (op x) ((mem_subbraceEquiv S (op x)).mpr hx)
    rw [mem_subbraceEquiv, lambdaFun_eq_conj, unop_op, unop_op] at h1
    have h2 : -a + (a + SkewLeftBrace.lambdaFun a x - a) + -(-a) ∈ S.toAddSubgroup :=
      hN'.conj_mem _ h1 (-a)
    rw [Subbrace.mem_toAddSubgroup] at h2
    simpa only [sub_eq_add_neg, neg_neg, add_assoc, neg_add_cancel_left, neg_add_cancel, add_zero]
      using h2
  · intro x y hy
    rw [mem_subbraceEquiv, lambdaFun_eq_conj]
    have h1 := hL x.unop y.unop ((mem_subbraceEquiv S y).mp hy)
    have h2 : x.unop + SkewLeftBrace.lambdaFun x.unop y.unop + -x.unop ∈ S.toAddSubgroup :=
      hN.conj_mem _ h1 x.unop
    rw [Subbrace.mem_toAddSubgroup] at h2
    simpa only [sub_eq_add_neg] using h2

/-- A subbrace $S$ of $A$ is a two-sided ideal of `Opposite A` if and only if it is a two-sided
ideal of $A$. -/
theorem isIdeal_subbraceEquiv_iff [SkewLeftBrace A] (S : Subbrace A) :
    (subbraceEquiv S).IsIdeal ↔ S.IsIdeal := by
  rw [Subbrace.isIdeal_iff, Subbrace.isIdeal_iff, isStrongLeftIdeal_subbraceEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun hN ↦ ⟨fun n hn g ↦ ?_⟩, fun hN ↦ ⟨fun n hn g ↦ ?_⟩⟩
  · have h1 := hN.conj_mem (op n) ((mem_subbraceEquiv S (op n)).mpr hn) (op g)
    simpa only [Subbrace.mem_toSubgroup, mem_subbraceEquiv, unop_mul, unop_inv, unop_op] using h1
  · have h1 := hN.conj_mem n.unop ((mem_subbraceEquiv S n).mp hn) g.unop
    simpa only [Subbrace.mem_toSubgroup, mem_subbraceEquiv, unop_mul, unop_inv] using h1

/-- If $A$ carries a `Nontrivial` instance, then so does `Opposite A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (Opposite A) :=
  (equiv A).symm.injective.nontrivial

/-- If $A$ carries a `Fintype` instance, then so does `Opposite A`. -/
instance instFintype [Fintype A] : Fintype (Opposite A) :=
  Fintype.ofEquiv A (equiv A).symm

/-- If $A$ is finite, then `Opposite A` is finite. -/
instance instFinite [Finite A] : Finite (Opposite A) :=
  Finite.of_equiv A (equiv A).symm

end Opposite

end SkewLeftBrace

/-! ### 2. Bi-Skew Braces -/

/-- A **bi-skew brace** (Childs) is a skew left brace $(A, +, \cdot)$ whose swapped structure
$(A, \cdot, +)$ is also a skew left brace: $a + (b \cdot c) = (a + b) \cdot a^{-1} \cdot (a + c)$
for all $a, b, c \in A$. -/
class BiSkewBrace (A : Type*) extends SkewLeftBrace A where
  /-- Dual skew left distributivity law $a + (b \cdot c) = (a + b) \cdot a^{-1} \cdot (a + c)$. -/
  add_mul : ∀ a b c : A, a + b * c = (a + b) * a⁻¹ * (a + c)

namespace BiSkewBrace

/-- Type wrapper swapping the additive and multiplicative operations of a bi-skew brace
$(A, +, \cdot)$ to obtain the dual bi-skew brace $(A, \cdot, +)$. -/
structure Swap (A : Type*) where
  /-- Wrap an element of $A$ into `BiSkewBrace.Swap A`. -/
  of ::
  /-- Unwrap an element of `BiSkewBrace.Swap A` back to $A$. -/
  val : A

namespace Swap

open PaperLib (SkewLeftBraceEquiv)

variable {A : Type*}

@[ext]
theorem ext {x y : Swap A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (A) in
/-- Equivalence between `BiSkewBrace.Swap A` and the underlying type $A$. -/
def equiv : Swap A ≃ A := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (A) in
/-- Definitional equality for `BiSkewBrace.Swap.equiv`. -/
theorem equiv_def : equiv A = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : Swap A) : equiv A x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply (a : A) : (equiv A).symm a = of a := rfl

@[simp]
theorem val_of (a : A) : (of a).val = a := rfl

@[simp]
theorem of_val (x : Swap A) : of x.val = x := rfl

/-- Additive group structure on `Swap A` given by the multiplicative group $(A, \cdot)$. -/
instance instAddGroup [Group A] : AddGroup (Swap A) where
  zero := of 1
  add x y := of (x.val * y.val)
  neg x := of x.val⁻¹
  sub x y := of (x.val * y.val⁻¹)
  nsmul n x := of (x.val ^ n)
  zsmul n x := of (x.val ^ n)
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val)
  add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val)
  nsmul_succ n x := ext (pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (by
    change x.val ^ ((n.succ : ℕ) : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n x := ext (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_natCast, zpow_negSucc])

/-- Multiplicative group structure on `Swap A` given by the additive group $(A, +)$. -/
instance instGroup [AddGroup A] : Group (Swap A) where
  one := of 0
  mul x y := of (x.val + y.val)
  inv x := of (-x.val)
  mul_assoc x y z := ext (add_assoc x.val y.val z.val)
  one_mul x := ext (zero_add x.val)
  mul_one x := ext (add_zero x.val)
  inv_mul_cancel x := ext (neg_add_cancel x.val)

@[simp, grind =]
theorem val_zero [Group A] : (0 : Swap A).val = 1 := rfl

@[simp, grind =]
theorem val_add [Group A] (x y : Swap A) : (x + y).val = x.val * y.val := rfl

@[simp, grind =]
theorem val_neg [Group A] (x : Swap A) : (-x).val = x.val⁻¹ := rfl

@[simp, grind =]
theorem val_sub [Group A] (x y : Swap A) : (x - y).val = x.val * y.val⁻¹ := rfl

@[simp, grind =]
theorem val_one [AddGroup A] : (1 : Swap A).val = 0 := rfl

@[simp, grind =]
theorem val_mul [AddGroup A] (x y : Swap A) : (x * y).val = x.val + y.val := rfl

@[simp, grind =]
theorem val_inv [AddGroup A] (x : Swap A) : x⁻¹.val = -x.val := rfl

/-- For any bi-skew brace $A$, swapping $+$ and $\cdot$ yields a skew left brace `Swap A`. -/
instance instSkewLeftBrace [BiSkewBrace A] : SkewLeftBrace (Swap A) where
  mul_add x y z := ext (BiSkewBrace.add_mul x.val y.val z.val)

/-- Swapping $+$ and $\cdot$ on a bi-skew brace yields another bi-skew brace `Swap A`. -/
instance instBiSkewBrace [BiSkewBrace A] : BiSkewBrace (Swap A) where
  add_mul x y z := ext (by
    change x.val * (y.val + z.val) = x.val * y.val + -x.val + x.val * z.val
    rw [SkewLeftBrace.mul_add, sub_eq_add_neg])

variable (A) in
/-- Swapping operations twice recovers $A$ up to canonical skew left brace isomorphism. -/
def swapSwapEquiv [BiSkewBrace A] : SkewLeftBraceEquiv (Swap (Swap A)) A where
  toFun x := x.val.val
  invFun a := of (of a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem swapSwapEquiv_apply [BiSkewBrace A] (x : Swap (Swap A)) :
    swapSwapEquiv A x = x.val.val := rfl

@[simp, grind =]
theorem swapSwapEquiv_symm_apply [BiSkewBrace A] (a : A) :
    (swapSwapEquiv A).symm a = of (of a) := rfl

/-- If $A$ carries a `Nontrivial` instance, then so does `Swap A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (Swap A) :=
  (equiv A).symm.injective.nontrivial

/-- If $A$ carries a `Fintype` instance, then so does `Swap A`. -/
instance instFintype [Fintype A] : Fintype (Swap A) :=
  Fintype.ofEquiv A (equiv A).symm

/-- If $A$ is finite, then `Swap A` is finite. -/
instance instFinite [Finite A] : Finite (Swap A) :=
  Finite.of_equiv A (equiv A).symm

end Swap

end BiSkewBrace

/-- Every trivial skew left brace is a bi-skew brace. -/
instance TrivialSkewLeftBrace.instBiSkewBrace {G : Type*} [AddGroup G] :
    BiSkewBrace (TrivialSkewLeftBrace G) where
  add_mul x y z := TrivialSkewLeftBrace.ext (by
    simp only [TrivialSkewLeftBrace.toAdd_add, TrivialSkewLeftBrace.toAdd_mul,
      TrivialSkewLeftBrace.toAdd_inv, add_assoc, neg_add_cancel_left])

/-! ### 3. Concrete Nontrivial Witnesses -/

section Witnesses

/-- There exists a non-abelian skew left brace whose opposite additive operation strictly differs
from its original additive operation (witnessed by `TrivialSkewLeftBrace (Additive (Equiv.Perm
(Fin 3)))`). -/
theorem SkewLeftBrace.Opposite.exists_nontrivial_opposite_ne_self :
    ∃ (A : Type) (_ : SkewLeftBrace A) (_ : Nontrivial A) (x y : A),
      (SkewLeftBrace.Opposite.op x + SkewLeftBrace.Opposite.op y).unop ≠ x + y := by
  refine ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (0 : Fin 3) 1)),
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (1 : Fin 3) 2)), ?_⟩
  intro h
  have h' : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 =
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 :=
    congrArg (fun z : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))) ↦
      Additive.toMul z.toAdd 0) h
  revert h'
  decide

/-- There exists a nontrivial non-abelian bi-skew brace (witnessed by the trivial skew left brace
on $S_3$). -/
theorem BiSkewBrace.exists_nontrivial_nonabelian_biSkewBrace :
    ∃ (A : Type) (_ : BiSkewBrace A) (_ : Nontrivial A) (x y : A), x + y ≠ y + x := by
  refine ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (0 : Fin 3) 1)),
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (1 : Fin 3) 2)), ?_⟩
  intro h
  have h' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 =
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 :=
    congrArg (fun z : TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))) ↦
      Additive.toMul z.toAdd 0) h
  revert h'
  decide

end Witnesses
