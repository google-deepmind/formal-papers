module

public import PaperLib.Algebra.SkewBrace.Simple

/-!
# Bi-Skew Brace Closure Properties, $\lambda$-Automorphisms, and the $\lambda$-Kernel Ideal

This module extends Childs's **bi-skew braces** (`BiSkewBrace` and `BiSkewBrace.Swap` from
`PaperLib.Algebra.SkewBrace.Opposite`) with subbrace lattice duality, structural closure
properties, the promotion of every $\lambda_a$ to a skew left brace automorphism of $A$, the skew
left brace homomorphism $\lambda : A \to \mathrm{Aut}(A, +)^{\mathrm{op}}$ into the almost trivial
automorphism brace, its kernel ideal $\ker(\lambda)$, and a finite non-abelian separation witness of
order $36$:

1. **Swapped cardinality and subbrace lattice order isomorphism**: `BiSkewBrace.Swap.natCard_eq`
   and `BiSkewBrace.Swap.subbraceOrderIso` between `SkewLeftBrace.Subbrace A` and
   `SkewLeftBrace.Subbrace (BiSkewBrace.Swap A)`.
2. **Closure properties of `BiSkewBrace`**: constructors from `IsTrivial` and `IsAlmostTrivial`,
   opposite trivial bi-skew braces, and inheritance by subbraces, ideals, surjective homomorphisms,
   quotients by ideals, and binary direct products.
3. **$\lambda$-automorphisms, $\lambda$-homomorphism, and $\ker(\lambda)$**: swapped $\lambda$-map
   identity $\gamma_{a^{-1}}(b) = \lambda_a(b)$, promotion of $\lambda_a$ to a skew left brace
   automorphism (`BiSkewBrace.lambdaBraceEquiv`), the identities
   $\lambda_{\lambda_a(b) \cdot a} = \lambda_{a \cdot b}$ and
   $\lambda_{a + b} = \lambda_{b \cdot a}$, the skew left brace homomorphism
   `BiSkewBrace.lambdaHom` into `SkewLeftBrace.AutAlmostTrivialBrace A`, its kernel ideal
   `BiSkewBrace.lambdaKer A`, containment $(A^{\mathrm{op}})^2 \le \ker(\lambda)$, and almost
   triviality of $A / \ker(\lambda)$.
4. **Finite nontrivial separation witness**: $\mathrm{Sym}(3)_{\mathrm{triv}} \times
   \mathrm{Sym}(3)_{\mathrm{triv}}^{\mathrm{op}}$ of order $36$ separating `BiSkewBrace` from both
   `SkewLeftBrace.IsTrivial` and `SkewLeftBrace.IsAlmostTrivial`.

## Main declarations

- `BiSkewBrace.Swap.instSubsingleton`, `BiSkewBrace.Swap.natCard_eq`,
  `BiSkewBrace.Swap.subbraceOrderIso`: cardinality and subbrace order isomorphism for
  `BiSkewBrace.Swap A`.
- `BiSkewBrace.ofIsTrivial`, `BiSkewBrace.ofIsAlmostTrivial`,
  `SkewLeftBrace.Opposite.instBiSkewBraceTrivial`, `SkewLeftBrace.Subbrace.instBiSkewBrace`,
  `SkewLeftBrace.Ideal.instBiSkewBrace`, `BiSkewBrace.ofSurjective`,
  `SkewLeftBrace.Ideal.instBiSkewBraceQuotient`, `Prod.instBiSkewBrace`: closure properties of
  `BiSkewBrace`.
- `BiSkewBrace.val_swap_lambdaFun`, `BiSkewBrace.val_swap_lambdaFun_inv`,
  `BiSkewBrace.lambdaFun_mul_right`, `BiSkewBrace.lambdaFun_inv`, `BiSkewBrace.lambdaBraceEquiv`,
  `BiSkewBrace.lambdaFun_lambdaFun_mul_self`, `BiSkewBrace.lambda_lambdaFun_mul_self`,
  `BiSkewBrace.lambdaFun_add_eq_lambdaFun_mul_swap`, `BiSkewBrace.lambda_add_eq_lambda_mul_swap`:
  swapped $\lambda$-map identity $\gamma_{a^{-1}}(b) = \lambda_a(b)$, $\lambda_a$ as a skew left
  brace automorphism, and braiding/sum-product identities.
- `SkewLeftBrace.AutAlmostTrivialBrace`, `SkewLeftBrace.isAlmostTrivial_autAlmostTrivialBrace`,
  `BiSkewBrace.lambdaHom`, `BiSkewBrace.lambdaKer`, `BiSkewBrace.mem_lambdaKer_iff`,
  `BiSkewBrace.mem_lambdaKer_iff_forall`, `BiSkewBrace.lambdaKer_eq_top_iff_isTrivial`,
  `BiSkewBrace.oppSquareIdeal_le_lambdaKer`, `BiSkewBrace.isAlmostTrivial_quotient_lambdaKer`:
  $\lambda$ as a skew left brace homomorphism into the almost trivial automorphism brace and
  properties of its kernel ideal $\ker(\lambda)$.
- `BiSkewBrace.exists_nontrivial_not_isTrivial_not_isAlmostTrivial`: finite nontrivial bi-skew brace
  of order $36$ separating `BiSkewBrace` from both `IsTrivial` and `IsAlmostTrivial`.

## References

* Marco Damele, Vicent Pérez Calabuig, *On a Cauchy theorem for finite skew braces*,
  arXiv:2602.22080 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Additional `BiSkewBrace.Swap` Properties and Subbrace Lattice Duality -/

namespace BiSkewBrace.Swap

section CarrierExtra

variable {A : Type*}

/-- If $A$ is a subsingleton, then `BiSkewBrace.Swap A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (Swap A) :=
  (equiv A).injective.subsingleton

variable (A) in
/-- `BiSkewBrace.Swap A` has the same `Nat.card` as $A$. -/
theorem natCard_eq : Nat.card (Swap A) = Nat.card A :=
  Nat.card_congr (equiv A)

end CarrierExtra

section SubbraceDuality

open PaperLib.SkewLeftBrace (Subbrace)

variable {A : Type*} [BiSkewBrace A]

/-- Order isomorphism between the subbrace lattices of a bi-skew brace $A$ and its operation-swapped
bi-skew brace `BiSkewBrace.Swap A`. -/
def subbraceOrderIso : Subbrace A ≃o Subbrace (Swap A) where
  toFun S :=
    { carrier := {x : Swap A | x.val ∈ S}
      zero_mem' := one_mem S
      add_mem' := fun hx hy ↦ S.mul_mem' hx hy
      neg_mem' := fun hx ↦ S.inv_mem' hx
      mul_mem' := fun hx hy ↦ S.add_mem' hx hy
      inv_mem' := fun hx ↦ S.neg_mem' hx }
  invFun T :=
    { carrier := {a : A | Swap.of a ∈ T}
      zero_mem' := one_mem T
      add_mem' := fun ha hb ↦ T.mul_mem' ha hb
      neg_mem' := fun ha ↦ T.inv_mem' ha
      mul_mem' := fun ha hb ↦ T.add_mem' ha hb
      inv_mem' := fun ha ↦ T.neg_mem' ha }
  left_inv _ := Subbrace.ext fun _ ↦ Iff.rfl
  right_inv _ := Subbrace.ext fun x ↦ by cases x; exact Iff.rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h (Swap.of a) ha, fun h _ hx ↦ h hx⟩

/-- Membership in `BiSkewBrace.Swap.subbraceOrderIso S` corresponds to membership in $S$. -/
@[simp, grind =]
theorem mem_subbraceOrderIso_iff {S : Subbrace A} {a : A} :
    Swap.of a ∈ subbraceOrderIso S ↔ a ∈ S :=
  Iff.rfl

/-- Membership in `BiSkewBrace.Swap.subbraceOrderIso.symm T` corresponds to membership in $T$. -/
@[simp, grind =]
theorem mem_subbraceOrderIso_symm_iff {T : Subbrace (Swap A)} {a : A} :
    a ∈ subbraceOrderIso.symm T ↔ Swap.of a ∈ T :=
  Iff.rfl

end SubbraceDuality

end BiSkewBrace.Swap

/-! ### 2. Closure Properties of `BiSkewBrace` -/

section Closure

/-- Every trivial skew left brace structure extends canonically to a `BiSkewBrace` structure with
the same underlying `SkewLeftBrace` instance. -/
@[instance_reducible]
def BiSkewBrace.ofIsTrivial {A : Type*} [SkewLeftBrace A] (h : SkewLeftBrace.IsTrivial A) :
    BiSkewBrace A where
  toSkewLeftBrace := inferInstance
  add_mul a b c := by
    rw [SkewLeftBrace.isTrivial_iff] at h
    have hinv : a⁻¹ + a = 0 := by
      rw [← h a⁻¹ a, inv_mul_cancel, SkewLeftBrace.one_eq_zero]
    rw [h b c, h (a + b) a⁻¹, h (a + b + a⁻¹) (a + c)]
    calc
      a + (b + c) = a + b + 0 + c := by simp only [add_zero, add_assoc]
      _ = a + b + (a⁻¹ + a) + c := by rw [hinv]
      _ = a + b + a⁻¹ + (a + c) := by simp only [add_assoc]

/-- Every almost trivial skew left brace structure extends canonically to a `BiSkewBrace` structure
with the same underlying `SkewLeftBrace` instance. -/
@[instance_reducible]
def BiSkewBrace.ofIsAlmostTrivial {A : Type*} [SkewLeftBrace A]
    (h : SkewLeftBrace.IsAlmostTrivial A) : BiSkewBrace A where
  toSkewLeftBrace := inferInstance
  add_mul a b c := by
    rw [SkewLeftBrace.isAlmostTrivial_iff] at h
    have hinv : a⁻¹ + a = 0 := by
      rw [← h a a⁻¹, mul_inv_cancel, SkewLeftBrace.one_eq_zero]
    rw [h b c, h ((a + b) * a⁻¹) (a + c), h (a + b) a⁻¹]
    calc
      a + (c + b) = a + c + (0 + b) := by simp only [zero_add, add_assoc]
      _ = a + c + ((a⁻¹ + a) + b) := by rw [hinv]
      _ = a + c + (a⁻¹ + (a + b)) := by simp only [add_assoc]

/-- The opposite of any trivial skew left brace is a bi-skew brace. -/
instance SkewLeftBrace.Opposite.instBiSkewBraceTrivial {G : Type*} [AddGroup G] :
    BiSkewBrace (SkewLeftBrace.Opposite (TrivialSkewLeftBrace G)) :=
  BiSkewBrace.ofIsAlmostTrivial
    (SkewLeftBrace.isTrivial_iff_isAlmostTrivial_opposite.mp TrivialSkewLeftBrace.isTrivial)

/-- Every subbrace of a bi-skew brace is a bi-skew brace. -/
instance SkewLeftBrace.Subbrace.instBiSkewBrace {A : Type*} [BiSkewBrace A]
    (S : PaperLib.SkewLeftBrace.Subbrace A) : BiSkewBrace S where
  toSkewLeftBrace := inferInstance
  add_mul a b c := Subtype.ext (BiSkewBrace.add_mul a.val b.val c.val)

/-- Every ideal of a bi-skew brace is a bi-skew brace on its underlying subtype. -/
instance SkewLeftBrace.Ideal.instBiSkewBrace {A : Type*} [BiSkewBrace A]
    (I : PaperLib.SkewLeftBrace.Ideal A) : BiSkewBrace I where
  toSkewLeftBrace := inferInstance
  add_mul a b c := Subtype.ext (BiSkewBrace.add_mul a.val b.val c.val)

/-- Surjective skew left brace homomorphisms transport `BiSkewBrace` along the target's existing
`SkewLeftBrace` structure. -/
@[instance_reducible]
def BiSkewBrace.ofSurjective {A B : Type*} [BiSkewBrace A] [SkewLeftBrace B]
    (f : PaperLib.SkewLeftBraceHom A B) (hf : Function.Surjective f) : BiSkewBrace B where
  toSkewLeftBrace := inferInstance
  add_mul x y z := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨c, rfl⟩ := hf z
    rw [← f.map_mul, ← f.map_add, BiSkewBrace.add_mul, f.map_mul, f.map_mul, f.map_add, f.map_inv,
      f.map_add]

/-- Every quotient of a bi-skew brace by an ideal is a bi-skew brace. -/
instance SkewLeftBrace.Ideal.instBiSkewBraceQuotient {A : Type*} [BiSkewBrace A]
    (I : PaperLib.SkewLeftBrace.Ideal A) : BiSkewBrace (A ⧸ I.toAddSubgroup) :=
  BiSkewBrace.ofSurjective (PaperLib.SkewLeftBrace.Ideal.Quotient.mk I)
    (PaperLib.SkewLeftBrace.Ideal.Quotient.mk_surjective I)

/-- Binary direct products of bi-skew braces are bi-skew braces. -/
instance Prod.instBiSkewBrace {A B : Type*} [BiSkewBrace A] [BiSkewBrace B] :
    BiSkewBrace (A × B) where
  toSkewLeftBrace := inferInstance
  add_mul x y z := Prod.ext (BiSkewBrace.add_mul x.1 y.1 z.1) (BiSkewBrace.add_mul x.2 y.2 z.2)

end Closure

/-! ### 3. $\lambda$-Automorphisms, $\lambda$-Homomorphism, and $\ker(\lambda)$ -/

/-- The **almost trivial automorphism skew left brace** associated to a skew left brace $A$,
realized as the opposite of the trivial skew left brace on `Additive (Multiplicative (AddAut A))`,
so that multiplication is composition $\varphi \circ \psi$ and addition is reversed composition
$\psi \circ \varphi$. -/
abbrev SkewLeftBrace.AutAlmostTrivialBrace (A : Type*) [SkewLeftBrace A] :=
  SkewLeftBrace.Opposite (TrivialSkewLeftBrace (Additive (Multiplicative (AddAut A))))

/-- `SkewLeftBrace.AutAlmostTrivialBrace A` is an almost trivial skew left brace. -/
theorem SkewLeftBrace.isAlmostTrivial_autAlmostTrivialBrace (A : Type*) [SkewLeftBrace A] :
    SkewLeftBrace.IsAlmostTrivial (SkewLeftBrace.AutAlmostTrivialBrace A) :=
  SkewLeftBrace.isTrivial_iff_isAlmostTrivial_opposite.mp TrivialSkewLeftBrace.isTrivial

namespace BiSkewBrace

open SkewLeftBrace
open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

section LambdaAutomorphisms

variable {A : Type*} [BiSkewBrace A]

/-- In `BiSkewBrace.Swap A`, the $\lambda$-map $\gamma_x(b)$ evaluates in $A$ to
$\gamma_x(b) = x^{-1} \cdot (x + b)$. -/
theorem val_swap_lambdaFun (x b : A) :
    (lambdaFun (Swap.of x) (Swap.of b)).val = x⁻¹ * (x + b) := by
  rw [lambdaFun_apply, Swap.val_add, Swap.val_neg, Swap.val_mul, Swap.val_of, Swap.val_of]

/-- Evaluating the swapped $\lambda$-map $\gamma$ at $a^{-1}$ recovers $\lambda_a$:
$\gamma_{a^{-1}}(b) = a \cdot (a^{-1} + b) = \lambda_a(b)$. -/
theorem val_swap_lambdaFun_inv (a b : A) :
    (lambdaFun (Swap.of a⁻¹) (Swap.of b)).val = lambdaFun a b := by
  rw [val_swap_lambdaFun, inv_inv, SkewLeftBrace.mul_add, mul_inv_cancel, one_eq_zero, zero_sub,
    ← lambdaFun_apply]

/-- In a bi-skew brace $A$, each $\lambda_a$ preserves multiplication:
$\lambda_a(b \cdot c) = \lambda_a(b) \cdot \lambda_a(c)$. -/
@[grind =]
theorem lambdaFun_mul_right (a b c : A) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun a c := by
  rw [← val_swap_lambdaFun_inv a (b * c), ← val_swap_lambdaFun_inv a b,
    ← val_swap_lambdaFun_inv a c]
  have hbc : Swap.of (b * c) = Swap.of b + Swap.of c := rfl
  rw [hbc, lambdaFun_add, Swap.val_add]

/-- In a bi-skew brace $A$, each $\lambda_a$ preserves multiplicative inverses:
$\lambda_a(b^{-1}) = (\lambda_a(b))^{-1}$. -/
@[grind =]
theorem lambdaFun_inv (a b : A) :
    lambdaFun a b⁻¹ = (lambdaFun a b)⁻¹ := by
  rw [← val_swap_lambdaFun_inv a b⁻¹, ← val_swap_lambdaFun_inv a b]
  have hb : Swap.of b⁻¹ = -Swap.of b := rfl
  rw [hb, lambdaFun_neg, Swap.val_neg]

/-- In a bi-skew brace $A$, each $\lambda_a$ ($a \in A$) is a skew left brace automorphism of
$A$, with inverse $\lambda_{a^{-1}}$. -/
def lambdaBraceEquiv (a : A) : SkewLeftBraceEquiv A A where
  toAddEquiv := lambdaAddAut a
  map_mul' := lambdaFun_mul_right a

/-- Definitional equality for `BiSkewBrace.lambdaBraceEquiv`. -/
theorem lambdaBraceEquiv_def (a : A) :
    lambdaBraceEquiv a =
      { toAddEquiv := lambdaAddAut a
        map_mul' := lambdaFun_mul_right a } := rfl

/-- Applying `BiSkewBrace.lambdaBraceEquiv a` evaluates `SkewLeftBrace.lambdaFun a`. -/
@[simp, grind =]
theorem lambdaBraceEquiv_apply (a b : A) :
    lambdaBraceEquiv a b = lambdaFun a b := rfl

/-- Applying `(BiSkewBrace.lambdaBraceEquiv a).symm` evaluates `SkewLeftBrace.lambdaFun a⁻¹`. -/
@[simp, grind =]
theorem lambdaBraceEquiv_symm_apply (a b : A) :
    (lambdaBraceEquiv a).symm b = lambdaFun a⁻¹ b := rfl

/-- Pointwise $\lambda$-braiding identity in a bi-skew brace:
$\lambda_{\lambda_a(b) \cdot a}(c) = \lambda_{a \cdot b}(c)$ for all $a, b, c \in A$. -/
theorem lambdaFun_lambdaFun_mul_self (a b c : A) :
    lambdaFun (lambdaFun a b * a) c = lambdaFun (a * b) c := by
  have hrho : lambdaFun (rhoFun b a) c = lambdaFun a c :=
    mul_left_cancel
      ((SkewLeftBrace.lambdaFun_mul_right a b c).symm.trans (lambdaFun_mul_right a b c))
  calc
    lambdaFun (lambdaFun a b * a) c
      = lambdaFun (lambdaFun a b) (lambdaFun a c) := lambdaFun_mul _ _ _
    _ = lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) := by rw [hrho]
    _ = lambdaFun (lambdaFun a b * rhoFun b a) c := (lambdaFun_mul _ _ _).symm
    _ = lambdaFun (a * b) c := by rw [lambdaFun_mul_rhoFun]

/-- Bundled $\lambda$-braiding identity in a bi-skew brace:
$\lambda(\lambda_a(b) \cdot a) = \lambda(a \cdot b)$ for all $a, b \in A$. -/
theorem lambda_lambdaFun_mul_self (a b : A) :
    lambda (lambdaFun a b * a) = lambda (a * b) := by
  apply Multiplicative.toAdd.injective
  ext c
  rw [lambda_apply, lambda_apply, ← lambdaFun_apply, ← lambdaFun_apply]
  exact lambdaFun_lambdaFun_mul_self a b c

/-- Pointwise sum-to-reversed-product identity for $\lambda$ in a bi-skew brace:
$\lambda_{a + b}(c) = \lambda_{b \cdot a}(c)$ for all $a, b, c \in A$. -/
theorem lambdaFun_add_eq_lambdaFun_mul_swap (a b c : A) :
    lambdaFun (a + b) c = lambdaFun (b * a) c := by
  have h := lambdaFun_lambdaFun_mul_self a (lambdaFun a⁻¹ b) c
  rw [lambdaFun_self_inv, ← add_eq_mul_lambdaFun_inv] at h
  exact h.symm

/-- Bundled sum-to-reversed-product identity for $\lambda$ in a bi-skew brace:
$\lambda(a + b) = \lambda(b \cdot a)$ for all $a, b \in A$. -/
theorem lambda_add_eq_lambda_mul_swap (a b : A) :
    lambda (a + b) = lambda (b * a) := by
  apply Multiplicative.toAdd.injective
  ext c
  rw [lambda_apply, lambda_apply, ← lambdaFun_apply, ← lambdaFun_apply]
  exact lambdaFun_add_eq_lambdaFun_mul_swap a b c

/-- For a bi-skew brace $A$, the $\lambda$-map promoted to a skew left brace homomorphism
$A \to \mathrm{AutAlmostTrivialBrace}(A)$, since $\lambda(a \cdot b) = \lambda(a) \circ \lambda(b)$
and $\lambda(a + b) = \lambda(b \cdot a) = \lambda(b) \circ \lambda(a)$. -/
def lambdaHom : SkewLeftBraceHom A (AutAlmostTrivialBrace A) where
  toFun a := Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul (lambda a)))
  map_zero' := by
    apply Opposite.ext
    apply TrivialSkewLeftBrace.ext
    rw [← one_eq_zero, map_one, Opposite.unop_zero, TrivialSkewLeftBrace.toAdd_zero]
    rfl
  map_add' a b := by
    apply Opposite.ext
    apply TrivialSkewLeftBrace.ext
    rw [lambda_add_eq_lambda_mul_swap, map_mul, Opposite.unop_add, Opposite.unop_op,
      Opposite.unop_op, TrivialSkewLeftBrace.toAdd_add]
    rfl
  map_one' := by
    apply Opposite.ext
    apply TrivialSkewLeftBrace.ext
    rw [map_one, Opposite.unop_one, TrivialSkewLeftBrace.toAdd_one]
    rfl
  map_mul' a b := by
    apply Opposite.ext
    apply TrivialSkewLeftBrace.ext
    rw [map_mul, Opposite.unop_mul, Opposite.unop_op, Opposite.unop_op,
      TrivialSkewLeftBrace.toAdd_mul]
    rfl

/-- Definitional equality for `BiSkewBrace.lambdaHom`. -/
theorem lambdaHom_def :
    lambdaHom (A := A) =
      { toFun := fun a ↦ Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul (lambda a)))
        map_zero' := lambdaHom.map_zero'
        map_add' := lambdaHom.map_add'
        map_one' := lambdaHom.map_one'
        map_mul' := lambdaHom.map_mul' } := rfl

/-- Extracting the underlying `Additive (Multiplicative (AddAut A))` element of
`BiSkewBrace.lambdaHom a` yields `Additive.ofMul (lambda a)`. -/
@[simp, grind =]
theorem toAdd_unop_lambdaHom_apply (a : A) :
    (lambdaHom a).unop.toAdd = Additive.ofMul (lambda a) := rfl

variable (A) in
/-- The **$\lambda$-kernel ideal** $\ker(\lambda) = \{a \in A \mid \lambda_a = \mathrm{id}_A\}$ of a
bi-skew brace $A$, defined as the kernel ideal of `BiSkewBrace.lambdaHom`. -/
def lambdaKer : Ideal A :=
  (lambdaHom (A := A)).ker

variable (A) in
/-- Definitional equality for `BiSkewBrace.lambdaKer`. -/
theorem lambdaKer_def :
    lambdaKer A = (lambdaHom (A := A)).ker := rfl

/-- An element $a \in A$ belongs to `BiSkewBrace.lambdaKer A` if and only if $\lambda(a) = 1$. -/
@[simp, grind =]
theorem mem_lambdaKer_iff {a : A} :
    a ∈ lambdaKer A ↔ lambda a = 1 := by
  rw [lambdaKer_def, SkewLeftBraceHom.mem_ker]
  constructor
  · intro h
    have h1 : (lambdaHom a).unop.toAdd = (0 : AutAlmostTrivialBrace A).unop.toAdd :=
      congrArg (fun x : AutAlmostTrivialBrace A ↦ x.unop.toAdd) h
    rw [toAdd_unop_lambdaHom_apply, Opposite.unop_zero, TrivialSkewLeftBrace.toAdd_zero] at h1
    exact Additive.ofMul.injective h1
  · intro h
    apply Opposite.ext
    apply TrivialSkewLeftBrace.ext
    rw [toAdd_unop_lambdaHom_apply, h, Opposite.unop_zero, TrivialSkewLeftBrace.toAdd_zero]
    rfl

/-- Pointwise membership characterization of `BiSkewBrace.lambdaKer A`: $a \in \ker(\lambda)$ if and
only if $\lambda_a(b) = b$ for all $b \in A$. -/
theorem mem_lambdaKer_iff_forall {a : A} :
    a ∈ lambdaKer A ↔ ∀ b : A, lambdaFun a b = b := by
  rw [mem_lambdaKer_iff]
  constructor
  · intro h b
    have hb : (lambda a).toAdd b = (1 : Multiplicative (AddAut A)).toAdd b :=
      congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd b) h
    rw [lambda_apply, ← lambdaFun_apply] at hb
    exact hb
  · intro h
    apply Multiplicative.toAdd.injective
    ext b
    rw [lambda_apply, ← lambdaFun_apply, h b]
    rfl

/-- The $\lambda$-kernel ideal of a bi-skew brace $A$ equals $\top$ if and only if $A$ is trivial.
-/
theorem lambdaKer_eq_top_iff_isTrivial :
    lambdaKer A = ⊤ ↔ IsTrivial A := by
  rw [isTrivial_iff_lambda_eq_one]
  exact ⟨fun h a ↦ mem_lambdaKer_iff.mp (h ▸ Ideal.mem_top a),
    fun h ↦ Ideal.ext fun a ↦ ⟨fun _ ↦ Ideal.mem_top a, fun _ ↦ mem_lambdaKer_iff.mpr (h a)⟩⟩

/-- In a bi-skew brace $A$, the opposite square ideal $(A^{\mathrm{op}})^2$ is contained in
$\ker(\lambda)$. -/
theorem oppSquareIdeal_le_lambdaKer :
    oppSquareIdeal A ≤ lambdaKer A := by
  change (oppSquareIdeal A).toAddSubgroup ≤ (lambdaKer A).toAddSubgroup
  rw [toAddSubgroup_oppSquareIdeal, starOppSubgroup_le_iff]
  intro a _ b _
  rw [Ideal.mem_toAddSubgroup, lambdaKer_def, SkewLeftBraceHom.mem_ker,
    _root_.SkewLeftBraceHom.map_starOpp]
  exact isAlmostTrivial_iff_starOpp_eq_zero.mp (isAlmostTrivial_autAlmostTrivialBrace A) _ _

/-- For any bi-skew brace $A$, the quotient skew left brace $A / \ker(\lambda)$ is almost trivial.
-/
theorem isAlmostTrivial_quotient_lambdaKer :
    IsAlmostTrivial (A ⧸ (lambdaKer A).toAddSubgroup) :=
  isAlmostTrivial_quotient_iff_oppSquareIdeal_le.mpr oppSquareIdeal_le_lambdaKer

end LambdaAutomorphisms

/-! ### 4. Finite Nontrivial Separation Witness -/

section Witnesses

/-- **Separation witness (`BiSkewBrace` vs. `IsTrivial` and `IsAlmostTrivial`)**: there exists a
finite nontrivial bi-skew brace (namely $\mathrm{Sym}(3)_{\mathrm{triv}} \times
\mathrm{Sym}(3)_{\mathrm{triv}}^{\mathrm{op}}$, of order $36$) that is neither trivial nor almost
trivial. -/
theorem exists_nontrivial_not_isTrivial_not_isAlmostTrivial :
    ∃ (A : Type) (_ : BiSkewBrace A) (_ : Finite A),
      Nontrivial A ∧ ¬ IsTrivial A ∧ ¬ IsAlmostTrivial A := by
  let T₁ := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  let T₂ := Opposite (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))))
  refine ⟨T₁ × T₂, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro htriv
    rw [isTrivial_iff] at htriv
    let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let x : T₂ := Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1))
    let y : T₂ := Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2))
    have hxy : (x * y).unop.toAdd = (x + y).unop.toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.2.unop.toAdd) (htriv (0, x) (0, y))
    have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective hxy)
    revert h0
    decide
  · intro halm
    rw [isAlmostTrivial_iff] at halm
    let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let u : T₁ := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1)
    let v : T₁ := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2)
    have huv : (u * v).toAdd = (v + u).toAdd :=
      congrArg (fun z : T₁ × T₂ ↦ z.1.toAdd) (halm (u, 0) (v, 0))
    have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective huv)
    revert h0
    decide

end Witnesses

end BiSkewBrace
