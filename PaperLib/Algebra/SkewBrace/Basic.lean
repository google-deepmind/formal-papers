module

public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# Skew Left Brace Star Product, Morphisms, and Products

This module builds the core algebraic toolkit for skew left braces (`SkewLeftBrace`, defined in
`PaperLib.Algebra.YangBaxter.SkewBrace`):

- Additional identities for the $\lambda$-action (`SkewLeftBrace.lambdaFun`), including negation,
  subtraction, inverse formulas, and the non-abelian multiplicative conjugation identity relating
  $a \cdot u \cdot a^{-1}$ to the star product.
- The star product $a \ast b = -a + a \cdot b - b = \lambda_a(b) - b$ (`SkewLeftBrace.star`), its
  additive and multiplicative expansion laws, triviality criterion, and the setwise star subgroup
  $X \ast Y = \langle x \ast y \mid x \in X, y \in Y \rangle_+$ (`SkewLeftBrace.starSubgroup`),
  together with additive normality of $X \ast A$ in $(A, +)$.
- Bundled skew left brace homomorphisms (`SkewLeftBraceHom`) and isomorphisms
  (`SkewLeftBraceEquiv`) preserving addition, multiplication, $\lambda$, and $\ast$.
- Direct products (`Prod.instSkewLeftBrace`) and indexed products (`Pi.instSkewLeftBrace`) of
  skew left braces with canonical projections and inclusions.

## Main declarations

- `PaperLib.SkewLeftBrace.lambdaFun_zero_right`, `PaperLib.SkewLeftBrace.lambdaFun_neg`,
  `PaperLib.SkewLeftBrace.lambdaFun_sub`, `PaperLib.SkewLeftBrace.neg_eq_lambdaFun_inv_self`,
  `PaperLib.SkewLeftBrace.inv_eq_lambdaFun_inv_neg`,
  `PaperLib.SkewLeftBrace.inv_mul_eq_lambdaFun_inv_neg_add`,
  `PaperLib.SkewLeftBrace.mul_add_inv_eq_add_lambdaFun_sub`,
  `PaperLib.SkewLeftBrace.conj_eq_add_lambdaFun_add_star`,
  `PaperLib.SkewLeftBrace.star_inv_eq_neg_add_lambdaFun_inv_conj`: core $\lambda$-action and
  conjugation identities.
- `PaperLib.SkewLeftBrace.star`, `PaperLib.SkewLeftBrace.star_eq_lambdaFun_sub`,
  `PaperLib.SkewLeftBrace.lambdaFun_eq_star_add`, `PaperLib.SkewLeftBrace.mul_eq_add_star_add`,
  `PaperLib.SkewLeftBrace.star_add`, `PaperLib.SkewLeftBrace.star_neg`,
  `PaperLib.SkewLeftBrace.mul_star`, `PaperLib.SkewLeftBrace.isTrivial_iff_star_eq_zero`: star
  product and expansion identities.
- `PaperLib.SkewLeftBrace.starSubgroup`, `PaperLib.SkewLeftBrace.star_mem_starSubgroup`,
  `PaperLib.SkewLeftBrace.starSubgroup_le_iff`,
  `PaperLib.SkewLeftBrace.isTrivial_iff_starSubgroup_univ_eq_bot`,
  `PaperLib.SkewLeftBrace.instNormalStarSubgroupUniv`,
  `PaperLib.SkewLeftBrace.normal_starSubgroup_univ`: setwise star subgroup and additive normality
  of $X \ast A$.
- `PaperLib.SkewLeftBraceHom`, `PaperLib.SkewLeftBraceHom.id`, `PaperLib.SkewLeftBraceHom.comp`,
  `PaperLib.SkewLeftBraceHom.map_lambdaFun`, `PaperLib.SkewLeftBraceHom.map_star`,
  `PaperLib.SkewLeftBraceHom.map_starSubgroup`, `PaperLib.SkewLeftBraceEquiv`,
  `PaperLib.SkewLeftBraceEquiv.refl`, `PaperLib.SkewLeftBraceEquiv.symm`,
  `PaperLib.SkewLeftBraceEquiv.trans`, `PaperLib.SkewLeftBraceEquiv.map_lambdaFun`,
  `PaperLib.SkewLeftBraceEquiv.map_star`: morphisms and isomorphisms.
- `PaperLib.Prod.instSkewLeftBrace`, `PaperLib.SkewLeftBraceHom.fst`,
  `PaperLib.SkewLeftBraceHom.snd`, `PaperLib.SkewLeftBraceHom.inl`,
  `PaperLib.SkewLeftBraceHom.inr`, `PaperLib.SkewLeftBraceHom.prod`,
  `PaperLib.Pi.instSkewLeftBrace`, `PaperLib.SkewLeftBraceHom.proj`,
  `PaperLib.SkewLeftBraceHom.pi`: binary and indexed direct products.
- `PaperLib.SkewLeftBrace.exists_nontrivial_star_eq_zero`,
  `PaperLib.SkewLeftBrace.exists_nontrivial_star_ne_zero`: nontrivial positive and negative
  witnesses for the star product.

## References

* Nishant, *Extensions and Well's type exact sequence of skew braces*, arXiv:2112.10343 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open _root_.SkewLeftBrace

section LambdaAndStar

namespace SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-! ### 1. Additional $\lambda$-action and conjugation identities -/

/-- For every $a \in A$, $\lambda_a(0) = 0$. -/
@[grind =]
theorem lambdaFun_zero_right (a : A) : lambdaFun a 0 = 0 := by
  rw [lambdaFun_apply, _root_.SkewLeftBrace.mul_zero, neg_add_cancel]

/-- For all $a, b \in A$, $\lambda_a(-b) = -\lambda_a(b)$. -/
@[grind =]
theorem lambdaFun_neg (a b : A) : lambdaFun a (-b) = -lambdaFun a b :=
  map_neg (lambdaAddAut a) b

/-- For all $a, b, c \in A$, $\lambda_a(b - c) = \lambda_a(b) - \lambda_a(c)$. -/
@[grind =]
theorem lambdaFun_sub (a b c : A) : lambdaFun a (b - c) = lambdaFun a b - lambdaFun a c :=
  map_sub (lambdaAddAut a) b c

/-- Left cancellation of `lambdaFun`: $\lambda_{a^{-1}}(\lambda_a(b)) = b$. -/
@[grind =]
theorem lambdaFun_inv_self (a b : A) : lambdaFun a⁻¹ (lambdaFun a b) = b := by
  rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]

/-- Right cancellation of `lambdaFun`: $\lambda_a(\lambda_{a^{-1}}(b)) = b$. -/
@[grind =]
theorem lambdaFun_self_inv (a b : A) : lambdaFun a (lambdaFun a⁻¹ b) = b := by
  rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]

/-- In any skew left brace $A$, $-a = \lambda_a(a^{-1})$. -/
theorem neg_eq_lambdaFun_inv_self (a : A) : -a = lambdaFun a a⁻¹ := by
  rw [lambdaFun_apply, mul_inv_cancel, one_eq_zero, add_zero]

/-- In any skew left brace $A$, $\lambda_a(a^{-1}) = -a$. -/
@[grind =]
theorem lambdaFun_inv_self_eq_neg (a : A) : lambdaFun a a⁻¹ = -a :=
  (neg_eq_lambdaFun_inv_self a).symm

/-- In any skew left brace $A$, $a^{-1} = \lambda_{a^{-1}}(-a)$. -/
theorem inv_eq_lambdaFun_inv_neg (a : A) : a⁻¹ = lambdaFun a⁻¹ (-a) := by
  rw [neg_eq_lambdaFun_inv_self, lambdaFun_inv_self]

/-- In any skew left brace $A$, $a^{-1} \cdot b = \lambda_{a^{-1}}(-a + b)$. -/
theorem inv_mul_eq_lambdaFun_inv_neg_add (a b : A) : a⁻¹ * b = lambdaFun a⁻¹ (-a + b) := by
  rw [lambdaFun_add, ← inv_eq_lambdaFun_inv_neg a, ← mul_eq_add_lambdaFun]

/-- Non-abelian right-translation identity: $a \cdot (x + a^{-1}) = a + \lambda_a(x) - a$. -/
theorem mul_add_inv_eq_add_lambdaFun_sub (a x : A) : a * (x + a⁻¹) = a + lambdaFun a x - a := by
  rw [mul_eq_add_lambdaFun, lambdaFun_add, lambdaFun_inv_self_eq_neg, sub_eq_add_neg, add_assoc]

/-! ### 2. Star product and its identities -/

/-- The **star product** $a \ast b = -a + a \cdot b - b$ on a skew left brace $A$. -/
@[expose] def star (a b : A) : A := -a + a * b - b

/-- Definitional equality for `PaperLib.SkewLeftBrace.star`. -/
theorem star_def (a b : A) : star a b = -a + a * b - b := rfl

/-- Evaluation of `PaperLib.SkewLeftBrace.star`. -/
@[simp, grind =]
theorem star_apply (a b : A) : star a b = -a + a * b - b := rfl

/-- Expression of the star product in terms of `lambdaFun`: $a \ast b = \lambda_a(b) - b$. -/
theorem star_eq_lambdaFun_sub (a b : A) : star a b = lambdaFun a b - b := rfl

/-- Expression of `lambdaFun` in terms of the star product: $\lambda_a(b) = (a \ast b) + b$. -/
theorem lambdaFun_eq_star_add (a b : A) : lambdaFun a b = star a b + b :=
  (sub_add_cancel (lambdaFun a b) b).symm

/-- Expansion of multiplication via the star product: $a \cdot b = a + (a \ast b) + b$. -/
theorem mul_eq_add_star_add (a b : A) : a * b = a + star a b + b := by
  rw [mul_eq_add_lambdaFun, lambdaFun_eq_star_add, add_assoc]

/-- Left zero law for `SkewLeftBrace.star`: $0 \ast b = 0$. -/
@[grind =]
theorem star_zero_left (b : A) : star 0 b = 0 := by
  rw [star_eq_lambdaFun_sub, lambdaFun_zero, sub_self]

/-- Right zero law for `SkewLeftBrace.star`: $a \ast 0 = 0$. -/
@[grind =]
theorem star_zero_right (a : A) : star a 0 = 0 := by
  rw [star_eq_lambdaFun_sub, lambdaFun_zero_right, sub_self]

/-- Left identity law for `SkewLeftBrace.star`: $1 \ast b = 0$. -/
@[grind =]
theorem star_one_left (b : A) : star 1 b = 0 := by
  rw [one_eq_zero, star_zero_left]

/-- Right identity law for `SkewLeftBrace.star`: $a \ast 1 = 0$. -/
@[grind =]
theorem star_one_right (a : A) : star a 1 = 0 := by
  rw [one_eq_zero, star_zero_right]

/-- Additive expansion law for the star product:
$x \ast (y + z) = x \ast y + y + x \ast z - y$. -/
theorem star_add (x y z : A) : star x (y + z) = star x y + y + star x z - y := by
  rw [star_eq_lambdaFun_sub, lambdaFun_add, lambdaFun_eq_star_add x y, lambdaFun_eq_star_add x z]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_neg_cancel_left]

/-- Negation expansion law for the star product:
$x \ast (-y) = -y - x \ast y + y$. -/
theorem star_neg (x y : A) : star x (-y) = -y - star x y + y := by
  rw [star_eq_lambdaFun_sub, lambdaFun_neg, lambdaFun_eq_star_add x y]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]

/-- Multiplicative expansion law for the star product:
$(x \cdot y) \ast z = x \ast (y \ast z) + y \ast z + x \ast z$. -/
theorem mul_star (x y z : A) : star (x * y) z = star x (star y z) + star y z + star x z := by
  rw [star_eq_lambdaFun_sub, lambdaFun_mul, lambdaFun_eq_star_add y z, lambdaFun_add,
    lambdaFun_eq_star_add x (star y z), lambdaFun_eq_star_add x z]
  simp only [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

/-- Non-abelian multiplicative conjugation identity:
$a \cdot u \cdot a^{-1} = a + \lambda_a(u + u \ast a^{-1}) - a$. -/
theorem conj_eq_add_lambdaFun_add_star (a u : A) :
    a * u * a⁻¹ = a + lambdaFun a (u + star u a⁻¹) - a := by
  have h1 : u + star u a⁻¹ + a⁻¹ = u * a⁻¹ := (mul_eq_add_star_add u a⁻¹).symm
  rw [mul_assoc, ← h1, mul_add_inv_eq_add_lambdaFun_sub]

/-- Dual conjugation identity solving for $u \ast a^{-1}$:
$u \ast a^{-1} = -u + \lambda_{a^{-1}}(-a + a \cdot u \cdot a^{-1} + a)$. -/
theorem star_inv_eq_neg_add_lambdaFun_inv_conj (a u : A) :
    star u a⁻¹ = -u + lambdaFun a⁻¹ (-a + a * u * a⁻¹ + a) := by
  have h := conj_eq_add_lambdaFun_add_star a u
  have h1 : -a + a * u * a⁻¹ + a = lambdaFun a (u + star u a⁻¹) := by
    rw [h]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left]
  rw [h1, lambdaFun_inv_self, neg_add_cancel_left]

/-- A skew left brace $A$ is trivial if and only if $a \ast b = 0$ for all $a, b \in A$. -/
theorem isTrivial_iff_star_eq_zero : IsTrivial A ↔ ∀ a b : A, star a b = 0 := by
  constructor
  · intro h a b
    rw [star_apply, h a b, neg_add_cancel_left, sub_self]
  · intro h a b
    rw [mul_eq_add_star_add, h a b, add_zero]

/-! ### 3. Setwise star subgroup and additive normality of $X \ast A$ -/

/-- The **star subgroup** $X \ast Y = \langle x \ast y \mid x \in X, y \in Y \rangle_+$, defined as
the additive subgroup of $(A, +)$ generated by all star products $x \ast y$ with $x \in X$ and
$y \in Y$. -/
@[expose] def starSubgroup (X Y : Set A) : AddSubgroup A :=
  AddSubgroup.closure (Set.image2 star X Y)

/-- Definitional equality for `PaperLib.SkewLeftBrace.starSubgroup`. -/
theorem starSubgroup_def (X Y : Set A) :
    starSubgroup X Y = AddSubgroup.closure (Set.image2 star X Y) := rfl

/-- Every generator $x \ast y$ with $x \in X$ and $y \in Y$ belongs to `starSubgroup X Y`. -/
theorem star_mem_starSubgroup {X Y : Set A} {x y : A} (hx : x ∈ X) (hy : y ∈ Y) :
    star x y ∈ starSubgroup X Y :=
  AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

/-- `starSubgroup X Y` is contained in an additive subgroup $H$ if and only if $x \ast y \in H$ for
all $x \in X$ and $y \in Y$. -/
@[grind =]
theorem starSubgroup_le_iff {X Y : Set A} {H : AddSubgroup A} :
    starSubgroup X Y ≤ H ↔ ∀ x ∈ X, ∀ y ∈ Y, star x y ∈ H := by
  rw [starSubgroup_def, AddSubgroup.closure_le]
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- `PaperLib.SkewLeftBrace.starSubgroup` is monotone in both arguments. -/
theorem starSubgroup_mono {X₁ X₂ Y₁ Y₂ : Set A} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    starSubgroup X₁ Y₁ ≤ starSubgroup X₂ Y₂ :=
  starSubgroup_le_iff.mpr fun _ hx _ hy ↦ star_mem_starSubgroup (hX hx) (hY hy)

/-- `starSubgroup ∅ Y = ⊥`. -/
@[simp, grind =]
theorem starSubgroup_empty_left (Y : Set A) : starSubgroup (∅ : Set A) Y = ⊥ :=
  le_antisymm (starSubgroup_le_iff.mpr fun _ hx ↦ hx.elim) bot_le

/-- `starSubgroup X ∅ = ⊥`. -/
@[simp, grind =]
theorem starSubgroup_empty_right (X : Set A) : starSubgroup X (∅ : Set A) = ⊥ :=
  le_antisymm (starSubgroup_le_iff.mpr fun _ _ _ hy ↦ hy.elim) bot_le

/-- `starSubgroup {0} Y = ⊥`. -/
@[simp, grind =]
theorem starSubgroup_singleton_zero_left (Y : Set A) : starSubgroup ({0} : Set A) Y = ⊥ :=
  le_antisymm (starSubgroup_le_iff.mpr fun x hx y _ ↦ by
    rw [Set.mem_singleton_iff.mp hx, star_zero_left]
    exact AddSubgroup.zero_mem ⊥) bot_le

/-- `starSubgroup X {0} = ⊥`. -/
@[simp, grind =]
theorem starSubgroup_singleton_zero_right (X : Set A) : starSubgroup X ({0} : Set A) = ⊥ :=
  le_antisymm (starSubgroup_le_iff.mpr fun x _ y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, star_zero_right]
    exact AddSubgroup.zero_mem ⊥) bot_le

/-- A skew left brace $A$ is trivial if and only if $A \ast A = \bot$. -/
theorem isTrivial_iff_starSubgroup_univ_eq_bot :
    IsTrivial A ↔ starSubgroup (Set.univ : Set A) Set.univ = ⊥ := by
  rw [isTrivial_iff_star_eq_zero, eq_bot_iff, starSubgroup_le_iff]
  refine ⟨fun h x _ y _ ↦ ?_, fun h x y ↦ ?_⟩
  · rw [h x y]; exact AddSubgroup.zero_mem ⊥
  · exact AddSubgroup.mem_bot.mp (h x (Set.mem_univ x) y (Set.mem_univ y))

/-- For any subset $X \subseteq A$, the additive subgroup $X \ast A$ (`starSubgroup X Set.univ`) is
normal in $(A, +)$. -/
theorem normal_starSubgroup_univ (X : Set A) : (starSubgroup X (Set.univ : Set A)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  refine AddSubgroup.closure_induction (p := fun m _ ↦ g + m + -g ∈ starSubgroup X Set.univ)
    ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨x, hx, z, _, rfl⟩
    have hadd := star_add x g z
    have hconj : g + star x z + -g = -star x g + star x (g + z) := by
      have h1 : star x g + (g + star x z + -g) = star x (g + z) := by
        rw [hadd]
        simp only [sub_eq_add_neg, add_assoc]
      exact eq_neg_add_of_add_eq h1
    rw [hconj]
    exact (starSubgroup X Set.univ).add_mem
      ((starSubgroup X Set.univ).neg_mem (star_mem_starSubgroup hx (Set.mem_univ g)))
      (star_mem_starSubgroup hx (Set.mem_univ (g + z)))
  · simp only [add_zero, add_neg_cancel, AddSubgroup.zero_mem]
  · intro a b _ _ ha hb
    have heq : g + (a + b) + -g = (g + a + -g) + (g + b + -g) := by
      simp only [add_assoc, neg_add_cancel_left]
    rw [heq]
    exact (starSubgroup X Set.univ).add_mem ha hb
  · intro a _ ha
    have heq : g + -a + -g = -(g + a + -g) := by
      simp only [neg_add_rev, neg_neg, add_assoc]
    rw [heq]
    exact (starSubgroup X Set.univ).neg_mem ha

/-- Typeclass instance witnessing that `starSubgroup X Set.univ` is additively normal in $(A, +)$.
-/
@[expose] instance instNormalStarSubgroupUniv (X : Set A) :
    (starSubgroup X (Set.univ : Set A)).Normal :=
  normal_starSubgroup_univ X

end SkewLeftBrace

end LambdaAndStar

section SkewLeftBraceMorphisms

/-- A bundled **skew left brace homomorphism** between skew left braces $A$ and $B$ is a map that
is simultaneously an additive monoid homomorphism $(A, +) \to (B, +)$ and a multiplicative monoid
homomorphism $(A, \cdot) \to (B, \cdot)$. -/
@[ext]
structure SkewLeftBraceHom (A B : Type*) [SkewLeftBrace A] [SkewLeftBrace B] extends
    A →+ B, A →* B

/-- Reinterpret a `SkewLeftBraceHom` as an `AddMonoidHom`. -/
add_decl_doc SkewLeftBraceHom.toAddMonoidHom

/-- Reinterpret a `SkewLeftBraceHom` as a `MonoidHom`. -/
add_decl_doc SkewLeftBraceHom.toMonoidHom

namespace SkewLeftBraceHom

variable {A B C D : Type*} [SkewLeftBrace A] [SkewLeftBrace B] [SkewLeftBrace C]
  [SkewLeftBrace D]

/-- `SkewLeftBraceHom A B` is a bundled function type from $A$ to $B$. -/
instance instFunLike : FunLike (SkewLeftBraceHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Every `SkewLeftBraceHom A B` is an additive monoid homomorphism. -/
@[expose] instance instAddMonoidHomClass : AddMonoidHomClass (SkewLeftBraceHom A B) A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Every `SkewLeftBraceHom A B` is a multiplicative monoid homomorphism. -/
@[expose] instance instMonoidHomClass : MonoidHomClass (SkewLeftBraceHom A B) A B where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

/-- Coercing a `SkewLeftBraceHom` to `AddMonoidHom` and applying agrees with direct application. -/
@[simp, grind =]
theorem toAddMonoidHom_apply (f : SkewLeftBraceHom A B) (x : A) : f.toAddMonoidHom x = f x := rfl

/-- Coercing a `SkewLeftBraceHom` to `MonoidHom` and applying agrees with direct application. -/
@[simp, grind =]
theorem toMonoidHom_apply (f : SkewLeftBraceHom A B) (x : A) : f.toMonoidHom x = f x := rfl

/-- Every skew left brace homomorphism preserves $0$. -/
protected theorem map_zero (f : SkewLeftBraceHom A B) : f 0 = 0 :=
  _root_.map_zero f

/-- Every skew left brace homomorphism preserves $1$. -/
protected theorem map_one (f : SkewLeftBraceHom A B) : f 1 = 1 :=
  _root_.map_one f

/-- Every skew left brace homomorphism preserves addition. -/
protected theorem map_add (f : SkewLeftBraceHom A B) (a b : A) : f (a + b) = f a + f b :=
  _root_.map_add f a b

/-- Every skew left brace homomorphism preserves multiplication. -/
protected theorem map_mul (f : SkewLeftBraceHom A B) (a b : A) : f (a * b) = f a * f b :=
  _root_.map_mul f a b

/-- Every skew left brace homomorphism preserves additive negation. -/
protected theorem map_neg (f : SkewLeftBraceHom A B) (a : A) : f (-a) = -f a :=
  _root_.map_neg f a

/-- Every skew left brace homomorphism preserves subtraction. -/
protected theorem map_sub (f : SkewLeftBraceHom A B) (a b : A) : f (a - b) = f a - f b :=
  _root_.map_sub f a b

/-- Every skew left brace homomorphism preserves multiplicative inverses. -/
protected theorem map_inv (f : SkewLeftBraceHom A B) (a : A) : f a⁻¹ = (f a)⁻¹ :=
  _root_.map_inv f a

/-- Every skew left brace homomorphism $f : A \to B$ intertwines `SkewLeftBrace.lambdaFun`:
$f(\lambda_a(b)) = \lambda_{f(a)}(f(b))$. -/
@[grind =]
theorem map_lambdaFun (f : SkewLeftBraceHom A B) (a b : A) :
    f (SkewLeftBrace.lambdaFun a b) = SkewLeftBrace.lambdaFun (f a) (f b) := by
  rw [SkewLeftBrace.lambdaFun_apply, SkewLeftBrace.lambdaFun_apply, f.map_add, f.map_neg,
    f.map_mul]

/-- Every skew left brace homomorphism $f : A \to B$ preserves the star product:
$f(a \ast b) = f(a) \ast f(b)$. -/
@[grind =]
theorem map_star (f : SkewLeftBraceHom A B) (a b : A) :
    f (SkewLeftBrace.star a b) = SkewLeftBrace.star (f a) (f b) := by
  rw [SkewLeftBrace.star_eq_lambdaFun_sub, SkewLeftBrace.star_eq_lambdaFun_sub, f.map_sub,
    f.map_lambdaFun]

/-- Every skew left brace homomorphism transports setwise star subgroups:
$f(X \ast Y) = f(X) \ast f(Y)$. -/
theorem map_starSubgroup (f : SkewLeftBraceHom A B) (X Y : Set A) :
    (SkewLeftBrace.starSubgroup X Y).map f.toAddMonoidHom =
      SkewLeftBrace.starSubgroup (f '' X) (f '' Y) := by
  rw [SkewLeftBrace.starSubgroup_def, SkewLeftBrace.starSubgroup_def,
    AddMonoidHom.map_closure, Set.image_image2]
  congr 1
  ext b
  simp only [Set.mem_image2, f.map_star, f.toAddMonoidHom_apply]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩

variable (A) in
/-- The identity homomorphism of a skew left brace $A$. -/
@[expose] def id : SkewLeftBraceHom A A where
  toFun a := a
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `SkewLeftBraceHom.id`. -/
theorem id_def :
    SkewLeftBraceHom.id A =
      { toFun := fun a ↦ a
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Applying `SkewLeftBraceHom.id` returns its argument unchanged. -/
@[simp, grind =]
theorem id_apply (a : A) : SkewLeftBraceHom.id A a = a := rfl

/-- Composition of skew left brace homomorphisms $g : B \to C$ and $f : A \to B$. -/
@[expose] def comp (g : SkewLeftBraceHom B C) (f : SkewLeftBraceHom A B) :
    SkewLeftBraceHom A C where
  toFun a := g (f a)
  map_zero' := by rw [f.map_zero, g.map_zero]
  map_add' a b := by rw [f.map_add, g.map_add]
  map_one' := by rw [f.map_one, g.map_one]
  map_mul' a b := by rw [f.map_mul, g.map_mul]

/-- Definitional equality for `SkewLeftBraceHom.comp`. -/
theorem comp_def (g : SkewLeftBraceHom B C) (f : SkewLeftBraceHom A B) :
    g.comp f =
      { toFun := fun a ↦ g (f a)
        map_zero' := by rw [f.map_zero, g.map_zero]
        map_add' := fun a b ↦ by rw [f.map_add, g.map_add]
        map_one' := by rw [f.map_one, g.map_one]
        map_mul' := fun a b ↦ by rw [f.map_mul, g.map_mul] } :=
  rfl

/-- Evaluation of a composite skew left brace homomorphism. -/
@[simp, grind =]
theorem comp_apply (g : SkewLeftBraceHom B C) (f : SkewLeftBraceHom A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

/-- Right identity law for composition of skew left brace homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : SkewLeftBraceHom A B) : f.comp (SkewLeftBraceHom.id A) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Left identity law for composition of skew left brace homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : SkewLeftBraceHom A B) : (SkewLeftBraceHom.id B).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of composition of skew left brace homomorphisms. -/
theorem comp_assoc (h : SkewLeftBraceHom C D) (g : SkewLeftBraceHom B C)
    (f : SkewLeftBraceHom A B) :
    h.comp (g.comp f) = (h.comp g).comp f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- The underlying `AddMonoidHom` of a composite is the composite of the underlying
`AddMonoidHom`s. -/
@[simp, grind =]
theorem toAddMonoidHom_comp (g : SkewLeftBraceHom B C) (f : SkewLeftBraceHom A B) :
    (g.comp f).toAddMonoidHom = g.toAddMonoidHom.comp f.toAddMonoidHom := rfl

/-- The underlying `MonoidHom` of a composite is the composite of the underlying `MonoidHom`s. -/
@[simp, grind =]
theorem toMonoidHom_comp (g : SkewLeftBraceHom B C) (f : SkewLeftBraceHom A B) :
    (g.comp f).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := rfl

end SkewLeftBraceHom

/-- A bundled **skew left brace isomorphism** between skew left braces $A$ and $B$ is a bijection
that is simultaneously an additive group isomorphism $(A, +) \simeq_+ (B, +)$ and a multiplicative
group isomorphism $(A, \cdot) \simeq_* (B, \cdot)$. -/
structure SkewLeftBraceEquiv (A B : Type*) [SkewLeftBrace A] [SkewLeftBrace B] extends
    A ≃+ B, A ≃* B

/-- Reinterpret a `SkewLeftBraceEquiv` as an `AddEquiv`. -/
add_decl_doc SkewLeftBraceEquiv.toAddEquiv

/-- Reinterpret a `SkewLeftBraceEquiv` as a `MulEquiv`. -/
add_decl_doc SkewLeftBraceEquiv.toMulEquiv

namespace SkewLeftBraceEquiv

variable {A B C : Type*} [SkewLeftBrace A] [SkewLeftBrace B] [SkewLeftBrace C]

/-- `EquivLike` instance for skew left brace isomorphisms. -/
instance instEquivLike : EquivLike (SkewLeftBraceEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congr_fun h₁)

/-- Every `SkewLeftBraceEquiv` is an additive equivalence. -/
@[expose] instance instAddEquivClass : AddEquivClass (SkewLeftBraceEquiv A B) A B where
  map_add e := e.map_add'

/-- Every `SkewLeftBraceEquiv` is a multiplicative equivalence. -/
@[expose] instance instMulEquivClass : MulEquivClass (SkewLeftBraceEquiv A B) A B where
  map_mul e := e.map_mul'

/-- Extensionality for skew left brace isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : SkewLeftBraceEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing a `SkewLeftBraceEquiv` to `AddEquiv` and applying agrees with direct application. -/
@[simp, grind =]
theorem toAddEquiv_apply (e : SkewLeftBraceEquiv A B) (a : A) : e.toAddEquiv a = e a := rfl

/-- Coercing a `SkewLeftBraceEquiv` to `MulEquiv` and applying agrees with direct application. -/
@[simp, grind =]
theorem toMulEquiv_apply (e : SkewLeftBraceEquiv A B) (a : A) : e.toMulEquiv a = e a := rfl

/-- Underlying `SkewLeftBraceHom` of a skew left brace isomorphism. -/
@[expose] def toSkewLeftBraceHom (e : SkewLeftBraceEquiv A B) : SkewLeftBraceHom A B where
  toFun := e
  map_zero' := _root_.map_zero e
  map_add' := _root_.map_add e
  map_one' := _root_.map_one e
  map_mul' := _root_.map_mul e

/-- Definitional equality for `SkewLeftBraceEquiv.toSkewLeftBraceHom`. -/
theorem toSkewLeftBraceHom_def (e : SkewLeftBraceEquiv A B) :
    e.toSkewLeftBraceHom =
      { toFun := e
        map_zero' := _root_.map_zero e
        map_add' := _root_.map_add e
        map_one' := _root_.map_one e
        map_mul' := _root_.map_mul e } :=
  rfl

/-- Applying `SkewLeftBraceEquiv.toSkewLeftBraceHom` agrees with direct application. -/
@[simp, grind =]
theorem toSkewLeftBraceHom_apply (e : SkewLeftBraceEquiv A B) (a : A) :
    e.toSkewLeftBraceHom a = e a := rfl

/-- Every skew left brace isomorphism preserves $0$. -/
protected theorem map_zero (e : SkewLeftBraceEquiv A B) : e 0 = 0 :=
  _root_.map_zero e

/-- Every skew left brace isomorphism preserves $1$. -/
protected theorem map_one (e : SkewLeftBraceEquiv A B) : e 1 = 1 :=
  _root_.map_one e

/-- Every skew left brace isomorphism preserves addition. -/
protected theorem map_add (e : SkewLeftBraceEquiv A B) (a b : A) : e (a + b) = e a + e b :=
  _root_.map_add e a b

/-- Every skew left brace isomorphism preserves multiplication. -/
protected theorem map_mul (e : SkewLeftBraceEquiv A B) (a b : A) : e (a * b) = e a * e b :=
  _root_.map_mul e a b

/-- Every skew left brace isomorphism preserves additive negation. -/
protected theorem map_neg (e : SkewLeftBraceEquiv A B) (a : A) : e (-a) = -e a :=
  _root_.map_neg e a

/-- Every skew left brace isomorphism preserves subtraction. -/
protected theorem map_sub (e : SkewLeftBraceEquiv A B) (a b : A) : e (a - b) = e a - e b :=
  _root_.map_sub e a b

/-- Every skew left brace isomorphism preserves multiplicative inverses. -/
protected theorem map_inv (e : SkewLeftBraceEquiv A B) (a : A) : e a⁻¹ = (e a)⁻¹ :=
  _root_.map_inv e a

/-- Every skew left brace isomorphism intertwines `SkewLeftBrace.lambdaFun`. -/
@[grind =]
theorem map_lambdaFun (e : SkewLeftBraceEquiv A B) (a b : A) :
    e (SkewLeftBrace.lambdaFun a b) = SkewLeftBrace.lambdaFun (e a) (e b) :=
  e.toSkewLeftBraceHom.map_lambdaFun a b

/-- Every skew left brace isomorphism preserves `SkewLeftBrace.star`. -/
@[grind =]
theorem map_star (e : SkewLeftBraceEquiv A B) (a b : A) :
    e (SkewLeftBrace.star a b) = SkewLeftBrace.star (e a) (e b) :=
  e.toSkewLeftBraceHom.map_star a b

variable (A) in
/-- Identity skew left brace isomorphism on $A$. -/
@[expose] def refl : SkewLeftBraceEquiv A A where
  toAddEquiv := AddEquiv.refl A
  map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `SkewLeftBraceEquiv.refl`. -/
theorem refl_def :
    SkewLeftBraceEquiv.refl A =
      { toAddEquiv := AddEquiv.refl A
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `SkewLeftBraceEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (a : A) : SkewLeftBraceEquiv.refl A a = a := rfl

/-- Inverse of a skew left brace isomorphism $e : A \simeq B$. -/
@[expose] def symm (e : SkewLeftBraceEquiv A B) : SkewLeftBraceEquiv B A where
  toAddEquiv := e.toAddEquiv.symm
  map_mul' := e.toMulEquiv.symm.map_mul'

/-- Definitional equality for `SkewLeftBraceEquiv.symm`. -/
theorem symm_def (e : SkewLeftBraceEquiv A B) :
    e.symm =
      { toAddEquiv := e.toAddEquiv.symm
        map_mul' := e.toMulEquiv.symm.map_mul' } :=
  rfl

/-- Applying the inverse of `e.toAddEquiv` agrees with `e.symm`. -/
@[simp, grind =]
theorem toAddEquiv_symm_apply (e : SkewLeftBraceEquiv A B) (b : B) :
    e.toAddEquiv.symm b = e.symm b := rfl

/-- Applying the inverse of `e.toMulEquiv` agrees with `e.symm`. -/
@[grind =]
theorem toMulEquiv_symm_apply (e : SkewLeftBraceEquiv A B) (b : B) :
    e.toMulEquiv.symm b = e.symm b := rfl

/-- Applying a `SkewLeftBraceEquiv` after its inverse yields the identity. -/
@[simp, grind =]
theorem apply_symm_apply (e : SkewLeftBraceEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toAddEquiv.apply_symm_apply b

/-- Applying the inverse of a `SkewLeftBraceEquiv` after the equivalence yields the identity. -/
@[simp, grind =]
theorem symm_apply_apply (e : SkewLeftBraceEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toAddEquiv.symm_apply_apply a

/-- Double inverse of a `SkewLeftBraceEquiv` recovers the original isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : SkewLeftBraceEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of skew left brace isomorphisms $e_1 : A \simeq B$ and $e_2 : B \simeq C$. -/
@[expose] def trans (e₁ : SkewLeftBraceEquiv A B) (e₂ : SkewLeftBraceEquiv B C) :
    SkewLeftBraceEquiv A C where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'

/-- Definitional equality for `SkewLeftBraceEquiv.trans`. -/
theorem trans_def (e₁ : SkewLeftBraceEquiv A B) (e₂ : SkewLeftBraceEquiv B C) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul' } :=
  rfl

/-- Evaluation of a composite skew left brace isomorphism. -/
@[simp, grind =]
theorem trans_apply (e₁ : SkewLeftBraceEquiv A B) (e₂ : SkewLeftBraceEquiv B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Evaluation of the inverse of a composite skew left brace isomorphism. -/
@[simp, grind =]
theorem trans_symm_apply (e₁ : SkewLeftBraceEquiv A B) (e₂ : SkewLeftBraceEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Construct a `SkewLeftBraceEquiv` from a bijective `SkewLeftBraceHom`. -/
@[expose] noncomputable def ofBijective (f : SkewLeftBraceHom A B) (hf : Function.Bijective f) :
    SkewLeftBraceEquiv A B where
  toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
  map_mul' := f.map_mul'

/-- Definitional equality for `SkewLeftBraceEquiv.ofBijective`. -/
theorem ofBijective_def (f : SkewLeftBraceHom A B) (hf : Function.Bijective f) :
    ofBijective f hf =
      { toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
        map_mul' := f.map_mul' } :=
  rfl

/-- Evaluation of `SkewLeftBraceEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : SkewLeftBraceHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end SkewLeftBraceEquiv

end SkewLeftBraceMorphisms

section DirectProducts

/-- Direct product skew left brace structure on $A \times B$ with componentwise addition and
multiplication. -/
instance Prod.instSkewLeftBrace {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B] :
    SkewLeftBrace (A × B) where
  mul_add x y z := Prod.ext (SkewLeftBrace.mul_add x.1 y.1 z.1) (SkewLeftBrace.mul_add x.2 y.2 z.2)

/-- Indexed direct product skew left brace structure on $\prod_{i : \iota} K_i$ with componentwise
addition and multiplication. -/
instance Pi.instSkewLeftBrace {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)] :
    SkewLeftBrace (∀ i, K i) where
  mul_add x y z := funext fun i ↦ SkewLeftBrace.mul_add (x i) (y i) (z i)

namespace SkewLeftBrace

/-- Componentwise formula for `lambdaFun` in a binary product $A \times B$. -/
@[grind =]
theorem prod_lambdaFun {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B] (x y : A × B) :
    lambdaFun x y = (lambdaFun x.1 y.1, lambdaFun x.2 y.2) := rfl

/-- Componentwise formula for `star` in a binary product $A \times B$. -/
@[grind =]
theorem prod_star {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B] (x y : A × B) :
    star x y = (star x.1 y.1, star x.2 y.2) := rfl

/-- Componentwise formula for `lambdaFun` in an indexed product $\prod_i K_i$. -/
@[simp, grind =]
theorem pi_lambdaFun {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)]
    (x y : ∀ i, K i) (i : ι) :
    lambdaFun x y i = lambdaFun (x i) (y i) := rfl

/-- Componentwise formula for `star` in an indexed product $\prod_i K_i$. -/
@[simp, grind =]
theorem pi_star {ι : Type*} {K : ι → Type*} [∀ i, SkewLeftBrace (K i)]
    (x y : ∀ i, K i) (i : ι) :
    star x y i = star (x i) (y i) := rfl

end SkewLeftBrace

namespace SkewLeftBraceHom

section ProdMaps

variable {A B C : Type*} [SkewLeftBrace A] [SkewLeftBrace B] [SkewLeftBrace C]

variable (A B) in
/-- First projection `A × B → A` as a skew left brace homomorphism. -/
@[expose] def fst : SkewLeftBraceHom (A × B) A where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A B) in
/-- Definitional equality for `SkewLeftBraceHom.fst`. -/
theorem fst_def :
    fst A B =
      { toFun := Prod.fst
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `SkewLeftBraceHom.fst`. -/
@[simp, grind =]
theorem fst_apply (p : A × B) : fst A B p = p.1 := rfl

variable (A B) in
/-- Second projection `A × B → B` as a skew left brace homomorphism. -/
@[expose] def snd : SkewLeftBraceHom (A × B) B where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A B) in
/-- Definitional equality for `SkewLeftBraceHom.snd`. -/
theorem snd_def :
    snd A B =
      { toFun := Prod.snd
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `SkewLeftBraceHom.snd`. -/
@[simp, grind =]
theorem snd_apply (p : A × B) : snd A B p = p.2 := rfl

variable (A B) in
/-- Left inclusion `A → A × B`, sending $a \mapsto (a, 0)$, as a skew left brace homomorphism. -/
@[expose] def inl : SkewLeftBraceHom A (A × B) where
  toFun a := (a, 0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero (0 : B)).symm
  map_one' := Prod.ext rfl SkewLeftBrace.one_eq_zero.symm
  map_mul' _ _ := Prod.ext rfl (SkewLeftBrace.mul_zero (0 : B)).symm

variable (A B) in
/-- Definitional equality for `SkewLeftBraceHom.inl`. -/
theorem inl_def :
    inl A B =
      { toFun := fun a ↦ (a, 0)
        map_zero' := rfl
        map_add' := fun _ _ ↦ Prod.ext rfl (add_zero (0 : B)).symm
        map_one' := Prod.ext rfl SkewLeftBrace.one_eq_zero.symm
        map_mul' := fun _ _ ↦ Prod.ext rfl (SkewLeftBrace.mul_zero (0 : B)).symm } := rfl

/-- Evaluation of `SkewLeftBraceHom.inl`. -/
@[simp, grind =]
theorem inl_apply (a : A) : inl A B a = (a, 0) := rfl

variable (A B) in
/-- Right inclusion `B → A × B`, sending $b \mapsto (0, b)$, as a skew left brace homomorphism. -/
@[expose] def inr : SkewLeftBraceHom B (A × B) where
  toFun b := (0, b)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero (0 : A)).symm rfl
  map_one' := Prod.ext SkewLeftBrace.one_eq_zero.symm rfl
  map_mul' _ _ := Prod.ext (SkewLeftBrace.mul_zero (0 : A)).symm rfl

variable (A B) in
/-- Definitional equality for `SkewLeftBraceHom.inr`. -/
theorem inr_def :
    inr A B =
      { toFun := fun b ↦ (0, b)
        map_zero' := rfl
        map_add' := fun _ _ ↦ Prod.ext (add_zero (0 : A)).symm rfl
        map_one' := Prod.ext SkewLeftBrace.one_eq_zero.symm rfl
        map_mul' := fun _ _ ↦ Prod.ext (SkewLeftBrace.mul_zero (0 : A)).symm rfl } := rfl

/-- Evaluation of `SkewLeftBraceHom.inr`. -/
@[simp, grind =]
theorem inr_apply (b : B) : inr A B b = (0, b) := rfl

/-- Pairing of two skew left brace homomorphisms $f : C \to A$ and $g : C \to B$ into the direct
product $A \times B$. -/
@[expose] def prod (f : SkewLeftBraceHom C A) (g : SkewLeftBraceHom C B) :
    SkewLeftBraceHom C (A × B) where
  toFun c := (f c, g c)
  map_zero' := Prod.ext f.map_zero g.map_zero
  map_add' x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_one' := Prod.ext f.map_one g.map_one
  map_mul' x y := Prod.ext (f.map_mul x y) (g.map_mul x y)

/-- Definitional equality for `SkewLeftBraceHom.prod`. -/
theorem prod_def (f : SkewLeftBraceHom C A) (g : SkewLeftBraceHom C B) :
    f.prod g =
      { toFun := fun c ↦ (f c, g c)
        map_zero' := Prod.ext f.map_zero g.map_zero
        map_add' := fun x y ↦ Prod.ext (f.map_add x y) (g.map_add x y)
        map_one' := Prod.ext f.map_one g.map_one
        map_mul' := fun x y ↦ Prod.ext (f.map_mul x y) (g.map_mul x y) } := rfl

/-- Evaluation of `SkewLeftBraceHom.prod`. -/
@[simp, grind =]
theorem prod_apply (f : SkewLeftBraceHom C A) (g : SkewLeftBraceHom C B) (c : C) :
    f.prod g c = (f c, g c) := rfl

/-- `fst.comp (f.prod g) = f`. -/
@[simp, grind =]
theorem fst_comp_prod (f : SkewLeftBraceHom C A) (g : SkewLeftBraceHom C B) :
    (fst A B).comp (f.prod g) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- `snd.comp (f.prod g) = g`. -/
@[simp, grind =]
theorem snd_comp_prod (f : SkewLeftBraceHom C A) (g : SkewLeftBraceHom C B) :
    (snd A B).comp (f.prod g) = g :=
  DFunLike.ext _ _ fun _ ↦ rfl

end ProdMaps

section PiMaps

variable {ι : Type*} (K : ι → Type*) [∀ i, SkewLeftBrace (K i)]

/-- Coordinate projection `(\forall i, K i) → K i` as a skew left brace homomorphism. -/
@[expose] def proj (i : ι) :
    SkewLeftBraceHom (∀ j, K j) (K i) where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `SkewLeftBraceHom.proj`. -/
theorem proj_def (i : ι) :
    proj K i =
      { toFun := fun x ↦ x i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } := rfl

variable {K} in
/-- Evaluation of `SkewLeftBraceHom.proj`. -/
@[simp, grind =]
theorem proj_apply (x : ∀ j, K j) (i : ι) : proj K i x = x i := rfl

variable {K} {A : Type*} [SkewLeftBrace A] in
/-- Universal map into an indexed product of skew left braces induced by a family of
homomorphisms $f_i : A \to K_i$. -/
@[expose] def pi (f : ∀ i, SkewLeftBraceHom A (K i)) : SkewLeftBraceHom A (∀ i, K i) where
  toFun a i := f i a
  map_zero' := funext fun i ↦ (f i).map_zero
  map_add' a b := funext fun i ↦ (f i).map_add a b
  map_one' := funext fun i ↦ (f i).map_one
  map_mul' a b := funext fun i ↦ (f i).map_mul a b

variable {K} {A : Type*} [SkewLeftBrace A] in
/-- Definitional equality for `SkewLeftBraceHom.pi`. -/
theorem pi_def (f : ∀ i, SkewLeftBraceHom A (K i)) :
    pi f =
      { toFun := fun a i ↦ f i a
        map_zero' := funext fun i ↦ (f i).map_zero
        map_add' := fun a b ↦ funext fun i ↦ (f i).map_add a b
        map_one' := funext fun i ↦ (f i).map_one
        map_mul' := fun a b ↦ funext fun i ↦ (f i).map_mul a b } := rfl

variable {K} {A : Type*} [SkewLeftBrace A] in
/-- Evaluation of `SkewLeftBraceHom.pi`. -/
@[simp, grind =]
theorem pi_apply (f : ∀ i, SkewLeftBraceHom A (K i)) (a : A) (i : ι) : pi f a i = f i a := rfl

variable {K} {A : Type*} [SkewLeftBrace A] in
/-- `(proj K i).comp (pi f) = f i`. -/
@[simp, grind =]
theorem proj_comp_pi (f : ∀ i, SkewLeftBraceHom A (K i)) (i : ι) :
    (proj K i).comp (pi f) = f i :=
  DFunLike.ext _ _ fun _ ↦ rfl

end PiMaps

end SkewLeftBraceHom

end DirectProducts


section BasicWitnesses

namespace SkewLeftBrace

/-- Positive non-vacuity witness: there exists a nontrivial skew left brace in which every star
product vanishes (`ZMod 2` with its trivial brace structure). -/
theorem exists_nontrivial_star_eq_zero :
    ∃ (A : Type) (inst : SkewLeftBrace A), Nontrivial A ∧ ∀ a b : A, @star A inst a b = 0 := by
  refine ⟨TrivialSkewLeftBrace (ZMod 2), inferInstance, inferInstance, ?_⟩
  exact (@isTrivial_iff_star_eq_zero (TrivialSkewLeftBrace (ZMod 2)) inferInstance).mp
    TrivialSkewLeftBrace.isTrivial

/-- Negative separation witness: there exists a nontrivial skew left brace (`ZMod4LeftBrace`) with
elements $a, b$ satisfying $a \ast b \ne 0$. -/
theorem exists_nontrivial_star_ne_zero :
    ∃ (A : Type) (inst : SkewLeftBrace A), Nontrivial A ∧ ∃ a b : A, @star A inst a b ≠ 0 := by
  refine ⟨ZMod4LeftBrace, inferInstance, inferInstance, ?_⟩
  by_contra h
  push Not at h
  exact ZMod4LeftBrace.not_isTrivial (isTrivial_iff_star_eq_zero.mpr h)

end SkewLeftBrace

end BasicWitnesses

end PaperLib
