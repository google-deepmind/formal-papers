module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subsemiring.Order

/-!
# Binary $\Gamma$-Semirings, Morphisms, and the Subsemiring Equivalence Theorem

This module develops the foundational theory of binary $\Gamma$-semirings: the core typeclass
hierarchy (`GammaSemiring`, `CommGammaSemiring`, `AddGroupGammaSemiring`,
`CommAddGroupGammaSemiring`), partial additive endomorphisms and sum/scalar/ring laws, bundled
morphisms (`GammaSemiringHom`, `GammaSemiringEquiv`) acting covariantly on both the carrier and
the parameter monoid, canonical carriers (`MulGamma` and `NegSubsemiring`), the equivalence theorem
characterizing ring isomorphisms of subsemirings $P \simeq+* Q$ in terms of $\Gamma$-semiring
isomorphisms of their negated cones $-P$ and $-Q$, and concrete `[Nontrivial]` separation
witnesses.

## Main declarations

- `GammaSemiring`, `CommGammaSemiring`, `AddGroupGammaSemiring`, `CommAddGroupGammaSemiring`:
  algebraic typeclass hierarchy for binary $\Gamma$-semirings (and those with additive-group
  carriers) over an additive commutative monoid $\Gamma$.
- `GammaSemiringHom`, `GammaSemiringEquiv`:
  bundled homomorphisms and isomorphisms coupling an additive carrier map with an additive
  parameter map, including identity, composition, inverse, and promotion of bijective homomorphisms
  (`GammaSemiringEquiv.ofBijective`).
- `MulGamma`, `MulGamma.mapRingHom`, `MulGamma.mapRingEquiv`:
  canonical self-parameterized $\Gamma$-semiring and additive-group $\Gamma$-semiring wrapper
  $M(S)$ associated to any semiring or ring $S$ via $a \cdot \alpha \cdot b$, together with
  functorial morphisms.
- `NegSubsemiring`, `NegSubsemiring.negEquiv`:
  the additive submonoid $-P \subseteq R$ of negated elements of a subsemiring $P$ of a ring $R$,
  endowed with its canonical self-parameterized $\Gamma$-semiring structure.
- `NegSubsemiring.negSubsemiringGammaEquivOfRingEquiv`,
  `NegSubsemiring.ringEquivOfNegSubsemiringGammaEquiv`,
  `NegSubsemiring.nonempty_ringEquiv_iff_nonempty_negSubsemiringGammaEquiv`:
  bidirectional construction and equivalence theorem $P \simeq+* Q$ iff
  $(-P, -P) \simeq_{\Gamma} (-Q, -Q)$ for arbitrary subsemirings $P \le R$ and $Q \le S$ of
  commutative rings $R$ and $S$.
- `NegSubsemiring.not_exists_add_inv_negOne_nonnegInt`,
  `NegSubsemiring.not_addGroupGammaSemiring_compatible_nonnegInt`, `MulGamma.fin2_int_witness`:
  nontrivial witnesses separating $\mathbb{Z}_{\le 0}$ (`NegSubsemiring (Subsemiring.nonneg ℤ)`)
  as a non-group commutative $\Gamma$-semiring from the commutative additive-group
  $\Gamma$-semiring `MulGamma (Fin 2 → ℤ)`.

## References

* Soumi Basu, Bedanta Bose, *Zero-Set Intersection Graph On C+(X)*, arXiv:2407.08235 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section CoreHierarchy

universe u v

/-- A binary $\Gamma$-semiring is an additive commutative monoid $S$ paired with an additive
commutative monoid $\Gamma$ and a trilinear associative product
$(a, \alpha, b) \mapsto a \alpha b$. -/
class GammaSemiring (S : Type u) (Γ : Type v) [AddCommMonoid S] [AddCommMonoid Γ] where
  /-- The binary $\Gamma$-product $(a, \alpha, b) \mapsto a \alpha b$. -/
  gmul : S → Γ → S → S
  /-- Mixed $\Gamma$-associativity: $(a \alpha b) \beta c = a \alpha (b \beta c)$. -/
  gmul_assoc (a : S) (α : Γ) (b : S) (β : Γ) (c : S) :
    gmul (gmul a α b) β c = gmul a α (gmul b β c)
  /-- Additivity of the $\Gamma$-product in the left $S$-slot. -/
  gmul_add_left (a₁ a₂ : S) (α : Γ) (b : S) :
    gmul (a₁ + a₂) α b = gmul a₁ α b + gmul a₂ α b
  /-- Additivity of the $\Gamma$-product in the middle $\Gamma$-slot. -/
  gmul_add_mid (a : S) (α₁ α₂ : Γ) (b : S) :
    gmul a (α₁ + α₂) b = gmul a α₁ b + gmul a α₂ b
  /-- Additivity of the $\Gamma$-product in the right $S$-slot. -/
  gmul_add_right (a : S) (α : Γ) (b₁ b₂ : S) :
    gmul a α (b₁ + b₂) = gmul a α b₁ + gmul a α b₂
  /-- Zero absorption in the left $S$-slot: $0 \alpha b = 0$. -/
  zero_gmul (α : Γ) (b : S) : gmul 0 α b = 0
  /-- Zero absorption in the middle $\Gamma$-slot: $a 0 b = 0$. -/
  gmul_zero_mid (a b : S) : gmul a 0 b = 0
  /-- Zero absorption in the right $S$-slot: $a \alpha 0 = 0$. -/
  gmul_zero_right (a : S) (α : Γ) : gmul a α 0 = 0

attribute [simp, grind =] GammaSemiring.zero_gmul
  GammaSemiring.gmul_zero_mid GammaSemiring.gmul_zero_right

/-- A commutative binary $\Gamma$-semiring is a binary $\Gamma$-semiring satisfying
$a \alpha b = b \alpha a$ for all $a, b \in S$ and $\alpha \in \Gamma$. -/
class CommGammaSemiring (S : Type u) (Γ : Type v) [AddCommMonoid S] [AddCommMonoid Γ]
    extends GammaSemiring S Γ where
  /-- Commutativity in the outer $S$-arguments at a fixed parameter $\alpha \in \Gamma$. -/
  gmul_comm (a : S) (α : Γ) (b : S) : gmul a α b = gmul b α a

/-- An additive-group binary $\Gamma$-semiring is a binary $\Gamma$-semiring whose carrier $S$
is an additive commutative group while $\Gamma$ remains an additive commutative monoid. -/
class AddGroupGammaSemiring (S : Type u) (Γ : Type v) [AddCommGroup S] [AddCommMonoid Γ]
    extends GammaSemiring S Γ

/-- A commutative additive-group binary $\Gamma$-semiring is a commutative binary $\Gamma$-semiring
whose carrier $S$ is an additive commutative group while $\Gamma$ remains an additive commutative
monoid. -/
class CommAddGroupGammaSemiring (S : Type u) (Γ : Type v) [AddCommGroup S] [AddCommMonoid Γ]
    extends CommGammaSemiring S Γ

namespace CommAddGroupGammaSemiring

/-- Every commutative additive-group binary $\Gamma$-semiring is canonically an additive-group
binary $\Gamma$-semiring. -/
instance (priority := 100) toAddGroupGammaSemiring {S : Type u} {Γ : Type v} [AddCommGroup S]
    [AddCommMonoid Γ] [s : CommAddGroupGammaSemiring S Γ] :
    AddGroupGammaSemiring S Γ := { s with }

end CommAddGroupGammaSemiring

end CoreHierarchy

namespace GammaSemiring

section MidAddHom

variable {S : Type*} [AddCommMonoid S]

/-- Middle-slot $\Gamma$-multiplication $\alpha \mapsto a \alpha b$ as an `AddMonoidHom`. -/
def gmulMidAddHom (Γ : Type*) [AddCommMonoid Γ] [GammaSemiring S Γ] (a b : S) : Γ →+ S where
  toFun α := gmul a α b
  map_zero' := gmul_zero_mid a b
  map_add' α₁ α₂ := gmul_add_mid a α₁ α₂ b

/-- Definitional unfolding of `GammaSemiring.gmulMidAddHom`. -/
theorem gmulMidAddHom_def (Γ : Type*) [AddCommMonoid Γ] [GammaSemiring S Γ] (a b : S) :
    gmulMidAddHom Γ a b =
      { toFun := fun α ↦ gmul a α b, map_zero' := gmul_zero_mid a b,
        map_add' := fun α₁ α₂ ↦ gmul_add_mid a α₁ α₂ b } := rfl

/-- Evaluation of `GammaSemiring.gmulMidAddHom` computes $a \alpha b$. -/
@[simp, grind =] lemma gmulMidAddHom_apply {Γ : Type*} [AddCommMonoid Γ] [GammaSemiring S Γ]
    (a b : S) (α : Γ) : gmulMidAddHom Γ a b α = gmul a α b := rfl

end MidAddHom

section SemiringLaws

variable {S : Type*} {Γ : Type*} [AddCommMonoid S] [AddCommMonoid Γ] [GammaSemiring S Γ]

/-- Left-slot $\Gamma$-multiplication $a \mapsto a \alpha b$ as an additive endomorphism. -/
def gmulLeftAddHom (α : Γ) (b : S) : S →+ S where
  toFun a := gmul a α b
  map_zero' := zero_gmul α b
  map_add' a₁ a₂ := gmul_add_left a₁ a₂ α b

/-- Definitional unfolding of `GammaSemiring.gmulLeftAddHom`. -/
theorem gmulLeftAddHom_def (α : Γ) (b : S) : gmulLeftAddHom α b =
    { toFun := fun a ↦ gmul a α b, map_zero' := zero_gmul α b,
      map_add' := fun a₁ a₂ ↦ gmul_add_left a₁ a₂ α b } := rfl

/-- Evaluation of `GammaSemiring.gmulLeftAddHom` computes $a \alpha b$. -/
@[simp, grind =] lemma gmulLeftAddHom_apply (α : Γ) (b a : S) :
    gmulLeftAddHom α b a = gmul a α b := rfl

/-- Right-slot $\Gamma$-multiplication $b \mapsto a \alpha b$ as an additive endomorphism. -/
def gmulRightAddHom (a : S) (α : Γ) : S →+ S where
  toFun b := gmul a α b
  map_zero' := gmul_zero_right a α
  map_add' b₁ b₂ := gmul_add_right a α b₁ b₂

/-- Definitional unfolding of `GammaSemiring.gmulRightAddHom`. -/
theorem gmulRightAddHom_def (a : S) (α : Γ) : gmulRightAddHom a α =
    { toFun := fun b ↦ gmul a α b, map_zero' := gmul_zero_right a α,
      map_add' := fun b₁ b₂ ↦ gmul_add_right a α b₁ b₂ } := rfl

/-- Evaluation of `GammaSemiring.gmulRightAddHom` computes $a \alpha b$. -/
@[simp, grind =] lemma gmulRightAddHom_apply (a : S) (α : Γ) (b : S) :
    gmulRightAddHom a α b = gmul a α b := rfl

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the left slot. -/
@[simp, grind =] theorem nsmul_gmul (n : ℕ) (a : S) (α : Γ) (b : S) :
    gmul (n • a) α b = n • gmul a α b := (gmulLeftAddHom α b).map_nsmul n a

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the middle slot. -/
@[simp, grind =] theorem gmul_nsmul_mid (a : S) (n : ℕ) (α : Γ) (b : S) :
    gmul a (n • α) b = n • gmul a α b := (gmulMidAddHom Γ a b).map_nsmul n α

/-- Natural-number scalar multiples commute with $\Gamma$-multiplication in the right slot. -/
@[simp, grind =] theorem gmul_nsmul_right (a : S) (α : Γ) (n : ℕ) (b : S) :
    gmul a α (n • b) = n • gmul a α b := (gmulRightAddHom a α).map_nsmul n b

/-- Finite sums distribute over $\Gamma$-multiplication in the left slot. -/
theorem sum_gmul {ι : Type*} (s : Finset ι) (f : ι → S) (α : Γ) (b : S) :
    gmul (∑ i ∈ s, f i) α b = ∑ i ∈ s, gmul (f i) α b :=
  map_sum (gmulLeftAddHom α b) f s

/-- Finite sums distribute over $\Gamma$-multiplication in the middle slot. -/
theorem gmul_sum_mid {ι : Type*} (a : S) (s : Finset ι) (f : ι → Γ) (b : S) :
    gmul a (∑ i ∈ s, f i) b = ∑ i ∈ s, gmul a (f i) b :=
  map_sum (gmulMidAddHom Γ a b) f s

/-- Finite sums distribute over $\Gamma$-multiplication in the right slot. -/
theorem gmul_sum_right {ι : Type*} (a : S) (α : Γ) (s : Finset ι) (f : ι → S) :
    gmul a α (∑ i ∈ s, f i) = ∑ i ∈ s, gmul a α (f i) :=
  map_sum (gmulRightAddHom a α) f s

end SemiringLaws

section RingLaws

/-- Negation commutes with $\Gamma$-multiplication in the left $S$-slot. -/
@[simp, grind =] theorem gmul_neg_left {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (a : S) (α : Γ) (b : S) :
    gmul (-a) α b = -gmul a α b := (gmulLeftAddHom α b).map_neg a

/-- Negation commutes with $\Gamma$-multiplication in the right $S$-slot. -/
@[simp, grind =] theorem gmul_neg_right {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (a : S) (α : Γ) (b : S) :
    gmul a α (-b) = -gmul a α b := (gmulRightAddHom a α).map_neg b

/-- Negation commutes with $\Gamma$-multiplication in the middle $\Gamma$-slot when both $S$ and
$\Gamma$ are additive groups. -/
@[simp, grind =] theorem gmul_neg_mid {S Γ : Type*} [AddCommGroup S] [AddCommGroup Γ]
    [GammaSemiring S Γ] (a : S) (α : Γ) (b : S) :
    gmul a (-α) b = -gmul a α b := (gmulMidAddHom Γ a b).map_neg α

/-- Negating both outer operands cancels in a $\Gamma$-product: $(-a)\alpha(-b) = a\alpha b$. -/
theorem gmul_neg_neg {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ] [GammaSemiring S Γ]
    (a : S) (α : Γ) (b : S) : gmul (-a) α (-b) = gmul a α b := by
  simp only [gmul_neg_left, gmul_neg_right, neg_neg]

/-- Subtraction distributes over $\Gamma$-multiplication in the left $S$-slot. -/
@[simp, grind =] theorem gmul_sub_left {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (a₁ a₂ : S) (α : Γ) (b : S) :
    gmul (a₁ - a₂) α b = gmul a₁ α b - gmul a₂ α b :=
  (gmulLeftAddHom α b).map_sub a₁ a₂

/-- Subtraction distributes over $\Gamma$-multiplication in the right $S$-slot. -/
@[simp, grind =] theorem gmul_sub_right {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (a : S) (α : Γ) (b₁ b₂ : S) :
    gmul a α (b₁ - b₂) = gmul a α b₁ - gmul a α b₂ :=
  (gmulRightAddHom a α).map_sub b₁ b₂

/-- Subtraction distributes over $\Gamma$-multiplication in the middle $\Gamma$-slot when both
$S$ and $\Gamma$ are additive groups. -/
@[simp, grind =] theorem gmul_sub_mid {S Γ : Type*} [AddCommGroup S] [AddCommGroup Γ]
    [GammaSemiring S Γ] (a : S) (α₁ α₂ : Γ) (b : S) :
    gmul a (α₁ - α₂) b = gmul a α₁ b - gmul a α₂ b :=
  (gmulMidAddHom Γ a b).map_sub α₁ α₂

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the left $S$-slot. -/
@[simp, grind =] theorem zsmul_gmul {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (n : ℤ) (a : S) (α : Γ) (b : S) :
    gmul (n • a) α b = n • gmul a α b := (gmulLeftAddHom α b).map_zsmul n a

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the right $S$-slot. -/
@[simp, grind =] theorem gmul_zsmul_right {S Γ : Type*} [AddCommGroup S] [AddCommMonoid Γ]
    [GammaSemiring S Γ] (a : S) (α : Γ) (n : ℤ) (b : S) :
    gmul a α (n • b) = n • gmul a α b := (gmulRightAddHom a α).map_zsmul n b

/-- Integer scalar multiples commute with $\Gamma$-multiplication in the middle $\Gamma$-slot
when both $S$ and $\Gamma$ are additive groups. -/
@[simp, grind =] theorem gmul_zsmul_mid {S Γ : Type*} [AddCommGroup S] [AddCommGroup Γ]
    [GammaSemiring S Γ] (a : S) (n : ℤ) (α : Γ) (b : S) :
    gmul a (n • α) b = n • gmul a α b := (gmulMidAddHom Γ a b).map_zsmul n α

end RingLaws

end GammaSemiring

section Morphisms

/-- Bundled homomorphism $(f, \varphi) : (S, \Gamma) \to (S', \Gamma')$ between binary
$\Gamma$-semirings, coupling additive monoid homomorphisms $f : S \to_+ S'$ and
$\varphi : \Gamma \to_+ \Gamma'$ compatible with the binary $\Gamma$-product. -/
structure GammaSemiringHom (S : Type*) (Γ : Type*) (S' : Type*) (Γ' : Type*)
    [AddCommMonoid S] [AddCommMonoid Γ] [AddCommMonoid S'] [AddCommMonoid Γ']
    [GammaSemiring S Γ] [GammaSemiring S' Γ'] where
  /-- Underlying additive monoid homomorphism on the carrier. -/
  toFun : S →+ S'
  /-- Underlying additive monoid homomorphism on the parameter monoid. -/
  toParam : Γ →+ Γ'
  /-- Compatibility with the binary $\Gamma$-product across `(toFun, toParam)`. -/
  map_gmul' : ∀ (a : S) (α : Γ) (b : S),
    toFun (GammaSemiring.gmul a α b) =
      GammaSemiring.gmul (toFun a) (toParam α) (toFun b)

namespace GammaSemiringHom

section BasicHom

variable {S Γ S' Γ' S'' Γ'' : Type*}
  [AddCommMonoid S] [AddCommMonoid Γ] [AddCommMonoid S'] [AddCommMonoid Γ']
  [AddCommMonoid S''] [AddCommMonoid Γ'']
  [GammaSemiring S Γ] [GammaSemiring S' Γ'] [GammaSemiring S'' Γ'']

-- Only `CoeFun` (not `FunLike`) holds because distinct `toParam` maps can share the same `toFun`.
/-- Coercion of a `GammaSemiringHom` to its underlying carrier map $S \to S'$. -/
instance instCoeFun : CoeFun (GammaSemiringHom S Γ S' Γ') (fun _ ↦ S → S') where
  coe f := f.toFun

/-- Coercion of `GammaSemiringHom.mk f g h` agrees with `f`. -/
lemma coe_mk (f : S →+ S') (g : Γ →+ Γ') (h) :
    ⇑(GammaSemiringHom.mk f g h) = f := rfl

/-- Parameter component of `GammaSemiringHom.mk f g h` is `g`. -/
lemma toParam_mk (f : S →+ S') (g : Γ →+ Γ') (h) :
    (GammaSemiringHom.mk f g h).toParam = g := rfl

/-- Two binary $\Gamma$-semiring homomorphisms are equal iff they agree on both the carrier and
the parameter monoid. -/
@[ext] theorem ext {f g : GammaSemiringHom S Γ S' Γ'}
    (h₁ : ∀ x, f x = g x) (h₂ : ∀ α, f.toParam α = g.toParam α) : f = g := by
  cases f; cases g; congr
  · exact DFunLike.ext _ _ h₁
  · exact DFunLike.ext _ _ h₂

/-- A `GammaSemiringHom` preserves zero on the carrier. -/
@[simp, grind =] lemma map_zero (f : GammaSemiringHom S Γ S' Γ') : f 0 = 0 := f.toFun.map_zero

/-- A `GammaSemiringHom` preserves addition on the carrier. -/
@[simp, grind =] lemma map_add (f : GammaSemiringHom S Γ S' Γ') (a b : S) :
    f (a + b) = f a + f b := f.toFun.map_add a b

/-- A `GammaSemiringHom` preserves $\mathbb{N}$-scalar multiplication on the carrier. -/
@[simp, grind =] lemma map_nsmul (f : GammaSemiringHom S Γ S' Γ') (n : ℕ) (a : S) :
    f (n • a) = n • f a := f.toFun.map_nsmul n a

/-- A `GammaSemiringHom` preserves finite sums on the carrier. -/
lemma map_sum {ι : Type*} (f : GammaSemiringHom S Γ S' Γ') (s : Finset ι) (g : ι → S) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := _root_.map_sum f.toFun g s

/-- Every `GammaSemiringHom` preserves the binary $\Gamma$-product. -/
@[simp, grind =] theorem map_gmul (f : GammaSemiringHom S Γ S' Γ') (a : S) (α : Γ) (b : S) :
    f (GammaSemiring.gmul a α b) = GammaSemiring.gmul (f a) (f.toParam α) (f b) :=
  f.map_gmul' a α b

variable (S Γ) in
/-- Identity homomorphism on a binary $\Gamma$-semiring $(S, \Gamma)$. -/
def id : GammaSemiringHom S Γ S Γ where
  toFun := AddMonoidHom.id S
  toParam := AddMonoidHom.id Γ
  map_gmul' _ _ _ := rfl

variable (S Γ) in
/-- Definitional unfolding of `GammaSemiringHom.id`. -/
theorem id_def : id S Γ =
    { toFun := AddMonoidHom.id S, toParam := AddMonoidHom.id Γ,
      map_gmul' := fun _ _ _ ↦ rfl } := rfl

/-- Evaluation of `GammaSemiringHom.id` is the identity map on $S$. -/
@[simp, grind =] lemma id_apply (a : S) : GammaSemiringHom.id S Γ a = a := rfl

/-- Parameter component of `GammaSemiringHom.id` is `AddMonoidHom.id Γ`. -/
@[simp, grind =] lemma toParam_id : (GammaSemiringHom.id S Γ).toParam = AddMonoidHom.id Γ := rfl

/-- Composition of binary $\Gamma$-semiring homomorphisms. -/
def comp (g : GammaSemiringHom S' Γ' S'' Γ'') (f : GammaSemiringHom S Γ S' Γ') :
    GammaSemiringHom S Γ S'' Γ'' where
  toFun := g.toFun.comp f.toFun
  toParam := g.toParam.comp f.toParam
  map_gmul' a α b := by
    simp only [AddMonoidHom.comp_apply, map_gmul]

/-- Definitional unfolding of `GammaSemiringHom.comp`. -/
theorem comp_def (g : GammaSemiringHom S' Γ' S'' Γ'') (f : GammaSemiringHom S Γ S' Γ') :
    g.comp f =
      { toFun := g.toFun.comp f.toFun, toParam := g.toParam.comp f.toParam,
        map_gmul' := fun a α b ↦ by
          simp only [AddMonoidHom.comp_apply, map_gmul] } := rfl

/-- Evaluation of `GammaSemiringHom.comp` applies `f` then `g`. -/
@[simp, grind =] lemma comp_apply (g : GammaSemiringHom S' Γ' S'' Γ'')
    (f : GammaSemiringHom S Γ S' Γ') (a : S) : g.comp f a = g (f a) := rfl

/-- Parameter component of `GammaSemiringHom.comp` is `g.toParam.comp f.toParam`. -/
@[simp, grind =] lemma toParam_comp (g : GammaSemiringHom S' Γ' S'' Γ'')
    (f : GammaSemiringHom S Γ S' Γ') : (g.comp f).toParam = g.toParam.comp f.toParam := rfl

/-- Right identity law for composition with `GammaSemiringHom.id`. -/
@[simp, grind =] lemma comp_id (f : GammaSemiringHom S Γ S' Γ') :
    f.comp (id S Γ) = f := by ext <;> rfl

/-- Left identity law for composition with `GammaSemiringHom.id`. -/
@[simp, grind =] lemma id_comp (f : GammaSemiringHom S Γ S' Γ') :
    (id S' Γ').comp f = f := by ext <;> rfl

/-- Composition of binary $\Gamma$-semiring homomorphisms is associative. -/
theorem comp_assoc {S₃ Γ₃ : Type*} [AddCommMonoid S₃] [AddCommMonoid Γ₃] [GammaSemiring S₃ Γ₃]
    (h : GammaSemiringHom S'' Γ'' S₃ Γ₃) (g : GammaSemiringHom S' Γ' S'' Γ'')
    (f : GammaSemiringHom S Γ S' Γ') : (h.comp g).comp f = h.comp (g.comp f) := rfl

end BasicHom

section GroupHom

variable {S Γ S' Γ' : Type*} [AddCommGroup S] [AddCommMonoid Γ]
  [AddCommGroup S'] [AddCommMonoid Γ'] [GammaSemiring S Γ] [GammaSemiring S' Γ']

/-- A `GammaSemiringHom` between $\Gamma$-semirings with additive group structures preserves
negation on the carrier. -/
@[simp, grind =] lemma map_neg (f : GammaSemiringHom S Γ S' Γ') (a : S) :
    f (-a) = -f a := f.toFun.map_neg a

/-- A `GammaSemiringHom` between $\Gamma$-semirings with additive group structures preserves
subtraction on the carrier. -/
@[simp, grind =] lemma map_sub (f : GammaSemiringHom S Γ S' Γ') (a b : S) :
    f (a - b) = f a - f b := f.toFun.map_sub a b

/-- A `GammaSemiringHom` between $\Gamma$-semirings with additive group structures preserves
$\mathbb{Z}$-scalar multiplication on the carrier. -/
@[simp, grind =] lemma map_zsmul (f : GammaSemiringHom S Γ S' Γ') (n : ℤ) (a : S) :
    f (n • a) = n • f a := f.toFun.map_zsmul n a

end GroupHom

end GammaSemiringHom

/-- Bundled isomorphism $(e, \psi) : (S, \Gamma) \xrightarrow{\sim} (S', \Gamma')$ between binary
$\Gamma$-semirings, pairing additive isomorphisms $e : S \simeq_+ S'$ and
$\psi : \Gamma \simeq_+ \Gamma'$ compatible with the binary $\Gamma$-product. -/
structure GammaSemiringEquiv (S : Type*) (Γ : Type*) (S' : Type*) (Γ' : Type*)
    [AddCommMonoid S] [AddCommMonoid Γ] [AddCommMonoid S'] [AddCommMonoid Γ']
    [GammaSemiring S Γ] [GammaSemiring S' Γ'] where
  /-- Underlying additive isomorphism on the carrier. -/
  toEquiv : S ≃+ S'
  /-- Underlying additive isomorphism on the parameter monoid. -/
  toParamEquiv : Γ ≃+ Γ'
  /-- Compatibility of the forward maps with the binary $\Gamma$-product. -/
  map_gmul' : ∀ (a : S) (α : Γ) (b : S),
    toEquiv (GammaSemiring.gmul a α b) =
      GammaSemiring.gmul (toEquiv a) (toParamEquiv α) (toEquiv b)

namespace GammaSemiringEquiv

section BasicEquiv

variable {S Γ S' Γ' S'' Γ'' : Type*}
  [AddCommMonoid S] [AddCommMonoid Γ] [AddCommMonoid S'] [AddCommMonoid Γ']
  [AddCommMonoid S''] [AddCommMonoid Γ'']
  [GammaSemiring S Γ] [GammaSemiring S' Γ'] [GammaSemiring S'' Γ'']

-- Only `CoeFun` holds (not `EquivLike`) since distinct `toParamEquiv` share `toEquiv`.
/-- Coercion of a `GammaSemiringEquiv` to its underlying carrier map $S \to S'$. -/
instance instCoeFun : CoeFun (GammaSemiringEquiv S Γ S' Γ') (fun _ ↦ S → S') where
  coe e := e.toEquiv

/-- Coercion of `GammaSemiringEquiv.mk f g h` agrees with `f`. -/
lemma coe_mk (f : S ≃+ S') (g : Γ ≃+ Γ') (h) :
    ⇑(GammaSemiringEquiv.mk f g h) = f := rfl

/-- Parameter isomorphism of `GammaSemiringEquiv.mk f g h` is `g`. -/
lemma toParamEquiv_mk (f : S ≃+ S') (g : Γ ≃+ Γ') (h) :
    (GammaSemiringEquiv.mk f g h).toParamEquiv = g := rfl

/-- Two binary $\Gamma$-semiring isomorphisms are equal iff they agree on both the carrier and
the parameter monoid. -/
@[ext] theorem ext {e₁ e₂ : GammaSemiringEquiv S Γ S' Γ'}
    (h₁ : ∀ x, e₁ x = e₂ x) (h₂ : ∀ α, e₁.toParamEquiv α = e₂.toParamEquiv α) : e₁ = e₂ := by
  cases e₁; cases e₂; congr
  · exact DFunLike.ext _ _ h₁
  · exact DFunLike.ext _ _ h₂

/-- The carrier map of a `GammaSemiringEquiv` is injective. -/
theorem injective (e : GammaSemiringEquiv S Γ S' Γ') : Function.Injective e :=
  e.toEquiv.injective

/-- The carrier map of a `GammaSemiringEquiv` is surjective. -/
theorem surjective (e : GammaSemiringEquiv S Γ S' Γ') : Function.Surjective e :=
  e.toEquiv.surjective

/-- The carrier map of a `GammaSemiringEquiv` is bijective. -/
theorem bijective (e : GammaSemiringEquiv S Γ S' Γ') : Function.Bijective e :=
  e.toEquiv.bijective

/-- A `GammaSemiringEquiv` preserves zero on the carrier. -/
@[simp, grind =] lemma map_zero (e : GammaSemiringEquiv S Γ S' Γ') : e 0 = 0 := e.toEquiv.map_zero

/-- A `GammaSemiringEquiv` preserves addition on the carrier. -/
@[simp, grind =] lemma map_add (e : GammaSemiringEquiv S Γ S' Γ') (a b : S) :
    e (a + b) = e a + e b := e.toEquiv.map_add a b

/-- A `GammaSemiringEquiv` preserves $\mathbb{N}$-scalar multiplication on the carrier. -/
@[simp, grind =] lemma map_nsmul (e : GammaSemiringEquiv S Γ S' Γ') (n : ℕ) (a : S) :
    e (n • a) = n • e a := _root_.map_nsmul e.toEquiv n a

/-- A `GammaSemiringEquiv` preserves finite sums on the carrier. -/
lemma map_sum {ι : Type*} (e : GammaSemiringEquiv S Γ S' Γ') (s : Finset ι) (g : ι → S) :
    e (∑ i ∈ s, g i) = ∑ i ∈ s, e (g i) := _root_.map_sum e.toEquiv g s

/-- Every `GammaSemiringEquiv` preserves the binary $\Gamma$-product. -/
@[simp, grind =] theorem map_gmul (e : GammaSemiringEquiv S Γ S' Γ') (a : S) (α : Γ) (b : S) :
    e (GammaSemiring.gmul a α b) = GammaSemiring.gmul (e a) (e.toParamEquiv α) (e b) :=
  e.map_gmul' a α b

/-- Underlying `GammaSemiringHom` of a `GammaSemiringEquiv`. -/
def toGammaSemiringHom (e : GammaSemiringEquiv S Γ S' Γ') : GammaSemiringHom S Γ S' Γ' where
  toFun := e.toEquiv.toAddMonoidHom
  toParam := e.toParamEquiv.toAddMonoidHom
  map_gmul' := e.map_gmul'

/-- Definitional unfolding of `GammaSemiringEquiv.toGammaSemiringHom`. -/
theorem toGammaSemiringHom_def (e : GammaSemiringEquiv S Γ S' Γ') :
    e.toGammaSemiringHom =
      { toFun := e.toEquiv.toAddMonoidHom, toParam := e.toParamEquiv.toAddMonoidHom,
        map_gmul' := e.map_gmul' } := rfl

/-- Evaluation of `GammaSemiringEquiv.toGammaSemiringHom` agrees with `e`. -/
@[simp, grind =] lemma toGammaSemiringHom_apply (e : GammaSemiringEquiv S Γ S' Γ') (a : S) :
    e.toGammaSemiringHom a = e a := rfl

/-- Parameter homomorphism of `GammaSemiringEquiv.toGammaSemiringHom` is
`e.toParamEquiv.toAddMonoidHom`. -/
@[simp, grind =] lemma toParam_toGammaSemiringHom (e : GammaSemiringEquiv S Γ S' Γ') :
    e.toGammaSemiringHom.toParam = e.toParamEquiv.toAddMonoidHom := rfl

variable (S Γ) in
/-- Identity isomorphism on a binary $\Gamma$-semiring $(S, \Gamma)$. -/
def refl : GammaSemiringEquiv S Γ S Γ where
  toEquiv := AddEquiv.refl S
  toParamEquiv := AddEquiv.refl Γ
  map_gmul' _ _ _ := rfl

variable (S Γ) in
/-- Definitional unfolding of `GammaSemiringEquiv.refl`. -/
theorem refl_def : refl S Γ =
    { toEquiv := AddEquiv.refl S, toParamEquiv := AddEquiv.refl Γ,
      map_gmul' := fun _ _ _ ↦ rfl } := rfl

/-- Evaluation of `GammaSemiringEquiv.refl` is the identity map on $S$. -/
@[simp, grind =] lemma refl_apply (a : S) : refl S Γ a = a := rfl

/-- Parameter isomorphism of `GammaSemiringEquiv.refl` is `AddEquiv.refl Γ`. -/
@[simp, grind =] lemma toParamEquiv_refl : (refl S Γ).toParamEquiv = AddEquiv.refl Γ := rfl

/-- Inverse of a binary $\Gamma$-semiring isomorphism. -/
def symm (e : GammaSemiringEquiv S Γ S' Γ') : GammaSemiringEquiv S' Γ' S Γ where
  toEquiv := e.toEquiv.symm
  toParamEquiv := e.toParamEquiv.symm
  map_gmul' x β y := e.toEquiv.injective <| by
    have hS (u : S') : e.toEquiv (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have hΓ (δ : Γ') : e.toParamEquiv (e.toParamEquiv.symm δ) = δ :=
      e.toParamEquiv.apply_symm_apply δ
    have hR : e.toEquiv (GammaSemiring.gmul (e.toEquiv.symm x) (e.toParamEquiv.symm β)
        (e.toEquiv.symm y)) = GammaSemiring.gmul x β y := by
      rw [e.map_gmul', hS, hS, hΓ]
    exact (hS _).trans hR.symm

/-- Definitional unfolding of `GammaSemiringEquiv.symm`. -/
theorem symm_def (e : GammaSemiringEquiv S Γ S' Γ') :
    e.symm =
      { toEquiv := e.toEquiv.symm, toParamEquiv := e.toParamEquiv.symm,
        map_gmul' := fun x β y ↦ e.toEquiv.injective <| by
          have hS (u : S') : e.toEquiv (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
          have hΓ (δ : Γ') : e.toParamEquiv (e.toParamEquiv.symm δ) = δ :=
            e.toParamEquiv.apply_symm_apply δ
          have hR : e.toEquiv (GammaSemiring.gmul (e.toEquiv.symm x) (e.toParamEquiv.symm β)
              (e.toEquiv.symm y)) = GammaSemiring.gmul x β y := by
            rw [e.map_gmul', hS, hS, hΓ]
          exact (hS _).trans hR.symm } := rfl

/-- Left inverse cancellation on the carrier: `e.symm (e a) = a`. -/
@[simp, grind =] lemma symm_apply_apply (e : GammaSemiringEquiv S Γ S' Γ') (a : S) :
    e.symm (e a) = a := e.toEquiv.symm_apply_apply a

/-- Right inverse cancellation on the carrier: `e (e.symm b) = b`. -/
@[simp, grind =] lemma apply_symm_apply (e : GammaSemiringEquiv S Γ S' Γ') (b : S') :
    e (e.symm b) = b := e.toEquiv.apply_symm_apply b

/-- Parameter isomorphism of `e.symm` equals `e.toParamEquiv.symm`. -/
theorem toParamEquiv_symm (e : GammaSemiringEquiv S Γ S' Γ') :
    e.symm.toParamEquiv = e.toParamEquiv.symm := rfl

/-- Application of `e.symm.toParamEquiv` equals application of `e.toParamEquiv.symm`. -/
@[simp, grind =] lemma toParamEquiv_symm_apply (e : GammaSemiringEquiv S Γ S' Γ') (β : Γ') :
    e.symm.toParamEquiv β = e.toParamEquiv.symm β := rfl

/-- Taking the inverse of `GammaSemiringEquiv.symm` twice recovers `e`. -/
@[simp, grind =] lemma symm_symm (e : GammaSemiringEquiv S Γ S' Γ') : e.symm.symm = e := by
  ext <;> rfl

/-- The inverse of `GammaSemiringEquiv.refl` is itself. -/
@[simp, grind =] lemma symm_refl : (refl S Γ).symm = refl S Γ := by ext <;> rfl

/-- Transitive composition of binary $\Gamma$-semiring isomorphisms. -/
def trans (e₁ : GammaSemiringEquiv S Γ S' Γ') (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') :
    GammaSemiringEquiv S Γ S'' Γ'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  toParamEquiv := e₁.toParamEquiv.trans e₂.toParamEquiv
  map_gmul' a α b := by
    simp only [AddEquiv.trans_apply, map_gmul]

/-- Definitional unfolding of `GammaSemiringEquiv.trans`. -/
theorem trans_def (e₁ : GammaSemiringEquiv S Γ S' Γ') (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') :
    e₁.trans e₂ =
      { toEquiv := e₁.toEquiv.trans e₂.toEquiv,
        toParamEquiv := e₁.toParamEquiv.trans e₂.toParamEquiv,
        map_gmul' := fun a α b ↦ by
          simp only [AddEquiv.trans_apply, map_gmul] } := rfl

/-- Forward evaluation of `GammaSemiringEquiv.trans` applies `e₁` then `e₂`. -/
@[simp, grind =] lemma trans_apply (e₁ : GammaSemiringEquiv S Γ S' Γ')
    (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') (a : S) : e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Inverse evaluation of `GammaSemiringEquiv.trans` applies `e₂.symm` then `e₁.symm`. -/
@[simp, grind =] lemma symm_trans_apply (e₁ : GammaSemiringEquiv S Γ S' Γ')
    (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') (c : S'') :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Parameter isomorphism of `e₁.trans e₂` equals `e₁.toParamEquiv.trans e₂.toParamEquiv`. -/
theorem toParamEquiv_trans (e₁ : GammaSemiringEquiv S Γ S' Γ')
    (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') :
    (e₁.trans e₂).toParamEquiv = e₁.toParamEquiv.trans e₂.toParamEquiv := rfl

/-- Parameter evaluation of `e₁.trans e₂` applies `e₁.toParamEquiv` then `e₂.toParamEquiv`. -/
@[simp, grind =] lemma toParamEquiv_trans_apply (e₁ : GammaSemiringEquiv S Γ S' Γ')
    (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') (α : Γ) :
    (e₁.trans e₂).toParamEquiv α = e₂.toParamEquiv (e₁.toParamEquiv α) := rfl

/-- Underlying homomorphism of `GammaSemiringEquiv.refl` is `GammaSemiringHom.id`. -/
@[simp, grind =] lemma toGammaSemiringHom_refl :
    (refl S Γ).toGammaSemiringHom = GammaSemiringHom.id S Γ := rfl

/-- Underlying homomorphism of `GammaSemiringEquiv.trans` is the composite homomorphism. -/
@[simp, grind =] lemma toGammaSemiringHom_trans (e₁ : GammaSemiringEquiv S Γ S' Γ')
    (e₂ : GammaSemiringEquiv S' Γ' S'' Γ'') :
    (e₁.trans e₂).toGammaSemiringHom = e₂.toGammaSemiringHom.comp e₁.toGammaSemiringHom := rfl

/-- Composing `e.symm.toGammaSemiringHom` after `e.toGammaSemiringHom` is the identity. -/
@[simp, grind =] lemma symm_comp_toGammaSemiringHom (e : GammaSemiringEquiv S Γ S' Γ') :
    e.symm.toGammaSemiringHom.comp e.toGammaSemiringHom = GammaSemiringHom.id S Γ := by
  ext <;> simp

/-- Composing `e.toGammaSemiringHom` after `e.symm.toGammaSemiringHom` is the identity. -/
@[simp, grind =] lemma toGammaSemiringHom_comp_symm (e : GammaSemiringEquiv S Γ S' Γ') :
    e.toGammaSemiringHom.comp e.symm.toGammaSemiringHom = GammaSemiringHom.id S' Γ' := by
  ext <;> simp

/-- Every `GammaSemiringHom` that is bijective on both the carrier and the parameter monoid
promotes canonically to a `GammaSemiringEquiv`. -/
noncomputable def ofBijective (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) :
    GammaSemiringEquiv S Γ S' Γ' where
  toEquiv := AddEquiv.ofBijective f.toFun hf
  toParamEquiv := AddEquiv.ofBijective f.toParam hfΓ
  map_gmul' := f.map_gmul'

/-- Definitional unfolding of `GammaSemiringEquiv.ofBijective`. -/
theorem ofBijective_def (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) :
    ofBijective f hf hfΓ =
      { toEquiv := AddEquiv.ofBijective f.toFun hf,
        toParamEquiv := AddEquiv.ofBijective f.toParam hfΓ,
        map_gmul' := f.map_gmul' } := rfl

/-- Forward carrier evaluation of `GammaSemiringEquiv.ofBijective` agrees with `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) (a : S) :
    ofBijective f hf hfΓ a = f a := rfl

/-- Forward parameter evaluation of `GammaSemiringEquiv.ofBijective` agrees with `f.toParam`. -/
@[simp, grind =] theorem toParamEquiv_ofBijective_apply (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) (α : Γ) :
    (ofBijective f hf hfΓ).toParamEquiv α = f.toParam α := rfl

/-- Applying `f` after `(ofBijective f hf hfΓ).symm` recovers the target element. -/
@[simp, grind =] theorem apply_ofBijective_symm_apply (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) (b : S') :
    f ((ofBijective f hf hfΓ).symm b) = b :=
  (ofBijective f hf hfΓ).apply_symm_apply b

/-- Applying `(ofBijective f hf hfΓ).symm` after `f` recovers the source element. -/
@[simp, grind =] theorem ofBijective_symm_apply_apply (f : GammaSemiringHom S Γ S' Γ')
    (hf : Function.Bijective f) (hfΓ : Function.Bijective f.toParam) (a : S) :
    (ofBijective f hf hfΓ).symm (f a) = a :=
  (ofBijective f hf hfΓ).symm_apply_apply a

end BasicEquiv

section GroupEquiv

variable {S Γ S' Γ' : Type*} [AddCommGroup S] [AddCommMonoid Γ]
  [AddCommGroup S'] [AddCommMonoid Γ'] [GammaSemiring S Γ] [GammaSemiring S' Γ']

/-- A `GammaSemiringEquiv` between $\Gamma$-semirings with additive group structures preserves
negation on the carrier. -/
@[simp, grind =] lemma map_neg (e : GammaSemiringEquiv S Γ S' Γ') (a : S) :
    e (-a) = -e a := e.toEquiv.map_neg a

/-- A `GammaSemiringEquiv` between $\Gamma$-semirings with additive group structures preserves
subtraction on the carrier. -/
@[simp, grind =] lemma map_sub (e : GammaSemiringEquiv S Γ S' Γ') (a b : S) :
    e (a - b) = e a - e b := e.toEquiv.map_sub a b

/-- A `GammaSemiringEquiv` between $\Gamma$-semirings with additive group structures preserves
$\mathbb{Z}$-scalar multiplication on the carrier. -/
@[simp, grind =] lemma map_zsmul (e : GammaSemiringEquiv S Γ S' Γ') (n : ℤ) (a : S) :
    e (n • a) = n • e a := _root_.map_zsmul e.toEquiv n a

end GroupEquiv

end GammaSemiringEquiv

end Morphisms

section MulGammaCarrier

/-- Type wrapper $M(S)$ equipping an ordinary binary semiring or ring $S$ with its canonical
self-parameterized binary $\Gamma$-semiring structure $(a, \alpha, b) \mapsto a \alpha b$. -/
@[ext] structure MulGamma (S : Type*) where
  /-- Underlying element of $S$. -/
  toMul : S

namespace MulGamma

variable {S : Type*}

/-- Decidable equality on `MulGamma S` transported from $S$. -/
@[instance_reducible] def instDecidableEq [DecidableEq S] : DecidableEq (MulGamma S) :=
  fun x y ↦ decidable_of_iff (x.toMul = y.toMul) MulGamma.ext_iff.symm

attribute [instance] instDecidableEq

/-- `MulGamma S` is inhabited whenever $S$ is inhabited. -/
instance instInhabited [Inhabited S] : Inhabited (MulGamma S) := ⟨⟨default⟩⟩

/-- Zero element of `MulGamma S`. -/
instance instZero [Zero S] : Zero (MulGamma S) := ⟨⟨0⟩⟩

/-- Multiplicative unit element $[1] \in M(S)$ on `MulGamma S`. -/
instance instOne [One S] : One (MulGamma S) := ⟨⟨1⟩⟩

/-- Coordinatewise addition on `MulGamma S`. -/
instance instAdd [Add S] : Add (MulGamma S) := ⟨fun x y ↦ ⟨x.toMul + y.toMul⟩⟩

/-- Coordinatewise negation on `MulGamma S`. -/
instance instNeg [Neg S] : Neg (MulGamma S) := ⟨fun x ↦ ⟨-x.toMul⟩⟩

/-- Coordinatewise subtraction on `MulGamma S`. -/
instance instSub [Sub S] : Sub (MulGamma S) := ⟨fun x y ↦ ⟨x.toMul - y.toMul⟩⟩

/-- Coordinatewise scalar action on `MulGamma S`. -/
instance instSMul {M : Type*} [SMul M S] : SMul M (MulGamma S) := ⟨fun m x ↦ ⟨m • x.toMul⟩⟩

/-- Underlying element of $0$ in `MulGamma S` is $0$. -/
@[simp, grind =] lemma toMul_zero [Zero S] : (0 : MulGamma S).toMul = 0 := rfl

/-- Underlying element of $1$ in `MulGamma S` is $1$. -/
@[simp, grind =] lemma toMul_one [One S] : (1 : MulGamma S).toMul = 1 := rfl

/-- Underlying element of a sum in `MulGamma S` is the sum of underlying elements. -/
@[simp, grind =] lemma toMul_add [Add S] (x y : MulGamma S) :
    (x + y).toMul = x.toMul + y.toMul := rfl

/-- Underlying element of `-x` in `MulGamma S` is `-x.toMul`. -/
@[simp, grind =] lemma toMul_neg [Neg S] (x : MulGamma S) : (-x).toMul = -x.toMul := rfl

/-- Underlying element of a difference in `MulGamma S` is the difference of underlying elements. -/
@[simp, grind =] lemma toMul_sub [Sub S] (x y : MulGamma S) :
    (x - y).toMul = x.toMul - y.toMul := rfl

/-- Underlying element of a scalar multiple in `MulGamma S` is the scalar multiple of the
underlying element. -/
@[simp, grind =] lemma toMul_smul {M : Type*} [SMul M S] (m : M) (x : MulGamma S) :
    (m • x).toMul = m • x.toMul := rfl

/-- Canonical additive equivalence $S \simeq_+ M(S)$ for `MulGamma S`. -/
def ofMul [Add S] : S ≃+ MulGamma S where
  toFun s := ⟨s⟩
  invFun x := x.toMul
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `MulGamma.ofMul`. -/
theorem ofMul_def [Add S] : (ofMul : S ≃+ MulGamma S) =
    { toFun := fun s ↦ ⟨s⟩, invFun := fun x ↦ x.toMul,
      left_inv := fun _ ↦ rfl, right_inv := fun x ↦ by cases x; rfl,
      map_add' := fun _ _ ↦ rfl } := rfl

/-- Underlying element of `MulGamma.ofMul s` is `s`. -/
@[simp, grind =] lemma toMul_ofMul [Add S] (s : S) : (ofMul s).toMul = s := rfl

/-- Applying `MulGamma.ofMul` to `x.toMul` recovers `x`. -/
@[simp, grind =] lemma ofMul_toMul [Add S] (x : MulGamma S) : ofMul x.toMul = x := rfl

/-- Inverse of `MulGamma.ofMul` extracts the underlying element `toMul`. -/
@[simp, grind =] lemma ofMul_symm_apply [Add S] (x : MulGamma S) :
    (ofMul : S ≃+ MulGamma S).symm x = x.toMul := rfl

/-- `MulGamma S` is a subsingleton whenever $S$ is a subsingleton. -/
instance instSubsingleton [Subsingleton S] : Subsingleton (MulGamma S) :=
  ⟨fun x y ↦ MulGamma.ext (Subsingleton.elim x.toMul y.toMul)⟩

/-- `MulGamma S` is nontrivial whenever $S$ is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (MulGamma S) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg MulGamma.toMul h)⟩⟩

/-- Finite enumeration on `MulGamma S` transported from $S$. -/
instance instFintype [Fintype S] : Fintype (MulGamma S) :=
  Fintype.ofEquiv S ⟨fun s ↦ ⟨s⟩, MulGamma.toMul, fun _ ↦ rfl, fun x ↦ by cases x; rfl⟩

/-- Finiteness of `MulGamma S` transported from $S$. -/
instance instFinite [Finite S] : Finite (MulGamma S) :=
  Finite.of_equiv S ⟨fun s ↦ ⟨s⟩, MulGamma.toMul, fun _ ↦ rfl, fun x ↦ by cases x; rfl⟩

/-- Additive commutative monoid structure on `MulGamma S` inherited from $S$. -/
instance instAddCommMonoid [AddCommMonoid S] : AddCommMonoid (MulGamma S) where
  add_assoc x y z := MulGamma.ext (add_assoc x.toMul y.toMul z.toMul)
  zero_add x := MulGamma.ext (zero_add x.toMul)
  add_zero x := MulGamma.ext (add_zero x.toMul)
  add_comm x y := MulGamma.ext (add_comm x.toMul y.toMul)
  nsmul n x := n • x
  nsmul_zero x := MulGamma.ext (zero_nsmul x.toMul)
  nsmul_succ n x := MulGamma.ext (succ_nsmul x.toMul n)

/-- Additive commutative group structure on `MulGamma S` inherited from $S$. -/
instance instAddCommGroup [AddCommGroup S] : AddCommGroup (MulGamma S) where
  sub_eq_add_neg x y := MulGamma.ext (sub_eq_add_neg x.toMul y.toMul)
  zsmul n x := n • x
  zsmul_zero' x := MulGamma.ext (zero_zsmul x.toMul)
  zsmul_succ' n x := MulGamma.ext (SubNegMonoid.zsmul_succ' n x.toMul)
  zsmul_neg' n x := MulGamma.ext (SubNegMonoid.zsmul_neg' n x.toMul)
  neg_add_cancel x := MulGamma.ext (neg_add_cancel x.toMul)

/-- Canonical self-parameterized binary $\Gamma$-semiring structure on `MulGamma S` for any
semiring $S$, given by $[a]_{[\alpha]}[b] = [a \alpha b]$. -/
instance instGammaSemiring [Semiring S] : GammaSemiring (MulGamma S) (MulGamma S) where
  gmul a α b := ⟨a.toMul * α.toMul * b.toMul⟩
  gmul_assoc _ _ _ _ _ := MulGamma.ext <| by simp only [mul_assoc]
  gmul_add_left _ _ _ _ := MulGamma.ext <| by simp only [toMul_add, add_mul]
  gmul_add_mid _ _ _ _ := MulGamma.ext <| by simp only [toMul_add, mul_add, add_mul]
  gmul_add_right _ _ _ _ := MulGamma.ext <| by simp only [toMul_add, mul_add]
  zero_gmul _ _ := MulGamma.ext <| by simp
  gmul_zero_mid _ _ := MulGamma.ext <| by simp
  gmul_zero_right _ _ := MulGamma.ext <| by simp

/-- Underlying binary product formula for $\Gamma$-multiplication on `MulGamma S`. -/
@[simp, grind =] lemma toMul_gmul [Semiring S] (a α b : MulGamma S) :
    (GammaSemiring.gmul a α b).toMul = a.toMul * α.toMul * b.toMul := rfl

/-- Evaluation of $\Gamma$-multiplication on `MulGamma.ofMul` elements. -/
@[simp, grind =] lemma ofMul_gmul [Semiring S] (a α b : S) :
    GammaSemiring.gmul (ofMul a) (ofMul α) (ofMul b) = ofMul (a * α * b) := rfl

/-- Canonical self-parameterized commutative binary $\Gamma$-semiring structure on `MulGamma S`
for any commutative semiring $S$. -/
instance instCommGammaSemiring [CommSemiring S] :
    CommGammaSemiring (MulGamma S) (MulGamma S) where
  gmul_comm a α b := MulGamma.ext <| by
    simp only [toMul_gmul]
    calc
      a.toMul * α.toMul * b.toMul = b.toMul * (a.toMul * α.toMul) := mul_comm _ _
      _ = b.toMul * (α.toMul * a.toMul) := by rw [mul_comm a.toMul α.toMul]
      _ = b.toMul * α.toMul * a.toMul := (mul_assoc _ _ _).symm

/-- Canonical self-parameterized additive-group binary $\Gamma$-semiring structure on
`MulGamma S` for any ring $S$. -/
instance instAddGroupGammaSemiring [Ring S] :
    AddGroupGammaSemiring (MulGamma S) (MulGamma S) where

/-- Canonical self-parameterized commutative additive-group binary $\Gamma$-semiring structure on
`MulGamma S` for any commutative ring $S$. -/
instance instCommAddGroupGammaSemiring [CommRing S] :
    CommAddGroupGammaSemiring (MulGamma S) (MulGamma S) where

/-- Functorial action of a semiring homomorphism $f : R \to+* S$ on `MulGamma`. -/
def mapRingHom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    GammaSemiringHom (MulGamma R) (MulGamma R) (MulGamma S) (MulGamma S) where
  toFun :=
    { toFun := fun x ↦ ⟨f x.toMul⟩
      map_zero' := MulGamma.ext f.map_zero
      map_add' := fun x y ↦ MulGamma.ext (f.map_add x.toMul y.toMul) }
  toParam :=
    { toFun := fun x ↦ ⟨f x.toMul⟩
      map_zero' := MulGamma.ext f.map_zero
      map_add' := fun x y ↦ MulGamma.ext (f.map_add x.toMul y.toMul) }
  map_gmul' a α b := MulGamma.ext <| by
    change f (a.toMul * α.toMul * b.toMul) = f a.toMul * f α.toMul * f b.toMul
    simp only [map_mul]

/-- Definitional unfolding of `MulGamma.mapRingHom`. -/
theorem mapRingHom_def {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    mapRingHom f =
      { toFun :=
          { toFun := fun x ↦ ⟨f x.toMul⟩,
            map_zero' := MulGamma.ext f.map_zero,
            map_add' := fun x y ↦ MulGamma.ext (f.map_add x.toMul y.toMul) },
        toParam :=
          { toFun := fun x ↦ ⟨f x.toMul⟩,
            map_zero' := MulGamma.ext f.map_zero,
            map_add' := fun x y ↦ MulGamma.ext (f.map_add x.toMul y.toMul) },
        map_gmul' := fun a α b ↦ MulGamma.ext <| by
          change f (a.toMul * α.toMul * b.toMul) = f a.toMul * f α.toMul * f b.toMul
          simp only [map_mul] } := rfl

/-- Underlying element of `MulGamma.mapRingHom f x` is `f x.toMul`. -/
@[simp, grind =] lemma toMul_mapRingHom {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : MulGamma R) : (mapRingHom f x).toMul = f x.toMul := rfl

/-- Underlying parameter element of `(MulGamma.mapRingHom f).toParam α` is `f α.toMul`. -/
@[simp, grind =] lemma toMul_toParam_mapRingHom {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (α : MulGamma R) : ((mapRingHom f).toParam α).toMul = f α.toMul := rfl

/-- `MulGamma.mapRingHom` sends `RingHom.id` to `GammaSemiringHom.id`. -/
@[simp] theorem mapRingHom_id (R : Type*) [Semiring R] :
    mapRingHom (RingHom.id R) = GammaSemiringHom.id (MulGamma R) (MulGamma R) := by
  ext <;> rfl

/-- `MulGamma.mapRingHom` preserves composition of semiring homomorphisms. -/
theorem mapRingHom_comp {R S U : Type*} [Semiring R] [Semiring S] [Semiring U]
    (g : S →+* U) (f : R →+* S) :
    mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f) := by
  ext <;> rfl

/-- Functorial action of a semiring isomorphism $e : R \simeq+* S$ on `MulGamma`. -/
def mapRingEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    GammaSemiringEquiv (MulGamma R) (MulGamma R) (MulGamma S) (MulGamma S) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.toMul⟩
      invFun := fun y ↦ ⟨e.symm y.toMul⟩
      left_inv := fun x ↦ MulGamma.ext (e.symm_apply_apply x.toMul)
      right_inv := fun y ↦ MulGamma.ext (e.apply_symm_apply y.toMul)
      map_add' := fun x y ↦ MulGamma.ext (e.map_add x.toMul y.toMul) }
  toParamEquiv :=
    { toFun := fun x ↦ ⟨e x.toMul⟩
      invFun := fun y ↦ ⟨e.symm y.toMul⟩
      left_inv := fun x ↦ MulGamma.ext (e.symm_apply_apply x.toMul)
      right_inv := fun y ↦ MulGamma.ext (e.apply_symm_apply y.toMul)
      map_add' := fun x y ↦ MulGamma.ext (e.map_add x.toMul y.toMul) }
  map_gmul' a α b := MulGamma.ext <| by
    change e (a.toMul * α.toMul * b.toMul) = e a.toMul * e α.toMul * e b.toMul
    simp only [map_mul]

/-- Definitional unfolding of `MulGamma.mapRingEquiv`. -/
theorem mapRingEquiv_def {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    mapRingEquiv e =
      { toEquiv :=
          { toFun := fun x ↦ ⟨e x.toMul⟩,
            invFun := fun y ↦ ⟨e.symm y.toMul⟩,
            left_inv := fun x ↦ MulGamma.ext (e.symm_apply_apply x.toMul),
            right_inv := fun y ↦ MulGamma.ext (e.apply_symm_apply y.toMul),
            map_add' := fun x y ↦ MulGamma.ext (e.map_add x.toMul y.toMul) },
        toParamEquiv :=
          { toFun := fun x ↦ ⟨e x.toMul⟩,
            invFun := fun y ↦ ⟨e.symm y.toMul⟩,
            left_inv := fun x ↦ MulGamma.ext (e.symm_apply_apply x.toMul),
            right_inv := fun y ↦ MulGamma.ext (e.apply_symm_apply y.toMul),
            map_add' := fun x y ↦ MulGamma.ext (e.map_add x.toMul y.toMul) },
        map_gmul' := fun a α b ↦ MulGamma.ext <| by
          change e (a.toMul * α.toMul * b.toMul) = e a.toMul * e α.toMul * e b.toMul
          simp only [map_mul] } := rfl

/-- Underlying element of `MulGamma.mapRingEquiv e x` is `e x.toMul`. -/
@[simp, grind =] lemma toMul_mapRingEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : MulGamma R) : (mapRingEquiv e x).toMul = e x.toMul := rfl

/-- Underlying parameter element of `(MulGamma.mapRingEquiv e).toParamEquiv α` is `e α.toMul`. -/
@[simp, grind =] lemma toMul_toParamEquiv_mapRingEquiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (α : MulGamma R) :
    ((mapRingEquiv e).toParamEquiv α).toMul = e α.toMul := rfl

/-- `MulGamma.mapRingEquiv` commutes with taking inverses. -/
@[simp, grind =] lemma mapRingEquiv_symm {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : (mapRingEquiv e).symm = mapRingEquiv e.symm := rfl

/-- `MulGamma.mapRingEquiv` sends `RingEquiv.refl` to `GammaSemiringEquiv.refl`. -/
@[simp] theorem mapRingEquiv_refl (R : Type*) [Semiring R] :
    mapRingEquiv (RingEquiv.refl R) = GammaSemiringEquiv.refl (MulGamma R) (MulGamma R) := by
  ext <;> rfl

/-- `MulGamma.mapRingEquiv` preserves transitive composition of semiring equivalences. -/
theorem mapRingEquiv_trans {R S U : Type*} [Semiring R] [Semiring S] [Semiring U]
    (e₁ : R ≃+* S) (e₂ : S ≃+* U) :
    mapRingEquiv (e₁.trans e₂) = (mapRingEquiv e₁).trans (mapRingEquiv e₂) := by
  ext <;> rfl

end MulGamma

end MulGammaCarrier

section NegSubsemiringCarrier

/-- The negated subsemiring $-P = \{a \in R \mid -a \in P\}$ associated to a subsemiring $P$ of a
ring $R$. It is closed under $0$, $+$, and the trilinear ternary-style product
$(a, \alpha, b) \mapsto a \alpha b$, making it a self-parameterized binary $\Gamma$-semiring
even when $P$ is not closed under negation. -/
@[ext] structure NegSubsemiring {R : Type*} [Ring R] (P : Subsemiring R) : Type _ where
  /-- Underlying ring element in $R$. -/
  val : R
  /-- Proof that $-val$ lies in $P$. -/
  neg_mem : -val ∈ P

namespace NegSubsemiring

section Instances

variable {R : Type*} [Ring R] {P : Subsemiring R}

/-- Decidable equality on `NegSubsemiring P` inherited from $R$. -/
@[instance_reducible] def instDecidableEq [DecidableEq R] : DecidableEq (NegSubsemiring P) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) NegSubsemiring.ext_iff.symm

attribute [instance] instDecidableEq

/-- Zero element $0 \in -P$. -/
instance instZero : Zero (NegSubsemiring P) := ⟨⟨0, by simp [P.zero_mem]⟩⟩

/-- Default `Inhabited` instance on `NegSubsemiring P` given by $0$. -/
instance instInhabited : Inhabited (NegSubsemiring P) := ⟨0⟩

/-- Addition on `NegSubsemiring P` inherited from $R$. -/
instance instAdd : Add (NegSubsemiring P) :=
  ⟨fun a b ↦ ⟨a.val + b.val, by rw [neg_add]; exact P.add_mem a.neg_mem b.neg_mem⟩⟩

/-- Natural-number scalar multiplication on `NegSubsemiring P` inherited from $R$. -/
instance instSMulNat : SMul ℕ (NegSubsemiring P) :=
  ⟨fun n a ↦ ⟨n • a.val, by
    rw [nsmul_eq_mul, ← mul_neg, ← nsmul_eq_mul]
    exact P.nsmul_mem a.neg_mem n⟩⟩

/-- Underlying element of $0$ in `NegSubsemiring P` is $0$. -/
@[simp, grind =] lemma val_zero : (0 : NegSubsemiring P).val = 0 := rfl

/-- Underlying element of a sum in `NegSubsemiring P` is the sum of underlying elements. -/
@[simp, grind =] lemma val_add (a b : NegSubsemiring P) : (a + b).val = a.val + b.val := rfl

/-- Underlying element of an $\mathbb{N}$-scalar multiple in `NegSubsemiring P` is the
corresponding multiple in $R$. -/
@[simp, grind =] lemma val_nsmul (n : ℕ) (a : NegSubsemiring P) :
    (n • a).val = n • a.val := rfl

/-- Additive commutative monoid structure on `NegSubsemiring P`. -/
instance instAddCommMonoid : AddCommMonoid (NegSubsemiring P) where
  add_assoc a b c := NegSubsemiring.ext (add_assoc a.val b.val c.val)
  zero_add a := NegSubsemiring.ext (zero_add a.val)
  add_zero a := NegSubsemiring.ext (add_zero a.val)
  add_comm a b := NegSubsemiring.ext (add_comm a.val b.val)
  nsmul n a := n • a
  nsmul_zero a := NegSubsemiring.ext (zero_nsmul a.val)
  nsmul_succ n a := NegSubsemiring.ext (succ_nsmul a.val n)

variable (P) in
/-- Distinguished element $-1 \in -P$ coming from $1 \in P$. -/
def negOne : NegSubsemiring P := ⟨-1, by simp [P.one_mem]⟩

/-- Underlying value of `NegSubsemiring.negOne P` is `-1`. -/
@[simp, grind =] lemma val_negOne : (negOne P).val = -1 := rfl

/-- Whenever $R$ is nontrivial, `NegSubsemiring P` is nontrivial (witnessed by $0$ and $-1$). -/
instance instNontrivial [Nontrivial R] : Nontrivial (NegSubsemiring P) :=
  ⟨⟨0, negOne P, fun h ↦ by
    have h0 : (0 : R) = -1 := congrArg NegSubsemiring.val h
    exact one_ne_zero (neg_eq_zero.mp h0.symm)⟩⟩

variable (P) in
/-- Canonical additive isomorphism $P \simeq_+ -P$ sending $p \mapsto -p$. -/
def negEquiv : P ≃+ NegSubsemiring P where
  toFun p := ⟨-(p : R), by simp⟩
  invFun x := ⟨-x.val, x.neg_mem⟩
  left_inv p := Subtype.ext (neg_neg (p : R))
  right_inv x := NegSubsemiring.ext (neg_neg x.val)
  map_add' p q := NegSubsemiring.ext (neg_add (p : R) (q : R))

variable (P) in
/-- Definitional unfolding of `NegSubsemiring.negEquiv`. -/
theorem negEquiv_def : negEquiv P =
    { toFun := fun p ↦ ⟨-(p : R), by simp⟩,
      invFun := fun x ↦ ⟨-x.val, x.neg_mem⟩,
      left_inv := fun p ↦ Subtype.ext (neg_neg (p : R)),
      right_inv := fun x ↦ NegSubsemiring.ext (neg_neg x.val),
      map_add' := fun p q ↦ NegSubsemiring.ext (neg_add (p : R) (q : R)) } := rfl

/-- Underlying value of `NegSubsemiring.negEquiv P p` in $R$ is `-(p : R)`. -/
@[simp, grind =] lemma val_negEquiv (p : P) : (negEquiv P p).val = -(p : R) := rfl

/-- Underlying value of `(NegSubsemiring.negEquiv P).symm x` in $R$ is `-x.val`. -/
@[simp, grind =] lemma coe_negEquiv_symm (x : NegSubsemiring P) :
    (((negEquiv P).symm x : P) : R) = -x.val := rfl

/-- `NegSubsemiring.negEquiv P` sends $1 \in P$ to $-1 \in -P$. -/
@[simp, grind =] lemma negEquiv_one : negEquiv P 1 = negOne P :=
  NegSubsemiring.ext rfl

/-- Closure of `NegSubsemiring P` under triple products $a \cdot \alpha \cdot b$. -/
theorem neg_triple_mem (a α b : NegSubsemiring P) : -(a.val * α.val * b.val) ∈ P := by
  have h : -(a.val * α.val * b.val) = (-a.val) * (-α.val) * (-b.val) := by
    rw [neg_mul_neg, mul_neg]
  rw [h]
  exact P.mul_mem (P.mul_mem a.neg_mem α.neg_mem) b.neg_mem

/-- Canonical self-parameterized binary $\Gamma$-semiring structure on `NegSubsemiring P` given
by $(a, \alpha, b) \mapsto a \alpha b$. -/
instance instGammaSemiring : GammaSemiring (NegSubsemiring P) (NegSubsemiring P) where
  gmul a α b := ⟨a.val * α.val * b.val, neg_triple_mem a α b⟩
  gmul_assoc _ _ _ _ _ := NegSubsemiring.ext (by simp only [mul_assoc])
  gmul_add_left _ _ _ _ := NegSubsemiring.ext (by simp only [val_add, add_mul])
  gmul_add_mid _ _ _ _ := NegSubsemiring.ext (by simp only [val_add, mul_add, add_mul])
  gmul_add_right _ _ _ _ := NegSubsemiring.ext (by simp only [val_add, mul_add])
  zero_gmul _ _ := NegSubsemiring.ext (by simp)
  gmul_zero_mid _ _ := NegSubsemiring.ext (by simp)
  gmul_zero_right _ _ := NegSubsemiring.ext (by simp)

/-- Underlying product formula for $\Gamma$-multiplication in `NegSubsemiring P`. -/
@[simp, grind =] lemma val_gmul (a α b : NegSubsemiring P) :
    (GammaSemiring.gmul a α b).val = a.val * α.val * b.val := rfl

/-- Multiplying by `-1` on the left and in the parameter slot acts as the identity in `-P`. -/
@[simp, grind =] lemma negOne_gmul_negOne (x : NegSubsemiring P) :
    GammaSemiring.gmul (negOne P) (negOne P) x = x :=
  NegSubsemiring.ext <| by simp

/-- Negating a product of two elements of $P$ factors through $\Gamma$-multiplication by $-1$
in `-P`. -/
theorem negEquiv_mul (p q : P) :
    negEquiv P (p * q) = GammaSemiring.gmul (negEquiv P p) (negOne P) (negEquiv P q) :=
  NegSubsemiring.ext <| by
    simp only [val_negEquiv, Subsemiring.coe_mul, val_gmul, val_negOne]
    rw [mul_neg_one, neg_mul, neg_mul_neg]

end Instances

section CommInstance

variable {R : Type*} [CommRing R] {P : Subsemiring R}

/-- Canonical commutative binary $\Gamma$-semiring structure on `NegSubsemiring P` when $R$ is
commutative. -/
instance instCommGammaSemiring : CommGammaSemiring (NegSubsemiring P) (NegSubsemiring P) where
  gmul_comm a α b := NegSubsemiring.ext <| by
    simp only [val_gmul]
    calc
      a.val * α.val * b.val = b.val * (a.val * α.val) := mul_comm _ _
      _ = b.val * (α.val * a.val) := by rw [mul_comm a.val α.val]
      _ = b.val * α.val * a.val := (mul_assoc _ _ _).symm

end CommInstance

section EquivalenceTheorem

variable {R S : Type*} [CommRing R] [CommRing S] {P : Subsemiring R} {Q : Subsemiring S}

/-- Forward construction: any semiring isomorphism $\psi : P \simeq+* Q$ induces a binary
$\Gamma$-semiring isomorphism $(-P, -P) \simeq_\Gamma (-Q, -Q)$ via $a \mapsto -\psi(-a)$ on both
components. -/
def negSubsemiringGammaEquivOfRingEquiv (ψ : P ≃+* Q) :
    GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q) where
  toEquiv := ((negEquiv P).symm.trans ψ.toAddEquiv).trans (negEquiv Q)
  toParamEquiv := ((negEquiv P).symm.trans ψ.toAddEquiv).trans (negEquiv Q)
  map_gmul' a α b := NegSubsemiring.ext <| by
    have hmul :
        (negEquiv P).symm (GammaSemiring.gmul a α b) =
          ((negEquiv P).symm a) * ((negEquiv P).symm α) * ((negEquiv P).symm b) := by
      ext
      simp only [coe_negEquiv_symm, val_gmul, Subsemiring.coe_mul]
      rw [neg_mul_neg, mul_neg]
    simp only [AddEquiv.trans_apply, val_negEquiv, val_gmul]
    change -(ψ ((negEquiv P).symm (GammaSemiring.gmul a α b)) : S) =
      (-(ψ ((negEquiv P).symm a) : S)) * (-(ψ ((negEquiv P).symm α) : S)) *
        (-(ψ ((negEquiv P).symm b) : S))
    rw [hmul, ψ.map_mul, ψ.map_mul]
    simp only [Subsemiring.coe_mul]
    rw [neg_mul_neg, mul_neg]

/-- Evaluation of `negSubsemiringGammaEquivOfRingEquiv` on an element $a \in -P$. -/
@[simp, grind =] lemma val_negSubsemiringGammaEquivOfRingEquiv (ψ : P ≃+* Q)
    (a : NegSubsemiring P) :
    (negSubsemiringGammaEquivOfRingEquiv ψ a).val = -(ψ ((negEquiv P).symm a) : S) := rfl

/-- Parameter evaluation of `negSubsemiringGammaEquivOfRingEquiv` on $\alpha \in -P$. -/
@[simp, grind =] lemma val_toParamEquiv_negSubsemiringGammaEquivOfRingEquiv (ψ : P ≃+* Q)
    (α : NegSubsemiring P) :
    ((negSubsemiringGammaEquivOfRingEquiv ψ).toParamEquiv α).val =
      -(ψ ((negEquiv P).symm α) : S) := rfl

/-- Key identity in the reverse direction: for any $\Gamma$-semiring isomorphism
$\Phi : (-P, -P) \simeq_\Gamma (-Q, -Q)$, the negated unit images satisfy
$(-\Phi(-1)) \cdot (-\Phi_\Gamma(-1)) = 1$ in $S$. -/
theorem neg_apply_negOne_mul_neg_toParamEquiv_negOne
    (Φ : GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q)) :
    (-(Φ (negOne P)).val) * (-(Φ.toParamEquiv (negOne P)).val) = (1 : S) := by
  have hy : ∀ y : NegSubsemiring Q,
      GammaSemiring.gmul (Φ (negOne P)) (Φ.toParamEquiv (negOne P)) y = y := by
    intro y
    have hx : GammaSemiring.gmul (negOne P) (negOne P) (Φ.symm y) = Φ.symm y :=
      negOne_gmul_negOne (Φ.symm y)
    have hΦ := congrArg Φ hx
    rw [Φ.map_gmul, Φ.apply_symm_apply] at hΦ
    exact hΦ
  have h1 := congrArg NegSubsemiring.val (hy (negOne Q))
  simp only [val_gmul, val_negOne, mul_neg, mul_one, neg_inj] at h1
  rw [neg_mul_neg, h1]

private lemma neg_toParamEquiv_negOne_mul_neg_apply_negOne
    (Φ : GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q)) :
    (-(Φ.toParamEquiv (negOne P)).val) * (-(Φ (negOne P)).val) = (1 : S) := by
  rw [mul_comm]
  exact neg_apply_negOne_mul_neg_toParamEquiv_negOne Φ

/-- Membership proof showing $h \cdot \Phi(-1) \in -Q$ for any $h \in Q$. -/
theorem neg_mul_apply_negOne_mem (Φ : GammaSemiringEquiv (NegSubsemiring P)
    (NegSubsemiring P) (NegSubsemiring Q) (NegSubsemiring Q)) (h : Q) :
    -((h : S) * (Φ (negOne P)).val) ∈ Q := by
  rw [← mul_neg]
  exact Q.mul_mem h.property (Φ (negOne P)).neg_mem

/-- Reverse construction: any binary $\Gamma$-semiring isomorphism
$\Phi : (-P, -P) \simeq_\Gamma (-Q, -Q)$ induces a semiring isomorphism $P \simeq+* Q$ via
$f \mapsto (-\Phi(-f)) \cdot (-\Phi_\Gamma(-1))$ with inverse
$h \mapsto -\Phi^{-1}(h \cdot \Phi(-1))$. -/
def ringEquivOfNegSubsemiringGammaEquiv
    (Φ : GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q)) : P ≃+* Q where
  toFun f :=
    ((negEquiv Q).symm (Φ (negEquiv P f))) *
      ⟨-(Φ.toParamEquiv (negOne P)).val, (Φ.toParamEquiv (negOne P)).neg_mem⟩
  invFun h :=
    (negEquiv P).symm (Φ.symm ⟨(h : S) * (Φ (negOne P)).val, neg_mul_apply_negOne_mem Φ h⟩)
  left_inv f := by
    apply (negEquiv P).injective
    rw [AddEquiv.apply_symm_apply]
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    apply NegSubsemiring.ext
    have hinv := neg_toParamEquiv_negOne_mul_neg_apply_negOne Φ
    simp only [Subsemiring.coe_mul, coe_negEquiv_symm, neg_mul_neg]
    calc
      (Φ (negEquiv P f)).val * (Φ.toParamEquiv (negOne P)).val * (Φ (negOne P)).val
          = (Φ (negEquiv P f)).val *
              ((-(Φ.toParamEquiv (negOne P)).val) * (-(Φ (negOne P)).val)) := by
            rw [mul_assoc, neg_mul_neg]
      _ = (Φ (negEquiv P f)).val * 1 := by rw [hinv]
      _ = (Φ (negEquiv P f)).val := mul_one _
  right_inv h := by
    apply Subtype.ext
    have hinv := neg_apply_negOne_mul_neg_toParamEquiv_negOne Φ
    simp only [Subsemiring.coe_mul, coe_negEquiv_symm, AddEquiv.apply_symm_apply,
      Φ.apply_symm_apply, neg_mul_neg]
    calc
      (h : S) * (Φ (negOne P)).val * (Φ.toParamEquiv (negOne P)).val
          = (h : S) * ((-(Φ (negOne P)).val) * (-(Φ.toParamEquiv (negOne P)).val)) := by
            rw [mul_assoc, neg_mul_neg]
      _ = (h : S) * 1 := by rw [hinv]
      _ = (h : S) := mul_one _
  map_mul' f₁ f₂ := by
    apply Subtype.ext
    have hmul : negEquiv P (f₁ * f₂) =
        GammaSemiring.gmul (negEquiv P f₁) (negOne P) (negEquiv P f₂) := negEquiv_mul f₁ f₂
    simp only [Subsemiring.coe_mul, coe_negEquiv_symm, neg_mul_neg]
    rw [hmul, Φ.map_gmul, val_gmul, mul_assoc]
  map_add' f₁ f₂ := by
    simp only [map_add, add_mul]

/-- Evaluation of `ringEquivOfNegSubsemiringGammaEquiv` on $f \in P$ inside $S$. -/
@[simp, grind =] lemma coe_ringEquivOfNegSubsemiringGammaEquiv
    (Φ : GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q)) (f : P) :
    (ringEquivOfNegSubsemiringGammaEquiv Φ f : S) =
      (-(Φ (negEquiv P f)).val) * (-(Φ.toParamEquiv (negOne P)).val) := rfl

/-- Evaluation of `(ringEquivOfNegSubsemiringGammaEquiv Φ).symm` on $h \in Q$ inside $R$. -/
@[simp, grind =] lemma coe_ringEquivOfNegSubsemiringGammaEquiv_symm
    (Φ : GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
      (NegSubsemiring Q) (NegSubsemiring Q)) (h : Q) :
    ((ringEquivOfNegSubsemiringGammaEquiv Φ).symm h : R) =
      -(Φ.symm ⟨(h : S) * (Φ (negOne P)).val, neg_mul_apply_negOne_mem Φ h⟩).val := rfl

variable (P Q) in
/-- **Subsemiring--$\Gamma$-Semiring Equivalence Theorem**: two subsemirings $P \le R$ and
$Q \le S$ of commutative rings are isomorphic as semirings if and only if their negated cones
$(-P, -P)$ and $(-Q, -Q)$ are isomorphic as binary $\Gamma$-semirings. -/
theorem nonempty_ringEquiv_iff_nonempty_negSubsemiringGammaEquiv :
    Nonempty (P ≃+* Q) ↔
      Nonempty (GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
        (NegSubsemiring Q) (NegSubsemiring Q)) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨negSubsemiringGammaEquivOfRingEquiv ψ⟩,
    fun ⟨Φ⟩ ↦ ⟨ringEquivOfNegSubsemiringGammaEquiv Φ⟩⟩

end EquivalenceTheorem

end NegSubsemiring

end NegSubsemiringCarrier

section Witnesses

namespace NegSubsemiring

/-- Genuine nontrivial witness for `CommGammaSemiring`: the nonpositive integers
$\mathbb{Z}_{\le 0}$ (`NegSubsemiring (Subsemiring.nonneg (R := ℤ))`) form a nontrivial commutative
binary $\Gamma$-semiring with nonzero, parameter-sensitive $\Gamma$-multiplication. -/
theorem nonposInt_witness :
    ∃ (S Γ : Type) (_ : AddCommMonoid S) (_ : AddCommMonoid Γ) (_ : CommGammaSemiring S Γ)
      (_ : Nontrivial S) (_ : Nontrivial Γ) (a b : S) (α β : Γ),
      α ≠ β ∧ GammaSemiring.gmul a α b ≠ 0 ∧
        GammaSemiring.gmul a α b ≠ GammaSemiring.gmul a β b := by
  let P : Subsemiring ℤ := Subsemiring.nonneg (R := ℤ)
  let α : NegSubsemiring P := negOne P
  let β : NegSubsemiring P := ⟨-2, by simp [P]⟩
  have hαβ : α ≠ β := fun h ↦ by
    have hv := congrArg NegSubsemiring.val h
    simp [α, β] at hv
  refine ⟨NegSubsemiring P, NegSubsemiring P, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, α, α, α, β, hαβ, ?_, ?_⟩
  · intro h
    have hv := congrArg NegSubsemiring.val h
    simp [α] at hv
  · intro h
    have hv := congrArg NegSubsemiring.val h
    simp [α, β] at hv

/-- Negative witness: `-1` has no additive inverse in `NegSubsemiring (Subsemiring.nonneg ℤ)`. -/
theorem not_exists_add_inv_negOne_nonnegInt :
    ¬ ∃ y : NegSubsemiring (Subsemiring.nonneg (R := ℤ)),
      negOne (Subsemiring.nonneg (R := ℤ)) + y = 0 := by
  rintro ⟨y, hy⟩
  have hv := congrArg NegSubsemiring.val hy
  simp only [val_add, val_negOne, val_zero] at hv
  have hmem : 0 ≤ -y.val := y.neg_mem
  omega

/-- Negative witness: the canonical `CommGammaSemiring` on $\mathbb{Z}_{\le 0}$
(`NegSubsemiring (Subsemiring.nonneg ℤ)`) cannot be extended to an `AddGroupGammaSemiring`
sharing the same addition. -/
theorem not_addGroupGammaSemiring_compatible_nonnegInt :
    ¬ ∃ (grp : AddCommGroup (NegSubsemiring (Subsemiring.nonneg (R := ℤ)))),
      (∃ _ : @AddGroupGammaSemiring (NegSubsemiring (Subsemiring.nonneg (R := ℤ)))
        (NegSubsemiring (Subsemiring.nonneg (R := ℤ))) grp instAddCommMonoid, True) ∧
      grp.toAddCommMonoid = NegSubsemiring.instAddCommMonoid := by
  rintro ⟨grp, _, hadd⟩
  let x := negOne (Subsemiring.nonneg (R := ℤ))
  let y := @Neg.neg _ grp.toNeg x
  have h0 : @HAdd.hAdd _ _ _ (@instHAdd _ grp.toAdd) x y =
      @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ grp.toZero) :=
    @add_neg_cancel _ grp.toAddGroup x
  have heq : x + y = 0 := by
    have hzero : @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ grp.toZero) = (0 : _) :=
      congrArg (fun (m : AddCommMonoid _) ↦ @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ m.toZero)) hadd
    have hadd' : @HAdd.hAdd _ _ _ (@instHAdd _ grp.toAdd) x y = x + y :=
      congrFun (congrFun (congrArg (fun (m : AddCommMonoid _) ↦
        @HAdd.hAdd _ _ _ (@instHAdd _ m.toAdd)) hadd) x) y
    rw [← hadd', ← hzero]
    exact h0
  exact not_exists_add_inv_negOne_nonnegInt ⟨y, heq⟩

/-- Non-identity witness for `nonempty_ringEquiv_iff_nonempty_negSubsemiringGammaEquiv`:
comparing $\mathbb{Z}_{\ge 0} \subseteq \mathbb{Z}$ with the diagonal nonnegative subsemiring
$\{(n, n) \mid 0 \le n\} \subseteq \mathbb{Z} \times \mathbb{Z}$ inside distinct ambient
commutative rings. -/
theorem nonempty_ringEquiv_nonnegInt_diag_witness :
    let P : Subsemiring ℤ := Subsemiring.nonneg (R := ℤ)
    let Q : Subsemiring (ℤ × ℤ) :=
      { carrier := {p | 0 ≤ p.1 ∧ p.1 = p.2}
        mul_mem' := fun {a b} ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by simp [ha.2, hb.2]⟩
        one_mem' := ⟨zero_le_one, rfl⟩
        add_mem' := fun {a b} ha hb ↦ ⟨add_nonneg ha.1 hb.1, by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨le_rfl, rfl⟩ }
    Nonempty (P ≃+* Q) ∧
      Nonempty (GammaSemiringEquiv (NegSubsemiring P) (NegSubsemiring P)
        (NegSubsemiring Q) (NegSubsemiring Q)) := by
  intro P Q
  let ψ : P ≃+* Q :=
    { toFun := fun a ↦ ⟨(a.val, a.val), a.property, rfl⟩
      invFun := fun p ↦ ⟨p.val.1, p.property.1⟩
      left_inv := fun a ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.property.2)
      map_mul' := fun a b ↦ Subtype.ext rfl
      map_add' := fun a b ↦ Subtype.ext rfl }
  refine ⟨⟨ψ⟩, ?_⟩
  exact (nonempty_ringEquiv_iff_nonempty_negSubsemiringGammaEquiv P Q).mp ⟨ψ⟩

end NegSubsemiring

namespace MulGamma

/-- Genuine nontrivial witness for `CommAddGroupGammaSemiring`: `MulGamma (Fin 2 → ℤ)` is a
nontrivial commutative additive-group binary $\Gamma$-semiring with nonzero, parameter-sensitive
$\Gamma$-multiplication and genuine additive inverses. -/
theorem fin2_int_witness :
    ∃ (S Γ : Type) (_ : AddCommGroup S) (_ : AddCommMonoid Γ)
      (_ : CommAddGroupGammaSemiring S Γ)
      (_ : Nontrivial S) (_ : Nontrivial Γ) (a b : S) (α β : Γ),
      α ≠ β ∧ GammaSemiring.gmul a α b ≠ 0 ∧
        GammaSemiring.gmul a α b ≠ GammaSemiring.gmul a β b ∧
        ∃ neg_a : S, a + neg_a = 0 := by
  let a : MulGamma (Fin 2 → ℤ) := 1
  let α : MulGamma (Fin 2 → ℤ) := 1
  let β : MulGamma (Fin 2 → ℤ) := ofMul (fun i ↦ (i : ℤ) + 1)
  have hαβ : α ≠ β := fun h ↦ by
    have hv := congrArg (fun x ↦ x.toMul 1) h
    simp [α, β] at hv
  refine ⟨MulGamma (Fin 2 → ℤ), MulGamma (Fin 2 → ℤ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, a, a, α, β, hαβ, ?_, ?_, -a, add_neg_cancel a⟩
  · intro h
    have hv := congrArg (fun x ↦ x.toMul 0) h
    simp [a, α] at hv
  · intro h
    have hv := congrArg (fun x ↦ x.toMul 1) h
    simp [a, α, β] at hv

end MulGamma

end Witnesses
