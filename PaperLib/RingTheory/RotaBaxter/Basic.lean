module

public import TauCeti.Algebra.DualNumber.Basic

/-!
# Rota–Baxter Operators and Relative Rota–Baxter Operators

This module develops the algebraic theory of Rota–Baxter operators of arbitrary weight $w$,
conjugate Rota–Baxter operators, Rota–Baxter algebra homomorphisms, associative bimodules over
possibly non-unital associative algebras (bridged directly to Mathlib's two-sided module
typeclasses over unital algebras), and relative Rota–Baxter ($\mathcal{O}$-) operators.

## Main declarations

- `IsRotaBaxterOperator`, `RotaBaxterOperator`, `RotaBaxter.conj`, `RotaBaxterOperator.conj`,
  `RotaBaxterOperator.conjEquiv`, `IsRotaBaxterHom`, `RotaBaxterHom`: characteristic predicates and
  bundled `FunLike` structures for Rota–Baxter operators of weight $w$, conjugate involution
  $\widetilde{P} = -w\,\mathrm{id}_A - P$, and morphisms of Rota–Baxter algebras.
- `RotaBaxter.IsBimodulePair`, `RotaBaxter.Bimodule`, `RotaBaxter.Bimodule.ofModule`,
  `IsRelRotaBaxterOperator`, `RelRotaBaxterOperator`, `RelRotaBaxterOperator.adjointEquiv`:
  associative bimodules over possibly non-unital $R$-algebras bridged to Mathlib's two-sided
  `Module` (over $A$ and $A^{\mathrm{op}}$ on $M$) and `SMulCommClass` classes, bundled relative
  Rota–Baxter ($\mathcal{O}$-) operators, and canonical equivalence on the adjoint bimodule with
  weight-$0$ Rota–Baxter operators.
- `RotaBaxter.doubleMul`, `RotaBaxter.Double`, `RotaBaxter.Double.ofDouble`,
  `RotaBaxter.Double.doubleEnd`, `RotaBaxter.Double.toTargetLinearMap`,
  `RotaBaxter.Double.toTargetHom`: deformed Rota–Baxter double product and induced double algebra
  carrier.
- `RotaBaxter.dualEpsOperator`, `RotaBaxter.dualEpsRelOperator`, `RotaBaxter.fstProjOperator`,
  `RotaBaxter.fstProjHom`: nontrivial weight-$0$ and weight-$-1$ realizations on $R[\varepsilon]$
  and $R \times R$, together with negative witnesses on $\mathbb{Z}$.

## References

* Jianjun Qiu, *Gr\"obner-Shirshov Bases for Commutative Algebras with Multiple Operators and
  Free Commutative Rota-Baxter Algebras*, arXiv:1301.5018 (2013) (source licensed under CC BY
  3.0).
-/

public section

section RotaBaxterOperators

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Let $R$ be a semiring, $A$ a (not necessarily unital or associative) $R$-algebra, and
$w \in R$ a scalar weight. An $R$-linear map $P : A \to_R A$ is a Rota–Baxter operator of weight $w$
if $P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$ for all $x, y \in A$. -/
@[expose] def IsRotaBaxterOperator (w : R) (P : A →ₗ[R] A) : Prop :=
  ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y))

/-- Definitional characterization of `IsRotaBaxterOperator`. -/
@[simp, grind =]
lemma isRotaBaxterOperator_iff (w : R) (P : A →ₗ[R] A) :
    IsRotaBaxterOperator w P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + w • (x * y)) :=
  Iff.rfl

namespace IsRotaBaxterOperator

lemma map_mul_map {w : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (x y : A) :
    P x * P y = P (P x * y + x * P y + w • (x * y)) := hP x y

/-- If $P : A \to_R A$ is a Rota–Baxter operator of weight $w$ and $c \in R$, then $c \cdot P$ is a
Rota–Baxter operator of weight $c w$. -/
theorem smul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {w : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator w P) (c : R) : IsRotaBaxterOperator (c * w) (c • P) := by
  intro x y
  simp only [LinearMap.smul_apply]
  calc (c • P x) * (c • P y)
      = c • (c • (P x * P y)) := by rw [smul_mul_assoc, mul_smul_comm]
    _ = c • (c • P (P x * y + x * P y + w • (x * y))) := by rw [hP.map_mul_map x y]
    _ = c • P (c • (P x * y + x * P y + w • (x * y))) := by rw [← map_smul]
    _ = c • P ((c • P x) * y + x * (c • P y) + (c * w) • (x * y)) := by
        congr 2; simp only [smul_add, smul_mul_assoc, mul_smul_comm, mul_smul]

end IsRotaBaxterOperator

/-- Characterization of Rota–Baxter operators of weight $0$:
$P(x) P(y) = P(P(x) y + x P(y))$ for all $x, y \in A$. -/
@[grind =]
theorem isRotaBaxterOperator_zero_weight_iff (P : A →ₗ[R] A) :
    IsRotaBaxterOperator (0 : R) P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y) := by
  simp only [isRotaBaxterOperator_iff, zero_smul, add_zero]

/-- The zero linear map $0 : A \to_R A$ is a Rota–Baxter operator of any weight $w \in R$. -/
lemma isRotaBaxterOperator_zero (w : R) : IsRotaBaxterOperator w (0 : A →ₗ[R] A) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]

end RotaBaxterOperators

section BundledRotaBaxterOperators

/-- Bundled Rota–Baxter operator of weight $w \in R$ on a (not necessarily unital or associative)
$R$-algebra $A$: an $R$-linear endomorphism $P : A \to_R A$ satisfying
$P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$ for all $x, y \in A$. -/
structure RotaBaxterOperator {R : Type*} (w : R) (A : Type*)
    [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] extends A →ₗ[R] A where
  /-- The Rota–Baxter identity of weight $w$:
  $P(x) P(y) = P(P(x) y + x P(y) + w \cdot (x y))$. -/
  map_mul_map' : ∀ x y : A, toFun x * toFun y = toFun (toFun x * y + x * toFun y + w • (x * y))

namespace RotaBaxterOperator

section Semiring

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] {w : R}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : RotaBaxterOperator w A → A →ₗ[R] A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled Rota–Baxter operators. -/
instance instFunLike : FunLike (RotaBaxterOperator w A) A A where
  coe P := P.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- `LinearMapClass` instance for bundled Rota–Baxter operators over $R$. -/
instance instLinearMapClass : LinearMapClass (RotaBaxterOperator w A) R A A where
  map_add P := P.map_add'
  map_smulₛₗ P := P.map_smul'

/-- Coercion of a bundled Rota–Baxter operator to its underlying $R$-linear endomorphism. -/
instance instCoeOutLinearMap : CoeOut (RotaBaxterOperator w A) (A →ₗ[R] A) where
  coe := toLinearMap

/-- Two bundled Rota–Baxter operators of weight $w$ are equal if they agree pointwise on $A$. -/
@[ext]
theorem ext {P Q : RotaBaxterOperator w A} (h : ∀ x : A, P x = Q x) : P = Q :=
  DFunLike.ext P Q h

@[simp, grind =] lemma coe_toLinearMap (P : RotaBaxterOperator w A) : ⇑P.toLinearMap = ⇑P := rfl

@[simp, grind =]
lemma toLinearMap_apply (P : RotaBaxterOperator w A) (x : A) : P.toLinearMap x = P x := rfl

@[simp, grind =]
lemma mk_apply (f : A →ₗ[R] A) (hf : IsRotaBaxterOperator w f) (x : A) :
    (⟨f, hf⟩ : RotaBaxterOperator w A) x = f x := rfl

lemma map_mul_map (P : RotaBaxterOperator w A) (x y : A) :
    P x * P y = P (P x * y + x * P y + w • (x * y)) := P.map_mul_map' x y

/-- Every bundled `RotaBaxterOperator` satisfies `IsRotaBaxterOperator` on its underlying linear
map. -/
theorem isRotaBaxterOperator (P : RotaBaxterOperator w A) :
    IsRotaBaxterOperator w P.toLinearMap := P.map_mul_map'

/-- Construct a bundled `RotaBaxterOperator` from an $R$-linear map satisfying
`IsRotaBaxterOperator`. -/
@[expose] def ofIsRotaBaxterOperator (P : A →ₗ[R] A) (hP : IsRotaBaxterOperator w P) :
    RotaBaxterOperator w A := ⟨P, hP⟩

lemma ofIsRotaBaxterOperator_def (P : A →ₗ[R] A) (hP : IsRotaBaxterOperator w P) :
    ofIsRotaBaxterOperator P hP = ⟨P, hP⟩ := by rfl

@[simp, grind =]
lemma ofIsRotaBaxterOperator_apply (P : A →ₗ[R] A) (hP : IsRotaBaxterOperator w P) (x : A) :
    ofIsRotaBaxterOperator P hP x = P x := by rfl

@[simp, grind =]
lemma toLinearMap_ofIsRotaBaxterOperator (P : A →ₗ[R] A) (hP : IsRotaBaxterOperator w P) :
    (ofIsRotaBaxterOperator P hP).toLinearMap = P := by rfl

/-- The zero Rota–Baxter operator of weight $w$ on $A$. -/
instance instZero : Zero (RotaBaxterOperator w A) where
  zero := ⟨0, isRotaBaxterOperator_zero w⟩

@[simp, grind =] lemma zero_apply (x : A) : (0 : RotaBaxterOperator w A) x = 0 := rfl

@[simp, grind =] lemma toLinearMap_zero : (0 : RotaBaxterOperator w A).toLinearMap = 0 := rfl

end Semiring

section CommSemiring

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] {w : R}

/-- Scaling a bundled Rota–Baxter operator $P$ of weight $w$ by $c \in R$ yields a Rota–Baxter
operator of weight $c w$. -/
@[expose]
def smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (P : RotaBaxterOperator w A) :
    RotaBaxterOperator (c * w) A :=
  ⟨c • P.toLinearMap, P.isRotaBaxterOperator.smul c⟩

lemma smul_def [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (P : RotaBaxterOperator w A) :
    P.smul c = ⟨c • P.toLinearMap, P.isRotaBaxterOperator.smul c⟩ := by rfl

@[simp, grind =]
lemma smul_apply [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : RotaBaxterOperator w A) (x : A) : P.smul c x = c • P x := by rfl

@[simp, grind =]
lemma toLinearMap_smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : RotaBaxterOperator w A) : (P.smul c).toLinearMap = c • P.toLinearMap := by rfl

/-- Scalar multiplication of $R$ on weight-$0$ Rota–Baxter operators on $A$. -/
instance instMulActionZeroWeight [IsScalarTower R A A] [SMulCommClass R A A] :
    MulAction R (RotaBaxterOperator (0 : R) A) where
  smul c P := ⟨c • P.toLinearMap, by
    have h := P.isRotaBaxterOperator.smul c
    rw [mul_zero] at h
    exact h⟩
  one_smul P := ext fun x ↦ one_smul R (P x)
  mul_smul c₁ c₂ P := ext fun x ↦ mul_smul c₁ c₂ (P x)

@[simp, grind =]
lemma smul_zero_weight_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (P : RotaBaxterOperator (0 : R) A) (x : A) : (c • P) x = c • P x := by rfl

@[simp, grind =]
lemma toLinearMap_smul_zero_weight [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (P : RotaBaxterOperator (0 : R) A) : (c • P).toLinearMap = c • P.toLinearMap := by rfl

end CommSemiring

end RotaBaxterOperator

end BundledRotaBaxterOperators

section RotaBaxterMorphisms

variable {R A B C : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]
  [NonUnitalNonAssocSemiring C] [Module R C]

/-- An $R$-linear map $f : A \to_R B$ is a morphism of Rota–Baxter algebras from $(A, P_1)$ to
$(B, P_2)$ if it preserves multiplication ($f(x y) = f(x) f(y)$) and commutes with the operators
($f(P_1(x)) = P_2(f(x))$). -/
@[expose] def IsRotaBaxterHom (P₁ : A →ₗ[R] A) (P₂ : B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (x * y) = f x * f y) ∧ ∀ x : A, f (P₁ x) = P₂ (f x)

/-- Definitional characterization of `IsRotaBaxterHom`. -/
@[simp, grind =]
lemma isRotaBaxterHom_iff (P₁ : A →ₗ[R] A) (P₂ : B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsRotaBaxterHom P₁ P₂ f ↔
      (∀ x y : A, f (x * y) = f x * f y) ∧ ∀ x : A, f (P₁ x) = P₂ (f x) := Iff.rfl

namespace IsRotaBaxterHom

lemma map_mul {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsRotaBaxterHom P₁ P₂ f) (x y : A) : f (x * y) = f x * f y := hf.1 x y

lemma map_op {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsRotaBaxterHom P₁ P₂ f) (x : A) : f (P₁ x) = P₂ (f x) := hf.2 x

/-- The composition of two morphisms of Rota–Baxter algebras is a morphism of Rota–Baxter
algebras. -/
theorem comp {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {P₃ : C →ₗ[R] C}
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hg : IsRotaBaxterHom P₂ P₃ g) (hf : IsRotaBaxterHom P₁ P₂ f) :
    IsRotaBaxterHom P₁ P₃ (g.comp f) :=
  ⟨fun x y ↦ by simp only [LinearMap.comp_apply, hf.map_mul, hg.map_mul],
   fun x ↦ by simp only [LinearMap.comp_apply, hf.map_op, hg.map_op]⟩

end IsRotaBaxterHom

/-- The zero $R$-linear map $0 : A \to_R B$ is a morphism of Rota–Baxter algebras. -/
lemma isRotaBaxterHom_zero (P₁ : A →ₗ[R] A) (P₂ : B →ₗ[R] B) :
    IsRotaBaxterHom P₁ P₂ (0 : A →ₗ[R] B) :=
  ⟨fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul],
   fun _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩

/-- The identity linear map $\mathrm{id}_A : A \to_R A$ is a morphism of Rota–Baxter algebras. -/
lemma isRotaBaxterHom_id (P : A →ₗ[R] A) : IsRotaBaxterHom P P LinearMap.id :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end RotaBaxterMorphisms

section BundledRotaBaxterMorphisms

/-- Bundled morphism of Rota–Baxter algebras from $(A, P_1)$ to $(B, P_2)$: an $R$-linear
non-unital ring homomorphism intertwining $P_1$ and $P_2$. -/
structure RotaBaxterHom {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [NonUnitalNonAssocSemiring B] [Module R B]
    (P₁ : A →ₗ[R] A) (P₂ : B →ₗ[R] B) extends A →ₗ[R] B where
  /-- Compatibility with multiplication: $f(x y) = f(x) f(y)$. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Intertwining of the operators: $f(P_1(x)) = P_2(f(x))$. -/
  map_op' : ∀ x : A, toFun (P₁ x) = P₂ (toFun x)

namespace RotaBaxterHom

variable {R A B C : Type*} [Semiring R]
  [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]
  [NonUnitalNonAssocSemiring C] [Module R C]
  {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {P₃ : C →ₗ[R] C}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : RotaBaxterHom P₁ P₂ → A →ₗ[R] B)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `FunLike` instance for bundled Rota–Baxter morphisms. -/
instance instFunLike : FunLike (RotaBaxterHom P₁ P₂) A B where
  coe f := f.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- Two bundled Rota–Baxter morphisms are equal if they agree pointwise on $A$. -/
@[ext]
theorem ext {f g : RotaBaxterHom P₁ P₂} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `LinearMapClass` instance for bundled Rota–Baxter morphisms over $R$. -/
instance instLinearMapClass : LinearMapClass (RotaBaxterHom P₁ P₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- `MulHomClass` instance for bundled Rota–Baxter morphisms. -/
instance instMulHomClass : MulHomClass (RotaBaxterHom P₁ P₂) A B where
  map_mul f := f.map_mul'

/-- Coercion of a bundled Rota–Baxter morphism to its underlying $R$-linear map. -/
instance instCoeOutLinearMap : CoeOut (RotaBaxterHom P₁ P₂) (A →ₗ[R] B) where
  coe := toLinearMap

@[simp, grind =] lemma coe_toLinearMap (f : RotaBaxterHom P₁ P₂) : ⇑f.toLinearMap = ⇑f := rfl

@[simp, grind =]
lemma toLinearMap_apply (f : RotaBaxterHom P₁ P₂) (x : A) : f.toLinearMap x = f x := rfl

@[simp, grind =]
lemma mk_apply (f : A →ₗ[R] B) (hmul : ∀ x y : A, f (x * y) = f x * f y)
    (hop : ∀ x : A, f (P₁ x) = P₂ (f x)) (x : A) :
    (⟨f, hmul, hop⟩ : RotaBaxterHom P₁ P₂) x = f x := rfl

@[simp, grind =] lemma map_op (f : RotaBaxterHom P₁ P₂) (x : A) : f (P₁ x) = P₂ (f x) :=
  f.map_op' x

/-- Every bundled `RotaBaxterHom` satisfies `IsRotaBaxterHom` on its underlying linear map. -/
theorem isRotaBaxterHom (f : RotaBaxterHom P₁ P₂) : IsRotaBaxterHom P₁ P₂ f.toLinearMap :=
  ⟨f.map_mul', f.map_op'⟩

/-- Construct a bundled `RotaBaxterHom` from an $R$-linear map satisfying `IsRotaBaxterHom`. -/
@[expose]
def ofIsRotaBaxterHom (f : A →ₗ[R] B) (hf : IsRotaBaxterHom P₁ P₂ f) : RotaBaxterHom P₁ P₂ :=
  ⟨f, hf.1, hf.2⟩

lemma ofIsRotaBaxterHom_def (f : A →ₗ[R] B) (hf : IsRotaBaxterHom P₁ P₂ f) :
    ofIsRotaBaxterHom f hf = ⟨f, hf.1, hf.2⟩ := by rfl

@[simp, grind =]
lemma ofIsRotaBaxterHom_apply (f : A →ₗ[R] B) (hf : IsRotaBaxterHom P₁ P₂ f) (x : A) :
    ofIsRotaBaxterHom f hf x = f x := by rfl

@[simp, grind =]
lemma toLinearMap_ofIsRotaBaxterHom (f : A →ₗ[R] B) (hf : IsRotaBaxterHom P₁ P₂ f) :
    (ofIsRotaBaxterHom f hf).toLinearMap = f := by rfl

/-- The zero linear map $0 : A \to_R B$ as a morphism of Rota–Baxter algebras. -/
instance instZero : Zero (RotaBaxterHom P₁ P₂) where
  zero := ofIsRotaBaxterHom 0 (isRotaBaxterHom_zero P₁ P₂)

@[simp, grind =] lemma zero_apply (x : A) : (0 : RotaBaxterHom P₁ P₂) x = 0 := by rfl

@[simp, grind =] lemma toLinearMap_zero : (0 : RotaBaxterHom P₁ P₂).toLinearMap = 0 := by rfl

/-- The identity morphism of a Rota–Baxter algebra $(A, P)$. -/
@[expose] def id (P : A →ₗ[R] A) : RotaBaxterHom P P :=
  ofIsRotaBaxterHom LinearMap.id (isRotaBaxterHom_id P)

lemma id_def (P : A →ₗ[R] A) :
    id P = ofIsRotaBaxterHom LinearMap.id (isRotaBaxterHom_id P) := by rfl

@[simp, grind =] lemma id_apply (P : A →ₗ[R] A) (x : A) : id P x = x := by rfl

@[simp, grind =] lemma toLinearMap_id (P : A →ₗ[R] A) : (id P).toLinearMap = LinearMap.id := by rfl

/-- Composition of bundled Rota–Baxter morphisms. -/
@[expose] def comp (g : RotaBaxterHom P₂ P₃) (f : RotaBaxterHom P₁ P₂) : RotaBaxterHom P₁ P₃ :=
  ofIsRotaBaxterHom (g.toLinearMap.comp f.toLinearMap) (g.isRotaBaxterHom.comp f.isRotaBaxterHom)

lemma comp_def (g : RotaBaxterHom P₂ P₃) (f : RotaBaxterHom P₁ P₂) :
    g.comp f = ofIsRotaBaxterHom (g.toLinearMap.comp f.toLinearMap)
      (g.isRotaBaxterHom.comp f.isRotaBaxterHom) := by rfl

@[simp, grind =]
lemma comp_apply (g : RotaBaxterHom P₂ P₃) (f : RotaBaxterHom P₁ P₂) (x : A) :
    (g.comp f) x = g (f x) := by rfl

@[simp, grind =]
lemma toLinearMap_comp (g : RotaBaxterHom P₂ P₃) (f : RotaBaxterHom P₁ P₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- Composition of bundled Rota–Baxter morphisms is associative. -/
theorem comp_assoc {D : Type*} [NonUnitalNonAssocSemiring D] [Module R D] {P₄ : D →ₗ[R] D}
    (h : RotaBaxterHom P₃ P₄) (g : RotaBaxterHom P₂ P₃) (f : RotaBaxterHom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl

/-- Left identity law for composition of bundled Rota–Baxter morphisms. -/
@[simp, grind =]
theorem id_comp (f : RotaBaxterHom P₁ P₂) : (id P₂).comp f = f := by ext; rfl

/-- Right identity law for composition of bundled Rota–Baxter morphisms. -/
@[simp, grind =]
theorem comp_id (f : RotaBaxterHom P₁ P₂) : f.comp (id P₁) = f := by ext; rfl

end RotaBaxterHom

end BundledRotaBaxterMorphisms

section AssociativeBimodules

namespace RotaBaxter

/-- Predicate expressing that left and right $R$-bilinear action maps
$l : A \to_R (M \to_R M)$ and $r : M \to_R (A \to_R M)$ satisfy the associative $A$-bimodule
identities $(a a') \cdot_M m = a \cdot_M (a' \cdot_M m)$,
$(a \cdot_M m) \cdot_M a' = a \cdot_M (m \cdot_M a')$, and
$(m \cdot_M a) \cdot_M a' = m \cdot_M (a a')$. -/
@[expose] def IsBimodulePair {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [AddCommMonoid M] [Module R M]
    (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M) : Prop :=
  (∀ (a a' : A) (m : M), l (a * a') m = l a (l a' m)) ∧
    (∀ (a : A) (m : M) (a' : A), r (l a m) a' = l a (r m a')) ∧
    (∀ (m : M) (a a' : A), r (r m a) a' = r m (a * a'))

/-- Definitional characterization of `RotaBaxter.IsBimodulePair`. -/
@[simp, grind =]
lemma isBimodulePair_iff {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [AddCommMonoid M] [Module R M]
    (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M) :
    IsBimodulePair l r ↔
      (∀ (a a' : A) (m : M), l (a * a') m = l a (l a' m)) ∧
        (∀ (a : A) (m : M) (a' : A), r (l a m) a' = l a (r m a')) ∧
        (∀ (m : M) (a a' : A), r (r m a) a' = r m (a * a')) := Iff.rfl

/-- Zero left and right bilinear actions satisfy the associative bimodule identities. -/
lemma isBimodulePair_zero (R A M : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [AddCommMonoid M] [Module R M] :
    IsBimodulePair (0 : A →ₗ[R] M →ₗ[R] M) (0 : M →ₗ[R] A →ₗ[R] M) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Left and right algebra multiplication on $A$ satisfy the associative bimodule identities. -/
theorem isBimodulePair_adjoint (R A : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsBimodulePair (LinearMap.mul R A) (LinearMap.mul R A) :=
  ⟨fun a a' m ↦ mul_assoc a a' m, fun a m a' ↦ mul_assoc a m a', fun m a a' ↦ mul_assoc m a a'⟩

/-- Bundled associative bimodule structure on an $R$-module $M$ over a (not necessarily unital)
associative $R$-algebra $A$, consisting of left and right $R$-bilinear actions satisfying left,
middle, and right associativity. -/
@[ext]
structure Bimodule (R A M : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [AddCommMonoid M] [Module R M] where
  /-- The left $R$-bilinear action $(a, m) \mapsto a \cdot_M m$. -/
  lsmul : A →ₗ[R] M →ₗ[R] M
  /-- The right $R$-bilinear action $(m, a) \mapsto m \cdot_M a$. -/
  rsmul : M →ₗ[R] A →ₗ[R] M
  /-- Left associativity $(a a') \cdot_M m = a \cdot_M (a' \cdot_M m)$. -/
  lsmul_mul' : ∀ (a a' : A) (m : M), lsmul (a * a') m = lsmul a (lsmul a' m)
  /-- Middle associativity $(a \cdot_M m) \cdot_M a' = a \cdot_M (m \cdot_M a')$. -/
  rsmul_lsmul' : ∀ (a : A) (m : M) (a' : A), rsmul (lsmul a m) a' = lsmul a (rsmul m a')
  /-- Right associativity $(m \cdot_M a) \cdot_M a' = m \cdot_M (a a')$. -/
  rsmul_mul' : ∀ (m : M) (a a' : A), rsmul (rsmul m a) a' = rsmul m (a * a')

namespace Bimodule

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [AddCommMonoid M] [Module R M]

lemma lsmul_mul (B : Bimodule R A M) (a a' : A) (m : M) :
    B.lsmul (a * a') m = B.lsmul a (B.lsmul a' m) := B.lsmul_mul' a a' m

lemma rsmul_lsmul (B : Bimodule R A M) (a : A) (m : M) (a' : A) :
    B.rsmul (B.lsmul a m) a' = B.lsmul a (B.rsmul m a') := B.rsmul_lsmul' a m a'

lemma rsmul_mul (B : Bimodule R A M) (m : M) (a a' : A) :
    B.rsmul (B.rsmul m a) a' = B.rsmul m (a * a') := B.rsmul_mul' m a a'

/-- Every `RotaBaxter.Bimodule` satisfies `RotaBaxter.IsBimodulePair` on its left and right
bilinear actions. -/
theorem isBimodulePair (B : Bimodule R A M) : IsBimodulePair B.lsmul B.rsmul :=
  ⟨B.lsmul_mul', B.rsmul_lsmul', B.rsmul_mul'⟩

/-- Construct a `RotaBaxter.Bimodule` from left and right $R$-bilinear actions satisfying
`RotaBaxter.IsBimodulePair`. -/
@[expose] def ofIsBimodulePair (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M)
    (h : IsBimodulePair l r) : Bimodule R A M := ⟨l, r, h.1, h.2.1, h.2.2⟩

lemma ofIsBimodulePair_def (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M)
    (h : IsBimodulePair l r) : ofIsBimodulePair l r h = ⟨l, r, h.1, h.2.1, h.2.2⟩ := by rfl

@[simp, grind =]
lemma ofIsBimodulePair_lsmul (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M)
    (h : IsBimodulePair l r) : (ofIsBimodulePair l r h).lsmul = l := by rfl

@[simp, grind =]
lemma ofIsBimodulePair_rsmul (l : A →ₗ[R] M →ₗ[R] M) (r : M →ₗ[R] A →ₗ[R] M)
    (h : IsBimodulePair l r) : (ofIsBimodulePair l r h).rsmul = r := by rfl

/-- The trivial associative $A$-bimodule structure on $M$ with zero left and right actions. -/
instance instZero : Zero (Bimodule R A M) where
  zero := ofIsBimodulePair 0 0 (isBimodulePair_zero R A M)

@[simp, grind =] lemma zero_lsmul : (0 : Bimodule R A M).lsmul = 0 := by rfl

@[simp, grind =] lemma zero_rsmul : (0 : Bimodule R A M).rsmul = 0 := by rfl

variable (R A) in
/-- The regular (adjoint) associative $A$-bimodule structure on $A$, given by left and right
multiplication in $A$. -/
@[expose] def adjoint [IsScalarTower R A A] [SMulCommClass R A A] : Bimodule R A A :=
  ofIsBimodulePair (LinearMap.mul R A) (LinearMap.mul R A) (isBimodulePair_adjoint R A)

variable (R A) in
lemma adjoint_def [IsScalarTower R A A] [SMulCommClass R A A] :
    adjoint R A =
      ofIsBimodulePair (LinearMap.mul R A) (LinearMap.mul R A) (isBimodulePair_adjoint R A) := by
  rfl

@[simp, grind =]
lemma adjoint_lsmul_apply [IsScalarTower R A A] [SMulCommClass R A A] (a b : A) :
    (adjoint R A).lsmul a b = a * b := by rfl

@[simp, grind =]
lemma adjoint_rsmul_apply [IsScalarTower R A A] [SMulCommClass R A A] (a b : A) :
    (adjoint R A).rsmul a b = a * b := by rfl

end Bimodule

end RotaBaxter

end AssociativeBimodules

section RelativeRotaBaxterOperators

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [AddCommMonoid M] [Module R M]

/-- Let $B$ be an associative $A$-bimodule structure on $M$. An $R$-linear map $T : M \to_R A$ is a
relative Rota–Baxter operator (or $\mathcal{O}$-operator) with respect to $B$ if
$T(m) T(m') = T(T(m) \cdot_M m' + m \cdot_M T(m'))$ for all $m, m' \in M$. -/
@[expose] def IsRelRotaBaxterOperator (B : RotaBaxter.Bimodule R A M) (T : M →ₗ[R] A) : Prop :=
  ∀ m m' : M, T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m'))

/-- Definitional characterization of `IsRelRotaBaxterOperator`. -/
@[simp, grind =]
lemma isRelRotaBaxterOperator_iff (B : RotaBaxter.Bimodule R A M) (T : M →ₗ[R] A) :
    IsRelRotaBaxterOperator B T ↔
      ∀ m m' : M, T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m')) := Iff.rfl

lemma IsRelRotaBaxterOperator.map_mul_map {B : RotaBaxter.Bimodule R A M} {T : M →ₗ[R] A}
    (hT : IsRelRotaBaxterOperator B T) (m m' : M) :
    T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m')) := hT m m'

/-- The zero $R$-linear map $0 : M \to_R A$ is a relative Rota–Baxter operator for any associative
bimodule $B$. -/
lemma isRelRotaBaxterOperator_zero (B : RotaBaxter.Bimodule R A M) :
    IsRelRotaBaxterOperator B (0 : M →ₗ[R] A) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, zero_mul]

/-- On the trivial bimodule $\mathcal{B}_0 = 0$, an $R$-linear map $T : M \to_R A$ is a
relative Rota–Baxter operator if and only if $T(m) T(m') = 0$ for all $m, m' \in M$. -/
@[simp high, grind =]
theorem isRelRotaBaxterOperator_zero_bimodule_iff (T : M →ₗ[R] A) :
    IsRelRotaBaxterOperator (0 : RotaBaxter.Bimodule R A M) T ↔
      ∀ m m' : M, T m * T m' = 0 := by
  simp only [isRelRotaBaxterOperator_iff, RotaBaxter.Bimodule.zero_lsmul, LinearMap.zero_apply,
    RotaBaxter.Bimodule.zero_rsmul, add_zero, map_zero]

/-- Any $R$-scalar multiple of a relative Rota–Baxter operator is a relative Rota–Baxter
operator. -/
theorem IsRelRotaBaxterOperator.smul [IsScalarTower R A A] [SMulCommClass R A A]
    {B : RotaBaxter.Bimodule R A M} {T : M →ₗ[R] A} (hT : IsRelRotaBaxterOperator B T) (c : R) :
    IsRelRotaBaxterOperator B (c • T) := by
  intro m m'
  simp only [LinearMap.smul_apply]
  calc (c • T m) * (c • T m')
      = c • (c • (T m * T m')) := by rw [smul_mul_assoc, mul_smul_comm]
    _ = c • (c • T (B.lsmul (T m) m' + B.rsmul m (T m'))) := by rw [hT.map_mul_map m m']
    _ = c • T (c • (B.lsmul (T m) m' + B.rsmul m (T m'))) := by rw [← map_smul]
    _ = c • T (B.lsmul (c • T m) m' + B.rsmul m (c • T m')) := by
        congr 2; rw [smul_add, map_smul, LinearMap.smul_apply, map_smul]

/-- An $R$-linear map $P : A \to_R A$ is a relative Rota–Baxter operator on the regular (adjoint)
$A$-bimodule if and only if $P$ is a Rota–Baxter operator of weight $0$ on $A$. -/
@[grind =]
theorem isRelRotaBaxterOperator_adjoint_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (P : A →ₗ[R] A) :
    IsRelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A) P ↔
      IsRotaBaxterOperator (0 : R) P :=
  (isRotaBaxterOperator_zero_weight_iff P).symm

end RelativeRotaBaxterOperators

section BundledRelativeRotaBaxterOperators

/-- Bundled relative Rota–Baxter ($\mathcal{O}$-) operator from an associative $A$-bimodule $M$ to
$A$ over $R$. -/
structure RelRotaBaxterOperator {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [AddCommMonoid M] [Module R M] (B : RotaBaxter.Bimodule R A M)
    extends M →ₗ[R] A where
  /-- The relative Rota–Baxter ($\mathcal{O}$-operator) identity:
  $T(m) T(m') = T(T(m) \cdot_M m' + m \cdot_M T(m'))$. -/
  map_mul_map' : ∀ m m' : M,
    toFun m * toFun m' = toFun (B.lsmul (toFun m) m' + B.rsmul m (toFun m'))

namespace RelRotaBaxterOperator

variable {R A M : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [AddCommMonoid M] [Module R M] {B : RotaBaxter.Bimodule R A M}

lemma toLinearMap_injective :
    Function.Injective (toLinearMap : RelRotaBaxterOperator B → M →ₗ[R] A)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled relative Rota–Baxter operators. -/
instance instFunLike : FunLike (RelRotaBaxterOperator B) M A where
  coe T := T.toFun
  coe_injective _ _ h := toLinearMap_injective (LinearMap.ext (congr_fun h))

/-- Two bundled relative Rota–Baxter operators are equal if they agree pointwise on $M$. -/
@[ext]
theorem ext {T S : RelRotaBaxterOperator B} (h : ∀ m : M, T m = S m) : T = S :=
  DFunLike.ext T S h

/-- `LinearMapClass` instance for bundled relative Rota–Baxter operators over $R$. -/
instance instLinearMapClass : LinearMapClass (RelRotaBaxterOperator B) R M A where
  map_add T := T.map_add'
  map_smulₛₗ T := T.map_smul'

/-- Coercion of a bundled relative Rota–Baxter operator to its underlying $R$-linear map. -/
instance instCoeOutLinearMap : CoeOut (RelRotaBaxterOperator B) (M →ₗ[R] A) where
  coe := toLinearMap

@[simp, grind =] lemma coe_toLinearMap (T : RelRotaBaxterOperator B) : ⇑T.toLinearMap = ⇑T := rfl

@[simp, grind =]
lemma toLinearMap_apply (T : RelRotaBaxterOperator B) (m : M) : T.toLinearMap m = T m := rfl

@[simp, grind =]
lemma mk_apply (T : M →ₗ[R] A) (hT : IsRelRotaBaxterOperator B T) (m : M) :
    (⟨T, hT⟩ : RelRotaBaxterOperator B) m = T m := rfl

lemma map_mul_map (T : RelRotaBaxterOperator B) (m m' : M) :
    T m * T m' = T (B.lsmul (T m) m' + B.rsmul m (T m')) := T.map_mul_map' m m'

/-- Every bundled `RelRotaBaxterOperator` satisfies `IsRelRotaBaxterOperator`. -/
theorem isRelRotaBaxterOperator (T : RelRotaBaxterOperator B) :
    IsRelRotaBaxterOperator B T.toLinearMap := T.map_mul_map'

/-- Construct a bundled `RelRotaBaxterOperator` from an $R$-linear map satisfying
`IsRelRotaBaxterOperator`. -/
@[expose] def ofIsRelRotaBaxterOperator (T : M →ₗ[R] A) (hT : IsRelRotaBaxterOperator B T) :
    RelRotaBaxterOperator B := ⟨T, hT⟩

lemma ofIsRelRotaBaxterOperator_def (T : M →ₗ[R] A) (hT : IsRelRotaBaxterOperator B T) :
    ofIsRelRotaBaxterOperator T hT = ⟨T, hT⟩ := by rfl

@[simp, grind =]
lemma ofIsRelRotaBaxterOperator_apply (T : M →ₗ[R] A) (hT : IsRelRotaBaxterOperator B T)
    (m : M) : ofIsRelRotaBaxterOperator T hT m = T m := by rfl

@[simp, grind =]
lemma toLinearMap_ofIsRelRotaBaxterOperator (T : M →ₗ[R] A) (hT : IsRelRotaBaxterOperator B T) :
    (ofIsRelRotaBaxterOperator T hT).toLinearMap = T := by rfl

/-- The zero relative Rota–Baxter operator $0 : M \to_R A$. -/
instance instZero : Zero (RelRotaBaxterOperator B) where
  zero := ⟨0, isRelRotaBaxterOperator_zero B⟩

@[simp, grind =] lemma zero_apply (m : M) : (0 : RelRotaBaxterOperator B) m = 0 := by rfl

@[simp, grind =] lemma toLinearMap_zero :
    (0 : RelRotaBaxterOperator B).toLinearMap = 0 := by rfl

/-- Scalar multiplication of $R$ on bundled relative Rota–Baxter operators. -/
instance instMulAction [IsScalarTower R A A] [SMulCommClass R A A] :
    MulAction R (RelRotaBaxterOperator B) where
  smul c T := ⟨c • T.toLinearMap, T.isRelRotaBaxterOperator.smul c⟩
  one_smul T := ext fun m ↦ one_smul R (T m)
  mul_smul c₁ c₂ T := ext fun m ↦ mul_smul c₁ c₂ (T m)

@[simp, grind =]
lemma smul_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (T : RelRotaBaxterOperator B) (m : M) : (c • T) m = c • T m := rfl

@[simp, grind =]
lemma toLinearMap_smul [IsScalarTower R A A] [SMulCommClass R A A]
    (c : R) (T : RelRotaBaxterOperator B) : (c • T).toLinearMap = c • T.toLinearMap := rfl

variable (R A) in
/-- Canonical equivalence between bundled relative Rota–Baxter operators on the adjoint bimodule
$A$ and bundled Rota–Baxter operators of weight $0$ on $A$. -/
@[expose] def adjointEquiv [IsScalarTower R A A] [SMulCommClass R A A] :
    RelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A) ≃ RotaBaxterOperator (0 : R) A where
  toFun T := ⟨T.toLinearMap, (isRelRotaBaxterOperator_adjoint_iff T.toLinearMap).mp T.map_mul_map'⟩
  invFun P := ⟨P.toLinearMap,
    (isRelRotaBaxterOperator_adjoint_iff P.toLinearMap).mpr P.map_mul_map'⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (R A) in
lemma adjointEquiv_def [IsScalarTower R A A] [SMulCommClass R A A] :
    adjointEquiv R A =
      ⟨fun T ↦ ⟨T.toLinearMap,
        (isRelRotaBaxterOperator_adjoint_iff T.toLinearMap).mp T.map_mul_map'⟩,
       fun P ↦ ⟨P.toLinearMap,
         (isRelRotaBaxterOperator_adjoint_iff P.toLinearMap).mpr P.map_mul_map'⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
lemma adjointEquiv_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (T : RelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A)) (x : A) :
    adjointEquiv R A T x = T x := by rfl

@[simp, grind =]
lemma adjointEquiv_toLinearMap [IsScalarTower R A A] [SMulCommClass R A A]
    (T : RelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A)) :
    (adjointEquiv R A T).toLinearMap = T.toLinearMap := by rfl

@[simp, grind =]
lemma adjointEquiv_symm_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator (0 : R) A) (x : A) : (adjointEquiv R A).symm P x = P x := by rfl

@[simp, grind =]
lemma adjointEquiv_symm_toLinearMap [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator (0 : R) A) :
    ((adjointEquiv R A).symm P).toLinearMap = P.toLinearMap := by rfl

variable (R A) in
/-- `RelRotaBaxterOperator.adjointEquiv` maps the zero relative Rota–Baxter operator to the zero
weight-$0$ Rota–Baxter operator. -/
@[simp, grind =]
theorem adjointEquiv_zero [IsScalarTower R A A] [SMulCommClass R A A] :
    adjointEquiv R A 0 = 0 := by rfl

/-- `RelRotaBaxterOperator.adjointEquiv` commutes with $R$-scalar multiplication. -/
@[simp, grind =]
theorem adjointEquiv_smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (T : RelRotaBaxterOperator (RotaBaxter.Bimodule.adjoint R A)) :
    adjointEquiv R A (c • T) = c • adjointEquiv R A T := by rfl

variable (R A) in
/-- The inverse of `RelRotaBaxterOperator.adjointEquiv` maps the zero weight-$0$ Rota–Baxter
operator to the zero relative Rota–Baxter operator. -/
@[simp, grind =]
theorem adjointEquiv_symm_zero [IsScalarTower R A A] [SMulCommClass R A A] :
    (adjointEquiv R A).symm 0 = 0 := by rfl

/-- The inverse of `RelRotaBaxterOperator.adjointEquiv` commutes with $R$-scalar multiplication. -/
@[simp, grind =]
theorem adjointEquiv_symm_smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    (P : RotaBaxterOperator (0 : R) A) :
    (adjointEquiv R A).symm (c • P) = c • (adjointEquiv R A).symm P := by rfl

end RelRotaBaxterOperator

end BundledRelativeRotaBaxterOperators

section UnitalBimoduleBridge

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

namespace RotaBaxter.Bimodule

variable (R A M) in
/-- Canonical associative $A$-bimodule structure associated to Mathlib's two-sided module classes
`Module` (over $A$ and $A^{\mathrm{op}}$ on $M$) and `SMulCommClass` over a unital $R$-algebra
$A$. -/
@[expose] def ofModule : Bimodule R A M where
  lsmul := LinearMap.mk₂ R (· • ·) add_smul smul_assoc smul_add
    (fun r a m ↦ (smul_comm r a m).symm)
  rsmul := LinearMap.mk₂ R (fun m a ↦ MulOpposite.op a • m)
    (fun m₁ m₂ a ↦ smul_add (MulOpposite.op a) m₁ m₂)
    (fun r m a ↦ (smul_comm r (MulOpposite.op a) m).symm)
    (fun m a b ↦ (MulOpposite.op_add a b).symm ▸ add_smul (MulOpposite.op a) (MulOpposite.op b) m)
    (fun r m a ↦ (MulOpposite.op_smul r a).symm ▸ smul_assoc r (MulOpposite.op a) m)
  lsmul_mul' a a' m := mul_smul a a' m
  rsmul_lsmul' a m a' := (smul_comm a (MulOpposite.op a') m).symm
  rsmul_mul' m a a' := (mul_smul (MulOpposite.op a') (MulOpposite.op a) m).symm

variable (R A M) in
lemma ofModule_def :
    ofModule R A M =
      ⟨LinearMap.mk₂ R (· • ·) add_smul smul_assoc smul_add
        (fun r a m ↦ (smul_comm r a m).symm),
       LinearMap.mk₂ R (fun m a ↦ MulOpposite.op a • m)
        (fun m₁ m₂ a ↦ smul_add (MulOpposite.op a) m₁ m₂)
        (fun r m a ↦ (smul_comm r (MulOpposite.op a) m).symm)
        (fun m a b ↦
          (MulOpposite.op_add a b).symm ▸ add_smul (MulOpposite.op a) (MulOpposite.op b) m)
        (fun r m a ↦ (MulOpposite.op_smul r a).symm ▸ smul_assoc r (MulOpposite.op a) m),
       fun a a' m ↦ mul_smul a a' m,
       fun a m a' ↦ (smul_comm a (MulOpposite.op a') m).symm,
       fun m a a' ↦ (mul_smul (MulOpposite.op a') (MulOpposite.op a) m).symm⟩ := by rfl

@[simp, grind =]
lemma ofModule_lsmul_apply (a : A) (m : M) : (ofModule R A M).lsmul a m = a • m := by rfl

@[simp, grind =]
lemma ofModule_rsmul_apply (m : M) (a : A) :
    (ofModule R A M).rsmul m a = MulOpposite.op a • m := by rfl

variable (R A) in
/-- Over a unital $R$-algebra $A$, the Mathlib bimodule `RotaBaxter.Bimodule.ofModule` on $A$
itself coincides with `RotaBaxter.Bimodule.adjoint`. -/
@[simp, grind =]
theorem ofModule_self_eq_adjoint : ofModule R A A = adjoint R A := by
  ext a b <;> rfl

end RotaBaxter.Bimodule

/-- Over a unital $R$-algebra $A$ and two-sided Mathlib module $M$, `IsRelRotaBaxterOperator` with
respect to `RotaBaxter.Bimodule.ofModule` reads
$T(m) T(m') = T(T(m) \cdot m' + \mathrm{op}(T(m')) \cdot m)$. -/
theorem isRelRotaBaxterOperator_ofModule_iff (T : M →ₗ[R] A) :
    IsRelRotaBaxterOperator (RotaBaxter.Bimodule.ofModule R A M) T ↔
      ∀ m m' : M, T m * T m' = T (T m • m' + MulOpposite.op (T m') • m) := Iff.rfl

/-- Over a unital $R$-algebra $A$, an $R$-linear endomorphism $P : A \to_R A$ is a relative
Rota–Baxter operator with respect to `RotaBaxter.Bimodule.ofModule` on $A$ itself if and only if
$P$ is a Rota–Baxter operator of weight $0$ on $A$. -/
@[grind =]
theorem isRelRotaBaxterOperator_ofModule_self_iff (P : A →ₗ[R] A) :
    IsRelRotaBaxterOperator (RotaBaxter.Bimodule.ofModule R A A) P ↔
      IsRotaBaxterOperator (0 : R) P := by
  rw [RotaBaxter.Bimodule.ofModule_self_eq_adjoint, isRelRotaBaxterOperator_adjoint_iff]

end UnitalBimoduleBridge

section RotaBaxterConjugation

variable {R : Type*} [CommRing R] {w : R} {A : Type*} [NonUnitalNonAssocRing A] [Module R A]

namespace RotaBaxter

variable (w) in
/-- Given a weight $w \in R$ and an $R$-linear operator $P : A \to_R A$, the conjugate (or dual)
operator is $\widetilde{P} = -w\,\mathrm{id}_A - P$. -/
@[expose] def conj (P : A →ₗ[R] A) : A →ₗ[R] A := -(w • LinearMap.id) - P

variable (w) in
lemma conj_def (P : A →ₗ[R] A) : conj w P = -(w • LinearMap.id) - P := by rfl

variable (w) in
/-- Pointwise evaluation of `RotaBaxter.conj` at $x \in A$. -/
@[simp, grind =]
lemma conj_apply (P : A →ₗ[R] A) (x : A) : conj w P x = -(w • x) - P x := by rfl

variable (w) in
/-- Conjugating a linear operator twice at weight $w$ returns the original operator. -/
@[simp, grind =]
theorem conj_conj (P : A →ₗ[R] A) : conj w (conj w P) = P :=
  LinearMap.ext fun x ↦ sub_sub_cancel (-(w • x)) (P x)

/-- At weight $-1$, the conjugate operator $\widetilde{P}_{-1}$ is $\mathrm{id}_A - P$. -/
@[grind =]
theorem conj_neg_one (P : A →ₗ[R] A) : conj (-1 : R) P = LinearMap.id - P := by
  ext x
  simp only [conj_apply, neg_one_smul, neg_neg, LinearMap.sub_apply, LinearMap.id_apply]

end RotaBaxter

/-- If $P : A \to_R A$ is a Rota–Baxter operator of weight $w$, then its conjugate operator
$\widetilde{P} = -w\,\mathrm{id}_A - P$ is also a Rota–Baxter operator of weight $w$. -/
theorem IsRotaBaxterOperator.conj [IsScalarTower R A A] [SMulCommClass R A A]
    {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) :
    IsRotaBaxterOperator w (RotaBaxter.conj w P) := by
  intro x y
  have h1 : RotaBaxter.conj w P x * y + x * RotaBaxter.conj w P y + w • (x * y) =
      -(P x * y + x * P y + w • (x * y)) := by
    simp only [RotaBaxter.conj_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm]
    grind
  rw [h1, map_neg]
  simp only [RotaBaxter.conj_apply, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, hP.map_mul_map x y]
  grind

variable (w) in
/-- An $R$-linear operator $P : A \to_R A$ is a Rota–Baxter operator of weight $w$ if and only if
its conjugate operator $\widetilde{P} = -w\,\mathrm{id}_A - P$ is a Rota–Baxter operator of weight
$w$. -/
@[grind =]
theorem isRotaBaxterOperator_conj_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (P : A →ₗ[R] A) : IsRotaBaxterOperator w (RotaBaxter.conj w P) ↔ IsRotaBaxterOperator w P :=
  ⟨fun h ↦ RotaBaxter.conj_conj w P ▸ h.conj, IsRotaBaxterOperator.conj⟩

variable (w) in
/-- For any scalar $w \in R$, the scalar multiple $-w\,\mathrm{id}_A : A \to_R A$ is a Rota–Baxter
operator of weight $w$. -/
theorem isRotaBaxterOperator_neg_smul_id [IsScalarTower R A A] [SMulCommClass R A A] :
    IsRotaBaxterOperator w (-w • LinearMap.id : A →ₗ[R] A) := by
  have h0 : RotaBaxter.conj w (0 : A →ₗ[R] A) = -w • LinearMap.id := by
    ext x
    simp only [RotaBaxter.conj_apply, LinearMap.zero_apply, sub_zero, neg_smul,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact h0 ▸ (isRotaBaxterOperator_zero w).conj

/-- Every idempotent $R$-algebra endomorphism $P : A \to_R A$ (satisfying $P(x y) = P(x) P(y)$ and
$P(P(x)) = P(x)$ for all $x, y \in A$) is a Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_neg_one_of_idempotent_mul {R : Type*} [Ring R]
    {A : Type*} [NonUnitalNonAssocRing A] [Module R A] (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) :
    IsRotaBaxterOperator (-1 : R) P :=
  fun x y ↦ by
    simp only [neg_one_smul, ← sub_eq_add_neg, map_sub, map_add, hmul, hidem, add_sub_cancel_right]

/-- Over a commutative ring $R$ with $R$-bilinear multiplication on $A$, if $P : A \to_R A$ is an
idempotent multiplicative $R$-linear endomorphism, then $\mathrm{id}_A - P$ is also a Rota–Baxter
operator of weight $-1$. -/
theorem isRotaBaxterOperator_neg_one_id_sub_of_idempotent_mul
    [IsScalarTower R A A] [SMulCommClass R A A] (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) :
    IsRotaBaxterOperator (-1 : R) (LinearMap.id - P) := by
  rw [← RotaBaxter.conj_neg_one P]
  exact (isRotaBaxterOperator_neg_one_of_idempotent_mul P hmul hidem).conj

/-- Every morphism of Rota–Baxter algebras $f : (A, P_1) \to_R (B, P_2)$ is also a morphism
between the weight-$w$ conjugate operators $(A, \widetilde{P_1}) \to_R (B, \widetilde{P_2})$. -/
theorem IsRotaBaxterHom.conj {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {f : A →ₗ[R] B}
    (w : R) (hf : IsRotaBaxterHom P₁ P₂ f) :
    IsRotaBaxterHom (RotaBaxter.conj w P₁) (RotaBaxter.conj w P₂) f :=
  ⟨hf.map_mul, fun x ↦ by
    simp only [RotaBaxter.conj_apply, map_sub, map_neg, map_smul, hf.map_op]⟩

/-- Bundled Rota–Baxter morphism induced on weight-$w$ conjugate operators. -/
@[expose] def RotaBaxterHom.conj {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (w : R) (f : RotaBaxterHom P₁ P₂) :
    RotaBaxterHom (RotaBaxter.conj w P₁) (RotaBaxter.conj w P₂) :=
  RotaBaxterHom.ofIsRotaBaxterHom f.toLinearMap (f.isRotaBaxterHom.conj w)

lemma RotaBaxterHom.conj_def {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (w : R) (f : RotaBaxterHom P₁ P₂) :
    f.conj w = RotaBaxterHom.ofIsRotaBaxterHom f.toLinearMap (f.isRotaBaxterHom.conj w) := by rfl

@[simp, grind =]
lemma RotaBaxterHom.conj_apply {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} (w : R) (f : RotaBaxterHom P₁ P₂) (x : A) :
    f.conj w x = f x := by rfl

namespace RotaBaxterOperator

/-- The conjugate Rota–Baxter operator $\widetilde{P} = -w\,\mathrm{id}_A - P$ of weight $w$. -/
@[expose] def conj [IsScalarTower R A A] [SMulCommClass R A A] (P : RotaBaxterOperator w A) :
    RotaBaxterOperator w A :=
  ⟨RotaBaxter.conj w P.toLinearMap, P.isRotaBaxterOperator.conj⟩

lemma conj_def [IsScalarTower R A A] [SMulCommClass R A A] (P : RotaBaxterOperator w A) :
    P.conj = ⟨RotaBaxter.conj w P.toLinearMap, P.isRotaBaxterOperator.conj⟩ := by rfl

@[simp, grind =]
lemma conj_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) (x : A) : P.conj x = -(w • x) - P x := by rfl

@[simp, grind =]
lemma toLinearMap_conj [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) : P.conj.toLinearMap = RotaBaxter.conj w P.toLinearMap := by rfl

/-- Conjugating a bundled Rota–Baxter operator twice returns the original operator. -/
@[simp, grind =]
theorem conj_conj [IsScalarTower R A A] [SMulCommClass R A A] (P : RotaBaxterOperator w A) :
    P.conj.conj = P :=
  toLinearMap_injective (RotaBaxter.conj_conj w P.toLinearMap)

variable (w A) in
/-- Conjugate duality as an involutive equivalence on `RotaBaxterOperator` of weight $w$ on $A$. -/
@[expose] def conjEquiv [IsScalarTower R A A] [SMulCommClass R A A] :
    RotaBaxterOperator w A ≃ RotaBaxterOperator w A where
  toFun := conj
  invFun := conj
  left_inv := conj_conj
  right_inv := conj_conj

variable (w A) in
lemma conjEquiv_def [IsScalarTower R A A] [SMulCommClass R A A] :
    conjEquiv w A = ⟨conj, conj, conj_conj, conj_conj⟩ := by rfl

@[simp, grind =]
lemma conjEquiv_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) : conjEquiv w A P = P.conj := by rfl

@[simp, grind =]
lemma conjEquiv_symm_apply [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) : (conjEquiv w A).symm P = P.conj := by rfl

variable (w A) in
/-- Bundled Rota–Baxter operator $-w\,\mathrm{id}_A$ of weight $w$. -/
@[expose] def negSmulId [IsScalarTower R A A] [SMulCommClass R A A] : RotaBaxterOperator w A :=
  ⟨-w • LinearMap.id, isRotaBaxterOperator_neg_smul_id w⟩

variable (w A) in
lemma negSmulId_def [IsScalarTower R A A] [SMulCommClass R A A] :
    negSmulId w A = ⟨-w • LinearMap.id, isRotaBaxterOperator_neg_smul_id w⟩ := by rfl

@[simp, grind =]
lemma negSmulId_apply [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    negSmulId w A x = -(w • x) := neg_smul w x

@[simp, grind =]
lemma toLinearMap_negSmulId [IsScalarTower R A A] [SMulCommClass R A A] :
    (negSmulId w A).toLinearMap = -w • LinearMap.id := by rfl

/-- Bundled Rota–Baxter operator of weight $-1$ constructed from an idempotent multiplicative
$R$-linear endomorphism $P : A \to_R A$. -/
@[expose]
def ofIdempotentMul {R : Type*} [Ring R] {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) :
    RotaBaxterOperator (-1 : R) A :=
  ⟨P, isRotaBaxterOperator_neg_one_of_idempotent_mul P hmul hidem⟩

lemma ofIdempotentMul_def {R : Type*} [Ring R] {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) :
    ofIdempotentMul P hmul hidem =
      ⟨P, isRotaBaxterOperator_neg_one_of_idempotent_mul P hmul hidem⟩ := by rfl

@[simp, grind =]
lemma ofIdempotentMul_apply {R : Type*} [Ring R] {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) (x : A) :
    ofIdempotentMul P hmul hidem x = P x := by rfl

@[simp, grind =]
lemma toLinearMap_ofIdempotentMul {R : Type*} [Ring R] {A : Type*} [NonUnitalNonAssocRing A]
    [Module R A] (P : A →ₗ[R] A)
    (hmul : ∀ x y : A, P (x * y) = P x * P y) (hidem : ∀ x : A, P (P x) = P x) :
    (ofIdempotentMul P hmul hidem).toLinearMap = P := by rfl

end RotaBaxterOperator

end RotaBaxterConjugation

section DoubleMultiplication

namespace RotaBaxter

section DoubleMul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The deformed Rota–Baxter bilinear double product
$x \star_w y = P(x) y + x P(y) + w \cdot (x y)$ associated to $w \in R$ and $P : A \to_R A$. -/
def doubleMul (w : R) (P : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ P x * y + x * P y + w • (x * y))
    (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add]; abel)
    (fun c _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_smul, mul_comm c w])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; abel)
    (fun c _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_add, smul_smul, mul_comm c w])

lemma doubleMul_def (w : R) (P : A →ₗ[R] A) :
    doubleMul w P =
      LinearMap.mk₂ R (fun x y ↦ P x * y + x * P y + w • (x * y))
        (fun _ _ _ ↦ by simp only [map_add, add_mul, smul_add]; abel)
        (fun c _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_add, smul_smul, mul_comm c w])
        (fun _ _ _ ↦ by simp only [map_add, mul_add, smul_add]; abel)
        (fun c _ _ ↦ by
          simp only [map_smul, mul_smul_comm, smul_add, smul_smul, mul_comm c w]) := by
  rfl

/-- Pointwise evaluation formula for `RotaBaxter.doubleMul`. -/
@[simp, grind =]
lemma doubleMul_apply (w : R) (P : A →ₗ[R] A) (x y : A) :
    doubleMul w P x y = P x * y + x * P y + w • (x * y) := by rfl

end DoubleMul

end RotaBaxter

section DoubleMulProps

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- A Rota–Baxter operator $P$ intertwines its deformed double product with the ambient
multiplication: $P(x \star_w y) = P(x) P(y)$. -/
theorem IsRotaBaxterOperator.map_doubleMul {w : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator w P) (x y : A) :
    P (RotaBaxter.doubleMul w P x y) = P x * P y :=
  (hP.map_mul_map x y).symm

/-- A Rota–Baxter operator $P$ of weight $w$ remains a Rota–Baxter operator of weight $w$ with
respect to its own deformed double product $\star_w$. -/
theorem IsRotaBaxterOperator.doubleMul_self {w : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator w P) (x y : A) :
    RotaBaxter.doubleMul w P (P x) (P y) =
      P (RotaBaxter.doubleMul w P (P x) y + RotaBaxter.doubleMul w P x (P y) +
        w • RotaBaxter.doubleMul w P x y) := by
  calc RotaBaxter.doubleMul w P (P x) (P y)
      = P (P x) * P y + P x * P (P y) + w • (P x * P y) := by rfl
    _ = P (P (P x) * y + P x * P y + w • (P x * y)) +
          P (P x * P y + x * P (P y) + w • (x * P y)) +
          w • P (P x * y + x * P y + w • (x * y)) := by
        rw [hP.map_mul_map (P x) y, hP.map_mul_map x (P y), hP.map_mul_map x y]
    _ = P (RotaBaxter.doubleMul w P (P x) y + RotaBaxter.doubleMul w P x (P y) +
          w • RotaBaxter.doubleMul w P x y) := by
        simp only [RotaBaxter.doubleMul_apply, ← map_smul, ← map_add]

/-- For a Rota–Baxter operator $P$ of weight $w$ on a non-unital associative $R$-algebra $A$, the
deformed double product $\star_w$ is associative. -/
theorem IsRotaBaxterOperator.doubleMul_assoc {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (x y z : A) :
    RotaBaxter.doubleMul w P (RotaBaxter.doubleMul w P x y) z =
      RotaBaxter.doubleMul w P x (RotaBaxter.doubleMul w P y z) := by
  rw [RotaBaxter.doubleMul_apply, hP.map_doubleMul x y, RotaBaxter.doubleMul_apply,
    RotaBaxter.doubleMul_apply, hP.map_doubleMul y z, RotaBaxter.doubleMul_apply]
  simp only [add_mul, mul_add, mul_assoc, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  abel_nf

/-- The conjugate operator $\widetilde{P}_w$ sends the deformed double product to minus the product
of conjugate values: $\widetilde{P}_w(x \star_w y) = -(\widetilde{P}_w(x) \widetilde{P}_w(y))$. -/
theorem IsRotaBaxterOperator.conj_doubleMul {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {w : R} {P : A →ₗ[R] A} (hP : IsRotaBaxterOperator w P) (x y : A) :
    RotaBaxter.conj w P (RotaBaxter.doubleMul w P x y) =
      -(RotaBaxter.conj w P x * RotaBaxter.conj w P y) := by
  rw [RotaBaxter.conj_apply, hP.map_doubleMul]
  simp only [RotaBaxter.doubleMul_apply, RotaBaxter.conj_apply, sub_eq_add_neg, add_mul, mul_add,
    neg_mul, mul_neg, neg_neg, neg_add_rev, smul_add, smul_neg, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  abel

end DoubleMulProps

namespace RotaBaxter

/-- Type synonym equipping $A$ with the Rota–Baxter deformed double product
$x \star_w y = P(x) y + x P(y) + w \cdot (x y)$. -/
@[expose] def Double {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    (_w : R) (_P : A →ₗ[R] A) : Type _ := A

namespace Double

section Basic

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

/-- Canonical equivalence between $A$ and `RotaBaxter.Double w P`. -/
@[expose] def ofDouble (w : R) (P : A →ₗ[R] A) : A ≃ Double w P := Equiv.refl A

instance instAddCommMonoid : AddCommMonoid (Double w P) := inferInstanceAs (AddCommMonoid A)

instance instModule : Module R (Double w P) := inferInstanceAs (Module R A)

instance instMul : Mul (Double w P) where
  mul x y := ofDouble w P (P ((ofDouble w P).symm x) * (ofDouble w P).symm y +
    (ofDouble w P).symm x * P ((ofDouble w P).symm y) +
    w • ((ofDouble w P).symm x * (ofDouble w P).symm y))

@[simp, grind =] theorem symm_zero : (ofDouble w P).symm 0 = 0 := rfl

@[simp, grind =] theorem symm_add (x y : Double w P) :
    (ofDouble w P).symm (x + y) = (ofDouble w P).symm x + (ofDouble w P).symm y := rfl

@[simp, grind =] theorem symm_smul (r : R) (x : Double w P) :
    (ofDouble w P).symm (r • x) = r • (ofDouble w P).symm x := rfl

@[simp, grind =] theorem symm_mul (x y : Double w P) :
    (ofDouble w P).symm (x * y) =
      P ((ofDouble w P).symm x) * (ofDouble w P).symm y +
        (ofDouble w P).symm x * P ((ofDouble w P).symm y) +
        w • ((ofDouble w P).symm x * (ofDouble w P).symm y) := rfl

instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (Double w P) where
  left_distrib x y z := (ofDouble w P).symm.injective <| by
    simp only [symm_mul, symm_add, map_add, mul_add, smul_add]; abel_nf
  right_distrib x y z := (ofDouble w P).symm.injective <| by
    simp only [symm_mul, symm_add, map_add, add_mul, smul_add]; abel_nf
  zero_mul x := (ofDouble w P).symm.injective <| by simp
  mul_zero x := (ofDouble w P).symm.injective <| by simp

/-- The operator $P$ viewed as an $R$-linear endomorphism of `RotaBaxter.Double w P`. -/
def doubleEnd : Double w P →ₗ[R] Double w P := P

lemma doubleEnd_def : doubleEnd (w := w) (P := P) = P := by rfl

@[simp, grind =] theorem symm_doubleEnd (x : Double w P) :
    (ofDouble w P).symm (doubleEnd (w := w) (P := P) x) = P ((ofDouble w P).symm x) := by rfl

/-- The operator $P$ viewed as an $R$-linear map `RotaBaxter.Double w P →ₗ[R] A`. -/
def toTargetLinearMap : Double w P →ₗ[R] A := P

lemma toTargetLinearMap_def : toTargetLinearMap (w := w) (P := P) = P := by rfl

@[simp, grind =] theorem toTargetLinearMap_apply (x : Double w P) :
    toTargetLinearMap (w := w) (P := P) x = P ((ofDouble w P).symm x) := by rfl

/-- Any Rota–Baxter operator $P$ of weight $w$ remains a Rota–Baxter operator of weight $w$ on
`RotaBaxter.Double w P`. -/
theorem isRotaBaxterOperator_doubleEnd (hP : IsRotaBaxterOperator w P) :
    IsRotaBaxterOperator w (doubleEnd (w := w) (P := P)) := by
  intro x y
  apply (ofDouble w P).symm.injective
  let a := (ofDouble w P).symm x
  let b := (ofDouble w P).symm y
  simp only [symm_mul, symm_doubleEnd, symm_add, symm_smul]
  change P (P a) * P b + P a * P (P b) + w • (P a * P b) =
    P (P (P a) * b + P a * P b + w • (P a * b) +
      (P a * P b + a * P (P b) + w • (a * P b)) +
      w • (P a * b + a * P b + w • (a * b)))
  rw [map_add, map_add, map_smul, ← hP.map_mul_map (P a) b, ← hP.map_mul_map a (P b),
    ← hP.map_mul_map a b]

/-- `RotaBaxter.Double.toTargetLinearMap` is a Rota–Baxter homomorphism from
`RotaBaxter.Double w P` to $A$. -/
theorem isRotaBaxterHom_toTargetLinearMap (hP : IsRotaBaxterOperator w P) :
    IsRotaBaxterHom (doubleEnd (w := w) (P := P)) P (toTargetLinearMap (w := w) (P := P)) :=
  ⟨fun x y ↦ by
    simpa only [toTargetLinearMap_apply, symm_mul] using
      (hP.map_mul_map ((ofDouble w P).symm x) ((ofDouble w P).symm y)).symm,
   fun _ ↦ by simp only [toTargetLinearMap_apply, symm_doubleEnd]⟩

/-- A Rota–Baxter operator $P$ of weight $w$ is a non-unital $R$-algebra homomorphism from
`RotaBaxter.Double w P` into $A$. -/
def toTargetHom (hP : IsRotaBaxterOperator w P) : Double w P →ₙₐ[R] A where
  toFun x := P ((ofDouble w P).symm x)
  map_smul' r _ := map_smul P r _
  map_zero' := map_zero P
  map_add' _ _ := map_add P _ _
  map_mul' x y := by
    simp only [symm_mul]
    exact (hP.map_mul_map _ _).symm

@[simp, grind =] theorem toTargetHom_apply (hP : IsRotaBaxterOperator w P) (x : Double w P) :
    (toTargetHom hP x : A) = P ((ofDouble w P).symm x) := by rfl

end Basic

section Ring

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

instance instAddCommGroup : AddCommGroup (Double w P) := inferInstanceAs (AddCommGroup A)

@[simp, grind =] theorem symm_sub (x y : Double w P) :
    (ofDouble w P).symm (x - y) = (ofDouble w P).symm x - (ofDouble w P).symm y := rfl

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (Double w P) where
  __ := (inferInstance : NonUnitalNonAssocSemiring (Double w P))
  __ := (inferInstance : AddCommGroup (Double w P))

end Ring

section CommSemiring

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocCommSemiring A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

instance instNonUnitalNonAssocCommSemiring : NonUnitalNonAssocCommSemiring (Double w P) where
  __ := (inferInstance : NonUnitalNonAssocSemiring (Double w P))
  mul_comm x y := (ofDouble w P).symm.injective <| by
    simp only [symm_mul]
    rw [mul_comm (P ((ofDouble w P).symm x)), mul_comm ((ofDouble w P).symm x),
      mul_comm ((ofDouble w P).symm x) ((ofDouble w P).symm y),
      add_comm ((ofDouble w P).symm y * P ((ofDouble w P).symm x))]

end CommSemiring

section CommRing

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocCommRing A] [Module R A]
  {w : R} {P : A →ₗ[R] A}

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (Double w P) where
  __ := (inferInstance : NonUnitalNonAssocRing (Double w P))
  __ := (inferInstance : NonUnitalNonAssocCommSemiring (Double w P))

end CommRing

section Algebra

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] {w : R} {P : A →ₗ[R] A}

instance instIsScalarTower : IsScalarTower R (Double w P) (Double w P) where
  smul_assoc r x y := (ofDouble w P).symm.injective <| by
    change (ofDouble w P).symm ((r • x) * y) = r • (ofDouble w P).symm (x * y)
    simp only [symm_mul, symm_smul, map_smul, smul_mul_assoc, smul_add, smul_comm w r]

instance instSMulCommClass : SMulCommClass R (Double w P) (Double w P) where
  smul_comm r x y := (ofDouble w P).symm.injective <| by
    change r • (ofDouble w P).symm (x * y) = (ofDouble w P).symm (x * (r • y))
    simp only [symm_mul, symm_smul, map_smul, mul_smul_comm, smul_add, smul_comm w r]

/-- In an associative $R$-algebra $A$, the deformed double product on `RotaBaxter.Double w P`
is associative. -/
instance instNonUnitalSemiring {A : Type*} [NonUnitalSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {P : A →ₗ[R] A}
    [hP : Fact (IsRotaBaxterOperator w P)] :
    NonUnitalSemiring (Double w P) where
  __ := (inferInstance : NonUnitalNonAssocSemiring (Double w P))
  mul_assoc x y z := (ofDouble w P).symm.injective <| by
    simpa only [symm_mul, ← doubleMul_apply] using
      hP.out.doubleMul_assoc ((ofDouble w P).symm x) ((ofDouble w P).symm y)
        ((ofDouble w P).symm z)

end Algebra

end Double

end RotaBaxter

end DoubleMultiplication

section DualNumberExamples

namespace RotaBaxter

variable (R : Type*) [CommSemiring R]

/-- The $R$-linear operator $P(a + b\varepsilon) = a\varepsilon$ on the algebra of dual numbers
$R[\varepsilon] = R[\varepsilon]/(\varepsilon^2)$ over a commutative semiring $R$. -/
@[expose] def dualEpsOp : DualNumber R →ₗ[R] DualNumber R :=
  (TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.fstHom R R R).toLinearMap

lemma dualEpsOp_def :
    dualEpsOp R = (TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.fstHom R R R).toLinearMap := by
  rfl

@[simp, grind =] lemma dualEpsOp_fst (x : DualNumber R) : (dualEpsOp R x).fst = 0 := by rfl

@[simp, grind =] lemma dualEpsOp_snd (x : DualNumber R) : (dualEpsOp R x).snd = x.fst := by rfl

/-- Over any commutative semiring $R$, the operator $P(a + b\varepsilon) = a\varepsilon$ on
$R[\varepsilon]$ is a Rota–Baxter operator of weight $0$. -/
theorem isRotaBaxterOperator_dualEpsOp : IsRotaBaxterOperator (0 : R) (dualEpsOp R) := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro x y
  ext <;> simp [dualEpsOp_fst, dualEpsOp_snd]

/-- Bundled weight-$0$ Rota–Baxter operator $P(a + b\varepsilon) = a\varepsilon$ on
$R[\varepsilon]$. -/
@[expose] def dualEpsOperator : RotaBaxterOperator (0 : R) (DualNumber R) :=
  ⟨dualEpsOp R, isRotaBaxterOperator_dualEpsOp R⟩

lemma dualEpsOperator_def :
    dualEpsOperator R = ⟨dualEpsOp R, isRotaBaxterOperator_dualEpsOp R⟩ := by rfl

@[simp, grind =]
lemma dualEpsOperator_apply (x : DualNumber R) : dualEpsOperator R x = dualEpsOp R x := by rfl

@[simp, grind =]
lemma toLinearMap_dualEpsOperator : (dualEpsOperator R).toLinearMap = dualEpsOp R := by rfl

/-- Over a nontrivial commutative semiring $R$, `RotaBaxter.dualEpsOperator` evaluates at $1$ to a
nonzero element. -/
theorem dualEpsOperator_one_ne_zero [Nontrivial R] : dualEpsOperator R 1 ≠ 0 := by
  intro h
  have hsnd := congr_arg TrivSqZeroExt.snd h
  rw [dualEpsOperator_apply, dualEpsOp_snd, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_zero] at hsnd
  exact one_ne_zero hsnd

/-- Over a nontrivial commutative semiring $R$, `RotaBaxter.dualEpsOperator` is nonzero. -/
theorem dualEpsOperator_ne_zero [Nontrivial R] : dualEpsOperator R ≠ 0 :=
  fun h ↦ dualEpsOperator_one_ne_zero R (by rw [h, RotaBaxterOperator.zero_apply])

/-- Over any commutative semiring $R$, `RotaBaxter.dualEpsOp` is a relative Rota–Baxter operator
on the adjoint bimodule $R[\varepsilon]$. -/
theorem isRelRotaBaxterOperator_dualEpsOp :
    IsRelRotaBaxterOperator (Bimodule.adjoint R (DualNumber R)) (dualEpsOp R) :=
  (isRelRotaBaxterOperator_adjoint_iff (dualEpsOp R)).mpr (isRotaBaxterOperator_dualEpsOp R)

/-- Bundled relative Rota–Baxter operator on the adjoint bimodule $R[\varepsilon]$ induced by
`RotaBaxter.dualEpsOperator`. -/
@[expose] def dualEpsRelOperator : RelRotaBaxterOperator (Bimodule.adjoint R (DualNumber R)) :=
  (RelRotaBaxterOperator.adjointEquiv R (DualNumber R)).symm (dualEpsOperator R)

lemma dualEpsRelOperator_def :
    dualEpsRelOperator R =
      (RelRotaBaxterOperator.adjointEquiv R (DualNumber R)).symm (dualEpsOperator R) := by rfl

@[simp, grind =]
lemma dualEpsRelOperator_apply (x : DualNumber R) : dualEpsRelOperator R x = dualEpsOp R x := by rfl

end RotaBaxter

end DualNumberExamples

section ProdProjectionAndCounterexamples

namespace RotaBaxter

variable (R : Type*) [CommRing R]

/-- First-coordinate projection endomorphism $(a, b) \mapsto (a, 0)$ on $R \times R$. -/
@[expose] def fstProjProd : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.fst R R R)

lemma fstProjProd_def : fstProjProd R = (LinearMap.inl R R R).comp (LinearMap.fst R R R) := by rfl

@[simp, grind =] lemma fstProjProd_apply (x : R × R) : fstProjProd R x = (x.1, 0) := by rfl

/-- Over any commutative ring $R$, the first-coordinate projection $(a, b) \mapsto (a, 0)$ on
$R \times R$ is a Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_fstProjProd : IsRotaBaxterOperator (-1 : R) (fstProjProd R) :=
  isRotaBaxterOperator_neg_one_of_idempotent_mul (fstProjProd R)
    (fun _ _ ↦ by ext <;> simp only [fstProjProd_apply, Prod.fst_mul, Prod.snd_mul, mul_zero])
    (fun _ ↦ by ext <;> simp only [fstProjProd_apply])

/-- Bundled weight-$-1$ Rota–Baxter operator $(a, b) \mapsto (a, 0)$ on $R \times R$. -/
@[expose] def fstProjOperator : RotaBaxterOperator (-1 : R) (R × R) :=
  ⟨fstProjProd R, isRotaBaxterOperator_fstProjProd R⟩

lemma fstProjOperator_def :
    fstProjOperator R = ⟨fstProjProd R, isRotaBaxterOperator_fstProjProd R⟩ := by rfl

@[simp, grind =] lemma fstProjOperator_apply (x : R × R) : fstProjOperator R x = (x.1, 0) := by rfl

@[simp, grind =]
lemma toLinearMap_fstProjOperator : (fstProjOperator R).toLinearMap = fstProjProd R := by rfl

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjOperator` is nonzero at $(1, 0)$. -/
theorem fstProjOperator_one_zero_ne_zero [Nontrivial R] : fstProjOperator R (1, 0) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_arg Prod.fst h)

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjOperator` is not the zero
operator. -/
theorem fstProjOperator_ne_zero [Nontrivial R] : fstProjOperator R ≠ 0 :=
  fun h ↦ fstProjOperator_one_zero_ne_zero R (by rw [h, RotaBaxterOperator.zero_apply])

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjOperator` does not fix $(0, 1)$, so
it is distinct from the identity map on $R \times R$. -/
theorem fstProjOperator_zero_one_ne [Nontrivial R] : fstProjOperator R (0, 1) ≠ (0, 1) :=
  fun h ↦ zero_ne_one (congr_arg Prod.snd h)

/-- Over any commutative ring $R$, `RotaBaxter.fstProjProd` is a morphism of Rota–Baxter algebras
from $(R \times R, \pi_1)$ to itself. -/
theorem isRotaBaxterHom_fstProjProd :
    IsRotaBaxterHom (fstProjProd R) (fstProjProd R) (fstProjProd R) :=
  ⟨fun _ _ ↦ by ext <;> simp only [fstProjProd_apply, Prod.fst_mul, Prod.snd_mul, mul_zero],
   fun _ ↦ by ext <;> simp only [fstProjProd_apply]⟩

/-- Bundled Rota–Baxter endomorphism $(a, b) \mapsto (a, 0)$ on $R \times R$. -/
@[expose] def fstProjHom : RotaBaxterHom (fstProjProd R) (fstProjProd R) :=
  RotaBaxterHom.ofIsRotaBaxterHom (fstProjProd R) (isRotaBaxterHom_fstProjProd R)

lemma fstProjHom_def :
    fstProjHom R =
      RotaBaxterHom.ofIsRotaBaxterHom (fstProjProd R) (isRotaBaxterHom_fstProjProd R) := by rfl

@[simp, grind =] lemma fstProjHom_apply (x : R × R) : fstProjHom R x = (x.1, 0) := by rfl

@[simp, grind =] lemma toLinearMap_fstProjHom : (fstProjHom R).toLinearMap = fstProjProd R := by rfl

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjHom` is nonzero at $(1, 0)$. -/
theorem fstProjHom_one_zero_ne_zero [Nontrivial R] : fstProjHom R (1, 0) ≠ 0 :=
  fun h ↦ one_ne_zero (congr_arg Prod.fst h)

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjHom` does not fix $(0, 1)$. -/
theorem fstProjHom_zero_one_ne [Nontrivial R] : fstProjHom R (0, 1) ≠ (0, 1) :=
  fun h ↦ zero_ne_one (congr_arg Prod.snd h)

/-- Over a nontrivial commutative ring $R$, `RotaBaxter.fstProjHom` is distinct from the identity
Rota–Baxter morphism `RotaBaxterHom.id`. -/
theorem fstProjHom_ne_id [Nontrivial R] : fstProjHom R ≠ RotaBaxterHom.id (fstProjProd R) :=
  fun h ↦ fstProjHom_zero_one_ne R (by rw [h, RotaBaxterHom.id_apply])

/-- The identity linear map $\mathrm{id}_{\mathbb{Z}}$ is not a weight-$0$ Rota–Baxter operator on
$\mathbb{Z}$. -/
theorem not_isRotaBaxterOperator_zero_id_int :
    ¬ IsRotaBaxterOperator (0 : ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  intro h; have h1 : (1 : ℤ) = 2 + 0 := h 1 1; omega

/-- Scaling the left multiplication action on $\mathbb{Z}$ by $2$ while keeping standard right
multiplication violates `RotaBaxter.IsBimodulePair`. -/
theorem not_isBimodulePair_two_smul_mul_int :
    ¬ IsBimodulePair ((2 : ℤ) • LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ) := by
  rintro ⟨h1, _, _⟩; have h : (2 : ℤ) = 4 := h1 1 1 1; omega

/-- The identity linear map $\mathrm{id}_{\mathbb{Z}}$ is not a relative Rota–Baxter operator on
the adjoint bimodule $\mathbb{Z}$. -/
theorem not_isRelRotaBaxterOperator_id_int :
    ¬ IsRelRotaBaxterOperator (Bimodule.adjoint ℤ ℤ) (LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  intro h; have h1 : (1 : ℤ) = 2 := h 1 1; omega

/-- Doubling $x \mapsto 2x$ on $\mathbb{Z}$ is not a Rota–Baxter morphism. -/
theorem not_isRotaBaxterHom_two_smul_id_int :
    ¬ IsRotaBaxterHom (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) ((2 : ℤ) • LinearMap.id) := by
  rintro ⟨h1, _⟩; have h : (2 : ℤ) = 4 := h1 1 1; omega

end RotaBaxter

end ProdProjectionAndCounterexamples
