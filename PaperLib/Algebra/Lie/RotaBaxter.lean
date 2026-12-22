module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Subalgebra
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Quotient

/-!
# Rota–Baxter Lie Algebras, Morphisms, Modules, and Matched Pairs

This module develops the foundational algebraic theory of weighted Rota–Baxter Lie algebras over
arbitrary commutative rings:

1. **Weighted Rota–Baxter Lie operators and conjugation**:
   - `LieAlgebra.IsRotaBaxterLieOperator`: characteristic predicate
     $[P(x), P(y)] = P([P(x), y] + [x, P(y)] + \lambda [x, y])$ for a weight $\lambda \in R$ and
     $R$-linear endomorphism $P : L \to_R L$, together with zero-weight, zero-map, scalar-scaling,
     and $-\lambda\,\mathrm{id}_L$ results.
   - `LieAlgebra.RotaBaxterLie.conj`: the conjugate operator
     $\widetilde{P} = -\lambda\,\mathrm{id}_L - P$, its involutivity, and equivalence of the
     Rota–Baxter identity for $\widetilde{P}$ and $P$.
2. **Morphisms and equivalences of Rota–Baxter Lie algebras**:
   - `LieAlgebra.LieHomClass`: typeclass for bracket-preserving $R$-linear maps.
   - `LieAlgebra.IsRotaBaxterLieHom`, `LieAlgebra.RotaBaxterLieHom`,
     `LieAlgebra.RotaBaxterLieEquiv`: unbundled and bundled morphisms and equivalences intertwining
     Rota–Baxter operators, with identity, composition, inverse, and `ofBijective`.
3. **Rota–Baxter Lie subalgebras and ideals**:
   - `LieSubalgebra.IsRotaBaxterClosed`, `LieSubalgebra.rotaBaxterOp`,
     `LieSubalgebra.rotaBaxterIncl`: operator restriction and canonical inclusion morphism for
     Rota–Baxter closed Lie subalgebras.
   - `LieIdeal.IsRotaBaxterClosed`, `LieIdeal.quotientRotaBaxterOp`, `LieIdeal.mkQRotaBaxterHom`:
     induced quotient Rota–Baxter operator and quotient morphism for Rota–Baxter closed Lie ideals,
     plus closure of ranges and kernels of `LieAlgebra.RotaBaxterLieHom`.
4. **Left and right Rota–Baxter Lie modules**:
   - `LieModule.IsLeftRotaBaxterModule`, `LieModule.IsRightLieModule`,
     `LieModule.IsRightRotaBaxterModule`, `LieModule.flipNeg`: left and right Rota–Baxter Lie
     module predicates, sign-flip dictionary between right and left actions, and the adjoint
     Rota–Baxter Lie module `LieAlgebra.isLeftRotaBaxterModule_adjoint`.
5. **Matched pairs of Lie algebras and of Rota–Baxter Lie algebras**:
   - `LieAlgebra.IsMatchedPair`, `LieAlgebra.IsRotaBaxterMatchedPair`: compatible mutual Lie
     actions $(L_1, L_2, \triangleright, \triangleleft)$ and their Rota–Baxter compatibility.
6. **Concrete realizations and sharpness witnesses on `TauCeti.LieAlgebra.AffineLine R`**:
   - `TauCeti.LieAlgebra.AffineLine.projOp` and `TauCeti.LieAlgebra.AffineLine.skewProjOp`:
     nontrivial weight-$-1$ Rota–Baxter Lie operators on the two-dimensional nonabelian Lie
     algebra, with `skewProjOp_apply_lie_ne` separating $P[x, y]$ from
     $P([P x, y] + [x, P y] - [x, y])$ over any nontrivial ring.
   - `TauCeti.LieAlgebra.AffineLine.swapDiagOp`: a linear endomorphism satisfying
     $P[u, v] = P([P u, v] + [u, P v])$ identically while failing
     `IsRotaBaxterLieOperator (0 : R)` over any nontrivial ring.

## Main declarations

- `LieAlgebra.IsRotaBaxterLieOperator`, `LieAlgebra.isRotaBaxterLieOperator_def`,
  `LieAlgebra.isRotaBaxterLieOperator_iff`, `LieAlgebra.IsRotaBaxterLieOperator.map_lie_map`,
  `LieAlgebra.isRotaBaxterLieOperator_zero_weight_iff`, `LieAlgebra.isRotaBaxterLieOperator_zero`,
  `LieAlgebra.IsRotaBaxterLieOperator.smul`, `LieAlgebra.RotaBaxterLie.conj`,
  `LieAlgebra.RotaBaxterLie.conj_def`, `LieAlgebra.RotaBaxterLie.conj_apply`,
  `LieAlgebra.RotaBaxterLie.conj_conj`, `LieAlgebra.isRotaBaxterLieOperator_conj_iff`,
  `LieAlgebra.isRotaBaxterLieOperator_neg_smul_id`
- `LieAlgebra.LieHomClass`, `LieAlgebra.IsRotaBaxterLieHom`, `LieAlgebra.isRotaBaxterLieHom_def`,
  `LieAlgebra.isRotaBaxterLieHom_iff`, `LieAlgebra.RotaBaxterLieHom`,
  `LieAlgebra.RotaBaxterLieEquiv`
- `LieSubalgebra.IsRotaBaxterClosed`, `LieSubalgebra.rotaBaxterOp`,
  `LieSubalgebra.isRotaBaxterLieOperator_rotaBaxterOp`, `LieSubalgebra.rotaBaxterIncl`,
  `LieIdeal.IsRotaBaxterClosed`, `LieIdeal.quotientRotaBaxterOp`,
  `LieIdeal.isRotaBaxterLieOperator_quotientRotaBaxterOp`, `LieIdeal.mkQRotaBaxterHom`,
  `LieAlgebra.RotaBaxterLieHom.range_isRotaBaxterClosed`,
  `LieAlgebra.RotaBaxterLieHom.ker_isRotaBaxterClosed`
- `LieModule.IsLeftRotaBaxterModule`, `LieModule.IsRightLieModule`,
  `LieModule.IsRightRotaBaxterModule`, `LieModule.flipNeg`,
  `LieModule.isRightLieModule_iff_flipNeg`, `LieModule.isRightRotaBaxterModule_iff_flipNeg`,
  `LieAlgebra.isLeftRotaBaxterModule_adjoint`
- `LieAlgebra.IsMatchedPair`, `LieAlgebra.IsRotaBaxterMatchedPair`
- `TauCeti.LieAlgebra.AffineLine.projOp`,
  `TauCeti.LieAlgebra.AffineLine.isRotaBaxterLieOperator_projOp`,
  `TauCeti.LieAlgebra.AffineLine.skewProjOp`,
  `TauCeti.LieAlgebra.AffineLine.isRotaBaxterLieOperator_skewProjOp`,
  `TauCeti.LieAlgebra.AffineLine.skewProjOp_apply_lie_ne`,
  `TauCeti.LieAlgebra.AffineLine.swapDiagOp`,
  `TauCeti.LieAlgebra.AffineLine.swapDiagOp_apply_lie_eq`,
  `TauCeti.LieAlgebra.AffineLine.not_isRotaBaxterLieOperator_swapDiagOp`
-/

@[expose] public section

namespace LieAlgebra

section LieHomClass

/-- `LieAlgebra.LieHomClass F R L₁ L₂` asserts that `F` is a type of bundled `R`-Lie algebra
morphisms from `L₁` to `L₂`. -/
class LieHomClass (F : Type*) (R L₁ L₂ : outParam Type*) [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [FunLike F L₁ L₂] : Prop
    extends LinearMapClass F R L₁ L₂ where
  /-- Every morphism in `F` preserves the Lie bracket: `f ⁅x, y⁆ = ⁅f x, f y⁆`. -/
  map_lie (f : F) (x y : L₁) : f ⁅x, y⁆ = ⁅f x, f y⁆

end LieHomClass

/-! ### 1. Weighted Rota–Baxter Lie Operators -/

section RotaBaxterLieOperator

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An $R$-linear endomorphism $P : L \to_R L$ of an $R$-Lie algebra $L$ is a *Rota–Baxter Lie
operator of weight $\lambda \in R$* if
$[P(x), P(y)] = P([P(x), y] + [x, P(y)] + \lambda [x, y])$ for all $x, y \in L$. -/
def IsRotaBaxterLieOperator (lam : R) (P : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆)

/-- Definitional unfolding of `LieAlgebra.IsRotaBaxterLieOperator`. -/
theorem isRotaBaxterLieOperator_def (lam : R) (P : L →ₗ[R] L) :
    IsRotaBaxterLieOperator lam P =
      ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆) :=
  rfl

/-- Pointwise characterization of `LieAlgebra.IsRotaBaxterLieOperator`. -/
@[simp, grind =]
theorem isRotaBaxterLieOperator_iff (lam : R) (P : L →ₗ[R] L) :
    IsRotaBaxterLieOperator lam P ↔
      ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆) :=
  Iff.rfl

/-- Apply the Rota–Baxter Lie identity of weight $\lambda$ at elements $x, y \in L$. -/
theorem IsRotaBaxterLieOperator.map_lie_map {lam : R} {P : L →ₗ[R] L}
    (hP : IsRotaBaxterLieOperator lam P) (x y : L) :
    ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆) :=
  hP x y

/-- Characterization of weight-$0$ Rota–Baxter Lie operators:
$[P(x), P(y)] = P([P(x), y] + [x, P(y)])$ for all $x, y \in L$. -/
@[grind =]
theorem isRotaBaxterLieOperator_zero_weight_iff (P : L →ₗ[R] L) :
    IsRotaBaxterLieOperator (0 : R) P ↔ ∀ x y : L, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆) := by
  simp only [isRotaBaxterLieOperator_iff, zero_smul, add_zero]

/-- The zero linear endomorphism $0 : L \to_R L$ is a Rota–Baxter Lie operator of any weight
$\lambda \in R$. -/
theorem isRotaBaxterLieOperator_zero (lam : R) :
    IsRotaBaxterLieOperator lam (0 : L →ₗ[R] L) :=
  fun _ _ ↦ by simp only [LinearMap.zero_apply, lie_zero]

/-- If $P : L \to_R L$ is a Rota–Baxter Lie operator of weight $\lambda$ and $c \in R$, then
$c \cdot P$ is a Rota–Baxter Lie operator of weight $c \lambda$. -/
theorem IsRotaBaxterLieOperator.smul {lam : R} {P : L →ₗ[R] L}
    (hP : IsRotaBaxterLieOperator lam P) (c : R) :
    IsRotaBaxterLieOperator (c * lam) (c • P) := by
  intro x y
  simp only [LinearMap.smul_apply]
  calc ⁅c • P x, c • P y⁆
      = c • (c • ⁅P x, P y⁆) := by rw [smul_lie, lie_smul]
    _ = c • (c • P (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆)) := by rw [hP.map_lie_map x y]
    _ = c • P (c • (⁅P x, y⁆ + ⁅x, P y⁆ + lam • ⁅x, y⁆)) := by rw [← map_smul]
    _ = c • P (⁅c • P x, y⁆ + ⁅x, c • P y⁆ + (c * lam) • ⁅x, y⁆) := by
        congr 2
        simp only [smul_add, smul_lie, lie_smul, mul_smul]

namespace RotaBaxterLie

/-- Given a weight $\lambda \in R$ and an $R$-linear endomorphism $P : L \to_R L$, the conjugate
operator is $\widetilde{P} = -\lambda\,\mathrm{id}_L - P$. -/
def conj (lam : R) (P : L →ₗ[R] L) : L →ₗ[R] L :=
  -lam • LinearMap.id - P

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLie.conj`. -/
theorem conj_def (lam : R) (P : L →ₗ[R] L) :
    conj lam P = -lam • LinearMap.id - P :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLie.conj`. -/
@[simp, grind =]
theorem conj_apply (lam : R) (P : L →ₗ[R] L) (x : L) :
    conj lam P x = -(lam • x) - P x := by
  simp [conj, neg_smul]

/-- Conjugating a linear endomorphism twice at weight $\lambda$ recovers the original operator. -/
@[simp, grind =]
theorem conj_conj (lam : R) (P : L →ₗ[R] L) :
    conj lam (conj lam P) = P := by
  ext x
  simp

end RotaBaxterLie

/-- If $P : L \to_R L$ is a Rota–Baxter Lie operator of weight $\lambda$, then its conjugate
$\widetilde{P} = -\lambda\,\mathrm{id}_L - P$ is also a Rota–Baxter Lie operator of weight
$\lambda$. -/
theorem IsRotaBaxterLieOperator.conj {lam : R} {P : L →ₗ[R] L}
    (hP : IsRotaBaxterLieOperator lam P) :
    IsRotaBaxterLieOperator lam (RotaBaxterLie.conj lam P) := by
  intro x y
  simp only [RotaBaxterLie.conj_apply, sub_lie, lie_sub, neg_lie, lie_neg, smul_lie, lie_smul,
    map_sub, map_add, map_neg, map_smul, smul_sub, smul_neg, hP.map_lie_map x y]
  abel

/-- An $R$-linear endomorphism $P : L \to_R L$ is a Rota–Baxter Lie operator of weight $\lambda$ if
and only if its conjugate $\widetilde{P} = -\lambda\,\mathrm{id}_L - P$ is a Rota–Baxter Lie
operator of weight $\lambda$. -/
@[grind =]
theorem isRotaBaxterLieOperator_conj_iff (lam : R) (P : L →ₗ[R] L) :
    IsRotaBaxterLieOperator lam (RotaBaxterLie.conj lam P) ↔
      IsRotaBaxterLieOperator lam P :=
  ⟨fun h ↦ RotaBaxterLie.conj_conj lam P ▸ h.conj, IsRotaBaxterLieOperator.conj⟩

/-- For any $\lambda \in R$, the scalar endomorphism $-\lambda\,\mathrm{id}_L : L \to_R L$ is a
Rota–Baxter Lie operator of weight $\lambda$. -/
theorem isRotaBaxterLieOperator_neg_smul_id (lam : R) :
    IsRotaBaxterLieOperator lam (-lam • LinearMap.id : L →ₗ[R] L) := by
  have h0 : RotaBaxterLie.conj lam (0 : L →ₗ[R] L) = -lam • LinearMap.id := by
    ext x
    simp
  exact h0 ▸ (isRotaBaxterLieOperator_zero lam).conj

end RotaBaxterLieOperator

/-! ### 2. Morphisms and Equivalences of Rota–Baxter Lie Algebras -/

section RotaBaxterLieMorphisms

variable {R L₁ L₂ : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- A Lie algebra homomorphism $f : L_1 \to_R L_2$ is a morphism of Rota–Baxter Lie algebras
from $(L_1, P_1)$ to $(L_2, P_2)$ if $f(P_1(x)) = P_2(f(x))$ for all $x \in L_1$. -/
def IsRotaBaxterLieHom (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) (f : L₁ →ₗ⁅R⁆ L₂) : Prop :=
  ∀ x : L₁, f (P₁ x) = P₂ (f x)

/-- Definitional unfolding of `LieAlgebra.IsRotaBaxterLieHom`. -/
theorem isRotaBaxterLieHom_def (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) (f : L₁ →ₗ⁅R⁆ L₂) :
    IsRotaBaxterLieHom P₁ P₂ f = ∀ x : L₁, f (P₁ x) = P₂ (f x) :=
  rfl

/-- Pointwise characterization of `LieAlgebra.IsRotaBaxterLieHom`. -/
@[simp, grind =]
theorem isRotaBaxterLieHom_iff (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) (f : L₁ →ₗ⁅R⁆ L₂) :
    IsRotaBaxterLieHom P₁ P₂ f ↔ ∀ x : L₁, f (P₁ x) = P₂ (f x) :=
  Iff.rfl

/-- Bundled morphism of Rota–Baxter Lie algebras from $(L_1, P_1)$ to $(L_2, P_2)$: a Lie algebra
homomorphism intertwining $P_1$ and $P_2$. -/
structure RotaBaxterLieHom (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) extends L₁ →ₗ⁅R⁆ L₂ where
  /-- Intertwining with the Rota–Baxter operators: $f(P_1(x)) = P_2(f(x))$. -/
  map_rb' : ∀ x : L₁, toFun (P₁ x) = P₂ (toFun x)

namespace RotaBaxterLieHom

variable {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂}

/-- Injectivity of coercion from `RotaBaxterLieHom` to `LieHom`. -/
theorem toLieHom_injective :
    Function.Injective (toLieHom : RotaBaxterLieHom P₁ P₂ → L₁ →ₗ⁅R⁆ L₂)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for bundled Rota–Baxter Lie algebra morphisms. -/
instance instFunLike : FunLike (RotaBaxterLieHom P₁ P₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective _ _ h := toLieHom_injective (DFunLike.coe_injective h)

/-- `LinearMapClass` instance for bundled Rota–Baxter Lie algebra morphisms over $R$. -/
instance instLinearMapClass : LinearMapClass (RotaBaxterLieHom P₁ P₂) R L₁ L₂ where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- `LieHomClass` instance for bundled Rota–Baxter Lie algebra morphisms over $R$. -/
instance instLieHomClass : LieHomClass (RotaBaxterLieHom P₁ P₂) R L₁ L₂ where
  map_lie f _ _ := f.map_lie'

attribute [coe] RotaBaxterLieHom.toLieHom

/-- Coercion from a bundled Rota–Baxter Lie morphism to its underlying Lie algebra morphism. -/
instance instCoeOutLieHom : CoeOut (RotaBaxterLieHom P₁ P₂) (L₁ →ₗ⁅R⁆ L₂) :=
  ⟨RotaBaxterLieHom.toLieHom⟩

/-- Two bundled Rota–Baxter Lie algebra morphisms are equal if they agree pointwise on $L_1$. -/
@[ext]
theorem ext {f g : RotaBaxterLieHom P₁ P₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `LieHom` preserves pointwise evaluation. -/
@[simp, norm_cast]
theorem coe_toLieHom (f : RotaBaxterLieHom P₁ P₂) : ⇑(f : L₁ →ₗ⁅R⁆ L₂) = f :=
  rfl

/-- A bundled Rota–Baxter Lie algebra morphism intertwines $P_1$ and $P_2$. -/
@[simp, grind =]
theorem map_rb (f : RotaBaxterLieHom P₁ P₂) (x : L₁) : f (P₁ x) = P₂ (f x) :=
  f.map_rb' x

/-- A bundled Rota–Baxter Lie algebra morphism preserves the Lie bracket. -/
@[simp, grind =]
protected theorem map_lie (f : RotaBaxterLieHom P₁ P₂) (x y : L₁) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie'

/-- Every bundled `RotaBaxterLieHom` satisfies `IsRotaBaxterLieHom` on its underlying `LieHom`. -/
theorem isRotaBaxterLieHom (f : RotaBaxterLieHom P₁ P₂) :
    IsRotaBaxterLieHom P₁ P₂ f.toLieHom :=
  f.map_rb'

/-- The identity morphism of a Rota–Baxter Lie algebra $(L_1, P_1)$. -/
def id (P₁ : L₁ →ₗ[R] L₁) : RotaBaxterLieHom P₁ P₁ :=
  ⟨LieHom.id, fun _ ↦ rfl⟩

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieHom.id`. -/
theorem id_def (P₁ : L₁ →ₗ[R] L₁) :
    id P₁ = ⟨LieHom.id, fun _ ↦ rfl⟩ :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieHom.id`. -/
@[simp, grind =]
theorem id_apply (P₁ : L₁ →ₗ[R] L₁) (x : L₁) : id P₁ x = x :=
  rfl

/-- Coercion of `LieAlgebra.RotaBaxterLieHom.id` to `LieHom` is `LieHom.id`. -/
@[simp, norm_cast]
theorem toLieHom_id (P₁ : L₁ →ₗ[R] L₁) :
    ((id P₁ : RotaBaxterLieHom P₁ P₁) : L₁ →ₗ⁅R⁆ L₁) = LieHom.id :=
  rfl

/-- Composition of bundled Rota–Baxter Lie algebra morphisms. -/
def comp {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (g : RotaBaxterLieHom P₂ P₃) (f : RotaBaxterLieHom P₁ P₂) :
    RotaBaxterLieHom P₁ P₃ :=
  ⟨g.toLieHom.comp f.toLieHom, fun x ↦ by
    change g (f (P₁ x)) = P₃ (g (f x))
    rw [f.map_rb, g.map_rb]⟩

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieHom.comp`. -/
theorem comp_def {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (g : RotaBaxterLieHom P₂ P₃) (f : RotaBaxterLieHom P₁ P₂) :
    g.comp f = ⟨g.toLieHom.comp f.toLieHom, fun x ↦ by
      change g (f (P₁ x)) = P₃ (g (f x))
      rw [f.map_rb, g.map_rb]⟩ :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieHom.comp`. -/
@[simp, grind =]
theorem comp_apply {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (g : RotaBaxterLieHom P₂ P₃) (f : RotaBaxterLieHom P₁ P₂) (x : L₁) :
    (g.comp f) x = g (f x) :=
  rfl

/-- Coercion of `LieAlgebra.RotaBaxterLieHom.comp` to `LieHom` is `LieHom.comp`. -/
@[simp, norm_cast]
theorem toLieHom_comp {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (g : RotaBaxterLieHom P₂ P₃) (f : RotaBaxterLieHom P₁ P₂) :
    ((g.comp f : RotaBaxterLieHom P₁ P₃) : L₁ →ₗ⁅R⁆ L₃) =
      (g : L₂ →ₗ⁅R⁆ L₃).comp (f : L₁ →ₗ⁅R⁆ L₂) :=
  rfl

/-- Composition of bundled Rota–Baxter Lie algebra morphisms is associative. -/
theorem comp_assoc {L₃ L₄ : Type*} [LieRing L₃] [LieAlgebra R L₃]
    [LieRing L₄] [LieAlgebra R L₄] {P₃ : L₃ →ₗ[R] L₃} {P₄ : L₄ →ₗ[R] L₄}
    (h : RotaBaxterLieHom P₃ P₄) (g : RotaBaxterLieHom P₂ P₃) (f : RotaBaxterLieHom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity law for composition of bundled Rota–Baxter Lie algebra morphisms. -/
@[simp, grind =]
theorem id_comp (f : RotaBaxterLieHom P₁ P₂) : (id P₂).comp f = f := by
  ext
  rfl

/-- Right identity law for composition of bundled Rota–Baxter Lie algebra morphisms. -/
@[simp, grind =]
theorem comp_id (f : RotaBaxterLieHom P₁ P₂) : f.comp (id P₁) = f := by
  ext
  rfl

end RotaBaxterLieHom

/-- Bundled equivalence (isomorphism) of Rota–Baxter Lie algebras from $(L_1, P_1)$ to
$(L_2, P_2)$: a Lie algebra equivalence intertwining $P_1$ and $P_2$. -/
structure RotaBaxterLieEquiv (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂) extends L₁ ≃ₗ⁅R⁆ L₂ where
  /-- Intertwining with the Rota–Baxter operators: $e(P_1(x)) = P_2(e(x))$. -/
  map_rb' : ∀ x : L₁, toFun (P₁ x) = P₂ (toFun x)

namespace RotaBaxterLieEquiv

variable {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂}

/-- Injectivity of coercion from `RotaBaxterLieEquiv` to `LieEquiv`. -/
theorem toLieEquiv_injective :
    Function.Injective (toLieEquiv : RotaBaxterLieEquiv P₁ P₂ → L₁ ≃ₗ⁅R⁆ L₂)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance for bundled Rota–Baxter Lie algebra equivalences. -/
instance instEquivLike : EquivLike (RotaBaxterLieEquiv P₁ P₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toLieEquiv_injective (DFunLike.coe_injective h)

/-- `LinearEquivClass` instance for bundled Rota–Baxter Lie algebra equivalences over $R$. -/
instance instLinearEquivClass : LinearEquivClass (RotaBaxterLieEquiv P₁ P₂) R L₁ L₂ where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- `LieHomClass` instance for bundled Rota–Baxter Lie algebra equivalences over $R$. -/
instance instLieHomClass : LieHomClass (RotaBaxterLieEquiv P₁ P₂) R L₁ L₂ where
  map_lie e _ _ := e.map_lie'

attribute [coe] RotaBaxterLieEquiv.toLieEquiv

/-- Coercion from a bundled Rota–Baxter Lie equivalence to its underlying Lie algebra
equivalence. -/
instance instCoeOutLieEquiv : CoeOut (RotaBaxterLieEquiv P₁ P₂) (L₁ ≃ₗ⁅R⁆ L₂) :=
  ⟨RotaBaxterLieEquiv.toLieEquiv⟩

/-- Two bundled Rota–Baxter Lie algebra equivalences are equal if they agree pointwise on $L_1$. -/
@[ext]
theorem ext {e₁ e₂ : RotaBaxterLieEquiv P₁ P₂} (h : ∀ x : L₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion to `LieEquiv` preserves pointwise evaluation. -/
@[simp, norm_cast]
theorem coe_toLieEquiv (e : RotaBaxterLieEquiv P₁ P₂) : ⇑(e : L₁ ≃ₗ⁅R⁆ L₂) = e :=
  rfl

/-- A bundled Rota–Baxter Lie algebra equivalence intertwines $P_1$ and $P_2$. -/
@[simp, grind =]
theorem map_rb (e : RotaBaxterLieEquiv P₁ P₂) (x : L₁) : e (P₁ x) = P₂ (e x) :=
  e.map_rb' x

/-- A bundled Rota–Baxter Lie algebra equivalence preserves the Lie bracket. -/
@[simp, grind =]
protected theorem map_lie (e : RotaBaxterLieEquiv P₁ P₂) (x y : L₁) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie'

/-- Reflexivity of Rota–Baxter Lie algebra equivalences. -/
@[refl]
def refl (P₁ : L₁ →ₗ[R] L₁) : RotaBaxterLieEquiv P₁ P₁ :=
  ⟨LieEquiv.refl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieEquiv.refl`. -/
theorem refl_def (P₁ : L₁ →ₗ[R] L₁) :
    refl P₁ = ⟨LieEquiv.refl, fun _ ↦ rfl⟩ :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (P₁ : L₁ →ₗ[R] L₁) (x : L₁) : refl P₁ x = x :=
  rfl

/-- Symmetry (inverse) of a Rota–Baxter Lie algebra equivalence. -/
@[symm]
def symm (e : RotaBaxterLieEquiv P₁ P₂) : RotaBaxterLieEquiv P₂ P₁ where
  toLieEquiv := e.toLieEquiv.symm
  map_rb' y :=
    (e.toLieEquiv.symm_apply_eq (x := P₂ y) (y := P₁ (e.toLieEquiv.symm y))).2 <|
      (congrArg P₂ (e.toLieEquiv.apply_symm_apply y)).symm.trans
        (e.map_rb (e.toLieEquiv.symm y)).symm

/-- The inverse of a Rota–Baxter Lie algebra equivalence intertwines $P_2$ and $P_1$. -/
theorem map_rb_symm (e : RotaBaxterLieEquiv P₁ P₂) (y : L₂) :
    e.symm (P₂ y) = P₁ (e.symm y) :=
  e.symm.map_rb y

/-- Underlying `LieEquiv` of `LieAlgebra.RotaBaxterLieEquiv.symm`. -/
@[simp]
theorem symm_toLieEquiv (e : RotaBaxterLieEquiv P₁ P₂) :
    (e.symm : L₂ ≃ₗ⁅R⁆ L₁) = (e : L₁ ≃ₗ⁅R⁆ L₂).symm :=
  rfl

/-- Right inverse cancellation for `LieAlgebra.RotaBaxterLieEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : RotaBaxterLieEquiv P₁ P₂) (y : L₂) : e (e.symm y) = y := by
  change e.toLieEquiv (e.toLieEquiv.symm y) = y
  exact e.toLieEquiv.apply_symm_apply y

/-- Left inverse cancellation for `LieAlgebra.RotaBaxterLieEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : RotaBaxterLieEquiv P₁ P₂) (x : L₁) : e.symm (e x) = x := by
  change e.toLieEquiv.symm (e.toLieEquiv x) = x
  exact e.toLieEquiv.symm_apply_apply x

/-- Double inversion of `LieAlgebra.RotaBaxterLieEquiv` is the identity. -/
@[simp]
theorem symm_symm (e : RotaBaxterLieEquiv P₁ P₂) : e.symm.symm = e :=
  toLieEquiv_injective rfl

/-- Transitivity (composition) of Rota–Baxter Lie algebra equivalences. -/
@[trans]
def trans {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (e₁ : RotaBaxterLieEquiv P₁ P₂) (e₂ : RotaBaxterLieEquiv P₂ P₃) :
    RotaBaxterLieEquiv P₁ P₃ where
  toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
  map_rb' x := by
    change e₂ (e₁ (P₁ x)) = P₃ (e₂ (e₁ x))
    rw [e₁.map_rb, e₂.map_rb]

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieEquiv.trans`. -/
theorem trans_def {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (e₁ : RotaBaxterLieEquiv P₁ P₂) (e₂ : RotaBaxterLieEquiv P₂ P₃) :
    e₁.trans e₂ =
      { toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
        map_rb' := fun x ↦ by
          change e₂ (e₁ (P₁ x)) = P₃ (e₂ (e₁ x))
          rw [e₁.map_rb, e₂.map_rb] } :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply {L₃ : Type*} [LieRing L₃] [LieAlgebra R L₃] {P₃ : L₃ →ₗ[R] L₃}
    (e₁ : RotaBaxterLieEquiv P₁ P₂) (e₂ : RotaBaxterLieEquiv P₂ P₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

/-- Left identity law for `LieAlgebra.RotaBaxterLieEquiv.trans`. -/
@[simp]
theorem refl_trans (e : RotaBaxterLieEquiv P₁ P₂) : (refl P₁).trans e = e :=
  ext fun _ ↦ rfl

/-- Right identity law for `LieAlgebra.RotaBaxterLieEquiv.trans`. -/
@[simp]
theorem trans_refl (e : RotaBaxterLieEquiv P₁ P₂) : e.trans (refl P₂) = e :=
  ext fun _ ↦ rfl

/-- Associativity of `LieAlgebra.RotaBaxterLieEquiv.trans`. -/
theorem trans_assoc {L₃ L₄ : Type*} [LieRing L₃] [LieAlgebra R L₃]
    [LieRing L₄] [LieAlgebra R L₄] {P₃ : L₃ →ₗ[R] L₃} {P₄ : L₄ →ₗ[R] L₄}
    (e₁ : RotaBaxterLieEquiv P₁ P₂) (e₂ : RotaBaxterLieEquiv P₂ P₃)
    (e₃ : RotaBaxterLieEquiv P₃ P₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  ext fun _ ↦ rfl

/-- Composing a Rota–Baxter Lie equivalence with its inverse yields `refl`. -/
@[simp]
theorem self_trans_symm (e : RotaBaxterLieEquiv P₁ P₂) : e.trans e.symm = refl P₁ :=
  ext e.symm_apply_apply

/-- Composing the inverse of a Rota–Baxter Lie equivalence with itself yields `refl`. -/
@[simp]
theorem symm_trans_self (e : RotaBaxterLieEquiv P₁ P₂) : e.symm.trans e = refl P₂ :=
  ext e.apply_symm_apply

/-- Reinterpret a bundled Rota–Baxter Lie equivalence as a Rota–Baxter Lie morphism. -/
@[coe]
def toRotaBaxterLieHom (e : RotaBaxterLieEquiv P₁ P₂) : RotaBaxterLieHom P₁ P₂ :=
  ⟨e.toLieEquiv.toLieHom, e.map_rb'⟩

/-- Coercion from a bundled Rota–Baxter Lie equivalence to a Rota–Baxter Lie morphism. -/
instance instCoeOutRotaBaxterLieHom :
    CoeOut (RotaBaxterLieEquiv P₁ P₂) (RotaBaxterLieHom P₁ P₂) :=
  ⟨toRotaBaxterLieHom⟩

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieEquiv.toRotaBaxterLieHom`. -/
theorem toRotaBaxterLieHom_def (e : RotaBaxterLieEquiv P₁ P₂) :
    e.toRotaBaxterLieHom = ⟨e.toLieEquiv.toLieHom, e.map_rb'⟩ :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieEquiv.toRotaBaxterLieHom`. -/
@[simp, grind =]
theorem toRotaBaxterLieHom_apply (e : RotaBaxterLieEquiv P₁ P₂) (x : L₁) :
    e.toRotaBaxterLieHom x = e x :=
  rfl

/-- Promote a bijective Rota–Baxter Lie algebra morphism to an equivalence. -/
noncomputable def ofBijective {f : RotaBaxterLieHom P₁ P₂} (hf : Function.Bijective f) :
    RotaBaxterLieEquiv P₁ P₂ where
  toLieEquiv := LieEquiv.ofBijective (f : L₁ →ₗ⁅R⁆ L₂) hf
  map_rb' := f.map_rb'

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieEquiv.ofBijective`. -/
theorem ofBijective_def {f : RotaBaxterLieHom P₁ P₂} (hf : Function.Bijective f) :
    ofBijective hf =
      { toLieEquiv := LieEquiv.ofBijective (f : L₁ →ₗ⁅R⁆ L₂) hf
        map_rb' := f.map_rb' } :=
  rfl

/-- Pointwise evaluation of `LieAlgebra.RotaBaxterLieEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply {f : RotaBaxterLieHom P₁ P₂} (hf : Function.Bijective f) (x : L₁) :
    ofBijective hf x = f x :=
  rfl

end RotaBaxterLieEquiv

end RotaBaxterLieMorphisms

end LieAlgebra

/-! ### 3. Rota–Baxter Lie Subalgebras and Ideals -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie subalgebra $K \le L$ is *Rota–Baxter closed* with respect to $P : L \to_R L$ if
$P(x) \in K$ for all $x \in K$. -/
def IsRotaBaxterClosed (P : L →ₗ[R] L) (K : LieSubalgebra R L) : Prop :=
  ∀ ⦃x : L⦄, x ∈ K → P x ∈ K

/-- Definitional unfolding of `LieSubalgebra.IsRotaBaxterClosed`. -/
theorem isRotaBaxterClosed_def (P : L →ₗ[R] L) (K : LieSubalgebra R L) :
    IsRotaBaxterClosed P K = ∀ ⦃x : L⦄, x ∈ K → P x ∈ K :=
  rfl

/-- Pointwise characterization of `LieSubalgebra.IsRotaBaxterClosed`. -/
@[simp, grind =]
theorem isRotaBaxterClosed_iff (P : L →ₗ[R] L) (K : LieSubalgebra R L) :
    IsRotaBaxterClosed P K ↔ ∀ ⦃x : L⦄, x ∈ K → P x ∈ K :=
  Iff.rfl

/-- Restriction of a linear endomorphism $P : L \to_R L$ to a Rota–Baxter closed Lie subalgebra
$K \le L$. -/
def rotaBaxterOp (P : L →ₗ[R] L) (K : LieSubalgebra R L) (hK : IsRotaBaxterClosed P K) :
    K →ₗ[R] K :=
  P.restrict (p := K.toSubmodule) (q := K.toSubmodule) fun _ hx ↦ hK hx

/-- Definitional unfolding of `LieSubalgebra.rotaBaxterOp`. -/
theorem rotaBaxterOp_def (P : L →ₗ[R] L) (K : LieSubalgebra R L)
    (hK : IsRotaBaxterClosed P K) :
    rotaBaxterOp P K hK =
      P.restrict (p := K.toSubmodule) (q := K.toSubmodule) fun _ hx ↦ hK hx :=
  rfl

/-- Pointwise evaluation of `LieSubalgebra.rotaBaxterOp`. -/
@[simp, grind =]
theorem rotaBaxterOp_apply (P : L →ₗ[R] L) (K : LieSubalgebra R L)
    (hK : IsRotaBaxterClosed P K) (x : K) :
    rotaBaxterOp P K hK x = ⟨P x, hK x.property⟩ :=
  rfl

/-- The restriction `LieSubalgebra.rotaBaxterOp` of a Rota–Baxter Lie operator of weight
$\lambda$ to a Rota–Baxter closed subalgebra is a Rota–Baxter Lie operator of weight $\lambda$. -/
theorem isRotaBaxterLieOperator_rotaBaxterOp {lam : R} {P : L →ₗ[R] L}
    (hP : LieAlgebra.IsRotaBaxterLieOperator lam P)
    (K : LieSubalgebra R L) (hK : IsRotaBaxterClosed P K) :
    LieAlgebra.IsRotaBaxterLieOperator lam (rotaBaxterOp P K hK) := by
  intro x y
  apply Subtype.ext
  exact hP.map_lie_map x.val y.val

/-- Canonical inclusion of a Rota–Baxter closed Lie subalgebra $(K, P|_K)$ into $(L, P)$ as a
Rota–Baxter Lie algebra morphism. -/
def rotaBaxterIncl (P : L →ₗ[R] L) (K : LieSubalgebra R L) (hK : IsRotaBaxterClosed P K) :
    LieAlgebra.RotaBaxterLieHom (rotaBaxterOp P K hK) P where
  toLieHom := K.incl
  map_rb' _ := rfl

/-- Definitional unfolding of `LieSubalgebra.rotaBaxterIncl`. -/
theorem rotaBaxterIncl_def (P : L →ₗ[R] L) (K : LieSubalgebra R L)
    (hK : IsRotaBaxterClosed P K) :
    rotaBaxterIncl P K hK = ⟨K.incl, fun _ ↦ rfl⟩ :=
  rfl

/-- Pointwise evaluation of `LieSubalgebra.rotaBaxterIncl`. -/
@[simp, grind =]
theorem rotaBaxterIncl_apply (P : L →ₗ[R] L) (K : LieSubalgebra R L)
    (hK : IsRotaBaxterClosed P K) (x : K) :
    rotaBaxterIncl P K hK x = x :=
  rfl

end LieSubalgebra

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie ideal $I \trianglelefteq L$ is *Rota–Baxter closed* with respect to $P : L \to_R L$ if
$P(x) \in I$ for all $x \in I$. -/
def IsRotaBaxterClosed (P : L →ₗ[R] L) (I : LieIdeal R L) : Prop :=
  ∀ ⦃x : L⦄, x ∈ I → P x ∈ I

/-- Definitional unfolding of `LieIdeal.IsRotaBaxterClosed`. -/
theorem isRotaBaxterClosed_def (P : L →ₗ[R] L) (I : LieIdeal R L) :
    IsRotaBaxterClosed P I = ∀ ⦃x : L⦄, x ∈ I → P x ∈ I :=
  rfl

/-- Pointwise characterization of `LieIdeal.IsRotaBaxterClosed`. -/
@[simp, grind =]
theorem isRotaBaxterClosed_iff (P : L →ₗ[R] L) (I : LieIdeal R L) :
    IsRotaBaxterClosed P I ↔ ∀ ⦃x : L⦄, x ∈ I → P x ∈ I :=
  Iff.rfl

/-- Linear endomorphism induced on the quotient Lie algebra $L / I$ by a linear map
$P : L \to_R L$ preserving the ideal $I$. -/
def quotientRotaBaxterOp (P : L →ₗ[R] L) (I : LieIdeal R L) (hI : IsRotaBaxterClosed P I) :
    (L ⧸ I) →ₗ[R] (L ⧸ I) :=
  I.toSubmodule.mapQ I.toSubmodule P fun _ hx ↦ hI hx

/-- Definitional unfolding of `LieIdeal.quotientRotaBaxterOp`. -/
theorem quotientRotaBaxterOp_def (P : L →ₗ[R] L) (I : LieIdeal R L)
    (hI : IsRotaBaxterClosed P I) :
    quotientRotaBaxterOp P I hI =
      I.toSubmodule.mapQ I.toSubmodule P fun _ hx ↦ hI hx :=
  rfl

/-- Pointwise evaluation of `LieIdeal.quotientRotaBaxterOp` on cosets. -/
@[simp, grind =]
theorem quotientRotaBaxterOp_apply (P : L →ₗ[R] L) (I : LieIdeal R L)
    (hI : IsRotaBaxterClosed P I) (x : L) :
    quotientRotaBaxterOp P I hI (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk (P x) :=
  rfl

/-- The quotient operator `LieIdeal.quotientRotaBaxterOp` induced by a Rota–Baxter Lie operator
of weight $\lambda$ on a Rota–Baxter closed Lie ideal is a Rota–Baxter Lie operator of weight
$\lambda$. -/
theorem isRotaBaxterLieOperator_quotientRotaBaxterOp {lam : R} {P : L →ₗ[R] L}
    (hP : LieAlgebra.IsRotaBaxterLieOperator lam P)
    (I : LieIdeal R L) (hI : IsRotaBaxterClosed P I) :
    LieAlgebra.IsRotaBaxterLieOperator lam (quotientRotaBaxterOp P I hI) := by
  intro x y
  induction x using Submodule.Quotient.induction_on with | _ x
  induction y using Submodule.Quotient.induction_on with | _ y
  simp only [← LieSubmodule.Quotient.mk_bracket, quotientRotaBaxterOp_apply]
  exact congrArg LieSubmodule.Quotient.mk (hP.map_lie_map x y)

/-- Canonical quotient morphism $(L, P) \to (L / I, \overline{P})$ for a Rota–Baxter closed Lie
ideal $I \trianglelefteq L$. -/
def mkQRotaBaxterHom (P : L →ₗ[R] L) (I : LieIdeal R L) (hI : IsRotaBaxterClosed P I) :
    LieAlgebra.RotaBaxterLieHom P (quotientRotaBaxterOp P I hI) where
  toLieHom := I.mkQ
  map_rb' _ := rfl

/-- Definitional unfolding of `LieIdeal.mkQRotaBaxterHom`. -/
theorem mkQRotaBaxterHom_def (P : L →ₗ[R] L) (I : LieIdeal R L)
    (hI : IsRotaBaxterClosed P I) :
    mkQRotaBaxterHom P I hI = ⟨I.mkQ, fun _ ↦ rfl⟩ :=
  rfl

/-- Pointwise evaluation of `LieIdeal.mkQRotaBaxterHom`. -/
@[simp, grind =]
theorem mkQRotaBaxterHom_apply (P : L →ₗ[R] L) (I : LieIdeal R L)
    (hI : IsRotaBaxterClosed P I) (x : L) :
    mkQRotaBaxterHom P I hI x = LieSubmodule.Quotient.mk x :=
  rfl

end LieIdeal

namespace LieAlgebra.RotaBaxterLieHom

variable {R L₁ L₂ : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]
  {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂}

/-- The range subalgebra of a Rota–Baxter Lie algebra morphism `f : RotaBaxterLieHom P₁ P₂`. -/
def range (f : RotaBaxterLieHom P₁ P₂) : LieSubalgebra R L₂ :=
  f.toLieHom.range

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieHom.range`. -/
theorem range_def (f : RotaBaxterLieHom P₁ P₂) :
    f.range = f.toLieHom.range :=
  rfl

/-- Membership characterization for `LieAlgebra.RotaBaxterLieHom.range`. -/
@[simp, grind =]
theorem mem_range (f : RotaBaxterLieHom P₁ P₂) {y : L₂} :
    y ∈ f.range ↔ ∃ x : L₁, f x = y :=
  LieHom.mem_range f.toLieHom y

/-- The kernel ideal of a Rota–Baxter Lie algebra morphism `f : RotaBaxterLieHom P₁ P₂`. -/
def ker (f : RotaBaxterLieHom P₁ P₂) : LieIdeal R L₁ :=
  f.toLieHom.ker

/-- Definitional unfolding of `LieAlgebra.RotaBaxterLieHom.ker`. -/
theorem ker_def (f : RotaBaxterLieHom P₁ P₂) :
    f.ker = f.toLieHom.ker :=
  rfl

/-- Membership characterization for `LieAlgebra.RotaBaxterLieHom.ker`. -/
@[simp, grind =]
theorem mem_ker (f : RotaBaxterLieHom P₁ P₂) {x : L₁} :
    x ∈ f.ker ↔ f x = 0 :=
  LieHom.mem_ker (f := f.toLieHom)

/-- The range of a morphism of Rota–Baxter Lie algebras is a Rota–Baxter closed Lie subalgebra
of the codomain. -/
theorem range_isRotaBaxterClosed (f : RotaBaxterLieHom P₁ P₂) :
    LieSubalgebra.IsRotaBaxterClosed P₂ f.range := by
  intro y hy
  obtain ⟨x, rfl⟩ := (mem_range f).1 hy
  exact (mem_range f).2 ⟨P₁ x, f.map_rb x⟩

/-- The kernel of a morphism of Rota–Baxter Lie algebras is a Rota–Baxter closed Lie ideal of
the domain. -/
theorem ker_isRotaBaxterClosed (f : RotaBaxterLieHom P₁ P₂) :
    LieIdeal.IsRotaBaxterClosed P₁ f.ker := by
  intro x hx
  rw [mem_ker] at hx ⊢
  rw [f.map_rb, hx, map_zero]

end LieAlgebra.RotaBaxterLieHom

/-! ### 4. Left and Right Rota–Baxter Lie Modules -/

namespace LieModule

section LeftRotaBaxterModule

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A left $L$-module $V$ equipped with an $R$-linear endomorphism $T : V \to_R V$ is a *left
Rota–Baxter Lie module* of weight $\lambda \in R$ over $(L, P)$ if
$[P(g), T(v)] = T([P(g), v] + [g, T(v)] + \lambda [g, v])$ for all $g \in L$ and $v \in V$. -/
def IsLeftRotaBaxterModule (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V) : Prop :=
  ∀ (g : L) (v : V), ⁅P g, T v⁆ = T (⁅P g, v⁆ + ⁅g, T v⁆ + lam • ⁅g, v⁆)

/-- Definitional unfolding of `LieModule.IsLeftRotaBaxterModule`. -/
theorem isLeftRotaBaxterModule_def (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V) :
    IsLeftRotaBaxterModule lam P T =
      ∀ (g : L) (v : V), ⁅P g, T v⁆ = T (⁅P g, v⁆ + ⁅g, T v⁆ + lam • ⁅g, v⁆) :=
  rfl

/-- Pointwise characterization of `LieModule.IsLeftRotaBaxterModule`. -/
@[simp, grind =]
theorem isLeftRotaBaxterModule_iff (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V) :
    IsLeftRotaBaxterModule lam P T ↔
      ∀ (g : L) (v : V), ⁅P g, T v⁆ = T (⁅P g, v⁆ + ⁅g, T v⁆ + lam • ⁅g, v⁆) :=
  Iff.rfl

end LeftRotaBaxterModule

section RightRotaBaxterModule

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V]

/-- An $R$-bilinear map $\mathrm{act} : V \to_R (L \to_R V)$ defines a *right Lie module* over
$L$ if $(x \cdot [g, h]) = (x \cdot g) \cdot h - (x \cdot h) \cdot g$ for all $x \in V$ and
$g, h \in L$. -/
def IsRightLieModule (act : V →ₗ[R] L →ₗ[R] V) : Prop :=
  ∀ (x : V) (g h : L), act x ⁅g, h⁆ = act (act x g) h - act (act x h) g

/-- Definitional unfolding of `LieModule.IsRightLieModule`. -/
theorem isRightLieModule_def (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightLieModule act =
      ∀ (x : V) (g h : L), act x ⁅g, h⁆ = act (act x g) h - act (act x h) g :=
  rfl

/-- Pointwise characterization of `LieModule.IsRightLieModule`. -/
@[simp, grind =]
theorem isRightLieModule_iff (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightLieModule act ↔
      ∀ (x : V) (g h : L), act x ⁅g, h⁆ = act (act x g) h - act (act x h) g :=
  Iff.rfl

/-- Given a right $R$-bilinear action $\mathrm{act} : V \to_R (L \to_R V)$ and linear maps
$P : L \to_R L$, $T : V \to_R V$, the pair $(V, T)$ is a *right Rota–Baxter Lie module* of weight
$\lambda \in R$ over $(L, P)$ if
$T(v) \cdot P(g) = T(v \cdot P(g) + T(v) \cdot g + \lambda (v \cdot g))$ for all $g \in L$ and
$v \in V$. -/
def IsRightRotaBaxterModule (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V)
    (act : V →ₗ[R] L →ₗ[R] V) : Prop :=
  ∀ (g : L) (v : V), act (T v) (P g) = T (act v (P g) + act (T v) g + lam • act v g)

/-- Definitional unfolding of `LieModule.IsRightRotaBaxterModule`. -/
theorem isRightRotaBaxterModule_def (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V)
    (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightRotaBaxterModule lam P T act =
      ∀ (g : L) (v : V), act (T v) (P g) = T (act v (P g) + act (T v) g + lam • act v g) :=
  rfl

/-- Pointwise characterization of `LieModule.IsRightRotaBaxterModule`. -/
@[simp, grind =]
theorem isRightRotaBaxterModule_iff (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V)
    (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightRotaBaxterModule lam P T act ↔
      ∀ (g : L) (v : V), act (T v) (P g) = T (act v (P g) + act (T v) g + lam • act v g) :=
  Iff.rfl

/-- Negated argument-flip $g \mapsto v \mapsto -\mathrm{act}(v)(g)$ converting a right
$L$-action on $V$ into a left $L$-action on $V$. -/
def flipNeg (act : V →ₗ[R] L →ₗ[R] V) : L →ₗ[R] V →ₗ[R] V :=
  -act.flip

/-- Definitional unfolding of `LieModule.flipNeg`. -/
theorem flipNeg_def (act : V →ₗ[R] L →ₗ[R] V) :
    flipNeg act = -act.flip :=
  rfl

/-- Pointwise evaluation of `LieModule.flipNeg`. -/
@[simp, grind =]
theorem flipNeg_apply (act : V →ₗ[R] L →ₗ[R] V) (g : L) (v : V) :
    flipNeg act g v = -act v g :=
  rfl

/-- A bilinear map $\mathrm{act} : V \to_R (L \to_R V)$ is a right Lie module action if and only
if `flipNeg act` satisfies the left Lie module identity
$\rho([g, h])(x) = \rho(g)(\rho(h)(x)) - \rho(h)(\rho(g)(x))$. -/
theorem isRightLieModule_iff_flipNeg (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightLieModule act ↔
      ∀ (g h : L) (x : V),
        flipNeg act ⁅g, h⁆ x =
          flipNeg act g (flipNeg act h x) - flipNeg act h (flipNeg act g x) := by
  simp only [isRightLieModule_iff, flipNeg_apply, map_neg, neg_neg, neg_eq_iff_eq_neg, neg_sub]
  exact ⟨fun h g h' x ↦ h x g h', fun h x g h' ↦ h g h' x⟩

/-- A bilinear map $\mathrm{act} : V \to_R (L \to_R V)$ satisfies the right Rota–Baxter module
identity for $(P, T)$ of weight $\lambda$ if and only if `flipNeg act` satisfies the left
Rota–Baxter module identity for $(P, T)$ of weight $\lambda$. -/
theorem isRightRotaBaxterModule_iff_flipNeg (lam : R) (P : L →ₗ[R] L) (T : V →ₗ[R] V)
    (act : V →ₗ[R] L →ₗ[R] V) :
    IsRightRotaBaxterModule lam P T act ↔
      ∀ (g : L) (v : V),
        flipNeg act (P g) (T v) =
          T (flipNeg act (P g) v + flipNeg act g (T v) + lam • flipNeg act g v) := by
  simp only [isRightRotaBaxterModule_iff, flipNeg_apply, smul_neg, ← neg_add, map_neg, neg_inj]

end RightRotaBaxterModule

end LieModule

namespace LieAlgebra

section AdjointModule

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint module of a Rota–Baxter Lie algebra $(L, P)$ of weight $\lambda$ is a left
Rota–Baxter Lie module $(L, P)$ over $(L, P)$ of weight $\lambda$. -/
theorem isLeftRotaBaxterModule_adjoint {lam : R} {P : L →ₗ[R] L}
    (hP : IsRotaBaxterLieOperator lam P) :
    LieModule.IsLeftRotaBaxterModule lam P P :=
  hP

/-- Equivalence between `LieModule.IsLeftRotaBaxterModule lam P P` and
`LieAlgebra.IsRotaBaxterLieOperator lam P`. -/
@[grind =]
theorem isLeftRotaBaxterModule_adjoint_iff (lam : R) (P : L →ₗ[R] L) :
    LieModule.IsLeftRotaBaxterModule lam P P ↔ IsRotaBaxterLieOperator lam P :=
  Iff.rfl

end AdjointModule

/-! ### 5. Matched Pairs of Lie Algebras and of Rota–Baxter Lie Algebras -/

section MatchedPair

variable {R L₁ L₂ : Type*} [CommRing R]
  [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- A pair of $R$-bilinear mutual actions $\triangleright : L_2 \to_R (L_1 \to_R L_1)$ and
$\triangleleft : L_2 \to_R (L_1 \to_R L_2)$ forms a *matched pair of Lie algebras* $(L_1, L_2)$ if
$L_1$ is a left $L_2$-module via $\triangleright$, $L_2$ is a right $L_1$-module via
$\triangleleft$, and the coupled cocycle identities
$a \triangleright [x, y] = [a \triangleright x, y] + [x, a \triangleright y] +
(a \triangleleft x) \triangleright y - (a \triangleleft y) \triangleright x$ and
$[a, b] \triangleleft x = [a, b \triangleleft x] + [a \triangleleft x, b] +
a \triangleleft (b \triangleright x) - b \triangleleft (a \triangleright x)$ hold. -/
def IsMatchedPair' (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) : Prop :=
  (∀ (a b : L₂) (x : L₁),
    triangleright ⁅a, b⁆ x =
      triangleright a (triangleright b x) - triangleright b (triangleright a x)) ∧
  (∀ (a : L₂) (x y : L₁),
    triangleleft a ⁅x, y⁆ =
      triangleleft (triangleleft a x) y - triangleleft (triangleleft a y) x) ∧
  (∀ (a : L₂) (x y : L₁),
    triangleright a ⁅x, y⁆ =
      ⁅triangleright a x, y⁆ + ⁅x, triangleright a y⁆ +
        triangleright (triangleleft a x) y - triangleright (triangleleft a y) x) ∧
  (∀ (a b : L₂) (x : L₁),
    triangleleft ⁅a, b⁆ x =
      ⁅a, triangleleft b x⁆ + ⁅triangleleft a x, b⁆ +
        triangleleft a (triangleright b x) - triangleleft b (triangleright a x))

/-- Definitional unfolding of `LieAlgebra.IsMatchedPair`. -/
private theorem isMatchedPair_def (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) :
    IsMatchedPair' triangleright triangleleft =
      ((∀ (a b : L₂) (x : L₁),
        triangleright ⁅a, b⁆ x =
          triangleright a (triangleright b x) - triangleright b (triangleright a x)) ∧
      (∀ (a : L₂) (x y : L₁),
        triangleleft a ⁅x, y⁆ =
          triangleleft (triangleleft a x) y - triangleleft (triangleleft a y) x) ∧
      (∀ (a : L₂) (x y : L₁),
        triangleright a ⁅x, y⁆ =
          ⁅triangleright a x, y⁆ + ⁅x, triangleright a y⁆ +
            triangleright (triangleleft a x) y - triangleright (triangleleft a y) x) ∧
      (∀ (a b : L₂) (x : L₁),
        triangleleft ⁅a, b⁆ x =
          ⁅a, triangleleft b x⁆ + ⁅triangleleft a x, b⁆ +
            triangleleft a (triangleright b x) - triangleleft b (triangleright a x))) :=
  rfl

/-- Componentwise characterization of `LieAlgebra.IsMatchedPair`. -/
@[simp, grind =]
theorem isMatchedPair_iff' (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) :
    IsMatchedPair' triangleright triangleleft ↔
      (∀ (a b : L₂) (x : L₁),
        triangleright ⁅a, b⁆ x =
          triangleright a (triangleright b x) - triangleright b (triangleright a x)) ∧
      (∀ (a : L₂) (x y : L₁),
        triangleleft a ⁅x, y⁆ =
          triangleleft (triangleleft a x) y - triangleleft (triangleleft a y) x) ∧
      (∀ (a : L₂) (x y : L₁),
        triangleright a ⁅x, y⁆ =
          ⁅triangleright a x, y⁆ + ⁅x, triangleright a y⁆ +
            triangleright (triangleleft a x) y - triangleright (triangleleft a y) x) ∧
      (∀ (a b : L₂) (x : L₁),
        triangleleft ⁅a, b⁆ x =
          ⁅a, triangleleft b x⁆ + ⁅triangleleft a x, b⁆ +
            triangleleft a (triangleright b x) - triangleleft b (triangleright a x)) :=
  Iff.rfl

/-- In a matched pair of Lie algebras, the right action `triangleleft` satisfies
`LieModule.IsRightLieModule`. -/
theorem IsMatchedPair'.isRightLieModule {triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁}
    {triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂}
    (h : IsMatchedPair' triangleright triangleleft) :
    LieModule.IsRightLieModule triangleleft :=
  h.2.1

/-- Data $(P_1, P_2, \triangleright, \triangleleft)$ forms a *matched pair of Rota–Baxter Lie
algebras of weight $\lambda$* if $(\triangleright, \triangleleft)$ is a matched pair of Lie
algebras, $P_1$ and $P_2$ are Rota–Baxter Lie operators of weight $\lambda$, and the mutual actions
satisfy the left and right Rota–Baxter module identities
$P_2(a) \triangleright P_1(x) = P_1(P_2(a) \triangleright x + a \triangleright P_1(x) +
\lambda (a \triangleright x))$ and
$P_2(a) \triangleleft P_1(x) = P_2(a \triangleleft P_1(x) + P_2(a) \triangleleft x +
\lambda (a \triangleleft x))$. -/
def IsRotaBaxterMatchedPair (lam : R) (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂)
    (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) : Prop :=
  IsMatchedPair' triangleright triangleleft ∧
  IsRotaBaxterLieOperator lam P₁ ∧
  IsRotaBaxterLieOperator lam P₂ ∧
  (∀ (a : L₂) (x : L₁),
    triangleright (P₂ a) (P₁ x) =
      P₁ (triangleright (P₂ a) x + triangleright a (P₁ x) + lam • triangleright a x)) ∧
  (∀ (a : L₂) (x : L₁),
    triangleleft (P₂ a) (P₁ x) =
      P₂ (triangleleft a (P₁ x) + triangleleft (P₂ a) x + lam • triangleleft a x))

/-- Definitional unfolding of `LieAlgebra.IsRotaBaxterMatchedPair`. -/
theorem isRotaBaxterMatchedPair_def (lam : R) (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂)
    (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) :
    IsRotaBaxterMatchedPair lam P₁ P₂ triangleright triangleleft =
      (IsMatchedPair' triangleright triangleleft ∧
      IsRotaBaxterLieOperator lam P₁ ∧
      IsRotaBaxterLieOperator lam P₂ ∧
      (∀ (a : L₂) (x : L₁),
        triangleright (P₂ a) (P₁ x) =
          P₁ (triangleright (P₂ a) x + triangleright a (P₁ x) + lam • triangleright a x)) ∧
      (∀ (a : L₂) (x : L₁),
        triangleleft (P₂ a) (P₁ x) =
          P₂ (triangleleft a (P₁ x) + triangleleft (P₂ a) x + lam • triangleleft a x))) :=
  rfl

/-- Componentwise characterization of `LieAlgebra.IsRotaBaxterMatchedPair`. -/
@[simp, grind =]
theorem isRotaBaxterMatchedPair_iff (lam : R) (P₁ : L₁ →ₗ[R] L₁) (P₂ : L₂ →ₗ[R] L₂)
    (triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁)
    (triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂) :
    IsRotaBaxterMatchedPair lam P₁ P₂ triangleright triangleleft ↔
      IsMatchedPair' triangleright triangleleft ∧
      IsRotaBaxterLieOperator lam P₁ ∧
      IsRotaBaxterLieOperator lam P₂ ∧
      (∀ (a : L₂) (x : L₁),
        triangleright (P₂ a) (P₁ x) =
          P₁ (triangleright (P₂ a) x + triangleright a (P₁ x) + lam • triangleright a x)) ∧
      (∀ (a : L₂) (x : L₁),
        triangleleft (P₂ a) (P₁ x) =
          P₂ (triangleleft a (P₁ x) + triangleleft (P₂ a) x + lam • triangleleft a x)) :=
  Iff.rfl

/-- In a Rota–Baxter matched pair of Lie algebras, `triangleleft` satisfies
`LieModule.IsRightRotaBaxterModule`. -/
theorem IsRotaBaxterMatchedPair.isRightRotaBaxterModule {lam : R}
    {P₁ : L₁ →ₗ[R] L₁} {P₂ : L₂ →ₗ[R] L₂}
    {triangleright : L₂ →ₗ[R] L₁ →ₗ[R] L₁}
    {triangleleft : L₂ →ₗ[R] L₁ →ₗ[R] L₂}
    (h : IsRotaBaxterMatchedPair lam P₁ P₂ triangleright triangleleft) :
    LieModule.IsRightRotaBaxterModule lam P₁ P₂ triangleleft :=
  fun x a ↦ h.2.2.2.2 a x

end MatchedPair

end LieAlgebra

/-! ### 6. Concrete Realizations and Sharpness Witnesses on `AffineLine R` -/

namespace TauCeti.LieAlgebra.AffineLine

variable (R : Type*) [CommRing R]

/-- Coordinate projection `(a, b) ↦ (a, 0)` onto the dilation line of `AffineLine R`. -/
def projOp : AffineLine R →ₗ[R] AffineLine R where
  toFun u := (u.1, 0)
  map_add' _ _ := ext rfl (add_zero 0).symm
  map_smul' r _ := ext rfl (smul_zero r).symm

/-- Definitional unfolding of `TauCeti.LieAlgebra.AffineLine.projOp`. -/
theorem projOp_def :
    projOp R =
      { toFun := fun u : AffineLine R ↦ (u.1, 0)
        map_add' := fun _ _ ↦ ext rfl (add_zero 0).symm
        map_smul' := fun r _ ↦ ext rfl (smul_zero r).symm } :=
  rfl

/-- Pointwise evaluation of `TauCeti.LieAlgebra.AffineLine.projOp`. -/
@[simp, grind =]
theorem projOp_apply (u : AffineLine R) : projOp R u = (u.1, 0) :=
  rfl

/-- The coordinate projection `projOp R` is a Rota–Baxter Lie operator of weight `-1` on
`AffineLine R`. -/
theorem isRotaBaxterLieOperator_projOp :
    _root_.LieAlgebra.IsRotaBaxterLieOperator (-1 : R) (projOp R) := by
  intro u v
  ext <;> simp

/-- Skew projection `(a, b) ↦ (a + b, 0)` onto the dilation line of `AffineLine R`. -/
def skewProjOp : AffineLine R →ₗ[R] AffineLine R where
  toFun u := (u.1 + u.2, 0)
  map_add' u v := ext (add_add_add_comm u.1 u.2 v.1 v.2).symm (add_zero 0).symm
  map_smul' r u := ext (smul_add r u.1 u.2).symm (smul_zero r).symm

/-- Definitional unfolding of `TauCeti.LieAlgebra.AffineLine.skewProjOp`. -/
theorem skewProjOp_def :
    skewProjOp R =
      { toFun := fun u : AffineLine R ↦ (u.1 + u.2, 0)
        map_add' := fun u v ↦ ext (add_add_add_comm u.1 u.2 v.1 v.2).symm (add_zero 0).symm
        map_smul' := fun r u ↦ ext (smul_add r u.1 u.2).symm (smul_zero r).symm } :=
  rfl

/-- Pointwise evaluation of `TauCeti.LieAlgebra.AffineLine.skewProjOp`. -/
@[simp, grind =]
theorem skewProjOp_apply (u : AffineLine R) : skewProjOp R u = (u.1 + u.2, 0) :=
  rfl

/-- The skew projection `skewProjOp R` is a Rota–Baxter Lie operator of weight `-1` on
`AffineLine R`. -/
theorem isRotaBaxterLieOperator_skewProjOp :
    _root_.LieAlgebra.IsRotaBaxterLieOperator (-1 : R) (skewProjOp R) := by
  intro u v
  ext <;> simp
  ring

/-- Over any nontrivial commutative ring $R$, `skewProjOp R` separates $P[x, y]$ from
$P([P(x), y] + [x, P(y)] - [x, y])$ at the basis pair `(dilation R, translation R)`. -/
theorem skewProjOp_apply_lie_ne [Nontrivial R] :
    skewProjOp R ⁅dilation R, translation R⁆ ≠
      skewProjOp R
        (⁅skewProjOp R (dilation R), translation R⁆ +
          ⁅dilation R, skewProjOp R (translation R)⁆ +
          (-1 : R) • ⁅dilation R, translation R⁆) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1

/-- Diagonal-swap operator `(a, b) ↦ (b, b)` on `AffineLine R`. -/
def swapDiagOp : AffineLine R →ₗ[R] AffineLine R where
  toFun u := (u.2, u.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `TauCeti.LieAlgebra.AffineLine.swapDiagOp`. -/
theorem swapDiagOp_def :
    swapDiagOp R =
      { toFun := fun u : AffineLine R ↦ (u.2, u.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Pointwise evaluation of `TauCeti.LieAlgebra.AffineLine.swapDiagOp`. -/
@[simp, grind =]
theorem swapDiagOp_apply (u : AffineLine R) : swapDiagOp R u = (u.2, u.2) :=
  rfl

/-- The operator `swapDiagOp R` satisfies $P[u, v] = P([P(u), v] + [u, P(v)])$ for all
$u, v \in \mathrm{AffineLine}(R)$. -/
theorem swapDiagOp_apply_lie_eq (u v : AffineLine R) :
    swapDiagOp R ⁅u, v⁆ = swapDiagOp R (⁅swapDiagOp R u, v⁆ + ⁅u, swapDiagOp R v⁆) := by
  ext <;> simp

/-- Over any nontrivial commutative ring $R$, `swapDiagOp R` is not a weight-$0$ Rota–Baxter Lie
operator on `AffineLine R`. -/
theorem not_isRotaBaxterLieOperator_swapDiagOp [Nontrivial R] :
    ¬ _root_.LieAlgebra.IsRotaBaxterLieOperator (0 : R) (swapDiagOp R) := by
  intro h
  have hdt := h (dilation R) (translation R)
  have h1 := congrArg Prod.fst hdt
  simp at h1

end TauCeti.LieAlgebra.AffineLine
