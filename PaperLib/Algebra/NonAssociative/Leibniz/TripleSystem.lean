module

public import PaperLib.Algebra.Lie.YangBaxter
public import PaperLib.Algebra.NonAssociative.Leibniz.Right

/-!
# Leibniz Triple Systems, Derivations, Morphisms, and Subalgebras

This module develops Bremner and Sánchez-Ortega's theory of Leibniz triple systems over arbitrary
commutative rings:

- **Leibniz triple systems** (`LeibnizTriple.Algebra`): `R`-modules `L` equipped with an
  `R`-trilinear ternary bracket `{a, b, c}` satisfying the right and middle five-variable Leibniz
  triple identities, together with the abelian triple system (`Algebra.zero`), the canonical ternary
  system `{x, y, z} = ⁅⁅x, y⁆, z⁆` induced from any right Leibniz algebra (`Algebra.ofRightLeibniz`)
  or Lie algebra (`Algebra.ofLie`), and the canonical inclusion from Lie triple systems
  (`Algebra.ofLieTripleSystem` on `LinearMap.IsLieTripleSystem`).
- **Right multiplications and derivations**: right multiplication operators `Algebra.rightMul`,
  derivations `Algebra.IsDerivation`, inner right derivations
  `Algebra.innerRightDeriv a b = R_{(b, a)} - R_{(a, b)}`, and Bremner–Sánchez-Ortega's theorem that
  every `R_{(b, a)} - R_{(a, b)}` is a derivation (`Algebra.isDerivation_innerRightDeriv`).
- **Morphisms, equivalences, and subalgebras**: bundled `R`-linear ternary homomorphisms
  (`LeibnizTriple.Hom`), isomorphisms (`LeibnizTriple.Equiv`), and bracket-closed submodules
  (`LeibnizTriple.Subalgebra`).
- **Strictness over Lie triple systems**: explicit non-Lie separation witness
  (`Algebra.exists_not_isLieTripleSystem`) over any nontrivial commutative ring.

## Main declarations

- `LeibnizTriple.Algebra`, `LeibnizTriple.Algebra.zero`, `LeibnizTriple.Algebra.ofRightLeibniz`,
  `LeibnizTriple.Algebra.ofLie`, `LeibnizTriple.Algebra.ofLieTripleSystem`.
- `LeibnizTriple.Algebra.rightMul`, `LeibnizTriple.Algebra.IsDerivation`,
  `LeibnizTriple.Algebra.innerRightDeriv`, `LeibnizTriple.Algebra.isDerivation_innerRightDeriv`.
- `LeibnizTriple.Hom`, `LeibnizTriple.Equiv`, `LeibnizTriple.Subalgebra`.
- `LeibnizTriple.Algebra.exists_not_isLieTripleSystem`.

## References

* Xueru Wu, Yao Ma, Liangyun Chen, *Deformations of relative Rota-Baxter operators on Leibniz
  Triple Systems*, arXiv:2210.04589 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁

namespace LeibnizTriple

/-! ### Leibniz triple systems and canonical constructions -/

/-- A Leibniz triple system over a commutative ring `R` is an `R`-module `L` equipped with an
`R`-trilinear operation `triple : L →ₗ[R] L →ₗ[R] L →ₗ[R] L` satisfying the right and middle
five-variable Leibniz triple identities of Bremner and Sánchez-Ortega. -/
@[ext]
structure Algebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L] where
  /-- The `R`-trilinear ternary bracket `{a, b, c}`. -/
  triple : L →ₗ[R] L →ₗ[R] L →ₗ[R] L
  /-- Right Leibniz triple identity:
  `{a, b, {c, d, e}} = {{a, b, c}, d, e} - {{a, b, d}, c, e} - {{a, b, e}, c, d}
    + {{a, b, e}, d, c}`. -/
  triple_right : ∀ a b c d e : L,
    triple a b (triple c d e) =
      triple (triple a b c) d e - triple (triple a b d) c e -
        triple (triple a b e) c d + triple (triple a b e) d c
  /-- Middle Leibniz triple identity:
  `{a, {b, c, d}, e} = {{a, b, c}, d, e} - {{a, c, b}, d, e} - {{a, d, b}, c, e}
    + {{a, d, c}, b, e}`. -/
  triple_mid : ∀ a b c d e : L,
    triple a (triple b c d) e =
      triple (triple a b c) d e - triple (triple a c b) d e -
        triple (triple a d b) c e + triple (triple a d c) b e

namespace Algebra

section Constructions

/-- The abelian (zero-bracket) Leibniz triple system on any `R`-module `L`. -/
def zero (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L] [Module R L] : Algebra R L where
  triple := 0
  triple_right _ _ _ _ _ := by simp
  triple_mid _ _ _ _ _ := by simp

@[simp, grind =]
theorem zero_triple {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    (a b c : L) : (zero R L).triple a b c = 0 := by rfl

/-- `Algebra R L` is inhabited by the abelian Leibniz triple system `zero R L`. -/
instance instInhabited {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L] :
    Inhabited (Algebra R L) := ⟨zero R L⟩

/-- Canonical Leibniz triple system induced from any right Leibniz algebra `A` over `R` via the
iterated binary bracket `{x, y, z} = ⁅⁅x, y⁆, z⁆`. -/
def ofRightLeibniz (R : Type u) (A : Type v) [CommRing R] [RightLeibnizRing A]
    [RightLeibnizAlgebra R A] : Algebra R A where
  triple :=
    { toFun := fun a ↦
        { toFun := fun b ↦
            { toFun := fun c ↦ ⁅⁅a, b⁆, c⁆
              map_add' := fun _ _ ↦ RightLeibnizRing.lie_add _ _ _
              map_smul' := fun _ _ ↦ RightLeibnizAlgebra.lie_smul _ _ _ }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              RightLeibnizRing.lie_add, RightLeibnizRing.add_lie]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.smul_lie] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          RightLeibnizRing.add_lie]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          RightLeibnizAlgebra.smul_lie] }
  triple_right a b c d e := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := RightLeibnizRing.lie_leibniz ⁅a, b⁆ ⁅c, d⁆ e
    have h2 := RightLeibnizRing.lie_leibniz ⁅a, b⁆ c d
    have h3 := RightLeibnizRing.lie_leibniz ⁅⁅a, b⁆, e⁆ c d
    rw [h1, h2, h3, RightLeibnizRing.sub_lie]
    abel
  triple_mid a b c d e := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := RightLeibnizRing.lie_leibniz a ⁅b, c⁆ d
    have h2 := RightLeibnizRing.lie_leibniz a b c
    have h3 := RightLeibnizRing.lie_leibniz ⁅a, d⁆ b c
    rw [h1, h2, h3, RightLeibnizRing.sub_lie, RightLeibnizRing.sub_lie,
      RightLeibnizRing.sub_lie, RightLeibnizRing.sub_lie]
    abel

@[simp, grind =]
theorem ofRightLeibniz_triple {R : Type u} {A : Type v} [CommRing R]
    [RightLeibnizRing A] [RightLeibnizAlgebra R A] (a b c : A) :
    (ofRightLeibniz R A).triple a b c = ⁅⁅a, b⁆, c⁆ := by rfl

/-- Canonical Leibniz triple system induced from any Lie algebra `A` over `R` via
`{x, y, z} = ⁅⁅x, y⁆, z⁆`. -/
def ofLie (R : Type u) (A : Type v) [CommRing R] [LieRing A] [LieAlgebra R A] : Algebra R A :=
  ofRightLeibniz R A

@[simp, grind =]
theorem ofLie_triple {R : Type u} {A : Type v} [CommRing R] [LieRing A] [LieAlgebra R A]
    (a b c : A) : (ofLie R A).triple a b c = ⁅⁅a, b⁆, c⁆ := by rfl

/-- Every Lie triple system `(L, T)` (`LinearMap.IsLieTripleSystem T`) is a Leibniz triple system
with the same ternary operation `T`. -/
def ofLieTripleSystem {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    {T : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hT : LinearMap.IsLieTripleSystem T) : Algebra R L where
  triple := T
  triple_right a b c d e := by
    have hder := hT.2.2 a b c d e
    have hswap1 := hT.swap_left (T a b d) c e
    have hjac := hT.2.1 c d (T a b e)
    have hswap2 := hT.swap_left d (T a b e) c
    have h3 : T c d (T a b e) = -T (T a b e) c d + T (T a b e) d c := by
      have h0 : T c d (T a b e) - T (T a b e) d c + T (T a b e) c d = 0 := by
        rw [hswap2, sub_neg_eq_add]; exact hjac
      exact eq_of_sub_eq_zero (by rw [← h0]; abel)
    rw [hder, hswap1, h3]
    abel
  triple_mid a b c d e := by
    have h1 := hT.2.2 b c a d e
    have h2 := hT.2.2 a d b c e
    have hmid : T a (T b c d) e =
        -T (T b c a) d e - T (T a d b) c e - T b (T a d c) e := by
      rw [h2] at h1
      exact eq_of_sub_eq_zero (by
        have h0 := sub_eq_zero.mpr h1
        exact (by abel : T a (T b c d) e -
          (-T (T b c a) d e - T (T a d b) c e - T b (T a d c) e) =
          -(T b c (T a d e) - (T (T b c a) d e + T a (T b c d) e +
            (T (T a d b) c e + T b (T a d c) e + T b c (T a d e))))) ▸ neg_eq_zero.mpr h0)
    have hjac : T b c a = -T a b c + T a c b := by
      have hj := hT.2.1 a b c
      rw [hT.swap_left a c b] at hj
      exact eq_of_sub_eq_zero (by rw [← hj]; abel)
    have hswap := hT.swap_left (T a d c) b e
    rw [hmid, hjac, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.neg_apply, hswap]
    abel

@[simp, grind =]
theorem ofLieTripleSystem_triple {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L]
    [Module R L] {T : L →ₗ[R] L →ₗ[R] L →ₗ[R] L} (hT : LinearMap.IsLieTripleSystem T)
    (a b c : L) : (ofLieTripleSystem hT).triple a b c = T a b c := by rfl

end Constructions

/-! ### Right multiplications and derivations -/

section Derivations

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- Right multiplication operator `R_{(a, b)} x = {x, a, b}` on a Leibniz triple system. -/
def rightMul (𝒯 : Algebra R L) (a b : L) : L →ₗ[R] L where
  toFun x := 𝒯.triple x a b
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Definitional unfolding of `Algebra.rightMul`. -/
theorem rightMul_def (𝒯 : Algebra R L) (a b : L) :
    ⇑(𝒯.rightMul a b) = fun x ↦ 𝒯.triple x a b := by rfl

@[simp, grind =]
theorem rightMul_apply (𝒯 : Algebra R L) (a b x : L) :
    𝒯.rightMul a b x = 𝒯.triple x a b := by rfl

/-- An `R`-linear endomorphism `D : L →ₗ[R] L` is a derivation of `𝒯` if
`D {x, y, z} = {D x, y, z} + {x, D y, z} + {x, y, D z}` for all `x, y, z ∈ L`. -/
def IsDerivation (𝒯 : Algebra R L) (D : L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    D (𝒯.triple x y z) = 𝒯.triple (D x) y z + 𝒯.triple x (D y) z + 𝒯.triple x y (D z)

/-- Definitional unfolding of `Algebra.IsDerivation`. -/
theorem isDerivation_def (𝒯 : Algebra R L) (D : L →ₗ[R] L) :
    𝒯.IsDerivation D =
      ∀ x y z : L,
        D (𝒯.triple x y z) = 𝒯.triple (D x) y z + 𝒯.triple x (D y) z + 𝒯.triple x y (D z) := by
  rfl

@[simp, grind =]
theorem isDerivation_iff (𝒯 : Algebra R L) (D : L →ₗ[R] L) :
    𝒯.IsDerivation D ↔
      ∀ x y z : L,
        D (𝒯.triple x y z) = 𝒯.triple (D x) y z + 𝒯.triple x (D y) z + 𝒯.triple x y (D z) := by
  rfl

/-- The zero endomorphism is a derivation of any Leibniz triple system. -/
theorem isDerivation_zero (𝒯 : Algebra R L) : 𝒯.IsDerivation 0 := fun _ _ _ ↦ by simp

/-- Derivations of `𝒯` are closed under addition. -/
theorem IsDerivation.add {𝒯 : Algebra R L} {D₁ D₂ : L →ₗ[R] L}
    (h₁ : 𝒯.IsDerivation D₁) (h₂ : 𝒯.IsDerivation D₂) : 𝒯.IsDerivation (D₁ + D₂) := fun x y z ↦ by
  simp only [LinearMap.add_apply, h₁ x y z, h₂ x y z, map_add]
  abel

/-- Derivations of `𝒯` are closed under subtraction. -/
theorem IsDerivation.sub {𝒯 : Algebra R L} {D₁ D₂ : L →ₗ[R] L}
    (h₁ : 𝒯.IsDerivation D₁) (h₂ : 𝒯.IsDerivation D₂) : 𝒯.IsDerivation (D₁ - D₂) := fun x y z ↦ by
  simp only [LinearMap.sub_apply, h₁ x y z, h₂ x y z, map_sub]
  abel

/-- Derivations of `𝒯` are closed under `R`-scalar multiplication. -/
theorem IsDerivation.smul {𝒯 : Algebra R L} {D : L →ₗ[R] L} (c : R) (h : 𝒯.IsDerivation D) :
    𝒯.IsDerivation (c • D) := fun x y z ↦ by
  simp only [LinearMap.smul_apply, h x y z, map_smul, smul_add]

/-- The inner right derivation operator `R_{(b, a)} - R_{(a, b)} : x ↦ {x, b, a} - {x, a, b}`. -/
def innerRightDeriv (𝒯 : Algebra R L) (a b : L) : L →ₗ[R] L :=
  𝒯.rightMul b a - 𝒯.rightMul a b

/-- Definitional unfolding of `Algebra.innerRightDeriv`. -/
theorem innerRightDeriv_def (𝒯 : Algebra R L) (a b : L) :
    𝒯.innerRightDeriv a b = 𝒯.rightMul b a - 𝒯.rightMul a b := by rfl

@[simp, grind =]
theorem innerRightDeriv_apply (𝒯 : Algebra R L) (a b x : L) :
    𝒯.innerRightDeriv a b x = 𝒯.triple x b a - 𝒯.triple x a b := by rfl

@[simp]
theorem innerRightDeriv_self (𝒯 : Algebra R L) (a : L) :
    𝒯.innerRightDeriv a a = 0 := by
  ext x; simp

/-- Skew-symmetry `innerRightDeriv b a = -innerRightDeriv a b`. -/
theorem innerRightDeriv_swap (𝒯 : Algebra R L) (a b : L) :
    𝒯.innerRightDeriv b a = -𝒯.innerRightDeriv a b := by
  ext x; simp only [innerRightDeriv_apply, LinearMap.neg_apply, neg_sub]

/-- For any elements `a, b` of a Leibniz triple system `𝒯`, the operator
`R_{(b, a)} - R_{(a, b)}` is a derivation of `𝒯` (Bremner–Sánchez-Ortega, Corollary 13). -/
theorem isDerivation_innerRightDeriv (𝒯 : Algebra R L) (a b : L) :
    𝒯.IsDerivation (𝒯.innerRightDeriv a b) := by
  intro x y z
  simp only [innerRightDeriv_apply, map_sub, LinearMap.sub_apply]
  have hr1 := 𝒯.triple_right x y z b a
  have hr2 := 𝒯.triple_right x y z a b
  have hm1 := 𝒯.triple_mid x y b a z
  have hm2 := 𝒯.triple_mid x y a b z
  have hsub_r :
      𝒯.triple x y (𝒯.triple z b a) - 𝒯.triple x y (𝒯.triple z a b) =
        (𝒯.triple (𝒯.triple x y z) b a - 𝒯.triple (𝒯.triple x y z) a b) +
          (𝒯.triple (𝒯.triple x y a) b z - 𝒯.triple (𝒯.triple x y b) a z) := by
    rw [hr1, hr2]; abel
  have hsub_m :
      𝒯.triple x (𝒯.triple y b a) z - 𝒯.triple x (𝒯.triple y a b) z =
        (𝒯.triple (𝒯.triple x y b) a z - 𝒯.triple (𝒯.triple x y a) b z) -
          (𝒯.triple (𝒯.triple x b a) y z - 𝒯.triple (𝒯.triple x a b) y z) := by
    rw [hm1, hm2]; abel
  rw [hsub_m, hsub_r]
  abel

end Derivations

/-! ### Non-Lie separation witness -/

section NonLieWitness

private def nonLieTriple (R : Type u) [CommRing R] :
    (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦ (0, a.2 * b.1 * c.1)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm, mul_assoc] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_left_comm, mul_assoc] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc]

private theorem nonLieTriple_apply {R : Type u} [CommRing R] (a b c : R × R) :
    nonLieTriple R a b c = (0, a.2 * b.1 * c.1) := rfl

private def nonLieAlgebra (R : Type u) [CommRing R] : Algebra R (R × R) where
  triple := nonLieTriple R
  triple_right a b c d e := by
    ext
    · simp [nonLieTriple_apply]
    · simp only [nonLieTriple_apply, Prod.snd_sub, Prod.snd_add]; ring
  triple_mid a b c d e := by
    ext
    · simp [nonLieTriple_apply]
    · simp only [nonLieTriple_apply, Prod.snd_sub, Prod.snd_add]; ring

/-- Over any nontrivial commutative ring `R`, `R × R` carries a Leibniz triple system whose
ternary bracket is not alternating in the first two arguments and therefore fails
`LinearMap.IsLieTripleSystem`. -/
theorem exists_not_isLieTripleSystem {R : Type u} [CommRing R] [Nontrivial R] :
    ∃ 𝒯 : Algebra R (R × R), ¬ LinearMap.IsLieTripleSystem 𝒯.triple := by
  refine ⟨nonLieAlgebra R, fun h ↦ ?_⟩
  have h11 := congrArg Prod.snd (h.1 (1, 1) (1, 0))
  simp [nonLieAlgebra, nonLieTriple_apply] at h11

end NonLieWitness

end Algebra

/-! ### Bundled homomorphisms, equivalences, and subalgebras -/

/-- An `R`-linear homomorphism of Leibniz triple systems preserving the ternary bracket. -/
structure Hom {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (𝒯₁ : Algebra R L₁) (𝒯₂ : Algebra R L₂) extends L₁ →ₗ[R] L₂ where
  /-- Compatibility of the underlying `R`-linear map with ternary brackets. -/
  map_triple' : ∀ x y z : L₁, toFun (𝒯₁.triple x y z) = 𝒯₂.triple (toFun x) (toFun y) (toFun z)

namespace Hom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
  {𝒯₁ : Algebra R L₁} {𝒯₂ : Algebra R L₂} {𝒯₃ : Algebra R L₃}

attribute [coe] Hom.toLinearMap

/-- Coercion from a Leibniz triple system homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (Hom 𝒯₁ 𝒯₂) (L₁ →ₗ[R] L₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `LeibnizTriple.Hom`. -/
instance instFunLike : FunLike (Hom 𝒯₁ 𝒯₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LeibnizTriple.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom 𝒯₁ 𝒯₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : Hom 𝒯₁ 𝒯₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : Hom 𝒯₁ 𝒯₂) : ⇑(f : L₁ →ₗ[R] L₂) = f := rfl

@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (h) (x : L₁) : (⟨f, h⟩ : Hom 𝒯₁ 𝒯₂) x = f x := rfl

@[simp] theorem map_triple (f : Hom 𝒯₁ 𝒯₂) (x y z : L₁) :
    f (𝒯₁.triple x y z) = 𝒯₂.triple (f x) (f y) (f z) := f.map_triple' x y z

@[ext] theorem ext {f g : Hom 𝒯₁ 𝒯₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Zero homomorphism between Leibniz triple systems. -/
instance instZero : Zero (Hom 𝒯₁ 𝒯₂) := ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- `Hom 𝒯₁ 𝒯₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (Hom 𝒯₁ 𝒯₂) := ⟨0⟩

@[simp] theorem zero_apply (x : L₁) : (0 : Hom 𝒯₁ 𝒯₂) x = 0 := by rfl

/-- Identity homomorphism of a Leibniz triple system. -/
def id (𝒯 : Algebra R L₁) : Hom 𝒯 𝒯 := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

@[simp] theorem id_apply (x : L₁) : id 𝒯₁ x = x := by rfl

/-- Composition of Leibniz triple system homomorphisms. -/
def comp (f : Hom 𝒯₂ 𝒯₃) (g : Hom 𝒯₁ 𝒯₂) : Hom 𝒯₁ 𝒯₃ :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ _ ↦ by simp⟩

@[simp] theorem comp_apply (f : Hom 𝒯₂ 𝒯₃) (g : Hom 𝒯₁ 𝒯₂) (x : L₁) : f.comp g x = f (g x) := by
  rfl

@[simp] theorem comp_id (f : Hom 𝒯₁ 𝒯₂) : f.comp (id 𝒯₁) = f := by rfl

@[simp] theorem id_comp (f : Hom 𝒯₁ 𝒯₂) : (id 𝒯₂).comp f = f := by rfl

end Hom

/-- An `R`-linear equivalence of Leibniz triple systems preserving the ternary bracket. -/
structure Equiv {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (𝒯₁ : Algebra R L₁) (𝒯₂ : Algebra R L₂) extends L₁ ≃ₗ[R] L₂ where
  /-- Compatibility of the underlying `R`-linear equivalence with ternary brackets. -/
  map_triple' : ∀ x y z : L₁, toFun (𝒯₁.triple x y z) = 𝒯₂.triple (toFun x) (toFun y) (toFun z)

namespace Equiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
  {𝒯₁ : Algebra R L₁} {𝒯₂ : Algebra R L₂} {𝒯₃ : Algebra R L₃}

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a Leibniz triple equivalence to its underlying `R`-linear equivalence. -/
instance instCoeToLinearEquiv : CoeOut (Equiv 𝒯₁ 𝒯₂) (L₁ ≃ₗ[R] L₂) := ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LeibnizTriple.Equiv`. -/
instance instEquivLike : EquivLike (Equiv 𝒯₁ 𝒯₂) L₁ L₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h1 _ := by cases f; cases g; congr; exact LinearEquiv.ext (congrFun h1)

/-- `LinearEquivClass` instance on `LeibnizTriple.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv 𝒯₁ 𝒯₂) R L₁ L₂ where
  map_add f x y := f.toLinearEquiv.map_add x y
  map_smulₛₗ f r x := f.toLinearEquiv.map_smul r x

theorem toFun_eq_coe (e : Equiv 𝒯₁ 𝒯₂) : e.toFun = ⇑e := by rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv 𝒯₁ 𝒯₂) : ⇑(e : L₁ ≃ₗ[R] L₂) = e := by rfl

@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (h) (x : L₁) : (⟨e, h⟩ : Equiv 𝒯₁ 𝒯₂) x = e x := by
  rfl

@[simp] theorem map_triple (e : Equiv 𝒯₁ 𝒯₂) (x y z : L₁) :
    e (𝒯₁.triple x y z) = 𝒯₂.triple (e x) (e y) (e z) := e.map_triple' x y z

@[ext] theorem ext {e₁ e₂ : Equiv 𝒯₁ 𝒯₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying homomorphism of a Leibniz triple equivalence. -/
def toHom (e : Equiv 𝒯₁ 𝒯₂) : Hom 𝒯₁ 𝒯₂ := ⟨e.toLinearEquiv.toLinearMap, e.map_triple'⟩

@[simp] theorem toHom_apply (e : Equiv 𝒯₁ 𝒯₂) (x : L₁) : e.toHom x = e x := by rfl

/-- Identity equivalence of a Leibniz triple system. -/
def refl (𝒯 : Algebra R L₁) : Equiv 𝒯 𝒯 := ⟨LinearEquiv.refl R L₁, fun _ _ _ ↦ rfl⟩

/-- `Equiv 𝒯₁ 𝒯₁` is inhabited by `refl 𝒯₁`. -/
instance instInhabited : Inhabited (Equiv 𝒯₁ 𝒯₁) := ⟨refl 𝒯₁⟩

@[simp] theorem refl_apply (x : L₁) : refl 𝒯₁ x = x := by rfl

/-- Inverse of a Leibniz triple equivalence. -/
@[symm] def symm (e : Equiv 𝒯₁ 𝒯₂) : Equiv 𝒯₂ 𝒯₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_triple' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e.toLinearEquiv (e.toLinearEquiv.symm (𝒯₂.triple x y z)) =
      e (𝒯₁.triple (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y) (e.toLinearEquiv.symm z))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_triple, hx, hy, hz]

@[simp] theorem apply_symm_apply (e : Equiv 𝒯₁ 𝒯₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_apply_apply (e : Equiv 𝒯₁ 𝒯₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Composition of Leibniz triple equivalences. -/
@[trans] def trans (e₁ : Equiv 𝒯₁ 𝒯₂) (e₂ : Equiv 𝒯₂ 𝒯₃) : Equiv 𝒯₁ 𝒯₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : Equiv 𝒯₁ 𝒯₂) (e₂ : Equiv 𝒯₂ 𝒯₃) (x : L₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- Promotes a bijective Leibniz triple homomorphism to a `LeibnizTriple.Equiv`. -/
noncomputable def ofBijective (f : Hom 𝒯₁ 𝒯₂) (hf : Function.Bijective f) : Equiv 𝒯₁ 𝒯₂ :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_triple'⟩

@[simp] theorem ofBijective_apply (f : Hom 𝒯₁ 𝒯₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := by rfl

end Equiv

/-- A subalgebra (subsystem) of a Leibniz triple system `𝒯` is an `R`-submodule closed under the
ternary bracket. -/
structure Subalgebra {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
    (𝒯 : Algebra R L) extends Submodule R L where
  /-- Closure of the carrier under the ternary bracket of `𝒯`. -/
  triple_mem' : ∀ ⦃x y z : L⦄, x ∈ carrier → y ∈ carrier → z ∈ carrier → 𝒯.triple x y z ∈ carrier

namespace Subalgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L] {𝒯 : Algebra R L}

/-- `SetLike` instance on `LeibnizTriple.Subalgebra`. -/
instance instSetLike : SetLike (Subalgebra 𝒯) L where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

@[ext] theorem ext {S T : Subalgebra 𝒯} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- Closure of `S : Subalgebra 𝒯` under the ternary bracket. -/
theorem triple_mem (S : Subalgebra 𝒯) {x y z : L} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    𝒯.triple x y z ∈ S :=
  S.triple_mem' hx hy hz

/-- Predicate asserting that an `R`-submodule `S : Submodule R L` is closed under `𝒯.triple`. -/
def IsClosed (𝒯 : Algebra R L) (S : Submodule R L) : Prop :=
  ∀ ⦃x y z : L⦄, x ∈ S → y ∈ S → z ∈ S → 𝒯.triple x y z ∈ S

/-- Definitional unfolding of `Subalgebra.IsClosed`. -/
theorem isClosed_def (𝒯 : Algebra R L) (S : Submodule R L) :
    IsClosed 𝒯 S = ∀ ⦃x y z : L⦄, x ∈ S → y ∈ S → z ∈ S → 𝒯.triple x y z ∈ S := by rfl

@[simp, grind =]
theorem isClosed_iff (𝒯 : Algebra R L) (S : Submodule R L) :
    IsClosed 𝒯 S ↔ ∀ ⦃x y z : L⦄, x ∈ S → y ∈ S → z ∈ S → 𝒯.triple x y z ∈ S := by rfl

/-- Promote a bracket-closed `R`-submodule to a `LeibnizTriple.Subalgebra`. -/
def ofSubmodule (S : Submodule R L) (hS : IsClosed 𝒯 S) : Subalgebra 𝒯 := ⟨S, hS⟩

@[simp] theorem mem_ofSubmodule {S : Submodule R L} {hS : IsClosed 𝒯 S} {x : L} :
    x ∈ ofSubmodule S hS ↔ x ∈ S := by rfl

end Subalgebra

end LeibnizTriple
