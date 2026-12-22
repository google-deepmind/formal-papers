module

public import PaperLib.RepresentationTheory.BurnsideRing.GreenBisetFunctor
public import Mathlib.Algebra.Algebra.Hom

/-!
# Romero's Green Biset Functors and Equivalence with Bouc's Formulation

This module formalizes Romero's internal characterization of Green biset functors
(`RomeroGreenBisetFunctor`) via compatible $R$-algebra structures, multiplicativity along
`rightHomBiset`, and Frobenius reciprocity along `leftHomBiset`, establishes the bidirectional
equivalence `GreenBisetFunctor.toRomero` / `RomeroGreenBisetFunctor.toGreen` proved via Bouc's
five-factor decomposition of transitive bisets, and shows that Bouc Green biset functor morphisms
induce $R$-algebra homomorphisms on internal rings (`GreenBisetFunctor.Hom.toAlgHom`).

## Main declarations

- `BurnsideRing.RomeroGreenBisetFunctor`: Romero's internal ring-and-Frobenius formulation of a
  Green biset functor over $R$.
- `BurnsideRing.DRomeroGreenBisetFunctor`, `BurnsideRing.RomeroGreenBisetFunctor.restrict`,
  `BurnsideRing.DRomeroGreenBisetFunctor.ofTop`: $\mathcal{D}$-replete Romero Green biset
  functors over a replete group class $\mathcal{D}$ and restriction/top specialization.
- `BurnsideRing.GreenBisetFunctor.toRomeroRing`,
  `BurnsideRing.GreenBisetFunctor.toRomeroAlgebra`, `BurnsideRing.GreenBisetFunctor.toRomero`:
  conversion from Bouc's `GreenBisetFunctor` to `RomeroGreenBisetFunctor`.
- `BurnsideRing.DGreenBisetFunctor.toRomeroRing`,
  `BurnsideRing.DGreenBisetFunctor.toRomeroAlgebra`, `BurnsideRing.DGreenBisetFunctor.toRomero`:
  conversion from Bouc's `DGreenBisetFunctor` to `DRomeroGreenBisetFunctor`.
- `BurnsideRing.GreenBisetFunctor.Hom.map_mul_ring`,
  `BurnsideRing.GreenBisetFunctor.Hom.map_one_ring`,
  `BurnsideRing.GreenBisetFunctor.Hom.toAlgHom`, `BurnsideRing.DGreenBisetFunctor.Hom.toAlgHom`:
  ring and $R$-algebra homomorphisms induced by morphisms of Bouc Green biset functors.
- `BurnsideRing.RomeroGreenBisetFunctor.toGreenMul`,
  `BurnsideRing.RomeroGreenBisetFunctor.toGreen`, `BurnsideRing.DRomeroGreenBisetFunctor.toGreen`,
  `BurnsideRing.toRomero_toGreen_mul`, `BurnsideRing.toRomero_toGreen_one`,
  `BurnsideRing.toGreen_toRomero_mul`, `BurnsideRing.toGreen_toRomero_one`,
  `BurnsideRing.dToRomero_toGreen_mul`, `BurnsideRing.dToRomero_toGreen_one`,
  `BurnsideRing.dToGreen_toRomero_mul`, `BurnsideRing.dToGreen_toRomero_one`: conversion from
  Romero's formulation to Bouc's formulation and round-trip coherence.

## References

* Ibrahima Tounkara, *Simplicial Burnside ring*, arXiv:2109.12620 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open CategoryTheory
open scoped Pointwise

universe v u w

namespace BurnsideRing

section RomeroGreenBisetFunctors

/-- Romero's internal characterization of a Green biset functor over $R$: a biset functor $A$
whose evaluations $A(G)$ carry compatible $R$-algebra structures such that each
`rightHomBiset α` acts by $R$-algebra homomorphisms and `leftHomBiset α` satisfies left and right
Frobenius reciprocity. -/
structure RomeroGreenBisetFunctor (R : Type v) [CommRing R] extends
    BisetFunctor.{v, u, w} R where
  /-- Ring structure on each evaluation $A(G)$. -/
  [ring : ∀ (G : Type u) [Group G] [Finite G], Ring (obj G)]
  /-- $R$-algebra structure on each evaluation $A(G)$. -/
  [algebra : ∀ (G : Type u) [Group G] [Finite G], Algebra R (obj G)]
  /-- Coherence between `ring`'s underlying `AddCommGroup` and `BisetFunctor.addCommGroup`. -/
  ring_toAddCommGroup :
    ∀ (G : Type u) [Group G] [Finite G], (ring G).toAddCommGroup = addCommGroup G
  /-- Coherence between `algebra`'s scalar action and `BisetFunctor.module`. -/
  algebra_toSMul :
    ∀ (G : Type u) [Group G] [Finite G], (algebra G).toSMul = (module G).toSMul
  /-- `map (rightHomBiset α)` preserves multiplication. -/
  map_rightHomBiset_mul {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (x y : obj G) :
    map (rightHomBiset α) (x * y) = map (rightHomBiset α) x * map (rightHomBiset α) y
  /-- `map (rightHomBiset α)` preserves the multiplicative identity $1$. -/
  map_rightHomBiset_one {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) : map (rightHomBiset α) 1 = 1
  /-- Left Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α`. -/
  left_frobenius {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (a : obj K) (b : obj G) :
    map (leftHomBiset α) a * b = map (leftHomBiset α) (a * map (rightHomBiset α) b)
  /-- Right Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α`. -/
  right_frobenius {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (a : obj K) (b : obj G) :
    b * map (leftHomBiset α) a = map (leftHomBiset α) (map (rightHomBiset α) b * a)

namespace RomeroGreenBisetFunctor

variable {R : Type v} [CommRing R]

/-- Multiplicative monoid instance on `B.obj G` induced from `B.ring G` without creating an
`AddCommGroup` or `Module` diamond with `BisetFunctor`. -/
instance instMonoid (B : RomeroGreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] : Monoid (B.obj G) := (B.ring G).toMonoid

private lemma ring_add_eq (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x y : B.obj G) :
    @HAdd.hAdd _ _ _ (@instHAdd _ (B.ring G).toAddCommGroup.toAdd) x y = x + y :=
  congrArg (fun inst : AddCommGroup (B.obj G) ↦
    @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd) x y) (B.ring_toAddCommGroup G)

private lemma ring_zero_eq (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] :
    @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (B.ring G).toAddCommGroup.toZero) = (0 : B.obj G) :=
  congrArg (fun inst : AddCommGroup (B.obj G) ↦
    @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ inst.toZero)) (B.ring_toAddCommGroup G)

private lemma algebra_smul_eq (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (r : R) (x : B.obj G) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (B.algebra G).toSMul) r x = r • x :=
  congrArg (fun inst : SMul R (B.obj G) ↦
    @HSMul.hSMul _ _ _ (@instHSMul _ _ inst) r x) (B.algebra_toSMul G)

/-- Left distributivity in `B.obj G` using `BisetFunctor`'s addition. -/
theorem mul_add (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (a b c : B.obj G) : a * (b + c) = a * b + a * c := by
  rw [← B.ring_add_eq b c, ← B.ring_add_eq (a * b) (a * c)]
  exact @(B.ring G).left_distrib a b c

/-- Right distributivity in `B.obj G` using `BisetFunctor`'s addition. -/
theorem add_mul (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (a b c : B.obj G) : (a + b) * c = a * c + b * c := by
  rw [← B.ring_add_eq a b, ← B.ring_add_eq (a * c) (b * c)]
  exact @(B.ring G).right_distrib a b c

/-- Left zero annihilation in `B.obj G` using `BisetFunctor`'s zero. -/
theorem zero_mul (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (a : B.obj G) : 0 * a = 0 := by
  rw [← B.ring_zero_eq (G := G)]; exact @(B.ring G).zero_mul a

/-- Right zero annihilation in `B.obj G` using `BisetFunctor`'s zero. -/
theorem mul_zero (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (a : B.obj G) : a * 0 = 0 := by
  rw [← B.ring_zero_eq (G := G)]; exact @(B.ring G).mul_zero a

/-- Compatibility of left `BisetFunctor.module` scalar multiplication with multiplication. -/
theorem smul_mul_assoc (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (r : R) (a b : B.obj G) : (r • a) * b = r • (a * b) := by
  rw [← B.algebra_smul_eq r a, ← B.algebra_smul_eq r (a * b)]
  let _ : Ring (B.obj G) := B.ring G; let _ : Algebra R (B.obj G) := B.algebra G
  exact Algebra.smul_mul_assoc r a b

/-- Compatibility of right `BisetFunctor.module` scalar multiplication with multiplication. -/
theorem mul_smul_comm (B : RomeroGreenBisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (r : R) (a b : B.obj G) : a * (r • b) = r • (a * b) := by
  rw [← B.algebra_smul_eq r b, ← B.algebra_smul_eq r (a * b)]
  let _ : Ring (B.obj G) := B.ring G; let _ : Algebra R (B.obj G) := B.algebra G
  exact Algebra.mul_smul_comm r a b

end RomeroGreenBisetFunctor

end RomeroGreenBisetFunctors

section Equivalence

variable {R : Type v} [CommRing R]

private lemma toRomero_mul_assoc_raw (A : GreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x y z : A.obj G) :
    A.map (rightHomBiset (diagHom G)) (A.mul (A.map (rightHomBiset (diagHom G)) (A.mul x y)) z) =
      A.map (rightHomBiset (diagHom G))
        (A.mul x (A.map (rightHomBiset (diagHom G)) (A.mul y z))) := by
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply z]
  rw [← A.map_cross_mul (rightHomBiset (diagHom G)) BisetGroup.id (A.mul x y) z,
    ← rightHomBiset_id (G := G), cross_rightHomBiset, ← A.map_comp_apply, comp_rightHomBiset]
  conv_rhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply x]
  rw [← A.map_cross_mul BisetGroup.id (rightHomBiset (diagHom G)) x (A.mul y z),
    ← rightHomBiset_id (G := G), cross_rightHomBiset, ← A.map_comp_apply, comp_rightHomBiset,
    A.mul_assoc x y z, ← A.map_comp_apply, isoBiset_eq_rightHomBiset_symm,
    MulEquiv.symm_symm, comp_rightHomBiset]
  congr 3; ext g <;> simp

private lemma toRomero_one_mul_raw (A : GreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x : A.obj G) :
    A.map (rightHomBiset (diagHom G))
        (A.mul (A.map (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one) x) = x := by
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply x]
  rw [← A.map_cross_mul _ BisetGroup.id A.one x, ← rightHomBiset_id (G := G),
    cross_rightHomBiset, ← A.map_comp_apply, comp_rightHomBiset]
  conv_rhs => rw [← A.one_mul x]
  rw [isoBiset_eq_rightHomBiset_symm]
  congr 3; ext g; simp

private lemma toRomero_mul_one_raw (A : GreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x : A.obj G) :
    A.map (rightHomBiset (diagHom G))
        (A.mul x (A.map (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one)) = x := by
  conv_lhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply x]
  rw [← A.map_cross_mul BisetGroup.id _ x A.one, ← rightHomBiset_id (G := G),
    cross_rightHomBiset, ← A.map_comp_apply, comp_rightHomBiset]
  conv_rhs => rw [← A.mul_one x]
  rw [isoBiset_eq_rightHomBiset_symm]
  congr 3; ext g; simp

/-- Ring structure on `A.obj G` induced by a Bouc `GreenBisetFunctor`. -/
@[instance_reducible]
noncomputable def GreenBisetFunctor.toRomeroRing (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] : Ring (A.obj G) :=
  { (A.addCommGroup G) with
    mul := fun x y ↦ A.map (rightHomBiset (diagHom G)) (A.mul x y)
    one := A.map (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one
    mul_assoc := toRomero_mul_assoc_raw A
    one_mul := toRomero_one_mul_raw A
    mul_one := toRomero_mul_one_raw A
    left_distrib := fun x y z ↦ by
      change A.map _ (A.mul x (y + z)) = A.map _ (A.mul x y) + A.map _ (A.mul x z)
      rw [map_add, map_add]
    right_distrib := fun x y z ↦ by
      change A.map _ (A.mul (x + y) z) = A.map _ (A.mul x z) + A.map _ (A.mul y z)
      rw [map_add, LinearMap.add_apply, map_add]
    zero_mul := fun x ↦ by
      change A.map _ (A.mul 0 x) = 0; rw [map_zero, LinearMap.zero_apply, map_zero]
    mul_zero := fun x ↦ by
      change A.map _ (A.mul x 0) = 0; rw [map_zero, map_zero] }

/-- $R$-algebra structure on `A.obj G` induced by a Bouc `GreenBisetFunctor`. -/
@[instance_reducible]
noncomputable def GreenBisetFunctor.toRomeroAlgebra (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    @Algebra R (A.obj G) _ (A.toRomeroRing G).toSemiring :=
  let _ : Ring (A.obj G) := A.toRomeroRing G
  Algebra.ofModule
    (fun r x y ↦ by
      change A.map _ (A.mul (r • x) y) = r • A.map _ (A.mul x y)
      rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun r x y ↦ by
      change A.map _ (A.mul x (r • y)) = r • A.map _ (A.mul x y)
      rw [map_smul, map_smul])

/-- Coherence of `toRomeroRing`'s `AddCommGroup` with `A.addCommGroup`. -/
lemma GreenBisetFunctor.toRomeroRing_toAddCommGroup (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    (A.toRomeroRing G).toAddCommGroup = A.addCommGroup G := by rfl

/-- Coherence of `toRomeroAlgebra`'s `SMul` with `A.module`. -/
lemma GreenBisetFunctor.toRomeroAlgebra_toSMul (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    (A.toRomeroAlgebra G).toSMul = (A.module G).toSMul := by rfl

private lemma toRomeroRing_mul_def (A : GreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x y : A.obj G) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G).toMul) x y =
      A.map (rightHomBiset (diagHom G)) (A.mul x y) := by rfl

private lemma toRomeroRing_one_def (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    @OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G).toOne) =
      A.map (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one := by rfl

/-- Restriction along `rightHomBiset α` preserves the `toRomeroRing` multiplication. -/
theorem GreenBisetFunctor.toRomero_map_rightHomBiset_mul (A : GreenBisetFunctor.{v, u, w} R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (x y : A.obj G) :
    A.map (rightHomBiset α) (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G).toMul) x y) =
      @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K).toMul)
        (A.map (rightHomBiset α) x) (A.map (rightHomBiset α) y) := by
  rw [toRomeroRing_mul_def, toRomeroRing_mul_def, ← A.map_comp_apply, comp_rightHomBiset,
    ← A.map_cross_mul, ← A.map_comp_apply, cross_rightHomBiset, comp_rightHomBiset]
  congr 3; ext k <;> simp

/-- Restriction along `rightHomBiset α` preserves the `toRomeroRing` multiplicative identity. -/
theorem GreenBisetFunctor.toRomero_map_rightHomBiset_one (A : GreenBisetFunctor.{v, u, w} R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G] (α : K →* G) :
    A.map (rightHomBiset α) (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G).toOne)) =
      @OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing K).toOne) := by
  rw [toRomeroRing_one_def, toRomeroRing_one_def, ← A.map_comp_apply, comp_rightHomBiset]
  congr 2

/-- Left Frobenius reciprocity for `A.toRomeroRing`. -/
theorem GreenBisetFunctor.toRomero_left_frobenius (A : GreenBisetFunctor.{v, u, w} R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (a : A.obj K) (b : A.obj G) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G).toMul) (A.map (leftHomBiset α) a) b =
      A.map (leftHomBiset α) (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K).toMul) a
        (A.map (rightHomBiset α) b)) := by
  rw [toRomeroRing_mul_def, toRomeroRing_mul_def]
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply b]
  conv_rhs => arg 2; arg 2; arg 1; arg 2; rw [← A.map_id_apply a]
  rw [← A.map_cross_mul (leftHomBiset α) BisetGroup.id a b,
    ← A.map_cross_mul BisetGroup.id (rightHomBiset α) a b,
    ← A.map_comp_apply, ← A.map_comp_apply, ← A.map_comp_apply,
    comp_rightHomBiset_diag_cross_leftHomBiset_id α, BisetGroup.comp_assoc]

/-- Right Frobenius reciprocity for `A.toRomeroRing`. -/
theorem GreenBisetFunctor.toRomero_right_frobenius (A : GreenBisetFunctor.{v, u, w} R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (α : K →* G) (a : A.obj K) (b : A.obj G) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G).toMul) b (A.map (leftHomBiset α) a) =
      A.map (leftHomBiset α) (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K).toMul)
        (A.map (rightHomBiset α) b) a) := by
  rw [toRomeroRing_mul_def, toRomeroRing_mul_def]
  conv_lhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply b]
  conv_rhs => arg 2; arg 2; arg 2; rw [← A.map_id_apply a]
  rw [← A.map_cross_mul BisetGroup.id (leftHomBiset α) b a,
    ← A.map_cross_mul (rightHomBiset α) BisetGroup.id b a,
    ← A.map_comp_apply, ← A.map_comp_apply, ← A.map_comp_apply,
    comp_rightHomBiset_diag_cross_id_leftHomBiset α, BisetGroup.comp_assoc]

/-- Convert Bouc's `GreenBisetFunctor` into Romero's `RomeroGreenBisetFunctor`. -/
@[expose] noncomputable def GreenBisetFunctor.toRomero (A : GreenBisetFunctor.{v, u, w} R) :
    RomeroGreenBisetFunctor.{v, u, w} R where
  toBisetFunctor := A.toBisetFunctor
  ring G := A.toRomeroRing G
  algebra G := A.toRomeroAlgebra G
  ring_toAddCommGroup G := A.toRomeroRing_toAddCommGroup G
  algebra_toSMul G := A.toRomeroAlgebra_toSMul G
  map_rightHomBiset_mul α x y := A.toRomero_map_rightHomBiset_mul α x y
  map_rightHomBiset_one α := A.toRomero_map_rightHomBiset_one α
  left_frobenius α a b := A.toRomero_left_frobenius α a b
  right_frobenius α a b := A.toRomero_right_frobenius α a b

/-- Internal ring multiplication in `A.toRomero.obj G` evaluates as
$A(\mathrm{rightHomBiset}(\Delta_G))(A.\mathrm{mul}\,x\,y)$. -/
theorem toRomero_mul_eq (A : GreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x y : A.toRomero.obj G) :
    x * y = A.map (rightHomBiset (diagHom G)) (A.mul x y) := by rfl

/-- Internal ring identity in `A.toRomero.obj G` evaluates as
$A(\mathrm{rightHomBiset}(1))(A.\mathrm{one})$. -/
theorem toRomero_one_eq (A : GreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    (1 : A.toRomero.obj G) = A.map (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one := by rfl

/-- Any morphism `η : GreenBisetFunctor.Hom A B` preserves the Romero ring multiplication. -/
theorem GreenBisetFunctor.Hom.map_mul_ring {A B : GreenBisetFunctor.{v, u, w} R}
    (η : GreenBisetFunctor.Hom A B) {G : Type u} [Group G] [Finite G]
    (x y : A.obj G) :
    let _ := (A.toRomeroRing G).toMul
    let _ := (B.toRomeroRing G).toMul
    η.app G (x * y) = η.app G x * η.app G y := by
  change η.app G (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G).toMul) x y) =
    @HMul.hMul _ _ _ (@instHMul _ (B.toRomeroRing G).toMul) (η.app G x) (η.app G y)
  rw [toRomeroRing_mul_def, toRomeroRing_mul_def]
  have hnat := DFunLike.congr_fun (η.naturality (rightHomBiset (diagHom G))) (A.mul x y)
  simpa [η.map_mul] using hnat

/-- Any morphism `η : GreenBisetFunctor.Hom A B` preserves the Romero ring identity. -/
theorem GreenBisetFunctor.Hom.map_one_ring {A B : GreenBisetFunctor.{v, u, w} R}
    (η : GreenBisetFunctor.Hom A B) (G : Type u) [Group G] [Finite G] :
    let _ := (A.toRomeroRing G).toOne
    let _ := (B.toRomeroRing G).toOne
    η.app G 1 = 1 := by
  change η.app G (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G).toOne)) =
    @OfNat.ofNat _ 1 (@One.toOfNat1 _ (B.toRomeroRing G).toOne)
  rw [toRomeroRing_one_def, toRomeroRing_one_def]
  have hnat := DFunLike.congr_fun
    (η.naturality (rightHomBiset (1 : G →* PUnit.{u + 1}))) A.one
  simpa [η.map_one] using hnat

/-- Bundled $R$-algebra homomorphism `A.obj G →ₐ[R] B.obj G` induced by a morphism
`η : GreenBisetFunctor.Hom A B` for the induced `toRomeroRing` and `toRomeroAlgebra`. -/
noncomputable def GreenBisetFunctor.Hom.toAlgHom {A B : GreenBisetFunctor.{v, u, w} R}
    (η : GreenBisetFunctor.Hom A B) (G : Type u) [Group G] [Finite G] :
    let _ := A.toRomeroRing G
    let _ := A.toRomeroAlgebra G
    let _ := B.toRomeroRing G
    let _ := B.toRomeroAlgebra G
    A.obj G →ₐ[R] B.obj G :=
  let _ := A.toRomeroRing G
  let _ := A.toRomeroAlgebra G
  let _ := B.toRomeroRing G
  let _ := B.toRomeroAlgebra G
  { toFun := η.app G
    map_one' := η.map_one_ring G
    map_mul' := fun x y ↦ η.map_mul_ring x y
    map_zero' := map_zero (η.app G)
    map_add' := map_add (η.app G)
    commutes' := fun r ↦ by
      have hm1 : @algebraMap R (A.obj G) _ (A.toRomeroRing G).toSemiring
          (A.toRomeroAlgebra G) r = r • @OfNat.ofNat (A.obj G) 1
            (@One.toOfNat1 _ (A.toRomeroRing G).toOne) := by
        rw [Algebra.algebraMap_eq_smul_one]
      have hm2 : @algebraMap R (B.obj G) _ (B.toRomeroRing G).toSemiring
          (B.toRomeroAlgebra G) r = r • @OfNat.ofNat (B.obj G) 1
            (@One.toOfNat1 _ (B.toRomeroRing G).toOne) := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [hm1, hm2, map_smul, η.map_one_ring G] }

/-- Evaluation of `GreenBisetFunctor.Hom.toAlgHom` agrees with `η.app G`. -/
@[simp, grind =] lemma GreenBisetFunctor.Hom.toAlgHom_apply {A B : GreenBisetFunctor.{v, u, w} R}
    (η : GreenBisetFunctor.Hom A B) (G : Type u) [Group G] [Finite G] (x : A.obj G) :
    η.toAlgHom G x = η.app G x := by rfl

/-- External product $A(G) \to_R A(H) \to_R A(G \times H)$ induced by a
`RomeroGreenBisetFunctor`. -/
noncomputable def RomeroGreenBisetFunctor.toGreenMul (B : RomeroGreenBisetFunctor.{v, u, w} R)
    (G H : Type u) [Group G] [Finite G] [Group H] [Finite H] :
    B.obj G →ₗ[R] B.obj H →ₗ[R] B.obj (G × H) where
  toFun a :=
    { toFun := fun b ↦
        B.map (rightHomBiset (MonoidHom.fst G H)) a *
          B.map (rightHomBiset (MonoidHom.snd G H)) b
      map_add' := fun _ _ ↦ by rw [map_add, B.mul_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, B.mul_smul_comm]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    change B.map _ (_ + _) * _ = _; rw [map_add, B.add_mul]; rfl
  map_smul' r a := LinearMap.ext fun b ↦ by
    change B.map (rightHomBiset (MonoidHom.fst G H)) (r • a) *
        B.map (rightHomBiset (MonoidHom.snd G H)) b =
      r • (B.map (rightHomBiset (MonoidHom.fst G H)) a *
        B.map (rightHomBiset (MonoidHom.snd G H)) b)
    rw [map_smul, B.smul_mul_assoc]

private lemma toGreenMul_apply (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (a : B.obj G) (b : B.obj H) :
    B.toGreenMul G H a b =
      B.map (rightHomBiset (MonoidHom.fst G H)) a *
        B.map (rightHomBiset (MonoidHom.snd G H)) b := by rfl

/-- Associativity of `RomeroGreenBisetFunctor.toGreenMul`. -/
theorem RomeroGreenBisetFunctor.toGreen_mul_assoc (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (a : B.obj G) (b : B.obj H) (c : B.obj K) :
    B.toGreenMul (G × H) K (B.toGreenMul G H a b) c =
      B.map (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
        (B.toGreenMul G (H × K) a (B.toGreenMul H K b c)) := by
  simp only [toGreenMul_apply, isoBiset_eq_rightHomBiset_symm, MulEquiv.symm_symm,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, comp_rightHomBiset, mul_assoc]
  rfl

/-- Left unit law for `RomeroGreenBisetFunctor.toGreenMul`. -/
theorem RomeroGreenBisetFunctor.toGreen_one_mul (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (a : B.obj G) :
    B.map (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
      (B.toGreenMul PUnit.{u + 1} G 1 a) = a := by
  rw [toGreenMul_apply, B.map_rightHomBiset_one, one_mul, isoBiset_eq_rightHomBiset_symm,
    ← B.map_comp_apply, comp_rightHomBiset]
  have hid : (MonoidHom.snd PUnit.{u + 1} G).comp
      (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})).symm.toMonoidHom = MonoidHom.id G := by
    ext g; rfl
  rw [hid, rightHomBiset_id, B.map_id_apply]

/-- Right unit law for `RomeroGreenBisetFunctor.toGreenMul`. -/
theorem RomeroGreenBisetFunctor.toGreen_mul_one (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (a : B.obj G) :
    B.map (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
      (B.toGreenMul G PUnit.{u + 1} a 1) = a := by
  rw [toGreenMul_apply, B.map_rightHomBiset_one, mul_one, isoBiset_eq_rightHomBiset_symm,
    ← B.map_comp_apply, comp_rightHomBiset]
  have hid : (MonoidHom.fst G PUnit.{u + 1}).comp
      (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})).symm.toMonoidHom = MonoidHom.id G := by
    ext g; rfl
  rw [hid, rightHomBiset_id, B.map_id_apply]

private lemma toGreen_map_cross_rightHom_id (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G' G H : Type u} [Group G'] [Finite G'] [Group G] [Finite G] [Group H] [Finite H]
    (α : G' →* G) (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (rightHomBiset α) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul G H a b) =
      B.toGreenMul G' H (B.map (rightHomBiset α) a) b := by
  rw [toGreenMul_apply, toGreenMul_apply, ← rightHomBiset_id (G := H), cross_rightHomBiset,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply, comp_rightHomBiset,
    comp_rightHomBiset, ← B.map_comp_apply, comp_rightHomBiset]
  rfl

private lemma toGreen_map_cross_leftHom_id (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G G' H : Type u} [Group G] [Finite G] [Group G'] [Finite G'] [Group H] [Finite H]
    (α : G →* G') (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (leftHomBiset α) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul G H a b) =
      B.toGreenMul G' H (B.map (leftHomBiset α) a) b := by
  rw [toGreenMul_apply, toGreenMul_apply, ← leftHomBiset_id (G := H), cross_leftHomBiset]
  have hsnd : B.map (rightHomBiset (MonoidHom.snd G H)) b =
      B.map (rightHomBiset (α.prodMap (MonoidHom.id H)))
        (B.map (rightHomBiset (MonoidHom.snd G' H)) b) := by
    rw [← B.map_comp_apply, comp_rightHomBiset]; congr 2
  rw [hsnd, ← B.left_frobenius, ← B.map_comp_apply,
    comp_leftHomBiset_prodMap_id_rightHomBiset_fst, B.map_comp_apply]

private lemma toGreen_map_cross_id_rightHom (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H' H : Type u} [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (β : H' →* H) (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (rightHomBiset β))
        (B.toGreenMul G H a b) =
      B.toGreenMul G H' a (B.map (rightHomBiset β) b) := by
  rw [toGreenMul_apply, toGreenMul_apply, ← rightHomBiset_id (G := G), cross_rightHomBiset,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply, comp_rightHomBiset,
    comp_rightHomBiset, ← B.map_comp_apply, comp_rightHomBiset]
  rfl

private lemma toGreen_map_cross_id_leftHom (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H H' : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group H'] [Finite H']
    (β : H →* H') (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (leftHomBiset β))
        (B.toGreenMul G H a b) =
      B.toGreenMul G H' a (B.map (leftHomBiset β) b) := by
  rw [toGreenMul_apply, toGreenMul_apply, ← leftHomBiset_id (G := G), cross_leftHomBiset]
  have hfst : B.map (rightHomBiset (MonoidHom.fst G H)) a =
      B.map (rightHomBiset ((MonoidHom.id G).prodMap β))
        (B.map (rightHomBiset (MonoidHom.fst G H')) a) := by
    rw [← B.map_comp_apply, comp_rightHomBiset]; congr 2
  rw [hfst, ← B.right_frobenius, ← B.map_comp_apply,
    comp_leftHomBiset_id_prodMap_rightHomBiset_snd, B.map_comp_apply]

private lemma toGreen_map_cross_comp_id (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G'' G' G H : Type u} [Group G''] [Finite G''] [Group G'] [Finite G']
    [Group G] [Finite G] [Group H] [Finite H] (φ₁ : BisetGroup G'' G') (φ₂ : BisetGroup G' G)
    (h₁ : ∀ (x : B.obj G') (y : B.obj H),
      B.map (BisetGroup.cross φ₁ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul G' H x y) =
        B.toGreenMul G'' H (B.map φ₁ x) y)
    (h₂ : ∀ (x : B.obj G) (y : B.obj H),
      B.map (BisetGroup.cross φ₂ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul G H x y) =
        B.toGreenMul G' H (B.map φ₂ x) y)
    (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (BisetGroup.comp φ₁ φ₂) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul G H a b) =
      B.toGreenMul G'' H (B.map (BisetGroup.comp φ₁ φ₂) a) b := by
  have hc : BisetGroup.cross (BisetGroup.comp φ₁ φ₂) (BisetGroup.id : BisetGroup H H) =
      BisetGroup.comp (BisetGroup.cross φ₁ (BisetGroup.id : BisetGroup H H))
        (BisetGroup.cross φ₂ (BisetGroup.id : BisetGroup H H)) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id]
  rw [hc, B.map_comp_apply, h₂, h₁, B.map_comp_apply]

private lemma toGreen_map_cross_id_comp (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H'' H' H : Type u} [Group G] [Finite G] [Group H''] [Finite H'']
    [Group H'] [Finite H'] [Group H] [Finite H] (ψ₁ : BisetGroup H'' H') (ψ₂ : BisetGroup H' H)
    (h₁ : ∀ (x : B.obj G) (y : B.obj H'),
      B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₁) (B.toGreenMul G H' x y) =
        B.toGreenMul G H'' x (B.map ψ₁ y))
    (h₂ : ∀ (x : B.obj G) (y : B.obj H),
      B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₂) (B.toGreenMul G H x y) =
        B.toGreenMul G H' x (B.map ψ₂ y))
    (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (BisetGroup.comp ψ₁ ψ₂))
        (B.toGreenMul G H a b) =
      B.toGreenMul G H'' a (B.map (BisetGroup.comp ψ₁ ψ₂) b) := by
  have hc : BisetGroup.cross (BisetGroup.id : BisetGroup G G) (BisetGroup.comp ψ₁ ψ₂) =
      BisetGroup.comp (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₁)
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₂) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id]
  rw [hc, B.map_comp_apply, h₂, h₁, B.map_comp_apply]

private lemma toGreen_map_cross_left (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G' G H : Type u} [Group G'] [Finite G'] [Group G] [Finite G] [Group H] [Finite H]
    (φ : BisetGroup G' G) (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross φ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul G H a b) =
      B.toGreenMul G' H (B.map φ a) b := by
  have hbasis : ∀ L : Subgroup (G' × G), ∀ (x : B.obj G) (y : B.obj H),
      B.map (BisetGroup.cross (BisetGroup.basis (OrbitType.mk L))
          (BisetGroup.id : BisetGroup H H)) (B.toGreenMul G H x y) =
        B.toGreenMul G' H (B.map (BisetGroup.basis (OrbitType.mk L)) x) y := fun L x y ↦ by
    rw [basis_eq_elementary_comp L, indBiset_def, infBiset_def, isoBiset_def, defBiset_def,
      resBiset_def]
    apply toGreen_map_cross_comp_id B _ _
      (fun _ _ ↦ toGreen_map_cross_leftHom_id B _ _ _)
    intro x₁ y₁; apply toGreen_map_cross_comp_id B _ _
      (fun _ _ ↦ toGreen_map_cross_rightHom_id B _ _ _)
    intro x₂ y₂; apply toGreen_map_cross_comp_id B _ _
      (fun _ _ ↦ toGreen_map_cross_leftHom_id B _ _ _)
    intro x₃ y₃; apply toGreen_map_cross_comp_id B _ _
      (fun _ _ ↦ toGreen_map_cross_leftHom_id B _ _ _)
      (fun _ _ ↦ toGreen_map_cross_rightHom_id B _ _ _)
  rw [← BisetGroup.sum_coeff_smul_basis φ]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  have hz : ∀ (c : ℤ) (u : BisetGroup G' G) (v : BisetGroup H H),
      (c • BisetGroup.cross u) v = c • BisetGroup.cross u v := fun _ _ _ ↦ rfl
  simp only [hz, map_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  rw [hbasis L]

private lemma toGreen_map_cross_right (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H' H : Type u} [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (ψ : BisetGroup H' H) (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ) (B.toGreenMul G H a b) =
      B.toGreenMul G H' a (B.map ψ b) := by
  have hbasis : ∀ L : Subgroup (H' × H), ∀ (x : B.obj G) (y : B.obj H),
      B.map (BisetGroup.cross (BisetGroup.id : BisetGroup G G)
          (BisetGroup.basis (OrbitType.mk L))) (B.toGreenMul G H x y) =
        B.toGreenMul G H' x (B.map (BisetGroup.basis (OrbitType.mk L)) y) := fun L x y ↦ by
    rw [basis_eq_elementary_comp L, indBiset_def, infBiset_def, isoBiset_def, defBiset_def,
      resBiset_def]
    apply toGreen_map_cross_id_comp B _ _
      (fun _ _ ↦ toGreen_map_cross_id_leftHom B _ _ _)
    intro x₁ y₁; apply toGreen_map_cross_id_comp B _ _
      (fun _ _ ↦ toGreen_map_cross_id_rightHom B _ _ _)
    intro x₂ y₂; apply toGreen_map_cross_id_comp B _ _
      (fun _ _ ↦ toGreen_map_cross_id_leftHom B _ _ _)
    intro x₃ y₃; apply toGreen_map_cross_id_comp B _ _
      (fun _ _ ↦ toGreen_map_cross_id_leftHom B _ _ _)
      (fun _ _ ↦ toGreen_map_cross_id_rightHom B _ _ _)
  rw [← BisetGroup.sum_coeff_smul_basis ψ]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  rw [hbasis L]

/-- Functoriality of `RomeroGreenBisetFunctor.toGreenMul` under `BisetGroup.cross`. -/
theorem RomeroGreenBisetFunctor.toGreen_map_cross_mul (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G' G H' H : Type u} [Group G'] [Finite G'] [Group G] [Finite G]
    [Group H'] [Finite H'] [Group H] [Finite H]
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H) (a : B.obj G) (b : B.obj H) :
    B.map (BisetGroup.cross φ ψ) (B.toGreenMul G H a b) =
      B.toGreenMul G' H' (B.map φ a) (B.map ψ b) := by
  have hcomp : BisetGroup.cross φ ψ =
      BisetGroup.comp (BisetGroup.cross φ (BisetGroup.id : BisetGroup H' H'))
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id, BisetGroup.id_comp]
  rw [hcomp, B.map_comp_apply, toGreen_map_cross_right, toGreen_map_cross_left]

/-- Convert Romero's `RomeroGreenBisetFunctor` into Bouc's `GreenBisetFunctor`. -/
@[expose] noncomputable def RomeroGreenBisetFunctor.toGreen
    (B : RomeroGreenBisetFunctor.{v, u, w} R) : GreenBisetFunctor.{v, u, w} R where
  toBisetFunctor := B.toBisetFunctor
  mul {G H} := B.toGreenMul G H
  one := (1 : B.obj PUnit.{u + 1})
  mul_assoc a b c := B.toGreen_mul_assoc a b c
  one_mul a := B.toGreen_one_mul a
  mul_one a := B.toGreen_mul_one a
  map_cross_mul φ ψ a b := B.toGreen_map_cross_mul φ ψ a b

/-- Evaluation of the external product in `B.toGreen`. -/
@[simp, grind =] theorem toGreen_mul_apply (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (a : B.obj G) (b : B.obj H) :
    B.toGreen.mul a b =
      B.map (rightHomBiset (MonoidHom.fst G H)) a *
        B.map (rightHomBiset (MonoidHom.snd G H)) b := by rfl

/-- Unit element of `B.toGreen`. -/
theorem toGreen_one (B : RomeroGreenBisetFunctor.{v, u, w} R) :
    B.toGreen.one = (1 : B.obj PUnit.{u + 1}) := by rfl

/-- Round-trip coherence (`toRomero` followed by `toGreen`) on external products. -/
theorem toRomero_toGreen_mul (A : GreenBisetFunctor.{v, u, w} R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (a : A.obj G) (b : A.obj H) :
    A.toRomero.toGreen.mul a b = A.mul a b := by
  change A.toRomero.toGreenMul G H a b = A.mul a b
  change @HMul.hMul (A.obj (G × H)) (A.obj (G × H)) (A.obj (G × H))
      (@instHMul _ (A.toRomeroRing (G × H)).toMul)
      (A.map (rightHomBiset (MonoidHom.fst G H)) a)
      (A.map (rightHomBiset (MonoidHom.snd G H)) b) = A.mul a b
  rw [toRomeroRing_mul_def, ← A.map_cross_mul, ← A.map_comp_apply, cross_rightHomBiset,
    comp_rightHomBiset]
  have hid : ((MonoidHom.fst G H).prodMap (MonoidHom.snd G H)).comp (diagHom (G × H)) =
      MonoidHom.id (G × H) := by ext p <;> simp
  rw [hid, rightHomBiset_id, A.map_id_apply]

/-- Round-trip coherence (`toRomero` followed by `toGreen`) on the unit element. -/
theorem toRomero_toGreen_one (A : GreenBisetFunctor.{v, u, w} R) :
    A.toRomero.toGreen.one = A.one := by
  rw [toGreen_one, toRomero_one_eq]
  have hid : (1 : PUnit.{u + 1} →* PUnit.{u + 1}) = MonoidHom.id PUnit.{u + 1} := by ext ⟨⟩
  rw [hid, rightHomBiset_id, A.map_id_apply]

/-- Round-trip coherence (`toGreen` followed by `toRomero`) on internal ring multiplication. -/
theorem toGreen_toRomero_mul (B : RomeroGreenBisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x y : B.obj G) :
    @HMul.hMul (B.obj G) (B.obj G) (B.obj G)
        (@instHMul _ (B.toGreen.toRomero.ring G).toMul) x y =
      (x * y : B.obj G) := by
  change B.map (rightHomBiset (diagHom G)) (B.toGreenMul G G x y) = x * y
  rw [toGreenMul_apply, B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply,
    comp_rightHomBiset, comp_rightHomBiset]
  have h1 : (MonoidHom.fst G G).comp (diagHom G) = MonoidHom.id G := by ext g; simp
  have h2 : (MonoidHom.snd G G).comp (diagHom G) = MonoidHom.id G := by ext g; simp
  rw [h1, h2, rightHomBiset_id, B.map_id_apply, B.map_id_apply]

/-- Round-trip coherence (`toGreen` followed by `toRomero`) on the internal ring identity. -/
theorem toGreen_toRomero_one (B : RomeroGreenBisetFunctor.{v, u, w} R)
    (G : Type u) [Group G] [Finite G] :
    @OfNat.ofNat (B.obj G) 1 (@One.toOfNat1 _ (B.toGreen.toRomero.ring G).toOne) =
      (1 : B.obj G) := by
  change B.map (rightHomBiset (1 : G →* PUnit.{u + 1})) 1 = 1
  exact B.map_rightHomBiset_one _

end Equivalence

section RepleteRomeroGreenBisetFunctors

/-- Romero's internal characterization of a $\mathcal{D}$-Green biset functor over $R$ for any
replete group class $\mathcal{D}$ (Definition 6.2 / Romero Definiciòn 3.2.7): a
$\mathcal{D}$-biset functor $B \in \mathcal{F}_{\mathcal{D}, R}$ whose evaluations $B(G)$
($G \in \mathcal{D}$) carry compatible $R$-algebra structures such that `rightHomBiset α` acts by
ring homomorphisms and `leftHomBiset α` satisfies left and right Frobenius reciprocity. -/
structure DRomeroGreenBisetFunctor (D : RepleteGroupClass.{u}) (R : Type v) [CommRing R] extends
    DBisetFunctor.{v, u, w} D R where
  /-- Ring structure on each evaluation $B(G)$ for $G \in \mathcal{D}$. -/
  [ring : ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G), Ring (obj G hG)]
  /-- $R$-algebra structure on each evaluation $B(G)$ for $G \in \mathcal{D}$. -/
  [algebra : ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G), Algebra R (obj G hG)]
  /-- Coherence between `ring`'s underlying `AddCommGroup` and `DBisetFunctor.addCommGroup`. -/
  ring_toAddCommGroup :
    ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G),
      (ring G hG).toAddCommGroup = addCommGroup G hG
  /-- Coherence between `algebra`'s scalar action and `DBisetFunctor.module`. -/
  algebra_toSMul :
    ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G),
      (algebra G hG).toSMul = (module G hG).toSMul
  /-- `map hG hK (rightHomBiset α)` preserves multiplication for $K, G \in \mathcal{D}$. -/
  map_rightHomBiset_mul {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (x y : obj G hG) :
    map hG hK (rightHomBiset α) (x * y) =
      map hG hK (rightHomBiset α) x * map hG hK (rightHomBiset α) y
  /-- `map hG hK (rightHomBiset α)` preserves the multiplicative identity $1$. -/
  map_rightHomBiset_one {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) :
    map hG hK (rightHomBiset α) 1 = 1
  /-- Left Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α` in $\mathcal{D}$. -/
  left_frobenius {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (a : obj K hK) (b : obj G hG) :
    map hK hG (leftHomBiset α) a * b =
      map hK hG (leftHomBiset α) (a * map hG hK (rightHomBiset α) b)
  /-- Right Frobenius reciprocity for `leftHomBiset α` and `rightHomBiset α` in $\mathcal{D}$. -/
  right_frobenius {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (a : obj K hK) (b : obj G hG) :
    b * map hK hG (leftHomBiset α) a =
      map hK hG (leftHomBiset α) (map hG hK (rightHomBiset α) b * a)

namespace DRomeroGreenBisetFunctor

variable {D : RepleteGroupClass.{u}} {R : Type v} [CommRing R]

/-- Multiplicative monoid instance on `B.obj G hG` induced from `B.ring G hG` without creating an
`AddCommGroup` or `Module` diamond with `DBisetFunctor`. -/
instance instMonoid (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) : Monoid (B.obj G hG) :=
  (B.ring G hG).toMonoid

private lemma ring_add_eq (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (x y : B.obj G hG) :
    @HAdd.hAdd _ _ _ (@instHAdd _ (B.ring G hG).toAddCommGroup.toAdd) x y = x + y :=
  congrArg (fun inst : AddCommGroup (B.obj G hG) ↦
    @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd) x y) (B.ring_toAddCommGroup G hG)

private lemma ring_zero_eq (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} :
    @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (B.ring G hG).toAddCommGroup.toZero) = (0 : B.obj G hG) :=
  congrArg (fun inst : AddCommGroup (B.obj G hG) ↦
    @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ inst.toZero)) (B.ring_toAddCommGroup G hG)

private lemma algebra_smul_eq (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (r : R) (x : B.obj G hG) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (B.algebra G hG).toSMul) r x = r • x :=
  congrArg (fun inst : SMul R (B.obj G hG) ↦
    @HSMul.hSMul _ _ _ (@instHSMul _ _ inst) r x) (B.algebra_toSMul G hG)

/-- Left distributivity in `B.obj G hG` using `DBisetFunctor`'s addition. -/
theorem mul_add (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (a b c : B.obj G hG) :
    a * (b + c) = a * b + a * c := by
  rw [← B.ring_add_eq b c, ← B.ring_add_eq (a * b) (a * c)]
  exact @(B.ring G hG).left_distrib a b c

/-- Right distributivity in `B.obj G hG` using `DBisetFunctor`'s addition. -/
theorem add_mul (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (a b c : B.obj G hG) :
    (a + b) * c = a * c + b * c := by
  rw [← B.ring_add_eq a b, ← B.ring_add_eq (a * c) (b * c)]
  exact @(B.ring G hG).right_distrib a b c

/-- Left zero annihilation in `B.obj G hG` using `DBisetFunctor`'s zero. -/
theorem zero_mul (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (a : B.obj G hG) :
    0 * a = 0 := by
  rw [← B.ring_zero_eq (hG := hG)]; exact @(B.ring G hG).zero_mul a

/-- Right zero annihilation in `B.obj G hG` using `DBisetFunctor`'s zero. -/
theorem mul_zero (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (a : B.obj G hG) :
    a * 0 = 0 := by
  rw [← B.ring_zero_eq (hG := hG)]; exact @(B.ring G hG).mul_zero a

/-- Compatibility of left `DBisetFunctor.module` scalar multiplication with multiplication. -/
theorem smul_mul_assoc (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (r : R) (a b : B.obj G hG) :
    (r • a) * b = r • (a * b) := by
  rw [← B.algebra_smul_eq r a, ← B.algebra_smul_eq r (a * b)]
  let _ : Ring (B.obj G hG) := B.ring G hG; let _ : Algebra R (B.obj G hG) := B.algebra G hG
  exact Algebra.smul_mul_assoc r a b

/-- Compatibility of right `DBisetFunctor.module` scalar multiplication with multiplication. -/
theorem mul_smul_comm (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (r : R) (a b : B.obj G hG) :
    a * (r • b) = r • (a * b) := by
  rw [← B.algebra_smul_eq r b, ← B.algebra_smul_eq r (a * b)]
  let _ : Ring (B.obj G hG) := B.ring G hG; let _ : Algebra R (B.obj G hG) := B.algebra G hG
  exact Algebra.mul_smul_comm r a b

/-- Interpret a `DRomeroGreenBisetFunctor ⊤ R` as a `RomeroGreenBisetFunctor R`. -/
@[expose] def ofTop (B : DRomeroGreenBisetFunctor.{v, u, w} ⊤ R) :
    RomeroGreenBisetFunctor.{v, u, w} R where
  toBisetFunctor := B.toDBisetFunctor.ofTop
  ring G := B.ring G (RepleteGroupClass.top_mem G)
  algebra G := B.algebra G (RepleteGroupClass.top_mem G)
  ring_toAddCommGroup G := B.ring_toAddCommGroup G (RepleteGroupClass.top_mem G)
  algebra_toSMul G := B.algebra_toSMul G (RepleteGroupClass.top_mem G)
  map_rightHomBiset_mul α x y :=
    B.map_rightHomBiset_mul (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _) α x y
  map_rightHomBiset_one α :=
    B.map_rightHomBiset_one (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _) α
  left_frobenius α a b :=
    B.left_frobenius (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _) α a b
  right_frobenius α a b :=
    B.right_frobenius (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _) α a b

end DRomeroGreenBisetFunctor

/-- Restrict a `RomeroGreenBisetFunctor R` to any replete group class `D`. -/
@[expose] def RomeroGreenBisetFunctor.restrict {R : Type v} [CommRing R]
    (B : RomeroGreenBisetFunctor.{v, u, w} R) (D : RepleteGroupClass.{u}) :
    DRomeroGreenBisetFunctor.{v, u, w} D R where
  toDBisetFunctor := B.toBisetFunctor.restrict D
  ring G _ _ _ := B.ring G
  algebra G _ _ _ := B.algebra G
  ring_toAddCommGroup G _ _ _ := B.ring_toAddCommGroup G
  algebra_toSMul G _ _ _ := B.algebra_toSMul G
  map_rightHomBiset_mul _ _ α x y := B.map_rightHomBiset_mul α x y
  map_rightHomBiset_one _ _ α := B.map_rightHomBiset_one α
  left_frobenius _ _ α a b := B.left_frobenius α a b
  right_frobenius _ _ α a b := B.right_frobenius α a b

end RepleteRomeroGreenBisetFunctors

section RepleteEquivalence

variable {D : RepleteGroupClass.{u}} {R : Type v} [CommRing R]

private lemma dToRomero_mul_assoc_raw (A : DGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (x y z : A.obj G hG) :
    A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
        (A.mul hG hG (A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
          (A.mul hG hG x y)) z) =
      A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
        (A.mul hG hG x (A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
          (A.mul hG hG y z))) := by
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply hG z]
  rw [← A.map_cross_mul hG (D.prod_mem hG hG) hG hG (rightHomBiset (diagHom G)) BisetGroup.id
      (A.mul hG hG x y) z, ← rightHomBiset_id (G := G), cross_rightHomBiset,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem (D.prod_mem hG hG) hG),
    comp_rightHomBiset]
  conv_rhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply hG x]
  rw [← A.map_cross_mul hG hG hG (D.prod_mem hG hG) BisetGroup.id (rightHomBiset (diagHom G))
      x (A.mul hG hG y z), ← rightHomBiset_id (G := G), cross_rightHomBiset,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem hG (D.prod_mem hG hG)),
    comp_rightHomBiset, A.mul_assoc hG hG hG x y z,
    ← A.map_comp_apply hG (D.prod_mem (D.prod_mem hG hG) hG) (D.prod_mem hG (D.prod_mem hG hG)),
    isoBiset_eq_rightHomBiset_symm, MulEquiv.symm_symm, comp_rightHomBiset]
  congr 3; ext g <;> simp

private lemma dToRomero_one_mul_raw (A : DGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (x : A.obj G hG) :
    A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
        (A.mul hG hG (A.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one) x) =
      x := by
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply hG x]
  rw [← A.map_cross_mul hG D.punit_mem hG hG _ BisetGroup.id A.one x,
    ← rightHomBiset_id (G := G), cross_rightHomBiset,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem D.punit_mem hG), comp_rightHomBiset]
  conv_rhs => rw [← A.one_mul hG x]
  rw [isoBiset_eq_rightHomBiset_symm]
  congr 3; ext g; simp

private lemma dToRomero_mul_one_raw (A : DGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (x : A.obj G hG) :
    A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))
        (A.mul hG hG x (A.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one)) =
      x := by
  conv_lhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply hG x]
  rw [← A.map_cross_mul hG hG hG D.punit_mem BisetGroup.id _ x A.one,
    ← rightHomBiset_id (G := G), cross_rightHomBiset,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem hG D.punit_mem), comp_rightHomBiset]
  conv_rhs => rw [← A.mul_one hG x]
  rw [isoBiset_eq_rightHomBiset_symm]
  congr 3; ext g; simp

/-- Ring structure on `A.obj G hG` induced by a Bouc `DGreenBisetFunctor`. -/
@[instance_reducible]
noncomputable def DGreenBisetFunctor.toRomeroRing (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) : Ring (A.obj G hG) :=
  { (A.addCommGroup G hG) with
    mul := fun x y ↦ A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G)) (A.mul hG hG x y)
    one := A.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one
    mul_assoc := dToRomero_mul_assoc_raw A hG
    one_mul := dToRomero_one_mul_raw A hG
    mul_one := dToRomero_mul_one_raw A hG
    left_distrib := fun x y z ↦ by
      change A.map _ _ _ (A.mul hG hG x (y + z)) =
        A.map _ _ _ (A.mul hG hG x y) + A.map _ _ _ (A.mul hG hG x z)
      rw [map_add, map_add]
    right_distrib := fun x y z ↦ by
      change A.map _ _ _ (A.mul hG hG (x + y) z) =
        A.map _ _ _ (A.mul hG hG x z) + A.map _ _ _ (A.mul hG hG y z)
      rw [map_add, LinearMap.add_apply, map_add]
    zero_mul := fun x ↦ by
      change A.map _ _ _ (A.mul hG hG 0 x) = 0
      rw [map_zero, LinearMap.zero_apply, map_zero]
    mul_zero := fun x ↦ by
      change A.map _ _ _ (A.mul hG hG x 0) = 0
      rw [map_zero, map_zero] }

/-- $R$-algebra structure on `A.obj G hG` induced by a Bouc `DGreenBisetFunctor`. -/
@[instance_reducible]
noncomputable def DGreenBisetFunctor.toRomeroAlgebra (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    @Algebra R (A.obj G hG) _ (A.toRomeroRing G hG).toSemiring :=
  let _ : Ring (A.obj G hG) := A.toRomeroRing G hG
  Algebra.ofModule
    (fun r x y ↦ by
      change A.map _ _ _ (A.mul hG hG (r • x) y) = r • A.map _ _ _ (A.mul hG hG x y)
      rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun r x y ↦ by
      change A.map _ _ _ (A.mul hG hG x (r • y)) = r • A.map _ _ _ (A.mul hG hG x y)
      rw [map_smul, map_smul])

/-- Coherence of `DGreenBisetFunctor.toRomeroRing`'s `AddCommGroup` with `A.addCommGroup`. -/
lemma DGreenBisetFunctor.toRomeroRing_toAddCommGroup (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (A.toRomeroRing G hG).toAddCommGroup = A.addCommGroup G hG := by rfl

/-- Coherence of `DGreenBisetFunctor.toRomeroAlgebra`'s `SMul` with `A.module`. -/
lemma DGreenBisetFunctor.toRomeroAlgebra_toSMul (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (A.toRomeroAlgebra G hG).toSMul = (A.module G hG).toSMul := by rfl

private lemma dToRomeroRing_mul_def (A : DGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (x y : A.obj G hG) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G hG).toMul) x y =
      A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G)) (A.mul hG hG x y) := by rfl

private lemma dToRomeroRing_one_def (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    @OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G hG).toOne) =
      A.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one := by rfl

/-- Restriction along `rightHomBiset α` preserves `DGreenBisetFunctor.toRomeroRing` multiplication.
-/
theorem DGreenBisetFunctor.toRomero_map_rightHomBiset_mul (A : DGreenBisetFunctor.{v, u, w} D R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (x y : A.obj G hG) :
    A.map hG hK (rightHomBiset α)
        (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G hG).toMul) x y) =
      @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K hK).toMul)
        (A.map hG hK (rightHomBiset α) x) (A.map hG hK (rightHomBiset α) y) := by
  rw [dToRomeroRing_mul_def, dToRomeroRing_mul_def,
    ← A.map_comp_apply hK hG (D.prod_mem hG hG), comp_rightHomBiset,
    ← A.map_cross_mul hK hG hK hG, ← A.map_comp_apply hK (D.prod_mem hK hK) (D.prod_mem hG hG),
    cross_rightHomBiset, comp_rightHomBiset]
  congr 3; ext k <;> simp

/-- Restriction along `rightHomBiset α` preserves the `DGreenBisetFunctor.toRomeroRing` unit. -/
theorem DGreenBisetFunctor.toRomero_map_rightHomBiset_one (A : DGreenBisetFunctor.{v, u, w} D R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) :
    A.map hG hK (rightHomBiset α)
        (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G hG).toOne)) =
      @OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing K hK).toOne) := by
  rw [dToRomeroRing_one_def, dToRomeroRing_one_def,
    ← A.map_comp_apply hK hG D.punit_mem, comp_rightHomBiset]
  congr 2

/-- Left Frobenius reciprocity for `A.toRomeroRing` in $\mathcal{D}$. -/
theorem DGreenBisetFunctor.toRomero_left_frobenius (A : DGreenBisetFunctor.{v, u, w} D R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (a : A.obj K hK) (b : A.obj G hG) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G hG).toMul)
        (A.map hK hG (leftHomBiset α) a) b =
      A.map hK hG (leftHomBiset α)
        (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K hK).toMul) a
          (A.map hG hK (rightHomBiset α) b)) := by
  rw [dToRomeroRing_mul_def, dToRomeroRing_mul_def]
  conv_lhs => arg 2; arg 2; rw [← A.map_id_apply hG b]
  conv_rhs => arg 2; arg 2; arg 1; arg 2; rw [← A.map_id_apply hK a]
  rw [← A.map_cross_mul hG hK hG hG (leftHomBiset α) BisetGroup.id a b,
    ← A.map_cross_mul hK hK hK hG BisetGroup.id (rightHomBiset α) a b,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem hK hG),
    ← A.map_comp_apply hG hK (D.prod_mem hK hK),
    ← A.map_comp_apply hG (D.prod_mem hK hK) (D.prod_mem hK hG),
    comp_rightHomBiset_diag_cross_leftHomBiset_id α, BisetGroup.comp_assoc]

/-- Right Frobenius reciprocity for `A.toRomeroRing` in $\mathcal{D}$. -/
theorem DGreenBisetFunctor.toRomero_right_frobenius (A : DGreenBisetFunctor.{v, u, w} D R)
    {K G : Type u} [Group K] [Finite K] [Group G] [Finite G]
    (hK : D.mem K) (hG : D.mem G) (α : K →* G) (a : A.obj K hK) (b : A.obj G hG) :
    @HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G hG).toMul)
        b (A.map hK hG (leftHomBiset α) a) =
      A.map hK hG (leftHomBiset α)
        (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing K hK).toMul)
          (A.map hG hK (rightHomBiset α) b) a) := by
  rw [dToRomeroRing_mul_def, dToRomeroRing_mul_def]
  conv_lhs => arg 2; arg 1; arg 2; rw [← A.map_id_apply hG b]
  conv_rhs => arg 2; arg 2; arg 2; rw [← A.map_id_apply hK a]
  rw [← A.map_cross_mul hG hG hG hK BisetGroup.id (leftHomBiset α) b a,
    ← A.map_cross_mul hK hG hK hK (rightHomBiset α) BisetGroup.id b a,
    ← A.map_comp_apply hG (D.prod_mem hG hG) (D.prod_mem hG hK),
    ← A.map_comp_apply hG hK (D.prod_mem hK hK),
    ← A.map_comp_apply hG (D.prod_mem hK hK) (D.prod_mem hG hK),
    comp_rightHomBiset_diag_cross_id_leftHomBiset α, BisetGroup.comp_assoc]

/-- Convert Bouc's `DGreenBisetFunctor` into Romero's `DRomeroGreenBisetFunctor`. -/
@[expose] noncomputable def DGreenBisetFunctor.toRomero (A : DGreenBisetFunctor.{v, u, w} D R) :
    DRomeroGreenBisetFunctor.{v, u, w} D R where
  toDBisetFunctor := A.toDBisetFunctor
  ring G _ _ hG := A.toRomeroRing G hG
  algebra G _ _ hG := A.toRomeroAlgebra G hG
  ring_toAddCommGroup G _ _ hG := A.toRomeroRing_toAddCommGroup G hG
  algebra_toSMul G _ _ hG := A.toRomeroAlgebra_toSMul G hG
  map_rightHomBiset_mul hK hG α x y := A.toRomero_map_rightHomBiset_mul hK hG α x y
  map_rightHomBiset_one hK hG α := A.toRomero_map_rightHomBiset_one hK hG α
  left_frobenius hK hG α a b := A.toRomero_left_frobenius hK hG α a b
  right_frobenius hK hG α a b := A.toRomero_right_frobenius hK hG α a b

/-- Internal ring multiplication in `A.toRomero.obj G hG` evaluates as
$A(\mathrm{rightHomBiset}(\Delta_G))(A.\mathrm{mul}\,x\,y)$. -/
theorem dToRomero_mul_eq (A : DGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (x y : A.toRomero.obj G hG) :
    x * y = A.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G)) (A.mul hG hG x y) := by rfl

/-- Internal ring identity in `A.toRomero.obj G hG` evaluates as
$A(\mathrm{rightHomBiset}(1))(A.\mathrm{one})$. -/
theorem dToRomero_one_eq (A : DGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (1 : A.toRomero.obj G hG) =
      A.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) A.one := by rfl

/-- Any morphism `η : DGreenBisetFunctor.Hom A B` preserves Romero ring multiplication. -/
theorem DGreenBisetFunctor.Hom.map_mul_ring {A B : DGreenBisetFunctor.{v, u, w} D R}
    (η : DGreenBisetFunctor.Hom A B) {G : Type u} [Group G] [Finite G] (hG : D.mem G)
    (x y : A.obj G hG) :
    let _ := (A.toRomeroRing G hG).toMul
    let _ := (B.toRomeroRing G hG).toMul
    η.app G hG (x * y) = η.app G hG x * η.app G hG y := by
  change η.app G hG (@HMul.hMul _ _ _ (@instHMul _ (A.toRomeroRing G hG).toMul) x y) =
    @HMul.hMul _ _ _ (@instHMul _ (B.toRomeroRing G hG).toMul) (η.app G hG x) (η.app G hG y)
  rw [dToRomeroRing_mul_def, dToRomeroRing_mul_def]
  have hnat := DFunLike.congr_fun
    (η.naturality (D.prod_mem hG hG) hG (rightHomBiset (diagHom G))) (A.mul hG hG x y)
  simpa [η.map_mul] using hnat

/-- Any morphism `η : DGreenBisetFunctor.Hom A B` preserves the Romero ring identity. -/
theorem DGreenBisetFunctor.Hom.map_one_ring {A B : DGreenBisetFunctor.{v, u, w} D R}
    (η : DGreenBisetFunctor.Hom A B) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    let _ := (A.toRomeroRing G hG).toOne
    let _ := (B.toRomeroRing G hG).toOne
    η.app G hG 1 = 1 := by
  change η.app G hG (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (A.toRomeroRing G hG).toOne)) =
    @OfNat.ofNat _ 1 (@One.toOfNat1 _ (B.toRomeroRing G hG).toOne)
  rw [dToRomeroRing_one_def, dToRomeroRing_one_def]
  have hnat := DFunLike.congr_fun
    (η.naturality D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1}))) A.one
  simpa [η.map_one] using hnat

/-- Bundled $R$-algebra homomorphism `A.obj G hG →ₐ[R] B.obj G hG` induced by a morphism
`η : DGreenBisetFunctor.Hom A B`. -/
noncomputable def DGreenBisetFunctor.Hom.toAlgHom {A B : DGreenBisetFunctor.{v, u, w} D R}
    (η : DGreenBisetFunctor.Hom A B) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    let _ := A.toRomeroRing G hG
    let _ := A.toRomeroAlgebra G hG
    let _ := B.toRomeroRing G hG
    let _ := B.toRomeroAlgebra G hG
    A.obj G hG →ₐ[R] B.obj G hG :=
  let _ := A.toRomeroRing G hG
  let _ := A.toRomeroAlgebra G hG
  let _ := B.toRomeroRing G hG
  let _ := B.toRomeroAlgebra G hG
  { toFun := η.app G hG
    map_one' := η.map_one_ring G hG
    map_mul' := fun x y ↦ η.map_mul_ring hG x y
    map_zero' := map_zero (η.app G hG)
    map_add' := map_add (η.app G hG)
    commutes' := fun r ↦ by
      have hm1 : @algebraMap R (A.obj G hG) _ (A.toRomeroRing G hG).toSemiring
          (A.toRomeroAlgebra G hG) r = r • @OfNat.ofNat (A.obj G hG) 1
            (@One.toOfNat1 _ (A.toRomeroRing G hG).toOne) := by
        rw [Algebra.algebraMap_eq_smul_one]
      have hm2 : @algebraMap R (B.obj G hG) _ (B.toRomeroRing G hG).toSemiring
          (B.toRomeroAlgebra G hG) r = r • @OfNat.ofNat (B.obj G hG) 1
            (@One.toOfNat1 _ (B.toRomeroRing G hG).toOne) := by
        rw [Algebra.algebraMap_eq_smul_one]
      rw [hm1, hm2, map_smul, η.map_one_ring G hG] }

/-- Evaluation of `DGreenBisetFunctor.Hom.toAlgHom` agrees with `η.app G hG`. -/
@[simp, grind =] lemma DGreenBisetFunctor.Hom.toAlgHom_apply
    {A B : DGreenBisetFunctor.{v, u, w} D R} (η : DGreenBisetFunctor.Hom A B)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) (x : A.obj G hG) :
    η.toAlgHom G hG x = η.app G hG x := by rfl

/-- External product $B(G) \to_R B(H) \to_R B(G \times H)$ induced by a
`DRomeroGreenBisetFunctor`. -/
noncomputable def DRomeroGreenBisetFunctor.toGreenMul (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (hG : D.mem G) (hH : D.mem H) :
    B.obj G hG →ₗ[R] B.obj H hH →ₗ[R] B.obj (G × H) (D.prod_mem hG hH) where
  toFun a :=
    { toFun := fun b ↦
        B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a *
          B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b
      map_add' := fun _ _ ↦ by rw [map_add, B.mul_add]
      map_smul' := fun _ _ ↦ by rw [map_smul, B.mul_smul_comm]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    change B.map hG (D.prod_mem hG hH) _ (_ + _) * _ = _
    rw [map_add, B.add_mul]; rfl
  map_smul' r a := LinearMap.ext fun b ↦ by
    change B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) (r • a) *
        B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b =
      r • (B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a *
        B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b)
    rw [map_smul, B.smul_mul_assoc]

private lemma dToGreenMul_apply (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] {hG : D.mem G} {hH : D.mem H}
    (a : B.obj G hG) (b : B.obj H hH) :
    B.toGreenMul hG hH a b =
      B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a *
        B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b := by rfl

/-- Associativity of `DRomeroGreenBisetFunctor.toGreenMul`. -/
theorem DRomeroGreenBisetFunctor.toGreen_mul_assoc (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (hG : D.mem G) (hH : D.mem H) (hK : D.mem K)
    (a : B.obj G hG) (b : B.obj H hH) (c : B.obj K hK) :
    B.toGreenMul (D.prod_mem hG hH) hK (B.toGreenMul hG hH a b) c =
      B.map (D.prod_mem hG (D.prod_mem hH hK)) (D.prod_mem (D.prod_mem hG hH) hK)
        (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
        (B.toGreenMul hG (D.prod_mem hH hK) a (B.toGreenMul hH hK b c)) := by
  simp only [dToGreenMul_apply, isoBiset_eq_rightHomBiset_symm, MulEquiv.symm_symm,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, comp_rightHomBiset, mul_assoc]
  rfl

/-- Left unit law for `DRomeroGreenBisetFunctor.toGreenMul`. -/
theorem DRomeroGreenBisetFunctor.toGreen_one_mul (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (a : B.obj G hG) :
    B.map (D.prod_mem D.punit_mem hG) hG
      (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
      (B.toGreenMul D.punit_mem hG 1 a) = a := by
  rw [dToGreenMul_apply, B.map_rightHomBiset_one, one_mul, isoBiset_eq_rightHomBiset_symm,
    ← B.map_comp_apply, comp_rightHomBiset]
  have hid : (MonoidHom.snd PUnit.{u + 1} G).comp
      (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})).symm.toMonoidHom = MonoidHom.id G := by
    ext g; rfl
  rw [hid, rightHomBiset_id, B.map_id_apply]

/-- Right unit law for `DRomeroGreenBisetFunctor.toGreenMul`. -/
theorem DRomeroGreenBisetFunctor.toGreen_mul_one (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (a : B.obj G hG) :
    B.map (D.prod_mem hG D.punit_mem) hG
      (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
      (B.toGreenMul hG D.punit_mem a 1) = a := by
  rw [dToGreenMul_apply, B.map_rightHomBiset_one, mul_one, isoBiset_eq_rightHomBiset_symm,
    ← B.map_comp_apply, comp_rightHomBiset]
  have hid : (MonoidHom.fst G PUnit.{u + 1}).comp
      (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})).symm.toMonoidHom = MonoidHom.id G := by
    ext g; rfl
  rw [hid, rightHomBiset_id, B.map_id_apply]

private lemma dToGreen_map_cross_rightHom_id (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G' G H : Type u} [Group G'] [Finite G'] [Group G] [Finite G] [Group H] [Finite H]
    (hG' : D.mem G') (hG : D.mem G) (hH : D.mem H)
    (α : G' →* G) (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG' hH)
        (BisetGroup.cross (rightHomBiset α) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG' hH (B.map hG hG' (rightHomBiset α) a) b := by
  rw [dToGreenMul_apply, dToGreenMul_apply, ← rightHomBiset_id (G := H), cross_rightHomBiset,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply, comp_rightHomBiset,
    comp_rightHomBiset, ← B.map_comp_apply, comp_rightHomBiset]
  rfl

private lemma dToGreen_map_cross_leftHom_id (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G G' H : Type u} [Group G] [Finite G] [Group G'] [Finite G'] [Group H] [Finite H]
    (hG : D.mem G) (hG' : D.mem G') (hH : D.mem H)
    (α : G →* G') (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG' hH)
        (BisetGroup.cross (leftHomBiset α) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG' hH (B.map hG hG' (leftHomBiset α) a) b := by
  rw [dToGreenMul_apply, dToGreenMul_apply, ← leftHomBiset_id (G := H), cross_leftHomBiset]
  have hsnd : B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b =
      B.map (D.prod_mem hG' hH) (D.prod_mem hG hH)
        (rightHomBiset (α.prodMap (MonoidHom.id H)))
        (B.map hH (D.prod_mem hG' hH) (rightHomBiset (MonoidHom.snd G' H)) b) := by
    rw [← B.map_comp_apply, comp_rightHomBiset]; congr 2
  rw [hsnd, ← B.left_frobenius, ← B.map_comp_apply,
    comp_leftHomBiset_prodMap_id_rightHomBiset_fst, B.map_comp_apply]

private lemma dToGreen_map_cross_id_rightHom (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H' H : Type u} [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (hG : D.mem G) (hH' : D.mem H') (hH : D.mem H)
    (β : H' →* H) (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG hH')
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (rightHomBiset β))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG hH' a (B.map hH hH' (rightHomBiset β) b) := by
  rw [dToGreenMul_apply, dToGreenMul_apply, ← rightHomBiset_id (G := G), cross_rightHomBiset,
    B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply, comp_rightHomBiset,
    comp_rightHomBiset, ← B.map_comp_apply, comp_rightHomBiset]
  rfl

private lemma dToGreen_map_cross_id_leftHom (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H H' : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group H'] [Finite H']
    (hG : D.mem G) (hH : D.mem H) (hH' : D.mem H')
    (β : H →* H') (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG hH')
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (leftHomBiset β))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG hH' a (B.map hH hH' (leftHomBiset β) b) := by
  rw [dToGreenMul_apply, dToGreenMul_apply, ← leftHomBiset_id (G := G), cross_leftHomBiset]
  have hfst : B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a =
      B.map (D.prod_mem hG hH') (D.prod_mem hG hH)
        (rightHomBiset ((MonoidHom.id G).prodMap β))
        (B.map hG (D.prod_mem hG hH') (rightHomBiset (MonoidHom.fst G H')) a) := by
    rw [← B.map_comp_apply, comp_rightHomBiset]; congr 2
  rw [hfst, ← B.right_frobenius, ← B.map_comp_apply,
    comp_leftHomBiset_id_prodMap_rightHomBiset_snd, B.map_comp_apply]

private lemma dToGreen_map_cross_comp_id (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G'' G' G H : Type u} [Group G''] [Finite G''] [Group G'] [Finite G']
    [Group G] [Finite G] [Group H] [Finite H]
    (hG'' : D.mem G'') (hG' : D.mem G') (hG : D.mem G) (hH : D.mem H)
    (φ₁ : BisetGroup G'' G') (φ₂ : BisetGroup G' G)
    (h₁ : ∀ (x : B.obj G' hG') (y : B.obj H hH),
      B.map (D.prod_mem hG' hH) (D.prod_mem hG'' hH)
          (BisetGroup.cross φ₁ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul hG' hH x y) =
        B.toGreenMul hG'' hH (B.map hG' hG'' φ₁ x) y)
    (h₂ : ∀ (x : B.obj G hG) (y : B.obj H hH),
      B.map (D.prod_mem hG hH) (D.prod_mem hG' hH)
          (BisetGroup.cross φ₂ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul hG hH x y) =
        B.toGreenMul hG' hH (B.map hG hG' φ₂ x) y)
    (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG'' hH)
        (BisetGroup.cross (BisetGroup.comp φ₁ φ₂) (BisetGroup.id : BisetGroup H H))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG'' hH (B.map hG hG'' (BisetGroup.comp φ₁ φ₂) a) b := by
  have hc : BisetGroup.cross (BisetGroup.comp φ₁ φ₂) (BisetGroup.id : BisetGroup H H) =
      BisetGroup.comp (BisetGroup.cross φ₁ (BisetGroup.id : BisetGroup H H))
        (BisetGroup.cross φ₂ (BisetGroup.id : BisetGroup H H)) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id]
  rw [hc, B.map_comp_apply (D.prod_mem hG'' hH) (D.prod_mem hG' hH) (D.prod_mem hG hH),
    h₂, h₁, B.map_comp_apply hG'' hG' hG]

private lemma dToGreen_map_cross_id_comp (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H'' H' H : Type u} [Group G] [Finite G] [Group H''] [Finite H'']
    [Group H'] [Finite H'] [Group H] [Finite H]
    (hG : D.mem G) (hH'' : D.mem H'') (hH' : D.mem H') (hH : D.mem H)
    (ψ₁ : BisetGroup H'' H') (ψ₂ : BisetGroup H' H)
    (h₁ : ∀ (x : B.obj G hG) (y : B.obj H' hH'),
      B.map (D.prod_mem hG hH') (D.prod_mem hG hH'')
          (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₁) (B.toGreenMul hG hH' x y) =
        B.toGreenMul hG hH'' x (B.map hH' hH'' ψ₁ y))
    (h₂ : ∀ (x : B.obj G hG) (y : B.obj H hH),
      B.map (D.prod_mem hG hH) (D.prod_mem hG hH')
          (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₂) (B.toGreenMul hG hH x y) =
        B.toGreenMul hG hH' x (B.map hH hH' ψ₂ y))
    (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG hH'')
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (BisetGroup.comp ψ₁ ψ₂))
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG hH'' a (B.map hH hH'' (BisetGroup.comp ψ₁ ψ₂) b) := by
  have hc : BisetGroup.cross (BisetGroup.id : BisetGroup G G) (BisetGroup.comp ψ₁ ψ₂) =
      BisetGroup.comp (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₁)
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ₂) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id]
  rw [hc, B.map_comp_apply (D.prod_mem hG hH'') (D.prod_mem hG hH') (D.prod_mem hG hH),
    h₂, h₁, B.map_comp_apply hH'' hH' hH]

private lemma dToGreen_map_cross_left (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G' G H : Type u} [Group G'] [Finite G'] [Group G] [Finite G] [Group H] [Finite H]
    (hG' : D.mem G') (hG : D.mem G) (hH : D.mem H)
    (φ : BisetGroup G' G) (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG' hH)
        (BisetGroup.cross φ (BisetGroup.id : BisetGroup H H)) (B.toGreenMul hG hH a b) =
      B.toGreenMul hG' hH (B.map hG hG' φ a) b := by
  have hbasis : ∀ L : Subgroup (G' × G), ∀ (x : B.obj G hG) (y : B.obj H hH),
      B.map (D.prod_mem hG hH) (D.prod_mem hG' hH)
          (BisetGroup.cross (BisetGroup.basis (OrbitType.mk L))
            (BisetGroup.id : BisetGroup H H)) (B.toGreenMul hG hH x y) =
        B.toGreenMul hG' hH (B.map hG hG' (BisetGroup.basis (OrbitType.mk L)) x) y :=
    fun L x y ↦ by
      have hD := D.subgroup_mem hG' (boucFst L)
      have hC := D.quotient_mem hD (boucFstKer L)
      have hB := D.subgroup_mem hG (boucSnd L)
      have hA := D.quotient_mem hB (boucSndKer L)
      rw [basis_eq_elementary_comp L, indBiset_def, infBiset_def, isoBiset_def, defBiset_def,
        resBiset_def]
      apply dToGreen_map_cross_comp_id B hG' hD hG hH _ _
        (fun _ _ ↦ dToGreen_map_cross_leftHom_id B hD hG' hH _ _ _)
      intro x₁ y₁; apply dToGreen_map_cross_comp_id B hD hC hG hH _ _
        (fun _ _ ↦ dToGreen_map_cross_rightHom_id B hD hC hH _ _ _)
      intro x₂ y₂; apply dToGreen_map_cross_comp_id B hC hA hG hH _ _
        (fun _ _ ↦ dToGreen_map_cross_leftHom_id B hA hC hH _ _ _)
      intro x₃ y₃; apply dToGreen_map_cross_comp_id B hA hB hG hH _ _
        (fun _ _ ↦ dToGreen_map_cross_leftHom_id B hB hA hH _ _ _)
        (fun _ _ ↦ dToGreen_map_cross_rightHom_id B hB hG hH _ _ _)
  rw [← BisetGroup.sum_coeff_smul_basis φ]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  have hz : ∀ (c : ℤ) (u : BisetGroup G' G) (v : BisetGroup H H),
      (c • BisetGroup.cross u) v = c • BisetGroup.cross u v := fun _ _ _ ↦ rfl
  simp only [hz, map_zsmul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  rw [hbasis L]

private lemma dToGreen_map_cross_right (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H' H : Type u} [Group G] [Finite G] [Group H'] [Finite H'] [Group H] [Finite H]
    (hG : D.mem G) (hH' : D.mem H') (hH : D.mem H)
    (ψ : BisetGroup H' H) (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG hH')
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ) (B.toGreenMul hG hH a b) =
      B.toGreenMul hG hH' a (B.map hH hH' ψ b) := by
  have hbasis : ∀ L : Subgroup (H' × H), ∀ (x : B.obj G hG) (y : B.obj H hH),
      B.map (D.prod_mem hG hH) (D.prod_mem hG hH')
          (BisetGroup.cross (BisetGroup.id : BisetGroup G G)
            (BisetGroup.basis (OrbitType.mk L))) (B.toGreenMul hG hH x y) =
        B.toGreenMul hG hH' x (B.map hH hH' (BisetGroup.basis (OrbitType.mk L)) y) :=
    fun L x y ↦ by
      have hD := D.subgroup_mem hH' (boucFst L)
      have hC := D.quotient_mem hD (boucFstKer L)
      have hB := D.subgroup_mem hH (boucSnd L)
      have hA := D.quotient_mem hB (boucSndKer L)
      rw [basis_eq_elementary_comp L, indBiset_def, infBiset_def, isoBiset_def, defBiset_def,
        resBiset_def]
      apply dToGreen_map_cross_id_comp B hG hH' hD hH _ _
        (fun _ _ ↦ dToGreen_map_cross_id_leftHom B hG hD hH' _ _ _)
      intro x₁ y₁; apply dToGreen_map_cross_id_comp B hG hD hC hH _ _
        (fun _ _ ↦ dToGreen_map_cross_id_rightHom B hG hD hC _ _ _)
      intro x₂ y₂; apply dToGreen_map_cross_id_comp B hG hC hA hH _ _
        (fun _ _ ↦ dToGreen_map_cross_id_leftHom B hG hA hC _ _ _)
      intro x₃ y₃; apply dToGreen_map_cross_id_comp B hG hA hB hH _ _
        (fun _ _ ↦ dToGreen_map_cross_id_leftHom B hG hB hA _ _ _)
        (fun _ _ ↦ dToGreen_map_cross_id_rightHom B hG hB hH _ _ _)
  rw [← BisetGroup.sum_coeff_smul_basis ψ]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using OrbitType.ind with | h L =>
  rw [hbasis L]

/-- Functoriality of `DRomeroGreenBisetFunctor.toGreenMul` under `BisetGroup.cross`. -/
theorem DRomeroGreenBisetFunctor.toGreen_map_cross_mul
    (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G' G H' H : Type u} [Group G'] [Finite G'] [Group G] [Finite G]
    [Group H'] [Finite H'] [Group H] [Finite H]
    (hG' : D.mem G') (hG : D.mem G) (hH' : D.mem H') (hH : D.mem H)
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H) (a : B.obj G hG) (b : B.obj H hH) :
    B.map (D.prod_mem hG hH) (D.prod_mem hG' hH') (BisetGroup.cross φ ψ)
        (B.toGreenMul hG hH a b) =
      B.toGreenMul hG' hH' (B.map hG hG' φ a) (B.map hH hH' ψ b) := by
  have hcomp : BisetGroup.cross φ ψ =
      BisetGroup.comp (BisetGroup.cross φ (BisetGroup.id : BisetGroup H' H'))
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) ψ) := by
    rw [BisetGroup.comp_cross_cross, BisetGroup.comp_id, BisetGroup.id_comp]
  rw [hcomp, B.map_comp_apply (D.prod_mem hG' hH') (D.prod_mem hG hH') (D.prod_mem hG hH),
    dToGreen_map_cross_right, dToGreen_map_cross_left]

/-- Convert Romero's `DRomeroGreenBisetFunctor` into Bouc's `DGreenBisetFunctor`. -/
@[expose] noncomputable def DRomeroGreenBisetFunctor.toGreen
    (B : DRomeroGreenBisetFunctor.{v, u, w} D R) : DGreenBisetFunctor.{v, u, w} D R where
  toDBisetFunctor := B.toDBisetFunctor
  mul hG hH := B.toGreenMul hG hH
  one := (1 : B.obj PUnit.{u + 1} D.punit_mem)
  mul_assoc hG hH hK a b c := B.toGreen_mul_assoc hG hH hK a b c
  one_mul hG a := B.toGreen_one_mul hG a
  mul_one hG a := B.toGreen_mul_one hG a
  map_cross_mul hG' hG hH' hH φ ψ a b := B.toGreen_map_cross_mul hG' hG hH' hH φ ψ a b

/-- Evaluation of the external product in `B.toGreen`. -/
@[simp, grind =] theorem dToGreen_mul_apply (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) (a : B.obj G hG) (b : B.obj H hH) :
    B.toGreen.mul hG hH a b =
      B.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a *
        B.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b := by rfl

/-- Unit element of `B.toGreen`. -/
theorem dToGreen_one (B : DRomeroGreenBisetFunctor.{v, u, w} D R) :
    B.toGreen.one = (1 : B.obj PUnit.{u + 1} D.punit_mem) := by rfl

/-- Round-trip coherence (`toRomero` followed by `toGreen`) on external products in
$\mathcal{D}$. -/
theorem dToRomero_toGreen_mul (A : DGreenBisetFunctor.{v, u, w} D R)
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) (a : A.obj G hG) (b : A.obj H hH) :
    A.toRomero.toGreen.mul hG hH a b = A.mul hG hH a b := by
  change A.toRomero.toGreenMul hG hH a b = A.mul hG hH a b
  change @HMul.hMul (A.obj (G × H) (D.prod_mem hG hH)) (A.obj (G × H) (D.prod_mem hG hH))
      (A.obj (G × H) (D.prod_mem hG hH))
      (@instHMul _ (A.toRomeroRing (G × H) (D.prod_mem hG hH)).toMul)
      (A.map hG (D.prod_mem hG hH) (rightHomBiset (MonoidHom.fst G H)) a)
      (A.map hH (D.prod_mem hG hH) (rightHomBiset (MonoidHom.snd G H)) b) = A.mul hG hH a b
  rw [dToRomeroRing_mul_def, ← A.map_cross_mul, ← A.map_comp_apply, cross_rightHomBiset,
    comp_rightHomBiset]
  have hid : ((MonoidHom.fst G H).prodMap (MonoidHom.snd G H)).comp (diagHom (G × H)) =
      MonoidHom.id (G × H) := by ext p <;> simp
  rw [hid, rightHomBiset_id, A.map_id_apply]

/-- Round-trip coherence (`toRomero` followed by `toGreen`) on the unit element in
$\mathcal{D}$. -/
theorem dToRomero_toGreen_one (A : DGreenBisetFunctor.{v, u, w} D R) :
    A.toRomero.toGreen.one = A.one := by
  rw [dToGreen_one, dToRomero_one_eq]
  have hid : (1 : PUnit.{u + 1} →* PUnit.{u + 1}) = MonoidHom.id PUnit.{u + 1} := by ext ⟨⟩
  rw [hid, rightHomBiset_id, A.map_id_apply]

/-- Round-trip coherence (`toGreen` followed by `toRomero`) on internal ring multiplication in
$\mathcal{D}$. -/
theorem dToGreen_toRomero_mul (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] {hG : D.mem G} (x y : B.obj G hG) :
    @HMul.hMul (B.obj G hG) (B.obj G hG) (B.obj G hG)
        (@instHMul _ (B.toGreen.toRomero.ring G hG).toMul) x y =
      (x * y : B.obj G hG) := by
  change B.map (D.prod_mem hG hG) hG (rightHomBiset (diagHom G)) (B.toGreenMul hG hG x y) = x * y
  rw [dToGreenMul_apply, B.map_rightHomBiset_mul, ← B.map_comp_apply, ← B.map_comp_apply,
    comp_rightHomBiset, comp_rightHomBiset]
  have h1 : (MonoidHom.fst G G).comp (diagHom G) = MonoidHom.id G := by ext g; simp
  have h2 : (MonoidHom.snd G G).comp (diagHom G) = MonoidHom.id G := by ext g; simp
  rw [h1, h2, rightHomBiset_id, B.map_id_apply, B.map_id_apply]

/-- Round-trip coherence (`toGreen` followed by `toRomero`) on the internal ring identity in
$\mathcal{D}$. -/
theorem dToGreen_toRomero_one (B : DRomeroGreenBisetFunctor.{v, u, w} D R)
    (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    @OfNat.ofNat (B.obj G hG) 1 (@One.toOfNat1 _ (B.toGreen.toRomero.ring G hG).toOne) =
      (1 : B.obj G hG) := by
  change B.map D.punit_mem hG (rightHomBiset (1 : G →* PUnit.{u + 1})) 1 = 1
  exact B.map_rightHomBiset_one _ _ _

end RepleteEquivalence

end BurnsideRing
