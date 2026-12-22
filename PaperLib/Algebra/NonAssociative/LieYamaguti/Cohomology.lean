module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Representation
public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Cohomology
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Fundamental Left Leibniz Algebras, Induced Bimodules, and Yamaguti Cohomology

Homological algebra of Lie-Yamaguti algebras over a commutative ring `R` on the bundled carriers
`LieYamaguti.Algebra R G` and `LieYamaguti.Representation LY V`, unifying Yamaguti's cochain
complex with Loday–Pirashvili Leibniz cohomology on `⋀[R]^2 G`:

1. **Derived representation identities & reduced constructor**: `Representation.derivOp_triple_add`,
   `Representation.theta_triple_left`, and `Representation.mkOfR3R7` (any `CommRing R`).
2. **Exterior-square pairs & fundamental left Leibniz algebra**: `wedgePair`, `liftWedgePair`,
   `LeftLeibnizWedge LY` (under `[Invertible (2 : R)]`), `Hom.mapLeftLeibnizWedge`,
   `Equiv.mapLeftLeibnizWedge`, and `Algebra.liftLeftDeriv`.
3. **Induced Leibniz bimodules & coupling morphism**: `Representation.liftDerivOp`,
   `Representation.antiBimodule`, `Representation.homBimodule`, `Representation.coboundaryIZero`,
   `Representation.couplingMap`, and Cartan anticommutation.
4. **Yamaguti cochain complex & cohomology**: `Cochain`, `Representation.coboundary`, square-zero
   `coboundary_comp_coboundary`, `cocycles`, `coboundaries`, `cohomology`, `mkCohomology`,
   `cochainComplex`, `cohomologyEquivModuleCatHomology`, degree-`1` derivation cocycles, inner
   ternary derivations in adjoint cohomology, and nontriviality over any nontrivial ring with `2`
   invertible.

## Literature references

- K. Yamaguti, *On the theory of Malcev algebras*, Kumamoto J. Sci. Ser. A 6 (1963), 9–45;
  *On cohomology groups of general Lie triple systems*, Kumamoto J. Sci. Ser. A 8 (1969), 135–146.
- M. K. Kinyon and A. Weinstein, *Leibniz algebras, Courant algebroids, and multiplications on
  reductive homogeneous spaces*, Amer. J. Math. 123 (2001), 525–550.
- T. Zhang and J. Li, *Deformations and extensions of Lie-Yamaguti algebras*, Linear Multilinear
  Algebra 63 (2015), 2212–2231.
- Y. Sheng and J. Zhao, *Relative Rota–Baxter operators and symplectic structures on
  Lie-Yamaguti algebras*, Comm. Algebra 50 (2022), 4056–4073.

## References

* Jia Zhao, Senrong Xu, Yu Qiao, *Post Lie-Yamaguti algebras, relative Rota-Baxter operators of
  nonzero weights, and their deformations*, arXiv:2304.06324 (2023) (source licensed under CC BY
  4.0).
-/

public section

open CategoryTheory

universe u v w v₁ w₁

namespace LieYamaguti

/-! ### 1. Additional `Representation` identities and reduced constructor -/

namespace Representation

section DerivedIdentities

variable {R : Type u} {G : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LY : Algebra R G}

/-- Derivation identity for `derivOp` over the ternary bracket:
`D({x, y, z}, w) + D(z, {x, y, w}) = [D(x, y), D(z, w)]`. Holds over any commutative ring `R`. -/
theorem derivOp_triple_add (rep : Representation LY V) (x y z w : G) :
    rep.derivOp (LY.triple x y z) w + rep.derivOp z (LY.triple x y w) =
      rep.derivOp x y ∘ₗ rep.derivOp z w - rep.derivOp z w ∘ₗ rep.derivOp x y := by
  ext v
  have m1 := congrArg (fun f : Module.End R V ↦ f v) (rep.r6 x y z w)
  have m2 := congrArg (fun f : Module.End R V ↦ f v) (rep.r6 x y w z)
  have r1 := congrArg (fun f : Module.End R V ↦ f (rep.rho w v)) (rep.r4 x y z)
  have r2 := congrArg (fun f : Module.End R V ↦ f v) (rep.r4 x y z)
  have r3 := congrArg (fun f : Module.End R V ↦ f (rep.rho z v)) (rep.r4 x y w)
  have r4 := congrArg (fun f : Module.End R V ↦ f v) (rep.r4 x y w)
  have r5 := congrArg (fun f : Module.End R V ↦ f v) (rep.r4 x y (LY.bracket z w))
  have l3 := congrArg (fun u ↦ rep.rho u v) (LY.triple_bracket_right x y z w)
  rw [map_add] at l3
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    at m1 m2 r1 r2 r3 r4 r5 l3 ⊢
  have rw2 := (congrArg (rep.rho z) r4.symm).trans (map_sub (rep.rho z) _ _)
  have rw4 := (congrArg (rep.rho w) r2.symm).trans (map_sub (rep.rho w) _ _)
  have hrw5 := eq_sub_of_add_eq (l3.symm.trans r5.symm)
  have hm1 := eq_sub_of_add_eq m1.symm; have hm2 := eq_sub_of_add_eq' m2.symm
  simp only [rep.derivOp_apply, map_sub, map_add] at hm1 hm2 r1 r3 rw2 rw4 hrw5 ⊢
  rw [hm1, hm2, ← r1, rw2, ← r3, rw4, hrw5]; abel

/-- Derived left-ternary relation for `theta`:
`θ({x, y, z}, w) = θ(x, w) ∘ₗ θ(z, y) - θ(y, w) ∘ₗ θ(z, x) - θ(z, w) ∘ₗ D(x, y)`.
Holds over any commutative ring `R`. -/
theorem theta_triple_left (rep : Representation LY V) (x y z w : G) :
    rep.theta (LY.triple x y z) w =
      rep.theta x w ∘ₗ rep.theta z y - rep.theta y w ∘ₗ rep.theta z x -
        rep.theta z w ∘ₗ rep.derivOp x y := by
  rw [eq_sub_of_add_eq (rep.r6 x y z w).symm, rep.r7 z x y w]; abel

section MkOfR3R7

variable (rho : G →ₗ[R] Module.End R V) (theta : G →ₗ[R] G →ₗ[R] Module.End R V)
variable (hr3 : ∀ x y z : G, theta (LY.bracket x y) z = theta x z ∘ₗ rho y - theta y z ∘ₗ rho x)
variable (hr4 : ∀ x y z : G,
  let d := theta y x - theta x y - rho (LY.bracket x y) + (rho x ∘ₗ rho y - rho y ∘ₗ rho x)
  d ∘ₗ rho z - rho z ∘ₗ d = rho (LY.triple x y z))
variable (hr5 : ∀ x y z : G, theta x (LY.bracket y z) = rho y ∘ₗ theta x z - rho z ∘ₗ theta x y)
variable (hr6 : ∀ u v x y : G,
  let d := theta v u - theta u v - rho (LY.bracket u v) + (rho u ∘ₗ rho v - rho v ∘ₗ rho u)
  d ∘ₗ theta x y - theta x y ∘ₗ d = theta (LY.triple u v x) y + theta x (LY.triple u v y))
variable (hr7 : ∀ u x y z : G,
  let d := theta y x - theta x y - rho (LY.bracket x y) + (rho x ∘ₗ rho y - rho y ∘ₗ rho x)
  theta u (LY.triple x y z) = theta y z ∘ₗ theta u x - theta x z ∘ₗ theta u y + d ∘ₗ theta u z)

/-- Construct a `Representation LY V` from `rho`, `theta`, and axioms `(r3)`–`(r7)` alone,
setting `derivOp x y = θ(y, x) - θ(x, y) - ρ([x, y]) + (ρ(x) ∘ₗ ρ(y) - ρ(y) ∘ₗ ρ(x))`.
Axioms `(r1)` and `(r2)` are proved automatically over any commutative ring `R`. -/
def mkOfR3R7 : Representation LY V where
  rho := rho
  theta := theta
  derivOp := LinearMap.mk₂ R
    (fun x y ↦ theta y x - theta x y - rho (LY.bracket x y) + (rho x ∘ₗ rho y - rho y ∘ₗ rho x))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_sub, smul_add])
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, LinearMap.comp_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul,
        smul_sub, smul_add])
  r1 x y := by
    change (theta y x - theta x y - rho (LY.bracket x y) + (rho x ∘ₗ rho y - rho y ∘ₗ rho x)) -
      theta y x + theta x y + rho (LY.bracket x y) - (rho x ∘ₗ rho y - rho y ∘ₗ rho x) = 0; abel
  r2 x y z := by
    ext v
    let d : G → G → Module.End R V := fun a b ↦
      theta b a - theta a b - rho (LY.bracket a b) + (rho a ∘ₗ rho b - rho b ∘ₗ rho a)
    have h1 := congrArg (fun f : Module.End R V ↦ f v) (hr5 z x y)
    have h2 := congrArg (fun f : Module.End R V ↦ f v) (hr5 x y z)
    have h3 := congrArg (fun f : Module.End R V ↦ f v) (hr5 y z x)
    have h4 := congrArg (fun f : Module.End R V ↦ f v) (hr3 x y z)
    have h5 := congrArg (fun f : Module.End R V ↦ f v) (hr3 y z x)
    have h6 := congrArg (fun f : Module.End R V ↦ f v) (hr3 z x y)
    have hs : ∀ a b c : G, d a b (rho c v) = rho c (d a b v) + rho (LY.triple a b c) v := by
      intro a b c
      have hr := congrArg (fun f : Module.End R V ↦ f v) (hr4 a b c)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hr
      change (theta b a - theta a b - rho (LY.bracket a b) +
        (rho a ∘ₗ rho b - rho b ∘ₗ rho a)) (rho c v) = _; rw [← hr]; abel
    have hbr : ∀ a b : G, ∀ w : V, rho (LY.bracket a b) w =
        rho a (rho b w) - rho b (rho a w) + theta b a w - theta a b w - d a b w := fun a b w ↦ by
      simp only [d, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]; abel
    have l1 := congrArg (fun u ↦ rho u v) (LY.jacobi_add_triple x y z)
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at l1
    change d (LY.bracket x y) z v + d (LY.bracket y z) x v + d (LY.bracket z x) y v = 0
    simp only [d, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, hbr x y (rho z v), hbr y z (rho x v), hbr z x (rho y v),
      hbr x y v, hbr y z v, hbr z x v]
    simp only [map_sub, map_add]; rw [hs x y z, hs y z x, hs z x y]
    apply eq_of_sub_eq_zero; convert neg_eq_zero.mpr l1 using 1; abel
  r3 := hr3; r4 := hr4; r5 := hr5; r6 := hr6; r7 := hr7

/-- Definitional equality for `(mkOfR3R7 ...).rho`. -/
theorem mkOfR3R7_rho : (mkOfR3R7 (LY := LY) rho theta hr3 hr4 hr5 hr6 hr7).rho = rho := by rfl
/-- Definitional equality for `(mkOfR3R7 ...).theta`. -/
theorem mkOfR3R7_theta :
    (mkOfR3R7 (LY := LY) rho theta hr3 hr4 hr5 hr6 hr7).theta = theta := by rfl
/-- Evaluating `(mkOfR3R7 ...).rho` recovers `rho`. -/
@[simp] theorem mkOfR3R7_rho_apply (x : G) :
    (mkOfR3R7 (LY := LY) rho theta hr3 hr4 hr5 hr6 hr7).rho x = rho x := by rfl
/-- Evaluating `(mkOfR3R7 ...).theta` recovers `theta`. -/
@[simp] theorem mkOfR3R7_theta_apply (x y : G) :
    (mkOfR3R7 (LY := LY) rho theta hr3 hr4 hr5 hr6 hr7).theta x y = theta x y := by rfl
/-- Evaluating `(mkOfR3R7 ...).derivOp` yields the derived formula in `rho` and `theta`. -/
@[simp] theorem mkOfR3R7_derivOp_apply (x y : G) :
    (mkOfR3R7 (LY := LY) rho theta hr3 hr4 hr5 hr6 hr7).derivOp x y =
      theta y x - theta x y - rho (LY.bracket x y) + (rho x ∘ₗ rho y - rho y ∘ₗ rho x) := by rfl

end MkOfR3R7

end DerivedIdentities

end Representation

/-! ### 2. Exterior-square pairs, alternating lifts, and the fundamental left Leibniz algebra -/

section WedgePair

variable (R : Type u) {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Elementary exterior pair `x ∧ y ∈ ⋀[R]^2 G` defined via `exteriorPower.ιMulti R 2 ![x, y]`. -/
def wedgePair (x y : G) : ⋀[R]^2 G := exteriorPower.ιMulti R 2 ![x, y]
/-- Defining formula for `LieYamaguti.wedgePair`. -/
theorem wedgePair_def (x y : G) : wedgePair R x y = exteriorPower.ιMulti R 2 ![x, y] := by rfl

variable (G) in
/-- `LieYamaguti.wedgePair` bundled as an `R`-bilinear map `G →ₗ[R] G →ₗ[R] ⋀[R]^2 G`. -/
def wedgePairBil : G →ₗ[R] G →ₗ[R] ⋀[R]^2 G :=
  (exteriorPower.ιMulti R 2).toMultilinearMap.toBilinMap

/-- Defining formula for `LieYamaguti.wedgePairBil`. -/
theorem wedgePairBil_def :
    wedgePairBil R G = (exteriorPower.ιMulti R 2).toMultilinearMap.toBilinMap := by rfl
/-- Evaluating `wedgePairBil R G x y` yields `wedgePair R x y`. -/
@[simp, grind =] theorem wedgePairBil_apply (x y : G) : wedgePairBil R G x y = wedgePair R x y :=
  MultilinearMap.toBilinMap_apply (exteriorPower.ιMulti R 2).toMultilinearMap x y
/-- Diagonal vanishing `x ∧ x = 0` of `LieYamaguti.wedgePair`. -/
@[simp] theorem wedgePair_self (x : G) : wedgePair R x x = 0 := by
  have h := AlternatingMap.isAlt_toBilinMap (exteriorPower.ιMulti R 2) x
  rwa [← wedgePairBil_def, wedgePairBil_apply] at h
/-- Left additivity of `LieYamaguti.wedgePair`. -/
@[simp] theorem wedgePair_add_left (x₁ x₂ y : G) :
    wedgePair R (x₁ + x₂) y = wedgePair R x₁ y + wedgePair R x₂ y := by
  simpa only [wedgePairBil_apply] using LinearMap.map_add₂ (wedgePairBil R G) x₁ x₂ y
/-- Right additivity of `LieYamaguti.wedgePair`. -/
@[simp] theorem wedgePair_add_right (x y₁ y₂ : G) :
    wedgePair R x (y₁ + y₂) = wedgePair R x y₁ + wedgePair R x y₂ := by
  simpa only [wedgePairBil_apply] using map_add (wedgePairBil R G x) y₁ y₂
/-- Left scalar linearity of `LieYamaguti.wedgePair`. -/
@[simp] theorem wedgePair_smul_left (r : R) (x y : G) :
    wedgePair R (r • x) y = r • wedgePair R x y := by
  simpa only [wedgePairBil_apply] using LinearMap.map_smul₂ (wedgePairBil R G) r x y
/-- Right scalar linearity of `LieYamaguti.wedgePair`. -/
@[simp] theorem wedgePair_smul_right (r : R) (x y : G) :
    wedgePair R x (r • y) = r • wedgePair R x y := by
  simpa only [wedgePairBil_apply] using map_smul (wedgePairBil R G x) r y
/-- Skew-symmetry `y ∧ x = -(x ∧ y)` of `LieYamaguti.wedgePair`. -/
theorem wedgePair_swap (x y : G) : wedgePair R y x = -wedgePair R x y := by
  have h := wedgePair_self R (x + y)
  rw [wedgePair_add_left, wedgePair_add_right, wedgePair_add_right, wedgePair_self,
    wedgePair_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

variable {R}

section LiftWedgePair

variable {M : Type w} [AddCommGroup M] [Module R M]

/-- Universal lift of an alternating `R`-bilinear map `B : G →ₗ[R] G →ₗ[R] M` (`∀ x, B x x = 0`)
to an `R`-linear map `⋀[R]^2 G →ₗ[R] M`. -/
noncomputable def liftWedgePair (B : G →ₗ[R] G →ₗ[R] M) (hB : ∀ x : G, B x x = 0) :
    ⋀[R]^2 G →ₗ[R] M :=
  exteriorPower.alternatingMapLinearEquiv (LinearMap.IsAlt.toAlternatingMap (show B.IsAlt from hB))
/-- Defining formula for `LieYamaguti.liftWedgePair`. -/
theorem liftWedgePair_def (B : G →ₗ[R] G →ₗ[R] M) (hB : ∀ x : G, B x x = 0) :
    liftWedgePair B hB = exteriorPower.alternatingMapLinearEquiv
      (LinearMap.IsAlt.toAlternatingMap (show B.IsAlt from hB)) := by rfl
/-- Evaluating `liftWedgePair B hB` on `wedgePair R x y` recovers `B x y`. -/
@[simp, grind =] theorem liftWedgePair_wedgePair (B : G →ₗ[R] G →ₗ[R] M)
    (hB : ∀ x : G, B x x = 0) (x y : G) : liftWedgePair B hB (wedgePair R x y) = B x y := by
  simp [liftWedgePair, wedgePair]
/-- Linear extensionality on `⋀[R]^2 G` via elementary exterior pairs `wedgePair`. -/
theorem linearMap_ext_wedgePair {f g : ⋀[R]^2 G →ₗ[R] M}
    (h : ∀ x y : G, f (wedgePair R x y) = g (wedgePair R x y)) : f = g := by
  apply exteriorPower.linearMap_ext; ext v
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    ← FinVec.etaExpand_eq v]
  exact h (v 0) (v 1)
/-- Bilinear extensionality on `⋀[R]^2 G` via elementary exterior pairs `wedgePair`. -/
theorem linearMap_ext₂_wedgePair {F H : ⋀[R]^2 G →ₗ[R] ⋀[R]^2 G →ₗ[R] M}
    (h : ∀ x₁ y₁ x₂ y₂ : G,
      F (wedgePair R x₁ y₁) (wedgePair R x₂ y₂) = H (wedgePair R x₁ y₁) (wedgePair R x₂ y₂)) :
    F = H :=
  linearMap_ext_wedgePair fun x₁ y₁ ↦ linearMap_ext_wedgePair fun x₂ y₂ ↦ h x₁ y₁ x₂ y₂
/-- Uniqueness of the `R`-linear map out of `⋀[R]^2 G` taking prescribed values on `wedgePair`. -/
theorem liftWedgePair_unique {B : G →ₗ[R] G →ₗ[R] M} {hB : ∀ x : G, B x x = 0}
    {f : ⋀[R]^2 G →ₗ[R] M} (hf : ∀ x y : G, f (wedgePair R x y) = B x y) :
    f = liftWedgePair B hB :=
  linearMap_ext_wedgePair fun x y ↦ (hf x y).trans (liftWedgePair_wedgePair B hB x y).symm

end LiftWedgePair

end WedgePair

/-- Wrapper on the exterior square `⋀[R]^2 G` of a Lie-Yamaguti algebra `LY : Algebra R G`,
carrying the fundamental left Leibniz `R`-algebra structure generated by inner ternary derivations
when `2` is invertible in `R`. -/
@[ext]
structure LeftLeibnizWedge {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : Algebra R G) : Type (max u v) where
  /-- Underlying element of the second exterior power `⋀[R]^2 G`. -/
  val : ⋀[R]^2 G

namespace LeftLeibnizWedge

section ModuleInstances

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
variable {LY : Algebra R G}

/-- Elementary generator `x ∧ y` inside `LeftLeibnizWedge LY`. -/
def mkPair (LY : Algebra R G) (x y : G) : LeftLeibnizWedge LY := ⟨wedgePair R x y⟩
/-- Additive commutative group structure on `LeftLeibnizWedge LY` transferred from `⋀[R]^2 G`. -/
instance instAddCommGroup : AddCommGroup (LeftLeibnizWedge LY) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    LeftLeibnizWedge LY ≃ ⋀[R]^2 G).addCommGroup
/-- Inhabited instance on `LeftLeibnizWedge LY` via `0`. -/
instance instInhabited : Inhabited (LeftLeibnizWedge LY) := ⟨0⟩
/-- `R`-module structure on `LeftLeibnizWedge LY` transferred from `⋀[R]^2 G`. -/
instance instModule : Module R (LeftLeibnizWedge LY) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : LeftLeibnizWedge LY ≃+ ⋀[R]^2 G).module R

/-- Underlying exterior element of `0 : LeftLeibnizWedge LY`. -/
@[simp] theorem zero_val : (0 : LeftLeibnizWedge LY).val = 0 := by rfl
/-- Underlying exterior element of `X + Y` in `LeftLeibnizWedge LY`. -/
@[simp] theorem add_val (X Y : LeftLeibnizWedge LY) : (X + Y).val = X.val + Y.val := by rfl
/-- Underlying exterior element of `-X` in `LeftLeibnizWedge LY`. -/
@[simp] theorem neg_val (X : LeftLeibnizWedge LY) : (-X).val = -X.val := by rfl
/-- Underlying exterior element of `X - Y` in `LeftLeibnizWedge LY`. -/
@[simp] theorem sub_val (X Y : LeftLeibnizWedge LY) : (X - Y).val = X.val - Y.val := by rfl
/-- Underlying exterior element of `r • X` in `LeftLeibnizWedge LY`. -/
@[simp] theorem smul_val (r : R) (X : LeftLeibnizWedge LY) : (r • X).val = r • X.val := by rfl

/-- Canonical `R`-linear equivalence `LeftLeibnizWedge LY ≃ₗ[R] ⋀[R]^2 G`. -/
def linearEquiv (LY : Algebra R G) : LeftLeibnizWedge LY ≃ₗ[R] ⋀[R]^2 G :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- `LeftLeibnizWedge.mkPair LY` bundled as an `R`-bilinear map. -/
def mkPairBil (LY : Algebra R G) : G →ₗ[R] G →ₗ[R] LeftLeibnizWedge LY :=
  LinearMap.compr₂ (wedgePairBil R G) (linearEquiv LY).symm.toLinearMap
/-- Evaluating `linearEquiv LY` returns the underlying exterior element `X.val`. -/
@[simp] theorem linearEquiv_apply (X : LeftLeibnizWedge LY) : linearEquiv LY X = X.val := by rfl
/-- Evaluating `(linearEquiv LY).symm` wraps an exterior element into `LeftLeibnizWedge LY`. -/
@[simp] theorem linearEquiv_symm_apply (w : ⋀[R]^2 G) : (linearEquiv LY).symm w = ⟨w⟩ := by rfl
/-- The underlying exterior element of `mkPair LY x y` is `wedgePair R x y`. -/
@[simp] theorem mkPair_val (x y : G) : (mkPair LY x y).val = wedgePair R x y := by rfl
/-- Evaluating `mkPairBil LY x y` recovers `mkPair LY x y`. -/
@[simp, grind =] theorem mkPairBil_apply (x y : G) : mkPairBil LY x y = mkPair LY x y := by
  simp [mkPairBil, mkPair]
/-- Diagonal vanishing `mkPair LY x x = 0`. -/
@[simp] theorem mkPair_self (x : G) : mkPair LY x x = 0 := LeftLeibnizWedge.ext (wedgePair_self R x)
/-- Skew-symmetry `mkPair LY y x = -mkPair LY x y`. -/
theorem mkPair_swap (x y : G) : mkPair LY y x = -mkPair LY x y :=
  LeftLeibnizWedge.ext (wedgePair_swap R x y)
/-- Left additivity of `mkPair LY`. -/
@[simp] theorem mkPair_add_left (x₁ x₂ y : G) :
    mkPair LY (x₁ + x₂) y = mkPair LY x₁ y + mkPair LY x₂ y :=
  LeftLeibnizWedge.ext (wedgePair_add_left R x₁ x₂ y)
/-- Right additivity of `mkPair LY`. -/
@[simp] theorem mkPair_add_right (x y₁ y₂ : G) :
    mkPair LY x (y₁ + y₂) = mkPair LY x y₁ + mkPair LY x y₂ :=
  LeftLeibnizWedge.ext (wedgePair_add_right R x y₁ y₂)
/-- Left scalar linearity of `mkPair LY`. -/
@[simp] theorem mkPair_smul_left (r : R) (x y : G) : mkPair LY (r • x) y = r • mkPair LY x y :=
  LeftLeibnizWedge.ext (wedgePair_smul_left R r x y)
/-- Right scalar linearity of `mkPair LY`. -/
@[simp] theorem mkPair_smul_right (r : R) (x y : G) : mkPair LY x (r • y) = r • mkPair LY x y :=
  LeftLeibnizWedge.ext (wedgePair_smul_right R r x y)

/-- Universal lift of an alternating `R`-bilinear map `B : G →ₗ[R] G →ₗ[R] M` to an `R`-linear map
out of `LeftLeibnizWedge LY`. -/
noncomputable def liftPair (LY : Algebra R G) {M : Type w} [AddCommGroup M] [Module R M]
    (B : G →ₗ[R] G →ₗ[R] M) (hB : ∀ x : G, B x x = 0) : LeftLeibnizWedge LY →ₗ[R] M :=
  (liftWedgePair B hB).comp (linearEquiv LY).toLinearMap
/-- Defining formula for `LeftLeibnizWedge.liftPair`. -/
theorem liftPair_def (LY : Algebra R G) {M : Type w} [AddCommGroup M] [Module R M]
    (B : G →ₗ[R] G →ₗ[R] M) (hB : ∀ x : G, B x x = 0) :
    liftPair LY B hB = (liftWedgePair B hB).comp (linearEquiv LY).toLinearMap := by rfl
/-- Evaluating `liftPair LY B hB` on `mkPair LY x y` recovers `B x y`. -/
@[simp, grind =] theorem liftPair_mkPair {M : Type w} [AddCommGroup M] [Module R M]
    (B : G →ₗ[R] G →ₗ[R] M) (hB : ∀ x : G, B x x = 0) (x y : G) :
    liftPair LY B hB (mkPair LY x y) = B x y := liftWedgePair_wedgePair B hB x y
/-- Extensionality of `R`-linear maps out of `LeftLeibnizWedge LY` on elementary pairs `mkPair`. -/
theorem linearMap_ext_mkPair {M : Type w} [AddCommGroup M] [Module R M]
    {f g : LeftLeibnizWedge LY →ₗ[R] M}
    (h : ∀ x y : G, f (mkPair LY x y) = g (mkPair LY x y)) : f = g := by
  have hw : f.comp (linearEquiv LY).symm.toLinearMap =
      g.comp (linearEquiv LY).symm.toLinearMap := linearMap_ext_wedgePair fun x y ↦ h x y
  ext ⟨w⟩; exact DFunLike.congr_fun hw w
/-- Bilinear extensionality on `LeftLeibnizWedge LY` on generator pairs `mkPair`. -/
theorem linearMap_ext₂_mkPair {M : Type w} [AddCommGroup M] [Module R M]
    {F H : LeftLeibnizWedge LY →ₗ[R] LeftLeibnizWedge LY →ₗ[R] M}
    (h : ∀ x₁ y₁ x₂ y₂ : G,
      F (mkPair LY x₁ y₁) (mkPair LY x₂ y₂) = H (mkPair LY x₁ y₁) (mkPair LY x₂ y₂)) : F = H :=
  linearMap_ext_mkPair fun x₁ y₁ ↦ linearMap_ext_mkPair fun x₂ y₂ ↦ h x₁ y₁ x₂ y₂

/-- Canonical `R`-linear equivalence transferring `n`-multilinear maps on `LeftLeibnizWedge LY`
to `n`-multilinear maps on `⋀[R]^2 G`. -/
def multilinearEquiv (LY : Algebra R G) (n : ℕ) (M : Type w) [AddCommGroup M] [Module R M] :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) M ≃ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ ⋀[R]^2 G) M where
  toFun f := f.compLinearMap fun _ ↦ (linearEquiv LY).symm.toLinearMap
  invFun g := g.compLinearMap fun _ ↦ (linearEquiv LY).toLinearMap
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

/-- Evaluating `multilinearEquiv LY n M f` wraps each coordinate into `LeftLeibnizWedge`. -/
@[simp] theorem multilinearEquiv_apply (LY : Algebra R G) (n : ℕ) {M : Type w}
    [AddCommGroup M] [Module R M]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) M)
    (w : Fin n → ⋀[R]^2 G) : multilinearEquiv LY n M f w = f (fun i ↦ ⟨w i⟩) := by rfl
/-- Evaluating `(multilinearEquiv LY n M).symm g` applies `g` to `fun i ↦ (X i).val`. -/
@[simp] theorem multilinearEquiv_symm_apply (LY : Algebra R G) (n : ℕ) {M : Type w}
    [AddCommGroup M] [Module R M]
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ ⋀[R]^2 G) M)
    (X : Fin n → LeftLeibnizWedge LY) :
    (multilinearEquiv LY n M).symm g X = g (fun i ↦ (X i).val) := by rfl

/-- Derivation-like extension of an `R`-linear endomorphism `D : Module.End R G` to
`LeftLeibnizWedge LY`, sending `x ∧ y ↦ D x ∧ y + x ∧ D y`. -/
noncomputable def endExtension (LY : Algebra R G) :
    Module.End R G →ₗ[R] Module.End R (LeftLeibnizWedge LY) where
  toFun D :=
    liftPair LY ((mkPairBil LY).comp D + (mkPairBil LY).compl₂ D) fun z ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, mkPairBil_apply]
      rw [mkPair_swap z (D z), neg_add_cancel]
  map_add' _ _ := linearMap_ext_mkPair fun _ _ ↦ by simp; abel
  map_smul' _ _ := linearMap_ext_mkPair fun _ _ ↦ by simp [smul_add]
/-- Evaluating `endExtension LY D` on `mkPair LY x y` yields `D x ∧ y + x ∧ D y`. -/
@[simp, grind =] theorem endExtension_mkPair (D : Module.End R G) (x y : G) :
    endExtension LY D (mkPair LY x y) = mkPair LY (D x) y + mkPair LY x (D y) := by
  simp [endExtension]

end ModuleInstances

section LeibnizStructure

variable {R : Type u} {G : Type v} [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G] [Module R G] {LY : Algebra R G}

/-- Underlying `R`-bilinear bracket operator on `LeftLeibnizWedge LY`. -/
noncomputable def innerBracketBil (LY : Algebra R G) :
    LeftLeibnizWedge LY →ₗ[R] LeftLeibnizWedge LY →ₗ[R] LeftLeibnizWedge LY :=
  liftPair LY (LinearMap.compr₂ LY.triple (endExtension LY)) fun x ↦ by
    have h0 : LY.triple x x = 0 := by ext z; simp
    simp [h0]
/-- Evaluating `innerBracketBil LY` on generator pairs yields the ternary derivation action. -/
@[simp] theorem innerBracketBil_mkPair (x₁ y₁ x₂ y₂ : G) :
    innerBracketBil LY (mkPair LY x₁ y₁) (mkPair LY x₂ y₂) =
      mkPair LY (LY.triple x₁ y₁ x₂) y₂ + mkPair LY x₂ (LY.triple x₁ y₁ y₂) := by
  simp [innerBracketBil]
/-- Bracket instance on `LeftLeibnizWedge LY`. -/
noncomputable instance instBracket : Bracket (LeftLeibnizWedge LY) (LeftLeibnizWedge LY) where
  bracket X Y := innerBracketBil LY X Y

/-- Fundamental left Leibniz ring structure on `LeftLeibnizWedge LY`, with bracket
`⁅x₁ ∧ y₁, x₂ ∧ y₂⁆ = {x₁, y₁, x₂} ∧ y₂ + x₂ ∧ {x₁, y₁, y₂}`. -/
noncomputable instance instLeftLeibnizRing : LeftLeibnizRing (LeftLeibnizWedge LY) where
  add_lie X Y Z := LinearMap.map_add₂ (innerBracketBil LY) X Y Z
  lie_add X Y Z := map_add (innerBracketBil LY X) Y Z
  leibniz_lie X Y Z := by
    let lhs := LinearMap.mk₂ R
      (fun A B : LeftLeibnizWedge LY ↦ (innerBracketBil LY A).comp (innerBracketBil LY B))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    let rhs := LinearMap.mk₂ R
      (fun A B : LeftLeibnizWedge LY ↦ innerBracketBil LY (innerBracketBil LY A B) +
        (innerBracketBil LY B).comp (innerBracketBil LY A))
      (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])
      (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])
    have hEq : lhs = rhs :=
      linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ linearMap_ext_mkPair fun x₃ y₃ ↦ by
        simp only [lhs, rhs, LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
          map_add, innerBracketBil_mkPair, LY.triple_triple x₁ y₁ x₂ y₂ x₃,
          LY.triple_triple x₁ y₁ x₂ y₂ y₃, mkPair_add_left, mkPair_add_right]; abel
    exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y) Z

/-- Fundamental left Leibniz `R`-algebra structure on `LeftLeibnizWedge LY`. -/
noncomputable instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (LeftLeibnizWedge LY) where
  smul_lie r X Y := LinearMap.map_smul₂ (innerBracketBil LY) r X Y
  lie_smul r X Y := map_smul (innerBracketBil LY X) r Y
/-- Explicit formula for the left Leibniz bracket on elementary pairs in `LeftLeibnizWedge LY`. -/
@[simp, grind =] theorem lie_mkPair (x₁ y₁ x₂ y₂ : G) :
    ⁅mkPair LY x₁ y₁, mkPair LY x₂ y₂⁆ =
      mkPair LY (LY.triple x₁ y₁ x₂) y₂ + mkPair LY x₂ (LY.triple x₁ y₁ y₂) :=
  innerBracketBil_mkPair x₁ y₁ x₂ y₂

end LeibnizStructure

end LeftLeibnizWedge

/-! ### 3. Functoriality on `LeftLeibnizWedge` and lifted inner derivations -/

namespace Hom

section Functoriality

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} {G₃ : Type v₁}
variable [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
variable [AddCommGroup G₃] [Module R G₃]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂} {LY₃ : Algebra R G₃}

omit [Invertible (2 : R)] in
private lemma map_wedge_mkPair (φ : Hom LY₁ LY₂) (x y : G₁) :
    ((LeftLeibnizWedge.linearEquiv LY₂).symm.toLinearMap ∘ₗ
        exteriorPower.map 2 φ.toLinearMap ∘ₗ
        (LeftLeibnizWedge.linearEquiv LY₁).toLinearMap) (LeftLeibnizWedge.mkPair LY₁ x y) =
      LeftLeibnizWedge.mkPair LY₂ (φ x) (φ y) := by
  apply LeftLeibnizWedge.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LeftLeibnizWedge.linearEquiv_apply,
    LeftLeibnizWedge.linearEquiv_symm_apply, LeftLeibnizWedge.mkPair_val, wedgePair_def,
    exteriorPower.map_apply_ιMulti, Hom.coe_toLinearMap]
  exact congrArg (exteriorPower.ιMulti R 2) (FinVec.map_eq (⇑φ) ![x, y]).symm

/-- Induced left Leibniz `R`-algebra homomorphism `LeftLeibnizWedge LY₁ → LeftLeibnizWedge LY₂`
associated to a Lie-Yamaguti homomorphism `φ : Hom LY₁ LY₂`. -/
noncomputable def mapLeftLeibnizWedge (φ : Hom LY₁ LY₂) :
    LeibnizHom R (LeftLeibnizWedge LY₁) (LeftLeibnizWedge LY₂) where
  toLinearMap :=
    (LeftLeibnizWedge.linearEquiv LY₂).symm.toLinearMap ∘ₗ
      exteriorPower.map 2 φ.toLinearMap ∘ₗ (LeftLeibnizWedge.linearEquiv LY₁).toLinearMap
  map_lie' X Y := by
    let f := (LeftLeibnizWedge.linearEquiv LY₂).symm.toLinearMap ∘ₗ
      exteriorPower.map 2 φ.toLinearMap ∘ₗ (LeftLeibnizWedge.linearEquiv LY₁).toLinearMap
    have hf : ∀ x y : G₁, f (LeftLeibnizWedge.mkPair LY₁ x y) =
        LeftLeibnizWedge.mkPair LY₂ (φ x) (φ y) := map_wedge_mkPair φ
    have hEq : LinearMap.compr₂ (LeftLeibnizAlgebra.bracketBil R _) f =
        ((LeftLeibnizAlgebra.bracketBil R _).comp f).compl₂ f :=
      LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by simp [hf]
    exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

/-- Action of `φ.mapLeftLeibnizWedge` on elementary pairs `mkPair LY₁ x y`. -/
@[simp, grind =] theorem mapLeftLeibnizWedge_mkPair (φ : Hom LY₁ LY₂) (x y : G₁) :
    φ.mapLeftLeibnizWedge (LeftLeibnizWedge.mkPair LY₁ x y) =
      LeftLeibnizWedge.mkPair LY₂ (φ x) (φ y) := map_wedge_mkPair φ x y
/-- Functoriality on identity morphisms for `Hom.mapLeftLeibnizWedge`. -/
@[simp] theorem mapLeftLeibnizWedge_id :
    (Hom.id : Hom LY₁ LY₁).mapLeftLeibnizWedge = LeibnizHom.id := by
  apply LeibnizHom.ext; intro X
  exact DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
    (f := (Hom.id : Hom LY₁ LY₁).mapLeftLeibnizWedge.toLinearMap)
    (g := (LeibnizHom.id : LeibnizHom R _ _).toLinearMap) fun _ _ ↦ by simp [Hom.id_apply]) X
/-- Functoriality on composition of morphisms for `Hom.mapLeftLeibnizWedge`. -/
@[simp] theorem mapLeftLeibnizWedge_comp (ψ : Hom LY₂ LY₃) (φ : Hom LY₁ LY₂) :
    (ψ.comp φ).mapLeftLeibnizWedge = ψ.mapLeftLeibnizWedge.comp φ.mapLeftLeibnizWedge := by
  apply LeibnizHom.ext; intro X
  exact DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
    (f := (ψ.comp φ).mapLeftLeibnizWedge.toLinearMap)
    (g := (ψ.mapLeftLeibnizWedge.comp φ.mapLeftLeibnizWedge).toLinearMap) fun _ _ ↦ by
      simp [Hom.comp_apply]) X

end Functoriality

end Hom

namespace Equiv

section Functoriality

variable {R : Type u} {G₁ : Type v} {G₂ : Type w} {G₃ : Type v₁}
variable [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G₁] [Module R G₁] [AddCommGroup G₂] [Module R G₂]
variable [AddCommGroup G₃] [Module R G₃]
variable {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂} {LY₃ : Algebra R G₃}

/-- Induced left Leibniz `R`-algebra equivalence `LeftLeibnizWedge LY₁ ≃ LeftLeibnizWedge LY₂`
associated to a Lie-Yamaguti equivalence `e : Equiv LY₁ LY₂`. -/
noncomputable def mapLeftLeibnizWedge (e : Equiv LY₁ LY₂) :
    LeibnizEquiv R (LeftLeibnizWedge LY₁) (LeftLeibnizWedge LY₂) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      e.toHom.mapLeftLeibnizWedge.toLinearMap e.symm.toHom.mapLeftLeibnizWedge.toLinearMap
      (LeftLeibnizWedge.linearMap_ext_mkPair fun x y ↦ by
        change e.toHom.mapLeftLeibnizWedge (e.symm.toHom.mapLeftLeibnizWedge _) = _; simp)
      (LeftLeibnizWedge.linearMap_ext_mkPair fun x y ↦ by
        change e.symm.toHom.mapLeftLeibnizWedge (e.toHom.mapLeftLeibnizWedge _) = _; simp)
  map_lie' := e.toHom.mapLeftLeibnizWedge.map_lie

/-- Action of `e.mapLeftLeibnizWedge` on elementary pairs `mkPair LY₁ x y`. -/
@[simp, grind =] theorem mapLeftLeibnizWedge_mkPair (e : Equiv LY₁ LY₂) (x y : G₁) :
    e.mapLeftLeibnizWedge (LeftLeibnizWedge.mkPair LY₁ x y) =
      LeftLeibnizWedge.mkPair LY₂ (e x) (e y) := by
  change e.toHom.mapLeftLeibnizWedge (LeftLeibnizWedge.mkPair LY₁ x y) = _; simp
/-- Functoriality on `Equiv.refl` for `Equiv.mapLeftLeibnizWedge`. -/
@[simp] theorem mapLeftLeibnizWedge_refl :
    (Equiv.refl : Equiv LY₁ LY₁).mapLeftLeibnizWedge = LeibnizEquiv.refl := by
  apply LeibnizEquiv.ext; intro X
  exact DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
    (f := (Equiv.refl : Equiv LY₁ LY₁).mapLeftLeibnizWedge.toLinearEquiv.toLinearMap)
    (g := (LeibnizEquiv.refl : LeibnizEquiv R _ _).toLinearEquiv.toLinearMap) fun _ _ ↦ by
      simp) X
/-- Functoriality on inverses for `Equiv.mapLeftLeibnizWedge`. -/
@[simp] theorem mapLeftLeibnizWedge_symm (e : Equiv LY₁ LY₂) :
    e.symm.mapLeftLeibnizWedge = e.mapLeftLeibnizWedge.symm := by
  apply LeibnizEquiv.ext; intro X
  exact DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
    (f := e.symm.mapLeftLeibnizWedge.toLinearEquiv.toLinearMap)
    (g := e.mapLeftLeibnizWedge.symm.toLinearEquiv.toLinearMap)
    fun _ _ ↦ e.mapLeftLeibnizWedge.injective (by simp)) X
/-- Functoriality on transitivity of equivalences for `Equiv.mapLeftLeibnizWedge`. -/
@[simp] theorem mapLeftLeibnizWedge_trans (e₁ : Equiv LY₁ LY₂) (e₂ : Equiv LY₂ LY₃) :
    (e₁.trans e₂).mapLeftLeibnizWedge = e₁.mapLeftLeibnizWedge.trans e₂.mapLeftLeibnizWedge := by
  apply LeibnizEquiv.ext; intro X
  exact DFunLike.congr_fun (LeftLeibnizWedge.linearMap_ext_mkPair
    (f := (e₁.trans e₂).mapLeftLeibnizWedge.toLinearEquiv.toLinearMap)
    (g := (e₁.mapLeftLeibnizWedge.trans e₂.mapLeftLeibnizWedge).toLinearEquiv.toLinearMap)
    fun _ _ ↦ by simp) X

end Functoriality

end Equiv

namespace Algebra

section LiftLeftDeriv

variable {R : Type u} {G : Type v} [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G] [Module R G]

/-- Universal lift of the ternary inner derivation `x ∧ y ↦ (z ↦ LY.triple x y z)` to an `R`-linear
map `LeftLeibnizWedge LY →ₗ[R] Module.End R G`. -/
noncomputable def liftLeftDeriv (LY : Algebra R G) :
    LeftLeibnizWedge LY →ₗ[R] Module.End R G :=
  LeftLeibnizWedge.liftPair LY LY.triple fun x ↦ by ext z; simp
/-- Defining formula for `Algebra.liftLeftDeriv`. -/
theorem liftLeftDeriv_def (LY : Algebra R G) :
    LY.liftLeftDeriv = LeftLeibnizWedge.liftPair LY LY.triple (fun x ↦ by ext z; simp) := by rfl
/-- Evaluating `LY.liftLeftDeriv` on `mkPair LY x y` recovers `LY.triple x y`. -/
@[simp, grind =] theorem liftLeftDeriv_mkPair (LY : Algebra R G) (x y z : G) :
    LY.liftLeftDeriv (LeftLeibnizWedge.mkPair LY x y) z = LY.triple x y z := by
  simp [liftLeftDeriv]

/-- `LY.liftLeftDeriv` carries the left Leibniz bracket on `LeftLeibnizWedge LY` to the
endomorphism commutator on `Module.End R G`. -/
theorem liftLeftDeriv_lie (LY : Algebra R G) (X Y : LeftLeibnizWedge LY) :
    LY.liftLeftDeriv ⁅X, Y⁆ =
      LY.liftLeftDeriv X ∘ₗ LY.liftLeftDeriv Y - LY.liftLeftDeriv Y ∘ₗ LY.liftLeftDeriv X := by
  let rhs := LinearMap.mk₂ R
    (fun A B : LeftLeibnizWedge LY ↦
      LY.liftLeftDeriv A ∘ₗ LY.liftLeftDeriv B - LY.liftLeftDeriv B ∘ₗ LY.liftLeftDeriv A)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
  have hEq : LinearMap.compr₂ (LeftLeibnizAlgebra.bracketBil R _) LY.liftLeftDeriv = rhs :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by
      ext z
      simp only [rhs, LinearMap.compr₂_apply, LeftLeibnizAlgebra.bracketBil_apply,
        LeftLeibnizWedge.lie_mkPair, map_add, LinearMap.add_apply, liftLeftDeriv_mkPair,
        LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LY.triple_triple x₁ y₁ x₂ y₂ z]; abel
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

end LiftLeftDeriv

end Algebra

/-! ### 4. Induced Leibniz bimodules `antiBimodule` and `homBimodule` and coupling morphism -/

namespace Representation

section InducedBimodules

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LY : Algebra R G}

/-- Symmetrized action operator `S(φ, x ∧ y)(z) = θ(x, z)(φ y) - θ(y, z)(φ x)` on `G →ₗ[R] V`. -/
noncomputable def homSymActMap (rep : Representation LY V) :
    (G →ₗ[R] V) →ₗ[R] LeftLeibnizWedge LY →ₗ[R] (G →ₗ[R] V) where
  toFun φ :=
    LeftLeibnizWedge.liftPair LY
      (LinearMap.mk₂ R
        (fun x y ↦
          { toFun := fun z ↦ rep.theta x z (φ y) - rep.theta y z (φ x)
            map_add' := fun _ _ ↦ by simp; abel
            map_smul' := fun _ _ ↦ by simp [smul_sub] })
        (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
        (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub]))
      (fun x ↦ by ext z; simp)
  map_add' _ _ := LeftLeibnizWedge.linearMap_ext_mkPair fun _ _ ↦ by ext; simp; abel
  map_smul' _ _ := LeftLeibnizWedge.linearMap_ext_mkPair fun _ _ ↦ by ext; simp [smul_sub]
/-- Evaluating `rep.homSymActMap φ (mkPair LY x y) z` gives `θ(x, z)(φ y) - θ(y, z)(φ x)`. -/
@[simp] theorem homSymActMap_mkPair (rep : Representation LY V) (φ : G →ₗ[R] V) (x y z : G) :
    rep.homSymActMap φ (LeftLeibnizWedge.mkPair LY x y) z =
      rep.theta x z (φ y) - rep.theta y z (φ x) := by simp [homSymActMap]

variable [Invertible (2 : R)]

/-- Universal lift of `rep.derivOp : G →ₗ[R] G →ₗ[R] Module.End R V` to an `R`-linear operator map
`LeftLeibnizWedge LY →ₗ[R] Module.End R V`. -/
noncomputable def liftDerivOp (rep : Representation LY V) :
    LeftLeibnizWedge LY →ₗ[R] Module.End R V :=
  LeftLeibnizWedge.liftPair LY rep.derivOp rep.derivOp_self
/-- Defining formula for `Representation.liftDerivOp`. -/
theorem liftDerivOp_def (rep : Representation LY V) :
    rep.liftDerivOp = LeftLeibnizWedge.liftPair LY rep.derivOp rep.derivOp_self := by rfl
/-- Evaluating `rep.liftDerivOp` on `mkPair LY x y` recovers `rep.derivOp x y`. -/
@[simp, grind =] theorem liftDerivOp_mkPair (rep : Representation LY V) (x y : G) :
    rep.liftDerivOp (LeftLeibnizWedge.mkPair LY x y) = rep.derivOp x y :=
  LeftLeibnizWedge.liftPair_mkPair rep.derivOp rep.derivOp_self x y

/-- `rep.liftDerivOp` intertwines the left Leibniz bracket on `LeftLeibnizWedge LY` with the
endomorphism commutator on `V`. -/
theorem liftDerivOp_lie (rep : Representation LY V) (X Y : LeftLeibnizWedge LY) :
    rep.liftDerivOp ⁅X, Y⁆ =
      rep.liftDerivOp X ∘ₗ rep.liftDerivOp Y - rep.liftDerivOp Y ∘ₗ rep.liftDerivOp X := by
  let rhs := LinearMap.mk₂ R
    (fun A B : LeftLeibnizWedge LY ↦
      rep.liftDerivOp A ∘ₗ rep.liftDerivOp B - rep.liftDerivOp B ∘ₗ rep.liftDerivOp A)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
  have hEq : LinearMap.compr₂ (LeftLeibnizAlgebra.bracketBil R _) rep.liftDerivOp = rhs :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun _ _ _ _ ↦ by simp [rhs, rep.derivOp_triple_add]
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

/-- Antisymmetric Leibniz bimodule structure on `V` over `LeftLeibnizWedge LY` induced by a
Lie-Yamaguti representation `rep`, with left action `rep.liftDerivOp` and vanishing right action. -/
noncomputable def antiBimodule (rep : Representation LY V) :
    LeibnizBimodule R (LeftLeibnizWedge LY) V where
  lact := rep.liftDerivOp
  ract := 0
  lact_lact X Y v := by
    have h := congrArg (fun f : Module.End R V ↦ f v) (rep.liftDerivOp_lie X Y)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h; rw [h]; abel
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

/-- The left action of `rep.antiBimodule` is `rep.liftDerivOp`. -/
@[simp] theorem antiBimodule_lact (rep : Representation LY V) :
    rep.antiBimodule.lact = rep.liftDerivOp := by rfl
/-- Explicit formula for the left action of `rep.antiBimodule` on elementary pairs `mkPair`. -/
@[grind =] theorem antiBimodule_lact_mkPair (rep : Representation LY V) (x y : G) (v : V) :
    rep.antiBimodule.lact (LeftLeibnizWedge.mkPair LY x y) v = rep.derivOp x y v := by simp
/-- The right action of `rep.antiBimodule` vanishes identically. -/
@[simp] theorem antiBimodule_ract (rep : Representation LY V) : rep.antiBimodule.ract = 0 := by rfl
/-- `rep.antiBimodule` is an antisymmetric Leibniz bimodule over `LeftLeibnizWedge LY`. -/
theorem isAntisymmetric_antiBimodule (rep : Representation LY V) :
    rep.antiBimodule.IsAntisymmetric := fun _ _ ↦ rfl

/-- Left `R`-bilinear action of `LeftLeibnizWedge LY` on `G →ₗ[R] V` by
`X · φ = rep.liftDerivOp X ∘ₗ φ - φ ∘ₗ LY.liftLeftDeriv X`. -/
noncomputable def homLactMap (rep : Representation LY V) :
    LeftLeibnizWedge LY →ₗ[R] (G →ₗ[R] V) →ₗ[R] (G →ₗ[R] V) :=
  LinearMap.mk₂ R (fun X φ ↦ rep.liftDerivOp X ∘ₗ φ - φ ∘ₗ LY.liftLeftDeriv X)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_sub])
/-- Evaluating `rep.homLactMap` on `mkPair LY x y` gives `D(x, y)(φ z) - φ {x, y, z}`. -/
@[simp] theorem homLactMap_mkPair (rep : Representation LY V) (x y : G) (φ : G →ₗ[R] V) (z : G) :
    rep.homLactMap (LeftLeibnizWedge.mkPair LY x y) φ z =
      rep.derivOp x y (φ z) - φ (LY.triple x y z) := by simp [homLactMap]

/-- Left-left Leibniz derivation identity for `rep.homLactMap`. -/
theorem homLactMap_lact (rep : Representation LY V)
    (X Y : LeftLeibnizWedge LY) (φ : G →ₗ[R] V) :
    rep.homLactMap X (rep.homLactMap Y φ) =
      rep.homLactMap ⁅X, Y⁆ φ + rep.homLactMap Y (rep.homLactMap X φ) := by
  ext z
  have hD := congrArg (fun f : Module.End R V ↦ f (φ z)) (rep.liftDerivOp_lie X Y)
  have hL := congrArg (fun f : Module.End R G ↦ φ (f z)) (LY.liftLeftDeriv_lie X Y)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hD hL
  simp only [homLactMap, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.add_apply, map_sub, hD, hL]; abel

/-- Mixed derivation identity between `rep.homLactMap` and `rep.homSymActMap`. -/
theorem homLactMap_homSymActMap (rep : Representation LY V)
    (X Y : LeftLeibnizWedge LY) (φ : G →ₗ[R] V) :
    rep.homLactMap X (rep.homSymActMap φ Y) =
      rep.homSymActMap (rep.homLactMap X φ) Y + rep.homSymActMap φ ⁅X, Y⁆ := by
  let lhs := LinearMap.mk₂ R
    (fun A B : LeftLeibnizWedge LY ↦ rep.homLactMap A (rep.homSymActMap φ B))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let rhs := LinearMap.mk₂ R
    (fun A B : LeftLeibnizWedge LY ↦
      rep.homSymActMap (rep.homLactMap A φ) B + rep.homSymActMap φ ⁅A, B⁆)
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun _ _ _ ↦ by ext; simp; abel) (fun _ _ _ ↦ by ext; simp [smul_add])
  have hEq : lhs = rhs :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by
      ext z
      have hm1 := eq_sub_of_add_eq
        (congrArg (fun f : Module.End R V ↦ f (φ y₂)) (rep.r6 x₁ y₁ x₂ z).symm)
      have hm2 := eq_sub_of_add_eq
        (congrArg (fun f : Module.End R V ↦ f (φ x₂)) (rep.r6 x₁ y₁ y₂ z).symm)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hm1 hm2
      simp only [lhs, rhs, LinearMap.mk₂_apply, LinearMap.add_apply, LeftLeibnizWedge.lie_mkPair,
        map_add, homLactMap_mkPair, homSymActMap_mkPair, map_sub, hm1, hm2]; abel
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

/-- Right-annihilation identity `homSymAct (homSymAct φ X) Y = homLact Y (homSymAct φ X)`. -/
theorem homSymActMap_homSymActMap (rep : Representation LY V)
    (X Y : LeftLeibnizWedge LY) (φ : G →ₗ[R] V) :
    rep.homSymActMap (rep.homSymActMap φ X) Y = rep.homLactMap Y (rep.homSymActMap φ X) := by
  have hEq : rep.homSymActMap ∘ₗ rep.homSymActMap φ =
      rep.homLactMap.flip ∘ₗ rep.homSymActMap φ :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by
      ext z
      have hr1 := congrArg (fun f : Module.End R V ↦ f (φ y₁)) (rep.r7 x₁ x₂ y₂ z)
      have hr2 := congrArg (fun f : Module.End R V ↦ f (φ x₁)) (rep.r7 y₁ x₂ y₂ z)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hr1 hr2
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, homSymActMap_mkPair,
        homLactMap_mkPair, map_sub, hr1, hr2]; abel
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

/-- Leibniz bimodule structure on `G →ₗ[R] V` over `LeftLeibnizWedge LY` induced by a
Lie-Yamaguti representation `rep`, governing the second component `δ_II` of Yamaguti's coboundary
operator in all degrees. -/
noncomputable def homBimodule (rep : Representation LY V) :
    LeibnizBimodule R (LeftLeibnizWedge LY) (G →ₗ[R] V) where
  lact := rep.homLactMap
  ract := rep.homSymActMap - rep.homLactMap.flip
  lact_lact := rep.homLactMap_lact
  lact_ract X Y φ := by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, map_sub,
      rep.homLactMap_homSymActMap X Y φ, rep.homLactMap_lact X Y φ]; abel
  ract_lie X Y φ := by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, map_sub,
      rep.homSymActMap_homSymActMap X Y φ, rep.homLactMap_homSymActMap X Y φ,
      rep.homLactMap_lact X Y φ]; abel

/-- Explicit formula for the left action of `rep.homBimodule` on elementary pairs `mkPair`. -/
@[simp, grind =] theorem homBimodule_lact_mkPair (rep : Representation LY V)
    (x y : G) (φ : G →ₗ[R] V) (z : G) :
    rep.homBimodule.lact (LeftLeibnizWedge.mkPair LY x y) φ z =
      rep.derivOp x y (φ z) - φ (LY.triple x y z) := rep.homLactMap_mkPair x y φ z
/-- Explicit formula for the right action of `rep.homBimodule` on elementary pairs `mkPair`. -/
@[simp, grind =] theorem homBimodule_ract_mkPair (rep : Representation LY V)
    (φ : G →ₗ[R] V) (x y z : G) :
    rep.homBimodule.ract φ (LeftLeibnizWedge.mkPair LY x y) z =
      rep.theta x z (φ y) - rep.theta y z (φ x) - rep.derivOp x y (φ z) +
        φ (LY.triple x y z) := by
  simp only [homBimodule, LinearMap.sub_apply, LinearMap.flip_apply, homSymActMap_mkPair,
    homLactMap_mkPair]; abel
/-- Symmetrized action `(lact (x ∧ y) φ + ract φ (x ∧ y)) z = θ(x, z)(φ y) - θ(y, z)(φ x)` on
`rep.homBimodule`. -/
theorem homBimodule_lact_add_ract_mkPair (rep : Representation LY V)
    (φ : G →ₗ[R] V) (x y z : G) :
    (rep.homBimodule.lact (LeftLeibnizWedge.mkPair LY x y) φ +
      rep.homBimodule.ract φ (LeftLeibnizWedge.mkPair LY x y)) z =
      rep.theta x z (φ y) - rep.theta y z (φ x) := by
  simp only [LinearMap.add_apply, homBimodule_lact_mkPair, homBimodule_ract_mkPair]; abel

end InducedBimodules

section Coupling

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LY : Algebra R G}

/-- Degree-zero coupling homomorphism `ν : (G →ₗ[R] V) →ₗ[R] (LeftLeibnizWedge LY →ₗ[R] V)`
sending `f` to `x ∧ y ↦ ρ(x)(f y) - ρ(y)(f x) - f [x, y]`. -/
noncomputable def coboundaryIZero (rep : Representation LY V) :
    (G →ₗ[R] V) →ₗ[R] (LeftLeibnizWedge LY →ₗ[R] V) where
  toFun f :=
    LeftLeibnizWedge.liftPair LY
      (LinearMap.mk₂ R (fun x y ↦ rep.rho x (f y) - rep.rho y (f x) - f (LY.bracket x y))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub]))
      (fun x ↦ by simp)
  map_add' _ _ := LeftLeibnizWedge.linearMap_ext_mkPair fun _ _ ↦ by simp; abel
  map_smul' _ _ := LeftLeibnizWedge.linearMap_ext_mkPair fun _ _ ↦ by simp [smul_sub]
/-- Evaluating `rep.coboundaryIZero f` on `mkPair LY x y` gives
`ρ(x)(f y) - ρ(y)(f x) - f [x, y]`. -/
@[simp, grind =] theorem coboundaryIZero_mkPair (rep : Representation LY V)
    (f : G →ₗ[R] V) (x y : G) :
    rep.coboundaryIZero f (LeftLeibnizWedge.mkPair LY x y) =
      rep.rho x (f y) - rep.rho y (f x) - f (LY.bracket x y) := by simp [coboundaryIZero]

/-- Left-action intertwining identity for `rep.coboundaryIZero`:
`ν(X · f)(Y) = X · (ν(f)(Y)) - ν(f)(⁅X, Y⁆)`. -/
theorem coboundaryIZero_lact (rep : Representation LY V)
    (X Y : LeftLeibnizWedge LY) (f : G →ₗ[R] V) :
    rep.coboundaryIZero (rep.homBimodule.lact X f) Y =
      rep.antiBimodule.lact X (rep.coboundaryIZero f Y) - rep.coboundaryIZero f ⁅X, Y⁆ := by
  let rhs := LinearMap.mk₂ R
    (fun A B : LeftLeibnizWedge LY ↦
      rep.antiBimodule.lact A (rep.coboundaryIZero f B) - rep.coboundaryIZero f ⁅A, B⁆)
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
  have hEq : rep.coboundaryIZero ∘ₗ rep.homBimodule.lact.flip f = rhs :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by
      have r1 := congrArg (fun g : Module.End R V ↦ g (f y₂)) (rep.r4 x₁ y₁ x₂).symm
      have r2 := congrArg (fun g : Module.End R V ↦ g (f x₂)) (rep.r4 x₁ y₁ y₂).symm
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at r1 r2
      simp only [rhs, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mk₂_apply,
        LeftLeibnizWedge.lie_mkPair, map_add, coboundaryIZero_mkPair, homBimodule_lact_mkPair,
        antiBimodule_lact_mkPair, map_sub, LY.triple_bracket_right x₁ y₁ x₂ y₂, r1, r2]; abel
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq X) Y

/-- `rep.coboundaryIZero` vanishes identically on all symmetrized action elements
`lact X f + ract f X` of `rep.homBimodule`. -/
@[simp] theorem coboundaryIZero_lact_add_ract (rep : Representation LY V)
    (X : LeftLeibnizWedge LY) (f : G →ₗ[R] V) :
    rep.coboundaryIZero (rep.homBimodule.lact X f + rep.homBimodule.ract f X) = 0 := by
  have hS : rep.homBimodule.lact X f + rep.homBimodule.ract f X = rep.homSymActMap f X := by
    simp [homBimodule]
  rw [hS]
  have hF : rep.coboundaryIZero ∘ₗ rep.homSymActMap f = 0 :=
    LeftLeibnizWedge.linearMap_ext₂_mkPair fun x₁ y₁ x₂ y₂ ↦ by
      have m1 := congrArg (fun g : Module.End R V ↦ g (f y₁)) (rep.r5 x₁ x₂ y₂)
      have m2 := congrArg (fun g : Module.End R V ↦ g (f x₁)) (rep.r5 y₁ x₂ y₂)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at m1 m2
      simp only [LinearMap.comp_apply, coboundaryIZero_mkPair, homSymActMap_mkPair,
        LinearMap.zero_apply, map_sub, m1, m2]; abel
  exact DFunLike.congr_fun hF X

/-- Right-action intertwining identity for `rep.coboundaryIZero`:
`ν(f · X)(Y) = ν(f)(⁅X, Y⁆) - X · (ν(f)(Y))`. -/
theorem coboundaryIZero_ract (rep : Representation LY V)
    (X Y : LeftLeibnizWedge LY) (f : G →ₗ[R] V) :
    rep.coboundaryIZero (rep.homBimodule.ract f X) Y =
      rep.coboundaryIZero f ⁅X, Y⁆ - rep.antiBimodule.lact X (rep.coboundaryIZero f Y) := by
  have h0 := DFunLike.congr_fun (rep.coboundaryIZero_lact_add_ract X f) Y
  rw [map_add, LinearMap.add_apply, LinearMap.zero_apply, rep.coboundaryIZero_lact] at h0
  apply eq_of_sub_eq_zero; convert h0 using 1; abel

/-- Degree-`n` cochain coupling operator
`Φ^n : CL^n(⋀^2 G; G →ₗ V) →ₗ[R] CL^{n+1}(⋀^2 G; V)` defined by
`(Φ^n g)(X_0, ..., X_n) = (-1)^n ν(g(X_0, ..., X_{n-1}))(X_n)`. -/
noncomputable def couplingMap (rep : Representation LY V) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) (G →ₗ[R] V) →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ LeftLeibnizWedge LY) V :=
  (-1 : ℤ) ^ n •
    { toFun := fun g ↦ MultilinearMap.uncurryRight (rep.coboundaryIZero.compMultilinearMap g)
      map_add' := fun _ _ ↦ by ext X; simp
      map_smul' := fun _ _ ↦ by ext X; simp }
/-- Evaluating `rep.couplingMap n g` at `X : Fin (n + 1) → LeftLeibnizWedge LY`. -/
@[simp, grind =] theorem couplingMap_apply (rep : Representation LY V) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) (G →ₗ[R] V))
    (X : Fin (n + 1) → LeftLeibnizWedge LY) :
    rep.couplingMap n g X =
      (-1 : ℤ) ^ n • rep.coboundaryIZero (g (Fin.init X)) (X (Fin.last n)) := by
  simp [couplingMap]

/-- Left insertion `leibnizInterior` anticommutes with `rep.couplingMap`:
`ι_W (Φ^{n+1} g) = -Φ^n (ι_W g)`. -/
theorem leibnizInterior_couplingMap_succ (rep : Representation LY V) (n : ℕ)
    (W : LeftLeibnizWedge LY)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ LeftLeibnizWedge LY) (G →ₗ[R] V)) :
    LeibnizBimodule.leibnizInterior R W (rep.couplingMap (n + 1) g) =
      -rep.couplingMap n (LeibnizBimodule.leibnizInterior R W g) := by
  ext v
  have hinit : Fin.init (Fin.cons (α := fun _ ↦ LeftLeibnizWedge LY) W v) =
      Fin.cons W (Fin.init v) := by funext k; cases k using Fin.cases <;> rfl
  have hlast : (Fin.cons W v : Fin (n + 2) → _) (Fin.last (n + 1)) = v (Fin.last n) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hpow : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ, mul_neg_one]
  simp [hinit, hlast, hpow]

/-- Coadjoint Lie derivative equivariance of `rep.couplingMap`:
`θ^A_W (Φ^n g) = Φ^n (θ^H_W g)` in every degree `n ≥ 0`. -/
theorem coadjointLieDeriv_couplingMap (rep : Representation LY V) (n : ℕ)
    (W : LeftLeibnizWedge LY)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) (G →ₗ[R] V)) :
    rep.antiBimodule.coadjointLieDeriv (n + 1) W (rep.couplingMap n g) =
      rep.couplingMap n (rep.homBimodule.coadjointLieDeriv n W g) := by
  ext X; simp only [LeibnizBimodule.coadjointLieDeriv_apply, couplingMap_apply]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n,
      (-1 : ℤ) ^ n • rep.coboundaryIZero
        (g (Fin.init (Function.update X i.castSucc ⁅W, X i.castSucc⁆)))
        (Function.update X i.castSucc ⁅W, X i.castSucc⁆ (Fin.last n)) =
      (-1 : ℤ) ^ n • rep.coboundaryIZero
        (g (Function.update (Fin.init X) i ⁅W, Fin.init X i⁆)) (X (Fin.last n)) := fun i ↦ by
    rw [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm]; rfl
  have hlast :
      (-1 : ℤ) ^ n • rep.coboundaryIZero
        (g (Fin.init (Function.update X (Fin.last n) ⁅W, X (Fin.last n)⁆)))
        (Function.update X (Fin.last n) ⁅W, X (Fin.last n)⁆ (Fin.last n)) =
      (-1 : ℤ) ^ n • rep.coboundaryIZero (g (Fin.init X)) ⁅W, X (Fin.last n)⁆ := by
    rw [Fin.init_update_last, Function.update_self]
  rw [Finset.sum_congr rfl fun i _ ↦ hcast i, hlast, map_sub, map_sum, LinearMap.sub_apply,
    LinearMap.sum_apply, rep.coboundaryIZero_lact W (X (Fin.last n)) (g (Fin.init X)),
    map_zsmul, zsmul_sub, zsmul_sub, Finset.smul_sum]; abel

/-- Master Cartan anticommutation identity `δ_A^{n+1} (Φ^n g) + Φ^{n+1} (δ_H^n g) = 0` in all
degrees `n ≥ 0`. -/
theorem coboundary_couplingMap_add_couplingMap_coboundary (rep : Representation LY V) (n : ℕ) :
    ∀ g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ LeftLeibnizWedge LY) (G →ₗ[R] V),
      rep.antiBimodule.coboundary (n + 1) (rep.couplingMap n g) +
        rep.couplingMap (n + 1) (rep.homBimodule.coboundary n g) = 0 := by
  induction n with
  | zero =>
    intro g; ext (X : Fin 2 → _)
    have hinit0 : ∀ v : Fin 1 → LeftLeibnizWedge LY, Fin.init v = 0 := fun _ ↦ Subsingleton.elim _ _
    have hinit1 : Fin.init X = ![X 0] := by ext i; fin_cases i; rfl
    have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
    have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
    change rep.antiBimodule.coboundary 1 (rep.couplingMap 0 g) X +
      rep.couplingMap 1 (rep.homBimodule.coboundary 0 g) X = 0
    rw [rep.antiBimodule.coboundary_one_apply, couplingMap_apply, couplingMap_apply,
      couplingMap_apply, couplingMap_apply, hinit0, hinit0, hinit0, hinit1, hlast0, hlast1,
      rep.homBimodule.coboundary_zero_apply]
    simp only [antiBimodule_ract, LinearMap.zero_apply, add_zero, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, Matrix.cons_val_zero, map_neg, LinearMap.neg_apply, neg_neg,
      rep.coboundaryIZero_ract]; abel
  | succ n ih =>
    intro g; refine LeibnizBimodule.ext_of_leibnizInterior fun W ↦ ?_
    rw [map_add, map_zero, rep.antiBimodule.leibnizInterior_coboundary_succ,
      rep.leibnizInterior_couplingMap_succ, rep.leibnizInterior_couplingMap_succ,
      rep.homBimodule.leibnizInterior_coboundary_succ, map_neg, map_sub,
      rep.coadjointLieDeriv_couplingMap, sub_neg_eq_add]
    have hih := ih (LeibnizBimodule.leibnizInterior R W g)
    apply eq_of_sub_eq_zero; convert hih using 1; abel

end Coupling

end Representation

/-! ### 5. Yamaguti cochain complex, square-zero law, and Lie-Yamaguti cohomology -/

section CochainCarrier

variable (R : Type u) (G : Type v) (V : Type w) [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]

/-- Degree-`p` Yamaguti cochain module `C^p_{LieY}(G, V)`:
`C^0 = 0`, `C^1 ≃ₗ[R] (G →ₗ[R] V)`, and
`C^{n+2} = CL^{n+1}(⋀^2 G; V) × CL^{n+1}(⋀^2 G; G →ₗ[R] V)`. -/
@[expose] def Cochain : ℕ → Type (max u v w)
  | 0 => PUnit.{max u v w + 1}
  | 1 => ULift.{u} (G →ₗ[R] V)
  | n + 2 =>
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) (G →ₗ[R] V)

namespace Cochain

/-- Additive commutative group structure on `LieYamaguti.Cochain R G V p` in every degree `p`. -/
instance instAddCommGroup : (p : ℕ) → AddCommGroup (Cochain R G V p)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{max u v w + 1})
  | 1 => inferInstanceAs (AddCommGroup (ULift.{u} (G →ₗ[R] V)))
  | n + 2 => inferInstanceAs
      (AddCommGroup (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) (G →ₗ[R] V)))
/-- `R`-module structure on `LieYamaguti.Cochain R G V p` in every degree `p`. -/
instance instModule : (p : ℕ) → Module R (Cochain R G V p)
  | 0 => inferInstanceAs (Module R PUnit.{max u v w + 1})
  | 1 => inferInstanceAs (Module R (ULift.{u} (G →ₗ[R] V)))
  | n + 2 => inferInstanceAs
      (Module R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) (G →ₗ[R] V)))
/-- `Cochain R G V 0` is a subsingleton (the zero module). -/
instance instSubsingletonZero : Subsingleton (Cochain R G V 0) :=
  inferInstanceAs (Subsingleton PUnit.{max u v w + 1})
/-- Canonical `R`-linear identification `C^0_{LieY}(G, V) ≃ₗ[R] PUnit`. -/
def zeroEquiv : Cochain R G V 0 ≃ₗ[R] PUnit.{max u v w + 1} := .refl R PUnit.{max u v w + 1}
/-- Canonical `R`-linear identification `C^1_{LieY}(G, V) ≃ₗ[R] (G →ₗ[R] V)`. -/
def oneEquiv : Cochain R G V 1 ≃ₗ[R] (G →ₗ[R] V) := ULift.moduleEquiv
/-- Canonical `R`-linear identification
`C^{n+2}_{LieY}(G, V) ≃ₗ[R] CL^{n+1}(⋀^2 G; V) × CL^{n+1}(⋀^2 G; G →ₗ[R] V)`. -/
def succSuccEquiv (n : ℕ) :
    Cochain R G V (n + 2) ≃ₗ[R]
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ ⋀[R]^2 G) (G →ₗ[R] V)) :=
  LinearEquiv.refl R _

end Cochain

end CochainCarrier

namespace Representation

section YamagutiComplex

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Invertible (2 : R)]
variable [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LY : Algebra R G}

/-- Degree-`p` Yamaguti coboundary operator
`δ^p : Cochain R G V p →ₗ[R] Cochain R G V (p + 1)`. -/
noncomputable def coboundary (rep : Representation LY V) :
    (p : ℕ) → Cochain R G V p →ₗ[R] Cochain R G V (p + 1)
  | 0 => 0
  | 1 =>
      let e0 := (LeibnizBimodule.cochainZeroEquiv R (LeftLeibnizWedge LY) (G →ₗ[R] V)).symm.comp
        (Cochain.oneEquiv R G V).toLinearMap
      let f1 := (LeftLeibnizWedge.multilinearEquiv LY 1 V).toLinearMap.comp
        ((rep.couplingMap 0).comp e0)
      let f2 := (LeftLeibnizWedge.multilinearEquiv LY 1 (G →ₗ[R] V)).toLinearMap.comp
        ((rep.homBimodule.coboundary 0).comp e0)
      (Cochain.succSuccEquiv R G V 0).symm.toLinearMap.comp (f1.prod f2)
  | n + 2 =>
      let p1 := (LeftLeibnizWedge.multilinearEquiv LY (n + 1) V).symm.toLinearMap.comp
        ((LinearMap.fst R _ _).comp (Cochain.succSuccEquiv R G V n).toLinearMap)
      let p2 := (LeftLeibnizWedge.multilinearEquiv LY (n + 1) (G →ₗ[R] V)).symm.toLinearMap.comp
        ((LinearMap.snd R _ _).comp (Cochain.succSuccEquiv R G V n).toLinearMap)
      let f1 := (LeftLeibnizWedge.multilinearEquiv LY (n + 2) V).toLinearMap.comp
        ((rep.antiBimodule.coboundary (n + 1)).comp p1 + (rep.couplingMap (n + 1)).comp p2)
      let f2 := (LeftLeibnizWedge.multilinearEquiv LY (n + 2) (G →ₗ[R] V)).toLinearMap.comp
        ((rep.homBimodule.coboundary (n + 1)).comp p2)
      (Cochain.succSuccEquiv R G V (n + 1)).symm.toLinearMap.comp (f1.prod f2)

/-- The degree-`0` Yamaguti coboundary vanishes identically. -/
@[simp] theorem coboundary_zero (rep : Representation LY V) : rep.coboundary 0 = 0 := by rfl

/-- Explicit Yamaguti formula for `δ_I(f)(x ∧ y) = ρ(x)f(y) - ρ(y)f(x) - f [x, y]` in degree `1`.
-/
@[simp, grind =] theorem coboundary_one_fst (rep : Representation LY V)
    (c : Cochain R G V 1) (x y : G) :
    (Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 c)).1 ![wedgePair R x y] =
      rep.rho x (Cochain.oneEquiv R G V c y) - rep.rho y (Cochain.oneEquiv R G V c x) -
        Cochain.oneEquiv R G V c (LY.bracket x y) := by
  have hvec : (fun i : Fin 1 ↦ (⟨![wedgePair R x y] i⟩ : LeftLeibnizWedge LY)) =
      ![LeftLeibnizWedge.mkPair LY x y] := by ext i; fin_cases i; rfl
  have hinit : Fin.init (![LeftLeibnizWedge.mkPair LY x y] : Fin 1 → _) = 0 :=
    Subsingleton.elim _ _
  change LeftLeibnizWedge.multilinearEquiv LY 1 V (rep.couplingMap 0
    ((LeibnizBimodule.cochainZeroEquiv R (LeftLeibnizWedge LY) (G →ₗ[R] V)).symm
      (Cochain.oneEquiv R G V c))) ![wedgePair R x y] = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hvec, couplingMap_apply, hinit]; simp [Fin.last]

/-- Explicit Yamaguti formula for
`δ_II(f)(x ∧ y)(z) = D(x, y)f(z) + θ(y, z)f(x) - θ(x, z)f(y) - f {x, y, z}` in degree `1`. -/
@[simp, grind =] theorem coboundary_one_snd (rep : Representation LY V)
    (c : Cochain R G V 1) (x y z : G) :
    (Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 c)).2 ![wedgePair R x y] z =
      rep.derivOp x y (Cochain.oneEquiv R G V c z) +
        rep.theta y z (Cochain.oneEquiv R G V c x) -
        rep.theta x z (Cochain.oneEquiv R G V c y) -
        Cochain.oneEquiv R G V c (LY.triple x y z) := by
  have hvec : (fun i : Fin 1 ↦ (⟨![wedgePair R x y] i⟩ : LeftLeibnizWedge LY)) =
      ![LeftLeibnizWedge.mkPair LY x y] := by ext i; fin_cases i; rfl
  change LeftLeibnizWedge.multilinearEquiv LY 1 (G →ₗ[R] V) (rep.homBimodule.coboundary 0
    ((LeibnizBimodule.cochainZeroEquiv R (LeftLeibnizWedge LY) (G →ₗ[R] V)).symm
      (Cochain.oneEquiv R G V c))) ![wedgePair R x y] z = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hvec, rep.homBimodule.coboundary_zero_apply]
  simp only [Matrix.cons_val_zero, LeibnizBimodule.cochainZeroEquiv_symm_apply, LinearMap.neg_apply,
    homBimodule_ract_mkPair]; abel

/-- Explicit expansion of `δ_I` in degree `p = n + 2` (`p ≥ 2`). -/
theorem coboundary_succ_succ_fst (rep : Representation LY V) (n : ℕ)
    (fg : Cochain R G V (n + 2)) (X : Fin (n + 2) → LeftLeibnizWedge LY) :
    (Cochain.succSuccEquiv R G V (n + 1) (rep.coboundary (n + 2) fg)).1 (fun i ↦ (X i).val) =
      (-1 : ℤ) ^ (n + 1) • rep.coboundaryIZero
        ((Cochain.succSuccEquiv R G V n fg).2 (fun i ↦ (Fin.init X i).val))
        (X (Fin.last (n + 1))) +
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • rep.liftDerivOp (X i.castSucc)
        ((Cochain.succSuccEquiv R G V n fg).1 (fun k ↦ (i.castSucc.removeNth X k).val))) +
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (Cochain.succSuccEquiv R G V n fg).1 (fun k ↦
          (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ k).val) := by
  have hX : (fun i ↦ (⟨(X i).val⟩ : LeftLeibnizWedge LY)) = X := by ext i; rfl
  let eV := LeftLeibnizWedge.multilinearEquiv LY (n + 1) V
  let eH := LeftLeibnizWedge.multilinearEquiv LY (n + 1) (G →ₗ[R] V)
  change LeftLeibnizWedge.multilinearEquiv LY (n + 2) V
    (rep.antiBimodule.coboundary (n + 1) (eV.symm (Cochain.succSuccEquiv R G V n fg).1) +
      rep.couplingMap (n + 1) (eH.symm (Cochain.succSuccEquiv R G V n fg).2))
    (fun i ↦ (X i).val) = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hX, add_apply, rep.antiBimodule.coboundary_apply,
    rep.couplingMap_apply]
  simp only [eV, eH, antiBimodule_lact, antiBimodule_ract, LinearMap.zero_apply, smul_zero,
    add_zero, LeftLeibnizWedge.multilinearEquiv_symm_apply]; abel

/-- Explicit expansion of `δ_II` in degree `p = n + 2` (`p ≥ 2`). -/
theorem coboundary_succ_succ_snd (rep : Representation LY V) (n : ℕ)
    (fg : Cochain R G V (n + 2)) (X : Fin (n + 2) → LeftLeibnizWedge LY) (z : G) :
    (Cochain.succSuccEquiv R G V (n + 1) (rep.coboundary (n + 2) fg)).2 (fun i ↦ (X i).val) z =
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • rep.homBimodule.lact (X i.castSucc)
        ((Cochain.succSuccEquiv R G V n fg).2 (fun k ↦ (i.castSucc.removeNth X k).val)) z) +
      (-1 : ℤ) ^ (n + 2) • rep.homBimodule.ract
        ((Cochain.succSuccEquiv R G V n fg).2 (fun i ↦ (Fin.init X i).val))
        (X (Fin.last (n + 1))) z +
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
        (Cochain.succSuccEquiv R G V n fg).2 (fun k ↦
          (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ k).val) z := by
  have hX : (fun i ↦ (⟨(X i).val⟩ : LeftLeibnizWedge LY)) = X := by ext i; rfl
  change LeftLeibnizWedge.multilinearEquiv LY (n + 2) (G →ₗ[R] V)
    (rep.homBimodule.coboundary (n + 1)
      ((LeftLeibnizWedge.multilinearEquiv LY (n + 1) (G →ₗ[R] V)).symm
        (Cochain.succSuccEquiv R G V n fg).2)) (fun i ↦ (X i).val) z = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hX, rep.homBimodule.coboundary_apply]
  simp [LinearMap.sum_apply]

/-- Concrete degree-`2` evaluation formula for `δ_I(f, g)(x₁ ∧ y₁, x₂ ∧ y₂)`. -/
theorem coboundary_two_fst_wedgePair (rep : Representation LY V)
    (fg : Cochain R G V 2) (x₁ y₁ x₂ y₂ : G) :
    (Cochain.succSuccEquiv R G V 1 (rep.coboundary 2 fg)).1
        ![wedgePair R x₁ y₁, wedgePair R x₂ y₂] =
      -(rep.rho x₂ ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] y₂) -
        rep.rho y₂ ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] x₂) -
        (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] (LY.bracket x₂ y₂)) +
      rep.derivOp x₁ y₁ ((Cochain.succSuccEquiv R G V 0 fg).1 ![wedgePair R x₂ y₂]) -
      (Cochain.succSuccEquiv R G V 0 fg).1 ![wedgePair R (LY.triple x₁ y₁ x₂) y₂] -
      (Cochain.succSuccEquiv R G V 0 fg).1 ![wedgePair R x₂ (LY.triple x₁ y₁ y₂)] := by
  set X₁ := LeftLeibnizWedge.mkPair LY x₁ y₁; set X₂ := LeftLeibnizWedge.mkPair LY x₂ y₂
  have hvec : (fun i : Fin 2 ↦ (⟨![wedgePair R x₁ y₁, wedgePair R x₂ y₂] i⟩ :
      LeftLeibnizWedge LY)) = ![X₁, X₂] := by ext i; fin_cases i <;> rfl
  have hinit : Fin.init (![X₁, X₂] : Fin 2 → _) = ![X₁] := by ext i; fin_cases i; rfl
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h1 : (fun i : Fin 1 ↦ (![X₁] i).val) = ![wedgePair R x₁ y₁] := by ext i; fin_cases i; rfl
  have h2 : (fun i : Fin 1 ↦ (![X₂] i).val) = ![wedgePair R x₂ y₂] := by ext i; fin_cases i; rfl
  have h3 : (fun i : Fin 1 ↦ (![⁅X₁, X₂⁆] i).val) =
      ![wedgePair R (LY.triple x₁ y₁ x₂) y₂ + wedgePair R x₂ (LY.triple x₁ y₁ y₂)] := by
    ext i; fin_cases i; simp [X₁, X₂]
  have hadd : (Cochain.succSuccEquiv R G V 0 fg).1
        ![wedgePair R (LY.triple x₁ y₁ x₂) y₂ + wedgePair R x₂ (LY.triple x₁ y₁ y₂)] =
      (Cochain.succSuccEquiv R G V 0 fg).1 ![wedgePair R (LY.triple x₁ y₁ x₂) y₂] +
      (Cochain.succSuccEquiv R G V 0 fg).1 ![wedgePair R x₂ (LY.triple x₁ y₁ y₂)] :=
    (Cochain.succSuccEquiv R G V 0 fg).1.cons_add ![] _ _
  change LeftLeibnizWedge.multilinearEquiv LY 2 V (rep.antiBimodule.coboundary 1
    ((LeftLeibnizWedge.multilinearEquiv LY 1 V).symm (Cochain.succSuccEquiv R G V 0 fg).1) +
    rep.couplingMap 1 ((LeftLeibnizWedge.multilinearEquiv LY 1 (G →ₗ[R] V)).symm
      (Cochain.succSuccEquiv R G V 0 fg).2)) ![wedgePair R x₁ y₁, wedgePair R x₂ y₂] = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hvec, add_apply,
    rep.antiBimodule.coboundary_one_apply, rep.couplingMap_apply, hinit, hlast1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, antiBimodule_ract, LinearMap.zero_apply,
    add_zero, pow_one, neg_one_zsmul, LeftLeibnizWedge.multilinearEquiv_symm_apply, h1, h2, h3,
    hadd, X₁, X₂, antiBimodule_lact_mkPair, coboundaryIZero_mkPair]; abel

/-- Concrete degree-`2` evaluation formula for `δ_II(f, g)(x₁ ∧ y₁, x₂ ∧ y₂)(z)`. -/
theorem coboundary_two_snd_wedgePair (rep : Representation LY V)
    (fg : Cochain R G V 2) (x₁ y₁ x₂ y₂ z : G) :
    (Cochain.succSuccEquiv R G V 1 (rep.coboundary 2 fg)).2
        ![wedgePair R x₁ y₁, wedgePair R x₂ y₂] z =
      rep.theta x₂ z ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] y₂) -
        rep.theta y₂ z ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] x₂) +
        rep.derivOp x₁ y₁ ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₂ y₂] z) -
        rep.derivOp x₂ y₂ ((Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] z) -
        (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R (LY.triple x₁ y₁ x₂) y₂] z -
        (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₂ (LY.triple x₁ y₁ y₂)] z -
        (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₂ y₂] (LY.triple x₁ y₁ z) +
        (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₁ y₁] (LY.triple x₂ y₂ z) := by
  set X₁ := LeftLeibnizWedge.mkPair LY x₁ y₁; set X₂ := LeftLeibnizWedge.mkPair LY x₂ y₂
  have hvec : (fun i : Fin 2 ↦ (⟨![wedgePair R x₁ y₁, wedgePair R x₂ y₂] i⟩ :
      LeftLeibnizWedge LY)) = ![X₁, X₂] := by ext i; fin_cases i <;> rfl
  have h1 : (fun i : Fin 1 ↦ (![X₁] i).val) = ![wedgePair R x₁ y₁] := by ext i; fin_cases i; rfl
  have h2 : (fun i : Fin 1 ↦ (![X₂] i).val) = ![wedgePair R x₂ y₂] := by ext i; fin_cases i; rfl
  have h3 : (fun i : Fin 1 ↦ (![⁅X₁, X₂⁆] i).val) =
      ![wedgePair R (LY.triple x₁ y₁ x₂) y₂ + wedgePair R x₂ (LY.triple x₁ y₁ y₂)] := by
    ext i; fin_cases i; simp [X₁, X₂]
  have hadd : (Cochain.succSuccEquiv R G V 0 fg).2
        ![wedgePair R (LY.triple x₁ y₁ x₂) y₂ + wedgePair R x₂ (LY.triple x₁ y₁ y₂)] =
      (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R (LY.triple x₁ y₁ x₂) y₂] +
      (Cochain.succSuccEquiv R G V 0 fg).2 ![wedgePair R x₂ (LY.triple x₁ y₁ y₂)] :=
    (Cochain.succSuccEquiv R G V 0 fg).2.cons_add ![] _ _
  change LeftLeibnizWedge.multilinearEquiv LY 2 (G →ₗ[R] V) (rep.homBimodule.coboundary 1
    ((LeftLeibnizWedge.multilinearEquiv LY 1 (G →ₗ[R] V)).symm
      (Cochain.succSuccEquiv R G V 0 fg).2)) ![wedgePair R x₁ y₁, wedgePair R x₂ y₂] z = _
  rw [LeftLeibnizWedge.multilinearEquiv_apply, hvec, rep.homBimodule.coboundary_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.add_apply,
    LeftLeibnizWedge.multilinearEquiv_symm_apply, h1, h2, h3, hadd, X₁, X₂,
    homBimodule_lact_mkPair, homBimodule_ract_mkPair]; abel

/-- Yamaguti's coboundary operator is square-zero: `δ^{p+1} (δ^p c) = 0` for all `p : ℕ`. -/
@[simp] theorem coboundary_coboundary_apply (rep : Representation LY V) :
    ∀ (p : ℕ) (c : Cochain R G V p), rep.coboundary (p + 1) (rep.coboundary p c) = 0
  | 0, _ => map_zero (rep.coboundary 1)
  | 1, c => by
    apply (Cochain.succSuccEquiv R G V 1).injective; rw [map_zero]
    let f₀ := (LeibnizBimodule.cochainZeroEquiv R (LeftLeibnizWedge LY) (G →ₗ[R] V)).symm
      (Cochain.oneEquiv R G V c)
    refine Prod.ext ?_ ?_
    · simp only [coboundary, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
            LinearMap.fst_apply,
        LinearMap.snd_apply, LinearEquiv.symm_apply_apply, Prod.fst_zero]
      exact (congrArg (LeftLeibnizWedge.multilinearEquiv LY 2 V)
        (rep.coboundary_couplingMap_add_couplingMap_coboundary 0 f₀)).trans (map_zero _)
    · simp only [coboundary, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.snd_apply,
        LinearEquiv.symm_apply_apply, Prod.snd_zero]
      exact (congrArg (LeftLeibnizWedge.multilinearEquiv LY 2 (G →ₗ[R] V))
        (rep.homBimodule.coboundary_coboundary_apply 0 f₀)).trans (map_zero _)
  | n + 2, fg => by
    apply (Cochain.succSuccEquiv R G V (n + 2)).injective; rw [map_zero]
    refine Prod.ext ?_ ?_
    · simp only [coboundary, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
            LinearMap.fst_apply,
        LinearMap.snd_apply, LinearEquiv.symm_apply_apply, Prod.fst_zero,
        map_add (rep.antiBimodule.coboundary (n + 2)), rep.antiBimodule.coboundary_coboundary_apply,
        zero_add]
      rw [rep.coboundary_couplingMap_add_couplingMap_coboundary (n + 1), map_zero]
    · simp only [coboundary, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.snd_apply,
        LinearEquiv.symm_apply_apply, Prod.snd_zero]
      rw [rep.homBimodule.coboundary_coboundary_apply (n + 1), map_zero]

/-- Operator form of Yamaguti's square-zero theorem `(δ^{p+1}).comp δ^p = 0`. -/
@[simp] theorem coboundary_comp_coboundary (rep : Representation LY V) (p : ℕ) :
    (rep.coboundary (p + 1)).comp (rep.coboundary p) = 0 :=
  LinearMap.ext (rep.coboundary_coboundary_apply p)

/-- Degree-`p` Lie-Yamaguti cocycle submodule `Z^p_{LieY}(G, V) := ker δ^p`. -/
noncomputable def cocycles (rep : Representation LY V) (p : ℕ) : Submodule R (Cochain R G V p) :=
  LinearMap.ker (rep.coboundary p)
/-- Defining formula for `rep.cocycles p`. -/
theorem cocycles_def (rep : Representation LY V) (p : ℕ) :
    rep.cocycles p = LinearMap.ker (rep.coboundary p) := by rfl
/-- Membership criterion for `rep.cocycles p`. -/
@[simp, grind =] theorem mem_cocycles_iff (rep : Representation LY V) {p : ℕ}
    (c : Cochain R G V p) : c ∈ rep.cocycles p ↔ rep.coboundary p c = 0 := LinearMap.mem_ker

/-- A `1`-cochain is a `1`-cocycle if and only if its underlying `R`-linear map `f : G →ₗ[R] V` is
a `(ρ, θ)`-derivation of both the binary and ternary brackets of `LY`. -/
theorem mem_cocycles_one_iff (rep : Representation LY V) (c : Cochain R G V 1) :
    c ∈ rep.cocycles 1 ↔
      (∀ x y : G, Cochain.oneEquiv R G V c (LY.bracket x y) =
        rep.rho x (Cochain.oneEquiv R G V c y) - rep.rho y (Cochain.oneEquiv R G V c x)) ∧
      (∀ x y z : G, Cochain.oneEquiv R G V c (LY.triple x y z) =
        rep.derivOp x y (Cochain.oneEquiv R G V c z) +
          rep.theta y z (Cochain.oneEquiv R G V c x) -
          rep.theta x z (Cochain.oneEquiv R G V c y)) := by
  have hprod : rep.coboundary 1 c = 0 ↔
      (Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 c)).1 = 0 ∧
      (Cochain.succSuccEquiv R G V 0 (rep.coboundary 1 c)).2 = 0 := by
    rw [← (Cochain.succSuccEquiv R G V 0).map_eq_zero_iff, Prod.ext_iff]; rfl
  rw [mem_cocycles_iff, hprod]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · have hxy := MultilinearMap.congr_fun h₁ ![wedgePair R x y]
      rw [rep.coboundary_one_fst] at hxy; exact (sub_eq_zero.mp hxy).symm
    · have hxyz := congrArg (fun φ : G →ₗ[R] V ↦ φ z)
        (MultilinearMap.congr_fun h₂ ![wedgePair R x y])
      rw [rep.coboundary_one_snd] at hxyz; exact (sub_eq_zero.mp hxyz).symm
  · rintro ⟨h₁, h₂⟩
    let f := Cochain.oneEquiv R G V c
    let f₀ := (LeibnizBimodule.cochainZeroEquiv R (LeftLeibnizWedge LY) (G →ₗ[R] V)).symm f
    refine ⟨?_, ?_⟩
    · have hν : rep.coboundaryIZero f = 0 := LeftLeibnizWedge.linearMap_ext_mkPair fun x y ↦ by
        rw [coboundaryIZero_mkPair, LinearMap.zero_apply]; exact sub_eq_zero.mpr (h₁ x y).symm
      ext w
      have hinit : Fin.init (fun i : Fin 1 ↦ (⟨w i⟩ : LeftLeibnizWedge LY)) = 0 :=
        Subsingleton.elim _ _
      change LeftLeibnizWedge.multilinearEquiv LY 1 V (rep.couplingMap 0 f₀) w = 0
      rw [LeftLeibnizWedge.multilinearEquiv_apply, couplingMap_apply, hinit]; simp [f₀, hν]
    · have hr : rep.homBimodule.ract f = 0 := LeftLeibnizWedge.linearMap_ext_mkPair fun x y ↦ by
        ext z; rw [homBimodule_ract_mkPair, LinearMap.zero_apply, LinearMap.zero_apply, h₂ x y z]
        abel
      ext w z
      change LeftLeibnizWedge.multilinearEquiv LY 1 (G →ₗ[R] V)
        (rep.homBimodule.coboundary 0 f₀) w z = 0
      rw [LeftLeibnizWedge.multilinearEquiv_apply, rep.homBimodule.coboundary_zero_apply]
      simp [f₀, hr]

/-- Every inner ternary derivation `LY.triple x y` (`z ↦ LY.triple x y z`) defines a `1`-cocycle in
the adjoint representation `Representation.adjoint LY`. -/
theorem leftDeriv_mem_cocycles_one_adjoint (LY : Algebra R G) (x y : G) :
    (Cochain.oneEquiv R G G).symm (LY.triple x y) ∈ (adjoint LY).cocycles 1 := by
  rw [mem_cocycles_one_iff]
  simp only [LinearEquiv.apply_symm_apply, adjoint_rho_apply, adjoint_theta_apply,
    adjoint_derivOp_apply]
  refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩
  · rw [LY.triple_bracket_right x y a b, LY.bracket_skew b (LY.triple x y a)]; abel
  · rw [LY.triple_triple x y a b c, LY.triple_skew_left a (LY.triple x y b) c]; abel

/-- Degree-`p` Lie-Yamaguti coboundary submodule `B^0_{LieY}(G, V) := ⊥` and
`B^{p+1}_{LieY}(G, V) := range δ^p`. -/
noncomputable def coboundaries (rep : Representation LY V) :
    (p : ℕ) → Submodule R (Cochain R G V p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (rep.coboundary p)
/-- The degree-`0` Yamaguti coboundary submodule is `⊥`. -/
@[simp] theorem coboundaries_zero (rep : Representation LY V) : rep.coboundaries 0 = ⊥ := by rfl
/-- In degree `p + 1`, Yamaguti coboundaries are the range of `rep.coboundary p`. -/
@[simp] theorem coboundaries_succ (rep : Representation LY V) (p : ℕ) :
    rep.coboundaries (p + 1) = LinearMap.range (rep.coboundary p) := by rfl
/-- In degree `1`, all Yamaguti coboundaries vanish (`B^1_{LieY}(G, V) = ⊥`). -/
theorem coboundaries_one (rep : Representation LY V) : rep.coboundaries 1 = ⊥ := by simp
/-- Every Yamaguti coboundary is a Yamaguti cocycle (`B^p_{LieY}(G, V) ≤ Z^p_{LieY}(G, V)`). -/
theorem coboundaries_le_cocycles (rep : Representation LY V) (p : ℕ) :
    rep.coboundaries p ≤ rep.cocycles p := by
  cases p with
  | zero => simp
  | succ p => exact LinearMap.range_le_ker_iff.mpr (rep.coboundary_comp_coboundary p)

/-- Concrete degree-`p` Lie-Yamaguti cohomology `R`-module
`H^p_{LieY}(G, V) := Z^p_{LieY}(G, V) / B^p_{LieY}(G, V)`. -/
@[expose] def cohomology (rep : Representation LY V) (p : ℕ) : Type (max u v w) :=
  rep.cocycles p ⧸ (rep.coboundaries p).comap (rep.cocycles p).subtype
/-- Additive commutative group structure on `rep.cohomology p`. -/
noncomputable instance instAddCommGroupCohomology (rep : Representation LY V) (p : ℕ) :
    AddCommGroup (rep.cohomology p) := Submodule.Quotient.addCommGroup _
/-- `R`-module structure on `rep.cohomology p`. -/
noncomputable instance instModuleCohomology (rep : Representation LY V) (p : ℕ) :
    Module R (rep.cohomology p) := Submodule.Quotient.module _

/-- Canonical quotient map `Z^p_{LieY}(G, V) →ₗ[R] H^p_{LieY}(G, V)` sending a cocycle to its
cohomology class. -/
noncomputable def mkCohomology (rep : Representation LY V) (p : ℕ) :
    rep.cocycles p →ₗ[R] rep.cohomology p :=
  Submodule.mkQ ((rep.coboundaries p).comap (rep.cocycles p).subtype)
/-- Defining formula for `rep.mkCohomology p`. -/
theorem mkCohomology_def (rep : Representation LY V) (p : ℕ) :
    rep.mkCohomology p = Submodule.mkQ ((rep.coboundaries p).comap (rep.cocycles p).subtype) := by
  rfl
/-- Every Lie-Yamaguti cohomology class is represented by a cocycle. -/
theorem mkCohomology_surjective (rep : Representation LY V) (p : ℕ) :
    Function.Surjective (rep.mkCohomology p) := Submodule.mkQ_surjective _
/-- A cocycle represents the zero cohomology class iff it lies in `rep.coboundaries p`. -/
@[simp, grind =] theorem mkCohomology_eq_zero_iff (rep : Representation LY V) (p : ℕ)
    (z : rep.cocycles p) : rep.mkCohomology p z = 0 ↔ z.val ∈ rep.coboundaries p :=
  Submodule.Quotient.mk_eq_zero _
/-- Two cocycles represent the same cohomology class iff their difference is a coboundary. -/
theorem mkCohomology_eq_iff (rep : Representation LY V) (p : ℕ) (z w : rep.cocycles p) :
    rep.mkCohomology p z = rep.mkCohomology p w ↔ (z - w).val ∈ rep.coboundaries p := by
  rw [← sub_eq_zero, ← map_sub, mkCohomology_eq_zero_iff]
/-- Since `B^1_{LieY}(G, V) = ⊥`, the first Lie-Yamaguti cohomology module is canonically
isomorphic to `1`-cocycles `Z^1_{LieY}(G, V)`. -/
noncomputable def cohomologyOneEquivCocycles (rep : Representation LY V) :
    rep.cohomology 1 ≃ₗ[R] rep.cocycles 1 := Submodule.quotEquivOfEqBot _ (by simp)

/-- Nonnegatively graded Yamaguti cochain complex in `ModuleCat R`. -/
noncomputable def cochainComplex (rep : Representation LY V) :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of R (Cochain R G V p))
    (fun p ↦ ModuleCat.ofHom (rep.coboundary p))
    (fun p ↦ ModuleCat.hom_ext (rep.coboundary_comp_coboundary p))
/-- Canonical object identification on `rep.cochainComplex`. -/
noncomputable def cochainComplexXIso (rep : Representation LY V) (p : ℕ) :
    rep.cochainComplex.X p ≅ ModuleCat.of R (Cochain R G V p) := Iso.refl _
/-- Under `rep.cochainComplexXIso`, the categorical differential agrees with `rep.coboundary p`. -/
@[reassoc] theorem cochainComplex_d (rep : Representation LY V) (p : ℕ) :
    rep.cochainComplex.d p (p + 1) ≫ (rep.cochainComplexXIso (p + 1)).hom =
      (rep.cochainComplexXIso p).hom ≫ ModuleCat.ofHom (rep.coboundary p) := by
  dsimp +instances [cochainComplexXIso, cochainComplex]; simp

/-- Canonical `R`-linear isomorphism between concrete Lie-Yamaguti cohomology `rep.cohomology p`
and categorical homology `rep.cochainComplex.homology p` in `ModuleCat R`. -/
noncomputable def cohomologyEquivModuleCatHomology (rep : Representation LY V) (p : ℕ) :
    rep.cohomology p ≃ₗ[R] rep.cochainComplex.homology p := by
  have hZ : ∀ (k : ℕ) (z : Cochain R G V k),
      z ∈ rep.cocycles k ↔ rep.cochainComplex.d k (k + 1) ((rep.cochainComplexXIso k).inv z) = 0 :=
    fun k z ↦ (rep.mem_cocycles_iff z).trans
      (rep.cochainComplex.moduleCat_d_inv_eq_zero_iff rep.coboundary rep.cochainComplex_d z).symm
  have hB : ∀ (k : ℕ) (z : Cochain R G V k),
      z ∈ rep.coboundaries k ↔ ∃ y : rep.cochainComplex.X ((ComplexShape.up ℕ).prev k),
        rep.cochainComplex.d ((ComplexShape.up ℕ).prev k) k y =
          (rep.cochainComplexXIso k).inv z :=
    rep.cochainComplex.moduleCat_mem_iff_exists_d_eq_inv rep.coboundaries rep.coboundary
      rep.cochainComplex_d rep.coboundaries_zero rep.coboundaries_succ
  let π := rep.cochainComplex.moduleCatCohomologyClassOfIso
    (Cochain R G V) rep.cocycles rep.cochainComplexXIso hZ p
  have hker : (rep.coboundaries p).comap (rep.cocycles p).subtype = LinearMap.ker π := by
    ext z
    exact (rep.cochainComplex.moduleCatCohomologyClassOfIso_eq_zero_iff
      (Cochain R G V) rep.cocycles rep.coboundaries
      rep.cochainComplexXIso hZ hB p z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (π.quotKerEquivOfSurjective
      (rep.cochainComplex.moduleCatCohomologyClassOfIso_surjective _ _ _ hZ p))

end YamagutiComplex

section TrivialWitness

/-- For the trivial Lie-Yamaguti algebra `Algebra.trivial R G` with trivial representation on `V`,
the first Lie-Yamaguti cohomology `H^1_{LieY}(G, V)` is canonically `R`-linearly isomorphic to
`G →ₗ[R] V`. -/
noncomputable def cohomologyOneTrivialEquiv {R : Type u} [CommRing R] [Invertible (2 : R)]
    (G : Type v) (V : Type w) [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V] :
    (Representation.trivial (Algebra.trivial R G) V).cohomology 1 ≃ₗ[R] (G →ₗ[R] V) := by
  have htop : (Representation.trivial (Algebra.trivial R G) V).cocycles 1 = ⊤ := by
    rw [eq_top_iff]; intro c _; rw [mem_cocycles_one_iff]
    exact ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  exact (Representation.trivial (Algebra.trivial R G) V).cohomologyOneEquivCocycles.trans
    ((Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ htop.symm)).symm.trans
      (Cochain.oneEquiv R G V))

/-- Over any nontrivial commutative ring `R` with `2` invertible, the first Lie-Yamaguti cohomology
module `(Representation.trivial (Algebra.trivial R R) R).cohomology 1` is nontrivial. -/
theorem nontrivial_cohomology_one_trivial (R : Type u) [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] :
    Nontrivial ((Representation.trivial (Algebra.trivial R R) R).cohomology 1) := by
  let e : (Representation.trivial (Algebra.trivial R R) R).cohomology 1 ≃ₗ[R] R :=
    (cohomologyOneTrivialEquiv (R := R) R R).trans (LinearMap.ringLmapEquivSelf R R R)
  exact e.toEquiv.nontrivial

end TrivialWitness

end Representation

end LieYamaguti
