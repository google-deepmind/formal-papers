module

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Basic

/-!
# Representations of Lie-Yamaguti Algebras

This module develops the representation theory of Lie-Yamaguti algebras over an arbitrary
commutative ring `R` (Yamaguti 1963, 1969; Sheng–Zhao 2022):

1. **Representations and structural identities**: `LieYamaguti.Representation`, encoding an
   `R`-linear map `rho : G →ₗ[R] Module.End R V` and `R`-bilinear maps
   `theta, derivOp : G →ₗ[R] G →ₗ[R] Module.End R V` satisfying Yamaguti's seven axioms
   (R1)–(R7), together with the uniqueness formula `Representation.derivOp_eq` expressing
   `derivOp` in terms of `rho` and `theta`, extensionality `Representation.ext` determined solely
   by `rho` and `theta`, and skew-symmetry of `derivOp`.
2. **Canonical representations and pullback**: `Representation.trivial`,
   `Representation.adjoint` (Yamaguti 1969), and `Representation.comap` along a
   `LieYamaguti.Hom`.
3. **Morphisms and equivalences**: `Representation.Hom` and `Representation.Equiv` intertwining
   `rho` and `theta` (Sheng–Zhao 2022), automatically intertwining `derivOp` via (R1), with full
   `FunLike`/`LinearMapClass`/`EquivLike`/`LinearEquivClass`, composition, and inversion APIs.
4. **Nontrivial witness**: over every nontrivial commutative ring `R`, the adjoint representation
   of the Kinyon–Weinstein Lie-Yamaguti algebra on `ThreeDimLeibniz R` has nonzero `rho`,
   nonzero `theta`, and nonzero `derivOp`.

## Main declarations

- `LieYamaguti.Representation`, `LieYamaguti.Representation.derivOp_eq`,
  `LieYamaguti.Representation.ext`, `LieYamaguti.Representation.derivOp_skew`,
  `LieYamaguti.Representation.derivOp_add_swap`, `LieYamaguti.Representation.derivOp_self`,
  `LieYamaguti.Representation.derivOp_self_of_isAddTorsionFree`.
- `LieYamaguti.Representation.trivial`, `LieYamaguti.Representation.adjoint`,
  `LieYamaguti.Representation.comap`.
- `LieYamaguti.Representation.Hom`, `LieYamaguti.Representation.Equiv`,
  `LieYamaguti.Representation.Hom.map_derivOp`,
  `LieYamaguti.Representation.Equiv.map_derivOp`.
- `LieYamaguti.Representation.exists_nontrivial_representation`.

## Literature references

- K. Yamaguti, *On the theory of Malcev algebras*, Kumamoto J. Sci. Ser. A 6 (1963), no. 1,
  9–45.
- K. Yamaguti, *On cohomology groups of general Lie triple systems*, Kumamoto J. Sci. Ser. A 8
  (1969), no. 4, 135–146.
- Y. Sheng and J. Zhao, *Relative Rota–Baxter operators and symplectic structures on
  Lie-Yamaguti algebras*, Comm. Algebra 50 (2022), no. 9, 4056–4073.

## References

* A. Nourou Issa, *A note on representations of Lie-Yamaguti algebras induced by left Leibniz
  algebras*, arXiv:2501.16163 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂ w₃

namespace LieYamaguti

/-! ### 1. Representations of Lie-Yamaguti algebras and R1 determination of `derivOp` -/

/-- A *representation* of a Lie-Yamaguti algebra `LY` on an `R`-module `V`, consisting of an
`R`-linear map `rho : G →ₗ[R] Module.End R V` and `R`-bilinear maps
`theta, derivOp : G →ₗ[R] G →ₗ[R] Module.End R V` satisfying Yamaguti's seven axioms (R1)–(R7)
(Yamaguti 1963). -/
structure Representation {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : Algebra R G) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- The binary representation map `ρ : G →ₗ[R] End_R(V)`. -/
  rho : G →ₗ[R] Module.End R V
  /-- The bilinear representation map `θ : G →ₗ[R] G →ₗ[R] End_R(V)`. -/
  theta : G →ₗ[R] G →ₗ[R] Module.End R V
  /-- The bilinear derivation operator map `D : G →ₗ[R] G →ₗ[R] End_R(V)`. -/
  derivOp : G →ₗ[R] G →ₗ[R] Module.End R V
  /-- Axiom (R1): `D(x, y) - θ(y, x) + θ(x, y) + ρ([x, y]) - [ρ(x), ρ(y)] = 0`. -/
  r1 : ∀ x y : G,
    derivOp x y - theta y x + theta x y + rho (LY.bracket x y) -
      (rho x ∘ₗ rho y - rho y ∘ₗ rho x) = 0
  /-- Axiom (R2): `D([x, y], z) + D([y, z], x) + D([z, x], y) = 0`. -/
  r2 : ∀ x y z : G,
    derivOp (LY.bracket x y) z + derivOp (LY.bracket y z) x + derivOp (LY.bracket z x) y = 0
  /-- Axiom (R3): `θ([x, y], z) = θ(x, z) ∘ ρ(y) - θ(y, z) ∘ ρ(x)`. -/
  r3 : ∀ x y z : G,
    theta (LY.bracket x y) z = theta x z ∘ₗ rho y - theta y z ∘ₗ rho x
  /-- Axiom (R4): `[D(x, y), ρ(z)] = ρ({x, y, z})`. -/
  r4 : ∀ x y z : G,
    derivOp x y ∘ₗ rho z - rho z ∘ₗ derivOp x y = rho (LY.triple x y z)
  /-- Axiom (R5): `θ(x, [y, z]) = ρ(y) ∘ θ(x, z) - ρ(z) ∘ θ(x, y)`. -/
  r5 : ∀ x y z : G,
    theta x (LY.bracket y z) = rho y ∘ₗ theta x z - rho z ∘ₗ theta x y
  /-- Axiom (R6): `[D(u, v), θ(x, y)] = θ({u, v, x}, y) + θ(x, {u, v, y})`. -/
  r6 : ∀ u v x y : G,
    derivOp u v ∘ₗ theta x y - theta x y ∘ₗ derivOp u v =
      theta (LY.triple u v x) y + theta x (LY.triple u v y)
  /-- Axiom (R7): `θ(u, {x, y, z}) = θ(y, z) ∘ θ(u, x) - θ(x, z) ∘ θ(u, y) + D(x, y) ∘ θ(u, z)`. -/
  r7 : ∀ u x y z : G,
    theta u (LY.triple x y z) =
      theta y z ∘ₗ theta u x - theta x z ∘ₗ theta u y + derivOp x y ∘ₗ theta u z

namespace Representation

section BasicIdentities

variable {R : Type u} {G : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
variable {LY : Algebra R G}

/-- By axiom (R1), `D(x, y)` is uniquely determined by `ρ` and `θ`:
`D(x, y) = θ(y, x) - θ(x, y) - ρ([x, y]) + (ρ(x) ∘ₗ ρ(y) - ρ(y) ∘ₗ ρ(x))`. -/
theorem derivOp_eq (rep : Representation LY V) (x y : G) :
    rep.derivOp x y =
      rep.theta y x - rep.theta x y - rep.rho (LY.bracket x y) +
        (rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x) := by
  have h := rep.r1 x y
  calc
    rep.derivOp x y
        = (rep.derivOp x y - rep.theta y x + rep.theta x y + rep.rho (LY.bracket x y) -
            (rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x)) +
            (rep.theta y x - rep.theta x y - rep.rho (LY.bracket x y) +
              (rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x)) := by abel
    _ = rep.theta y x - rep.theta x y - rep.rho (LY.bracket x y) +
          (rep.rho x ∘ₗ rep.rho y - rep.rho y ∘ₗ rep.rho x) := by rw [h, zero_add]

/-- Pointwise evaluation form of `Representation.derivOp_eq`. -/
theorem derivOp_apply (rep : Representation LY V) (x y : G) (v : V) :
    rep.derivOp x y v =
      rep.theta y x v - rep.theta x y v - rep.rho (LY.bracket x y) v +
        (rep.rho x (rep.rho y v) - rep.rho y (rep.rho x v)) := by
  rw [rep.derivOp_eq x y]
  simp

/-- Two representations of `LY` on `V` are equal as soon as their `rho` and `theta` maps agree
(since `derivOp` is uniquely determined by (R1)). -/
@[ext]
theorem ext {rep₁ rep₂ : Representation LY V}
    (hρ : rep₁.rho = rep₂.rho) (hθ : rep₁.theta = rep₂.theta) : rep₁ = rep₂ := by
  have hD : rep₁.derivOp = rep₂.derivOp := by
    ext x y v
    rw [rep₁.derivOp_apply, rep₂.derivOp_apply, hρ, hθ]
  cases rep₁; cases rep₂; congr

/-- Skew-symmetry of `derivOp` follows from (R1) and skew-symmetry of `LY.bracket`. -/
theorem derivOp_skew (rep : Representation LY V) (x y : G) :
    rep.derivOp x y = -rep.derivOp y x := by
  rw [rep.derivOp_eq x y, rep.derivOp_eq y x, LY.bracket_skew y x, map_neg]
  abel

/-- Polarized skew-symmetry of `derivOp`: `D(x, y) + D(y, x) = 0`. -/
theorem derivOp_add_swap (rep : Representation LY V) (x y : G) :
    rep.derivOp x y + rep.derivOp y x = 0 := by
  rw [rep.derivOp_skew x y, neg_add_cancel]

/-- Double diagonal derivation operator `2 • D(x, x)` always vanishes. -/
theorem two_nsmul_derivOp_self (rep : Representation LY V) (x : G) :
    2 • rep.derivOp x x = 0 := by
  rw [two_nsmul]; exact rep.derivOp_add_swap x x

/-- When `2` is invertible in `R`, the diagonal derivation operator `D(x, x)` vanishes. -/
@[simp] theorem derivOp_self [Invertible (2 : R)] (rep : Representation LY V) (x : G) :
    rep.derivOp x x = 0 := by
  have h : (2 : R) • rep.derivOp x x = 0 := by
    rw [two_smul]; exact rep.derivOp_add_swap x x
  rw [← invOf_smul_smul (2 : R) (rep.derivOp x x), h, smul_zero]

/-- When `V` is additively torsion-free, the diagonal derivation operator `D(x, x)` vanishes. -/
theorem derivOp_self_of_isAddTorsionFree [IsAddTorsionFree V] (rep : Representation LY V)
    (x : G) : rep.derivOp x x = 0 := by
  ext v
  have h : 2 • rep.derivOp x x v = 0 := by
    rw [two_nsmul, ← LinearMap.add_apply, rep.derivOp_add_swap x x, LinearMap.zero_apply]
  exact two_nsmul_eq_zero.mp h

end BasicIdentities

/-! ### 2. Trivial, adjoint, and pullback representations -/

section Canonical

variable {R : Type u} {G : Type v}
variable [CommRing R] [AddCommGroup G] [Module R G]

/-- The trivial representation of a Lie-Yamaguti algebra `LY` on an `R`-module `V`, with
`rho = 0`, `theta = 0`, and `derivOp = 0`. -/
def trivial (LY : Algebra R G) (V : Type w) [AddCommGroup V] [Module R V] :
    Representation LY V where
  rho := 0
  theta := 0
  derivOp := 0
  r1 _ _ := by simp
  r2 _ _ _ := by simp
  r3 _ _ _ := by simp
  r4 _ _ _ := by simp
  r5 _ _ _ := by simp
  r6 _ _ _ _ := by simp
  r7 _ _ _ _ := by simp

section TrivialAPI

variable {V : Type w} [AddCommGroup V] [Module R V]

/-- Every `Representation LY V` type is inhabited by the trivial representation. -/
instance instInhabited (LY : Algebra R G) : Inhabited (Representation LY V) := ⟨trivial LY V⟩

/-- Definitional equality for the `rho` map of `Representation.trivial`. -/
theorem trivial_rho (LY : Algebra R G) : (trivial LY V).rho = 0 := by rfl

/-- Definitional equality for the `theta` map of `Representation.trivial`. -/
theorem trivial_theta (LY : Algebra R G) : (trivial LY V).theta = 0 := by rfl

/-- Definitional equality for the `derivOp` map of `Representation.trivial`. -/
theorem trivial_derivOp (LY : Algebra R G) : (trivial LY V).derivOp = 0 := by rfl

/-- Evaluating `(trivial LY V).rho` yields `0`. -/
@[simp] theorem trivial_rho_apply (LY : Algebra R G) (x : G) (v : V) :
    (trivial LY V).rho x v = 0 := by rfl

/-- Evaluating `(trivial LY V).theta` yields `0`. -/
@[simp] theorem trivial_theta_apply (LY : Algebra R G) (x y : G) (v : V) :
    (trivial LY V).theta x y v = 0 := by rfl

/-- Evaluating `(trivial LY V).derivOp` yields `0`. -/
@[simp] theorem trivial_derivOp_apply (LY : Algebra R G) (x y : G) (v : V) :
    (trivial LY V).derivOp x y v = 0 := by rfl

end TrivialAPI

/-- The *adjoint* (or *regular*) representation of a Lie-Yamaguti algebra `LY` on itself
(Yamaguti 1969), given by `ρ(x)(z) = [x, z]`, `θ(x, y)(z) = {z, x, y}`, and
`D(x, y)(z) = {x, y, z}`. -/
def adjoint (LY : Algebra R G) : Representation LY G where
  rho := LY.bracket
  theta := LinearMap.mk₂ R (fun x y ↦ (LY.triple.flip x).flip y)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp)
    (fun _ _ _ ↦ by ext _; simp)
  derivOp := LY.triple
  r1 x y := by
    ext z
    change LY.triple x y z - LY.triple z y x + LY.triple z x y + LY.bracket (LY.bracket x y) z -
      (LY.bracket x (LY.bracket y z) - LY.bracket y (LY.bracket x z)) = 0
    have hj := LY.jacobi_add_triple x y z
    rw [LY.triple_skew_left z y x, LY.bracket_skew x (LY.bracket y z),
      LY.bracket_skew y (LY.bracket x z), LY.bracket_skew x z, map_neg, LinearMap.neg_apply]
    rw [← hj]
    abel
  r2 x y z := by
    ext w
    change LY.triple (LY.bracket x y) z w + LY.triple (LY.bracket y z) x w +
      LY.triple (LY.bracket z x) y w = 0
    exact LY.triple_bracket_cycle x y z w
  r3 x y z := by
    ext w
    change LY.triple w (LY.bracket x y) z =
      LY.triple (LY.bracket y w) x z - LY.triple (LY.bracket x w) y z
    have hcyc := LY.triple_bracket_cycle x y w z
    rw [LY.triple_skew_left w (LY.bracket x y) z, LY.bracket_skew x w, map_neg,
      LinearMap.neg_apply, LinearMap.neg_apply]
    exact eq_of_sub_eq_zero (by rw [← (congrArg Neg.neg hcyc).trans neg_zero]; abel)
  r4 x y z := by
    ext w
    change LY.triple x y (LY.bracket z w) - LY.bracket z (LY.triple x y w) =
      LY.bracket (LY.triple x y z) w
    rw [LY.triple_bracket_right x y z w]
    abel
  r5 x y z := by
    ext w
    change LY.triple w x (LY.bracket y z) =
      LY.bracket y (LY.triple w x z) - LY.bracket z (LY.triple w x y)
    rw [LY.triple_bracket_right w x y z, LY.bracket_skew z (LY.triple w x y)]
    abel
  r6 u v x y := by
    ext w
    change LY.triple u v (LY.triple w x y) - LY.triple (LY.triple u v w) x y =
      LY.triple w (LY.triple u v x) y + LY.triple w x (LY.triple u v y)
    rw [LY.triple_triple u v w x y]
    abel
  r7 u x y z := by
    ext w
    change LY.triple w u (LY.triple x y z) =
      LY.triple (LY.triple w u x) y z - LY.triple (LY.triple w u y) x z +
        LY.triple x y (LY.triple w u z)
    rw [LY.triple_triple w u x y z, LY.triple_skew_left (LY.triple w u y) x z]
    abel

/-- Definitional equality for `(adjoint LY).rho`. -/
theorem adjoint_rho (LY : Algebra R G) : (adjoint LY).rho = LY.bracket := by rfl

/-- Definitional equality for `(adjoint LY).derivOp`. -/
theorem adjoint_derivOp (LY : Algebra R G) : (adjoint LY).derivOp = LY.triple := by rfl

/-- Evaluating `(adjoint LY).rho x y` yields `LY.bracket x y`. -/
@[simp] theorem adjoint_rho_apply (LY : Algebra R G) (x y : G) :
    (adjoint LY).rho x y = LY.bracket x y := by rfl

/-- Evaluating `(adjoint LY).theta x y z` yields `LY.triple z x y`. -/
@[simp] theorem adjoint_theta_apply (LY : Algebra R G) (x y z : G) :
    (adjoint LY).theta x y z = LY.triple z x y := by rfl

/-- Evaluating `(adjoint LY).derivOp x y z` yields `LY.triple x y z`. -/
@[simp] theorem adjoint_derivOp_apply (LY : Algebra R G) (x y z : G) :
    (adjoint LY).derivOp x y z = LY.triple x y z := by rfl

section Comap

variable {V : Type w} [AddCommGroup V] [Module R V]

/-- Pullback of a Lie-Yamaguti representation along a Lie-Yamaguti algebra homomorphism `φ`. -/
def comap {G₁ : Type v} {G₂ : Type w₁} [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}
    (φ : LieYamaguti.Hom LY₁ LY₂) (rep : Representation LY₂ V) : Representation LY₁ V where
  rho := rep.rho.comp φ.toLinearMap
  theta := (rep.theta.comp φ.toLinearMap).compl₂ φ.toLinearMap
  derivOp := (rep.derivOp.comp φ.toLinearMap).compl₂ φ.toLinearMap
  r1 x y := by
    change rep.derivOp (φ x) (φ y) - rep.theta (φ y) (φ x) + rep.theta (φ x) (φ y) +
      rep.rho (φ (LY₁.bracket x y)) - (rep.rho (φ x) ∘ₗ rep.rho (φ y) -
        rep.rho (φ y) ∘ₗ rep.rho (φ x)) = 0
    rw [φ.map_bracket]; exact rep.r1 (φ x) (φ y)
  r2 x y z := by
    change rep.derivOp (φ (LY₁.bracket x y)) (φ z) + rep.derivOp (φ (LY₁.bracket y z)) (φ x) +
      rep.derivOp (φ (LY₁.bracket z x)) (φ y) = 0
    rw [φ.map_bracket, φ.map_bracket, φ.map_bracket]; exact rep.r2 (φ x) (φ y) (φ z)
  r3 x y z := by
    change rep.theta (φ (LY₁.bracket x y)) (φ z) =
      rep.theta (φ x) (φ z) ∘ₗ rep.rho (φ y) - rep.theta (φ y) (φ z) ∘ₗ rep.rho (φ x)
    rw [φ.map_bracket]; exact rep.r3 (φ x) (φ y) (φ z)
  r4 x y z := by
    change rep.derivOp (φ x) (φ y) ∘ₗ rep.rho (φ z) - rep.rho (φ z) ∘ₗ rep.derivOp (φ x) (φ y) =
      rep.rho (φ (LY₁.triple x y z))
    rw [φ.map_triple]; exact rep.r4 (φ x) (φ y) (φ z)
  r5 x y z := by
    change rep.theta (φ x) (φ (LY₁.bracket y z)) =
      rep.rho (φ y) ∘ₗ rep.theta (φ x) (φ z) - rep.rho (φ z) ∘ₗ rep.theta (φ x) (φ y)
    rw [φ.map_bracket]; exact rep.r5 (φ x) (φ y) (φ z)
  r6 u v x y := by
    change rep.derivOp (φ u) (φ v) ∘ₗ rep.theta (φ x) (φ y) -
      rep.theta (φ x) (φ y) ∘ₗ rep.derivOp (φ u) (φ v) =
      rep.theta (φ (LY₁.triple u v x)) (φ y) + rep.theta (φ x) (φ (LY₁.triple u v y))
    rw [φ.map_triple, φ.map_triple]; exact rep.r6 (φ u) (φ v) (φ x) (φ y)
  r7 u x y z := by
    change rep.theta (φ u) (φ (LY₁.triple x y z)) =
      rep.theta (φ y) (φ z) ∘ₗ rep.theta (φ u) (φ x) -
        rep.theta (φ x) (φ z) ∘ₗ rep.theta (φ u) (φ y) +
        rep.derivOp (φ x) (φ y) ∘ₗ rep.theta (φ u) (φ z)
    rw [φ.map_triple]; exact rep.r7 (φ u) (φ x) (φ y) (φ z)

/-- Evaluating `(rep.comap φ).rho x` gives `rep.rho (φ x)`. -/
@[simp] theorem comap_rho_apply {G₁ : Type v} {G₂ : Type w₁} [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}
    (φ : LieYamaguti.Hom LY₁ LY₂) (rep : Representation LY₂ V) (x : G₁) :
    (rep.comap φ).rho x = rep.rho (φ x) := by rfl

/-- Evaluating `(rep.comap φ).theta x y` gives `rep.theta (φ x) (φ y)`. -/
@[simp] theorem comap_theta_apply {G₁ : Type v} {G₂ : Type w₁} [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}
    (φ : LieYamaguti.Hom LY₁ LY₂) (rep : Representation LY₂ V) (x y : G₁) :
    (rep.comap φ).theta x y = rep.theta (φ x) (φ y) := by rfl

/-- Evaluating `(rep.comap φ).derivOp x y` gives `rep.derivOp (φ x) (φ y)`. -/
@[simp] theorem comap_derivOp_apply {G₁ : Type v} {G₂ : Type w₁} [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] {LY₁ : Algebra R G₁} {LY₂ : Algebra R G₂}
    (φ : LieYamaguti.Hom LY₁ LY₂) (rep : Representation LY₂ V) (x y : G₁) :
    (rep.comap φ).derivOp x y = rep.derivOp (φ x) (φ y) := by rfl

end Comap

end Canonical

/-! ### 3. Morphisms and equivalences of Lie-Yamaguti representations -/

/-- An `R`-linear homomorphism of representations of a Lie-Yamaguti algebra `LY` intertwining
`rho` and `theta` (and hence automatically `derivOp` by axiom (R1); Sheng–Zhao 2022). -/
structure Hom {R : Type u} {G : Type v} {V₁ : Type w₁} {V₂ : Type w₂}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {LY : Algebra R G}
    (rep₁ : Representation LY V₁) (rep₂ : Representation LY V₂) extends V₁ →ₗ[R] V₂ where
  /-- Compatibility of the underlying `R`-linear map with `rho`. -/
  map_rho' : ∀ (x : G) (v : V₁), toFun (rep₁.rho x v) = rep₂.rho x (toFun v)
  /-- Compatibility of the underlying `R`-linear map with `theta`. -/
  map_theta' : ∀ (x y : G) (v : V₁), toFun (rep₁.theta x y v) = rep₂.theta x y (toFun v)

namespace Hom

section Basic

variable {R : Type u} {G : Type v} {V₁ : Type w₁} {V₂ : Type w₂} {V₃ : Type w₃}
variable [CommRing R] [AddCommGroup G] [Module R G]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]
variable {LY : Algebra R G}
variable {rep₁ : Representation LY V₁} {rep₂ : Representation LY V₂} {rep₃ : Representation LY V₃}

attribute [coe] Hom.toLinearMap

/-- Coercion from a representation homomorphism to its underlying `R`-linear map. -/
instance instCoeOutLinearMap : CoeOut (Hom rep₁ rep₂) (V₁ →ₗ[R] V₂) := ⟨Hom.toLinearMap⟩

/-- `FunLike` instance on `LieYamaguti.Representation.Hom`. -/
instance instFunLike : FunLike (Hom rep₁ rep₂) V₁ V₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `LieYamaguti.Representation.Hom`. -/
instance instLinearMapClass : LinearMapClass (Hom rep₁ rep₂) R V₁ V₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- The underlying function `f.toFun` of a `Representation.Hom` agrees with `⇑f`. -/
theorem toFun_eq_coe (f : Hom rep₁ rep₂) : f.toFun = ⇑f := by rfl

/-- Coercing `f : Hom rep₁ rep₂` via its underlying `R`-linear map gives `⇑f`. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : Hom rep₁ rep₂) : ⇑(f : V₁ →ₗ[R] V₂) = f := by rfl

/-- Evaluating a constructed `Representation.Hom` agrees with its underlying linear map. -/
@[simp] theorem mk_apply (f : V₁ →ₗ[R] V₂) (hρ) (hθ) (v : V₁) :
    (⟨f, hρ, hθ⟩ : Hom rep₁ rep₂) v = f v := by rfl

/-- The underlying `R`-linear map of a constructed `Representation.Hom` is `f`. -/
@[simp] theorem toLinearMap_mk (f : V₁ →ₗ[R] V₂) (hρ) (hθ) :
    ((⟨f, hρ, hθ⟩ : Hom rep₁ rep₂) : V₁ →ₗ[R] V₂) = f := by rfl

/-- A representation homomorphism intertwines `rho`. -/
@[simp, grind =] theorem map_rho (f : Hom rep₁ rep₂) (x : G) (v : V₁) :
    f (rep₁.rho x v) = rep₂.rho x (f v) := f.map_rho' x v

/-- A representation homomorphism intertwines `theta`. -/
@[simp, grind =] theorem map_theta (f : Hom rep₁ rep₂) (x y : G) (v : V₁) :
    f (rep₁.theta x y v) = rep₂.theta x y (f v) := f.map_theta' x y v

/-- By axiom (R1), every representation homomorphism automatically intertwines `derivOp`. -/
@[simp, grind =] theorem map_derivOp (f : Hom rep₁ rep₂) (x y : G) (v : V₁) :
    f (rep₁.derivOp x y v) = rep₂.derivOp x y (f v) := by
  rw [rep₁.derivOp_apply, rep₂.derivOp_apply]
  simp only [map_add, map_sub, f.map_theta, f.map_rho]

/-- Operator-composition form of `rho`-intertwining for a representation homomorphism. -/
theorem toLinearMap_comp_rho (f : Hom rep₁ rep₂) (x : G) :
    (f : V₁ →ₗ[R] V₂) ∘ₗ rep₁.rho x = rep₂.rho x ∘ₗ (f : V₁ →ₗ[R] V₂) := by
  ext v; exact f.map_rho x v

/-- Operator-composition form of `theta`-intertwining for a representation homomorphism. -/
theorem toLinearMap_comp_theta (f : Hom rep₁ rep₂) (x y : G) :
    (f : V₁ →ₗ[R] V₂) ∘ₗ rep₁.theta x y = rep₂.theta x y ∘ₗ (f : V₁ →ₗ[R] V₂) := by
  ext v; exact f.map_theta x y v

/-- Operator-composition form of `derivOp`-intertwining for a representation homomorphism. -/
theorem toLinearMap_comp_derivOp (f : Hom rep₁ rep₂) (x y : G) :
    (f : V₁ →ₗ[R] V₂) ∘ₗ rep₁.derivOp x y = rep₂.derivOp x y ∘ₗ (f : V₁ →ₗ[R] V₂) := by
  ext v; exact f.map_derivOp x y v

/-- Two representation homomorphisms agreeing pointwise are equal. -/
@[ext] theorem ext {f g : Hom rep₁ rep₂} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

/-- The identity homomorphism on a Lie-Yamaguti representation `rep₁`. -/
def id : Hom rep₁ rep₁ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The identity `Representation.Hom` coerces to the identity function. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : Hom rep₁ rep₁) = _root_.id := by rfl

/-- Applying `Representation.Hom.id` leaves every vector unchanged. -/
theorem id_apply (v : V₁) : (id : Hom rep₁ rep₁) v = v := by rfl

/-- The underlying `R`-linear map of `Representation.Hom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : ((id : Hom rep₁ rep₁) : V₁ →ₗ[R] V₁) = LinearMap.id := by rfl

/-- The zero homomorphism between Lie-Yamaguti representations. -/
instance instZero : Zero (Hom rep₁ rep₂) :=
  ⟨{ toLinearMap := 0, map_rho' := fun _ _ ↦ by simp, map_theta' := fun _ _ _ ↦ by simp }⟩

/-- Applying the zero `Representation.Hom` yields `0`. -/
@[simp] theorem zero_apply (v : V₁) : (0 : Hom rep₁ rep₂) v = 0 := by rfl

/-- `Representation.Hom rep₁ rep₂` is inhabited by the zero homomorphism. -/
instance instInhabited : Inhabited (Hom rep₁ rep₂) := ⟨0⟩

/-- Composition of Lie-Yamaguti representation homomorphisms. -/
def comp (f : Hom rep₂ rep₃) (g : Hom rep₁ rep₂) : Hom rep₁ rep₃ where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_rho' _ _ := by simp
  map_theta' _ _ _ := by simp

/-- Composition of `Representation.Hom`s coerces to function composition. -/
@[simp, norm_cast] theorem coe_comp (f : Hom rep₂ rep₃) (g : Hom rep₁ rep₂) :
    ⇑(f.comp g) = f ∘ g := by rfl

/-- Evaluating `f.comp g` at `v` yields `f (g v)`. -/
theorem comp_apply (f : Hom rep₂ rep₃) (g : Hom rep₁ rep₂) (v : V₁) :
    f.comp g v = f (g v) := by rfl

/-- The underlying `R`-linear map of `f.comp g` is the linear composition of `f` and `g`. -/
@[simp] theorem toLinearMap_comp (f : Hom rep₂ rep₃) (g : Hom rep₁ rep₂) :
    (f.comp g : V₁ →ₗ[R] V₃) = (f : V₂ →ₗ[R] V₃).comp (g : V₁ →ₗ[R] V₂) := by rfl

/-- Right-composing with `Representation.Hom.id` leaves a homomorphism unchanged. -/
@[simp] theorem comp_id (f : Hom rep₁ rep₂) : f.comp id = f := by rfl

/-- Left-composing with `Representation.Hom.id` leaves a homomorphism unchanged. -/
@[simp] theorem id_comp (f : Hom rep₁ rep₂) : id.comp f = f := by rfl

/-- Associativity of composition of Lie-Yamaguti representation homomorphisms. -/
theorem comp_assoc {V₄ : Type*} [AddCommGroup V₄] [Module R V₄] {rep₄ : Representation LY V₄}
    (f : Hom rep₃ rep₄) (g : Hom rep₂ rep₃) (h : Hom rep₁ rep₂) :
    (f.comp g).comp h = f.comp (g.comp h) := by rfl

end Basic

end Hom

/-- An `R`-linear equivalence (isomorphism) between two representations of a Lie-Yamaguti algebra
`LY` intertwining `rho` and `theta` (and hence automatically `derivOp` by axiom (R1)). -/
structure Equiv {R : Type u} {G : Type v} {V₁ : Type w₁} {V₂ : Type w₂}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] {LY : Algebra R G}
    (rep₁ : Representation LY V₁) (rep₂ : Representation LY V₂) extends V₁ ≃ₗ[R] V₂ where
  /-- Compatibility of the underlying `R`-linear equivalence with `rho`. -/
  map_rho' : ∀ (x : G) (v : V₁), toFun (rep₁.rho x v) = rep₂.rho x (toFun v)
  /-- Compatibility of the underlying `R`-linear equivalence with `theta`. -/
  map_theta' : ∀ (x y : G) (v : V₁), toFun (rep₁.theta x y v) = rep₂.theta x y (toFun v)

namespace Equiv

section Basic

variable {R : Type u} {G : Type v} {V₁ : Type w₁} {V₂ : Type w₂} {V₃ : Type w₃}
variable [CommRing R] [AddCommGroup G] [Module R G]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]
variable {LY : Algebra R G}
variable {rep₁ : Representation LY V₁} {rep₂ : Representation LY V₂} {rep₃ : Representation LY V₃}

/-- Reinterprets a `Representation.Equiv` as a `Representation.Hom`. -/
def toHom (e : Equiv rep₁ rep₂) : Hom rep₁ rep₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_rho' := e.map_rho'
  map_theta' := e.map_theta'

attribute [coe] Equiv.toLinearEquiv

/-- Coercion from a representation equivalence to its underlying `LinearEquiv`. -/
instance instCoeOutLinearEquiv : CoeOut (Equiv rep₁ rep₂) (V₁ ≃ₗ[R] V₂) :=
  ⟨Equiv.toLinearEquiv⟩

/-- `EquivLike` instance on `LieYamaguti.Representation.Equiv`. -/
instance instEquivLike : EquivLike (Equiv rep₁ rep₂) V₁ V₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `LieYamaguti.Representation.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv rep₁ rep₂) R V₁ V₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- The underlying function `e.toFun` of a `Representation.Equiv` agrees with `⇑e`. -/
theorem toFun_eq_coe (e : Equiv rep₁ rep₂) : e.toFun = ⇑e := by rfl

/-- Coercing `e : Equiv rep₁ rep₂` via its underlying `LinearEquiv` gives `⇑e`. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : Equiv rep₁ rep₂) :
    ⇑(e : V₁ ≃ₗ[R] V₂) = e := by rfl

/-- Coercing `e.toHom` to a function agrees with `⇑e`. -/
@[simp] theorem coe_toHom (e : Equiv rep₁ rep₂) : ⇑e.toHom = e := by rfl

/-- Evaluating `e.toHom` at `v` yields `e v`. -/
theorem toHom_apply (e : Equiv rep₁ rep₂) (v : V₁) : e.toHom v = e v := by rfl

/-- Evaluating a constructed `Representation.Equiv` agrees with its underlying linear equiv. -/
@[simp] theorem mk_apply (e : V₁ ≃ₗ[R] V₂) (hρ) (hθ) (v : V₁) :
    (⟨e, hρ, hθ⟩ : Equiv rep₁ rep₂) v = e v := by rfl

/-- The underlying `LinearEquiv` of a constructed `Representation.Equiv` is `e`. -/
@[simp] theorem toLinearEquiv_mk (e : V₁ ≃ₗ[R] V₂) (hρ) (hθ) :
    ((⟨e, hρ, hθ⟩ : Equiv rep₁ rep₂) : V₁ ≃ₗ[R] V₂) = e := by rfl

/-- A representation equivalence intertwines `rho`. -/
@[simp, grind =] theorem map_rho (e : Equiv rep₁ rep₂) (x : G) (v : V₁) :
    e (rep₁.rho x v) = rep₂.rho x (e v) := e.map_rho' x v

/-- A representation equivalence intertwines `theta`. -/
@[simp, grind =] theorem map_theta (e : Equiv rep₁ rep₂) (x y : G) (v : V₁) :
    e (rep₁.theta x y v) = rep₂.theta x y (e v) := e.map_theta' x y v

/-- By axiom (R1), every representation equivalence automatically intertwines `derivOp`. -/
@[simp, grind =] theorem map_derivOp (e : Equiv rep₁ rep₂) (x y : G) (v : V₁) :
    e (rep₁.derivOp x y v) = rep₂.derivOp x y (e v) := e.toHom.map_derivOp x y v

/-- Operator-composition form of `rho`-intertwining for a representation equivalence. -/
theorem toLinearMap_comp_rho (e : Equiv rep₁ rep₂) (x : G) :
    (e : V₁ ≃ₗ[R] V₂).toLinearMap ∘ₗ rep₁.rho x =
      rep₂.rho x ∘ₗ (e : V₁ ≃ₗ[R] V₂).toLinearMap := e.toHom.toLinearMap_comp_rho x

/-- Operator-composition form of `theta`-intertwining for a representation equivalence. -/
theorem toLinearMap_comp_theta (e : Equiv rep₁ rep₂) (x y : G) :
    (e : V₁ ≃ₗ[R] V₂).toLinearMap ∘ₗ rep₁.theta x y =
      rep₂.theta x y ∘ₗ (e : V₁ ≃ₗ[R] V₂).toLinearMap := e.toHom.toLinearMap_comp_theta x y

/-- Operator-composition form of `derivOp`-intertwining for a representation equivalence. -/
theorem toLinearMap_comp_derivOp (e : Equiv rep₁ rep₂) (x y : G) :
    (e : V₁ ≃ₗ[R] V₂).toLinearMap ∘ₗ rep₁.derivOp x y =
      rep₂.derivOp x y ∘ₗ (e : V₁ ≃ₗ[R] V₂).toLinearMap := e.toHom.toLinearMap_comp_derivOp x y

/-- Two representation equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : Equiv rep₁ rep₂} (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity equivalence on a Lie-Yamaguti representation `rep₁`. -/
def refl : Equiv rep₁ rep₁ := ⟨LinearEquiv.refl R V₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Applying `Representation.Equiv.refl` leaves every vector unchanged. -/
@[simp] theorem refl_apply (v : V₁) : (refl : Equiv rep₁ rep₁) v = v := by rfl

/-- The underlying `Hom` of `Representation.Equiv.refl` is `Representation.Hom.id`. -/
@[simp] theorem toHom_refl : (refl : Equiv rep₁ rep₁).toHom = Hom.id := by rfl

/-- `Representation.Equiv rep₁ rep₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (Equiv rep₁ rep₁) := ⟨refl⟩

/-- Inverse of a Lie-Yamaguti representation equivalence. -/
@[symm]
def symm (e : Equiv rep₁ rep₂) : Equiv rep₂ rep₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rho' x v := e.toLinearEquiv.injective <| by
    change e (e.toLinearEquiv.symm (rep₂.rho x v)) =
      e (rep₁.rho x (e.toLinearEquiv.symm v))
    simp only [map_rho, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]
  map_theta' x y v := e.toLinearEquiv.injective <| by
    change e (e.toLinearEquiv.symm (rep₂.theta x y v)) =
      e (rep₁.theta x y (e.toLinearEquiv.symm v))
    simp only [map_theta, ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e v) = v` for a `Representation.Equiv`. -/
@[simp] theorem symm_apply_apply (e : Equiv rep₁ rep₂) (v : V₁) :
    e.symm (e v) = v := e.toLinearEquiv.symm_apply_apply v

/-- Right-inverse cancellation `e (e.symm v) = v` for a `Representation.Equiv`. -/
@[simp] theorem apply_symm_apply (e : Equiv rep₁ rep₂) (v : V₂) :
    e (e.symm v) = v := e.toLinearEquiv.apply_symm_apply v

/-- The underlying `LinearEquiv` of `e.symm` is `(e : V₁ ≃ₗ[R] V₂).symm`. -/
@[simp] theorem toLinearEquiv_symm (e : Equiv rep₁ rep₂) :
    (e.symm : V₂ ≃ₗ[R] V₁) = (e : V₁ ≃ₗ[R] V₂).symm := by rfl

/-- Double inversion of a `Representation.Equiv` recovers `e`. -/
@[simp] theorem symm_symm (e : Equiv rep₁ rep₂) : e.symm.symm = e := by rfl

/-- The inverse of `Representation.Equiv.refl` is `Representation.Equiv.refl`. -/
@[simp] theorem symm_refl : (refl : Equiv rep₁ rep₁).symm = refl := by rfl

/-- Composition of Lie-Yamaguti representation equivalences. -/
@[trans]
def trans (e₁ : Equiv rep₁ rep₂) (e₂ : Equiv rep₂ rep₃) : Equiv rep₁ rep₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rho' _ _ := by simp
  map_theta' _ _ _ := by simp

/-- Evaluating `e₁.trans e₂` at `v` yields `e₂ (e₁ v)`. -/
@[simp] theorem trans_apply (e₁ : Equiv rep₁ rep₂) (e₂ : Equiv rep₂ rep₃) (v : V₁) :
    (e₁.trans e₂) v = e₂ (e₁ v) := by rfl

/-- The underlying `Hom` of `e₁.trans e₂` is `e₂.toHom.comp e₁.toHom`. -/
@[simp] theorem toHom_trans (e₁ : Equiv rep₁ rep₂) (e₂ : Equiv rep₂ rep₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- Left-composing `Representation.Equiv.refl` with `e` yields `e`. -/
@[simp] theorem refl_trans (e : Equiv rep₁ rep₂) : refl.trans e = e := by rfl

/-- Right-composing `e` with `Representation.Equiv.refl` yields `e`. -/
@[simp] theorem trans_refl (e : Equiv rep₁ rep₂) : e.trans refl = e := by rfl

/-- Composing `e` with `e.symm` yields `Representation.Equiv.refl`. -/
@[simp] theorem self_trans_symm (e : Equiv rep₁ rep₂) : e.trans e.symm = refl :=
  ext e.symm_apply_apply

/-- Composing `e.symm` with `e` yields `Representation.Equiv.refl`. -/
@[simp] theorem symm_trans_self (e : Equiv rep₁ rep₂) : e.symm.trans e = refl :=
  ext e.apply_symm_apply

end Basic

end Equiv

/-! ### 4. Nontrivial witness over any nontrivial commutative ring -/

section Witness

/-- Over any nontrivial commutative ring `R`, the adjoint representation of the Kinyon–Weinstein
Lie-Yamaguti algebra on `ThreeDimLeibniz R` has nonzero `rho`, nonzero `theta`, and nonzero
`derivOp`. -/
theorem exists_nontrivial_representation (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : Module R G) (LY : Algebra R G)
      (V : Type u) (_ : AddCommGroup V) (_ : Module R V) (rep : Representation LY V),
      rep.rho ≠ 0 ∧ rep.theta ≠ 0 ∧ rep.derivOp ≠ 0 := by
  let LY := LeftLeibnizAlgebra.toLieYamaguti R (ThreeDimLeibniz R)
  refine ⟨ThreeDimLeibniz R, inferInstance, inferInstance, LY,
    ThreeDimLeibniz R, inferInstance, inferInstance, adjoint LY, ?_, ?_, ?_⟩
  · exact ThreeDimLeibniz.toLieYamaguti_bracket_ne_zero (R := R)
  · intro h
    have h0 : (adjoint LY).theta ThreeDimLeibniz.e1 ThreeDimLeibniz.e0 ThreeDimLeibniz.e0 = 0 := by
      simp [h]
    rw [adjoint_theta_apply, ThreeDimLeibniz.toLieYamaguti_triple_e0_e1_e0] at h0
    exact ThreeDimLeibniz.e1_ne_zero h0
  · exact ThreeDimLeibniz.toLieYamaguti_triple_ne_zero (R := R)

end Witness

end Representation

end LieYamaguti
