module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Lie 2-Algebras, Homomorphisms, Representations, and Skeletal Classification

This module develops the theory of **Lie 2-algebras** (2-term $L_\infty$-algebras) over an
arbitrary commutative ring `R`, together with their homomorphisms, the strict endomorphism Lie
2-algebra of a 2-term complex, representations, the adjoint representation, skeletal
classification by Chevalley--Eilenberg 3-cocycles, and concrete `[Nontrivial R]` witnesses:

1. **Alternating vanishing beyond rank**: `AlternatingMap.eq_zero_of_basis_card_lt` shows that
   any alternating map on a free module with finite basis `b : Module.Basis ι R M` vanishes
   whenever its arity strictly exceeds `Fintype.card ι`, yielding
   `LieAlgebra.ce_d_eq_zero_of_basis_card_lt` for Chevalley--Eilenberg differentials.
2. **Lie 2-algebras (`LieAlgebra.LieTwoAlgebra`)**: a differential `d : g₁ →ₗ[R] g₀`, skew-symmetric
   binary brackets `l20 : g₀ →ₗ[R] g₀ →ₗ[R] g₀` and `l21 : g₀ →ₗ[R] g₁ →ₗ[R] g₁` (with right
   companion `l21Right`), and an alternating ternary bracket `l3 : g₀ [⋀^Fin 3]→ₗ[R] g₁`
   satisfying equivariance (`d_l21`, `l21_d_skew`), homotopy Jacobi identities (`d_l3`, `l3_d`),
   and the higher `jacobiator` identity on 4-tuples, together with the mixins `IsSkeletal`
   (`d = 0`) and `IsStrict` (`l3 = 0`).
3. **Skeletal classification**: for any `[G.IsSkeletal]`, the type synonyms `SkeletalZero G` and
   `SkeletalOne G` carry canonical `LieRing`/`LieAlgebra R` and `LieRingModule`/`LieModule R`
   structures such that `G.l3` is a Chevalley--Eilenberg 3-cocycle (`jacobiator_eq_ce_d`).
   Conversely, `ofThreeCocycle` turns any Chevalley--Eilenberg 3-cocycle into a skeletal Lie
   2-algebra, yielding the fiberwise bijection `skeletalFiberEquivThreeCocycle`.
4. **Homomorphisms (`LieAlgebra.LieTwoHom`)**: weak morphisms `(f0, f1, f2)` with identity
   `LieTwoHom.id` and composition `LieTwoHom.comp`.
5. **Endomorphism Lie 2-algebra, representations, and adjoint representation**: for any linear map
   `tau : V₁ →ₗ[R] V₀`, `TwoTermComplex.EndZero tau` is the Lie subalgebra of chain endomorphisms
   inside `Module.End R V₀ × Module.End R V₁`, and `TwoTermComplex.endLieTwo tau` is the strict
   Lie 2-algebra with differential `TwoTermComplex.endDelta tau`. A representation
   `LieTwoRep G tau` is a morphism `LieTwoHom G (TwoTermComplex.endLieTwo tau)`, instantiated by
   `LieTwoAlgebra.adjointRep G : LieTwoRep G G.d`.
6. **Concrete `[Nontrivial R]` witnesses**: `TwoTermComplex.endLieTwo (LinearMap.fst R R R)`
   provides a strict, non-skeletal, non-abelian Lie 2-algebra with nontrivial `l20`, `l21`, and
   `adjointRep`, while `heisenbergSkeletal R` (built on `TauCeti.heisenberg R` with `g1 = R` and
   determinant 3-cocycle) provides a skeletal, non-strict Lie 2-algebra with `l3 ≠ 0` and
   nontrivial `adjointRep`.

## Main declarations

* `AlternatingMap.eq_zero_of_basis_card_lt`, `LieAlgebra.ce_d_eq_zero_of_basis_card_lt`.
* `LieAlgebra.LieTwoAlgebra`, `LieAlgebra.LieTwoAlgebra.l20_skew`,
  `LieAlgebra.LieTwoAlgebra.l21Right`, `LieAlgebra.LieTwoAlgebra.l3Apply`,
  `LieAlgebra.LieTwoAlgebra.IsSkeletal`, `LieAlgebra.LieTwoAlgebra.IsStrict`.
* `LieAlgebra.LieTwoAlgebra.SkeletalZero`, `LieAlgebra.LieTwoAlgebra.SkeletalOne`,
  `LieAlgebra.LieTwoAlgebra.ofSkeletalZero`, `LieAlgebra.LieTwoAlgebra.ofSkeletalOne`,
  `LieAlgebra.LieTwoAlgebra.jacobiator_eq_ce_d`, `LieAlgebra.LieTwoAlgebra.ofThreeCocycle`,
  `LieAlgebra.LieTwoAlgebra.skeletalFiberEquivThreeCocycle`.
* `LieAlgebra.LieTwoHom`, `LieAlgebra.LieTwoHom.id`, `LieAlgebra.LieTwoHom.comp`.
* `LieAlgebra.TwoTermComplex.EndZero`, `LieAlgebra.TwoTermComplex.endDelta`,
  `LieAlgebra.TwoTermComplex.endLieTwo`, `LieAlgebra.TwoTermComplex.isStrict_endLieTwo`,
  `LieAlgebra.LieTwoRep`, `LieAlgebra.LieTwoAlgebra.adjointRep`.
* `LieAlgebra.heisenbergThreeForm`, `LieAlgebra.heisenbergSkeletal`,
  `LieAlgebra.not_isSkeletal_endLieTwo_fst`, `LieAlgebra.endLieTwo_fst_l20_ne_zero`,
  `LieAlgebra.endLieTwo_fst_l21_ne_zero`, `LieAlgebra.endLieTwo_fst_adjointRep_f0_ne_zero`,
  `LieAlgebra.endLieTwo_fst_adjointRep_f1_ne_zero`, `LieAlgebra.not_isStrict_heisenbergSkeletal`,
  `LieAlgebra.heisenbergSkeletal_l20_ne_zero`,
  `LieAlgebra.heisenbergSkeletal_adjointRep_f2_ne_zero`.

## References

* Jun Jiang, Yunhe Sheng, *Representations and cohomologies of relative Rota-Baxter Lie algebras
  and applications*, arXiv:2108.08294 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlternatingMap

/-- Any alternating map on a module admitting a finite basis `b` vanishes when its arity strictly
exceeds the cardinality of the basis index type. -/
theorem eq_zero_of_basis_card_lt {R M N ι ι' : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Fintype ι] [Fintype ι'] (b : Module.Basis ι R M)
    (hcard : Fintype.card ι < Fintype.card ι') (ω : M [⋀^ι']→ₗ[R] N) : ω = 0 :=
  Module.Basis.ext_alternating b fun v hv ↦
    absurd (Fintype.card_le_of_injective v hv) (not_le_of_gt hcard)

end AlternatingMap

namespace LieAlgebra

open TauCeti.LieModule.Cohomology

/-- Any Chevalley--Eilenberg `(n + 1)`-coboundary `d R L M n ω` vanishes identically whenever `L`
admits a finite basis of cardinality strictly less than `n + 1`. -/
theorem ce_d_eq_zero_of_basis_card_lt {R L M ι : Type*}
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [Fintype ι] (b : Module.Basis ι R L) {n : ℕ} (hcard : Fintype.card ι < n + 1)
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    TauCeti.LieModule.Cohomology.d R L M n ω = 0 :=
  AlternatingMap.eq_zero_of_basis_card_lt b (by simpa using hcard) _

/-! ### 1. Alternating tuple helpers (private) -/

section Helpers

private lemma comp_vecTwo_fun {α β : Type*} (f : α → β) (x y : α) :
    (fun i ↦ f (![x, y] i)) = ![f x, f y] := by
  ext i; fin_cases i <;> rfl

private lemma alt2_swap {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) :
    f ![y, x] = -f ![x, y] := by
  have h : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [← h, f.map_swap ![x, y] (by decide)]

private lemma alt2_add_left {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x₁ x₂ y : M) :
    f ![x₁ + x₂, y] = f ![x₁, y] + f ![x₂, y] := by
  have hupd : ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by
    ext i; fin_cases i <;> rfl
  rw [hupd, f.map_update_add, h1, h2]

private lemma alt3_swap01 {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    ω ![y, x, z] = -ω ![x, y, z] := by
  have h : ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
    ext i; fin_cases i <;> rfl
  rw [← h, ω.map_swap ![x, y, z] (by decide)]

private lemma alt3_swap12 {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    ω ![x, z, y] = -ω ![x, y, z] := by
  have h : ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] := by
    ext i; fin_cases i <;> rfl
  rw [← h, ω.map_swap ![x, y, z] (by decide)]

private lemma alt3_cyclic_left {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    ω ![y, z, x] = ω ![x, y, z] := by
  rw [← neg_neg (ω ![x, y, z]), ← alt3_swap01 ω x y z, ← alt3_swap12 ω y x z]

private lemma alt3_cyclic_right {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    ω ![z, x, y] = ω ![x, y, z] :=
  (alt3_cyclic_left ω z x y).symm

private lemma alt3_neg_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ω : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    ω ![-x, y, z] = -ω ![x, y, z] := by
  have hupd : ![-x, y, z] = Function.update ![x, y, z] 0 (-x) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] 0 x = ![x, y, z] := by
    ext i; fin_cases i <;> rfl
  rw [hupd, ω.map_update_neg, h1]

end Helpers

/-! ### 2. Lie 2-Algebras (`2`-Term `L_∞`-Algebras) -/

/-- A **Lie 2-algebra** (2-term $L_\infty$-algebra) over a commutative ring `R`, consisting of a
2-term chain complex `d : g₁ →ₗ[R] g₀`, bilinear degree-0 and mixed brackets `l20` and `l21`, and
an alternating ternary bracket `l3 : g₀ [⋀^Fin 3]→ₗ[R] g₁` satisfying the homotopy Lie axioms. -/
@[ext]
structure LieTwoAlgebra (R : Type*) [CommRing R] (g0 g1 : Type*)
    [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1] where
  /-- The differential `d : g₁ →ₗ[R] g₀`. -/
  d : g1 →ₗ[R] g0
  /-- The degree-zero bilinear bracket `l₂ : g₀ × g₀ → g₀`. -/
  l20 : g0 →ₗ[R] g0 →ₗ[R] g0
  /-- Alternating property of `l20`: `l₂(x, x) = 0`. -/
  l20_self : ∀ x : g0, l20 x x = 0
  /-- The mixed bilinear bracket `l₂ : g₀ × g₁ → g₁`. -/
  l21 : g0 →ₗ[R] g1 →ₗ[R] g1
  /-- The alternating ternary bracket (Jacobiator homotopy) `l₃ : ∧³ g₀ → g₁`. -/
  l3 : g0 [⋀^Fin 3]→ₗ[R] g1
  /-- Differential equivariance: `d(l₂(x, α)) = l₂(x, d α)`. -/
  d_l21 : ∀ x : g0, ∀ α : g1, d (l21 x α) = l20 x (d α)
  /-- Skew-symmetry across `d`: `l₂(d α, β) = -l₂(d β, α)`. -/
  l21_d_skew : ∀ α β : g1, l21 (d α) β = -l21 (d β) α
  /-- Homotopy Jacobi identity in degree zero: `d(l₃(x, y, z)) = ∑_{cyc} l₂(x, l₂(y, z))`. -/
  d_l3 : ∀ x y z : g0, d (l3 ![x, y, z]) = l20 x (l20 y z) + l20 y (l20 z x) + l20 z (l20 x y)
  /-- Mixed homotopy Jacobi identity: `l₃(x, y, d α) = l₂(x, l₂(y, α)) - l₂(y, l₂(x, α)) -
  l₂(l₂(x, y), α)`. -/
  l3_d : ∀ x y : g0, ∀ α : g1,
    l3 ![x, y, d α] = l21 x (l21 y α) - l21 y (l21 x α) - l21 (l20 x y) α
  /-- Higher Jacobiator identity (`d_CE l₃ = 0` in the homotopy sense). -/
  jacobiator : ∀ v : Fin 4 → g0,
    (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • l21 (v i) (l3 (i.removeNth v))) +
      (∑ i : Fin 3, ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        l3 (Matrix.vecCons (l20 (v i.castSucc) (v j.succ))
          (j.removeNth (i.castSucc.removeNth v)))) = 0

namespace LieTwoAlgebra

section Basic

variable {R g0 g1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]
variable (G : LieTwoAlgebra R g0 g1)

/-- Skew-symmetry of the degree-zero bracket: `l₂(x, y) = -l₂(y, x)`. -/
theorem l20_skew (x y : g0) : G.l20 x y = -G.l20 y x := by
  have h := G.l20_self (x + y)
  rw [G.l20.map_add x y, LinearMap.add_apply, LinearMap.map_add, LinearMap.map_add,
    G.l20_self x, G.l20_self y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Right mixed bracket `l₂(α, x) := -l₂(x, α)`, packaged as a bilinear map `g₁ →ₗ[R] g₀ →ₗ[R] g₁`.
-/
def l21Right : g1 →ₗ[R] g0 →ₗ[R] g1 := -G.l21.flip

/-- Definitional formula for `LieTwoAlgebra.l21Right`. -/
theorem l21Right_def : G.l21Right = -G.l21.flip := rfl

@[simp, grind =]
theorem l21Right_apply (α : g1) (x : g0) : G.l21Right α x = -G.l21 x α := rfl

/-- Equivariance of `d` on the right mixed bracket: `d(l₂(α, x)) = l₂(d α, x)`. -/
theorem d_l21Right (α : g1) (x : g0) : G.d (G.l21Right α x) = G.l20 (G.d α) x := by
  rw [l21Right_apply, map_neg, G.d_l21, G.l20_skew x (G.d α), neg_neg]

/-- Skew-symmetry across `d` in terms of `l21Right`: `l₂(α, d β) = -l₂(β, d α)`. -/
theorem l21Right_d_skew (α β : g1) : G.l21Right α (G.d β) = -G.l21Right β (G.d α) := by
  rw [l21Right_apply, l21Right_apply, G.l21_d_skew β α, neg_neg]

/-- Evaluation helper `G.l3Apply x y z := G.l3 ![x, y, z]` for the ternary bracket. -/
def l3Apply (x y z : g0) : g1 := G.l3 ![x, y, z]

/-- Definitional formula for `LieTwoAlgebra.l3Apply`. -/
theorem l3Apply_def (x y z : g0) : G.l3Apply x y z = G.l3 ![x, y, z] := rfl

/-- Cyclic symmetry of `l3Apply`. -/
theorem l3Apply_cyclic (x y z : g0) : G.l3Apply y z x = G.l3Apply x y z :=
  alt3_cyclic_left G.l3 x y z

/-- Skew-symmetry of `l3Apply` in the first two arguments. -/
theorem l3Apply_skew_left (x y z : g0) : G.l3Apply y x z = -G.l3Apply x y z :=
  alt3_swap01 G.l3 x y z

/-- Skew-symmetry of `l3Apply` in the last two arguments. -/
theorem l3Apply_skew_right (x y z : g0) : G.l3Apply x z y = -G.l3Apply x y z :=
  alt3_swap12 G.l3 x y z

@[simp]
theorem l3Apply_self_left (x z : g0) : G.l3Apply x x z = 0 :=
  G.l3.map_eq_zero_of_eq ![x, x, z] (i := 0) (j := 1) rfl (by decide)

@[simp]
theorem l3Apply_self_right (x y : g0) : G.l3Apply x y y = 0 :=
  G.l3.map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)

@[simp]
theorem l3Apply_self_outer (x y : g0) : G.l3Apply x y x = 0 :=
  G.l3.map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide)

@[simp]
theorem l3Apply_zero_left (y z : g0) : G.l3Apply 0 y z = 0 :=
  G.l3.map_coord_zero 0 rfl

@[simp]
theorem l3Apply_zero_mid (x z : g0) : G.l3Apply x 0 z = 0 :=
  G.l3.map_coord_zero 1 rfl

@[simp]
theorem l3Apply_zero_right (x y : g0) : G.l3Apply x y 0 = 0 :=
  G.l3.map_coord_zero 2 rfl

/-- A Lie 2-algebra is **skeletal** if its differential `d` vanishes identically. -/
class IsSkeletal (G : LieTwoAlgebra R g0 g1) : Prop where
  /-- Vanishing of the differential `d`. -/
  d_eq_zero : G.d = 0

/-- Definitional unfolding of `LieTwoAlgebra.IsSkeletal`. -/
theorem isSkeletal_def : G.IsSkeletal = (G.d = 0) :=
  propext ⟨fun h ↦ h.d_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Characterization of `LieTwoAlgebra.IsSkeletal`. -/
@[simp, grind =]
theorem isSkeletal_iff : G.IsSkeletal ↔ G.d = 0 :=
  ⟨fun h ↦ h.d_eq_zero, fun h ↦ ⟨h⟩⟩

@[simp]
theorem d_apply_of_isSkeletal [G.IsSkeletal] (α : g1) : G.d α = 0 := by
  rw [IsSkeletal.d_eq_zero (G := G), LinearMap.zero_apply]

/-- In a skeletal Lie 2-algebra, `l20` satisfies the ordinary Jacobi identity. -/
theorem jacobi_of_isSkeletal [G.IsSkeletal] (x y z : g0) :
    G.l20 x (G.l20 y z) + G.l20 y (G.l20 z x) + G.l20 z (G.l20 x y) = 0 := by
  rw [← G.d_l3 x y z, G.d_apply_of_isSkeletal]

/-- In a skeletal Lie 2-algebra, `l21` satisfies the Lie module Leibniz identity. -/
theorem leibniz_l21_of_isSkeletal [G.IsSkeletal] (x y : g0) (α : g1) :
    G.l21 x (G.l21 y α) = G.l21 (G.l20 x y) α + G.l21 y (G.l21 x α) := by
  have h := G.l3_d x y α
  rw [G.d_apply_of_isSkeletal α, G.l3.map_coord_zero 2 rfl] at h
  have h0 : G.l21 x (G.l21 y α) - G.l21 y (G.l21 x α) = G.l21 (G.l20 x y) α :=
    sub_eq_zero.mp h.symm
  exact eq_add_of_sub_eq h0

/-- A Lie 2-algebra is **strict** if its ternary bracket `l3` vanishes identically. -/
class IsStrict (G : LieTwoAlgebra R g0 g1) : Prop where
  /-- Vanishing of the ternary bracket `l3`. -/
  l3_eq_zero : G.l3 = 0

/-- Definitional unfolding of `LieTwoAlgebra.IsStrict`. -/
theorem isStrict_def : G.IsStrict = (G.l3 = 0) :=
  propext ⟨fun h ↦ h.l3_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Characterization of `LieTwoAlgebra.IsStrict`. -/
@[simp, grind =]
theorem isStrict_iff : G.IsStrict ↔ G.l3 = 0 :=
  ⟨fun h ↦ h.l3_eq_zero, fun h ↦ ⟨h⟩⟩

@[simp]
theorem l3_apply_of_isStrict [G.IsStrict] (v : Fin 3 → g0) : G.l3 v = 0 := by
  rw [IsStrict.l3_eq_zero (G := G), zero_apply]

/-- In a strict Lie 2-algebra, `l20` satisfies the ordinary Jacobi identity. -/
theorem jacobi_of_isStrict [G.IsStrict] (x y z : g0) :
    G.l20 x (G.l20 y z) + G.l20 y (G.l20 z x) + G.l20 z (G.l20 x y) = 0 := by
  rw [← G.d_l3 x y z, G.l3_apply_of_isStrict, map_zero]

/-- In a strict Lie 2-algebra, `l21` satisfies the Lie module Leibniz identity. -/
theorem leibniz_l21_of_isStrict [G.IsStrict] (x y : g0) (α : g1) :
    G.l21 x (G.l21 y α) = G.l21 (G.l20 x y) α + G.l21 y (G.l21 x α) := by
  have h := G.l3_d x y α
  rw [G.l3_apply_of_isStrict] at h
  have h0 : G.l21 x (G.l21 y α) - G.l21 y (G.l21 x α) = G.l21 (G.l20 x y) α :=
    sub_eq_zero.mp h.symm
  exact eq_add_of_sub_eq h0

end Basic

/-! ### 3. Skeletal Lie 2-Algebras and Chevalley--Eilenberg 3-Cocycles -/

section Skeletal

variable {R g0 g1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]

/-- Type synonym equipping `g0` with the Lie algebra structure induced by a skeletal Lie 2-algebra
`G`. -/
def SkeletalZero (_G : LieTwoAlgebra R g0 g1) : Type _ := g0

/-- Type synonym equipping `g1` with the `SkeletalZero G`-Lie module structure induced by a
skeletal Lie 2-algebra `G`. -/
def SkeletalOne (_G : LieTwoAlgebra R g0 g1) : Type _ := g1

/-- Additive commutative group structure on `SkeletalZero G`, inherited from `g0`. -/
instance instAddCommGroupSkeletalZero (G : LieTwoAlgebra R g0 g1) :
    AddCommGroup (SkeletalZero G) :=
  inferInstanceAs (AddCommGroup g0)

/-- `R`-module structure on `SkeletalZero G`, inherited from `g0`. -/
instance instModuleSkeletalZero (G : LieTwoAlgebra R g0 g1) :
    Module R (SkeletalZero G) :=
  inferInstanceAs (Module R g0)

/-- Additive commutative group structure on `SkeletalOne G`, inherited from `g1`. -/
instance instAddCommGroupSkeletalOne (G : LieTwoAlgebra R g0 g1) :
    AddCommGroup (SkeletalOne G) :=
  inferInstanceAs (AddCommGroup g1)

/-- `R`-module structure on `SkeletalOne G`, inherited from `g1`. -/
instance instModuleSkeletalOne (G : LieTwoAlgebra R g0 g1) :
    Module R (SkeletalOne G) :=
  inferInstanceAs (Module R g1)

/-- Canonical `R`-linear equivalence `SkeletalZero G ≃ₗ[R] g0`. -/
def ofSkeletalZero (G : LieTwoAlgebra R g0 g1) : SkeletalZero G ≃ₗ[R] g0 :=
  LinearEquiv.refl R g0

/-- Canonical `R`-linear equivalence `SkeletalOne G ≃ₗ[R] g1`. -/
def ofSkeletalOne (G : LieTwoAlgebra R g0 g1) : SkeletalOne G ≃ₗ[R] g1 :=
  LinearEquiv.refl R g1

@[simp, grind =]
theorem ofSkeletalZero_apply (G : LieTwoAlgebra R g0 g1) (x : SkeletalZero G) :
    ofSkeletalZero G x = x := rfl

@[simp, grind =]
theorem ofSkeletalZero_symm_apply (G : LieTwoAlgebra R g0 g1) (x : g0) :
    (ofSkeletalZero G).symm x = x := rfl

@[simp, grind =]
theorem ofSkeletalOne_apply (G : LieTwoAlgebra R g0 g1) (α : SkeletalOne G) :
    ofSkeletalOne G α = α := rfl

@[simp, grind =]
theorem ofSkeletalOne_symm_apply (G : LieTwoAlgebra R g0 g1) (α : g1) :
    (ofSkeletalOne G).symm α = α := rfl

/-- The Lie ring structure on `SkeletalZero G` when `[G.IsSkeletal]`, with bracket `G.l20`. -/
instance instLieRingSkeletalZero (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] :
    LieRing (SkeletalZero G) where
  bracket x y := (ofSkeletalZero G).symm (G.l20 (ofSkeletalZero G x) (ofSkeletalZero G y))
  add_lie x y z := by
    change G.l20 (ofSkeletalZero G (x + y)) (ofSkeletalZero G z) =
      G.l20 (ofSkeletalZero G x) (ofSkeletalZero G z) +
        G.l20 (ofSkeletalZero G y) (ofSkeletalZero G z)
    rw [map_add (ofSkeletalZero G), G.l20.map_add, LinearMap.add_apply]
  lie_add x y z := by
    change G.l20 (ofSkeletalZero G x) (ofSkeletalZero G (y + z)) =
      G.l20 (ofSkeletalZero G x) (ofSkeletalZero G y) +
        G.l20 (ofSkeletalZero G x) (ofSkeletalZero G z)
    rw [map_add (ofSkeletalZero G), (G.l20 (ofSkeletalZero G x)).map_add]
  lie_self x := G.l20_self (ofSkeletalZero G x)
  leibniz_lie x y z := by
    have h := G.jacobi_of_isSkeletal (ofSkeletalZero G x) (ofSkeletalZero G y) (ofSkeletalZero G z)
    change G.l20 x (G.l20 y z) + G.l20 y (G.l20 z x) + G.l20 z (G.l20 x y) = 0 at h
    rw [G.l20_skew z x, map_neg, G.l20_skew z (G.l20 x y)] at h
    change G.l20 x (G.l20 y z) = G.l20 (G.l20 x y) z + G.l20 y (G.l20 x z)
    have hsub : G.l20 x (G.l20 y z) - (G.l20 (G.l20 x y) z + G.l20 y (G.l20 x z)) = 0 := by
      calc G.l20 x (G.l20 y z) - (G.l20 (G.l20 x y) z + G.l20 y (G.l20 x z))
          = G.l20 x (G.l20 y z) + -G.l20 y (G.l20 x z) + -G.l20 (G.l20 x y) z := by abel
        _ = 0 := h
    exact sub_eq_zero.mp hsub

/-- The `R`-Lie algebra structure on `SkeletalZero G` when `[G.IsSkeletal]`. -/
instance instLieAlgebraSkeletalZero (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] :
    LieAlgebra R (SkeletalZero G) where
  lie_smul t x y := by
    change G.l20 (ofSkeletalZero G x) (ofSkeletalZero G (t • y)) =
      t • G.l20 (ofSkeletalZero G x) (ofSkeletalZero G y)
    rw [map_smul (ofSkeletalZero G), (G.l20 (ofSkeletalZero G x)).map_smul]

/-- The `SkeletalZero G`-Lie ring module structure on `SkeletalOne G` when `[G.IsSkeletal]`,
with action `G.l21`. -/
instance instLieRingModuleSkeletal (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] :
    LieRingModule (SkeletalZero G) (SkeletalOne G) where
  bracket x α := (ofSkeletalOne G).symm (G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α))
  add_lie x y α := by
    change G.l21 (ofSkeletalZero G (x + y)) (ofSkeletalOne G α) =
      G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α) +
        G.l21 (ofSkeletalZero G y) (ofSkeletalOne G α)
    rw [map_add (ofSkeletalZero G), G.l21.map_add, LinearMap.add_apply]
  lie_add x α β := by
    change G.l21 (ofSkeletalZero G x) (ofSkeletalOne G (α + β)) =
      G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α) +
        G.l21 (ofSkeletalZero G x) (ofSkeletalOne G β)
    rw [map_add (ofSkeletalOne G), (G.l21 (ofSkeletalZero G x)).map_add]
  leibniz_lie x y α :=
    G.leibniz_l21_of_isSkeletal (ofSkeletalZero G x) (ofSkeletalZero G y) (ofSkeletalOne G α)

/-- The `SkeletalZero G`-Lie module structure on `SkeletalOne G` when `[G.IsSkeletal]`. -/
instance instLieModuleSkeletal (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] :
    LieModule R (SkeletalZero G) (SkeletalOne G) where
  smul_lie t x α := by
    change G.l21 (ofSkeletalZero G (t • x)) (ofSkeletalOne G α) =
      t • G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α)
    rw [map_smul (ofSkeletalZero G), G.l21.map_smul, LinearMap.smul_apply]
  lie_smul t x α := by
    change G.l21 (ofSkeletalZero G x) (ofSkeletalOne G (t • α)) =
      t • G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α)
    rw [map_smul (ofSkeletalOne G), (G.l21 (ofSkeletalZero G x)).map_smul]

@[simp]
theorem skeletalZero_bracket (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] (x y : SkeletalZero G) :
    ⁅x, y⁆ = (ofSkeletalZero G).symm (G.l20 (ofSkeletalZero G x) (ofSkeletalZero G y)) := rfl

@[simp]
theorem skeletalOne_bracket (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal]
    (x : SkeletalZero G) (α : SkeletalOne G) :
    ⁅x, α⁆ = (ofSkeletalOne G).symm (G.l21 (ofSkeletalZero G x) (ofSkeletalOne G α)) := rfl

/-- For any skeletal Lie 2-algebra `G`, the ternary bracket `G.l3` is a Chevalley--Eilenberg
3-cocycle of `SkeletalZero G` with coefficients in `SkeletalOne G`. -/
theorem jacobiator_eq_ce_d (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] :
    TauCeti.LieModule.Cohomology.d R (SkeletalZero G) (SkeletalOne G) 3 G.l3 = 0 := by
  ext v
  let ω : (SkeletalZero G) [⋀^Fin 3]→ₗ[R] (SkeletalOne G) :=
    (ofSkeletalOne G).symm.toLinearMap.compAlternatingMap
      (G.l3.compLinearMap (ofSkeletalZero G).toLinearMap)
  have hω : ω = G.l3 := by ext w; rfl
  have hd := d_succ_apply (n := 2) ω v
  have hgoal : (TauCeti.LieModule.Cohomology.d R (SkeletalZero G) (SkeletalOne G) 3 ω) v = 0 := by
    rw [hd]
    exact G.jacobiator v
  change (TauCeti.LieModule.Cohomology.d R (SkeletalZero G) (SkeletalOne G) 3
    (G.l3 : (SkeletalZero G) [⋀^Fin 3]→ₗ[R] (SkeletalOne G))) v = 0
  rw [← hω]
  exact hgoal

end Skeletal

section Classification

variable {R g0 g1 : Type*} [CommRing R]
  [LieRing g0] [LieAlgebra R g0] [AddCommGroup g1] [Module R g1]
  [LieRingModule g0 g1] [LieModule R g0 g1]

/-- Construct a skeletal Lie 2-algebra from a Lie algebra `g0`, a `g0`-Lie module `g1`, and a
Chevalley--Eilenberg 3-cocycle `ω ∈ ker (d R g0 g1 3)`. -/
def ofThreeCocycle
    (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3)) :
    LieTwoAlgebra R g0 g1 where
  d := 0
  l20 := LinearMap.mk₂ R (fun x y : g0 ↦ ⁅x, y⁆)
    (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
    (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)
  l20_self := lie_self
  l21 := LinearMap.mk₂ R (fun (x : g0) (α : g1) ↦ ⁅x, α⁆)
    (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
    (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)
  l3 := ω.val
  d_l21 _ _ := (lie_zero _).symm
  l21_d_skew _ _ := by simp
  d_l3 x y z := by simpa using (lie_jacobi (x := x) (y := y) (z := z)).symm
  l3_d x y α := by
    have h0 : ω.val ![x, y, (0 : g0)] = 0 := ω.val.map_coord_zero 2 (by simp)
    change ω.val ![x, y, (0 : g0)] = ⁅x, ⁅y, α⁆⁆ - ⁅y, ⁅x, α⁆⁆ - ⁅⁅x, y⁆, α⁆
    rw [h0, leibniz_lie x y α]
    abel
  jacobiator v := by
    have hd : TauCeti.LieModule.Cohomology.d R g0 g1 3 ω.val v = 0 := by
      rw [LinearMap.mem_ker.mp ω.property, zero_apply]
    rw [d_succ_apply] at hd
    exact hd

/-- Every Lie 2-algebra constructed from a 3-cocycle via `ofThreeCocycle` is skeletal. -/
instance instIsSkeletalOfThreeCocycle
    (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3)) :
    (ofThreeCocycle ω).IsSkeletal := ⟨rfl⟩

@[simp]
theorem ofThreeCocycle_d (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3)) :
    (ofThreeCocycle ω).d = 0 := rfl

@[simp]
theorem ofThreeCocycle_l20 (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3))
    (x y : g0) : (ofThreeCocycle ω).l20 x y = ⁅x, y⁆ := rfl

@[simp]
theorem ofThreeCocycle_l21 (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3))
    (x : g0) (α : g1) : (ofThreeCocycle ω).l21 x α = ⁅x, α⁆ := rfl

@[simp]
theorem ofThreeCocycle_l3 (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3)) :
    (ofThreeCocycle ω).l3 = ω.val := rfl

/-- Fiberwise bijection classifying skeletal Lie 2-algebras over a fixed Lie algebra `g0` and
Lie module `g1` by Chevalley--Eilenberg 3-cocycles `ker (d R g0 g1 3)`. -/
def skeletalFiberEquivThreeCocycle :
    { G : LieTwoAlgebra R g0 g1 //
        G.d = 0 ∧ (∀ x y : g0, G.l20 x y = ⁅x, y⁆) ∧ (∀ (x : g0) (α : g1), G.l21 x α = ⁅x, α⁆) } ≃
      LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3) where
  toFun G := ⟨G.val.l3, by
    rw [LinearMap.mem_ker]
    ext v
    rw [d_succ_apply]
    have hjac := G.val.jacobiator v
    simp only [G.property.2.1, G.property.2.2] at hjac
    exact hjac⟩
  invFun ω := ⟨ofThreeCocycle ω, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  left_inv G := by
    apply Subtype.ext
    ext α
    · simp [G.property.1]
    · exact (G.property.2.1 _ _).symm
    · exact (G.property.2.2 _ _).symm
    · rfl
  right_inv _ := Subtype.ext rfl

@[simp]
theorem skeletalFiberEquivThreeCocycle_apply
    (G : { G : LieTwoAlgebra R g0 g1 //
      G.d = 0 ∧ (∀ x y : g0, G.l20 x y = ⁅x, y⁆) ∧ (∀ (x : g0) (α : g1), G.l21 x α = ⁅x, α⁆) }) :
    (skeletalFiberEquivThreeCocycle G : g0 [⋀^Fin 3]→ₗ[R] g1) = G.val.l3 := rfl

@[simp]
theorem skeletalFiberEquivThreeCocycle_symm_apply
    (ω : LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3)) :
    (skeletalFiberEquivThreeCocycle.symm ω).val = ofThreeCocycle ω := rfl

end Classification

end LieTwoAlgebra

/-! ### 4. Morphisms of Lie 2-Algebras (`LieTwoHom`) -/

section Hom

variable {R g0 g1 g0' g1' g0'' g1'' g0''' g1''' : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]
  [AddCommGroup g0'] [Module R g0'] [AddCommGroup g1'] [Module R g1']
  [AddCommGroup g0''] [Module R g0''] [AddCommGroup g1''] [Module R g1'']
  [AddCommGroup g0'''] [Module R g0'''] [AddCommGroup g1'''] [Module R g1''']

/-- A homomorphism of Lie 2-algebras from `G` to `G'` consists of linear maps `f₀ : g₀ →ₗ[R] g₀'`,
`f₁ : g₁ →ₗ[R] g₁'`, and an alternating bilinear homotopy `f₂ : g₀ [⋀^Fin 2]→ₗ[R] g₁'`
compatible with `d`, `l20`, `l21`, and `l3`. -/
@[ext]
structure LieTwoHom (G : LieTwoAlgebra R g0 g1) (G' : LieTwoAlgebra R g0' g1') where
  /-- The degree-zero linear component `f₀ : g₀ →ₗ[R] g₀'`. -/
  f0 : g0 →ₗ[R] g0'
  /-- The degree-one linear component `f₁ : g₁ →ₗ[R] g₁'`. -/
  f1 : g1 →ₗ[R] g1'
  /-- The homotopy alternating bilinear component `f₂ : ∧² g₀ → g₁'`. -/
  f2 : g0 [⋀^Fin 2]→ₗ[R] g1'
  /-- Chain-map compatibility: `f₀(d α) = d'(f₁ α)`. -/
  d_comp : ∀ α : g1, f0 (G.d α) = G'.d (f1 α)
  /-- Binary degree-zero bracket compatibility up to `d' ∘ f₂`. -/
  map_l20 : ∀ x y : g0, f0 (G.l20 x y) - G'.l20 (f0 x) (f0 y) = G'.d (f2 ![x, y])
  /-- Mixed bracket compatibility up to `f₂(·, d(·))`. -/
  map_l21 : ∀ (x : g0) (α : g1), f1 (G.l21 x α) - G'.l21 (f0 x) (f1 α) = f2 ![x, G.d α]
  /-- Homotopy compatibility for the ternary brackets `l₃` and `l₃'`. -/
  map_l3 : ∀ x y z : g0,
    f2 ![G.l20 x y, z] + f2 ![G.l20 y z, x] + f2 ![G.l20 z x, y] + f1 (G.l3 ![x, y, z]) =
      G'.l21 (f0 x) (f2 ![y, z]) + G'.l21 (f0 y) (f2 ![z, x]) + G'.l21 (f0 z) (f2 ![x, y]) +
        G'.l3 ![f0 x, f0 y, f0 z]

namespace LieTwoHom

/-- The identity morphism on a Lie 2-algebra `G`. -/
def id (G : LieTwoAlgebra R g0 g1) : LieTwoHom G G where
  f0 := LinearMap.id
  f1 := LinearMap.id
  f2 := 0
  d_comp _ := rfl
  map_l20 _ _ := by simp
  map_l21 _ _ := by simp
  map_l3 _ _ _ := by simp

@[simp]
theorem id_f0 (G : LieTwoAlgebra R g0 g1) : (id G).f0 = LinearMap.id := rfl

@[simp]
theorem id_f1 (G : LieTwoAlgebra R g0 g1) : (id G).f1 = LinearMap.id := rfl

@[simp]
theorem id_f2 (G : LieTwoAlgebra R g0 g1) : (id G).f2 = 0 := rfl

/-- Composition `H.comp F` of two Lie 2-algebra homomorphisms `F : G → G'` and `H : G' → G''`. -/
def comp {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    {G'' : LieTwoAlgebra R g0'' g1''}
    (H : LieTwoHom G' G'') (F : LieTwoHom G G') : LieTwoHom G G'' where
  f0 := H.f0 ∘ₗ F.f0
  f1 := H.f1 ∘ₗ F.f1
  f2 := H.f1.compAlternatingMap F.f2 + H.f2.compLinearMap F.f0
  d_comp α := by simp only [LinearMap.comp_apply, F.d_comp, H.d_comp]
  map_l20 x y := by
    have hf := congrArg H.f0 (F.map_l20 x y)
    have hh := H.map_l20 (F.f0 x) (F.f0 y)
    simp only [map_sub, H.d_comp] at hf
    simp only [LinearMap.comp_apply, add_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, comp_vecTwo_fun,
      map_add]
    rw [← hf, ← hh]
    abel
  map_l21 x α := by
    have hf := congrArg H.f1 (F.map_l21 x α)
    have hh := H.map_l21 (F.f0 x) (F.f1 α)
    simp only [map_sub] at hf
    simp only [LinearMap.comp_apply, add_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, comp_vecTwo_fun]
    rw [F.d_comp, ← hf, ← hh]
    abel
  map_l3 x y z := by
    have hf3 := congrArg H.f1 (F.map_l3 x y z)
    have hh3 := H.map_l3 (F.f0 x) (F.f0 y) (F.f0 z)
    have hxy : F.f0 (G.l20 x y) = G'.l20 (F.f0 x) (F.f0 y) + G'.d (F.f2 ![x, y]) :=
      eq_add_of_sub_eq (F.map_l20 x y) |>.trans (add_comm _ _)
    have hyz : F.f0 (G.l20 y z) = G'.l20 (F.f0 y) (F.f0 z) + G'.d (F.f2 ![y, z]) :=
      eq_add_of_sub_eq (F.map_l20 y z) |>.trans (add_comm _ _)
    have hzx : F.f0 (G.l20 z x) = G'.l20 (F.f0 z) (F.f0 x) + G'.d (F.f2 ![z, x]) :=
      eq_add_of_sub_eq (F.map_l20 z x) |>.trans (add_comm _ _)
    have hd (a b c : g0) :
        H.f2 ![G'.d (F.f2 ![a, b]), F.f0 c] =
          G''.l21 (H.f0 (F.f0 c)) (H.f1 (F.f2 ![a, b])) -
            H.f1 (G'.l21 (F.f0 c) (F.f2 ![a, b])) := by
      rw [alt2_swap H.f2 (F.f0 c) (G'.d (F.f2 ![a, b])), ← H.map_l21 (F.f0 c) (F.f2 ![a, b])]
      abel
    simp only [LinearMap.comp_apply, add_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, comp_vecTwo_fun]
    rw [hxy, hyz, hzx, alt2_add_left, alt2_add_left, alt2_add_left, hd x y z, hd y z x, hd z x y]
    simp only [map_add] at hf3
    have h1 :
        H.f1 (F.f2 ![G.l20 x y, z]) + H.f1 (F.f2 ![G.l20 y z, x]) +
            H.f1 (F.f2 ![G.l20 z x, y]) + H.f1 (F.f1 (G.l3 ![x, y, z])) =
          H.f1 (G'.l21 (F.f0 x) (F.f2 ![y, z])) + H.f1 (G'.l21 (F.f0 y) (F.f2 ![z, x])) +
            H.f1 (G'.l21 (F.f0 z) (F.f2 ![x, y])) + H.f1 (G'.l3 ![F.f0 x, F.f0 y, F.f0 z]) := hf3
    calc
      (H.f1 (F.f2 ![G.l20 x y, z]) +
          (H.f2 ![G'.l20 (F.f0 x) (F.f0 y), F.f0 z] +
            (G''.l21 (H.f0 (F.f0 z)) (H.f1 (F.f2 ![x, y])) -
              H.f1 (G'.l21 (F.f0 z) (F.f2 ![x, y]))))) +
        (H.f1 (F.f2 ![G.l20 y z, x]) +
          (H.f2 ![G'.l20 (F.f0 y) (F.f0 z), F.f0 x] +
            (G''.l21 (H.f0 (F.f0 x)) (H.f1 (F.f2 ![y, z])) -
              H.f1 (G'.l21 (F.f0 x) (F.f2 ![y, z]))))) +
        (H.f1 (F.f2 ![G.l20 z x, y]) +
          (H.f2 ![G'.l20 (F.f0 z) (F.f0 x), F.f0 y] +
            (G''.l21 (H.f0 (F.f0 y)) (H.f1 (F.f2 ![z, x])) -
              H.f1 (G'.l21 (F.f0 y) (F.f2 ![z, x]))))) +
        H.f1 (F.f1 (G.l3 ![x, y, z]))
          = (H.f1 (F.f2 ![G.l20 x y, z]) + H.f1 (F.f2 ![G.l20 y z, x]) +
                H.f1 (F.f2 ![G.l20 z x, y]) + H.f1 (F.f1 (G.l3 ![x, y, z]))) -
              (H.f1 (G'.l21 (F.f0 x) (F.f2 ![y, z])) + H.f1 (G'.l21 (F.f0 y) (F.f2 ![z, x])) +
                H.f1 (G'.l21 (F.f0 z) (F.f2 ![x, y]))) +
            (H.f2 ![G'.l20 (F.f0 x) (F.f0 y), F.f0 z] + H.f2 ![G'.l20 (F.f0 y) (F.f0 z), F.f0 x] +
              H.f2 ![G'.l20 (F.f0 z) (F.f0 x), F.f0 y]) +
            (G''.l21 (H.f0 (F.f0 x)) (H.f1 (F.f2 ![y, z])) +
              G''.l21 (H.f0 (F.f0 y)) (H.f1 (F.f2 ![z, x])) +
              G''.l21 (H.f0 (F.f0 z)) (H.f1 (F.f2 ![x, y]))) := by abel
      _ = H.f1 (G'.l3 ![F.f0 x, F.f0 y, F.f0 z]) +
            (H.f2 ![G'.l20 (F.f0 x) (F.f0 y), F.f0 z] + H.f2 ![G'.l20 (F.f0 y) (F.f0 z), F.f0 x] +
              H.f2 ![G'.l20 (F.f0 z) (F.f0 x), F.f0 y]) +
            (G''.l21 (H.f0 (F.f0 x)) (H.f1 (F.f2 ![y, z])) +
              G''.l21 (H.f0 (F.f0 y)) (H.f1 (F.f2 ![z, x])) +
              G''.l21 (H.f0 (F.f0 z)) (H.f1 (F.f2 ![x, y]))) := by
          rw [h1]; abel
      _ = (G''.l21 (H.f0 (F.f0 x)) (H.f2 ![F.f0 y, F.f0 z]) +
              G''.l21 (H.f0 (F.f0 y)) (H.f2 ![F.f0 z, F.f0 x]) +
              G''.l21 (H.f0 (F.f0 z)) (H.f2 ![F.f0 x, F.f0 y]) +
              G''.l3 ![H.f0 (F.f0 x), H.f0 (F.f0 y), H.f0 (F.f0 z)]) +
            (G''.l21 (H.f0 (F.f0 x)) (H.f1 (F.f2 ![y, z])) +
              G''.l21 (H.f0 (F.f0 y)) (H.f1 (F.f2 ![z, x])) +
              G''.l21 (H.f0 (F.f0 z)) (H.f1 (F.f2 ![x, y]))) := by
          rw [← hh3]; abel
      _ = G''.l21 (H.f0 (F.f0 x)) (H.f1 (F.f2 ![y, z]) + H.f2 ![F.f0 y, F.f0 z]) +
            G''.l21 (H.f0 (F.f0 y)) (H.f1 (F.f2 ![z, x]) + H.f2 ![F.f0 z, F.f0 x]) +
            G''.l21 (H.f0 (F.f0 z)) (H.f1 (F.f2 ![x, y]) + H.f2 ![F.f0 x, F.f0 y]) +
            G''.l3 ![H.f0 (F.f0 x), H.f0 (F.f0 y), H.f0 (F.f0 z)] := by
          rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add]; abel

@[simp]
theorem comp_f0 {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    {G'' : LieTwoAlgebra R g0'' g1''} (H : LieTwoHom G' G'') (F : LieTwoHom G G') :
    (H.comp F).f0 = H.f0 ∘ₗ F.f0 := rfl

@[simp]
theorem comp_f1 {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    {G'' : LieTwoAlgebra R g0'' g1''} (H : LieTwoHom G' G'') (F : LieTwoHom G G') :
    (H.comp F).f1 = H.f1 ∘ₗ F.f1 := rfl

@[simp]
theorem comp_f2 {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    {G'' : LieTwoAlgebra R g0'' g1''} (H : LieTwoHom G' G'') (F : LieTwoHom G G') :
    (H.comp F).f2 = H.f1.compAlternatingMap F.f2 + H.f2.compLinearMap F.f0 := rfl

@[simp]
theorem id_comp {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    (F : LieTwoHom G G') : (id G').comp F = F := by
  ext <;> simp

@[simp]
theorem comp_id {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    (F : LieTwoHom G G') : F.comp (id G) = F := by
  ext <;> simp

@[simp]
theorem comp_assoc {G : LieTwoAlgebra R g0 g1} {G' : LieTwoAlgebra R g0' g1'}
    {G'' : LieTwoAlgebra R g0'' g1''} {G''' : LieTwoAlgebra R g0''' g1'''}
    (K : LieTwoHom G'' G''') (H : LieTwoHom G' G'') (F : LieTwoHom G G') :
    (K.comp H).comp F = K.comp (H.comp F) := by
  ext x
  · simp
  · simp
  · simp [add_assoc]

end LieTwoHom

end Hom

/-! ### 5. Endomorphism Lie 2-Algebra `End(V₁ → V₀)`, Representations, and Adjoint Representation -/

section EndAndRep

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TwoTermComplex

variable {R V0 V1 : Type*} [CommRing R]
  [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]

/-- The Lie subalgebra `End⁰(V₁ → V₀)` of pairs `(A₀, A₁) ∈ End_R(V₀) × End_R(V₁)` commuting
with `tau : V₁ →ₗ[R] V₀`: `A₀ ∘ₗ tau = tau ∘ₗ A₁`. -/
def EndZero (tau : V1 →ₗ[R] V0) : LieSubalgebra R (Module.End R V0 × Module.End R V1) where
  carrier := { A | A.1 ∘ₗ tau = tau ∘ₗ A.2 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change A.1 ∘ₗ tau = tau ∘ₗ A.2 at hA
    change B.1 ∘ₗ tau = tau ∘ₗ B.2 at hB
    change (A.1 + B.1) ∘ₗ tau = tau ∘ₗ (A.2 + B.2)
    rw [LinearMap.add_comp, LinearMap.comp_add, hA, hB]
  smul_mem' r {A} hA := by
    change A.1 ∘ₗ tau = tau ∘ₗ A.2 at hA
    change (r • A.1) ∘ₗ tau = tau ∘ₗ (r • A.2)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hA]
  lie_mem' {A B} hA hB := by
    change A.1 ∘ₗ tau = tau ∘ₗ A.2 at hA
    change B.1 ∘ₗ tau = tau ∘ₗ B.2 at hB
    change (A.1 ∘ₗ B.1 - B.1 ∘ₗ A.1) ∘ₗ tau = tau ∘ₗ (A.2 ∘ₗ B.2 - B.2 ∘ₗ A.2)
    calc (A.1 ∘ₗ B.1 - B.1 ∘ₗ A.1) ∘ₗ tau
        = A.1 ∘ₗ (B.1 ∘ₗ tau) - B.1 ∘ₗ (A.1 ∘ₗ tau) := by
          rw [LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = A.1 ∘ₗ (tau ∘ₗ B.2) - B.1 ∘ₗ (tau ∘ₗ A.2) := by rw [hA, hB]
      _ = (A.1 ∘ₗ tau) ∘ₗ B.2 - (B.1 ∘ₗ tau) ∘ₗ A.2 := by
          rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
      _ = (tau ∘ₗ A.2) ∘ₗ B.2 - (tau ∘ₗ B.2) ∘ₗ A.2 := by rw [hA, hB]
      _ = tau ∘ₗ (A.2 ∘ₗ B.2 - B.2 ∘ₗ A.2) := by
          rw [LinearMap.comp_sub, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- Membership characterization for `TwoTermComplex.EndZero`. -/
@[simp, grind =]
theorem mem_endZero_iff {tau : V1 →ₗ[R] V0} {A : Module.End R V0 × Module.End R V1} :
    A ∈ EndZero tau ↔ A.1 ∘ₗ tau = tau ∘ₗ A.2 := Iff.rfl

/-- The differential `Δ : (V₀ →ₗ[R] V₁) →ₗ[R] EndZero tau` sending `φ ↦ (tau ∘ₗ φ, φ ∘ₗ tau)`. -/
def endDelta (tau : V1 →ₗ[R] V0) : (V0 →ₗ[R] V1) →ₗ[R] EndZero tau where
  toFun φ := ⟨(tau ∘ₗ φ, φ ∘ₗ tau), by simp [LinearMap.comp_assoc]⟩
  map_add' φ ψ := by ext x <;> simp
  map_smul' r φ := by ext x <;> simp

/-- Definitional characterization of `TwoTermComplex.endDelta`. -/
theorem endDelta_def (tau : V1 →ₗ[R] V0) (φ : V0 →ₗ[R] V1) :
    (endDelta tau φ : Module.End R V0 × Module.End R V1) = (tau ∘ₗ φ, φ ∘ₗ tau) := rfl

@[simp, grind =]
theorem coe_endDelta (tau : V1 →ₗ[R] V0) (φ : V0 →ₗ[R] V1) :
    ((endDelta tau φ : EndZero tau) : Module.End R V0 × Module.End R V1) =
      (tau ∘ₗ φ, φ ∘ₗ tau) := rfl

/-- The strict endomorphism Lie 2-algebra `End(V₁ → V₀)` associated to `tau : V₁ →ₗ[R] V₀`. -/
def endLieTwo (tau : V1 →ₗ[R] V0) : LieTwoAlgebra R (EndZero tau) (V0 →ₗ[R] V1) where
  d := endDelta tau
  l20 := (LieAlgebra.ad R (EndZero tau)).toLinearMap
  l20_self := lie_self
  l21 :=
    { toFun A :=
        { toFun φ := A.val.2 ∘ₗ φ - φ ∘ₗ A.val.1
          map_add' φ ψ := by ext x; simp; abel
          map_smul' r φ := by ext x; simp [smul_sub] }
      map_add' A B := by ext φ x; simp; abel
      map_smul' r A := by ext φ x; simp [smul_sub] }
  l3 := 0
  d_l21 A φ := by
    have hA : A.val.1 ∘ₗ tau = tau ∘ₗ A.val.2 := A.property
    apply Subtype.ext
    ext1
    · change tau ∘ₗ (A.val.2 ∘ₗ φ - φ ∘ₗ A.val.1) = A.val.1 ∘ₗ (tau ∘ₗ φ) - (tau ∘ₗ φ) ∘ₗ A.val.1
      rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, ← hA, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    · ext x
      have hx : A.val.1 (tau x) = tau (A.val.2 x) := LinearMap.congr_fun hA x
      change A.val.2 (φ (tau x)) - φ (A.val.1 (tau x)) = A.val.2 (φ (tau x)) - φ (tau (A.val.2 x))
      rw [hx]
  l21_d_skew φ ψ := by
    ext x
    change (φ ∘ₗ tau) (ψ x) - ψ ((tau ∘ₗ φ) x) = -((ψ ∘ₗ tau) (φ x) - φ ((tau ∘ₗ ψ) x))
    simp only [LinearMap.comp_apply]
    abel
  d_l3 A B C := by
    simpa using (lie_jacobi (x := A) (y := B) (z := C)).symm
  l3_d A B φ := by
    ext x
    change (0 : V1) =
      (A.val.2 (B.val.2 (φ x) - φ (B.val.1 x)) - (B.val.2 (φ (A.val.1 x)) -
        φ (B.val.1 (A.val.1 x)))) -
        (B.val.2 (A.val.2 (φ x) - φ (A.val.1 x)) - (A.val.2 (φ (B.val.1 x)) -
          φ (A.val.1 (B.val.1 x)))) -
        ((A.val.2 (B.val.2 (φ x)) - B.val.2 (A.val.2 (φ x))) -
          φ (A.val.1 (B.val.1 x) - B.val.1 (A.val.1 x)))
    simp only [map_sub]
    abel
  jacobiator v := by simp

@[simp]
theorem endLieTwo_d (tau : V1 →ₗ[R] V0) : (endLieTwo tau).d = endDelta tau := rfl

@[simp]
theorem endLieTwo_l20_apply (tau : V1 →ₗ[R] V0) (A B : EndZero tau) :
    (endLieTwo tau).l20 A B = ⁅A, B⁆ := rfl

@[simp]
theorem endLieTwo_l21_apply (tau : V1 →ₗ[R] V0) (A : EndZero tau) (φ : V0 →ₗ[R] V1) :
    (endLieTwo tau).l21 A φ = A.val.2 ∘ₗ φ - φ ∘ₗ A.val.1 := rfl

@[simp]
theorem endLieTwo_l3 (tau : V1 →ₗ[R] V0) : (endLieTwo tau).l3 = 0 := rfl

/-- The endomorphism Lie 2-algebra `TwoTermComplex.endLieTwo tau` is strict for every `tau`. -/
theorem isStrict_endLieTwo (tau : V1 →ₗ[R] V0) : (endLieTwo tau).IsStrict := ⟨rfl⟩

/-- `IsStrict` instance for `TwoTermComplex.endLieTwo tau`. -/
instance instIsStrictEndLieTwo (tau : V1 →ₗ[R] V0) : (endLieTwo tau).IsStrict :=
  isStrict_endLieTwo tau

end TwoTermComplex

/-- A **representation** of a Lie 2-algebra `G` on a 2-term complex `tau : V₁ →ₗ[R] V₀` is a Lie
2-algebra homomorphism `G → TwoTermComplex.endLieTwo tau`. -/
abbrev LieTwoRep {R g0 g1 V0 V1 : Type*} [CommRing R]
    [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]
    [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]
    (G : LieTwoAlgebra R g0 g1) (tau : V1 →ₗ[R] V0) :=
  LieTwoHom G (TwoTermComplex.endLieTwo tau)

namespace LieTwoAlgebra

section Adjoint

variable {R g0 g1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]

/-- The alternating bilinear homotopy `f₂(x, y)(z) = -l₃(x, y, z)` for `LieTwoAlgebra.adjointRep`.
-/
def adjointF2 (G : LieTwoAlgebra R g0 g1) : g0 [⋀^Fin 2]→ₗ[R] (g0 →ₗ[R] g1) where
  toFun v :=
    { toFun := fun z ↦ -G.l3.curryLeft z v
      map_add' := fun z₁ z₂ ↦ by simp only [map_add, add_apply]; abel
      map_smul' := fun r z ↦ by simp [map_smul, smul_neg] }
  map_update_add' := by
    intro _ v i x y
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [(G.l3.curryLeft z).map_update_add v i x y]
    abel
  map_update_smul' := by
    intro _ v i r x
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [(G.l3.curryLeft z).map_update_smul v i r x, smul_neg]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [(G.l3.curryLeft z).map_eq_zero_of_eq v hv hij, neg_zero]

/-- Pointwise formula for `LieTwoAlgebra.adjointF2`. -/
@[simp]
theorem adjointF2_apply (G : LieTwoAlgebra R g0 g1) (x y z : g0) :
    G.adjointF2 ![x, y] z = -G.l3 ![x, y, z] := by
  change -G.l3 ![z, x, y] = -G.l3 ![x, y, z]
  rw [alt3_cyclic_right]

private lemma adjoint_jacobiator_eq (G : LieTwoAlgebra R g0 g1) (x y z w : g0) :
    -G.l3 ![G.l20 x y, z, w] - G.l3 ![G.l20 y z, x, w] - G.l3 ![G.l20 z x, y, w] -
        G.l21 w (G.l3 ![x, y, z]) =
      (G.l21 x (-G.l3 ![y, z, w]) + G.l3 ![y, z, G.l20 x w]) +
        (G.l21 y (-G.l3 ![z, x, w]) + G.l3 ![z, x, G.l20 y w]) +
        (G.l21 z (-G.l3 ![x, y, w]) + G.l3 ![x, y, G.l20 z w]) := by
  have hjac := G.jacobiator ![x, y, z, w]
  have hI0 : Finset.Ici (0 : Fin 3) = {0, 1, 2} := by decide
  have hI1 : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have hI2 : Finset.Ici (2 : Fin 3) = {2} := by decide
  have hs0 (f : Fin 3 → g1) : ∑ j ∈ Finset.Ici (0 : Fin 3), f j = f 0 + f 1 + f 2 := by
    rw [hI0]; simp [add_assoc]
  have hs1 (f : Fin 3 → g1) : ∑ j ∈ Finset.Ici (1 : Fin 3), f j = f 1 + f 2 := by
    rw [hI1]; simp
  have hs2 (f : Fin 3 → g1) : ∑ j ∈ Finset.Ici (2 : Fin 3), f j = f 2 := by
    rw [hI2]; simp
  have hr0 : (0 : Fin 4).removeNth ![x, y, z, w] = ![y, z, w] := by
    ext k; fin_cases k <;> rfl
  have hr1 : (1 : Fin 4).removeNth ![x, y, z, w] = ![x, z, w] := by
    ext k; fin_cases k <;> rfl
  have hr2 : (2 : Fin 4).removeNth ![x, y, z, w] = ![x, y, w] := by
    ext k; fin_cases k <;> rfl
  have hr3 : (3 : Fin 4).removeNth ![x, y, z, w] = ![x, y, z] := by
    ext k; fin_cases k <;> rfl
  have ha01 : (1 : Fin 3).removeNth ![y, z, w] = ![y, w] := by
    ext k; fin_cases k <;> rfl
  have ha02 : (2 : Fin 3).removeNth ![y, z, w] = ![y, z] := by
    ext k; fin_cases k <;> rfl
  have ha11 : (1 : Fin 3).removeNth ![x, z, w] = ![x, w] := by
    ext k; fin_cases k <;> rfl
  have ha12 : (2 : Fin 3).removeNth ![x, z, w] = ![x, z] := by
    ext k; fin_cases k <;> rfl
  have ha22 : (2 : Fin 3).removeNth ![x, y, w] = ![x, y] := by
    ext k; fin_cases k <;> rfl
  rw [Fin.sum_univ_four, Fin.sum_univ_three, hs0, hs1, hs2] at hjac
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_zsmul, pow_one, neg_zsmul,
    Fin.isValue] at hjac
  norm_num at hjac
  rw [hr1, hr2, hr3, ha01, ha02, ha11, ha12, ha22] at hjac
  change G.l21 x (G.l3 ![y, z, w]) + -G.l21 y (G.l3 ![x, z, w]) + G.l21 z (G.l3 ![x, y, w]) +
      -G.l21 w (G.l3 ![x, y, z]) +
      (-G.l3 ![G.l20 x y, z, w] + G.l3 ![G.l20 x z, y, w] + -G.l3 ![G.l20 x w, y, z] +
        (-G.l3 ![G.l20 y z, x, w] + G.l3 ![G.l20 y w, x, z]) + -G.l3 ![G.l20 z w, x, y]) = 0 at hjac
  rw [G.l20_skew x z, alt3_neg_left, alt3_swap01 G.l3 z x w,
    ← alt3_cyclic_left G.l3 (G.l20 x w) y z, alt3_swap12 G.l3 (G.l20 y w) z x,
    ← alt3_cyclic_left G.l3 (G.l20 y w) z x, ← alt3_cyclic_left G.l3 (G.l20 z w) x y] at hjac
  rw [← sub_eq_zero]
  calc
    -G.l3 ![G.l20 x y, z, w] - G.l3 ![G.l20 y z, x, w] - G.l3 ![G.l20 z x, y, w] -
        G.l21 w (G.l3 ![x, y, z]) -
      ((G.l21 x (-G.l3 ![y, z, w]) + G.l3 ![y, z, G.l20 x w]) +
        (G.l21 y (-G.l3 ![z, x, w]) + G.l3 ![z, x, G.l20 y w]) +
        (G.l21 z (-G.l3 ![x, y, w]) + G.l3 ![x, y, G.l20 z w]))
        = G.l21 x (G.l3 ![y, z, w]) + -G.l21 y (-G.l3 ![z, x, w]) +
            G.l21 z (G.l3 ![x, y, w]) + -G.l21 w (G.l3 ![x, y, z]) +
            (-G.l3 ![G.l20 x y, z, w] + -G.l3 ![G.l20 z x, y, w] + -G.l3 ![y, z, G.l20 x w] +
              (-G.l3 ![G.l20 y z, x, w] + -G.l3 ![z, x, G.l20 y w]) +
              -G.l3 ![x, y, G.l20 z w]) := by
          simp only [map_neg]; abel
    _ = 0 := hjac

/-- The **adjoint representation** of a Lie 2-algebra `G` on its own 2-term complex
`G.d : g₁ →ₗ[R] g₀`. -/
def adjointRep (G : LieTwoAlgebra R g0 g1) : LieTwoRep G G.d where
  f0 :=
    { toFun := fun x ↦
        ⟨(G.l20 x, G.l21 x), by
          change G.l20 x ∘ₗ G.d = G.d ∘ₗ G.l21 x
          ext α
          exact (G.d_l21 x α).symm⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        ext1
        · exact G.l20.map_add x y
        · exact G.l21.map_add x y
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        ext1
        · exact G.l20.map_smul r x
        · exact G.l21.map_smul r x }
  f1 := G.l21Right
  f2 := G.adjointF2
  d_comp α := by
    apply Subtype.ext
    ext1
    · ext x
      change G.l20 (G.d α) x = G.d (G.l21Right α x)
      exact (G.d_l21Right α x).symm
    · ext β
      change G.l21 (G.d α) β = G.l21Right α (G.d β)
      rw [l21Right_apply, G.l21_d_skew β α, neg_neg]
  map_l20 x y := by
    apply Subtype.ext
    ext1
    · ext z
      change G.l20 (G.l20 x y) z - (G.l20 x (G.l20 y z) - G.l20 y (G.l20 x z)) =
        G.d (G.adjointF2 ![x, y] z)
      rw [adjointF2_apply, map_neg, G.d_l3 x y z, G.l20_skew (G.l20 x y) z, G.l20_skew x z]
      simp only [map_neg]
      abel
    · ext α
      change G.l21 (G.l20 x y) α - (G.l21 x (G.l21 y α) - G.l21 y (G.l21 x α)) =
        G.adjointF2 ![x, y] (G.d α)
      rw [adjointF2_apply, G.l3_d x y α]
      abel
  map_l21 x α := by
    ext y
    change G.l21Right (G.l21 x α) y - (G.l21 x (G.l21Right α y) - G.l21Right α (G.l20 x y)) =
      G.adjointF2 ![x, G.d α] y
    rw [l21Right_apply, l21Right_apply, l21Right_apply, adjointF2_apply,
      alt3_swap12 G.l3 x y (G.d α), G.l3_d x y α, neg_neg]
    simp only [map_neg]
    abel
  map_l3 x y z := by
    ext w
    change (G.adjointF2 ![G.l20 x y, z] w + G.adjointF2 ![G.l20 y z, x] w +
        G.adjointF2 ![G.l20 z x, y] w + G.l21Right (G.l3 ![x, y, z]) w) =
      (G.l21 x (G.adjointF2 ![y, z] w) - G.adjointF2 ![y, z] (G.l20 x w)) +
        (G.l21 y (G.adjointF2 ![z, x] w) - G.adjointF2 ![z, x] (G.l20 y w)) +
        (G.l21 z (G.adjointF2 ![x, y] w) - G.adjointF2 ![x, y] (G.l20 z w)) + 0
    simp only [adjointF2_apply, l21Right_apply, sub_neg_eq_add, add_zero]
    simpa only [sub_eq_add_neg] using G.adjoint_jacobiator_eq x y z w

@[simp]
theorem coe_adjointRep_f0 (G : LieTwoAlgebra R g0 g1) (x : g0) :
    ((G.adjointRep.f0 x : TwoTermComplex.EndZero G.d) : Module.End R g0 × Module.End R g1) =
      (G.l20 x, G.l21 x) := rfl

@[simp]
theorem adjointRep_f1 (G : LieTwoAlgebra R g0 g1) :
    G.adjointRep.f1 = G.l21Right := rfl

@[simp]
theorem adjointRep_f2 (G : LieTwoAlgebra R g0 g1) :
    G.adjointRep.f2 = G.adjointF2 := rfl

end Adjoint

end LieTwoAlgebra

end EndAndRep

/-! ### 6. Concrete `[Nontrivial R]` Witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

/-- The determinant alternating 3-form on `TauCeti.heisenberg R` valued in
`TrivialLieModule R (TauCeti.heisenberg R) R`. -/
def heisenbergThreeForm :
    (TauCeti.heisenberg R) [⋀^Fin 3]→ₗ[R] TrivialLieModule R (TauCeti.heisenberg R) R :=
  ((TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm.toLinearMap).compAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (TauCeti.heisenbergEquivFun R).toLinearMap)

/-- Evaluation of `heisenbergThreeForm R` on the standard Heisenberg basis `(x, y, z)`. -/
theorem heisenbergThreeForm_apply_xyz :
    (TrivialLieModule.equiv R (TauCeti.heisenberg R) R)
      (heisenbergThreeForm R ![TauCeti.heisenbergX R, TauCeti.heisenbergY R,
        TauCeti.heisenbergZ R]) = 1 := by
  have hm :
      Matrix.of (fun i : Fin 3 ↦ TauCeti.heisenbergEquivFun R
        (![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R] i)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change (Matrix.detRowAlternating
    (fun i ↦ TauCeti.heisenbergEquivFun R
      (![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R] i))) = 1
  change Matrix.det (Matrix.of (fun i ↦ TauCeti.heisenbergEquivFun R
      (![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R] i))) = 1
  rw [hm, Matrix.det_one]

/-- Every 3-form on the rank-3 Heisenberg Lie algebra is automatically a Chevalley--Eilenberg
3-cocycle because every alternating 4-linear map on a 3-generator free module vanishes. -/
theorem heisenbergThreeForm_mem_ker_ce_d :
    heisenbergThreeForm R ∈
      LinearMap.ker (TauCeti.LieModule.Cohomology.d R (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R) 3) := by
  rw [LinearMap.mem_ker]
  exact ce_d_eq_zero_of_basis_card_lt (TauCeti.heisenbergBasis R) (by decide) _

/-- Skeletal, non-strict Lie 2-algebra over any commutative ring `R`, with degree-0 part
`TauCeti.heisenberg R`, degree-1 part `R`, trivial `l21 = 0`, and `l3` given by the determinant in
the standard coordinates. -/
def heisenbergSkeletal : LieTwoAlgebra R (TauCeti.heisenberg R) R where
  d := 0
  l20 := LinearMap.mk₂ R (fun x y : TauCeti.heisenberg R ↦ ⁅x, y⁆)
    (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
    (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)
  l20_self := lie_self
  l21 := 0
  l3 := Matrix.detRowAlternating.compLinearMap (TauCeti.heisenbergEquivFun R).toLinearMap
  d_l21 _ _ := by simp
  l21_d_skew _ _ := by simp
  d_l3 x y z := by simp
  l3_d x y α := by
    have h0 : (Matrix.detRowAlternating.compLinearMap
        (TauCeti.heisenbergEquivFun R).toLinearMap) ![x, y, 0] = 0 :=
      AlternatingMap.map_coord_zero _ 2 (by simp)
    simp [h0]
  jacobiator v := by
    have hd : TauCeti.LieModule.Cohomology.d R (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R) 3 (heisenbergThreeForm R) v = 0 := by
      rw [LinearMap.mem_ker.mp (heisenbergThreeForm_mem_ker_ce_d R), zero_apply]
    rw [d_succ_apply] at hd
    have heq (w : Fin 3 → TauCeti.heisenberg R) :
        (TrivialLieModule.equiv R (TauCeti.heisenberg R) R) (heisenbergThreeForm R w) =
          (Matrix.detRowAlternating.compLinearMap
            (TauCeti.heisenbergEquivFun R).toLinearMap) w := rfl
    have hd' := congrArg (TrivialLieModule.equiv R (TauCeti.heisenberg R) R) hd
    simp only [map_zero, map_sum, map_zsmul, trivial_lie_zero, zsmul_zero,
      Finset.sum_const_zero, zero_add, heq] at hd'
    simpa only [LinearMap.zero_apply, zsmul_zero, Finset.sum_const_zero, zero_add,
      LinearMap.mk₂_apply] using hd'

/-- `IsSkeletal` instance for `heisenbergSkeletal R`. -/
instance instIsSkeletalHeisenbergSkeletal : (heisenbergSkeletal R).IsSkeletal := ⟨rfl⟩

@[simp]
theorem heisenbergSkeletal_l3_apply_xyz :
    (heisenbergSkeletal R).l3 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R,
      TauCeti.heisenbergZ R] = 1 :=
  heisenbergThreeForm_apply_xyz R

section NontrivialWitnesses

variable [Nontrivial R]

/-- The strict endomorphism Lie 2-algebra of `LinearMap.fst R R R : R × R →ₗ[R] R` is not
skeletal over any nontrivial commutative ring `R`. -/
theorem not_isSkeletal_endLieTwo_fst :
    ¬ (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).IsSkeletal := by
  intro h
  have hd := congrArg (fun d : (R →ₗ[R] R × R) →ₗ[R] TwoTermComplex.EndZero (LinearMap.fst R R R) ↦
    ((d (LinearMap.inr R R R) : TwoTermComplex.EndZero (LinearMap.fst R R R)) :
      Module.End R R × Module.End R (R × R)).2 (1, 0)) h.d_eq_zero
  simp at hd

/-- `TwoTermComplex.endLieTwo (LinearMap.fst R R R)` has a nonvanishing degree-0 bracket `l20`
over any nontrivial commutative ring `R`. -/
theorem endLieTwo_fst_l20_ne_zero :
    (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).l20 ≠ 0 := by
  let A : TwoTermComplex.EndZero (LinearMap.fst R R R) :=
    ⟨(0, LinearMap.inr R R R ∘ₗ LinearMap.snd R R R), by ext <;> simp⟩
  let B : TwoTermComplex.EndZero (LinearMap.fst R R R) :=
    ⟨(0, LinearMap.inr R R R ∘ₗ LinearMap.fst R R R), by ext <;> simp⟩
  intro h
  have hl := congrArg
    (fun l : TwoTermComplex.EndZero (LinearMap.fst R R R) →ₗ[R]
        TwoTermComplex.EndZero (LinearMap.fst R R R) →ₗ[R]
        TwoTermComplex.EndZero (LinearMap.fst R R R) ↦
      (((l A B : TwoTermComplex.EndZero (LinearMap.fst R R R)) :
        Module.End R R × Module.End R (R × R)).2 (1, 0)).2) h
  simp [A, B, LieRing.of_associative_ring_bracket] at hl

/-- `TwoTermComplex.endLieTwo (LinearMap.fst R R R)` has a nonvanishing mixed bracket `l21` over
any nontrivial commutative ring `R`. -/
theorem endLieTwo_fst_l21_ne_zero :
    (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).l21 ≠ 0 := by
  let A : TwoTermComplex.EndZero (LinearMap.fst R R R) :=
    ⟨(0, LinearMap.inr R R R ∘ₗ LinearMap.snd R R R), by ext <;> simp⟩
  intro h
  have hl := congrArg
    (fun l : TwoTermComplex.EndZero (LinearMap.fst R R R) →ₗ[R]
        (R →ₗ[R] R × R) →ₗ[R] (R →ₗ[R] R × R) ↦
      (l A (LinearMap.inr R R R) 1).2) h
  simp [A] at hl

/-- The adjoint representation of `TwoTermComplex.endLieTwo (LinearMap.fst R R R)` has a
nonvanishing degree-0 map `f0` over any nontrivial commutative ring `R`. -/
theorem endLieTwo_fst_adjointRep_f0_ne_zero :
    (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).adjointRep.f0 ≠ 0 := by
  intro h
  apply endLieTwo_fst_l20_ne_zero R
  ext A B : 2
  have hA := congrArg
    (fun f : TwoTermComplex.EndZero (LinearMap.fst R R R) →ₗ[R]
        TwoTermComplex.EndZero
          (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).d ↦
      ((f A : TwoTermComplex.EndZero _) :
        Module.End R (TwoTermComplex.EndZero (LinearMap.fst R R R)) ×
          Module.End R (R →ₗ[R] R × R)).1 B) h
  simp only [LieTwoAlgebra.coe_adjointRep_f0, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Prod.fst_zero, TwoTermComplex.endLieTwo_l20_apply] at hA
  exact hA

/-- The adjoint representation of `TwoTermComplex.endLieTwo (LinearMap.fst R R R)` has a
nonvanishing degree-1 map `f1` over any nontrivial commutative ring `R`. -/
theorem endLieTwo_fst_adjointRep_f1_ne_zero :
    (TwoTermComplex.endLieTwo (LinearMap.fst R R R)).adjointRep.f1 ≠ 0 := by
  intro h
  apply endLieTwo_fst_l21_ne_zero R
  ext A φ : 2
  have hφ := congrArg
    (fun f : (R →ₗ[R] R × R) →ₗ[R]
        TwoTermComplex.EndZero (LinearMap.fst R R R) →ₗ[R] (R →ₗ[R] R × R) ↦
      -f φ A) h
  simpa [LieTwoAlgebra.l21Right_apply] using hφ

/-- `heisenbergSkeletal R` is not strict over any nontrivial commutative ring `R`. -/
theorem not_isStrict_heisenbergSkeletal : ¬ (heisenbergSkeletal R).IsStrict := by
  intro h
  have hl := congrArg
    (fun ω : (TauCeti.heisenberg R) [⋀^Fin 3]→ₗ[R] R ↦
      ω ![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R]) h.l3_eq_zero
  simp only [heisenbergSkeletal_l3_apply_xyz, zero_apply, one_ne_zero] at hl

/-- `heisenbergSkeletal R` has a nonvanishing degree-0 bracket `l20` over any nontrivial
commutative ring `R`. -/
theorem heisenbergSkeletal_l20_ne_zero : (heisenbergSkeletal R).l20 ≠ 0 := by
  intro h
  have hl := congrArg
    (fun l : TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R ↦
      l (TauCeti.heisenbergX R) (TauCeti.heisenbergY R)) h
  change ⁅TauCeti.heisenbergX R, TauCeti.heisenbergY R⁆ = 0 at hl
  rw [TauCeti.lie_heisenbergX_heisenbergY] at hl
  exact TauCeti.heisenbergZ_ne_zero hl

/-- The adjoint representation of `heisenbergSkeletal R` has a nonvanishing homotopy component `f2`
over any nontrivial commutative ring `R`. -/
theorem heisenbergSkeletal_adjointRep_f2_ne_zero :
    (heisenbergSkeletal R).adjointRep.f2 ≠ 0 := by
  intro h
  have hf := congrArg
    (fun f : (TauCeti.heisenberg R) [⋀^Fin 2]→ₗ[R] (TauCeti.heisenberg R →ₗ[R] R) ↦
      f ![TauCeti.heisenbergX R, TauCeti.heisenbergY R] (TauCeti.heisenbergZ R)) h
  simp only [LieTwoAlgebra.adjointRep_f2, LieTwoAlgebra.adjointF2_apply,
    heisenbergSkeletal_l3_apply_xyz, zero_apply, LinearMap.zero_apply, neg_eq_zero,
    one_ne_zero] at hf

end NontrivialWitnesses

end Witnesses

end LieAlgebra
