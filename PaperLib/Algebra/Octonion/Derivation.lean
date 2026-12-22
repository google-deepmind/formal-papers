module

public import PaperLib.Algebra.Octonion.Artin
public import TauCeti.Algebra.Lie.Presentation.Serre.Basis
public import TauCeti.Algebra.Octonion.G2

import PaperLib.Algebra.NonAssociative.Alternative
import TauCeti.Algebra.Ring.Associator

/-!
# The Exceptional Isomorphism $\mathfrak{g}_2 \simeq \mathrm{Der}(\mathbb{O})$ and Inner Derivations

This file complements `TauCeti.Algebra.Octonion.G2` for the Serre presentation isomorphism of the
derivation Lie algebra of the split octonions over a field of characteristic zero, develops the
derivation calculus on commutators, associators, the commutator cross product, the associative
three-form, and the triality trilinear form over commutative rings, and constructs Schafer's inner
derivations of the split octonions over arbitrary commutative rings.

## Main declarations

- `TauCeti.Octonion.isSerreSystem_lieBasis_heq`,
  `TauCeti.Octonion.g₂ToDerivationLieAlgebra_bijective`,
  `TauCeti.Octonion.g₂EquivDerivationLieAlgebra_def`: over any field `K` of characteristic zero,
  the Serre homomorphism `g₂ToDerivationLieAlgebra : LieAlgebra.g₂ (R := K) →ₗ⁅K⁆ Der 𝕆` is
  bijective and its isomorphism `g₂EquivDerivationLieAlgebra` (re-exported from
  `TauCeti.Algebra.Octonion.G2` together with `g₂ToDerivationLieAlgebra_injective`,
  `coe_g₂EquivDerivationLieAlgebra`, `instFiniteDimensionalG₂`, `finrank_g₂`, and
  `instIsKillingG₂`) agrees with `LieEquiv.ofBijective`.
- `TauCeti.Octonion.rank_g₂`, `TauCeti.Octonion.instNontrivialG₂`,
  `TauCeti.Octonion.isSimple_g₂`: over a field `K` of characteristic zero, `LieAlgebra.g₂` is a
  nontrivial simple Lie algebra of module rank `14`, sharpening `fourteen_le_rank_g₂` to equality.
- `TauCeti.Octonion.derivation_apply_commutator`, `TauCeti.Octonion.derivation_apply_associator`,
  `TauCeti.Octonion.derivation_apply_cross`,
  `TauCeti.Octonion.associativeForm_derivation_sum_eq_zero`,
  `TauCeti.Octonion.trialityTrilinearForm_derivation_sum_eq_zero`: over any commutative ring `R`,
  every derivation of `Octonion R` acts as a derivation on the commutator and associator (and on
  `cross` when `2` is invertible) and leaves `associativeForm R` and `trialityTrilinearForm R`
  infinitesimally invariant.
- `TauCeti.Octonion.innerDerivationEnd`, `TauCeti.Octonion.innerDerivationEnd_apply`,
  `TauCeti.Octonion.innerDerivationEnd_mem_derivationLieAlgebra`,
  `TauCeti.Octonion.innerDerivation`, `TauCeti.Octonion.lie_derivation_innerDerivation`:
  Schafer's inner derivations $D_{x, y} = [L_x, L_y] + [L_x, R_y] + [R_x, R_y]$ over an arbitrary
  commutative ring `R`, their commutator-associator action formula $D_{x, y}(z) = [[x, y], z] -
  3 [x, y, z]$, their `R`-bilinearity and alternating laws, and their equivariance under `Der 𝕆`.
-/

public section

namespace TauCeti.Octonion

open Matrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. The exceptional isomorphism $\mathfrak{g}_2 \simeq \mathrm{Der}(\mathbb{O})$ -/

section SerreIsomorphism

variable {K : Type*} [Field K] [CharZero K]

/-- Transport of heterogeneous equality of `IsSerreSystem` proofs along equalities of Cartan
matrices and generator families. -/
private theorem isSerreSystem_heq_of_eq {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {A B : Matrix (Fin 2) (Fin 2) ℤ} {h₁ e₁ f₁ h₂ e₂ f₂ : Fin 2 → L}
    (hS₁ : IsSerreSystem R A h₁ e₁ f₁) (hS₂ : IsSerreSystem R B h₂ e₂ f₂)
    (hA : A = B) (hh : h₁ = h₂) (he : e₁ = e₂) (hf : f₁ = f₂) :
    hS₁ ≍ hS₂ := by
  subst hA hh he hf
  rfl

/-- Over a field `K` of characteristic zero, the Serre system `isSerreSystem_lieBasis` induced by
`lieBasis` on `Der 𝕆` coincides with `isSerreSystem`. -/
theorem isSerreSystem_lieBasis_heq :
    isSerreSystem_lieBasis (lieBasis (R := K)) ≍ isSerreSystem (R := K) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  exact isSerreSystem_heq_of_eq
    (isSerreSystem_lieBasis (lieBasis (R := K))) (isSerreSystem (R := K))
    (by rw [lieBasis_A, Matrix.transpose_transpose])
    lieBasis_h lieBasis_e lieBasis_f

/-- Over a field `K` of characteristic zero, the canonical Serre homomorphism
`g₂ToDerivationLieAlgebra : LieAlgebra.g₂ (R := K) →ₗ⁅K⁆ derivationLieAlgebra K (Octonion K)` is
bijective. -/
theorem g₂ToDerivationLieAlgebra_bijective :
    Function.Bijective (g₂ToDerivationLieAlgebra (R := K)) :=
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  ⟨g₂ToDerivationLieAlgebra_injective, g₂ToDerivationLieAlgebra_surjective⟩

variable (K) in
/-- Characterization of `g₂EquivDerivationLieAlgebra` via `LieEquiv.ofBijective` applied to
`g₂ToDerivationLieAlgebra`. -/
theorem g₂EquivDerivationLieAlgebra_def :
    g₂EquivDerivationLieAlgebra K =
      LieEquiv.ofBijective (g₂ToDerivationLieAlgebra (R := K))
        g₂ToDerivationLieAlgebra_bijective :=
  LieEquiv.ext fun x ↦ by
    simp [LieEquiv.ofBijective]

/-- Underlying `LieHom` of `g₂EquivDerivationLieAlgebra K` is `g₂ToDerivationLieAlgebra`. -/
@[simp, grind =]
theorem toLieHom_g₂EquivDerivationLieAlgebra :
    (g₂EquivDerivationLieAlgebra K :
      LieAlgebra.g₂ (R := K) →ₗ⁅K⁆ derivationLieAlgebra K (Octonion K)) =
      g₂ToDerivationLieAlgebra (R := K) :=
  LieHom.ext fun x ↦ by
    simp

/-- Pointwise evaluation of `g₂EquivDerivationLieAlgebra K` via `g₂ToDerivationLieAlgebra`. -/
@[simp, grind =]
theorem g₂EquivDerivationLieAlgebra_apply (x : LieAlgebra.g₂ (R := K)) :
    g₂EquivDerivationLieAlgebra K x = g₂ToDerivationLieAlgebra x := by
  simp

/-- `g₂EquivDerivationLieAlgebra K` sends the Cartan generator `serreH i` to
`cartanDerivation i`. -/
@[grind =]
theorem g₂EquivDerivationLieAlgebra_serreH (i : Fin 2) :
    g₂EquivDerivationLieAlgebra K (serreH K CartanMatrix.G₂ i) = cartanDerivation i := by
  simp

/-- `g₂EquivDerivationLieAlgebra K` sends `serreE i` to `raisingDerivation i`. -/
@[grind =]
theorem g₂EquivDerivationLieAlgebra_serreE (i : Fin 2) :
    g₂EquivDerivationLieAlgebra K (serreE K CartanMatrix.G₂ i) = raisingDerivation i := by
  simp

/-- `g₂EquivDerivationLieAlgebra K` sends `serreF i` to `loweringDerivation i`. -/
@[grind =]
theorem g₂EquivDerivationLieAlgebra_serreF (i : Fin 2) :
    g₂EquivDerivationLieAlgebra K (serreF K CartanMatrix.G₂ i) = loweringDerivation i := by
  simp

variable (K) in
/-- **The split exceptional Lie algebra `LieAlgebra.g₂` has module rank `14`** over any field `K`
of characteristic zero, sharpening `TauCeti.Octonion.fourteen_le_rank_g₂` to equality. -/
@[simp, grind =]
theorem rank_g₂ : Module.rank K (LieAlgebra.g₂ (R := K)) = 14 := by
  rw [← Module.finrank_eq_rank, finrank_g₂, Nat.cast_ofNat]

/-- Over a field `K` of characteristic zero, `LieAlgebra.g₂ (R := K)` is a nontrivial Lie
algebra. -/
instance instNontrivialG₂ : Nontrivial (LieAlgebra.g₂ (R := K)) :=
  (g₂EquivDerivationLieAlgebra K).toLinearEquiv.toEquiv.nontrivial

variable (K) in
/-- **The split exceptional Lie algebra `LieAlgebra.g₂` is simple** over any field `K` of
characteristic zero. -/
theorem isSimple_g₂ : LieAlgebra.IsSimple K (LieAlgebra.g₂ (R := K)) where
  eq_bot_or_eq_top I := by
    let e := g₂EquivDerivationLieAlgebra K
    rcases (isSimple_derivationLieAlgebra (K := K)).eq_bot_or_eq_top
        (I.comap e.symm.toLieHom) with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hx' : e x ∈ I.comap e.symm.toLieHom := by
        simpa [LieIdeal.mem_comap] using hx
      rw [hbot, LieSubmodule.mem_bot] at hx'
      exact e.injective (hx'.trans (map_zero e).symm)
    · right
      rw [eq_top_iff]
      intro x _
      have hx' : e x ∈ I.comap e.symm.toLieHom := by
        rw [htop]
        trivial
      simpa [LieIdeal.mem_comap] using hx'
  non_abelian := by
    intro hab
    apply (isSimple_derivationLieAlgebra (K := K)).non_abelian
    constructor
    intro x y
    obtain ⟨x', rfl⟩ := (g₂EquivDerivationLieAlgebra K).surjective x
    obtain ⟨y', rfl⟩ := (g₂EquivDerivationLieAlgebra K).surjective y
    have hxy : ⁅x', y'⁆ = 0 := trivial_lie_zero _ _ x' y'
    calc
      ⁅g₂EquivDerivationLieAlgebra K x', g₂EquivDerivationLieAlgebra K y'⁆ =
          g₂EquivDerivationLieAlgebra K ⁅x', y'⁆ :=
        ((g₂EquivDerivationLieAlgebra K).map_lie x' y').symm
      _ = 0 := by rw [hxy, map_zero]

end SerreIsomorphism

/-! ### 2. Derivation calculus on commutators, associators, cross products, and 3-forms -/

section DerivationCalculus

variable {R : Type*} [CommRing R]

/-- **Every derivation of `Octonion R` acts as a derivation on the commutator**:
$D(x y - y x) = (D(x) y - y D(x)) + (x D(y) - D(y) x)$. -/
theorem derivation_apply_commutator (D : derivationLieAlgebra R (Octonion R)) (x y : Octonion R) :
    (D : Module.End R (Octonion R)) (x * y - y * x) =
      ((D : Module.End R (Octonion R)) x * y - y * (D : Module.End R (Octonion R)) x) +
        (x * (D : Module.End R (Octonion R)) y - (D : Module.End R (Octonion R)) y * x) := by
  simp only [map_sub, derivationLieAlgebra.leibniz]
  abel

/-- **Every derivation of `Octonion R` acts as a derivation on the associator**:
$D([x, y, z]) = [D(x), y, z] + [x, D(y), z] + [x, y, D(z)]$. -/
theorem derivation_apply_associator (D : derivationLieAlgebra R (Octonion R))
    (x y z : Octonion R) :
    (D : Module.End R (Octonion R)) (associator x y z) =
      associator ((D : Module.End R (Octonion R)) x) y z +
        associator x ((D : Module.End R (Octonion R)) y) z +
        associator x y ((D : Module.End R (Octonion R)) z) := by
  simp only [associator_apply, map_sub, derivationLieAlgebra.leibniz, add_mul, mul_add]
  abel

/-- **Every derivation of `Octonion R` acts as a derivation on the commutator cross product** when
`2` is invertible in `R`: $D(x \times y) = D(x) \times y + x \times D(y)$. -/
theorem derivation_apply_cross [Invertible (2 : R)] (D : derivationLieAlgebra R (Octonion R))
    (x y : Octonion R) :
    (D : Module.End R (Octonion R)) (cross x y) =
      cross ((D : Module.End R (Octonion R)) x) y +
        cross x ((D : Module.End R (Octonion R)) y) := by
  rw [cross_apply, cross_apply, cross_apply, _root_.map_smul, derivation_apply_commutator, smul_add]

/-- **Infinitesimal invariance of the associative three-form under derivations**: when `2` is
invertible in `R`, every derivation `D : derivationLieAlgebra R (Octonion R)` annihilates
`associativeForm R`: $\varphi(D(x), y, z) + \varphi(x, D(y), z) + \varphi(x, y, D(z)) = 0$. -/
theorem associativeForm_derivation_sum_eq_zero [Invertible (2 : R)]
    (D : derivationLieAlgebra R (Octonion R)) (x y z : Octonion R) :
    associativeForm R ((D : Module.End R (Octonion R)) x) y z +
        associativeForm R x ((D : Module.End R (Octonion R)) y) z +
        associativeForm R x y ((D : Module.End R (Octonion R)) z) = 0 := by
  simp only [associativeForm_apply]
  have hcross : QuadraticMap.associated (normQuadraticForm R)
        (cross ((D : Module.End R (Octonion R)) x) y) z +
      QuadraticMap.associated (normQuadraticForm R)
        (cross x ((D : Module.End R (Octonion R)) y)) z =
      QuadraticMap.associated (normQuadraticForm R)
        ((D : Module.End R (Octonion R)) (cross x y)) z := by
    rw [derivation_apply_cross, map_add, LinearMap.add_apply]
  rw [hcross]
  exact associated_derivation_add_eq_zero D (cross x y) z

/-- **Infinitesimal invariance of the octonion triality trilinear form under derivations**:
for every derivation `D : derivationLieAlgebra R (Octonion R)` and all `x, y, z : Octonion R`,
$t(D(x), y, z) + t(x, D(y), z) + t(x, y, D(z)) = 0$. -/
theorem trialityTrilinearForm_derivation_sum_eq_zero (D : derivationLieAlgebra R (Octonion R))
    (x y z : Octonion R) :
    trialityTrilinearForm R ((D : Module.End R (Octonion R)) x) y z +
        trialityTrilinearForm R x ((D : Module.End R (Octonion R)) y) z +
        trialityTrilinearForm R x y ((D : Module.End R (Octonion R)) z) = 0 := by
  have h := trace_derivation_apply_eq_zero D (x * y * z)
  rw [derivationLieAlgebra.leibniz, derivationLieAlgebra.leibniz, add_mul, map_add, map_add] at h
  simpa only [trialityTrilinearForm_apply] using h

end DerivationCalculus

/-! ### 3. Schafer's inner derivations of the split octonions -/

section InnerDerivation

variable {R : Type*} [CommRing R]

/-- **Schafer's inner derivation endomorphism** $D_{x, y} = [L_x, L_y] + [L_x, R_y] + [R_x, R_y]$
of the split octonions over a commutative ring `R`. -/
def innerDerivationEnd (x y : Octonion R) : Module.End R (Octonion R) :=
  ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ +
    ⁅LinearMap.mulLeft R x, LinearMap.mulRight R y⁆ +
    ⁅LinearMap.mulRight R x, LinearMap.mulRight R y⁆

/-- Operator-commutator definition of `innerDerivationEnd`. -/
theorem innerDerivationEnd_def (x y : Octonion R) :
    innerDerivationEnd x y =
      ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ +
        ⁅LinearMap.mulLeft R x, LinearMap.mulRight R y⁆ +
        ⁅LinearMap.mulRight R x, LinearMap.mulRight R y⁆ :=
  (rfl)

/-- **Explicit commutator-associator action of Schafer's inner derivation**:
$D_{x, y}(z) = [[x, y], z] - 3 [x, y, z] = (x y - y x) z - z (x y - y x) - 3 [x, y, z]$. -/
@[simp, grind =]
theorem innerDerivationEnd_apply (x y z : Octonion R) :
    innerDerivationEnd x y z =
      (x * y - y * x) * z - z * (x * y - y * x) - (3 : R) • associator x y z := by
  have h1 : x * (y * z) - y * (x * z) =
      (x * y - y * x) * z - associator x y z + associator y x z := by
    simp only [associator_apply, sub_mul]
    abel
  have h2 : x * (z * y) - (x * z) * y = -associator x z y := by
    simp only [associator_apply]
    abel
  have h3 : (z * y) * x - (z * x) * y =
      -(z * (x * y - y * x)) + associator z y x - associator z x y := by
    simp only [associator_apply, mul_sub]
    abel
  rw [associator_swap_left x y z] at h1
  rw [associator_swap_right x y z, neg_neg] at h2
  rw [associator_swap_outer x y z, associator_cycle_right x y z] at h3
  have lhs_eq : innerDerivationEnd x y z =
      (x * (y * z) - y * (x * z)) + (x * (z * y) - (x * z) * y) +
        ((z * y) * x - (z * x) * y) := by
    simp only [innerDerivationEnd_def, LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply,
      _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [lhs_eq, h1, h2, h3]
  module

/-- Alternating diagonal vanishing of `innerDerivationEnd`: `innerDerivationEnd x x = 0`. -/
@[simp, grind =]
theorem innerDerivationEnd_self (x : Octonion R) : innerDerivationEnd x x = 0 := by
  ext z : 1
  simp [innerDerivationEnd_apply]

/-- Alternating symmetry of `innerDerivationEnd`: $D_{y, x} = -D_{x, y}$. -/
theorem innerDerivationEnd_swap (x y : Octonion R) :
    innerDerivationEnd y x = -innerDerivationEnd x y := by
  ext z : 1
  simp only [innerDerivationEnd_apply, LinearMap.neg_apply, associator_swap_left x y z,
    smul_neg, sub_neg_eq_add]
  have hcomm : y * x - x * y = -(x * y - y * x) := by abel
  rw [hcomm, neg_mul, mul_neg]
  module

/-- Additivity of `innerDerivationEnd` in its first argument. -/
theorem innerDerivationEnd_add_left (x₁ x₂ y : Octonion R) :
    innerDerivationEnd (x₁ + x₂) y = innerDerivationEnd x₁ y + innerDerivationEnd x₂ y := by
  ext z : 1
  simp only [innerDerivationEnd_apply, LinearMap.add_apply, associator_add_left, smul_add,
    add_mul, mul_add, sub_mul, mul_sub]
  abel

/-- Additivity of `innerDerivationEnd` in its second argument. -/
theorem innerDerivationEnd_add_right (x y₁ y₂ : Octonion R) :
    innerDerivationEnd x (y₁ + y₂) = innerDerivationEnd x y₁ + innerDerivationEnd x y₂ := by
  ext z : 1
  simp only [innerDerivationEnd_apply, LinearMap.add_apply, associator_add_middle, smul_add,
    add_mul, mul_add, sub_mul, mul_sub]
  abel

/-- Scalar linearity of `innerDerivationEnd` in its first argument. -/
theorem innerDerivationEnd_smul_left (r : R) (x y : Octonion R) :
    innerDerivationEnd (r • x) y = r • innerDerivationEnd x y := by
  ext z : 1
  simp only [innerDerivationEnd_apply, LinearMap.smul_apply, associator_smul_left,
    ← smul_sub, smul_mul_assoc, mul_smul_comm]
  rw [smul_comm (3 : R) r, ← smul_sub]

/-- Scalar linearity of `innerDerivationEnd` in its second argument. -/
theorem innerDerivationEnd_smul_right (r : R) (x y : Octonion R) :
    innerDerivationEnd x (r • y) = r • innerDerivationEnd x y := by
  ext z : 1
  simp only [innerDerivationEnd_apply, LinearMap.smul_apply, associator_smul_middle,
    ← smul_sub, smul_mul_assoc, mul_smul_comm]
  rw [smul_comm (3 : R) r, ← smul_sub]

/-- Left evaluation at `1` vanishes: `innerDerivationEnd 1 y = 0`. -/
@[simp, grind =]
theorem innerDerivationEnd_one_left (y : Octonion R) : innerDerivationEnd 1 y = 0 := by
  ext z : 1
  simp [innerDerivationEnd_apply]

/-- Right evaluation at `1` vanishes: `innerDerivationEnd x 1 = 0`. -/
@[simp, grind =]
theorem innerDerivationEnd_one_right (x : Octonion R) : innerDerivationEnd x 1 = 0 := by
  ext z : 1
  simp [innerDerivationEnd_apply]

section PeirceBasis

attribute [local simp] LinearMap.map_add₂ LinearMap.map_sub₂ LinearMap.map_smul₂
  dotProduct_comm cross_dot_cross _root_.cross_cross_eq_smul_sub_smul
  _root_.cross_cross_eq_smul_sub_smul'

private theorem innerDerivationEnd_idempotent_upper (u : Fin 3 → R) :
    innerDerivationEnd ⟨1, 0, 0, 0⟩ ⟨0, 0, u, 0⟩ =
      -(upperDerivation u : Module.End R (Octonion R)) := by
  ext z : 1
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [associator_apply]
  · simp [associator_apply]
  · simp [associator_apply]
    module
  · simp [associator_apply, -_root_.cross_anticomm]
    linear_combination (norm := module) -_root_.cross_anticomm' u z.v

private theorem innerDerivationEnd_idempotent_lower (t : Fin 3 → R) :
    innerDerivationEnd ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, t⟩ =
      -(lowerDerivation t : Module.End R (Octonion R)) := by
  ext z : 1
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [associator_apply]
  · simp [associator_apply]
  · simp [associator_apply, -_root_.cross_anticomm]
    linear_combination (norm := module) -_root_.cross_anticomm' t z.w
  · simp [associator_apply]
    module

private theorem innerDerivationEnd_upper_upper (u u' : Fin 3 → R) :
    innerDerivationEnd ⟨0, 0, u, 0⟩ ⟨0, 0, u', 0⟩ =
      -(lowerDerivation (u ⨯₃ u') : Module.End R (Octonion R)) := by
  ext z : 1
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp only [innerDerivationEnd_apply, associator_apply, sub_a, mul_a, mul_zero,
      dotProduct_zero, add_zero, sub_self, zero_mul, sub_v, mul_v, zero_smul, map_zero,
      dotProduct_comm, sub_w, mul_w, smul_zero, zero_add, dotProduct_sub,
      zero_sub, neg_sub, smul_a, smul_eq_mul, LinearMap.neg_apply, neg_a,
      lowerDerivation_apply_a, neg_neg]
    rw [triple_product_permutation u u' z.v, triple_product_permutation u' z.v u,
      ← _root_.cross_anticomm u u', dotProduct_neg]
    ring
  · simp only [innerDerivationEnd_apply, associator_apply, sub_b, mul_b, mul_zero,
      dotProduct_comm, dotProduct_zero, zero_dotProduct, add_zero, sub_self, zero_mul, sub_w,
      mul_w, smul_zero, zero_add, dotProduct_sub, sub_v, mul_v, zero_smul, map_zero,
      sub_zero, smul_b, smul_eq_mul, LinearMap.neg_apply, neg_b, lowerDerivation_apply_b]
    rw [← _root_.cross_anticomm u u', dotProduct_neg]
    ring
  · simp [associator_apply]
    module
  · simp [associator_apply, -_root_.cross_anticomm]
    linear_combination (norm := module) -(z.a - z.b) • _root_.cross_anticomm' u u'

private theorem innerDerivationEnd_lower_lower (t t' : Fin 3 → R) :
    innerDerivationEnd ⟨0, 0, 0, t⟩ ⟨0, 0, 0, t'⟩ =
      -(upperDerivation (t ⨯₃ t') : Module.End R (Octonion R)) := by
  ext z : 1
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp only [innerDerivationEnd_apply, associator_apply, sub_a, mul_a, mul_zero,
      dotProduct_comm, dotProduct_zero, zero_dotProduct, add_zero, sub_self, zero_mul, sub_v,
      mul_v, smul_zero, zero_sub, dotProduct_sub, dotProduct_neg, zero_add, sub_w, mul_w,
      zero_smul, map_zero, sub_zero, smul_a, smul_eq_mul, LinearMap.neg_apply, neg_a,
      upperDerivation_apply_a, neg_neg]
    rw [← _root_.cross_anticomm t t', dotProduct_neg]
    ring
  · simp only [innerDerivationEnd_apply, associator_apply, sub_b, mul_b, mul_zero,
      dotProduct_zero, add_zero, sub_self, zero_mul, sub_w, mul_w, zero_smul,
      map_zero, dotProduct_comm, sub_v, mul_v, smul_zero, zero_sub,
      dotProduct_sub, dotProduct_neg, zero_add, neg_sub, smul_b, smul_eq_mul,
      LinearMap.neg_apply, neg_b, upperDerivation_apply_b]
    rw [triple_product_permutation t t' z.w, triple_product_permutation t' z.w t,
      ← _root_.cross_anticomm t t', dotProduct_neg]
    ring
  · simp [associator_apply, -_root_.cross_anticomm]
    linear_combination (norm := module) -(z.a - z.b) • _root_.cross_anticomm' t t'
  · simp [associator_apply]
    module

private theorem innerDerivationEnd_upper_lower (u t : Fin 3 → R) :
    innerDerivationEnd ⟨0, 0, u, 0⟩ ⟨0, 0, 0, t⟩ =
      -(slDerivation (slOfVectors u t) : Module.End R (Octonion R)) := by
  ext z : 1
  refine Octonion.ext ?_ ?_ ?_ ?_
  · simp [associator_apply]
    ring
  · simp [associator_apply]
    ring
  · simp [associator_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec]
    module
  · simp [associator_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec]
    module

end PeirceBasis

/-- **Schafer's theorem for the split octonions**: for all `x, y : Octonion R` over any
commutative ring `R`, `innerDerivationEnd x y` is a derivation of `Octonion R`. -/
theorem innerDerivationEnd_mem_derivationLieAlgebra (x y : Octonion R) :
    innerDerivationEnd x y ∈ derivationLieAlgebra R (Octonion R) := by
  have decomp : ∀ w : Octonion R,
      w = (w.a - w.b) • ⟨1, 0, 0, 0⟩ + w.b • 1 + ⟨0, 0, w.v, 0⟩ + ⟨0, 0, 0, w.w⟩ := by
    intro w
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  have h_idem_mem : ∀ z : Octonion R,
      innerDerivationEnd ⟨1, 0, 0, 0⟩ z ∈ derivationLieAlgebra R (Octonion R) := by
    intro z
    rw [decomp z, innerDerivationEnd_add_right, innerDerivationEnd_add_right,
      innerDerivationEnd_add_right, innerDerivationEnd_smul_right, innerDerivationEnd_self,
      smul_zero, zero_add, innerDerivationEnd_smul_right, innerDerivationEnd_one_right,
      smul_zero, zero_add, innerDerivationEnd_idempotent_upper,
      innerDerivationEnd_idempotent_lower]
    exact add_mem (neg_mem (upperDerivation z.v).property) (neg_mem (lowerDerivation z.w).property)
  have h_up_mem : ∀ (u : Fin 3 → R) (z : Octonion R),
      innerDerivationEnd ⟨0, 0, u, 0⟩ z ∈ derivationLieAlgebra R (Octonion R) := by
    intro u z
    rw [decomp z, innerDerivationEnd_add_right, innerDerivationEnd_add_right,
      innerDerivationEnd_add_right, innerDerivationEnd_smul_right,
      innerDerivationEnd_swap ⟨1, 0, 0, 0⟩ ⟨0, 0, u, 0⟩, innerDerivationEnd_idempotent_upper,
      neg_neg, innerDerivationEnd_smul_right, innerDerivationEnd_one_right, smul_zero, add_zero,
      innerDerivationEnd_upper_upper, innerDerivationEnd_upper_lower]
    exact add_mem
      (add_mem ((derivationLieAlgebra R (Octonion R)).smul_mem _ (upperDerivation u).property)
        (neg_mem (lowerDerivation (u ⨯₃ z.v)).property))
      (neg_mem (slDerivation (slOfVectors u z.w)).property)
  have h_low_mem : ∀ (t : Fin 3 → R) (z : Octonion R),
      innerDerivationEnd ⟨0, 0, 0, t⟩ z ∈ derivationLieAlgebra R (Octonion R) := by
    intro t z
    rw [decomp z, innerDerivationEnd_add_right, innerDerivationEnd_add_right,
      innerDerivationEnd_add_right, innerDerivationEnd_smul_right,
      innerDerivationEnd_swap ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, t⟩, innerDerivationEnd_idempotent_lower,
      neg_neg, innerDerivationEnd_smul_right, innerDerivationEnd_one_right, smul_zero, add_zero,
      innerDerivationEnd_swap ⟨0, 0, z.v, 0⟩ ⟨0, 0, 0, t⟩, innerDerivationEnd_upper_lower,
      neg_neg, innerDerivationEnd_lower_lower]
    exact add_mem
      (add_mem ((derivationLieAlgebra R (Octonion R)).smul_mem _ (lowerDerivation t).property)
        (slDerivation (slOfVectors z.v t)).property)
      (neg_mem (upperDerivation (t ⨯₃ z.w)).property)
  rw [decomp x, innerDerivationEnd_add_left, innerDerivationEnd_add_left,
    innerDerivationEnd_add_left, innerDerivationEnd_smul_left, innerDerivationEnd_smul_left,
    innerDerivationEnd_one_left, smul_zero, add_zero]
  exact add_mem
    (add_mem ((derivationLieAlgebra R (Octonion R)).smul_mem _ (h_idem_mem y)) (h_up_mem x.v y))
    (h_low_mem x.w y)

/-- **Schafer's inner derivation** $D_{x, y} \in \mathrm{Der}_R(\mathbb{O}(R))$, bundled as an
element of `derivationLieAlgebra R (Octonion R)`. -/
def innerDerivation (x y : Octonion R) : derivationLieAlgebra R (Octonion R) :=
  ⟨innerDerivationEnd x y, innerDerivationEnd_mem_derivationLieAlgebra x y⟩

/-- Definition of `innerDerivation` as `innerDerivationEnd` bundled into
`derivationLieAlgebra R (Octonion R)`. -/
theorem innerDerivation_def (x y : Octonion R) :
    innerDerivation x y =
      ⟨innerDerivationEnd x y, innerDerivationEnd_mem_derivationLieAlgebra x y⟩ :=
  (rfl)

/-- Coercion of `innerDerivation x y` to `Module.End R (Octonion R)` is `innerDerivationEnd x y`. -/
@[simp, grind =]
theorem coe_innerDerivation (x y : Octonion R) :
    (innerDerivation x y : Module.End R (Octonion R)) = innerDerivationEnd x y :=
  (rfl)

/-- Diagonal vanishing of Schafer's inner derivation: `innerDerivation x x = 0`. -/
@[simp, grind =]
theorem innerDerivation_self (x : Octonion R) : innerDerivation x x = 0 :=
  Subtype.ext (innerDerivationEnd_self x)

/-- Alternating symmetry of `innerDerivation`: `innerDerivation y x = -innerDerivation x y`. -/
theorem innerDerivation_swap (x y : Octonion R) :
    innerDerivation y x = -innerDerivation x y :=
  Subtype.ext (innerDerivationEnd_swap x y)

/-- Additivity of `innerDerivation` in its first argument. -/
@[simp, grind =]
theorem innerDerivation_add_left (x₁ x₂ y : Octonion R) :
    innerDerivation (x₁ + x₂) y = innerDerivation x₁ y + innerDerivation x₂ y :=
  Subtype.ext (innerDerivationEnd_add_left x₁ x₂ y)

/-- Additivity of `innerDerivation` in its second argument. -/
@[simp, grind =]
theorem innerDerivation_add_right (x y₁ y₂ : Octonion R) :
    innerDerivation x (y₁ + y₂) = innerDerivation x y₁ + innerDerivation x y₂ :=
  Subtype.ext (innerDerivationEnd_add_right x y₁ y₂)

/-- Scalar linearity of `innerDerivation` in its first argument. -/
@[simp, grind =]
theorem innerDerivation_smul_left (r : R) (x y : Octonion R) :
    innerDerivation (r • x) y = r • innerDerivation x y :=
  Subtype.ext (innerDerivationEnd_smul_left r x y)

/-- Scalar linearity of `innerDerivation` in its second argument. -/
@[simp, grind =]
theorem innerDerivation_smul_right (r : R) (x y : Octonion R) :
    innerDerivation x (r • y) = r • innerDerivation x y :=
  Subtype.ext (innerDerivationEnd_smul_right r x y)

/-- Left evaluation at `1` vanishes: `innerDerivation 1 y = 0`. -/
@[simp, grind =]
theorem innerDerivation_one_left (y : Octonion R) : innerDerivation 1 y = 0 :=
  Subtype.ext (innerDerivationEnd_one_left y)

/-- Right evaluation at `1` vanishes: `innerDerivation x 1 = 0`. -/
@[simp, grind =]
theorem innerDerivation_one_right (x : Octonion R) : innerDerivation x 1 = 0 :=
  Subtype.ext (innerDerivationEnd_one_right x)

/-- **Equivariance of Schafer's inner derivations under `Der 𝕆`**: for every derivation
`D : derivationLieAlgebra R (Octonion R)` and all `x, y : Octonion R`,
$[D, D_{x, y}] = D_{D(x), y} + D_{x, D(y)}$. -/
theorem lie_derivation_innerDerivation (D : derivationLieAlgebra R (Octonion R))
    (x y : Octonion R) :
    ⁅D, innerDerivation x y⁆ =
      innerDerivation ((D : Module.End R (Octonion R)) x) y +
        innerDerivation x ((D : Module.End R (Octonion R)) y) := by
  refine derivationLieAlgebra.ext fun z ↦ ?_
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply,
    _root_.mul_apply_eq_comp, AddMemClass.coe_add, coe_innerDerivation, innerDerivationEnd_apply,
    map_sub, _root_.map_smul, derivationLieAlgebra.leibniz, derivation_apply_associator, add_mul,
    mul_add, sub_mul, mul_sub, smul_add]
  abel

/-- Over any nontrivial commutative ring `R`, there exist octonions `x, y : Octonion R` whose
Schafer inner derivation `innerDerivation x y` is nonzero. -/
theorem exists_innerDerivation_ne_zero [Nontrivial R] :
    ∃ x y : Octonion R, innerDerivation x y ≠ 0 := by
  refine ⟨⟨0, 0, Pi.single 0 1, 0⟩, ⟨1, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun D : derivationLieAlgebra R (Octonion R) ↦
    ((D : Module.End R (Octonion R)) ⟨1, 0, 0, 0⟩).v 0) h
  have hswap := innerDerivation_swap (⟨1, 0, 0, 0⟩ : Octonion R) ⟨0, 0, Pi.single 0 1, 0⟩
  rw [hswap] at h1
  simp [innerDerivationEnd_idempotent_upper] at h1

end InnerDerivation

end TauCeti.Octonion

end
