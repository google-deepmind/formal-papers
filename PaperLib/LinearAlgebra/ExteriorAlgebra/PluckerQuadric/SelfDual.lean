module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# Rank-`4` Hodge Star, Self-Dual/Anti-Self-Dual Splitting, and Non-Decomposability Witnesses

Given a commutative ring `R`, an `R`-module `M`, and a `4`-element basis
`b : Module.Basis (Fin 4) R M`, this module develops the characteristic-free rank-`4` Hodge star
`b.rankFourHodgeStar` (with its `[Nontrivial R]` bridge to `exteriorPower.hodgeStar`), the
self-dual and anti-self-dual bivector submodules `b.selfDualBivectors` and
`b.antiSelfDualBivectors` with their bundled `3`-element bases `b.selfDualBasis` and
`b.antiSelfDualBasis`, their orthogonal direct-sum splitting and signature `(3, 3)` Plücker
identity when `2 ∈ Rˣ`, and rank-`4` non-decomposability and separation witnesses.

## Main declarations

- `Module.Basis.toDual_exteriorPower_bivector`, `Module.Basis.toDual_exteriorPower_two_apply`,
  `Module.Basis.rankFourHodgeStar`, `Module.Basis.rankFourHodgeStar_eq_hodgeStar`,
  `Module.Basis.rankFourHodgeStar_rankFourHodgeStar`, `Module.Basis.rankFourHodgeStar_trans_self`
- `Module.Basis.selfDualBivectors`, `Module.Basis.antiSelfDualBivectors`,
  `Module.Basis.selfDualGen`, `Module.Basis.antiSelfDualGen`,
  `Module.Basis.selfDualBasis`, `Module.Basis.antiSelfDualBasis`
- `Module.Basis.toDual_exteriorPower_eq_zero_of_selfDual`,
  `Module.Basis.orthogonalBilin_selfDualBivectors`,
  `Module.Basis.isCompl_selfDualBivectors_antiSelfDualBivectors`,
  `Module.Basis.toDual_exteriorPower_eq_add_proj`,
  `Module.Basis.two_mul_pluckerQuadraticForm_eq_sub_selfDual_antiSelfDual`
- `Module.Basis.not_exists_ιMulti_eq_bivector_zero_one_add_two_three`,
  `Module.Basis.bivector_zero_one_notMem_selfDual_and_antiSelfDual`,
  `Module.Basis.alphaPlane_betaPlane_separation_witnesses`
-/

@[expose] public section

namespace Module.Basis

/-! ### 1. Rank-`4` Hodge Star and Self-Dual/Anti-Self-Dual Submodules -/

noncomputable section RankFourHodgeStar

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any finite basis `b` with decidable index equality, `b.toDual` is bijective. -/
theorem bijective_toDual {ι : Type*} [DecidableEq ι] [Finite ι] (b : Module.Basis ι R M) :
    Function.Bijective b.toDual :=
  b.toDualEquiv.bijective

/-- Evaluation of `LinearMap.BilinForm.exteriorPower b.toDual 2` on standard basis bivectors
`b.bivector i j` and `b.bivector k l`. -/
@[simp, grind =]
theorem toDual_exteriorPower_bivector (b : Module.Basis (Fin 4) R M)
    (i j k l : Fin 4) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 (b.bivector i j) (b.bivector k l) =
      (if i = k then 1 else 0) * (if j = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  rw [bivector_def, bivector_def, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, b.toDual_apply]

/-- Coordinate formula for `LinearMap.BilinForm.exteriorPower b.toDual 2` on `⋀[R]^2 M`. -/
theorem toDual_exteriorPower_two_apply (b : Module.Basis (Fin 4) R M)
    (x y : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 x y =
      b.bivectorCoord 0 1 (by decide) x * b.bivectorCoord 0 1 (by decide) y +
        b.bivectorCoord 0 2 (by decide) x * b.bivectorCoord 0 2 (by decide) y +
        b.bivectorCoord 0 3 (by decide) x * b.bivectorCoord 0 3 (by decide) y +
        b.bivectorCoord 1 2 (by decide) x * b.bivectorCoord 1 2 (by decide) y +
        b.bivectorCoord 1 3 (by decide) x * b.bivectorCoord 1 3 (by decide) y +
        b.bivectorCoord 2 3 (by decide) x * b.bivectorCoord 2 3 (by decide) y := by
  conv_lhs => rw [b.eq_sum_bivectorCoord_smul_bivector x, b.eq_sum_bivectorCoord_smul_bivector y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    toDual_exteriorPower_bivector, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- The induced form `LinearMap.BilinForm.exteriorPower b.toDual 2` on `⋀[R]^2 M` is symmetric. -/
theorem isSymm_toDual_exteriorPower_two (b : Module.Basis (Fin 4) R M) :
    (LinearMap.BilinForm.exteriorPower b.toDual 2).IsSymm :=
  LinearMap.IsSymm.exteriorPower (B := b.toDual) ⟨b.toDual_comm⟩ 2

/-- Symmetry of `LinearMap.BilinForm.exteriorPower b.toDual 2` in two-argument form. -/
theorem toDual_exteriorPower_two_comm (b : Module.Basis (Fin 4) R M)
    (x y : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 x y =
      LinearMap.BilinForm.exteriorPower b.toDual 2 y x :=
  (b.isSymm_toDual_exteriorPower_two).eq x y

/-- For any `4`-element basis `b`, wedging on `⋀[R]^2 M` followed by `b.exteriorPowerTopEquiv`
gives a bijective pairing `⋀[R]^2 M →ₗ[R] Module.Dual R (⋀[R]^2 M)`. -/
theorem bijective_wedge_compr₂_exteriorPowerTopEquiv (b : Module.Basis (Fin 4) R M) :
    Function.Bijective
      ((_root_.exteriorPower.wedge R M 2 2).compr₂ b.exteriorPowerTopEquiv.toLinearMap) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (⋀[R]^2 M) := Module.subsingleton R _
    have : Subsingleton (Module.Dual R (⋀[R]^2 M)) := Module.subsingleton R _
    exact Function.bijective_of_subsingleton' _
  · have : Module.Free R M := Module.Free.of_basis b
    have : Module.Finite R M := Module.Finite.of_basis b
    have hfin : Module.finrank R M = 4 := by simp [Module.finrank_eq_card_basis b]
    let vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R :=
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[R]^d M) hfin)).trans b.exteriorPowerTopEquiv
    rw [← _root_.exteriorPower.wedgePairing_eq_compr₂_of_finrank_eq 4 hfin (k := 2) (l := 2)
      rfl b.exteriorPowerTopEquiv]
    exact LinearMap.IsPerfPair.bijective_left
      (_root_.exteriorPower.wedgePairing vol (rfl.trans hfin.symm))

/-- **The rank-`4` Hodge star equivalence** `b.rankFourHodgeStar : ⋀[R]^2 M ≃ₗ[R] ⋀[R]^2 M`,
defined unconditionally over every commutative ring `R` (with zero `Module.finrank` cast) via
`(_root_.exteriorPower.wedge R M 2 2).compr₂ b.exteriorPowerTopEquiv.toLinearMap` and
`LinearMap.BilinForm.exteriorPower b.toDual 2`. -/
def rankFourHodgeStar (b : Module.Basis (Fin 4) R M) : ⋀[R]^2 M ≃ₗ[R] ⋀[R]^2 M :=
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  (LinearEquiv.ofBijective
      ((_root_.exteriorPower.wedge R M 2 2).compr₂ b.exteriorPowerTopEquiv.toLinearMap)
      (bijective_wedge_compr₂_exteriorPowerTopEquiv b)).trans
    (LinearEquiv.ofBijective (LinearMap.BilinForm.exteriorPower b.toDual 2)
      (LinearMap.BilinForm.bijective_exteriorPower b.toDual 2 b.bijective_toDual)).symm

/-- Definitional unfolding of `Module.Basis.rankFourHodgeStar`. -/
theorem rankFourHodgeStar_def (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar =
      have : Module.Free R M := Module.Free.of_basis b
      have : Module.Finite R M := Module.Finite.of_basis b
      (LinearEquiv.ofBijective
          ((_root_.exteriorPower.wedge R M 2 2).compr₂ b.exteriorPowerTopEquiv.toLinearMap)
          (bijective_wedge_compr₂_exteriorPowerTopEquiv b)).trans
        (LinearEquiv.ofBijective (LinearMap.BilinForm.exteriorPower b.toDual 2)
          (LinearMap.BilinForm.bijective_exteriorPower b.toDual 2
            b.bijective_toDual)).symm :=
  rfl

/-- Defining adjunction `B_{b, ∧²}(⋆_b x, y) = vol_b(x ∧ y)` for `b.rankFourHodgeStar`. -/
@[simp, grind =]
theorem toDual_exteriorPower_rankFourHodgeStar (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 (b.rankFourHodgeStar x) =
      ((_root_.exteriorPower.wedge R M 2 2).compr₂ b.exteriorPowerTopEquiv.toLinearMap) x := by
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  change (LinearEquiv.ofBijective (LinearMap.BilinForm.exteriorPower b.toDual 2)
    (LinearMap.BilinForm.bijective_exteriorPower b.toDual 2 b.bijective_toDual))
      (b.rankFourHodgeStar x) = _
  simp [rankFourHodgeStar_def]

/-- Pointwise adjunction `B_{b, ∧²}(⋆_b x, y) = b.exteriorPowerTopEquiv (x ∧ y)`. -/
theorem toDual_exteriorPower_rankFourHodgeStar_apply (b : Module.Basis (Fin 4) R M)
    (x y : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 (b.rankFourHodgeStar x) y =
      b.exteriorPowerTopEquiv (_root_.exteriorPower.wedge R M 2 2 x y) := by
  rw [toDual_exteriorPower_rankFourHodgeStar, LinearMap.compr₂_apply,
    LinearEquiv.coe_toLinearMap]

/-- **Bridge to `exteriorPower.hodgeStar`**: over any nontrivial commutative ring `R`,
`b.rankFourHodgeStar` coincides with `exteriorPower.hodgeStar` associated to
`b.toDual` and `b.exteriorPowerTopEquiv`. -/
theorem rankFourHodgeStar_eq_hodgeStar [Nontrivial R] [Module.Free R M] [Module.Finite R M]
    (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar =
      _root_.exteriorPower.hodgeStar b.toDual b.bijective_toDual
        ((LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans
          b.exteriorPowerTopEquiv)
        (by simp [Module.finrank_eq_card_basis b]) := by
  have hfin : Module.finrank R M = 4 := by simp [Module.finrank_eq_card_basis b]
  ext x : 1
  apply (LinearMap.BilinForm.bijective_exteriorPower b.toDual 2
    b.bijective_toDual).injective
  rw [toDual_exteriorPower_rankFourHodgeStar]
  change _ = (LinearEquiv.ofBijective (LinearMap.BilinForm.exteriorPower b.toDual 2)
    (LinearMap.BilinForm.bijective_exteriorPower b.toDual 2 b.bijective_toDual))
      (_root_.exteriorPower.hodgeStar b.toDual b.bijective_toDual _ _ x)
  rw [_root_.exteriorPower.hodgeStar_apply, LinearEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun
    (_root_.exteriorPower.wedgePairing_eq_compr₂_of_finrank_eq 4 hfin (k := 2) (l := 2) rfl
      b.exteriorPowerTopEquiv) x).symm

/-- Explicit six-coordinate expansion of `b.rankFourHodgeStar x`. -/
theorem rankFourHodgeStar_apply (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    b.rankFourHodgeStar x =
      b.bivectorCoord 2 3 (by decide) x • b.bivector 0 1 -
        b.bivectorCoord 1 3 (by decide) x • b.bivector 0 2 +
        b.bivectorCoord 1 2 (by decide) x • b.bivector 0 3 +
        b.bivectorCoord 0 3 (by decide) x • b.bivector 1 2 -
        b.bivectorCoord 0 2 (by decide) x • b.bivector 1 3 +
        b.bivectorCoord 0 1 (by decide) x • b.bivector 2 3 := by
  have hcoord : ∀ {i j : Fin 4} (h : i < j) (z : ⋀[R]^2 M),
      b.bivectorCoord i j h z =
        LinearMap.BilinForm.exteriorPower b.toDual 2 z (b.bivector i j) := by
    intro i j h z
    rw [b.toDual_exteriorPower_two_apply z (b.bivector i j)]
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp
  refine b.ext_bivectorCoord ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · rw [hcoord _ (b.rankFourHodgeStar x),
        toDual_exteriorPower_rankFourHodgeStar_apply, b.exteriorPowerTopEquiv_wedge]
      simp

/-- `b.rankFourHodgeStar` maps `b.bivector 0 1` to `b.bivector 2 3`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_zero_one (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 0 1) = b.bivector 2 3 := by rw [rankFourHodgeStar_apply]; simp

/-- `b.rankFourHodgeStar` maps `b.bivector 0 2` to `-b.bivector 1 3`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_zero_two (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 0 2) = -b.bivector 1 3 := by rw [rankFourHodgeStar_apply]; simp

/-- `b.rankFourHodgeStar` maps `b.bivector 0 3` to `b.bivector 1 2`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_zero_three (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 0 3) = b.bivector 1 2 := by rw [rankFourHodgeStar_apply]; simp

/-- `b.rankFourHodgeStar` maps `b.bivector 1 2` to `b.bivector 0 3`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_one_two (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 1 2) = b.bivector 0 3 := by rw [rankFourHodgeStar_apply]; simp

/-- `b.rankFourHodgeStar` maps `b.bivector 1 3` to `-b.bivector 0 2`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_one_three (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 1 3) = -b.bivector 0 2 := by rw [rankFourHodgeStar_apply]; simp

/-- `b.rankFourHodgeStar` maps `b.bivector 2 3` to `b.bivector 0 1`. -/
@[simp, grind =]
theorem rankFourHodgeStar_bivector_two_three (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar (b.bivector 2 3) = b.bivector 0 1 := by rw [rankFourHodgeStar_apply]; simp

/-- **Characteristic-free involutivity of `b.rankFourHodgeStar`**: over any commutative ring `R`,
`b.rankFourHodgeStar (b.rankFourHodgeStar x) = x`. -/
@[simp, grind =]
theorem rankFourHodgeStar_rankFourHodgeStar (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    b.rankFourHodgeStar (b.rankFourHodgeStar x) = x := by
  conv_rhs => rw [b.eq_sum_bivectorCoord_smul_bivector x]
  rw [b.rankFourHodgeStar_apply x]
  simp only [map_add, map_sub, map_smul, smul_neg, rankFourHodgeStar_bivector_zero_one,
    rankFourHodgeStar_bivector_zero_two, rankFourHodgeStar_bivector_zero_three,
    rankFourHodgeStar_bivector_one_two, rankFourHodgeStar_bivector_one_three,
    rankFourHodgeStar_bivector_two_three]
  abel

/-- Equivalence-level involutivity `b.rankFourHodgeStar.trans b.rankFourHodgeStar = .refl R _`. -/
theorem rankFourHodgeStar_trans_self (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar.trans b.rankFourHodgeStar = LinearEquiv.refl R (⋀[R]^2 M) :=
  LinearEquiv.ext b.rankFourHodgeStar_rankFourHodgeStar

/-- `b.rankFourHodgeStar` is its own inverse linear equivalence. -/
@[simp, grind =]
theorem rankFourHodgeStar_symm (b : Module.Basis (Fin 4) R M) :
    b.rankFourHodgeStar.symm = b.rankFourHodgeStar :=
  LinearEquiv.ext fun x ↦ b.rankFourHodgeStar.injective (by simp)

/-- Pairing `x` against `b.rankFourHodgeStar x` under `LinearMap.BilinForm.exteriorPower b.toDual 2`
equals `2 * b.pluckerQuadraticForm x`. -/
theorem toDual_exteriorPower_self_rankFourHodgeStar (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 x (b.rankFourHodgeStar x) =
      2 * b.pluckerQuadraticForm x := by
  rw [b.toDual_exteriorPower_two_comm x (b.rankFourHodgeStar x),
    toDual_exteriorPower_rankFourHodgeStar_apply, b.exteriorPowerTopEquiv_wedge x x,
    pluckerQuadraticForm_apply]
  ring

/-- **Self-dual bivector submodule** `b.selfDualBivectors = ker (⋆_b - id) ≤ ⋀[R]^2 M`. -/
def selfDualBivectors (b : Module.Basis (Fin 4) R M) : Submodule R (⋀[R]^2 M) :=
  LinearMap.ker (b.rankFourHodgeStar.toLinearMap - LinearMap.id)

/-- Definitional unfolding of `Module.Basis.selfDualBivectors`. -/
theorem selfDualBivectors_def (b : Module.Basis (Fin 4) R M) :
    b.selfDualBivectors = LinearMap.ker (b.rankFourHodgeStar.toLinearMap - LinearMap.id) := rfl

/-- Membership characterization of `b.selfDualBivectors`: `x` is self-dual iff `⋆_b x = x`. -/
@[simp, grind =]
theorem mem_selfDualBivectors_iff (b : Module.Basis (Fin 4) R M) {x : ⋀[R]^2 M} :
    x ∈ b.selfDualBivectors ↔ b.rankFourHodgeStar x = x := by
  rw [selfDualBivectors_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply, sub_eq_zero]

/-- **Anti-self-dual bivector submodule** `b.antiSelfDualBivectors = ker (⋆_b + id) ≤ ⋀[R]^2 M`. -/
def antiSelfDualBivectors (b : Module.Basis (Fin 4) R M) : Submodule R (⋀[R]^2 M) :=
  LinearMap.ker (b.rankFourHodgeStar.toLinearMap + LinearMap.id)

/-- Definitional unfolding of `Module.Basis.antiSelfDualBivectors`. -/
theorem antiSelfDualBivectors_def (b : Module.Basis (Fin 4) R M) :
    b.antiSelfDualBivectors = LinearMap.ker (b.rankFourHodgeStar.toLinearMap + LinearMap.id) := rfl

/-- Membership characterization of `b.antiSelfDualBivectors`: `x` is anti-self-dual iff
`⋆_b x = -x`. -/
@[simp, grind =]
theorem mem_antiSelfDualBivectors_iff (b : Module.Basis (Fin 4) R M) {x : ⋀[R]^2 M} :
    x ∈ b.antiSelfDualBivectors ↔ b.rankFourHodgeStar x = -x := by
  rw [antiSelfDualBivectors_def, LinearMap.mem_ker, LinearMap.add_apply,
      LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]

/-- **Standard self-dual generators** `(e₀₁ + e₂₃, e₀₂ - e₁₃, e₀₃ + e₁₂)` in `⋀[R]^2 M`. -/
def selfDualGen (b : Module.Basis (Fin 4) R M) : Fin 3 → ⋀[R]^2 M :=
  ![b.bivector 0 1 + b.bivector 2 3,
    b.bivector 0 2 - b.bivector 1 3,
    b.bivector 0 3 + b.bivector 1 2]

/-- Definitional unfolding of `Module.Basis.selfDualGen`. -/
theorem selfDualGen_def (b : Module.Basis (Fin 4) R M) :
    b.selfDualGen = ![b.bivector 0 1 + b.bivector 2 3, b.bivector 0 2 - b.bivector 1 3,
      b.bivector 0 3 + b.bivector 1 2] := rfl

/-- The `0`-th standard self-dual generator `e₀₁ + e₂₃`. -/
@[simp, grind =]
theorem selfDualGen_zero (b : Module.Basis (Fin 4) R M) :
    b.selfDualGen 0 = b.bivector 0 1 + b.bivector 2 3 := rfl

/-- The `1`-st standard self-dual generator `e₀₂ - e₁₃`. -/
@[simp, grind =]
theorem selfDualGen_one (b : Module.Basis (Fin 4) R M) :
    b.selfDualGen 1 = b.bivector 0 2 - b.bivector 1 3 := rfl

/-- The `2`-nd standard self-dual generator `e₀₃ + e₁₂`. -/
@[simp, grind =]
theorem selfDualGen_two (b : Module.Basis (Fin 4) R M) :
    b.selfDualGen 2 = b.bivector 0 3 + b.bivector 1 2 := rfl

/-- Each standard self-dual generator `b.selfDualGen i` lies in `b.selfDualBivectors`. -/
theorem selfDualGen_mem (b : Module.Basis (Fin 4) R M) (i : Fin 3) :
    b.selfDualGen i ∈ b.selfDualBivectors := by
  rw [mem_selfDualBivectors_iff]; fin_cases i <;> simp [add_comm, sub_eq_add_neg]

/-- **Standard anti-self-dual generators** `(e₀₁ - e₂₃, e₀₂ + e₁₃, e₀₃ - e₁₂)` in `⋀[R]^2 M`. -/
def antiSelfDualGen (b : Module.Basis (Fin 4) R M) : Fin 3 → ⋀[R]^2 M :=
  ![b.bivector 0 1 - b.bivector 2 3,
    b.bivector 0 2 + b.bivector 1 3,
    b.bivector 0 3 - b.bivector 1 2]

/-- Definitional unfolding of `Module.Basis.antiSelfDualGen`. -/
theorem antiSelfDualGen_def (b : Module.Basis (Fin 4) R M) :
    b.antiSelfDualGen = ![b.bivector 0 1 - b.bivector 2 3, b.bivector 0 2 + b.bivector 1 3,
      b.bivector 0 3 - b.bivector 1 2] := rfl

/-- The `0`-th standard anti-self-dual generator `e₀₁ - e₂₃`. -/
@[simp, grind =]
theorem antiSelfDualGen_zero (b : Module.Basis (Fin 4) R M) :
    b.antiSelfDualGen 0 = b.bivector 0 1 - b.bivector 2 3 := rfl

/-- The `1`-st standard anti-self-dual generator `e₀₂ + e₁₃`. -/
@[simp, grind =]
theorem antiSelfDualGen_one (b : Module.Basis (Fin 4) R M) :
    b.antiSelfDualGen 1 = b.bivector 0 2 + b.bivector 1 3 := rfl

/-- The `2`-nd standard anti-self-dual generator `e₀₃ - e₁₂`. -/
@[simp, grind =]
theorem antiSelfDualGen_two (b : Module.Basis (Fin 4) R M) :
    b.antiSelfDualGen 2 = b.bivector 0 3 - b.bivector 1 2 := rfl

/-- Each standard anti-self-dual generator `b.antiSelfDualGen i` lies in
`b.antiSelfDualBivectors`. -/
theorem antiSelfDualGen_mem (b : Module.Basis (Fin 4) R M) (i : Fin 3) :
    b.antiSelfDualGen i ∈ b.antiSelfDualBivectors := by
  rw [mem_antiSelfDualBivectors_iff]; fin_cases i <;> simp

end RankFourHodgeStar

end Module.Basis

end

public section

namespace Module.Basis

/-! ### 2. Self-Dual/Anti-Self-Dual Bases and Orthogonal Splitting -/

noncomputable section SelfDualSplitting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem eq_of_rankFourHodgeStar_eq_smul (b : Module.Basis (Fin 4) R M) (ε : R)
    {x : ⋀[R]^2 M} (hstar : b.rankFourHodgeStar x = ε • x) :
    x = b.bivectorCoord 0 1 (by decide) x • (b.bivector 0 1 + ε • b.bivector 2 3) +
        b.bivectorCoord 0 2 (by decide) x • (b.bivector 0 2 - ε • b.bivector 1 3) +
        b.bivectorCoord 0 3 (by decide) x • (b.bivector 0 3 + ε • b.bivector 1 2) := by
  have h23 : b.bivectorCoord 2 3 (by decide) x = ε * b.bivectorCoord 0 1 (by decide) x := by
    simpa [rankFourHodgeStar_apply] using congrArg (b.bivectorCoord 0 1 (by decide)) hstar
  have h13 : b.bivectorCoord 1 3 (by decide) x = -(ε * b.bivectorCoord 0 2 (by decide) x) := by
    have h := congrArg (b.bivectorCoord 0 2 (by decide)) hstar
    simp only [rankFourHodgeStar_apply, map_add, map_sub, map_smul, bivectorCoord_bivector,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero] at h
    linear_combination -h
  have h12 : b.bivectorCoord 1 2 (by decide) x = ε * b.bivectorCoord 0 3 (by decide) x := by
    simpa [rankFourHodgeStar_apply] using congrArg (b.bivectorCoord 0 3 (by decide)) hstar
  conv_lhs => rw [b.eq_sum_bivectorCoord_smul_bivector x]
  rw [h23, h13, h12]; module

/-- Coordinate expansion of any self-dual bivector `x ∈ b.selfDualBivectors` along
`b.selfDualGen`. -/
theorem eq_of_mem_selfDualBivectors (b : Module.Basis (Fin 4) R M) {x : ⋀[R]^2 M}
    (hx : x ∈ b.selfDualBivectors) :
    x = b.bivectorCoord 0 1 (by decide) x • b.selfDualGen 0 +
        b.bivectorCoord 0 2 (by decide) x • b.selfDualGen 1 +
        b.bivectorCoord 0 3 (by decide) x • b.selfDualGen 2 := by
  have h := b.eq_of_rankFourHodgeStar_eq_smul 1 (by simpa using b.mem_selfDualBivectors_iff.mp hx)
  simpa only [one_smul, ← selfDualGen_zero, ← selfDualGen_one, ← selfDualGen_two] using h

/-- Coordinate expansion of any anti-self-dual bivector `x ∈ b.antiSelfDualBivectors` along
`b.antiSelfDualGen`. -/
theorem eq_of_mem_antiSelfDualBivectors (b : Module.Basis (Fin 4) R M) {x : ⋀[R]^2 M}
    (hx : x ∈ b.antiSelfDualBivectors) :
    x = b.bivectorCoord 0 1 (by decide) x • b.antiSelfDualGen 0 +
        b.bivectorCoord 0 2 (by decide) x • b.antiSelfDualGen 1 +
        b.bivectorCoord 0 3 (by decide) x • b.antiSelfDualGen 2 := by
  have h := b.eq_of_rankFourHodgeStar_eq_smul (-1)
    (by simpa using b.mem_antiSelfDualBivectors_iff.mp hx)
  simpa only [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add,
    ← antiSelfDualGen_zero, ← antiSelfDualGen_one, ← antiSelfDualGen_two] using h

private def eigenspaceBasis (b : Module.Basis (Fin 4) R M) {S : Submodule R (⋀[R]^2 M)}
    (g : Fin 3 → ⋀[R]^2 M) (hg : ∀ i, g i ∈ S)
    (hexp : ∀ x ∈ S, x = b.bivectorCoord 0 1 (by decide) x • g 0 +
      b.bivectorCoord 0 2 (by decide) x • g 1 + b.bivectorCoord 0 3 (by decide) x • g 2)
    (hcoord : ∀ f : Fin 3 →₀ R,
      b.bivectorCoord 0 1 (by decide) (f 0 • g 0 + f 1 • g 1 + f 2 • g 2) = f 0 ∧
      b.bivectorCoord 0 2 (by decide) (f 0 • g 0 + f 1 • g 1 + f 2 • g 2) = f 1 ∧
      b.bivectorCoord 0 3 (by decide) (f 0 • g 0 + f 1 • g 1 + f 2 • g 2) = f 2) :
    Module.Basis (Fin 3) R S :=
  Module.Basis.ofRepr
    { toFun := fun x ↦ Finsupp.equivFunOnFinite.symm
        ![b.bivectorCoord 0 1 (by decide) x.val, b.bivectorCoord 0 2 (by decide) x.val,
          b.bivectorCoord 0 3 (by decide) x.val]
      invFun := fun f ↦ ⟨f 0 • g 0 + f 1 • g 1 + f 2 • g 2,
        add_mem (add_mem (Submodule.smul_mem _ _ (hg 0)) (Submodule.smul_mem _ _ (hg 1)))
          (Submodule.smul_mem _ _ (hg 2))⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ Subtype.ext (hexp x.val x.property).symm
      right_inv := fun f ↦ by
        obtain ⟨h0, h1, h2⟩ := hcoord f; ext i; fin_cases i <;> simp [h0, h1, h2] }

/-- **Bundled `3`-element `R`-basis of `b.selfDualBivectors`** lifting `b.selfDualGen`. -/
def selfDualBasis (b : Module.Basis (Fin 4) R M) : Module.Basis (Fin 3) R b.selfDualBivectors :=
  b.eigenspaceBasis b.selfDualGen b.selfDualGen_mem (fun _ ↦ b.eq_of_mem_selfDualBivectors)
    fun _ ↦ ⟨by simp, by simp, by simp⟩

/-- Coercion of the `i`-th self-dual basis vector `b.selfDualBasis i` to `⋀[R]^2 M`. -/
@[simp, grind =]
theorem coe_selfDualBasis_apply (b : Module.Basis (Fin 4) R M) (i : Fin 3) :
    (b.selfDualBasis i : ⋀[R]^2 M) = b.selfDualGen i := by
  rw [selfDualBasis, eigenspaceBasis, Module.Basis.coe_ofRepr]; fin_cases i <;> simp

/-- **Bundled `3`-element `R`-basis of `b.antiSelfDualBivectors`** lifting `b.antiSelfDualGen`. -/
def antiSelfDualBasis (b : Module.Basis (Fin 4) R M) :
    Module.Basis (Fin 3) R b.antiSelfDualBivectors :=
  b.eigenspaceBasis b.antiSelfDualGen b.antiSelfDualGen_mem
    (fun _ ↦ b.eq_of_mem_antiSelfDualBivectors) fun _ ↦ ⟨by simp, by simp, by simp⟩

/-- Coercion of the `i`-th anti-self-dual basis vector `b.antiSelfDualBasis i` to `⋀[R]^2 M`. -/
@[simp, grind =]
theorem coe_antiSelfDualBasis_apply (b : Module.Basis (Fin 4) R M) (i : Fin 3) :
    (b.antiSelfDualBasis i : ⋀[R]^2 M) = b.antiSelfDualGen i := by
  rw [antiSelfDualBasis, eigenspaceBasis, Module.Basis.coe_ofRepr]; fin_cases i <;> simp

/-- **Characteristic-free orthogonality of self-dual and anti-self-dual bivectors**: for every
`u ∈ b.selfDualBivectors` and `w ∈ b.antiSelfDualBivectors`,
`LinearMap.BilinForm.exteriorPower b.toDual 2 u w = 0`. -/
theorem toDual_exteriorPower_eq_zero_of_selfDual (b : Module.Basis (Fin 4) R M)
    {u w : ⋀[R]^2 M} (hu : u ∈ b.selfDualBivectors) (hw : w ∈ b.antiSelfDualBivectors) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 u w = 0 := by
  rw [eq_of_mem_selfDualBivectors b hu, eq_of_mem_antiSelfDualBivectors b hw,
    b.toDual_exteriorPower_two_apply]
  simp only [selfDualGen_zero, selfDualGen_one, selfDualGen_two, antiSelfDualGen_zero,
    antiSelfDualGen_one, antiSelfDualGen_two, map_add, map_sub, map_smul, bivectorCoord_bivector,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul]
  ring

/-- The `B_{b, ∧²}`-orthogonal complement of `b.selfDualBivectors` is `b.antiSelfDualBivectors`. -/
@[simp, grind =]
theorem orthogonalBilin_selfDualBivectors (b : Module.Basis (Fin 4) R M) :
    b.selfDualBivectors.orthogonalBilin (LinearMap.BilinForm.exteriorPower b.toDual 2) =
      b.antiSelfDualBivectors := by
  ext y
  rw [Submodule.mem_orthogonalBilin]
  refine ⟨fun hy ↦ ?_,
    fun hy x hx ↦ b.toDual_exteriorPower_eq_zero_of_selfDual hx hy⟩
  have h0 := hy (b.selfDualGen 0) (b.selfDualGen_mem 0)
  have h1 := hy (b.selfDualGen 1) (b.selfDualGen_mem 1)
  have h2 := hy (b.selfDualGen 2) (b.selfDualGen_mem 2)
  rw [b.toDual_exteriorPower_two_apply] at h0 h1 h2
  simp only [selfDualGen_zero, selfDualGen_one, selfDualGen_two, map_add, map_sub,
    bivectorCoord_bivector, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
    ↓reduceIte, one_mul, zero_mul, neg_one_mul, add_zero, zero_add, sub_zero, zero_sub] at h0 h1 h2
  rw [mem_antiSelfDualBivectors_iff, b.rankFourHodgeStar_apply y]
  conv_rhs => rw [b.eq_sum_bivectorCoord_smul_bivector y]
  refine b.ext_bivectorCoord ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [map_add, map_sub, map_neg, map_smul, bivectorCoord_bivector, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub]
  exacts [by linear_combination h0, by linear_combination h1, by linear_combination h2,
    by linear_combination h2, by linear_combination -h1, by linear_combination h0]

/-- When `2` is invertible in `R`, `⅟(2 : R) • (x + b.rankFourHodgeStar x)` lies in
`b.selfDualBivectors`. -/
theorem selfDualProj_mem_selfDualBivectors [Invertible (2 : R)] (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    ⅟(2 : R) • (x + b.rankFourHodgeStar x) ∈ b.selfDualBivectors := by
  rw [mem_selfDualBivectors_iff, map_smul, map_add, rankFourHodgeStar_rankFourHodgeStar, add_comm]

/-- When `2` is invertible in `R`, `⅟(2 : R) • (x - b.rankFourHodgeStar x)` lies in
`b.antiSelfDualBivectors`. -/
theorem antiSelfDualProj_mem_antiSelfDualBivectors [Invertible (2 : R)]
    (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    ⅟(2 : R) • (x - b.rankFourHodgeStar x) ∈ b.antiSelfDualBivectors := by
  rw [mem_antiSelfDualBivectors_iff, map_smul, map_sub, rankFourHodgeStar_rankFourHodgeStar,
    ← smul_neg, neg_sub]

private theorem selfDualProj_decomp [Invertible (2 : R)] (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    let xPos := ⅟(2 : R) • (x + b.rankFourHodgeStar x)
    let xNeg := ⅟(2 : R) • (x - b.rankFourHodgeStar x)
    x = xPos + xNeg ∧ b.rankFourHodgeStar x = xPos - xNeg ∧
      LinearMap.BilinForm.exteriorPower b.toDual 2 xPos xNeg = 0 ∧
      LinearMap.BilinForm.exteriorPower b.toDual 2 xNeg xPos = 0 := by
  dsimp only
  have horth : LinearMap.BilinForm.exteriorPower b.toDual 2
      (⅟(2 : R) • (x + b.rankFourHodgeStar x)) (⅟(2 : R) • (x - b.rankFourHodgeStar x)) = 0 :=
    b.toDual_exteriorPower_eq_zero_of_selfDual
      (b.selfDualProj_mem_selfDualBivectors x) (b.antiSelfDualProj_mem_antiSelfDualBivectors x)
  refine ⟨?_, ?_, horth, by rw [b.toDual_exteriorPower_two_comm, horth]⟩
  · rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  · rw [← smul_sub, add_sub_sub_cancel, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- **Internal direct-sum decomposition `⋀[R]^2 M = Λ²_+(b) ⊕ Λ²_-(b)` when `2 ∈ Rˣ`**. -/
theorem isCompl_selfDualBivectors_antiSelfDualBivectors [Invertible (2 : R)]
    (b : Module.Basis (Fin 4) R M) :
    IsCompl b.selfDualBivectors b.antiSelfDualBivectors := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x ⟨hx_pos, hx_neg⟩
    have h2 : (2 : R) • x = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact (b.mem_selfDualBivectors_iff.mp hx_pos).symm.trans
        (b.mem_antiSelfDualBivectors_iff.mp hx_neg)
    rw [Submodule.mem_bot, ← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
  · rw [eq_top_iff]
    intro x _
    rw [(b.selfDualProj_decomp x).1]
    exact Submodule.add_mem_sup (b.selfDualProj_mem_selfDualBivectors x)
      (b.antiSelfDualProj_mem_antiSelfDualBivectors x)

/-- **Orthogonal norm decomposition**: when `2` is invertible in `R`, for every `x : ⋀[R]^2 M` with
projections `x_+ = ⅟(2 : R) • (x + b.rankFourHodgeStar x)` and
`x_- = ⅟(2 : R) • (x - b.rankFourHodgeStar x)`,
`B_{b, ∧²}(x, x) = B_{b, ∧²}(x_+, x_+) + B_{b, ∧²}(x_-, x_-)`. -/
theorem toDual_exteriorPower_eq_add_proj [Invertible (2 : R)]
    (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    LinearMap.BilinForm.exteriorPower b.toDual 2 x x =
      LinearMap.BilinForm.exteriorPower b.toDual 2
          (⅟(2 : R) • (x + b.rankFourHodgeStar x))
          (⅟(2 : R) • (x + b.rankFourHodgeStar x)) +
        LinearMap.BilinForm.exteriorPower b.toDual 2
          (⅟(2 : R) • (x - b.rankFourHodgeStar x))
          (⅟(2 : R) • (x - b.rankFourHodgeStar x)) := by
  obtain ⟨hx, _, horth₁, horth₂⟩ := b.selfDualProj_decomp x
  conv_lhs => rw [hx]
  simp only [map_add, LinearMap.add_apply, horth₁, horth₂, add_zero, zero_add]

/-- **Signature `(3, 3)` split-quadric identity**: when `2` is invertible in `R`, for every
`x : ⋀[R]^2 M` with projections `x_+ = ⅟(2 : R) • (x + b.rankFourHodgeStar x)` and
`x_- = ⅟(2 : R) • (x - b.rankFourHodgeStar x)`,
`2 * b.pluckerQuadraticForm x = B_{b, ∧²}(x_+, x_+) - B_{b, ∧²}(x_-, x_-)`. -/
theorem two_mul_pluckerQuadraticForm_eq_sub_selfDual_antiSelfDual [Invertible (2 : R)]
    (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    2 * b.pluckerQuadraticForm x =
      LinearMap.BilinForm.exteriorPower b.toDual 2
          (⅟(2 : R) • (x + b.rankFourHodgeStar x))
          (⅟(2 : R) • (x + b.rankFourHodgeStar x)) -
        LinearMap.BilinForm.exteriorPower b.toDual 2
          (⅟(2 : R) • (x - b.rankFourHodgeStar x))
          (⅟(2 : R) • (x - b.rankFourHodgeStar x)) := by
  obtain ⟨hx, hstar, horth₁, horth₂⟩ := b.selfDualProj_decomp x
  rw [← b.toDual_exteriorPower_self_rankFourHodgeStar,
    congrArg₂ (LinearMap.BilinForm.exteriorPower b.toDual 2 · ·) hx hstar]
  simp only [map_add, map_sub, LinearMap.add_apply, horth₁, horth₂, add_zero, zero_add]

/-! ### 3. Nontriviality and Non-Decomposability Witnesses in Rank `4` -/

/-- The Plücker quadratic form evaluates to `1` on `b.bivector 0 1 + b.bivector 2 3`. -/
@[grind =]
theorem pluckerQuadraticForm_bivector_zero_one_add_two_three (b : Module.Basis (Fin 4) R M) :
    b.pluckerQuadraticForm (b.bivector 0 1 + b.bivector 2 3) = 1 := by
  simp [pluckerQuadraticForm_apply]

/-- Over any nontrivial commutative ring `R`, `b.bivector 0 1 + b.bivector 2 3` has Plücker
quadratic value `1 ≠ 0`. -/
theorem pluckerQuadraticForm_bivector_zero_one_add_two_three_ne_zero [Nontrivial R]
    (b : Module.Basis (Fin 4) R M) :
    b.pluckerQuadraticForm (b.bivector 0 1 + b.bivector 2 3) ≠ 0 := by
  rw [pluckerQuadraticForm_bivector_zero_one_add_two_three]; exact one_ne_zero

/-- **Non-decomposability witness**: over any nontrivial commutative ring `R`, the self-dual
bivector `b.bivector 0 1 + b.bivector 2 3` is not a pure wedge `u ∧ w` in `⋀[R]^2 M`. -/
theorem not_exists_ιMulti_eq_bivector_zero_one_add_two_three [Nontrivial R]
    (b : Module.Basis (Fin 4) R M) :
    ¬ ∃ u w : M, _root_.exteriorPower.ιMulti R 2 ![u, w] = b.bivector 0 1 + b.bivector 2 3 := by
  rintro ⟨u, w, huw⟩
  have h0 := congrArg b.pluckerQuadraticForm huw
  rw [b.pluckerQuadraticForm_ιMulti, b.pluckerQuadraticForm_bivector_zero_one_add_two_three] at h0
  exact zero_ne_one h0

/-- Over any nontrivial commutative ring `R`, `b.bivector 0 1` lies outside `b.selfDualBivectors`
and `b.antiSelfDualBivectors`. -/
theorem bivector_zero_one_notMem_selfDual_and_antiSelfDual [Nontrivial R]
    (b : Module.Basis (Fin 4) R M) :
    b.bivector 0 1 ∉ b.selfDualBivectors ∧ b.bivector 0 1 ∉ b.antiSelfDualBivectors := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [b.mem_selfDualBivectors_iff.mp h] using
      congrArg (b.bivectorCoord 0 1 (by decide)) b.rankFourHodgeStar_bivector_zero_one
  · simpa [b.mem_antiSelfDualBivectors_iff.mp h] using
      congrArg (b.bivectorCoord 0 1 (by decide)) b.rankFourHodgeStar_bivector_zero_one

/-- Over any nontrivial commutative ring `R`, `b.bivector 0 1` and `b.bivector 2 3` separate
`ExteriorAlgebra.alphaPlane R (b 0)` and `ExteriorAlgebra.betaPlane R (b.coord 0)`. -/
theorem alphaPlane_betaPlane_separation_witnesses [Nontrivial R] (b : Module.Basis (Fin 4) R M) :
    b.bivector 0 1 ∈ _root_.ExteriorAlgebra.alphaPlane R (b 0) ∧
      b.bivector 2 3 ∉ _root_.ExteriorAlgebra.alphaPlane R (b 0) ∧
      b.bivector 2 3 ∈ _root_.ExteriorAlgebra.betaPlane R (b.coord 0) ∧
      b.bivector 0 1 ∉ _root_.ExteriorAlgebra.betaPlane R (b.coord 0) := by
  refine ⟨_root_.ExteriorAlgebra.ιMulti_mem_alphaPlane (b 0) (b 1), ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨w, hw⟩ := _root_.ExteriorAlgebra.mem_alphaPlane_iff.mp hmem
    have hc := congrArg (b.bivectorCoord 2 3 (by decide)) hw
    simp [bivectorCoord_ιMulti, bivectorCoord_bivector, Module.Basis.coord_apply,
      Module.Basis.repr_self] at hc
  · rw [_root_.ExteriorAlgebra.mem_betaPlane_iff]
    apply (_root_.exteriorPower.oneEquiv R M).injective
    rw [map_zero, bivector_def, TauCeti.oneEquiv_koszulDifferential_one]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  · rw [_root_.ExteriorAlgebra.mem_betaPlane_iff]
    intro h
    have h1 := congrArg (fun z ↦ b.coord 1 (_root_.exteriorPower.oneEquiv R M z)) h
    rw [map_zero, map_zero, bivector_def, TauCeti.oneEquiv_koszulDifferential_one] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero] at h1
    exact one_ne_zero h1

end SelfDualSplitting

end Module.Basis

end
