module

public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Algebra.Lie.CentralExtension.GarlandCover
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Chevalley--Eilenberg Chain Complex and Lie Algebra Homology

This module constructs the Chevalley--Eilenberg chain complex `LieAlgebra.ceChainComplex R L` over
an arbitrary commutative ring `R`, establishes its differential identities (`d ∘ d = 0`, adjoint
equivariance, Cartan contraction formula, and functoriality), identifies its low-degree
homologies `H₀`, `H₁`, and `H₂` with `⋀[R]^0 L` (and `R`), `LieAlgebra.Abelianization R L`, and
`LieAlgebra.SecondHomology R L` (naturally in `L`), proves the Batten--Moneyhun--Stitzinger
dimension bound and abelian characterization over fields, and verifies concrete witnesses on the
Heisenberg Lie algebra and the two-dimensional abelian Lie algebra `Fin 2 → k`.

## Main declarations

* `LieAlgebra.ceAdAction`, `LieAlgebra.ceChainDiff`: adjoint Lie action and Chevalley--Eilenberg
  chain differential on exterior powers `⋀[R]^n L`.
* `LieAlgebra.ceChainComplex`, `LieAlgebra.ceChainComplexMap`, `LieAlgebra.homology`,
  `LieAlgebra.homologyMap`, `LieAlgebra.homologyEquiv`: the Chevalley--Eilenberg chain complex in
  `ModuleCat.{max uR uL} R`, its homology, and functoriality.
* `LieAlgebra.homologyZeroEquiv`, `LieAlgebra.homologyZeroEquivScalar`,
  `LieAlgebra.homologyOneEquivAbelianization`, `LieAlgebra.homologyTwoEquivSecondHomology`:
  low-degree homology identifications in degrees `0`, `1`, and `2`.
* `LieAlgebra.jacobiRelator_map`, `LieAlgebra.map_jacobiSubmodule_le`,
  `LieAlgebra.garlandCoverMap`, `LieAlgebra.secondHomologyMap`, `LieAlgebra.secondHomologyCongr`,
  `LieAlgebra.homologyTwoEquivSecondHomology_naturality`: functoriality on `GarlandCover` and
  `SecondHomology`, compatible with `homologyTwoEquivSecondHomology`.
* `LieAlgebra.secondHomologyEquivExteriorSquareOfIsLieAbelian`,
  `LieAlgebra.finrank_secondHomology_add_derivedSeries_eq`,
  `LieAlgebra.finrank_secondHomology_add_derivedSeries_add_jacobi_eq`,
  `LieAlgebra.finrank_secondHomology_add_derivedSeries_le`,
  `LieAlgebra.finrank_secondHomology_le`,
  `LieAlgebra.finrank_secondHomology_eq_iff_isLieAbelian`: abelian characterization and the
  Batten--Moneyhun--Stitzinger upper bound.
* `LieAlgebra.finrank_secondHomology_fin_two`, `LieAlgebra.jacobiSubmodule_heisenberg_eq_bot`,
  `LieAlgebra.finrank_secondHomology_heisenberg`: concrete dimension and relator witnesses.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL uL' uL''

open CategoryTheory TensorProduct

namespace LieAlgebra

section Differential

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The infinitesimal adjoint action of `x : L` on `⋀[R]^n L`, induced by
`LieAlgebra.ad R L x`. -/
noncomputable def ceAdAction (n : ℕ) (x : L) : ⋀[R]^n L →ₗ[R] ⋀[R]^n L :=
  exteriorPower.lieMap n (LieAlgebra.ad R L x)

/-- Explicit `exteriorPower.lieMap` definition of `LieAlgebra.ceAdAction`. -/
theorem ceAdAction_def (n : ℕ) (x : L) :
    ceAdAction R L n x = exteriorPower.lieMap n (LieAlgebra.ad R L x) := by rfl

variable {R L}

/-- In degree zero, the adjoint action `ceAdAction R L 0 x` vanishes identically. -/
@[simp]
theorem ceAdAction_zero (x : L) : ceAdAction R L 0 x = 0 :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
    simp [ceAdAction_def]

/-- Evaluation of `ceAdAction` on a decomposable wedge product `ιMulti R n v`. -/
@[simp, grind =]
theorem ceAdAction_ιMulti (n : ℕ) (x : L) (v : Fin n → L) :
    ceAdAction R L n x (exteriorPower.ιMulti R n v) =
      ∑ i : Fin n, exteriorPower.ιMulti R n (Function.update v i ⁅x, v i⁆) := by
  rw [ceAdAction_def, exteriorPower.lieMap_apply_ιMulti]
  simp only [LieAlgebra.ad_apply]

/-- Leibniz rule for `ceAdAction` with respect to `TauCeti.ExteriorAlgebra.wedgeLeft`:
`ad_x (y ∧ w) = ⁅x, y⁆ ∧ w + y ∧ ad_x w`. -/
theorem ceAdAction_wedgeLeft (n : ℕ) (x y : L) (w : ⋀[R]^n L) :
    ceAdAction R L (n + 1) x (TauCeti.ExteriorAlgebra.wedgeLeft y n w) =
      TauCeti.ExteriorAlgebra.wedgeLeft ⁅x, y⁆ n w +
        TauCeti.ExteriorAlgebra.wedgeLeft y n (ceAdAction R L n x w) := by
  have key :
      (ceAdAction R L (n + 1) x).comp (TauCeti.ExteriorAlgebra.wedgeLeft y n) =
        TauCeti.ExteriorAlgebra.wedgeLeft ⁅x, y⁆ n +
          (TauCeti.ExteriorAlgebra.wedgeLeft y n).comp (ceAdAction R L n x) := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ceAdAction_ιMulti, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update, map_sum]
  exact LinearMap.congr_fun key w

/-- `ceAdAction` is a Lie algebra representation on `⋀[R]^n L`. -/
theorem ceAdAction_lie (n : ℕ) (x y : L) (w : ⋀[R]^n L) :
    ceAdAction R L n ⁅x, y⁆ w =
      ceAdAction R L n x (ceAdAction R L n y w) - ceAdAction R L n y (ceAdAction R L n x w) := by
  have h := DFunLike.congr_fun
    (LieHom.map_lie ((exteriorPower.lieMap n).comp (LieAlgebra.ad R L)) x y) w
  change ceAdAction R L n ⁅x, y⁆ w =
    (ceAdAction R L n x * ceAdAction R L n y - ceAdAction R L n y * ceAdAction R L n x) w at h
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp] using h

private theorem wedgeLeft_zero_left (n : ℕ) (w : ⋀[R]^n L) :
    TauCeti.ExteriorAlgebra.wedgeLeft (0 : L) n w = 0 := by
  apply Subtype.ext
  simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_zero, zero_mul,
    ZeroMemClass.coe_zero]

private theorem wedgeLeft_wedgeLeft (n : ℕ) (x : L) (w : ⋀[R]^n L) :
    TauCeti.ExteriorAlgebra.wedgeLeft x (n + 1)
      (TauCeti.ExteriorAlgebra.wedgeLeft x n w) = 0 := by
  apply Subtype.ext
  simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ZeroMemClass.coe_zero, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul]

private noncomputable def ceChainDiffFamily (n : ℕ) (d : ⋀[R]^(n + 1) L →ₗ[R] ⋀[R]^n L) :
    L →ₗ[R] (L [⋀^Fin (n + 1)]→ₗ[R] ⋀[R]^(n + 1) L) where
  toFun x :=
    (ceAdAction R L (n + 1) x - (TauCeti.ExteriorAlgebra.wedgeLeft x n).comp d).compAlternatingMap
      (exteriorPower.ιMulti R (n + 1))
  map_add' x y := AlternatingMap.ext fun v ↦ by
    have hact : ceAdAction R L (n + 1) (x + y) (exteriorPower.ιMulti R (n + 1) v) =
        ceAdAction R L (n + 1) x (exteriorPower.ιMulti R (n + 1) v) +
          ceAdAction R L (n + 1) y (exteriorPower.ιMulti R (n + 1) v) := by
      simp only [ceAdAction_def, map_add, LinearMap.add_apply]
    have hwedge :
        TauCeti.ExteriorAlgebra.wedgeLeft (x + y) n (d (exteriorPower.ιMulti R (n + 1) v)) =
          TauCeti.ExteriorAlgebra.wedgeLeft x n (d (exteriorPower.ιMulti R (n + 1) v)) +
            TauCeti.ExteriorAlgebra.wedgeLeft y n (d (exteriorPower.ιMulti R (n + 1) v)) :=
      Subtype.ext <| by
        simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_add, add_mul,
          Submodule.coe_add]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      add_apply, hact, hwedge]
    abel
  map_smul' r x := AlternatingMap.ext fun v ↦ by
    have hact : ceAdAction R L (n + 1) (r • x) (exteriorPower.ιMulti R (n + 1) v) =
        r • ceAdAction R L (n + 1) x (exteriorPower.ιMulti R (n + 1) v) := by
      simp only [ceAdAction_def, map_smul, LinearMap.smul_apply]
    have hwedge :
        TauCeti.ExteriorAlgebra.wedgeLeft (r • x) n (d (exteriorPower.ιMulti R (n + 1) v)) =
          r • TauCeti.ExteriorAlgebra.wedgeLeft x n (d (exteriorPower.ιMulti R (n + 1) v)) :=
      Subtype.ext <| by
        simp only [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_smul, smul_mul_assoc,
          SetLike.val_smul]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      RingHom.id_apply, smul_apply, hact, hwedge, smul_sub]

private theorem ceChainDiffFamily_apply (n : ℕ) (d : ⋀[R]^(n + 1) L →ₗ[R] ⋀[R]^n L)
    (x : L) (v : Fin (n + 1) → L) :
    ceChainDiffFamily n d x v =
      ceAdAction R L (n + 1) x (exteriorPower.ιMulti R (n + 1) v) -
        TauCeti.ExteriorAlgebra.wedgeLeft x n (d (exteriorPower.ιMulti R (n + 1) v)) := rfl

private noncomputable def ceChainDiffAux : (n : ℕ) →
    Σ' (d : ⋀[R]^(n + 1) L →ₗ[R] ⋀[R]^n L),
      ∀ (x : L) (w : ⋀[R]^n L),
        TauCeti.ExteriorAlgebra.wedgeLeft x n (d (TauCeti.ExteriorAlgebra.wedgeLeft x n w)) =
          ceAdAction R L (n + 1) x (TauCeti.ExteriorAlgebra.wedgeLeft x n w)
  | 0 => ⟨0, fun x w ↦ by simp [ceAdAction_wedgeLeft, wedgeLeft_zero_left]⟩
  | n + 1 =>
    let ⟨d_n, hd_n⟩ := ceChainDiffAux n
    let g := ceChainDiffFamily n d_n
    have hg : ∀ x : L, (g x).curryLeft x = 0 := fun x ↦ by
      ext u
      simp only [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, g, ceChainDiffFamily_apply,
        zero_apply]
      rw [← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, hd_n x (exteriorPower.ιMulti R n u),
        sub_self]
    let d_succ : ⋀[R]^(n + 2) L →ₗ[R] ⋀[R]^(n + 1) L :=
      exteriorPower.alternatingMapLinearEquiv (AlternatingMap.uncurryLeft g hg)
    ⟨d_succ, fun x w ↦ by
      have hlin : d_succ.comp (TauCeti.ExteriorAlgebra.wedgeLeft x (n + 1)) =
          ceAdAction R L (n + 1) x - (TauCeti.ExteriorAlgebra.wedgeLeft x n).comp d_n := by
        refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, d_succ,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.uncurryLeft_apply,
          Fin.cons_zero, Fin.tail_cons, g, ceChainDiffFamily_apply]
      have hform := LinearMap.congr_fun hlin w
      simp only [LinearMap.comp_apply, LinearMap.sub_apply] at hform
      rw [hform, map_sub, wedgeLeft_wedgeLeft, sub_zero, ceAdAction_wedgeLeft, lie_self,
        wedgeLeft_zero_left, zero_add]⟩

variable (R L)

/-- The Chevalley--Eilenberg chain differential `∂ₙ : ⋀[R]^(n + 1) L →ₗ[R] ⋀[R]^n L`.
In degree `0` it is `0`; in degree `n + 1` it satisfies
`∂_{n+1} (x ∧ w) = ad_x w - x ∧ ∂_n w`. -/
noncomputable def ceChainDiff (n : ℕ) : ⋀[R]^(n + 1) L →ₗ[R] ⋀[R]^n L :=
  (ceChainDiffAux (R := R) (L := L) n).1

variable {R L}

/-- In degree zero, the Chevalley--Eilenberg chain differential vanishes identically. -/
@[simp]
theorem ceChainDiff_zero : ceChainDiff R L 0 = 0 := by rw [ceChainDiff, ceChainDiffAux]

/-- Cartan-type recursive formula for `ceChainDiff`:
`ceChainDiff (n + 1) (x ∧ w) = ceAdAction (n + 1) x w - x ∧ ceChainDiff n w`. -/
theorem ceChainDiff_succ_wedgeLeft (n : ℕ) (x : L) (w : ⋀[R]^(n + 1) L) :
    ceChainDiff R L (n + 1) (TauCeti.ExteriorAlgebra.wedgeLeft x (n + 1) w) =
      ceAdAction R L (n + 1) x w -
        TauCeti.ExteriorAlgebra.wedgeLeft x n (ceChainDiff R L n w) := by
  have hlin : (ceChainDiff R L (n + 1)).comp (TauCeti.ExteriorAlgebra.wedgeLeft x (n + 1)) =
      ceAdAction R L (n + 1) x -
        (TauCeti.ExteriorAlgebra.wedgeLeft x n).comp (ceChainDiff R L n) := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
    change (ceChainDiffAux (R := R) (L := L) (n + 1)).1
        (exteriorPower.ιMulti R (n + 2) (Fin.cons x v)) = _
    simp [ceChainDiffAux, ceChainDiffFamily_apply, ceChainDiff]
  exact LinearMap.congr_fun hlin w

/-- Recursive formula for `ceChainDiff` on a decomposable `(n + 2)`-wedge `ιMulti R (n + 2) v`. -/
theorem ceChainDiff_succ_ιMulti (n : ℕ) (v : Fin (n + 2) → L) :
    ceChainDiff R L (n + 1) (exteriorPower.ιMulti R (n + 2) v) =
      ceAdAction R L (n + 1) (v 0) (exteriorPower.ιMulti R (n + 1) (Fin.tail v)) -
        TauCeti.ExteriorAlgebra.wedgeLeft (v 0) n
          (ceChainDiff R L n (exteriorPower.ιMulti R (n + 1) (Fin.tail v))) := by
  have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  conv_lhs => rw [hv, ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
  exact ceChainDiff_succ_wedgeLeft n (v 0) (exteriorPower.ιMulti R (n + 1) (Fin.tail v))

/-- In degree one, `ceChainDiff R L 1` sends `x ∧ y` to `⁅x, y⁆` in `⋀[R]^1 L`. -/
@[simp, grind =]
theorem ceChainDiff_one_ιMulti (v : Fin 2 → L) :
    ceChainDiff R L 1 (exteriorPower.ιMulti R 2 v) = exteriorPower.ιMulti R 1 ![⁅v 0, v 1⁆] := by
  rw [ceChainDiff_succ_ιMulti 0 v, ceChainDiff_zero, LinearMap.zero_apply, map_zero, sub_zero]
  have htail : Fin.tail v = ![v 1] := by ext i; fin_cases i; rfl
  rw [htail, ceAdAction_ιMulti, Fin.sum_univ_one]
  congr 1; ext i; fin_cases i; rfl

private theorem ιMulti_two_swap (x y : L) :
    exteriorPower.ιMulti R 2 ![y, x] = -exteriorPower.ιMulti R 2 ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

private theorem ιMulti_two_add_left {M : Type*} [AddCommGroup M] [Module R M] (a b c : M) :
    exteriorPower.ιMulti R 2 ![a + b, c] =
      exteriorPower.ιMulti R 2 ![a, c] + exteriorPower.ιMulti R 2 ![b, c] := by
  have hu0 : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by funext i; fin_cases i <;> rfl
  have hu1 : Function.update ![a, c] 0 a = ![a, c] := by funext i; fin_cases i <;> rfl
  have hu2 : Function.update ![a, c] 0 b = ![b, c] := by funext i; fin_cases i <;> rfl
  rw [hu0, AlternatingMap.map_update_add, hu1, hu2]

private theorem ιMulti_two_neg_left (a b : L) :
    exteriorPower.ιMulti R 2 ![-a, b] = -exteriorPower.ιMulti R 2 ![a, b] := by
  refine eq_neg_of_add_eq_zero_left ?_
  calc exteriorPower.ιMulti R 2 ![-a, b] + exteriorPower.ιMulti R 2 ![a, b]
      = exteriorPower.ιMulti R 2 ![-a + a, b] := (ιMulti_two_add_left (-a) a b).symm
    _ = exteriorPower.ιMulti R 2 ![0, b] := by rw [neg_add_cancel]
    _ = 0 := (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl

/-- In degree two, `ceChainDiff R L 2` sends `x ∧ y ∧ z` to `jacobiRelator R x y z`. -/
@[simp, grind =]
theorem ceChainDiff_two_ιMulti (v : Fin 3 → L) :
    ceChainDiff R L 2 (exteriorPower.ιMulti R 3 v) = jacobiRelator R (v 0) (v 1) (v 2) := by
  rw [ceChainDiff_succ_ιMulti 1 v]
  have htail : Fin.tail v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [htail, ceChainDiff_one_ιMulti, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ceAdAction_ιMulti,
    Fin.sum_univ_two]
  dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Function.update ![v 1, v 2] 0 ⁅v 0, v 1⁆ = ![⁅v 0, v 1⁆, v 2] from by
      ext i; fin_cases i <;> rfl,
    show Function.update ![v 1, v 2] 1 ⁅v 0, v 2⁆ = ![v 1, ⁅v 0, v 2⁆] from by
      ext i; fin_cases i <;> rfl,
    show Fin.cons (v 0) ![⁅v 1, v 2⁆] = ![v 0, ⁅v 1, v 2⁆] from by
      ext i; fin_cases i <;> rfl]
  have h1 : exteriorPower.ιMulti R 2 ![v 1, ⁅v 0, v 2⁆] =
      exteriorPower.ιMulti R 2 ![⁅v 2, v 0⁆, v 1] := by
    rw [← lie_skew (v 0) (v 2), ιMulti_two_swap (-⁅v 2, v 0⁆) (v 1), ιMulti_two_neg_left, neg_neg]
  have h2 : -exteriorPower.ιMulti R 2 ![v 0, ⁅v 1, v 2⁆] =
      exteriorPower.ιMulti R 2 ![⁅v 1, v 2⁆, v 0] := by
    rw [ιMulti_two_swap ⁅v 1, v 2⁆ (v 0), neg_neg]
  rw [h1, sub_eq_add_neg, h2, jacobiRelator_def]
  abel

/-- The Chevalley--Eilenberg chain differential is equivariant with respect to `ceAdAction`. -/
theorem ceAdAction_ceChainDiff (n : ℕ) (x : L) (w : ⋀[R]^(n + 1) L) :
    ceAdAction R L n x (ceChainDiff R L n w) =
      ceChainDiff R L n (ceAdAction R L (n + 1) x w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : (ceAdAction R L (n + 1) x).comp (ceChainDiff R L (n + 1)) =
        (ceChainDiff R L (n + 1)).comp (ceAdAction R L (n + 2) x) := by
      refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
      have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, hv,
        ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ceChainDiff_succ_wedgeLeft, map_sub,
        ceAdAction_wedgeLeft, ih, ceAdAction_wedgeLeft, map_add, ceChainDiff_succ_wedgeLeft,
        ceChainDiff_succ_wedgeLeft, ceAdAction_lie]
      abel
    exact LinearMap.congr_fun hlin w

/-- The Chevalley--Eilenberg chain differential squares to zero elementwise. -/
@[simp]
theorem ceChainDiff_ceChainDiff (n : ℕ) (w : ⋀[R]^(n + 2) L) :
    ceChainDiff R L n (ceChainDiff R L (n + 1) w) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : (ceChainDiff R L (n + 1)).comp (ceChainDiff R L (n + 2)) = 0 := by
      refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
      have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      rw [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, hv,
        ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, LinearMap.zero_compAlternatingMap, zero_apply,
        ceChainDiff_succ_wedgeLeft, map_sub, ← ceAdAction_ceChainDiff, ceChainDiff_succ_wedgeLeft,
        ih, map_zero, sub_zero, sub_self]
    exact LinearMap.congr_fun hlin w

/-- The Chevalley--Eilenberg chain differential squares to zero as a composite of linear maps. -/
theorem ceChainDiff_comp_ceChainDiff (n : ℕ) :
    (ceChainDiff R L n).comp (ceChainDiff R L (n + 1)) = 0 :=
  LinearMap.ext (ceChainDiff_ceChainDiff n)

section Functoriality

variable {L' : Type uL'} [LieRing L'] [LieAlgebra R L']

private theorem wedgeLeft_map (f : L →ₗ⁅R⁆ L') (n : ℕ) (x : L) (w : ⋀[R]^n L) :
    exteriorPower.map (n + 1) f.toLinearMap (TauCeti.ExteriorAlgebra.wedgeLeft x n w) =
      TauCeti.ExteriorAlgebra.wedgeLeft (f x) n (exteriorPower.map n f.toLinearMap w) := by
  have hlin : (exteriorPower.map (n + 1) f.toLinearMap).comp
      (TauCeti.ExteriorAlgebra.wedgeLeft x n) =
      (TauCeti.ExteriorAlgebra.wedgeLeft (f x) n).comp (exteriorPower.map n f.toLinearMap) := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, exteriorPower.map_apply_ιMulti, Fin.comp_cons]
    rfl
  exact LinearMap.congr_fun hlin w

private theorem ceAdAction_map (f : L →ₗ⁅R⁆ L') (n : ℕ) (x : L) (w : ⋀[R]^n L) :
    ceAdAction R L' n (f x) (exteriorPower.map n f.toLinearMap w) =
      exteriorPower.map n f.toLinearMap (ceAdAction R L n x w) := by
  have hlin : (ceAdAction R L' n (f x)).comp (exteriorPower.map n f.toLinearMap) =
      (exteriorPower.map n f.toLinearMap).comp (ceAdAction R L n x) := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, ceAdAction_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  exact LinearMap.congr_fun hlin w

/-- Functoriality of `ceChainDiff` along a Lie algebra homomorphism `f : L →ₗ⁅R⁆ L'`. -/
theorem ceChainDiff_map (f : L →ₗ⁅R⁆ L') (n : ℕ) (w : ⋀[R]^(n + 1) L) :
    ceChainDiff R L' n (exteriorPower.map (n + 1) f.toLinearMap w) =
      exteriorPower.map n f.toLinearMap (ceChainDiff R L n w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : (ceChainDiff R L' (n + 1)).comp (exteriorPower.map (n + 2) f.toLinearMap) =
        (exteriorPower.map (n + 1) f.toLinearMap).comp (ceChainDiff R L (n + 1)) := by
      refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
      have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, hv,
        ← TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, wedgeLeft_map, ceChainDiff_succ_wedgeLeft,
        ceChainDiff_succ_wedgeLeft, map_sub, ceAdAction_map, wedgeLeft_map, ih]
    exact LinearMap.congr_fun hlin w

/-- Composite-map form of `LieAlgebra.ceChainDiff_map`. -/
theorem ceChainDiff_comp_map (f : L →ₗ⁅R⁆ L') (n : ℕ) :
    (ceChainDiff R L' n).comp (exteriorPower.map (n + 1) f.toLinearMap) =
      (exteriorPower.map n f.toLinearMap).comp (ceChainDiff R L n) :=
  LinearMap.ext (ceChainDiff_map f n)

end Functoriality

end Differential

section ChainComplex

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The Chevalley--Eilenberg chain complex of `L` with trivial coefficients `R`, as an
`ℕ`-indexed chain complex in `ModuleCat.{max uR uL} R` with degree-`n` object `⋀[R]^n L`. -/
@[expose] noncomputable def ceChainComplex : ChainComplex (ModuleCat.{max uR uL} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (⋀[R]^n L))
    (fun n ↦ ModuleCat.ofHom (ceChainDiff R L n))
    fun n ↦ ModuleCat.hom_ext (ceChainDiff_comp_ceChainDiff n)

/-- The degree-`n` object of `ceChainComplex R L` is `ModuleCat.of R (⋀[R]^n L)`. -/
@[simp]
theorem ceChainComplex_X (n : ℕ) : (ceChainComplex R L).X n = ModuleCat.of R (⋀[R]^n L) := by rfl

/-- The differential `(n + 1) → n` of `ceChainComplex R L` is `ceChainDiff R L n`. -/
theorem ceChainComplex_d (n : ℕ) :
    (ceChainComplex R L).d (n + 1) n = ModuleCat.ofHom (ceChainDiff R L n) := by
  simp [ceChainComplex]

/-- The `n`-th Chevalley--Eilenberg Lie algebra homology `Hₙ(L; R)` with trivial coefficients,
defined as the homology of `ceChainComplex R L` in degree `n`. -/
noncomputable abbrev homology (n : ℕ) : ModuleCat.{max uR uL} R :=
  (ceChainComplex R L).homology n

variable {R L} {L' : Type uL} [LieRing L'] [LieAlgebra R L']
  {L'' : Type uL} [LieRing L''] [LieAlgebra R L'']

/-- Chain map `ceChainComplex R L ⟶ ceChainComplex R L'` induced by a Lie algebra homomorphism
`f : L →ₗ⁅R⁆ L'`. -/
noncomputable def ceChainComplexMap (f : L →ₗ⁅R⁆ L') :
    ceChainComplex R L ⟶ ceChainComplex R L' :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (exteriorPower.map n f.toLinearMap)) fun n ↦ by
    rw [ceChainComplex_d R L' n, ceChainComplex_d R L n]
    exact ModuleCat.hom_ext (ceChainDiff_comp_map f n)

/-- In degree `n`, `ceChainComplexMap f` is `exteriorPower.map n f.toLinearMap`. -/
@[simp]
theorem ceChainComplexMap_f (f : L →ₗ⁅R⁆ L') (n : ℕ) :
    (ceChainComplexMap f).f n = ModuleCat.ofHom (exteriorPower.map n f.toLinearMap) := by rfl

/-- Identity functoriality law for `ceChainComplexMap`. -/
@[simp]
theorem ceChainComplexMap_id :
    ceChainComplexMap (LieHom.id : L →ₗ⁅R⁆ L) = 𝟙 (ceChainComplex R L) := by
  ext n : 1
  rw [ceChainComplexMap_f, show (LieHom.id : L →ₗ⁅R⁆ L).toLinearMap = LinearMap.id from rfl,
    exteriorPower.map_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- Composition functoriality law for `ceChainComplexMap`. -/
@[reassoc]
theorem ceChainComplexMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    ceChainComplexMap (g.comp f) = ceChainComplexMap f ≫ ceChainComplexMap g := by
  ext n : 1
  rw [ceChainComplexMap_f, HomologicalComplex.comp_f, ceChainComplexMap_f, ceChainComplexMap_f,
    show (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap from rfl,
    exteriorPower.map_comp]
  exact ModuleCat.ofHom_comp _ _

/-- Isomorphism `ceChainComplex R L ≅ ceChainComplex R L'` induced by a Lie equivalence
`e : L ≃ₗ⁅R⁆ L'`. -/
noncomputable def ceChainComplexIso (e : L ≃ₗ⁅R⁆ L') :
    ceChainComplex R L ≅ ceChainComplex R L' where
  hom := ceChainComplexMap e.toLieHom
  inv := ceChainComplexMap e.symm.toLieHom
  hom_inv_id := by rw [← ceChainComplexMap_comp, ← ceChainComplexMap_id]; congr 1; ext x; simp
  inv_hom_id := by rw [← ceChainComplexMap_comp, ← ceChainComplexMap_id]; congr 1; ext x; simp

/-- Functorial induced map `homology R L n ⟶ homology R L' n` on Chevalley--Eilenberg homology. -/
noncomputable def homologyMap (f : L →ₗ⁅R⁆ L') (n : ℕ) : homology R L n ⟶ homology R L' n :=
  HomologicalComplex.homologyMap (ceChainComplexMap f) n

/-- Functorial `R`-linear equivalence `homology R L n ≃ₗ[R] homology R L' n` induced by a Lie
equivalence `e : L ≃ₗ⁅R⁆ L'`. -/
noncomputable def homologyEquiv (e : L ≃ₗ⁅R⁆ L') (n : ℕ) : homology R L n ≃ₗ[R] homology R L' n :=
  (HomologicalComplex.homologyMapIso (ceChainComplexIso e) n).toLinearEquiv

/-- Identity functoriality law for `LieAlgebra.homologyMap`. -/
@[simp]
theorem homologyMap_id (n : ℕ) :
    homologyMap (LieHom.id : L →ₗ⁅R⁆ L) n = 𝟙 (homology R L n) := by
  rw [homologyMap, ceChainComplexMap_id, HomologicalComplex.homologyMap_id]

/-- Composition functoriality law for `LieAlgebra.homologyMap`. -/
@[reassoc]
theorem homologyMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') (n : ℕ) :
    homologyMap (g.comp f) n = homologyMap f n ≫ homologyMap g n := by
  rw [homologyMap, ceChainComplexMap_comp, HomologicalComplex.homologyMap_comp, homologyMap,
    homologyMap]

end ChainComplex

section LowDegree

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

private noncomputable abbrev sc100Concrete : ShortComplex (ModuleCat.{max uR uL} R) :=
  ShortComplex.moduleCatMk (ceChainDiff R L 0) (0 : ⋀[R]^0 L →ₗ[R] ⋀[R]^0 L) (by simp)

private noncomputable def sc100Iso : (ceChainComplex R L).sc' 1 0 0 ≅ sc100Concrete R L :=
  ShortComplex.isoMk
    (eqToIso (rfl : (ceChainComplex R L).X 1 = ModuleCat.of R (⋀[R]^1 L)))
    (eqToIso (rfl : (ceChainComplex R L).X 0 = ModuleCat.of R (⋀[R]^0 L)))
    (eqToIso (rfl : (ceChainComplex R L).X 0 = ModuleCat.of R (⋀[R]^0 L)))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ceChainDiff R L 0 x = ((ceChainComplex R L).d 1 0).hom x
      rw [ceChainComplex_d R L 0]; rfl)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change (0 : ⋀[R]^0 L →ₗ[R] ⋀[R]^0 L) x = ((ceChainComplex R L).d 0 0).hom x
      rw [(ceChainComplex R L).shape 0 0 (by simp)]; rfl)

/-- Zeroth Chevalley--Eilenberg homology `H₀(L; R)` is canonically isomorphic to `⋀[R]^0 L`. -/
noncomputable def homologyZeroEquiv : homology R L 0 ≃ₗ[R] ⋀[R]^0 L :=
  ((ceChainComplex R L).isoHomologyι₀ ≪≫
    (ceChainComplex R L).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (sc100Iso R L) ≪≫
    (sc100Concrete R L).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEqBot _ (by
      change LinearMap.range (ceChainDiff R L 0) = ⊥
      rw [ceChainDiff_zero, LinearMap.range_zero]))

/-- Zeroth Chevalley--Eilenberg homology `H₀(L; R)` is canonically isomorphic to `R`. -/
noncomputable def homologyZeroEquivScalar : homology R L 0 ≃ₗ[R] R :=
  (homologyZeroEquiv R L).trans (exteriorPower.zeroEquiv R L)

private theorem oneEquiv_comp_ceChainDiff_one :
    (exteriorPower.oneEquiv R L).toLinearMap ∘ₗ ceChainDiff R L 1 = exteriorBracket R L :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by simp

private theorem range_exteriorBracket :
    LinearMap.range (exteriorBracket R L) = (derivedSeries R L 1).toSubmodule := by
  have hr : (GarlandCover.proj R L).range.toSubmodule = (derivedSeries R L 1).toSubmodule := by
    rw [GarlandCover.range_proj, LieIdeal.toLieSubalgebra_toSubmodule]
  rw [LieHom.range_toSubmodule, GarlandCover.toLinearMap_proj] at hr
  rw [← hr]
  have hcomp : (GarlandCover.projLinear R L).comp (GarlandCover.mkQ R L) = exteriorBracket R L :=
    LinearMap.ext (GarlandCover.projLinear_mkQ R L)
  rw [← hcomp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (GarlandCover.mkQ_surjective R L))]

private theorem ceChainComplex_d_one_zero : (ceChainComplex R L).d 1 0 = 0 := by
  rw [ceChainComplex_d R L 0, ceChainDiff_zero]; exact ModuleCat.ofHom_zero

private noncomputable abbrev scConcrete (n : ℕ) : ShortComplex (ModuleCat.{max uR uL} R) :=
  ShortComplex.moduleCatMk (ceChainDiff R L (n + 1)) (ceChainDiff R L n)
    (ceChainDiff_comp_ceChainDiff n)

private noncomputable def ceShortComplexIso (n : ℕ) :
    (ceChainComplex R L).sc' (n + 2) (n + 1) n ≅ scConcrete R L n :=
  ShortComplex.isoMk
    (eqToIso (rfl : (ceChainComplex R L).X (n + 2) = ModuleCat.of R (⋀[R]^(n + 2) L)))
    (eqToIso (rfl : (ceChainComplex R L).X (n + 1) = ModuleCat.of R (⋀[R]^(n + 1) L)))
    (eqToIso (rfl : (ceChainComplex R L).X n = ModuleCat.of R (⋀[R]^n L)))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ceChainDiff R L (n + 1) x = ((ceChainComplex R L).d (n + 2) (n + 1)).hom x
      rw [ceChainComplex_d R L (n + 1)]; rfl)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change ceChainDiff R L n x = ((ceChainComplex R L).d (n + 1) n).hom x
      rw [ceChainComplex_d R L n]; rfl)

/-- First Chevalley--Eilenberg homology `H₁(L; R)` is canonically `R`-linearly isomorphic to the
abelianization `Abelianization R L = L ⧸ derivedSeries R L 1`. -/
noncomputable def homologyOneEquivAbelianization : homology R L 1 ≃ₗ[R] Abelianization R L :=
  ((ceChainComplex R L).isoHomologyι 1 0 (by simp) (ceChainComplex_d_one_zero R L) ≪≫
    (ceChainComplex R L).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (ceShortComplexIso R L 0) ≪≫
    (scConcrete R L 0).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (exteriorPower.oneEquiv R L) (by
      change Submodule.map (exteriorPower.oneEquiv R L).toLinearMap
          (LinearMap.range (ceChainDiff R L 1)) = (derivedSeries R L 1).toSubmodule
      rw [← LinearMap.range_comp, oneEquiv_comp_ceChainDiff_one, range_exteriorBracket]))

private theorem ker_ceChainDiff_one :
    LinearMap.ker (ceChainDiff R L 1) = LinearMap.ker (exteriorBracket R L) := by
  rw [← oneEquiv_comp_ceChainDiff_one, LinearEquiv.ker_comp]

private theorem range_ceChainDiff_two :
    LinearMap.range (ceChainDiff R L 2) = jacobiSubmodule R L := by
  rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span R 3 L, Submodule.map_span,
    ← Set.range_comp, jacobiSubmodule_def]
  congr 1; ext u; constructor
  · rintro ⟨v, rfl⟩; exact ⟨v 0, v 1, v 2, (ceChainDiff_two_ιMulti v).symm⟩
  · rintro ⟨x, y, z, rfl⟩; exact ⟨![x, y, z], ceChainDiff_two_ιMulti ![x, y, z]⟩

private noncomputable abbrev sc321Concrete : ShortComplex (ModuleCat.{max uR uL} R) :=
  scConcrete R L 1

private noncomputable def sc321Iso : (ceChainComplex R L).sc' 3 2 1 ≅ sc321Concrete R L :=
  ceShortComplexIso R L 1

private noncomputable def cyclesTwoToSecondHomology :
    LinearMap.ker (sc321Concrete R L).g.hom →ₗ[R] SecondHomology R L where
  toFun w :=
    let x : ⋀[R]^2 L := w.val
    ⟨GarlandCover.mkQ R L x, by
      have hx : ceChainDiff R L 1 x = 0 := w.property
      have hxb : x ∈ LinearMap.ker (exteriorBracket R L) := by
        rw [← ker_ceChainDiff_one, LinearMap.mem_ker]; exact hx
      change GarlandCover.proj R L (GarlandCover.mkQ R L x) = 0
      rw [GarlandCover.proj_apply, GarlandCover.projLinear_mkQ]
      exact LinearMap.mem_ker.mp hxb⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private noncomputable def sc321ToSecondHomology :
    (sc321Concrete R L).moduleCatLeftHomologyData.H →ₗ[R] SecondHomology R L :=
  Submodule.liftQ _ (cyclesTwoToSecondHomology R L) <| by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change GarlandCover.mkQ R L (ceChainDiff R L 2 z) = 0
    exact LinearMap.mem_ker.mp ((GarlandCover.ker_mkQ R L).symm ▸
      (range_ceChainDiff_two R L ▸ LinearMap.mem_range_self _ z))

private theorem sc321ToSecondHomology_bijective :
    Function.Bijective (sc321ToSecondHomology R L) := by
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ ?_), fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    let w' : ⋀[R]^2 L := w
    have hq' : GarlandCover.mkQ R L w' = 0 := congrArg Subtype.val hq
    have hwJ : w' ∈ jacobiSubmodule R L := by
      rw [← GarlandCover.ker_mkQ, LinearMap.mem_ker]; exact hq'
    rw [← range_ceChainDiff_two] at hwJ
    obtain ⟨z, hz⟩ := hwJ
    exact (Submodule.mem_bot R).mpr
      ((Submodule.mkQ_apply _ _).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Subtype.ext hz⟩))
  · obtain ⟨w, rfl⟩ := GarlandCover.mkQ_surjective R L u
    have hw : (w : ⋀[R]^2 L) ∈ LinearMap.ker (sc321Concrete R L).g.hom := by
      change w ∈ LinearMap.ker (ceChainDiff R L 1)
      rw [ker_ceChainDiff_one, LinearMap.mem_ker, ← GarlandCover.projLinear_mkQ R L,
        ← GarlandCover.proj_apply]
      exact hu
    exact ⟨Submodule.Quotient.mk ⟨w, hw⟩, rfl⟩

/-- Second Chevalley--Eilenberg homology `H₂(L; R)` is canonically `R`-linearly isomorphic to
`SecondHomology R L = (GarlandCover.proj R L).ker`. -/
noncomputable def homologyTwoEquivSecondHomology : homology R L 2 ≃ₗ[R] SecondHomology R L :=
  ((ceChainComplex R L).homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (sc321Iso R L) ≪≫
    (sc321Concrete R L).moduleCatHomologyIso).toLinearEquiv.trans
    (LinearEquiv.ofBijective (sc321ToSecondHomology R L) (sc321ToSecondHomology_bijective R L))

variable {R L}

/-- Image of a homology class `(ceChainComplex R L).homologyπ 2 c` under
`homologyTwoEquivSecondHomology R L`. -/
@[simp]
theorem homologyTwoEquivSecondHomology_homologyπ (c : (ceChainComplex R L).cycles 2) :
    (homologyTwoEquivSecondHomology R L ((ceChainComplex R L).homologyπ 2 c) :
        GarlandCover R L) =
      GarlandCover.mkQ R L (((ceChainComplex R L).iCycles 2) c) := by
  let S := sc321Concrete R L
  let cyc := ((ceChainComplex R L).cyclesIsoSc' 3 2 1 (by simp) (by simp)).hom c
  have h1 : ((ceChainComplex R L).homologyIsoSc' 3 2 1 (by simp) (by simp)).hom
        ((ceChainComplex R L).homologyπ 2 c) =
      ((ceChainComplex R L).sc' 3 2 1).homologyπ cyc :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp
      ((ceChainComplex R L).π_homologyIsoSc'_hom 3 2 1 (by simp) (by simp)))
  have h2 : (ShortComplex.homologyMapIso (sc321Iso R L)).hom
        (((ceChainComplex R L).sc' 3 2 1).homologyπ cyc) =
      S.homologyπ (ShortComplex.cyclesMap (sc321Iso R L).hom cyc) :=
    congrArg (· cyc)
      (ModuleCat.hom_ext_iff.mp (ShortComplex.homologyπ_naturality (sc321Iso R L).hom))
  have h3 : S.moduleCatHomologyIso.hom
        (S.homologyπ (ShortComplex.cyclesMap (sc321Iso R L).hom cyc)) =
      S.moduleCatLeftHomologyData.π
        (S.moduleCatCyclesIso.hom (ShortComplex.cyclesMap (sc321Iso R L).hom cyc)) :=
    congrArg (· (ShortComplex.cyclesMap (sc321Iso R L).hom cyc))
      (ModuleCat.hom_ext_iff.mp S.π_moduleCatCyclesIso_hom)
  have h4 : (S.moduleCatCyclesIso.hom (ShortComplex.cyclesMap (sc321Iso R L).hom cyc)).val =
      (ceChainComplex R L).iCycles 2 c :=
    (congrArg (· (ShortComplex.cyclesMap (sc321Iso R L).hom cyc))
      (ModuleCat.hom_ext_iff.mp S.moduleCatCyclesIso_hom_i)).trans
      ((congrArg (· cyc) (ModuleCat.hom_ext_iff.mp
        (ShortComplex.cyclesMap_i (sc321Iso R L).hom))).trans
        (congrArg (· c) (ModuleCat.hom_ext_iff.mp
          ((ceChainComplex R L).cyclesIsoSc'_hom_iCycles 3 2 1 (by simp) (by simp)))))
  have h0 : homologyTwoEquivSecondHomology R L ((ceChainComplex R L).homologyπ 2 c) =
      sc321ToSecondHomology R L (S.moduleCatHomologyIso.hom
        ((ShortComplex.homologyMapIso (sc321Iso R L)).hom
          (((ceChainComplex R L).homologyIsoSc' 3 2 1 (by simp) (by simp)).hom
            ((ceChainComplex R L).homologyπ 2 c)))) := rfl
  rw [h0, h1, h2, h3]
  exact congrArg (GarlandCover.mkQ R L) h4

end LowDegree

section SecondHomologyFunctoriality

variable {R : Type uR} [CommRing R]

section ArbitraryUniverses

variable {L : Type uL} [LieRing L] [LieAlgebra R L]
  {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
  {L'' : Type uL''} [LieRing L''] [LieAlgebra R L'']

/-- Pushforward of a Jacobi relator along a Lie algebra homomorphism `f : L →ₗ⁅R⁆ L'`. -/
theorem jacobiRelator_map (f : L →ₗ⁅R⁆ L') (x y z : L) :
    exteriorPower.map 2 f.toLinearMap (jacobiRelator R x y z) =
      jacobiRelator R (f x) (f y) (f z) := by
  simp only [jacobiRelator_def, map_add, exteriorPower.map_apply_ιMulti]
  congr 2 <;> (congr 1; funext i; fin_cases i <;> simp)

/-- A Lie algebra homomorphism `f : L →ₗ⁅R⁆ L'` maps `jacobiSubmodule R L` into
`jacobiSubmodule R L'`. -/
theorem map_jacobiSubmodule_le (f : L →ₗ⁅R⁆ L') :
    Submodule.map (exteriorPower.map 2 f.toLinearMap) (jacobiSubmodule R L) ≤
      jacobiSubmodule R L' := by
  rw [Submodule.map_le_iff_le_comap, jacobiSubmodule_le_iff]
  intro x y z
  rw [Submodule.mem_comap, jacobiRelator_map, jacobiSubmodule_def]
  exact Submodule.subset_span ⟨f x, f y, f z, rfl⟩

private theorem jacobiSubmodule_map_le (f : L →ₗ⁅R⁆ L') :
    jacobiSubmodule R L ≤
      LinearMap.ker ((GarlandCover.mkQ R L').comp (exteriorPower.map 2 f.toLinearMap)) := by
  rw [jacobiSubmodule_le_iff]
  intro x y z
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  exact LinearMap.mem_ker.mp ((GarlandCover.ker_mkQ R L').symm ▸
    map_jacobiSubmodule_le f (Submodule.mem_map_of_mem
      (jacobiSubmodule_def R L ▸ Submodule.subset_span ⟨x, y, z, rfl⟩)))

private noncomputable def garlandCoverMapLin (f : L →ₗ⁅R⁆ L') :
    GarlandCover R L →ₗ[R] GarlandCover R L' :=
  GarlandCover.liftQ R L ((GarlandCover.mkQ R L').comp (exteriorPower.map 2 f.toLinearMap))
    (jacobiSubmodule_map_le f)

@[simp]
private theorem garlandCoverMapLin_mkQ (f : L →ₗ⁅R⁆ L') (w : ⋀[R]^2 L) :
    garlandCoverMapLin f (GarlandCover.mkQ R L w) =
      GarlandCover.mkQ R L' (exteriorPower.map 2 f.toLinearMap w) := by
  rw [garlandCoverMapLin, GarlandCover.liftQ_mkQ, LinearMap.comp_apply]

@[simp]
private theorem garlandCoverMapLin_pair (f : L →ₗ⁅R⁆ L') (v : Fin 2 → L) :
    garlandCoverMapLin f (GarlandCover.pair R L v) = GarlandCover.pair R L' (f ∘ v) := by
  rw [← GarlandCover.mkQ_ιMulti, garlandCoverMapLin_mkQ, exteriorPower.map_apply_ιMulti,
    GarlandCover.mkQ_ιMulti]; rfl

private theorem projLinear_garlandCoverMapLin (f : L →ₗ⁅R⁆ L') (u : GarlandCover R L) :
    GarlandCover.projLinear R L' (garlandCoverMapLin f u) =
      f (GarlandCover.projLinear R L u) := by
  change ((GarlandCover.projLinear R L').comp (garlandCoverMapLin f)) u =
    (f.toLinearMap.comp (GarlandCover.projLinear R L)) u
  refine LinearMap.congr_fun (GarlandCover.linearMap_ext fun x y ↦ ?_) u
  simp only [LinearMap.comp_apply, garlandCoverMapLin_pair, GarlandCover.projLinear_pair,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (f.map_lie x y).symm

/-- Functorial `R`-Lie algebra homomorphism `GarlandCover R L →ₗ⁅R⁆ GarlandCover R L'` induced by
`f : L →ₗ⁅R⁆ L'`. -/
noncomputable def garlandCoverMap (f : L →ₗ⁅R⁆ L') :
    GarlandCover R L →ₗ⁅R⁆ GarlandCover R L' where
  toLinearMap := garlandCoverMapLin f
  map_lie' {u w} := by
    change garlandCoverMapLin f ⁅u, w⁆ = ⁅garlandCoverMapLin f u, garlandCoverMapLin f w⁆
    rw [GarlandCover.bracket_def, GarlandCover.bracket_def, garlandCoverMapLin_pair]
    congr 1; funext i; fin_cases i
    · exact (projLinear_garlandCoverMapLin f u).symm
    · exact (projLinear_garlandCoverMapLin f w).symm

/-- `garlandCoverMap f` commutes with `GarlandCover.mkQ`. -/
@[simp, grind =]
theorem garlandCoverMap_mkQ (f : L →ₗ⁅R⁆ L') (w : ⋀[R]^2 L) :
    garlandCoverMap f (GarlandCover.mkQ R L w) =
      GarlandCover.mkQ R L' (exteriorPower.map 2 f.toLinearMap w) := garlandCoverMapLin_mkQ f w

/-- `garlandCoverMap f` maps `GarlandCover.pair R L v` to `GarlandCover.pair R L' (f ∘ v)`. -/
@[simp, grind =]
theorem garlandCoverMap_pair (f : L →ₗ⁅R⁆ L') (v : Fin 2 → L) :
    garlandCoverMap f (GarlandCover.pair R L v) = GarlandCover.pair R L' (f ∘ v) :=
  garlandCoverMapLin_pair f v

/-- `garlandCoverMap f` intertwines `GarlandCover.proj`. -/
@[simp, grind =]
theorem proj_garlandCoverMap (f : L →ₗ⁅R⁆ L') (u : GarlandCover R L) :
    GarlandCover.proj R L' (garlandCoverMap f u) = f (GarlandCover.proj R L u) := by
  rw [GarlandCover.proj_apply, GarlandCover.proj_apply]; exact projLinear_garlandCoverMapLin f u

/-- Identity functoriality law for `LieAlgebra.garlandCoverMap`. -/
@[simp]
theorem garlandCoverMap_id : garlandCoverMap (LieHom.id : L →ₗ⁅R⁆ L) = LieHom.id := by
  ext u; obtain ⟨w, rfl⟩ := GarlandCover.mkQ_surjective R L u
  rw [garlandCoverMap_mkQ, show (LieHom.id : L →ₗ⁅R⁆ L).toLinearMap = LinearMap.id from rfl,
    exteriorPower.map_id, LinearMap.id_apply, LieHom.id_apply]

/-- Composition functoriality law for `LieAlgebra.garlandCoverMap`. -/
theorem garlandCoverMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    garlandCoverMap (g.comp f) = (garlandCoverMap g).comp (garlandCoverMap f) := by
  ext u; obtain ⟨w, rfl⟩ := GarlandCover.mkQ_surjective R L u
  simp [garlandCoverMap_mkQ, exteriorPower.map_comp]

/-- Functorial `R`-linear map `SecondHomology R L →ₗ[R] SecondHomology R L'` induced by a Lie
homomorphism `f : L →ₗ⁅R⁆ L'`. -/
noncomputable def secondHomologyMap (f : L →ₗ⁅R⁆ L') :
    SecondHomology R L →ₗ[R] SecondHomology R L' :=
  (garlandCoverMap f).toLinearMap.restrict fun u hu ↦ by
    change GarlandCover.proj R L' (garlandCoverMap f u) = 0
    rw [proj_garlandCoverMap, LieHom.mem_ker.mp hu, map_zero]

/-- Coercion of `secondHomologyMap f z` to `GarlandCover R L'`. -/
@[simp, grind =]
theorem coe_secondHomologyMap (f : L →ₗ⁅R⁆ L') (z : SecondHomology R L) :
    (secondHomologyMap f z : GarlandCover R L') = garlandCoverMap f z.val := by
  rw [secondHomologyMap]; rfl

/-- Identity functoriality law for `LieAlgebra.secondHomologyMap`. -/
@[simp]
theorem secondHomologyMap_id : secondHomologyMap (LieHom.id : L →ₗ⁅R⁆ L) = LinearMap.id :=
  LinearMap.ext fun z ↦ Subtype.ext <| by simp

/-- Composition functoriality law for `LieAlgebra.secondHomologyMap`. -/
theorem secondHomologyMap_comp (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') :
    secondHomologyMap (g.comp f) = (secondHomologyMap g).comp (secondHomologyMap f) :=
  LinearMap.ext fun z ↦ Subtype.ext <| by simp [garlandCoverMap_comp]

/-- Functorial `R`-linear equivalence `SecondHomology R L ≃ₗ[R] SecondHomology R L'` induced by a
Lie equivalence `e : L ≃ₗ⁅R⁆ L'`. -/
noncomputable def secondHomologyCongr (e : L ≃ₗ⁅R⁆ L') :
    SecondHomology R L ≃ₗ[R] SecondHomology R L' :=
  LinearEquiv.ofLinearMap (secondHomologyMap e.toLieHom) (secondHomologyMap e.symm.toLieHom)
    (by have h : e.toLieHom.comp e.symm.toLieHom = LieHom.id := by ext x; simp
        rw [← secondHomologyMap_comp, h, secondHomologyMap_id])
    (by have h : e.symm.toLieHom.comp e.toLieHom = LieHom.id := by ext x; simp
        rw [← secondHomologyMap_comp, h, secondHomologyMap_id])

end ArbitraryUniverses

/-- Naturality of `homologyTwoEquivSecondHomology`: the identification `H₂(L; R) ≃ SecondHomology
R L` intertwines `homologyMap f 2` and `secondHomologyMap f`. -/
theorem homologyTwoEquivSecondHomology_naturality {L L' : Type uL} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') :
    (homologyTwoEquivSecondHomology R L').toLinearMap ∘ₗ (homologyMap f 2).hom =
      secondHomologyMap f ∘ₗ (homologyTwoEquivSecondHomology R L).toLinearMap := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨c, rfl⟩ := ((ModuleCat.epi_iff_surjective ((ceChainComplex R L).homologyπ 2)).mp
    inferInstance) z
  apply Subtype.ext
  have hnat := congrArg (· c) (ModuleCat.hom_ext_iff.mp
    ((ceChainComplex R L).homologyπ_naturality (ceChainComplexMap f) 2))
  have hcyc : ((ceChainComplex R L').iCycles 2)
        ((HomologicalComplex.cyclesMap (ceChainComplexMap f) 2) c) =
      exteriorPower.map 2 f.toLinearMap (((ceChainComplex R L).iCycles 2) c) :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp
      (HomologicalComplex.cyclesMap_i (ceChainComplexMap f) 2))
  have hmk : garlandCoverMap f (GarlandCover.mkQ R L (((ceChainComplex R L).iCycles 2) c)) =
      GarlandCover.mkQ R L'
        (exteriorPower.map 2 f.toLinearMap (((ceChainComplex R L).iCycles 2) c)) :=
    garlandCoverMap_mkQ f _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, homologyMap,
    ModuleCat.hom_comp] at hnat ⊢
  rw [hnat, homologyTwoEquivSecondHomology_homologyπ, coe_secondHomologyMap,
    homologyTwoEquivSecondHomology_homologyπ, hmk]
  exact congrArg (GarlandCover.mkQ R L') hcyc

end SecondHomologyFunctoriality

section AbelianAndBatten

section OverCommRing

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

private theorem jacobiSubmodule_eq_bot_of_abelian [IsLieAbelian L] :
    jacobiSubmodule R L = ⊥ := by
  rw [jacobiSubmodule_eq_bot_iff]
  intro x y z
  have hz : ∀ a : L, exteriorPower.ιMulti R 2 ![0, a] = 0 := fun a ↦
    (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl
  simp [jacobiRelator_def, trivial_lie_zero, hz]

/-- For an abelian `R`-Lie algebra `L`, second homology `SecondHomology R L` is canonically
`R`-linearly isomorphic to the exterior square `⋀[R]^2 L`. -/
noncomputable def secondHomologyEquivExteriorSquareOfIsLieAbelian [IsLieAbelian L] :
    SecondHomology R L ≃ₗ[R] ⋀[R]^2 L := by
  have hproj : GarlandCover.proj R L = 0 :=
    LieHom.ext fun u ↦ LinearMap.congr_fun
      (GarlandCover.linearMap_ext fun x y ↦ by simp [trivial_lie_zero]) u
  have htop : Function.Bijective (LieSubmodule.incl (SecondHomology R L)).toLinearMap :=
    ⟨Subtype.val_injective, fun u ↦ ⟨⟨u, by simp [LieHom.mem_ker, hproj]⟩, rfl⟩⟩
  have hmkQ : Function.Bijective (GarlandCover.mkQ R L) :=
    ⟨LinearMap.ker_eq_bot.mp (by rw [GarlandCover.ker_mkQ, jacobiSubmodule_eq_bot_of_abelian]),
      GarlandCover.mkQ_surjective R L⟩
  exact (LinearEquiv.ofBijective _ htop).trans (LinearEquiv.ofBijective _ hmkQ).symm

end OverCommRing

section OverField

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

private instance instFiniteDimensionalGarlandCover :
    FiniteDimensional k (GarlandCover k L) :=
  Module.Finite.of_surjective (GarlandCover.mkQ k L) (GarlandCover.mkQ_surjective k L)

/-- Rank-nullity identity for Garland's cover over a finite-dimensional field Lie algebra:
`finrank k (SecondHomology k L) + finrank k (derivedSeries k L 1) = finrank k (GarlandCover k L)`.
-/
theorem finrank_secondHomology_add_derivedSeries_eq :
    Module.finrank k (SecondHomology k L) + Module.finrank k (derivedSeries k L 1) =
      Module.finrank k (GarlandCover k L) := by
  have hker : LinearMap.ker (GarlandCover.projLinear k L) = (SecondHomology k L).toSubmodule := by
    rw [← GarlandCover.toLinearMap_proj]; rfl
  have hrange :
      LinearMap.range (GarlandCover.projLinear k L) = (derivedSeries k L 1).toSubmodule := by
    have hr := GarlandCover.range_proj k L
    rw [← LieSubalgebra.toSubmodule_inj, LieHom.range_toSubmodule,
      GarlandCover.toLinearMap_proj, LieIdeal.toLieSubalgebra_toSubmodule] at hr
    exact hr
  have hrn := LinearMap.finrank_range_add_finrank_ker (GarlandCover.projLinear k L)
  rw [hker, hrange, add_comm] at hrn; exact hrn

/-- Sharp dimension identity including the Jacobi relator submodule:
`dim H₂(L) + dim [L, L] + dim J(L) = dim L * (dim L - 1) / 2`. -/
theorem finrank_secondHomology_add_derivedSeries_add_jacobi_eq :
    Module.finrank k (SecondHomology k L) + Module.finrank k (derivedSeries k L 1) +
        Module.finrank k (jacobiSubmodule k L) =
      Module.finrank k L * (Module.finrank k L - 1) / 2 := by
  have hmkQ := LinearMap.finrank_range_add_finrank_ker (GarlandCover.mkQ k L)
  have hrange : LinearMap.range (GarlandCover.mkQ k L) = ⊤ :=
    LinearMap.range_eq_top.mpr (GarlandCover.mkQ_surjective k L)
  rw [hrange, finrank_top, GarlandCover.ker_mkQ, exteriorPower.finrank_eq,
    Nat.choose_two_right] at hmkQ
  rw [finrank_secondHomology_add_derivedSeries_eq, hmkQ]

/-- Batten--Moneyhun--Stitzinger bound with derived ideal:
`finrank k (SecondHomology k L) + finrank k (derivedSeries k L 1) ≤ dim L * (dim L - 1) / 2`. -/
theorem finrank_secondHomology_add_derivedSeries_le :
    Module.finrank k (SecondHomology k L) + Module.finrank k (derivedSeries k L 1) ≤
      Module.finrank k L * (Module.finrank k L - 1) / 2 := by
  rw [← finrank_secondHomology_add_derivedSeries_add_jacobi_eq k L]; exact Nat.le_add_right _ _

/-- **Batten--Moneyhun--Stitzinger upper bound**:
`finrank k (SecondHomology k L) ≤ finrank k L * (finrank k L - 1) / 2`. -/
theorem finrank_secondHomology_le :
    Module.finrank k (SecondHomology k L) ≤ Module.finrank k L * (Module.finrank k L - 1) / 2 :=
  le_trans (Nat.le_add_right _ _) (finrank_secondHomology_add_derivedSeries_le k L)

/-- **Batten--Moneyhun--Stitzinger Lemma 3**: a finite-dimensional Lie algebra `L` over a field
`k` achieves equality `finrank k (SecondHomology k L) = finrank k L * (finrank k L - 1) / 2` if
and only if `L` is abelian. -/
theorem finrank_secondHomology_eq_iff_isLieAbelian :
    Module.finrank k (SecondHomology k L) = Module.finrank k L * (Module.finrank k L - 1) / 2 ↔
      IsLieAbelian L := by
  constructor
  · intro heq
    have hsum := finrank_secondHomology_add_derivedSeries_add_jacobi_eq k L
    have hder0 : Module.finrank k (derivedSeries k L 1) = 0 := by omega
    have hbot : (derivedSeries k L 1).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hder0
    have hbot' : derivedSeries k L 1 = ⊥ := (LieSubmodule.toSubmodule_eq_bot _).mp hbot
    rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
      lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv] at hbot'
    exact hbot'
  · intro _
    rw [(secondHomologyEquivExteriorSquareOfIsLieAbelian k L).finrank_eq,
      exteriorPower.finrank_eq, Nat.choose_two_right]

end OverField

end AbelianAndBatten

section FinTwoWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any field `k`, the two-dimensional abelian Lie algebra `Fin 2 → k` satisfies
`Module.finrank k (SecondHomology k (Fin 2 → k)) = 1`. -/
theorem finrank_secondHomology_fin_two (k : Type uR) [Field k] :
    Module.finrank k (SecondHomology k (Fin 2 → k)) = 1 := by
  have : IsLieAbelian (Fin 2 → k) := Ring.instIsLieAbelian
  have h := (finrank_secondHomology_eq_iff_isLieAbelian k (Fin 2 → k)).mpr inferInstance
  rw [Module.finrank_fin_fun] at h; simpa using h

end FinTwoWitness

section HeisenbergWitness

private noncomputable def wedgeTwo (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ[R] L →ₗ[R] ⋀[R]^2 L :=
  (exteriorPower.ιMulti R 2).toMultilinearMap.toBilinMap

@[simp]
private theorem wedgeTwo_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (x y : L) :
    wedgeTwo R L x y = exteriorPower.ιMulti R 2 ![x, y] := MultilinearMap.toBilinMap_apply _ x y

private noncomputable def heisenbergJacobiTrilinear (R : Type uR) [CommRing R] :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R →ₗ[R]
      ⋀[R]^2 (TauCeti.heisenberg R) where
  toFun x := LinearMap.mk₂ R
    (fun y z ↦ wedgeTwo R _ ⁅x, y⁆ z + wedgeTwo R _ ⁅y, z⁆ x + wedgeTwo R _ ⁅z, x⁆ y)
    (fun _ _ _ ↦ by simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [lie_smul, smul_lie, map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [lie_smul, smul_lie, map_smul, LinearMap.smul_apply, smul_add])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply, add_lie, lie_add, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_lie, lie_smul, map_smul,
      RingHom.id_apply, smul_add]

private theorem heisenbergJacobiTrilinear_apply (R : Type uR) [CommRing R]
    (x y z : TauCeti.heisenberg R) :
    heisenbergJacobiTrilinear R x y z = jacobiRelator R x y z := by
  simp [heisenbergJacobiTrilinear, jacobiRelator_def]

private theorem jacobiRelator_heisenberg_self_left (R : Type uR) [CommRing R]
    (x z : TauCeti.heisenberg R) :
    jacobiRelator R x x z = 0 := by
  simp only [jacobiRelator_def, ← wedgeTwo_apply, lie_self, map_zero, LinearMap.zero_apply,
    zero_add]
  rw [← lie_skew z x, map_neg, LinearMap.neg_apply, add_neg_cancel]

private theorem jacobiRelator_heisenberg_cyclic (R : Type uR) [CommRing R]
    (x y z : TauCeti.heisenberg R) :
    jacobiRelator R x y z = jacobiRelator R y z x := by
  simp only [jacobiRelator_def]; abel

private theorem jacobiRelator_heisenberg_basis (R : Type uR) [CommRing R] (i j k : Fin 3) :
    jacobiRelator R (TauCeti.heisenbergBasis R i) (TauCeti.heisenbergBasis R j)
        (TauCeti.heisenbergBasis R k) = 0 := by
  have h012 : jacobiRelator R (TauCeti.heisenbergBasis R 0) (TauCeti.heisenbergBasis R 1)
      (TauCeti.heisenbergBasis R 2) = 0 := by
    simp only [TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
      TauCeti.heisenbergBasis_two, jacobiRelator_def, ← wedgeTwo_apply,
      TauCeti.lie_heisenbergX_heisenbergY, TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ,
      map_zero, LinearMap.zero_apply, add_zero]
    exact (exteriorPower.ιMulti R 2).isAlt_toBilinMap (TauCeti.heisenbergZ R)
  have h102 : jacobiRelator R (TauCeti.heisenbergBasis R 1) (TauCeti.heisenbergBasis R 0)
      (TauCeti.heisenbergBasis R 2) = 0 := by
    have h := jacobiRelator_heisenberg_self_left R
      (TauCeti.heisenbergBasis R 1 + TauCeti.heisenbergBasis R 0) (TauCeti.heisenbergBasis R 2)
    rw [← heisenbergJacobiTrilinear_apply] at h
    simp only [map_add, LinearMap.add_apply, heisenbergJacobiTrilinear_apply,
      jacobiRelator_heisenberg_self_left, zero_add, add_zero, h012] at h
    exact h
  by_cases hij : i = j
  · subst hij; exact jacobiRelator_heisenberg_self_left R _ _
  by_cases hjk : j = k
  · subst hjk
    rw [jacobiRelator_heisenberg_cyclic]
    exact jacobiRelator_heisenberg_self_left R _ _
  by_cases hik : i = k
  · subst hik; rw [jacobiRelator_heisenberg_cyclic, jacobiRelator_heisenberg_cyclic]
    exact jacobiRelator_heisenberg_self_left R _ _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik
    | exact h012 | exact h102
    | (rw [jacobiRelator_heisenberg_cyclic]; first | exact h012 | exact h102)
    | (rw [jacobiRelator_heisenberg_cyclic, jacobiRelator_heisenberg_cyclic]
       first | exact h012 | exact h102)

/-- Every Jacobi relator in the Heisenberg Lie algebra `TauCeti.heisenberg R` vanishes, so
`LieAlgebra.jacobiSubmodule R (TauCeti.heisenberg R) = ⊥` over any commutative ring `R`. -/
@[simp]
theorem jacobiSubmodule_heisenberg_eq_bot (R : Type uR) [CommRing R] :
    jacobiSubmodule R (TauCeti.heisenberg R) = ⊥ := by
  rw [jacobiSubmodule_eq_bot_iff]
  intro A B C
  have hzero : heisenbergJacobiTrilinear R = 0 :=
    (TauCeti.heisenbergBasis R).ext fun i ↦ (TauCeti.heisenbergBasis R).ext fun j ↦
      (TauCeti.heisenbergBasis R).ext fun k ↦ by
        simpa [heisenbergJacobiTrilinear_apply] using jacobiRelator_heisenberg_basis R i j k
  simpa [heisenbergJacobiTrilinear_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hzero A) B) C

/-- Over any field `k`, the second Lie algebra homology of the three-dimensional Heisenberg Lie
algebra `TauCeti.heisenberg k` has dimension `2`. -/
theorem finrank_secondHomology_heisenberg (k : Type uR) [Field k] :
    Module.finrank k (SecondHomology k (TauCeti.heisenberg k)) = 2 := by
  have hsum := finrank_secondHomology_add_derivedSeries_add_jacobi_eq k (TauCeti.heisenberg k)
  have hder : Module.finrank k (derivedSeries k (TauCeti.heisenberg k) 1) = 1 := by
    change Module.finrank k (derivedSeries k (TauCeti.heisenberg k) 1).toSubmodule = 1
    rw [TauCeti.derivedSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := k))]
  have hjac : Module.finrank k (jacobiSubmodule k (TauCeti.heisenberg k)) = 0 := by
    rw [jacobiSubmodule_heisenberg_eq_bot, finrank_bot]
  rw [hder, hjac, TauCeti.finrank_heisenberg] at hsum; omega

end HeisenbergWitness

end LieAlgebra
