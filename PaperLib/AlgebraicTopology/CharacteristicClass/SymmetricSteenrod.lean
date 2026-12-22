/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald
public import PaperLib.AlgebraicTopology.DyerLashof.KroneckerSteenrod
public import PaperLib.AlgebraicTopology.CharacteristicClass.StiefelWhitney
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

import PaperLib.AlgebraicTopology.SteenrodAlgebra.PolynomialHit
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Steenrod Algebra Action on Symmetric Functions, Wu's Formula, and the Thom Module

This module endows the ring of symmetric functions `TauCeti.SymmetricFunction (ZMod 2)` (modeling
$H^*(BO; \mathbb{F}_2) = \mathbb{F}_2[w_1, w_2, \dots]$) with the canonical Steenrod square
action `symmSteenrodSq` and `ModTwoSteenrodAlgebra`-module structure, proves Wu's unreduced
formula `IsWuStiefelWhitney` for the elementary symmetric sequence `w j = stableEsymm (ZMod 2) j`,
and constructs the twisted Thom $\mathcal{A}$-module `SymmetricThom`
($U \cdot \Lambda_{\mathbb{F}_2}$) along with its Steenrod-closed ideal quotients
`SymmetricThom ⧸ thomIdealSubmodule I`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AlgebraicTopology.stableSymmetricSq`, `AlgebraicTopology.symmSteenrodSq`,
  `AlgebraicTopology.symmModTwoSteenrodHom`: graded and total Steenrod square operations on
  `TauCeti.SymmetricFunction (ZMod 2)` and the induced `ModTwoSteenrodAlgebra` action.
- `AlgebraicTopology.instSteenrodSquaresStableSymmetric`,
  `AlgebraicTopology.instIsSteenrodAlgebraStableSymmetric`,
  `AlgebraicTopology.instIsWuStiefelWhitneyStableEsymm`: scoped Steenrod square algebra and
  Wu Stiefel--Whitney instances on `TauCeti.stableSymmetricSubmodule (ZMod 2)`.
- `AlgebraicTopology.SymmetricThom`, `AlgebraicTopology.thomClass`,
  `AlgebraicTopology.thomMul`, `AlgebraicTopology.thomSq`,
  `AlgebraicTopology.thomModTwoSteenrodHom`, `AlgebraicTopology.thomIdealSubmodule`: the
  twisted Thom $\mathcal{A}$-module $U \cdot \Lambda_{\mathbb{F}_2}$ and its Steenrod-closed
  ideal submodules $U \cdot I$.

## Main results

- `AlgebraicTopology.symmSteenrodSq_mul`,
  `AlgebraicTopology.satisfiesAdemRelations_symmSteenrodSq`: Cartan formula and mod-$2$ Adem
  relations on `TauCeti.SymmetricFunction (ZMod 2)`.
- `AlgebraicTopology.stableEsymmSq_eq_sum_wuSummand`,
  `AlgebraicTopology.symmSteenrodSq_stableEsymm`: Wu's unreduced formula on elementary symmetric
  functions `TauCeti.stableEsymm (ZMod 2)`.
- `AlgebraicTopology.mvSteenrodSq_mvFundamentalProd`, `AlgebraicTopology.specialization_thomSq`,
  `AlgebraicTopology.satisfiesAdemRelations_thomSq`, `AlgebraicTopology.thomSq_thomClass`,
  `AlgebraicTopology.thomSq_thomMul`: fundamental-product intertwining, Adem relations, and
  twisted Cartan formula on `SymmetricThom`.

## References

- W.-T. Wu, *Classes caractéristiques et $i$-carrés d'une variété*, C. R. Acad. Sci. Paris 230
  (1950), 508–511.
- W.-T. Wu, *On Pontryagin classes. II*, Sci. Sinica 4 (1955), 455–490.
- R. Thom, *Espaces fibrés en sphères et carrés de Steenrod*, Ann. Sci. École Norm. Sup. (3) 69
  (1952), 109–182, doi:10.24033/asens.998.
- J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. 38 (1952), no. 8, 720–726, doi:10.1073/pnas.38.8.720.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), ISBN 0-691-08122-0, doi:10.1515/9781400881826.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
  (1995), doi:10.1093/oso/9780198534891.001.0001.
* Donald M. Davis, W. Stephen Wilson, *The cohomology of the connective spectra for {K}-theory
  revisited*, arXiv:2401.06615 (2024) (source licensed under CC BY 4.0).

## Tags

Steenrod algebra, symmetric functions, Wu formula, Stiefel-Whitney classes, Thom module,
Adem relations
-/

public section

noncomputable section

namespace AlgebraicTopology

open MvPolynomial DirectSum

/-! ### Part 1: Steenrod Square Action on `TauCeti.SymmetricFunction (ZMod 2)` -/

/-- Graded Steenrod square `stableSymmetricSq a n` on `TauCeti.stableSymmetricSubmodule (ZMod 2)`.
-/
def stableSymmetricSq (a n : ℕ) :
    TauCeti.stableSymmetricSubmodule (ZMod 2) n →ₗ[ZMod 2]
      TauCeti.stableSymmetricSubmodule (ZMod 2) (n + a) where
  toFun f :=
    ⟨fun d ↦
        ⟨mvSteenrodSq a (TauCeti.stableSymmetricProj (ZMod 2) n d f :
            MvPolynomial (Fin d) (ZMod 2)),
          TauCeti.mem_symmetricHomogeneousSubmodule.mpr
            ⟨fun e ↦ by
              have hsym := (TauCeti.mem_symmetricHomogeneousSubmodule.mp
                (TauCeti.stableSymmetricProj (ZMod 2) n d f).property).1 e
              rw [← mvSteenrodSq_rename]
              exact congrArg (mvSteenrodSq a) hsym,
            (MvPolynomial.mem_homogeneousSubmodule (n + a) _).mp
              (mvSteenrodSq_mem_homogeneousSubmodule a
                ((MvPolynomial.mem_homogeneousSubmodule n _).mpr
                  (TauCeti.mem_symmetricHomogeneousSubmodule.mp
                    (TauCeti.stableSymmetricProj (ZMod 2) n d f).property).2))⟩⟩,
      TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦ by
        have hsnoc := TauCeti.aeval_snoc_zero_stableSymmetricProj (R := ZMod 2) (n := n) d f
        let g : Fin (d + 1) → MvPolynomial (Fin d) (ZMod 2) := Fin.snoc MvPolynomial.X 0
        have hgen : ∀ i : Fin (d + 1), (∃ j : Fin d, g i = MvPolynomial.X j) ∨ g i = 0 :=
          Fin.lastCases (Or.inr (Fin.snoc_last _ _)) fun j ↦
            Or.inl ⟨j, Fin.snoc_castSucc _ _ _⟩
        change MvPolynomial.aeval g
            (mvSteenrodSq a (TauCeti.stableSymmetricProj (ZMod 2) n (d + 1) f :
              MvPolynomial (Fin (d + 1)) (ZMod 2))) =
          mvSteenrodSq a (TauCeti.stableSymmetricProj (ZMod 2) n d f :
            MvPolynomial (Fin d) (ZMod 2))
        rw [← mvSteenrodSq_aeval_of_eq_X_or_zero _ hgen a, hsnoc]⟩
  map_add' f g := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    simp [TauCeti.stableSymmetricProj_apply]
  map_smul' c f := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    simp [TauCeti.stableSymmetricProj_apply]

/-- Projection to `d` variables commutes with `stableSymmetricSq`. -/
@[simp, grind =] theorem coe_stableSymmetricProj_stableSymmetricSq (a n d : ℕ)
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) :
    (TauCeti.stableSymmetricProj (ZMod 2) (n + a) d (stableSymmetricSq a n f) :
        MvPolynomial (Fin d) (ZMod 2)) =
      mvSteenrodSq a (TauCeti.stableSymmetricProj (ZMod 2) n d f :
        MvPolynomial (Fin d) (ZMod 2)) := by
  simp [TauCeti.stableSymmetricProj_apply, stableSymmetricSq]

/-- Total Steenrod square endomorphism $\mathrm{Sq}^a$ on `TauCeti.SymmetricFunction (ZMod 2)`. -/
def symmSteenrodSq (a : ℕ) : Module.End (ZMod 2) (TauCeti.SymmetricFunction (ZMod 2)) :=
  DirectSum.toModule (ZMod 2) ℕ (TauCeti.SymmetricFunction (ZMod 2)) fun n ↦
    (DirectSum.lof (ZMod 2) ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) m)
      (n + a)).comp (stableSymmetricSq a n)

/-- Evaluation of `symmSteenrodSq a` on a homogeneous generator `DirectSum.of _ n f`. -/
@[simp, grind =] theorem symmSteenrodSq_of (a n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) :
    symmSteenrodSq a (DirectSum.of _ n f) = DirectSum.of _ (n + a) (stableSymmetricSq a n f) := by
  rw [symmSteenrodSq, ← DirectSum.lof_eq_of (R := ZMod 2), DirectSum.toModule_lof]
  rfl

/-- Specialization to `Fin d` intertwines `symmSteenrodSq a` with `mvSteenrodSq a`. -/
@[simp, grind =] theorem specialization_symmSteenrodSq (d a : ℕ)
    (x : TauCeti.SymmetricFunction (ZMod 2)) :
    TauCeti.SymmetricFunction.specialization (ZMod 2) d (symmSteenrodSq a x) =
      mvSteenrodSq a (TauCeti.SymmetricFunction.specialization (ZMod 2) d x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    rw [symmSteenrodSq_of, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableSymmetricSq]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- $\mathrm{Sq}^0 = \mathrm{id}$ on `TauCeti.SymmetricFunction (ZMod 2)`. -/
@[simp, grind =] theorem symmSteenrodSq_zero_apply (x : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodSq 0 x = x :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_symmSteenrodSq, mvSteenrodSq_zero_apply]

/-- As an endomorphism, `symmSteenrodSq 0 = 1`. -/
theorem symmSteenrodSq_zero_eq_one : symmSteenrodSq 0 = 1 :=
  LinearMap.ext symmSteenrodSq_zero_apply

/-- Cartan formula on `TauCeti.SymmetricFunction (ZMod 2)`. -/
theorem symmSteenrodSq_mul (a : ℕ) (x y : TauCeti.SymmetricFunction (ZMod 2)) :
    symmSteenrodSq a (x * y) =
      ∑ i ∈ Finset.range (a + 1), symmSteenrodSq i x * symmSteenrodSq (a - i) y :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [specialization_symmSteenrodSq, map_mul, mvSteenrodSq_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, specialization_symmSteenrodSq, specialization_symmSteenrodSq]

/-- Adem relations for `symmSteenrodSq`. -/
theorem satisfiesAdemRelations_symmSteenrodSq : SatisfiesAdemRelations symmSteenrodSq := by
  refine ⟨symmSteenrodSq_zero_eq_one, fun a b ha hab ↦ LinearMap.ext fun x ↦ ?_⟩
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, specialization_symmSteenrodSq,
    specialization_symmSteenrodSq, mvSteenrodSq_adem ha hab]
  simp only [LinearMap.sum_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcast : ((ademCoeff a b c).val : Module.End (ZMod 2) (TauCeti.SymmetricFunction (ZMod 2))) =
      algebraMap (ZMod 2) _ (ademCoeff a b c) := by
    rw [← map_natCast (algebraMap (ZMod 2) _), ZMod.natCast_zmod_val]
  rw [hcast, Module.algebraMap_end_apply, map_smul, specialization_symmSteenrodSq,
    specialization_symmSteenrodSq]

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra representation of `ModTwoSteenrodAlgebra` on
`TauCeti.SymmetricFunction (ZMod 2)`. -/
def symmModTwoSteenrodHom :
    ModTwoSteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (TauCeti.SymmetricFunction (ZMod 2)) :=
  modTwoSteenrodLift symmSteenrodSq satisfiesAdemRelations_symmSteenrodSq

/-- Evaluation of `symmModTwoSteenrodHom` on `steenrodSqGen r`. -/
@[simp, grind =] theorem symmModTwoSteenrodHom_steenrodSqGen (r : ℕ) :
    symmModTwoSteenrodHom (steenrodSqGen r) = symmSteenrodSq r :=
  modTwoSteenrodLift_steenrodSqGen _ _ r

/-- Scoped `SteenrodSquares` instance on `TauCeti.stableSymmetricSubmodule (ZMod 2)`. -/
scoped instance instSteenrodSquaresStableSymmetric :
    SteenrodSquares (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) where
  sq a n := (stableSymmetricSq a n).toAddMonoidHom

private lemma coe_proj_eq_rec {m n d : ℕ} (h : m = n)
    (x : TauCeti.stableSymmetricSubmodule (ZMod 2) m) :
    (TauCeti.stableSymmetricProj (ZMod 2) n d (h ▸ x) : MvPolynomial (Fin d) (ZMod 2)) =
      TauCeti.stableSymmetricProj (ZMod 2) m d x := by
  cases h; rfl

section
open scoped AlgebraicTopology

/-- Scoped `IsSteenrodAlgebra` instance on `TauCeti.stableSymmetricSubmodule (ZMod 2)`. -/
scoped instance instIsSteenrodAlgebraStableSymmetric :
    IsSteenrodAlgebra (fun n ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) n) where
  sq_zero n f := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    have h0 := coe_stableSymmetricProj_stableSymmetricSq 0 n d f
    dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric]
    change (TauCeti.stableSymmetricProj (ZMod 2) (n + 0) d (stableSymmetricSq 0 n f) :
        MvPolynomial (Fin d) (ZMod 2)) =
      TauCeti.stableSymmetricProj (ZMod 2) n d f
    rw [h0, mvSteenrodSq_zero_apply]
  sq_self p f := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric]
    have hp := (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj (ZMod 2) p d f).property).2
    rw [coe_stableSymmetricProj_stableSymmetricSq,
      mvSteenrodSq_self_eq_sq ((MvPolynomial.mem_homogeneousSubmodule p _).mpr hp), pow_two,
      TauCeti.gMul_mul_stableSymmetricSubmodule, TauCeti.coe_stableSymmetricProj_stableSymmetricMul]
  sq_of_gt {p i} f h := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric]
    have hp := (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj (ZMod 2) p d f).property).2
    rw [coe_stableSymmetricProj_stableSymmetricSq,
      mvSteenrodSq_eq_zero_of_lt ((MvPolynomial.mem_homogeneousSubmodule p _).mpr hp) h,
      map_zero, Submodule.coe_zero]
  sq_mul p q k f g := TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric]
    rw [coe_stableSymmetricProj_stableSymmetricSq, TauCeti.gMul_mul_stableSymmetricSubmodule,
      TauCeti.coe_stableSymmetricProj_stableSymmetricMul, mvSteenrodSq_mul, map_sum,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [SteenrodSquares.cartanTerm_of_le (A := fun m ↦ TauCeti.stableSymmetricSubmodule (ZMod 2) m)
        p q k i f g hik, coe_proj_eq_rec, TauCeti.gMul_mul_stableSymmetricSubmodule,
      TauCeti.coe_stableSymmetricProj_stableSymmetricMul]
    dsimp [SteenrodSquares.sq, instSteenrodSquaresStableSymmetric]
    rw [coe_stableSymmetricProj_stableSymmetricSq, coe_stableSymmetricProj_stableSymmetricSq]

/-- Unstability vanishing for `stableSymmetricSq`: `stableSymmetricSq a n f = 0` for `n < a`. -/
theorem stableSymmetricSq_eq_zero_of_lt {n a : ℕ}
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) (h : n < a) :
    stableSymmetricSq a n f = 0 :=
  instIsSteenrodAlgebraStableSymmetric.sq_of_gt f h

/-- Self-square on `stableSymmetricSq`: `stableSymmetricSq n n f` equals `f * f`. -/
theorem stableSymmetricSq_self (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) :
    stableSymmetricSq n n f = TauCeti.stableSymmetricMul (ZMod 2) n n f f :=
  (instIsSteenrodAlgebraStableSymmetric.sq_self n f).trans
    (TauCeti.gMul_mul_stableSymmetricSubmodule f f)

/-- Unstability vanishing on `TauCeti.SymmetricFunction (ZMod 2)` for homogeneous elements. -/
theorem symmSteenrodSq_of_gt {n a : ℕ}
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) (h : n < a) :
    symmSteenrodSq a (DirectSum.of _ n f) = 0 := by
  rw [symmSteenrodSq_of, stableSymmetricSq_eq_zero_of_lt f h, map_zero]

/-- Self-square on `TauCeti.SymmetricFunction (ZMod 2)` for homogeneous elements. -/
theorem symmSteenrodSq_self (n : ℕ)
    (f : TauCeti.stableSymmetricSubmodule (ZMod 2) n) :
    symmSteenrodSq n (DirectSum.of _ n f) = DirectSum.of _ n f * DirectSum.of _ n f := by
  rw [symmSteenrodSq_of, stableSymmetricSq_self, ← TauCeti.gMul_mul_stableSymmetricSubmodule,
    DirectSum.of_mul_of]

end

/-! ### Part 2: Wu's Formula for `TauCeti.stableEsymm (ZMod 2)` -/

private lemma esymm_fin_zero (r : ℕ) :
    MvPolynomial.esymm (Fin 0) (ZMod 2) r = if r = 0 then 1 else 0 := by
  rcases r with _ | r
  · simp [MvPolynomial.esymm]
  · have hempty : Finset.powersetCard (r + 1) (∅ : Finset (Fin 0)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
        omega
    simp [MvPolynomial.esymm, hempty]

private lemma esymm_fin_succ (d r : ℕ) :
    MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (r + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin d) (ZMod 2) (r + 1)) +
        MvPolynomial.X (Fin.last d) *
          MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin d) (ZMod 2) r) := by
  let s : Multiset (MvPolynomial (Fin (d + 1)) (ZMod 2)) :=
    (Finset.univ : Finset (Fin d)).val.map fun i ↦ MvPolynomial.X i.castSucc
  have hmap : (Finset.univ : Finset (Fin (d + 1))).val.map MvPolynomial.X =
      MvPolynomial.X (Fin.last d) ::ₘ s := by
    rw [Fin.univ_castSuccEmb d, Finset.cons_val, Finset.map_val, Multiset.map_cons,
      Multiset.map_map]
    rfl
  have hren : (MvPolynomial.rename (Fin.castSucc : Fin d → Fin (d + 1)) :
      MvPolynomial (Fin d) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin (d + 1)) (ZMod 2)) =
      MvPolynomial.aeval fun i ↦ MvPolynomial.X i.castSucc :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  rw [MvPolynomial.esymm_eq_multiset_esymm, hmap, Multiset.esymm_cons, hren,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm]

private lemma wuBinom_pascal {j k t : ℕ} (hkj : k < j) (ht1 : 1 ≤ t) :
    wuBinom j k t + wuBinom j k (t - 1) = wuBinom (j - 1) k t := by
  have htp : 0 < t := ht1
  rw [wuBinom_of_pos j k htp, wuBinom_of_pos (j - 1) k htp]
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · rw [wuBinom_zero]
    have hpas := Nat.choose_succ_left (j - k - 1) 1 Nat.one_pos
    have hjk : 1 ≤ j - k := by omega
    rw [show j - k - 1 + 1 = j - k by omega] at hpas
    have hmod := congrArg (Nat.cast (R := ZMod 2)) hpas
    rw [Nat.cast_add, Nat.choose_zero_right, Nat.cast_one] at hmod
    have hsub1 : j - k + (1 - 1) = j - k := by omega
    have hsub2 : j - 1 - k + (1 - 1) = j - k - 1 := by omega
    rw [hsub1, hsub2, hmod]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    calc
      (1 : ZMod 2) + ((j - k - 1).choose 1 : ZMod 2) + 1
        = ((j - k - 1).choose 1 : ZMod 2) + ((1 : ZMod 2) + 1) := by ring
      _ = ((j - k - 1).choose 1 : ZMod 2) := by rw [h2, add_zero]
  · have htpred : 0 < t - 1 := by omega
    rw [wuBinom_of_pos j k htpred]
    have hpas := Nat.choose_succ_left (j - k + t - 2) t htp
    rw [show j - k + t - 2 + 1 = j - k + (t - 1) by omega,
      show j - k + t - 2 = j - 1 - k + (t - 1) by omega] at hpas
    have hmod := congrArg (Nat.cast (R := ZMod 2)) hpas
    rw [Nat.cast_add] at hmod
    rw [show j - k + (t - 1 - 1) = j - 1 - k + (t - 1) by omega, hmod]
    have hsum : ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) +
        ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) = 0 := by
      have h2 : ((2 : ℕ) : ZMod 2) • ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) = 0 := by
        rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
      rwa [Nat.cast_smul_eq_nsmul (ZMod 2), two_nsmul] at h2
    calc
      ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) +
          ((j - 1 - k + (t - 1)).choose t : ZMod 2) +
          ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2)
        = ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) +
            ((j - 1 - k + (t - 1)).choose (t - 1) : ZMod 2) +
            ((j - 1 - k + (t - 1)).choose t : ZMod 2) := by ring
      _ = ((j - 1 - k + (t - 1)).choose t : ZMod 2) := by rw [hsum, zero_add]

private lemma mvSteenrodSq_esymm (d j k : ℕ) (hj : 1 ≤ j) (hkj : k ≤ j) :
    mvSteenrodSq k (MvPolynomial.esymm (Fin d) (ZMod 2) j) =
      ∑ t ∈ Finset.range (k + 1), wuBinom j k t •
        (MvPolynomial.esymm (Fin d) (ZMod 2) (k - t) *
          MvPolynomial.esymm (Fin d) (ZMod 2) (j + t)) := by
  induction d generalizing j k with
  | zero =>
    rw [esymm_fin_zero j, ite_eq_right (by omega), map_zero]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [esymm_fin_zero (j + t), ite_eq_right (by omega), mul_zero, smul_zero]
  | succ d ih =>
    -- Step 1: handle boundary cases `k = 0` and `k = j`
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [wuBinom_zero]
    rcases eq_or_lt_of_le hkj with rfl | hkj_lt
    · rw [mvSteenrodSq_self_eq_sq ((MvPolynomial.mem_homogeneousSubmodule k _).mpr
          (MvPolynomial.isHomogeneous_esymm k)), pow_two,
        Finset.sum_range_succ', Finset.sum_eq_zero fun t _ ↦ ?_]
      · rw [zero_add, Nat.sub_zero, add_zero, wuBinom_zero, one_smul]
      · rw [wuBinom_self_of_pos _ (Nat.succ_pos t), zero_smul]
    · -- Step 2: decompose `e_r^{(d+1)} = e_r' + X_d * e_{r-1}'` and apply Cartan + IH
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hj2 : 2 ≤ j := by omega
      let e : ℕ → MvPolynomial (Fin (d + 1)) (ZMod 2) := fun r ↦
        MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin d) (ZMod 2) r)
      let x : MvPolynomial (Fin (d + 1)) (ZMod 2) := MvPolynomial.X (Fin.last d)
      have hsucc : ∀ r, 1 ≤ r →
          MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) r = e r + x * e (r - 1) := fun r hr ↦ by
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
        simpa [e, x] using esymm_fin_succ d r'
      have hih_rec : ∀ j' k', 1 ≤ j' → k' ≤ j' →
          mvSteenrodSq k' (e j') = ∑ t ∈ Finset.range (k' + 1),
            wuBinom j' k' t • (e (k' - t) * e (j' + t)) := fun j' k' hj' hkj' ↦ by
        rw [mvSteenrodSq_rename, ih j' k' hj' hkj', map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, map_mul]
      have hmul_x : mvSteenrodSq k (x * e (j - 1)) =
          x * mvSteenrodSq k (e (j - 1)) + x ^ 2 * mvSteenrodSq (k - 1) (e (j - 1)) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [mvSteenrodSq_mul, Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ i ∈ Finset.range k',
            mvSteenrodSq (i + 1 + 1) x * mvSteenrodSq (k' - (i + 1)) (e (j - 1)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [x]
        have hx0 : mvSteenrodSq 0 x = x := by simp [x]
        have hx1 : mvSteenrodSq 1 x = x ^ 2 := by simp [x]
        simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
        rw [htail, zero_add, hx0, hx1]
        abel
      have hsum_A : ∀ s : ℕ → MvPolynomial (Fin (d + 1)) (ZMod 2),
          ∑ t ∈ Finset.range (k + 1), s t =
            s 0 + ∑ t ∈ Finset.range k, s (t + 1) :=
        fun s ↦ (Finset.sum_range_succ' s k).trans (add_comm _ _)
      have hsum_B : ∀ s : ℕ → MvPolynomial (Fin (d + 1)) (ZMod 2),
          ∑ t ∈ Finset.range (k + 1), s t =
            ∑ t ∈ Finset.range k, s t + s k := fun s ↦ Finset.sum_range_succ s k
      rw [hsucc j hj, map_add, hmul_x, hih_rec j k hj hkj,
        hih_rec (j - 1) k (by omega) (by omega),
        hih_rec (j - 1) (k - 1) (by omega) (by omega)]
      symm
      rw [hsum_B]
      have hterm_last : wuBinom j k k •
          (MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (k - k) *
            MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (j + k)) =
          wuBinom j k k • (e 0 * e (j + k)) +
            x * (wuBinom j k k • (e 0 * e (j + k - 1))) := by
        rw [Nat.sub_self, MvPolynomial.esymm_zero, hsucc (j + k) (by omega)]
        simp only [e, MvPolynomial.esymm_zero, map_one, one_mul, smul_add, mul_smul_comm]
      have hterm_lt : ∑ t ∈ Finset.range k, wuBinom j k t •
          (MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (k - t) *
            MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (j + t)) =
          (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t))) +
            x * (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t - 1)) +
              ∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t))) +
            x ^ 2 * (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t - 1))) := by
        have hstep : ∀ t ∈ Finset.range k, wuBinom j k t •
            (MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (k - t) *
              MvPolynomial.esymm (Fin (d + 1)) (ZMod 2) (j + t)) =
            wuBinom j k t • (e (k - t) * e (j + t)) +
              x * (wuBinom j k t • (e (k - t) * e (j + t - 1)) +
                wuBinom j k t • (e (k - 1 - t) * e (j + t))) +
              x ^ 2 * (wuBinom j k t • (e (k - 1 - t) * e (j + t - 1))) := fun t ht ↦ by
          have htk : t < k := Finset.mem_range.mp ht
          rw [hsucc (k - t) (by omega), hsucc (j + t) (by omega),
            show k - t - 1 = k - 1 - t by omega]
          simp only [Algebra.smul_def]
          ring
        rw [Finset.sum_congr rfl hstep]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hterm_lt, hterm_last]
      -- Step 3: match coefficients of `1`, `X_d^2`, and `X_d` (via Pascal mod 2)
      have h1 : (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t))) +
          wuBinom j k k • (e 0 * e (j + k)) =
          ∑ t ∈ Finset.range (k + 1), wuBinom j k t • (e (k - t) * e (j + t)) := by
        rw [hsum_B, Nat.sub_self]
      have hx2 : (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t - 1))) =
          ∑ t ∈ Finset.range (k - 1 + 1),
            wuBinom (j - 1) (k - 1) t • (e (k - 1 - t) * e (j - 1 + t)) := by
        rw [Nat.sub_add_cancel hk1]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hwb : wuBinom j k t = wuBinom (j - 1) (k - 1) t := by
          rcases eq_or_ne t 0 with rfl | ht0
          · simp
          · rw [wuBinom_of_pos j k (Nat.pos_of_ne_zero ht0),
              wuBinom_of_pos (j - 1) (k - 1) (Nat.pos_of_ne_zero ht0)]
            congr 2; omega
        rw [hwb, show j + t - 1 = j - 1 + t by omega]
      have hx1 : (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t - 1)) +
            ∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t))) +
          wuBinom j k k • (e 0 * e (j + k - 1)) =
          ∑ t ∈ Finset.range (k + 1), wuBinom (j - 1) k t • (e (k - t) * e (j - 1 + t)) := by
        have hcomb : (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t - 1))) +
            wuBinom j k k • (e 0 * e (j + k - 1)) =
            ∑ t ∈ Finset.range (k + 1), wuBinom j k t • (e (k - t) * e (j + t - 1)) := by
          rw [hsum_B, Nat.sub_self]
        rw [add_right_comm, hcomb, hsum_A (fun t ↦ wuBinom j k t • (e (k - t) * e (j + t - 1))),
          hsum_A (fun t ↦ wuBinom (j - 1) k t • (e (k - t) * e (j - 1 + t))), Nat.sub_zero,
          add_zero, wuBinom_zero, wuBinom_zero, show j - 1 + 0 = j - 1 by omega, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show k - (t + 1) = k - 1 - t by omega, show j + (t + 1) - 1 = j + t by omega,
          show j - 1 + (t + 1) = j + t by omega, ← add_smul]
        congr 1
        simpa using wuBinom_pascal hkj_lt (Nat.succ_pos t)
      calc
        _ = ((∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t))) +
              wuBinom j k k • (e 0 * e (j + k))) +
            x * ((∑ t ∈ Finset.range k, wuBinom j k t • (e (k - t) * e (j + t - 1)) +
                ∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t))) +
              wuBinom j k k • (e 0 * e (j + k - 1))) +
            x ^ 2 * (∑ t ∈ Finset.range k, wuBinom j k t • (e (k - 1 - t) * e (j + t - 1))) := by
              ring
        _ = _ := by rw [h1, hx1, hx2]; ring

/-- Wu's unreduced formula for `TauCeti.stableEsymm (ZMod 2)`:
$\mathrm{Sq}^k_j(w_j) = \sum_{t=0}^k \binom{j - k + t - 1}{t} w_{k-t} w_{j+t}$. -/
theorem stableEsymmSq_eq_sum_wuSummand {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    stableSymmetricSq k j (TauCeti.stableEsymm (ZMod 2) j) =
      ∑ t ∈ Finset.range (k + 1), wuSummand (TauCeti.stableEsymm (ZMod 2)) j k t := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| ?_
  rw [coe_stableSymmetricProj_stableSymmetricSq, TauCeti.coe_stableSymmetricProj_stableEsymm,
    mvSteenrodSq_esymm d j k hj hkj, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [wuSummand_of_le (TauCeti.stableEsymm (ZMod 2)) j k t htk]
  change wuBinom j k t • (MvPolynomial.esymm (Fin d) (ZMod 2) (k - t) *
      MvPolynomial.esymm (Fin d) (ZMod 2) (j + t)) =
    (TauCeti.stableSymmetricProj (ZMod 2) (j + k) d (wuBinom j k t • _) :
      MvPolynomial (Fin d) (ZMod 2))
  rw [map_smul, Submodule.coe_smul, coe_proj_eq_rec, TauCeti.gMul_mul_stableSymmetricSubmodule,
    TauCeti.coe_stableSymmetricProj_stableSymmetricMul,
    TauCeti.coe_stableSymmetricProj_stableEsymm, TauCeti.coe_stableSymmetricProj_stableEsymm]

/-- Scoped `IsWuStiefelWhitney` instance for `TauCeti.stableEsymm (ZMod 2)`. -/
scoped instance instIsWuStiefelWhitneyStableEsymm :
    IsWuStiefelWhitney (TauCeti.stableEsymm (ZMod 2)) where
  toIsSteenrodAlgebra := instIsSteenrodAlgebraStableSymmetric
  w_zero := TauCeti.stableEsymm_zero (ZMod 2)
  sq_w_eq_sum_wuSummand hj hkj := stableEsymmSq_eq_sum_wuSummand hj hkj

private lemma directSum_of_cast {M : ℕ → Type*} [∀ i, AddCommMonoid (M i)] {i j : ℕ}
    (h : i = j) (x : M i) : DirectSum.of M j (h ▸ x) = DirectSum.of M i x := by
  subst h; rfl

/-- Total-ring Wu formula in `TauCeti.SymmetricFunction (ZMod 2)`. -/
theorem symmSteenrodSq_stableEsymm {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    symmSteenrodSq k (DirectSum.of _ j (TauCeti.stableEsymm (ZMod 2) j)) =
      ∑ t ∈ Finset.range (k + 1), wuBinom j k t •
        (DirectSum.of _ (k - t) (TauCeti.stableEsymm (ZMod 2) (k - t)) *
          DirectSum.of _ (j + t) (TauCeti.stableEsymm (ZMod 2) (j + t))) := by
  rw [symmSteenrodSq_of, stableEsymmSq_eq_sum_wuSummand hj hkj, map_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [wuSummand_of_le (TauCeti.stableEsymm (ZMod 2)) j k t htk, DirectSum.of_smul]
  congr 1
  exact (directSum_of_cast (by omega) _).trans (DirectSum.of_mul_of _ _).symm

/-! ### Part 3: The Thom $\mathcal{A}$-Module $U \cdot \Lambda_{\mathbb{F}_2}$ -/

/-- Wrapper type representing the rank-$1$ free `SymmetricFunction (ZMod 2)`-module
$U \cdot \Lambda_{\mathbb{F}_2}$ equipped with the twisted Thom Steenrod action. -/
@[ext] structure SymmetricThom : Type where
  /-- Underlying symmetric function coefficient $f$ in $U \cdot f$. -/
  toSymm : TauCeti.SymmetricFunction (ZMod 2)

instance instAddCommGroupSymmetricThom : AddCommGroup SymmetricThom where
  add u v := ⟨u.toSymm + v.toSymm⟩
  add_assoc u v w := SymmetricThom.ext (add_assoc u.toSymm v.toSymm w.toSymm)
  zero := ⟨0⟩
  zero_add u := SymmetricThom.ext (zero_add u.toSymm)
  add_zero u := SymmetricThom.ext (add_zero u.toSymm)
  neg u := ⟨-u.toSymm⟩
  neg_add_cancel u := SymmetricThom.ext (neg_add_cancel u.toSymm)
  nsmul n u := ⟨n • u.toSymm⟩
  nsmul_zero u := SymmetricThom.ext (zero_nsmul u.toSymm)
  nsmul_succ n u := SymmetricThom.ext (succ_nsmul u.toSymm n)
  zsmul z u := ⟨z • u.toSymm⟩
  zsmul_zero' u := SymmetricThom.ext (zero_zsmul u.toSymm)
  zsmul_succ' n u := SymmetricThom.ext (SubNegMonoid.zsmul_succ' n u.toSymm)
  zsmul_neg' n u := SymmetricThom.ext (SubNegMonoid.zsmul_neg' n u.toSymm)
  add_comm u v := SymmetricThom.ext (add_comm u.toSymm v.toSymm)

instance instModuleZMod2SymmetricThom : Module (ZMod 2) SymmetricThom where
  smul c u := ⟨c • u.toSymm⟩
  one_smul u := SymmetricThom.ext (one_smul _ u.toSymm)
  mul_smul c d u := SymmetricThom.ext (mul_smul c d u.toSymm)
  smul_zero c := SymmetricThom.ext (smul_zero c)
  smul_add c u v := SymmetricThom.ext (smul_add c u.toSymm v.toSymm)
  add_smul c d u := SymmetricThom.ext (add_smul c d u.toSymm)
  zero_smul u := SymmetricThom.ext (zero_smul _ u.toSymm)

/-- Addition in `SymmetricThom` adds underlying symmetric functions. -/
@[simp] theorem toSymm_add (u v : SymmetricThom) : (u + v).toSymm = u.toSymm + v.toSymm := rfl

/-- The zero element of `SymmetricThom` has coefficient `0`. -/
@[simp] theorem toSymm_zero : (0 : SymmetricThom).toSymm = 0 := rfl

/-- Negation in `SymmetricThom` negates the underlying symmetric function. -/
@[simp] theorem toSymm_neg (u : SymmetricThom) : (-u).toSymm = -u.toSymm := rfl

/-- Scalar multiplication in `SymmetricThom` acts on the underlying symmetric function. -/
@[simp] theorem toSymm_smul (c : ZMod 2) (u : SymmetricThom) :
    (c • u).toSymm = c • u.toSymm := rfl

private lemma toSymm_sum {ι : Type*} (s : Finset ι) (f : ι → SymmetricThom) :
    (∑ i ∈ s, f i).toSymm = ∑ i ∈ s, (f i).toSymm :=
  map_sum (AddMonoidHom.mk' (fun u : SymmetricThom ↦ u.toSymm) toSymm_add) f s

/-- The canonical Thom class $U = U \cdot 1 \in \mathrm{SymmetricThom}$. -/
@[expose] def thomClass : SymmetricThom := ⟨1⟩

/-- The canonical Thom class `thomClass` has symmetric-function coefficient `1`. -/
@[simp] theorem toSymm_thomClass : thomClass.toSymm = 1 := rfl

/-- Multiplication $f \cdot (U \cdot g) := U \cdot (fg)$ on `SymmetricThom`. -/
def thomMul :
    TauCeti.SymmetricFunction (ZMod 2) →ₗ[ZMod 2] SymmetricThom →ₗ[ZMod 2] SymmetricThom where
  toFun f :=
    { toFun u := ⟨f * u.toSymm⟩
      map_add' u v := SymmetricThom.ext (mul_add f u.toSymm v.toSymm)
      map_smul' c u := SymmetricThom.ext (mul_smul_comm c f u.toSymm) }
  map_add' f g := LinearMap.ext fun u ↦ SymmetricThom.ext (add_mul f g u.toSymm)
  map_smul' c f := LinearMap.ext fun u ↦ SymmetricThom.ext (smul_mul_assoc c f u.toSymm)

/-- Coefficient formula for `thomMul`. -/
@[simp, grind =] theorem toSymm_thomMul (f : TauCeti.SymmetricFunction (ZMod 2))
    (u : SymmetricThom) : (thomMul f u).toSymm = f * u.toSymm := by
  rw [thomMul]; rfl

/-- `SymmetricThom` is nontrivial (`thomClass ≠ 0`). -/
instance instNontrivialSymmetricThom : Nontrivial SymmetricThom :=
  ⟨⟨thomClass, 0, fun h ↦ by
    have h1 := congrArg (fun u : SymmetricThom ↦
      (TauCeti.SymmetricFunction.esymmAlgEquiv (ZMod 2)).symm u.toSymm) h
    rw [toSymm_thomClass, toSymm_zero, map_one, map_zero] at h1
    exact one_ne_zero h1⟩⟩

/-- Twisted Thom Steenrod square $\mathrm{Sq}^a(U \cdot f) =
\sum_{i=0}^a U \cdot w_{a-i}\, \mathrm{Sq}^i(f)$. -/
def thomSq (a : ℕ) : Module.End (ZMod 2) SymmetricThom where
  toFun u :=
    ⟨∑ i ∈ Finset.range (a + 1),
      DirectSum.of _ (a - i) (TauCeti.stableEsymm (ZMod 2) (a - i)) * symmSteenrodSq i u.toSymm⟩
  map_add' u v := SymmetricThom.ext <| by
    simp only [toSymm_add, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c u := SymmetricThom.ext <| by
    simp only [toSymm_smul, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

/-- Coefficient formula for `thomSq`. -/
@[simp, grind =] theorem toSymm_thomSq (a : ℕ) (u : SymmetricThom) :
    (thomSq a u).toSymm =
      ∑ i ∈ Finset.range (a + 1),
        DirectSum.of _ (a - i) (TauCeti.stableEsymm (ZMod 2) (a - i)) *
          symmSteenrodSq i u.toSymm := by
  rw [thomSq]; rfl

/-- Action of $\mathrm{Sq}^k$ on the $d$-variable fundamental product $u_d = \prod_i X_i$:
$\mathrm{Sq}^k(u_d) = u_d \cdot e_k(X_0, \dots, X_{d-1})$. -/
theorem mvSteenrodSq_mvFundamentalProd (d k : ℕ) :
    mvSteenrodSq k (mvFundamentalProd d) =
      mvFundamentalProd d * MvPolynomial.esymm (Fin d) (ZMod 2) k := by
  have htot : mvTotalSteenrodSq (mvFundamentalProd d) =
      Polynomial.C (mvFundamentalProd d) *
        ∏ i : Fin d, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod 2)) *
          Polynomial.X) := by
    rw [mvFundamentalProd_def, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mvTotalSteenrodSq_X, mul_add, mul_one, ← mul_assoc, ← map_mul Polynomial.C, ← pow_two]
  rw [mvSteenrodSq_apply, htot, Polynomial.coeff_C_mul]
  congr 1
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, MvPolynomial.esymm,
    Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h : ∏ i ∈ s, (Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod 2)) *
      Polynomial.X) =
      Polynomial.C (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod 2))) *
        Polynomial.X ^ s.card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hs : s.card = k
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs, mul_zero]

/-- Intertwining between multiplication by $u_d$ and the twisted Thom square `thomSq`:
$u_d \cdot (\mathrm{Sq}^a_{\mathrm{Th}}(U \cdot f))_d = \mathrm{Sq}^a(u_d \cdot f_d)$. -/
theorem specialization_thomSq (d a : ℕ) (u : SymmetricThom) :
    mvFundamentalProd d * TauCeti.SymmetricFunction.specialization (ZMod 2) d (thomSq a u).toSymm =
      mvSteenrodSq a (mvFundamentalProd d *
        TauCeti.SymmetricFunction.specialization (ZMod 2) d u.toSymm) := by
  rw [toSymm_thomSq, mvSteenrodSq_mul, map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : a - (a + 1 - 1 - i) = i := by omega
  have hsub2 : a + 1 - 1 - i = a - i := by omega
  rw [map_mul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, specialization_symmSteenrodSq,
    mvSteenrodSq_mvFundamentalProd, hsub1, hsub2, mul_assoc]

private lemma mvFundamentalProd_eq_monomial (d : ℕ) :
    mvFundamentalProd d =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) (1 : ZMod 2) := by
  rw [mvFundamentalProd_def, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  have hsup : (Finsupp.equivFunOnFinite.symm fun _ : Fin d ↦ 1).support = Finset.univ := by
    ext i; simp
  rw [hsup]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma mul_mvFundamentalProd_cancel (d : ℕ) {p q : MvPolynomial (Fin d) (ZMod 2)}
    (h : mvFundamentalProd d * p = mvFundamentalProd d * q) : p = q := by
  rw [mvFundamentalProd_eq_monomial] at h
  ext m
  have hc := congrArg (fun f : MvPolynomial (Fin d) (ZMod 2) ↦
    f.coeff ((Finsupp.equivFunOnFinite.symm fun _ ↦ 1) + m)) h
  simpa only [MvPolynomial.coeff_monomial_mul, one_mul] using hc

/-- Twisted Thom operations satisfy `SatisfiesAdemRelations`. -/
theorem satisfiesAdemRelations_thomSq : SatisfiesAdemRelations thomSq := by
  refine ⟨LinearMap.ext fun u ↦ SymmetricThom.ext <| ?_, fun a b ha hab ↦ LinearMap.ext fun u ↦
      SymmetricThom.ext <| ?_⟩
  · rw [toSymm_thomSq, Finset.sum_range_one, Nat.sub_zero]
    refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
    rw [map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm, MvPolynomial.esymm_zero, one_mul,
      specialization_symmSteenrodSq, mvSteenrodSq_zero_apply, one_apply_eq_self]
  · refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
    refine mul_mvFundamentalProd_cancel d ?_
    change mvFundamentalProd d *
      TauCeti.SymmetricFunction.specialization (ZMod 2) d (thomSq a (thomSq b u)).toSymm =
      mvFundamentalProd d *
        TauCeti.SymmetricFunction.specialization (ZMod 2) d
          ((∑ c ∈ Finset.range (a / 2 + 1),
            ((ademCoeff a b c).val : Module.End (ZMod 2) SymmetricThom) *
              (thomSq (a + b - c) * thomSq c)) u).toSymm
    rw [specialization_thomSq, specialization_thomSq, mvSteenrodSq_adem ha hab]
    simp only [LinearMap.sum_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [toSymm_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcast : ((ademCoeff a b c).val : Module.End (ZMod 2) SymmetricThom) =
        algebraMap (ZMod 2) _ (ademCoeff a b c) := by
      rw [← map_natCast (algebraMap (ZMod 2) _), ZMod.natCast_zmod_val]
    rw [hcast, Module.algebraMap_end_apply, toSymm_smul, map_smul, mul_smul_comm,
      specialization_thomSq, specialization_thomSq]

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra representation of `ModTwoSteenrodAlgebra` on
`SymmetricThom`. -/
def thomModTwoSteenrodHom :
    ModTwoSteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) SymmetricThom :=
  modTwoSteenrodLift thomSq satisfiesAdemRelations_thomSq

/-- Evaluation of `thomModTwoSteenrodHom` on `steenrodSqGen r`. -/
@[simp, grind =] theorem thomModTwoSteenrodHom_steenrodSqGen (r : ℕ) :
    thomModTwoSteenrodHom (steenrodSqGen r) = thomSq r :=
  modTwoSteenrodLift_steenrodSqGen _ _ r

/-- Left `ModTwoSteenrodAlgebra`-module structure on `SymmetricThom`. -/
scoped instance instModuleModTwoSteenrodSymmetricThom :
    Module ModTwoSteenrodAlgebra SymmetricThom :=
  Module.compHom SymmetricThom thomModTwoSteenrodHom.toRingHom

/-- Scalar tower compatibility for `(ZMod 2)`, `ModTwoSteenrodAlgebra`, and `SymmetricThom`. -/
scoped instance instIsScalarTowerSymmetricThom :
    IsScalarTower (ZMod 2) ModTwoSteenrodAlgebra SymmetricThom where
  smul_assoc c θ u := by
    rw [Algebra.smul_def]
    change thomModTwoSteenrodHom (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c * θ) u =
      c • thomModTwoSteenrodHom θ u
    rw [map_mul, AlgHom.commutes]
    rfl

/-- Evaluation of `thomSq a` on `thomClass` recovers `U · w_a`. -/
@[simp, grind =] theorem thomSq_thomClass (a : ℕ) :
    thomSq a thomClass =
      thomMul (DirectSum.of _ a (TauCeti.stableEsymm (ZMod 2) a)) thomClass := by
  apply SymmetricThom.ext
  rw [toSymm_thomSq, toSymm_thomMul, toSymm_thomClass, Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ ↦ ?_]
  · simp
  · have hi : symmSteenrodSq (i + 1) (1 : TauCeti.SymmetricFunction (ZMod 2)) = 0 :=
      TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
        rw [specialization_symmSteenrodSq, map_one, mvSteenrodSq_one,
          ite_eq_right (Nat.succ_ne_zero i), map_zero]
    rw [hi, mul_zero]

/-- Twisted Cartan formula on `SymmetricThom`:
`thomSq a (thomMul f u) = ∑ i ∈ range (a + 1), thomMul (symmSteenrodSq i f) (thomSq (a - i) u)`.
-/
theorem thomSq_thomMul (a : ℕ) (f : TauCeti.SymmetricFunction (ZMod 2)) (u : SymmetricThom) :
    thomSq a (thomMul f u) =
      ∑ i ∈ Finset.range (a + 1), thomMul (symmSteenrodSq i f) (thomSq (a - i) u) := by
  apply SymmetricThom.ext
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  refine mul_mvFundamentalProd_cancel d ?_
  rw [specialization_thomSq, toSymm_thomMul,
    map_mul (TauCeti.SymmetricFunction.specialization (ZMod 2) d),
    mul_left_comm, mvSteenrodSq_mul, toSymm_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toSymm_thomMul, map_mul (TauCeti.SymmetricFunction.specialization (ZMod 2) d),
    specialization_symmSteenrodSq, ← specialization_thomSq]
  ring

section ThomIdeal
open scoped AlgebraicTopology

/-- For any Steenrod-closed ideal $I \subseteq \Lambda_{\mathbb{F}_2}$, the submodule
`U \cdot I \subseteq \mathrm{SymmetricThom}` is a left `ModTwoSteenrodAlgebra`-submodule. -/
def thomIdealSubmodule (I : Ideal (TauCeti.SymmetricFunction (ZMod 2)))
    (hI : ∀ a : ℕ, ∀ x ∈ I, symmSteenrodSq a x ∈ I) :
    Submodule ModTwoSteenrodAlgebra SymmetricThom where
  carrier := { u | u.toSymm ∈ I }
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' θ u hu := by
    change (thomModTwoSteenrodHom θ u).toSymm ∈ I
    have hsub : θ ∈ (Algebra.adjoin (ZMod 2) (Set.range steenrodSqGen) :
        Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) := by
      rw [adjoin_range_steenrodSqGen_eq_top]; trivial
    induction hsub using Algebra.adjoin_induction generalizing u with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      rw [thomModTwoSteenrodHom, modTwoSteenrodLift_steenrodSqGen, toSymm_thomSq]
      exact I.sum_mem fun i _ ↦ I.mul_mem_left _ (hI i u.toSymm hu)
    | algebraMap c =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply, toSymm_smul, Algebra.smul_def]
      exact I.mul_mem_left _ hu
    | add x y _ _ hx hy =>
      rw [map_add]
      exact I.add_mem (hx u hu) (hy u hu)
    | mul x y _ _ hx hy =>
      rw [map_mul, mul_apply_eq_comp]
      exact hx (thomModTwoSteenrodHom y u) (hy u hu)

/-- Left scalar action of `ModTwoSteenrodAlgebra` on `SymmetricThom` agrees with
`thomModTwoSteenrodHom`. -/
theorem smul_symmetricThom_eq (θ : ModTwoSteenrodAlgebra) (u : SymmetricThom) :
    θ • u = thomModTwoSteenrodHom θ u := rfl

/-- Membership in `thomIdealSubmodule I hI` holds iff `u.toSymm ∈ I`. -/
@[simp, grind =] theorem mem_thomIdealSubmodule_iff
    {I : Ideal (TauCeti.SymmetricFunction (ZMod 2))}
    {hI : ∀ a : ℕ, ∀ x ∈ I, symmSteenrodSq a x ∈ I} {u : SymmetricThom} :
    u ∈ thomIdealSubmodule I hI ↔ u.toSymm ∈ I := by
  rw [thomIdealSubmodule]
  rfl

/-- Base-case Steenrod evaluation on $w_1$: $\mathrm{Sq}^1(w_1) = w_1^2$. -/
theorem symmSteenrodSq_one_w1 :
    symmSteenrodSq 1 (DirectSum.of _ 1 (TauCeti.stableEsymm (ZMod 2) 1)) =
      DirectSum.of _ 1 (TauCeti.stableEsymm (ZMod 2) 1) *
        DirectSum.of _ 1 (TauCeti.stableEsymm (ZMod 2) 1) := by
  rw [symmSteenrodSq_stableEsymm (j := 1) (k := 1) le_rfl le_rfl, Finset.sum_range_succ',
    Finset.sum_range_one]
  simp [wuBinom_self_of_pos, wuBinom_zero]

/-- Base-case Steenrod evaluation on $w_2$: $\mathrm{Sq}^1(w_2) = w_1 w_2 + w_3$. -/
theorem symmSteenrodSq_one_w2 :
    symmSteenrodSq 1 (DirectSum.of _ 2 (TauCeti.stableEsymm (ZMod 2) 2)) =
      DirectSum.of _ 1 (TauCeti.stableEsymm (ZMod 2) 1) *
          DirectSum.of _ 2 (TauCeti.stableEsymm (ZMod 2) 2) +
        DirectSum.of _ 3 (TauCeti.stableEsymm (ZMod 2) 3) := by
  rw [symmSteenrodSq_stableEsymm (j := 2) (k := 1) (by omega) (by omega), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [wuBinom_zero, wuBinom_of_pos, TauCeti.stableEsymm_zero]

/-- Sharpness witness: on `SymmetricThom`, `thomSq 1 thomClass ≠ 0` because $w_1 \ne 0$. -/
theorem thomSq_one_thomClass_ne_zero : thomSq 1 thomClass ≠ 0 := by
  intro h
  have hs := congrArg (fun u : SymmetricThom ↦
    (TauCeti.SymmetricFunction.esymmAlgEquiv (ZMod 2)).symm u.toSymm) h
  rw [thomSq_thomClass, toSymm_thomMul, toSymm_thomClass] at hs
  change (TauCeti.SymmetricFunction.esymmAlgEquiv (ZMod 2)).symm
      (DirectSum.of _ 1 (TauCeti.stableEsymm (ZMod 2) 1) * 1) =
    (TauCeti.SymmetricFunction.esymmAlgEquiv (ZMod 2)).symm 0 at hs
  rw [mul_one, TauCeti.SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm, map_zero] at hs
  exact MvPolynomial.X_ne_zero 0 hs

end ThomIdeal

end AlgebraicTopology
