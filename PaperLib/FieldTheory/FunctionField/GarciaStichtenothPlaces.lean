/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothDescent

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Evaluation Places and Splitting Tuples of the Second Garcia–Stichtenoth Tower

For the descended and full second Garcia–Stichtenoth towers over finite fields, we construct
places realizing any algebraic evaluation tuple `a = (a_0, ..., a_n)` satisfying the tower
recursion `a_{j+1}^r + a_{j+1} = a_j^r / (a_j^{r-1} + 1)`, establish uniqueness of rational
evaluation places in `fullField K r n`, and count the `r ^ (n + 1) * (r - 1)` completely
splitting tuples in `K^{n+1}`.

All results are proved under standard Lean axioms.

## Main declarations

* `IsTowerEvalTuple`, `isTowerEvalTuple_iff`: algebraic evaluation tuples satisfying the tower
  recursion with nonvanishing denominators.
* `exists_place_eval_dgen`, `exists_fullField_place_eval_gen`: existence of places realizing an
  evaluation tuple with residue field isomorphic to `k(a_0, ..., a_n)`.
* `eq_of_evalAtRational_gen_eq`, `fullFieldEvalPlace`, `degree_fullFieldEvalPlace`,
  `evalAtRational_fullFieldEvalPlace_gen`, `fullFieldEvalPlace_ne_infty`,
  `fullFieldEvalPlace_eq_iff`, `fullFieldEvalPlace_injective`: canonical rational evaluation
  places in `fullField K r n` and their uniqueness.
* `splittingTupleSet`, `isTowerEvalTuple_of_mem_splittingTupleSet`, `card_splittingTupleSet`:
  the `r ^ (n + 1) * (r - 1)` splitting tuples over `K` (`|K| = r^2`).
-/

public section

open Polynomial
open scoped IntermediateField

namespace FunctionField.GarciaStichtenoth

universe u v w

private theorem natCast_eq_zero_base_of_card_eq_sq {k : Type u} {K : Type v} [Field k] [Field K]
    [Fintype K] [Algebra k K] {r : ℕ} (hr : Fintype.card K = r ^ 2) : (r : k) = 0 :=
  (algebraMap k K).injective (by simp [natCast_eq_zero_of_card_eq_sq hr])

private theorem monic_X_pow_add_X_sub_C {F : Type*} [Field F] {r : ℕ} (hr : 2 ≤ r) (u : F) :
    (X ^ r + X - C u : F[X]).Monic ∧ (X ^ r + X - C u : F[X]).natDegree = r := by
  have h1 : (X - C u : F[X]).degree < (X ^ r : F[X]).degree := by
    rw [degree_X_pow]; exact ((degree_sub_le _ _).trans
      (max_le degree_X_le (degree_C_le.trans (by simp)))).trans_lt (mod_cast (by omega : 1 < r))
  rw [(by ring : (X ^ r + X - C u : F[X]) = X ^ r + (X - C u))]
  exact ⟨(monic_X_pow r).add_of_left h1, by simp [natDegree_add_eq_left_of_degree_lt h1]⟩

private theorem separable_X_pow_add_X_sub_C {F : Type*} [Field F] {r : ℕ}
    (hr : (r : F) = 0) (u : F) : (X ^ r + X - C u : F[X]).Separable := by
  rw [Polynomial.Separable, derivative_sub, derivative_add, derivative_X_pow, derivative_X,
    derivative_C, hr]; simp [isCoprime_one_right]

section SplittingPlaces

open TauCeti (Place)
open IsLocalRing (residue)

/-- A tuple `a : Fin (n + 1) → L` satisfies the Garcia–Stichtenoth tower recursion
`a_{j+1}^r + a_{j+1} = a_j^r / (a_j^{r-1} + 1)` with nonvanishing denominators. -/
def IsTowerEvalTuple {L : Type w} [Field L] (r n : ℕ) (a : Fin (n + 1) → L) : Prop :=
  ∀ j : Fin n, a j.castSucc ^ (r - 1) + 1 ≠ 0 ∧
    a j.succ ^ r + a j.succ = a j.castSucc ^ r / (a j.castSucc ^ (r - 1) + 1)

@[simp] theorem isTowerEvalTuple_iff {L : Type w} [Field L] (r n : ℕ) (a : Fin (n + 1) → L) :
    IsTowerEvalTuple r n a ↔ ∀ j : Fin n, a j.castSucc ^ (r - 1) + 1 ≠ 0 ∧
      a j.succ ^ r + a j.succ = a j.castSucc ^ r / (a j.castSucc ^ (r - 1) + 1) := by
  rw [IsTowerEvalTuple]

private theorem isTowerEvalTuple_castSucc {L : Type w} [Field L] {r n : ℕ} {a : Fin (n + 2) → L}
    (ha : IsTowerEvalTuple r (n + 1) a) : IsTowerEvalTuple r n (fun j ↦ a j.castSucc) :=
  fun j ↦ by
    simpa only [Fin.succ_castSucc] using (isTowerEvalTuple_iff r (n + 1) a).mp ha j.castSucc

private theorem exists_algEquiv_adjoin_root {k : Type u} {A₀ B₀ A₁ B₁ : Type*} [Field k]
    [Field A₀] [Field B₀] [Field A₁] [Field B₁] [Algebra k A₀] [Algebra k B₀] [Algebra k A₁]
    [Algebra k B₁] [Algebra A₀ A₁] [Algebra B₀ B₁] [IsScalarTower k A₀ A₁]
    [IsScalarTower k B₀ B₁] (ψ₀ : A₀ ≃ₐ[k] B₀) {x : A₁} {y : B₁} (hx : IsIntegral A₀ x)
    (hy : IsIntegral B₀ y) (hx_top : A₀⟮x⟯ = ⊤) (hy_top : B₀⟮y⟯ = ⊤)
    (hmin : minpoly B₀ y = (minpoly A₀ x).map (ψ₀ : A₀ →+* B₀)) : ∃ ψ₁ : A₁ ≃ₐ[k] B₁,
      ψ₁ x = y ∧ ∀ a : A₀, ψ₁ (algebraMap A₀ A₁ a) = algebraMap B₀ B₁ (ψ₀ a) := by
  let eA := (IntermediateField.adjoinRootEquivAdjoin A₀ hx).trans
    ((IntermediateField.equivOfEq hx_top).trans IntermediateField.topEquiv)
  let eB := (IntermediateField.adjoinRootEquivAdjoin B₀ hy).trans
    ((IntermediateField.equivOfEq hy_top).trans IntermediateField.topEquiv)
  let m := AdjoinRoot.mapRingEquiv ψ₀.toRingEquiv _ _ (Associated.of_eq hmin.symm)
  have hmap (a : A₀) : eB (m (eA.symm (algebraMap A₀ A₁ a))) = algebraMap B₀ B₁ (ψ₀ a) := by
    rw [← eA.commutes, eA.symm_apply_apply, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
    change eB (AdjoinRoot.of _ (ψ₀ a)) = _; rw [← AdjoinRoot.algebraMap_eq, eB.commutes]
  refine ⟨AlgEquiv.ofCommutes (e := eA.toRingEquiv.symm.trans (m.trans eB.toRingEquiv))
    (fun c ↦ ?_), ?_, hmap⟩
  · change eB (m (eA.symm (algebraMap k A₁ c))) = algebraMap k B₁ c
    rw [IsScalarTower.algebraMap_apply k A₀ A₁ c, hmap, ψ₀.commutes,
      ← IsScalarTower.algebraMap_apply k B₀ B₁ c]
  · change eB (m (eA.symm x)) = y
    have heA : eA.symm x = AdjoinRoot.root (minpoly A₀ x) := eA.symm_apply_eq.mpr
      (congrArg Subtype.val (IntermediateField.adjoinRootEquivAdjoin_apply_root A₀ hx)).symm
    rw [heA, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]
    exact congrArg Subtype.val (IntermediateField.adjoinRootEquivAdjoin_apply_root B₀ hy)

private theorem separable_map_X_pow_add_X_sub_C {A B : Type*} [CommRing A] [Field B]
    (f : A →+* B) {r : ℕ} (hr : (r : B) = 0) (u : A) : ((X ^ r + X - C u).map f).Separable := by
  simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] using separable_X_pow_add_X_sub_C hr (f u)

private theorem towerStep_ratio_mem_and_eval {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] (P : Place k F) (f : P.ResidueField →+* L) {x : F} (hx : x ∈ P.integers) {r : ℕ}
    {c : L} (hfx : f (residue P.integers ⟨x, hx⟩) = c) (hc : c ^ (r - 1) + 1 ≠ 0) :
    ∃ hu : x ^ r / (x ^ (r - 1) + 1) ∈ P.integers,
      f (residue P.integers ⟨x ^ r / (x ^ (r - 1) + 1), hu⟩) = c ^ r / (c ^ (r - 1) + 1) := by
  have hden_mem : x ^ (r - 1) + 1 ∈ P.integers := add_mem (pow_mem hx _) P.integers.one_mem
  have hden_coe : f (residue P.integers ⟨x ^ (r - 1) + 1, hden_mem⟩) = c ^ (r - 1) + 1 := by
    change f (residue P.integers (⟨x, hx⟩ ^ (r - 1) + 1)) = _
    rw [map_add, map_pow, map_one, map_add, map_pow, map_one, hfx]
  have hden_val : P.valuation (x ^ (r - 1) + 1) = 1 :=
    le_antisymm (P.mem_integers_iff.mp hden_mem) (not_lt.mp fun h ↦
      hc (by rw [← hden_coe, P.residue_eq_zero_iff_valuation_lt_one.mpr h, map_zero]))
  have hu : x ^ r / (x ^ (r - 1) + 1) ∈ P.integers := by
    rw [P.mem_integers_iff, map_div₀, hden_val, div_one]; exact P.mem_integers_iff.mp (pow_mem hx r)
  have hmul := congrArg (fun z : P.integers ↦ f (residue P.integers z)) (Subtype.ext
    (div_mul_cancel₀ _ fun h0 ↦ by simp [h0] at hden_val) : (⟨x ^ r / (x ^ (r - 1) + 1), hu⟩ :
      P.integers) * ⟨x ^ (r - 1) + 1, hden_mem⟩ = ⟨x, hx⟩ ^ r)
  rw [map_mul, map_mul, hden_coe, map_pow, map_pow, hfx] at hmul
  exact ⟨hu, (eq_div_iff hc).mpr hmul⟩

open UniqueFactorizationMonoid in
private theorem exists_restrict_eq_relativeDegree_eq_and_valuation_lt_one {k : Type u}
    {F F' : Type v} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F']
    [IsScalarTower k F F'] [FiniteDimensional F F'] (hF : TauCeti.IsFunctionField k F)
    (P : Place k F) {y : F'} (hy : F⟮y⟯ = ⊤) {φ : P.integers[X]}
    (hmin : φ.map (algebraMap P.integers F) = minpoly F y)
    (hsep : (φ.map (residue P.integers)).Separable) {γ : P.ResidueField[X]} (hmonic : γ.Monic)
    (hirr : Irreducible γ) (hdvd : γ ∣ φ.map (residue P.integers)) :
    ∃ P' : Place k F', P'.restrict k F = P ∧ Place.relativeDegree k F P' = γ.natDegree ∧
      ∃ g : P.integers[X], g.Monic ∧ g.map (residue P.integers) = γ ∧
        P'.valuation (P.integersEval y g) < 1 := by
  classical
  set res := residue P.integers; have hφ := Place.monic_of_map_eq_minpoly hmin
  have hφ0 : φ.map res ≠ 0 := (hφ.map res).ne_zero
  set S := (normalizedFactors (φ.map res)).toFinset
  have hS q : q ∈ S ↔ Irreducible q ∧ q.Monic ∧ q ∣ φ.map res := by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hφ0]
  obtain ⟨Q, hQinj, hQ⟩ := Place.exists_injective_restrict_eq (k' := k) hF P y hmin (ι := S)
    (γ := Subtype.val) (fun q ↦ ((hS q).mp q.property).2.1) (fun q ↦ ((hS q).mp q.property).1)
    (fun q ↦ ((hS q).mp q.property).2.2) Subtype.val_injective
  have heq := (Finset.sum_eq_sum_iff_of_le fun q _ ↦ (hQ q).2.1).mp (le_antisymm
    (Finset.sum_le_sum fun q _ ↦ (hQ q).2.1) (by
      rw [Finset.sum_coe_sort S fun q ↦ q.natDegree,
        ← natDegree_prod_of_monic S (fun q ↦ q) fun q hq ↦ ((hS q).mp hq).2.1,
        Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
          ((squarefree_iff_nodup_normalizedFactors hφ0).mp hsep.squarefree), Multiset.map_id',
        prod_normalizedFactors_eq hφ0, (hφ.map res).normalize_eq_self, hφ.natDegree_map,
        Place.natDegree_eq_finrank_of_map_eq_minpoly hy hmin]
      refine le_trans (Finset.sum_le_sum fun q _ ↦
        Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos F (Q q))) ?_
      rw [← Finset.sum_image (f := fun P' ↦ Place.ramificationIdx F P' *
        Place.relativeDegree k F P') hQinj.injOn]
      exact Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k F P _ fun P' hP' ↦
        let ⟨q, _, hq⟩ := Finset.mem_image.mp hP'; hq ▸ (hQ q).1))
  obtain ⟨hP', -, g', hg'm, hg'map, hv'⟩ := hQ ⟨γ, (hS γ).mpr ⟨hirr, hmonic, hdvd⟩⟩
  exact ⟨Q _, hP', (heq ⟨γ, _⟩ (Finset.mem_univ _)).symm, g', hg'm, hg'map, hv'⟩

private theorem adjoin_simple_eq_top_of_finrank_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} (hx : IsIntegral F x)
    (hdeg : (minpoly F x).natDegree = Module.finrank F E) : F⟮x⟯ = ⊤ :=
  let _ : FiniteDimensional F ↥(⊤ : IntermediateField F E) :=
    (IntermediateField.topEquiv (F := F) (E := E)).symm.toLinearEquiv.finiteDimensional
  IntermediateField.eq_of_le_of_finrank_eq le_top
    (by rw [IntermediateField.adjoin.finrank hx, IntermediateField.finrank_top', hdeg])

private theorem aeval_residue_eq_zero_of_valuation_integersEval_lt_one {k D D' : Type*}
    [Field k] [Field D] [Field D'] [Algebra k D] [Algebra k D'] [Algebra D D']
    [IsScalarTower k D D'] [Algebra.IsIntegral D D'] {P' : Place k D'} {y : D'}
    (hy : y ∈ P'.integers) {g : (P'.restrict k D).integers[X]}
    {γ : (P'.restrict k D).ResidueField[X]} (hg : g.map (residue (P'.restrict k D).integers) = γ)
    (hval : P'.valuation ((P'.restrict k D).integersEval y g) < 1) :
    aeval (residue P'.integers ⟨y, hy⟩) γ = 0 := by
  rw [← hg, aeval_def, eval₂_map, ← (RingHom.ext fun a ↦
      (IsLocalRing.ResidueField.algebraMap_residue a).symm : (residue P'.integers).comp _ =
        (algebraMap _ _).comp (residue (P'.restrict k D).integers)), ← hom_eval₂]
  refine (P'.residue_eq_zero_iff_valuation_lt_one (f := ⟨_, _⟩)).mpr ?_
  rwa [← ValuationSubring.algebraMap_apply, hom_eval₂, (RingHom.ext fun _ ↦ by
      simp [ValuationSubring.algebraMap_apply, Place.coe_algebraMap_integers] :
      (algebraMap P'.integers D').comp (algebraMap _ P'.integers) =
        (algebraMap D D').comp (algebraMap _ D)), ← eval₂_map, ← aeval_def,
    ← Place.integersEval_eq_aeval_map]

/-- For any tower evaluation tuple `a : Fin (n + 1) → L` in an algebraic extension `L / k`,
there exist a place `P` of `DescendedField k K r n` over `k` and a `k`-algebra equivalence
`ψ : P.ResidueField ≃ₐ[k] k⟮Set.range a⟯` evaluating every `dgen k K r n j` to `a j`. -/
theorem exists_place_eval_dgen (k : Type u) {K : Type v} {L : Type w}
    [Field k] [Field K] [Field L] [Fintype K] [Algebra k K] [Algebra k L]
    [Algebra.IsAlgebraic k L] {r : ℕ} (hr : Fintype.card K = r ^ 2) :
    ∀ {n : ℕ} (a : Fin (n + 1) → L), IsTowerEvalTuple r n a →
      ∃ (P : TauCeti.Place k (DescendedField k K r n))
        (ψ : P.ResidueField ≃ₐ[k] IntermediateField.adjoin k (Set.range a)),
        ∀ j : Fin (n + 1), ∃ hmem : dgen k K r n j ∈ P.integers,
          (ψ (IsLocalRing.residue P.integers ⟨dgen k K r n j, hmem⟩) : L) = a j
  | 0, a, _ => by
    have ha_int : IsIntegral k (a 0) := Algebra.IsIntegral.isIntegral _
    have hirr := minpoly.irreducible ha_int; set q := minpoly k (a 0)
    set e₀ := descendedFieldZeroEquivRatFunc k K r; set P₀ := Place.adicOfIrreducible hirr
    set P := P₀.map e₀.symm
    have hx_mem : dgen k K r 0 0 ∈ P.integers := (Place.mem_integers_map_iff e₀.symm P₀).mpr (by
      dsimp only [e₀]; rw [AlgEquiv.symm_symm, descendedFieldZeroEquivRatFunc_gen]
      exact Place.X_mem_integers_adicOfIrreducible hirr)
    set x_res := residue P.integers ⟨dgen k K r 0 0, hx_mem⟩
    have hx_root : aeval x_res q = 0 := by
      rw [← P.residue_aeval, P.residue_eq_zero_iff_valuation_lt_one, P.coe_aeval_integers,
        Place.valuation_map, AlgEquiv.symm_symm, ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply,
        AlgEquiv.coe_toAlgHom]
      dsimp only [e₀]; rw [descendedFieldZeroEquivRatFunc_gen, ← RatFunc.algebraMap_X,
        aeval_algebraMap_apply, aeval_X_left_apply, P₀.valuation_lt_one_iff_ord_pos (by
          simpa using (IsFractionRing.injective k[X] (RatFunc k)).ne hirr.ne_zero),
        (P₀.isUniformizer_iff_ord_eq_one).mp (Place.isUniformizer_adicOfIrreducible _)]
      exact zero_lt_one
    have hx_min : minpoly k x_res = q :=
      (minpoly.eq_of_irreducible_of_monic hirr hx_root (minpoly.monic ha_int)).symm
    have _ := P.finiteDimensional_residueField (descendedField_isFunctionField k hr 0)
    set E := IntermediateField.adjoin k (Set.range a)
    set y₀ : E := ⟨a 0, IntermediateField.subset_adjoin k _ ⟨0, rfl⟩⟩
    have hy_min : minpoly k y₀ = q := (minpoly.eq_of_irreducible_of_monic hirr
      (Subtype.val_injective
      (by change E.val (aeval y₀ q) = 0; rw [← aeval_algHom_apply]; exact minpoly.aeval k (a 0)))
      (minpoly.monic ha_int)).symm
    have hy_top : k⟮y₀⟯ = ⊤ := eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦
      let ⟨w, hw, hwz⟩ := (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦
        ⟨y₀, (IntermediateField.mem_restrictScalars k).mpr
          (IntermediateField.mem_adjoin_simple_self _ _), by simp [y₀, Fin.eq_zero j]⟩) :
        E ≤ (k⟮y₀⟯.restrictScalars k).map E.val) hz; (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
    obtain ⟨ψ, hψ_root, -⟩ := exists_algEquiv_adjoin_root (AlgEquiv.refl : k ≃ₐ[k] k)
      ⟨q, minpoly.monic ha_int, hx_root⟩ ((isIntegral_algHom_iff E.val E.val.injective).mp ha_int)
      (adjoin_simple_eq_top_of_finrank_eq ⟨q, minpoly.monic ha_int, hx_root⟩ (by
        rw [hx_min, ← Place.degree_eq_finrank, Place.degree_map, Place.degree_adicOfIrreducible]))
      hy_top (by simp [hy_min, hx_min])
    exact ⟨P, ψ, fun j ↦ ⟨Fin.eq_zero j ▸ hx_mem,
      by rw [Fin.eq_zero j]; exact congrArg (fun v : E ↦ (v : L)) hψ_root⟩⟩
  | n + 1, a, ha => by
    classical
    have hr2 := two_le_of_card_eq_sq hr; set a₀ : Fin (n + 1) → L := fun j ↦ a j.castSucc
    let E₀ := IntermediateField.adjoin k (Set.range a₀)
    obtain ⟨P, ψ, hP⟩ := exists_place_eval_dgen k hr a₀ (isTowerEvalTuple_castSucc ha)
    let _ := descendedFieldAlgebra (k := k) (K := K) (r := r) (Nat.le_succ n)
    have _ := descendedField_isScalarTower_base (k := k) (K := K) (r := r) (Nat.le_succ n)
    have _ := descendedField_finiteDimensional_succ k hr n
    set D := DescendedField k K r n; set x := dgen k K r n (Fin.last n)
    set y := dgen k K r (n + 1) (Fin.last (n + 1)); obtain ⟨hx_mem, hx_eq⟩ := hP (Fin.last n)
    set res := residue P.integers; set u := x ^ r / (x ^ (r - 1) + 1)
    have ha_last := (isTowerEvalTuple_iff r (n + 1) a).mp ha (Fin.last n)
    rw [Fin.succ_last] at ha_last
    obtain ⟨hu_mem, hu_coe⟩ := towerStep_ratio_mem_and_eval P
      (E₀.val.toRingHom.comp ψ.toRingHom) hx_mem
      (by change (ψ (res ⟨x, hx_mem⟩) : L) = _; exact hx_eq) ha_last.1
    rw [← ha_last.2] at hu_coe; set φ : P.integers[X] := X ^ r + X - C ⟨u, hu_mem⟩
    have hφ_min : φ.map (algebraMap P.integers D) = minpoly D y := by
      rw [minpoly_dgen_succ k hr n]; simp [φ, u, x]; rfl
    have hφ_sep : (φ.map res).Separable := separable_map_X_pow_add_X_sub_C res (by
      rw [← map_natCast (algebraMap k P.ResidueField), natCast_eq_zero_base_of_card_eq_sq hr,
        map_zero]) _
    set E₁ := IntermediateField.adjoin k (Set.range a)
    have hE₀₁ : E₀ ≤ E₁ := IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j ↦
      IntermediateField.subset_adjoin k (Set.range a) ⟨j.castSucc, rfl⟩)
    let _ : Algebra E₀ E₁ := (IntermediateField.inclusion hE₀₁).toAlgebra
    have _ : IsScalarTower k E₀ E₁ := .of_algebraMap_eq fun _ ↦ rfl
    set b₁ : E₁ := ⟨a (Fin.last (n + 1)), IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩
    have hb₁_int : IsIntegral E₀ b₁ := ((isIntegral_algHom_iff E₁.val E₁.val.injective).mp
      (Algebra.IsIntegral.isIntegral (R := k) (a (Fin.last (n + 1))))).tower_top
    set γ_E := minpoly E₀ b₁; set γ := γ_E.map (ψ.symm : E₀ →+* P.ResidueField)
    have hγ_mon : γ.Monic := (minpoly.monic hb₁_int).map _
    have hγ_irr : Irreducible γ :=
      (minpoly.irreducible hb₁_int).map (Polynomial.mapEquiv ψ.symm.toRingEquiv).toMulEquiv
    have hγ_dvd : γ ∣ φ.map res := by
      have hdvd : γ_E ∣ (φ.map res).map (ψ : P.ResidueField →+* E₀) := minpoly.dvd E₀ b₁
        (E₁.val.injective (by
          simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C, map_sub, map_add, map_pow, aeval_X, aeval_C,
            map_zero]
          change a (Fin.last (n + 1)) ^ r + a (Fin.last (n + 1)) -
            (E₀.val.toRingHom.comp ψ.toRingHom) (res ⟨u, hu_mem⟩) = 0; rw [hu_coe, sub_self]))
      have hdvd' := Polynomial.map_dvd (ψ.symm : E₀ →+* P.ResidueField) hdvd
      rwa [Polynomial.map_map, (RingHom.ext fun z ↦ ψ.symm_apply_apply z :
        (ψ.symm : E₀ →+* P.ResidueField).comp (ψ : P.ResidueField →+* E₀) = RingHom.id _),
        Polynomial.map_id] at hdvd'
    obtain ⟨P', hP'res, hrel, g, _, hg_map, hval⟩ :=
      exists_restrict_eq_relativeDegree_eq_and_valuation_lt_one
        (descendedField_isFunctionField k hr n) P (adjoin_dgen_eq_top k K r n)
        hφ_min hφ_sep hγ_mon hγ_irr hγ_dvd
    have hy_mem : y ∈ P'.integers := by
      rw [P'.mem_integers_iff]; by_contra! hlt
      have h1 : P'.valuation y < P'.valuation (y ^ r) :=
        (map_pow P'.valuation y r).symm ▸ lt_self_pow₀ hlt hr2
      have hu_le : P'.valuation (algebraMap D (DescendedField k K r (n + 1)) u) ≤ 1 :=
        P'.mem_integers_iff.mp ((Place.mem_integers_restrict_iff k D (P' := P') u).mp
          (hP'res ▸ hu_mem))
      rw [← dgen_succ_eq k K hr2 n, Valuation.map_add_of_distinct_val P'.valuation h1.ne',
        max_eq_left h1.le] at hu_le; exact absurd (hlt.trans (h1.trans_le hu_le)) (lt_irrefl 1)
    subst P; set res' := residue P'.integers; set y_res : P'.ResidueField := res' ⟨y, hy_mem⟩
    have hy_root : aeval y_res γ = 0 :=
      aeval_residue_eq_zero_of_valuation_integersEval_lt_one hy_mem hg_map hval
    have hy_min : minpoly (P'.restrict k D).ResidueField y_res = γ :=
      (minpoly.eq_of_irreducible_of_monic hγ_irr hy_root hγ_mon).symm
    have hy_top : (P'.restrict k D).ResidueField⟮y_res⟯ = ⊤ :=
      let _ : FiniteDimensional (P'.restrict k D).ResidueField P'.ResidueField :=
        Module.finite_of_finrank_pos (by
          rw [← Place.relativeDegree_def, hrel]; exact hγ_irr.natDegree_pos)
      adjoin_simple_eq_top_of_finrank_eq ⟨γ, hγ_mon, hy_root⟩
        (by rw [hy_min, ← Place.relativeDegree_def, hrel])
    have hb₁_top : E₀⟮b₁⟯ = ⊤ := eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦
      let ⟨w, hw, hwz⟩ := (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr
        (Fin.lastCases ⟨b₁, (IntermediateField.mem_restrictScalars k).mpr
          (IntermediateField.mem_adjoin_simple_self E₀ b₁), rfl⟩ fun j' ↦
            ⟨algebraMap E₀ E₁ ⟨a j'.castSucc, IntermediateField.subset_adjoin k _ ⟨j', rfl⟩⟩,
              (IntermediateField.mem_restrictScalars k).mpr (E₀⟮b₁⟯.algebraMap_mem _), rfl⟩)) :
        E₁ ≤ (E₀⟮b₁⟯.restrictScalars k).map E₁.val) hz; (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw
    have hmin_eq : minpoly E₀ b₁ = (minpoly (P'.restrict k D).ResidueField y_res).map
        (ψ : (P'.restrict k D).ResidueField →+* E₀) := by
      rw [hy_min]; dsimp only [γ]; rw [Polynomial.map_map, (RingHom.ext fun z ↦
        ψ.apply_symm_apply z : (ψ : (P'.restrict k D).ResidueField →+* E₀).comp
          (ψ.symm : E₀ →+* (P'.restrict k D).ResidueField) = RingHom.id _), Polynomial.map_id]
    obtain ⟨ψ', hψ'_root, hψ'_map⟩ := exists_algEquiv_adjoin_root ψ
      ⟨γ, hγ_mon, hy_root⟩ hb₁_int hy_top hb₁_top hmin_eq
    refine ⟨P', ψ', Fin.lastCases ⟨hy_mem, congrArg (fun v : E₁ ↦ (v : L)) hψ'_root⟩ fun j' ↦ ?_⟩
    obtain ⟨hmem', heq'⟩ := hP j'
    have hcast : algebraMap (DescendedField k K r n) (DescendedField k K r (n + 1))
        (dgen k K r n j') = dgen k K r (n + 1) j'.castSucc := by rw [dgen_castSucc]; rfl
    have hmem'' : dgen k K r (n + 1) j'.castSucc ∈ P'.integers :=
      hcast ▸ (Place.mem_integers_restrict_iff k D (P' := P') _).mp hmem'
    refine ⟨hmem'', ?_⟩; change (ψ' (res' ⟨dgen k K r (n + 1) j'.castSucc, hmem''⟩) : L) = _
    dsimp only [res']
    rw [(Subtype.ext (by rw [Place.coe_algebraMap_integers]; exact hcast.symm) :
        (⟨dgen k K r (n + 1) j'.castSucc, hmem''⟩ : P'.integers) =
          algebraMap (P'.restrict k D).integers P'.integers ⟨dgen k K r n j', hmem'⟩),
      ← IsLocalRing.ResidueField.algebraMap_residue]
    exact (congrArg (fun v : E₁ ↦ (v : L)) (hψ'_map _)).trans heq'

/-- For any tower evaluation tuple `a : Fin (n + 1) → K`, there exists a rational place `P`
of `fullField K r n` evaluating every `gen K r n j` to `a j`. -/
theorem exists_fullField_place_eval_gen (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K)
    (ha : IsTowerEvalTuple r n a) :
    ∃ (P : TauCeti.Place K (fullField K r n)) (hdeg : P.degree = 1),
      ∀ j : Fin (n + 1), ∃ hmem : gen K r n j ∈ P.integers,
        P.evalAtRational hdeg ⟨gen K r n j, hmem⟩ = a j := by
  obtain ⟨P₀, ψ, hP₀⟩ := exists_place_eval_dgen K hr a ha
  set e := descendedFieldSelfEquivFullField K r n; set P := P₀.map e
  have hdeg : P.degree = 1 := by
    rw [Place.degree_map, Place.degree_eq_finrank, ψ.toLinearEquiv.finrank_eq, (eq_top_iff.mpr
      fun c _ ↦ IntermediateField.algebraMap_mem _ c : IntermediateField.adjoin K (Set.range a)
      = ⊤), IntermediateField.finrank_top', Module.finrank_self]
  refine ⟨P, hdeg, fun j ↦ ?_⟩; obtain ⟨hmem₀, heq₀⟩ := hP₀ j
  have hmem : gen K r n j ∈ P.integers := (Place.mem_integers_map_iff e P₀).mpr (by
    dsimp only [e]
    rwa [← descendedFieldSelfEquivFullField_dgen K r n j, AlgEquiv.symm_apply_apply])
  refine ⟨hmem, (P.evalAtRational_eq_iff_valuation_sub_lt_one hdeg ⟨_, hmem⟩ (a j)).mpr ?_⟩
  have hdiff : dgen K K r n j - algebraMap K (DescendedField K K r n) (a j) ∈ P₀.integers :=
    sub_mem hmem₀ (P₀.algebraMap_mem_integers (a j))
  rw [(by rw [map_sub, descendedFieldSelfEquivFullField_dgen, AlgEquiv.commutes] :
      gen K r n j - algebraMap K (fullField K r n) (a j) =
        e (dgen K K r n j - algebraMap K (DescendedField K K r n) (a j))),
    Place.valuation_map_apply, ← P₀.residue_eq_zero_iff_valuation_lt_one (f := ⟨_, hdiff⟩)]
  have hsub_int : (⟨dgen K K r n j - algebraMap K (DescendedField K K r n) (a j), hdiff⟩ :
      P₀.integers) = ⟨dgen K K r n j, hmem₀⟩ - algebraMap K P₀.integers (a j) := rfl
  apply ψ.injective; rw [hsub_int, map_sub, map_sub, map_zero, ← P₀.algebraMap_residueField,
    AlgEquiv.commutes]
  exact Subtype.ext (by
    change (ψ (residue P₀.integers ⟨_, hmem₀⟩) : K) - a j = 0; rw [heq₀, sub_self])

private theorem eq_of_evalAtRational_gen_zero (K : Type u) [Field K] {r : ℕ} (a : Fin 1 → K)
    {P Q : Place K (fullField K r 0)} (hP : P.degree = 1) (hQ : Q.degree = 1)
    (hPa : ∃ h : gen K r 0 0 ∈ P.integers, P.evalAtRational hP ⟨gen K r 0 0, h⟩ = a 0)
    (hQa : ∃ h : gen K r 0 0 ∈ Q.integers, Q.evalAtRational hQ ⟨gen K r 0 0, h⟩ = a 0) :
    P = Q := by
  set e := fullFieldZeroEquivRatFunc K r
  have hid (R : Place K (fullField K r 0)) (hR : R.degree = 1)
      (hRa : ∃ h : gen K r 0 0 ∈ R.integers, R.evalAtRational hR ⟨gen K r 0 0, h⟩ = a 0) :
      R.map e = Place.adicOfIrreducible (irreducible_X_sub_C (a 0)) := by
    obtain ⟨hmem, heq⟩ := hRa
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
        (by rw [Place.degree_map, hR] : (R.map e).degree = 1) with hinf | ⟨b, hb⟩
    · exact absurd ((Place.mem_integers_map_iff e R).mpr <| by
        dsimp only [e]; rwa [fullFieldZeroEquivRatFunc_symm_X])
        (Place.X_notMem_integers_iff_eq_infty.mpr hinf)
    · have hva : (R.map e).valuation (RatFunc.X - algebraMap K (RatFunc K) (a 0)) < 1 := by
        rw [(by rw [map_sub, fullFieldZeroEquivRatFunc_gen, AlgEquiv.commutes] :
            (RatFunc.X : RatFunc K) - algebraMap K (RatFunc K) (a 0) =
              e (gen K r 0 0 - algebraMap K (fullField K r 0) (a 0))), Place.valuation_map_apply]
        exact (R.evalAtRational_eq_iff_valuation_sub_lt_one hR ⟨_, hmem⟩ (a 0)).mp heq
      have hvb : (R.map e).valuation (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
        have hv := (Place.adicOfIrreducible
          (irreducible_X_sub_C b)).valuation_sub_evalAtRational_lt_one
          (Place.degree_adicOfIrreducible_X_sub_C b)
          ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩
        rw [Place.evalAtRational_X_adicOfIrreducible_X_sub_C] at hv; exact hb ▸ hv
      rw [hb, Place.eq_of_valuation_sub_lt_one (P := R.map e) hvb hva]
  calc P = (P.map e).map e.symm := (Place.map_map_symm (e := e.symm) P).symm
    _ = (Q.map e).map e.symm := by rw [hid P hP hPa, hid Q hQ hQa]
    _ = Q := Place.map_map_symm (e := e.symm) Q

private theorem restrict_evalAtRational_gen (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 2) → K)
    (R : Place K (fullField K r (n + 1))) (hR : R.degree = 1)
    (hR0 : let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
      let _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
      let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
      (R.restrict K (fullField K r n)).degree = 1)
    (hRa : ∀ j : Fin (n + 2), ∃ h : gen K r (n + 1) j ∈ R.integers,
      R.evalAtRational hR ⟨gen K r (n + 1) j, h⟩ = a j) (j : Fin (n + 1)) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
    ∃ h : gen K r n j ∈ (R.restrict K (fullField K r n)).integers,
      (R.restrict K (fullField K r n)).evalAtRational hR0 ⟨gen K r n j, h⟩ = a j.castSucc := by
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
  obtain ⟨hmem', heq'⟩ := hRa j.castSucc
  have hcast : algebraMap (fullField K r n) (fullField K r (n + 1)) (gen K r n j) =
      gen K r (n + 1) j.castSucc := gen_castSucc K (Nat.le_succ n) j
  have hmem : gen K r n j ∈ (R.restrict K (fullField K r n)).integers :=
    (Place.mem_integers_restrict_iff K (fullField K r n) (P' := R) _).mpr (hcast ▸ hmem')
  refine ⟨hmem, ((R.restrict K _).evalAtRational_eq_iff_valuation_sub_lt_one hR0 _ _).mpr ?_⟩
  have hsub : algebraMap (fullField K r n) (fullField K r (n + 1))
      (gen K r n j - algebraMap K (fullField K r n) (a j.castSucc)) =
      gen K r (n + 1) j.castSucc - algebraMap K (fullField K r (n + 1)) (a j.castSucc) := by
    rw [map_sub, hcast, ← IsScalarTower.algebraMap_apply K (fullField K r n) _]
  rcases eq_or_ne (gen K r n j - algebraMap K (fullField K r n) (a j.castSucc)) 0 with h0 | hne
  · rw [h0, map_zero]; exact zero_lt_one
  · rw [(R.restrict K _).valuation_lt_one_iff_ord_pos hne,
      ← Place.ord_algebraMap_pos_iff K (fullField K r n) (P' := R), hsub]
    exact (R.valuation_lt_one_iff_ord_pos fun h0' ↦ hne ((algebraMap (fullField K r n)
      (fullField K r (n + 1))).injective (by rw [hsub, h0', map_zero]))).mp
      ((R.evalAtRational_eq_iff_valuation_sub_lt_one hR ⟨_, hmem'⟩ _).mp heq')

private theorem splits_X_pow_add_X_sub_pow_add_self {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (b : K) : (X ^ r + X - C (b ^ r + b) : K[X]).Splits := by
  classical
  have hr2 := two_le_of_card_eq_sq hr
  obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
  have : ExpChar K p := ExpChar.prime hp; set f : K[X] := X ^ r + X - C (b ^ r + b)
  have hroots : Finset.univ.image (fun v : traceKernel K hr ↦ b + v.val) ⊆ f.roots.toFinset := by
    intro z hz; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots (monic_X_pow_add_X_sub_C hr2 (b ^ r + b)).1.ne_zero]
    simp only [IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_C, sub_eq_zero]
    have hw : (b + v.val) ^ r = b ^ r + v.val ^ r := by
      set w : K := v.val; rw [hr_eq, add_pow_expChar_pow]
    rw [hw]; linear_combination (mem_traceKernel_iff hr v.val).mp v.property
  refine splits_iff_card_roots.mpr (le_antisymm (Polynomial.card_roots' f) ?_)
  rw [(monic_X_pow_add_X_sub_C hr2 (b ^ r + b)).2, ← card_traceKernel hr, ← Finset.card_univ,
    ← Finset.card_image_of_injective (Finset.univ : Finset (traceKernel K hr))
      ((add_right_injective b).comp Subtype.coe_injective)]
  exact (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le _)

private theorem eq_of_evalAtRational_gen_step (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 2) → K)
    (ha : IsTowerEvalTuple r (n + 1) a) {P Q : Place K (fullField K r (n + 1))}
    (hP : P.degree = 1) (hQ : Q.degree = 1)
    (hPa : ∀ j : Fin (n + 2), ∃ h : gen K r (n + 1) j ∈ P.integers,
      P.evalAtRational hP ⟨gen K r (n + 1) j, h⟩ = a j)
    (hQa : ∀ j : Fin (n + 2), ∃ h : gen K r (n + 1) j ∈ Q.integers,
      Q.evalAtRational hQ ⟨gen K r (n + 1) j, h⟩ = a j)
    (hPQ₀ : let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
      let _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
      let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
      P.restrict K (fullField K r n) = Q.restrict K (fullField K r n)) : P = Q := by
  classical
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have _ := fullField_finiteDimensional_mono K hr (Nat.le_succ n)
  set P₀ := P.restrict K (fullField K r n)
  have hP₀ : P₀.degree = 1 := le_antisymm ((Place.degree_restrict_le K _ P).trans hP.le)
    (P₀.one_le_degree_of_isFunctionField (fullField_isFunctionField K hr n))
  by_contra hPQ; set x := gen K r n (Fin.last n); set y := gen K r (n + 1) (Fin.last (n + 1))
  set b := a (Fin.last (n + 1)); set u := x ^ r / (x ^ (r - 1) + 1)
  obtain ⟨hx_mem, hx_eq⟩ := restrict_evalAtRational_gen K hr a P hP hP₀ hPa (Fin.last n)
  have ha_last := (isTowerEvalTuple_iff r (n + 1) a).mp ha (Fin.last n)
  rw [Fin.succ_last] at ha_last
  obtain ⟨hu_mem, hu_res⟩ := towerStep_ratio_mem_and_eval P₀
    (P₀.residueFieldEquivOfDegreeEqOne hP₀).symm.toRingHom hx_mem
    ((Place.evalAtRational_apply hP₀ ⟨x, hx_mem⟩).symm.trans hx_eq) ha_last.1
  rw [← ha_last.2] at hu_res
  have hres_u : residue P₀.integers ⟨u, hu_mem⟩ = algebraMap K P₀.ResidueField (b ^ r + b) := by
    change (P₀.residueFieldEquivOfDegreeEqOne hP₀).symm (residue P₀.integers ⟨u, hu_mem⟩) = _
      at hu_res
    rw [← Place.algebraMap_evalAtRational hP₀ ⟨u, hu_mem⟩, Place.evalAtRational_apply, hu_res]
  set φ : P₀.integers[X] := X ^ r + X - C ⟨u, hu_mem⟩
  have hφ_min : φ.map (algebraMap P₀.integers (fullField K r n)) = minpoly (fullField K r n) y := by
    rw [minpoly_gen_succ K hr n]; simp [φ, u, x, ValuationSubring.algebraMap_apply]
  have hφ_sep : (φ.map (residue P₀.integers)).Separable := separable_map_X_pow_add_X_sub_C _ (by
    rw [← map_natCast (algebraMap K P₀.ResidueField), natCast_eq_zero_of_card_eq_sq hr,
      map_zero]) _
  have hφ_split : (φ.map (residue P₀.integers)).Splits := (by
    simp [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, hres_u] :
    φ.map (residue P₀.integers) = (X ^ r + X - C (b ^ r + b)).map
      (algebraMap K P₀.ResidueField)) ▸ (splits_X_pow_add_X_sub_pow_add_self hr b).map _
  obtain ⟨s, hs_card, hs⟩ :=
    Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one (k' := K)
      (fullField_isFunctionField K hr n) P₀ hP₀ y hφ_min hφ_sep hφ_split
  choose R hR using fun c : s.erase b ↦ hs c.val (Finset.mem_of_mem_erase c.property)
  have hRinj : Function.Injective R := fun c d hcd ↦ Subtype.ext
    (Place.eq_of_valuation_sub_lt_one (P := R c) (hR c).2 (hcd ▸ (hR d).2))
  have hnot (T : Place K (fullField K r (n + 1))) (hT : T.valuation (y - algebraMap K _ b) < 1) :
      T ∉ Finset.univ.image R := fun hm ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp hm
    Finset.ne_of_mem_erase c.property (Place.eq_of_valuation_sub_lt_one (P :=
        R c) (hR c).2 (hc ▸ hT))
  have hnotP := hnot P ((P.evalAtRational_eq_iff_valuation_sub_lt_one hP _ b).mp (hPa _).2)
  have hnotQ : Q ∉ insert P (Finset.univ.image R) := fun hm ↦ (Finset.mem_insert.mp hm).elim
    (fun h ↦ hPQ h.symm) (hnot Q ((Q.evalAtRational_eq_iff_valuation_sub_lt_one hQ _ b).mp
      (hQa _).2))
  let S := insert Q (insert P (Finset.univ.image R))
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank K (fullField K r n) P₀ S
    fun T hT ↦ (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ hPQ₀.symm) fun h' ↦
      (Finset.mem_insert.mp h').elim (fun h ↦ h ▸ rfl) fun h'' ↦
        let ⟨c, _, hc⟩ := Finset.mem_image.mp h''; hc ▸ (hR c).1
  have hs_erase : r - 1 ≤ (s.erase b).card := by
    rw [← fullField_succ_finrank K hr n,
      ← Place.natDegree_eq_finrank_of_map_eq_minpoly (adjoin_gen_eq_top K r n) hφ_min, ← hs_card]
    exact Finset.pred_card_le_card_erase
  have hcardS : r + 1 ≤ S.card := by
    rw [Finset.card_insert_of_notMem hnotQ, Finset.card_insert_of_notMem hnotP,
      Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_coe]; omega
  have hlb : S.card ≤ ∑ T ∈ S, Place.ramificationIdx (fullField K r n) T *
      Place.relativeDegree K (fullField K r n) T := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun T _ ↦
      Nat.mul_pos (Place.ramificationIdx_pos _ T) (Place.one_le_relativeDegree K _ T)
  rw [fullField_succ_finrank K hr n] at hsum; omega

/-- A rational place of `fullField K r n` is uniquely determined by its evaluations on
`gen K r n j` when those evaluations form a `IsTowerEvalTuple`. -/
theorem eq_of_evalAtRational_gen_eq (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∀ {n : ℕ} (a : Fin (n + 1) → K), IsTowerEvalTuple r n a →
      ∀ {P Q : TauCeti.Place K (fullField K r n)} (hP : P.degree = 1) (hQ : Q.degree = 1),
        (∀ j : Fin (n + 1), ∃ hmem : gen K r n j ∈ P.integers,
          P.evalAtRational hP ⟨gen K r n j, hmem⟩ = a j) →
        (∀ j : Fin (n + 1), ∃ hmem : gen K r n j ∈ Q.integers,
          Q.evalAtRational hQ ⟨gen K r n j, hmem⟩ = a j) → P = Q
  | 0, a, _, _, _, hP, hQ, hPa, hQa => eq_of_evalAtRational_gen_zero K a hP hQ (hPa 0) (hQa 0)
  | n + 1, a, ha, P, Q, hP, hQ, hPa, hQa => by
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    have _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
    have _ := fullField_finiteDimensional_mono K hr (Nat.le_succ n)
    have hdeg (R : Place K (fullField K r (n + 1))) (hR : R.degree = 1) :
        (R.restrict K (fullField K r n)).degree = 1 := le_antisymm
      ((Place.degree_restrict_le K _ R).trans hR.le)
      ((R.restrict K _).one_le_degree_of_isFunctionField (fullField_isFunctionField K hr n))
    exact eq_of_evalAtRational_gen_step K hr a ha hP hQ hPa hQa
      (eq_of_evalAtRational_gen_eq K hr (fun j ↦ a j.castSucc) (isTowerEvalTuple_castSucc ha)
        (hdeg P hP) (hdeg Q hQ) (restrict_evalAtRational_gen K hr a P hP (hdeg P hP) hPa)
        (restrict_evalAtRational_gen K hr a Q hQ (hdeg Q hQ) hQa))

/-- The unique rational place of `fullField K r n` attached to a tower evaluation tuple
`a : Fin (n + 1) → K`. -/
noncomputable def fullFieldEvalPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K)
    (ha : IsTowerEvalTuple r n a) : TauCeti.Place K (fullField K r n) :=
  Classical.choose (exists_fullField_place_eval_gen K hr a ha)

/-- Definitional formula for `fullFieldEvalPlace`. -/
theorem fullFieldEvalPlace_def (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K) (ha : IsTowerEvalTuple r n a) :
    fullFieldEvalPlace K hr a ha =
      Classical.choose (exists_fullField_place_eval_gen K hr a ha) := by rw [fullFieldEvalPlace]

/-- Every `fullFieldEvalPlace K hr a ha` is a rational place of degree `1`. -/
theorem degree_fullFieldEvalPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K) (ha : IsTowerEvalTuple r n a) :
    (fullFieldEvalPlace K hr a ha).degree = 1 :=
  fullFieldEvalPlace_def K hr a ha ▸
    (Classical.choose_spec (exists_fullField_place_eval_gen K hr a ha)).1

/-- Every generator `gen K r n j` is regular at `fullFieldEvalPlace K hr a ha`. -/
theorem gen_mem_integers_fullFieldEvalPlace (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K) (ha : IsTowerEvalTuple r n a)
    (j : Fin (n + 1)) : gen K r n j ∈ (fullFieldEvalPlace K hr a ha).integers :=
  fullFieldEvalPlace_def K hr a ha ▸
    ((Classical.choose_spec (exists_fullField_place_eval_gen K hr a ha)).2 j).1

/-- Evaluating `gen K r n j` at `fullFieldEvalPlace K hr a ha` returns `a j`. -/
@[simp] theorem evalAtRational_fullFieldEvalPlace_gen (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K)
    (ha : IsTowerEvalTuple r n a) (j : Fin (n + 1)) :
    (fullFieldEvalPlace K hr a ha).evalAtRational (degree_fullFieldEvalPlace K hr a ha)
      ⟨gen K r n j, gen_mem_integers_fullFieldEvalPlace K hr a ha j⟩ = a j := by
  rw [(fullFieldEvalPlace K hr a ha).evalAtRational_eq_iff_valuation_sub_lt_one _ _ (a j)]
  have h := (Classical.choose_spec (exists_fullField_place_eval_gen K hr a ha)).2 j
  simpa only [fullFieldEvalPlace_def] using ((Classical.choose
    (exists_fullField_place_eval_gen K hr a ha)).evalAtRational_eq_iff_valuation_sub_lt_one
    (Classical.choose_spec (exists_fullField_place_eval_gen K hr a ha)).1 _ (a j)).mp h.2

/-- Every `fullFieldEvalPlace K hr a ha` is finite (not `fullFieldInftyPlace K hr n`). -/
@[simp] theorem fullFieldEvalPlace_ne_infty (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (a : Fin (n + 1) → K) (ha : IsTowerEvalTuple r n a) :
    fullFieldEvalPlace K hr a ha ≠ fullFieldInftyPlace K hr n := by
  intro heq; have hr2 := two_le_of_card_eq_sq hr
  have hmem := gen_mem_integers_fullFieldEvalPlace K hr a ha 0
  rw [heq, Place.mem_integers_iff_ord_nonneg, ord_fullFieldInftyPlace_gen_zero K hr n] at hmem
  have : (0 : ℤ) < (r ^ n : ℤ) := mod_cast pow_pos (by omega : 0 < r) n; omega

/-- Distinct tower evaluation tuples yield distinct rational places. -/
theorem fullFieldEvalPlace_eq_iff (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} {a b : Fin (n + 1) → K}
    (ha : IsTowerEvalTuple r n a) (hb : IsTowerEvalTuple r n b) :
    fullFieldEvalPlace K hr a ha = fullFieldEvalPlace K hr b hb ↔ a = b := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hv {c : Fin (n + 1) → K} (hc : IsTowerEvalTuple r n c) :
      (fullFieldEvalPlace K hr c hc).valuation
        (gen K r n j - algebraMap K (fullField K r n) (c j)) < 1 :=
    ((fullFieldEvalPlace K hr c hc).evalAtRational_eq_iff_valuation_sub_lt_one
      (degree_fullFieldEvalPlace K hr c hc) _ (c j)).mp
      (evalAtRational_fullFieldEvalPlace_gen K hr c hc j)
  exact Place.eq_of_valuation_sub_lt_one (P := fullFieldEvalPlace K hr a ha) (hv ha) (h ▸ hv hb)

/-- Injectivity of `fullFieldEvalPlace` on `{a : Fin (n + 1) → K // IsTowerEvalTuple r n a}`. -/
theorem fullFieldEvalPlace_injective (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    Function.Injective (fun t : {a : Fin (n + 1) → K // IsTowerEvalTuple r n a} ↦
      fullFieldEvalPlace K hr t.val t.property) := fun _ _ h ↦
  Subtype.ext ((fullFieldEvalPlace_eq_iff K hr _ _).mp h)

/-- The finite set of full-tower splitting evaluation tuples `(a_0, ..., a_n) ∈ K^{n+1}` with
`a_0 ^ r + a_0 ≠ 0` and `a_{j+1}^r + a_{j+1} = a_j^r / (a_j^{r-1} + 1)`. -/
noncomputable def splittingTupleSet (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) : Finset (Fin (n + 1) → K) :=
  @Finset.filter (Fin (n + 1) → K) (fun a ↦ a 0 ∉ traceKernel K hr ∧
    ∀ j : Fin n, a j.succ ^ r + a j.succ = a j.castSucc ^ r / (a j.castSucc ^ (r - 1) + 1))
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `splittingTupleSet`. -/
theorem splittingTupleSet_def (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    splittingTupleSet K hr n = @Finset.filter (Fin (n + 1) → K)
      (fun a ↦ a 0 ∉ traceKernel K hr ∧ ∀ j : Fin n,
        a j.succ ^ r + a j.succ = a j.castSucc ^ r / (a j.castSucc ^ (r - 1) + 1))
      (Classical.decPred _) Finset.univ := by rw [splittingTupleSet]

@[simp] theorem mem_splittingTupleSet_iff (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) (a : Fin (n + 1) → K) :
    a ∈ splittingTupleSet K hr n ↔ a 0 ^ r + a 0 ≠ 0 ∧ ∀ j : Fin n,
      a j.succ ^ r + a j.succ = a j.castSucc ^ r / (a j.castSucc ^ (r - 1) + 1) := by
  rw [splittingTupleSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and, mem_traceKernel_iff]

private theorem pow_add_self_factor {F : Type*} [CommRing F] {r : ℕ} (hr : 1 ≤ r) (x : F) :
    x ^ r + x = x * (x ^ (r - 1) + 1) := by
  nth_rw 1 [(Nat.sub_add_cancel hr).symm]; rw [pow_succ]; ring

private theorem pow_add_self_ne_zero_of_mem_splittingTupleSet {K : Type u} [Field K] [Fintype K]
    {r : ℕ} (hr : Fintype.card K = r ^ 2) {n : ℕ} {a : Fin (n + 1) → K}
    (ha : a ∈ splittingTupleSet K hr n) (j : Fin (n + 1)) : a j ^ r + a j ≠ 0 := by
  have hr2 := two_le_of_card_eq_sq hr; have hmem := (mem_splittingTupleSet_iff K hr n a).mp ha
  suffices h : ∀ k (hk : k < n + 1), a ⟨k, hk⟩ ^ r + a ⟨k, hk⟩ ≠ 0 from h j.val j.isLt
  intro k; induction k with
  | zero => exact fun _ ↦ hmem.1
  | succ k ih =>
    intro hk; have ihk := ih (Nat.lt_of_succ_lt hk)
    rw [pow_add_self_factor (by omega), mul_ne_zero_iff] at ihk
    have hstep := hmem.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simp only [Fin.succ_mk, Fin.castSucc_mk] at hstep
    rw [hstep]; exact div_ne_zero (pow_ne_zero r ihk.1) ihk.2

/-- Every tuple in `splittingTupleSet K hr n` satisfies `IsTowerEvalTuple r n a`. -/
theorem isTowerEvalTuple_of_mem_splittingTupleSet {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} {a : Fin (n + 1) → K}
    (ha : a ∈ splittingTupleSet K hr n) : IsTowerEvalTuple r n a := by
  have hr2 := two_le_of_card_eq_sq hr
  refine (isTowerEvalTuple_iff r n a).mpr fun j ↦ ⟨?_, ((mem_splittingTupleSet_iff K hr n a).mp
    ha).2 j⟩
  have hne := pow_add_self_ne_zero_of_mem_splittingTupleSet hr ha j.castSucc
  rw [pow_add_self_factor (by omega), mul_ne_zero_iff] at hne; exact hne.2

/-- Exact cardinality of the full-tower splitting tuple set: `r ^ (n + 1) * (r - 1)`. -/
theorem card_splittingTupleSet (K : Type u) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∀ n : ℕ, (splittingTupleSet K hr n).card = r ^ (n + 1) * (r - 1)
  | 0 => by
    classical
    have hbij : (splittingTupleSet K hr 0).card = Fintype.card {x : K // x ∉ traceKernel K hr} :=
      Fintype.card_coe _ ▸ Fintype.card_congr
        { toFun := fun a ↦ ⟨a.val 0, fun hx ↦
            ((mem_splittingTupleSet_iff K hr 0 a.val).mp a.property).1
              ((mem_traceKernel_iff hr _).mp hx)⟩
          invFun := fun x ↦ ⟨fun _ ↦ x.val, (mem_splittingTupleSet_iff K hr 0 _).mpr
            ⟨fun hx ↦ x.property ((mem_traceKernel_iff hr x.val).mpr hx), fun j ↦ Fin.elim0 j⟩⟩
          left_inv := fun a ↦ Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j])
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [hbij, Fintype.card_subtype_compl, hr, card_traceKernel hr, pow_one, sq,
      Nat.mul_sub_left_distrib, mul_one]
  | n + 1 => by
    classical
    have hr2 := two_le_of_card_eq_sq hr
    obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
    have : ExpChar K p := ExpChar.prime hp
    have hK : Nat.card K = (p ^ m) ^ 2 := by rw [Nat.card_eq_fintype_card, hr, hr_eq]
    let step : K → K := fun x ↦ x ^ r / (x ^ (r - 1) + 1)
    have hstep_pow (a : splittingTupleSet K hr n) :
        (step (a.val (Fin.last n))) ^ r = step (a.val (Fin.last n)) := by
      set x := a.val (Fin.last n); have heq := pow_add_self_factor (by omega : 1 ≤ r) x
      have hne : x ^ (r - 1) + 1 ≠ 0 := (mul_ne_zero_iff.mp
        (heq ▸ pow_add_self_ne_zero_of_mem_splittingTupleSet hr a.property (Fin.last n))).2
      have hcard : x ^ (r ^ 2) = x := by rw [← hr]; exact FiniteField.pow_card x
      have hpow : (x ^ (r - 1) + 1) ^ r = x ^ (r * (r - 1)) + 1 := by
        rw [hr_eq, add_pow_expChar_pow, one_pow, ← hr_eq, ← pow_mul, mul_comm (r - 1) r]
      have hexp : r + r * (r - 1) = r ^ 2 := by
        rw [← mul_one_add, add_comm, Nat.sub_add_cancel (by omega : 1 ≤ r), sq]
      dsimp only [step]; rw [div_pow, ← pow_mul, ← sq, hcard, hpow,
        div_eq_div_iff (hpow ▸ pow_ne_zero r hne) hne, heq.symm, mul_add, mul_one,
        ← pow_add, hexp, hcard, add_comm]
    let E : ↥(splittingTupleSet K hr (n + 1)) ≃
        Σ a : ↥(splittingTupleSet K hr n), {b : K // b ^ r + b = step (a.val (Fin.last n))} :=
      { toFun := fun a' ↦
          ⟨⟨Fin.init a'.val, (mem_splittingTupleSet_iff K hr n _).mpr
            ⟨by simpa only [Fin.init, ← Fin.castSucc_zero] using
                ((mem_splittingTupleSet_iff K hr (n + 1) a'.val).mp a'.property).1,
              fun j ↦ by simpa only [Fin.init, Fin.succ_castSucc] using
                ((mem_splittingTupleSet_iff K hr (n + 1) a'.val).mp a'.property).2 j.castSucc⟩⟩,
            ⟨a'.val (Fin.last (n + 1)), by simpa only [Fin.init, Fin.succ_last, step] using
              ((mem_splittingTupleSet_iff K hr (n + 1) a'.val).mp a'.property).2 (Fin.last n)⟩⟩
        invFun := fun ⟨a, b⟩ ↦
          ⟨Fin.snoc a.val b.val, (mem_splittingTupleSet_iff K hr (n + 1) _).mpr
            ⟨by simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using
                ((mem_splittingTupleSet_iff K hr n a.val).mp a.property).1,
              Fin.lastCases (by simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
                b.property) fun j ↦ by simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using
                ((mem_splittingTupleSet_iff K hr n a.val).mp a.property).2 j⟩⟩
        left_inv := fun a' ↦ Subtype.ext (Fin.snoc_init_self a'.val)
        right_inv := fun ⟨a, b⟩ ↦ by
          dsimp only
          refine Sigma.ext (Subtype.ext (@Fin.init_snoc (n + 1) (fun _ ↦ K) b.val a.val))
            ((Subtype.heq_iff_coe_eq fun c ↦ by
              dsimp only; rw [@Fin.init_snoc (n + 1) (fun _ ↦ K)]).mpr
              (@Fin.snoc_last (n + 1) (fun _ ↦ K) b.val a.val)) }
    have hcard_fib (a : ↥(splittingTupleSet K hr n)) :
        Fintype.card {b : K // b ^ r + b = step (a.val (Fin.last n))} = r := by
      rw [← Nat.card_eq_fintype_card]; simpa only [← hr_eq] using
        TauCeti.FiniteField.natCard_pow_add_self_eq (by rw [← hr_eq]; omega) hK
          (by simpa only [← hr_eq] using hstep_pow a)
    rw [← Fintype.card_coe (splittingTupleSet K hr (n + 1)), Fintype.card_congr E,
      Fintype.card_sigma]; simp only [hcard_fib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, card_splittingTupleSet K hr n]; ring

end SplittingPlaces

end FunctionField.GarciaStichtenoth
