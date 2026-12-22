/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.FunctionField.ZetaSeries
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField

/-!
# Constant Extensions, Truncated Euler Products, and F. K. Schmidt's Theorem

This module provides the place-splitting formulas for finite constant extensions of algebraic
function fields over finite fields, truncated Euler products and the formal Euler operator
`θ(f) = T f'(T)` on `PowerSeries R`, and an elementary proof of F. K. Schmidt's theorem:
every function field `F / k` over an exact finite constant field `k` has a divisor of degree `1`.

## Main declarations

* `TauCeti.natCard_rationalPlaces_constantCompositum_finite`: the count of rational places in a
  degree-`n` constant extension equals `∑_{deg P ∣ n} deg P`.
* `TauCeti.coeff_zetaSeries_eq_coeff_prod_geomPow`: truncated Euler product identity for the
  zeta series of `F / k`.
* `TauCeti.exists_degree_one_divisor`: F. K. Schmidt's theorem.
-/

public section

open TauCeti.AlgebraicGeometry Polynomial
open scoped BigOperators IntermediateField

namespace TauCeti

/-! ### 1. Finite constant field extensions and place splitting -/

section ConstantExtensionSplitting

private lemma pow_card_pow_eq_self {k L : Type*} [Field k] [Finite k] [Field L] [Algebra k L]
    [FiniteDimensional k L] {d : ℕ} (hd : Module.finrank k L ∣ d) (x : L) :
    x ^ (Nat.card k) ^ d = x := by
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Finite L := Module.finite_of_finite k
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = (Nat.card k) ^ Module.finrank k L := by
    rw [Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
  obtain ⟨m, rfl⟩ := hd
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ← hcardL, FiniteField.pow_card, ih]

lemma finiteField_exists_constantCompositum_finrank_eq
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Normal k k' ∧ constantCompositum F k' F' = ⊤ ∧
      Module.finrank k k' = n := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar_k, a, hp, hcard_k⟩ := FiniteField.card' k
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP k p := hchar_k
  set q := Nat.card k with hq_def
  have hq_eq : q = p ^ (a : ℕ) := by rw [hq_def, Nat.card_eq_fintype_card]; exact hcard_k
  have hq2 : 2 ≤ q := by
    have := Finite.one_lt_card (α := k); omega
  have hqn_ge2 : 2 ≤ q ^ n := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  let f : k[X] := X ^ (q ^ n) - X
  obtain ⟨F', k', hfin, hnorm, hsplit, hsf, htop⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top F f
  refine ⟨F', k', hfin, hnorm, htop, ?_⟩
  let _ : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  let _ : Finite k' := Module.finite_of_finite k
  let _ : Fintype k' := Fintype.ofFinite k'
  -- The fixed points of `x ↦ x ^ (q ^ n)` in `k'` form an intermediate field over `k`.
  have hqn_pow : q ^ n = p ^ ((a : ℕ) * n) := by rw [hq_eq, ← pow_mul]
  let frob : k' →+* k' :=
    { toFun := fun x ↦ x ^ (q ^ n)
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _
      map_zero' := zero_pow (by positivity)
      map_add' := fun x y ↦ by
        rw [hqn_pow]; exact map_add (iterateFrobenius k' p ((a : ℕ) * n)) x y }
  let Kfix : IntermediateField k k' :=
    { carrier := {x : k' | x ^ (q ^ n) = x}
      mul_mem' := fun hx hy ↦ by
        change (_ * _) ^ (q ^ n) = _ * _
        rw [mul_pow, hx, hy]
      one_mem' := one_pow _
      add_mem' := fun hx hy ↦ by
        change frob (_ + _) = _ + _
        rw [map_add]; exact congrArg₂ (· + ·) hx hy
      zero_mem' := zero_pow (by positivity)
      inv_mem' := fun {x} hx ↦ by
        change x⁻¹ ^ (q ^ n) = x⁻¹
        rw [inv_pow, hx]
      algebraMap_mem' := fun c ↦ by
        change (algebraMap k k' c) ^ (q ^ n) = algebraMap k k' c
        rw [← map_pow]
        have hc : c ^ (q ^ n) = c := by
          have h1 : Module.finrank k k ∣ n := by simp
          simpa [hq_def] using pow_card_pow_eq_self (k := k) (L := k) h1 c
        rw [hc] }
  -- Every root of `f` lies in `Kfix`, so `Kfix = ⊤` because `k'` is the splitting field of `f`.
  have hKfix_top : Kfix = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin k (f.rootSet k') :=
      hsf.adjoin_rootSet.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ Kfix) ?_ (fun c ↦ Kfix.algebraMap_mem c)
      (fun _ _ _ _ ha hb ↦ Kfix.add_mem ha hb) (fun _ _ _ _ ha hb ↦ Kfix.mul_mem ha hb) hx
    intro r hr
    have hroot : Polynomial.aeval r f = 0 := (Polynomial.mem_rootSet.mp hr).2
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hroot
    exact hroot
  -- Show `f` is separable of degree `q ^ n`, so `|k'| = |roots(f)| = q ^ n`.
  have hdeg_f : f.natDegree = q ^ n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega
  have hf_deriv : f.derivative = -1 := by
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h0 : ((q ^ n : ℕ) : k) = 0 := by
      rw [hqn_pow, Nat.cast_pow]
      exact pow_eq_zero_iff (by positivity) |>.mpr (CharP.cast_eq_zero k p)
    rw [h0, Polynomial.C_0, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    rw [Polynomial.Separable, hf_deriv]
    exact ⟨0, -1, by ring⟩
  have hf'_sep : (f.map (algebraMap k k')).Separable := hf_sep.map
  have hf'_ne : f.map (algebraMap k k') ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hdeg_f' : (f.map (algebraMap k k')).natDegree = q ^ n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k k').injective, hdeg_f]
  have hroots_card : (f.map (algebraMap k k')).roots.card = q ^ n := by
    rw [← hdeg_f']
    exact Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm
  have hroots_nodup : (f.map (algebraMap k k')).roots.Nodup :=
    Polynomial.nodup_roots hf'_sep
  have hcard_k' : Fintype.card k' = q ^ n := by
    have hall : ∀ x : k', x ∈ (f.map (algebraMap k k')).roots := fun x ↦ by
      rw [Polynomial.mem_roots hf'_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      have hx : x ∈ Kfix := hKfix_top.symm ▸ IntermediateField.mem_top
      simp only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
      exact hx
    have htoFinset : (f.map (algebraMap k k')).roots.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x ↦ Multiset.mem_toFinset.mpr (hall x)
    rw [← Finset.card_univ, ← htoFinset, Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hcard_pow : Fintype.card k' = q ^ Module.finrank k k' := by
    rw [Module.card_eq_pow_finrank (K := k), hq_def, Nat.card_eq_fintype_card]
  have hpow_eq : q ^ Module.finrank k k' = q ^ n := hcard_pow.symm.trans hcard_k'
  exact Nat.pow_right_injective hq2 hpow_eq

/-- In a finite constant field extension `F' = F · k'` over finite `k` with exact constants,
the `k`-degree of the residue field of `P' | P` is `lcm(deg P, [k' : k])`. -/
theorem finrank_residueField_constantCompositum_finite
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    let _ := Place.integersAlgebraBase k P'
    Module.finrank k P'.ResidueField = Nat.lcm (P'.restrict k F).degree (Module.finrank k k') := by
  classical
  let _ : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ := Place.integersAlgebraBase k P'
  have _ := Place.isScalarTower_integersAlgebraBase k P'
  have _ := Place.isScalarTower_integers_restrict k F P'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  set P := P'.restrict k F
  let _ : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  let _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  let _ : FiniteDimensional k P'.ResidueField := Module.Finite.trans k' P'.ResidueField
  let _ : Finite P'.ResidueField := Module.finite_of_finite k
  let _ : Fintype P'.ResidueField := Fintype.ofFinite _
  let _ : Fintype k := Fintype.ofFinite k
  set d := P.degree
  set n := Module.finrank k k'
  set m := Module.finrank k P'.ResidueField
  -- Both `d` and `n` divide `m`, so `lcm d n ∣ m`.
  have hd_dvd : d ∣ m := by
    have hmul := Module.finrank_mul_finrank k P.ResidueField P'.ResidueField
    refine ⟨Module.finrank P.ResidueField P'.ResidueField, ?_⟩
    dsimp only [d, m]
    rw [Place.degree_eq_finrank, hmul]
  have hn_dvd : n ∣ m := by
    have hmul := Module.finrank_mul_finrank k k' P'.ResidueField
    exact ⟨Module.finrank k' P'.ResidueField, hmul.symm⟩
  have hlcm_dvd : Nat.lcm d n ∣ m := Nat.lcm_dvd hd_dvd hn_dvd
  -- Conversely, every element of `P'.ResidueField` is fixed by `x ↦ x ^ q ^ (lcm d n)`.
  obtain ⟨p, hchar_k, a, hp, hcard_k⟩ := FiniteField.card' k
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP k p := hchar_k
  let _ : CharP P'.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap k P'.ResidueField).injective p
  set L := Nat.lcm d n
  have hq_eq : Nat.card k = p ^ (a : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard_k
  have hqL_pow : (Nat.card k) ^ L = p ^ ((a : ℕ) * L) := by rw [hq_eq, ← pow_mul]
  have hqL_ne : (Nat.card k) ^ L ≠ 0 := pow_ne_zero L (Nat.ne_of_gt Finite.card_pos)
  let frob : P'.ResidueField →+* P'.ResidueField :=
    { toFun := fun x ↦ x ^ (Nat.card k) ^ L
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _
      map_zero' := zero_pow hqL_ne
      map_add' := fun x y ↦ by
        rw [hqL_pow]; exact map_add (iterateFrobenius P'.ResidueField p ((a : ℕ) * L)) x y }
  let Sfix : IntermediateField P.ResidueField P'.ResidueField :=
    { carrier := {x : P'.ResidueField | x ^ (Nat.card k) ^ L = x}
      mul_mem' := fun hx hy ↦ by
        change (_ * _) ^ _ = _ * _
        rw [mul_pow, hx, hy]
      one_mem' := one_pow _
      add_mem' := fun hx hy ↦ by
        change frob (_ + _) = _ + _
        rw [map_add]; exact congrArg₂ (· + ·) hx hy
      zero_mem' := zero_pow hqL_ne
      inv_mem' := fun {x} hx ↦ by
        change x⁻¹ ^ _ = x⁻¹
        rw [inv_pow, hx]
      algebraMap_mem' := fun y ↦ by
        change (algebraMap P.ResidueField P'.ResidueField y) ^ (Nat.card k) ^ L = _
        rw [← map_pow]
        have hy : y ^ (Nat.card k) ^ L = y :=
          pow_card_pow_eq_self (k := k) (L := P.ResidueField)
            (by rw [← Place.degree_eq_finrank]; exact Nat.dvd_lcm_left d n) y
        rw [hy] }
  have hSfix_top : Sfix = ⊤ := by
    rw [eq_top_iff, ← Place.adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top
      hF hex h P']
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    change (algebraMap k' P'.ResidueField c) ^ (Nat.card k) ^ L = _
    rw [← map_pow]
    have hc : c ^ (Nat.card k) ^ L = c :=
      pow_card_pow_eq_self (k := k) (L := k') (Nat.dvd_lcm_right d n) c
    rw [hc]
  -- Thus every element of `P'.ResidueField` is a root of `X ^ (q ^ L) - X`, so `m ≤ L`.
  have hq2 : 2 ≤ Nat.card k := by
    have := Finite.one_lt_card (α := k); omega
  have hL_pos : 0 < L := Nat.lcm_pos (P.one_le_degree_of_isFunctionField hF) Module.finrank_pos
  have hqL2 : 2 ≤ (Nat.card k) ^ L := by
    calc 2 ≤ Nat.card k := hq2
      _ = (Nat.card k) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.card k) ^ L := Nat.pow_le_pow_right (by omega) hL_pos
  let poly : Polynomial P'.ResidueField := X ^ ((Nat.card k) ^ L) - X
  have hdeg_poly : poly.natDegree = (Nat.card k) ^ L := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_poly; omega
  have hcard_le : Fintype.card P'.ResidueField ≤ (Nat.card k) ^ L := by
    have hroots : ∀ x : P'.ResidueField, x ∈ poly.roots := fun x ↦ by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      have hx : x ∈ Sfix := hSfix_top.symm ▸ IntermediateField.mem_top
      simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact hx
    calc Fintype.card P'.ResidueField
        = (Finset.univ : Finset P'.ResidueField).card := rfl
      _ ≤ poly.roots.toFinset.card :=
          Finset.card_le_card fun x _ ↦ Multiset.mem_toFinset.mpr (hroots x)
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ = (Nat.card k) ^ L := hdeg_poly
  have hcard_pow : Fintype.card P'.ResidueField = (Nat.card k) ^ m := by
    rw [Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
  have hm_le : m ≤ L := by
    rw [hcard_pow] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < Nat.card k)).mp hcard_le
  have hm_pos : 0 < m := Module.finrank_pos
  exact le_antisymm hm_le (Nat.le_of_dvd hm_pos hlcm_dvd)

/-- Exact place-degree formula in a finite constant extension over a finite field:
`deg P' = deg P / gcd(deg P, [k' : k])`. -/
theorem degree_of_constantCompositum_finite
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    P'.degree = (P'.restrict k F).degree /
      Nat.gcd (P'.restrict k F).degree (Module.finrank k k') := by
  let _ := Place.integersAlgebraBase k P'
  have _ := Place.isScalarTower_integersAlgebraBase k P'
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  let _ : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  have hlcm := finrank_residueField_constantCompositum_finite hF hex h P'
  have hmul := Module.finrank_mul_finrank k k' P'.ResidueField
  rw [← Place.degree_eq_finrank, hlcm] at hmul
  set d := (P'.restrict k F).degree
  set n := Module.finrank k k'
  have hgn : 0 < n := Module.finrank_pos
  have hgcd_pos : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_right d hgn
  have hkey : n * (Nat.gcd d n * P'.degree) = n * d := by
    calc n * (Nat.gcd d n * P'.degree)
        = Nat.gcd d n * (n * P'.degree) := by ring
      _ = Nat.gcd d n * Nat.lcm d n := by rw [hmul]
      _ = d * n := Nat.gcd_mul_lcm d n
      _ = n * d := mul_comm d n
  have hkey2 : Nat.gcd d n * P'.degree = d := Nat.eq_of_mul_eq_mul_left hgn hkey
  exact (Nat.div_eq_of_eq_mul_right hgcd_pos hkey2.symm).symm

/-- Exact fibre cardinality in a finite constant extension over a finite field:
`#{P' | P} = gcd(deg P, [k' : k])`. -/
theorem ncard_setOf_restrict_eq_of_constantCompositum_finite
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) (P : Place k F) :
    {P' : Place k' F' | P'.restrict k F = P}.ncard = Nat.gcd P.degree (Module.finrank k k') := by
  let _ : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hconst : ∀ P' ∈ hfin.toFinset,
      P'.degree = P.degree / Nat.gcd P.degree (Module.finrank k k') := fun P' hP' ↦ by
    have hres : P'.restrict k F = P := hfin.mem_toFinset.mp hP'
    rw [degree_of_constantCompositum_finite hF hex h P', hres]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  have hdiv_pos : 0 < P.degree / Nat.gcd P.degree (Module.finrank k k') := by
    have hdvd : Nat.gcd P.degree (Module.finrank k k') ∣ P.degree := Nat.gcd_dvd_left _ _
    have hle : Nat.gcd P.degree (Module.finrank k k') ≤ P.degree :=
      Nat.le_of_dvd (P.one_le_degree_of_isFunctionField hF) hdvd
    exact Nat.div_pos hle (Nat.gcd_pos_of_pos_right _ Module.finrank_pos)
  have hprod : Nat.gcd P.degree (Module.finrank k k') *
      (P.degree / Nat.gcd P.degree (Module.finrank k k')) = P.degree :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact Nat.eq_of_mul_eq_mul_right hdiv_pos (hsum.trans hprod.symm)

/-- Rational places of a degree-`n` constant extension `F · k'` over finite `k` are counted by
`N_1(F · k' / k') = ∑_{deg P ∣ n} deg P`. -/
theorem natCard_rationalPlaces_constantCompositum_finite
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (h : constantCompositum F k' F' = ⊤) :
    Nat.card {P' : Place k' F' | P'.degree = 1} =
      ∑ P ∈ (Place.finite_setOf_degree_le hF (Module.finrank k k')).toFinset.filter
        (fun P ↦ P.degree ∣ Module.finrank k k'), P.degree := by
  classical
  let _ : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Finite k' := Module.finite_of_finite k
  let _ : FiniteDimensional F F' := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  set n := Module.finrank k k'
  have hn_pos : 0 < n := Module.finrank_pos
  have hfin_rat : ({P' : Place k' F' | P'.degree = 1}).Finite :=
    (Place.finite_setOf_degree_le hF' 1).subset fun P' hP' ↦ le_of_eq hP'
  set S : Finset (Place k F) :=
    (Place.finite_setOf_degree_le hF n).toFinset.filter fun P ↦ P.degree ∣ n
  -- A place `P'` has degree `1` iff `(P'.restrict k F).degree ∣ n`.
  have hdeg1_iff : ∀ P' : Place k' F', P'.degree = 1 ↔ P'.restrict k F ∈ S := by
    intro P'
    rw [degree_of_constantCompositum_finite hF hex h P']
    set d := (P'.restrict k F).degree
    have hd_pos : 0 < d := (P'.restrict k F).one_le_degree_of_isFunctionField hF
    have hgcd_pos : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_right d hn_pos
    have hgcd_le : Nat.gcd d n ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d n)
    constructor
    · intro h1
      have hd_eq : d = Nat.gcd d n := by
        have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)
        rw [h1, mul_one] at hm
        exact hm.symm
      have hdvd : d ∣ n := hd_eq ▸ Nat.gcd_dvd_right d n
      exact Finset.mem_filter.mpr ⟨(Place.finite_setOf_degree_le hF n).mem_toFinset.mpr
        (Nat.le_of_dvd hn_pos hdvd), hdvd⟩
    · intro hmem
      have hdvd : d ∣ n := (Finset.mem_filter.mp hmem).2
      rw [Nat.gcd_eq_left hdvd, Nat.div_self hd_pos]
  let fibre (P : Place k F) : Finset (Place k' F') :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P).toFinset
  have hbiUnion : hfin_rat.toFinset = S.biUnion fibre := by
    ext P'
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion, fibre]
    constructor
    · intro hP'
      exact ⟨P'.restrict k F, (hdeg1_iff P').mp hP', rfl⟩
    · rintro ⟨P, hPS, hres⟩
      exact (hdeg1_iff P').mpr (hres ▸ hPS)
  have hdisj : Set.PairwiseDisjoint (S : Set (Place k F)) fibre := by
    intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P' h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_rat, hbiUnion,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hdvd : P.degree ∣ n := (Finset.mem_filter.mp hP).2
  rw [← Set.ncard_eq_toFinset_card _
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P),
    ncard_setOf_restrict_eq_of_constantCompositum_finite hF hex h P, Nat.gcd_eq_left hdvd]

end ConstantExtensionSplitting

/-! ### 2. Truncated Euler products and the formal Euler operator `θ = T d/dT` -/

section TruncatedEuler

/-- Geometric power series `1 + X^d + X^{2d} + ... = (1 - X^d)^{-1}` in `PowerSeries R`. -/
noncomputable def geomPow (R : Type*) [CommRing R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if d ∣ n then 1 else 0

lemma coeff_geomPow (R : Type*) [CommRing R] (d n : ℕ) :
    (PowerSeries.coeff n) (geomPow R d) = if d ∣ n then 1 else 0 :=
  PowerSeries.coeff_mk n _

lemma one_sub_X_pow_mul_geomPow (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    (1 - (PowerSeries.X : PowerSeries R) ^ d) * geomPow R d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_geomPow,
    PowerSeries.coeff_one]
  by_cases hlt : n < d
  · have hnot : ¬ d ≤ n := not_le.mpr hlt
    simp only [hnot, ↓reduceIte, sub_zero]
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hndvd : ¬ d ∣ n := fun h ↦ by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h; omega
      simp [hn0, hndvd]
  · have hle : d ≤ n := not_lt.mp hlt
    have hn0 : n ≠ 0 := by omega
    simp only [hle, ↓reduceIte, hn0, coeff_geomPow]
    have hdvd_iff : d ∣ n ↔ d ∣ n - d := by
      constructor
      · intro h; exact (Nat.dvd_sub_iff_left hle (dvd_refl d)).mpr h
      · intro h
        have hsum : n = (n - d) + d := (Nat.sub_add_cancel hle).symm
        rw [hsum]; exact dvd_add h (dvd_refl d)
    by_cases h : d ∣ n
    · simp [h, hdvd_iff.mp h]
    · simp [h, mt hdvd_iff.mpr h]

lemma coeff_prod_geomPow {ι : Type*}
    (S : Finset ι) (deg : ι → ℕ) (hpos : ∀ i ∈ S, 0 < deg i) (n : ℕ) :
    (PowerSeries.coeff n) (∏ i ∈ S, geomPow ℤ (deg i)) =
      (Nat.card {c : S → ℕ | ∑ i : S, c i * deg i = n} : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have huniv : ({c : (∅ : Finset ι) → ℕ | ∑ i : (∅ : Finset ι), c i * deg i = 0} :
          Set ((∅ : Finset ι) → ℕ)) = Set.univ := by
        ext c; simp
      rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_unique, Nat.cast_one]
    · simp only [hn, ↓reduceIte]
      have hemp : ({c : (∅ : Finset ι) → ℕ | ∑ i : (∅ : Finset ι), c i * deg i = n} :
          Set ((∅ : Finset ι) → ℕ)) = ∅ := by
        ext c; simp [Ne.symm hn]
      rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty, Nat.cast_zero]
  | @insert a s ha ih =>
    have hpos_a : 0 < deg a := hpos a (Finset.mem_insert_self a s)
    have hpos_s : ∀ i ∈ s, 0 < deg i := fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    have hterm : ∀ x ∈ Finset.antidiagonal n,
        (PowerSeries.coeff x.1) (geomPow ℤ (deg a)) *
          (PowerSeries.coeff x.2) (∏ i ∈ s, geomPow ℤ (deg i)) =
        if deg a ∣ x.1 then
          (Nat.card {c : s → ℕ | ∑ i : s, c i * deg i = x.2} : ℤ)
        else 0 := fun x _ ↦ by
      rw [coeff_geomPow, ih hpos_s x.2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    -- Reindex by `k = x.1 / deg a`, `0 ≤ k ≤ n / deg a`.
    have hsum_eq : ∑ x ∈ Finset.antidiagonal n,
        (if deg a ∣ x.1 then
          (Nat.card {c : s → ℕ | ∑ i : s, c i * deg i = x.2} : ℤ) else 0) =
        ∑ k ∈ Finset.range (n / deg a + 1),
          (Nat.card {c : s → ℕ | ∑ i : s, c i * deg i = n - k * deg a} : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ ↦ x.1 / deg a) ?_ ?_ ?_ ?_
      · intro x hx
        have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := Finset.mem_filter.mp hx₁
        have h2 := Finset.mem_filter.mp hx₂
        have ha1 : x₁.1 + x₁.2 = n := Finset.mem_antidiagonal.mp h1.1
        have ha2 : x₂.1 + x₂.2 = n := Finset.mem_antidiagonal.mp h2.1
        have hx1 : x₁.1 = x₁.1 / deg a * deg a := (Nat.div_mul_cancel h1.2).symm
        have hx2 : x₂.1 = x₂.1 / deg a * deg a := (Nat.div_mul_cancel h2.2).symm
        have h12 : x₁.1 = x₂.1 := by rw [hx1, hx2, heq]
        ext <;> omega
      · intro k hk
        have hkle : k * deg a ≤ n := by
          have hk' : k ≤ n / deg a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc k * deg a ≤ (n / deg a) * deg a := Nat.mul_le_mul_right _ hk'
            _ ≤ n := Nat.div_mul_le_self n (deg a)
        refine ⟨(k * deg a, n - k * deg a), ?_, Nat.mul_div_cancel k hpos_a⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), dvd_mul_left _ _⟩
      · intro x hx
        have h1 := Finset.mem_filter.mp hx
        have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp h1.1
        have hx1 : x.1 / deg a * deg a = x.1 := Nat.div_mul_cancel h1.2
        have hx2 : x.2 = n - x.1 / deg a * deg a := by omega
        rw [hx2]
    rw [hsum_eq, ← Nat.cast_sum]
    congr 1
    -- Partition `{c : insert a s → ℕ | ∑ c i * deg i = n}` by `c a = k`.
    set s' : Finset ι := insert a s with hs'_def
    have hfin_s : ∀ m : ℕ, ({c : s → ℕ | ∑ i : s, c i * deg i = m}).Finite := by
      intro m
      refine (Set.Finite.pi fun i : s ↦ Set.finite_le_nat m).subset fun c hc i _ ↦ ?_
      have hterm_le : c i * deg i ≤ m := by
        rw [← hc]
        exact Finset.single_le_sum (f := fun j : s ↦ c j * deg j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hdi : 1 ≤ deg i := hpos_s i.val i.property
      exact le_trans (Nat.le_mul_of_pos_right _ hdi) hterm_le
    have hfin_ins : ({c : s' → ℕ | ∑ i : s', c i * deg i = n}).Finite := by
      refine (Set.Finite.pi fun i : s' ↦ Set.finite_le_nat n).subset fun c hc i _ ↦ ?_
      have hterm_le : c i * deg i ≤ n := by
        rw [← hc]
        exact Finset.single_le_sum (f := fun j : s' ↦ c j * deg j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hdi : 1 ≤ deg i := hpos i.val i.property
      exact le_trans (Nat.le_mul_of_pos_right _ hdi) hterm_le
    let _ : Fintype {c : s' → ℕ | ∑ i : s', c i * deg i = n} := hfin_ins.fintype
    let F (k : Fin (n / deg a + 1)) := {c : s → ℕ | ∑ i : s, c i * deg i = n - k.val * deg a}
    let _ (k : Fin (n / deg a + 1)) : Fintype (F k) := (hfin_s (n - k.val * deg a)).fintype
    -- Bijection between `Σ k, F k` and `{c : s' → ℕ | ∑ c i * deg i = n}`.
    let toIns : (k : Fin (n / deg a + 1)) × F k →
        {c : s' → ℕ | ∑ i : s', c i * deg i = n} :=
      fun ⟨k, c⟩ ↦
        ⟨fun i ↦ if hia : i.val = a then k.val else c.val ⟨i.val,
          (Finset.mem_insert.mp i.property).resolve_left hia⟩, by
          have hkle : k.val * deg a ≤ n := by
            have hk' : k.val ≤ n / deg a := Nat.lt_succ_iff.mp k.isLt
            calc k.val * deg a ≤ (n / deg a) * deg a := Nat.mul_le_mul_right _ hk'
              _ ≤ n := Nat.div_mul_le_self n (deg a)
          have hsum_ins : ∑ i : s',
              (if hia : i.val = a then k.val else c.val ⟨i.val,
                (Finset.mem_insert.mp i.property).resolve_left hia⟩) * deg i.val =
              k.val * deg a + ∑ i : s, c.val i * deg i.val := by
            rw [Finset.univ_eq_attach]
            have h1 : ∑ i ∈ (insert a s).attach,
                (if hia : i.val = a then k.val else c.val ⟨i.val,
                  (Finset.mem_insert.mp i.property).resolve_left hia⟩) * deg i.val =
                ∑ i ∈ insert a s, (if hi : i ∈ insert a s then
                  (if hia : i = a then k.val else c.val ⟨i,
                    (Finset.mem_insert.mp hi).resolve_left hia⟩) * deg i else 0) := by
              rw [← Finset.sum_attach (insert a s)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [i.property]
            rw [h1, Finset.sum_insert ha]
            simp only [Finset.mem_insert_self, ↓reduceDIte]
            congr 1
            rw [← Finset.sum_attach s]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne : i.val ≠ a := fun heq ↦ ha (heq ▸ i.property)
            simp [Finset.mem_insert_of_mem i.property, hne]
          change ∑ i : s', (if hia : i.val = a then k.val else c.val ⟨i.val,
            (Finset.mem_insert.mp i.property).resolve_left hia⟩) * deg i.val = n
          rw [hsum_ins, c.property]
          omega⟩
    have hbij : Function.Bijective toIns := by
      constructor
      · rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ heq
        have hfun := congrArg Subtype.val heq
        have hk : k₁ = k₂ := Fin.ext <| by
          have h := congrFun hfun ⟨a, Finset.mem_insert_self a s⟩
          simpa [toIns] using h
        subst hk
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
        have hne : i.val ≠ a := fun h ↦ ha (h ▸ i.property)
        have h := congrFun hfun ⟨i.val, Finset.mem_insert_of_mem i.property⟩
        simpa [toIns, hne] using h
      · intro ⟨c, hc⟩
        have hsplit : c ⟨a, Finset.mem_insert_self a s⟩ * deg a +
            ∑ i : s, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ * deg i.val = n := by
          have hc' : ∑ i : s', c i * deg i.val = n := hc
          rw [← hc']
          have h1 : ∑ i ∈ s'.attach, c i * deg i.val =
              ∑ i ∈ insert a s, if hi : i ∈ insert a s then c ⟨i, hi⟩ * deg i else 0 := by
            rw [← Finset.sum_attach s']
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
          conv_rhs => rw [Finset.univ_eq_attach, h1, Finset.sum_insert ha]
          simp only [Finset.mem_insert_self, ↓reduceDIte]
          congr 1
          rw [Finset.univ_eq_attach, ← Finset.sum_attach s]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Finset.mem_insert_of_mem i.property]
        have hka_lt : c ⟨a, Finset.mem_insert_self a s⟩ < n / deg a + 1 := by
          rw [Nat.lt_succ_iff]
          exact (Nat.le_div_iff_mul_le hpos_a).mpr (by omega)
        let k : Fin (n / deg a + 1) := ⟨c ⟨a, Finset.mem_insert_self a s⟩, hka_lt⟩
        let c' : F k := ⟨fun i ↦ c ⟨i.val, Finset.mem_insert_of_mem i.property⟩, by
          change ∑ i : s, c ⟨i.val, Finset.mem_insert_of_mem i.property⟩ * deg i.val =
            n - c ⟨a, Finset.mem_insert_self a s⟩ * deg a
          omega⟩
        refine ⟨⟨k, c'⟩, Subtype.ext (funext fun i ↦ ?_)⟩
        dsimp only [toIns, k, c']
        split_ifs with hia
        · congr 1; exact Subtype.ext hia.symm
        · rfl
    calc ∑ k ∈ Finset.range (n / deg a + 1),
            Nat.card {c : s → ℕ | ∑ i : s, c i * deg i = n - k * deg a}
        = ∑ k : Fin (n / deg a + 1), Fintype.card (F k) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Fintype.card_eq_nat_card]
      _ = Fintype.card ((k : Fin (n / deg a + 1)) × F k) := (Fintype.card_sigma).symm
      _ = Fintype.card {c : s' → ℕ | ∑ i : s', c i * deg i = n} :=
          Fintype.card_congr (Equiv.ofBijective toIns hbij)
      _ = Nat.card {c : s' → ℕ | ∑ i : s', c i * deg i = n} := Fintype.card_eq_nat_card

/-- Truncated Euler product for `zetaSeries`: for any `N` and `n ≤ N`, `[T^n] Z_{F/k}(T)` equals
`[T^n] ∏_{deg P ≤ N} (1 - T^{deg P})^{-1}`. -/
private lemma weilDivisor_coeff_sum {α ι : Type*} (t : Finset ι) (f : ι → WeilDivisor α)
    (Q : α) : (∑ i ∈ t, f i).coeff Q = ∑ i ∈ t, (f i).coeff Q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a t ha ih => simp [Finset.sum_insert ha, WeilDivisor.coeff_add, ih]

theorem coeff_zetaSeries_eq_coeff_prod_geomPow
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (N : ℕ) {n : ℕ} (hn : n ≤ N) :
    (PowerSeries.coeff n) (zetaSeries k F) =
      (PowerSeries.coeff n)
        (∏ P ∈ (Place.finite_setOf_degree_le hF N).toFinset, geomPow ℤ P.degree) := by
  classical
  set S := (Place.finite_setOf_degree_le hF N).toFinset
  rw [coeff_prod_geomPow S (fun P ↦ P.degree)
    (fun P _ ↦ P.one_le_degree_of_isFunctionField hF) n, coeff_zetaSeries,
    Divisor.effectiveDivisorCount_def]
  congr 1
  -- Bijection between `effectiveDivisorsOfDegree k F n` and `{c : S → ℕ | ∑ c P * deg P = n}`.
  let toDiv : {c : S → ℕ | ∑ P : S, c P * P.val.degree = n} →
      Divisor.effectiveDivisorsOfDegree k F n :=
    fun ⟨c, hc⟩ ↦
      ⟨∑ P : S, (c P : ℤ) • WeilDivisor.ofPoint P.val,
        by
          intro Q
          change (0 : ℤ) ≤ (∑ P : S, (c P : ℤ) • WeilDivisor.ofPoint P.val).coeff Q
          rw [weilDivisor_coeff_sum]
          refine Finset.sum_nonneg fun P _ ↦ ?_
          rw [WeilDivisor.coeff_zsmul]
          by_cases hQP : Q = P.val
          · subst hQP; rw [WeilDivisor.coeff_ofPoint_self, mul_one]; exact Nat.cast_nonneg _
          · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero],
        by
          rw [map_sum]
          have hterm : ∀ P : S,
              Divisor.degree ((c P : ℤ) • WeilDivisor.ofPoint P.val) =
                ((c P * P.val.degree : ℕ) : ℤ) := fun P ↦ by
            rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, Nat.cast_mul]
          have hc' : ∑ P : S, c P * P.val.degree = n := hc
          simp_rw [hterm, ← Nat.cast_sum, hc']⟩
  refine (Nat.card_congr (Equiv.ofBijective toDiv ⟨?_, ?_⟩)).symm
  · intro ⟨c₁, _⟩ ⟨c₂, _⟩ heq
    have hD := congrArg Subtype.val heq
    apply Subtype.ext; ext P
    have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff P.val) hD
    simp only [toDiv, weilDivisor_coeff_sum, WeilDivisor.coeff_zsmul] at hcoeff
    have h1 : ∀ c : S → ℕ,
        ∑ Q : S, (c Q : ℤ) * (WeilDivisor.ofPoint Q.val).coeff P.val = (c P : ℤ) := fun c ↦ by
      rw [Finset.sum_eq_single P]
      · rw [WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro Q _ hQP
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hQP (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ P) h
    rw [h1 c₁, h1 c₂] at hcoeff
    exact_mod_cast hcoeff
  · intro ⟨D, hDnn, hDdeg⟩
    have hsupp_sub : D.support ⊆ S := by
      intro P hP
      have hPpos : 1 ≤ D P := by
        have h1 : 0 ≤ D P := hDnn P
        have h2 : D P ≠ 0 := WeilDivisor.mem_support_iff.mp hP
        omega
      have hle : D P * (P.degree : ℤ) ≤ Divisor.degree D := by
        rw [Divisor.degree_eq_sum_support]
        exact Finset.single_le_sum (fun Q _ ↦ mul_nonneg (hDnn Q) (Nat.cast_nonneg _)) hP
      have hPdeg_le : P.degree ≤ N := by
        have : (P.degree : ℤ) ≤ n := by nlinarith
        omega
      exact (Place.finite_setOf_degree_le hF N).mem_toFinset.mpr hPdeg_le
    let c : S → ℕ := fun P ↦ (D P.val).toNat
    have hc_sum : ∑ P : S, c P * P.val.degree = n := by
      have hint : ((∑ P : S, c P * P.val.degree : ℕ) : ℤ) = (n : ℤ) := by
        rw [← hDdeg, Divisor.degree_eq_sum_support, Nat.cast_sum]
        have h1 : ∑ P : S, ((c P * P.val.degree : ℕ) : ℤ) =
            ∑ P ∈ S, D P * (P.degree : ℤ) := by
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Nat.cast_mul, Int.toNat_of_nonneg (hDnn P.val)]
        rw [h1]
        symm
        refine Finset.sum_subset hsupp_sub fun P _ hnot ↦ ?_
        have h0 : D P = 0 := not_not.mp (mt WeilDivisor.mem_support_iff.mpr hnot)
        rw [h0, zero_mul]
      exact_mod_cast hint
    refine ⟨⟨c, hc_sum⟩, Subtype.ext ?_⟩
    ext Q
    change (∑ P : S, (c P : ℤ) • WeilDivisor.ofPoint P.val).coeff Q = D.coeff Q
    rw [weilDivisor_coeff_sum]
    by_cases hQ : Q ∈ S
    · rw [Finset.sum_eq_single (⟨Q, hQ⟩ : S)]
      · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        exact Int.toNat_of_nonneg (hDnn Q)
      · intro P _ hPQ
        rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hPQ (Subtype.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hQ0 : D.coeff Q = 0 :=
        not_not.mp (mt WeilDivisor.mem_support_iff.mpr fun hm ↦ hQ (hsupp_sub hm))
      rw [hQ0]
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      have hne : Q ≠ P.val := fun h ↦ hQ (h ▸ P.property)
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

/-- Formal Euler operator `θ(f) = T f'(T)` on `PowerSeries R`, with `[T^n] θ(f) = n [T^n] f`. -/
noncomputable def eulerOp (R : Type*) [CommRing R] : PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ (n : R) * (PowerSeries.coeff n) f
  map_add' f g := by ext n; simp [PowerSeries.coeff_mk, mul_add]
  map_smul' r f := by ext n; simp [PowerSeries.coeff_mk]; ring

lemma coeff_eulerOp {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    (PowerSeries.coeff n) (eulerOp R f) = (n : R) * (PowerSeries.coeff n) f := by
  change (PowerSeries.coeff n) (PowerSeries.mk fun m ↦ (m : R) * (PowerSeries.coeff m) f) = _
  exact PowerSeries.coeff_mk n _

lemma eulerOp_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    eulerOp R (f * g) = eulerOp R f * g + f * eulerOp R g := by
  ext n
  rw [map_add, coeff_eulerOp, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  rw [coeff_eulerOp, coeff_eulerOp, ← hadd, Nat.cast_add]
  ring

lemma eulerOp_prod_mul_prod_inv {R ι : Type*} [CommRing R]
    (s : Finset ι) (f g : ι → PowerSeries R) (hinv : ∀ i ∈ s, f i * g i = 1) :
    eulerOp R (∏ i ∈ s, f i) * (∏ i ∈ s, g i) = ∑ i ∈ s, eulerOp R (f i) * g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, mul_one]
    ext n; rw [coeff_eulerOp, PowerSeries.coeff_one, map_zero]
    split_ifs with hn
    · simp [hn]
    · simp
  | @insert a s ha ih =>
    have hinv_a : f a * g a = 1 := hinv a (Finset.mem_insert_self a s)
    have hinv_s : ∀ i ∈ s, f i * g i = 1 := fun i hi ↦ hinv i (Finset.mem_insert_of_mem hi)
    have hprod_inv : (∏ i ∈ s, f i) * (∏ i ∈ s, g i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hinv_s
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, eulerOp_mul, add_mul]
    have h1 : eulerOp R (f a) * (∏ i ∈ s, f i) * (g a * ∏ i ∈ s, g i) =
        eulerOp R (f a) * g a := by
      calc eulerOp R (f a) * (∏ i ∈ s, f i) * (g a * ∏ i ∈ s, g i)
          = (eulerOp R (f a) * g a) * ((∏ i ∈ s, f i) * (∏ i ∈ s, g i)) := by ring
        _ = eulerOp R (f a) * g a := by rw [hprod_inv, mul_one]
    have h2 : f a * eulerOp R (∏ i ∈ s, f i) * (g a * ∏ i ∈ s, g i) =
        ∑ i ∈ s, eulerOp R (f i) * g i := by
      calc f a * eulerOp R (∏ i ∈ s, f i) * (g a * ∏ i ∈ s, g i)
          = (f a * g a) * (eulerOp R (∏ i ∈ s, f i) * (∏ i ∈ s, g i)) := by ring
        _ = ∑ i ∈ s, eulerOp R (f i) * g i := by rw [hinv_a, one_mul, ih hinv_s]
    rw [h1, h2]

lemma eulerOp_one_sub_C_mul_X_mul_geom {R : Type*} [CommRing R] (a : R) :
    eulerOp R (1 - PowerSeries.C a * PowerSeries.X) * (PowerSeries.mk fun n ↦ a ^ n) =
      -PowerSeries.mk fun n ↦ if n = 0 then 0 else a ^ n := by
  ext n
  have h1 : eulerOp R (1 - PowerSeries.C a * PowerSeries.X) = -PowerSeries.C a * PowerSeries.X := by
    ext m
    rw [coeff_eulerOp, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | m <;> simp
  rw [h1, neg_mul, neg_mul, map_neg, map_neg, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [PowerSeries.coeff_zero_X_mul]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']

lemma eulerOp_one_sub_X_pow_mul_geomPow {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) :
    eulerOp R (1 - (PowerSeries.X : PowerSeries R) ^ d) * geomPow R d =
      -PowerSeries.mk fun n ↦ if 0 < n ∧ d ∣ n then (d : R) else 0 := by
  ext n
  have h1 : eulerOp R (1 - (PowerSeries.X : PowerSeries R) ^ d) =
      -PowerSeries.C (d : R) * (PowerSeries.X : PowerSeries R) ^ d := by
    ext m
    rw [coeff_eulerOp, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hm : m = d
    · have h0 : d ≠ 0 := by omega
      rw [hm]; simp [h0]
    · by_cases hm0 : m = 0
      · have hne : 0 ≠ d := by omega
        rw [hm0]; simp [hne]
      · simp [hm, hm0]
  rw [h1, neg_mul, neg_mul, map_neg, map_neg, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', coeff_geomPow, PowerSeries.coeff_mk]
  by_cases hle : d ≤ n
  · have hpos : 0 < n := by omega
    have hdvd_iff : d ∣ n ↔ d ∣ n - d := by
      constructor
      · intro h; exact (Nat.dvd_sub_iff_left hle (dvd_refl d)).mpr h
      · intro h; rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl d)
    by_cases h : d ∣ n
    · simp [hle, hpos, h, hdvd_iff.mp h]
    · simp [hle, hpos, h, mt hdvd_iff.mpr h]
  · have hndvd : ¬ (0 < n ∧ d ∣ n) := by
      rintro ⟨hpos, hdvd⟩; exact hle (Nat.le_of_dvd hpos hdvd)
    simp [hle, hndvd]

lemma coeff_eulerOp_mul_inv_eq_of_coeff_eq {R : Type*} [CommRing R]
    {A B Ainv Binv : PowerSeries R} (hA : A * Ainv = 1) (hB : B * Binv = 1)
    {N : ℕ} (heq : ∀ m ≤ N, (PowerSeries.coeff m) A = (PowerSeries.coeff m) B) :
    ∀ m ≤ N, (PowerSeries.coeff m) (eulerOp R A * Ainv) =
      (PowerSeries.coeff m) (eulerOp R B * Binv) := by
  have hsub0 : ∀ m ≤ N, (PowerSeries.coeff m) (A - B) = 0 := fun m hm ↦ by
    rw [map_sub, heq m hm, sub_self]
  have hinv_eq : ∀ m ≤ N, (PowerSeries.coeff m) Ainv = (PowerSeries.coeff m) Binv := fun m hm ↦ by
    have hdiff : Ainv - Binv = -Ainv * Binv * (A - B) := by
      calc Ainv - Binv = Ainv * 1 - 1 * Binv := by rw [mul_one, one_mul]
        _ = Ainv * (B * Binv) - (A * Ainv) * Binv := by rw [hA, hB]
        _ = -Ainv * Binv * (A - B) := by ring
    have h0 : (PowerSeries.coeff m) (Ainv - Binv) = 0 := by
      rw [hdiff, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      rw [hsub0 x.2 (by omega), mul_zero]
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  rw [coeff_eulerOp, coeff_eulerOp, heq x.1 (by omega), hinv_eq x.2 (by omega)]

end TruncatedEuler

/-! ### 3. F. K. Schmidt's theorem: existence of a divisor of degree 1 -/

section FKSchmidt

/-- **F. K. Schmidt's theorem** (Stichtenoth, Corollary 5.1.11): every algebraic function field
`F / k` over an exact finite constant field `k` has a divisor of degree `1`. -/
theorem exists_degree_one_divisor
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1 := by
  classical
  -- Let `δ` be the least positive divisor degree of `F / k`.
  have hex_pos : ∃ d : ℕ, 0 < d ∧ ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) := by
    obtain ⟨P⟩ := Place.nonempty hF
    exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF, WeilDivisor.ofPoint P,
      Divisor.degree_ofPoint P⟩
  let δ : ℕ := Nat.find hex_pos
  have hδ_spec : 0 < δ ∧ ∃ D : Divisor k F, Divisor.degree D = (δ : ℤ) := Nat.find_spec hex_pos
  have hδ_pos : 0 < δ := hδ_spec.1
  obtain ⟨D₀, hD₀⟩ := hδ_spec.2
  -- Every divisor degree is divisible by `δ`.
  have hδ_dvd_deg : ∀ D : Divisor k F, (δ : ℤ) ∣ Divisor.degree D := by
    intro D
    by_contra hndvd
    set r : ℤ := Divisor.degree D % (δ : ℤ)
    have hr_pos : 0 < r := by
      have hge : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hne : r ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
      omega
    have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let D' : Divisor k F := D - (Divisor.degree D / (δ : ℤ)) • D₀
    have hD'_deg : Divisor.degree D' = r := by
      simp only [D', map_sub, Divisor.degree_zsmul, hD₀]
      have hdiv := Int.mul_ediv_add_emod (Divisor.degree D) (δ : ℤ)
      linarith
    have hmin := Nat.find_min hex_pos (m := r.toNat) (by omega)
    exact hmin ⟨by omega, D', by rw [hD'_deg, Int.toNat_of_nonneg (by omega)]⟩
  have hδ_dvd_place : ∀ P : Place k F, δ ∣ P.degree := fun P ↦ by
    have h := hδ_dvd_deg (WeilDivisor.ofPoint P)
    rw [Divisor.degree_ofPoint] at h
    exact_mod_cast h
  -- If `δ = 1`, we are done. Suppose for contradiction `2 ≤ δ`.
  by_cases hδ1 : δ = 1
  · exact ⟨D₀, by rw [hD₀, hδ1, Nat.cast_one]⟩
  have hδ2 : 2 ≤ δ := by omega
  -- Form the degree-`δ` constant field extension `F_δ = F · k_δ`.
  obtain ⟨Fδ, kδ, hfin_kδ, _, htop, hfinrank_δ⟩ :=
    finiteField_exists_constantCompositum_finrank_eq (k := k) (F := F) hδ_pos
  let _ : FiniteDimensional k kδ := hfin_kδ
  let _ : FiniteDimensional F Fδ := finiteDimensional_of_constantCompositum_eq_top (k := k) htop
  let _ : Algebra.IsSeparable k kδ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Finite kδ := Module.finite_of_finite k
  have hFδ : IsFunctionField kδ Fδ := hF.of_constantCompositum_eq_top htop
  have hexδ : IsIntegrallyClosedIn kδ Fδ :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex htop
  have hgδ : genus kδ Fδ = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex htop
  set q := Nat.card k with hq_def
  have hq2 : 2 ≤ q := by have := Finite.one_lt_card (α := k); omega
  have hqδ_card : Nat.card kδ = q ^ δ := by
    let _ : Fintype k := Fintype.ofFinite k
    let _ : Fintype kδ := Fintype.ofFinite kδ
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k), hfinrank_δ, hq_def,
      Nat.card_eq_fintype_card]
  -- Every place `P` of `F/k` splits into `δ` places of `Fδ/kδ`, each of degree `P.degree / δ`.
  have hdeg_split : ∀ P' : Place kδ Fδ, P'.degree = (P'.restrict k F).degree / δ := fun P' ↦ by
    rw [degree_of_constantCompositum_finite hF hex htop P', hfinrank_δ,
      Nat.gcd_eq_right (hδ_dvd_place _)]
  have hfibre_split : ∀ P : Place k F, {P' : Place kδ Fδ | P'.restrict k F = P}.ncard = δ :=
    fun P ↦ by
      rw [ncard_setOf_restrict_eq_of_constantCompositum_finite hF hex htop P, hfinrank_δ,
        Nat.gcd_eq_right (hδ_dvd_place P)]
  -- `Fδ / kδ` HAS a divisor of degree `1` (lift each place in `D₀.support` to one place above it).
  have hD₁δ : ∃ D₁ : Divisor kδ Fδ, Divisor.degree D₁ = 1 := by
    have hsurj : ∀ P : Place k F, ∃ P' : Place kδ Fδ, P'.restrict k F = P := fun P ↦ by
      have hne : ({P' : Place kδ Fδ | P'.restrict k F = P}).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [hfibre_split P]; omega)
      exact hne
    let lift (P : Place k F) : Place kδ Fδ := (hsurj P).choose
    let D₁ : Divisor kδ Fδ := ∑ P ∈ D₀.support, (D₀ P) • WeilDivisor.ofPoint (lift P)
    refine ⟨D₁, ?_⟩
    have hmul : (δ : ℤ) * Divisor.degree D₁ = (δ : ℤ) := by
      simp only [D₁, map_sum, Divisor.degree_zsmul, Divisor.degree_ofPoint, Finset.mul_sum]
      calc ∑ P ∈ D₀.support, (δ : ℤ) * (D₀ P * ((lift P).degree : ℤ))
          = ∑ P ∈ D₀.support, D₀ P * ((δ * (lift P).degree : ℕ) : ℤ) := by
              refine Finset.sum_congr rfl fun P _ ↦ ?_; rw [Nat.cast_mul]; ring
        _ = ∑ P ∈ D₀.support, D₀ P * (P.degree : ℤ) := by
              refine Finset.sum_congr rfl fun P _ ↦ ?_
              have hres : (lift P).restrict k F = P := (hsurj P).choose_spec
              rw [hdeg_split (lift P), hres, Nat.mul_div_cancel' (hδ_dvd_place P)]
        _ = Divisor.degree D₀ := (Divisor.degree_eq_sum_support D₀).symm
        _ = (δ : ℤ) := hD₀
    exact mul_left_cancel₀ (by omega : (δ : ℤ) ≠ 0) (by simpa using hmul)
  -- Define `Z₀(U) = ∑_m A_{δ m}(F / k) U^m` and show `zetaSeries kδ Fδ = Z₀ ^ δ`.
  let Z₀ : PowerSeries ℤ :=
    PowerSeries.mk fun m ↦ (Divisor.effectiveDivisorCount k F (δ * m) : ℤ)
  have hZδ_eq : zetaSeries kδ Fδ = Z₀ ^ δ := by
    ext m
    set S' := (Place.finite_setOf_degree_le hFδ m).toFinset
    set S := (Place.finite_setOf_degree_le hF (δ * m)).toFinset
    -- Step A: `coeff m (zetaSeries kδ Fδ) = coeff m (∏_{P ∈ S} geomPow (P.degree / δ)) ^ δ`.
    have hLHS : (PowerSeries.coeff m) (zetaSeries kδ Fδ) =
        (PowerSeries.coeff m) ((∏ P ∈ S, geomPow ℤ (P.degree / δ)) ^ δ) := by
      rw [coeff_zetaSeries_eq_coeff_prod_geomPow hFδ m le_rfl]
      let fib (P : Place k F) : Finset (Place kδ Fδ) :=
        (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF htop P).toFinset
      have hS'_eq : S' = S.biUnion fib := by
        ext P'
        simp only [S', S, fib, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion]
        constructor
        · intro hle
          refine ⟨P'.restrict k F, ?_, rfl⟩
          have hdvd := hδ_dvd_place (P'.restrict k F)
          have heq : δ * P'.degree = (P'.restrict k F).degree := by
            rw [hdeg_split P', Nat.mul_div_cancel' hdvd]
          rw [← heq]; exact Nat.mul_le_mul_left δ hle
        · rintro ⟨P, hPle, hres⟩
          rw [hdeg_split P', hres]
          exact Nat.div_le_of_le_mul hPle
      have hdisj : Set.PairwiseDisjoint (S : Set (Place k F)) fib := by
        intro P₁ _ P₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro P' h1 h2
        rw [Set.Finite.mem_toFinset] at h1 h2
        exact hne (h1.symm.trans h2)
      have hprod_eq : ∏ P' ∈ S', geomPow ℤ P'.degree =
          (∏ P ∈ S, geomPow ℤ (P.degree / δ)) ^ δ := by
        rw [hS'_eq, Finset.prod_biUnion hdisj, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun P _ ↦ ?_
        have hconst : ∀ P' ∈ fib P, geomPow ℤ P'.degree = geomPow ℤ (P.degree / δ) :=
          fun P' hP' ↦ by
            have hres : P'.restrict k F = P :=
              (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF htop P)
                |>.mem_toFinset.mp
                hP'
            rw [hdeg_split P', hres]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const,
          ← Set.ncard_eq_toFinset_card _
            (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF htop P),
          hfibre_split P]
      rw [hprod_eq]
    -- Step B: `∏_{P ∈ S} geomPow (P.degree / δ)` agrees with `Z₀` through degree `m`.
    have hZ₀_agree : ∀ j ≤ m,
        (PowerSeries.coeff j) Z₀ =
          (PowerSeries.coeff j) (∏ P ∈ S, geomPow ℤ (P.degree / δ)) := fun j hj ↦ by
      have hpos : ∀ P ∈ S, 0 < P.degree / δ := fun P _ ↦
        Nat.div_pos (Nat.le_of_dvd (P.one_le_degree_of_isFunctionField hF) (hδ_dvd_place P)) hδ_pos
      rw [PowerSeries.coeff_mk, coeff_prod_geomPow S (fun P ↦ P.degree / δ) hpos j]
      have hF_tr := coeff_zetaSeries_eq_coeff_prod_geomPow hF (δ * m) (Nat.mul_le_mul_left δ hj)
      rw [coeff_zetaSeries, coeff_prod_geomPow S (fun P ↦ P.degree)
        (fun P _ ↦ P.one_le_degree_of_isFunctionField hF) (δ * j)] at hF_tr
      rw [hF_tr]
      congr 1
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      congr 1
      ext c
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hc
        have h1 : δ * ∑ P : S, c P * (P.val.degree / δ) = ∑ P : S, c P * P.val.degree := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← mul_assoc, mul_comm δ (c P), mul_assoc, Nat.mul_div_cancel' (hδ_dvd_place P.val)]
        exact Nat.eq_of_mul_eq_mul_left hδ_pos (h1.trans hc)
      · intro hc
        calc ∑ P : S, c P * P.val.degree
            = ∑ P : S, δ * (c P * (P.val.degree / δ)) := by
                refine Finset.sum_congr rfl fun P _ ↦ ?_
                rw [← mul_assoc, mul_comm δ (c P), mul_assoc,
                  Nat.mul_div_cancel' (hδ_dvd_place P.val)]
          _ = δ * ∑ P : S, c P * (P.val.degree / δ) := (Finset.mul_sum ..).symm
          _ = δ * j := by rw [hc]
    -- Step C: two power series agreeing through degree `m` have equal `δ`-th power at degree `m`.
    have hpow_agree : ∀ (A B : PowerSeries ℤ) (r : ℕ),
        (∀ j ≤ m, (PowerSeries.coeff j) A = (PowerSeries.coeff j) B) →
        ∀ j ≤ m, (PowerSeries.coeff j) (A ^ r) = (PowerSeries.coeff j) (B ^ r) := by
      intro A B r hab
      induction r with
      | zero => intro j _; simp
      | succ r ih =>
        intro j hj
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hadd : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
        rw [ih x.1 (by omega), hab x.2 (by omega)]
    rw [hLHS]
    exact hpow_agree _ _ δ (fun j hj ↦ (hZ₀_agree j hj).symm) m le_rfl
  -- Compute `(q - 1) * A_{δ r}(F / k) = h_F * (q^{δ r + 1 - g} - 1)` for `δ r ≥ 2 g - 1`.
  have hAr_formula : ∀ r : ℕ, 2 * (genus k F : ℤ) - 1 ≤ ((δ * r : ℕ) : ℤ) →
      ((q : ℤ) - 1) * (Divisor.effectiveDivisorCount k F (δ * r) : ℤ) =
        (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ (δ * r + 1 - genus k F) - 1) := by
    intro r hr
    have hnat := Divisor.card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex (δ * r)
    have _ := Divisor.finite_degreeClass_eq hF ((δ * r : ℕ) : ℤ)
    let _ := Fintype.ofFinite
      {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = ((δ * r : ℕ) : ℤ)}
    rw [finsum_eq_sum_of_fintype] at hnat
    have hconst : ∀ c : {c : (Place.orderSystem hF).ClassGroup //
        Divisor.degreeClass hF c = ((δ * r : ℕ) : ℤ)},
        q ^ Divisor.classDim hF c.val - 1 = q ^ (δ * r + 1 - genus k F) - 1 := fun c ↦ by
      obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.val
      have hDdeg : Divisor.degree D = ((δ * r : ℕ) : ℤ) := by
        rw [← Divisor.degreeClass_divisorClass hF D, hD, c.property]
      have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hF hex (hDdeg ▸ hr)
      rw [hDdeg] at hdim
      have hdim_nat : Divisor.dim D = δ * r + 1 - genus k F := by omega
      rw [← hD, Divisor.classDim_divisorClass, hdim_nat]
    rw [Finset.sum_congr rfl fun c _ ↦ hconst c, Finset.sum_const, smul_eq_mul] at hnat
    -- Bijection `Cl^0(F) ≃ Cl^{δ r}(F)` via `+ r • [D₀]`.
    let eCl : ↥(Divisor.degreeClass hF).ker ≃
        {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = ((δ * r : ℕ) : ℤ)} :=
      { toFun := fun c₀ ↦ ⟨c₀.val + (r : ℤ) • (Place.orderSystem hF).divisorClass D₀, by
          rw [map_add, AddMonoidHom.mem_ker.mp c₀.property, zero_add, map_zsmul,
            Divisor.degreeClass_divisorClass, hD₀, smul_eq_mul, Nat.cast_mul, mul_comm]⟩
        invFun := fun c ↦ ⟨c.val - (r : ℤ) • (Place.orderSystem hF).divisorClass D₀, by
          rw [AddMonoidHom.mem_ker, map_sub, c.property, map_zsmul,
            Divisor.degreeClass_divisorClass, hD₀, smul_eq_mul, Nat.cast_mul, mul_comm, sub_self]⟩
        left_inv := fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)
        right_inv := fun _ ↦ Subtype.ext (sub_add_cancel _ _) }
    have hcard_cl : Fintype.card {c : (Place.orderSystem hF).ClassGroup //
        Divisor.degreeClass hF c = ((δ * r : ℕ) : ℤ)} = Divisor.classNumber hF := by
      rw [Fintype.card_eq_nat_card, Divisor.classNumber_def, ← Nat.card_congr eCl]
    rw [Finset.card_univ, hcard_cl] at hnat
    have hq1 : 1 ≤ q := by omega
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Int.natCast_sub hq1,
      Int.natCast_sub (Nat.one_le_pow _ _ hq1), Nat.cast_pow, Nat.cast_one] at hcast
  -- Show `P₀ = (1 - U)(1 - q^δ U) Z₀` vanishes above degree `2 * g + 2`, so it is a polynomial.
  let S₀ : PowerSeries ℤ := (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * Z₀
  let P₀ : PowerSeries ℤ := (1 - PowerSeries.X) * S₀
  have hS₀_succ : ∀ m : ℕ, (PowerSeries.coeff (m + 1)) S₀ =
      (Divisor.effectiveDivisorCount k F (δ * (m + 1)) : ℤ) -
        (q : ℤ) ^ δ * (Divisor.effectiveDivisorCount k F (δ * m) : ℤ) := fun m ↦ by
    dsimp only [S₀]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hP₀_succ : ∀ m : ℕ, (PowerSeries.coeff (m + 1)) P₀ =
      (PowerSeries.coeff (m + 1)) S₀ - (PowerSeries.coeff m) S₀ := fun m ↦ by
    dsimp only [P₀]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
  -- Compute `(q - 1) * [U^{m+1}] S₀ = h_F * (q^δ - 1)` for `δ m ≥ 2 g - 1`.
  have hS₀_const : ∀ m : ℕ, 2 * (genus k F : ℤ) - 1 ≤ ((δ * m : ℕ) : ℤ) →
      ((q : ℤ) - 1) * (PowerSeries.coeff (m + 1)) S₀ =
        (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ δ - 1) := by
    intro m hm
    have hm1 : 2 * (genus k F : ℤ) - 1 ≤ ((δ * (m + 1) : ℕ) : ℤ) := by
      have : δ * m ≤ δ * (m + 1) := Nat.mul_le_mul_left δ (Nat.le_succ m)
      omega
    have h1 := hAr_formula (m + 1) hm1
    have h0 := hAr_formula m hm
    have hexp : δ * (m + 1) + 1 - genus k F = δ + (δ * m + 1 - genus k F) := by
      have hge : genus k F ≤ δ * m + 1 := by omega
      have hmul_add : δ * (m + 1) = δ + δ * m := by ring
      omega
    rw [hexp, pow_add] at h1
    rw [hS₀_succ m]
    linear_combination h1 - (q : ℤ) ^ δ * h0
  set M : ℕ := 2 * genus k F + 2
  have hP₀_zero : ∀ m : ℕ, M < m → (PowerSeries.coeff m) P₀ = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn_ge : 2 * (genus k F : ℤ) - 1 ≤ ((δ * n : ℕ) : ℤ) := by
      have : n ≤ δ * n := Nat.le_mul_of_pos_left n hδ_pos
      omega
    have hn1_ge : 2 * (genus k F : ℤ) - 1 ≤ ((δ * (n - 1) : ℕ) : ℤ) := by
      have : n - 1 ≤ δ * (n - 1) := Nat.le_mul_of_pos_left (n - 1) hδ_pos
      omega
    have hc1 := hS₀_const n hn_ge
    have hc0 := hS₀_const (n - 1) hn1_ge
    rw [show n - 1 + 1 = n by omega] at hc0
    rw [hP₀_succ n]
    exact mul_left_cancel₀ (by omega : (q : ℤ) - 1 ≠ 0) (by linear_combination hc1 - hc0)
  let Q : ℤ[X] := ∑ i ∈ Finset.range (M + 1), Polynomial.monomial i ((PowerSeries.coeff i) P₀)
  have hQ_coe : (Q : PowerSeries ℤ) = P₀ := by
    ext m
    rw [Polynomial.coeff_coe, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff]
    split_ifs with hm
    · rfl
    · exact (hP₀_zero m (not_le.mp hm)).symm
  -- Telescoping evaluation: `Q.eval 1 = [U^M] S₀`, so `(q - 1) * Q.eval 1 = h_F * (q^δ - 1) > 0`.
  have hsum_tel : ∀ N : ℕ,
      ∑ i ∈ Finset.range (N + 1), (PowerSeries.coeff i) P₀ = (PowerSeries.coeff N) S₀ := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton]
      dsimp only [P₀]
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hP₀_succ N]; ring
  have hQ_eval1 : Q.eval 1 = (PowerSeries.coeff M) S₀ := by
    rw [← hsum_tel M]
    change Polynomial.evalRingHom 1 Q = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.eval_monomial]
  have hQ1_ne : Q.eval 1 ≠ 0 := by
    have hM_pred : 2 * (genus k F : ℤ) - 1 ≤ ((δ * (M - 1) : ℕ) : ℤ) := by
      have : M - 1 ≤ δ * (M - 1) := Nat.le_mul_of_pos_left (M - 1) hδ_pos
      omega
    have hval := hS₀_const (M - 1) hM_pred
    rw [show M - 1 + 1 = M by omega, ← hQ_eval1] at hval
    have hh_pos : 0 < Divisor.classNumber hF := Divisor.classNumber_pos hF
    have hqδ_gt1 : (1 : ℤ) < (q : ℤ) ^ δ := by
      have : 1 < q ^ δ := by
        calc 1 < q := by omega
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ δ := Nat.pow_le_pow_right (by omega) hδ_pos
      exact_mod_cast this
    intro h0
    rw [h0, mul_zero] at hval
    have hpos : (0 : ℤ) < (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ δ - 1) :=
      mul_pos (by exact_mod_cast hh_pos) (by omega)
    omega
  -- Compare polynomial identity `((1 - X)(1 - q^δ X))^{δ - 1} L_{Fδ} = Q ^ δ` at `X = 1`!
  let fac : ℤ[X] := (1 - X) * (1 - C ((q : ℤ) ^ δ) * X)
  have hfac_coe : (fac : PowerSeries ℤ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) := by
    simp only [fac, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_C]
  have hpoly_eq : fac ^ (δ - 1) * zetaPolynomial kδ Fδ = Q ^ δ := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow,
      coe_zetaPolynomial hFδ hD₁δ, clearedZetaSeries_def, hqδ_card, Nat.cast_pow,
      hZδ_eq, hfac_coe, hQ_coe]
    have hP₀_def : P₀ =
        (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * Z₀ := by
      dsimp only [P₀, S₀]; ring
    conv_rhs => rw [hP₀_def, mul_pow]
    calc ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X)) ^ (δ - 1) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * Z₀ ^ δ)
        = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X)) ^
            ((δ - 1) + 1) * Z₀ ^ δ := by rw [pow_succ]; ring
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X)) ^ δ *
            Z₀ ^ δ := by rw [Nat.sub_add_cancel hδ_pos]
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hpoly_eq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, fac, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_mul,
    zero_pow (by omega : δ - 1 ≠ 0)] at heval
  exact False.elim (pow_ne_zero δ hQ1_ne heval.symm)

end FKSchmidt

end TauCeti
