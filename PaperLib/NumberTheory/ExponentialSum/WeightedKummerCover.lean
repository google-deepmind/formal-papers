module

public import PaperLib.NumberTheory.ExponentialSum.WeightedLSeries
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.NumberTheory.LSeries.MonicPolynomial

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Weighted Kummer Function-Field Covers and Local Fibre Trace Decomposition

This module analyzes the Kummer function-field cover
$y^d = \prod_{a \in A} (X - a)^{e(a)}$ over $\mathbb{F}_p(X)$ ($d = \mathrm{ord}(\chi)$),
establishing the local fibre trace-sum decomposition across unramified and ramified finite places
via intermediate unramified/totally-ramified tower splitting, together with exact constant-field
closure when $\gcd(d, \gcd_{a \in A} e(a)) = 1$.

## Main declarations

- `ZMod.IsWeightedKummerCover`: Kummer extension predicate over `RatFunc (ZMod p)` for
  $y^{\mathrm{ord}(\chi)} = \prod_{a \in A} (X - a)^{e(a)}$.
- `ZMod.weightedKummerRamRoot`, `ZMod.weightedKummerRamRoot_def`,
  `ZMod.norm_weightedKummerRamRoot_eq_one`: unit-circle ramification eigenvalues at $P_{a_0}$ for
  $a_0 \in A$.
- `ZMod.kummer_weighted_finite_place_trace_sum`: finite-place trace-sum identity decomposing the
  additive trace sum on $K$ into `TauCeti.Polynomial.lSeriesPowerSum` of the additive
  next-coefficient weight and `weightedMixedWeight` over nontrivial powers of $\chi$, plus the
  unit-circle ramification powers.
- `ZMod.isIntegrallyClosedIn_of_weighted_kummer`: exact constant-field closure
  `IsIntegrallyClosedIn (ZMod p) K` under $\gcd(d, \gcd_{a \in A} e(a)) = 1$.

## References

* Zhixiong Chen, Ana I. Gómez, Domingo Gómez-Pérez, Andrew Tirkel, *Correlation, Linear
  Complexity, Maximum order Complexity on Families of binary Sequences*, arXiv:2107.11840 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ZMod

/-! ### 2. Character orders, finite-field root counting, and residue norms -/

section CharacterOrderAndResidues

variable {p : ℕ} [Fact p.Prime]

private lemma prime_dvd_finset_prod {R : Type*} [CommRing R] {q : R} (hq : Prime q)
    {ι : Type*} (s : Finset ι) (f : ι → R) (hdvd : q ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, q ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hq.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨b, hb, hqb⟩ := ih h2; exact ⟨b, mem_insert_of_mem hb, hqb⟩

private lemma mulChar_pow_card_units_eq_one (χ : MulChar (ZMod p) ℂ) : χ ^ (p - 1) = 1 := by
  ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow]
  have hu : u ^ (p - 1) = 1 := by
    have h := pow_card_eq_one (x := u); rwa [Fintype.card_units, ZMod.card] at h
  rw [show (u : ZMod p) ^ (p - 1) = 1 by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one],
    map_one]

private lemma orderOf_mulChar_dvd (χ : MulChar (ZMod p) ℂ) : orderOf χ ∣ p - 1 :=
  orderOf_dvd_of_pow_eq_one (mulChar_pow_card_units_eq_one χ)

private lemma orderOf_mulChar_pos (χ : MulChar (ZMod p) ℂ) : 0 < orderOf χ :=
  orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt, mulChar_pow_card_units_eq_one χ⟩)

private lemma two_le_orderOf_mulChar {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) : 2 ≤ orderOf χ := by
  have := orderOf_mulChar_pos χ
  have : orderOf χ ≠ 1 := fun h ↦ hχ (orderOf_eq_one_iff.mp h)
  omega

private lemma orderOf_mulChar_lt_prime (χ : MulChar (ZMod p) ℂ) : orderOf χ < p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) (orderOf_mulChar_dvd χ); omega

private lemma orderOf_mulChar_cast_ne_zero (χ : MulChar (ZMod p) ℂ) :
    ((orderOf χ : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ (orderOf_mulChar_lt_prime χ).not_ge
  (Nat.le_of_dvd (orderOf_mulChar_pos χ) ((natCast_eq_zero_iff _ p).mp h0))

private lemma norm_mulChar_apply_of_ne_zero (χ : MulChar (ZMod p) ℂ) {u : ZMod p}
    (hu : u ≠ 0) : ‖χ u‖ = 1 := by
  have hd := orderOf_mulChar_pos χ
  have hpow : (χ u) ^ orderOf χ = 1 := by
    rw [← MulChar.pow_apply' χ hd.ne' u, pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]
  have hnorm : ‖χ u‖ ^ orderOf χ = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hnorm
  · exact (one_lt_pow₀ hgt hd.ne').ne' hnorm

private lemma exists_nat_pow_eq_of_generator {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (v : G) : ∃ r : ℕ, g ^ r = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
  exact ⟨(k % (orderOf g : ℤ)).toNat, by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
      (by exact_mod_cast (orderOf_pos g).ne')), zpow_mod_orderOf]⟩

private lemma mulChar_eq_one_iff_pow_div_eq_one (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ) :
    χ (u : ZMod p) = 1 ↔ u ^ ((p - 1) / orderOf χ) = 1 := by
  set d := orderOf χ; have hd_dvd := orderOf_mulChar_dvd χ
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd hp1_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hp1_pos)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ZMod.card]
  obtain ⟨m, rfl⟩ := exists_nat_pow_eq_of_generator hg u
  have hχg_ord : orderOf (χ.toUnitHom g) = d := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one <| Units.ext <| by
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one]
      have h1 := congrArg (fun ψ : MulChar (ZMod p) ℂ ↦ ψ g) (pow_orderOf_eq_one χ)
      rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h1)
    (orderOf_dvd_of_pow_eq_one <| MulChar.ext fun v ↦ by
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
      obtain ⟨r, rfl⟩ := exists_nat_pow_eq_of_generator hg v
      have h1 := congrArg Units.val (pow_orderOf_eq_one (χ.toUnitHom g))
      rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, Units.val_one] at h1
      rw [Units.val_pow_eq_pow_val, map_pow, ← pow_mul, mul_comm, pow_mul, h1, one_pow])
  have hL : χ ((g ^ m : (ZMod p)ˣ) : ZMod p) = 1 ↔ d ∣ m := by
    rw [show (χ ((g ^ m : (ZMod p)ˣ) : ZMod p) = 1) ↔ (χ.toUnitHom g) ^ m = 1 by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_pow_eq_pow_val,
        map_pow, MulChar.coe_toUnitHom], ← orderOf_dvd_iff_pow_eq_one, hχg_ord]
  have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hR : (g ^ m) ^ ((p - 1) / d) = 1 ↔ d ∣ m := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg_ord]
    exact ⟨fun h ↦ (Nat.mul_dvd_mul_iff_right hdiv_pos).mp (by rwa [hmul]),
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, mul_assoc, mul_comm t, ← mul_assoc, hmul]⟩⟩
  exact hL.trans hR.symm

private lemma card_pow_eq_of_isCyclic {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidableEq G] {d : ℕ} (hdvd : d ∣ Fintype.card G) (u : G) :
    (univ.filter fun z : G ↦ z ^ d = u).card = if u ^ (Fintype.card G / d) = 1 then d else 0 := by
  classical set N := Fintype.card G; have hN : Nat.card G = N := Nat.card_eq_fintype_card
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hker_card : (univ.filter fun z : G ↦ z ^ d = 1).card = d := by
    have hc := IsCyclic.card_powMonoidHom_ker (G := G) d
    rw [hN, Nat.gcd_eq_right hdvd, Nat.card_eq_fintype_card] at hc
    exact (Fintype.card_subtype _).symm.trans hc
  have heq_sub : (powMonoidHom d : G →* G).range = (powMonoidHom (N / d) : G →* G).ker := by
    refine Subgroup.eq_of_le_of_card_ge (fun x ⟨z, hz⟩ ↦ by
      change x ^ (N / d) = 1; rw [← hz]; change (z ^ d) ^ (N / d) = 1
      rw [← pow_mul, hmul]; exact pow_card_eq_one) ?_
    have hr := IsCyclic.card_powMonoidHom_range (G := G) d
    have hk := IsCyclic.card_powMonoidHom_ker (G := G) (N / d)
    rw [hN, Nat.gcd_eq_right hdvd] at hr
    rw [hN, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)] at hk; rw [hr, hk]
  split_ifs with hu
  · obtain ⟨z₀, hz₀⟩ := (heq_sub ▸ hu : u ∈ (powMonoidHom d : G →* G).range)
    change z₀ ^ d = u at hz₀
    rw [show (univ.filter fun z : G ↦ z ^ d = u) =
        (univ.filter fun w : G ↦ w ^ d = 1).image (z₀ * ·) by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨z₀⁻¹ * z, by rw [mul_pow, inv_pow, hz₀, h, inv_mul_cancel],
        mul_inv_cancel_left z₀ z⟩, fun ⟨w, hw, h⟩ ↦ h ▸ by rw [mul_pow, hz₀, hw, mul_one]⟩,
      card_image_of_injective _ (mul_right_injective z₀), hker_card]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z _ hzd ↦ hu <| by rw [← hzd, ← pow_mul, hmul]; exact pow_card_eq_one

private lemma nat_geom_sum_mul {a : ℕ} (n : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ i ∈ range n, a ^ i) = a ^ n - 1 := by
  have hz : ((a : ℤ) - 1) * (∑ i ∈ range n, (a : ℤ) ^ i) = (a : ℤ) ^ n - 1 := by
    rw [mul_comm]; exact geom_sum_mul (a : ℤ) n
  zify [ha, Nat.one_le_pow n a ha]; exact_mod_cast hz

private lemma roots_card_factor_in_splittingField {L E : Type*} [Field L] [Field E] [Algebra L E]
    [Finite L] {qL k : ℕ} (hqL_gt : 1 < qL) (hk : 0 < k) (hqL : Nat.card L = qL)
    (hE_fin : Module.finrank L E = k) [IsSplittingField L E (X ^ (qL ^ k) - X : L[X])]
    {γ : L[X]} (hγ_irr : Irreducible γ) (hγ_mon : γ.Monic) :
    (γ.map (algebraMap L E)).roots.card = if γ.natDegree ∣ k then γ.natDegree else 0 := by
  let instFintypeL : Fintype L := Fintype.ofFinite L; split_ifs with hdvd
  · have hFact : Fact (Irreducible γ) := ⟨hγ_irr⟩
    have hFinAR : FiniteDimensional L (AdjoinRoot γ) :=
      (AdjoinRoot.powerBasis hγ_mon.ne_zero).finite
    have hFiniteAR : Finite (AdjoinRoot γ) := Module.finite_of_finite L
    let instFintypeAR : Fintype (AdjoinRoot γ) := Fintype.ofFinite (AdjoinRoot γ)
    have hcard_AR : Nat.card (AdjoinRoot γ) = qL ^ γ.natDegree := by
      have h := Module.card_eq_pow_finrank (K := L) (V := AdjoinRoot γ)
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hqL,
        (AdjoinRoot.powerBasis hγ_mon.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim hγ_mon.ne_zero] at h
    have hpow_it : ∀ m, (AdjoinRoot.root γ) ^ (qL ^ (γ.natDegree * m)) = AdjoinRoot.root γ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, pow_mul, ih]
        simpa [← Nat.card_eq_fintype_card, hcard_AR] using FiniteField.pow_card (AdjoinRoot.root γ)
    obtain ⟨m, hm⟩ := hdvd
    have hroot_γ : aeval (AdjoinRoot.root γ) γ = 0 := by
      rw [aeval_def]; exact AdjoinRoot.eval₂_root γ
    have hdvd_sp : γ ∣ X ^ (qL ^ k) - X := by
      rw [minpoly.eq_of_irreducible_of_monic hγ_irr hroot_γ hγ_mon]
      exact minpoly.dvd L _ (by rw [map_sub, aeval_X_pow, aeval_X, hm, hpow_it m, sub_self])
    have hne : ((X ^ (qL ^ k) - X : L[X]).map (algebraMap L E)) ≠ 0 := fun h0 ↦ by
      have h := congrArg natDegree ((Polynomial.map_eq_zero_iff (algebraMap L E).injective).mp h0)
      have hgt := one_lt_pow₀ hqL_gt hk.ne'
      rw [natDegree_X_pow_sub_X hgt, natDegree_zero] at h; omega
    have hsp := (IsSplittingField.splits E (X ^ (qL ^ k) - X : L[X])).of_dvd hne (map_dvd _ hdvd_sp)
    rw [← hsp.natDegree_eq_card_roots, hγ_mon.natDegree_map]
  · by_contra hne0
    obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne0)
    rw [mem_roots (hγ_mon.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def] at hα
    have hfin : Module.finrank L L⟮α⟯ = γ.natDegree := by
      rw [IntermediateField.adjoin.finrank ⟨γ, hγ_mon, hα⟩,
        ← minpoly.eq_of_irreducible_of_monic hγ_irr hα hγ_mon]
    exact hdvd ⟨Module.finrank L⟮α⟯ E, hE_fin.symm.trans
      ((Module.finrank_mul_finrank L L⟮α⟯ E).symm.trans (by rw [hfin]))⟩

private lemma sum_natDegree_factors_X_pow_sub_C {L : Type*} [Field L] [Finite L] [DecidableEq L]
    [Algebra (ZMod p) L] (χ : MulChar (ZMod p) ℂ) {c : L} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) :
    let d := orderOf χ
    (∑ γ ∈ (UniqueFactorizationMonoid.normalizedFactors (X ^ d - C c : L[X])).toFinset,
        if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 d, (((χ ^ j) (Algebra.norm (ZMod p) c)) : ℂ) ^ k := by
  classical intro d; have hd_pos := orderOf_mulChar_pos χ; have hd_dvd := orderOf_mulChar_dvd χ
  have hdL : (d : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) L)]
    exact (_root_.map_ne_zero _).mpr (orderOf_mulChar_cast_ne_zero χ)
  set qL := Nat.card L; have hqL_gt : 1 < qL := Finite.one_lt_card
  set E := (X ^ (qL ^ k) - X : L[X]).SplittingField
  obtain ⟨hE_card, hE_fin, _⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hk
    (inferInstance : IsSplittingField L E (X ^ (qL ^ k) - X : L[X]))
  have hFiniteE : Finite E := Nat.finite_of_card_ne_zero (by rw [hE_card]; positivity)
  let instFintypeL : Fintype L := Fintype.ofFinite L
  let instFintypeE : Fintype E := Fintype.ofFinite E
  set P : L[X] := X ^ d - C c; have hsep : P.Separable := separable_X_pow_sub_C c hdL hc
  have hP_mon : P.Monic := monic_X_pow_sub_C c hd_pos.ne'
  set S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have hP_prod : ∏ γ ∈ S, γ = P := by
    rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP_mon.ne_zero).mp
        hsep.squarefree), Multiset.map_id',
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hP_mon.ne_zero, hP_mon.normalize_eq_self]
  have hsum_nat : (∑ γ ∈ S, if γ.natDegree ∣ k then γ.natDegree else 0) =
      (P.map (algebraMap L E)).roots.card := by
    have hmap : P.map (algebraMap L E) = ∏ γ ∈ S, γ.map (algebraMap L E) := by
      rw [← hP_prod, Polynomial.map_prod]
    rw [hmap, roots_prod _ _ (by rw [← hmap]; exact (hP_mon.map _).ne_zero),
      Multiset.card_bind, sum_eq_multiset_sum]
    change (S.val.map fun γ ↦ if γ.natDegree ∣ k then γ.natDegree else 0).sum = _
    congr 1; refine Multiset.map_congr rfl fun γ hγ ↦ ?_
    obtain ⟨hγ_irr, hγ_mon, _⟩ :=
      (Polynomial.mem_normalizedFactors_iff hP_mon.ne_zero).mp (Multiset.mem_toFinset.mp hγ)
    exact (roots_card_factor_in_splittingField hqL_gt hk rfl hE_fin hγ_irr hγ_mon).symm
  set cE : E := algebraMap L E c; have hcE_ne : cE ≠ 0 := (_root_.map_ne_zero _).mpr hc
  let instDecE : DecidableEq E := Classical.decEq E
  have hroots_card : (P.map (algebraMap L E)).roots.card =
      (univ.filter fun z : Eˣ ↦ z ^ d = Units.mk0 cE hcE_ne).card := by
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]
    have hiff : ∀ z : E, z ∈ (P.map (algebraMap L E)).roots.toFinset ↔ z ^ d = cE := fun z ↦ by
      rw [Multiset.mem_toFinset, mem_roots (hP_mon.map _).ne_zero,
        show P.map (algebraMap L E) = X ^ d - C cE by simp [P, cE], IsRoot.def]; simp [sub_eq_zero]
    refine card_nbij (fun z : E ↦ if hz : z = 0 then 1 else Units.mk0 z hz)
      (fun z hz ↦ by
        rw [mem_coe, hiff] at hz
        have hzne : z ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz, h0, zero_pow hd_pos.ne'])
        simp only [hzne, ↓reduceDIte, mem_coe, mem_filter, mem_univ, true_and]
        exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz))
      (fun z₁ hz₁ z₂ hz₂ heq ↦ by
        rw [mem_coe, hiff] at hz₁ hz₂
        have h1 : z₁ ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz₁, h0, zero_pow hd_pos.ne'])
        have h2 : z₂ ≠ 0 := fun h0 ↦ hcE_ne (by rw [← hz₂, h0, zero_pow hd_pos.ne'])
        simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Units.val heq)
      (fun u hu ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
        exact ⟨u, mem_coe.mpr ((hiff u).mpr
          (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu)), by simp [u.ne_zero]⟩)
  have hcard_Eu : Fintype.card Eˣ = qL ^ k - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hE_card]
  have hqL_eq : qL = p ^ Module.finrank (ZMod p) L := by
    rw [show qL = Fintype.card L from Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  have hp1_dvd : p - 1 ∣ qL - 1 := ⟨∑ i ∈ range (Module.finrank (ZMod p) L), p ^ i,
    hqL_eq ▸ (nat_geom_sum_mul _ (Fact.out : p.Prime).one_le).symm⟩
  have hgeom_k := (nat_geom_sum_mul k hqL_gt.le).symm
  rw [card_pow_eq_of_isCyclic (by rw [hcard_Eu]; exact hd_dvd.trans (hp1_dvd.trans ⟨_, hgeom_k⟩))]
    at hroots_card
  set u₀ : ZMod p := Algebra.norm (ZMod p) c
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hmap := congrArg (algebraMap (ZMod p) L) h0
    rw [map_zero, FiniteField.algebraMap_norm_eq_pow] at hmap; exact pow_ne_zero _ hc hmap
  set u₀u : (ZMod p)ˣ := Units.mk0 u₀ hu₀_ne
  have hpow_equiv : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 ↔ (χ u₀) ^ k = 1 := by
    have hdiv_eq : (qL ^ k - 1) / d =
        ((qL - 1) / (p - 1)) * (∑ i ∈ range k, qL ^ i) * ((p - 1) / d) := by
      have h1 : d * (((qL - 1) / (p - 1)) * (∑ i ∈ range k, qL ^ i) * ((p - 1) / d)) =
          qL ^ k - 1 := by
        calc _ = (d * ((p - 1) / d)) * ((qL - 1) / (p - 1)) * (∑ i ∈ range k, qL ^ i) := by ring
          _ = (qL - 1) * (∑ i ∈ range k, qL ^ i) := by
              rw [Nat.mul_div_cancel' hd_dvd, Nat.mul_div_cancel' hp1_dvd]
          _ = qL ^ k - 1 := hgeom_k.symm
      rw [← h1, Nat.mul_div_cancel_left _ hd_pos]
    have hnormL : algebraMap (ZMod p) L u₀ = c ^ ((qL - 1) / (p - 1)) := by
      simpa [← Nat.card_eq_fintype_card, ZMod.card, qL, u₀] using
        FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (K' := L) (x := c)
    have hc_pow : ∀ i : ℕ, c ^ (qL ^ i) = c := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, pow_mul, ih]; simpa [← Nat.card_eq_fintype_card] using FiniteField.pow_card c
    have hpow_geom : c ^ (∑ i ∈ range k, qL ^ i) = c ^ k := by
      rw [← prod_pow_eq_pow_sum, prod_congr rfl fun i _ ↦ hc_pow i]; simp
    have hpow_cE : cE ^ ((qL ^ k - 1) / d) =
        algebraMap (ZMod p) E (((u₀u ^ k) ^ ((p - 1) / d) : (ZMod p)ˣ) : ZMod p) := by
      rw [show cE = algebraMap L E c from rfl, ← map_pow,
        show c ^ ((qL ^ k - 1) / d) =
          algebraMap (ZMod p) L (((u₀u ^ k) ^ ((p - 1) / d) : (ZMod p)ˣ) : ZMod p) by
          calc c ^ ((qL ^ k - 1) / d)
              = (c ^ (∑ i ∈ range k, qL ^ i)) ^ (((qL - 1) / (p - 1)) * ((p - 1) / d)) := by
                  rw [hdiv_eq, ← pow_mul]; congr 1; ring
            _ = (c ^ ((qL - 1) / (p - 1))) ^ (k * ((p - 1) / d)) := by
                  rw [hpow_geom, ← pow_mul, ← pow_mul]; congr 1; ring
            _ = _ := by rw [← hnormL, ← map_pow]; simp [u₀u, pow_mul],
        ← IsScalarTower.algebraMap_apply (ZMod p) L E]
    have h1 : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 ↔
        (u₀u ^ k) ^ ((p - 1) / d) = 1 := by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, hcard_Eu, hpow_cE,
        Units.ext_iff, Units.val_one, ← map_one (algebraMap (ZMod p) E)]
      exact (algebraMap (ZMod p) E).injective.eq_iff
    rw [h1, ← mulChar_eq_one_iff_pow_div_eq_one χ (u₀u ^ k)]; simp [u₀u, map_pow]
  rw [show (∑ γ ∈ S, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0) =
      ((∑ γ ∈ S, if γ.natDegree ∣ k then γ.natDegree else 0 : ℕ) : ℂ) by
      push_cast; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, hsum_nat, hroots_card,
    show ((if (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 then d else 0 : ℕ) : ℂ) =
      if (χ u₀) ^ k = 1 then (d : ℂ) else 0 by
      by_cases h : (Units.mk0 cE hcE_ne) ^ (Fintype.card Eˣ / d) = 1 <;>
        [simp [h, hpow_equiv.mp h]; simp [h, mt hpow_equiv.mpr h]]]
  have hζ_pow : ((χ u₀) ^ k) ^ d = 1 := by
    rw [← pow_mul, mul_comm k d, pow_mul]
    have h := congrArg (fun ψ : MulChar (ZMod p) ℂ ↦ ψ u₀) (pow_orderOf_eq_one χ)
    rw [MulChar.pow_apply' χ hd_pos.ne' u₀, MulChar.one_apply (isUnit_iff_ne_zero.mpr hu₀_ne)] at h
    rw [h, one_pow]
  have hgeom_c : (∑ j ∈ range d, ((χ u₀) ^ k) ^ j) = if (χ u₀) ^ k = 1 then (d : ℂ) else 0 := by
    split_ifs with h1
    · rw [h1]; simp
    · have h := geom_sum_mul ((χ u₀) ^ k) d; rw [hζ_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)
  rw [← hgeom_c, show range d = insert 0 (Ico 1 d) by ext j; simp; omega,
    sum_insert (by simp), pow_zero]
  congr 1; refine sum_congr rfl fun j hj ↦ ?_
  have hjne : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
  rw [← pow_mul, mul_comm k j, pow_mul, ← MulChar.pow_apply' χ hjne u₀]

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma ord_adicOfIrreducible_X_sub_C_prod_pow (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    {a₀ : ZMod p} (ha₀ : a₀ ∈ A) :
    (Place.adicOfIrreducible (irreducible_X_sub_C a₀)).ord
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a))) = (e a₀ : ℤ) := by
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
  rw [map_prod, P₀.ord_prod A fun a _ ↦ RatFunc.algebraMap_ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero a))]
  rw [sum_eq_single a₀ (fun a _ hne ↦ by
    rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ (fun hass ↦ by
        have hev := congrArg (eval a)
          (eq_of_monic_of_associated (monic_X_sub_C a₀) (monic_X_sub_C a) hass)
        simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
        exact hne hev), mul_zero]) (fun h ↦ absurd ha₀ h)]
  rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    Place.ord_adicOfIrreducible_X_sub_C_self a₀, mul_one]

private noncomputable def placeTraceEval {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) (x : K) : ZMod p :=
  let _ := Classical.propDecidable
  if hx : x ∈ P.integers then
    Algebra.trace (ZMod p) P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩)
  else 0

private lemma placeTraceEval_of_mem_integers {K : Type*} [Field K] [Algebra (ZMod p) K]
    {P : Place (ZMod p) K} {x : K} (hx : x ∈ P.integers) :
    placeTraceEval P x =
      Algebra.trace (ZMod p) P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
  simp only [placeTraceEval, hx, ↓reduceDIte]

private lemma placeTraceEval_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (hqm : q.Monic) (c : ZMod p) :
    placeTraceEval (Place.adicOfIrreducible hq) (RatFunc.C c * RatFunc.X) = c * (-q.nextCoeff) := by
  have hX : (RatFunc.C c * RatFunc.X : RatFunc (ZMod p)) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c * X) := by rw [map_mul]; rfl
  have hmem : (RatFunc.C c * RatFunc.X : RatFunc (ZMod p)) ∈
      (Place.adicOfIrreducible hq).integers := hX ▸ algebraMap_mem_integers_adicOfIrreducible hq _
  rw [placeTraceEval_of_mem_integers hmem]; revert hmem; rw [Place.adicOfIrreducible_def hq]
  intro hmem
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨RatFunc.C c * RatFunc.X, hmem⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (C c * X) by
      rw [Place.algebraMap_residueField]; congr 1; apply Subtype.ext
      exact hX.trans (IsScalarTower.algebraMap_apply (ZMod p)[X] P.integers _ (C c * X)),
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.trace_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.trace_eq_of_algEquiv]
  change Algebra.trace (ZMod p) (AdjoinRoot q) (AdjoinRoot.mk q (C c * X)) = c * (-q.nextCoeff)
  rw [show AdjoinRoot.mk q (C c * X) = c • AdjoinRoot.root q by
      rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl,
    map_smul, smul_eq_mul]; congr 1
  have hFact : Fact (Irreducible q) := ⟨hq⟩
  have hpb := (AdjoinRoot.powerBasis hq.ne_zero).trace_gen_eq_nextCoeff_minpoly
  change Algebra.trace (ZMod p) (AdjoinRoot q) (AdjoinRoot.root q) =
    -(minpoly (ZMod p) (AdjoinRoot.root q)).nextCoeff at hpb
  rw [hpb, (minpoly.eq_of_irreducible_of_monic hq
    (by rw [aeval_def]; exact AdjoinRoot.eval₂_root q) hqm).symm]

private lemma norm_residue_prod_pow_X_sub_C_adicOfIrreducible {q : (ZMod p)[X]}
    (hq : Irreducible q) (hqm : q.Monic) (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    (hf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a)) ∈
      (Place.adicOfIrreducible hq).integers) :
    Algebra.norm (ZMod p) (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨_, hf⟩) =
      (-1 : ZMod p) ^ ((∑ a ∈ A, e a) * q.natDegree) * ∏ a ∈ A, (q.eval a) ^ (e a) := by
  revert hf; rw [Place.adicOfIrreducible_def hq]; intro hf
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hf⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (∏ a ∈ A, (X - C a) ^ (e a)) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm (ZMod p) (AdjoinRoot.mk q (∏ a ∈ A, (X - C a) ^ (e a))) = _
  rw [map_prod, map_prod]; have hFact : Fact (Irreducible q) := ⟨hq⟩
  have hfr : Module.finrank (ZMod p) (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim hq.ne_zero]
  have heach : ∀ a : ZMod p, Algebra.norm (ZMod p) (AdjoinRoot.mk q ((X - C a) ^ (e a))) =
      (-1 : ZMod p) ^ (e a * q.natDegree) * (q.eval a) ^ (e a) := fun a ↦ by
    rw [map_pow, map_pow, show AdjoinRoot.mk q (X - C a) =
        algebraMap (ZMod p) (AdjoinRoot q) (-1) * (AdjoinRoot.of q a - AdjoinRoot.root q) by
        rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring,
      map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm a,
      mul_pow, ← pow_mul, mul_comm q.natDegree (e a)]
  rw [prod_congr rfl fun a _ ↦ heach a, prod_mul_distrib, prod_pow_eq_pow_sum, sum_mul]

private lemma placeTraceEval_algebraMap_restrict {F K : Type*} [Field F] [Field K]
    [Algebra (ZMod p) F] [Algebra (ZMod p) K] [Algebra F K] [IsScalarTower (ZMod p) F K]
    [Algebra.IsIntegral F K] (Q : Place (ZMod p) K)
    [FiniteDimensional (ZMod p) (Q.restrict (ZMod p) F).ResidueField]
    [FiniteDimensional (Q.restrict (ZMod p) F).ResidueField Q.ResidueField]
    {x : F} (hx : x ∈ (Q.restrict (ZMod p) F).integers) :
    placeTraceEval Q (algebraMap F K x) =
      (Place.relativeDegree (ZMod p) F Q : ZMod p) * placeTraceEval (Q.restrict (ZMod p) F) x := by
  set P := Q.restrict (ZMod p) F
  have hx' := (Place.mem_integers_restrict_iff (ZMod p) F Q x).mp hx
  rw [placeTraceEval_of_mem_integers hx', placeTraceEval_of_mem_integers hx]
  have hst : IsScalarTower (ZMod p) P.ResidueField Q.ResidueField := .of_algebraMap_eq fun c ↦ by
    simpa using (Place.algebraMap_residueField_algebraMap (k := ZMod p) (k' := ZMod p)
      (F := F) (F' := K) Q c).symm
  have hres : IsLocalRing.residue Q.integers ⟨algebraMap F K x, hx'⟩ =
      algebraMap P.ResidueField Q.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
    rw [show (⟨algebraMap F K x, hx'⟩ : Q.integers) = algebraMap P.integers Q.integers ⟨x, hx⟩ from
      rfl, ← IsLocalRing.ResidueField.algebraMap_residue]
  rw [hres, ← Algebra.trace_trace (R := ZMod p) (S := P.ResidueField) (T := Q.ResidueField),
    Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul, ← Place.relativeDegree_def]

private lemma placeTraceEval_smul {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) (a : ZMod p) {x : K} (hx : x ∈ P.integers) :
    placeTraceEval P (algebraMap (ZMod p) K a * x) = a * placeTraceEval P x := by
  have hmem := mul_mem (Place.algebraMap_mem_integers P a) hx
  rw [placeTraceEval_of_mem_integers hmem, placeTraceEval_of_mem_integers hx,
    show IsLocalRing.residue P.integers ⟨algebraMap (ZMod p) K a * x, hmem⟩ =
      a • IsLocalRing.residue P.integers ⟨x, hx⟩ by
      rw [Algebra.smul_def, Place.algebraMap_residueField, ← map_mul]; rfl,
    map_smul, smul_eq_mul]

end CharacterOrderAndResidues

/-! ### 3. Kummer cover local fibre trace-sum decomposition -/

section WeightedKummerFibre

variable {p : ℕ} [Fact p.Prime]

/-- Kummer extension predicate over `RatFunc (ZMod p)` for
$y^{\mathrm{ord}(\chi)} = \prod_{a \in A} (X - a)^{e(a)}$. -/
structure IsWeightedKummerCover (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    (y : K) : Prop where
  gen : (RatFunc (ZMod p))⟮y⟯ = ⊤
  pow_eq : y ^ orderOf χ = algebraMap (RatFunc (ZMod p)) K
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a)))
  minpoly_eq : minpoly (RatFunc (ZMod p)) y =
    X ^ orderOf χ -
      C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a)))
  finrank_eq : Module.finrank (RatFunc (ZMod p)) K = orderOf χ

/-- Unit-circle ramification eigenvalue at $a_0 \in A$ for index $r$:
$\bigl(\chi^{d / \gcd(d, e(a_0))}\bigr)^r
  \bigl(\prod_{a \in A \setminus \{a_0\}} (a_0 - a)^{e(a)}\bigr) e_p(c a_0)$. -/
noncomputable def weightedKummerRamRoot (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (c a₀ : ZMod p) (r : ℕ) : ℂ :=
  (((χ ^ (orderOf χ / Nat.gcd (orderOf χ) (e a₀))) ^ r)
    (∏ a ∈ A.erase a₀, (a₀ - a) ^ (e a)) : ℂ) * (stdAddChar (c * a₀) : ℂ)

lemma weightedKummerRamRoot_def (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (c a₀ : ZMod p) (r : ℕ) :
    weightedKummerRamRoot χ A e c a₀ r =
      (((χ ^ (orderOf χ / Nat.gcd (orderOf χ) (e a₀))) ^ r)
        (∏ a ∈ A.erase a₀, (a₀ - a) ^ (e a)) : ℂ) * (stdAddChar (c * a₀) : ℂ) := by
  unfold weightedKummerRamRoot; rfl

/-- Every `weightedKummerRamRoot` lies on the complex unit circle. -/
theorem norm_weightedKummerRamRoot_eq_one (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (c a₀ : ZMod p) (r : ℕ) : ‖weightedKummerRamRoot χ A e c a₀ r‖ = 1 := by
  have hprod_ne : (∏ a ∈ A.erase a₀, (a₀ - a) ^ (e a)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  have h1 : ‖(((χ ^ (orderOf χ / Nat.gcd (orderOf χ) (e a₀))) ^ r)
      (∏ a ∈ A.erase a₀, (a₀ - a) ^ (e a)) : ℂ)‖ = 1 :=
    norm_mulChar_apply_of_ne_zero _ hprod_ne
  have h2 : ‖(stdAddChar (c * a₀) : ℂ)‖ = 1 := by simp
  rw [weightedKummerRamRoot, norm_mul, h1, h2, mul_one]

private lemma exists_equiv_restrict_eq_X_pow_sub_C {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K]
    (P : Place (ZMod p) (RatFunc (ZMod p))) [DecidableEq P.ResidueField]
    {z : K} {u₀ : RatFunc (ZMod p)} {g : ℕ}
    (hg_pos : 0 < g) (hz_gen : (RatFunc (ZMod p))⟮z⟯ = ⊤)
    (hz_min : minpoly (RatFunc (ZMod p)) z = X ^ g - C u₀)
    (hu₀_mem : u₀ ∈ P.integers)
    (hc₀_ne : IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩ ≠ 0)
    (hgL : (g : P.ResidueField) ≠ 0) :
    ∃ (Sfac : Finset (P.ResidueField[X]))
      (eBij : Sfac ≃ {Q : Place (ZMod p) K // Q.restrict (ZMod p) (RatFunc (ZMod p)) = P}),
      Sfac = (UniqueFactorizationMonoid.normalizedFactors
        (X ^ g - C (IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩) : P.ResidueField[X])).toFinset ∧
      (∀ γ : Sfac, Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) (eBij γ).val =
          γ.val.natDegree) ∧
      (∀ Q : Place (ZMod p) K, Q.restrict (ZMod p) (RatFunc (ZMod p)) = P →
        Place.ramificationIdx (RatFunc (ZMod p)) Q = 1) := by
  classical
  have hF : IsFunctionField (ZMod p) (RatFunc (ZMod p)) := IsFunctionField.ratFunc (ZMod p)
  set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩
  set φ : P.integers[X] := X ^ g - C ⟨u₀, hu₀_mem⟩
  have hφ_min :
      φ.map (algebraMap P.integers (RatFunc (ZMod p))) = minpoly (RatFunc (ZMod p)) z := by
    rw [hz_min]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
  have hFD := P.finiteDimensional_residueField hF
  have hFinite : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
  have hsep := separable_X_pow_sub_C c₀ hgL hc₀_ne
  have hmonP : (X ^ g - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hg_pos.ne'
  set Sfac := (UniqueFactorizationMonoid.normalizedFactors
    (X ^ g - C c₀ : P.ResidueField[X])).toFinset
  have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
      φ.map (IsLocalRing.residue P.integers) := by
    rw [show φ.map (IsLocalRing.residue P.integers) = X ^ g - C c₀ by simp [φ, c₀],
      show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
        prod_coe_sort Sfac (fun γ ↦ γ),
      prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
          hsep.squarefree),
      Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
      hmonP.normalize_eq_self]
  obtain ⟨eBij, heBij⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
    (k' := ZMod p) hF P hz_gen hφ_min (ι := Sfac) (γ := Subtype.val)
    (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
      (Multiset.mem_toFinset.mp i.property)).2.1)
    (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
      (Multiset.mem_toFinset.mp i.property)).1) Subtype.val_injective hprod_fac
  exact ⟨Sfac, eBij, rfl, heBij, fun Q hQ ↦
    Place.ramificationIdx_eq_one_of_prod_eq_map_residue (k := ZMod p) (k' := ZMod p)
      hF P hz_gen hφ_min (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).2.1)
      (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).1) Subtype.val_injective hprod_fac hQ⟩

private lemma fibre_sum_of_equiv_factors {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K]
    (P : Place (ZMod p) (RatFunc (ZMod p))) {dP : ℕ} (hdP_pos : 0 < dP) (hP_deg : P.degree = dP)
    (c c_tr : ZMod p) (hx_mem : (RatFunc.C c * RatFunc.X : RatFunc (ZMod p)) ∈ P.integers)
    (hP_tr : placeTraceEval P (RatFunc.C c * RatFunc.X) = c_tr)
    {n : ℕ} (hdvdP : dP ∣ n) (Sfac : Finset (P.ResidueField[X]))
    (eK : Sfac ≃ {Q : Place (ZMod p) K // Q.restrict (ZMod p) (RatFunc (ZMod p)) = P})
    (heK : ∀ γ : Sfac, Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) (eK γ).val =
        γ.val.natDegree) :
    let F := RatFunc (ZMod p)
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
    (dP : ℂ) * (stdAddChar c_tr : ℂ) ^ (n / dP) *
      ∑ γ ∈ Sfac, if γ.natDegree ∣ n / dP then (γ.natDegree : ℂ) else 0 := by
  classical intro F; set k := n / dP
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hk_mul : dP * k = n := Nat.mul_div_cancel' hdvdP
  set fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
  have hterm : ∀ Q ∈ fib,
      (if Q.degree ∣ n then (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
      (dP : ℂ) * (stdAddChar c_tr : ℂ) ^ k *
        (if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := by
    intro Q hQ; have hQr : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
    have hQdeg : Q.degree = dP * Place.relativeDegree (ZMod p) F Q := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q, hQr, hP_deg]
    have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
      rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hdP_pos.ne']
    by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
    · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
      have hFD := (Q.restrict (ZMod p) F).finiteDimensional_residueField hF
      have htr := placeTraceEval_algebraMap_restrict Q (hQr ▸ hx_mem)
      rw [show Q.restrict (ZMod p) F = P from hQr] at htr
      have hdiv_mul : (n / Q.degree) * Place.relativeDegree (ZMod p) F Q = k := by
        obtain ⟨t, ht⟩ := hdiv
        have hQpos := hQdeg ▸ mul_pos hdP_pos (Place.one_le_relativeDegree (ZMod p) F Q)
        rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
          Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
      rw [htr, hP_tr, ← mul_assoc, ← Nat.cast_mul, hdiv_mul, hQdeg, Nat.cast_mul,
        show (stdAddChar ((k : ZMod p) * c_tr) : ℂ) = (stdAddChar c_tr : ℂ) ^ k by
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]]; ring
    · simp [hdiv, mt hdvd_iff.mp hdiv]
  rw [sum_congr rfl hterm, ← mul_sum]; congr 1
  exact (Finset.sum_bij (fun γ hγ ↦ (eK ⟨γ, hγ⟩).val)
    (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (eK ⟨γ, hγ⟩).property)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (eK.injective (Subtype.ext h)))
    (fun Q hQ ↦ ⟨(eK.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
      (eK.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
    fun γ hγ ↦ by rw [heK ⟨γ, hγ⟩]).symm

private lemma kummer_unramified_fibre_sum {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K] {y : K}
    (hcov : IsWeightedKummerCover χ A e K y) (c : ZMod p) {n : ℕ} (hn : 0 < n)
    {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hq_ndvd : ¬ q ∣ ∏ a ∈ A, (X - C a)) :
    let F := RatFunc (ZMod p)
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
        (Place.adicOfIrreducible hqi)).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
    (if q.natDegree ∣ n then
      (q.natDegree : ℂ) * (stdAddChar (c * -q.nextCoeff) : ℂ) ^ (n / q.natDegree) else 0) +
      ∑ j ∈ Ico 1 (orderOf χ),
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (weightedMixedWeight (χ ^ j) A e c q) ^ (n / q.natDegree) else 0 := by
  classical intro F; set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a) ^ (e a); set u : F := algebraMap (ZMod p)[X] F f
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  set P := Place.adicOfIrreducible hqi; have hP_deg := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  have hx_mem : (RatFunc.C c * RatFunc.X : F) ∈ P.integers := by
    rw [show (RatFunc.C c * RatFunc.X : F) = algebraMap (ZMod p)[X] F (C c * X) by
      rw [map_mul]; rfl]
    exact algebraMap_mem_integers_adicOfIrreducible hqi (C c * X)
  have hP_tr := placeTraceEval_adicOfIrreducible hqi hqm c
  by_cases hqn : q.natDegree ∣ n
  · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
    have hqf : ¬ q ∣ f := fun hqd ↦ hq_ndvd <| by
      obtain ⟨a, haA, hqa⟩ := prime_dvd_finset_prod hqi.prime A _ hqd
      exact dvd_trans (hqi.prime.dvd_of_dvd_pow hqa) (dvd_prod_of_mem (fun a ↦ X - C a) haA)
    have hf_ne : f ≠ 0 := prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)
    have hu_mem : u ∈ P.integers := algebraMap_mem_integers_adicOfIrreducible hqi f
    have hPord0 : P.ord u = 0 := by
      change (Place.adicOfIrreducible hqi).ord (algebraMap (ZMod p)[X] F f) = 0
      rw [Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hqf,
        Nat.cast_zero]
    have hu_ne : u ≠ 0 := RatFunc.algebraMap_ne_zero hf_ne
    set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
      have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp h0)
      change 0 < P.ord u at hpos; omega
    have hFD := P.finiteDimensional_residueField hF
    have hFinite : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
    let instDecP : DecidableEq P.ResidueField := Classical.decEq _
    have hdL : (d : P.ResidueField) ≠ 0 := by
      rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
      exact (_root_.map_ne_zero _).mpr (orderOf_mulChar_cast_ne_zero χ)
    obtain ⟨Sfac, eBij, hSfac, heBij, _⟩ := exists_equiv_restrict_eq_X_pow_sub_C P hd_pos hcov.gen
      hcov.minpoly_eq hu_mem hc₀_ne hdL
    rw [fibre_sum_of_equiv_factors P hq_pos hP_deg c (c * -q.nextCoeff) hx_mem hP_tr hqn Sfac
        eBij heBij, hSfac,
      sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [weightedMixedWeight_def,
      ← norm_residue_prod_pow_X_sub_C_adicOfIrreducible hqi hqm A e hu_mem, mul_pow]; ring
  · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
    refine sum_eq_zero fun Q hQ ↦ by
      have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
          (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
      simp [hnd]

private lemma exists_kummer_ramified_equiv {M K : Type*} [Field M] [Field K]
    [Algebra (ZMod p) M] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) M] [Algebra M K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) M]
    [IsScalarTower (RatFunc (ZMod p)) M K]
    [IsScalarTower (ZMod p) M K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) M]
    [FiniteDimensional M K]
    [FiniteDimensional (RatFunc (ZMod p)) K]
    (a₀ : ZMod p)
    (P : Place (ZMod p) (RatFunc (ZMod p))) [DecidableEq P.ResidueField]
    (hP_eq : P = Place.adicOfIrreducible (irreducible_X_sub_C a₀))
    {zM : M} {u₀ : RatFunc (ZMod p)} {g : ℕ}
    (hg_pos : 0 < g) (hzM_gen : (RatFunc (ZMod p))⟮zM⟯ = ⊤)
    (hzM_pow : zM ^ g = algebraMap (RatFunc (ZMod p)) M u₀)
    (hmin_zM : minpoly (RatFunc (ZMod p)) zM = X ^ g - C u₀)
    (hu₀_ne : u₀ ≠ 0) (hu₀_mem : u₀ ∈ P.integers)
    (hc₀_ne : IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩ ≠ 0)
    (hgL : (g : P.ResidueField) ≠ 0) (hP_ord_u₀ : P.ord u₀ = 0)
    {y : K} {wM : M} {d₁ e₁ : ℕ} (hd₁_pos : 0 < d₁) (hfr_MK : Module.finrank M K = d₁)
    (hy_pow : y ^ d₁ = algebraMap M K wM)
    (hwM_eq : wM = zM * (algebraMap (RatFunc (ZMod p)) M (RatFunc.X - RatFunc.C a₀)) ^ e₁)
    (hcop : Nat.gcd d₁ e₁ = 1) :
    ∃ (Sfac : Finset (P.ResidueField[X]))
      (eK : Sfac ≃ {Q : Place (ZMod p) K // Q.restrict (ZMod p) (RatFunc (ZMod p)) = P}),
      Sfac = (UniqueFactorizationMonoid.normalizedFactors
        (X ^ g - C (IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩) : P.ResidueField[X])).toFinset ∧
      (∀ γ : Sfac, Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) (eK γ).val =
          γ.val.natDegree) := by
  classical
  set ϖ : RatFunc (ZMod p) := RatFunc.X - RatFunc.C a₀
  have hϖ_ne : ϖ ≠ 0 := RatFunc.X_sub_C_ne_zero a₀
  have hF : IsFunctionField (ZMod p) (RatFunc (ZMod p)) := IsFunctionField.ratFunc (ZMod p)
  have hM : IsFunctionField (ZMod p) M := hF.finite_extension
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  obtain ⟨Sfac, eM, hSfac, heM, hramM⟩ := exists_equiv_restrict_eq_X_pow_sub_C P hg_pos hzM_gen
    hmin_zM hu₀_mem hc₀_ne hgL
  have htr_over : ∀ {R : Place (ZMod p) M} (hRF : R.restrict (ZMod p) (RatFunc (ZMod p)) = P)
      {Q : Place (ZMod p) K} (hQM : Q.restrict (ZMod p) M = R),
      Place.IsTotallyRamified M Q := fun {R} hRF {Q} hQM ↦ by
    have hzM_ne : zM ≠ 0 := fun h0 ↦ hu₀_ne ((algebraMap (RatFunc (ZMod p)) M).injective (by
      rw [← hzM_pow, h0, zero_pow hg_pos.ne', map_zero]))
    have hϖM_ne : algebraMap (RatFunc (ZMod p)) M ϖ ≠ 0 := (_root_.map_ne_zero _).mpr hϖ_ne
    have hR_zM : R.ord zM = 0 := by
      have h1 : (g : ℤ) * R.ord zM = 0 := by
        rw [← Place.ord_pow, hzM_pow,
          Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) R u₀, hRF, hP_ord_u₀, mul_zero]
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hg_pos.ne')
    have hR_ϖ : R.ord (algebraMap (RatFunc (ZMod p)) M ϖ) = 1 := by
      rw [Place.ord_algebraMap_restrict (ZMod p) (RatFunc (ZMod p)) R ϖ, hRF, hramM R hRF, hP_eq,
        Place.ord_adicOfIrreducible_X_sub_C_self a₀, Nat.cast_one, mul_one]
    have hR_wM : R.ord wM = (e₁ : ℤ) := by
      rw [hwM_eq, R.ord_mul hzM_ne (pow_ne_zero _ hϖM_ne), hR_zM, zero_add, Place.ord_pow,
        hR_ϖ, mul_one]
    refine Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (ZMod p) M hfr_MK hy_pow
      hd₁_pos.ne' ?_
    rw [hQM, hR_wM]; exact_mod_cast hcop
  have hlift : ∀ R : {R : Place (ZMod p) M // R.restrict (ZMod p) (RatFunc (ZMod p)) = P},
      ∃ Q : Place (ZMod p) K, Q.restrict (ZMod p) M = R.val := fun R ↦
    Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K) hM hK R.val
  let eK : Sfac ≃ {Q : Place (ZMod p) K // Q.restrict (ZMod p) (RatFunc (ZMod p)) = P} :=
    { toFun := fun γ ↦ ⟨(hlift (eM γ)).choose, by
        calc (hlift (eM γ)).choose.restrict (ZMod p) (RatFunc (ZMod p))
            = ((hlift (eM γ)).choose.restrict (ZMod p) M).restrict (ZMod p)
                (RatFunc (ZMod p)) :=
              (Place.restrict_restrict (k₀ := ZMod p) (F₀ := RatFunc (ZMod p)) (k₁ := ZMod p)
                (F₁ := M) _).symm
          _ = (eM γ).val.restrict (ZMod p) (RatFunc (ZMod p)) := by
              rw [(hlift (eM γ)).choose_spec]
          _ = P := (eM γ).property⟩
      invFun := fun Q ↦ eM.symm ⟨Q.val.restrict (ZMod p) M, by
        calc (Q.val.restrict (ZMod p) M).restrict (ZMod p) (RatFunc (ZMod p))
            = Q.val.restrict (ZMod p) (RatFunc (ZMod p)) :=
              Place.restrict_restrict (k₀ := ZMod p) (F₀ := RatFunc (ZMod p)) (k₁ := ZMod p)
                (F₁ := M) Q.val
          _ = P := Q.property⟩
      left_inv := fun γ ↦ by
        simp only [Subtype.coe_eta, (hlift (eM γ)).choose_spec, Equiv.symm_apply_apply]
      right_inv := fun Q ↦ by
        ext1; dsimp only
        have hRF : (Q.val.restrict (ZMod p) M).restrict (ZMod p) (RatFunc (ZMod p)) = P := by
          calc (Q.val.restrict (ZMod p) M).restrict (ZMod p) (RatFunc (ZMod p))
              = Q.val.restrict (ZMod p) (RatFunc (ZMod p)) :=
                Place.restrict_restrict (k₀ := ZMod p) (F₀ := RatFunc (ZMod p)) (k₁ := ZMod p)
                  (F₁ := M) Q.val
            _ = P := Q.property
        have hQ1 : (hlift (eM (eM.symm ⟨Q.val.restrict (ZMod p) M, hRF⟩))).choose.restrict
            (ZMod p) M = Q.val.restrict (ZMod p) M := by
          rw [eM.apply_symm_apply]; exact (hlift ⟨Q.val.restrict (ZMod p) M, hRF⟩).choose_spec
        exact Place.eq_of_isTotallyRamified (ZMod p) M (htr_over hRF rfl) hQ1 }
  refine ⟨Sfac, eK, hSfac, fun γ ↦ ?_⟩
  have hQM : (eK γ).val.restrict (ZMod p) M = (eM γ).val := (hlift (eM γ)).choose_spec
  have hrelMK := Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) M
    (htr_over (eM γ).property hQM)
  let _ : Algebra.IsIntegral M K := Algebra.IsIntegral.trans M
  have hmul := Place.relativeDegree_restrict_mul (k₀ := ZMod p) (k₁ := ZMod p)
    (F₀ := RatFunc (ZMod p)) (F₁ := M) (eK γ).val
  rw [hmul, hrelMK, one_mul, hQM, heM γ]

private lemma kummer_ramified_fibre_sum {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K] {y : K}
    (hcov : IsWeightedKummerCover χ A e K y) (c : ZMod p) {n : ℕ} (hn : 0 < n)
    {a₀ : ZMod p} (ha₀ : a₀ ∈ A) :
    let F := RatFunc (ZMod p)
    let P := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
    (stdAddChar (c * a₀) : ℂ) ^ n +
      ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)), (weightedKummerRamRoot χ A e c a₀ r) ^ n := by
  classical intro F P
  set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  set g := Nat.gcd d (e a₀); set d₁ := d / g; set e₁ := e a₀ / g
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (e a₀)
  have hg_dvd_e : g ∣ e a₀ := Nat.gcd_dvd_right d (e a₀)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (e a₀) hd_pos
  have hd₁_pos : 0 < d₁ := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  have hgd₁ : g * d₁ = d := Nat.mul_div_cancel' hg_dvd_d
  have hge₁ : g * e₁ = e a₀ := Nat.mul_div_cancel' hg_dvd_e
  have hcop : Nat.gcd d₁ e₁ = 1 := (Nat.gcd_div hg_dvd_d hg_dvd_e).trans (Nat.div_self hg_pos)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  set ϖ : F := RatFunc.X - RatFunc.C a₀
  have hϖ_ne : ϖ ≠ 0 := RatFunc.X_sub_C_ne_zero a₀
  have hϖK_ne : algebraMap F K ϖ ≠ 0 := (_root_.map_ne_zero _).mpr hϖ_ne
  set z : K := y ^ d₁ * (algebraMap F K ϖ) ^ (-(e₁ : ℤ))
  set u₀ : F := algebraMap (ZMod p)[X] F (∏ a ∈ A.erase a₀, (X - C a) ^ (e a))
  have hu₀_ne : u₀ ≠ 0 := RatFunc.algebraMap_ne_zero
    (prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a))
  have hz_pow : z ^ g = algebraMap F K u₀ := by
    have hu_split : (algebraMap (ZMod p)[X] F (∏ a ∈ A, (X - C a) ^ (e a))) =
        ϖ ^ (e a₀) * u₀ := by
      rw [← mul_prod_erase A (fun a ↦ (X - C a) ^ (e a)) ha₀, map_mul, map_pow, map_sub,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    calc z ^ g
        = (y ^ d₁) ^ g * ((algebraMap F K ϖ) ^ (-(e₁ : ℤ))) ^ g := mul_pow _ _ g
      _ = y ^ (d₁ * g) * (algebraMap F K ϖ) ^ (-(e₁ : ℤ) * (g : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast ((algebraMap F K ϖ) ^ (-(e₁ : ℤ))), ← zpow_mul]
      _ = y ^ d * (algebraMap F K ϖ) ^ (-(e a₀ : ℤ)) := by
          have hgeZ : (g * e₁ : ℤ) = (e a₀ : ℤ) := by exact_mod_cast hge₁
          rw [mul_comm d₁ g, hgd₁, show -(e₁ : ℤ) * (g : ℤ) = -(e a₀ : ℤ) by rw [← hgeZ]; ring]
      _ = algebraMap F K (ϖ ^ (e a₀) * u₀) * (algebraMap F K ϖ) ^ (-(e a₀ : ℤ)) := by
          rw [hcov.pow_eq, hu_split]
      _ = algebraMap F K u₀ *
            ((algebraMap F K ϖ) ^ (e a₀ : ℤ) * (algebraMap F K ϖ) ^ (-(e a₀ : ℤ))) := by
          rw [map_mul, map_pow, ← zpow_natCast]; ring
      _ = algebraMap F K u₀ := by
          rw [← zpow_add₀ hϖK_ne, add_neg_cancel, zpow_zero, mul_one]
  let M : IntermediateField F K := F⟮z⟯
  let zM : M := IntermediateField.AdjoinSimple.gen F z
  have hCharM : CharP M p := charP_of_injective_algebraMap (algebraMap F M).injective p
  have hstZModFM : IsScalarTower (ZMod p) F M := .of_algebraMap_eq fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hstZModMK : IsScalarTower (ZMod p) M K := .of_algebraMap_eq fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hfinFM : FiniteDimensional F M := inferInstance
  have hfinMK : FiniteDimensional M K := FiniteDimensional.right F M K
  have hzM_gen : F⟮zM⟯ = ⊤ := eq_top_iff.mpr fun ⟨w, hw⟩ _ ↦
    IntermediateField.adjoin_induction F (motive := fun u hu ↦ (⟨u, hu⟩ : M) ∈ F⟮zM⟯)
      (fun u hu ↦ by
        obtain rfl : u = z := Set.mem_singleton_iff.mp hu
        exact IntermediateField.mem_adjoin_simple_self F zM)
      (fun r ↦ IntermediateField.algebraMap_mem _ r)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ ha ↦ inv_mem ha)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hw
  have hzM_pow : zM ^ g = algebraMap F M u₀ :=
    Subtype.ext (by rw [IntermediateField.coe_pow]; exact hz_pow)
  have hint_zM : IsIntegral F zM := ⟨X ^ g - C u₀, monic_X_pow_sub_C u₀ hg_pos.ne', by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hzM_pow, sub_self]⟩
  have hM_le : Module.finrank F M ≤ g := by
    rw [← IntermediateField.finrank_top', ← hzM_gen, IntermediateField.adjoin.finrank hint_zM]
    exact (natDegree_le_of_dvd
      (minpoly.dvd F zM (p := X ^ g - C u₀)
        (by rw [aeval_sub, aeval_X_pow, aeval_C, hzM_pow, sub_self]))
      (X_pow_sub_C_ne_zero hg_pos u₀)).trans_eq (natDegree_X_pow_sub_C u₀)
  have hMy_gen : M⟮y⟯ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hsub : F⟮y⟯ ≤ (M⟮y⟯).restrictScalars F :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self M y)
    have hxF : x ∈ F⟮y⟯ := hcov.gen ▸ IntermediateField.mem_top
    exact hsub hxF
  set wM : M := zM * (algebraMap F M ϖ) ^ e₁
  have hy_pow : y ^ d₁ = algebraMap M K wM := by
    change y ^ d₁ = z * (algebraMap F K ϖ) ^ e₁
    rw [show z = y ^ d₁ * (algebraMap F K ϖ) ^ (-(e₁ : ℤ)) from rfl, mul_assoc,
      ← zpow_natCast (algebraMap F K ϖ) e₁, ← zpow_add₀ hϖK_ne, neg_add_cancel, zpow_zero, mul_one]
  have hint_y : IsIntegral M y := ⟨X ^ d₁ - C wM, monic_X_pow_sub_C wM hd₁_pos.ne', by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy_pow, sub_self]⟩
  have hK_le : Module.finrank M K ≤ d₁ := by
    rw [← IntermediateField.finrank_top', ← hMy_gen, IntermediateField.adjoin.finrank hint_y]
    exact (natDegree_le_of_dvd
      (minpoly.dvd M y (p := X ^ d₁ - C wM)
        (by rw [aeval_sub, aeval_X_pow, aeval_C, hy_pow, sub_self]))
      (X_pow_sub_C_ne_zero hd₁_pos wM)).trans_eq (natDegree_X_pow_sub_C wM)
  have hfr_prod : Module.finrank F M * Module.finrank M K = g * d₁ := by
    rw [Module.finrank_mul_finrank F M K, hcov.finrank_eq, hgd₁]
  have hFM_pos : 0 < Module.finrank F M := Module.finrank_pos
  have hMK_pos : 0 < Module.finrank M K := Module.finrank_pos
  have hfr_FM : Module.finrank F M = g := by nlinarith
  have hfr_MK : Module.finrank M K = d₁ := by nlinarith
  have hmin_zM : minpoly F zM = X ^ g - C u₀ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_zM)
      (monic_X_pow_sub_C u₀ hg_pos.ne')
      (minpoly.dvd F zM (p := X ^ g - C u₀)
        (by rw [aeval_sub, aeval_X_pow, aeval_C, hzM_pow, sub_self]))
      (by rw [natDegree_X_pow_sub_C, ← hfr_FM, ← IntermediateField.finrank_top', ← hzM_gen,
        IntermediateField.adjoin.finrank hint_zM])).symm
  have hu₀_mem : u₀ ∈ P.integers := algebraMap_mem_integers_adicOfIrreducible _ _
  have hP_ord_u₀ : P.ord u₀ = 0 := by
    have hnd : ¬ (X - C a₀ : (ZMod p)[X]) ∣ ∏ a ∈ A.erase a₀, (X - C a) ^ (e a) := by
      intro hdvd
      obtain ⟨a, ha, hqa⟩ := prime_dvd_finset_prod (irreducible_X_sub_C a₀).prime _ _ hdvd
      have hassoc := (irreducible_X_sub_C a₀).associated_of_dvd (irreducible_X_sub_C a)
        ((irreducible_X_sub_C a₀).prime.dvd_of_dvd_pow hqa)
      have hev := congrArg (eval a)
        (eq_of_monic_of_associated (monic_X_sub_C a₀) (monic_X_sub_C a) hassoc)
      simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
      exact (mem_erase.mp ha).1 hev
    change (Place.adicOfIrreducible (irreducible_X_sub_C a₀)).ord _ = 0
    rw [Place.ord_adicOfIrreducible_algebraMap, multiplicity_eq_zero_of_not_dvd hnd, Nat.cast_zero]
  set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u₀, hu₀_mem⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos hu₀_ne).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord u₀ at hpos; omega
  have hFD := P.finiteDimensional_residueField hF
  have hFinite : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
  let instDecP : DecidableEq P.ResidueField := Classical.decEq _
  have hgL : (g : P.ResidueField) ≠ 0 := fun hg0 ↦ by
    have hd0 : ((d : ℕ) : P.ResidueField) = 0 := by
      rw [← hgd₁, Nat.cast_mul, hg0, zero_mul]
    rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)] at hd0
    exact orderOf_mulChar_cast_ne_zero χ
      ((algebraMap (ZMod p) P.ResidueField).injective (by simpa [d] using hd0))
  obtain ⟨Sfac, eK, hSfac, heK_rel⟩ := exists_kummer_ramified_equiv a₀ P rfl hg_pos hzM_gen
    hzM_pow hmin_zM hu₀_ne hu₀_mem hc₀_ne hgL hP_ord_u₀ hd₁_pos hfr_MK hy_pow rfl hcop
  have hx_mem : (RatFunc.C c * RatFunc.X : F) ∈ P.integers := by
    rw [show (RatFunc.C c * RatFunc.X : F) = algebraMap (ZMod p)[X] F (C c * X) by
      rw [map_mul]; rfl]
    exact algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C a₀) (C c * X)
  have hP_tr : placeTraceEval P (RatFunc.C c * RatFunc.X) = c * a₀ := by
    rw [placeTraceEval_adicOfIrreducible (irreducible_X_sub_C a₀) (monic_X_sub_C a₀) c]
    have hnext : (X - C a₀ : (ZMod p)[X]).nextCoeff = -a₀ := by
      rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
    rw [hnext, neg_neg]
  have hP_deg1 : P.degree = 1 := by rw [Place.degree_adicOfIrreducible, natDegree_X_sub_C]
  rw [fibre_sum_of_equiv_factors P one_pos hP_deg1 c (c * a₀) hx_mem hP_tr (one_dvd n) Sfac eK
    heK_rel, Nat.div_one, Nat.cast_one, one_mul, hSfac]
  set ψ : MulChar (ZMod p) ℂ := χ ^ (d / g)
  have hψ_ord : orderOf ψ = g := by
    rw [orderOf_pow' χ hd₁_pos.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hg_dvd_d)]
    exact Nat.div_eq_of_eq_mul_left hd₁_pos hgd₁.symm
  rw [show (UniqueFactorizationMonoid.normalizedFactors
        (X ^ g - C c₀ : P.ResidueField[X])).toFinset =
      (UniqueFactorizationMonoid.normalizedFactors
        (X ^ orderOf ψ - C c₀ : P.ResidueField[X])).toFinset by rw [hψ_ord],
    sum_natDegree_factors_X_pow_sub_C ψ hc₀_ne hn, hψ_ord, mul_add, mul_one, mul_sum]
  congr 1; refine sum_congr rfl fun r _ ↦ ?_
  have hnorm_c₀ : Algebra.norm (ZMod p) c₀ = ∏ a ∈ A.erase a₀, (a₀ - a) ^ (e a) := by
    rw [norm_residue_prod_pow_X_sub_C_adicOfIrreducible (irreducible_X_sub_C a₀)
      (monic_X_sub_C a₀) (A.erase a₀) e hu₀_mem, natDegree_X_sub_C, mul_one,
      ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ ↦ by
      rw [eval_sub, eval_X, eval_C, ← mul_pow]; congr 1; ring
  rw [weightedKummerRamRoot, hnorm_c₀, mul_pow, mul_comm]

/-- Finite-place trace-sum decomposition on a weighted Kummer cover $K / \mathbb{F}_p(X)$ into
`TauCeti.Polynomial.lSeriesPowerSum` of the additive next-coefficient weight and
`weightedMixedWeight` over $1 \le j < \mathrm{ord}(\chi)$, plus the unit-circle ramification powers
`weightedKummerRamRoot`. -/
theorem kummer_weighted_finite_place_trace_sum
    {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} {e : ZMod p → ℕ} (he_pos : ∀ a ∈ A, 1 ≤ e a)
    {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    [DecidableEq (Place (ZMod p) K)] {y : K}
    (hcov : IsWeightedKummerCover χ A e K y) (c : ZMod p) {n : ℕ} (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let hK : IsFunctionField (ZMod p) K := (IsFunctionField.ratFunc (ZMod p)).finite_extension
    let Sinf : Finset (Place (ZMod p) K) :=
      (Place.finite_setOf_restrict_eq (ZMod p) F (Place.infty (ZMod p))).toFinset
    (∑ Q ∈ Finset.filter (· ∉ Sinf) (Place.finite_setOf_degree_le hK n).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          (let _ := Classical.propDecidable
          if hx : algebraMap F K (RatFunc.C c * RatFunc.X) ∈ Q.integers then
            Algebra.trace (ZMod p) Q.ResidueField (IsLocalRing.residue Q.integers ⟨_, hx⟩)
          else 0)) : ℂ) else 0) =
    TauCeti.Polynomial.lSeriesPowerSum
        (fun q : (ZMod p)[X] ↦ (stdAddChar (c * -q.nextCoeff) : ℂ)) n +
      (∑ j ∈ Ico 1 (orderOf χ),
        TauCeti.Polynomial.lSeriesPowerSum (weightedMixedWeight (χ ^ j) A e c) n) +
      ∑ a₀ ∈ A, ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)),
        (weightedKummerRamRoot χ A e c a₀ r) ^ n := by
  classical intro F hK Sinf
  change (∑ Q ∈ Finset.filter (· ∉ Sinf) (Place.finite_setOf_degree_le hK n).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) = _
  set T_K : Finset (Place (ZMod p) K) :=
    Finset.filter (· ∉ Sinf) (Place.finite_setOf_degree_le hK n).toFinset
  let toPoly : Place (ZMod p) K → (ZMod p)[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F) with
    | none => 0 | some q => q.val
  have htoPoly : ∀ Q : Place (ZMod p) K, Q ∉ Sinf →
      ∃ (q : (ZMod p)[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict (ZMod p) F ≠ Place.infty (ZMod p) := fun h ↦
      hQ ((Set.Finite.mem_toFinset _).mpr h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F)
      with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  obtain ⟨S, hS_mi, hS_le⟩ :=
    TauCeti.Polynomial.exists_finset_monic_irreducible_mem_of_natDegree_le (ZMod p) n
  rw [← sum_fiberwise_of_maps_to (t := S) (g := toPoly)
    (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQnot; rw [hto]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q)
      exact hS_le q hqm hqi (hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)))]
  have hfib_match : ∀ q (hqm : q.Monic) (hqi : Irreducible q),
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then
          (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
      (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
          (Place.adicOfIrreducible hqi)).toFinset,
        if Q.degree ∣ n then
          (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) := by
    intro q hqm hqi
    refine sum_subset (fun Q hQ ↦ ?_) (fun Q hQ hnot ↦ ?_)
    · obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
      obtain ⟨q', _, _, hto', hres'⟩ := htoPoly Q (mem_filter.mp hQT).2
      have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hres'
    · by_cases hdvd : Q.degree ∣ n
      · exfalso; apply hnot
        have hQr : Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi :=
          (Set.Finite.mem_toFinset _).mp hQ
        have hQnot : Q ∉ Sinf := fun hm ↦
          Place.adicOfIrreducible_ne_infty hqi (hQr.symm.trans ((Set.Finite.mem_toFinset _).mp hm))
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          (Nat.le_of_dvd hn hdvd), hQnot⟩, ?_⟩
        simp only [toPoly, hQr,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨q, hqm, hqi⟩]
      · simp [hdvd]
  have hmatch : ∀ q ∈ S,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then
          (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
      (if q.natDegree ∣ n then
        (q.natDegree : ℂ) * (stdAddChar (c * -q.nextCoeff) : ℂ) ^ (n / q.natDegree) else 0) +
        (∑ j ∈ Ico 1 (orderOf χ), if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (weightedMixedWeight (χ ^ j) A e c q) ^ (n / q.natDegree) else 0) +
        (∑ a₀ ∈ A, if q = X - C a₀ then
          ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)),
            (weightedKummerRamRoot χ A e c a₀ r) ^ n else 0) := by
    intro q hq; obtain ⟨hqm, hqi⟩ := hS_mi q hq
    rw [hfib_match q hqm hqi]
    by_cases hqd : q ∣ ∏ a ∈ A, (X - C a)
    · obtain ⟨a₀, ha₀, hqa₀⟩ := prime_dvd_finset_prod hqi.prime A _ hqd
      have hq_eq : q = X - C a₀ := eq_of_monic_of_associated hqm (monic_X_sub_C a₀)
        (hqi.associated_of_dvd (irreducible_X_sub_C a₀) hqa₀)
      subst hq_eq
      rw [kummer_ramified_fibre_sum hcov c hn ha₀]
      have h1_dvd : (X - C a₀ : (ZMod p)[X]).natDegree ∣ n := by
        rw [natDegree_X_sub_C]; exact one_dvd n
      have h1_div : n / (X - C a₀ : (ZMod p)[X]).natDegree = n := by
        rw [natDegree_X_sub_C, Nat.div_one]
      have hnext : (X - C a₀ : (ZMod p)[X]).nextCoeff = -a₀ := by
        rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
      have hmix0 : ∑ j ∈ Ico 1 (orderOf χ),
          (if (X - C a₀ : (ZMod p)[X]).natDegree ∣ n then
            ((X - C a₀ : (ZMod p)[X]).natDegree : ℂ) *
              (weightedMixedWeight (χ ^ j) A e c (X - C a₀)) ^
                (n / (X - C a₀ : (ZMod p)[X]).natDegree) else 0) = 0 :=
        sum_eq_zero fun j _ ↦ by
          rw [ite_eq_left h1_dvd, h1_div, natDegree_X_sub_C, Nat.cast_one, one_mul,
            show weightedMixedWeight (χ ^ j) A e c (X - C a₀) = 0 by
              rw [weightedMixedWeight_def, prod_eq_zero ha₀ (by
                have hpos : 0 < e a₀ := by have := he_pos a₀ ha₀; omega
                rw [eval_sub, eval_X, eval_C, sub_self, zero_pow hpos.ne']),
                mul_zero, MulChar.map_nonunit _ not_isUnit_zero, zero_mul],
            zero_pow hn.ne']
      have hram_single : (∑ a ∈ A, if (X - C a₀ : (ZMod p)[X]) = X - C a then
          ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a)), (weightedKummerRamRoot χ A e c a r) ^ n else 0) =
          ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)), (weightedKummerRamRoot χ A e c a₀ r) ^ n := by
        rw [sum_eq_single a₀ (fun a _ hne ↦ by
          rw [ite_eq_right]; intro h
          have hev := congrArg (eval a) h
          simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
          exact hne hev) (fun h ↦ absurd ha₀ h), ite_eq_left rfl]
      rw [ite_eq_left h1_dvd, hmix0, add_zero, h1_div, hram_single, natDegree_X_sub_C,
        Nat.cast_one, one_mul, hnext, neg_neg]
    · have hram0 : (∑ a₀ ∈ A, if q = X - C a₀ then
          ∑ r ∈ Ico 1 (Nat.gcd (orderOf χ) (e a₀)),
            (weightedKummerRamRoot χ A e c a₀ r) ^ n else 0) = 0 :=
        sum_eq_zero fun a₀ ha₀ ↦ by
          rw [ite_eq_right]; intro h; subst h
          exact hqd (dvd_prod_of_mem (fun a ↦ X - C a) ha₀)
      rw [kummer_unramified_fibre_sum hcov c hn hqm hqi hqd, hram0, add_zero]
  have hpow_sum : ∀ lam : (ZMod p)[X] → ℂ,
      (∑ q ∈ S, if q.natDegree ∣ n then (q.natDegree : ℂ) * lam q ^ (n / q.natDegree) else 0) =
        TauCeti.Polynomial.lSeriesPowerSum lam n := fun lam ↦ by
    rw [← TauCeti.Polynomial.sum_ite_eq_lSeriesPowerSum lam hS_mi hS_le]
    exact sum_congr rfl fun q _ ↦ by simp [hn.ne']
  rw [sum_congr rfl hmatch, sum_add_distrib, sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (hpow_sum _) ?_) ?_
  · rw [sum_comm]; exact sum_congr rfl fun j _ ↦ hpow_sum _
  · rw [sum_comm]
    refine sum_congr rfl fun a₀ ha₀ ↦ ?_
    have hmem : (X - C a₀ : (ZMod p)[X]) ∈ S :=
      hS_le (X - C a₀) (monic_X_sub_C a₀) (irreducible_X_sub_C a₀)
        (by rw [natDegree_X_sub_C]; exact hn)
    rw [sum_eq_single (X - C a₀) (fun q _ hne ↦ by rw [ite_eq_right hne])
      (fun h ↦ absurd hmem h), ite_eq_left rfl]


/-- Exact constant-field closure `IsIntegrallyClosedIn (ZMod p) K` for a Kummer cover
$y^d = \prod_{a \in A} (X - a)^{e(a)}$ over `RatFunc (ZMod p)` when
$\gcd(d, \gcd_{a \in A} e(a)) = 1$. -/
theorem isIntegrallyClosedIn_of_weighted_kummer {K : Type*} [Field K]
    [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {A : Finset (ZMod p)} {e : ZMod p → ℕ} {d : ℕ} (hd_pos : 0 < d)
    (hgcd : Nat.gcd d (A.gcd e) = 1) {ζ : RatFunc (ZMod p)} (hζ : IsPrimitiveRoot ζ d)
    {y : K} (hgen : (RatFunc (ZMod p))⟮y⟯ = ⊤)
    (hy : y ^ d = algebraMap (RatFunc (ZMod p)) K
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a) ^ (e a))))
    (hfr : Module.finrank (RatFunc (ZMod p)) K = d) :
    IsIntegrallyClosedIn (ZMod p) K := by
  set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  have hNeZero : NeZero d := ⟨hd_pos.ne'⟩
  have hGal : IsGalois F K := isGalois_of_pow_eq_of_adjoin_eq_top hζ hy hgen
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.2 fun c hc ↦ ?_
  have hci : IsIntegral (ZMod p) c := hc.isIntegral
  let L := (ZMod p)⟮c⟯
  let E := constantCompositum F L K
  have hfinL : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hci
  have hsepL : Algebra.IsSeparable (ZMod p) L := inferInstance
  let instAlgLE : Algebra L E := constantCompositumAlgebra F L K
  have hCharE : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have hstZModFE : IsScalarTower (ZMod p) F E := .of_algebraMap_eq fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hstZModLE : IsScalarTower (ZMod p) L E := .of_algebraMap_eq fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hstZModEK : IsScalarTower (ZMod p) E K := .of_algebraMap_eq fun x ↦ by
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  have hstLEK : IsScalarTower L E K := isScalarTower_constantCompositum F L K
  have hfinFE : FiniteDimensional F E := inferInstance
  have hfinEK : FiniteDimensional E K := FiniteDimensional.right F E K
  have hGalEK : IsGalois E K := inferInstance
  set mE := Module.finrank F E
  have hmE_mul : mE * Module.finrank E K = d := (Module.finrank_mul_finrank F E K).trans hfr
  have hmE_dvd_d : mE ∣ d := ⟨Module.finrank E K, hmE_mul.symm⟩
  have hmE_dvd_gcd : mE ∣ A.gcd e := by
    refine Finset.dvd_gcd fun a₀ ha₀ ↦ ?_
    set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K)
      hF hK P₀
    change Q.restrict (ZMod p) F = P₀ at hQ
    set Q_E := Q.restrict (ZMod p) E
    let Q_L : Place L E := Place.constantsEquiv (ZMod p) L E Q_E
    have hQL : Q_L.ramificationIdx F = 1 :=
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
        (k := ZMod p) ((constantCompositum_eq_top_iff F L K E).2 rfl) Q_L
    have hQE_ram : Q_E.ramificationIdx F = 1 := by
      simpa only [Q_L, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using hQL
    have hQ_ram_eq : Q.ramificationIdx F = Q.ramificationIdx E := by
      rw [Place.ramificationIdx_restrict_mul (k₁ := ZMod p) (F₀ := F) (F₁ := E) Q,
        hQE_ram, mul_one]
    have hQ_dvd_EK : Q.ramificationIdx E ∣ Module.finrank E K := by
      have hcard := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
        (k := ZMod p) (F := E) (F' := K) Q
      exact ⟨{Q' : Place (ZMod p) K | Q'.restrict (ZMod p) E = Q.restrict (ZMod p) E}.ncard *
          Q.relativeDegree (ZMod p) E, by rw [← hcard]; ring⟩
    have hdiv_dvd : d / Nat.gcd d (e a₀) ∣ Q.ramificationIdx F := by
      have hpow_dvd := Place.div_gcd_ord_dvd_ramificationIdx_of_pow_eq (ZMod p) F (P' := Q)
        hd_pos.ne' hy
      rw [hQ, ord_adicOfIrreducible_X_sub_C_prod_pow A e ha₀] at hpow_dvd
      simpa [Int.natCast_natAbs] using hpow_dvd
    obtain ⟨t, ht⟩ := hdiv_dvd.trans (hQ_ram_eq ▸ hQ_dvd_EK)
    set g := Nat.gcd d (e a₀)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (e a₀) hd_pos
    have hdiv_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d (e a₀)))
      hg_pos
    have hmul_eq : (d / g) * g = (d / g) * (mE * t) := by
      calc (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d (e a₀))
        _ = mE * Module.finrank E K := hmE_mul.symm
        _ = mE * ((d / g) * t) := by rw [ht]
        _ = (d / g) * (mE * t) := by ring
    exact dvd_trans ⟨t, Nat.eq_of_mul_eq_mul_left hdiv_pos hmul_eq⟩ (Nat.gcd_dvd_right d (e a₀))
  have hmE_one : mE = 1 := Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hmE_dvd_d hmE_dvd_gcd)
  have hEbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp hmE_one
  have hcmem : c ∈ E := algebraMap_mem_constantCompositum F L K
    ⟨c, IntermediateField.mem_adjoin_simple_self (ZMod p) c⟩
  rw [hEbot, IntermediateField.mem_bot] at hcmem
  obtain ⟨x, rfl⟩ := hcmem
  obtain ⟨b, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hci)
  exact ⟨b, IsScalarTower.algebraMap_apply (ZMod p) F K b⟩


end WeightedKummerFibre

end ZMod
