module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.MulChar.Basic

import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# The Weil--Perelmuter Mixed Character Sum Bound

Pure-proof under standard Lean axioms of the sharp Weil--Perelmuter mixed character sum bound over
`ZMod p` via
`CurveRiemannHypothesis`, `ArtinSchreierEuler`, and `MonicLSeries`: for prime `p`, nontrivial
multiplicative character `χ : MulChar (ZMod p) ℂ`, `b : ZMod p`, and nonempty `A : Finset (ZMod p)`,
$\|\sum_x \chi(\prod_{a \in A} (x - a)) e_p(b x)\| \le |A|\sqrt{p}$, and for `b = 0`,
$\|\sum_x \chi(\prod_{a \in A} (x - a))\| \le (|A| - 1)\sqrt{p}$.

## Main declarations
- `ZMod.norm_sum_mulChar_prod_sub_le`, `ZMod.norm_sum_mulChar_prod_add_le`
- `ZMod.norm_sum_mulChar_prod_sub_mul_stdAddChar_le`,
  `ZMod.norm_sum_mulChar_prod_add_mul_stdAddChar_le`
- `ZMod.norm_sum_mulChar_Icc_shift_mul_stdAddChar_le`
- `ZMod.norm_sum_mulChar_mul_stdAddChar_eq_sqrt`,
  `ZMod.norm_sum_mulChar_singleton_zero_stdAddChar`
- `ZMod.nonvacuity_witness_mod_five`, `ZMod.sum_one_mulChar_singleton_zero_eq`,
  `ZMod.counterexample_trivial_mulChar_mod_five`, `ZMod.counterexample_empty_set`

## References

* A. Grebennikov, A. Sagdeev, A. Semchankau, A. Vasilevskii, *On the sequence $n! \bmod p$*,
  arXiv:2204.01153 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ZMod

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Order of `χ` and finite-field root counting for `X^d - c` -/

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
  have := orderOf_mulChar_pos χ; have : orderOf χ ≠ 1 := fun h ↦ hχ (orderOf_eq_one_iff.mp h); omega

private lemma orderOf_mulChar_lt_prime (χ : MulChar (ZMod p) ℂ) : orderOf χ < p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) (orderOf_mulChar_dvd χ); omega

private lemma orderOf_mulChar_cast_ne_zero (χ : MulChar (ZMod p) ℂ) :
    ((orderOf χ : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ (orderOf_mulChar_lt_prime χ).not_ge
  (Nat.le_of_dvd (orderOf_mulChar_pos χ) ((natCast_eq_zero_iff _ p).mp h0))

omit [Fact p.Prime] in
private lemma mulChar_pow_ne_one_of_mem_Ico {χ : MulChar (ZMod p) ℂ} {j : ℕ}
    (hj : j ∈ Ico 1 (orderOf χ)) : χ ^ j ≠ 1 := fun h1 ↦ by
  have ⟨_, hjd⟩ := mem_Ico.mp hj; have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
  omega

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
  let _ : Fintype L := Fintype.ofFinite L; split_ifs with hdvd
  · have _ : Fact (Irreducible γ) := ⟨hγ_irr⟩
    have _ : FiniteDimensional L (AdjoinRoot γ) := (AdjoinRoot.powerBasis hγ_mon.ne_zero).finite
    have _ : Finite (AdjoinRoot γ) := Module.finite_of_finite L
    let _ : Fintype (AdjoinRoot γ) := Fintype.ofFinite (AdjoinRoot γ)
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
  have _ : Finite E := Nat.finite_of_card_ne_zero (by rw [hE_card]; positivity)
  let _ : Fintype L := Fintype.ofFinite L; let _ : Fintype E := Fintype.ofFinite E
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
  let _ : DecidableEq E := Classical.decEq E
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

/-! ### 2. Kummer cover of `𝔽_p(X)` and local fibre trace-sum identity -/

private lemma squarefree_prod_X_sub_C (A : Finset (ZMod p)) :
    Squarefree (∏ a ∈ A, (X - C a) : (ZMod p)[X]) :=
  (separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h).squarefree

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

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
  have _ : Fact (Irreducible q) := ⟨hq⟩
  have hpb := (AdjoinRoot.powerBasis hq.ne_zero).trace_gen_eq_nextCoeff_minpoly
  change Algebra.trace (ZMod p) (AdjoinRoot q) (AdjoinRoot.root q) =
    -(minpoly (ZMod p) (AdjoinRoot.root q)).nextCoeff at hpb
  rw [hpb, (minpoly.eq_of_irreducible_of_monic hq
    (by rw [aeval_def]; exact AdjoinRoot.eval₂_root q) hqm).symm]

private lemma norm_residue_prod_X_sub_C_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (hqm : q.Monic) (A : Finset (ZMod p))
    (hf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a)) ∈
      (Place.adicOfIrreducible hq).integers) :
    Algebra.norm (ZMod p) (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨_, hf⟩) =
      (-1 : ZMod p) ^ (A.card * q.natDegree) * ∏ a ∈ A, q.eval a := by
  revert hf; rw [Place.adicOfIrreducible_def hq]; intro hf
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hf⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (∏ a ∈ A, (X - C a)) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm (ZMod p) (AdjoinRoot.mk q (∏ a ∈ A, (X - C a))) = _
  rw [map_prod, map_prod]; have _ : Fact (Irreducible q) := ⟨hq⟩
  have hfr : Module.finrank (ZMod p) (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim hq.ne_zero]
  have heach : ∀ a : ZMod p, Algebra.norm (ZMod p) (AdjoinRoot.mk q (X - C a)) =
      (-1 : ZMod p) ^ q.natDegree * q.eval a := fun a ↦ by
    rw [show AdjoinRoot.mk q (X - C a) =
        algebraMap (ZMod p) (AdjoinRoot q) (-1) * (AdjoinRoot.of q a - AdjoinRoot.root q) by
        rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring,
      map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm a]
  rw [prod_congr rfl fun a _ ↦ heach a, prod_mul_distrib, prod_const, ← pow_mul,
    mul_comm q.natDegree A.card]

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
  have _ : IsScalarTower (ZMod p) P.ResidueField Q.ResidueField := .of_algebraMap_eq fun c ↦ by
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

private lemma norm_le_sqrt_of_eval_zetaPoly {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hL : IsFunctionField (ZMod p) L) (hexL : IsIntegrallyClosedIn (ZMod p) L) {ω : ℂ}
    (h0 : ((zetaPolynomial (ZMod p) L).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt p := by
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hL hexL
    (by rw [aeval_def, ← eval_map]; exact h0)
  rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm; exact hnorm.le

private structure IsKummerCover (χ : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (K : Type*) [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    (y : K) : Prop where
  gen : (RatFunc (ZMod p))⟮y⟯ = ⊤
  pow_eq : y ^ orderOf χ = algebraMap (RatFunc (ZMod p)) K
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a)))
  minpoly_eq : minpoly (RatFunc (ZMod p)) y =
    X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ a ∈ A, (X - C a)))
  finrank_eq : Module.finrank (RatFunc (ZMod p)) K = orderOf χ

section KummerFibre

variable {χ : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} {K : Type*} [Field K]
  [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
  [FiniteDimensional (RatFunc (ZMod p)) K] {y : K}

private lemma kummer_fibre_sum (hcov : IsKummerCover χ A K y) (c : ZMod p) {n : ℕ} (hn : 0 < n)
    {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    let F := RatFunc (ZMod p)
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
        (Place.adicOfIrreducible hqi)).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
    (if q.natDegree ∣ n then (q.natDegree : ℂ) * (trivWeight c q) ^ (n / q.natDegree) else 0) +
      ∑ j ∈ Ico 1 (orderOf χ),
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (mixedWeight (χ ^ j) A c q) ^ (n / q.natDegree) else 0 := by
  classical intro F; set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a); set u : F := algebraMap (ZMod p)[X] F f
  have hf_sqf := squarefree_prod_X_sub_C A
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set P := Place.adicOfIrreducible hqi; have hP_deg := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  have hx_mem : (RatFunc.C c * RatFunc.X : F) ∈ P.integers := by
    rw [show (RatFunc.C c * RatFunc.X : F) = algebraMap (ZMod p)[X] F (C c * X) by
      rw [map_mul]; rfl]
    exact algebraMap_mem_integers_adicOfIrreducible hqi (C c * X)
  have hP_tr := placeTraceEval_adicOfIrreducible hqi hqm c
  set fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
  by_cases hqn : q.natDegree ∣ n
  · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
    have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
    have hterm : ∀ Q ∈ fib,
        (if Q.degree ∣ n then (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
        (q.natDegree : ℂ) * (trivWeight c q) ^ k *
          (if Place.relativeDegree (ZMod p) F Q ∣ k then
            (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := by
      intro Q hQ; have hQr : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
      have hQdeg : Q.degree = q.natDegree * Place.relativeDegree (ZMod p) F Q := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q, hQr, hP_deg]
      have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
        rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
      by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
      · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
        have _ := (Q.restrict (ZMod p) F).finiteDimensional_residueField hF
        have htr := placeTraceEval_algebraMap_restrict Q (hQr ▸ hx_mem)
        rw [show Q.restrict (ZMod p) F = P from hQr] at htr
        have hdiv_mul : (n / Q.degree) * Place.relativeDegree (ZMod p) F Q = k := by
          obtain ⟨t, ht⟩ := hdiv
          have hQpos := hQdeg ▸ mul_pos hq_pos (Place.one_le_relativeDegree (ZMod p) F Q)
          rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
            Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
        rw [htr, hP_tr, ← mul_assoc, ← Nat.cast_mul, hdiv_mul, hQdeg, Nat.cast_mul,
          show (stdAddChar ((k : ZMod p) * (c * -q.nextCoeff)) : ℂ) = (trivWeight c q) ^ k by
            rw [trivWeight_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]]; ring
      · simp [hdiv, mt hdvd_iff.mp hdiv]
    rw [sum_congr rfl hterm, ← mul_sum]
    by_cases hqf : q ∣ f
    · have hPord : P.ord u = 1 := by
        change (Place.adicOfIrreducible hqi).ord (algebraMap (ZMod p)[X] F f) = 1
        rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hqi hf_sqf, ite_eq_left hqf]
      obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
        (F' := K) hF hK P
      have hQ₀' : Q₀.restrict (ZMod p) F = P := hQ₀
      have htr_ram := Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q₀) (ZMod p) F
        hcov.finrank_eq hcov.pow_eq hd_pos.ne' (by rw [hQ₀', hPord]; simp)
      have hfib_eq : fib = {Q₀} := by
        ext Q; simp only [fib, Set.Finite.mem_toFinset, mem_singleton]
        exact ⟨fun hQ ↦ Place.eq_of_isTotallyRamified (ZMod p) F htr_ram (hQ.trans hQ₀'.symm),
          fun hQ ↦ hQ ▸ hQ₀'⟩
      have hprod0 : ∏ a ∈ A, q.eval a = 0 := by
        have hroot : ∀ s : Finset (ZMod p), q ∣ ∏ a ∈ s, (X - C a) → ∃ a ∈ s, q ∣ X - C a := by
          intro s; induction s using Finset.induction with
          | empty => intro h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hqi.not_isUnit
          | insert a s ha ih =>
            rw [prod_insert ha]; intro h; rcases hqi.prime.dvd_or_dvd h with h1 | h2
            · exact ⟨a, mem_insert_self _ _, h1⟩
            · obtain ⟨b, hb, hqb⟩ := ih h2; exact ⟨b, mem_insert_of_mem hb, hqb⟩
        obtain ⟨a, haA, hqa⟩ := hroot A hqf
        rw [eq_of_monic_of_associated hqm (monic_X_sub_C a)
          (hqi.associated_of_dvd (irreducible_X_sub_C a) hqa)]
        exact prod_eq_zero haA (by simp)
      have hsum0 : ∑ j ∈ Ico 1 d, (q.natDegree : ℂ) * (mixedWeight (χ ^ j) A c q) ^ k = 0 :=
        sum_eq_zero fun j _ ↦ by
          rw [show mixedWeight (χ ^ j) A c q = 0 by
            rw [mixedWeight_def, hprod0, mul_zero, MulChar.map_nonunit _ not_isUnit_zero, zero_mul],
            zero_pow hk_pos.ne', mul_zero]
      rw [hfib_eq, sum_singleton,
        Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) F htr_ram]; simp [hsum0]
    · have hu_mem : u ∈ P.integers := algebraMap_mem_integers_adicOfIrreducible hqi f
      have hPord0 : P.ord u = 0 := by
        change (Place.adicOfIrreducible hqi).ord (algebraMap (ZMod p)[X] F f) = 0
        rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hqi hf_sqf, ite_eq_right hqf]
      have hu_ne : u ≠ 0 := RatFunc.algebraMap_ne_zero hf_sqf.ne_zero
      set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
      have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
        have hpos := (P.mem_maximalIdeal_iff_ord_pos hu_ne).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp h0)
        change 0 < P.ord u at hpos; omega
      set φ : P.integers[X] := X ^ d - C ⟨u, hu_mem⟩
      have hφ_min : φ.map (algebraMap P.integers F) = minpoly F y := by
        rw [hcov.minpoly_eq]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
        rfl
      have _ := P.finiteDimensional_residueField hF
      have _ : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
      have hdL : (d : P.ResidueField) ≠ 0 := by
        rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
        exact (_root_.map_ne_zero _).mpr (orderOf_mulChar_cast_ne_zero χ)
      have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
      have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
      let _ : DecidableEq P.ResidueField := Classical.decEq _
      set Sfac := (UniqueFactorizationMonoid.normalizedFactors
        (X ^ d - C c₀ : P.ResidueField[X])).toFinset
      have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
          φ.map (IsLocalRing.residue P.integers) := by
        rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
          show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
            prod_coe_sort Sfac (fun γ ↦ γ),
          prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
            ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
              hsep.squarefree),
          Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
          hmonP.normalize_eq_self]
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
        (k' := ZMod p) hF P hcov.gen hφ_min (ι := Sfac) (γ := Subtype.val)
        (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
          (Multiset.mem_toFinset.mp i.property)).2.1)
        (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
          (Multiset.mem_toFinset.mp i.property)).1)
        Subtype.val_injective hprod_fac
      have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
          ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
        (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).val)
          (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).property)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
          (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
            (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
          fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
      rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      rw [show mixedWeight (χ ^ j) A c q = (χ ^ j) (Algebra.norm (ZMod p) c₀) * trivWeight c q by
        rw [mixedWeight_def, trivWeight_def,
          norm_residue_prod_X_sub_C_adicOfIrreducible hqi hqm A hu_mem], mul_pow]; ring
  · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
    refine sum_eq_zero fun Q hQ ↦ by
      have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
          (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
      simp [hnd]

private lemma kummer_finite_place_trace_sum [DecidableEq (Place (ZMod p) K)]
    (hcov : IsKummerCover χ A K y) (c : ZMod p) {n : ℕ} (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let hK : IsFunctionField (ZMod p) K := (IsFunctionField.ratFunc (ZMod p)).finite_extension
    let Sinf : Finset (Place (ZMod p) K) :=
      (Place.finite_setOf_restrict_eq (ZMod p) F (Place.infty (ZMod p))).toFinset
    (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf),
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
    monicTraceSum (trivWeight c) n +
      ∑ j ∈ Ico 1 (orderOf χ), monicTraceSum (mixedWeight (χ ^ j) A c) n := by
  classical intro F hK Sinf
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)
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
  rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe n : Finset (ZMod p)[X])) (g := toPoly)
    (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQnot; rw [hto, mem_monicIrredsLe]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q)
      exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩)]
  have hmatch : ∀ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then
          (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) * (trivWeight c q) ^ (n / q.natDegree) else 0) +
        ∑ j ∈ Ico 1 (orderOf χ), if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (mixedWeight (χ ^ j) A c q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    rw [← kummer_fibre_sum hcov c hn hqm hqi]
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
  rw [sum_congr rfl hmatch, sum_add_distrib, sum_comm]; simp only [monicTraceSum_def]

private lemma kummer_sum_bound_zero_of_cover (hχ : χ ≠ 1) (hA : A.Nonempty)
    (hcov : IsKummerCover χ A K y) (hex : IsIntegrallyClosedIn (ZMod p) K) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  classical set d := orderOf χ; set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc _
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hseq_eq : ∀ {n : ℕ}, 0 < n → (placeDegreeDivSum (ZMod p) K n : ℂ) =
      (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        monicTraceSum (trivWeight (p := p) 0) n +
        ∑ j ∈ Ico 1 d, monicTraceSum (mixedWeight (χ ^ j) A 0) n := fun {n} hn ↦ by
    classical
    have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
        if Q.degree ∣ n then Q.degree else 0) ⊆
        ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place (ZMod p) K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
    have hKsum : (placeDegreeDivSum (ZMod p) K n : ℂ) =
        ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset,
          if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hKsum, ← sum_filter_add_sum_filter_not _ (· ∈ Sinf),
      sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
        by_cases hdvd : Q.degree ∣ n
        · exact absurd (mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
        · simp [hdvd]),
      show (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf),
          if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        monicTraceSum (trivWeight (p := p) 0) n +
          ∑ j ∈ Ico 1 d, monicTraceSum (mixedWeight (χ ^ j) A 0) n by
        rw [← kummer_finite_place_trace_sum hcov 0 hn]
        exact sum_congr rfl fun _ _ ↦ by
          simp [zero_mul, map_zero, placeTraceEval_zero, AddChar.map_zero_eq_one], add_assoc]
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
      (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) * monicLSeries (trivWeight (p := p) 0) *
        ∏ j ∈ Ico 1 d, mixedLSeries (χ ^ j) A 0 := by
    rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
        PowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries (ZMod p) K)) by ext k; simp,
      map_zetaSeries_eq_seqZeta hK, map_ratCast_seqZeta,
      show (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) = PowerSeries.seqZeta
        (fun n ↦ ∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) by
        rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun Q hQ ↦ ?_
        rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ Q.degree) =
            PowerSeries.eulerFactor ℂ Q.degree by ext k; simp [PowerSeries.coeff_eulerFactor],
          PowerSeries.eulerFactor_eq_seqZeta (hS_pos Q hQ), map_ratCast_seqZeta]
        exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp,
      monicLSeries_eq_seqZeta (trivWeight_one 0) (fun _ _ h₁ h₂ ↦ trivWeight_mul 0 h₁ h₂)]
    simp_rw [mixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ by simpa using hseq_eq (Nat.pos_of_ne_zero hn)
  have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
    rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod]
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((1 - (X : ℂ[X])) *
          ∏ j ∈ Ico 1 d, mixedLPoly (χ ^ j) A 0 (A.card - 1) : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl fun j hj ↦ coe_mixedLPoly_zero_eq (mulChar_pow_ne_one_of_mem_Ico hj) hA,
      hLK_coe, hZ_K]
    calc _ = (1 - PowerSeries.X) *
            ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
            (monicLSeries (trivWeight (p := p) 0) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
            ∏ j ∈ Ico 1 d, mixedLSeries (χ ^ j) A 0 := by ring
      _ = _ := by rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
            monicLSeries_trivWeight_zero_mul, mul_one, mul_one]
  set P := mixedLPoly χ A 0 (A.card - 1)
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd_p := dvd_prod_of_mem (fun j ↦ mixedLPoly (χ ^ j) A 0 (A.card - 1))
      (mem_Ico.mpr ⟨le_rfl, two_le_orderOf_mulChar hχ⟩)
    rw [pow_one] at hdvd_p; exact hdvd_p.mul_left _
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (coe_mixedLPoly_zero_eq hχ hA)
    rwa [coeff_coe, coeff_zero_mixedLSeries] at h
  have hP_c1 : P.coeff 1 = ∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) := by
    have := congrArg (PowerSeries.coeff 1) (coe_mixedLPoly_zero_eq hχ hA)
    rw [coeff_coe, coeff_one_mixedLSeries] at this
    simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one] using this
  rw [← hP_c1, show ((A.card : ℝ) - 1) = ((A.card - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hA.card_pos]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0
    (natDegree_mixedLPoly_le χ A 0 (A.card - 1)) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hinf0
  · exact norm_le_sqrt_of_eval_zetaPoly hK hex hLK0
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hS_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hS_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)

private lemma kummer_sum_bound_ne_zero_of_cover (hχ : χ ≠ 1) (hA : A.Nonempty)
    (hcov : IsKummerCover χ A K y) (hex : IsIntegrallyClosedIn (ZMod p) K)
    {b : ZMod p} (hb : b ≠ 0) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  classical set d := orderOf χ; set F := RatFunc (ZMod p)
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc _
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  set x_F : F := RatFunc.C b * RatFunc.X; set x_K : K := algebraMap F K x_F
  obtain ⟨Q₀, hQ₀⟩ : Sinf.Nonempty := by
    obtain ⟨Qinf, hQinf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
      (F' := K) hF hK (Place.infty (ZMod p))
    exact ⟨Qinf, (Set.Finite.mem_toFinset _).mpr hQinf⟩
  set m : Place (ZMod p) K → ℕ := fun Q ↦ Place.ramificationIdx F Q
  have hord_xF : (Place.infty (ZMod p)).ord x_F = -1 := by
    rw [Place.ord_infty, RatFunc.intDegree_mul (by simp [hb]) RatFunc.X_ne_zero,
      RatFunc.intDegree_C, RatFunc.intDegree_X]; omega
  have hord : ∀ Q ∈ Sinf, Q.ord x_K = -(m Q : ℤ) := fun Q hQ ↦ by
    rw [Place.ord_algebraMap_restrict (ZMod p) F Q x_F, (Set.Finite.mem_toFinset _).mp hQ,
      hord_xF, mul_neg_one]
  have hprime : ∀ Q ∈ Sinf, ¬ p ∣ m Q := fun Q _ ↦
    Nat.not_dvd_of_pos_of_lt (Place.ramificationIdx_pos F Q)
      (lt_of_le_of_lt ((Place.ramificationIdx_le_finrank F Q).trans_eq hcov.finrank_eq)
        (orderOf_mulChar_lt_prime χ))
  have hreg : ∀ Q : Place (ZMod p) K, Q ∉ Sinf → x_K ∈ Q.integers := fun Q hQ ↦ by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict (ZMod p) F) with
      hinf | ⟨q, hqi, hqeq⟩
    · exact absurd ((Set.Finite.mem_toFinset _).mpr hinf) hQ
    · rw [← Place.mem_integers_restrict_iff (ZMod p) F Q x_F, hqeq,
        show x_F = algebraMap (ZMod p)[X] F (C b * X) by rw [map_mul]; rfl]
      exact algebraMap_mem_integers_adicOfIrreducible hqi (C b * X)
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hord₀_neg : Q₀.ord x_K < 0 := by
    rw [hord Q₀ hQ₀]; dsimp only [m]; have := Place.ramificationIdx_pos F Q₀; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ Q₀.ord x_K := by
    rw [hord Q₀ hQ₀, dvd_neg]; exact_mod_cast hprime Q₀ hQ₀
  have hx_ne : ∀ w : K, w ^ p - w ≠ x_K :=
    ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := Q₀.valuation) p
      ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
        Place.ord_valuation] using hord₀_neg,
        by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
          Place.ord_valuation] using hord₀_ndvd⟩
  have _ : Fact (Irreducible (X ^ p - X - C x_K : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne⟩
  let E := AdjoinRoot (X ^ p - X - C x_K : K[X])
  set z : E := AdjoinRoot.root (X ^ p - X - C x_K : K[X])
  have hz : z ^ p - z = algebraMap K E x_K := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ := ArtinSchreier.isSplittingField hz hgenE
  have _ : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C x_K)
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  have hexE := isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgenE hz Q₀
    ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_neg,
      by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  have hL_eq : ∀ a : ZMod p, a ≠ 0 →
      artinSchreierLSeries Sinf x_K a = ∏ j ∈ Ico 1 d, mixedLSeries (χ ^ j) A (a * b) := by
    intro a ha; classical
    rw [artinSchreierLSeries_def, ← one_mul (∏ j ∈ Ico 1 d, _),
      ← monicLSeries_trivWeight_ne_zero (mul_ne_zero ha hb),
      monicLSeries_eq_seqZeta (trivWeight_one (a * b)) (fun _ _ h₁ h₂ ↦ trivWeight_mul _ h₁ h₂)]
    simp_rw [mixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsupp : (Function.support fun Q : Place (ZMod p) K ↦
        if Q ∉ Sinf ∧ Q.degree ∣ n then (Q.degree : ℂ) *
          (stdAddChar (a * ((n / Q.degree : ℕ) : ZMod p) * placeTraceEval Q x_K) : ℂ) else 0) ⊆
        (((Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)) :
          Set (Place (ZMod p) K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact mem_coe.mpr (mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2), hQ.1.1⟩)
    rw [artinSchreierTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp,
      ← kummer_finite_place_trace_sum hcov (a * b) hn]
    refine sum_congr rfl fun Q hQ ↦ ?_
    have hQnot : Q ∉ Sinf := (mem_filter.mp hQ).2
    simp only [hQnot, not_false_eq_true, true_and]; split_ifs with hdvd
    · congr 2
      have hCa := DFunLike.congr_fun (RatFunc.algebraMap_eq_C (K := ZMod p)) a
      have hxmul : algebraMap F K (RatFunc.C (a * b) * RatFunc.X) =
          algebraMap (ZMod p) K a * x_K := by
        rw [show RatFunc.C (a * b) * RatFunc.X = algebraMap (ZMod p) F a * x_F by
            rw [hCa, map_mul, mul_assoc], map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) F K]
      rw [hxmul, placeTraceEval_smul Q a (hreg Q hQnot)]; ring
    · rfl
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ a ∈ univ.erase (0 : ZMod p),
            ∏ j ∈ Ico 1 d, mixedLPoly (χ ^ j) A (a * b) A.card : ℂ[X]) : PowerSeries ℂ) := by
    rw [zetaPolynomial_artinSchreier_eq_prod hK hex hgenE hz Sinf m ⟨Q₀, hQ₀⟩ hord hprime hreg]
    change _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod]; congr 1; refine prod_congr rfl fun a ha ↦ ?_
    rw [hL_eq a (mem_erase.mp ha).1]
    exact prod_congr rfl fun j hj ↦
      (coe_mixedLPoly_eq (mulChar_pow_ne_one_of_mem_Ico hj) hA (a * b)).symm
  set P := mixedLPoly χ A b A.card
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem (fun j ↦ mixedLPoly (χ ^ j) A ((1 : ZMod p) * b) A.card)
      (mem_Ico.mpr ⟨le_rfl, two_le_orderOf_mulChar hχ⟩)
    rw [show mixedLPoly (χ ^ 1) A ((1 : ZMod p) * b) A.card = P by rw [pow_one, one_mul]] at hdvd
    exact (hdvd.trans (dvd_prod_of_mem
      (fun a ↦ ∏ j ∈ Ico 1 d, mixedLPoly (χ ^ j) A (a * b) A.card)
      (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩))).mul_left _
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (coe_mixedLPoly_eq hχ hA b)
    rwa [coeff_coe, coeff_zero_mixedLSeries] at h
  have hP_c1 : P.coeff 1 = ∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) * (stdAddChar (b * x) : ℂ) := by
    have := congrArg (PowerSeries.coeff 1) (coe_mixedLPoly_eq hχ hA b)
    rwa [coeff_coe, coeff_one_mixedLSeries] at this
  rw [← hP_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0
    (natDegree_mixedLPoly_le χ A b A.card) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  exact norm_le_sqrt_of_eval_zetaPoly hE hexE (by rw [hR, eval_mul, hω_eval, zero_mul])

end KummerFibre

/-! ### 3. Main Weil--Perelmuter bounds via Curve RH -/

private lemma kummer_character_sum_bounds {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p ∧
      ∀ b : ZMod p, b ≠ 0 →
        ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) * (stdAddChar (b * x) : ℂ)‖ ≤
          (A.card : ℝ) * Real.sqrt p := by
  classical
  set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  set F := RatFunc (ZMod p); set f : (ZMod p)[X] := ∏ a ∈ A, (X - C a)
  set u : F := algebraMap (ZMod p)[X] F f; obtain ⟨a₀, ha₀⟩ := hA
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C a₀)
  have hord0 : P₀.ord u = 1 := by
    have hdvd0 : (X - C a₀ : (ZMod p)[X]) ∣ f := dvd_prod_of_mem (fun a ↦ X - C a) ha₀
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C a₀)
      (squarefree_prod_X_sub_C A)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hdvd0 h
  have hgcd : Int.gcd d (P₀.ord u) = 1 := by rw [hord0]; simp
  have hirr : Irreducible (X ^ d - C u : F[X]) :=
    Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one P₀.valuation hd_pos.ne'
      (by simpa [Place.ord_valuation] using hgcd)
  have _ : Fact (Irreducible (X ^ d - C u : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : F[X]); set y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hy : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional F K := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have hfr : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim hirr.ne_zero,
      natDegree_X_pow_sub_C]
  have hmin : minpoly F y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      (monic_X_pow_sub_C u hd_pos.ne')).symm
  have hcov : IsKummerCover χ A K y := ⟨hgen, hy, hmin, hfr⟩
  have hex := isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one (IsFunctionField.ratFunc (ZMod p))
    isIntegrallyClosedIn_ratFunc hgen hy (orderOf_mulChar_cast_ne_zero χ) P₀ hgcd
  exact ⟨kummer_sum_bound_zero_of_cover hχ ⟨a₀, ha₀⟩ hcov hex,
    fun _ hb ↦ kummer_sum_bound_ne_zero_of_cover hχ ⟨a₀, ha₀⟩ hcov hex hb⟩

/-- **Sharp Weil bound for purely multiplicative character sums** over `ZMod p`: for any prime `p`,
nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`, and nonempty `A : Finset (ZMod p)`,
$\|\sum_x \chi(\prod_{a \in A} (x - a))\| \le (|A| - 1)\sqrt{p}$. -/
public theorem norm_sum_mulChar_prod_sub_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p :=
  (kummer_character_sum_bounds hχ hA).1

/-- **Sharp Weil--Perelmuter bound for mixed character sums** over `ZMod p`: for any prime `p`,
nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`, additive frequency `b : ZMod p`,
and nonempty `A : Finset (ZMod p)`,
$\|\sum_x \chi(\prod_{a \in A} (x - a)) e_p(b x)\| \le |A|\sqrt{p}$. -/
public theorem norm_sum_mulChar_prod_sub_mul_stdAddChar_le
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (b : ZMod p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x - a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact (norm_sum_mulChar_prod_sub_le hχ hA).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg p))
  · exact (kummer_character_sum_bounds hχ hA).2 b hb

/-- Additive-shift variant of the sharp Weil bound for purely multiplicative character sums. -/
public theorem norm_sum_mulChar_prod_add_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a))‖ ≤ ((A.card : ℝ) - 1) * Real.sqrt p := by
  rw [show (∑ x : ZMod p, χ (∏ a ∈ A, (x + a))) =
      ∑ x : ZMod p, χ (∏ a ∈ A.image (fun a : ZMod p ↦ -a), (x - a)) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      congr 1; exact prod_congr rfl fun _ _ ↦ by rw [sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  exact norm_sum_mulChar_prod_sub_le hχ (hA.image _)

/-- Additive-shift variant of the sharp Weil--Perelmuter mixed character sum bound. -/
public theorem norm_sum_mulChar_prod_add_mul_stdAddChar_le
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (b : ZMod p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ‖∑ x : ZMod p, χ (∏ a ∈ A, (x + a)) * (stdAddChar (b * x) : ℂ)‖ ≤
      (A.card : ℝ) * Real.sqrt p := by
  rw [show (∑ x : ZMod p, χ (∏ a ∈ A, (x + a)) * (stdAddChar (b * x) : ℂ)) =
      ∑ x : ZMod p, χ (∏ a ∈ A.image (fun a : ZMod p ↦ -a), (x - a)) *
        (stdAddChar (b * x) : ℂ) from
    sum_congr rfl fun _ _ ↦ by
      rw [prod_image (fun _ _ _ _ h ↦ neg_injective h)]
      congr 2; exact prod_congr rfl fun _ _ ↦ by rw [sub_neg_eq_add],
    ← card_image_of_injective A neg_injective]
  exact norm_sum_mulChar_prod_sub_mul_stdAddChar_le hχ b (hA.image _)

/-- Consecutive integer-shift specialization of the Weil--Perelmuter bound: for `k₁ < k₂` with
`k₂ - k₁ ≤ p`, the shifts `(k₁ + 1 : ZMod p), …, (k₂ : ZMod p)` are pairwise distinct, yielding
$\|\sum_x \chi(\prod_{i = k_1 + 1}^{k_2} (x + i)) e_p(b x)\| \le (k_2 - k_1)\sqrt{p}$. -/
public theorem norm_sum_mulChar_Icc_shift_mul_stdAddChar_le
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (b : ZMod p)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hle : k₂ - k₁ ≤ p) :
    ‖∑ x : ZMod p, χ (∏ i ∈ Icc (k₁ + 1) k₂, (x + (i : ZMod p))) *
        (stdAddChar (b * x) : ℂ)‖ ≤ ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt p := by
  set I := Icc (k₁ + 1) k₂
  have hinj : Set.InjOn (fun i : ℕ ↦ (i : ZMod p)) I := fun i hi j hj hij ↦ by
    rw [mem_coe, mem_Icc] at hi hj; rw [natCast_eq_natCast_iff] at hij
    rcases le_total i j with h | h
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h).mp hij) (by omega); omega
    · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' h).mp hij.symm) (by omega); omega
  set A : Finset (ZMod p) := I.image (fun i : ℕ ↦ (i : ZMod p))
  have hcard : A.card = k₂ - k₁ := by rw [card_image_of_injOn hinj, Nat.card_Icc]; omega
  rw [show (∑ x : ZMod p, χ (∏ i ∈ I, (x + (i : ZMod p))) * (stdAddChar (b * x) : ℂ)) =
      ∑ x : ZMod p, χ (∏ a ∈ A, (x + a)) * (stdAddChar (b * x) : ℂ) from
    sum_congr rfl fun _ _ ↦ by rw [prod_image hinj], ← hcard]
  exact norm_sum_mulChar_prod_add_mul_stdAddChar_le hχ b ((nonempty_Icc.mpr (by omega)).image _)

/-! ### 4. Sharpness, non-vacuity, and hypothesis-necessity witnesses -/

/-- **Exact Gauss-sum norm**: for a nontrivial multiplicative character `χ : MulChar (ZMod p) ℂ`
and nonzero additive frequency `b : ZMod p`, `‖∑ x, χ x * stdAddChar (b * x)‖ = √p`. -/
public theorem norm_sum_mulChar_mul_stdAddChar_eq_sqrt {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {b : ZMod p} (hb : b ≠ 0) :
    ‖∑ x : ZMod p, χ x * (stdAddChar (b * x) : ℂ)‖ = Real.sqrt p := by
  let ψ : AddChar (ZMod p) ℂ := (stdAddChar (N := p)).mulShift b
  have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one (isPrimitive_stdAddChar p hb)
  have hsq : gaussSum χ ψ * star (gaussSum χ ψ) = (p : ℂ) := by
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hχ hψ, ZMod.card]
  have hre := congrArg Complex.re hsq
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.natCast_re] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg p)).mp
    (by simpa [gaussSum, ψ, Real.sq_sqrt (Nat.cast_nonneg p)] using hre)

/-- **Sharpness witness**: for `A = {0}` and `b = 1`, the Weil--Perelmuter bound `≤ |A|√p` is
attained with exact equality (`‖sum‖ = √p = |{0}|√p`). -/
public theorem norm_sum_mulChar_singleton_zero_stdAddChar
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    ‖∑ x : ZMod p, χ (∏ a ∈ ({0} : Finset (ZMod p)), (x - a)) *
        (stdAddChar (1 * x) : ℂ)‖ = Real.sqrt p := by
  simpa using norm_sum_mulChar_mul_stdAddChar_eq_sqrt hχ (one_ne_zero : (1 : ZMod p) ≠ 0)

/-- **Non-vacuity witness (`p = 5`, `A = {0, 1}`, Legendre character)**: the hypotheses hold
simultaneously and the character sum evaluates to `-1`, with `‖-1‖ = 1 ≤ (2 - 1)√5`. -/
public theorem nonvacuity_witness_mod_five :
    ∃ (χ : MulChar (ZMod 5) ℂ), χ ≠ 1 ∧
      (∑ x : ZMod 5, χ (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (x - a))) = -1 ∧
      ‖∑ x : ZMod 5, χ (∏ a ∈ ({0, 1} : Finset (ZMod 5)), (x - a))‖ ≤
        ((({0, 1} : Finset (ZMod 5)).card : ℝ) - 1) * Real.sqrt 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨χ, hχ, h1, _⟩ := nonvacuity_coeff_mixedLSeries_mod_five
  rw [coeff_one_mixedLSeries] at h1
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one] at h1
  exact ⟨χ, hχ, h1, norm_sum_mulChar_prod_sub_le hχ (by simp)⟩

/-- **Necessity of `χ ≠ 1`**: for the trivial character `χ = 1`, `A = {0}`, and `b = 0`, the sum
equals `p - 1` (exceeding `1 * √p` for `p = 5`, since `4 > √5`). -/
public theorem sum_one_mulChar_singleton_zero_eq :
    (∑ x : ZMod p, (1 : MulChar (ZMod p) ℂ) (∏ a ∈ ({0} : Finset (ZMod p)), (x - a))) =
      ((p - 1 : ℕ) : ℂ) := by
  have h := (coeff_mixedLSeries_one_singleton_ne_zero (p := p)).1
  rw [coeff_one_mixedLSeries] at h
  simpa only [zero_mul, AddChar.map_zero_eq_one, mul_one] using h

/-- Concrete sharpness counterexample to dropping `χ ≠ 1`: at `p = 5`, `‖sum‖ = 4 > √5`. -/
public theorem counterexample_trivial_mulChar_mod_five :
    ‖∑ x : ZMod 5, (1 : MulChar (ZMod 5) ℂ) (∏ a ∈ ({0} : Finset (ZMod 5)), (x - a))‖ >
      (({0} : Finset (ZMod 5)).card : ℝ) * Real.sqrt 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [sum_one_mulChar_singleton_zero_eq]; simp only [card_singleton, Nat.cast_one, one_mul]
  rw [show (5 - 1 : ℕ) = 4 from rfl]; norm_num; rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Necessity of `A.Nonempty`**: when `A = ∅` and `b = 0`, the empty product is `1`, so the sum
equals `p` (strictly exceeding `0 = |∅| * √p`). -/
public theorem counterexample_empty_set (χ : MulChar (ZMod p) ℂ) :
    ‖∑ x : ZMod p, χ (∏ a ∈ (∅ : Finset (ZMod p)), (x - a))‖ >
      ((∅ : Finset (ZMod p)).card : ℝ) * Real.sqrt p := by
  simp only [prod_empty, map_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    card_empty, Nat.cast_zero, zero_mul, Complex.norm_natCast]
  exact_mod_cast (Fact.out : p.Prime).pos

end ZMod
