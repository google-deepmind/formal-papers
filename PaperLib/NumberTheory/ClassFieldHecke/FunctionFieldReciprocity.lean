module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele
public import Mathlib.Data.ZMod.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Basic

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldChebotarev
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldUniverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Galois.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Global Function-Field Abelian Class Field Theory and Effective Chebotarev Density

Canonical missing-pillar megatheorem for global function-field abelian class field theory and
effective function-field Chebotarev density over finite fields on top of `TauCeti.Place`,
`TauCeti.Divisor`, and `TauCeti.FunctionField.FunctionFieldIdeleGroup`, accompanied by (Lean with
standard axioms)
Artin reciprocity APIs, base-case witnesses, hypothesis-sharpness counterexamples, and standard
`@[megatheorem_corollary]` consequences (including F. K. Schmidt's degree-one idele and divisor
existence theorems).

## Main declarations

* `TauCeti.FunctionField.IsFunctionFieldArtinMap`,
  `TauCeti.FunctionField.IsFunctionFieldArtinMap.quotientMulEquiv`,
  `TauCeti.FunctionField.functionField_classFieldTheory_and_chebotarev`,
  `TauCeti.FunctionField.functionField_reciprocity_and_chebotarev_corollaries`.
-/

@[expose] public section

open TauCeti Filter Asymptotics
open scoped BigOperators

namespace TauCeti.FunctionField

/-! ### 1. Under standard Lean axioms, global Artin reciprocity predicate and consequences -/

section FunctionFieldArtinMap

variable (Fq K L : Type*) [Field Fq] [Fintype Fq] [Field K] [Field L]
  [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L] [Algebra.IsIntegral K L]

/-- Global function-field Artin reciprocity predicate on $\theta : \mathbb{A}_K^\times \to*
\mathrm{Gal}(L/K)$ for a subgroup $H \le \mathbb{A}_K^\times$: $\theta$ is surjective with kernel
$H$, restricts on $\mathbb{F}_L$ to $\mathrm{Frob}_{\mathbb{F}_L/\mathbb{F}_q}^{\deg(z)}$, and
sends every completion uniformizer at a place $P$ with $\widehat{\mathcal{O}}_P^\times \le H$ to an
unramified local Artin symbol at $P$. -/
def IsFunctionFieldArtinMap (H : Subgroup (FunctionFieldIdeleGroup Fq K))
    (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)) : Prop :=
  Function.Surjective θ ∧ θ.ker = H ∧
    (∀ z : FunctionFieldIdeleGroup Fq K,
      IsFrobeniusCompatibleAtDeg Fq K L (θ z) (ideleDegree z)) ∧
    ∀ P : Place Fq K, localUnitIdeleSubgroup P ≤ H →
      ∀ u : P.Completionˣ, P.completionPlace.ord (u : P.Completion) = 1 →
        HasUnramifiedPlaceArtinSymbol Fq K L P (θ (ofPlaceCompletionUnits P u))

/-- Unfolding characterization of `IsFunctionFieldArtinMap`. -/
@[grind =]
theorem isFunctionFieldArtinMap_iff (H : Subgroup (FunctionFieldIdeleGroup Fq K))
    (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)) :
    IsFunctionFieldArtinMap Fq K L H θ ↔
      Function.Surjective θ ∧ θ.ker = H ∧
        (∀ z : FunctionFieldIdeleGroup Fq K,
          IsFrobeniusCompatibleAtDeg Fq K L (θ z) (ideleDegree z)) ∧
        ∀ P : Place Fq K, localUnitIdeleSubgroup P ≤ H →
          ∀ u : P.Completionˣ, P.completionPlace.ord (u : P.Completion) = 1 →
            HasUnramifiedPlaceArtinSymbol Fq K L P (θ (ofPlaceCompletionUnits P u)) := Iff.rfl

variable {Fq K L} {H : Subgroup (FunctionFieldIdeleGroup Fq K)}
  {θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)}

/-- A global function-field Artin map is surjective onto $\mathrm{Gal}(L/K)$. -/
lemma IsFunctionFieldArtinMap.surjective (hθ : IsFunctionFieldArtinMap Fq K L H θ) :
    Function.Surjective θ := hθ.1

/-- The kernel of a global function-field Artin map is $H$. -/
lemma IsFunctionFieldArtinMap.ker_eq (hθ : IsFunctionFieldArtinMap Fq K L H θ) : θ.ker = H := hθ.2.1

/-- A global function-field Artin map sends each idele $z$ to an automorphism Frobenius-compatible
at degree $\deg(z)$. -/
lemma IsFunctionFieldArtinMap.isFrobeniusCompatibleAtDeg (hθ : IsFunctionFieldArtinMap Fq K L H θ)
    (z : FunctionFieldIdeleGroup Fq K) :
    IsFrobeniusCompatibleAtDeg Fq K L (θ z) (ideleDegree z) := hθ.2.2.1 z

/-- At any place $P$ with $\widehat{\mathcal{O}}_P^\times \le H$, a global function-field Artin
map sends every completion uniformizer of order $1$ to an unramified local Artin symbol at $P$. -/
lemma IsFunctionFieldArtinMap.hasUnramifiedPlaceArtinSymbol
    (hθ : IsFunctionFieldArtinMap Fq K L H θ) {P : Place Fq K} (hP : localUnitIdeleSubgroup P ≤ H)
    {u : P.Completionˣ} (hu : P.completionPlace.ord (u : P.Completion) = 1) :
    HasUnramifiedPlaceArtinSymbol Fq K L P (θ (ofPlaceCompletionUnits P u)) := hθ.2.2.2 P hP u hu

/-- Canonical Artin reciprocity isomorphism $\mathbb{A}_K^\times / H \simeq* \mathrm{Gal}(L/K)$. -/
noncomputable def IsFunctionFieldArtinMap.quotientMulEquiv
    (hθ : IsFunctionFieldArtinMap Fq K L H θ) :
    (FunctionFieldIdeleGroup Fq K ⧸ H) ≃* (L ≃ₐ[K] L) :=
  (QuotientGroup.congr H θ.ker (MulEquiv.refl _) (by simpa using hθ.ker_eq.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective θ hθ.surjective)

/-- Unfolding identity for `IsFunctionFieldArtinMap.quotientMulEquiv`. -/
lemma IsFunctionFieldArtinMap.quotientMulEquiv_def (hθ : IsFunctionFieldArtinMap Fq K L H θ) :
    hθ.quotientMulEquiv =
      (QuotientGroup.congr H θ.ker (MulEquiv.refl _) (by simpa using hθ.ker_eq.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective θ hθ.surjective) := rfl

/-- Evaluating `quotientMulEquiv` on the coset of an idele $z$ yields $\theta(z)$. -/
@[simp, grind =]
lemma IsFunctionFieldArtinMap.quotientMulEquiv_mk (hθ : IsFunctionFieldArtinMap Fq K L H θ)
    (z : FunctionFieldIdeleGroup Fq K) : hθ.quotientMulEquiv (QuotientGroup.mk z) = θ z := by
  simp only [quotientMulEquiv_def, MulEquiv.trans_apply, QuotientGroup.congr_mk,
    MulEquiv.refl_apply]; rfl

/-- Applying the inverse of `quotientMulEquiv` to $\theta(z)$ recovers the coset of $z$. -/
@[simp, grind =]
lemma IsFunctionFieldArtinMap.quotientMulEquiv_symm_apply (hθ : IsFunctionFieldArtinMap Fq K L H θ)
    (z : FunctionFieldIdeleGroup Fq K) :
    hθ.quotientMulEquiv.symm (θ z) = QuotientGroup.mk z :=
  hθ.quotientMulEquiv.injective (by rw [MulEquiv.apply_symm_apply, hθ.quotientMulEquiv_mk])

/-- The cardinality of $\mathrm{Gal}(L/K)$ equals the index $[\mathbb{A}_K^\times : H]$. -/
theorem IsFunctionFieldArtinMap.card_gal_eq_index (hθ : IsFunctionFieldArtinMap Fq K L H θ) :
    Nat.card (L ≃ₐ[K] L) = H.index := by
  rw [Subgroup.index_eq_card]; exact (Nat.card_congr hθ.quotientMulEquiv.toEquiv).symm

/-- **Uniformizer independence**: whenever $\widehat{\mathcal{O}}_P^\times \le H$, any two
completion uniformizers of valuation $1$ map to the same element of $\mathrm{Gal}(L/K)$. -/
theorem IsFunctionFieldArtinMap.apply_ofPlaceCompletionUnits_eq_of_ord_one
    (hθ : IsFunctionFieldArtinMap Fq K L H θ) {P : Place Fq K} (hP : localUnitIdeleSubgroup P ≤ H)
    {u₁ u₂ : P.Completionˣ} (hu₁ : P.completionPlace.ord (u₁ : P.Completion) = 1)
    (hu₂ : P.completionPlace.ord (u₂ : P.Completion) = 1) :
    θ (ofPlaceCompletionUnits P u₁) = θ (ofPlaceCompletionUnits P u₂) := by
  let w : P.Completionˣ := u₁ * u₂⁻¹
  have hw_ord : P.completionPlace.ord (w : P.Completion) = 0 := by
    rw [show (w : P.Completion) = (u₁ : P.Completion) * (u₂ : P.Completion)⁻¹ by simp [w],
      P.completionPlace.ord_mul u₁.ne_zero (inv_ne_zero u₂.ne_zero),
      P.completionPlace.ord_inv, hu₁, hu₂, add_neg_cancel]
  have hw_mem : w ∈ P.completionPlace.integers.toSubring.toSubmonoid.units :=
    ⟨P.completionPlace.mem_integers_iff_ord_nonneg.mpr hw_ord.ge,
     P.completionPlace.mem_integers_iff_ord_nonneg.mpr <| by
       rw [Units.coeHom_apply, Units.val_inv_eq_inv_val, P.completionPlace.ord_inv, hw_ord,
         neg_zero]⟩
  have hker : θ (ofPlaceCompletionUnits P w) = 1 :=
    MonoidHom.mem_ker.mp (hθ.ker_eq.symm ▸ hP ⟨w, hw_mem, rfl⟩)
  rw [show u₁ = w * u₂ by simp [w], map_mul, map_mul, hker, one_mul]

/-- **Unconditional geometricity deduction**: if a finite extension $L/K$ admits a global Artin
map with kernel $H$ containing a degree-$1$ idele $a \in H$, then $\mathbb{F}_q$ is integrally
closed in $L$. -/
theorem IsFunctionFieldArtinMap.isIntegrallyClosedIn_of_mem_ideleDegree_one
    [FiniteDimensional K L] (hK : IsFunctionField Fq K)
    (hθ : IsFunctionFieldArtinMap Fq K L H θ) {a : FunctionFieldIdeleGroup Fq K}
    (ha : a ∈ H) (hdeg : ideleDegree a = 1) : IsIntegrallyClosedIn Fq L := by
  have _ : FiniteDimensional Fq (algebraicClosure Fq L) :=
    (hK.finite_extension (E := L)).finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure Fq L) := Module.finite_of_finite Fq
  have hker : θ a = 1 := MonoidHom.mem_ker.mp (hθ.ker_eq.symm ▸ ha)
  have hfrob := hθ.isFrobeniusCompatibleAtDeg a
  rw [isFrobeniusCompatibleAtDeg_iff, hker, map_one, hdeg, zpow_one] at hfrob
  have hord := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq L)
  rw [← constantFieldFrobenius_def, ← hfrob, orderOf_one] at hord
  exact isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mpr hord.symm

/-- **Trivial Artin symbol implies complete splitting**: in a finite Galois extension $L/K$ of
$K/\mathbb{F}_q$, any place $P$ with unramified Artin symbol $1$ splits completely in $L$. -/
theorem HasUnramifiedPlaceArtinSymbol.isSplitCompletely [FiniteDimensional K L] [IsGalois K L]
    (hK : IsFunctionField Fq K) {P : Place Fq K}
    (hP : HasUnramifiedPlaceArtinSymbol Fq K L P 1) :
    P.IsSplitCompletely (k' := Fq) (F' := L) := by
  obtain ⟨hunram, Q, hQ, h1mem, hfrob⟩ := hP
  have _ : FiniteDimensional Fq (Q.restrict Fq K).ResidueField :=
    hQ ▸ P.finiteDimensional_residueField hK
  have _ : FiniteDimensional Fq Q.ResidueField :=
    Q.finiteDimensional_residueField (hK.finite_extension (E := L))
  let _ : Fintype (Q.restrict Fq K).ResidueField := @Fintype.ofFinite _ (Module.finite_of_finite Fq)
  let _ : Fintype Q.ResidueField := @Fintype.ofFinite _ (Module.finite_of_finite Fq)
  let n : ℕ := Fintype.card Fq ^ P.degree
  have hcard_base : Fintype.card (Q.restrict Fq K).ResidueField = n := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := (Q.restrict Fq K).ResidueField),
      ← Place.degree_eq_finrank, hQ]
  have hn_gt : 1 < n := Nat.one_lt_pow
    (by have := P.one_le_degree_of_isFunctionField hK; omega) Fintype.one_lt_card
  let f : Polynomial Q.ResidueField := Polynomial.X ^ n - Polynomial.X
  have hf_deg : f.natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hn_gt),
      Polynomial.natDegree_X_pow]
  have hcard_le : Fintype.card Q.ResidueField ≤ n := by
    have hsub : (Finset.univ : Finset Q.ResidueField).val ⊆ f.roots := fun x _ ↦
      (Polynomial.mem_roots fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_deg; omega).mpr <|
        by
          have h1 : (⟨(1 : L ≃ₐ[K] L), h1mem⟩ : Q.integers.decompositionSubgroup K) = 1 := rfl
          have hx := hfrob x; rw [h1, map_one, AlgEquiv.one_apply] at hx
          simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X]; exact sub_eq_zero.mpr hx.symm
    exact (Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)).trans
      ((Polynomial.card_roots' f).trans hf_deg.le)
  rw [show Fintype.card Q.ResidueField = n ^ Q.relativeDegree Fq K by
    rw [← hcard_base, Place.relativeDegree_def,
      Module.card_eq_pow_finrank (K := (Q.restrict Fq K).ResidueField) (V := Q.ResidueField)]]
    at hcard_le
  have hrel_le : Q.relativeDegree Fq K ≤ 1 := by
    by_contra! hgt
    have := (pow_one n).symm.trans_lt (Nat.pow_lt_pow_right hn_gt hgt); omega
  exact hQ ▸ (Place.isSplitCompletely_iff_ramificationIdx_eq_one_and_relativeDegree_eq_one Q).mpr
    ⟨hunram.ramificationIdx_eq_one hQ, le_antisymm hrel_le (Place.one_le_relativeDegree Fq K Q)⟩

end FunctionFieldArtinMap

/-! ### 2. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

private lemma subsingleton_gal_self (K : Type*) [Field K] : Subsingleton (K ≃ₐ[K] K) :=
  ⟨fun a b ↦ AlgEquiv.ext fun x ↦ (a.commutes x).trans (b.commutes x).symm⟩

private lemma card_conjClasses_carrier_one {G : Type*} [Group G] :
    Nat.card (ConjClasses.carrier (ConjClasses.mk (1 : G))) = 1 := by
  have hset : ConjClasses.carrier (ConjClasses.mk (1 : G)) = {1} := by
    ext g; simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma card_conjClasses_carrier_eq_one_of_comm {G : Type*} [Group G] [IsMulCommutative G]
    (g : G) : Nat.card (ConjClasses.carrier (ConjClasses.mk g)) = 1 := by
  have hset : ConjClasses.carrier (ConjClasses.mk g) = {g} := by
    ext τ
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      Set.mem_singleton_iff, isConj_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
    rw [IsMulCommutative.is_comm.comm c τ, mul_assoc, mul_inv_cancel, mul_one] at hc; exact hc
  rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : 2 * k + 1 ≤ 2 ^ k := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ j hj ihj => rw [pow_succ]; omega
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hlin
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma mul_rpow_half_lt_div {q C : ℝ} (hq : 2 ≤ q) {k : ℕ}
    (hk : 2 * (⌊3 * C⌋₊ + 4) ≤ k) : C * q ^ ((k : ℝ) / 2) < q ^ k / (k : ℝ) := by
  let m : ℕ := k / 2
  have hm4 : 4 ≤ m := by omega
  have hq_pos : 0 < q := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_ge : (m : ℝ) ^ 2 ≤ q ^ ((k : ℝ) / 2) :=
    calc (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow_of_four_le hm4
      _ ≤ q ^ m := pow_le_pow_left₀ (by norm_num) hq m
      _ = q ^ (m : ℝ) := (Real.rpow_natCast q m).symm
      _ ≤ q ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) <| by
          have : (2 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
          linarith
  have hC_lt : C < (m : ℝ) ^ 2 / (k : ℝ) := by
    have hfl : 3 * C < (⌊3 * C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (3 * C)
    have hm_ge : (⌊3 * C⌋₊ : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast (show ⌊3 * C⌋₊ + 4 ≤ m by omega)
    have hk_le : (k : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (show k ≤ 2 * m + 1 by omega)
    have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    rw [lt_div_iff₀ hk_pos]; nlinarith
  calc C * q ^ ((k : ℝ) / 2)
      < (q ^ ((k : ℝ) / 2) / (k : ℝ)) * q ^ ((k : ℝ) / 2) :=
        mul_lt_mul_of_pos_right (hC_lt.trans_le (div_le_div_of_nonneg_right hq_half_ge hk_pos.le))
          (Real.rpow_pos_of_pos hq_pos _)
    _ = q ^ k / (k : ℝ) := by
        rw [show q ^ k = q ^ ((k : ℝ) / 2) * q ^ ((k : ℝ) / 2) by
          rw [← Real.rpow_add hq_pos, add_halves, Real.rpow_natCast]]; ring

/-- **Trivial-extension base case for function-field CFT (under standard Lean axioms)**: on any
algebraic function
field $K/\mathbb{F}_q$ (not necessarily geometric), $1 : \mathbb{A}_K^\times \to* \mathrm{Gal}(K/K)$
satisfies `TauCeti.FunctionField.IsFunctionFieldArtinMap` for $H = \top$. -/
theorem isFunctionFieldArtinMap_self {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K]
    [Algebra Fq K] (hK : IsFunctionField Fq K) : IsFunctionFieldArtinMap Fq K K ⊤ 1 := by
  have _ := subsingleton_gal_self K
  have _ : FiniteDimensional Fq (algebraicClosure Fq K) := hK.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure Fq K) := Module.finite_of_finite Fq
  refine ⟨fun g ↦ ⟨1, Subsingleton.elim _ g⟩, eq_top_iff.mpr fun _ _ ↦ rfl, fun z ↦ ?_,
    fun P _ _ _ ↦ hasUnramifiedPlaceArtinSymbol_self hK P⟩
  rw [isFrobeniusCompatibleAtDeg_iff, MonoidHom.one_apply, map_one]
  let m : ℕ := Module.finrank Fq (algebraicClosure Fq K)
  obtain ⟨t, ht⟩ : (m : ℤ) ∣ ideleDegree z := by
    rw [ideleDegree_def, finsum_eq_sum _ (hasFiniteSupport_completionOrd_mul_degree z)]
    exact Finset.dvd_sum fun P _ ↦
      dvd_mul_of_dvd_left (by exact_mod_cast Place.finrank_algebraicClosure_dvd_degree P) _
  have hpow : (constantFieldFrobenius Fq K) ^ m = 1 := by
    dsimp only [m]; rw [constantFieldFrobenius_def,
      ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq K),
      pow_orderOf_eq_one]
  rw [ht, zpow_mul, zpow_natCast, hpow, one_zpow]

section QuadraticConstantWitness

@[local instance] private lemma fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev gf9 : Type := GaloisField 3 2

@[instance_reducible, local instance]
private noncomputable def instAlgRatFuncGF9 : Algebra (RatFunc (ZMod 3)) (RatFunc gf9) :=
  (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap (ZMod 3) gf9))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap (ZMod 3) gf9).injective))).toAlgebra

private lemma algebraMap_ratFuncGF9_X :
    algebraMap (RatFunc (ZMod 3)) (RatFunc gf9) RatFunc.X = RatFunc.X := by
  change RatFunc.mapRingHom _ _ RatFunc.X = RatFunc.X
  rw [← RatFunc.algebraMap_X, RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
    Polynomial.map_X, RatFunc.algebraMap_X]

@[local instance] private lemma instTowerZMod3RatFuncGF9 :
    IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) :=
  TauCeti.RatFunc.isScalarTower_of_algebraMap_C fun c ↦ by
    change RatFunc.mapRingHom _ _ (RatFunc.C c) = RatFunc.C (algebraMap (ZMod 3) gf9 c)
    rw [← RatFunc.algebraMap_C, RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
      Polynomial.map_C, RatFunc.algebraMap_C]

@[local instance] private lemma finiteDimensional_ratFuncGF9 :
    FiniteDimensional (RatFunc (ZMod 3)) (RatFunc gf9) :=
  finiteDimensional_of_constantCompositum_eq_top (k := ZMod 3)
    (constantCompositum_ratFunc_eq_top algebraMap_ratFuncGF9_X)

private lemma finrank_ratFuncGF9 : Module.finrank (RatFunc (ZMod 3)) (RatFunc gf9) = 2 := by
  have h := finrank_constantCompositum_eq_finrank_of_isSeparable
    (k := ZMod 3) (RatFunc (ZMod 3)) gf9 (RatFunc gf9)
    (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc (ZMod 3)))
  rw [constantCompositum_ratFunc_eq_top algebraMap_ratFuncGF9_X,
    IntermediateField.finrank_top'] at h
  exact h.trans (GaloisField.finrank 3 (by decide : 2 ≠ 0))

private noncomputable def frobGF9 : gf9 ≃ₐ[ZMod 3] gf9 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) gf9

private noncomputable def quadConstAut : RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9 :=
  AlgEquiv.ofCommutes (TauCeti.RatFunc.mapRingEquiv frobGF9.toRingEquiv) fun w ↦
    RatFunc.mapRingEquiv_algebraMap_ratFunc algebraMap_ratFuncGF9_X frobGF9.commutes w

private lemma frobGF9_orderOf : orderOf frobGF9 = 2 := by
  rw [frobGF9, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    GaloisField.finrank 3 (by decide : 2 ≠ 0)]

private lemma quadConstAut_ne_one : quadConstAut ≠ 1 := fun h1 ↦ by
  have hf1 : frobGF9 = 1 := AlgEquiv.ext fun c ↦ RatFunc.C_injective <| by
    have hc : quadConstAut (RatFunc.C c) = RatFunc.C c := by rw [h1]; rfl
    rwa [show quadConstAut (RatFunc.C c) = RatFunc.C (frobGF9 c) from
      TauCeti.RatFunc.mapRingEquiv_C frobGF9.toRingEquiv c] at hc
  have hord := frobGF9_orderOf; rw [hf1, orderOf_one] at hord; omega

private lemma quadConstAut_sq : quadConstAut ^ 2 = 1 := by
  have hf2 : frobGF9 ^ 2 = 1 := by
    have h := pow_orderOf_eq_one frobGF9; rwa [frobGF9_orderOf] at h
  refine AlgEquiv.ext fun x ↦ ?_
  change (TauCeti.RatFunc.mapRingEquiv frobGF9.toRingEquiv)
    (TauCeti.RatFunc.mapRingEquiv frobGF9.toRingEquiv x) = x
  rw [← RingEquiv.trans_apply, ← TauCeti.RatFunc.mapRingEquiv_trans,
    show frobGF9.toRingEquiv.trans frobGF9.toRingEquiv = RingEquiv.refl gf9 from
      RingEquiv.ext fun c ↦ by simpa [sq] using AlgEquiv.congr_fun hf2 c,
    TauCeti.RatFunc.mapRingEquiv_refl, RingEquiv.refl_apply]

private lemma card_gal_ratFuncGF9 :
    Nat.card (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) = 2 := by
  have hle : Nat.card (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) ≤ 2 :=
    calc Nat.card (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9)
        ≤ Nat.card (RatFunc gf9 →ₐ[RatFunc (ZMod 3)] RatFunc gf9) :=
          Nat.card_le_card_of_injective AlgEquiv.toAlgHom fun _ _ h ↦
            AlgEquiv.ext (AlgHom.congr_fun h)
      _ ≤ Module.finrank (RatFunc (ZMod 3)) (RatFunc gf9) :=
          card_algHom_le_finrank (RatFunc (ZMod 3)) (RatFunc gf9) (RatFunc gf9)
      _ = 2 := finrank_ratFuncGF9
  have hge : 2 ≤ Nat.card (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) := by
    simpa using Nat.card_le_card_of_injective
      (fun i : Fin 2 ↦ if i.val = 0 then (1 : RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9)
        else quadConstAut) fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [quadConstAut_ne_one, quadConstAut_ne_one.symm]
  omega

private lemma isGalois_ratFuncGF9 : IsGalois (RatFunc (ZMod 3)) (RatFunc gf9) :=
  IsGalois.of_card_aut_eq_finrank (RatFunc (ZMod 3)) (RatFunc gf9)
    (card_gal_ratFuncGF9.trans finrank_ratFuncGF9.symm)

private lemma gal_ratFuncGF9_eq_one_or_aut (g : RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) :
    g = 1 ∨ g = quadConstAut := by
  classical
  let _ := Fintype.ofFinite (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9)
  have huniv : ({1, quadConstAut} : Finset _) = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_pair quadConstAut_ne_one.symm, ← Nat.card_eq_fintype_card, card_gal_ratFuncGF9]
  simpa using (huniv ▸ Finset.mem_univ g : g ∈ ({1, quadConstAut} : Finset _))

private lemma mem_algebraicClosure_ratFuncGF9_iff {x : RatFunc gf9} :
    x ∈ algebraicClosure (ZMod 3) (RatFunc gf9) ↔ ∃ c : gf9, RatFunc.C c = x := by
  have halg : algebraicClosure (ZMod 3) (RatFunc gf9) =
      (⊥ : IntermediateField gf9 (RatFunc gf9)).restrictScalars (ZMod 3) :=
    ((IsFunctionField.ratFunc (ZMod 3)).finite_extension).algebraicClosure_eq_restrictScalars_bot
      (IsFunctionField.ratFunc gf9)
      (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc gf9))
  rw [halg, IntermediateField.mem_restrictScalars, IntermediateField.mem_bot, Set.mem_range]
  simp [RatFunc.algebraMap_eq_C]

private lemma finrank_algebraicClosure_ratFuncGF9 :
    Module.finrank (ZMod 3) (algebraicClosure (ZMod 3) (RatFunc gf9)) = 2 := by
  let f : gf9 →ₐ[ZMod 3] algebraicClosure (ZMod 3) (RatFunc gf9) :=
    { toFun := fun c ↦ ⟨RatFunc.C c, mem_algebraicClosure_ratFuncGF9_iff.mpr ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one RatFunc.C)
      map_mul' := fun a b ↦ Subtype.ext (map_mul RatFunc.C a b)
      map_zero' := Subtype.ext (map_zero RatFunc.C)
      map_add' := fun a b ↦ Subtype.ext (map_add RatFunc.C a b)
      commutes' := fun a ↦ Subtype.ext <| by
        change RatFunc.C (algebraMap (ZMod 3) gf9 a) = algebraMap (ZMod 3) (RatFunc gf9) a
        rw [IsScalarTower.algebraMap_apply (ZMod 3) gf9 (RatFunc gf9), RatFunc.algebraMap_eq_C] }
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ RatFunc.C_injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨c, hc⟩ :=
          mem_algebraicClosure_ratFuncGF9_iff.mp x.property; exact ⟨c, Subtype.ext hc⟩⟩
  rw [← (AlgEquiv.ofBijective f hbij).toLinearEquiv.finrank_eq,
    GaloisField.finrank 3 (by decide : 2 ≠ 0)]

private lemma galRestrictConstantField_quadConstAut :
    galRestrictConstantField (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) quadConstAut =
      constantFieldFrobenius (ZMod 3) (RatFunc gf9) := by
  ext x
  obtain ⟨c, hc⟩ := mem_algebraicClosure_ratFuncGF9_iff.mp x.property
  rw [galRestrictConstantField_apply_coe, constantFieldFrobenius_apply, SubmonoidClass.coe_pow,
    ← hc, show quadConstAut (RatFunc.C c) = RatFunc.C (frobGF9 c) from
      TauCeti.RatFunc.mapRingEquiv_C frobGF9.toRingEquiv c, ← map_pow]; rfl

private lemma orderOf_constantFieldFrobenius_ratFuncGF9 :
    orderOf (constantFieldFrobenius (ZMod 3) (RatFunc gf9)) = 2 := by
  have _ : FiniteDimensional (ZMod 3) (algebraicClosure (ZMod 3) (RatFunc gf9)) :=
    ((IsFunctionField.ratFunc (ZMod 3)).finite_extension).finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure (ZMod 3) (RatFunc gf9)) := Module.finite_of_finite (ZMod 3)
  rw [constantFieldFrobenius_def, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    finrank_algebraicClosure_ratFuncGF9]

/-- **Nontrivial quadratic constant-field witness for function-field CFT (in Lean with standard
axioms)**: on
$\mathbb{F}_9(T) / \mathbb{F}_3(T)$, the index-$2$ subgroup
$H = \{z \in \mathbb{A}_{\mathbb{F}_3(T)}^\times : 2 \mid \deg(z)\}$ contains $K^\times$ and
admits the Artin homomorphism $\theta(z) = \tau^{\deg(z)}$ satisfying
`TauCeti.FunctionField.IsFunctionFieldArtinMap`. -/
theorem exists_nontrivial_isFunctionFieldArtinMap_quadConstExt :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 3) L) (_ : Algebra (RatFunc (ZMod 3)) L)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) L)
      (_ : FiniteDimensional (RatFunc (ZMod 3)) L) (_ : IsGalois (RatFunc (ZMod 3)) L)
      (_ : IsMulCommutative (L ≃ₐ[RatFunc (ZMod 3)] L))
      (H : Subgroup (FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3))))
      (θ : FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3)) →* (L ≃ₐ[RatFunc (ZMod 3)] L)),
      Module.finrank (RatFunc (ZMod 3)) L = 2 ∧ H.index = 2 ∧
        (∀ z, z ∈ H ↔ (2 : ℤ) ∣ ideleDegree z) ∧
        (functionFieldPrincipalIdeleHom (IsFunctionField.ratFunc (ZMod 3))).range ≤ H ∧
        IsFunctionFieldArtinMap (ZMod 3) (RatFunc (ZMod 3)) L H θ := by
  have _ := isGalois_ratFuncGF9
  have _ : IsMulCommutative (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) := ⟨⟨fun a b ↦ by
    rcases gal_ratFuncGF9_eq_one_or_aut a with rfl | rfl <;>
      rcases gal_ratFuncGF9_eq_one_or_aut b with rfl | rfl <;> simp⟩⟩
  let θ : FunctionFieldIdeleGroup (ZMod 3) (RatFunc (ZMod 3)) →*
      (RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9) :=
    { toFun := fun z ↦ quadConstAut ^ ideleDegree z
      map_one' := by rw [ideleDegree_one, zpow_zero]
      map_mul' := fun x y ↦ by rw [ideleDegree_mul, zpow_add] }
  have hθ_artin : IsFunctionFieldArtinMap (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) θ.ker θ := by
    refine ⟨fun g ↦ ?_, rfl, fun z ↦ ?_, fun P _ u hu ↦ ?_⟩
    · rcases gal_ratFuncGF9_eq_one_or_aut g with rfl | rfl
      · exact ⟨1, map_one _⟩
      · obtain ⟨z, hz⟩ := exists_ideleDegree_eq_degree (Place.infty (ZMod 3))
        rw [Place.degree_infty, Nat.cast_one] at hz
        exact ⟨z, by change quadConstAut ^ ideleDegree z = quadConstAut; rw [hz, zpow_one]⟩
    · rw [isFrobeniusCompatibleAtDeg_iff]
      change galRestrictConstantField (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9)
        (quadConstAut ^ ideleDegree z) = _
      rw [map_zpow, galRestrictConstantField_quadConstAut]
    · change HasUnramifiedPlaceArtinSymbol (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) P
        (quadConstAut ^ ideleDegree (ofPlaceCompletionUnits P u))
      rw [ideleDegree_ofPlaceCompletionUnits, hu, mul_one]
      have hL : IsFunctionField (ZMod 3) (RatFunc gf9) :=
        (IsFunctionField.ratFunc (ZMod 3)).finite_extension
      have hunram : P.IsUnramified (k' := ZMod 3) (F' := RatFunc gf9) := by
        rw [Place.isUnramified_iff]
        refine ⟨Place.restrict_surjective hL P, fun Q _ ↦ ⟨?_, ?_⟩⟩
        · let Q' : Place gf9 (RatFunc gf9) := Place.constantsEquiv (ZMod 3) gf9 (RatFunc gf9) Q
          simpa only [Q', Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
            Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
              (k := ZMod 3) (constantCompositum_ratFunc_eq_top algebraMap_ratFuncGF9_X) Q'
        · have _ : FiniteDimensional (ZMod 3) Q.ResidueField := Q.finiteDimensional_residueField hL
          exact Algebra.isSeparable_tower_top_of_isSeparable (ZMod 3)
            (Q.restrict (ZMod 3) (RatFunc (ZMod 3))).ResidueField Q.ResidueField
      obtain ⟨σ, hσ⟩ := exists_hasUnramifiedPlaceArtinSymbol (IsFunctionField.ratFunc (ZMod 3))
        hunram
      have hne : constantFieldFrobenius (ZMod 3) (RatFunc gf9) ≠ 1 := fun h1 ↦ by
        have := orderOf_constantFieldFrobenius_ratFuncGF9; rw [h1, orderOf_one] at this; omega
      have hres : galRestrictConstantField (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) σ =
          galRestrictConstantField (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9)
            (quadConstAut ^ (P.degree : ℤ)) := by
        rw [(isFrobeniusCompatibleAtDeg_iff _ _ _ _ _).mp hσ.isFrobeniusCompatibleAtDeg, map_zpow,
          galRestrictConstantField_quadConstAut]
      have hσ_eq : σ = quadConstAut ^ (P.degree : ℤ) := by
        rcases gal_ratFuncGF9_eq_one_or_aut σ with h1 | h1 <;>
          rcases gal_ratFuncGF9_eq_one_or_aut (quadConstAut ^ (P.degree : ℤ)) with h2 | h2 <;>
          simp_all [galRestrictConstantField_quadConstAut, hne.symm]
      rwa [hσ_eq] at hσ
  have hker_iff : ∀ z, z ∈ θ.ker ↔ (2 : ℤ) ∣ ideleDegree z := fun z ↦ by
    rw [MonoidHom.mem_ker]; change quadConstAut ^ ideleDegree z = 1 ↔ _
    rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_prime quadConstAut_sq quadConstAut_ne_one,
      Nat.cast_ofNat]
  refine ⟨RatFunc gf9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, θ.ker, θ, finrank_ratFuncGF9,
    by rw [← hθ_artin.card_gal_eq_index, card_gal_ratFuncGF9], hker_iff, ?_, hθ_artin⟩
  rintro _ ⟨x, rfl⟩; rw [hker_iff, ideleDegree_principal]; exact dvd_zero 2

/-- **Sharpness of `IsFrobeniusCompatibleAtDeg` in function-field Chebotarev (in Lean with standard
axioms)**: in
$\mathbb{F}_9(T) / \mathbb{F}_3(T)$, $\sigma = 1$ fails `IsFrobeniusCompatibleAtDeg` at every odd
degree $n$, so its Chebotarev count vanishes identically on odd degrees and cannot match $3^n / n$
up to $O(3^{n/2})$. -/
theorem exists_not_effective_chebotarev_without_frobeniusCompatible :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 3) L) (_ : Algebra (RatFunc (ZMod 3)) L)
      (_ : IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) L)
      (_ : FiniteDimensional (RatFunc (ZMod 3)) L) (_ : IsGalois (RatFunc (ZMod 3)) L)
      (σ : L ≃ₐ[RatFunc (ZMod 3)] L),
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        |(chebotarevPlaceCount (ZMod 3) (RatFunc (ZMod 3)) L ∅ (ConjClasses.mk σ) n : ℝ) -
          ((Module.finrank (ZMod 3) (algebraicClosure (ZMod 3) L) : ℝ) *
            (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
            (Module.finrank (RatFunc (ZMod 3)) L : ℝ)) *
            ((Nat.card (ZMod 3) : ℝ) ^ n / (n : ℝ))| ≤
          C * (Nat.card (ZMod 3) : ℝ) ^ ((n : ℝ) / 2) := by
  have _ := isGalois_ratFuncGF9
  refine ⟨RatFunc gf9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 1, fun ⟨C, _, hbound⟩ ↦ ?_⟩
  let n : ℕ := 2 * (⌊3 * C⌋₊ + 4) + 1
  have hcount : chebotarevPlaceCount (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) ∅
      (ConjClasses.mk (1 : RatFunc gf9 ≃ₐ[RatFunc (ZMod 3)] RatFunc gf9)) n = 0 := by
    rw [chebotarevPlaceCount_def]
    suffices {P : Place (ZMod 3) (RatFunc (ZMod 3)) | P ∉ (∅ : Set _) ∧ P.degree = n ∧
        P ∈ placeFrobeniusSet (ZMod 3) (RatFunc (ZMod 3)) (RatFunc gf9) (ConjClasses.mk 1)} = ∅ by
      rw [this, Set.ncard_empty]
    refine Set.eq_empty_of_forall_notMem fun P hP ↦ ?_
    have hfrob := ((mem_placeFrobeniusSet_mk_iff (ZMod 3) (RatFunc (ZMod 3))
      (RatFunc gf9)).mp hP.2.2).isFrobeniusCompatibleAtDeg
    rw [isFrobeniusCompatibleAtDeg_iff, map_one, hP.2.1] at hfrob
    have hdvd : (2 : ℤ) ∣ (n : ℤ) := by
      rw [← (show (orderOf (constantFieldFrobenius (ZMod 3) (RatFunc gf9)) : ℤ) = 2 by
        exact_mod_cast orderOf_constantFieldFrobenius_ratFuncGF9)]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hfrob.symm
    omega
  have hb := hbound n (by omega)
  rw [hcount, Nat.cast_zero, zero_sub, abs_neg, finrank_algebraicClosure_ratFuncGF9,
    finrank_ratFuncGF9, card_conjClasses_carrier_one, Nat.card_zmod] at hb
  norm_num at hb; rw [abs_of_nonneg (by positivity)] at hb
  exact (mul_rpow_half_lt_div (q := 3) (C := C) (by norm_num) (k := n) (by omega)).not_ge hb

end QuadraticConstantWitness

/-- **Sharpness of `H.FiniteIndex` in function-field CFT (under standard Lean axioms)**: the
principal idele
subgroup $\mathbb{F}_q(T)^\times \le \mathbb{A}_{\mathbb{F}_q(T)}^\times$ does NOT have finite
index, because `ideleDegree` vanishes on principal ideles and surjects onto $\mathbb{Z}$. -/
theorem not_finiteIndex_range_functionFieldPrincipalIdeleHom_ratFunc (Fq : Type*) [Field Fq] :
    ¬ (functionFieldPrincipalIdeleHom (IsFunctionField.ratFunc Fq)).range.FiniteIndex := by
  intro hfin
  set H := (functionFieldPrincipalIdeleHom (IsFunctionField.ratFunc Fq)).range
  have _ : Finite (FunctionFieldIdeleGroup Fq (RatFunc Fq) ⧸ H) :=
    Subgroup.finite_quotient_of_finiteIndex
  let φ : FunctionFieldIdeleGroup Fq (RatFunc Fq) →* Multiplicative ℤ :=
    { toFun := fun z ↦ Multiplicative.ofAdd (ideleDegree z)
      map_one' := by rw [ideleDegree_one, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [ideleDegree_mul, ofAdd_add] }
  have hH_ker : H ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩; rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (ideleDegree (functionFieldPrincipalIdeleHom _ x)) = 1
    rw [ideleDegree_principal, ofAdd_zero]
  refine @not_finite (Multiplicative ℤ) _ (Finite.of_surjective (QuotientGroup.lift H φ hH_ker) ?_)
  intro n
  obtain ⟨z, hz⟩ := exists_ideleDegree_eq_degree (Place.infty Fq)
  rw [Place.degree_infty, Nat.cast_one] at hz
  refine ⟨QuotientGroup.mk (z ^ (Multiplicative.toAdd n)), ?_⟩
  change Multiplicative.ofAdd (ideleDegree (z ^ (Multiplicative.toAdd n))) = n
  rw [ideleDegree_zpow, hz, mul_one, ofAdd_toAdd]

/-- **Sharpness consequence for function-field CFT (under standard Lean axioms)**: no finite
extension
$L / \mathbb{F}_q(T)$ admits a global Artin map with kernel equal to $\mathbb{F}_q(T)^\times$. -/
theorem not_exists_isFunctionFieldArtinMap_principal_ratFunc
    (Fq : Type*) [Field Fq] [Fintype Fq] (L : Type*) [Field L] [Algebra Fq L]
    [Algebra (RatFunc Fq) L] [IsScalarTower Fq (RatFunc Fq) L] [FiniteDimensional (RatFunc Fq) L] :
    ¬ ∃ θ : FunctionFieldIdeleGroup Fq (RatFunc Fq) →* (L ≃ₐ[RatFunc Fq] L),
      IsFunctionFieldArtinMap Fq (RatFunc Fq) L
        (functionFieldPrincipalIdeleHom (IsFunctionField.ratFunc Fq)).range θ := by
  rintro ⟨θ, hθ⟩
  have _ : Finite (FunctionFieldIdeleGroup Fq (RatFunc Fq) ⧸
      (functionFieldPrincipalIdeleHom (IsFunctionField.ratFunc Fq)).range) :=
    Finite.of_equiv (L ≃ₐ[RatFunc Fq] L) hθ.quotientMulEquiv.symm.toEquiv
  exact not_finiteIndex_range_functionFieldPrincipalIdeleHom_ratFunc Fq
    Subgroup.finiteIndex_of_finite_quotient

/-- **Base-case witness for effective function-field Chebotarev on $\mathbb{F}_q(T)$ (in Lean with
standard axioms)**:
for $L = K = \mathbb{F}_q(T)$ and any finite $S$, the effective Chebotarev inequality holds
unconditionally with explicit constant $q / (q - 1) + |\{\infty\} \triangle S|$. -/
theorem functionField_effective_chebotarev_ratFunc_self (Fq : Type*) [Field Fq] [Fintype Fq]
    {S : Set (Place Fq (RatFunc Fq))} (hS : S.Finite)
    (σ : RatFunc Fq ≃ₐ[RatFunc Fq] RatFunc Fq) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      IsFrobeniusCompatibleAtDeg Fq (RatFunc Fq) (RatFunc Fq) σ (n : ℤ) →
      |(chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) S (ConjClasses.mk σ) n : ℝ) -
        ((Module.finrank Fq (algebraicClosure Fq (RatFunc Fq)) : ℝ) *
          (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
          (Module.finrank (RatFunc Fq) (RatFunc Fq) : ℝ)) *
          ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
        C * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  have hq : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  have hq_sub : (0 : ℝ) < (Nat.card Fq : ℝ) - 1 := sub_pos.mpr hq
  have hdiff : (symmDiff ({Place.infty Fq} : Set (Place Fq (RatFunc Fq))) S).Finite :=
    (Set.finite_singleton _).symmDiff hS
  let C : ℝ := (Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1) +
    ((symmDiff ({Place.infty Fq} : Set (Place Fq (RatFunc Fq))) S).ncard : ℝ)
  refine ⟨C, by positivity, fun n hn _ ↦ ?_⟩
  have hfin_alg : Module.finrank Fq (algebraicClosure Fq (RatFunc Fq)) = 1 :=
    isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp
      (algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc Fq))
  have _ := subsingleton_gal_self (RatFunc Fq)
  rw [Subsingleton.elim σ 1, hfin_alg, card_conjClasses_carrier_one, Module.finrank_self,
    Nat.cast_one, mul_one, div_one, one_mul]
  have hbase := abs_card_monicIrreduciblesOfDegree_sub_div_le Fq hn
  rw [← chebotarevPlaceCount_ratFunc_self_eq_card_monicIrreduciblesOfDegree Fq
    (ConjClasses.mk 1) n] at hbase
  have hbase' := hbase.trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (by exact_mod_cast hn)) (by positivity))
  have hshift' : |(chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) S (ConjClasses.mk 1) n : ℝ) -
      (chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) {Place.infty Fq}
        (ConjClasses.mk 1) n : ℝ)| ≤
      ((symmDiff ({Place.infty Fq} : Set (Place Fq (RatFunc Fq))) S).ncard : ℝ) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    rw [abs_sub_comm]
    exact (abs_chebotarevPlaceCount_sub_le_ncard (IsFunctionField.ratFunc Fq) hdiff _ n).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hq.le (by positivity)))
  exact (abs_sub_le _ _ _).trans ((add_le_add hshift' hbase').trans_eq (by dsimp only [C]; ring))

/-- **Exact degree-$1$ finite-place count on $\mathbb{F}_q(T)$ (under standard Lean axioms)**:
excluding $\infty$, the
degree-$1$ Chebotarev place count on $\mathbb{F}_q(T)/\mathbb{F}_q(T)$ equals $|\mathbb{F}_q|$. -/
theorem chebotarevPlaceCount_ratFunc_self_one (Fq : Type*) [Field Fq] [Fintype Fq]
    (C : ConjClasses (RatFunc Fq ≃ₐ[RatFunc Fq] RatFunc Fq)) :
    chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) {Place.infty Fq} C 1 = Nat.card Fq := by
  rw [chebotarevPlaceCount_ratFunc_self_eq_card_monicIrreduciblesOfDegree]
  have h1 := sum_divisors_mul_card_monicIrreduciblesOfDegree Fq (n := 1) le_rfl
  rwa [show Nat.divisors 1 = {1} by decide, Finset.sum_singleton, one_mul, pow_one] at h1

/-- **Concrete base-case evaluations over $\mathbb{F}_2(T)$ and $\mathbb{F}_3(T)$ (in Lean with
standard axioms)**:
the degree-$1$ finite-place Chebotarev counts on $\mathbb{F}_2(T)$ and $\mathbb{F}_3(T)$ equal
$2$ and $3$, respectively. -/
theorem chebotarevPlaceCount_ratFunc_zmod_two_and_three_one :
    chebotarevPlaceCount (ZMod 2) (RatFunc (ZMod 2)) (RatFunc (ZMod 2))
        {Place.infty (ZMod 2)} 1 1 = 2 ∧
      chebotarevPlaceCount (ZMod 3) (RatFunc (ZMod 3)) (RatFunc (ZMod 3))
        {Place.infty (ZMod 3)} 1 1 = 3 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp [chebotarevPlaceCount_ratFunc_self_one]

/-! ### 3. Global Function-Field Abelian CFT and Effective Chebotarev (megatheorem) -/

/-- **Global Function-Field Abelian Class Field Theory and Effective Chebotarev Density**
(F. K. Schmidt 1931; Weil 1948; Artin–Tate, Ch. 8; Murty–Scherk 1994; Rosen 2002;
Fried–Jarden 2008, Proposition 6.4.8):
1. For any one-variable algebraic function field $K/\mathbb{F}_q$ and open finite-index subgroup
   $H \le \mathbb{A}_K^\times$ containing $K^\times$, there exist a finite abelian Galois extension
   $L/K$ and a global Artin map $\theta : \mathbb{A}_K^\times \to* \mathrm{Gal}(L/K)$ satisfying
   `IsFunctionFieldArtinMap Fq K L H θ`.
2. For any finite Galois extension $L/K$, finite excluded set $S$, and
   $\sigma \in \mathrm{Gal}(L/K)$, there exists $C \ge 0$ such that for all Frobenius-compatible
   $n \ge 1$, `chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n` differs from
   `([𝔽_L : 𝔽_q] |C| / [L : K]) (q^n / n)` by at most `C q^(n/2)`. -/
public theorem functionField_classFieldTheory_and_chebotarev.{u, v, w} :
    (∀ {Fq : Type u} [Field Fq] [Fintype Fq]
      {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
      (H : Subgroup (FunctionFieldIdeleGroup Fq K)),
      IsOpen (H : Set (FunctionFieldIdeleGroup Fq K)) → H.FiniteIndex →
      (functionFieldPrincipalIdeleHom hK).range ≤ H →
      ∃ (L : Type v) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
        (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
        (_ : IsMulCommutative (L ≃ₐ[K] L))
        (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)),
        IsFunctionFieldArtinMap Fq K L H θ) ∧
    (∀ {Fq : Type u} [Field Fq] [Fintype Fq]
      {K : Type v} [Field K] [Algebra Fq K], IsFunctionField Fq K →
      ∀ {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L]
      {S : Set (Place Fq K)}, S.Finite → ∀ σ : L ≃ₐ[K] L,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        IsFrobeniusCompatibleAtDeg Fq K L σ (n : ℤ) →
        |(chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
          ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
            (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
            (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
          C * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) :=
  ⟨fun hK H hopen hfin hprin ↦ functionField_global_classFieldTheory hK H hopen hfin hprin,
    fun {_} _ _ {_} _ _ hK {_} _ _ _ _ _ _ {_} hS σ ↦
      effective_chebotarev_functionField hK hS σ⟩

/-! ### 4. Bundled class-field-theory and effective Chebotarev corollaries -/

/-- **Bundled corollaries of global function-field abelian CFT and effective Chebotarev density**:
1. Abelian Artin reciprocity isomorphism $\mathbb{A}_K^\times / H \simeq* \mathrm{Gal}(L/K)$ and
   degree-index identity $[L : K] = [\mathbb{A}_K^\times : H]$.
2. Existence of geometric abelian class fields when $H$ contains an idele of degree $1$.
3. Abelian effective function-field Chebotarev with leading density
   $[\mathbb{F}_L : \mathbb{F}_q] / [L : K]$.
4. Geometric effective Chebotarev $O(q^{n/2})$ asymptotic for all $n \ge 1$.
5. Infinitude of Frobenius place fibers in geometric finite Galois extensions.
6. Prime Place Theorem $|\{P \in \Omega(K) : \deg(P) = n\}| - q^n / n = O(q^{n/2})$.
7. Existence of places of consecutive degrees $n \ge 1$ and $n + 1$ in geometric function fields.
8. F. K. Schmidt's Degree-One Idele Theorem.
9. F. K. Schmidt's Degree-One Divisor Theorem.
10. Infinitude of completely split places in geometric finite Galois extensions. -/
theorem functionField_reciprocity_and_chebotarev_corollaries.{u, v, w} :
    (∀ {Fq : Type u} [Field Fq] [Finite Fq]
      {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
      (H : Subgroup (FunctionFieldIdeleGroup Fq K)),
      IsOpen (H : Set (FunctionFieldIdeleGroup Fq K)) → H.FiniteIndex →
      (functionFieldPrincipalIdeleHom hK).range ≤ H →
      ∃ (L : Type v) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
        (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
        (_ : IsMulCommutative (L ≃ₐ[K] L)),
        Nonempty ((FunctionFieldIdeleGroup Fq K ⧸ H) ≃* (L ≃ₐ[K] L)) ∧
          Module.finrank K L = H.index) ∧
    (∀ {Fq : Type u} [Field Fq] [Fintype Fq]
      {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
      (H : Subgroup (FunctionFieldIdeleGroup Fq K)),
      IsOpen (H : Set (FunctionFieldIdeleGroup Fq K)) → H.FiniteIndex →
      (functionFieldPrincipalIdeleHom hK).range ≤ H →
      (∃ a ∈ H, ideleDegree a = 1) →
      ∃ (L : Type v) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
        (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
        (_ : IsMulCommutative (L ≃ₐ[K] L))
        (θ : FunctionFieldIdeleGroup Fq K →* (L ≃ₐ[K] L)),
        IsIntegrallyClosedIn Fq L ∧ IsFunctionFieldArtinMap Fq K L H θ) ∧
    (∀ {Fq : Type u} {K : Type v} {L : Type w} [Field Fq] [Fintype Fq] [Field K] [Field L]
      [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)],
      IsFunctionField Fq K → ∀ {S : Set (Place Fq K)}, S.Finite → ∀ σ : L ≃ₐ[K] L,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        IsFrobeniusCompatibleAtDeg Fq K L σ (n : ℤ) →
        |(chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
          ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) / (Module.finrank K L : ℝ)) *
            ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
          C * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) ∧
    (∀ {Fq : Type u} {K : Type v} {L : Type w} [Field Fq] [Fintype Fq] [Field K] [Field L]
      [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq L →
      ∀ {S : Set (Place Fq K)}, S.Finite → ∀ σ : L ≃ₐ[K] L,
      IsBigO atTop
        (fun n : ℕ ↦ (chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
          ((Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
            (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ)))
        (fun n : ℕ ↦ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2))) ∧
    (∀ {Fq : Type u} {K : Type v} {L : Type w} [Field Fq] [Fintype Fq] [Field K] [Field L]
      [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq L →
      ∀ C : ConjClasses (L ≃ₐ[K] L), (placeFrobeniusSet Fq K L C).Infinite) ∧
    (∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq K →
      IsBigO atTop
        (fun n : ℕ ↦ (({P : Place Fq K | P.degree = n}).ncard : ℝ) -
          (Nat.card Fq : ℝ) ^ n / (n : ℝ))
        (fun n : ℕ ↦ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2))) ∧
    (∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq K →
      ∃ (n : ℕ) (P₁ P₂ : Place Fq K), 1 ≤ n ∧ P₁.degree = n ∧ P₂.degree = n + 1) ∧
    (∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq K →
      ∃ a : FunctionFieldIdeleGroup Fq K, ideleDegree a = 1) ∧
    (∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq K →
      ∃ D : Divisor Fq K, Divisor.degree D = 1) ∧
    (∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
      {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq L →
      {P : Place Fq K | P.IsSplitCompletely (k' := Fq) (F' := L)}.Infinite) := by
  have hpos : ∀ {Fq : Type u} {K : Type v} {L : Type w} [Field Fq] [Fintype Fq] [Field K] [Field L]
      [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq L → ∀ σ : L ≃ₐ[K] L,
      ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k →
        0 < chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) k := by
    intro Fq K L _ _ _ _ _ _ _ _ _ _ hK hgeom σ
    obtain ⟨C, _, hC⟩ :=
      functionField_classFieldTheory_and_chebotarev.{u, v, w}.2 hK Set.finite_empty σ
    have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    have hcard_pos : 0 < Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) :=
      Nat.card_pos_iff.mpr ⟨⟨σ, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩, inferInstance⟩
    set c : ℝ := (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) / (Module.finrank K L : ℝ)
    have hc_pos : 0 < c :=
      div_pos (Nat.cast_pos.mpr hcard_pos) (Nat.cast_pos.mpr Module.finrank_pos)
    refine ⟨2 * (⌊3 * (C / c)⌋₊ + 4), by omega, fun k hk ↦ ?_⟩
    have hb := hC k (by omega) (isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn hgeom σ k)
    rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hgeom, Nat.cast_one, one_mul]
      at hb
    have hmul : C * (Nat.card Fq : ℝ) ^ ((k : ℝ) / 2) < c * ((Nat.card Fq : ℝ) ^ k / (k : ℝ)) := by
      have := mul_lt_mul_of_pos_left (mul_rpow_half_lt_div hq2 hk) hc_pos
      rwa [← mul_assoc, mul_div_cancel₀ C hc_pos.ne'] at this
    exact_mod_cast (show (0 : ℝ) < (chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) k : ℝ) by
      linarith [(abs_le.mp hb).1])
  have hinf_frob : ∀ {Fq : Type u} {K : Type v} {L : Type w} [Field Fq] [Fintype Fq] [Field K]
      [Field L] [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
      [FiniteDimensional K L] [IsGalois K L],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq L →
      ∀ C : ConjClasses (L ≃ₐ[K] L), (placeFrobeniusSet Fq K L C).Infinite := by
    intro Fq K L _ _ _ _ _ _ _ _ _ _ hK hgeom C
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨N, _, hN⟩ := hpos hK hgeom σ
    intro hfin
    let M : ℕ := (hfin.toFinset.image Place.degree).sup id
    have hcnt := hN (max N (M + 1)) (le_max_left N (M + 1))
    rw [chebotarevPlaceCount_def] at hcnt
    obtain ⟨P, _, hdeg, hmem⟩ := Set.nonempty_of_ncard_ne_zero hcnt.ne'
    have hle : P.degree ≤ M :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Place.degree (hfin.mem_toFinset.mpr hmem))
    have : M + 1 ≤ P.degree := hdeg ▸ le_max_right N (M + 1)
    omega
  have hconsec : ∀ {Fq : Type u} {K : Type v} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K],
      IsFunctionField Fq K → IsIntegrallyClosedIn Fq K →
      ∃ (n : ℕ) (P₁ P₂ : Place Fq K), 1 ≤ n ∧ P₁.degree = n ∧ P₂.degree = n + 1 := by
    intro Fq K _ _ _ _ hK hgeom
    let _ := Fintype.ofFinite Fq
    obtain ⟨C, _, hC⟩ :=
      functionField_classFieldTheory_and_chebotarev.{u, v, v}.2 (L := K) hK Set.finite_empty
        (1 : K ≃ₐ[K] K)
    have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    have hpos_self : ∀ k : ℕ, 2 * (⌊3 * C⌋₊ + 4) ≤ k →
        0 < chebotarevPlaceCount Fq K K ∅ (ConjClasses.mk (1 : K ≃ₐ[K] K)) k := fun k hk ↦ by
      have hb := hC k (by omega)
        (isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn (L := K) hgeom (1 : K ≃ₐ[K] K) k)
      rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hgeom,
        card_conjClasses_carrier_one, Module.finrank_self, Nat.cast_one, mul_one, div_one,
        one_mul] at hb
      have hmul := mul_rpow_half_lt_div hq2 hk
      exact_mod_cast
        (show (0 : ℝ) < (chebotarevPlaceCount Fq K K ∅ (ConjClasses.mk (1 : K ≃ₐ[K] K)) k : ℝ) by
          linarith [(abs_le.mp hb).1])
    let N : ℕ := 2 * (⌊3 * C⌋₊ + 4)
    obtain ⟨P₁, _, hP₁, _⟩ := Set.nonempty_of_ncard_ne_zero (hpos_self N le_rfl).ne'
    obtain ⟨P₂, _, hP₂, _⟩ := Set.nonempty_of_ncard_ne_zero (hpos_self (N + 1) (Nat.le_succ N)).ne'
    exact ⟨N, P₁, P₂, by omega, hP₁, hP₂⟩
  refine ⟨?_, ?_, ?_, ?_, hinf_frob, ?_, hconsec, ?_, ?_, ?_⟩
  · intro Fq _ _ K _ _ hK H hopen hfin hprinc
    let _ := Fintype.ofFinite Fq
    obtain ⟨L, _, _, _, _, _, _, _, θ, hθ⟩ :=
      functionField_classFieldTheory_and_chebotarev.{u, v, w}.1 hK H hopen hfin hprinc
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, ⟨hθ.quotientMulEquiv⟩,
      (IsGalois.card_aut_eq_finrank K L).symm.trans hθ.card_gal_eq_index⟩
  · intro Fq _ _ K _ _ hK H hopen hfin hprinc ⟨a, ha_mem, ha_deg⟩
    obtain ⟨L, _, _, _, _, _, _, _, θ, hθ⟩ :=
      functionField_classFieldTheory_and_chebotarev.{u, v, w}.1 hK H hopen hfin hprinc
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, θ,
      hθ.isIntegrallyClosedIn_of_mem_ideleDegree_one hK ha_mem ha_deg, hθ⟩
  · intro Fq K L _ _ _ _ _ _ _ _ _ _ _ hK S hS σ
    obtain ⟨C, hC0, hC⟩ := functionField_classFieldTheory_and_chebotarev.{u, v, w}.2 hK hS σ
    refine ⟨C, hC0, fun n hn hcomp ↦ ?_⟩
    have hb := hC n hn hcomp
    rwa [card_conjClasses_carrier_eq_one_of_comm σ, Nat.cast_one, mul_one] at hb
  · intro Fq K L _ _ _ _ _ _ _ _ _ _ hK hgeom S hS σ
    obtain ⟨C, _, hC⟩ := functionField_classFieldTheory_and_chebotarev.{u, v, w}.2 hK hS σ
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := hC n hn (isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn hgeom σ n)
    rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hgeom, Nat.cast_one, one_mul]
      at hb
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  · intro Fq K _ _ _ _ hK hgeom
    let _ := Fintype.ofFinite Fq
    obtain ⟨C, _, hC⟩ :=
      functionField_classFieldTheory_and_chebotarev.{u, v, v}.2 (L := K) hK Set.finite_empty
        (1 : K ≃ₐ[K] K)
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := hC n hn
      (isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn (L := K) hgeom (1 : K ≃ₐ[K] K) n)
    rw [chebotarevPlaceCount_def, placeFrobeniusSet_self hK,
      isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hgeom,
      card_conjClasses_carrier_one, Module.finrank_self, Nat.cast_one, mul_one, div_one,
      one_mul] at hb
    have hset : {P : Place Fq K | P ∉ (∅ : Set (Place Fq K)) ∧ P.degree = n ∧ P ∈ Set.univ} =
        {P : Place Fq K | P.degree = n} :=
      Set.ext fun P ↦ ⟨fun h ↦ h.2.1, fun h ↦ ⟨Set.notMem_empty P, h, trivial⟩⟩
    rw [hset] at hb
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  · intro Fq K _ _ _ _ hK hgeom
    obtain ⟨_, P₁, P₂, _, hP₁, hP₂⟩ := hconsec hK hgeom
    obtain ⟨z₁, hz₁⟩ := exists_ideleDegree_eq_degree P₁
    obtain ⟨z₂, hz₂⟩ := exists_ideleDegree_eq_degree P₂
    exact ⟨z₂ * z₁⁻¹, by
      rw [ideleDegree_mul, ideleDegree_inv, hz₁, hz₂, hP₁, hP₂]; push_cast; ring⟩
  · intro Fq K _ _ _ _ hK hgeom
    obtain ⟨_, P₁, P₂, _, hP₁, hP₂⟩ := hconsec hK hgeom
    exact ⟨AlgebraicGeometry.WeilDivisor.ofPoint P₂ - AlgebraicGeometry.WeilDivisor.ofPoint P₁, by
      rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint, hP₁, hP₂]
      push_cast; ring⟩
  · intro Fq K _ _ _ _ L _ _ _ _ _ _ hK hgeom
    let _ := Fintype.ofFinite Fq
    refine (hinf_frob hK hgeom 1).mono fun P hP ↦ ?_
    rw [show (1 : ConjClasses (L ≃ₐ[K] L)) = ConjClasses.mk 1 from rfl,
      mem_placeFrobeniusSet_mk_iff] at hP
    exact hP.isSplitCompletely hK

end TauCeti.FunctionField
