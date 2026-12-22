module

public import PaperLib.NumberTheory.FunctionField.ZetaSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# F. K. Schmidt's Theorem and Zeta Power-Sum Formula for Algebraic Function Fields

This module proves F. K. Schmidt's degree-one divisor theorem and the algebraic power-sum
identity for the weighted place counts
$N_r(F/\mathbb{F}_q) = \sum_{d \mid r} d \,|\{P : \deg P = d\}|$
of every geometric algebraic function field $F / \mathbb{F}_q$ over a finite field $\mathbb{F}_q$:

1. Canonical finite constant extensions $k_d \subseteq \overline{F}$ of exact degree $d$ and the
   exact fiber degree/cardinality law in constant extensions.
2. F. K. Schmidt's degree-one divisor theorem (`exists_divisor_degree_one`) via divisor-counting
   growth in a degree-$\ell$ constant extension.
3. The algebraic logarithmic-derivative identity expressing $N_r(F/\mathbb{F}_q)$ as
   $q^r + 1 - \sum_{\omega} \omega^r$ over the reciprocal roots of `zetaPolynomial`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField

namespace TauCeti.FunctionField

/-! ### 1. Canonical finite constant subfields and fiber counts in constant extensions -/

section ConstantSubfield

variable (Fq : Type*) [Field Fq] [Finite Fq]

private lemma card_is_char_pow :
    ∃ (p a : ℕ), Nat.Prime p ∧ CharP Fq p ∧ 0 < a ∧ Nat.card Fq = p ^ a := by
  let _ := Fintype.ofFinite Fq
  obtain ⟨p, hchar, k, hp, hcard⟩ := FiniteField.card' Fq
  exact ⟨p, k.val, hp, hchar, k.pos, by rw [Nat.card_eq_fintype_card, hcard]⟩

private lemma add_pow_card_pow {A : Type*} [Field A] [Algebra Fq A] (d : ℕ) (x y : A) :
    (x + y) ^ (Nat.card Fq ^ d) = x ^ (Nat.card Fq ^ d) + y ^ (Nat.card Fq ^ d) := by
  obtain ⟨p, a, hp, hchar, _, hcard⟩ := card_is_char_pow Fq
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  have _ : CharP A p := charP_of_injective_algebraMap (algebraMap Fq A).injective p
  rw [hcard, ← pow_mul]
  exact add_pow_char_pow x y p (a * d)

private lemma pow_card_pow_eq_self (c : Fq) (d : ℕ) : c ^ (Nat.card Fq ^ d) = c := by
  let _ := Fintype.ofFinite Fq
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma separable_X_pow_card_pow_sub_X' {d : ℕ} (hd : 1 ≤ d) :
    (X ^ (Nat.card Fq ^ d) - X : Polynomial Fq).Separable := by
  obtain ⟨p, a, hp, hchar, ha, hcard⟩ := card_is_char_pow Fq
  have _ : CharP Fq p := hchar
  have hcast : ((Nat.card Fq ^ d : ℕ) : Fq) = 0 := by
    rw [hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero Fq p,
      zero_pow (Nat.mul_ne_zero ha.ne' (by omega))]
  have hderiv : derivative (X ^ (Nat.card Fq ^ d) - X : Polynomial Fq) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

/-- The canonical degree-`d` finite extension of `Fq` inside any algebraically closed `Fq`-field
`Ω`, defined as the fixed subfield `{x : Ω | x ^ (|Fq| ^ d) = x}`. -/
noncomputable def finiteConstSubfield (Ω : Type*) [Field Ω] [Algebra Fq Ω] (d : ℕ) :
    IntermediateField Fq Ω where
  carrier := {x : Ω | x ^ (Nat.card Fq ^ d) = x}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (Nat.card Fq ^ d) = a * b
    rw [mul_pow, ha, hb]
  add_mem' {a b} ha hb := by
    change (a + b) ^ (Nat.card Fq ^ d) = a + b
    rw [add_pow_card_pow Fq d a b, ha, hb]
  zero_mem' := by
    change (0 : Ω) ^ (Nat.card Fq ^ d) = 0
    exact zero_pow (pow_ne_zero d Nat.card_pos.ne')
  inv_mem' {a} ha := by
    change a⁻¹ ^ (Nat.card Fq ^ d) = a⁻¹
    rw [inv_pow, ha]
  algebraMap_mem' c := by
    change (algebraMap Fq Ω c) ^ (Nat.card Fq ^ d) = algebraMap Fq Ω c
    rw [← map_pow, pow_card_pow_eq_self]

lemma mem_finiteConstSubfield_iff {Ω : Type*} [Field Ω] [Algebra Fq Ω] {d : ℕ} {x : Ω} :
    x ∈ finiteConstSubfield Fq Ω d ↔ x ^ (Nat.card Fq ^ d) = x := Iff.rfl

lemma finiteConstSubfield_le_of_dvd (Ω : Type*) [Field Ω] [Algebra Fq Ω] {d₁ d₂ : ℕ}
    (hdvd : d₁ ∣ d₂) : finiteConstSubfield Fq Ω d₁ ≤ finiteConstSubfield Fq Ω d₂ := by
  rcases hdvd with ⟨k, rfl⟩
  intro x hx
  rw [mem_finiteConstSubfield_iff] at hx ⊢
  induction k with
  | zero => simp [pow_zero] at hx ⊢
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma natCard_finiteConstSubfield (Ω : Type*) [Field Ω] [Algebra Fq Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) : Nat.card (finiteConstSubfield Fq Ω d) = Nat.card Fq ^ d := by
  classical
  let f : Polynomial Fq := X ^ (Nat.card Fq ^ d) - X
  let g : Polynomial Ω := f.map (algebraMap Fq Ω)
  have hqd : 1 < Nat.card Fq ^ d := Nat.one_lt_pow (by omega) Finite.one_lt_card
  have hf_deg : f.natDegree = Nat.card Fq ^ d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqd), natDegree_X_pow]
  have hg_deg : g.natDegree = Nat.card Fq ^ d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Fq Ω).injective, hf_deg]
  have hg_sep : g.Separable := (separable_X_pow_card_pow_sub_X' Fq hd).map
  have hg_splits : g.Splits := IsAlgClosed.splits g
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg_deg; omega
  have hnodup : g.roots.Nodup := Polynomial.nodup_roots hg_sep
  have hcard_roots : g.roots.toFinset.card = Nat.card Fq ^ d := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← Polynomial.Splits.natDegree_eq_card_roots hg_splits, hg_deg]
  have hmem_iff (x : Ω) : x ∈ finiteConstSubfield Fq Ω d ↔ x ∈ g.roots.toFinset := by
    rw [mem_finiteConstSubfield_iff, Multiset.mem_toFinset, Polynomial.mem_roots hg_ne,
      Polynomial.IsRoot.def]
    simp only [g, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      eval_sub, eval_pow, eval_X, sub_eq_zero]
  let e : finiteConstSubfield Fq Ω d ≃ g.roots.toFinset :=
    Equiv.subtypeEquivRight hmem_iff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]

lemma finite_finiteConstSubfield (Ω : Type*) [Field Ω] [Algebra Fq Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) : Finite (finiteConstSubfield Fq Ω d) :=
  Nat.finite_of_card_ne_zero (by
    rw [natCard_finiteConstSubfield Fq Ω hd]
    exact pow_ne_zero d Nat.card_pos.ne')

lemma finiteDimensional_finiteConstSubfield (Ω : Type*) [Field Ω] [Algebra Fq Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) : FiniteDimensional Fq (finiteConstSubfield Fq Ω d) := by
  have _ := finite_finiteConstSubfield Fq Ω hd
  exact Module.Finite.of_finite

lemma finrank_finiteConstSubfield (Ω : Type*) [Field Ω] [Algebra Fq Ω] [IsAlgClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) : Module.finrank Fq (finiteConstSubfield Fq Ω d) = d := by
  have _ := finite_finiteConstSubfield Fq Ω hd
  have _ := finiteDimensional_finiteConstSubfield Fq Ω hd
  let _ := Fintype.ofFinite Fq
  let _ := Fintype.ofFinite (finiteConstSubfield Fq Ω d)
  have hcard : Fintype.card Fq ^ Module.finrank Fq (finiteConstSubfield Fq Ω d) =
      Fintype.card Fq ^ d := by
    rw [← Module.card_eq_pow_finrank (K := Fq) (V := finiteConstSubfield Fq Ω d),
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_finiteConstSubfield Fq Ω hd]
  exact Nat.pow_right_injective Fintype.one_lt_card hcard

end ConstantSubfield

/-! ### 2. Fiber degree and cardinality in finite constant extensions -/

section ConstantExtensionFiber

/-- Weighted count of places
$N_r(F / \mathbb{F}_q) = \sum_{d \mid r} d \cdot |\{P : \deg P = d\}|$. -/
noncomputable def weightedPlaceCount (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]
    (r : ℕ) : ℕ :=
  ∑ d ∈ r.divisors, d * {P : Place Fq F | P.degree = d}.ncard

lemma weightedPlaceCount_def (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] (r : ℕ) :
    weightedPlaceCount Fq F r =
      ∑ d ∈ r.divisors, d * {P : Place Fq F | P.degree = d}.ncard := rfl

@[simp]
lemma weightedPlaceCount_one (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] :
    weightedPlaceCount Fq F 1 = {P : Place Fq F | P.degree = 1}.ncard := by
  simp [weightedPlaceCount_def]

variable {Fq k' F F' : Type*} [Field Fq] [Finite Fq] [Field k'] [Field F] [Field F']
  [Algebra Fq k'] [Algebra Fq F] [Algebra Fq F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower Fq k' F'] [IsScalarTower Fq F F']

/-- In a finite constant extension `F' = F · k'` of a geometric function field `F / Fq` over a
finite field `Fq` with `[k' : Fq] = r`, every place `P'` lying over `P` has `k'`-degree
`P.degree / gcd(r, P.degree)`. -/
theorem degree_place_constantCompositum [FiniteDimensional Fq k'] [Algebra.IsAlgebraic F F']
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (h : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    P'.degree = (P'.restrict Fq F).degree / Nat.gcd (Module.finrank Fq k')
      (P'.restrict Fq F).degree := by
  have _ := finiteDimensional_of_constantCompositum_eq_top (k := Fq) (k' := k') h
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  have _ : Algebra.IsSeparable Fq k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Algebra Fq P'.ResidueField := Algebra.compHom P'.ResidueField (algebraMap Fq k')
  have _ : IsScalarTower Fq k' P'.ResidueField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set P := P'.restrict Fq F
  set r := Module.finrank Fq k'
  set d := P.degree
  set m := Module.finrank Fq P'.ResidueField
  have _ : FiniteDimensional Fq P.ResidueField := P.finiteDimensional_residueField hF
  have _ : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  have _ : FiniteDimensional Fq P'.ResidueField := Module.Finite.trans k' P'.ResidueField
  have hr_pos : 0 < r := Module.finrank_pos
  have hd_pos : 0 < d := P.one_le_degree_of_isFunctionField hF
  have hm_eq : m = r * P'.degree := by
    rw [Place.degree_eq_finrank]
    exact (Module.finrank_mul_finrank Fq k' P'.ResidueField).symm
  have hr_dvd : r ∣ m := ⟨P'.degree, hm_eq⟩
  have hd_dvd : d ∣ m := by
    have _ : IsScalarTower Fq P.ResidueField P'.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (Place.algebraMap_residueField_algebraMap P' c).symm
    change P.degree ∣ Module.finrank Fq P'.ResidueField
    rw [Place.degree_eq_finrank]
    exact ⟨Module.finrank P.ResidueField P'.ResidueField,
      (Module.finrank_mul_finrank Fq P.ResidueField P'.ResidueField).symm⟩
  have hlcm_dvd : Nat.lcm r d ∣ m := Nat.lcm_dvd hr_dvd hd_dvd
  set L := Nat.lcm r d
  have hL_pos : 0 < L := Nat.lcm_pos hr_pos hd_pos
  -- Show `z ^ (q ^ L) = z` on `P'.ResidueField` using `P'.ResidueField = P.ResidueField · k'`.
  let fixSub : IntermediateField P.ResidueField P'.ResidueField :=
    { carrier := {z : P'.ResidueField | z ^ (Nat.card Fq ^ L) = z}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ (Nat.card Fq ^ L) = a * b
        rw [mul_pow, ha, hb]
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) ^ (Nat.card Fq ^ L) = a + b
        rw [add_pow_card_pow Fq L a b, ha, hb]
      zero_mem' := by
        change (0 : P'.ResidueField) ^ (Nat.card Fq ^ L) = 0
        exact zero_pow (pow_ne_zero L Nat.card_pos.ne')
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ (Nat.card Fq ^ L) = a⁻¹
        rw [inv_pow, ha]
      algebraMap_mem' := fun a ↦ by
        change (algebraMap P.ResidueField P'.ResidueField a) ^ (Nat.card Fq ^ L) = _
        rw [← map_pow]
        congr 1
        have _ : Finite P.ResidueField := Module.finite_of_finite Fq
        let _ := Fintype.ofFinite Fq
        let _ := Fintype.ofFinite P.ResidueField
        have hcardP : Fintype.card P.ResidueField = Nat.card Fq ^ d := by
          rw [Module.card_eq_pow_finrank (K := Fq) (V := P.ResidueField),
            ← Place.degree_eq_finrank, Nat.card_eq_fintype_card]
        obtain ⟨k, hk⟩ := Nat.dvd_lcm_right r d
        rw [show L = d * k from hk, pow_mul, ← hcardP]
        clear hk
        induction k with
        | zero => simp
        | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card] }
  have hk'_mem : ∀ c : k', algebraMap k' P'.ResidueField c ∈ fixSub := fun c ↦ by
    change (algebraMap k' P'.ResidueField c) ^ (Nat.card Fq ^ L) = _
    rw [← map_pow]
    congr 1
    have _ : Finite k' := Module.finite_of_finite Fq
    let _ := Fintype.ofFinite Fq
    let _ := Fintype.ofFinite k'
    have hcardk' : Fintype.card k' = Nat.card Fq ^ r := by
      rw [Module.card_eq_pow_finrank (K := Fq) (V := k'), Nat.card_eq_fintype_card]
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left r d
    rw [show L = r * k from hk, pow_mul, ← hcardk']
    clear hk
    induction k with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have htop : fixSub = ⊤ := by
    have hadj :=
      Place.adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top hF hex h P'
    rw [eq_top_iff, ← hadj]
    exact IntermediateField.adjoin_le_iff.mpr fun _ ⟨c, hc⟩ ↦ hc ▸ hk'_mem c
  have hm_le : m ≤ L := by
    classical
    have _ : Finite P'.ResidueField := Module.finite_of_finite Fq
    let _ := Fintype.ofFinite Fq
    let _ := Fintype.ofFinite P'.ResidueField
    let g : Polynomial P'.ResidueField := X ^ (Nat.card Fq ^ L) - X
    have hqL : 1 < Nat.card Fq ^ L := Nat.one_lt_pow hL_pos.ne' Finite.one_lt_card
    have hg_deg : g.natDegree = Nat.card Fq ^ L := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqL), natDegree_X_pow]
    have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg_deg; omega
    have hsub : (Finset.univ : Finset P'.ResidueField).val ⊆ g.roots := fun z _ ↦ by
      rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
        sub_eq_zero]
      exact (htop ▸ IntermediateField.mem_top : z ∈ fixSub)
    have hcard_le : Fintype.card P'.ResidueField ≤ Nat.card Fq ^ L :=
      (Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)).trans
        ((Polynomial.card_roots' g).trans hg_deg.le)
    rw [Module.card_eq_pow_finrank (K := Fq) (V := P'.ResidueField),
      ← Nat.card_eq_fintype_card] at hcard_le
    exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hcard_le
  have hm_pos : 0 < m := by
    rw [hm_eq]; exact Nat.mul_pos hr_pos (P'.one_le_degree_of_isFunctionField hF')
  have hm_eq_L : m = L := le_antisymm hm_le (Nat.le_of_dvd hm_pos hlcm_dvd)
  have hmul : r * P'.degree * Nat.gcd r d = r * d := by
    rw [← hm_eq, hm_eq_L, Nat.lcm_mul_gcd]
  have hg_pos : 0 < Nat.gcd r d := Nat.gcd_pos_of_pos_left d hr_pos
  have hmul2 : P'.degree * Nat.gcd r d = d :=
    Nat.eq_of_mul_eq_mul_left hr_pos (by linarith [mul_assoc r P'.degree (Nat.gcd r d)])
  exact (Nat.div_eq_of_eq_mul_left hg_pos hmul2.symm).symm

/-- In a finite constant extension `F' = F · k'` of a geometric function field `F / Fq` over a
finite field `Fq` with `[k' : Fq] = r`, exactly `gcd(r, deg P)` places of `F' / k'` lie over `P`. -/
theorem ncard_fiber_constantCompositum [FiniteDimensional Fq k'] [Algebra.IsAlgebraic F F']
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (h : constantCompositum F k' F' = ⊤) (P : Place Fq F) :
    {P' : Place k' F' | P'.restrict Fq F = P}.ncard =
      Nat.gcd (Module.finrank Fq k') P.degree := by
  have _ := finiteDimensional_of_constantCompositum_eq_top (k := Fq) (k' := k') h
  have _ : Algebra.IsSeparable Fq k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
  have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex h P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hconst : ∀ P' ∈ hfin.toFinset,
      P'.degree = P.degree / Nat.gcd (Module.finrank Fq k') P.degree := fun P' hP' ↦ by
    have hres : P'.restrict Fq F = P := hfin.mem_toFinset.mp hP'
    have hd := degree_place_constantCompositum hF hex h P'
    rwa [hres] at hd
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  have hd_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hq_pos : 0 < P.degree / Nat.gcd (Module.finrank Fq k') P.degree :=
    Nat.div_pos (Nat.gcd_le_right _ hd_pos) (Nat.gcd_pos_of_pos_right _ hd_pos)
  have hmul : Nat.gcd (Module.finrank Fq k') P.degree *
      (P.degree / Nat.gcd (Module.finrank Fq k') P.degree) = P.degree :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact Nat.eq_of_mul_eq_mul_right hq_pos (hsum.trans hmul.symm)

/-- The number of degree-1 places in a degree-`r` constant extension `F' = F · k'` equals the
weighted place count $N_r(F / \mathbb{F}_q) = \sum_{d \mid r} d \,|\{P : \deg P = d\}|$. -/
theorem ncard_degree_one_constantCompositum [FiniteDimensional Fq k']
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (h : constantCompositum F k' F' = ⊤) :
    {P' : Place k' F' | P'.degree = 1}.ncard =
      weightedPlaceCount Fq F (Module.finrank Fq k') := by
  classical
  have _ := finiteDimensional_of_constantCompositum_eq_top (k := Fq) (k' := k') h
  have _ : Finite k' := Module.finite_of_finite Fq
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  set r := Module.finrank Fq k'
  have hr_pos : 0 < r := Module.finrank_pos
  have hfin' : {P' : Place k' F' | P'.degree = 1}.Finite :=
    (Place.finite_setOf_degree_le hF' 1).subset fun _ hP' ↦ hP'.le
  have hdeg1_iff (P' : Place k' F') : P'.degree = 1 ↔ (P'.restrict Fq F).degree ∣ r := by
    have hdeg := degree_place_constantCompositum hF hex h P'
    set d := (P'.restrict Fq F).degree
    have hd_pos : 0 < d := (P'.restrict Fq F).one_le_degree_of_isFunctionField hF
    rw [hdeg]
    constructor
    · intro h1
      have hdvd : Nat.gcd r d ∣ d := Nat.gcd_dvd_right r d
      have heq : Nat.gcd r d = d := by
        have := Nat.mul_div_cancel' hdvd; rw [h1, mul_one] at this; exact this
      exact heq ▸ Nat.gcd_dvd_left r d
    · intro hdvd
      rw [Nat.gcd_eq_right hdvd, Nat.div_self hd_pos]
  have hfin_P (d : ℕ) : {P : Place Fq F | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hF d).subset fun _ hP ↦ hP.le
  let S_base : Finset (Place Fq F) := r.divisors.biUnion fun d ↦ (hfin_P d).toFinset
  have hmem_S_base (P : Place Fq F) : P ∈ S_base ↔ P.degree ∣ r := by
    simp only [S_base, Finset.mem_biUnion, Nat.mem_divisors, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, ⟨hdvd, _⟩, hPd⟩ ↦ hPd ▸ hdvd,
      fun hdvd ↦ ⟨P.degree, ⟨hdvd, hr_pos.ne'⟩, rfl⟩⟩
  rw [Set.ncard_eq_toFinset_card _ hfin']
  have hcard_fiber_eq : hfin'.toFinset.card =
      ∑ P ∈ S_base, (hfin'.toFinset.filter fun P' ↦ P'.restrict Fq F = P).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun P' : Place k' F' ↦ P'.restrict Fq F)
      (t := S_base)]
    intro P' hP'
    rw [Finset.mem_coe, hmem_S_base]
    exact (hdeg1_iff P').mp (hfin'.mem_toFinset.mp hP')
  rw [hcard_fiber_eq]
  have hfiber_val : ∀ P ∈ S_base,
      (hfin'.toFinset.filter fun P' ↦ P'.restrict Fq F = P).card = P.degree := fun P hP ↦ by
    have hdvd : P.degree ∣ r := (hmem_S_base P).mp hP
    have hfinP := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF h P
    have hset : (hfin'.toFinset.filter fun P' ↦ P'.restrict Fq F = P) = hfinP.toFinset := by
      ext P'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hdeg1_iff P').mpr (h ▸ hdvd), h⟩⟩
    rw [hset, ← Set.ncard_eq_toFinset_card _ hfinP,
      ncard_fiber_constantCompositum hF hex h P, Nat.gcd_eq_right hdvd]
  rw [Finset.sum_congr rfl hfiber_val]
  have hdisj : Set.PairwiseDisjoint (r.divisors : Set ℕ) fun d ↦ (hfin_P d).toFinset := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P h₁ h₂
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [show S_base = r.divisors.biUnion _ from rfl, Finset.sum_biUnion hdisj, weightedPlaceCount_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_congr rfl fun P hP ↦ ((hfin_P d).mem_toFinset.mp hP),
    Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ (hfin_P d)]

end ConstantExtensionFiber

/-! ### 3. F. K. Schmidt's Degree-One Divisor Theorem -/

section FKSchmidt

private lemma card_degreeClass_eq_le_classNumber {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (m : ℤ) :
    Nat.card {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = m} ≤
      Divisor.classNumber hF := by
  by_cases hne : Nonempty {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = m}
  · obtain ⟨⟨c₀, hc₀⟩⟩ := hne
    let e : {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = m} ≃
        ↥(Divisor.degreeClass hF).ker :=
      { toFun := fun c ↦
          ⟨c.val - c₀, by rw [AddMonoidHom.mem_ker, map_sub, c.property, hc₀, sub_self]⟩
        invFun := fun z ↦
          ⟨z.val + c₀, by rw [map_add, AddMonoidHom.mem_ker.mp z.property, zero_add, hc₀]⟩
        left_inv := fun c ↦ Subtype.ext (sub_add_cancel _ _)
        right_inv := fun z ↦ Subtype.ext (add_sub_cancel_right _ _) }
    rw [Divisor.classNumber_def, Nat.card_congr e]
  · have _ : IsEmpty {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = m} :=
      not_nonempty_iff.mp hne
    let _ : Fintype {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = m} :=
      Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- **F. K. Schmidt's Degree-One Divisor Theorem**: every geometric algebraic function field
`F / Fq` over a finite field `Fq` possesses a divisor of degree `1`. -/
theorem exists_divisor_degree_one {Fq F : Type*} [Field Fq] [Finite Fq] [Field F] [Algebra Fq F]
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ D₁ : Divisor Fq F, Divisor.degree D₁ = 1 := by
  classical
  -- Let `δ ≥ 1` be the least positive divisor degree.
  have hpos_ex : ∃ n : ℕ, 0 < n ∧ ∃ D : Divisor Fq F, Divisor.degree D = (n : ℤ) := by
    obtain ⟨P⟩ := Place.nonempty hF
    exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF,
      AlgebraicGeometry.WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint]⟩
  set δ := Nat.find hpos_ex
  have hδ_spec : 0 < δ ∧ ∃ D : Divisor Fq F, Divisor.degree D = (δ : ℤ) :=
    Nat.find_spec hpos_ex
  have hδ_pos : 0 < δ := hδ_spec.1
  obtain ⟨Dδ, hDδ⟩ := hδ_spec.2
  -- Every divisor degree is divisible by `δ`.
  have hδ_dvd : ∀ D : Divisor Fq F, (δ : ℤ) ∣ Divisor.degree D := by
    intro D
    set r := Divisor.degree D % (δ : ℤ)
    set q := Divisor.degree D / (δ : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hdeg_sub : Divisor.degree (D - q • Dδ) = r := by
      have hdiv : (δ : ℤ) * q + r = Divisor.degree D :=
        Int.mul_ediv_add_emod (Divisor.degree D) (δ : ℤ)
      rw [map_sub, Divisor.degree_zsmul, hDδ]
      linarith
    have hr_eq : r = 0 := by
      by_contra hr_ne
      have hlt : r.toNat < δ := by omega
      have hnot := Nat.find_min hpos_ex hlt
      exact hnot ⟨by omega, D - q • Dδ, by rw [hdeg_sub]; omega⟩
    exact Int.dvd_of_emod_eq_zero hr_eq
  by_cases hδ1 : δ = 1
  · exact ⟨Dδ, by rw [hDδ, hδ1, Nat.cast_one]⟩
  -- Otherwise pick prime `ℓ ∣ δ`, write `δ = ℓ * s`, and compare effective divisors.
  exfalso
  obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hδ1
  obtain ⟨s, hs⟩ := hℓ_dvd
  have hℓ2 : 2 ≤ ℓ := hℓ_prime.two_le
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [mul_zero] at hs; omega
    · exact h
  let Ω := AlgebraicClosure F
  let k' := finiteConstSubfield Fq Ω ℓ
  have _ : Finite k' := finite_finiteConstSubfield Fq Ω (by omega)
  have _ : FiniteDimensional Fq k' := finiteDimensional_finiteConstSubfield Fq Ω (by omega)
  have hk'_rank : Module.finrank Fq k' = ℓ := finrank_finiteConstSubfield Fq Ω (by omega)
  let F' := constantCompositum F k' Ω
  let _ : Algebra k' F' := constantCompositumAlgebra F k' Ω
  have _ : IsScalarTower k' F' Ω := isScalarTower_constantCompositum F k' Ω
  have _ : IsScalarTower Fq k' F' := isScalarTower_base_constantCompositum Fq F k' Ω
  have hcomp : constantCompositum F k' F' = ⊤ :=
    (constantCompositum_eq_top_iff F k' Ω F').mpr rfl
  have _ := finiteDimensional_of_constantCompositum_eq_top (k := Fq) (k' := k') hcomp
  have _ : Algebra.IsSeparable Fq k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hex' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp
  have hgen' : genus k' F' = genus Fq F :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp
  -- Every place `P` of `F` has `ℓ ∣ P.degree` and splits into `ℓ` places of `F'`.
  have hP_dvd (P : Place Fq F) : ℓ ∣ P.degree := by
    have hd := hδ_dvd (AlgebraicGeometry.WeilDivisor.ofPoint P)
    rw [Divisor.degree_ofPoint] at hd
    have hnat : δ ∣ P.degree := Int.ofNat_dvd.mp hd
    exact dvd_trans ⟨s, hs⟩ hnat
  have hfiber_card (P : Place Fq F) :
      {P' : Place k' F' | P'.restrict Fq F = P}.ncard = ℓ := by
    rw [ncard_fiber_constantCompositum hF hex hcomp P, hk'_rank, Nat.gcd_eq_left (hP_dvd P)]
  have hfiber_deg (P : Place Fq F) (P' : Place k' F') (hP' : P'.restrict Fq F = P) :
      ℓ * P'.degree = P.degree := by
    have hd := degree_place_constantCompositum hF hex hcomp P'
    rw [hP', hk'_rank, Nat.gcd_eq_left (hP_dvd P)] at hd
    rw [hd, Nat.mul_div_cancel' (hP_dvd P)]
  -- Pick two distinct places `φ₀ P ≠ φ₁ P` above each place `P` of `F`.
  have hex_pair (P : Place Fq F) :
      ∃ Q₀ Q₁ : Place k' F',
        Q₀.restrict Fq F = P ∧ Q₁.restrict Fq F = P ∧ Q₀ ≠ Q₁ := by
    have hfinP := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    have hcard : 1 < hfinP.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfinP, hfiber_card P]; omega
    obtain ⟨Q₀, hQ₀, Q₁, hQ₁, hne⟩ := Finset.one_lt_card.mp hcard
    exact ⟨Q₀, Q₁, hfinP.mem_toFinset.mp hQ₀, hfinP.mem_toFinset.mp hQ₁, hne⟩
  choose φ₀ φ₁ hφ₀ hφ₁ hφne using hex_pair
  -- Inject `(j, D₁, D₂) ↦ push φ₀ D₁ + push φ₁ D₂` into `Eff_{(2K + N)s}(F')`.
  let push (φ : Place Fq F → Place k' F') (D : Divisor Fq F) : Divisor k' F' :=
    D.sum fun P c ↦ c • AlgebraicGeometry.WeilDivisor.ofPoint (φ P)
  have hpush_coeff (φ : Place Fq F → Place k' F') (hφ : ∀ P, (φ P).restrict Fq F = P)
      (D : Divisor Fq F) (Q : Place k' F') :
      (push φ D).coeff Q =
        if φ (Q.restrict Fq F) = Q then D.coeff (Q.restrict Fq F) else 0 := by
    change (Finsupp.sum D fun P c ↦ c • AlgebraicGeometry.WeilDivisor.ofPoint (φ P)) Q = _
    rw [Finsupp.sum, sum_apply]
    split_ifs with hQ
    · rw [Finset.sum_eq_single (Q.restrict Fq F)]
      · change (D (Q.restrict Fq F) •
          AlgebraicGeometry.WeilDivisor.ofPoint (φ (Q.restrict Fq F))).coeff Q = _
        rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul, hQ,
          AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
        rfl
      · intro P _ hPne
        change (D P • AlgebraicGeometry.WeilDivisor.ofPoint (φ P)).coeff Q = 0
        rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
          AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne
            (fun heq ↦ hPne (by rw [← hφ P, ← heq])),
          mul_zero]
      · intro hnotmem
        rw [Finsupp.notMem_support_iff.mp hnotmem, zero_smul]; rfl
    · refine Finset.sum_eq_zero fun P _ ↦ ?_
      change (D P • AlgebraicGeometry.WeilDivisor.ofPoint (φ P)).coeff Q = 0
      rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (fun heq ↦ hQ (by rw [heq, hφ P])),
        mul_zero]
  have hpush_nonneg (φ : Place Fq F → Place k' F') (hφ : ∀ P, (φ P).restrict Fq F = P)
      {D : Divisor Fq F} (hD : 0 ≤ D) : 0 ≤ push φ D := by
    intro Q
    change 0 ≤ (push φ D).coeff Q
    rw [hpush_coeff φ hφ D Q]
    split_ifs
    · exact AlgebraicGeometry.WeilDivisor.coeff_nonneg hD (Q.restrict Fq F)
    · exact le_rfl
  have hpush_deg (φ : Place Fq F → Place k' F') (hφ : ∀ P, (φ P).restrict Fq F = P)
      (D : Divisor Fq F) :
      (ℓ : ℤ) * Divisor.degree (push φ D) = Divisor.degree D := by
    simp only [push, Finsupp.sum, map_sum, Divisor.degree_zsmul, Divisor.degree_ofPoint]
    rw [Finset.mul_sum, Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hdegZ : (ℓ : ℤ) * ((φ P).degree : ℤ) = (P.degree : ℤ) := by
      exact_mod_cast hfiber_deg P (φ P) (hφ P)
    change (ℓ : ℤ) * (D.coeff P * ((φ P).degree : ℤ)) = D.coeff P * (P.degree : ℤ)
    calc (ℓ : ℤ) * (D.coeff P * ((φ P).degree : ℤ))
        = D.coeff P * ((ℓ : ℤ) * ((φ P).degree : ℤ)) := by ring
      _ = D.coeff P * (P.degree : ℤ) := by rw [hdegZ]
  -- Compare cardinalities for arbitrarily large `N`.
  set q := Nat.card Fq
  have hq2 : 2 ≤ q := Finite.one_lt_card (α := Fq)
  set g := genus Fq F
  set K := 2 * g + 1
  -- Lower bound on `A_{t * δ}(F)` for `t ≥ K`: `q ^ (t * δ - g - 1) ≤ A_{t * δ}(F)`.
  have hlow (t : ℕ) (ht : K ≤ t) :
      q ^ (t * δ - g - 1) ≤ Divisor.effectiveDivisorCount Fq F (t * δ) := by
    have htδ : t ≤ t * δ := Nat.le_mul_of_pos_right t hδ_pos
    have hpart := Divisor.card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex (t * δ)
    have _ := Divisor.finite_degreeClass_eq hF ((t * δ : ℕ) : ℤ)
    let _ := Fintype.ofFinite
      {c : (Place.orderSystem hF).ClassGroup // Divisor.degreeClass hF c = ((t * δ : ℕ) : ℤ)}
    let c₀ : {c : (Place.orderSystem hF).ClassGroup //
        Divisor.degreeClass hF c = ((t * δ : ℕ) : ℤ)} :=
      ⟨(Place.orderSystem hF).divisorClass ((t : ℤ) • Dδ), by
        rw [Divisor.degreeClass_divisorClass, Divisor.degree_zsmul, hDδ]; push_cast; ring⟩
    rw [finsum_eq_sum_of_fintype] at hpart
    have hterm : q ^ Divisor.classDim hF c₀.val - 1 ≤
        (q - 1) * Divisor.effectiveDivisorCount Fq F (t * δ) := by
      rw [hpart]
      exact Finset.single_le_sum (f := fun c : {c : (Place.orderSystem hF).ClassGroup //
          Divisor.degreeClass hF c = ((t * δ : ℕ) : ℤ)} ↦ q ^ Divisor.classDim hF c.val - 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
    have hdim : t * δ + 1 - g ≤ Divisor.classDim hF c₀.val := by
      change t * δ + 1 - g ≤
        Divisor.classDim hF ((Place.orderSystem hF).divisorClass ((t : ℤ) • Dδ))
      rw [Divisor.classDim_divisorClass]
      have hR := Divisor.degree_add_one_sub_genus_le_dim hF ((t : ℤ) • Dδ)
      rw [Divisor.degree_zsmul, hDδ] at hR
      omega
    have hpow1 : q ^ (t * δ - g) ≤ q ^ (t * δ + 1 - g) - 1 := by
      have h1 : t * δ + 1 - g = (t * δ - g) + 1 := by omega
      rw [h1, pow_succ]
      have h2 : 1 ≤ q ^ (t * δ - g) := Nat.one_le_pow _ _ (by omega)
      have h3 : 2 * q ^ (t * δ - g) ≤ q ^ (t * δ - g) * q := by nlinarith
      omega
    have hpow2 : q ^ (t * δ - g) ≤ (q - 1) * Divisor.effectiveDivisorCount Fq F (t * δ) :=
      hpow1.trans ((Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hdim) 1).trans hterm)
    have hpow3 : q * q ^ (t * δ - g - 1) ≤ q * Divisor.effectiveDivisorCount Fq F (t * δ) := by
      have hexp : t * δ - g - 1 + 1 = t * δ - g := by omega
      calc q * q ^ (t * δ - g - 1) = q ^ (t * δ - g - 1 + 1) := (pow_succ' q _).symm
        _ = q ^ (t * δ - g) := by rw [hexp]
        _ ≤ (q - 1) * Divisor.effectiveDivisorCount Fq F (t * δ) := hpow2
        _ ≤ q * Divisor.effectiveDivisorCount Fq F (t * δ) :=
            Nat.mul_le_mul_right _ (Nat.sub_le q 1)
    exact Nat.le_of_mul_le_mul_left hpow3 (by omega)
  -- Upper bound on `A_m(F')` for `m ≥ 2g`: `A_m(F') ≤ h_{F'} * q ^ (ℓ * (m + 1))`.
  have hup (m : ℕ) (hm : 2 * g ≤ m) :
      Divisor.effectiveDivisorCount k' F' m ≤ Divisor.classNumber hF' * q ^ (ℓ * (m + 1)) := by
    have hpart := Divisor.card_sub_one_mul_effectiveDivisorCount_eq_finsum hF' hex' m
    have _ := Divisor.finite_degreeClass_eq hF' (m : ℤ)
    let _ := Fintype.ofFinite
      {c : (Place.orderSystem hF').ClassGroup // Divisor.degreeClass hF' c = (m : ℤ)}
    have hcardk' : Nat.card k' = q ^ ℓ := natCard_finiteConstSubfield Fq Ω (by omega)
    rw [hcardk', finsum_eq_sum_of_fintype] at hpart
    have hbound : ∑ c : {c : (Place.orderSystem hF').ClassGroup //
          Divisor.degreeClass hF' c = (m : ℤ)},
        ((q ^ ℓ) ^ Divisor.classDim hF' c.val - 1) ≤
        Divisor.classNumber hF' * (q ^ ℓ) ^ (m + 1) := by
      have hle_each : ∀ c : {c : (Place.orderSystem hF').ClassGroup //
          Divisor.degreeClass hF' c = (m : ℤ)},
          (q ^ ℓ) ^ Divisor.classDim hF' c.val - 1 ≤ (q ^ ℓ) ^ (m + 1) := fun c ↦ by
        obtain ⟨D, hD⟩ := (Place.orderSystem hF').divisorClass_surjective c.val
        have hDdeg : Divisor.degree D = (m : ℤ) := by
          rw [← Divisor.degreeClass_divisorClass hF' D, hD, c.property]
        have hdim_eq : Divisor.classDim hF' c.val = m + 1 - g := by
          rw [← hD, Divisor.classDim_divisorClass]
          have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
            hF' hex' (D := D) (by rw [hgen', hDdeg]; omega)
          rw [hDdeg, hgen'] at hRR
          omega
        rw [hdim_eq]
        exact (Nat.sub_le _ 1).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
      calc ∑ c : {c : (Place.orderSystem hF').ClassGroup //
              Divisor.degreeClass hF' c = (m : ℤ)}, ((q ^ ℓ) ^ Divisor.classDim hF' c.val - 1)
          ≤ ∑ _c : {c : (Place.orderSystem hF').ClassGroup //
              Divisor.degreeClass hF' c = (m : ℤ)}, (q ^ ℓ) ^ (m + 1) :=
            Finset.sum_le_sum fun c _ ↦ hle_each c
        _ = Nat.card {c : (Place.orderSystem hF').ClassGroup //
              Divisor.degreeClass hF' c = (m : ℤ)} * (q ^ ℓ) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ Divisor.classNumber hF' * (q ^ ℓ) ^ (m + 1) :=
            Nat.mul_le_mul_right _ (card_degreeClass_eq_le_classNumber hF' (m : ℤ))
    have hqℓ1 : 1 ≤ q ^ ℓ - 1 := by
      have : 2 ≤ q ^ ℓ := le_trans hq2 (Nat.le_self_pow (by omega) q)
      omega
    calc Divisor.effectiveDivisorCount k' F' m
        ≤ (q ^ ℓ - 1) * Divisor.effectiveDivisorCount k' F' m :=
          Nat.le_mul_of_pos_left _ hqℓ1
      _ ≤ Divisor.classNumber hF' * (q ^ ℓ) ^ (m + 1) := hpart ▸ hbound
      _ = Divisor.classNumber hF' * q ^ (ℓ * (m + 1)) := by rw [pow_mul]
  -- Choose `N = Divisor.classNumber hF' * q ^ (ℓ + 2 * g + 2)` and derive contradiction!
  set N := Divisor.classNumber hF' * q ^ (ℓ + 2 * g + 2)
  set m := (2 * K + N) * s
  have hℓm : ℓ * m = (2 * K + N) * δ := by
    simp only [m, hs]; ring
  let Dom := Σ j : Fin (N + 1),
    ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + j.val) * δ)) ×
    ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + N - j.val) * δ))
  let Fmap : Dom → ↥(Divisor.effectiveDivisorsOfDegree k' F' m) := fun ⟨j, D₁, D₂⟩ ↦
    ⟨push φ₀ D₁.val + push φ₁ D₂.val, by
      rw [Divisor.mem_effectiveDivisorsOfDegree_iff]
      refine ⟨add_nonneg (hpush_nonneg φ₀ hφ₀ D₁.property.1)
        (hpush_nonneg φ₁ hφ₁ D₂.property.1), ?_⟩
      refine mul_left_cancel₀ (by exact_mod_cast (show ℓ ≠ 0 by omega) : (ℓ : ℤ) ≠ 0) ?_
      rw [map_add, mul_add, hpush_deg φ₀ hφ₀ D₁.val, hpush_deg φ₁ hφ₁ D₂.val,
        D₁.property.2, D₂.property.2]
      have hj : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
      have hnat : (K + j.val) * δ + (K + N - j.val) * δ = ℓ * m := by
        rw [hℓm, ← Nat.add_mul]; congr 1; omega
      exact_mod_cast hnat⟩
  have hFmap_inj : Function.Injective Fmap := by
    rintro ⟨j₁, D₁, E₁⟩ ⟨j₂, D₂, E₂⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only [Fmap] at hval
    have hD : D₁.val = D₂.val := by
      ext P
      have hc := congrArg (fun D : Divisor k' F' ↦ D.coeff (φ₀ P)) hval
      simp only [AlgebraicGeometry.WeilDivisor.coeff_add, hpush_coeff φ₀ hφ₀,
        hpush_coeff φ₁ hφ₁, hφ₀, ite_true, ite_eq_right (hφne P).symm, add_zero] at hc
      exact hc
    have hE : E₁.val = E₂.val := by
      ext P
      have hc := congrArg (fun D : Divisor k' F' ↦ D.coeff (φ₁ P)) hval
      simp only [AlgebraicGeometry.WeilDivisor.coeff_add, hpush_coeff φ₀ hφ₀,
        hpush_coeff φ₁ hφ₁, hφ₁, ite_true, ite_eq_right (hφne P), zero_add] at hc
      exact hc
    have hj_eq : j₁ = j₂ := by
      have hd1 := D₁.property.2
      have hd2 := D₂.property.2
      rw [hD] at hd1
      have hdeg_eq : (K + j₁.val) * δ = (K + j₂.val) * δ := by exact_mod_cast hd1.symm.trans hd2
      have hk_eq : K + j₁.val = K + j₂.val := Nat.eq_of_mul_eq_mul_right hδ_pos hdeg_eq
      exact Fin.ext (by omega)
    subst hj_eq
    exact congrArg (Sigma.mk j₁) (Prod.ext (Subtype.ext hD) (Subtype.ext hE))
  have _ : Finite ↥(Divisor.effectiveDivisorsOfDegree k' F' m) :=
    (Divisor.finite_effectiveDivisorsOfDegree hF' m).to_subtype
  have _ : ∀ j : Fin (N + 1),
      Finite ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + j.val) * δ)) := fun j ↦
    (Divisor.finite_effectiveDivisorsOfDegree hF _).to_subtype
  have _ : ∀ j : Fin (N + 1),
      Finite ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + N - j.val) * δ)) := fun j ↦
    (Divisor.finite_effectiveDivisorsOfDegree hF _).to_subtype
  have hcard_le : Nat.card Dom ≤ Divisor.effectiveDivisorCount k' F' m := by
    rw [Divisor.effectiveDivisorCount_def]
    exact Nat.card_le_card_of_injective Fmap hFmap_inj
  have hdom_card : Nat.card Dom = ∑ j : Fin (N + 1),
      Divisor.effectiveDivisorCount Fq F ((K + j.val) * δ) *
      Divisor.effectiveDivisorCount Fq F ((K + N - j.val) * δ) := by
    let _ (j : Fin (N + 1)) :=
      Fintype.ofFinite ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + j.val) * δ))
    let _ (j : Fin (N + 1)) :=
      Fintype.ofFinite ↥(Divisor.effectiveDivisorsOfDegree Fq F ((K + N - j.val) * δ))
    let _ : Fintype Dom := inferInstance
    rw [Nat.card_eq_fintype_card]
    dsimp only [Dom]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Divisor.effectiveDivisorCount_def, Divisor.effectiveDivisorCount_def]
  have hlow_sum : (N + 1) * q ^ (ℓ * m - 2 * g - 2) ≤ Nat.card Dom := by
    rw [hdom_card]
    calc (N + 1) * q ^ (ℓ * m - 2 * g - 2)
        = ∑ _j : Fin (N + 1), q ^ (ℓ * m - 2 * g - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin (N + 1),
          Divisor.effectiveDivisorCount Fq F ((K + j.val) * δ) *
          Divisor.effectiveDivisorCount Fq F ((K + N - j.val) * δ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
        have h1 := hlow (K + j.val) (by omega)
        have h2 := hlow (K + N - j.val) (by omega)
        have hexp : ((K + j.val) * δ - g - 1) + ((K + N - j.val) * δ - g - 1) =
            ℓ * m - 2 * g - 2 := by
          have ha : g + 1 ≤ (K + j.val) * δ := by
            have := Nat.le_mul_of_pos_right (K + j.val) hδ_pos; omega
          have hb : g + 1 ≤ (K + N - j.val) * δ := by
            have := Nat.le_mul_of_pos_right (K + N - j.val) hδ_pos; omega
          have hsum_ab : (K + j.val) * δ + (K + N - j.val) * δ = ℓ * m := by
            rw [hℓm, ← Nat.add_mul]; congr 1; omega
          omega
        calc q ^ (ℓ * m - 2 * g - 2)
            = q ^ ((K + j.val) * δ - g - 1) * q ^ ((K + N - j.val) * δ - g - 1) := by
              rw [← pow_add, hexp]
          _ ≤ _ := Nat.mul_le_mul h1 h2
  have hm_ge : 2 * g ≤ m := by
    have : 2 * K + N ≤ (2 * K + N) * s := Nat.le_mul_of_pos_right _ hs_pos
    omega
  have hchain : (N + 1) * q ^ (ℓ * m - 2 * g - 2) ≤
      Divisor.classNumber hF' * q ^ (ℓ * (m + 1)) :=
    hlow_sum.trans (hcard_le.trans (hup m hm_ge))
  have hmul_both : (N + 1) * q ^ (ℓ * m) ≤ N * q ^ (ℓ * m) := by
    have hle2g : 2 * g + 2 ≤ ℓ * m := by
      have : 2 * K + N ≤ (2 * K + N) * δ := Nat.le_mul_of_pos_right _ hδ_pos
      omega
    calc (N + 1) * q ^ (ℓ * m)
        = (N + 1) * q ^ (ℓ * m - 2 * g - 2) * q ^ (2 * g + 2) := by
          rw [mul_assoc, ← pow_add,
            show ℓ * m - 2 * g - 2 + (2 * g + 2) = ℓ * m by omega]
      _ ≤ Divisor.classNumber hF' * q ^ (ℓ * (m + 1)) * q ^ (2 * g + 2) :=
          Nat.mul_le_mul_right _ hchain
      _ = N * q ^ (ℓ * m) := by
          rw [mul_assoc, ← pow_add,
            show ℓ * (m + 1) + (2 * g + 2) = (ℓ + 2 * g + 2) + ℓ * m by ring,
            pow_add, ← mul_assoc]
  have hcontra : N + 1 ≤ N :=
    Nat.le_of_mul_le_mul_right hmul_both (Nat.pow_pos (by omega))
  omega

end FKSchmidt

/-! ### 4. Logarithmic-derivative formula for `weightedPlaceCount` via `zetaPolynomial` -/

section PowerSumFormula

private lemma hasDeriv_mul_one_sub_C_X {R : Type*} [CommRing R] (c : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X) =
      -(1 - PowerSeries.C c * PowerSeries.X) *
        PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r) := by
  let N : PowerSeries R := PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r)
  have hRHS : -(1 - PowerSeries.C c * PowerSeries.X) * N =
      -(N - PowerSeries.C c * (PowerSeries.X * N)) := by ring
  rw [hRHS]
  ext n
  rcases n with _ | k
  · simp [N]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub,
      PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      map_neg, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rcases k with _ | m
    · simp [N]
    · simp [N, pow_succ']

private lemma X_mul_derivative_prod_one_sub {R : Type*} [CommRing R] (S : Multiset R) :
    PowerSeries.X *
        PowerSeries.derivative (S.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod =
      -(S.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
        (S.map fun c ↦ PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [Derivation.leibniz]
    have h1 := hasDeriv_mul_one_sub_C_X a
    calc PowerSeries.X * ((1 - PowerSeries.C a * PowerSeries.X) •
            PowerSeries.derivative (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod +
            (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod •
            PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X))
        = (1 - PowerSeries.C a * PowerSeries.X) *
            (PowerSeries.X * PowerSeries.derivative
              (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod) +
          (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
            (PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C a * PowerSeries.X)) := by
          simp only [smul_eq_mul]; ring
      _ = (1 - PowerSeries.C a * PowerSeries.X) *
            (-(s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
              (s.map fun c ↦ PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r)).sum) +
          (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
            (-(1 - PowerSeries.C a * PowerSeries.X) *
              PowerSeries.mk (fun r ↦ if r = 0 then 0 else a ^ r)) := by
          rw [ih, h1]
      _ = -((1 - PowerSeries.C a * PowerSeries.X) *
              (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod) *
            (PowerSeries.mk (fun r ↦ if r = 0 then 0 else a ^ r) +
              (s.map fun c ↦ PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r)).sum) := by
          ring

/-- Combinatorial identity:
$n \cdot A_n(F/\mathbb{F}_q) = \sum_{k=1}^n N_k(F/\mathbb{F}_q) A_{n-k}(F/\mathbb{F}_q)$. -/
theorem mul_effectiveDivisorCount_eq_sum {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (n : ℕ) :
    n * Divisor.effectiveDivisorCount Fq F n =
      ∑ k ∈ Finset.Icc 1 n, weightedPlaceCount Fq F k *
        Divisor.effectiveDivisorCount Fq F (n - k) := by
  classical
  have hfin_eff (m : ℕ) : (Divisor.effectiveDivisorsOfDegree Fq F m).Finite :=
    Divisor.finite_effectiveDivisorsOfDegree hF m
  have hfin_P (d : ℕ) : {P : Place Fq F | P.degree = d}.Finite :=
    (Place.finite_setOf_degree_le hF d).subset fun _ hP ↦ hP.le
  -- Express `n * A_n` as double sum over `D ∈ Eff_n`, `P ∈ D.support`, `m ∈ [1, D(P)]`.
  let E_n : Finset (Divisor Fq F) := (hfin_eff n).toFinset
  have hLHS : n * Divisor.effectiveDivisorCount Fq F n =
      ∑ D ∈ E_n, ∑ P ∈ D.support, (D.coeff P).toNat * P.degree := by
    rw [Divisor.effectiveDivisorCount_def, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ (hfin_eff n), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hDmem := (hfin_eff n).mem_toFinset.mp hD
    have hdegZ : (n : ℤ) = ∑ P ∈ D.support, D.coeff P * (P.degree : ℤ) := by
      rw [← hDmem.2, Divisor.degree_eq_sum_support]
      rfl
    have hdegN : (n : ℤ) = ((∑ P ∈ D.support, (D.coeff P).toNat * P.degree : ℕ) : ℤ) := by
      rw [hdegZ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Nat.cast_mul, Int.toNat_of_nonneg (AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 P)]
    exact_mod_cast hdegN
  -- Re-index `(D, P, m)` with `1 ≤ m ≤ D(P)` by `k = m * P.degree ∈ [1, n]`.
  let P_le : Finset (Place Fq F) := (Place.finite_setOf_degree_le hF n).toFinset
  have hsupp_sub (D : Divisor Fq F) (hD : D ∈ E_n) : D.support ⊆ P_le := fun P hP ↦ by
    have hDmem := (hfin_eff n).mem_toFinset.mp hD
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hPpos : 1 ≤ D.coeff P := by
      have h0 := AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 P
      have hne : D.coeff P ≠ 0 := AlgebraicGeometry.WeilDivisor.mem_support_iff.mp hP
      omega
    have hterm : (P.degree : ℤ) ≤ Divisor.degree D := by
      rw [Divisor.degree_eq_sum_support]
      have h1 : (P.degree : ℤ) ≤ D.coeff P * (P.degree : ℤ) := by
        nlinarith [P.one_le_degree_of_isFunctionField hF]
      refine h1.trans (Finset.single_le_sum (f := fun Q ↦ D.coeff Q * (Q.degree : ℤ))
        (fun Q _ ↦ mul_nonneg (AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 Q)
          (Nat.cast_nonneg _)) hP)
    rw [hDmem.2] at hterm
    exact_mod_cast hterm
  have hLHS2 : ∑ D ∈ E_n, ∑ P ∈ D.support, (D.coeff P).toNat * P.degree =
      ∑ P ∈ P_le, ∑ m ∈ Finset.Icc 1 n,
        (E_n.filter fun D ↦ (m : ℤ) ≤ D.coeff P).card * P.degree := by
    have hstep1 : ∀ D ∈ E_n, ∑ P ∈ D.support, (D.coeff P).toNat * P.degree =
        ∑ P ∈ P_le, (D.coeff P).toNat * P.degree := fun D hD ↦
      Finset.sum_subset (hsupp_sub D hD) fun P _ hnot ↦ by
        rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hnot, Int.toNat_zero, zero_mul]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hinner (D : Divisor Fq F) (hD : D ∈ E_n) :
        (D.coeff P).toNat * P.degree =
          ∑ m ∈ Finset.Icc 1 n, if (m : ℤ) ≤ D.coeff P then P.degree else 0 := by
      have hDmem := (hfin_eff n).mem_toFinset.mp hD
      have hD0 : 0 ≤ D.coeff P := AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 P
      have hle_n : (D.coeff P).toNat ≤ n := by
        by_cases hPs : P ∈ D.support
        · have hterm : D.coeff P * (P.degree : ℤ) ≤ Divisor.degree D := by
            rw [Divisor.degree_eq_sum_support]
            exact Finset.single_le_sum (f := fun Q ↦ D.coeff Q * (Q.degree : ℤ))
              (fun Q _ ↦ mul_nonneg (AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 Q)
                (Nat.cast_nonneg _)) hPs
          have hP1 : (1 : ℤ) ≤ (P.degree : ℤ) := by
            exact_mod_cast P.one_le_degree_of_isFunctionField hF
          rw [hDmem.2] at hterm
          have hDP : D.coeff P ≤ (n : ℤ) := by nlinarith
          omega
        · rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPs]; simp
      have hfilt : (Finset.Icc 1 n).filter (fun m : ℕ ↦ (m : ℤ) ≤ D.coeff P) =
          Finset.Icc 1 (D.coeff P).toNat := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
        show (D.coeff P).toNat + 1 - 1 = (D.coeff P).toNat by omega, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  -- Evaluate `(E_n.filter fun D ↦ m ≤ D(P)).card` as `A_{n - m * deg P}` (or `0`).
  have hfilt_card (P : Place Fq F) (m : ℕ) :
      (E_n.filter fun D ↦ (m : ℤ) ≤ D.coeff P).card =
        if m * P.degree ≤ n then
          Divisor.effectiveDivisorCount Fq F (n - m * P.degree)
        else 0 := by
    split_ifs with hle
    · rw [Divisor.effectiveDivisorCount_def, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (hfin_eff (n - m * P.degree))]
      refine Finset.card_bij (fun D _ ↦ D - (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P)
        (fun D hD ↦ ?_) (fun D₁ _ D₂ _ h ↦ sub_left_injective h) (fun D' hD' ↦ ?_)
      · rw [Finset.mem_filter] at hD
        have hDmem := (hfin_eff n).mem_toFinset.mp hD.1
        rw [Set.Finite.mem_toFinset, Divisor.mem_effectiveDivisorsOfDegree_iff]
        refine ⟨fun Q ↦ ?_, ?_⟩
        · change 0 ≤ (D - (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P).coeff Q
          rw [AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
          by_cases hQP : Q = P
          · subst hQP
            rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
            linarith [hD.2]
          · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, sub_zero]
            exact AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 Q
        · rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hDmem.2]
          exact_mod_cast
            (by omega : (n : ℤ) - (m : ℤ) * (P.degree : ℤ) = ((n - m * P.degree : ℕ) : ℤ))
      · have hD'mem := (hfin_eff (n - m * P.degree)).mem_toFinset.mp hD'
        refine ⟨D' + (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P, ?_,
          add_sub_cancel_right _ _⟩
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Divisor.mem_effectiveDivisorsOfDegree_iff]
        refine ⟨⟨fun Q ↦ ?_, ?_⟩, ?_⟩
        · change 0 ≤ (D' + (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P).coeff Q
          rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
          have hQ0 := AlgebraicGeometry.WeilDivisor.coeff_nonneg hD'mem.1 Q
          by_cases hQP : Q = P
          · subst hQP
            rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
            linarith [Nat.cast_nonneg (α := ℤ) m]
          · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, add_zero]
            exact hQ0
        · rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'mem.2]
          omega
        · rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul,
            AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
          linarith [AlgebraicGeometry.WeilDivisor.coeff_nonneg hD'mem.1 P]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro D hD hmD
      have hDmem := (hfin_eff n).mem_toFinset.mp hD
      have hterm : D.coeff P * (P.degree : ℤ) ≤ Divisor.degree D := by
        by_cases hPs : P ∈ D.support
        · rw [Divisor.degree_eq_sum_support]
          exact Finset.single_le_sum (f := fun Q ↦ D.coeff Q * (Q.degree : ℤ))
            (fun Q _ ↦ mul_nonneg (AlgebraicGeometry.WeilDivisor.coeff_nonneg hDmem.1 Q)
              (Nat.cast_nonneg _)) hPs
        · rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPs, zero_mul, hDmem.2]
          exact Nat.cast_nonneg n
      rw [hDmem.2] at hterm
      have hmul : (m : ℤ) * (P.degree : ℤ) ≤ (n : ℤ) :=
        (mul_le_mul_of_nonneg_right hmD (Nat.cast_nonneg _)).trans hterm
      exact hle (by exact_mod_cast hmul)
  rw [hLHS, hLHS2]
  simp_rw [hfilt_card]
  rw [← Finset.sum_product']
  have hstep : ∑ x ∈ P_le ×ˢ Finset.Icc 1 n,
      (if x.2 * x.1.degree ≤ n then
        Divisor.effectiveDivisorCount Fq F (n - x.2 * x.1.degree) else 0) * x.1.degree =
      ∑ x ∈ (P_le ×ˢ Finset.Icc 1 n).filter (fun x ↦ x.2 * x.1.degree ≤ n),
        Divisor.effectiveDivisorCount Fq F (n - x.2 * x.1.degree) * x.1.degree := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hstep, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
    (g := fun x : Place Fq F × ℕ ↦ x.2 * x.1.degree) (fun x hx ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      exact Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hx.1.2.1 (x.1.one_le_degree_of_isFunctionField hF), hx.2⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds := Finset.mem_Icc.mp hk
  have hinner_eq :
      ∑ x ∈ ((P_le ×ˢ Finset.Icc 1 n).filter fun x ↦ x.2 * x.1.degree ≤ n).filter
        (fun x ↦ x.2 * x.1.degree = k),
      Divisor.effectiveDivisorCount Fq F (n - x.2 * x.1.degree) * x.1.degree =
      Divisor.effectiveDivisorCount Fq F (n - k) *
        ∑ x ∈ ((P_le ×ˢ Finset.Icc 1 n).filter fun x ↦ x.2 * x.1.degree ≤ n).filter
          (fun x ↦ x.2 * x.1.degree = k), x.1.degree := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hinner_eq, mul_comm]
  congr 1
  -- Show the inner sum over `(P, m)` with `m * P.degree = k` equals `weightedPlaceCount Fq F k`.
  let T := ((P_le ×ˢ Finset.Icc 1 n).filter fun x ↦ x.2 * x.1.degree ≤ n).filter
    fun x ↦ x.2 * x.1.degree = k
  have hT_eq : ∑ x ∈ T, x.1.degree =
      ∑ d ∈ k.divisors, ∑ x ∈ T.filter (fun x ↦ x.1.degree = d), x.1.degree := by
    rw [Finset.sum_fiberwise_of_maps_to (t := k.divisors)
      (g := fun x : Place Fq F × ℕ ↦ x.1.degree)]
    intro x hx
    have hmul : x.2 * x.1.degree = k := (Finset.mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.2, by linarith [mul_comm x.2 x.1.degree]⟩, by omega⟩
  rw [hT_eq, weightedPlaceCount_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ k := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hconst_d : ∑ x ∈ T.filter (fun x ↦ x.1.degree = d), x.1.degree =
      (T.filter fun x ↦ x.1.degree = d).card * d := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul]
  rw [hconst_d, mul_comm, Set.ncard_eq_toFinset_card _ (hfin_P d)]
  congr 1
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun P hP ↦ ?_)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact (Finset.mem_filter.mp hx).2
  · have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
    rw [h1] at hm1; rw [h2] at hm2
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_right hd_pos (hm1.trans hm2.symm))
  · have hPd : P.degree = d := (hfin_P d).mem_toFinset.mp hP
    have hkd_le : k / d ≤ n := (Nat.div_le_self k d).trans hk_bounds.2
    have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hP_le : P.degree ≤ n := hPd.symm ▸ (Nat.le_of_dvd (by omega) hd_dvd).trans hk_bounds.2
    refine ⟨(P, k / d), ?_, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, P_le]
    have hmul : k / d * P.degree = k := by rw [hPd, Nat.div_mul_cancel hd_dvd]
    exact ⟨⟨⟨⟨hP_le, hkd_pos, hkd_le⟩, hmul.le.trans hk_bounds.2⟩, hmul⟩, hPd⟩

/-- The reciprocal $L$-polynomial
$P_{\mathrm{rev}}(T) = T^{2g} L_{F/\mathbb{F}_q}(1/T) \in \mathbb{C}[T]$. -/
noncomputable def zetaRecipPoly (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] :
    Polynomial ℂ :=
  ((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).reverse

lemma zetaRecipPoly_def (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] :
    zetaRecipPoly Fq F = ((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).reverse := rfl

lemma zetaRecipPoly_monic_and_degree {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    (zetaRecipPoly Fq F).Monic ∧
      (zetaRecipPoly Fq F).natDegree = 2 * genus Fq F ∧
      (zetaRecipPoly Fq F).roots.card = 2 * genus Fq F := by
  have hD₁ := exists_divisor_degree_one hF hex
  set Lc : Polynomial ℂ := (zetaPolynomial Fq F).map (Int.castRingHom ℂ)
  have hdeg_L : Lc.natDegree = 2 * genus Fq F := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_zetaPolynomial hF hD₁]
  have h0_L : Lc.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, coeff_zero_zetaPolynomial hF]; simp
  have htrail_L : Lc.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0_L]; exact one_ne_zero))
  have hrev_deg : Lc.reverse.natDegree = 2 * genus Fq F := by
    rw [Polynomial.reverse_natDegree, htrail_L, Nat.sub_zero, hdeg_L]
  have hmonic : Lc.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail_L, h0_L]
  have hroots : Lc.reverse.roots.card = 2 * genus Fq F := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Lc.reverse), hrev_deg]
  exact ⟨hmonic, hrev_deg, hroots⟩

lemma zetaRecipPoly_root_ne_zero_and_dual {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {ω : ℂ} (hω : ω ∈ (zetaRecipPoly Fq F).roots) :
    ω ≠ 0 ∧ (Nat.card Fq : ℂ) / ω ∈ (zetaRecipPoly Fq F).roots := by
  have hD₁ := exists_divisor_degree_one hF hex
  set Lc : Polynomial ℂ := (zetaPolynomial Fq F).map (Int.castRingHom ℂ)
  have hdeg_L : Lc.natDegree = 2 * genus Fq F := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_zetaPolynomial hF hD₁]
  have ⟨hmonic, hrev_deg, _⟩ := zetaRecipPoly_monic_and_degree hF hex
  have hrev_ne : Lc.reverse ≠ 0 := hmonic.ne_zero
  have hroot : Lc.reverse.IsRoot ω := (Polynomial.mem_roots hrev_ne).mp hω
  have hω_ne : ω ≠ 0 := by
    rintro rfl
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff, hdeg_L, Polynomial.coeff_map,
      coeff_two_mul_genus_zetaPolynomial hF hD₁] at hroot
    have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact pow_ne_zero (genus Fq F) hq0 (by simpa using hroot)
  refine ⟨hω_ne, (Polynomial.mem_roots hrev_ne).mpr ?_⟩
  -- Relate `Lc.reverse.eval z` and `Lc.eval (1 / z)` for `z ≠ 0`.
  have heval_rev (z : ℂ) (hz : z ≠ 0) :
      Lc.reverse.eval z = z ^ (2 * genus Fq F) * Lc.eval (1 / z) := by
    rw [Polynomial.eval_eq_sum_range' (n := 2 * genus Fq F + 1)
          (by change (zetaRecipPoly Fq F).natDegree < _; omega),
      Polynomial.eval_eq_sum_range' (by omega : Lc.natDegree < 2 * genus Fq F + 1),
      Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun i ↦ Lc.reverse.coeff i * z ^ i) (2 * genus Fq F + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ 2 * genus Fq F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel]
    rw [Polynomial.coeff_reverse, hdeg_L, Polynomial.revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hle, one_div, inv_pow]
    have hpow : z ^ (2 * genus Fq F) = z ^ (2 * genus Fq F - i) * z ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    field_simp [hz]
  have hL_inv : Lc.eval (1 / ω) = 0 := by
    have h1 := heval_rev ω hω_ne
    rw [hroot] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hω_ne)
  have hfe := aeval_zetaPolynomial_functional_equation hF hD₁ (E := ℂ) (t := 1 / ω)
    (one_div_ne_zero hω_ne)
  have haeval (z : ℂ) : Polynomial.aeval z (zetaPolynomial Fq F) = Lc.eval z := by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  rw [haeval, haeval, hL_inv] at hfe
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hfac_ne : (Nat.card Fq : ℂ) ^ genus Fq F * (1 / ω) ^ (2 * genus Fq F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ (one_div_ne_zero hω_ne))
  have hL_dual : Lc.eval (1 / ((Nat.card Fq : ℂ) * (1 / ω))) = 0 :=
    (mul_eq_zero.mp hfe.symm).resolve_left hfac_ne
  rw [Polynomial.IsRoot.def, heval_rev ((Nat.card Fq : ℂ) / ω) (div_ne_zero hq0 hω_ne)]
  have harg : 1 / ((Nat.card Fq : ℂ) / ω) = 1 / ((Nat.card Fq : ℂ) * (1 / ω)) := by
    field_simp [hq0, hω_ne]
  rw [harg, hL_dual, mul_zero]

/-- **Power-sum formula**: for every geometric function field $F / \mathbb{F}_q$ and $r \ge 1$,
$N_r(F/\mathbb{F}_q) = q^r + 1 - \sum_{\omega \in \mathrm{roots}(P_{\mathrm{rev}})} \omega^r$. -/
theorem weightedPlaceCount_eq_sub_sum_roots {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {r : ℕ} (hr : 1 ≤ r) :
    (weightedPlaceCount Fq F r : ℂ) =
      (Nat.card Fq : ℂ) ^ r + 1 - ((zetaRecipPoly Fq F).roots.map (· ^ r)).sum := by
  have hD₁ := exists_divisor_degree_one hF hex
  set Lc : Polynomial ℂ := (zetaPolynomial Fq F).map (Int.castRingHom ℂ)
  set S := (zetaRecipPoly Fq F).roots
  have ⟨hmonic, hrev_deg, hS_card⟩ := zetaRecipPoly_monic_and_degree hF hex
  have hdeg_L : Lc.natDegree = 2 * genus Fq F := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_zetaPolynomial hF hD₁]
  -- Factor `Lc` as `∏_{ω ∈ S} (1 - C ω * X)` in `ℂ[X]`.
  have hLc_prod : Lc = (S.map fun ω ↦ 1 - Polynomial.C ω * Polynomial.X).prod := by
    have hsplit : zetaRecipPoly Fq F = (S.map fun ω ↦ Polynomial.X - Polynomial.C ω).prod := by
      have hs := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits (zetaRecipPoly Fq F))
      rw [hmonic.leadingCoeff, map_one, one_mul] at hs
      exact hs
    have hrev_eq : ∀ z : ℂ, z ≠ 0 →
        Lc.eval z = ((S.map fun ω ↦ 1 - Polynomial.C ω * Polynomial.X).prod).eval z := by
      intro z hz
      have h1 : (zetaRecipPoly Fq F).eval (1 / z) = (1 / z) ^ (2 * genus Fq F) * Lc.eval z := by
        rw [zetaRecipPoly_def,
          Polynomial.eval_eq_sum_range' (n := 2 * genus Fq F + 1)
            (by change (zetaRecipPoly Fq F).natDegree < _; omega),
          Polynomial.eval_eq_sum_range' (by omega : Lc.natDegree < 2 * genus Fq F + 1),
          Finset.mul_sum,
          ← Finset.sum_range_reflect (fun i ↦ Lc.reverse.coeff i * (1 / z) ^ i)
            (2 * genus Fq F + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : i ≤ 2 * genus Fq F := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        rw [Polynomial.coeff_reverse, hdeg_L, Polynomial.revAt_le (Nat.sub_le _ _),
          Nat.sub_sub_self hle]
        have hpow : (1 / z) ^ (2 * genus Fq F) = (1 / z) ^ (2 * genus Fq F - i) * (1 / z) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow]
        simp only [one_div, inv_pow]
        field_simp [hz]
      have h2_gen (T : Multiset ℂ) :
          ((T.map fun ω ↦ Polynomial.X - Polynomial.C ω).prod).eval (1 / z) =
            (1 / z) ^ T.card *
              ((T.map fun ω ↦ 1 - Polynomial.C ω * Polynomial.X).prod).eval z := by
        induction T using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
            Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_one]
          rw [ih]
          have hfac : 1 / z - a = (1 / z) * (1 - a * z) := by field_simp [hz]
          rw [hfac]; ring
      have h2 := h2_gen S
      rw [← hsplit, hS_card] at h2
      exact mul_left_cancel₀ (pow_ne_zero _ (one_div_ne_zero hz)) (h1.symm.trans h2)
    have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
    have hsub_inf : Set.univ \ ({0} : Set ℂ) ⊆ {z : ℂ |
        Lc.eval z = ((S.map fun ω ↦ 1 - Polynomial.C ω * Polynomial.X).prod).eval z} :=
      fun z hz ↦ hrev_eq z hz.2
    exact Polynomial.eq_of_infinite_eval_eq Lc _ (hinf.mono hsub_inf)
  -- Move identity `(1 - X) * (1 - q X) * Z(X) = Lc(X)` to `PowerSeries ℂ`.
  let Zc : PowerSeries ℂ := (zetaSeries Fq F).map (Int.castRingHom ℂ)
  let Nser : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (weightedPlaceCount Fq F n : ℂ)
  let Lprod : PowerSeries ℂ := (S.map fun ω ↦ 1 - PowerSeries.C ω * PowerSeries.X).prod
  have hZ_eq : (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card Fq : ℂ) * PowerSeries.X) * Zc =
      Lprod := by
    have hZint := coe_zetaPolynomial hF hD₁
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZint
    rw [clearedZetaSeries_def] at hmap
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C] at hmap
    have hcoe_map : PowerSeries.map (Int.castRingHom ℂ) (zetaPolynomial Fq F : PowerSeries ℤ) =
        (Lc : PowerSeries ℂ) := by
      ext n; simp [Lc]
    rw [hcoe_map, hLc_prod] at hmap
    have hprod_coe : ∀ T : Multiset ℂ,
        (((T.map fun ω ↦ 1 - Polynomial.C ω * Polynomial.X).prod :
            Polynomial ℂ) : PowerSeries ℂ) =
          (T.map fun ω ↦ 1 - PowerSeries.C ω * PowerSeries.X).prod := fun T ↦ by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ih]
        congr 1
        simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hprod_coe S] at hmap
    simpa [Zc, Lprod] using hmap.symm
  -- Formal logarithmic derivative of `Zc`: `X * Zc' = Zc * Nser`.
  have hZ_deriv : PowerSeries.X * PowerSeries.derivative Zc = Zc * Nser := by
    ext n
    rcases n with _ | k
    · simp [Nser]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
      have hZc (m : ℕ) :
          (PowerSeries.coeff m) Zc = (Divisor.effectiveDivisorCount Fq F m : ℂ) := by
        simp [Zc]
      rw [hZc, mul_comm]
      have hcomb := congrArg (Nat.cast : ℕ → ℂ) (mul_effectiveDivisorCount_eq_sum hF (k + 1))
      push_cast at hcomb
      rw [hcomb, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (PowerSeries.coeff i) Zc * (PowerSeries.coeff j) Nser) (k + 1), Finset.sum_range_succ]
      simp only [Nat.sub_self, Nser, PowerSeries.coeff_mk, ite_true, mul_zero, add_zero]
      refine Finset.sum_bij (fun m _ ↦ k + 1 - m) (fun m hm ↦ ?_)
        (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun i hi ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · rw [Finset.mem_range] at hi
        exact ⟨k + 1 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hm
        have hsub : k + 1 - (k + 1 - m) = m := by omega
        rw [hsub, hZc, ite_eq_right (by omega), mul_comm]
  -- Apply `X * derivative` to both sides of `hZ_eq` and cancel `Lprod ≠ 0`.
  let Oser : PowerSeries ℂ := PowerSeries.mk fun n ↦ if n = 0 then 0 else (1 : ℂ) ^ n
  let Qser : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (Nat.card Fq : ℂ) ^ n
  let Sser : PowerSeries ℂ :=
    (S.map fun ω ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else ω ^ n).sum
  have h1_deriv : PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.X) =
      -(1 - PowerSeries.X) * Oser := by
    simpa [Oser] using hasDeriv_mul_one_sub_C_X (1 : ℂ)
  have hq_deriv : PowerSeries.X * PowerSeries.derivative
        (1 - PowerSeries.C (Nat.card Fq : ℂ) * PowerSeries.X) =
      -(1 - PowerSeries.C (Nat.card Fq : ℂ) * PowerSeries.X) * Qser :=
    hasDeriv_mul_one_sub_C_X (Nat.card Fq : ℂ)
  have hL_deriv : PowerSeries.X * PowerSeries.derivative Lprod = -Lprod * Sser :=
    X_mul_derivative_prod_one_sub S
  have hLHS_deriv : PowerSeries.X * PowerSeries.derivative Lprod =
      Lprod * (Nser - Oser - Qser) := by
    conv_lhs => rw [← hZ_eq]
    rw [Derivation.leibniz, Derivation.leibniz]
    set A : PowerSeries ℂ := 1 - PowerSeries.X
    set B : PowerSeries ℂ := 1 - PowerSeries.C (Nat.card Fq : ℂ) * PowerSeries.X
    calc PowerSeries.X * ((A * B) • PowerSeries.derivative Zc +
            Zc • (A • PowerSeries.derivative B + B • PowerSeries.derivative A))
        = A * B * (PowerSeries.X * PowerSeries.derivative Zc) +
          A * Zc * (PowerSeries.X * PowerSeries.derivative B) +
          B * Zc * (PowerSeries.X * PowerSeries.derivative A) := by
          simp only [smul_eq_mul]; ring
      _ = A * B * (Zc * Nser) + A * Zc * (-B * Qser) + B * Zc * (-A * Oser) := by
          rw [hZ_deriv, hq_deriv, h1_deriv]
      _ = A * B * Zc * (Nser - Oser - Qser) := by ring
      _ = Lprod * (Nser - Oser - Qser) := by rw [hZ_eq]
  have hLprod_ne : Lprod ≠ 0 := by
    intro h0
    have hc0 : (PowerSeries.constantCoeff Lprod) = 1 := by
      have hgen (T : Multiset ℂ) :
          PowerSeries.constantCoeff
            (T.map fun ω ↦ 1 - PowerSeries.C ω * PowerSeries.X).prod = 1 := by
        induction T using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]
      exact hgen S
    rw [h0, map_zero] at hc0
    exact zero_ne_one hc0
  have hser_eq : Nser - Oser - Qser = -Sser :=
    mul_left_cancel₀ hLprod_ne (hLHS_deriv.symm.trans (hL_deriv.trans (by ring)))
  have hcoeff_r := congrArg (PowerSeries.coeff r) hser_eq
  have hr0 : r ≠ 0 := by omega
  have hcoeff_Sser : (PowerSeries.coeff r) Sser = (S.map (· ^ r)).sum := by
    have hgen (T : Multiset ℂ) :
        (PowerSeries.coeff r)
          (T.map fun ω ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else ω ^ n).sum =
          (T.map (· ^ r)).sum := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, map_add, PowerSeries.coeff_mk,
          ite_eq_right hr0, ih]
    exact hgen S
  simp only [map_sub, map_neg, Nser, Oser, Qser, PowerSeries.coeff_mk, ite_eq_right hr0,
    one_pow] at hcoeff_r
  rw [hcoeff_Sser] at hcoeff_r
  linear_combination hcoeff_r

end PowerSumFormula

end TauCeti.FunctionField
