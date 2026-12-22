module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

/-!
# Formal Zeta Series and Constant-Extension Euler Products for Function Fields

For an algebraic function field $F / k$ with finite exact constant field $k$, this file defines
the rational place count $N(F)$, the effective divisor counts $A_n$, and the formal zeta power
series $Z_F(t) = \sum_{n \ge 0} A_n t^n \in \mathbb{Q}\llbracket t \rrbracket$. It constructs
finite constant-field extensions of any prescribed positive degree $r$, computes the splitting of
places in such extensions ($\deg P' = \deg P / \gcd(\deg P, r)$ with $\gcd(\deg P, r)$ places
above $P$), and proves the base-change identity
$Z_{F \cdot k_r}(t^r) = \prod_{j=0}^{r-1} Z_F(\omega^j t)$ in $\mathbb{C}\llbracket t \rrbracket$
using finite truncated Euler products.

## Main definitions

* `TauCeti.rationalPlaceCard`: the number $N(F)$ of places of degree $1$ of $F / k$.
* `TauCeti.effectiveDivisorCount`: the number $A_n$ of effective divisors of degree $n$.
* `TauCeti.formalZetaSeries`: the formal zeta series $Z_F(t) \in \mathbb{Q}\llbracket t \rrbracket$.

## Main results

* `TauCeti.exists_constantExtension_finrank_eq`: existence of a degree-$r$ constant field
  extension inside an algebraic closure of $F$.
* `TauCeti.Place.degree_of_constantCompositum_eq_top_finite` and
  `TauCeti.Place.ncard_fibre_of_constantCompositum_eq_top_finite`: place degrees and fibre
  cardinalities in a finite constant field extension.
* `TauCeti.expand_zetaSeries_eq_prod_rescale`: the base-change identity for $Z_F(t)$.
-/

@[expose] public section

open scoped Polynomial

namespace TauCeti

open AlgebraicGeometry

universe u v

/-! ### 1. Rational places, effective divisors, and finite constant extensions -/

section BasicCounts

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- The number $N(F)$ of places of degree $1$ of a function field $F / k$. -/
noncomputable def rationalPlaceCard (hF : IsFunctionField k F) : ℕ :=
  let _ := hF
  {P : Place k F | P.degree = 1}.ncard

theorem rationalPlaceCard_def (hF : IsFunctionField k F) :
    rationalPlaceCard hF = {P : Place k F | P.degree = 1}.ncard := rfl

/-- The number $A_n$ of effective divisors of degree $n$ of a function field $F / k$. -/
noncomputable def effectiveDivisorCount (hF : IsFunctionField k F) (n : ℕ) : ℕ :=
  let _ := hF
  {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.ncard

theorem effectiveDivisorCount_def (hF : IsFunctionField k F) (n : ℕ) :
    effectiveDivisorCount hF n =
      {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.ncard := rfl

theorem finite_effectiveDivisors (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.Finite :=
  (Divisor.finite_setOf_nonneg_degree_le hF n).subset fun _ hD ↦ ⟨hD.1, hD.2.le⟩

theorem finite_rationalPlaces (hF : IsFunctionField k F) [Finite k] :
    {P : Place k F | P.degree = 1}.Finite :=
  (Place.finite_setOf_degree_le hF 1).subset fun _ hP ↦ hP.le

theorem effectiveDivisorCount_zero (hF : IsFunctionField k F) :
    effectiveDivisorCount hF 0 = 1 := by
  rw [effectiveDivisorCount_def]
  have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (0 : ℤ)} = {0} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, hdeg⟩
      exact (Divisor.degree_eq_zero_iff hF h0).mp hdeg
    · rintro rfl
      exact ⟨le_rfl, Divisor.degree_zero⟩
  rw [Nat.cast_zero, hset, Set.ncard_singleton]

theorem effectiveDivisorCount_one (hF : IsFunctionField k F) :
    effectiveDivisorCount hF 1 = rationalPlaceCard hF := by
  rw [effectiveDivisorCount_def, rationalPlaceCard_def, Nat.cast_one]
  refine Set.ncard_congr
    (fun D (hD : D ∈ {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = 1}) ↦
      (Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD.1 hD.2).choose) ?_ ?_ ?_
  · intro D hD
    exact (Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD.1 hD.2).choose_spec.1
  · intro D₁ D₂ hD₁ hD₂ hEq
    have h1 := (Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD₁.1 hD₁.2).choose_spec.2
    have h2 := (Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD₂.1 hD₂.2).choose_spec.2
    rw [h1, h2, hEq]
  · intro P hP
    have hmem : WeilDivisor.ofPoint P ∈ {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = 1} :=
      ⟨WeilDivisor.ofPoint_nonneg P, by rw [Divisor.degree_ofPoint]; exact_mod_cast hP⟩
    refine ⟨WeilDivisor.ofPoint P, hmem, ?_⟩
    have hspec :=
      (Divisor.exists_eq_ofPoint_of_degree_eq_one hF hmem.1 hmem.2).choose_spec.2
    exact (WeilDivisor.ofPoint_injective hspec).symm

variable (F) in
/-- Existence of a finite constant field extension of any prescribed positive degree $r$ inside an
algebraic closure of $F$. -/
theorem exists_constantExtension_finrank_eq [Finite k] (r : ℕ) (hr : 0 < r) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Normal k k' ∧ Algebra.IsSeparable k k' ∧
        Module.finrank k k' = r ∧ Nat.card k' = Nat.card k ^ r ∧
          constantCompositum F k' F' = ⊤ := by
  let q := Nat.card k
  obtain ⟨p, hp⟩ := CharP.exists k
  have hpPrime : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have hrNe : NeZero r := ⟨hr.ne'⟩
  obtain ⟨F', k', hfin, hnorm, _, hsplit, hcomp⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top F
      (Polynomial.X ^ (q ^ r) - Polynomial.X : k[X])
  have heq : k' ≃ₐ[k] FiniteField.Extension k p r := by
    have h1 : Polynomial.IsSplittingField k (FiniteField.Extension k p r)
        (Polynomial.X ^ (q ^ r) - Polynomial.X) := inferInstance
    exact (Polynomial.IsSplittingField.algEquiv k' (Polynomial.X ^ (q ^ r) - Polynomial.X)).trans
      (Polynomial.IsSplittingField.algEquiv (FiniteField.Extension k p r)
        (Polynomial.X ^ (q ^ r) - Polynomial.X)).symm
  have hrank : Module.finrank k k' = r := by
    rw [LinearEquiv.finrank_eq heq.toLinearEquiv, FiniteField.finrank_extension]
  have hcard : Nat.card k' = q ^ r := by
    rw [Nat.card_congr heq.toEquiv, FiniteField.natCard_extension]
  exact ⟨F', k', hfin, hnorm, inferInstance, hrank, hcard, hcomp⟩

end BasicCounts

/-! ### 2. Splitting of places in finite constant field extensions -/

section PlaceSplitting

variable {k : Type u} {k' : Type*} {F : Type v} {F' : Type*}
  [Field k] [Finite k] [Field k'] [Field F] [Field F']
  [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
  [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- In a finite constant field extension $F' = F \cdot k'$ of degree $r = [k' : k]$ over a finite
exact constant field $k$, every place $P'$ of $F' / k'$ lying over a place $P$ of $F / k$ has
degree $\deg P' = \deg P / \gcd(\deg P, r)$. -/
theorem Place.degree_of_constantCompositum_eq_top_finite [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    P'.degree =
      (P'.restrict k F).degree / Nat.gcd (P'.restrict k F).degree (Module.finrank k k') := by
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  set P := P'.restrict k F
  set d := P.degree
  set r := Module.finrank k k'
  set L := Nat.lcm d r
  let _ : Algebra k P'.ResidueField :=
    ((algebraMap k' P'.ResidueField).comp (algebraMap k k')).toAlgebra
  have _ : IsScalarTower k k' P'.ResidueField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k P.ResidueField P'.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap k' P'.ResidueField (algebraMap k k' c) =
        algebraMap P.ResidueField P'.ResidueField (algebraMap k P.ResidueField c)
      exact (Place.algebraMap_residueField_algebraMap P' c).symm
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have _ : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  have _ : FiniteDimensional k P'.ResidueField := Module.Finite.trans k' P'.ResidueField
  have _ : Finite P.ResidueField := Module.finite_of_finite k
  have _ : Finite k' := Module.finite_of_finite k
  have _ : Finite P'.ResidueField := Module.finite_of_finite k
  have hrpos : 0 < r := Module.finrank_pos
  have hdpos : 0 < d := P.one_le_degree_of_isFunctionField hF
  have htower : r * P'.degree = Module.finrank k P'.ResidueField := by
    rw [Place.degree_eq_finrank]
    exact Module.finrank_mul_finrank k k' P'.ResidueField
  have hdvd_r : r ∣ Module.finrank k P'.ResidueField := ⟨P'.degree, htower.symm⟩
  have hdvd_d : d ∣ Module.finrank k P'.ResidueField := by
    have _ : FiniteDimensional P.ResidueField P'.ResidueField :=
      Module.Finite.of_restrictScalars_finite k P.ResidueField P'.ResidueField
    refine ⟨Module.finrank P.ResidueField P'.ResidueField, ?_⟩
    dsimp only [d]
    rw [Place.degree_eq_finrank]
    exact (Module.finrank_mul_finrank k P.ResidueField P'.ResidueField).symm
  have hlcm_dvd : L ∣ Module.finrank k P'.ResidueField := Nat.lcm_dvd hdvd_d hdvd_r
  -- Every element of `P'.ResidueField` satisfies `z ^ (q ^ L) = z`.
  let q := Nat.card k
  have hLne : L ≠ 0 := Nat.lcm_ne_zero hdpos.ne' hrpos.ne'
  have hpow_iter : ∀ {a : P'.ResidueField} {s t : ℕ},
      a ^ (q ^ s) = a → 0 < t → a ^ (q ^ (s * t)) = a := by
    intro a s t ha ht
    rw [pow_mul]
    induction t with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · simpa using ha
      · rw [pow_succ, pow_mul, ih (Nat.succ_pos n), ha]
  have hfix : ∀ z : P'.ResidueField, z ^ (q ^ L) = z := by
    obtain ⟨p, hp⟩ := CharP.exists k
    have hpPrime : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have _ : CharP P'.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have hpow_add : ∀ a b : P'.ResidueField, (a + b) ^ (q ^ L) = a ^ (q ^ L) + b ^ (q ^ L) := by
      have hq : ∃ m : ℕ, q = p ^ m := by
        let _ := ZMod.algebra k p
        exact ⟨Module.finrank (ZMod p) k, (FiniteField.pow_finrank_eq_natCard p k).symm⟩
      rcases hq with ⟨m, hm⟩
      intro a b
      rw [hm, ← pow_mul]
      exact add_pow_char_pow a b p (m * L)
    let S : Subfield P'.ResidueField :=
      { carrier := {z : P'.ResidueField | z ^ (q ^ L) = z}
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) ^ (q ^ L) = a * b
          rw [mul_pow, ha, hb]
        one_mem' := one_pow _
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) ^ (q ^ L) = a + b
          rw [hpow_add, ha, hb]
        zero_mem' := zero_pow (pow_ne_zero L (Nat.card_pos.ne'))
        neg_mem' := fun {a} ha ↦ by
          change (-a) ^ (q ^ L) = -a
          have h0 : (-a + a) ^ (q ^ L) = (-a) ^ (q ^ L) + a ^ (q ^ L) := hpow_add (-a) a
          rw [neg_add_cancel, zero_pow (pow_ne_zero L (Nat.card_pos.ne')), ha] at h0
          exact eq_neg_of_add_eq_zero_left h0.symm
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ ^ (q ^ L) = a⁻¹
          rw [inv_pow, ha] }
    have hsub_P : ∀ x : P.ResidueField, algebraMap P.ResidueField P'.ResidueField x ∈ S := by
      intro x
      change (algebraMap P.ResidueField P'.ResidueField x) ^ (q ^ L) = _
      have hcardP : Nat.card P.ResidueField = q ^ d := by
        rw [Module.natCard_eq_pow_finrank (K := k)]
        exact congrArg (q ^ ·) P.degree_eq_finrank.symm
      have hxd : (algebraMap P.ResidueField P'.ResidueField x) ^ (q ^ d) =
          algebraMap P.ResidueField P'.ResidueField x := by
        rw [← map_pow]
        congr 1
        let _ := Fintype.ofFinite P.ResidueField
        rw [← hcardP, ← Fintype.card_eq_nat_card]
        exact FiniteField.pow_card x
      obtain ⟨t, ht⟩ := Nat.dvd_lcm_left d r
      have htpos : 0 < t :=
        Nat.pos_of_ne_zero fun h0 ↦ hLne (by dsimp only [L]; rw [ht, h0, mul_zero])
      dsimp only [L]
      rw [ht]
      exact hpow_iter hxd htpos
    have hsub_k' : ∀ c : k', algebraMap k' P'.ResidueField c ∈ S := by
      intro c
      change (algebraMap k' P'.ResidueField c) ^ (q ^ L) = _
      have hcardk' : Nat.card k' = q ^ r := Module.natCard_eq_pow_finrank (K := k)
      have hcr : (algebraMap k' P'.ResidueField c) ^ (q ^ r) =
          algebraMap k' P'.ResidueField c := by
        rw [← map_pow]
        congr 1
        let _ := Fintype.ofFinite k'
        rw [← hcardk', ← Fintype.card_eq_nat_card]
        exact FiniteField.pow_card c
      obtain ⟨t, ht⟩ := Nat.dvd_lcm_right d r
      have htpos : 0 < t :=
        Nat.pos_of_ne_zero fun h0 ↦ hLne (by dsimp only [L]; rw [ht, h0, mul_zero])
      dsimp only [L]
      rw [ht]
      exact hpow_iter hcr htpos
    let S' : IntermediateField P.ResidueField P'.ResidueField :=
      { S with algebraMap_mem' := hsub_P }
    have htop := Place.adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top
      hF hex hcomp P'
    have hle : (⊤ : IntermediateField P.ResidueField P'.ResidueField) ≤ S' := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact hsub_k' c
    intro z
    exact hle (IntermediateField.mem_top (x := z))
  have hcard_le : Nat.card P'.ResidueField ≤ q ^ L := by
    let _ := Fintype.ofFinite P'.ResidueField
    rw [Nat.card_eq_fintype_card]
    let poly : Polynomial P'.ResidueField := Polynomial.X ^ (q ^ L) - Polynomial.X
    have hgt : 1 < q ^ L := Nat.one_lt_pow hLne Finite.one_lt_card
    have hdeg : poly.natDegree = q ^ L := Polynomial.natDegree_X_pow_sub_X hgt
    have hne : poly ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : (Finset.univ : Finset P'.ResidueField).val ⊆ poly.roots := by
      intro z _
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hfix z, sub_self]
    calc Fintype.card P'.ResidueField
        = (Finset.univ : Finset P'.ResidueField).val.card := rfl
      _ ≤ poly.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ = q ^ L := hdeg
  have hle_L : Module.finrank k P'.ResidueField ≤ L := by
    rw [Module.natCard_eq_pow_finrank (K := k)] at hcard_le
    exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hcard_le
  have hfin_eq : Module.finrank k P'.ResidueField = L :=
    Nat.le_antisymm hle_L (Nat.le_of_dvd Module.finrank_pos hlcm_dvd)
  have hmul : r * P'.degree = r * (d / Nat.gcd d r) := by
    rw [htower, hfin_eq]
    have hgcd := Nat.gcd_mul_lcm d r
    have hdvd : Nat.gcd d r ∣ d := Nat.gcd_dvd_left d r
    have h1 : Nat.gcd d r * (r * (d / Nat.gcd d r)) = Nat.gcd d r * L := by
      calc Nat.gcd d r * (r * (d / Nat.gcd d r))
          = r * (Nat.gcd d r * (d / Nat.gcd d r)) := by ring
        _ = r * d := by rw [Nat.mul_div_cancel' hdvd]
        _ = d * r := mul_comm r d
        _ = Nat.gcd d r * L := hgcd.symm
    exact (Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left r hdpos) h1).symm
  exact Nat.mul_left_cancel hrpos hmul

/-- In a finite constant field extension $F' = F \cdot k'$ of degree $r = [k' : k]$ over a finite
exact constant field $k$, a place $P$ of $F / k$ splits into exactly $\gcd(\deg P, r)$ places. -/
theorem Place.ncard_fibre_of_constantCompositum_eq_top_finite [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) (P : Place k F) :
    {P' : Place k' F' | P'.restrict k F = P}.ncard = Nat.gcd P.degree (Module.finrank k k') := by
  have hfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex hcomp P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hconst : ∑ P' ∈ hfin.toFinset, P'.degree =
      hfin.toFinset.card * (P.degree / Nat.gcd P.degree (Module.finrank k k')) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    have hPeq : P'.restrict k F = P := hfin.mem_toFinset.mp hP'
    rw [Place.degree_of_constantCompositum_eq_top_finite hF hex hcomp P', hPeq]
  rw [hconst] at hsum
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hdpos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hqpos : 0 < P.degree / Nat.gcd P.degree (Module.finrank k k') :=
    Nat.div_pos (Nat.le_of_dvd hdpos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hdpos)
  have hmul : hfin.toFinset.card * (P.degree / Nat.gcd P.degree (Module.finrank k k')) =
      Nat.gcd P.degree (Module.finrank k k') *
        (P.degree / Nat.gcd P.degree (Module.finrank k k')) := by
    rw [hsum, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact Nat.mul_right_cancel hqpos hmul

end PlaceSplitting

/-! ### 3. Formal zeta series and base-change Euler product -/

section ZetaSeries

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- The formal zeta power series
$Z_F(t) = \sum_{n \ge 0} A_n t^n \in \mathbb{Q}\llbracket t \rrbracket$. -/
noncomputable def formalZetaSeries (hF : IsFunctionField k F) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (effectiveDivisorCount hF n : ℚ)

@[simp]
theorem coeff_formalZetaSeries (hF : IsFunctionField k F) (n : ℕ) :
    (formalZetaSeries hF).coeff n = (effectiveDivisorCount hF n : ℚ) :=
  PowerSeries.coeff_mk n _

/-- The formal geometric series $\sum_{m \ge 0} t^{d m} \in \mathbb{Q}\llbracket t \rrbracket$. -/
noncomputable def geomSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if d ∣ n then 1 else 0

@[simp]
theorem coeff_geomSeries (d n : ℕ) :
    (geomSeries d).coeff n = if d ∣ n then 1 else 0 :=
  PowerSeries.coeff_mk n _

theorem one_sub_X_pow_mul_geomSeries {d : ℕ} (hd : 0 < d) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ d) * geomSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  by_cases hnd : d ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hiff : d ∣ n - d ↔ d ∣ n := by
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by rw [mul_add, mul_one]; omega⟩
      · rintro ⟨m, hm⟩
        cases m with
        | zero => omega
        | succ m => exact ⟨m, by rw [mul_add, mul_one] at hm; omega⟩
    simp [hnd, hn0, hiff]
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [hnd]
    · have hndvd : ¬ d ∣ n := fun h ↦ hnd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hnd, hn0, hndvd]

/-- Truncated Euler product: on degree $n$, the zeta series agrees with the finite product
of local geometric series over any finite set of places containing all places of degree $\le n$. -/
private lemma coeff_zetaSeries_eq_coeff_prod_geomSeries (hF : IsFunctionField k F) [Finite k]
    {S : Finset (Place k F)} {n : ℕ} (hS : ∀ P : Place k F, P.degree ≤ n → P ∈ S) :
    (formalZetaSeries hF).coeff n = (∏ P ∈ S, geomSeries P.degree).coeff n := by
  classical
  have hprod : ∀ (T : Finset (Place k F)) (m : ℕ),
      (∏ P ∈ T, geomSeries P.degree).coeff m =
        ({D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (m : ℤ) ∧
          ∀ P : Place k F, D.coeff P ≠ 0 → P ∈ T}.ncard : ℚ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro m
      simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.notMem_empty, imp_false,
        Decidable.not_not]
      rcases eq_or_ne m 0 with rfl | hm0
      · have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (0 : ℤ) ∧
            ∀ P : Place k F, D.coeff P = 0} = {0} := by
          ext D
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, h0⟩
            exact WeilDivisor.ext fun P ↦ by simpa using h0 P
          · rintro rfl
            exact ⟨le_rfl, Divisor.degree_zero, fun _ ↦ rfl⟩
        simp [hset]
      · have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (m : ℤ) ∧
            ∀ P : Place k F, D.coeff P = 0} = ∅ := by
          ext D
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hdeg, h0⟩
          have hD0 : D = 0 := WeilDivisor.ext fun P ↦ by simpa using h0 P
          rw [hD0, Divisor.degree_zero] at hdeg
          exact hm0 (by omega)
        simp [hm0, hset]
    | @insert P₀ T hP₀ ih =>
      intro m
      rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (geomSeries P₀.degree).coeff a * (∏ P ∈ T, geomSeries P.degree).coeff b)]
      simp_rw [coeff_geomSeries, ih]
      set E : Set (Divisor k F) := {D | 0 ≤ D ∧ Divisor.degree D = (m : ℤ) ∧
        ∀ P, D.coeff P ≠ 0 → P ∈ insert P₀ T}
      have hEfin : E.Finite := (finite_effectiveDivisors hF m).subset fun D hD ↦ ⟨hD.1, hD.2.1⟩
      have hdpos : 0 < P₀.degree := P₀.one_le_degree_of_isFunctionField hF
      have hcard_eq : (E.ncard : ℚ) = ∑ a ∈ Finset.range (m + 1),
          (if P₀.degree ∣ a then (1 : ℚ) else 0) *
            ({D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = ((m - a : ℕ) : ℤ) ∧
              ∀ P, D.coeff P ≠ 0 → P ∈ T}.ncard : ℚ) := by
        rw [Set.ncard_eq_toFinset_card _ hEfin]
        let f : Divisor k F → ℕ := fun D ↦ (D.coeff P₀).toNat * P₀.degree
        have hmaps : ∀ D ∈ hEfin.toFinset, f D ∈ Finset.range (m + 1) := by
          intro D hD
          have hDm := hEfin.mem_toFinset.mp hD
          have h0 : 0 ≤ D.coeff P₀ := WeilDivisor.coeff_nonneg hDm.1 P₀
          have hle : D.coeff P₀ * P₀.degree ≤ Divisor.degree D := by
            have hsingle : (D.coeff P₀) • WeilDivisor.ofPoint P₀ ≤ D := by
              rw [WeilDivisor.le_iff]
              intro Q
              by_cases hQ : Q = P₀
              · subst hQ; simp
              · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero]
                exact WeilDivisor.coeff_nonneg hDm.1 Q
            have hdegle := Divisor.degree_le_of_le hsingle
            rwa [Divisor.degree_zsmul, Divisor.degree_ofPoint] at hdegle
          rw [hDm.2.1] at hle
          rw [Finset.mem_range]
          have hcast : ((f D : ℕ) : ℤ) = D.coeff P₀ * P₀.degree := by
            dsimp [f]
            rw [Int.toNat_of_nonneg h0]
          omega
        have hfib_sum : hEfin.toFinset.card =
            ∑ a ∈ Finset.range (m + 1), (hEfin.toFinset.filter (fun D ↦ f D = a)).card := by
          have hfilt :
              hEfin.toFinset.filter (fun D ↦ f D ∈ Finset.range (m + 1)) = hEfin.toFinset :=
            Finset.filter_true_of_mem hmaps
          have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := hEfin.toFinset)
            (t := Finset.range (m + 1)) (g := f)
          rw [hfilt] at hsum
          exact hsum.symm
        rw [hfib_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hdvd : P₀.degree ∣ a
        · simp only [hdvd, ↓reduceIte, one_mul]
          set Ea : Set (Divisor k F) :=
            {D | 0 ≤ D ∧ Divisor.degree D = ((m - a : ℕ) : ℤ) ∧ ∀ P, D.coeff P ≠ 0 → P ∈ T}
          have hEafin : Ea.Finite :=
            (finite_effectiveDivisors hF (m - a)).subset fun D hD ↦ ⟨hD.1, hD.2.1⟩
          rw [Set.ncard_eq_toFinset_card _ hEafin]
          norm_cast
          obtain ⟨c, rfl⟩ := hdvd
          refine Finset.card_bij (fun D _ ↦ D - (c : ℤ) • WeilDivisor.ofPoint P₀) ?_ ?_ ?_
          · intro D hD
            rw [Finset.mem_filter, hEfin.mem_toFinset] at hD
            have hfa : (D.coeff P₀).toNat * P₀.degree = P₀.degree * c := hD.2
            have h0 : 0 ≤ D.coeff P₀ := WeilDivisor.coeff_nonneg hD.1.1 P₀
            have hcD : D.coeff P₀ = (c : ℤ) := by
              have hnat : (D.coeff P₀).toNat = c :=
                Nat.mul_right_cancel hdpos (hfa.trans (mul_comm _ _))
              omega
            rw [hEafin.mem_toFinset]
            refine ⟨?_, ?_, ?_⟩
            · rw [WeilDivisor.nonneg_iff]
              intro Q
              rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
              by_cases hQ : Q = P₀
              · subst hQ; simp [hcD]
              · simp [WeilDivisor.coeff_ofPoint_of_ne hQ, WeilDivisor.coeff_nonneg hD.1.1 Q]
            · rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD.1.2.1]
              have hsub : ((m - P₀.degree * c : ℕ) : ℤ) = (m : ℤ) - (P₀.degree * c : ℕ) :=
                Int.ofNat_sub ham
              rw [hsub, Nat.cast_mul]
              ring
            · intro Q hQ
              rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul] at hQ
              by_cases hQP : Q = P₀
              · subst hQP; simp [hcD] at hQ
              · simp only [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, sub_zero] at hQ
                rcases Finset.mem_insert.mp (hD.1.2.2 Q hQ) with rfl | hQT
                · exact (hQP rfl).elim
                · exact hQT
          · intro D₁ _ D₂ _ hsub
            exact sub_left_inj.mp hsub
          · intro D' hD'
            rw [hEafin.mem_toFinset] at hD'
            refine ⟨D' + (c : ℤ) • WeilDivisor.ofPoint P₀, ?_, add_sub_cancel_right _ _⟩
            rw [Finset.mem_filter, hEfin.mem_toFinset]
            have hD'P₀ : D'.coeff P₀ = 0 := by
              by_contra hne
              exact hP₀ (hD'.2.2 P₀ hne)
            refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
            · rw [WeilDivisor.nonneg_iff]
              intro Q
              rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
              have h1 := WeilDivisor.coeff_nonneg hD'.1 Q
              by_cases hQ : Q = P₀
              · subst hQ; simp [hD'P₀]
              · simp [WeilDivisor.coeff_ofPoint_of_ne hQ, h1]
            · rw [Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'.2.1]
              have hsub : ((m - P₀.degree * c : ℕ) : ℤ) = (m : ℤ) - (P₀.degree * c : ℕ) :=
                Int.ofNat_sub ham
              rw [hsub, Nat.cast_mul]
              ring
            · intro Q hQ
              by_cases hQP : Q = P₀
              · subst hQP; exact Finset.mem_insert_self _ _
              · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
                  WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, add_zero] at hQ
                exact Finset.mem_insert_of_mem (hD'.2.2 Q hQ)
            · dsimp [f]
              rw [WeilDivisor.coeff_ofPoint_self, hD'P₀, zero_add, mul_one,
                Int.toNat_natCast, mul_comm]
        · simp only [hdvd, ↓reduceIte, zero_mul]
          norm_cast
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro D _ hfa
          exact hdvd ⟨(D.coeff P₀).toNat, hfa.symm.trans (mul_comm _ _)⟩
      exact hcard_eq.symm
  rw [hprod S n, coeff_formalZetaSeries, effectiveDivisorCount_def]
  congr 2
  ext D
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨h0, hdeg⟩ ↦ ⟨h0, hdeg, fun P hP ↦ ?_⟩, fun ⟨h0, hdeg, _⟩ ↦ ⟨h0, hdeg⟩⟩
  refine hS P ?_
  have hle := Divisor.degree_le_degree_of_coeff_ne_zero h0 hP
  rw [hdeg] at hle
  exact_mod_cast hle

/-- Cyclotomic product identity in $\mathbb{C}[X]$: for a primitive $r$-th root of unity $\omega$
and $d \ge 1$,
$\prod_{j=0}^{r-1} (1 - (\omega^j X)^d) = (1 - X^{r (d / \gcd(d, r))})^{\gcd(d, r)}$. -/
theorem prod_one_sub_mul_pow_poly {r d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
    ∏ j : Fin r, (1 - (Polynomial.C (ω ^ (j : ℕ)) * Polynomial.X) ^ d) =
      (1 - Polynomial.X ^ (r * (d / Nat.gcd d r))) ^ Nat.gcd d r := by
  intro ω
  set g₀ := Nat.gcd d r
  set d' := d / g₀
  set r' := r / g₀
  have hg₀pos : 0 < g₀ := Nat.gcd_pos_of_pos_right d hr
  have hr'pos : 0 < r' := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right d r)) hg₀pos
  have hd'mul : g₀ * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d r)
  have hr'mul : g₀ * r' = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)
  have hω : IsPrimitiveRoot ω r := Complex.isPrimitiveRoot_exp r hr.ne'
  set ζ : ℂ := ω ^ d
  have hζ : IsPrimitiveRoot ζ r' := by
    have hcop : Nat.Coprime d' r' := Nat.coprime_div_gcd_div_gcd hg₀pos
    have h1 : IsPrimitiveRoot (ω ^ g₀) r' := by
      have := hω.pow_of_dvd hg₀pos.ne' (Nat.gcd_dvd_right d r)
      simpa [r'] using this
    have h2 : IsPrimitiveRoot ((ω ^ g₀) ^ d') r' :=
      (h1.pow_iff_coprime hr'pos d').mpr hcop
    simpa [ζ, ← pow_mul, hd'mul] using h2
  let e : Fin r' × Fin g₀ ≃ Fin r :=
    { toFun := fun p ↦ ⟨p.1.val + r' * p.2.val, by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        nlinarith [hr'mul]⟩
      invFun := fun j ↦ (⟨j.val % r', Nat.mod_lt _ hr'pos⟩,
        ⟨j.val / r', Nat.div_lt_of_lt_mul (by rw [mul_comm, hr'mul]; exact j.isLt)⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        · simp [Nat.add_mul_div_left _ _ hr'pos, Nat.div_eq_of_lt ha]
      right_inv := fun ⟨j, hj⟩ ↦ by
        ext
        simp [Nat.mod_add_div] }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  have hterm : ∀ (a : Fin r') (b : Fin g₀),
      (1 - (Polynomial.C (ω ^ (e (a, b) : ℕ)) * Polynomial.X) ^ d) =
        (1 - Polynomial.C (ζ ^ (a : ℕ)) * Polynomial.X ^ d) := by
    intro a b
    rw [mul_pow, ← map_pow]
    congr 2
    have hpow : (ω ^ ((a : ℕ) + r' * (b : ℕ))) ^ d = ζ ^ (a : ℕ) := by
      rw [← pow_mul, mul_comm ((a : ℕ) + _), pow_mul]
      change ζ ^ ((a : ℕ) + r' * (b : ℕ)) = ζ ^ (a : ℕ)
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    exact congrArg Polynomial.C hpow
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]
  have hkey : ∏ a : Fin r', (1 - Polynomial.C (ζ ^ (a : ℕ)) * Polynomial.X ^ d) =
      1 - Polynomial.X ^ (r * d') := by
    have hroots : ∏ a ∈ Finset.range r', (Polynomial.X - Polynomial.C (ζ ^ a)) =
        Polynomial.X ^ r' - 1 := by
      have hcard : (Polynomial.X ^ r' - 1 : ℂ[X]).natDegree = r' := by
        simpa using Polynomial.natDegree_X_pow_sub_C (n := r') (a := (1 : ℂ))
      have hmon : (Polynomial.X ^ r' - 1 : ℂ[X]).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hr'pos.ne'
      have hprod_mon : (∏ a ∈ Finset.range r', (Polynomial.X - Polynomial.C (ζ ^ a))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hprod_deg :
          (∏ a ∈ Finset.range r', (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = r' := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      have hdvd : (∏ a ∈ Finset.range r', (Polynomial.X - Polynomial.C (ζ ^ a))) ∣
          (Polynomial.X ^ r' - 1 : ℂ[X]) := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a ha b hb hab
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr ?_)
          intro heq
          exact hab (hζ.injOn_pow (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
            (sub_eq_zero.mp heq))
        · intro a _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
            ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hmon hdvd
        (by rw [hcard, hprod_deg])).symm
    have hmuldr : d * r' = r * d' := by
      calc d * r' = g₀ * d' * r' := by rw [hd'mul]
        _ = g₀ * r' * d' := by ring
        _ = r * d' := by rw [hr'mul]
    rw [← hmuldr]
    apply Polynomial.funext
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [Polynomial.eval_prod, zero_pow hd.ne', zero_pow (Nat.mul_pos hd hr'pos).ne']
    · have hzd : z ^ d ≠ 0 := pow_ne_zero d hz0
      have heval := congrArg (Polynomial.eval (z ^ d)⁻¹) hroots
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_one] at heval
      rw [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Fin.prod_univ_eq_prod_range (fun a ↦ 1 - ζ ^ a * z ^ d)]
      have hscale : (z ^ d) ^ r' * ∏ a ∈ Finset.range r', ((z ^ d)⁻¹ - ζ ^ a) =
          ∏ a ∈ Finset.range r', (1 - ζ ^ a * z ^ d) := by
        have hpow_const : (z ^ d) ^ r' = ∏ _a ∈ Finset.range r', z ^ d := by
          rw [Finset.prod_const, Finset.card_range]
        rw [hpow_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [mul_sub, mul_inv_cancel₀ hzd, mul_comm (z ^ d)]
      rw [← hscale, heval, mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero r' hzd), mul_one,
        ← pow_mul]
  rw [hkey]

/-- Base-change identity for the formal zeta series: in a degree-$r$ constant field extension
$F' = F \cdot k'$, we have $Z_{F'}(t^r) = \prod_{j=0}^{r-1} Z_F(\omega^j t)$ in
$\mathbb{C}\llbracket t \rrbracket$. -/
theorem expand_zetaSeries_eq_prod_rescale {k' : Type*} {F' : Type*} [Finite k]
    [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    [FiniteDimensional F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : constantCompositum F k' F' = ⊤) :
    PowerSeries.expand (Module.finrank k k') (Module.finrank_pos (R := k) (M := k')).ne'
        (PowerSeries.map (algebraMap ℚ ℂ)
          (formalZetaSeries (hF.of_constantCompositum_eq_top hcomp))) =
      ∏ j : Fin (Module.finrank k k'),
        PowerSeries.rescale
          ((Complex.exp (2 * Real.pi * Complex.I / (Module.finrank k k' : ℂ))) ^ (j : ℕ))
          (PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF)) := by
  classical
  have _ : Finite k' := Module.finite_of_finite k
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  set r := Module.finrank k k'
  have hrpos : 0 < r := Module.finrank_pos
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  ext n
  have hSfin := Place.finite_setOf_degree_le hF n
  set S : Finset (Place k F) := hSfin.toFinset
  have hSmem : ∀ P : Place k F, P.degree ≤ n → P ∈ S := fun P hP ↦ hSfin.mem_toFinset.mpr hP
  have hS'fin : {P' : Place k' F' | P'.restrict k F ∈ S}.Finite := by
    have : {P' : Place k' F' | P'.restrict k F ∈ S} =
        ⋃ P ∈ (S : Set (Place k F)), {P' : Place k' F' | P'.restrict k F = P} := by
      ext P'; simp
    rw [this]
    exact S.finite_toSet.biUnion fun P _ ↦
      Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  set S' : Finset (Place k' F') := hS'fin.toFinset
  have hS'mem : ∀ P' : Place k' F', P'.degree ≤ n / r → P' ∈ S' := by
    intro P' hP'
    rw [hS'fin.mem_toFinset]
    refine hSmem (P'.restrict k F) ?_
    have hdeg := Place.degree_of_constantCompositum_eq_top_finite hF hex hcomp P'
    have hgcd_le : Nat.gcd (P'.restrict k F).degree r ≤ r := Nat.gcd_le_right _ hrpos
    calc (P'.restrict k F).degree
        = Nat.gcd (P'.restrict k F).degree r *
            ((P'.restrict k F).degree / Nat.gcd (P'.restrict k F).degree r) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = Nat.gcd (P'.restrict k F).degree r * P'.degree := by rw [← hdeg]
      _ ≤ r * (n / r) := Nat.mul_le_mul hgcd_le hP'
      _ ≤ n := Nat.mul_div_le n r
  have hcoeff_prod_congr : ∀ {ι : Type} (s : Finset ι) (f g : ι → PowerSeries ℂ),
      (∀ i ∈ s, ∀ m ≤ n, (f i).coeff m = (g i).coeff m) →
      (∏ i ∈ s, f i).coeff n = (∏ i ∈ s, g i).coeff n := by
    intro ι s f g hfg
    have hstrong : ∀ m ≤ n, (∏ i ∈ s, f i).coeff m = (∏ i ∈ s, g i).coeff m := by
      induction s using Finset.induction_on with
      | empty => intro m _; simp
      | @insert a s ha ih =>
        intro m hm
        rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul,
          PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h1 : x.1 ≤ m := by
          have := Finset.mem_antidiagonal.mp hx
          omega
        have h2 : x.2 ≤ m := by
          have := Finset.mem_antidiagonal.mp hx
          omega
        rw [hfg a (Finset.mem_insert_self a s) x.1 (h1.trans hm),
          ih (fun i hi m' hm' ↦ hfg i (Finset.mem_insert_of_mem hi) m' hm') x.2 (h2.trans hm)]
    exact hstrong n le_rfl
  have hRHS : (∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
      (PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF))).coeff n =
      (∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
        (PowerSeries.map (algebraMap ℚ ℂ) (∏ P ∈ S, geomSeries P.degree))).coeff n := by
    refine hcoeff_prod_congr (Finset.univ : Finset (Fin r)) _ _ fun j _ m hm ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_map]
    congr 2
    exact coeff_zetaSeries_eq_coeff_prod_geomSeries hF fun P hP ↦ hSmem P (hP.trans hm)
  have hLHS : (PowerSeries.expand r hrpos.ne'
      (PowerSeries.map (algebraMap ℚ ℂ) (formalZetaSeries hF'))).coeff n =
      (PowerSeries.expand r hrpos.ne'
        (PowerSeries.map (algebraMap ℚ ℂ) (∏ P' ∈ S', geomSeries P'.degree))).coeff n := by
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with hdvd
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
      congr 1
      exact coeff_zetaSeries_eq_coeff_prod_geomSeries hF' hS'mem
    · rfl
  rw [hLHS, hRHS]
  suffices hseries :
      PowerSeries.expand r hrpos.ne'
        (PowerSeries.map (algebraMap ℚ ℂ) (∏ P' ∈ S', geomSeries P'.degree)) =
      ∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
        (PowerSeries.map (algebraMap ℚ ℂ) (∏ P ∈ S, geomSeries P.degree)) by
    rw [hseries]
  set A : PowerSeries ℂ := ∏ P' ∈ S', (1 - (PowerSeries.X : PowerSeries ℂ) ^ (r * P'.degree))
  set B : PowerSeries ℂ := ∏ j : Fin r, ∏ P ∈ S,
    (1 - (PowerSeries.C (ω ^ (j : ℕ)) * PowerSeries.X) ^ P.degree)
  have hAB : A = B := by
    have hgroup : A = ∏ P ∈ S, ∏ P' ∈ S'.filter (fun Q ↦ Q.restrict k F = P),
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ (r * P'.degree)) := by
      dsimp [A]
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun P' : Place k' F' ↦ P'.restrict k F)]
      intro P' hP'
      exact hS'fin.mem_toFinset.mp hP'
    rw [hgroup]
    dsimp [B]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hfib : (S'.filter (fun Q ↦ Q.restrict k F = P)).card = Nat.gcd P.degree r := by
      have hfibset : (S'.filter (fun Q ↦ Q.restrict k F = P) : Set (Place k' F')) =
          {Q : Place k' F' | Q.restrict k F = P} := by
        ext Q
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        dsimp only [S']
        rw [hS'fin.mem_toFinset]
        change Q.restrict k F ∈ S
        rw [h]
        exact hP
      rw [← Set.ncard_coe_finset, hfibset]
      exact Place.ncard_fibre_of_constantCompositum_eq_top_finite hF hex hcomp P
    have hconst : ∏ P' ∈ S'.filter (fun Q ↦ Q.restrict k F = P),
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ (r * P'.degree)) =
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ (r * (P.degree / Nat.gcd P.degree r))) ^
          Nat.gcd P.degree r := by
      trans ∏ _P' ∈ S'.filter (fun Q ↦ Q.restrict k F = P),
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ (r * (P.degree / Nat.gcd P.degree r)))
      · refine Finset.prod_congr rfl fun P' hP' ↦ ?_
        have hres := (Finset.mem_filter.mp hP').2
        rw [Place.degree_of_constantCompositum_eq_top_finite hF hex hcomp P', hres]
      · rw [Finset.prod_const, hfib]
    rw [hconst]
    have hpoly := prod_one_sub_mul_pow_poly hrpos (P.one_le_degree_of_isFunctionField hF)
    have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
    simp only [map_prod, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hps
    simpa only [← map_pow] using hps.symm
  have hA_mul : A * PowerSeries.expand r hrpos.ne'
      (PowerSeries.map (algebraMap ℚ ℂ) (∏ P' ∈ S', geomSeries P'.degree)) = 1 := by
    dsimp only [A]
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun P' _ ↦ ?_
    have h1 := one_sub_X_pow_mul_geomSeries (P'.one_le_degree_of_isFunctionField hF')
    have h2 := congrArg (PowerSeries.expand r hrpos.ne' ∘ PowerSeries.map (algebraMap ℚ ℂ)) h1
    simp only [Function.comp_apply, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X,
      PowerSeries.expand_X, ← pow_mul] at h2
    exact h2
  have hB_mul : B * (∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
      (PowerSeries.map (algebraMap ℚ ℂ) (∏ P ∈ S, geomSeries P.degree))) = 1 := by
    dsimp only [B]
    simp_rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun P _ ↦ ?_
    have h1 := one_sub_X_pow_mul_geomSeries (P.one_le_degree_of_isFunctionField hF)
    have h2 := congrArg (PowerSeries.rescale (ω ^ (j : ℕ)) ∘ PowerSeries.map (algebraMap ℚ ℂ)) h1
    simpa only [Function.comp_apply, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X,
      PowerSeries.rescale_X] using h2
  calc PowerSeries.expand r hrpos.ne'
        (PowerSeries.map (algebraMap ℚ ℂ) (∏ P' ∈ S', geomSeries P'.degree))
      = 1 * _ := (one_mul _).symm
    _ = (B * _) * _ := by rw [hB_mul]
    _ = (∏ j : Fin r, PowerSeries.rescale (ω ^ (j : ℕ))
          (PowerSeries.map (algebraMap ℚ ℂ) (∏ P ∈ S, geomSeries P.degree))) *
          (A * PowerSeries.expand r hrpos.ne'
            (PowerSeries.map (algebraMap ℚ ℂ) (∏ P' ∈ S', geomSeries P'.degree))) := by
          rw [← hAB]; ring
    _ = _ := by rw [hA_mul, mul_one]

end ZetaSeries

end TauCeti
