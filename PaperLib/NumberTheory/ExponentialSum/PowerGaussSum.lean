module

public import PaperLib.NumberTheory.ExponentialSum.KonyaginBound

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

/-!
# Power Gauss Sums and $n$-th Power Subfield Intersections

This module formalizes the $n$-th power subgroup of the unit group $R^\times$ of a commutative
monoid $R$ together with its associated finite subset in $R$, establishes cardinality and root-fiber
formulas over finite fields, proves the power Gauss sum decomposition and its Konyagin additive
energy bound, and derives exact and upper-bound cardinality formulas for the intersection of the
$n$-th power subset with any subfield of a finite field.

## Main declarations

- `Units.nthPowerSubgroup`, `Units.nthPowerFinset`: the subgroup of $n$-th powers in $R^\times$ and
  its finite subset in $R$, together with membership, boundary (`n = 0`, `n = 1`), multiplicative
  subgroup finset, and concrete `ZMod 5` cardinality lemmas.
- `Units.card_nthPowerFinset_eq_div_gcd`, `Units.card_nthPowerFinset_eq_div`,
  `Units.card_filter_pow_eq_of_mem_nthPowerSubgroup`,
  `Units.card_filter_units_pow_eq_of_mem_nthPowerFinset`,
  `Units.card_filter_pow_eq_of_mem_nthPowerFinset`: cardinality and $n$-th root fiber counts for
  $n$-th powers in a finite field.
- `AddChar.sum_pow_eq_one_add_mul_sum_nthPowerFinset`,
  `AddChar.norm_sum_pow_le_one_add_mul_norm`,
  `AddChar.norm_sum_pow_le_one_add_mul_rpow_card_mul_rpow_addEnergy`: power Gauss sum fiber
  decomposition, triangle-inequality bound, and Konyagin additive energy bound.
- `Subfield.card_sub_one_dvd_card_sub_one`, `Subfield.dvd_gcd_mul_card_sub_one`,
  `Subfield.ncard_inter_nthPowerFinset_eq`, `Subfield.cast_ncard_inter_nthPowerFinset_eq`,
  `Subfield.ncard_inter_nthPowerFinset_le`, `Subfield.card_filter_nthPowerFinset_eq`,
  `Subfield.card_filter_nthPowerFinset_le`: subfield unit-order divisibility, exact divisibility
  guard, decidability-free `Set.ncard` formulas and upper bound, and `Finset.filter`
  specializations for subfield intersections of $n$-th powers.
-/

@[expose] public section

open scoped Finset

namespace Units

section CommMonoid

/-- Given a commutative monoid `R` and a natural number `n`, `Units.nthPowerSubgroup R n` is the
multiplicative subgroup `{u ^ n | u : Rˣ} ≤ Rˣ` of `n`-th powers of units, defined as the range of
`powMonoidHom n`. -/
def nthPowerSubgroup (R : Type*) [CommMonoid R] (n : ℕ) : Subgroup Rˣ :=
  (powMonoidHom n).range

/-- Explicit unfolding of `Units.nthPowerSubgroup R n` as `(powMonoidHom n).range`. -/
lemma nthPowerSubgroup_def (R : Type*) [CommMonoid R] (n : ℕ) :
    nthPowerSubgroup R n = (powMonoidHom n).range :=
  rfl

/-- A unit `u : Rˣ` belongs to `Units.nthPowerSubgroup R n` if and only if `u = v ^ n` for some
`v : Rˣ`. -/
@[simp, grind =]
lemma mem_nthPowerSubgroup_iff {R : Type*} [CommMonoid R] {n : ℕ} {u : Rˣ} :
    u ∈ nthPowerSubgroup R n ↔ ∃ v : Rˣ, v ^ n = u :=
  Iff.rfl

/-- At exponent `0`, `Units.nthPowerSubgroup R 0` is the trivial subgroup `⊥ ≤ Rˣ`. -/
@[simp, grind =]
lemma nthPowerSubgroup_zero (R : Type*) [CommMonoid R] :
    nthPowerSubgroup R 0 = ⊥ := by
  ext u
  simp [nthPowerSubgroup_def, eq_comm]

/-- At exponent `1`, `Units.nthPowerSubgroup R 1` is the full unit subgroup `⊤ ≤ Rˣ`. -/
@[simp, grind =]
lemma nthPowerSubgroup_one (R : Type*) [CommMonoid R] :
    nthPowerSubgroup R 1 = ⊤ := by
  ext u
  simp [nthPowerSubgroup_def]

/-- Every `n`-th power `u ^ n` of a unit `u : Rˣ` belongs to `Units.nthPowerSubgroup R n`. -/
lemma pow_mem_nthPowerSubgroup {R : Type*} [CommMonoid R] (n : ℕ) (u : Rˣ) :
    u ^ n ∈ nthPowerSubgroup R n :=
  ⟨u, rfl⟩

end CommMonoid

section FiniteUnits

/-- Given a commutative monoid `R` with finite unit group `Rˣ` and `n : ℕ`,
`Units.nthPowerFinset R n` is the finite subset of `R` consisting of coercions of `n`-th powers of
units in `Rˣ`, defined as `(nthPowerSubgroup R n).unitsFinset`. -/
noncomputable def nthPowerFinset (R : Type*) [CommMonoid R] [Finite Rˣ] (n : ℕ) : Finset R :=
  (nthPowerSubgroup R n).unitsFinset

/-- Explicit unfolding of `Units.nthPowerFinset R n` as `(nthPowerSubgroup R n).unitsFinset`. -/
lemma nthPowerFinset_def (R : Type*) [CommMonoid R] [Finite Rˣ] (n : ℕ) :
    nthPowerFinset R n = (nthPowerSubgroup R n).unitsFinset :=
  rfl

/-- An element `x : R` belongs to `Units.nthPowerFinset R n` if and only if `x` is the coercion of
`v ^ n` for some unit `v : Rˣ`. -/
@[simp, grind =]
lemma mem_nthPowerFinset_iff {R : Type*} [CommMonoid R] [Finite Rˣ] {n : ℕ} {x : R} :
    x ∈ nthPowerFinset R n ↔ ∃ v : Rˣ, ((v ^ n : Rˣ) : R) = x := by
  rw [nthPowerFinset_def, Subgroup.mem_unitsFinset_iff]
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨v ^ n, pow_mem_nthPowerSubgroup n v, hv⟩⟩
  rintro ⟨u, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, rfl⟩

/-- A coerced unit `(u : R)` belongs to `Units.nthPowerFinset R n` if and only if
`u ∈ Units.nthPowerSubgroup R n`. -/
@[grind =]
lemma coe_mem_nthPowerFinset_iff {R : Type*} [CommMonoid R] [Finite Rˣ] {n : ℕ} (u : Rˣ) :
    (u : R) ∈ nthPowerFinset R n ↔ u ∈ nthPowerSubgroup R n :=
  (nthPowerSubgroup R n).coe_mem_unitsFinset_iff u

/-- At exponent `0`, `Units.nthPowerFinset R 0` is `{1}`. -/
@[simp, grind =]
lemma nthPowerFinset_zero (R : Type*) [CommMonoid R] [Finite Rˣ] :
    nthPowerFinset R 0 = {1} := by
  rw [nthPowerFinset_def, nthPowerSubgroup_zero, Subgroup.unitsFinset_bot]

/-- At exponent `1` in a finite commutative group with zero `R`, `Units.nthPowerFinset R 1` is
`Finset.univ.erase 0`. -/
@[simp, grind =]
lemma nthPowerFinset_one (R : Type*) [CommGroupWithZero R] [Fintype R] [DecidableEq R] :
    nthPowerFinset R 1 = Finset.univ.erase 0 := by
  rw [nthPowerFinset_def, nthPowerSubgroup_one, Subgroup.unitsFinset_top]

/-- The multiplicative identity `1 : R` belongs to `Units.nthPowerFinset R n`. -/
lemma one_mem_nthPowerFinset {R : Type*} [CommMonoid R] [Finite Rˣ] (n : ℕ) :
    (1 : R) ∈ nthPowerFinset R n :=
  (nthPowerSubgroup R n).one_mem_unitsFinset

/-- For every `n : ℕ`, `Units.nthPowerFinset R n` is nonempty. -/
lemma nthPowerFinset_nonempty {R : Type*} [CommMonoid R] [Finite Rˣ] (n : ℕ) :
    (nthPowerFinset R n).Nonempty :=
  (nthPowerSubgroup R n).unitsFinset_nonempty

/-- For every `n : ℕ`, `Units.nthPowerFinset R n` has positive cardinality. -/
lemma card_nthPowerFinset_pos {R : Type*} [CommMonoid R] [Finite Rˣ] (n : ℕ) :
    0 < #(nthPowerFinset R n) :=
  (nthPowerSubgroup R n).card_unitsFinset_pos

/-- In a nontrivial commutative monoid with zero `R` with finite unit group, `0` does not belong to
`Units.nthPowerFinset R n`. -/
lemma zero_notMem_nthPowerFinset {R : Type*} [CommMonoidWithZero R] [Nontrivial R] [Finite Rˣ]
    (n : ℕ) :
    (0 : R) ∉ nthPowerFinset R n :=
  (nthPowerSubgroup R n).zero_notMem_unitsFinset

/-- In a nontrivial commutative monoid with zero `R` with finite unit group and decidable equality,
`Units.nthPowerFinset R n` is a multiplicative subgroup finset. -/
lemma isMulSubgroupFinset_nthPowerFinset {R : Type*} [CommMonoidWithZero R] [Nontrivial R]
    [Finite Rˣ] [DecidableEq R] (n : ℕ) :
    (nthPowerFinset R n).IsMulSubgroupFinset :=
  (nthPowerSubgroup R n).isMulSubgroupFinset_unitsFinset

/-- In a commutative group with zero `R` with finite unit group, `x ^ n ∈ Units.nthPowerFinset R n`
for every nonzero `x : R`. -/
lemma pow_mem_nthPowerFinset {R : Type*} [CommGroupWithZero R] [Finite Rˣ] (n : ℕ)
    {x : R} (hx : x ≠ 0) :
    x ^ n ∈ nthPowerFinset R n :=
  mem_nthPowerFinset_iff.mpr ⟨Units.mk0 x hx, Units.val_pow_eq_pow_val (Units.mk0 x hx) n⟩

end FiniteUnits

section FiniteField

open Finset

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F`, the cardinality of `Units.nthPowerFinset F n` equals
`(Fintype.card F - 1) / Nat.gcd (Fintype.card F - 1) n`. -/
lemma card_nthPowerFinset_eq_div_gcd (n : ℕ) :
    #(nthPowerFinset F n) = (Fintype.card F - 1) / Nat.gcd (Fintype.card F - 1) n := by
  classical
  rw [nthPowerFinset_def, Subgroup.card_unitsFinset, nthPowerSubgroup_def,
    IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Over a finite field `F`, if `n` divides `Fintype.card F - 1`, then `Units.nthPowerFinset F n`
has cardinality `(Fintype.card F - 1) / n`. -/
lemma card_nthPowerFinset_eq_div {n : ℕ} (hdvd : n ∣ Fintype.card F - 1) :
    #(nthPowerFinset F n) = (Fintype.card F - 1) / n := by
  rw [card_nthPowerFinset_eq_div_gcd, Nat.gcd_eq_right hdvd]

/-- Over a finite field `F` with decidable equality, if `n` divides `Fintype.card F - 1`, then
every unit `u ∈ Units.nthPowerSubgroup F n` has exactly `n` roots `x : Fˣ` satisfying
`x ^ n = u`. -/
lemma card_filter_pow_eq_of_mem_nthPowerSubgroup [DecidableEq F] {n : ℕ}
    (hdvd : n ∣ Fintype.card F - 1) {u : Fˣ} (hu : u ∈ nthPowerSubgroup F n) :
    #{x ∈ (univ : Finset Fˣ) | x ^ n = u} = n := by
  obtain ⟨v, rfl⟩ := mem_nthPowerSubgroup_iff.mp hu
  have hbij : #{x ∈ (univ : Finset Fˣ) | x ^ n = v ^ n} =
      #{z ∈ (univ : Finset Fˣ) | z ∈ (powMonoidHom n : Fˣ →* Fˣ).ker} := by
    refine card_bij (fun x _ ↦ x * v⁻¹) (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ mul_right_cancel heq)
      (fun z hz ↦ ?_)
    · rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, hx.2, inv_pow, mul_inv_cancel]
    · rw [mem_filter] at hz
      have hzk : z ^ n = 1 := by simpa [MonoidHom.mem_ker, powMonoidHom_apply] using hz.2
      refine ⟨z * v, mem_filter.mpr ⟨mem_univ _, ?_⟩, _root_.mul_inv_cancel_right z v⟩
      rw [mul_pow, hzk, one_mul]
  rw [hbij]
  have hker := IsCyclic.card_powMonoidHom_ker (G := Fˣ) n
  rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, Nat.gcd_eq_right hdvd] at hker
  have hcard : #{z ∈ (univ : Finset Fˣ) | z ∈ (powMonoidHom n : Fˣ →* Fˣ).ker} =
      #((powMonoidHom n : Fˣ →* Fˣ).ker.unitsFinset) := by
    refine card_bij (fun z _ ↦ (z : F)) (fun z hz ↦ ?_)
      (fun _ _ _ _ heq ↦ Units.ext heq) (fun x hx ↦ ?_)
    · exact ((powMonoidHom n : Fˣ →* Fˣ).ker.coe_mem_unitsFinset_iff z).mpr (mem_filter.mp hz).2
    · obtain ⟨z, hz, rfl⟩ := ((powMonoidHom n : Fˣ →* Fˣ).ker.mem_unitsFinset_iff).mp hx
      exact ⟨z, mem_filter.mpr ⟨mem_univ z, hz⟩, rfl⟩
  rw [hcard, Subgroup.card_unitsFinset, hker]

/-- Over a finite field `F` with decidable equality, if `n` divides `Fintype.card F - 1`, then
every element `g ∈ Units.nthPowerFinset F n` has exactly `n` unit roots `x : Fˣ` satisfying
`((x ^ n : Fˣ) : F) = g`. -/
lemma card_filter_units_pow_eq_of_mem_nthPowerFinset [DecidableEq F] {n : ℕ}
    (hdvd : n ∣ Fintype.card F - 1) {g : F} (hg : g ∈ nthPowerFinset F n) :
    #{x ∈ (univ : Finset Fˣ) | ((x ^ n : Fˣ) : F) = g} = n := by
  rw [nthPowerFinset_def] at hg
  obtain ⟨u, hu, rfl⟩ := (Subgroup.mem_unitsFinset_iff _).mp hg
  rw [filter_congr fun _ _ ↦ Units.ext_iff.symm]
  exact card_filter_pow_eq_of_mem_nthPowerSubgroup hdvd hu

/-- Over a finite field `F` with decidable equality, if `0 < n` and `n` divides
`Fintype.card F - 1`, then every element `g ∈ Units.nthPowerFinset F n` has exactly `n` solutions
`x : F` to `x ^ n = g`. -/
lemma card_filter_pow_eq_of_mem_nthPowerFinset [DecidableEq F] {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Fintype.card F - 1) {g : F} (hg : g ∈ nthPowerFinset F n) :
    #{x ∈ (univ : Finset F) | x ^ n = g} = n := by
  have hg0 : g ≠ 0 := fun h ↦ zero_notMem_nthPowerFinset n (h ▸ hg)
  have hbij : #{x ∈ (univ : Finset F) | x ^ n = g} =
      #{x ∈ (univ : Finset Fˣ) | ((x ^ n : Fˣ) : F) = g} := by
    refine card_bij (fun x hx ↦ Units.mk0 x ?_) (fun x hx ↦ ?_)
      (fun _ _ _ _ heq ↦ congrArg Units.val heq) (fun u hu ↦ ?_)
    · rintro rfl
      exact hg0 ((mem_filter.mp hx).2.symm.trans (zero_pow hn.ne'))
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, by simpa [Units.val_pow_eq_pow_val] using hx.2⟩
    · rw [mem_filter] at hu
      refine ⟨(u : F), mem_filter.mpr ⟨mem_univ _, ?_⟩, Units.ext rfl⟩
      simpa [Units.val_pow_eq_pow_val] using hu.2
  rw [hbij]
  exact card_filter_units_pow_eq_of_mem_nthPowerFinset hdvd hg

end FiniteField

/-- Concrete nontrivial witness over `ZMod 5`: the finset of nonzero squares
`Units.nthPowerFinset (ZMod 5) 2 = {1, 4}` has cardinality `2`. -/
lemma card_nthPowerFinset_zmod_five_two : #(nthPowerFinset (ZMod 5) 2) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [card_nthPowerFinset_eq_div (by decide)]
  decide

end Units

namespace AddChar

open Finset

variable {F : Type*} [Field F] [Fintype F]

/-- Power Gauss sum decomposition over a finite field `F`: for any additive character
`ψ : AddChar F ℂ` and any positive divisor `n` of `Fintype.card F - 1`,
`∑ x : F, ψ (x ^ n) = 1 + (n : ℂ) * ∑ g ∈ Units.nthPowerFinset F n, ψ g`. -/
theorem sum_pow_eq_one_add_mul_sum_nthPowerFinset (ψ : AddChar F ℂ) {n : ℕ}
    (hn : 0 < n) (hdvd : n ∣ Fintype.card F - 1) :
    ∑ x : F, ψ (x ^ n) = 1 + (n : ℂ) * ∑ g ∈ Units.nthPowerFinset F n, ψ g := by
  classical
  rw [← insert_erase (mem_univ (0 : F)), sum_insert (notMem_erase 0 _), zero_pow hn.ne',
    map_zero_eq_one]
  congr 1
  have hmaps : ∀ x ∈ univ.erase (0 : F), x ^ n ∈ Units.nthPowerFinset F n :=
    fun x hx ↦ Units.pow_mem_nthPowerFinset n (mem_erase.mp hx).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ Units.nthPowerFinset F n,
      ∑ x ∈ {x ∈ univ.erase (0 : F) | x ^ n = g}, ψ (x ^ n) = (n : ℂ) * ψ g := by
    intro g hg
    have hg0 : g ≠ 0 := fun h ↦ Units.zero_notMem_nthPowerFinset n (h ▸ hg)
    have hcongr : ∀ x ∈ {x ∈ univ.erase (0 : F) | x ^ n = g},
        ψ (x ^ n) = ψ g := fun x hx ↦ by rw [(mem_filter.mp hx).2]
    have hcard : #{x ∈ univ.erase (0 : F) | x ^ n = g} = #{x ∈ (univ : Finset F) | x ^ n = g} := by
      congr 1
      ext x
      rw [mem_filter, mem_filter, mem_erase]
      refine ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨⟨?_, h.1⟩, h.2⟩⟩
      rintro rfl
      exact hg0 (h.2.symm.trans (zero_pow hn.ne'))
    rw [sum_congr rfl hcongr, sum_const, hcard,
      Units.card_filter_pow_eq_of_mem_nthPowerFinset hn hdvd hg, nsmul_eq_mul]
  rw [sum_congr rfl hfib, ← mul_sum]

/-- Triangle-inequality bound for a power Gauss sum over a finite field `F`: for any additive
character `ψ : AddChar F ℂ` and any positive divisor `n` of `Fintype.card F - 1`,
`‖∑ x : F, ψ (x ^ n)‖ ≤ 1 + (n : ℝ) * ‖∑ g ∈ Units.nthPowerFinset F n, ψ g‖`. -/
theorem norm_sum_pow_le_one_add_mul_norm (ψ : AddChar F ℂ) {n : ℕ}
    (hn : 0 < n) (hdvd : n ∣ Fintype.card F - 1) :
    ‖∑ x : F, ψ (x ^ n)‖ ≤ 1 + (n : ℝ) * ‖∑ g ∈ Units.nthPowerFinset F n, ψ g‖ := by
  rw [ψ.sum_pow_eq_one_add_mul_sum_nthPowerFinset hn hdvd]
  calc ‖(1 : ℂ) + (n : ℂ) * ∑ g ∈ Units.nthPowerFinset F n, ψ g‖
      ≤ ‖(1 : ℂ)‖ + ‖(n : ℂ) * ∑ g ∈ Units.nthPowerFinset F n, ψ g‖ := norm_add_le _ _
    _ = 1 + (n : ℝ) * ‖∑ g ∈ Units.nthPowerFinset F n, ψ g‖ := by
      rw [norm_one, norm_mul, Complex.norm_natCast]

/-- Konyagin additive energy bound for a power Gauss sum over a finite field `F` with decidable
equality: for any nontrivial additive character `ψ : AddChar F ℂ` (`ψ ≠ 1`) and any positive
divisor `n` of `Fintype.card F - 1`, writing `G_n = Units.nthPowerFinset F n`,
`‖∑ x : F, ψ (x ^ n)‖ ≤ 1 + n * |F| ^ (1 / 8) * E⁺(G_n, G_n) ^ (1 / 4)`. -/
theorem norm_sum_pow_le_one_add_mul_rpow_card_mul_rpow_addEnergy [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {n : ℕ} (hn : 0 < n) (hdvd : n ∣ Fintype.card F - 1) :
    ‖∑ x : F, ψ (x ^ n)‖ ≤
      1 + (n : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) *
        ((Units.nthPowerFinset F n).addEnergy (Units.nthPowerFinset F n) : ℝ) ^
          ((1 : ℝ) / 4) := by
  calc ‖∑ x : F, ψ (x ^ n)‖
      ≤ 1 + (n : ℝ) * ‖∑ g ∈ Units.nthPowerFinset F n, ψ g‖ :=
        ψ.norm_sum_pow_le_one_add_mul_norm hn hdvd
    _ ≤ 1 + (n : ℝ) * ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) *
          ((Units.nthPowerFinset F n).addEnergy (Units.nthPowerFinset F n) : ℝ) ^
            ((1 : ℝ) / 4)) := by
        gcongr
        exact norm_sum_le_rpow_card_mul_rpow_addEnergy
          (Units.isMulSubgroupFinset_nthPowerFinset n) hψ
    _ = 1 + (n : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) *
          ((Units.nthPowerFinset F n).addEnergy (Units.nthPowerFinset F n) : ℝ) ^
            ((1 : ℝ) / 4) := by
        ring

end AddChar

namespace Subfield

variable {F : Type*} [Field F] [Fintype F]

/-- For any subfield `K` of a finite field `F`, `Nat.card K - 1` divides `Fintype.card F - 1`. -/
lemma card_sub_one_dvd_card_sub_one (K : Subfield F) :
    Nat.card K - 1 ∣ Fintype.card F - 1 := by
  classical
  let φ : Kˣ →* Fˣ := Units.map K.subtype.toMonoidHom
  have hφ_inj : Function.Injective φ := Units.map_injective K.subtype_injective
  have hcard_range : Nat.card φ.range = Nat.card Kˣ :=
    Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
  have hdvd : Nat.card φ.range ∣ Nat.card Fˣ := Subgroup.card_subgroup_dvd_card φ.range
  rw [hcard_range, Nat.card_units, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at hdvd
  exact hdvd

/-- Exact divisibility guard for the subfield intersection cardinality formula: for any subfield
`K` of a finite field `F` and any divisor `n` of `Fintype.card F - 1`, `n` divides
`Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) * (Nat.card K - 1)`. -/
theorem dvd_gcd_mul_card_sub_one (K : Subfield F) {n : ℕ}
    (hdvd : n ∣ Fintype.card F - 1) :
    n ∣ Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) * (Nat.card K - 1) := by
  rw [← Nat.gcd_mul_right, Nat.div_mul_cancel K.card_sub_one_dvd_card_sub_one]
  exact Nat.dvd_gcd (dvd_mul_right n _) hdvd

/-- Exact `Set.ncard` formula for the intersection of `Units.nthPowerFinset F n` with a subfield
`K` of a finite field `F`: when `0 < n` and `n` divides `Fintype.card F - 1`,
`Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K) =
Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) * (Nat.card K - 1) / n`. -/
theorem ncard_inter_nthPowerFinset_eq (K : Subfield F) {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Fintype.card F - 1) :
    Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K) =
      Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) * (Nat.card K - 1) / n := by
  classical
  let φ : Kˣ →* Fˣ := Units.map K.subtype.toMonoidHom
  have hφ_inj : Function.Injective φ := Units.map_injective K.subtype_injective
  set H : Subgroup Fˣ := φ.range
  set q : ℕ := Nat.card K - 1
  have hH_card : Nat.card H = q := by
    have hc : Nat.card H = Nat.card Kˣ := Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
    rw [hc, Nat.card_units]
  have hF_units : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hG_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hq_dvd : q ∣ Fintype.card F - 1 := K.card_sub_one_dvd_card_sub_one
  have hq_dvd_G : q ∣ Nat.card Fˣ := hF_units ▸ hq_dvd
  have hn_dvd_G : n ∣ Nat.card Fˣ := hF_units ▸ hdvd
  set P : Subgroup Fˣ := Units.nthPowerSubgroup F n
  have hset : ((Units.nthPowerFinset F n : Set F) ∩ K) = ((P ⊓ H).unitsFinset : Set F) := by
    ext g
    rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe, SetLike.mem_coe,
      Units.nthPowerFinset_def, Subgroup.mem_unitsFinset_iff, Subgroup.mem_unitsFinset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, huP, rfl⟩, huK⟩
      have hu0 : (u : F) ≠ 0 := Units.ne_zero u
      have hk0 : (⟨(u : F), huK⟩ : K) ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
      let uk : Kˣ := Units.mk0 ⟨(u : F), huK⟩ hk0
      have hφuk : φ uk = u := by
        ext
        rfl
      exact ⟨u, ⟨huP, ⟨uk, hφuk⟩⟩, rfl⟩
    · rintro ⟨u, ⟨huP, ⟨uk, rfl⟩⟩, rfl⟩
      exact ⟨⟨φ uk, huP, rfl⟩, (uk : K).property⟩
  rw [hset, Set.ncard_coe_finset, Subgroup.card_unitsFinset]
  have hP_card : Nat.card P = Nat.card Fˣ / n := by
    rw [show P = (powMonoidHom n : Fˣ →* Fˣ).range from rfl,
      IsCyclic.card_powMonoidHom_range, Nat.gcd_eq_right hn_dvd_G]
  set d := Nat.gcd (Nat.card P) q
  have hd_P : d ∣ Nat.card P := Nat.gcd_dvd_left _ _
  have hd_q : d ∣ q := Nat.gcd_dvd_right _ _
  have hd_G : d ∣ Nat.card Fˣ := dvd_trans hd_q hq_dvd_G
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  let D : Subgroup Fˣ := Subgroup.zpowers (g₀ ^ (Nat.card Fˣ / d))
  have hD_card : Nat.card D = d := by
    rw [Nat.card_zpowers, orderOf_pow, hg₀, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd_G),
      Nat.div_div_self hd_G hG_pos.ne']
  have hD_le : D ≤ P ⊓ H :=
    le_inf (IsCyclic.subgroup_le_iff_card_dvd.mpr (hD_card ▸ hd_P))
      (IsCyclic.subgroup_le_iff_card_dvd.mpr (hD_card ▸ hH_card ▸ hd_q))
  have hinf_dvd : Nat.card ↥(P ⊓ H) ∣ d :=
    Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left)
      (hH_card ▸ Subgroup.card_dvd_of_le inf_le_right)
  have hinf_card : Nat.card ↥(P ⊓ H) = d :=
    Nat.dvd_antisymm hinf_dvd (hD_card ▸ Subgroup.card_dvd_of_le hD_le)
  rw [hinf_card]
  set m := (Fintype.card F - 1) / q
  have hm_mul : m * q = Nat.card Fˣ := by
    rw [hF_units]
    exact Nat.div_mul_cancel hq_dvd
  have hd_mul : d * n = Nat.gcd n m * q := by
    calc d * n = Nat.gcd (Nat.card P * n) (q * n) := (Nat.gcd_mul_right (Nat.card P) n q).symm
      _ = Nat.gcd (Nat.card Fˣ) (n * q) := by
        rw [hP_card, Nat.div_mul_cancel hn_dvd_G, mul_comm q n]
      _ = Nat.gcd (m * q) (n * q) := by rw [hm_mul]
      _ = Nat.gcd m n * q := Nat.gcd_mul_right m q n
      _ = Nat.gcd n m * q := by rw [Nat.gcd_comm]
  exact Nat.eq_div_of_mul_eq_left hn.ne' hd_mul

/-- Real-valued exact quotient formula for `Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K)`
over a finite field `F` and subfield `K` when `0 < n` and `n` divides `Fintype.card F - 1`. -/
theorem cast_ncard_inter_nthPowerFinset_eq (K : Subfield F) {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Fintype.card F - 1) :
    (Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K) : ℝ) =
      (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
        ((Nat.card K : ℝ) - 1) / (n : ℝ) := by
  have hK_gt : 1 < Nat.card K := Finite.one_lt_card
  rw [K.ncard_inter_nthPowerFinset_eq hn hdvd,
    Nat.cast_div (K.dvd_gcd_mul_card_sub_one hdvd) (Nat.cast_ne_zero.mpr hn.ne'),
    Nat.cast_mul, Nat.cast_sub hK_gt.le, Nat.cast_one]

/-- Real-valued upper bound for `Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K)` over a finite
field `F` and subfield `K` when `0 < n` and `n` divides `Fintype.card F - 1`. -/
theorem ncard_inter_nthPowerFinset_le (K : Subfield F) {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Fintype.card F - 1) :
    (Set.ncard ((Units.nthPowerFinset F n : Set F) ∩ K) : ℝ) ≤
      (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
        ((Nat.card K : ℝ) / (Fintype.card F : ℝ)) * (#(Units.nthPowerFinset F n) : ℝ) := by
  rw [K.cast_ncard_inter_nthPowerFinset_eq hn hdvd, Units.card_nthPowerFinset_eq_div hdvd,
    Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hn.ne')]
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hF_pos : (0 : ℝ) < Fintype.card F := by positivity
  have hK_le_F : (Nat.card K : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := F) ▸
      Nat.card_le_card_of_injective K.subtype K.subtype_injective)
  rw [Nat.cast_sub hF_gt.le, Nat.cast_one]
  have hratio : (Nat.card K : ℝ) - 1 ≤
      ((Nat.card K : ℝ) / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hF_pos]
    nlinarith
  calc (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
          ((Nat.card K : ℝ) - 1) / (n : ℝ)
      ≤ (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
          (((Nat.card K : ℝ) / (Fintype.card F : ℝ)) * ((Fintype.card F : ℝ) - 1)) /
          (n : ℝ) := by gcongr
    _ = (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
          ((Nat.card K : ℝ) / (Fintype.card F : ℝ)) *
          (((Fintype.card F : ℝ) - 1) / (n : ℝ)) := by ring

private lemma card_filter_nthPowerFinset_eq_ncard {E : Type*} [Field E] [Finite E]
    (K : Subfield E) [DecidablePred (· ∈ K)] (n : ℕ) :
    #{g ∈ Units.nthPowerFinset E n | g ∈ K} =
      Set.ncard ((Units.nthPowerFinset E n : Set E) ∩ K) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext g
  simp

/-- Exact `Finset.filter` cardinality formula for `{g ∈ Units.nthPowerFinset F n | g ∈ K}` over a
finite field `F` and subfield `K` when `0 < n` and `n` divides `Fintype.card F - 1`. -/
theorem card_filter_nthPowerFinset_eq (K : Subfield F) [DecidablePred (· ∈ K)] {n : ℕ}
    (hn : 0 < n) (hdvd : n ∣ Fintype.card F - 1) :
    #{g ∈ Units.nthPowerFinset F n | g ∈ K} =
      Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) * (Nat.card K - 1) / n := by
  rw [K.card_filter_nthPowerFinset_eq_ncard, K.ncard_inter_nthPowerFinset_eq hn hdvd]

/-- Real-valued `Finset.filter` upper bound for `{g ∈ Units.nthPowerFinset F n | g ∈ K}` over a
finite field `F` and subfield `K` when `0 < n` and `n` divides `Fintype.card F - 1`. -/
theorem card_filter_nthPowerFinset_le (K : Subfield F) [DecidablePred (· ∈ K)] {n : ℕ}
    (hn : 0 < n) (hdvd : n ∣ Fintype.card F - 1) :
    (#{g ∈ Units.nthPowerFinset F n | g ∈ K} : ℝ) ≤
      (Nat.gcd n ((Fintype.card F - 1) / (Nat.card K - 1)) : ℝ) *
        ((Nat.card K : ℝ) / (Fintype.card F : ℝ)) * (#(Units.nthPowerFinset F n) : ℝ) := by
  rw [K.card_filter_nthPowerFinset_eq_ncard]
  exact K.ncard_inter_nthPowerFinset_le hn hdvd

end Subfield
