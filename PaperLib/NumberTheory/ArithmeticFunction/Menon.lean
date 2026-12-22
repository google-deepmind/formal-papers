module

public import PaperLib.GroupTheory.GroupAction.WeightedBurnside
public import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.ZMod.Units

/-!
# Menon's Identity via Burnside's Lemma

This module proves classical **Menon's identity**
$$\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} \gcd(a - 1, n) = \varphi(n)\,\tau(n)$$
for every positive integer $n$, via Burnside's orbit-counting lemma applied to the multiplication
action of the unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ on $\mathbb{Z}/n\mathbb{Z}$.

The proof proceeds in three transparent steps:
1. **Orbit classification (`ZMod.orbitRel_units_iff_gcd_eq`, `ZMod.orbitQuotientEquivDivisors`)**:
   Two residue classes $x, y \in \mathbb{Z}/n\mathbb{Z}$ lie in the same
   $(\mathbb{Z}/n\mathbb{Z})^\times$-orbit if and only if $\gcd(\mathrm{val}(x), n) =
   \gcd(\mathrm{val}(y), n)$. Consequently, the orbit space
   `MulAction.orbitRel.Quotient (ZMod n)ˣ (ZMod n)` is canonically equivalent to `n.divisors`, so
   the number of orbits equals $\tau(n) = \#n.\mathrm{divisors}$.
2. **Fixed-point counts (`ZMod.natCard_fixedBy_units`)**:
   For $a \in (\mathbb{Z}/n\mathbb{Z})^\times$, the fixed-point equation $a \cdot x = x$ in
   $\mathbb{Z}/n\mathbb{Z}$ is equivalent to $(a - 1)x = 0$, whose solution count is
   $\gcd(\mathrm{val}(a - 1), n)$ by `ZMod.natCard_mul_eq`.
3. **Burnside counting (`Nat.sum_gcd_zmod_unit_sub_one` and variants)**:
   Applying `MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy` yields Menon's
   identity in $(\mathbb{Z}/n\mathbb{Z})^\times$ form, canonical representative form
   $\gcd(\mathrm{val}(a) - 1, n)$, standard interval form over $\{a \in [1, n] : \gcd(a, n) = 1\}$,
   and `ArithmeticFunction.sigma 0 n` form. Concrete witnesses verify the identity at $n = 1$ and
   on the nontrivial rings $\mathbb{Z}/6\mathbb{Z}$ and $\mathbb{Z}/12\mathbb{Z}$, and show that the
   positivity hypothesis $0 < n$ cannot be dropped at $n = 0$.

## Main declarations

- `ZMod.val_unit_sub_one`: for `[NeZero n]` and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$,
  `((a : ZMod n) - 1).val = (a : ZMod n).val - 1`.
- `Nat.gcd_zmod_unit_sub_one_eq`: for `[NeZero n]` and $a \in (\mathbb{Z}/n\mathbb{Z})^\times$,
  `Nat.gcd ((a : ZMod n) - 1).val n = Nat.gcd ((a : ZMod n).val - 1) n`.
- `ZMod.orbitRel_units_iff_gcd_eq`: orbit equivalence on $\mathbb{Z}/n\mathbb{Z}$ under
  $(\mathbb{Z}/n\mathbb{Z})^\times$ characterized by equality of $\gcd(\mathrm{val}(x), n)$.
- `ZMod.orbitQuotientEquivDivisors`, `ZMod.orbitQuotientEquivDivisors_apply`,
  `ZMod.orbitQuotientEquivDivisors_symm_apply`,
  `ZMod.natCard_orbitRel_quotient_units_eq_card_divisors`: canonical bijection between
  $(\mathbb{Z}/n\mathbb{Z})^\times$-orbits on $\mathbb{Z}/n\mathbb{Z}$ and `n.divisors`.
- `ZMod.natCard_fixedBy_units`: fixed-point cardinality
  `Nat.card (MulAction.fixedBy (ZMod n) a) = Nat.gcd ((a : ZMod n) - 1).val n`.
- `Nat.sum_gcd_zmod_unit_sub_one`, `Nat.sum_gcd_zmod_unit_val_sub_one`,
  `Nat.sum_Icc_coprime_gcd_sub_one`,
  `ArithmeticFunction.sum_gcd_zmod_unit_sub_one_eq_totient_mul_sigma_zero`: four equivalent
  formulations of classical Menon's identity for $0 < n$.
- `Nat.sum_gcd_zmod_unit_sub_one_one`, `Nat.sum_gcd_zmod_unit_sub_one_six`,
  `Nat.sum_gcd_zmod_unit_sub_one_twelve`, `Nat.sum_gcd_zmod_unit_sub_one_zero_ne`: concrete
  witnesses at $n = 1, 6, 12$ and boundary counterexample at $n = 0$.

## References

* Marius Tărnăuceanu, *A new Menon-type identity derived from group actions*, arXiv:2105.12241
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Unit Shifts, Orbits, and Fixed Points in `ZMod n` -/

namespace ZMod

section UnitShiftVal

/-- For `[NeZero n]` and any unit `a : (ZMod n)ˣ`, the canonical representative of `a - 1` equals
`(a : ZMod n).val - 1` (with `0 - 1 = 0` at `n = 1` and exact subtraction `1 ≤ (a : ZMod n).val`
for `1 < n`). -/
theorem val_unit_sub_one {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    ((a : ZMod n) - 1).val = (a : ZMod n).val - 1 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have ha : (a : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [ha]
  · let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn1
    have ha_ne : (a : ZMod n) ≠ 0 := a.isUnit.ne_zero
    have hval_pos : 1 ≤ (a : ZMod n).val := ZMod.val_pos.mpr ha_ne
    have hlt : (a : ZMod n).val - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
    have hcast : ((a : ZMod n).val - 1 : ℕ) + 1 = (a : ZMod n).val :=
      Nat.sub_add_cancel hval_pos
    have hmod : (((a : ZMod n).val - 1 : ℕ) : ZMod n) = (a : ZMod n) - 1 := by
      refine eq_sub_of_add_eq ?_
      rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, hcast, ZMod.natCast_zmod_val]
    rw [← hmod, ZMod.val_natCast_of_lt hlt]

end UnitShiftVal

section OrbitClassification

private lemma gcd_val_natCast_of_dvd {n d : ℕ} (hd : d ∣ n) :
    Nat.gcd (d : ZMod n).val n = d := by
  rw [ZMod.val_natCast, (Nat.mod_modEq d n).gcd_eq, Nat.gcd_eq_left hd]

private lemma gcd_unit_mul_val {n : ℕ} (hn : 0 < n) (u : (ZMod n)ˣ) (y : ZMod n) :
    Nat.gcd ((u : ZMod n) * y).val n = Nat.gcd y.val n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.val_mul, (Nat.mod_modEq _ n).gcd_eq]
  exact (ZMod.val_coe_unit_coprime u).gcd_mul_left_cancel y.val

/-- Orbit equivalence criterion for the multiplication action of `(ZMod n)ˣ` on `ZMod n`
(`0 < n`): two residue classes `x, y : ZMod n` lie in the same orbit if and only if
`Nat.gcd x.val n = Nat.gcd y.val n`. -/
theorem orbitRel_units_iff_gcd_eq {n : ℕ} (hn : 0 < n) (x y : ZMod n) :
    MulAction.orbitRel (ZMod n)ˣ (ZMod n) x y ↔ Nat.gcd x.val n = Nat.gcd y.val n := by
  constructor
  · intro h
    rcases MulAction.orbitRel_apply.mp h with ⟨u, rfl⟩
    exact gcd_unit_mul_val hn u y
  · intro hgcd
    obtain ⟨d₁, hd₁, u₁, hu₁, rfl⟩ := ZMod.eq_unit_mul_divisor x
    obtain ⟨d₂, hd₂, u₂, hu₂, rfl⟩ := ZMod.eq_unit_mul_divisor y
    rcases hu₁ with ⟨v₁, rfl⟩
    rcases hu₂ with ⟨v₂, rfl⟩
    have hx : Nat.gcd ((v₁ : ZMod n) * (d₁ : ZMod n)).val n = d₁ := by
      rw [gcd_unit_mul_val hn v₁, gcd_val_natCast_of_dvd hd₁]
    have hy : Nat.gcd ((v₂ : ZMod n) * (d₂ : ZMod n)).val n = d₂ := by
      rw [gcd_unit_mul_val hn v₂, gcd_val_natCast_of_dvd hd₂]
    have hd_eq : d₁ = d₂ := hx.symm.trans (hgcd.trans hy)
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨v₁ * v₂⁻¹, ?_⟩
    change ((v₁ * v₂⁻¹ : (ZMod n)ˣ) : ZMod n) * ((v₂ : ZMod n) * (d₂ : ZMod n)) =
      (v₁ : ZMod n) * (d₁ : ZMod n)
    rw [Units.val_mul, mul_assoc, ← mul_assoc ((v₂⁻¹ : (ZMod n)ˣ) : ZMod n),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hd_eq]

/-- Canonical bijection between the `(ZMod n)ˣ`-orbits of `ZMod n` (`0 < n`) and the positive
divisors `n.divisors`, sending `⟦x⟧` to `Nat.gcd x.val n` and `d ∈ n.divisors` to `⟦(d : ZMod n)⟧`.
-/
def orbitQuotientEquivDivisors (n : ℕ) (hn : 0 < n) :
    MulAction.orbitRel.Quotient (ZMod n)ˣ (ZMod n) ≃ n.divisors where
  toFun := Quotient.lift
    (fun x : ZMod n ↦
      ⟨Nat.gcd x.val n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x.val n, hn.ne'⟩⟩)
    fun _ _ h ↦ Subtype.ext ((orbitRel_units_iff_gcd_eq hn _ _).mp h)
  invFun d := ⟦((d : ℕ) : ZMod n)⟧
  left_inv q := by
    refine Quotient.inductionOn q fun x ↦ Quotient.sound ?_
    change MulAction.orbitRel (ZMod n)ˣ (ZMod n) _ x
    rw [orbitRel_units_iff_gcd_eq hn]
    exact gcd_val_natCast_of_dvd (Nat.gcd_dvd_right x.val n)
  right_inv d := by
    ext1
    exact gcd_val_natCast_of_dvd (Nat.dvd_of_mem_divisors d.property)

/-- Evaluating `ZMod.orbitQuotientEquivDivisors` on the orbit `⟦x⟧` returns `Nat.gcd x.val n` in
`n.divisors`. -/
@[simp, grind =]
theorem orbitQuotientEquivDivisors_apply (n : ℕ) (hn : 0 < n) (x : ZMod n) :
    orbitQuotientEquivDivisors n hn ⟦x⟧ =
      ⟨Nat.gcd x.val n, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x.val n, hn.ne'⟩⟩ :=
  rfl

/-- Evaluating `(ZMod.orbitQuotientEquivDivisors n hn).symm` on `d : n.divisors` returns the
orbit `⟦((d : ℕ) : ZMod n)⟧`. -/
@[simp, grind =]
theorem orbitQuotientEquivDivisors_symm_apply (n : ℕ) (hn : 0 < n) (d : n.divisors) :
    (orbitQuotientEquivDivisors n hn).symm d = ⟦((d : ℕ) : ZMod n)⟧ :=
  rfl

/-- For `0 < n`, the number of `(ZMod n)ˣ`-orbits on `ZMod n` equals `n.divisors.card`. -/
theorem natCard_orbitRel_quotient_units_eq_card_divisors {n : ℕ} (hn : 0 < n) :
    Nat.card (MulAction.orbitRel.Quotient (ZMod n)ˣ (ZMod n)) = n.divisors.card := by
  rw [Nat.card_congr (orbitQuotientEquivDivisors n hn), Nat.card_eq_fintype_card, Fintype.card_coe]

end OrbitClassification

section FixedPoints

/-- For `0 < n` and `a : (ZMod n)ˣ`, the fixed-point set of `a` acting on `ZMod n` by
multiplication has cardinality `Nat.gcd ((a : ZMod n) - 1).val n`. -/
theorem natCard_fixedBy_units {n : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) :
    Nat.card (MulAction.fixedBy (ZMod n) a) = Nat.gcd ((a : ZMod n) - 1).val n := by
  have hiff : ∀ x : ZMod n, a • x = x ↔ ((a : ZMod n) - 1) * x = 0 := fun x ↦ by
    change (a : ZMod n) * x = x ↔ ((a : ZMod n) - 1) * x = 0
    rw [sub_mul, one_mul, sub_eq_zero]
  have e : ↥(MulAction.fixedBy (ZMod n) a) ≃ {x : ZMod n // ((a : ZMod n) - 1) * x = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (hiff x).mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hiff x).mpr hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, ZMod.natCard_mul_eq hn ((a : ZMod n) - 1) 0]
  simp

end FixedPoints

end ZMod

/-! ### 2. Menon's Identity -/

namespace Nat

section MenonIdentity

/-- Modular GCD invariance under unit subtraction: for `[NeZero n]` and `a : (ZMod n)ˣ`,
`Nat.gcd ((a : ZMod n) - 1).val n = Nat.gcd ((a : ZMod n).val - 1) n`. -/
theorem gcd_zmod_unit_sub_one_eq {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    Nat.gcd ((a : ZMod n) - 1).val n = Nat.gcd ((a : ZMod n).val - 1) n := by
  rw [ZMod.val_unit_sub_one]

/-- **Menon's identity (`(ZMod n)ˣ` form)**: for every positive modulus `n` (`[NeZero n]`),
`∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * n.divisors.card`. -/
theorem sum_gcd_zmod_unit_sub_one {n : ℕ} [NeZero n] :
    ∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * n.divisors.card := by
  have hn : 0 < n := NeZero.pos n
  have hburn :=
    MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
      (G := (ZMod n)ˣ) (X := ZMod n)
  rw [ZMod.natCard_orbitRel_quotient_units_eq_card_divisors hn, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, finsum_eq_sum_of_fintype] at hburn
  rw [mul_comm, hburn]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (ZMod.natCard_fixedBy_units hn a).symm

/-- **Menon's identity (canonical-representative form)**: for every positive modulus `n`
(`[NeZero n]`),
`∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n).val - 1) n = n.totient * n.divisors.card`. -/
theorem sum_gcd_zmod_unit_val_sub_one {n : ℕ} [NeZero n] :
    ∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n).val - 1) n = n.totient * n.divisors.card := by
  rw [← sum_gcd_zmod_unit_sub_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (gcd_zmod_unit_sub_one_eq a).symm

/-- **Menon's identity (`Finset.Icc` coprime interval form)**: for every positive integer `n`,
`∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), Nat.gcd (a - 1) n = n.totient * n.divisors.card`.
-/
theorem sum_Icc_coprime_gcd_sub_one {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), Nat.gcd (a - 1) n =
      n.totient * n.divisors.card := by
  rcases eq_or_ne n 1 with rfl | hn1
  · decide
  · let _ : NeZero n := ⟨hn.ne'⟩
    rw [← sum_gcd_zmod_unit_val_sub_one]
    symm
    refine Finset.sum_bij (fun (u : (ZMod n)ˣ) _ ↦ (u : ZMod n).val) ?_ ?_ ?_ ?_
    · intro u _
      have hcop : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
      have hne0 : (u : ZMod n).val ≠ 0 := by
        intro h0
        rw [h0, Nat.coprime_zero_left] at hcop
        exact hn1 hcop
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, (ZMod.val_lt _).le⟩, hcop⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext (ZMod.val_injective n h)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hcop⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨ha1, han⟩
      have hne : a ≠ n := by
        rintro rfl
        rw [Nat.coprime_self] at hcop
        exact hn1 hcop
      have halt : a < n := lt_of_le_of_ne han hne
      refine ⟨ZMod.unitOfCoprime a hcop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt halt]
    · intro _ _
      rfl

end MenonIdentity

section Witnesses

/-- Concrete boundary witness at `n = 1`: `ZMod 1` is subsingleton and Menon's sum equals `1`. -/
theorem sum_gcd_zmod_unit_sub_one_one :
    ∑ a : (ZMod 1)ˣ, Nat.gcd ((a : ZMod 1) - 1).val 1 = 1 := by
  decide

/-- Concrete `[Nontrivial]` witness at `n = 6` (`Nontrivial (ZMod 6)`): both sides of Menon's
identity evaluate to `8 = φ(6) * τ(6) = 2 * 4`. -/
theorem sum_gcd_zmod_unit_sub_one_six :
    ∑ a : (ZMod 6)ˣ, Nat.gcd ((a : ZMod 6) - 1).val 6 = 8 ∧
      (6 : ℕ).totient * (6 : ℕ).divisors.card = 8 :=
  ⟨by decide, by decide⟩

/-- Concrete `[Nontrivial]` witness at `n = 12` (`Nontrivial (ZMod 12)`): both sides of Menon's
identity evaluate to `24 = φ(12) * τ(12) = 4 * 6`. -/
theorem sum_gcd_zmod_unit_sub_one_twelve :
    ∑ a : (ZMod 12)ˣ, Nat.gcd ((a : ZMod 12) - 1).val 12 = 24 ∧
      (12 : ℕ).totient * (12 : ℕ).divisors.card = 24 :=
  ⟨by decide, by decide⟩

/-- Sharpness witness at `n = 0`: `(ZMod 0)ˣ = ℤˣ = {1, -1}` gives sum `2`, whereas
`0.totient * 0.divisors.card = 0`, showing `0 < n` cannot be dropped. -/
theorem sum_gcd_zmod_unit_sub_one_zero_ne :
    ∑ᶠ a : (ZMod 0)ˣ, Nat.gcd ((a : ZMod 0) - 1).val 0 = 2 ∧
      (0 : ℕ).totient * (0 : ℕ).divisors.card = 0 := by
  let _ : Fintype (ZMod 0)ˣ := Fintype.ofFinite (ZMod 0)ˣ
  have huniv : (Finset.univ : Finset (ZMod 0)ˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have hne : (1 : (ZMod 0)ˣ) ≠ -1 := by decide
  refine ⟨?_, rfl⟩
  rw [finsum_eq_sum_of_fintype, huniv, Finset.sum_pair hne]
  decide

end Witnesses

end Nat

namespace ArithmeticFunction

/-- **Menon's identity (`ArithmeticFunction.sigma 0` form)**: for every positive modulus `n`
(`[NeZero n]`),
`∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * ArithmeticFunction.sigma 0 n`. -/
theorem sum_gcd_zmod_unit_sub_one_eq_totient_mul_sigma_zero {n : ℕ} [NeZero n] :
    ∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n = n.totient * sigma 0 n := by
  rw [sigma_zero_apply, Nat.sum_gcd_zmod_unit_sub_one]

end ArithmeticFunction
