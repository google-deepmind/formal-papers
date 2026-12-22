/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Constructions

import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Gauss--Wilson Prime-Power Products and Morita's `p`-adic Gamma Function

Involution product reduction in finite commutative groups, Gauss's prime-power Wilson theorem for
`(ZMod (p ^ m))ˣ`, `Nat.coprimeFactorial`, `PadicInt.moritaSeq`, and Morita's `p`-adic Gamma
function `PadicInt.moritaGamma : C(ℤ_[p], ℤ_[p])` with its unit lift, Lipschitz bounds, functional
equation, and Euler--Morita reflection formula.

## Main declarations

* `CommGroup.twoTorsion`, `CommGroup.prod_univ_eq_prod_sq_eq_one`: the `2`-torsion subgroup of a
  commutative group and the involution product reduction in finite commutative groups.
* `ZMod.prod_univ_units_prime_pow`: Gauss's prime-power Wilson theorem in `(ZMod (p ^ m))ˣ`.
* `Nat.coprimeFactorial`, `PadicInt.moritaSeq`: the `p`-coprime factorial and Morita's signed
  factorial sequence, with exact factorial splitting and prime-power congruences.
* `PadicInt.moritaGamma`, `PadicInt.moritaGammaUnits`: Morita's `p`-adic Gamma function
  `C(ℤ_[p], ℤ_[p])` and its continuous lift `C(ℤ_[p], ℤ_[p]ˣ)`.
* `PadicInt.moritaGamma_add_one`, `PadicInt.moritaGamma_mul_one_sub`,
  `PadicInt.moritaGamma_two_mul_one_sub`: functional equation and Euler--Morita reflection laws.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace CommGroup

section Basic

variable (G : Type*) [CommGroup G]

/-- The `2`-torsion subgroup `{g : G | g ^ 2 = 1}` of a commutative group `G`, defined as the
kernel of the squaring homomorphism `g ↦ g ^ 2`. -/
def twoTorsion : Subgroup G := (powMonoidHom 2).ker

/-- Definitional unfolding of `CommGroup.twoTorsion`. -/
theorem twoTorsion_def : twoTorsion G = (powMonoidHom 2).ker := by rfl

variable {G}

/-- An element of a commutative group `G` belongs to `twoTorsion G` iff its square is `1`. -/
@[simp, grind =] theorem mem_twoTorsion_iff {g : G} : g ∈ twoTorsion G ↔ g ^ 2 = 1 := by rfl

/-- Membership in `twoTorsion G` is decidable whenever equality in `G` is decidable. -/
instance instDecidablePredMemTwoTorsion [DecidableEq G] : DecidablePred (· ∈ twoTorsion G) :=
  fun g ↦ inferInstanceAs (Decidable (g ^ 2 = 1))

variable (G) in
/-- The `2`-torsion subgroup of a commutative group is a `2`-group. -/
theorem isPGroup_twoTorsion : IsPGroup 2 (twoTorsion G) :=
  fun ⟨_, hg⟩ ↦ ⟨1, Subtype.ext (by simpa using hg)⟩

end Basic

/-- Non-vacuity witness for `twoTorsion` on `ℤˣ` and `(ZMod 5)ˣ`. -/
theorem exists_mem_and_not_mem_twoTorsion :
    (∃ u : ℤˣ, u ≠ 1 ∧ u ∈ twoTorsion ℤˣ) ∧ ∃ v : (ZMod 5)ˣ, v ∉ twoTorsion (ZMod 5)ˣ :=
  ⟨⟨-1, by decide, by decide⟩, ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩⟩

section Fintype

variable {G : Type*} [CommGroup G]

private lemma prod_eq_pow_card_div_two {h : G} (hh : h ^ 2 = 1) (hh1 : h ≠ 1)
    {T : Finset G} (hT_sq : ∀ x ∈ T, x ^ 2 = 1) (hT_mul : ∀ x ∈ T, h * x ∈ T) :
    ∏ x ∈ T, x = h ^ (T.card / 2) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    obtain rfl | ⟨x, hx⟩ := T.eq_empty_or_nonempty
    · simp
    have hx_ne : x ≠ h * x := fun heq ↦ hh1 <| by
      calc h = h * x * x⁻¹ := (mul_inv_cancel_right h x).symm
        _ = 1 := by rw [← heq, mul_inv_cancel]
    have hpair : ({x, h * x} : Finset G) ⊆ T := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_singleton.mp hy) ▸ hT_mul x hx
    have hT'_mul : ∀ y ∈ T \ {x, h * x}, h * y ∈ T \ {x, h * x} := fun y hy ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      refine ⟨hT_mul y hy.1, fun hmem ↦ ?_⟩
      rcases hmem with heq | heq
      · exact hy.2 (.inr (by calc y = h ^ 2 * y := by rw [hh, one_mul]
          _ = h * x := by rw [sq, mul_assoc, heq]))
      · exact hy.2 (.inl (mul_left_cancel heq))
    have hcard : T.card / 2 = (T \ {x, h * x}).card / 2 + 1 := by
      have := Finset.card_sdiff_add_card_eq_card hpair; have := Finset.card_pair hx_ne; omega
    rw [← Finset.prod_sdiff hpair, ih _ (Finset.sdiff_ssubset hpair ⟨x, by simp⟩)
      (fun y hy ↦ hT_sq y (Finset.sdiff_subset hy)) hT'_mul, Finset.prod_pair hx_ne,
      ← mul_comm (h * x), mul_assoc, ← sq, hT_sq x hx, mul_one, hcard, pow_succ]

variable [Fintype G]

/-- Pairing each `g` with `g⁻¹` reduces `∏ g : G, g` to `{g : G | g ^ 2 = 1}`. -/
theorem prod_univ_eq_prod_sq_eq_one [DecidableEq G] :
    ∏ g : G, g = ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ^ 2 = 1), g := by
  have hcancel : ∏ g ∈ Finset.univ.filter (fun g : G ↦ ¬ g ^ 2 = 1), g = 1 :=
    Finset.prod_involution (fun g _ ↦ g⁻¹) (fun g _ ↦ mul_inv_cancel g)
      (fun g hg _ hinv ↦ (Finset.mem_filter.mp hg).2
        (by calc g ^ 2 = g⁻¹ * g := by rw [sq, hinv]
          _ = 1 := inv_mul_cancel g))
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hsq ↦
        (Finset.mem_filter.mp hg).2 (by rwa [inv_pow, inv_eq_one] at hsq)⟩)
      (fun g _ ↦ inv_inv g)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : G ↦ g ^ 2 = 1), hcancel,
    mul_one]

/-- Product of `G` equals the product over `twoTorsion G`. -/
theorem prod_univ_eq_prod_twoTorsion [Fintype (twoTorsion G)] :
    ∏ g : G, g = ∏ g : twoTorsion G, (g : G) := by
  classical
  exact prod_univ_eq_prod_sq_eq_one.trans (Finset.prod_subtype _ (fun _ ↦ by simp) fun g ↦ g)

/-- If `{g : G | g ^ 2 = 1} = {1, ε}` with `ε ≠ 1`, then `∏ g : G, g = ε`. -/
theorem prod_univ_eq_of_filter_sq_eq_one_eq_pair [DecidableEq G] {ε : G} (hε : ε ≠ 1)
    (hI : Finset.univ.filter (fun g : G ↦ g ^ 2 = 1) = {1, ε}) : ∏ g : G, g = ε := by
  rw [prod_univ_eq_prod_sq_eq_one, hI, Finset.prod_pair hε.symm, one_mul]

/-- If `twoTorsion G` consists of `1` and `ε ≠ 1`, then `∏ g : G, g = ε`. -/
theorem prod_univ_eq_of_twoTorsion_eq_pair {ε : G} (hε : ε ≠ 1)
    (hI : ∀ g : G, g ∈ twoTorsion G ↔ g = 1 ∨ g = ε) : ∏ g : G, g = ε := by
  classical
  exact prod_univ_eq_of_filter_sq_eq_one_eq_pair hε (by ext g; simp [← mem_twoTorsion_iff, hI])

/-- If `{g : G | g ^ 2 = 1}` has cardinality `1`, then `∏ g : G, g = 1`. -/
theorem prod_univ_eq_one_of_card_filter_sq_eq_one_eq_one [DecidableEq G]
    (h : (Finset.univ.filter (fun g : G ↦ g ^ 2 = 1)).card = 1) : ∏ g : G, g = 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have h1 : (1 : G) = a := Finset.mem_singleton.mp (ha ▸ by simp)
  rw [prod_univ_eq_prod_sq_eq_one, ha, ← h1, Finset.prod_singleton]

/-- If `Nat.card (twoTorsion G) = 1`, then `∏ g : G, g = 1`. -/
theorem prod_univ_eq_one_of_natCard_twoTorsion_eq_one (h : Nat.card (twoTorsion G) = 1) :
    ∏ g : G, g = 1 := by
  classical
  exact prod_univ_eq_one_of_card_filter_sq_eq_one_eq_one
    (by rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h)

/-- If `{g : G | g ^ 2 = 1}` has at least `4` elements, then `∏ g : G, g = 1`. -/
theorem prod_univ_eq_one_of_four_le_card_filter_sq_eq_one [DecidableEq G]
    (h : 4 ≤ (Finset.univ.filter (fun g : G ↦ g ^ 2 = 1)).card) :
    ∏ g : G, g = 1 := by
  set S := Finset.univ.filter (fun g : G ↦ g ^ 2 = 1)
  have h1 : (1 : G) ∈ S := by simp [S]
  have hcard_erase : 1 < (S.erase 1).card := by rw [Finset.card_erase_of_mem h1]; omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard_erase
  rw [Finset.mem_erase, Finset.mem_filter] at ha hb
  have hab_ne : a * b ≠ 1 := fun heq ↦ hab <| by
    calc a = a * (a * b) := by rw [heq, mul_one]
      _ = b := by rw [← mul_assoc, ← sq, ha.2.2, one_mul]
  have hab_sq : (a * b) ^ 2 = 1 := by rw [mul_pow, ha.2.2, hb.2.2, mul_one]
  have hS_sq : ∀ x ∈ S, x ^ 2 = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hS_mul : ∀ {u : G}, u ^ 2 = 1 → ∀ x ∈ S, u * x ∈ S := fun {u} hu x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_pow, hu, hS_sq x hx, mul_one]⟩
  have hpa := prod_eq_pow_card_div_two ha.2.2 ha.1 hS_sq (hS_mul ha.2.2)
  have hpb := prod_eq_pow_card_div_two hb.2.2 hb.1 hS_sq (hS_mul hb.2.2)
  have hpab := prod_eq_pow_card_div_two hab_sq hab_ne hS_sq (hS_mul hab_sq)
  rw [mul_pow, ← hpa, ← hpb] at hpab
  rw [prod_univ_eq_prod_sq_eq_one]
  calc ∏ x ∈ S, x = (∏ x ∈ S, x) * (∏ x ∈ S, x) * (∏ x ∈ S, x)⁻¹ :=
      (mul_inv_cancel_right _ _).symm
    _ = 1 := by rw [← hpab, mul_inv_cancel]

/-- If `4 ≤ Nat.card (twoTorsion G)`, then `∏ g : G, g = 1`. -/
theorem prod_univ_eq_one_of_four_le_natCard_twoTorsion (h : 4 ≤ Nat.card (twoTorsion G)) :
    ∏ g : G, g = 1 := by
  classical
  exact prod_univ_eq_one_of_four_le_card_filter_sq_eq_one
    (by rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h)

end Fintype

end CommGroup

namespace ZMod

private lemma prod_units_zmod_two : ∏ u : (ZMod (2 ^ 1))ˣ, u = -1 := by decide

private lemma prod_units_zmod_four : ∏ u : (ZMod (2 ^ 2))ˣ, u = -1 := by decide

private lemma four_le_card_twoTorsion_units_two_pow {m : ℕ} (hm : 3 ≤ m) :
    4 ≤ (Finset.univ.filter (fun u : (ZMod (2 ^ m))ˣ ↦ u ^ 2 = 1)).card := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  set k := 2 ^ (m - 1)
  have hk_mul : 2 * k = 2 ^ m := by dsimp [k]; rw [← pow_succ']; congr 1; omega
  have hk_ge : 4 ≤ k := by
    have : 2 ^ 2 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  let a : ZMod (2 ^ m) := 1 + (k : ZMod (2 ^ m))
  have ha_sq : a * a = 1 := by
    have hk_sq : (k : ZMod (2 ^ m)) * k = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (k * k) _).mpr
        (by dsimp [k]; rw [← pow_add]; exact pow_dvd_pow 2 (by omega))
    have h2k : (2 : ZMod (2 ^ m)) * k = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * k) _).mpr ⟨1, by omega⟩
    linear_combination hk_sq + h2k
  let u₀ : (ZMod (2 ^ m))ˣ := ⟨a, a, ha_sq, ha_sq⟩
  have hu₀_sq : u₀ ^ 2 = 1 := Units.ext (by simp [sq, u₀, ha_sq])
  have hv1 : ((1 : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)).val = 1 := ZMod.val_one'' (by omega)
  have hv2 : (u₀ : ZMod (2 ^ m)).val = k + 1 := by
    rw [show (u₀ : ZMod (2 ^ m)) = ((k + 1 : ℕ) : _) by simp [u₀, a, add_comm],
      ZMod.val_natCast_of_lt (by omega)]
  have hv3 : ((-u₀ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)).val = k - 1 := by
    have h0 : ((k - 1 + (1 + k) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [show k - 1 + (1 + k) = 2 ^ m by omega, ZMod.natCast_self]
    rw [show ((-u₀ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = ((k - 1 : ℕ) : _) by
      rw [Units.val_neg, eq_comm, ← add_eq_zero_iff_eq_neg]; simpa [u₀, a, Nat.cast_add] using h0,
      ZMod.val_natCast_of_lt (by omega)]
  have hv4 : ((-1 : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)).val = 2 * k - 1 := by
    have h0 : ((2 * k - 1 + 1 : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [show 2 * k - 1 + 1 = 2 ^ m by omega, ZMod.natCast_self]
    rw [show ((-1 : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = ((2 * k - 1 : ℕ) : _) by
      rw [Units.val_neg, Units.val_one, eq_comm, ← add_eq_zero_iff_eq_neg]
      simpa [Nat.cast_add] using h0, ZMod.val_natCast_of_lt (by omega)]
  have hne : ∀ x y : (ZMod (2 ^ m))ˣ, (x : ZMod (2 ^ m)).val ≠ (y : ZMod (2 ^ m)).val → x ≠ y :=
    fun _ _ h heq ↦ h (by rw [heq])
  refine le_trans ?_ (Finset.card_le_card (s := {1, -1, u₀, -u₀}) fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [hu₀_sq])
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.mem_singleton.not.mpr (hne _ _ (by omega))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by omega), hne _ _ (by omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega)⟩

/-- **Gauss's prime-power Wilson theorem**: for a prime `p` and `1 ≤ m`, the product of all units
in `(ZMod (p ^ m))ˣ` equals `1` if `p = 2` and `3 ≤ m`, and `-1` otherwise. -/
theorem prod_univ_units_prime_pow {p m : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m) :
    ∏ u : (ZMod (p ^ m))ˣ, u = if p = 2 ∧ 3 ≤ m then 1 else -1 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · split_ifs with hm3
    · exact CommGroup.prod_univ_eq_one_of_four_le_card_filter_sq_eq_one
        (four_le_card_twoTorsion_units_two_pow hm3.2)
    · rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · exact prod_units_zmod_two
      · exact prod_units_zmod_four
  · rw [ite_eq_right_iff.mpr (by tauto)]
    have hneg_ne : (-1 : (ZMod (p ^ m))ˣ) ≠ 1 := fun heq ↦ by
      have h2 : ((2 : ℕ) : ZMod (p ^ m)) = 0 := by
        have hval := congrArg (fun u : (ZMod (p ^ m))ˣ ↦ (u : ZMod (p ^ m)) + 1) heq
        simpa [one_add_one_eq_two] using hval.symm
      have hdvd : p ∣ 2 := (dvd_pow_self p (by omega)).trans ((ZMod.natCast_eq_zero_iff 2 _).mp h2)
      exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim hp.out.ne_one hp2
    refine CommGroup.prod_univ_eq_of_twoTorsion_eq_pair hneg_ne fun u ↦ ?_
    rw [CommGroup.mem_twoTorsion_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
    let x : ℕ := ((u : ZMod (p ^ m)) - 1).val
    let y : ℕ := ((u : ZMod (p ^ m)) + 1).val
    have hx : (x : ZMod (p ^ m)) = (u : ZMod (p ^ m)) - 1 := ZMod.natCast_zmod_val _
    have hy : (y : ZMod (p ^ m)) = (u : ZMod (p ^ m)) + 1 := ZMod.natCast_zmod_val _
    have hdvd : p ^ m ∣ x * y := (ZMod.natCast_eq_zero_iff (x * y) (p ^ m)).mp <| by
      have hu_val : (u : ZMod (p ^ m)) ^ 2 = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu
      rw [Nat.cast_mul, hx, hy]; linear_combination hu_val
    by_cases hdiv : p ∣ x
    · left
      have hndiv : ¬ p ∣ y := fun hdiv2 ↦ by
        have hmod : y ≡ x + 2 [MOD p] := ((ZMod.natCast_eq_natCast_iff y (x + 2) (p ^ m)).mp
          (by rw [Nat.cast_add, hx, hy]; ring)).of_dvd (dvd_pow_self p (by omega))
        exact ((Nat.dvd_prime Nat.prime_two).mp ((Nat.dvd_add_right hdiv).mp
          ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdiv2))).elim hp.out.ne_one hp2
      have h0 : (u : ZMod (p ^ m)) - 1 = 0 := by
        rw [← hx, (ZMod.natCast_eq_zero_iff x (p ^ m)).mpr
          (((hp.out.coprime_iff_not_dvd.mpr hndiv).pow_left m).dvd_of_dvd_mul_right hdvd)]
      exact Units.ext (sub_eq_zero.mp h0)
    · right
      have h0 : (u : ZMod (p ^ m)) + 1 = 0 := by
        rw [← hy, (ZMod.natCast_eq_zero_iff y (p ^ m)).mpr
          (((hp.out.coprime_iff_not_dvd.mpr hdiv).pow_left m).dvd_of_dvd_mul_left hdvd)]
      exact Units.ext (add_eq_zero_iff_eq_neg.mp h0)

/-- Coerced form of Gauss's prime-power Wilson theorem in `ZMod (p ^ m)`. -/
theorem prod_univ_units_val_prime_pow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    ∏ u : (ZMod (p ^ m))ˣ, (u : ZMod (p ^ m)) = if p = 2 ∧ 3 ≤ m then 1 else -1 := by
  simp_rw [← Units.coeHom_apply, ← map_prod (Units.coeHom (ZMod (p ^ m))),
    prod_univ_units_prime_pow hm]
  split_ifs <;> simp

end ZMod

namespace Nat

/-- The `p`-coprime factorial `n!_p = ∏_{1 ≤ k ≤ n, p ∤ k} k`, the product of all positive
integers at most `n` not divisible by `p`. -/
def coprimeFactorial (p n : ℕ) : ℕ := ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ p ∣ k), k

/-- Definitional unfolding of `Nat.coprimeFactorial`. -/
theorem coprimeFactorial_def (p n : ℕ) :
    coprimeFactorial p n = ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ ¬ p ∣ k), k := by rfl

/-- Expression of `coprimeFactorial p n` as a filtered product over `Finset.Ico 1 (n + 1)`. -/
theorem coprimeFactorial_eq_prod_Ico (p n : ℕ) :
    coprimeFactorial p n = ∏ k ∈ (Finset.Ico 1 (n + 1)).filter (fun k ↦ ¬ p ∣ k), k := by
  rw [coprimeFactorial_def, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]

/-- The `p`-coprime factorial of `0` is `1`. -/
@[simp, grind =] theorem coprimeFactorial_zero (p : ℕ) : coprimeFactorial p 0 = 1 := by
  simp [coprimeFactorial_def]

/-- Step recurrence for `coprimeFactorial p (n + 1)`. -/
theorem coprimeFactorial_succ (p n : ℕ) :
    coprimeFactorial p (n + 1) =
      if p ∣ n + 1 then coprimeFactorial p n else (n + 1) * coprimeFactorial p n := by
  rw [coprimeFactorial_eq_prod_Ico, coprimeFactorial_eq_prod_Ico,
    Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.filter_insert]
  by_cases h : p ∣ n + 1 <;> simp [h, Finset.prod_insert]

/-- When `p ∣ n + 1`, the `p`-coprime factorial stays unchanged at `n + 1`. -/
theorem coprimeFactorial_succ_of_dvd {p n : ℕ} (h : p ∣ n + 1) :
    coprimeFactorial p (n + 1) = coprimeFactorial p n := by
  rw [coprimeFactorial_succ, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]

/-- When `¬ p ∣ n + 1`, the `p`-coprime factorial multiplies by `n + 1`. -/
theorem coprimeFactorial_succ_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n + 1) :
    coprimeFactorial p (n + 1) = (n + 1) * coprimeFactorial p n := by
  rw [coprimeFactorial_succ, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]

/-- For a prime `p`, the `p`-coprime factorial `n!_p` is coprime to `p`. -/
theorem coprime_coprimeFactorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (coprimeFactorial p n).Coprime p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [coprimeFactorial_succ]
    split_ifs with h
    · exact ih
    · exact ((hp.coprime_iff_not_dvd.mpr h).symm).mul_left ih

/-- **Exact factorial splitting**: `n! = p ^ (n / p) * (n / p)! * coprimeFactorial p n`. -/
theorem factorial_eq_pow_mul_factorial_mul_coprimeFactorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial = p ^ (n / p) * (n / p).factorial * coprimeFactorial p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, ih, coprimeFactorial_succ]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (show k ≠ 0 by rintro rfl; simp at hk)
      have hk' : n + 1 = p * j + p := by rw [hk, Nat.succ_eq_add_one]; ring
      have hdiv0 : n / p = j := by
        rw [show n = (p - 1) + p * j by have := hp.pos; omega,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), zero_add]
      rw [hk, Nat.mul_div_right _ hp.pos, hdiv0, pow_succ, Nat.factorial_succ, Nat.succ_eq_add_one]
      ring
    · have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
      have hmod_ne : n % p + 1 ≠ p := fun heq ↦ hdvd ⟨n / p + 1, by
        have := Nat.div_add_mod n p; linarith⟩
      rw [show (n + 1) / p = n / p by
        rw [show n + 1 = (n % p + 1) + p * (n / p) by have := Nat.div_add_mod n p; linarith,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]]
      ring

end Nat

namespace PadicInt

/-- Morita's signed factorial sequence `g_p(n) = (-1)^n ∏_{1 ≤ j < n, p ∤ j} j ∈ ℤ`. -/
def moritaSeq (p n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∏ j ∈ (Finset.Ico 1 n).filter (fun j ↦ ¬ p ∣ j), (j : ℤ)

/-- Definitional unfolding of `PadicInt.moritaSeq`. -/
theorem moritaSeq_def (p n : ℕ) :
    moritaSeq p n = (-1 : ℤ) ^ n * ∏ j ∈ (Finset.Ico 1 n).filter (fun j ↦ ¬ p ∣ j), (j : ℤ) := by
  rfl

/-- The `0`-th term of Morita's signed factorial sequence is `1`. -/
@[simp, grind =] theorem moritaSeq_zero (p : ℕ) : moritaSeq p 0 = 1 := by simp [moritaSeq_def]

/-- The `1`-st term of Morita's signed factorial sequence is `-1`. -/
@[simp, grind =] theorem moritaSeq_one (p : ℕ) : moritaSeq p 1 = -1 := by simp [moritaSeq_def]

/-- Relation between Morita's signed sequence `moritaSeq p (n + 1)` and the `p`-coprime factorial
`Nat.coprimeFactorial p n`. -/
theorem moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial (p n : ℕ) :
    moritaSeq p (n + 1) = (-1 : ℤ) ^ (n + 1) * (Nat.coprimeFactorial p n : ℤ) := by
  rw [moritaSeq_def, Nat.coprimeFactorial_eq_prod_Ico, Nat.cast_prod]

/-- Step recurrence for Morita's signed factorial sequence `moritaSeq p (n + 1)`. -/
theorem moritaSeq_succ (p n : ℕ) :
    moritaSeq p (n + 1) = if p ∣ n then -moritaSeq p n else -(n : ℤ) * moritaSeq p n := by
  rcases n with _ | n
  · simp
  · rw [moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial,
      moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial, Nat.coprimeFactorial_succ]
    split_ifs with h <;> push_cast <;> ring

/-- When `p ∣ n`, Morita's sequence negates at `n + 1`. -/
theorem moritaSeq_succ_of_dvd {p n : ℕ} (h : p ∣ n) :
    moritaSeq p (n + 1) = -moritaSeq p n := by
  rw [moritaSeq_succ, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]

/-- When `¬ p ∣ n`, Morita's sequence multiplies by `-n` at `n + 1`. -/
theorem moritaSeq_succ_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    moritaSeq p (n + 1) = -(n : ℤ) * moritaSeq p n := by
  rw [moritaSeq_succ, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]

/-- Multiplicative shift identity for `moritaSeq p (n + k)`. -/
theorem moritaSeq_add (p n k : ℕ) :
    moritaSeq p (n + k) = (-1 : ℤ) ^ k *
      (∏ j ∈ (Finset.Ico n (n + k)).filter (fun j ↦ ¬ p ∣ j), (j : ℤ)) * moritaSeq p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIco : Finset.Ico n (n + k + 1) = insert (n + k) (Finset.Ico n (n + k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [← add_assoc, moritaSeq_succ, ih, hIco, Finset.filter_insert, pow_succ]
    by_cases h : p ∣ n + k
    · simp only [h, not_true_eq_false, ↓reduceIte]; ring
    · simp only [h, not_false_eq_true, ↓reduceIte]; rw [Finset.prod_insert (by simp)]; ring

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- Unithood in `ℤ_[p]` is decidable via reduction modulo `p` into `ZMod p`. -/
noncomputable scoped instance instDecidableIsUnit (x : ℤ_[p]) : Decidable (IsUnit x) :=
  decidable_of_iff (toZMod x ≠ 0) (by rw [ne_eq, toZMod_eq_zero_iff_dvd, ← not_isUnit_iff_dvd,
    not_not])

/-- For a prime `p`, the `2`-nd term of Morita's signed factorial sequence is `1`. -/
@[simp, grind =] theorem moritaSeq_two : moritaSeq p 2 = 1 := by
  rw [moritaSeq_succ_of_not_dvd hp.out.not_dvd_one, moritaSeq_one]; ring

/-- Every term of Morita's sequence has `p`-adic norm `1` in `ℤ_[p]`. -/
@[simp, grind =] theorem norm_moritaSeq (n : ℕ) : ‖(moritaSeq p n : ℤ_[p])‖ = 1 := by
  rcases n with _ | n
  · simp
  · rw [moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_natCast_eq_one_iff]
    exact (Nat.coprime_coprimeFactorial hp.out n).symm

/-- Every term of Morita's sequence is a unit in `ℤ_[p]`. -/
theorem isUnit_moritaSeq (n : ℕ) : IsUnit (moritaSeq p n : ℤ_[p]) :=
  isUnit_iff.mpr (norm_moritaSeq n)

private lemma prod_Ico_not_dvd_eq_prod_units {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∏ j ∈ (Finset.Ico n (n + p ^ m)).filter (fun j ↦ ¬ p ∣ j), (j : ZMod (p ^ m))) =
      ∏ u : (ZMod (p ^ m))ˣ, (u : ZMod (p ^ m)) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  refine Finset.prod_bij (fun j hj ↦ ZMod.unitOfCoprime j
      (((hp.out.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hj).2).symm).pow_right m))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
    have hval : (j₁ : ZMod (p ^ m)) = (j₂ : ZMod (p ^ m)) := congrArg Units.val heq
    have hv := congrArg ZMod.val (show ((j₁ - n : ℕ) : ZMod (p ^ m)) = ((j₂ - n : ℕ) : _) by
      rw [Nat.cast_sub hj₁.1.1, Nat.cast_sub hj₂.1.1, hval])
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  · intro u _
    set r := ((u : ZMod (p ^ m)) - (n : ZMod (p ^ m))).val
    have hr_lt : r < p ^ m := ZMod.val_lt _
    have hj : ((n + r : ℕ) : ZMod (p ^ m)) = (u : ZMod (p ^ m)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    refine ⟨n + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, fun hdvd ↦ ?_⟩,
      Units.ext hj⟩
    have hc : (n + r).Coprime (p ^ m) := (ZMod.isUnit_iff_coprime _ _).mp (hj ▸ u.isUnit)
    exact hp.out.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_pow_self p (by omega)))

/-- **Prime-power congruence for Morita's sequence**: for `1 ≤ m` with `p ≠ 2 ∨ m ≠ 2`,
`moritaSeq p (n + p ^ m) ≡ moritaSeq p n [ZMOD p ^ m]`. -/
theorem moritaSeq_add_pow_modEq {m : ℕ} (hm : 1 ≤ m) (hpm : p ≠ 2 ∨ m ≠ 2) (n : ℕ) :
    moritaSeq p (n + p ^ m) ≡ moritaSeq p n [ZMOD (p ^ m : ℤ)] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, moritaSeq_add, Int.cast_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod]
  simp only [Int.cast_natCast]
  rw [prod_Ico_not_dvd_eq_prod_units hm n, ZMod.prod_univ_units_val_prime_pow hm]
  suffices hcoeff : (-1 : ZMod (p ^ m)) ^ (p ^ m) * (if p = 2 ∧ 3 ≤ m then 1 else -1) = 1 by
    rw [hcoeff, one_mul]
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [(Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow, one_mul]
    by_cases hm3 : 3 ≤ m
    · simp [hm3]
    · obtain rfl : m = 1 := by omega
      decide
  · rw [(hp.out.eq_two_or_odd'.resolve_left hp2).pow.neg_one_pow,
      ite_eq_right_iff.mpr (by tauto), neg_one_mul, neg_neg]

/-- At `p = 2, m = 2`, `moritaSeq 2 (n + 4) ≡ -moritaSeq 2 n [ZMOD 4]`. -/
theorem moritaSeq_two_add_four_modEq (n : ℕ) : moritaSeq 2 (n + 4) ≡ -moritaSeq 2 n [ZMOD 4] := by
  have hm : (1 : ℕ) ≤ 2 := by omega
  change moritaSeq 2 (n + 2 ^ 2) ≡ -moritaSeq 2 n [ZMOD ((2 ^ 2 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, moritaSeq_add, Int.cast_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_prod]
  simp only [Int.cast_natCast]
  rw [prod_Ico_not_dvd_eq_prod_units (p := 2) hm n, ZMod.prod_univ_units_val_prime_pow (p := 2) hm,
    show (-1 : ZMod (2 ^ 2)) ^ 2 ^ 2 * (if 2 = 2 ∧ 3 ≤ 2 then 1 else -1) = -1 by decide,
    neg_one_mul, Int.cast_neg]

private lemma moritaSeq_modEq_of_modEq {m k n : ℕ} (hpm : p ≠ 2 ∨ m ≠ 2)
    (hkn : k ≡ n [MOD p ^ m]) :
    moritaSeq p k ≡ moritaSeq p n [ZMOD (p ^ m : ℤ)] := by
  have hmul : ∀ a q : ℕ, moritaSeq p (a + q * p ^ m) ≡ moritaSeq p a [ZMOD (p ^ m : ℤ)] := by
    intro a q
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Int.modEq_one]
    · induction q with
      | zero => simp [Int.ModEq.refl]
      | succ q ih =>
        rw [show a + (q + 1) * p ^ m = (a + q * p ^ m) + p ^ m by ring]
        exact (moritaSeq_add_pow_modEq hm hpm _).trans ih
  have hk := Nat.mod_add_div' k (p ^ m) ▸ hmul (k % p ^ m) (k / p ^ m)
  have hn := Nat.mod_add_div' n (p ^ m) ▸ hmul (n % p ^ m) (n / p ^ m)
  rw [Nat.ModEq] at hkn
  exact hk.trans (hkn ▸ hn.symm)

/-- If `‖(k : ℤ_[p]) - (n : ℤ_[p])‖ ≤ p ^ (-m)` and `p ≠ 2 ∨ m ≠ 2`, then
`‖(moritaSeq p k : ℤ_[p]) - (moritaSeq p n : ℤ_[p])‖ ≤ p ^ (-m)`. -/
theorem norm_moritaSeq_sub_le_zpow_of_norm_sub_le {m k n : ℕ} (hpm : p ≠ 2 ∨ m ≠ 2)
    (h : ‖(k : ℤ_[p]) - (n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    ‖(moritaSeq p k : ℤ_[p]) - (moritaSeq p n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h ⊢
  rw [show (k : ℤ_[p]) - n = ((k - n : ℤ) : ℤ_[p]) by push_cast; rfl, pow_p_dvd_int_iff,
    ← Nat.cast_pow, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff] at h
  rw [show (moritaSeq p k : ℤ_[p]) - moritaSeq p n = ((moritaSeq p k - moritaSeq p n : ℤ) : _) by
    push_cast; rfl, pow_p_dvd_int_iff, ← Int.modEq_iff_dvd]
  exact moritaSeq_modEq_of_modEq hpm h

/-- For every odd prime `p`, Morita's sequence is `1`-Lipschitz on `ℕ` for the `p`-adic norm. -/
theorem norm_moritaSeq_sub_le (hp2 : p ≠ 2) (k n : ℕ) :
    ‖(moritaSeq p k : ℤ_[p]) - (moritaSeq p n : ℤ_[p])‖ ≤ ‖(k : ℤ_[p]) - (n : ℤ_[p])‖ := by
  by_cases hkn : (k : ℤ_[p]) - (n : ℤ_[p]) = 0
  · simp [Nat.cast_injective (sub_eq_zero.mp hkn)]
  · rw [norm_eq_zpow_neg_valuation hkn]
    exact norm_moritaSeq_sub_le_zpow_of_norm_sub_le (.inl hp2)
      (norm_eq_zpow_neg_valuation hkn).le

/-- At `p = 2`, `‖k - n‖ ≤ 2 ^ (-3)` implies `‖moritaSeq 2 k - moritaSeq 2 n‖ ≤ ‖k - n‖`. -/
theorem norm_moritaSeq_two_sub_le_of_norm_sub_le {k n : ℕ}
    (h : ‖(k : ℤ_[2]) - (n : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ)) :
    ‖(moritaSeq 2 k : ℤ_[2]) - (moritaSeq 2 n : ℤ_[2])‖ ≤ ‖(k : ℤ_[2]) - (n : ℤ_[2])‖ := by
  by_cases hkn : (k : ℤ_[2]) - (n : ℤ_[2]) = 0
  · simp [Nat.cast_injective (sub_eq_zero.mp hkn)]
  · have hval := norm_eq_zpow_neg_valuation hkn
    have hexp := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hval ▸ h)
    exact hval ▸ norm_moritaSeq_sub_le_zpow_of_norm_sub_le (.inr (by omega)) hval.le

/-- At `p = 2`, Morita's sequence is `2`-Lipschitz on `ℕ` for the `2`-adic norm. -/
theorem norm_moritaSeq_two_sub_le (k n : ℕ) :
    ‖(moritaSeq 2 k : ℤ_[2]) - (moritaSeq 2 n : ℤ_[2])‖ ≤ 2 * ‖(k : ℤ_[2]) - (n : ℤ_[2])‖ := by
  by_cases hkn : (k : ℤ_[2]) - (n : ℤ_[2]) = 0
  · simp [Nat.cast_injective (sub_eq_zero.mp hkn)]
  · set m := ((k : ℤ_[2]) - (n : ℤ_[2])).valuation
    have hval : ‖(k : ℤ_[2]) - (n : ℤ_[2])‖ = ((2 : ℕ) : ℝ) ^ (-(m : ℤ)) :=
      norm_eq_zpow_neg_valuation hkn
    by_cases hm2 : m = 2
    · have hle1 : ‖(k : ℤ_[2]) - (n : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-1 : ℤ) := by
        rw [hval, hm2]; norm_num
      have hbound := norm_moritaSeq_sub_le_zpow_of_norm_sub_le (p := 2) (m := 1)
        (.inr (by omega)) hle1
      rw [hval, hm2]
      exact hbound.trans_eq (by norm_num)
    · have hbound := norm_moritaSeq_sub_le_zpow_of_norm_sub_le (p := 2) (m := m)
        (.inr hm2) hval.le
      rw [← hval] at hbound
      linarith [norm_nonneg ((k : ℤ_[2]) - (n : ℤ_[2]))]

/-- For every prime `p`, Morita's sequence is `2`-Lipschitz on `ℕ` for the `p`-adic norm. -/
theorem norm_moritaSeq_sub_le_two_mul (k n : ℕ) :
    ‖(moritaSeq p k : ℤ_[p]) - (moritaSeq p n : ℤ_[p])‖ ≤ 2 * ‖(k : ℤ_[p]) - (n : ℤ_[p])‖ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact norm_moritaSeq_two_sub_le k n
  · linarith [norm_moritaSeq_sub_le hp2 k n, norm_nonneg ((k : ℤ_[p]) - (n : ℤ_[p]))]

private lemma exists_tendsto_moritaSeq_appr (x : ℤ_[p]) :
    ∃ y : ℤ_[p], Filter.Tendsto (fun m ↦ (moritaSeq p (x.appr m) : ℤ_[p])) Filter.atTop (nhds y) :=
  cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp x.tendsto_appr.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    linarith [norm_moritaSeq_sub_le_two_mul (p := p) (x.appr m) (x.appr n)]

private lemma norm_choose_moritaSeq_sub_le_two_mul (x y : ℤ_[p]) :
    ‖(exists_tendsto_moritaSeq_appr x).choose - (exists_tendsto_moritaSeq_appr y).choose‖ ≤
      2 * ‖x - y‖ :=
  le_of_tendsto_of_tendsto
    (((exists_tendsto_moritaSeq_appr x).choose_spec.sub
      (exists_tendsto_moritaSeq_appr y).choose_spec).norm)
    (((x.tendsto_appr.sub y.tendsto_appr).norm).const_mul 2)
    (Filter.Eventually.of_forall fun m ↦ norm_moritaSeq_sub_le_two_mul (x.appr m) (y.appr m))

/-- **Morita's `p`-adic Gamma function** `Γ_p : C(ℤ_[p], ℤ_[p])`, the unique continuous extension
of Morita's signed factorial sequence `n ↦ moritaSeq p n` from `ℕ` to `ℤ_[p]`. -/
noncomputable def moritaGamma : C(ℤ_[p], ℤ_[p]) where
  toFun x := (exists_tendsto_moritaSeq_appr x).choose
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
    simpa [dist_eq_norm] using norm_choose_moritaSeq_sub_le_two_mul x y).continuous

/-- The sequence `moritaSeq p (x.appr m)` converges to `moritaGamma x` as `m → ∞`. -/
theorem tendsto_moritaSeq_appr (x : ℤ_[p]) :
    Filter.Tendsto (fun m ↦ (moritaSeq p (x.appr m) : ℤ_[p])) Filter.atTop (nhds (moritaGamma x)) :=
  (exists_tendsto_moritaSeq_appr x).choose_spec

/-- `moritaGamma` extends `moritaSeq p` on natural numbers. -/
@[simp, grind =]
theorem moritaGamma_natCast (n : ℕ) : moritaGamma (n : ℤ_[p]) = (moritaSeq p n : ℤ_[p]) := by
  refine tendsto_nhds_unique (tendsto_moritaSeq_appr (n : ℤ_[p])) ?_
  have h0 : Filter.Tendsto
      (fun m ↦ (moritaSeq p ((n : ℤ_[p]).appr m) : ℤ_[p]) - (moritaSeq p n : ℤ_[p]))
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun m ↦ norm_moritaSeq_sub_le_two_mul ((n : ℤ_[p]).appr m) n) <| by
      simpa using (((tendsto_appr (n : ℤ_[p])).sub
        (tendsto_const_nhds (x := (n : ℤ_[p])))).norm).const_mul 2
  simpa using h0.add (tendsto_const_nhds (x := (moritaSeq p n : ℤ_[p])))

/-- Morita's `p`-adic Gamma function evaluates to `1` at `0`. -/
@[simp, grind =] theorem moritaGamma_zero : moritaGamma (0 : ℤ_[p]) = 1 := by
  simpa using moritaGamma_natCast (p := p) 0

/-- Morita's `p`-adic Gamma function evaluates to `-1` at `1`. -/
@[simp, grind =] theorem moritaGamma_one : moritaGamma (1 : ℤ_[p]) = -1 := by
  simpa using moritaGamma_natCast (p := p) 1

/-- Morita's `p`-adic Gamma function evaluates to `1` at `2`. -/
@[simp, grind =] theorem moritaGamma_two : moritaGamma (2 : ℤ_[p]) = 1 := by
  simpa using moritaGamma_natCast (p := p) 2

/-- Uniqueness of continuous extension from `ℕ` to `ℤ_[p]`. -/
theorem eq_moritaGamma_of_natCast {g : C(ℤ_[p], ℤ_[p])}
    (hg : ∀ n : ℕ, g (n : ℤ_[p]) = (moritaSeq p n : ℤ_[p])) : g = moritaGamma :=
  ContinuousMap.coe_injective <| denseRange_natCast.equalizer g.continuous moritaGamma.continuous
    (funext fun n ↦ by dsimp only [Function.comp_apply]; rw [hg n, moritaGamma_natCast])

/-- Morita's `p`-adic Gamma function has `p`-adic norm `1` everywhere on `ℤ_[p]`. -/
@[simp, grind =] theorem norm_moritaGamma (x : ℤ_[p]) : ‖moritaGamma (p := p) x‖ = 1 :=
  congrFun (denseRange_natCast.equalizer (continuous_norm.comp moritaGamma.continuous)
    continuous_const (funext fun n ↦ by simp)) x

/-- Morita's `p`-adic Gamma function takes unit values everywhere on `ℤ_[p]`. -/
theorem isUnit_moritaGamma (x : ℤ_[p]) : IsUnit (moritaGamma (p := p) x) :=
  isUnit_iff.mpr (norm_moritaGamma x)

/-- Canonical continuous lift of Morita's `p`-adic Gamma function to `ℤ_[p]ˣ`. -/
noncomputable def moritaGammaUnits : C(ℤ_[p], ℤ_[p]ˣ) where
  toFun x := (isUnit_moritaGamma x).unit
  continuous_toFun := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr <| by
    simpa [Function.comp_def] using moritaGamma.continuous

/-- Definitional unfolding of `PadicInt.moritaGammaUnits`. -/
theorem moritaGammaUnits_def (x : ℤ_[p]) :
    moritaGammaUnits x = (isUnit_moritaGamma x).unit := by rfl

/-- Coercing `moritaGammaUnits x` to `ℤ_[p]` recovers `moritaGamma x`. -/
@[simp, grind =] theorem val_moritaGammaUnits (x : ℤ_[p]) :
    ((moritaGammaUnits x : ℤ_[p]ˣ) : ℤ_[p]) = moritaGamma x := (isUnit_moritaGamma x).unit_spec

/-- For every odd prime `p`, Morita's `p`-adic Gamma function is `1`-Lipschitz on `ℤ_[p]`. -/
theorem norm_moritaGamma_sub_le (hp2 : p ≠ 2) (x y : ℤ_[p]) :
    ‖moritaGamma x - moritaGamma y‖ ≤ ‖x - y‖ :=
  le_of_tendsto_of_tendsto
    (((tendsto_moritaSeq_appr x).sub (tendsto_moritaSeq_appr y)).norm)
    ((x.tendsto_appr.sub y.tendsto_appr).norm)
    (Filter.Eventually.of_forall fun m ↦ norm_moritaSeq_sub_le hp2 (x.appr m) (y.appr m))

/-- At `p = 2`, Morita's `2`-adic Gamma function is `2`-Lipschitz on `ℤ_[2]`. -/
theorem norm_moritaGamma_two_sub_le (x y : ℤ_[2]) :
    ‖moritaGamma (p := 2) x - moritaGamma (p := 2) y‖ ≤ 2 * ‖x - y‖ :=
  norm_choose_moritaSeq_sub_le_two_mul x y

/-- At `p = 2`, whenever `‖x - y‖ ≤ 2 ^ (-3)`, Morita's `2`-adic Gamma function satisfies the
isometric Lipschitz bound `‖moritaGamma x - moritaGamma y‖ ≤ ‖x - y‖`. -/
theorem norm_moritaGamma_two_sub_le_of_norm_sub_le {x y : ℤ_[2]}
    (h : ‖x - y‖ ≤ (2 : ℝ) ^ (-3 : ℤ)) :
    ‖moritaGamma (p := 2) x - moritaGamma (p := 2) y‖ ≤ ‖x - y‖ := by
  refine le_of_tendsto_of_tendsto (((tendsto_moritaSeq_appr x).sub (tendsto_moritaSeq_appr y)).norm)
    ((x.tendsto_appr.sub y.tendsto_appr).norm)
    (Filter.eventually_atTop.mpr ⟨3, fun m hm ↦ norm_moritaSeq_two_sub_le_of_norm_sub_le ?_⟩)
  have hmem : (x.appr m : ℤ_[2]) - (y.appr m : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ 3} := by
    rw [show (x.appr m : ℤ_[2]) - (y.appr m : ℤ_[2]) =
        (x - y) - (x - (x.appr m : ℤ_[2])) + (y - (y.appr m : ℤ_[2])) by ring]
    exact Submodule.add_mem _ (Submodule.sub_mem _
      ((norm_le_pow_iff_mem_span_pow (x - y) 3).mp (by simpa using h))
      ((norm_le_pow_iff_mem_span_pow _ 3).mp (norm_sub_appr_le_of_le x hm)))
      ((norm_le_pow_iff_mem_span_pow _ 3).mp (norm_sub_appr_le_of_le y hm))
  simpa using (norm_le_pow_iff_mem_span_pow _ 3).mpr hmem

/-- **Functional equation for Morita's `p`-adic Gamma function**: for every `x : ℤ_[p]`,
`moritaGamma (x + 1)` equals `-x * moritaGamma x` if `x` is a unit, and `-moritaGamma x`
otherwise. -/
theorem moritaGamma_add_one (x : ℤ_[p]) :
    moritaGamma (x + 1) = if IsUnit x then -x * moritaGamma x else -moritaGamma x := by
  have hseq : Filter.Tendsto (fun n : ℕ ↦ (x.appr (n + 1) : ℤ_[p])) Filter.atTop (nhds x) :=
    x.tendsto_appr.comp (Filter.tendsto_add_atTop_nat 1)
  have hlhs : Filter.Tendsto (fun n : ℕ ↦ moritaGamma ((x.appr (n + 1) : ℤ_[p]) + 1))
      Filter.atTop (nhds (moritaGamma (x + 1))) :=
    (moritaGamma.continuous.tendsto (x + 1)).comp (hseq.add tendsto_const_nhds)
  have hdvd_iff (n : ℕ) : p ∣ x.appr (n + 1) ↔ ¬ IsUnit x := by
    have hp_nat : (p : ℤ_[p]) ∣ (x.appr (n + 1) : ℤ_[p]) ↔ p ∣ x.appr (n + 1) := by
      simpa using pow_p_dvd_natCast_iff (p := p) 1 (x.appr (n + 1))
    have hsub : (p : ℤ_[p]) ∣ x - (x.appr (n + 1) : ℤ_[p]) := by
      simpa using (pow_dvd_pow (p : ℤ_[p]) (by omega : 1 ≤ n + 1)).trans (dvd_sub_appr x (n + 1))
    rw [not_isUnit_iff_dvd, ← hp_nat]
    refine ⟨fun hk ↦ ?_, fun hx ↦ ?_⟩
    · have := dvd_add hsub hk; rwa [sub_add_cancel] at this
    · have := dvd_sub hx hsub; rwa [sub_sub_cancel] at this
  have hcast (n : ℕ) : ((x.appr (n + 1) : ℤ_[p]) + 1) = ((x.appr (n + 1) + 1 : ℕ) : ℤ_[p]) := by
    push_cast; rfl
  by_cases hx : IsUnit x
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hx).elim]
    have hstep (n : ℕ) : moritaGamma ((x.appr (n + 1) : ℤ_[p]) + 1) =
        -(x.appr (n + 1) : ℤ_[p]) * moritaGamma (x.appr (n + 1) : ℤ_[p]) := by
      rw [hcast, moritaGamma_natCast, moritaGamma_natCast,
        moritaSeq_succ_of_not_dvd (by rwa [hdvd_iff, not_not])]
      push_cast; ring
    refine tendsto_nhds_unique hlhs ?_
    simp_rw [hstep]
    exact hseq.neg.mul ((moritaGamma.continuous.tendsto x).comp hseq)
  · rw [ite_eq_right_iff.mpr fun h' ↦ (hx h').elim]
    have hstep (n : ℕ) : moritaGamma ((x.appr (n + 1) : ℤ_[p]) + 1) =
        -moritaGamma (x.appr (n + 1) : ℤ_[p]) := by
      rw [hcast, moritaGamma_natCast, moritaGamma_natCast,
        moritaSeq_succ_of_dvd ((hdvd_iff n).mpr hx), Int.cast_neg]
    refine tendsto_nhds_unique hlhs ?_
    simp_rw [hstep]
    exact ((moritaGamma.continuous.tendsto x).comp hseq).neg

/-- Functional equation at a unit `x : ℤ_[p]`: `moritaGamma (x + 1) = -x * moritaGamma x`. -/
theorem moritaGamma_add_one_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    moritaGamma (x + 1) = -x * moritaGamma x := by
  rw [moritaGamma_add_one, ite_eq_left_iff.mpr fun h' ↦ (h' hx).elim]

/-- Functional equation when `(p : ℤ_[p]) ∣ x`: `moritaGamma (x + 1) = -moritaGamma x`. -/
theorem moritaGamma_add_one_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    moritaGamma (x + 1) = -moritaGamma x := by
  rw [moritaGamma_add_one, ite_eq_right_iff.mpr fun h' ↦ (not_isUnit_iff_dvd.mpr hx h').elim]

/-- The canonical residue representative `R_p(x) ∈ {1, …, p}` congruent to `x` modulo `pℤ_[p]`. -/
noncomputable def moritaReflectionRep (x : ℤ_[p]) : ℕ := if x.appr 1 = 0 then p else x.appr 1

/-- Definitional unfolding of `PadicInt.moritaReflectionRep`. -/
theorem moritaReflectionRep_def (x : ℤ_[p]) :
    moritaReflectionRep x = if x.appr 1 = 0 then p else x.appr 1 := by rfl

/-- The representative `moritaReflectionRep x` is at least `1`. -/
theorem one_le_moritaReflectionRep (x : ℤ_[p]) : 1 ≤ moritaReflectionRep x := by
  have := hp.out.one_le; rw [moritaReflectionRep_def]; split_ifs <;> omega

/-- The representative `moritaReflectionRep x` is at most `p`. -/
theorem moritaReflectionRep_le (x : ℤ_[p]) : moritaReflectionRep x ≤ p := by
  have : x.appr 1 < p := by simpa using x.appr_lt 1
  rw [moritaReflectionRep_def]; split_ifs <;> omega

/-- `moritaReflectionRep x` is congruent to `x` modulo `pℤ_[p]`. -/
theorem dvd_sub_moritaReflectionRep (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x - (moritaReflectionRep x : ℤ_[p]) := by
  have happr : (p : ℤ_[p]) ∣ x - (x.appr 1 : ℤ_[p]) := by simpa using dvd_sub_appr x 1
  rw [moritaReflectionRep_def]
  split_ifs with h
  · rw [h, Nat.cast_zero, sub_zero] at happr
    exact dvd_sub happr dvd_rfl
  · exact happr

/-- `moritaReflectionRep` is locally constant, hence continuous onto discrete `ℕ`. -/
theorem continuous_moritaReflectionRep : Continuous (moritaReflectionRep (p := p)) :=
  Continuous.comp (g := fun k : ℕ ↦ if k = 0 then p else k)
    continuous_of_discreteTopology (continuous_appr 1)

private lemma moritaGamma_natCast_add_one_mul_sub (n : ℕ) :
    moritaGamma ((n + 1 : ℕ) : ℤ_[p]) * moritaGamma (1 - ((n + 1 : ℕ) : ℤ_[p])) =
      if p ∣ n then moritaGamma (n : ℤ_[p]) * moritaGamma (1 - (n : ℤ_[p]))
      else -(moritaGamma (n : ℤ_[p]) * moritaGamma (1 - (n : ℤ_[p]))) := by
  set x : ℤ_[p] := (n : ℤ_[p])
  rw [Nat.cast_add, Nat.cast_one, show 1 - (x + 1) = -x by ring]
  have hsub2 : 1 - x = -x + 1 := by ring
  by_cases h : p ∣ n
  · have hdvd : (p : ℤ_[p]) ∣ x := Nat.cast_dvd_cast h
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, moritaGamma_add_one_of_dvd hdvd, hsub2,
      moritaGamma_add_one_of_dvd (dvd_neg.mpr hdvd)]; ring
  · have hx : IsUnit x := isUnit_natCast_iff.mpr h
    rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim, moritaGamma_add_one_of_isUnit hx]
    have hneg : moritaGamma (1 - x) = x * moritaGamma (-x) := by
      rw [hsub2, moritaGamma_add_one_of_isUnit hx.neg, neg_neg]
    refine mul_left_cancel₀ hx.ne_zero ?_
    linear_combination x * moritaGamma x * hneg

private lemma moritaGamma_natCast_mul_one_sub_of_le {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) :
    moritaGamma (r : ℤ_[p]) * moritaGamma (1 - (r : ℤ_[p])) = (-1 : ℤ_[p]) ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr1; clear hr1
  induction k with
  | zero => simp
  | succ k ih =>
    have hndvd : ¬ p ∣ 1 + k := Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 1 + k < p)
    rw [← add_assoc, moritaGamma_natCast_add_one_mul_sub,
      ite_eq_right_iff.mpr fun h' ↦ (hndvd h').elim, ih (by omega), pow_succ]; ring

private lemma moritaGamma_natCast_mod_period_mul_one_sub {M : ℕ} (hM : p ∣ M)
    (h0 : moritaGamma (M : ℤ_[p]) * moritaGamma (1 - (M : ℤ_[p])) =
      moritaGamma (0 : ℤ_[p]) * moritaGamma (1 - (0 : ℤ_[p]))) (n : ℕ) :
    moritaGamma (n : ℤ_[p]) * moritaGamma (1 - (n : ℤ_[p])) =
      moritaGamma ((n % M : ℕ) : ℤ_[p]) * moritaGamma (1 - ((n % M : ℕ) : ℤ_[p])) := by
  have hstep : ∀ k : ℕ,
      moritaGamma ((k + M : ℕ) : ℤ_[p]) * moritaGamma (1 - ((k + M : ℕ) : ℤ_[p])) =
        moritaGamma (k : ℤ_[p]) * moritaGamma (1 - (k : ℤ_[p])) := fun k ↦ by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hdvd : p ∣ k + M ↔ p ∣ k := by rw [add_comm]; exact Nat.dvd_add_right hM
      rw [show k + 1 + M = (k + M) + 1 by omega, moritaGamma_natCast_add_one_mul_sub,
        moritaGamma_natCast_add_one_mul_sub, ih]
      by_cases h : p ∣ k <;> simp [h, hdvd]
  have hmul : ∀ q r : ℕ,
      moritaGamma ((r + q * M : ℕ) : ℤ_[p]) * moritaGamma (1 - ((r + q * M : ℕ) : ℤ_[p])) =
        moritaGamma (r : ℤ_[p]) * moritaGamma (1 - (r : ℤ_[p])) := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show r + (q + 1) * M = (r + q * M) + M by ring, hstep, ih]
  conv_lhs => rw [← Nat.mod_add_div' n M]
  exact hmul (n / M) (n % M)

/-- **Euler--Morita reflection formula (odd prime `p`)**: for any odd prime `p` and `x : ℤ_[p]`,
`moritaGamma x * moritaGamma (1 - x) = (-1) ^ moritaReflectionRep x`. -/
theorem moritaGamma_mul_one_sub (hp2 : p ≠ 2) (x : ℤ_[p]) :
    moritaGamma x * moritaGamma (1 - x) = (-1 : ℤ_[p]) ^ moritaReflectionRep x := by
  have hlhs : Continuous (fun z : ℤ_[p] ↦ moritaGamma z * moritaGamma (1 - z)) :=
    moritaGamma.continuous.mul (moritaGamma.continuous.comp (continuous_const.sub continuous_id))
  refine congrFun (denseRange_natCast.equalizer hlhs
    (Continuous.comp (g := fun k : ℕ ↦ (-1 : ℤ_[p]) ^ k) continuous_of_discreteTopology
      continuous_moritaReflectionRep) (funext fun n ↦ ?_)) x
  dsimp only [Function.comp_apply, moritaReflectionRep]
  have hodd : Odd p := hp.out.eq_two_or_odd'.resolve_left hp2
  rw [moritaGamma_natCast_mod_period_mul_one_sub dvd_rfl (by
    rw [moritaGamma_natCast_mul_one_sub_of_le hp.out.one_le le_rfl, hodd.neg_one_pow]; simp) n,
    appr_natCast, pow_one]
  by_cases hmod : n % p = 0
  · rw [hmod, ite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim, hodd.neg_one_pow]; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (hmod h').elim]
    exact moritaGamma_natCast_mul_one_sub_of_le (by omega) (Nat.mod_lt n hp.out.pos).le

/-- **Euler--Morita reflection formula (`p = 2`)**: for every `x : ℤ_[2]`,
`moritaGamma x * moritaGamma (1 - x)` equals `-1` if `x.appr 2 < 2` (i.e. `x.appr 2 ∈ {0, 1}`)
and `1` if `2 ≤ x.appr 2` (i.e. `x.appr 2 ∈ {2, 3}`). -/
theorem moritaGamma_two_mul_one_sub (x : ℤ_[2]) :
    moritaGamma (p := 2) x * moritaGamma (p := 2) (1 - x) = if x.appr 2 < 2 then -1 else 1 := by
  have hlhs : Continuous (fun z : ℤ_[2] ↦ moritaGamma z * moritaGamma (1 - z)) :=
    moritaGamma.continuous.mul (moritaGamma.continuous.comp (continuous_const.sub continuous_id))
  refine congrFun (denseRange_natCast.equalizer hlhs
    (Continuous.comp (g := fun k : ℕ ↦ if k < 2 then (-1 : ℤ_[2]) else 1)
      continuous_of_discreteTopology (continuous_appr 2)) (funext fun n ↦ ?_)) x
  dsimp only [Function.comp_apply]
  have h0 : moritaGamma ((0 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((0 : ℕ) : ℤ_[2])) = -1 := by simp
  have h1 : moritaGamma ((1 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((1 : ℕ) : ℤ_[2])) = -1 := by
    have h := moritaGamma_natCast_add_one_mul_sub (p := 2) 0
    rwa [ite_eq_left_iff.mpr fun hn ↦ (hn (dvd_zero 2)).elim, h0] at h
  have h2 : moritaGamma ((2 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((2 : ℕ) : ℤ_[2])) = 1 := by
    have h := moritaGamma_natCast_add_one_mul_sub (p := 2) 1
    rwa [ite_eq_right_iff.mpr fun hn ↦ ((by decide : ¬ 2 ∣ 1) hn).elim, h1, neg_neg] at h
  have h3 : moritaGamma ((3 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((3 : ℕ) : ℤ_[2])) = 1 := by
    have h := moritaGamma_natCast_add_one_mul_sub (p := 2) 2
    rwa [ite_eq_left_iff.mpr fun hn ↦ (hn (dvd_refl 2)).elim, h2] at h
  have h4 : moritaGamma ((4 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((4 : ℕ) : ℤ_[2])) = -1 := by
    have h := moritaGamma_natCast_add_one_mul_sub (p := 2) 3
    rwa [ite_eq_right_iff.mpr fun hn ↦ ((by decide : ¬ 2 ∣ 3) hn).elim, h3] at h
  have h40 : moritaGamma ((4 : ℕ) : ℤ_[2]) * moritaGamma (1 - ((4 : ℕ) : ℤ_[2])) =
      moritaGamma (0 : ℤ_[2]) * moritaGamma (1 - (0 : ℤ_[2])) := by rw [h4]; simp
  rw [moritaGamma_natCast_mod_period_mul_one_sub (p := 2) (M := 4) (by decide) h40 n,
    appr_natCast, show (2 : ℕ) ^ 2 = 4 by rfl]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;> rw [h]
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

/-- Explicit set-membership characterization of the `p = 2` reflection formula for
`x.appr 2 ∈ ({0, 1} : Set ℕ)` versus `x.appr 2 ∈ ({2, 3} : Set ℕ)`. -/
theorem moritaGamma_two_mul_one_sub_mem (x : ℤ_[2]) :
    (x.appr 2 ∈ ({0, 1} : Set ℕ) ↔ x.appr 2 < 2) ∧
    (x.appr 2 ∈ ({2, 3} : Set ℕ) ↔ ¬ x.appr 2 < 2) ∧
    (x.appr 2 ∈ ({0, 1} : Set ℕ) →
      moritaGamma (p := 2) x * moritaGamma (p := 2) (1 - x) = -1) ∧
    (x.appr 2 ∈ ({2, 3} : Set ℕ) →
      moritaGamma (p := 2) x * moritaGamma (p := 2) (1 - x) = 1) := by
  have hlt : x.appr 2 < 4 := by simpa using x.appr_lt 2
  rw [moritaGamma_two_mul_one_sub]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rintro (h | h) <;> simp [h]
  · rintro (h | h) <;> simp [h]

end Prime

end PadicInt

end
