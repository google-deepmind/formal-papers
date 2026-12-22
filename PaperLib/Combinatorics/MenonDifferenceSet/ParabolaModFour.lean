module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.Cyclotomic.PrimePowerNorm
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# One-Dimensional Projection Obstruction and Mod-4/Mod-8 Case-(B) Parity Analysis

This module establishes the prime-order one-dimensional projection autocorrelation obstruction
`Finset.not_exists_zero_proj_autocorr_prime` together with the mod-8 line-projection parity and
mod-4 autocorrelation identities for the Case-(B) parabolic configuration on
`ZMod p × ZMod p` (`p ≥ 5` prime). All proofs use standard Lean axioms.

## Main declarations

- `Finset.not_exists_zero_proj_autocorr_prime`: no integer function on `ZMod p` (`p ≥ 5` prime)
  with `a 0 ∈ {1, -1}`, `|∑ u, a u| = p`, and flat autocorrelation
  `∑ u, a u * a (u - g) = p^2 δ_{g,0}` exists.
- `Finset.CaseBParabola.lineCount`, `Finset.CaseBParabola.abs_sum_A_eq`,
  `Finset.CaseBParabola.false_of_rowSum_C_eq_zero`,
  `Finset.CaseBParabola.false_of_colSum_C_eq_zero`,
  `Finset.CaseBParabola.c_lineProj_mod8`, and `Finset.CaseBParabola.autocorr_C_mod4`.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. One-Dimensional Projection Obstruction -/

private lemma zmod_pow_add_c {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add]
  have hmod : ∀ k : ℕ, ζ ^ (k % n) = ζ ^ k := fun k ↦ by
    conv_rhs => rw [← Nat.div_add_mod k n]
    rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hmod, pow_add]

private lemma star_pow_zmod_c {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a : ZMod n) :
    star (ζ ^ a.val) = ζ ^ (-a).val := by
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.pos n).ne').mp
      (by rw [← norm_pow, hζ, norm_one])
  have hmul : ζ * star ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have h1 : ζ ^ a.val * star (ζ ^ a.val) = 1 := by rw [star_pow, ← mul_pow, hmul, one_pow]
  have h2 : ζ ^ a.val * ζ ^ (-a).val = 1 := by
    rw [← zmod_pow_add_c hζ, add_neg_cancel, ZMod.val_zero, pow_zero]
  exact mul_left_cancel₀ (fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h2)) (h1.trans h2.symm)

private lemma normSq_charSum_eq_of_autocorr {p : ℕ} [NeZero p] (a : ZMod p → ℤ)
    (hauto : ∀ g : ZMod p, ∑ u : ZMod p, a u * a (u - g) = if g = 0 then (p : ℤ) ^ 2 else 0)
    {ζ : ℂ} (hζ : ζ ^ p = 1) :
    ‖∑ u : ZMod p, (a u : ℂ) * ζ ^ u.val‖ ^ 2 = (p : ℝ) ^ 2 := by
  set z : ℂ := ∑ u : ZMod p, (a u : ℂ) * ζ ^ u.val
  have hprod : z * star z = ((p : ℂ) ^ 2) := by
    rw [show star z = ∑ v : ZMod p, (a v : ℂ) * ζ ^ (-v).val by
      simp [z, star_sum, star_mul', star_pow_zmod_c hζ], sum_mul_sum]
    have hstep :
        ∑ u : ZMod p, ∑ v : ZMod p, ((a u : ℂ) * ζ ^ u.val) * ((a v : ℂ) * ζ ^ (-v).val) =
        ∑ u : ZMod p, ∑ g : ZMod p, ((a u * a (u - g) : ℤ) : ℂ) * ζ ^ g.val :=
      sum_congr rfl fun u _ ↦ Fintype.sum_equiv (Equiv.subLeft u) _ _ fun v ↦ by
        change ((a u : ℂ) * ζ ^ u.val) * ((a v : ℂ) * ζ ^ (-v).val) =
          ((a u * a (u - (u - v)) : ℤ) : ℂ) * ζ ^ (u - v).val
        rw [sub_sub_cancel, Int.cast_mul, sub_eq_add_neg, zmod_pow_add_c hζ]; ring
    rw [hstep, sum_comm, sum_congr rfl fun g _ ↦ show
        ∑ u : ZMod p, ((a u * a (u - g) : ℤ) : ℂ) * ζ ^ g.val =
          (if g = 0 then (p : ℂ) ^ 2 else 0) * ζ ^ g.val by
        rw [← sum_mul, ← Int.cast_sum, hauto g]; split_ifs <;> simp]
    simp
  have hcast : ((‖z‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) ^ 2 : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_comm, ← Complex.star_def, hprod]; simp
  exact_mod_cast hcast

/-- For any prime `p ≥ 5`, there is no function `a : ZMod p → ℤ` with `a 0 ∈ {1, -1}`,
`|∑ u, a u| = p`, and flat autocorrelation `∑ u, a u * a (u - g) = p ^ 2 * δ_{g, 0}`. -/
theorem not_exists_zero_proj_autocorr_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [NeZero p]
    (a : ZMod p → ℤ) (ha0 : a 0 = 1 ∨ a 0 = -1)
    (hsum : |∑ u : ZMod p, a u| = (p : ℤ))
    (hauto : ∀ g : ZMod p,
      ∑ u : ZMod p, a u * a (u - g) = if g = 0 then (p : ℤ) ^ 2 else 0) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have he_val : ∀ x : ZMod (p ^ 1), (e x).val = x.val := fun x ↦ by
    rw [show e x = (x.val : ZMod p) by rw [← map_natCast e x.val, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by simpa [pow_one] using ZMod.val_lt x)]
  have hsum_eq : ∀ ζ : ℂ, ∑ x : ZMod (p ^ 1), (a (e x) : ℂ) * ζ ^ x.val =
      ∑ u : ZMod p, (a u : ℂ) * ζ ^ u.val := fun ζ ↦
    Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by
      change (a (e x) : ℂ) * ζ ^ x.val = (a (e x) : ℂ) * ζ ^ (e x).val; rw [he_val]
  obtain ⟨ε, j, hε, hchar⟩ :=
    PaperLib.Cyclotomic.exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq
      Nat.one_pos (fun x ↦ a (e x)) fun ζ hζ ↦ by
      rw [hsum_eq]
      exact normSq_charSum_eq_of_autocorr a hauto (by simpa [pow_one] using hζ.pow_eq_one)
  have heval := PaperLib.Cyclotomic.zmod_prime_eval_of_charSum_eq
    a (∑ u : ZMod p, a u) (ε * p) (e j) rfl
    (fun ζ hζ ↦ by rw [← hsum_eq, he_val]; simpa using hchar ζ (by simpa [pow_one] using hζ)) 0
  have hS : ∑ u : ZMod p, a u = (p : ℤ) ∨ ∑ u : ZMod p, a u = -(p : ℤ) :=
    (abs_eq (by positivity)).mp hsum
  by_cases hj : (0 : ZMod p) = e j <;>
    [rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h] at heval;
     rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at heval] <;>
    (rcases hS with hS | hS <;> rcases hε with rfl | rfl <;> rcases ha0 with ha0 | ha0 <;>
      rw [hS, ha0] at heval <;> nlinarith)

namespace CaseBParabola

/-! ### 2. Quadratic-Residue and Counting Helpers on `ZMod p` -/

/-- Helper `zmod2_add_self` for the Case-(B) parabolic autocorrelation analysis. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

/-- Helper `zmod2_add_three` for the Case-(B) parabolic autocorrelation analysis. -/
theorem zmod2_add_three (x : ZMod 2) : x + (x + x) = x := by revert x; decide

/-- Helper `zmod2_triple_ite` for the Case-(B) parabolic autocorrelation analysis. -/
theorem zmod2_triple_ite (a b : ZMod 2) (p₁ p₂ p₃ : Prop)
    [Decidable p₁] [Decidable p₂] [Decidable p₃] (h : ¬ (p₁ ↔ (p₂ ↔ p₃))) :
    (if p₁ then a else b) + (if p₂ then a else b) + (if p₃ then a else b) = b := by
  have haab : ∀ x y : ZMod 2, x + x + y = y := by decide
  have haba : ∀ x y : ZMod 2, x + y + x = y := by decide
  have hbaa : ∀ x y : ZMod 2, y + x + x = y := by decide
  have hbbb : ∀ y : ZMod 2, y + y + y = y := by decide
  by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h3 : p₃ <;>
    simp only [h1, h2, h3, ↓reduceIte] at h ⊢
  · exact absurd (by tauto) h
  · exact haab a b
  · exact haba a b
  · exact absurd (by tauto) h
  · exact hbaa a b
  · exact absurd (by tauto) h
  · exact absurd (by tauto) h
  · exact hbbb b

/-- Helper `two_ne_zero_zmod` for the Case-(B) parabolic autocorrelation analysis. -/
theorem two_ne_zero_zmod {p : ℕ} (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega

/-- Helper `four_ne_zero_zmod` for the Case-(B) parabolic autocorrelation analysis. -/
theorem four_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (4 : ZMod p) = 2 * 2 by ring]
  exact mul_ne_zero (two_ne_zero_zmod hp5) (two_ne_zero_zmod hp5)

/-- Helper `sq_eq_zero_zmod` for the Case-(B) parabolic autocorrelation analysis. -/
theorem sq_eq_zero_zmod {p : ℕ} (hp : p.Prime) {a : ZMod p} (h : a ^ 2 = 0) : a = 0 := by
  have : Fact p.Prime := ⟨hp⟩; rw [sq] at h; exact mul_self_eq_zero.mp h

/-- Helper `sq_add_sq_ne_zero_of_mod4_eq_three` for the Case-(B) parabolic
autocorrelation analysis. -/
theorem sq_add_sq_ne_zero_of_mod4_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {a b : ZMod p} (ha : a ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := fun h0 ↦ by
  have : Fact p.Prime := ⟨hp⟩
  refine (ZMod.exists_sq_eq_neg_one_iff.mp ⟨b * a⁻¹, ?_⟩) hp3
  rw [← sq, mul_pow, inv_pow, eq_neg_of_add_eq_zero_right h0, neg_mul,
    mul_inv_cancel₀ (pow_ne_zero 2 ha)]

/-- Helper `sq_eq_sq_units_iff` for the Case-(B) parabolic autocorrelation analysis. -/
theorem sq_eq_sq_units_iff {p : ℕ} (hp : p.Prime) (u v : (ZMod p)ˣ) :
    u ^ 2 = v ^ 2 ↔ u = v ∨ u = -v := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hv := congrArg Units.val h; simp only [Units.val_pow_eq_pow_val] at hv
  rcases mul_eq_zero.mp (show ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) + (v : ZMod p)) = 0 by
    linear_combination hv) with h1 | h1
  · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
  · exact Or.inr (Units.ext (by simp only [Units.val_neg]; exact eq_neg_of_add_eq_zero_left h1))

/-- Helper `unit_ne_neg` for the Case-(B) parabolic autocorrelation analysis. -/
theorem unit_ne_neg {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (u : (ZMod p)ˣ) :
    u ≠ -u := fun h ↦ by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := congrArg Units.val h; simp only [Units.val_neg] at h1
  exact two_ne_zero_zmod hp5 ((mul_eq_zero.mp (show (2 : ZMod p) * (u : ZMod p) = 0 by
    linear_combination h1)).resolve_right u.ne_zero)

/-- Helper `isSquare_zmod_unit_mul_iff` for the Case-(B) parabolic autocorrelation analysis. -/
theorem isSquare_zmod_unit_mul_iff {p : ℕ} (hp : p.Prime) [NeZero p] (a b : (ZMod p)ˣ) :
    IsSquare ((a : ZMod p) * (b : ZMod p)) ↔ (IsSquare (a : ZMod p) ↔ IsSquare (b : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero a.ne_zero b.ne_zero),
    ← quadraticChar_one_iff_isSquare a.ne_zero, ← quadraticChar_one_iff_isSquare b.ne_zero,
    map_mul]
  rcases quadraticChar_dichotomy a.ne_zero with ha | ha <;>
    rcases quadraticChar_dichotomy b.ne_zero with hb | hb <;> simp [ha, hb]

/-- Helper `card_unit_squares` for the Case-(B) parabolic autocorrelation analysis. -/
theorem card_unit_squares {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [NeZero p]
    [DecidablePred fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)] :
    #((Finset.univ : Finset (ZMod p)ˣ).filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)) =
      (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set Q : Finset (ZMod p)ˣ := Finset.univ.filter fun u : (ZMod p)ˣ ↦ IsSquare (u : ZMod p)
  have h2Q : 2 * #Q = Fintype.card (ZMod p)ˣ := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod p)ˣ), x ^ 2 ∈ Q := fun x _ ↦
      mem_filter.mpr ⟨mem_univ _, by rw [Units.val_pow_eq_pow_val]; exact ⟨_, sq _⟩⟩
    have hfib : ∀ u ∈ Q, #((Finset.univ : Finset (ZMod p)ˣ).filter fun x ↦ x ^ 2 = u) = 2 := by
      intro u hu; rcases (mem_filter.mp hu).2 with ⟨r, hr⟩
      let ru : (ZMod p)ˣ := Units.mk0 r fun h0 ↦ u.ne_zero (by rw [hr, h0, mul_zero])
      have hru : ru ^ 2 = u := Units.ext (by simp [ru, sq, hr])
      rw [show (Finset.univ : Finset (ZMod p)ˣ).filter (fun x ↦ x ^ 2 = u) = {ru, -ru} by
        ext x; simp [← hru, sq_eq_sq_units_iff hp], card_pair (unit_ne_neg hp hp5 ru)]
    have hcard := Finset.card_eq_sum_card_fiberwise (f := fun x : (ZMod p)ˣ ↦ x ^ 2) hmaps
    rw [card_univ] at hcard
    rw [hcard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h2Q; omega

/-- Helper `card_quad_roots_le_two` for the Case-(B) parabolic autocorrelation analysis. -/
theorem card_quad_roots_le_two {p : ℕ} (hp : p.Prime) [NeZero p] (c₁ c₂ : ZMod p) :
    #((Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ 2 + c₁ * x + c₂ = 0) ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set S := (Finset.univ : Finset (ZMod p)).filter fun x ↦ x ^ 2 + c₁ * x + c₂ = 0
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    refine (card_le_card (s := S) (t := {a, -a - c₁}) fun b hb ↦ ?_).trans card_le_two
    simp only [mem_insert, mem_singleton]
    rcases mul_eq_zero.mp (show (b - a) * (b + a + c₁) = 0 by
      linear_combination (mem_filter.mp hb).2 - (mem_filter.mp ha).2) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-! ### 3. Line Projections, Mod-8 Parity, and Mod-4 Autocorrelation -/

/-- Helper `lineCount` for the Case-(B) parabolic autocorrelation analysis. -/
def lineCount {p : ℕ} [NeZero p] (b : (ZMod p)ˣ → ZMod p) (pt : ZMod p × ZMod p) : ℕ :=
  #((Finset.univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
    pt.2 = (m : ZMod p) * pt.1 + b m)

/-- Definitional unfolding of `lineCount`. -/
@[simp] theorem lineCount_def {p : ℕ} [NeZero p] (b : (ZMod p)ˣ → ZMod p) (pt : ZMod p × ZMod p) :
    lineCount b pt = #((Finset.univ : Finset (ZMod p)ˣ).filter fun m : (ZMod p)ˣ ↦
      pt.2 = (m : ZMod p) * pt.1 + b m) := by rfl

/-- Helper `inE` for the Case-(B) parabolic autocorrelation analysis. -/
abbrev inE {p : ℕ} (pt : ZMod p × ZMod p) : Prop :=
  (pt.1 ≠ 0 ∧ pt.2 ≠ 0) ∨ pt = (0, 0)

/-- Helper `HasSuppA` for the Case-(B) parabolic autocorrelation analysis. -/
abbrev HasSuppA {p : ℕ} (A : ZMod p × ZMod p → ℤ) : Prop :=
  ∀ pt : ZMod p × ZMod p, (inE pt → A pt = 1 ∨ A pt = -1) ∧ (¬ inE pt → A pt = 0)

/-- Helper `HasSuppC` for the Case-(B) parabolic autocorrelation analysis. -/
abbrev HasSuppC {p : ℕ} [NeZero p] (b : (ZMod p)ˣ → ZMod p)
    (C : ZMod p × ZMod p → ℤ) : Prop :=
  ∀ pt : ZMod p × ZMod p,
    (lineCount b pt = 1 → C pt = 1 ∨ C pt = -1) ∧ (lineCount b pt ≠ 1 → C pt = 0)

/-- Helper `HasAutocorr` for the Case-(B) parabolic autocorrelation analysis. -/
abbrev HasAutocorr {p : ℕ} [NeZero p] (A C : ZMod p × ZMod p → ℤ) : Prop :=
  ∀ g : ZMod p × ZMod p,
    (∑ pt : ZMod p × ZMod p, A pt * A (pt - g)) +
      (∑ pt : ZMod p × ZMod p, C pt * C (pt - g)) = if g = 0 then (p : ℤ) ^ 2 else 0

/-- Helper `hasSuppA_swap` for the Case-(B) parabolic autocorrelation analysis. -/
theorem hasSuppA_swap {p : ℕ} {A : ZMod p × ZMod p → ℤ} (hA : HasSuppA A) :
    HasSuppA (fun pt ↦ A pt.swap) := fun ⟨x, y⟩ ↦ by
  have hiff : inE (x, y) ↔ inE (y, x) := by
    constructor <;> rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h2, h1⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr rfl
    · exact Or.inl ⟨h2, h1⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr rfl
  exact ⟨fun h ↦ (hA (y, x)).1 (hiff.mp h), fun h ↦ (hA (y, x)).2 (mt hiff.mpr h)⟩

/-- Helper `hasAutocorr_swap` for the Case-(B) parabolic autocorrelation analysis. -/
theorem hasAutocorr_swap {p : ℕ} [NeZero p] {A C : ZMod p × ZMod p → ℤ}
    (h : HasAutocorr A C) : HasAutocorr (fun pt ↦ A pt.swap) (fun pt ↦ C pt.swap) := fun g ↦ by
  have hs : ∀ f : ZMod p × ZMod p → ℤ,
      ∑ pt : ZMod p × ZMod p, f pt.swap * f (pt - g).swap =
        ∑ pt : ZMod p × ZMod p, f pt * f (pt - g.swap) := fun f ↦
    Fintype.sum_equiv (Equiv.prodComm (ZMod p) (ZMod p)) _ _ fun ⟨_, _⟩ ↦ rfl
  rw [hs A, hs C, h g.swap]
  have h0 : g.swap = 0 ↔ g = 0 := by cases g; simp [Prod.swap, and_comm]
  simp [h0]

private lemma sum_autocorr_snd {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℤ) (g₁ : ZMod p) :
    ∑ g₂ : ZMod p, ∑ pt : ZMod p × ZMod p, f pt * f (pt - (g₁, g₂)) =
      ∑ x : ZMod p, (∑ y : ZMod p, f (x, y)) * (∑ y : ZMod p, f (x - g₁, y)) := by
  calc ∑ g₂, ∑ pt, f pt * f (pt - (g₁, g₂))
      = ∑ g₂, ∑ x, ∑ y, f (x, y) * f (x - g₁, y - g₂) :=
        sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    _ = ∑ x, ∑ g₂, ∑ y, f (x, y) * f (x - g₁, y - g₂) := sum_comm
    _ = ∑ x, ∑ y, ∑ g₂, f (x, y) * f (x - g₁, y - g₂) := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x, ∑ y, ∑ y', f (x, y) * f (x - g₁, y') := sum_congr rfl fun _ _ ↦
        sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ ↦ rfl
    _ = _ := sum_congr rfl fun _ _ ↦ (sum_mul_sum _ _ _ _).symm

private lemma sum_autocorr_fst {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℤ) (g₂ : ZMod p) :
    ∑ g₁ : ZMod p, ∑ pt : ZMod p × ZMod p, f pt * f (pt - (g₁, g₂)) =
      ∑ y : ZMod p, (∑ x : ZMod p, f (x, y)) * (∑ x : ZMod p, f (x, y - g₂)) := by
  have h := sum_autocorr_snd (fun pt : ZMod p × ZMod p ↦ f pt.swap) g₂
  refine (sum_congr rfl fun g₁ _ ↦ ?_).trans h
  exact (Fintype.sum_equiv (Equiv.prodComm (ZMod p) (ZMod p)) _ _ fun ⟨_, _⟩ ↦ rfl).symm

private lemma int_sum_even_iff_even_card {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (P : ι → Prop) [DecidablePred P]
    (h1 : ∀ i ∈ s, P i → f i = 1 ∨ f i = -1) (h0 : ∀ i ∈ s, ¬ P i → f i = 0) :
    Even (∑ i ∈ s, f i) ↔ Even #(s.filter P) := by
  rw [Int.even_iff, Nat.even_iff]
  have hmod : (∑ i ∈ s, f i) % 2 = (#(s.filter P) : ℤ) % 2 := by
    rw [Finset.sum_int_mod, Finset.sum_congr rfl fun i hi ↦ show
        f i % 2 = if P i then (1 : ℤ) else 0 by
      by_cases hP : P i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]; rcases h1 i hi hP with h | h <;> simp [h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP, h0 i hi hP]; norm_num, Finset.sum_boole]
  omega

private lemma odd_sq_mod_eight {z : ℤ} (hz : Odd z) : z ^ 2 % 8 = 1 := by
  rcases hz with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (2 * (m + m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 := by ring
    omega
  · have : (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 := by ring
    omega

private lemma sum_sq_lineProj {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℤ) (m : ZMod p) :
    ∑ t : ZMod p, (∑ x : ZMod p, f (x, m * x + t)) ^ 2 =
      ∑ d : ZMod p, ∑ pt : ZMod p × ZMod p, f pt * f (pt - (d, m * d)) := by
  have h1 : ∑ t : ZMod p, (∑ x : ZMod p, f (x, m * x + t)) ^ 2 =
      ∑ d : ZMod p, ∑ t : ZMod p, ∑ x : ZMod p,
        f (x, m * x + t) * f ((x, m * x + t) - (d, m * d)) := by
    calc ∑ t : ZMod p, (∑ x : ZMod p, f (x, m * x + t)) ^ 2
        = ∑ t : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, f (x, m * x + t) * f (y, m * y + t) :=
          sum_congr rfl fun _ _ ↦ by rw [sq, sum_mul_sum]
      _ = ∑ t : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
            f (x, m * x + t) * f ((x, m * x + t) - (d, m * d)) :=
          sum_congr rfl fun t _ ↦ sum_congr rfl fun x _ ↦
            Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ congrArg (f (x, m * x + t) * f ·) (by
              change (y, m * y + t) = (x, m * x + t) - (x - y, m * (x - y))
              ext <;> dsimp <;> ring)
      _ = ∑ t : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
            f (x, m * x + t) * f ((x, m * x + t) - (d, m * d)) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = _ := sum_comm
  rw [h1]; refine sum_congr rfl fun d _ ↦ ?_
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun q ↦ (q.2, m * q.2 + q.1), invFun := fun pt ↦ (pt.2 - m * pt.1, pt.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; ring) }
  rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma sum_lineCount_on_line {p : ℕ} (hp : p.Prime) [NeZero p]
    (b : (ZMod p)ˣ → ZMod p) (m : (ZMod p)ˣ) (t : ZMod p) :
    ∑ x : ZMod p, lineCount b (x, (m : ZMod p) * x + t) = (p - 2) + if t = b m then p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show ∑ x : ZMod p, lineCount b (x, (m : ZMod p) * x + t) =
      ∑ k : (ZMod p)ˣ, #((Finset.univ : Finset (ZMod p)).filter fun x ↦
        (m : ZMod p) * x + t = (k : ZMod p) * x + b k) by
      simp_rw [lineCount, Finset.card_filter]; exact sum_comm,
    ← add_sum_erase _ _ (mem_univ m)]
  have hm_term : #((Finset.univ : Finset (ZMod p)).filter fun x ↦
      (m : ZMod p) * x + t = (m : ZMod p) * x + b m) = (if t = b m then p else 0 : ℕ) := by
    by_cases ht : t = b m <;> simp [ht, ZMod.card]
  have hother : ∀ k ∈ (Finset.univ : Finset (ZMod p)ˣ).erase m,
      #((Finset.univ : Finset (ZMod p)).filter fun x ↦
        (m : ZMod p) * x + t = (k : ZMod p) * x + b k) = 1 := fun k hk ↦ by
    have hne : (m : ZMod p) - (k : ZMod p) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ (mem_erase.mp hk).1 (Units.ext h).symm
    rw [show (Finset.univ.filter fun x : ZMod p ↦
        (m : ZMod p) * x + t = (k : ZMod p) * x + b k) =
        {((m : ZMod p) - (k : ZMod p))⁻¹ * (b k - t)} by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hx ↦ by field_simp [hne]; linear_combination hx,
        fun hx ↦ by rw [hx]; field_simp [hne]; ring⟩, card_singleton]
  rw [hm_term, sum_congr rfl hother, sum_const, smul_eq_mul, mul_one,
    card_erase_of_mem (mem_univ m), card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]; omega

section CaseBSetup

variable {p : ℕ} [NeZero p] {b : (ZMod p)ˣ → ZMod p} {A C : ZMod p × ZMod p → ℤ}

/-- Helper `c_lineProj_mod8` for the Case-(B) parabolic autocorrelation analysis. -/
theorem c_lineProj_mod8 (hp : p.Prime) (hp5 : 5 ≤ p)
    (hno3 : ∀ pt : ZMod p × ZMod p, lineCount b pt ≤ 2)
    (hA_supp : HasSuppA A) (hC_supp : HasSuppC b C) (hautocorr : HasAutocorr A C)
    (m : (ZMod p)ˣ) :
    (p % 4 = 1 → ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m) = 0) ∧
    (p % 4 = 3 → ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m) = 2 ∨
      ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m) = -2) := by
  have : Fact p.Prime := ⟨hp⟩; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hsum_sq : (∑ t : ZMod p, (∑ x : ZMod p, A (x, (m : ZMod p) * x + t)) ^ 2) +
      (∑ t : ZMod p, (∑ x : ZMod p, C (x, (m : ZMod p) * x + t)) ^ 2) = (p : ℤ) ^ 2 := by
    rw [sum_sq_lineProj, sum_sq_lineProj, ← sum_add_distrib]
    simp_rw [show ∀ d : ZMod p, (∑ pt, A pt * A (pt - (d, (m : ZMod p) * d))) +
        (∑ pt, C pt * C (pt - (d, (m : ZMod p) * d))) = if d = 0 then (p : ℤ) ^ 2 else 0 from
      fun d ↦ by rw [hautocorr (d, (m : ZMod p) * d)]; by_cases hd : d = 0 <;> simp [hd]]
    simp
  have hA_odd : ∀ t : ZMod p, Odd (∑ x : ZMod p, A (x, (m : ZMod p) * x + t)) := fun t ↦ by
    rw [← Int.not_even_iff_odd, int_sum_even_iff_even_card Finset.univ
      (fun x ↦ A (x, (m : ZMod p) * x + t)) (fun x ↦ inE (x, (m : ZMod p) * x + t))
      (fun x _ h ↦ (hA_supp _).1 h) (fun x _ h ↦ (hA_supp _).2 h)]
    by_cases ht : t = 0
    · subst ht
      rw [show (Finset.univ.filter fun x : ZMod p ↦ inE (x, (m : ZMod p) * x + 0)) =
          Finset.univ by
        ext x; simp only [mem_filter, mem_univ, true_and, iff_true, add_zero, inE]
        by_cases hx : x = 0; · exact Or.inr (by simp [hx])
        · exact Or.inl ⟨hx, mul_ne_zero m.ne_zero hx⟩, card_univ, ZMod.card]
      exact Nat.not_even_iff_odd.mpr hp_odd
    · let x₀ : ZMod p := -((m : ZMod p)⁻¹ * t)
      have hx₀ : x₀ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero m.ne_zero) ht)
      rw [show (Finset.univ.filter fun x : ZMod p ↦ inE (x, (m : ZMod p) * x + t)) =
          (Finset.univ.erase 0).erase x₀ by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, inE, Prod.mk.injEq]
        refine ⟨?_, fun ⟨hxx, hx⟩ ↦ Or.inl ⟨hx, fun hmx ↦ hxx (by
          dsimp only [x₀]; field_simp [m.ne_zero]; linear_combination hmx)⟩⟩
        rintro (⟨hx, hmx⟩ | ⟨rfl, ht0⟩)
        · exact ⟨fun hxx ↦ hmx (by rw [hxx]; dsimp only [x₀]; field_simp [m.ne_zero]; ring), hx⟩
        · rw [mul_zero, zero_add] at ht0; exact absurd ht0 ht,
        card_erase_of_mem (mem_erase.mpr ⟨hx₀, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, ZMod.card, Nat.even_iff]
      rcases hp_odd with ⟨k, hk⟩; omega
  have hA_mod8 : (∑ t : ZMod p, (∑ x : ZMod p, A (x, (m : ZMod p) * x + t)) ^ 2) % 8 =
      (p : ℤ) % 8 := by
    rw [Finset.sum_int_mod, sum_congr rfl fun t _ ↦ odd_sq_mod_eight (hA_odd t),
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hC_off_mod8 : (∑ t ∈ (Finset.univ : Finset (ZMod p)).erase (b m),
      (∑ x : ZMod p, C (x, (m : ZMod p) * x + t)) ^ 2) % 8 = ((p : ℤ) - 1) % 8 := by
    have hodd : ∀ t ∈ (Finset.univ : Finset (ZMod p)).erase (b m),
        (∑ x : ZMod p, C (x, (m : ZMod p) * x + t)) ^ 2 % 8 = 1 := fun t ht ↦ by
      refine odd_sq_mod_eight ?_
      rw [← Int.not_even_iff_odd, int_sum_even_iff_even_card Finset.univ
        (fun x ↦ C (x, (m : ZMod p) * x + t)) (fun x ↦ lineCount b (x, (m : ZMod p) * x + t) = 1)
        (fun x _ h ↦ (hC_supp _).1 h) (fun x _ h ↦ (hC_supp _).2 h)]
      have hsum_lc := sum_lineCount_on_line hp b m t
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp ht).1, add_zero] at hsum_lc
      have hpar : (∑ x : ZMod p, lineCount b (x, (m : ZMod p) * x + t)) % 2 =
          #((Finset.univ : Finset (ZMod p)).filter fun x ↦
            lineCount b (x, (m : ZMod p) * x + t) = 1) % 2 := by
        rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
        congr 1; refine sum_congr rfl fun x _ ↦ ?_
        have := hno3 (x, (m : ZMod p) * x + t); split_ifs <;> omega
      rw [hsum_lc] at hpar; rcases hp_odd with ⟨k, hk⟩; rw [Nat.even_iff]; omega
    rw [Finset.sum_int_mod, sum_congr rfl hodd, sum_const, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card, nsmul_eq_mul, mul_one, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
  set cm : ℤ := ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m)
  have hcm_vals : cm = 2 ∨ cm = 0 ∨ cm = -2 := by
    have hsum_lc := sum_lineCount_on_line hp b m (b m); simp only [↓reduceIte] at hsum_lc
    let S1 := (Finset.univ : Finset (ZMod p)).filter fun x ↦
      lineCount b (x, (m : ZMod p) * x + b m) = 1
    have hcard_S1 : #S1 = 2 := by
      have hpt : ∀ x : ZMod p, lineCount b (x, (m : ZMod p) * x + b m) =
          if lineCount b (x, (m : ZMod p) * x + b m) = 1 then 1 else 2 := fun x ↦ by
        have h1 : 1 ≤ lineCount b (x, (m : ZMod p) * x + b m) :=
          Finset.card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_univ m, rfl⟩⟩
        have h2 := hno3 (x, (m : ZMod p) * x + b m); split_ifs <;> omega
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun x ↦ lineCount b (x, (m : ZMod p) * x + b m) = 1)
      rw [card_univ, ZMod.card] at htot
      rw [Finset.sum_congr rfl fun x _ ↦ hpt x, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const, smul_eq_mul, mul_one, smul_eq_mul] at hsum_lc
      change #S1 + _ = p at htot; change #S1 + _ = _ at hsum_lc; omega
    obtain ⟨x₁, x₂, hne, hS1_eq⟩ := Finset.card_eq_two.mp hcard_S1
    have hx1 : x₁ ∈ S1 := hS1_eq.symm ▸ mem_insert_self x₁ {x₂}
    have hx2 : x₂ ∈ S1 := hS1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂)
    have hcm_eq : cm = C (x₁, (m : ZMod p) * x₁ + b m) + C (x₂, (m : ZMod p) * x₂ + b m) := by
      rw [show cm = ∑ x ∈ S1, C (x, (m : ZMod p) * x + b m) from
        (Finset.sum_subset (subset_univ S1) fun x _ hx ↦
          (hC_supp _).2 fun h1 ↦ hx (mem_filter.mpr ⟨mem_univ _, h1⟩)).symm, hS1_eq, sum_pair hne]
    rcases (hC_supp _).1 (mem_filter.mp hx1).2 with h1 | h1 <;>
      rcases (hC_supp _).1 (mem_filter.mp hx2).2 with h2 | h2 <;> rw [hcm_eq, h1, h2] <;> omega
  have hC_split : ∑ t : ZMod p, (∑ x : ZMod p, C (x, (m : ZMod p) * x + t)) ^ 2 =
      cm ^ 2 + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase (b m),
        (∑ x : ZMod p, C (x, (m : ZMod p) * x + t)) ^ 2 :=
    (add_sum_erase _ _ (mem_univ (b m))).symm
  have hp2_mod8 : ((p : ℤ) ^ 2) % 8 = 1 :=
    odd_sq_mod_eight (by rcases hp_odd with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩)
  have hcong : (2 * (p : ℤ) - 1 + cm ^ 2) % 8 = 1 := by
    have hstep := congrArg (· % 8) hsum_sq; rw [hC_split, hp2_mod8] at hstep; omega
  refine ⟨fun hp1 ↦ by rcases hcm_vals with h | h | h <;> rw [h] at hcong <;> omega,
    fun hp3 ↦ by rcases hcm_vals with h | h | h; · exact Or.inl h
                 · rw [h] at hcong; omega
                 · exact Or.inr h⟩

/-- Helper `abs_sum_A_eq` for the Case-(B) parabolic autocorrelation analysis. -/
theorem abs_sum_A_eq (hp : p.Prime) (hp5 : 5 ≤ p)
    (hno3 : ∀ pt : ZMod p × ZMod p, lineCount b pt ≤ 2)
    (hA_supp : HasSuppA A) (hC_supp : HasSuppC b C) (hautocorr : HasAutocorr A C) :
    |∑ pt : ZMod p × ZMod p, A pt| = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set aS : ℤ := ∑ pt : ZMod p × ZMod p, A pt; set cS : ℤ := ∑ pt : ZMod p × ZMod p, C pt
  have hsq_sum : aS ^ 2 + cS ^ 2 = (p : ℤ) ^ 2 := by
    have hsum_f : ∀ f : ZMod p × ZMod p → ℤ,
        ∑ g : ZMod p × ZMod p, ∑ pt : ZMod p × ZMod p, f pt * f (pt - g) =
          (∑ pt : ZMod p × ZMod p, f pt) ^ 2 := fun f ↦ by
      rw [sum_comm, sum_congr rfl fun pt _ ↦
        show ∑ g : ZMod p × ZMod p, f pt * f (pt - g) = ∑ g : ZMod p × ZMod p, f pt * f g from
          Fintype.sum_equiv (Equiv.subLeft pt) _ _ fun _ ↦ rfl, sq, sum_mul_sum]
    have htot := Finset.sum_congr rfl fun g (_ : g ∈ (Finset.univ : Finset (ZMod p × ZMod p))) ↦
      hautocorr g
    rw [sum_add_distrib, hsum_f A, hsum_f C] at htot; simpa [aS, cS] using htot
  have hcS_lines : cS = ∑ m : (ZMod p)ˣ, ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m) := by
    have hline : ∀ m : (ZMod p)ˣ, ∑ x : ZMod p, C (x, (m : ZMod p) * x + b m) =
        ∑ pt : ZMod p × ZMod p, if pt.2 = (m : ZMod p) * pt.1 + b m then C pt else 0 := fun m ↦ by
      rw [← sum_filter]
      exact Finset.sum_bij (fun x _ ↦ (x, (m : ZMod p) * x + b m))
        (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, rfl⟩) (fun _ _ _ _ h ↦ congrArg Prod.fst h)
        (fun pt hpt ↦ ⟨pt.1, mem_univ _, Prod.ext rfl (mem_filter.mp hpt).2.symm⟩) (fun _ _ ↦ rfl)
    simp_rw [hline]; rw [sum_comm]; refine sum_congr rfl fun pt _ ↦ ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    change C pt = (lineCount b pt : ℤ) * C pt
    by_cases h1 : lineCount b pt = 1; · rw [h1]; simp
    · rw [(hC_supp pt).2 h1, mul_zero]
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hcS_zero : cS = 0 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · rw [hcS_lines]
      exact Finset.sum_eq_zero fun m _ ↦
        (c_lineProj_mod8 hp hp5 hno3 hA_supp hC_supp hautocorr m).1 hp1
    · have hcS_even : Even cS := by
        rw [hcS_lines, Int.even_iff, Finset.sum_int_mod,
          sum_congr rfl fun (m : (ZMod p)ˣ) _ ↦
            show (∑ x : ZMod p, C (x, (m : ZMod p) * x + b m)) % 2 = 0 by
              rcases (c_lineProj_mod8 hp hp5 hno3 hA_supp hC_supp hautocorr m).2 hp3 with h | h <;>
                rw [h] <;> norm_num, sum_const_zero]
        norm_num
      have hpcS : (p : ℤ) ∣ cS := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; by_contra hcne
        have hmodp : (aS : ZMod p) ^ 2 + (cS : ZMod p) ^ 2 = 0 := by
          simpa [ZMod.natCast_self] using congrArg (Int.cast (R := ZMod p)) hsq_sum
        exact sq_add_sq_ne_zero_of_mod4_eq_three hp hp3 (b := (aS : ZMod p)) hcne
          (by rw [add_comm]; exact hmodp)
      obtain ⟨v, hv⟩ := hpcS
      have hp2a : (p : ℤ) ^ 2 ∣ aS ^ 2 :=
        ⟨1 - v ^ 2, by rw [hv] at hsq_sum; linear_combination hsq_sum⟩
      obtain ⟨u, hu⟩ : (p : ℤ) ∣ aS := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
        (dvd_trans ⟨(p : ℤ), sq _⟩ hp2a)
      have huv : u ^ 2 + v ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 (by omega : (p : ℤ) ≠ 0))
        (by rw [hu, hv] at hsq_sum; linear_combination hsq_sum)
      have hv_even : Even v := by
        rcases hcS_even with ⟨k, hk⟩; rw [hv] at hk
        rcases Int.even_or_odd v with hev | ⟨m, rfl⟩; · exact hev
        · have : ((p : ℤ) * (2 * m + 1)) % 2 = 1 := by
            rw [Int.mul_emod, show (p : ℤ) % 2 = 1 by omega]; omega
          omega
      rcases hv_even with ⟨k, rfl⟩; have hk0 : k = 0 := by nlinarith
      rw [hk0, add_zero, mul_zero] at hv; exact hv
  rw [hcS_zero] at hsq_sum
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show aS ^ 2 = (p : ℤ) ^ 2 by linear_combination hsq_sum) with
    h | h <;> rw [h]
  · exact abs_of_nonneg (by positivity)
  · rw [abs_neg]; exact abs_of_nonneg (by positivity)

/-- Helper `false_of_rowSum_C_eq_zero` for the Case-(B) parabolic autocorrelation analysis. -/
theorem false_of_rowSum_C_eq_zero (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA_supp : HasSuppA A) (hautocorr : HasAutocorr A C)
    (habsA : |∑ pt : ZMod p × ZMod p, A pt| = (p : ℤ))
    (hCrow : ∀ x : ZMod p, ∑ y : ZMod p, C (x, y) = 0) : False := by
  let a : ZMod p → ℤ := fun x ↦ ∑ y : ZMod p, A (x, y)
  have ha0 : a 0 = 1 ∨ a 0 = -1 := by
    rw [show a 0 = A (0, 0) by
      dsimp only [a]; rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
        Finset.sum_eq_zero fun y hy ↦ (hA_supp (0, y)).2 (by simp [inE, (mem_erase.mp hy).1]),
        add_zero]]
    exact (hA_supp (0, 0)).1 (Or.inr rfl)
  have hauto : ∀ g : ZMod p, ∑ u : ZMod p, a u * a (u - g) = if g = 0 then (p : ℤ) ^ 2 else 0 :=
    fun g ↦ by
      have htot := Finset.sum_congr rfl fun g₂ (_ : g₂ ∈ (Finset.univ : Finset (ZMod p))) ↦
        hautocorr (g, g₂)
      rw [sum_add_distrib, sum_autocorr_snd A g, sum_autocorr_snd C g,
        show ∑ x : ZMod p, (∑ y : ZMod p, C (x, y)) * (∑ y : ZMod p, C (x - g, y)) = 0 from
          Finset.sum_eq_zero fun x _ ↦ by rw [hCrow x, zero_mul], add_zero] at htot
      change ∑ x : ZMod p, (∑ y : ZMod p, A (x, y)) * (∑ y : ZMod p, A (x - g, y)) = _
      rw [htot]
      by_cases hg : g = 0; · subst hg; simp
      · simp only [hg, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hg]
  exact not_exists_zero_proj_autocorr_prime hp hp5 a ha0
    (by simpa only [a, Fintype.sum_prod_type] using habsA) hauto

/-- Helper `false_of_colSum_C_eq_zero` for the Case-(B) parabolic autocorrelation analysis. -/
theorem false_of_colSum_C_eq_zero (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA_supp : HasSuppA A) (hautocorr : HasAutocorr A C)
    (habsA : |∑ pt : ZMod p × ZMod p, A pt| = (p : ℤ))
    (hCcol : ∀ y : ZMod p, ∑ x : ZMod p, C (x, y) = 0) : False :=
  false_of_rowSum_C_eq_zero hp hp5 (hasSuppA_swap hA_supp) (hasAutocorr_swap hautocorr)
    (by rw [Fintype.sum_equiv (Equiv.prodComm (ZMod p) (ZMod p)) (fun pt ↦ A pt.swap) A
          fun _ ↦ rfl]; exact habsA) hCcol

private lemma autocorr_C_mod4_raw (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA_supp : HasSuppA A) (hautocorr : HasAutocorr A C) :
    ∃ ρ γ : ZMod p → ℤ, (∀ u, ρ u = 1 ∨ ρ u = -1) ∧ (∀ v, γ v = 1 ∨ γ v = -1) ∧
      (∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
        (∑ pt, C pt * C (pt - (g₁, g₂))) % 4 = (ρ g₁ * γ g₂) % 4) ∧
      (∀ g₂ : ZMod p, g₂ ≠ 0 →
        (∑ pt, C pt * C (pt - (0, g₂))) % 4 = (-((p - 1 : ℤ) * (p - 2)) + (1 - γ g₂)) % 4) ∧
      (∀ g₁ : ZMod p, g₁ ≠ 0 →
        (∑ pt, C pt * C (pt - (g₁, 0))) % 4 = (-((p - 1 : ℤ) * (p - 2)) + (1 - ρ g₁)) % 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let f : ZMod p × ZMod p → ℤ := fun pt ↦ if inE pt then (1 - A pt) / 2 else 0
  have hAf : ∀ pt : ZMod p × ZMod p, inE pt → A pt = 1 - 2 * f pt := fun pt hpt ↦ by
    simp only [f, hpt, ↓reduceIte]; rcases (hA_supp pt).1 hpt with h | h <;> rw [h] <;> omega
  let S : ZMod p × ZMod p → Finset (ZMod p × ZMod p) := fun g ↦
    Finset.univ.filter fun pt ↦ inE pt ∧ inE (pt - g)
  have hC_mod4_gen : ∀ g : ZMod p × ZMod p, g ≠ 0 →
      (∑ pt, C pt * C (pt - g)) % 4 =
        (-(#(S g) : ℤ) + 2 * ((∑ pt ∈ S g, f pt) + (∑ pt ∈ S (-g), f pt))) % 4 := fun g hg ↦ by
    have hCneg : ∑ pt, C pt * C (pt - g) = - ∑ pt, A pt * A (pt - g) := by
      have := hautocorr g; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg] at this
      linear_combination this
    have hAsupp : ∑ pt, A pt * A (pt - g) = ∑ pt ∈ S g, (1 - 2 * f pt) * (1 - 2 * f (pt - g)) := by
      rw [← sum_subset (subset_univ (S g)) fun pt _ hpt ↦ by
        simp only [S, mem_filter, mem_univ, true_and, not_and] at hpt
        by_cases h1 : inE pt; · rw [(hA_supp _).2 (hpt h1), mul_zero]
        · rw [(hA_supp _).2 h1, zero_mul]]
      exact sum_congr rfl fun pt hpt ↦ by
        rcases (mem_filter.mp hpt).2 with ⟨h1, h2⟩; rw [hAf _ h1, hAf _ h2]
    have hshift : ∑ pt ∈ S g, f (pt - g) = ∑ pt ∈ S (-g), f pt :=
      Finset.sum_bij (fun pt _ ↦ pt - g) (fun pt hpt ↦ by
          rcases (mem_filter.mp hpt).2 with ⟨h1, h2⟩
          exact mem_filter.mpr ⟨mem_univ _, h2, by simpa using h1⟩)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun pt hpt ↦ ⟨pt + g, mem_filter.mpr ⟨mem_univ _, by
          rcases (mem_filter.mp hpt).2 with ⟨h1, h2⟩
          exact ⟨by simpa [sub_neg_eq_add] using h2, by simpa using h1⟩⟩, add_sub_cancel_right _ _⟩)
        (fun _ _ ↦ rfl)
    have hmod_A : (∑ pt, A pt * A (pt - g)) % 4 =
        ((#(S g) : ℤ) + 2 * ((∑ pt ∈ S g, f pt) + (∑ pt ∈ S (-g), f pt))) % 4 := by
      rw [hAsupp, Finset.sum_int_mod,
        sum_congr rfl fun pt _ ↦ show ((1 - 2 * f pt) * (1 - 2 * f (pt - g))) % 4 =
          (1 + 2 * f pt + 2 * f (pt - g)) % 4 by
          have : (1 - 2 * f pt) * (1 - 2 * f (pt - g)) - (1 + 2 * f pt + 2 * f (pt - g)) =
              4 * (f pt * f (pt - g) - f pt - f (pt - g)) := by ring
          omega,
        ← Finset.sum_int_mod, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        ← mul_sum, ← mul_sum, hshift, add_assoc, ← mul_add]
    rw [hCneg]; omega
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hcardU : #U = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  let r : ZMod p → ℤ := fun u ↦ ∑ v ∈ U, f (u, v); let c : ZMod p → ℤ := fun v ↦ ∑ u ∈ U, f (u, v)
  let T : ℤ := ∑ u ∈ U, r u
  let ρ : ZMod p → ℤ := fun u ↦ if (r u + r (-u)) % 2 = 0 then 1 else -1
  let γ : ZMod p → ℤ := fun v ↦ if (c v + c (-v)) % 2 = 0 then 1 else -1
  have hS_off : ∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      #(S (g₁, g₂)) = (p - 2) * (p - 2) + 2 ∧
      ∑ pt ∈ S (g₁, g₂), f pt = T - r g₁ - c g₂ + 2 * f (g₁, g₂) + f (0, 0) :=
        fun g₁ g₂ hg₁ hg₂ ↦ by
    let P := U.erase g₁ ×ˢ U.erase g₂
    have hdisj : Disjoint P {(g₁, g₂), (0, 0)} := disjoint_right.mpr fun pt hpt hP ↦ by
      simp only [mem_insert, mem_singleton] at hpt
      simp only [P, mem_product, mem_erase, U, mem_univ, and_true] at hP
      rcases hpt with rfl | rfl; · exact hP.1.1 rfl
      · exact hP.1.2 rfl
    have hpair_ne : (g₁, g₂) ≠ (0, 0) := fun h ↦ hg₁ (congrArg Prod.fst h)
    have hSeq : S (g₁, g₂) = P ∪ {(g₁, g₂), (0, 0)} := by
      ext ⟨x, y⟩
      simp only [S, P, U, inE, mem_filter, mem_univ, true_and, mem_union, mem_product, mem_erase,
        and_true, mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_ne_zero]
      constructor
      · rintro ⟨⟨hx, hy⟩ | ⟨hx0, hy0⟩, ⟨hxg, hyg⟩ | ⟨hxg, hyg⟩⟩
        · exact Or.inl ⟨⟨hxg, hx⟩, ⟨hyg, hy⟩⟩
        · exact Or.inr (Or.inl ⟨sub_eq_zero.mp hxg, sub_eq_zero.mp hyg⟩)
        · exact Or.inr (Or.inr ⟨hx0, hy0⟩)
        · rw [hx0, zero_sub, neg_eq_zero] at hxg; exact absurd hxg hg₁
      · rintro (⟨⟨hxg, hx⟩, ⟨hyg, hy⟩⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨Or.inl ⟨hx, hy⟩, Or.inl ⟨hxg, hyg⟩⟩
        · exact ⟨Or.inl ⟨hx ▸ hg₁, hy ▸ hg₂⟩, Or.inr ⟨by rw [hx, sub_self], by rw [hy, sub_self]⟩⟩
        · exact ⟨Or.inr ⟨hx, hy⟩, Or.inl ⟨by rw [hx]; exact Ne.symm hg₁,
            by rw [hy]; exact Ne.symm hg₂⟩⟩
    have hcardP : #P = (p - 2) * (p - 2) := by
      rw [card_product, card_erase_of_mem (mem_erase.mpr ⟨hg₁, mem_univ _⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hg₂, mem_univ _⟩), hcardU, Nat.sub_sub]
    have hsumP : ∑ pt ∈ P, f pt = T - r g₁ - c g₂ + f (g₁, g₂) := by
      rw [sum_product, sum_congr rfl fun u _ ↦ show ∑ v ∈ U.erase g₂, f (u, v) = r u - f (u, g₂) by
        linear_combination add_sum_erase U (fun v ↦ f (u, v)) (mem_erase.mpr ⟨hg₂, mem_univ _⟩),
        sum_sub_distrib]
      linear_combination add_sum_erase U r (mem_erase.mpr ⟨hg₁, mem_univ _⟩) -
        add_sum_erase U (fun u ↦ f (u, g₂)) (mem_erase.mpr ⟨hg₁, mem_univ _⟩)
    exact ⟨by rw [hSeq, card_union_of_disjoint hdisj, hcardP, card_pair hpair_ne],
      by rw [hSeq, sum_union hdisj, hsumP, sum_pair hpair_ne]; ring⟩
  have hS_y : ∀ g₂ : ZMod p, g₂ ≠ 0 →
      #(S (0, g₂)) = (p - 1) * (p - 2) ∧ ∑ pt ∈ S (0, g₂), f pt = T - c g₂ := fun g₂ hg₂ ↦ by
    have hSeq : S (0, g₂) = U ×ˢ U.erase g₂ := by
      ext ⟨x, y⟩
      simp only [S, U, inE, mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true,
        Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_ne_zero]
      refine ⟨?_, fun ⟨hx, hyg, hy⟩ ↦ ⟨Or.inl ⟨hx, hy⟩, Or.inl ⟨by simpa using hx, hyg⟩⟩⟩
      rintro ⟨⟨hx, hy⟩ | ⟨hx0, hy0⟩, ⟨hxg, hyg⟩ | ⟨hx0', hy0'⟩⟩
      · exact ⟨hx, hyg, hy⟩
      · exact absurd (by simpa using hx0') hx
      · exact absurd hx0 (by simpa using hxg)
      · rw [hy0, zero_sub, neg_eq_zero] at hy0'; exact absurd hy0' hg₂
    rw [hSeq, card_product, card_erase_of_mem (mem_erase.mpr ⟨hg₂, mem_univ _⟩), hcardU,
      Nat.sub_sub, sum_product, sum_comm]
    refine ⟨rfl, ?_⟩
    change ∑ v ∈ U.erase g₂, c v = T - c g₂
    rw [show T = ∑ v ∈ U, c v from sum_comm]
    linear_combination add_sum_erase U c (mem_erase.mpr ⟨hg₂, mem_univ _⟩)
  have hS_x : ∀ g₁ : ZMod p, g₁ ≠ 0 →
      #(S (g₁, 0)) = (p - 2) * (p - 1) ∧ ∑ pt ∈ S (g₁, 0), f pt = T - r g₁ := fun g₁ hg₁ ↦ by
    have hSeq : S (g₁, 0) = U.erase g₁ ×ˢ U := by
      ext ⟨x, y⟩
      simp only [S, U, inE, mem_filter, mem_univ, true_and, mem_product, mem_erase, and_true,
        Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_ne_zero]
      refine ⟨?_, fun ⟨⟨hxg, hx⟩, hy⟩ ↦ ⟨Or.inl ⟨hx, hy⟩, Or.inl ⟨hxg, by simpa using hy⟩⟩⟩
      rintro ⟨⟨hx, hy⟩ | ⟨hx0, hy0⟩, ⟨hxg, hyg⟩ | ⟨hx0', hy0'⟩⟩
      · exact ⟨⟨hxg, hx⟩, hy⟩
      · exact absurd (by simpa using hy0') hy
      · exact absurd hy0 (by simpa using hyg)
      · rw [hx0, zero_sub, neg_eq_zero] at hx0'; exact absurd hx0' hg₁
    rw [hSeq, card_product, card_erase_of_mem (mem_erase.mpr ⟨hg₁, mem_univ _⟩), hcardU,
      Nat.sub_sub, sum_product]
    refine ⟨rfl, ?_⟩
    change ∑ u ∈ U.erase g₁, r u = T - r g₁
    linear_combination add_sum_erase U r (mem_erase.mpr ⟨hg₁, mem_univ _⟩)
  refine ⟨ρ, γ, fun u ↦ by dsimp only [ρ]; split_ifs <;> simp,
    fun v ↦ by dsimp only [γ]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · intro g₁ g₂ hg₁ hg₂
    rw [hC_mod4_gen (g₁, g₂) (fun h ↦ hg₁ (congrArg Prod.fst h))]
    have h1 := hS_off g₁ g₂ hg₁ hg₂
    have h2 := hS_off (-g₁) (-g₂) (neg_ne_zero.mpr hg₁) (neg_ne_zero.mpr hg₂)
    rw [show -(g₁, g₂) = (-g₁, -g₂) from rfl, h1.1, h1.2, h2.2]
    have hcard_mod : (((p - 2) * (p - 2) + 2 : ℕ) : ℤ) % 4 = 3 := by
      rw [show (((p - 2) * (p - 2) + 2 : ℕ) : ℤ) = ((p : ℤ) - 2) ^ 2 + 2 by
        push_cast [show 2 ≤ p by omega]; ring]
      have h1' : ((p : ℤ) - 2) ^ 2 % 4 = 1 := by
        rw [sq, Int.mul_emod]
        rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3 <;>
          [rw [show ((p : ℤ) - 2) % 4 = 3 by omega];
           rw [show ((p : ℤ) - 2) % 4 = 1 by omega]] <;> norm_num
      omega
    dsimp only [ρ, γ]; split_ifs <;> omega
  · intro g₂ hg₂
    rw [hC_mod4_gen (0, g₂) (fun h ↦ hg₂ (congrArg Prod.snd h))]
    have h1 := hS_y g₂ hg₂; have h2 := hS_y (-g₂) (neg_ne_zero.mpr hg₂)
    rw [show -((0 : ZMod p), g₂) = ((0 : ZMod p), -g₂) by ext <;> simp, h1.1, h1.2, h2.2,
      show (((p - 1) * (p - 2) : ℕ) : ℤ) = (p - 1 : ℤ) * (p - 2) by
        push_cast [show 2 ≤ p by omega, show 1 ≤ p by omega]; rfl]
    dsimp only [γ]; split_ifs <;> omega
  · intro g₁ hg₁
    rw [hC_mod4_gen (g₁, 0) (fun h ↦ hg₁ (congrArg Prod.fst h))]
    have h1 := hS_x g₁ hg₁; have h2 := hS_x (-g₁) (neg_ne_zero.mpr hg₁)
    rw [show -(g₁, (0 : ZMod p)) = (-g₁, (0 : ZMod p)) by ext <;> simp, h1.1, h1.2, h2.2,
      show (((p - 2) * (p - 1) : ℕ) : ℤ) = (p - 1 : ℤ) * (p - 2) by
        push_cast [show 2 ≤ p by omega, show 1 ≤ p by omega]; ring]
    dsimp only [ρ]; split_ifs <;> omega

/-- Helper `autocorr_C_mod4` for the Case-(B) parabolic autocorrelation analysis. -/
theorem autocorr_C_mod4 (hp : p.Prime) (hp5 : 5 ≤ p)
    (hno3 : ∀ pt : ZMod p × ZMod p, lineCount b pt ≤ 2)
    (hA_supp : HasSuppA A) (hC_supp : HasSuppC b C) (hautocorr : HasAutocorr A C) :
    (∀ g₁ g₂ : ZMod p, g₁ ≠ 0 → g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C pt * C (pt - (g₁, g₂))) % 4 = 1) ∧
    (∀ g₂ : ZMod p, g₂ ≠ 0 →
      (∑ pt : ZMod p × ZMod p, C pt * C (pt - (0, g₂))) % 4 =
        (-((p - 1 : ℤ) * (p - 2))) % 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨ρ, γ, hρ_pm, hγ_pm, hmod_off, hmod_y, hmod_x⟩ :=
    autocorr_C_mod4_raw hp hp5 hA_supp hautocorr
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hcardU : #U = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have heven_of_lc : ∀ (g : ZMod p → ZMod p × ZMod p),
      (∑ x : ZMod p, lineCount b (g x)) = p - 1 → Even (∑ x : ZMod p, C (g x)) := fun g hsum ↦ by
    rw [int_sum_even_iff_even_card Finset.univ (fun x ↦ C (g x)) (fun x ↦ lineCount b (g x) = 1)
      (fun _ _ h ↦ (hC_supp _).1 h) (fun _ _ h ↦ (hC_supp _).2 h)]
    have hpar : (∑ x : ZMod p, lineCount b (g x)) % 2 =
        #((Finset.univ : Finset (ZMod p)).filter fun x ↦ lineCount b (g x) = 1) % 2 := by
      rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
      congr 1; refine sum_congr rfl fun x _ ↦ ?_; have := hno3 (g x); split_ifs <;> omega
    rw [hsum] at hpar; rw [Nat.even_iff]; omega
  have hcol_even : ∀ v : ZMod p, Even (∑ u : ZMod p, C (u, v)) := fun v ↦ heven_of_lc (·, v) (by
    simp_rw [lineCount, Finset.card_filter]; rw [sum_comm]
    have h1 : ∀ m : (ZMod p)ˣ,
        #((Finset.univ : Finset (ZMod p)).filter fun u ↦ v = (m : ZMod p) * u + b m) = 1 :=
          fun m ↦ by
      rw [show (Finset.univ.filter fun u : ZMod p ↦ v = (m : ZMod p) * u + b m) =
          {(m : ZMod p)⁻¹ * (v - b m)} by
        ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hu ↦ by field_simp [m.ne_zero]; linear_combination -hu,
          fun hu ↦ by rw [hu]; field_simp [m.ne_zero]; ring⟩, card_singleton]
    simp_rw [← Finset.card_filter, h1, sum_const, card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hp, smul_eq_mul, mul_one])
  have hrow_even : ∀ u : ZMod p, Even (∑ v : ZMod p, C (u, v)) := fun u ↦ heven_of_lc (u, ·) (by
    simp_rw [lineCount, Finset.card_filter]; rw [sum_comm]
    simp only [← Finset.card_filter, Finset.filter_eq', mem_univ, ↓reduceIte, card_singleton,
      sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp, smul_eq_mul, mul_one])
  set R : ℤ := ∑ g₁ ∈ U, ρ g₁; set G : ℤ := ∑ g₂ ∈ U, γ g₂
  have hcol_cong : ∀ g₂ ∈ U, (-((p - 1 : ℤ) * (p - 2)) + 1 + γ g₂ * (R - 1)) % 4 = 0 :=
    fun g₂ hg₂ ↦ by
      have hg₂0 : g₂ ≠ 0 := (mem_erase.mp hg₂).1
      have hsum4 : (∑ g₁ : ZMod p, ∑ pt, C pt * C (pt - (g₁, g₂))) % 4 = 0 := by
        rw [sum_autocorr_fst C g₂, Finset.sum_int_mod, sum_congr rfl fun v _ ↦ by
          rcases hcol_even v with ⟨k₁, hk₁⟩; rcases hcol_even (v - g₂) with ⟨k₂, hk₂⟩
          rw [hk₁, hk₂]; exact Int.emod_eq_zero_of_dvd ⟨k₁ * k₂, by ring⟩, sum_const_zero]
        norm_num
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), Int.add_emod, hmod_y g₂ hg₂0,
        show (∑ g₁ ∈ U, ∑ pt, C pt * C (pt - (g₁, g₂))) % 4 = (R * γ g₂) % 4 by
          rw [Finset.sum_int_mod,
            sum_congr rfl fun g₁ hg₁ ↦ hmod_off g₁ g₂ (mem_erase.mp hg₁).1 hg₂0,
            ← Finset.sum_int_mod, ← sum_mul], ← Int.add_emod] at hsum4
      rwa [show -((p - 1 : ℤ) * (p - 2)) + 1 + γ g₂ * (R - 1) =
        (-((p - 1 : ℤ) * (p - 2)) + (1 - γ g₂)) + R * γ g₂ by ring]
  have hrow_cong : ∀ g₁ ∈ U, (-((p - 1 : ℤ) * (p - 2)) + 1 + ρ g₁ * (G - 1)) % 4 = 0 :=
    fun g₁ hg₁ ↦ by
      have hg₁0 : g₁ ≠ 0 := (mem_erase.mp hg₁).1
      have hsum4 : (∑ g₂ : ZMod p, ∑ pt, C pt * C (pt - (g₁, g₂))) % 4 = 0 := by
        rw [sum_autocorr_snd C g₁, Finset.sum_int_mod, sum_congr rfl fun u _ ↦ by
          rcases hrow_even u with ⟨k₁, hk₁⟩; rcases hrow_even (u - g₁) with ⟨k₂, hk₂⟩
          rw [hk₁, hk₂]; exact Int.emod_eq_zero_of_dvd ⟨k₁ * k₂, by ring⟩, sum_const_zero]
        norm_num
      rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), Int.add_emod, hmod_x g₁ hg₁0,
        show (∑ g₂ ∈ U, ∑ pt, C pt * C (pt - (g₁, g₂))) % 4 = (ρ g₁ * G) % 4 by
          rw [Finset.sum_int_mod,
            sum_congr rfl fun g₂ hg₂ ↦ hmod_off g₁ g₂ hg₁0 (mem_erase.mp hg₂).1,
            ← Finset.sum_int_mod, ← mul_sum], ← Int.add_emod] at hsum4
      rwa [show -((p - 1 : ℤ) * (p - 2)) + 1 + ρ g₁ * (G - 1) =
        (-((p - 1 : ℤ) * (p - 2)) + (1 - ρ g₁)) + ρ g₁ * G by ring]
  have h1U : (1 : ZMod p) ∈ U := mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
  have hR_even : R % 2 = 0 := by
    rw [Finset.sum_int_mod,
      sum_congr rfl fun g _ ↦ show ρ g % 2 = 1 by rcases hρ_pm g with h | h <;> rw [h] <;> norm_num,
      sum_const, hcardU, nsmul_eq_mul, mul_one]; omega
  have hG_even : G % 2 = 0 := by
    rw [Finset.sum_int_mod,
      sum_congr rfl fun g _ ↦ show γ g % 2 = 1 by rcases hγ_pm g with h | h <;> rw [h] <;> norm_num,
      sum_const, hcardU, nsmul_eq_mul, mul_one]; omega
  have hγ_const : ∀ g₂ ∈ U, γ g₂ = γ 1 := fun g₂ hg₂ ↦ by
    have h1 := hcol_cong g₂ hg₂; have h2 := hcol_cong 1 h1U
    rcases hγ_pm g₂ with h1' | h1' <;> rcases hγ_pm 1 with h2' | h2' <;>
      (rw [h1'] at h1; rw [h2'] at h2; rw [h1', h2']) <;> omega
  have hρ_const : ∀ g₁ ∈ U, ρ g₁ = ρ 1 := fun g₁ hg₁ ↦ by
    have h1 := hrow_cong g₁ hg₁; have h2 := hrow_cong 1 h1U
    rcases hρ_pm g₁ with h1' | h1' <;> rcases hρ_pm 1 with h2' | h2' <;>
      (rw [h1'] at h1; rw [h2'] at h2; rw [h1', h2']) <;> omega
  have hR_val : R = ((p : ℤ) - 1) * ρ 1 := by
    rw [show R = ∑ g₁ ∈ U, ρ 1 from sum_congr rfl hρ_const, sum_const, hcardU, nsmul_eq_mul,
      show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
  have hG_val : G = ((p : ℤ) - 1) * γ 1 := by
    rw [show G = ∑ g₂ ∈ U, γ 1 from sum_congr rfl hγ_const, sum_const, hcardU, nsmul_eq_mul,
      show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
  have hpmul : (p % 4 = 1 → ((p - 1 : ℤ) * (p - 2)) % 4 = 0) ∧
      (p % 4 = 3 → ((p - 1 : ℤ) * (p - 2)) % 4 = 2) :=
    ⟨fun hp1 ↦ by rw [Int.mul_emod, show (p - 1 : ℤ) % 4 = 0 by omega]; norm_num,
     fun hp3 ↦ by
      rw [Int.mul_emod, show (p - 1 : ℤ) % 4 = 2 by omega, show (p - 2 : ℤ) % 4 = 1 by omega]
      norm_num⟩
  have hγ1 : γ 1 = 1 := by
    have h := hcol_cong 1 h1U; rw [hR_val] at h
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · have := hpmul.1 hp1; rcases hρ_pm 1 with hρv | hρv <;> rcases hγ_pm 1 with hγv | hγv <;>
        (rw [hρv, hγv] at h; rw [hγv]) <;> omega
    · have := hpmul.2 hp3; rcases hρ_pm 1 with hρv | hρv <;> rcases hγ_pm 1 with hγv | hγv <;>
        (rw [hρv, hγv] at h; rw [hγv]) <;> omega
  have hρ1 : ρ 1 = 1 := by
    have h := hrow_cong 1 h1U; rw [hG_val, hγ1] at h
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · have := hpmul.1 hp1; rcases hρ_pm 1 with hρv | hρv <;> (rw [hρv] at h; rw [hρv]); omega
    · have := hpmul.2 hp3; rcases hρ_pm 1 with hρv | hρv <;> (rw [hρv] at h; rw [hρv]); omega
  refine ⟨fun g₁ g₂ hg₁ hg₂ ↦ ?_, fun g₂ hg₂ ↦ ?_⟩
  · rw [hmod_off g₁ g₂ hg₁ hg₂, hρ_const g₁ (mem_erase.mpr ⟨hg₁, mem_univ _⟩),
      hγ_const g₂ (mem_erase.mpr ⟨hg₂, mem_univ _⟩), hρ1, hγ1]; norm_num
  · rw [hmod_y g₂ hg₂, hγ_const g₂ (mem_erase.mpr ⟨hg₂, mem_univ _⟩), hγ1]; simp

end CaseBSetup


end CaseBParabola

end Finset
