module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
/-!
# Prime-Power Kloosterman Sums: Stationary Phase and Exact Evaluations

Elementary $p$-adic stationary-phase reduction, congruence vanishing criteria, evaluations modulo
$4$ and $8$, Hensel square-root lifting, and Salié's closed forms for `Int.kloostermanSum`.

## Main declarations
- `ZMod.stdExpChar_mul_of_mul_eq`, `ZMod.isUnit_intCast_prime_pow_of_not_dvd`,
  `ZMod.card_ker_unitsMap_prime_pow_sub`, `ZMod.card_fiber_unitsMap_prime_pow_sub`,
  `ZMod.exists_unit_mul_sq_eq_of_prime_pow`.
- `Int.kloostermanSum_prime_mul_prime_pow`, `Int.kloostermanSum_prime_mul_prime_pow_one_ne`,
  `Int.kloostermanSum_prime_pow_eq_zero_of_dvd_left`,
  `Int.kloostermanSum_prime_pow_eq_zero_of_dvd_right`.
- `Int.kloostermanSum_eq_sum_stationary`, `Int.kloostermanSum_prime_pow_eq_sum_stationary_cosets`,
  `Int.kloostermanSum_sq_modulus_eq_sum_lifts`,
  `Int.kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq`,
  `Int.kloostermanSum_prime_pow_eq_zero_of_not_exists_int_sq_modEq`,
  `Int.kloostermanSum_prime_pow_eq_zero_of_jacobiSym_eq_neg_one`,
  `Int.kloostermanSum_two_pow_eq_zero_of_emod_four_ne`,
  `Int.kloostermanSum_two_pow_eq_zero_of_mul_emod_eight_ne_one`.
- `Int.kloostermanSum_four_of_odd`, `Int.kloostermanSum_four_eq_of_odd`,
  `Int.norm_kloostermanSum_four_le`, `Int.kloostermanSum_eight_of_odd`,
  `Int.kloostermanSum_eight_eq_of_odd`, `Int.norm_kloostermanSum_eight_le`.
- `Int.quadUnit`, `Int.norm_gaussSum_quadraticChar_prime`, `Int.kloostermanSum_odd_prime_pow_even`,
  `Int.kloostermanSum_odd_prime_pow_even_eq_cos`,
  `Int.kloostermanSum_odd_prime_pow_even_of_unit_sq_half`, `Int.kloostermanSum_odd_prime_pow_odd`,
  `Int.kloostermanSum_odd_prime_pow_odd_eq_cos_of_mod_four_eq_one`,
  `Int.kloostermanSum_odd_prime_pow_odd_eq_sin_of_mod_four_eq_three`.
-/
public section
namespace ZMod
open Finset
/-- Scaling identity $\psi_c(d y) = \psi_q(y \bmod q)$ when $d q = c$ ($d, c \ge 1$). -/
theorem stdExpChar_mul_of_mul_eq {d q c : ℕ} [NeZero d] [NeZero c]
    (hdq : d * q = c) (y : ZMod c) :
    ZMod.stdExpChar c ((d : ZMod c) * y) = ZMod.stdExpChar q (y.cast : ZMod q) := by
  have hdvd : q ∣ c := ⟨d, by rw [← hdq, mul_comm]⟩
  rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.stdExpChar_natCast,
    ZMod.cast_natCast hdvd, ZMod.stdExpChar_natCast]
  congr 1
  have hcR : (c : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hdq.symm
  rw [hcR]; push_cast
  exact mul_div_mul_left (y.val : ℝ) (q : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne d))

/-- For prime $p$ and $p \nmid a$, `(a : ZMod (p ^ m))` is a unit. -/
theorem isUnit_intCast_prime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) (m : ℕ) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ m)) :=
  Int.isUnit_intCast_iff_gcd_eq_one.mpr <|
    (hp.coprime_iff_not_dvd.mpr fun h ↦ ha (Int.natCast_dvd.mpr h)).symm.pow_right m

/-- Kernel cardinality $p^{m - r}$ of `(ZMod (p ^ m))ˣ →* (ZMod (p ^ r))ˣ` for $1 \le r \le m$. -/
theorem card_ker_unitsMap_prime_pow_sub {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hrm : r ≤ m) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow p hrm)).ker = p ^ (m - r) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hmul := ZMod.card_ker_unitsMap_mul_totient (pow_dvd_pow p hrm)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp,
    show p ^ m' * (p - 1) = p ^ (m' + 1 - (r' + 1)) * (p ^ r' * (p - 1)) by
      rw [← mul_assoc, ← pow_add, show m' + 1 - (r' + 1) + r' = m' by omega]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos hp.pos r') (Nat.sub_pos_of_lt hp.one_lt)) hmul

/-- **Hensel square-root lifting**: for odd prime $p$, $1 \le r \le m$, and $p \nmid a$, any unit
root $w_0$ of $a w_0^2 \equiv b \pmod{p^r}$ lifts to $w \in (\mathrm{ZMod}\,(p^m))^\times$ with
$a w^2 \equiv b \pmod{p^m}$. -/
theorem exists_unit_mul_sq_eq_of_prime_pow {p r m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 1 ≤ r) (hrm : r ≤ m) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    {w₀ : (ZMod (p ^ r))ˣ} (hw₀ : (a : ZMod (p ^ r)) * (w₀ : ZMod (p ^ r)) ^ 2 = b) :
    ∃ w : (ZMod (p ^ m))ˣ,
      ZMod.unitsMap (pow_dvd_pow p hrm) w = w₀ ∧
        (a : ZMod (p ^ m)) * (w : ZMod (p ^ m)) ^ 2 = b := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hdvd : p ^ r ∣ p ^ m := pow_dvd_pow p hrm
  have hdvd_p : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hb : ¬ (p : ℤ) ∣ b := fun hbp ↦ by
    have hcast := congrArg (ZMod.castHom hdvd_p (ZMod p)) hw₀
    simp only [map_mul, map_pow, map_intCast,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hbp] at hcast
    exact (fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0))
      ((mul_eq_zero.mp hcast).resolve_right (pow_ne_zero 2 (ZMod.unitsMap hdvd_p w₀).ne_zero))
  obtain ⟨u_a, hu_a⟩ := isUnit_intCast_prime_pow_of_not_dvd hp m ha
  obtain ⟨u_b, hu_b⟩ := isUnit_intCast_prime_pow_of_not_dvd hp m hb
  obtain ⟨v₀, hv₀⟩ := ZMod.unitsMap_surjective hdvd w₀
  let u_err : (ZMod (p ^ m))ˣ := u_b * u_a⁻¹ * (v₀ ^ 2)⁻¹
  have hub_eq : ZMod.unitsMap hdvd u_b = ZMod.unitsMap hdvd u_a * w₀ ^ 2 := Units.ext <| by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.unitsMap_val, ZMod.unitsMap_val, hu_a, hu_b,
      ZMod.cast_intCast hdvd, ZMod.cast_intCast hdvd, hw₀]
  have herr_r : ZMod.unitsMap hdvd u_err = 1 := by
    simp only [u_err, map_mul, map_inv, map_pow, hub_eq, hv₀]
    calc (ZMod.unitsMap hdvd u_a * w₀ ^ 2) * (ZMod.unitsMap hdvd u_a)⁻¹ * (w₀ ^ 2)⁻¹
        = (ZMod.unitsMap hdvd u_a * (ZMod.unitsMap hdvd u_a)⁻¹) * (w₀ ^ 2 * (w₀ ^ 2)⁻¹) := by ac_rfl
      _ = 1 := by simp
  have hcop2 : (Nat.card (ZMod.unitsMap hdvd).ker).Coprime 2 := by
    rw [card_ker_unitsMap_prime_pow_sub hp hr hrm]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left _
  obtain ⟨⟨z, hz_ker⟩, hz_sq⟩ :=
    (Nat.Coprime.pow_left_bijective hcop2).surjective ⟨u_err, herr_r⟩
  refine ⟨v₀ * z, by rw [map_mul, hv₀, MonoidHom.mem_ker.mp hz_ker, mul_one], ?_⟩
  have hz_eq : z ^ 2 = u_err := congrArg Subtype.val hz_sq
  have h_unit : u_a * (v₀ * z) ^ 2 = u_b := by
    rw [mul_pow, hz_eq]; dsimp only [u_err]
    calc u_a * (v₀ ^ 2 * (u_b * u_a⁻¹ * (v₀ ^ 2)⁻¹))
        = (u_a * u_a⁻¹) * (v₀ ^ 2 * (v₀ ^ 2)⁻¹) * u_b := by ac_rfl
      _ = u_b := by simp
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hu_a, hu_b] using congrArg Units.val h_unit

/-- Every fiber of `ZMod.unitsMap : (ZMod (p ^ m))ˣ →* (ZMod (p ^ r))ˣ` ($1 \le r \le m$) has
cardinality $p^{m - r}$. -/
theorem card_fiber_unitsMap_prime_pow_sub {p r m : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hrm : r ≤ m)
    (w : (ZMod (p ^ r))ˣ) :
    #{u : (ZMod (p ^ m))ˣ | ZMod.unitsMap (pow_dvd_pow p hrm) u = w} = p ^ (m - r) := by
  obtain ⟨u₀, rfl⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hrm) w
  rw [← card_ker_unitsMap_prime_pow_sub Fact.out hr hrm, Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun u hu ↦ ⟨u₀⁻¹ * u, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hu).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨u₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩
end ZMod
namespace Int
open Finset
/-! ### Common-$p$ reduction and asymmetric divisibility vanishing -/
private lemma card_fiber_surjective_monoidHom {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {φ : G →* H} (hφ : Function.Surjective φ) (h : H) :
    #{g : G | φ g = h} = Nat.card φ.ker := by
  classical
  rw [Nat.card_eq_fintype_card]; obtain ⟨g₀, rfl⟩ := hφ h
  refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hg).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨g₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩

private lemma sum_comp_surjective_monoidHom {G H : Type*} [Group G] [Fintype G] [Group H]
    [Fintype H] {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℂ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [card_fiber_surjective_monoidHom hφ h, nsmul_eq_mul]

/-- **Common-$p$ reduction**: $S(p a, p b; p^m) = p\,S(a, b; p^{m-1})$ for prime $p$, $m \ge 2$. -/
theorem kloostermanSum_prime_mul_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (a b : ℤ) :
    kloostermanSum ((p : ℤ) * a) ((p : ℤ) * b) (p ^ m) =
      (p : ℂ) * kloostermanSum a b (p ^ (m - 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hle : m - 1 ≤ m := Nat.sub_le m 1
  have hdvd : p ^ (m - 1) ∣ p ^ m := pow_dvd_pow p hle
  have hdq : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let f : (ZMod (p ^ (m - 1)))ˣ → ℂ := fun α ↦
    ZMod.stdExpChar (p ^ (m - 1))
      ((a : ZMod (p ^ (m - 1))) * (α : ZMod (p ^ (m - 1))) + (b : ZMod (p ^ (m - 1))) * ↑α⁻¹)
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
  have hterm (u : (ZMod (p ^ m))ˣ) :
      ZMod.stdExpChar (p ^ m)
          ((((p : ℤ) * a : ℤ) : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
            (((p : ℤ) * b : ℤ) : ZMod (p ^ m)) * ↑u⁻¹) = f (ZMod.unitsMap hdvd u) := by
    rw [show (((p : ℤ) * a : ℤ) : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (((p : ℤ) * b : ℤ) : ZMod (p ^ m)) * ↑u⁻¹ =
        (p : ZMod (p ^ m)) * ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (b : ZMod (p ^ m)) * ↑u⁻¹) by push_cast; ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd)]
    simp only [map_add, map_mul, map_intCast]; rfl
  simp_rw [hterm]
  rw [sum_comp_surjective_monoidHom (ZMod.unitsMap_surjective hdvd) f,
    ZMod.card_ker_unitsMap_prime_pow_sub hp (by omega) hle,
    show m - (m - 1) = 1 by omega, pow_one]

/-- **Sharpness at $m = 1$**: $S(p a, p b; p) \ne p\,S(a, b; 1)$ for every prime $p$. -/
theorem kloostermanSum_prime_mul_prime_pow_one_ne {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    kloostermanSum ((p : ℤ) * a) ((p : ℤ) * b) (p ^ 1) ≠
      (p : ℂ) * kloostermanSum a b (p ^ (1 - 1)) := by
  rw [pow_one, Nat.sub_self, pow_zero,
    kloostermanSum_congr (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (p : ℤ) a))
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (p : ℤ) b))]
  have hlhs := kloostermanSum_zero_right_prime_pow_eq hp le_rfl 0
  simp only [pow_one, natAbs_zero, dvd_zero, ↓reduceIte, Nat.sub_self, pow_zero] at hlhs
  rw [hlhs, show kloostermanSum a b 1 = 1 by rw [kloostermanSum_eq_sum]; simp, mul_one]
  intro heq
  exact absurd (by linear_combination heq : (-1 : ℂ) = 0) (by norm_num)

private def linUnit {d q c : ℕ} (hd2 : c ∣ d ^ 2) (t : ZMod q) : (ZMod c)ˣ :=
  have hd0 : ((d ^ 2 : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) c).mpr hd2
  have hmul :
      (1 + (d : ZMod c) * (t.val : ZMod c)) * (1 - (d : ZMod c) * (t.val : ZMod c)) = 1 := by
    calc _ = 1 - ((d ^ 2 : ℕ) : ZMod c) * (t.val : ZMod c) ^ 2 := by push_cast; ring
      _ = 1 := by rw [hd0, zero_mul, sub_zero]
  ⟨1 + (d : ZMod c) * (t.val : ZMod c), 1 - (d : ZMod c) * (t.val : ZMod c),
    hmul, mul_comm (1 + (d : ZMod c) * (t.val : ZMod c)) _ ▸ hmul⟩

private lemma sum_stdExpChar_mul_lin {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (r : ZMod c) :
    (∑ t : ZMod q, ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c)))) =
      if (r.cast : ZMod q) = 0 then (q : ℂ) else 0 := by
  have hdvd : q ∣ c := ⟨d, by rw [← hdq, mul_comm]⟩
  have hterm (t : ZMod q) :
      ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c))) =
        ZMod.stdExpChar q ((r.cast : ZMod q) * t) := by
    rw [show r * ((d : ZMod c) * (t.val : ZMod c)) = (d : ZMod c) * (r * (t.val : ZMod c)) by ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd), map_mul, map_natCast,
      ZMod.natCast_zmod_val, ZMod.castHom_apply]
  simp_rw [hterm]; exact ZMod.sum_stdExpChar_mul q (r.cast : ZMod q)

/-! ### Stationary-phase congruence reduction and vanishing criteria -/

/-- **Master stationary-phase filter identity**: when $d q = c$ ($d, q, c \ge 1$) and $c \mid d^2$,
$S(a, b; c)$ restricts to units $u \in (\mathrm{ZMod}\,c)^\times$ with $a u - b u^{-1} \equiv 0
\pmod q$. -/
theorem kloostermanSum_eq_sum_stationary {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (hd2 : c ∣ d ^ 2) (a b : ℤ) :
    kloostermanSum a b c =
      ∑ u : (ZMod c)ˣ,
        if (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
          ZMod.stdExpChar c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹)
        else 0 := by
  classical
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0) ?_
  let f : (ZMod c)ˣ → ℂ := fun u ↦
    ZMod.stdExpChar c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹)
  have hshift (t : ZMod q) :
      (∑ u : (ZMod c)ˣ, f (u * linUnit hd2 t)) = kloostermanSum a b c := by
    rw [kloostermanSum_eq_sum]
    exact Fintype.sum_equiv (Equiv.mulRight (linUnit hd2 t)) _ _ fun _ ↦ rfl
  have hlhs : (q : ℂ) * kloostermanSum a b c =
      ∑ u : (ZMod c)ˣ, ∑ t : ZMod q, f (u * linUnit hd2 t) := by
    rw [← sum_comm]; simp_rw [hshift]; rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [hlhs, mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
  have hexp (t : ZMod q) :
      f (u * linUnit hd2 t) =
        f u * ZMod.stdExpChar c (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹) *
          ((d : ZMod c) * (t.val : ZMod c))) := by
    dsimp only [f]
    have hval : ((u * linUnit hd2 t : (ZMod c)ˣ) : ZMod c) =
        (u : ZMod c) * (1 + (d : ZMod c) * (t.val : ZMod c)) := rfl
    have hinv' : (↑(u * linUnit hd2 t)⁻¹ : ZMod c) =
        ↑u⁻¹ * (1 - (d : ZMod c) * (t.val : ZMod c)) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
    rw [hval, hinv', ← ZMod.stdExpChar_add]; congr 1; ring
  simp_rw [hexp, ← mul_sum, sum_stdExpChar_mul_lin hdq]; split_ifs <;> ring

/-- Equivalence of `(a * u - b * u⁻¹ : ZMod c) ≡ 0 (mod q)` with `a * w ^ 2 = b` in `ZMod q`. -/
theorem cast_stationary_iff_unitsMap_sq {q c : ℕ} (hq : q ∣ c) (a b : ℤ) (u : (ZMod c)ˣ) :
    (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 ↔
      (a : ZMod q) * (ZMod.unitsMap hq u : ZMod q) ^ 2 = (b : ZMod q) := by
  let w := ZMod.unitsMap hq u
  have hcast : (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) =
      (a : ZMod q) * (w : ZMod q) - (b : ZMod q) * ((w⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [← ZMod.castHom_apply (h := hq)]; simp only [map_sub, map_mul, map_intCast]; rfl
  rw [hcast]; refine ⟨fun h0 ↦ ?_, fun hsq ↦ ?_⟩
  · have hinv : ((w⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) = 1 := w.inv_val
    linear_combination congrArg (· * (w : ZMod q)) h0 + (b : ZMod q) * hinv
  · have hinv : (w : ZMod q) * ((w⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := w.val_inv
    linear_combination ((w⁻¹ : (ZMod q)ˣ) : ZMod q) * hsq - (a : ZMod q) * (w : ZMod q) * hinv

/-- **Left asymmetric vanishing**: $S(a, b; p^m) = 0$ if $p \mid a$ and $p \nmid b$ ($m \ge 2$). -/
theorem kloostermanSum_prime_pow_eq_zero_of_dvd_left {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    {a b : ℤ} (ha : (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    kloostermanSum a b (p ^ m) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : p ^ (m - 1) * p = p ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hd2 : p ^ m ∣ (p ^ (m - 1)) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  rw [kloostermanSum_eq_sum_stationary hdq hd2 a b]
  refine sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h0 ↦ False.elim ?_
  rw [cast_stationary_iff_unitsMap_sq (dvd_pow_self p (by omega)),
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha, zero_mul] at h0
  exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0.symm)

/-- **Right asymmetric vanishing**: $S(a, b; p^m) = 0$ if $p \nmid a$ and $p \mid b$ ($m \ge 2$). -/
theorem kloostermanSum_prime_pow_eq_zero_of_dvd_right {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    kloostermanSum a b (p ^ m) = 0 := by
  rw [kloostermanSum_comm, kloostermanSum_prime_pow_eq_zero_of_dvd_left hp hm hb ha]

private lemma phase_eq_of_unitsMap_eq_of_stationary_gen {d q c : ℕ} (hdq_c : c ∣ d * q)
    (hqd : q ∣ d) (hd : d ∣ c) (hq : q ∣ c) (a b : ZMod c) {u₁ u₂ : (ZMod c)ˣ}
    (hu : ZMod.unitsMap hd u₁ = ZMod.unitsMap hd u₂)
    (hst : ((a * (u₁ : ZMod c) - b * ((u₁⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0) :
    a * (u₂ : ZMod c) + b * ((u₂⁻¹ : (ZMod c)ˣ) : ZMod c) =
      a * (u₁ : ZMod c) + b * ((u₁⁻¹ : (ZMod c)ˣ) : ZMod c) := by
  let x₁ : ZMod c := u₁; let y₁ : ZMod c := (u₁⁻¹ : (ZMod c)ˣ)
  let x₂ : ZMod c := u₂; let y₂ : ZMod c := (u₂⁻¹ : (ZMod c)ˣ)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x₂ - x₁ = (d : ZMod c) * (x : ZMod c) := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (x₂ - x₁)
    have hu' := congrArg Units.val hu
    simp only [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hd)] at hu'
    obtain ⟨x, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp
      (by rw [← ZMod.cast_intCast hd, hz, ← ZMod.castHom_apply (h := hd), map_sub]
          exact sub_eq_zero.mpr hu'.symm)
    exact ⟨x, by rw [← hz]; push_cast; rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, a * x₁ - b * y₁ = (q : ZMod c) * (y : ZMod c) := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (a * x₁ - b * y₁)
    obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp
      (by rwa [← ZMod.cast_intCast hq, hz])
    exact ⟨y, by rw [← hz]; push_cast; rfl⟩
  have hdq0 : ((d * q : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdq_c
  have hd2_0 : ((d ^ 2 : ℕ) : ZMod c) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hdq_c.trans (by rw [sq]; exact Nat.mul_dvd_mul_left d hqd))
  have h1 : x₁ * y₁ = 1 := u₁.val_inv
  have h2 : x₂ * y₂ = 1 := u₂.val_inv
  have hid : (a * x₂ + b * y₂) - (a * x₁ + b * y₁) =
      (x₂ - x₁) * ((a * x₁ - b * y₁) * y₁ + b * y₁ ^ 2 * y₂ * (x₂ - x₁)) := by
    linear_combination
      ((-a + b * y₁ * y₂) * (x₂ - x₁) - b * y₂) * h1 + b * y₁ * (1 - x₂ * y₁ + x₁ * y₁) * h2
  refine sub_eq_zero.mp ?_
  rw [hid, hx, hy]
  calc _ = ((d * q : ℕ) : ZMod c) * ((x : ZMod c) * (y : ZMod c) * y₁) +
        ((d ^ 2 : ℕ) : ZMod c) * (b * y₁ ^ 2 * y₂ * (x : ZMod c) ^ 2) := by push_cast; ring
    _ = 0 := by rw [hdq0, hd2_0, zero_mul, zero_mul, add_zero]

/-- **Prime-power stationary-phase coset reduction**: for prime $p$, $m \ge 2$, $k = \lfloor m / 2
\rfloor$, $\ell = m - k$, and any section `lift : (ZMod (p ^ ℓ))ˣ → (ZMod (p ^ m))ˣ`,
$S(a, b; p^m) = p^k \sum_{a u_0^2 \equiv b\,(p^k)} \psi_{p^m}(a\,\widetilde{u}_0 +
b\,\widetilde{u}_0^{-1})$. -/
theorem kloostermanSum_prime_pow_eq_sum_stationary_cosets {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (a b : ℤ) (lift : (ZMod (p ^ (m - m / 2)))ˣ → (ZMod (p ^ m))ˣ)
    (hlift : ∀ u₀, ZMod.unitsMap (pow_dvd_pow p (Nat.sub_le m (m / 2))) (lift u₀) = u₀) :
    kloostermanSum a b (p ^ m) =
      (p ^ (m / 2) : ℂ) *
        ∑ u₀ ∈ Finset.univ.filter (fun u₀ : (ZMod (p ^ (m - m / 2)))ˣ ↦
            (a : ZMod (p ^ (m / 2))) *
              (ZMod.unitsMap (pow_dvd_pow p (by omega : m / 2 ≤ m - m / 2)) u₀ :
                ZMod (p ^ (m / 2))) ^ 2 = b),
          ZMod.stdExpChar (p ^ m)
            ((a : ZMod (p ^ m)) * (lift u₀ : ZMod (p ^ m)) +
              (b : ZMod (p ^ m)) * ↑(lift u₀)⁻¹) := by
  classical
  have hp : p.Prime := Fact.out
  let k := m / 2; let l := m - k
  have : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hqd : p ^ k ∣ p ^ l := pow_dvd_pow p (by omega)
  have hd : p ^ l ∣ p ^ m := pow_dvd_pow p (Nat.sub_le m k)
  have hq : p ^ k ∣ p ^ m := pow_dvd_pow p (Nat.div_le_self m 2)
  have hdq : p ^ l * p ^ k = p ^ m := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self m 2)]
  have hd2 : p ^ m ∣ (p ^ l) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  let P : (ZMod (p ^ l))ˣ → Prop := fun u₀ ↦
    (a : ZMod (p ^ k)) * (ZMod.unitsMap hqd u₀ : ZMod (p ^ k)) ^ 2 = b
  let g : (ZMod (p ^ l))ˣ → ℂ := fun u₀ ↦
    if P u₀ then
      ZMod.stdExpChar (p ^ m)
        ((a : ZMod (p ^ m)) * (lift u₀ : ZMod (p ^ m)) + (b : ZMod (p ^ m)) * ↑(lift u₀)⁻¹)
    else 0
  have hterm (u : (ZMod (p ^ m))ˣ) :
      (if (((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) - (b : ZMod (p ^ m)) * ↑u⁻¹).cast :
          ZMod (p ^ k)) = 0 then
        ZMod.stdExpChar (p ^ m) ((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (b : ZMod (p ^ m)) * ↑u⁻¹) else 0) =
      g (ZMod.unitsMap hd u) := by
    have hcomp_u : ZMod.unitsMap hqd (ZMod.unitsMap hd u) = ZMod.unitsMap hq u := by
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    have hcomp_l : ZMod.unitsMap hq (lift (ZMod.unitsMap hd u)) = ZMod.unitsMap hq u := by
      have hc := DFunLike.congr_fun (ZMod.unitsMap_comp hqd hd).symm (lift (ZMod.unitsMap hd u))
      rw [MonoidHom.comp_apply, hlift] at hc; exact hc.trans hcomp_u
    by_cases hP : P (ZMod.unitsMap hd u)
    · have hsq_u : (a : ZMod (p ^ k)) * (ZMod.unitsMap hq u : ZMod (p ^ k)) ^ 2 = b := by
        dsimp only [P] at hP; rwa [hcomp_u] at hP
      rw [ite_eq_left ((cast_stationary_iff_unitsMap_sq hq a b u).mpr hsq_u),
        phase_eq_of_unitsMap_eq_of_stationary_gen (hdq ▸ dvd_rfl) hqd hd hq
          (a : ZMod (p ^ m)) (b : ZMod (p ^ m)) (hlift _)
          ((cast_stationary_iff_unitsMap_sq hq a b _).mpr (by rwa [hcomp_l]))]
      dsimp only [g]; rw [ite_eq_left hP]
    · have hnot : ¬ (((a : ZMod (p ^ m)) * (u : ZMod (p ^ m)) -
          (b : ZMod (p ^ m)) * ↑u⁻¹).cast : ZMod (p ^ k)) = 0 := fun h0 ↦ hP (by
        have hsq_u := (cast_stationary_iff_unitsMap_sq hq a b u).mp h0
        dsimp only [P]; rwa [hcomp_u])
      rw [ite_eq_right hnot]; dsimp only [g]; rw [ite_eq_right hP]
  rw [kloostermanSum_eq_sum_stationary hdq hd2 a b]; simp_rw [hterm]
  rw [sum_comp_surjective_monoidHom (ZMod.unitsMap_surjective hd) g,
    ZMod.card_ker_unitsMap_prime_pow_sub hp (by omega : 1 ≤ l) (Nat.sub_le m k),
    show m - l = k by omega, Nat.cast_pow, ← sum_filter]

/-- **Square-modulus stationary-phase collapse**: when $q^2 = c$ and `uLift` lifts the distinct unit
roots of $a w^2 \equiv b \pmod q$, $S(a, b; c)$ equals $|\ker(\mathrm{unitsMap})|$ times the lifted
phase sum. -/
theorem kloostermanSum_sq_modulus_eq_sum_lifts {q c : ℕ} [NeZero q] [NeZero c]
    (hdq : q * q = c) (hq : q ∣ c) (a b : ℤ) {ι : Type*} [Fintype ι] (uLift : ι → (ZMod c)ˣ)
    (hinj : Function.Injective (fun i ↦ ZMod.unitsMap hq (uLift i)))
    (hiff : ∀ w : (ZMod q)ˣ, (a : ZMod q) * (w : ZMod q) ^ 2 = (b : ZMod q) ↔
      ∃ i : ι, ZMod.unitsMap hq (uLift i) = w) :
    kloostermanSum a b c =
      (Nat.card (ZMod.unitsMap hq).ker : ℂ) *
        ∑ i : ι, ZMod.stdExpChar c
          ((a : ZMod c) * (uLift i : ZMod c) + (b : ZMod c) * ↑(uLift i)⁻¹) := by
  classical
  have hq2 : c ∣ q ^ 2 := by rw [sq, hdq]
  let g : (ZMod q)ˣ → ℂ := fun w ↦
    if h : ∃ i : ι, ZMod.unitsMap hq (uLift i) = w then
      ZMod.stdExpChar c
        ((a : ZMod c) * (uLift h.choose : ZMod c) + (b : ZMod c) * ↑(uLift h.choose)⁻¹)
    else 0
  have hterm (u : (ZMod c)ˣ) :
      (if (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
        ZMod.stdExpChar c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹) else 0) =
      g (ZMod.unitsMap hq u) := by
    by_cases h : ∃ i : ι, ZMod.unitsMap hq (uLift i) = ZMod.unitsMap hq u
    · rw [ite_eq_left ((cast_stationary_iff_unitsMap_sq hq a b u).mpr ((hiff _).mpr h)),
        phase_eq_of_unitsMap_eq_of_stationary_gen (hdq ▸ dvd_rfl) dvd_rfl hq hq
          (a : ZMod c) (b : ZMod c) h.choose_spec
          ((cast_stationary_iff_unitsMap_sq hq a b _).mpr ((hiff _).mpr ⟨h.choose, rfl⟩))]
      dsimp only [g]; rw [dite_eq_left h]
    · rw [ite_eq_right
        (fun h0 ↦ h ((hiff _).mp ((cast_stationary_iff_unitsMap_sq hq a b u).mp h0)))]
      dsimp only [g]; rw [dite_eq_right h]
  rw [kloostermanSum_eq_sum_stationary hdq hq2 a b]; simp_rw [hterm]
  rw [sum_comp_surjective_monoidHom (ZMod.unitsMap_surjective hq) g]; congr 1
  let mapI : ι → (ZMod q)ˣ := fun i ↦ ZMod.unitsMap hq (uLift i)
  have hrest : ∑ w ∈ Finset.univ \ Finset.univ.image mapI, g w = 0 :=
    sum_eq_zero fun w hw ↦ by
      simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists] at hw
      dsimp only [g]; rw [dite_eq_right (fun ⟨i, hi⟩ ↦ hw i hi)]
  rw [← Finset.sum_sdiff (subset_univ (Finset.univ.image mapI)), hrest, zero_add,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine sum_congr rfl fun i _ ↦ ?_
  have hex : ∃ j : ι, ZMod.unitsMap hq (uLift j) = mapI i := ⟨i, rfl⟩
  dsimp only [g]; rw [dite_eq_left hex, hinj hex.choose_spec]

/-- **Stationary-phase vanishing (unit form)**: $S(a, b; p^m) = 0$ if $a w^2 \equiv b
\pmod{p^{\lfloor m / 2 \rfloor}}$ has no unit root ($m \ge 2$). -/
theorem kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) {a b : ℤ}
    (h : ¬ ∃ w : (ZMod (p ^ (m / 2)))ˣ,
      (a : ZMod (p ^ (m / 2))) * (w : ZMod (p ^ (m / 2))) ^ 2 = b) :
    kloostermanSum a b (p ^ m) = 0 := by
  let k := m / 2
  have : NeZero (p ^ (m - k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : p ^ (m - k) * p ^ k = p ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hd2 : p ^ m ∣ (p ^ (m - k)) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hq : p ^ k ∣ p ^ m := pow_dvd_pow p (Nat.div_le_self m 2)
  rw [kloostermanSum_eq_sum_stationary hdq hd2 a b]
  refine sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun h0 ↦
    (h ⟨ZMod.unitsMap hq u, (cast_stationary_iff_unitsMap_sq hq a b u).mp h0⟩).elim

/-- **Stationary-phase vanishing (integer form)**: $S(a, b; p^m) = 0$ if $a x^2 \equiv b
\pmod{p^{\lfloor m / 2 \rfloor}}$ has no integer root ($m \ge 2$). -/
theorem kloostermanSum_prime_pow_eq_zero_of_not_exists_int_sq_modEq {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) {a b : ℤ}
    (h : ¬ ∃ x : ℤ, a * x ^ 2 ≡ b [ZMOD (p ^ (m / 2) : ℕ)]) :
    kloostermanSum a b (p ^ m) = 0 :=
  kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq hp hm fun ⟨w, hw⟩ ↦ by
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective (w : ZMod (p ^ (m / 2)))
    exact h ⟨x, (ZMod.intCast_eq_intCast_iff _ _ (p ^ (m / 2))).mp
      (by simpa only [Int.cast_mul, Int.cast_pow, hx] using hw)⟩

/-- **Non-residue vanishing**: $S(a, b; p^m) = 0$ when $(\frac{a b}{p}) = -1$ ($m \ge 2$). -/
theorem kloostermanSum_prime_pow_eq_zero_of_jacobiSym_eq_neg_one {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) {a b : ℤ} (h : jacobiSym (a * b) p = -1) :
    kloostermanSum a b (p ^ m) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq hp hm fun ⟨w, hw⟩ ↦ ?_
  have hdvd : p ∣ p ^ (m / 2) := dvd_pow_self p (by omega)
  have hcast := congrArg (ZMod.castHom hdvd (ZMod p)) hw
  simp only [map_mul, map_pow, map_intCast] at hcast
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  exact (legendreSym.eq_neg_one_iff p).mp h
    ⟨(a : ZMod p) * ZMod.castHom hdvd (ZMod p) (w : ZMod (p ^ (m / 2))), by
      push_cast; linear_combination -(a : ZMod p) * hcast⟩

private lemma unit_sq_zmod4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) ^ 2 = 1 := by decide

private lemma unit_sq_zmod8 : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) ^ 2 = 1 := by decide

/-- **Dyadic vanishing mod $4$**: $S(a, b; 2^m) = 0$ if $m \ge 4$ and $a \not\equiv b \pmod 4$. -/
theorem kloostermanSum_two_pow_eq_zero_of_emod_four_ne {m : ℕ} (hm : 4 ≤ m) {a b : ℤ}
    (h : a % 4 ≠ b % 4) :
    kloostermanSum a b (2 ^ m) = 0 := by
  refine kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq Nat.prime_two (by omega) ?_
  rintro ⟨w, hw⟩
  have hdvd : 4 ∣ 2 ^ (m / 2) := (by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega)
  have hcast := congrArg (ZMod.castHom hdvd (ZMod 4)) hw
  simp only [map_mul, map_pow, map_intCast] at hcast
  change (a : ZMod 4) * (ZMod.unitsMap hdvd w : ZMod 4) ^ 2 = (b : ZMod 4) at hcast
  rw [unit_sq_zmod4, mul_one] at hcast
  exact h ((ZMod.intCast_eq_intCast_iff a b 4).mp hcast)

/-- **Dyadic vanishing modulo $8$**: $S(a, b; 2^m) = 0$ when $m \ge 6$, $2 \nmid a$ or $2 \nmid b$,
and $a b \not\equiv 1 \pmod 8$. -/
theorem kloostermanSum_two_pow_eq_zero_of_mul_emod_eight_ne_one {m : ℕ} (hm : 6 ≤ m)
    {a b : ℤ} (hodd : Odd a ∨ Odd b) (h : a * b % 8 ≠ 1) :
    kloostermanSum a b (2 ^ m) = 0 := by
  have aux {x y : ℤ} (hx : Odd x) (hxy : x * y % 8 ≠ 1) : kloostermanSum x y (2 ^ m) = 0 := by
    refine kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq Nat.prime_two (by omega) ?_
    rintro ⟨w, hw⟩
    have hdvd : 8 ∣ 2 ^ (m / 2) := (by norm_num : 8 = 2 ^ 3) ▸ pow_dvd_pow 2 (by omega)
    obtain ⟨u_x, hu_x⟩ := ZMod.isUnit_intCast_two_pow_of_odd 3 hx
    have hcast := congrArg (ZMod.castHom hdvd (ZMod 8)) hw
    simp only [map_mul, map_pow, map_intCast] at hcast
    change (x : ZMod 8) * (ZMod.unitsMap hdvd w : ZMod 8) ^ 2 = (y : ZMod 8) at hcast
    rw [unit_sq_zmod8, mul_one] at hcast
    exact hxy ((ZMod.intCast_eq_intCast_iff (x * y) 1 8).mp
      (by push_cast; rw [← hcast, ← sq, ← hu_x, unit_sq_zmod8]))
  rcases hodd with ha | hb
  · exact aux ha h
  · rw [kloostermanSum_comm]; exact aux hb (mul_comm b a ▸ h)

/-! ### Exact evaluations modulo $4$ and $8$ -/

private lemma stdExp_re (x : ℝ) : (CircleMethod.stdExp x).re = Real.cos (2 * Real.pi * x) := by
  rw [CircleMethod.stdExp_def,
    show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]

private lemma kloostermanSum_eq_zero_right_of_inv_eq_self {c : ℕ} [NeZero c]
    (hinv : ∀ u : (ZMod c)ˣ, u⁻¹ = u) (a b : ℤ) :
    kloostermanSum a b c = kloostermanSum (a + b) 0 c := by
  rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
  exact sum_congr rfl fun u _ ↦ by
    rw [hinv u, Int.cast_add, Int.cast_zero, zero_mul, add_zero, add_mul]

/-- **Kloosterman sum modulo $4$ (cosine form)**: $S(a, b; 4) = 2\cos(\pi(a + b)/2)$. -/
theorem kloostermanSum_four_of_odd (a b : ℤ) :
    kloostermanSum a b 4 = ((2 * Real.cos (Real.pi * ((a : ℝ) + (b : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [kloostermanSum_eq_sum, show (Finset.univ : Finset (ZMod 4)ˣ) = {1, -1} by decide,
    sum_insert (by decide), sum_singleton]
  simp only [Units.val_one, mul_one, inv_one, Units.val_neg, inv_neg, mul_neg,
    ← neg_add_rev, add_comm ((b : ZMod 4))]
  rw [← Int.cast_add, ← Int.cast_neg, ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast,
    Int.cast_neg, Int.cast_add, Nat.cast_ofNat, neg_div, ← CircleMethod.two_mul_re_stdExp,
    stdExp_re]
  congr 1; congr 1; congr 1; ring

/-- **Exact evaluation of $S(a, b; 4)$ for odd $a, b \in \mathbb{Z}$.** When $a, b$ are odd,
$S(a, b; 4) = -2$ if $a b \equiv 1 \pmod 4$, and $S(a, b; 4) = 2$ if $a b \equiv 3 \pmod 4$. -/
theorem kloostermanSum_four_eq_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    kloostermanSum a b 4 = if a * b % 4 = 1 then -2 else 2 := by
  rw [kloostermanSum_eq_zero_right_of_inv_eq_self (by decide) a b,
    show (4 : ℕ) = 2 ^ 2 by norm_num,
    kloostermanSum_zero_right_prime_pow_eq Nat.prime_two (by omega)]
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
  have hp4 : ((2 * r + 1) * (2 * s + 1)) % 4 = ((2 * (r % 2) + 1) * (2 * (s % 2) + 1)) % 4 := by
    have hr' : 2 * r + 1 = 4 * (r / 2) + (2 * (r % 2) + 1) := by omega
    have hs' : 2 * s + 1 = 4 * (s / 2) + (2 * (s % 2) + 1) := by omega
    have : (2 * r + 1) * (2 * s + 1) =
        4 * ((r / 2) * (2 * s + 1) + (s / 2) * (2 * (r % 2) + 1)) +
          (2 * (r % 2) + 1) * (2 * (s % 2) + 1) := by
      linear_combination (2 * s + 1) * hr' + (2 * (r % 2) + 1) * hs'
    omega
  have hd4 : ((2 ^ 2 : ℕ) ∣ (2 * r + 1 + (2 * s + 1)).natAbs) ↔
      (4 : ℤ) ∣ (2 * (r % 2) + 1 + (2 * (s % 2) + 1)) := by
    rw [← Int.natCast_dvd]; push_cast; omega
  have hd2 : ((2 ^ (2 - 1) : ℕ) ∣ (2 * r + 1 + (2 * s + 1)).natAbs) ↔
      (2 : ℤ) ∣ (2 * (r % 2) + 1 + (2 * (s % 2) + 1)) := by
    rw [← Int.natCast_dvd]; push_cast; omega
  rw [hp4, if_congr hd4 rfl rfl, if_congr hd2 rfl rfl]
  rcases Int.emod_two_eq_zero_or_one r with hr2 | hr2 <;>
    rcases Int.emod_two_eq_zero_or_one s with hs2 | hs2 <;> rw [hr2, hs2] <;> norm_num

/-- **Modulus-$4$ Kloosterman bound.** For all $a, b \in \mathbb{Z}$, $\|S(a, b; 4)\| \le 2$. -/
theorem norm_kloostermanSum_four_le (a b : ℤ) : ‖kloostermanSum a b 4‖ ≤ 2 :=
  (norm_kloostermanSum_le_totient a b 4).trans (by exact_mod_cast (by decide : Nat.totient 4 ≤ 2))

/-- **Kloosterman sum modulo $8$ (Ramanujan collapse)**: $S(a, b; 8) = S(a + b, 0; 8)$. -/
theorem kloostermanSum_eight_of_odd (a b : ℤ) :
    kloostermanSum a b 8 = kloostermanSum (a + b) 0 8 :=
  kloostermanSum_eq_zero_right_of_inv_eq_self (by decide) a b

/-- **Exact evaluation of $S(a, b; 8)$ for odd $a, b \in \mathbb{Z}$.** When $a, b$ are odd,
$S(a, b; 8) = 0$ if $a b \equiv 1 \pmod 4$, $S(a, b; 8) = -4$ if $a b \equiv 3 \pmod 8$, and
$S(a, b; 8) = 4$ if $a b \equiv 7 \pmod 8$. -/
theorem kloostermanSum_eight_eq_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    kloostermanSum a b 8 =
      if a * b % 4 = 1 then 0 else if a * b % 8 = 3 then -4 else 4 := by
  rw [kloostermanSum_eight_of_odd, show (8 : ℕ) = 2 ^ 3 by norm_num,
    kloostermanSum_zero_right_prime_pow_eq Nat.prime_two (by omega)]
  obtain ⟨r, rfl⟩ := ha; obtain ⟨s, rfl⟩ := hb
  have hp8 : ((2 * r + 1) * (2 * s + 1)) % 8 = ((2 * (r % 4) + 1) * (2 * (s % 4) + 1)) % 8 := by
    have hr' : 2 * r + 1 = 8 * (r / 4) + (2 * (r % 4) + 1) := by omega
    have hs' : 2 * s + 1 = 8 * (s / 4) + (2 * (s % 4) + 1) := by omega
    have : (2 * r + 1) * (2 * s + 1) =
        8 * ((r / 4) * (2 * s + 1) + (s / 4) * (2 * (r % 4) + 1)) +
          (2 * (r % 4) + 1) * (2 * (s % 4) + 1) := by
      linear_combination (2 * s + 1) * hr' + (2 * (r % 4) + 1) * hs'
    omega
  have hp4 : ((2 * r + 1) * (2 * s + 1)) % 4 = ((2 * (r % 4) + 1) * (2 * (s % 4) + 1)) % 4 := by
    have h4 := congrArg (· % 4) hp8
    rwa [Int.emod_emod_of_dvd _ (by decide), Int.emod_emod_of_dvd _ (by decide)] at h4
  have hd8 : ((2 ^ 3 : ℕ) ∣ (2 * r + 1 + (2 * s + 1)).natAbs) ↔
      (8 : ℤ) ∣ (2 * (r % 4) + 1 + (2 * (s % 4) + 1)) := by
    rw [← Int.natCast_dvd]; push_cast; omega
  have hd4 : ((2 ^ (3 - 1) : ℕ) ∣ (2 * r + 1 + (2 * s + 1)).natAbs) ↔
      (4 : ℤ) ∣ (2 * (r % 4) + 1 + (2 * (s % 4) + 1)) := by
    rw [← Int.natCast_dvd]; push_cast; omega
  rw [hp4, hp8, if_congr hd8 rfl rfl, if_congr hd4 rfl rfl]
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with hr4 | hr4 | hr4 | hr4 <;>
    rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with hs4 | hs4 | hs4 | hs4 <;>
    rw [hr4, hs4] <;> norm_num

/-- **Modulus-$8$ Kloosterman bound.** For all $a, b \in \mathbb{Z}$, $\|S(a, b; 8)\| \le 4$. -/
theorem norm_kloostermanSum_eight_le (a b : ℤ) : ‖kloostermanSum a b 8‖ ≤ 4 :=
  (norm_kloostermanSum_le_totient a b 8).trans (by exact_mod_cast (by decide : Nat.totient 8 ≤ 4))

/-! ### Odd prime-power closed forms -/

private lemma unit_eq_or_eq_neg_of_sq_eq_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {u w : (ZMod (p ^ k))ˣ}
    (hsq : (u : ZMod (p ^ k)) ^ 2 = (w : ZMod (p ^ k)) ^ 2) :
    u = w ∨ u = -w := by
  have : Fact p.Prime := ⟨hp⟩
  have hprod : ((u : ZMod (p ^ k)) - (w : ZMod (p ^ k))) *
      ((u : ZMod (p ^ k)) + (w : ZMod (p ^ k))) = 0 := by linear_combination hsq
  by_cases hsub : IsUnit ((u : ZMod (p ^ k)) - (w : ZMod (p ^ k)))
  · exact Or.inr <| Units.ext <| (Units.val_neg w).symm ▸
      eq_neg_of_add_eq_zero_left (hsub.mul_left_cancel (hprod.trans (mul_zero _).symm))
  · left; apply Units.ext
    have hadd : IsUnit ((u : ZMod (p ^ k)) + (w : ZMod (p ^ k))) := by
      rw [ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k (by omega)] at hsub ⊢
      push Not at hsub; intro hadd0
      have h2w : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
          (2 * (w : ZMod (p ^ k))) = 0 := by
        rw [show 2 * (w : ZMod (p ^ k)) = ((u : ZMod (p ^ k)) + (w : ZMod (p ^ k))) -
          ((u : ZMod (p ^ k)) - (w : ZMod (p ^ k))) by ring, map_sub, hadd0, hsub, sub_zero]
      rw [map_mul, map_ofNat] at h2w
      exact (ZMod.unitsMap (dvd_pow_self p (by omega)) w).ne_zero
        ((mul_eq_zero.mp h2w).resolve_left (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])))
    exact sub_eq_zero.mp (hadd.mul_right_cancel (hprod.trans (zero_mul _).symm))

private lemma unit_ne_neg_self_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (w : (ZMod (p ^ k))ˣ) : w ≠ -w := by
  have : Fact p.Prime := ⟨hp⟩; intro heq
  have hval := congrArg (fun u : (ZMod (p ^ k))ˣ ↦
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (u : ZMod (p ^ k))) heq
  simp only [Units.val_neg, map_neg] at hval
  have h2w : (2 : ZMod p) * (ZMod.unitsMap (dvd_pow_self p (by omega)) w : ZMod p) = 0 := by
    change (2 : ZMod p) * ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (w : ZMod (p ^ k)) = 0
    linear_combination hval
  exact (ZMod.unitsMap (dvd_pow_self p (by omega)) w).ne_zero
    ((mul_eq_zero.mp h2w).resolve_left (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])))

private lemma unitsMap_mul_sq_of_eq {q c : ℕ} (hq : q ∣ c) {a b : ℤ} {w : (ZMod c)ˣ}
    (hw : (a : ZMod c) * (w : ZMod c) ^ 2 = b) :
    (a : ZMod q) * (ZMod.unitsMap hq w : ZMod q) ^ 2 = (b : ZMod q) := by
  have hcast := congrArg (ZMod.castHom hq (ZMod q)) hw
  simp only [map_mul, map_pow, map_intCast, ZMod.castHom_apply] at hcast
  rwa [← ZMod.unitsMap_val] at hcast

/-- **Closed form for even odd-prime-power Kloosterman sums ($m = 2k$)**: for odd prime $p$,
$k \ge 1$, $p \nmid a$, and $a w^2 \equiv b \pmod{p^{2k}}$, $S(a, b; p^{2k}) = p^k(\psi_{p^{2k}}(2 a
w) + \psi_{p^{2k}}(-2 a w))$. -/
theorem kloostermanSum_odd_prime_pow_even {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) {w : (ZMod (p ^ (2 * k)))ˣ}
    (hw : (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k))) ^ 2 = b) :
    kloostermanSum a b (p ^ (2 * k)) =
      (p ^ k : ℂ) *
        (ZMod.stdExpChar (p ^ (2 * k)) (2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))) +
          ZMod.stdExpChar (p ^ (2 * k))
            (-(2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))))) := by
  let c := p ^ (2 * k); let q := p ^ k
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero c := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : q * q = c := by dsimp only [q, c]; rw [← pow_add, ← two_mul]
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  let w₀ := ZMod.unitsMap hq w
  let uLift : Bool → (ZMod c)ˣ := fun i ↦ cond i (-w) w
  have hinj : Function.Injective (fun i ↦ ZMod.unitsMap hq (uLift i)) := by
    intro i j hij; cases i <;> cases j
    · rfl
    · dsimp only [uLift, cond] at hij; rw [ZMod.unitsMap_neg] at hij
      exact (unit_ne_neg_self_odd_prime_pow hp hp2 hk w₀ hij).elim
    · dsimp only [uLift, cond] at hij; rw [ZMod.unitsMap_neg] at hij
      exact (unit_ne_neg_self_odd_prime_pow hp hp2 hk w₀ hij.symm).elim
    · rfl
  have hiff (u₀ : (ZMod q)ˣ) : (a : ZMod q) * (u₀ : ZMod q) ^ 2 = (b : ZMod q) ↔
      ∃ i : Bool, ZMod.unitsMap hq (uLift i) = u₀ := by
    rw [← unitsMap_mul_sq_of_eq hq hw,
      (ZMod.isUnit_intCast_prime_pow_of_not_dvd hp k ha).mul_right_inj]
    refine ⟨fun hsq ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases unit_eq_or_eq_neg_of_sq_eq_odd_prime_pow hp hp2 hk hsq with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, ZMod.unitsMap_neg hq w⟩
    · cases i <;> rw [← hi]
      · rfl
      · dsimp only [uLift, cond]; rw [ZMod.unitsMap_neg, Units.val_neg, neg_sq]
  rw [kloostermanSum_sq_modulus_eq_sum_lifts hdq hq a b uLift hinj hiff,
    ZMod.card_ker_unitsMap_prime_pow_sub hp hk (by omega), show 2 * k - k = k by omega,
    Fintype.sum_bool]
  dsimp only [uLift, cond]
  have hphase : (a : ZMod c) * (w : ZMod c) + (b : ZMod c) * ((w⁻¹ : (ZMod c)ˣ) : ZMod c) =
      2 * (a : ZMod c) * (w : ZMod c) := by
    rw [← hw]; linear_combination (a : ZMod c) * (w : ZMod c) * w.val_inv
  have hphase_neg : (a : ZMod c) * (-w : (ZMod c)ˣ) +
      (b : ZMod c) * (((-w)⁻¹ : (ZMod c)ˣ) : ZMod c) = -(2 * (a : ZMod c) * (w : ZMod c)) := by
    rw [Units.val_neg, inv_neg, Units.val_neg]; linear_combination -hphase
  rw [hphase, hphase_neg, add_comm]; push_cast; rfl

/-- **Cosine closed form for even odd-prime-power Kloosterman sums**: for odd prime $p$, $k \ge 1$,
$p \nmid a, r$, and $a r^2 \equiv b \pmod{p^{2k}}$, $S(a, b; p^{2k}) = 2 p^k \cos(4\pi a r /
p^{2k})$. -/
theorem kloostermanSum_odd_prime_pow_even_eq_cos {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {a b r : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hr : ¬ (p : ℤ) ∣ r)
    (hmod : a * r ^ 2 ≡ b [ZMOD (p ^ (2 * k) : ℕ)]) :
    kloostermanSum a b (p ^ (2 * k)) =
      ((2 * (p : ℝ) ^ k * Real.cos (4 * Real.pi * (a : ℝ) * (r : ℝ) / ((p : ℝ) ^ (2 * k))) : ℝ) :
        ℂ) := by
  obtain ⟨w, hw_val⟩ := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp (2 * k) hr
  have hw : (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k))) ^ 2 = b := by
    rw [hw_val, ← Int.cast_pow, ← Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff _ _ (p ^ (2 * k))).mpr hmod
  rw [kloostermanSum_odd_prime_pow_even hp hp2 hk ha hw, hw_val,
    show 2 * (a : ZMod (p ^ (2 * k))) * (r : ZMod (p ^ (2 * k))) =
      ((2 * a * r : ℤ) : ZMod (p ^ (2 * k))) by push_cast; ring,
    ← Int.cast_neg, ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast, Int.cast_neg,
    neg_div, ← CircleMethod.two_mul_re_stdExp, stdExp_re,
    show 2 * Real.pi * (((2 * a * r : ℤ) : ℝ) / ((p ^ (2 * k) : ℕ) : ℝ)) =
      4 * Real.pi * (a : ℝ) * (r : ℝ) / (p : ℝ) ^ (2 * k) by push_cast; ring]
  push_cast; ring

/-- **Hensel-lifted even odd-prime-power Kloosterman formula**: any unit root $w_0$ of $a w_0^2
\equiv b \pmod{p^k}$ ($p$ odd prime, $k \ge 1$, $p \nmid a$) lifts to $w \bmod p^{2k}$ evaluating
$S(a, b; p^{2k})$. -/
theorem kloostermanSum_odd_prime_pow_even_of_unit_sq_half {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) {w₀ : (ZMod (p ^ k))ˣ}
    (hw₀ : (a : ZMod (p ^ k)) * (w₀ : ZMod (p ^ k)) ^ 2 = b) :
    ∃ w : (ZMod (p ^ (2 * k)))ˣ,
      ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k)) w = w₀ ∧
      (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k))) ^ 2 = b ∧
      kloostermanSum a b (p ^ (2 * k)) =
        (p ^ k : ℂ) *
          (ZMod.stdExpChar (p ^ (2 * k))
              (2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))) +
            ZMod.stdExpChar (p ^ (2 * k))
              (-(2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))))) := by
  obtain ⟨w, hw_red, hw_sq⟩ :=
    ZMod.exists_unit_mul_sq_eq_of_prime_pow hp hp2 hk (by omega : k ≤ 2 * k) ha hw₀
  exact ⟨w, hw_red, hw_sq, kloostermanSum_odd_prime_pow_even hp hp2 hk ha hw_sq⟩

private lemma sum_stdExpChar_mul_sq_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {r : ZMod p}
    (hr : r ≠ 0) :
    (∑ z : ZMod p, ZMod.stdExpChar p (r * z ^ 2)) =
      (quadraticChar (ZMod p) r : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  simp_rw [ZMod.stdExpChar_eq_stdAddChar]
  rw [← TauCeti.quadraticExpSum_def,
    TauCeti.quadraticExpSum_eq_quadraticChar_mul_gaussSum hchar
      (ZMod.isPrimitive_stdAddChar p).ne_one hr]

/-- **Quadratic Gauss sum norm**: $\|g(\chi_p, \psi_p)\| = \sqrt{p}$ for every odd prime $p$. -/
theorem norm_gaussSum_quadraticChar_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar‖ =
      Real.sqrt p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one hchar; intro h
    have hx0 : x ≠ 0 := by rintro rfl; rw [MulChar.map_zero] at hx; norm_num at hx
    have h1 := DFunLike.congr_fun h x
    rw [MulChar.ringHomComp_apply, hx, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)] at h1
    norm_num at h1
  rw [TauCeti.norm_gaussSum hχ (ZMod.isPrimitive_stdAddChar p), ZMod.card]

/-- Second-order $p$-adic unipotent lift $1 + p^k y \in (\mathrm{ZMod}\,(p^{2k + 1}))^\times$. -/
def quadUnit {p k : ℕ} (hk : 1 ≤ k) (y : ZMod (p ^ (k + 1))) :
    (ZMod (p ^ (2 * k + 1)))ˣ :=
  let c := p ^ (2 * k + 1)
  let t : ZMod c := ((p ^ k : ℕ) : ZMod c) * (y.val : ZMod c)
  have h3 : t ^ 3 = 0 := by
    have h0 : ((p ^ (3 * k) : ℕ) : ZMod c) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
    calc t ^ 3 = ((p ^ (3 * k) : ℕ) : ZMod c) * (y.val : ZMod c) ^ 3 := by
          dsimp only [t]; push_cast; rw [show 3 * k = k * 3 by ring, pow_mul]; ring
      _ = 0 := by rw [h0, zero_mul]
  have hmul : (1 + t) * (1 - t + t ^ 2) = 1 := by
    calc (1 + t) * (1 - t + t ^ 2) = 1 + t ^ 3 := by ring
      _ = 1 := by rw [h3, add_zero]
  ⟨1 + t, 1 - t + t ^ 2, hmul, mul_comm (1 + t) _ ▸ hmul⟩

/-- Defining coercion of `Int.quadUnit` into `ZMod (p ^ (2 * k + 1))`. -/
theorem quadUnit_def {p k : ℕ} (hk : 1 ≤ k) (y : ZMod (p ^ (k + 1))) :
    (quadUnit hk y : ZMod (p ^ (2 * k + 1))) =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (2 * k + 1))) * (y.val : ZMod (p ^ (2 * k + 1))) := by rfl

/-- Value of the unit `Int.quadUnit hk y` in `ZMod (p ^ (2 * k + 1))`. -/
@[simp, grind =] theorem val_quadUnit {p k : ℕ} (hk : 1 ≤ k) (y : ZMod (p ^ (k + 1))) :
    ((quadUnit hk y : (ZMod (p ^ (2 * k + 1)))ˣ) : ZMod (p ^ (2 * k + 1))) =
      1 + ((p ^ k : ℕ) : ZMod (p ^ (2 * k + 1))) * (y.val : ZMod (p ^ (2 * k + 1))) := by rfl

/-- Value of the inverse unit `(Int.quadUnit hk y)⁻¹` in `ZMod (p ^ (2 * k + 1))`. -/
@[simp, grind =] theorem val_inv_quadUnit {p k : ℕ} (hk : 1 ≤ k) (y : ZMod (p ^ (k + 1))) :
    (((quadUnit hk y)⁻¹ : (ZMod (p ^ (2 * k + 1)))ˣ) : ZMod (p ^ (2 * k + 1))) =
      1 - ((p ^ k : ℕ) : ZMod (p ^ (2 * k + 1))) * (y.val : ZMod (p ^ (2 * k + 1))) +
        (((p ^ k : ℕ) : ZMod (p ^ (2 * k + 1))) * (y.val : ZMod (p ^ (2 * k + 1)))) ^ 2 := by rfl

private lemma odd_prime_pow_odd_fiber_sum {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) {v : (ZMod (p ^ (2 * k + 1)))ˣ}
    (hv : (a : ZMod (p ^ (2 * k + 1))) * (v : ZMod (p ^ (2 * k + 1))) ^ 2 = b) :
    (∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (2 * k + 1)))ˣ ↦
        ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) u =
          ZMod.unitsMap (pow_dvd_pow p (by omega : k ≤ 2 * k + 1)) v),
      ZMod.stdExpChar (p ^ (2 * k + 1))
        ((a : ZMod (p ^ (2 * k + 1))) * (u : ZMod (p ^ (2 * k + 1))) +
          (b : ZMod (p ^ (2 * k + 1))) * ↑u⁻¹)) =
      (p ^ k : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar *
        (quadraticChar (ZMod p) ((a : ZMod p) *
            (ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) v : ZMod p)) : ℂ) *
        ZMod.stdExpChar (p ^ (2 * k + 1))
          (2 * (a : ZMod (p ^ (2 * k + 1))) * (v : ZMod (p ^ (2 * k + 1)))) := by
  classical
  have hp : p.Prime := Fact.out
  let c := p ^ (2 * k + 1); let q := p ^ k; let d := p ^ (k + 1)
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  have hp_c : p ∣ c := dvd_pow_self p (by omega)
  have hqd : q * d = c := by dsimp only [q, d, c]; rw [← pow_add]; congr 1; omega
  let uMap : ZMod d → (ZMod c)ˣ := fun y ↦ v * quadUnit hk y
  have huMap_inj : Function.Injective uMap := fun y₁ y₂ heq ↦ by
    have hval := congrArg Units.val (mul_left_cancel heq)
    have hmul : ((q * y₁.val : ℕ) : ZMod c) = ((q * y₂.val : ℕ) : ZMod c) := by
      change (1 : ZMod c) + (q : ZMod c) * (y₁.val : ZMod c) =
        1 + (q : ZMod c) * (y₂.val : ZMod c) at hval
      push_cast; linear_combination hval
    have hpos_q : 0 < q := pow_pos hp.pos k
    have hnat := congrArg ZMod.val hmul
    rw [ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₁.val_lt hpos_q),
      ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₂.val_lt hpos_q)] at hnat
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hpos_q hnat)
  let S := Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v)
  have himg : Finset.univ.image uMap = S := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · rcases mem_image.mp hu with ⟨y, _, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hq1 : ZMod.unitsMap hq (quadUnit hk y) = 1 := Units.ext <| by
        rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hq)]
        change ZMod.castHom hq (ZMod q) (1 + (q : ZMod c) * (y.val : ZMod c)) = 1
        simp only [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [uMap]; rw [map_mul, hq1, mul_one]
    · rw [Finset.card_image_of_injective _ huMap_inj, card_univ, ZMod.card,
        card_fiber_surjective_monoidHom (ZMod.unitsMap_surjective hq),
        ZMod.card_ker_unitsMap_prime_pow_sub hp hk (by omega),
        show 2 * k + 1 - k = k + 1 by omega]
  change (∑ u ∈ S, ZMod.stdExpChar c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹)) = _
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ huMap_inj h)]
  have hbv : (b : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = (a : ZMod c) * (v : ZMod c) := by
    rw [← hv]; linear_combination (a : ZMod c) * (v : ZMod c) * v.val_inv
  have hdq_p : p ^ (2 * k) * p = c := by dsimp only [c]; rw [← pow_succ]
  let r_p : ZMod p := (a : ZMod p) * (ZMod.unitsMap hp_c v : ZMod p)
  have hterm (y : ZMod d) :
      ZMod.stdExpChar c ((a : ZMod c) * (uMap y : ZMod c) + (b : ZMod c) * ↑(uMap y)⁻¹) =
        ZMod.stdExpChar c (2 * (a : ZMod c) * (v : ZMod c)) *
          ZMod.stdExpChar p (r_p * (y.val : ZMod p) ^ 2) := by
    have hval : (uMap y : ZMod c) = (v : ZMod c) * (1 + (q : ZMod c) * (y.val : ZMod c)) := rfl
    have hinv : (↑(uMap y)⁻¹ : ZMod c) = ((v⁻¹ : (ZMod c)ˣ) : ZMod c) *
        (1 - (q : ZMod c) * (y.val : ZMod c) + ((q : ZMod c) * (y.val : ZMod c)) ^ 2) := by
      dsimp only [uMap]; rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
    have hq2 : (q : ZMod c) ^ 2 = ((p ^ (2 * k) : ℕ) : ZMod c) := by
      dsimp only [q]; push_cast; rw [← pow_mul, mul_comm k 2]
    have hphase : (a : ZMod c) * (uMap y : ZMod c) + (b : ZMod c) * ↑(uMap y)⁻¹ =
        2 * (a : ZMod c) * (v : ZMod c) +
          ((p ^ (2 * k) : ℕ) : ZMod c) * ((a : ZMod c) * (v : ZMod c) * (y.val : ZMod c) ^ 2) := by
      rw [hval, hinv, mul_pow, hq2]
      linear_combination (1 - (q : ZMod c) * (y.val : ZMod c) +
        ((p ^ (2 * k) : ℕ) : ZMod c) * (y.val : ZMod c) ^ 2) * hbv
    rw [hphase, ZMod.stdExpChar_add, ZMod.stdExpChar_mul_of_mul_eq hdq_p]
    congr 2; rw [← ZMod.castHom_apply (h := hp_c)]
    simp only [map_mul, map_pow, map_intCast, map_natCast]; rfl
  simp_rw [hterm, ← mul_sum]
  rw [ZMod.sum_comp_natCast_val (dvd_pow_self p (by omega) : p ∣ d)
      (fun z : ZMod p ↦ ZMod.stdExpChar p (r_p * z ^ 2)),
    show d / p = p ^ k by dsimp only [d]; rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
    nsmul_eq_mul, sum_stdExpChar_mul_sq_prime hp2
      (mul_ne_zero (fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0))
        (ZMod.unitsMap hp_c v).ne_zero)]
  push_cast; ring

/-- **Salié's closed form for odd exponents ($m = 2k + 1$)**: for odd prime $p$, $k \ge 1$,
$p \nmid a$, and $a w^2 \equiv b \pmod{p^{2k + 1}}$, $S(a, b; p^{2k + 1}) = p^k g(\chi_p,
\psi_p)(\chi_p(a w)\psi_{p^{2k + 1}}(2 a w) + \chi_p(-a w)\psi_{p^{2k + 1}}(-2 a w))$. -/
theorem kloostermanSum_odd_prime_pow_odd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) {w : (ZMod (p ^ (2 * k + 1)))ˣ}
    (hw : (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1))) ^ 2 = b) :
    kloostermanSum a b (p ^ (2 * k + 1)) =
      (p ^ k : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar *
        ((quadraticChar (ZMod p)
            ((a : ZMod p) *
              (ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) w : ZMod p)) : ℂ) *
          ZMod.stdExpChar (p ^ (2 * k + 1))
            (2 * (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1)))) +
          (quadraticChar (ZMod p)
            (-((a : ZMod p) *
              (ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) w : ZMod p))) : ℂ) *
          ZMod.stdExpChar (p ^ (2 * k + 1))
            (-(2 * (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1)))))) := by
  classical
  have hp : p.Prime := Fact.out
  let c := p ^ (2 * k + 1); let q := p ^ k; let d := p ^ (k + 1)
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : d * q = c := by dsimp only [d, q, c]; rw [← pow_add]; congr 1; omega
  have hd2 : c ∣ d ^ 2 := by dsimp only [c, d]; rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  let w₀ := ZMod.unitsMap hq w
  have hiff (u : (ZMod c)ˣ) :
      (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 ↔
        ZMod.unitsMap hq u = w₀ ∨ ZMod.unitsMap hq u = -w₀ := by
    rw [cast_stationary_iff_unitsMap_sq hq, ← unitsMap_mul_sq_of_eq hq hw,
      (ZMod.isUnit_intCast_prime_pow_of_not_dvd hp k ha).mul_right_inj]
    exact ⟨unit_eq_or_eq_neg_of_sq_eq_odd_prime_pow hp hp2 hk, fun h ↦ by
      rcases h with h | h
      · rw [h]
      · rw [h, Units.val_neg, neg_sq]⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = w₀))
      (Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = -w₀)) := by
    rw [disjoint_left]; intro u hu1 hu2; rw [mem_filter] at hu1 hu2
    exact unit_ne_neg_self_odd_prime_pow hp hp2 hk w₀ (hu1.2.symm.trans hu2.2)
  rw [kloostermanSum_eq_sum_stationary hdq hd2 a b]; simp_rw [hiff]
  rw [← sum_filter, filter_or, sum_union hdisj]
  have hf1 := odd_prime_pow_odd_fiber_sum hp2 hk ha hw
  have hf2 := odd_prime_pow_odd_fiber_sum hp2 hk ha (v := -w)
    (by rw [Units.val_neg, neg_sq]; exact hw)
  have hneg_map :
      (ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) (-w) : ZMod p) =
        -(ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) w : ZMod p) := by
    rw [ZMod.unitsMap_neg, Units.val_neg]
  rw [ZMod.unitsMap_neg hq w, hneg_map, Units.val_neg, mul_neg, mul_neg] at hf2
  rw [hf1, hf2]; ring

private lemma odd_prime_pow_odd_int_setup {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {a b r : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hr : ¬ (p : ℤ) ∣ r)
    (hmod : a * r ^ 2 ≡ b [ZMOD (p ^ (2 * k + 1) : ℕ)]) (hp2 : p ≠ 2) :
    kloostermanSum a b (p ^ (2 * k + 1)) =
      (p ^ k : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar *
        ((legendreSym p (a * r) : ℂ) *
            CircleMethod.stdExp (((2 * a * r : ℤ) : ℝ) / ((p ^ (2 * k + 1) : ℕ) : ℝ)) +
          (quadraticChar (ZMod p) (-1 : ZMod p) : ℂ) * (legendreSym p (a * r) : ℂ) *
            CircleMethod.stdExp (((-(2 * a * r : ℤ)) : ℝ) / ((p ^ (2 * k + 1) : ℕ) : ℝ))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨w, hw_val⟩ := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp (2 * k + 1) hr
  have hw : (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1))) ^ 2 = b := by
    rw [hw_val, ← Int.cast_pow, ← Int.cast_mul]
    exact (ZMod.intCast_eq_intCast_iff _ _ (p ^ (2 * k + 1))).mpr hmod
  have hp_dvd : p ∣ p ^ (2 * k + 1) := dvd_pow_self p (by omega)
  have hw_red : (ZMod.unitsMap hp_dvd w : ZMod p) = (r : ZMod p) := by
    rw [ZMod.unitsMap_val, hw_val, ZMod.cast_intCast hp_dvd]
  have hleg : quadraticChar (ZMod p) ((a : ZMod p) * (r : ZMod p)) = legendreSym p (a * r) := by
    rw [← Int.cast_mul]; rfl
  have hleg_neg : quadraticChar (ZMod p) (-((a : ZMod p) * (r : ZMod p))) =
      quadraticChar (ZMod p) (-1 : ZMod p) * legendreSym p (a * r) := by
    rw [show -((a : ZMod p) * (r : ZMod p)) = (-1 : ZMod p) * ((a : ZMod p) * (r : ZMod p)) by
      ring, map_mul, hleg]
  rw [kloostermanSum_odd_prime_pow_odd hp2 hk ha hw, hw_red, hleg, hleg_neg, hw_val,
    show 2 * (a : ZMod (p ^ (2 * k + 1))) * (r : ZMod (p ^ (2 * k + 1))) =
      ((2 * a * r : ℤ) : ZMod (p ^ (2 * k + 1))) by push_cast; ring,
    ← Int.cast_neg, ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast]
  push_cast; ring

/-- **Cosine closed form for $p \equiv 1 \pmod 4$**: for $k \ge 1$, $p \nmid a, r$, and $a r^2
\equiv b \pmod{p^{2k + 1}}$, $S(a, b; p^{2k + 1}) = 2 p^k \sqrt{p}\,(\frac{a r}{p})\cos(4\pi a r /
p^{2k + 1})$. -/
theorem kloostermanSum_odd_prime_pow_odd_eq_cos_of_mod_four_eq_one {p k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hk : 1 ≤ k) {a b r : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hr : ¬ (p : ℤ) ∣ r)
    (hmod : a * r ^ 2 ≡ b [ZMOD (p ^ (2 * k + 1) : ℕ)]) :
    kloostermanSum a b (p ^ (2 * k + 1)) =
      ((2 * (p : ℝ) ^ k * Real.sqrt p * (legendreSym p (a * r) : ℝ) *
          Real.cos (4 * Real.pi * (a : ℝ) * (r : ℝ) / ((p : ℝ) ^ (2 * k + 1))) : ℝ) : ℂ) := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by omega
  rw [odd_prime_pow_odd_int_setup hk ha hr hmod hp2,
    ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp2,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow (hp.odd_of_ne_two hp2),
    show (p - 1) / 2 % 2 = 0 by omega, pow_zero, one_mul,
    quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card,
    ZMod.χ₄_nat_one_mod_four hp4, Int.cast_one, one_mul, ← mul_add,
    neg_div, ← CircleMethod.two_mul_re_stdExp, stdExp_re,
    show 2 * Real.pi * (((2 * a * r : ℤ) : ℝ) / ((p ^ (2 * k + 1) : ℕ) : ℝ)) =
      4 * Real.pi * (a : ℝ) * (r : ℝ) / (p : ℝ) ^ (2 * k + 1) by push_cast; ring]
  push_cast; ring

/-- **Sine closed form for $p \equiv 3 \pmod 4$**: for $k \ge 1$, $p \nmid a, r$, and $a r^2
\equiv b \pmod{p^{2k + 1}}$, $S(a, b; p^{2k + 1}) = -2 p^k \sqrt{p}\,(\frac{a r}{p})\sin(4\pi a r /
p^{2k + 1})$. -/
theorem kloostermanSum_odd_prime_pow_odd_eq_sin_of_mod_four_eq_three {p k : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hk : 1 ≤ k) {a b r : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hr : ¬ (p : ℤ) ∣ r)
    (hmod : a * r ^ 2 ≡ b [ZMOD (p ^ (2 * k + 1) : ℕ)]) :
    kloostermanSum a b (p ^ (2 * k + 1)) =
      ((-2 * (p : ℝ) ^ k * Real.sqrt p * (legendreSym p (a * r) : ℝ) *
          Real.sin (4 * Real.pi * (a : ℝ) * (r : ℝ) / ((p : ℝ) ^ (2 * k + 1))) : ℝ) : ℂ) := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by omega
  rw [odd_prime_pow_odd_int_setup hk ha hr hmod hp2,
    ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp2,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow (hp.odd_of_ne_two hp2),
    show (p - 1) / 2 % 2 = 1 by omega, pow_one,
    quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card,
    ZMod.χ₄_nat_three_mod_four hp4, CircleMethod.stdExp_def, CircleMethod.stdExp_def]
  set θ : ℝ := 4 * Real.pi * (a : ℝ) * (r : ℝ) / ((p : ℝ) ^ (2 * k + 1))
  have hθ1 : 2 * (Real.pi : ℂ) * Complex.I *
      ((((2 * a * r : ℤ) : ℝ) / ((p ^ (2 * k + 1) : ℕ) : ℝ) : ℝ) : ℂ) =
      (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  have hθ2 : 2 * (Real.pi : ℂ) * Complex.I *
      ((((-((2 * a * r : ℤ) : ℝ)) / ((p ^ (2 * k + 1) : ℕ) : ℝ) : ℝ)) : ℂ) =
      ((-θ : ℝ) : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  rw [hθ1, hθ2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring_nf; rw [Complex.I_sq]; ring
end Int
