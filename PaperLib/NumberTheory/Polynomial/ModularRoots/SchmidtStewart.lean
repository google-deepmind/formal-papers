module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import PaperLib.NumberTheory.Polynomial.ModularRoots.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Data.ZMod.Count

/-!
# Hensel Lifting, Schmidt--Stewart Bounds, and Sharp Small-Degree Root Estimates

This module extends `PaperLib.NumberTheory.Polynomial.ModularRoots.Basic` with prime-power
congruence lifting and upper bounds on `PaperLib.Polynomial.modRootCount f (p ^ e)` for integral
polynomials $f \in \mathbb{Z}[X]$ and primes $p$.

## Main declarations

- `PaperLib.Polynomial.existsUnique_lift_mod_prime_pow`,
  `PaperLib.Polynomial.modRootCount_prime_pow_eq_of_forall_deriv_ne_zero`: simple-root Hensel
  lifting modulo prime powers $p^{k+1}$ ($k \ge 1$) and prime-power invariance
  `PaperLib.Polynomial.modRootCount f (p ^ e) = PaperLib.Polynomial.modRootCount f p` when every
  root modulo $p$ has $p \nmid f'(x)$.
- `PaperLib.Polynomial.modRootCount_prime_pow_le_schmidtStewart`,
  `PaperLib.Polynomial.schmidtStewart_exponent_eq_floor`,
  `PaperLib.Polynomial.modRootCount_prime_pow_le_schmidtStewart_floor`: the general
  Schmidt--Stewart bound
  `PaperLib.Polynomial.modRootCount f (p ^ e) ≤ D * p ^ ((D - 1) * e / D)` for degree-$D$
  polynomials not vanishing modulo $p$, together with the real floor identity
  `⌊((D - 1 : ℝ) / D) * e⌋₊`.
- `PaperLib.Polynomial.modRootCount_prime_pow_le_two_of_degree_two`,
  `PaperLib.Polynomial.modRootCount_prime_pow_le_pow_pred_of_degree_two`: sharp quadratic bounds
  depending on whether $p \nmid \Delta_f$ (`≤ 2`) or $p \mid \Delta_f$ (`≤ p ^ (e - 1)`), valid
  for all primes including $p = 2$ and $p \mid \mathrm{lc}(f)$.
- `PaperLib.Polynomial.modRootCount_prime_pow_cubic_sum_le`: sharp cubic local reciprocal sum
  bound over $p, p^2, p^3$ via Hasse-derivative Taylor lifting, valid for all primes including
  $p = 2, 3$ and $p \mid \mathrm{lc}(f)$.
- `PaperLib.Polynomial.modRootCount_X_pow_prime_pow`,
  `PaperLib.Polynomial.modRootCount_X_sq_nine`,
  `PaperLib.Polynomial.modRootCount_X_cube_twentySeven`,
  `PaperLib.Polynomial.modRootCount_X_cube_sum_three`: sharpness formula for $X^D$ modulo $p^e$
  and concrete witnesses at $p = 3$ and $D = 2, 3$.

## References

- Wolfgang M. Schmidt and Cameron L. Stewart, *Congruences, Trees, and p-adic Integers*,
  Transactions of the American Mathematical Society, 1997,
  doi:10.1090/s0002-9947-97-01547-x.
- Cameron L. Stewart, *On the Number of Solutions of Polynomial Congruences and Thue Equations*,
  Journal of the American Mathematical Society, 1991,
  doi:10.1090/s0894-0347-1991-1119199-x.
- Christopher Hooley, *On the distribution of the roots of polynomial congruences*,
  Mathematika, 1964, doi:10.1112/s0025579300003466.
- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*,
  Springer-Verlag, New York, 1982, doi:10.1007/978-1-4757-1779-2.
- Godfrey H. Hardy and Edward M. Wright, *An Introduction to the Theory of Numbers*,
  Oxford University Press, Oxford, 2008, doi:10.1093/oso/9780199219858.001.0001.
- Tom M. Apostol, *Introduction to Analytic Number Theory*,
  Springer-Verlag, New York, 1976, doi:10.1007/978-3-662-28579-4.
* Philipp Habegger, *Counting Integral Matrices with Given Cubic Characteristic Polynomial*,
  arXiv:2610.34973 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Private Congruence and Fiber Helpers -/

private lemma ringHom_eval_map_intCast {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (f : ℤ[X]) (x : R) :
    ψ ((f.map (Int.castRingHom R)).eval x) = (f.map (Int.castRingHom S)).eval (ψ x) := by
  rw [eval_map, hom_eval₂, RingHom.ext_int (ψ.comp (Int.castRingHom R)) (Int.castRingHom S),
    ← eval_map]

private lemma eval_map_intCast_eq_intCast (f : ℤ[X]) (r : ℕ) (x : ℤ) :
    (f.map (Int.castRingHom (ZMod r))).eval (x : ZMod r) = ((f.eval x : ℤ) : ZMod r) := by
  rw [eval_map]
  exact eval₂_at_apply (Int.castRingHom (ZMod r)) x

private lemma eval_map_intCast_eq_zero_iff (f : ℤ[X]) (r : ℕ) (x : ℤ) :
    (f.map (Int.castRingHom (ZMod r))).eval (x : ZMod r) = 0 ↔ (r : ℤ) ∣ f.eval x := by
  rw [eval_map_intCast_eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma natCast_val_cast_eq {m n : ℕ} [NeZero n] (hmn : m ∣ n) (x : ZMod n) :
    (x.val : ZMod m) = (ZMod.cast x : ZMod m) := by
  rw [← ZMod.castHom_apply (h := hmn) x, ZMod.castHom_apply, ZMod.natCast_val]

private lemma cast_zmod_pow_one_eq_iff {p n : ℕ} [NeZero n] (hp : p ∣ n)
    (x : ZMod n) (x₀ : ℤ) :
    (ZMod.cast x : ZMod (p ^ 1)) = (x₀ : ZMod (p ^ 1)) ↔ (x.val : ZMod p) = (x₀ : ZMod p) := by
  rw [← natCast_val_cast_eq (by simpa [pow_one] using hp), ← Int.cast_natCast x.val,
    ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_one,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_natCast]

private lemma card_filter_natCast_val_eq_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n)
    (Q : ZMod m → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (ZMod n)).filter fun x ↦ Q (x.val : ZMod m)).card =
      (n / m) * ((Finset.univ : Finset (ZMod m)).filter Q).card := by
  have hmul := ZMod.mul_card_filter_natCast_val hmn Q
  have hdiv : n = m * (n / m) := (Nat.mul_div_cancel' hmn).symm
  conv_rhs at hmul => rw [hdiv, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) hmul

private lemma dvd_pow_add_one_sub_of_dvd_mul {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e)
    {a b : ℤ} (ha : ¬ (p : ℤ) ^ k ∣ a) (hab : (p : ℤ) ^ e ∣ a * b) :
    (p : ℤ) ^ (e - k + 1) ∣ b := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero _)
  have ha_abs0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  rcases eq_or_ne b 0 with rfl | hb0
  · exact dvd_zero _
  have hb_abs0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
  have ha_nat : ¬ p ^ k ∣ a.natAbs := fun h ↦ ha (Int.ofNat_dvd_left.mpr h)
  have hab_nat : p ^ e ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hab
  have ha_fac : a.natAbs.factorization p < k := by
    by_contra hge
    exact ha_nat ((hp.pow_dvd_iff_le_factorization ha_abs0).mpr (not_lt.mp hge))
  have hab_fac : e ≤ (a.natAbs * b.natAbs).factorization p :=
    (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha_abs0 hb_abs0)).mp hab_nat
  rw [Nat.factorization_mul ha_abs0 hb_abs0, FunLike.coe_add, Pi.add_apply] at hab_fac
  have hb_fac : e - k + 1 ≤ b.natAbs.factorization p := by omega
  exact Int.ofNat_dvd_left.mpr ((hp.pow_dvd_iff_le_factorization hb_abs0).mpr hb_fac)

/-! ### Simple-Root Hensel Lifting -/

/-- Simple-root Hensel lifting modulo prime powers: if $p$ is prime, $k \ge 1$,
$f(x_0) \equiv 0 \pmod{p^k}$, and $p \nmid f'(x_0)$, then there exists a unique residue class
$x \in \mathbb{Z}/p^{k+1}\mathbb{Z}$ satisfying $x \equiv x_0 \pmod{p^k}$ and
$f(x) \equiv 0 \pmod{p^{k+1}}$. -/
theorem existsUnique_lift_mod_prime_pow (f : ℤ[X]) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (x₀ : ℤ) (hx₀ : (p : ℤ) ^ k ∣ f.eval x₀)
    (hderiv : ¬ (p : ℤ) ∣ f.derivative.eval x₀) :
    ∃! x : ZMod (p ^ (k + 1)),
      (ZMod.cast x : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) ∧
        (f.map (Int.castRingHom (ZMod (p ^ (k + 1))))).eval x = 0 := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_nz : NeZero p := ⟨hp_ne⟩
  have _hpk_nz : NeZero (p ^ k) := ⟨pow_ne_zero k hp_ne⟩
  have _hpk1_nz : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp_ne⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
  obtain ⟨u, hu⟩ := hx₀
  have hderiv_nz : ((f.derivative.eval x₀ : ℤ) : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let t₀ : ZMod p := -(u : ZMod p) * ((f.derivative.eval x₀ : ℤ) : ZMod p)⁻¹
  let x : ZMod (p ^ (k + 1)) := ((x₀ + (p : ℤ) ^ k * (t₀.val : ℤ) : ℤ) : ZMod (p ^ (k + 1)))
  have hlin_zero : (p : ℤ) ∣ u + f.derivative.eval x₀ * (t₀.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [t₀]
    rw [neg_mul, mul_neg, mul_comm (u : ZMod p), ← mul_assoc, mul_inv_cancel₀ hderiv_nz,
      one_mul, add_neg_cancel]
  have hcong : ∀ s : ℤ, (p : ℤ) ^ (k + 1) ∣ f.eval (x₀ + (p : ℤ) ^ k * s) ↔
      (p : ℤ) ∣ u + f.derivative.eval x₀ * s := by
    intro s
    obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add f x₀ ((p : ℤ) ^ k * s)
    have hsq : (p : ℤ) ^ (k + 1) ∣ c * ((p : ℤ) ^ k * s) ^ 2 := by
      have hpow : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow (p : ℤ) (by omega)
      have hmul : c * ((p : ℤ) ^ k * s) ^ 2 = (p : ℤ) ^ (2 * k) * (c * s ^ 2) := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
        ring
      rw [hmul]
      exact dvd_mul_of_dvd_left hpow _
    have hlin : f.derivative.eval x₀ * ((p : ℤ) ^ k * s) + f.eval x₀ =
        (p : ℤ) ^ k * (u + f.derivative.eval x₀ * s) := by
      rw [hu]
      ring
    rw [← hc, add_assoc, hlin, dvd_add_right hsq]
    have hpow_eq : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := by rw [pow_succ]
    rw [hpow_eq]
    have hpk_ne : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp_ne)
    exact mul_dvd_mul_iff_left hpk_ne
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · rw [← ZMod.castHom_apply (h := hdvd) x]
    change (ZMod.castHom hdvd (ZMod (p ^ k)))
      ((x₀ + (p : ℤ) ^ k * (t₀.val : ℤ) : ℤ) : ZMod (p ^ (k + 1))) = (x₀ : ZMod (p ^ k))
    rw [map_intCast]
    push_cast
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  · rw [eval_map_intCast_eq_zero_iff]
    push_cast
    exact (hcong (t₀.val : ℤ)).mpr hlin_zero
  · rintro y ⟨hy_cast, hy_eval⟩
    let y₀ : ℤ := ZMod.cast y
    have hy₀_cast : (y₀ : ZMod (p ^ (k + 1))) = y := ZMod.intCast_zmod_cast y
    have hy₀_k : (y₀ : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) := by
      have h1 := congrArg (ZMod.castHom hdvd (ZMod (p ^ k))) hy₀_cast
      rw [map_intCast, ZMod.castHom_apply] at h1
      exact h1.trans hy_cast
    have hdvd_diff : (p : ℤ) ^ k ∣ y₀ - x₀ := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy₀_k, sub_self]
    obtain ⟨s, hs⟩ := hdvd_diff
    have hy₀_eq : y₀ = x₀ + (p : ℤ) ^ k * s := by linarith
    have heval_y₀ : (p : ℤ) ^ (k + 1) ∣ f.eval (x₀ + (p : ℤ) ^ k * s) := by
      rw [← hy₀_eq, ← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, hy₀_cast]
      exact hy_eval
    have hs_dvd : (p : ℤ) ∣ u + f.derivative.eval x₀ * s := (hcong s).mp heval_y₀
    have hs_zmod : (s : ZMod p) = t₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hs_dvd
      push_cast at hs_dvd
      have hsol : ((f.derivative.eval x₀ : ℤ) : ZMod p) * (s : ZMod p) = -(u : ZMod p) :=
        eq_neg_of_add_eq_zero_right hs_dvd
      have hsol2 := congrArg (((f.derivative.eval x₀ : ℤ) : ZMod p)⁻¹ * ·) hsol
      rw [← mul_assoc, inv_mul_cancel₀ hderiv_nz, one_mul] at hsol2
      rw [hsol2]
      simp [t₀, mul_comm, neg_mul]
    have hdvd_st : (p : ℤ) ∣ s - (t₀.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hs_zmod, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := hdvd_st
    have hdiff_pk1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣ y₀ - (x₀ + (p : ℤ) ^ k * (t₀.val : ℤ)) := by
      refine ⟨w, ?_⟩
      calc y₀ - (x₀ + (p : ℤ) ^ k * (t₀.val : ℤ))
          = (p : ℤ) ^ k * (s - (t₀.val : ℤ)) := by rw [hy₀_eq]; ring
        _ = (p : ℤ) ^ k * ((p : ℤ) * w) := by rw [hw]
        _ = ((p ^ (k + 1) : ℕ) : ℤ) * w := by push_cast; ring
    rw [← hy₀_cast, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdiff_pk1

/-- Prime-power root count invariance under simple-root Hensel lifting: for prime $p$ and
$f \in \mathbb{Z}[X]$, if every root $x \in \mathbb{Z}$ of $f(x) \equiv 0 \pmod p$ satisfies
$p \nmid f'(x)$, then
`PaperLib.Polynomial.modRootCount f (p ^ e) = PaperLib.Polynomial.modRootCount f p` for every
$e \ge 1$. -/
theorem modRootCount_prime_pow_eq_of_forall_deriv_ne_zero (f : ℤ[X]) {p : ℕ} (hp : p.Prime)
    (hderiv : ∀ x : ℤ, (p : ℤ) ∣ f.eval x → ¬ (p : ℤ) ∣ f.derivative.eval x)
    {e : ℕ} (he : 1 ≤ e) :
    modRootCount f (p ^ e) = modRootCount f p := by
  have step : ∀ k : ℕ, 1 ≤ k → modRootCount f (p ^ (k + 1)) = modRootCount f (p ^ k) := by
    intro k hk
    have hpk_nz : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have hpk1_nz : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
    have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    rw [modRootCount_eq_card_zmod, modRootCount_eq_card_zmod]
    refine Finset.card_bij (fun x _ ↦ (ZMod.cast x : ZMod (p ^ k))) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ hcast ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hred := ringHom_eval_map_intCast (ZMod.castHom hdvd (ZMod (p ^ k))) f x
      rw [hx, map_zero, ZMod.castHom_apply] at hred
      exact hred.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      let y : ZMod (p ^ k) := ZMod.cast x₁
      let x₀ : ℤ := ZMod.cast y
      have hy_eq : (x₀ : ZMod (p ^ k)) = y := ZMod.intCast_zmod_cast y
      have hred := ringHom_eval_map_intCast (ZMod.castHom hdvd (ZMod (p ^ k))) f x₁
      rw [hx₁, map_zero, ZMod.castHom_apply] at hred
      have hx₀_eval : (p : ℤ) ^ k ∣ f.eval x₀ := by
        rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, hy_eq]
        exact hred.symm
      have hx₀_p : (p : ℤ) ∣ f.eval x₀ :=
        dvd_trans (dvd_pow_self (p : ℤ) (Nat.ne_zero_of_lt hk)) hx₀_eval
      obtain ⟨u, _, hu_uniq⟩ :=
        existsUnique_lift_mod_prime_pow f hp hk x₀ hx₀_eval (hderiv x₀ hx₀_p)
      have hx₁_u : x₁ = u := hu_uniq x₁ ⟨hy_eq.symm, hx₁⟩
      have hx₂_u : x₂ = u := hu_uniq x₂ ⟨hcast.symm.trans hy_eq.symm, hx₂⟩
      exact hx₁_u.trans hx₂_u.symm
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let x₀ : ℤ := ZMod.cast y
      have hy_eq : (x₀ : ZMod (p ^ k)) = y := ZMod.intCast_zmod_cast y
      have hx₀_eval : (p : ℤ) ^ k ∣ f.eval x₀ := by
        rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, hy_eq]
        exact hy
      have hx₀_p : (p : ℤ) ∣ f.eval x₀ :=
        dvd_trans (dvd_pow_self (p : ℤ) (Nat.ne_zero_of_lt hk)) hx₀_eval
      obtain ⟨x, ⟨hx_cast, hx_eval⟩, _⟩ :=
        existsUnique_lift_mod_prime_pow f hp hk x₀ hx₀_eval (hderiv x₀ hx₀_p)
      refine ⟨x, ?_, hx_cast.trans hy_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx_eval
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, step (m + 1) (Nat.le_add_left 1 m)]
    exact ih (Nat.le_add_left 1 m)

/-! ### General Schmidt--Stewart Prime-Power Root Bound -/

private lemma schmidtStewart_deg_one {f : ℤ[X]} (hdeg : f.degree = 1) {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) {e : ℕ} (he : 1 ≤ e) :
    modRootCount f (p ^ e) ≤ 1 := by
  have hpe_nz : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hf_le : f.degree ≤ 1 := hdeg.le
  have hform : f = C (f.coeff 1) * X + C (f.coeff 0) := eq_X_add_C_of_degree_le_one hf_le
  have hnat : f.natDegree = 1 := natDegree_eq_of_degree_eq_some hdeg
  by_cases ha1 : (p : ℤ) ∣ f.coeff 1
  · have ha0 : ¬ (p : ℤ) ∣ f.coeff 0 := by
      intro ha0
      apply hf
      rw [← not_ne_iff, map_intCastRingHom_zmod_ne_zero_iff]
      push Not
      intro i
      rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi0
        exact ha0
      · exact ha1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact dvd_zero _
    have hzero : modRootCount f (p ^ e) = 0 := by
      rw [modRootCount_eq_card_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hdvd
      have hp_dvd_pe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self (p : ℤ) (Nat.ne_zero_of_lt he)
      have hp_eval : (p : ℤ) ∣ f.eval (x : ℤ) := dvd_trans hp_dvd_pe hdvd
      have heval : f.eval (x : ℤ) = f.coeff 1 * (x : ℤ) + f.coeff 0 := by
        conv_lhs => rw [hform]
        simp
      rw [heval] at hp_eval
      exact ha0 ((dvd_add_right (dvd_mul_of_dvd_left ha1 _)).mp hp_eval)
    omega
  · have ha1_unit : IsUnit ((f.coeff 1 : ℤ) : ZMod (p ^ e)) := by
      have hnat_cop : Nat.Coprime (f.coeff 1).natAbs p :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ha1 (Int.ofNat_dvd_left.mpr h)).symm
      have hcop : IsCoprime (f.coeff 1) ((p ^ e : ℕ) : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (hnat_cop.pow_right e)
      obtain ⟨u, v, huv⟩ := hcop
      refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ e)), ?_⟩
      have huv' := congrArg (Int.cast : ℤ → ZMod (p ^ e)) huv
      push_cast at huv'
      rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero, mul_comm] at huv'
      exact huv'
    rw [modRootCount_eq_card_zmod]
    let u := ha1_unit.unit
    have hu : (u : ZMod (p ^ e)) = ((f.coeff 1 : ℤ) : ZMod (p ^ e)) := ha1_unit.unit_spec
    have hinv : (u : ZMod (p ^ e)) * (↑(u⁻¹) : ZMod (p ^ e)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsub : ((Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
        (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0) ⊆
        {-((↑(u⁻¹) : ZMod (p ^ e)) * ((f.coeff 0 : ℤ) : ZMod (p ^ e)))} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
      have heval : (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x =
          ((f.coeff 1 : ℤ) : ZMod (p ^ e)) * x + ((f.coeff 0 : ℤ) : ZMod (p ^ e)) := by
        conv_lhs => rw [hform]
        simp
      rw [heval] at hx
      have hx' : ((f.coeff 1 : ℤ) : ZMod (p ^ e)) * x = -((f.coeff 0 : ℤ) : ZMod (p ^ e)) :=
        eq_neg_of_add_eq_zero_left hx
      rw [← hu, mul_comm (u : ZMod (p ^ e)) x] at hx'
      have hx'' := congrArg (fun z ↦ z * (↑(u⁻¹) : ZMod (p ^ e))) hx'
      rw [mul_assoc, hinv, mul_one, neg_mul, mul_comm] at hx''
      exact hx''
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma schmidtStewart_exp_r1 {D e k : ℕ} (hD : 2 ≤ D) (hk : k = e / D + 1) :
    e - k ≤ (D - 1) * e / D := by
  have hDpos : 0 < D := by omega
  have hdiv := Nat.div_add_mod e D
  have hmod : e % D < D := Nat.mod_lt e hDpos
  rw [Nat.le_div_iff_mul_le hDpos]
  subst hk
  rcases le_or_gt (e / D + 1) e with hle | hlt
  · zify [hD, show 1 ≤ D by omega, hle]
    zify at hdiv hmod
    nlinarith
  · have hsub0 : e - (e / D + 1) = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [hsub0, zero_mul]
    exact Nat.zero_le _

private lemma schmidtStewart_exp_r2 {D e k : ℕ} (hD : 2 ≤ D) (he : 1 ≤ e) (hk : k = e / D + 1) :
    k - 1 + (D - 2) * (e - k + 1) / (D - 1) ≤ (D - 1) * e / D := by
  have hDpos : 0 < D := by omega
  have hD1pos : 0 < D - 1 := by omega
  have hk_ge : 1 ≤ k := by rw [hk]; exact Nat.le_add_left 1 _
  have hq_le : e / D ≤ e - 1 := by
    rcases eq_or_ne e 1 with rfl | _
    · simp [Nat.div_eq_of_lt hD]
    · have h2 : e / D ≤ e / 2 := Nat.div_le_div_left hD (by omega)
      have h2_lt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
      omega
  have hk_le : k ≤ e := by rw [hk]; omega
  have he'_eq : e - k + 1 = e - (k - 1) := by omega
  have hadd_div : k - 1 + (D - 2) * (e - k + 1) / (D - 1) =
      ((D - 1) * (k - 1) + (D - 2) * (e - k + 1)) / (D - 1) := by
    rw [Nat.mul_add_div hD1pos]
  have hnum_eq : (D - 1) * (k - 1) + (D - 2) * (e - k + 1) = (D - 2) * e + (k - 1) := by
    rw [he'_eq]
    zify [show 2 ≤ D by omega, show 1 ≤ D by omega, show k - 1 ≤ e by omega]
    ring
  rw [hadd_div, hnum_eq, Nat.le_div_iff_mul_le hDpos]
  set q := ((D - 2) * e + (k - 1)) / (D - 1)
  have hq_mul : (D - 1) * q ≤ (D - 2) * e + (k - 1) := Nat.mul_div_le _ _
  have hq_mulD : D * ((D - 1) * q) ≤ D * ((D - 2) * e + (k - 1)) := Nat.mul_le_mul_left D hq_mul
  have hk1_mul : D * (k - 1) ≤ e := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.mul_div_le e D
  have hcomb : D * ((D - 2) * e + (k - 1)) ≤ (D - 1) * ((D - 1) * e) := by
    zify [show 2 ≤ D by omega, show 1 ≤ D by omega] at hk1_mul ⊢
    nlinarith
  have hstep : (D - 1) * (q * D) ≤ (D - 1) * ((D - 1) * e) := by
    calc (D - 1) * (q * D) = D * ((D - 1) * q) := by ring
      _ ≤ D * ((D - 2) * e + (k - 1)) := hq_mulD
      _ ≤ (D - 1) * ((D - 1) * e) := hcomb
  exact Nat.le_of_mul_le_mul_left hstep hD1pos

private lemma schmidtStewart_quotient_poly {d e : ℕ} (he0 : e ≠ 0) {f : ℤ[X]}
    (hdeg : f.degree = ((d + 1 : ℕ) : WithBot ℕ)) {p : ℕ}
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) {x₀ : ℤ} (hx₀_dvd : (p : ℤ) ^ e ∣ f.eval x₀) :
    ∃ g : ℤ[X], f - C (f.eval x₀) = (X - C x₀) * g ∧
      g.degree = (d : WithBot ℕ) ∧ g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  obtain ⟨g, hf_sub⟩ := _root_.Polynomial.X_sub_C_dvd_sub_C_eval (a := x₀) (p := f)
  have hdeg_sub : (f - C (f.eval x₀)).degree = ((d + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt]
    · exact hdeg
    · refine degree_C_le.trans_lt ?_
      rw [hdeg]
      exact WithBot.coe_lt_coe.mpr (Nat.succ_pos d)
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf_sub
    rw [hf_sub, degree_zero] at hdeg_sub
    exact absurd hdeg_sub WithBot.bot_ne_coe
  have hg_deg : g.degree = (d : WithBot ℕ) := by
    have hmul_deg := degree_mul (p := X - C x₀) (q := g)
    rw [← hf_sub, hdeg_sub, degree_X_sub_C] at hmul_deg
    cases hgd : g.degree with
    | bot => exact absurd (degree_eq_bot.mp hgd) hg0
    | coe m =>
      rw [hgd, ← WithBot.coe_one, ← WithBot.coe_add] at hmul_deg
      have hdm : d + 1 = 1 + m := Nat.cast_inj.mp hmul_deg
      exact congrArg Nat.cast (by omega : m = d)
  have hg_nz : g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hgz
    apply hf
    have hf_eq : f = (X - C x₀) * g + C (f.eval x₀) := eq_add_of_sub_eq hf_sub
    have hp_eval : (p : ℤ) ∣ f.eval x₀ := dvd_trans (dvd_pow_self (p : ℤ) he0) hx₀_dvd
    have hC0 : (C (f.eval x₀)).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [map_C, eq_intCast, C_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hp_eval
    rw [hf_eq, _root_.Polynomial.map_add, _root_.Polynomial.map_mul, hgz, mul_zero, zero_add, hC0]
  exact ⟨g, hf_sub, hg_deg, hg_nz⟩

private lemma schmidtStewart_card_filter_cast_le {d e k p : ℕ} (hp : p.Prime) (hD2 : 2 ≤ d + 1)
    (hk_eq : k = e / (d + 1) + 1) (hk_le : k ≤ e) [NeZero (p ^ e)] [NeZero (p ^ k)]
    (S : Finset (ZMod (p ^ e))) (x₀ : ℤ) :
    (S.filter fun x ↦ (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k))).card ≤
      p ^ ((d + 1 - 1) * e / (d + 1)) := by
  have hsub1 : (S.filter fun x ↦ (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k))) ⊆
      (Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
        (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hfib1 := card_filter_natCast_val_eq_mul (pow_dvd_pow p hk_le)
    (fun y : ZMod (p ^ k) ↦ y = (x₀ : ZMod (p ^ k)))
  have hdiv_pow : p ^ e / p ^ k = p ^ (e - k) := by
    rw [← Nat.pow_sub_mul_pow p hk_le, Nat.mul_div_cancel _ (pow_pos hp.pos k)]
  have hcard_one : ((Finset.univ : Finset (ZMod (p ^ k))).filter fun y ↦
      y = (x₀ : ZMod (p ^ k))).card = 1 := by
    simp [Finset.filter_eq']
  rw [hdiv_pow, hcard_one, mul_one] at hfib1
  have hexp1 : e - k ≤ (d + 1 - 1) * e / (d + 1) := schmidtStewart_exp_r1 hD2 hk_eq
  exact (Finset.card_le_card hsub1).trans (hfib1.le.trans (Nat.pow_le_pow_right hp.pos hexp1))

/-- **Schmidt--Stewart prime-power root bound**: for any integer polynomial $f \in \mathbb{Z}[X]$ of
degree $D \ge 1$ and any prime $p$ with $f \not\equiv 0 \pmod p$, the modular root count modulo
$p^e$ ($e \ge 0$) satisfies
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤ D * p ^ ((D - 1) * e / D)`. -/
theorem modRootCount_prime_pow_le_schmidtStewart {D : ℕ} (hD : 1 ≤ D) {f : ℤ[X]}
    (hdeg : f.degree = (D : WithBot ℕ)) {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) (e : ℕ) :
    modRootCount f (p ^ e) ≤ D * p ^ ((D - 1) * e / D) := by
  induction D, hD using Nat.le_induction generalizing f e with
  | base =>
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    · simpa using schmidtStewart_deg_one hdeg hp hf (Nat.pos_of_ne_zero he0)
  | succ d hd ih =>
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    have he : 1 ≤ e := Nat.pos_of_ne_zero he0
    rcases Nat.eq_zero_or_pos (modRootCount f (p ^ e)) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    have hp_ne : p ≠ 0 := hp.ne_zero
    have hpe_nz : NeZero (p ^ e) := ⟨pow_ne_zero e hp_ne⟩
    rw [modRootCount_eq_card_range] at hpos
    obtain ⟨x₀n, hx₀_mem⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_range] at hx₀_mem
    let x₀ : ℤ := (x₀n : ℤ)
    have hx₀_dvd : (p : ℤ) ^ e ∣ f.eval x₀ := by simpa [Nat.cast_pow, x₀] using hx₀_mem.2
    obtain ⟨g, hf_sub, hg_deg, hg_nz⟩ := schmidtStewart_quotient_poly he0 hdeg hf hx₀_dvd
    let k : ℕ := e / (d + 1) + 1
    have hk_eq : k = e / (d + 1) + 1 := rfl
    have hk_ge : 1 ≤ k := Nat.le_add_left 1 _
    have hk_le : k ≤ e := by
      have hq_le : e / (d + 1) ≤ e - 1 := by
        rcases eq_or_ne e 1 with rfl | _
        · simp [Nat.div_eq_of_lt (show 1 < d + 1 by omega)]
        · have h2 : e / (d + 1) ≤ e / 2 := Nat.div_le_div_left (by omega) (by omega)
          have h2_lt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
          omega
      omega
    have hpk_nz : NeZero (p ^ k) := ⟨pow_ne_zero k hp_ne⟩
    have hD2 : 2 ≤ d + 1 := by omega
    let S := (Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
      (f.map (Int.castRingHom (ZMod (p ^ e)))).eval x = 0
    have hcard_S : modRootCount f (p ^ e) = S.card := by
      rw [modRootCount_eq_card_zmod]
    let S₁ := S.filter fun x ↦ (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k))
    let S₂ := S.filter fun x ↦ ¬ ((x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)))
    have hpart : S.card = S₁.card + S₂.card :=
      (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun x ↦ (x.val : ZMod (p ^ k)) = (x₀ : ZMod (p ^ k)))).symm
    have hS₁ : S₁.card ≤ p ^ ((d + 1 - 1) * e / (d + 1)) :=
      schmidtStewart_card_filter_cast_le hp hD2 hk_eq hk_le S x₀
    let e' : ℕ := e - k + 1
    have he'_le : e' ≤ e := by omega
    have he'_nz : NeZero (p ^ e') := ⟨pow_ne_zero e' hp_ne⟩
    have hS₂ : S₂.card ≤ d * p ^ ((d + 1 - 1) * e / (d + 1)) := by
      have hsub2 : S₂ ⊆ (Finset.univ : Finset (ZMod (p ^ e))).filter fun x ↦
          (g.map (Int.castRingHom (ZMod (p ^ e')))).eval (x.val : ZMod (p ^ e')) = 0 := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, S] at hx ⊢
        have hx_eval : (p : ℤ) ^ e ∣ f.eval (x.val : ℤ) := by
          rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, Int.cast_natCast,
            ZMod.natCast_zmod_val]
          exact hx.1
        have hnot_dvd : ¬ (p : ℤ) ^ k ∣ ((x.val : ℤ) - x₀) := by
          intro hpk_dvd
          apply hx.2
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
            at hpk_dvd
          simpa using hpk_dvd
        have hdvd_mul : (p : ℤ) ^ e ∣ ((x.val : ℤ) - x₀) * g.eval (x.val : ℤ) := by
          have hid : ((x.val : ℤ) - x₀) * g.eval (x.val : ℤ) = f.eval (x.val : ℤ) - f.eval x₀ := by
            have := congrArg (eval (x.val : ℤ)) hf_sub
            simpa using this.symm
          rw [hid]
          exact dvd_sub hx_eval hx₀_dvd
        have hg_dvd : (p : ℤ) ^ e' ∣ g.eval (x.val : ℤ) :=
          dvd_pow_add_one_sub_of_dvd_mul hp hk_le hnot_dvd hdvd_mul
        rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff] at hg_dvd
        simpa using hg_dvd
      have hfib2 := card_filter_natCast_val_eq_mul (pow_dvd_pow p he'_le)
        (fun y : ZMod (p ^ e') ↦ (g.map (Int.castRingHom (ZMod (p ^ e')))).eval y = 0)
      have hdiv_pow2 : p ^ e / p ^ e' = p ^ (k - 1) := by
        have hk1_eq : e - e' = k - 1 := by omega
        rw [← Nat.pow_sub_mul_pow p he'_le, hk1_eq, Nat.mul_div_cancel _ (pow_pos hp.pos e')]
      rw [hdiv_pow2, ← modRootCount_eq_card_zmod] at hfib2
      have hIH := ih hg_deg hg_nz e'
      have hexp2 : k - 1 + (d - 1) * e' / d ≤ (d + 1 - 1) * e / (d + 1) := by
        simpa [Nat.add_sub_cancel] using schmidtStewart_exp_r2 hD2 he hk_eq
      calc S₂.card
          ≤ p ^ (k - 1) * modRootCount g (p ^ e') := (Finset.card_le_card hsub2).trans_eq hfib2
        _ ≤ p ^ (k - 1) * (d * p ^ ((d - 1) * e' / d)) := Nat.mul_le_mul_left _ hIH
        _ = d * p ^ (k - 1 + (d - 1) * e' / d) := by rw [pow_add]; ring
        _ ≤ d * p ^ ((d + 1 - 1) * e / (d + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hexp2)
    calc modRootCount f (p ^ e)
        = S₁.card + S₂.card := hcard_S.trans hpart
      _ ≤ p ^ ((d + 1 - 1) * e / (d + 1)) + d * p ^ ((d + 1 - 1) * e / (d + 1)) :=
        Nat.add_le_add hS₁ hS₂
      _ = (d + 1) * p ^ ((d + 1 - 1) * e / (d + 1)) := by ring

/-- Equivalence between the integer-division Schmidt--Stewart exponent `(D - 1) * e / D` and the
real floor `⌊((D - 1 : ℝ) / D) * e⌋₊` for $D \ge 1$. -/
lemma schmidtStewart_exponent_eq_floor {D : ℕ} (hD : 1 ≤ D) (e : ℕ) :
    (D - 1) * e / D = ⌊((D - 1 : ℝ) / D) * e⌋₊ := by
  have hcast : ((D - 1 : ℝ) / D) * e = (((D - 1) * e : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hD, Nat.cast_one, div_mul_eq_mul_div]
  rw [hcast, Nat.floor_div_eq_div]

/-- **Schmidt--Stewart prime-power root bound (real-floor form)**: for any integer polynomial
$f \in \mathbb{Z}[X]$ of degree $D \ge 1$ and any prime $p$ with $f \not\equiv 0 \pmod p$,
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤ D * p ^ ⌊((D - 1 : ℝ) / D) * e⌋₊`. -/
theorem modRootCount_prime_pow_le_schmidtStewart_floor {D : ℕ} (hD : 1 ≤ D) {f : ℤ[X]}
    (hdeg : f.degree = (D : WithBot ℕ)) {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) (e : ℕ) :
    modRootCount f (p ^ e) ≤ D * p ^ ⌊((D - 1 : ℝ) / D) * e⌋₊ := by
  rw [← schmidtStewart_exponent_eq_floor hD e]
  exact modRootCount_prime_pow_le_schmidtStewart hD hdeg hp hf e

/-! ### Sharp Quadratic and Cubic Small-Degree Bounds -/

private lemma quadratic_eval_and_deriv {f : ℤ[X]} (hdeg : f.degree = 2) (x : ℤ) :
    f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 ∧
      f.derivative.eval x = 2 * f.coeff 2 * x + f.coeff 1 := by
  have hnat : f.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    ext n
    rcases lt_trichotomy n 2 with hn2 | rfl | hn2
    · interval_cases n
      · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
      · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
    · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      have h0 : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hne2 : n ≠ 2 := by omega
      simp [hne0, hne1, hne2]
  have hdf_eq : f.derivative = C (2 * f.coeff 2) * X + C (f.coeff 1) := by
    conv_lhs => rw [hf_eq]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow, Nat.cast_ofNat, derivative_X, mul_one, add_zero]
    rw [show 2 - 1 = 1 from rfl, pow_one, ← mul_assoc, ← C_mul, mul_comm (f.coeff 2) 2]
  constructor
  · conv_lhs => rw [hf_eq]
    simp
  · conv_lhs => rw [hdf_eq]
    simp

private lemma quadratic_discr_identity {f : ℤ[X]} (hdeg : f.degree = 2) (x : ℤ) :
    f.discr = (f.derivative.eval x) ^ 2 - 4 * f.coeff 2 * f.eval x := by
  rw [discr_of_degree_eq_two hdeg]
  obtain ⟨heval, hderiv⟩ := quadratic_eval_and_deriv hdeg x
  rw [heval, hderiv]
  ring

/-- **Sharp quadratic prime-power bound when $p \nmid \Delta_f$**: for a degree-$2$ integer
polynomial $f \in \mathbb{Z}[X]$ with $f \not\equiv 0 \pmod p$ and $p \nmid \mathrm{discr}(f)$,
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤ 2` for every $e \ge 1$. -/
theorem modRootCount_prime_pow_le_two_of_degree_two {f : ℤ[X]} (hdeg : f.degree = 2)
    {p : ℕ} (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdisc : ¬ (p : ℤ) ∣ f.discr) {e : ℕ} (he : 1 ≤ e) :
    modRootCount f (p ^ e) ≤ 2 := by
  have hprime : modRootCount f p ≤ 2 := modRootCount_prime_le_of_degree_le f hp hf hdeg.le
  have hderiv : ∀ x : ℤ, (p : ℤ) ∣ f.eval x → ¬ (p : ℤ) ∣ f.derivative.eval x := by
    intro x hx hdx
    apply hdisc
    rw [quadratic_discr_identity hdeg x]
    exact dvd_sub (dvd_pow hdx two_ne_zero) (dvd_mul_of_dvd_right hx _)
  rw [modRootCount_prime_pow_eq_of_forall_deriv_ne_zero f hp hderiv he]
  exact hprime

private lemma modRootCount_prime_eq_zero_of_dvd_coeff {f : ℤ[X]} (hdeg : f.degree = 2)
    {p : ℕ} (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (ha : (p : ℤ) ∣ f.coeff 2) (hb : (p : ℤ) ∣ f.coeff 1) :
    modRootCount f p = 0 := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hnat : f.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  have hc : ¬ (p : ℤ) ∣ f.coeff 0 := by
    intro hc
    apply hf
    rw [← not_ne_iff, map_intCastRingHom_zmod_ne_zero_iff]
    push Not
    intro i
    rcases Nat.lt_trichotomy i 2 with hi2 | rfl | hi2
    · interval_cases i <;> assumption
    · exact ha
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  rw [modRootCount_eq_card_zmod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [← ZMod.intCast_zmod_cast x, eval_map_intCast_eq_intCast, (quadratic_eval_and_deriv hdeg _).1]
  push_cast
  have ha0 : ((f.coeff 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
  have hb0 : ((f.coeff 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb
  have hc0 : ((f.coeff 0 : ℤ) : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [ha0, hb0] using hc0

private lemma zmod2_ne_zero_eq_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

private lemma zmod2_sq : ∀ y : ZMod 2, y ^ 2 = y := by decide

private lemma modRootCount_prime_le_one_of_dvd_discr {f : ℤ[X]} (hdeg : f.degree = 2)
    {p : ℕ} (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdisc : (p : ℤ) ∣ f.discr) :
    modRootCount f p ≤ 1 := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  have hdisc_eq : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 :=
    discr_of_degree_eq_two hdeg
  have hcoeff_sum (x : ZMod p) : (f.map (Int.castRingHom (ZMod p))).eval x =
      ((f.coeff 2 : ℤ) : ZMod p) * x ^ 2 + ((f.coeff 1 : ℤ) : ZMod p) * x +
        ((f.coeff 0 : ℤ) : ZMod p) := by
    rw [← ZMod.intCast_zmod_cast x, eval_map_intCast_eq_intCast,
      (quadratic_eval_and_deriv hdeg _).1]
    push_cast
    rfl
  by_cases hp2 : p = 2
  · subst hp2
    have hb2 : (2 : ℤ) ∣ f.coeff 1 ^ 2 := by
      have h4 : (2 : ℤ) ∣ 4 * f.coeff 0 * f.coeff 2 := ⟨2 * f.coeff 0 * f.coeff 2, by ring⟩
      have hadd := dvd_add hdisc h4
      rw [hdisc_eq, sub_add_cancel] at hadd
      exact hadd
    have hb : (2 : ℤ) ∣ f.coeff 1 := Int.Prime.dvd_pow' Nat.prime_two hb2
    by_cases ha : (2 : ℤ) ∣ f.coeff 2
    · rw [modRootCount_prime_eq_zero_of_dvd_coeff hdeg hp hf ha hb]
      exact zero_le_one
    · have ha1 : ((f.coeff 2 : ℤ) : ZMod 2) = 1 := by
        have ha0 : ((f.coeff 2 : ℤ) : ZMod 2) ≠ 0 := by
          rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact zmod2_ne_zero_eq_one _ ha0
      have hb0 : ((f.coeff 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hb
      rw [modRootCount_eq_card_zmod]
      have hsub : ((Finset.univ : Finset (ZMod 2)).filter fun x ↦
          (f.map (Int.castRingHom (ZMod 2))).eval x = 0) ⊆ {-((f.coeff 0 : ℤ) : ZMod 2)} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        rw [hcoeff_sum, ha1, hb0, one_mul, zero_mul, add_zero, zmod2_sq] at hx
        exact eq_neg_of_add_eq_zero_left hx
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  · by_cases ha : (p : ℤ) ∣ f.coeff 2
    · have hb2 : (p : ℤ) ∣ f.coeff 1 ^ 2 := by
        have h4 : (p : ℤ) ∣ 4 * f.coeff 0 * f.coeff 2 := dvd_mul_of_dvd_right ha _
        have hadd := dvd_add hdisc h4
        rw [hdisc_eq, sub_add_cancel] at hadd
        exact hadd
      have hb : (p : ℤ) ∣ f.coeff 1 := Int.Prime.dvd_pow' hp hb2
      rw [modRootCount_prime_eq_zero_of_dvd_coeff hdeg hp hf ha hb]
      exact zero_le_one
    · have hp_odd : (2 : ZMod p) ≠ 0 := by
        rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
        exact fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
      have ha_nz : ((f.coeff 2 : ℤ) : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2a_nz : (2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p) ≠ 0 := mul_ne_zero hp_odd ha_nz
      rw [modRootCount_eq_card_zmod]
      have hsub : ((Finset.univ : Finset (ZMod p)).filter fun x ↦
          (f.map (Int.castRingHom (ZMod p))).eval x = 0) ⊆
          {-((f.coeff 1 : ℤ) : ZMod p) * ((2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p))⁻¹} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        have hid := congrArg (Int.cast : ℤ → ZMod p) (quadratic_discr_identity hdeg (ZMod.cast x))
        have hdisc0 : ((f.discr : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdisc
        have heval_x : ((f.eval (ZMod.cast x : ℤ) : ℤ) : ZMod p) = 0 := by
          rw [← eval_map_intCast_eq_intCast, ZMod.intCast_zmod_cast]
          exact hx
        have hderiv_x : ((f.derivative.eval (ZMod.cast x : ℤ) : ℤ) : ZMod p) =
            (2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p) * x + ((f.coeff 1 : ℤ) : ZMod p) := by
          rw [(quadratic_eval_and_deriv hdeg _).2]
          push_cast
          rfl
        push_cast at hid
        rw [hdisc0, heval_x, mul_zero, sub_zero, hderiv_x] at hid
        have hlin : (2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p) * x +
            ((f.coeff 1 : ℤ) : ZMod p) = 0 := sq_eq_zero_iff.mp hid.symm
        have hlin' : (2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p) * x =
            -((f.coeff 1 : ℤ) : ZMod p) := eq_neg_of_add_eq_zero_left hlin
        have hlin'' := congrArg (fun z ↦ ((2 : ZMod p) * ((f.coeff 2 : ℤ) : ZMod p))⁻¹ * z) hlin'
        rw [← mul_assoc, inv_mul_cancel₀ h2a_nz, one_mul, mul_comm] at hlin''
        exact hlin''
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

/-- **Sharp quadratic prime-power bound when $p \mid \Delta_f$**: for a degree-$2$ integer
polynomial $f \in \mathbb{Z}[X]$ with $f \not\equiv 0 \pmod p$ and $p \mid \mathrm{discr}(f)$,
`PaperLib.Polynomial.modRootCount f (p ^ e) ≤ p ^ (e - 1)` for every $e \ge 1$. -/
theorem modRootCount_prime_pow_le_pow_pred_of_degree_two {f : ℤ[X]} (hdeg : f.degree = 2)
    {p : ℕ} (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdisc : (p : ℤ) ∣ f.discr) {e : ℕ} (he : 1 ≤ e) :
    modRootCount f (p ^ e) ≤ p ^ (e - 1) := by
  calc modRootCount f (p ^ e)
      ≤ p ^ (e - 1) * modRootCount f p := modRootCount_prime_pow_le_mul_prime f hp he
    _ ≤ p ^ (e - 1) * 1 :=
      Nat.mul_le_mul_left _ (modRootCount_prime_le_one_of_dvd_discr hdeg hp hf hdisc)
    _ = p ^ (e - 1) := mul_one _

private lemma X_sub_C_pow_dvd_of_natDegree_le_three {K : Type*} [Field K] [DecidableEq K]
    {g : K[X]} (hdeg : g.natDegree ≤ 3) {r : K} (hr : g.eval r = 0) :
    (X - C r) ^ (if (g.taylor r).coeff 1 ≠ 0 then 1
      else if (g.taylor r).coeff 2 ≠ 0 then 2 else 3) ∣ g := by
  have hsum : g = ∑ i ∈ Finset.range 4, C ((g.taylor r).coeff i) * (X - C r) ^ i := by
    conv_lhs => rw [← sum_taylor_eq g r, sum_def]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
    · rw [Finset.mem_range]
      have htd : (g.taylor r).natDegree ≤ 3 := by rw [natDegree_taylor]; exact hdeg
      exact (le_natDegree_of_mem_supp _ hi).trans_lt (Nat.lt_succ_of_le htd)
    · simp [notMem_support_iff.mp hi]
  have hc0 : (g.taylor r).coeff 0 = 0 := by rw [taylor_coeff_zero, hr]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hc0, C_0, pow_zero, mul_one, zero_add] at hsum
  by_cases hc1 : (g.taylor r).coeff 1 = 0
  · by_cases hc2 : (g.taylor r).coeff 2 = 0
    · simp only [hc1, ne_eq, not_true_eq_false, ↓reduceIte, hc2]
      rw [hsum, hc1, hc2, C_0, zero_mul, zero_mul]
      simp only [zero_add]
      exact dvd_mul_left _ _
    · simp only [hc1, ne_eq, not_true_eq_false, ↓reduceIte, hc2]
      rw [hsum, hc1, C_0, zero_mul, zero_add]
      refine dvd_add (dvd_mul_left ((X - C r) ^ 2) _) ?_
      rw [pow_succ', ← mul_assoc]
      exact dvd_mul_left ((X - C r) ^ 2) _
  · simp only [hc1, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hsum, pow_one]
    refine dvd_add (dvd_add (dvd_mul_left (X - C r) _) ?_) ?_
    · rw [pow_two, ← mul_assoc]
      exact dvd_mul_left (X - C r) _
    · rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left (X - C r) _

private lemma cubic_taylor_eval {f : ℤ[X]} (hdeg : f.degree = 3) (x₀ y : ℤ) :
    f.eval (x₀ + y) = f.eval x₀ + f.derivative.eval x₀ * y +
      (hasseDeriv 2 f).eval x₀ * y ^ 2 + (hasseDeriv 3 f).eval x₀ * y ^ 3 := by
  have hnat : f.natDegree = 3 := natDegree_eq_of_degree_eq_some hdeg
  have htd : (f.taylor x₀).natDegree = 3 := by rw [natDegree_taylor, hnat]
  have hev : f.eval (x₀ + y) = (f.taylor x₀).eval y := by rw [add_comm, taylor_eval]
  rw [hev, eval_eq_sum_range, htd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [taylor_coeff, hasseDeriv_zero, LinearMap.id_apply, hasseDeriv_one, pow_zero, mul_one,
    pow_one]

private lemma card_fiber_mod_prime_le {p m : ℕ} [NeZero p] [NeZero (p ^ m)] (hm : 1 ≤ m)
    (r : ZMod p) (P : ZMod (p ^ m) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (ZMod (p ^ m))).filter fun x ↦ (x.val : ZMod p) = r ∧ P x).card ≤
      p ^ (m - 1) := by
  have hsub : ((Finset.univ : Finset (ZMod (p ^ m))).filter fun x ↦
      (x.val : ZMod p) = r ∧ P x) ⊆
      (Finset.univ : Finset (ZMod (p ^ m))).filter fun x ↦ (x.val : ZMod p) = r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hfib := card_filter_natCast_val_eq_mul (dvd_pow_self p (Nat.ne_zero_of_lt hm))
    (fun y : ZMod p ↦ y = r)
  have hdiv : p ^ m / p = p ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel _ (NeZero.pos p)]
  have hcard1 : ((Finset.univ : Finset (ZMod p)).filter fun y ↦ y = r).card = 1 := by
    simp [Finset.filter_eq']
  rw [hdiv, hcard1, mul_one] at hfib
  exact (Finset.card_le_card hsub).trans_eq hfib

private lemma modRootCount_prime_pow_eq_sum_fiber {f : ℤ[X]} {p m : ℕ} [NeZero p] [NeZero (p ^ m)]
    (hm : 1 ≤ m) :
    let R₁ := (Finset.univ : Finset (ZMod p)).filter fun r ↦
      (f.map (Int.castRingHom (ZMod p))).eval r = 0
    modRootCount f (p ^ m) = ∑ r ∈ R₁, ((Finset.univ : Finset (ZMod (p ^ m))).filter
      fun x ↦ (x.val : ZMod p) = r ∧ (f.map (Int.castRingHom (ZMod (p ^ m)))).eval x = 0).card := by
  intro R₁
  rw [modRootCount_eq_card_zmod]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod (p ^ m) ↦ (x.val : ZMod p))
    (t := R₁) (fun x hx ↦ ?_)]
  · refine Finset.sum_congr rfl fun r _ ↦ congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  · have hx' := (Finset.mem_filter.mp hx).2
    dsimp only [R₁]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hred := ringHom_eval_map_intCast
      (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hm)) (ZMod p)) f x
    rw [hx', map_zero, ZMod.castHom_apply, ← natCast_val_cast_eq
      (dvd_pow_self p (Nat.ne_zero_of_lt hm))] at hred
    exact hred.symm

private lemma cubic_sum_local_fiber_case_one {f : ℤ[X]} {p : ℕ} (hp : p.Prime)
    [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r : ZMod p)
    (hr : (f.map (Int.castRingHom (ZMod p))).eval r = 0)
    (hc1 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 1 ≠ 0) :
    ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0).card ≤ 1 ∧
    ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card ≤ 1 := by
  let x₀ : ℤ := (r.val : ℤ)
  have hx₀_zmod : (x₀ : ZMod p) = r := by simp [x₀]
  have hx₀_eval : (p : ℤ) ∣ f.eval x₀ := by
    rw [← eval_map_intCast_eq_zero_iff, hx₀_zmod]
    exact hr
  have hderiv_x₀ : ¬ (p : ℤ) ∣ f.derivative.eval x₀ := by
    intro hdvd
    apply hc1
    rw [taylor_coeff_one, derivative_map, ← hx₀_zmod, eval_map_intCast_eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  have hx₀_1 : (p : ℤ) ^ 1 ∣ f.eval x₀ := by rwa [pow_one]
  obtain ⟨x₂, ⟨hx₂_cast, hx₂_eval⟩, hx₂_uniq⟩ :=
    existsUnique_lift_mod_prime_pow f hp (k := 1) le_rfl x₀ hx₀_1 hderiv_x₀
  have hx₂_val_r : (x₂.val : ZMod p) = r := by
    rw [← hx₀_zmod, ← cast_zmod_pow_one_eq_iff (dvd_pow_self p (by norm_num : 2 ≠ 0))]
    exact hx₂_cast
  have hN₂_le1 : ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0).card ≤ 1 := by
    have hsub : ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun x ↦
        (x.val : ZMod p) = r ∧
          (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0) ⊆ {x₂} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
      refine hx₂_uniq x ⟨?_, hx.2⟩
      rw [cast_zmod_pow_one_eq_iff (dvd_pow_self p (by norm_num : 2 ≠ 0)), hx.1, hx₀_zmod]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  let y₀ : ℤ := (x₂.val : ℤ)
  have hy₀_zmod2 : (y₀ : ZMod (p ^ 2)) = x₂ := by simp [y₀]
  have hy₀_eval : (p : ℤ) ^ 2 ∣ f.eval y₀ := by
    rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, hy₀_zmod2]
    exact hx₂_eval
  have hy₀_zmod : (y₀ : ZMod p) = r := by simpa [y₀] using hx₂_val_r
  have hderiv_y₀ : ¬ (p : ℤ) ∣ f.derivative.eval y₀ := by
    intro hdvd
    apply hc1
    rw [taylor_coeff_one, derivative_map, ← hy₀_zmod, eval_map_intCast_eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  obtain ⟨x₃, ⟨_, _⟩, hx₃_uniq⟩ :=
    existsUnique_lift_mod_prime_pow f hp (k := 2) (by norm_num) y₀ hy₀_eval hderiv_y₀
  have hN₃_le1 : ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card ≤ 1 := by
    have hsub : ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
        (x.val : ZMod p) = r ∧
          (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0) ⊆ {x₃} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
      let z₂ : ZMod (p ^ 2) := ZMod.cast x
      have hz₂_eq : (x.val : ZMod (p ^ 2)) = z₂ :=
        natCast_val_cast_eq (pow_dvd_pow p (by norm_num : 2 ≤ 3)) x
      have hz₂_val_r : (z₂.val : ZMod p) = r := by
        have hz_mod : z₂.val % p = x.val % p := by
          rw [← hz₂_eq, ZMod.val_natCast,
            Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num : 2 ≠ 0))]
        have hx_mod : x.val % p = r.val := by
          have hv := congrArg ZMod.val hx.1
          simpa only [ZMod.val_natCast] using hv
        have hz_eq_r : (z₂.val : ZMod p) = (r.val : ZMod p) := by
          rw [← ZMod.natCast_mod z₂.val p, ← ZMod.natCast_mod r.val p, hz_mod, hx_mod,
            Nat.mod_eq_of_lt r.val_lt]
        simpa using hz_eq_r
      have hz₂_cast1 : (ZMod.cast z₂ : ZMod (p ^ 1)) = (x₀ : ZMod (p ^ 1)) := by
        rw [cast_zmod_pow_one_eq_iff (dvd_pow_self p (by norm_num : 2 ≠ 0)), hz₂_val_r, hx₀_zmod]
      have hz₂_eval : (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval z₂ = 0 := by
        have hred := ringHom_eval_map_intCast
          (ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 3)) (ZMod (p ^ 2))) f x
        rw [hx.2, map_zero, ZMod.castHom_apply] at hred
        exact hred.symm
      have hz₂_x₂ : z₂ = x₂ := hx₂_uniq z₂ ⟨hz₂_cast1, hz₂_eval⟩
      exact hx₃_uniq x ⟨hz₂_x₂.trans hy₀_zmod2.symm, hx.2⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  exact ⟨hN₂_le1, hN₃_le1⟩

private lemma cubic_sum_local_fiber_case_two_div {f : ℤ[X]} (hdeg : f.degree = 3)
    {p : ℕ} (hp : p.Prime) [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r : ZMod p)
    (hc1 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 1 = 0)
    (hc2 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 2 ≠ 0)
    (hx₀_p2 : (p : ℤ) ^ 2 ∣ f.eval (r.val : ℤ)) :
    ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card ≤ 2 * p := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  let x₀ : ℤ := (r.val : ℤ)
  have hx₀_zmod : (x₀ : ZMod p) = r := by simp [x₀]
  have hderiv_x₀ : (p : ℤ) ∣ f.derivative.eval x₀ := by
    rw [← eval_map_intCast_eq_zero_iff, hx₀_zmod]
    simpa [taylor_coeff_one, derivative_map] using hc1
  obtain ⟨c₁, hc₁⟩ := hx₀_p2
  obtain ⟨d₁, hd₁⟩ := hderiv_x₀
  have hd₂_nz : ¬ (p : ℤ) ∣ (hasseDeriv 2 f).eval x₀ := by
    intro hdvd
    apply hc2
    rw [taylor_coeff, hasseDeriv_map, ← hx₀_zmod, eval_map_intCast_eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  let q : ℤ[X] := C ((hasseDeriv 2 f).eval x₀) * X ^ 2 + C d₁ * X + C c₁
  have hq_nz : q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hqz
    have hq2_int : q.coeff 2 = (hasseDeriv 2 f).eval x₀ := by
      simp only [q, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hq2 : (q.map (Int.castRingHom (ZMod p))).coeff 2 =
        (((hasseDeriv 2 f).eval x₀ : ℤ) : ZMod p) := by
      rw [coeff_map, hq2_int]
      rfl
    rw [hqz, coeff_zero] at hq2
    exact hd₂_nz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hq2.symm)
  have hq_deg : q.degree ≤ (2 : ℕ) := by
    refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact degree_C_mul_X_pow_le 2 _
    · exact (degree_C_mul_X_le _).trans (WithBot.coe_le_coe.mpr (by norm_num))
    · exact degree_C_le.trans (WithBot.coe_le_coe.mpr (by norm_num))
  have hq_count : modRootCount q p ≤ 2 := modRootCount_prime_le_of_degree_le q hp hq_nz hq_deg
  have hdiv_lt (z : ZMod (p ^ 3)) : z.val / p < p ^ 2 := by
    have hlt : z.val < p * p ^ 2 := by simpa [pow_succ'] using z.val_lt
    exact Nat.div_lt_of_lt_mul hlt
  have hcard_le : ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card ≤
      ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun y ↦
        (q.map (Int.castRingHom (ZMod p))).eval (y.val : ZMod p) = 0).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.val / p : ℕ) : ZMod (p ^ 2)))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hx_mod : x.val % p = r.val := by
        have hval := congrArg ZMod.val hx.1
        simpa only [ZMod.val_natCast] using hval
      have hx_split : (x.val : ℤ) = x₀ + (p : ℤ) * (x.val / p : ℕ) := by
        have hnat : x.val = r.val + p * (x.val / p) := by
          rw [← hx_mod, add_comm, Nat.div_add_mod]
        dsimp [x₀]
        exact_mod_cast hnat
      have hx_eval : (p : ℤ) ^ 3 ∣ f.eval (x₀ + (p : ℤ) * (x.val / p : ℕ)) := by
        rw [← hx_split, ← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, Int.cast_natCast,
          ZMod.natCast_zmod_val]
        exact hx.2
      rw [cubic_taylor_eval hdeg x₀ ((p : ℤ) * (x.val / p : ℕ)), hc₁, hd₁] at hx_eval
      have hfac : (p : ℤ) ^ 2 * c₁ + (p : ℤ) * d₁ * ((p : ℤ) * (x.val / p : ℕ)) +
          (hasseDeriv 2 f).eval x₀ * ((p : ℤ) * (x.val / p : ℕ)) ^ 2 +
          (hasseDeriv 3 f).eval x₀ * ((p : ℤ) * (x.val / p : ℕ)) ^ 3 =
          (p : ℤ) ^ 2 * q.eval ((x.val / p : ℕ) : ℤ) +
          (p : ℤ) ^ 3 * ((hasseDeriv 3 f).eval x₀ * ((x.val / p : ℕ) : ℤ) ^ 3) := by
        have hq_ev : q.eval ((x.val / p : ℕ) : ℤ) =
            (hasseDeriv 2 f).eval x₀ * ((x.val / p : ℕ) : ℤ) ^ 2 +
            d₁ * ((x.val / p : ℕ) : ℤ) + c₁ := by
          simp [q]
        rw [hq_ev]
        ring
      rw [hfac, dvd_add_left (dvd_mul_right _ _)] at hx_eval
      have hp_q : (p : ℤ) ∣ q.eval ((x.val / p : ℕ) : ℤ) := by
        rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) from by rw [pow_succ]] at hx_eval
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp_ne))).mp hx_eval
      rw [← eval_map_intCast_eq_zero_iff, Int.cast_natCast] at hp_q
      rw [ZMod.val_natCast_of_lt (hdiv_lt x)]
      exact hp_q
    · simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have hdiv_eq : x₁.val / p = x₂.val / p := by
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (hdiv_lt x₁), ZMod.val_natCast_of_lt (hdiv_lt x₂)] at hv
      have hmod_eq : x₁.val % p = x₂.val % p := by
        have hv1 := congrArg ZMod.val hx₁.2.1
        have hv2 := congrArg ZMod.val hx₂.2.1
        rw [ZMod.val_natCast] at hv1 hv2
        exact hv1.trans hv2.symm
      have hval_eq : x₁.val = x₂.val := by
        rw [← Nat.div_add_mod x₁.val p, ← Nat.div_add_mod x₂.val p, hdiv_eq, hmod_eq]
      exact ZMod.val_injective (p ^ 3) hval_eq
  have hfib_q := card_filter_natCast_val_eq_mul (dvd_pow_self p (by norm_num : 2 ≠ 0))
    (fun y : ZMod p ↦ (q.map (Int.castRingHom (ZMod p))).eval y = 0)
  have hdiv_q : p ^ 2 / p = p := by rw [pow_two, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv_q, ← modRootCount_eq_card_zmod] at hfib_q
  exact (hcard_le.trans_eq hfib_q).trans (by nlinarith)

private lemma cubic_sum_local_fiber_case_two_ndiv {f : ℤ[X]} (hdeg : f.degree = 3)
    {p : ℕ} [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r : ZMod p)
    (hc1 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 1 = 0)
    (hx₀_p2 : ¬ (p : ℤ) ^ 2 ∣ f.eval (r.val : ℤ)) :
    ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0).card = 0 ∧
    ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧
        (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card = 0 := by
  let x₀ : ℤ := (r.val : ℤ)
  have hx₀_zmod : (x₀ : ZMod p) = r := by simp [x₀]
  have hderiv_x₀ : (p : ℤ) ∣ f.derivative.eval x₀ := by
    rw [← eval_map_intCast_eq_zero_iff, hx₀_zmod]
    simpa [taylor_coeff_one, derivative_map] using hc1
  have hnot2 : ∀ x : ℤ, (x : ZMod p) = r → ¬ (p : ℤ) ^ 2 ∣ f.eval x := by
    intro x hx hdvd
    have hp_diff : (p : ℤ) ∣ (x - x₀) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx, hx₀_zmod, sub_self]
    obtain ⟨t, ht⟩ := hp_diff
    have hx_eq : x = x₀ + (p : ℤ) * t := by linarith
    rw [hx_eq, cubic_taylor_eval hdeg x₀ ((p : ℤ) * t)] at hdvd
    obtain ⟨d₁, hd₁⟩ := hderiv_x₀
    have hrest : (p : ℤ) ^ 2 ∣ f.derivative.eval x₀ * ((p : ℤ) * t) +
        (hasseDeriv 2 f).eval x₀ * ((p : ℤ) * t) ^ 2 +
        (hasseDeriv 3 f).eval x₀ * ((p : ℤ) * t) ^ 3 := by
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact ⟨d₁ * t, by rw [hd₁]; ring⟩
      · exact ⟨(hasseDeriv 2 f).eval x₀ * t ^ 2, by ring⟩
      · exact ⟨(p : ℤ) * (hasseDeriv 3 f).eval x₀ * t ^ 3, by ring⟩
    have hsum_eq : f.eval x₀ + f.derivative.eval x₀ * ((p : ℤ) * t) +
        (hasseDeriv 2 f).eval x₀ * ((p : ℤ) * t) ^ 2 +
        (hasseDeriv 3 f).eval x₀ * ((p : ℤ) * t) ^ 3 =
        f.eval x₀ + (f.derivative.eval x₀ * ((p : ℤ) * t) +
          (hasseDeriv 2 f).eval x₀ * ((p : ℤ) * t) ^ 2 +
          (hasseDeriv 3 f).eval x₀ * ((p : ℤ) * t) ^ 3) := by ring
    rw [hsum_eq, dvd_add_left hrest] at hdvd
    exact hx₀_p2 hdvd
  constructor
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hx1, hx2⟩
    apply hnot2 (x.val : ℤ) (by simpa using hx1)
    rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hx2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hx1, hx2⟩
    apply hnot2 (x.val : ℤ) (by simpa using hx1)
    have h3 : (p : ℤ) ^ 3 ∣ f.eval (x.val : ℤ) := by
      rw [← Nat.cast_pow, ← eval_map_intCast_eq_zero_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hx2
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by norm_num : 2 ≤ 3)) h3

private lemma cubic_sum_local_fiber {f : ℤ[X]} (hdeg : f.degree = 3) {p : ℕ} (hp : p.Prime)
    [NeZero p] [NeZero (p ^ 2)] [NeZero (p ^ 3)] (r : ZMod p)
    (hr : (f.map (Int.castRingHom (ZMod p))).eval r = 0) :
    let m : ℕ := by
      classical
      exact if ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 1 ≠ 0 then 1
        else if ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 2 ≠ 0 then 2 else 3
    let N₂ : ℕ := ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun x ↦
      (x.val : ZMod p) = r ∧ (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0).card
    let N₃ : ℕ := ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
      (x.val : ZMod p) = r ∧ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card
    p ^ 2 + p * N₂ + N₃ ≤ m * (p ^ 2 + p + 1) := by
  classical
  intro m N₂ N₃
  have hN₂_le : N₂ ≤ p := by
    simpa only [Nat.reduceSub, pow_one] using
      card_fiber_mod_prime_le (p := p) (m := 2) (by norm_num) r
        (fun x ↦ (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0)
  have hN₃_le_sq : N₃ ≤ p ^ 2 :=
    card_fiber_mod_prime_le (p := p) (m := 3) (by norm_num) r
      (fun x ↦ (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0)
  by_cases hc1 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 1 ≠ 0
  · have hm : m = 1 := by simp only [m, hc1, ne_eq, not_false_eq_true, ↓reduceIte]
    have h1 : N₂ ≤ 1 ∧ N₃ ≤ 1 := cubic_sum_local_fiber_case_one hp r hr hc1
    rw [hm, one_mul]
    nlinarith [h1.1, h1.2]
  · push Not at hc1
    by_cases hc2 : ((f.map (Int.castRingHom (ZMod p))).taylor r).coeff 2 ≠ 0
    · have hm : m = 2 := by simp [m, hc1, hc2]
      by_cases hx₀_p2 : (p : ℤ) ^ 2 ∣ f.eval (r.val : ℤ)
      · have h3 : N₃ ≤ 2 * p := cubic_sum_local_fiber_case_two_div hdeg hp r hc1 hc2 hx₀_p2
        rw [hm]
        nlinarith
      · have h0 : N₂ = 0 ∧ N₃ = 0 := cubic_sum_local_fiber_case_two_ndiv hdeg r hc1 hx₀_p2
        rw [hm, h0.1, h0.2]
        nlinarith
    · push Not at hc2
      have hm : m = 3 := by simp [m, hc1, hc2]
      rw [hm]
      nlinarith

/-- **Sharp cubic local reciprocal sum bound**: for any degree-$3$ integer polynomial
$f \in \mathbb{Z}[X]$ and any prime $p$ with $f \not\equiv 0 \pmod p$, the modular root counts
`PaperLib.Polynomial.modRootCount f (p ^ e)` for $e = 1, 2, 3$ satisfy
$\frac{n_f(p)}{p} + \frac{n_f(p^2)}{p^2} + \frac{n_f(p^3)}{p^3} \le
\frac{3}{p} + \frac{3}{p^2} + \frac{3}{p^3}$. -/
theorem modRootCount_prime_pow_cubic_sum_le {f : ℤ[X]} (hdeg : f.degree = 3)
    {p : ℕ} (hp : p.Prime) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    (modRootCount f p : ℝ) / p + (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 +
        (modRootCount f (p ^ 3) : ℝ) / (p : ℝ) ^ 3 ≤
      3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 3 / (p : ℝ) ^ 3 := by
  classical
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_nz : NeZero p := ⟨hp_ne⟩
  have hp2_nz : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_ne⟩
  have hp3_nz : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp_ne⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  let g : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  let R₁ : Finset (ZMod p) := Finset.univ.filter fun r ↦ g.eval r = 0
  let m : ZMod p → ℕ := fun r ↦
    if (g.taylor r).coeff 1 ≠ 0 then 1 else if (g.taylor r).coeff 2 ≠ 0 then 2 else 3
  have hg_deg : g.natDegree ≤ 3 := natDegree_le_of_degree_le (degree_map_le.trans hdeg.le)
  have hm_sum : ∑ r ∈ R₁, m r ≤ 3 := by
    have hdvd_each : ∀ r ∈ R₁, (X - C r) ^ (m r) ∣ g := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R₁] at hr
      simpa [m] using X_sub_C_pow_dvd_of_natDegree_le_three hg_deg hr
    have hcop :
        (↑R₁ : Set (ZMod p)).Pairwise (Function.onFun IsCoprime fun r ↦ (X - C r) ^ m r) := by
      intro r₁ _ r₂ _ hne
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
    have hprod_dvd : ∏ r ∈ R₁, (X - C r) ^ m r ∣ g :=
      Finset.prod_dvd_of_coprime hcop hdvd_each
    have hprod_deg : (∏ r ∈ R₁, (X - C r) ^ m r).natDegree = ∑ r ∈ R₁, m r := by
      have hlc : ∏ r ∈ R₁, ((X - C r) ^ m r).leadingCoeff ≠ 0 := by
        have hmon : ∀ r ∈ R₁, ((X - C r) ^ m r).Monic := fun r _ ↦ (monic_X_sub_C r).pow (m r)
        rw [Finset.prod_congr rfl fun r hr ↦ (hmon r hr).leadingCoeff, Finset.prod_const_one]
        exact one_ne_zero
      rw [natDegree_prod' _ _ hlc]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C, mul_one]
    exact hprod_deg ▸ (natDegree_le_of_dvd hprod_dvd hf).trans hg_deg
  have h1 : modRootCount f p = ∑ r ∈ R₁, 1 := by
    rw [modRootCount_eq_card_zmod, Finset.sum_const, smul_eq_mul, mul_one]
  have h2 := modRootCount_prime_pow_eq_sum_fiber (f := f) (p := p) (m := 2) (by norm_num)
  have h3 := modRootCount_prime_pow_eq_sum_fiber (f := f) (p := p) (m := 3) (by norm_num)
  have hnat_bound :
      p ^ 2 * modRootCount f p + p * modRootCount f (p ^ 2) + modRootCount f (p ^ 3) ≤
        3 * (p ^ 2 + p + 1) := by
    calc p ^ 2 * modRootCount f p + p * modRootCount f (p ^ 2) + modRootCount f (p ^ 3)
        = ∑ r ∈ R₁, (p ^ 2 + p * ((Finset.univ : Finset (ZMod (p ^ 2))).filter
            fun x ↦ (x.val : ZMod p) = r ∧
              (f.map (Int.castRingHom (ZMod (p ^ 2)))).eval x = 0).card +
            ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun x ↦
              (x.val : ZMod p) = r ∧
                (f.map (Int.castRingHom (ZMod (p ^ 3)))).eval x = 0).card) := by
          rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ ∑ r ∈ R₁, m r * (p ^ 2 + p + 1) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, R₁] at hr
          exact cubic_sum_local_fiber hdeg hp r hr
      _ = (∑ r ∈ R₁, m r) * (p ^ 2 + p + 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ 3 * (p ^ 2 + p + 1) := Nat.mul_le_mul_right _ hm_sum
  have hreal_bound :
      ((p : ℝ) ^ 2 * (modRootCount f p : ℝ) + (p : ℝ) * (modRootCount f (p ^ 2) : ℝ) +
        (modRootCount f (p ^ 3) : ℝ)) ≤ 3 * ((p : ℝ) ^ 2 + (p : ℝ) + 1) := by
    exact_mod_cast hnat_bound
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := pow_pos hp_pos 3
  have hdiv := div_le_div_of_nonneg_right hreal_bound hp3_pos.le
  calc (modRootCount f p : ℝ) / p + (modRootCount f (p ^ 2) : ℝ) / (p : ℝ) ^ 2 +
        (modRootCount f (p ^ 3) : ℝ) / (p : ℝ) ^ 3
      = ((p : ℝ) ^ 2 * (modRootCount f p : ℝ) + (p : ℝ) * (modRootCount f (p ^ 2) : ℝ) +
          (modRootCount f (p ^ 3) : ℝ)) / (p : ℝ) ^ 3 := by
        field_simp
    _ ≤ 3 * ((p : ℝ) ^ 2 + (p : ℝ) + 1) / (p : ℝ) ^ 3 := hdiv
    _ = 3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 3 / (p : ℝ) ^ 3 := by
        field_simp

/-! ### Sharpness Formula and Concrete Witnesses -/

private lemma schmidtStewart_ceil_add_sub {D e : ℕ} (hD : 1 ≤ D) :
    let c := (e + D - 1) / D
    c ≤ e ∧ e - c = (D - 1) * e / D ∧ ∀ v : ℕ, (e ≤ D * v ↔ c ≤ v) := by
  set c := (e + D - 1) / D
  have hDpos : 0 < D := by omega
  have hmul_le : D * c ≤ e + D - 1 := Nat.mul_div_le (e + D - 1) D
  have hlt_mul : e + D - 1 < D * c + D := by
    rw [mul_comm D]
    exact Nat.lt_div_mul_add hDpos
  have hc_le : c ≤ e := by
    have hstep : e + D - 1 ≤ D * e + (D - 1) := by
      zify [hD, show 1 ≤ e + D by omega]
      nlinarith
    have hdiv : (e + D - 1) / D ≤ (D * e + (D - 1)) / D := Nat.div_le_div_right hstep
    rwa [Nat.mul_add_div hDpos, Nat.div_eq_of_lt (by omega : D - 1 < D), add_zero] at hdiv
  have he_sub : e - c = (D - 1) * e / D := by
    have hlow : D * (e - c) ≤ (D - 1) * e := by
      zify [hD, hc_le, show 1 ≤ e + D by omega] at hlt_mul ⊢
      nlinarith
    have hhigh : (D - 1) * e < D * (e - c + 1) := by
      zify [hD, hc_le, show 1 ≤ e + D by omega] at hmul_le ⊢
      nlinarith
    have hle1 : e - c ≤ (D - 1) * e / D := (Nat.le_div_iff_mul_le hDpos).mpr (by linarith)
    have hle2 : (D - 1) * e / D ≤ e - c := by
      have hlt_div : (D - 1) * e / D < e - c + 1 :=
        (Nat.div_lt_iff_lt_mul hDpos).mpr (by linarith)
      omega
    exact Nat.le_antisymm hle1 hle2
  refine ⟨hc_le, he_sub, fun v ↦ ?_⟩
  constructor
  · intro hv
    have hstep : e + D - 1 ≤ D * v + (D - 1) := by omega
    have hdiv : (e + D - 1) / D ≤ (D * v + (D - 1)) / D := Nat.div_le_div_right hstep
    rwa [Nat.mul_add_div hDpos, Nat.div_eq_of_lt (by omega : D - 1 < D), add_zero] at hdiv
  · intro hcv
    have hmulv : D * c ≤ D * v := Nat.mul_le_mul_left D hcv
    zify [hD, show 1 ≤ e + D by omega] at hlt_mul hmulv ⊢
    nlinarith

/-- Exact prime-power root count of the monomial $X^D$: for $D \ge 1$, prime $p$, and $e \ge 0$,
`PaperLib.Polynomial.modRootCount (X ^ D : ℤ[X]) (p ^ e) = p ^ ((D - 1) * e / D)`, demonstrating
sharpness of the Schmidt--Stewart exponent. -/
theorem modRootCount_X_pow_prime_pow {D : ℕ} (hD : 1 ≤ D) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    modRootCount (X ^ D : ℤ[X]) (p ^ e) = p ^ ((D - 1) * e / D) := by
  let c : ℕ := (e + D - 1) / D
  obtain ⟨hc_le, he_sub, hceil_iff⟩ := schmidtStewart_ceil_add_sub (D := D) (e := e) hD
  have hiff : ∀ x : ℕ, (p : ℤ) ^ e ∣ (X ^ D : ℤ[X]).eval (x : ℤ) ↔ p ^ c ∣ x := by
    intro x
    rw [eval_pow, eval_X, ← Nat.cast_pow, ← Nat.cast_pow, Int.ofNat_dvd]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [zero_pow (by omega : D ≠ 0)]
    · have hpow0 : x ^ D ≠ 0 := pow_ne_zero D hx0
      rw [hp.pow_dvd_iff_le_factorization hpow0, hp.pow_dvd_iff_le_factorization hx0,
        Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hceil_iff]
  rw [modRootCount_eq_card_range]
  have heq_range : ((Finset.range (p ^ e)).filter fun x : ℕ ↦
      ((p ^ e : ℕ) : ℤ) ∣ (X ^ D : ℤ[X]).eval (x : ℤ)) =
      (Finset.range (p ^ e)).filter fun x : ℕ ↦ p ^ c ∣ x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_pow, hiff]
  rw [heq_range]
  have hpow_split : p ^ e = p ^ c * p ^ (e - c) := by
    rw [← pow_add, Nat.add_sub_cancel' hc_le]
  have hbij : ((Finset.range (p ^ e)).filter fun x : ℕ ↦ p ^ c ∣ x).card =
      (Finset.range (p ^ (e - c))).card := by
    refine Finset.card_bij (fun x _ ↦ x / p ^ c) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      rw [hpow_split] at hx
      exact Nat.div_lt_of_lt_mul hx.1
    · simp only [Finset.mem_filter] at hx₁ hx₂
      rw [← Nat.mul_div_cancel' hx₁.2, ← Nat.mul_div_cancel' hx₂.2, heq]
    · simp only [Finset.mem_range] at hk
      refine ⟨p ^ c * k, ?_, Nat.mul_div_cancel_left k (pow_pos hp.pos c)⟩
      simp only [Finset.mem_filter, Finset.mem_range, dvd_mul_right, and_true]
      rw [hpow_split]
      exact Nat.mul_lt_mul_of_pos_left hk (pow_pos hp.pos c)
  rw [hbij, Finset.card_range, he_sub]

/-- Concrete sharpness witness at $p = 3$ and $D = 2$:
`PaperLib.Polynomial.modRootCount (X ^ 2) (3 ^ 2) = 3`. -/
theorem modRootCount_X_sq_nine : modRootCount (X ^ 2 : ℤ[X]) (3 ^ 2) = 3 := by
  rw [modRootCount_X_pow_prime_pow (by norm_num) (by decide : Nat.Prime 3) 2]
  norm_num

/-- Concrete sharpness witness at $p = 3$ and $D = 3$:
`PaperLib.Polynomial.modRootCount (X ^ 3) (3 ^ 3) = 9`. -/
theorem modRootCount_X_cube_twentySeven : modRootCount (X ^ 3 : ℤ[X]) (3 ^ 3) = 9 := by
  rw [modRootCount_X_pow_prime_pow (by norm_num) (by decide : Nat.Prime 3) 3]
  norm_num

/-- Concrete cubic sum sharpness witness at $p = 3$: $X^3$ achieves the leading $3/p = 1$
contribution in the cubic local reciprocal sum over $3, 3^2, 3^3$. -/
theorem modRootCount_X_cube_sum_three :
    (modRootCount (X ^ 3 : ℤ[X]) 3 : ℝ) / 3 +
      (modRootCount (X ^ 3 : ℤ[X]) (3 ^ 2) : ℝ) / (3 : ℝ) ^ 2 +
      (modRootCount (X ^ 3 : ℤ[X]) (3 ^ 3) : ℝ) / (3 : ℝ) ^ 3 = 1 := by
  have hp : Nat.Prime 3 := by decide
  have h1 : modRootCount (X ^ 3 : ℤ[X]) 3 = 1 := by
    rw [← pow_one 3, modRootCount_X_pow_prime_pow (by norm_num) hp 1]
    norm_num
  have h2 : modRootCount (X ^ 3 : ℤ[X]) (3 ^ 2) = 3 := by
    rw [modRootCount_X_pow_prime_pow (by norm_num) hp 2]
    norm_num
  have h3 := modRootCount_X_cube_twentySeven
  rw [h1, h2, h3]
  norm_num

end PaperLib.Polynomial
