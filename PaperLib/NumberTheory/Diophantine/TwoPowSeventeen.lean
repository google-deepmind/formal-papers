module

import PaperLib.NumberTheory.DiophantineApproximation.LaurentProof
import PaperLib.NumberTheory.Height.PolyEval
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Classification of $2^n + 17 = x^2$

This module proves the complete classification of all integer and natural-number solutions to the
exponential Diophantine equation $2^n + 17 = x^2$ under standard Lean axioms:

$$2^n + 17 = x^2 \iff
  (n = 3 \land x = \pm 5) \lor (n = 5 \land x = \pm 7) \lor
  (n = 6 \land x = \pm 9) \lor (n = 9 \land x = \pm 23).$$

This equation is both a classical real-quadratic Ramanujan–Nagell equation $x^2 - D = 2^n$
(T. Nagell, *Norsk Mat. Tidsskr.* 30 (1948), 62–64; F. Beukers, *Acta Arith.* 38 (1981), 389–410)
and the case $(b, \delta) = (4, 1)$ of Szalay's three-term equation $2^n + \delta \cdot 2^b + 1 =
x^2$ (L. Szalay, *Indag. Math. (N.S.)* 13(1) (2002), 131–142).

Even exponents factor in $\mathbb{Z}$ as $(|x| - 2^m)(|x| + 2^m) = 17$, small odd exponents
$n \le 9$ are checked directly, intermediate odd exponents $11 \le n \le 61$ are eliminated by
quadratic non-residues modulo $p \in \{7, 11, 13, 19, 23, 41\}$, and odd exponents $n \ge 63$ are
eliminated via primitive norm-$2$ descent and Dirichlet unit classification in
$\mathbb{Z}[\frac{1 + \sqrt{17}}{2}]$, rational convergent bounds for $n - 2 < 1{,}600{,}000$, and
the explicit two-logarithm lower bound of M. Laurent, M. Mignotte, and Yu. Nesterenko
(*J. Number Theory* 55 (1995), 285–321) for $n - 2 \ge 1{,}600{,}000$.

## Main declarations

- `Int.two_pow_add_seventeen_eq_sq_iff`: complete classification of integer solutions
  $(n, x) \in \mathbb{N} \times \mathbb{Z}$ to $2^n + 17 = x^2$.
- `Nat.two_pow_add_seventeen_eq_sq_iff`: complete classification of natural-number solutions
  $(n, x) \in \mathbb{N}^2$ to $2^n + 17 = x^2$.

## References

* Xuda Ye, *Classification of the Orbits of Three Quadratic Collatz-type Maps*, arXiv:2610.10660
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Diophantine

section Proof

private lemma odd_of_sq_eq_two_pow_add_seventeen {n x : ℕ} (hn : 1 ≤ n)
    (heq : x ^ 2 = 2 ^ n + 17) : Odd x := by
  rcases dvd_pow_self 2 (by omega : n ≠ 0) with ⟨q, hq⟩
  have hx2 : ¬ 2 ∣ x ^ 2 := by omega
  have hx : ¬ 2 ∣ x := fun hd ↦ hx2 (sq x ▸ dvd_mul_of_dvd_left hd x)
  rw [Nat.odd_iff]; omega

private def binPowNatMod (x acc m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => acc % m
  | fuel + 1, n =>
      binPowNatMod ((x * x) % m) (if n % 2 = 0 then acc % m else (acc * x) % m) m fuel (n / 2)

private lemma binPowNatMod_eq (x acc m : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → binPowNatMod x acc m fuel n = (acc * x ^ n) % m
  | 0, n, hn => by rw [show n = 0 by omega, binPowNatMod, pow_zero, mul_one]
  | fuel + 1, n, hn => by
      rw [binPowNatMod,
        binPowNatMod_eq _ _ m fuel (n / 2) (by rw [_root_.pow_succ'] at hn; omega)]
      split_ifs with hpar
      · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
          mul_pow, ← pow_add, show n / 2 + n / 2 = n by omega]
      · rw [Nat.mul_mod (acc * x % m), Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
          mul_pow, ← pow_add, mul_assoc, ← _root_.pow_succ',
          show n / 2 + n / 2 + 1 = n by omega]

private def isNonSqMod (v p : ℕ) : Bool :=
  (List.range p).all fun x ↦ (x * x) % p != v % p

private lemma not_sq_mod_of_isNonSqMod {a p z : ℕ} (hp : 0 < p) (heq : (z ^ 2) % p = a % p)
    (h : isNonSqMod (a % p) p = true) : False := by
  rw [isNonSqMod, List.all_eq_true] at h
  have hne := h (z % p) (List.mem_range.mpr (Nat.mod_lt z hp))
  simp only [bne_iff_ne, ne_eq, Nat.mod_mod] at hne
  exact hne (by rw [← Nat.mul_mod, ← sq, heq])

private abbrev Ring17 := QuadraticAlgebra ℤ 4 1

private def pi17 : Ring17 := ⟨2, 1⟩

private def eps17 : Ring17 := ⟨3, 2⟩

private lemma norm_ring17_eq (x : Ring17) : x.norm = x.re ^ 2 + x.re * x.im - 4 * x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private lemma four_mul_norm_ring17 (x : Ring17) :
    4 * x.norm = (2 * x.re + x.im) ^ 2 - 17 * x.im ^ 2 := by rw [norm_ring17_eq]; ring

private lemma pi17_mul_star : pi17 * star pi17 = (2 : Ring17) := by ext <;> decide

private lemma not_prim17_of_two_mul {γ : Ring17}
    (hprim : ¬ ((2 : ℤ) ∣ ((2 : Ring17) * γ).re ∧ (2 : ℤ) ∣ ((2 : Ring17) * γ).im)) : False := by
  have hre : (2 : Ring17).re = 2 := rfl; have him : (2 : Ring17).im = 0 := rfl
  exact hprim ⟨⟨γ.re, by simp [QuadraticAlgebra.re_mul, hre, him]⟩,
    ⟨γ.im, by simp [QuadraticAlgebra.im_mul, hre, him]⟩⟩

private lemma ring17_step_of_two_dvd_re {n : ℕ} {α : Ring17}
    (hprim : ¬ ((2 : ℤ) ∣ α.re ∧ (2 : ℤ) ∣ α.im)) (hnorm : α.norm = (2 : ℤ) ^ (n + 1))
    (h2 : (2 : ℤ) ∣ α.re) :
    ∃ β : Ring17, α = pi17 * β ∧ ¬ ((2 : ℤ) ∣ β.re ∧ (2 : ℤ) ∣ β.im) ∧
      β.norm = (2 : ℤ) ^ n := by
  rcases h2 with ⟨q, hq⟩
  refine ⟨⟨3 * q - 2 * α.im, α.im - q⟩,
    QuadraticAlgebra.ext (by simp [pi17]; linarith) (by simp [pi17]; ring),
    fun ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ ↦
      hprim ⟨⟨q, hq⟩, ⟨r1 + 3 * r2 + α.im, by dsimp at hr1 hr2; omega⟩⟩, ?_⟩
  have hn : α.norm = pi17.norm * (⟨3 * q - 2 * α.im, α.im - q⟩ : Ring17).norm := by
    rw [← map_mul]; congr 1
    exact QuadraticAlgebra.ext (by simp [pi17]; linarith) (by simp [pi17]; ring)
  rw [hnorm, (by decide : pi17.norm = 2), _root_.pow_succ'] at hn; linarith

private lemma ring17_prim_norm_two_pow :
    ∀ (n : ℕ) (α : Ring17), ¬ ((2 : ℤ) ∣ α.re ∧ (2 : ℤ) ∣ α.im) → α.norm = (2 : ℤ) ^ n →
      ∃ u : Ring17, u.norm = 1 ∧ (α = u * pi17 ^ n ∨ α = u * (star pi17) ^ n)
  | 0, α, _, hnorm => ⟨α, by simpa using hnorm, Or.inl (by simp)⟩
  | n + 1, α, hprim, hnorm => by
      have h2prod : (2 : ℤ) ∣ α.re * (α.re + α.im) := by
        have hn := norm_ring17_eq α; rw [hnorm, _root_.pow_succ'] at hn
        exact ⟨(2 : ℤ) ^ n + 2 * α.im ^ 2, by linarith⟩
      have finish_p : ∀ {γ : Ring17}, ¬ ((2 : ℤ) ∣ γ.re ∧ (2 : ℤ) ∣ γ.im) →
          γ.norm = (2 : ℤ) ^ (n + 1) → (2 : ℤ) ∣ γ.re →
          ∃ u : Ring17, u.norm = 1 ∧
            (γ = u * pi17 ^ (n + 1) ∨ γ = u * (star pi17) ^ (n + 1)) := by
        intro γ hγp hγn h2γ
        obtain ⟨β, hγβ, hβp, hβn⟩ := ring17_step_of_two_dvd_re hγp hγn h2γ
        obtain ⟨u, hu, hβc⟩ := ring17_prim_norm_two_pow n β hβp hβn
        rcases hβc with hβ | hβ
        · exact ⟨u, hu, Or.inl (by rw [hγβ, hβ, pow_succ]; ring)⟩
        · rcases n with _ | m
          · exact ⟨u, hu, Or.inl (by rw [hγβ, hβ, pow_zero, mul_one, pow_one, mul_comm])⟩
          · exfalso
            have hγ2 : γ = (2 : Ring17) * (u * (star pi17) ^ m) := by
              rw [hγβ, hβ, _root_.pow_succ']
              linear_combination u * pi17_mul_star * (star pi17) ^ m
            rw [hγ2] at hγp; exact not_prim17_of_two_mul hγp
      rcases Int.prime_two.dvd_or_dvd h2prod with h2re | h2sum
      · exact finish_p hprim hnorm h2re
      · have hstp : ¬ ((2 : ℤ) ∣ (star α).re ∧ (2 : ℤ) ∣ (star α).im) := by
          rintro ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
          change α.re + 1 * α.im = 2 * r1 at hr1; change -α.im = 2 * r2 at hr2
          exact hprim ⟨⟨r1 + r2, by omega⟩, ⟨-r2, by omega⟩⟩
        obtain ⟨u, hu, hsc⟩ := finish_p hstp (by rw [QuadraticAlgebra.norm_star, hnorm])
          (by change (2 : ℤ) ∣ α.re + 1 * α.im; simpa using h2sum)
        refine ⟨star u, by rw [QuadraticAlgebra.norm_star, hu], ?_⟩
        have hinv : ∀ z : Ring17, star α = z → α = star z :=
          fun z hz ↦ by simpa using congrArg star hz
        rcases hsc with hs | hs
        · exact Or.inr (by rw [hinv _ hs, star_mul, star_pow, mul_comm])
        · exact Or.inl (by rw [hinv _ hs, star_mul, star_pow, star_star, mul_comm])

private noncomputable def emb17 : Ring17 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 17) / 2)
  map_one' := by change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * _ = 1; norm_num
  map_mul' x y := by
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_one]
    linear_combination (-(x.im : ℝ) * (y.im : ℝ) / 4) * h17
  map_zero' := by change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * _ = 0; norm_num
  map_add' x y := by simp; ring

private lemma emb17_star_mul_self (x : Ring17) : emb17 (star x) * emb17 x = (x.norm : ℝ) := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [norm_ring17_eq]
  simp only [emb17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
    Int.cast_pow, Int.cast_one, Int.cast_ofNat]
  linear_combination (-(x.im : ℝ) ^ 2 / 4) * h17

private lemma sqrt_seventeen_bounds_of_sq {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ^ 2 < 17) (hb : 17 < b ^ 2) : a < Real.sqrt 17 ∧ Real.sqrt 17 < b :=
  ⟨by rw [← Real.sqrt_sq ha0]; exact Real.sqrt_lt_sqrt (sq_nonneg a) ha,
    by rw [← Real.sqrt_sq hb0]; exact Real.sqrt_lt_sqrt (by norm_num) hb⟩

private lemma ring17_pell_grid :
    ∀ (y : Fin 17) (x : Fin 67), x.val ^ 2 = 17 * y.val ^ 2 + 4 →
      (y.val = 0 ∧ x.val = 2) ∨ (y.val = 16 ∧ x.val = 66) := by decide

private lemma ring17_unit_pos {u : Ring17} (hu : u.norm = 1) (hpos : 0 < emb17 u) :
    ∃ k : ℤ, emb17 u = (4 + Real.sqrt 17) ^ (2 * k) := by
  obtain ⟨hs17_lo, hs17_hi⟩ := sqrt_seventeen_bounds_of_sq (a := 4) (b := 33 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set g1 : ℝ := 4 + Real.sqrt 17
  have hg1_pos : 0 < g1 := by linarith
  have heps : emb17 (eps17 ^ 2) = g1 ^ 2 := by
    rw [map_pow]; simp only [emb17, eps17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    push_cast; ring
  have hste : emb17 (star (eps17 ^ 2)) = (g1 ^ 2)⁻¹ := by
    have hm := emb17_star_mul_self (eps17 ^ 2)
    rw [(by decide : (eps17 ^ 2).norm = 1), Int.cast_one, heps] at hm
    exact eq_inv_of_mul_eq_one_left hm
  have hlog_pos : 0 < Real.log (g1 ^ 2) := Real.log_pos (by nlinarith)
  set k : ℤ := ⌊Real.log (emb17 u) / Real.log (g1 ^ 2)⌋
  set w : Ring17 :=
    if 0 ≤ k then u * (star (eps17 ^ 2)) ^ k.natAbs else u * (eps17 ^ 2) ^ (-k).natAbs
  have hw_norm : w.norm = 1 := by
    have hn1 : eps17.norm ^ 2 = 1 := by decide
    simp only [w]; split_ifs <;> simp [map_mul, map_pow, QuadraticAlgebra.norm_star, hu, hn1]
  have hw_emb : emb17 w = emb17 u * (g1 ^ 2) ^ (-k) := by
    simp only [w]; split_ifs with hk0
    · rw [map_mul, map_pow, hste, inv_pow, ← zpow_natCast, Int.ofNat_natAbs_of_nonneg hk0,
        zpow_neg]
    · rw [map_mul, map_pow, heps, ← zpow_natCast, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ -k)]
  have hw_pos : 0 < emb17 w := by rw [hw_emb]; positivity
  have hlog_w : 0 ≤ Real.log (emb17 w) ∧ Real.log (emb17 w) < Real.log (g1 ^ 2) := by
    rw [hw_emb, Real.log_mul hpos.ne' (by positivity), Real.log_zpow, Int.cast_neg, neg_mul]
    have hfl : (k : ℝ) ≤ Real.log (emb17 u) / Real.log (g1 ^ 2) := Int.floor_le _
    have hcl : Real.log (emb17 u) / Real.log (g1 ^ 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by linarith [(le_div_iff₀ hlog_pos).mp hfl],
      by linarith [(div_lt_iff₀ hlog_pos).mp hcl]⟩
  have hw_ge1 : 1 ≤ emb17 w := Real.exp_log hw_pos ▸ Real.one_le_exp hlog_w.1
  have hw_lt : emb17 w < g1 ^ 2 := by
    rw [← Real.exp_log hw_pos, ← Real.exp_log (by positivity : 0 < g1 ^ 2)]
    exact Real.exp_lt_exp.mpr hlog_w.2
  have hw_lt66 : emb17 w < 66 := by
    have : g1 ^ 2 = 33 + 8 * Real.sqrt 17 := by
      simp only [g1]; linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
    linarith
  have hsw_mul : emb17 (star w) * emb17 w = 1 := by simpa [hw_norm] using emb17_star_mul_self w
  have hsw_pos : 0 < emb17 (star w) := by nlinarith
  have hsw_le1 : emb17 (star w) ≤ 1 := by nlinarith
  have hdiff : emb17 w - emb17 (star w) = (w.im : ℝ) * Real.sqrt 17 := by
    simp only [emb17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; push_cast; ring
  have hy0 : 0 ≤ w.im := by
    exact_mod_cast (nonneg_of_mul_nonneg_left (by linarith) (by positivity : 0 < Real.sqrt 17) :
      (0 : ℝ) ≤ (w.im : ℝ))
  have hy16 : w.im ≤ 16 :=
    Int.lt_add_one_iff.mp (by exact_mod_cast (by nlinarith : (w.im : ℝ) < 17))
  have hpell := four_mul_norm_ring17 w; rw [hw_norm] at hpell
  set Xn := (2 * w.re + w.im).natAbs; set Yn := w.im.toNat
  have hYn : (Yn : ℤ) = w.im := Int.toNat_of_nonneg hy0
  have hpellN : Xn ^ 2 = 17 * Yn ^ 2 + 4 := by
    have hX : (Xn : ℤ) ^ 2 = (2 * w.re + w.im) ^ 2 := by simp [Xn, sq_abs]
    exact_mod_cast (by linarith [hX, show (Yn : ℤ) ^ 2 = w.im ^ 2 by rw [hYn]] :
      (Xn : ℤ) ^ 2 = 17 * (Yn : ℤ) ^ 2 + 4)
  rcases ring17_pell_grid ⟨Yn, by omega⟩ ⟨Xn, by nlinarith⟩ hpellN
    with ⟨hy_z, hx_2⟩ | ⟨hy_16, hx_66⟩
  · dsimp only at hy_z hx_2
    have him0 : w.im = 0 := by omega
    have habs : |2 * w.re + w.im| = 2 := by rw [← Int.natCast_natAbs]; exact_mod_cast hx_2
    rw [him0, add_zero] at habs
    have hre1 : w.re = 1 := by
      rcases (by omega : w.re = 1 ∨ w.re = -1) with h1 | h1; · exact h1
      · exfalso; have : emb17 w = -1 := by simp [emb17, h1, him0]
        linarith
    have hw1 : emb17 w = 1 := by simp [emb17, hre1, him0]
    rw [hw1, zpow_neg] at hw_emb
    exact ⟨k, by rw [eq_of_mul_inv_eq_one hw_emb.symm, ← zpow_natCast g1 2, ← zpow_mul]; rfl⟩
  · exfalso; dsimp only at hy_16 hx_66
    have him16 : w.im = 16 := by omega
    have habs : |2 * w.re + w.im| = 66 := by rw [← Int.natCast_natAbs]; exact_mod_cast hx_66
    rw [him16] at habs
    rcases (by omega : w.re = 25 ∨ w.re = -41) with hre25 | hre41
    · have hweq : w = eps17 ^ 2 := by
        rw [(by ext <;> decide : eps17 ^ 2 = ⟨25, 16⟩)]; exact QuadraticAlgebra.ext hre25 him16
      rw [hweq, heps] at hw_lt; exact lt_irrefl _ hw_lt
    · have : emb17 w < 0 := by
        simp only [emb17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hre41, him16]
        push_cast; linarith
      linarith

private lemma neg_log_one_sub_interval {x x0 x1 u s_lo s_hi : ℝ} (k : ℕ)
    (hx0 : 0 ≤ x0) (hlo : x0 ≤ x) (hhi : x ≤ x1) (hu : x1 ≤ u) (hu1 : u < 1)
    (hslo : s_lo ≤ ∑ i ∈ Finset.range k, x0 ^ (i + 1) / (i + 1) - u ^ (k + 1) / (1 - u))
    (hshi : ∑ i ∈ Finset.range k, x1 ^ (i + 1) / (i + 1) + u ^ (k + 1) / (1 - u) ≤ s_hi) :
    s_lo ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ s_hi := by
  have hx_nonneg : 0 ≤ x := hx0.trans hlo
  have habs : |x| = x := abs_of_nonneg hx_nonneg
  have hz := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; linarith) k
  rw [habs, abs_le] at hz
  have hrem : x ^ (k + 1) / (1 - x) ≤ u ^ (k + 1) / (1 - u) :=
    div_le_div₀ (pow_nonneg (hx_nonneg.trans (hhi.trans hu)) _)
      (pow_le_pow_left₀ hx_nonneg (hhi.trans hu) _) (sub_pos.mpr hu1) (by linarith)
  have hm_lo : ∑ i ∈ Finset.range k, x0 ^ (i + 1) / (i + 1) ≤
      ∑ i ∈ Finset.range k, x ^ (i + 1) / (i + 1) :=
    Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hlo _) (by positivity)
  have hm_hi : ∑ i ∈ Finset.range k, x ^ (i + 1) / (i + 1) ≤
      ∑ i ∈ Finset.range k, x1 ^ (i + 1) / (i + 1) :=
    Finset.sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nonneg hhi _) (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma g1_g2_log_convergent_bounds :
    (209 / 100 : ℝ) < Real.log (4 + Real.sqrt 17) ∧
      Real.log (4 + Real.sqrt 17) < 21 / 10 ∧
      (6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 ∧
      Real.log 3 < 11 / 10 ∧ Real.log 5 < 161 / 100 ∧
      |(184165 : ℝ) * Real.log ((21 + 5 * Real.sqrt 17) / 4) -
        205922 * Real.log (4 + Real.sqrt 17)| < 1 / 1000000 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_seventeen_bounds_of_sq
    (a := 412310562561766 / 100000000000000) (b := 412310562561767 / 100000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := neg_log_one_sub_interval 11
    (x := 1 / 16) (x0 := 1 / 16) (x1 := 1 / 16) (u := 1 / 16)
    (s_lo := 64538521137567 / 1000000000000000) (s_hi := 64538521137576 / 1000000000000000)
    (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hb := neg_log_one_sub_interval 10
    (x := 1 / 25) (x0 := 1 / 25) (x1 := 1 / 25) (u := 1 / 25)
    (s_lo := 40821994520254 / 1000000000000000) (s_hi := 40821994520257 / 1000000000000000)
    (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  have hc := neg_log_one_sub_interval 7
    (x := 1 / 81) (x0 := 1 / 81) (x1 := 1 / 81) (u := 1 / 81)
    (s_lo := 12422519998556 / 1000000000000000) (s_hi := 12422519998559 / 1000000000000000)
    (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])
  rw [show -Real.log (1 - (1 / 16 : ℝ)) = Real.log (16 / 15) by
    rw [show (1 : ℝ) - 1 / 16 = (16 / 15)⁻¹ by norm_num, Real.log_inv, neg_neg]] at ha
  rw [show -Real.log (1 - (1 / 25 : ℝ)) = Real.log (25 / 24) by
    rw [show (1 : ℝ) - 1 / 25 = (25 / 24)⁻¹ by norm_num, Real.log_inv, neg_neg]] at hb
  rw [show -Real.log (1 - (1 / 81 : ℝ)) = Real.log (81 / 80) by
    rw [show (1 : ℝ) - 1 / 81 = (81 / 80)⁻¹ by norm_num, Real.log_inv, neg_neg]] at hc
  have hcomb (v : ℝ) (e1 e2 e3 : ℕ)
      (hv : v = (16 / 15) ^ e1 * (25 / 24) ^ e2 * (81 / 80) ^ e3) :
      Real.log v =
        e1 * Real.log (16 / 15) + e2 * Real.log (25 / 24) + e3 * Real.log (81 / 80) := by
    rw [hv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hl2 := hcomb 2 7 5 3 (by norm_num); norm_num at hl2
  have hl3 := hcomb 3 11 8 5 (by norm_num); norm_num at hl3
  have hl5 := hcomb 5 16 12 7 (by norm_num); norm_num at hl5
  clear hcomb
  set g1 := 4 + Real.sqrt 17; set y1 := (g1 - 8) / g1
  have hy1 := neg_log_one_sub_interval 7 (x := y1)
    (x0 := 1515499505871 / 100000000000000) (x1 := 1515499505872 / 100000000000000)
    (u := 16 / 1000) (s_lo := 15271005581253 / 1000000000000000)
    (s_hi := 15271005581275 / 1000000000000000) (by norm_num)
    (by simp only [y1, g1]; rw [le_div_iff₀ (by linarith)]; linarith)
    (by simp only [y1, g1]; rw [div_le_iff₀ (by linarith)]; linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num [Finset.sum_range_succ])
  have hy1_id : -Real.log (1 - y1) = Real.log g1 - 3 * Real.log 2 := by
    have hg1_ne : g1 ≠ 0 := by simp [g1]; linarith
    rw [show 1 - y1 = 8 / g1 by simp only [y1]; field_simp; ring,
      Real.log_div (by norm_num) hg1_ne, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hy1_id] at hy1
  set g2 := (21 + 5 * Real.sqrt 17) / 4; set R2 : ℝ := 204800 / 19683; set y2 := 1 - g2 / R2
  have hy2 := neg_log_one_sub_interval 3 (x := y2)
    (x0 := 9956036967 / 100000000000000) (x1 := 9956036968 / 100000000000000)
    (u := 1 / 10000) (s_lo := 99565326131 / 1000000000000000)
    (s_hi := 99565326144 / 1000000000000000) (by norm_num)
    (by simp only [y2, g2, R2]; linarith) (by simp only [y2, g2, R2]; linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
    (by norm_num [Finset.sum_range_succ])
  have hy2_id : -Real.log (1 - y2) =
      13 * Real.log 2 + 2 * Real.log 5 - 9 * Real.log 3 - Real.log g2 := by
    have hR2 : Real.log R2 = 13 * Real.log 2 + 2 * Real.log 5 - 9 * Real.log 3 := by
      rw [show R2 = (2 : ℝ) ^ 13 * 5 ^ 2 / 3 ^ 9 by norm_num [R2],
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [show 1 - y2 = g2 / R2 by simp [y2],
      Real.log_div (by simp [g2]; linarith) (by positivity), hR2]; ring
  rw [hy2_id] at hy2; clear hy1_id hy2_id hs_lo hs_hi
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma b4_small_odd_grid :
    ∀ k : Fin 26, ∃ p ∈ ([7, 11, 13, 19, 23, 41] : List ℕ),
      0 < p ∧ isNonSqMod ((binPowNatMod 2 1 p 8 (2 * k.val + 11) + 17) % p) p = true := by decide

private lemma two_pow_add_seventeen_linear_form {a z : ℕ} (ha_odd : Odd a) (ha63 : 63 ≤ a)
    (heq : z ^ 2 = 2 ^ a + 17) :
    ∃ k : ℤ,
      0 < |((a - 2 : ℕ) : ℝ) * Real.log ((21 + 5 * Real.sqrt 17) / 4) -
            ((4 * k : ℤ) : ℝ) * Real.log (4 + Real.sqrt 17)| ∧
        |((a - 2 : ℕ) : ℝ) * Real.log ((21 + 5 * Real.sqrt 17) / 4) -
          ((4 * k : ℤ) : ℝ) * Real.log (4 + Real.sqrt 17)| <
          12 / (2 : ℝ) ^ ((a - 1) / 2) := by
  set n : ℕ := a - 2; set w : ℕ := (a - 1) / 2
  have hw31 : 31 ≤ w := by omega
  have ha_w : a = 2 * w + 1 := by rcases ha_odd with ⟨u, rfl⟩; omega
  have hz_gt_2w : 2 ^ w < z := by
    have hnat : z * z = 2 ^ (2 * w + 1) + 17 := by rw [← sq, ← ha_w]; exact heq
    have hsq : 2 ^ w * 2 ^ w < z * z := by
      rw [hnat, show 2 * w + 1 = w + w + 1 by omega, pow_succ, pow_add]
      nlinarith [Nat.one_le_two_pow (n := w)]
    nlinarith
  rcases odd_of_sq_eq_two_pow_add_seventeen (by omega) heq with ⟨t, hzt⟩
  set α : Ring17 := ⟨(t : ℤ), 1⟩
  have hα_prim : ¬ ((2 : ℤ) ∣ α.re ∧ (2 : ℤ) ∣ α.im) := by
    rintro ⟨_, ⟨q, hq⟩⟩; change (1 : ℤ) = 2 * q at hq; omega
  have hα_norm : α.norm = (2 : ℤ) ^ n := by
    have h4 := four_mul_norm_ring17 α
    have h4a : (2 : ℤ) ^ a = 4 * (2 : ℤ) ^ n := by
      rw [show a = 2 + n by omega, pow_add]; norm_num
    have heqZ : (z : ℤ) ^ 2 = (2 : ℤ) ^ a + 17 := by exact_mod_cast heq
    change 4 * α.norm = (2 * (t : ℤ) + 1) ^ 2 - 17 * 1 ^ 2 at h4
    rw [show (z : ℤ) = 2 * (t : ℤ) + 1 by rw [hzt]; push_cast; ring, h4a] at heqZ; linarith
  obtain ⟨u, hu_norm, hα_c⟩ := ring17_prim_norm_two_pow n α hα_prim hα_norm
  obtain ⟨hs17_gt4, hs17_lt5⟩ := sqrt_seventeen_bounds_of_sq (a := 4) (b := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hα_emb : emb17 α = ((z : ℝ) + Real.sqrt 17) / 2 := by
    simp only [emb17, α, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hzt]; push_cast; ring
  have hsα_emb : emb17 (star α) = ((z : ℝ) - Real.sqrt 17) / 2 := by
    simp only [emb17, α, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, hzt]; push_cast; ring
  have hpi_emb : emb17 pi17 = (5 + Real.sqrt 17) / 2 := by
    simp only [emb17, pi17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; push_cast; ring
  have hspi_emb : emb17 (star pi17) = (5 - Real.sqrt 17) / 2 := by
    simp only [emb17, pi17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; push_cast; ring
  have hz_ge33 : (33 : ℝ) ≤ (z : ℝ) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 6 ≤ w)
    exact_mod_cast (by omega : 33 ≤ z)
  have hα_pos : 0 < emb17 α := by rw [hα_emb]; linarith
  have hspi_pos : 0 < emb17 (star pi17) := by rw [hspi_emb]; linarith
  set g1 : ℝ := 4 + Real.sqrt 17; set g2 : ℝ := (21 + 5 * Real.sqrt 17) / 4
  have hg2_div : emb17 pi17 / emb17 (star pi17) = g2 := by
    rw [hpi_emb, hspi_emb, div_eq_iff (by linarith)]; simp only [g2]
    linear_combination (5 / 8 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have hu_pos : 0 < emb17 u := by
    have hpi_pos : 0 < emb17 pi17 := by rw [hpi_emb]; linarith
    rcases hα_c with h | h <;>
      (rw [h, map_mul, map_pow] at hα_pos; exact pos_of_mul_pos_left hα_pos (by positivity))
  obtain ⟨k0, hu_eq⟩ := ring17_unit_pos hu_norm hu_pos
  have hu_eq' : emb17 u = g1 ^ (2 * k0) := hu_eq
  have hsu_eq : emb17 (star u) = g1 ^ (-(2 * k0)) := by
    have hm := emb17_star_mul_self u; rw [hu_norm, Int.cast_one, hu_eq'] at hm
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hm
  have hu_div : emb17 u / emb17 (star u) = g1 ^ (4 * k0) := by
    rw [hu_eq', hsu_eq, div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ (by positivity)]
    congr 1; omega
  set ratio := ((z : ℝ) + Real.sqrt 17) / ((z : ℝ) - Real.sqrt 17)
  have hrat_eq : emb17 α / emb17 (star α) = ratio := by
    simp only [ratio]; rw [hα_emb, hsα_emb]; field_simp
  have hlog_pos : 0 < Real.log ratio :=
    Real.log_pos (by simp only [ratio]; rw [one_lt_div (by linarith)]; linarith)
  have hlog_lt : Real.log ratio < 12 / (2 : ℝ) ^ w := by
    have hrat_pos : 0 < ratio := by simp only [ratio]; exact div_pos (by linarith) (by linarith)
    have h1 : Real.log ratio ≤ ratio - 1 := Real.log_le_sub_one_of_pos hrat_pos
    have h2 : ratio - 1 = 2 * Real.sqrt 17 / ((z : ℝ) - Real.sqrt 17) := by
      have : (z : ℝ) - Real.sqrt 17 ≠ 0 := by linarith
      simp only [ratio]; field_simp; ring
    have hz2w : (2 : ℝ) ^ w + 1 ≤ (z : ℝ) := by exact_mod_cast hz_gt_2w
    have h2w32 : (32 : ℝ) ≤ (2 : ℝ) ^ w := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 2 * Real.sqrt 17 / ((z : ℝ) - Real.sqrt 17) < 12 / (2 : ℝ) ^ w := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) w]
    linarith
  rcases hα_c with h | h
  · refine ⟨-k0, ?_⟩
    have hdiv : ratio = g1 ^ (4 * k0) * g2 ^ n := by
      rw [← hrat_eq, h, star_mul, mul_comm (star _), star_pow, map_mul, map_mul,
        mul_div_mul_comm, hu_div, map_pow, map_pow, ← div_pow, hg2_div]
    have hlg : Real.log ratio = ((4 * k0 : ℤ) : ℝ) * Real.log g1 + (n : ℝ) * Real.log g2 := by
      rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow]
    have heq_abs :
        |(n : ℝ) * Real.log g2 - ((4 * -k0 : ℤ) : ℝ) * Real.log g1| = Real.log ratio := by
      rw [show (n : ℝ) * Real.log g2 - ((4 * -k0 : ℤ) : ℝ) * Real.log g1 = Real.log ratio by
        rw [hlg]; push_cast; ring, abs_of_pos hlog_pos]
    rw [heq_abs]; exact ⟨hlog_pos, hlog_lt⟩
  · refine ⟨k0, ?_⟩
    have hdiv : ratio = g1 ^ (4 * k0) * (g2 ^ n)⁻¹ := by
      rw [← hrat_eq, h, star_mul, mul_comm (star _), star_pow, star_star, map_mul, map_mul,
        mul_div_mul_comm, hu_div, map_pow, map_pow, ← div_pow, ← inv_div, hg2_div, inv_pow]
    have hlg : Real.log ratio = ((4 * k0 : ℤ) : ℝ) * Real.log g1 - (n : ℝ) * Real.log g2 := by
      rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_zpow,
        Real.log_inv, Real.log_pow, sub_eq_add_neg]
    have heq_abs :
        |(n : ℝ) * Real.log g2 - ((4 * k0 : ℤ) : ℝ) * Real.log g1| = Real.log ratio := by
      rw [← abs_neg, neg_sub, ← hlg, abs_of_pos hlog_pos]
    rw [heq_abs]; exact ⟨hlog_pos, hlog_lt⟩

private lemma not_isSquare_seventeen : ¬ IsSquare (17 : ℕ) := by
  rintro ⟨r, hr⟩; rcases (by omega : r ≤ 4 ∨ 5 ≤ r) with h | h <;> nlinarith

private lemma g1_g2_mul_indep {k₁ k₂ : ℤ}
    (hmul : (4 + Real.sqrt 17) ^ k₁ * ((21 + 5 * Real.sqrt 17) / 4) ^ k₂ = 1) :
    k₁ = 0 ∧ k₂ = 0 := by
  set g1 : ℝ := 4 + Real.sqrt 17; set g2 : ℝ := (21 + 5 * Real.sqrt 17) / 4
  obtain ⟨hs_gt4, hs_lt5⟩ := sqrt_seventeen_bounds_of_sq (a := 4) (b := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpi_emb : emb17 pi17 = (5 + Real.sqrt 17) / 2 := by
    simp only [emb17, pi17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; push_cast; ring
  have hspi_emb : emb17 (star pi17) = (5 - Real.sqrt 17) / 2 := by
    simp only [emb17, pi17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; push_cast; ring
  have hg2_div : emb17 pi17 / emb17 (star pi17) = g2 := by
    rw [hpi_emb, hspi_emb, div_eq_iff (by linarith)]; simp only [g2]
    linear_combination (5 / 8 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have hemb_inj : Function.Injective emb17 := by
    intro x y hxy
    have hsub : ((x.re - y.re : ℤ) : ℝ) +
        ((x.im - y.im : ℤ) : ℝ) * ((1 + Real.sqrt 17) / 2) = 0 := by
      simp only [emb17, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
      push_cast; linarith
    have him0 : x.im = y.im := by
      by_contra hne
      have hirr17 := irrational_sqrt_natCast_iff.mpr not_isSquare_seventeen
      have hneR : (x.im : ℝ) - (y.im : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      push_cast at hsub
      exact hirr17 ⟨((-2 * (x.re - y.re) - (x.im - y.im) : ℤ) : ℚ) / ((x.im - y.im : ℤ) : ℚ),
        by push_cast; rw [div_eq_iff hneR]; linarith only [hsub]⟩
    have hre0 : x.re = y.re := by
      rw [him0, sub_self, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hsub; omega
    exact QuadraticAlgebra.ext hre0 him0
  have hk2_zero_of_nonneg : ∀ (m : ℕ) (k : ℤ), g1 ^ k * g2 ^ m = 1 → m = 0 := by
    intro m k hm
    rcases m with _ | m; · rfl
    · exfalso; rw [← hg2_div, div_pow] at hm
      have hg1_eps : emb17 eps17 = g1 := by
        simp only [emb17, eps17, g1, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        push_cast; ring
      have hg1_inv : emb17 (-star eps17) = g1⁻¹ := by
        have h1 := emb17_star_mul_self eps17
        rw [(by decide : eps17.norm = -1), Int.cast_neg, Int.cast_one, hg1_eps] at h1
        rw [map_neg]; exact eq_inv_of_mul_eq_one_left (by linarith)
      set up : Ring17 := if 0 ≤ k then eps17 ^ k.natAbs else (-star eps17) ^ (-k).natAbs
      have hup_emb : emb17 up = g1 ^ k := by
        simp only [up]; split_ifs with hk0
        · rw [map_pow, hg1_eps, ← zpow_natCast, Int.ofNat_natAbs_of_nonneg hk0]
        · rw [map_pow, hg1_inv, inv_pow, ← zpow_natCast,
            Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ -k), ← zpow_neg, neg_neg]
      have hspi_pos : 0 < emb17 (star pi17) := by rw [hspi_emb]; linarith
      have hR : emb17 (up * pi17 ^ (m + 1)) = emb17 ((star pi17) ^ (m + 1)) := by
        rw [map_mul, map_pow, map_pow, hup_emb]
        exact (div_eq_one_iff_eq (by positivity)).mp (by rwa [mul_div_assoc])
      have hdvd_spi : pi17 ∣ (star pi17) ^ (m + 1) :=
        ⟨up * pi17 ^ m, by rw [← hemb_inj hR, _root_.pow_succ']; ring⟩
      have h5_dvd : pi17 ∣ (5 : Ring17) ^ (m + 1) := by
        rw [(by ext <;> decide : (5 : Ring17) = star pi17 + pi17), add_pow,
          Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one,
          show m + 1 - (m + 1) = 0 by omega, pow_zero]
        refine dvd_add (Finset.dvd_sum fun i hi ↦ ?_) hdvd_spi
        rw [Finset.mem_range] at hi
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self pi17 (by omega : m + 1 - i ≠ 0)) _) _
      have hnorm_dvd : pi17.norm ∣ ((5 : Ring17) ^ (m + 1)).norm := by
        rcases h5_dvd with ⟨c, hc⟩; rw [hc, map_mul]; exact dvd_mul_right _ _
      rw [map_pow, (by decide : pi17.norm = 2), (by decide : (5 : Ring17).norm = 25)]
        at hnorm_dvd
      have := Prime.dvd_of_dvd_pow Int.prime_two hnorm_dvd; omega
  have hk₂0 : k₂ = 0 := by
    rcases le_or_gt 0 k₂ with hk0 | hk0
    · lift k₂ to ℕ using hk0
      exact_mod_cast hk2_zero_of_nonneg k₂ k₁ (by simpa using hmul)
    · have h1 := congrArg Inv.inv hmul
      rw [mul_inv, ← zpow_neg, ← zpow_neg, inv_one,
        show -k₂ = ((-k₂).toNat : ℤ) by omega, zpow_natCast] at h1
      have := hk2_zero_of_nonneg (-k₂).toNat (-k₁) h1; omega
  subst hk₂0; rw [zpow_zero, mul_one] at hmul
  exact ⟨(zpow_eq_one_iff_right₀ (by simp [g1]; linarith) (by simp [g1]; linarith)).mp hmul,
    rfl⟩

private lemma lmn_lower_bound_g1_g2 {n : ℕ} {k : ℤ} (hk_pos : 0 < k)
    (hg1_lo : (209 / 100 : ℝ) < Real.log (4 + Real.sqrt 17))
    (hg1_hi : Real.log (4 + Real.sqrt 17) < 21 / 10)
    (hl2_hi : Real.log 2 < 6932 / 10000) (hl5_hi : Real.log 5 < 161 / 100)
    (hc_lo : 2 < Real.log ((21 + 5 * Real.sqrt 17) / 4))
    (hc_hi : Real.log ((21 + 5 * Real.sqrt 17) / 4) < 12 / 5) (hn_pos : 0 < n) :
    -(24.34 * 2 ^ 4 *
        (max (Real.log (|((-(4 * k) : ℤ) : ℝ)| / (2 * 5) + |((n : ℤ) : ℝ)| / (2 * (11 / 10))) +
          0.14) (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 *
        (11 / 10) * 5) <
      Real.log |(n : ℝ) * Real.log ((21 + 5 * Real.sqrt 17) / 4) -
        ((4 * k : ℤ) : ℝ) * Real.log (4 + Real.sqrt 17)| := by
  set g1 : ℝ := 4 + Real.sqrt 17
  set g2 : ℝ := (21 + 5 * Real.sqrt 17) / 4
  obtain ⟨hs_gt4, _⟩ := sqrt_seventeen_bounds_of_sq (a := 4) (b := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  open IntermediateField in
  set E : IntermediateField ℚ ℝ := ℚ⟮g1⟯
  have hpoly_g1 : g1 ^ 2 - ((8 : ℤ) : ℝ) * g1 + ((-1 : ℤ) : ℝ) = 0 := by
    simp only [g1]; push_cast
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  have hirr_g1 : Irrational g1 := by
    simpa [g1, add_comm] using
      (irrational_sqrt_natCast_iff.mpr not_isSquare_seventeen).natCast_add 4
  have hint_g1 : IsIntegral ℚ g1 :=
    (Pell.isIntegral_int_of_quadratic_unit hpoly_g1).tower_top
  have _ : FiniteDimensional ℚ E := adjoin.finiteDimensional hint_g1
  have hD : Module.finrank ℚ E = 2 :=
    Pell.finrank_adjoin_of_quadratic_unit hpoly_g1 hirr_g1
  set γ₁ : E := AdjoinSimple.gen ℚ g1
  have hγ₁_coe : (γ₁ : ℝ) = g1 := rfl
  set γ₂ : E := (1 + ((5 : ℕ) : E) * γ₁) * (((4 : ℕ) : E))⁻¹
  have hγ₂_coe : (γ₂ : ℝ) = g2 := by
    change (1 + 5 * g1) * (4 : ℝ)⁻¹ = (21 + 5 * Real.sqrt 17) / 4
    simp only [g1]; ring
  have hh1 : NumberField.absLogHeight₁ (γ₁ : ℝ) = Real.log g1 / 2 := by
    rw [hγ₁_coe]
    exact Pell.absLogHeight₁_of_quadratic_unit
      (by simp [g1]; linarith) (Or.inr rfl) hpoly_g1 hirr_g1
  have hh2 : NumberField.absLogHeight₁ g2 ≤ 5 := by
    have _ : NumberField E := {}
    rw [← hγ₂_coe, show (γ₂ : ℝ) = algebraMap E ℝ γ₂ from rfl,
      NumberField.absLogHeight₁_map]
    dsimp only [γ₂]
    have hm1 := NumberField.absLogHeight₁_mul_le_of_isAlgebraic
      (1 + ((5 : ℕ) : E) * γ₁) (((4 : ℕ) : E)⁻¹)
    have ha1 := NumberField.absLogHeight₁_add_le_of_isAlgebraic
      (1 : E) (((5 : ℕ) : E) * γ₁)
    have hm2 := NumberField.absLogHeight₁_mul_le_of_isAlgebraic ((5 : ℕ) : E) γ₁
    rw [NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_natCast] at hm1
    rw [NumberField.absLogHeight₁_one] at ha1
    rw [NumberField.absLogHeight₁_natCast,
      ← NumberField.absLogHeight₁_map (algebraMap E ℝ) γ₁] at hm2
    push_cast at hm1 ha1 hm2
    change NumberField.absLogHeight₁ ((5 : E) * γ₁) ≤
      Real.log 5 + NumberField.absLogHeight₁ (γ₁ : ℝ) at hm2
    rw [hh1] at hm2
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [hl4] at hm1
    linarith only [hm1, ha1, hm2, hl2_hi, hl5_hi, hg1_hi]
  set B₁ : ℝ := Real.exp (11 / 10); set B₂ : ℝ := Real.exp 5
  have hlmn := LaurentProof.laurentMignotteNesterenko_two_logs_proof E γ₁ γ₂
    (-(4 * k)) (n : ℤ) B₁ B₂ (by rw [hγ₁_coe]; simp [g1]; linarith)
    (by rw [hγ₂_coe]; simp [g2]; linarith)
    (fun k₁ k₂ hm ↦ g1_g2_mul_indep (by rwa [hγ₁_coe, hγ₂_coe] at hm))
    (by omega) (by omega)
    (Real.one_lt_exp_iff.mpr (by norm_num)) (Real.one_lt_exp_iff.mpr (by norm_num))
    (by rw [hD, Nat.cast_ofNat, hh1, hγ₁_coe, Real.log_exp, abs_of_pos (by linarith)]
        exact max_le (by linarith) (max_le (by linarith) (by norm_num)))
    (by rw [hD, Nat.cast_ofNat, hγ₂_coe, Real.log_exp, abs_of_pos (by linarith)]
        exact max_le hh2 (max_le (by linarith) (by norm_num)))
  rw [hD, Nat.cast_ofNat, Real.log_exp, Real.log_exp, hγ₁_coe, hγ₂_coe,
    show ((-(4 * k) : ℤ) : ℝ) * Real.log g1 + ((n : ℤ) : ℝ) * Real.log g2 =
      (n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1 by push_cast; ring] at hlmn
  exact hlmn

private lemma odd_ge_eleven_two_pow_add_seventeen_impossible {a z : ℕ} (ha_odd : Odd a)
    (ha11 : 11 ≤ a) (heq : z ^ 2 = 2 ^ a + 17) : False := by
  by_cases ha_small : a ≤ 61
  · rcases ha_odd with ⟨u, rfl⟩
    obtain ⟨p, _, hp_pos, hnsq⟩ := b4_small_odd_grid ⟨u - 5, by omega⟩
    exact not_sq_mod_of_isNonSqMod hp_pos (congrArg (· % p) heq)
      (by simpa only [show 2 * (u - 5) + 11 = 2 * u + 1 by omega,
        binPowNatMod_eq 2 1 p 8 (2 * u + 1) (by omega), one_mul, Nat.mod_add_mod] using hnsq)
  · have ha63 : 63 ≤ a := by rcases ha_odd with ⟨u, rfl⟩; omega
    obtain ⟨k, hΛ_pos, hΛ_lt⟩ := two_pow_add_seventeen_linear_form ha_odd ha63 heq
    set n : ℕ := a - 2; set w : ℕ := (a - 1) / 2
    have hn61 : 61 ≤ n := by omega
    have hw31 : 31 ≤ w := by omega
    have hn_odd : Odd n := by rcases ha_odd with ⟨u, rfl⟩; exact ⟨u - 1, by omega⟩
    set g1 : ℝ := 4 + Real.sqrt 17; set g2 : ℝ := (21 + 5 * Real.sqrt 17) / 4
    obtain ⟨hg1_lo, hg1_hi, hl2_lo, hl2_hi, hl3_hi, hl5_hi, hconv⟩ :=
      g1_g2_log_convergent_bounds
    change (209 / 100 : ℝ) < Real.log g1 at hg1_lo
    change Real.log g1 < 21 / 10 at hg1_hi
    change |184165 * Real.log g2 - 205922 * Real.log g1| < 1 / 1000000 at hconv
    by_cases hn_small : n < 1600000
    · set Δ : ℤ := 205922 * (n : ℤ) - 184165 * (4 * k)
      have hΔ_ne : Δ ≠ 0 := by
        intro h0; rcases hn_odd with ⟨un, hun⟩
        have : 205922 * (2 * (un : ℤ) + 1) = 184165 * (4 * k) := by
          rw [show (2 * (un : ℤ) + 1) = (n : ℤ) by exact_mod_cast hun.symm]; linarith
        omega
      have hΔ_ge1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs hΔ_ne
      have hid : (Δ : ℝ) * Real.log g1 =
          184165 * ((n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1) +
            (n : ℝ) * (205922 * Real.log g1 - 184165 * Real.log g2) := by
        simp only [Δ]; push_cast; ring
      have hlhs : 209 / 100 < |(Δ : ℝ) * Real.log g1| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < Real.log g1)]; nlinarith
      have h12_2w : 12 / (2 : ℝ) ^ w < 1 / 100000000 := by
        have h2w : (2147483648 : ℝ) ≤ (2 : ℝ) ^ w := by
          rw [show (2147483648 : ℝ) = (2 : ℝ) ^ 31 by norm_num]
          exact pow_le_pow_right₀ (by norm_num) hw31
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2w]
      have ht1 :
          |184165 * ((n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1)| < 1 / 100 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 184165)]; linarith
      have ht2 : |(n : ℝ) * (205922 * Real.log g1 - 184165 * Real.log g2)| < 8 / 5 := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < n)), abs_sub_comm]
        have hnR : (n : ℝ) < 1600000 := by exact_mod_cast hn_small
        nlinarith [abs_nonneg (184165 * Real.log g2 - 205922 * Real.log g1)]
      have htri := abs_add_le
        (184165 * ((n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1))
        ((n : ℝ) * (205922 * Real.log g1 - 184165 * Real.log g2))
      rw [← hid] at htri; linarith
    · push Not at hn_small
      have hc_bounds : 2 < Real.log g2 ∧ Real.log g2 < 12 / 5 := by
        have := abs_lt.mp hconv; exact ⟨by linarith, by linarith⟩
      have h12_lt1 : 12 / (2 : ℝ) ^ w < 1 := by
        rw [div_lt_one (by positivity)]
        have : (32 : ℝ) ≤ (2 : ℝ) ^ w := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hn61R : (61 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn61
      have hk_pos : 0 < k := by
        have hpos_4k : (0 : ℝ) < ((4 * k : ℤ) : ℝ) * Real.log g1 := by
          have := (abs_lt.mp hΛ_lt).2; nlinarith [hc_bounds.1]
        have hkZ : (0 : ℤ) < 4 * k :=
          by exact_mod_cast pos_of_mul_pos_left hpos_4k (by linarith)
        omega
      have hk_le : 4 * k ≤ 2 * (n : ℤ) := by
        have hlo := (abs_lt.mp hΛ_lt).1
        exact_mod_cast (by nlinarith [hc_bounds.2] : ((4 * k : ℤ) : ℝ) < 2 * (n : ℝ)).le
      have hlmn := lmn_lower_bound_g1_g2 hk_pos hg1_lo hg1_hi hl2_hi hl5_hi
        hc_bounds.1 hc_bounds.2 (by omega : 0 < n)
      have hlogΛ_hi :
          Real.log |(n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1| <
            3 - (w : ℝ) * Real.log 2 := by
        have h1 := Real.log_lt_log hΛ_pos hΛ_lt
        have hrhs : Real.log (12 / (2 : ℝ) ^ w) = Real.log 12 - (w : ℝ) * Real.log 2 := by
          rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
        have hl12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; push_cast; ring
        linarith only [h1, hrhs, hl12, hl2_hi, hl3_hi]
      set b' : ℝ := |((-(4 * k) : ℤ) : ℝ)| / (2 * 5) + |((n : ℤ) : ℝ)| / (2 * (11 / 10))
      have hnR : (1600000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
      have h4k_pos : (0 : ℝ) < ((4 * k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
      have hb'_eq : b' = ((4 * k : ℤ) : ℝ) / 10 + (5 / 11 : ℝ) * (n : ℝ) := by
        simp only [b', Int.cast_neg, abs_neg, Int.cast_natCast,
          abs_of_pos h4k_pos, abs_of_pos hn_posR]
        ring
      have hb'_pos : 0 < b' := by linarith only [hb'_eq, h4k_pos, hn_posR]
      have hb'_lt_n : b' < (n : ℝ) := by
        have hkR : ((4 * k : ℤ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk_le
        linarith only [hb'_eq, hkR, hn_posR]
      have hlog_n : Real.log b' + 0.14 ≤ 13 + Real.sqrt (n : ℝ) / 512 := by
        have hlt1 : Real.log b' < Real.log (n : ℝ) := Real.log_lt_log hb'_pos hb'_lt_n
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
        have hl_sqrt : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
          rw [Real.log_sqrt hn_posR.le]; ring
        have hsplit : Real.log (Real.sqrt (n : ℝ)) =
            10 * Real.log 2 + Real.log (Real.sqrt (n : ℝ) / 1024) := by
          rw [Real.log_div hsn_pos.ne' (by norm_num),
            show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
        have hsub := Real.log_le_sub_one_of_pos
          (div_pos hsn_pos (by norm_num : (0 : ℝ) < 1024))
        linarith only [hlt1, hl_sqrt, hsplit, hsub, hl2_hi]
      have hmax_le : max (Real.log b' + 0.14) (max (21 / (2 : ℝ)) (1 / 2)) ≤
          13 + Real.sqrt (n : ℝ) / 512 :=
        max_le hlog_n (max_le (by have := Real.sqrt_nonneg (n : ℝ); linarith)
          (by have := Real.sqrt_nonneg (n : ℝ); linarith))
      have hsq_le : (max (Real.log b' + 0.14) (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 ≤
          169 + (n : ℝ) / 20000 := by
        have hm0 : 0 ≤ max (Real.log b' + 0.14) (max (21 / (2 : ℝ)) (1 / 2)) :=
          le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
            ((le_max_right _ _).trans (le_max_right _ _))
        have hsq1 := pow_le_pow_left₀ hm0 hmax_le 2
        have hsn_1200 : (1200 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.le_sqrt_of_sq_le (by linarith : (1200 : ℝ) ^ 2 ≤ (n : ℝ))
        have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
        nlinarith only [hsq1, hsn_1200, hsq_n]
      have hw_eq : 2 * (w : ℝ) = (n : ℝ) + 1 := by
        exact_mod_cast (show 2 * w = n + 1 by rcases ha_odd with ⟨u, rfl⟩; omega)
      set C : ℝ := 24.34 * 2 ^ 4 * (169 + (n : ℝ) / 20000) * (11 / 10) * 5
      have hmul : 24.34 * 2 ^ 4 *
          (max (Real.log b' + 0.14) (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 *
          (11 / 10) * 5 ≤ C :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) (by norm_num)) (by norm_num)
      have hL_gt : -C < Real.log |(n : ℝ) * Real.log g2 - ((4 * k : ℤ) : ℝ) * Real.log g1| :=
        lt_of_le_of_lt (neg_le_neg hmul) hlmn
      have hC_lt : C < (w : ℝ) * Real.log 2 - 3 := by
        have hwl : (w : ℝ) * (6931 / 10000) ≤ (w : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hl2_lo.le (by linarith only [hw_eq, hnR])
        dsimp only [C]; linarith only [hw_eq, hnR, hwl]
      exact (lt_irrefl (0 : ℝ)) (by
        have h1 := lt_trans hL_gt hlogΛ_hi
        exact lt_trans (sub_pos.mpr hC_lt) (by linarith only [h1]))

end Proof

end Diophantine

/-- Complete classification of natural-number solutions to $2^n + 17 = x^2$: the only solutions
are $(n, x) \in \{(3, 5), (5, 7), (6, 9), (9, 23)\}$. -/
theorem Nat.two_pow_add_seventeen_eq_sq_iff (n x : ℕ) :
    2 ^ n + 17 = x ^ 2 ↔
      (n = 3 ∧ x = 5) ∨ (n = 5 ∧ x = 7) ∨ (n = 6 ∧ x = 9) ∨ (n = 9 ∧ x = 23) := by
  constructor
  · intro heq
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn_odd
    · rw [show n = 2 * m by omega] at heq
      have hx_gt : 2 ^ m < x := by
        have hpow : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [mul_comm, pow_mul]
        nlinarith
      set u := x - 2 ^ m
      set v := x + 2 ^ m
      have huv : u * v = 17 := by
        have hZ : (u : ℤ) * (v : ℤ) = 17 := by
          have huZ : (u : ℤ) = (x : ℤ) - (2 : ℤ) ^ m := by simp [u, Nat.cast_sub hx_gt.le]
          have hvZ : (v : ℤ) = (x : ℤ) + (2 : ℤ) ^ m := by simp [v]
          have heqZ : (2 : ℤ) ^ (2 * m) + 17 = (x : ℤ) ^ 2 := by exact_mod_cast heq
          have hpm : (2 : ℤ) ^ (2 * m) = ((2 : ℤ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
          rw [huZ, hvZ]
          linarith [show ((x : ℤ) - (2 : ℤ) ^ m) * ((x : ℤ) + (2 : ℤ) ^ m) =
            (x : ℤ) ^ 2 - ((2 : ℤ) ^ m) ^ 2 by ring]
        exact_mod_cast hZ
      rcases (by decide : Nat.Prime 17).eq_one_or_self_of_dvd u ⟨v, huv.symm⟩ with hu1 | hu17
      · have hv17 : v = 17 := by rw [hu1, one_mul] at huv; exact huv
        have h2m : 2 ^ (m + 1) = 2 ^ 4 := by rw [_root_.pow_succ']; omega
        have hm3 : m = 3 := by
          have := Nat.pow_right_injective (le_refl 2) h2m; omega
        subst hm3
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by norm_num [u] at hu1; omega⟩))
      · exfalso
        have hv1 : v = 1 := by nlinarith
        have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
    · by_cases hn9 : n ≤ 9
      · rcases hn_odd with ⟨u, rfl⟩
        have hu4 : u ≤ 4 := by omega
        interval_cases u
        · exfalso; norm_num at heq
          rcases (by omega : x ≤ 4 ∨ 5 ≤ x) with hx | hx <;> nlinarith
        · norm_num at heq
          rcases (by omega : x ≤ 4 ∨ x = 5 ∨ 6 ≤ x) with hx | rfl | hx
          · nlinarith
          · exact Or.inl ⟨rfl, rfl⟩
          · nlinarith
        · norm_num at heq
          rcases (by omega : x ≤ 6 ∨ x = 7 ∨ 8 ≤ x) with hx | rfl | hx
          · nlinarith
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · nlinarith
        · exfalso; norm_num at heq
          rcases (by omega : x ≤ 12 ∨ 13 ≤ x) with hx | hx <;> nlinarith
        · norm_num at heq
          rcases (by omega : x ≤ 22 ∨ x = 23 ∨ 24 ≤ x) with hx | rfl | hx
          · nlinarith
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · nlinarith
      · exact False.elim (Diophantine.odd_ge_eleven_two_pow_add_seventeen_impossible hn_odd
          (by rcases hn_odd with ⟨u, rfl⟩; omega) heq.symm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

namespace Int

/-- Complete classification of integer solutions to $2^n + 17 = x^2$: for $n \in \mathbb{N}$ and
$x \in \mathbb{Z}$, we have $2^n + 17 = x^2$ if and only if
$(n, x) \in \{(3, \pm 5), (5, \pm 7), (6, \pm 9), (9, \pm 23)\}$. -/
theorem two_pow_add_seventeen_eq_sq_iff (n : ℕ) (x : ℤ) :
    (2 : ℤ) ^ n + 17 = x ^ 2 ↔
      (n = 3 ∧ (x = 5 ∨ x = -5)) ∨ (n = 5 ∧ (x = 7 ∨ x = -7)) ∨
        (n = 6 ∧ (x = 9 ∨ x = -9)) ∨ (n = 9 ∧ (x = 23 ∨ x = -23)) := by
  have hnat : (2 : ℤ) ^ n + 17 = x ^ 2 ↔ 2 ^ n + 17 = x.natAbs ^ 2 := by
    constructor
    · intro h
      have hZ : ((2 ^ n + 17 : ℕ) : ℤ) = ((x.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; linarith
      exact_mod_cast hZ
    · intro h
      have hZ : (2 : ℤ) ^ n + 17 = (x.natAbs : ℤ) ^ 2 := by exact_mod_cast h
      rw [Int.natCast_natAbs, sq_abs] at hZ; linarith
  rw [hnat, Nat.two_pow_add_seventeen_eq_sq_iff]
  omega

end Int
