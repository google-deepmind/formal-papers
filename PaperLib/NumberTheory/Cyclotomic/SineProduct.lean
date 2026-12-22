module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Sine Products, Half-Interval Logarithms, and Rational Two-Power Sine Values

This module establishes the cyclotomic evaluation of products and logarithmic sums of
$2\sin(\pi a / q)$ over primitive residue classes modulo $q$, together with two arithmetic
rigidity results for rational powers of $2$ and Galois conjugates:

1. **Norm of $1 - e^{i\theta}$ and coprime cyclotomic sine products**: proves
   $\|1 - e^{i\theta}\| = 2|\sin(\theta/2)|$, derives
   $\prod_{\gcd(k,q)=1,\, 0<k<q} 2\sin(\pi k/q) = \Phi_q(1)$ from the factorization of $\Phi_q$
   over primitive $q$-th roots of unity, and evaluates the product at prime powers $p^n$ and
   non-prime-powers $q$.
2. **Half-interval products and logarithmic sums**: folds the reflection symmetry
   $k \mapsto q - k$ for $q \ge 3$ onto $\{a \in [1, q/2] : \gcd(a, q) = 1\}$, obtaining
   $\prod_{a} 2\sin(\pi a/q) = 1$ (and $\sum_a \log(2\sin(\pi a/q)) = 0$) when $q$ is not a
   prime power, and $\bigl(\prod_a 2\sin(\pi a/p^n)\bigr)^2 = p$ (and
   $\sum_a \log(2\sin(\pi a/p^n)) = \frac{1}{2}\log p$) when $q = p^n \ge 3$.
3. **Exact characterization of $2\sin(\pi a/q) = 2^{1-\alpha}$ for $\alpha \in \mathbb{Q}$**:
   shows via algebraic integrality and cyclotomic Galois conjugates that the only solutions with
   $q \ge 2$, $1 \le a < q/2$, $\gcd(a, q) = 1$ are $(q, a) \in \{(4, 1), (6, 1)\}$.
4. **Galois shift invariance of rational log-sine relations**: proves that any $\mathbb{Q}$-linear
   relation $c_0 \log 2 + \sum_a m(a)\log(2\sin(\pi a/q)) = 0$ with
   $m : \mathbb{Z}/q\mathbb{Z} \to \mathbb{Q}$ even is preserved under shifting $a \mapsto b a$
   for every $b \in (\mathbb{Z}/q\mathbb{Z})^\times$.

## Main declarations

* `Complex.norm_one_sub_exp_mul_I`, `Complex.norm_one_sub_exp_two_pi_mul_I_div`.
* `Real.two_mul_sin_mul_pi_div_pos`, `Real.prod_two_mul_sin_coprime_Ioo`,
  `Real.prod_two_mul_sin_coprime_prime_pow`, `Real.prod_two_mul_sin_coprime_not_prime_pow`,
  `Real.two_pow_totient_mul_prod_sin_coprime_eq_one`.
* `Real.prod_two_mul_sin_coprime_half_sq`,
  `Real.prod_two_mul_sin_coprime_half_not_prime_pow`,
  `Real.sum_log_two_mul_sin_coprime_Ico`,
  `Real.prod_two_mul_sin_coprime_half_prime_pow`,
  `Real.sum_log_two_mul_sin_coprime_half_prime_pow`.
* `Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff`,
  `Real.sum_rat_mul_log_two_mul_sin_galois_shift`.

## References

* Tapas Chatterjee, Sonika Dhillon, *Special values of derivatives of certain $L$-functions*,
  arXiv:2408.13737 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

private lemma coprime_Ioo_eq_range {q : ℕ} (hq : 2 ≤ q) :
    (Finset.Ioo 0 q).filter (Nat.Coprime · q) =
      (Finset.range q).filter (Nat.Coprime · q) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range, and_congr_left_iff]
  intro hcop
  refine ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨Nat.pos_of_ne_zero ?_, hk⟩⟩
  rintro rfl
  rw [Nat.coprime_zero_left] at hcop
  omega

private lemma card_coprime_Ioo {q : ℕ} (hq : 2 ≤ q) :
    ((Finset.Ioo 0 q).filter (Nat.Coprime · q)).card = q.totient := by
  rw [coprime_Ioo_eq_range hq, Nat.totient_eq_card_coprime]
  exact congr_arg Finset.card (Finset.filter_congr fun _ _ ↦ Nat.coprime_comm)

private lemma coprime_half_Icc_eq_Ico {q : ℕ} (hq : 3 ≤ q) :
    (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q) =
      (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    refine ⟨⟨ha1, ?_⟩, hcop⟩
    by_contra hlt
    have ha_eq : a = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
    omega
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    exact ⟨⟨ha1, by omega⟩, hcop⟩

private lemma coprime_sub_self {q a : ℕ} (haq : a ≤ q) (hcop : a.Coprime q) :
    (q - a).Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  refine Nat.dvd_one.mp ?_
  rw [← hcop]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - a) q)
  have hdvd : (q - a).gcd q ∣ (q - a) + a := by
    rw [Nat.sub_add_cancel haq]
    exact Nat.gcd_dvd_right (q - a) q
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (q - a) q)).mp hdvd

private lemma coprime_Ioo_eq_half_union {q : ℕ} (hq : 3 ≤ q) :
    (Finset.Ioo 0 q).filter (Nat.Coprime · q) =
      (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q) ∪
        ((Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q)).image (fun a ↦ q - a) := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo,
    Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hk0, hkq⟩, hcop⟩
    by_cases hlt : k < (q + 1) / 2
    · exact Or.inl ⟨⟨hk0, hlt⟩, hcop⟩
    · right
      have hne : 2 * k ≠ q := fun h2k ↦ by
        have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
        omega
      exact ⟨q - k, ⟨⟨by omega, by omega⟩, coprime_sub_self hkq.le hcop⟩, by omega⟩
  · rintro (⟨⟨hk1, hlt⟩, hcop⟩ | ⟨a, ⟨⟨ha1, halt⟩, hcop⟩, rfl⟩)
    · exact ⟨⟨hk1, by omega⟩, hcop⟩
    · exact ⟨⟨by omega, by omega⟩, coprime_sub_self (by omega) hcop⟩

private lemma disjoint_coprime_half_image_sub {q : ℕ} :
    Disjoint ((Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q))
      (((Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q)).image (fun a ↦ q - a)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rcases Finset.mem_image.mp hk2 with ⟨a, ha, hsub⟩
  simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 ha
  omega

private lemma injOn_sub_coprime_half {q : ℕ} :
    Set.InjOn (fun a ↦ q - a)
      (((Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q) : Finset ℕ) : Set ℕ) := by
  intro a₁ ha₁ a₂ ha₂ heq
  simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha₁ ha₂
  change q - a₁ = q - a₂ at heq
  omega

private lemma sin_sub_mul_pi_div {q a : ℕ} (hq : 0 < q) (haq : a ≤ q) :
    Real.sin (((q - a : ℕ) : ℝ) * Real.pi / q) = Real.sin (a * Real.pi / q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Nat.cast_sub haq,
    show ((q : ℝ) - a) * Real.pi / q = Real.pi - a * Real.pi / q by field_simp [hq0],
    Real.sin_pi_sub]

private lemma one_sub_zpow_norm_inv {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z⁻¹‖ = ‖1 - z‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp [hz0]; ring
  rw [h, norm_mul, norm_neg, norm_inv, hz, inv_one, one_mul]

private lemma norm_one_sub_pow_mul_sub_self {z : ℂ} {q a : ℕ} (hzq : z ^ q = 1)
    (hzn : ‖z‖ = 1) (haq : a ≤ q) :
    ‖(1 - z ^ a) * (1 - z ^ (q - a))‖ = ‖1 - z ^ a‖ ^ 2 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzn]; exact one_ne_zero)
  have hinv : z ^ (q - a) = (z ^ a)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero a hz0)
    rw [← pow_add, Nat.add_sub_cancel' haq, hzq, mul_inv_cancel₀ (pow_ne_zero a hz0)]
  have hza : ‖z ^ a‖ = 1 := by rw [norm_pow, hzn, one_pow]
  rw [norm_mul, hinv, one_sub_zpow_norm_inv hza, sq]

private lemma two_mul_sin_sq_eq_one_sub_zeta_mul {q k : ℕ} (hq : 0 < q) (hkq : k ≤ q) :
    ((2 * Real.sin (k * Real.pi / q)) ^ 2 : ℂ) =
      (1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ k) *
        (1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ (q - k)) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζq : ζ ^ q = 1 := (Complex.isPrimitiveRoot_exp q hq.ne').pow_eq_one
  have hmul : ζ ^ k * ζ ^ (q - k) = 1 := by rw [← pow_add, Nat.add_sub_cancel' hkq, hζq]
  have hinv : ζ ^ (q - k) = ζ⁻¹ ^ k := by
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ (pow_ne_zero k hζ0)
    rw [hmul, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
  have hpow : ζ ^ k = Complex.exp ((((2 * k * Real.pi / q : ℝ) : ℂ)) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hinv_pow : ζ⁻¹ ^ k =
      Complex.exp (-((((2 * k * Real.pi / q : ℝ) : ℂ))) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hsum : ζ ^ k + ζ ^ (q - k) = (2 * Real.cos (2 * k * Real.pi / q) : ℝ) := by
    rw [hinv, hpow, hinv_pow, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    push_cast; ring
  have htrig : (2 * Real.sin (k * Real.pi / q)) ^ 2 =
      2 - 2 * Real.cos (2 * k * Real.pi / q) := by
    have harg : 2 * (k : ℝ) * Real.pi / q = 2 * ((k : ℝ) * Real.pi / q) := by ring
    rw [harg]
    linarith [Real.cos_two_mul (k * Real.pi / q), Real.sin_sq_add_cos_sq (k * Real.pi / q)]
  calc ((2 * Real.sin (k * Real.pi / q)) ^ 2 : ℂ)
      = ((2 - 2 * Real.cos (2 * k * Real.pi / q) : ℝ) : ℂ) := by exact_mod_cast htrig
    _ = 2 - (ζ ^ k + ζ ^ (q - k)) := by rw [hsum]; push_cast; rfl
    _ = 1 - (ζ ^ k + ζ ^ (q - k)) + ζ ^ k * ζ ^ (q - k) := by rw [hmul]; ring
    _ = (1 - ζ ^ k) * (1 - ζ ^ (q - k)) := by ring

private lemma zmod_val_mul_coprime_injOn {q u : ℕ} (hu : u.Coprime q) :
    Set.InjOn (fun k : ℕ ↦ (u * k) % q) ((Finset.Ioo 0 q).filter (Nat.Coprime · q)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  simp only [Finset.coe_filter, Finset.mem_Ioo, Set.mem_ofPred_eq] at hk₁ hk₂
  change (u * k₁) % q = (u * k₂) % q at heq
  have hz : (u : ZMod q) * (k₁ : ZMod q) = (u : ZMod q) * (k₂ : ZMod q) := by
    have h1 : ((u * k₁ : ℕ) : ZMod q) = ((u * k₂ : ℕ) : ZMod q) := by
      rw [← ZMod.natCast_mod (u * k₁) q, ← ZMod.natCast_mod (u * k₂) q, heq]
    simpa [Nat.cast_mul] using h1
  let b : (ZMod q)ˣ := ZMod.unitOfCoprime u hu
  have hb_inv : ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * (u : ZMod q) = 1 := by
    change ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * (b : ZMod q) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hk_eq : (k₁ : ZMod q) = (k₂ : ZMod q) := by
    calc (k₁ : ZMod q)
        = ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * k₁) := by
          rw [← mul_assoc, hb_inv, one_mul]
      _ = ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * k₂) := by rw [hz]
      _ = (k₂ : ZMod q) := by rw [← mul_assoc, hb_inv, one_mul]
  rw [← ZMod.val_natCast_of_lt hk₁.1.2, ← ZMod.val_natCast_of_lt hk₂.1.2, hk_eq]

private lemma zmod_mul_mem_coprime_Ioo {q u k : ℕ} (hq : 2 ≤ q) (hu : u.Coprime q)
    (hk : k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q)) :
    (u * k) % q ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q) := by
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
  have hcop_mod : ((u * k) % q).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q (u * k)]
    exact (Nat.coprime_comm.mp (hu.mul_left hk.2)).gcd_eq_one
  refine ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ (by omega)⟩, hcop_mod⟩
  rw [h0, Nat.coprime_zero_left] at hcop_mod
  omega

private lemma coprime_Ioo_image_mul_mod {q u : ℕ} (hq : 2 ≤ q) (hu : u.Coprime q) :
    ((Finset.Ioo 0 q).filter (Nat.Coprime · q)).image (fun k ↦ (u * k) % q) =
      (Finset.Ioo 0 q).filter (Nat.Coprime · q) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact zmod_mul_mem_coprime_Ioo hq hu hk
  · rw [Finset.card_image_of_injOn (zmod_val_mul_coprime_injOn hu)]

private lemma eval_one_cyclotomic_of_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (cyclotomic (p ^ n) ℤ).eval 1 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact eval_one_cyclotomic_prime_pow m

private lemma eval_one_cyclotomic_of_not_prime_pow {q : ℕ} (hq : 2 ≤ q) (hnp : ¬ IsPrimePow q) :
    (cyclotomic q ℤ).eval 1 = 1 :=
  eval_one_cyclotomic_of_not_isPrimePow (by omega) hnp

private lemma aeval_pow_eq_zero_of_aeval_exp {q u : ℕ} (hq : 2 ≤ q) (hu : u.Coprime q)
    {P : ℚ[X]} (hP : aeval (Complex.exp (2 * Real.pi * Complex.I / q)) P = 0) :
    aeval (Complex.exp (2 * Real.pi * Complex.I / q) ^ u) P = 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
    Complex.isPrimitiveRoot_exp q (by omega)
  have hdvd : cyclotomic q ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hζ (by omega)]
    exact minpoly.dvd ℚ _ hP
  have hroot : aeval (Complex.exp (2 * Real.pi * Complex.I / q) ^ u) (cyclotomic q ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
    exact (hζ.pow_of_coprime u hu).isRoot_cyclotomic (by omega)
  rcases hdvd with ⟨Q, rfl⟩
  rw [map_mul, hroot, zero_mul]

private lemma zeta_pow_eq_exp_mod {q k : ℕ} (hq : 0 < q) :
    Complex.exp (2 * Real.pi * Complex.I / q) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * ((k % q : ℕ) : ℂ) / q) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζq : ζ ^ q = 1 := (Complex.isPrimitiveRoot_exp q hq.ne').pow_eq_one
  have hdiv := Nat.div_add_mod k q
  nth_rw 1 [← hdiv]
  rw [pow_add, pow_mul, hζq, one_pow, one_mul]
  dsimp [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; ring

private lemma norm_algebraMap_rat_two_pow (k : ℕ) :
    ‖algebraMap ℚ ℂ ((2 : ℚ) ^ k)‖ = (2 : ℝ) ^ k := by
  rw [show algebraMap ℚ ℂ ((2 : ℚ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma rat_mul_eq_int_of_den_dvd {D : ℕ} {x : ℚ} (hdvd : x.den ∣ D) :
    (((D : ℚ) * x).num : ℚ) = (D : ℚ) * x := by
  rcases hdvd with ⟨t, ht⟩
  have hmul : (D : ℚ) * x = ((t : ℤ) * x.num : ℤ) := by
    rw [ht]; push_cast
    linear_combination (t : ℚ) * Rat.den_mul_eq_num x
  rw [hmul, Rat.num_intCast]

namespace Complex

/-- Norm of $1 - e^{i\theta}$ for real $\theta$: $\|1 - e^{i\theta}\| = 2|\sin(\theta/2)|$. -/
theorem norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - exp ((θ : ℂ) * I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖1 - exp ((θ : ℂ) * I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, exp_ofReal_mul_I_re, sub_im, one_im, exp_ofReal_mul_I_im,
      zero_sub]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith [h2, Real.sin_sq_add_cos_sq (θ / 2)]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsq_abs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    nlinarith [hcos, hsc, hsq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For $0 < k < q$, $\|1 - e^{2\pi i k / q}\| = 2\sin(\pi k / q)$. -/
theorem norm_one_sub_exp_two_pi_mul_I_div {q k : ℕ} (hq : 0 < q) (hk0 : 0 < k) (hkq : k < q) :
    ‖1 - exp (2 * Real.pi * I * k / q)‖ = 2 * Real.sin (k * Real.pi / q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlt : (k : ℝ) * Real.pi / q < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have hk_lt : (k : ℝ) < q := Nat.cast_lt.mpr hkq
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (k * Real.pi / q) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  have harg : (2 * (Real.pi : ℂ) * I * k / q : ℂ) =
      (((2 * Real.pi * k / q : ℝ) : ℂ)) * I := by
    push_cast; ring
  rw [harg, norm_one_sub_exp_mul_I, show 2 * Real.pi * k / q / 2 = k * Real.pi / q by ring,
    abs_of_pos hsin_pos]

end Complex

namespace Real

/-- Positivity of $2\sin(\pi k / q)$ for $0 < k < q$. -/
theorem two_mul_sin_mul_pi_div_pos {q k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    0 < 2 * sin (k * Real.pi / q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (hk0.trans hkq)
  have hlt : (k : ℝ) * Real.pi / q < Real.pi := by
    rw [div_lt_iff₀ hq_pos]
    have hk_lt : (k : ℝ) < q := Nat.cast_lt.mpr hkq
    nlinarith [Real.pi_pos]
  exact mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi (by positivity) hlt)

/-- For every integer $q \ge 2$, the product of $2\sin(\pi k / q)$ over $0 < k < q$ with
$\gcd(k, q) = 1$ equals $\Phi_q(1)$. -/
theorem prod_two_mul_sin_coprime_Ioo {q : ℕ} (hq : 2 ≤ q) :
    ∏ k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q), (2 * sin (k * Real.pi / q)) =
      (((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hq_pos : 0 < q := by omega
  let S : Finset ℕ := (Finset.Ioo 0 q).filter (Nat.Coprime · q)
  let f : ℕ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * k / q)
  have hf_mem : ∀ k ∈ S, f k ∈ primitiveRoots q ℂ := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hk
    rw [mem_primitiveRoots hq_pos]
    dsimp [f]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * k / q : ℂ) =
      2 * Real.pi * Complex.I * ((k : ℂ) / (q : ℂ)) by ring]
    exact Complex.isPrimitiveRoot_exp_of_coprime k q hq0 hk.2
  have hf_inj : Set.InjOn f S := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    dsimp [f] at heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hdiv : ((k₁ : ℂ) / q) = (k₂ : ℂ) / q + n := by
      apply mul_left_cancel₀ hpiI; linear_combination hn
    have hmul : (k₁ : ℂ) = (k₂ : ℂ) + (n : ℂ) * q := by
      apply mul_right_cancel₀ hqC
      calc (k₁ : ℂ) * q = ((k₁ : ℂ) / q) * q * q := by field_simp [hqC]
        _ = ((k₂ : ℂ) / q + n) * q * q := by rw [hdiv]
        _ = ((k₂ : ℂ) + (n : ℂ) * q) * q := by field_simp [hqC]
    have hint : (k₁ : ℤ) = (k₂ : ℤ) + n * (q : ℤ) := by exact_mod_cast hmul
    have hlt1 : (k₁ : ℤ) < q := Int.ofNat_lt.mpr hk₁.1.2
    have hlt2 : (k₂ : ℤ) < q := Int.ofNat_lt.mpr hk₂.1.2
    have hpos1 : (0 : ℤ) < k₁ := Int.natCast_pos.mpr hk₁.1.1
    have hpos2 : (0 : ℤ) < k₂ := Int.natCast_pos.mpr hk₂.1.1
    have hn0 : n = 0 := by nlinarith
    subst hn0
    omega
  have himage : S.image f = primitiveRoots q ℂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro ζ hζ
      rcases Finset.mem_image.mp hζ with ⟨k, hk, rfl⟩
      exact hf_mem k hk
    · rw [Finset.card_image_of_injOn hf_inj, card_coprime_Ioo hq, Complex.card_primitiveRoots]
  have hcyc : (((cyclotomic q ℤ).eval 1 : ℤ) : ℂ) = ∏ k ∈ S, (1 - f k) := by
    have hmap : (((cyclotomic q ℤ).eval 1 : ℤ) : ℂ) = (cyclotomic q ℂ).eval 1 := by
      simpa using (eval_intCast_map (Int.castRingHom ℂ) (cyclotomic q ℤ) 1).symm
    rw [hmap, cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp q hq0),
      eval_prod, ← himage, Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hf_inj hk₁ hk₂ heq)]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hnorm : ‖(((cyclotomic q ℤ).eval 1 : ℤ) : ℂ)‖ =
      ∏ k ∈ S, (2 * sin (k * Real.pi / q)) := by
    rw [hcyc, norm_prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hk
    exact Complex.norm_one_sub_exp_two_pi_mul_I_div hq_pos hk.1.1 hk.1.2
  have hnonneg : 0 ≤ (cyclotomic q ℤ).eval 1 := cyclotomic_nonneg q (le_refl (1 : ℤ))
  have hnorm_lhs : ‖(((cyclotomic q ℤ).eval 1 : ℤ) : ℂ)‖ =
      (((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) := by
    rw [show (((cyclotomic q ℤ).eval 1 : ℤ) : ℂ) =
        ((((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (Int.cast_nonneg hnonneg)]
  exact hnorm.symm.trans hnorm_lhs

/-- For a prime $p$ and $n \ge 1$, the product of $2\sin(\pi k / p^n)$ over primitive residues
$0 < k < p^n$ equals $p$. -/
theorem prod_two_mul_sin_coprime_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∏ k ∈ (Finset.Ioo 0 (p ^ n)).filter (Nat.Coprime · (p ^ n)),
        (2 * sin (k * Real.pi / (p ^ n))) = (p : ℝ) := by
  have hpow : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have h := prod_two_mul_sin_coprime_Ioo hpow
  rw [eval_one_cyclotomic_of_prime_pow hp hn] at h
  simpa [Nat.cast_pow] using h

/-- For $q \ge 2$ not a prime power, the product of $2\sin(\pi k / q)$ over primitive residues
$0 < k < q$ equals $1$. -/
theorem prod_two_mul_sin_coprime_not_prime_pow {q : ℕ} (hq : 2 ≤ q) (hnp : ¬ IsPrimePow q) :
    ∏ k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q), (2 * sin (k * Real.pi / q)) = 1 := by
  rw [prod_two_mul_sin_coprime_Ioo hq, eval_one_cyclotomic_of_not_prime_pow hq hnp, Int.cast_one]

/-- For $q \ge 2$ not a prime power, $2^{\varphi(q)} \prod_{0 < k < q,\, \gcd(k,q)=1}
\sin(\pi k / q) = 1$. -/
theorem two_pow_totient_mul_prod_sin_coprime_eq_one {q : ℕ} (hq : 2 ≤ q)
    (hnp : ¬ IsPrimePow q) :
    (2 : ℝ) ^ q.totient *
      ∏ k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q), sin (k * Real.pi / q) = 1 := by
  have h := prod_two_mul_sin_coprime_not_prime_pow hq hnp
  rw [Finset.prod_mul_distrib, Finset.prod_const _, card_coprime_Ioo hq] at h
  exact h

/-- For $q \ge 3$, the square of the half-interval product $\prod_{1 \le a \le q/2,\, \gcd(a,q)=1}
2\sin(\pi a / q)$ equals $\Phi_q(1)$. -/
theorem prod_two_mul_sin_coprime_half_sq {q : ℕ} (hq : 3 ≤ q) :
    (∏ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
        (2 * sin (a * Real.pi / q))) ^ 2 =
      (((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) := by
  have hprod_split : ∏ k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q),
      (2 * sin (k * Real.pi / q)) =
      (∏ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
        (2 * sin (a * Real.pi / q))) ^ 2 := by
    rw [coprime_Ioo_eq_half_union hq, Finset.prod_union disjoint_coprime_half_image_sub,
      Finset.prod_image (fun a₁ ha₁ a₂ ha₂ heq ↦ injOn_sub_coprime_half ha₁ ha₂ heq)]
    have hcongr : ∏ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
        (2 * sin (((q - a : ℕ) : ℝ) * Real.pi / q)) =
        ∏ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
          (2 * sin (a * Real.pi / q)) := Finset.prod_congr rfl fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha
      rw [sin_sub_mul_pi_div (by omega) (by omega)]
    rw [hcongr, sq]
  rw [coprime_half_Icc_eq_Ico hq, ← hprod_split]
  exact prod_two_mul_sin_coprime_Ioo (by omega)

/-- For $q \ge 3$ not a prime power, $\prod_{1 \le a \le q/2,\, \gcd(a,q)=1}
2\sin(\pi a / q) = 1$. -/
theorem prod_two_mul_sin_coprime_half_not_prime_pow {q : ℕ} (hq : 3 ≤ q)
    (hnp : ¬ IsPrimePow q) :
    ∏ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q), (2 * sin (a * Real.pi / q)) = 1 := by
  have hsq := prod_two_mul_sin_coprime_half_sq hq
  rw [eval_one_cyclotomic_of_not_prime_pow (by omega) hnp, Int.cast_one] at hsq
  have hpos : 0 < ∏ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
      (2 * sin (a * Real.pi / q)) := Finset.prod_pos fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    exact two_mul_sin_mul_pi_div_pos ha.1.1 (by omega)
  nlinarith

/-- For $q \ge 3$ not a prime power, $\sum_{1 \le a < (q+1)/2,\, \gcd(a,q)=1}
\log(2\sin(\pi a / q)) = 0$. -/
theorem sum_log_two_mul_sin_coprime_Ico {q : ℕ} (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q) :
    ∑ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
      log (2 * sin (a * Real.pi / q)) = 0 := by
  have hprod := prod_two_mul_sin_coprime_half_not_prime_pow hq hnp
  rw [coprime_half_Icc_eq_Ico hq] at hprod
  have hne : ∀ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
      2 * sin (a * Real.pi / q) ≠ 0 := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    exact (two_mul_sin_mul_pi_div_pos ha.1.1 (by omega)).ne'
  rw [← log_prod hne, hprod, log_one]

/-- For a prime $p$ and $n \ge 1$ with $p^n \ge 3$,
$\bigl(\prod_{1 \le a \le p^n/2,\, \gcd(a,p^n)=1} 2\sin(\pi a / p^n)\bigr)^2 = p$. -/
theorem prod_two_mul_sin_coprime_half_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hq : 3 ≤ p ^ n) :
    (∏ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
        (2 * sin (a * Real.pi / (p ^ n)))) ^ 2 = (p : ℝ) := by
  have hsq := prod_two_mul_sin_coprime_half_sq hq
  rw [eval_one_cyclotomic_of_prime_pow hp hn] at hsq
  simpa [Nat.cast_pow] using hsq

/-- For a prime $p$ and $n \ge 1$ with $p^n \ge 3$,
$\sum_{1 \le a \le p^n/2,\, \gcd(a,p^n)=1} \log(2\sin(\pi a / p^n)) = \frac{1}{2}\log p$. -/
theorem sum_log_two_mul_sin_coprime_half_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hq : 3 ≤ p ^ n) :
    ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
        log (2 * sin (a * Real.pi / (p ^ n))) = log p / 2 := by
  have hsq := prod_two_mul_sin_coprime_half_prime_pow hp hn hq
  have hne : ∀ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
      2 * sin (a * Real.pi / (p ^ n)) ≠ 0 := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simpa [Nat.cast_pow] using (two_mul_sin_mul_pi_div_pos (q := p ^ n) ha.1.1 (by omega)).ne'
  have hlog : log ((∏ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
      (2 * sin (a * Real.pi / (p ^ n)))) ^ 2) = log (p : ℝ) := congr_arg log hsq
  rw [log_pow, log_prod hne] at hlog
  push_cast at hlog; linarith

private lemma sin_lt_of_nonneg_lt_pi_div_two {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ Real.pi / 2) : sin x < sin y :=
  strictMonoOn_sin ⟨by linarith [Real.pi_pos, hx], hxy.le.trans hy⟩
    ⟨by linarith [Real.pi_pos], hy⟩ hxy

/-- For coprime integers $q \ge 2$ and $1 \le a < q / 2$, $2\sin(\pi a / q) = 2^{1 - \alpha}$
for some $\alpha \in \mathbb{Q}$ if and only if $(q, a) \in \{(4, 1), (6, 1)\}$. -/
theorem two_mul_sin_rat_mul_pi_eq_two_rpow_iff {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha2 : 2 * a < q) (hcop : a.Coprime q) :
    (∃ α : ℚ, 2 * sin (a * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α)) ↔
      (q = 4 ∧ a = 1) ∨ (q = 6 ∧ a = 1) := by
  constructor
  · rintro ⟨α, hα⟩
    have hq3 : 3 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have harg_lt : (a : ℝ) * Real.pi / q < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hq_pos two_pos]
      have h2a : (2 * a : ℝ) < q := by exact_mod_cast ha2
      nlinarith [Real.pi_pos]
    have hsin_lt : sin (a * Real.pi / q) < 1 := by
      simpa [sin_pi_div_two] using
        sin_lt_of_nonneg_lt_pi_div_two (by positivity) harg_lt le_rfl
    let r : ℚ := 1 - α
    have hr_eq : 2 * sin (a * Real.pi / q) = (2 : ℝ) ^ (r : ℝ) := by simpa [r] using hα
    have hr_lt_one : r < 1 := by
      have h2r : (2 : ℝ) ^ (r : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by rw [← hr_eq, rpow_one]; linarith
      exact_mod_cast (rpow_lt_rpow_left_iff one_lt_two).mp h2r
    have hr_nonneg : 0 ≤ r := by
      let d : ℕ := r.den
      have hint_sin : IsIntegral ℤ (2 * sin (a * Real.pi / q)) := by
        simpa [Rat.cast_div, Rat.cast_natCast, div_mul_eq_mul_div] using
          isIntegral_two_mul_sin_rat_mul_pi ((a : ℚ) / q)
      have hpow_int : IsIntegral ℤ ((2 * sin (a * Real.pi / q)) ^ d) := hint_sin.pow d
      have h2pow : (2 * sin (a * Real.pi / q)) ^ d = (2 : ℝ) ^ r.num := by
        rw [hr_eq, ← rpow_natCast, ← rpow_mul (by positivity)]
        have hmul : (r : ℝ) * d = r.num := by
          have hr_mul : (d : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
          linarith
        rw [hmul, rpow_intCast]
      rw [h2pow, show (2 : ℝ) ^ r.num = (((2 : ℚ) ^ r.num : ℚ) : ℝ) by push_cast; rfl] at hpow_int
      have hint_rat : IsIntegral ℤ ((2 : ℚ) ^ r.num) :=
        (isIntegral_ratCast_iff (R := ℤ) (K := ℝ)).mp hpow_int
      obtain ⟨k, hk⟩ := hint_rat.mem_range_ratCast_iff.mp ⟨(2 : ℚ) ^ r.num, rfl⟩
      by_contra hneg
      have hnum_neg : r.num < 0 := Rat.num_neg.mpr (not_le.mp hneg)
      obtain ⟨t, ht⟩ : ∃ t : ℕ, 1 ≤ t ∧ r.num = -(t : ℤ) := ⟨(-r.num).toNat, by omega, by omega⟩
      have hlt_one : (2 : ℚ) ^ r.num < 1 := by
        rw [ht.2, zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀
          (by exact_mod_cast one_lt_pow₀ (by norm_num : 1 < 2) (by omega : t ≠ 0))
      have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by rw [hk]; positivity : (0 : ℚ) < k)
      have hk_lt : k < (1 : ℤ) := by exact_mod_cast hk.symm ▸ hlt_one
      omega
    let m : ℕ := r.num.natAbs
    let k : ℕ := r.den
    have hk_pos : 0 < k := r.den_pos
    have hm_eq : (m : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr_nonneg)
    have hpow_2k : (2 * sin (a * Real.pi / q)) ^ (2 * k) = (2 : ℝ) ^ (2 * m) := by
      rw [hr_eq, ← rpow_natCast, ← rpow_mul (by positivity)]
      have hmul : (r : ℝ) * (2 * k : ℕ) = (2 * m : ℕ) := by
        have hq_mul : (k : ℚ) * r = m := by
          rw [← Int.cast_natCast m, hm_eq]; exact Rat.den_mul_eq_num r
        have hr_mul : (k : ℝ) * r = m := by exact_mod_cast hq_mul
        push_cast; linarith
      rw [hmul, rpow_natCast]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
    have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q (by omega)
    let P : ℚ[X] := ((1 - X ^ a) * (1 - X ^ (q - a))) ^ k - C ((2 : ℚ) ^ (2 * m))
    have haeval : aeval ζ P = 0 := by
      have hsq_eq : (1 - ζ ^ a) * (1 - ζ ^ (q - a)) = ((2 * sin (a * Real.pi / q)) ^ 2 : ℂ) :=
        (two_mul_sin_sq_eq_one_sub_zeta_mul (by omega) (by omega)).symm
      dsimp [P]
      rw [map_sub, map_pow, map_mul, map_sub, map_sub, map_one, map_pow, map_pow, aeval_X,
        aeval_C, hsq_eq,
        show (((2 * sin (a * Real.pi / q)) ^ 2 : ℂ) ^ k) =
            (((2 * sin (a * Real.pi / q)) ^ (2 * k) : ℝ) : ℂ) by
          push_cast; rw [← pow_mul, mul_comm 2 k], hpow_2k]
      norm_num
    let S : Finset ℕ := (Finset.Ioo 0 q).filter (Nat.Coprime · q)
    have hconj : ∀ b ∈ S, ‖1 - ζ ^ (b * a)‖ ^ (2 * k) = (2 : ℝ) ^ (2 * m) := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hb
      have hζb : IsPrimitiveRoot (ζ ^ b) q := hζ.pow_of_coprime b hb.2
      have hPb := aeval_pow_eq_zero_of_aeval_exp hq hb.2 haeval
      have heq_b : ((1 - (ζ ^ b) ^ a) * (1 - (ζ ^ b) ^ (q - a))) ^ k =
          algebraMap ℚ ℂ ((2 : ℚ) ^ (2 * m)) := by
        simpa [P, sub_eq_zero] using hPb
      have hnorm_b := congr_arg (fun z : ℂ ↦ ‖z‖) heq_b
      rw [norm_pow, norm_algebraMap_rat_two_pow,
        norm_one_sub_pow_mul_sub_self hζb.pow_eq_one (hζb.norm'_eq_one (by omega)) (by omega),
        ← pow_mul, mul_comm 2 k, pow_mul, ← pow_mul, mul_comm k 2, ← pow_mul] at hnorm_b
      exact hnorm_b
    have hprod_conj : (∏ b ∈ S, ‖1 - ζ ^ (b * a)‖) ^ (2 * k) =
        (2 : ℝ) ^ (2 * m * q.totient) := by
      rw [← Finset.prod_pow, Finset.prod_congr rfl hconj, Finset.prod_const, card_coprime_Ioo hq,
        ← pow_mul]
    have hprod_lhs : ∏ b ∈ S, ‖1 - ζ ^ (b * a)‖ = (((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) := by
      have hrew : ∏ b ∈ S, ‖1 - ζ ^ (b * a)‖ =
          ∏ b ∈ S, (2 * sin (((a * b) % q : ℕ) * Real.pi / q)) := by
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        have hab := zmod_mul_mem_coprime_Ioo hq hcop hb
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hab
        rw [mul_comm b a, zeta_pow_eq_exp_mod (by omega)]
        exact Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) hab.1.1 hab.1.2
      rw [hrew, ← (Finset.prod_image (f := fun x : ℕ ↦ 2 * sin (x * Real.pi / q))
          (fun x hx y hy heq ↦ zmod_val_mul_coprime_injOn hcop hx hy heq)),
        coprime_Ioo_image_mul_mod hq hcop]
      exact prod_two_mul_sin_coprime_Ioo hq
    rw [hprod_lhs] at hprod_conj
    have hnat : ((cyclotomic q ℤ).eval 1).natAbs ^ (2 * k) = 2 ^ (2 * m * q.totient) := by
      have hcast : (((cyclotomic q ℤ).eval 1).natAbs : ℝ) =
          (((cyclotomic q ℤ).eval 1 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (cyclotomic_nonneg q le_rfl)]
      rw [← hcast] at hprod_conj
      exact_mod_cast hprod_conj
    by_cases hpp : IsPrimePow q
    · rcases hpp with ⟨p, n, hp_prime, hn_pos, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_prime
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      rw [eval_one_cyclotomic_of_prime_pow hp (by omega)] at hnat
      simp only [Int.natAbs_natCast] at hnat
      by_cases hp2 : p = 2
      · subst hp2
        have htot : (2 ^ (t + 1)).totient = 2 ^ t := by
          rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
        have hk_eq : k = m * 2 ^ t := by
          have hexp : 2 * k = 2 * m * (2 ^ (t + 1)).totient :=
            Nat.pow_right_injective (by norm_num) hnat
          rw [htot] at hexp
          exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by simpa [mul_assoc] using hexp)
        rcases lt_trichotomy t 1 with ht0 | rfl | ht2
        · obtain rfl : t = 0 := by omega
          norm_num at hq3
        · left; refine ⟨by norm_num, by omega⟩
        · exfalso
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
            rw [hm0, zero_mul] at hk_eq; omega
          let b_unit : (ZMod (2 ^ (t + 1)))ˣ := (ZMod.unitOfCoprime a hcop)⁻¹
          let b : ℕ := (b_unit : ZMod (2 ^ (t + 1))).val
          have hb_cop : b.Coprime (2 ^ (t + 1)) := ZMod.val_coe_unit_coprime b_unit
          have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, Nat.coprime_zero_left] at hb_cop; omega
          have hb_mem : b ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb_pos, ZMod.val_lt _⟩, hb_cop⟩
          have hba_mod : (b * a) % (2 ^ (t + 1)) = 1 := by
            have : Fact (1 < 2 ^ (t + 1)) := ⟨by omega⟩
            rw [← ZMod.val_natCast (2 ^ (t + 1)) (b * a), Nat.cast_mul, ZMod.natCast_zmod_val]
            change ((b_unit * ZMod.unitOfCoprime a hcop : (ZMod (2 ^ (t + 1)))ˣ) :
              ZMod (2 ^ (t + 1))).val = 1
            rw [inv_mul_cancel, Units.val_one, ZMod.val_one]
          have hconj_b := hconj b hb_mem
          have hzeta_ba : ζ ^ (b * a) = ζ := by
            rw [zeta_pow_eq_exp_mod (by positivity), hba_mod, Nat.cast_one, mul_one]
          have hnorm_zeta : ‖1 - ζ‖ = 2 * sin (Real.pi / (2 ^ (t + 1))) := by
            dsimp [ζ]
            simpa using Complex.norm_one_sub_exp_two_pi_mul_I_div (by positivity) zero_lt_one
              (by omega : 1 < 2 ^ (t + 1))
          rw [hzeta_ba, hnorm_zeta, hk_eq, show 2 * (m * 2 ^ t) = 2 ^ (t + 1) * m by ring,
            pow_mul] at hconj_b
          have hsin1_pos : 0 < 2 * sin (Real.pi / (2 ^ (t + 1))) := by
            simpa using two_mul_sin_mul_pi_div_pos (q := 2 ^ (t + 1)) zero_lt_one (by omega)
          have hpow_m : (2 * sin (Real.pi / (2 ^ (t + 1)))) ^ (2 ^ (t + 1)) = 4 := by
            refine (pow_left_inj₀ (by positivity) (by norm_num) hm_pos.ne').mp ?_
            rw [hconj_b, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
          have hgt1 : 1 < 2 * sin (Real.pi / (2 ^ (t + 1))) := by
            by_contra hle
            linarith [pow_le_one₀ (n := 2 ^ (t + 1)) hsin1_pos.le (not_lt.mp hle)]
          have h8 : 8 ≤ (2 ^ (t + 1) : ℕ) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ t + 1))
          have hlt_pi6 : Real.pi / (2 ^ (t + 1)) < Real.pi / 6 :=
            div_lt_div_of_pos_left Real.pi_pos (by norm_num)
              (by exact_mod_cast (by omega : 6 < 2 ^ (t + 1)))
          have hsin_lt_half := sin_lt_of_nonneg_lt_pi_div_two (by positivity) hlt_pi6
            (by linarith [Real.pi_pos])
          rw [sin_pi_div_six] at hsin_lt_half
          linarith
      · exfalso
        have hp_dvd : p ∣ 2 ^ (2 * m * (p ^ (t + 1)).totient) :=
          hnat ▸ dvd_pow_self p (by omega)
        exact hp2 ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp
          (hp.dvd_of_dvd_pow hp_dvd)).symm
    · rw [eval_one_cyclotomic_of_not_prime_pow hq hpp] at hnat
      simp only [Int.natAbs_one, one_pow] at hnat
      have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
      have hexp0 : 2 * m * q.totient = 0 := by
        by_contra hne
        have := one_lt_pow₀ (by norm_num : 1 < 2) hne
        omega
      have hm0 : m = 0 := by nlinarith
      have hr0 : r = 0 := by rw [← Rat.num_div_den r, ← hm_eq, hm0]; simp
      have hsin_half : sin (a * Real.pi / q) = sin (Real.pi / 6) := by
        rw [hr0, Rat.cast_zero, rpow_zero] at hr_eq
        rw [sin_pi_div_six]; linarith
      have harg_nonneg : 0 ≤ (a : ℝ) * Real.pi / q := by positivity
      have harg_eq : (a : ℝ) * Real.pi / q = Real.pi / 6 :=
        strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], harg_lt.le⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsin_half
      have h6a : 6 * a = q := by
        have h6 : (a : ℝ) * 6 = q := by
          have hqC : (q : ℝ) ≠ 0 := hq_pos.ne'
          have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hqC, hpi0] at harg_eq; linarith
        have h6' : a * 6 = q := by exact_mod_cast h6
        omega
      have ha_eq : a = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨6, by omega⟩
      right; exact ⟨by omega, ha_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨1 / 2, ?_⟩
      rw [show ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by norm_num, sin_pi_div_four,
        show (2 : ℝ) ^ ((1 : ℝ) - ((1 / 2 : ℚ) : ℝ)) = √2 by norm_num [rpow_div_two_eq_sqrt]]
      ring
    · refine ⟨1, ?_⟩
      rw [show ((1 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, sin_pi_div_six]
      norm_num

private lemma log_two_pow_mul_prod_sin_pow {q : ℕ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, 0 < k ∧ k < q) (a : ℕ) (e : ZMod q → ℕ) :
    log ((2 : ℝ) ^ a * ∏ k ∈ S, (2 * sin (k * Real.pi / q)) ^ e k) =
      (a : ℝ) * log 2 + ∑ k ∈ S, (e k : ℝ) * log (2 * sin (k * Real.pi / q)) := by
  have hsin : ∀ k ∈ S, 0 < 2 * sin (k * Real.pi / q) := fun k hk ↦
    two_mul_sin_mul_pi_div_pos (hS k hk).1 (hS k hk).2
  rw [log_mul (by positivity) (Finset.prod_pos fun k hk ↦ pow_pos (hsin k hk) _).ne',
    log_pow, log_prod fun k hk ↦ (pow_pos (hsin k hk) _).ne']
  simp_rw [log_pow]

/-- Galois shift invariance of rational linear relations among $\log 2$ and
$\log(2\sin(\pi a / q))$: if $c_0 \log 2 + \sum_a m(a)\log(2\sin(\pi a / q)) = 0$ with
$m : \mathbb{Z}/q\mathbb{Z} \to \mathbb{Q}$ even, then the same identity holds with $m(a)$
replaced by $m(ba)$ for every $b \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem sum_rat_mul_log_two_mul_sin_galois_shift {q : ℕ} (hq : 3 ≤ q) (c₀ : ℚ)
    (m : ZMod q → ℚ) (hm_even : ∀ x : ZMod q, m (-x) = m x)
    (hsum : (c₀ : ℝ) * log 2 +
      ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
        (m a : ℝ) * log (2 * sin (a * Real.pi / q)) = 0)
    (b : (ZMod q)ˣ) :
    (c₀ : ℝ) * log 2 +
      ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
        (m ((b : ZMod q) * a) : ℝ) * log (2 * sin (a * Real.pi / q)) = 0 := by
  let H : Finset ℕ := (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q)
  let S : Finset ℕ := (Finset.Ioo 0 q).filter (Nat.Coprime · q)
  have hS_mem : ∀ k ∈ S, 0 < k ∧ k < q := fun k hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hk; exact hk.1
  have hfold (g : ZMod q → ℚ) (hg : ∀ x : ZMod q, g (-x) = g x) :
      ∑ k ∈ S, (g k : ℝ) * log (2 * sin (k * Real.pi / q)) =
        2 * ∑ a ∈ H, (g a : ℝ) * log (2 * sin (a * Real.pi / q)) := by
    dsimp only [S, H]
    rw [coprime_Ioo_eq_half_union hq, Finset.sum_union disjoint_coprime_half_image_sub,
      Finset.sum_image (fun a₁ ha₁ a₂ ha₂ heq ↦ injOn_sub_coprime_half ha₁ ha₂ heq)]
    have hsub : ∑ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
        (g ((q - a : ℕ) : ZMod q) : ℝ) * log (2 * sin (((q - a : ℕ) : ℝ) * Real.pi / q)) =
        ∑ a ∈ (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q),
          (g a : ℝ) * log (2 * sin (a * Real.pi / q)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha
      have hzq : ((q - a : ℕ) : ZMod q) = -(a : ZMod q) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hzq, hg, sin_sub_mul_pi_div (by omega) (by omega)]
    rw [hsub, two_mul]
  have hsum_S : (2 * c₀ : ℝ) * log 2 +
      ∑ k ∈ S, (m k : ℝ) * log (2 * sin (k * Real.pi / q)) = 0 := by
    rw [hfold m hm_even]; dsimp only [H]; rw [← coprime_half_Icc_eq_Ico hq]; linarith
  have : NeZero q := ⟨by omega⟩
  let D : ℕ := (2 * c₀).den * ∏ x : ZMod q, (m x).den
  have hD_pos : 0 < D := mul_pos (2 * c₀).den_pos (Finset.prod_pos fun x _ ↦ (m x).den_pos)
  let a₀ : ℤ := ((D : ℚ) * (2 * c₀)).num
  have ha₀ : (a₀ : ℚ) = (D : ℚ) * (2 * c₀) := rat_mul_eq_int_of_den_dvd (dvd_mul_right _ _)
  let e : ZMod q → ℤ := fun x ↦ ((D : ℚ) * m x).num
  have he : ∀ x : ZMod q, (e x : ℚ) = (D : ℚ) * m x := fun x ↦
    rat_mul_eq_int_of_den_dvd
      (dvd_trans (Finset.dvd_prod_of_mem (fun y : ZMod q ↦ (m y).den) (Finset.mem_univ x))
        (dvd_mul_left _ _))
  let a₀p := a₀.toNat
  let a₀m := (-a₀).toNat
  let ep : ZMod q → ℕ := fun x ↦ (e x).toNat
  let em : ZMod q → ℕ := fun x ↦ (-e x).toNat
  have haR : (D : ℝ) * (2 * c₀ : ℝ) = (a₀p : ℝ) - (a₀m : ℝ) := by
    have h1 : (a₀ : ℝ) = (D : ℝ) * (2 * c₀) := by exact_mod_cast ha₀
    have h2 : (a₀ : ℝ) = (a₀p : ℝ) - (a₀m : ℝ) := by exact_mod_cast (by omega : a₀ = a₀p - a₀m)
    linarith
  have heR : ∀ x : ZMod q, (D : ℝ) * (m x : ℝ) = (ep x : ℝ) - (em x : ℝ) := fun x ↦ by
    have h1 : (e x : ℝ) = (D : ℝ) * m x := by exact_mod_cast he x
    have h2 : (e x : ℝ) = (ep x : ℝ) - (em x : ℝ) := by
      exact_mod_cast (by dsimp only [ep, em]; omega : e x = ep x - em x)
    linarith
  have hlog_split : (a₀p : ℝ) * log 2 +
        ∑ k ∈ S, (ep k : ℝ) * log (2 * sin (k * Real.pi / q)) =
      (a₀m : ℝ) * log 2 +
        ∑ k ∈ S, (em k : ℝ) * log (2 * sin (k * Real.pi / q)) := by
    have hmul0 := congr_arg ((D : ℝ) * ·) hsum_S
    rw [mul_zero, mul_add, ← mul_assoc, haR, Finset.mul_sum] at hmul0
    simp_rw [← mul_assoc, heR, sub_mul, Finset.sum_sub_distrib] at hmul0
    linarith
  have hprod_real : (2 : ℝ) ^ a₀p * ∏ k ∈ S, (2 * sin (k * Real.pi / q)) ^ ep k =
      (2 : ℝ) ^ a₀m * ∏ k ∈ S, (2 * sin (k * Real.pi / q)) ^ em k := by
    refine log_injOn_pos
      (mul_pos (by positivity) (Finset.prod_pos fun k hk ↦
        pow_pos (two_mul_sin_mul_pi_div_pos (hS_mem k hk).1 (hS_mem k hk).2) _))
      (mul_pos (by positivity) (Finset.prod_pos fun k hk ↦
        pow_pos (two_mul_sin_mul_pi_div_pos (hS_mem k hk).1 (hS_mem k hk).2) _)) ?_
    rw [log_two_pow_mul_prod_sin_pow hS_mem, log_two_pow_mul_prod_sin_pow hS_mem]
    exact hlog_split
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q (by omega)
  let mkPoly : ℕ → (ZMod q → ℕ) → ℚ[X] := fun a_exp e_exp ↦
    C ((2 : ℚ) ^ (2 * a_exp)) *
      ∏ k ∈ S, (((1 : ℚ[X]) - X ^ k) * ((1 : ℚ[X]) - X ^ (q - k))) ^ e_exp k
  have haeval_sub : aeval ζ (mkPoly a₀p ep - mkPoly a₀m em) = 0 := by
    have eval_side : ∀ a_exp e_exp, aeval ζ (mkPoly a_exp e_exp) =
        (((2 : ℝ) ^ a_exp * ∏ k ∈ S, (2 * sin (k * Real.pi / q)) ^ e_exp k : ℝ) : ℂ) ^ 2 := by
      intro a_exp e_exp
      dsimp only [mkPoly]
      rw [map_mul, aeval_C, map_prod,
        show algebraMap ℚ ℂ ((2 : ℚ) ^ (2 * a_exp)) = ((2 : ℂ) ^ a_exp) ^ 2 by
          rw [← pow_mul, mul_comm a_exp 2]; norm_num]
      have hterm : ∏ k ∈ S, aeval ζ ((((1 : ℚ[X]) - X ^ k) * ((1 : ℚ[X]) - X ^ (q - k))) ^
            e_exp k) = (∏ k ∈ S, (2 * sin (k * Real.pi / q) : ℂ) ^ e_exp k) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [map_pow, map_mul, map_sub, map_sub, map_one, map_pow, map_pow, aeval_X,
          (two_mul_sin_sq_eq_one_sub_zeta_mul (by omega) (hS_mem k hk).2.le).symm,
          ← pow_mul, ← pow_mul, mul_comm 2 (e_exp k)]
      rw [hterm, ← mul_pow]; push_cast; rfl
    rw [map_sub, eval_side a₀p ep, eval_side a₀m em, hprod_real, sub_self]
  let u : ℕ := ((b⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have hu_cop : u.Coprime q := ZMod.val_coe_unit_coprime b⁻¹
  have hζu : IsPrimitiveRoot (ζ ^ u) q := hζ.pow_of_coprime u hu_cop
  have hLR_u : aeval (ζ ^ u) (mkPoly a₀p ep) = aeval (ζ ^ u) (mkPoly a₀m em) := by
    simpa [map_sub, sub_eq_zero] using aeval_pow_eq_zero_of_aeval_exp (by omega) hu_cop haeval_sub
  have hnorm_u : ∀ a_exp e_exp, ‖aeval (ζ ^ u) (mkPoly a_exp e_exp)‖ =
      (2 : ℝ) ^ (2 * a_exp) *
        ∏ k' ∈ S, (2 * sin (k' * Real.pi / q)) ^ (2 * e_exp ((b : ZMod q) * k')) := by
    intro a_exp e_exp
    dsimp only [mkPoly]
    rw [map_mul, aeval_C, map_prod, norm_mul, norm_prod, norm_algebraMap_rat_two_pow]
    congr 1
    have hterm : ∀ k ∈ S,
        ‖aeval (ζ ^ u) ((((1 : ℚ[X]) - X ^ k) * ((1 : ℚ[X]) - X ^ (q - k))) ^ e_exp k)‖ =
          (2 * sin (((u * k) % q : ℕ) * Real.pi / q)) ^
            (2 * e_exp ((b : ZMod q) * (((u * k) % q : ℕ) : ZMod q))) := by
      intro k hk
      have huk_mem := zmod_mul_mem_coprime_Ioo (by omega) hu_cop hk
      simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hk huk_mem
      have hz_eq : (b : ZMod q) * (((u * k) % q : ℕ) : ZMod q) = (k : ZMod q) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, show (u : ZMod q) = (b⁻¹ : (ZMod q)ˣ) from
          ZMod.natCast_zmod_val _]
        change (b : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) * (k : ZMod q)) = (k : ZMod q)
        rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [hz_eq, map_pow, map_mul, map_sub, map_sub, map_one, map_pow, map_pow, aeval_X, norm_pow,
        norm_one_sub_pow_mul_sub_self hζu.pow_eq_one (hζu.norm'_eq_one (by omega)) hk.1.2.le,
        ← pow_mul, ← pow_mul, zeta_pow_eq_exp_mod (by omega),
        Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) huk_mem.1.1 huk_mem.1.2]
    rw [Finset.prod_congr rfl hterm, ← (Finset.prod_image
      (f := fun k' : ℕ ↦ (2 * sin (k' * Real.pi / q)) ^ (2 * e_exp ((b : ZMod q) * k')))
      (fun x hx y hy heq ↦ zmod_val_mul_coprime_injOn hu_cop hx hy heq)),
      coprime_Ioo_image_mul_mod (by omega) hu_cop]
  have hlog_shifted : 2 * (a₀p : ℝ) * log 2 +
        ∑ k' ∈ S, 2 * (ep ((b : ZMod q) * k') : ℝ) * log (2 * sin (k' * Real.pi / q)) =
      2 * (a₀m : ℝ) * log 2 +
        ∑ k' ∈ S, 2 * (em ((b : ZMod q) * k') : ℝ) * log (2 * sin (k' * Real.pi / q)) := by
    have hl := congr_arg (fun z : ℂ ↦ log ‖z‖) hLR_u
    rw [hnorm_u a₀p ep, hnorm_u a₀m em,
      log_two_pow_mul_prod_sin_pow hS_mem (2 * a₀p) (fun x ↦ 2 * ep ((b : ZMod q) * x)),
      log_two_pow_mul_prod_sin_pow hS_mem (2 * a₀m) (fun x ↦ 2 * em ((b : ZMod q) * x))] at hl
    simpa [Nat.cast_mul] using hl
  have hsum_shifted_S : (2 * c₀ : ℝ) * log 2 +
      ∑ k' ∈ S, (m ((b : ZMod q) * k') : ℝ) * log (2 * sin (k' * Real.pi / q)) = 0 := by
    have hmul0 : (2 * (D : ℝ)) * ((2 * c₀ : ℝ) * log 2 +
        ∑ k' ∈ S, (m ((b : ZMod q) * k') : ℝ) * log (2 * sin (k' * Real.pi / q))) = 0 := by
      rw [mul_add, ← mul_assoc, mul_assoc (2 : ℝ) (D : ℝ), haR, mul_sub (2 : ℝ), sub_mul,
        Finset.mul_sum]
      simp_rw [← mul_assoc, mul_assoc (2 : ℝ) (D : ℝ), heR, mul_sub (2 : ℝ), sub_mul]
      rw [Finset.sum_sub_distrib]; linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  rw [hfold (fun x ↦ m ((b : ZMod q) * x)) fun x ↦ by rw [mul_neg, hm_even]] at hsum_shifted_S
  dsimp only [H] at hsum_shifted_S
  rw [← coprime_half_Icc_eq_Ico hq] at hsum_shifted_S
  linarith

end Real
