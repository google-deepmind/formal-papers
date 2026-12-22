module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Cohen–Ramanujan Sums, Cohen–Kluyver Expansion, Bounds, and Orthogonality

This module develops Eckford Cohen's order-$s$ generalization $c_r^s(n)$ of Ramanujan's
trigonometric sum alongside its integer divisor-sum counterpart:

1. **Definitions**: `PaperLib.Complex.cohenRamanujanSum`
   ($c_r^s(n) = \sum_{1 \le h \le r^s,\, (h, r^s)_s = 1} e(nh / r^s)$) and
   `PaperLib.Int.cohenRamanujanSum`
   ($c_r^{s,\mathbb{Z}}(n) = \sum_{d \mid r,\, d^s \mid n} \mu(r/d)\,d^s$),
   vanishing at $s = 0$ or $r = 0$, with $r = 1$ base cases.
2. **Cohen–Kluyver expansion and evaluations**: divisor-sum orthogonality, the Cohen–Kluyver
   identity `PaperLib.Complex.cohenRamanujanSum_eq_int`, reality, evenness, $r^s$-periodicity,
   $n = 0$ evaluation ($\Phi_s(r^s) = J_s(r)$), $s = 1$ reduction to `ZMod.intRamanujanSum` and
   `ZMod.ramanujanSum`, coprime multiplicativity, prime-power formulas, and $s$-power-free
   invariance.
3. **Bounds and orthogonality**: totient, modulus, divisor-weighted, and nonzero-argument bounds,
   full-period orthogonality (`PaperLib.Complex.sum_Icc_cohenRamanujanSum_mul`,
   `PaperLib.Int.sum_Icc_cohenRamanujanSum_mul`), and sharpness and $s = r = 2$ witnesses.

## Main declarations

- `PaperLib.Complex.cohenRamanujanSum`, `PaperLib.Int.cohenRamanujanSum`,
  `PaperLib.Complex.sum_divisors_cohenRamanujanSum`,
  `PaperLib.Int.sum_divisors_cohenRamanujanSum`, `PaperLib.Complex.cohenRamanujanSum_eq_int`,
  `PaperLib.Complex.cohenRamanujanSum_im`, `PaperLib.Complex.conj_cohenRamanujanSum`,
  `PaperLib.Int.cohenRamanujanSum_neg_right`, `PaperLib.Complex.cohenRamanujanSum_neg_right`,
  `PaperLib.Int.cohenRamanujanSum_add_mul_right`,
  `PaperLib.Complex.cohenRamanujanSum_add_mul_right`,
  `PaperLib.Int.cohenRamanujanSum_zero_right_arg`, `PaperLib.Complex.cohenRamanujanSum_zero_arg`,
  `PaperLib.Int.cohenRamanujanSum_one_order`, `PaperLib.Complex.cohenRamanujanSum_one_order`,
  `PaperLib.Int.cohenRamanujanSum_mul_of_coprime`,
  `PaperLib.Complex.cohenRamanujanSum_mul_of_coprime`,
  `PaperLib.Int.cohenRamanujanSum_prime`, `PaperLib.Complex.cohenRamanujanSum_prime`,
  `PaperLib.Int.cohenRamanujanSum_prime_pow`, `PaperLib.Complex.cohenRamanujanSum_prime_pow`,
  `PaperLib.Int.cohenRamanujanSum_mul_isPowerFree`,
  `PaperLib.Complex.cohenRamanujanSum_mul_isPowerFree`,
  `PaperLib.Complex.norm_cohenRamanujanSum_le_kleeTotient`,
  `PaperLib.Int.abs_cohenRamanujanSum_le_kleeTotient`,
  `PaperLib.Complex.norm_cohenRamanujanSum_le_pow_mul_powDivisorCount`,
  `PaperLib.Int.abs_cohenRamanujanSum_le_natAbs_mul_sigma_zero`,
  `PaperLib.Complex.norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero`,
  `PaperLib.Complex.sum_Icc_cohenRamanujanSum_mul`,
  `PaperLib.Complex.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul`,
  `PaperLib.Int.sum_Icc_cohenRamanujanSum_mul`.

## References

- E. Cohen, *An extension of Ramanujan's sum*, Duke Math. J. **16** (1949), 85–90,
  `doi:10.1215/s0012-7094-49-01607-5`.
- E. Cohen, *Some totient functions*, Duke Math. J. **23** (1956), 515–522,
  `doi:10.1215/s0012-7094-56-02348-1`.
- E. Cohen, *An extension of Ramanujan's sum. III. Connections with totient functions*,
  Duke Math. J. **23** (1956), 623–630, `doi:10.1215/s0012-7094-56-02362-6`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
* Arya Chandran, K Vishnu Namboothiri, *Some asymptotic formulae involving Cohen-Ramanujan
  expansions*, arXiv:2303.09363 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped ArithmeticFunction.Moebius

/-! ### Definitions -/

namespace Complex

/-- The Cohen–Ramanujan trigonometric sum of order $s$, modulus $r$, and integer argument $n$:
returns $0$ when $s = 0$ or $r = 0$, and otherwise
$\sum_{1 \le h \le r^s,\, (h, r^s)_s = 1} e(nh / r^s)$. -/
@[expose]
noncomputable def cohenRamanujanSum (s r : ℕ) (n : ℤ) : ℂ :=
  if s = 0 ∨ r = 0 then 0
  else ∑ h ∈ (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1),
    CircleMethod.stdExp ((n : ℝ) * (h : ℝ) / ((r ^ s : ℕ) : ℝ))

/-- Definitional expansion of `Complex.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_def (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n =
      if s = 0 ∨ r = 0 then 0
      else ∑ h ∈ (Finset.Icc 1 (r ^ s)).filter (Nat.genGcd s · (r ^ s) = 1),
        CircleMethod.stdExp ((n : ℝ) * (h : ℝ) / ((r ^ s : ℕ) : ℝ)) :=
  rfl

/-- At order $s = 0$, `Complex.cohenRamanujanSum` vanishes identically. -/
@[simp]
theorem cohenRamanujanSum_zero_left (r : ℕ) (n : ℤ) : cohenRamanujanSum 0 r n = 0 := by
  rw [cohenRamanujanSum_def, ite_eq_left (Or.inl rfl)]

/-- At modulus $r = 0$, `Complex.cohenRamanujanSum` vanishes identically. -/
@[simp]
theorem cohenRamanujanSum_zero_right (s : ℕ) (n : ℤ) : cohenRamanujanSum s 0 n = 0 := by
  rw [cohenRamanujanSum_def, ite_eq_left (Or.inr rfl)]

/-- At modulus $r = 1$ and order $1 \le s$, `Complex.cohenRamanujanSum` equals $1$. -/
@[simp]
theorem cohenRamanujanSum_one_middle {s : ℕ} (hs : 1 ≤ s) (n : ℤ) :
    cohenRamanujanSum s 1 n = 1 := by
  rw [cohenRamanujanSum_def, ite_eq_right (by omega)]
  have hfilt : (Finset.Icc 1 (1 ^ s)).filter (Nat.genGcd s · (1 ^ s) = 1) = {1} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, one_pow]
    refine ⟨fun ⟨_hh, _⟩ ↦ by omega, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, Nat.genGcd_one_right hs 1⟩
  rw [hfilt, Finset.sum_singleton]
  simp

end Complex

namespace Int

/-- The integer divisor-sum Cohen–Ramanujan sum of order $s$, modulus $r$, and argument $n$:
returns $0$ when $s = 0$ or $r = 0$, and otherwise
$\sum_{d \mid r,\, d^s \mid n} \mu(r / d)\,d^s$. -/
@[expose]
def cohenRamanujanSum (s r : ℕ) (n : ℤ) : ℤ :=
  if s = 0 ∨ r = 0 then 0
  else ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n), μ (r / d) * ((d ^ s : ℕ) : ℤ)

/-- Definitional expansion of `Int.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_def (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n =
      if s = 0 ∨ r = 0 then 0
      else ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n),
        μ (r / d) * ((d ^ s : ℕ) : ℤ) :=
  rfl

/-- At order $s = 0$, `Int.cohenRamanujanSum` vanishes identically. -/
@[simp]
theorem cohenRamanujanSum_zero_left (r : ℕ) (n : ℤ) : cohenRamanujanSum 0 r n = 0 := by
  rw [cohenRamanujanSum_def, ite_eq_left (Or.inl rfl)]

/-- At modulus $r = 0$, `Int.cohenRamanujanSum` vanishes identically. -/
@[simp]
theorem cohenRamanujanSum_zero_right (s : ℕ) (n : ℤ) : cohenRamanujanSum s 0 n = 0 := by
  rw [cohenRamanujanSum_def, ite_eq_left (Or.inr rfl)]

/-- At modulus $r = 1$ and order $1 \le s$, `Int.cohenRamanujanSum` equals $1$. -/
@[simp]
theorem cohenRamanujanSum_one_middle {s : ℕ} (hs : 1 ≤ s) (n : ℤ) :
    cohenRamanujanSum s 1 n = 1 := by
  rw [cohenRamanujanSum_def, ite_eq_right (by omega)]
  have hfilt : (1 : ℕ).divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
    refine ⟨fun ⟨hd, _⟩ ↦ hd, ?_⟩
    rintro rfl
    exact ⟨rfl, by simp⟩
  rw [hfilt, Finset.sum_singleton]
  simp

end Int

/-! ### Private Exponential-Sum and Arithmetic Helpers -/

private lemma sum_Icc_stdExp_mul_eq {N : ℕ} {α : ℝ}
    (hper : CircleMethod.stdExp ((N : ℝ) * α) = 1) :
    ∑ m ∈ Finset.Icc 1 N, CircleMethod.stdExp ((m : ℝ) * α) =
      if CircleMethod.stdExp α = 1 then (N : ℂ) else 0 := by
  set ω : ℂ := CircleMethod.stdExp α
  have hpow : ∀ m : ℕ, CircleMethod.stdExp ((m : ℝ) * α) = ω ^ m :=
    fun m ↦ CircleMethod.stdExp_nat_mul m α
  have hωN : ω ^ N = 1 := by rw [← hpow N]; exact hper
  have hreindex : ∑ m ∈ Finset.Icc 1 N, ω ^ m = ω * ∑ k ∈ Finset.range N, ω ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
        by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [← pow_succ', Nat.sub_add_cancel hm.1])
  simp_rw [hpow]
  rw [hreindex]
  by_cases hω : ω = 1
  · rw [ite_eq_left hω, hω, one_mul]; simp
  · rw [ite_eq_right hω]
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω), mul_zero]

private lemma sum_Icc_stdExp_eq {N : ℕ} (hN : 1 ≤ N) (n : ℤ) :
    ∑ h ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hcongr : ∑ h ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * (h : ℝ) / (N : ℝ)) =
      ∑ h ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((n : ℝ) / (N : ℝ))) :=
    Finset.sum_congr rfl fun h _ ↦ by congr 1; ring
  have hper : CircleMethod.stdExp ((N : ℝ) * ((n : ℝ) / (N : ℝ))) = 1 := by
    rw [mul_div_cancel₀ _ hN0]; exact CircleMethod.stdExp_intCast n
  have hiff : CircleMethod.stdExp ((n : ℝ) / (N : ℝ)) = 1 ↔ (N : ℤ) ∣ n := by
    rw [CircleMethod.stdExp_div_eq_stdAddChar (q := N) n, ← AddChar.map_zero_eq_one
      (ZMod.stdAddChar (N := N)), ZMod.injective_stdAddChar.eq_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hcongr, sum_Icc_stdExp_mul_eq hper]
  by_cases hdvd : (N : ℤ) ∣ n
  · rw [ite_eq_left (hiff.mpr hdvd), ite_eq_left hdvd]
  · rw [ite_eq_right (mt hiff.mp hdvd), ite_eq_right hdvd]

private lemma abs_moebius_le_one (m : ℕ) : |μ m| ≤ 1 := by
  have hsq : μ m ^ 2 ≤ 1 := by
    rw [ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-! ### Cohen–Kluyver Divisor Expansion and Integrality -/

namespace Complex

/-- **Cohen–Kluyver divisor-sum indicator identity**: for $1 \le s$, $1 \le r$, and
$n \in \mathbb{Z}$, summing $c_d^s(n)$ over positive divisors $d \mid r$ yields $r^s$ if
$r^s \mid n$ and $0$ otherwise. -/
theorem sum_divisors_cohenRamanujanSum {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (n : ℤ) :
    ∑ d ∈ r.divisors, cohenRamanujanSum s d n =
      if ((r ^ s : ℕ) : ℤ) ∣ n then ((r ^ s : ℕ) : ℂ) else 0 := by
  have hr0 : r ≠ 0 := by omega
  have hrs0 : r ^ s ≠ 0 := pow_ne_zero s hr0
  have hrs1 : 1 ≤ r ^ s := Nat.one_le_pow s r hr
  rw [← sum_Icc_stdExp_eq hrs1 n, ← Nat.sum_div_divisors r (fun d ↦ cohenRamanujanSum s d n)]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 (r ^ s)) (t := r.divisors.image (· ^ s))
    (g := fun h ↦ Nat.genGcd s h (r ^ s))
    (f := fun h ↦ CircleMethod.stdExp ((n : ℝ) * (h : ℝ) / ((r ^ s : ℕ) : ℝ)))
    fun h _ ↦ by
      obtain ⟨l, _, heq⟩ := Nat.exists_pow_eq_genGcd hs (Or.inr hrs0)
      have hldvd : l ∣ r := (Nat.pow_dvd_pow_iff (by omega)).mp (heq ▸ Nat.genGcd_dvd_right hs)
      exact Finset.mem_image.mpr ⟨l, Nat.mem_divisors.mpr ⟨hldvd, hr0⟩, heq.symm⟩
  rw [← hpart, Finset.sum_image (fun x _ y _ hxy ↦ Nat.pow_left_injective (by omega) hxy)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_dvd : l ∣ r := Nat.dvd_of_mem_divisors hl
  have hl_pos : 0 < l := Nat.pos_of_mem_divisors hl
  have hls_pos : 0 < l ^ s := pow_pos hl_pos s
  have hrd_pos : 0 < r / l := Nat.div_pos (Nat.le_of_dvd hr hl_dvd) hl_pos
  have hrds_pos : 0 < (r / l) ^ s := pow_pos hrd_pos s
  have hmul_eq : l ^ s * (r / l) ^ s = r ^ s := by rw [← mul_pow, Nat.mul_div_cancel' hl_dvd]
  rw [cohenRamanujanSum_def, ite_eq_right (by omega)]
  refine Finset.sum_bij (fun a _ ↦ l ^ s * a) ?_ (fun _ _ _ _ h ↦ Nat.mul_left_cancel hls_pos h)
    ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hls_pos.ne' (by omega)),
      hmul_eq ▸ Nat.mul_le_mul_left _ ha.1.2⟩,
      by rw [← hmul_eq, Nat.genGcd_mul_pow_left hs hl_pos (Or.inr hrds_pos.ne'), ha.2, mul_one]⟩
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_Icc] at hh
    obtain ⟨a, rfl⟩ := hh.2 ▸ Nat.genGcd_dvd_left hs
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hh
    have ha_le : a ≤ (r / l) ^ s := Nat.le_of_mul_le_mul_left (hmul_eq ▸ hh.1.2) hls_pos
    have hmul := hh.2
    rw [← hmul_eq, Nat.genGcd_mul_pow_left hs hl_pos (Or.inr hrds_pos.ne')] at hmul
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩,
      Nat.eq_of_mul_eq_mul_left hls_pos (hmul.trans (mul_one _).symm)⟩, rfl⟩
  · intro a _
    have hls_real : ((l ^ s : ℕ) : ℝ) ≠ 0 := by positivity
    congr 1; rw [← hmul_eq, Nat.cast_mul, Nat.cast_mul]; field_simp

/-- **Cohen–Kluyver expansion and integrality**: for all $s, r \in \mathbb{N}$ and
$n \in \mathbb{Z}$, `Complex.cohenRamanujanSum s r n` equals `Int.cohenRamanujanSum s r n`. -/
theorem cohenRamanujanSum_eq_int (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n = (Int.cohenRamanujanSum s r n : ℂ) := by
  by_cases h0 : s = 0 ∨ r = 0
  · rcases h0 with rfl | rfl <;> simp
  · have hs : 1 ≤ s := by omega
    have hr : 1 ≤ r := by omega
    let g : ℕ → ℂ := fun d ↦ if ((d ^ s : ℕ) : ℤ) ∣ n then ((d ^ s : ℕ) : ℂ) else 0
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
      (fun k hk ↦ sum_divisors_cohenRamanujanSum hs hk n)) r hr
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * g y)] at hinv
    rw [← hinv, Int.cohenRamanujanSum_def, ite_eq_right h0, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases _hd : ((d ^ s : ℕ) : ℤ) ∣ n <;> simp [g]

/-- Complex conjugation fixes `Complex.cohenRamanujanSum`. -/
theorem conj_cohenRamanujanSum (s r : ℕ) (n : ℤ) :
    starRingEnd ℂ (cohenRamanujanSum s r n) = cohenRamanujanSum s r n := by
  rw [cohenRamanujanSum_eq_int, map_intCast]

/-- Every Cohen–Ramanujan sum has vanishing imaginary part. -/
@[simp]
theorem cohenRamanujanSum_im (s r : ℕ) (n : ℤ) : (cohenRamanujanSum s r n).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_cohenRamanujanSum s r n)

/-- `Complex.cohenRamanujanSum` equals the coercion of its real part to $\mathbb{C}$. -/
theorem ofReal_cohenRamanujanSum_re (s r : ℕ) (n : ℤ) :
    ((cohenRamanujanSum s r n).re : ℂ) = cohenRamanujanSum s r n :=
  Complex.conj_eq_iff_re.mp (conj_cohenRamanujanSum s r n)

end Complex

namespace Int

/-- **Integer Cohen–Kluyver divisor-sum indicator identity**: for $1 \le s$, $1 \le r$, and
$n \in \mathbb{Z}$, $\sum_{d \mid r} c_d^{s,\mathbb{Z}}(n) = r^s\,\mathbf{1}_{r^s \mid n}$. -/
theorem sum_divisors_cohenRamanujanSum {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (n : ℤ) :
    ∑ d ∈ r.divisors, cohenRamanujanSum s d n =
      if ((r ^ s : ℕ) : ℤ) ∣ n then ((r ^ s : ℕ) : ℤ) else 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum]
  have hcongr : ∑ d ∈ r.divisors, (cohenRamanujanSum s d n : ℂ) =
      ∑ d ∈ r.divisors, Complex.cohenRamanujanSum s d n :=
    Finset.sum_congr rfl fun d _ ↦ (Complex.cohenRamanujanSum_eq_int s d n).symm
  rw [hcongr, Complex.sum_divisors_cohenRamanujanSum hs hr n]
  split_ifs <;> simp

/-! ### Symmetries, Special Values, Multiplicativity, and Power-Free Invariance -/

/-- Evenness of `Int.cohenRamanujanSum` in its integer argument: $c_r^{s,\mathbb{Z}}(-n) =
c_r^{s,\mathbb{Z}}(n)$. -/
@[simp]
theorem cohenRamanujanSum_neg_right (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r (-n) = cohenRamanujanSum s r n := by
  by_cases h0 : s = 0 ∨ r = 0
  · rw [cohenRamanujanSum_def, ite_eq_left h0, cohenRamanujanSum_def, ite_eq_left h0]
  · rw [cohenRamanujanSum_def, ite_eq_right h0, cohenRamanujanSum_def, ite_eq_right h0]
    simp_rw [dvd_neg]

/-- $r^s$-periodicity of `Int.cohenRamanujanSum`:
$c_r^{s,\mathbb{Z}}(n + m r^s) = c_r^{s,\mathbb{Z}}(n)$. -/
theorem cohenRamanujanSum_add_mul_right (s r : ℕ) (n m : ℤ) :
    cohenRamanujanSum s r (n + m * ((r ^ s : ℕ) : ℤ)) = cohenRamanujanSum s r n := by
  by_cases h0 : s = 0 ∨ r = 0
  · rw [cohenRamanujanSum_def, ite_eq_left h0, cohenRamanujanSum_def, ite_eq_left h0]
  · rw [cohenRamanujanSum_def, ite_eq_right h0, cohenRamanujanSum_def, ite_eq_right h0]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine and_congr_right fun hd ↦ ?_
    have hpow : ((d ^ s : ℕ) : ℤ) ∣ ((r ^ s : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow_of_dvd hd.1 s)
    exact dvd_add_left (dvd_mul_of_dvd_right hpow m)

/-- Evaluation at $n = 0$: `Int.cohenRamanujanSum s r 0` equals Klee's totient $\Phi_s(r^s)$. -/
theorem cohenRamanujanSum_zero_right_arg (s r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.kleeTotient s (r ^ s) : ℤ) := by
  by_cases h0 : s = 0 ∨ r = 0
  · rcases h0 with rfl | rfl
    · simp [ArithmeticFunction.kleeTotient_zero_left]
    · rcases eq_or_ne s 0 with rfl | hs0
      · simp [ArithmeticFunction.kleeTotient_zero_left]
      · simp [Nat.zero_pow (Nat.pos_of_ne_zero hs0)]
  · have hs : 1 ≤ s := by omega
    have hr : 1 ≤ r := by omega
    rw [cohenRamanujanSum_def, ite_eq_right h0]
    have hfilt : r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ 0) = r.divisors := by ext; simp
    have hswap : ∑ d ∈ r.divisors, μ (r / d) * ((d ^ s : ℕ) : ℤ) =
        ∑ d ∈ r.divisors, μ (r / d) * (((r / (r / d)) ^ s : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
    rw [hfilt, hswap, Nat.sum_div_divisors r (fun d ↦ μ d * (((r / d) ^ s : ℕ) : ℤ)),
      ArithmeticFunction.kleeTotient_eq_sum_moebius_int hs (Nat.one_le_pow s r hr)]
    have hpowfilt : (r ^ s).divisors.filter (fun d ↦ d ^ s ∣ r ^ s) = r.divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨_, hd⟩ ↦ ⟨(Nat.pow_dvd_pow_iff (by omega)).mp hd, by omega⟩, fun ⟨hd, _⟩ ↦ ?_⟩
      have hd_pow : d ^ s ∣ r ^ s := pow_dvd_pow_of_dvd hd s
      exact ⟨⟨(dvd_pow_self d (by omega)).trans hd_pow, pow_ne_zero s (by omega)⟩, hd_pow⟩
    rw [hpowfilt]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pow_pos : 0 < d ^ s := pow_pos (Nat.pos_of_mem_divisors hd) s
    rw [show r ^ s / d ^ s = (r / d) ^ s by
      conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), mul_pow]
      exact Nat.mul_div_cancel_left _ hd_pow_pos]

/-- Evaluation at $n = 0$ for $1 \le s$ in terms of Jordan's totient $J_s(r)$. -/
theorem cohenRamanujanSum_zero_right_arg_eq_jordanTotient {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.jordanTotient s r : ℤ) := by
  rw [cohenRamanujanSum_zero_right_arg, ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs]

/-- At order $s = 1$, `Int.cohenRamanujanSum 1 r n` recovers `ZMod.intRamanujanSum r n`. -/
theorem cohenRamanujanSum_one_order (r : ℕ) (n : ℤ) :
    cohenRamanujanSum 1 r n = ZMod.intRamanujanSum r n := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [cohenRamanujanSum_def, ite_eq_right (by omega), ZMod.intRamanujanSum_def]
    have hfilt : r.divisors.filter (fun d ↦ ((d ^ 1 : ℕ) : ℤ) ∣ n) = (Int.gcd n r).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, pow_one, Int.gcd_def, Int.natAbs_natCast,
        Nat.dvd_gcd_iff, Int.ofNat_dvd_left, hr0, Nat.gcd_ne_zero_right hr0, ne_eq,
        not_false_eq_true, and_true]
      tauto
    rw [hfilt]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_one, mul_comm]

private def powDvdIdArithFun (s : ℕ) (n : ℤ) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else if ((d ^ s : ℕ) : ℤ) ∣ n then ((d ^ s : ℕ) : ℤ) else 0
  map_zero' := rfl

private lemma isMultiplicative_powDvdIdArithFun (s : ℕ) (n : ℤ) :
    (powDvdIdArithFun s n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [powDvdIdArithFun], fun {a b} ha hb hab ↦ ?_⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  have hdvd : (((a * b) ^ s : ℕ) : ℤ) ∣ n ↔
      ((a ^ s : ℕ) : ℤ) ∣ n ∧ ((b ^ s : ℕ) : ℤ) ∣ n := by
    simp only [Int.ofNat_dvd_left, mul_pow]
    exact ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun ⟨ha', hb'⟩ ↦ (hab.pow s s).mul_dvd_of_dvd_of_dvd ha' hb'⟩
  dsimp only [powDvdIdArithFun, ArithmeticFunction.coe_mk]
  rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab0]
  by_cases han : ((a ^ s : ℕ) : ℤ) ∣ n <;> by_cases hbn : ((b ^ s : ℕ) : ℤ) ∣ n
  · rw [ite_eq_left (hdvd.mpr ⟨han, hbn⟩), ite_eq_left han, ite_eq_left hbn, mul_pow, Nat.cast_mul]
  · rw [ite_eq_right (fun h ↦ hbn (hdvd.mp h).2), ite_eq_right hbn, mul_zero]
  · rw [ite_eq_right (fun h ↦ han (hdvd.mp h).1), ite_eq_right han, zero_mul]
  · rw [ite_eq_right (fun h ↦ han (hdvd.mp h).1), ite_eq_right han, zero_mul]

private lemma cohenRamanujanSum_eq_arithFun {s : ℕ} (hs : 1 ≤ s) (r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r n = (powDvdIdArithFun s n * μ) r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [cohenRamanujanSum_def, ite_eq_right (by omega), ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y ↦ powDvdIdArithFun s n x * μ y),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    dsimp only [powDvdIdArithFun, ArithmeticFunction.coe_mk]
    rw [ite_eq_right hd0]
    by_cases hdn : ((d ^ s : ℕ) : ℤ) ∣ n
    · rw [ite_eq_left hdn, ite_eq_left hdn, mul_comm]
    · rw [ite_eq_right hdn, ite_eq_right hdn, zero_mul]

/-- **Coprime multiplicativity in the modulus $r$** for `Int.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_mul_of_coprime {s r₁ r₂ : ℕ} (hr : Nat.Coprime r₁ r₂) (n : ℤ) :
    cohenRamanujanSum s (r₁ * r₂) n =
      cohenRamanujanSum s r₁ n * cohenRamanujanSum s r₂ n := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    rw [cohenRamanujanSum_eq_arithFun hs, cohenRamanujanSum_eq_arithFun hs,
      cohenRamanujanSum_eq_arithFun hs]
    exact ((isMultiplicative_powDvdIdArithFun s n).mul
      ArithmeticFunction.isMultiplicative_moebius).map_mul_of_coprime hr

/-- **Prime-power modulus evaluation** of `Int.cohenRamanujanSum`: for prime $p$ and $k \ge 1$,
$c_{p^k}^{s,\mathbb{Z}}(n)$ equals $p^{(k-1)s}(p^s - 1)$ if $p^{ks} \mid n$, $-p^{(k-1)s}$ if
$p^{(k-1)s} \mid n$ and $p^{ks} \nmid n$, and $0$ otherwise. -/
theorem cohenRamanujanSum_prime_pow {s p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℤ) :
    cohenRamanujanSum s (p ^ k) n =
      if ((p ^ (k * s) : ℕ) : ℤ) ∣ n then
        ((p ^ ((k - 1) * s) : ℕ) : ℤ) * (((p ^ s : ℕ) : ℤ) - 1)
      else if ((p ^ ((k - 1) * s) : ℕ) : ℤ) ∣ n then
        -((p ^ ((k - 1) * s) : ℕ) : ℤ)
      else 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [cohenRamanujanSum_def, ite_eq_right (by simp [hs0, hp.ne_zero]), Finset.sum_filter,
      Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero]
    · have hdiv0 : p ^ (m + 1) / p ^ (m + 1) = 1 := Nat.div_self (pow_pos hp.pos _)
      have hdiv1 : p ^ (m + 1) / p ^ m = p := by
        rw [Nat.pow_div (by omega) hp.pos, Nat.add_sub_cancel_left, pow_one]
      have hstep : p ^ ((m + 1) * s) = p ^ (m * s) * p ^ s := by
        rw [← pow_add, add_mul, one_mul]
      have hdvd_step : ((p ^ (m * s) : ℕ) : ℤ) ∣ ((p ^ ((m + 1) * s) : ℕ) : ℤ) := by
        rw [hstep, Nat.cast_mul]; exact dvd_mul_right _ _
      simp only [zero_add, hdiv1, hdiv0, ArithmeticFunction.moebius_apply_prime hp,
        ArithmeticFunction.moebius_apply_one, one_mul, neg_one_mul, ← pow_mul, Nat.add_sub_cancel]
      by_cases h1 : ((p ^ ((m + 1) * s) : ℕ) : ℤ) ∣ n
      · rw [ite_eq_left (hdvd_step.trans h1), ite_eq_left h1, ite_eq_left h1, hstep, Nat.cast_mul]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
    · intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hdiv : p ^ (m + 1) / p ^ j = p ^ (m + 1 - j) := Nat.pow_div (by omega) hp.pos
      have hm0 : m + 1 - j ≠ 0 := by omega
      have hm1 : m + 1 - j ≠ 1 := by omega
      rw [hdiv, ArithmeticFunction.moebius_apply_prime_pow hp hm0, ite_eq_right hm1,
        zero_mul, ite_self]

/-- **Prime modulus evaluation** of `Int.cohenRamanujanSum`: for prime $p$, $c_p^{s,\mathbb{Z}}(n)$
equals $p^s - 1$ if $p^s \mid n$ and $-1$ otherwise. -/
theorem cohenRamanujanSum_prime {s p : ℕ} (hp : p.Prime) (n : ℤ) :
    cohenRamanujanSum s p n = if ((p ^ s : ℕ) : ℤ) ∣ n then ((p ^ s : ℕ) : ℤ) - 1 else -1 := by
  have h := cohenRamanujanSum_prime_pow (s := s) hp le_rfl n
  simp only [pow_one, one_mul, Nat.sub_self, zero_mul, pow_zero, Nat.cast_one, Int.one_dvd,
    ↓reduceIte] at h
  exact h

/-- At argument $n = 1$ and $1 \le s$, `Int.cohenRamanujanSum` evaluates to $\mu(r)$. -/
theorem cohenRamanujanSum_one_right_arg {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    cohenRamanujanSum s r 1 = μ r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [cohenRamanujanSum_def, ite_eq_right (by omega)]
    have hfilt : r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ 1) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      refine ⟨fun ⟨_, hd⟩ ↦ ?_, ?_⟩
      · have hd1 : d ^ s = 1 := Nat.dvd_one.mp (Int.ofNat_dvd_left.mp hd)
        exact (Nat.pow_eq_one.mp hd1).resolve_right (by omega)
      · rintro rfl; exact ⟨⟨one_dvd r, hr0⟩, by simp⟩
    rw [hfilt, Finset.sum_singleton, Nat.div_one, one_pow, Nat.cast_one, mul_one]

/-- Evaluation on $s$-th powers: for $1 \le s$ and $m \in \mathbb{N}$,
$c_r^{s,\mathbb{Z}}(m^s) = \sum_{d \mid r,\, d \mid m} \mu(r / d)\,d^s$. -/
theorem cohenRamanujanSum_pow_right {s : ℕ} (hs : 1 ≤ s) (r m : ℕ) :
    cohenRamanujanSum s r (m ^ s) =
      ∑ d ∈ r.divisors.filter (· ∣ m), μ (r / d) * ((d ^ s : ℕ) : ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [cohenRamanujanSum_def, ite_eq_right (by omega)]
    congr 1; ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine and_congr_right fun _ ↦ ?_
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast, Nat.pow_dvd_pow_iff (by omega)]

/-- **Invariance under $s$-power-free factors**: for $1 \le s$, $s$-power-free $k$, and $1 \le m$,
$c_r^{s,\mathbb{Z}}(m^s k) = c_r^{s,\mathbb{Z}}(m^s)$. -/
theorem cohenRamanujanSum_mul_isPowerFree {s r k m : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k)
    (hm : 1 ≤ m) :
    cohenRamanujanSum s r (m ^ s * k) = cohenRamanujanSum s r (m ^ s) := by
  by_cases h0 : s = 0 ∨ r = 0
  · rw [cohenRamanujanSum_def, ite_eq_left h0, cohenRamanujanSum_def, ite_eq_left h0]
  · rw [cohenRamanujanSum_def, ite_eq_right h0, cohenRamanujanSum_def, ite_eq_right h0]
    congr 1; ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine and_congr_right fun _ ↦ ?_
    rw [← Nat.cast_pow, ← Nat.cast_mul, Int.natCast_dvd_natCast, Int.natCast_dvd_natCast,
      Nat.isPowerFree_pow_dvd_iff hs hk hm, Nat.pow_dvd_pow_iff (by omega)]

/-- Integer-argument invariance under $s$-power-free factors: for $1 \le s$, $s$-power-free $k$,
and any $m \in \mathbb{Z}$, $c_r^{s,\mathbb{Z}}(m^s k) = c_r^{s,\mathbb{Z}}(m^s)$. -/
theorem cohenRamanujanSum_pow_mul_isPowerFree_int {s r k : ℕ} (hs : 1 ≤ s)
    (hk : Nat.IsPowerFree s k) (m : ℤ) :
    cohenRamanujanSum s r (m ^ s * k) = cohenRamanujanSum s r (m ^ s) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [zero_pow (by omega : s ≠ 0)]
  · by_cases h0 : s = 0 ∨ r = 0
    · rw [cohenRamanujanSum_def, ite_eq_left h0, cohenRamanujanSum_def, ite_eq_left h0]
    · rw [cohenRamanujanSum_def, ite_eq_right h0, cohenRamanujanSum_def, ite_eq_right h0]
      congr 1; ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine and_congr_right fun _ ↦ ?_
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natCast_dvd, Int.natAbs_pow,
        Nat.isPowerFree_pow_dvd_iff hs hk (Int.natAbs_pos.mpr hm0),
        Nat.pow_dvd_pow_iff (by omega)]

/-- On any $s$-power-free integer $k$, `Int.cohenRamanujanSum s r k` evaluates to $\mu(r)$. -/
theorem cohenRamanujanSum_isPowerFree {s r k : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k) :
    cohenRamanujanSum s r k = μ r := by
  have h := cohenRamanujanSum_mul_isPowerFree (r := r) hs hk le_rfl
  simp only [Nat.cast_one, one_pow, one_mul] at h
  exact h.trans (cohenRamanujanSum_one_right_arg hs r)

end Int

namespace Complex

/-- Evenness of `Complex.cohenRamanujanSum` in its integer argument: $c_r^s(-n) = c_r^s(n)$. -/
@[simp]
theorem cohenRamanujanSum_neg_right (s r : ℕ) (n : ℤ) :
    cohenRamanujanSum s r (-n) = cohenRamanujanSum s r n := by
  rw [cohenRamanujanSum_eq_int, cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_neg_right]

/-- $r^s$-periodicity of `Complex.cohenRamanujanSum`: $c_r^s(n + m r^s) = c_r^s(n)$. -/
theorem cohenRamanujanSum_add_mul_right (s r : ℕ) (n m : ℤ) :
    cohenRamanujanSum s r (n + m * ((r ^ s : ℕ) : ℤ)) = cohenRamanujanSum s r n := by
  rw [cohenRamanujanSum_eq_int, cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_add_mul_right]

/-- Evaluation at $n = 0$: `Complex.cohenRamanujanSum s r 0` equals $\Phi_s(r^s)$. -/
theorem cohenRamanujanSum_zero_arg (s r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_zero_right_arg, Int.cast_natCast]

/-- Evaluation at $n = 0$ for $1 \le s$ in terms of Jordan's totient $J_s(r)$. -/
theorem cohenRamanujanSum_zero_arg_eq_jordanTotient {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    cohenRamanujanSum s r 0 = (ArithmeticFunction.jordanTotient s r : ℂ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_zero_right_arg_eq_jordanTotient hs]

/-- At order $s = 1$, `Complex.cohenRamanujanSum 1 r n` equals `(ZMod.intRamanujanSum r n : ℂ)`. -/
theorem cohenRamanujanSum_one_order_int (r : ℕ) (n : ℤ) :
    cohenRamanujanSum 1 r n = (ZMod.intRamanujanSum r n : ℂ) := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_one_order]

/-- At $s = 1$ and positive $r$, `Complex.cohenRamanujanSum 1 r n` recovers `ZMod.ramanujanSum`. -/
theorem cohenRamanujanSum_one_order (r : ℕ) [NeZero r] (n : ℤ) :
    cohenRamanujanSum 1 r n = ZMod.ramanujanSum r (n : ZMod r) := by
  rw [cohenRamanujanSum_one_order_int, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-- **Coprime multiplicativity in the modulus $r$** for `Complex.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_mul_of_coprime {s r₁ r₂ : ℕ} (hr : Nat.Coprime r₁ r₂) (n : ℤ) :
    cohenRamanujanSum s (r₁ * r₂) n =
      cohenRamanujanSum s r₁ n * cohenRamanujanSum s r₂ n := by
  simp only [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_mul_of_coprime hr, Int.cast_mul]

/-- **Prime-power modulus evaluation** of `Complex.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_prime_pow {s p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℤ) :
    cohenRamanujanSum s (p ^ k) n =
      if ((p ^ (k * s) : ℕ) : ℤ) ∣ n then
        ((p ^ ((k - 1) * s) : ℕ) : ℂ) * (((p ^ s : ℕ) : ℂ) - 1)
      else if ((p ^ ((k - 1) * s) : ℕ) : ℤ) ∣ n then
        -((p ^ ((k - 1) * s) : ℕ) : ℂ)
      else 0 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_prime_pow hp hk n]
  split_ifs <;> push_cast <;> rfl

/-- **Prime modulus evaluation** of `Complex.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_prime {s p : ℕ} (hp : p.Prime) (n : ℤ) :
    cohenRamanujanSum s p n = if ((p ^ s : ℕ) : ℤ) ∣ n then ((p ^ s : ℕ) : ℂ) - 1 else -1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_prime hp n]
  split_ifs <;> push_cast <;> rfl

/-- **Invariance under $s$-power-free factors** for `Complex.cohenRamanujanSum`. -/
theorem cohenRamanujanSum_mul_isPowerFree {s r k m : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k)
    (hm : 1 ≤ m) :
    cohenRamanujanSum s r (m ^ s * k) = cohenRamanujanSum s r (m ^ s) := by
  rw [cohenRamanujanSum_eq_int, cohenRamanujanSum_eq_int,
    Int.cohenRamanujanSum_mul_isPowerFree hs hk hm]

/-- On any $s$-power-free integer $k$, `Complex.cohenRamanujanSum s r k` evaluates to $\mu(r)$. -/
theorem cohenRamanujanSum_isPowerFree {s r k : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k) :
    cohenRamanujanSum s r k = μ r := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_isPowerFree hs hk]

/-- When $r^s \mid n$, `Complex.cohenRamanujanSum s r n` attains $\Phi_s(r^s)$. -/
theorem cohenRamanujanSum_of_pow_dvd {s r : ℕ} {n : ℤ} (hdvd : ((r ^ s : ℕ) : ℤ) ∣ n) :
    cohenRamanujanSum s r n = (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) := by
  obtain ⟨m, rfl⟩ := hdvd
  simpa [mul_comm, cohenRamanujanSum_zero_arg] using cohenRamanujanSum_add_mul_right s r 0 m

/-! ### Triangle Bounds, Orthogonality, and Sharpness Witnesses -/

/-- **Klee-totient triangle bound**: $\lVert c_r^s(n) \rVert \le \Phi_s(r^s)$. -/
theorem norm_cohenRamanujanSum_le_kleeTotient (s r : ℕ) (n : ℤ) :
    ‖cohenRamanujanSum s r n‖ ≤ ArithmeticFunction.kleeTotient s (r ^ s) := by
  by_cases h0 : s = 0 ∨ r = 0
  · rw [cohenRamanujanSum_def, ite_eq_left h0, norm_zero]
    exact Nat.cast_nonneg _
  · rw [cohenRamanujanSum_def, ite_eq_right h0]
    refine (norm_sum_le _ _).trans_eq ?_
    simp_rw [CircleMethod.norm_stdExp]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ArithmeticFunction.kleeTotient_apply,
      ite_eq_right (by omega)]

/-- **Coarse modulus bound**: $\lVert c_r^s(n) \rVert \le r^s$. -/
theorem norm_cohenRamanujanSum_le (s r : ℕ) (n : ℤ) :
    ‖cohenRamanujanSum s r n‖ ≤ (r ^ s : ℝ) := by
  have hle := (norm_cohenRamanujanSum_le_kleeTotient s r n).trans
    (Nat.cast_le.mpr (ArithmeticFunction.kleeTotient_le s (r ^ s)))
  simpa only [Nat.cast_pow] using hle

end Complex

namespace Int

/-- **Integer Klee-totient triangle bound**: $\lvert c_r^{s,\mathbb{Z}}(n) \rvert \le
\Phi_s(r^s)$. -/
theorem abs_cohenRamanujanSum_le_kleeTotient (s r : ℕ) (n : ℤ) :
    |cohenRamanujanSum s r n| ≤ ArithmeticFunction.kleeTotient s (r ^ s) := by
  have h := Complex.norm_cohenRamanujanSum_le_kleeTotient s r n
  rw [Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast] at h
  exact_mod_cast h

/-- **Coarse integer modulus bound**: $\lvert c_r^{s,\mathbb{Z}}(n) \rvert \le r^s$. -/
theorem abs_cohenRamanujanSum_le (s r : ℕ) (n : ℤ) :
    |cohenRamanujanSum s r n| ≤ (r ^ s : ℤ) := by
  have hle := (abs_cohenRamanujanSum_le_kleeTotient s r n).trans
    (Int.ofNat_le.mpr (ArithmeticFunction.kleeTotient_le s (r ^ s)))
  simpa only [Nat.cast_pow] using hle

private lemma abs_cohenRamanujanSum_le_of_dvd_bound {s r : ℕ} {n B : ℤ} (hB : 0 ≤ B)
    (hbound : ∀ d ∈ r.divisors, ((d ^ s : ℕ) : ℤ) ∣ n → ((d ^ s : ℕ) : ℤ) ≤ B) :
    |cohenRamanujanSum s r n| ≤ B * ArithmeticFunction.sigma 0 r := by
  by_cases h0 : s = 0 ∨ r = 0
  · rw [cohenRamanujanSum_def, ite_eq_left h0, abs_zero]
    exact mul_nonneg hB (Nat.cast_nonneg _)
  · rw [cohenRamanujanSum_def, ite_eq_right h0]
    calc
      |∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n), μ (r / d) * ((d ^ s : ℕ) : ℤ)|
        ≤ ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n),
            |μ (r / d) * ((d ^ s : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n), B := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [abs_mul, abs_of_nonneg (a := ((d ^ s : ℕ) : ℤ)) (Nat.cast_nonneg _)]
          refine (mul_le_mul_of_nonneg_right (abs_moebius_le_one _) (Nat.cast_nonneg _)).trans ?_
          rw [one_mul]
          exact hbound d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
      _ ≤ ∑ _d ∈ r.divisors, B :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hB
      _ = B * ArithmeticFunction.sigma 0 r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ArithmeticFunction.sigma_zero_apply]

/-- **Divisor-weighted modulus bound**: $\lvert c_r^{s,\mathbb{Z}}(n) \rvert \le
r^s\,\tau_s(r^s)$. -/
theorem abs_cohenRamanujanSum_le_pow_mul_powDivisorCount (s r : ℕ) (n : ℤ) :
    |cohenRamanujanSum s r n| ≤ (r ^ s : ℤ) * ArithmeticFunction.powDivisorCount s (r ^ s) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Nat.zero_pow hs]
    · rw [ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs r]
      refine abs_cohenRamanujanSum_le_of_dvd_bound (pow_nonneg (Nat.cast_nonneg r) s)
        fun d hd _ ↦ ?_
      rw [← Nat.cast_pow]
      exact Int.ofNat_le.mpr (Nat.pow_le_pow_left
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.dvd_of_mem_divisors hd)) s)

/-- **Argument-linear bound for nonzero arguments**: for $n \ne 0$,
$\lvert c_r^{s,\mathbb{Z}}(n) \rvert \le \lvert n \rvert\,\sigma_0(r)$. -/
theorem abs_cohenRamanujanSum_le_natAbs_mul_sigma_zero (s r : ℕ) {n : ℤ} (hn : n ≠ 0) :
    |cohenRamanujanSum s r n| ≤ (n.natAbs : ℤ) * ArithmeticFunction.sigma 0 r := by
  refine abs_cohenRamanujanSum_le_of_dvd_bound (Nat.cast_nonneg _) fun d _ hdn ↦ ?_
  exact Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdn))

end Int

namespace Complex

/-- **Divisor-weighted modulus bound**: $\lVert c_r^s(n) \rVert \le r^s\,\tau_s(r^s)$. -/
theorem norm_cohenRamanujanSum_le_pow_mul_powDivisorCount (s r : ℕ) (n : ℤ) :
    ‖cohenRamanujanSum s r n‖ ≤ (r ^ s : ℝ) * ArithmeticFunction.powDivisorCount s (r ^ s) := by
  have h := Int.abs_cohenRamanujanSum_le_pow_mul_powDivisorCount s r n
  rw [cohenRamanujanSum_eq_int, _root_.Complex.norm_intCast]
  exact_mod_cast h

/-- **Argument-linear bound for nonzero arguments**: for $n \ne 0$,
$\lVert c_r^s(n) \rVert \le \lvert n \rvert\,\sigma_0(r)$. -/
theorem norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero (s r : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ‖cohenRamanujanSum s r n‖ ≤ (n.natAbs : ℝ) * ArithmeticFunction.sigma 0 r := by
  have h := Int.cast_le (R := ℝ).mpr (Int.abs_cohenRamanujanSum_le_natAbs_mul_sigma_zero s r hn)
  rw [cohenRamanujanSum_eq_int, _root_.Complex.norm_intCast]
  simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast] using h

private lemma stdExp_sub_div_eq_one_iff {s d t a b : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (ha2 : a ≤ d ^ s) (hb2 : b ≤ t ^ s) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    CircleMethod.stdExp ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ)) = 1 ↔
      a * t ^ s = b * d ^ s := by
  have hds_r : ((d ^ s : ℕ) : ℝ) ≠ 0 := by positivity
  have hts_r : ((t ^ s : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun h1 ↦ ?_, fun heq ↦ ?_⟩
  · rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hα_eq : (a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ) = (k : ℝ) :=
      Complex.ofReal_injective (by simpa using mul_left_cancel₀ hpiI (hk.trans (by ring)))
    have ha_pos : 0 < (a : ℝ) / ((d ^ s : ℕ) : ℝ) := by positivity
    have ha_le : (a : ℝ) / ((d ^ s : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ha2)
    have hb_pos : 0 < (b : ℝ) / ((t ^ s : ℕ) : ℝ) := by positivity
    have hb_le : (b : ℝ) / ((t ^ s : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hb2)
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
      have h2' : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    rw [hk0, Int.cast_zero] at hα_eq
    exact_mod_cast (div_eq_div_iff hds_r hts_r).mp (sub_eq_zero.mp hα_eq)
  · have hdiv : (a : ℝ) / ((d ^ s : ℕ) : ℝ) = (b : ℝ) / ((t ^ s : ℕ) : ℝ) :=
      (div_eq_div_iff hds_r hts_r).mpr (by exact_mod_cast heq)
    rw [hdiv, sub_self, CircleMethod.stdExp_zero]

private lemma eq_of_mul_pow_eq_of_genGcd {s d t a b : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (ha : Nat.genGcd s a (d ^ s) = 1) (hb : Nat.genGcd s b (t ^ s) = 1)
    (heq : a * t ^ s = b * d ^ s) : d = t := by
  have hds0 : d ^ s ≠ 0 := pow_ne_zero s (by omega)
  have hts0 : t ^ s ≠ 0 := pow_ne_zero s (by omega)
  set g := d.gcd t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t hd
  set d' := d / g
  set t' := t / g
  have hcop : Nat.Coprime d' t' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)).symm
  have ht_eq : t = g * t' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d t)).symm
  have hcancel : a * t' ^ s = b * d' ^ s := by
    rw [hd_eq, ht_eq, mul_pow, mul_pow] at heq
    have hgs_pos : 0 < g ^ s := pow_pos hg_pos s
    exact Nat.eq_of_mul_eq_mul_left hgs_pos (by linear_combination heq)
  have hd'1 : d' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (ha ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hds0)).mpr
      ⟨(hcop.pow s s).dvd_of_dvd_mul_right (hcancel.symm ▸ dvd_mul_left (d' ^ s) b),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d t)) s⟩))).resolve_right
    (by omega)
  have ht'1 : t' = 1 := (Nat.pow_eq_one.mp (Nat.dvd_one.mp (hb ▸
    (Nat.pow_dvd_genGcd_iff hs (Or.inr hts0)).mpr
      ⟨(hcop.symm.pow s s).dvd_of_dvd_mul_right (hcancel ▸ dvd_mul_left (t' ^ s) a),
       pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d t)) s⟩))).resolve_right
    (by omega)
  rw [hd_eq, ht_eq, hd'1, ht'1]

/-- **Full-period orthogonality of Cohen–Ramanujan sums**: for $1 \le s$, $1 \le r$, and divisors
$d \mid r$ and $t \mid r$,
$\sum_{m=1}^{r^s} c_d^s(m)\,c_t^s(m) = \delta_{d,t}\,r^s\,\Phi_s(d^s)$. -/
theorem sum_Icc_cohenRamanujanSum_mul {s r d t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : d ∣ r) (ht : t ∣ r) :
    ∑ m ∈ Finset.Icc 1 (r ^ s), cohenRamanujanSum s d m * cohenRamanujanSum s t m =
      if d = t then ((r ^ s : ℕ) : ℂ) * (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) else 0 := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hd; omega
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at ht; omega
  have hds_pos : 0 < d ^ s := pow_pos hd_pos s
  let Sd := (Finset.Icc 1 (d ^ s)).filter (Nat.genGcd s · (d ^ s) = 1)
  let St := (Finset.Icc 1 (t ^ s)).filter (Nat.genGcd s · (t ^ s) = 1)
  have hmul_expand : ∀ m ∈ Finset.Icc 1 (r ^ s),
      cohenRamanujanSum s d m * cohenRamanujanSum s t m = ∑ a ∈ Sd, ∑ b ∈ St,
        CircleMethod.stdExp
          ((m : ℝ) * ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ))) := by
    intro m _
    rw [(conj_cohenRamanujanSum s t m).symm, cohenRamanujanSum_def, ite_eq_right (by omega),
      cohenRamanujanSum_def, ite_eq_right (by omega), map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [starRingEnd_apply, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hmul_expand, Finset.sum_comm]
  have hcomm2 :
      (∑ a ∈ Sd, ∑ m ∈ Finset.Icc 1 (r ^ s), ∑ b ∈ St,
        CircleMethod.stdExp
          ((m : ℝ) * ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ)))) =
      ∑ a ∈ Sd, ∑ b ∈ St, ∑ m ∈ Finset.Icc 1 (r ^ s), CircleMethod.stdExp
        ((m : ℝ) * ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm2]
  have hinner : ∀ a ∈ Sd, ∀ b ∈ St,
      ∑ m ∈ Finset.Icc 1 (r ^ s),
        CircleMethod.stdExp
          ((m : ℝ) * ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ))) =
        if a * t ^ s = b * d ^ s then ((r ^ s : ℕ) : ℂ) else 0 := by
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have hper : CircleMethod.stdExp (((r ^ s : ℕ) : ℝ) *
        ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ))) = 1 := by
      have hds_r : ((d ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hts_r : ((t ^ s : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul_d := Nat.cast_div (pow_dvd_pow_of_dvd hd s) hds_r
      have hmul_t := Nat.cast_div (pow_dvd_pow_of_dvd ht s) hts_r
      have hint : ((r ^ s : ℕ) : ℝ) *
          ((a : ℝ) / ((d ^ s : ℕ) : ℝ) - (b : ℝ) / ((t ^ s : ℕ) : ℝ)) =
          (((a * (r ^ s / d ^ s) : ℕ) : ℤ) - ((b * (r ^ s / t ^ s) : ℕ) : ℤ) : ℤ) := by
        rw [mul_sub, show ((r ^ s : ℕ) : ℝ) * ((a : ℝ) / ((d ^ s : ℕ) : ℝ)) =
            (a : ℝ) * (((r ^ s : ℕ) : ℝ) / ((d ^ s : ℕ) : ℝ)) by ring,
          show ((r ^ s : ℕ) : ℝ) * ((b : ℝ) / ((t ^ s : ℕ) : ℝ)) =
            (b : ℝ) * (((r ^ s : ℕ) : ℝ) / ((t ^ s : ℕ) : ℝ)) by ring, ← hmul_d, ← hmul_t]
        push_cast; rfl
      rw [hint]; exact CircleMethod.stdExp_intCast _
    rw [sum_Icc_stdExp_mul_eq hper]
    have hiff := stdExp_sub_div_eq_one_iff hd_pos ht_pos ha.1.2 hb.1.2 ha.1.1 hb.1.1
    by_cases hmul : a * t ^ s = b * d ^ s
    · rw [ite_eq_left (hiff.mpr hmul), ite_eq_left hmul]
    · rw [ite_eq_right (mt hiff.mp hmul), ite_eq_right hmul]
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hinner a ha b hb]
  by_cases hdt : d = t
  · subst hdt; rw [ite_eq_left rfl]
    have hdiag : ∀ a ∈ Sd,
        (∑ b ∈ Sd, if a * d ^ s = b * d ^ s then ((r ^ s : ℕ) : ℂ) else 0) =
          ((r ^ s : ℕ) : ℂ) := fun a ha ↦ by
      have hmul_iff : ∀ b : ℕ, a * d ^ s = b * d ^ s ↔ b = a := fun b ↦
        ⟨fun h ↦ (Nat.mul_right_cancel hds_pos h).symm, fun h ↦ by rw [h]⟩
      simp_rw [hmul_iff]
      rw [Finset.sum_ite_eq' Sd a (fun _ ↦ ((r ^ s : ℕ) : ℂ)), ite_eq_left ha]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ArithmeticFunction.kleeTotient_apply, ite_eq_right (by omega)]
  · rw [ite_eq_right hdt]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    rw [ite_eq_right fun heq ↦ hdt (eq_of_mul_pow_eq_of_genGcd hs hd_pos ht_pos ha.2 hb.2 heq)]

/-- Normalized orthogonality of Cohen–Ramanujan sums over a full period. -/
theorem inv_pow_mul_sum_Icc_cohenRamanujanSum_mul {s r d t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : d ∣ r) (ht : t ∣ r) :
    ((r ^ s : ℂ)⁻¹) * ∑ m ∈ Finset.Icc 1 (r ^ s),
        cohenRamanujanSum s d m * cohenRamanujanSum s t m =
      if d = t then (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) else 0 := by
  rw [sum_Icc_cohenRamanujanSum_mul hs hr hd ht]
  have hrs0 : (r ^ s : ℂ) ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
  split_ifs
  · push_cast; rw [← mul_assoc, inv_mul_cancel₀ hrs0, one_mul]
  · simp

end Complex

namespace Int

/-- **Integer full-period orthogonality of Cohen–Ramanujan sums**: for $1 \le s$, $1 \le r$, and
divisors $d \mid r$ and $t \mid r$,
$\sum_{m=1}^{r^s} c_d^{s,\mathbb{Z}}(m)\,c_t^{s,\mathbb{Z}}(m) =
\delta_{d,t}\,r^s\,\Phi_s(d^s)$. -/
theorem sum_Icc_cohenRamanujanSum_mul {s r d t : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : d ∣ r) (ht : t ∣ r) :
    ∑ m ∈ Finset.Icc 1 (r ^ s), cohenRamanujanSum s d m * cohenRamanujanSum s t m =
      if d = t then ((r ^ s : ℕ) : ℤ) * (ArithmeticFunction.kleeTotient s (d ^ s) : ℤ) else 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum]
  have hcongr : ∑ m ∈ Finset.Icc 1 (r ^ s),
      ((cohenRamanujanSum s d m * cohenRamanujanSum s t m : ℤ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 (r ^ s),
        Complex.cohenRamanujanSum s d m * Complex.cohenRamanujanSum s t m :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Int.cast_mul, Complex.cohenRamanujanSum_eq_int, Complex.cohenRamanujanSum_eq_int]
  rw [hcongr, Complex.sum_Icc_cohenRamanujanSum_mul hs hr hd ht]
  split_ifs <;> simp

/-! ### Sharpness and Concrete Small-Parameter Witnesses -/

section Witnesses

/-- Sharpness of `n ≠ 0` in `abs_cohenRamanujanSum_le_natAbs_mul_sigma_zero`: for $1 \le s, r$,
$|0|\,\sigma_0(r) = 0 < |c_r^{s,\mathbb{Z}}(0)|$. -/
theorem lt_abs_cohenRamanujanSum_zero_right_arg {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    ((0 : ℤ).natAbs : ℤ) * ArithmeticFunction.sigma 0 r < |cohenRamanujanSum s r 0| := by
  rw [cohenRamanujanSum_zero_right_arg, abs_of_nonneg (Nat.cast_nonneg _), Int.natAbs_zero,
    Nat.cast_zero, zero_mul]
  exact Int.natCast_pos.mpr (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s r hr))

/-- Equality in `abs_cohenRamanujanSum_le_kleeTotient` whenever $r^s \mid n$. -/
theorem abs_cohenRamanujanSum_of_pow_dvd {s r : ℕ} {n : ℤ} (hdvd : ((r ^ s : ℕ) : ℤ) ∣ n) :
    |cohenRamanujanSum s r n| = ArithmeticFunction.kleeTotient s (r ^ s) := by
  obtain ⟨m, rfl⟩ := hdvd
  have h := cohenRamanujanSum_add_mul_right s r 0 m
  rw [zero_add, mul_comm, cohenRamanujanSum_zero_right_arg] at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Concrete witness: $c_2^{2,\mathbb{Z}}(1) = \mu(2) = -1$. -/
theorem cohenRamanujanSum_two_two_one : cohenRamanujanSum 2 2 1 = -1 := by
  rw [cohenRamanujanSum_prime Nat.prime_two]; norm_num

/-- Concrete witness: $c_2^{2,\mathbb{Z}}(2) = -1$. -/
theorem cohenRamanujanSum_two_two_two : cohenRamanujanSum 2 2 2 = -1 := by
  rw [cohenRamanujanSum_prime Nat.prime_two]; norm_num

/-- Concrete witness: $c_2^{2,\mathbb{Z}}(3) = -1$. -/
theorem cohenRamanujanSum_two_two_three : cohenRamanujanSum 2 2 3 = -1 := by
  rw [cohenRamanujanSum_prime Nat.prime_two]; norm_num

/-- Concrete witness: $c_2^{2,\mathbb{Z}}(4) = 2^2 - 1 = 3 = \Phi_2(4)$. -/
theorem cohenRamanujanSum_two_two_four : cohenRamanujanSum 2 2 4 = 3 := by
  rw [cohenRamanujanSum_prime Nat.prime_two]; norm_num

end Witnesses

end Int

namespace Complex

section Witnesses

/-- Sharpness of `n ≠ 0` in `norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero`: for $1 \le s, r$,
$|0|\,\sigma_0(r) = 0 < \lVert c_r^s(0) \rVert$. -/
theorem lt_norm_cohenRamanujanSum_zero_arg {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    ((0 : ℤ).natAbs : ℝ) * ArithmeticFunction.sigma 0 r < ‖cohenRamanujanSum s r 0‖ := by
  rw [cohenRamanujanSum_zero_arg, norm_natCast, Int.natAbs_zero, Nat.cast_zero, zero_mul]
  exact Nat.cast_pos.mpr (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s r hr))

/-- Equality in `norm_cohenRamanujanSum_le_kleeTotient` whenever $r^s \mid n$. -/
theorem norm_cohenRamanujanSum_of_pow_dvd {s r : ℕ} {n : ℤ} (hdvd : ((r ^ s : ℕ) : ℤ) ∣ n) :
    ‖cohenRamanujanSum s r n‖ = ArithmeticFunction.kleeTotient s (r ^ s) := by
  rw [cohenRamanujanSum_of_pow_dvd hdvd, norm_natCast]

/-- Concrete witness: $c_2^2(1) = -1$. -/
theorem cohenRamanujanSum_two_two_one : cohenRamanujanSum 2 2 1 = -1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_two_two_one, Int.cast_neg, Int.cast_one]

/-- Concrete witness: $c_2^2(2) = -1$. -/
theorem cohenRamanujanSum_two_two_two : cohenRamanujanSum 2 2 2 = -1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_two_two_two, Int.cast_neg, Int.cast_one]

/-- Concrete witness: $c_2^2(3) = -1$. -/
theorem cohenRamanujanSum_two_two_three : cohenRamanujanSum 2 2 3 = -1 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_two_two_three, Int.cast_neg, Int.cast_one]

/-- Concrete witness: $c_2^2(4) = 3$. -/
theorem cohenRamanujanSum_two_two_four : cohenRamanujanSum 2 2 4 = 3 := by
  rw [cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_two_two_four]; norm_num

/-- Concrete orthogonality witness: $\sum_{m=1}^4 c_1^2(m)\,c_2^2(m) = 0$. -/
theorem sum_Icc_cohenRamanujanSum_two_one_two :
    ∑ m ∈ Finset.Icc (1 : ℕ) 4, cohenRamanujanSum 2 1 m * cohenRamanujanSum 2 2 m = 0 := by
  simpa using sum_Icc_cohenRamanujanSum_mul (s := 2) (r := 2) (d := 1) (t := 2)
    (by decide) (by decide) (one_dvd 2) dvd_rfl

/-- Concrete orthogonality witness: $\sum_{m=1}^4 c_2^2(m)^2 = 12 = 4 \cdot 3$. -/
theorem sum_Icc_cohenRamanujanSum_two_two_sq :
    ∑ m ∈ Finset.Icc (1 : ℕ) 4, cohenRamanujanSum 2 2 m * cohenRamanujanSum 2 2 m = 12 := by
  have h := sum_Icc_cohenRamanujanSum_mul (s := 2) (r := 2) (d := 2) (t := 2)
    (by decide) (by decide) dvd_rfl dvd_rfl
  rw [show (2 ^ 2 : ℕ) = 4 from rfl, ite_eq_left rfl, ArithmeticFunction.kleeTotient_two_four] at h
  rw [h]; norm_num

end Witnesses

end Complex

end PaperLib
