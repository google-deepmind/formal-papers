module

public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Laurent

/-!
# Periodic Hilbert Transform and Hardy Quadratic Cancellation on Circle Sobolev Spaces

For real regularity orders on a circle `AddCircle T` of period `T > 0`, this module defines the
bounded periodic Hilbert transform `hilbertTransform` on the Fourier-coefficient Sobolev spaces
`TauCeti.CircleSobolev s E`, establishes its norm bounds, involution law off constants, symmetry and
skew-adjointness properties, and proves the Constantin--Lax--Majda / Hardy quadratic cancellation
identity in the Sobolev algebra `CircleSobolev s ℂ` (`s > 1 / 2`).

## Main declarations

* `TauCeti.CircleSobolev.reflect_single`, `TauCeti.CircleSobolev.reflect_derivative`,
  `TauCeti.CircleSobolev.reflect_mul`: frequency-reflection compatibility laws on
  `TauCeti.CircleSobolev`.
* `TauCeti.CircleSobolev.hilbertTransform`: the bounded periodic Hilbert transform
  `-i P_{>0} + i P_{<0}` on `CircleSobolev s E`, multiplying mode `n` by `-i sgn(n)`.
* `TauCeti.CircleSobolev.norm_hilbertTransform_le`,
  `TauCeti.CircleSobolev.norm_hilbertTransform_eq_of_coeff_zero`,
  `TauCeti.CircleSobolev.hilbertTransform_hilbertTransform`,
  `TauCeti.CircleSobolev.inner_hilbertTransform_left`: contraction, mean-zero isometry, involution
  off constant modes, and skew-adjointness on `CircleSobolev s F`.
* `TauCeti.CircleSobolev.derivative_hilbertTransform_mul_derivative`,
  `TauCeti.CircleSobolev.coeff_derivative_hilbertTransform_mul_derivative_zero`,
  `TauCeti.CircleSobolev.coeff_derivative_hilbertTransform_mul_derivative_natCast`,
  `TauCeti.CircleSobolev.coeff_derivative_hilbertTransform_mul_derivative_neg_natCast`:
  Constantin--Lax--Majda / Hardy quadratic decomposition `(𝓗 u)_x u_x = -i (P_{>0} u_x)^2 +
  i (P_{<0} u_x)^2` and explicit positive/negative Fourier convolution formulas.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology Real

namespace TauCeti.CircleSobolev

/-! ### Part 1: Reflection Compatibility Laws on `CircleSobolev` -/

section ReflectLemmas

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Frequency reflection sends `single n x` to `single (-n) x`. -/
theorem reflect_single (n : ℤ) (x : E) :
    reflect (single (s := s) n x) = single (-n) x :=
  CircleSobolev.ext <| funext fun m ↦ by
    simp only [coeff_reflect, coeff_single, Pi.single_apply]
    by_cases hm : m = -n
    · subst hm
      simp
    · have hm' : -m ≠ n := fun h ↦ hm (by omega)
      simp [hm, hm']

/-- Frequency reflection anti-commutes with differentiation on `CircleSobolev`. -/
theorem reflect_derivative (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t) (a : CircleSobolev t E) :
    reflect (derivative T h a) = -derivative T h (reflect a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    simp only [coeff_reflect, coeff_derivative, coeff_neg, Pi.neg_apply, Int.cast_neg, ← neg_smul]
    congr 1
    ring

/-- Frequency reflection is a ring automorphism of `CircleSobolev s A` for `s > 1 / 2`. -/
theorem reflect_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (s : ℝ) [Fact (1 / 2 < s)] (a b : CircleSobolev s A) :
    reflect (a * b) = reflect a * reflect b :=
  CircleSobolev.ext <| funext fun n ↦ by
    rw [coeff_reflect, coeff_mul, coeff_mul, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply, coeff_reflect]
    congr 2
    omega

end ReflectLemmas

/-! ### Part 2: Periodic Hilbert Transform -/

section HilbertTransform

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The periodic Hilbert transform on `CircleSobolev s E`, defined spectrally as
`-i P_{>0} + i P_{<0}`, which multiplies the `n`-th Fourier coefficient by `-i sgn(n)`. -/
def hilbertTransform : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  (-Complex.I) • indicator (Set.Ioi 0) + Complex.I • indicator (Set.Iio 0)

/-- Unfolding identity expressing `hilbertTransform` via positive and negative frequency
projections. -/
theorem hilbertTransform_def :
    (hilbertTransform : CircleSobolev s E →L[ℂ] CircleSobolev s E) =
      (-Complex.I) • indicator (Set.Ioi 0) + Complex.I • indicator (Set.Iio 0) :=
  (rfl)

/-- Pointwise evaluation of `hilbertTransform` via positive and negative frequency projections. -/
theorem hilbertTransform_apply (a : CircleSobolev s E) :
    hilbertTransform a =
      (-Complex.I) • indicator (Set.Ioi 0) a + Complex.I • indicator (Set.Iio 0) a :=
  (rfl)

/-- The `n`-th Fourier coefficient of `hilbertTransform a` is `(-i * n.sign) • a.coeff n`. -/
@[simp, grind =]
theorem coeff_hilbertTransform (a : CircleSobolev s E) (n : ℤ) :
    (hilbertTransform a).coeff n = (-Complex.I * n.sign : ℂ) • a.coeff n := by
  rw [hilbertTransform_apply]
  simp only [coeff_add, coeff_smul, coeff_indicator, Pi.add_apply, Pi.smul_apply]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hno : n ∉ Set.Ioi (0 : ℤ) := not_lt.2 hn.le
    rw [Set.indicator_of_notMem (s := Set.Ioi 0) hno,
      Set.indicator_of_mem (s := Set.Iio 0) hn, Int.sign_eq_neg_one_of_neg hn]
    simp
  · simp
  · have hni : n ∉ Set.Iio (0 : ℤ) := not_lt.2 hn.le
    rw [Set.indicator_of_mem (s := Set.Ioi 0) hn,
      Set.indicator_of_notMem (s := Set.Iio 0) hni, Int.sign_eq_one_of_pos hn]
    simp [neg_smul]

/-- The zero Fourier mode of `hilbertTransform a` vanishes. -/
theorem coeff_hilbertTransform_zero (a : CircleSobolev s E) :
    (hilbertTransform a).coeff 0 = 0 := by
  simp

/-- On positive frequencies `n > 0`, `hilbertTransform` multiplies the Fourier coefficient by
`-i`. -/
theorem coeff_hilbertTransform_of_pos {n : ℤ} (hn : 0 < n) (a : CircleSobolev s E) :
    (hilbertTransform a).coeff n = (-Complex.I) • a.coeff n := by
  simp [Int.sign_eq_one_of_pos hn, neg_smul]

/-- On negative frequencies `n < 0`, `hilbertTransform` multiplies the Fourier coefficient by
`i`. -/
theorem coeff_hilbertTransform_of_neg {n : ℤ} (hn : n < 0) (a : CircleSobolev s E) :
    (hilbertTransform a).coeff n = Complex.I • a.coeff n := by
  simp [Int.sign_eq_neg_one_of_neg hn]

private lemma norm_neg_I_mul_sign_le_one (n : ℤ) : ‖(-Complex.I * n.sign : ℂ)‖ ≤ 1 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [Int.sign_eq_neg_one_of_neg hn]
  · simp
  · simp [Int.sign_eq_one_of_pos hn]

private lemma norm_neg_I_mul_sign_eq_one {n : ℤ} (hn : n ≠ 0) :
    ‖(-Complex.I * n.sign : ℂ)‖ = 1 := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · simp [Int.sign_eq_neg_one_of_neg hlt]
  · simp [Int.sign_eq_one_of_pos hgt]

/-- The periodic Hilbert transform is a contraction on every circle Sobolev space `H^s`. -/
theorem norm_hilbertTransform_le (a : CircleSobolev s E) : ‖hilbertTransform a‖ ≤ ‖a‖ := by
  simpa only [one_mul] using norm_le_of_forall_le (C := 1) fun n ↦ by
    rw [one_mul, coeff_hilbertTransform, norm_smul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (norm_neg_I_mul_sign_le_one n))
      (weight_nonneg s n)

/-- The operator norm of `hilbertTransform` on `CircleSobolev s E` is at most `1`. -/
theorem opNorm_hilbertTransform_le :
    ‖(hilbertTransform : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul] using norm_hilbertTransform_le a

/-- On elements with vanishing zero mode, `hilbertTransform` preserves the `H^s` norm. -/
theorem norm_hilbertTransform_eq_of_coeff_zero {a : CircleSobolev s E} (ha : a.coeff 0 = 0) :
    ‖hilbertTransform a‖ = ‖a‖ := by
  have hterm (n : ℤ) : ‖(hilbertTransform a).coeff n‖ = ‖a.coeff n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha]
    · rw [coeff_hilbertTransform, norm_smul, norm_neg_I_mul_sign_eq_one hn, one_mul]
  have hsq : ‖hilbertTransform a‖ ^ 2 = ‖a‖ ^ 2 :=
    (hasSum_sq_weight_mul_norm_coeff (hilbertTransform a)).unique <| by
      simpa only [hterm] using hasSum_sq_weight_mul_norm_coeff a
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Action of `hilbertTransform` on a single Fourier monomial `single n x`. -/
@[simp]
theorem hilbertTransform_single (n : ℤ) (x : E) :
    hilbertTransform (single (s := s) n x) = single n ((-Complex.I * n.sign : ℂ) • x) :=
  CircleSobolev.ext <| funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm]

/-- `hilbertTransform` commutes with frequency indicator projections `indicator S`. -/
@[simp]
theorem indicator_hilbertTransform (S : Set ℤ) (a : CircleSobolev s E) :
    indicator S (hilbertTransform a) = hilbertTransform (indicator S a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    by_cases hn : n ∈ S <;> simp [hn]

/-- On positive-frequency elements, `hilbertTransform` acts as `-i`. -/
@[simp]
theorem hilbertTransform_indicator_Ioi (a : CircleSobolev s E) :
    hilbertTransform (indicator (Set.Ioi 0) a) = (-Complex.I) • indicator (Set.Ioi 0) a :=
  CircleSobolev.ext <| funext fun n ↦ by
    by_cases hn : 0 < n
    · simp [Set.mem_Ioi.2 hn, Int.sign_eq_one_of_pos hn, neg_smul]
    · simp [Set.mem_Ioi, hn]

/-- On negative-frequency elements, `hilbertTransform` acts as `i`. -/
@[simp]
theorem hilbertTransform_indicator_Iio (a : CircleSobolev s E) :
    hilbertTransform (indicator (Set.Iio 0) a) = Complex.I • indicator (Set.Iio 0) a :=
  CircleSobolev.ext <| funext fun n ↦ by
    by_cases hn : n < 0
    · simp [Set.mem_Iio.2 hn, Int.sign_eq_neg_one_of_neg hn]
    · simp [Set.mem_Iio, hn]

/-- Applying `hilbertTransform` twice negates all nonzero modes and annihilates the zero mode:
`𝓗 (𝓗 a) = -a + single 0 (a.coeff 0)`. -/
theorem hilbertTransform_hilbertTransform (a : CircleSobolev s E) :
    hilbertTransform (hilbertTransform a) = -a + single 0 (a.coeff 0) :=
  CircleSobolev.ext <| funext fun n ↦ by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h0 : n ≠ 0 := hn.ne
      simp [Int.sign_eq_neg_one_of_neg hn, h0, smul_smul]
    · simp
    · have h0 : n ≠ 0 := hn.ne'
      simp [Int.sign_eq_one_of_pos hn, h0, smul_smul]

/-- For mean-zero elements (`a.coeff 0 = 0`), `hilbertTransform` is a complex anti-involution:
`𝓗 (𝓗 a) = -a`. -/
theorem hilbertTransform_hilbertTransform_of_coeff_zero {a : CircleSobolev s E}
    (ha : a.coeff 0 = 0) :
    hilbertTransform (hilbertTransform a) = -a := by
  rw [hilbertTransform_hilbertTransform, ha, map_zero, add_zero]

/-- The periodic Hilbert transform commutes with Sobolev inclusions `H^s → H^t` (`t ≤ s`). -/
@[simp]
theorem inclusion_hilbertTransform (h : t ≤ s) (a : CircleSobolev s E) :
    inclusion h (hilbertTransform a) = hilbertTransform (inclusion h a) :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- The periodic Hilbert transform commutes with differentiation `derivative T h`. -/
@[simp]
theorem derivative_hilbertTransform (T : ℝ) [Fact (0 < T)] (h : s + 1 ≤ t)
    (a : CircleSobolev t E) :
    derivative T h (hilbertTransform a) = hilbertTransform (derivative T h a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    rw [coeff_derivative, coeff_hilbertTransform, coeff_hilbertTransform, coeff_derivative,
      smul_comm]

/-- Frequency reflection anti-commutes with the periodic Hilbert transform. -/
@[simp]
theorem reflect_hilbertTransform (a : CircleSobolev s E) :
    reflect (hilbertTransform a) = -hilbertTransform (reflect a) :=
  CircleSobolev.ext <| funext fun n ↦ by
    simp [Int.sign_neg, neg_smul]

end HilbertTransform

section HilbertTransformInner

variable {s : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Skew-adjointness of `hilbertTransform` on `CircleSobolev s F`:
`⟪𝓗 a, b⟫_{H^s} = -⟪a, 𝓗 b⟫_{H^s}`. -/
theorem inner_hilbertTransform_left (a b : CircleSobolev s F) :
    inner ℂ (hilbertTransform a) b = -inner ℂ a (hilbertTransform b) := by
  refine (hasSum_inner (hilbertTransform a) b).unique ?_
  convert (hasSum_inner a (hilbertTransform b)).neg using 1
  ext n
  simp only [coeff_hilbertTransform, inner_smul_left, inner_smul_right, map_mul, map_neg,
    conj_I, map_intCast, neg_neg]
  ring

/-- Symmetric skew-adjointness form `⟪a, 𝓗 b⟫_{H^s} = -⟪𝓗 a, b⟫_{H^s}`. -/
theorem inner_hilbertTransform_right (a b : CircleSobolev s F) :
    inner ℂ a (hilbertTransform b) = -inner ℂ (hilbertTransform a) b := by
  rw [inner_hilbertTransform_left, neg_neg]

/-- The real part of `⟪𝓗 a, a⟫_{H^s}` vanishes for every `a : CircleSobolev s F`. -/
theorem re_inner_hilbertTransform_self (a : CircleSobolev s F) :
    (inner ℂ (hilbertTransform a) a).re = 0 := by
  have h : inner ℂ (hilbertTransform a) a = -starRingEnd ℂ (inner ℂ (hilbertTransform a) a) := by
    rw [inner_conj_symm, ← inner_hilbertTransform_left]
  have hre := congrArg Complex.re h
  simp only [neg_re, conj_re] at hre
  linarith

end HilbertTransformInner

/-! ### Part 3: Constantin--Lax--Majda / Hardy Quadratic Cancellation -/

section QuadraticCancellation

variable {s t : ℝ}

private lemma indicator_Ioi_add_indicator_Iio_of_coeff_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {v : CircleSobolev s E} (hv : v.coeff 0 = 0) :
    indicator (Set.Ioi 0) v + indicator (Set.Iio 0) v = v :=
  CircleSobolev.ext <| funext fun n ↦ by
    simp only [coeff_add, coeff_indicator, Pi.add_apply]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hno : n ∉ Set.Ioi (0 : ℤ) := not_lt.2 hn.le
      rw [Set.indicator_of_notMem (s := Set.Ioi 0) hno,
        Set.indicator_of_mem (s := Set.Iio 0) hn, zero_add]
    · simp [hv]
    · have hni : n ∉ Set.Iio (0 : ℤ) := not_lt.2 hn.le
      rw [Set.indicator_of_mem (s := Set.Ioi 0) hn,
        Set.indicator_of_notMem (s := Set.Iio 0) hni, add_zero]

section

variable [hs : Fact (1 / 2 < s)]

private lemma coeff_sq_indicator_Ioi_of_nonpos (v : CircleSobolev s ℂ) {k : ℤ} (hk : k ≤ 0) :
    ((indicator (Set.Ioi 0) v) ^ 2).coeff k = 0 := by
  rw [sq, coeff_mul]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  simp only [coeff_indicator]
  by_cases hm : m ∈ Set.Ioi (0 : ℤ)
  · have hkm : k - m ∉ Set.Ioi (0 : ℤ) := by
      simp only [Set.mem_Ioi] at hm ⊢
      omega
    rw [Set.indicator_of_notMem (s := Set.Ioi 0) hkm, zero_mul]
  · rw [Set.indicator_of_notMem (s := Set.Ioi 0) hm, mul_zero]

private lemma coeff_sq_indicator_Iio_of_nonneg (v : CircleSobolev s ℂ) {k : ℤ} (hk : 0 ≤ k) :
    ((indicator (Set.Iio 0) v) ^ 2).coeff k = 0 := by
  rw [sq, coeff_mul]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  simp only [coeff_indicator]
  by_cases hm : m ∈ Set.Iio (0 : ℤ)
  · have hkm : k - m ∉ Set.Iio (0 : ℤ) := by
      simp only [Set.mem_Iio] at hm ⊢
      omega
    rw [Set.indicator_of_notMem (s := Set.Iio 0) hkm, zero_mul]
  · rw [Set.indicator_of_notMem (s := Set.Iio 0) hm, mul_zero]

private lemma coeff_sq_indicator_Ioi_natCast (v : CircleSobolev s ℂ) (n : ℕ) :
    ((indicator (Set.Ioi 0) v) ^ 2).coeff n =
      ∑ l ∈ Finset.Ico 1 n, v.coeff (n - l : ℕ) * v.coeff l := by
  rw [sq, coeff_mul]
  let S : Finset ℤ := (Finset.Ico 1 n).map ⟨Nat.cast, Nat.cast_injective⟩
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hlpos : ((l : ℕ) : ℤ) ∈ Set.Ioi (0 : ℤ) := by simp; omega
    have hsub : (n : ℤ) - (l : ℤ) = ((n - l : ℕ) : ℤ) := by omega
    have hnlpos : ((n - l : ℕ) : ℤ) ∈ Set.Ioi (0 : ℤ) := by simp; omega
    simp only [Function.Embedding.coeFn_mk, coeff_indicator, hsub]
    rw [Set.indicator_of_mem (s := Set.Ioi 0) hnlpos,
      Set.indicator_of_mem (s := Set.Ioi 0) hlpos]
  · intro m hm
    by_contra hne
    simp only [coeff_indicator] at hne
    have hm1 : 0 < m := by
      by_contra hle
      have hm' : m ∉ Set.Ioi (0 : ℤ) := hle
      exact hne (by rw [Set.indicator_of_notMem (s := Set.Ioi 0) hm', mul_zero])
    have hm2 : 0 < (n : ℤ) - m := by
      by_contra hle
      have hm' : (n : ℤ) - m ∉ Set.Ioi (0 : ℤ) := hle
      exact hne (by rw [Set.indicator_of_notMem (s := Set.Ioi 0) hm', zero_mul])
    lift m to ℕ using hm1.le
    refine hm (Finset.mem_map.2 ⟨m, Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩)

end

variable (T : ℝ) [hT : Fact (0 < T)]

/-- **Constantin--Lax--Majda / Hardy quadratic cancellation.** For `s > 1 / 2` and `s + 1 ≤ t`,
the product `(∂_x (𝓗 u)) * (∂_x u)` in the Banach algebra `CircleSobolev s ℂ` decomposes into pure
positive-frequency and pure negative-frequency squares:
`(𝓗 u)_x * u_x = -i • (P_{>0} u_x)^2 + i • (P_{<0} u_x)^2`. -/
theorem derivative_hilbertTransform_mul_derivative (s : ℝ) [Fact (1 / 2 < s)] (h : s + 1 ≤ t)
    (u : CircleSobolev t ℂ) :
    derivative T h (hilbertTransform u) * derivative T h u =
      (-Complex.I) • (indicator (Set.Ioi 0) (derivative T h u)) ^ 2 +
        Complex.I • (indicator (Set.Iio 0) (derivative T h u)) ^ 2 := by
  set v := derivative T h u
  have hv0 : v.coeff 0 = 0 := by simp [v]
  set vp := indicator (Set.Ioi 0) v
  set vm := indicator (Set.Iio 0) v
  have hv : v = vp + vm := (indicator_Ioi_add_indicator_Iio_of_coeff_zero hv0).symm
  rw [derivative_hilbertTransform, hilbertTransform_apply]
  change ((-Complex.I) • vp + Complex.I • vm) * v = (-Complex.I) • vp ^ 2 + Complex.I • vm ^ 2
  rw [hv, Algebra.smul_def (-Complex.I), Algebra.smul_def (-Complex.I),
    Algebra.smul_def Complex.I, Algebra.smul_def Complex.I, map_neg]
  ring

/-- The zero Fourier mode of `(∂_x (𝓗 u)) * (∂_x u)` vanishes identically. -/
theorem coeff_derivative_hilbertTransform_mul_derivative_zero (s : ℝ) [Fact (1 / 2 < s)]
    (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) :
    (derivative T h (hilbertTransform u) * derivative T h u).coeff 0 = 0 := by
  rw [derivative_hilbertTransform_mul_derivative]
  simp [coeff_sq_indicator_Ioi_of_nonpos _ le_rfl, coeff_sq_indicator_Iio_of_nonneg _ le_rfl]

/-- Explicit nonnegative Fourier mode formula (`n : ℕ`) for `(∂_x (𝓗 u)) * (∂_x u)` on
`AddCircle T`:
mode `n` equals `i * (2π / T)^2 * ∑ l ∈ Ico 1 n, l * u_l * (n - l) * u_{n - l}`. -/
theorem coeff_derivative_hilbertTransform_mul_derivative_natCast (s : ℝ) [Fact (1 / 2 < s)]
    (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) (n : ℕ) :
    (derivative T h (hilbertTransform u) * derivative T h u).coeff n =
      Complex.I * (2 * Real.pi / T : ℂ) ^ 2 *
        ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * u.coeff l * ((n - l : ℕ) : ℂ) * u.coeff (n - l : ℕ) := by
  rw [derivative_hilbertTransform_mul_derivative]
  simp only [coeff_add, coeff_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coeff_sq_indicator_Iio_of_nonneg _ (Nat.cast_nonneg n), mul_zero, add_zero,
    coeff_sq_indicator_Ioi_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [coeff_derivative, smul_eq_mul, Int.cast_natCast, div_eq_mul_inv]
  linear_combination -Complex.I * (2 * (Real.pi : ℂ) * (T : ℂ)⁻¹) ^ 2 * (l : ℂ) *
    ((n - l : ℕ) : ℂ) * u.coeff l * u.coeff (n - l : ℕ) * Complex.I_sq

/-- Explicit nonpositive Fourier mode formula (`-n` for `n : ℕ`) for `(∂_x (𝓗 u)) * (∂_x u)` on
`AddCircle T`:
mode `-n` equals `-i * (2π / T)^2 * ∑ l ∈ Ico 1 n, l * u_{-l} * (n - l) * u_{-(n - l)}`. -/
theorem coeff_derivative_hilbertTransform_mul_derivative_neg_natCast (s : ℝ) [Fact (1 / 2 < s)]
    (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) (n : ℕ) :
    (derivative T h (hilbertTransform u) * derivative T h u).coeff (-(n : ℤ)) =
      -Complex.I * (2 * Real.pi / T : ℂ) ^ 2 *
        ∑ l ∈ Finset.Ico 1 n,
          (l : ℂ) * u.coeff (-l) * ((n - l : ℕ) : ℂ) * u.coeff (-((n - l : ℕ) : ℤ)) := by
  have href :
      reflect (derivative T h (hilbertTransform u) * derivative T h u) =
        -(derivative T h (hilbertTransform (reflect u)) * derivative T h (reflect u)) := by
    rw [reflect_mul, reflect_derivative, reflect_hilbertTransform, map_neg, neg_neg,
      reflect_derivative, mul_neg]
  have hn := congrArg (fun w : CircleSobolev s ℂ ↦ w.coeff n) href
  simp only [coeff_reflect, coeff_neg, Pi.neg_apply] at hn
  rw [hn, coeff_derivative_hilbertTransform_mul_derivative_natCast]
  simp only [coeff_reflect]
  ring

end QuadraticCancellation

section QuadraticCancellationTwoPi

variable {s t : ℝ}

local instance instFactTwoPiPosHilbertTransform : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Specialization of `coeff_derivative_hilbertTransform_mul_derivative_natCast` to `T = 2π`. -/
theorem coeff_derivative_hilbertTransform_mul_derivative_two_pi_natCast (s : ℝ) [Fact (1 / 2 < s)]
    (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) (n : ℕ) :
    (derivative (2 * Real.pi) h (hilbertTransform u) * derivative (2 * Real.pi) h u).coeff n =
      Complex.I * ∑ l ∈ Finset.Ico 1 n,
        (l : ℂ) * u.coeff l * ((n - l : ℕ) : ℂ) * u.coeff (n - l : ℕ) := by
  rw [coeff_derivative_hilbertTransform_mul_derivative_natCast]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  rw [div_self h2pi, one_pow, mul_one]

/-- Specialization of `coeff_derivative_hilbertTransform_mul_derivative_neg_natCast` to `T = 2π`. -/
theorem coeff_derivative_hilbertTransform_mul_derivative_two_pi_neg_natCast
    (s : ℝ) [Fact (1 / 2 < s)] (h : s + 1 ≤ t) (u : CircleSobolev t ℂ) (n : ℕ) :
    (derivative (2 * Real.pi) h (hilbertTransform u) *
        derivative (2 * Real.pi) h u).coeff (-(n : ℤ)) =
      -Complex.I * ∑ l ∈ Finset.Ico 1 n,
        (l : ℂ) * u.coeff (-l) * ((n - l : ℕ) : ℂ) * u.coeff (-((n - l : ℕ) : ℤ)) := by
  rw [coeff_derivative_hilbertTransform_mul_derivative_neg_natCast]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  rw [div_self h2pi, one_pow, mul_one]

end QuadraticCancellationTwoPi

end TauCeti.CircleSobolev
