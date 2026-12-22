module

public import PaperLib.NumberTheory.Multiplicative.Random.Models
public import PaperLib.NumberTheory.SmoothNumbers.Rankin

/-!
# Smooth Partial Sums, Prime Filtrations, and Conditional Expectations

Greatest prime factor $P(n)$, partial sums $M_f(x)$ and smooth partial sums $\Psi_f(u, y)$,
$\Psi_f'(u, y)$, prime $\sigma$-algebra filtrations $\mathcal{F}_y$ and $\mathcal{F}_{p^-}$,
independence of $f(p)$ from $\mathcal{F}_{p^-}$, and the $(\mathcal{F}_y)$-martingale property of
smooth partial sums $\Psi_f(z, y)$ for Steinhaus and Rademacher random multiplicative functions.

## Main declarations

- `RandomMultiplicative.largestPrimeFactor`: greatest prime factor $P(n)$ with $P(0) = P(1) = 1$.
- `RandomMultiplicative.partialSum`, `RandomMultiplicative.smoothSum`,
  `RandomMultiplicative.strictSmoothSum`: partial sums $M_f(x)$ and smooth partial sums
  $\Psi_f(u, y)$, $\Psi_f'(u, y)$.
- `RandomMultiplicative.primeSigma`, `RandomMultiplicative.strictPrimeSigma`: prime
  $\sigma$-algebra filtrations $\mathcal{F}_y = \sigma(f(p) : p \le y)$ and
  $\mathcal{F}_{p^-} = \sigma(f(q) : q < p)$.
- `RandomMultiplicative.IsRandomMultiplicative.indep_comap_prime_strictPrimeSigma`,
  `RandomMultiplicative.IsRandomMultiplicative.condExp_comp_prime_strictPrimeSigma`,
  `RandomMultiplicative.IsRandomMultiplicative.condExp_smoothSum_prime_strictPrimeSigma`,
  `RandomMultiplicative.IsRandomMultiplicative.condExp_smoothSum_primeSigma`: prime independence
  and conditional expectation / martingale identities.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set

namespace RandomMultiplicative

/-! ### 1. Greatest Prime Factor, Partial Sums, and Smooth Partial Sums -/

section SmoothPartialSums

/-- Greatest prime factor $P(n)$ with convention $P(0) = P(1) = 1$ and
$P(n) = n.\mathrm{maxPrimeFac}$ for $n \ge 2$. -/
def largestPrimeFactor (n : ℕ) : ℕ := if n ≤ 1 then 1 else n.maxPrimeFac

theorem largestPrimeFactor_def (n : ℕ) :
    largestPrimeFactor n = if n ≤ 1 then 1 else n.maxPrimeFac := by rfl

@[simp] theorem largestPrimeFactor_zero : largestPrimeFactor 0 = 1 := by rfl

@[simp] theorem largestPrimeFactor_one : largestPrimeFactor 1 = 1 := by rfl

/-- For `n ≥ 1`, `largestPrimeFactor n = n.maxPrimeFac`. -/
theorem largestPrimeFactor_eq_maxPrimeFac_of_pos {n : ℕ} (hn : 1 ≤ n) :
    largestPrimeFactor n = n.maxPrimeFac := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · simp [largestPrimeFactor_def, show ¬ n ≤ 1 by omega]

/-- For `n ≥ 2`, `largestPrimeFactor n = n.maxPrimeFac`. -/
theorem largestPrimeFactor_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    largestPrimeFactor n = n.maxPrimeFac :=
  largestPrimeFactor_eq_maxPrimeFac_of_pos (by omega)

/-- For `n ≥ 2`, `largestPrimeFactor n` is a prime number. -/
theorem prime_largestPrimeFactor {n : ℕ} (hn : 2 ≤ n) : (largestPrimeFactor n).Prime := by
  rw [largestPrimeFactor_of_two_le hn]; exact Nat.prime_maxPrimeFac_of_one_lt (by omega)

/-- Lower bound `1 ≤ largestPrimeFactor n` for every natural number `n`. -/
theorem one_le_largestPrimeFactor (n : ℕ) : 1 ≤ largestPrimeFactor n := by
  by_cases hn : n ≤ 1
  · simp [largestPrimeFactor_def, hn]
  · exact (prime_largestPrimeFactor (by omega)).one_le

/-- Divisibility `largestPrimeFactor n ∣ n` for every natural number `n`. -/
theorem largestPrimeFactor_dvd (n : ℕ) : largestPrimeFactor n ∣ n := by
  by_cases hn : n ≤ 1
  · simp [largestPrimeFactor_def, hn]
  · rw [largestPrimeFactor_of_two_le (by omega)]; exact Nat.maxPrimeFac_dvd

@[simp] theorem largestPrimeFactor_prime {p : ℕ} (hp : p.Prime) : largestPrimeFactor p = p := by
  rw [largestPrimeFactor_of_two_le hp.two_le, hp.maxPrimeFac_eq_self]

/-- Every prime divisor `p ∣ n` of `n ≠ 0` satisfies `p ≤ largestPrimeFactor n`. -/
theorem prime_le_largestPrimeFactor {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hdvd : p ∣ n) :
    p ≤ largestPrimeFactor n := by
  rw [largestPrimeFactor_eq_maxPrimeFac_of_pos (Nat.pos_of_ne_zero hn)]
  exact Nat.le_maxPrimeFac hn hp hdvd

/-- For `y ≥ 1`, filtering `Finset.Icc 1 ⌊u⌋₊` by `(largestPrimeFactor n : ℝ) ≤ y` coincides with
`Nat.smoothUpToReal u y`. -/
theorem filter_largestPrimeFactor_le_eq_smoothUpToReal (u : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y) =
      Nat.smoothUpToReal u y := by
  ext n; rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_smoothUpToReal_iff_maxPrimeFac_le hy]
  refine ⟨fun ⟨⟨hn1, hnu⟩, hle⟩ ↦ ?_, fun ⟨hn1, hnx, hle⟩ ↦ ?_⟩
  · have hu0 : 0 ≤ u := by
      by_contra hneg; rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hnu; omega
    rw [largestPrimeFactor_eq_maxPrimeFac_of_pos hn1] at hle
    exact ⟨hn1, (Nat.cast_le.mpr hnu).trans (Nat.floor_le hu0), hle⟩
  · rw [largestPrimeFactor_eq_maxPrimeFac_of_pos hn1]; exact ⟨⟨hn1, Nat.le_floor hnx⟩, hle⟩

variable {Ω : Type*}

/-- Partial sum $M_f(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} f(n)$. -/
def partialSum (f : ℕ → Ω → ℂ) (x : ℝ) (ω : Ω) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω

theorem partialSum_def (f : ℕ → Ω → ℂ) (x : ℝ) (ω : Ω) :
    partialSum f x ω = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω := by rfl

@[simp, grind =] theorem partialSum_apply (f : ℕ → Ω → ℂ) (x : ℝ) (ω : Ω) :
    partialSum f x ω = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω := by rfl

/-- Smooth partial sum
$\Psi_f(u, y) = \sum_{1 \le n \le \lfloor u \rfloor_+,\, P(n) \le y} f(n)$. -/
def smoothSum (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y), f n ω

theorem smoothSum_def (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    smoothSum f u y ω =
      ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y), f n ω := by rfl

@[simp, grind =] theorem smoothSum_apply (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    smoothSum f u y ω =
      ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ y), f n ω := by rfl

/-- Strict smooth partial sum
$\Psi_f'(u, y) = \sum_{1 \le n \le \lfloor u \rfloor_+,\, P(n) < y} f(n)$. -/
def strictSmoothSum (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) < y), f n ω

theorem strictSmoothSum_def (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    strictSmoothSum f u y ω =
      ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) < y), f n ω := by rfl

@[simp, grind =] theorem strictSmoothSum_apply (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    strictSmoothSum f u y ω =
      ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) < y), f n ω := by rfl

/-- When `x < 1`, `partialSum f x ω = 0`. -/
theorem partialSum_of_lt_one (f : ℕ → Ω → ℂ) {x : ℝ} (hx : x < 1) (ω : Ω) :
    partialSum f x ω = 0 := by simp [Nat.floor_eq_zero.mpr hx]

/-- When `u < 1`, `smoothSum f u y ω = 0`. -/
theorem smoothSum_of_lt_one (f : ℕ → Ω → ℂ) {u : ℝ} (hu : u < 1) (y : ℝ) (ω : Ω) :
    smoothSum f u y ω = 0 := by simp [Nat.floor_eq_zero.mpr hu]

/-- When `u < 1`, `strictSmoothSum f u y ω = 0`. -/
theorem strictSmoothSum_of_lt_one (f : ℕ → Ω → ℂ) {u : ℝ} (hu : u < 1) (y : ℝ) (ω : Ω) :
    strictSmoothSum f u y ω = 0 := by simp [Nat.floor_eq_zero.mpr hu]

/-- When `y ≤ 1`, `strictSmoothSum f u y ω = 0`. -/
theorem strictSmoothSum_of_le_one (f : ℕ → Ω → ℂ) (u : ℝ) {y : ℝ} (hy : y ≤ 1) (ω : Ω) :
    strictSmoothSum f u y ω = 0 :=
  Finset.sum_eq_zero fun n hn ↦ by
    linarith [(Finset.mem_filter.mp hn).2,
      Nat.one_le_cast (α := ℝ).mpr (one_le_largestPrimeFactor n)]

/-- Bridge from `smoothSum f u y` to `Nat.smoothUpToReal u y` for `1 ≤ y`. -/
theorem smoothSum_eq_sum_smoothUpToReal (f : ℕ → Ω → ℂ) (u : ℝ) {y : ℝ} (hy : 1 ≤ y) (ω : Ω) :
    smoothSum f u y ω = ∑ n ∈ Nat.smoothUpToReal u y, f n ω := by
  rw [smoothSum_def, filter_largestPrimeFactor_le_eq_smoothUpToReal u hy]

/-- Step constancy of `partialSum` in `x`: `partialSum f x ω = partialSum f (⌊x⌋₊ : ℝ) ω`. -/
theorem partialSum_eq_floor (f : ℕ → Ω → ℂ) (x : ℝ) (ω : Ω) :
    partialSum f x ω = partialSum f (⌊x⌋₊ : ℝ) ω := by simp

/-- Step constancy of `partialSum` on `[N, N + 1)` for `N : ℕ`. -/
theorem partialSum_eq_nat_of_mem_Ico (f : ℕ → Ω → ℂ) {N : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (N : ℝ) ((N : ℝ) + 1)) (ω : Ω) :
    partialSum f x ω = partialSum f (N : ℝ) ω := by
  simp [(Nat.floor_eq_iff ((Nat.cast_nonneg N).trans hx.1)).mpr hx]

/-- Step constancy of `smoothSum` in `u`: `smoothSum f u y ω = smoothSum f (⌊u⌋₊ : ℝ) y ω`. -/
theorem smoothSum_eq_floor_left (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    smoothSum f u y ω = smoothSum f (⌊u⌋₊ : ℝ) y ω := by simp

/-- Step constancy of `smoothSum` on `u ∈ [N, N + 1)` for `N : ℕ`. -/
theorem smoothSum_eq_nat_of_mem_Ico (f : ℕ → Ω → ℂ) {N : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ico (N : ℝ) ((N : ℝ) + 1)) (y : ℝ) (ω : Ω) :
    smoothSum f u y ω = smoothSum f (N : ℝ) y ω := by
  simp [(Nat.floor_eq_iff ((Nat.cast_nonneg N).trans hu.1)).mpr hu]

/-- Step constancy of `strictSmoothSum` in `u`:
`strictSmoothSum f u y ω = strictSmoothSum f (⌊u⌋₊ : ℝ) y ω`. -/
theorem strictSmoothSum_eq_floor_left (f : ℕ → Ω → ℂ) (u y : ℝ) (ω : Ω) :
    strictSmoothSum f u y ω = strictSmoothSum f (⌊u⌋₊ : ℝ) y ω := by simp

/-- Step constancy of `smoothSum` in `y`: for `0 ≤ y` (in particular `1 ≤ y`),
`smoothSum f u y ω = smoothSum f u (⌊y⌋₊ : ℝ) ω`. -/
theorem smoothSum_eq_floor_right (f : ℕ → Ω → ℂ) (u : ℝ) {y : ℝ} (hy : 0 ≤ y) (ω : Ω) :
    smoothSum f u y ω = smoothSum f u (⌊y⌋₊ : ℝ) ω := by
  rw [smoothSum_def, smoothSum_def]; congr 1; ext n; simp only [Finset.mem_filter, Nat.cast_le]
  exact and_congr_right fun _ ↦ ⟨Nat.le_floor, fun h ↦ (Nat.cast_le.mpr h).trans (Nat.floor_le hy)⟩

/-- Step constancy of `smoothSum` in `y` across prime-free intervals `(y₁, y₂]` for `1 ≤ y₁`. -/
theorem smoothSum_eq_of_no_prime (f : ℕ → Ω → ℂ) (u : ℝ) {y₁ y₂ : ℝ} (hy₁ : 1 ≤ y₁)
    (hy₁₂ : y₁ ≤ y₂) (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) (ω : Ω) :
    smoothSum f u y₁ ω = smoothSum f u y₂ ω := by
  rw [smoothSum_def, smoothSum_def]; congr 1; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨hn1, _⟩ ↦ ⟨fun h ↦ h.trans hy₁₂, fun h ↦ ?_⟩
  by_cases hn2 : 2 ≤ n
  · by_contra hgt; push Not at hgt
    exact absurd h (not_le_of_gt (hno _ (prime_largestPrimeFactor hn2) hgt))
  · rw [show n = 1 by omega]; simpa using hy₁

/-- For `p ≥ 2` and `u_p ∈ [1, p)` with no primes in `(u_p, p)`,
`strictSmoothSum f z (p : ℝ) ω = smoothSum f z u_p ω`. -/
theorem strictSmoothSum_nat_eq_smoothSum_of_no_prime (f : ℕ → Ω → ℂ) (z : ℝ) {p : ℕ} {u_p : ℝ}
    (hu1 : 1 ≤ u_p) (hup : u_p < (p : ℝ))
    (hno : ∀ q : ℕ, q.Prime → u_p < (q : ℝ) → (p : ℝ) ≤ (q : ℝ)) (ω : Ω) :
    strictSmoothSum f z (p : ℝ) ω = smoothSum f z u_p ω := by
  rw [strictSmoothSum_def, smoothSum_def]; congr 1; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨hn1, _⟩ ↦ ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt hup⟩
  by_cases hn2 : 2 ≤ n
  · by_contra hgt; push Not at hgt
    exact absurd hlt (not_lt_of_ge (hno _ (prime_largestPrimeFactor hn2) hgt))
  · rw [show n = 1 by omega]; simpa using hu1

end SmoothPartialSums

/-! ### 2. Prime Filtrations, Independence, and Conditional Expectations -/

section PrimeFiltrations

private lemma measurable_const_aux {Ω : Type*} [MeasurableSpace Ω] (c : ℂ) :
    Measurable (fun _ : Ω ↦ c) := measurable_const

private lemma measurable_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (g : ι → Ω → ℂ) (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, g i ω) := Finset.measurable_sum s hg

private lemma measurable_prod_aux {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (g : ι → Ω → ℂ) (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun ω ↦ ∏ i ∈ s, g i ω) := Finset.measurable_prod s hg

variable {Ω : Type*}

/-- Prime $\sigma$-algebra $\mathcal{F}_y = \sigma(f(p) : p \le y)$. -/
@[instance_reducible]
def primeSigma (f : ℕ → Ω → ℂ) (y : ℝ) : MeasurableSpace Ω :=
  ⨆ (p : ℕ) (_ : p.Prime) (_ : (p : ℝ) ≤ y), MeasurableSpace.comap (f p) inferInstance

theorem primeSigma_def (f : ℕ → Ω → ℂ) (y : ℝ) :
    primeSigma f y =
      ⨆ (p : ℕ) (_ : p.Prime) (_ : (p : ℝ) ≤ y), MeasurableSpace.comap (f p) inferInstance := by
  rfl

/-- Strict prime $\sigma$-algebra $\mathcal{F}_{p^-} = \sigma(f(q) : q < p)$. -/
@[instance_reducible]
def strictPrimeSigma (f : ℕ → Ω → ℂ) (p : ℕ) : MeasurableSpace Ω :=
  ⨆ (q : ℕ) (_ : q.Prime) (_ : q < p), MeasurableSpace.comap (f q) inferInstance

theorem strictPrimeSigma_def (f : ℕ → Ω → ℂ) (p : ℕ) :
    strictPrimeSigma f p =
      ⨆ (q : ℕ) (_ : q.Prime) (_ : q < p), MeasurableSpace.comap (f q) inferInstance := by rfl

/-- Inclusion `primeSigma f y ≤ mΩ` whenever all `f n` are `mΩ`-measurable. -/
theorem primeSigma_le [mΩ : MeasurableSpace Ω] {f : ℕ → Ω → ℂ} (hf : ∀ n, Measurable (f n))
    (y : ℝ) : primeSigma f y ≤ mΩ :=
  iSup_le fun p ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ (hf p).comap_le

/-- Inclusion `strictPrimeSigma f p ≤ mΩ` whenever all `f n` are `mΩ`-measurable. -/
theorem strictPrimeSigma_le [mΩ : MeasurableSpace Ω] {f : ℕ → Ω → ℂ} (hf : ∀ n, Measurable (f n))
    (p : ℕ) : strictPrimeSigma f p ≤ mΩ :=
  iSup_le fun q ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ (hf q).comap_le

/-- Monotonicity of `primeSigma f y` in `y`. -/
theorem primeSigma_mono (f : ℕ → Ω → ℂ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    primeSigma f y₁ ≤ primeSigma f y₂ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨h.trans hy, le_rfl⟩

/-- Monotonicity of `strictPrimeSigma f p` in `p`. -/
theorem strictPrimeSigma_mono (f : ℕ → Ω → ℂ) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    strictPrimeSigma f p₁ ≤ strictPrimeSigma f p₂ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨lt_of_lt_of_le h hp, le_rfl⟩

/-- Inclusion `strictPrimeSigma f p ≤ primeSigma f (p : ℝ)`. -/
theorem strictPrimeSigma_le_primeSigma (f : ℕ → Ω → ℂ) (p : ℕ) :
    strictPrimeSigma f p ≤ primeSigma f (p : ℝ) :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono' fun h ↦ ⟨Nat.cast_le.mpr h.le, le_rfl⟩

/-- Identification `strictPrimeSigma f p = primeSigma f ((p - 1 : ℕ) : ℝ)` for `p ≥ 1`. -/
theorem strictPrimeSigma_eq_primeSigma_pred (f : ℕ → Ω → ℂ) {p : ℕ} (hp : 1 ≤ p) :
    strictPrimeSigma f p = primeSigma f ((p - 1 : ℕ) : ℝ) :=
  le_antisymm
    (iSup_le fun q ↦ iSup_le fun hq ↦ iSup_le fun hqp ↦
      le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le (Nat.cast_le.mpr (by omega)) le_rfl)))
    (iSup_le fun q ↦ iSup_le fun hq ↦ iSup_le fun hle ↦
      le_iSup_of_le q (le_iSup_of_le hq
        (le_iSup_of_le (by have := Nat.cast_le.mp hle; omega) le_rfl)))

/-- Triviality `primeSigma f y = ⊥` when `y < 2`. -/
theorem primeSigma_of_lt_two (f : ℕ → Ω → ℂ) {y : ℝ} (hy : y < 2) : primeSigma f y = ⊥ := by
  rw [primeSigma_def, eq_bot_iff]
  exact iSup_le fun _ ↦ iSup_le fun hp ↦ iSup_le fun _ ↦ by
    linarith [Nat.ofNat_le_cast (α := ℝ).mpr hp.two_le]

/-- Triviality `strictPrimeSigma f p = ⊥` when `p ≤ 2`. -/
theorem strictPrimeSigma_of_le_two (f : ℕ → Ω → ℂ) {p : ℕ} (hp : p ≤ 2) :
    strictPrimeSigma f p = ⊥ := by
  rw [strictPrimeSigma_def, eq_bot_iff]
  exact iSup_le fun _ ↦ iSup_le fun hq ↦ iSup_le fun _ ↦ by have := hq.two_le; omega

/-- Step constancy of `primeSigma f y` across prime-free intervals `(y₁, y₂]`. -/
theorem primeSigma_eq_of_no_prime (f : ℕ → Ω → ℂ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂)
    (hno : ∀ p : ℕ, p.Prime → y₁ < (p : ℝ) → y₂ < (p : ℝ)) :
    primeSigma f y₁ = primeSigma f y₂ := by
  refine le_antisymm (primeSigma_mono f hy)
    (iSup_le fun p ↦ iSup_le fun hp ↦ iSup_le fun hpy₂ ↦ ?_)
  have hpy₁ : (p : ℝ) ≤ y₁ := by
    by_contra hgt; push Not at hgt; exact absurd hpy₂ (not_le_of_gt (hno p hp hgt))
  exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le hpy₁ le_rfl))

/-- For prime `p`, `primeSigma f (p : ℝ) = strictPrimeSigma f p ⊔ comap (f p)`. -/
theorem primeSigma_prime_eq_sup (f : ℕ → Ω → ℂ) {p : ℕ} (hp : p.Prime) :
    primeSigma f (p : ℝ) = strictPrimeSigma f p ⊔ MeasurableSpace.comap (f p) inferInstance := by
  refine le_antisymm ?_ (sup_le (strictPrimeSigma_le_primeSigma f p)
    (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le le_rfl le_rfl))))
  refine iSup_le fun q ↦ iSup_le fun hq ↦ iSup_le fun hqp ↦ ?_
  rcases eq_or_lt_of_le (Nat.cast_le.mp hqp) with rfl | hlt
  · exact le_sup_right
  · exact le_sup_of_le_left (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hlt le_rfl)))

/-- Measurability of `f p` with respect to `primeSigma f y` when `p` is prime and `(p : ℝ) ≤ y`. -/
theorem measurable_prime_primeSigma {f : ℕ → Ω → ℂ} {p : ℕ} {y : ℝ} (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) : Measurable[primeSigma f y] (f p) :=
  Measurable.of_comap_le (le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le hpy le_rfl)))

/-- Measurability of `f q` with respect to `strictPrimeSigma f p` when `q` is prime and `q < p`. -/
theorem measurable_prime_strictPrimeSigma {f : ℕ → Ω → ℂ} {q p : ℕ} (hq : q.Prime) (hqp : q < p) :
    Measurable[strictPrimeSigma f p] (f q) :=
  Measurable.of_comap_le (le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le hqp le_rfl)))

section RandomMultFiltration
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

/-- In either model, `f n` is `primeSigma f y`-measurable whenever
`(largestPrimeFactor n : ℝ) ≤ y`. -/
theorem IsRandomMultiplicative.measurable_primeSigma_of_largestPrimeFactor_le
    (hf : IsRandomMultiplicative μ f) {n : ℕ} {y : ℝ} (hny : (largestPrimeFactor n : ℝ) ≤ y) :
    Measurable[primeSigma f y] (f n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [show f 0 = fun _ ↦ 0 from funext hf.apply_zero]
    exact @measurable_const_aux Ω (primeSigma f y) 0
  · rcases isRandomMultiplicative_iff.mp hf with hS | hR
    · rw [show f n = fun ω ↦ ∏ p ∈ n.primeFactors, f p ω ^ n.factorization p from
        funext (hS.eq_prod_primeFactors hn0)]
      refine @measurable_prod_aux Ω ℕ (primeSigma f y) n.primeFactors _ fun p hp ↦ ?_
      have hp_p := Nat.prime_of_mem_primeFactors hp
      exact (measurable_prime_primeSigma hp_p
        ((Nat.cast_le.mpr (prime_le_largestPrimeFactor hp_p hn0
          (Nat.dvd_of_mem_primeFactors hp))).trans hny)).pow_const _
    · by_cases hsq : Squarefree n
      · rw [show f n = fun ω ↦ ∏ p ∈ n.primeFactors, f p ω from
          funext (hR.eq_prod_primeFactors_of_squarefree hsq)]
        refine @measurable_prod_aux Ω ℕ (primeSigma f y) n.primeFactors _ fun p hp ↦ ?_
        have hp_p := Nat.prime_of_mem_primeFactors hp
        exact measurable_prime_primeSigma hp_p
          ((Nat.cast_le.mpr (prime_le_largestPrimeFactor hp_p hn0
            (Nat.dvd_of_mem_primeFactors hp))).trans hny)
      · rw [show f n = fun _ ↦ 0 from funext (hR.apply_of_not_squarefree hsq)]
        exact @measurable_const_aux Ω (primeSigma f y) 0

/-- In either model, `f n` is `strictPrimeSigma f p`-measurable whenever
`(largestPrimeFactor n : ℝ) < (p : ℝ)`. -/
theorem IsRandomMultiplicative.measurable_strictPrimeSigma_of_largestPrimeFactor_lt
    (hf : IsRandomMultiplicative μ f) {n p : ℕ} (hnp : (largestPrimeFactor n : ℝ) < (p : ℝ)) :
    Measurable[strictPrimeSigma f p] (f n) := by
  have hlt_nat : largestPrimeFactor n < p := Nat.cast_lt.mp hnp
  rw [strictPrimeSigma_eq_primeSigma_pred f (by have := one_le_largestPrimeFactor n; omega)]
  exact hf.measurable_primeSigma_of_largestPrimeFactor_le (Nat.cast_le.mpr (by omega))

/-- `smoothSum f u y` is `primeSigma f y`-measurable in either model. -/
theorem IsRandomMultiplicative.measurable_smoothSum_primeSigma
    (hf : IsRandomMultiplicative μ f) (u y : ℝ) :
    Measurable[primeSigma f y] (smoothSum f u y) :=
  @measurable_sum_aux Ω ℕ (primeSigma f y) _ f fun _ hn ↦
    hf.measurable_primeSigma_of_largestPrimeFactor_le (Finset.mem_filter.mp hn).2

/-- `strictSmoothSum f u (p : ℝ)` is `strictPrimeSigma f p`-measurable in either model. -/
theorem IsRandomMultiplicative.measurable_strictSmoothSum_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) (u : ℝ) (p : ℕ) :
    Measurable[strictPrimeSigma f p] (strictSmoothSum f u (p : ℝ)) :=
  @measurable_sum_aux Ω ℕ (strictPrimeSigma f p) _ f fun _ hn ↦
    hf.measurable_strictPrimeSigma_of_largestPrimeFactor_lt (Finset.mem_filter.mp hn).2

/-- **Prime independence from $\mathcal{F}_{p^-}$:** for every prime $p$, `comap (f p)` is
independent of `strictPrimeSigma f p` under $\mu$. -/
theorem IsRandomMultiplicative.indep_comap_prime_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) :
    Indep (MeasurableSpace.comap (f p) inferInstance) (strictPrimeSigma f p) μ := by
  let ι := {q : ℕ // q.Prime}
  let m : ι → MeasurableSpace Ω := fun q ↦ MeasurableSpace.comap (f q.val) inferInstance
  have hm_indep : iIndep m μ := by
    have h := hf.iIndepFun_prime; rwa [iIndepFun_iff_iIndep] at h
  let S : Set ι := {⟨p, hp⟩}
  let T : Set ι := {q : ι | q.val < p}
  have hind := indep_iSup_of_disjoint (fun q ↦ (hf.measurable q.val).comap_le) hm_indep
    (by rw [Set.disjoint_singleton_left]; simp [T] : Disjoint S T)
  have hS : (⨆ q ∈ S, m q) = MeasurableSpace.comap (f p) inferInstance := by simp [S, m]
  have hT : (⨆ q ∈ T, m q) = strictPrimeSigma f p :=
    le_antisymm
      (iSup_le fun q ↦ iSup_le fun hqT ↦
        le_iSup_of_le q.val (le_iSup_of_le q.property (le_iSup_of_le hqT le_rfl)))
      (iSup_le fun q ↦ iSup_le fun hq ↦ iSup_le fun hqp ↦
        le_iSup_of_le ⟨q, hq⟩ (le_iSup_of_le hqp le_rfl))
  rwa [hS, hT] at hind

/-- **General conditional expectation formula wrt $\mathcal{F}_{p^-}$:** for every prime $p$,
Banach space $E$, and strongly measurable $g : \mathbb{C} \to E$,
$\mathbb{E}[g(f(p)) \mid \mathcal{F}_{p^-}] = \mathbb{E}[g(f(p))]$ almost everywhere. -/
theorem IsRandomMultiplicative.condExp_comp_prime_strictPrimeSigma
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) {g : ℂ → E}
    (hg : StronglyMeasurable g) :
    μ[fun ω ↦ g (f p ω) | strictPrimeSigma f p] =ᵐ[μ] fun _ ↦ ∫ ω, g (f p ω) ∂μ := by
  have := hf.isProbabilityMeasure
  exact condExp_indep_eq (hf.measurable p).comap_le (strictPrimeSigma_le hf.measurable p)
    (hg.comp_measurable (Measurable.of_comap_le le_rfl))
    (hf.indep_comap_prime_strictPrimeSigma hp)

/-- In the Steinhaus model, $\mathbb{E}[f(p)^k \mid \mathcal{F}_{p^-}] = 0$ a.e. for prime $p$ and
$k \ge 1$. -/
theorem IsSteinhausRandomMult.condExp_prime_pow_strictPrimeSigma
    (hf : IsSteinhausRandomMult μ f) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    μ[fun ω ↦ f p ω ^ k | strictPrimeSigma f p] =ᵐ[μ] 0 := by
  refine (hf.isRandomMultiplicative.condExp_comp_prime_strictPrimeSigma hp
    ((continuous_pow k).stronglyMeasurable)).trans ?_
  rw [hf.integral_prime_pow_eq_zero hp hk]; rfl

/-- In the Rademacher model, $\mathbb{E}[f(p) \mid \mathcal{F}_{p^-}] = 0$ a.e. for prime $p$. -/
theorem IsRademacherRandomMult.condExp_prime_strictPrimeSigma
    (hf : IsRademacherRandomMult μ f) {p : ℕ} (hp : p.Prime) :
    μ[f p | strictPrimeSigma f p] =ᵐ[μ] 0 := by
  refine (hf.isRandomMultiplicative.condExp_comp_prime_strictPrimeSigma (g := fun z ↦ z) hp
    continuous_id.stronglyMeasurable).trans ?_
  rw [hf.integral_prime_eq_zero hp]; rfl

/-- In either model, $\mathbb{E}[f(p) \mid \mathcal{F}_{p^-}] = 0$ a.e. for prime $p$. -/
theorem IsRandomMultiplicative.condExp_prime_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) {p : ℕ} (hp : p.Prime) :
    μ[f p | strictPrimeSigma f p] =ᵐ[μ] 0 :=
  (isRandomMultiplicative_iff.mp hf).elim
    (fun h ↦ by simpa using h.condExp_prime_pow_strictPrimeSigma hp le_rfl)
    (fun h ↦ h.condExp_prime_strictPrimeSigma hp)

private lemma condExp_prime_pow_nat_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    μ[f (p ^ k) | strictPrimeSigma f p] =ᵐ[μ] 0 := by
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · rw [show f (p ^ k) = fun ω ↦ f p ω ^ k from funext (hS.map_pow p k)]
    exact hS.condExp_prime_pow_strictPrimeSigma hp hk
  · rcases eq_or_lt_of_le hk with rfl | hgt
    · simpa using hR.condExp_prime_strictPrimeSigma hp
    · have hnot : ¬ Squarefree (p ^ k) := fun hsq ↦
        hp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using pow_dvd_pow p hgt)))
      rw [show f (p ^ k) = 0 from funext (hR.apply_of_not_squarefree hnot), condExp_zero]

private lemma condExp_of_largestPrimeFactor_eq_prime
    (hf : IsRandomMultiplicative μ f) {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hnp : largestPrimeFactor n = p) :
    μ[f n | strictPrimeSigma f p] =ᵐ[μ] 0 := by
  let k := n.factorization p
  let m := n / p ^ k
  have hdvd : p ∣ n := hnp ▸ largestPrimeFactor_dvd n
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd hn0 hdvd
  have hmul : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [← hmul, h])
  have hp_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
  have hm_lt : (largestPrimeFactor m : ℝ) < (p : ℝ) := by
    by_cases hm2 : 2 ≤ m
    · have hq_dvd_m := largestPrimeFactor_dvd m
      have hq_le : largestPrimeFactor m ≤ p := hnp ▸ prime_le_largestPrimeFactor
        (prime_largestPrimeFactor hm2) hn0 (hq_dvd_m.trans (Dvd.intro_left (p ^ k) hmul))
      exact_mod_cast lt_of_le_of_ne hq_le fun heq ↦ hp_not_dvd (heq ▸ hq_dvd_m)
    · have hm_pos := Nat.pos_of_ne_zero hm0
      rw [show m = 1 by omega, largestPrimeFactor_one, Nat.cast_one]; exact_mod_cast hp.one_lt
  have hfn : f n = fun ω ↦ f (p ^ k) ω * f m ω :=
    funext fun ω ↦ hmul ▸ hf.map_mul_of_coprime hcop ω
  have hm_sm : StronglyMeasurable[strictPrimeSigma f p] (f m) :=
    (hf.measurable_strictPrimeSigma_of_largestPrimeFactor_lt hm_lt).stronglyMeasurable
  have hpull := condExp_bilin_of_aestronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hm_sm.aestronglyMeasurable (hfn ▸ hf.integrable n) (hf.integrable (p ^ k))
  rw [hfn]
  filter_upwards [hpull, condExp_prime_pow_nat_strictPrimeSigma hf hp hk] with ω h1 h2
  simpa [ContinuousLinearMap.mul_apply', h2] using h1

/-- **One-step smooth-sum martingale identity at a prime:** for every real $z$ and prime $p$,
$\mathbb{E}[\Psi_f(z, p) \mid \mathcal{F}_{p^-}] = \Psi_f'(z, p)$ almost everywhere. -/
theorem IsRandomMultiplicative.condExp_smoothSum_prime_strictPrimeSigma
    (hf : IsRandomMultiplicative μ f) (z : ℝ) {p : ℕ} (hp : p.Prime) :
    μ[smoothSum f z (p : ℝ) | strictPrimeSigma f p] =ᵐ[μ] strictSmoothSum f z (p : ℝ) := by
  have := hf.isProbabilityMeasure
  let S_le := (Finset.Icc 1 ⌊z⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) ≤ (p : ℝ))
  let S_lt := (Finset.Icc 1 ⌊z⌋₊).filter (fun n ↦ (largestPrimeFactor n : ℝ) < (p : ℝ))
  let S_eq := (Finset.Icc 1 ⌊z⌋₊).filter (fun n ↦ largestPrimeFactor n = p)
  have hdisj : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_filter]; intro n _ hlt heq; rw [heq] at hlt; exact lt_irrefl _ hlt
  have hunion : S_le = S_lt ∪ S_eq := by
    ext n; simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter, Nat.cast_le,
      Nat.cast_lt]
    exact ⟨fun ⟨hn, hle⟩ ↦ (eq_or_lt_of_le hle).elim
        (fun h ↦ Or.inr ⟨hn, h⟩) (fun h ↦ Or.inl ⟨hn, h⟩),
      fun h ↦ h.elim (fun ⟨hn, hlt⟩ ↦ ⟨hn, hlt.le⟩) (fun ⟨hn, heq⟩ ↦ ⟨hn, heq.le⟩)⟩
  have hsplit : smoothSum f z (p : ℝ) = strictSmoothSum f z (p : ℝ) + ∑ n ∈ S_eq, f n :=
    funext fun ω ↦ by
      rw [Pi.add_apply, Finset.sum_apply]
      change (∑ n ∈ S_le, f n ω) = (∑ n ∈ S_lt, f n ω) + ∑ n ∈ S_eq, f n ω
      rw [hunion, Finset.sum_union hdisj]
  have hint_lt : Integrable (strictSmoothSum f z (p : ℝ)) μ :=
    integrable_finsetSum S_lt fun n _ ↦ hf.integrable n
  have hint_eq : Integrable (∑ n ∈ S_eq, f n) μ :=
    integrable_finsetSum' S_eq fun n _ ↦ hf.integrable n
  rw [hsplit]
  refine (condExp_add hint_lt hint_eq (strictPrimeSigma f p)).trans ?_
  have h1 := condExp_of_stronglyMeasurable (strictPrimeSigma_le hf.measurable p)
    (hf.measurable_strictSmoothSum_strictPrimeSigma z p).stronglyMeasurable hint_lt
  have h2 : μ[∑ n ∈ S_eq, f n | strictPrimeSigma f p] =ᵐ[μ] 0 := by
    refine (condExp_finsetSum (fun n _ ↦ hf.integrable n) (strictPrimeSigma f p)).trans ?_
    have hall : ∀ n ∈ S_eq, μ[f n | strictPrimeSigma f p] =ᵐ[μ] 0 := fun n hn ↦ by
      obtain ⟨hn_mem, hnp⟩ := Finset.mem_filter.mp hn
      exact condExp_of_largestPrimeFactor_eq_prime hf
        (by have := (Finset.mem_Icc.mp hn_mem).1; omega) hp hnp
    have hzero_ae : ∀ s : Finset ℕ, (∀ n ∈ s, μ[f n | strictPrimeSigma f p] =ᵐ[μ] 0) →
        (∑ n ∈ s, μ[f n | strictPrimeSigma f p]) =ᵐ[μ] 0 := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [hs a (Finset.mem_insert_self a s),
          ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)] with ω h1 h2
        simp [h1, h2]
    exact hzero_ae S_eq hall
  rw [h1]; filter_upwards [h2] with ω hω; simp [hω]

/-- **Continuous-time $(\mathcal{F}_y)$-martingale property of smooth partial sums:** for every real
$z$ and $1 \le u \le y$, $\mathbb{E}[\Psi_f(z, y) \mid \mathcal{F}_u] = \Psi_f(z, u)$ almost
everywhere. -/
theorem IsRandomMultiplicative.condExp_smoothSum_primeSigma
    (hf : IsRandomMultiplicative μ f) (z : ℝ) {u y : ℝ} (hu : 1 ≤ u) (huy : u ≤ y) :
    μ[smoothSum f z y | primeSigma f u] =ᵐ[μ] smoothSum f z u := by
  have := hf.isProbabilityMeasure
  have hu_sig : primeSigma f u = primeSigma f (⌊u⌋₊ : ℝ) :=
    (primeSigma_eq_of_no_prime f (Nat.floor_le (by linarith)) fun p _ hlt ↦ by
      have hp_gt : ⌊u⌋₊ < p := Nat.cast_lt.mp hlt
      exact (Nat.lt_floor_add_one u).trans_le
        (by exact_mod_cast (show ⌊u⌋₊ + 1 ≤ p by omega))).symm
  rw [hu_sig, show smoothSum f z y = smoothSum f z (⌊y⌋₊ : ℝ) from
      funext (smoothSum_eq_floor_right f z (by linarith)),
    show smoothSum f z u = smoothSum f z (⌊u⌋₊ : ℝ) from
      funext (smoothSum_eq_floor_right f z (by linarith))]
  set U := ⌊u⌋₊
  have hU1 : 1 ≤ U := Nat.le_floor (by simpa using hu)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.floor_mono huy : U ≤ ⌊y⌋₊)
  rw [hd]; clear hd
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (primeSigma_le hf.measurable _)
      (hf.measurable_smoothSum_primeSigma z (U : ℝ)).stronglyMeasurable
      (integrable_finsetSum _ fun n _ ↦ hf.integrable n))
  | succ d ih =>
    set p := U + (d + 1)
    by_cases hp : p.Prime
    · have hle_sig : primeSigma f (U : ℝ) ≤ strictPrimeSigma f p := by
        rw [strictPrimeSigma_eq_primeSigma_pred f (by omega)]
        exact primeSigma_mono f (Nat.cast_le.mpr (by omega))
      have htower := condExp_condExp_of_le hle_sig (strictPrimeSigma_le hf.measurable p)
        (f := smoothSum f z (p : ℝ)) (μ := μ)
      have hstrict_eq : strictSmoothSum f z (p : ℝ) = smoothSum f z ((U + d : ℕ) : ℝ) :=
        funext (strictSmoothSum_nat_eq_smoothSum_of_no_prime f z
          (by exact_mod_cast (show 1 ≤ U + d by omega))
          (by exact_mod_cast (show U + d < p by omega))
          (fun q _ hq ↦ by
            have := Nat.cast_lt.mp hq; exact_mod_cast (show p ≤ q by omega)))
      refine htower.symm.trans ((condExp_congr_ae
        (hf.condExp_smoothSum_prime_strictPrimeSigma z hp)).trans ?_)
      rw [hstrict_eq]; exact ih
    · have heq : smoothSum f z (p : ℝ) = smoothSum f z ((U + d : ℕ) : ℝ) :=
        (funext (smoothSum_eq_of_no_prime f z (by exact_mod_cast (show 1 ≤ U + d by omega))
          (by exact_mod_cast (show U + d ≤ p by omega))
          (fun q hq hgt ↦ by
            have := Nat.cast_lt.mp hgt
            have : q ≠ p := fun hc ↦ hp (hc ▸ hq)
            exact_mod_cast (show p < q by omega)))).symm
      rw [heq]; exact ih

end RandomMultFiltration
end PrimeFiltrations

end RandomMultiplicative

end

end
