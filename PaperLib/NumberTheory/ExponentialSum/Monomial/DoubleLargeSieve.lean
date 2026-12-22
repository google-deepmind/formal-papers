module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors

/-!
# Monomial Spacing Estimates and the One-Dimensional Double Large Sieve

This module develops unconditional monomial spacing bounds on dyadic integer boxes, the
one-dimensional Bombieri--Iwaniec double large sieve, and power-series variable separation for
small denominator perturbations of trilinear monomial exponential sums:

- The two-variable dyadic monomial spacing finset `CircleMethod.monomialSpacingFinset` and its
  one-variable counterpart `CircleMethod.singleMonomialSpacingFinset`, together with membership
  characterizations, monotonicity in the tolerance $\Delta$, trivial box cardinality bounds, and
  concrete small-parameter evaluations.
- Unconditional $O_{\alpha, \varepsilon}((M N)^\varepsilon (M N + \Delta M^2 N^2))$ spacing bounds
  in the equal-magnitude exponent regimes $(\alpha, -\alpha)$ and $(\alpha, \alpha)$ for
  $\alpha > 0$, the sharp logarithmic bound $32 M N \log(2 M N)$ at $(1, -1, \Delta = 0)$,
  zero-exponent counterexamples showing the necessity of $\alpha \ne 0$ and $\beta \ne 0$ for
  Fouvry--Iwaniec logarithmic spacing bounds, and the $O_\beta(M + \Delta M^2)$ single-monomial
  spacing estimate.
- The one-dimensional Bombieri--Iwaniec double large sieve
  `CircleMethod.exists_doubleLargeSieve_bound`, proved via discrete grid bucketing, exponential
  Taylor-series variable separation, and finite discrete Fourier orthogonality.
- Small-perturbation variable separation
  `CircleMethod.norm_trilinear_perturbed_le_mul_of_unperturbed`
  bounding trilinear monomial exponential sums with denominator $(m^\beta n^\gamma + \delta)$ by
  $\exp(4 \pi 2^\alpha B)$ times a uniform bound for the unperturbed denominator $m^\beta n^\gamma$.

## Main declarations

- `CircleMethod.monomialSpacingFinset`, `CircleMethod.mem_monomialSpacingFinset`,
  `CircleMethod.monomialSpacingFinset_mono_delta`, `CircleMethod.card_monomialSpacingFinset_le`,
  `CircleMethod.monomialSpacingFinset_one_neg_one_one_one_zero`: two-variable monomial spacing
  finset and basic API.
- `CircleMethod.singleMonomialSpacingFinset`, `CircleMethod.mem_singleMonomialSpacingFinset`,
  `CircleMethod.singleMonomialSpacingFinset_mono_delta`,
  `CircleMethod.exists_card_singleMonomialSpacingFinset_le`: one-variable monomial spacing finset
  and unconditional linear-plus-quadratic spacing bound.
- `CircleMethod.exists_card_monomialSpacingFinset_neg_le_rpow`,
  `CircleMethod.exists_card_monomialSpacingFinset_self_le_rpow`,
  `CircleMethod.card_monomialSpacingFinset_one_neg_one_zero_le`: unconditional equal-exponent and
  exact $(1, -1, 0)$ monomial spacing bounds.
- `CircleMethod.not_exists_monomialSpacing_log_bound_zero_left`,
  `CircleMethod.not_exists_monomialSpacing_log_bound_zero_right`: counterexamples refuting
  logarithmic spacing bounds when $\alpha = 0$ or $\beta = 0$.
- `CircleMethod.exists_doubleLargeSieve_bound`: one-dimensional Bombieri--Iwaniec double large
  sieve.
- `CircleMethod.norm_trilinear_perturbed_le_mul_of_unperturbed`: power-series variable separation
  for denominator-perturbed trilinear monomial exponential sums.

## References

* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Dyadic interval and real-power helpers -/

private lemma card_Ioc_floor_two_mul_le {M : ℝ} (hM : 0 ≤ M) :
    ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) ≤ 2 * M :=
  (Nat.card_Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ▸ Nat.cast_le.mpr (Nat.sub_le ⌊2 * M⌋₊ ⌊M⌋₊)).trans
    (Nat.floor_le (by positivity))

private lemma mem_Ioc_floor_two_mul_bounds {M : ℝ} (hM : 1 ≤ M) {m : ℕ}
    (hm : m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) :
    1 ≤ m ∧ M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
  rcases Finset.mem_Ioc.mp hm with ⟨hm_gt, hm_le⟩
  have hM_lt : M < (m : ℝ) :=
    (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast Nat.succ_le_of_lt hm_gt)
  exact ⟨by exact_mod_cast (hM.trans_lt hM_lt).le, hM_lt,
    (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by positivity))⟩

private lemma Ioc_floor_one_eq : Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊2 * (1 : ℝ)⌋₊ = {2} := by
  rw [show ⌊(1 : ℝ)⌋₊ = 1 by norm_num, show ⌊2 * (1 : ℝ)⌋₊ = 2 by norm_num]; decide

private lemma rpow_deriv_lower_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    {u₁ u₂ : ℝ} (hu₁ : a ≤ u₁ ∧ u₁ ≤ b) (hu₂ : a ≤ u₂ ∧ u₂ ≤ b) :
    α * min (a ^ (α - 1)) (b ^ (α - 1)) * |u₁ - u₂| ≤ |u₁ ^ α - u₂ ^ α| := by
  have step : ∀ {x y : ℝ}, a ≤ x → y ≤ b → x < y →
      α * min (a ^ (α - 1)) (b ^ (α - 1)) * (y - x) ≤ y ^ α - x ^ α := by
    intro x y hx hy hxy
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc x y) := fun t ht ↦
      (Real.continuousAt_rpow_const t α
        (Or.inl (ha.trans_le (hx.trans ht.1)).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans (hx.trans_lt ht.1)).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ α)
      (fun t ↦ α * t ^ (α - 1)) hxy hcont hderiv
    have hmin_le : min (a ^ (α - 1)) (b ^ (α - 1)) ≤ ξ ^ (α - 1) := by
      rcases le_total 0 (α - 1) with hge | hle
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le (hx.trans hξ.1.le) hge)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (ha.trans (hx.trans_lt hξ.1)) (hξ.2.le.trans hy) hle)
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp (hslope ▸ mul_le_mul_of_nonneg_left hmin_le hα.le)
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.trans_le hu₁.1).le hlt.le hα.le))]
    exact step hu₁.1 hu₂.2 hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (ha.trans_le hu₂.1).le hgt.le hα.le))]
    exact step hu₂.1 hu₁.2 hgt

/-! ### Monomial spacing sets -/

/-- The dyadic two-variable monomial spacing finset consisting of quadruples
$(m_1, m_2, n_1, n_2) \in (\lfloor M \rfloor_+, \lfloor 2M \rfloor_+]^2 \times
(\lfloor N \rfloor_+, \lfloor 2N \rfloor_+]^2$ satisfying
$|(m_1 / M)^\alpha (n_1 / N)^\beta - (m_2 / M)^\alpha (n_2 / N)^\beta| \le \Delta$. -/
noncomputable def monomialSpacingFinset (α β M N Δ : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ
    (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊))).filter fun q ↦
    |((q.1 : ℝ) / M) ^ α * ((q.2.2.1 : ℝ) / N) ^ β -
      ((q.2.1 : ℝ) / M) ^ α * ((q.2.2.2 : ℝ) / N) ^ β| ≤ Δ

/-- Definitional unfolding of `CircleMethod.monomialSpacingFinset`. -/
theorem monomialSpacingFinset_def (α β M N Δ : ℝ) :
    monomialSpacingFinset α β M N Δ =
      (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ
        (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊))).filter fun q ↦
        |((q.1 : ℝ) / M) ^ α * ((q.2.2.1 : ℝ) / N) ^ β -
          ((q.2.1 : ℝ) / M) ^ α * ((q.2.2.2 : ℝ) / N) ^ β| ≤ Δ := by rfl

/-- Membership characterization for `CircleMethod.monomialSpacingFinset`. -/
@[simp, grind =]
theorem mem_monomialSpacingFinset {α β M N Δ : ℝ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ monomialSpacingFinset α β M N Δ ↔
      (q.1 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧ q.2.1 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧
        q.2.2.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧ q.2.2.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) ∧
      |((q.1 : ℝ) / M) ^ α * ((q.2.2.1 : ℝ) / N) ^ β -
        ((q.2.1 : ℝ) / M) ^ α * ((q.2.2.2 : ℝ) / N) ^ β| ≤ Δ := by
  simp [monomialSpacingFinset]

/-- Monotonicity of `CircleMethod.monomialSpacingFinset` in the spacing parameter $\Delta$. -/
theorem monomialSpacingFinset_mono_delta {α β M N Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    monomialSpacingFinset α β M N Δ₁ ⊆ monomialSpacingFinset α β M N Δ₂ := fun _ hq ↦ by
  rw [mem_monomialSpacingFinset] at hq ⊢; exact ⟨hq.1, hq.2.trans hΔ⟩

/-- Trivial dyadic box bound $|S(\alpha, \beta, M, N, \Delta)| \le 16 M^2 N^2$ for $M, N \ge 1$. -/
theorem card_monomialSpacingFinset_le (α β M N Δ : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ((monomialSpacingFinset α β M N Δ).card : ℝ) ≤ 16 * M ^ 2 * N ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hsub : ((monomialSpacingFinset α β M N Δ).card : ℝ) ≤
      (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) * ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ)) *
        (((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) * ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ)) := by
    have hle := Finset.card_filter_le (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ
      (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)))
      (fun q ↦ |((q.1 : ℝ) / M) ^ α * ((q.2.2.1 : ℝ) / N) ^ β -
        ((q.2.1 : ℝ) / M) ^ α * ((q.2.2.2 : ℝ) / N) ^ β| ≤ Δ)
    simp only [Finset.card_product] at hle
    exact_mod_cast (by simpa [monomialSpacingFinset_def, mul_assoc] using hle)
  have hcM := card_Ioc_floor_two_mul_le hM0
  have hcN := card_Ioc_floor_two_mul_le hN0
  exact (hsub.trans (mul_le_mul (mul_le_mul hcM hcM (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul hcN hcN (Nat.cast_nonneg _) (by positivity)) (by positivity)
    (by positivity))).trans_eq (by ring)

/-- Concrete evaluation `monomialSpacingFinset 1 (-1) 1 1 0 = {(2, 2, 2, 2)}` at unit scales and
zero tolerance. -/
@[simp, grind =]
theorem monomialSpacingFinset_one_neg_one_one_one_zero :
    monomialSpacingFinset 1 (-1) 1 1 0 = {(2, 2, 2, 2)} := by
  ext ⟨m₁, m₂, n₁, n₂⟩
  rw [mem_monomialSpacingFinset, Ioc_floor_one_eq]
  simp only [Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun h ↦ h.1, fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; norm_num⟩

/-- The one-dimensional dyadic monomial spacing finset consisting of pairs
$(m_1, m_2) \in (\lfloor M \rfloor_+, \lfloor 2M \rfloor_+]^2$ satisfying
$|(M / m_1)^\beta - (M / m_2)^\beta| \le \Delta$. -/
noncomputable def singleMonomialSpacingFinset (β M Δ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter fun p ↦
    |(M / (p.1 : ℝ)) ^ β - (M / (p.2 : ℝ)) ^ β| ≤ Δ

/-- Definitional unfolding of `CircleMethod.singleMonomialSpacingFinset`. -/
theorem singleMonomialSpacingFinset_def (β M Δ : ℝ) :
    singleMonomialSpacingFinset β M Δ =
      (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter fun p ↦
        |(M / (p.1 : ℝ)) ^ β - (M / (p.2 : ℝ)) ^ β| ≤ Δ := by rfl

/-- Membership characterization for `CircleMethod.singleMonomialSpacingFinset`. -/
@[simp, grind =]
theorem mem_singleMonomialSpacingFinset {β M Δ : ℝ} {p : ℕ × ℕ} :
    p ∈ singleMonomialSpacingFinset β M Δ ↔
      (p.1 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧ p.2 ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊) ∧
      |(M / (p.1 : ℝ)) ^ β - (M / (p.2 : ℝ)) ^ β| ≤ Δ := by
  simp [singleMonomialSpacingFinset]

/-- Monotonicity of `CircleMethod.singleMonomialSpacingFinset` in the tolerance $\Delta$. -/
theorem singleMonomialSpacingFinset_mono_delta {β M Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    singleMonomialSpacingFinset β M Δ₁ ⊆ singleMonomialSpacingFinset β M Δ₂ := fun _ hp ↦ by
  rw [mem_singleMonomialSpacingFinset] at hp ⊢; exact ⟨hp.1, hp.2.trans hΔ⟩

/-! ### Unconditional equal-exponent spacing bounds and zero-exponent sharpness -/

private lemma int_mem_Icc_floor_of_abs_cast_le {r : ℤ} {L : ℝ} (hr : |(r : ℝ)| ≤ L) :
    r ∈ Finset.Icc (-(⌊L⌋₊ : ℤ)) (⌊L⌋₊ : ℤ) := by
  have h1 : ((|r| : ℤ) : ℝ) ≤ L := by rwa [Int.cast_abs]
  have hr_nat : r.natAbs ≤ ⌊L⌋₊ :=
    Nat.le_floor (by rwa [← Int.natCast_natAbs, Int.cast_natCast] at h1)
  exact Finset.mem_Icc.mpr (abs_le.mp (Int.natCast_natAbs r ▸ Int.ofNat_le.mpr hr_nat))

private lemma card_product_diff_le_rpow {ε : ℝ} (hε : 0 < ε) (A B : Finset ℕ) {M N L : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 0 ≤ L)
    (hA_card : (A.card : ℝ) ≤ 2 * M) (hB_card : (B.card : ℝ) ≤ 2 * N)
    (hA_mem : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ 2 * M)
    (hB_mem : ∀ b ∈ B, 1 ≤ b ∧ (b : ℝ) ≤ 2 * N) :
    (((A ×ˢ (B ×ˢ (A ×ˢ B))).filter fun p ↦
        |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤ L).card : ℝ) ≤
      4 * Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * (M * N) ^ ε * (M * N * (2 * L + 1)) := by
  let R : ℕ := ⌊L⌋₊
  let P : ℕ := ⌊4 * M * N⌋₊
  let idxSet : Finset (ℕ × ℕ × ℤ) := A ×ˢ (B ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ))
  let fiber : ℕ × ℕ × ℤ → Finset (ℕ × ℕ × ℕ × ℕ) := fun t ↦
    let k := ((t.1 : ℤ) * (t.2.1 : ℤ) - t.2.2).toNat
    if k ≤ P then k.divisors.image (fun a₂ ↦ (t.1, t.2.1, a₂, k / a₂)) else ∅
  have hsub : ((A ×ˢ (B ×ˢ (A ×ˢ B))).filter fun p ↦
      |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤ L) ⊆
      idxSet.biUnion fiber := by
    rintro ⟨a₁, b₁, a₂, b₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨ha₁, hb₁, ha₂, hb₂⟩, hdiff⟩
    let r : ℤ := (a₁ : ℤ) * (b₁ : ℤ) - (a₂ : ℤ) * (b₂ : ℤ)
    have hr_abs : |(r : ℝ)| ≤ L := by
      simpa [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hdiff
    refine Finset.mem_biUnion.mpr ⟨(a₁, b₁, r), Finset.mem_product.mpr ⟨ha₁,
      Finset.mem_product.mpr ⟨hb₁, int_mem_Icc_floor_of_abs_cast_le hr_abs⟩⟩, ?_⟩
    have hk_eq : ((a₁ : ℤ) * (b₁ : ℤ) - r).toNat = a₂ * b₂ := by
      have hsub_eq : (a₁ : ℤ) * (b₁ : ℤ) - r = ((a₂ * b₂ : ℕ) : ℤ) := by
        dsimp [r]; rw [← Nat.cast_mul a₂ b₂]; ring
      rw [hsub_eq, Int.toNat_natCast]
    rcases hA_mem a₂ ha₂ with ⟨ha₂_pos, ha₂_le⟩
    rcases hB_mem b₂ hb₂ with ⟨hb₂_pos, hb₂_le⟩
    have hk_le : a₂ * b₂ ≤ P := Nat.le_floor <| (Nat.cast_mul (α := ℝ) a₂ b₂).trans_le
      ((mul_le_mul ha₂_le hb₂_le (by positivity) (by positivity)).trans_eq (by ring))
    dsimp [fiber]; simp only [hk_eq, hk_le, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨a₂,
      Nat.mem_divisors.mpr ⟨dvd_mul_right a₂ b₂, (Nat.mul_pos ha₂_pos hb₂_pos).ne'⟩,
      by rw [Nat.mul_div_cancel_left b₂ ha₂_pos]⟩
  have hcard_le : (((A ×ˢ (B ×ˢ (A ×ˢ B))).filter fun p ↦
      |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤ L).card : ℝ) ≤
      ∑ t ∈ idxSet, ((fiber t).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hMN_pos : 0 < M * N := by positivity
  have hC_pos := Nat.divisorRpowBoundConst_pos hε
  have hfiber_le : ∀ t ∈ idxSet,
      ((fiber t).card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * (M * N) ^ ε := by
    intro t _; dsimp [fiber]; split_ifs with hk
    · set k := ((t.1 : ℤ) * (t.2.1 : ℤ) - t.2.2).toNat
      have hk_real : (k : ℝ) ≤ 4 * M * N :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
      exact (((Nat.cast_le.mpr Finset.card_image_le).trans
        (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε k)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hk_real hε.le)
            hC_pos.le)).trans_eq (by
        rw [show (4 * M * N : ℝ) = 4 * (M * N) by ring,
          Real.mul_rpow (by norm_num) hMN_pos.le, mul_assoc])
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hIcc_card : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) ≤ 2 * L + 1 := by
    rw [show (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 by rw [Int.card_Icc]; omega]
    push_cast; linarith [Nat.floor_le hL]
  have hidx_card : (idxSet.card : ℝ) ≤ (2 * M) * (2 * N) * (2 * L + 1) := by
    rw [show (idxSet.card : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) * ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) by
      simp [idxSet, Finset.card_product, mul_assoc]]
    exact mul_le_mul (mul_le_mul hA_card hB_card (Nat.cast_nonneg _) (by positivity))
      hIcc_card (Nat.cast_nonneg _) (by positivity)
  calc
    (((A ×ˢ (B ×ˢ (A ×ˢ B))).filter fun p ↦
        |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤ L).card : ℝ)
      ≤ (idxSet.card : ℝ) * (Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * (M * N) ^ ε) :=
        (hcard_le.trans (Finset.sum_le_sum hfiber_le)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((2 * M) * (2 * N) * (2 * L + 1)) *
          (Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * (M * N) ^ ε) :=
        mul_le_mul_of_nonneg_right hidx_card (by positivity)
    _ = 4 * Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * (M * N) ^ ε * (M * N * (2 * L + 1)) := by
        ring

private lemma card_spacing_le_of_cross_bound {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {S : Finset (ℕ × ℕ × ℕ × ℕ)} {M N Δ : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hΔ : 0 ≤ Δ)
    (swap : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ) (hswap_inj : Function.Injective swap)
    (hmap_sub : S.image swap ⊆
      (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ
        (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊))).filter fun p ↦
        |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤ K * Δ * M * N) :
    (S.card : ℝ) ≤
      (4 * Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * max 1 (2 * K)) *
        (M * N) ^ ε * (M * N + Δ * M ^ 2 * N ^ 2) := by
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  have hL_nn : 0 ≤ K * Δ * M * N := by positivity
  have hcard1 : (S.card : ℝ) ≤
      (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ
        (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊))).filter fun p ↦
        |((p.1 : ℤ) * (p.2.1 : ℤ) - (p.2.2.1 : ℤ) * (p.2.2.2 : ℤ) : ℝ)| ≤
          K * Δ * M * N).card : ℝ) := by
    rw [← Finset.card_image_of_injective _ hswap_inj]
    exact_mod_cast Finset.card_le_card hmap_sub
  have hcard2 := card_product_diff_le_rpow (L := K * Δ * M * N) hε (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊)
    (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) hM hN hL_nn
    (card_Ioc_floor_two_mul_le hM_pos.le) (card_Ioc_floor_two_mul_le hN_pos.le)
    (fun a ha ↦ ⟨(mem_Ioc_floor_two_mul_bounds hM ha).1,
      (mem_Ioc_floor_two_mul_bounds hM ha).2.2⟩)
    (fun b hb ↦ ⟨(mem_Ioc_floor_two_mul_bounds hN hb).1,
      (mem_Ioc_floor_two_mul_bounds hN hb).2.2⟩)
  have hlin : M * N * (2 * (K * Δ * M * N) + 1) ≤
      max 1 (2 * K) * (M * N + Δ * M ^ 2 * N ^ 2) := by
    nlinarith [le_max_left (1 : ℝ) (2 * K), le_max_right (1 : ℝ) (2 * K),
      mul_nonneg hM_pos.le hN_pos.le, mul_nonneg hΔ (mul_nonneg (sq_nonneg M) (sq_nonneg N))]
  have hC_pos := Nat.divisorRpowBoundConst_pos hε
  exact (hcard1.trans (hcard2.trans (mul_le_mul_of_nonneg_left hlin (by positivity)))).trans_eq
    (by ring)

/-- Unconditional monomial spacing bound for opposite equal exponents $(\alpha, -\alpha)$ with
$\alpha > 0$: for every $\varepsilon > 0$ there exists $C > 0$ such that for all $M, N \ge 1$ and
$\Delta \ge 0$,
$|S(\alpha, -\alpha, M, N, \Delta)| \le C (M N)^\varepsilon (M N + \Delta M^2 N^2)$. -/
theorem exists_card_monomialSpacingFinset_neg_le_rpow {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Δ : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ Δ →
      ((monomialSpacingFinset α (-α) M N Δ).card : ℝ) ≤
        C * (M * N) ^ ε * (M * N + Δ * M ^ 2 * N ^ 2) := by
  let c₀ : ℝ := α * min ((1 / 2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))
  have hc₀_pos : 0 < c₀ := mul_pos hα (lt_min
    (Real.rpow_pos_of_pos (by norm_num) (α - 1)) (Real.rpow_pos_of_pos (by norm_num) (α - 1)))
  let K : ℝ := 4 / c₀
  have hK_pos : 0 < K := div_pos (by norm_num) hc₀_pos
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  refine ⟨4 * Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * max 1 (2 * K), by positivity,
    fun M N Δ hM hN hΔ ↦ ?_⟩
  let swap : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦ (q.1, q.2.2.2, q.2.1, q.2.2.1)
  have hswap_inj : Function.Injective swap := by
    rintro ⟨a₁, a₂, b₁, b₂⟩ ⟨a₁', a₂', b₁', b₂'⟩ h
    simp only [swap, Prod.mk.injEq] at h ⊢; tauto
  refine card_spacing_le_of_cross_bound hε hK_pos hM hN hΔ swap hswap_inj ?_
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  have h_rpow : ∀ {m n : ℕ}, 0 < (m : ℝ) → 0 < (n : ℝ) →
      ((m : ℝ) / M) ^ α * ((n : ℝ) / N) ^ (-α) = (((m : ℝ) * N) / (M * (n : ℝ))) ^ α := by
    intro m n hm hn
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
  rintro _ hp
  rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂, n₁, n₂⟩, hq, rfl⟩
  rw [mem_monomialSpacingFinset] at hq
  rcases hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
  dsimp only at hm₁ hm₂ hn₁ hn₂ hsp
  rcases mem_Ioc_floor_two_mul_bounds hM hm₁ with ⟨_, hm₁_gt, hm₁_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hM hm₂ with ⟨_, hm₂_gt, hm₂_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hN hn₁ with ⟨_, hn₁_gt, hn₁_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hN hn₂ with ⟨_, hn₂_gt, hn₂_le⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁,
    Finset.mem_product.mpr ⟨hn₂, Finset.mem_product.mpr ⟨hm₂, hn₁⟩⟩⟩, ?_⟩
  have hm₁_pos : 0 < (m₁ : ℝ) := hM_pos.trans hm₁_gt
  have hm₂_pos : 0 < (m₂ : ℝ) := hM_pos.trans hm₂_gt
  have hn₁_pos : 0 < (n₁ : ℝ) := hN_pos.trans hn₁_gt
  have hn₂_pos : 0 < (n₂ : ℝ) := hN_pos.trans hn₂_gt
  rw [h_rpow hm₁_pos hn₁_pos, h_rpow hm₂_pos hn₂_pos] at hsp
  set u₁ := ((m₁ : ℝ) * N) / (M * (n₁ : ℝ))
  set u₂ := ((m₂ : ℝ) * N) / (M * (n₂ : ℝ))
  have hu₁ : 1 / 2 ≤ u₁ ∧ u₁ ≤ 2 := ⟨(div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    (by nlinarith), (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hu₂ : 1 / 2 ≤ u₂ ∧ u₂ ≤ 2 := ⟨(div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    (by nlinarith), (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hu_diff : |u₁ - u₂| ≤ Δ / c₀ := (le_div_iff₀' hc₀_pos).mpr
    ((rpow_deriv_lower_bound hα (by norm_num : (0 : ℝ) < 1 / 2) hu₁ hu₂).trans hsp)
  have halg : (m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ) =
      (u₁ - u₂) * (M / N) * ((n₁ : ℝ) * (n₂ : ℝ)) := by
    dsimp [u₁, u₂]; field_simp [hM_pos.ne', hN_pos.ne', hn₁_pos.ne', hn₂_pos.ne']
  have hnn_prod : (n₁ : ℝ) * (n₂ : ℝ) ≤ 4 * N ^ 2 := by nlinarith
  have habs_real : |(m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)| ≤ K * Δ * M * N := by
    rw [halg, abs_mul, abs_mul, abs_of_pos (div_pos hM_pos hN_pos),
      abs_of_pos (mul_pos hn₁_pos hn₂_pos)]
    calc |u₁ - u₂| * (M / N) * ((n₁ : ℝ) * (n₂ : ℝ)) ≤ (Δ / c₀) * (M / N) * (4 * N ^ 2) := by gcongr
      _ = K * Δ * M * N := by dsimp [K]; field_simp [hc₀_pos.ne', hN_pos.ne']
  simpa [swap] using habs_real

/-- Unconditional monomial spacing bound for equal positive exponents $(\alpha, \alpha)$ with
$\alpha > 0$: for every $\varepsilon > 0$ there exists $C > 0$ such that for all $M, N \ge 1$ and
$\Delta \ge 0$,
$|S(\alpha, \alpha, M, N, \Delta)| \le C (M N)^\varepsilon (M N + \Delta M^2 N^2)$. -/
theorem exists_card_monomialSpacingFinset_self_le_rpow {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Δ : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ Δ →
      ((monomialSpacingFinset α α M N Δ).card : ℝ) ≤
        C * (M * N) ^ ε * (M * N + Δ * M ^ 2 * N ^ 2) := by
  let c₀ : ℝ := α * min ((1 : ℝ) ^ (α - 1)) ((4 : ℝ) ^ (α - 1))
  have hc₀_pos : 0 < c₀ := mul_pos hα (lt_min
    (Real.rpow_pos_of_pos (by norm_num) (α - 1)) (Real.rpow_pos_of_pos (by norm_num) (α - 1)))
  let K : ℝ := 1 / c₀
  have hK_pos : 0 < K := div_pos (by norm_num) hc₀_pos
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  refine ⟨4 * Nat.divisorRpowBoundConst ε * (4 : ℝ) ^ ε * max 1 (2 * K), by positivity,
    fun M N Δ hM hN hΔ ↦ ?_⟩
  let swap : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦ (q.1, q.2.2.1, q.2.1, q.2.2.2)
  have hswap_inj : Function.Injective swap := by
    rintro ⟨a₁, a₂, b₁, b₂⟩ ⟨a₁', a₂', b₁', b₂'⟩ h
    simp only [swap, Prod.mk.injEq] at h ⊢; tauto
  refine card_spacing_le_of_cross_bound hε hK_pos hM hN hΔ swap hswap_inj ?_
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  have h_rpow : ∀ {m n : ℕ}, 0 < (m : ℝ) → 0 < (n : ℝ) →
      ((m : ℝ) / M) ^ α * ((n : ℝ) / N) ^ α = (((m : ℝ) * (n : ℝ)) / (M * N)) ^ α := by
    intro m n hm hn
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
  rintro _ hp
  rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂, n₁, n₂⟩, hq, rfl⟩
  rw [mem_monomialSpacingFinset] at hq
  rcases hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
  dsimp only at hm₁ hm₂ hn₁ hn₂ hsp
  rcases mem_Ioc_floor_two_mul_bounds hM hm₁ with ⟨_, hm₁_gt, hm₁_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hM hm₂ with ⟨_, hm₂_gt, hm₂_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hN hn₁ with ⟨_, hn₁_gt, hn₁_le⟩
  rcases mem_Ioc_floor_two_mul_bounds hN hn₂ with ⟨_, hn₂_gt, hn₂_le⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁,
    Finset.mem_product.mpr ⟨hn₁, Finset.mem_product.mpr ⟨hm₂, hn₂⟩⟩⟩, ?_⟩
  have hm₁_pos : 0 < (m₁ : ℝ) := hM_pos.trans hm₁_gt
  have hm₂_pos : 0 < (m₂ : ℝ) := hM_pos.trans hm₂_gt
  have hn₁_pos : 0 < (n₁ : ℝ) := hN_pos.trans hn₁_gt
  have hn₂_pos : 0 < (n₂ : ℝ) := hN_pos.trans hn₂_gt
  rw [h_rpow hm₁_pos hn₁_pos, h_rpow hm₂_pos hn₂_pos] at hsp
  set u₁ := ((m₁ : ℝ) * (n₁ : ℝ)) / (M * N)
  set u₂ := ((m₂ : ℝ) * (n₂ : ℝ)) / (M * N)
  have hu₁ : 1 ≤ u₁ ∧ u₁ ≤ 4 := ⟨(one_le_div (by positivity)).mpr (by nlinarith),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hu₂ : 1 ≤ u₂ ∧ u₂ ≤ 4 := ⟨(one_le_div (by positivity)).mpr (by nlinarith),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hu_diff : |u₁ - u₂| ≤ Δ / c₀ := (le_div_iff₀' hc₀_pos).mpr
    ((rpow_deriv_lower_bound hα (by norm_num : (0 : ℝ) < 1) hu₁ hu₂).trans hsp)
  have halg : (m₁ : ℝ) * (n₁ : ℝ) - (m₂ : ℝ) * (n₂ : ℝ) = (u₁ - u₂) * (M * N) := by
    dsimp [u₁, u₂]; field_simp [hM_pos.ne', hN_pos.ne']
  have habs_real : |(m₁ : ℝ) * (n₁ : ℝ) - (m₂ : ℝ) * (n₂ : ℝ)| ≤ K * Δ * M * N := by
    rw [halg, abs_mul, abs_of_pos (mul_pos hM_pos hN_pos)]
    exact (mul_le_mul_of_nonneg_right hu_diff (by positivity)).trans_eq (by dsimp [K]; ring)
  simpa [swap] using habs_real

/-- Exact logarithmic spacing bound at exponents $(1, -1)$ and zero tolerance $\Delta = 0$:
for all $M, N \ge 1$,
$|S(1, -1, M, N, 0)| \le 32 M N \log(2 M N)$. -/
theorem card_monomialSpacingFinset_one_neg_one_zero_le (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ((monomialSpacingFinset 1 (-1) M N 0).card : ℝ) ≤ 32 * M * N * Real.log (2 * M * N) := by
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  let M₂ : ℕ := ⌊2 * M⌋₊
  have hM₂_pos : 1 ≤ M₂ := Nat.le_floor (by norm_num; linarith)
  let fiber : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun d ↦
    let U := Finset.Icc 1 (M₂ / d)
    let K := Finset.Icc 1 ⌊2 * N * (d : ℝ) / M⌋₊
    (U ×ˢ (U ×ˢ K)).image fun t ↦ (d * t.1, d * t.2.1, t.2.2 * t.1, t.2.2 * t.2.1)
  have hsub : monomialSpacingFinset 1 (-1) M N 0 ⊆ (Finset.Icc 1 M₂).biUnion fiber := by
    rintro ⟨m₁, m₂, n₁, n₂⟩ hq
    rw [mem_monomialSpacingFinset] at hq
    rcases hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
    dsimp only at hm₁ hm₂ hn₁ hn₂ hsp
    rcases mem_Ioc_floor_two_mul_bounds hM hm₁ with ⟨hm₁_pos, hm₁_gt, _⟩
    rcases mem_Ioc_floor_two_mul_bounds hM hm₂ with ⟨hm₂_pos, _, _⟩
    rcases mem_Ioc_floor_two_mul_bounds hN hn₁ with ⟨hn₁_pos, _, hn₁_le⟩
    rcases mem_Ioc_floor_two_mul_bounds hN hn₂ with ⟨hn₂_pos, _, _⟩
    have hm₁_le_M₂ : m₁ ≤ M₂ := (Finset.mem_Ioc.mp hm₁).2
    have hm₂_le_M₂ : m₂ ≤ M₂ := (Finset.mem_Ioc.mp hm₂).2
    have heq_real : (m₁ : ℝ) * (n₂ : ℝ) = (m₂ : ℝ) * (n₁ : ℝ) := by
      have hzero := abs_nonpos_iff.mp hsp
      rw [Real.rpow_one, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one, inv_div, inv_div]
        at hzero
      have hn₁_r : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn₂_r : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlin := sub_eq_zero.mp hzero
      field_simp [hM_pos.ne', hN_pos.ne', hn₁_r, hn₂_r] at hlin
      linarith
    have heq_nat : m₁ * n₂ = m₂ * n₁ := by exact_mod_cast heq_real
    let d : ℕ := Nat.gcd m₁ m₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m₂ hm₁_pos
    have hd_le : d ≤ M₂ := (Nat.gcd_le_left m₂ hm₁_pos).trans hm₁_le_M₂
    let u₁ : ℕ := m₁ / d
    let u₂ : ℕ := m₂ / d
    have hm₁_eq : d * u₁ = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
    have hm₂_eq : d * u₂ = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
    have hu₁_pos : 1 ≤ u₁ := Nat.pos_of_ne_zero fun hu0 ↦ by rw [hu0, mul_zero] at hm₁_eq; omega
    have hu₂_pos : 1 ≤ u₂ := Nat.pos_of_ne_zero fun hu0 ↦ by rw [hu0, mul_zero] at hm₂_eq; omega
    have hcop : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hd_pos
    have hu_eq : u₁ * n₂ = u₂ * n₁ := Nat.eq_of_mul_eq_mul_left hd_pos (by
      calc d * (u₁ * n₂) = (d * u₁) * n₂ := (mul_assoc d u₁ n₂).symm
        _ = (d * u₂) * n₁ := by rw [hm₁_eq, hm₂_eq, heq_nat]
        _ = d * (u₂ * n₁) := mul_assoc d u₂ n₁)
    let k : ℕ := n₁ / u₁
    have hn₁_eq : k * u₁ = n₁ := by
      rw [mul_comm]; exact Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left ⟨n₂, hu_eq.symm⟩)
    have hn₂_eq : k * u₂ = n₂ := Nat.eq_of_mul_eq_mul_left hu₁_pos (by
      calc u₁ * (k * u₂) = u₂ * (k * u₁) := by ring
        _ = u₁ * n₂ := by rw [hn₁_eq, hu_eq])
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, zero_mul] at hn₁_eq; omega
    have hk_le : k ≤ ⌊2 * N * (d : ℝ) / M⌋₊ := Nat.le_floor <| (le_div_iff₀ hM_pos).mpr <| by
      have hkm₁ : k * m₁ = d * n₁ := by
        calc k * m₁ = k * (d * u₁) := by rw [hm₁_eq]
          _ = d * (k * u₁) := by ring
          _ = d * n₁ := by rw [hn₁_eq]
      calc (k : ℝ) * M ≤ (k : ℝ) * (m₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hm₁_gt.le (Nat.cast_nonneg k)
        _ = (d : ℝ) * (n₁ : ℝ) := by exact_mod_cast hkm₁
        _ ≤ (d : ℝ) * (2 * N) := mul_le_mul_of_nonneg_left hn₁_le (Nat.cast_nonneg d)
        _ = 2 * N * (d : ℝ) := by ring
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(u₁, u₂, k),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu₁_pos, Nat.div_le_div_right hm₁_le_M₂⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu₂_pos, Nat.div_le_div_right hm₂_le_M₂⟩,
          Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩⟩,
      by simp [hm₁_eq, hm₂_eq, hn₁_eq, hn₂_eq]⟩
  have hcard_le : ((monomialSpacingFinset 1 (-1) M N 0).card : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M₂, ((fiber d).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hfiber_le : ∀ d ∈ Finset.Icc 1 M₂, ((fiber d).card : ℝ) ≤ 8 * M * N * (d : ℝ)⁻¹ := by
    intro d hd
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    dsimp [fiber]
    have himg : (((Finset.Icc 1 (M₂ / d) ×ˢ
        (Finset.Icc 1 (M₂ / d) ×ˢ Finset.Icc 1 ⌊2 * N * (d : ℝ) / M⌋₊)).image
        fun t ↦ (d * t.1, d * t.2.1, t.2.2 * t.1, t.2.2 * t.2.1)).card : ℝ) ≤
        ((M₂ / d : ℕ) : ℝ) * ((M₂ / d : ℕ) : ℝ) * (⌊2 * N * (d : ℝ) / M⌋₊ : ℝ) := by
      have h1 := Finset.card_image_le (f := fun t : ℕ × ℕ × ℕ ↦
        (d * t.1, d * t.2.1, t.2.2 * t.1, t.2.2 * t.2.1))
        (s := Finset.Icc 1 (M₂ / d) ×ˢ
          (Finset.Icc 1 (M₂ / d) ×ˢ Finset.Icc 1 ⌊2 * N * (d : ℝ) / M⌋₊))
      simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast (by simpa [mul_assoc] using h1)
    have hU_le : ((M₂ / d : ℕ) : ℝ) ≤ 2 * M / (d : ℝ) := (le_div_iff₀ hd_pos).mpr <| by
      calc ((M₂ / d : ℕ) : ℝ) * (d : ℝ) = ((M₂ / d * d : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
        _ ≤ (M₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self M₂ d
        _ ≤ 2 * M := Nat.floor_le (by positivity)
    have hUU := mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
    exact (himg.trans (mul_le_mul hUU (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
      (by positivity))).trans_eq (by field_simp [hd_pos.ne', hM_pos.ne']; ring)
  have hlog_M₂ : Real.log (M₂ : ℝ) ≤ Real.log (2 * M * N) :=
    Real.log_le_log (Nat.cast_pos.mpr hM₂_pos)
      ((Nat.floor_le (by positivity)).trans (le_mul_of_one_le_right (by positivity) hN))
  have hlog2 : (1 : ℝ) ≤ 3 * Real.log (2 * M * N) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by nlinarith : (2 : ℝ) ≤ 2 * M * N)
    linarith [Real.log_two_gt_d9]
  calc
    ((monomialSpacingFinset 1 (-1) M N 0).card : ℝ)
      ≤ 8 * M * N * ∑ d ∈ Finset.Icc 1 M₂, (d : ℝ)⁻¹ :=
        (hcard_le.trans (Finset.sum_le_sum hfiber_le)).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * M * N * (Real.log (M₂ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM₂_pos) (by positivity)
    _ ≤ 8 * M * N * (4 * Real.log (2 * M * N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 32 * M * N * Real.log (2 * M * N) := by ring

/-- Counterexample refuting a Fouvry--Iwaniec logarithmic spacing bound when $\alpha = 0$:
there is no constant $C > 0$ bounding $|S(0, 1, M, N, \Delta)|$ by
$C (M N \log(2 M N) + \Delta M^2 N^2)$ for all $M, N \ge 1$ and $\Delta \ge 0$. -/
theorem not_exists_monomialSpacing_log_bound_zero_left :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (M N Δ : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ Δ →
      ((monomialSpacingFinset 0 1 M N Δ).card : ℝ) ≤
        C * (M * N * Real.log (2 * M * N) + Δ * M ^ 2 * N ^ 2) := by
  rintro ⟨C, hC_pos, hbound⟩
  let m : ℕ := ⌊2 * C⌋₊ + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_gt : 2 * C < (m : ℝ) :=
    (Nat.lt_floor_add_one (2 * C)).trans_eq (by dsimp [m]; push_cast; rfl)
  let K : ℕ := 2 * m ^ 2
  have hK_ge : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by dsimp [K]; nlinarith)
  have hspec := hbound (K : ℝ) 1 0 hK_ge le_rfl le_rfl
  let box : Finset ℕ := Finset.Ioc K (2 * K)
  let emb : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun p ↦ (p.1, p.2, 2, 2)
  have hemb_inj : Function.Injective emb := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by simpa [emb] using h
  have hemb_sub : (box ×ˢ box).image emb ⊆ monomialSpacingFinset 0 1 (K : ℝ) 1 0 := by
    rintro _ hp
    rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂⟩, hm, rfl⟩
    rcases Finset.mem_product.mp hm with ⟨hm₁, hm₂⟩
    dsimp only [box] at hm₁ hm₂
    have hfloor2 : ⌊2 * (K : ℝ)⌋₊ = 2 * K := by exact_mod_cast Nat.floor_natCast (2 * K)
    rw [mem_monomialSpacingFinset, Nat.floor_natCast K, hfloor2, Ioc_floor_one_eq]
    exact ⟨⟨hm₁, hm₂, Finset.mem_singleton_self 2, Finset.mem_singleton_self 2⟩, by simp [emb]⟩
  have hcard_ge : ((K : ℝ) ^ 2) ≤ ((monomialSpacingFinset 0 1 (K : ℝ) 1 0).card : ℝ) := by
    have h1 := (Finset.card_image_of_injective (box ×ˢ box) hemb_inj).symm ▸
      Finset.card_le_card hemb_sub
    have hbox : (box ×ˢ box).card = K ^ 2 := by
      simp only [box, Finset.card_product, Nat.card_Ioc, two_mul, Nat.add_sub_cancel]
      exact (sq K).symm
    exact_mod_cast hbox ▸ h1
  have hlog_le : Real.log (2 * (K : ℝ) * 1) ≤ 4 * (m : ℝ) := by
    rw [show 2 * (K : ℝ) * 1 = (2 * (m : ℝ)) ^ (2 : ℕ) by dsimp [K]; push_cast; ring, Real.log_pow]
    push_cast; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (m : ℝ))]
  have hrhs_le : C * ((K : ℝ) * 1 * Real.log (2 * (K : ℝ) * 1) + 0 * (K : ℝ) ^ 2 * 1 ^ 2) ≤
      8 * C * (m : ℝ) ^ 3 := by
    calc C * ((K : ℝ) * 1 * Real.log (2 * (K : ℝ) * 1) + 0 * (K : ℝ) ^ 2 * 1 ^ 2)
        = (C * (K : ℝ)) * Real.log (2 * (K : ℝ) * 1) := by ring
      _ ≤ (C * (K : ℝ)) * (4 * (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 8 * C * (m : ℝ) ^ 3 := by dsimp [K]; push_cast; ring
  have hlhs_eq : (K : ℝ) ^ 2 = 4 * (m : ℝ) ^ 4 := by dsimp [K]; push_cast; ring
  nlinarith [hcard_ge.trans (hspec.trans hrhs_le),
    mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < (m : ℝ) ^ 3)]

/-- Counterexample refuting a Fouvry--Iwaniec logarithmic spacing bound when $\beta = 0$:
there is no constant $C > 0$ bounding $|S(1, 0, M, N, \Delta)|$ by
$C (M N \log(2 M N) + \Delta M^2 N^2)$ for all $M, N \ge 1$ and $\Delta \ge 0$. -/
theorem not_exists_monomialSpacing_log_bound_zero_right :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (M N Δ : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ Δ →
      ((monomialSpacingFinset 1 0 M N Δ).card : ℝ) ≤
        C * (M * N * Real.log (2 * M * N) + Δ * M ^ 2 * N ^ 2) := by
  rintro ⟨C, hC_pos, hbound⟩
  refine not_exists_monomialSpacing_log_bound_zero_left ⟨C, hC_pos, fun M N Δ hM hN hΔ ↦ ?_⟩
  let flip : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)
  have hflip_inj : Function.Injective flip := by
    rintro ⟨a₁, a₂, b₁, b₂⟩ ⟨a₁', a₂', b₁', b₂'⟩ h
    simp only [flip, Prod.mk.injEq] at h ⊢; tauto
  have hsub : (monomialSpacingFinset 0 1 M N Δ).image flip ⊆ monomialSpacingFinset 1 0 N M Δ := by
    rintro _ hp
    rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂, n₁, n₂⟩, hq, rfl⟩
    rw [mem_monomialSpacingFinset] at hq ⊢
    rcases hq with ⟨⟨hm₁, hm₂, hn₁, hn₂⟩, hsp⟩
    dsimp only at hm₁ hm₂ hn₁ hn₂ hsp
    exact ⟨⟨hn₁, hn₂, hm₁, hm₂⟩, by simpa [flip, mul_comm] using hsp⟩
  have hcard : ((monomialSpacingFinset 0 1 M N Δ).card : ℝ) ≤
      ((monomialSpacingFinset 1 0 N M Δ).card : ℝ) := by
    rw [← Finset.card_image_of_injective _ hflip_inj]
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans ((hbound N M Δ hN hM hΔ).trans_eq
    (by rw [show 2 * N * M = 2 * M * N by ring]; ring))

/-- Unconditional single-monomial spacing bound: for every $\beta > 0$ there exists $C > 0$ such
that for all $M \ge 1$ and $\Delta \ge 0$,
$|S_1(\beta, M, \Delta)| \le C (M + \Delta M^2)$. -/
theorem exists_card_singleMonomialSpacingFinset_le {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M Δ : ℝ), 1 ≤ M → 0 ≤ Δ →
      ((singleMonomialSpacingFinset β M Δ).card : ℝ) ≤ C * (M + Δ * M ^ 2) := by
  let c₀ : ℝ := β * min ((1 / 2 : ℝ) ^ (β - 1)) ((1 : ℝ) ^ (β - 1))
  have hc₀_pos : 0 < c₀ := mul_pos hβ (lt_min
    (Real.rpow_pos_of_pos (by norm_num) (β - 1)) (Real.rpow_pos_of_pos (by norm_num) (β - 1)))
  let K : ℝ := 4 / c₀
  have hK_pos : 0 < K := div_pos (by norm_num) hc₀_pos
  let C : ℝ := max 2 (4 * K)
  refine ⟨C, by dsimp [C]; positivity, fun M Δ hM hΔ ↦ ?_⟩
  have hM_pos : 0 < M := by positivity
  let R : ℕ := ⌊K * Δ * M⌋₊
  let enc : ℕ × ℕ → ℕ × ℤ := fun p ↦ (p.1, (p.2 : ℤ) - (p.1 : ℤ))
  have henc_inj : Function.Injective enc := by
    rintro ⟨m₁, m₂⟩ ⟨m₁', m₂'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hdiff⟩
    exact Prod.ext rfl (Int.ofNat.inj (sub_left_injective hdiff))
  have henc_sub : (singleMonomialSpacingFinset β M Δ).image enc ⊆
      Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    rintro _ hp
    rcases Finset.mem_image.mp hp with ⟨⟨m₁, m₂⟩, hm, rfl⟩
    rw [mem_singleMonomialSpacingFinset] at hm
    rcases hm with ⟨⟨hm₁, hm₂⟩, hsp⟩
    dsimp only at hm₁ hm₂ hsp
    rcases mem_Ioc_floor_two_mul_bounds hM hm₁ with ⟨_, hm₁_gt, hm₁_le⟩
    rcases mem_Ioc_floor_two_mul_bounds hM hm₂ with ⟨_, hm₂_gt, hm₂_le⟩
    have hm₁_pos : 0 < (m₁ : ℝ) := hM_pos.trans hm₁_gt
    have hm₂_pos : 0 < (m₂ : ℝ) := hM_pos.trans hm₂_gt
    set u₁ := M / (m₁ : ℝ)
    set u₂ := M / (m₂ : ℝ)
    have hu₁ : 1 / 2 ≤ u₁ ∧ u₁ ≤ 1 := ⟨(div_le_div_iff₀ (by norm_num) hm₁_pos).mpr (by linarith),
      (div_le_one hm₁_pos).mpr hm₁_gt.le⟩
    have hu₂ : 1 / 2 ≤ u₂ ∧ u₂ ≤ 1 := ⟨(div_le_div_iff₀ (by norm_num) hm₂_pos).mpr (by linarith),
      (div_le_one hm₂_pos).mpr hm₂_gt.le⟩
    have hu_diff : |u₁ - u₂| ≤ Δ / c₀ := (le_div_iff₀' hc₀_pos).mpr
      ((rpow_deriv_lower_bound hβ (by norm_num : (0 : ℝ) < 1 / 2) hu₁ hu₂).trans hsp)
    have halg : (m₂ : ℝ) - (m₁ : ℝ) = (u₁ - u₂) * ((m₁ : ℝ) * (m₂ : ℝ)) / M := by
      dsimp [u₁, u₂]; field_simp [hm₁_pos.ne', hm₂_pos.ne', hM_pos.ne']
    have hprod_le : (m₁ : ℝ) * (m₂ : ℝ) ≤ 4 * M ^ 2 := by nlinarith
    have habs_le : |(((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ)| ≤ K * Δ * M := by
      push_cast
      rw [halg, abs_div, abs_mul, abs_of_pos (mul_pos hm₁_pos hm₂_pos), abs_of_pos hM_pos]
      calc |u₁ - u₂| * ((m₁ : ℝ) * (m₂ : ℝ)) / M ≤ (Δ / c₀) * (4 * M ^ 2) / M := by gcongr
        _ = K * Δ * M := by dsimp [K]; field_simp [hc₀_pos.ne', hM_pos.ne']
    exact Finset.mem_product.mpr ⟨hm₁, int_mem_Icc_floor_of_abs_cast_le habs_le⟩
  have hcard1 : ((singleMonomialSpacingFinset β M Δ).card : ℝ) ≤
      ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) * ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) := by
    rw [← Finset.card_image_of_injective _ henc_inj]
    have hle := Finset.card_le_card henc_sub
    rw [Finset.card_product] at hle
    exact_mod_cast hle
  have hIcc_le : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) ≤ 2 * (K * Δ * M) + 1 := by
    rw [show (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 by rw [Int.card_Icc]; omega]
    push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ K * Δ * M)]
  calc
    ((singleMonomialSpacingFinset β M Δ).card : ℝ)
      ≤ (2 * M) * (2 * (K * Δ * M) + 1) := hcard1.trans
        (mul_le_mul (card_Ioc_floor_two_mul_le hM_pos.le) hIcc_le
          (Nat.cast_nonneg _) (by positivity))
    _ ≤ C * (M + Δ * M ^ 2) := by
        nlinarith [le_max_left (2 : ℝ) (4 * K), le_max_right (2 : ℝ) (4 * K),
          mul_nonneg hΔ (sq_nonneg M)]

/-! ### Power-series bilinear variable-separation infrastructure -/

private def IsBilinearBounded {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (K : ι → κ → ℂ) (S c : ℝ) (W : ι → κ → ℂ) : Prop :=
  ∀ (u : ι → ℂ) (v : κ → ℂ),
    (∀ i ∈ I, ‖u i‖ ≤ 1) → (∀ j ∈ J, ‖v j‖ ≤ 1) →
    ‖∑ i ∈ I, ∑ j ∈ J, u i * v j * W i j * K i j‖ ≤ c * S

private lemma isBilinearBounded_mono {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {K W : ι → κ → ℂ} {S c₁ c₂ : ℝ} (hS : 0 ≤ S) (hc : c₁ ≤ c₂)
    (hW : IsBilinearBounded I J K S c₁ W) :
    IsBilinearBounded I J K S c₂ W := fun u v hu hv ↦
  (hW u v hu hv).trans (mul_le_mul_of_nonneg_right hc hS)

private lemma isBilinearBounded_mul_sep {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {K W : ι → κ → ℂ} {S c A B : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ι → ℂ} {g : κ → ℂ} (hf : ∀ i ∈ I, ‖f i‖ ≤ A) (hg : ∀ j ∈ J, ‖g j‖ ≤ B)
    (hW : IsBilinearBounded I J K S c W) :
    IsBilinearBounded I J K S (A * B * c) (fun i j ↦ f i * g j * W i j) := by
  intro u v hu hv
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · dsimp only
    rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [norm_le_zero_iff.mp (hf i hi)]; ring, norm_zero]; positivity
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · dsimp only
    rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [norm_le_zero_iff.mp (hg j hj)]; ring, norm_zero]; positivity
  let u' : ι → ℂ := fun i ↦ u i * (f i / (A : ℂ))
  let v' : κ → ℂ := fun j ↦ v j * (g j / (B : ℂ))
  have hu' : ∀ i ∈ I, ‖u' i‖ ≤ 1 := fun i hi ↦ by
    dsimp [u']; rw [norm_mul, norm_div, Complex.norm_of_nonneg hA_pos.le]
    exact (mul_le_mul (hu i hi) ((div_le_one hA_pos).mpr (hf i hi)) (by positivity)
      zero_le_one).trans_eq (one_mul 1)
  have hv' : ∀ j ∈ J, ‖v' j‖ ≤ 1 := fun j hj ↦ by
    dsimp [v']; rw [norm_mul, norm_div, Complex.norm_of_nonneg hB_pos.le]
    exact (mul_le_mul (hv j hj) ((div_le_one hB_pos).mpr (hg j hj)) (by positivity)
      zero_le_one).trans_eq (one_mul 1)
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
  have h_eq : ∑ i ∈ I, ∑ j ∈ J, u i * v j * (f i * g j * W i j) * K i j =
      ((A : ℂ) * (B : ℂ)) * ∑ i ∈ I, ∑ j ∈ J, u' i * v' j * W i j * K i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp [u', v']; field_simp [hA_ne, hB_ne]
  rw [h_eq, norm_mul, norm_mul, Complex.norm_of_nonneg hA_pos.le, Complex.norm_of_nonneg hB_pos.le]
  exact (mul_le_mul_of_nonneg_left (hW u' v' hu' hv') (by positivity)).trans_eq (by ring)

private lemma isBilinearBounded_tsum {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {K : ι → κ → ℂ} {S : ℝ} {c : ℕ → ℝ} {W : ℕ → ι → κ → ℂ} (hc_sum : Summable c)
    (hW_sum : ∀ i ∈ I, ∀ j ∈ J, Summable (fun r : ℕ ↦ W r i j))
    (hW : ∀ r : ℕ, IsBilinearBounded I J K S (c r) (W r)) :
    IsBilinearBounded I J K S (∑' r : ℕ, c r) (fun i j ↦ ∑' r : ℕ, W r i j) := by
  intro u v hu hv
  have hterm_sum : ∀ i ∈ I, ∀ j ∈ J,
      Summable (fun r : ℕ ↦ u i * v j * W r i j * K i j) := fun i hi j hj ↦
    ((hW_sum i hi j hj).mul_left (u i * v j)).mul_right (K i j)
  have h_swap : ∑ i ∈ I, ∑ j ∈ J, u i * v j * (∑' r : ℕ, W r i j) * K i j =
      ∑' r : ℕ, ∑ i ∈ I, ∑ j ∈ J, u i * v j * W r i j * K i j := by
    symm
    rw [Summable.tsum_finsetSum (fun i hi ↦ summable_sum fun j hj ↦ hterm_sum i hi j hj)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Summable.tsum_finsetSum (fun j hj ↦ hterm_sum i hi j hj)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [tsum_mul_right, tsum_mul_left]
  dsimp only; rw [h_swap]
  let F : ℕ → ℂ := fun r ↦ ∑ i ∈ I, ∑ j ∈ J, u i * v j * W r i j * K i j
  have hF_le : ∀ r : ℕ, ‖F r‖ ≤ c r * S := fun r ↦ hW r u v hu hv
  have hF_norm_sum : Summable (fun r : ℕ ↦ ‖F r‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_le (hc_sum.mul_right S)
  exact (norm_tsum_le_tsum_norm hF_norm_sum).trans
    ((Summable.tsum_le_tsum hF_le hF_norm_sum (hc_sum.mul_right S)).trans_eq tsum_mul_right)

private lemma isBilinearBounded_cexp {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {K Φ : ι → κ → ℂ} {S L : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L)
    (h1 : IsBilinearBounded I J K S 1 (fun _ _ ↦ 1))
    (hstep : ∀ (c : ℝ), 0 ≤ c → ∀ (W : ι → κ → ℂ),
      IsBilinearBounded I J K S c W →
      IsBilinearBounded I J K S (L * c) (fun i j ↦ Φ i j * W i j)) :
    IsBilinearBounded I J K S (Real.exp L) (fun i j ↦ Complex.exp (Φ i j)) := by
  have hpow : ∀ r : ℕ, IsBilinearBounded I J K S (L ^ r) (fun i j ↦ (Φ i j) ^ r) := by
    intro r; induction r with
    | zero => simpa using h1
    | succ r ih => simpa [_root_.pow_succ'] using hstep (L ^ r) (by positivity) _ ih
  have hdiv : ∀ r : ℕ, IsBilinearBounded I J K S (L ^ r / (r.factorial : ℝ))
      (fun i j ↦ (Φ i j) ^ r / (r.factorial : ℂ)) := by
    intro r u v hu hv
    have hfac_pos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
    have h := isBilinearBounded_mul_sep hS (by positivity : 0 ≤ L ^ r)
      (inv_nonneg.mpr hfac_pos.le) zero_le_one
      (f := fun _ ↦ ((r.factorial : ℂ)⁻¹)) (g := fun _ ↦ 1)
      (fun _ _ ↦ by rw [norm_inv, Complex.norm_natCast]) (fun _ _ ↦ by simp) (hpow r) u v hu hv
    have heq : ∑ i ∈ I, ∑ j ∈ J, u i * v j * ((Φ i j) ^ r / (r.factorial : ℂ)) * K i j =
        ∑ i ∈ I, ∑ j ∈ J, u i * v j * (((r.factorial : ℂ)⁻¹) * 1 * (Φ i j) ^ r) * K i j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
    dsimp only at h ⊢
    exact (le_of_eq (congr_arg norm heq)).trans (h.trans_eq (by ring))
  have hsum_W : ∀ i ∈ I, ∀ j ∈ J, Summable (fun r : ℕ ↦ (Φ i j) ^ r / (r.factorial : ℂ)) :=
    fun i _ j _ ↦ Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖Φ i j‖) fun r ↦ by
      rw [norm_div, norm_pow, Complex.norm_natCast]
  have htsum := isBilinearBounded_tsum (Real.summable_pow_div_factorial L) hsum_W hdiv
  have hexp_R : (∑' r : ℕ, L ^ r / (r.factorial : ℝ)) = Real.exp L := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp_C : (fun i j ↦ ∑' r : ℕ, (Φ i j) ^ r / (r.factorial : ℂ)) =
      fun i j ↦ Complex.exp (Φ i j) := by
    ext i j; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rwa [hexp_R, hexp_C] at htsum

private lemma isBilinearBounded_stdExp_mul {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    {K : ι → κ → ℂ} {S c A B : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i ∈ I, |a i| ≤ A) (hb : ∀ j ∈ J, |b j| ≤ B)
    {W : ι → κ → ℂ} (hW : IsBilinearBounded I J K S c W) :
    IsBilinearBounded I J K S (Real.exp (2 * Real.pi * A * B) * c)
      (fun i j ↦ stdExp (a i * b j) * W i j) := by
  have hK' : IsBilinearBounded I J (fun i j ↦ W i j * K i j) (c * S) 1 (fun _ _ ↦ 1) :=
    fun u' v' hu' hv' ↦ by simpa [mul_assoc] using hW u' v' hu' hv'
  have hcexp := isBilinearBounded_cexp (I := I) (J := J) (K := fun i j ↦ W i j * K i j)
    (Φ := fun i j ↦ (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I) * (b j : ℂ))
    (S := c * S) (L := 2 * Real.pi * A * B) (by positivity) (by positivity) hK'
    (fun c' hc' W' hW' ↦ by
      have := isBilinearBounded_mul_sep (S := c * S) (by positivity) hc'
        (by positivity : 0 ≤ 2 * Real.pi * A) hB
        (f := fun i ↦ ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I) (g := fun j ↦ (b j : ℂ))
        (fun i hi ↦ by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (mul_pos two_pos Real.pi_pos)]
          exact mul_le_mul_of_nonneg_left (ha i hi) (by positivity))
        (fun j hj ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb j hj) hW'
      simpa [mul_assoc] using this)
  intro u v hu hv
  have h1 := hcexp u v hu hv
  dsimp only at h1 ⊢; rw [← mul_assoc] at h1
  refine (le_of_eq (congr_arg norm (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_))).trans h1
  rw [stdExp_def]; push_cast; ring_nf

/-! ### Finite discrete Fourier orthogonality and the one-dimensional double large sieve -/

private lemma sum_range_stdExp_mul_star {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < K₀) (hr₂ : r₂ < K₀) :
    ∑ s ∈ Finset.range K₀,
      stdExp ((r₁ : ℝ) * (s : ℝ) / (K₀ : ℝ)) *
        star (stdExp ((r₂ : ℝ) * (s : ℝ) / (K₀ : ℝ))) =
      if r₁ = r₂ then (K₀ : ℂ) else 0 := by
  have hK₀_pos : 0 < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
  let θ : ℝ := ((r₁ : ℝ) - (r₂ : ℝ)) / (K₀ : ℝ)
  have hterm : ∀ s : ℕ, stdExp ((r₁ : ℝ) * (s : ℝ) / (K₀ : ℝ)) *
      star (stdExp ((r₂ : ℝ) * (s : ℝ) / (K₀ : ℝ))) = (stdExp θ) ^ s := fun s ↦ by
    rw [star_stdExp, ← stdExp_add, ← stdExp_nat_mul]; congr 1; dsimp [θ]; ring
  simp_rw [hterm]; split_ifs with heq
  · subst heq; simp [θ]
  · have hζ_ne : stdExp θ ≠ 1 := by
      intro hζ1; rw [stdExp_def, Complex.exp_eq_one_iff] at hζ1; rcases hζ1 with ⟨n, hn⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hθ_real : θ = (n : ℝ) :=
        Complex.ofReal_injective (mul_right_cancel₀ h2pi_ne (by linear_combination hn))
      have habs_lt : |(n : ℝ)| < 1 := by
        rw [← hθ_real, show θ = ((r₁ : ℝ) - (r₂ : ℝ)) / (K₀ : ℝ) from rfl,
          abs_div, abs_of_pos hK₀_pos, div_lt_one hK₀_pos, abs_lt]
        have hr₁_r : (r₁ : ℝ) < (K₀ : ℝ) := by exact_mod_cast hr₁
        have hr₂_r : (r₂ : ℝ) < (K₀ : ℝ) := by exact_mod_cast hr₂
        have hr₁_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
        have hr₂_nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg r₂
        exact ⟨by linarith, by linarith⟩
      rcases abs_lt.mp habs_lt with ⟨hlo, hhi⟩
      have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
      have hhi' : n < (1 : ℤ) := by exact_mod_cast hhi
      have hn0 : n = 0 := by omega
      rw [hn0, Int.cast_zero] at hθ_real
      exact heq (by exact_mod_cast sub_eq_zero.mp ((div_eq_zero_iff.mp hθ_real).resolve_right
        hK₀_pos.ne'))
    have hpow : (stdExp θ) ^ K₀ = 1 := by
      rw [← stdExp_nat_mul, show (K₀ : ℝ) * θ = (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) by
        dsimp [θ]; push_cast; field_simp [hK₀_pos.ne'], stdExp_intCast]
    have hgeom := mul_geom_sum (stdExp θ) K₀
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma sum_range_norm_dft_sq {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (U : ℕ → ℂ) :
    ∑ s ∈ Finset.range K₀,
      ‖∑ r ∈ Finset.range K₀, U r * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))‖ ^ 2 =
      (K₀ : ℝ) * ∑ r ∈ Finset.range K₀, ‖U r‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hnorm_sq]
  have hlhs : ∀ s ∈ Finset.range K₀,
      (∑ r ∈ Finset.range K₀, U r * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))) *
        star (∑ r ∈ Finset.range K₀, U r * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))) =
      ∑ r₁ ∈ Finset.range K₀, ∑ r₂ ∈ Finset.range K₀,
        U r₁ * star (U r₂) * (stdExp ((r₁ : ℝ) * (s : ℝ) / (K₀ : ℝ)) *
          star (stdExp ((r₂ : ℝ) * (s : ℝ) / (K₀ : ℝ)))) := fun _ _ ↦ by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul']; ring
  rw [Finset.sum_congr rfl hlhs, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))]
  have horth : ∀ r₁ ∈ Finset.range K₀,
      ∑ r₂ ∈ Finset.range K₀, U r₁ * star (U r₂) * ∑ s ∈ Finset.range K₀,
        (stdExp ((r₁ : ℝ) * (s : ℝ) / (K₀ : ℝ)) *
          star (stdExp ((r₂ : ℝ) * (s : ℝ) / (K₀ : ℝ)))) =
      (K₀ : ℂ) * (U r₁ * star (U r₁)) := by
    intro r₁ hr₁
    have hinner : ∀ r₂ ∈ Finset.range K₀,
        U r₁ * star (U r₂) * ∑ s ∈ Finset.range K₀,
          (stdExp ((r₁ : ℝ) * (s : ℝ) / (K₀ : ℝ)) *
            star (stdExp ((r₂ : ℝ) * (s : ℝ) / (K₀ : ℝ)))) =
        if r₁ = r₂ then (K₀ : ℂ) * (U r₁ * star (U r₂)) else 0 := fun r₂ hr₂ ↦ by
      rw [sum_range_stdExp_mul_star hK₀ (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]; simp [hr₁]
  rw [Finset.sum_congr rfl horth, ← Finset.mul_sum]

private lemma norm_dft_bilinear_sq_le {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (U V : ℕ → ℂ) :
    ‖∑ r ∈ Finset.range K₀, ∑ s ∈ Finset.range K₀,
        U r * V s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))‖ ^ 2 ≤
      (K₀ : ℝ) * (∑ r ∈ Finset.range K₀, ‖U r‖ ^ 2) * (∑ s ∈ Finset.range K₀, ‖V s‖ ^ 2) := by
  let F : ℕ → ℂ := fun s ↦ ∑ r ∈ Finset.range K₀, U r * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))
  have hrewrite : ∑ r ∈ Finset.range K₀, ∑ s ∈ Finset.range K₀,
      U r * V s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) =
      ∑ s ∈ Finset.range K₀, V s * F s := Finset.sum_comm.trans
    (Finset.sum_congr rfl fun s _ ↦ by
      dsimp [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htri : ‖∑ s ∈ Finset.range K₀, V s * F s‖ ≤ ∑ s ∈ Finset.range K₀, ‖V s‖ * ‖F s‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_mul (V s) (F s)).le)
  rw [hrewrite]
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K₀) (fun s ↦ ‖V s‖)
      (fun s ↦ ‖F s‖))).trans_eq (by rw [sum_range_norm_dft_sq hK₀ U]; ring)

private lemma sum_range_mul_add {α : Type*} [AddCommMonoid α] (M : ℕ) {K₀ : ℕ} (hK₀ : 0 < K₀)
    (F : ℕ → α) :
    ∑ a ∈ Finset.range (M * K₀), F a =
      ∑ r ∈ Finset.range K₀, ∑ m ∈ Finset.range M, F (K₀ * m + r) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ K₀ * p.2 + p.1)
    (fun p hp ↦ ?_) (fun ⟨r₁, m₁⟩ hp₁ ⟨r₂, m₂⟩ hp₂ heq ↦ ?_) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  · have := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    exact Finset.mem_range.mpr (by nlinarith)
  · have hr₁' : r₁ < K₀ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
    have hr₂' : r₂ < K₀ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
    dsimp only at heq
    have hdiv := congr_arg (· / K₀) heq
    rw [Nat.mul_add_div hK₀, Nat.mul_add_div hK₀,
      Nat.div_eq_of_lt hr₁', Nat.div_eq_of_lt hr₂', add_zero, add_zero] at hdiv
    subst hdiv; exact Prod.ext (Nat.add_left_cancel heq) rfl
  · exact ⟨(a % K₀, a / K₀), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hK₀),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hK₀).mpr (Finset.mem_range.mp ha))⟩,
      Nat.div_add_mod a K₀⟩

private lemma sum_block_mod_norm_sq_le {M K₀ : ℕ} (hK₀ : 1 ≤ K₀) (U : ℕ → ℂ) :
    ∑ r ∈ Finset.range K₀, ‖∑ m ∈ Finset.range M, U (K₀ * m + r)‖ ^ 2 ≤
      (M : ℝ) * ∑ a ∈ Finset.range (M * K₀), ‖U a‖ ^ 2 := by
  rw [sum_range_mul_add M hK₀ (fun a ↦ ‖U a‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have htri : ‖∑ m ∈ Finset.range M, U (K₀ * m + r)‖ ≤
      ∑ m ∈ Finset.range M, (1 : ℝ) * ‖U (K₀ * m + r)‖ := by
    simpa using norm_sum_le (Finset.range M) (fun m ↦ U (K₀ * m + r))
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun _ ↦ (1 : ℝ))
      (fun m ↦ ‖U (K₀ * m + r)‖))).trans_eq (by simp)

private lemma sum_bucket_partition {ι : Type*} (I : Finset ι) (p : ι → ℕ) {N_grid : ℕ}
    (hp_lt : ∀ i ∈ I, p i < N_grid) (u : ι → ℂ) (f : ℕ → ℂ) :
    ∑ i ∈ I, u i * f (p i) =
      ∑ a ∈ Finset.range N_grid, (∑ i ∈ I with p i = a, u i) * f a := by
  classical
  have hpart : ∀ a ∈ Finset.range N_grid,
      (∑ i ∈ I with p i = a, u i) * f a = ∑ i ∈ I with p i = a, u i * f (p i) := fun a _ ↦
    (Finset.sum_mul _ _ _).trans
      (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2])
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hi ↦ ⟨p i, hp_lt i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ ↦ hi⟩
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun i hm₁ hm₂ ↦
      hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)

private lemma sum_bucket_norm_sq_le_spacing_card {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (u : ι → ℂ) {T : ℝ} {N_grid : ℕ} (hT : 1 ≤ T)
    (hx_nn : ∀ i ∈ I, 0 ≤ x i) (hp_lt : ∀ i ∈ I, ⌊T * x i⌋₊ < N_grid)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ 1) :
    ∑ a ∈ Finset.range N_grid, ‖∑ i ∈ I with ⌊T * x i⌋₊ = a, u i‖ ^ 2 ≤
      (((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ T⁻¹)).card : ℝ) := by
  have hT_pos : 0 < T := by positivity
  have hnorm_card : ∀ a ∈ Finset.range N_grid,
      ‖∑ i ∈ I with ⌊T * x i⌋₊ = a, u i‖ ^ 2 ≤
        (((I.filter (fun i ↦ ⌊T * x i⌋₊ = a)).card : ℝ) ^ 2) := fun a _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi ↦ hu i (Finset.mem_filter.mp hi).1)).trans_eq (by simp)) 2
  have hsum_cards : ∑ a ∈ Finset.range N_grid, (I.filter (fun i ↦ ⌊T * x i⌋₊ = a)).card ^ 2 =
      ((I ×ˢ I).filter (fun p ↦ ⌊T * x p.1⌋₊ = ⌊T * x p.2⌋₊)).card := by
    classical
    have hbi : (I ×ˢ I).filter (fun p ↦ ⌊T * x p.1⌋₊ = ⌊T * x p.2⌋₊) =
        (Finset.range N_grid).biUnion (fun a ↦
          (I.filter (fun i ↦ ⌊T * x i⌋₊ = a)) ×ˢ (I.filter (fun i ↦ ⌊T * x i⌋₊ = a))) := by
      ext ⟨i₁, i₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨⟨hi₁, hi₂⟩, heq⟩ ↦ ⟨⌊T * x i₁⌋₊, hp_lt i₁ hi₁, ⟨hi₁, rfl⟩, ⟨hi₂, heq.symm⟩⟩,
        fun ⟨_, _, ⟨hi₁, ha₁⟩, ⟨hi₂, ha₂⟩⟩ ↦ ⟨⟨hi₁, hi₂⟩, ha₁.trans ha₂.symm⟩⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_product, sq]
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ hne
        ((Finset.mem_filter.mp (Finset.mem_product.mp hm₁).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_product.mp hm₂).1).2)
  have hsub : (I ×ˢ I).filter (fun p ↦ ⌊T * x p.1⌋₊ = ⌊T * x p.2⌋₊) ⊆
      (I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ T⁻¹) := by
    rintro ⟨i₁, i₂⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hmem, heq⟩
    rcases Finset.mem_product.mp hmem with ⟨hi₁, hi₂⟩
    refine ⟨hmem, ?_⟩
    have h1_lo := Nat.floor_le (mul_nonneg hT_pos.le (hx_nn i₁ hi₁))
    have h1_hi := Nat.lt_floor_add_one (T * x i₁)
    have h2_lo : (⌊T * x i₁⌋₊ : ℝ) ≤ T * x i₂ :=
      heq ▸ Nat.floor_le (mul_nonneg hT_pos.le (hx_nn i₂ hi₂))
    have h2_hi : T * x i₂ < (⌊T * x i₁⌋₊ : ℝ) + 1 := heq ▸ Nat.lt_floor_add_one (T * x i₂)
    have habs_T : |x i₁ - x i₂| * T ≤ 1 := by
      have : |T * x i₁ - T * x i₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [← mul_sub, abs_mul, abs_of_pos hT_pos, mul_comm] at this
    rwa [inv_eq_one_div, le_div_iff₀ hT_pos]
  calc
    ∑ a ∈ Finset.range N_grid, ‖∑ i ∈ I with ⌊T * x i⌋₊ = a, u i‖ ^ 2
      ≤ ∑ a ∈ Finset.range N_grid, (((I.filter (fun i ↦ ⌊T * x i⌋₊ = a)).card : ℝ) ^ 2) :=
        Finset.sum_le_sum hnorm_card
    _ = (((I ×ˢ I).filter (fun p ↦ ⌊T * x p.1⌋₊ = ⌊T * x p.2⌋₊)).card : ℝ) := by
        exact_mod_cast hsum_cards
    _ ≤ (((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ T⁻¹)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub

private lemma isBilinearBounded_grid_dft {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) {T : ℝ} {M₁ M₂ K₀ : ℕ} (hT : 1 ≤ T) (hK₀_pos : 1 ≤ K₀)
    (hK₀_le_two_T : (K₀ : ℝ) ≤ 2 * T) (hx_nn : ∀ i ∈ I, 0 ≤ x i) (hy_nn : ∀ j ∈ J, 0 ≤ y j)
    (hp_lt : ∀ i ∈ I, ⌊T * x i⌋₊ < M₁ * K₀) (hq_lt : ∀ j ∈ J, ⌊T * y j⌋₊ < M₂ * K₀) :
    IsBilinearBounded I J
      (fun i j ↦ stdExp ((⌊T * x i⌋₊ : ℝ) * (⌊T * y j⌋₊ : ℝ) / (K₀ : ℝ)))
      (Real.sqrt (2 * (M₁ : ℝ) * (M₂ : ℝ) * T *
        (((I ×ˢ I).filter (fun pair ↦ |x pair.1 - x pair.2| ≤ T⁻¹)).card : ℝ) *
        (((J ×ˢ J).filter (fun pair ↦ |y pair.1 - y pair.2| ≤ T⁻¹)).card : ℝ)))
      1 (fun _ _ ↦ 1) := by
  intro u' v' hu' hv'
  dsimp only; rw [one_mul]
  have hK₀_r_pos : 0 < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  let p : ι → ℕ := fun i ↦ ⌊T * x i⌋₊
  let q : κ → ℕ := fun j ↦ ⌊T * y j⌋₊
  set U : ℕ → ℂ := fun a ↦ ∑ i ∈ I with p i = a, u' i
  set V : ℕ → ℂ := fun b ↦ ∑ j ∈ J with q j = b, v' j
  set U_mod : ℕ → ℂ := fun r ↦ ∑ m₁ ∈ Finset.range M₁, U (K₀ * m₁ + r)
  set V_mod : ℕ → ℂ := fun s ↦ ∑ m₂ ∈ Finset.range M₂, V (K₀ * m₂ + s)
  have hsum_eq : ∑ i ∈ I, ∑ j ∈ J, u' i * v' j * 1 *
      stdExp ((p i : ℝ) * (q j : ℝ) / (K₀ : ℝ)) =
      ∑ r ∈ Finset.range K₀, ∑ s ∈ Finset.range K₀,
        U_mod r * V_mod s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) := by
    have step1 : ∑ i ∈ I, ∑ j ∈ J, u' i * v' j * 1 *
        stdExp ((p i : ℝ) * (q j : ℝ) / (K₀ : ℝ)) =
        ∑ a ∈ Finset.range (M₁ * K₀), ∑ b ∈ Finset.range (M₂ * K₀),
          U a * V b * stdExp ((a : ℝ) * (b : ℝ) / (K₀ : ℝ)) := by
      have inner : ∀ i ∈ I, ∑ j ∈ J, u' i * v' j * 1 *
          stdExp ((p i : ℝ) * (q j : ℝ) / (K₀ : ℝ)) =
          u' i * ∑ b ∈ Finset.range (M₂ * K₀),
            V b * stdExp ((p i : ℝ) * (b : ℝ) / (K₀ : ℝ)) := fun i _ ↦ by
        rw [← sum_bucket_partition J q hq_lt v'
          (fun b ↦ stdExp ((p i : ℝ) * (b : ℝ) / (K₀ : ℝ))), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl inner,
        sum_bucket_partition I p hp_lt u'
          (fun a ↦ ∑ b ∈ Finset.range (M₂ * K₀), V b * stdExp ((a : ℝ) * (b : ℝ) / (K₀ : ℝ)))]
      exact Finset.sum_congr rfl fun a _ ↦ by
        change U a * _ = _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [step1, sum_range_mul_add M₁ hK₀_pos]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have inner2 : ∀ m₁ ∈ Finset.range M₁,
        ∑ b ∈ Finset.range (M₂ * K₀),
          U (K₀ * m₁ + r) * V b * stdExp (((K₀ * m₁ + r : ℕ) : ℝ) * (b : ℝ) / (K₀ : ℝ)) =
        U (K₀ * m₁ + r) * ∑ s ∈ Finset.range K₀,
          V_mod s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) := fun m₁ _ ↦ by
      rw [sum_range_mul_add M₂ hK₀_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hper : ∀ m₂ ∈ Finset.range M₂,
          U (K₀ * m₁ + r) * V (K₀ * m₂ + s) *
            stdExp (((K₀ * m₁ + r : ℕ) : ℝ) * ((K₀ * m₂ + s : ℕ) : ℝ) / (K₀ : ℝ)) =
          U (K₀ * m₁ + r) * V (K₀ * m₂ + s) * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) :=
        fun m₂ _ ↦ by
          have hexpand : ((K₀ * m₁ + r : ℕ) : ℝ) * ((K₀ * m₂ + s : ℕ) : ℝ) / (K₀ : ℝ) =
              (r : ℝ) * (s : ℝ) / (K₀ : ℝ) +
                (((K₀ * m₁ * m₂ + m₁ * s + m₂ * r : ℕ) : ℤ) : ℝ) := by
            push_cast; field_simp [hK₀_r_pos.ne']; ring
          rw [hexpand, stdExp_add_intCast]
      rw [Finset.sum_congr rfl hper]
      change _ = U (K₀ * m₁ + r) * (V_mod s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)))
      have hV_pull : V_mod s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) =
          ∑ m₂ ∈ Finset.range M₂, V (K₀ * m₂ + s) * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ)) :=
        Finset.sum_mul _ _ _
      rw [hV_pull, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl inner2, ← Finset.sum_mul]
    change _ = ∑ s ∈ Finset.range K₀, U_mod r * V_mod s * stdExp ((r : ℝ) * (s : ℝ) / (K₀ : ℝ))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]
  have hU_le := (sum_block_mod_norm_sq_le hK₀_pos U).trans (mul_le_mul_of_nonneg_left
    (sum_bucket_norm_sq_le_spacing_card I x u' hT hx_nn hp_lt hu') (Nat.cast_nonneg M₁))
  have hV_le := (sum_block_mod_norm_sq_le hK₀_pos V).trans (mul_le_mul_of_nonneg_left
    (sum_bucket_norm_sq_le_spacing_card J y v' hT hy_nn hq_lt hv') (Nat.cast_nonneg M₂))
  have hUV := mul_le_mul hU_le hV_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hKUV := mul_le_mul hK₀_le_two_T hUV
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  have hdft := (norm_dft_bilinear_sq_le hK₀_pos U_mod V_mod).trans_eq (mul_assoc _ _ _)
  exact Real.le_sqrt_of_sq_le ((hdft.trans hKUV).trans_eq (by ring))

/-- **Bombieri--Iwaniec One-Dimensional Double Large Sieve**: for all interval lengths
$L_1, L_2 \ge 0$, there exists $C > 0$ such that for any finite index sets $I, J$, points
$x : \iota \to [0, L_1]$ and $y : \kappa \to [0, L_2]$, unit-bounded complex weights $u, v$, and
$T \ge 1$,
$\bigl|\sum_{i \in I} \sum_{j \in J} u_i v_j e(T x_i y_j)\bigr|^2
  \le C T \cdot \#\{(i_1, i_2) \in I^2 : |x_{i_1} - x_{i_2}| \le T^{-1}\}
          \cdot \#\{(j_1, j_2) \in J^2 : |y_{j_1} - y_{j_2}| \le T^{-1}\}$. -/
theorem exists_doubleLargeSieve_bound (L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι κ : Type*} (I : Finset ι) (J : Finset κ)
        (x : ι → ℝ) (y : κ → ℝ) (u : ι → ℂ) (v : κ → ℂ) (T : ℝ),
        1 ≤ T →
        (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ L₁) →
        (∀ j ∈ J, 0 ≤ y j ∧ y j ≤ L₂) →
        (∀ i ∈ I, ‖u i‖ ≤ 1) →
        (∀ j ∈ J, ‖v j‖ ≤ 1) →
        ‖∑ i ∈ I, ∑ j ∈ J, u i * v j * stdExp (T * x i * y j)‖ ^ 2 ≤
          C * T *
            (((I ×ˢ I).filter (fun p ↦ |x p.1 - x p.2| ≤ T⁻¹)).card : ℝ) *
            (((J ×ˢ J).filter (fun q ↦ |y q.1 - y q.2| ≤ T⁻¹)).card : ℝ) := by
  let M₁ : ℕ := ⌊L₁⌋₊ + 1
  let M₂ : ℕ := ⌊L₂⌋₊ + 1
  let E : ℝ := Real.exp (2 * Real.pi * L₁ * L₂) *
    Real.exp (2 * Real.pi * L₁ * 1) * Real.exp (2 * Real.pi * 1 * L₂)
  let C : ℝ := E ^ 2 * 2 * (M₁ : ℝ) * (M₂ : ℝ)
  refine ⟨C, by dsimp [C, E, M₁, M₂]; positivity, ?_⟩
  intro ι κ I J x y u v T hT hx hy hu hv
  have hT_pos : 0 < T := by positivity
  let K₀ : ℕ := ⌈T⌉₊
  have hK₀_pos : 1 ≤ K₀ := Nat.ceil_pos.mpr hT_pos
  have hT_le_K₀ : T ≤ (K₀ : ℝ) := Nat.le_ceil T
  have hK₀_le_two_T : (K₀ : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one hT_pos.le]
  let p : ι → ℕ := fun i ↦ ⌊T * x i⌋₊
  let q : κ → ℕ := fun j ↦ ⌊T * y j⌋₊
  have hp_lt : ∀ i ∈ I, p i < M₁ * K₀ := fun i hi ↦ by
    have hxi_lt : x i < (M₁ : ℝ) := (hx i hi).2.trans_lt
      ((Nat.lt_floor_add_one L₁).trans_eq (by dsimp [M₁]; push_cast; rfl))
    exact (Nat.floor_lt (mul_nonneg hT_pos.le (hx i hi).1)).mpr
      ((mul_lt_mul_of_pos_left hxi_lt hT_pos).trans_le
        ((mul_le_mul_of_nonneg_right hT_le_K₀ (Nat.cast_nonneg M₁)).trans_eq
          (by push_cast; ring)))
  have hq_lt : ∀ j ∈ J, q j < M₂ * K₀ := fun j hj ↦ by
    have hyj_lt : y j < (M₂ : ℝ) := (hy j hj).2.trans_lt
      ((Nat.lt_floor_add_one L₂).trans_eq (by dsimp [M₂]; push_cast; rfl))
    exact (Nat.floor_lt (mul_nonneg hT_pos.le (hy j hj).1)).mpr
      ((mul_lt_mul_of_pos_left hyj_lt hT_pos).trans_le
        ((mul_le_mul_of_nonneg_right hT_le_K₀ (Nat.cast_nonneg M₂)).trans_eq
          (by push_cast; ring)))
  let cardI : ℝ := (((I ×ˢ I).filter (fun pair ↦ |x pair.1 - x pair.2| ≤ T⁻¹)).card : ℝ)
  let cardJ : ℝ := (((J ×ˢ J).filter (fun pair ↦ |y pair.1 - y pair.2| ≤ T⁻¹)).card : ℝ)
  let S : ℝ := Real.sqrt (2 * (M₁ : ℝ) * (M₂ : ℝ) * T * cardI * cardJ)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let K_grid : ι → κ → ℂ := fun i j ↦ stdExp ((p i : ℝ) * (q j : ℝ) / (K₀ : ℝ))
  have hK₀_r_pos : 0 < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  have hbase : IsBilinearBounded I J K_grid S 1 (fun _ _ ↦ 1) :=
    isBilinearBounded_grid_dft I J x y hT hK₀_pos hK₀_le_two_T
      (fun i hi ↦ (hx i hi).1) (fun j hj ↦ (hy j hj).1) hp_lt hq_lt
  let a₁ : ι → ℝ := fun i ↦ (p i : ℝ) / T
  let b₁ : κ → ℝ := fun j ↦ (q j : ℝ) * (1 - T / (K₀ : ℝ))
  let a₂ : ι → ℝ := fun i ↦ (p i : ℝ) / T
  let b₂ : κ → ℝ := fun j ↦ T * (y j - (q j : ℝ) / T)
  let a₃ : ι → ℝ := fun i ↦ T * (x i - (p i : ℝ) / T)
  let b₃ : κ → ℝ := fun j ↦ y j
  have ha₁ : ∀ i ∈ I, |a₁ i| ≤ L₁ := fun i hi ↦ by
    dsimp [a₁, p]; rw [abs_of_nonneg (by positivity), div_le_iff₀' hT_pos]
    exact (Nat.floor_le (mul_nonneg hT_pos.le (hx i hi).1)).trans
      (mul_le_mul_of_nonneg_left (hx i hi).2 hT_pos.le)
  have hb₁ : ∀ j ∈ J, |b₁ j| ≤ L₂ := fun j hj ↦ by
    dsimp [b₁, q]
    have h1_nn : 0 ≤ 1 - T / (K₀ : ℝ) := sub_nonneg.mpr ((div_le_one hK₀_r_pos).mpr hT_le_K₀)
    have h1_le : 1 - T / (K₀ : ℝ) ≤ T⁻¹ := by
      have hdiff_le : (K₀ : ℝ) - T ≤ 1 := by linarith [Nat.ceil_lt_add_one hT_pos.le]
      rw [show 1 - T / (K₀ : ℝ) = ((K₀ : ℝ) - T) / (K₀ : ℝ) by field_simp [hK₀_r_pos.ne']]
      exact (div_le_div_of_nonneg_right hdiff_le hK₀_r_pos.le).trans
        ((one_div_le_one_div_of_le hT_pos hT_le_K₀).trans_eq (one_div T))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg h1_nn]
    have hq_le := (Nat.floor_le (mul_nonneg hT_pos.le (hy j hj).1)).trans
      (mul_le_mul_of_nonneg_left (hy j hj).2 hT_pos.le)
    exact (mul_le_mul hq_le h1_le h1_nn (by positivity)).trans_eq (by field_simp [hT_pos.ne'])
  have hb₂ : ∀ j ∈ J, |b₂ j| ≤ 1 := fun j hj ↦ by
    dsimp [b₂, q]
    rw [show T * (y j - (⌊T * y j⌋₊ : ℝ) / T) = T * y j - (⌊T * y j⌋₊ : ℝ) by
      field_simp [hT_pos.ne']]
    exact abs_le.mpr ⟨by linarith [Nat.floor_le (mul_nonneg hT_pos.le (hy j hj).1)],
      by linarith [Nat.lt_floor_add_one (T * y j)]⟩
  have ha₃ : ∀ i ∈ I, |a₃ i| ≤ 1 := fun i hi ↦ by
    dsimp [a₃, p]
    rw [show T * (x i - (⌊T * x i⌋₊ : ℝ) / T) = T * x i - (⌊T * x i⌋₊ : ℝ) by
      field_simp [hT_pos.ne']]
    exact abs_le.mpr ⟨by linarith [Nat.floor_le (mul_nonneg hT_pos.le (hx i hi).1)],
      by linarith [Nat.lt_floor_add_one (T * x i)]⟩
  have hb₃ : ∀ j ∈ J, |b₃ j| ≤ L₂ := fun j hj ↦ by
    dsimp [b₃]; rw [abs_of_nonneg (hy j hj).1]; exact (hy j hj).2
  have hp1 := isBilinearBounded_stdExp_mul hS_nn zero_le_one hL₁ hL₂ ha₁ hb₁ hbase
  have hp2 := isBilinearBounded_stdExp_mul hS_nn (by positivity) hL₁ zero_le_one ha₁ hb₂ hp1
  have hp3 := isBilinearBounded_stdExp_mul hS_nn (by positivity) zero_le_one hL₂ ha₃ hb₃ hp2
  have hphase : ∀ i j,
      (stdExp (a₃ i * b₃ j) * (stdExp (a₂ i * b₂ j) * (stdExp (a₁ i * b₁ j) * 1))) * K_grid i j =
      stdExp (T * x i * y j) := fun i j ↦ by
    dsimp [K_grid, a₁, b₁, a₂, b₂, a₃, b₃]
    rw [mul_one, ← stdExp_add, ← stdExp_add, ← stdExp_add]
    congr 1; field_simp [hT_pos.ne', hK₀_r_pos.ne']; ring
  have hnorm_bound : ‖∑ i ∈ I, ∑ j ∈ J, u i * v j * stdExp (T * x i * y j)‖ ≤ E * S := by
    have h3 := hp3 u v hu hv
    dsimp only at h3
    have heq_sum : ∑ i ∈ I, ∑ j ∈ J, u i * v j * stdExp (T * x i * y j) =
        ∑ i ∈ I, ∑ j ∈ J, u i * v j *
          (stdExp (a₃ i * b₃ j) * (stdExp (a₂ i * b₂ j) * (stdExp (a₁ i * b₁ j) * 1))) *
          K_grid i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc (u i * v j), hphase i j]
    exact (le_of_eq (congr_arg norm heq_sum)).trans (h3.trans_eq (by dsimp [E]; ring))
  have hS_sq : S ^ 2 = 2 * (M₁ : ℝ) * (M₂ : ℝ) * T * cardI * cardJ :=
    Real.sq_sqrt (by dsimp [cardI, cardJ]; positivity)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm_bound 2).trans_eq (mul_pow E S 2)).trans_eq
    (by rw [hS_sq]; dsimp [C]; ring)

/-! ### Small-perturbation power-series variable separation -/

private lemma trilinear_perturbation_geom_series {α β γ X H M N δ : ℝ}
    (hH : 0 < H) (hM : 0 < M) (hN : 0 < N) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : |δ| ≤ (1 / 2) * M ^ β * N ^ γ) {h m n : ℕ} (hm_gt : M < (m : ℝ)) (hn_gt : N < (n : ℝ)) :
    let D₀ : ℝ := M ^ β * N ^ γ
    let f_term : ℕ → ℂ := fun k ↦ Complex.I *
      ((-(2 * Real.pi * (X * δ / D₀) * (-δ / D₀) ^ k *
        (((h : ℝ) / H) ^ α * (N ^ γ / (n : ℝ) ^ γ) ^ (k + 2))) : ℝ) : ℂ)
    let g_term : ℕ → ℂ := fun k ↦ (((M ^ β / (m : ℝ) ^ β) ^ (k + 2) : ℝ) : ℂ)
    Summable (fun k : ℕ ↦ f_term k * g_term k) ∧
      (∑' k : ℕ, f_term k * g_term k) =
        2 * Real.pi * Complex.I *
          ((X * (D₀ / H ^ α) * ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ)) -
            X * (D₀ / H ^ α) * ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ)) : ℝ) : ℂ) := by
  intro D₀ f_term g_term
  have hm_pos : 0 < (m : ℝ) := hM.trans hm_gt
  have hn_pos : 0 < (n : ℝ) := hN.trans hn_gt
  let D : ℝ := (m : ℝ) ^ β * (n : ℝ) ^ γ
  have hD_pos : 0 < D := mul_pos (Real.rpow_pos_of_pos hm_pos β) (Real.rpow_pos_of_pos hn_pos γ)
  have hD₀_le_D : D₀ ≤ D := mul_le_mul (Real.rpow_le_rpow hM.le hm_gt.le hβ.le)
    (Real.rpow_le_rpow hN.le hn_gt.le hγ.le) (by positivity) (by positivity)
  have hδ_lt : |δ| < D := by dsimp [D₀] at hD₀_le_D; linarith
  have hDδ_pos : 0 < D + δ := by linarith [neg_abs_le δ]
  let r : ℝ := -δ / D
  have hr_abs : |r| < 1 := by
    dsimp [r]; rw [abs_div, abs_neg, abs_of_pos hD_pos, div_lt_one hD_pos]; exact hδ_lt
  have hHα_pos : 0 < H ^ α := Real.rpow_pos_of_pos hH α
  let pref_R : ℝ := -(2 * Real.pi * (X * D₀ / H ^ α) * ((h : ℝ) ^ α * δ / D ^ 2))
  have hterm_C : ∀ k : ℕ, f_term k * g_term k = Complex.I * ((pref_R * r ^ k : ℝ) : ℂ) := fun k ↦ by
    dsimp only [f_term, g_term]
    rw [mul_assoc, ← Complex.ofReal_mul]
    congr 2
    dsimp only [pref_R, r, D, D₀]
    rw [Real.div_rpow (Nat.cast_nonneg h) hH.le α,
      div_pow, div_pow, div_pow, div_pow, _root_.pow_add, _root_.pow_add]
    field_simp [(Real.rpow_pos_of_pos hm_pos β).ne', (Real.rpow_pos_of_pos hn_pos γ).ne',
      (Real.rpow_pos_of_pos hM β).ne', (Real.rpow_pos_of_pos hN γ).ne', hHα_pos.ne']
    ring
  have hsum_R_eq : pref_R * (1 - r)⁻¹ = 2 * Real.pi *
      (X * (D₀ / H ^ α) * ((h : ℝ) ^ α / (D + δ)) - X * (D₀ / H ^ α) * ((h : ℝ) ^ α / D)) := by
    have h1mr_pos : 0 < 1 - r := by linarith [le_abs_self r]
    dsimp only [pref_R, r]
    field_simp [hD_pos.ne', hDδ_pos.ne', h1mr_pos.ne', hHα_pos.ne']; ring
  simp_rw [hterm_C]
  have hgeom_C : Summable (fun k : ℕ ↦ ((pref_R * r ^ k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable ((summable_geometric_of_abs_lt_one hr_abs).mul_left pref_R)
  refine ⟨hgeom_C.mul_left Complex.I, ?_⟩
  rw [tsum_mul_left, ← Complex.ofReal_tsum, tsum_mul_left,
    tsum_geometric_of_abs_lt_one hr_abs, hsum_R_eq]
  dsimp only [D]; push_cast; ring

/-- **Small-Perturbation Power-Series Variable Separation**: for exponents
$\alpha, \beta, \gamma > 0$, frequency scale $X > 0$, dyadic scales $H, M, N \ge 1$, and
denominator shift $|\delta| \le \frac{1}{2} M^\beta N^\gamma$ satisfying
$X |\delta| / (M^\beta N^\gamma) \le B$, any uniform upper bound $S$ on the unperturbed trilinear
monomial exponential sum over all unit-bounded weights $a'(h, n)$ and $b'(m)$ implies the upper
bound $\exp(4 \pi 2^\alpha B) S$ on the denominator-perturbed sum with $m^\beta n^\gamma + \delta$.
-/
theorem norm_trilinear_perturbed_le_mul_of_unperturbed
    {α β γ X H M N δ B S : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hX : 0 < X)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hδ : |δ| ≤ (1 / 2) * M ^ β * N ^ γ)
    (hB : X * |δ| / (M ^ β * N ^ γ) ≤ B)
    (hS : ∀ (a' : ℕ → ℕ → ℂ) (b' : ℕ → ℂ),
      (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a' h n‖ ≤ 1) →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b' m‖ ≤ 1) →
      ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          a' h n * b' m *
            stdExp (X * (M ^ β * N ^ γ / H ^ α) *
              ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ)))‖ ≤ S)
    (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    (ha : ∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1)
    (hb : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) :
    ‖∑ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        a h n * b m *
          stdExp (X * (M ^ β * N ^ γ / H ^ α) *
            ((h : ℝ) ^ α / ((m : ℝ) ^ β * (n : ℝ) ^ γ + δ)))‖ ≤
      Real.exp (4 * Real.pi * (2 : ℝ) ^ α * B) * S := by
  have hH_pos : 0 < H := by positivity
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  let D₀ : ℝ := M ^ β * N ^ γ
  have hD₀_pos : 0 < D₀ := mul_pos (Real.rpow_pos_of_pos hM_pos β) (Real.rpow_pos_of_pos hN_pos γ)
  have hB_nn : 0 ≤ B := le_trans (by dsimp [D₀] at *; positivity) hB
  have hS_nn : 0 ≤ S := by simpa using hS (fun _ _ ↦ 0) (fun _ ↦ 0) (by simp) (by simp)
  let IH : Finset ℕ := Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊
  let IM : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let IN : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let IHN : Finset (ℕ × ℕ) := IH ×ˢ IN
  let Φ₀ : ℕ × ℕ → ℕ → ℝ := fun p m ↦
    X * (D₀ / H ^ α) * ((p.1 : ℝ) ^ α / ((m : ℝ) ^ β * (p.2 : ℝ) ^ γ))
  let Φ_pert : ℕ × ℕ → ℕ → ℝ := fun p m ↦
    X * (D₀ / H ^ α) * ((p.1 : ℝ) ^ α / ((m : ℝ) ^ β * (p.2 : ℝ) ^ γ + δ))
  let K₀ : ℕ × ℕ → ℕ → ℂ := fun p m ↦ stdExp (Φ₀ p m)
  have h_rearrange : ∀ (u : ℕ × ℕ → ℂ) (v : ℕ → ℂ) (F : ℕ × ℕ → ℕ → ℂ),
      ∑ p ∈ IHN, ∑ m ∈ IM, u p * v m * F p m =
        ∑ h ∈ IH, ∑ m ∈ IM, ∑ n ∈ IN, u (h, n) * v m * F (h, n) m := fun u v F ↦ by
    dsimp [IHN]; rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hbase : IsBilinearBounded IHN IM K₀ S 1 (fun _ _ ↦ 1) := by
    intro u v hu hv
    dsimp only; rw [one_mul]; simp_rw [mul_one]; rw [h_rearrange]
    exact hS (fun h n ↦ u (h, n)) v
      (fun h hh n hn ↦ hu (h, n) (Finset.mem_product.mpr ⟨hh, hn⟩)) hv
  let L : ℝ := 4 * Real.pi * (2 : ℝ) ^ α * B
  let f_real : ℕ → ℕ × ℕ → ℝ := fun k p ↦
    -(2 * Real.pi * (X * δ / D₀) * (-δ / D₀) ^ k *
      (((p.1 : ℝ) / H) ^ α * (N ^ γ / (p.2 : ℝ) ^ γ) ^ (k + 2)))
  let g_real : ℕ → ℕ → ℝ := fun k m ↦ (M ^ β / (m : ℝ) ^ β) ^ (k + 2)
  let f_term : ℕ → ℕ × ℕ → ℂ := fun k p ↦ Complex.I * (f_real k p : ℂ)
  let g_term : ℕ → ℕ → ℂ := fun k m ↦ (g_real k m : ℂ)
  let c_term : ℕ → ℝ := fun k ↦ 2 * Real.pi * (2 : ℝ) ^ α * (X * |δ| / D₀) * (1 / 2 : ℝ) ^ k
  have hf_bound : ∀ k : ℕ, ∀ p ∈ IHN, ‖f_term k p‖ ≤ c_term k := by
    intro k ⟨h, n⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hh, hn⟩
    rcases mem_Ioc_floor_two_mul_bounds hH hh with ⟨_, hH_lt, hh_le⟩
    rcases mem_Ioc_floor_two_mul_bounds hN hn with ⟨_, hN_lt, _⟩
    have hh_pos : 0 < (h : ℝ) := hH_pos.trans hH_lt
    have hn_pos : 0 < (n : ℝ) := hN_pos.trans hN_lt
    have hh_div : ((h : ℝ) / H) ^ α ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hH_pos).mpr (by linarith)) hα.le
    have hn_pow : (N ^ γ / (n : ℝ) ^ γ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_one (Real.rpow_pos_of_pos hn_pos γ)).mpr
        (Real.rpow_le_rpow hN_pos.le hN_lt.le hγ.le))
    have hδ_ratio : |-δ / D₀| ≤ 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos hD₀_pos]
      exact (div_le_iff₀ hD₀_pos).mpr (by dsimp [D₀]; linarith)
    have hδ_pow : |-δ / D₀| ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (abs_nonneg (-δ / D₀)) hδ_ratio k
    have hprod_nn : 0 ≤ ((h : ℝ) / H) ^ α * (N ^ γ / (n : ℝ) ^ γ) ^ (k + 2) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hh_pos.le hH_pos.le) α) (by positivity)
    dsimp only [f_term, f_real, c_term]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos),
      abs_div, abs_mul, abs_of_pos hX, abs_of_pos hD₀_pos, abs_pow, abs_of_nonneg hprod_nn]
    have hprod1 : ((h : ℝ) / H) ^ α * (N ^ γ / (n : ℝ) ^ γ) ^ (k + 2) ≤ (2 : ℝ) ^ α :=
      (mul_le_of_le_one_right (Real.rpow_nonneg (div_nonneg hh_pos.le hH_pos.le) α) hn_pow).trans
        hh_div
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hδ_pow (by positivity)) hprod1
      hprod_nn (by positivity)).trans_eq (by ring)
  have hg_bound : ∀ k : ℕ, ∀ m ∈ IM, ‖g_term k m‖ ≤ 1 := by
    intro k m hm
    rcases mem_Ioc_floor_two_mul_bounds hM hm with ⟨_, hM_lt, _⟩
    have hm_pos : 0 < (m : ℝ) := hM_pos.trans hM_lt
    dsimp only [g_term, g_real]; rw [Complex.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) ((div_le_one (Real.rpow_pos_of_pos hm_pos β)).mpr
      (Real.rpow_le_rpow hM_pos.le hM_lt.le hβ.le))
  let Φ_diff : ℕ × ℕ → ℕ → ℂ := fun p m ↦
    2 * Real.pi * Complex.I * ((Φ_pert p m - Φ₀ p m : ℝ) : ℂ)
  have hΦ_series : ∀ p ∈ IHN, ∀ m ∈ IM,
      Summable (fun k : ℕ ↦ f_term k p * g_term k m) ∧
        (∑' k : ℕ, f_term k p * g_term k m) = Φ_diff p m := by
    rintro ⟨h, n⟩ hp m hm
    exact trilinear_perturbation_geom_series hH_pos hM_pos hN_pos hβ hγ hδ
      (mem_Ioc_floor_two_mul_bounds hM hm).2.1
      (mem_Ioc_floor_two_mul_bounds hN (Finset.mem_product.mp hp).2).2.1
  have hstep : ∀ (c : ℝ), 0 ≤ c → ∀ (W : ℕ × ℕ → ℕ → ℂ),
      IsBilinearBounded IHN IM K₀ S c W →
      IsBilinearBounded IHN IM K₀ S (L * c) (fun p m ↦ Φ_diff p m * W p m) := by
    intro c hc W hW
    have hterm_b : ∀ k : ℕ, IsBilinearBounded IHN IM K₀ S (c_term k * 1 * c)
        (fun p m ↦ f_term k p * g_term k m * W p m) := fun k ↦
      isBilinearBounded_mul_sep hS_nn hc (by dsimp [c_term]; positivity) zero_le_one
        (hf_bound k) (hg_bound k) hW
    have hc_sum : Summable (fun k : ℕ ↦ c_term k * 1 * c) :=
      ((summable_geometric_two.mul_left (2 * Real.pi * (2 : ℝ) ^ α * (X * |δ| / D₀))).mul_right
        1).mul_right c
    have hW_sum : ∀ p ∈ IHN, ∀ m ∈ IM,
        Summable (fun k : ℕ ↦ f_term k p * g_term k m * W p m) := fun p hp m hm ↦
      (hΦ_series p hp m hm).1.mul_right (W p m)
    have hts := isBilinearBounded_tsum hc_sum hW_sum hterm_b
    have hts_val : (∑' k : ℕ, c_term k * 1 * c) ≤ L * c := by
      have h1 : (fun k : ℕ ↦ c_term k * 1 * c) =
          fun k : ℕ ↦ (2 * Real.pi * (2 : ℝ) ^ α * (X * |δ| / D₀) * c) * (1 / 2 : ℝ) ^ k := by
        ext k; dsimp [c_term]; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]; dsimp [L]
      have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * Real.pi * (2 : ℝ) ^ α)
      nlinarith
    have hts_mono := isBilinearBounded_mono hS_nn hts_val hts
    intro u v hu hv
    have hbound := hts_mono u v hu hv
    dsimp only at hbound ⊢
    refine (le_of_eq (congr_arg norm (Finset.sum_congr rfl fun p hp ↦
      Finset.sum_congr rfl fun m hm ↦ ?_))).trans hbound
    rw [← (hΦ_series p hp m hm).2, tsum_mul_right]
  have hcexp := isBilinearBounded_cexp hS_nn (by dsimp [L]; positivity) hbase hstep
  let u_a : ℕ × ℕ → ℂ := fun p ↦ a p.1 p.2
  have hu_a : ∀ p ∈ IHN, ‖u_a p‖ ≤ 1 := fun ⟨h, n⟩ hp ↦
    ha h (Finset.mem_product.mp hp).1 n (Finset.mem_product.mp hp).2
  have hfinal := hcexp u_a b hu_a hb
  dsimp only at hfinal
  have hfinal' : ‖∑ h ∈ IH, ∑ m ∈ IM, ∑ n ∈ IN,
      u_a (h, n) * b m * (Complex.exp (Φ_diff (h, n) m) * K₀ (h, n) m)‖ ≤ Real.exp L * S := by
    have heq := h_rearrange u_a b (fun p m ↦ Complex.exp (Φ_diff p m) * K₀ p m)
    have heq2 : ∑ p ∈ IHN, ∑ m ∈ IM, u_a p * b m * Complex.exp (Φ_diff p m) * K₀ p m =
        ∑ p ∈ IHN, ∑ m ∈ IM, u_a p * b m * (Complex.exp (Φ_diff p m) * K₀ p m) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [heq2, heq] at hfinal
  refine (le_of_eq (congr_arg norm (Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_))).trans hfinal'
  have hexp_eq : Complex.exp (Φ_diff (h, n) m) * K₀ (h, n) m = stdExp (Φ_pert (h, n) m) := by
    have hdiff : Complex.exp (Φ_diff (h, n) m) = stdExp (Φ_pert (h, n) m - Φ₀ (h, n) m) := by
      dsimp only [Φ_diff]; rw [stdExp_def]
    rw [hdiff]; dsimp only [K₀]; rw [← stdExp_add, sub_add_cancel]
  rw [← hexp_eq]

end CircleMethod
