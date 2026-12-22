module

public import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Formal Laurent Dissection, Theta Brackets, Quintuple Series, and Liu--Yang Identity

This module establishes the formal `LaurentSeries` infrastructure for $d$-dissections of Laurent
series, bilateral theta brackets $\langle u X^x; X^y \rangle_\infty$, Watson's quintuple product
series $Q(X^x, X^y)$, and the Liu--Yang product-to-sum identity for sums of two squares
$p = m^2 + n^2$ with $\gcd(m, n) = 1$.

## Main declarations

* Formal Laurent $d$-dissection (`LaurentSeries`): `LaurentSeries.bddBelow_support_dissect`,
  `LaurentSeries.dissect`, `LaurentSeries.dissect_def`, `LaurentSeries.coeff_dissect`,
  `LaurentSeries.dissect_zero`, `LaurentSeries.dissect_add`, `LaurentSeries.dissect_neg`,
  `LaurentSeries.dissect_sub`, `LaurentSeries.dissect_smul`, `LaurentSeries.dissect_sum`,
  `LaurentSeries.dissect_single`, `LaurentSeries.dissect_mul_expand`,
  `LaurentSeries.dissect_single_mul_expand`, `LaurentSeries.dissectComponent`,
  `LaurentSeries.dissectComponent_def`, `LaurentSeries.coeff_dissectComponent`,
  `LaurentSeries.dissectComponent_zero`, `LaurentSeries.dissectComponent_add`,
  `LaurentSeries.dissectComponent_neg`, `LaurentSeries.dissectComponent_sub`,
  `LaurentSeries.dissectComponent_smul`, `LaurentSeries.dissectComponent_sum`,
  `LaurentSeries.dissectComponent_eq_of_modEq`, `LaurentSeries.sum_dissectComponent_eq`,
  `LaurentSeries.dissectComponent_mul_expand`, `LaurentSeries.dissectComponent_single_mul_expand`,
  `LaurentSeries.dissectComponent_eq_zero_iff`.
* Quadratic exponent bounds and product coefficient helper (`LaurentSeries`):
  `LaurentSeries.quad_exp_ge`, `LaurentSeries.quad_exp_bound`,
  `LaurentSeries.finite_support_thetaBracket_term`, `LaurentSeries.bddBelow_support_thetaBracket`,
  `LaurentSeries.coeff_mul_eq_sum_Icc`.
* Formal theta brackets, Liu--Yang identity, and quintuple series (`LaurentSeries`):
  `LaurentSeries.thetaBracket`, `LaurentSeries.thetaBracket_def`,
  `LaurentSeries.coeff_thetaBracket`, `LaurentSeries.thetaBracket_shift`,
  `LaurentSeries.thetaBracket_reflect`, `LaurentSeries.thetaBracket_zero_one`,
  `LaurentSeries.thetaBracket_mul_y_one`, `LaurentSeries.two_dvd_coeff_thetaBracket_neg_one`,
  `LaurentSeries.thetaBracket_expand`, `LaurentSeries.thetaBracket_map`,
  `LaurentSeries.liuYang_exp_identity`, `LaurentSeries.liuYangEquiv`,
  `LaurentSeries.liuYangEquiv_apply`, `LaurentSeries.thetaBracket_liuYang`,
  `LaurentSeries.quintupleSeries`, `LaurentSeries.quintupleSeries_def`,
  `LaurentSeries.quintupleSeries_shift`, `LaurentSeries.quintupleSeries_reflect`,
  `LaurentSeries.quintupleSeries_eq_neg_mul_reflect`, `LaurentSeries.quintupleSeries_zero`,
  `LaurentSeries.quintupleSeries_mul_y`, `LaurentSeries.quintupleSeries_expand`,
  `LaurentSeries.coeff_quintupleSeries_eq_finsum`, `LaurentSeries.coeff_quintupleSeries_witness`.

## References

* Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye, *The $p$-Dissection of a Product
  of Quintuple Products*, arXiv:2603.04666 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LaurentSeries PowerSeries

/-! ### Part 1: Formal Laurent $d$-Dissection -/

namespace LaurentSeries

section DissectSemiring

variable {R : Type*} [Semiring R]

/-- The support of the $(d, r)$-dissection of any formal Laurent series is bounded below. -/
theorem bddBelow_support_dissect (d : ℕ+) (r : ℤ) (f : R⸨X⸩) :
    BddBelow (Function.support fun k : ℤ ↦ f.coeff ((d : ℤ) * k + r)) := by
  have hbdd : BddBelow f.support := by
    by_cases hne : f.support.Nonempty
    · exact ⟨f.isPWO_support.isWF.min hne, fun a ha ↦ f.isPWO_support.isWF.min_le hne ha⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact bddBelow_empty
  obtain ⟨m, hm⟩ := hbdd
  refine ⟨(m - r) / (d : ℤ) - 1, fun k hk ↦ ?_⟩
  have hmk : m ≤ (d : ℤ) * k + r := hm hk
  have hd : (0 : ℤ) < d := by exact_mod_cast d.pos
  have hdiv : (m - r) / (d : ℤ) ≤ k := (Int.ediv_le_iff_le_mul hd).mpr (by linarith)
  linarith

/-- The $(d, r)$-dissection $\sum_{k \in \mathbb{Z}} ([X^{d k + r}] f) X^k \in R\mathopen{\lParen}
X \mathclose{\rParen}$ of a formal Laurent series `f`, for `d : ℕ+` and `r : ℤ`. -/
noncomputable def dissect (d : ℕ+) (r : ℤ) (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.ofSuppBddBelow (fun k : ℤ ↦ f.coeff ((d : ℤ) * k + r))
    (bddBelow_support_dissect d r f)

/-- Definitional unfolding of `LaurentSeries.dissect`. -/
theorem dissect_def (d : ℕ+) (r : ℤ) (f : R⸨X⸩) :
    dissect d r f = HahnSeries.ofSuppBddBelow (fun k : ℤ ↦ f.coeff ((d : ℤ) * k + r))
      (bddBelow_support_dissect d r f) :=
  rfl

@[simp, grind =]
theorem coeff_dissect (d : ℕ+) (r : ℤ) (f : R⸨X⸩) (k : ℤ) :
    (dissect d r f).coeff k = f.coeff ((d : ℤ) * k + r) :=
  rfl

@[simp, grind =]
theorem dissect_zero (d : ℕ+) (r : ℤ) : dissect d r (0 : R⸨X⸩) = 0 := by
  ext k; simp

@[simp, grind =]
theorem dissect_add (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissect d r (f + g) = dissect d r f + dissect d r g := by
  ext k; simp

@[simp, grind =]
theorem dissect_smul {M : Type*} [SMulZeroClass M R] (d : ℕ+) (r : ℤ) (c : M) (f : R⸨X⸩) :
    dissect d r (c • f) = c • dissect d r f := by
  ext k; simp

@[simp, grind =]
theorem dissect_sum {ι : Type*} (d : ℕ+) (r : ℤ) (s : Finset ι) (f : ι → R⸨X⸩) :
    dissect d r (∑ i ∈ s, f i) = ∑ i ∈ s, dissect d r (f i) := by
  ext k; simp

/-- The $(d, r)$-dissection of a single Laurent monomial `HahnSeries.single e c`. -/
theorem dissect_single (d : ℕ+) (r e : ℤ) (c : R) :
    dissect d r (HahnSeries.single e c) =
      if (d : ℤ) ∣ (e - r) then HahnSeries.single ((e - r) / (d : ℤ)) c else 0 := by
  ext k
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast d.ne_zero
  rw [coeff_dissect, HahnSeries.coeff_single]
  by_cases hdvd : (d : ℤ) ∣ (e - r)
  · rw [ite_eq_left hdvd, HahnSeries.coeff_single]
    obtain ⟨j, hj⟩ := hdvd
    rw [hj, Int.mul_ediv_cancel_left _ hd]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, ite_eq_left (by linarith)]
    · rw [ite_eq_right hkj, ite_eq_right fun h ↦ hkj (mul_left_cancel₀ hd (by linarith))]
  · rw [ite_eq_right hdvd, HahnSeries.coeff_zero, ite_eq_right]
    intro h
    exact hdvd ⟨k, by linarith⟩

end DissectSemiring

section DissectRing

variable {R : Type*} [Ring R]

@[simp, grind =]
theorem dissect_neg (d : ℕ+) (r : ℤ) (f : R⸨X⸩) : dissect d r (-f) = -dissect d r f := by
  ext k; simp

@[simp, grind =]
theorem dissect_sub (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissect d r (f - g) = dissect d r f - dissect d r g := by
  ext k; simp

end DissectRing

section DissectCommSemiring

variable {R : Type*} [CommSemiring R]

/-- The $r \pmod d$ component $\sum_{k \in \mathbb{Z}} a_{d k + r} X^{d k + r}$ of a formal
Laurent series `f`. -/
noncomputable def dissectComponent (d : ℕ+) (r : ℤ) (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single r 1 * LaurentSeries.expand R d (dissect d r f)

/-- Definitional unfolding of `LaurentSeries.dissectComponent`. -/
theorem dissectComponent_def (d : ℕ+) (r : ℤ) (f : R⸨X⸩) :
    dissectComponent d r f = HahnSeries.single r 1 * LaurentSeries.expand R d (dissect d r f) :=
  rfl

@[simp, grind =]
theorem coeff_dissectComponent (d : ℕ+) (r : ℤ) (f : R⸨X⸩) (n : ℤ) :
    (dissectComponent d r f).coeff n = if (d : ℤ) ∣ (n - r) then f.coeff n else 0 := by
  rw [dissectComponent_def, HahnSeries.coeff_single_mul, one_mul]
  by_cases hdvd : (d : ℤ) ∣ (n - r)
  · rw [ite_eq_left hdvd]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, coeff_expand_mul, coeff_dissect, show (d : ℤ) * k + r = n by linarith]
  · rw [ite_eq_right hdvd, coeff_expand_of_not_dvd d _ hdvd]

@[simp, grind =]
theorem dissectComponent_zero (d : ℕ+) (r : ℤ) : dissectComponent d r (0 : R⸨X⸩) = 0 := by
  ext n; simp

@[simp, grind =]
theorem dissectComponent_add (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissectComponent d r (f + g) = dissectComponent d r f + dissectComponent d r g := by
  ext n; simp only [coeff_dissectComponent, HahnSeries.coeff_add]; split_ifs <;> simp

@[simp, grind =]
theorem dissectComponent_smul {M : Type*} [SMulZeroClass M R] (d : ℕ+) (r : ℤ) (c : M)
    (f : R⸨X⸩) : dissectComponent d r (c • f) = c • dissectComponent d r f := by
  ext n; simp only [coeff_dissectComponent, HahnSeries.coeff_smul]; split_ifs <;> simp

@[simp, grind =]
theorem dissectComponent_sum {ι : Type*} (d : ℕ+) (r : ℤ) (s : Finset ι) (f : ι → R⸨X⸩) :
    dissectComponent d r (∑ i ∈ s, f i) = ∑ i ∈ s, dissectComponent d r (f i) := by
  ext n; simp only [coeff_dissectComponent, HahnSeries.coeff_sum]; split_ifs <;> simp

/-- Congruence invariance: `dissectComponent d r f` depends only on `r` modulo `d`. -/
theorem dissectComponent_eq_of_modEq {d : ℕ+} {r₁ r₂ : ℤ} (h : r₁ ≡ r₂ [ZMOD (d : ℤ)])
    (f : R⸨X⸩) : dissectComponent d r₁ f = dissectComponent d r₂ f := by
  ext n
  have hdvd_iff : (d : ℤ) ∣ (n - r₁) ↔ (d : ℤ) ∣ (n - r₂) := by
    have hr : (d : ℤ) ∣ (r₁ - r₂) := Int.modEq_iff_dvd.mp h.symm
    constructor
    · intro h1; convert dvd_add h1 hr using 1; ring
    · intro h2; convert dvd_sub h2 hr using 1; ring
  simp only [coeff_dissectComponent, hdvd_iff]

/-- Complete $d$-dissection decomposition of a formal Laurent series into its residue components. -/
theorem sum_dissectComponent_eq (d : ℕ+) (f : R⸨X⸩) :
    ∑ r ∈ Finset.range d, dissectComponent d (r : ℤ) f = f := by
  ext n
  have hd_pos : (0 : ℤ) < d := by exact_mod_cast d.pos
  rw [HahnSeries.coeff_sum]
  let r₀ : ℕ := (n % (d : ℤ)).toNat
  have hr₀_eq : (r₀ : ℤ) = n % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast d.ne_zero))
  have hr₀_mem : r₀ ∈ Finset.range d := by
    rw [Finset.mem_range]
    have hlt : n % (d : ℤ) < d := Int.emod_lt_of_pos n hd_pos
    omega
  rw [Finset.sum_eq_single r₀]
  · rw [coeff_dissectComponent, ite_eq_left]
    exact ⟨n / (d : ℤ), by rw [hr₀_eq]; linarith [Int.emod_add_mul_ediv n (d : ℤ)]⟩
  · intro r hr hne
    rw [coeff_dissectComponent, ite_eq_right]
    intro hdvd
    have hmod : n % (d : ℤ) = (r : ℤ) := by
      have h1 : (r : ℤ) ≡ n [ZMOD (d : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
      rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast Finset.mem_range.mp hr)] at h1
      exact h1.symm
    exact hne (by omega)
  · intro hnot; exact absurd hr₀_mem hnot

/-- A residue component vanishes if and only if all coefficients on that residue class vanish. -/
theorem dissectComponent_eq_zero_iff (d : ℕ+) (r : ℤ) (f : R⸨X⸩) :
    dissectComponent d r f = 0 ↔ ∀ k : ℤ, f.coeff ((d : ℤ) * k + r) = 0 := by
  constructor
  · intro h k
    have hc := congrArg (fun g : R⸨X⸩ ↦ g.coeff ((d : ℤ) * k + r)) h
    simpa [coeff_dissectComponent] using hc
  · intro h
    ext n
    rw [coeff_dissectComponent, HahnSeries.coeff_zero]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      rw [show n = (d : ℤ) * k + r by linarith]
      exact h k
    · rfl

end DissectCommSemiring

section DissectCommRing

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem dissectComponent_neg (d : ℕ+) (r : ℤ) (f : R⸨X⸩) :
    dissectComponent d r (-f) = -dissectComponent d r f := by
  ext n; simp only [coeff_dissectComponent, HahnSeries.coeff_neg]; split_ifs <;> simp

@[simp, grind =]
theorem dissectComponent_sub (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissectComponent d r (f - g) = dissectComponent d r f - dissectComponent d r g := by
  ext n; simp only [coeff_dissectComponent, HahnSeries.coeff_sub]; split_ifs <;> simp

/-- Projection formula: `dissect d r (f * expand R d g) = dissect d r f * g`. -/
theorem dissect_mul_expand (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissect d r (f * LaurentSeries.expand R d g) = dissect d r f * g := by
  let q : ℤ := r / (d : ℤ)
  let r₀ : Fin d := ⟨(r % (d : ℤ)).toNat, by
    have hd_pos : (0 : ℤ) < d := by exact_mod_cast d.pos
    have hlt := Int.emod_lt_of_pos r hd_pos
    have hnn := Int.emod_nonneg r hd_pos.ne'
    omega⟩
  have hr₀_eq : (r₀ : ℤ) = r % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (by exact_mod_cast d.ne_zero))
  have hr_split : (d : ℤ) * q + (r₀ : ℤ) = r := by
    rw [hr₀_eq, add_comm]; exact Int.emod_add_mul_ediv r (d : ℤ)
  have hshift : ∀ h : R⸨X⸩,
      dissect d r h = HahnSeries.single (-q) 1 * contract d h r₀ := fun h ↦ by
    ext k
    rw [coeff_dissect, HahnSeries.coeff_single_mul, one_mul, coeff_contract]
    congr 1; linarith
  rw [hshift (f * LaurentSeries.expand R d g), mul_comm f, contract_expand_mul, mul_comm g,
    ← mul_assoc, ← hshift f]

/-- Projection formula for a monomial times an expanded Laurent series. -/
theorem dissect_single_mul_expand (d : ℕ+) (r e : ℤ) (c : R) (g : R⸨X⸩) :
    dissect d r (HahnSeries.single e c * LaurentSeries.expand R d g) =
      if (d : ℤ) ∣ (e - r) then HahnSeries.single ((e - r) / (d : ℤ)) c * g else 0 := by
  rw [dissect_mul_expand, dissect_single]
  split_ifs <;> simp

/-- Projection formula for residue components:
`dissectComponent d r (f * expand R d g) = dissectComponent d r f * expand R d g`. -/
theorem dissectComponent_mul_expand (d : ℕ+) (r : ℤ) (f g : R⸨X⸩) :
    dissectComponent d r (f * LaurentSeries.expand R d g) =
      dissectComponent d r f * LaurentSeries.expand R d g := by
  rw [dissectComponent_def, dissect_mul_expand, map_mul, ← mul_assoc, ← dissectComponent_def]

/-- Residue component of a monomial times an expanded Laurent series. -/
theorem dissectComponent_single_mul_expand (d : ℕ+) (r e : ℤ) (c : R) (g : R⸨X⸩) :
    dissectComponent d r (HahnSeries.single e c * LaurentSeries.expand R d g) =
      if (d : ℤ) ∣ (e - r) then HahnSeries.single e c * LaurentSeries.expand R d g else 0 := by
  rw [dissectComponent_mul_expand]
  split_ifs with hdvd
  · congr 1
    ext n
    rw [coeff_dissectComponent, HahnSeries.coeff_single]
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · subst h2; exact absurd hdvd h1
    · rfl
  · suffices dissectComponent d r (HahnSeries.single e c) = 0 by rw [this, zero_mul]
    ext n
    rw [coeff_dissectComponent, HahnSeries.coeff_single, HahnSeries.coeff_zero]
    split_ifs with h1 h2
    · subst h2; exact absurd h1 hdvd
    · rfl
    · rfl

end DissectCommRing

/-! ### Part 2: Formal Theta Bracket, Quintuple Series & Formal Liu--Yang Identity -/

section FormalTheta

private lemma int_two_mul_tri_pred (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd

private lemma int_two_mul_pent (k : ℤ) : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
  have hdvd : (2 : ℤ) ∣ k * (3 * k - 1) := by
    rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  exact Int.mul_ediv_cancel' hdvd

/-- Lower bound on the quadratic exponent $k x + y k(k - 1)/2$ appearing in
`LaurentSeries.thetaBracket`. -/
theorem quad_exp_ge (x : ℤ) (y : ℕ+) (k : ℤ) :
    -(2 * x ^ 2 + (y : ℤ) ^ 2) ≤ k * x + (y : ℤ) * (k * (k - 1) / 2) := by
  have hy : (1 : ℤ) ≤ y := by exact_mod_cast y.pos
  have hy2 : (1 : ℤ) ≤ (y : ℤ) ^ 2 := by nlinarith
  have h2 := int_two_mul_tri_pred k
  have hk : 0 ≤ k * (k - 1) := by rcases le_or_gt k 0 with h | h <;> nlinarith
  have hsq1 : 0 ≤ (2 * k + 2 * x - 1) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (2 * x + 1) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ ((y : ℤ) - 1) * (k * (k - 1)) := mul_nonneg (by linarith) hk
  nlinarith

/-- Upper bound on $|k|$ in terms of $x$, $y$, and $n = k x + y k(k - 1)/2$. -/
theorem quad_exp_bound {x n : ℤ} {y : ℕ+} {k : ℤ}
    (h : k * x + (y : ℤ) * (k * (k - 1) / 2) = n) :
    |k| ≤ 2 * |x| + 2 * |n| + (y : ℤ) + 2 := by
  have hy : (1 : ℤ) ≤ y := by exact_mod_cast y.pos
  have h2 := int_two_mul_tri_pred k
  have hmul : (y : ℤ) * (k * (k - 1)) = 2 * n - 2 * k * x := by nlinarith
  have hkk : k * (k - 1) ≤ 2 * |n| + 2 * |k| * |x| := by
    have hkn : 0 ≤ k * (k - 1) := by rcases le_or_gt k 0 with hk | hk <;> nlinarith
    have h1 : k * (k - 1) ≤ (y : ℤ) * (k * (k - 1)) := by nlinarith
    have h2' : 2 * n - 2 * k * x ≤ 2 * |n| + 2 * |k| * |x| := by
      have hn : n ≤ |n| := le_abs_self n
      have hkx : -(k * x) ≤ |k| * |x| := by
        rw [← abs_mul]; exact neg_le_abs (k * x)
      linarith
    linarith
  have habs_sq : |k| ^ 2 - |k| ≤ k * (k - 1) := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]; nlinarith
    · rw [abs_of_neg hk]; nlinarith
  have hB : |k| ^ 2 ≤ (2 * |x| + 1) * |k| + 2 * |n| := by nlinarith
  by_contra hgt
  push Not at hgt
  have h1 : (2 * |x| + 1) * |k| + 2 * |n| < |k| ^ 2 := by
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hn0 : 0 ≤ |n| := abs_nonneg n
    nlinarith
  linarith

/-- For each exponent `n : ℤ`, only finitely many indices `k : ℤ` contribute to the `n`-th
coefficient of `LaurentSeries.thetaBracket u x y`. -/
theorem finite_support_thetaBracket_term {R : Type*} [CommRing R] (u : Rˣ) (x : ℤ) (y : ℕ+)
    (n : ℤ) :
    (Function.support fun k : ℤ ↦
      if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then ((-u) ^ k : Rˣ).val else 0).Finite := by
  let B : ℤ := 2 * |x| + 2 * |n| + (y : ℤ) + 2
  refine (Finset.Icc (-B) B).finite_toSet.subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  have heq : k * x + (y : ℤ) * (k * (k - 1) / 2) = n := by
    by_contra hne; exact hk (ite_eq_right hne)
  rw [Finset.mem_coe, Finset.mem_Icc]
  exact abs_le.mp (quad_exp_bound heq)

/-- The support of the formal bilateral theta bracket `LaurentSeries.thetaBracket u x y` is
bounded below. -/
theorem bddBelow_support_thetaBracket {R : Type*} [CommRing R] (u : Rˣ) (x : ℤ) (y : ℕ+) :
    BddBelow (Function.support fun n : ℤ ↦
      ∑ᶠ k : ℤ, if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then ((-u) ^ k : Rˣ).val else 0) := by
  refine ⟨-(2 * x ^ 2 + (y : ℤ) ^ 2), fun n hn ↦ ?_⟩
  rw [Function.mem_support] at hn
  by_contra hlt
  push Not at hlt
  apply hn
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rw [ite_eq_right]
  intro heq
  linarith [quad_exp_ge x y k]

private lemma units_neg_inv {R : Type*} [CommRing R] (u : Rˣ) : -(u⁻¹) = (-u)⁻¹ := by
  ext; simp

private lemma units_neg_neg {R : Type*} [CommRing R] (u : Rˣ) : -(-u) = u := by
  ext; simp

private lemma units_neg_one_zpow_neg {R : Type*} [CommRing R] (k : ℤ) :
    ((-1 : Rˣ) ^ (-k) : Rˣ) = (-1 : Rˣ) ^ k := by
  rw [zpow_neg]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← zpow_add, ← two_mul, zpow_mul]
  ext; simp

variable {R : Type*} [CommRing R]

/-- The formal bilateral theta bracket
$\langle u X^x; X^y \rangle_\infty = \sum_{k \in \mathbb{Z}} (-u)^k X^{k x + y k(k - 1)/2}$
in $R\mathopen{\lParen} X \mathclose{\rParen}$ for a unit `u : Rˣ`, `x : ℤ`, and `y : ℕ+`. -/
noncomputable def thetaBracket (u : Rˣ) (x : ℤ) (y : ℕ+) : R⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun n : ℤ ↦
      ∑ᶠ k : ℤ, if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then ((-u) ^ k : Rˣ).val else 0)
    (bddBelow_support_thetaBracket u x y)

/-- Definitional unfolding of `LaurentSeries.thetaBracket`. -/
theorem thetaBracket_def (u : Rˣ) (x : ℤ) (y : ℕ+) :
    thetaBracket u x y =
      HahnSeries.ofSuppBddBelow
        (fun n : ℤ ↦
          ∑ᶠ k : ℤ, if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then ((-u) ^ k : Rˣ).val else 0)
        (bddBelow_support_thetaBracket u x y) :=
  rfl

/-- Coefficient formula for `LaurentSeries.thetaBracket`. -/
theorem coeff_thetaBracket (u : Rˣ) (x : ℤ) (y : ℕ+) (n : ℤ) :
    (thetaBracket u x y).coeff n =
      ∑ᶠ k : ℤ, if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then ((-u) ^ k : Rˣ).val else 0 :=
  rfl

private lemma thetaBracket_exp_shift (x : ℤ) (y : ℕ+) (t k : ℤ) :
    k * (x + t * (y : ℤ)) + (y : ℤ) * (k * (k - 1) / 2) =
      (k + t) * x + (y : ℤ) * ((k + t) * (k + t - 1) / 2) -
        (t * x + (y : ℤ) * (t * (t - 1) / 2)) := by
  have h1 := int_two_mul_tri_pred k
  have h2 := int_two_mul_tri_pred (k + t)
  have h3 := int_two_mul_tri_pred t
  have htri : (k + t) * (k + t - 1) / 2 = k * (k - 1) / 2 + t * (t - 1) / 2 + k * t := by
    linarith
  rw [htri]; ring

/-- Quasi-periodicity (shift law) for `LaurentSeries.thetaBracket`:
$\langle u X^{x + t y}; X^y \rangle_\infty =
(-u)^{-t} X^{-(t x + y t(t - 1)/2)} \langle u X^x; X^y \rangle_\infty$. -/
theorem thetaBracket_shift (u : Rˣ) (x : ℤ) (y : ℕ+) (t : ℤ) :
    thetaBracket u (x + t * (y : ℤ)) y =
      HahnSeries.single (-(t * x + (y : ℤ) * (t * (t - 1) / 2))) (((-u) ^ (-t) : Rˣ).val) *
        thetaBracket u x y := by
  ext n
  rw [coeff_thetaBracket, HahnSeries.coeff_single_mul, coeff_thetaBracket, sub_neg_eq_add,
    mul_finsum' _ _ (finite_support_thetaBracket_term u x y _)]
  nth_rw 2 [← finsum_comp (· + t) (Equiv.addRight t).bijective]
  refine finsum_congr fun k ↦ ?_
  rw [thetaBracket_exp_shift x y t k]
  have heq : (k + t) * x + (y : ℤ) * ((k + t) * (k + t - 1) / 2) -
      (t * x + (y : ℤ) * (t * (t - 1) / 2)) = n ↔
      (k + t) * x + (y : ℤ) * ((k + t) * (k + t - 1) / 2) =
        n + (t * x + (y : ℤ) * (t * (t - 1) / 2)) :=
    sub_eq_iff_eq_add
  split_ifs with h1 h2 h2
  · rw [← Units.val_mul, ← zpow_add, show -t + (k + t) = k by ring]
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · simp

/-- Reflection symmetry for `LaurentSeries.thetaBracket`:
$\langle u^{-1} X^{y - x}; X^y \rangle_\infty = \langle u X^x; X^y \rangle_\infty$. -/
theorem thetaBracket_reflect (u : Rˣ) (x : ℤ) (y : ℕ+) :
    thetaBracket u⁻¹ ((y : ℤ) - x) y = thetaBracket u x y := by
  ext n
  rw [coeff_thetaBracket, coeff_thetaBracket]
  nth_rw 2 [← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply]
  have h1 := int_two_mul_tri_pred k
  have h2 := int_two_mul_tri_pred (-k)
  have htri : (-k) * (-k - 1) / 2 = k * (k - 1) / 2 + k := by linarith
  have hexp : k * ((y : ℤ) - x) + (y : ℤ) * (k * (k - 1) / 2) =
      (-k) * x + (y : ℤ) * ((-k) * (-k - 1) / 2) := by
    rw [htri]; ring
  rw [hexp, units_neg_inv, inv_zpow, ← zpow_neg]

/-- Vanishing of the formal theta bracket at `u = 1` and `x = 0`:
$\langle 1; X^y \rangle_\infty = 0$. -/
theorem thetaBracket_zero_one (y : ℕ+) : thetaBracket (1 : Rˣ) 0 y = 0 := by
  ext n
  rw [coeff_thetaBracket, HahnSeries.coeff_zero]
  have hneg : ∀ k : ℤ,
      (if (1 - k) * 0 + (y : ℤ) * ((1 - k) * (1 - k - 1) / 2) = n then
        ((-1 : Rˣ) ^ (1 - k) : Rˣ).val else 0) =
      -(if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = n then
        ((-1 : Rˣ) ^ k : Rˣ).val else 0) := fun k ↦ by
    have htri : (1 - k) * (1 - k - 1) / 2 = k * (k - 1) / 2 := congrArg (· / 2) (by ring)
    rw [mul_zero, mul_zero, htri]
    split_ifs
    · rw [sub_eq_add_neg, zpow_add, zpow_one, units_neg_one_zpow_neg, Units.val_mul]
      simp
    · simp
  have hfin := finite_support_thetaBracket_term (1 : Rˣ) 0 y n
  let S : Finset ℤ := hfin.toFinset ∪ hfin.toFinset.image (fun k ↦ 1 - k)
  have hsub : (Function.support fun k : ℤ ↦
      if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = n then ((-1 : Rˣ) ^ k : Rˣ).val else 0) ⊆ S := by
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hk))
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hinv_S : ∀ k ∈ S, 1 - k ∈ S := by
    intro k hk
    simp only [S, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset] at hk ⊢
    rcases hk with hk | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl (by rwa [sub_sub_cancel])
  let Spos : Finset ℤ := S.filter (fun k : ℤ ↦ 1 ≤ k)
  let Snonpos : Finset ℤ := S.filter (fun k : ℤ ↦ ¬ (1 ≤ k))
  rw [← Finset.filter_union_filter_not_eq (fun k : ℤ ↦ 1 ≤ k) S,
    Finset.sum_union (Finset.disjoint_filter_filter_not S S _)]
  have hbij : ∑ k ∈ Snonpos,
      (if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = n then ((-1 : Rˣ) ^ k : Rˣ).val else 0) =
      ∑ k ∈ Spos,
        -(if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = n then ((-1 : Rˣ) ^ k : Rˣ).val else 0) := by
    refine Finset.sum_nbij' (fun k ↦ 1 - k) (fun k ↦ 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Snonpos, Spos, Finset.mem_filter] at hk ⊢
      exact ⟨hinv_S k hk.1, by omega⟩
    · intro k hk
      simp only [Snonpos, Spos, Finset.mem_filter] at hk ⊢
      exact ⟨hinv_S k hk.1, by omega⟩
    · intro k _; omega
    · intro k _; omega
    · intro k _
      have := hneg (1 - k)
      rw [sub_sub_cancel] at this
      exact this
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Vanishing of the formal theta bracket at `u = 1` and `x = t * y`:
$\langle X^{t y}; X^y \rangle_\infty = 0$. -/
theorem thetaBracket_mul_y_one (y : ℕ+) (t : ℤ) :
    thetaBracket (1 : Rˣ) (t * (y : ℤ)) y = 0 := by
  have h := thetaBracket_shift (1 : Rˣ) 0 y t
  rw [zero_add, thetaBracket_zero_one, mul_zero] at h
  exact h

/-- Every coefficient of $\langle -X^{t y}; X^y \rangle_\infty \in \mathbb{Z}\mathopen{\lParen}
X \mathclose{\rParen}$ is even. -/
theorem two_dvd_coeff_thetaBracket_neg_one (y : ℕ+) (t n : ℤ) :
    (2 : ℤ) ∣ (thetaBracket (-1 : ℤˣ) (t * (y : ℤ)) y).coeff n := by
  have hshift := thetaBracket_shift (-1 : ℤˣ) 0 y t
  rw [zero_add, units_neg_neg] at hshift
  rw [hshift, HahnSeries.coeff_single_mul]
  refine dvd_mul_of_dvd_right ?_ _
  set m := n - -(t * 0 + (y : ℤ) * (t * (t - 1) / 2))
  rw [coeff_thetaBracket]
  have hfin := finite_support_thetaBracket_term (-1 : ℤˣ) 0 y m
  let S : Finset ℤ := hfin.toFinset ∪ hfin.toFinset.image (fun k ↦ 1 - k)
  have hsub : (Function.support fun k : ℤ ↦
      if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = m then
        ((-(-1 : ℤˣ)) ^ k : ℤˣ).val else 0) ⊆ S := by
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hk))
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hinv_S : ∀ k ∈ S, 1 - k ∈ S := by
    intro k hk
    simp only [S, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset] at hk ⊢
    rcases hk with hk | ⟨j, hj, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl (by rwa [sub_sub_cancel])
  let Spos : Finset ℤ := S.filter (fun k : ℤ ↦ 1 ≤ k)
  let Snonpos : Finset ℤ := S.filter (fun k : ℤ ↦ ¬ (1 ≤ k))
  rw [← Finset.filter_union_filter_not_eq (fun k : ℤ ↦ 1 ≤ k) S,
    Finset.sum_union (Finset.disjoint_filter_filter_not S S _)]
  have hbij : ∑ k ∈ Snonpos,
      (if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = m then
        ((-(-1 : ℤˣ)) ^ k : ℤˣ).val else 0) =
      ∑ k ∈ Spos,
        (if k * 0 + (y : ℤ) * (k * (k - 1) / 2) = m then
          ((-(-1 : ℤˣ)) ^ k : ℤˣ).val else 0) := by
    refine Finset.sum_nbij' (fun k ↦ 1 - k) (fun k ↦ 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Snonpos, Spos, Finset.mem_filter] at hk ⊢
      exact ⟨hinv_S k hk.1, by omega⟩
    · intro k hk
      simp only [Snonpos, Spos, Finset.mem_filter] at hk ⊢
      exact ⟨hinv_S k hk.1, by omega⟩
    · intro k _; omega
    · intro k _; omega
    · intro k _
      have htri : (1 - k) * (1 - k - 1) / 2 = k * (k - 1) / 2 := congrArg (· / 2) (by ring)
      simp only [mul_zero, zero_add, htri, units_neg_neg, one_zpow, Units.val_one]
  rw [hbij, ← two_mul]
  exact dvd_mul_right 2 _

/-- Expansion compatibility: substituting $X \mapsto X^d$ in $\langle u X^x; X^y \rangle_\infty$
yields $\langle u X^{d x}; X^{d y} \rangle_\infty$. -/
theorem thetaBracket_expand (u : Rˣ) (x : ℤ) (y : ℕ+) (d : ℕ+) :
    LaurentSeries.expand R d (thetaBracket u x y) = thetaBracket u ((d : ℤ) * x) (d * y) := by
  ext n
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast d.ne_zero
  by_cases hdvd : (d : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [coeff_expand_mul, coeff_thetaBracket, coeff_thetaBracket]
    refine finsum_congr fun k ↦ ?_
    have hexp : k * ((d : ℤ) * x) + ((d * y : ℕ+) : ℤ) * (k * (k - 1) / 2) =
        (d : ℤ) * (k * x + (y : ℤ) * (k * (k - 1) / 2)) := by
      push_cast; ring
    rw [hexp]
    have hiff : (d : ℤ) * (k * x + (y : ℤ) * (k * (k - 1) / 2)) = (d : ℤ) * m ↔
        k * x + (y : ℤ) * (k * (k - 1) / 2) = m :=
      mul_right_inj' hd
    simp only [hiff]
  · rw [coeff_expand_of_not_dvd d _ hdvd, coeff_thetaBracket]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
    rw [ite_eq_right]
    intro heq
    apply hdvd
    refine ⟨k * x + (y : ℤ) * (k * (k - 1) / 2), ?_⟩
    rw [← heq]; push_cast; ring

/-- Base-change functoriality of `LaurentSeries.thetaBracket` under a ring homomorphism `φ`. -/
theorem thetaBracket_map {S : Type*} [CommRing S] (φ : R →+* S) (u : Rˣ) (x : ℤ) (y : ℕ+) :
    (thetaBracket u x y).map φ = thetaBracket (Units.map φ.toMonoidHom u) x y := by
  ext n
  rw [HahnSeries.map_coeff, coeff_thetaBracket, coeff_thetaBracket]
  have hfin := finite_support_thetaBracket_term u x y n
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp), map_sum]
  have hfin2 := finite_support_thetaBracket_term (Units.map φ.toMonoidHom u) x y n
  let T : Finset ℤ := hfin.toFinset ∪ hfin2.toFinset
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := hfin2.toFinset))]
  · rw [finsum_eq_sum_of_support_subset _ (s := T)
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hk)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · have hneg : -Units.map φ.toMonoidHom u = Units.map φ.toMonoidHom (-u) := by
        ext; simp
      rw [hneg, ← map_zpow]
      rfl
    · exact map_zero φ
  · intro k _ hk
    have h0 : (if k * x + (y : ℤ) * (k * (k - 1) / 2) = n then
        ((-u) ^ k : Rˣ).val else 0) = 0 := by
      by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
    rw [h0, map_zero]

/-! #### Formal Liu--Yang Identity -/

private lemma liuYang_even_num (m n A B : ℤ) (c p : ℕ+) (hp : (p : ℤ) = m ^ 2 + n ^ 2) :
    (2 : ℤ) ∣ (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) ∧
    (2 : ℤ) ∣ (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) := by
  have hm : (2 : ℤ) ∣ m ^ 2 - m := by
    rw [show m ^ 2 - m = m * (m - 1) by ring]; exact (Int.even_mul_pred_self m).two_dvd
  have hn : (2 : ℤ) ∣ n ^ 2 - n := by
    rw [show n ^ 2 - n = n * (n - 1) by ring]; exact (Int.even_mul_pred_self n).two_dvd
  have hm' : (2 : ℤ) ∣ m ^ 2 + m := by
    rw [show m ^ 2 + m = (m ^ 2 - m) + 2 * m by ring]; exact dvd_add hm (dvd_mul_right 2 m)
  rw [hp]
  constructor
  · rw [show m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) + (c : ℤ) * (m ^ 2 + n ^ 2) =
      2 * (m * A + n * B) + (c : ℤ) * ((m ^ 2 - m) + (n ^ 2 - n)) by ring]
    exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right (dvd_add hm hn) _)
  · rw [show n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) + (c : ℤ) * (m ^ 2 + n ^ 2) =
      2 * (n * A - m * B) + (c : ℤ) * ((m ^ 2 + m) + (n ^ 2 - n)) by ring]
    exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_right (dvd_add hm' hn) _)

/-- Quadratic exponent identity underlying the Liu--Yang two-square dissection for
$p = m^2 + n^2$. -/
theorem liuYang_exp_identity (m n A B : ℤ) (c p : ℕ+) (hp : (p : ℤ) = m ^ 2 + n ^ 2)
    (k r s : ℤ) :
    (k + m * r + n * s) * A + (c : ℤ) * ((k + m * r + n * s) * (k + m * r + n * s - 1) / 2) +
      ((n * r - m * s) * B + (c : ℤ) * ((n * r - m * s) * (n * r - m * s - 1) / 2)) =
    k * A + (c : ℤ) * (k * (k - 1) / 2) +
      (r * ((c : ℤ) * k * m + (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) +
          (c : ℤ) * (p : ℤ)) / 2) + ((c * p : ℕ+) : ℤ) * (r * (r - 1) / 2)) +
      (s * ((c : ℤ) * k * n + (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) +
          (c : ℤ) * (p : ℤ)) / 2) + ((c * p : ℕ+) : ℤ) * (s * (s - 1) / 2)) := by
  have ⟨hd1, hd2⟩ := liuYang_even_num m n A B c p hp
  have hq1 := Int.mul_ediv_cancel' hd1
  have hq2 := Int.mul_ediv_cancel' hd2
  have ht1 := int_two_mul_tri_pred (k + m * r + n * s)
  have ht2 := int_two_mul_tri_pred (n * r - m * s)
  have ht3 := int_two_mul_tri_pred k
  have ht4 := int_two_mul_tri_pred r
  have ht5 := int_two_mul_tri_pred s
  have hcp : ((c * p : ℕ+) : ℤ) = (c : ℤ) * (p : ℤ) := by push_cast; rfl
  rw [hcp]
  suffices h2 : 2 * ((k + m * r + n * s) * A +
        (c : ℤ) * ((k + m * r + n * s) * (k + m * r + n * s - 1) / 2) +
        ((n * r - m * s) * B + (c : ℤ) * ((n * r - m * s) * (n * r - m * s - 1) / 2))) =
      2 * (k * A + (c : ℤ) * (k * (k - 1) / 2) +
        (r * ((c : ℤ) * k * m + (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) +
            (c : ℤ) * (p : ℤ)) / 2) + (c : ℤ) * (p : ℤ) * (r * (r - 1) / 2)) +
        (s * ((c : ℤ) * k * n + (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) +
            (c : ℤ) * (p : ℤ)) / 2) + (c : ℤ) * (p : ℤ) * (s * (s - 1) / 2))) by
    linarith
  linear_combination
    (c : ℤ) * ht1 + (c : ℤ) * ht2 - (c : ℤ) * ht3 - r * hq1 - s * hq2 -
      (c : ℤ) * (p : ℤ) * ht4 - (c : ℤ) * (p : ℤ) * ht5 -
      (c : ℤ) * (r ^ 2 + s ^ 2) * hp

/-- Lattice bijection `Fin p × ℤ × ℤ ≃ ℤ × ℤ` sending `(k, r, s)` to
`(k + m r + n s, n r - m s)` for $p = m^2 + n^2$ with $\gcd(m, n) = 1$. -/
noncomputable def liuYangEquiv {m n : ℤ} {p : ℕ+} (hp : (p : ℤ) = m ^ 2 + n ^ 2)
    (hcop : IsCoprime m n) : Fin p × ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun ⟨k, r, s⟩ ↦ ((k : ℤ) + m * r + n * s, n * r - m * s)
  invFun := fun ⟨i, j⟩ ↦
    let a : ℤ := hcop.choose
    let b : ℤ := hcop.choose_spec.choose
    let k : ℤ := (a * (m * i + n * j) + b * (n * i - m * j)) % (p : ℤ)
    let kf : Fin p := ⟨k.toNat, by
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast p.pos
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
      have h1 : 0 ≤ k := Int.emod_nonneg (a * (m * i + n * j) + b * (n * i - m * j)) hp_ne
      have h2 : k < (p : ℤ) :=
        Int.emod_lt_of_pos (a * (m * i + n * j) + b * (n * i - m * j)) hp_pos
      omega⟩
    (kf, (m * (i - k) + n * j) / (p : ℤ), (n * (i - k) - m * j) / (p : ℤ))
  left_inv := by
    rintro ⟨k, r, s⟩
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
    let a : ℤ := hcop.choose
    let b : ℤ := hcop.choose_spec.choose
    have hab : a * m + b * n = 1 := hcop.choose_spec.choose_spec
    have hlin : a * (m * ((k : ℤ) + m * r + n * s) + n * (n * r - m * s)) +
        b * (n * ((k : ℤ) + m * r + n * s) - m * (n * r - m * s)) =
        (k : ℤ) + (p : ℤ) * (a * r + b * s) := by
      linear_combination (k : ℤ) * hab - (a * r + b * s) * hp
    have hk_eq : (a * (m * ((k : ℤ) + m * r + n * s) + n * (n * r - m * s)) +
        b * (n * ((k : ℤ) + m * r + n * s) - m * (n * r - m * s))) % (p : ℤ) = (k : ℤ) := by
      rw [hlin, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt)]
    have hk_fin : (⟨((a * (m * ((k : ℤ) + m * r + n * s) + n * (n * r - m * s)) +
        b * (n * ((k : ℤ) + m * r + n * s) - m * (n * r - m * s))) % (p : ℤ)).toNat, by
        rw [hk_eq, Int.toNat_natCast]; exact k.isLt⟩ : Fin p) = k := by
      apply Fin.ext
      dsimp only
      rw [hk_eq, Int.toNat_natCast]
    have hr_num : m * ((k : ℤ) + m * r + n * s - (k : ℤ)) + n * (n * r - m * s) =
        (p : ℤ) * r := by
      linear_combination -r * hp
    have hs_num : n * ((k : ℤ) + m * r + n * s - (k : ℤ)) - m * (n * r - m * s) =
        (p : ℤ) * s := by
      linear_combination -s * hp
    refine Prod.ext hk_fin (Prod.ext ?_ ?_)
    · dsimp only
      rw [hk_eq, hr_num, Int.mul_ediv_cancel_left _ hp_ne]
    · dsimp only
      rw [hk_eq, hs_num, Int.mul_ediv_cancel_left _ hp_ne]
  right_inv := by
    rintro ⟨i, j⟩
    have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast p.ne_zero
    let a : ℤ := hcop.choose
    let b : ℤ := hcop.choose_spec.choose
    have hab : a * m + b * n = 1 := hcop.choose_spec.choose_spec
    dsimp only
    set k := (a * (m * i + n * j) + b * (n * i - m * j)) % (p : ℤ)
    have hk_nonneg : 0 ≤ k := Int.emod_nonneg _ hp_ne
    have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
    rw [hk_cast]
    have hk_mod : k ≡ a * (m * i + n * j) + b * (n * i - m * j) [ZMOD (p : ℤ)] :=
      Int.mod_modEq _ _
    have hdiv_r : (p : ℤ) ∣ m * (i - k) + n * j := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_mod
      have heq : m * (i - k) + n * j = (p : ℤ) * (b * j + m * q) := by
        linear_combination -(m * i + n * j) * hab - (b * j) * hp + m * hq
      exact ⟨b * j + m * q, heq⟩
    have hdiv_s : (p : ℤ) ∣ n * (i - k) - m * j := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hk_mod
      have heq : n * (i - k) - m * j = (p : ℤ) * (-a * j + n * q) := by
        linear_combination -(n * i - m * j) * hab + (a * j) * hp + n * hq
      exact ⟨-a * j + n * q, heq⟩
    have hr_mul := Int.mul_ediv_cancel' hdiv_r
    have hs_mul := Int.mul_ediv_cancel' hdiv_s
    apply Prod.ext
    · apply mul_left_cancel₀ hp_ne
      linear_combination -(i - k) * hp + m * hr_mul + n * hs_mul
    · apply mul_left_cancel₀ hp_ne
      linear_combination -j * hp + n * hr_mul - m * hs_mul

/-- Forward formula for `LaurentSeries.liuYangEquiv`. -/
@[simp, grind =]
theorem liuYangEquiv_apply {m n : ℤ} {p : ℕ+} (hp : (p : ℤ) = m ^ 2 + n ^ 2)
    (hcop : IsCoprime m n) (k : Fin p) (r s : ℤ) :
    liuYangEquiv hp hcop (k, r, s) = ((k : ℤ) + m * r + n * s, n * r - m * s) :=
  rfl

/-- Product coefficient formula as an explicit interval sum when the supports of `f` and `g` are
bounded below by `M₁` and `M₂`. -/
theorem coeff_mul_eq_sum_Icc (f g : R⸨X⸩) (M₁ M₂ N : ℤ)
    (hf : ∀ a : ℤ, f.coeff a ≠ 0 → M₁ ≤ a) (hg : ∀ b : ℤ, g.coeff b ≠ 0 → M₂ ≤ b) :
    (f * g).coeff N = ∑ a ∈ Finset.Icc M₁ (N - M₂), f.coeff a * g.coeff (N - a) := by
  rw [HahnSeries.coeff_mul]
  let S : Finset (ℤ × ℤ) :=
    Finset.antidiagonal f.isPWO_support g.isPWO_support N
  change ∑ ij ∈ S, f.coeff ij.1 * g.coeff ij.2 =
    ∑ a ∈ Finset.Icc M₁ (N - M₂), f.coeff a * g.coeff (N - a)
  rw [← Finset.sum_subset (s₁ := S.image Prod.fst) (s₂ := Finset.Icc M₁ (N - M₂))]
  · refine Finset.sum_nbij' Prod.fst (fun a ↦ (a, N - a)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij; exact Finset.mem_image_of_mem _ hij
    · intro a ha
      obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
      have hab' := Finset.mem_antidiagonal.mp hab
      have hb : b' = N - a' := by linarith [hab'.2.2]
      subst hb; exact hab
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      exact Prod.ext rfl (by linarith [hij.2.2])
    · intro a _; rfl
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [show ij.2 = N - ij.1 by linarith [hij.2.2]]
  · intro a ha
    obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_antidiagonal] at hab
    rw [Finset.mem_Icc]
    have h1 := hf a' hab.1
    have h2 := hg b' hab.2.1
    omega
  · intro a _ hnot
    by_cases hfa : f.coeff a = 0
    · rw [hfa, zero_mul]
    · by_cases hgb : g.coeff (N - a) = 0
      · rw [hgb, mul_zero]
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨(a, N - a), ?_, rfl⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨hfa, hgb, add_sub_cancel a N⟩

private lemma coeff_mul_thetaBracket (u₁ u₂ : Rˣ) (x₁ x₂ : ℤ) (y₁ y₂ : ℕ+) (N : ℤ) :
    (thetaBracket u₁ x₁ y₁ * thetaBracket u₂ x₂ y₂).coeff N =
      ∑ᶠ ij : ℤ × ℤ,
        if (ij.1 * x₁ + (y₁ : ℤ) * (ij.1 * (ij.1 - 1) / 2)) +
            (ij.2 * x₂ + (y₂ : ℤ) * (ij.2 * (ij.2 - 1) / 2)) = N
        then (((-u₁) ^ ij.1 * (-u₂) ^ ij.2 : Rˣ).val) else 0 := by
  let e₁ : ℤ → ℤ := fun i ↦ i * x₁ + (y₁ : ℤ) * (i * (i - 1) / 2)
  let e₂ : ℤ → ℤ := fun j ↦ j * x₂ + (y₂ : ℤ) * (j * (j - 1) / 2)
  let M₁ : ℤ := -(2 * x₁ ^ 2 + (y₁ : ℤ) ^ 2)
  let M₂ : ℤ := -(2 * x₂ ^ 2 + (y₂ : ℤ) ^ 2)
  have hf : ∀ a : ℤ, (thetaBracket u₁ x₁ y₁).coeff a ≠ 0 → M₁ ≤ a := fun a ha ↦ by
    by_contra hlt; push Not at hlt; apply ha
    rw [coeff_thetaBracket]
    exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right (by linarith [quad_exp_ge x₁ y₁ k])
  have hg : ∀ b : ℤ, (thetaBracket u₂ x₂ y₂).coeff b ≠ 0 → M₂ ≤ b := fun b hb ↦ by
    by_contra hlt; push Not at hlt; apply hb
    rw [coeff_thetaBracket]
    exact finsum_eq_zero_of_forall_eq_zero fun k ↦ ite_eq_right (by linarith [quad_exp_ge x₂ y₂ k])
  rw [coeff_mul_eq_sum_Icc _ _ M₁ M₂ N hf hg]
  let B₁ : ℤ := 2 * |x₁| + 2 * max |M₁| |N - M₂| + (y₁ : ℤ) + 2
  let B₂ : ℤ := 2 * |x₂| + 2 * max |M₂| |N - M₁| + (y₂ : ℤ) + 2
  have hB₁ : ∀ a ∈ Finset.Icc M₁ (N - M₂), ∀ i : ℤ, e₁ i = a → i ∈ Finset.Icc (-B₁) B₁ := by
    intro a ha i hi
    rw [Finset.mem_Icc] at ha ⊢
    have hba := quad_exp_bound hi
    have habs : |a| ≤ max |M₁| |N - M₂| := by
      rcases le_or_gt 0 a with h0 | h0
      · rw [abs_of_nonneg h0]
        exact le_trans (by linarith [le_abs_self (N - M₂)]) (le_max_right _ _)
      · rw [abs_of_neg h0]
        exact le_trans (by linarith [neg_le_abs M₁]) (le_max_left _ _)
    exact abs_le.mp (by dsimp only [B₁]; linarith)
  have hB₂ : ∀ a ∈ Finset.Icc M₁ (N - M₂), ∀ j : ℤ, e₂ j = N - a → j ∈ Finset.Icc (-B₂) B₂ := by
    intro a ha j hj
    rw [Finset.mem_Icc] at ha ⊢
    have hbb := quad_exp_bound hj
    have habs : |N - a| ≤ max |M₂| |N - M₁| := by
      rcases le_or_gt 0 (N - a) with h0 | h0
      · rw [abs_of_nonneg h0]
        exact le_trans (by linarith [le_abs_self (N - M₁)]) (le_max_right _ _)
      · rw [abs_of_neg h0]
        exact le_trans (by linarith [neg_le_abs M₂]) (le_max_left _ _)
    exact abs_le.mp (by dsimp only [B₂]; linarith)
  have hterm : ∀ a ∈ Finset.Icc M₁ (N - M₂),
      (thetaBracket u₁ x₁ y₁).coeff a * (thetaBracket u₂ x₂ y₂).coeff (N - a) =
      ∑ ij ∈ Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₂) B₂,
        if e₁ ij.1 = a ∧ e₂ ij.2 = N - a then
          (((-u₁) ^ ij.1 * (-u₂) ^ ij.2 : Rˣ).val) else 0 := by
    intro a ha
    rw [coeff_thetaBracket, coeff_thetaBracket]
    have hs1 : (Function.support fun i : ℤ ↦
        if e₁ i = a then ((-u₁) ^ i : Rˣ).val else 0) ⊆ Finset.Icc (-B₁) B₁ := fun i hi ↦ by
      rw [Function.mem_support] at hi
      have h : e₁ i = a := by by_contra hne; exact hi (ite_eq_right hne)
      exact Finset.mem_coe.mpr (hB₁ a ha i h)
    have hs2 : (Function.support fun j : ℤ ↦
        if e₂ j = N - a then ((-u₂) ^ j : Rˣ).val else 0) ⊆ Finset.Icc (-B₂) B₂ := fun j hj ↦ by
      rw [Function.mem_support] at hj
      have h : e₂ j = N - a := by by_contra hne; exact hj (ite_eq_right hne)
      exact Finset.mem_coe.mpr (hB₂ a ha j h)
    rw [finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2,
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs <;> simp_all [Units.val_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsupp_prod : (Function.support fun ij : ℤ × ℤ ↦
      if e₁ ij.1 + e₂ ij.2 = N then (((-u₁) ^ ij.1 * (-u₂) ^ ij.2 : Rˣ).val) else 0) ⊆
      ((Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₂) B₂ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      fun ij hij ↦ by
    rw [Function.mem_support] at hij
    have heq : e₁ ij.1 + e₂ ij.2 = N := by by_contra hne; exact hij (ite_eq_right hne)
    have ha : e₁ ij.1 ∈ Finset.Icc M₁ (N - M₂) := by
      rw [Finset.mem_Icc]
      exact ⟨quad_exp_ge x₁ y₁ ij.1, by linarith [quad_exp_ge x₂ y₂ ij.2]⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨hB₁ (e₁ ij.1) ha ij.1 rfl, hB₂ (e₁ ij.1) ha ij.2 (by linarith)⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp_prod]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases hsum : e₁ ij.1 + e₂ ij.2 = N
  · rw [ite_eq_left hsum]
    have ha_mem : e₁ ij.1 ∈ Finset.Icc M₁ (N - M₂) := by
      rw [Finset.mem_Icc]
      exact ⟨quad_exp_ge x₁ y₁ ij.1, by linarith [quad_exp_ge x₂ y₂ ij.2]⟩
    rw [Finset.sum_eq_single (e₁ ij.1)]
    · rw [ite_eq_left ⟨rfl, by linarith⟩]
    · intro a _ hne; rw [ite_eq_right fun h ↦ hne h.1.symm]
    · intro hnot; exact absurd ha_mem hnot
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right fun h ↦ hsum (by linarith [h.1, h.2])]

/-- **Formal Liu--Yang identity**: for $p = m^2 + n^2$ with $\gcd(m, n) = 1$,
units $u, v \in R^\times$, $A, B \in \mathbb{Z}$, and $c \in \mathbb{N}_+$,
letting $S = 2 A - c$ and $T = 2 B - c$,
$$\langle -u X^A; X^c \rangle_\infty \langle -v X^B; X^c \rangle_\infty =
\sum_{k = 0}^{p - 1} u^k X^{k A + c k(k - 1)/2}
\langle -u^m v^n X^{c k m + (m S + n T + c p)/2}; X^{c p} \rangle_\infty
\langle -u^n v^{-m} X^{c k n + (n S - m T + c p)/2}; X^{c p} \rangle_\infty.$$ -/
theorem thetaBracket_liuYang (m n : ℤ) (p : ℕ+) (hp : (p : ℤ) = m ^ 2 + n ^ 2)
    (hcop : IsCoprime m n) (u v : Rˣ) (A B : ℤ) (c : ℕ+) :
    thetaBracket (-u) A c * thetaBracket (-v) B c =
      ∑ k ∈ Finset.range p,
        HahnSeries.single ((k : ℤ) * A + (c : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2))
          ((u ^ (k : ℤ) : Rˣ).val) *
        thetaBracket (-(u ^ m * v ^ n))
          ((c : ℤ) * (k : ℤ) * m + (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) +
            (c : ℤ) * (p : ℤ)) / 2) (c * p) *
        thetaBracket (-(u ^ n * v ^ (-m)))
          ((c : ℤ) * (k : ℤ) * n + (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) +
            (c : ℤ) * (p : ℤ)) / 2) (c * p) := by
  ext N
  rw [coeff_mul_thetaBracket, HahnSeries.coeff_sum]
  let e : Fin p × ℤ × ℤ ≃ ℤ × ℤ := liuYangEquiv hp hcop
  rw [← finsum_comp_equiv e]
  let S := 2 * A - (c : ℤ)
  let T := 2 * B - (c : ℤ)
  let x₁ : ℤ → ℤ := fun k ↦ (c : ℤ) * k * m + (m * S + n * T + (c : ℤ) * (p : ℤ)) / 2
  let x₂ : ℤ → ℤ := fun k ↦ (c : ℤ) * k * n + (n * S - m * T + (c : ℤ) * (p : ℤ)) / 2
  let shift : ℤ → ℤ := fun k ↦ k * A + (c : ℤ) * (k * (k - 1) / 2)
  have hfin_set : ∀ k : Fin p,
      {rs : ℤ × ℤ |
        shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
          (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N}.Finite := fun k ↦ by
    let M₁ := -(2 * (x₁ k) ^ 2 + ((c * p : ℕ+) : ℤ) ^ 2)
    let M₂ := -(2 * (x₂ k) ^ 2 + ((c * p : ℕ+) : ℤ) ^ 2)
    let B₁ := 2 * |x₁ k| + 2 * max |M₁| |N - shift k - M₂| + ((c * p : ℕ+) : ℤ) + 2
    let B₂ := 2 * |x₂ k| + 2 * max |M₂| |N - shift k - M₁| + ((c * p : ℕ+) : ℤ) + 2
    refine (Finset.Icc (-B₁) B₁ ×ˢ Finset.Icc (-B₂) B₂).finite_toSet.subset fun rs heq ↦ ?_
    change shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
      (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N at heq
    set e₁ := rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)
    set e₂ := rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)
    have hge1 : M₁ ≤ e₁ := quad_exp_ge (x₁ k) (c * p) rs.1
    have hge2 : M₂ ≤ e₂ := quad_exp_ge (x₂ k) (c * p) rs.2
    have hle1 : e₁ ≤ N - shift k - M₂ := by linarith
    have hle2 : e₂ ≤ N - shift k - M₁ := by linarith
    have habs1 : |e₁| ≤ max |M₁| |N - shift k - M₂| := by
      rcases le_or_gt 0 e₁ with h0 | h0
      · rw [abs_of_nonneg h0]
        exact le_trans (by linarith [le_abs_self (N - shift k - M₂)]) (le_max_right _ _)
      · rw [abs_of_neg h0]
        exact le_trans (by linarith [neg_le_abs M₁]) (le_max_left _ _)
    have habs2 : |e₂| ≤ max |M₂| |N - shift k - M₁| := by
      rcases le_or_gt 0 e₂ with h0 | h0
      · rw [abs_of_nonneg h0]
        exact le_trans (by linarith [le_abs_self (N - shift k - M₁)]) (le_max_right _ _)
      · rw [abs_of_neg h0]
        exact le_trans (by linarith [neg_le_abs M₂]) (le_max_left _ _)
    have hb1 := quad_exp_bound
      (rfl : rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2) = e₁)
    have hb2 := quad_exp_bound
      (rfl : rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2) = e₂)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp (by dsimp only [B₁]; linarith)),
       Finset.mem_Icc.mpr (abs_le.mp (by dsimp only [B₂]; linarith))⟩)
  have hfin_all : ∀ k : Fin p,
      (Function.support fun rs : ℤ × ℤ ↦
        if shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
            (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N
        then ((u ^ ((k : ℤ) + m * rs.1 + n * rs.2) * v ^ (n * rs.1 - m * rs.2) : Rˣ).val)
        else 0).Finite := fun k ↦ (hfin_set k).subset fun rs hrs ↦ by
    rw [Function.mem_support] at hrs
    by_contra hne; exact hrs (ite_eq_right hne)
  have hrhs : ∀ k : Fin p,
      (HahnSeries.single (shift k) ((u ^ (k : ℤ) : Rˣ).val) *
        thetaBracket (-(u ^ m * v ^ n)) (x₁ k) (c * p) *
        thetaBracket (-(u ^ n * v ^ (-m))) (x₂ k) (c * p)).coeff N =
      ∑ᶠ rs : ℤ × ℤ,
        if shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
            (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N
        then ((u ^ ((k : ℤ) + m * rs.1 + n * rs.2) * v ^ (n * rs.1 - m * rs.2) : Rˣ).val)
        else 0 := fun k ↦ by
    have hfin_mul :
        (Function.support fun ij : ℤ × ℤ ↦
          if (ij.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (ij.1 * (ij.1 - 1) / 2)) +
              (ij.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (ij.2 * (ij.2 - 1) / 2)) = N - shift k
          then (((-( -(u ^ m * v ^ n))) ^ ij.1 * (-( -(u ^ n * v ^ (-m)))) ^ ij.2 : Rˣ).val)
          else 0).Finite := (hfin_set k).subset fun rs hrs ↦ by
      rw [Function.mem_support] at hrs
      have heq : (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
          (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N - shift k := by
        by_contra hne; exact hrs (ite_eq_right hne)
      change shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
        (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N
      omega
    rw [mul_assoc, HahnSeries.coeff_single_mul, coeff_mul_thetaBracket, mul_finsum' _ _ hfin_mul]
    refine finsum_congr fun rs ↦ ?_
    have heq :
        (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
            (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N - shift k ↔
        shift k + (rs.1 * x₁ k + ((c * p : ℕ+) : ℤ) * (rs.1 * (rs.1 - 1) / 2)) +
            (rs.2 * x₂ k + ((c * p : ℕ+) : ℤ) * (rs.2 * (rs.2 - 1) / 2)) = N := by
      omega
    split_ifs with h1 h2 h2
    · rw [units_neg_neg, units_neg_neg, ← Units.val_mul]
      congr 1
      rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      calc u ^ (k : ℤ) *
            (u ^ (m * rs.1) * v ^ (n * rs.1) * (u ^ (n * rs.2) * v ^ (-m * rs.2)))
          = u ^ (k : ℤ) * u ^ (m * rs.1) * u ^ (n * rs.2) *
              (v ^ (n * rs.1) * v ^ (-m * rs.2)) := by
            ac_rfl
        _ = u ^ ((k : ℤ) + m * rs.1 + n * rs.2) * v ^ (n * rs.1 - m * rs.2) := by
            rw [← zpow_add, ← zpow_add, ← zpow_add, neg_mul, sub_eq_add_neg]
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · simp
  rw [← Fin.sum_univ_eq_sum_range]
  let F : Fin p × ℤ × ℤ → R := fun krs ↦
    if shift krs.1 + (krs.2.1 * x₁ krs.1 + ((c * p : ℕ+) : ℤ) * (krs.2.1 * (krs.2.1 - 1) / 2)) +
        (krs.2.2 * x₂ krs.1 + ((c * p : ℕ+) : ℤ) * (krs.2.2 * (krs.2.2 - 1) / 2)) = N
    then ((u ^ ((krs.1 : ℤ) + m * krs.2.1 + n * krs.2.2) *
      v ^ (n * krs.2.1 - m * krs.2.2) : Rˣ).val)
    else 0
  have hF_eq : ∀ krs : Fin p × ℤ × ℤ,
      (if ((e krs).1 * A + (c : ℤ) * ((e krs).1 * ((e krs).1 - 1) / 2)) +
          ((e krs).2 * B + (c : ℤ) * ((e krs).2 * ((e krs).2 - 1) / 2)) = N
        then (((-(-u)) ^ (e krs).1 * (-(-v)) ^ (e krs).2 : Rˣ).val) else 0) = F krs := by
    rintro ⟨k, r, s⟩
    have he_val : e (k, r, s) = ((k : ℤ) + m * r + n * s, n * r - m * s) := rfl
    rw [he_val, units_neg_neg, units_neg_neg]
    dsimp only [F, shift, x₁, x₂, S, T]
    rw [liuYang_exp_identity m n A B c p hp k r s]
  simp_rw [hF_eq]
  let Tset : Finset (Fin p × ℤ × ℤ) :=
    Finset.univ.biUnion fun k : Fin p ↦ (hfin_all k).toFinset.map
      ⟨fun rs ↦ (k, rs), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hT_sub : Function.support F ⊆ Tset := by
    rintro ⟨k, rs⟩ hk
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩)
    exact Finset.mem_map.mpr ⟨rs, (hfin_all k).mem_toFinset.mpr hk, rfl⟩
  rw [finsum_eq_sum_of_support_subset F hT_sub, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_map]
    exact (finsum_eq_sum_of_support_subset _ (s := (hfin_all k).toFinset)
      (fun rs hrs ↦ (hfin_all k).mem_toFinset.mpr hrs)).symm.trans (hrhs k).symm
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
    exact hne (Prod.mk.inj h).1.symm

/-! #### Formal Quintuple Series -/

/-- The formal quintuple product series
$Q(X^x, X^y) = \langle -X^{3 x + y}; X^{3 y} \rangle_\infty -
X^x \langle -X^{3 x + 2 y}; X^{3 y} \rangle_\infty \in R\mathopen{\lParen} X \mathclose{\rParen}$
for `x : ℤ` and `y : ℕ+`. -/
noncomputable def quintupleSeries (x : ℤ) (y : ℕ+) : R⸨X⸩ :=
  thetaBracket (-1 : Rˣ) (3 * x + (y : ℤ)) (3 * y) -
    HahnSeries.single x 1 * thetaBracket (-1 : Rˣ) (3 * x + 2 * (y : ℤ)) (3 * y)

/-- Definitional unfolding of `LaurentSeries.quintupleSeries`. -/
theorem quintupleSeries_def (x : ℤ) (y : ℕ+) :
    quintupleSeries (R := R) x y =
      thetaBracket (-1 : Rˣ) (3 * x + (y : ℤ)) (3 * y) -
        HahnSeries.single x 1 * thetaBracket (-1 : Rˣ) (3 * x + 2 * (y : ℤ)) (3 * y) :=
  rfl

/-- Shift law for `LaurentSeries.quintupleSeries`:
$Q(X^{x + t y}, X^y) = X^{-(3 t x + y t(3 t - 1)/2)} Q(X^x, X^y)$. -/
theorem quintupleSeries_shift (x : ℤ) (y : ℕ+) (t : ℤ) :
    quintupleSeries (R := R) (x + t * (y : ℤ)) y =
      HahnSeries.single (-(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2))) 1 *
        quintupleSeries x y := by
  rw [quintupleSeries_def, quintupleSeries_def, mul_sub]
  have h1 : 3 * (x + t * (y : ℤ)) + (y : ℤ) = (3 * x + (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) := by
    push_cast; ring
  have h2 : 3 * (x + t * (y : ℤ)) + 2 * (y : ℤ) =
      (3 * x + 2 * (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) := by
    push_cast; ring
  rw [h1, h2, thetaBracket_shift, thetaBracket_shift, units_neg_neg, one_zpow, Units.val_one]
  have ht := int_two_mul_tri_pred t
  have hp := int_two_mul_pent t
  have hexp1 : -(t * (3 * x + (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (t * (t - 1) / 2)) =
      -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) := by
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y]
    have hsub : t * (3 * t - 1) / 2 = 3 * (t * (t - 1) / 2) + t := by linarith
    rw [hsub]; ring
  have hexp2 : x + t * (y : ℤ) + -(t * (3 * x + 2 * (y : ℤ)) +
        ((3 * y : ℕ+) : ℤ) * (t * (t - 1) / 2)) =
      -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) + x := by
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y]
    have hsub : t * (3 * t - 1) / 2 = 3 * (t * (t - 1) / 2) + t := by linarith
    rw [hsub]; ring
  rw [hexp1, ← mul_assoc, HahnSeries.single_mul_single, mul_one, hexp2,
    ← mul_assoc, HahnSeries.single_mul_single, mul_one]

/-- Reflection symmetry for `LaurentSeries.quintupleSeries`:
$Q(X^{y - x}, X^y) = -X^{2 x - y} Q(X^x, X^y)$. -/
theorem quintupleSeries_reflect (x : ℤ) (y : ℕ+) :
    quintupleSeries (R := R) ((y : ℤ) - x) y =
      -(HahnSeries.single (2 * x - (y : ℤ)) 1) * quintupleSeries x y := by
  rw [quintupleSeries_def, quintupleSeries_def]
  have h1 : thetaBracket (-1 : Rˣ) (3 * ((y : ℤ) - x) + (y : ℤ)) (3 * y) =
      HahnSeries.single (3 * x - (y : ℤ)) 1 *
        thetaBracket (-1 : Rˣ) (3 * x + 2 * (y : ℤ)) (3 * y) := by
    have hr := thetaBracket_reflect (-1 : Rˣ) (3 * ((y : ℤ) - x) + (y : ℤ)) (3 * y)
    rw [show (-1 : Rˣ)⁻¹ = (-1 : Rˣ) by ext; simp] at hr
    rw [← hr]
    have ha : ((3 * y : ℕ+) : ℤ) - (3 * ((y : ℤ) - x) + (y : ℤ)) =
        (3 * x + 2 * (y : ℤ)) + (-1 : ℤ) * ((3 * y : ℕ+) : ℤ) := by
      push_cast; ring
    rw [ha, thetaBracket_shift, units_neg_neg, one_zpow, Units.val_one]
    congr 1
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y]; norm_num; ring_nf
  have h2 : thetaBracket (-1 : Rˣ) (3 * ((y : ℤ) - x) + 2 * (y : ℤ)) (3 * y) =
      HahnSeries.single (3 * x - 2 * (y : ℤ)) 1 *
        thetaBracket (-1 : Rˣ) (3 * x + (y : ℤ)) (3 * y) := by
    have hr := thetaBracket_reflect (-1 : Rˣ) (3 * ((y : ℤ) - x) + 2 * (y : ℤ)) (3 * y)
    rw [show (-1 : Rˣ)⁻¹ = (-1 : Rˣ) by ext; simp] at hr
    rw [← hr]
    have ha : ((3 * y : ℕ+) : ℤ) - (3 * ((y : ℤ) - x) + 2 * (y : ℤ)) =
        (3 * x + (y : ℤ)) + (-1 : ℤ) * ((3 * y : ℕ+) : ℤ) := by
      push_cast; ring
    rw [ha, thetaBracket_shift, units_neg_neg, one_zpow, Units.val_one]
    congr 1
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y]; norm_num; ring_nf
  rw [h1, h2, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    show (y : ℤ) - x + (3 * x - 2 * (y : ℤ)) = 2 * x - (y : ℤ) by ring,
    neg_mul, mul_sub, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
    show 2 * x - (y : ℤ) + x = 3 * x - (y : ℤ) by ring]
  ring

/-- Dual reflection symmetry for `LaurentSeries.quintupleSeries`:
$Q(X^x, X^y) = -X^{y - 2 x} Q(X^{y - x}, X^y)$. -/
theorem quintupleSeries_eq_neg_mul_reflect (x : ℤ) (y : ℕ+) :
    quintupleSeries (R := R) x y =
      -(HahnSeries.single ((y : ℤ) - 2 * x) 1) * quintupleSeries ((y : ℤ) - x) y := by
  have h := quintupleSeries_reflect (R := R) ((y : ℤ) - x) y
  rw [sub_sub_cancel, show 2 * ((y : ℤ) - x) - (y : ℤ) = (y : ℤ) - 2 * x by ring] at h
  exact h

/-- Vanishing of the formal quintuple series at `x = 0`: $Q(1, X^y) = 0$. -/
theorem quintupleSeries_zero (y : ℕ+) : quintupleSeries (R := R) 0 y = 0 := by
  rw [quintupleSeries_def, mul_zero, zero_add, zero_add, HahnSeries.single_zero_one, one_mul]
  have hr := thetaBracket_reflect (-1 : Rˣ) (y : ℤ) (3 * y)
  rw [show (-1 : Rˣ)⁻¹ = (-1 : Rˣ) by ext; simp,
    show ((3 * y : ℕ+) : ℤ) - (y : ℤ) = 2 * (y : ℤ) by push_cast; ring] at hr
  rw [hr, sub_self]

/-- Vanishing of the formal quintuple series at multiples of `y`: $Q(X^{t y}, X^y) = 0$. -/
theorem quintupleSeries_mul_y (y : ℕ+) (t : ℤ) :
    quintupleSeries (R := R) (t * (y : ℤ)) y = 0 := by
  have h := quintupleSeries_shift (R := R) 0 y t
  rw [zero_add, quintupleSeries_zero, mul_zero] at h
  exact h

/-- Expansion compatibility: substituting $X \mapsto X^d$ in $Q(X^x, X^y)$ yields
$Q(X^{d x}, X^{d y})$. -/
theorem quintupleSeries_expand (x : ℤ) (y : ℕ+) (d : ℕ+) :
    LaurentSeries.expand R d (quintupleSeries x y) = quintupleSeries ((d : ℤ) * x) (d * y) := by
  rw [quintupleSeries_def, quintupleSeries_def, map_sub, map_mul, expand_single,
    thetaBracket_expand, thetaBracket_expand]
  have h1 : (d : ℤ) * (3 * x + (y : ℤ)) = 3 * ((d : ℤ) * x) + ((d * y : ℕ+) : ℤ) := by
    push_cast; ring
  have h2 : (d : ℤ) * (3 * x + 2 * (y : ℤ)) = 3 * ((d : ℤ) * x) + 2 * ((d * y : ℕ+) : ℤ) := by
    push_cast; ring
  have h3 : d * (3 * y) = 3 * (d * y) := by apply PNat.eq; push_cast; ring
  rw [h1, h2, h3]

/-- Explicit bilateral coefficient formula for `LaurentSeries.quintupleSeries`, matching the
expansion $Q(X^x, X^y) = \sum_{k \in \mathbb{Z}} X^{y k(3 k - 1)/2 + 3 k x} (1 - X^{x + k y})$. -/
theorem coeff_quintupleSeries_eq_finsum (x : ℤ) (y : ℕ+) (n : ℤ) :
    (quintupleSeries (R := R) x y).coeff n =
      ∑ᶠ k : ℤ,
        ((if (y : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x = n then (1 : R) else 0) -
         (if (y : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (y : ℤ) = n
          then (1 : R) else 0)) := by
  rw [quintupleSeries_def, HahnSeries.coeff_sub, coeff_thetaBracket, HahnSeries.coeff_single_mul,
    one_mul, coeff_thetaBracket]
  have hexp1 : ∀ k : ℤ,
      k * (3 * x + (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (k * (k - 1) / 2) =
        (y : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * x := fun k ↦ by
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    have ht := int_two_mul_tri_pred k
    have hp := int_two_mul_pent k
    rw [h3y, show k * (3 * k - 1) / 2 = 3 * (k * (k - 1) / 2) + k by linarith]; ring
  have hexp2 : ∀ k : ℤ,
      k * (3 * x + 2 * (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (k * (k - 1) / 2) = n - x ↔
      (y : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (y : ℤ) = n := fun k ↦ by
    have hdiff : k * (3 * x + 2 * (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (k * (k - 1) / 2) + x =
        (y : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * x + k * (y : ℤ) := by
      have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
      have ht := int_two_mul_tri_pred k
      have hp := int_two_mul_pent k
      rw [h3y, show k * (3 * k - 1) / 2 = 3 * (k * (k - 1) / 2) + k by linarith]; ring
    rw [eq_sub_iff_add_eq, hdiff]
  have hf1 := finite_support_thetaBracket_term (-1 : Rˣ) (3 * x + (y : ℤ)) (3 * y) n
  have hf2 := finite_support_thetaBracket_term (-1 : Rˣ) (3 * x + 2 * (y : ℤ)) (3 * y) (n - x)
  rw [← finsum_sub_distrib hf1 hf2]
  refine finsum_congr fun k ↦ ?_
  simp only [units_neg_neg, one_zpow, Units.val_one, hexp1, hexp2]

end FormalTheta

section Witnesses

/-- Concrete non-vacuity witness for `LaurentSeries.quintupleSeries`: the $X^0$ and $X^1$
coefficients of $Q(X, X^3) \in \mathbb{Z}\mathopen{\lParen} X \mathclose{\rParen}$ are `1` and
`-2`. -/
theorem coeff_quintupleSeries_witness :
    (quintupleSeries (R := ℤ) 1 3).coeff 0 = 1 ∧
      (quintupleSeries (R := ℤ) 1 3).coeff 1 = -2 := by
  have he1 : ∀ k : ℤ,
      2 * (((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * 1) = 3 * k * (3 * k + 1) := by
    intro k
    have hp := int_two_mul_pent k
    push_cast
    linarith
  have he2 : ∀ k : ℤ,
      2 * (((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * 1 + k * ((3 : ℕ+) : ℤ)) =
        (3 * k + 1) * (3 * k + 2) := by
    intro k
    have hp := int_two_mul_pent k
    push_cast
    linarith
  constructor
  · rw [coeff_quintupleSeries_eq_finsum,
      finsum_eq_sum_of_support_subset _ (s := ({0} : Finset ℤ))]
    · decide
    · intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_singleton]
      by_contra hne
      apply hk
      have h1 : ((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * 1 ≠ 0 := by
        intro h
        have := he1 k
        have hzero : 3 * k * (3 * k + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with h3k | h3k1 <;> omega
      have h2 :
          ((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * 1 + k * ((3 : ℕ+) : ℤ) ≠ 0 := by
        intro h
        have := he2 k
        have hzero : (3 * k + 1) * (3 * k + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with h1' | h2' <;> omega
      rw [ite_eq_right h1, ite_eq_right h2, sub_self]
  · rw [coeff_quintupleSeries_eq_finsum,
      finsum_eq_sum_of_support_subset _ (s := ({-1, 0} : Finset ℤ))]
    · decide
    · intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      apply hk
      have h1 : ((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + 3 * k * 1 ≠ 1 := by
        intro h
        have := he1 k
        have h2' : 3 * k * (3 * k + 1) = 2 := by linarith
        have : 3 ∣ (2 : ℤ) := ⟨k * (3 * k + 1), by linarith⟩
        omega
      have h2 :
          ((3 : ℕ+) : ℤ) * (k * (3 * k - 1) / 2) + (3 * k + 1) * 1 + k * ((3 : ℕ+) : ℤ) ≠ 1 := by
        intro h
        have := he2 k
        have hzero : 9 * k * (k + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with h9k | hk1 <;> omega
      rw [ite_eq_right h1, ite_eq_right h2, sub_self]

end Witnesses

end LaurentSeries
