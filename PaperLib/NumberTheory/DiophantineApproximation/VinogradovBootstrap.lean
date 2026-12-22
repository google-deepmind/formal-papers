module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Vinogradov's Bootstrapping Lemma and Major-Arc Lebesgue Measure Bounds

This module proves two standard Diophantine tools used in applications of the Hardy–Littlewood
circle method:

- **Vinogradov's bootstrapping lemma** (`Real.exists_nat_distInt_mul_le_of_card_filter_distInt_le`):
  if $\alpha \in \mathbb{R}$ satisfies $\|\alpha n\|_{\mathbb{Z}} \le \delta_1$ on a subset of
  $\{1, \dots, L\}$ of density at least $\delta_2 \ge 32\,\delta_1$ with $L \ge 16/\delta_2$, then
  there exists a positive integer denominator $q \le 16/\delta_2$ such that
  $\|\alpha q\|_{\mathbb{Z}} \le \delta_1 / (\delta_2 L)$.
- **Major-arc Lebesgue measure bounds** (`Real.volume_setOf_distInt_mul_le`,
  `Real.volume_setOf_exists_distInt_mul_le`, and their $[0, 1)$ and `MeasureTheory.volume.real`
  variants): the set of $\theta \in [0, 1]$ with $\|q\theta\|_{\mathbb{Z}} \le \varepsilon$ has
  Lebesgue measure at most $2\varepsilon$, and the union over $1 \le q \le Q$ has Lebesgue measure
  at most $2\varepsilon Q$.

## Main declarations

- `Real.exists_nat_distInt_mul_le_of_card_filter_distInt_le`: Vinogradov's bootstrapping lemma.
- `Real.volume_setOf_distInt_mul_le`, `Real.volume_setOf_mem_Ico_distInt_mul_le`,
  `Real.volume_real_setOf_distInt_mul_le`, `Real.volume_real_setOf_mem_Ico_distInt_mul_le`:
  single-denominator major-arc Lebesgue measure bounds on $[0, 1]$ and $[0, 1)$.
- `Real.volume_setOf_exists_distInt_mul_le`, `Real.volume_setOf_mem_Ico_exists_distInt_mul_le`,
  `Real.volume_real_setOf_exists_distInt_mul_le`,
  `Real.volume_real_setOf_mem_Ico_exists_distInt_mul_le`: union major-arc Lebesgue measure bounds
  over $1 \le q \le Q$ on $[0, 1]$ and $[0, 1)$.

## References

* Ben Green, *Waring's problem with restricted digits*, arXiv:2309.09383 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Vinogradov's bootstrapping lemma -/

private lemma distInt_div_natCast_card_le {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.range q).filter fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε).card : ℝ) ≤
      2 * (q * ε) + 1 := by
  let K : ℕ := ⌊(q : ℝ) * ε⌋₊
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsub : (Finset.range q).filter (fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε) ⊆
      Finset.Icc 0 K ∪ (Finset.Icc 1 K).image (fun t ↦ q - t) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmq, hdist⟩
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / q := by positivity
    have hm_lt_one : (m : ℝ) / q < 1 := (div_lt_one hqR).mpr (Nat.cast_lt.mpr hmq)
    let k : ℤ := round ((m : ℝ) / q)
    have hhalf : |(m : ℝ) / q - k| ≤ 1 / 2 := by
      rw [← distInt_def]
      exact distInt_le_half ((m : ℝ) / q)
    have hk_ge : 0 ≤ k := by
      by_contra! hk_neg
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      linarith [(abs_le.mp hhalf).2]
    have hk_le : k ≤ 1 := by
      by_contra! hk_gt
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk_gt
      linarith [(abs_le.mp hhalf).1]
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rw [distInt_def] at hdist
    rcases hk_cases with hk0 | hk1
    · left
      have hle_eps : (m : ℝ) / q ≤ ε := by
        have h1 : |(m : ℝ) / q - (k : ℝ)| ≤ ε := hdist
        rw [hk0, Int.cast_zero, sub_zero, abs_of_nonneg hm_nonneg] at h1
        exact h1
      have hm_le : (m : ℝ) ≤ (q : ℝ) * ε := by
        rw [mul_comm]
        exact (div_le_iff₀ hqR).mp hle_eps
      exact ⟨Nat.zero_le m, Nat.le_floor hm_le⟩
    · right
      have h1_sub : 1 - (m : ℝ) / q ≤ ε := by
        have h1 : |(m : ℝ) / q - (k : ℝ)| ≤ ε := hdist
        rw [hk1, Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)] at h1
        exact h1
      have hqm_le : ((q - m : ℕ) : ℝ) ≤ (q : ℝ) * ε := by
        rw [Nat.cast_sub hmq.le]
        have h2 : (q : ℝ) - m = q * (1 - (m : ℝ) / q) := by field_simp [hqR.ne']
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1_sub hqR.le
      refine ⟨q - m, Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hqm_le⟩, by omega⟩
  have hcard : ((Finset.range q).filter fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε).card ≤
      2 * K + 1 := by
    calc ((Finset.range q).filter fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε).card
        ≤ (Finset.Icc 0 K ∪ (Finset.Icc 1 K).image (fun t ↦ q - t)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 0 K).card + ((Finset.Icc 1 K).image (fun t ↦ q - t)).card :=
          Finset.card_union_le _ _
      _ ≤ (K + 1) + (Finset.Icc 1 K).card :=
          Nat.add_le_add (by simp) Finset.card_image_le
      _ = 2 * K + 1 := by simp; omega
  have hK : (K : ℝ) ≤ (q : ℝ) * ε := Nat.floor_le (mul_nonneg hqR.le hε)
  have hcardR : (((Finset.range q).filter fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε).card : ℝ) ≤
      2 * (K : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private lemma card_filter_distInt_rat_mul_le {L q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs q) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.Icc 1 L).filter fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε).card : ℝ) ≤
      ((L : ℝ) / q + 1) * (2 * (q * ε) + 1) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  let f : ℕ → ℕ := fun r ↦ ((a * ((r : ℤ) + 1)) % (q : ℤ)).toNat
  have hf_mod : ∀ r : ℕ, (f r : ℤ) = (a * ((r : ℤ) + 1)) % (q : ℤ) := fun r ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hf_lt : ∀ r : ℕ, f r < q := fun r ↦ by
    have hlt : (f r : ℤ) < q := by
      rw [hf_mod r]
      exact Int.emod_lt_of_pos _ hqZ
    exact Int.ofNat_lt.mp hlt
  have hf_dist : ∀ (j r : ℕ),
      distInt ((a : ℝ) * (j * q + r + 1 : ℕ) / q) = distInt ((f r : ℝ) / q) := by
    intro j r
    let z : ℤ := a * ((r : ℤ) + 1)
    have hz_eq : z = (q : ℤ) * (z / (q : ℤ)) + (f r : ℤ) := by
      rw [hf_mod r, Int.mul_ediv_add_emod]
    have hsplit : (a : ℝ) * ((j * q + r + 1 : ℕ) : ℝ) / q =
        (f r : ℝ) / q + (((a * (j : ℤ) + z / (q : ℤ) : ℤ) : ℝ)) := by
      have hzR : (z : ℝ) = (q : ℝ) * (z / (q : ℤ) : ℤ) + (f r : ℝ) := by exact_mod_cast hz_eq
      have ha_mul : (a : ℝ) * ((j * q + r + 1 : ℕ) : ℝ) =
          (a : ℝ) * (j : ℝ) * q + (z : ℝ) := by
        push_cast [z]; ring
      rw [ha_mul, hzR]
      push_cast
      field_simp [hqR.ne']
      ring
    rw [hsplit, distInt_add_intCast]
  let R : Finset ℕ := (Finset.range q).filter fun r : ℕ ↦ distInt ((f r : ℝ) / q) ≤ ε
  let M : Finset ℕ := (Finset.range q).filter fun m : ℕ ↦ distInt ((m : ℝ) / q) ≤ ε
  have hf_inj : Set.InjOn f R := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hmod_eq : (a * ((r₁ : ℤ) + 1)) % (q : ℤ) = (a * ((r₂ : ℤ) + 1)) % (q : ℤ) := by
      rw [← hf_mod r₁, ← hf_mod r₂, hfeq]
    have hdvd_mul : (q : ℤ) ∣ a * ((r₁ : ℤ) - r₂) := by
      have hsub : a * ((r₁ : ℤ) - r₂) = a * ((r₁ : ℤ) + 1) - a * ((r₂ : ℤ) + 1) := by ring
      rw [hsub]
      let z₁ : ℤ := a * ((r₁ : ℤ) + 1)
      let z₂ : ℤ := a * ((r₂ : ℤ) + 1)
      have hz₁ : z₁ = (q : ℤ) * (z₁ / (q : ℤ)) + z₁ % (q : ℤ) := (Int.mul_ediv_add_emod _ _).symm
      have hz₂ : z₂ = (q : ℤ) * (z₂ / (q : ℤ)) + z₂ % (q : ℤ) := (Int.mul_ediv_add_emod _ _).symm
      refine ⟨z₁ / (q : ℤ) - z₂ / (q : ℤ), ?_⟩
      change z₁ - z₂ = (q : ℤ) * (z₁ / (q : ℤ) - z₂ / (q : ℤ))
      linarith [hmod_eq]
    have hcopZ : IsCoprime (q : ℤ) a :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
    have hdvd_sub : (q : ℤ) ∣ (r₁ : ℤ) - r₂ := hcopZ.dvd_of_dvd_mul_left hdvd_mul
    rcases hdvd_sub with ⟨k, hk⟩
    have hlt : |(r₁ : ℤ) - r₂| < q := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
      have hmul : (q : ℤ) ≤ |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_pos hqZ]
        exact le_mul_of_one_le_right hqZ.le hk1
      linarith [hk ▸ hlt]
    subst hk0
    simp only [mul_zero] at hk
    omega
  have hR_le_M : R.card ≤ M.card := by
    refine Finset.card_le_card_of_injOn f ?_ hf_inj
    intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨hf_lt r, hr.2⟩
  have hcover : (Finset.Icc 1 L).filter (fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε) ⊆
      (Finset.range (L / q + 1) ×ˢ R).image (fun p ↦ p.1 * q + p.2 + 1) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnL⟩, hdist⟩
    have hdivmod : (n - 1) / q * q + (n - 1) % q = n - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (n - 1) q
    rw [Finset.mem_image]
    refine ⟨((n - 1) / q, (n - 1) % q), Finset.mem_product.mpr ⟨?_, ?_⟩, by dsimp only; omega⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hq, ?_⟩
      rwa [← hf_dist ((n - 1) / q) ((n - 1) % q),
        show (n - 1) / q * q + (n - 1) % q + 1 = n by omega]
  have hT_le : ((Finset.Icc 1 L).filter fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε).card ≤
      (L / q + 1) * M.card := by
    calc ((Finset.Icc 1 L).filter fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε).card
        ≤ ((Finset.range (L / q + 1) ×ˢ R).image (fun p ↦ p.1 * q + p.2 + 1)).card :=
          Finset.card_le_card hcover
      _ ≤ (Finset.range (L / q + 1) ×ˢ R).card := Finset.card_image_le
      _ = (L / q + 1) * R.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (L / q + 1) * M.card := Nat.mul_le_mul_left _ hR_le_M
  have hdiv_le : ((L / q + 1 : ℕ) : ℝ) ≤ (L : ℝ) / q + 1 := by
    push_cast
    have hmul : ((L / q : ℕ) : ℝ) * q ≤ L := by exact_mod_cast Nat.div_mul_le_self L q
    linarith [(le_div_iff₀ hqR).mpr hmul]
  have hM_le : (M.card : ℝ) ≤ 2 * (q * ε) + 1 := distInt_div_natCast_card_le hq hε
  have hT_R : (((Finset.Icc 1 L).filter fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε).card : ℝ) ≤
      ((L / q + 1 : ℕ) : ℝ) * (M.card : ℝ) := by exact_mod_cast hT_le
  exact hT_R.trans (mul_le_mul hdiv_le hM_le (Nat.cast_nonneg _) (by positivity))

private lemma distInt_eq_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) : distInt x = |x| := by
  refine le_antisymm (by simpa using distInt_le_abs_sub_int x 0) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq x
  rw [hm]
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |x - m| + |x| := by
      calc |(m : ℝ)| = |-(x - m) + x| := by ring_nf
        _ ≤ |-(x - m)| + |x| := abs_add_le _ _
        _ = |x - m| + |x| := by rw [abs_neg]
    linarith

private lemma dvd_of_distInt_rat_mul_lt_inv {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs q) {n : ℕ} (hn : distInt ((a : ℝ) * n / q) < 1 / (q : ℝ)) :
    q ∣ n := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨k, hk⟩ := exists_int_distInt_eq ((a : ℝ) * n / q)
  rw [hk] at hn
  have hmul : |((a * (n : ℤ) - k * (q : ℤ) : ℤ) : ℝ)| < 1 := by
    have h1 : |((a * (n : ℤ) - k * (q : ℤ) : ℤ) : ℝ)| =
        (q : ℝ) * |(a : ℝ) * n / q - k| := by
      have heq : ((a * (n : ℤ) - k * (q : ℤ) : ℤ) : ℝ) =
          (q : ℝ) * ((a : ℝ) * n / q - k) := by
        push_cast; field_simp [hqR.ne']
      rw [heq, abs_mul, abs_of_pos hqR]
    rw [h1]
    calc (q : ℝ) * |(a : ℝ) * n / q - k| < (q : ℝ) * (1 / (q : ℝ)) :=
          mul_lt_mul_of_pos_left hn hqR
      _ = 1 := mul_one_div_cancel hqR.ne'
  have hz0 : a * (n : ℤ) - k * (q : ℤ) = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((a * (n : ℤ) - k * (q : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    linarith
  have hdvdZ : (q : ℤ) ∣ a * (n : ℤ) := ⟨k, by linarith⟩
  have hcopZ : IsCoprime (q : ℤ) a := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
  exact Int.natCast_dvd_natCast.mp (hcopZ.dvd_of_dvd_mul_left hdvdZ)

private lemma exists_mem_ge_mul_card_of_forall_dvd {S : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hS_pos : ∀ n ∈ S, 1 ≤ n) (hS_dvd : ∀ n ∈ S, q ∣ n) (hS_ne : S.Nonempty) :
    ∃ n ∈ S, q * S.card ≤ n := by
  let m₀ : ℕ := S.max' hS_ne
  refine ⟨m₀, S.max'_mem hS_ne, ?_⟩
  have hinj : Set.InjOn (· / q) S := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    have h1 := Nat.mul_div_cancel' (hS_dvd n₁ hn₁)
    have h2 := Nat.mul_div_cancel' (hS_dvd n₂ hn₂)
    rw [← h1, ← h2, heq]
  have hmaps : S.card ≤ (Finset.Icc 1 (m₀ / q)).card := by
    refine Finset.card_le_card_of_injOn (· / q) (fun n hn ↦ ?_) hinj
    rw [Finset.mem_coe, Finset.mem_Icc]
    rcases hS_dvd n hn with ⟨t, ht⟩
    have hn1 := hS_pos n hn
    have ht1 : 1 ≤ t := by
      by_contra! ht0
      have : t = 0 := by omega
      subst this
      omega
    have hdiv_eq : n / q = t := by rw [ht, Nat.mul_div_cancel_left _ hq]
    dsimp only
    rw [hdiv_eq]
    exact ⟨ht1, by rw [← hdiv_eq]; exact Nat.div_le_div_right (S.le_max' n hn)⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hmaps
  exact (Nat.mul_le_mul_left q hmaps).trans (Nat.mul_div_le m₀ q)

/-- **Vinogradov's bootstrapping lemma**: if $\alpha \in \mathbb{R}$ satisfies
$\|\alpha n\|_{\mathbb{Z}} \le \delta_1$ on a subset of $\{1, \dots, L\}$ of cardinality at least
$\delta_2 L$, where $\delta_1, \delta_2 > 0$, $\delta_2 \ge 32\,\delta_1$, and
$L \ge 16/\delta_2$, then there exists a positive integer $q \le 16/\delta_2$ such that
$\|\alpha q\|_{\mathbb{Z}} \le \delta_1 / (\delta_2 L)$. -/
theorem exists_nat_distInt_mul_le_of_card_filter_distInt_le
    (α : ℝ) {L : ℕ} (hL_pos : 1 ≤ L) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hδ : 32 * δ₁ ≤ δ₂) (hL : 16 / δ₂ ≤ (L : ℝ))
    (hS : δ₂ * (L : ℝ) ≤
      (((Finset.Icc 1 L).filter fun n : ℕ ↦ distInt (α * n) ≤ δ₁).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 16 / δ₂ ∧ distInt (α * q) ≤ δ₁ / (δ₂ * L) := by
  let S : Finset ℕ := (Finset.Icc 1 L).filter fun n : ℕ ↦ distInt (α * n) ≤ δ₁
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  obtain ⟨r, hr_approx, hr_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (n := 4 * L) (by positivity)
  let q : ℕ := r.den
  let a : ℤ := r.num
  let θ : ℝ := α - (r : ℝ)
  have hq_pos : 1 ≤ q := r.pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hq_le : q ≤ 4 * L := hr_den
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hθ_bd : |θ| ≤ 1 / (4 * (L : ℝ) * q) := by
    refine hr_approx.trans ?_
    have hden_pos1 : (0 : ℝ) < ((4 * L : ℕ) + 1 : ℝ) * q := by positivity
    have hden_pos2 : (0 : ℝ) < 4 * (L : ℝ) * q := by positivity
    rw [one_div_le_one_div hden_pos1 hden_pos2]
    push_cast
    linarith
  have hr_cast : (r : ℝ) = (a : ℝ) / q := Rat.cast_def r
  let ε : ℝ := δ₁ + 1 / (4 * (q : ℝ))
  have hε_nonneg : 0 ≤ ε := by positivity
  have hS_sub_T : S ⊆ (Finset.Icc 1 L).filter fun n : ℕ ↦ distInt ((a : ℝ) * n / q) ≤ ε := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnL⟩, hdist⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn1, hnL⟩, ?_⟩
    have heq : (a : ℝ) * n / q = α * n + -(θ * n) := by
      have : θ = α - (a : ℝ) / q := by rw [← hr_cast]
      rw [this]; ring
    have htri : distInt ((a : ℝ) * n / q) ≤ distInt (α * n) + distInt (θ * n) := by
      rw [heq]
      exact (distInt_add_le (α * n) (-(θ * n))).trans_eq (by rw [distInt_neg])
    have hθn_abs : |θ * n| ≤ 1 / (4 * (q : ℝ)) := by
      have hn_abs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_mul, hn_abs]
      calc |θ| * n ≤ (1 / (4 * (L : ℝ) * q)) * L :=
            mul_le_mul hθ_bd (Nat.cast_le.mpr hnL) (Nat.cast_nonneg n) (by positivity)
        _ = 1 / (4 * (q : ℝ)) := by field_simp [hLR.ne', hqR.ne']
    have hθn_dist : distInt (θ * n) ≤ 1 / (4 * (q : ℝ)) :=
      (distInt_le_abs_sub_int (θ * n) 0).trans (by simpa using hθn_abs)
    linarith
  have hT_bd : (S.card : ℝ) ≤ ((L : ℝ) / q + 1) * (2 * (q * ε) + 1) :=
    (Nat.cast_le.mpr (Finset.card_le_card hS_sub_T)).trans
      (card_filter_distInt_rat_mul_le hq_pos hcop hε_nonneg)
  have hS_upper : (S.card : ℝ) ≤
      2 * δ₁ * L + 2 * δ₁ * q + 4 * (L : ℝ) / q + 4 := by
    have h1 : 2 * (q * ε) + 1 ≤ 2 * δ₁ * q + 4 := by
      have hcalc : 2 * (q * ε) + 1 = 2 * δ₁ * q + 3 / 2 := by
        simp only [ε]; field_simp [hqR.ne']; ring
      linarith
    have h2 : ((L : ℝ) / q + 1) * (2 * (q * ε) + 1) ≤ ((L : ℝ) / q + 1) * (2 * δ₁ * q + 4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ((L : ℝ) / q + 1) * (2 * δ₁ * q + 4) =
        2 * δ₁ * L + 2 * δ₁ * q + 4 * (L : ℝ) / q + 4 := by
      field_simp [hqR.ne']; ring
    linarith
  have hδ₂L_pos : 0 < δ₂ * (L : ℝ) := mul_pos hδ₂ hLR
  have h16_le : 16 ≤ δ₂ * (L : ℝ) := by linarith [(div_le_iff₀ hδ₂).mp hL]
  have hterm1 : 2 * δ₁ * L ≤ (1 / 16) * (δ₂ * L) := by nlinarith
  have hterm2 : 2 * δ₁ * q ≤ (1 / 4) * (δ₂ * L) := by
    have hqR_le : (q : ℝ) ≤ 4 * L := by exact_mod_cast hq_le
    nlinarith
  have hterm4 : (4 : ℝ) ≤ (1 / 4) * (δ₂ * L) := by linarith
  have hinvq_gt : (1 / 4) * (δ₂ * L) < 4 * (L : ℝ) / q := by linarith
  have hq_lt : (q : ℝ) < 16 / δ₂ := by
    rw [lt_div_iff₀ hδ₂]
    have hmul : (1 / 4) * (δ₂ * L) * q < (4 * (L : ℝ) / q) * q :=
      mul_lt_mul_of_pos_right hinvq_gt hqR
    rw [div_mul_cancel₀ _ hqR.ne'] at hmul
    nlinarith
  have hδ₁_lt : δ₁ < 1 / (2 * (q : ℝ)) := by
    have hδ₂q : (q : ℝ) * δ₂ < 16 := (lt_div_iff₀ hδ₂).mp hq_lt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)]
    nlinarith
  have hS_dvd : ∀ n ∈ S, q ∣ n := by
    intro n hn
    have hnT := Finset.mem_filter.mp (hS_sub_T hn)
    have hlt_inv : distInt ((a : ℝ) * n / q) < 1 / (q : ℝ) := by
      calc distInt ((a : ℝ) * n / q) ≤ δ₁ + 1 / (4 * (q : ℝ)) := hnT.2
        _ < 1 / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)) := by linarith
        _ = 3 / (4 * (q : ℝ)) := by ring
        _ < 1 / (q : ℝ) := by
          have hpos : (0 : ℝ) < 4 * q := by positivity
          rw [show (1 / (q : ℝ)) = 4 / (4 * (q : ℝ)) by field_simp [hqR.ne']]
          exact div_lt_div_of_pos_right (by norm_num) hpos
    exact dvd_of_distInt_rat_mul_lt_inv hq_pos hcop hlt_inv
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    by_contra! h0
    have hcard0 : S.card = 0 := Nat.eq_zero_of_le_zero h0
    rw [hcard0, Nat.cast_zero] at hS
    linarith
  obtain ⟨n₀, hn₀S, hn₀_ge⟩ := exists_mem_ge_mul_card_of_forall_dvd hq_pos
    (fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1) hS_dvd hS_ne
  rcases Finset.mem_filter.mp hn₀S with ⟨hn₀Icc, hn₀_dist⟩
  have hn₀_le : n₀ ≤ L := (Finset.mem_Icc.mp hn₀Icc).2
  have hn₀_abs : |(n₀ : ℝ)| = n₀ := abs_of_nonneg (Nat.cast_nonneg n₀)
  have hθn₀_lt : |θ * n₀| < 1 / 2 := by
    rw [abs_mul, hn₀_abs]
    calc |θ| * n₀ ≤ (1 / (4 * (L : ℝ) * q)) * L :=
          mul_le_mul hθ_bd (Nat.cast_le.mpr hn₀_le) (Nat.cast_nonneg n₀) (by positivity)
      _ = 1 / (4 * (q : ℝ)) := by field_simp [hLR.ne', hqR.ne']
      _ ≤ 1 / 4 := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ < 1 / 2 := by norm_num
  rcases hS_dvd n₀ hn₀S with ⟨k, hk_eq⟩
  have hαn₀ : α * n₀ = θ * n₀ + ((a * (k : ℤ) : ℤ) : ℝ) := by
    have hn₀R : (n₀ : ℝ) = (q : ℝ) * k := by exact_mod_cast hk_eq
    have hα_eq : α = (a : ℝ) / q + θ := by rw [← hr_cast]; ring
    rw [hα_eq, add_mul, hn₀R]
    push_cast
    field_simp [hqR.ne']
    ring
  have hθn₀_abs : |θ| * n₀ ≤ δ₁ := by
    have heq : distInt (α * n₀) = |θ * n₀| := by
      rw [hαn₀, distInt_add_intCast, distInt_eq_abs_of_abs_lt_half hθn₀_lt]
    rw [← hn₀_abs, ← abs_mul, ← heq]
    exact hn₀_dist
  have hδ₂Lq_le : δ₂ * (L : ℝ) * q ≤ n₀ := by
    have h1 : (q : ℝ) * (S.card : ℝ) ≤ n₀ := by exact_mod_cast hn₀_ge
    nlinarith
  have hθq_le : |θ * q| ≤ δ₁ / (δ₂ * L) := by
    rw [abs_mul, abs_of_pos hqR, le_div_iff₀ hδ₂L_pos]
    have hmul : |θ| * (δ₂ * (L : ℝ) * q) ≤ |θ| * n₀ :=
      mul_le_mul_of_nonneg_left hδ₂Lq_le (abs_nonneg θ)
    linarith
  have hαq : α * q = θ * q + (a : ℝ) := by
    have hα_eq : α = (a : ℝ) / q + θ := by rw [← hr_cast]; ring
    rw [hα_eq, add_mul, div_mul_cancel₀ _ hqR.ne', add_comm]
  refine ⟨q, hq_pos, hq_lt.le, ?_⟩
  rw [hαq, distInt_add_intCast]
  exact (distInt_le_abs_sub_int (θ * q) 0).trans (by simpa using hθq_le)

/-! ### Major-arc Lebesgue measure bounds -/

/-- **Single-denominator major-arc Lebesgue measure bound on $[0, 1]$**: for every $q \ge 1$ and
$\varepsilon \ge 0$, the Lebesgue measure of
$\{\theta \in [0, 1] : \|q\theta\|_{\mathbb{Z}} \le \varepsilon\}$ is at most $2\varepsilon$. -/
theorem volume_setOf_distInt_mul_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε} ≤
      ENNReal.ofReal (2 * ε) := by
  by_cases hhalf : 1 / 2 ≤ ε
  · calc MeasureTheory.volume {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε}
        ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono fun _ h ↦ h.1
      _ = ENNReal.ofReal 1 := by rw [Real.volume_Icc, sub_zero]
      _ ≤ ENNReal.ofReal (2 * ε) := ENNReal.ofReal_le_ofReal (by linarith)
  · have hε_lt : ε < 1 / 2 := not_le.mp hhalf
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let U : Set ℝ :=
      Set.Icc (0 : ℝ) (ε / q) ∪ Set.Icc (1 - ε / q) 1 ∪
        ⋃ k ∈ Finset.Icc 1 (q - 1), Set.Icc ((k : ℝ) / q - ε / q) ((k : ℝ) / q + ε / q)
    have hsub : {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε} ⊆ U := by
      rintro θ ⟨⟨hθ0, hθ1⟩, hdist⟩
      rw [distInt_def] at hdist
      let k : ℤ := round (θ * q)
      have hk_ge : 0 ≤ k := by
        by_contra! hk_neg
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have h1 : θ * q - k ≤ ε := (abs_le.mp hdist).2
        have h0 : 0 ≤ θ * (q : ℝ) := mul_nonneg hθ0 hqR.le
        linarith
      have hk_le : k ≤ q := by
        by_contra! hk_gt
        have hk_ge1 : (q : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk_gt
        have h1 : -ε ≤ θ * q - k := (abs_le.mp hdist).1
        have hq1 : θ * (q : ℝ) ≤ q := mul_le_of_le_one_left hqR.le hθ1
        linarith
      let k' : ℕ := k.toNat
      have hk'_cast : (k' : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk_ge
      have hk'_le : k' ≤ q := by omega
      have habs_div : |θ - (k' : ℝ) / q| ≤ ε / q := by
        have heq : θ - (k' : ℝ) / q = (θ * q - k) / q := by
          rw [hk'_cast]; field_simp [hqR.ne']
        rw [heq, abs_div, abs_of_pos hqR]
        exact div_le_div_of_nonneg_right hdist hqR.le
      have hlo : (k' : ℝ) / q - ε / q ≤ θ := by linarith [(abs_le.mp habs_div).1]
      have hhi : θ ≤ (k' : ℝ) / q + ε / q := by linarith [(abs_le.mp habs_div).2]
      by_cases hk0 : k' = 0
      · left; left
        rw [hk0, Nat.cast_zero, zero_div, zero_add] at hhi
        exact ⟨hθ0, hhi⟩
      · by_cases hkq : k' = q
        · left; right
          rw [hkq, div_self hqR.ne'] at hlo
          exact ⟨hlo, hθ1⟩
        · right
          refine Set.mem_iUnion₂.mpr ⟨k', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨hlo, hhi⟩⟩
    have hvol_U : MeasureTheory.volume U ≤ ENNReal.ofReal (2 * ε) := by
      have hsum : MeasureTheory.volume U ≤
          MeasureTheory.volume (Set.Icc (0 : ℝ) (ε / q)) +
            MeasureTheory.volume (Set.Icc (1 - ε / q) 1) +
            ∑ k ∈ Finset.Icc 1 (q - 1),
              MeasureTheory.volume (Set.Icc ((k : ℝ) / q - ε / q) ((k : ℝ) / q + ε / q)) := by
        calc MeasureTheory.volume U
            ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) (ε / q) ∪ Set.Icc (1 - ε / q) 1) +
                MeasureTheory.volume
                  (⋃ k ∈ Finset.Icc 1 (q - 1),
                    Set.Icc ((k : ℝ) / q - ε / q) ((k : ℝ) / q + ε / q)) :=
              MeasureTheory.measure_union_le _ _
          _ ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) (ε / q)) +
                MeasureTheory.volume (Set.Icc (1 - ε / q) 1) +
                ∑ k ∈ Finset.Icc 1 (q - 1),
                  MeasureTheory.volume (Set.Icc ((k : ℝ) / q - ε / q) ((k : ℝ) / q + ε / q)) :=
              add_le_add (MeasureTheory.measure_union_le _ _)
                (MeasureTheory.measure_biUnion_finset_le _ _)
      have h1 : MeasureTheory.volume (Set.Icc (0 : ℝ) (ε / q)) = ENNReal.ofReal (ε / q) := by
        rw [Real.volume_Icc, sub_zero]
      have h2 : MeasureTheory.volume (Set.Icc (1 - ε / q) 1) = ENNReal.ofReal (ε / q) := by
        rw [Real.volume_Icc, show (1 : ℝ) - (1 - ε / q) = ε / q by ring]
      have h3 : ∀ k : ℕ,
          MeasureTheory.volume (Set.Icc ((k : ℝ) / q - ε / q) ((k : ℝ) / q + ε / q)) =
            ENNReal.ofReal (2 * ε / q) := fun k ↦ by
        rw [Real.volume_Icc, show (k : ℝ) / q + ε / q - ((k : ℝ) / q - ε / q) = 2 * ε / q by ring]
      rw [h1, h2] at hsum
      simp_rw [h3, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
      refine hsum.trans_eq ?_
      rw [← ENNReal.ofReal_natCast (q - 1),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (div_nonneg hε hqR.le) (div_nonneg hε hqR.le),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Nat.cast_sub hq, Nat.cast_one]
      field_simp [hqR.ne']
      ring
    exact (MeasureTheory.measure_mono hsub).trans hvol_U

/-- **Union major-arc Lebesgue measure bound on $[0, 1]$**: for every $Q \in \mathbb{N}$ and
$\varepsilon \ge 0$, the Lebesgue measure of
$\{\theta \in [0, 1] : \exists q \in [1, Q], \|q\theta\|_{\mathbb{Z}} \le \varepsilon\}$ is at
most $2\varepsilon Q$. -/
theorem volume_setOf_exists_distInt_mul_le (Q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume
        {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distInt (θ * q) ≤ ε} ≤
      ENNReal.ofReal (2 * ε * Q) := by
  have heq : {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distInt (θ * q) ≤ ε} =
      ⋃ q ∈ Finset.Icc 1 Q, {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun ⟨hθ, q, hq1, hqQ, hdist⟩ ↦ ⟨q, ⟨hq1, hqQ⟩, hθ, hdist⟩,
      fun ⟨q, ⟨hq1, hqQ⟩, hθ, hdist⟩ ↦ ⟨hθ, q, hq1, hqQ, hdist⟩⟩
  rw [heq]
  calc MeasureTheory.volume
          (⋃ q ∈ Finset.Icc 1 Q, {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε})
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          MeasureTheory.volume {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ENNReal.ofReal (2 * ε) :=
        Finset.sum_le_sum fun q hq ↦
          volume_setOf_distInt_mul_le q (Finset.mem_Icc.mp hq).1 hε
    _ = ENNReal.ofReal (2 * ε * Q) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q), mul_comm (Q : ℝ)]

/-- **Single-denominator major-arc Lebesgue measure bound on $[0, 1)$**: for every $q \ge 1$ and
$\varepsilon \ge 0$, the Lebesgue measure of
$\{\theta \in [0, 1) : \|q\theta\|_{\mathbb{Z}} \le \varepsilon\}$ is at most $2\varepsilon$. -/
theorem volume_setOf_mem_Ico_distInt_mul_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume {θ ∈ Set.Ico (0 : ℝ) 1 | distInt (θ * q) ≤ ε} ≤
      ENNReal.ofReal (2 * ε) := by
  refine (MeasureTheory.measure_mono fun _ h ↦ ?_).trans
    (volume_setOf_distInt_mul_le q hq hε)
  exact ⟨Set.Ico_subset_Icc_self h.1, h.2⟩

/-- **Union major-arc Lebesgue measure bound on $[0, 1)$**: for every $Q \in \mathbb{N}$ and
$\varepsilon \ge 0$, the Lebesgue measure of
$\{\theta \in [0, 1) : \exists q \in [1, Q], \|q\theta\|_{\mathbb{Z}} \le \varepsilon\}$ is at
most $2\varepsilon Q$. -/
theorem volume_setOf_mem_Ico_exists_distInt_mul_le (Q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume
        {θ ∈ Set.Ico (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distInt (θ * q) ≤ ε} ≤
      ENNReal.ofReal (2 * ε * Q) := by
  refine (MeasureTheory.measure_mono fun _ h ↦ ?_).trans
    (volume_setOf_exists_distInt_mul_le Q hε)
  exact ⟨Set.Ico_subset_Icc_self h.1, h.2⟩

/-- Real-valued single-denominator major-arc Lebesgue measure bound on $[0, 1]$. -/
theorem volume_real_setOf_distInt_mul_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real {θ ∈ Set.Icc (0 : ℝ) 1 | distInt (θ * q) ≤ ε} ≤ 2 * ε := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_setOf_distInt_mul_le q hq hε)

/-- Real-valued union major-arc Lebesgue measure bound on $[0, 1]$. -/
theorem volume_real_setOf_exists_distInt_mul_le (Q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real
        {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distInt (θ * q) ≤ ε} ≤ 2 * ε * Q := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_setOf_exists_distInt_mul_le Q hε)

/-- Real-valued single-denominator major-arc Lebesgue measure bound on $[0, 1)$. -/
theorem volume_real_setOf_mem_Ico_distInt_mul_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real {θ ∈ Set.Ico (0 : ℝ) 1 | distInt (θ * q) ≤ ε} ≤ 2 * ε := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (volume_setOf_mem_Ico_distInt_mul_le q hq hε)

/-- Real-valued union major-arc Lebesgue measure bound on $[0, 1)$. -/
theorem volume_real_setOf_mem_Ico_exists_distInt_mul_le (Q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasureTheory.volume.real
        {θ ∈ Set.Ico (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ distInt (θ * q) ≤ ε} ≤ 2 * ε * Q := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (volume_setOf_mem_Ico_exists_distInt_mul_le Q hε)

/-! ### Non-vacuity witnesses -/

example :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 16 / (1 / 2 : ℝ) ∧
      distInt ((0 : ℝ) * q) ≤ (1 / 64 : ℝ) / ((1 / 2 : ℝ) * 32) := by
  refine exists_nat_distInt_mul_le_of_card_filter_distInt_le (0 : ℝ) (L := 32) (by norm_num)
    (δ₁ := 1 / 64) (δ₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hfilter : ((Finset.Icc 1 32).filter fun n : ℕ ↦ distInt ((0 : ℝ) * n) ≤ 1 / 64) =
      Finset.Icc 1 32 := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_mul, distInt_zero, and_iff_left_iff_imp]
    intro _
    norm_num
  rw [hfilter]
  norm_num

example :
    (1 / 2 : ℝ) ∈ {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ∧ distInt (θ * q) ≤ 1 / 8} ∧
      MeasureTheory.volume
          {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ∧ distInt (θ * q) ≤ 1 / 8} ≤
        ENNReal.ofReal (2 * (1 / 8 : ℝ) * (2 : ℕ)) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, 2, by norm_num, le_rfl, ?_⟩,
    volume_setOf_exists_distInt_mul_le 2 (by norm_num)⟩
  norm_num [distInt_one]

end Real
