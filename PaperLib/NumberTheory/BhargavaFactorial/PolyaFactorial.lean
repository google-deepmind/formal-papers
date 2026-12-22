module

public import PaperLib.NumberTheory.BhargavaFactorial.Factorial
public import PaperLib.RingTheory.DedekindDomain.ClassGroup.Localization

/-!
# Pólya–Ostrowski Factorial Ideals over Dedekind Domains

This module develops the Pólya--Ostrowski theory of Bhargava factorials for the full ring $S = R$
of a Dedekind domain $R$ with finite residue quotients, proving that $\nu_{R,\mathfrak{p}}(n) =
w_{q_{\mathfrak{p}}}(n)$ via base-$q_{\mathfrak{p}}$ uniformizer $\mathfrak{p}$-orderings, where
$q_{\mathfrak{p}} = \#(R/\mathfrak{p})$ and $w_q(n) = \sum_{j=1}^n \lfloor n / q^j \rfloor$ is the
Legendre weight.

## Main declarations

- `Nat.legendreWeight`, `Nat.legendreWeight_def`, `Nat.legendreWeight_zero_right`,
  `Nat.legendreWeight_zero_left`, `Nat.legendreWeight_one_left`,
  `Nat.legendreWeight_eq_zero_of_lt`, `Nat.legendreWeight_self`, `Nat.legendreWeight_mono`,
  `Nat.legendreWeight_eq_sum_Icc_of_le`, `Nat.legendreWeight_succ`,
  `Nat.legendreWeight_succ_sub`, `Nat.legendreWeight_sub_pred`: Legendre weights
  $w_q(n) = \sum_{j=1}^{n} \lfloor n / q^j \rfloor$ and their recurrence differences.
- `Ring.HasFiniteQuotients.of_ringEquiv`: transport of finite residue quotients along a ring
  isomorphism.
- `IsDedekindDomain.bhargavaVal_univ_eq_legendreWeight`, `IsDedekindDomain.bhargavaCocycle_univ_eq`,
  `IsDedekindDomain.bhargavaFactorial_univ_eq_finprod_legendreWeight`,
  `IsDedekindDomain.bhargavaFactorialUnit_univ_eq_finprod`: Pólya--Ostrowski prime valuation,
  recurrence cocycle, and prime-power factorization of $[n]!_{R,R}$ via base-$q$ uniformizer
  $\mathfrak{p}$-orderings.

## References

* Brian Diaz, *Bhargava Gamma functions for determinant-admissible sets*, arXiv:2607.26321
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors

namespace Nat

/-- The Legendre weight `w_q(n) = ∑_{1 ≤ j ≤ n} ⌊n / q^j⌋`. -/
def legendreWeight (q n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, n / q ^ j

/-- Definitional unfolding of `Nat.legendreWeight`. -/
theorem legendreWeight_def (q n : ℕ) :
    legendreWeight q n = ∑ j ∈ Finset.Icc 1 n, n / q ^ j := by rfl

/-- At `n = 0`, `Nat.legendreWeight q 0 = 0`. -/
@[simp, grind =]
theorem legendreWeight_zero_right (q : ℕ) : legendreWeight q 0 = 0 := by
  simp [legendreWeight_def]

/-- At base `q = 0`, `Nat.legendreWeight 0 n = 0`. -/
@[simp, grind =]
theorem legendreWeight_zero_left (n : ℕ) : legendreWeight 0 n = 0 := by
  rw [legendreWeight_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [zero_pow (by omega), Nat.div_zero]

/-- At base `q = 1`, `Nat.legendreWeight 1 n = n ^ 2`. -/
@[simp, grind =]
theorem legendreWeight_one_left (n : ℕ) : legendreWeight 1 n = n ^ 2 := by
  rw [legendreWeight_def]
  simp [sq]

/-- If `n < q`, then `Nat.legendreWeight q n = 0`. -/
@[simp, grind =]
theorem legendreWeight_eq_zero_of_lt {q n : ℕ} (hnq : n < q) : legendreWeight q n = 0 := by
  rw [legendreWeight_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  exact Nat.div_eq_of_lt (lt_of_lt_of_le hnq (Nat.le_self_pow hj1 q))

/-- For `2 ≤ q`, `Nat.legendreWeight q q = 1`. -/
theorem legendreWeight_self {q : ℕ} (hq : 2 ≤ q) : legendreWeight q q = 1 := by
  rw [legendreWeight_def]
  have h1 : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · simp [Nat.div_self (by omega : 0 < q)]
  · intro j hj hj1
    have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hlt : q < q ^ j :=
      lt_of_lt_of_le (by nlinarith : q < q ^ 2) (Nat.pow_le_pow_right (by omega) hj2)
    exact Nat.div_eq_of_lt hlt
  · intro hnot; exact absurd h1 hnot

/-- Monotonicity of `Nat.legendreWeight q` in `n`. -/
theorem legendreWeight_mono (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    legendreWeight q m ≤ legendreWeight q n := by
  rw [legendreWeight_def, legendreWeight_def]
  exact (Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right hmn).trans
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hmn))

/-- For `2 ≤ q` and `n ≤ N`, extending the Legendre sum up to `N` leaves `legendreWeight q n`
unchanged. -/
theorem legendreWeight_eq_sum_Icc_of_le {q n N : ℕ} (hq : 2 ≤ q) (hn : n ≤ N) :
    legendreWeight q n = ∑ j ∈ Finset.Icc 1 N, n / q ^ j := by
  rw [legendreWeight_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjnot ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hj hjnot
  have hnj : n < j := hjnot hj.1
  have hjpow : j < q ^ j := Nat.lt_pow_self (by omega)
  exact Nat.div_eq_of_lt (hnj.trans hjpow)

/-- Step identity for `Nat.legendreWeight` at `2 ≤ q`. -/
theorem legendreWeight_succ {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    legendreWeight q (n + 1) =
      legendreWeight q n + ∑ j ∈ Finset.Icc 1 (n + 1), if q ^ j ∣ n + 1 then 1 else 0 := by
  rw [legendreWeight_def, legendreWeight_eq_sum_Icc_of_le hq (Nat.le_succ n),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_div]

/-- Forward difference of `Nat.legendreWeight` at `2 ≤ q`. -/
theorem legendreWeight_succ_sub {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    legendreWeight q (n + 1) - legendreWeight q n =
      ∑ j ∈ Finset.Icc 1 (n + 1), if q ^ j ∣ n + 1 then 1 else 0 := by
  rw [legendreWeight_succ hq n, Nat.add_sub_cancel_left]

/-- Backward difference of `Nat.legendreWeight` for `2 ≤ q` and `1 ≤ n`. -/
theorem legendreWeight_sub_pred {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    legendreWeight q n - legendreWeight q (n - 1) =
      ∑ j ∈ Finset.Icc 1 n, if q ^ j ∣ n then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simpa using legendreWeight_succ_sub hq m

end Nat

namespace Ring.HasFiniteQuotients

/-- Transport of `Ring.HasFiniteQuotients` across a ring isomorphism. -/
theorem of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [HasFiniteQuotients A]
    (e : A ≃+* B) : HasFiniteQuotients B where
  finiteQuotient {I} hI := by
    have hcomap : I.comap (e : A →+* B) ≠ ⊥ := by
      intro h0
      apply hI
      rw [← Ideal.map_comap_of_surjective (e : A →+* B) e.surjective I, h0, Ideal.map_bot]
    have : Finite (A ⧸ I.comap (e : A →+* B)) := finiteQuotient hcomap
    exact Finite.of_equiv _
      (Ideal.quotientEquiv (I.comap (e : A →+* B)) I e
        (Ideal.map_comap_of_surjective (e : A →+* B) e.surjective I).symm).toEquiv

end Ring.HasFiniteQuotients

namespace IsDedekindDomain

section PolyaFactorial

private lemma infinite_of_heightOneSpectrum {R : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) : Infinite R := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ : Field R := (Finite.isField_of_domain R).toField
  exact (Ideal.eq_bot_or_top p.asIdeal).elim p.ne_bot p.isPrime.ne_top

private lemma mod_pow_succ_eq {q x : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    x % q ^ (j + 1) = q ^ j * ((x / q ^ j) % q) + x % q ^ j := by
  have hqj : 0 < q ^ j := pow_pos hq j
  have hdiv : x = q ^ (j + 1) * (x / q ^ (j + 1)) +
      (q ^ j * ((x / q ^ j) % q) + x % q ^ j) := by
    have h1 : x = q ^ j * (x / q ^ j) + x % q ^ j := (Nat.div_add_mod x (q ^ j)).symm
    have h2 : x / q ^ j = q * ((x / q ^ j) / q) + (x / q ^ j) % q :=
      (Nat.div_add_mod (x / q ^ j) q).symm
    have h3 : (x / q ^ j) / q = x / q ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [h3] at h2
    calc
      x = q ^ j * (q * (x / q ^ (j + 1)) + (x / q ^ j) % q) + x % q ^ j := by
          conv_lhs => rw [h1, h2]
      _ = q ^ (j + 1) * (x / q ^ (j + 1)) + (q ^ j * ((x / q ^ j) % q) + x % q ^ j) := by
          rw [pow_succ]; ring
  have hlt : q ^ j * ((x / q ^ j) % q) + x % q ^ j < q ^ (j + 1) := by
    have hr1 : x % q ^ j < q ^ j := Nat.mod_lt x hqj
    have hr2 : (x / q ^ j) % q + 1 ≤ q := Nat.succ_le_of_lt (Nat.mod_lt _ hq)
    calc
      q ^ j * ((x / q ^ j) % q) + x % q ^ j < q ^ j * ((x / q ^ j) % q) + q ^ j :=
          Nat.add_lt_add_left hr1 _
      _ = q ^ j * ((x / q ^ j) % q + 1) := by ring
      _ ≤ q ^ j * q := Nat.mul_le_mul_left _ hr2
      _ = q ^ (j + 1) := (pow_succ q j).symm
  conv_lhs => rw [hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_eq_iff_forall_lt {q m n : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    m % q ^ j = n % q ^ j ↔ ∀ k < j, (m / q ^ k) % q = (n / q ^ k) % q := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    constructor
    · intro h k hk
      have hqj : 0 < q ^ j := pow_pos hq j
      have hm := mod_pow_succ_eq (x := m) hq j
      have hn := mod_pow_succ_eq (x := n) hq j
      have hmodj : m % q ^ j = n % q ^ j := by
        have h1 := congrArg (· % q ^ j) h
        rw [hm, hn, Nat.mul_add_mod, Nat.mul_add_mod] at h1
        simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ hqj)] using h1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact (ih.mp hmodj) k hlt
      · rw [hm, hn, hmodj] at h
        exact Nat.eq_of_mul_eq_mul_left hqj (Nat.add_right_cancel h)
    · intro h
      rw [mod_pow_succ_eq hq j, mod_pow_succ_eq hq j,
        ih.mpr (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), h j (Nat.lt_succ_self j)]

private lemma mul_add_lt_of_lt_div {n d t r : ℕ} (ht : t < n / d) (hr : r < d) :
    t * d + r < n :=
  calc
    t * d + r < t * d + d := Nat.add_lt_add_left hr _
    _ = (t + 1) * d := by ring
    _ ≤ (n / d) * d := Nat.mul_le_mul_right d ht
    _ ≤ n := Nat.div_mul_le_self n d

private lemma card_filter_range_mod_eq {d n : ℕ} (hd : 0 < d) :
    ((Finset.range n).filter fun m ↦ m % d = n % d).card = n / d := by
  let f : Fin (n / d) → ℕ := fun t ↦ d * t.val + n % d
  have hfinj : Function.Injective f := fun t₁ t₂ h ↦ Fin.ext <| by
    have hdiv := congrArg (· / d) h
    simp only [f] at hdiv
    rwa [Nat.mul_add_div hd, Nat.mul_add_div hd,
      Nat.div_eq_of_lt (Nat.mod_lt n hd), add_zero, add_zero] at hdiv
  have himg : (Finset.univ : Finset (Fin (n / d))).image f =
      (Finset.range n).filter fun m ↦ m % d = n % d := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨by simpa [mul_comm] using mul_add_lt_of_lt_div t.isLt (Nat.mod_lt n hd),
        by simp [f, Nat.mul_add_mod_self_left]⟩
    · rintro ⟨hm, hmod⟩
      have hlt : m / d < n / d := by
        have h1 : d * (m / d) + n % d = m := by rw [← hmod]; exact Nat.div_add_mod m d
        have h2 : d * (n / d) + n % d = n := Nat.div_add_mod n d
        by_contra! hge; have := Nat.mul_le_mul_left d hge; omega
      exact ⟨⟨m / d, hlt⟩, by simp only [f, ← hmod]; exact Nat.div_add_mod m d⟩
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma prod_exp_neg_eq_exp_neg_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, WithZero.exp (-(f i : ℤ))) = WithZero.exp (-((∑ i ∈ s, f i : ℕ) : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his, ih, ← WithZero.exp_add]
    congr 1; push_cast; ring

private lemma exists_base_pOrdering {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (p : HeightOneSpectrum R) :
    ∃ a : ℕ → R, IsPOrdering p Set.univ a ∧
      ∀ n : ℕ, (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors =
          Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n := by
  classical
  let q : ℕ := Nat.card (R ⧸ p.asIdeal)
  have _ : Finite (R ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let _ := Ideal.Quotient.field p.asIdeal
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq1 : 1 < q := by omega
  have hq0 : 0 < q := by omega
  let e0 : R ⧸ p.asIdeal ≃ Fin q := Finite.equivFinOfCardEq rfl
  let e : R ⧸ p.asIdeal ≃ Fin q := e0.trans (Equiv.swap 0 (e0 0))
  have he0 : e 0 = 0 := by simp [e]
  let rep : Fin q → R := fun d ↦ if d = 0 then 0 else Quotient.out (e.symm d)
  have hrep0 : rep 0 = 0 := ite_eq_left rfl
  have hrep_mk : ∀ d : Fin q, Ideal.Quotient.mk p.asIdeal (rep d) = e.symm d := fun d ↦ by
    by_cases hd : d = 0
    · subst hd; simp [rep, ← he0]
    · simp [rep, hd]
  have hrep_mem_iff : ∀ d₁ d₂ : Fin q, rep d₁ - rep d₂ ∈ p.asIdeal ↔ d₁ = d₂ := fun d₁ d₂ ↦ by
    rw [← Ideal.Quotient.eq, hrep_mk d₁, hrep_mk d₂, Equiv.apply_eq_iff_eq]
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  let digit : ℕ → ℕ → Fin q := fun n k ↦ ⟨(n / q ^ k) % q, Nat.mod_lt _ hq0⟩
  let a : ℕ → R := fun n ↦ ∑ k ∈ Finset.range (n + 1), rep (digit n k) * π ^ k
  have ha_eq_range : ∀ {n N : ℕ}, n + 1 ≤ N →
      a n = ∑ k ∈ Finset.range N, rep (digit n k) * π ^ k := fun {n N} hN ↦ by
    refine Finset.sum_subset (Finset.range_mono hN) fun k hk hknot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hknot
    have hnk : n < q ^ k := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hq1)
    have hd0 : digit n k = 0 := by ext; simp [digit, Nat.div_eq_of_lt hnk]
    simp [hd0, hrep0]
  have hval_diff : ∀ {m n : ℕ} (hmn : m ≠ n),
      ∃ k₀ : ℕ, k₀ < max m n + 1 ∧
        (∀ j : ℕ, m % q ^ j = n % q ^ j ↔ j ≤ k₀) ∧
        p.intValuation (a m - a n) = WithZero.exp (-(k₀ : ℤ)) := by
    intro m n hmn
    let N := max m n + 1
    have hmod_ne_N : m % q ^ N ≠ n % q ^ N := by
      have hmN : m < q ^ N := (Nat.lt_succ_of_le (le_max_left m n)).trans (Nat.lt_pow_self hq1)
      have hnN : n < q ^ N := (Nat.lt_succ_of_le (le_max_right m n)).trans (Nat.lt_pow_self hq1)
      rwa [Nat.mod_eq_of_lt hmN, Nat.mod_eq_of_lt hnN]
    have hex : ∃ k, (m / q ^ k) % q ≠ (n / q ^ k) % q := by
      by_contra! hall
      exact hmod_ne_N ((mod_pow_eq_iff_forall_lt (by omega) N).mpr fun k _ ↦ hall k)
    let k₀ := Nat.find hex
    have hk₀_spec : (m / q ^ k₀) % q ≠ (n / q ^ k₀) % q := Nat.find_spec hex
    have hk₀_min : ∀ k < k₀, (m / q ^ k) % q = (n / q ^ k) % q := fun k hk ↦
      by_contra fun hne ↦ Nat.find_min hex hk hne
    have hk₀_lt : k₀ < N := by
      by_contra! hge
      exact hmod_ne_N ((mod_pow_eq_iff_forall_lt (by omega) N).mpr fun k hk ↦
        hk₀_min k (lt_of_lt_of_le hk hge))
    have hmod_iff : ∀ j : ℕ, m % q ^ j = n % q ^ j ↔ j ≤ k₀ := fun j ↦ by
      rw [mod_pow_eq_iff_forall_lt (by omega) j]
      exact ⟨fun h ↦ by_contra fun hnot ↦ hk₀_spec (h k₀ (not_le.mp hnot)),
        fun hj k hk ↦ hk₀_min k (lt_of_lt_of_le hk hj)⟩
    have hdiff : a m - a n =
        ∑ k ∈ Finset.range N, (rep (digit m k) - rep (digit n k)) * π ^ k := by
      rw [ha_eq_range (by omega : m + 1 ≤ N), ha_eq_range (by omega : n + 1 ≤ N),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm_k₀ :
        p.intValuation ((rep (digit m k₀) - rep (digit n k₀)) * π ^ k₀) =
          WithZero.exp (-(k₀ : ℤ)) := by
      have hnotmem : rep (digit m k₀) - rep (digit n k₀) ∉ p.asIdeal := by
        rw [hrep_mem_iff]; exact fun hd ↦ hk₀_spec (congrArg Fin.val hd)
      rw [map_mul, p.intValuation_eq_one_iff.mpr hnotmem, one_mul, map_pow, hπ,
        ← WithZero.exp_nsmul, smul_neg, nsmul_one]
    have hsum_val : p.intValuation (a m - a n) =
        p.intValuation ((rep (digit m k₀) - rep (digit n k₀)) * π ^ k₀) := by
      rw [hdiff]
      refine p.intValuation.map_sum_eq_of_lt (Finset.mem_range.mpr hk₀_lt) fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hk
      rw [hterm_k₀]
      rcases lt_or_gt_of_ne hk.2 with hlt | hgt
      · have hdeq : digit m k = digit n k := Fin.ext (hk₀_min k hlt)
        simp [hdeq]
      · rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
        exact (mul_le_of_le_one_left' (p.intValuation_le_one _)).trans_lt
          (WithZero.exp_lt_exp.mpr (by omega))
    exact ⟨k₀, hk₀_lt, hmod_iff, hsum_val.trans hterm_k₀⟩
  have hprod_a : ∀ n : ℕ,
      p.intValuation (∏ m ∈ Finset.range n, (a n - a m)) =
        WithZero.exp (-(Nat.legendreWeight q n : ℤ)) := fun n ↦ by
    have hexp : ∀ m : ℕ, ∃ k₀ : ℕ,
        m < n → k₀ = (∑ j ∈ Finset.Icc 1 n, if m % q ^ j = n % q ^ j then 1 else 0) ∧
          p.intValuation (a n - a m) = WithZero.exp (-(k₀ : ℤ)) := fun m ↦ by
      by_cases hmn : m < n
      · obtain ⟨k₀, -, hmod_iff, hval⟩ := hval_diff hmn.ne
        have hk₀_lt_n : k₀ < n := by
          by_contra! hge
          have hmodn : m % q ^ n = n % q ^ n := (hmod_iff n).mpr hge
          have hqn : n < q ^ n := Nat.lt_pow_self hq1
          rw [Nat.mod_eq_of_lt (hmn.trans hqn), Nat.mod_eq_of_lt hqn] at hmodn
          exact hmn.ne hmodn
        have hk₀_sum :
            k₀ = ∑ j ∈ Finset.Icc 1 n, if m % q ^ j = n % q ^ j then 1 else 0 := by
          have heq_set : (Finset.Icc 1 n).filter (fun j ↦ m % q ^ j = n % q ^ j) =
              Finset.Icc 1 k₀ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, (hmod_iff j).mp h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hk₀_lt_n.le⟩, (hmod_iff j).mpr h2⟩⟩
          rw [Finset.sum_boole, Nat.cast_id, heq_set, Nat.card_Icc]; omega
        refine ⟨k₀, fun _ ↦ ⟨hk₀_sum, ?_⟩⟩
        rw [← neg_sub (a m) (a n), Valuation.map_neg]; exact hval
      · exact ⟨0, fun h ↦ absurd h hmn⟩
    choose e he using hexp
    have hprod_val : p.intValuation (∏ m ∈ Finset.range n, (a n - a m)) =
        WithZero.exp (-((∑ m ∈ Finset.range n, e m : ℕ) : ℤ)) := by
      rw [map_prod, Finset.prod_congr rfl fun m hm ↦ (he m (Finset.mem_range.mp hm)).2,
        prod_exp_neg_eq_exp_neg_sum]
    have hsum_eq : ∑ m ∈ Finset.range n, e m = Nat.legendreWeight q n := by
      calc
        ∑ m ∈ Finset.range n, e m
            = ∑ m ∈ Finset.range n,
                ∑ j ∈ Finset.Icc 1 n, (if m % q ^ j = n % q ^ j then 1 else 0) :=
              Finset.sum_congr rfl fun m hm ↦ (he m (Finset.mem_range.mp hm)).1
        _ = ∑ j ∈ Finset.Icc 1 n,
                ∑ m ∈ Finset.range n, (if m % q ^ j = n % q ^ j then 1 else 0) := Finset.sum_comm
        _ = ∑ j ∈ Finset.Icc 1 n, n / q ^ j :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_boole, Nat.cast_id, card_filter_range_mod_eq (pow_pos hq0 j)]
        _ = Nat.legendreWeight q n := (Nat.legendreWeight_def q n).symm
    rw [hsum_eq] at hprod_val
    exact hprod_val
  have ha_ord : IsPOrdering p Set.univ a := by
    rw [isPOrdering_iff]
    refine ⟨fun _ ↦ Set.mem_univ _, fun n x _ ↦ ?_⟩
    rw [hprod_a n]
    by_cases hx : ∃ m ∈ Finset.range n, x = a m
    · obtain ⟨m, hm, rfl⟩ := hx
      rw [Finset.prod_eq_zero hm (sub_self _), map_zero]
      exact zero_le
    · push Not at hx
      have hne : ∀ m ∈ Finset.range n, x - a m ≠ 0 := fun m hm ↦ sub_ne_zero.mpr (hx m hm)
      have hcount_val : p.intValuation (∏ m ∈ Finset.range n, (x - a m)) =
          WithZero.exp (-((∑ m ∈ Finset.range n,
            (Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span {x - a m})).factors : ℕ) : ℤ)) := by
        rw [map_prod, Finset.prod_congr rfl (fun m hm ↦ p.intValuation_if_neg (hne m hm)),
          prod_exp_neg_eq_exp_neg_sum]
      rw [hcount_val, WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le]
      have hcount_ge_sum : ∀ m ∈ Finset.range n,
          (∑ j ∈ Finset.Icc 1 n, if x - a m ∈ p.asIdeal ^ j then 1 else 0) ≤
            (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x - a m})).factors := by
        intro m hm
        set k := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x - a m})).factors
        have hmem_iff : ∀ j : ℕ, x - a m ∈ p.asIdeal ^ j ↔ j ≤ k := fun j ↦ by
          rw [← p.intValuation_le_pow_iff_mem, p.intValuation_if_neg (hne m hm),
            WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le]
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.Icc 1 n).filter (fun j ↦ x - a m ∈ p.asIdeal ^ j) ⊆
            Finset.Icc 1 k := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rw [Finset.mem_Icc]
          exact ⟨hj.1.1, (hmem_iff j).mp hj.2⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp)
      have hblock_le : ∀ j ∈ Finset.Icc 1 n,
          n / q ^ j ≤ ((Finset.range n).filter fun m ↦ x - a m ∈ p.asIdeal ^ j).card := by
        intro j _
        let d := q ^ j
        have hd : 0 < d := pow_pos hq0 j
        have hquot_card : Nat.card (R ⧸ p.asIdeal ^ j) = d := by
          rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime p.ne_bot, Submodule.cardQuot_apply]
        have hfinite_quot : Finite (R ⧸ p.asIdeal ^ j) :=
          Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero j p.ne_bot)
        have hpick : ∀ t : Fin (n / d), ∃ r : Fin d,
            x - a (t.val * d + r.val) ∈ p.asIdeal ^ j := by
          intro t
          let g : Fin d → R ⧸ p.asIdeal ^ j :=
            fun r ↦ Ideal.Quotient.mk (p.asIdeal ^ j) (a (t.val * d + r.val))
          have hginj : Function.Injective g := by
            intro r₁ r₂ hr
            by_contra hne_r
            have hne_idx : t.val * d + r₁.val ≠ t.val * d + r₂.val := fun heq ↦
              hne_r (Fin.ext (add_left_cancel heq))
            obtain ⟨k₀, -, hmod_iff, hval⟩ := hval_diff hne_idx
            have hmod_ne : (t.val * d + r₁.val) % q ^ j ≠ (t.val * d + r₂.val) % q ^ j := by
              change (t.val * d + r₁.val) % d ≠ (t.val * d + r₂.val) % d
              rw [mul_comm t.val d, Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt]
              exact fun heq ↦ hne_r (Fin.ext heq)
            have hk₀_lt_j : k₀ < j := not_le.mp ((hmod_iff j).not.mp hmod_ne)
            have hsub_mem : a (t.val * d + r₁.val) - a (t.val * d + r₂.val) ∈ p.asIdeal ^ j :=
              (Ideal.Quotient.eq).mp hr
            rw [← p.intValuation_le_pow_iff_mem, hval, WithZero.exp_le_exp, neg_le_neg_iff,
              Int.ofNat_le] at hsub_mem
            omega
          have hgsurj : Function.Surjective g := by
            let eQuot : Fin d ≃ R ⧸ p.asIdeal ^ j :=
              (Finite.equivFinOfCardEq hquot_card).symm
            exact (Finite.injective_iff_surjective_of_equiv eQuot).mp hginj
          obtain ⟨r, hr⟩ := hgsurj (Ideal.Quotient.mk (p.asIdeal ^ j) x)
          refine ⟨r, (Ideal.Quotient.eq).mp ?_⟩
          exact hr.symm
        choose r hr using hpick
        let φ : Fin (n / d) → ℕ := fun t ↦ t.val * d + (r t).val
        have hφinj : Function.Injective φ := by
          intro t₁ t₂ h
          ext
          have hdiv := congrArg (· / d) h
          simp only [φ] at hdiv
          rwa [mul_comm t₁.val d, mul_comm t₂.val d, Nat.mul_add_div hd, Nat.mul_add_div hd,
            Nat.div_eq_of_lt (r t₁).isLt, Nat.div_eq_of_lt (r t₂).isLt, add_zero, add_zero] at hdiv
        have hφmem : ∀ t : Fin (n / d),
            φ t ∈ (Finset.range n).filter fun m ↦ x - a m ∈ p.asIdeal ^ j := fun t ↦
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mul_add_lt_of_lt_div t.isLt
              (r t).isLt), hr t⟩
        calc
          n / q ^ j = ((Finset.univ : Finset (Fin (n / d))).image φ).card := by
              rw [Finset.card_image_of_injective _ hφinj, Finset.card_fin]
          _ ≤ ((Finset.range n).filter fun m ↦ x - a m ∈ p.asIdeal ^ j).card :=
              Finset.card_le_card fun m hm ↦ by
                obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
                exact hφmem t
      calc
        Nat.legendreWeight q n
            = ∑ j ∈ Finset.Icc 1 n, n / q ^ j := Nat.legendreWeight_def q n
        _ ≤ ∑ j ∈ Finset.Icc 1 n,
              ((Finset.range n).filter fun m ↦ x - a m ∈ p.asIdeal ^ j).card :=
            Finset.sum_le_sum hblock_le
        _ = ∑ j ∈ Finset.Icc 1 n,
              ∑ m ∈ Finset.range n, if x - a m ∈ p.asIdeal ^ j then 1 else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ m ∈ Finset.range n,
              ∑ j ∈ Finset.Icc 1 n, if x - a m ∈ p.asIdeal ^ j then 1 else 0 :=
            Finset.sum_comm
        _ ≤ ∑ m ∈ Finset.range n,
              (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {x - a m})).factors :=
            Finset.sum_le_sum hcount_ge_sum
  have _ : Infinite R := infinite_of_heightOneSpectrum p
  refine ⟨a, ha_ord, fun n ↦ ?_⟩
  have hprod_ne : ∏ m ∈ Finset.range n, (a n - a m) ≠ 0 :=
    ha_ord.prod_sub_ne_zero Set.infinite_univ n
  have hval := hprod_a n
  rw [p.intValuation_if_neg hprod_ne, WithZero.exp_inj, neg_inj, Int.natCast_inj] at hval
  exact hval

/-- **Pólya--Ostrowski valuation theorem**: for a Dedekind domain `R` with finite residue
quotients, `bhargavaVal p Set.univ n = Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n`. -/
@[simp, grind =]
theorem bhargavaVal_univ_eq_legendreWeight {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (p : HeightOneSpectrum R) (n : ℕ) :
    bhargavaVal p Set.univ n = Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n := by
  have _ : Infinite R := infinite_of_heightOneSpectrum p
  obtain ⟨a, ha, hcnt⟩ := exists_base_pOrdering p
  rw [bhargavaVal_eq_of_isPOrdering Set.infinite_univ ha n]
  exact hcnt n

/-- **Pólya--Ostrowski recurrence cocycle**: for a Dedekind domain `R` with finite residue
quotients, `bhargavaCocycle p Set.univ n` counts powers `(Nat.card (R ⧸ p.asIdeal)) ^ j`
dividing `n`. -/
@[simp, grind =]
theorem bhargavaCocycle_univ_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (p : HeightOneSpectrum R) (n : ℕ) :
    bhargavaCocycle p Set.univ n =
      ∑ j ∈ Finset.Icc 1 n, if Nat.card (R ⧸ p.asIdeal) ^ j ∣ n then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have _ : Finite (R ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    let _ := Ideal.Quotient.field p.asIdeal
    have hq2 : 2 ≤ Nat.card (R ⧸ p.asIdeal) := Finite.one_lt_card
    rw [bhargavaCocycle_def, Nat.succ_sub_one, bhargavaVal_univ_eq_legendreWeight,
      bhargavaVal_univ_eq_legendreWeight, Nat.legendreWeight_succ_sub hq2 m]

/-- **Pólya--Ostrowski factorial ideal**: for a Dedekind domain `R` with finite residue quotients,
`[n]!_{R,R} = ∏ᶠ p, p.asIdeal ^ Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n`. -/
theorem bhargavaFactorial_univ_eq_finprod_legendreWeight {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Ring.HasFiniteQuotients R] (n : ℕ) :
    bhargavaFactorial R Set.univ n =
      ∏ᶠ p : HeightOneSpectrum R,
        p.asIdeal ^ Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n := by
  rw [bhargavaFactorial_def]
  exact finprod_congr fun p ↦ by rw [bhargavaVal_univ_eq_legendreWeight]

/-- Fractional-ideal unit form of the Pólya--Ostrowski factorial factorization. -/
theorem bhargavaFactorialUnit_univ_eq_finprod {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    bhargavaFactorialUnit R K Set.univ n =
      ∏ᶠ p : HeightOneSpectrum R,
        p.unitOfPrime K ^ Nat.legendreWeight (Nat.card (R ⧸ p.asIdeal)) n := by
  rw [bhargavaFactorialUnit_def]
  exact finprod_congr fun p ↦ by rw [bhargavaVal_univ_eq_legendreWeight]

end PolyaFactorial

end IsDedekindDomain
